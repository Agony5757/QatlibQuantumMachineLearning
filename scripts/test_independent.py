"""Offline checks for the dependency boundary and targeted cache command."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import independent as gate
from check import ROOT


class TestIndependent(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.here = Path(tmp.name)
        for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
            (self.here / name).write_bytes(Path(name).read_bytes())
        self.config = self.here / "lakefile.toml"
        self.lock = self.here / "lake-manifest.json"

    def source(self, mod, body):
        file = self.here.joinpath(*mod.split(".")).with_suffix(".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text("module\n" + body + "\n")
        return file

    def test_lock(self):
        gate.check_lock(ROOT, self.here)
        self.config.write_text(self.config.read_text() + '\n[[require]]\nname="QatlibOther"\n')
        with self.assertRaisesRegex(ValueError, "only the pinned"):
            gate.check_lock(ROOT, self.here)

    def test_transitive_dependency_and_changed_revision(self):
        original = json.loads(self.lock.read_text())
        for key in ("name", "url", "rev"):
            lock = copy.deepcopy(original)
            lock["packages"][-1][key] = "QatlibOther"
            self.lock.write_text(json.dumps(lock))
            with self.assertRaisesRegex(ValueError, "unexpected upstream"):
                gate.check_lock(ROOT, self.here)

    def test_compiler_pin(self):
        (self.here / "lean-toolchain").write_text("leanprover/lean4:stable\n")
        with self.assertRaisesRegex(ValueError, "toolchain"):
            gate.check_lock(ROOT, self.here)

    def test_precise_plan(self):
        self.source(ROOT + ".Basic", "/- comment /- import Bad -/ -/\npublic import Qatlib.Concepts.A")
        self.source(ROOT + ".Unused", "import Qatlib.Papers.Heavy")
        self.source("verification.Use", f"import all {ROOT}.Basic\nimport Mathlib.Tactic.Ring")
        data = gate.plan(ROOT, ["verification.Use"], self.here)
        self.assertEqual(data["local"], sorted([ROOT + ".Basic", "verification.Use"]))
        self.assertEqual(data["mathlib"], ["Mathlib.Tactic.Ring"])
        self.assertEqual(data["qatlib"], ["Qatlib.Concepts.A"])
        self.assertNotIn("Qatlib.Papers.Heavy", data["qatlib"])

    def test_root_and_foreign_imports(self):
        for mod in ("Qatlib", "Mathlib", "QatlibOther.Papers.X", "QatlibOther.Foo -- ignored"):
            self.source(ROOT + ".Basic", f"public meta import {mod}")
            with self.assertRaises(ValueError):
                gate.plan(ROOT, [ROOT + ".Basic"], self.here)

    def test_incomplete_plan(self):
        self.source(ROOT + ".Basic", f"import {ROOT}.Missing")
        with self.assertRaisesRegex(ValueError, "missing local"):
            gate.plan(ROOT, [ROOT + ".Basic"], self.here)
        with self.assertRaisesRegex(ValueError, "unknown local"):
            gate.plan(ROOT, [ROOT + ".Missing"], self.here)

    def test_batch(self):
        self.assertEqual(list(gate.chunks(["A", "BB", "CCC"], 5)), [["A", "BB"], ["CCC"]])
        with self.assertRaises(ValueError):
            list(gate.chunks(["A" * 6], 5))

    def test_empty_and_warm(self):
        selection = dict(qatlib=[], mathlib=[], physlib=[])
        with patch("subprocess.run") as call:
            gate.restore(selection, [])
            call.assert_not_called()
            selection["qatlib"].append("Qatlib.Foundations.Example")
            call.return_value.returncode = 0
            gate.restore(selection, [])
            call.assert_called_once_with(["lake", "--no-cache", "--no-build", "build",
                                          "+Qatlib.Foundations.Example"], check=False)

    def test_cache_miss_stops_without_source_build(self):
        selection = dict(qatlib=["Qatlib.Concepts.A"], mathlib=[], physlib=[])
        with patch.object(gate, "ready", return_value=False), \
             patch.object(gate, "upstream_mathlib", return_value=set()), \
             patch.object(gate, "run", side_effect=subprocess.CalledProcessError(1, "missing")) as call:
            with self.assertRaises(subprocess.CalledProcessError):
                gate.restore(selection, [])
            call.assert_called_once_with("exe", "Qatlib/get_cache", "--only", "Qatlib.Concepts.A")

    def test_broad_implicit_mathlib_request_refused(self):
        selection = dict(qatlib=["Qatlib.Concepts.A"], mathlib=[], physlib=[])
        with patch.object(gate, "ready", return_value=False), \
             patch.object(gate, "upstream_mathlib", return_value={"Mathlib." + "A" * 24000}), \
             patch.object(gate, "run") as call:
            with self.assertRaisesRegex(ValueError, "too broad"):
                gate.restore(selection, [])
            call.assert_not_called()


if __name__ == "__main__":
    unittest.main()
