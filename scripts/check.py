"""Check this library's module inventory and compiled axiom closure."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = "QatlibQuantumMachineLearning"
IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import (?:all )?([\w.\x27]+)\s*$", re.MULTILINE)
DECLARATION = re.compile(r"^\s*(?:(?:private|public|noncomputable)\s+)*(?:axiom|unsafe)\b", re.MULTILINE)
PROOF_PLACEHOLDER = re.compile(r"\b(?:sorry|admit)\b")
LEVELS = {"Foundations": 0, "Concepts": 1, "Papers": 2}
AUDIT = """
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut declarations := 0
  let mut modules := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`QatlibQuantumMachineLearning).isPrefixOf modName do continue
    modules := modules + 1
    for decl in data.constNames do
      declarations := declarations + 1
      let axioms ← collectAxioms decl
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"unexpected axiom '{axiomName}' in '{decl}'"
  if declarations == 0 then
    throwError "no project declarations audited"
  IO.println s!"AXIOM_AUDIT_OK modules={modules} declarations={declarations}"
"""


def inventory():
    return sorted(".".join(path.with_suffix("").parts) for path in Path(ROOT).rglob("*.lean"))


def lint(modules):
    root_imports = IMPORT.findall(Path(ROOT + ".lean").read_text())
    if root_imports != modules:
        raise SystemExit("root imports must match the sorted module inventory")
    for module in modules:
        path = Path(*module.split(".")).with_suffix(".lean")
        source = path.read_text()
        level = module.split(".")[1]
        # A module may start with license and attribution comments.
        without_comments = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
        if level not in LEVELS or not without_comments.lstrip().startswith("module\n"):
            raise SystemExit(f"{path}: use a supported library layer and a module header")
        if DECLARATION.search(without_comments) or PROOF_PLACEHOLDER.search(without_comments):
            raise SystemExit(f"{path}: unsupported declaration or proof placeholder")
        for dep in IMPORT.findall(source):
            if dep in {"Mathlib", "Qatlib", ROOT}:
                raise SystemExit(f"{path}: use a specific import for {dep}")
            if dep.startswith(ROOT + ".") and (
                dep not in modules or LEVELS[dep.split(".")[1]] > LEVELS[level]
            ):
                raise SystemExit(f"{path}: invalid library import {dep}")
    print(f"LINT_OK modules={len(modules)}")


def audit(modules):
    with tempfile.TemporaryDirectory(prefix="axiom-audit-", dir=".lake") as folder:
        probe = Path(folder) / "Audit.lean"
        imports = "".join(f"import all {module}\n" for module in [ROOT, *modules])
        probe.write_text("module\n\nimport Lean\n" + imports + AUDIT)
        subprocess.run(["lake", "-q", "--no-build", "lean", str(probe)], check=True)


def main():
    import json
    from independent import check_lock, plan, restore

    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("check", choices=("lint", "plan", "cache", "audit"))
    args.add_argument("--target", action="append", default=[], help="local library module")
    options = args.parse_args()
    if options.target and options.check not in ("plan", "cache"):
        args.error("only plan and cache accept --target")
    packages = check_lock(ROOT)
    selection = plan(ROOT, options.target)
    if options.check == "plan":
        print(json.dumps(selection, indent=2))
    elif options.check == "cache":
        print("Cache roots", {k: len(v) for k, v in selection.items()}, flush=True)
        restore(selection, packages)
    elif options.check == "lint":
        lint(inventory())
    else:
        audit(inventory())


if __name__ == "__main__":
    main()
