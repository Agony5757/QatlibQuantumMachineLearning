"""Check a domain package and plan exact imports without evaluating its Lake file."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

PIN = "4a3384dd3613871b84221339a872183e20db77c6"
URL = "https://github.com/quantum-atlas-ai/qatlib.git"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
# Canonical Qatlib upstream packages, excluding only the local inherited flag.
UPSTREAM = "f682d026ceedc018f7a33f356107098a5bf7f13378780340661e3b51ee24c75e"
HEADER = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w']+(?:\.[\w']+)*)")
MATH = {"Mathlib", "Batteries", "Aesop", "ProofWidgets", "Plausible", "LeanSearchClient",
        "BatteriesRecycling", "ImportGraph", "Qq", "Cli", "Archive", "Counterexamples"}
PHYS = {"Physlib", "PhyslibAlpha", "QuantumInfo"}
BUILTIN = {"Init", "Lean", "Std", "Lake"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def check_lock(root, folder=Path(".")):
    """Validate every resolved package before invoking Lake, including transitive pins."""
    for path in ("lakefile.lean", ".lake/package-overrides.json"):
        require(not (folder / path).exists(), f"unexpected override {path}")
    require((folder / "lean-toolchain").read_text().strip() == TOOLCHAIN, "toolchain mismatch")
    config = tomllib.loads((folder / "lakefile.toml").read_text())
    require(config["name"] == root, "wrong package name")
    baseline = json.loads((folder / "workflow/baseline.json").read_text())
    require(baseline["qatlib"] == PIN and baseline.get("lean", TOOLCHAIN) == TOOLCHAIN,
            "metadata baseline drift")
    require(config["leanOptions"].get("warningAsError") is True
            and config["leanOptions"].get("autoImplicit") is False
            and config["defaultTargets"] == [root]
            and config["lean_lib"] == [{"name": root, "requiresModuleSystem": True}],
            "expected strict module-based Lean library")
    if "lake_manifest_sha256" in baseline:
        actual = hashlib.sha256((folder / "lake-manifest.json").read_bytes()).hexdigest()
        require(actual == baseline["lake_manifest_sha256"], "Lake manifest digest differs from baseline")
    require(config.get("require") == [dict(name="Qatlib", git=URL, rev=PIN)],
            "only the pinned Qatlib repository may be required")
    lock = json.loads((folder / "lake-manifest.json").read_text())
    require(lock["name"] == root and lock["packagesDir"] == ".lake/packages", "wrong project lock")
    packages = lock["packages"]
    direct = [p for p in packages if not p["inherited"]]
    require(len(direct) == 1, "unexpected direct package")
    core = direct[0]
    require(core["name"] == "Qatlib" and core["type"] == "git" and core["url"] == URL
            and core["rev"] == core["inputRev"] == PIN and not core.get("subDir")
            and core.get("configFile") == "lakefile.toml", "Qatlib lock mismatch")
    deps = sorted(({k: v for k, v in p.items() if k != "inherited"}
                   for p in packages if p["inherited"]), key=lambda p: p["name"])
    digest = hashlib.sha256(json.dumps(deps, sort_keys=True).encode()).hexdigest()
    require(digest == UPSTREAM, "unexpected upstream package, URL or revision")
    return packages


def header(path):
    """Scan the one-import-per-line convention, skipping nested Lean comments."""
    depth = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        parts = []
        while line:
            mark = re.search(r"/-|-/" if depth else r"/-|--", line)
            if not depth:
                parts.append(line[:mark.start()] if mark else line)
            if not mark or mark[0] == "--":
                break
            depth += 1 if mark[0] == "/-" else -1
            line = line[mark.end():]
        code = " ".join(parts).strip()
        if not code or code in ("module", "prelude"):
            continue
        match = HEADER.fullmatch(code)
        if match:
            yield match[1]
        elif re.match(r"(?:(?:public|private|meta)\s+)*import\b", code):
            raise ValueError(f"{path}: unsupported import {code}")
        else:
            break
    require(depth == 0, f"{path}: unterminated import header comment")


def plan(root, targets=(), folder=Path(".")):
    """Compute the import closure of the selected library modules."""
    local = {str(p.relative_to(folder).with_suffix("")).replace("/", "."): p
             for p in (folder / root).rglob("*.lean")}
    local[root] = folder / (root + ".lean")
    todo = list(targets or local)
    require(set(todo) <= set(local), "unknown local module")
    seen, math, qat, phys = set(), set(), set(), set()
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        for dep in header(local[mod]):
            top = dep.split(".")[0]
            if top == root:
                require(dep in local, f"{mod}: missing local import {dep}")
                require(dep != root, f"{mod}: aggregate import")
                todo.append(dep)
            elif top in BUILTIN:
                continue
            elif top in MATH | PHYS | {"Qatlib"}:
                require(dep != top, f"{mod}: use a leaf module in {dep}")
                (qat if top == "Qatlib" else phys if top in PHYS else math).add(dep)
            else:
                raise ValueError(f"{mod}: foreign import {dep}")
    return dict(local=sorted(seen), qatlib=sorted(qat), mathlib=sorted(math), physlib=sorted(phys))


def chunks(roots, limit=20000):
    """Avoid oversized commands, never substituting a library root."""
    group = []
    size = 0
    for name in roots:
        cost = len(name.encode()) + 1
        require(cost <= limit, "oversized module name")
        if group and size + cost > limit:
            yield group
            group, size = [], 0
        group.append(name)
        size += cost
    if group:
        yield group


def run(*args):
    subprocess.run(["lake", *args], check=True)


def upstream_mathlib(roots, packages=Path(".lake/packages")):
    """Read only selected dependency headers; never request the Mathlib aggregate."""
    todo = list(roots)
    seen, math = set(), set()
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        top = mod.split(".")[0]
        if top in BUILTIN:
            continue
        require(mod != top, f"unexpected aggregate in upstream closure: {mod}")
        if top in MATH:
            math.add(mod)
            continue
        require(top in PHYS or top == "Qatlib", f"unexpected upstream module {mod}")
        package = "Physlib" if top in PHYS else "Qatlib"
        file = (packages / package).joinpath(*mod.split(".")).with_suffix(".lean")
        todo.extend(header(file))
    return math


def cache_batches(roots, packages=Path(".lake/packages"), *, limit=22000):
    """Keep each get_cache call below the 24 kB upstream Mathlib fallback."""
    for group in chunks(roots, limit=20000):
        math = upstream_mathlib(group, packages)
        if len(" ".join(sorted(math)).encode()) <= limit:
            yield group, math
        elif len(group) == 1:
            raise ValueError(f"Mathlib closure exceeds the targeted cache limit for {group[0]}")
        else:
            half = len(group) // 2
            yield from cache_batches(group[:half], packages, limit=limit)
            yield from cache_batches(group[half:], packages, limit=limit)


def ready(roots):
    """A cache hit requires Lake's dependency check, not just file presence."""
    return subprocess.run(["lake", "--no-cache", "--no-build", "build",
                           *("+" + name for name in roots)], check=False).returncode == 0


def restore(selection, packages):
    """Bootstrap an empty checkout, then restore only explicitly selected modules."""
    qat, math, phys = (selection[key] for key in ("qatlib", "mathlib", "physlib"))
    if not (math or qat or phys):
        return
    directory = Path(".lake/packages")
    if not all((directory / pkg["name"] / ".git").exists() for pkg in packages):
        subprocess.run(["lake", "build", "mathlib/cache"], check=True,
                       env={**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"})
    for package in packages:
        checkout = directory / package["name"]
        actual = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"],
                                         text=True).strip()
        require(actual == package["rev"], f"{checkout}: checkout differs from lock")
    if all(ready(group) for group in chunks([*qat, *phys, *math])):
        print("Exact imports already available")
        return
    # Resolve each Qatlib batch separately. The union across the library
    # may be too large for the focused upstream helper even when each
    # individual request is well below its whole-Mathlib fallback.
    batches = list(cache_batches(qat, directory))
    extra = upstream_mathlib(phys, directory)
    for _, roots in batches:
        extra.update(roots)
    for group in chunks(sorted(set(math) | (extra - {"Archive.Sensitivity"}))):
        run("exe", "mathlib/cache", "get", *group)
    if phys:
        cfg = (directory / "Physlib/lake-cache.toml").resolve(strict=True)
        env = {**os.environ, "LAKE_CONFIG": str(cfg)}
        tc = TOOLCHAIN.replace("/", "-").replace(":", "-")
        subprocess.run(["lake", "cache", "get", "--package=Physlib",
                        f"--scope=physlib-master/{tc}/physlib", "--mappings-only"], env=env, check=True)
        for group in chunks(phys):
            subprocess.run(["lake", "--no-build", "build", *("+" + name for name in group)],
                           env=env, check=True)
    for group, _ in batches:
        run("exe", "Qatlib/get_cache", "--only", *group)
