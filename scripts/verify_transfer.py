"""Check preserved Qatlib evidence and its mapping into this domain library."""

from hashlib import sha256
import json
from pathlib import Path


ARCHIVE = Path("workflow/qatlib-transfer")


def require(valid, reason):
    if not valid:
        raise ValueError(reason)


def read(path, expected=None):
    data = Path(path).read_bytes()
    if expected is not None:
        require(sha256(data).hexdigest() == expected, f"Evidence digest differs for {path}")
    return json.loads(data)


def names(value):
    if isinstance(value, list):
        for item in value:
            yield from names(item)
    if isinstance(value, dict):
        if "fqn" in value:
            yield value["fqn"]
        for item in value.values():
            yield from names(item)


def transfer():
    current = read("metadata/manifest.json")
    receipt = read("metadata/transition.json", current["transition_sha256"])
    return read(ARCHIVE / "manifest.json", receipt["transfer_sha256"])


def check_transfer():
    """Verify original records, scoped identities and archived statement digests."""
    data = transfer()
    local = data["repository"]
    if "historical_proposals" in data:
        archived = data["historical_proposals"]
        for pid, expected in archived["records"].items():
            path = Path("metadata/proposals") / f"{pid}.json"
            if read(path)["qatlib_commit"] == archived["qatlib"]:
                read(path, expected)
    targets = set()
    for pid, row in data["papers"].items():
        dst = row["paper"]
        require(dst not in targets and row["repository"] == local, f"Ambiguous ownership for {pid}")
        targets.add(dst)
        for tag in data["source_releases"]:
            digest = row["source_record_sha256" if tag == "v2026.12.10" else "paired_record_sha256"]
            original = read(ARCHIVE / tag / "papers" / f"{pid}.json", digest)
            require(original["id"] == pid and original["source"]["sha256"] == row["source_sha256"],
                    f"Source edition differs for {pid}")
        current = read(f"metadata/papers/{dst}.json")
        require(current["id"] == dst, f"Unexpected Paper ID for {pid}")
        if current["coverage_review"]["library_commit"] == row["target_review_commit"]:
            read(f"metadata/papers/{dst}.json", row["target_record_sha256"])
        for group in ("claims", "errata", "supplemental_results"):
            keys = {item["id"] for item in original[group]}
            retained = {item["id"] for item in current[group]}
            if group == "supplemental_results":
                retained.update(row.get("external_supplemental", []))
            require(keys == row[group].keys() and set(row[group].values()) <= retained,
                    f"Unresolved {group} for {pid}")
        reader = read(f"metadata/reader/papers/{dst}.json")
        actual = {item["fqn"]: item for item in reader["theorems"]}
        require(set(names(original)) == row["theorems"].keys(), f"Lost theorem reference for {pid}")
        external = row["external_fqns"]
        dimensions = {dimension for dimension, review in original["coverage_claims"].items()
                      if set(names(review)) & external.keys()}
        require(dimensions == row.get("external_coverage", {}).keys(),
                f"Incomplete external assessment inventory for {pid}")
        for dimension, details in row.get("external_coverage", {}).items():
            review = original["coverage_claims"][dimension]
            providers = {external[fqn]["repository"] for fqn in details["external_fqns"]}
            require(details["source_rank"] == review["rank"]
                    and set(details["external_fqns"]) == set(names(review)) & external.keys()
                    and providers == set(details["providers"]), f"Incorrect external evidence for {pid}")
            if current["coverage_review"]["library_commit"] == row["target_review_commit"]:
                require(current["coverage_claims"][dimension]["rank"] == details["target_rank"],
                        f"Unexpected coverage discrepancy for {pid}")
        for old, new in row["theorems"].items():
            if old in external:
                require(external[old]["fqn"] == new and external[old]["repository"] != local,
                        f"Invalid external reference for {old}")
            else:
                require(new in actual, f"Missing theorem {new}")
        if current["coverage_review"]["library_commit"] == row["target_review_commit"]:
            for fqn, expected in row["target_statement_sha256"].items():
                require(actual[fqn]["statement_sha256"] == expected, f"Changed statement for {fqn}")
    if data.get("compiled_comparison_sha256"):
        report = read(ARCHIVE / "compiled.json", data["compiled_comparison_sha256"])
        require(report["comparison"]["exit_code"] == 0 and not report["comparison"]["mismatches"],
                "An unresolved declaration mismatch remains")
    if data.get("shared_index_sha256"):
        read(ARCHIVE / "shared.json", data["shared_index_sha256"])
    return data


def historical_papers():
    """Records using the frozen migration receipt instead of the local intake queue."""
    return {f"metadata/papers/{row['paper']}.json" for row in check_transfer()["papers"].values()
            if row["transfer_kind"] == "historical"}


def with_shared(registry, reference):
    """Join a fresh domain export with exact upstream declarations from the paired release."""
    from qatlib_metadata.common import registry_map
    from qatlib_metadata.theorem_shards import load_index

    entries, _ = registry_map(registry)
    data = transfer()
    for row in data["papers"].values():
        for fqn, expected in row["target_statement_sha256"].items():
            if fqn in entries:
                require(entries[fqn]["statement_sha256"] == expected,
                        f"Review the changed compiled statement for {fqn}")
    if data.get("shared_index_sha256"):
        shared = read(ARCHIVE / "shared.json", data["shared_index_sha256"])
        published = load_index(reference / "metadata")
        for fqn, item in shared.items():
            require(fqn not in entries and item["module"].startswith("Qatlib."),
                    f"Upstream ownership conflict for {fqn}")
            require(all(published[fqn][key] == item[key] for key in
                        ("statement", "statement_sha256", "module", "file")),
                    f"Changed upstream declaration for {fqn}")
            registry["declarations"].append({"fqn": fqn, **item})
    return registry


def validate_export(root, registry):
    """Check local Unit ownership separately from references to shared Qatlib modules."""
    from qatlib_metadata.common import registry_map
    from qatlib_metadata.indexes import build_indexes, read_records
    from qatlib_metadata.schema import validate_tree

    entries, modules = registry_map(registry)
    namespace = transfer()["repository"]
    _, units = read_records(root)
    local = {m for m in modules if m.startswith((namespace + ".Foundations.", namespace + ".Concepts."))}
    owned = [m["module"] for unit in units.values() for m in unit["modules"]]
    require(set(owned) == local and len(owned) == len(local), "Local Unit inventory differs")
    for unit in units.values():
        for item in unit["modules"]:
            require(item["file"] == item["module"].replace(".", "/") + ".lean", "Unit path differs")
    stored = read("metadata/papers.json")
    expected = {m for m in modules if ".Papers." in m}
    require(expected == {m for item in stored.values() for m in item["modules"]},
            "Paper module inventory differs")
    # Check even modules containing no declarations. Upstream shared modules
    # belong to Qatlib's Units and are not declared again as local Units.
    errors = validate_tree(root)
    from qatlib_metadata.theorem_shards import load_index
    index = load_index(root / "metadata")
    require(index.keys() == entries.keys(), "Published and compiled inventories differ")
    for fqn, current in entries.items():
        require(all(index[fqn][key] == current[key] for key in
                    ("file", "module", "statement", "statement_sha256")), f"Declaration drift for {fqn}")
    derived = build_indexes(root, registry)
    require(derived["theorems.json"] == index and derived["papers.json"] == stored
            and derived["units.json"] == read("metadata/units.json"),
            "Published indexes differ from the compiled declaration registry")
    return errors
