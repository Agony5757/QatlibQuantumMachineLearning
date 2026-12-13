"""List the frozen batch or retrieve its original PDFs with qatlas-cli."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ARXIV = r"(?:[0-9]{4}\.[0-9]{4,5}|[A-Za-z][A-Za-z0-9.-]*/[0-9]{7})"
MAX_ATTEMPTS = 6
RETRY_BACKOFFS = (5, 10, 20, 40, 60)
POLITE_DELAY_SECONDS = 3.0


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def roster():
    workflow = ROOT / "workflow"
    batch = load(workflow / "batch-sources.json")
    papers = batch["papers"]
    if batch["schema_version"] != 1 or not isinstance(papers, list) or not papers:
        raise ValueError("invalid or empty batch paper list")
    metadata = ROOT / "metadata"
    published = set(load(metadata / "papers.json"))
    details = {p.stem for p in (metadata / "papers").glob("*.json")}
    if published != details:
        raise ValueError(f"Paper index differs from its records: {sorted(published ^ details)}")
    screened = {row["arxiv_id"]: row for row in load(workflow / "backlog-screening.json")["papers"]}
    work_identities = {row["id"]: row for row in load(workflow / "work-identities.json")["works"]}
    ids, works, atlas_ids = set(), set(), set()
    for paper in papers:
        pid, work, qa = paper["paper_id"], paper["arxiv_id"], paper["qatlas_id"]
        source = paper["source"]
        edition = source["versioned_arxiv_id"]
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,14}", pid) or not re.fullmatch(ARXIV, work):
            raise ValueError(f"invalid Paper or arXiv ID: {pid}, {work}")
        if not re.fullmatch(r"qa_[a-z0-9]+", qa) or not paper["title"].strip():
            raise ValueError(f"{pid}: missing QAtlas identity or title")
        if not re.fullmatch(re.escape(work) + r"v[1-9][0-9]*", edition):
            raise ValueError(f"{pid}: expected the exact arXiv edition of {work}")
        if source["url"] != f"https://arxiv.org/pdf/{edition}" or not re.fullmatch(r"[0-9a-f]{64}", source["sha256"]):
            raise ValueError(f"{pid}: invalid fixed PDF URL or SHA-256")
        if pid in ids or work in works or qa in atlas_ids:
            raise ValueError(f"{pid}: duplicate paper identity")
        ids.add(pid)
        works.add(work)
        atlas_ids.add(qa)
        batches = paper["batches"]
        if (not batches or len(batches) != len(set(batches)) or
                any(not re.fullmatch(r"B[0-9]+[A-Z]?", batch) for batch in batches) or
                not paper["source_target"].strip()):
            raise ValueError(f"{pid}: missing batch selection or reading scope")
        status = paper["status"]
        if status not in ("published", "selected", "reference") or (pid in published) != (status == "published"):
            raise ValueError(f"{pid}: selected status differs from the Paper index")
        screened_row = screened.get(work)
        if screened_row and screened_row["eid"] == edition and status != "reference":
            if (screened_row["decision"], screened_row["paper_id"], screened_row["source_sha256"]) != (
                "admitted", pid, source["sha256"]
            ):
                raise ValueError(f"{pid}: batch source differs from its screening disposition")
        if status == "reference":
            owner = paper["reference_for"]
            if owner not in published:
                raise ValueError(f"{pid}: source review owner is not published: {owner}")
            evidence = load(workflow / "source-reviews" / f"{owner}.json")["evidence"]
            reference_source = evidence["projection_source"]
            if (reference_source["url"], reference_source["sha256"], reference_source["locator"]) != (
                source["url"], source["sha256"], paper["source_target"]
            ):
                raise ValueError(f"{pid}: reference differs from the owner source review")
            continue
        if status == "selected":
            continue
        detail = load(metadata / "papers" / f"{pid}.json")
        original = detail["source"]
        if (detail["id"], detail["title"], detail["arxiv_id"], work + original["version"],
            original["url"], original["sha256"]) != (pid, paper["title"], work, edition,
                                                     source["url"], source["sha256"]):
            raise ValueError(f"{pid}: batch and Metadata disagree on identity or fixed source")
        identity = work_identities[f"arxiv:{work}"]
        if (identity["source_version"], identity["source_sha256"]) != (edition, source["sha256"]) or not any(
            row["library"] == "QatlibQuantumMachineLearning" and row["paper_path"] == f"metadata/papers/{pid}.json"
            for row in identity["implementations"]
        ):
            raise ValueError(f"{pid}: batch and work identity disagree")
    return papers


def matches(path, expected):
    if not path.is_file():
        return False
    with path.open("rb") as stream:
        if stream.read(5) != b"%PDF-":
            return False
        stream.seek(0)
        return hashlib.file_digest(stream, "sha256").hexdigest() == expected


def fetch(paper, directory):
    source = paper["source"]
    edition, expected = source["versioned_arxiv_id"], source["sha256"]
    filename = edition.replace("/", "__") + ".pdf"
    target = directory / filename
    if matches(target, expected):
        print(f"verified existing {edition} {expected}", flush=True)
        return False
    last_error = None
    for attempt in range(1, MAX_ATTEMPTS + 1):
        with TemporaryDirectory(dir=directory) as tmp:
            result = subprocess.run(["qatlas", "parser", edition, "-o", tmp])
            if result.returncode == 0:
                pdf = Path(tmp) / filename
                if not matches(pdf, expected):
                    raise ValueError(f"{edition}: downloaded PDF differs from the frozen SHA-256 {expected}")
                pdf.replace(target)
                print(f"verified {edition} {expected}", flush=True)
                return True
            last_error = subprocess.CalledProcessError(result.returncode, result.args)
        if attempt < MAX_ATTEMPTS:
            delay = RETRY_BACKOFFS[min(attempt - 1, len(RETRY_BACKOFFS) - 1)]
            print(
                f"retrying {edition} after transient fetch failure (attempt {attempt}/{MAX_ATTEMPTS}); sleeping {delay}s",
                file=sys.stderr,
                flush=True,
            )
            time.sleep(delay)
    raise last_error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true", help="check and list paper identities, editions and digests")
    mode.add_argument("--check-registry", action="store_true", help="verify QAtlas IDs using your configured server login")
    mode.add_argument("--download", type=Path, metavar="DIR", help="write checksum-verified PDFs to DIR")
    args = parser.parse_args()
    try:
        papers = roster()
        if args.list:
            print("Paper ID\tQAtlas ID\tarXiv edition\tSHA-256\tStatus\tBatches\tTitle")
            for paper in papers:
                source = paper["source"]
                print(paper["paper_id"], paper["qatlas_id"], source["versioned_arxiv_id"],
                      source["sha256"], paper["status"], ",".join(paper["batches"]), paper["title"], sep="\t")
        elif args.check_registry:
            for paper in papers:
                raw = subprocess.check_output(["qatlas", "paper", "get", "metadata", paper["qatlas_id"]])
                entry = json.loads(raw)
                if (entry["paper_id"], entry["arxiv_id"]) != (paper["qatlas_id"], paper["arxiv_id"]):
                    raise ValueError(f"{paper['paper_id']}: QAtlas registry identity mismatch")
                print(f"{paper['paper_id']} {entry['paper_id']} {entry['arxiv_id']}")
        else:
            version = subprocess.check_output(["qatlas", "--version"], text=True).strip()
            if version != "qatlas 0.34.0":
                raise ValueError("use qatlas-cli==0.34.0 to retrieve the frozen PDFs")
            args.download.mkdir(parents=True, exist_ok=True)
            for idx, paper in enumerate(papers):
                downloaded = fetch(paper, args.download)
                if downloaded and idx + 1 < len(papers):
                    time.sleep(POLITE_DELAY_SECONDS)
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Paper retrieval failed: {error}\n")


if __name__ == "__main__":
    main()
