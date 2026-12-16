# Transferred paper records

Each release directory preserves the original Paper JSON byte for byte. The local records in [Metadata](../../metadata/papers/) and the browser indexes use the domain library’s module paths. Declaration names may still begin with `Qatlib.` when a theorem moved without a rename.

The [manifest](manifest.json) records the following evidence.

- `source_releases` gives the paired Qatlib and Metadata commits and declaration inventory digest. These are historical compilation and review inputs. The domain build and axiom audit verify the relocated source separately.
- `source_commit` pins the domain source and `baseline` identifies the prior domain snapshot. The module map records both source digests, before and after import relocation.
- Each Paper entry identifies the target Paper, source edition, review revisions and the maps for claims, findings, supplemental results and theorem names. `external_fqns` links proofs held by another library. These links do not create Lake dependencies.
- Where evidence crosses repositories, `external_coverage` lists the source and local ratings by dimension, together with the provider and exact statements. Schema v4 requires local bindings for A, B and C. D flags missing local evidence when the original assessment relied entirely on another library. An error in the paper requires a separate finding in `errata`.
- A transfer may contain only a citation, a limitation or a counterexample. A transfer with `historical_evidence_only` set to true is retained for provenance and excluded from counts of new formalization work.
- When a work already had a local record, its existing assessment remains scoped to that implementation. The original record preserves the transferred assessment and its supporting statements. An external proof can be looked up through its provider even when this library has no local theorem for it.

Run the Metadata check in the repository README to verify these links, digests and reader files. To inspect the original source, use its edition and URL in the archived record. The recorded digest may identify a text extraction, as specified by `source_format`, or a PDF. No paper full text is redistributed here.
