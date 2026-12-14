# Generated and Derived Files

## Integrated library surfaces

[`scripts/arklib-upstream.json`](../../scripts/arklib-upstream.json) records the
reviewed canonical upstream revision and file inventory. `scripts/update-lib.sh`
uses that inventory to regenerate the `module` / `public import` root
`ArkLib.lean`, the classic `ArkLib/Downstream.lean` and `ArkLib/Extensions.lean` umbrellas, and the
marked downstream-library ownership block in `lakefile.toml`. Stage added or
removed source files before regeneration. `scripts/check-imports.sh` checks these
surfaces together with `ArkLib/Research/ProximityGap/All.lean` and the library/research
boundary. It also runs `scripts/integration/check_consolidation.py` once to
verify canonical Git provenance and the full import graph. New canonical modules must be added to the reviewed upstream inventory;
classic downstream modules retain their separate Lake library ownership.

Confirmed duplicate DSFS modules retain their former short import paths as shims;
the single implementation owners and exact pre-consolidation hashes are recorded in
`scripts/integration/duplex-clone-consolidation.json`. Port the implementation owner,
then verify the compatibility imports through the package build.

`CLAUDE.md` remains a compatibility symlink to the canonical `AGENTS.md`.
`docs/kb/_generated/declarations.json` and `dedup-report.md` are ignored local
catalogs; `scripts/kb/check_generated.py` materializes them when absent. Tracked
bibliography and citation exports still require regeneration and commitment in
this downstream repository. The source tree for these catalogs is `ArkLib/`, including its research and test subtrees.
Catalog inclusion is not a production-proof or acceptance claim.

Edit the source of truth, not the output.

| Path | What it is | Edit directly? | Source of truth / refresh path |
| --- | --- | --- | --- |
| `CLAUDE.md` | compatibility symlink | No | Edit `AGENTS.md` |
| `ArkLib.lean`, `ArkLib/Downstream.lean`, `ArkLib/Extensions.lean`, generated Lake ownership block | canonical and classic production module surfaces | No | `./scripts/update-lib.sh`; verify with `./scripts/check-imports.sh` |
| `ArkLib/Research/ProximityGap/All.lean` | research import surface | No | `python3 scripts/update-research-lib.py` |
| `scripts/residual_census.json`, `docs/wiki/residual-census.md` | syntactic strict production residual inventory of `ArkLib/` excluding research and tests with source locations (heuristic labels, not a verified completion ledger) | Only the `> **Campaign addendum` blocks of the wiki page, which regeneration carries forward | `python3 scripts/residual_census.py --wiki-out docs/wiki/residual-census.md` |
| `.lake/` | build artifacts and cache | No | `./scripts/lake-locked.sh build`, `./scripts/lake-locked.sh exe cache get` |
| `website/blueprint/lean_decls` | referenced Lean declarations | No | official Lean blueprint post-parse callback over `website/blueprint/src/`; `scripts/blueprint-ci.py render` refreshes it in CI |
| `website/blueprint/web/`, `website/blueprint/print/` | generated blueprint output | No | `scripts/blueprint-ci.py render` or `./scripts/build-web.sh` |
| `website/blueprint/src/print.pdf` | generated blueprint PDF inside source tree | No | `scripts/blueprint-ci.py render` |
| `build/site/docs/` | copied API docs for the site | No | `./scripts/build-web.sh` |
| `dependency_graphs/` | generated dependency visualizations | No | rerun scripts under `scripts/dependency_analysis/` |
| `scripts/axiom_baseline.json` | kernel-level accounting of existing `sorryAx` debt | No | `./scripts/lake-locked.sh exe axiomsweep --update-baseline` after a complete locked build, only for verified closures or renames of existing debt. Baseline edits cannot authorize new debt. Native-trust taint prevents the update |
| `docs/kb/_generated/references.json` | normalized bibliography export | No | `python3 ./scripts/kb/sync_from_bib.py` |
| `docs/kb/_generated/lean-citations.json` | generated map from Lean files to cited keys | No | `python3 ./scripts/kb/extract_lean_citations.py` |
| `docs/kb/_generated/declarations.json` | local declaration catalog across the unified `ArkLib/` tree (file, line, kind, namespace, name, brief signature, docstring head) | No | `python3 ./scripts/kb/extract_declarations.py` |
| `docs/kb/_generated/dedup-report.md` | duplicate-candidate review aid (same-short-name groups + cross-file near-duplicate docstrings) derived from the catalog | No | `python3 ./scripts/kb/find_dedup_candidates.py` |

## Important Notes

- Give `scripts/dependency_analysis/generate_top_level_graph.py` a DOT output
  path distinct from the input JSON, including through symlinks and hard links.
  Existing destinations must be regular files. Directories and named pipes
  are rejected even for graphs with no edges.
- The generators use tracked source paths under `ArkLib/` and fail if untracked Lean files would be skipped.
  `git add` new paths before regenerating or running validation.
- The generator wraps any `public import` that would exceed 100 characters, placing its module
  name on an indented continuation line.
- After merging `main` into a branch that adds Lean files, rerun `./scripts/update-lib.sh` and
  stage every changed production surface and generated Lake ownership block; regenerate the
  research surface too when its inputs change. Resolving an umbrella conflict with only one
  side can omit modules. The canonical upstream inventory uses the
  [current file headers](module-system.md#the-canonical-file-shape); retained classic extensions
  keep their separate Lake target and source format.
  Keep compile-time canaries in the mirrored `ArkLib/Tests/` path, where `lake test` checks them
  without exporting test helpers through the production umbrella.
- Run `uv run --no-project --python 3.12 python ./scripts/kb/regenerate.py` when bibliography or
  Lean citations change. Commit the tracked indexes and any new cited-paper pages or source
  metadata it scaffolds. Declaration and dedup catalogs remain ignored local outputs.
- The read-only KB workflow checks regeneration on relevant pull requests and pushes to `main`
  and supports manual dispatch. When an index or scaffold is stale, regenerate it in the branch
  that changes its inputs.
- Keep generated KB indexes and reports on regular files. Citation extraction ignores
  non-file paths ending in `.lean`. The review context resolves inferred keys against
  the current bibliography before printing links.
- Use a separate, unlinked regular file for build timing metadata. The generator
  refuses the Lake manifest itself, symlinks, hard links and special files.
- A tracked Lean module name cannot contain a line break or a closing `»`.
  Rename such files before regenerating the import lists.
- Run navigation injection and reversion on real directories and regular HTML
  files. Both commands reject symlinked roots, subdirectories and pages. A failure
  can leave other, valid pages updated. Correct the reported paths and rerun.
- The research site export verifier checks that each referenced `/_next/` asset
  resolves to that path on the canonical site and exists in the local export.
- Generated site and blueprint output are for review and deployment, not authoring.
- If a path looks derived, confirm its source of truth before editing it.

## Reusing local documentation caches

The pinned local doc-gen4 backend stores collected module data in
`docbuild/.lake/build/api-docs.db`. The `docbuild/.lake/build/doc-data/` files include completion markers and
build traces. A bibliography change can invalidate dependency `docInfo` facets as well as
ArkLib's own docs, so a warm Lean build can still need substantial documentation regeneration.
When reusing a completed documentation cache between matching dependency/bibliography snapshots,
wait for all documentation writers in both the source and destination to finish. Take a
consistent SQLite backup, including committed WAL pages, together with its matching module/core
`doc-data/` artifacts and bibliography data.
HTML generation has separate `*.docs_built` and
`*.docsHeader_built` completion files, with matching `.hash` and `.trace` files. For an identical
source snapshot, copy their HTML, static assets and `doc-manifest.json` too, or omit/quarantine
those exact HTML-marker families so doc-gen4 regenerates local outputs. Invalidate those HTML
markers when source content or the root-module set changes, even if old HTML exists, to ensure
a fresh rendering and index from the updated database. Preserve the module/core `*.doc` markers
and bibliography data; broad `*.doc*` invalidation discards the reusable module-data cache.
Completion markers alone supply neither database rows nor HTML/static files.

Use isolated writable caches for concurrent builds. Copied Lean traces can retain absolute source
paths from the former worktree. When changing source after relocation, check that affected module
traces refer to the current source path; stale foreign inputs can leave an incompatible compiled
module in use. With all writers stopped, quarantine those affected module traces and rebuild them
from the current source. Do not rewrite generated trace metadata. For a stack of related slices,
retaining one worktree path allows later validation runs to reuse completed artifacts without
concurrent writers.

A copied documentation database can also retain retired module rows. Its global name lookup can
then mix obsolete and current declaration documentation even when the generated module manifest
matches the current imports. Check affected declaration pages against their source, including
structure fields. Use a matching clean snapshot or regenerate the database with the pinned backend.
If using its module-deletion API to prune an isolated, backed-up copy, first prove each module is
absent from both source and registered files and that no retained module imports it. Verify database
integrity, foreign keys and unchanged retained rows before installing the consistent snapshot.
Before rerendering, quarantine each retired module's `declaration-data-{module}.bmp`,
`backrefs-{module}.json` and stale pages, along with the exact HTML completion markers. The backend
merges those per-module index and backreference files independently of its current import/database
closure. Preserve current module/core data. Overlay site assembly can retain removed pages, so
check its copy too. Do not patch rendered HTML or trace data.

## Local knowledge-base catalogs

`declarations.json` and `dedup-report.md` are ignored local outputs. On a fresh
checkout, `python3 scripts/kb/check_generated.py` materializes both from the current
Lean sources before checking and linting the knowledge base. Tracked bibliography
and citation exports still require committed updates. If either catalog is tracked
(on an older branch), the checker continues to reject stale contents.

The KB workflow checks both tracked changes and newly scaffolded paper/source
files with `git status --porcelain --untracked-files=all`. A plain `git diff` misses
new paper stubs and can incorrectly pass after regeneration. Ignored local catalogs
are intentionally excluded from this commitment check.

## Running research probes

Run each probe with its documented arguments. Fixed-input probes reject stray
arguments before computing a result. For example, run
`python3 scripts/probes/fourth_order_lists/repeated_derivatives.py` with no
arguments. An extra flag or positional value prints usage on standard error
and exits with a nonzero status before the computation starts.

Run `python3 scripts/probes/fourth_order_lists/extended_higher.py` and
`python3 scripts/probes/fourth_order_lists/half_tilted_trace.py` without arguments
and with Python assertions enabled. To select a different supported agreement
count for the first probe, import `extended_higher` and call `verify(A=...)`
with an integer from 722382500 through 722385000.

The Sum-check, toy-problem and FRI extractor
runtime checks also take no arguments. Use a plain seed file for
`scripts/probes/sixteen_lines/star_verify.py SEED_FILE`. Keep generated reports
separate from Lean sources and use ordinary files for outputs.

Run `python3 scripts/probes/g316_antipodal_closed_formula.py` without arguments
to compare the antipodal formula with the brute-force model. The probe writes
`arklib-reports/g316_antipodal_closed_formula.out` under the system temporary
directory. Extra arguments stop the probe before it opens the report, so a
previous report can remain after a failed invocation.

Some fixed-input probes read from the working directory. In
`scripts/probes/transfer_norms/`, run `python3 theta_norms.py` from a directory
containing the scan data, including `scan16_a.json` and `scan16_b.json`.
The cross-check `python3 cmp16.py` requires `./penc` for a full run.
Use `python3 cmp16.py --help` to check its invocation without launching the enumerator.
Abbreviated help flags such as `--he` are rejected.

Use the exact number of positional arguments shown by each probe. For
example, `transfer_norms/scan16.py LO HI DEGREES OUTNAME` takes a
comma-separated list of distinct degrees from 2 through 5. Both this scan
and `transfer_norms/verify_lemmas.py` read `char0_pencils16.json` from the
working directory. Use `verify_lemmas.py --help` without the data file.

From the repository root, try these small runs.

```bash
python3 scripts/probes/fourth_order_lists/order2_search.py 2 246 common 10
python3 scripts/probes/transfer_point_counting/tpc_deg2.py 8 17
python3 scripts/probes/transfer_wall_referee/census_small_p.py 8 2 17
python3 scripts/probes/probe_fsmf_predecessor_m10_threeline.py --help
```

The order-2 search accepts `common` and `tiered` modes. For the two
finite-field examples, supply a power of two N and primes congruent to
1 modulo N. The m=10 probe samples by default. Pass `--full` to run the
complete census.

Under `scripts/probes/audits_2026_11_28/`, both `ctx.py` tools take a regular
expression, a nonnegative context width and optional file paths.
Run `python3 l16/closure16.py ROOT START [START...]` with the repository
root and at least one existing dotted Lean module name. The scanner follows
local ArkLib imports including `import all`. Its text matches are a review
aid. Use Lean to check actual theorem dependencies.

Run `python3 scripts/probes/audits_2026_11_28/tools/namecheck.py FILE [ARKLIB_DIR]`
to list possibly missing Lean names. A nonempty `NAMECHECK_ROOTS` overrides
all discovery and the positional directory. Separate directories with the
platform path separator. Every explicitly selected root must be a directory,
even with a warm cache. An absent or empty cache is rebuilt and replaced
atomically. Use a separate `NAMECHECK_CACHE` file for each set of roots,
and remove it after editing declarations to force a fresh scan. The output
is heuristic. Verify findings with Lean.

## Research evidence retention

Research evidence lives in `scripts/probes/` and `docs/research/`. The root
scratch and personal research directories were removed during the repository
layout cleanup. Their eight unique files were relocated, including the original
byte-preserved Lam–Leung source extraction and standalone finite-field witness.
The unbuilt witness lives under `scripts/probes/lean/`; it is not a production
theorem. See [repository layout](repository-layout.md) for the move map.

Neither absence from CI nor a missing filename mention establishes that an
experiment's conclusions were distilled elsewhere. Review claims before deleting
remaining evidence.

Run `python3 scripts/kb/audit_probe_retention.py --output /tmp/probe-retention.json`
from a clean snapshot with every tracked file present (use a fresh worktree if
local deletions are pending). Choose a new path or a regular file with a
single hard link. Keep the output outside the retained evidence directories.
The inventory command rejects symlinked outputs, directories and named pipes
before scanning the tree. It creates new output files exclusively and checks
an existing file again before truncating it. It reads working-tree contents
and fails if a tracked file is missing.
It does not reconstruct deleted files from Git.
It produces a tracked-file inventory with byte counts, SHA-256 fingerprints, and direct
filename-reference pointers from the current tree. It does not run the probes or
certify their mathematical claims. All entries have an explicit retain disposition;
manual claim-level review is required before any future deletion. Keep this large
inventory local and regenerate it when reviewing a proposed removal.

### Retained archives with superseded wording

Retained `_out_*.txt` archives are kept byte-for-byte, because their SHA-256
fingerprints are pinned by the retention receipts in `docs/kb/audits/`. Some archive
prose has since been corrected in the producer and the receipt. Cite the receipt,
not the archive's own summary lines, for these (2026-10-28 audit, T48/T45):

- `scripts/probes/_out_g94_jacobi_cocycle_metric.txt`: the introduction calls
  `gamma2_norm` "the smallest chaining gauge value". It is the cost of the chosen
  greedy nets at the least legal rescaling, an upper bound on the infimum over
  admissible nets (`docs/kb/audits/g94-greedy-cost-correction-2026-09-06.md`).
- `scripts/probes/_out_326_overdet_incidence_max_stronger_decoupling.txt`: the final
  summary says the tight-chain margins grow "quadratically"; they grow cubically
  (`docs/kb/audits/probe-retention-incidence-archives-2026-09-06.md`).
- `scripts/probes/_out_324_dyadic_wall_floor_depth4.txt`: the header claims a
  "UNIVERSAL" floor and strict improvement over depth three at every `m ≥ 2`. The
  replay covers the finite range `m = 2..199`, and at `m = 2` both maxima equal `9`,
  so strict improvement starts at `m = 3`
  (`docs/kb/audits/probe-retention-dyadic-floors-2026-09-06.md`).
- `scripts/probes/_out_466r10_transfer_skeptic.txt`: section (B) treats the
  primitive-generator shift as the dyadic tower step and reads one mixed-moment
  equality as an independence test. Both readings are superseded
  (`docs/kb/audits/probe-retention-transfer-2026-09-06.md`).
- `scripts/probes/_out_w11_c3_kill_n16.txt`: the two stage verdicts and the summary
  header ("C=3 KILLED", "C=3 KILL SUMMARY") divide a certified spread lower bound by
  a searched monomial lower bound. That ratio is only a comparison with the searched
  baseline; no monomial upper bound is proved, so C=3 is unresolved at these cells.
  The producer now prints "spread exceeds 3x searched baseline; C=3 unresolved"
  (`docs/kb/audits/w11-search-verdict-correction-2026-09-06.md`; 2026-10-28 audit,
  T127).
- `scripts/probes/_out_g92_n32.txt` and `scripts/probes/_out_g92_n16.txt`: the
  "C=3 VIOLATED (in evidence)", "C=2 violated" and "[C=3 VERDICT]" lines are the same
  ratio of two search lower bounds. The n=32 C=3 claim is retracted in-tree:
  `ArkLib/Research/ProximityGap/Frontier/_G101FMonomialBaselineGrowth.lean` certifies a
  monomial baseline of at least 8 at n=32, a=11, so the best ratio known there is
  23/8. In the n=16, k=2, q=65617, a=5 row the winning "spread" `x^0+1*x^4` is the
  `x^4` monomial class modulo the code (worstBad is invariant under codeword
  translation and scaling), so its count 48 shows the searched monomial baseline 37
  is incomplete. The producer `probe_g92_spread_excess_c3.py` now drops such
  translates from the spread class and reports search separations as "C unresolved"
  (2026-10-28 audit, T127).

Exit codes recorded in dated receipts describe those historical runs, not fresh
audit replays. A receipt whose recorded source hash differs from the current file
certifies only that historical source.
