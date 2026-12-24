# ArkLib Agent Guide

Lean 4 formalization of SNARK-related theory, interactive oracle reductions, and proof systems.
Start with [`README.md`](README.md) for project overview.

`AGENTS.md` is the canonical root guide. `CLAUDE.md` is a symlink to this file.

## Repository destination — never submit to upstream ArkLib

**NEVER push branches or commits to `Verified-zkEVM/ArkLib`, and NEVER open pull
requests against that repository, including through a personal fork.** All work
for this project must be pushed to `SlopDotCash/proximityprize`, and all pull
requests must target `SlopDotCash/proximityprize`.

Check the actual push URL and PR base repository before publishing; do not rely
on a remote name or GitHub's inferred fork parent. Historical references to
"upstream", upstream carve-outs, or ArkLib contribution plans do not authorize
submitting changes there. Upstream sources may be read for comparison only.

## Canonical ArkLib and downstream extensions

ArkLib's upstream implementations, module system, toolchain and dependency pins are the
authoritative library foundation. The pinned source inventory and the downstream extension
boundary are documented in [`docs/wiki/upstream-integration.md`](docs/wiki/upstream-integration.md).
Do not restore an older downstream implementation over a canonical module to fix an importer.
Port the caller or add a compatibility theorem in the extension layer instead.
Preserve the upstream merge parent when publishing an integration: use a merge commit for
the downstream PR, and verify the pinned upstream revision is an ancestor of downstream `main`.
Do not squash or rebase an upstream integration.

Canonical ArkLib files use `module`, `public import`, and `@[expose] public section`.
Their generated umbrella re-exports the complete canonical library. The classic downstream
extension and Research libraries have separate Lake ownership and validation; they must not
be imported by canonical ArkLib modules. Preserve the downstream contribution licensing and
the source of inherited upstream admissions when integrating another snapshot.

## Fast Start

1. For a convenient routine check, start with `./scripts/validate.sh`.
2. On a cold clone, run `./scripts/lake-locked.sh exe cache get` first.
3. If you add, rename, or delete files under `ArkLib/`, `git add` new paths before validation.
4. If you also want Lean style linting, run `./scripts/validate.sh --lint`.
5. For docstring or docs work, `./scripts/validate.sh --docs` is a convenient add-on check.
6. Only build site or blueprint output when touching `website/blueprint/` or `website/library/`:
   `./scripts/validate.sh --site`.

## Where To Work

- `ArkLib/Data/` - reusable math, coding theory, polynomials, and supporting definitions.
- `ArkLib/OracleReduction/` - core IOR abstractions and security theory.
- `ArkLib/ProofSystem/` - protocol formalizations built on the core.
- `ArkLib/Commitments/` - commitments and opening arguments.
- `ArkLib/ToMathlib/` - local mathematical extensions; publication follows the repository destination rule above.
- `ArkLib/Extensions/`, `ArkLib/Compatibility/` - retained downstream APIs.
- `ArkLib/Research/ProximityGap/` - campaign Lean modules; preserve the research import boundary.
- `ArkLib/Tests/` - acceptance clients, built separately by `lake test`.
- `docs/research/proximity-gap/` - campaign guides, dossier, disproof log and archive.
- `website/` - all website sources; `website/blueprint/src/` holds the bibliography and exposition.
- `scripts/` - repo utilities.

## Guardrails

- Check the [PR limit](CONTRIBUTING.md#open-pr-limit-and-automated-submissions) before
  starting and again before submitting. Coordinate all agents working for the same author.
- **NEVER push branches, tags, or commits to `Verified-zkEVM/ArkLib`, or open pull requests
  against that upstream repository.** The only authorized push and pull request destination
  for this project is `SlopDotCash/proximityprize`. Verify the actual remote URL before every
  push and explicitly use `--repo SlopDotCash/proximityprize` when creating PRs with `gh`;
  never rely on GitHub's fork/upstream default. This rule applies to all sub-agents too.
- Never run bare `lake build` / `lake exe cache get` when other agents may be building on the
  same machine: use `./scripts/lake-locked.sh build <targets>` (and
  `./scripts/lake-locked.sh exe cache get`). It serializes builds per checkout, caps
  machine-wide build concurrency, and auto-repairs a missing mathlib olean cache before
  building. Unserialized concurrent builds corrupt `.lake` artifacts and silently fall back to
  compiling Mathlib from source. See
  [`docs/wiki/quickstart.md`](docs/wiki/quickstart.md).
- Lean defaults: `autoImplicit = false`; the long-file linter cap is `1500` unless a file opts
  out locally.
- `ArkLib.lean` is generated; do not hand-edit it.
- Edit source, not derived output such as `.lake/`, `website/blueprint/web/`, `website/blueprint/print/`,
  `dependency_graphs/`, or `website/library/docs/`.
- Pre-existing `sorry` blocks exist in active formalizations; distinguish existing gaps from new
  regressions.
- If a PR changes commands, repo structure, generated outputs, or the website/blueprint/citation
  workflow, update the matching page in [`docs/wiki/`](docs/wiki/README.md) in the same PR.
- Promote recurring agent learnings into [`docs/wiki/`](docs/wiki/README.md); do not let stable
  guidance live only in ephemeral notes.

## Active Challenge: Proximity Gap Grand Challenge (#164)

If you are working on the Proximity Prize / proximity-gap formalization (standalone issue #164,
successor to the historical ArkLib campaign), read the dedicated agent guide **before** touching
that cone — it has the build recipe you need to avoid clogging the machine:

- [`docs/research/proximity-gap/CLAUDE.md`](docs/research/proximity-gap/CLAUDE.md)
  (`CLAUDE.md` there is a symlink to `AGENTS.md`): build/concurrency/honesty rules,
  the standalone #164 control plane, historical campaign ledger, substrate API map, references,
  and pitfall catalogue.
- **Fast iteration (mandatory):** that cone is ~3,500 files (3,483 `.lean` as of 2026-07-01);
  `lake build` traces a 3000+-job graph
  (~2-3 min even no-op) and takes the build lock (serializes all agents). Instead run
  `scripts/pg-warm.sh` ONCE (pre-builds the substrate oleans), then iterate per-attempt with
  `scripts/pg-iterate.sh <file>` (= `lake env lean`, ~30-75s, **no lock → fully parallel**).
- **Start here:** `docs/research/proximity-gap/DOSSIER.md` for the current standalone
  control plane and post-v3 result ledger, then
  `docs/research/proximity-gap/frontier.md` and
  `ArkLib/Research/ProximityGap/PROXIMITY_PRIZE_WORKBENCH.lean` §5 for the detailed lane history and substrate.
- **Open-residual map (whole project):**
  [`docs/wiki/residual-census.md`](docs/wiki/residual-census.md) — the generated census owns
  current counts and audited provider statuses. The "named residual" convention is modularity,
  not incompleteness, and the strict syntactic census is not the production-theorem completion
  ledger.

## Repository layout

Keep Lean sources in `ArkLib/`, prose in `docs/`, tools and probes in `scripts/`,
and website sources in `website/`. Do not recreate personal research or scratch
folders at the root. See [`docs/wiki/repository-layout.md`](docs/wiki/repository-layout.md)
for the move map and evidence homes. The layout gate checks tracked paths.

## Deeper Docs

- [`docs/wiki/README.md`](docs/wiki/README.md) - hub and maintenance rules.
- [`docs/skills/README.md`](docs/skills/README.md) - reusable cross-cutting workflows.
- [`docs/wiki/quickstart.md`](docs/wiki/quickstart.md) - commands and validation.
- [`docs/wiki/repo-map.md`](docs/wiki/repo-map.md) - structure and module routing.
- [`docs/wiki/generated-files.md`](docs/wiki/generated-files.md) - source-of-truth rules for
  derived outputs.
- [`docs/wiki/blueprint-and-citations.md`](docs/wiki/blueprint-and-citations.md) - blueprint,
  references, and citations.

## Canonical Project Docs

- [`README.md`](README.md) - project overview.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) - style, naming, docstrings, citations, and large
  contributions.
- [`docs/project/roadmap.md`](docs/project/roadmap.md) - planned directions.
- [`docs/project/background.md`](docs/project/background.md) - background references.
