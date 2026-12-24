# Quickstart

## Downstream integration and build ownership

This checkout merges the canonical ArkLib library with Proximity Prize extensions.
The authoritative upstream revision and module inventory are recorded in
[`scripts/arklib-upstream.json`](../../scripts/arklib-upstream.json). The default
build includes `ArkLib`, the classic downstream `ArkLibExtensions`, the research
library `ResearchProximityPrize`, and `ProximityPrizeExtensions`. Existing ArkLib
imports remain valid; downstream declarations extracted from overlapping modules
live under `ArkLib/Extensions/` and import the authoritative definitions.

Use `./scripts/lake-locked.sh build <targets>` and
`./scripts/lake-locked.sh exe cache get` for local builds and cache fetches. The
wrapper serializes each checkout and limits builds across the machine. Keep this
checkout's Lean 4.35 dependencies separate from older Lean 4.30 build artifacts.
These locks limit Lake invocations; they do not set the compiler-worker pool within each build.
On a cold checkout, fetch the cache before building. For repeated research proof
iteration, use `scripts/pg-warm.sh` once and `scripts/pg-iterate.sh <file.lean>`.
The warm-up script prints the full build log on failure and preserves the build exit status;
successful runs show only the final two build lines. The iteration wrapper trusts the compiler
exit status for errors and checks actual admission warnings, printed axiom dependencies,
and the repository's forbidden-token policy. Words such as `errors` or `sorry` in filenames
or benign messages do not cause failure. The project build and kernel audit provide the
declaration-level checks that single-file iteration cannot generate automatically.

`scripts/validate.sh` combines the canonical upstream compile-time acceptance,
runtime, style, warning, and probability-retirement checks with downstream Python
regressions, proof-source gates, flagship axiom checks, both module boundaries,
and generated-KB checks. The import gate first verifies canonical file provenance
and the complete local import graph with `scripts/integration/check_consolidation.py`;
this requires the pinned upstream revision in the local Git object database.
CI checks out full history for that verification. Supplemental theorem workflows also run the
proof-source gate and a locked package build of their leaf before direct, explicitly
`-DautoImplicit=false` axiom-report checks. `--lint` additionally applies the existing style baseline
to classic downstream modules. `--axioms` runs the canonical kernel-level axiom
regression sweep. Upstream-inherited proof debt is recorded explicitly; a successful
integration check does not constitute closure of an open research theorem.
ArkLib proved the ten previously inherited tuple placeholder theorems. The pinned
[`scripts/upstream-source-policy.json`](../../scripts/upstream-source-policy.json) records
an empty placeholder exception list. The source precheck also rejects proof-as-sorry
and kernel-skip debug options in live Lean source or `lakefile.toml`.
Run `uv run --no-project --python 3.12 python scripts/forbidden_tokens.py` for the
full source precheck. Pass files or directories to check a focused scope.

Inherited sorry entries normally require the exact upstream file. A reviewed
`downstream_adaptations` entry may fill another declaration in that file while retaining an
unchanged admitted constructor. Such a retained hole additionally needs its original full name,
exact stripped-command hash, reviewed current file hash, and pinned upstream Git blob. Each
census token must remain inside that exact command; new or changed admitted commands,
copied declarations, and tokens outside the unchanged command remain errors.

Stage new source paths, run `scripts/update-lib.sh` and
`scripts/update-research-lib.py`, and commit the generated module surfaces.
Never push or open pull requests to `Verified-zkEVM/ArkLib`; the publishing
destination is always `SlopDotCash/proximityprize`.

This page is the recommended agent playbook for commands and validation.
Use it as the main guide for routine local checks.

## Python tooling

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) for
all repository Python entry points, including validation scripts and CI.
CI uses uv 0.13.6. The uv commands below select Python
3.12; uv downloads it if needed. Run them from the repository root.
These checks use only the standard library. `--no-project` runs them without
installing a Python package or creating a project environment.

## Checking whitespace

Run `bash scripts/lintWhitespace.sh` to check Lean sources under `ArkLib/`.
When the tree contains symlinks, the check uses Python 3 to follow targets
within the repository. It reports broken links, cycles and paths outside the
repository. The `-i` fixer refuses a linked tree before editing any files.

## Dependency versions

Before a large contribution or a forward-port, fetch the intended upstream remote and
compare your branch with its merge target (`git log HEAD..origin/main --oneline`,
`git diff HEAD origin/main -- lean-toolchain lakefile.toml lake-manifest.json`).
Review intervening API additions before writing replacement infrastructure. If the
checkout contains unrelated work, use a separate worktree for the forward-port and
leave that work intact.

`lean-toolchain` names the Lean release. `lakefile.toml` declares the direct dependency
revisions; Mathlib and PolyFun arrive through those packages. `lake-manifest.json` records the
exact resolved revision of every package, so read it, not this page, for the current versions.
Dependency updates normally use CompPoly and doc-gen4 release/patch tags matching ArkLib's Lean
toolchain, and an exact VCVio commit reachable from upstream `main`. An unreleased CompPoly fix may
use a documented exception in the dependency PR body: state why the matching release is
insufficient, link the upstream change, and identify the actual merged commit used. Preserve this
rationale when rebasing or rewriting that PR; the manifest alone does not explain it. Do not invent
a release tag or assume a PR head will be its eventual merge revision.

A side-branch dependency pin is for a **draft integration PR only**, with the upstream PR and a
repin-before-merge obligation recorded. After upstream merge, use the actual post-squash/rebase
commit or published tag, update the manifest normally, rebuild and run full validation, and rebase
and revalidate dependent PRs. A draft's successful check against a side-branch SHA does not waive
this merge condition.

## Dependency validation

The dependency-upgrade PR author records the upstream change, resolved revision and any release
exception in the PR body. A maintainer verifies the actual pins, rebased dependents and fresh
validation before merging. After upstream merge, edit `lakefile.toml` to the verified merged
revisions or matching tags, then resolve and validate normally:

```bash
lake update VCVio CompPoly
lake exe cache get
./scripts/validate.sh --axioms
```

`lake update` intentionally resolves dependency refs again. To reproduce an existing lock, run
`lake build` to materialize its recorded commits; do not update just to load that graph.
Review current-API references when changing dependencies. Prefer owning module names for library
routing; preserve immutable paper/source snapshots only as explicitly labelled provenance.

A newer PolyFun revision must be validated against VCVio
before ArkLib can adopt it, so a VCVio bump and its PolyFun revision move together.
ArkLib uses native measures throughout its probability statements; the
[migration ledger](../design/native-measure-ledger.md) records the conversion and upstream API map.
Validate a changed dependency set with `./scripts/validate.sh --axioms` before merging.

## Build artifacts and focused checks

Run each check on a coherent source and dependency graph with the intended toolchain and
`lake-manifest.json`. Verify that every imported module, including transitive dependencies,
resolves to its intended source revision. Let Lake rebuild dependencies in order for that graph;
do not switch revisions or replace imported outputs through unrelated concurrent work while checks
run. After changing source or dependency revisions, run `lake build` and the required validation
on that graph; cached artifacts from another revision do not validate it.

For focused checks, prefer `lake build ArkLib.Path.To.Module`. A direct `lake env lean` invocation
does not inherit the package's Lean options or build-time source-policy plugin. In particular,
a probe using default `autoImplicit` can accept an undeclared parameter that the project rejects.
`pg-iterate.sh` passes `-DautoImplicit=false` explicitly to match the package policy.
It checks the file against the source policy and audits any axiom reports it emits.
Compilation failures, admission warnings, and unapproved reported axioms fail the check.
Treat such a probe as provisional until the source passes the project build.

### Rechecking merged modules against current sources

`pg-iterate.sh` trusts the compiled modules in the shared cache. That cache is written by
every checkout that links to it, so a compiled module there can come from another branch's
version of a source, and an import can change after its importer was checked. In both cases a
file passes there and still fails against the current sources. A CI run on `main` is also
cancelled whenever a newer commit arrives. To recheck a range of merges without a Lake build
and without the build lock:

```bash
./scripts/audit-changed-modules.py <base-commit> --lake /path/to/.lake --jobs 4
```

`<base-commit>` is a commit whose build is trusted, such as the last one with a completed CI
run. The tool selects every tracked research or prize-test module that changed since then,
including staged and working-copy edits, and every such module whose cached compiled module
was built from a different source text. It reads that from the source hash Lake records in
the module's `.trace` file. It then adds any research dependency of a selected module that
has no compiled module, and every module that imports a selected one. The selection is
compiled in dependency order. The research umbrella, the workbench and the library root are
included, so they compile last. Files that the umbrella leaves out and nothing imports are
skipped.

Compiled modules go to a private mirror; the shared `.lake` is read and never written. Each
run gets a new subdirectory under `--work` with its summary, logs and mirror. The `logs/`
tree mirrors each source path with a `.log` extension. For example, `ArkLib/Foo.Bar.lean`
writes to `logs/ArkLib/Foo.Bar.log`, distinct from `logs/ArkLib/Foo/Bar.log`.
To check `main`
repeatedly, pass `--keep DIR` instead. The directory is then used in place by one run at a
time. Before compiling or sweeping axioms, the audit refreshes the mirror links for
the selected `--lake` cache. Links to modules and sidecars absent from that cache
are removed. The audit leaves the shared cache intact.

A kept run reuses private outputs when their source, resolved cache path, toolchain
pin and dependency manifest still match. It also compares file identity, size and
timestamps for each direct ArkLib import's compiled files in the shared cache.
Replacing one rebuilds the affected private clients and their importers. The first
run with an older source-only record rebuilds that module once. Failed modules
are retried, and the audit can resume after an interruption. Use a fresh `--work`
directory if package contents changed outside the pins or the audited trees changed.

Add `--axioms` to finish with the repository's axiom sweep (`scripts/AxiomSweep.lean`) on the
covered modules, read through the same mirror. It lists every declaration that depends on
`sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. On the
whole research library this takes about a minute. `lake exe axiomsweep --check` remains the
gate for the full library and its baseline.

Exit status 1 means a module failed, timed out, was blocked by a failed import, or imports a
module with no source file, that the cache replaced a module the run relied on, or that the
axiom sweep listed a declaration. The tool
does not rebuild sources outside those trees. It reports the ones that changed since the base
commit and the cached modules there that were built from another source text; importers of
the latter were checked against that other version. This is a direct `lean` run: the
build-time plugins and Lake's linter options do not apply, and the project build stays
authoritative.

When agents are running a shared shell script, replace that script atomically through a temporary
file and rename, or coordinate a boundary with no new invocations. An in-place rewrite can shift
byte offsets in an existing Bash reader after a long command returns, causing a spurious syntax
failure. Rerun any interrupted wrapper; compiler and package-build results remain authoritative.

The September 4 baseline in `docs/design/00-current-status.md` records the original typed
interaction implementation train, not the current package versions.

## Recommended Validation

Install the Python regression dependencies in your active virtual environment first
(Python 3.12, the version CI uses; older interpreters are not tested):

```bash
python3 -m pip install -r scripts/requirements-validation.txt
```

CI installs the same pinned dependencies on Python 3.12 before running the validation wrapper.
For a convenient routine check, run:

```bash
./scripts/validate.sh
```

CI runs the validation wrapper for pull requests targeting `main`. Deleting a gate input
or moving it into a documentation path still runs the same checks.

On a cold clone, fetch precompiled dependencies first:

```bash
./scripts/lake-locked.sh exe cache get
./scripts/validate.sh
```

Validation also runs the native-probability retirement fixtures and
`lake exe retiredsweep --require-empty`. This gate rejects direct retired API references in
ArkLib declaration types and bodies, without a baseline exception. See
[probability conventions](probability-conventions.md) when porting an older branch.

## Validation By Change Type

### Existing Lean files only

```bash
./scripts/validate.sh
```

### Added, renamed, or deleted files under `ArkLib/` or `ArkLib/Research/ProximityGap/`

```bash
git add path/to/newfile.lean
./scripts/validate.sh
```

`./scripts/update-lib.sh` and `python3 scripts/update-research-lib.py` require new Lean
files in their source trees to be staged. If no tracked, non-excluded research
modules remain, the research generator exits with an error and preserves `All.lean`.
`./scripts/check-imports.sh` runs both generators
and verifies that the committed import surfaces match the tracked source.

### Reproducing the December 16 research probes

Run the lane 13 drivers in order. Set `L13WORK` to an absolute scratch
directory (default `$HOME/l13work`) and compile
`scripts/probes/s16_l13_syz_census.c` as `$L13WORK/census` with GCC and
`-O2 -fopenmp`. Run `scripts/probes/s16_l13_syz_census_extra.sh` before
`scripts/probes/s16_l13_char0_queue.sh`. These long runs replace their
recorded outputs in `scripts/probes/`. The queue requires the larger dumps
and stops if any listed triple disagrees during verification.

For lane 22, `bash scripts/probes/s16_l22_run_sweeps.sh` builds the
comparison binary with GNU C++ and OpenMP and runs the sweeps from the
checkout root. Run `scripts/probes/s16_l22_domain_compare_run.sh` with the
same `L22WORK` (default `$HOME/l22work`) or pass the compiled
`domain_compare` path as its first argument.

### Compile-time acceptance tests

Place examples and regression tests under `ArkLib/Tests/`, mirroring the production module path.
Run `lake test` to build them; `./scripts/validate.sh` runs this target by default and rejects all
test warnings, including admissions. Stage new tests so source linting and the trust inventory
include them. Production modules must not import tests.

When `scripts/check-warning-log.py` receives `--source-inventory`, a malformed
or excessively nested JSON file fails the check with a source inventory diagnostic.

The focused Interaction workflow runs on pull requests, including stacks with a feature
branch as the base. It compiles the canonical `ArkLib/Interactive/` and
`ArkLib/ProofSystem/Sumcheck/` modules and their counterparts under `ArkLib/Tests/`,
rejecting warnings in those four trees. It also compiles both `Interaction/` and
`Interactive/` under `ArkLib/Extensions/`, the canonical `ProofSystem/Batching/`
modules, the downstream `ProofSystem/Sumcheck/` extensions and the batching tests. Run the full validation
and axiom checks before merging to `main`. The semantic acceptance requirements live in
[`../design/01c-access-execution-contract.md`](../design/01c-access-execution-contract.md).

### Lean source-policy checks

```bash
lake exe lint-style
```

`./scripts/validate.sh` runs this gate by default. The Lean executable scans every module imported
by `ArkLib.lean` and every tracked `ArkLibTest` module, parses import headers with Lean itself, and has no exception file. It allows
project-specific mathematical Unicode notation, while rejecting invisible controls, bidirectional
controls, and nonstandard space characters that can conceal source changes. It also rejects
blanket package-root imports. The normal `lake build` loads ArkLib's Lean syntax-tree plugin, which
rejects source-level linter suppressions in their actual parsed context.
The four default libraries and `ArkLibTest` also load a separate syntax-tree
plugin that rejects Lean's admitting `stop` tactic. It accepts ordinary
`stop` names and catches tactics inside warning-suppression commands.
`scripts/test-lint-plugin.sh` runs the syntax-policy fixtures.
Build optional modules owned by those libraries explicitly to run the check.
Direct `lake env lean` and `pg-iterate.sh` run without the build-time plugins.

The header policy understands the Lean module system, so `module`, `public import`, `meta import`
and `import all` all parse, and it pins the canonical header order every file under `ArkLib/`
follows. See [`module-system.md`](module-system.md).

If the task is specifically Lean warning cleanup, follow
[`../skills/fix-lean-warnings.md`](../skills/fix-lean-warnings.md).

### Checking proof reuse

[ProofDependencies.lean](../../scripts/ProofDependencies.lean) is an optional check for
a theorem expected to reuse a specific result. Run it on trusted compiled modules.
For example, save this as `/tmp/decoder-dependencies.json`.

```json
{
  "requirements": [{
    "module": "ArkLib.Extensions.Data.CodingTheory.ReedSolomon.HiddenDerivative.RootFinding.FastTaylor.FiniteRecurrence",
    "theorem": "ReedSolomon.HiddenDerivative.FastTaylor.FiniteRecurrence.System.coeff_eq_zero",
    "mustDependOn": [
      "ReedSolomon.HiddenDerivative.FastTaylor.FiniteRecurrence.System.length_through"
    ]
  }]
}
```

```bash
./scripts/lake-locked.sh build ArkLib.Extensions.Data.CodingTheory.ReedSolomon.HiddenDerivative.RootFinding.FastTaylor.FiniteRecurrence
lake env lean --run scripts/ProofDependencies.lean /tmp/decoder-dependencies.json
bash scripts/test-proof-dependencies.sh
```

The checker follows proof bodies, reports paths to required constants, drops unused
bindings and blocks indirect paths through the statement. A surviving reference can
still be irrelevant, and a definitional simplification can leave no reference.
Run the axiom sweep separately. The exit code is 0 for satisfied requirements, 1 for
a missing dependency or live proof gap, and 2 for invalid input or an import failure.

### Filling a `sorry`, or work that must stay axiom-clean

```bash
./scripts/validate.sh --axioms
```

This first runs `./scripts/test-axiomsweep.sh` — the executable fixture matrix under
`scripts/AxiomSweepTestFixtures/` that certifies the sweep tool itself (gate directions,
the native-trust floor, and the exit-code contract) — and then
`lake exe axiomsweep --check`: a kernel-level sweep of every `ArkLib.*`
declaration's axiom dependencies (the `#print axioms` information, library-wide) diffed
against the committed baseline `scripts/axiom_baseline.json`. It fails on *new* `sorryAx`
or non-standard-axiom taint, while reporting closed gaps without blocking cleanup.

A PR may be opened with unfinished proofs, but merging into `main` must not introduce new
`sorry`/`admit` or additional admitted proof debt. Compare the source and baseline diffs against
the canonical base; a baseline edit cannot make new debt mergeable, and closing another gap does
not offset a new admission. Refresh the baseline only for verified closures or renames of
existing debt, and commit that reviewed bookkeeping in the same PR:

```bash
lake exe axiomsweep --update-baseline
```

All three baseline lists are empty at the December pin. The
[integration record](upstream-integration.md) explains which proofs closed and which
existence statement now has an explicit prime supply hypothesis. Keep the lists empty
when adding new results.

Native-compiler trust
(`Lean.ofReduceBool`, `Lean.trustCompiler`, and the per-declaration
`…._native.<tactic>.ax_<n>_<n>` axioms that `native_decide`-style tactics mint) is held to
a zero-debt rule: no baseline edit can green it, and `--update-baseline` refuses to write
while such taint is present — remove the dependency instead.

CI enforces both the fixture matrix and the library regression check (see `ci.yml`).
It also runs `scripts/source-trust-audit.py` over every tracked Lean file under `ArkLib/` and `ArkLib/Tests/`.
That deterministic, comment/string-aware inventory reports source-only constructs that an
environment sweep cannot see reliably: admissions in examples or defaults/autoparams and
constructs in files outside the imported roots. Compare this inventory with the PR base when
checking for new admissions, for example with
`uv run --no-project --python 3.12 python scripts/source-trust-audit.py --base-ref origin/main` after fetching the canonical base.
The inventory complements the kernel sweep; neither a net count nor a refreshed baseline
substitutes for reviewing new source admissions. Working branches may still contain unfinished
proofs while their PR is under review.

### Docstrings, blueprint, or website changes

For prose-only docstring corrections or citation relocation, run the normal validation gate,
compile the changed Lean modules directly, and verify citation keys and links. Full API
documentation generation is optional for these edits; it also processes imported dependencies
and can be substantially slower than a warm Lean build.

When changing documentation rendering, build configuration, or generated API-page behavior, or
when a complete API preview is requested, run:

```bash
./scripts/validate.sh --docs
```

This prepares the separate `docbuild` package with the root dependency revisions and
copies the current bibliography. The rendering tools use the shared package cache.
For a focused API rebuild after preparation, use
`DISABLE_EQUATIONS=1 ./scripts/lake-locked.sh -d docbuild build ArkLib:docs`.

For website or blueprint output, run:

```bash
./scripts/validate.sh --site
```

`./scripts/build-web.sh` assembles the site in ignored `build/site/` from the
sources under `website/`. Rendering requires TeX Live (`latexmk` and the configured
engine), plus plasTeX and the leanblueprint plugin in one Python environment.
Provide the Python renderer dependencies with:

```bash
uv run --no-project --python 3.12 --with leanblueprint bash scripts/build-web.sh
```

Missing tools or outputs fail the build. See [blueprint and citations](blueprint-and-citations.md)
for the standalone renderer and CI workflow.

## Important Notes

- `./scripts/validate.sh` is the recommended convenience wrapper for routine local validation.
- By default it runs `lake build`, rejects non-`sorry` warnings in the canonical ArkLib inventory, runs the
  Lean-native source-policy gate, runs the compiled `toyproblem-runtime`, `hachi-runtime`,
  `sumcheck-runtime`, `fri-extractor-runtime`, `plonk-runtime` and `binius64-runtime` checks,
  runs the interpreter clients that define `main`, checks imports and documentation integrity,
  and lints knowledge-base inputs.
- The lower-level scripts remain valid when you only want one specific check.
- Ordinary validation checks the committed bibliography and citation indexes under
  `docs/kb/_generated/`; declaration and dedup catalogs are untracked local outputs.
- `scripts/build-project.sh` is a compile-only helper, not the convenience wrapper.
- `scripts/README.md` is the inventory of helper scripts.
- Only run docs and site builds when those surfaces are relevant; they are slower and more
  tool-dependent than normal Lean builds.
- Canonical style linting is always enforced; `--lint` additionally checks the maintained classic
  downstream style baseline.

## Checking axiom hygiene correctly

New declarations may depend only on a subset of `{propext, Classical.choice, Quot.sound}`.
Custom axioms, new admissions, and native-compiler trust dependencies must not merge (see
[Review and Merge Readiness](../../CONTRIBUTING.md#review-and-merge-readiness)). Two traps make a
naive check report success on something that should fail:

- **`#print axioms` is only meaningful for declarations that elaborated cleanly.**
  (`Lean.collectAxioms` does traverse both the type and the value, so a `sorry`-patched
  statement *does* report `sorryAx` — but a declaration that failed to elaborate outright may
  not exist to probe at all, and probing a *different*, successfully-elaborated declaration
  proves nothing about the broken one.) Check the file compiles with zero errors first; a
  belt-and-braces `(← getConstInfo n).type.hasSorry = false` assertion is cheap in sweep
  metaprograms. A silent `#print axioms` result on its own is not evidence the intended
  statement was proved.
- **A metaprogram sweep over the environment silently skips private declarations**, whose internal
  names are mangled. De-mangle with `Lean.privateToUserName?` before filtering by module, or the
  sweep will quietly under-report.

When reporting results, prefer "axiom-clean against the baseline" over "axiom-free", and state the
counting basis (public / source-level / all-non-internal) — declaration totals are not comparable
across differently-written probes, whereas the set of `sorryAx` carriers is.

## Compiled execution checks

Use the [algorithm review](../../CONTRIBUTING.md#algorithmic-implementations) to check
where values come from. A kernel axiom list alone cannot tell whether the algorithm uses
an explicit search or selects an unspecified witness.

Some things a theorem cannot state — that a definition compiles to code at all, and that running
it gives the expected answer — are checked by compiled executables under `scripts/`, declared as
`lean_exe` targets in `lakefile.toml` and run by `validate.sh`:

| target | file | what it certifies |
| --- | --- | --- |
| `toyproblem-runtime` | `scripts/ToyProblemRuntime.lean` | the toy-problem launch cone |
| `hachi-runtime` | `scripts/HachiRuntime.lean` | the nonrecursive Hachi honest-prover path |
| `sumcheck-runtime` | `scripts/SumcheckRuntime.lean` | CompPoly messages and honest multivariate execution, including private effects, public abort and the retained original oracle |
| `plonk-runtime` | `scripts/PlonkRuntime.lean` | honest PLONK prover, oracle verifier and finite-field samplers |
| `binius64-runtime` | `scripts/Binius64Runtime.lean` | synthetic batched BaseFold opening, typed verifier and terminal query results |
| `fri-extractor-runtime` | `scripts/FriExtractorRuntime.lean` | measured FRI extraction, input guards, raw interpolation corner cases, and exact small instruction counts |

**Put them here, not under `ArkLib/`.** A file under `ArkLib/` is picked up by the generated
library root, so a `#eval` in one is paid on every build by everyone; and `#eval` runs in the
interpreter, which is far slower than compiled code. The pattern each file follows is a
`check : String → Bool → IO Unit` that throws on failure, a `run : IO Unit` listing the checks,
and `def main := run`.

Two things to get right when adding one:

- **Make each check lazy** — `def myCheck : Unit → Bool := fun _ => …`, not `def myCheck : Bool`.
  Top-level values of non-function type are evaluated at *module initialization*, so an eager
  check runs before `main` does. A slow one then hangs the executable before it can print
  anything, and per-check timings all read zero because the work already happened.
- **Keep the gated checks fast, and put slow ones behind a flag.** `hachi-runtime` gates on its
  millisecond checks and hides its composed protocol run behind `--full` (that run passes, but
  takes about six minutes — the honest sumcheck prover dominates), with `--timing` for per-check
  costs.

## Optional Direct Commands

You can still run the underlying pieces directly when debugging a specific issue:

```bash
lake build
lake exe toyproblem-runtime
lake exe hachi-runtime
lake exe sumcheck-runtime
lake exe fri-extractor-runtime
lake exe plonk-runtime
lake exe binius64-runtime scripts/binius64/smoke.jsonl
python3 ./scripts/forbidden_tokens.py
python3 ./scripts/sorry_census.py --fail-on-holes
# build the modules the audit imports (flagship modules, some outside the
# ProximityGap umbrella, and the pinned residual-axiom modules) before auditing:
python3 ./scripts/axiom_audit.py --print-modules | xargs ./scripts/lake-locked.sh build
python3 ./scripts/axiom_audit.py
./scripts/check-imports.sh
uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py
uv run --no-project --python 3.12 python ./scripts/kb/lint.py
./scripts/test-axiomsweep.sh
lake exe axiomsweep --check
```

If you specifically need to regenerate `ArkLib.lean`, use:

```bash
./scripts/update-lib.sh
```

For blueprint output, use `scripts/blueprint-ci.py render` with the TeX/Python
requirements described in [blueprint and citations](blueprint-and-citations.md).

To replay the affine, quadratic and general-dimension list bounds against Lewko’s pinned
external incidence proof, run `python3 scripts/integration/lewko/verify.py`. The verifier
builds the repository targets with the normal serialization wrapper, compiles the external
source in a temporary directory, and checks the five axiom reports. A local clone
can be supplied with `--source /path/to/szemeredi-trotter-lean`.
[Proof and exact integer bounds](../research/proximity-gap/affine-list-incidences.md)

For the [common-word investigations](../research/proximity-gap/common-word-programme.md),
run the probes with assertions enabled. Start with
`python3 -B -m unittest discover -s scripts/tests -p test_common_word_certificates.py`
for the small controls. The optional full cubic matrix test uses
`uv run --no-project --with python-flint python -B scripts/probes/probe_locator_cubic_matrix.py`.
Each worker needs separate memory for a dense rank calculation.
To check all 32 specializations in one process with a C++17 compiler, use
`python3 -B scripts/probes/probe_locator_cubic_matrix.py --sparse`.
The [coefficient](../research/proximity-gap/coefficient-list.md#assembly-and-reproduction)
and [degree-sixteen](../research/proximity-gap/mca-degree-sixteen.md)
replays give the half-rate checks for lists and lines.
Run the list and MCA profile drivers in separate processes to isolate parameter
changes and cached counts. The individual proofs specify which geometry
lies outside the arithmetic and Lean checks.

## CI Mapping

Main CI sets `LEAN_NUM_THREADS=1` for each Lean build job. Research import closures were
measured at roughly 6.4 GiB per compiler process during integration, so per-CPU parallelism
does not fit the 16 GB runner. The pinned Lean runtime otherwise
[defaults Lake's task pool to the hardware concurrency](https://github.com/leanprover/lean4/blob/v4.35.0/src/runtime/object.cpp#L1037-L1052).
This worker limit applies to the prebuilds, default build, and validation wrapper. The checkout and
machine locks separately limit simultaneous Lake invocations. All four libraries remain in
the default build.

- [`../../.github/workflows/ci.yml`](../../.github/workflows/ci.yml)
  runs the timing-enabled main build on PRs, merge groups, pushes to `main`, and a nightly
  schedule. It prebuilds canonical `ArkLib`, then `ArkLibExtensions` and `ProximityPrizeExtensions`,
  on separate runners so a cold build can finish within each job's time budget. The final job
  requires both prebuilds and the Blueprint render to succeed before it runs the full default
  build, including `ResearchProximityPrize`. It builds incrementally from the latest `main`
  build (see [Build Cache](#build-cache)), times the library phases, the native build, and the
  `./scripts/validate.sh` path, runs the
  source trust inventory plus axiom-sweep fixture matrix and library regression baseline
  (all axiom verdicts enforcing). A separate read-only job renders the blueprint without Lean
  caches. The required build explicitly checks rendering success and validates the generated
  declarations against its existing `ArkLibBlueprint` build, then reuses the Lean build for
  API-documentation generation on main pushes. The PR-head jobs have read-only contents
  permission; on pushes, a separate job deploys its generated static-site artifact with
  Pages/OIDC permission. It uploads timing artifacts consumed by the trusted
  [`../../.github/workflows/build-timing-report.yml`](../../.github/workflows/build-timing-report.yml)
  workflow, which renders the report and posts it on the PR.
- [`../../.github/workflows/interaction.yml`](../../.github/workflows/interaction.yml)
  provides focused compilation and zero-warning checks for typed Interaction production and
  acceptance modules. It also runs on feature-base stacked PRs. Its read-only job restores,
  but never saves, the dependency and build caches and does not retain checkout credentials. Passing
  this check does not waive the full validation/axiom gate for the eventual `main` target.
- The validation wrapper enforces the issue #47 verification gates. Main CI also runs
  `scripts/forbidden_tokens.py` as an early precheck. It rejects `native_decide`,
  `bv_decide`, undocumented custom axioms, and options such as `debug.skipKernelTC`
  that skip checking or admit proofs in live Lean source or `lakefile.toml`.
  Parsing the Lake configuration requires Python 3.11 or newer. The wrapper also runs a
  comment-stripped sorry census that rejects holes beyond the pinned upstream baseline
  (`scripts/sorry_census.py --fail-on-holes`), and a `#print axioms` sweep over the pinned
  flagship list (`scripts/axiom_audit.py` reading `scripts/flagship_axioms.txt`) that must stay
  within `propext`, `Classical.choice`, `Quot.sound`. Renaming or deleting a pinned flagship
  theorem without updating the list is a hard failure. Because some pinned flagship modules live
  outside the ProximityGap umbrella, the audit's modules
  (`python3 ./scripts/axiom_audit.py --print-modules`: the flagship modules and the modules of
  the residual axioms pinned in `scripts/residual_axioms.txt`) are built before it runs. The same
  audit uses Lean's environment metadata to list every axiom declared in an `ArkLib`,
  `ProximityPrize`, or `Research` module in that import closure. Each must be a residual
  declared in its pinned module. This covers axioms added without the `axiom` keyword
  within the audited import closure. Usage: `scripts/axiom_audit.py` accepts no arguments (full audit) or `--print-modules` only; any other argument prints `usage: axiom_audit.py [--print-modules]` to stderr and exits 2 without running the audit.
- The declaration scanner restricts leading indentation to the current line, so
  large masked block comments do not cause repeated scans of all following blank lines.
- The forbidden-token precheck rejects every custom `axiom` *except* the
  documented, tracked residuals pinned in
  [`../../scripts/residual_axioms.txt`](../../scripts/residual_axioms.txt) (route (a)
  of #111). Each entry pins one declaration by fully qualified name, defining file and
  a digest of its signature plus in-scope `variable`/`universe`/`open`/`export`/`include`/
  `omit` commands, and names the issue that owns its eventual discharge. An undocumented
  `axiom`, a copy of a pinned name under another namespace, a moved declaration, or a
  changed statement or context fails the gate until the entry is updated after review;
  `python3 ./scripts/forbidden_tokens.py --print-residual-manifest` prints the current
  pins. A stale entry (matching no live axiom) prints a warning to prompt cleanup. A pin is
  a documented assumption, not a proof. `scripts/forbidden_tokens.py` also accepts
  explicit Lean files or directories for focused checks; stale-entry warnings are only
  meaningful on the default full-tree scan.
- The forbidden-token precheck, the sorry census and `scripts/check-research-boundary.py`
  share one lexer, [`../../scripts/lean_lexer.py`](../../scripts/lean_lexer.py), so a
  construct cannot be code for one gate and a comment for another. It lexes every
  combination of plain/interpolated readings of ambiguous string literals and fails closed
  past its budget. It is lexical, not an elaborated declaration or axiom audit.
- [`../../.github/workflows/check-imports.yml`](../../.github/workflows/check-imports.yml)
  checks pinned canonical-source provenance, the library/research boundary, and the generated
  `ArkLib.lean`, `ArkLib/Downstream.lean`, `ArkLib/Extensions.lean`, and Research umbrellas,
  including their Lake ownership. Both this workflow and the main CI run without path filters
  for PRs targeting `main` and for merge groups, so a generated-root-only change or a change to
  an integration script or manifest still runs validation. Focused regression tests in
  `scripts/tests/test_ci_pr_gate_inputs.py` protect this coverage.
- [`../../.github/workflows/docs-integrity.yml`](../../.github/workflows/docs-integrity.yml)
  checks that `AGENTS.md` exists and local markdown links resolve.
- [PR intake](../../.github/workflows/pr-intake-signal.yml) signals a new or reopened
  submission. The [open PR limit](../../.github/workflows/pr-open-limit.yml) workflow
  reads GitHub metadata from the default branch and checks the
  [submission rules](../../CONTRIBUTING.md#open-pr-limit-and-automated-submissions).
  It also checks recent submissions on a schedule. A manual run with a PR number
  reports what it would do without commenting or closing.
- [`../../.github/workflows/kb-generated.yml`](../../.github/workflows/kb-generated.yml)
  checks KB regeneration and linting on relevant pull requests and pushes to `main`, and fails
  when tracked outputs are stale. It has read-only repository permissions.

To validate a stacked PR while it targets a feature branch, dispatch the existing CI, import,
and docs-integrity workflows on its published head branch:

```bash
review_branch=your-published-head-branch
gh workflow run ci.yml --ref "$review_branch"
gh workflow run check-imports.yml --ref "$review_branch"
gh workflow run docs-integrity.yml --ref "$review_branch"
gh run list --branch "$review_branch" --event workflow_dispatch \
  --json workflowName,headSha,status,conclusion,url
```

Check that each run's `headSha` equals the reviewed commit, and retain the run URLs with the
validation evidence. A later push needs checks for its new head. Dispatch uses the existing
read-only CI build job; the Pages publisher runs only on push events. Local validation, required
GitHub reviews, and the eventual main-target and merge-queue checks still apply.

Where repository rules require a merge queue, pull requests enter it after their normal review
and required checks pass. The queue creates a temporary integration ref containing the queued changes on current `main`; the CI,
import, and docs-integrity workflows run again on that `merge_group` ref before GitHub may merge it.
The CI validation path includes the Lean-native source-policy gate. PR-only timing comparisons and
comments remain attached to the ordinary PR run and are intentionally skipped for merge groups,
which do not carry a pull-request payload. Workflow triggers do not configure required checks or
branch protection: verify those repository settings before relying on automatic enforcement.
Upstream integration PRs require a merge commit as described in
[upstream-integration.md](upstream-integration.md#integrating-another-upstream-snapshot).

## Build Cache

CI keeps two caches. The dependency cache holds `.lake/packages` and is keyed by
`lake-manifest.json` and `lean-toolchain`. The build cache holds ArkLib's own `.lake/build`; every
`main` run saves one, and every run restores the newest. Lake decides what to rebuild from content
hashes of each module's source and imports, so a restored build is only a starting point: a PR
rebuilds the modules it changed and everything that imports them, and nothing else. Lake stores
each module's messages in its trace, so warnings from modules it does not rebuild are replayed and
the warning budgets still see them.

Only `main` saves cross-run Lean caches. Each successful prebuild transfers its completed
`.lake/packages` and `.lake/build` to the next job in the same workflow run. The handoff omits
regenerated setup files and verifies the archive checksum, checkout SHA, run identity, runner
platform, and dependency inputs before restoring it. Pull request and merge-queue builds never
publish caches another run can load. A push to `main` waits for the running `main` build so it
can save its caches.

The nightly scheduled run, and a manual run with `clean_build` set, skips the build cache and
builds from scratch. That keeps an absolute build-time trend and checks that nothing passes only
because of stale cached output.

## Manual Timing Helper

If you need to reproduce the timing workflow locally, the same helper script can
capture a measurement and render a report. Its default command labels match the plain
Lake commands measured by isolated CI. Run the following reproduction only on a machine
where no other agent can build; use the locked wrapper for routine shared-machine builds.
Set `BUILD_TIMING_NATIVE_COMMAND` and `BUILD_TIMING_TEST_COMMAND` to match any custom
native-build or validation commands, so the report describes what was measured:

```bash
export BUILD_TIMING_LOG_DIR=/tmp/build-timing
bash scripts/build_timing_report.sh run library_build /tmp/build-timing/results.jsonl -- \
  bash -eo pipefail -c 'lake build'
bash scripts/build_timing_report.sh run native_build /tmp/build-timing/results.jsonl -- \
  bash -eo pipefail -c 'lake build toyproblem-runtime hachi-runtime sumcheck-runtime fri-extractor-runtime plonk-runtime binius64-runtime lint-style'
bash scripts/build_timing_report.sh run test_path /tmp/build-timing/results.jsonl -- \
  bash -eo pipefail -c './scripts/validate.sh'
bash scripts/build_timing_report.sh render /tmp/build-timing/results.jsonl
```

Read the rows in that order, because each phase leaves the build state warmer:

- `library_build` in CI sums the measured wall and CPU time of the canonical prebuild, extensions
  prebuild, and full default `lake build`. Runner setup, queueing, and artifact transfer are outside
  the measurement. The combined log includes all three phases for per-module attribution.
  The local recipe measures one default `lake build` against the current artifacts.
- `native_build` carries the `.c.o` chain that the compiled executables link — currently
  `toyproblem-runtime`, `hachi-runtime`, `sumcheck-runtime`, `fri-extractor-runtime`,
  `plonk-runtime`, `binius64-runtime`, and `lint-style`.
  It is the row that swings on `.lake` cache state, so a dependency bump shows its cost here. **Adding a compiled executable to
  `validate.sh` means
  adding it to this command too**, or its link cost lands in `test_path` instead.
- `test_path` is therefore the cost of the validation gate itself on an already-built project,
  not of a cold `./scripts/validate.sh`. CI passes no flags, so `--docs`, `--site` and
  `--axioms` never appear in it.

A row whose measurement could not be taken renders as `measurement failed`, not as a missing row.

Wall time of an incremental build depends on how much the change invalidated, so it is not
comparable across PRs. The per-module comparison is. Lake prints `Built <module> (<time>)` exactly
for the modules it rebuilt, and `scripts/module_times.py` keeps a table of the latest such time
for every module in `.lake/build/arklib-module-times.json`, which travels with the build cache.
The optional `update --commit` argument takes a 40-character lowercase hexadecimal Git SHA.
The report displays an absent or null commit as `unknown` and ignores a cache with a malformed commit.
The report compares each rebuilt module against that table, and the table's sum before and after
the run estimates clean-build compile time without running a clean build. Module times are printed
with the precision Lake reported (`22`, `3.5`, `0.770`); Lake emits whole seconds above 10s.

Timing artifacts include the PR head, actual measured checkout (normally GitHub's synthetic PR
merge commit), exact base, dependency-manifest hash, exact/fallback cache state, and runner
image/version. Reports show both wall time and CPU work (`user + sys`). Movement in both suggests
changed compilation work or runner speed; wall-only movement more often indicates scheduling or I/O
contention. These diagnostics improve attribution, but one hosted-runner sample is still not a
performance verdict. Per-file rows are leads to remeasure, not blocking regression claims.

### Fast-iteration exit status

`pg-warm.sh` stops when its substrate build fails and prints the ready message
only on success. `pg-iterate.sh` propagates a nonzero Lean exit status even
when the process emits no diagnostic text. A successful file with no
`#print axioms` output is still a successful type check; absence of that
output does not itself perform an axiom audit.

`pg-iterate.sh` also runs CI gate 1 (`scripts/forbidden_tokens.py`) on the same
file and audits every reported axiom set against `{propext, Classical.choice,
Quot.sound}` plus the documented residuals of `scripts/residual_axioms.txt`. It
exits 1 when gate 1 rejects the file and 2 when a reported axiom is unapproved,
so ✅ now means both checks passed rather than only that Lean elaborated the
file. A reported list that opens without closing is exit 2: an unreadable audit
certifies nothing. A file that prints no `#print axioms` line still receives
only gate 1; nothing audits the transitive axioms it never reports.

## Retained probe dependencies

The W16 TZ prime-witness probe writes its generated `rung_<k>.lean` files to a fresh
system temporary directory and prints that directory on completion.

The G210 depth-two flatness certificate uses explicit runtime checks, so `python3 -O
scripts/probes/g210_tail_floor_flatness_certificate.py` still verifies the direct/primitive
partition identity, floor equivalence, and collision relations. Run
`python3 -m unittest discover -s scripts/tests -p test_g210_flatness_certificate.py` to replay
the eight published cells and check rejection of corrupted certificates under normal, `-O`,
and `-OO` execution. These finite computations support the G210 equality criterion;
they do not establish a production threshold.

Run the finite monomial-pencil census probes under `scripts/probes/` with standard Python
and leave `PYTHONOPTIMIZE` unset. Their entry points reject optimized execution so the
certificate checks remain active.

The SYZ72 middle-band probe samples 20,000 support pairs at each of 15 selected primes and
checks all 28 legal third supports per draw. Run
`python3 scripts/probes/probe_syz72_middle_band_sweep.py` to reproduce the sample or pass
`--trials` to choose a different positive draw count. Zero-hit rows apply to the sampled
supports.

Before deleting a Python probe helper, run `python3 -m unittest discover -s scripts/tests -p test_probe_local_dependencies.py`. This parses retained probe sources without executing experiments and checks statically named `probe_` and `_skeptic_` imports. It catches missing helper files; it does not cover dynamic imports, external packages, or mathematical correctness. Run the affected experiment separately when validating its results.

The R387 Z3 probe uses exit 0 only for all searched branches returning unsat, exit 1 for a checked MCA counterexample, and exit 2 for unresolved results (including timeout). An unresolved exit is not a proof of either outcome.

The R387 MILP probe uses the same unresolved exit 2. Exit 0 means the numerical solver reported every requested branch infeasible; it is not an independently verified infeasibility certificate, and a subset of pivots does not cover all directions. Exit 1 indicates a checked MCA witness.

The source-seven signature probe's `--heuristic-restarts` path searches only
all-regular signatures. It rejects a different `--regular-count` and all
`--second-*-intersection` slices instead of silently ignoring them. Omit
`--heuristic-restarts` to send those constraints to the exact Z3 backend. A
heuristic miss is not an UNSAT certificate.

G87V’s default census uses batches of at most 4,096 rows and retains one modular row basis per field instead of the full census matrix. It still enumerates every support/sign pattern. Run `python3 -m unittest discover -s scripts/tests -p test_g87v_streaming.py` to compare streamed summaries with materialized small cases. This storage change does not remove the combinatorial runtime cost.

The transfer skeptic probe scans its stage C maximum in batches of at most 32,768 coset representatives, also capping phase matrices at four million entries. Stages A/B retain their full arrays. The calculation remains floating point and still visits every coset. Run `python3 -m unittest discover -s scripts/tests -p test_transfer_streaming.py` for comparisons with materialized sums on small fields.
Stale build-lock reclamation also checks the recorded local owner PID with `kill -0`. A live or paused owner keeps its checkout lock and machine slot even when its heartbeat is delayed. The timeout still bounds checkout-lock waiting. PID reuse can conservatively delay reclamation; inspect the recorded owner before manual cleanup. The isolated lock regression pauses an owner beyond the stale threshold and checks that another build cannot enter.

The Python regression discovery also compiles and runs the exact-jump C++ optimizer test. A C++20-capable `c++` compiler must be on PATH. The test uses a temporary output directory and compares the optimizer with exhaustive assignments in 1875 small cases; it does not run the large research searches.
