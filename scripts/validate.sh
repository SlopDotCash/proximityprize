#!/usr/bin/env bash

# Recommended convenience wrapper for routine local validation in ArkLib.

set -euo pipefail

run_docs=0
run_site=0
run_axioms=0
run_legacy_lint=0

usage() {
  cat <<'EOF'
Usage: ./scripts/validate.sh [--lint] [--docs] [--site] [--axioms]

Default checks:
  - Python regression tests and downstream source honesty gates
  - ./scripts/lake-locked.sh build
  - ./scripts/lake-locked.sh test (ArkLibTest compile-time acceptance clients)
  - ./scripts/lake-locked.sh exe lint-style
  - ./scripts/test-lint-plugin.sh
  - ./scripts/lake-locked.sh exe toyproblem-runtime
  - ./scripts/lake-locked.sh exe hachi-runtime
  - ./scripts/lake-locked.sh exe sumcheck-runtime
  - ./scripts/lake-locked.sh exe fri-extractor-runtime
  - ./scripts/lake-locked.sh exe plonk-runtime
  - ./scripts/lake-locked.sh exe binius64-runtime scripts/binius64/smoke.jsonl
  - PLONK, universe rule and interpreter acceptance checks
  - python3 scripts/check-kernel-bypass.py
  - fail on non-`sorry` warnings in the canonical ArkLib inventory
  - ./scripts/test-retiredsweep.sh and ./scripts/lake-locked.sh exe retiredsweep --require-empty
  - ./scripts/check-imports.sh
  - ./scripts/test-build-timing-report.sh
  - uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py
  - uv run --no-project --python 3.12 python ./scripts/kb/check_generated.py
  - uv run --no-project --python 3.12 python ./scripts/kb/lint.py --strict-cited-pages

Optional checks:
  --lint    Also check the maintained style baseline for classic downstream modules
  --docs    Prepare docbuild and run DISABLE_EQUATIONS=1 ./scripts/lake-locked.sh -d docbuild build ArkLib:docs
  --site    Run ./scripts/build-web.sh (implies --docs)
  --axioms  Test the axiomsweep tool, then run the axiom/sorry regression gate
EOF
}

for arg in "$@"; do
  case "$arg" in
    --lint)
      run_legacy_lint=1
      ;;
    --docs)
      run_docs=1
      ;;
    --site)
      run_docs=1
      run_site=1
      ;;
    --axioms)
      run_axioms=1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: Unknown flag: $arg" >&2
      usage >&2
      exit 1
      ;;
  esac
done

# Resolve the checkout only after parsing: --help and unknown flags must
# answer even outside a git repository instead of dying in `git rev-parse`.
# The checkout is this script's own, not the caller's: resolving it from
# the cwd (`git rev-parse --show-toplevel`) validated whatever repository
# the caller happened to stand in when this script was invoked by path or
# through a symlink from another checkout, and reported that tree's
# result for this one. Follow the symlink chain and take the physical
# script directory, the same way scripts/pg-warm.sh already finds
# its own checkout.
script_path="${BASH_SOURCE[0]}"
case "$script_path" in
  */*) ;;
  *) script_path="$(command -v -- "$script_path")" || exit 1 ;;
esac
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)" || exit 1
  script_path="$(readlink "$script_path")" || exit 1
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
script_dir="$(cd "$(dirname "$script_path")" && pwd -P)" || exit 1
cd "$script_dir/.." || exit 1

build_log="$(mktemp "${TMPDIR:-/tmp}/arklib-validate-build.XXXXXX")"
cleanup() {
  rm -f "$build_log"
}
trap cleanup EXIT

echo "# Checking Python regressions"
uv run --no-project --python 3.12 --with-requirements scripts/requirements-validation.txt python -m unittest discover -s scripts/tests

echo "# Checking repository layout"
python3 scripts/check-layout.py

echo "# Checking canonical provenance and generated import surfaces"
./scripts/check-imports.sh

echo "# Checking downstream source honesty"
uv run --no-project --python 3.12 python scripts/forbidden_tokens.py
uv run --no-project --python 3.12 python scripts/sorry_census.py --fail-on-holes

echo "# Building project"
./scripts/lake-locked.sh build 2>&1 | tee "$build_log"

# The runtime acceptance clients link VCVio's FFI backends. Lake fetches the
# package, but not its Git submodules; initialize them before any native build.
if [ -e .lake/packages/VCVio/.git ]; then
  git -C .lake/packages/VCVio submodule update --init --recursive --quiet
fi

echo ""
echo "# Checking kernel bypasses"
python3 scripts/check-kernel-bypass.py

echo "# Building compile-time acceptance clients"
./scripts/lake-locked.sh test 2>&1 | tee -a "$build_log"

echo ""
echo "# Checking ArkLibTest warning budget"
uv run --no-project --python 3.12 python ./scripts/check-warning-log.py "$build_log" \
  --path-prefix ArkLib/Tests/ \
  --label "ArkLibTest warnings (including admissions)"

echo ""
echo "# Checking ArkLib warning budget"
uv run --no-project --python 3.12 python ./scripts/check-warning-log.py "$build_log" \
  --source-inventory scripts/arklib-upstream.json \
  --exclude-substring 'declaration uses `sorry`' \
  --label 'ArkLib non-sorry warnings'

echo ""
echo "# Checking native probability retirement"
./scripts/test-retiredsweep.sh
./scripts/lake-locked.sh exe retiredsweep --require-empty

echo ""
echo "# Running Lean-native source-policy gate"
if [[ "${GITHUB_ACTIONS:-}" == "true" ]]; then
  ./scripts/lake-locked.sh exe lint-style --github
else
  ./scripts/lake-locked.sh exe lint-style
fi

echo ""
echo "# Testing build-time source-policy plugin"
./scripts/test-lint-plugin.sh

echo ""
echo "# Running toy-problem compiled runtime checks"
./scripts/lake-locked.sh exe toyproblem-runtime

echo ""
echo "# Running nonrecursive-Hachi compiled runtime checks"
# Default target only: the composed opening run (`--full`) is dominated by the honest sumcheck
# prover and is far too slow to gate on. See scripts/HachiRuntime.lean.
./scripts/lake-locked.sh exe hachi-runtime

echo ""
echo "# Running computable Sumcheck runtime checks"
./scripts/lake-locked.sh exe sumcheck-runtime

echo ""
echo "# Running measured FRI extractor runtime checks"
./scripts/lake-locked.sh exe fri-extractor-runtime
echo "# Replaying Binius64 batched openings"
./scripts/lake-locked.sh exe binius64-runtime scripts/binius64/smoke.jsonl
echo "# Checking PLONK, universe rules and interpreter clients"
./scripts/lake-locked.sh exe plonk-runtime
./scripts/test-universe-rule.sh
./scripts/lake-locked.sh exe universe-rule
client_count=0
while IFS= read -r -d '' client; do
  if grep -Eq '^([[:space:]]*((public|protected|unsafe|noncomputable|meta|partial|scoped|local)[[:space:]]+)*def[[:space:]]+main([[:space:]]|:|$))' "$client"; then
    client_count=$((client_count + 1))
    echo "Running $client"
    lake env lean --run "$client"
  fi
done < <(git ls-files -z 'ArkLib/Tests/*.lean')
if (( client_count == 0 )); then
  echo "ERROR: no interpreter acceptance clients found in ArkLib/Tests" >&2
  exit 1
fi

# CI gate 3: flagship theorems depend only on the standard axioms, and every
# axiom of an audited library or research module is a pinned residual. Build every
# module the audit imports (flagship and pinned-residual modules) explicitly
# first, since some sit outside the default `lake build` targets.
echo ""
echo "# Axiom audit (flagship theorems, residual-axiom inventory)"
# Capture first, and skip the build on an empty list: GNU xargs runs its
# command once even on empty input, so an empty module list (empty
# flagship/residual manifests) would launch a bare default-target
# `lake build` instead of building nothing -- and a --print-modules
# failure would still start that build before pipefail reported it.
# Read the list line by line, not through xargs: --print-modules prints one
# module per line, and a quoted component may contain a space
# (ArkLib.«Foo Bar».Baz), which xargs would split into two bogus targets.
audit_modules="$(uv run --no-project --python 3.12 python scripts/axiom_audit.py --print-modules)"
audit_module_list=()
while IFS= read -r audit_module; do
  if [[ -n "$audit_module" ]]; then
    audit_module_list+=("$audit_module")
  fi
done <<< "$audit_modules"
if (( ${#audit_module_list[@]} )); then
  ./scripts/lake-locked.sh build "${audit_module_list[@]}"
fi
uv run --no-project --python 3.12 python scripts/axiom_audit.py

echo ""
echo "# Testing build timing report fixtures"
./scripts/test-build-timing-report.sh

echo ""
echo "# Checking docs integrity"
uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py

echo ""
echo "# Checking knowledge base"
uv run --no-project --python 3.12 python ./scripts/kb/check_generated.py
uv run --no-project --python 3.12 python ./scripts/kb/lint.py --strict-cited-pages

if (( run_axioms )); then
  echo ""
  echo "# Testing the axiom sweep tool against its fixture matrix"
  ./scripts/test-axiomsweep.sh
  echo ""
  echo "# Checking axiom/sorry regression baseline"
  ./scripts/lake-locked.sh exe axiomsweep --check
fi

if (( run_legacy_lint )); then
  echo "# Checking classic downstream style baseline"
  ./scripts/lint-style.sh
fi

if (( run_docs )); then
  echo ""
  echo "# Building API docs"
  ./scripts/prepare-docbuild.sh
  DISABLE_EQUATIONS=1 ./scripts/lake-locked.sh -d docbuild build ArkLib:docs
fi

if (( run_site )); then
  echo ""
  echo "# Building website and blueprint outputs"
  ./scripts/build-web.sh
fi

echo ""
echo "All requested validation checks passed."
