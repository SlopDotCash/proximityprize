#!/usr/bin/env bash

# Execute falsifiable fixtures for the kernel-level axiom sweep.
#
# Ported from PolyFun's `scripts/test-axiomsweep.sh` via VCV-io, with the exit-code
# matrix matching ArkLib's policy: the baseline is an allowlist for `sorryAx` debt
# (PolyFun forbids a nonempty baseline outright; ArkLib carries genuine work in
# progress), while native trust is held to the same zero-debt rule through
# `neverAllowlistable`.

set -euo pipefail

# Resolve this script's own directory, following symlinks: invoked by
# path (or through a symlink) while standing in another checkout,
# `git rev-parse --show-toplevel` in the caller's cwd points at that
# tree, so this script would act on the wrong checkout and report its
# result -- the same trap scripts/pg-warm.sh already resolves its own
# directory to avoid.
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
REPO_ROOT="$(cd "$script_dir/.." && pwd -P)" || exit 1
cd "$REPO_ROOT" || exit 1

FIXTURE_TMP="$(mktemp -d "${TMPDIR:-/tmp}/arklib-axiomsweep.XXXXXX")"
trap 'rm -rf -- "$FIXTURE_TMP"' EXIT

expect_status() {
  local expected="$1"
  local label="$2"
  shift 2
  local log="$FIXTURE_TMP/${label}.log"
  local actual=0
  "$@" >"$log" 2>&1 || actual=$?
  if [[ "$actual" -ne "$expected" ]]; then
    echo "ERROR: $label returned $actual; expected $expected" >&2
    sed -n '1,160p' "$log" >&2
    return 1
  fi
}

EMPTY_BASELINE="$FIXTURE_TMP/empty.json"
INVALID_BASELINE="$FIXTURE_TMP/invalid.json"
MISSING_BASELINE="$FIXTURE_TMP/missing.json"
COVERING_BASELINE="$FIXTURE_TMP/covering.json"
SORRY_BASELINE="$FIXTURE_TMP/sorry-growth.json"
CLEAN_REPORT="$FIXTURE_TMP/clean.json"
TAINTED_REPORT="$FIXTURE_TMP/tainted.json"
TAINTED_REPORT_2="$FIXTURE_TMP/tainted-2.json"
UNIMPORTED_REPORT="$FIXTURE_TMP/unimported.json"

printf '{"sorry": [], "nonstandard": []}\n' >"$EMPTY_BASELINE"
printf '{not-json}\n' >"$INVALID_BASELINE"

# VCVio's FFI C sources live in git submodules that Lake does not fetch, and every
# root-package executable links them.
if [ -e .lake/packages/VCVio/.git ]; then
  git -C .lake/packages/VCVio submodule update --init --recursive
fi

./scripts/lake-locked.sh build AxiomSweepTestFixtures
./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Clean --out "$CLEAN_REPORT"
./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Tainted --out "$TAINTED_REPORT"
./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Tainted --out "$TAINTED_REPORT_2"
./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Unimported --out "$UNIMPORTED_REPORT"

# The sweep must be deterministic: same build, byte-identical report.
cmp "$TAINTED_REPORT" "$TAINTED_REPORT_2"

uv run --no-project --python 3.12 python - "$CLEAN_REPORT" "$TAINTED_REPORT" "$UNIMPORTED_REPORT" "$COVERING_BASELINE" <<'PY'
import json
import sys

clean_path, tainted_path, unimported_path, covering_path = sys.argv[1:]

with open(clean_path, encoding="utf-8") as stream:
    clean = json.load(stream)
with open(tainted_path, encoding="utf-8") as stream:
    tainted = json.load(stream)
with open(unimported_path, encoding="utf-8") as stream:
    unimported = json.load(stream)

clean_entries = {entry["name"]: entry for entry in clean["declarations"]}
tainted_entries = {entry["name"]: entry for entry in tainted["declarations"]}
unimported_entries = {entry["name"]: entry for entry in unimported["declarations"]}

assert clean_entries
assert all(not entry["axioms"] for entry in clean_entries.values())

prefix = "AxiomSweepTestFixtures.Tainted."

# `sorryAx` reached directly, and through an intervening definition.
assert "sorryAx" in tainted_entries[prefix + "directSorry"]["axioms"]
assert "sorryAx" in tainted_entries[prefix + "transitiveSorry"]["axioms"]

# An axiom occurring only in a *type* still counts, matching Lean's `CollectAxioms`.
assert prefix + "typeIndex" in tainted_entries[prefix + "axiomInType"]["axioms"]

# The fixpoint repair pass: `MutualRight` never mentions the axiom itself, and inherits it
# only across the mutual-inductive cycle. This is the witness for the `repair` phase.
assert prefix + "mutualAxiom" in tainted_entries[prefix + "MutualRight"]["axioms"]

all_axioms = {axiom for entry in tainted_entries.values() for axiom in entry["axioms"]}

# A well-formed generated suffix collapses to its owning declaration...
generated = prefix + "Generated._native.native_decide"
assert generated in all_axioms
assert generated + ".ax_12_34" not in all_axioms

# ...and nothing else does. Collapsing these would let distinct axioms share one baseline
# key, so real taint could hide behind an accepted entry.
assert prefix + "Collision._native.native_decide.ax_12_extra" in all_axioms
assert prefix + "Collision._native.native_decide.ax_x_34" in all_axioms
assert prefix + "Collision._native.native_decide.ax_12_34.extra" in all_axioms

# A file no root transitively imports is invisible to any environment-walking census.
hidden = "AxiomSweepTestFixtures.Unimported.hiddenSorry"
assert hidden not in tainted_entries
assert hidden in unimported_entries
assert "sorryAx" in unimported_entries[hidden]["axioms"]

# A baseline that covers every tainted declaration of the fixture root, used below to
# check that full coverage is accepted and that native trust is refused even so.
covering = {
    "sorry": sorted(n for n, e in tainted_entries.items() if "sorryAx" in e["axioms"]),
    "nonstandard": [
        {"name": n, "axioms": sorted(a for a in e["axioms"]
                                     if a != "sorryAx"
                                     and a not in ("propext", "Classical.choice", "Quot.sound"))}
        for n, e in sorted(tainted_entries.items())
        if any(a != "sorryAx" and a not in ("propext", "Classical.choice", "Quot.sound")
               for a in e["axioms"])
    ],
}
with open(covering_path, "w", encoding="utf-8") as stream:
    json.dump(covering, stream)
PY

# --- gate directions -------------------------------------------------------------------

expect_status 0 clean-check \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Clean \
    --check --baseline "$EMPTY_BASELINE"
expect_status 1 uncovered-taint \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Tainted \
    --check --baseline "$EMPTY_BASELINE"

# Full coverage still fails: the fixtures mint `._native.` axioms outside
# `grandfatheredNativeTrust`, and no baseline edit may green those.
expect_status 1 native-trust-floor \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Tainted \
    --check --baseline "$COVERING_BASELINE"
grep -q "never-allowlistable" "$FIXTURE_TMP/native-trust-floor.log"

# A stale allowlist must not freeze cleanup: removals stay green and prompt the
# contributor to shrink the baseline in the same change.
expect_status 0 stale-baseline-removal \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Clean \
    --check --baseline "$COVERING_BASELINE"
grep -q "good news" "$FIXTURE_TMP/stale-baseline-removal.log"

# --- infrastructure failures must never read as a taint verdict ------------------------

expect_status 2 missing-baseline \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Clean \
    --check --baseline "$MISSING_BASELINE"
expect_status 2 invalid-baseline \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Clean \
    --check --baseline "$INVALID_BASELINE"
expect_status 2 conflicting-flags \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Clean \
    --check --update-baseline --baseline "$EMPTY_BASELINE"
expect_status 2 unknown-flag \
  ./scripts/lake-locked.sh exe axiomsweep --bogus
# A value-taking flag must not swallow the next flag: `--out --check` used to
# write the report to a file named `--check` and exit 0 without checking.
expect_status 2 out-swallows-check \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Clean \
    --out --check
expect_status 2 baseline-swallows-check \
  ./scripts/lake-locked.sh exe axiomsweep --baseline --check
expect_status 2 root-swallows-check \
  ./scripts/lake-locked.sh exe axiomsweep --root --check
expect_status 2 bad-root \
  ./scripts/lake-locked.sh exe axiomsweep --root NoSuchModule --check --baseline "$EMPTY_BASELINE"
expect_status 2 unwritable-out \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Clean \
    --out "$FIXTURE_TMP/no-such-dir/report.json"

# --- baseline writing -------------------------------------------------------------------

# Intentional `sorryAx` debt can be written explicitly, reviewed, and then passes the check.
cp "$EMPTY_BASELINE" "$SORRY_BASELINE"
expect_status 0 allow-sorry-growth \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Tainted.DirectSorry \
    --update-baseline --baseline "$SORRY_BASELINE"
grep -q 'directSorry' "$SORRY_BASELINE"
expect_status 0 covered-sorry \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Tainted.DirectSorry \
    --check --baseline "$SORRY_BASELINE"

# Shrinking is allowed once the debt is gone.
cp "$COVERING_BASELINE" "$FIXTURE_TMP/shrink.json"
expect_status 0 shrink-baseline \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Clean \
    --update-baseline --baseline "$FIXTURE_TMP/shrink.json"
uv run --no-project --python 3.12 python -c "
import json,sys
b=json.load(open(sys.argv[1]))
assert b['sorry'] == [] and b['nonstandard'] == [], b
" "$FIXTURE_TMP/shrink.json"

# Pre-authorizing native trust is not, and the file must be left untouched.
cp "$EMPTY_BASELINE" "$FIXTURE_TMP/growth.json"
cp "$FIXTURE_TMP/growth.json" "$FIXTURE_TMP/growth-before.json"
expect_status 1 reject-native-trust-growth \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Tainted \
    --update-baseline --baseline "$FIXTURE_TMP/growth.json"
cmp "$FIXTURE_TMP/growth-before.json" "$FIXTURE_TMP/growth.json"

# --- reviewed solicited proofs -----------------------------------------------------------

uv run --no-project --python 3.12 python - "$FIXTURE_TMP" <<'PYBASE'
import json
import pathlib
import sys
root = pathlib.Path(sys.argv[1])
prefix = "AxiomSweepTestFixtures.Solicited."
issue = "https://github.com/Verified-zkEVM/ArkLib/issues/1352"
entries = [{"name": prefix + n, "issue": issue} for n in ("second", "first")]
for case in ("valid", "missing-link", "proved", "stale"):
    listed = [dict(e) for e in entries]
    if case == "missing-link":
        listed[0]["issue"] = issue + "/missing"
    elif case in ("proved", "stale"):
        listed.append({"name": prefix + case, "issue": issue})
    # Cover consumers to ensure failure comes from the leaf rule, not new taint.
    baseline = {"sorry": ["AxiomSweepTestFixtures.SolicitedConsumer." + n
                          for n in ("direct", "transitive")],
                "nonstandard": [], "solicited": listed}
    (root / ("solicited-" + case + ".json")).write_text(json.dumps(baseline))
PYBASE

SOLICITED_BASELINE="$FIXTURE_TMP/solicited-valid.json"
expect_status 0 solicited-valid \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Solicited \
    --check --baseline "$SOLICITED_BASELINE" --out "$FIXTURE_TMP/solicited-report.json"
expect_status 1 solicited-consumer \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.SolicitedConsumer \
    --check --baseline "$SOLICITED_BASELINE"
grep -q 'transitive: depends on solicited declaration' "$FIXTURE_TMP/solicited-consumer.log"
grep -q 'direct: depends on solicited declaration' "$FIXTURE_TMP/solicited-consumer.log"
grep -q 'hidden: depends on solicited declaration' "$FIXTURE_TMP/solicited-consumer.log"

for case in missing-link proved stale; do
  baseline="$FIXTURE_TMP/solicited-$case.json"
  expect_status 1 "solicited-$case" \
    ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Solicited \
      --check --baseline "$baseline"
  cp "$baseline" "$baseline.before"
  expect_status 1 "solicited-update-$case" \
    ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Solicited \
      --update-baseline --baseline "$baseline"
  cmp "$baseline.before" "$baseline"
done
grep -q 'second: docstring missing issue URL' "$FIXTURE_TMP/solicited-missing-link.log"
grep -q 'proved: no sorryAx dependency' "$FIXTURE_TMP/solicited-proved.log"
grep -q 'stale: stale entry' "$FIXTURE_TMP/solicited-stale.log"

uv run --no-project --python 3.12 python - "$FIXTURE_TMP/solicited-nonstandard.json" <<'PYNONSTD'
import json
import sys
name = "AxiomSweepTestFixtures.SolicitedNonstandard.bad"
json.dump({"sorry": [], "nonstandard": [
    {"name": name, "axioms": ["AxiomSweepTestFixtures.Tainted.typeIndex"]}],
    "solicited": [{"name": name,
                   "issue": "https://github.com/Verified-zkEVM/ArkLib/issues/1352"}]},
          open(sys.argv[1], "w"))
PYNONSTD
cp "$FIXTURE_TMP/solicited-nonstandard.json" "$FIXTURE_TMP/solicited-nonstandard.before"
for mode in check update-baseline; do
  expect_status 1 "solicited-nonstandard-$mode" \
    ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.SolicitedNonstandard \
      "--$mode" --baseline "$FIXTURE_TMP/solicited-nonstandard.json"
  grep -q 'bad: non-standard axiom AxiomSweepTestFixtures.Tainted.typeIndex' \
    "$FIXTURE_TMP/solicited-nonstandard-$mode.log"
done
cmp "$FIXTURE_TMP/solicited-nonstandard.before" "$FIXTURE_TMP/solicited-nonstandard.json"

cp "$SOLICITED_BASELINE" "$SOLICITED_BASELINE.before"
expect_status 1 solicited-update-consumer \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.SolicitedConsumer \
    --update-baseline --baseline "$SOLICITED_BASELINE"
cmp "$SOLICITED_BASELINE.before" "$SOLICITED_BASELINE"
expect_status 0 solicited-update \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Solicited \
    --update-baseline --baseline "$SOLICITED_BASELINE"
uv run --no-project --python 3.12 python - "$SOLICITED_BASELINE" "$FIXTURE_TMP/solicited-report.json" <<'PYASSERT'
import json
import sys
path, report_path = sys.argv[1:]
before = json.load(open(path + ".before"))
after = json.load(open(path))
assert after["solicited"] == before["solicited"]
assert after["sorry"] == []
report = json.load(open(report_path))
entries = {e["name"]: e for e in report["declarations"]}
for e in after["solicited"]:
    assert entries[e["name"]]["axioms"] == ["sorryAx"]
PYASSERT
cp "$SOLICITED_BASELINE" "$SOLICITED_BASELINE.once"
expect_status 0 solicited-update-deterministic \
  ./scripts/lake-locked.sh exe axiomsweep --root AxiomSweepTestFixtures.Solicited \
    --update-baseline --baseline "$SOLICITED_BASELINE"
cmp "$SOLICITED_BASELINE.once" "$SOLICITED_BASELINE"

echo "✓ Axiom sweep executable fixture matrix passed."
