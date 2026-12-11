#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
fixture_tmp="$(mktemp -d)"
trap 'rm -rf "$fixture_tmp"' EXIT
./scripts/lake-locked.sh build RetiredProbabilityTestFixtures retiredsweep
./scripts/lake-locked.sh exe retiredsweep --root RetiredProbabilityTestFixtures.Clean --require-empty
if ./scripts/lake-locked.sh exe retiredsweep --root RetiredProbabilityTestFixtures.Retired --require-empty \
    --out "$fixture_tmp/retired.json" >"$fixture_tmp/retired.log" 2>&1; then
  echo "ERROR: retired probability gate accepted PMF fixtures" >&2
  exit 1
fi
uv run --no-project --python 3.12 python - "$fixture_tmp/retired.json" "$fixture_tmp/covering.json" <<'PYTHON'
import json
import sys
report = json.load(open(sys.argv[1]))
entries = {e["name"]: e for e in report["declarations"]}
prefix = "RetiredProbabilityTestFixtures.Retired."
for name in ["oldDistribution", "retiredInType", "retiredOnlyInBody", "privateOldDistribution"]:
    assert prefix + name in entries, name
json.dump({"retired": list(entries)}, open(sys.argv[2], "w"))
PYTHON
# Even a baseline covering every reported declaration cannot weaken strict mode.
if ./scripts/lake-locked.sh exe retiredsweep --root RetiredProbabilityTestFixtures.Retired --require-empty \
    --baseline "$fixture_tmp/covering.json" >"$fixture_tmp/covered.log" 2>&1; then
  echo "ERROR: baseline bypassed native probability retirement" >&2
  exit 1
fi
# Duplicate single-value flags are infrastructure errors, never a silent
# last-one-wins: the first report/baseline must not be quietly dropped.
if ./scripts/lake-locked.sh exe retiredsweep --root RetiredProbabilityTestFixtures.Clean \
    --out "$fixture_tmp/first.json" --out "$fixture_tmp/second.json" \
    >"$fixture_tmp/duplicate-out.log" 2>&1; then
  echo "ERROR: retired probability gate accepted duplicate --out" >&2
  exit 1
fi
grep -q "duplicate --out" "$fixture_tmp/duplicate-out.log"
if ./scripts/lake-locked.sh exe retiredsweep --root RetiredProbabilityTestFixtures.Clean \
    --check --baseline "$fixture_tmp/first.json" --baseline "$fixture_tmp/second.json" \
    >"$fixture_tmp/duplicate-baseline.log" 2>&1; then
  echo "ERROR: retired probability gate accepted duplicate --baseline" >&2
  exit 1
fi
grep -q "duplicate --baseline" "$fixture_tmp/duplicate-baseline.log"
echo "Native probability retirement fixtures passed"
