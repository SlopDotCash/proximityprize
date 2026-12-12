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
# A malformed baseline must not be silently replaced: that would let
# --update-baseline grow the ledger past the refuse-to-grow check above.
printf '{"retired": "oops-not-an-array"}\n' > "$fixture_tmp/malformed.json"
cp "$fixture_tmp/malformed.json" "$fixture_tmp/malformed.before"
set +e
./scripts/lake-locked.sh exe retiredsweep --root RetiredProbabilityTestFixtures.Retired \
    --update-baseline --baseline "$fixture_tmp/malformed.json" \
    >"$fixture_tmp/malformed.log" 2>&1
malformed_status=$?
set -e
if [ "$malformed_status" -ne 2 ]; then
  echo "ERROR: malformed baseline update exited $malformed_status, expected 2" >&2
  cat "$fixture_tmp/malformed.log" >&2
  exit 1
fi
cmp "$fixture_tmp/malformed.before" "$fixture_tmp/malformed.json"
# A value-taking flag must not swallow the next flag: `--out --require-empty`
# used to write the report to a file named `--require-empty` and exit 0
# without enforcing the mandatory gate. Missing values are exit 2.
for args in "--root RetiredProbabilityTestFixtures.Retired --out --require-empty" \
    "--baseline --check" "--root --require-empty"; do
  status=0
  # shellcheck disable=SC2086
  ./scripts/lake-locked.sh exe retiredsweep $args \
      >"$fixture_tmp/flag-value.log" 2>&1 || status=$?
  if [[ "$status" -ne 2 ]]; then
    echo "ERROR: retiredsweep $args returned $status; expected 2" >&2
    sed -n '1,40p' "$fixture_tmp/flag-value.log" >&2
    exit 1
  fi
done
echo "Native probability retirement fixtures passed"
