#!/usr/bin/env bash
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
json.dump({"retired": [{"name": e["name"], "module": e["module"]}
                       for e in report["declarations"]]}, open(sys.argv[2], "w"))
PYTHON
# Even a baseline covering every reported declaration cannot weaken strict mode.
if ./scripts/lake-locked.sh exe retiredsweep --root RetiredProbabilityTestFixtures.Retired --require-empty \
    --baseline "$fixture_tmp/covering.json" >"$fixture_tmp/covered.log" 2>&1; then
  echo "ERROR: baseline bypassed native probability retirement" >&2
  exit 1
fi
./scripts/lake-locked.sh exe retiredsweep \
    --root RetiredProbabilityTestFixtures.PrivateA \
    --root RetiredProbabilityTestFixtures.PrivateB \
    --out "$fixture_tmp/private.json" >"$fixture_tmp/private.log" 2>&1
uv run --no-project --python 3.12 python - "$fixture_tmp/private.json" \
    "$fixture_tmp/private-partial.json" "$fixture_tmp/private-full.json" <<'PYTHON'
import json
import sys
report = json.load(open(sys.argv[1]))
decls = report["declarations"]
assert len(decls) == 2, decls
assert len({d["name"] for d in decls}) == 1, decls
assert len({d["module"] for d in decls}) == 2, decls
entries = [{"name": d["name"], "module": d["module"]} for d in decls]
json.dump({"retired": entries[:1]}, open(sys.argv[2], "w"))
json.dump({"retired": entries}, open(sys.argv[3], "w"))
PYTHON
if ./scripts/lake-locked.sh exe retiredsweep \
    --root RetiredProbabilityTestFixtures.PrivateA \
    --root RetiredProbabilityTestFixtures.PrivateB \
    --check --baseline "$fixture_tmp/private-partial.json" \
    >"$fixture_tmp/private-partial.log" 2>&1; then
  echo "ERROR: baseline covering one private helper covered the second" >&2
  exit 1
fi
grep -Fq "RetiredProbabilityTestFixtures.PrivateB:" "$fixture_tmp/private-partial.log" || \
  grep -Fq "RetiredProbabilityTestFixtures.PrivateA:" "$fixture_tmp/private-partial.log"
./scripts/lake-locked.sh exe retiredsweep \
    --root RetiredProbabilityTestFixtures.PrivateA \
    --root RetiredProbabilityTestFixtures.PrivateB \
    --check --baseline "$fixture_tmp/private-full.json"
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
