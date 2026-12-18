#!/usr/bin/env bash
# Compile a local fixture without loading any project or Mathlib modules.
set -eu

# This wrapper takes no arguments; refuse them instead of silently
# dropping a mistyped flag (including --help) and compiling the proof-dependency fixtures anyway.
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/test-proof-dependencies.sh" >&2
  exit 2
fi

repo=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$repo"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"

cat > "$tmp/Reuse.lean" <<'LEAN'
namespace Reuse
theorem used (p : Prop) (hp : p) : p := hp
private theorem helper (p : Prop) (hp : p) : p := used p hp
theorem transitive (p : Prop) (hp : p) : p := helper p hp
theorem unused (p : Prop) (hp : p) : p := by
  have _discarded := used p hp
  exact hp
end Reuse
LEAN
lean --root="$tmp" -o "$tmp/Reuse.olean" "$tmp/Reuse.lean"

check_case() {
  subject="$1" expected="$2" dependency="$3" code=0
  printf '{"requirements":[{"theorem":"Reuse.%s","module":"Reuse","mustDependOn":["Reuse.%s"]}]}\n' \
    "$subject" "$dependency" >"$tmp/rules.json"
  lean --run scripts/ProofDependencies.lean "$tmp/rules.json" >"$tmp/result" 2>&1 || code=$?
  if [ "$code" -ne "$expected" ]; then
    cat "$tmp/result" >&2
    printf 'Expected exit %s for %s, got %s\n' "$expected" "$subject" "$code" >&2
    exit 1
  fi
}

check_case transitive 0 used
check_case unused 1 used
check_case transitive 2 unknown
check_case transitive 2 transitive
printf 'Proof dependency fixtures passed.\n'
