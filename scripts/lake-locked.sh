#!/usr/bin/env bash

# Serialized lake wrapper for multi-agent checkouts.
#
# Problem this solves (observed 2026-06-11): N agents each run `lake build`
# concurrently in the same checkout. Each lake spawns ~#cores lean workers, so
# 7 builds -> 60+ lean.exe on 12 cores, olean writes race each other and with
# `lake exe cache get`, artifacts corrupt, builds die at code 143, and agents
# whose mathlib cache got clobbered silently fall back to compiling all of
# Mathlib from source. The box pegs at 100% CPU and nothing finishes.
#
# Usage: drop-in replacement for `lake`:
#   ./scripts/lake-locked.sh build ArkLib.Some.Target
#   ./scripts/lake-locked.sh exe cache get
#
# What it does before running lake:
#   1. Per-checkout exclusive lock (.lake/agent-build.lock) — at most one lake
#      invocation per checkout, ever. A second invocation waits, then gets a
#      warm incremental build instead of a corrupting race.
#   2. Machine-wide build slots (~/.cache/lake-build-slots, default 2) — caps
#      total concurrent lake invocations across ALL checkouts/worktrees.
#   3. Mathlib cache guard — if .lake/packages/mathlib exists but its root
#      olean is missing, runs `lake exe cache get` first (inside the lock) so
#      the build never recompiles Mathlib from source.
#
# Locks are directories (mkdir is atomic everywhere, incl. Git Bash on
# Windows) with a heartbeat file refreshed every 30s. A lock whose heartbeat
# is older than LAKE_LOCKED_STALE_SECS (default 300) is reclaimed only if
# its recorded local owner PID is no longer alive.
#
# Env knobs:
#   LAKE_LOCKED_SLOTS=N         max machine-wide concurrent builds (default 2)
#   LAKE_LOCKED_STALE_SECS=N    heartbeat age before a lock is stolen (default 300)
#   LAKE_LOCKED_HEARTBEAT_SECS=N heartbeat interval (default 30; less than stale age)
#   LAKE_LOCKED_TIMEOUT_SECS=N  max lock wait, checkout or slot (default 7200)
#   LAKE_LOCKED_DISABLE=1       bypass entirely (plain `lake "$@"`)

set -euo pipefail

if [[ "${LAKE_LOCKED_DISABLE:-0}" == "1" ]]; then
  exec lake "$@"
fi

REPO_ROOT="$(git rev-parse --show-toplevel 2>/dev/null || pwd)"
cd "$REPO_ROOT"

SLOTS="${LAKE_LOCKED_SLOTS:-2}"
STALE="${LAKE_LOCKED_STALE_SECS:-300}"
HEARTBEAT_SECS="${LAKE_LOCKED_HEARTBEAT_SECS:-30}"
TIMEOUT="${LAKE_LOCKED_TIMEOUT_SECS:-7200}"
SLOT_ROOT="${LAKE_LOCKED_SLOT_DIR:-$HOME/.cache/lake-build-slots}"
CHECKOUT_LOCK="$REPO_ROOT/.lake/agent-build.lock"

# Fail fast on a malformed knob: SLOTS=0 (or non-numeric) makes the slot loop
# below spin forever while holding the checkout lock, deadlocking the whole
# checkout, and HEARTBEAT_SECS=0/non-numeric makes `sleep` return at once so
# the heartbeat loop busy-spins. Leading zeros are rejected too: bash
# arithmetic would read them as octal. Magnitude is capped at 9 digits:
# bash arithmetic is signed 64-bit, so a knob at or past 2^63 wraps to a
# non-positive loop bound and spins the same way.
check_knob() {
  case "$2" in
    ''|*[!0-9]*|0*|??????????*)
      echo "lake-locked: $1 must be a positive integer of at most 9 digits, got '$2'" >&2
      exit 2
      ;;
  esac
}
check_knob LAKE_LOCKED_SLOTS "$SLOTS"
check_knob LAKE_LOCKED_STALE_SECS "$STALE"
check_knob LAKE_LOCKED_HEARTBEAT_SECS "$HEARTBEAT_SECS"
check_knob LAKE_LOCKED_TIMEOUT_SECS "$TIMEOUT"

mkdir -p "$REPO_ROOT/.lake" "$SLOT_ROOT"

now_s() { date +%s; }

# Heartbeat age of a lock dir; prints a huge number if unreadable.
lock_age() {
  local hb now
  hb="$(cat "$1/heartbeat" 2>/dev/null || true)"
  if [[ ! "$hb" =~ ^[0-9]+$ ]]; then
    # mkdir happened but heartbeat not written yet (or holder died mid-setup):
    # fall back to the dir's own mtime so a fresh lock is not insta-stolen.
    hb="$(stat -c %Y "$1" 2>/dev/null || stat -f %m "$1" 2>/dev/null || echo 0)"
  fi
  now="$(now_s)"
  if (( ${#hb} > 12 || hb > now )); then
    echo $(( STALE + 1 ))
    return
  fi
  echo $(( now - hb ))
}

# A delayed heartbeat is not evidence that its local owner has exited.
owner_alive() {
  local owner_pid
  owner_pid="$(awk 'NR == 1 { print $1 }' "$1/owner" 2>/dev/null || true)"
  [[ "$owner_pid" =~ ^[0-9]+$ ]] && (( ${#owner_pid} <= 10 && 10#$owner_pid > 0 )) && kill -0 "$owner_pid" 2>/dev/null
}

# Steal claims held by this process, removed by release_all if it is
# interrupted mid-steal.
STEAL_CLAIMS=()

# steal_stale_lock <lockdir> <label> — remove a lock whose heartbeat is stale
# and whose owner is dead, under a per-incarnation claim. Without the claim
# two waiters can both pass the stale check on the same dead lock: the first
# removes and retakes it, then the second's already-decided `rm -rf` deletes
# the first's fresh lock and both run lake holding the "exclusive" lock. The
# claim name carries the stale owner's pid and heartbeat, so a claim left by
# a waiter killed mid-steal can only block stealing that same dead
# incarnation, never a later holder's lock. The lock is re-checked under the
# claim, so a lock released and retaken by a live holder is never removed.
steal_stale_lock() {
  local lock="$1" label="$2" owner_pid heartbeat claim age
  owner_pid="$(awk 'NR == 1 { print $1 }' "$lock/owner" 2>/dev/null || true)"
  heartbeat="$(cat "$lock/heartbeat" 2>/dev/null || true)"
  [[ "$owner_pid" =~ ^[0-9]+$ ]] || owner_pid=0
  [[ "$heartbeat" =~ ^[0-9]+$ ]] || heartbeat=0
  claim="$lock.steal-$owner_pid-$heartbeat"
  mkdir "$claim" 2>/dev/null || return 1
  STEAL_CLAIMS+=("$claim")
  echo "$$" > "$claim/owner" 2>/dev/null || true
  if [[ -d "$lock" ]]; then
    age="$(lock_age "$lock")"
    if (( age > STALE )) && ! owner_alive "$lock"; then
      echo "lake-locked: stealing stale $label lock (heartbeat ${age}s old)" >&2
      rm -rf "$lock" 2>/dev/null || true
    fi
  fi
  rm -rf "$claim" 2>/dev/null || true
  return 0
}

# acquire <lockdir> <label> — blocks until the lock is held.
acquire() {
  local lock="$1" label="$2" started waited age
  started="$(now_s)"
  while :; do
    if mkdir "$lock" 2>/dev/null; then
      # A failed heartbeat/owner write must not orphan the lock: under
      # `set -e` the heartbeat redirect alone would exit before the caller
      # records the lock in HELD_LOCKS, leaving a directory no trap removes,
      # and a tolerated owner-write failure leaves a lock `owner_alive`
      # cannot attribute, so it can be stolen from under this process once
      # the heartbeat ages. Remove the just-created lock and fail instead.
      if ! now_s > "$lock/heartbeat" || ! echo "$$ $label $(pwd)" > "$lock/owner"; then
        rm -rf "$lock" 2>/dev/null || true
        echo "lake-locked: cannot initialise $label lock $lock" >&2
        exit 2
      fi
      return 0
    fi
    # Holder may have released between our mkdir and now — retry immediately.
    # But a lock path that exists as a non-directory (a stray regular file,
    # a dangling symlink) can never be released or go stale: retrying would
    # busy-spin here forever, past even the wait timeout below, which this
    # branch never reaches. Fail fast and let a human remove it.
    if [[ ! -d "$lock" ]]; then
      if [[ -e "$lock" || -L "$lock" ]]; then
        echo "lake-locked: $label lock path $lock exists and is not a directory; remove it and retry" >&2
        exit 2
      fi
      continue
    fi
    age="$(lock_age "$lock")"
    if (( age > STALE )) && ! owner_alive "$lock"; then
      # Another waiter may hold the steal claim; then fall through to the
      # wait below instead of spinning on the claim.
      if steal_stale_lock "$lock" "$label"; then
        continue
      fi
    fi
    waited=$(( $(now_s) - started ))
    if (( waited > TIMEOUT )); then
      echo "lake-locked: timed out after ${waited}s waiting for $label lock $lock" >&2
      exit 75
    fi
    if (( waited % 60 < 5 )); then
      echo "lake-locked: waiting for $label lock ($(cat "$lock/owner" 2>/dev/null || echo '?')), ${waited}s..." >&2
    fi
    sleep 5
  done
}

HELD_LOCKS=()
HB_PIDS=()

# Remove a lock directory only while its recorded owner is this process.
# A lock this process held can have been stolen and retaken by another
# holder in the meantime (e.g. its owner file was lost, so `owner_alive`
# could not attribute it); blindly `rm -rf`-ing the path on exit would then
# delete the new holder's live lock and let a third process in alongside it
# -- the unserialised race this wrapper exists to prevent. The same applies
# to a steal claim another waiter has since recreated for the same dead
# incarnation.
remove_owned_lock() {
  local lock="$1" owner_pid
  owner_pid="$(awk 'NR == 1 { print $1 }' "$lock/owner" 2>/dev/null || true)"
  [[ "$owner_pid" == "$$" ]] && rm -rf "$lock" 2>/dev/null || true
}

release_all() {
  local hb
  for hb in "${HB_PIDS[@]:-}"; do
    [[ -n "$hb" ]] && kill "$hb" 2>/dev/null || true
  done
  local l
  for l in "${HELD_LOCKS[@]:-}"; do
    [[ -n "$l" ]] && remove_owned_lock "$l"
  done
  for l in "${STEAL_CLAIMS[@]:-}"; do
    [[ -n "$l" ]] && remove_owned_lock "$l"
  done
}
trap release_all EXIT
# A signal trap that only releases and returns does not stop the wrapper:
# bash resumes the wait loop after the handler, so a SIGTERM sent while
# waiting for a build slot released the checkout lock, was then ignored,
# and the wrapper went on to run lake holding no checkout lock at all --
# exactly the unserialized race this wrapper exists to prevent. Exit with
# the conventional 128+signal status instead (the EXIT trap re-runs
# release_all, which is idempotent).
trap 'release_all; exit 130' INT
trap 'release_all; exit 143' TERM

# Each acquired lock needs a heartbeat immediately, including while this process
# waits for its next lock. A subshell snapshots the array of held locks, so use
# one worker per lock rather than starting an array-based worker before the slot.
# The worker also watches its owner: if this process is killed outright (SIGKILL,
# OOM) the EXIT trap never runs, and an orphaned worker that kept refreshing the
# heartbeat would keep the lock fresh forever, so it could never go stale and be
# reclaimed. Stop refreshing once the owner is gone and let the lock age out.
heartbeat_lock() {
  local lock="$1" owner="$$"
  (
    while kill -0 "$owner" 2>/dev/null; do
      # Stop if the lock was stolen and retaken: refreshing the new
      # holder's heartbeat from here would keep its lock fresh even if
      # that holder dies, so it could never go stale and be reclaimed.
      [[ "$(awk 'NR == 1 { print $1 }' "$lock/owner" 2>/dev/null || true)" == "$owner" ]] || exit 0
      { now_s > "$lock/heartbeat.tmp" && mv -f "$lock/heartbeat.tmp" "$lock/heartbeat"; } \
        2>/dev/null || exit 0
      sleep "$HEARTBEAT_SECS"
    done
  ) &
  HB_PIDS+=("$!")
}

# 1. Per-checkout lock: serializes all lake invocations in this checkout.
acquire "$CHECKOUT_LOCK" "checkout"
HELD_LOCKS+=("$CHECKOUT_LOCK")
heartbeat_lock "$CHECKOUT_LOCK"

# 2. Machine-wide slot: caps concurrent builds across all checkouts.
SLOT_LOCK=""
slot_started="$(now_s)"
while [[ -z "$SLOT_LOCK" ]]; do
  # Arithmetic loop, not `seq`: command substitution would materialise the
  # whole 1..SLOTS list before the first iteration, so a huge SLOTS stalls
  # here (holding the checkout lock) even when slot-1 is free.
  blocked_slot=""
  blocked_count=0
  for ((i = 1; i <= SLOTS; i++)); do
    slot="$SLOT_ROOT/slot-$i"
    if mkdir "$slot" 2>/dev/null; then
      # As in acquire(): a failed heartbeat/owner write must not orphan
      # the slot (the heartbeat redirect would exit under `set -e` before
      # SLOT_LOCK is recorded) or leave it unattributable to owner_alive.
      if ! now_s > "$slot/heartbeat" || ! echo "$$ $(pwd)" > "$slot/owner"; then
        rm -rf "$slot" 2>/dev/null || true
        echo "lake-locked: cannot initialise build slot $slot" >&2
        exit 2
      fi
      SLOT_LOCK="$slot"
      break
    fi
    # As in acquire(): a slot path occupied by a non-directory can never
    # be released or go stale. Skip it while another slot may free up,
    # but if every slot is blocked this way, waiting would hang forever
    # (while holding the checkout lock) — fail fast instead.
    if [[ ! -d "$slot" && ( -e "$slot" || -L "$slot" ) ]]; then
      blocked_slot="$slot"
      blocked_count=$((blocked_count + 1))
      continue
    fi
    if [[ -d "$slot" ]] && (( $(lock_age "$slot") > STALE )) && ! owner_alive "$slot"; then
      steal_stale_lock "$slot" "build slot" || true
    fi
  done
  if [[ -z "$SLOT_LOCK" && "$blocked_count" -eq "$SLOTS" ]]; then
    echo "lake-locked: build slot path $blocked_slot exists and is not a directory; remove it and retry" >&2
    exit 2
  fi
  if [[ -z "$SLOT_LOCK" ]]; then
    # The slot wait gets the same timeout as the checkout-lock wait in
    # acquire(): without it, slots held by live owners (or a slot dir
    # whose owner heartbeat keeps refreshing) hang this process forever
    # while it holds the checkout lock, deadlocking the whole checkout
    # with no diagnostic and no way out but a kill.
    slot_waited=$(( $(now_s) - slot_started ))
    if (( slot_waited > TIMEOUT )); then
      echo "lake-locked: timed out after ${slot_waited}s waiting for a build slot in $SLOT_ROOT" >&2
      exit 75
    fi
    sleep 5
  fi
done
HELD_LOCKS+=("$SLOT_LOCK")
heartbeat_lock "$SLOT_LOCK"

# 3. Mathlib cache guard: never let a build fall back to compiling Mathlib
#    from source because the olean cache is missing or was clobbered.
MATHLIB_PKG="$REPO_ROOT/.lake/packages/mathlib"
if [[ -d "$MATHLIB_PKG" ]] \
   && [[ ! -f "$MATHLIB_PKG/.lake/build/lib/lean/Mathlib.olean" ]] \
   && [[ ! -f "$MATHLIB_PKG/.lake/build/lib/Mathlib.olean" ]]; then
  echo "lake-locked: mathlib olean cache missing — running 'lake exe cache get' first" >&2
  lake exe cache get || echo "lake-locked: cache get failed; continuing (build may be slow)" >&2
fi

# 4. Source-policy plugins: link each shared library once before the main build.
#    In a `requiresModuleSystem` library, Lake 4.35 starts one `<plugin>:shared` link job per
#    module, and concurrent clang links of the same .so race ("no such file or directory").
#    With the plugins already up to date, those jobs only replay the trace.
if [[ "${1:-}" == "build" ]]; then
  lake build ArkLibLintPlugin:shared StopTacticPlugin:shared \
    || echo "lake-locked: plugin pre-link failed; continuing with the requested build" >&2
fi

lake "$@"
