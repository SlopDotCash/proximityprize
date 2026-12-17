#!/usr/bin/env bash
# Run only between build and cache steps on a disposable hosted runner.
set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag (including --help) and running anyway.
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/ci-stop-lean.sh" >&2
  exit 2
fi
if [[ ${GITHUB_ACTIONS:-} != true || ${RUNNER_ENVIRONMENT:-} != github-hosted || ${RUNNER_OS:-} != Linux ]]; then
  echo "Refusing process cleanup outside a GitHub-hosted Linux runner." >&2
  exit 1
fi
# pkill/pgrep exit 1 means "no process matched"; any other nonzero status
# (2 usage, 3 fatal, 127 missing tool) means the process table could not be
# read at all. Treating that as "no Lean workers" would archive a build
# tree that may still be changing, so only exit 1 counts as stopped.
stop_process() {
  local status=0
  pkill "-$2" -x "$1" || status=$?
  if (( status > 1 )); then
    echo "Cannot signal $1 workers (pkill exited $status); refusing to archive a changing build tree." >&2
    exit 1
  fi
}
lean_running() {
  local status=0
  pgrep -x lean >/dev/null || status=$?
  case "$status" in
    0) return 0 ;;
    1) return 1 ;;
    *)
      echo "Cannot tell whether Lean workers remain (pgrep exited $status); refusing to archive a changing build tree." >&2
      exit 1
      ;;
  esac
}
# Stop the scheduler first so it cannot launch another writer during cleanup.
stop_process lake KILL
stop_process lean TERM
for ((attempt = 0; attempt < 20; attempt++)); do
  if ! lean_running; then
    echo "Lean workers stopped; cache files are no longer being written."
    exit 0
  fi
  sleep 1
done
stop_process lean KILL
for ((attempt = 0; attempt < 10; attempt++)); do
  if ! lean_running; then
    echo "Lean workers stopped after forced termination."
    exit 0
  fi
  sleep 1
done
echo "Lean workers remain; refusing to archive a changing build tree." >&2
exit 1
