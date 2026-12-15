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
# Stop the scheduler first so it cannot launch another writer during cleanup.
pkill -KILL -x lake || [[ $? == 1 ]]
pkill -TERM -x lean || [[ $? == 1 ]]
for ((attempt = 0; attempt < 20; attempt++)); do
  # pgrep exit 1 means no worker; exit 2/3 means pgrep itself failed and the
  # worker state is unknown, so refuse instead of reporting success.
  pgrep_status=0
  pgrep -x lean >/dev/null || pgrep_status=$?
  if [[ $pgrep_status == 1 ]]; then
    echo "Lean workers stopped; cache files are no longer being written."
    exit 0
  elif [[ $pgrep_status != 0 ]]; then
    echo "pgrep failed (exit $pgrep_status); refusing to archive a possibly changing build tree." >&2
    exit 1
  fi
  sleep 1
done
pkill -KILL -x lean || [[ $? == 1 ]]
for ((attempt = 0; attempt < 10; attempt++)); do
  pgrep_status=0
  pgrep -x lean >/dev/null || pgrep_status=$?
  if [[ $pgrep_status == 1 ]]; then
    echo "Lean workers stopped after forced termination."
    exit 0
  elif [[ $pgrep_status != 0 ]]; then
    echo "pgrep failed (exit $pgrep_status); refusing to archive a possibly changing build tree." >&2
    exit 1
  fi
  sleep 1
done
echo "Lean workers remain; refusing to archive a changing build tree." >&2
exit 1
