#!/usr/bin/env bash

set -eo pipefail

# # Style linter

# ## Usage

# Run this script from the root of mathlib using:
# ./scripts/lint-style.sh

# ## Purpose

# The style linter checks for new style issues,
# and maintains a list of exceptions for legacy reasons.
# Ideally, the length of the list of exceptions tends to 0.

# Examples of issues that are checked for are:
# * existence of copyright header
# * existence of module docstrings (in the right place)
# * line length <= 100 (unless URL)

# ## Implementation details

# There are two parts.
# 1. A Python script `scripts/lint-style.py` that lints the contents of a Lean file.
#    This script is called below on all Lean files in the repository.
#    Exceptions are maintained in `scripts/style-exceptions.txt`.
# 2. The remainder of this shell script
#    contains some lints on the global repository.
#

################################################################################

# Everything below is relative to the repository root (scripts/...,
# ArkLib/...): run from a subdirectory, the touch/open/git paths would
# resolve against the caller's cwd and the lint would die on a missing
# scripts/style-exceptions.txt -- or, worse, lint the wrong tree.
# Resolve this script's own directory, following symlinks, like pg-warm.sh.
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)"
  script_path="$(readlink "$script_path")"
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
cd "$(cd "$(dirname "$script_path")" && pwd -P)/.." || exit 1

# 1. Call the Lean file linter, implemented in Python

touch scripts/style-exceptions.txt

# Canonical module style is enforced by the Lean-native upstream linter.
# This compatibility check keeps the existing baseline for classic extensions.
# NUL-delimited throughout: a tracked path containing a space (or a
# non-ASCII byte, which git would otherwise quote) must reach
# lint-style.py as one argument, or that file is never linted. Paths
# stay as bytes end to end so a non-UTF-8 filename cannot crash the
# selector with a UnicodeDecodeError.
python3 - <<'PYTHON' | xargs -0 ./scripts/lint-style.py "$@"
import json
import subprocess
import sys
canonical = {path.encode()
             for path in json.load(open("scripts/arklib-upstream.json"))["files"]}
raw = subprocess.check_output(["git", "ls-files", "-z", "--", "ArkLib/*.lean"])
paths = [path for path in raw.split(b"\0") if path]
selected = sorted(path for path in set(paths) - canonical
                  if not path.startswith(b"ArkLib/Tests/"))
# BSD xargs can skip its command entirely on an empty input.
if not selected:
    sys.exit("No classic Lean sources selected for style checking")
sys.stdout.buffer.write(b"".join(path + b"\0" for path in selected))
PYTHON

# 2.1 Check for executable bit on Lean files

# Tracked files only, like the case-clash check below: a bare `find .`
# also scans `.lake/` dependency checkouts and untracked scratch files,
# whose executable bits say nothing about this repository.
# The tracked mode is the bit that lands in the repository: judging by
# the worktree stat missed a tracked executable file that is deleted or
# sparse-checked-out (no file to stat), and flagged an unstaged chmod
# that a fresh checkout would not have. `git ls-files -s` reports the
# index mode (100755) directly.
executable_files="$(git ls-files -s -z -- '*.lean' | python3 -c '
import os
import sys

seen = set()
for entry in sys.stdin.buffer.read().split(b"\0"):
    if not entry:
        continue
    metadata, path = entry.split(b"\t", 1)
    if metadata.split()[0] == b"100755" and path not in seen:
        seen.add(path)
        print(os.fsdecode(path))
')"

if [[ -n "$executable_files" ]]
then
	echo "ERROR: The following Lean files have the executable bit set."
	echo "$executable_files"
	exit 1
fi

# 2.2 Check that there are no filenames with the same lower-case reduction

# `uniq -D`: print all duplicate lines
ignore_case_clashes="$(git ls-files | sort --ignore-case | uniq -D --ignore-case)"

if [ -n "${ignore_case_clashes}" ]; then
	printf $'The following files have the same lower-case form:\n\n%s\n
Please, make sure to avoid such clashes!\n' "${ignore_case_clashes}"
	exit 1
fi
