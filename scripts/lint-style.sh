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

# 1. Call the Lean file linter, implemented in Python

touch scripts/style-exceptions.txt

# Canonical module style is enforced by the Lean-native upstream linter.
# This compatibility check keeps the existing baseline for classic extensions.
python3 - <<'PYTHON' | xargs ./scripts/lint-style.py "$@"
import json
import subprocess
canonical = set(json.load(open("scripts/arklib-upstream.json"))["files"])
paths = subprocess.check_output(["git", "ls-files", "--", "ArkLib/*.lean"], text=True).splitlines()
print("\n".join(sorted(path for path in set(paths) - canonical
                       if not path.startswith("ArkLib/Tests/"))))
PYTHON

# 2.1 Check for executable bit on Lean files

# Tracked files only, like the case-clash check below: a bare `find .`
# also scans `.lake/` dependency checkouts and untracked scratch files,
# whose executable bits say nothing about this repository.
executable_files="$(git ls-files -z -- '*.lean' | python3 -c '
import os
import sys

for path in sys.stdin.buffer.read().split(b"\0"):
    if path and os.path.isfile(path) and not os.path.islink(path) \
            and os.stat(path).st_mode & 0o111:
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
