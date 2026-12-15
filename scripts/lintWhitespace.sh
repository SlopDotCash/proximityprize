#!/usr/bin/env bash

set -u

# ArkLib/ is relative to the repository root, not the caller's cwd: run
# from anywhere else, find matched nothing and the check passed vacuously.
# Resolve this script's own directory, following symlinks: invoked through
# a symlink in another checkout (or through a symlinked scripts directory),
# `dirname "${BASH_SOURCE[0]}"` points at that other tree, so the check
# scanned -- and with -i rewrote -- its ArkLib instead of this checkout's,
# and reported success for files it never looked at.
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
    script_dir="$(cd "$(dirname "$script_path")" && pwd -P)" || exit 1
    script_path="$(readlink "$script_path")" || exit 1
    [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
script_dir="$(cd "$(dirname "$script_path")" && pwd -P)" || exit 1
cd "$script_dir/.." || exit 1
if [ ! -d ArkLib ]; then
    echo "ArkLib directory not found; cannot check whitespace." >&2
    exit 1
fi

# Only the read-only check follows links. Keep every resolved path inside
# the checkout and scan each directory once, preserving the path the caller
# sees under ArkLib. A bare find -L can escape the tree and BSD find can
# silently accept a directory cycle.
list_linked_sources() {
    python3 - <<'PYTHON'
import os
import stat
import sys
from pathlib import Path

root = Path.cwd()
seen = set()


def visit(path, ancestors):
    target = path.resolve(strict=True)
    if root not in target.parents:
        raise ValueError(f"symlink leaves the repository: {path}")
    mode = target.stat().st_mode
    if stat.S_ISDIR(mode):
        if target in ancestors:
            raise ValueError(f"symlink directory cycle: {path}")
        if target in seen:
            return
        seen.add(target)
        parents = ancestors | {target}
        for child in path.iterdir():
            visit(child, parents)
    elif stat.S_ISREG(mode) and path.name.endswith(".lean"):
        sys.stdout.buffer.write(os.fsencode(path) + b"\0")


try:
    visit(Path("ArkLib"), set())
except (OSError, RuntimeError, ValueError) as error:
    sys.exit(f"Failed to enumerate symlinked Lean sources: {error}")
PYTHON
}

# Materialize the file list and check find's status: feeding the loops
# from a process substitution never checks it, so a find that fails
# partway (an unreadable ArkLib subdirectory) would check a partial
# list and could still pass. The caller removes the list file.
list_lean_files() {
    local list_file path
    list_file="$(mktemp)" || return 1
    if ! find ArkLib \( -type l -o \( -type f -name '*.lean' \) \) -print0 > "$list_file"; then
        echo "Failed to enumerate ArkLib/*.lean files; cannot check whitespace." >&2
        rm -f "$list_file"
        return 1
    fi
    # Inspect the complete list before the first edit. Perl -pi would
    # replace file symlinks and write through symlinked directories.
    while IFS= read -r -d '' path; do
        if [ -L "$path" ]; then
            if [ "$is_inplace" -eq 1 ]; then
                echo "Refusing to fix whitespace through a symlink: $path" >&2
                rm -f "$list_file"
                return 1
            fi
            if ! list_linked_sources > "$list_file"; then
                rm -f "$list_file"
                return 1
            fi
            break
        fi
    done < "$list_file"
    printf '%s\n' "$list_file"
}

validate_spaces () {
    local issues_found=0
    local list_file
    list_file="$(list_lean_files)" || return 1
    while IFS= read -r -d '' file; do
        # Check for trailing whitespace and print line number if found.
        # grep exits 1 on no match but >1 on error (e.g. an unreadable
        # file); a process substitution would swallow the error and the
        # unchecked file would pass, so capture and check the status.
        local grep_output grep_status
        grep_output="$(grep -nE $'[[:blank:]](\r)?$' "$file")"
        grep_status=$?
        if [ "$grep_status" -gt 1 ]; then
            echo "Failed to check $file for trailing whitespace." >&2
            issues_found=1
        elif [ "$grep_status" -eq 0 ]; then
            while IFS=: read -r line_num line; do
                echo "Trailing whitespace found in $file at line $line_num: $line"
                issues_found=1
            done <<< "$grep_output"
        fi

        # Check if the last line ends with a new line
        if [ -s "$file" ] && [ "$(tail -c 1 "$file" | od -An -t x1 | tr -d '[:space:]')" != "0a" ]; then
            echo "Last line does not end with a new line in: $file"
            issues_found=1
        fi
    done < "$list_file"
    rm -f "$list_file"

    if [ "$issues_found" -ne 0 ]; then
        echo "Run \`bash ./scripts/lintWhitespace.sh -i\` to fix whitespace issues."
    fi

    return "$issues_found"
}

fix_spaces_inplace() {
    local status=0
    local list_file
    list_file="$(list_lean_files)" || return 1
    while IFS= read -r -d '' file; do
        # Perl's in-place mode has the same syntax on GNU/Linux and macOS.
        # An empty file is clean (the check guards on [ -s ]), so the
        # final-newline append must not turn it into a one-newline file.
        # A perl failure (e.g. a read-only file) must not be masked by a
        # later file succeeding: accumulate and report it.
        if ! perl -0777 -pi -e 's/[ \t]+(?=\r?\n)//g; s/[ \t]+(?=\r?\z)//; s/\z/\n/ if length && !/\n\z/' "$file"; then
            echo "Failed to fix whitespace in $file." >&2
            status=1
        fi
    done < "$list_file"
    rm -f "$list_file"
    return "$status"
}

is_inplace=0

while getopts ":i" option; do
  case $option in
    i)
      is_inplace=1 ;;
    *)
      echo "Usage: $0 [-i]"
      exit 1
      ;;
  esac
done
shift $((OPTIND - 1))

# Positional arguments are not part of the interface: silently ignoring
# one means `lintWhitespace.sh somefile` checks the whole tree instead of
# the named file, and `-i extra` rewrites files behind a mistyped flag.
if [ "$#" -ne 0 ]; then
  echo "Usage: $0 [-i]" >&2
  exit 1
fi

if [ "$is_inplace" -eq 1 ]; then
    fix_spaces_inplace
else
    validate_spaces
fi
