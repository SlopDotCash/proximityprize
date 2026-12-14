#!/usr/bin/env bash

set -u

# ArkLib/ is relative to the repository root, not the caller's cwd: run
# from anywhere else, find matched nothing and the check passed vacuously.
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 1
if [ ! -d ArkLib ]; then
    echo "ArkLib directory not found; cannot check whitespace." >&2
    exit 1
fi

# Materialize the file list and check find's status: feeding the loops
# from a process substitution never checks it, so a find that fails
# partway (an unreadable ArkLib subdirectory) would check a partial
# list and could still pass. The caller removes the list file.
list_lean_files() {
    local list_file
    list_file="$(mktemp)" || return 1
    if ! find -L ArkLib -type f -name '*.lean' -print0 > "$list_file"; then
        echo "Failed to enumerate ArkLib/*.lean files; cannot check whitespace." >&2
        rm -f "$list_file"
        return 1
    fi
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
