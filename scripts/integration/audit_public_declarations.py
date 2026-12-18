#!/usr/bin/env python3
"""Find repeated public declaration names in tracked production and Research sources.

This lexical ownership audit is not a Lean elaborator. In particular, exports,
notations and automatically generated declarations are left to actual module
compilation. Module-default private declarations are deliberately excluded.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from extract_downstream_extensions import (
    DECL_KINDS, MODIFIERS, lexical_mask, name_components, normalize_command,
    normalize_name, parse_commands,
)


ROOT = Path(__file__).resolve().parents[2]
SOURCE_ROOTS = ("ArkLib",)
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def has_explicit_public(text: str) -> bool:
    """Whether a masked command's leading attributes/modifiers include `public`.

    Attribute arguments can contain nested brackets (``@[foo [bar]]``,
    ``@[foo (x := [1, 2])]``), so scan each ``@[...]`` by bracket depth
    instead of stopping at the first ``]``. The text is lexically masked,
    so brackets inside strings/comments are already blanked. After the
    attributes, any run of declaration modifiers is scanned, so ``public``
    need not be the first modifier.
    """
    index = 0
    while index < len(text) and text[index].isspace():
        index += 1
    while text.startswith("@[", index):
        depth = 0
        while index < len(text):
            if text[index] == "[":
                depth += 1
            elif text[index] == "]":
                depth -= 1
                if depth == 0:
                    index += 1
                    break
            index += 1
        else:
            return False
        while index < len(text) and text[index].isspace():
            index += 1
    modifiers = []
    while match := IDENT.match(text, index):
        word = match.group()
        if word not in MODIFIERS:
            break
        modifiers.append(word)
        index = match.end()
        while index < len(text) and text[index].isspace():
            index += 1
    return "public" in modifiers


def public_declarations(source: str) -> list[dict]:
    """Track visibility through namespace/section scopes, including public sections."""
    commands = parse_commands(source, strict=False)
    masked, _ = lexical_mask(source)
    # Visibility frames mirror parse_commands' scope stack: a compound
    # namespace opens one scope per component and a named `end` closes
    # every scope up to its match. One frame per command desyncs from the
    # namespace parse_commands reports, missing public declarations after
    # a partial close and leaking private ones after a compound close.
    visibility = [("root", "", not any(command.kind == "module"
                                       for command in commands))]
    records = []
    for command in commands:
        # command.public covers a modifier on its own line before the
        # command (`public\ntheorem foo`), which token_start does not reach.
        is_public = command.public or has_explicit_public(
            masked[command.token_start:command.end])
        visible = (visibility[-1][2] or is_public) and not command.private
        if command.kind in DECL_KINDS and command.full_name and visible:
            normalized = normalize_command(source[command.start:command.end])
            records.append({
                "name": command.full_name,
                "line": command.line,
                "kind": command.kind,
                "command_sha256": hashlib.sha256(normalized.encode()).hexdigest(),
            })
        if command.kind == "namespace":
            # `_root_` after `namespace` is a literal component (see
            # parse_commands); only declaration names escape via `_root_.`.
            parts = name_components(command.name)
            frame = False if command.private else visibility[-1][2] or is_public
            visibility.extend(("namespace", normalize_name(part), frame)
                              for part in parts)
        elif command.kind == "section":
            frame = False if command.private else visibility[-1][2] or is_public
            # Dotted section names nest per component (see parse_commands),
            # so `end Baz` / `end Bar` each pop one visibility frame.
            visibility.extend(
                ("section", normalize_name(part), frame)
                for part in name_components(command.name))
        elif command.kind == "mutual":
            # A `mutual ... end` block is a scope of its own; its bare `end`
            # must pop this frame, not the enclosing namespace/section.
            visibility.append(("mutual", "", visibility[-1][2]))
        elif command.kind == "end" and len(visibility) > 1:
            if command.name:
                end_name = normalize_name(command.name)
                matching = [i for i, (scope, label, _) in enumerate(visibility)
                            if i and (label == end_name or ".".join(
                                part for kind, part, _ in visibility[i:]
                                if kind == scope) == end_name)]
                if matching:
                    del visibility[matching[-1]:]
            else:
                visibility.pop()
    return records


def audit(root: Path = ROOT, limit: int = 50) -> dict:
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--", *SOURCE_ROOTS], cwd=root,
    ).decode(errors="surrogateescape").split("\0")
    owners = defaultdict(list)
    failures = []
    inventory = hashlib.sha256()
    source_count = record_count = 0
    for path in sorted(set(paths)):
        file = root / path
        if not path.endswith(".lean") or path.startswith("ArkLib/Tests/"):
            continue
        if not file.is_file():
            # A tracked source missing from the worktree (pending
            # deletion, broken symlink) must fail the audit, not shrink
            # it: skipping it can hide the very duplicate names and
            # inventory the audit exists to report.
            failures.append({"path": path,
                             "error": "tracked source missing from worktree"})
            continue
        source = file.read_bytes()
        source_count += 1
        inventory.update(path.encode(errors="surrogateescape") + b"\0"
                         + hashlib.sha256(source).digest())
        try:
            records = public_declarations(source.decode())
        except (ValueError, UnicodeError) as error:
            failures.append({"path": path, "error": str(error)})
            continue
        for record in records:
            name = record.pop("name")
            owners[name].append({"path": path, **record})
            record_count += 1
    duplicates = {name: declarations for name, declarations in sorted(owners.items())
                  if len(declarations) > 1}
    return {
        "method": "Tracked named public commands, with module-default privacy and nested scope visibility.",
        "limitations": "Lexical candidate audit; exports, syntax and generated names require actual Lean compilation.",
        "source_roots": list(SOURCE_ROOTS),
        "source_files": source_count,
        "source_inventory_sha256": inventory.hexdigest(),
        "public_named_records": record_count,
        "duplicate_names": len(duplicates),
        "duplicates": dict(list(duplicates.items())[:limit]),
        "duplicates_truncated": len(duplicates) > limit,
        "parse_failure_count": len(failures),
        "parse_failures": failures[:limit],
        "parse_failures_truncated": len(failures) > limit,
    }



class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so a repeated scalar option silently
    re-aims the run at the second value and drops the first. Each such
    option names one value, so a second spelling is ambiguous, not an
    override.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_options", None)
        if seen is None:
            seen = set()
            namespace._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--output", action=_SingleValueAction, type=Path, help="Write the bounded JSON report to this path.")
    parser.add_argument("--limit", action=_SingleValueAction, type=int, default=50, help="Maximum reported names/failures (default: 50).")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be positive")
    if args.output:
        # Refuse before auditing: writing the report over a tracked
        # Lean source destroys the file the audit just read, and a
        # missing parent directory tracebacked only after the audit.
        try:
            resolved = args.output.resolve()
            if (resolved.suffix.casefold() == ".lean"
                    or any(resolved.is_relative_to((ROOT / root).resolve())
                           for root in SOURCE_ROOTS)):
                parser.error(f"--output must not overwrite a source file: {args.output}")
            if not args.output.parent.is_dir():
                parser.error(f"--output parent is not a directory: {args.output}")
            if args.output.is_symlink() or (resolved.exists() and (
                    not resolved.is_file() or resolved.stat().st_nlink > 1)):
                parser.error(f"--output must be a regular file without aliases: {args.output}")
            # The .lean/ArkLib check above only protects Lean sources:
            # --output could still name any other tracked file (this
            # script itself, lakefile.toml, a tracked JSON manifest)
            # and the report would overwrite it after the audit. Refuse
            # every tracked in-repo target except the documented
            # snapshot this audit exists to refresh; new/untracked and
            # out-of-repo outputs stay allowed.
            root = ROOT.resolve()
            snapshot = root / "scripts/integration/public-declaration-audit.json"
            if resolved.is_relative_to(root) and resolved != snapshot:
                relative = resolved.relative_to(root).as_posix()
                tracked = subprocess.run(
                    ["git", "ls-files", "--error-unmatch", "--", relative],
                    cwd=ROOT, capture_output=True, check=False)
                if tracked.returncode == 0:
                    parser.error(
                        f"--output must not overwrite a tracked file: {args.output}")
                if tracked.returncode != 1:
                    raise OSError(
                        "cannot tell whether --output is tracked: "
                        + tracked.stderr.decode(errors="replace").strip())
            if not (os.access(resolved, os.W_OK) if resolved.exists()
                    else os.access(resolved.parent, os.W_OK | os.X_OK)):
                parser.error(f"--output is not writable: {args.output}")
        except (OSError, RuntimeError) as error:
            parser.error(f"invalid --output {args.output}: {error}")
    report = audit(limit=args.limit)
    if args.output:
        args.output.write_text(json.dumps(report, ensure_ascii=True, indent=2) + "\n")
    print(f"Public declaration audit: {report['public_named_records']} records; "
          f"{report['duplicate_names']} repeated names; {report['parse_failure_count']} parse failures")
    if not args.output:
        print(json.dumps(report, ensure_ascii=True, indent=2))
    return int(bool(report["duplicate_names"] or report["parse_failure_count"]))


if __name__ == "__main__":
    raise SystemExit(main())
