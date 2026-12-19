#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Report the scope of a branch against its pull request base.

The `make-pr-ready` skill uses this script to find what a branch contributes. A plain
`git diff origin/main...HEAD` is wrong in two common cases:

- Uncommitted work: the script compares the work tree, not `HEAD`, with the merge base of the
  base and `HEAD`. Thus a later edit does not hide an earlier rename or addition, and a file that
  a later change restores is not deleted.
- A merge in progress: the script compares the work tree with the merge base of the selected
  base and both parents of the pending merge. The selected base need not be the branch being merged.

The CI guard for generated files compares the merge base with the head of the pull request. This
script uses the same comparison, so it does not report a change that only the base made.

Commands:
  summary      the changed files, deleted paths, generated-file drift, and working files
  files        the changed paths, one on each line
  deleted      the deleted and renamed paths, one on each line
  stale-refs   the tracked lines that still refer to a deleted path
  restore-generated
               restore the generated KB files of the merge base; during a merge, of the
               merge base of the base, HEAD, and MERGE_HEAD

The default base is `origin/main`. Run `git fetch` first, so that the base is current.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import urlsplit

import lean_lexer

CANONICAL_REMOTE = "Verified-zkEVM/ArkLib"
GENERATED = "docs/kb/_generated/"
SWEEP_EXCLUDES = [":!docs/kb/_generated", ":!ArkLib.lean"]
# A basename that many directories share. A search for it finds only noise.
COMMON_BASENAMES = {"README.md", "index.md", "Basic.lean", "Defs.lean"}
CURATED_PREFIXES = ("docs/wiki/", "docs/skills/", "docs/design/", "docs/kb/papers/",
                    "docs/kb/sources/", "blueprint/", ".github/")
CURATED_FILES = {"README.md", "ROADMAP.md", "CONTRIBUTING.md", "BACKGROUND.md", "AGENTS.md"}


@dataclass(frozen=True)
class Change:
    status: str
    path: str
    old_path: str | None = None


def repository_root() -> Path:
    """Return the repository root even when the caller is in a subdirectory."""
    result = subprocess.run(["git", "rev-parse", "--show-toplevel"], check=True,
                            capture_output=True, text=True, encoding="utf-8",
                            errors="surrogateescape")
    return Path(result.stdout.strip())


def git(*args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], check=check, capture_output=True, text=True,
                          encoding="utf-8", errors="surrogateescape",
                          cwd=repository_root())


def merge_in_progress() -> bool:
    return git("rev-parse", "--verify", "-q", "MERGE_HEAD", check=False).returncode == 0


def parse_name_status(output: str) -> list[Change]:
    """Read NUL-delimited status records as literal paths."""
    changes = []
    fields = iter(output.split("\0"))
    for entry in fields:
        if not entry:
            continue
        status = entry[0]
        source = next(fields)
        if status in "RC":
            changes.append(Change(status, next(fields), source))
        else:
            changes.append(Change(status, source))
    return changes


def merge_base(base: str) -> str:
    """Return the commit that the branch starts from, as the CI guard computes it.

    During a merge, include both parents of the hypothetical merge commit.
    """
    if merge_in_progress():
        return git("merge-base", base, "HEAD", "MERGE_HEAD").stdout.strip()
    return git("merge-base", base, "HEAD").stdout.strip()


def changes(base: str) -> list[Change]:
    """Return the changes that the branch contributes, with uncommitted work included."""
    # One comparison of the work tree with the merge base gives the net change. A union of the
    # committed and the uncommitted statuses loses a rename or an addition after a later edit.
    output = git("diff", "--no-relative", "--name-status", "-z", "-M", merge_base(base)).stdout
    return sorted(parse_name_status(output), key=lambda change: (change.path, change.status))


def deleted_paths(base: str) -> list[str]:
    """Return the deleted and renamed-away paths that do not exist in the work tree."""
    paths = set()
    for change in changes(base):
        if change.status == "D":
            paths.add(change.path)
        elif change.old_path is not None:
            paths.add(change.old_path)
    root = repository_root()
    return sorted(path for path in paths if not (root / path).exists())


def generated_drift(base: str) -> tuple[list[str], list[str]]:
    """Return the generated KB files that differ from the merge base, at `HEAD` and in the work
    tree. The first list is the view of the CI guard on the current head. The second list is its
    view after a commit of the work tree.
    """
    start = merge_base(base)
    committed = [] if merge_in_progress() else git(
        "diff", "--name-only", "-z", f"{start}...HEAD", "--", GENERATED).stdout.split("\0")
    work_tree = git("diff", "--name-only", "-z", start, "--", GENERATED).stdout.split("\0")
    return [path for path in committed if path], [path for path in work_tree if path]


def restore_generated(base: str) -> None:
    """Restore the generated KB files that the CI guard expects after the next commit."""
    git("restore", f"--source={merge_base(base)}", "--staged", "--worktree", "--", GENERATED)


def is_markdown(path: str) -> bool:
    return path.lower().endswith((".md", ".markdown"))


def working_files(base: str) -> list[tuple[str, str]]:
    """Return the Markdown files outside the curated documentation, with their state."""
    found = []
    states = {"A": "added", "R": "renamed", "C": "copied"}
    for change in changes(base):
        if change.status in states and is_markdown(change.path):
            found.append((change.path, states[change.status]))
    untracked = git("ls-files", "-z", "--others", "--exclude-standard").stdout.split("\0")
    found.extend((path, "untracked") for path in untracked
                 if path and is_markdown(path))
    return [(path, state) for path, state in sorted(set(found))
            if not path.startswith(CURATED_PREFIXES) and path not in CURATED_FILES
            and Path(path).name.lower() not in ("readme.md", "readme.markdown")]


# A path component that is not a plain Lean identifier (a hyphen, a dot, a
# leading digit) or that spells a keyword is one quoted module component:
# `ArkLib/Foo.Bar.lean` is the module `ArkLib.«Foo.Bar»`, not the nested
# `ArkLib.Foo.Bar`, and `ArkLib/match.lean` is `ArkLib.«match»`.
LEAN_KEYWORDS = {
    "abbrev", "all", "axiom", "by", "class", "def", "do", "else", "end",
    "example", "fun", "if", "import", "inductive", "instance", "lemma",
    "let", "match", "meta", "module", "mutual", "namespace", "noncomputable",
    "opaque", "open", "prelude", "private", "protected", "public",
    "section", "set_option", "structure", "theorem", "then", "universe",
    "variable", "where",
    "attribute", "export", "deriving", "syntax", "macro_rules", "scoped",
    "local", "notation", "notation3", "macro", "elab", "elab_rules",
    "infixl", "infixr", "infix", "prefix", "postfix", "initialize",
    "builtin_initialize", "unsafe", "partial", "nonrec", "alias",
    "declare_syntax_cat", "simproc", "seal", "unseal", "include", "omit",
    "add_decl_doc", "coinductive", "variables", "universes",
    "admit", "at", "break", "catch", "continue", "extends", "finally",
    "for", "forall", "from", "in", "rec", "repeat", "return", "sorry",
    "throw", "try", "unless", "until", "while", "with",
    "have", "show", "calc", "suffices",
}
# Plain Lean identifier components are not ASCII-only (`βFoo` is a plain
# component, so `import ArkLib.βFoo` is its spelling); mirror the shared
# lexer's identifier classes, as the sibling audit scripts do.
PLAIN_COMPONENT = re.compile(
    "[" + lean_lexer.ID_FIRST + "][" + lean_lexer.ID_REST + "]*\Z")


def module_pattern(path: str) -> str | None:
    """Regex matching references to the module a deleted path defined.

    Each component matches its plain spelling and, for a plain component,
    its quoted spelling too (`ArkLib.Foo` and `«ArkLib».«Foo»` name the
    same module); a component that must be quoted matches only quoted, so
    deleting `ArkLib/Foo.Bar.lean` neither misses `import
    ArkLib.«Foo.Bar»` nor flags the live nested module `ArkLib.Foo.Bar`.
    Both ends are anchored outside identifier characters, so `MyArkLib.Foo`
    and `ArkLib.Foo'` are not references to `ArkLib.Foo`.
    """
    if not path.endswith(".lean"):
        return None
    components = []
    for part in path[: -len(".lean")].split("/"):
        quoted = "«" + re.escape(part) + "»"
        if PLAIN_COMPONENT.match(part) and part not in LEAN_KEYWORDS:
            components.append(f"({re.escape(part)}|{quoted})")
        else:
            components.append(quoted)
    return (r"(^|[^." + lean_lexer.ID_REST + "«])" + r"\.".join(components)
            + r"($|[^." + lean_lexer.ID_REST + "])")


def stale_references(base: str) -> list[tuple[str, str, str]]:
    """Return (deleted path, pattern kind, matching line) for each reference to a deleted path."""
    tracked = git("ls-files", "-z").stdout.split("\0")
    found = []
    for path in deleted_paths(base):
        patterns = [("path", ["-F", "-e", path])]
        name = Path(path).name
        parent = Path(path).parent.name
        if name in COMMON_BASENAMES and parent:
            # A relative link names the parent directory: `a/README.md`.
            patterns.append(("parent and basename", ["-F", "-e", f"{parent}/{name}"]))
        elif name not in COMMON_BASENAMES:
            # Exclude the deleted path itself: an unstaged deletion is
            # still in the index, so it listed itself as its own
            # namesake ("also the name of <itself>").
            namesakes = [other for other in tracked
                         if other != path and Path(other).name == name]
            kind = f"basename, also the name of {namesakes[0]}" if namesakes else "basename"
            patterns.append((kind, ["-F", "-e", name]))
        module = module_pattern(path)
        if module is not None:
            patterns.append(("module", ["-E", "-e", module]))
        seen = set()
        for kind, arguments in patterns:
            result = git("grep", "-n", *arguments, "--", ".", *SWEEP_EXCLUDES, check=False)
            # git grep exits 1 for no matches and >1 for an error; an
            # error's empty stdout was read as "no stale references",
            # the one answer this command exists to rule out.
            if result.returncode not in (0, 1):
                raise SystemExit(
                    f"git grep failed while sweeping for {path}: "
                    f"{result.stderr.strip()}")
            for line in result.stdout.splitlines():
                if line not in seen:
                    seen.add(line)
                    found.append((path, kind, line))
    return found


def is_canonical_remote(url: str) -> bool:
    """Whether a remote URL names the canonical repository itself.

    A substring test is not enough: ``https://evil.example/Verified-zkEVM/ArkLib``
    and ``https://github.com/Verified-zkEVM/ArkLib.evil`` both contain the
    canonical ``owner/repo`` text without pointing at it, so a fork (or any
    other host) wearing that path would skip the stale-base warning. Compare
    the host and the whole path instead. GitHub owner and repository names
    are case-insensitive, and the ``.git`` suffix and a trailing slash are
    optional spellings of the same repository.
    """
    url = url.strip()
    if "://" in url:
        try:
            parts = urlsplit(url)
            hostname = parts.hostname
        except ValueError:
            return False
        if parts.scheme.lower() not in ("https", "http", "git", "ssh"):
            return False
        if (hostname or "").lower() != "github.com":
            return False
        if parts.query or parts.fragment:
            return False
        path = parts.path
    else:
        # The scp-like spelling git accepts for SSH remotes:
        # ``git@github.com:Verified-zkEVM/ArkLib.git``.
        match = re.fullmatch(r"(?:[^@/]+@)?github\.com:(.+)", url, re.IGNORECASE)
        if match is None:
            return False
        path = match.group(1)
    path = path.strip("/")
    if path.lower().endswith(".git"):
        path = path[: -len(".git")].rstrip("/")
    return path.lower() == CANONICAL_REMOTE.lower()


def check_base(base: str) -> list[str]:
    warnings = []
    if git("rev-parse", "--verify", "-q", base, check=False).returncode != 0:
        raise SystemExit(f"The base {base!r} does not exist. Fetch it first.")
    remote = base.split("/", 1)[0]
    url = git("remote", "get-url", remote, check=False).stdout.strip()
    if url and not is_canonical_remote(url):
        warnings.append(f"The remote {remote!r} is {url}, not {CANONICAL_REMOTE}. A fork can "
                        "have an old main branch. Fetch the canonical base and use it.")
    if merge_in_progress():
        warnings.append("A merge is in progress. The comparison uses the merge base of the "
                        "selected base and both parents of the pending merge.")
    return warnings


def summary(base: str) -> None:
    print(f"# Changed files compared with {base}")
    for change in changes(base):
        source = f" (from {change.old_path})" if change.old_path else ""
        print(f"{change.status}\t{change.path}{source}")
    print("\n# Deleted or renamed paths")
    for path in deleted_paths(base):
        print(path)
    committed, work_tree = generated_drift(base)
    print(f"\n# Changes under {GENERATED} compared with the merge base")
    for path in committed:
        print(f"HEAD\t{path}\t(the CI guard fails on the current head)")
    for path in work_tree:
        print(f"work tree\t{path}\t(the CI guard fails after a commit of the work tree)")
    if committed or work_tree:
        print("Restore the directory with `uv run --no-project --python 3.12 python "
              f"scripts/pr-scope.py restore-generated --base {base}`. Then commit the result.")
    print("\n# Markdown files outside the curated documentation (report them, do not delete them)")
    for path, state in working_files(base):
        print(f"{state}\t{path}")
    untracked = git("ls-files", "-z", "--others", "--exclude-standard").stdout.split("\0")
    print("\n# Other untracked files (a commit does not include them until you stage them)")
    for path in untracked:
        if path and not is_markdown(path):
            print(path)


def main(argv: list[str]) -> int:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(errors="surrogateescape")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("command", choices=["summary", "files", "deleted", "stale-refs",
                                            "restore-generated"],
                        nargs="?", default="summary")
    parser.add_argument("--base", default="origin/main", help="the pull request base")
    args = parser.parse_args(argv[1:])
    for warning in check_base(args.base):
        print(f"Warning: {warning}", file=sys.stderr)
    if args.command == "summary":
        summary(args.base)
        return 0
    if args.command == "files":
        for change in changes(args.base):
            print(change.path)
    elif args.command == "deleted":
        for path in deleted_paths(args.base):
            print(path)
    elif args.command == "restore-generated":
        restore_generated(args.base)
    else:
        for path, kind, line in stale_references(args.base):
            print(f"{path}\t{kind}\t{line}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
