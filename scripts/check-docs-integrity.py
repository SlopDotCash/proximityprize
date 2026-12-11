#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check ArkLib documentation integrity.

Checks:
1. `CLAUDE.md` is a symlink to `AGENTS.md`, including Git text checkouts
2. Local markdown links in maintained documentation resolve, including
   `#anchor` fragments naming a heading in the target document
3. No Markdown files remain under ArkLib

Exit code 0 if all checks pass, 1 otherwise.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parent.parent
CLAUDE_PATH = REPO_ROOT / "CLAUDE.md"
AGENTS_PATH = REPO_ROOT / "AGENTS.md"

MARKDOWN_LINK_RE = re.compile(r"(?<!!)\[[^\]]+\]\(([^)]+)\)")
FENCE_START_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
INLINE_CODE_RE = re.compile(r"(?<!`)(`+)(?!`)(.*?)(?<!`)\1(?!`)")


def visible_markdown(text: str) -> str:
    """Remove comments and fenced examples without joining surrounding text.

    Fences close with the same marker and at least the opening marker's length.
    Comments inside fences are literal; fences inside comments are ignored.
    Unclosed comments and fences extend to the end of the document.
    """
    visible: list[str] = []
    fence = ""
    in_comment = False
    for line in text.splitlines(keepends=True):
        if fence:
            if re.fullmatch(r" {0,3}" + re.escape(fence[0])
                            + "{" + str(len(fence)) + r",}[ \t]*", line.rstrip("\r\n")):
                fence = ""
            visible.append("\n")
            continue

        start = FENCE_START_RE.match(line.rstrip("\r\n")) if not in_comment else None
        if start and (start[1][0] == "~" or "`" not in start[2]):
            fence = start[1]
            visible.append("\n")
            continue

        cursor = 0
        while cursor < len(line):
            if in_comment:
                end = line.find("-->", cursor)
                if end == -1:
                    break
                cursor = end + 3
                in_comment = False
            else:
                begin = line.find("<!--", cursor)
                if begin == -1:
                    visible.append(line[cursor:])
                    break
                code = INLINE_CODE_RE.search(line, cursor)
                if code and code.start() < begin:
                    visible.append(line[cursor:code.end()])
                    cursor = code.end()
                    continue
                visible.append(line[cursor:begin])
                visible.append(" ")
                cursor = begin + 4
                in_comment = True
        if in_comment:
            visible.append("\n")
    return "".join(visible)


def tracked_markdown_files() -> list[Path]:
    # `docs/kb/_generated/` is machine-generated and refreshed on `main` by the KB
    # generated-files workflow (and is off-limits to feature PRs per the CI guard).
    # Its line-anchored source links are inherently fragile and not hand-maintained,
    # so they are excluded from the link-integrity check.
    docs_md = sorted(
        p for p in (REPO_ROOT / "docs").rglob("*.md") if "_generated" not in p.parts
    )
    return [
        AGENTS_PATH,
        REPO_ROOT / "README.md",
        REPO_ROOT / "CONTRIBUTING.md",
        REPO_ROOT / "scripts" / "README.md",
        *docs_md,
    ]


def is_git_symlink_checkout() -> bool:
    """Recognize Git's text representation of a tracked symlink."""
    if not CLAUDE_PATH.is_file():
        return False
    try:
        if CLAUDE_PATH.read_bytes() != b"AGENTS.md":
            return False
        config = subprocess.run(
            ["git", "config", "--type=bool", "--get", "core.symlinks"],
            cwd=REPO_ROOT, capture_output=True, check=False,
        )
        if config.returncode != 0 or config.stdout.strip() != b"false":
            return False
        index = subprocess.run(
            ["git", "ls-files", "--stage", "-z", "--", "CLAUDE.md"],
            cwd=REPO_ROOT, capture_output=True, check=False,
        )
    except OSError:
        return False

    records = index.stdout.split(b"\0")
    if index.returncode != 0 or len(records) != 2:
        return False
    metadata, _, filename = records[0].partition(b"\t")
    fields = metadata.split()
    return len(fields) == 3 and fields[0] == b"120000" and fields[2] == b"0" and filename == b"CLAUDE.md"


def check_claude_symlink() -> list[str]:
    errors: list[str] = []
    if not AGENTS_PATH.exists():
        errors.append("Missing AGENTS.md")
        return errors
    if not CLAUDE_PATH.exists() and not CLAUDE_PATH.is_symlink():
        errors.append("Missing CLAUDE.md")
        return errors
    if not CLAUDE_PATH.is_symlink():
        if is_git_symlink_checkout():
            return errors
        errors.append("CLAUDE.md must be a symlink to AGENTS.md")
        return errors

    target = Path(CLAUDE_PATH.readlink())
    if target != Path("AGENTS.md"):
        errors.append(f"CLAUDE.md must point to AGENTS.md, found {target}")
    elif not CLAUDE_PATH.resolve().samefile(AGENTS_PATH):
        errors.append("CLAUDE.md symlink does not resolve to AGENTS.md")
    return errors


def resolve_link(source_file: Path, raw_target: str) -> Path | None:
    target = raw_target.strip().strip("`")
    if not target or "://" in target or target.startswith("mailto:"):
        return None

    path_part = target.split("#", 1)[0].strip()
    if not path_part:
        return None

    if path_part.startswith("/"):
        return (REPO_ROOT / path_part.lstrip("/")).resolve()
    return (source_file.parent / path_part).resolve()


HEADING_RE = re.compile(r"^ {0,3}#{1,6}[ \t]+(.*)$")
SETEXT_RE = re.compile(r"^ {0,3}(=+|-+)[ \t]*$")
HTML_ANCHOR_RE = re.compile(r"""<a[^>]+(?:id|name)=["']([^"']+)["']""")


def heading_slug(text: str) -> str:
    """GitHub's heading-anchor slug: lowercase, punctuation dropped
    (except ``-``/``_``), spaces become hyphens."""
    text = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"<[^>]+>", "", text)
    text = text.strip().rstrip("#").strip().lower()
    return "".join(
        "-" if ch == " " else ch
        for ch in text
        if ch in " -_" or ch.isalnum()
    )


def markdown_anchors(path: Path) -> set[str]:
    """Anchors a markdown document exposes: heading slugs (repeated
    headings gain ``-1``, ``-2``, ... suffixes) and explicit HTML anchors.
    Headings inside fences or comments do not count."""
    try:
        text = visible_markdown(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError):
        return set()
    anchors = set(HTML_ANCHOR_RE.findall(text))
    seen: dict[str, int] = {}
    lines = text.splitlines()
    for i, line in enumerate(lines):
        match = HEADING_RE.match(line)
        if match:
            heading = match[1]
        elif (line.strip() and i + 1 < len(lines)
              and SETEXT_RE.match(lines[i + 1])):
            heading = line
        else:
            continue
        slug = heading_slug(heading)
        if not slug:
            continue
        count = seen.get(slug, 0)
        seen[slug] = count + 1
        anchors.add(slug if count == 0 else f"{slug}-{count}")
    return anchors


def check_markdown_links() -> list[str]:
    errors: list[str] = []
    anchors_cache: dict[Path, set[str]] = {}
    for doc_file in tracked_markdown_files():
        if not doc_file.is_file():
            errors.append(f"Missing documentation file: {doc_file.relative_to(REPO_ROOT)}")
            continue
        text = doc_file.read_text(encoding="utf-8")
        # Links in comments and fenced examples are not active Markdown links.
        text = visible_markdown(text)
        text = INLINE_CODE_RE.sub("", text)
        for raw_target in MARKDOWN_LINK_RE.findall(text):
            target = raw_target.strip().strip("`")
            if "://" in target or target.startswith("mailto:"):
                continue
            path_part, _, fragment = target.partition("#")
            fragment = unquote(fragment.strip())
            if path_part.strip():
                resolved = resolve_link(doc_file, raw_target)
                if resolved is None:
                    continue
            else:
                # A bare `#anchor` link targets this document itself.
                resolved = doc_file.resolve()
            if not resolved.exists():
                rel_doc = doc_file.relative_to(REPO_ROOT).as_posix()
                errors.append(f"Broken link in {rel_doc}: {raw_target}")
                continue
            if fragment and resolved.is_file() \
                    and resolved.suffix.lower() == ".md":
                if resolved not in anchors_cache:
                    anchors_cache[resolved] = markdown_anchors(resolved)
                if fragment not in anchors_cache[resolved]:
                    rel_doc = doc_file.relative_to(REPO_ROOT).as_posix()
                    try:
                        rel_target = resolved.relative_to(REPO_ROOT).as_posix()
                    except ValueError:
                        rel_target = str(resolved)
                    errors.append(
                        f"Broken anchor in {rel_doc}: {raw_target} "
                        f"(no heading `#{fragment}` in {rel_target})")
    return errors


def check_lean_tree_markdown() -> list[str]:
    return [f"Markdown belongs outside ArkLib: {p.relative_to(REPO_ROOT).as_posix()}"
            for p in sorted((REPO_ROOT / "ArkLib").rglob("*.md"))]


def main() -> int:
    all_errors: list[str] = []

    print("Checking CLAUDE.md symlink...")
    all_errors.extend(check_claude_symlink())

    print("Checking the Lean-tree documentation boundary...")
    all_errors.extend(check_lean_tree_markdown())

    print("Checking tracked markdown links...")
    all_errors.extend(check_markdown_links())

    if all_errors:
        print(f"\n{len(all_errors)} issue(s) found:\n")
        for err in all_errors:
            print(f"  - {err}")
        return 1

    print("\nAll documentation integrity checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
