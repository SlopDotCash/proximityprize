#!/usr/bin/env python3
"""Check the affine and quadratic list endpoints against Lewko's pinned external proof."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
import lean_lexer
SOURCE = "https://github.com/mrklwk/szemeredi-trotter-lean"
REVISION = "844228bc6c042e59373888d1b69f4e215d1c00e4"
FRONTIER = "ArkLib.Research.ProximityGap.Frontier"
# Lean's import grammar is `public? meta? "import" all? ident`; every form
# names a dependency that must be compiled before its importer. The import
# symbol consumes the newline, so `all` or the module name may sit on the
# following line (the continuation scripts/check-research-boundary.py
# handles); exactly one newline, so a blank line still ends the import.
_WS = r"(?:[ \t]+|[ \t]*\r?\n[ \t]*)"
IMPORT_RE = re.compile(
    rf"^(?:(?:public|meta)[ \t]+)*import{_WS}(?:all{_WS})?",
    re.M,
)
# One module name: plain or guillemet-quoted components joined by dots
# (`MathCollab.«Foo-Bar»` is a module the old `[\w.]+` pattern dropped).
_MODULE_RE = re.compile(r"(?:«[^»]+»|[\w']+)(?:\.(?:«[^»]+»|[\w']+))*")
# A continuation line starting with one of these is the next command, not
# another module in the import list.
# Same command vocabulary as the sibling import walks in
# scripts/check-research-boundary.py and
# scripts/integration/check_consolidation.py: `coinductive
# MathCollab.Client where`, `add_decl_doc MathCollab.Foo "..."` and
# `alias MathCollab.Bar := ...` are all-name lines, so without their
# heads the walk swallowed the named module as an import and the
# verifier tried to compile a phantom MathCollab dependency.
_NEXT_COMMAND = {
    "abbrev", "add_decl_doc", "alias", "attribute", "axiom", "builtin_initialize",
    "class", "coinductive", "declare_syntax_cat", "def", "deriving", "elab",
    "elab_rules", "end", "example", "export", "import", "include", "inductive",
    "infix", "infixl", "infixr", "initialize", "instance", "lemma", "local",
    "macro", "macro_rules", "meta", "module", "mutual", "namespace",
    "noncomputable", "nonrec", "notation", "notation3", "omit", "opaque",
    "open", "partial", "postfix", "prefix", "prelude", "private", "protected",
    "public", "scoped", "seal", "section", "set_option", "simproc", "structure",
    "syntax", "theorem", "universe", "universes", "unseal", "unsafe",
    "variable", "variables",
}


def mathcollab_imports(text):
    """Every MathCollab module named by an import command in `text`.

    An import command takes a module *list* (`import MathCollab.A
    MathCollab.B`, possibly continuing on following lines); capturing only
    the first name dropped the rest from the compile order, so the verifier
    then failed on a missing olean for a legitimately imported module.
    Import-shaped text inside a comment or string literal names no
    dependency, so a header counts only where the shared lexer
    reads live code; the list itself is scanned in the original
    text, where comment lines do not end it.
    """
    readings, exhausted = lean_lexer.explore(text)
    live = None if exhausted else lean_lexer.live_mask(readings)
    found = []
    for header in IMPORT_RE.finditer(text):
        if live is not None and not live[header.start()]:
            continue
        cursor = header.end()
        if "\n" in header.group(0) and text[cursor:].startswith(("\n", "\r\n")):
            continue  # blank line: the import continuation already ended
        while cursor < len(text):
            while cursor < len(text) and text[cursor] in " \t\r":
                cursor += 1
            if cursor < len(text) and text[cursor] == "\n":
                # Continuation line: blank lines and command keywords end
                # the import list.
                following = text[cursor + 1:].split("\n", 1)[0].strip()
                if not following or following.split(None, 1)[0] in _NEXT_COMMAND:
                    break
                cursor += 1
                continue
            # Comments are trivia inside the list: a `-- note` after a
            # module (or between the header and the first name) must not
            # end the scan and drop every module after it. Leave the
            # cursor on the newline so the continuation logic above
            # decides whether the next line is still part of the list.
            if text.startswith("--", cursor):
                end = text.find("\n", cursor)
                cursor = len(text) if end < 0 else end
                continue
            if text.startswith("/-", cursor):
                # Block comments nest; `/--` and `/-!` are doc-comment
                # tokens, so their marker cannot close the comment.
                depth = 1
                cursor += 3 if text[cursor + 2:cursor + 3] in ("-", "!") else 2
                while cursor < len(text) and depth:
                    if text.startswith("/-", cursor):
                        depth += 1
                        cursor += 3 if text[cursor + 2:cursor + 3] in ("-", "!") else 2
                    elif text.startswith("-/", cursor):
                        depth -= 1
                        cursor += 2
                    else:
                        cursor += 1
                continue
            match = _MODULE_RE.match(text, cursor)
            if not match or match.group(0) in _NEXT_COMMAND:
                break
            name = match.group(0)
            if name.split(".", 1)[0].strip("«»") == "MathCollab":
                found.append(name)
            cursor = match.end()
    return found


def module_components(name):
    """Path components of a module name, unquoting guillemet components."""
    parts = []
    index = 0
    while index < len(name):
        if name[index] == "«":
            end = name.index("»", index)
            parts.append(name[index + 1:end])
            index = end + 1
        else:
            end = name.find(".", index)
            end = len(name) if end < 0 else end
            parts.append(name[index:end])
            index = end
        if index < len(name) and name[index] == ".":
            index += 1
    # A guillemet-quoted component can carry a path separator or a dot
    # segment (`MathCollab.«../../evil»`, `MathCollab.«/etc/passwd»`):
    # joined into a Path it escapes the fetched source tree and the
    # artifact directory -- an absolute component even discards the
    # prefix -- so the verifier would read and compile a file outside
    # the pinned external checkout and write its olean outside the
    # output directory. An empty component names no module either.
    if not parts or any(
            not part or part in (".", "..")
            or "/" in part or "\\" in part or "\x00" in part
            for part in parts):
        raise ValueError(f"invalid module name: {name!r}")
    return parts


def artifact_for(output, name):
    """The olean path for `name` under `output`, creating its directory.

    Dependencies compile depth-first, but nothing compiles the
    intermediate modules of a nested name first: `MathCollab.A.B` can
    be reached before any module creates `lib/MathCollab/A`, so
    creating only the leaf directory raised `FileNotFoundError`.
    """
    artifact = output / Path(*module_components(name)).with_suffix(".olean")
    artifact.parent.mkdir(parents=True, exist_ok=True)
    return artifact


def compile_order(source, root):
    """MathCollab modules under `source` in dependency-first compile order.

    A cyclic import (``A`` imports ``B`` imports ``A``) is not a Lean
    module graph at all: recursing on it without a visiting set only
    stopped at ``RecursionError`` after re-reading the cycle hundreds
    of times, with no module named. Refuse it up front, naming the
    cycle, before anything is compiled.
    """
    order = []
    done = set()
    visiting = []

    def visit(name):
        if name in done:
            return
        if name in visiting:
            cycle = visiting[visiting.index(name):] + [name]
            raise ValueError(f"cyclic MathCollab import: {' -> '.join(cycle)}")
        relative = Path(*module_components(name))
        visiting.append(name)
        try:
            for dep in mathcollab_imports((source / relative.with_suffix(".lean")).read_text()):
                visit(dep)
        finally:
            visiting.pop()
        done.add(name)
        order.append(name)

    visit(root)
    return order


def run(*args, **kwargs):
    return subprocess.run(args, check=True, cwd=ROOT, text=True, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", default=SOURCE, help="upstream URL or local Git clone")
    args = parser.parse_args()
    run("./scripts/lake-locked.sh", "build", f"{FRONTIER}.QuadraticListIncidences",
        f"{FRONTIER}._PrizeShapePrimeP30", f"{FRONTIER}._PrizeShapePrimeP30Second")
    library_path = run("lake", "env", "printenv", "LEAN_PATH", capture_output=True).stdout.strip()
    lean = run("lake", "env", "which", "lean", capture_output=True).stdout.strip()
    with tempfile.TemporaryDirectory(prefix="lewko-affine-lists-") as tmp:
        source = Path(tmp) / "source"
        output = Path(tmp) / "lib"
        output.mkdir()
        run("git", "init", "--quiet", source)
        run("git", "-C", source, "fetch", "--quiet", "--depth=1", args.source, REVISION)
        run("git", "-C", source, "checkout", "--quiet", "--detach", REVISION)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(output), library_path])}
        compiled = compile_order(source, "MathCollab.IncidenceSharper")
        for name in compiled:
            relative = Path(*module_components(name))
            src = source / relative.with_suffix(".lean")
            artifact = artifact_for(output, name)
            run(lean, "-R", source, "-o", artifact, src, env=env, stdout=subprocess.DEVNULL)
        adapter = Path(__file__).with_name("AffineNamedEndpoints.lean").resolve()
        checked = run(lean, "-R", adapter.parent, adapter, env=env, capture_output=True)
        report = checked.stdout + checked.stderr
        expected = {"propext", "Classical.choice", "Quot.sound"}
        for decl in ("First.affine_list_budget", "Second.affine_list_budget",
                     "quadratic_eight", "quadratic_sixty_four", "near_capacity"):
            name = f"ProximityGap.AffineNamedEndpoints.{decl}"
            match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]+)\]", report)
            if not match or {item.strip() for item in match[1].split(",")} != expected:
                raise RuntimeError(f"Unexpected axiom report for {name}: {report}")
        print(report, end="")
        print(f"Linked {len(compiled)} external modules at {REVISION}.")


if __name__ == "__main__":
    main()
