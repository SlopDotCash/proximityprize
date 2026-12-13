#!/usr/bin/env python3
"""Check canonical-source preservation and the integrated local import graph.

These checks establish source ownership and graph consistency, not Lean proof
correctness. The pinned upstream commit must also be a merge ancestor before
publishing a completed integration.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from extract_downstream_extensions import lexical_mask


ROOT = Path(__file__).resolve().parents[2]
SOURCE_ROOTS = ("ArkLib",)
# Keep recognizing obsolete local roots so a stale import fails rather than being
# mistaken for an external dependency after the source directories disappear.
LOCAL_IMPORT_ROOTS = SOURCE_ROOTS + ("ArkLibTest", "Research", "ProximityPrize")
# An `import` line: optional `public`/`meta` modifiers, the `import` keyword,
# an optional `all`, then the module names on that line (possibly none: the
# list may continue on the following lines). Mirrors the `IMPORT` in
# scripts/audit-changed-modules.py (open PR #873).
IMPORT = re.compile(
    r"[ \t]*(?:(?:public|meta)[ \t]+)*import(?:[ \t]+all(?=\s|$))?[ \t]*(.*)$"
)
# A continuation line that starts with one of these is the next command, not
# another module name. Same list as scripts/check-research-boundary.py,
# including `coinductive` and `add_decl_doc`: `coinductive
# ArkLib.Research.Client where` and `add_decl_doc ArkLib.Research.Client
# "..."` are all-name lines once the doc string is blanked, so without
# them the walk swallowed those tokens as imports and reported a false
# missing-import / canonical-imports-downstream error.
# `attribute`, `export`, `deriving`, `syntax` and `macro_rules` head commands
# whose arguments may name a local module (e.g. `attribute [simp]
# ArkLib.Research.Foo`), and a leading `@[...]` line is an attribute, never
# a module name; without them the walk swallows those tokens as imports.
# The declaration modifiers `unsafe`/`partial`/`nonrec` and the `alias`
# command (both in extract_downstream_extensions' own vocabulary, and both
# present in the corpus: `private partial def`, `alias UDR := ...`) were
# missing, so `unsafe def foo : ArkLib.Research.Foo := ...` right after an
# import was swallowed whole and ArkLib.Research.Foo was reported as an
# import -- a false canonical-imports-downstream / missing-import error.
NEXT_COMMAND = re.compile(
    r"(?:@\[|(?:public|meta|import|open|namespace|end|section|theorem|lemma|def|axiom|"
    r"opaque|abbrev|noncomputable|private|protected|instance|example|inductive|"
    r"structure|class|coinductive|mutual|variable|variables|universe|universes|prelude|module|set_option|#|"
    r"attribute|export|deriving|syntax|macro_rules|scoped|local|notation3?|macro|elab|elab_rules|"
    r"infixl|infixr|infix|prefix|postfix|initialize|builtin_initialize|declare_syntax_cat|"
    r"simproc|seal|unseal|include|omit|unsafe|partial|nonrec|alias|add_decl_doc)\b)")
# A continuation line is still part of the import list only when every token
# on it is name-shaped (letters, digits, `_`, primes, `«»` quotes and dots).
# A command whose head is an ordinary identifier -- `register_option foo :
# Bool := true`, `proof_wanted theorem t : ArkLib.Research.Foo := by sorry`
# -- starts with no keyword above, so without this guard the walk swallowed
# it whole and reported the module it names as an import. Ill-formed local
# names (`ArkLib..Foo`) stay name-shaped, so they are still collected and
# the lookup below fails closed on them. Same guard as the sibling import
# walks in scripts/check-research-boundary.py and
# scripts/audit-changed-modules.py.
NAME_SHAPED = re.compile(r"[\w'!?«».]+")


# Whitespace and punctuation within «…» are part of the same component.
IMPORT_TOKEN = re.compile(r"(?:«[^»\n]*»|\S)+")
QUOTED_PART = re.compile(r"«[^»\n]*»")


def module_component(part: str) -> str:
    if "." in part or any(char.isspace() for char in part):
        return f"«{part}»"
    return part


def module_name(path: str) -> str:
    return ".".join(module_component(part) for part in path.removesuffix(".lean").split("/"))


def imports(text: str) -> list[str]:
    """Module names a file imports, including names on continuation lines.

    Lean's import grammar is `public? meta? "import " all? ident`: the symbol
    consumes the newline, so module names may sit on the lines after `import`,
    past blank or comment-only lines (comments and string text are blanked by
    the lexical mask, so those lines arrive empty). Collect those continuation
    lines until a line starting with a command keyword.
    """
    masked, _ = lexical_mask(text)
    lines = masked.splitlines()
    found: list[str] = []
    for index, line in enumerate(lines):
        match = IMPORT.match(line)
        if not match:
            continue
        tokens = IMPORT_TOKEN.findall(match.group(1))
        if tokens and tokens[0] == "all":
            tokens = tokens[1:]
        found.extend(tokens)
        cursor = index + 1
        while cursor < len(lines):
            stripped = lines[cursor].strip()
            if not stripped:
                cursor += 1
                continue
            if NEXT_COMMAND.match(stripped):
                break
            tokens = IMPORT_TOKEN.findall(stripped)
            if tokens and tokens[0] == "all":
                tokens = tokens[1:]
            if not all(NAME_SHAPED.fullmatch(QUOTED_PART.sub("Q", token)) for token in tokens):
                break
            found.extend(tokens)
            cursor += 1
    return found


def local_import_target(token: str) -> str | None:
    """Dotted local module named by `token`, or None when the import is not local.

    Lean treats a dot-free quoted component as that component's plain name, so
    `«ArkLib».Foo` and `ArkLib.«Foo»` are both the module `ArkLib.Foo`. A quoted
    component whose text contains a dot is one atomic name, not a path:
    `«ArkLib.Foo».Bar` is not `ArkLib.Foo.Bar`, and `ArkLib.«Foo.Bar»` and
    `«ArkLib».«Foo.Bar»` both name the module `ArkLib.«Foo.Bar»`, returned
    re-quoted to match `module_name`. An ill-formed token whose first
    component is still a local root is returned unchanged so the lookup fails
    closed instead of treating it as an external dependency.
    """
    text = token.strip()
    if not text:
        return None
    parts: list[str] = []
    index = 0
    size = len(text)
    well_formed = True
    while index < size and well_formed:
        if text[index] == "«":
            end = text.find("»", index + 1)
            inner = "" if end < 0 else text[index + 1:end]
            if end < 0 or not inner:
                well_formed = False
                break
            parts.append(module_component(inner))
            index = end + 1
        else:
            end = index
            while end < size and text[end] != ".":
                if text[end] in "«»":
                    well_formed = False
                    break
                end += 1
            if not well_formed or end == index:
                well_formed = False
                break
            parts.append(text[index:end])
            index = end
        if index < size:
            if text[index] != "." or index + 1 == size:
                well_formed = False
                break
            index += 1
    if text.startswith("«"):
        end = text.find("»")
        inner = text[1:end] if end > 1 else ""
        root = inner if inner and "." not in inner else ""
    else:
        root = text.split(".", 1)[0]
    if parts:
        root = parts[0]
    if root not in LOCAL_IMPORT_ROOTS:
        return None
    if not well_formed:
        return text
    return ".".join(parts)


def pinned_blobs(revision: str) -> dict[str, str]:
    tree = subprocess.check_output(
        ["git", "ls-tree", "-rz", "--full-tree", revision, "ArkLib"], cwd=ROOT
    )
    result = {}
    for entry in tree.split(b"\0"):
        if not entry:
            continue
        metadata, path = entry.split(b"\t", 1)
        result[path.decode()] = metadata.split()[2].decode()
    return result


def check(require_ancestor: bool = False) -> tuple[list[str], dict[str, int]]:
    counts = {"canonical_modules": 0, "downstream_adaptations": 0,
              "local_modules": 0, "local_import_edges": 0}
    try:
        manifest = json.loads((ROOT / "scripts/arklib-upstream.json").read_text())
    except (OSError, ValueError, RecursionError) as error:
        return ([f"Cannot read upstream manifest: {error}"], counts)
    # Validate the shape before indexing it: a missing key tracebacked,
    # and a "files" string passed to set() became its characters, so the
    # inventory comparison ran against single-character paths.
    if not isinstance(manifest, dict) \
            or not isinstance(manifest.get("revision"), str) \
            or not re.fullmatch(r"[0-9a-f]{40}", manifest["revision"]) \
            or not isinstance(manifest.get("files"), list) or not manifest["files"] \
            or not all(isinstance(name, str) and name.startswith("ArkLib/")
                       and name.endswith(".lean") and Path(name).as_posix() == name
                       and ".." not in Path(name).parts for name in manifest["files"]) \
            or not isinstance(manifest.get("downstream_adaptations", []), list) \
            or not all(isinstance(entry, dict)
                       and isinstance(entry.get("path"), str)
                       for entry in manifest.get("downstream_adaptations", [])):
        return (["Malformed upstream manifest: expected a revision, a "
                 '"files" list of paths, and adaptation objects with paths'],
                counts)
    revision = manifest["revision"]
    canonical = set(manifest["files"])
    if len(canonical) != len(manifest["files"]):
        # A set silently collapses duplicate inventory entries, so a
        # duplicated canonical path passed the inventory comparison below
        # as if the manifest listed it once.
        duplicates = sorted(
            path for path, count in Counter(manifest["files"]).items() if count > 1)
        return ([f"Duplicate canonical inventory entries: {duplicates}"],
                {"canonical_modules": len(canonical), "downstream_adaptations": 0,
                 "local_modules": 0, "local_import_edges": 0})
    try:
        blobs = pinned_blobs(revision)
    except (OSError, subprocess.CalledProcessError) as error:
        return ([f"Cannot read pinned revision {revision} from upstream manifest: {error}"], counts)
    expected = {p for p in blobs if p.endswith(".lean")}
    errors = []
    adaptations = {}
    for entry in manifest.get("downstream_adaptations", []):
        path = entry["path"]
        if path in adaptations or path not in canonical:
            errors.append(f"Invalid or duplicate downstream adaptation path: {path}")
        if entry.get("upstream_blob") != blobs.get(path):
            errors.append(f"Downstream adaptation has a different upstream base: {path}")
        if not entry.get("declarations") or not entry.get("source_revision") or not entry.get("reason"):
            errors.append(f"Downstream adaptation lacks declaration/source provenance: {path}")
        adaptations[path] = entry
    if canonical != expected:
        errors.append("Canonical inventory differs from the pinned upstream Lean tree: "
                      f"missing={sorted(expected - canonical)}, extra={sorted(canonical - expected)}")
    for path in sorted(canonical):
        file = ROOT / path
        if not file.is_file():
            errors.append(f"Missing canonical upstream source: {path}")
            continue
        content = file.read_bytes()
        live = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        reviewed = adaptations.get(path)
        if reviewed and hashlib.sha256(content).hexdigest() != reviewed.get("sha256"):
            errors.append(f"Downstream adaptation differs from its reviewed source hash: {path}")
        elif not reviewed and live != blobs.get(path):
            errors.append(f"Canonical source differs from upstream {revision[:12]}: {path}")

    sources = {}
    for prefix in SOURCE_ROOTS:
        directory = ROOT / prefix
        if directory.is_dir():
            for path in directory.rglob("*.lean"):
                relative = path.relative_to(ROOT).as_posix()
                module = module_name(relative)
                if module in sources:
                    errors.append(
                        f"Duplicate local module source: {module}: "
                        f"{sources[module]} and {relative}"
                    )
                else:
                    sources[module] = relative
    for name in SOURCE_ROOTS:
        if (ROOT / f"{name}.lean").is_file():
            relative = f"{name}.lean"
            if name in sources:
                errors.append(
                    f"Duplicate local module source: {name}: "
                    f"{sources[name]} and {relative}"
                )
            else:
                sources[name] = relative
    graph = {}
    canonical_modules = {module_name(p) for p in canonical} | {"ArkLib"}
    for name, relative in sorted(sources.items()):
        direct = imports((ROOT / relative).read_text())
        local = [target for token in direct if (target := local_import_target(token)) is not None]
        graph[name] = sorted(set(local))
        for target in local:
            if target not in sources:
                errors.append(f"Missing local import: {relative} -> {target}")
            if name in canonical_modules and target not in canonical_modules:
                errors.append(f"Canonical module imports downstream/test source: {relative} -> {target}")

    umbrella = [local_import_target(token) or token
                for token in imports((ROOT / "ArkLib.lean").read_text())]
    counts = Counter(umbrella)
    if set(umbrella) != canonical_modules - {"ArkLib"} or any(n != 1 for n in counts.values()):
        errors.append("ArkLib.lean must re-export every canonical module exactly once")

    # Iterative DFS avoids Python recursion limits on the research proof graph.
    state: dict[str, int] = {}
    for start in sorted(graph):
        if state.get(start):
            continue
        state[start] = 1
        stack = [(start, iter(graph[start]))]
        active = [start]
        while stack:
            node, edges = stack[-1]
            target = next(edges, None)
            if target is None:
                state[node] = 2
                stack.pop()
                active.pop()
            elif target not in graph:
                continue
            elif state.get(target) == 1:
                beginning = active.index(target)
                errors.append("Import cycle: " + " -> ".join(active[beginning:] + [target]))
            elif not state.get(target):
                state[target] = 1
                stack.append((target, iter(graph[target])))
                active.append(target)

    if require_ancestor:
        result = subprocess.run(
            ["git", "merge-base", "--is-ancestor", revision, "HEAD"], cwd=ROOT
        )
        if result.returncode:
            errors.append("Pinned upstream commit is not an ancestor of HEAD")
    return errors, {"canonical_modules": len(canonical), "downstream_adaptations": len(adaptations),
                    "local_modules": len(sources),
                    "local_import_edges": sum(len(v) for v in graph.values())}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-ancestor", action="store_true")
    args = parser.parse_args()
    errors, counts = check(args.require_ancestor)
    print(json.dumps(counts, sort_keys=True))
    if errors:
        for message in errors:
            print(message, file=sys.stderr)
        print(f"Consolidation check failed: {len(errors)} issue(s).", file=sys.stderr)
        return 1
    print("Canonical sources and local import graph are consistent.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
