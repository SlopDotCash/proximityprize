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

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lean_lexer import import_tokens


ROOT = Path(__file__).resolve().parents[2]
SOURCE_ROOTS = ("ArkLib",)
# Keep recognizing obsolete local roots so a stale import fails rather than being
# mistaken for an external dependency after the source directories disappear.
LOCAL_IMPORT_ROOTS = SOURCE_ROOTS + ("ArkLibTest", "Research", "ProximityPrize")
# A continuation line is still part of the import list only when every token
# on it is name-shaped (letters, digits, `_`, primes, `«»` quotes and dots).
# A command whose head is an ordinary identifier -- `register_option foo :
# Bool := true`, `proof_wanted theorem t : ArkLib.Research.Foo := by sorry`
# -- starts with no keyword above, so without this guard the walk swallowed
# it whole and reported the module it names as an import. Ill-formed local
# names (`ArkLib..Foo`) stay name-shaped, so they are still collected and
# the lookup below fails closed on them.
NAME_SHAPED = re.compile(r"[\w'!?«».]+")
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
    return [module for _, module in import_tokens(
        masked, lambda token: NAME_SHAPED.fullmatch(QUOTED_PART.sub("Q", token)))]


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


def _no_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r} in upstream manifest")
        result[key] = value
    return result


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
        manifest = json.loads((ROOT / "scripts/arklib-upstream.json").read_text(),
                              object_pairs_hook=_no_duplicate_keys)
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
    except (OSError, UnicodeDecodeError, subprocess.CalledProcessError) as error:
        # A pinned tree entry whose path is not valid UTF-8 cannot name a
        # canonical module; report it like any other unreadable revision
        # instead of crashing on the decode in pinned_blobs.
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
        try:
            content = file.read_bytes()
        except OSError as error:
            errors.append(f"Unreadable canonical upstream source: {path} ({error})")
            continue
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
        try:
            text = (ROOT / relative).read_text(encoding="utf-8")
            direct = imports(text)
        except (OSError, ValueError) as error:
            # A source that is not valid UTF-8 (or cannot be read) is a
            # finding like any other, as in check-research-boundary.py:
            # crashing here hid every other error the check had found.
            # The same holds for a valid-UTF-8 source the lexer cannot
            # mask (unclosed raw string, string, or block comment):
            # imports() raises ValueError from lexical_mask, so it sits
            # inside the same guard and the module contributes no edges.
            errors.append(f"Unreadable local source: {relative} ({error})")
            graph[name] = []
            continue
        local = [target for token in direct if (target := local_import_target(token)) is not None]
        graph[name] = sorted(set(local))
        for target in local:
            if target not in sources:
                errors.append(f"Missing local import: {relative} -> {target}")
            if name in canonical_modules and target not in canonical_modules:
                errors.append(f"Canonical module imports downstream/test source: {relative} -> {target}")

    if (ROOT / "ArkLib.lean").is_file():
        try:
            umbrella_text = (ROOT / "ArkLib.lean").read_text(encoding="utf-8")
            umbrella = [local_import_target(token) or token
                        for token in imports(umbrella_text)]
        except (OSError, ValueError) as error:
            # As above, a lexer-unmaskable umbrella is a finding, not a
            # crash discarding the errors already collected.
            errors.append(f"Unreadable ArkLib.lean umbrella ({error})")
            umbrella = []
    else:
        errors.append("Missing ArkLib.lean umbrella")
        umbrella = []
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
