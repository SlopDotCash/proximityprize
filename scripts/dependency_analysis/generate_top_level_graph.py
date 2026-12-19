#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""
Generate a simplified top-level dependency graph for ArkLib.
This shows only the main categories and their relationships.
"""

import os
import json
import argparse
import stat
import sys
from collections import defaultdict


def _dot_escape(value: str) -> str:
    """Escape a category name for a quoted DOT string."""
    return (
        value.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
    )


def category_of(module_id: str) -> str | None:
    """Top-level category of an ArkLib module id.

    A quoted component may itself contain dots (``ArkLib.«Data.Science».Foo``
    is a module in category ``«Data.Science»``), so split on dots that are
    outside guillemets only.
    """
    # A quoted component with no dot or space is that component's plain
    # name, for the root as for the category: «ArkLib».Data.Foo and
    # ArkLib.«Data».Foo are both category Data, the same canonicalisation
    # generate_dependency_graph applies to graph nodes. A dotted quoted
    # category keeps its quotes, as below.
    for prefix in ('ArkLib.', '«ArkLib».'):
        if module_id.startswith(prefix):
            rest = module_id[len(prefix):]
            break
    else:
        return None
    if rest.startswith('«'):
        end = rest.find('»')
        if end == -1:
            return None
        # The quoted spelling must be the whole component: an empty
        # ``«»`` names no category, and text glued after the closing
        # guillemet (``ArkLib.«Data»Foo``) is not a module id at all.
        # Counting either invented a phantom category node (labelled
        # ``«»`` or ``Data``) with a module count in the DOT output,
        # for a node the dependency generator never emitted.
        if end == 1 or (end + 1 < len(rest) and rest[end + 1] != '.'):
            return None
        category = rest[:end + 1]
        inner = category[1:-1]
        if inner and '.' not in inner and not any(c.isspace() for c in inner):
            return inner
        return category
    category = rest.split('.', 1)[0]
    # A plain component cannot contain whitespace or guillemets; either
    # means the id is malformed (``ArkLib.Data Foo.Bar``), not a
    # category spelled with a space.
    if not category or any(c.isspace() or c in '«»' for c in category):
        return None
    return category


def _canonical_module_id(module_id: str) -> str:
    """One spelling per module, however its components were quoted.

    ``category_of`` already lands ``«ArkLib».Data.Foo``,
    ``ArkLib.«Data».Foo`` and ``ArkLib.Data.Foo`` in the same category,
    but the category's module set keyed on the raw id, so those
    spellings of one module each counted towards the category total.
    Strip the quotes from a component with no dot or space (the
    canonicalisation ``generate_dependency_graph`` applies to its
    graph nodes, and ``explore_dependencies`` to the same JSON); a
    dotted or spaced component keeps its quotes, as it names a
    different module.
    """
    parts, current, quoted = [], [], False
    for char in module_id:
        if char == "«":
            quoted = True
        elif char == "»":
            quoted = False
        if char == "." and not quoted:
            parts.append("".join(current))
            current = []
        else:
            current.append(char)
    parts.append("".join(current))
    canonical = []
    for part in parts:
        if len(part) > 1 and part.startswith("«") and part.endswith("»"):
            inner = part[1:-1]
            if inner and "." not in inner and not any(
                    char.isspace() for char in inner):
                part = inner
        canonical.append(part)
    return ".".join(canonical)


def generate_top_level_graph(json_file: str, output_file: str):
    """Generate a simplified top-level dependency graph."""
    # A .lean output is a Lean source, not a DOT graph: it is a plain,
    # unlinked regular file (or does not exist yet), so the same-as-input
    # and non-regular checks below let open(..., 'w') replace it with DOT
    # text. Refuse it -- by the given name and by its resolved target, so
    # a differently named symlink to a .lean source is refused too --
    # before anything is read or written.
    if output_file.casefold().endswith('.lean') \
            or os.path.realpath(output_file).casefold().endswith('.lean'):
        raise ValueError(f"output {output_file!r} is a Lean source file")
    with open(json_file, 'r', encoding='utf-8') as f:
        try:
            data = json.load(f)
        except RecursionError:
            # A deeply nested graph raises RecursionError from the JSON
            # decoder, not JSONDecodeError; main() catches OSError and
            # ValueError only, so it crashed with a traceback instead of
            # the clean malformed-graph error below.
            raise ValueError(
                f"malformed dependency graph: {json_file!r}") from None
    # Validate the shape the loops below index directly, as the explorer
    # does: a wrong-shape graph otherwise crashed with a KeyError/
    # TypeError/AttributeError traceback instead of a clean error.
    if not isinstance(data, dict) \
            or not isinstance(data.get('nodes'), list) \
            or not isinstance(data.get('edges'), list) \
            or not all(isinstance(node, dict)
                       and isinstance(node.get('id'), str)
                       for node in data['nodes']) \
            or not all(isinstance(edge, dict)
                       and isinstance(edge.get('source'), str)
                       and isinstance(edge.get('target'), str)
                       for edge in data['edges']):
        raise ValueError(f"malformed dependency graph: {json_file!r}")

    # Group modules by top-level category
    categories = defaultdict(set)
    for node in data['nodes']:
        category = category_of(node['id'])
        if category is not None:
            categories[category].add(_canonical_module_id(node['id']))

    # Create simplified graph
    top_level_graph = defaultdict(set)

    for edge in data['edges']:
        source = edge['source']
        target = edge['target']

        source_cat = category_of(source)
        target_cat = category_of(target)
        # An edge endpoint missing from `nodes` still names a real module:
        # counting only node categories left its category as an unlabelled
        # implicit DOT node with no module count, and under-reported the
        # category total.
        if source_cat is not None:
            categories[source_cat].add(_canonical_module_id(source))
        if target_cat is not None:
            categories[target_cat].add(_canonical_module_id(target))
        if source_cat is not None and target_cat is not None:
            # Generator edges run imported -> importer, so the importer
            # (target) depends on the imported module (source): the edge
            # between categories runs importer category -> imported category.

            if source_cat != target_cat:
                top_level_graph[target_cat].add(source_cat)

    # The output must not be the input under another name (same path, a
    # symlink, or a hard link): writing the DOT graph there truncates the
    # dependency graph JSON this generator and the explorer both read.
    # A link to some other file is refused for the same reason: stat()
    # follows a symlink to a regular single-link target (and reports a
    # dangling link as missing), so the checks below let open(..., 'w')
    # overwrite -- or silently create -- a file the caller never named,
    # and a hard link writes through to the file's other name.
    if os.path.islink(output_file):
        raise ValueError(f"output {output_file!r} is a symbolic link")
    try:
        destination = os.stat(output_file)
    except FileNotFoundError:
        pass
    else:
        if not stat.S_ISREG(destination.st_mode):
            raise ValueError(f"output {output_file!r} is not a regular file")
        if destination.st_nlink > 1:
            raise ValueError(f"output {output_file!r} is a hard link")
        if os.path.samestat(os.stat(json_file), destination):
            raise ValueError(
                f"output {output_file!r} is the input graph {json_file!r}")

    # Generate DOT file
    with open(output_file, 'w', encoding='utf-8') as f:
        f.write("digraph ArkLibTopLevel {\n")
        f.write("  rankdir=TB;\n")
        f.write("  node [shape=box, style=filled, fillcolor=lightblue, fontsize=12];\n")
        f.write("  edge [color=gray, penwidth=2];\n\n")

        # Add category nodes
        for category in sorted(categories.keys()):
            count = len(categories[category])
            escaped = _dot_escape(category)
            f.write(f'  "{escaped}" [label="{escaped}\\n({count} modules)", fillcolor=lightgreen];\n')

        f.write("\n")

        # Add edges between categories
        for source_cat, target_cats in sorted(top_level_graph.items()):
            for target_cat in sorted(target_cats):
                f.write(f'  "{_dot_escape(source_cat)}" -> "{_dot_escape(target_cat)}";\n')

        f.write("}\n")

    print(f"Generated top-level graph: {output_file}")
    print(f"Categories: {len(categories)}")
    print(f"Inter-category dependencies: {sum(len(deps) for deps in top_level_graph.values())}")

def main():
    parser = argparse.ArgumentParser(description='Generate top-level dependency graph for ArkLib')
    parser.add_argument('input_json', help='Input JSON dependency file')
    parser.add_argument('output_dot', help='Output DOT file')

    args = parser.parse_args()

    try:
        generate_top_level_graph(args.input_json, args.output_dot)
    except (OSError, ValueError) as error:
        print(f"Error: {error}", file=sys.stderr)
        return 1
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
