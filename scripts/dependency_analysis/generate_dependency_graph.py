#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""
Generate dependency graph for ArkLib Lean files.
This script parses import statements and creates a visual representation
of the dependency relationships between modules.
"""

import os
import re
import json
from pathlib import Path
from collections import defaultdict, deque
from typing import Dict, List, Set, Tuple
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lean_lexer import guess_interpolated, import_tokens, live_text

def canonical_module_name(name: str) -> str:
    """One spelling per module, however its components were quoted.

    A guillemet-quoted component with no dot or space is that component's
    plain name (`«ArkLib».Foo` and `ArkLib.«Foo»` both name the module in
    `ArkLib/Foo.lean`); a component containing a dot or space keeps its
    quotes (`ArkLib.«Foo.Bar»` is `ArkLib/Foo.Bar.lean`, not the nested
    `ArkLib.Foo.Bar`).  Without this, one module split into two graph
    nodes and the escaped-root import was dropped as external.
    """
    parts = []
    for part in module_components(name):
        if part.startswith('«') and part.endswith('»'):
            inner = part[1:-1]
            if inner and '.' not in inner and not any(c.isspace() for c in inner):
                part = inner
        parts.append(part)
    return '.'.join(parts)

def is_internal_module(name: str) -> bool:
    """Whether `name` is the root ArkLib module or one of its submodules."""
    name = canonical_module_name(name)
    return name == 'ArkLib' or name.startswith('ArkLib.')

def module_components(name: str) -> List[str]:
    """Components of a module name, splitting on dots outside guillemets.

    A quoted component may itself contain dots (`ArkLib.«Data.Science».Foo`
    has three components, the middle one `«Data.Science»`), so a plain
    `split('.')` invents components that are not in the name.
    """
    parts = []
    current = []
    in_quoted = False
    for char in name:
        if char == '«':
            in_quoted = True
        elif char == '»':
            in_quoted = False
        if char == '.' and not in_quoted:
            parts.append(''.join(current))
            current = []
        else:
            current.append(char)
    parts.append(''.join(current))
    return parts

def find_lean_files(root_dir: str) -> List[str]:
    """Find all .lean files in the given directory."""
    lean_files = []
    skip_dirs = {'.lake', '.git', '.cursor', '.claude', '.vscode'}
    # Prune build/tool directories by exact name, so a directory such
    # as .github or x.git, or a checkout under a .lake-* ancestor, is
    # still scanned.
    # A symlink is judged by its target too, so a link such as
    # ArkLib/Vendor -> ../.lake/build cannot re-admit a skipped tree.
    # Each real directory is scanned at most max_visits times, so diamond
    # links cannot multiply the scan exponentially.
    real_root = os.path.realpath(root_dir)
    max_visits = 4
    visits = {real_root: 1}
    stack = [(root_dir, frozenset({real_root}))]
    while stack:
        current, ancestors = stack.pop()
        for entry in sorted(os.scandir(current), key=lambda e: e.name):
            if entry.is_dir(follow_symlinks=True):
                if entry.name in skip_dirs:
                    continue
                real = os.path.realpath(entry.path)
                if real in ancestors:
                    continue
                if entry.is_symlink():
                    parts = set(os.path.relpath(real, real_root).split(os.sep))
                    parts.add(os.path.basename(real))
                    if parts & skip_dirs:
                        continue
                if visits.get(real, 0) >= max_visits:
                    continue
                visits[real] = visits.get(real, 0) + 1
                stack.append((entry.path, ancestors | {real}))
            elif entry.name.endswith('.lean'):
                lean_files.append(entry.path)
    return sorted(lean_files)

_NUMBER_BEFORE_RE = re.compile(
    r"(?:0[xX][0-9A-Fa-f_]*|0[bB][01_]*|0[oO][0-7_]*"
    r"|[0-9][0-9_]*(?:\.[0-9][0-9_]*)?(?:[eE][+-]?[0-9][0-9_]*)?)$")


def _number_before(text: str, i: int) -> bool:
    match = _NUMBER_BEFORE_RE.search(text, max(0, i - 128), i)
    if match is None:
        return False
    start = match.start()
    return start == 0 or not (text[start - 1].isalnum()
                              or text[start - 1] in "_'.\u00ab")


def strip_lean_comments(text: str) -> str:
    """Replace Lean comments with spaces, keeping offsets and newlines stable.

    Block comments nest; `/--` and `/-!` open a comment like `/-` does
    (mirroring `scripts/integration/extract_downstream_extensions.py`).
    Character, string, interpolated-string and raw-string literals are
    skipped so a comment marker inside one does not start or end a comment.
    An unclosed block comment runs to
    the end of the file instead of raising, so callers keep their own
    error handling for unreadable input.
    """
    chars = list(text)
    n = len(text)

    def hide(start: int, end: int) -> None:
        for j in range(start, end):
            if chars[j] != "\n":
                chars[j] = " "

    def scan_plain_string(start):
        j = start + 1
        while j < n:
            if text[j] == "\\":
                j += 2
            elif text[j] == '"':
                return j + 1
            else:
                j += 1
        return n

    def scan_interpolated_string(start):
        j = start + 1
        while j < n:
            if text[j] == "\\":
                j += 2
            elif text[j] == '"':
                return j + 1
            elif text[j] == "{":
                j = scan_hole(j + 1)
                if j >= n:
                    return n
                j += 1
            else:
                j += 1
        return n

    def scan_hole(j):
        depth = 0
        while j < n:
            if text.startswith("--", j):
                end = text.find("\n", j)
                end = n if end < 0 else end
                hide(j, end)
                j = end
            elif text.startswith("/-", j):
                start = j
                j += 3 if j + 2 < n and text[j + 2] in "-!" else 2
                comment_depth = 1
                while j < n and comment_depth:
                    if text.startswith("/-", j):
                        j += 2
                        comment_depth += 1
                    elif text.startswith("-/", j):
                        comment_depth -= 1
                        j += 2
                    else:
                        j += 1
                hide(start, j)
            elif text[j] == '"':
                if guess_interpolated(text, j):
                    j = scan_interpolated_string(j)
                else:
                    j = scan_plain_string(j)
            elif text[j] == "'" and (not (text[j - 1].isalnum()
                                          or text[j - 1] in "_'")
                                     or _number_before(text, j)):
                char = re.match(r"'(?:\\.|[^'\\\n])'", text[j:j + 4])
                j += len(char.group(0)) if char else 1
            elif text[j] == "r" and (not (text[j - 1].isalnum()
                                          or text[j - 1] in "_'")
                                     or _number_before(text, j)):
                raw = re.match(r'r(#+)?"', text[j:])
                if raw:
                    hashes = raw.group(1) or ""
                    end = text.find('"' + hashes, j + len(raw.group(0)))
                    if end < 0:
                        return n
                    j = end + len(hashes) + 1
                else:
                    j += 1
            elif text[j] == "{":
                depth += 1
                j += 1
            elif text[j] == "}":
                if depth == 0:
                    return j
                depth -= 1
                j += 1
            else:
                j += 1
        return n

    i = 0
    while i < n:
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end < 0 else end
            hide(i, end)
            i = end
        elif text.startswith("/-", i):
            start = i
            # `/--` and `/-!` are tokens; the body starts after them, so
            # `/--/` does not close the comment (Lean's finishCommentBlock).
            i += 3 if i + 2 < n and text[i + 2] in "-!" else 2
            depth = 1
            while i < n and depth:
                if text.startswith("/-", i):
                    # Only the opener above is a doc token: Lean's
                    # finishCommentBlock advances a nested `/-` past
                    # the `-` only, so a nested `/--/` still closes
                    # on its `-/`. Skipping the marker here left the
                    # outer comment unclosed and hid following imports.
                    i += 2
                    depth += 1
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            hide(start, i)
        elif text[i] == "'" and (i == 0 or not (text[i - 1].isalnum()
                                                 or text[i - 1] in "_'")
                                     or _number_before(text, i)):
            # A char literal ('"', '-', '\\n'): its contents are not a
            # string opener or comment marker. A prime ending an
            # identifier (foo') fails the lookbehind and falls through.
            char = re.match(r"'(?:\\.|[^'\\\n])'", text[i:i + 4])
            i += len(char.group(0)) if char else 1
        elif text[i] == '"':
            if guess_interpolated(text, i):
                i = scan_interpolated_string(i)
            else:
                i = scan_plain_string(i)
        elif text[i] == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")
                                     or _number_before(text, i)):
            raw = re.match(r'r(#+)?"', text[i:])
            if raw:
                hashes = raw.group(1) or ""
                end = text.find('"' + hashes, i + len(raw.group(0)))
                if end < 0:
                    break
                i = end + len(hashes) + 1
            else:
                i += 1
        else:
            i += 1
    return "".join(chars)


def split_module_list(text: str, *, strip_qualifier: bool = True) -> List[str]:
    """Split the module list of one import command into module names.

    Comments are already blanked by the caller. Names are separated by
    whitespace, except inside a guillemet-quoted component (`«a b»`), and
    an `all` qualifier is ignored for imports. Interactive searches can
    instead request a component literally named `all`.
    """
    tokens = []
    current = []
    in_quoted = False
    for char in text:
        if char == '«':
            in_quoted = True
        elif char == '»':
            in_quoted = False
        if char.isspace() and not in_quoted:
            if current:
                tokens.append(''.join(current))
                current = []
        else:
            current.append(char)
    if current:
        tokens.append(''.join(current))
    return [token for token in tokens if token != 'all'] if strip_qualifier else tokens


def parse_imports(file_path: str) -> List[str]:
    """Parse import statements from a Lean file."""
    # An unreadable or non-UTF-8 source must fail the run, not shrink
    # the graph: warning-and-[] dropped every import edge of that file
    # while the generator still exited 0 with a smaller graph.
    with open(file_path, 'r', encoding='utf-8') as f:
        content = f.read()

    # Import-looking lines inside comments or literals are not imports.
    # The parked Oracle modules are wrapped in a whole-file block comment,
    # and their import lines must not become graph edges. Read live code
    # only through the shared lexer (the same notion of live code as the
    # source gates); if its reading budget runs out, fall back to the
    # local comment stripper rather than reading raw text.
    live, exhausted = live_text(content)
    content = strip_lean_comments(content) if exhausted else live

    # One module name: plain or guillemet-quoted components joined by dots.
    module_token = re.compile(
        r"(?:«[^»]+»|[^\s.«»()\[\]{}:=;,]+)"
        r"(?:\.(?:«[^»]+»|[^\s.«»()\[\]{}:=;,]+))*")
    return [name for _, name in import_tokens(content, module_token.fullmatch)]


def normalize_module_name(file_path: str, root_dir: str) -> str:
    """Convert file path to normalized module name."""
    # Module identity follows the path Lean imports, including a symlink alias.
    relative = os.path.relpath(str(file_path).replace("\\", "/"), str(root_dir).replace("\\", "/"))
    parts = relative.replace("\\", "/").removesuffix(".lean").split("/")
    # A path component containing a dot or space is one quoted component
    # (`ArkLib/Foo.Bar.lean` is `ArkLib.«Foo.Bar»`), matching the spelling
    # canonical_module_name gives the corresponding import.
    return '.'.join(
        f'«{part}»' if part not in ('.', '..') and ('.' in part or any(c.isspace() for c in part)) else part
        for part in parts)


def build_dependency_graph(lean_files: List[str], root_dir: str) -> Dict[str, List[str]]:
    """Build dependency graph from Lean files."""
    graph = defaultdict(list)
    file_to_module = {}

    # First pass: create mapping from file to module name
    for file_path in lean_files:
        module_name = normalize_module_name(file_path, root_dir)
        file_to_module[file_path] = module_name

    # Second pass: parse imports and build graph
    for file_path in lean_files:
        module_name = file_to_module[file_path]
        # Every scanned module is a node, even if it imports nothing
        # internal and nothing imports it yet.
        graph.setdefault(module_name, [])
        imports = parse_imports(file_path)

        # A module imported twice by one file (repeated import lines, or
        # named twice in one import list) is still one dependency edge;
        # appending it twice duplicates DOT/JSON edges and inflates the
        # dependency counts explore_dependencies.py reports.
        for imp in dict.fromkeys(canonical_module_name(i) for i in imports):
            # Handle both external (Mathlib) and internal (ArkLib) imports
            if is_internal_module(imp):
                # Internal import: graph[imported] lists its importers. The
                # text summary, top-level graph and explorer all read edges
                # as imported -> importer, so keep that single convention.
                graph[imp].append(module_name)
            # Note: External imports like Mathlib are not added to internal graph

    return dict(graph)

def find_cycles(graph: Dict[str, List[str]]) -> List[List[str]]:
    """Find cycles in the dependency graph using DFS.

    Iterative, so a dependency chain longer than the interpreter recursion
    limit is reported on rather than crashing the graph generation.
    """
    visited = set()
    cycles = []

    for root in graph:
        if root in visited:
            continue
        visited.add(root)
        path = [root]
        rec_stack = {root}
        iterators = [iter(graph.get(root, []))]
        while iterators:
            advanced = False
            for neighbor in iterators[-1]:
                if neighbor in rec_stack:
                    cycle_start = path.index(neighbor)
                    cycles.append(path[cycle_start:] + [neighbor])
                    continue
                if neighbor in visited:
                    continue
                visited.add(neighbor)
                rec_stack.add(neighbor)
                path.append(neighbor)
                iterators.append(iter(graph.get(neighbor, [])))
                advanced = True
                break
            if not advanced:
                iterators.pop()
                rec_stack.remove(path.pop())

    return cycles

def _dot_escape(value: str) -> str:
    """Escape a module name for a quoted DOT string.

    A guillemet-quoted component can contain a double quote or backslash
    (`ArkLib.«a"b»`), which would otherwise terminate the DOT string
    early and corrupt the graph; mirrors `generate_top_level_graph`.
    """
    return (
        value.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
    )

def generate_dot_graph(graph: Dict[str, List[str]], output_file: str):
    """Generate DOT format graph for Graphviz."""
    with open(output_file, 'w', encoding='utf-8') as f:
        f.write("digraph ArkLibDependencies {\n")
        f.write("  rankdir=TB;\n")
        f.write("  node [shape=box, style=filled, fillcolor=lightblue];\n")
        f.write("  edge [color=gray];\n\n")

        # Add nodes
        all_nodes = set()
        for module, deps in graph.items():
            all_nodes.add(module)
            all_nodes.update(deps)

        for node in sorted(all_nodes):
            if is_internal_module(node):
                f.write(f'  "{_dot_escape(node)}" [fillcolor=lightgreen];\n')
            else:
                f.write(f'  "{_dot_escape(node)}";\n')

        f.write("\n")

        # Add edges
        for module, deps in graph.items():
            for dep in deps:
                f.write(f'  "{_dot_escape(module)}" -> "{_dot_escape(dep)}";\n')

        f.write("}\n")

def generate_json_graph(graph: Dict[str, List[str]], output_file: str):
    """Generate JSON format dependency graph."""
    graph_data = {
        "nodes": [],
        "edges": []
    }

    all_nodes = set()
    for module, deps in graph.items():
        all_nodes.add(module)
        all_nodes.update(deps)

    for node in sorted(all_nodes):
        node_data = {
            "id": node,
            "type": "internal" if is_internal_module(node) else "external"
        }
        graph_data["nodes"].append(node_data)

    for module, deps in graph.items():
        for dep in deps:
            edge_data = {
                "source": module,
                "target": dep
            }
            graph_data["edges"].append(edge_data)

    with open(output_file, 'w', encoding='utf-8') as f:
        json.dump(graph_data, f, indent=2)

def generate_text_summary(graph: Dict[str, List[str]], output_file: str):
    """Generate human-readable text summary of dependencies."""
    # build_dependency_graph keys the graph by the imported module, so
    # graph[imported] lists its importers. Invert once here: deps_of
    # maps each module to the modules it actually imports, which is what
    # the "N dependencies" labels below claim to report.
    deps_of: Dict[str, List[str]] = defaultdict(list)
    all_modules: Set[str] = set()
    for imported, importers in graph.items():
        all_modules.add(imported)
        for importer in importers:
            all_modules.add(importer)
            deps_of[importer].append(imported)
    for module in deps_of:
        deps_of[module] = sorted(set(deps_of[module]))

    with open(output_file, 'w', encoding='utf-8') as f:
        f.write("ArkLib Dependency Summary\n")
        f.write("=" * 50 + "\n\n")

        # Group by top-level modules
        top_level = defaultdict(list)
        for module in all_modules:
            canonical = canonical_module_name(module)
            if canonical.startswith('ArkLib.'):
                parts = module_components(canonical)
                if len(parts) >= 2:
                    top_level[parts[1]].append(module)

        for category, modules in sorted(top_level.items()):
            f.write(f"{category.upper()} MODULES:\n")
            f.write("-" * 30 + "\n")
            for module in sorted(modules):
                deps = deps_of.get(module, [])
                f.write(f"{module} ({len(deps)} dependencies)\n")
                for dep in sorted(deps):
                    f.write(f"  -> {dep}\n")
                f.write("\n")

        # Find modules with most dependencies
        f.write("MODULES WITH MOST DEPENDENCIES:\n")
        f.write("-" * 40 + "\n")
        # Tie-break by name: all_modules is a set, so count-only sorting
        # reshuffled tied modules between runs (and across the top-20
        # cutoff), producing spurious diffs in the generated summary.
        sorted_modules = sorted(
            ((module, deps_of.get(module, [])) for module in all_modules
             if is_internal_module(module)),
            key=lambda x: (-len(x[1]), x[0]))
        for module, deps in sorted_modules[:20]:
            f.write(f"{module}: {len(deps)} dependencies\n")

class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated option.

    Plain ``store`` is last-wins, so ``--root a --root b`` silently
    scans the second tree and drops the first, and the graphs look
    like a fresh run of the invocation that was written down. Each
    option names one value, so a second spelling is ambiguous, not
    an override.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


def main():
    parser = argparse.ArgumentParser(description='Generate dependency graph for ArkLib',
                                     allow_abbrev=False)
    parser.add_argument('--root', default='.', action=_SingleValueAction,
                        help='Root directory (default: current)')
    parser.add_argument('--output-dir', default='dependency_graphs',
                        action=_SingleValueAction,
                        help='Output directory for graphs')
    parser.add_argument('--format', choices=['dot', 'json', 'text', 'all'], default='all',
                       action=_SingleValueAction,
                       help='Output format (default: all)')

    args = parser.parse_args()

    root_dir = os.path.abspath(args.root)
    if not os.path.isdir(root_dir):
        parser.error(f"--root is not an existing directory: {args.root}")
    output_dir = args.output_dir

    # Validate every output before writing any: an output directory
    # squatted by a file crashed makedirs with a traceback, and one
    # output squatted by a directory (or a symlink generation would
    # write through) crashed mid-run after earlier graphs were already
    # rewritten, leaving a half-updated set that looks like a fresh run.
    if os.path.lexists(output_dir) and not os.path.isdir(output_dir):
        parser.error(f"--output-dir is not a directory: {output_dir}")
    outputs = []
    if args.format in ['dot', 'all']:
        outputs.append(os.path.join(output_dir, 'arklib_dependencies.dot'))
    if args.format in ['json', 'all']:
        outputs.append(os.path.join(output_dir, 'arklib_dependencies.json'))
    if args.format in ['text', 'all']:
        outputs.append(os.path.join(output_dir, 'arklib_dependencies.txt'))
    try:
        os.makedirs(output_dir, exist_ok=True)
        for output in outputs:
            if os.path.islink(output) or (os.path.lexists(output) and (
                    not os.path.isfile(output) or os.stat(output).st_nlink > 1
                    or not os.access(output, os.W_OK))):
                parser.error(f"graph output must be an unlinked, writable regular file: {output}")
            if not os.path.exists(output) and not os.access(output_dir, os.W_OK | os.X_OK):
                parser.error(f"graph output directory is not writable: {output_dir}")
    except OSError as error:
        parser.error(f"cannot prepare graph outputs in {output_dir}: {error}")

    print(f"Scanning for Lean files in {root_dir}...")
    lean_files = find_lean_files(root_dir)
    print(f"Found {len(lean_files)} Lean files")
    if not lean_files:
        # An existing but wrong --root scanned nothing and still wrote
        # empty graphs with a success exit.
        parser.error(f"no Lean files found under --root: {args.root}")

    print("Building dependency graph...")
    graph = build_dependency_graph(lean_files, root_dir)

    print(f"Graph has {len(graph)} modules with dependencies")

    # Check for cycles
    cycles = find_cycles(graph)
    if cycles:
        print(f"Warning: Found {len(cycles)} dependency cycles:")
        for cycle in cycles[:5]:  # Show first 5 cycles
            print(f"  {' -> '.join(cycle)}")
        if len(cycles) > 5:
            print(f"  ... and {len(cycles) - 5} more")
    else:
        print("No dependency cycles found")

    # Generate outputs
    if args.format in ['dot', 'all']:
        dot_file = os.path.join(output_dir, 'arklib_dependencies.dot')
        generate_dot_graph(graph, dot_file)
        print(f"Generated DOT graph: {dot_file}")

    if args.format in ['json', 'all']:
        json_file = os.path.join(output_dir, 'arklib_dependencies.json')
        generate_json_graph(graph, json_file)
        print(f"Generated JSON graph: {json_file}")

    if args.format in ['text', 'all']:
        text_file = os.path.join(output_dir, 'arklib_dependencies.txt')
        generate_text_summary(graph, text_file)
        print(f"Generated text summary: {text_file}")

    print(f"\nAll outputs saved to: {output_dir}")
    print("\nTo visualize the DOT file:")
    print("  dot -Tpng arklib_dependencies.dot -o arklib_dependencies.png")
    print("  dot -Tsvg arklib_dependencies.dot -o arklib_dependencies.svg")

if __name__ == "__main__":
    main()
