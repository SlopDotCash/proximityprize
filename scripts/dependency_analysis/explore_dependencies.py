#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""
Interactive script to explore ArkLib dependencies.
"""

import json
import argparse
from collections import defaultdict

if __package__:
    from .generate_dependency_graph import canonical_module_name, is_internal_module, split_module_list
else:
    from generate_dependency_graph import canonical_module_name, is_internal_module, split_module_list


def load_dependencies(json_file: str):
    """Load dependency data from JSON file.

    Raises ValueError on a syntactically valid file of the wrong shape:
    every mode below indexes nodes/edges and their id/type/source/target
    fields directly, so a malformed graph otherwise crashed with a
    KeyError/TypeError traceback instead of a clean error.

    Quoted spellings of one module (`«ArkLib».Foo`, `ArkLib.«Foo»`)
    are canonicalised the way the generator canonicalises its graph
    nodes, so a lookup by either spelling finds the module and
    duplicate spellings merge into one node.
    """
    with open(json_file, 'r', encoding='utf-8') as f:
        try:
            data = json.load(f)
        except RecursionError:
            # Report nesting errors through the same path as malformed graphs.
            raise ValueError(
                f"malformed dependency graph: {json_file!r}") from None
    if not isinstance(data, dict) \
            or not isinstance(data.get('nodes'), list) \
            or not isinstance(data.get('edges'), list) \
            or not all(isinstance(node, dict)
                       and isinstance(node.get('id'), str)
                       and isinstance(node.get('type'), str)
                       for node in data['nodes']) \
            or not all(isinstance(edge, dict)
                       and isinstance(edge.get('source'), str)
                       and isinstance(edge.get('target'), str)
                       for edge in data['edges']) \
            or len({node['id'] for node in data['nodes']}) != len(data['nodes']):
        # Duplicate node ids too: the generator emits each module once, and
        # a duplicated id listed the module twice in the category view
        # with an inflated count.
        raise ValueError(f"malformed dependency graph: {json_file!r}")
    nodes = {}
    for node in data['nodes']:
        canonical = canonical_module_name(node['id'])
        nodes.setdefault(canonical,
                         {'id': canonical, 'type': node['type']})
    # Edges that differed only in quoting become one edge, as the
    # nodes do above.
    edges = []
    seen = set()
    for edge in data['edges']:
        pair = (canonical_module_name(edge['source']),
                canonical_module_name(edge['target']))
        if pair not in seen:
            seen.add(pair)
            edges.append({'source': pair[0], 'target': pair[1]})
    return {'nodes': list(nodes.values()), 'edges': edges}

def normalize_module_name(name: str) -> str:
    """Prefix short names with ArkLib., keeping the root module as-is.

    Canonicalise quoted components the way the generator does: a quoted
    component with no dot or space is its plain name (`«ArkLib».Foo` and
    `ArkLib.«Foo»` both name the `ArkLib.Foo` node), while a dotted
    component keeps its quotes (`ArkLib.«Foo.Bar»` is a different module).
    """
    name = canonical_module_name(name)
    if name == 'ArkLib' or name.startswith('ArkLib.'):
        return name
    return f"ArkLib.{name}"

def show_module_info(data, module_name: str) -> bool:
    """Show detailed information about a specific module."""
    module_name = normalize_module_name(module_name)

    # Find the module
    module_node = None
    for node in data['nodes']:
        if node['id'] == module_name:
            module_node = node
            break

    if not module_node:
        print(f"Module '{module_name}' not found.")
        return False

    # Generator edges run imported module -> importer
    # (build_dependency_graph keys the graph by the imported module), so
    # this module's dependencies are the sources of edges targeting it.
    # A duplicated edge is still one dependency (as the top list already
    # counts it); listing it twice inflated both counts in this view.
    # A self-edge is not a dependency and an endpoint missing from
    # `nodes` is not a module this graph knows (the top list already
    # excludes both); listing either inflated the counts here.
    node_ids = {node['id'] for node in data['nodes']}
    dependencies = sorted({edge['source'] for edge in data['edges']
                           if edge['target'] == module_name
                           and edge['source'] != module_name
                           and edge['source'] in node_ids})

    # Find dependents (what imports this module)
    dependents = sorted({edge['target'] for edge in data['edges']
                         if edge['source'] == module_name
                         and edge['target'] != module_name
                         and edge['target'] in node_ids})

    print(f"\nModule: {module_name}")
    print(f"Type: {module_node['type']}")
    print(f"Dependencies ({len(dependencies)}):")
    for dep in dependencies:
        print(f"  -> {dep}")

    print(f"\nDependents ({len(dependents)}):")
    for dep in dependents:
        print(f"  -> {dep}")
    return True

def show_category_summary(data, category: str) -> bool:
    """Show summary for a specific category."""
    category = normalize_module_name(category)

    node_ids = {node['id'] for node in data['nodes']}
    modules = []
    for node in data['nodes']:
        # A category is a whole name component: `Data` must not also list
        # sibling categories such as `Database`, and `To` is not a category
        # merely because `ToMathlib` and `ToVCVio` start with it.
        if node['id'] == category or node['id'].startswith(category + '.'):
            modules.append(node['id'])

    if not modules:
        print(f"Category '{category}' not found.")
        return False

    print(f"\nCategory: {category}")
    print(f"Modules ({len(modules)}):")
    for module in sorted(modules):
        # Count dependencies
        deps = len({edge['source'] for edge in data['edges']
                    if edge['target'] == module
                    and edge['source'] != module
                    and edge['source'] in node_ids})
        print(f"  {module} ({deps} dependencies)")
    return True

def show_top_dependencies(data, limit: int = 10):
    """Show modules with most dependencies."""
    if limit < 0:
        raise ValueError("limit must be non-negative")
    dep_counts = defaultdict(int)
    # A duplicated edge is still one dependency, and ties break by name
    # so the list is stable regardless of edge order in the JSON.
    node_ids = {node['id'] for node in data['nodes']}
    for source, target in {(edge['source'], edge['target'])
                           for edge in data['edges']}:
        # A self-edge is not a dependency, and an edge endpoint missing
        # from `nodes` is not a module this graph can rank: counting
        # either put a phantom (or the module itself) in the top list.
        if (source != target and source in node_ids and target in node_ids
                and is_internal_module(target)):
            dep_counts[target] += 1

    sorted_modules = sorted(dep_counts.items(), key=lambda x: (-x[1], x[0]))

    print(f"\nTop {limit} modules by dependency count:")
    print("-" * 50)
    for module, count in sorted_modules[:limit]:
        print(f"{module}: {count} dependencies")

def show_dependency_path(data, source: str, target: str) -> bool:
    """Show dependency path between two modules."""
    source = normalize_module_name(source)
    target = normalize_module_name(target)
    node_ids = {node['id'] for node in data['nodes']}
    for module_name in (source, target):
        if module_name not in node_ids:
            print(f"Module '{module_name}' not found.")
            return False

    dependencies = {}
    for edge in data['edges']:
        if edge['source'] in node_ids:
            dependencies.setdefault(edge['target'], []).append(edge['source'])

    visited = {source}
    queue = [(source, [source])]
    head = 0
    while head < len(queue):
        current, path = queue[head]
        head += 1
        if current == target:
            print(f"\nDependency path from {source} to {target}:")
            print(" -> ".join(path))
            return True
        for next_module in dependencies.get(current, []):
            if next_module not in visited:
                visited.add(next_module)
                queue.append((next_module, path + [next_module]))

    print(f"No dependency path found from {source} to {target}")
    return True

def interactive_mode(data):
    """Run interactive mode."""
    print("ArkLib Dependency Explorer")
    print("=" * 30)
    print("Commands:")
    print("  info <module>     - Show module information")
    print("  category <cat>    - Show category summary")
    print("  top [N]           - Show top N modules by dependencies")
    print("  path <from> <to>  - Show dependency path")
    print("  quit              - Exit")
    print()

    while True:
        try:
            cmd = split_module_list(input("> "), strip_qualifier=False)
            if not cmd:
                continue

            # Exact arity per command: a trailing token was silently
            # dropped, so `info ArkLib.Foo ArkLib.Bar` reported only
            # the first module and `quit now` quit -- the interactive
            # twin of the combined-flag drop the CLI dispatch refuses.
            if cmd[0] == 'quit' and len(cmd) == 1:
                break
            elif cmd[0] == 'info' and len(cmd) == 2:
                show_module_info(data, cmd[1])
            elif cmd[0] == 'category' and len(cmd) == 2:
                show_category_summary(data, cmd[1])
            elif cmd[0] == 'top' and len(cmd) <= 2:
                limit = nonnegative_int(cmd[1]) if len(cmd) > 1 else 10
                show_top_dependencies(data, limit)
            elif cmd[0] == 'path' and len(cmd) == 3:
                show_dependency_path(data, cmd[1], cmd[2])
            else:
                print("Invalid command. Type 'quit' to exit.")
        except (KeyboardInterrupt, EOFError):
            # Ctrl-C, Ctrl-D, or a piped stdin that ends without `quit`:
            # input will never arrive again, so end the session instead of
            # spinning on the EOF error.
            break
        except Exception as e:
            print(f"Error: {e}")

def nonnegative_int(value: str) -> int:
    limit = int(value)
    if limit < 0:
        raise argparse.ArgumentTypeError("limit must be non-negative")
    return limit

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


class _SingleFlagAction(argparse.Action):
    """Store True once, refusing a repeated flag."""

    def __init__(self, option_strings, dest, default=False, required=False, help=None):
        super().__init__(option_strings=option_strings, dest=dest, nargs=0,
                         const=True, default=default, required=required, help=help)

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_options", None)
        if seen is None:
            seen = set()
            namespace._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)


def main():
    parser = argparse.ArgumentParser(description='Explore ArkLib dependencies', allow_abbrev=False)
    parser.add_argument('json_file', help='JSON dependency file')
    # The dispatch below runs exactly one mode; without mutual exclusion a
    # second mode flag was silently dropped and the run exited 0, even when
    # the dropped mode named a module or category that does not exist.
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--info', action=_SingleValueAction, help='Show info for specific module')
    modes.add_argument('--category', action=_SingleValueAction, help='Show summary for specific category')
    modes.add_argument('--top', action=_SingleValueAction, type=nonnegative_int, help='Show top N modules by dependencies')
    modes.add_argument('--path', action=_SingleValueAction, nargs=2, help='Show dependency path between two modules')
    modes.add_argument('--interactive', '-i', action=_SingleFlagAction, help='Run interactive mode')

    args = parser.parse_args()

    try:
        data = load_dependencies(args.json_file)
        print(f"Loaded {len(data['nodes'])} nodes and {len(data['edges'])} edges")

        # `is not None`, not truthiness: an empty --info/--category fell
        # through to the usage hint and exited 0 with no lookup done.
        if args.info is not None:
            return 0 if show_module_info(data, args.info) else 1
        elif args.category is not None:
            return 0 if show_category_summary(data, args.category) else 1
        elif args.top is not None:
            show_top_dependencies(data, args.top)
        elif args.path:
            return 0 if show_dependency_path(data, args.path[0], args.path[1]) else 1
        elif args.interactive:
            interactive_mode(data)
        else:
            print("Use --help for usage information or --interactive for interactive mode")

    except FileNotFoundError:
        print(f"Error: File '{args.json_file}' not found.")
        return 1
    except (json.JSONDecodeError, UnicodeDecodeError):
        print(f"Error: Invalid JSON file '{args.json_file}'.")
        return 1
    except (OSError, ValueError) as error:
        print(f"Error: {error}")
        return 1
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
