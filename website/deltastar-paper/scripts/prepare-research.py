"""Read the canonical certificate registry without importing its search dependencies."""
import ast
import json
import math
import subprocess
from pathlib import Path

site = Path(__file__).resolve().parents[1]
root = site.parents[1]
registry = root / "scripts/probes/hdd_certificates.py"
# The rows below are stamped with HEAD as their source commit, so the
# registry they are read from must be exactly the committed one; an
# uncommitted edit would publish numbers HEAD does not contain.
registry_rel = registry.relative_to(root).as_posix()
tracked = subprocess.run(
    ["git", "ls-files", "--error-unmatch", "--", registry_rel],
    cwd=root, capture_output=True,
)
dirty = subprocess.check_output(
    ["git", "status", "--porcelain", "--", registry_rel],
    cwd=root, text=True,
).strip()
if tracked.returncode != 0 or dirty:
    raise SystemExit(
        "Commit scripts/probes/hdd_certificates.py before preparing "
        "research data: sourceCommit must describe the registry the "
        "rows are read from."
    )
values = {}
try:
    statements = ast.parse(registry.read_text(encoding="utf-8")).body
except (OSError, SyntaxError, ValueError) as error:
    raise SystemExit(f"Cannot parse certificate registry: {error}") from None
REGISTRY_NAMES = {"NEXP", "RECORDS", "RECORDS_LOOSE"}
MUTABLE_REGISTRY_NAMES = {"RECORDS", "RECORDS_LOOSE"}


def _aliases_registry(node):
    if isinstance(node, ast.Name):
        return node.id in MUTABLE_REGISTRY_NAMES
    if isinstance(node, ast.Subscript):
        # A row taken out of the registry aliases it just as the list
        # itself does: `row = RECORDS[0]` then `row[5] = ...` mutates
        # the registry the literal reader already read.
        base = node
        while isinstance(base, ast.Subscript):
            base = base.value
        return isinstance(base, ast.Name) and base.id in MUTABLE_REGISTRY_NAMES
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return any(_aliases_registry(elt) for elt in node.elts)
    if isinstance(node, ast.Dict):
        return any(
            _aliases_registry(part)
            for part in (*node.keys, *node.values) if part is not None
        )
    if isinstance(node, ast.IfExp):
        return _aliases_registry(node.body) or _aliases_registry(node.orelse)
    if isinstance(node, ast.BoolOp):
        return any(_aliases_registry(value) for value in node.values)
    if isinstance(node, ast.Starred):
        return _aliases_registry(node.value)
    return False


_MUTATING_METHODS = {
    "add", "append", "clear", "discard", "extend", "insert", "pop",
    "remove", "reverse", "setdefault", "sort", "update",
    "__delitem__", "__setitem__",
}


def check_nested_mutations(stmt):
    """The literal reader handles only direct top-level stores and calls."""
    # A loop variable bound from the registry aliases a row (or the list
    # itself) just as `alias = RECORDS` does: `for row in RECORDS:
    # row[5] = 999` and `[row.__setitem__(5, 999) for row in RECORDS]`
    # mutate the registry the literal reader already read, so the rows
    # published under HEAD were the pre-mutation ones. Refuse a store,
    # a mutating method call, or a fresh alias rooted at such a variable.
    # Read-only loops (the registry's own validation unpacks rows) and
    # passing unpacked scalars to helpers stay allowed.
    bound = set()
    for node in ast.walk(stmt):
        if isinstance(node, (ast.For, ast.AsyncFor)) \
                and _aliases_registry(node.iter):
            bound.update(n.id for n in ast.walk(node.target)
                         if isinstance(n, ast.Name))
        elif isinstance(node, ast.comprehension) \
                and _aliases_registry(node.iter):
            bound.update(n.id for n in ast.walk(node.target)
                         if isinstance(n, ast.Name))
    if bound:
        def root_name(node):
            while isinstance(node, (ast.Subscript, ast.Attribute)):
                node = node.value
            return node.id if isinstance(node, ast.Name) else None

        # A fresh alias of a loop variable (`alias = row`) carries the
        # same reach; merely reading a field (`agreement = row[5]`)
        # binds a scalar and stays allowed, so only an alias that is
        # itself mutated below is refused.
        for node in ast.walk(stmt):
            if isinstance(node, (ast.Assign, ast.AnnAssign)) \
                    and node.value is not None \
                    and isinstance(node.value, ast.Name) \
                    and node.value.id in bound:
                targets = (node.targets if isinstance(node, ast.Assign)
                           else [node.target])
                bound.update(n.id for t in targets
                             for n in ast.walk(t)
                             if isinstance(n, ast.Name))
        for node in ast.walk(stmt):
            mutated = (
                isinstance(node, ast.Subscript)
                and isinstance(node.ctx, (ast.Store, ast.Del))
                and root_name(node) in bound
            ) or (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Attribute)
                and node.func.attr in _MUTATING_METHODS
                and root_name(node.func.value) in bound
            )
            if mutated:
                raise SystemExit(
                    "Unsupported nested certificate registry mutation: "
                    "use a top-level literal assignment, +=, append or extend.")
    direct = []
    if isinstance(stmt, ast.Assign):
        direct = stmt.targets
    elif isinstance(stmt, (ast.AnnAssign, ast.AugAssign)):
        direct = [stmt.target]
    elif isinstance(stmt, ast.Expr):
        direct = [stmt.value]
    elif isinstance(stmt, ast.Delete):
        direct = stmt.targets
    for node in ast.walk(stmt):
        if isinstance(node, ast.Call) and any(
                isinstance(part, ast.Name) and part.id in MUTABLE_REGISTRY_NAMES
                for arg in (*node.args, *(kw.value for kw in node.keywords))
                for part in ast.walk(arg)):
            raise SystemExit("Unsupported nested certificate registry mutation: "
                             "use a top-level literal assignment, +=, append or extend.")
        if node in direct:
            continue
        if isinstance(node, (ast.Name, ast.Subscript)) and isinstance(node.ctx, (ast.Store, ast.Del)):
            base = node
            while isinstance(base, ast.Subscript):
                base = base.value
            if isinstance(base, ast.Name) and base.id in REGISTRY_NAMES:
                raise SystemExit("Unsupported nested certificate registry mutation: "
                                 "use a top-level literal assignment.")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            base = node.func.value
            if isinstance(base, ast.Name) and base.id in REGISTRY_NAMES:
                raise SystemExit("Unsupported nested certificate registry mutation: "
                                 "use a top-level append or extend.")
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) \
                and node.name in REGISTRY_NAMES:
            raise SystemExit("Unsupported nested certificate registry mutation: "
                             "use a top-level literal assignment.")
        if isinstance(node, ast.Import) and any(
                (alias.asname or alias.name.split(".")[0]) in REGISTRY_NAMES
                for alias in node.names):
            raise SystemExit("Unsupported nested certificate registry mutation: "
                             "use a top-level literal assignment.")
        if isinstance(node, ast.ImportFrom) and any(
                (alias.asname or alias.name) in REGISTRY_NAMES
                for alias in node.names):
            raise SystemExit("Unsupported nested certificate registry mutation: "
                             "use a top-level literal assignment.")
        if isinstance(node, (ast.Assign, ast.AnnAssign)) \
                and node.value is not None and _aliases_registry(node.value):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if not (isinstance(node.value, ast.Name) and len(targets) == 1
                    and isinstance(targets[0], ast.Name)
                    and targets[0].id == node.value.id):
                raise SystemExit("Unsupported nested certificate registry mutation: "
                                 "use a top-level literal assignment, +=, append or extend.")
        if isinstance(node, ast.NamedExpr) and _aliases_registry(node.value) \
                and node.target.id not in MUTABLE_REGISTRY_NAMES:
            raise SystemExit("Unsupported nested certificate registry mutation: "
                             "use a top-level literal assignment, +=, append or extend.")
        if isinstance(node, (ast.Return, ast.Yield, ast.YieldFrom, ast.Lambda)) \
                and _aliases_registry(
                    node.body if isinstance(node, ast.Lambda) else node.value):
            raise SystemExit("Unsupported nested certificate registry mutation: "
                             "use a top-level literal assignment, +=, append or extend.")


for stmt in statements:
    check_nested_mutations(stmt)
    # `RECORDS.append(record)` and `RECORDS.extend([...])` define the same
    # registry rows as `RECORDS += [...]`; ignoring either would publish
    # stale rows. Every other mutation of the registry lists is refused
    # for the same reason: silently publishing rows the registry no
    # longer holds, stamped with a HEAD that does not contain them.
    if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call) \
            and isinstance(stmt.value.func, ast.Attribute) \
            and isinstance(stmt.value.func.value, ast.Name) \
            and stmt.value.func.value.id in {"RECORDS", "RECORDS_LOOSE"}:
        name, method = stmt.value.func.value.id, stmt.value.func.attr
        existing = values.get(name)
        if method not in {"append", "extend"} or len(stmt.value.args) != 1 \
                or stmt.value.keywords or not isinstance(existing, list):
            raise SystemExit(
                f"Unsupported certificate registry mutation {name}.{method}(...): "
                "use a literal assignment, +=, append or extend so the rows can be read.")
        try:
            literal = ast.literal_eval(stmt.value.args[0])
        except (SyntaxError, ValueError):
            raise SystemExit(
                f"Certificate registry {name}.{method}(...) argument is not a "
                "literal; prepare-research cannot read it.") from None
        if method == "append":
            existing.append(literal)
        elif isinstance(literal, (list, tuple)):
            existing.extend(literal)
        else:
            raise SystemExit(
                f"Certificate registry {name}.extend(...) argument is not a "
                "list of records.")
        continue
    mutated = []
    if isinstance(stmt, ast.Delete):
        mutated = stmt.targets
    elif isinstance(stmt, ast.Assign):
        mutated = [t for t in stmt.targets if isinstance(t, ast.Subscript)]
    elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Subscript):
        mutated = [stmt.target]
    elif isinstance(stmt, ast.AugAssign) and (
            not isinstance(stmt.op, ast.Add) or isinstance(stmt.target, ast.Subscript)):
        mutated = [stmt.target]
    def registry_root(target):
        # Walk the whole subscript chain: `RECORDS[0][5] = ...` roots at
        # RECORDS just as `RECORDS[0] = ...` does, and checking only the
        # first level let the nested store publish the stale row.
        while isinstance(target, ast.Subscript):
            target = target.value
        return target

    if any(isinstance(t, (ast.Name, ast.Subscript))
           and isinstance(registry_root(t), ast.Name)
           and registry_root(t).id in {"NEXP", "RECORDS", "RECORDS_LOOSE"}
           for t in mutated):
        raise SystemExit(
            "Unsupported certificate registry mutation: use a literal "
            "assignment, +=, append or extend so the rows can be read.")
    # Annotated assignments and `RECORDS += [...]` appends define the same
    # registry values as plain assignments; ignoring either would publish
    # stale rows (or crash on a name that is present).
    if isinstance(stmt, ast.Assign):
        targets, value, append = stmt.targets, stmt.value, False
    elif isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
        targets, value, append = [stmt.target], stmt.value, False
    elif isinstance(stmt, ast.AugAssign) and isinstance(stmt.op, ast.Add):
        targets, value, append = [stmt.target], stmt.value, True
    else:
        continue
    for target in targets:
        if isinstance(target, ast.Name) and target.id in {"NEXP", "RECORDS", "RECORDS_LOOSE"}:
            try:
                literal = ast.literal_eval(value)
            except (SyntaxError, ValueError):
                raise SystemExit(
                    f"Certificate registry {target.id} is not a literal; "
                    "prepare-research cannot read it.") from None
            if append:
                existing = values.get(target.id)
                if isinstance(existing, (list, tuple)) and isinstance(literal, (list, tuple)):
                    values[target.id] = type(existing)([*existing, *literal])
                elif existing is None:
                    raise SystemExit(f"Certificate registry {target.id} is undefined before +=")
                else:
                    try:
                        values[target.id] = existing + literal
                    except TypeError:
                        raise SystemExit(
                            f"Incompatible values for certificate registry {target.id} +="
                        ) from None
            else:
                values[target.id] = literal
missing = REGISTRY_NAMES - values.keys()
if missing:
    raise SystemExit(
        f"Certificate registry {registry} does not define: {', '.join(sorted(missing))}")
# Validate the values before deriving published rows from them: a float
# NEXP or a short/non-integer record crashed with a traceback, and an
# agreement outside 0..n published a radius outside [0, 1] (negative above
# the code length) stamped with the source commit.
if not isinstance(values["NEXP"], int) or isinstance(values["NEXP"], bool) \
        or not 0 <= values["NEXP"] <= 64:
    raise SystemExit("Certificate registry NEXP must be an integer in [0, 64].")
n = 1 << values["NEXP"]
if n != 262144:
    raise SystemExit("Update the page's code-length description before publishing this registry.")
for name in ("RECORDS", "RECORDS_LOOSE"):
    records = values[name]
    if not isinstance(records, (list, tuple)) or any(
            not isinstance(record, (list, tuple)) or len(record) < 6
            or any(not isinstance(field, int) or isinstance(field, bool)
                   or field < 0 for field in record[:6])
            or record[5] > n
            for record in records):
        raise SystemExit(
            f"Certificate registry {name} must be a list of records with "
            "six non-negative integer fields and an agreement within the "
            "code length.")
best = {}
for record in (*values["RECORDS"], *values["RECORDS_LOOSE"]):
    rate, d, m, smax, jcap, agreement, *_ = record
    if rate not in best or agreement < best[rate][5]:
        best[rate] = record
if set(best) != {2, 4, 8, 16}:
    raise SystemExit("Review the page for the new certificate rates.")
sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
rows = [{"rate": rate, "johnson": f"{1-math.sqrt(1/rate):.5f}",
         "radius": f"{1-record[5]/n:.5f}", "agreement": record[5],
         "derivativeOrder": record[1], "multiplicity": record[2]}
        for rate, record in sorted(best.items())]
data_dir = site / "data"
output = data_dir / "research.json"
# A symlinked or hard-linked research.json would be written through to
# its target; a directory output (or a file where data/ belongs)
# crashed with a traceback. Refuse cleanly before writing, as copy-mine
# already refuses its destinations.
if (data_dir.is_symlink()
        or (data_dir.exists() and not data_dir.is_dir())
        or output.is_symlink()
        or (output.exists() and (not output.is_file()
                                  or output.stat().st_nlink > 1))):
    raise SystemExit(
        "Refusing to write data/research.json: not a regular file in a "
        "real data directory.")
data_dir.mkdir(exist_ok=True)
output.write_text(json.dumps({"sourceCommit": sha, "records": rows}, indent=2) + "\n")
print(f"Prepared {len(rows)} certificate rows from {sha[:12]}")
