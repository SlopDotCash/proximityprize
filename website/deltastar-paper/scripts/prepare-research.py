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
for stmt in ast.parse(registry.read_text()).body:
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
            literal = ast.literal_eval(value)
            if append:
                existing = values.get(target.id)
                if isinstance(existing, (list, tuple)) and isinstance(literal, (list, tuple)):
                    values[target.id] = type(existing)([*existing, *literal])
                elif existing is None:
                    values[target.id] = literal
                else:
                    values[target.id] = existing + literal
            else:
                values[target.id] = literal
missing = {"NEXP", "RECORDS", "RECORDS_LOOSE"} - values.keys()
if missing:
    raise SystemExit(
        f"Certificate registry {registry} does not define: {', '.join(sorted(missing))}")
n = 1 << values["NEXP"]
if n != 262144:
    raise SystemExit("Update the page's code-length description before publishing this registry.")
best = {}
for record in values["RECORDS"] + values["RECORDS_LOOSE"]:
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
(site / "data").mkdir(exist_ok=True)
(site / "data/research.json").write_text(json.dumps({"sourceCommit": sha, "records": rows}, indent=2) + "\n")
print(f"Prepared {len(rows)} certificate rows from {sha[:12]}")
