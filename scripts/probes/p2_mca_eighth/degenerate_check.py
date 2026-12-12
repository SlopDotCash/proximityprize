r"""Check that the rank-deficient (collinear) systems found by quartet_search.py come from a
solution f of degree <= D - 1 together with X f: the solution space of the one-coordinate system
restricted to degree <= D - 1 is nonzero, and the full space is spanned by f and X f.

usage: python3 degenerate_check.py quartets_n{n}_D{D}_{pattern}.json
"""
import sys, json
from quartet_search import P, prim_root_of_unity
from quartet_verify import system, nullspace

if len(sys.argv) != 2:
    sys.exit("usage: degenerate_check.py QUARTETS.json")
try:
    with open(sys.argv[1]) as handle:
        d = json.load(handle)
except (OSError, ValueError) as error:
    sys.exit(f"cannot read quartet JSON {sys.argv[1]}: {error}")
if not isinstance(d, dict) or not all(
        isinstance(d.get(key), int) and not isinstance(d.get(key), bool)
        for key in ("n", "D")) or not isinstance(d.get("hits"), list):
    sys.exit("quartet JSON must have integer n, D and a hits list")
if any(not isinstance(h, dict) or not isinstance(h.get("planar"), bool)
       or (not h["planar"] and not isinstance(h.get("E"), dict))
       for h in d["hits"]):
    sys.exit("each hit must have a planar flag and, if degenerate, an E map")
if not any(not h["planar"] for h in d["hits"]):
    sys.exit(f"{sys.argv[1]}: no degenerate (non-planar) hits to check")
n, D = d["n"], d["D"]
g = prim_root_of_unity(n)
ok = 0
for h in d["hits"]:
    if h["planar"]:
        continue
    rows = system(n, D, g, h["E"])
    full = nullspace(rows, 3 * (D + 1))
    # restrict to degree <= D-1: add rows forcing the top coefficient of each f_i to vanish
    extra = []
    for i in range(3):
        r = [0] * (3 * (D + 1))
        r[i * (D + 1) + D] = 1
        extra.append(r)
    low = nullspace(rows + extra, 3 * (D + 1))
    if len(full) == 2 and len(low) == 1:
        ok += 1
    else:
        print("other structure:", len(full), len(low))
print(f"{ok} of {sum(1 for h in d['hits'] if not h['planar'])} degenerate systems: nullity 2 = <f, X f> with deg f <= D-1")
