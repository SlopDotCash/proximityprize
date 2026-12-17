"""Census of split pencils with three full fibres on mu_N over F_p, classified against char 0.

usage: python3 census.py N d pmin pmax [maxprimes] [threads]
For each prime p = 1 mod N in [pmin, pmax] (at most maxprimes of them) run enum_pencils and
report: number of dihedral classes, how many are reductions of characteristic-zero pencils
(the same exponent sets are dependent over Z[zeta_N]), and structural flags for the others.
"""
import sys, json
from pencil_lib import primes_1_mod, run_enum, char0_pencil, mask_to_set, antipodal, same_parity

if not 5 <= len(sys.argv) <= 7:
    sys.exit("usage: census.py N d pmin pmax [maxprimes] [threads]")
try:
    N, d, lo, hi = map(int, sys.argv[1:5])
    maxp = int(sys.argv[5]) if len(sys.argv) > 5 else 10**9
    th = int(sys.argv[6]) if len(sys.argv) > 6 else 8
except ValueError:
    sys.exit("usage: census.py N d pmin pmax [maxprimes] [threads]")
if maxp < 0 or th <= 0:
    sys.exit("usage: census.py N d pmin pmax [maxprimes] [threads]")
cache = {}
res = []
for p in primes_1_mod(N, lo, hi)[:maxp]:
    g, triples = run_enum(N, d, p, th)
    n0 = 0
    exotic = []
    for t in triples:
        S = [mask_to_set(m, N) for m in t]
        key = t
        if key not in cache:
            cache[key] = char0_pencil(N, *S)
        if cache[key]:
            n0 += 1
        else:
            exotic.append(t)
    flags = []
    for t in exotic:
        flags.append({
            "masks": [hex(m) for m in t],
            "antipodal": [antipodal(m, N) for m in t],
            "same_parity": [same_parity(m, N) for m in t],
        })
    print(json.dumps({"N": N, "d": d, "p": p, "g": g, "classes": len(triples), "char0": n0,
                      "modp_only": len(exotic), "examples": flags[:3]}), flush=True)
    res.append((p, len(triples), n0, len(exotic)))
