
import sys as _sys

if len(_sys.argv) < 2 or (__name__ == "__main__" and len(_sys.argv) > 2):
    _sys.exit("usage: oriented_check.py PROBE_DIR")
import os as _os
if __name__ == "__main__" and not all(_os.path.isfile(_os.path.join(_sys.argv[1], _module)) for _module in ("probe_oriented_fiber_lists.py", "probe_reciprocal_fiber_lists.py")):
    _sys.exit("usage: oriented_check.py PROBE_DIR (directory must contain probe_oriented_fiber_lists.py and probe_reciprocal_fiber_lists.py)")

# Independent brute-force validation of the repository's oriented_counter with the production
# omitted set (reserved relative exponents 0,16,32,48) at quotient order 64, small subset sizes.
import sys
from itertools import combinations
from collections import defaultdict
sys.path.insert(0, sys.argv[1])
from probe_oriented_fiber_lists import oriented_counter
from probe_reciprocal_fiber_lists import signature_of
order = 64
omitted = range(0, order, 16)
ordinary = [j for j in range(1, order) if j % 16]
for size in (2, 3, 4, 5):
    actual = defaultdict(lambda: [0]*(2*order))
    for T in combinations(ordinary, size):
        sig = tuple(signature_of(set(T), order))
        actual[sig][sum(T) % (2*order)] += 1
    count = oriented_counter(order, size, omitted)
    bad = sum(1 for sig, hist in actual.items() if list(count(sig)) != hist)
    print(size, len(actual), "signatures; mismatches:", bad)
