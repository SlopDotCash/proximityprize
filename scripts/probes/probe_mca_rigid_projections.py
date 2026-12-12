#!/usr/bin/env python3
"""Arithmetic and orientation certificates for mca-rigid-projections.md.

Run with uv run --python 3.12 --with python-flint python <this script>.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod

from flint import fmpz_mat
from probe_mu64_unit_lattice import orthogonal_lengths, prime_factor, require
from probe_padded_deep_mca import BLS

M = 2**22
FACTORS = (10177, 125527, 859267, 2529403, 906349, 2508409, 52437899, 254760293)
# Projected discrete logarithms of (i-z^-j)/(i-z^j) at j=1,3,...,63.
LOGS = (
    47305565489644835497995277463595040852160982933345,
    16462058299977404276191097963650235831526390420903,
    34779295783800440811304970416834135868399370289808,
    53004797957001822280866935989664367682884528048914,
    2941946861228379309349347044760981471103258850759,
    65325580553071417465912379498035660628443549169397,
    37512543958309351008171521719611906381480987810254,
    3492088524542200743511074053119189449074119646649,
    58027679031389358944011808343951036477318361797828,
    80895512164761130744833278200171104776891316276314,
    49077307369693139905050634076715776834342465934025,
    11994884365516236462475743367946873951347116400742,
    62854517556030233332778418042436988927084550867599,
    60059358197583858497061067466284798716795593130805,
    6975596884832521235883298953370267226227310063191,
    13490552272940724624506196645220559424022555316898,
    48705487402730924655054555490839693949057543943875,
    6815902423120134835616777213041335352873331512885,
    9937582215500755824664110088836336045922819636151,
    39816053639205997066638113490887358840408552511203,
    15368167793316652430787354265323735421086838629958,
    22889841565422290494964132086908778272605855661613,
    30995391586344574653746241634528338961756962006688,
    59785848124860563959393279240943237607153062785399,
    62101915866054477649368186260784659997244958047419,
    76998792523867306102989845478677001607954475538795,
    69007193225635868728150477982845202095352241395745,
    49681195823712716985483401994815120131677178191724,
    3427283597019983327936520663096974357137750950461,
    16021422856391922188200546857195872412188311360350,
    54885918352143886625693835009986696584872176364675,
    76926341789114715768661713126372035172129519017605,
)


def odd_switches():
    """Check a multiplicative independence certificate by exact Gram-Schmidt."""
    q = prod(FACTORS)
    require((BLS-1) % q == 0 and gcd(q, LOGS[0]) == 1 and
            all(prime_factor(f) for f in FACTORS), "bad projected order")
    z = pow(7, (BLS-1)//256, BLS)
    i = pow(z, 64, BLS)
    gen = pow(7, (BLS-1)//q, BLS)
    require(i*i % BLS == BLS-1 and pow(gen, q, BLS) == 1 and
            all(pow(gen, q//f, BLS) != 1 for f in FACTORS), "generator")
    for j, a in zip(range(1, 64, 2), LOGS, strict=True):
        value = (i-pow(z, -j, BLS))*pow(i-pow(z, j, BLS), -1, BLS)
        require(pow(value, (BLS-1)//q, BLS) == pow(gen, a, BLS), "projected log")
    rows = [[int(i == j) for j in range(32)] for i in range(32)]
    rows[0][0] = q
    for j in range(1, 32):
        rows[j][0] = -LOGS[j]*pow(LOGS[0], -1, q) % q
    basis = fmpz_mat(rows).lll()
    require(abs(basis.det()) == q and all(sum(int(a)*b for a,b in zip(row, LOGS)) % q == 0
                                         for row in basis.tolist()), "kernel")
    gram = basis*basis.transpose()
    _, lengths = orthogonal_lengths([list(map(int, row)) for row in gram.tolist()])
    require(min(lengths) > 32, "short vector might exist")
    print(f"32 independent binary switches, minimum squared orthogonal length > 32")


def singles(a, b):
    """Two pairs of empty nodes have their four children doubled."""
    excluded = {64}
    for t in (a,b):
        excluded.update((2*t, 128-2*t, t, 128-t, 64-t, 64+t))
    result = [j for j in range(1,128) if j not in excluded]
    require(len(result) == 114, "overlapping switches")
    return result


def cover(indices):
    """One reversing subset per phase and parity."""
    reps = {(0,0): set()}
    for j in indices:
        for (t,b), subset in list(reps.items()):
            reps.setdefault(((t+j) % 256, 1-b), subset | {j})
        if len(reps) == 512:
            break
    require(len(reps) == 512, "incomplete phases")
    return reps.values()


def rigidity():
    indices = singles(1,3)
    for retain, missing in ((1,{6,122}), (3,{2,126})):
        new = singles(retain,5)
        require(missing.issubset(new), "missing switches")
        cover([x for x in new if x not in missing])
    max_edges = 0
    for flips in cover(indices):
        signed = [-j if j in flips else j for j in indices]
        pairs = defaultdict(list)
        for a,b in combinations(signed, 2):
            pairs[(a+b) % 256].append((a,b))
        anchor = signed[75]
        edges = set()
        for a in signed:
            if a == anchor:
                continue
            for b,c in pairs[(-a-anchor) % 256]:
                if len({a,b,c,anchor}) == 4:
                    edges.add(tuple(sorted((a,b,c,anchor))))
                    break
            else:
                raise ArithmeticError("incomplete star")
        require(all(sum(e) % 256 == 0 and anchor in e for e in edges), "four flips")
        max_edges = max(max_edges, len(edges))
    require(max_edges <= 81, "too many edges")
    print(f"All 512 phases, at most {max_edges} four-flip edges and five other masks")


@lru_cache(None)
def occupancy(h, t, freeze):
    """Count by half-size and number of orientations available before freezing."""
    if h == 0:
        return Counter({(0,0): 1}) if t == 0 else Counter()
    out = Counter()
    for e in range(3):
        weight = (2 if h == 1 else 4) if freeze and e == 1 else 1
        below = occupancy(h-1, t-e, freeze)
        for (a,b), x in below.items():
            for (c,d), y in below.items():
                out[a+c+e,b+d+2*(e == 1)] += x*y*weight
    return out


def graph_bound(bits):
    """Multiplicative and additive coordinates on a common affine line."""
    return min(2**a+isqrt(2*2**a*3**(bits-a)) for a in range(bits+1))


def capacity():
    counts = occupancy(6,6,False)
    patterns = sum(x for (s,b), x in counts.items() if s == 65)
    joint = sum(x*graph_bound(b) for (s,b), x in counts.items() if s == 65)
    fixed = sum(x for (s,b), x in occupancy(6,6,True).items() if s == 65)
    require(patterns < 2**37 and joint < 2**84 and fixed < 2**96, "last site")
    print(f"Occupancy patterns {patterns}, affine graph {joint}, constant projection {fixed}")
    for size, g in ((62506624293440530117808311279234332, 1701),):
        w, rem = divmod(M, g)
        cap = size+86
        lines = 2003302677179528193446423423
        require((g-1)*cap > 2*M*g*lines, "monotonicity")
        old = w*cap + (2*M*M+2*M*rem*lines)//(g-1)
        last = (2*M+1)**2*2**37 + 2*M*2**84 + (2*M//(g-1))*2**96
        require(old+last+1 <= BLS//2**128, "mixed bound")
        print(f"At g={g} the combined upper bound is {old+last+1} labels")


if __name__ == '__main__':
    rigidity()
    odd_switches()
    capacity()
