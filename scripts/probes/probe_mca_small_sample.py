"""Verify the sample estimates and reconstruct F73 syndrome lines without their labels."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as Q
from itertools import combinations

from probe_cubic_apolar_witness import E, K, L, N, P, evaluate, require, vanisher
from probe_mca_projected_supports import annihilator, extend, minus


def production():
    e = 2**28 - 1
    l = e // 3
    require(3 * l == e and e * (e + 2) // (l - 1) == 3 * e + 15, "active count")
    for r in (4, Q(e, 4)):
        d = 1 + Q(e, r)
        require((e + r) * (l - 1 - d) > (e + 3 - d) * (r - 3), "class bound")
    require((e + Q(2 * l + 10, 3)) * (Q(1, 3) - Q(l - 6, e + 3)) < 10, "mean")
    require((Q(33 * e, 50 * (e - 3)) - Q(33, 50)) * 2 * e < 4, "mean correction")
    require(Q(e, 500000) > 14, "large overlap")
    r = 2 * l + 10
    gap = 2 * l + Q(r, 9) - 10 - r + 5
    require(gap > 0 and gap**2 > 2 * e * (5 + Q(e, 10000)), "small overlap")
    require(e - 3 - Q(e, 3) > Q(33 * e, 50), "good count")
    p = Q(50 * (l + 1), 33 * e)
    require(
        e - 2 * Q(e, 10000) + 7 < e and Q(17 * r, 9) - l + 7 < e, "pole plus coverage"
    )
    require(e * (l - 1) < l * (e + 1) and e + 2 - l >= 2 * l + 2, "anchor mean")
    require(2 * l + 1 > Q(e - 3, 2), "every outside support omits an auxiliary site")
    for q in (4, 7, 26, 2 * l + 2, 2 * l + 3):
        for a in {(q + 1) // 2, q - 1, q}:
            favorable = a * (a - 1) * (a - 2) + 3 * (q - a) * a * (a - 1)
            require(
                favorable - a * (q - 1) * (q - 2) == a * (q - a) * (2 * a - q),
                "auxiliary probability",
            )
    bounds = (e * p**33 + 33 * (l - 1) * p**32,)
    require(all(x < 1 for x in bounds), "sampling")
    print(
        f"Production: at most {3 + 33 + 3} supports; failure bounds (millionths rounded up)",
        [1 + int(b * 10**6) for b in bounds],
    )


def moment(weights, dimension):
    return tuple(
        sum(c * pow(x, j, P) for x, c in weights.items()) % P for j in range(dimension)
    )


def lift(sites, target):
    """Recover evaluation weights by Lagrange interpolation."""
    result = {}
    for x in sites:
        p = vanisher(sites - {x})
        c = sum(a * b for a, b in zip(p, target)) % P
        result[x] = c * pow(evaluate(p, x), -1, P) % P
    require(moment(result, len(target)) == target, "failed lift")
    return result


def intersection(sets):
    rows = ()
    for t in sets:
        primal = extend((), (moment({x: 1}, E + 2) for x in t), P)
        rows = extend(rows, annihilator(primal, E + 2, P), P)
    (answer,) = annihilator(rows, E + 2, P)
    return answer


def reconstruct(anchor, core, panel, aux, x0):
    """Only the supports and their assigned roles are inputs."""
    f = vanisher(anchor)
    w = intersection([t - anchor for t in core])
    sets = list(dict.fromkeys(panel + aux))
    rows = {}
    for t in sets:
        weights = lift(t - anchor, w)
        rows[t] = moment(
            {x: c * pow(evaluate(f, x), -1, P) % P for x, c in weights.items()}, N - K
        )
    base = rows[sets[0]]
    z = {t: lift(anchor, minus(rows[t], 1, base, P)) for t in sets}
    a = {t: z[t][x0] for t in aux}

    def fit(x, sample):
        first, second = [t for t in sample if x not in t][:2]
        slope = (z[first][x] - z[second][x]) * pow(a[first] - a[second], -1, P) % P
        require(slope != 0, "constant coordinate")
        return (z[first][x] - a[first] * slope) % P, slope

    for t in panel:
        y = min(x for x in anchor - t if sum(x not in r for r in aux) >= 2)
        u, v = fit(y, aux)
        label = (z[t][y] - u) * pow(v, -1, P) % P
        require(label == a.get(t, label), "auxiliary parameter changed")
        a[t] = label
    require(len(a) == len(set(a.values())), "panel label collision")
    u, v = {}, {}
    for x in anchor:
        sample = aux if sum(x not in r for r in aux) >= 2 else panel
        u[x], v[x] = fit(x, sample)
    return extend((), (minus(base, -1, moment(u, N - K), P), moment(v, N - K)), P)


def control():
    """Exercise both the maximum-overlap case and a deliberately harder pivot."""
    core = {pow(5, i + 4 * j, P) for i in range(3) for j in range(18)}
    sets = []
    for t in range(P):
        f = [pow(t, L - 1 - j // 3, P) if j % 3 == 0 else 0 for j in range(E + 1)]
        roots = frozenset(x for x in core if evaluate(f, x) == 0)
        if len(roots) == E:
            sets.append(roots)
    require(len(sets) == E + 3, "example")
    line = extend(
        (), [tuple(int(j == i) for j in range(N - K)) for i in (E - 1, E + 2)], P
    )
    checked = 0
    for anchor in sets:
        close = [t for t in sets if t != anchor and t & anchor]
        far = [t for t in sets if not t & anchor]
        panel = far[:2]
        aux = panel
        for d0 in close:
            for k in far:
                require(len(d0 - anchor) == 3 and not (d0 & k), "R=3 branch")
                actual = reconstruct(anchor, [d0, k], panel, aux, min(anchor))
                require(actual == line, "short reconstruction")
                checked += 1
        for d0, k in combinations(far, 2):
            if d0 & k:
                continue
            # Here the first difference has numerator of degree bound E-3.
            # One further comparison against a constant kills all possible poles.
            candidate = reconstruct(
                anchor, [d0, k, close[0]], [d0, k], [d0, k], min(anchor)
            )
            require(candidate == line, "alternative reconstruction")
            checked += 1
    print(f"F{P}: {checked} reconstructions, original syndrome line in every case")


if __name__ == "__main__":
    production()
    control()
