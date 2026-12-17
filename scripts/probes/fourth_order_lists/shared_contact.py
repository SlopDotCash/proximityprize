"""Use two derivatives of each residual product, with exact quotient losses.

Run with Python 3 and a C++17 compiler. Regenerates all eight rank bounds.
The proof and scope are given in shared-contact.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: shared_contact.py")


import json
from math import ceil

if __package__:
    from . import monge_planes as mp
else:
    import monge_planes as mp

ci = mp.ci
N = ci.fi.N

# A, ell, degrees remaining at weights 4+ and 8+, thresholds by quadratic weight.
PROFILES = (
    (724305591, 39, (21, 18, 15, 10, 2), (), {}),
    (475899917, 44, (27, 25, 22, 19, 14, 9), (0, 4), {9: (15000000,)}),
    (
        313154632,
        60,
        (35, 33, 30, 27, 24, 19, 14, 6),
        (0, 5, 3),
        {8: (10000, 70000, 450000, 3000000, 6500000), 9: (15000000,)},
    ),
    (207135816, 62, (42, 40, 37, 34, 30, 25, 19, 11), (22, 13, 9), {9: (7000000,)}),
)


def cases(index, D, profiles=PROFILES):
    A, _, one, two, thresholds = profiles[index]
    gamma = A - D + 4
    for d, w, q, sharp in ci.cuts_for(one, two):
        if sharp:
            assert (d, w, q) == (2, 8, 2)
            yield d, w, q, "frequency", ci.fi.gamma(A, D) + 8, 0
            continue
        if index == 0 and w == 7 and q == 1:
            assert d == 11 and not two
            yield 9, 7, 1, "mixed", ci.fi.gamma(A, D) + 7, 0
        steps = thresholds.get(w, ()) if q == 2 else ()
        if not steps:
            yield d, w, q, "ordinary", gamma, 0
            continue
        assert w in (8, 9, 10)
        previous = 0
        for u in steps:
            assert previous < u < gamma
            degree = D - 4 + 4 * (A - u) + 5 * max(0, D - 4 - u)
            yield d, w, q, f"above-{u}", gamma - previous, max(0, degree - (D * d - w))
            previous = u
        yield d, w, q, "remaining", gamma - previous, 0


def direct_chart(A, d, w):
    # The half-rate mixed cut excludes dependence on Y3 for these two cells.
    if w == 7 and d in (9, 10):
        return ci.fi.volume(3, d, w)
    return ci.linear(A, d, w)


def deletion_padding(steps):
    # Multiply by the second derivative at weight 10 for deletion only.
    return (150, 2) if 10 in steps else (0, 0)


def certify(c, profiles=PROFILES, *, group=None):
    i = c.index
    A, l, one, two, steps = profiles[i]
    # When the product degree is known, distinct auxiliary caps can
    # certify the two groups. Both results are needed in that case.
    assert group in (None, 1, 2)
    dv, dw = deletion_padding(steps)
    m4, W4, v4, _, b = c.primary
    primary = (m4, W4, v4, l, b)
    m, W, v, cap = c.aux
    k, D = c.k, c.D
    assert 6 <= k < A < N and 4 <= l <= m4 and l**3 <= 108 * (l - 3) ** 2
    assert b >= 10 and 2 * v4 // l >= 2 and 10 * (v4 // l) + b * (W4 // l) >= 10 + 4 * b
    assert (
        max(l * (10 * v4 + b * W4), 2 * (W + dw) + v + dv + 1, 2 * W4 + v4 + 1, N)
        < mp.tq.base.BLS
    )
    assert v4 // l <= 150 and 150 * A + 300 * k * N < N**2 * A
    assert N**2 - 9 >= N * (A - D)
    contact = m4 * A - c.L - (l - 1) * (A - D)
    assert contact >= 0
    T = min(v, m * A // D)
    assert D * T <= m * A
    c.board.v = T
    z, p, u = c.moments(T)
    surplus = m * A * z - D * p + u - N * c.board.r
    tests = []
    for d, w, q, name, gap, excess in cases(i, D, profiles):
        if group is not None and q != group:
            continue
        assert gap >= 0
        loss = ci.fi.hm.loss(c.board, A, D, d, w, q, gap, shift=W, degree_excess=excess)
        tests.append(
            {
                "cut": [d, w, q, name],
                "gap": gap,
                "excess": excess,
                "loss": loss,
                "margin": surplus - loss,
            }
        )
    worst = min(tests, key=lambda row: row["margin"])
    assert worst["margin"] > 0
    total, active, extras = ci.coupled_charge(
        c.den,
        A,
        primary,
        (m, W + dw, T + dv, cap),
        one,
        two,
        linear_bound=direct_chart if i == 0 else ci.linear,
    )
    allowance = (1 + W4 // l) * N**2
    ceiling = ceil(total) + allowance
    assert ceiling < mp.tq.base.BLS
    return {
        "rate": c.den,
        "A": A,
        "first_failure_at_least": N - A + 1,
        "primary": primary,
        "primary_L": c.L,
        "primary_contact_margin": contact,
        "source_support": (m, W, T, cap),
        "primary_rank": c.first.audit,
        "auxiliary_rank": c.board.audit,
        "jet_count": z,
        "degree_moment": p,
        "weight_moment": u,
        "one": one,
        "two": two,
        "source_surplus": surplus,
        "cuts": tests,
        "critical_cut": worst,
        "active_charge": [*active[:3], str(active[3])],
        "extras": extras + allowance,
        "total_charge_ceiling": ceiling,
        "budget": mp.tq.base.BLS,
    }


if __name__ == "__main__":
    with mp.compile_counter() as exe:
        for index in range(len(PROFILES)):
            print(json.dumps(certify(mp.Certificate(index, exe))), flush=True)
