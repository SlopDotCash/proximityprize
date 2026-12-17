"""Reproduce the two clipped terminal-product certificates as JSON lines.

Run python3 -B clipped_terminal.py with assertions enabled. The clipped
counts feed the terminal-caps degree alternatives and deletion charges.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: clipped_terminal.py")


import json
from fractions import Fraction
from math import ceil

if __package__:
    from . import clipped_rank as cr
    from . import terminal_caps as tc
else:
    import clipped_rank as cr
    import terminal_caps as tc

N, BUDGET = tc.N, tc.BUDGET
AGREEMENTS = (723904425, 475526461)
PRIMARY_TILTS = ((3, 2, 10985), (1, 4, 11152))
# Each support is m, W, v, c. The tilt is alpha, beta, C.
AUXILIARIES = (
    {
        "linear": ((32000, 23168, 43136, 4272), (3, 2, 151072)),
        "isolated": ((120000, 86880, 161760, 16020), (3, 2, 566520)),
        "higher": ((4000, 2896, 5392, 378), (3, 2, 18884)),
    },
    {
        "linear": ((130000, 126100, 230230, 21970), (1, 4, 629200)),
        "compact": ((32000, 31040, 56672, 5408), (1, 4, 154880)),
        "higher": ((34000, 32606, 60214, 4165), (1, 4, 164612)),
        "light": ((1000, 970, 1768, 141), (1, 4, 4857)),
    },
)
SUPPORTS = tuple(
    {key: support for key, (support, _) in group.items()} for group in AUXILIARIES
)


def audit(board, tilt):
    z, p, u, rank = cr.counts(board, (tilt,))
    assert z > 1 and 0 <= p <= board.v * z and 0 <= u <= board.W * z
    return {
        "support": (board.m, board.W, board.v, board.c),
        "tilt": tilt,
        "jets": z,
        "moment": p,
        "weight_moment": u,
        "rank": rank,
    }


def primary(index, A, k):
    m, W, v, b = tc.PRIMARY[index]
    ell = tc.PROFILES[index][1]
    D = k - 1
    assert 6 <= k < A < N and 0 < A - D < N // 4
    assert 4 <= ell <= m and ell**3 <= 54 * (ell - 3) ** 2
    assert b >= 10 and 2 * v // ell >= 2
    assert 10 * (v // ell) + b * (W // ell) >= 10 + 4 * b
    assert max(ell * (10 * v + b * W), v + 2 * W + 1, m, N) < BUDGET
    assert k * (v // ell + 1) < BUDGET and v // ell <= 150
    assert 150 * A + 300 * k * N < N**2 * A and N**2 - 9 >= N * (A - D)
    data = audit(cr.tq.Board(m, W, v, W // 4), PRIMARY_TILTS[index])
    L = m * A - (ell - 1) * (A - D)
    margin = L * (data["jets"] - 1) - D * data["moment"] - N * data["rank"]
    assert L > D * v and margin > 0
    return dict(data, ell=ell, b=b, L=L, margin=margin, width=L - D * v)


def cases(index, D, A):
    yield from tc.cases(index, D, A)
    if index == 1:
        # For q=1 and w>=11 the inequality w<=3d+1 forces d>=4.
        for d, w in ((29, 4), (4, 11)):
            yield "compact", d, w, 1, "ordinary", A - D + 4, 0


def auxiliary(index, key, A, D):
    support, tilt = AUXILIARIES[index][key]
    m, W, v, _ = support
    assert D * v <= m * (A - 1) and max(v + 2 * W + 1, m) < BUDGET
    board = cr.Capped(*support, tilt)
    data = audit(board, tilt)
    z = data["jets"]
    surplus = m * A * z - D * data["moment"] + data["weight_moment"] - N * data["rank"]

    def cuts(a, only=None):
        for group, d, w, q, name, gap, excess in cases(index, D, a):
            cut = (d, w, q, name)
            if group != key or (only is not None and only != cut):
                continue
            assert 0 <= gap < D and excess >= 0
            loss = board.loss(a, D, d, w, q, gap, excess)
            margin = surplus - (A - a) * m * z - loss
            yield {
                "cut": cut,
                "gap": gap,
                "excess": excess,
                "loss": loss,
                "margin": margin,
            }

    tests = list(cuts(A))
    assert tests and all(row["margin"] > 0 for row in tests)
    worst = min(tests, key=lambda row: row["margin"])
    # One failed test suffices as a control, so only replay the tightest cut.
    (previous,) = cuts(A - 1, worst["cut"])
    return dict(data, surplus=surplus, cuts=tests, previous=previous)


def terminal_charges(index, A, k):
    if index == 0:
        return tc.charges(index, A, k, supports=SUPPORTS)
    # For q=1 only the very last deletion can use the large linear support.
    # The higher support dominates compact in both deletion degrees.
    caps = SUPPORTS[index]
    assert all(caps["higher"][j] >= caps["compact"][j] for j in (1, 2))
    ordinary = {key: caps[key] for key in ("higher", "light")}
    ordinary["linear"] = caps["higher"]
    charges = tc.charges(index, A, k, supports=(SUPPORTS[0], ordinary))
    _, W, v, _ = caps["linear"]
    last = tc.ci.deletion(28, 10, v, W)
    empty = charges["empty"] + ceil(last * Fraction(k * N, A) ** 3)
    assert empty < charges["active"]["ceiling"]
    charges["ordinary_empty"] = charges["empty"]
    charges["empty"] = empty
    charges["last_deletion"] = str(last)
    return charges


def certify(index):
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    A = AGREEMENTS[index]
    den = 2 ** (index + 1)
    extra = {"compact"} if index == 1 else set()
    assert N % den == 0 and SUPPORTS[index].keys() == tc.SUPPORTS[index].keys() | extra
    k = N // den
    first = primary(index, A, k)
    charges = terminal_charges(index, A, k)
    assert charges["cells"] == (70, 115)[index] and charges["slack"] > 0
    sources = {key: auxiliary(index, key, A, k - 1) for key in SUPPORTS[index]}
    assert sum(len(src["cuts"]) for src in sources.values()) == (9, 22)[index]
    assert any(src["previous"]["margin"] <= 0 for src in sources.values())
    return {
        "rate": den,
        "A": A,
        "first_failure_at_least": N - A + 1,
        "gain": tc.PROFILES[index][0] - A,
        "primary": first,
        "sources": sources,
        "budget": BUDGET,
        "charges": charges,
    }


if __name__ == "__main__":
    for index in range(len(AGREEMENTS)):
        print(json.dumps(certify(index)), flush=True)
