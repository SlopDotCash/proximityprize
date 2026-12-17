"""Clipped quotient bounds using the product's additive degree.

Run python3 -B graded_tilt.py for two self-contained JSON certificates.
The ranks use the original clipped supports. Only the quotient step sees
the stronger graded bound. See graded-tilt.md for the coefficient split.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: graded_tilt.py")


import json
from copy import copy
from fractions import Fraction
from itertools import product
from math import ceil

if __package__:
    from . import clipped_terminal as ct
else:
    import clipped_terminal as ct

N, BUDGET = ct.N, ct.BUDGET
AGREEMENTS = (723894786, 475526093)


class Graded(ct.cr.Capped):
    """Use C-i*mu instead of C-i*alpha*d on one quotient chain."""

    def graded_loss(self, A, D, d, w, q, gap, excess, mu):
        assert mu >= self.tilt[0] * d
        chain = copy(self)
        chain.degree, chain.mu = d, mu
        return chain.loss(A, D, d, w, q, gap, excess)

    def clipped_count(self, t, W, c, removed):
        alpha, beta, cap = self.tilt
        step, rem = divmod(removed, self.degree)
        assert rem == 0
        cap -= step * self.mu
        if cap < 0 or t < 0:
            return 0
        if alpha:
            t = min(t, cap // alpha)
        # Share the immutable progression tables, without changing the tilt
        # of the board that supplied the initial rank.
        view = copy(self)
        view.tilt = (alpha, beta, cap)
        return ct.cr.Capped.clipped_count(view, t, W, c, 0)


def check_losses():
    """Independent jet enumeration, including truncation and empty layers."""
    for alpha, beta in ((3, 2), (1, 4)):
        for cap in (alpha * 6, (alpha + beta) * 6):
            board = Graded(4, 11, 6, 2, (alpha, beta, cap))
            for d, w, q, gap, excess in (
                (1, 4, 1, 3, 0),
                (2, 7, 1, 7, 2),
                (2, 8, 2, 1, 4),
            ):
                for mu in (alpha * d, alpha * d + beta, alpha * d + 2 * beta, cap + 1):
                    total = 0
                    for i in range(1, 1 + min(6 // d, 11 // w, 2 // q)):
                        for t in range(7 - i * d):
                            u = 4 * 8 + 11 - i * (5 * d + excess + gap) - 5 * t
                            for a in product(range(t + 1), repeat=4):
                                if sum(a) > t or a[3] + i * q > 2:
                                    continue
                                if sum(j * y for j, y in enumerate(a, 1)) + i * w > 11:
                                    continue
                                if alpha * t + beta * sum(a) + i * mu <= cap:
                                    total += max(0, u + gap) - max(0, u)
                    assert board.graded_loss(8, 5, d, w, q, gap, excess, mu) == total


def changed_cases(index, D, A):
    if index == 0:
        for key, *cut in ct.cases(index, D, A):
            if key == "isolated":
                assert cut[:3] == [11, 7, 1]
                yield *cut, 37
        return

    # Insert the three new thresholds without changing the shared profiles.
    profiles = list(ct.tc.PROFILES)
    _, ell, one, two, steps = profiles[index]
    steps = {**steps, 8: (200, 1600, 12000, *steps[8])}
    profiles[index] = (A, ell, one, two, steps)
    for d, w, q, name, gap, excess in ct.tc.sc.cases(index, D, profiles):
        if q == 2 and w < 12:
            mu = 20 if (d, w) == (12, 8) else d
            yield d, w, q, name, gap, excess, mu


def changed_source(index, key, A, D):
    support, tilt = ct.AUXILIARIES[index][key]
    m, W, v, _ = support
    assert tilt[:2] == ((3, 2), (1, 4))[index]
    assert D * v <= m * (A - 1) and max(v + 2 * W + 1, m) < BUDGET
    board = Graded(*support, tilt)
    data = ct.audit(board, tilt)
    z = data["jets"]
    surplus = m * A * z - D * data["moment"] + data["weight_moment"] - N * data["rank"]

    def cuts(a, only=None):
        for d, w, q, name, gap, excess, mu in changed_cases(index, D, a):
            cut = (d, w, q, name)
            if only is not None and cut != only:
                continue
            assert 0 <= gap < D and excess >= 0
            loss = board.graded_loss(a, D, d, w, q, gap, excess, mu)
            margin = surplus - (A - a) * m * z - loss
            yield {
                "cut": cut,
                "gap": gap,
                "excess": excess,
                "mu": mu,
                "loss": loss,
                "margin": margin,
            }

    tests = list(cuts(A))
    worst = min(tests, key=lambda row: row["margin"])
    (previous,) = cuts(A - 1, worst["cut"])
    assert worst["margin"] > 0 and previous["margin"] <= 0
    return dict(data, surplus=surplus, cuts=tests, previous=previous)


def charges(index, A, k):
    result = ct.terminal_charges(index, A, k)
    if index == 1:
        return result
    # For the new direct chart use one copy of the primary outside bound.
    _, W, v, b = ct.tc.PRIMARY[index]
    ell = ct.tc.PROFILES[index][1]
    assert ell**3 <= 54 * (ell - 3) ** 2
    off = Fraction(result["off"]) / 2
    assert ct.tc.cross_order.fourth.cost(2, A, W, v, ell, b, pinned=True)[0] <= off
    _, hW, hv, _ = ct.SUPPORTS[index]["higher"]
    deletion = ct.tc.ci.deletion(v // ell - 11, W // ell - 7, hv, hW)
    volume = ct.tc.ci.fi.volume(3, 11, 7)
    B = Fraction(k * N, A)
    ceiling = ceil(off + result["exceptions"] + deletion * B**3 + volume * B**4)
    assert result["active"]["ceiling"] < ceiling < BUDGET
    result["prior_active"] = result["active"]
    result["active"] = {
        "terminal": (11, 7, 1),
        "off": str(off),
        "deletion": str(deletion),
        "multiplier": str(volume),
        "ceiling": ceiling,
    }
    result["slack"] = BUDGET - ceiling
    result["cells"] += 1
    return result


def certify(index):
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    A = AGREEMENTS[index]
    den = 2 ** (index + 1)
    k = N // den
    assert N % den == 0
    first = ct.primary(index, A, k)
    final = charges(index, A, k)
    assert final["cells"] == (71, 115)[index] and final["slack"] > 0
    sources = {}
    for key in ct.SUPPORTS[index]:
        compute = (
            changed_source if key == ("isolated", "higher")[index] else ct.auxiliary
        )
        sources[key] = compute(index, key, A, k - 1)
    assert sum(len(source["cuts"]) for source in sources.values()) == (9, 25)[index]
    return {
        "rate": den,
        "A": A,
        "first_failure_at_least": N - A + 1,
        "gain": ct.AGREEMENTS[index] - A,
        "primary": first,
        "sources": sources,
        "budget": BUDGET,
        "charges": final,
    }


if __name__ == "__main__":
    check_losses()
    for index in range(len(AGREEMENTS)):
        print(json.dumps(certify(index)), flush=True)
