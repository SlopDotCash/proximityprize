"""Two controls for missing triples. Run from the repository root with Python 3.

The first checks actual error sets, not guessed incidence rows. The second
checks an existence proof for an abstract family at production size. It
never infers an MCA witness from the combinatorics.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations

from probe_cubic_apolar_witness import E, K, L, N, P, evaluate, vanisher


def require(ok, message):
    if not ok:
        raise ValueError(message)


def derivative_at(coefficients, point):
    return evaluate([j * a for j, a in enumerate(coefficients)][1:], point)


def product(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] = (out[i + j] + a * b) % P
    return out


def check_power_example():
    """Reconstruct the active errors and reverse trace on the 64-point example."""
    g = 5
    core = {pow(g, i + 4 * j, P) for i in range(3) for j in range(18)}
    domain = sorted(core | set(sorted(set(range(P)) - core)[:N - len(core)]))
    v = vanisher(domain)
    row0, row1 = v[E:], [(-a) % P for a in v[E + 3:]]
    challenges = sorted({pow(x, 3, P) for x in core})
    errors = {}
    for t in challenges:
        zeros = {x for x in core if pow(x, E + 3, P) == pow(t, L, P)
                 and pow(x, 3, P) != t}
        q = vanisher(set(domain) - zeros)
        message = [(-pow(t, L, P) * c) % P for c in q[E + 3:]]
        require(len(message) <= K, "message degree")
        errors[t] = {x for x in domain if
                     (evaluate(row0, x) + t * evaluate(row1, x) - evaluate(message, x)) % P}
        require(errors[t] == zeros and len(zeros) == E, "mixed word")
        require(K < len(row1) <= N - E, "nonjointness by degree")
    groups = Counter(frozenset(t for t in challenges if x in errors[t]) for x in core)
    require(len(groups) == 3 * L and set(groups.values()) == {3}, "triples")
    for a, b in combinations(challenges, 2):
        r = E - len(errors[a] & errors[b])
        require(r == (3 if pow(a, L, P) == pow(b, L, P) else E), "blocks")

    # On this example H_x = x^3 (mu_L minus 1). The functional taking
    # moments [j = l-1] - x^3 [j = l] annihilates its locator through
    # shift l-1. Evaluate the actual Lagrange weights at every site.
    ell = L - 1
    active, labels = vanisher(core), vanisher(challenges)
    require(active == [v for a in labels[:-1] for v in (a, 0, 0)] + [1], "cube identity")
    edges = 0
    for x in core:
        hx = {t for t in challenges if x in errors[t]}
        require(len(hx) == ell, "reverse degree")
        h = vanisher(hx)
        kp = derivative_at(active, x)
        weights = {}
        for t in hx:
            b = vanisher(hx - {t})
            weights[t] = pow(evaluate(b, t), -1, P)
            ft, fx = derivative_at(h, t), derivative_at(vanisher(errors[t]), x)
            sp = derivative_at(labels, t)
            require((sp * fx + kp * ft) % P == 0, "implicit derivative (5)")
            # Apply the trace to h times the Lagrange test for t, giving
            # c[l-1] - X^3 c[l] = beta (X^3 - x^3) as a polynomial.
            c = product(h, [(weights[t] * a) % P for a in b])
            beta = -c[ell] % P
            require(beta != 0 and (c[ell - 1] + beta * x**3) % P == 0, "trace cubic")
            require((weights[t]**2 * 3 * x**2 * sp * beta * ft**2 - kp) % P == 0,
                    "squared weights (6)")
            edges += 1
        for j in range(2 * ell):
            got = sum(w * pow(t, j, P) for t, w in weights.items()) % P
            want = (int(j == ell - 1) - x**3 * int(j == ell)) % P
            require(got == want, f"reverse moment at {(x, j)}")
    print(f"F_{P} control: {len(challenges)} mixed words, {len(core)} sites, "
          f"{len(groups)} triples, {2 * ell * len(core)} reverse moments, "
          f"{edges} derivative and weight tests")


def check_design_bound():
    """Verify the inequalities in the bounded-differences countermodel."""
    n = 2**30
    e = n // 4 - 1
    ell = e // 3
    m = 3 * (ell + 1)
    require(3 * ell == e and 3 * m <= n, "production parameters")
    # output length in multiples of m, number of shifts, desired open interval
    rows = [(3, 2, Fraction(3 * e, 2), 2 * e),
            (3, 3, 2 * e + 3, 3 * m + 1),
            (1, 2, ell, m + 1),
            (1, 4, 2 * ell, m + 1)]
    for length, shifts, low, high in rows:
        mean = length * m * (1 - Fraction(2, 3)**shifts)
        d = Fraction(m, 12)
        require(low < mean - d and mean + d < high, "union targets")
        # At most 3m independent bits. Changing one affects at most four outputs.
        exponent = 2 * d**2 / (3 * m * 4**2)
        require(exponent == Fraction(m, 3456), "tail exponent")
    # The chance of the prescribed three cardinalities is >= (2(m+1))^-3.
    events = m**2 + m**3 + (3 * m)**2 + (3 * m)**4
    require(2 * events * (2 * (m + 1))**3 < 2 ** (m // 3456), "union bound")
    print(f"Abstract design: M={m}, ell={ell}, tail exponent > {m // 3456}, "
          "all union bounds pass")


if __name__ == "__main__":
    check_power_example()
    check_design_bound()
