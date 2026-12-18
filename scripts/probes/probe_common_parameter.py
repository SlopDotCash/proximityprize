"""Exact checks for common-parameter-constraint.md (no numerical sampling)."""

from argparse import Action, ArgumentParser
from math import comb

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS // 2**128
LIMIT = 186
DIAGONAL_MAX = 117107133475547295360224921604486452440
DESCENT_MAX = 136878467698691643927535622654594554800


def diagonal(d, e):
    """The a=1,b=2 bound; d must be positive."""
    return sum(comb(d + j - 1, j) * (e - 2 * j + 1) for j in range(e // 2 + 1))


def descent(d, e):
    """The a>=2,b=1 bound after rational-pencil descent."""
    q = d // 2
    return comb(q + e + 1, q + 1)


def independent_table(size):
    """Coefficient convolution for (1-z)^(-2)(1-z^2)^(-d)."""
    rows = [list(range(1, size + 2))]
    for _ in range(size):
        row = rows[-1].copy()
        for e in range(2, size + 1):
            row[e] += row[e - 2]
        rows.append(row)
    return rows


def check_pencils():
    """Exact Q-matrices for nonpolynomial pencils; checks the block orientation.

    These examples test the verifier and the written basis formula. The general
    independence assertion is proved in Lean, not inferred from these examples.
    """
    import sympy as sp

    t = sp.Symbol("t")
    checked = 0
    for a in range(2, 7):
        A = t**a + 1
        for B in (sp.Integer(1), t, t ** (a - 1) + 2):
            assert sp.gcd(A, B) == 1
            for q in range(1, 5):
                polys = [sp.Poly(t**j * A**l * B ** (q - l), t)
                         for l in range(q + 1) for j in range(a)]
                size = a * (q + 1)
                matrix = sp.Matrix([[p.nth(i) for p in polys] for i in range(size)])
                assert matrix.det(method="domain-ge") != 0
                # Recover an arbitrary highest-degree numerator exactly.
                rhs = sp.zeros(size, 1)
                rhs[size - 1] = 1
                coeffs = matrix.inv() * rhs
                assert matrix * coeffs == rhs
                checked += 1
    return checked


class _SingleFlagAction(Action):
    """Store ``True``, refusing a repeated flag.

    Plain ``store_true`` silently accepts the flag twice, so a
    duplicated flag in a scripted invocation is indistinguishable
    from a single deliberate one. The flag names one switch, so a
    second spelling is ambiguous, not an override.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(
            option_strings=option_strings, dest=dest, nargs=0,
            const=True, default=default, required=required, help=help,
        )

    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, "_seen_single_flags", None) is None:
            namespace._seen_single_flags = set()
        if self.dest in namespace._seen_single_flags:
            parser.error(f"argument {option_string}: may only be given once")
        namespace._seen_single_flags.add(self.dest)
        setattr(namespace, self.dest, True)


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--pencils", action=_SingleFlagAction, help="also check 60 exact rational-pencil matrices")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    assert BUDGET == 154095187621958656428822154526901524485
    rows = independent_table(LIMIT + 1)
    checks = 0
    for d in range(1, LIMIT + 2):
        for e in range(LIMIT + 2 - d):
            assert diagonal(d, e) == rows[d][e]
            assert descent(d, e) == comb(d // 2 + e + 1, e)
            if d + e <= LIMIT:
                assert diagonal(d, e) <= DIAGONAL_MAX < BUDGET
                assert descent(d, e) <= DESCENT_MAX < BUDGET
            checks += 1
    diag = max((diagonal(d, LIMIT - d), d) for d in range(1, LIMIT + 1))
    desc = max((descent(d, LIMIT - d), d) for d in range(1, LIMIT + 1))
    assert diag == (DIAGONAL_MAX, 82)
    assert desc == (DESCENT_MAX, 102)
    # Sharp for this pair of envelopes, not a counterexample list.
    assert diagonal(83, 104) == 189214352407014919546887478375468943400 > BUDGET
    assert descent(102, 85) == 220615883232008884918498591807993576560 > BUDGET
    assert LIMIT + 1 - (133 - 1) == 55
    print("checked degree pairs", checks)
    print("diagonal maximum", diag, "descent maximum", desc)
    print("margin", BUDGET - DESCENT_MAX)
    print("degree sum 187: both envelopes can exceed budget")
    if args.pencils:
        print("exact rational-pencil matrices", check_pencils())


if __name__ == "__main__":
    main()
