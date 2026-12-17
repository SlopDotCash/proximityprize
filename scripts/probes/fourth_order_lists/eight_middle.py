"""Regular linear factors of weight eight at 722800000 hits. See eight-middle.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: eight_middle.py")


from unittest.mock import patch

if __package__:
    from . import eight_linear as prior
else:
    import eight_linear as prior

sh, wc = prior.sh, prior.wc
A, D, N = 722800000, prior.D, prior.N
GAMMA = A - D + 4
SPEC = (5035500, 3894300, 771300, 23820100)
CAPS = (3400000, 1947150)


def cost(d):
    """Population ceiling for one regular factor, without root exceptions."""
    assert 21 <= d <= 25
    return prior.prior.charge(d, 8, *CAPS)


def replay():
    """Reprice each grade at the specified reference count and test every contact."""
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D, GAMMA) == (2**30, 2**29 - 1, 185929093)
    assert 6 * A >= N and 10 * (A - D - 1) >= N and D + 1301 < prior.ep.BUDGET
    assert CAPS == (6800000 // 2, SPEC[1] // 2)
    counter = sh.prices.cached_counter()
    grades = contacts = 0
    with (
        patch.object(sh.h.tc, "count", counter),
        patch.object(sh.triangular_profiles, "count", counter),
        wc.parameters(A),
    ):
        for d in range(21, 26):
            reference = prior.A if d == 21 else A
            center = (3 * d + 2) // 4
            results = []
            with (
                patch.multiple(sh, A=reference, G=reference - D + 4),
                patch.object(sh, "profile", return_value=(SPEC, center, 2)),
            ):
                for mu in range(3 * d, 3 * d + 17):
                    value, grade, g, alpha, b = sh.compare(d, 8, 1, mu)
                    assert grade == mu and b == SPEC[0] // 2 + center * alpha
                    wc.support((b, CAPS[1], CAPS[0], SPEC[2] // 2, SPEC[3] // 2))
                    results.append((value + A - reference, mu, g, alpha, b))
                    grades += 1
                    contacts += d + 9
            assert min(results)[0] > 0
            print("degree, minimum, charge", d, min(results), cost(d), flush=True)
    assert (grades, contacts) == (85, 2720)
    maximum = max(cost(d) for d in range(21, 26))
    assert maximum == 215783627440885858516174893062186666
    return maximum


if __name__ == "__main__":
    replay()
