"""Weight-eight and weight-ten linear terminals after primary_w_half."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: linear_w_half.py")


from unittest.mock import patch

if __package__:
    from . import nine_moment_half as nine
    from . import primary_w_half as primary
    from . import seventeen_linear
else:
    import nine_moment_half as nine
    import primary_w_half as primary
    import seventeen_linear

A, D = primary.A, primary.D
sh, wc = nine.sh, nine.wc


def profile(d, w, mu):
    if (d, w) == (10, 10):
        return (5008000, 3100000, 570000, 23975000), 8, 640
    return nine.profile(d, w, 1, mu)


def signed():
    """Enumerate the full grade range, including grades excluded by W."""
    rows = (
        (18, 8, 723080000, 38146),
        (19, 8, 723120000, 91401),
        (20, 8, 723080000, 200322),
        (8, 10, 723120000, 285684),
        (9, 10, 723080000, 228923),
        (10, 10, A, 60653),
    )
    counter = sh.prices.cached_counter()
    grades = contacts = 0
    with (
        patch.object(sh.h.tc, "count", counter),
        patch.object(sh.triangular_profiles, "count", counter),
        wc.parameters(A),
    ):
        for d, w, reference, expected in rows:
            results = []
            with patch.multiple(sh, A=reference, G=reference - D + 4):
                for mu in range(3 * d, min(5 * d, 3 * d + 2 * w) + 1):
                    spec = profile(d, w, mu)
                    with patch.object(sh, "profile", return_value=spec):
                        floor, grade, g, alpha, b = sh.compare(d, w, 1, mu)
                    (m, W, c, C), j, scale = spec
                    v = 6800000 // scale
                    assert grade == mu and b == m // scale + j * alpha
                    wc.support((b, W // scale, v, c // scale, C // scale))
                    assert v <= primary.SECTION[0] and W // scale <= primary.SECTION[1]
                    results.append((floor + A - reference, mu, g, alpha, b))
                    grades += 1
                    contacts += d + w + 1
            print("linear", d, w, min(results), flush=True)
            assert min(results)[0] == expected > 0
    print("signed grades, contacts", grades, contacts)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert A == 723060000
    assert [(primary.LOW[1, w], primary.TOP[1, w]) for w in (8, 10)] == [
        (17, 20),
        (8, 10),
    ]
    assert primary.DISCARDED + seventeen_linear.verify(A) < primary.B
    signed()


if __name__ == "__main__":
    verify()
