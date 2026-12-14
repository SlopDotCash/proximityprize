"""Exact row identities and discriminant inequalities for the cubic variation.

Every multiplier in DUALS is an integer. Each row starts with the partition
of nine indexing the multiplicity class of the cubic variation.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: cubic_discriminant.py")


from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

DUALS = (
    (
        (1, 1, 1, 1, 1, 1, 1, 1, 1),
        (4365800, 107850514, 0, 840089, 3441421, 28928516, 0, -50137036),
    ),
    (
        (1, 1, 1, 1, 1, 1, 1, 2),
        (
            2470159,
            70737685,
            0,
            21630459,
            858740,
            372397,
            4389927,
            13666691,
            1972919,
            -17749898,
        ),
    ),
    (
        (1, 1, 1, 1, 1, 1, 3),
        (
            10278686,
            118522152,
            0,
            48421723,
            1694664,
            0,
            7933167,
            32119255,
            9624030,
            -105507086,
        ),
    ),
    (
        (1, 1, 1, 1, 1, 2, 2),
        (
            14806534,
            127615826,
            0,
            3588335,
            940073,
            1739554,
            7254065,
            6514202,
            28036142,
            10739481,
            -86160718,
        ),
    ),
    (
        (1, 1, 1, 1, 1, 4),
        (
            40215941,
            362951022,
            0,
            160371803,
            5469100,
            0,
            33752798,
            120371803,
            71432482,
            -533807352,
        ),
    ),
    (
        (1, 1, 1, 1, 2, 3),
        (
            148794554,
            718034577,
            0,
            31897864,
            53147946,
            1748425,
            2627404,
            0,
            58955986,
            79897979,
            145747320,
            205955360,
            -1000000000,
        ),
    ),
    (
        (1, 1, 1, 1, 5),
        (
            48142182,
            567023584,
            0,
            371456714,
            13072391,
            0,
            74491387,
            202353217,
            165749438,
            -1000000000,
        ),
    ),
    (
        (1, 1, 1, 2, 2, 2),
        (
            30756591,
            225215886,
            0,
            0,
            4652533,
            0,
            7754222,
            16364356,
            46721681,
            35356252,
            -222051843,
        ),
    ),
    (
        (1, 1, 1, 2, 4),
        (
            141621101,
            604168808,
            0,
            104921970,
            144626188,
            2500000,
            4936473,
            0,
            0,
            97291952,
            104626188,
            230583329,
            -1000000000,
        ),
    ),
    (
        (1, 1, 1, 3, 3),
        (
            152255000,
            610347773,
            0,
            119125956,
            2538491,
            0,
            2538491,
            96520162,
            98968393,
            227160623,
            -1000000000,
        ),
    ),
    (
        (1, 1, 1, 6),
        (
            53457738,
            441789891,
            0,
            414475376,
            5000000,
            0,
            185276994,
            20458634,
            337708944,
            -1000000000,
        ),
    ),
    (
        (1, 1, 2, 2, 3),
        (
            115078631,
            702094778,
            0,
            0,
            110051201,
            24433661,
            0,
            0,
            36556156,
            12311167,
            75423478,
            197766243,
            173689439,
            -1000000000,
        ),
    ),
    (
        (1, 1, 2, 5),
        (
            28889624,
            472136198,
            0,
            20769707,
            390514148,
            10000000,
            65642206,
            0,
            22818102,
            99230015,
            247604441,
            198301982,
            -1000000000,
        ),
    ),
    (
        (1, 1, 3, 4),
        (
            153737328,
            599098639,
            0,
            122431223,
            132431223,
            5107441,
            0,
            0,
            0,
            97258963,
            92431223,
            228165316,
            -1000000000,
        ),
    ),
    ((1, 1, 7), (0, 0, 0, 760000000, 0, 0, 350000000, 0, 340000000, -1000000000)),
    (
        (1, 2, 2, 2, 2),
        (
            123766305,
            790098318,
            0,
            0,
            16862673,
            10117604,
            67568297,
            269384031,
            106003923,
            -1000000000,
        ),
    ),
    (
        (1, 2, 2, 4),
        (
            34591761,
            459628569,
            10000000,
            0,
            352648898,
            0,
            25963395,
            75722459,
            0,
            141444917,
            352126408,
            113039351,
            -1000000000,
        ),
    ),
    (
        (1, 2, 3, 3),
        (
            57038156,
            568303331,
            0,
            16998284,
            121325904,
            0,
            47642609,
            44660604,
            4335829,
            117015556,
            354846605,
            86014299,
            -1000000000,
        ),
    ),
    (
        (1, 2, 6),
        (
            6854430,
            249138898,
            0,
            111686408,
            487968112,
            8240966,
            1759034,
            67212389,
            177139763,
            288480645,
            210902465,
            -1000000000,
        ),
    ),
    (
        (1, 3, 5),
        (
            7915339,
            378009249,
            0,
            128040160,
            469508278,
            120629397,
            1513186,
            0,
            116526974,
            422095561,
            58996503,
            -1000000000,
        ),
    ),
    (
        (1, 4, 4),
        (
            823087,
            14807106,
            10000000,
            434892633,
            0,
            4046075,
            206492391,
            410889523,
            197235713,
            -1000000000,
        ),
    ),
    ((1, 8), (0, 0, 10000000, 842500000, 0, 257500000, 0, 247500000, -1000000000)),
    (
        (2, 2, 2, 3),
        (
            105314598,
            702160067,
            0,
            151893854,
            21608953,
            0,
            76435810,
            268371300,
            135738331,
            -1000000000,
        ),
    ),
    (
        (2, 2, 5),
        (
            10165172,
            445738463,
            0,
            429410164,
            74895401,
            0,
            139790801,
            379410164,
            136554146,
            -1000000000,
        ),
    ),
    (
        (2, 3, 4),
        (
            16001161,
            323526933,
            20000000,
            30000000,
            380235953,
            165117976,
            0,
            0,
            175117976,
            340235953,
            185628037,
            -1000000000,
        ),
    ),
    (
        (2, 7),
        (0, 0, 220000000, 680000000, 0, 210000000, 200000000, 200000000, -1000000000),
    ),
    (
        (3, 3, 3),
        (0, 49471282, 257626212, 5002387, 257635760, 260198738, 250053939, -1000000000),
    ),
    (
        (3, 6),
        (
            6972146,
            240564458,
            124152856,
            485771933,
            74192875,
            178345732,
            291711132,
            210608438,
            -1000000000,
        ),
    ),
    (
        (4, 5),
        (0, 0, 446000000, 456000000, 0, 208000000, 406000000, 198000000, -1000000000),
    ),
    ((9,), (0, 0, 904000000, 206000000, 0, 196000000, -1000000000)),
)


def local_identity(g, t, s):
    """Extract the coefficient of T^s Y^t from rows below order g."""
    D = t + 3
    cols = []
    for a, b, c, h in product(range(9), range(5), range(3), range(3)):
        x = a + 2 * b + 3 * c + 4 * h - 8 + s
        r = D - a - b - c - h
        if x < 0 or x > s or r < 0:
            continue
        col = {}
        for A, B, C, H in product(
            range(a + 1), range(b + 1), range(c + 1), range(h + 1)
        ):
            e = r + x + A + B + C + H
            if e >= g:
                continue
            k = (e, r + a - A, A + b - B, B + c - C, C + h - H, H)
            col[k] = col.get(k, 0) + comb(a, A) * comb(b, B) * comb(c, C) * comb(h, H)
        cols.append(
            ((t + 1 if h == 2 else 1) if x == s and a + b + c + h <= 3 else 0, col)
        )
    rows = sorted({k for _, C in cols for k in C}, key=lambda k: -k[-2])
    basis = {}
    for k in rows:
        line = [Fraction(C.get(k, 0)) for _, C in cols]
        com = {k: Fraction(1)}
        for i, u in enumerate(line):
            if not u:
                continue
            if i not in basis:
                basis[i] = ([x / u for x in line], {j: v / u for j, v in com.items()})
                break
            other, coef = basis[i]
            line[:] = [x - u * y for x, y in zip(line, other)]
            for j, v in coef.items():
                com[j] = com.get(j, 0) - u * v
    flag = [Fraction(int(b)) for b, _ in cols]
    com = {}
    for i, u in enumerate(flag):
        if not u:
            continue
        other, coef = basis[i]
        flag[:] = [x - u * y for x, y in zip(flag, other)]
        for j, v in coef.items():
            com[j] = com.get(j, 0) + u * v
    assert not any(flag)
    assert all(v.denominator < 10**10 for v in com.values())
    for z, C in cols:
        assert sum(com.get(k, 0) * value for k, value in C.items()) == z
    return com


def parts(n, k=1):
    if n == 0:
        yield ()
    for i in range(k, n + 1):
        for p in parts(n - i, i):
            yield (i,) + p


def verify(E=2**29 - 1, U=1000000):
    lo, hi = 723300000, 723342000
    assert E == 2**29 - 1 and U == 1000000
    for t in range(4):
        local_identity(5, t, 3 - t)
    for t in range(7, 10):
        local_identity(t + 4, t, 1)
    D = 2**29 - 1
    n = 2**30
    M = 10**7
    data = [(x, list(y)) for x, y in DUALS]
    assert [tuple(p) for p, _ in data] == list(parts(9))
    assert E == D and n**2 - 10 >= n * (hi - D) and n**2 - 19 >= hi - D
    margins = []
    for part, dual in data:
        dual[0] += 500
        dual[-4] += 500
        assert min(dual[:-1]) >= 0
        L, d = zip(*Counter(part).items())
        v = len(d)
        pairs = [(i, j) for i in range(v) for j in range(i, v) if i != j or d[i] > 1]
        extra = [z for z in dual[2 : 2 + v]]
        for (i, j), w in zip(pairs, dual[2 + v : -4]):
            extra[i] += (d[j] - int(i == j)) * w
            extra[j] += (d[i] - int(i == j)) * w
        for z, lam in zip(extra, L):
            assert z <= (dual[-4] + M) * lam
        for x in product(
            *[
                [(a, b) for a in range(w + 1) for b in range(min(w - a, a) + 1)]
                for w in d
            ]
        ):
            a, b = zip(*x)
            m = sum(i * j for i, j in zip(a, L))
            r = m + sum(i * j for i, j in zip(b, L))
            pair = [a[i] * a[j] + b[i] * b[j] - int(i == j) * a[i] for i, j in pairs]
            c = dual[0] + sum(z * w for z, w in zip(pair, dual[2 + v : -4]))
            l = dual[-1] + sum(z * w for z, w in zip(a, dual[2 : 2 + v]))
            q = dual[1]
            for h in range(13):
                if m + h < 4:
                    continue
                mx = min(m + h + 2 + int(m + h >= 8), r + 1 + 2 * h)
                if h == 0:
                    mx = min(mx, 10)
                for g in range(5, mx + 1):
                    const = (
                        c + h * (M + dual[-4]) + (dual[-3] + dual[-2]) * int(g >= 11)
                    )
                    lin = (
                        l
                        - M * g
                        + dual[-3] * (int(g < 10) - int(g >= 11))
                        + dual[-2] * (int(g < 11) - int(g >= 11))
                    )
                    assert const >= 0 and const + lin + q >= 0, (part, g, h, a, b)
                    if -2 * q < lin < 0:
                        assert 4 * q * const >= lin * lin, (part, g, h, a, b)
        bounds = (
            [n, D + 1]
            + [w * D for w in d]
            + [d[i] * (d[j] - int(i == j)) * D for i, j in pairs]
            + [
                E,
                hi - D + 4 + U,
                2 * hi - 2 * D + 4 + U,
                hi if dual[-1] >= 0 else lo - U,
            ]
        )
        assert len(bounds) == len(dual)
        upper = sum(b * w for b, w in zip(bounds, dual))
        lower = M * (11 * D + lo - 4 - 5 * U)
        margins.append(((lower - upper) // M, tuple(part)))
    assert len(margins) == 30
    assert min(margins)[0] == 11817779
    return min(margins)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("smallest certified spare", verify())
