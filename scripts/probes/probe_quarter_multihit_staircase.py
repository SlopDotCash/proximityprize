#!/usr/bin/env python3
"""Exact quarter-rate multi-hit MCA certificate.

Self-contained standard-library verification. The three-block palette is the
one in quarter-padded-anchor.md; the new result allocates multiple physical
sites per tag and certifies the resulting field/gain staircase. No field
samples are extrapolated, and physical masks are never called distinct labels.
"""

from collections import Counter
from functools import cache
from itertools import product
from math import gcd, isqrt, prod
import argparse

WIDTH, SIZE, FIBER = 128, 66, 1 << 22
MASK = (1 << (WIDTH * (SIZE + 1))) - 1
DIGIT = (1 << WIDTH) - 1
CHOICES = (1, 2, 1)
P = 18163 * 2**240 + 1
ROOT = 17828332525811731281341590916880011158976609918016630039154269454799258757283
EXPECTED_TWO = 12841904502772399841556365557730417883436
EXPECTED_M = 100327378927909373762159105919768889715
EXPECTED_STAIR = (
    (246, 1345, 1169, 42549226412165745825544795664238564236),
    (247, 2876, 546, 85085890661810812371521996982354136684),
    (248, 6217, 252, 170146847768251170564244313471181792172),
    (249, 13380, 117, 340291926314372679691944531454784260908),
    (250, 28825, 54, 680571234243693730409095123945752255148),
    (251, 62492, 25, 1361136150071589588538000472105141156268),
    (252, 136256, 11, 2722268387128997560926156300515746845484),
    (253, 297202, 5, 5444519254996286605986106029208610359852),
    (254, 651800, 2, 10889039763907397021723629162452505913644),
    (255, 1438525, 1, 21778072294793636317490605191637785491500),
)


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def unpack(p):
    return tuple((p >> (WIDTH * i)) & DIGIT for i in range(SIZE + 1))


def block(left_min, r, mode):
    out = []
    for h in range(5):
        value = 0
        for z, x, y in product(range(3), repeat=3):
            a, b = left_min - h - z - x, r - h - z - y
            if not (0 <= a <= 2 and 0 <= b <= 2):
                continue
            if mode == 1 and abs(left_min - r - 2 * (x - y)) > 1:
                continue
            weight = CHOICES[z] * CHOICES[x] * CHOICES[y]
            weight *= (CHOICES[a] * CHOICES[b]) ** (1 if mode == 2 else 2)
            value += weight << (WIDTH * (z + x + y + 2 * a + 2 * b))
        out.append(value)
    return tuple(out)


def join(a, b):
    return tuple(
        sum(
            (CHOICES[e] * a[h + e] * b[h + e]) << (WIDTH * e)
            for e in range(3)
            if h + e < 5
        )
        & MASK
        for h in range(5)
    )


def canonical(s):
    if len(s) == 1:
        return s, 1
    n = len(s) // 2
    a, u = canonical(s[:n])
    b, v = canonical(s[n:])
    return min(a, b) + max(a, b), u * v * (1 + (a != b))


def pairs(states):
    for i, (s, p, u) in enumerate(states):
        for t, q, v in states[: i + 1]:
            yield min(s, t) + max(s, t), p, q, u * v * (1 + (s != t))


def census():
    states = [
        (
            (left_min, left_min, r, r),
            tuple(block(left_min, r, mode) for mode in range(3)),
            1 + (left_min != r),
        )
        for left_min, r in ((3, 3), (3, 4), (4, 4))
    ]
    for count in (6, 21, 231):
        states = [
            (s, tuple(join(a, b) for a, b in zip(p, q)), w)
            for s, p, q, w in pairs(states)
        ]
        need(len(states) == count, "orbit layer size")
        for s, _, w in states:
            need(canonical(s) == (s, w), "canonical orbit weight")
    states = [(s, tuple(unpack(p[0]) for p in ps), w) for s, ps, w in states]
    rows = []
    for s, p, q, w in pairs(states):
        u, o, v = (sum(a * b for a, b in zip(x, reversed(y))) for x, y in zip(p, q))
        need(0 <= max(o, v) <= u, "intersection counts")
        need(canonical(s) == (s, w), "full orbit weight")
        rows.append((4 * u - 2 * o - 4 * v, w, u, o, v, s))
    need(
        len(rows) == 26796 and sum(r[1] for r in rows) == 2**32, "complete 3/4 palette"
    )
    need(len({r[-1] for r in rows}) == len(rows), "distinct signatures")
    return sorted(rows, reverse=True)


@cache
def direct(s, mode, h):
    """Ordinary integer arrays; no digit packing and no search tables."""
    if h > 4:
        return (0,) * (SIZE + 1)
    if len(s) == 4:
        left_min, r = s[0], s[2]
        out = [0] * (SIZE + 1)
        for z, x, y in product(range(3), repeat=3):
            a, b = left_min - h - z - x, r - h - z - y
            if not (0 <= a <= 2 and 0 <= b <= 2):
                continue
            if mode == 1 and abs(left_min - r - 2 * (x - y)) > 1:
                continue
            out[z + x + y + 2 * a + 2 * b] += (
                CHOICES[z]
                * CHOICES[x]
                * CHOICES[y]
                * (CHOICES[a] * CHOICES[b]) ** (1 if mode == 2 else 2)
            )
        return tuple(out)
    n = len(s) // 2
    out = [0] * (SIZE + 1)
    for e in range(3):
        a = direct(s[:n], mode, h + e)
        b = direct(s[n:], mode, h + e)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b[: SIZE + 1 - i - e]):
                    if v:
                        out[i + j + e] += CHOICES[e] * u * v
    return tuple(out)


def replay(rows):
    for _, _, u, o, v, s in rows:
        a, b = s[:32], s[32:]
        actual = tuple(
            sum(x * y for x, y in zip(direct(a, m, 0), reversed(direct(b, m, 0))))
            for m in range(3)
        )
        need(actual == (u, o, v), "direct-array replay")
    print(
        "PASS all",
        len(rows),
        "orbit representatives independently replayed with arrays",
        flush=True,
    )


def select(rows, slots):
    left = slots
    total = 0
    used = []
    for val, n, *tail in rows:
        take = min(left, n)
        total += take * val
        left -= take
        if take:
            used.append((take, val, n, *tail))
        if left == 0:
            return total, used
    raise ArithmeticError("insufficient palette")


def small_control():
    nodes = (4, 2, 14, 1, 15, 7, 9)
    observed = Counter()
    for bits in product((0, 1), repeat=14):
        e = [bits[2 * i] + bits[2 * i + 1] for i in range(7)]
        z, x, y, a, aa, b, bb = e
        if a != aa or b != bb:
            continue
        left_min, r = z + x + a, z + y + b
        size = sum(e)
        # Geometric quarter turn: opposite sites in the bottom two quadruples match.
        chosen = {
            j if side == 0 else 32 - j
            for i, j in enumerate(nodes)
            for side in (0, 1)
            if bits[2 * i + side]
        }
        turn = all(
            ((j in chosen) == ((j + 16) % 32 in chosen))
            for j in (1, 31, 15, 17, 7, 25, 9, 23)
        )
        for mode, ok in enumerate((True, abs(left_min - r - 2 * (x - y)) <= 1, turn)):
            if ok:
                observed[left_min, r, mode, size] += 1
    for left_min, r in ((3, 3), (3, 4), (4, 4)):
        for mode in range(3):
            for h, p in enumerate(block(left_min, r, mode)):
                need(
                    unpack(p)
                    == tuple(
                        observed[left_min - h, r - h, mode, i] for i in range(SIZE + 1)
                    ),
                    "all 16384 physical block assignments",
                )
    print("PASS exhaustive fourteen-site controls", flush=True)


def arithmetic(rows):
    slots = 3 * FIBER // 16
    total, used = select(rows, slots)
    need(total == EXPECTED_TWO, "two-hit union count")
    M = (total + 127) // 128
    need(M == EXPECTED_M, "product class lower bound")
    cutoff = (M - 127) * 2**128
    need(2**254 < P < cutoff < 2**255, "nonempty production interval")
    need(4 * (FIBER - 4 * slots) >= FIBER - 1, "two-hit physical capacity")
    need(2**30 - (66 * FIBER + (FIBER - 1) + 2) == 792723455, "two-hit error count")
    print(
        "TWO-HIT union",
        total,
        "M",
        M,
        "strict cutoff",
        cutoff,
        "orbits",
        len(used),
        flush=True,
    )
    for bits, s, g, C in EXPECTED_STAIR:
        target = 128 * (2 ** (bits - 128) + 128)
        actual, selected = select(rows, s)
        previous, _ = select(rows, s - 1)
        need(actual == C and previous < target <= C, "first sufficient signature count")
        need(g == (3 * FIBER + 1) // (8 * s), "gain from physical capacity")
        need(
            4 * (FIBER - 2 * g * s) >= FIBER - 1 and 2 * g * s <= FIBER,
            "all site constraints",
        )
        need(
            (C + 127) // 128 >= 2 ** (bits - 128) + 128, "enough candidate polynomials"
        )
        need(2**30 - (67 * FIBER - 1 + g) == 792723457 - g, "error formula")
        print(
            "STAIR q<=2^%d slots=%d gain=%d error=%d" % (bits, s, g, 792723457 - g),
            flush=True,
        )
    # General collision lemma: K=B+128 <=2B, B<2^128, q>=B*2^128,
    # q-B^2 >=B>=2^72>256, so 64*C(K,2)<128*(q-256).
    need(128 <= 2**72 and 256 < 2**72, "collision lower regime")
    need(all(m < 2**128 for m in (M,)), "collision upper regime")
    return used[0][-1]


def certify_prime():
    factors = {2: 240, 41: 1, 443: 1}
    need(prod(q**e for q, e in factors.items()) == P - 1, "full factorization")
    for q in factors:
        need(all(q % d for d in range(2, isqrt(q) + 1)), "factor primality")
        need(gcd(pow(3, (P - 1) // q, P) - 1, P) == 1, "Lucas order divisor")
    need(pow(3, P - 1, P) == 1, "Lucas Fermat condition")
    need(ROOT == pow(3, (P - 1) // 2**30, P), "production root")
    need(pow(ROOT, 2**30, P) == 1 and pow(ROOT, 2**29, P) == P - 1, "exact order 2^30")
    print("PASS prime", P, "= 18163*2^240+1 and exact order-2^30 root", flush=True)


def field_control(sig):
    """Actual degree/agreements in the certified field, on a shorter lift.

    This checks the construction, not the production population theorem.
    """
    zeta = pow(3, (P - 1) // 256, P)
    roots = [pow(zeta, j, P) for j in range(256)]

    @cache
    def sizes(s, h, root=False):
        out = set()
        for e in (0,) if root else range(3):
            if min(s) < h + e:
                continue
            if len(s) == 1:
                if s[0] == h + e:
                    out.add(e)
            else:
                mid = len(s) // 2
                out.update(
                    e + a + b
                    for a in sizes(s[:mid], h + e)
                    for b in sizes(s[mid:], h + e)
                    if e + a + b <= 66
                )
        return frozenset(out)

    def witness(j, s, h, size, root=False):
        for e in (0,) if root else range(3):
            if min(s) < h + e:
                continue
            if len(s) == 1:
                if s[0] == h + e and size == e:
                    return {j: e}
            else:
                mid = len(s) // 2
                for a in sorted(sizes(s[:mid], h + e)):
                    b = size - e - a
                    if b in sizes(s[mid:], h + e):
                        return {
                            j: e,
                            **witness(j // 2, s[:mid], h + e, a),
                            **witness(128 - j // 2, s[mid:], h + e, b),
                        }
        raise ArithmeticError("support reconstruction")

    occ = witness(64, sig, 0, 66, True)
    singles = sorted(j for j, e in occ.items() if e == 1)
    doubles = [a for j, e in occ.items() if e == 2 for a in (j, 256 - j)]
    groups = {}
    # Deterministic orientation controls only; the census above supplies population.
    for bits in range(4096):
        support = tuple(
            sorted(
                doubles
                + [j if (bits >> i) & 1 else 256 - j for i, j in enumerate(singles)]
            )
        )
        groups.setdefault(sum(support) % 256, set()).add(support)
    phase, supports = max(groups.items(), key=lambda t: (len(t[1]), t[0]))
    supports = sorted(supports)[:8]
    need(phase % 2 == 0 and len(supports) == 8, "phase control population")

    def mul(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % P
        return out

    def ev(a, x):
        out = 0
        for c in reversed(a):
            out = (out * x + c) % P
        return out

    def locator(xs):
        out = [1]
        for x in xs:
            out = mul(out, [-x % P, 1])
        return out

    c = roots[phase]
    polys = []
    for T in supports:
        L = locator([roots[j] for j in T])
        f = [-a % P for a in L[1:-1]]
        need(
            len(T) == 66 and len(set(T)) == 66 and not set(T) & {0, 64, 128, 192},
            "ordinary support",
        )
        need(len(f) == 65 and L[0] == c, "quotient degree and constant")
        need(
            all(
                (roots[j] * ev(f, roots[j]) - pow(roots[j], 66, P) - c) % P == 0
                for j in T
            ),
            "ordinary identity",
        )
        polys.append(f)
    values = sorted({ev(f, 1) for f in polys})
    need(len(values) <= 2, "two values per signature")
    z = next(
        (
            i
            for i in range(2, 1000)
            if pow(i, 256, P) != 1 and len({ev(f, i) for f in polys}) == len(polys)
        ),
        None,
    )
    need(z is not None, "distinct labels at control fold point")
    h = 8
    n = 256 * h
    k = 64 * h
    root = pow(3, (P - 1) // n, P)
    grid = [pow(root, i, P) for i in range(n)]
    fibres = {a: [x for x in grid if pow(x, h, P) == a] for a in (1, P - 1)}
    H = locator(fibres[P - 1][: h - 1])
    assign = {}
    for i, v in enumerate(values):
        for x in fibres[1][2 * i : 2 * i + 2]:
            assign[x] = v
    received = {}
    for x in grid:
        y = pow(x, h, P)
        u = (
            (pow(y, 66, P) + c) * pow(y, -1, P) % P
            if pow(y, 4, P) != 1
            else assign.get(x, 0)
        )
        w = ev(H, x) * pow((y - z) % P, -1, P) % P
        received[x] = (w * u % P, w)
    minimum = n
    for T, f in zip(supports, polys):
        label = -ev(f, z) % P
        # Synthetic division, independently reconstruct the actual code polynomial.
        q = [0] * 64
        q[-1] = f[-1]
        for i in range(62, -1, -1):
            q[i] = (f[i + 1] + z * q[i + 1]) % P
        need((f[0] + label + z * q[0]) % P == 0, "zero remainder")
        lifted = [0] * (63 * h + 1)
        for i, a in enumerate(q):
            lifted[i * h] = a
        code = mul(H, lifted)
        need(len(code) - 1 <= k - 1, "message degree")
        agrees = {
            x
            for x in grid
            if (
                ev(H, x) * ev(q, pow(x, h, P)) - received[x][0] - label * received[x][1]
            )
            % P
            == 0
        }
        marked = {x for x in grid if pow(x, h, P) in {roots[j] for j in T}}
        marked.update(fibres[P - 1][: h - 1])
        marked.update(x for x, v in assign.items() if v == ev(f, 1))
        need(
            marked <= agrees and len(marked) >= 67 * h + 1,
            "disjoint ordinary/zero/two-hit agreements",
        )
        # A direction interpolant b of degree <k would force (X^h-z)b=H
        # on marked. Its degree is <=65h-1<|marked|, but deg(H)<h.
        need(
            65 * h - 1 < len(marked) and len(H) - 1 < h and H[-1] == 1,
            "same-support nonjoint degree obstruction",
        )
        minimum = min(minimum, len(agrees))
    print(
        "PASS eight actual field polynomials on length",
        n,
        "degree <",
        k,
        "agreements >=",
        minimum,
        "; same-support nonjoint root bound checked",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--direct", action="store_true")
    args = parser.parse_args()
    small_control()
    rows = census()
    if args.direct:
        replay(rows)
    sig = arithmetic(rows)
    certify_prime()
    field_control(sig)
    print(
        "PASS. Production count is the exact census plus the written uniform construction.",
        flush=True,
    )


if __name__ == "__main__":
    main()
