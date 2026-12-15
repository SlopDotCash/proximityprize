#!/usr/bin/env python3
"""Check the joint-list secant bound and the affine-family exception."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import itertools as it
import json
import random
from collections import Counter


if not __debug__:
    raise SystemExit("Run with assertions enabled")


def ev(c, x, p):
    y = 0
    for a in reversed(c):
        y = (y * x + a) % p
    return y


def mask_eq(a, b):
    return sum(1 << i for i, (x, y) in enumerate(zip(a, b)) if x == y)


def add(a, b, p):
    return tuple((x + y) % p for x, y in zip(a, b))


def scale(a, z, p):
    return tuple(x * z % p for x in a)


def head(z, c, w, d, p):
    b = scale(add(c, scale(d, -1, p), p), pow((z - w) % p, -1, p), p)
    a = add(c, scale(b, -z, p), p)
    return a, b


def rank_mod(rows, p=1000000007):
    a = [list(r) for r in rows]
    if not a:
        return 0
    r = 0
    for col in range(len(a[0])):
        s = next((j for j in range(r, len(a)) if a[j][col] % p), None)
        if s is None:
            continue
        a[r], a[s] = a[s], a[r]
        a[r] = [(x * pow(a[r][col] % p, -1, p)) % p for x in a[r]]
        for j in range(len(a)):
            if j != r:
                f = a[j][col]
                a[j] = [(x - f * y) % p for x, y in zip(a[j], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def check_stack(p, n, k, u, v, code):
    row0 = [mask_eq(u, c) for c in code]
    row1 = [mask_eq(v, c) for c in code]
    joints = [a & b for a in row0 for b in row1]
    joint_hist = Counter(s.bit_count() for s in joints)
    # Each codeword's full agreement support is enough: non-explainability
    # is upward closed under enlarging that support.
    witnesses = {z: [] for z in range(p)}
    for z in range(p):
        folded = add(u, scale(v, z, p), p)
        for c in code:
            s = mask_eq(folded, c)
            jointly_explainable = any((s & j) == s for j in joints)
            if not jointly_explainable:
                witnesses[z].append((c, s))
    checks = noncollinear = 0
    for A in range(n + 1):
        selected = {
            z: next(((c, s) for c, s in ws if s.bit_count() >= A), None)
            for z, ws in witnesses.items()
        }
        selected = {z: cs for z, cs in selected.items() if cs is not None}
        N = len(selected)
        e = n - A
        a = max(0, 2 * A - n)
        H = sum(c for size, c in joint_hist.items() if size >= a)
        assert N <= max(e + 1, H), (p, n, k, u, v, A, N, H)
        assert N * (N - 1) <= H * e * (e + 1)
        lines = {}
        for z, w in it.combinations(selected, 2):
            ab = head(z, selected[z][0], w, selected[w][0], p)
            lines.setdefault(ab, set()).update((z, w))
        # A head contains every selected point that satisfies its equation.
        for (ha, hb), labels in lines.items():
            actual = {
                z for z, (c, s) in selected.items() if add(ha, scale(hb, z, p), p) == c
            }
            assert labels == actual
            core = mask_eq(u, ha) & mask_eq(v, hb)
            assert core.bit_count() >= a
            c = core.bit_count()
            assert len(labels) * max(1, A - c) <= n - c
            assert len(labels) <= e + 1
        if len(lines) > 1:
            noncollinear += 1
            labels = list(selected)
            incidence = [[int(z in line) for line in lines.values()] for z in labels]
            r = [sum(row) for row in incidence]
            assert min(r) >= 2
            for i in range(N):
                for j in range(N):
                    dot = sum(x * y for x, y in zip(incidence[i], incidence[j]))
                    assert dot == (r[i] if i == j else 1)
            assert rank_mod(incidence) == N
            assert N <= len(lines) <= H
        checks += 1
    return checks, noncollinear


def interpolate(xs, ys, p):
    k = len(xs)
    out = [0] * k
    for i in range(k):
        b = [1]
        den = 1
        for j in range(k):
            if i == j:
                continue
            new = [0] * (len(b) + 1)
            for h, v in enumerate(b):
                new[h] = (new[h] - xs[j] * v) % p
                new[h + 1] = (new[h + 1] + v) % p
            b = new
            den = den * (xs[i] - xs[j]) % p
        c = ys[i] * pow(den, -1, p) % p
        out = [(x + c * y) % p for x, y in zip(out, b)]
    return tuple(out)


def grid(p, n):
    for g in range(2, p):
        w = pow(g, (p - 1) // n, p)
        if pow(w, n, p) == 1 and pow(w, n // 2, p) != 1:
            return [pow(w, i, p) for i in range(n)]
    raise AssertionError("no generator")


def check_obstruction(p, k):
    n = 16 * k
    A = 12 * k
    e = 4 * k
    a = 8 * k
    xs = grid(p, n)
    core = A - 1
    u = [0] * core + [(-x) % p for x in xs[core:]]
    v = [0] * core + [1] * (e + 1)
    subsets = list(it.combinations(range(n), k))
    # Every pair in L2(a), since a >= k, is obtained by interpolating
    # the received pair on some k coordinates. This is exact enumeration.
    pairs = set()
    for I in subsets:
        xx = [xs[i] for i in I]
        pairs.add(
            (
                interpolate(xx, [u[i] for i in I], p),
                interpolate(xx, [v[i] for i in I], p),
            )
        )
    listpairs = []
    for f, g in pairs:
        hits = sum(ev(f, x, p) == s and ev(g, x, p) == t for x, s, t in zip(xs, u, v))
        if hits >= a:
            listpairs.append((f, g, hits))
    assert listpairs == [((0,) * k, (0,) * k, core)]
    # Independently enumerate scalar list members using all k-site interpolants.
    # For this family, a support with >= A cannot be jointly explained:
    # a joint explanation would belong to the list just enumerated, but its
    # sole member has only A-1 hits.
    actual = []
    selected = []
    for z in range(p):
        yy = [(s + z * t) % p for s, t in zip(u, v)]
        candidates = {
            interpolate([xs[i] for i in I], [yy[i] for i in I], p) for I in subsets
        }
        good = [
            f for f in candidates if sum(ev(f, x, p) == y for x, y in zip(xs, yy)) >= A
        ]
        if good:
            actual.append(z)
            selected.extend(good)
    assert set(actual) == set(xs[core:])
    assert set(selected) == {(0,) * k}
    assert len(actual) == e + 1 > 1 + len(listpairs)
    return dict(
        p=p,
        n=n,
        k=k,
        A=A,
        a=a,
        bad_count=len(actual),
        joint_list_size=len(listpairs),
        bad_labels=actual,
        joint_core_size=core,
        grid=xs,
        contradicts_bad_le_one_plus_list=True,
    )


def two_heads(p, n):
    """Count directly for the radius 2e-1 obstruction, k = 2."""
    h = n // 2
    xs = grid(p, n)
    u, v = [0] * h + xs[h:], [0] * h + [1] * h
    code = [tuple((a + b * x) % p for x in xs) for a, b in it.product(range(p), repeat=2)]
    masks_u = Counter(mask_eq(u, f) for f in code)
    masks_v = Counter(mask_eq(v, f) for f in code)
    joint = Counter()
    for i, a in masks_u.items():
        for j, b in masks_v.items():
            joint[i & j] += a * b
    assert sum(m for s, m in joint.items() if s.bit_count() >= 3) == 2
    assert max(s.bit_count() for s in joint) == h
    bad = []
    for z in range(p):
        w = add(u, scale(v, z, p), p)
        if any(mask_eq(w, f).bit_count() >= h + 1 for f in code):
            bad.append(z)
    assert set(bad) == {-x % p for x in xs}
    assert max(2, h) < len(bad)
    return dict(p=p, n=n, k=2, e=h-1, bad=len(bad), joint_at_three=2)


def main():
    rng = random.Random(20261212)
    tests = []
    for p, n, k, samples in [
        (3, 3, 1, None),
        (3, 3, 2, None),
        (5, 4, 1, 400),
        (5, 4, 2, 600),
        (7, 5, 2, 250),
    ]:
        xs = list(range(n))
        code = [tuple(ev(c, x, p) for x in xs) for c in it.product(range(p), repeat=k)]
        if samples is None:
            words = list(it.product(range(p), repeat=n))
            stacks = it.product(words, repeat=2)
        else:
            stacks = (
                (
                    tuple(rng.randrange(p) for _ in xs),
                    tuple(rng.randrange(p) for _ in xs),
                )
                for _ in range(samples)
            )
        checks = nc = count = 0
        for u, v in stacks:
            c, h = check_stack(p, n, k, u, v, code)
            checks += c
            nc += h
            count += 1
        tests.append(
            dict(
                p=p,
                n=n,
                k=k,
                stacks=count,
                agreement_checks=checks,
                noncollinear_checks=nc,
                exhaustive=samples is None,
            )
        )
    obstructions = [
        check_obstruction(p, k)
        for p, k in [(17, 1), (97, 1), (97, 2), (193, 2), (257, 2)]
    ]
    n = 2**30
    comparison = []
    for rate, A in [(2, 732837766), (4, 489145075), (8, 327019032), (16, 219655421)]:
        k = n // rate
        a = max(0, 2 * A - n)
        assert a < k
        comparison.append(
            dict(
                rate=f"1/{rate}",
                n=n,
                k=k,
                A=A,
                pair_agreement=a,
                joint_list_lower_bound_exponent=2 * (k - a),
            )
        )
    result = dict(
        status="all exact checks passed",
        general_code_checks=tests,
        sharp_obstructions=obstructions,
        radius_obstructions=[two_heads(p, n) for p, n in [(17, 8), (17, 16), (97, 32)]],
        BLS_radius_obstruction=comparison,
    )
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
