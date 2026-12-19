#!/usr/bin/env python3
"""Check the accepted masks from shifted-pair-sieve.cpp --supports over p and p^2.

Solve the raw agreement equations by unit-pivot elimination, independently of
the cubic-triangle and normalized-locator routines in the C++ enumeration.
"""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from runpy import run_path

from probe_shifted_pair_rank import P1, P2, BLS, check, interpolate_profile

recover = run_path(str(Path(__file__).with_name("shifted-pair-extraction.py")))["recover"]


def equations(xs, supports, modulus):
    """Translate D0 to zero and eliminate the received values at every site."""
    for i, x in enumerate(xs, 1):
        matching = [j for j, mask in enumerate(supports) if not (mask >> i & 1)]
        check(matching, "empty core")
        vals = [pow(x, j, modulus) for j in range(7)]
        for j in matching[1:]:
            row = [0] * 21
            row[(j-1)*7:j*7] = vals
            anchor = matching[0]
            if anchor:
                row[(anchor-1)*7:anchor*7] = [-v % modulus for v in vals]
            yield row


def check_support(p, root, supports):
    modulus = p*p
    w = pow(root, p, modulus)
    check(pow(w, 8, modulus) == modulus-1, "bad lift")
    xs = [pow(w, i, modulus) for i in range(1, 16)]
    units = {}
    torsion = []
    for row in equations(xs, supports, modulus):
        for i, v in units.items():
            if row[i]:
                a = row[i]
                row = [(r-a*s) % modulus for r, s in zip(row, v)]
        lead = next((i for i, r in enumerate(row) if r % p), None)
        if lead is None:
            torsion.append(row)
        else:
            inv = pow(row[lead], -1, modulus)
            units[lead] = [r*inv % modulus for r in row]
    check(len(units) == 20, "rank modulo p")
    free, = set(range(21)) - set(units)
    coeffs = [0]*21
    coeffs[free] = 1
    for i, row in reversed(list(units.items())):
        coeffs[i] = -sum(a*b for a, b in zip(coeffs, row)) % modulus
    blocked = any(sum(a*b for a, b in zip(coeffs, row)) % modulus for row in torsion)
    # Check all mismatches and agreements in the original finite field.
    ys = []
    for i, x in enumerate(xs, 1):
        vals = [0] + [sum(coeffs[7*j+r] * pow(x, r, p) for r in range(7)) % p
                      for j in range(3)]
        y, = {v for m, v in zip(supports, vals) if not (m >> i & 1)}
        check(all((v != y) == bool(m >> i & 1) for m, v in zip(supports, vals)), "profile")
        ys.append(y)
    return bool(blocked), [x % p for x in xs], ys


def check_bad_labels(p, xs, ys):
    grid = xs + [1]
    # At the hole choose two values so that finite labels do not collide.
    # The four heads are already known on the 15 ordinary sites.
    for ordinal in range(5*61):
        b, step = divmod(ordinal, 61)
        a = b + step + 1
        u = [x*y % p for x, y in zip(xs, ys)] + [a]
        v = ys + [b]
        labels = recover(p, grid, u, v)
        if len(labels) >= 18:
            profile = interpolate_profile(p, grid, 8, u, v)
            actual = {z for z, weights in profile.items() if min(weights) <= 5}
            check(labels <= actual, "label not witnessed")
            print(f"p={p}  hole pair=({a},{b})  head labels={len(labels)}  all bad={len(actual)}")
            return
    raise ArithmeticError("no over-budget hole pair")


def check_characteristic(p):
    # Deterministic choice of a primitive 16th root, with no data from the sieve.
    g = next(pow(i, (p-1)//16, p) for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
    xs = [pow(g, j, p) for j in range(1, 16)]
    # A genuine F_17 support tested afresh over the indicated prime.
    masks = (62, 3296, 25154, 39428)
    rows = equations(xs, masks, p)
    basis = {}
    for r in rows:
        for j in range(21):
            a = r[j]
            if not a:
                continue
            if j not in basis:
                basis[j] = [v*pow(a, -1, p) % p for v in r]
                break
            r = [(v-a*t) % p for v, t in zip(r, basis[j])]
    check(len(basis) == (20 if p == 17 else 21), p)


def main(path):
    seen = set()
    counts, blocked = Counter(), Counter()
    for number, line in enumerate(
            Path(path).read_text(encoding="utf-8").splitlines(), 1):
        if not line.startswith("S "):
            continue
        # A truncated or mistyped supports line crashed with a bare
        # ValueError traceback, and a prime outside the pinned census
        # (17/97/337, the only counts accepted below) ran the full
        # support check before failing -- p=0 crashed inside pow.
        # Refuse both up front, naming the line.
        fields = line.split()[1:]
        try:
            p, g, *masks = map(int, fields)
        except ValueError:
            raise ValueError(
                f"malformed supports line {number}: {line!r}") from None
        if len(fields) != 6 or p not in (17, 97, 337):
            raise ValueError(
                f"malformed supports line {number}: {line!r}")
        key = p, tuple(sorted(masks))
        check(key not in seen and len(masks) == len(set(masks)) == 4, key)
        check(all(0 < m < 65536 and m % 2 == 0 and m.bit_count() == 5 for m in masks), key)
        seen.add(key)
        obstruction, xs, ys = check_support(p, g, masks)
        if p != 17:
            check_bad_labels(p, xs, ys)
        counts[p] += 1
        blocked[p] += obstruction
    print("counts", sorted(counts.items()))
    print("obstructed modulo p^2", sorted(blocked.items()))
    check(blocked == counts, "primitive lift found")
    check(counts == Counter({17: 13017, 97: 2, 337: 4}), "incomplete data")
    for p in (17, 97, 113, 193, 337, 353, 449, 65537, 2013265921, P1, P2, BLS):
        check_characteristic(p)
    print("fixed support through the named primes and BLS passed")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path, help="output from shifted-pair-sieve --supports")
    try:
        main(parser.parse_args().log)
    except (OSError, ValueError) as error:
        parser.error(str(error))
