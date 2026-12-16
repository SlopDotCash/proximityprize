#!/usr/bin/env python3
"""Exact census of disjoint collinear locator triples on ``mu_16``.

For three disjoint exponent sets ``A,B,C`` of the same size ``d``, let
``p_A,p_B,p_C`` be their monic locators.  The three corresponding primitive
polynomial lines can share the three pair cores precisely when the vectors of
non-leading coefficients of these locators are affinely collinear.

The original rate-quarter construction uses ``d=3``.  This probe exhausts all
possible sizes ``1 <= d <= 5`` (three disjoint blocks cannot be larger on a
16-point group) and therefore tests whether the same ``mu_16`` lift admits
larger pair cores.  Enumeration is by unordered disjoint triples, avoiding the
much larger scan over all field-valued affine parameters.
"""

from __future__ import annotations

from itertools import combinations
import sys


P = 97
ORDER = 16

# Deterministic Miller-Rabin with the first twelve prime bases is exact
# below this bound (Sorenson-Webster psi_12).
_MR12_DET_LIMIT = 318665857834031151167461


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def parse_args(argv: list[str]) -> tuple[int, int]:
    """Validate [P [ORDER]] before any census starts.

    An order below 3 selects no block sizes and used to print an
    empty ``rows`` census with exit 0; a composite P ran the census
    over a non-field, where the Fermat power in ``affine_parameter``
    is not an inverse; extra arguments were silently ignored.
    """
    usage = "usage: probe_rate_quarter_mu16_locator_sizes.py [P [ORDER]]"
    if len(argv) > 2:
        raise SystemExit(usage)
    if not all(x.isascii() and x.isdigit() for x in argv):
        raise SystemExit(usage)
    try:
        p = int(argv[0]) if argv else 97
        order = int(argv[1]) if len(argv) > 1 else 16
    except ValueError:
        raise SystemExit(usage) from None
    if order < 3:
        raise SystemExit(
            f"ORDER must be at least 3 (three disjoint blocks), got {order}")
    if p >= _MR12_DET_LIMIT:
        raise SystemExit(f"P must be below {_MR12_DET_LIMIT} for the deterministic primality check")
    if not _is_prime(p):
        raise SystemExit(f"P must be prime, got {p}")
    if (p - 1) % order:
        raise SystemExit(f"ORDER must divide P - 1, got P={p} ORDER={order}")
    return p, order


def primitive_root() -> int:
    factors: list[int] = []
    n = P - 1
    q = 2
    while q * q <= n:
        if n % q == 0:
            factors.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        factors.append(n)
    for g in range(2, P):
        if all(pow(g, (P - 1) // q, P) != 1 for q in factors):
            return g
    raise RuntimeError("no primitive root")


def mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % P
    return tuple(out)


def locator(mu: tuple[int, ...], roots: tuple[int, ...]) -> tuple[int, ...]:
    out = (1,)
    for e in roots:
        out = mul(out, ((-mu[e]) % P, 1))
    assert out[-1] == 1
    return out[:-1]


def affine_parameter(
    a: tuple[int, ...], b: tuple[int, ...], c: tuple[int, ...]
) -> int | None:
    """Return lambda with c=a+lambda*(b-a), or ``None`` if absent."""
    pivot = next((j for j, (x, y) in enumerate(zip(a, b)) if x != y), None)
    if pivot is None:
        return None
    lam = (c[pivot] - a[pivot]) * pow((b[pivot] - a[pivot]) % P, P - 2, P) % P
    if all((z - x - lam * (y - x)) % P == 0 for x, y, z in zip(a, b, c)):
        return lam
    return None


def census(mu: tuple[int, ...], d: int) -> dict[str, object]:
    blocks = list(combinations(range(ORDER), d))
    block_index = {block: i for i, block in enumerate(blocks)}
    masks = [sum(1 << e for e in block) for block in blocks]
    coeffs = [locator(mu, block) for block in blocks]
    hits: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...], int]] = []
    tested = 0
    for ia, a in enumerate(blocks):
        ma = masks[ia]
        for ib in range(ia + 1, len(blocks)):
            mb = masks[ib]
            if ma & mb:
                continue
            remaining = tuple(e for e in range(ORDER) if not ((ma | mb) >> e) & 1)
            for c in combinations(remaining, d):
                ic = block_index[c]
                if ic <= ib:
                    continue
                tested += 1
                lam = affine_parameter(coeffs[ia], coeffs[ib], coeffs[ic])
                if lam is not None:
                    hits.append((a, blocks[ib], blocks[ic], lam))
    return {
        "root_block_size": d,
        "locator_count": len(blocks),
        "unordered_disjoint_triples_tested": tested,
        "collinear_triples": len(hits),
        "first_hits": hits[:10],
    }


def main(argv: list[str] | None = None) -> None:
    global P, ORDER
    P, ORDER = parse_args(sys.argv[1:] if argv is None else argv)
    omega = pow(primitive_root(), (P - 1) // ORDER, P)
    mu = tuple(pow(omega, e, P) for e in range(ORDER))
    rows = [census(mu, d) for d in range(1, ORDER // 3 + 1)]
    print({"p": P, "mu_order": ORDER, "rows": rows})


if __name__ == "__main__":
    main()
