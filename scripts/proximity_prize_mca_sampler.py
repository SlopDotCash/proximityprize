#!/usr/bin/env python3
"""Sampled eps_mca prober for larger prime fields (the prize 'unhappy case' probe).

The exhaustive harness (proximity_prize_rs_experiments.py --mca) is exact but
caps at q<=11. This prober reaches q ~ 101..257 with k<=2 by vectorized
brute-force list decoding over all q^k codewords, SAMPLING worst-case-shaped
pairs instead of enumerating all pairs. It measures, per pair, the EXACT set
of bad gammas (mca event: the combined word f1+gamma*f2 is delta-close to some
codeword on a witness agreement set S, but (f1,f2) is NOT jointly explained on
that same S), and reports the max over sampled pairs as a LOWER BOUND on
eps_mca.

Pair families sampled (adversarial shapes, not just uniform):
  - uniform:        f1, f2 uniform random words
  - near_code:      f1 = codeword + e (weight ~ delta*n/2), f2 uniform
  - both_near:      f1, f2 both codeword + small error
  - aligned_error:  f1 = c1 + e, f2 = c2 + e' with e, e' supported on the SAME
                    coordinate set (the S-minus-S' trap shape from the formal
                    obstruction mcaEvent_witness_eq_combined_of_jointProximity_udr)
  - rank_one:       f2 = scalar * f1 + codeword (degenerate direction)

Scope: lower-bound evidence only (sampling cannot certify a max). Exact joint
explanation check: S determines the degree<k interpolant of f|S when |S| >= k;
the pair is jointly explained on S iff each of f1|S, f2|S extends to a
codeword that AGREES WITH f ON ALL OF S (interpolate on the first k points of
S, then verify on the rest of S).

This is regression/falsification evidence for the prize conjectures, not
asymptotic proof.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import random
from pathlib import Path

import numpy as np


# The sampler materializes all q^k codewords; cap the codebook so a valid
# prime field cannot request an unbounded allocation. The allocation is
# q^k by n int64 entries, so the entry count needs its own cap: bounding
# q^k alone still admits q = n = 131071, k = 1 (131071 codewords, under
# the codeword cap, but a 131071 x 131071 array of ~137 GB).
MAX_CODEWORDS = 1 << 18
MAX_CODEBOOK_ENTRIES = 1 << 25


def validate_parameters(q: int, n: int, k: int, pairs_per_family: int | None = None) -> None:
    """Require the prime-field RS model before allocating or reporting samples."""
    if not 1 <= k <= n <= q:
        raise ValueError("require 1 <= k <= n <= q for an injective RS evaluation domain")
    if k > 18 or q > MAX_CODEWORDS or q**k > MAX_CODEWORDS:
        raise ValueError(f"q^k codebook exceeds the sampler limit of {MAX_CODEWORDS} codewords")
    if q**k * n > MAX_CODEBOOK_ENTRIES:
        raise ValueError(
            f"q^k by n codebook exceeds the sampler limit of {MAX_CODEBOOK_ENTRIES} entries")
    if q < 2 or any(q % divisor == 0 for divisor in range(2, math.isqrt(q) + 1)):
        raise ValueError("q must be prime; integer arithmetic modulo q is not an extension field")
    if pairs_per_family is not None and pairs_per_family <= 0:
        raise ValueError("pairs-per-family must be positive to report a sampled lower bound")


def regime_radii(n: int, k: int) -> dict[str, int]:
    """Exact ``floor(delta * n)`` radius for each regime, in integer arithmetic.

    The float deltas undershoot at exact integer boundaries (for example
    ``(1 - 5/17) / 2 * 17 == 5.999999999999999`` and
    ``(1 - 1/60 - 0.05) * 60 == 55.99999999999999``), so flooring the float
    product shaves one off the radius -- and drops a regime whose exact
    radius is 1.  Each delta is a rational (or, for Johnson,
    ``n * (1 - sqrt(k/n)) == n - sqrt(k*n)``), so the floor is exact here.
    """
    johnson_root = math.isqrt(k * n)
    johnson = n - johnson_root if johnson_root * johnson_root == k * n else n - johnson_root - 1
    return {
        "udr": (n - k) // 2,
        "johnson": johnson,
        "capacity_minus": (20 * (n - k) - n) // 20,
    }


def vandermonde_codewords(q: int, n: int, k: int) -> np.ndarray:
    """All q^k RS codewords as a (q^k, n) int array, domain = 0..n-1."""
    validate_parameters(q, n, k)
    xs = np.arange(n) % q
    powers = np.stack([pow_mat(xs, j, q) for j in range(k)], axis=0)  # (k, n)
    coeffs = np.indices((q,) * k).reshape(k, -1).T  # (q^k, k)
    return (coeffs @ powers) % q


def pow_mat(xs: np.ndarray, j: int, q: int) -> np.ndarray:
    out = np.ones_like(xs)
    for _ in range(j):
        out = (out * xs) % q
    return out


def interpolate_check(f: np.ndarray, S: np.ndarray, k: int, q: int) -> bool:
    """Is f|S the restriction of a degree<k polynomial? (|S| >= k assumed)."""
    pts = S[:k]
    # Lagrange interpolation over F_q at points pts with values f[pts]
    # then verify on the remaining coordinates of S.
    poly = np.zeros(k, dtype=np.int64)
    for i, xi in enumerate(pts):
        # basis polynomial l_i with l_i(xj)=delta_ij, expanded coefficients
        num = np.array([1], dtype=np.int64)
        denom = 1
        for j2, xj in enumerate(pts):
            if j2 == i:
                continue
            num = np.convolve(num, np.array([-xj % q, 1], dtype=np.int64)) % q
            denom = (denom * (xi - xj)) % q
        inv = pow(int(denom % q), q - 2, q)
        contrib = (num * (int(f[xi]) * inv % q)) % q
        poly[: len(contrib)] = (poly[: len(contrib)] + contrib) % q
    xs = S
    vals = np.zeros(len(S), dtype=np.int64)
    for j, c in enumerate(poly):
        vals = (vals + int(c) * pow_mat(xs, j, q)) % q
    return bool(np.all(vals == f[S]))


def bad_gammas_for_pair(
    f1: np.ndarray, f2: np.ndarray, C: np.ndarray, q: int, n: int, k: int, radius: int
) -> int:
    """Exact count of gammas where the mca bad event fires for (f1, f2)."""
    validate_parameters(q, n, k)
    if not 0 <= radius <= n:
        raise ValueError("radius must be between zero and n")
    bad = 0
    for gamma in range(q):
        w = (f1 + gamma * f2) % q
        dists = (C != w[None, :]).sum(axis=1)
        close_idx = np.nonzero(dists <= radius)[0]
        is_bad = False
        for ci in close_idx:
            S = np.nonzero(C[ci] == w)[0]
            if len(S) < k:
                continue
            # jointly explained on S?
            if not (interpolate_check(f1, S, k, q) and interpolate_check(f2, S, k, q)):
                is_bad = True
                break
        if is_bad:
            bad += 1
    return bad


def sample_pair(family: str, C: np.ndarray, q: int, n: int, radius: int, rng: random.Random):
    def rand_word():
        return np.array([rng.randrange(q) for _ in range(n)], dtype=np.int64)

    def rand_codeword():
        return C[rng.randrange(len(C))].copy()

    def err(weight: int, support=None):
        e = np.zeros(n, dtype=np.int64)
        sup = support if support is not None else rng.sample(range(n), weight)
        for i in sup:
            e[i] = rng.randrange(1, q)
        return e, sup

    w = max(1, radius // 2)
    if family == "uniform":
        return rand_word(), rand_word()
    if family == "near_code":
        e, _ = err(w)
        return (rand_codeword() + e) % q, rand_word()
    if family == "both_near":
        e1, _ = err(w)
        e2, _ = err(w)
        return (rand_codeword() + e1) % q, (rand_codeword() + e2) % q
    if family == "aligned_error":
        e1, sup = err(w)
        e2, _ = err(w, support=sup)
        return (rand_codeword() + e1) % q, (rand_codeword() + e2) % q
    if family == "rank_one":
        f1 = (rand_codeword() + err(w)[0]) % q
        return f1, (rng.randrange(q) * f1 + rand_codeword()) % q
    raise ValueError(family)



class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so a repeated scalar option silently
    re-aims the run at the second value and drops the first. Each such
    option names one value, so a second spelling is ambiguous, not an
    override.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_options", None)
        if seen is None:
            seen = set()
            namespace._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)

def main() -> int:
    # Exact option spellings only: argparse otherwise accepts any
    # unambiguous prefix, so a truncated --pairs or --o silently runs
    # the sampler (and writes its report) instead of refusing the
    # mistyped command line; a prefix can also change meaning or
    # turn ambiguous when a later option is added.
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--q", action=_SingleValueAction, type=int, default=101)
    ap.add_argument("--n", action=_SingleValueAction, type=int, default=12)
    ap.add_argument("--k", action=_SingleValueAction, type=int, default=2)
    ap.add_argument("--pairs-per-family", action=_SingleValueAction, type=int, default=40)
    ap.add_argument("--seed", action=_SingleValueAction, type=int, default=0)
    ap.add_argument("--out", action=_SingleValueAction, default="reports/proximity-prize-mca-sampled.json")
    args = ap.parse_args()

    q, n, k = args.q, args.n, args.k
    try:
        validate_parameters(q, n, k, args.pairs_per_family)
    except ValueError as error:
        ap.error(str(error))
    rate = k / n
    regimes = {
        "udr": (1 - rate) / 2,
        "johnson": 1 - math.sqrt(rate),
        "capacity_minus": 1 - rate - 0.05,
    }
    # Exact integer radii (see `regime_radii`): a float floor would undershoot
    # at integer boundaries and could refuse parameters that do sample.
    radii = regime_radii(n, k)
    if max(radii.values()) < 1:
        ap.error(
            "no sampling regime reaches radius 1 for these parameters; "
            "refusing to write an empty lower-bound report"
        )
    # Refuse an unwritable --out before sampling: a directory (or a
    # parent that is a file) tracebacked only after every regime had
    # been sampled and printed, losing the report.
    out_path = Path(args.out)
    try:
        ancestor = out_path.parent
        while not ancestor.exists() and not ancestor.is_symlink():
            if ancestor == ancestor.parent:
                ap.error(f"--out parent cannot be reached: {args.out}")
            ancestor = ancestor.parent
        if not ancestor.is_dir():
            ap.error(f"--out parent is not a directory: {args.out}")
        if out_path.suffix.casefold() == ".lean":
            # A Lean source is a regular, unlinked, writable file, so it
            # passes every check below -- and the report write then
            # overwrites the source with JSON. The sibling censuses
            # (sorry_census.py, residual_census.py) refuse a .lean
            # output for exactly this; refuse it before sampling.
            ap.error(f"--out would overwrite a Lean source: {args.out}")
        if out_path.is_symlink() or (out_path.exists() and (
                not out_path.is_file() or out_path.stat().st_nlink > 1)):
            ap.error(f"--out must be a regular file without aliases: {args.out}")
        if not (os.access(out_path, os.W_OK) if out_path.exists()
                else os.access(ancestor, os.W_OK | os.X_OK)):
            ap.error(f"--out is not writable: {args.out}")
    except (OSError, RuntimeError) as error:
        ap.error(f"invalid --out {args.out}: {error}")
    rng = random.Random(args.seed)
    C = vandermonde_codewords(q, n, k)
    families = ["uniform", "near_code", "both_near", "aligned_error", "rank_one"]
    rows = []
    for regime, delta in regimes.items():
        radius = radii[regime]
        if radius < 1:
            continue
        worst = {"bad": -1}
        hist: dict[str, int] = {}
        for family in families:
            for _ in range(args.pairs_per_family):
                f1, f2 = sample_pair(family, C, q, n, radius, rng)
                bad = bad_gammas_for_pair(f1, f2, C, q, n, k, radius)
                hist[str(bad)] = hist.get(str(bad), 0) + 1
                if bad > worst["bad"]:
                    worst = {"bad": bad, "family": family, "f1": f1.tolist(), "f2": f2.tolist()}
        rows.append(
            {
                "regime": regime,
                "delta": delta,
                "radius": radius,
                "eps_mca_lower_bound": worst["bad"] / q,
                "worst": worst,
                "bad_histogram": dict(sorted(hist.items(), key=lambda x: int(x[0]))),
                "n_over_q": n / q,
                "one_over_q": 1 / q,
                "conjectured_shape": "poly(m,1/rho)/q",
            }
        )
        print(f"q={q} n={n} k={k} {regime}: eps_mca >= {worst['bad']}/{q} = {worst['bad']/q:.4f}  (n/q={n/q:.4f})")
    report = {
        "kind": "sampled_eps_mca_lower_bounds",
        "scope": "sampling_lower_bound_only_not_exhaustive_not_asymptotic",
        "q": q, "n": n, "k": k, "rate": rate,
        "pairs_per_family": args.pairs_per_family, "families": families,
        "rows": rows,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(f"wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
