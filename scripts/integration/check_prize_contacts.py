#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay local arithmetic from https://github.com/proximity-prize/proximity-prize.

KoalaBear: jonashertner's TriNodeRank24T (#843), MasterBridge7000 and
Anchor25QCertBanks (#849, #851, #852). Binary: RKursatV's Sphere51 (#850),
patternrecognition9-del's JointBase51 and JointMinor51 (#853), and RKursatV's
JTop52 and JGrid52 (#854).
Reads pinned Git blobs. Neither executes submissions nor verifies Lean proofs.
"""

import argparse
import json
import os
import re
import subprocess
import sys
from functools import cache
from itertools import accumulate, permutations, product
from pathlib import Path

from compare_prize import parse_claim

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lean_lexer import live_text  # noqa: E402

HEADS = {
    843: "d5742fb0ce343026c0cb1e67db8538ff47acf447",
    845: "7333eef5cd05a1af78cebe9f8dfebf6401f08cba",
    846: "31b2213fe1b27f6d1e07f3763f929d195387796f",
    847: "c66f7f38e4482087458454c6c891a4582cc80cb7",
    848: "c25357f3f48d1d1c4ea4da69f8e2207c13fb75f1",
    849: "39dda5a09c52ba9ad76d59401cea2efff010742b",
    850: "e5dfa305b9ca72e6bb4e996f5353c02cb1e8ed65",
    851: "fc1f097b58ce07bf0f3a9451e2cefc648c439cec",
    852: "745d3cb4ce609d8ba606fdfa6257b275ac22f837",
    853: "7f0d47d3f819f0746ceac3285c13ef9e2be1545f",
    854: "6cf6cdf3764fcf3d605fdf06b48eee2dd3a69bb5",
}


def source(repo, pr, stem):
    track = "SubmissionBinaryLower" if pr in (850, 853, 854) else "SubmissionLower"
    spec = f"{HEADS[pr]}:ProximityPrize/{track}/{stem}.lean"
    raw = subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), "cat-file", "blob", spec],
        encoding="utf8", env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
    )
    text, exhausted = live_text(raw)
    require(not exhausted, f"ambiguous Lean source at {spec}")
    return text


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ranks(layers, w, t, u, size):
    """Sum triLayerRank for depths 0..size-1 in one pass over the support.

    Each summand is max(0, depth - threshold). The second difference
    at threshold+1 counts one new contribution to the slope. This uses
    neither the closed form triLayerFast nor Lean's stride-2/3 recurrences.
    """
    slopes = [0] * size
    for q in layers:
        q0 = min(q, t)
        for a in range(min(w, q0) + 1):
            r = min(a, w - a, u)
            for i in range(r + 1):
                threshold = max(q - w + 2*a - r + 2*i, q - q0 + 2*(a-r) + 3*i)
                if threshold + 1 < size:
                    slopes[threshold + 1] += 1
    return tuple(accumulate(accumulate(slopes)))


@cache
def tables(w, u):
    base = ranks(range(w), w, w, u, 512)
    tail = tuple(accumulate(ranks([w], w, w, u, 512)))
    return base, tail


def check_banks(repo, pr, hits, mid, far):
    config = source(repo, pr, "Anchor25QCertTypes")
    data = dict(re.findall(r"^def (\w+) : Nat := (\d+)$", config, re.M))
    require(int(data["T7014"]) == hits and int(data["mLoLo"]) == mid
            and int(data["mHiLo"]) + 1 == int(data["mLoHi"])
            and int(data["mHiHi"]) + 1 == far, f"#{pr} middle interval mismatch")
    root = "Anchor25QCertBanks"
    parts = re.findall(r"^import ProximityPrize\.SubmissionLower\.(Anchor25QCertBanks\d+)$",
                       source(repo, pr, root), re.M)
    indices = []
    for part in parts:
        text = source(repo, pr, part)
        for i, w, u in re.findall(r"^theorem hyWU_(\d+) : buildWUTables (\d+) (\d+) =", text, re.M):
            indices.append(int(i))
            for key, expected in zip("BT", tables(int(w), int(u))):
                name = f"y{key}_u{i}"
                row, = re.findall(rf"^def {name} : BTree Nat := (.+)$", text, re.M)
                values = tuple(map(int, re.findall(r"\.leaf (\d+)\)", row)))
                require(values == expected, f"#{pr} rank mismatch in {name}")
    count = {849: 11, 851: 15, 852: 25}[pr]
    require(sorted(indices) == list(range(count)), f"#{pr} incomplete rank tables")
    return count * 2 * 512


def check_windows(repo, pr):
    text = source(repo, pr, "MasterBridge7000")
    bits, p, q = re.findall(r"^theorem candidate : ProtocolClaim (\d+) (\d+) (\d+)",
                           source(repo, pr, "Solution"), re.M)[0]
    n, prime = 2**18, 2130706433
    hits = parse_claim(bits, f"{p}/{q}", n, True)["agreements"]
    height = 3*n//2 - 2*hits - 1
    fee = hits - n//2 + prime*height
    anchor = prime*height + 2*height + n + 2
    data = {k: int(v) for k, v in re.findall(r"^abbrev (\w+) : ℕ := (\d+)$", text, re.M)}
    cap = data["mcaCap"]
    require(data["countBudget"] == cap + data["listCap"] == prime**6 // 2**128
            and data["rankFee"] == fee and data["fullAnchorFee"] == anchor
            and fee + anchor + data["listCap"] <= cap, f"#{pr} budget mismatch")
    bands = re.findall(r"^def \w+ : Prop := WindowBound (\d+) (\d+) (\w+)$", text, re.M)
    mid, far = data["midStart"], data["farStart"]
    bounds = [1, mid, far, height + 1]
    require(len(bands) == 3 and data["lowEnd"] == mid - 1, f"#{pr} missing window")
    for (lo, hi, name), start, end in zip(bands, bounds, bounds[1:]):
        reserve = prime*((height-start)//2) + height + n + 1
        require((int(lo), int(hi)) == (start, end-1) and start < end and
                data[name] == cap - fee - reserve, f"#{pr} incorrect {name}")
    report = {"hits": hits, "starts": bounds[:3], "height": height}
    if pr in (849, 851, 852):
        report["rank_entries"] = check_banks(repo, pr, hits, mid, far)
    return report


def sphere_margin(n, limit, d, s, m, a, b, p):
    """Strict quintic comparison given the separate norm and pairwise estimates."""
    c4 = 2*a - s
    c3 = a*a + 2*b - 2*a*s + p
    c2 = 2*a*b - s*(a*a + 2*b) + p*c4
    c1 = b*b - 2*a*b*s + p*c3
    require(d > 0 and min(s, m, a, b, c4, c3, c2, c1) >= 0 and (n+2)*p <= 3*d*d,
            "invalid quintic coefficients")
    return limit*(c2*d*d - n*s*b*b) - n*m*(m*m + a*m + b)**2


def check_sphere(repo):
    text = source(repo, 850, "Sphere51").split("theorem bound342 ")[1]
    n, d, m, s, limit, a, b, p = map(int, re.findall(r"\b\d{4,}\b", text))
    scale = 10**10
    require(n == 2**21 and all(x % scale == 0 for x in (d, m, s)), "nonintegral scale")
    margin = sphere_margin(2**21, limit, d//scale, s//scale, m//scale, a, b, p)
    require(margin > 0, "failed sphere comparison")
    return {"limit": limit, "margin": margin}


def mul(x, y):
    """BF64 polynomial basis modulo X^64 + X^4 + X^3 + X + 1."""
    require(0 <= x < 2**64 and 0 <= y < 2**64, "expected two BF64 elements")
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x >> 64:
            x ^= (1 << 64) | 0x1B
    return result


def square(row):
    """Coefficients of the square of a linearized polynomial."""
    return [0] + [mul(x, x) for x in row]


def coeffs(row):
    values = [int(v.strip().removeprefix("elt ")) for v in row.split(",")]
    require(all(0 <= x < 2**64 for x in values), "invalid BF64 element")
    return values


def terminal_polynomials(repo, pr):
    rows = source(repo, pr, "GroupOfTerminalFieldSplit1044") + source(
        repo, pr, "GroupOfTerminalJetRank9144")
    data = re.findall(r"^def ((?:low|high)[567]):List BF64:=\[([^]]+)\]$", rows, re.M)
    polys = {k: coeffs(v) for k, v in data}
    require(len(data) == len(polys) == 6, f"#{pr} incomplete terminal polynomials")
    return polys


def check_minors(repo):
    polys = terminal_polynomials(repo, 853)
    base = source(repo, 853, "JointBase51").split("def upperList51")[1].split("def upper51")[0]
    upper = [coeffs(row) for row in re.findall(r"\[([^]]+)\]", base)]
    require(len(upper) == 3, "expected three Frobenius decompositions")
    for j, top in enumerate(upper, 5):
        high, low = polys[f"high{j}"], polys[f"low{j}"]
        h = high[:j+2]
        shifted = top
        for _ in range(j + 2):
            shifted = square(shifted)
        require(high == h + shifted[j+2:], f"high{j} decomposition failed")
        sq = square(low)

        def minor(x, y):
            return mul(x[j], y[j+1]) ^ mul(x[j+1], y[j])

        det = mul(h[j-1], minor(low, sq)) ^ mul(low[j-1], minor(h, sq)) ^ mul(sq[j-1], minor(h, low))
        require(minor(h, low) and minor(low, sq) and det, f"zero minor at {j}")
        if j == 5:
            src = source(repo, 853, "JointMinor51")
            decoder = coeffs(re.findall(r"def dec51:List BF64:=\[([^]]+)\]", src)[0])
            require(len(decoder) == 6, "expected six coefficients")
            outputs = []
            for col in (top, h, square(h), low, sq, square(sq)):
                value = 0
                for i, x in enumerate(decoder, 1):
                    value ^= mul(x, col[i])
                outputs.append(value)
            require(outputs == [1, 0, 0, 0, 0, 0], "decoder mismatch")
    return {"splits": 3, "nonzero_minors": 9, "decoder": outputs}


def bit_obstruction():
    """Use the larger support from JTop52.bits, including every degree up to 8."""
    bits = (*range(9), 16, 32, 64, 128)
    pairs = {i+j for i, j in product(bits, repeat=2)}
    triples = {i+j+k for i, j, k in product(bits, repeat=3)}
    live = {(i, j, k) for i, j, k in product(bits, repeat=3) if i+j+k == 112}
    require(live == set(permutations((16, 32, 64))), "#854 unexpected triple support")
    for n in range(5):
        target = 129*n + 112
        # The exponent in b^128 is unrestricted, up to this target.
        require(all(target-128*i-j not in pairs
                    for i, j in product(range(target//128+1), range(5))),
                f"#854 pair reaches target {target}")
        possible = {(i, j) for i, j in product(range(n+1), repeat=2)
                    if target-128*i-j in triples}
        require(possible == {(n, n)}, f"#854 leading term not isolated at {target}")
    return len(live)


def frobenius(row, times):
    for _ in range(times):
        row = square(row)
    return row


def top_coefficient(base, top, low, high):
    """Expand the triple product directly in the binary polynomial basis."""
    require((len(base), len(top), len(low)) == (7, 8, 7), "#854 unexpected split lengths")
    require(high == base + frobenius(top, 7)[7:], "#854 high5 decomposition failed")
    value = 0
    for i, j, k in product(range(len(top)), range(len(base)), range(len(low))):
        if (1 << i) + (1 << j) + (1 << k) == 112:
            value ^= mul(top[i], mul(base[j], low[k]))
    require(value, "#854 zero coefficient at degree 112")
    return value


def decoder_outputs(row, start, high, low):
    """Read high followed by low and its successive Frobenius shifts."""
    outputs = []
    for col in [high] + [frobenius(low, j) for j in range(len(row)-1)]:
        value = 0
        for i, x in enumerate(row, start):
            value ^= mul(x, col[i] if i < len(col) else 0)
        outputs.append(value)
    return outputs


def grid_margins(shape, gaps, bases, cost, height, period):
    """Check grid's disjoint intervals, largest degree and strict dimension surplus."""
    m, n, ell, k, r = shape
    d, t, v = gaps
    require(0 < r <= period, "#854 invalid grid multiplicity")
    starts = sorted(i*d+j*t+a*v for i, j, a in product(range(m+1), range(n+1), range(ell+1)))
    require(all(x+k < y for x, y in zip(starts, starts[1:])), "#854 overlapping grid intervals")
    high = m*bases[0] + n*bases[1] + ell*bases[2] + starts[-1] + k
    degree = (height+1)*r - high
    count = len(starts)*(k+1) - ((m+ell)*cost+k+1)*r
    require(min(degree, count) > 0, "#854 nonpositive grid margin")
    return degree, count


def grid_cases(period, size, d, t):
    """JGrid52 price branches, numbered by grid call in source order.

    Enumerate every offset allowed by the five step lemmas, even if the
    polynomial producing it cannot exist. Return row, cost, axis multiplier, V.
    """
    if period == 256:
        mid = size <= 6528
        first, cost = (0, 50) if mid else (4, 70)
        if t == 128:
            yield first, cost, 0, 0
        elif mid and t == 4096:
            if d >= 3:
                return  # Frame.smallSquare, handled separately
            for v in range(32, 7937):
                if v <= 3840 or v >= 4352:
                    yield first + (1 if v <= 255 else 2), 20, 2, v
        elif not mid and t == 8192:
            for v in range(64, 7937):
                yield first + (1 if v <= 255 else 2), 38, 1, v
        else:
            yield first+3, cost, 0, 0
    elif t == 1024 and d == 0:
        for v in (*range(32, 513), 1536):
            yield 10, 2, 4, v
    elif t == 1024 and d == 1:
        yield 11, 4, 0, 0
    elif t == 2048 and d < 4:
        for v in range(64, 3585):
            if v <= 1536 or v >= 2560:
                yield 15 if v <= 511 else 16, 10, 2, v
    elif t == 4096:
        for v in range(64, 3585):
            yield 20 if v <= 511 else 21, 12, 1, v
    else:
        row, cost = {256: (8, 18), 512: (9, 19), 1024: (12, 18), 1536: (13, 17),
                     2048: (14, 16), 2560: (17, 15), 3072: (18, 14), 3584: (19, 13),
                     4608: (22, 11), 5120: (23, 10)}[t]
        yield row, cost, 0, 0


def check_grids(text):
    """Replay the integer cuts, conditional on Frame.top and the offset lemmas."""
    rows = re.findall(r"apply grid u (?:v|\(flat S\)) (?:w|\(flat S\)) ((?:\d+ ){5})_", text)
    shapes = [tuple(map(int, row.split())) for row in rows]
    require(len(shapes) == 24, "#854 expected 24 grids")
    seen = set()
    grids = squares = 0
    min_degree = min_count = None
    for period, width, bound in [(256, 8192, 9215), (512, 4096, 5375)]:
        for d, p in product(range(bound//period + 1), repeat=2):
            size = max(period*d + period//2, period*p)
            if size > bound:
                continue
            t = size - period*d
            if period == 256:
                if 6528 < size < 8192:
                    continue
                height = (3*size+11880-64*d)//6 if size <= 6528 else (8900+size)//3
                if size <= 6528 and t == 4096 and d >= 3:
                    cost = d + p
                    k = 3*cost
                    require(d+max(d, p) <= cost and 3 <= period and k < size and size+k < d+width
                            and d+width+size+k < 3*(height+1)
                            and 3*(cost+k+1) < 4*(k+1), "#854 small square failed")
                    squares += 1
                    continue
            else:
                if 4352 < size < 4608:
                    continue
                height = (size + (680 if size <= 4352 else 520))//2
            for row, cost, mult, v in grid_cases(period, size, d, t):
                if mult:
                    require(p < (32 if row in (1, 2, 10) else 64), "#854 invalid step degree")
                require(d+max(d, p) <= cost, f"#854 insufficient packed degree in row {row}")
                degree, count = grid_margins(
                    shapes[row], (width, t, v), (d, period*d, d+mult*period*d),
                    cost, height, period)
                min_degree = degree if not grids else min(degree, min_degree)
                min_count = count if not grids else min(count, min_count)
                grids += 1
                seen.add(row)
    require(seen == set(range(24)), "#854 uncovered grid")
    return {"grids": len(seen), "grid_cases": grids, "small_squares": squares,
            "min_degree_margin": min_degree, "min_count_margin": min_count}


def check_binary52(repo):
    polys = terminal_polynomials(repo, 854)
    top = source(repo, 854, "JTop52")
    grid = source(repo, 854, "JGrid52")
    for text, names in [(top, ("base52", "top52")), (grid, ("vec6", "bigVec6", "vec7", "w7"))]:
        for name in names:
            row, = re.findall(rf"^(?:private )?def {name}:List BF64:=\[([^]]+)\]$", text, re.M)
            polys[name] = coeffs(row)
    value = top_coefficient(polys["base52"], polys["top52"], polys["low5"], polys["high5"])
    decoders = {}
    for name, start, j in [("vec6", 5, 6), ("bigVec6", 6, 6), ("vec7", 5, 7), ("w7", 6, 7)]:
        out = decoder_outputs(polys[name], start, polys[f"high{j}"], polys[f"low{j}"])
        require(out == [1] + [0]*(j+1-start), f"#854 decoder mismatch for {name}")
        decoders[name] = out
    return {"coefficient_112": value, "triple_terms": bit_obstruction(),
            "decoders": decoders, **check_grids(grid)}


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


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("repo", type=Path, help="local companion clone with pull refs")
    parser.add_argument("--pr", action=_SingleValueAction, type=int, choices=sorted(HEADS), help="replay a single pinned PR")
    args = parser.parse_args()
    reports = {}
    selected = HEADS if args.pr is None else [args.pr]
    for pr in selected:
        if pr == 850:
            result = check_sphere(args.repo)
        elif pr == 853:
            result = check_minors(args.repo)
        elif pr == 854:
            result = check_binary52(args.repo)
        else:
            result = check_windows(args.repo, pr)
        reports[pr] = {"head": HEADS[pr], **result}
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
