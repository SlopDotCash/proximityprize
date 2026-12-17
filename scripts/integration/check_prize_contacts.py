#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay local arithmetic from https://github.com/proximity-prize/proximity-prize.

KoalaBear: jonashertner's TriNodeRank24T (#843), MasterBridge7000 and
Anchor25QCertBanks (#849, #851, #852). Binary: RKursatV's Sphere51 (#850)
and patternrecognition9-del's JointBase51 and JointMinor51 (#853).
Reads pinned Git blobs. Neither executes submissions nor verifies Lean proofs.
"""

import argparse
import json
import os
import re
import subprocess
import sys
from functools import cache
from itertools import accumulate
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
}


def source(repo, pr, stem):
    track = "SubmissionBinaryLower" if pr in (850, 853) else "SubmissionLower"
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


def check_minors(repo):
    rows = source(repo, 853, "GroupOfTerminalFieldSplit1044") + source(
        repo, 853, "GroupOfTerminalJetRank9144")
    polys = {k: coeffs(v) for k, v in re.findall(r"def ((?:low|high)[567]):List BF64:=\[([^]]+)\]", rows)}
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="local companion clone with pull refs")
    args = parser.parse_args()
    reports = {}
    for pr, head in HEADS.items():
        if pr == 850:
            result = check_sphere(args.repo)
        elif pr == 853:
            result = check_minors(args.repo)
        else:
            result = check_windows(args.repo, pr)
        reports[pr] = {"head": head, **result}
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
