#!/usr/bin/env python3
"""Exact independent checks of the joint prefix and quadratic terminal formulas.

No sourceCount calculation or endpoint certification is performed. The optional
production replay compares rank sums against the independent C++ grade-interval
summation in third_joint_tapered_count.cpp, using the four actual tapered schedules.
"""

from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic


def progression(m, d, n):
    assert d > 0
    q = min(n, (m + d - 1) // d)
    return q * m - d * q * (q - 1) // 2


def scalar_slice(m, n, a, q):
    p = min(n, q + 1, a // 3 + 1)
    r = min(n - p, max(0, a + 1 - 2 * q - p))
    return (
        progression(m, 4, p)
        + progression(max(0, m - 2 * p - 2 * q), 2, r)
        + progression(max(0, m - p - r - a), 1, n - p - r)
    )


def fixed_allowance(i, j, z, q):
    return min(3 * z, z + i + j, (6 * z + 3 * i) // 4, z + 2 * q, z + q + i // 2)


def triples(w, k):
    for l in range(min(k, w // 3) + 1):
        for j in range(min(k - l, (w - 3 * l) // 2) + 1):
            for i in range(w + 1 - 3 * l - 2 * j):
                yield i, j, l


def row(m, w, k, n, l):
    return sum(
        scalar_slice(
            m,
            max(0, n - i - j - l),
            fixed_allowance(i, j, w - i - 2 * j - 3 * l, k - j - l),
            k - j - l,
        )
        for j in range(min(k - l, (w - 3 * l) // 2) + 1)
        for i in range(w + 1 - 3 * l - 2 * j)
    )


def rank_prefix(m, w, k, n):
    return sum(row(m, w, k, n, l) for l in range(min(k, w // 3) + 1))


def direct(m, t, w, k):
    # Independent literal enumeration of the original seven resource bounds.
    total = 0
    for i, j, l in triples(w, k):
        if i + j + l > t:
            continue
        s, z, q = t - i - j - l, w - i - 2 * j - 3 * l, k - j - l
        g = min(3 * s, 3 * z, z + i + j, (6 * z + 3 * i) // 4, s + 2 * q, z + 2 * q, z + q + i // 2)
        total += max(0, m - s - g)
    return total


def two_slope(h, q, n):
    p = min(n, q + 1)
    return progression(h, 4, p) + progression(max(0, h - 2 * p - 2 * q), 2, n - p)


def terminal(m, t, w, k):
    return sum(
        two_slope(max(0, m + w - t - j - 2 * l), k - j - l, w + 1 - 3 * l - 2 * j)
        for l in range(min(k, w // 3) + 1)
        for j in range(min(k - l, (w - 3 * l) // 2) + 1)
    )


def controls():
    cases = [0] * 5
    for m in range(19):
        for d in range(1, 10):
            for n in range(21):
                assert progression(m, d, n) == sum(max(0, m - d * s) for s in range(n))
                cases[0] += 1
    for m in range(13):
        for n in range(14):
            for a in range(26):
                for q in range(9):
                    assert scalar_slice(m, n, a, q) == sum(
                        max(0, m - s - min(3 * s, s + 2 * q, a)) for s in range(n)
                    )
                    assert two_slope(m, q, n) == sum(
                        max(0, m - 4 * z, m - 2 * q - 2 * z) for z in range(n)
                    )
                    cases[1] += 1
    for m in range(6):
        for w in range(8):
            for k in range(9):
                total = 0
                for n in range(12):
                    assert rank_prefix(m, w, k, n) == total
                    assert rank_prefix(m, w, k, min(n, m + w)) == total
                    total += direct(m, n, w, k)
                    cases[2] += 1
    for m in range(13):
        for w in range(13):
            for k in range(w + 2):
                for t in range(w, m + w + 3):
                    if 2 * max(0, m + w - t) <= w:
                        assert terminal(m, t, w, k) == direct(m, t, w, k)
                        cases[3] += 1
    # Arbitrary, generally nonmonotone schedules; all constant segment identities.
    for seed in range(10):
        for n in range(13):
            w = [(13 * t + seed) % 8 for t in range(n)]
            k = [(t * t + seed) % 6 for t in range(n)]
            cuts = [0] + [t for t in range(1, n) if (w[t], k[t]) != (w[t - 1], k[t - 1])] + [n]
            actual = sum(direct(seed, t, w[t], k[t]) for t in range(n))
            expected = sum(
                rank_prefix(seed, w[a], k[a], b) - rank_prefix(seed, w[a], k[a], a)
                for a, b in zip(cuts, cuts[1:])
                if a < b
            )
            assert actual == expected
            cases[4] += 1
    # Dropping either terminal guard is unsound. Preserve explicit counterexamples.
    missing = {}
    for m in range(1, 10):
        for w in range(1, 10):
            for t in range(m + w + 1):
                guards = (w <= t, 2 * max(0, m + w - t) <= w)
                if guards not in ((True, False), (False, True)) or guards in missing:
                    continue
                for k in range(w + 1):
                    a, b = direct(m, t, w, k), terminal(m, t, w, k)
                    if a != b:
                        missing[guards] = (m, t, w, k, a, b)
                        break
    assert (True, False) in missing and (False, True) in missing
    print("controls progression/slice/prefix/terminal/schedule:", cases, flush=True)
    print("guard counterexamples (m,t,W,K,canonical,terminal):", missing, flush=True)


def production():
    from replay_graded_layers import PROFILES

    caps = {2: 152, 4: 194, 8: 231, 16: 271}
    expected = {2: 131780834200, 4: 174736946236, 8: 262140585147, 16: 409401473708}
    root = Path(__file__).resolve().parents[2]
    with TemporaryDirectory(prefix="joint-prefix-", dir="/tmp") as tmp:
        exe = Path(tmp) / "interval"
        run(
            [
                "g++",
                "-O2",
                "-std=c++17",
                str(root / "scripts/probes/third_joint_tapered_count.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        for den, _, m, v, _, _, _, bands, *_ in PROFILES:
            begin = monotonic()
            k, h, w = caps[den], bands[1][0], bands[0][1]
            widths = [
                next(width for start, width in reversed(bands) if start <= t) for t in range(v + 1)
            ]
            assert all(
                widths[t] <= t and 2 * max(0, m + widths[t] - t) <= widths[t]
                for t in range(h, v + 1)
            )
            p = rank_prefix(m, w, k, h)
            tail = sum(terminal(m, t, widths[t], k) for t in range(h, v + 1))
            data = f"{m} {v} {k} {len(bands)}\n" + "".join(f"{a} {b}\n" for a, b in bands)
            independent = list(
                map(
                    int,
                    run(
                        [str(exe), "interval"],
                        input=data,
                        text=True,
                        capture_output=True,
                        check=True,
                    ).stdout.split(),
                )
            )[2]
            assert p + tail == independent == expected[den]
            first = terminal(m, h, widths[h], k)
            print(
                f"1/{den}: prefix={p} tail={tail} rank={p + tail} row0={row(m, w, k, h, 0)} "
                f"first_terminal={first} seconds={monotonic() - begin:.3f}",
                flush=True,
            )


def emit_kernel_sample(path):
    """Emit a production row in blocks of 16, plus one nonzero terminal grade."""
    lines = [
        "import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks",
        "import ArkLib.Research.ProximityGap.Frontier.ThirdJointTerminalCount",
        "set_option autoImplicit false",
        "set_option maxRecDepth 1000000",
        "namespace ProximityGap.ThirdJointKernelSample",
        "open ThirdJointPrefixBlocks",
    ]
    cuts = list(range(0, 273, 16))
    values = []
    for bidx, (a, b) in enumerate(zip(cuts, cuts[1:])):
        value = sum(
            scalar_slice(
                526, 1600 - i - j, fixed_allowance(i, j, 631 - i - 2 * j, 271 - j), 271 - j
            )
            for j in range(a, b)
            for i in range(632 - 2 * j)
        )
        values.append(value)
        lines += [
            f"private theorem piece_{bidx} : block 526 631 271 1600 0 {a} {b} = {value} := by",
            "  decide +kernel",
        ]
    assert sum(values) == 4910306478
    lines += [
        "/-- Largest initial positive-jet row, checked with bounded-size blocks. -/",
        "theorem sixteenth_row : ThirdJointPrefixCount.row 526 631 271 1600 0 = 4910306478 := by",
        "  have h0 : block 526 631 271 1600 0 0 0 = 0 := rfl",
    ]
    cumulative = 0
    for bidx, ((a, b), value) in enumerate(zip(zip(cuts, cuts[1:]), values)):
        cumulative += value
        lines += [
            f"  have h{bidx + 1} : block 526 631 271 1600 0 0 {b} = {cumulative} :=",
            f"    advance (by decide : {a} ≤ {b}) h{bidx} piece_{bidx}",
        ]
    lines += [
        "  rw [ThirdJointPrefixBlocks.row_eq_block]",
        f"  exact h{len(values)}",
        "/-- A nonzero terminal grade of the actual half-rate schedule. -/",
        "theorem half_terminal : ThirdJointTerminalCount.terminal 598 775 352 152 = 5282932 := by",
        "  decide +kernel",
        "#print axioms sixteenth_row",
        "#print axioms half_terminal",
        "end ProximityGap.ThirdJointKernelSample",
    ]
    path.write_text("\n".join(lines) + "\n")
    print("Kernel sample written to", path, flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--small-only", action="store_true")
    parser.add_argument(
        "--emit-kernel-sample",
        type=Path,
        metavar="PATH",
        help="write a Lean kernel timing sample instead of running production replay",
    )
    args = parser.parse_args()
    controls()
    if args.emit_kernel_sample:
        emit_kernel_sample(args.emit_kernel_sample)
    elif not args.small_only:
        production()
