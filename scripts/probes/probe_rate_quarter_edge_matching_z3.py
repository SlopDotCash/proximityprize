#!/usr/bin/env python3
"""Exact extremal census for the overlap-three root-block matching.

A root block of size k-1 in a petal of size k+1 is represented by its
two-element complement, hence by an edge of K_{k+1}.  Compatibility is
injective in each coordinate.  The unequal-slope Plucker argument forbids two
chosen pairs whose left and right edges are both adjacent.
"""

import argparse
import itertools


def solve(v: int) -> None:
    try:
        import z3
    except ModuleNotFoundError:
        raise SystemExit("the edge census requires z3-solver") from None
    edges = list(itertools.combinations(range(v), 2))
    m = len(edges)
    adjacent = [[len(set(e) & set(f)) == 1 for f in edges] for e in edges]
    opt = z3.Optimize()
    x = [[z3.Bool(f"x_{i}_{j}") for j in range(m)] for i in range(m)]

    for i in range(m):
        opt.add(z3.PbLe([(x[i][j], 1) for j in range(m)], 1))
    for j in range(m):
        opt.add(z3.PbLe([(x[i][j], 1) for i in range(m)], 1))

    for i in range(m):
        for ip in range(i + 1, m):
            if not adjacent[i][ip]:
                continue
            for j in range(m):
                for jp in range(j + 1, m):
                    if adjacent[j][jp]:
                        opt.add(z3.Or(z3.Not(x[i][j]), z3.Not(x[ip][jp])))
                        opt.add(z3.Or(z3.Not(x[i][jp]), z3.Not(x[ip][j])))

    total = z3.Sum([z3.If(x[i][j], 1, 0) for i in range(m) for j in range(m)])
    opt.maximize(total)
    if opt.check() != z3.sat:
        raise SystemExit("the solver did not certify a matching optimum")
    model = opt.model()
    selected = [
        (edges[i], edges[j])
        for i in range(m)
        for j in range(m)
        if z3.is_true(model.eval(x[i][j]))
    ]
    print(f"v={v} edges={m} maximum={model.eval(total)} target_4k={4 * (v - 1)}")
    print("selected=" + " ".join(f"{a}->{b}" for a, b in selected))


def construct(m: int) -> None:
    if m < 1 or m % 2 == 0:
        raise ValueError("the a+b,a-b construction requires odd m")
    v = 2 * m
    selected = []
    for a in range(m):
        for b in range(m):
            left = (a, m + b)
            right = ((a + b) % m, m + ((a - b) % m))
            selected.append((left, right))
    if (len({left for left, _ in selected}) != m * m
            or len({right for _, right in selected}) != m * m):
        raise ArithmeticError("matching repeats an edge")
    for i, (left, right) in enumerate(selected):
        for left2, right2 in selected[i + 1 :]:
            if set(left) & set(left2) and set(right) & set(right2):
                raise ArithmeticError("matched edges are adjacent on both sides")
    print(
        f"construction m={m} v={v} size={len(selected)} "
        f"target_4k={4 * (v - 1)} excess={len(selected) - 4 * (v - 1)}"
    )


def _plain_int(value: str) -> int:
    """Parse only a plain signed decimal integer spelling."""
    digits = value[1:] if value.startswith("-") else value
    if not digits or not digits.isascii() or not digits.isdigit():
        raise argparse.ArgumentTypeError(f"invalid plain integer value: {value!r}")
    return int(value)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("v", type=_plain_int, nargs="?")
    parser.add_argument("--construct", type=_plain_int, metavar="ODD_M")
    args = parser.parse_args()
    if args.construct is not None and args.v is not None:
        parser.error("provide v or --construct ODD_M, not both")
    if args.construct is not None and (args.construct < 1 or args.construct % 2 == 0):
        parser.error("--construct requires a positive odd m")
    if args.v is not None and args.v < 2:
        parser.error("v must be at least 2")
    if args.construct is not None:
        construct(args.construct)
    elif args.v is not None:
        solve(args.v)
    else:
        parser.error("provide v or --construct ODD_M")
