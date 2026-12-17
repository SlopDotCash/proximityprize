#!/usr/bin/env python3
"""Independent integer replay of both occupancy weight branches.

The JSON provides choices, not trusted inequalities. Lean checks the same
complete cover with kernel reduction and proves its operational consequence.
"""

import json
from math import comb
from pathlib import Path
import resource
import probe_integer_quadratic_quarter as old
from probe_fixed_hasse_population import jet_room
from probe_received_line_cofactor_quarter import decode

resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
N, D, BUDGET = 2**30, 2**28 - 1, 2**31
HERE = Path(__file__).resolve().parent


def ceildiv(a, b):
    return -(-a // b)


def price_data(W, debt, b, e, jet, p):
    s, a, r, gap = jet
    contact = max(0, W + e * b - debt)
    zeta = min(b - 1, contact // N)
    A = max(0, (2 * b - 2) * W - b * (b - 1) * D)
    save = max(0, 2 * zeta * contact - N * (zeta * (zeta + 1) + 1))
    rem = max(0, A - save)
    den = ceildiv(gap, comb(s + 2, 2) - p * comb(r + 2, 2))
    C = (4 * b - 2 + 2 * s * b) * den + a * (2 * b - 1) * N + s * (4 * rem * (b - 1) + 2 * W)
    K = (b * (b - 1) + s * b * (b + 1)) * den + a * b * (b - 1) * N + 2 * s * rem * b * (b - 1)
    return A, rem, den, C, K


def direct_price(W, debt, b, e, jet, p, m):
    s, a, r, gap = jet
    # Literal natural-number expression, independently arranged from the affine form.
    Delta = debt + (N - e - D) * b
    R = max(0, (N - D) * b + W - Delta)
    z = min(b - 1, R // N)
    G = max(0, (2 * b - 2) * m - b * (b - 1))
    A = max(0, (2 * b - 2) * W - b * (b - 1) * D)
    E = max(0, 2 * z * R - N * (z * (z + 1) + 1))
    den = (gap - 1) // (comb(s + 2, 2) - p * comb(r + 2, 2)) + 1
    bez = m * (m - 1) - max(0, m - b) * max(0, m - b - 1)
    return (
        G + 2 * b * m + s * bez + (a * (G + m) * N + s * (2 * max(0, A - E) * G + 2 * W * m)) // den
    )


def main(half=False):
    global D
    D = 2 ** (29 if half else 28) - 1
    old.D = D
    decode.__globals__["D"] = D
    w = json.loads(
        (
            HERE
            / (
                "received_line_occupancy_half_certificate.json"
                if half
                else "received_line_occupancy_certificate.json"
            )
        ).read_text()
    )
    e, c, H, J = (w[k] for k in ("e", "c", "H", "J"))
    t = N - e
    if not half:
        assert t >= 2 * D and 2 * N <= 3 * (e + D)
    assert c == t - e // H and H > 0 and D < t and N * D < t * t and N + 2 * D < 3 * c
    assert N < ceildiv(J * c * c, c + (J - 1) * D)
    caps = [
        max([old.head_mass(N, e, D, c, j) for j in range(J) if min(j, w["pmax"]) == p], default=0)
        for p in range(w["pmax"] + 1)
    ]
    assert caps == w["caps"]
    rows = interior = old_failures = 0
    peak = (0, 0, 0)
    critical = None
    for p, (pr, co, L, levels, codes, als, bes) in enumerate(
        zip(w["prims"], w["comps"], w["Ls"], w["levels"], w["jet_codes"], w["alphas"], w["betas"])
    ):
        M = co[2]
        assert H <= L and pr[1] * M + co[1] * pr[2] <= L
        assert 1 <= M < L + 1 and old.lin_gap(N, D, t, M, L)
        for sh, env in zip((pr, co), w["envelopes"][p]):
            assert old.room(sh, env, N, D, t, c, p)
            assert old.room(sh, env, N, D, t, c, p, closed=True)
        Wq = old.weight(pr, t, D, p) - 1
        assert len(codes) == len(als) == len(bes) == pr[1] + 1
        for l in range(pr[1] + 1):
            alpha, beta = als[l], bes[l]
            assert beta >= L and len(codes[l]) == l + 1
            cost = caps[p] + pr[2] + alpha * M + beta * l
            assert cost <= w["bound"] <= BUDGET
            peak = max(peak, (cost, p, l))
            Wparent_loss = max(0, Wq + e * l - (pr[0] * N - pr[3] * p * c))
            for b in range(2, l + 1):
                W = max(0, Wq - (l - b) * D)
                uu, vv, lc, kc, bb, splitden = w["configs"][p]
                assert kc > 0 and lc * D <= bb
                if vv == 0:
                    assert (lc, kc, bb) == ((0, 1, 0) if half else (1, 2, t - D))
                else:
                    rr = p - 1
                    assert uu <= vv and kc == (vv - uu) * (uu + vv + 1)
                    assert lc + kc == 2 * (vv - uu) * rr
                    assert bb + rr * (rr - 1) * D + vv * (vv + 1) * N == kc * e + 2 * vv * rr * c
                S = (l - b) * (bb - lc * D)
                k = min(max(0, W - b * D), S // splitden)
                assert (l - b) * D + k <= Wq and lc * k <= S
                jet = decode(codes[l][b], p, t, c)
                s, a, r, gap = jet
                assert jet_room(s, a, p, r, c, t - c, gap, N, D, t)
                for branch, (WW, TT) in enumerate(
                    ((W - k, Wparent_loss), (W, max(0, Wparent_loss - (S - lc * k) // kc)))
                ):
                    A, rem, den, C, K = price_data(WW, TT, b, e, jet, p)
                    assert den > 0 and M * (M - 1) <= max(A, b)
                    low = old.fallback(levels, t, WW, s * (s - 1), b) if b <= s * (s - 1) else 0
                    assert low <= (alpha + beta) * b
                    for m in (b, M):
                        assert C * m <= den * (alpha * m + beta * b) + K, (p, l, b, branch, m)
                    for m in sorted(
                        {
                            b,
                            M,
                            (M + b) // 2,
                            max(b, min(M, s * (s - 1))),
                            max(b, min(M, s * (s - 1) + 1)),
                        }
                    ):
                        direct = direct_price(WW, TT, b, e, jet, p, m)
                        assert direct == (C * m - K) // den
                        assert direct <= alpha * m + beta * b
                        interior += 1
                    rows += 1
                _, _, den, C, K = price_data(W, Wparent_loss, b, e, jet, p)
                if C * M > den * (alpha * M + beta * b) + K:
                    old_failures += 1
                    if critical is None:
                        critical = (ceildiv(C * M - K, den), alpha * M + beta * b)
    char = max((2 * pr[1] - 2) * (old.weight(pr, t, D, p) - 1) for p, pr in enumerate(w["prims"]))
    assert char == w["char"]
    assert peak[0] == w["bound"]
    if not half:
        assert old_failures > 0
    print(
        f"endpoint={e}; cap={peak[0]}; budget={BUDGET}; slack={BUDGET - peak[0]}; peak(p,l)={peak[1:]}"
    )
    print(
        f"branches={rows}; independent price/interior checks={interior}; old rows failing same allocation={old_failures}"
    )
    print(f"old active-row numerator ceiling versus allocation={critical}; characteristic>{char}")


if __name__ == "__main__":
    main()
