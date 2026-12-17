#!/usr/bin/env python3
"""Exact comparison of Gabizon ePrint 2026/2048 agreement constant against
SponsorRegimeBracketV3.blsListFloor radii.

Gabizon Thm 1: RS of rate rho, length n, over F with char p > max{d,k},
  |agree_alpha(RS_k, x, y)| <= C*n,
where (Lemma 4.5) the interpolation succeeds for any alpha in (alpha*, sqrt(rho))
with
  g(alpha) = alpha^2/rho - 1 + 3*(1-alpha)^2 / (4*(2-rho)) > 0,
and the paper's concrete choice is
  alpha_concrete(rho) = sqrt(rho) * (1 - (1-sqrt(rho))^2 / 8).
alpha* is the smaller root of g(alpha)=0 : the method's best (smallest) agreement,
giving the LARGEST relative radius 1-alpha this technique can prove.

A beyond-Johnson *list* radius R corresponds to agreement alpha = 1 - R.
blsListFloor stores relative radii. Gabizon beats a floor iff his provable radius
(1 - alpha) exceeds the floor radius, i.e. alpha < 1 - floor_radius.
"""
import argparse
from fractions import Fraction as Fr
import math

# SponsorRegimeBracketV3.blsListFloor relative radii, rates 1/2,1/4,1/8,1/16
FLOORS = {
    Fr(1, 2):  0.3207,
    Fr(1, 4):  0.5500,
    Fr(1, 8):  0.7016,
    Fr(1, 16): 0.8009,
}


def alpha_concrete(rho):
    sr = math.sqrt(rho)
    return sr * (1 - (1 - sr) ** 2 / 8)


def g(alpha, rho):
    return alpha ** 2 / rho - 1 + 3 * (1 - alpha) ** 2 / (4 * (2 - rho))


def alpha_star(rho):
    # g(alpha) = A*alpha^2 - 2B*alpha + (B-1), A=1/rho, B=3/(4(2-rho))
    A = 1.0 / rho + 3.0 / (4 * (2 - rho))
    B = 3.0 / (4 * (2 - rho))
    Cc = B - 1
    disc = B * B - A * Cc
    if disc < 0:
        return None
    r1 = (B - math.sqrt(disc)) / A
    r2 = (B + math.sqrt(disc)) / A
    # g is an upward parabola (A>0): g>0 outside the roots. sqrt(rho) sits just
    # above the LARGER root, so the feasible band is (larger_root, sqrt(rho)).
    # The method's best (smallest) agreement is therefore the LARGER root.
    return max(r1, r2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    print(f"{'rate':>6} {'rho':>7} {'sqrt_rho':>9} {'J_radius':>9} "
          f"{'a_conc':>8} {'R_conc':>8} {'a_star':>8} {'R_star':>8} "
          f"{'floor_R':>8} {'floor_a':>8} {'beats?':>8}")
    for rho, floor_R in FLOORS.items():
        rf = float(rho)
        sr = math.sqrt(rf)
        Jr = 1 - sr            # Johnson relative radius
        ac = alpha_concrete(rf)
        astar = alpha_star(rf)
        Rc = 1 - ac            # Gabizon concrete radius
        Rs = 1 - astar         # Gabizon best-possible radius
        floor_a = 1 - floor_R  # floor agreement
        beats = Rs > floor_R   # even best reach beats the floor?
        rate = f"1/{int(1/rho)}"
        print(f"{rate:>6} {rf:>7.4f} {sr:>9.5f} {Jr:>9.5f} "
              f"{ac:>8.5f} {Rc:>8.5f} {astar:>8.5f} {Rs:>8.5f} "
              f"{floor_R:>8.4f} {floor_a:>8.5f} {str(beats):>8}")

    if args.self_test:
        # g(sqrt_rho) must be >0 ; g(alpha*) ~ 0 ; g(alpha_concrete) >0
        ok = True
        for rho in FLOORS:
            rf = float(rho)
            sr = math.sqrt(rf)
            assert g(sr, rf) > 0, rho
            astar = alpha_star(rf)
            assert abs(g(astar, rf)) < 1e-9, (rho, g(astar, rf))
            assert g(alpha_concrete(rf), rf) > 0, rho
            assert rf < astar < sr, (rho, astar, sr)
        print("\nself-test: PASS (g>0 at sqrt_rho & concrete; g(alpha*)=0; "
              "rho < alpha* < sqrt_rho all rates)")


if __name__ == "__main__":
    main()
