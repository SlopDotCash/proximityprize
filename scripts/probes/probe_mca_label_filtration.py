#!/usr/bin/env python3
"""Exact counts and a finite dependent-column test for mca-label-filtration.md."""

from itertools import permutations
from math import comb, prod

from probe_mca_private_subsets import B, P
from probe_mu64_unit_lattice import require

N = 2**30
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
K = N//2-1
A = 132*2**22+2451
PROFILES = [
    (22, 515, 775681, 500), (23, 170, 22169, 165),
    (24, 103, 7991, 100), (25, 72, 5831, 70),
    (26, 52, 2890, 51), (27, 43, 481, 42),
    (28, 39, 296, 38), (29, 36, 907, 35), (30, 35, 148, 34),
]


def profile(h, r, d, a):
    layers = [(d+1-j)*comb(j+h-1, h-1) for j in range(r+1)]
    count = sum(layers)
    light = sum(c*max(0, a-j) for j, c in enumerate(layers))
    height = sum(c*j for j, c in enumerate(layers))

    def widths(t):
        return (d+1)*comb(h+t, h+1)-h*comb(h+t, h+2)

    require(light == widths(a), "low rank integral")
    require(height == r*count-widths(r), "degree integral")
    require(count == (d+1)*comb(h+r, h)-h*comb(h+r, h+1), "layer count")
    require(a <= r <= d and a*A > r*K, "coefficient slots are positive")
    require((count < B) == (h != 22), "scope of population test")
    require(light == sum((a-b)*(d+1-b)*comb(h+b-1, h-1)
                         for b in range(a)), "local Taylor equations")
    surplus = a*A*count-N*light-K*height
    require(surplus > 0, "positive surplus")
    peak = a*(A-K)
    missing = (surplus+peak-1)//peak
    require(all(a*A-N*max(0, a-j)-K*j <= peak for j in range(r+1)), "peak")
    return count, light, height, missing


def numerical():
    # All comparisons use the weaker agreement score.
    drops = []
    for h in range(31, 62):
        d = (N-A)//((h+1)*(A-K)-(N-K))+1
        require(profile(h, 1, d, 1)[-1] >= 1, "linear step")
        drops.append(d-1)
    require(drops[0] == 6628 and sum(drops) == 6739, "linear exceptions")
    require(profile(23, 284, 6066, 276) == (
        154080119321526960740272862278303146900,
        946356961029069734868935447556051477564,
        41931757635823601251767138291726243533256,
        3567783310128935882504892085814771484), "codimension")
    require(profile(23, 176, 2251, 171)[:2] == (
        1605722003059390937811725400675000,
        6185918496734138232892799597200464), "Lean 23")
    for args in PROFILES:
        _, _, _, missing = profile(*args)
        print("profile", args, "independent relations at least", missing)
    fiber = prod(r for _, r, _, _ in PROFILES)
    require(fiber == 71339953662432000, "fiber accounting")
    require(B == P_BLS // 2**128, "BLS prime")
    require((B+1)*61*fiber < P_BLS, "base field projection")
    require(N*K**21 > (A+1)**22 and N*K**22 < A**23, "asymptotic transition")
    print("maximum fiber degree", fiber)


def determinant(rows):
    orders = list(permutations(range(len(rows))))
    return sum((-1)**sum(a > b for j, a in enumerate(order) for b in order[j+1:])
               * prod(row[j] for row, j in zip(rows, order)) for order in orders) % P


def dependent():
    # The rejected column g=f/X has a pole in its expression in the
    # chosen basis at 0. Translating the selected product f*g by g -> g-1
    # needs the earlier column f. Translating f -> f-1 needs g itself.
    # The determinant equality is an identity even at the pole.
    rows = lambda x, a, b: [
        [1, x*i-a, (x*i-a)*(i-b)] for i in (1, 3, 5)
    ]
    for x in range(P):
        want = 16*x*x % P
        require(determinant(rows(x, 0, 0)) == want, "initial determinant")
        for a, b in [(1, 0), (9, 2), (0, 3)]:
            require(determinant(rows(x, a, b)) == want, "pole in basis reduction")
    print("All 291 translated determinants passed, including at the pole")


if __name__ == "__main__":
    numerical()
    dependent()
