#!/usr/bin/env python3
"""Check the conjugate rank bounds and the small integer lift estimates."""
from fractions import Fraction as F
from math import comb

from probe_mu64_unit_lattice import require
from probe_padded_deep_mca import BLS as P

L = P//2**128 - 40


def compare(n, omitted, deficiencies):
    """Use twice the exponents throughout, including for odd minors."""
    phi = n//2
    loss = sum(max(d-omitted, 0) for d in deficiencies)
    require(len(deficiencies) == phi and n & (n-1) == 0, "dyadic orbit")
    lower = 2*254*loss
    upper = phi*((n-omitted)*(n.bit_length()-1) + 148*(n//2-omitted))
    require(P > 2**254 and lower > upper, "height")
    print(n, "orbit, total loss", loss, "twice the bit bounds", lower, ">", upper)


def fourier():
    small = {1, 3, 4, 6}
    compare(8, 1, [len(small & {(c+r) % 8 for c in small}) for r in range(1, 8, 2)])
    mid = {1, 3, 5, 7, 8, 10, 12, 14}
    examples = {1: set(), 3: {3, 4, 5, 8, 9, 10},
                5: {2, 3, 5, 6, 8, 9}, 7: set(range(1, 9))}
    loss = []
    for s, sites in examples.items():
        require(sites <= {(s*c) % 16 for c in mid}, "conjugate subset")
        size = len({(c+i) % 16 for c in sites for i in range(3)})
        loss.extend([2*len(sites)-size]*2)
    compare(16, 0, loss)
    big = set(range(1, 64, 2)) | set(range(64, 128, 2))
    require({127-x for x in big} == big, "reflection")
    require({(c+1) % 128 for c in big-{63}}.isdisjoint(big | {0}) and
            {(c+2) % 128 for c in big-{63}} - big == {0}, "identity minor")
    loss = []
    for r in range(1, 64, 2):
        def shift(c, j, r=r):
            return (c+j*r) % 128

        if r < 32:
            pairs = [(c, shift(c, 1)) for c in big if shift(c, 1) in big and
                     shift(c, 2) not in big and shift(c, 3) in big]
            require(len({c for pair in pairs for c in pair}) == 2*len(pairs),
                    "disjoint column pairs")
            d = len(pairs)
        else:
            rows = {shift(c, j) for c in big for j in (1, 2)} - big
            d = 64-len(rows)
        require(d >= min(r, abs(64-2*r)), "shift loss")
        loss.extend([min(r, abs(64-2*r))]*2)
    compare(128, 1, loss)


def sphere(n, r, d, target):
    v = comb(n, r)
    num = F(L*L*v, 2**n)*(d-F(2*r*(n-r), n)) - d*L
    den = sum(comb(r, i)*comb(n-r, i)*4**i*(d-2*i) for i in range(d//2+1))
    require(num > (target-1)*den, "sphere ratio")
    print("Projected length", n, "multiplicity at least", target)


def surface():
    n, r, d = 255, 32, 58
    v = comb(n, r)
    total = F(L*L*v*v, 2**n)*(d-F(2*r*(n-r), n)) - d*L*v
    incidence = shared = early = 0
    for i in range(1, 29):
        count = comb(n, 2*i)*comb(2*i, i)
        w = (d-2*i)*comb(2*i, i)*comb(n-2*i, r-i)
        incidence += (i-1)*count*w
        shared += comb(127, i)*2**i*w
        if i <= 14:
            early += count*w
        elif i == 15:
            top = w
        else:
            require(w <= top, "individual weights")
    require(total > shared and 2*incidence < 2**59*total and
            incidence**2 < 2**116 * total * (total-shared), "incidence estimates")
    require(total-early > top*2**154, "population")
    print("Stationary and pair estimates passed")


def compression():
    for d in range(1, 39):
        b = 16*(255-d)+4
        for r in range(1, d):
            sq = (r+1)*F(255*(r+1), 4*r)**r*b**r
            require(sq < 2**664 and sq < P**4, "rank drop")
            if r == d-2:
                require(2*sq*b < P**2 * 2**150, "diameter")
    print("All compressed determinant and diameter bounds passed")


if __name__ == "__main__":
    sphere(216, 21, 40, 2)
    sphere(208, 19, 36, 5281)
    surface()
    compression()
    fourier()
