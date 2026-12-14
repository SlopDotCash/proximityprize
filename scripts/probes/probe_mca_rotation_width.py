"""Integer checks for the rotation and coefficient bounds in mca-half-turn.md."""

from fractions import Fraction

from probe_mca_half_turn import P, require

M = 2**22
G = 2453
N = 254 * M


def check_distance():
    lower = 4*M + 2 - (G-1) - 1802
    width = 140
    slots = 3418*G + 3420*(width-1)
    require(lower - 4*128*G == 15517028, "short orbit")
    require(slots == 8859734, "slot count")
    endpoint = 14639388
    require(2*endpoint < N, "monotonicity")
    margin = 4*(width-1)*N*lower - width*N*slots - 4*width*endpoint*(N-endpoint)
    require(margin == 311219532544, "long orbit")
    print("minimum symmetric difference", endpoint+1)


def check_span(g, extras, moved):
    print("group size", g)
    for r in (2, 4, 8, 16, 32):
        loss = 2*r*g + extras - g
        require(loss < 2*(M//r), "more than one extra root")
        require(P**(7*r//2-1) > (132*r+2)**(64*r), "cyclotomic determinant")
    print("five determinant inequalities verified")
    for lo, hi in ((64, 64), (128, 512), (1024, 1024), (2048, M)):
        roots = 132*M + g - min(2*M+1, 2*hi*g + extras)
        for s in (1, 2):
            frac = Fraction(s, lo)
            require(frac < Fraction(roots, N) < 1, "monotonicity range")
            overlaps = roots*(Fraction(roots, N) - frac)/(1-frac)
            bound = (overlaps - 2*moved)/M
            require(bound > (Fraction(133, 2) if s == 1 else 66), "frequency width")
            print("r from", lo, "through", hi, "s", s, "lower bound in thousandths",
                  1000*bound // 1)


if __name__ == "__main__":
    check_distance()
    check_span(G, G+1802, G-1)
    check_span(2452, 2448+2773, 1388)
