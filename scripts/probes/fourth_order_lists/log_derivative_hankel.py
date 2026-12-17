"""Check the branch coefficient and exact conditional section costs for #4788."""
import argparse
from fractions import Fraction as F
from math import ceil, comb

from . import affine_degree_schedule as affine
from . import four_observables as blocks
from . import marked_contact_half as marked


def det(matrix, p):
    """Eliminate without assuming that a principal minor is invertible."""
    rows = [list(row) for row in matrix]
    value = 1
    for i, row in enumerate(rows):
        if not row[i] % p:
            pivot = next((j for j in range(i+1, len(rows)) if rows[j][i] % p), None)
            if pivot is None:
                return 0
            rows[i], rows[pivot] = rows[pivot], rows[i]
            row = rows[i]
            value = -value
        value = value * row[i] % p
        inv = pow(row[i], -1, p)
        for other in rows[i+1:]:
            factor = other[i] * inv % p
            for j in range(i, len(row)):
                other[j] = (other[j] - factor * row[j]) % p
    return value


def moment_checks():
    """Compare the Laurent factorization and rank-one update against elimination."""
    for p in (97, 65537, affine.P_BLS):
        for m in (1, 2, 3, 4, 7, 8, 13, 21, 33):
            assert p > max(5, 2*m)
            coeff = [[comb(2*i, i-j)*pow(4, -i, p) % p if j <= i else 0
                      for j in range(m)] for i in range(m)]
            weights = [1] + [2]*(m-1)
            assert all(sum(x*y for x, y in zip(row, weights)) % p == 1 for row in coeff)
            moments = [[comb(2*(i+j), i+j) * pow(4, -i-j, p) % p for i in range(m)]
                       for j in range(m)]
            for i, row in enumerate(moments):
                for j, entry in enumerate(row):
                    assert sum(x*y*w for x, y, w in zip(coeff[i], coeff[j], weights)) % p == entry
            d = pow(2, -(m-1)*(2*m-1), p)
            assert det(moments, p) == d
            for t in (1, 2, -1, -pow(2*m-1, -1, p)):
                assert det([[x+t for x in row] for row in moments], p) == d*(1+t*(2*m-1)) % p
            # A repeated discriminant has no transverse simple branch.
            for r, v, c, simple in ((1, 1, 18, True), (0, 1, 18, False),
                                    (1, 0, 18, False), (1, 1, F(4, 3), False)):
                b = (F(1, 6)-c*F(1, 8))*v
                assert bool(r * b.numerator % p) == simple
                if simple:
                    assert (2*m-1)*d*pow(b.numerator, m-1, p) % p
        # With a common separant factor, two different contact orders can cancel.
        assert [(g-1-17-h) % p for g, h in ((18, 0), (19, 1))] == [0, 0]
        assert [(g-1-17-h) % p for g, h in ((18, 0), (19, 0))] == [0, 1]
        # S^2 = 4X and S^2 = 4X^3 give only a simple pole in D S/S.
        for degree in (1, 3):
            coeff = degree * pow(2, -1, p) % p
            assert det([[coeff * (-1)**(i+j) for i in range(4)] for j in range(4)], p) == 0
    print("27 Gram and determinant checks, three branch degeneracies")


def inventory(hits):
    """A negative control in the relaxed marked-contact problem, with zero excess."""
    d, q, grade = 25, 2, 32
    W, V, c, _, b, rho = affine.schedule(d, q, grade)
    row = affine.comparison(hits, d, q, grade, 1254000, 101, rho, b, (W, V, c))
    cert = marked.priced_row(hits, d, row, True)
    assert (cert['surplus'] > 0) == (hits == 722296729)
    M = max(row['debits']) // affine.N
    assert row['worst_contacts'] == [19]
    budget = d*affine.D-11+hits-affine.D+4
    assert 18*hits <= budget < 19*hits
    counts = {19: budget-18*hits, 18: 19*hits-budget}
    assert sum(counts.values()) == hits and sum(g*x for g, x in counts.items()) == budget
    debit = (affine.N-hits)*M + sum(x*(row['debits'][g]//affine.N) for g, x in counts.items())
    assert cert['price_den'] == 1 and row['left']-debit == cert['surplus']
    print('common inventory', hits, counts, 'margin', cert['surplus'],
          'best u+b for a single order', min(counts.values()))
    # The maximum on all marks at once violates the contact budget. The tie is feasible.
    assert cert["active_contacts"] == [18, 19]
    assert cert["surplus"] == {722296729: 2826531860670106670791222621438,
                               722000000: -3880016190786519222126308607950104}[hits]
    return min(counts.values())


def charge(hits, w, d, increment, family):
    """Charge one proper determinant and the complementary cofactor section."""
    _, W, v, _, _ = blocks.SUPPORT[w]
    cost = ceil(blocks.t.pr.ep.GRAPH * blocks.t.pr.ep.phi(d, w, v, W))
    price = blocks.graph(2, w, d)
    slope, offset, stride = {'log': (4, 0, 1), 'scalar': (8, 2, 1),
                              'blocks': (F(15, 2), 4, 2)}[family]
    limit = int((F(blocks.R-1-cost, price)-offset)/slope)//stride*stride
    def total(x):
        return cost + ceil(price*(slope*x+offset))
    assert total(limit) < blocks.R <= total(limit+stride)
    # For the log section, u+b <= L covers u < L+1 only if b <= L-u.
    cutoff = limit + (family == 'log')
    margin = blocks.margin(hits, 2, cutoff, w, d, increment)
    assert 4*limit+10 < affine.P_BLS
    return limit, total(limit), margin


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    moment_checks()
    for hits in (722296729, 722000000):
        off = inventory(hits)
        for row in blocks.ROWS:
            for family in ('log', 'scalar', 'blocks'):
                limit, bill, margin = charge(hits, *row, family)
                assert margin < 0, "Recheck the written obstruction if a complement passes"
                if row[:2] == (11, 25) and family == 'log':
                    assert off > limit == 5401315
                    assert bill == 146759940775641889043269116920358965248
                    assert margin == {722296729: -3234131, 722000000: -31910631}[hits]
                print(hits, *row, family, limit, bill, margin, flush=True)


if __name__ == '__main__':
    main()
