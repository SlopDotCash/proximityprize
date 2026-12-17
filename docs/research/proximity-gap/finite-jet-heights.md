# Finite relative heights in a first-jet row space

The exact local rank below applies to arbitrary finite heights. The
[half-rate list bound](combined-722349.md) uses a separate fourth-order comparison.

## Exact interval count

Let F have characteristic zero or characteristic greater than every exponent
`i` below. Fix arbitrary finitely supported nonnegative integer heights `h(i,j)` (missing entries
mean zero), and an integer `m >= 0`. Let V be spanned over F by

    T^a H^i Y^j,  0 <= a < h(i,j).

Under the first-jet map `H = TY - T^2 Z`, reduce modulo `T^m`. Then its rank is

    sum over s >= 0 and 0 <= l < m of
      min(m-l, #{ i : j=s-i >= 0 and i <= l < i+h(i,j) }).       (1)

In particular, the heights need not be maximal, monotone, or even supported
on a full triangle. Only integers occur in this count.

**Proof.** The image of a basis column is

    sum_(r=0)^i (-1)^r binom(i,r) T^(a+i+r) Y^(i+j-r) Z^r.

The output determines `s = deg_Y+deg_Z` and `l = deg_T-deg_Z`.
Different pairs `(s,l)` therefore have disjoint output supports. Within one
pair, the surviving rows are `0 <= r < m-l`. The column indexed by i has
entries `(-1)^r binom(i,r)`. The columns are distinct evaluation nodes i.
For any q nodes, the first q rows are a Vandermonde evaluation matrix in the
falling-factorial basis, determinant equal up to sign to
`prod_(a<b)(i_b-i_a) / prod_(r=0)^(q-1) r!`. If q is no larger than the number
of columns, q is at most the largest exponent plus one, so every denominator
and every node difference is a unit under the stated characteristic
hypothesis. This proves (1), including the empty blocks.

This map describes the symbolic polynomial trajectories through the origin. In fact,
`f(T)=lambda T+nu T^2` gives `Y=f'=lambda+2nu T` and
`Z=(Tf'-f)/T^2=nu`. Here lambda and nu are independent indeterminates. The substitution is an
invertible triangular change of variables over F[T], also after reduction
modulo T^m. We do not identify formal-polynomial rank with the rank of
evaluation on a finite field without a degree condition. Thus no unproved lift
from sampled trajectories is used in the local statement.

## When a triangular formula can be truncated termwise

Assume the support has `0<=j<=B`. Fix that last-slot cap B and put `k(i,j)=min(i,B-j)`. Hertner's implemented
basis is

    M_(i,j) = Y^j (H-TY)^k H^(i-k).

Its order is `i+k`. The transformation sends `(i,j)` to
`(i-r,j+r)` with a coefficient of degree r in T. Therefore the sufficient
height flag for this basis **and its triangular inverse** to preserve V is

    h(i-r,j+r) >= h(i,j)+r
    whenever h(i,j)>0 and 1 <= r <= min(i,B-j).                (2)

Under (2), the exact finite-height rank is

    sum_(i,j) min(h(i,j), (m-i-min(i,B-j))_+).                 (3)

For completeness, after extracting the leading T order from each M, its
leading signature is `Y^(i+j-k) Z^k`. At fixed s=i+j and j<=B,
k=min(i,B-j)=i-max(0,s-B), so the signatures are distinct. Their coefficient
matrix is triangular with diagonal units. Independence modulo T^m follows
by taking the lowest T order in any proposed dependence. This proves (3),
not just an upper bound. Alternatively (1) verifies the same equality by
counting interval endpoints.

The standard weighted heights
`h(i,j)=(L-Di-(D-1)j)_+` satisfy (2). Arbitrary shorter heights do not.
For example, let B=1, m=3, and allow only H^2 with coefficient height one.
The actual image is `T^2 Y^2`, of rank one. Blindly inserting that height
in (3) gives zero because the cancelling column HY has been removed. Giving HY
height two restores (2). Both (1) and (3) then give rank two.

The characteristic condition also matters. Heights h(0,2)=4, h(2,0)=2
at m=4 give rank five in characteristic zero but rank four in characteristic
two. This shows why (1) requires a characteristic hypothesis. Under (2), the unit
diagonal argument for (3) works in every characteristic, even when (1) fails for other supports.

## Source comparison and checks

The read-only comparison used Hertner's pinned
[NestedCapRank.lean](https://github.com/jonashertner/grand-capacity-rs/blob/a0acb2f3e46aa06e79347c25d5b35244cf8072e9/lean4/GrandCapacityRS/NestedCapRank.lean) and `paper/main.tex` at
`a0acb2f3e46aa06e79347c25d5b35244cf8072e9`. The implementation constructs
`triStepPoly`, `triRemainder`, and `triBasisCoeff`. Its `gu1Ord` is
`i + min(i,B-j)`. The scalar result is a local-rank upper bound followed by
interpolation. Formula (1) handles arbitrary relative coefficient heights
without assuming that the same triangular basis remains admissible.

Run the verifier from the repository root.

    python3 -B scripts/probes/probe_finite_jet_heights.py

The standard-library-only checker uses explicit exceptions (also with
Python optimization enabled). It compares (1) with actual Gaussian
elimination in 3,845 arbitrary-height instances, checks 2,688 weighted
height flags, verifies both counterexamples, and independently reproduces
the published GU1 local rank 350. Rational elimination and reductions
modulo 5 and 101 are controls of a written all-characteristic-range proof. Eight more cases check (3) in characteristics two and three.

## Production limitation

The existing fourth-order triangular-contact theorem already treats the
compatible weighted finite-cutoff case. Formula (1) is a more flexible
first-order statement, not a reason to replace that stronger fourth-order
calculation. For the 68-case half-rate proof, a gain must be demonstrated
in the actual fourth-order comparisons. In particular, deleting relative
heights arbitrarily and reusing maximal-height pivots is invalid by the
explicit counterexample above. No global rank saving or list-floor gain
is asserted from this local theorem alone.

## A strict finite-height example and a saturation test

The general count can improve a compatible nested-cap count strictly. Take
`D=2,L=4,m=3,B=1` and `h(i,j)=(4-2i-j)_+`. On the nonempty support the
maximal-coefficient-height count is 9, whereas (1), (3), and direct
Gaussian elimination all give **8**. The finite widths therefore matter
in general, even when the triangular height flag is valid. This is a local
algebra example.

For the fourth-order source used in [the new list comparison](combined-722349.md),
the following elementary obstruction rules out such a saving **at the initial
single-site rank**. Write a source monomial as `Y0^b` times x positive slots,
so `t=b+x` and `3t+2x<=h`. Its triangular vanishing order is at least b.
If it contributes modulo `T^m`, then `b<=m-1`, and therefore

    5t = 3t+2x+2b <= h+2(m-1).

Thus only total degrees through
`T0=min(v,floor((h+2(m-1))/5))` can contribute. If

    mA-D*T0 >= m,                                             (4)

all those monomials already permit every coefficient power needed modulo
`T^m`. The higher total degrees have zero local image. Translation in X
and the received ordinate preserves the weighted finite source. Its local
image consequently equals the enlarged one. This is only a single-site
statement. It gives no independence across different sites.

For the successful source, `T0=34875499` and the left side of (4), minus m,
is **57433054290411**, strictly positive. The standalone flag counter checks
this exact arithmetic. Hence the published gain does not come from claiming
shorter-height savings where the actual source has none. It comes from
changing the weighted source support and redoing the shifted comparison.
