# Shared derivative strata with non-affine weights

The stratified solution count now uses a single true grade, and extends beyond
affine weights. All Taylor cuts and the complete finite scalar list bound are
proved in Lean. The terminal equation retains every support budget at once.

There is a production-scale support-budget gain. At length `2^30`, dimension
`2^29`, and `A=722283000`, the support

    total jet degree t <= 600,
    positive-slot degree x = e1+e2+e3 <= 200

fits the BLS list budget with weights `(1,6,6,6)`. Its sufficient full-list
budget is at most

    122588587291301775360201806957884899319.

For this same support, **every affine weighting** has its cap-based leading
price greater than

    246403060300289030833052669652035604451,

which already exceeds the BLS budget
`154095187621958656428822154526901524485`. This is a comparison of sufficient
bounds, not a lower bound on the actual list. It concerns the uniform support
cap; an individual equation can have smaller actual support and grade.

This gain does **not** improve the strongest applicable cutoff. The existing
triangular interpolation formula on this support needs at least 749819194
agreements, attained at multiplicity 468. At 722283000 it fails for every
multiplicity. The [threshold review](full-prize-review.md) records
stronger list bounds at all four rates. Both named
budgets, `2^30` and `2^31`, are much smaller than the new price. No MCA,
inverse-theorem, or full-prize conclusion follows.

## Weight condition and Taylor proof

Fix differential order d and a sequence of natural weights w. The independent
variable has weight zero. `SparseWeightTaylor.Transport w d b` means

    w(j) <= w(i) + b*(j-i)       for i <= j,
    w(l) = w(d) + b*(l-d)       for l > d.

Thus only the continuation above d is required to be affine. Initial weights
can repeat, decrease, or have unequal increments. `Transport.affine` recovers
`w(i)=u+bi`. For d>=1, `Transport.plateau` proves admissibility of

    w(i)=u+b*(min(i,1)+max(0,i-d)).

Its first d+1 weights are `(u,u+b,...,u+b)`. Arbitrary weights without the
transport guard are invalid: the Taylor substitution of Y0 contains z1*T;
with w0=1, w1=100 and b=0 its claimed grade offset would be false.

Suppose the true grade of Q is at most J. Put

    E = max(0,J-w(d)),
    C = max(w(0), b+2E).

The top separant has grade at most E. The substitution of jet i has weight
at most `w(i)+b*h` at displacement order h. The support-offset argument of
`AffineGradeTaylor` therefore gives residual coefficient grade at most
`J+b*h`. At the h=l-d coefficient this is at most `E+w(l)`. The existing
cleared-substitution induction proves

    grade(N_l) <= (2*(l-d)-1)_+ * E + w(l).

The denominator exponents remain the original ones. If `w(0)<=b+E`, the
common numerator at truncation length L has grade at most `L*C`. Pulling back
through the shifted-power lift gives ordinary degree at most `L*C` for every
pinned cut. `SparseWeightTaylor.local_tests` proves the resulting incidence
input on actual polynomial solutions, including distinct-image and binomial
guards. This proof adapts the existing affine-grade Taylor argument; no new
interpolation rank calculation is assumed.

## Shared count and smaller terminal branch

Let `R=knC/A`, `M=product_{i=0}^d w(i)`, and

    C_d(R,E) = sum_{i=0}^d R^(d-i)*E^i,
    B_d(R,E) = sum_{j=0}^d C_j(R,E).

`SparseStratifiedCount.nonterminal` bounds any finite family satisfying Q,
whose c-th top partial derivative does not vanish identically after
specialization, by

    actualGrade(Q) * C_d(R,E) / M.

All derivative charts share the initial equation's degree budget. Its proof
uses the previously checked `StratifiedPolarIncidence`: the first available
selector pays for the open part, its zero set loses dimension, and the
selectors on the boundary continue the same induction. The number of
partial derivatives does not multiply the price. The theorem works over
any field by injective passage to an algebraic closure. Neither
irreducibility nor a nonzero resultant is assumed.

`AffineStratifiedCount.nonterminal` is the direct API using
`WeightedPinnedTaylor.jetWeight u b`, with the sole degree input
`weightedTotalDegree Q <= J`. It replaces the old separate maxima by
`E=J-u-bd`. The complete sparse theorem also specializes to affine weights
using `Transport.affine`.

For the complete list, let c be the **actual** top degree. The theorem
`SupportBudgetDescent.lower_tail` constructs one nonzero equation q of
order d-1 such that, simultaneously for every natural jet weighting v,

    grade_v(q) <= grade_v(Q)-c*v(d).

Its solution identity equals the final top derivative of Q. Nonvanishing
requires the explicit degree-cast guard; the full-list theorem derives that
guard from the characteristic bound. This is coefficient descent, with no
resultant degree expansion. If `jetTotalDegree Q<=nu`, `u>0`, and every
weight is at least u, set

    mu = min(nu-c, floor((J-c*w(d))/u)),
    L = max(2,mu),
    R0 = kn*max(1,2*(L-1))/A.

Then `SparseStratifiedList.card_le`, for d>=1, gives

    |S| <= actualGrade(Q)*C_d(R,E)/M + mu*B_(d-1)(R0,L-1).

The low-order Taylor cap is reset to the remaining degree. For example,
`nu=600,J=1200,u=1,w(d)=6,c=200` gives mu=0, whereas ordinary degree
subtraction alone leaves 400. The theorem permits c=0 and mu=0. A supplied
upper bound on c cannot replace the actual c in these deductions.

The full theorem requires `nu>=2`, `0<k<=A<=n`, positive weights, nonzero
weight casts, `M<=R`, the cut-cost guard above, and characteristic zero or
`max(k-1,nu)<char(F)`. The source polynomial must be nonzero. All list members
must actually satisfy the equation and have the stated agreements. There is
no unproved geometric, local-rank, or list-count hypothesis in this theorem.
It is a scalar finite-list theorem; no new all-width interpolation assembly
is claimed here. The usual scalarization remains separate.

## Exact production comparison and sensitivity

On the displayed positive-slot support, the non-affine weights have
`J=1600,E=1594,C=3193,M=216`. The full price quoted above uses the conservative
uniform tail `600*B_2(2*599*kn/A,599)`. Every actual top exponent lies in
0..200; the replay even checks domination for all grade-compatible exponents
0..266. Its sum with the high price is less than `1001/1000` times the leading
price `K_s*(kn/A)^3`, where `K_s=1600*3193^3/216`.

For any affine weights with u>0 and b>=0, the support grade is
`600*(u+b)`, the Taylor cost is `1198u+1195b`, and the leading coefficient is

    K_a = 600*(1198u+1195b)^3 / (u*(u+2b)*(u+3b)).

The Lean theorem `SparseWeightChecks.affine_price_obstruction` proves
`K_a >= (201/100)*K_s` after clearing the positive denominator. Independently,
putting t=b/u, the four coefficients of

    600*(1198+1195t)^3 - (201/100)*K_s*(1+2t)*(1+3t)

are positive. In descending powers they are

    1023893925000,
    513860074724/3,
    5973316097810/9,
    4922462089162/9.

This certifies the comparison for all affine slopes, not just a search grid.
At the given production parameters it proves a factor greater than two in
the *complete* sufficient budget, while affine leading prices alone exceed
the available budget. Among integer plateau slopes b=0..15 at u=1, b=5 is
best; the replay prints the exact sensitivity at seven slopes.

The support has `choose(x+2,2)` positive monomials of degree x. Summing their
available Y0 powers gives exact source moments Z,T. The existing triangular
rank with W=3X simplifies to the allowance `3*(X-x)`. The new probe checks
this expression against both existing closed and direct sums on 224 small
cases, and checks the source moments by independent monomial enumeration.
For V=600,X=200 it enumerates every m<=2401. Above 2401 all rank terms are
linear in m with slope Z, so the source surplus at the target marking
strictly decreases. This proves failure of this *fixed interpolation
formula* for all m, not failure of all interpolation methods or of decoding.

The following exact minima are over m for the fixed listed supports. They
are source-feasibility minima, not certified list endpoints.

| V | X | Least A from this source formula | m |
|---:|---:|---:|---:|
| 300 | 100 | 751025837 | 235 |
| 450 | 150 | 750222797 | 352 |
| 600 | 200 | 749819194 | 468 |
| 750 | 250 | 749576504 | 585 |
| 600 | 100 | 736569716 | 435 |
| 600 | 150 | 738855428 | 448 |
| 600 | 250 | 764599836 | 501 |
| 600 | 300 | 779911468 | 540 |

A remaining question is whether several weight budgets can improve
the price on the retained supports in [layered interpolation](graded-list-layers.md)
while leaving enough columns to pass its interpolation test.

## Validation

Run the following commands from the repository root.
```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.SparseStratifiedList ArkLib.Research.ProximityGap.Frontier.AffineStratifiedCount
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineStratifiedCount.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SupportBudgetDescent.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SparseWeightTaylor.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SparseStratifiedCount.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SparseStratifiedList.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SparseWeightChecks.lean
python3 -B scripts/probes/probe_sparse_weight_strata.py
```

The probe uses rational/integer arithmetic, an 8-GiB address-space cap, and
explicit exceptions even under `python -O`. It checks 12 residual expansions
by sparse convolution and independent SymPy substitution, 1020 offset
profiles, 2272 numerator and 2272 common-numerator bounds, 36 independent
rational series equations, and 340 terminal derivative weight bounds. It
includes zero weights, zero-grade cases, a transport counterexample, and a
characteristic-five derivative failure. The repeated-factor equation
`(Y3-Y0)^2*(Y0-X)` has actual solution P=0 on a singular nonterminal stratum
and P=X on the terminal branch; the probe checks both and the lower equation
`2*(Y0-X)`. The full finite-list Lean client
uses genuinely non-affine weights `(1,2,2,2)`; the boundary clients check
actual top-degree subtraction, c=0, and a zero terminal budget.
