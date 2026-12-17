# Intersecting actual degree cuts in the half-rate list residual

Both actual degree-28 residual triples `(q,w,d)=(1,11,28),(2,11,28)`
are excluded at **722,000,000 joint agreements**, the starting marking
of the inherited reduction. The primitive regular factor comes from
[residual synthesis](residual-synthesis.md). All 104 feasible grade pairs are
covered by 52 exact support comparisons, with minimum normalized margin
518. The maximum one-section population charge is

    7031410117063156589731285535619809280 < R.

This is an actual-degree exclusion, not a complete list bound at that
marking. The arithmetic crossings extend to 721999482, but no claim below
the residual reduction's 722-million range follows.

## Two grades of one factor

Write a jet monomial as `Y0^b Y1^i Y2^j Y3^s Y4^r`, with
`t=b+i+j+s+r`, `x=i+j+s+r`, and weight `i+2j+3s+4r`.
For a factor of actual total degree d and derivative weight w, put

    nu=max_H(t+x),       mu=max_H(3t+2x).

Then

    d <= nu <= d+w,      3d <= mu <= 3d+2w,
    3nu-w <= mu <= 2nu+d.                               (1)

For the lower mixed bound, a monomial attaining nu has
`3t+2x=3nu-x>=3nu-w`. The upper bound holds monomial by monomial:
`3t+2x=2(t+x)+t<=2nu+d`. These bounds are necessary; the calculation
may safely include grade pairs not realized by a factor.

Use the monomial support

    t<=V, weight<=W, r<=c, t+x<=h, 3t+2x<=H.

Subtract the **actual** tuple `(d,w,q,nu,mu)` to obtain the multiplier
support. Additivity of polynomial degrees in each positive grading
makes this the exact supported space of multiples, not a guessed
loss. At fixed t the two new inequalities say

    x <= min(t, h-t, floor((H-3t)/2)).

This is an allowed positive-slot cap in the exact
[triangular rank theorem](triangular-contact.md). Thus both the source
rank and the subtracted multiplier rank can be counted exactly. The
intersection is useful even where either individual cut fails.

## The signed comparison

Let `(Z,T,U)` and `(Y,T',U')` denote counts and degree/weight sums,
`z=Z-Y`, `delta=dD-w`, and `B=delta+A-D+4`. Write the discounted
height as `Delta(H)=delta+e` with unrestricted `e>=0`.
For local free-chart contacts `0<=g<=d+w`, take orders `b-rho*g`.
Primitivity and the evaluated separant give the inherited contact
range and `sum_I g<=B+e` on each A-hit set.

Define

    C(g)=R_M(b-rho*g)-R_M'(b-(rho+1)*g),
    L_A=(Ab-rho B)z-D(T-T')+U-U'+delta Y,
    sigma=Y-rho z.

The inherited [signed quotient](tilted-sixteenth.md) fails only if
`L_A+e sigma <= sum_a C(g_a)`.
Choose one existing trajectory's A-hit set. For any `0<=lambda<=sigma`,

    sum_a C(g_a) <= (n-A)M + A M_lambda + lambda(B+e),
    M=max_g C(g),  M_lambda=max_g(C(g)-lambda g).

Therefore positivity of

    L_A-(n-A)M-A M_lambda-lambda B                         (2)

forces a proper section for every nonnegative e. To see the rank bound,
use `C(g)<=M` outside the selected hit set and `C(g)<=M_lambda+lambda*g`
inside it, then apply its contact-sum bound. The remaining coefficient
of e is `sigma-lambda>=0`. Thus no distribution assumption on hits or
contacts is needed. The constant term's marking slope is

    (b-rho)z+M-M_lambda-lambda.

The new verifier admits all rational pairwise cost intersections in
`[0,sigma]` as candidate prices, and checks every candidate against
all contacts. In particular it does not presume a concave cost table.
The cone evaluations use exact integers and fractions throughout.

## Scope and remaining proof boundary

The scope is joint LIST, `n=2^30`, `D=2^29-1`, every injective prime-field
grid with `p>=P_BLS`, and every positive finite packed width. The
factor, regular trajectories, independent Taylor tails and characteristic
hypotheses are those of residual synthesis. Its required population is
`R=146759943553630590310599705471681762236`.

Each factor chooses **one** support by its actual grade pair, so charges
of alternative schedules are not added. A proper section of caps `(V,W)`
has the inherited conservative charge

    ceil((8/3)(D+81)^3 phi(d,11;V,W)),
    phi(d,w;V,W)=(w+1)^2/288 *
       (12(w+1)(dW+Vw)+(36d-25(w+1))wW).

The new Python engine imports only `flag_count_722349.py`, uses explicit
exceptions under `python -O`, and recomputes its data. Its controls compare
146 intersected supports to direct enumeration at two cone
specializations, and compare 438 independently expanded truncated chart
matrices over fields of orders 2, 3 and 101. These are implementation
controls; production field conclusions do not follow by extrapolating them.

`MixedGradeContact.lean` states the two elementary mixed-grade
inequalities and the fifteen-pair cover. The signed quotient, triangular
rank geometry, residual construction and population estimate remain written
inputs. No nonjoint MCA statement, whole-list endpoint, or prize closure
is claimed by this residual calculation.


## Complete fixed schedule

Select the first applicable row below. Parameters are `(W,V,c,b,rho)`;
the additional caps are stated separately. The selected support is unique
for each actual factor.

* For q=1 and nu=28,29,30 use `(120492,188109,24727,176750,1750)`
  with `h=255000` and only the t+x cut.
* For q=1, nu=31 use `(118992,187109,24977,178250,1795)`, h=256000.
* For q=1, nu=37 or 38 use `(117492,189109,24227,178750,1780)`,
  `h=245500+2000(35-nu)`.
* For q=1, nu=39 use `(118992,187109,24977,178250,1765)`, h=240000.
* For the remaining q=1 pairs with mu<=92 use a single 3t+2x cut,
  `(W,V,c,b)=(118117,190359,23227,179125)`,
  `Hcap=676000+1500(95-mu)`, and
  `rho=min(1788,floor(99Y/(100(Z-Y))))`.
* For q=2 use a single 3t+2x cut with
  `(W,V,c,b)=(118367,190359,21727,179125)`,
  `Hcap=668500+1500(98-mu)`, and
  `rho=min(1778,floor(99Y/(100(Z-Y))))`.

The remaining fifteen q=1 pairs are
`(33,93..94), (34,93..96), (35,94..98), (36,97..100)`.
Use both cuts, with default parameters

    (W,V,c,b,rho)=(593085,951795,121135,896875,8940),
    h=5(253500+2000(35-nu)),
    Hcap=5(673000+1500(97-mu)).

There are two explicit overrides:

* For `(nu,mu)=(35,98)` or `(36,98)` multiply all seven source
  parameters in `(593085,953045,121135,896875,8925,1275000,3350000)`
  by four. Actual factor degrees and multiplier shifts are **not** scaled.
* For nu=36, mu=99 or 100 use
  `(W,V,c,b,rho)=(593710,954295,121135,898125,8925)`, h=1265000,
  `Hcap=3335000+7500(99-mu)`.

The limiting comparison is `(q,nu,mu)=(1,35,98)`, with arithmetic
crossing 721999482. The driver checks all 40 contacts for every support,
at both cone specializations, and verifies strictness at A=722000000.
The coupled bounds (1) give exactly 52 feasible integer pairs per q.
In particular mu=105 is impossible: its upper bound forces nu>=39,
whose lower bound forces mu>=106. Thus the q=2 schedule has 22 required
weighted grades, not a missing unchecked case.

## Reproduction

    python3 -O -B scripts/probes/fourth_order_lists/degree28_multigrade.py --report /tmp/degree28-multigrade.json
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/MixedGradeContact.lean

All three theorem axiom lists are subsets of `propext`, `Classical.choice`
and `Quot.sound`. The verifier recomputes the supports, counts and prices
from source.

## Why both actual grades are kept

The maxima need not be attained on the same monomial. For example

    Y4 + Y0^28 + Y0^19 Y1^8 + Y1^5 Y2^3

is primitive and irreducible, with `(q,w,d,nu,mu)=(1,11,28,35,97)`.
The degree-28 monomial has grade 84, and the degree-27 monomial has
grade 97. Thus replacing the upper bound `mu<=2nu+d` by an equality
would incorrectly drop a genuine algebraic support. This example is
only a check on the grade logic, not a large population of trajectories.

Two plausible transfers of a numerical schedule also failed the complete
check: one at `(nu,mu)=(35,98)` crossed at 722002058, and another at
`(36,98)` crossed at 722002159. The final driver selects explicit supports
for these pairs and recomputes every contact. These failed comparisons
are limitations of their supports, not list-decoding counterexamples.
