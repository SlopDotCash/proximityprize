# Spend two marked root budgets in the same signed determinant

In the E3/degree-eleven and E2d/degree-ten last-coefficient cases, a
proper section together with the direct coefficient count bounds the
population at **A=321627000** agreements. The [full
eighth-rate calculation](dual-contact-eighth.md) applies this result
at a larger agreement count, where the other cases are also covered.

Use n=2^30, k=2^27, D=k-1, any injective grid over a prime field at least
the BLS12-381 scalar prime, and the original full nonjoint supports. As in
the retained cascade, fix a primitive irreducible factor f, strictly assigned
regular witnesses, derivative index six, last-jet degree one and combined
maximum j+2l equal to three. Assume

    Q=[U1 U2 U3]f=0,   R=[U2^3]f=0.

Then C=[U2 U3]f is nonzero. For E3 the actual jet degree is eleven,
220<=h<=560 and 11D<=delta<=15D. For E2d it is ten,
249<=h<=560 and 1448000000<=delta<=15D. Here h is scalar-plus-jet
degree and delta is the actual X/jet weighted degree. The number of
assigned labels in these branches is at most the respective proper-section
fee below plus the on-C charge. All geometric estimates remain written;
the arithmetic and local coefficient identities have standalone exact replay.

## A second root bound at every marked set

In the free chart Y=Tv-T^2u+T^3w-T^4e, let g be the T-order of f.
The integral four-coefficient identity from [the ordinary tail identity](e1-contact-tail.md) proves
ord_(T,Y) C >= max(0,g-2), without a bound on g. For g=2,...,6,
35 exact row identities improve this to g-1. Their common denominator
is six. Thus at every site

    ord_(T,Y-L_x) C >= phi(g),
    phi(g)=max(0,g-2,min(5,g-1)).                         (1)

For a witness off C, evaluation of C is nonzero of degree at most
delta-2D. On that witness's own A marks, write sigma for the sum of g.
The ordinary separant argument and (1) give **two simultaneous inequalities**:

    sigma <= delta + A-D,
    sum_marks phi(g) <= delta-2D.                       (2)

No common marked set is assumed. Both inequalities are on the same witness,
and neither uses the number of unmarked high-contact sites.

## A piecewise affine test order

Let N,J and N',J' be the populations and jet moments of the outer source
and its multiples by f; B=N-N'. Let R(q),R'(q-g) be the exact chart ranks.
Choose nonnegative slopes i-j and j, with 0<j<i, and put

    q_g=max(0,m+5i-j-(i-j)g-j phi(g)).                   (3)

For g=1,...,6 this is exactly the old affine cutoff m+(5-g)i.
For g>=7 it is the old cutoff plus j. At g=0 it is m+5i-j.
Summing the unclipped expression on the A marks and using both parts of
(2) gives a lower bound

    (m+5i-j)A-(i-j)(delta+A-D)-j(delta-2D).              (4)

The complementary-minor proof in [the signed minor argument](mca-signed-minor.md) is sitewise. Its local
estimate accepts every nonnegative q. Insert (3) there, use (4), and retain
the same global degree bound D(J-J')-N'delta. A sufficient proper-section
test, at every g, is therefore

    B[(m+5i-j)A-(i-j)(delta+A-D)-j(delta-2D)]
      + N'delta-D(J-J')-n[R(q_g)-R'(q_g-g)] > 0.        (5)

This is one determinant, with each root allowance spent once. Compared
with the old front term, (4) gains jD. Low contacts keep their old cutoff;
only the high-contact tail must pay for its increase. This avoids reducing
the argument to a single worst bound on the number of high-contact sites.

## Exact sources and charges

Caps (H,V,W,L,U) bound scalar-plus-jet degree, jet degree, derivative index,
last exponent and j+2l. Subtract the actual (h,d,6,1,3) for the inner space.

| Case | m | H | V | W | L | U | i | j |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| E3 | 1000000 | 105000000000 | 2382681 | 912499 | 240855 | 443734 | 40131 | 3009 |
| E2d | 1000000 | 130000000000 | 2431403 | 911025 | 242472 | 443966 | 40107 | 3008 |

All populations, moments and ranks are affine in h in the checked chamber.
The expression in (5) is affine in delta, and N'>=iB. The verifier checks
both height endpoints, both weighted endpoints and every contact through
its first zero tail: **264 comparisons**, all strict. Dividing by
(m+4i)B gives minimum margins greater than **1000** and **1400**,
respectively. The actual minimum for E3 is

    7145028516356701848166666008602962124618
    /111348866038179228773371398370312745
    *1157515/1160524 - 63000.

For the on-C family use [algebraic section descent](algebraic-section-descent.md). Its total
scalar/value degree is at most 558 and its value degree at most nine.
The X-degree guard is bounded by 24D<p, also at delta=15D. The price is

    558((4D+2)9-2D)+9(n-A+1) = 2553147760113.

For the off-C family (5) supplies a proper section. Use the retained
last-exponent proper price from [the retained cascade](retained-cascade.md), with actual upper
factor triples (560,11,6) and (560,10,6), respectively. Those prices are

    E3   118780760550644474795797849198580631500,
    E2d  128973616460925716443661257553363474625.

Each plus the on-C fee is below the BLS count budget
154095187621958656428822154526901524485. The two fees belong to different
factor cases; no assertion is made that they can be added inside one budget.
Original nonjoint supports remain the input to persistence and counting.
Scalar projection, if needed, is the existing simultaneous projection;
no nonjointness after puncturing is assumed.

## Reproduction and limits

    python3 -B scripts/probes/probe_retained_cascade.py --profile dual --only coefficients
    python3 -BO scripts/probes/probe_retained_cascade.py --profile dual --only coefficients
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/EighthDualContact.lean

The [coefficient tests](../../../scripts/probes/eighth_contact_sections.py) use the shared lattice routines. In addition
to the 264 production comparisons it reconstructs the 35 local row identities
and checks 175 small source populations and moments by direct enumeration.
Its integer/rational checks use explicit exceptions, including under -O.
Lean proves the two-budget summation, cutoff identities and numerical margin
inequalities. The coefficient interpretation, complementary minors, factor
geometry and operational counting remain written mathematics.

At contact seven, [the example](e1-contact-tail.md) has C=TY^4 and
ordinary order five. It rules out replacing (1) by g-1 for all g.
