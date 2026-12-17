# Combining two contact budgets on a quadratic third-jet equation

A quadratic's leading coefficient supplies a second contact budget that
can be combined with the usual separant budget. A small positive rebate
improves the difficult sixteenth-rate signed comparisons. Replacing the
separant budget entirely makes contact eight the obstruction.
The [complete instance](#complete-sixteenth-rate-instance) raises the lower bound on first failure to **860,045,825**.

## General signed comparison

Use the strict-factor setup of [third quotient](mca-third-quotient.md),
over `K=F_p(X)`, with ordinary or divided third jets (factorials are units).
Let a primitive squarefree product of regular assigned factors be

    f = B U3² + C U3 + E,       B != 0.

Retain one polynomial witness per distinct scalar label, and retain its
original full nonjoint support. Mark any `A` hits for interpolation.
On the selected witnesses require both the evaluated separant `S=f_3`
and evaluated leading coefficient `B` to be nonzero polynomials in X.
No claim is made that either is nonzero at every marked site. Write
`D=k-1`, `delta=Delta(f)`, and `g_x` for the backward-chart contact
order. These orders are finite and additive on products. Put

    b(g) = min(2, floor(g/4)).

For each marked hit set I, the two budgets are

    sum_I(g_x-1) <= delta-D,
    sum_I(g_x-b(g_x)) <= delta-2D.                       (1)

The first follows from the evaluated separant. The second follows from
the evaluated quadratic leading coefficient. This specializes the leading-coefficient estimate
in [signed hits, §2](mca-signed-hits.md). The new use here is its joint
allocation with the separant budget in the quotient determinant.

Take integers `q0>i>0` and `0<=j<=i`, and set

    q_g = max(0, q0-i*g+j*(b(g)-1)),
    M = (q0-i)A+(i+j)D-i*delta.                         (2)

Multiplying the two inequalities (1) by `i-j` and `j` proves
`sum_I q_(g_x) >= M`. This holds separately for every selected row's
marked set, with all original nonjoint supports preserved.
The untruncated local identity is

    q0-i*g+j*(b-1) = (q0-i)-(i-j)*(g-1)-j*(g-b).

Use the same source caps `C=(H,V,W,L3,U)` and actual factor caps
`c=(h,d,w,2,z)` as in [retained intervals](pp26-clips.md). Write `N,Jt`
for source population and summed jet degree, `N',Jt'` for the shifted
source, and `F=N-N'`. Hats remove only the jet-degree cap. Define

    K = max_(g>=0) [R(q_g; Chat)-R(q_g-g; Chat-c)].

The sufficient determinant inequality is

    F*M + N'*delta - D*(Jt-Jt') - n*K > 0.             (3)

It supplies an auxiliary proper on at least one constituent, vanishing
on all selected witnesses. This is the existing complementary-minor
proof with only its local order schedule changed. The specified inner
multiple space remains injective in the outer truncated image by
additivity of chart order. No assertion of equality with all truncated
multiples, separant saturation, or generic coefficients is used.

For `g>=8` the untruncated local order is
`q0+j-i*g`. Check through `ceil((q0+j)/i)`, including the first
zero. For each fixed g the ranks and source quantities are affine in
actual height in the same chamber as before. Both height endpoints
suffice. At fixed actual degree (3) is affine in delta. Exact closed
integer intervals can again be unioned.

At contacts four through seven the rank order is unchanged from
`q0-i*g`, while M gains `jD`. At contact eight the order increases by
j. The new comparison therefore gains exactly

    F*j*D - n*(K_new-K_old).

The rank change is essential.

## Why the leading coefficient has the stated order

At a site put `T=X-x`, `Y=U0` and **`V=-U3`** in divided jets, and put
`C_x=L_x(Z)+T U1-T² U2`. Negating the last jet preserves the quadratic leading coefficient and the order of the separant. This sign puts the two roots below at zero and minus one. The backward chart
sets `Y-C_x=-T³ V+T⁴ E4`. Expand the leading coefficient in `Y-C_x`
as `sum_j B_j (Y-C_x)^j`. The elementary two-root argument in the
cited note proves

    ord_T B_j >= max(0, g-2-3j, ceil(3(g-3j)/4)).       (4)

For completeness, take the homogeneous piece of degree `2+j` in
`Y-C_x,V`. Its nonzero coefficient polynomial after substituting
`Y-C_x=T³t,V=1`, at T-order u, is divisible by `t^j` and by
`(t+1)^max(0,g-u)`. Its degree is at most `min(2+j,floor(u/3))`.
The roots are distinct. Comparing these multiplicities gives (4).
At a hit `Y-C_x` has order at least three. Adding `3j` to (4) and
minimizing over j gives

    ord_x B(witness) >= max(g-2,ceil(3g/4),0)
                          = g-min(2,floor(g/4)).

The evaluated B has degree at most `delta-2D`. It is nonzero by
hypothesis. Summing proves the second inequality in (1). The argument
works in the actual characteristic under the existing degree guards.

One cannot uniformly replace b(g) by one. The primitive local quadratic

    (Y+T³V)²+T⁹

has chart `T⁸ E4²+T⁹`, contact eight and leading coefficient `T⁶`.
It is squarefree in the rational-function polynomial ring in odd
characteristic. The proposed stronger order seven is false.

## Paying for witnesses whose leading coefficient vanishes identically

After the uniform Middle round, fix its entry product with upper triple
`g2=(1350,42,10)`. Before any further deletion, take its leading
coefficient in U3. It is nonzero and independent of U3. Thus no
irreducible factor of positive U3 degree divides it. Its zero locus
on each regular assigned factor is a proper auxiliary section. Charge
all those labels once, using the ordinary proper-section price with
factor and auxiliary bounds both g2. The cost is

    275490750800680022026581608235008.                  (5)

The sum over distinct factors is bounded by the same individual-factor
accounting as the existing uniform round. Positive unit prices permit
the common upper triple. The evaluated coefficient on every remaining
witness is nonzero. Leading coefficients multiply, so subsequent
factor deletions preserve this property for every remaining product.
This avoids assuming that a regular separant implies a regular leading
coefficient. Singular and lower-order assignments retain their old bill.

## Exact local verification and formal algebra

    python3 -B scripts/probes/probe_quadratic_contact_rebates.py
    python3 -O -B scripts/probes/probe_quadratic_contact_rebates.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuadraticContactRebates.lean

The independent standard-library verifier uses rational row reduction
on 525 truncated polynomial substitution systems, forcing 2,497
coefficient functionals to vanish. It checks the leading-coefficient
orders for highest degrees one through three, 300 hit-order identities,
the exact dual-budget identity, and the contact-eight counterexample.
No modular rank approximation or disabled assertion is used. The finite
systems are controls for the stated general two-root proof.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticContactRebates.lean) checks the weighted budget implication, the determinant credit,
the middle and eighth-contact orders, and the primitive local
substitution identity. It also checks the budget implication from the
maximum bill below and the contact algebra for arbitrary highest-jet
degree. All eight printed axiom sets are subsets of
`propext`, `Classical.choice`, `Quot.sound`. These declarations do not
formalize the local contact theorem, graph geometry, or full MCA bound.

## Complete sixteenth-rate instance

The [complete replay](../../../scripts/probes/probe_sixteenth_separant_sections.py) at `A=213696000` passes. For `n=2^30`, exclusive
degree bound `k=2^26`, every prime at least BLS, every injective grid,
every positive finite width and every received pair, **860,045,824
errors are MCA safe** at tolerance `2^-128`. First failure is at least
**860,045,825**, an improvement of **15,673** over the [retained intervals](pp26-clips.md).
The proof uses written geometry and exact arithmetic. The first-failure integer remains open.

Use the three-cap quadratic graph section prices in
[sixteenth separant sections](sixteenth-separant-sections.md). In every
index-eight and index-nine signed body set `j=floor(i/20)` in (2).
Index-seven signed bodies keep j=0. The two additional huge auxiliaries
from the 673-error step are no longer necessary. Recompute each body's
entire positive integer delta interval, with upper limits `19D,13D,24D`
at indices eight, nine and seven, respectively. All 119 intervals pass.
The first low-height index-seven body starts at 460.
The direct four-cap quadratic formula remains valid at heights 457 through
459 because the same strict volume chamber holds there.

Set the Primary height to 6210 and Early height to 9340. Change the
uniform heights to 100000000 for Ten, 60000000 for Quadratic,
70000000 for Seven and 600000000 for Nine2. All other
uniform source caps are unchanged. Their jet caps are recomputed from
the new A. Thus the entry triples are

    (6210,238,88), (2200,85,22), (1350,42,10).

Use [projected derivative-product prices](projected-eighth.md) in both
Early and Middle, on each survivor-conditioned residual body whenever
its index is at least nine. This is the same three-cap general theorem,
with k now `2^26`. For a body `b=(h,d,w)`, set `u=(1,1,3)`,
`sigma=(0,0,1)`, `rho=u+sigma`, `G=b+sigma`, `E=G-u`, `L=E-u` and
`G0=G-rho`. The old ordinary unit price and projected unit price are
both valid. Use the projected vector after checking all three coordinates. Mixed intersection
is linear in the actual factor direction. Taking the smaller coefficient
in each coordinate is legitimate here because the projected price is
componentwise below the ordinary vector in every selected production
body. The verifier checks this domination explicitly. Then use the
same coordinatewise running maxima and exact tail capacities.

All auxiliary and shifted chamber vectors are checked. Here `w>=9` ensures
`L-rho` has nonnegative index. Scalar persistence follows from
`k*(h-1)>=n-A+1`. The graph equations and derivatives are formed before
restricting to the proper auxiliary, so no invariance of its ideal is
required. The proof remains on the regular graph of the individual
strict factor and keeps original nonjoint supports.

The additional leading-coefficient locus costs (5). The full replay
checks 16 uniform sources and every division debit, all signed contact
orders through their zero tails, all 801,151 singleton shapes (251,083
use a direct fee), and the empty and pair ends. The largest bill is at
`(h,d,w,a)=(459,20,7,2)` and equals

    153590636576836306393435392261821581728,

below `154095187621958656428822154526901524485` by
`504551045122350035386762265079942757` labels.

    python3 -B scripts/probes/probe_sixteenth_separant_sections.py --profile contact --agreement 213696000
    python3 -O -B scripts/probes/probe_sixteenth_separant_sections.py --profile contact --agreement 213696000

The projected-price cubic expansion is checked against the original
polarization on a full 4-by-4-by-4 grid and three independent auxiliary
vectors. Both formulas have coordinate degrees at most three and are
linear in the auxiliary, so these 576 scalar equalities determine the
polynomial identity by the elementary root bound. This is an exact
identity check with a degree bound.

The earlier replay remains available with `--profile contact --agreement
213700000`. It starts the signed interval at height 459 and has maximum
bill `153207364572271795311120222922945511314` at height 458. The new
source heights free enough of the budget to pay directly for height 459.
The two replays check their intervals separately.

For highest-jet degree $r$ the same root argument gives
$b_r(g)=\min(r,\lfloor g/4\rfloor)$ and the budget
$\sum(g-b_r(g))\le\delta-rD$ if the evaluated leading coefficient
is nonzero. Combining it with the separant bound gives
$(q_0-i)A+(i+(r-1)j)D-i\delta$. A proper section must still pay for
the exceptional zero locus. For $r=1$ this formula gives no further
$D$ credit. This explains why the method helps here but leaves the
linear-factor case at rate one eighth open.
