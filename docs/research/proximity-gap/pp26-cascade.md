# Capped interpolation and sparse-separant derivative cascades

For every prime at least the BLS12-381 scalar prime, every injective
length-\(2^{30}\) evaluation grid and every positive interleaving width,
**751,741,824 errors are MCA safe at tolerance \(2^{-128}\)** at rate
one eighth. Any first failure is at least **751,741,825**. This is a
written proof with a complete exact arithmetic certificate, adding
**199,888 safe errors** to [the survivor-conditioned proof](pp26-eighth.md).
It adds 235,000 to [the preceding interval certificate](mca-interval-minor.md).

The new ingredients are a much smaller direct price for sparse separants,
the extra cap in every uniform interpolation and division loss, and new
signed sections for the short index-seven interval. Rational cap searches
supply improved signed profiles. The exact threshold remains open; the
geometric MCA argument is not yet an end-to-end Lean theorem.

## A direct count beyond the old low-index range

**Written mathematical theorem; exact arithmetic regression below.** The
low-index elimination in [higher variations](mca-higher-variation.md) applies
at every derivative index when the separant is independent of the second
jet. At index six the extra condition already used by the
[interval determinant](mca-interval-minor.md),
\(\max(j+2\ell)=2\), forces precisely this independence.
Retaining the second-jet exponent cap after elimination gives the new price
\[
 (k+4)^4(72hd-36d^2-216h+354)                         \tag{1}
\]
when \(h>d\ge7\). The earlier direct price did not use that independence.
At the formerly limiting shape \((h,d,w)=(274,9,6)\), (1) costs
37,581,200,104,995,596,716,031,667,526,275,718,656 labels, against
144,939,117,467,697,244,336,031,077,545,017,790,629 previously.
The new price is less than 27% of the old price at this shape and at
\((560,13,6)\) and \((560,14,6)\). These are exact comparisons, not a
claim about the optimal possible counting bound.

This direct factor count is one part of the complete certificate below.
The other factors and every interpolation round are paid for separately.

## Statement and hypotheses

Let \(n,k,A\) be positive integers, \(k\ge3,A\le n\), and let the evaluation
points be any \(n\) distinct elements of a prime field \(\mathbb F_p\).
Assume \(p>k+3\). Work over \(K=\mathbb F_p(X)\) in ordinary jets and
write a primitive irreducible equation as
\[
 f(Z,U_0,U_1,U_2,U_3)=S(Z,U_0,U_1)U_3+F(Z,U_0,U_1,U_2).
\]
Suppose its total degree including \(Z\), jet degree, and derivative
index have upper bounds \(h,d,w\), respectively, with \(w\ge4\).
Assume its maximum of \(j+2\ell\), where \(j,\ell\) are the exponents
of \(U_2,U_3\), is at most two. In particular \(\deg_{U_2}F\le2\)
and \(S\) is independent of \(U_2\); \(S\ne0\).

Fix one polynomial message of degree below \(k\) for each of any set
of distinct scalars, and fix its original nonjoint agreement support
with a received affine line. Mark \(A\) sites on that support. Suppose
\(f\) is strictly assigned to each of these messages in the sense of
[third-order interpolation](mca-third-quotient.md): its sum of marked
chart orders exceeds its weighted degree \(\Delta(f)\), and
\(\Delta(f)<p\). Suppose the evaluated separant is nonzero at every
message under consideration. These are exactly the regular assignments
left after the existing exceptional charge and factor deletion.

Set
\[
 c=w-2,\qquad b=\max(d-1,c+1),\qquad
 a=\max\left(h-1,b+1,\left\lceil\frac{n-A+1}{k+4}\right\rceil\right).
\]
Then the number of those scalars is at most
\[
 \boxed{(k+4)^4\left[12(c-1)(2ab-b^2-ac)
                  +2(2c^3-3c^2+2c-1)\right].}       \tag{2}
\]
The quantifier is over every equation and every finite assigned family
satisfying these hypotheses, not over a sample of equations. There is
no subgroup assumption. The rate is unrestricted in (2); the application
under examination has \(n=2^{30},k=2^{27}\), prime at least
\[
P_{\rm BLS}=
52435875175126190479447740508185965837690552500527637822603658699938581184513
\]
and budget
\(B_0=\lfloor P_{\rm BLS}/2^{128}\rfloor
=154095187621958656428822154526901524485\).
For \(w=6,h>d\ge7\) and \((k+4)(h-1)\ge n-A+1\), (2) is (1).

## Proof of the count

Put \(D_0=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}\).
On \(S\ne0\), eliminate \(U_3\) and use the vector field
\(D_0-(F/S)\partial_{U_2}\) in the four free coordinates
\((Z,U_0,U_1,U_2)\). If \(U_{2+r}=M_r/S^r\), then
\[
 M_0=U_2,\qquad
 M_{r+1}=S D_0M_r-F\partial_{U_2}M_r-r(D_0S)M_r.     \tag{3}
\]
The absent term involving \(\partial_{U_2}S\) is the reason elimination
is cheaper here. It cannot be omitted for an arbitrary linear third-jet
equation.

Use four additive degrees: total degree including the scalar, jet
degree, derivative index, and the exponent of \(U_2\). The first three
bounds on \(S\) are \((h-1,d-1,w-3)\); its fourth degree is zero.
The operator \(D_0\) raises index and second-jet degree by at most one
and does not raise the first two degrees. The term
\(F\partial_{U_2}M_r\) has increments at most
\((h-1,d-1,w-2,1)\), since \(\deg_{U_2}F\le2\).
The same bound holds for the other two terms of (3).
Thus, for \(T=(a,b,c,1)\), induction gives \(M_r\) caps at most
\((r+1)T\). The initial letter fits \(T\) since \(c\ge2\).
The four terminal equations at orders \(k,\ldots,k+3\), after clearing
denominators, fit \((k+4)T\). Multiplying a shorter numerator by the
needed power of \(S\) preserves this bound and changes no zero on the
regular open.

The normalized four-volume of this monomial body is
\[
 P(T)=24\int_0^1\int_0^{c-2j}
 \left(ab-\frac{b^2}{2}-a(i+j)+\frac{(i+j)^2}{2}\right)\,di\,dj.
\]
Indeed \(i,j\) are the exponents of \(U_1,U_2\). After these are fixed,
the zeroth-jet and scalar exponents range in successive intervals;
\(a>b>c\) ensures those intervals do not introduce another wall.
The three moments of \(i+j\) on this region are
\[
 c-1,\quad \frac{c(c-1)}2,\quad
 \frac{2c^3-3c^2+2c-1}{6}.
\]
Integration gives the bracket in (2).

All vertices are integral. The full cap algebra is generated in degree
one: distribute the second-jet exponent among the slots with at most
one in each, then fill first jets to capacities \(c-2j\), zeroth jets
to the remaining jet capacities, and scalars to the remaining total
capacities. This also proves integer decomposition directly. The body
contains the coordinate monomials, so its embedding is birational on
the affine chart and has degree exactly \(P(T)\). Dilation by \(k+4\)
multiplies this degree by \((k+4)^4\).

Apply the existing fixed-scalar rank-three and persistence proof in
[this section](mca-third-quotient.md#rank-three-and-the-last-curve).
Elimination is an isomorphism on the regular open, so it preserves
those rank statements. Three proper generic terminal sections suffice
to reach curves. A fourth proper section counts the selected points;
if all terminal equations vanish on a remaining curve, persistence
on the original nonjoint support bounds its bad labels by \(n-A+1\).
The scalar powers through \((k+4)a\) pay for those labels when the
scalar varies; a constant scalar costs at most one label. Retaining
component degrees throughout proves (2). Singular assignments are
outside this lemma and retain their original exceptional charge.

## Independent checks and a second method

The [exact verifier](../../../scripts/probes/probe_pp26_cascade.py)
uses only integers and rational arithmetic. Run

```sh
python3 -B scripts/probes/probe_pp26_cascade.py
```

It checks the volume by 96 fourth finite differences of direct lattice
populations, and checks 1,010 monomial degree increments behind (3).
These finite tests supplement the general argument above; they are not
used to infer an identity from numerical convergence.

An independent intermediate method keeps the five-variable hypersurface
and imposes both the original last-exponent cap and the cap on
\(j+2\ell\) on every derivative numerator. The script integrates the
three positive-jet moments and their facet moments exactly, then checks
the resulting first Hilbert difference against fourteen shifted lattice
calculations. At index six and actual cap two its normalized degree is
\[
 (992hd-496d^2-2885h+4585)/8.
\]
This improves the former direct count but is larger than (1); eliminating
the third jet gives the stronger result. The two approaches agree on the
recurrence degrees and use different ambient dimensions.


## The complementary index-six price

For actual maximum \(j+2\ell=3\), retain the five-variable linear
hypersurface, with the recurrence of
[capped ranks, section 3](mca-capped-rank.md#3-degree-costs). Each step
increases \(j+2\ell\) by at most two. At index six use the body
\((a,b,4,2,1)\) in total degree, jet degree, index, \(j+2\ell\), and
last exponent, respectively. Here \(b=\max(d-1,6)\) and
\(a=\max(h-1,b+1,6)\). The terminal equations fit \((k+4)\) times
this body.

The last-exponent cap is redundant under \(j+2\ell\le2\).
On the family \(U=c/2\), integration of the three positive jets gives
normalized volume
\[
 \mathcal P(a,b,c)=\frac{25}{16}(2ab-b^2)c^3
 -\frac{185}{128}ac^4+\frac{193}{512}c^5.
\]
The shift of the actual factor preserves \(U=c/2\), since its
index and extra cap are six and three. Thus the first Hilbert
difference gives degree at most
\(D_{(h,d,6)}\mathcal P(a,b,4)/5\). The exact shifted lattice
calculation has the same leading coefficient: sum first over the
scalar and zeroth exponents, and then over \(i+2j+3\ell\le c\),
\(j+2\ell\le c/2\). Residue classes have periods dividing six;
the nonconstant periodic terms have degree at most three and do not
affect the degree-four first difference. Equivalently this is the
first-difference specialization of the clipped-count argument in
[four caps](mca-four-caps.md#leading-term-after-two-differences).
For \(h>d\ge7\) the resulting direct price is
\[
 (k+4)^4(260hd-130d^2-738h+1113).
\]
For smaller degrees the verifier uses the padded \(a,b\) above,
with the actual \(h,d\) in the directional derivative. This direct
price is combined with the earlier price by taking their minimum.

## The complete one-eighth certificate

Put \(A=322000000\), \(n=2^{30}\), \(k=2^{27}\), \(D=k-1\).
All rounds now retain \(U\), the cap on \(j+2\ell\). The following
are **integer caps**, not continuous approximations.

| Role | \(m\) | \(W\) | \(H\) | \(L\) | \(U\) | \(V=\lfloor(mA-1)/D\rfloor\) |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 67 | 64 | 3300 | 16 | 32 | 160 |
| Early height | 121 | 119 | 4900 | 29 | 60 | 290 |
| Early degree/index | 121 | 119 | 5150 | 29 | 61 | 290 |
| Middle | 1200 | 1200 | 42750 | 300 | 630 | 2878 |
| Peel | 2200 | 2112 | 300000 | 528 | 1122 | 5277 |
| Tall linear | 12000 | 11490 | 20000000 | 2959 | 6000 | 28789 |
| Tall quadratic | 12000 | 11490 | 20000000 | 2959 | 6213 | 28789 |
| Tall index five | 12000 | 11490 | 20000000 | 2959 | 5900 | 28789 |
| Short | 6000 | 6060 | 112000 | 1515 | 3143 | 14394 |

For each space, compute its population \(N\), jet-degree sum \(J\),
and capped local rank \(R\) by the exact formulas of
[interval minors](mca-interval-minor.md). The primary surplus is
\(mAN-DJ-nR>0\). For a division corner
\((x,y,z,b,a_0,\eta)\), subtract
\[
 \eta\sum_{r\ge1}N\left(H-rx,
 \min\left(V-ry,\left\lfloor
 \frac{mA-1-r\lfloor bD\rfloor-(r-1)\eta}{D}
 \right\rfloor\right),W-rz,L-ra_0,U-2ra_0\right).       \tag{4}
\]
Negative caps contribute zero. The new subtraction is valid because
an actual last exponent at least \(a_0\) forces actual extra degree
at least \(2a_0\). All five degrees add on products and are preserved
by recentering the zeroth jet. The original division telescope therefore
applies with this smaller multiplier space. We do not merely delete
monomials from an old local-rank histogram: both local and global
counts retain the cap using the full interval-rank formula.

Early and Middle have exactly the three corners of the preceding
survivor-conditioned proof, and Peel retains \((3,3,8,4)\).
Omitted \(a_0,\eta\) are \(1,A-D\). The final uniform corners are
\[
\begin{array}{c|l}
\text{Tall linear}&(3,3,7,15/2),\ (2,2,6,139/10)\\
\text{Tall quadratic}&(2,2,6,13,2)\\
\text{Tall five}&(2,2,5,18)\\
\text{Short}&(326,13,5,13),\ (359,12,5,12),\ (394,11,5,11),\\
            &(451,10,5,10),\ (501,9,5,9).
\end{array}
\]
Short is used only at index five. The verifier checks nine positive
source surpluses and sixteen strictly positive division comparisons.
In particular the narrowest displayed Tall-five comparison has positive
numerator \(1449617974652462751615344745169\).

### Reserving the survivor and paying for removals

The entry triples are
\[
 E_0=(3300,160,64),\quad E_1=(1170,57,16),\quad E_2=(560,32,10),
\]
and the three common auxiliary upper triples are
\[
 (5150,290,119),\quad(42750,2878,1200),\quad(300000,5277,2112).
\]
Use exactly the running-maximum partial-summation rule of
[the preceding proof](pp26-eighth.md#1-a-partial-summation-inequality-for-additive-degrees).
For a fixed survivor \(s=(h,d,w)\), choose the padded embedding of
\(E_j-s\), compute its three positive mixed-Hilbert unit prices, and
sum the differences of their coordinatewise running maxima against
\(E_j-s\). The verifier checks positivity at every used survivor.
Add the unchanged exceptional estimate evaluated on \((3300,160,66)\)
and round once after summing the disjoint removals. Denote this total
by \(F(s)\). Its unreserved value is
\[
 F(0)=10611272466729003004285510649327718781.
\]
The new extra cap is ignored in these geometric removal prices, which
only enlarges their bounds.

### Signed sections on the complement of direct counting

For every actual shape, first take a direct route if its full bill
\(F(h,d,w)+C(h,d,w,a,z)\) is within \(B_0\). Exhaustive exact integer
comparisons verify that these height sets are initial intervals.
Every index-six linear shape with extra maximum two and \(d\le13\)
is now direct through height 560. The old E2a interval is direct also
at extra maximum three: the degree-ten direct endpoint is 247.
Thus the old extra-maximum-two signed comparisons and E2a are unnecessary.

Keep the predecessor's signed intervals, with
\(T=\lfloor139D/10\rfloor\) replacing their upper endpoint in
E1, E2d, E3 and E3x, and with E4a/E4b meeting at height 305.
The retained split is \(Q=1447277727\). The unchanged E2b, E2c,
Q1 and Q2 parameters are reproduced by the executable table.
E4a and E4b now retain \(U=W/2\) and are needed only at actual
extra maximum three. Use these replacement profiles; a dash omits
that extra cap.

| Row | \(m\) | \(W\) | \(L\) | \(V\) | \(H\) | \(U\) | \(\iota\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| E1 | 400000 | 359592 | 97049 | 986948 | 90000000000 | 178210 | 17239 |
| E2d | 1000000 | 911025 | 242472 | 2431403 | 130000000000 | 443966 | 40107 |
| E3 | 1000000 | 912499 | 240855 | 2382681 | 104000000000 | 443734 | 40131 |
| E3x | 1000000 | 930449 | 244465 | 2307657 | 90000000000 | 451232 | 37564 |
| E6 | 400000 | 341669 | 88270 | 963350 | 40000000000 | 170110 | 16440 |
| E5 | 400000 | 437908 | 111653 | 953295 | 40000000000 | — | 17469 |

The offset \(b\) is five in E1/E2d/E3/E3x, four in E6, and seven
in E5. The index-seven rows J7 and K7 have respectively last degrees
one and two, all heights through 560, degrees 3 through 7, and weighted
interval \([4D+3,\lfloor15D/2\rfloor]\). Both use
\((m,W,V,H,\iota,b)=(50000,42942,120301,150000000,1776,4)\),
with \(L=12000\) for J7 and \(L=6620\) for K7, and no extra cap.
They supply the new short index-seven proper sections.

Every signed comparison is the established quotient-minor inequality
\[
 (N-N')\bigl((m+\iota b)A-\iota(\delta+\eta)\bigr)
 +N'\delta-D(J-J')-n\bigl(R(q_g)-R'(q_g-g)\bigr)>0,
 \quad q_g=m+\iota(b-g).
\]
Use reduced excess
\(\eta=\min(A-D,(\delta-4D)/3)\) in **every offset-four row**:
E6, Q1, J7 and K7. All other rows use \(A-D\). In particular Q1
is not silently checked with the larger excess from the old prose.
Check both height endpoints after direct truncation, both weighted
endpoints, the breakpoint \(D+3A\) when applicable, and every
\(0\le g\le b+\lceil m/\iota\rceil\). Affinity on the two sides
of that breakpoint follows from
\(H-h_{\max}\ge\max(V,m+\iota b+W)\), checked in each row.
There are **10,852 strict signed comparisons**.

Use the ordinary linear proper-section price for J7. Its proof extends
verbatim to index seven: the recurrence increment is still
\((h-1,d-1,w-2)\), and the initial third jet fits twice that body.
All other section prices are the original mixed-Hilbert prices. Each
is affordable even with the unreserved prefix \(F(0)\).

### Exhaustion and budget

The remaining product has index at most seven, so it is empty, one
factor, or a pair of indices \((3,3)\) or \((3,4)\). The prior exact
pair maximization gives
\(126874437900016307300944448469058662912\), affordable after
adding \(F(0)\).

For singletons enumerate every
\[
 3\le w\le7,\quad 1\le a\le\lfloor w/3\rfloor,\quad
 2a\le z\le\lfloor(w+a)/2\rfloor,\quad
 \lceil w/3\rceil\le d\le32,\quad d\le h\le560.
\]
The extra-degree interval follows from
\(2(j+2\ell)\le i+2j+3\ell+\ell\le w+a\).
All **183,828** shapes are covered: **98,598** directly and **85,230**
by signed or uniform intervals covering every integer weighted degree
from \(\max(dD,4D+3)\) through \(67A-1\). The latter is a valid upper
endpoint from Primary. Impossible degree combinations are harmlessly
overcounted.

The largest complete bill is
\[
 154093093893108400322693526989851798653 < B_0,
\]
at the direct shape \((h,d,w,a,z)=(247,10,6,1,3)\), leaving
\(2093728850256106128627537049725832\) labels. Projection to one
column preserves the original nonjoint supports for any hypothetical
\(B_0+1<p\) labels by avoiding that many proper linear subspaces.
Thus the scalar bound extends to every positive width. Since
\(B_0\le\lfloor p/2^{128}\rfloor\), this proves the safety theorem
stated at the beginning; monotonicity covers all smaller radii.

## Verification, limits, and unsuccessful alternatives

The verifier reads no optimization output. It reconstructs all ranks,
source moments, division losses, mixed prices and covering intervals
from its explicit integer profiles. Its regression assertions fix the
comparison counts, shape counts, maximum bill and budget. Independent
small fiber compression checks the interval ranks; raw monomial sums
also check reduced populations with the jet-degree cap below the index
cap. These checks supplement the volume and recurrence controls above.

Before the sparse elimination, joint rational Nelder--Mead cap searches
on the extra-maximum-two index-six branch stalled near 322.10 million
agreements. A second cap on \(j+\ell\) did not improve the tested hard
degree-eleven profiles. Enlarging scalar height alone did not repair
the uniform Tall tests: their limiting surplus remained negative.
The successful changes use a different direct chart and preserve the
extra cap in both sides of the earlier interpolation calculation.
No global optimum of the cap search is claimed.

At the final profiles the smallest normalized signed margin is in E6,
at \((h,d,\delta,g)=(340,8,D+3A,4)\). Tall-five is another narrow
comparison. Further optimization would have to keep these tests, the
complete degree coverage, and the removal budget valid together.
The smooth-domain eighth-rate upper failure bound 926,941,185 still
leaves a large interval in the sponsor field range. This result is
neither an exact threshold nor a prize solution.

Proof status is deliberately separated:

* **Kernel-checked:** [PrizeCascade.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeCascade.lean)
  proves the sparse-support implication, the volume identities for all
  rational parameters, and three exact production prices. Every
  declaration's `#print axioms` output is contained in
  `propext`, `Classical.choice`, `Quot.sound`.
* **Written mathematics:** the general sparse-separant count, the
  complementary direct price, the capped division telescope, and the
  full arbitrary-grid MCA theorem using the inherited rank, geometric
  section and persistence proofs.
* **Exact computation:** all nine sources, sixteen cuts, 10,852 signed
  comparisons, 183,828 singleton shapes and the complete budget.
* **Open:** end-to-end Lean formalization of that MCA theorem and the
  exact production threshold. No new axiom, admission or conjecture is
  used in the improvement.

Run the focused checks with

```sh
python3 -B scripts/probes/probe_pp26_cascade.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeCascade.lean
```
