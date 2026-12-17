# Survivor-conditioned partial summation at rate one eighth

**Written theorem with an exact arithmetic certificate.** Let

\[
 n=2^{30},\quad k=2^{27},\quad D=k-1,\quad A=322199888,
\]
\[
 P_{\rm BLS}=52435875175126190479447740508185965837690552500527637822603658699938581184513,
 \qquad B_0=\lfloor P_{\rm BLS}/2^{128}\rfloor
 =154095187621958656428822154526901524485.
\]

For every prime \(p\ge P_{\rm BLS}\), every injective evaluation map from
an \(n\)-element set into \(\mathbb F_p\), every positive interleaving
width, and every pair of received words, at most \(B_0\) scalars have a
polynomial witness of degree below \(k\) agreeing on at least \(A\) sites
on which the pair has no joint degree-below-\(k\) explanation.
Consequently **751,541,936 errors are MCA safe at tolerance \(2^{-128}\)**.
A first failure, if one exists, is at least **751,541,937**.

This adds **35,112 safe errors** to the newest preceding eighth-rate
bound, 751,506,824, in [the interval-capped determinant](mca-interval-minor.md).
No subgroup property, genericity assumption on the grid, or upper bound on
\(p\) is required for safety. The exact threshold remains open. For arbitrarily large primes,
a first failure need not exist.

The new step is to sum the prices of disjoint factor removals across
three rounds while retaining the degree of the final survivor. This
makes direct counting affordable on additional height intervals. Signed
determinants then need to cover only the complementary height intervals.
The predecessor reserved a fixed triple in Early alone and added the
full Middle and Peel charges. Here the same surviving factor is reserved
in every round, and the earlier removals share one degree allowance.

## 1. A partial-summation inequality for additive degrees

This statement applies to any finite number of rounds and any finite
number of additive nonnegative degree coordinates. Work coordinatewise.
Let \(r_j\ge0\) be the degree removed in round \(j\), let \(s\ge0\) be the
degree of the final survivor, and suppose the entry bounds satisfy

\[
 s+\sum_{i\ge j}r_i\le E_j.
\]

For nonnegative unit prices \(c_j\), set \(M_{-1}=0\) and
\(M_j=\max_{0\le i\le j}c_i\). Then

\[
 \boxed{\quad
 \sum_j c_jr_j\le
 \sum_j(M_j-M_{j-1})(E_j-s).
 \quad}                                                     \tag{1}
\]

Indeed replace each \(c_j\) by \(M_j\), expand
\(M_j=\sum_{i\le j}(M_i-M_{i-1})\), interchange the two finite sums,
and use the entry inequalities. All coefficients in the last step
are nonnegative. Summing (1) over the degree coordinates proves its
vector version. If the first price dominates all subsequent prices,
(1) reduces to \(c_0(E_0-s)\). It remains valid when prices cross or
when an intermediate round removes nothing.

The three-round scalar theorem and its dominating-first-price corollary
are kernel-checked in
[PrizeEighth.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeEighth.lean).
The general finite-round statement above is a written argument. Prices
may depend on a fixed survivor \(s\): the proof is applied after fixing
that survivor. This does not change the interpolation or removal order.

### Mixed degree prices

Use the actual triple \((h,d,w)\) of total degree (including the challenge
scalar), jet degree, and derivative index, over \(K=\mathbb F_p(X)\).
These maxima add under multiplication of nonzero polynomials. In the
notation of [the two Hilbert differences](mca-hilbert-cuts.md), put

\[
 216P_5(a,b,c)=360(2ab-b^2)c^3-330ac^4+85c^5,
 \qquad J_5(L;g,u)=D_gD_uP_5(L)/20.
\]

A regular irreducible factor of actual degree triple \(g\), cut properly
by an auxiliary of upper triple \(u\), costs at most
\(4k^3J_5(L;g,u)\) bad labels before rounding, when
\(L\) contains its triple with two extra index units and satisfies the
strict chamber and persistence conditions. This is the general Segre
price proved in [Hilbert cuts, §§2–3](mca-hilbert-cuts.md) and
[capped ranks, §3](mca-capped-rank.md). It is linear in \(g\).

For clarity, its geometric inputs are: the two multiple spaces in the
coordinate ring and their coprime overlap give the double Hilbert
difference; adjoining the fourth jet as a projective line contributes
four to the degree; the regular derivative graph is a proper section;
three further degree-\(k\) sections suffice by the fixed-scalar rank
argument. The last curve is counted using its scalar powers and the
full nonjoint agreement support. Positivity of each coefficient in
\(g\) is checked before any enlargement of a degree vector. The
counts for distinct removed factors can be summed before rounding.
These geometric statements are written inputs, not new Lean theorems.

Here the three entry bounds and auxiliary bounds are

| Round | Entry \(E_j\) | Common auxiliary upper triple \(u_j\) |
|---|---|---|
| Early | (3620,160,64) | (5150,290,119) |
| Middle | (1170,57,16) | (42750,2880,1200) |
| Peel | (560,32,10) | (244500,5281,2112) |

For a possible final triple \(s\), put \(g_j=E_j-s\). Choose

\[
 c_j^{\rm emb}=\max((g_j)_w+2,3),\quad
 b_j^{\rm emb}=\max((g_j)_d,c_j^{\rm emb}+1),\quad
 a_j^{\rm emb}=\max((g_j)_h,b_j^{\rm emb}+1,8).
\]

Call this embedding triple \(L_j(s)\). It contains the required
supports even when a residual height or degree is zero; it satisfies
\(a>b>c\ge3\) and \(ka\ge n-A+1\). Define the three-coordinate price
vector

\[
 v_{j,t}(s)=4k^3J_5(L_j(s);e_t,u_j).
\]

Every entry is positive in the verifier. Let \(M_j(s)\) be the
coordinatewise running maximum of these vectors, and define

\[
 F(s)=\left\lceil\sum_{j=0}^2
       (M_j(s)-M_{j-1}(s))\mathbin\cdot(E_j-s)\right\rceil.    \tag{2}
\]

Every factor removed in these rounds is distinct from the final
survivor and from factors removed in other rounds. Additivity bounds
its tail sums as in (1). Thus (2) pays for all three rounds. A final
pair or an empty remainder can use \(s=0\); that only increases the
available degree bounds. Conditional pricing is also valid for a
single survivor subsequently handled by an auxiliary.

The unchanged exceptional estimate from
[higher variation](mca-higher-variation.md), evaluated on \((3620,160,66)\),
is

\[
 E_{\rm exc}=4352542196788270180937353264864555166.
\]

It covers the singular and lower-order pieces before regular deletion.
The unreserved prefix is

\[
 E_{\rm exc}+F(0)=11553590770902602602478052784247533726.         \tag{3}
\]

## 2. Interpolation, strictness, and the first three removals

Use the scalar projection, fixed full nonjoint supports, \(A\) marked
agreements, strict factor assignment and regular-factor deletion of
[third-order MCA](mca-third-quotient.md) and
[the signed determinant](mca-signed-minor.md). An overrun of \(B_0\)
provides \(B_0+1<p\) labels; projecting the columns can preserve the
nonjointness of each selected support by avoiding that many proper
linear subspaces. This reduces arbitrary positive width to one.

For a monomial with scalar exponent \(c\) and jet exponents
\((u,i,j,l)\), put \(t=u+i+j+l\), \(I=i+2j+3l\). Uniform spaces have
caps \((c+t,t,I,l)\le(H,V,W,L)\), with
\(V=\lfloor(mA-1)/D\rfloor\). Their source surplus is
\(mAN-DJ-nR(m)\), with the exact capped local rank. The ordinary
division telescope subtracts

\[
 \eta\sum_{r\ge1}N\left(H-rx,
 \min\left(V-ry,\left\lfloor\frac{mA-1-r\lfloor bD\rfloor-(r-1)\eta}{D}\right\rfloor\right),
 W-rz,L-ra_0\right)                                        \tag{4}
\]

for each corner \((x,y,z,b,a_0,\eta)\). Negative caps contribute zero.
The strict comparisons in the verifier force a proper auxiliary when
the corresponding corner is occupied. Each active regular factor has
index at least three and weighted degree \(\delta\ge4D+3\).

Use these uniform profiles:

| Role | \(m\) | \(W\) | \(H\) | \(L\) | \(V\) |
|---|---:|---:|---:|---:|---:|
| Primary | 67 | 64 | 3620 | 16 | 160 |
| Early, height | 121 | 119 | 4900 | 29 | 290 |
| Early, degree and index | 121 | 119 | 5150 | 29 | 290 |
| Middle | 1200 | 1200 | 42750 | 300 | 2880 |
| Peel | 2200 | 2112 | 244500 | 528 | 5281 |
| Tall | 12000 | 11490 | 20000000 | 2959 | 28806 |
| Short | 6000 | 6060 | 112000 | 1515 | 14403 |

Early uses corners \((1171,1,3,4)\), \((58,58,3,58)\),
\((6,6,17,6)\), choosing its smaller height only for the first.
Middle uses \((561,1,3,4)\), \((33,33,3,33)\), \((4,4,11,4)\).
Peel uses \((3,3,8,4)\). Here omitted \(a_0,\eta\) mean
\(1,A-D\). Thus the successive remaining products fit the entry
triples in the preceding table, and the last product has index at most
seven. Early prices use the common height upper bound 5150 even
though two interpolation spaces are used.

Simply lowering \(A\) in the predecessor fails: at 322200000 its
primary surplus is \(-3177339327159864\); several strip tests also
fail. Increasing every height together is insufficient for Early,
since its height corner and degree corner need different profiles.
The two heights above handle that conflict. All seven surpluses and
all seventeen strip comparisons are checked afresh at the stated \(A\).

## 3. Direct counting before the signed test

Let \(C(h,d,w,a)\) be the direct single-factor price of
[capped ranks, §3](mca-capped-rank.md), implemented as `c.single` in the
verifier. It uses low-index elimination for \(w=3,4\), the linear
third-jet recurrence and its last-exponent Hilbert subtraction for
\(a=1,5\le w\le7\), and the quadratic separant graph for \(a=2\).
These formulas count all assigned regular labels without needing a
proper auxiliary on the remaining factor.

For each fixed \((d,w,a)\), enumerate every actual \(d\le h\le560\)
and retain those satisfying

\[
 E_{\rm exc}+F(h,d,w)+C(h,d,w,a)\le B_0.                     \tag{5}
\]

The verifier proves by exhaustive integer comparison that this set
is an initial interval. Write its upper endpoint as \(h_*(d,w,a)\),
using \(d-1\) for an empty interval. For the critical linear index-six
branch the endpoints for \(d=2,\ldots,13\) are

\[
 491,469,450,432,416,400,324,273,236,208,187,170.
\]

For linear index five at \(d=14,15,16,17\) they are
\(312,288,268,251\). A signed row on a height interval \([x,y]\)
therefore needs to be proved only on

\[
 [\max(x,d,h_*(d,w,a)+1),y].                                \tag{6}
\]

If this interval is empty there is nothing left to prove for that
row and degree. This use of (5) is why low-height signed corners may
be omitted. It does not presume nonexistence of the factors there.

## 4. Signed determinants on the complementary intervals

Keep every row and every auxiliary size in
[the interval-capped certificate](mca-interval-minor.md), with exactly
these changes:

* Set the upper weighted endpoint in E1, E2d, E3 and E3x to
  \(T=\lfloor27D/2\rfloor=1811939314\).
* Replace the E4a upper height 305 by 300, and the E4b lower height
  305 by 300. The closed intervals meet. E4b still treats both
  degrees 14 and 15.
* Restrict every signed height interval by (6). Retain the old split
  \(Q=1447277727\), not a recomputed split at the new \(A\).

For \((w,a)=(6,1)\), the actual degree \(z=\max(j+2l)\) is two or
three. Check both values with the separate cap and slope choices in
[mca-interval-minor.md](mca-interval-minor.md). All other rows retain
the original four caps. The new cap is additive, preserved by
recentering the zeroth jet, and retained in both local images.

Here is the precise sufficient test. Let \(N,J\) be the population
and degree sum on the full cap space and \(N',J'\) those after
subtracting all actual factor caps. Put \(b_0=N-N'\), and for each
integer \(g\ge0\) put

\[
 q_g=m+\iota(b-g),\qquad
 \lambda_g=R(q_g;\widehat C)-R(q_g-g;\widehat{C-c_f}),
\]

where a nonpositive order has rank zero and the hat omits only the
jet-degree cap. The inequality is

\[
 b_0((m+\iota b)A-\iota(\delta+\eta))
 +N'\delta-D(J-J')-n\lambda_g>0.                            \tag{7}
\]

Take \(\eta=A-D\) for \(b\ne4\). For both rows with \(b=4\),
E6 and Q1, use the [single-factor contact estimate](mca-eighth-minor.md)
\(\eta=\min(A-D,(\delta-4D)/3)\). The complementary multiplication and
evaluation minors give degree at most \(D(J-J')-N'\delta\).
At each grid site the quotient image loses at most \(\lambda_g\)
independent Taylor coefficients because it contains the specified
factor multiples. The contact sum gives the other term in (7).
A positive comparison contradicts full evaluation rank on the
quotient and supplies a proper auxiliary. This is the existing
signed-minor proof with smaller height ranges; no new determinant
identity is assumed.

For every fixed \(d,g\), (7) is separately affine in \(h,\delta\)
on either side of the \(b=4\) breakpoint \(D+3A\). In all rows
\(H-y\ge\max(V,m+\iota b+W)\), so every contributing layer fits the
scalar cap. Consequently population and degree sum, and each local
rank, are affine in \(H-h\). The verifier computes their values at
\(H,H-1\), then uses the resulting exact affine expression. It tests
both endpoints of (6), both weighted-degree endpoints, the \(b=4\)
breakpoint if present, and **every**
\(0\le g\le b+\lceil m/\iota\rceil\). Both local ranks are zero
past this range. There are **15,296 strict comparisons**.

The least normalized margins \(\lfloor(7)/(mb_0)\rfloor\) are:

| Row | \(z=2\) | \(z=3\) | No extra cap |
|---|---:|---:|---:|
| E1 | 0 | 174449 | — |
| E2a | 544617 | 355113 | — |
| E2b | 630862 | 489402 | — |
| E2c | 457714 | 356415 | — |
| E2d | 18455 | 226450 | — |
| E3 | 9978 | 217827 | — |
| E3x | 31507 | 140947 | — |
| E6 | 31946 | 129388 | — |
| E4a | — | — | 77561 |
| E4b | — | — | 169569 |
| E5 | — | — | 61006 |
| Q1 | — | — | 351330 |
| Q2 | — | — | 268147 |

The zero floor in E1 is strictly positive before flooring. At
\((h,d,w,a,z,g,\delta)=(274,9,6,1,2,5,9D)\) the exact normalized
margin is

\[
 \frac{1923119686400017426032872920271969}
      {2090955236926559821227161912400000}>0.
\]

At one fewer agreement its numerator is
\(-527479851277910684445360841060831\). Moreover (5) fails at this
height: the complete direct bill is
154453549244200823666147436895882494275, above \(B_0\).
At height 273 it is 153914310388709145219413274552965577409, below
\(B_0\). Thus the signed corner is actually required by this routing.
The failed adjacent comparison is a limit of these fixed sufficient
tests, not a failure witness or evidence that the true threshold is
adjacent.

## 5. Every remaining case and the final budget

After Peel, every factor uses at least three index units. An empty
remainder costs only (3). A pair has indices \((3,3)\) or \((3,4)\).
Use the prior exact low-index pair maximization over the shared height
and jet-degree budgets. Its bound is
126874437900016307300944448469058662912, and adding (3) stays below
\(B_0\). No three factors can remain.

For a singleton enumerate

\[
 3\le w\le7,\quad1\le a\le\lfloor w/3\rfloor,\quad
 \lceil w/3\rceil\le d\le32,\quad d\le h\le560.
\]

This is **117,490** shapes. First apply (5) when possible. Otherwise
union the applicable closed weighted-degree intervals from the signed
rows and from Tall and Short, starting at
\(\max(dD,4D+3)\). The primary ensures \(\delta<67A<p\), and the
verifier conservatively covers all integer degrees through
\(P_{\rm BLS}\).

Tall uses
\((3,3,7,7)\), \((3,3,7,4,1,D)\),
\((2,2,6,27/2)\), \((2,2,6,13,2)\), \((2,2,5,18)\).
The reduced-excess corner applies through \(4D+3\eta+2\).
For the rational corner use the weaker integer lower bound
\(\lfloor27D/2\rfloor\) in both the debit and coverage. Short uses
\((326,13,5,13)\), \((359,12,5,12)\), \((394,11,5,11)\),
\((451,10,5,10)\), \((501,9,5,9)\), only at index five.

Signed or Tall/Short treatment costs (3) plus its single auxiliary
charge, with the linear price when appropriate. Each of these sums
is checked against \(B_0\). The old direct index-five boxes are also
checked as a conservative fallback, but none is needed: the exhaustive
routing gives 56,395 direct shapes, 61,095 shapes covered throughout
by signed/uniform intervals, and zero uncovered shapes.

The largest complete bill among the selected direct routes, all
auxiliary alternatives, and the pair bound is

\[
 154090623782345794713161385296339627039 < B_0,
\]

attained in the direct enumeration at \((h,d,w,a)=(61,23,7,1)\).
The spare is **4563839612861715660769230561897446** labels.
This concludes the scalar count. Projection and
\(B_0\le\lfloor p/2^{128}\rfloor\) give the theorem for every positive
width and prime in the stated range. Monotonicity gives all smaller
error radii.

## 6. Verification and the remaining gap

Run from the checkout:

```sh
python3 -B scripts/probes/probe_pp26_eighth.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeEighth.lean
```

The verifier uses integers and `Fraction` throughout. It recomputes
all uniform ranks, division losses, signed ranks, moments, coverage
and degree prices; it reads no saved search data. It independently
checks small capped-rank counts by compressing suffix-coordinate
fibers, compares moments with explicit monomial sums, and checks
12,288 abstract partial-summation instances. It also checks 27 mixed
Hessians against termwise differentiation of the volume polynomial. Its final regression
assertions include the complete case counts, budget maximum, and
both adjacent signed numerators. The underlying large lattice-count
routines are those of the prior certificate.

Proof status:

* **Kernel-checked:** the three-round partial-summation inequality,
  its first-price corollary, and the signs of the displayed integer
  numerators. All three declarations report only `propext`,
  `Classical.choice`, and `Quot.sound` under `#print axioms`.
* **Written mathematical argument:** the arbitrary-grid MCA theorem,
  using the existing interpolation, local-rank, Hilbert-difference,
  regular-graph and persistence proofs linked above, with the new
  survivor-conditioned accounting and case routing proved here.
* **Exact computational certificate:** all 15,296 signed comparisons,
  seven uniform profiles, seventeen strip comparisons, 117,490
  residual shapes, and the final integer label budget.
* **Open:** an end-to-end Lean proof of the MCA theorem and the exact
  production first failure. Even on smooth grids in the sponsor field
  range, the known eighth-rate failure bound 926,941,185 remains far
  above this lower bound. No capacity theorem or characteristic-zero
  transfer is used to close that gap, and no new conjecture is needed
  for the improvement proved here.
