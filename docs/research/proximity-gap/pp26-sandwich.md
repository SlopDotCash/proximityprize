# Degree-resolved diagonal contraction excludes two more dimension splits

**Theorem (written proof).** Set
\[
 n=2^{30},\quad D=2^{29}-1,\quad
 B=154095187621958656428822154526901524485
   =\lfloor p_{\rm BLS}/2^{128}\rfloor.
\]
Over every field of characteristic zero or greater than \(n\), on every
injective \(n\)-point grid, at every positive finite interleaving width,
consider distinct messages of degree at most \(D\) agreeing with one word
on at least \(A\) sites each. For **every** selection of exactly \(A\)
marked agreements per message, let \(r\) be the message affine dimension
and \(s\) the affine dimension of the monic complementary locators.
If
\[
 546457892\le A\le n,\qquad M>B,
\]
then
\[
 r+s\ge133,\qquad r+s=133\Longrightarrow 61\le r\le72.       \tag{1}
\]
In particular this applies at the BLS half-rate predecessor
\(A=549453955\), or \(524287869\) errors. The new excluded splits are
\((r,s)=(60,73),(73,60)\). The total-size recurrence in
[secant-rank.md](secant-rank.md) does not exclude either split.
At this agreement count the population ceiling under \(r+s\le132\)
also improves from
\(152338837105796110652869396330325928600\) to
\[
 140457559935390841199589537827082032850.                    \tag{2}
\]
The [square-rank argument](pp26-squares.md) imposes further conditions
on the surviving splits. The balanced cases at sum 133 and the exact
unrestricted prize threshold remain open.

The new ingredient is to keep the tensor degree during contraction.
The resulting cubic and quadratic boundary counts retain information
that summing before contraction loses. No Schur classification,
Gröbner specialization, generic Hilbert-series conjecture, or
characteristic-zero transfer is used.

## The actual polynomial and locator spaces

Translate by one message. In the scalar case put
\(U=\langle f_i\rangle\), \(V=\langle L_i\rangle\), so
\(\dim U=r\), \(\dim V=m=s+1\). Write
\(e=n-A\), \(g=A-D\). If \(Y\) represents the translated received word
and \(Z\) is the grid vanisher, the linear map
\[
 H(L)=YL\bmod Z
\]
satisfies \(H(L_i)=f_iL_i\), since both sides agree on the grid and
\(D+e<n\). This is the shared-label relation, not a relation on
arbitrary independent pairs of polynomials.

As in [the diagonal filtration](locator-product-rank.md#simultaneous-diagonal-conditions),
let \(W_a(C,E)\subset C^{\otimes a}\otimes E\) be symmetric in its
first \(a\) variables and vanish when any first variable equals the
last variable. Then
\[
 M\le T(U,V):=\sum_{a\ge0}\dim W_a(U,V).                    \tag{3}
\]
For completeness, filter label functions by
\(\lambda(L_i)Q(f_i)\), \(\deg Q\le a\). A vector annihilating degree
\(a-1\) gives the tensor
\(\sum_i c_i L_i(T)\prod_{h=1}^a f_i(X_h)\).
On a diagonal replace \(f_i(T)L_i(T)\) by \(H(L_i)(T)\); linearity
makes every coefficient zero. The kernel is exactly the annihilator
of degree \(a\). Monicity and distinct messages ensure eventual
separation of all labels. Moreover \(W_a=0\) for \(a\ge\dim E\):
evaluation at that many independent indeterminates is injective on
\(E\). This proves (3), without division by factorials.

For finite interleavings pack coordinates with distinct powers of a
transcendental. Hits and distinctness survive, locator dimension stays
fixed, and message dimension can only decrease. If original dimensions
sum to 133 and packing decreases the sum, the sum-at-most-132 exclusion
already applies. Otherwise the same dimensions survive. Thus (1)
uses the original affine dimensions too.

## Remove the small-degree alternatives

We use the written generic-root lemma and subspace-separation theorem
proved in [secant-rank.md, Sections 1–3](secant-rank.md).
Here are the precise hypotheses and numerical alternatives being used.
For \(E=U,V\), express the ratios of a basis through a Lüroth parameter
\(t_E=a_E/b_E\) of height \(h_E\). Its base-point-free birational series
has degree \(d_E\), with
\[
 r-1\le d_U,\quad s\le d_V,\quad
 d_Uh_U\le D,\quad d_Vh_V\le e.
\]
These parameters may differ. The elementary shared-label bound
\(M\le\binom{r+s}{r}\) leaves, at sum 133, just \(57\le r\le76\).
Throughout this range
\[
 h_U\le\lfloor D/(r-1)\rfloor<g,\qquad
 h_V\le\lfloor e/s\rfloor<g,                               \tag{4}
\]
because \(A\ge D+\lfloor D/56\rfloor+1=546457892\).
The verifier checks (4) and the smaller sums as exact integers.

Multiplying either row family by its two parameter polynomials
produces a plane at each label. Every crossed pair still has a
nonzero site by (4). The subspace separation inequality gives
\[
 M(s+1)\le\binom{s+d_U+3}{s},\qquad
 M(r+1)\le\binom{r+d_V+1}{r}.                              \tag{5}
\]
Thus if \(d_U\le r+1\), use the first bound with upper index
\(r+s+4\); if \(d_V\le s+3\), use the second with the same index.
For every split claimed excluded below, these small-degree bounds
are already below \(B\). We may consequently assume
\[
 d_U\ge r+2,\qquad d_V\ge s+4=m+3.                        \tag{6}
\]
This case split is essential: (6) is not asserted for all lists.

## A product-rank floor on the entire interior

Let \(U_i,V_j\) be the kernels of \(r-i,m-j\) independently chosen
generic point conditions, respectively, and set
\(R(i,j)=\dim(U_iV_j)\). All these computations take place over
independent transcendental extensions. They do **not** assert the
same ranks for every specialization of the point conditions.

The generic-root lemma under (6) gives
\[
 R(2,j)\ge j+\min(j,4),\qquad R(i,2)\ge i+\min(i,5).        \tag{7}
\]
The hypotheses of that lemma hold: the series degrees are at most
\(D,e<n<\operatorname{char}F\) in positive characteristic. Along each
positive row and column the increments of \(R\) are positive integers
and nonincreasing. One proof chooses an evaluation-dual basis at
independent generic points: a new basis member increases product rank
at its own point; the subspace dimension formula gives diminishing
increments. Generic ranks depend only on the numbers of conditions.

The earlier argument gives \(R(3,3)\ge8\) and \(R(3,4)\ge10\).
We additionally need
\[
 R(4,3)\ge10.                                             \tag{8}
\]
If instead \(R(4,3)\le9\), (7) gives \(R(4,2)\ge8\); concavity
then implies \(R(4,m)\le m+6\). Positive growth from
\(R(2,m)\ge m+4\) gives \(R(3,m)\ge m+5\). The column increment
from 3 to 4 is consequently at most one. Column concavity forces
\(R(r,m)\le m+r+2\), contradicting the lower bound \(r+m+3\)
obtained by starting at \(R(r,2)\ge r+5\) and increasing \(j\).
Here \(r,m\ge5\), as they are in every numerical application.

Starting from (8) or \(R(3,4)\ge10\), positive growth yields
\[
 R(i,j)\ge i+j+3\quad(i,j\ge3,\ (i,j)\ne(3,3)).            \tag{9}
\]
At \((3,3)\) use 8 instead. These are lower bounds, not assertions
of equality for the actual products.

## Keep the degree through both contractions

Write \(w_a(i,j)=\dim W_a(U_i,V_j)\). We have
\[
 w_0(i,j)=j,\quad w_1(i,j)=ij-R(i,j),\quad
 w_a(i,j)=0\ (a\ge j),\quad w_a(1,j)=0\ (a>0).             \tag{10}
\]
Evaluating the first message variable at a fresh generic point has
kernel \(W_a(U_{i-1},V_j)\) by symmetry. Its image belongs to
\(W_{a-1}(U_i,V_{j-1})\) by the diagonal condition. Hence
\[
 w_a(i,j)\le w_a(i-1,j)+w_{a-1}(i,j-1)\quad(a\ge1).        \tag{11}
\]
The fresh condition occurs on only one side in each child, so the
two sets of point conditions remain independent along every path.
The crucial improvement is to use (9) directly at degree one,
instead of replacing it by the weaker degree-one part of (11).

We also use a pencil bound. For \(C=\langle u_0,u_1\rangle\), put
\(R=u_1/u_0\), a nonconstant rational function. Writing symmetric
tensors in the basis indexed by the number of \(u_1\) factors,
the diagonal condition says that successive coefficients differ
by multiplication by \(-R\). Therefore
\[
 \dim W_a(C,E)=\dim K_a,\qquad
 K_a=\{v\in E:v,Rv,\ldots,R^av\in E\}.
\]
Multiplication by \(R\) injects \(K_a/K_{a+1}\) into
\(K_{a-1}/K_a\). If a drop is zero, all following drops are zero;
a nonzero stable space would contain infinitely many independent
powers of \(R\) times a nonzero vector, which is impossible.
Thus the dimension drops by at least one until it reaches zero.
Using \(\dim K_1\le(j-4)_+\) from (7),
\[
 w_a(2,j)\le(j-a-3)_+\quad(a\ge1).                        \tag{12}
\]
This argument works without factorial inverses in every characteristic.

Equations (9)–(12), degree by degree, now give, for \(a\ge1\),
\[
 w_a(3,j)\le
 \begin{cases}
 (a+1)(j-a-3)+2,&j-a\ge3,\\
 1,&j-a=2,\\
 0,&j-a\le1.
 \end{cases}                                             \tag{13}
\]
For \(a=1\) these are precisely the product-rank floors. For
\(a\ge2\), induction using (11) and (12) proves the formula:
when \(j-a\ge3\) add \(j-a-3\) to
\(a(j-a-3)+2\); at the two remaining boundaries (12) is zero.
Summing the arithmetic progression gives the **cubic edge**
\[
 T(U_3,V_j)\le1+\binom j2+\binom{j-2}3\quad(j\ge3).        \tag{14}
\]
For the other edge, (8)–(12) give, for \(i\ge4\),
\[
 w_1(i,3)\le2i-6,\qquad
 w_2(i,3)\le\binom{i-4}2,\qquad w_a(i,3)=0\ (a\ge3).
\]
Indeed \(w_2(4,3)=0\), and each subsequent step adds at most
\((i-5)_+\). Thus the **quadratic edge** is
\[
 T(U_i,V_3)\le2i-3+\binom{i-4}2\quad(i\ge4).              \tag{15}
\]
Binomial coefficients with the lower index exceeding a nonnegative
upper index are zero.

Define \(F(3,j)\) by (14), \(F(i,3)\) for \(i\ge4\) by (15),
and \(F(i,j)=F(i-1,j)+F(i,j-1)\) in the remaining interior.
Summing (11), including \(W_0\) only once in the first child,
proves \(M\le T(U,V)\le F(r,s+1)\) in case (6).
At \((3,5)\) the new cap is 12 instead of 13; at \((4,3)\)
it is 5 instead of 6. These improvements propagate to the
production dimensions.

There is also a compact closed form. For \(x=i-3\), \(y=j-3\),
\(v=x+y\),
\[
 F(i,j)=4\binom vx+\binom{v+1}{y+2}
       +3\binom v{x+1}+2\binom v{x+2}+\binom v{x+3}.       \tag{16}
\]
Pascal's identity proves the interior recurrence. On the two edges
it gives \(4+\binom{x+1}2\) and
\(4+3y+2\binom y2+\binom y3\), respectively, equal to (14)–(15).
The formula avoids a large recursive computation in the proof kernel.

## Audited BLS comparisons

All entries below are exact integers. The two small-degree bounds
at either new split have maximum
\(119432000911583015355906858367922295375<B\).

| \((r,s)\) | Previous high-degree cap | Degree-resolved cap | Margin below \(B\) |
|---|---:|---:|---:|
| (60,73) | 165147498332955295682335411171878009450 | 152675511774517861051832667862599092400 | 1419675847440795376989486664302432085 |
| (73,60) | 160263230367959888296556693773960553850 | 147791243809522453666053950464681636800 | 6303943812436202762768204062219887685 |

The verifier checks every split. At sum 133 the old recurrence plus
(5) excludes \(r=57,58,59,74,75,76\); the new recurrence additionally
excludes 60 and 73. All other outside splits are excluded by the
binomial bound. For (2), the central binomial at sum 130 is already
smaller than the claimed ceiling. At sums 131 and 132 test every
split whose binomial exceeds that ceiling, using both alternatives
in (5) and the new high-degree cap. Their maxima are
\(70318723702074556949746338049951409775\) and the number in (2).

The balanced comparison is a useful obstruction to overclaiming:
\[
 F(66,68)=279201716729445965042280074311722647250>B.
\]
A first attempt using only a larger pencil-root count and the old
small-cell totals also failed to exclude the balanced split. Keeping
degrees improves that attempt, but still does not prove the sum-134
bound. A failed upper-bound test does not construct an actual list.

## Reproduction and proof boundary

Run the standalone exact verifier:

```sh
python3 -B scripts/probes/probe_pp26_sandwich.py
```

It compares four calculations: degree-by-degree dynamic programming,
the two-edge Pascal recurrence, a first-exit lattice path sum, and
the five-binomial closed form. It checks the complete rectangle \(3\le i,j\le78\), both
small-degree alternatives, all dimension splits used above, and all
stated margins. No floating point or imported campaign checker is used.

There are also 333 exact diagonal-map nullity checks, including
characteristics 2 and 3 to detect accidental factorial division,
and sparse high-degree series at 101, 1009 and the BLS prime.
One **retained negative control** at 101 has \(R(4,3)=9\) after
specific point cuts. This is a nongeneric specialization; the theorem
uses algebraically independent points. The same fixed cuts over 1009
and BLS pass the stated bounds. These examples neither prove nor
replace the generic-root lemma.

Finally, 105 actual list members across three fields verify the
35-label equality family on a 16-point smooth grid: every message
has degree at most five and exactly seven hits; the complementary
locator has degree nine; \(H(L_i)=f_iL_i\) holds; message and locator
linear dimensions are 3 and 5; the diagonal dimensions are
\((5,8,9,8,5,0)\), summing to 35. This low-degree family shows why
one must retain the small-degree case split.

The general polynomial argument and its use of the generic-root
lemma are **written mathematics**. The Python results are
**reproducible exact computational evidence**, not kernel proofs.
No full-prize solution, numerical independence-of-characteristic
claim, or conjectural classification is asserted.


[PrizeSandwich.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeSandwich.lean)
**kernel-checks** (8) from the supplied concavity and rank data,
the degree-profile propagation in (13), both edges and Pascal's
identity for (16), the abstract two-edge majorant, and both new
sector comparisons. It also checks the sum of the cubic-edge degree
profile through dimension 78 and explicitly verifies that the balanced
split is above budget. All printed axiom sets are contained in
`propext`, `Classical.choice`, `Quot.sound`; the closed numerical
comparisons and finite edge check use no axioms. There are no new
admissions. The map construction, pencil argument and actual polynomial
inputs remain the written proof above, so this is not an end-to-end
kernel proof of (1).

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeSandwich.lean
```
