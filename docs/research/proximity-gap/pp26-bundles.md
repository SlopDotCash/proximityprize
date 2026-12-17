# Multiplicity in rational pencil powers

## Population theorem

Put
\[
 n=2^{30},\quad D=2^{29}-1,\quad
 B=\lfloor p_{\rm BLS}/2^{128}\rfloor
  =154095187621958656428822154526901524485.
\]
In characteristic zero or characteristic greater than \(n\), take any
injective \(n\)-point grid and any finite list of distinct degree-at-most-\(D\)
messages agreeing with one word on at least \(A\) sites each, where
\(546457892\le A\le n\). For every marking of exactly \(A\) agreements
per member, let \(r\) be the affine message dimension and \(s\) the affine
dimension of the monic complementary locators. Then
\[
 r+s\le132\quad\Longrightarrow\quad
 M\le C=130210942532276696181699819029880187378.                 \tag{1}
\]
This holds at every positive finite interleaving width, by the scalar
packing argument below. In particular it applies at half rate over the
BLS scalar field, tolerance \(2^{-128}\), and the predecessor
\(A=549453955\), or \(524287869\) errors.

The prior [degree-resolved ceiling](pp26-sandwich.md) was
\(140457559935390841199589537827082032850\). The precise gain is
\[
 10246617403114145017889718797201845472,
\]
and the new margin below \(B\) is
\(23884245089681960247122335497021337107\).
This is a population improvement under a dimension cap. It does **not**
raise the minimum combined dimension above 133 or settle an unrestricted
first-failure integer. All twelve splits \(61\le r\le72\) at sum 133
remain unexcluded by the calculation here.

The new ingredient is a bound on every power of a generic rational pencil:
\[
                 \dim W_a(U_2,V_j)\le (j-4a)_+.               \tag{2}
\]
The prior pencil bound was \((j-a-3)_+\) for \(a\ge1\).
One must retain **multiplicity** at the residual roots of a denominator;
strict descent of a chain alone discards it. The proof below is written
mathematics, and the standalone verifier gives exact computational checks.
The generic-root input is the written argument in
[secant-rank, Sections 2–3](secant-rank.md#2-generic-roots-of-a-birational-series).

## Generic Hermite conditions

Let \(E\subset k[X]\) have dimension \(m\), with all degrees strictly
less than the positive characteristic, if any. At independent generic
points \(z_1,\ldots,z_q\), requiring multiplicities
\(a_1,\ldots,a_q\ge0\) has rank
\[
                   \min(m,a_1+\cdots+a_q).                    \tag{3}
\]
The points must be independent over a field of definition of \(E\).

Here is a proof including the characteristic issue. For a dimension-\(h\)
polynomial space, row reduction at infinity gives a basis with distinct
leading degrees \(d_1,\ldots,d_h\). The leading coefficient of its
Wronskian is a nonzero scalar times
\(\prod_{u<v}(d_v-d_u)\). Every degree is less than the characteristic,
so that scalar is nonzero. Thus evaluation of the first \(h\) jets
at a fresh generic point is injective. Selecting \(\min(a,h)\)
independent members gives full rank for the first \(a\) jets.
After imposing one block of conditions, the remaining space still
consists of polynomials of the same bounded degree over the enlarged
constant field. Apply the argument at the next independent point.
This proves (3). Ordinary and Hasse derivatives differ only by invertible
factorials for the orders actually needed.

In particular, if \(E_j\) is obtained from \(E\) by \(m-j\) independent
simple point cuts, and \(q\) further independent generic points are
independent of those cuts, then
\[
 \dim\{v\in E_j:\prod_{\nu=1}^q(X-z_\nu)^a\mid v\}
                         =(j-aq)_+.                         \tag{4}
\]
This equality concerns generic conditions, not all specializations.

## Denominators of pencil chains

For any pencil \(C=\langle u_0,u_1\rangle\), set \(t=u_1/u_0\).
Let \(W_a(C,E)\) denote tensors in \(C^{\otimes a}\otimes E\)
symmetric in the first \(a\) variables and vanishing on each diagonal
between one of those variables and the last variable. The orbit-sum
basis of symmetric tensors gives, without factorial division,
\[
 W_a(C,E)\simeq K_a(E,t)
   :=\{v\in E:v,tv,\ldots,t^a v\in E\}.                     \tag{5}
\]
Indeed adjacent coefficient polynomials differ by multiplication by
\(-t\), so one coefficient determines all the others.

Write \(t=c/b\) in lowest terms. Since \(t^a v\) is polynomial,
\[
                              b^a\mid v.                    \tag{6}
\]
Thus if the denominator has \(q\) distinct roots at points satisfying
the independence in (4), then
\[
                       \dim W_a(C,E_j)\le(j-aq)_+.            \tag{7}
\]
No assertion about the height of \(t\), or about the dimensions of
\(E+tE\), substitutes for the independence in this statement.
The bound is sharp for unrestricted polynomial spaces: take coprime
\(u_0,u_1\) of degree at most \(q\), with \(\deg u_0=q\), and
\(E=k[X]_{<j}\). Every coefficient is
\(u_0^{a-h}u_1^h w\), and the exact dimension is \((j-aq)_+\).

There is a complementary bound without a genericity assumption.
If the degrees in \(E\) are at most \(e\), write \(m=\dim E\) and
\(\delta=\dim(bE+cE)-m\). The space of starting points \(K_a\) satisfies
\[
 m-a\delta\le\dim K_a\le\max(0,e+1-a\deg b).
\]
The chain step identifies \(cK_{a+1}\) with \(cE\cap bK_a\). Its dimension
drops by at most \(\delta\) from that of \(K_a\) since the sum lies in
\(cE+bE\). For the upper bound divide all starting points by \(b^a\).
[PrizeHeightloss.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeHeightloss.lean)
proves both bounds and their combination over an arbitrary field. Whenever
\(m>a\delta\), this recovers the cost of every independent endpoint,
\(a\deg b+(m-a\delta)\le e+1\).

## Applying the residual-root lemma

Use the spaces of the [shared-label proof](pp26-sandwich.md): after
translation, \(U=\langle f_i\rangle\) has dimension \(r\), and
\(V=\langle L_i\rangle\) has dimension \(m=s+1\). Their degrees
are bounded by \(D\) and \(e=n-A\), respectively. For independent
sets of generic points, denote the shortened spaces by \(U_i,V_j\).
The two sets of conditions are independent of each other throughout.

First take the same low-degree alternatives as the cited proof. For
the base-point-free birational series degrees \(d_U,d_V\),
\[
 d_U\le r+1\Longrightarrow
  M(s+1)\le {r+s+4\choose s},\qquad
 d_V\le s+3\Longrightarrow
  M(r+1)\le {r+s+4\choose r}.                               \tag{8}
\]
These follow from enlarging the appropriate row lines to planes. The
needed parameter heights satisfy \(h_U,h_V<g=A-D\) in every eligible
split; the verifier checks the integer inequalities even at the minimum
\(A=546457892\). Small dimensions discarded by the elementary binomial
bound never need a height estimate.

In the remaining case
\[
                       d_U\ge r+2,\qquad d_V\ge m+3.         \tag{9}
\]
Choose \(u_0\in U_2\) by imposing one further generic point condition,
and choose an independent \(u_1\in U_2\). The generic-root lemma gives
at least four distinct residual parameter roots of \(u_0\), outside the
\(r-2\) defining conditions. Choose one lift \(z_\nu\) on the original
line per residual parameter root. At these four points \(u_1\ne0\), so
they remain roots of the reduced denominator of \(u_1/u_0\).

The selected four lifts are jointly algebraically independent over the
original constant field: any at most \(r-1\) roots of the generic
hyperplane are generic in this sense, and finite lifting through the
nonconstant parameter map preserves transcendence degree. They are also
independent of every point used to shorten \(V\). Independence over the
field containing the \(U\)-cuts is neither claimed nor needed.
Apply (4) to the original \(V\), its independent cuts, and these four
lifts. Degrees in \(V\) are less than the characteristic. Combining
(5)–(7) proves (2) for every \(a\ge1\).

## Propagating the multiplicity bound

Let \(w_a(i,j)=\dim W_a(U_i,V_j)\). The existing proof supplies
\[
 w_0(i,j)=j,\quad w_a(1,j)=0\ (a>0),\quad w_a(i,j)=0\ (a\ge j),
\]
\[
 w_1(i,j)=ij-R(i,j),\qquad
 w_a(i,j)\le w_a(i-1,j)+w_{a-1}(i,j-1).                     \tag{10}
\]
It also supplies the product-rank floors
\[
\begin{split}
 R(2,j)&\ge j+\min(j,4),\qquad R(i,2)\ge i+\min(i,5),\\
 R(3,3)&\ge8,\\
 R(i,j)&\ge i+j+3\quad(i,j\ge3,\ (i,j)\ne(3,3)).
\end{split}                                               \tag{11}
\]
Set \(b_0=j\), use the zero rules and degree-one floors first, then
set \(b_a(2,j)=(j-4a)_+\) and apply (10) elsewhere. Induction gives
\(w_a\le b_a\). The label filtration gives
\(M\le\sum_a w_a(r,m)\le\sum_a b_a(r,m)\).

There is an independent two-edge form for this sum. Define
\[
 H(j)=j+1+(j-3)(j-2)
          +\sum_{b=2}^{\lfloor(j-1)/4\rfloor}{j-4b+1\choose2}
       \quad(j\ge3),                                      \tag{12}
\]
and \(G(i)=2i-3+{i-4\choose2}\) for \(i\ge4\).
Use \(F(3,j)=H(j)\), \(F(i,3)=G(i)\), and Pascal's recurrence in
the remaining interior. Then \(F(i,j)=\sum_a b_a(i,j)\).

To verify the new edge explicitly, for \(a\ge2\) unroll (10) at
\(i=3\):
\[
 b_a(3,j)=b_1(3,j-a+1)
                   +\sum_{t=0}^{a-2}(j-4a+3t)_+.
\]
The sum of the first terms, including degree zero, is
\(j+1+(j-3)(j-2)\). In the double sum set \(b=a-t\); for each
\(b\ge2\) the positive terms form the triangular sum in (12).
The other edge is unchanged. In the interior, the degree-one floor
itself satisfies the degree-resolved recurrence, so summing gives
Pascal's identity exactly. For example \(F(3,6)=19\), compared with
20 in the prior recurrence.

For \(i,j\ge4\) a second explicit formula is the first-exit path sum
\[
 F(i,j)=\sum_{y=4}^j {i-4+j-y\choose i-4}H(y)
       +\sum_{x=4}^i {i-x+j-4\choose j-4}G(x).              \tag{13}
\]
The verifier checks all three calculations on \(3\le i,j\le78\).

To prove (1), sums at most 130 are covered by
\({130\choose65}<C\). At sum 131 only \(61\le r\le70\) have elementary
binomial bound greater than \(C\); at sum 132 only \(58\le r\le74\)
do. Test both alternatives (8) and \(F(r,s+1)\) in each such split.
They are all at most \(C\), with equality at \((r,s)=(66,66)\)
in the high-degree calculation. This proves the scalar theorem.
Packing any positive finite number of message coordinates using distinct
powers of a transcendental preserves hits and distinctness, leaves locator
dimension fixed, and cannot increase the message dimension. It therefore
proves the interleaved statement with the original dimension cap.

The boundary at sum 133 is explicit:

| Split \((r,s)\) | New high-degree cap | Comparison with \(B\) |
|---|---:|---|
| (61,72) | 162477333147076071119088873826024442582 | above |
| (67,66) | 258899904972885653655822489721643937976 | above |
| (72,61) | 168404321510646946755605566886795103584 | above |

The two small-degree alternatives must also be retained. Passing one
branch is insufficient to exclude a split.

## Why growth three needs another argument

The common-zero step for restriction rank two cannot be extended merely
by replacing two with three. On a three-point fibre let the restriction
space be \(k^3\), with distinguished nowhere-zero section \((1,1,1)\).
The three sections \((1,0,0),(0,1,0),(0,0,1)\) each vanish at two sites.
Their zero sets intersect pairwise but have no common point, although
\(3<2\cdot2\). Repeating each site equally gives the same weighted
obstruction. This is a local linear-algebra model, not a polynomial
agreement list or a counterexample to a production bound.

Thus a bound \(\dim(V+tV)\le m+3\), even supplemented by a short fibre
and the corresponding rank-three restriction bound, does not justify
using one common coordinate to remove each exceptional fibre. The
multiplicity method above avoids that step but does not resolve all
such rational spaces or the surviving dimension-133 cases.

## Exact verification and proof boundary

Run

```sh
python3 -B scripts/probes/probe_pp26_bundles.py
```

The script uses only the Python standard library and integer arithmetic.
It independently compares the degree recurrence, two-edge recurrence,
and first-exit formula on a full rectangle; checks all production splits,
height tests, and both low-degree cases; and performs **369 exact
matrix checks**. The latter include sharp pencil families in characteristics
2, 3, 101, 1009 and BLS, and independently shortened sparse systems and
Hermite matrices at 1009, 1000003 and BLS. Small-characteristic matrices
test the factorial-free tensor representation, not the production theorem.
A nongeneric point pair and a degree-equal-to-characteristic space are
retained as negative controls for (3). The rank-three fibre obstruction
is checked separately.

[PrizeBundles.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeBundles.lean)
**kernel-checks** (6), its consequence for every factor of the denominator,
the symmetric numerator statement, and the chain-height inequality
\(a\max(\deg c,\deg b)\le e\) when both nonzero chain endpoints have
degree at most \(e\). It also checks the numerical gain and the strict
budget comparison. Every theorem has a `#print axioms` check; the
polynomial lemmas use only `propext`, `Classical.choice`, and `Quot.sound`,
and the two closed arithmetic comparisons use no axioms. Run:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeBundles.lean
```

The general Hermite statement, the use of generic residual roots, and
the list theorem are **written mathematical arguments**, not end-to-end
kernel-checked results. Matrix checks are **computational evidence** for
the specified examples only. No new axioms, admissions, numerical field
transfer, or classification conjecture is used. Unrestricted combined
dimension, and the exact BLS predecessor remain open. The separate
[chain](pp26-curvature.md) and [component](pp26-nextsplit.md) arguments
exclude the two outer pairs among the twelve tested here.
