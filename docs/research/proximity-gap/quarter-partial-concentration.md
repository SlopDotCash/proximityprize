# Partial subgroup fibers force many branch values

Put \(K=2^{28}\), \(n=4K\), \(H=\mu_n\), and work over an
algebraically closed field of characteristic \(p>2nK\).
Suppose a nonconstant rational map \(R\) of degree less than \(K\)
takes three distinct prescribed values on a total of \(k\) distinct sites in
\(H\). Write \(\Delta=3K-(2k-3\deg R)\).
We consider \(\Delta\le 10179211\).

This includes the map required by any unrestricted first-prime
quarter-rate MCA failure at **447392428 through 449088962 errors**.
Indeed the [root-score reduction](quarter-three-head-root-score.md)
requires \(2k-3\deg R\ge 3489660929-6e\), hence
\(\Delta\le 6e-10K-1\). This covers 1,696,535 undecided counts.
The reduction and the geometry below are written proofs.
[Lean arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/QuarterPartialConcentration.lean) · [Exact numerical checks](../../../scripts/probes/probe_quarter_partial_concentration.py)

For every factorization \(R=V\circ T\) over the algebraic closure
write \(s=\deg V\), \(m=\deg T\). Either \(T\) is the quotient by
a group of scalings and scaled reciprocals with coefficients in \(H\),
up to a change of target coordinate, or **\(s\le6\)** and
the following bounds hold. The last column is the minimum required
ramification of \(T\) outside **any** \(r\) target values,
counting a point of local degree \(l\) with weight \(l-1\).

| \(s\) | \(r\) | \(q\) | \(c\) | Required outside |
|---:|---:|---:|---:|---:|
| 1 | 3 | 15 | 384384/3336145 | 5 |
| 2 | 4 | 8 | 105/239 | 6072475 |
| 3 | 6 | 5 | 392/265 | 1254081 |
| 4 | 8 | 4 | 48/17 | 3462675 |
| 5 | 13 | 3 | 800/117 | 72586 |
| 6 | 18 | 3 | 100/9 | 394733 |

The map \(R\) itself cannot be a quotient of the indicated kind, so
it needs at least four branch values. In particular even three-branch
maps with incomplete or ramified marked fibers are ruled out.
The result leaves open the existence of a map with sufficiently
distributed ramification.

## Counting on individual components

Set \(x=K-sm>0\), \(y=3sm-k\ge0\), so \(\Delta=3x+2y\).
Omit the \(\delta\) graphs of scalings and scaled reciprocals
preserving \(T\) from the normalization of \(T(X)=T(Y)\).
Each such transformation sends some marked site to another since
the \(k\) sites and their image lie in a set of size at most \(3sm\)
and \(2k>3sm\). Its coefficient therefore lies in \(H\).
Their group order is a power of two dividing \(m\), whence it divides
\(K\) and also \(x\). Thus \(\delta\le x\).
Equality \(\delta=m\) means precisely the quotient case. This is
impossible for \(s=1\) since \(m=K-x>x\).

The preimages under \(V\) of the three prescribed values give at
most \(3s\) marked targets for \(T\). Complete to \(3s\) by
adding distinct unused targets, with no sites chosen there.
On each remaining component both coordinate maps have the same
degree \(b\), by composing with \(T\). There are at least
\[
                        b(3sm-2y)                              \tag{1}
\]
distinct points on it with both coordinates chosen sites.
Indeed, label the \(m\) geometric sheets over each target locally,
so each inverse image corresponds to one inertia cycle. In each
cycle belonging to a chosen site select **one** sheet. A component
corresponds to a monodromy orbit of ordered pairs, with each sheet
occurring \(b\) times in either position. The total of \(y\)
unselected sheets across the targets can discard at most \(2by\)
pairs. No two remaining pairs belong to one local inertia orbit,
since an orbit keeps both cycles fixed. This proves (1) even for
singular pairs and ramified marked fibers. Equivalently, inertia
orbits are the points of the normalization over the target.
All inertia is tame since \(p>m\).

Use the [Wronskian of three functions](quarter-branch-concentration.md#ramification-in-the-wronskian)
on that component, with \(u=X^n,v=Y^n\).
Its boundary contribution is at least \(-2nb-12b\), and each point
counted in (1) contributes at least three. Since the genus is at most
\((b-1)^2\) by the bidegree, the cubic differential gives
\[
 3b(3sm-2y)\le 2nb+12b+3(2b^2-4b),\qquad
 6b\ge K-3\Delta.
\]
In particular every remaining component has degree at least
**39649638**. As \(21\Delta<K\), this exceeds \(K/7\).
Thus any nonquotient factor has \(s\le6\) and the number of
its remaining components is at most \(\lfloor6/s\rfloor\), since
their degrees sum to \(m-\delta<K/s\) and each exceeds \(K/7\)
(so their count times \(s\) is strictly less than seven).

## Branch charges simultaneous with marked pairs

Choose any \(r\) distinct targets. Use the notation of the
[complete-fiber calculation](quarter-branch-concentration.md#the-pair-curve).
Set \(a=m-\delta\). On the union of remaining normalized components
let \(G\) be the sum of canonical degrees, \(P\) the number of
points over the chosen targets, and \(N_1\) the number among these
with both coordinate local degrees equal to one. With \(L\) the
outside ramification of \(T\), put \(C=(r-2)m+2+L\).
Then \(G\le(r-2)ma-P+2aL\).

The previous local lower bound at a point over a chosen target of
coordinate local degrees \(\alpha,\beta\) was
\(\alpha+\beta-3+\mathbf1_{\alpha=\beta=1}\), in addition
to the boundary accounting. If also marked, one can add **three**
to this bound. Indeed such a point is away from the boundary and
the basis \(u-1,v-1,(u-1)(v-1)\) has orders
\(\alpha,\beta,\alpha+\beta\). Thus the order is at least
\(2(\alpha+\beta)-3\), sufficient for \(\alpha+\beta\ge3\).
For two local degrees one use the ordinary marked-point bound.
Summing (1) and the branch charges thus gives
\[
 3a(3sm-2y)+2aC-3P+N_1-2na-12a\le3G.
\]
Writing \(k_{i,l}\) for cycle counts by target and length,
\(\mathcal B=\sum_{i,l}l k_{i,l}^2=N_1+\delta C\), as in the
complete-fiber proof. Canceling the genus and point terms yields
\[
\begin{aligned}
 \mathcal B
 &\le ((r-2-s)m+8x+6y+8+4L)(m-\delta)+\delta C\\
 &\le (r-2-s)m^2+((8+s)x+6y+8+4L)m .
\end{aligned}
\]
Indeed the coefficient of \(\delta\) after expansion is
\(sm-8x-6y-6-3L\le sm\) and \(\delta\le x\).

Since \(qC-rm\ge(q(r-2)-r)m>0\), dropping nonpositive terms
from \(\sum_{i,l}(q-l)k_{i,l}\) and using Cauchy–Schwarz gives
\[
 \mathcal B\ge cm^2,\qquad
 c=\frac{(q(r-2)-r)^2}{r\sum_{l=1}^{q-1}(q-l)^2/l}.
\]
For the table choices \(c>r-2-s\). Use \(m\ge(3K-\Delta)/(3s)\)
and \((8+s)x+6y\le(8+s)\Delta/3\) to obtain
\[
 4L\ge (c-r+2+s)\frac{3K-\Delta}{3s}
             -\frac{(8+s)\Delta}{3}-8.
\]
Rounding up at the stated maximum \(\Delta\) proves the table.
