# Ramification outside the heaviest branch fibers

At the [first-prime quarter-rate candidate](quarter-successor-split-pencil.md),
write \(n=2^{30}\), \(D=n/4-2=268435454\), \(H=\mu_n\).
Suppose a degree-\(D\) map \(R\) has three complete simple fibers in \(H\).
Work over the algebraic closure. The ramification above a set of target
values means the sum of the local degrees minus one at each source point
mapping there.

* Outside **any three** target values of \(R\) there must be at least
  **8,350,693** units of ramification. This excludes every triangle
  cover. With exactly four branch values, each inertia generator moves
  at least **8,350,694** sheets.
* If \(R=V\circ T\) with \(\deg V=2\), at least **17,512,595** units
  of ramification of \(T\) lie outside any four target values of \(T\).
  In particular this degree-134217727 stage needs at least five branch
  values.
* If \(R=W\circ U\) with \(\deg U=2\), at least **4,175,346** units
  of ramification of \(W\) lie outside any three targets. Indeed the
  contribution upstairs is at most twice the contribution of \(W\)
  there plus the two units from \(U\).

The [earlier triple-sheet test](quarter-triple-sheet-ramification.md)
still allowed three branch values. Here we keep the zeros of the
[three-dimensional Wronskian](quarter-split-wronskian-suborbits.md)
above the branch values themselves. This gives a bound on the entire
cycle distribution without any primitive monodromy hypothesis.
The geometric argument is written. The arithmetic is in
[the Lean module](../../../ArkLib/Research/ProximityGap/Frontier/QuarterBranchConcentration.lean)
and [an integer check](../../../scripts/probes/probe_quarter_branch_concentration.py).
Existence of a pencil with more distributed ramification remains open.

## The pair curve

Write \(R=V\circ T\), \(s=\deg V\in\{1,2\}\), and \(m=\deg T=D/s\).
Thus \(n=4sm+8\). The three split values give \(3s\) marked values
of \(T\), each with \(m\) distinct inverse images in \(H\). All covers
and fiber products used below are tame, since the characteristic exceeds
\(2nD\) and the monodromy orders of the covers divide \(D!\).

Normalize the components of \(T(x)=T(y)\). Omit the graphs of all
scalings and scaled reciprocals preserving \(T\), including the diagonal.
There are \(\delta\le2\) omitted graphs by the
[source symmetry bound](quarter-split-pencil-pullbacks.md#a-source-symmetry-is-unique-if-it-exists),
since each preserves \(R\). On the remaining disjoint union put
\(a=m-\delta\). Each coordinate has total degree \(a\) and the common
target map has degree \(ma\). Write \(G=\sum_X(2g_X-2)\) over the
remaining normalized curves.

Fix \(r\) distinct branch values of \(T\). Write \(k_{i,l}\) for
the number of cycles of length \(l\) over the \(i\)-th value,
\(c_i=\sum_l k_{i,l}\), and \(L\) for the total ramification outside
these values. Riemann–Hurwitz on the original line gives
\[
 C=\sum_i c_i=(r-2)m+2+L.
\]
Let \(P\) count points above the chosen values on the remaining pair
curves. Outside these values the total ramification of the pair-to-target
map is at most \(2aL\). Indeed, a pair in cycles of lengths \(l,l'\)
has pair orbit length \(\operatorname{lcm}(l,l')\), so its contribution
per sheet is at most \((1-1/l)+(1-1/l')\). Each original sheet occurs
\(a\) times in each position. Consequently
\[
 G\le(r-2)ma-P+2aL.                                      \tag{1}
\]
If fewer than \(r\) branch values exist, use the actual number in the
inequalities below, or augment by unbranched **unmarked** target values.
There are infinitely many available over the algebraic closure.
This also proves a lower bound outside any \(r\) targets since the
minimum occurs by taking the most ramified values.

## Ramification in the Wronskian

On a remaining component write \(u=x^n,v=y^n\).
The functions \(1,u,v,uv\) are independent. Otherwise \(v\) is a
nonconstant linear fractional function of \(u\). If that function
has a finite nonzero zero or pole, then over each of the \(n\)
corresponding values of \(x\) every local degree of \(x\) is divisible
by \(n\), since \(v=y^n\). This is impossible since \(\deg x\le m<n\).
The only remaining functions are a scaling or scaled reciprocal,
forcing an omitted graph.

Use the Wronskian differential of \(u-1,v-1,uv-1\), a nonzero cubic
differential by the [large-characteristic argument](quarter-split-wronskian-suborbits.md#self-contained-wronskian-gcd-bound-in-large-characteristic).
The common pole divisor has degree at most \(2na<p\). At any point,
if the three adapted orders are \(e_1<e_2<e_3\), the differential has
order at least \(e_1+e_2+e_3-3\). Above the marked values the three
functions vanish, giving order at least three at each of \(3sma\)
points. At ordinary points away from poles the differential is regular.

At a point above one of the chosen branch values let \(\alpha,\beta\)
be the local degrees of \(x,y\). Away from their zeros and poles the
order of the differential is at least
\[
 \alpha+\beta-3+\mathbf 1_{\alpha=\beta=1}.                 \tag{2}
\]
Indeed write \(u_0,v_0\) for the two values. The two functions
\((u-u_0)(v-1),(v-v_0)(u-1)\) in the space have orders at least
\(\alpha,\beta\) respectively and are independent unless
\(u_0=v_0=1\). In that case use \(u-1,v-1\). Extend to a basis
by a regular third function. When both local degrees are one, use
regularity instead.

Here is the bookkeeping at the boundary \(S\) of zeros and poles
of \(x,y\). At a point of \(S\), let \(b\) be the sum of the three
smallest orders among \(1,u,v,uv\). Then
\(\sum_S b=-2na\) by the product formula, because the omitted maximum
is \((\operatorname{ord}u)_+ +(\operatorname{ord}v)_+\).
Put \(w=\alpha\mathbf 1_{x=0,\infty}+\beta\mathbf 1_{y=0,\infty}\).
We may charge \(b-3w\) at every boundary point **in addition to**
(2) when applicable. Indeed the ordinary valuation comparison for a
codimension-one subspace gives order at least \(b-3\).
This suffices outside the chosen fibers and when both coordinates
are on the boundary. If only \(x\) is on the boundary, replace
\(1,u,v,uv\) by \(1,u,v-v_0,u(v-v_0)\). Their orders are
\(0,\pm n\alpha,\beta,\pm n\alpha+\beta\), with
\(\beta\le m<n\alpha\). The three smallest now sum to at least
\(b+\beta\). Thus the order is at least \(b+\beta-3\), sufficient
since \(w=\alpha\ge1\). The other case is symmetric. Altogether
\(\sum_S w=4a\).

Above the chosen fibers, the sum of \(\alpha+\beta\) equals \(2aC\)
by the coordinate degrees. Let \(N_1\) count points with
\(\alpha=\beta=1\) there. Taking the total degree of the Wronskian gives
\[
 9sma+2aC-3P+N_1-2na-12a\le 3G.
\]
Now (1) cancels both the genus and the point count, leaving
\[
 N_1\le (r-2-s)ma+(24+4L)a.                             \tag{3}
\]

## The collision inequality

A pair of cycles of the same length \(l\) yields \(l\) points where
both coordinate maps have local degree one, by tame normalization
of the fiber product. This includes pairs of a cycle with itself.
Each removed graph costs \(C\) points over the chosen values. Thus
\[
 \mathcal B=\sum_{i,l} l k_{i,l}^2=N_1+\delta C
 \le (r-2-s)ma+(24+4L)a+\delta C.                         \tag{4}
\]
One consequence for \(s=1,r=4,L=0\) is that an inertia signature
\((2,2,2,c)\) requires \(\sigma(c)\ge9586981\), where \(\sigma\)
sums positive divisors. Indeed the right side is at most
\(m^2+28m+4\), and a branch of order \(b\) contributes at least
\(m^2/\sigma(b)\) by Cauchy–Schwarz on cycle lengths dividing \(b\).

For the main bounds take \(r=s+2\). Then (4) gives
\(\mathcal B\le (24+4L)m+2C\).
For positive integers \(q,t\), completing the square gives
\[
 2t(qC-rm)\le \mathcal B+t^2r\sum_{l=1}^{q-1}\frac{(q-l)^2}{l}.
\]
Indeed use \(2t(q-l)k_{i,l}\le l k_{i,l}^2+t^2(q-l)^2/l\)
for \(l<q\) and drop the nonpositive left side for \(l\ge q\).
The two resulting linear bounds are as follows.

| \(s\) | \(r\) | \(q\) | \(t\) | Coefficient of \(t^2\) | Minimum \(L\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 14 | 2920968 | 4508441/4290 | 8350693 |
| 2 | 4 | 7 | 6418779 | 1141/5 | 17512595 |

This proves the claimed concentration restrictions.
