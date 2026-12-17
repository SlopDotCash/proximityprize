# Dividing translated coefficients and testing factors at several orders

For the second prime \(p=2^{30}(2^{129}+13)+1\), at length \(n=2^{30}\),
rate \(1/4\) and tolerance \(2^{-128}\), every injective grid and every
positive width have first MCA failure at least **535,950,001**.
This improves the [moving-center bound](mca-moving-center.md) by 50,000.
The bound is written, using the geometric estimates below and the
[integer verifier](../../../scripts/probes/probe_mca_center_layers.py).
The [new Lean results](../../../ArkLib/Research/ProximityGap/Frontier/McaCenterLayers.lean)
cover the extra factor and the local row sum. The first failure itself
remains unknown.

## Why another equation helps

A pair of interpolation equations separates the easy witnesses by a
resultant. The common factors cost more. On a factor of large plane
degree, even a rather expensive scalar cap on a third equation can be
affordable, since that cap is multiplied by the **value** degree in
the resultant. In that case either we can pay for every label on the
factor immediately or the third equation contains the factor. The
latter outcome limits its weight and the total order that its cofactor
can consume. Consequently we can use several different orders without
redoing the assignment of witnesses.

We also keep a common power of the moving direction in each translated
coefficient, use a single slope divisor on the low value degrees and
count the misses on uncovered sites at several thresholds. The ingredient
specific to the new local count is the dependence of the common power
on the translated coefficient index.

## Setup

Take \(e=535950000,\ t=n-e,\ d=n/4-1,\ K=65000\).
Use the [witness selection, width reduction, rich heads and strict assignment](mca-tangent-rank.md#1-heads-and-the-two-ordinary-equations)
with all changes in [the moving-center argument](mca-moving-center.md).
In particular the two branches have
\(C=t-1\) for full cores with \(j\ge3\), and
\(C=t-1-\lfloor e/K\rfloor\) otherwise.
Keep the full-branch head charge
\(\min(j(e+1),n+(j-1)O)\). Subtract \(\lfloor O/2\rfloor\)
from the second argument of the minimum in the ordinary branch when
\(j\ge3\). Here \(O\) is an upper bound for the actual number \(o\)
of sites outside the core union. Write \(J\) for this head charge.

Use \(h=\min(j,40)\) cropped cores of size \(C\).
The primary order and drop are \((170,1)\), the companion uses
\((270,2)\). As before write \(s,v\) and \(S,B\) for their respective
plane and value caps. The unconditioned companion has caps \(57362,540\),
so \(j\le540\). The slope equation uses order 7, value-plus-slope
cap 14 and plane cap 199. The ordinary derivative calculation gives
13,410 rows per site and surplus 585,920,915.

## Local rows with a moving direction

For each band \(L\le o\le O\) with \(L>0\) use the previous pair
inequality to bound the primitive direction degree by \(H\).
Use exactly the columns of [the moving-center construction](mca-moving-center.md),
now allowing every center multiplicity \(0\le k\le v\), in the notation
of a single board of order \(r\), drop \(u\), plane cap \(s\) and value cap \(v\).

Let \(T(X,Z)\) be the primitive direction and let \(q=r-uw\) at a
covered site with \(w\) cropped marks. After the substitution and division
by \(T^k\), each value monomial of degree \(j'\) contains
\(T^{(j'-k)_+}\). Translate the new value variable by the constant
\(c_x\) of this site. Only \(j'\ge i\) contributes to coefficient \(i\),
so that coefficient is divisible by \(T^{(i-k)_+}\).
After this further division the scalar degree is at most
\(s-\max(i,k)\). Impose vanishing of the first \(q-i\) coordinate
coefficients on that quotient. Multiplying back preserves vanishing.
The original change is invertible over the local ring over
\(\kappa(Z)\), since the direction at the site is a nonzero polynomial.
Vanishing for the original equation is then a polynomial identity in
\(Z\), including any exceptional scalar. We spend at most
\[
 F(w)=\sum_{0\le i<q}(s+1-\max(i,k))(q-i)
     =(s+1-k)\binom{q+1}2-\binom{(q-k)_++1}3 .
\]
At an uncovered site spend the ordinary cost \(J_s(r)=
\sum_{0\le i<r}(s+1-i)(r-i)\).

The probe first proposes \(s,k\) by an estimated cost. For the proof
it recomputes every \(F(w)\) by summation. Put
\(i=\min(h-2,\lfloor hC/(n-O)\rfloor)\). Interpolate a quadratic
\(Q(w)=a+bw+c\binom w2\) at \(i,i+1,h\).
After clearing the positive denominator \(\binom{h-i}2\), verify
\(c\ge0\) and \(Q(w)\ge F(w)\) for **every** \(0\le w\le h\).
There are \(hC\) marks, all covered, and at most \(\binom h2 d\)
pairs of marks. Thus rows cost at most
\[
             (n-o)a+hCb+\binom h2 d c+o J_s(r).
\]
This expression is affine in \(o\). Check strict surplus at both
\(L,O\) by the actual column sum. This avoids assuming that the cost
after distributing the marks evenly is increasing in \(o\).
If the proposal gives no improvement, keep the ordinary board.
Increasing a cap to maintain \(s\ge S\) is harmless.

## The small value degrees

Use \(m,b,W,i_x,I\) for the plane degree, value degree, weight,
site orders and total order of an active factor \(G\).
For \(2\le b\le14\) separately exclude at most \(2bm\) labels by the
leading coefficient and separant resultant, as in
[the two-graph argument](mca-tangent-rank.md#2-poles-and-lost-agreements-on-two-graphs).
For the other labels write \(c_z,\ell_z\) for the velocity pole degree
and lost hits. We claim
\[
           \sum_z(c_z+\ell_z)\le [3b(2w-bd)+n]m
                         \qquad(W\le w).                     \tag{1}
\]

Use the ordinary slope graph of \([-G_X:G_Y]\), hyperplane class
\(A\), on the common normal model. With \(D_G=mH+WF-(m-b)E_\infty\)
in the [intersection calculation](mca-tangent-rank.md#4-intersecting-the-slope-and-gradient),
both partials are sections of \(D_G\), homogenized to caps \(m,b,W\)
with no site corrections. The separant is generically nonzero since
\(0<b<p\) and \(G\) is irreducible. Dividing by the corresponding
nonzero graph coordinate on each chart gives an effective \(D_G-A\).
Both \(A\) and \(D_G\) are nef by the graph and generated decomposition.

Intersect the divisor of this \(G_Y\) with \(A\).
Each finite pole component contributes at least
\(p_E\deg_E A\), with \(p_E=\max(0,-\operatorname{ord}_E V)\)
and \(V=-G_Z/G_Y\), by regularity of \(G_Z\).
Use the [lost-hit calculation](mca-uncovered.md#finite-poles-and-lost-hits)
with zero exceptional correction. After paying at most \(m-i_x\)
residual intersections at each site, any remaining lost hit has
a contracted component of varying slope with
\(\operatorname{ord}_E(u_1(x)-V)=-p_E\) and \(i_x\ge1\).
The derivative \(\partial_Z+u_1(x)\partial_Y\) preserves the site
ideal and its powers. Its value on \(G\) is \((u_1(x)-V)G_Y\).
Thus the order of the partial there is at least \(p_E+i_x\eta\),
where \(\eta\ge1\) is the order of the ideal. The extra unit pays for
the loss even on a pole component. The site and label are fixed on
each contracted component, so the unit is used at most once. No
slope equation is needed in this calculation. We get
\[
 \sum_z(c_z+\ell_z)\le D_G A+nm-I\le D_G^2+nm .
\]
On the strict surface this square equals the ambient cube since one site
exceptional factor against two pullbacks contributes zero. That cube is
\(3mb(2W-bd)-b^2(3W-2bd)\) by the cited intersection table.
As \(W\ge bd\), this proves (1).

## Multiple orders on the same factor

Fix prices \(\alpha,\beta\) for the band. The verifier constructs extra
ordinary boards at the orders in its `cuts` function using the same
cropped cores and drop one, skipping nonpositive surplus slopes.
Each board kills every remaining section. Let \((r,s',v')\) be one
for which
\[
                      s'b+v'm\le\alpha m+\beta b.           \tag{2}
\]
If \(G\) does not divide the board, the value resultant over
\(\kappa(X)\) charges all assigned labels by (2), including degree
drops. Divisibility is considered over the polynomial ring by
primitivity. Otherwise \(b\le v'\) and \(W\le W_*=rt-hd-1\).
Moreover the [cofactor estimate](mca-uncovered.md#1-ordinary-factors-with-a-sharper-cofactor-bound)
gives
\[
 I-W\ge\max(0,rn-hC-W_* - x_0(W_*-W)/d)
\]
with \(x_0=n-C\) for \(j\ge2\) and \(n-d\) otherwise. This uses
divisibility and the original strict witness. It requires no new
strict assignment. For each \(b\) start at the primary and advance
to the next board at the first \(m\) where (2) holds. Here
\(\alpha>v'\), so (2) persists. If \(b>v'\) the resultant suffices
on the rest of the interval. On each surviving range take
\(w=\min(W_*,bt-1)\). Use (1) for small \(b\), and for larger \(b\)
use the [slope majorant](mca-uncovered.md#integer-majorant) with this
board's bounds, including the \(dN_0\) exclusion charge.
The proper slope resultant always fits since
\(\alpha\ge4v+14,\ \beta\ge199\).

## Several thresholds for the same misses

Use the [rank determinant](mca-uncovered.md#3-rank-bounds-using-all-the-equations-through-a-flat)
with terminal degree 26 for \(j<3\) and for \(j=3,\ b\le35\).
For all other cases use the [transverse gap](mca-uncovered.md#4-counting-missed-sites-with-a-higher-interpolation-order)
\(g\) for the band. On \(L\) common uncovered sites take several
auxiliary boards with thresholds \(D_i=\lfloor Lp_i/100\rfloor\)
for percentages \(22,32,38,42,45,47,48\). The probe selects orders
and drops by integer search and checks the original strict column
surplus for each retained board of caps \(s_i,v_i\). If \(L=0\)
use none.

On a range \(m_{\min}\le m\le m_{\max}\), skip any board with
\(b\le v_i\) and \(m_{\min}\le s_i\). On every remaining board,
divisibility is impossible. Therefore at most \(s_i b+v_i m\)
assigned labels miss fewer than \(D_i\) uncovered sites. In the
increasing list of surviving thresholds put \(D_0=0\) and write
\(D_*\) for the last, or zero. For \(N_1\) retained off-line labels
we obtain
\[
 (g+D_*)N_1\le\sum_{\rm off}(c_z+\ell_z)
                +\sum_i(D_i-D_{i-1})(s_i b+v_i m).
\]
Indeed the weighted sum of indicators that a label misses at least
\(D_i\) sites telescopes to at most its actual misses. This uses the
previous **surviving** threshold at every step. See also
[the Lean weighted count](../../../ArkLib/Research/ProximityGap/Frontier/McaUncovered.lean).
Clip the denominator to \(\min(d,g+D_*)\). Add \(2bm\) for on-line
labels and another \(2bm\) for exclusions only at \(b\le14\).

## Replay

The function `bands` partitions all uncovered counts using the pair
inequality for \(3\le j\le50\). Remaining ranges include zero.
Every branch checks its affine prices at both endpoints of every
plane range and checks the four corners of the final bilinear bill
\(J+(s-S)(B-v)+\alpha S+\beta v\).
Run `python3 -B scripts/probes/probe_mca_center_layers.py`.

| Branch | Feasible head counts | Bands | Plane ranges | Determinant tests | Transverse tests | Maximum bill |
|---|---:|---:|---:|---:|---:|---:|
| Full | 289 | 811 | 1,953,274 | 265,474 | 7,609,658 | 2,147,483,644 |
| Ordinary | 295 | 817 | 1,957,005 | 759,414 | 7,602,544 | 2,147,483,638 |

The maximum is below \(2n\). Projection and monotonicity give the
claimed written bound for all positive widths.
