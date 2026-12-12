# Repeated partial derivatives shrink the regular equation

At length $n=2^{30}$, on every injective evaluation domain in a prime field
of the indicated size and at every positive interleaving width, the following
error counts are safe for the list budget $\lfloor p/2^{128}\rfloor$.

| Rate | $p\ge P_{\rm BLS}$ | $p\ge 2^{255}$ |
|---|---:|---:|
| 1/2 | 347,307,472 | 347,318,529 |
| 1/4 | 594,012,741 | 594,024,994 |
| 1/8 | 756,381,878 | 756,391,760 |
| 1/16 | 862,299,235 | 862,306,305 |

These are **written bounds with exact arithmetic verification**.
The first failing count is at least one greater in each case.
The new argument leaves the exact first failures open.
[Reproduction script](../../../scripts/probes/fourth_order_lists/repeated_derivatives.py)

## Why request many equations?

An order-three interpolant $Q$ vanishes on every word in the list.
At a small extra cost in agreement we can force the same for its first
$h$ partial derivatives in the last jet. Differentiating once consumes
one order of contact at each hit but saves $k-1$ units of the global
degree bound. The net price is only $A-k+1$ when we require $A$ hits.
At high interpolation multiplicity this allows dozens of derivatives.

The resulting equations need not be coprime. A word on a single regular
factor can satisfy all of them only when that factor occurs at least
$h+1$ times in $Q$. The degree of the product of the relevant factors
is therefore smaller by a factor of at least $h+1$. This saving matters
because it enters the regular solution count to roughly the fourth power.

Singular points of the reduced equation require a separate bound.
We stratify its singular set by successively cutting the components
where the first generically nonzero partial vanishes. Dimension drops
at each cut. This avoids paying a full intersection bound once for
each possible order of vanishing. Together the two savings permit the
large interpolation multiplicities in the table below.

## 1. Capturing the partials

Use a field of characteristic zero or characteristic greater than $k$,
the jet degree bound $v$, and the positive integer weights $w_i$ introduced
below. Work first with scalar polynomials $f$ of degree below $k$ matching
a common received word at $A$ or more sites, with $5\le k\le A\le n$.
Write $Y_i$ for the slot of the $i$th Hasse derivative. Use the
[order-three partition support and local rank bound](third-order-list-bounds.md)
with parameters $m,W,v$ and a strict integer cutoff $L$.
A monomial $X^x\prod_{i=0}^3Y_i^{a_i}$ must satisfy
$$
 t=\sum_i a_i\le v,\qquad \sum_i ia_i\le W,\qquad x+(k-1)t<L.
$$
Take $0\le h<m$ and require
$$
                         L\le mA-h(A-k+1).                       \tag{1}
$$
A positive source surplus gives a nonzero $Q$ with order at least $m$
after the following substitution at every site $(x_0,y_0)$,
as in the [Taylor calculation](adapted-taylor-lists.md).
$$
 X=x_0+T,\qquad Y_0=y_0+TY_1-T^2Y_2+T^3Y_3+T^4Z.
$$

Put $\partial=\partial/\partial Y_3$. In the substituted coordinates
this operator becomes $\partial_{Y_3}-T^{-1}\partial_Z$ by the chain
rule. The terms differentiating $Y_0$ cancel. Consequently
$\partial^i Q$ has contact at least $m-i$ whenever $0\le i\le h$.
On an actual agreement the Taylor identity expanding $f$ backwards
from $x_0+T$ to $x_0$ makes $Z$ a polynomial in $T$.
Thus after substitution of the jets of $f$, each hit contributes at
least $m-i$ zeros counted with multiplicity. The polynomial obtained has
degree strictly below
$$
                  L-i(k-1)\le (m-i)A.
$$
Here the coarse weight gives $k-1$ for every jet regardless of its
index. The polynomial is identically zero. This holds for all $h+1$
equations simultaneously.

## 2. A bound for the singular set

We record a refinement of the
[weighted separant argument](weighted-separant-lists.md).
Take an order-$d$ polynomial $R$ over the rational function field in
$X$, squarefree, with all factors involving $Y_d$. Let its weighted
jet degree be at most $J$, with $w_i=u+ib$, $u>0$, $b\ge0$ integers
and $J\ge w_d$. Write
$$
 M=\prod_{i=0}^d w_i,\quad D=w_d+k\big(b+2(J-w_d)\big),\quad
 P_s=\prod_{i=1}^s\frac{n-k+i}{A-k+i},\quad P_0=1.
$$
Clear coefficient denominators. Use a transcendental Taylor centre
$\xi$ over the coefficient constants, then pass to an algebraic
closure. At this centre use the finite substitution
$c_i=\lambda_i+z_i^{w_i}$ for the initial Taylor coefficients.
As in the weighted proof, choose the shifts away from the finitely
many listed coordinates. Every listed jet then has exactly $M$
preimages. A weighted degree bound becomes an ordinary degree bound
after the substitution.

Consider only solutions whose initial jets satisfy $R=R_{Y_d}=0$
and for which the leading coefficient in $Y_d$ does not vanish.
The two equations are coprime over the rational function field.
Indeed the degree is below the characteristic and each irreducible
factor involves $Y_d$. Extension of scalars preserves the dimension
bound, as does the finite substitution. Thus the initial variety has
dimension at most $d-1$ and sum of component degrees at most $J^2$.
We claim that for $d=2,3$ the number of these solutions is at most
$$
               \frac{J^2}{M}\sum_{i=0}^{d-1} J^iD^{d-1-i}P_{d-1-i}.
                                                                    \tag{2}
$$

Discard components on which the leading coefficient vanishes identically.
On any remaining irreducible component of degree $\Delta$ and dimension
$s$, let $r$ be the first order of $Y_d$ differentiation for which the
derivative of $R$ is generically nonzero. Such an $r\ge2$ exists by
the leading coefficient restriction. On the open set where this
derivative is nonzero, the preceding derivative gives a regular
Taylor chart. Indeed on every counted polynomial the preceding derivative
vanishes at the transcendental centre, so it vanishes identically as a
function of $X$ on that polynomial. The chart has finite fibres, and the
agreement equations have degree at most $D$ by the weighted recurrence.
The incidence bound counts at most $\Delta D^s P_s$ preimages there.

The complementary closed set is a proper hypersurface section of
degree at most $J$ on the component. Its components have total degree
at most $\Delta J$ and dimension at most $s-1$. Apply the same procedure
to each. On a zero-dimensional component the open part is the entire
component or it has already been discarded. Iterating from dimension at
most $d-1$ proves (2) after dividing by $M$. The bound remains valid
for a component of smaller dimension since $D\ge1$ and $P_s$ is
nondecreasing. For the order-two case we use $u=1,b=0$, when the
Taylor recurrence is the ordinary one with three initial coefficients.

## 3. The three contributions to the list

Factor $Q$ over the rational function field. Let $R$ be the product of
the distinct irreducible factors involving $Y_3$. If this product is
empty, omit the two order-three charges. Multiply all remaining distinct
factors by the leading coefficient of $R$ in $Y_3$ to get one nonzero
polynomial of order at most two and jet degree at most $v$. Give its
solutions the lower-order charge below. We can therefore assume that
the leading coefficient of $R$ and all factors of lower order are
nonzero on every remaining solution.

Set $d=3$ in Section 2 and use
$$
 J=uv+bW,\qquad
 J_* = u\left\lfloor\frac v{h+1}\right\rfloor+
       b\left\lfloor\frac W{h+1}\right\rfloor .
$$
Assume $J_*\ge w_3$. The solutions singular for $R$ cost at most
$$
                  \frac{J^2}{M}(D^2P_2+JDP_1+J^2).                \tag{3}
$$

On a regular solution of $R$ precisely one factor $G$ of $R$ vanishes
and its last partial is nonzero. If the multiplicity $r$ of $G$ in $Q$
were at most $h$, then $\partial^r Q$ evaluated there would equal
$r!(\partial G)^r(Q/G^r)$ evaluated there, which is nonzero. This
contradicts Section 1. The product of the distinct factors of multiplicity
at least $h+1$ therefore gives a single regular equation for all these
solutions. Total degree and derivative weight add under multiplication
by the leading form identity, so the weighted degree of this product
is at most $J_*$. By the [extended Taylor chart](extended-taylor-chart.md)
its regular contribution is at most
$$
        \frac{J_* E^2(E+3k(J_*+b))}{M}P_3,\qquad
        E=w_3+k(b+J_*-w_3).                                      \tag{4}
$$

For completeness the order-at-most-two polynomial can be treated by
the same squarefree factor split. Use $J=v$, $D_0=1+2k(v-1)$ and
unit weights. The regular part costs at most $vD_0^2P_2$ by the
ordinary Taylor chart on the reduced equation. The singular part
costs at most $v^2(D_0P_1+v)$ by (2). The remaining factors and the
leading coefficient give an equation of order at most one and jet
degree at most $v$. The
[ordinary separant chain](../../../ArkLib/Data/CodingTheory/ReedSolomon/ListDecodability/DirectJetList.lean)
has at most $v+1$ stages, each bounded by $vD_0P_1$.
Thus the lower-order charge is
$$
              vD_0^2P_2+v^2D_0P_1+v^3+v(v+1)D_0P_1.              \tag{5}
$$

The sum of (3), (4), (5) bounds every finite list. For a width-$m'$
word pack the rows into the coefficients of a polynomial in a new
indeterminate, over the rational function field in that indeterminate.
Packing preserves distinctness, the degree bound, characteristic,
and every joint agreement. This is also the
[interleaving reduction used by ArkLib](../../../ArkLib/Data/CodingTheory/ReedSolomon/Interleaved/AgreementBounds.lean).

## 4. Reproducing the large integer counts

Set $u=10$. The table gives $A,m,W,v,h,b$ and the strict cutoff.
The first profile at each rate is for the BLS budget and the second
for $2^{127}$. A prime of at least $2^{255}$ has at least the latter
budget.

| Rate | $A$ | $m$ | $W$ | $v$ | $h$ | $b$ | $L$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 726434352 | 26835 | 15732 | 36083 | 61 | 45 | 19482302453174 |
| 1/2 | 726423295 | 30138 | 17668 | 40525 | 67 | 45 | 21880245254433 |
| 1/4 | 479729083 | 25275 | 20353 | 45123 | 58 | 43 | 12112897536238 |
| 1/4 | 479716830 | 28929 | 23296 | 51646 | 65 | 43 | 13863994875633 |
| 1/8 | 317359946 | 28134 | 27387 | 66441 | 60 | 49 | 8917616172616 |
| 1/8 | 317350064 | 29769 | 28979 | 70302 | 62 | 49 | 9435839849462 |
| 1/16 | 211442589 | 26490 | 29787 | 83353 | 51 | 60 | 5593753149769 |
| 1/16 | 211435519 | 27666 | 31109 | 87053 | 52 | 60 | 5842070060749 |

The program checks (1), positive source surplus, and the three charges
against the exact integer budget. Its only inputs are integer parameters.
To avoid a quadratic number of rank summands, let $C(t,j)$ count
triples of nonnegative integers with sum at most $t$ and
$(1,2,3)$-weight below $j$. These are partitions into at most $t$
parts of size at most three. Their weight generating function is
$$
 \frac{(1-z^{t+1})(1-z^{t+2})(1-z^{t+3})}{(1-z)(1-z^2)(1-z^3)} .
$$
Indeed the corresponding product for maximum part $d$ obeys the
recurrence obtained by splitting according to whether a part of
size $d$ occurs. The two summands are the product for $(d-1,t)$
and $z^d$ times the product for $(d,t-1)$, with boundary value one
at $d=0$ or $t=0$. Expanding just the numerator therefore evaluates
$C$ and its prefix sums by eight table lookups each.

At degree $t$, write $H=C(t,W+1)$ and index blocks by
$y\in[t-m+1,W]$. The row and column bounds are respectively
$$
             C(t,m+y-t)-C(t,y-t),\qquad H-C(t,y).
$$
Use the row bound below a chosen split $s$ and the column bound from
$s$ onward. Binary search selects a split. Any split works for an
upper bound, so monotonicity of the comparison is unnecessary.
With $P(t,j)=\sum_{\ell<j} C(t,\ell)$ and nonpositive indices
contributing zero, the resulting rank bound is
$$
 P(t,m+s-t)-P(t,s-t)+(W+1-s)H-P(t,W+1)+P(t,s).
$$
An empty interval contributes zero. Summing over $0\le t\le v$
gives the rank bound $R_0$. The source count is
$\sum_t H(L-(k-1)t)$ with positive widths. The verifier takes the
least $L$ giving both positive widths and source count greater
than $nR_0$, then the least $A$ satisfying (1). It also checks the
prefix-sum calculation against direct enumeration on small blocks.

## Scope

The argument reduces the coefficient in the regular charge and removes
a degree factor in the singular charge. The regular part still grows
as $k^3$ at fixed profile and fixed positive relative slack.
At order four an analogous regular factor can survive at multiplicity
$h+1$ with too large a degree for the same budget. The proof gives
no upper bound on such a factor beyond the displayed multiplicity
restriction. It does not establish the first failing count.
