# Moving the scalar center in the quarter-rate interpolation

For the second prime \(p=2^{30}(2^{129}+13)+1\), any injective grid of
length \(n=2^{30}\) and any positive width, the quarter-rate first failure
at tolerance \(2^{-128}\) is at least **535,900,001**. This raises the
[previous written bound](mca-uncovered.md) by 70,540. At 535,900,000
errors the bad count is at most **2,147,483,396**, leaving 252 labels
below the budget. This is a written proof using the geometric estimates
of that note. The [integer verifier](../../../scripts/probes/probe_mca_moving_center.py)
checks the new interpolants and both allocations.

Keep the notation and all steps of [the uncovered-site proof](mca-uncovered.md)
unless modified here. We give two refinements. A deficient core incurs
a loss in the count of fresh labels. For the other cases a change of
value variable makes the received value independent of the scalar on
the entire covered part of the grid. A partially rectangular set of
monomials exploits this change while keeping the old weight bound.

## Rich heads and a loss for deficient cores

Set \(e=535900000, t=n-e, d=n/4-1\) and \(K=65000\). Use the
[original witness selection and rich heads](mca-tangent-rank.md#1-heads-and-the-two-ordinary-equations).
The unconditioned order-257 board has plane cap 51594 and value cap
514, so the number \(j\) of rich heads is at most 514. In the ordinary
branch use the old minimum core size \(C=t-1-\lfloor e/K\rfloor\).
For \(j\ge3\) separate out the case in which every core has at least
\(t-1\) sites. In this full branch instead use \(C=t-1\) throughout.
The hypotheses forcing collinearity hold already with the smaller \(C\).

Write \(o\) for the actual number of uncovered sites and \(L\) for
the total assigned population on the rich heads. If \(j\ge3\) in
the ordinary branch, some head has core size at most \(t-2\).
Let \(l\) count labels assigned to that head. Each requires two
or more fresh hits. A covered site permits at most one fresh
incidence across all assigned labels, since all such labels cancel
the same nonzero primitive direction at the site. An uncovered site
permits at most one per head. Thus
\[
 L+l\le n+(j-1)o.
\]
Alternatively choose only one fresh hit per label. Now the deficient
head contributes at most \(l\) hits on the uncovered sites and the
others at most \((j-1)o\). Hence \(L\le n+(j-1)o-o+l\).
In fact the two inequalities give \(2L+o\le2n+2(j-1)o\).
The [Lean double count](../../../ArkLib/Research/ProximityGap/Frontier/McaFreshHits.lean)
gives a saving of \(\lceil O/2\rceil\) for \(o\le O\), and its
arithmetic lemma allows several deficient heads. The verifier uses
the slightly weaker bound
\[
 L\le \min\{j(e+1),\ n+(j-1)O-\lfloor O/2\rfloor\}.
\]
In the full branch or for \(j<3\) use the previous bound with no
subtraction. Denote the resulting upper bound by \(J\).

## An interpolation board with a moving center

Suppose \(j\ge3\). Subtract a fixed rich head \(A(X)+ZB(X)\)
in the value variable. Put \(T=a(X)+Zb(X)\) for the common primitive
direction, with maximum coordinate degree \(h_0\). At any covered site
\(x\) the received line is
\[
 L_x(Z)=A(x)+ZB(x)+T(x,Z)c_x
\]
for a scalar \(c_x\), by polynomial collinearity and coprimality.
In particular \(T(x,Z)\ne0\) as a polynomial, even if it vanishes
at an individual scalar.

Use either ordinary interpolation order \(r\) and drop \(u\) with
\(h=\min(j,40)\) cropped cores. Write \(o_x\) for the number of
these cropped cores containing \(x\). Keep
\[
 W=rt-hud,\qquad v=\lfloor(W-1)/d\rfloor,\qquad r_x=r-u o_x.
\]
Fix an upper bound \(H\le d\) for \(h_0\), a plane cap \(s\ge v\),
and a center multiplicity \(\lceil r/3\rceil\le k\le v\) local to
this board. For \(0\le i\le v\) put \(b_i=(k-i)_+\). Use
\[
 X^w Z^c T^{b_i}(Y-A-ZB)^i,\qquad
 0\le w<W-id-b_iH,\quad 0\le c\le s-\max(i,k).
\]
These polynomials are independent by taking the highest power of the
shifted value and cancelling the common nonzero factor there. They
obey the old bounds on weight, value degree and total scalar/value
degree. All coordinate lengths are positive since \(H\le d\).
The number of columns is
\[
 \sum_{i=0}^v (s+1-\max(i,k))(W-id-b_iH).
\]

At covered sites substitute \(Y=A+ZB+TY'\) and divide by \(T^k\).
The transformed monomials are \(X^w Z^c T^{(i-k)_+}(Y')^i\),
all of scalar degree at most \(s-k\). Impose order \(r_x\) at
\((X-x,Y'-c_x)\), identically in \(Z\), costing at most
\((s+1-k)\binom{r_x+1}2\) linear conditions. This suffices for
ordinary order \(r_x\) at \((X-x,Y-L_x(Z))\) in the original equation.
Indeed the change of variables is invertible over the local ring at
that point over the coefficient field \(\kappa(Z)\), since \(T(x,Z)\ne0\).
The low-order coefficients after translating the original equation by
the received line are polynomials in \(Z\). Vanishing over \(\kappa(Z)\)
is therefore an identity, including at the exceptional scalar. On the
uncovered sites impose the usual order \(r\) directly.

Put \(M=\binom{r+1}2\). By summing the linear and pair terms of the
quadratic site cost, using pair intersections of size at most \(d\),
\[
 \sum_x\binom{r_x+1}2\le R_*=
 nM-hC\left(M-\binom{r-u+1}2\right)+\binom h2 d u^2 .
\]
Since \(k M\ge\binom{r+1}3\), for \(o\le O\) the row count is at most
\[
 (s+1-k)(R_*-OM)+O\left((s+1)M-\binom{r+1}3\right).
\]
Positive surplus supplies an ordinary equation with all the hypotheses
of the prior argument. After constructing it, the proof always works in
the original variables. In particular the strict section assignment,
cofactor bound, slope equation, pole charges and tangent determinant
carry over unchanged.

## Intervals and allocation

Begin at \(O=n-U\) from the original union inequality. For every
\(1\le i<j\) and \(z\le h_0\), applying the same inequality with
pair intersections at most \(d-z\) gives
\[
 n-o\ge V_i(z)=
 \left\lceil\frac{2ijC-j(j-1)(d-z)}{i(i+1)}\right\rceil .
\]
Take the smallest \(i\) maximizing \(V_i(0)\). Therefore on the
interval \(n-V_i(z)+1\le o\le O\) the center degree is at most
\(z-1\). Apply the new board separately to both equations there,
retaining the original cap when it is better and increasing the
primary cap if necessary to keep it at least the companion cap.
Increasing a cap preserves a certificate since the same polynomial
is still allowed. For \(j<2\) take \(U=0\).
Set \(O=n-V_i(z)\) for the next interval.

Use orders 154 and 257 with drops 1 and 2, except at \(j=9\), where
the orders are 151 and 255. The derivative board has parameters
\((7,14,195)\), 13138 rows per site and surplus 126743339.
In the full branch use the new intervals for \(3\le j\le42\) and
in the ordinary branch for \(10\le j\le42\). The successive \(z\)
values in units of ten thousand are
\[
\begin{array}{c|l}
j=3 &30,60,90,110,130,160,220,290,390,500,590,670,730\\
\text{otherwise} &50,80,90,100,110,120,135,150,170 .
\end{array}
\]
Stop before the first interval whose lower bound is at or below the
first auxiliary threshold in [the earlier profile](mca-uncovered.md#5-profiles-and-replay),
or zero if there is no auxiliary. On each new interval using that
auxiliary, replace only its lower threshold by the new lower endpoint
and recompute its plane cap. Thereafter resume the former thresholds
with the reduced upper endpoint. The same transverse estimate and
determinant alternatives apply. The verifier tests the positive surplus
using the original monomial sum after choosing each improved plane cap.
For each interval it also checks the field-size guards, both price
endpoints, the residual resultant bound and the four allocation corners.

| Branch | Feasible head counts | Intervals | Endpoint checks | Worst \(j\) | Maximum bill |
|---|---:|---:|---:|---:|---:|
| Full | 274 | 643 | 840566 | 12 | 2147483396 |
| Ordinary | 279 | 581 | 797988 | 14 | 2147481925 |

Both bills are below \(2n\). The width reduction and monotonicity
give the stated lower bound on first failure.
