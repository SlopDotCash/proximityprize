# A single section for the weight-eight quadratic residual

At $A=723050000$ agreements in the [half-rate reduction](primary-next-half.md),
the entire remaining branch $(q,w)=(2,8)$ fits **one proper section
of degree at most 5662 and derivative weight at most 3028**, together
with at most 18 exceptions. The population bound for the branch is
$2718439551285036418786004384514066$. At identical first filtration
$(20,9)$ the [two-section bound](quadratic-factors-half.md) with
aggregate caps $(1035264,553728)$ and 18 exceptions would give
$497104730640977235726007003980496914$, over 182 times as much.
The assumptions here include the preceding W cut. The original
two-section estimate also applies separately without that cut.

## Every remaining word is tight

Keep the hypotheses of the [primary reduction](primary-next-half.md),
with $n=2^{30}$, $k=2^{29}$, $D=k-1$ and $\gamma=A-D+4=186179093$.
Write $M$ for the ordinate degree of $B=[Y_4^2]G$. The frequency
argument gives $M\ge10$, and $M\le d-2\le18$. The coefficient
forces total degree at least $d_0=M+2$ and grade at least $3M+10$.

For every remaining word and every choice $I$ of $A$ hits we have
$E_I=\sum_{a\in I}g_a-\Delta\ge160167363>D/4$. The individual W
comparison therefore admits slope $d_0+1/4$, since
$\Delta+8\ge d_0D$. Recalculate its denominator at the lower cell
$(d_0,8,2,3M+10)$ and this slope using the same W surplus
$251516640098323222004762956984348394$. The denominator bounds
the admissible sum of shifted jet counts from above because all
four degree cuts only tighten on passing to the actual degrees.
Subtract the ceiling of the resulting ratio from $\gamma$. This
gives the column $T$ in the table, an upper bound on
$\gamma-E_I$ simultaneously for all remaining words.

Remove the at most $M$ polynomial roots of $B(X,f)$. Choose any
$A$ hits on each other word. If this leaves a nonempty family, the
[discriminant and evaluation estimate](quadratic-factors-half.md#using-the-site-probability-in-the-discriminant-estimate)
holds for every probability distribution on these words. Its site
probabilities $p_a$ have variance $V=n^{-1}\sum_a(p_a-A/n)^2$.
The bound above on $\gamma-E_I$ then gives $V>V_0$ whenever
$$
 2D-8+\gamma-T-3A/2-n\big(M\cdot685/100000+(3M+5)V_0\big)>0.
$$
The mark column is the floor of this expression. Every retained
word enters this one weighted comparison.

| $M$ | $T$ | $10^6V_0$ | $1000b$ | Mark | Weighted |
|---:|---:|---:|---:|---:|---:|
| 10 | 26011730 | 2016 | 45 | 19638 | 276842 |
| 11 | 23283355 | 1743 | 42 | 37889 | 199332 |
| 12 | 20460415 | 1513 | 39 | 16487 | 140187 |
| 13 | 17537909 | 1316 | 37 | 17341 | 94492 |
| 14 | 14510473 | 1146 | 34 | 29710 | 60841 |
| 15 | 11372353 | 999 | 32 | 13177 | 36481 |
| 16 | 8117506 | 870 | 30 | 36061 | 19667 |
| 17 | 4742081 | 757 | 28 | 48527 | 9894 |
| 18 | 1249237 | 658 | 26 | 19498 | 5954 |

## A variance-dependent rounding bound

Use $(m,W,v,c,C)=(4200,3028,5662,403,19820)$. Write $Z,P,U$ for
the jet count and sums of total degree and derivative weight. Write
$R$ for the enlarged local rank at $m$. They are
$$
 (604107888072464,2062883387824913278,1430426963010577679,
   671745185678342955).
$$
There are $J=140002831291$ positive-slot tuples, so
$\ell=\operatorname{round}(7Z/(9J))=3356$ and $\ell A<mn$.

In the [weighted interpolation proof](weighted-curvature.md#weighted-interpolation)
the restriction $V_0<1/1000$ serves to bound $\sqrt{V_0}$ by $1/30$.
Use $b=(1+\lfloor\sqrt{10^6V_0}\rfloor)/1000$ instead. The real shifts
$z_a$ of the minimum-norm construction still have sum zero and sum
of squares $n\ell^2 V_0$. Cauchy–Schwarz gives
$\sum_a|z_a|\le n\ell\sqrt{V_0}<n\ell b$.
The same rounded orders are nonnegative since $V_0<V$ and
$\ell A<mn$. Their common cutoff is
$L=(m-1)A+\lfloor n\ell V_0\rfloor$.

The final column divides
$$
 LZ-DP+U-nR-Jn(9\ell^2V_0/14+3\ell b)
 -\operatorname{loss}((d_0,8,2,3M+10),L,\gamma)
$$
by $mZ$ and rounds down. Here the [full width loss](stopped-half.md#shared-parameters-and-width-count)
uses the regular allowance $\gamma$ and slope $d_0+1/3$, valid
since $3\gamma>D$. Positivity gives one vanishing equation outside
the multiples of the same irreducible $G$. Only one value of $M$
applies. The [regular proper-section bound](primary-w-half.md#regular-proper-sections)
charges at most $\lceil\phi(20,8,5662,3028)Q_3\rceil+18$, where
$Q_3=8(k+80)^3/3$. Including the earlier discarded population gives
$1273529806090821234938597858070471615$. Other branches still
control the overall ceiling.

The [exact verifier](../../../scripts/probes/fourth_order_lists/one_quadratic_half.py)
checks the 822 discriminant prices, the W ratios, both margins and
the population comparison. The geometric argument remains written.

    python3 -B scripts/probes/fourth_order_lists/one_quadratic_half.py

## A separate count for families with bounded fibres

For a family $L$ of messages each with at least $A$ hits, fix one member
$f$. Every other member must hit at least $A-D$ sites missed by $f$
since two distinct messages agree in at most $D$ places. If at each
site either all members hit or at most $s$ hit, double counting gives
$$
                   (|L|-1)(A-D)\le s(n-A).
$$
[AnchorFiber](../../../ArkLib/Research/ProximityGap/Frontier/AnchorFiber.lean)
proves the bound and the consequence $|L|\le31$ for $s=16$ at the
parameters of this note. It uses actual hits, including all agreeing
sites. The fibre condition is an additional hypothesis. The weighted
section argument above does not require it.
