# Isolated trajectories at half rate

Let $n=2^{30}$, $k=2^{29}$ and let $p\ge P_{\rm BLS}$ be a prime as
in [coupled incidence](coupled-incidence.md). On any injective grid in
$\mathbb F_p$, at every positive interleaving width, at most
$\lfloor p/2^{128}\rfloor$ codewords agree with any one received word
at **723,471,824** or more sites. Thus **350,270,000** errors are safe
and the first failing error count is at least **350,270,001**.
This improves [graded tilt](graded-tilt.md) by 422,962 errors.

This computer-assisted written proof applies the
[saturated contact theorem](saturated-contact.md) only when one
linear factor remains. On that factor we separate the words that need
interpolation from those counted by four independent Taylor equations.
The two stronger profiles also account for the weight already spent
on that factor. The exact first failure remains open.

## Inputs and primary interpolation

Pack the interleaving rows using powers of an indeterminate over
$\mathbb F_p$, preserving distinctness and joint agreement. Work over
the resulting rational function field $F$. Use $D=k-1$, $A$ required
hits, $B=kn/A$, $\delta=A-D$ and $\gamma=\delta+4$.
The variables $Y_0,\ldots,Y_4$ denote Hasse jets. A monomial has
total jet degree $t$, weight $a$ with weights $0,1,2,3,4$, and
degree $x$ in $Y_1,\ldots,Y_4$. Use the following
[clipped supports](clipped-terminal.md#inputs-and-interpolation)
with local order $m$ and bounds
$(a,t,\deg_{Y_4},3t+2x)\le(W,v,c,C)$.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2330 | 1714 | 3100 | 428 | 10985 |
| Small auxiliary | 4000 | 2896 | 5392 | 378 | 18884 |
| Large auxiliary | 32000 | 23168 | 43136 | 4272 | 151072 |

Use subscript 4 for the primary row and power parameter $b=47$.
Write $Z,P,U$ for the jet count and sums of $t,a$, and $R$ for
the local rank allowing all coefficient powers from
[clipped rank](clipped-rank.md). The primary cutoff is
$L_4=m_4 A-(\ell-1)\delta$ and the primary margin is
$L_4(Z_4-1)-DP_4-nR_4$. The three profiles below use the same
$Z_4=35744119536330$, $P_4=67234741119461908$ and
$R_4=22284970819705743$.

| Safe errors | $A$ | $\ell$ | $L_4$ | Primary margin |
|---:|---:|---:|---:|---:|
| 350,213,360 | 723528464 | 36 | 1679288306765 | 41575389304112265 |
| 350,250,000 | 723491824 | 35 | 1679390838878 | 3664961678773696745442 |
| 350,270,000 | 723471824 | 35 | 1679344918878 | 2023591709665469065442 |

The first row has margin $-40457365031762790$ at one fewer agreement
with unchanged $\ell$. This only tests the fixed primary support.
The other two rows use smaller multiplicity and larger degree budgets.

Use [the primary input](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
The primitive exceptional factors involve $Y_4$, are irreducible
over $F(X)$ and their $\ell$th powers divide every primary equation.
Their squarefree product has degree and weight at most
$(d_0,w_0)=(\lfloor v_4/\ell\rfloor,\lfloor W_4/\ell\rfloor)$,
equal to $(86,47)$ for $\ell=36$ and $(88,48)$ for $\ell=35$.
The hypotheses used here are as follows.

* $6\le k<A<n$, $0<\delta<n/4$, $n^2-9\ge n\delta$,
  $Dv_4<L_4$, and the displayed primary margin is positive.
* $4\le\ell\le m_4$, $\ell^3\le54(\ell-3)^2$, $b\ge10$,
  $\lfloor2v_4/\ell\rfloor\ge2$ and $10d_0+bw_0\ge10+4b$.
  Each support has $0<c\le W/4$ and $C\ge3v$.
* The characteristic exceeds $n$, all $m,v+2W+1$,
  $\ell(10v_4+bW_4)$, $3(k+1)(d_0+1)$ and $L_4+5$.
  These cover the interpolation indices, power maps, separants
  and Taylor orders. In detail, put $\Delta_*(Q)$ equal to the
  maximum of $\deg_X+Dt-a$ on monomials of $Q$. For any remaining
  product $G$, Gauss's lemma gives $G^\ell$ dividing a nonzero
  primary polynomial over $F[X]$. Additivity and the strict
  primary cutoff with weights $(1,D,\ldots,D)$ imply
  $\ell\Delta_*(G)\le L_4-1$. In particular
  $\max(k+3,\Delta_*(H)+4)<p$ for every single factor $H$.

## Deletions and source widths

Let the current nonempty squarefree product $G$ have degrees
$(d,w,q)$ in total jet degree, weight and $Y_4$, with
$4q\le w\le3d+q\le4d$. Write $\Delta=\Delta_*(G)$.
At a site $(s,y_s)$ let $g_s$ denote the order in $T$ under
$X=s+T$, $Y_0=y_s+TU_0$ and $Y_j=U_{j-1}+TU_j$ for $1\le j\le4$.
For each trajectory fix any $A$ hits and let $\sigma$ sum $g_s$
on them. At each deletion consider the regular trajectories solving
just one remaining factor. A trajectory solving several can be
deferred until only one of its factors remains. On those considered
the separant $G_{Y_4}$ does not vanish identically and
$\sigma\le\Delta+\gamma$.

For an allowance $\eta$ valid on the trajectories under consideration,
meaning $\sigma\le\Delta+\eta$, and a bound $\Delta+w\ge Dd+e$,
use the [clipped quotient test](clipped-rank.md#quotients).
Both auxiliary rows have **$Dv>mA$**. The exact initial source has
one coefficient width $(mA-Dt+a)_+$ per jet. Summing the signed
widths can only decrease that dimension, while the unrestricted
local rank still bounds the initial rank. Thus
$$
 \Sigma=mAZ-DP+U-nR
$$
is a lower bound on the initial surplus. In particular we keep the
entire original support. At step $i$ use cutoff
$mA-i(\Delta+\eta)$ and exact reduced caps, including subtraction of
$i$ times the actual graded degree of $G$ from $C$. Hold the support
choice fixed throughout this chain. The local ranks cancel by
[quotient cancellation](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank).
The difference of multiplier and source widths is nonnegative even
when one or both widths vanish. Since the graded degree is at least
$3d$, an upper bound $\mathcal L$ sums
$$
 (z+\eta)_+-z_+,\qquad z=mA+W-i(Dd+e+\eta)-Dt
$$
over $i\ge1$ with capped jets
$(a,t,\deg_{Y_4},3t+2x)\le(W-iw,v-id,c-iq,C-3id)$.
If $\Sigma>\mathcal L$, the auxiliary equation vanishes on the
considered trajectories and omits some factor as a divisor. Charge
the trajectories on that factor and delete it. The loss at fixed
allowance is nonincreasing as $d,w,q$ and $Dd+e$ increase.

### Products with last degree at least two

Use the small auxiliary. There are four tests.

1. If $w=8$ then $q=2$. Through degree eleven the leading coefficient
   in $Y_4$ lies in $F[X,Y_0]$ with $Y_0$ degree at most nine. By
   [the frequency bound](filtered-incidence.md#high-contact-on-the-quadratic-product)
   and its specialization degree correction, reserve $n^2$ exceptional
   words and test $(2,8,2)$ with $e=0$ and
   $\eta=2\delta-n/2+\lfloor\sqrt{n^2-4n\delta+4}/2\rfloor+8$.
2. At weight eight from degree twelve test $(12,8,2)$ with ordinary
   parameters $(\eta,e)=(\gamma,0)$.
3. At every weight at least nine apply the
   [first derivative alternative](terminal-caps.md#a-first-derivative-suffices-at-the-quarter-rate-boundary).
   Each hit with $g_s\ge5$ consumes at least four separant zeros.
   If there are $h$ such hits then
   $\sigma\le\Delta-D+4+h$ and $4h\le\Delta-D+4$.
   Either all considered trajectories have
   $\sigma\le\Delta+\gamma-u$ or a witness forces
   $\Delta\ge D-4+4(A-u)$. Test $(3,9,2)$ twice, first with
   $(\eta,e)=(\gamma-u,0)$ and then with
   $(\gamma,D-4+4(A-u)-3D+9)$. For the witness branch at actual
   degrees one may take $Dd+e=\max(Dd,D-4+4(A-u)+w)$.
   This is nondecreasing in both $d$ and $w$ and every such product
   has $d\ge3$. Thus these tests include every $q\ge3$ without any
   condition on a second derivative.

### The last linear factor

When $q=1$ there is just one factor $H$. Use the following caps on
$d$ for the contact split, together with the preceding thresholds $u$.

| Safe errors | $u$ | $w=4$ | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 350,213,360 | 21000000 | 25 | 23 | 20 | 16 | 11 | 4 |
| 350,250,000 | 21000000 | 25 | 23 | 20 | 17 | 12 | 5 |
| 350,270,000 | 12000000 | 26 | 24 | 21 | 18 | 12 | 6 |

Above the caps use the large auxiliary with ordinary tests one
degree above each entry. For $w\ge10$ use the ordinary test at
$(3,10,1)$ since $w\le3d+1$. This ends the deletion sequence.

Within the table, use the small auxiliary on trajectories with
$\sigma\le\Delta+4$. A single test at $(1,4,1)$ with allowance four
and $e=0$ suffices. For trajectories with $\sigma>\Delta+4$ use the
four transverse equations below. No later factor choice is needed.

| Safe errors | Minimum of four higher margins | Minimum of seven large margins | Allowance-four margin |
|---:|---:|---:|---:|
| 350,213,360 | 107152400190897342926804 | 3236859211993137359503292004 | 5240595334443179027260152 |
| 350,250,000 | 38318703883145139849022 | 5012874538636056812128462716 | 5170464550058474879420152 |
| 350,270,000 | 4654124769159066833581 | 3413060111781721003425488128 | 5132183554215295759420152 |

## Counting isolated trajectories

Write $H=S Y_4-P_0$ and use the retained-$Y_4$ graph at a
transcendental Taylor centre, on the open set $S\ne0$. Put
$E=\max(1,d-1)$ and $G_*=w-3$. The
[retained recurrence (21)](coupled-incidence.md#5-the-charts-used-for-final-factors)
gives $c_{4+h}=N_h/S^h$ with
$$
 \deg N_h\le1+hE,\qquad \mathrm{wt}(N_h)\le4+hG_*.
$$
This recurrence works whether or not $S$ involves $Y_3$.
Indeed differentiating the graph equation solves for the
derivative of $Y_4$ with denominator $S$, numerator degree at most
$d$ and weight at most $w+1$. The graph derivation multiplied by
$S$ therefore raises the degrees by at most $(E,G_*)$. Differentiating
$S$ itself needs no denominator and its derivative has degrees at most
$(E,G_*)$, giving the same bounds when differentiating $S^{-h}$.

The [saturated contact theorem](saturated-contact.md) gives independent
gradients of $c_k,\ldots,c_{k+3}$ on this graph for each high-contact
trajectory. Clearing denominators preserves independence at the zeros.
The numerators lie in level $k+4$ of the filtration with caps
$(E,G_*)$ per level. The filtered degree of the graph is bounded by
$T(d,w)=\Phi_4(E,G_*;(d,w))$ from
[the actual equation degrees (20)](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees).
Successive sections are proper on the components through the target
points by independence in the regular local charts. The four initial
coefficients determine a regular trajectory by recurrence, so each
point counts at most one word. The isolated-point charge is
$$
 I(d,w)=(k+4)^4 T(d,w).
$$

## Incidence accounting

Write $J(s,t;v,W)$ for [the deletion multiplier (27)](coupled-incidence.md#6-couple-deletion-to-the-product-that-remains)
with aggregate factor degrees bounded by $(s,t)$. All calls have
$s\ge t$ for the nonnegative coefficient chamber, and $J=0$ when
$t<4$. Write $J_s,J_l$ for the small and large auxiliary degree pairs,
respectively. Reserve $X_0=(1+w_0)n^2$ for frequency exceptions
since each deletion consumes weight at least four. Define
$O(W)=C_{\rm off}(W)/2$ with the weight argument in (2) of coupled
incidence. The [single-copy estimate](terminal-caps.md#paying-for-each-possible-final-product)
applies since $\ell^3\le54(\ell-3)^2$. The verifier checks the pinned
cost against this bound at each weight used.

If the large support occurs, the last factor is deleted without a
split. The large support dominates all earlier auxiliary degree pairs,
so the cost is at most
$$
 O(W_4)+X_0+B^3J_l(d_0,w_0).
$$
This also covers an empty product reached without a linear factor.

For the split at $\ell=36$ use the full aggregate budgets on all
small deletions including the last low-contact deletion. The bound is
$$
 O(W_4)+X_0+B^3J_s(d_0,w_0)+\max_{d,w} I(d,w).
$$
Enumerating all 93 pairs with $\lceil w/4\rceil\le d$ through the
first row of caps gives maximum $T(11,8)=109375/72$ and isolated
charge $126201663517157430139225949106631500000$.

For the splits at $\ell=35$ use the
[conditional count](conditional-eighth.md#weight-left-for-words-outside-the-exceptional-product).
Fix the initial squarefree product weight $r$ and last factor degrees
$(d,w)$. Away from the initial product divide the primary family by
the full common powers of its exceptional factors. This preserves
independence and local multiplicities there, leaves no exceptional
factor with common multiplicity at least $\ell$, and permits the
weight cap $W'(r)=\max(4\ell,W_4-\ell r)$. Use $O(W'(r))$ there.

Separately charge the [initial singular points](conditional-eighth.md#singular-points-on-the-exceptional-product),
including intersections of distinct factors. The product and its
last partial are coprime by squarefreeness, positive last degrees
and the characteristic bound. With $E_0=d_0-1$, $F_0=w_0-4$ we have
$1\le F_0\le E_0$ and $36E_0\ge25F_0$. The singular charge is
$$
 C_{\rm sing}=\Phi_4(E_0,F_0;(d_0,w_0),(E_0,F_0))
                \sum_{i=0}^3(2B)^i.
$$
All earlier deletions together use at most $(d_0-d,r-w)$ by
additivity. The small deletion for low contact on the last factor
uses just $(d,w)$. Enlarge total degree to at least the weight in
each call to $J_s$. Thus the joint bound is
$$
\begin{aligned}
 &O(W'(r))+C_{\rm sing}+X_0+I(d,w)\\
 &\quad+B^3\big[J_s(\max(d_0-d,r-w),r-w)+J_s(\max(d,w),w)\big].
\end{aligned}
$$
Enumerate all pairs through the specified caps with $4d\ge w$ and
$w\le r\le w_0$, omitting $0<r-w<4$ since no deletion has that weight.
Both maxima occur at $(d,w,r)=(12,8,48)$ with $T(12,8)=61625/36$.
Here the large initial weight reduces the outside cost enough to
admit the degree-twelve factor.

| Safe errors | Split cases | Ceiling without split | Ceiling with split |
|---:|---:|---:|---:|
| 350,213,360 | 93 | 123938033285367723086159311008473183418 | 151369191881299416722944198601148901405 |
| 350,250,000 | 3865 | 136252168650333132213084981680471132392 | 149956723925113148347405713712726500718 |
| 350,270,000 | 4064 | 136263468822429809214354355342029221989 | 149957366301925762960261783478392023255 |

All six ceilings are below
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.

## Reproduction

Run the [verifier](../../../scripts/probes/fourth_order_lists/isolated_half.py)
from the repository root with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/isolated_half.py
~~~

It outputs one JSON record per profile with recalculated ranks,
moments, twelve quotient tests and both incidence ceilings. It checks
the arithmetic of this written argument. The geometric theorem and
the production result remain outside Lean.
