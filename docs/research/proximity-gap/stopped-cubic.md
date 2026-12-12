# Stopped quotients for two weight-thirteen cubics

Use the packed scalar setup of [tilted quarter](tilted-quarter.md),
$n=2^{30}$, $k=2^{28}$, $D=k-1$. Consider a primitive irreducible
fourth-order equation $G$ of total jet degree $d\in\{11,12\}$,
derivative weight 13 and last degree three. Select exactly
$A=474242855$ hits per regular solution, even when more are available.
The following are population ceilings **before** any outside,
singular or previous deletion charges.

| Degree | Irreducible | Split product of positive last-degree factors |
|---:|---:|---:|
| 11 | 4769347781729132710855601448501755904 | 18253121185861983582922395759476112128 |
| 12 | 4871078174453161950988792251957755904 | 21051818723661036613290948632743142272 |

The proof finds a single proper auxiliary for the whole nonempty
regular list in each irreducible case. The choice of comparison
depends on the equation and on the collection of hit sets. These
charges can be used alongside the [smaller cubics](top-cubic-hit.md).

## Three alternatives

Put $\gamma=A-D+4$, $\Delta=dD-13+e$ for the discounted degree,
$B=dD-13+\gamma$, and $E=870000000$. We have $e\ge0$ by taking a
monomial of degree $d$. For every selected hit set $I_f$, the
[separant inequality](graded-hit-orders.md#quotient-comparison-on-the-selected-sublist)
bounds the sum of the forward orders $g_a$ on $I_f$ by $B+e$.
For any distribution on the words let $p_a=\Pr(a\in I_f)$.
Set $Q=19521/100000$.

1. If $e\ge E$, use uniform orders in a full quotient comparison.
2. Otherwise, if every distribution has $\sum p_a^2\ge nQ$, use
   common weighted orders in a full quotient comparison.
3. In the remaining case fix a distribution with $\sum p_a^2\le nQ$.
   Stop the quotient comparison with a nonempty support. The
   distribution is only used to bound dimensions. The equations
   still vanish on every word with the selected hits.

## The full comparisons

Use [graded hit orders](graded-hit-orders.md) with caps
$(m,W,v,c,C)=(1000000,974800,1766700,139000,4822000)$ on order,
weight, total degree, last degree and $t+4x$. Here $t$ counts all
jet factors, $x$ the positive slots. The uniform strict cutoff is
$mA$. In the weighted case take scale $1342169$, slope jump bound
$1514248475053963608913$, and variance floor $V=Q-(A/n)^2$.
The resulting cutoff is $474436781302554$.

For either cutoff $L$, keep the same allowance $\gamma$ at every
step. At positive step $j$ count jets with
$$
 t+11j\le v,\quad p+13j\le W,\quad r+3j\le c,\quad
 t+4x+20j\le C,\quad
 t+(11+\sigma)j\le (L+W+\gamma-1)/D,
$$
where $p$ denotes derivative weight and $r$ the last exponent.
Indeed $d\ge11$, and weight 13 requires at least four positive
slots. Positive width requires the last inequality whenever
$\sigma D\le\gamma+e$, since the monomial weight after division
is at most $W-13j$. Each width difference costs at most $\gamma$.
After charging these widths the remaining margins rounded down are

| Case | $\sigma$ | Margin |
|---|---:|---:|
| Large excess | $4$ | 82932263387991112564204084788166596098 |
| Weighted | $3/4$ | 118922872989302639459424739286269603242 |

## Stopping at step 325000

Use the [stopped quotient inequality](stopped-quotient.md) with
$m=12000000$, $W=11500000$, $v=\lfloor mA/D\rfloor=21200307$,
$c=1550000$, $J=325000$ and **no grade cap**. Write $Z,P,U$ for
the number of jets and the sums of total degree and weight, and
$\rho(u,W,v,c)$ for the [exact enlarged local rank](triangular-contact.md)
at order $u$. Put
$$
 T=mZ,\qquad S=mAZ-DP+U-n\rho(m,W,v,c).
$$
This lower bounds the initial surplus. For $\mathcal L$ charge
$\gamma$ times the count through $1\le j\le J$ using
$p+13j\le W$, $r+3j\le c$, and
$t+(d+3/4)j\le(mA+W+\gamma-1)/D$.
Dropping the total-degree cap in this count is safe.

Write $(W',v',c')=(W-13J,v-dJ,c-3J)$ and define
$$
 F_z=\sum_{\text{jets within }(W',v',c')}
 (mA-J(B+z)+W'-Dt)_+.
$$
This upper bound on the terminal dimension at excess $z$ replaces
each jet's weight by $W'$. It is convex. Take
$$
 \alpha=3250000T/n,\quad\beta=160000000T/n,\quad
 F=\max(F_0,F_E+\alpha E).
$$
Then $S_J+\alpha e\le F$ throughout $[0,E]$.

With $s=A/n$, $H=B/A$, the numerical check is the minimum over
$0\le g\le37=\lceil m/J\rceil$ integral and $0\le u\le1$ of
$$
 \frac nT\left[
 \rho((m-Jg)_+,W',v',c')+\frac{S-\mathcal L-F}{n}
 +\alpha u(g-H)+\beta\big((u-s)^2-V\big)\right].
$$
Take $u=s-\alpha(g-H)/(2\beta)$ clipped to $[0,1]$. Larger $g$
cannot decrease the expression at fixed $u$ since the rank is
already zero. The minimum rounded down is **54397** at $g=10$
for degree eleven and **60136** at $g=9$ for degree twelve.

The hypotheses of
[StoppedQuotient.exists_cut](../../../ArkLib/Research/ProximityGap/Frontier/StoppedQuotient.lean)
use the unscaled expression in brackets. The contact estimate gives
$\sum p_a(g_a-H)\le e$ and the second moment gives
$\sum(p_a-s)^2\le nV$. The local rank at the last step is used
as a lower bound, so equality for the enlarged powers matters.
The Lean lemma establishes the implication given these inputs.
The numerical checks and application to polynomial spaces are written
and computational.

## Population and reproduction

Each alternative supplies a proper cut with caps bounded by
$(21200307,11500000)$. Use the
[proper intersection charge](graded-hit-orders.md) in filtration
$(14,14)$ once. For a split squarefree product there is a
last-linear factor of weight four or five. Maximize the sum of
its graph bound and the [remaining graph partition](tilted-quarter.md)
over all compatible degree and weight splits, as for the smaller cubics.

Run the [verifier](../../../scripts/probes/fourth_order_lists/stopped_cubic.py)
with an optional agreement count, for example
`python3 -B scripts/probes/fourth_order_lists/stopped_cubic.py 474273625`.
