# Weight-eight quadratic factors at 723,050,000 agreements

Let $n=2^{30}$, $k=n/2$, $D=k-1$, $A=723050000$,
$\alpha=A/n$ and $\gamma=A-D+4=186179093$. Use any injective grid
over a prime field of size at least the BLS scalar prime, any
positive interleaving width and the
[packed scalar setup](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Take a primitive factor $G$ irreducible over the function field,
of total jet degree $12\le d\le21$, derivative weight eight and
last degree two. Assume the regularity and characteristic conditions
of the [primary reduction](primary-w-half.md), in particular nonzero
separant on each trajectory and characteristic above $\Delta+4$,
where $\Delta$ uses weights $1,D,D-1,\ldots,D-4$.

**Two proper sections of aggregate degree and weight at most
$(1035264,553728)$ and at most 19 exceptions cover all such regular
trajectories with at least $A$ hits.** This written branch lemma
does not require any lower contact estimate from the cofactor cut.
It replaces the three weight-eight quadratic cases of the
[earlier schedule](short-tuples-half.md) at the new count. The
primary reduction at this count and the other families are separate.

## A bound for every distribution of hits

Write $B=[Y_4^2]G$. Since its two last variables use the entire
weight, $B$ depends only on $X,Y_0$. Put $M=\deg_{Y_0} B\le d-2$.
A term of $B$ forces grade $\mu(G)\ge3M+10$ for the grading
$3t+2x$ on total jet degree $t$ and positive-slot degree $x$.

Factor $B=c(X)\prod_i F_i^{\lambda_i}$ over the algebraic closure
of the packed constants, with primitive irreducibles of ordinate
degree $u_i>0$ and $(1,D)$-degree $H_i=u_iD+E_i$, $E_i\ge0$.
Then
$$
 \deg c+\sum_i\lambda_i H_i\le\Delta-2D+8.
$$
Exclude at most $M$ polynomial roots of $B(X,f)$, counted over
the function field. Choose one set of $A$ hits per remaining word
and any distribution on the words. Let $p_a$ be the probability
of using site $a$, so $\sum_a p_a=A$. Set
$V=n^{-1}\sum_a(p_a-\alpha)^2$.

At a site with received value $y_a$ let $\nu_j$ minimize $jr+s$
over translated terms $(X-a)^r(Y_0-y_a)^s$. Put
$b_i=\nu_1(F_i)$, $y_i=\nu_2(F_i)-b_i$. Primitivity and
$\nu_2\le2\nu_1$ give $0\le y_i\le\min(b_i,u_i-b_i)$.
Evaluation on each trajectory gives $\sum_a p_a b_i\le H_i$,
since a hit contributes order at least $b_i$. For $u_i\ge2$ the
[discriminant estimate on all fibres](tight-quadratics.md#discriminants-on-all-fibres)
gives
$$
 \sum_a [b_i(b_i-1)+y_i^2]\le(u_i-1)(u_iD+2E_i).
$$
This uses only the diagonal estimate there. Each factor is separable
since $u_i\le19$ is below characteristic, and the homogeneous
ordinate change in that estimate covers leading-coefficient zeros.

Write $x=\sum_i\lambda_i b_i$, $y=\sum_i\lambda_i y_i$ and
$v=\operatorname{ord}_a c$. For the forward order $g_a$,
[top-weight contact](top-jet-contact.md#statement) with length and
minimum length both two gives $g_a\le x+y+2v$. Taking the square
of the last free variable in the forward substitution also gives
$g_a\le x+v+2$. Hence for $p=p_a$,
$$
 p g_a\le p(x+y/4)+3p/2+v+5(p-\alpha)^2.                 \tag{1}
$$
Indeed for $v\le2$ take a quarter of the first bound and three
quarters of the second. After subtracting $p(x+y/4)+3p/2+v$
the remainder is at most $v(5p/4-1)$. For $v\ge2$ use the second
bound alone, leaving at most $(p-1)v+p/2\le5p/2-2$.
Both are at most $5(p-\alpha)^2$ since
$2-5\alpha/2-(5/2)^2/20>0$.

## Using the site probability in the discriminant estimate

For each nonlinear factor suppress $i$ and set $\epsilon=685/100000$,
$L_u=3u(1-\eta)/4$ with the following multipliers.

| $u$ | 2 | 3 | 4 | 5 | 6 | 7–19 |
|---|---:|---:|---:|---:|---:|---:|
| $\rho$ | $1/3$ | $11/16$ | $197/200$ | $9/10$ | $17/20$ | 1 |
| $\eta$ | $1/2$ | 0 | 0 | 0 | 0 | 0 |

For $z=(1-\eta)b+y/4$ and $C=b(b-1)+y^2$ we have
$$
 pz\le \rho C/(2(u-1))+(1-\eta-\rho/2)uD/n+
 \epsilon u+L_u(p-\alpha)+3u(p-\alpha)^2 .
$$
Indeed maximizing the difference over all real $p$ requires only
$$
 \alpha z+(z-L_u)^2/(12u)-\rho C/(2(u-1))
 -(1-\eta-\rho/2)uD/n\le\epsilon u.
$$
The largest left side divided by $u$ over the 822 possible triples
$(u,b,y)$ is $6307423799/927712935936$ at $(3,2,0)$.
Summing, adding $\eta\sum_a p_a b$, and using the evaluation and
discriminant estimates gives
$$
 \sum_a p_a(b+y/4)\le uD+(\eta+\rho)E+nu(\epsilon+3V)
 \le H+nu(\epsilon+3V).
$$
For linear factors $y=0$ and evaluation alone suffices. Thus (1),
summed with all factor multiplicities and $\sum_a v\le\deg c$, gives
$$
 \sum_a p_a g_a\le 3A/2+\Delta-2D+8+n[M\epsilon+(3M+5)V].
$$

## Two proper cuts

Call a word tight if some $A$ hits have contact sum at least
$\Delta+\gamma-T$. Choose such hits on each tight word. In each
row with upper ordinate degree $h$, every distribution on these
words satisfies $V>V_0$, since the following margin is positive.
$$
 2D-8+\gamma-T-3A/2-n[h\epsilon+(3h+5)V_0].
$$

| $M$ | Lower $(d,w,q,\mu)$ | $T$ | $10^6 V_0$ | Margin floor | Ordinary floor | Weighted floor |
|---|---|---:|---:|---:|---:|---:|
| 0–15 | $(12,8,2,36)$ | 22000000 | 750 | 2753616 | 10383 | 14685 |
| 16–19 | $(18,8,2,58)$ | 10000000 | 300 | 5626810 | 53282 | 51555 |

Use Adaptive $(m,W,v,c,C)=(384000,276864,517632,36864,1812096)$
in the [full width count](stopped-half.md#shared-parameters-and-width-count).
The signed surplus $S=mAZ-DP+U-nR(m)$ is
$3506289403815501812864406077601560944$ for
$Z=3832006943588973641072177$ jets. For the complement use cutoff
$mA$ and allowance $\gamma-T$. For the tight population use the
[minimum-norm orders and spacing bound](weighted-curvature.md#weighted-interpolation)
with $J=9714924980248997729$ positive-slot tuples and
$\ell=\operatorname{round}(7Z/(9J))=306791$. Both thresholds are
below $1/1000$ and $\ell A<mn$. Use allowance $\gamma$ by regularity,
cutoff $L=(m-1)A+\lfloor n\ell V_0\rfloor$ and surplus
$$
 S+(L-mA)Z-Jn(9\ell^2 V_0/14+\ell/10).
$$
The last two columns subtract the width loss at the respective
cutoff and allowance, divide by $mZ$ and round down. Each strict
comparison on a nonempty population supplies a vanishing auxiliary
outside the multiples of the same irreducible $G$.

Only one row applies to $G$. The two sections therefore cost at most
$(2v,2W)$ in aggregate. Equivalently the conservative
[regular population charge](half-cuts.md#charges) including roots is
$$
 2\left\lceil4(k+80)^3\Phi(21,9;21,8;517632,276864)\right\rceil+19
 =783829895357745179216193490458771475.
$$

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/quadratic_factors_half.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/quadratic_factors_half.py
~~~
