# Two variation orders and a volume estimate at half rate

For $n=2^{30}$ and $k=2^{29}$ on every injective grid over a prime
field $p\ge P_{\rm BLS}$, **723,316,930 agreements** with any centre
suffice for list size at most $\lfloor p/2^{128}\rfloor$ at every
positive interleaving width. The first failure is at least
**350,424,895**, a gain of 1,069 over
[the two-perturbation calculation](two-perturbations.md).
This is a computer-assisted written bound. The exact crossing is open.

The [cubic variation](cubic-variation.md) controls a sum of contacts
by the number of sites at which a leading coefficient vanishes.
Its loss starts at contact eleven. The fourth variation loses one
order starting at twelve. If many sites have contact ten, the sites
of contact twelve must use two roots of the leading coefficient,
counted with multiplicity. We can therefore use whichever variation
has fewer expensive sites. This argument treats repeated factors
uniformly. A separate [volume calculation](graded-volume.md) allows
the full degree-fifteen linear case without any bound on its grading.

## A shared count of high contacts

Use the scalar packing and notation of
[the differential cut estimate](half-cuts.md). Put $D=k-1$,
$A=723316930$, $\gamma=A-D+4=186446023$ and $F_i=\{a:g_a\ge i\}$,
$h_i=|F_i|$ for the remaining product $G$. Here $g_a$ is the
forward order at the received value. At $(d,w,q)=(12,8,2)$ let
$B=[Y_4^2]G$, $b=[Y_0^{10}]B\ne0$ and
$e=\Delta+8-12D$. Then $\deg_X b\le e$.

**Claim.** If $h_{10}>e$, then $h_{11}+h_{12}\le e$ and both
$K_3$ and $K_4$ of [the coefficient lemma](cubic-variation.md#a-general-coefficient-lemma)
are nonzero.

For a weight-eight monomial of positive-slot length at least three,
the ordinate degree of its coefficient is at most nine. By
[maximal-weight divisibility](filtered-incidence.md#high-contact-on-the-quadratic-product)
this coefficient vanishes identically on every fibre in $F_{10}$.
Its highest possible ordinate coefficient at total degree twelve has
$X$-degree at most $e$. It must therefore vanish globally. Among
terms of total degree twelve and weight eight only
$bY_0^{10}Y_4^2$ remains. The top ordinate coefficients of $K_3,K_4$
are $10b,45b$ respectively, nonzero since $p>10$.

We know $b(a)=0$ on $F_{11}$. Fix $a\in F_{12}$, translate the
received point to zero and consider the terms in the forward
substitution of total $U$-degree twelve and invariant
$12+\sum i\beta_i-r=7$ for $T^r U^\beta$. Each input monomial in
this block has total degree twelve in the translated jets and
derivative weight minus translated $X$-exponent seven. Translation
does not change the top homogeneous jet part. Thus the inputs are
$$
 b'(a)T Y_0^{10}Y_4^2
 \quad\text{and weight-seven monomials with constant coefficients.}
$$
The first starts at order eleven. The others have $Y_0$-exponent at
most ten since at least two positive slots are needed. If any remain,
choose their least $Y_0$-exponent $t$. The leading terms at order $t$
have exponents $(t+\alpha_1,\alpha_2,\alpha_3,\alpha_4,0)$ on
$U_0,\ldots,U_4$, distinct for different input monomials. They
cannot cancel. Hence all the weight-seven terms vanish, and the
order-eleven term forces $b'(a)=0$. Counting roots of $b$ with
multiplicity proves the claim.

## Using the actual set size

For a choice $I$ of $A$ hits put $s_I=\sum_{a\in I}g_a$. We need
$s_I\le\Delta+\gamma-u$ except on fewer than $n^2$ polynomials for
each row below. The excess limit is inclusive.

| $u$ | Excess limit $E$ | Cut $H$ on $h_{11}$ | $F(H)$ |
|---:|---:|---:|---:|
| 2000000 | 533000000 | 371100000 | 348408561 |
| 20000 | 536850907 | 375200000 | 350396841 |

If $h_{10}\le e$, the second variation gives, outside the at most
ten roots of $B$,
$$
 s_I\le\Delta-2D+8+A+h_{10}\le\Delta+\gamma-u
$$
because $E\le D-4-u$. Otherwise use the claim. If $h_{11}>H$, the
fourth variation costs at most $h_{12}\le E-H$. Outside at most
eight roots of $K_4$,
$$
 s_I\le\Delta-4D+8+3A+E-H\le\Delta+\gamma-u .
$$
For $h=h_{11}\le H$, every weight-eight coefficient vanishes on
$F_{11}$, so $K_3(a,Y)$ is identically zero there. Even a miss
costs one root. Outside the at most nine roots of $K_3$,
$$
 s_I\le\Delta-3D+8+2A+2|I\cap F_{11}|-h .
$$

Suppose $n^2$ polynomials violate the desired bound and select one
offending $I$ per polynomial. Discard the roots of $K_3$.
As in [the frequency argument](filtered-incidence.md#high-contact-on-the-quadratic-product),
the frequencies $p_i$ among the remaining choices have sum $A$ and
sum of squares at most $D+1/n$, since $n^2-10\ge n(A-D)$.
Cauchy–Schwarz on $p_i-A/n$ and $\mathbf1_{F_{11}}-h/n$ gives
$$
 \left(n\sum_{i\in F_{11}}p_i-hA\right)^2
 \le h(n-h)(nD+1-A^2).
$$
The mean signed count $2|I\cap F_{11}|-h$ is therefore at most
$$
 \frac{(2A-n)H+\sqrt{4H(n-H)(nD+1-A^2)}}{n},
$$
using $2A\ge n$ and $h\le H\le n/2$. Let $F(H)$ be the floor of
this quantity. The table gives $F(H)\le 2D-A-4-u$. By integrality
some choice meets the desired bound, a contradiction.
[FixedHitFrequency.lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedHitFrequency.lean)
checks the centered inequality from the supplied moments.

## The complete comparison

Use [the half-rate supports and deletion rules](half-cuts.md#which-factors-are-removed)
with the following parameters. The last column caps $3t+2x$, where
$t$ counts all jet factors and $x$ counts the positive-order ones.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2330 | 1714 | 3100 | 428 | 10985 |
| Light | 1000 | 724 | 1348 | 100 | 4721 |
| Middle | 16000 | 11584 | 21568 | 1520 | 75536 |
| Linear | 64000 | 46592 | 86272 | 8448 | 301952 |
| Quadratic | 2000000 | 1436480 | 2696000 | 186360 | 9434880 |

At $\ell=33$ the primary cutoff is $1679362174292$ and its margin
is $2640371290330314000648$. Keep Light and Middle, including the
weight-nine split with saving $15000000$ and excess $4368880438$.
Keep the six Linear degree caps $27,25,22,19,15,9$ at weights four
through nine. Omit Graded linear entirely.

At $(w,q)=(8,2)$, if $\deg_{Y_0}B\le9$ use Middle with allowance
$\eta_F=\Gamma+8=132728881$. Otherwise $d\ge12$ and $\mu\ge40$.
When $d=12$ and $e\le\eta_F+3D-2A-8=296707746$, use
[the earlier cubic estimate](cubic-variation.md#consequence-for-the-quotient)
to apply the same Middle comparison. Above this value use the two
savings in order up to their excess limits, then the ordinary bound
$\gamma$. Thus the three Quadratic comparisons at $(12,8,2)$ use
$(\eta,e_{\rm lower},\mu_0)$ equal to
$$
 (184446023,296707746,40),\quad
 (186426023,533000000,40),\quad
 (186446023,536850907,40).
$$
When $d\ge13$, $\Delta+8\ge13D$, so the last comparison applies
directly by monotonicity. The alternatives depend on the product,
so each deletion uses at most one reserve of $n^2$ exceptions.

| Auxiliary | Tests | Minimum surplus minus loss |
|---|---:|---:|
| Light | 3 | 1002491063180682383 |
| Middle | 5 | 171103681372442855839778824 |
| Linear | 7 | 23839345855746656378845344944 |
| Quadratic | 3 | 14374072284580401072979147876028281 |

Use [the previous charges](half-cuts.md#charges) with aggregate
pairs $(93,51),(93,11),(39,11)$ for Light, Middle and Linear.
Retain $52n^2$ exceptions. If there is no Quadratic deletion,
the largest isolated charge among the 111 cells occurs at $(15,8)$.
Use the [ordinary volume bound](graded-volume.md) there, giving
$146382387859853961968721180274184786395$ after rounding up.
All other isolated cells keep their earlier charges.

A Quadratic deletion can only start at weight eight. The deleted
factor consumes at least four, so at most one such deletion occurs
and any remaining last-slot factor has weight four. The deletion
cost on $(93,8)$ plus the entire weight-four maximum rounds up to
$10669575657583165274336965345279494912$, already covered by the
isolated charge above. No second charge is needed. All starting
degrees are at most $2696000<k-2600$, and the differential cut
hypotheses continue to hold.

The full sum rounds up to **150073996860492164666849775076156199105**,
leaving $4021190761466491761972379450745325380$ below the minimum
budget. At $A-1$ the last Quadratic test gives
$-13859801248994303251004615538314598$. This obstructs the specified
comparison only. Run the [verifier](../../../scripts/probes/fourth_order_lists/volume_half.py)
with assertions enabled to check the five supports, all eighteen
tests, 4,424 cofactor guards, the fixed-set inequalities and the sum.
The algebraic geometry and list estimates remain outside Lean.
