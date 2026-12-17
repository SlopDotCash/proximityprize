# Growth of products at conjugate anchors

Use the [pair-product setting](list-pair-products.md) on an injective
grid of $n=2^{30}$ sites over a sponsor prime field $\mathbf F_p$,
at $k=n/q$, $D=k-1$ and any positive width. Pack rows into an
indeterminate, working over $K=\mathbf F_p$ or $\mathbf F_p(T)$.
Take a list of distinct messages of degree at most $D$ agreeing
with one centre at least $A$ times each. Fix $b\in K[X]$ of degree
at most $D$. Remove messages for which $u_f=f-b$ is constant,
at most $\lfloor n/A\rfloor$ by disjointness of their hits.
Write $N>0$ for the remaining list size.

For $m=2,3$ choose $\alpha$ of degree exactly $m$ over $\mathbf F_p$.
Set
$$
 v_f=(u_f-\alpha)/(u_f-\alpha^p),\qquad S_m=\{\operatorname{div}(v_f)\},
 \qquad \rho_m=|mS_m|/N^m .
$$
Divisors are geometric. All functions have value one at infinity,
so $|S_m|=N$ and the sumset counts distinct products of $m$ factors
with repetitions allowed.

If the original list exceeds $\lfloor p/2^{128}\rfloor$, the following
strict bounds hold for **every translation and every choice of the
indicated anchors**. The last column means $|3S_3|>2^tN$.

| Rate | Agreements $A$ | $\rho_3$ above | $t$ |
|---:|---:|---:|---:|
| 1/2 | 549453857 | 0.12770 | 250 |
| 1/4 | 278921215 | 0.07246 | 249 |
| 1/8 | 142606335 | 0.03051 | 248 |
| 1/16 | 71303167 | 0.002486 | 245 |

At half rate we also obtain **$\rho_2>0.25698$** and $|2S_2|>2^{124}N$.
The quadratic and cubic conclusions concern different sets of divisors.
These written restrictions leave the [unrestricted first failures](grand-list-experiments.md)
open. The emphasis on distinct places of contact in
[The abc conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
and [Vojta’s conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)
motivates the final logarithmic derivative calculation. All arguments
below work directly in the given characteristic.

## One multiplier for each representation

Let $C$ be the monic minimal polynomial of $\alpha$. It remains
irreducible over $K(X)$ by pure transcendence. For an ordered tuple
put $E(X,Y)=\prod_{i=1}^m(Y-u_{f_i}(X))$ and $Z=\prod_i v_{f_i}$.
For each fixed product choose a polynomial $P_Z\in K[X,Y]$ of
$Y$-degree below $m$ whose coefficients have gcd one in $K[X]$,
so every representation has the form
$$
 E=C+HP_Z,\qquad 0\ne H\in K[X].
$$
Indeed, $E(X,\alpha)/E'(X,\alpha)$ for two representations is
fixed by Frobenius on the finite constants fixing $K(X)$, so belongs
to $K(X)$. Taking remainders modulo $C$ gives proportional nonzero
polynomials $E-C,E'-C$ over $K(X)$. Clearing denominators and
dividing out the coefficient gcd gives the required primitive
representative. Its coefficients generate the unit ideal, so every
multiplier is polynomial. It determines the unordered tuple by
factorization in $Y$. We have $\deg H\le mD$, and $H$ has no grid
zero since $C$ cannot split over $K$.

At site $x$ let $y$ be the received symbol minus $b(x)$. If a member
hits then $P_Z(x,y)\ne0$ since $C(y)\ne0$. Thus any two representations
both occupied at this site have the same multiplier value at $x$.
Their entire multisets of values coincide by the displayed identity,
including the actual hit multiplicity $r_x$. Holding $y$ constant,
$E(X,y)$ and $E'(X,y)$ vanish to order at least $r_x$. Hence for
different unordered representations
$$
 \operatorname{ord}_x(H-H')\ge r_x .
$$
Fix exactly $A$ selected hits per message. Let $j_x,j'_x$ count
selected hits with repetitions. Since $\sqrt{j_xj'_x}\le r_x$ at
common occupied sites and the gcd has no grid zeros,
$$
 W=\sum_x\sqrt{j_xj'_x}\le
 \max(\deg H,\deg H')-\deg\gcd(H,H').                         \tag{1}
$$
For identical unordered representations $W=mA$.

## Cubic lower estimate from the grid

Draw three independent uniform retained messages, then an independent
tuple from the same conditional distribution given $Z$. For selection
frequencies $h_x$, the unconditional law of $j_x$ is binomial with
parameters $3,h_x$. Conditional independence and Jensen give
$$
 \mathbb EW=\sum_x\mathbb E\big[\mathbb E(\sqrt{j_x}\mid Z)^2\big]
 \ge\sum_x F(h_x),\quad
 F(t)=\left(\sum_{i=1}^3 c_i\binom3i t^i(1-t)^{3-i}\right)^2 ,
$$
using $(c_1,c_2,c_3)=(1,1.41421356,1.73205080)$ with $c_i\le\sqrt i$.
Put $a=A/n$. The tangent $\ell$ to $F$ at $\min(a,0.409)$ lies below
$F$ throughout $[0,1]$ by the polynomial check below. Thus
$\mathbb EW\ge L=n\ell(a)$ since $\sum_x h_x=A$.

The trace coefficient $Q=[Y^2] (E-C)$ vanishes identically with
probability at most $1/N$ by fixing two members. Vanishing is a
property of $Z$ since $Q=H[Y^2]P_Z$. Otherwise $\deg H\le D$.
The probability of identical unordered tuples is at most $6\rho_3$.
Indeed a label with $r$ ordered tuples has mass $r/N^3$ and conditional
match probability at most $6/r$. By (1),
$$
 \rho_3\ge \frac16\left(\frac{L-D}{3A-D}-\frac1N\right).        \tag{2}
$$

## Trading shared finite roots against degree loss at infinity

Let $f,g$ be independent uniform messages and define
$$
 \delta=\mathbb E[D-\deg(f-g)],\qquad R=D-A^2/n+(A+D)/N,
$$
using degree zero for the zero polynomial in this section.
For a finite geometric point $z$ and level $j\ge1$ put
$$
 p_i=\Pr(\operatorname{ord}_z(u_f-\alpha^{p^i})\ge j),\qquad
 x=p_0+p_1+p_2\le1 .
$$
Summing over points and levels gives
$$
 \sum_{z,j} x^2\le3\sum_{z,j,i}p_i^2\le3(R-\delta).             \tag{3}
$$
In fact the sum of squares of the individual probabilities counts
expected common roots at the same anchor with multiplicities.
For $f\ne g$ these use roots of $f-g$ off the grid, with no
duplication across anchors. The intersection of selected sets uses
additional roots on the grid. Its unconditional expected size is
$\sum h_x^2\ge A^2/n$, including $A/N$ on the diagonal. For $f=g$
the three anchor fibres together contribute at most $3D$. This gives
(3) with the stated diagonal correction.

At $z$ the order of $H$ is the minimum of the three orders of
$E(X,\alpha^{p^i})$. Indeed evaluation at the three distinct roots
of $C$ is an invertible constant Vandermonde transformation on the
coefficients of $E-C$, and $P_Z$ is primitive. Each factor can
supply positive order at only one anchor, so the event that all
three orders are at least $j$ has probability
$u=6p_0p_1p_2\le 2x^3/9$. By conditional independence and Jensen
the probability that both multipliers reach this level is at least
$u^2$. Therefore the expected contribution to $\deg H-\deg\gcd(H,H')$
is at most
$$
 u(1-u)\le(2x^3/9)(1-2x^3/9)\le(14/81)x^2 .
$$
The last inequality uses monotonicity of $x(1-2x^3/9)$ on $[0,1]$.
Summing gives at most $\kappa(R-\delta)$ for $\kappa=14/27$.

To handle the maximum in (1), put $Y=D-\deg Q\in[0,D]$,
including $Y=D$ when $Q=0$. Then $\mathbb EY\le\delta$.
For each $j=1,\ldots,D$ let $\pi$ be the distribution of the top
$j$ coefficients of $u_f$ starting at degree $D$. The event $Y\ge j$
requires the sum of three independent such vectors to vanish,
since the constant in $Q$ affects none of these coefficients.
Fixing the third vector gives probability at most $\sum \pi^2$ by
Cauchy–Schwarz applied to the two reflected distributions. This is
exactly the probability that $D-\deg(f-g)\ge j$. Sum the tails.

Off the trace exception, $|\deg H-\deg H'|=|Y-Y'|$. At the exception
both $Y$ values are $D$. For each tail probability $t=\Pr(Y\ge j)$,
conditional resampling gives $\Pr(Y\ge j,Y'<j)\le t(1-t)$.
Thus
$$
 \tfrac12\mathbb E|Y-Y'|\le\sum_{j=1}^D t_j(1-t_j)
 \le\kappa\delta+(1-\kappa)^2 D/4
$$
by completing the square. The $\delta$ costs cancel. In (1) use
the average of the two degrees plus half the absolute difference.
The average less the gcd is nonnegative even on exceptions, where
we can separately charge $3A$. This proves
$$
 \rho_3\ge
 \frac{L-\kappa R-(1-\kappa)^2 D/4-3A/N}{18A}.                  \tag{4}
$$
The table uses (2) at half rate and (4) elsewhere. No squarefree
condition on any fibre is required.

## A discrete inequality for quadratic products at half rate

Now $m=2$, $a=A/n$ and $d=D/n$. We show for any $N>0$ that
$$
                       \rho_2\ge 0.25699-20/N .                \tag{5}
$$
Sample two independent uniform messages. Discard the diagonal and
the identity product, with total probability at most $2/N$ since
the first message determines its inverse partner if one exists.
For $Z\ne1$ the linear coefficient of $E-C$ is nonzero, since
otherwise the two conjugate evaluations are equal. Thus (1) has
right side at most $D$.

Condition on a surviving label. Its $r$ unordered distinct-member
representations are equiprobable. Use the
[fixed-product bound](shared-product-packets.md) in the weaker form
$r\le15$. For completeness, take the vector of square roots of the
selected hit counts of each pair. It has squared norm $2A$ and
coordinate sum at least $2A-(2-\sqrt2)D$, since two different
messages share at most $D$ hits. Distinct vectors have inner product
at most $D$ by (1), with the same bound for distinct representations
even before deducing the vectors differ. For sixteen representations
Cauchy–Schwarz on their sum would give
$16(2a-(2-\sqrt2)d)^2\le2a+15d$, which fails.

At one site with selection frequency $h$ let $x,y$ be the fractions
of these $r$ representations selecting exactly one and exactly two
hits respectively. Set $t=r(x+y)$ and $u=2$ if $y>0$, $u=1$ otherwise.
All $t$ occupied representations have actual multiplicity at least
$u$ by the common multiset observation. Consequently for this label,
averaging over the grid,
$$
 \overline{x+2y}=2a,\qquad
 \overline{u t(t-1)/r^2}\le d(1-1/r).
$$
The latter sums the order bound over ordered pairs of different
representations, using actual multiplicity at each shared site.

Use the following rational inequality with coefficients
$\lambda_r,\beta_r$ given in order in the verifier's arrays
\(\mathrm{lam},\mathrm{beta}\), divided by $10^6$, with $\beta_r\ge0$.
$$
\begin{aligned}
 \frac1r+\beta_r\left(\frac{ut(t-1)}{r^2}-d(1-1/r)\right)
 &\ge 0.513980+4.076265(h-a)+\lambda_r(x+2y-2a)\\
 &\quad +(1.770240+2.505311h)(x-2h(1-h))\\
 &\quad +(2.236011+3.737757h)(y-h^2).
\end{aligned}                                                   \tag{6}
$$
For fixed $r=1,\ldots,15$ and $t=0,\ldots,r$ the verifier checks
the endpoints $(x,y)=(t/r,0),(0,t/r)$ with $u=1,2$ respectively.
The right side is affine in $(x,y)$ and the actual left side at a
mixed point dominates the interpolated left side. This proves (6)
for every possible site pattern.

Average over the grid and sum against the original surviving masses
$2r/N^2$. The left side contributes at most $2\rho_2$ and the
$\lambda_r$ term sums to zero. On the full sample space the other
terms on the right average to $0.513980$, using the individual
indicators of one and two selected hits in place of their conditional
means $x,y$. Their site probabilities are $2h(1-h)$ and $h^2$,
and the mean of $h$ is $a$. The absolute value of the right side
without the $\lambda_r$ term is below 20, so the discarded mass costs
at most $40/N$. This gives (5).

## Counting distinct roots of a multiplier

For either $m$ take two different unordered representations of a
fixed product. Put $R_*=H/H'$ and let $s(H)$ count distinct finite
geometric roots. If $R_*$ is constant it differs from one and there
are no common occupied sites. Otherwise its degree is at most
$mD<p$, so its logarithmic differential is nonzero. In fact at a
zero or pole of order $j$ the residue is the signed order, nonzero
in this characteristic. These are the only poles and they are
simple, including at infinity when applicable. At a common occupied
site $R_*-1$ has order at least $r_x$, giving a zero of order at
least $r_x-1$ in the differential. The total order of a nonzero
differential on the line is $-2$, since $dX$ has a double pole at
infinity. Thus
$$
 \sum_{\text{common occupied }x}(r_x-1)
 \le |\operatorname{Supp}\operatorname{div}(R_*)|-2
 \le s(H)+s(H')-1 .
$$

For quadratic anchors at half rate each representation has at least
$z=2A-n$ double hits. For a fixed label and $s(H)\le s$, $s\ge1$,
retain $z$ double hits per representation. Pair intersections have
size at most $2s-1$ by the preceding argument. Cauchy–Schwarz on
the sum of their indicators bounds the number of representations by
$\lfloor n(z-2s+1)/(z^2-n(2s-1))\rfloor$ when the denominator is
positive. This also applies to the identity label. For $s=1,147457$
and $294914$ the caps are respectively $42,84$ and $262133328$.

## Exact checks

The [verifier](../../../scripts/probes/anchor_triples.py) substitutes
$N\ge\lfloor P_{\rm BLS}/2^{128}\rfloor+1-\lfloor n/A\rfloor$
for over-budget lists. It checks (6) and the tangent remainder
after dividing out the squared tangent factor. It converts each
polynomial on each of 256 equal closed subintervals of $[0,1]$
to Bernstein form and checks every coefficient is nonnegative.
Explicitly, if the rescaled polynomial is $\sum_{i=0}^d a_i X^i$,
coefficient $j$ is $\sum_{i\le j}a_i\binom ji/\binom di$ by the
binomial theorem.

The script also checks that the contact order in (1) can be exact
locally at the BLS scalar prime. Write $T=X-1$, $c=7$, $e=(1-c)/2$,
$\lambda=-1/(2c)$ and $Q=(c+1)/2+\lambda T^2$. Then
$(e+T+\lambda T^2)(e-T+\lambda T^2)=Q^2-c$.
Adding $Q$ to each factor gives one pair. Adding $Q$ to the factors
$e,(Q^2-c)/e$ gives another. Both have $UV+c=Q(U+V)$ for pair
members $U,V$, so $E-(Y^2-c)=(U+V)(Q-Y)$. They hit one twice at
$T=0$ and the multiplier difference has order two. For $Y^3-c$
take all three cube-root-of-unity multiples of $T$, then of $2T$.
Both triples hit zero three times and the multiplier difference has
order three. The script verifies both anchor polynomials are
irreducible. These examples test local orders only.

~~~sh
python3 -B scripts/probes/anchor_triples.py
~~~
