# Iterating the relative-map estimate on two distributions

Let $p$ be an odd prime, $|A|=m$, $|B|=n$, and $|A+A|\le Km$. Fix $K,\beta,\epsilon>0$, with $m,n\ge p^\beta$. For an arbitrary partner $B$, the [normalized Paley operator norm](paley-affine-amplification.md) is $O_{K,\beta,\epsilon}(p^{-\delta})$ for some $\delta>0$ if
$$
             \max\left\{\frac{m^{12}n^{13}}{p^{31/4}},
                        \frac{m^{19}n^{13}}{p^{19/2}}\right\}\ge p^\epsilon .
                                                                         \tag{1}
$$
In particular, either $mn\ge p^{8/13+\epsilon}$ or $\min(m,n)\ge p^{19/64+\epsilon}$ suffices. To see the product statement, factor $(mn)^{13}/p^8$ from the maximum. The remaining factors are $p^{1/4}/m$ and $(m/p^{1/4})^6$.

This written result improves the [single relative-map argument](paley-affine-energy.md). The proof uses the same external inputs, including [Lewko's prime-field incidence bound](https://arxiv.org/pdf/2609.27023#page=2) and the [Green–Ruzsa structure theorem](https://arxiv.org/pdf/math/0505198#page=2). It is uniform in the prime. The [large-library theorem](paley-large-libraries.md) allows much smaller sets from prescribed lists outside exceptional primes. Its exceptional set and its restriction to prescribed sets do not supply the argument here.

## Why two distributions?

Near saturation in the affine collision count requires many intercepts for each contributing slope. All those intercepts give coincidences between a source difference and its dilation. Hence the very same slopes have high overlap on a second distribution formed by smoothing the partner by the source. A small overlap on either distribution now gives a saving. Passing to relative maps twice captures both constraints, provided even the nonuniform law of relative maps stays sufficiently spread over intercepts at every slope.

Throughout, $\lesssim$ allows constants depending on fixed parameters and fixed powers of $\log p$. Write $r_S(g)=|S\cap gS|$ for an affine map $g$ with nonzero slope. The symbols for convolutions below use counting measure.

## A weighted estimate for two iterations

Let $0\le F\le1$ on the prime field, $\sum F\ll N\ll\sqrt p$, and
$$
                   R(g)=\sum_x F(x) F(gx).
$$
Let $\pi$ be uniform on a family of $s$ slopes with exactly $v$ intercepts each. Suppose $v\gtrsim\sqrt s$, $v\lesssim\sqrt p$, $sv\lesssim p$. If $\sum_g\pi(g)R(g)\gg N\rho$, then
$$
   s^{1+j/2}v\,\rho^{3\cdot2^j}\lesssim N\quad(j=1,2)                 \tag{2}
$$
whenever $N\rho^{2^j}$ is polynomially large for the indicated $j$.

First, $\sum_{R(g)\ge2}R(g)^3\lesssim N^4$. One can write $F$ as the expectation of indicators on sets of size at most $\lceil\sum F\rceil$. Indeed, the polytope in the unit cube cut by this integral upper bound on the coordinate sum has only integral vertices. Two fractional entries allow a perturbation of opposite signs, and a sole fractional entry leaves the upper constraint slack. Take independent copies for the two factors of $R$, use Jensen on $(u-1)_+^3$, and apply [the rectangular third moment](paley-affine-energy.md#two-places-to-retain-multiplicities). On $u\ge2$ the cube is at most eight times this truncated cube.

Write $D\lambda(f)=\sum_g\lambda(g)\lambda(gf)$ for a nonnegative law, possibly of mass below one. Cauchy against $F$ gives
$$
      \langle\lambda,R\rangle^2\ll N\langle D\lambda,R\rangle.
$$
In fact the second pairing is the squared Euclidean norm of $\sum_g\lambda(g)F(g^{-1}\cdot)$. Whenever $\langle\lambda,R\rangle\gtrsim N\theta$ is polynomially large, removing the $R<2$ terms and using [the weighted cubic inequality](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAffineEnergy.lean) gives
$$
                          \|\lambda\|_2^2\gtrsim\theta^3/N.            \tag{3}
$$

We need one extension of [the intercept energy bound (5)](paley-affine-energy.md#energy-of-rich-maps-on-the-remaining-columns). For $s'$ slopes and comparable counts $v'$ per slope, without a size restriction on $v'$, the uniform law $\lambda_0$ satisfies
$$
      \|D\lambda_0\|_2^2\lesssim
         \frac1{s'v'}\left(\frac1{v'}+\frac1{\sqrt{s'}}+\frac{v'}p\right).
                                                                         \tag{4}
$$
In that proof the sum of squared line counts for at most $s'$ slopes in a grid of two intercept sets of sizes $O(v')$ is now
$O(s'v'^2+s'v'^4/p)+O(\sqrt{s'}v'^3\log p)$.
Use the first moment up to richness $C(1+v'^2/p)$ and Cauchy with the truncated third moment above it. At such richness $b$ the incidence bound still gives $O(v'^4/b^3+v'^2/b)$ lines. The same two applications of Cauchy prove (4). In particular,
$$
                         \|D\pi\|_2^2\lesssim 1/(s^{3/2}v),
$$
since $v\sqrt s\lesssim p$. This proves (2) for $j=1$ by (3).

For $j=2$ put $\nu=D\pi$. Each slope of $\nu$ has mass at most $1/s$. Each intercept has mass at most $1/v$ times its slope mass. Indeed $\nu$ mixes left translates of $\pi$, and left multiplication permutes slopes and the intercepts within each slope. [Lean proves these bounds for arbitrary mixtures of these permutations](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRelativeWeights.lean).

Split the nonzero weights of $\nu$ into dyadic levels and then group the slopes in each level by their number of intercepts. There are $O(\log^2 p)$ pieces because weights are integer multiples of $(sv)^{-2}$. Retain a piece $\lambda$ satisfying $\langle\lambda,R\rangle\gtrsim N\rho^2$, with mass $w$, $s'$ slopes and comparable intercept counts $v'$ per slope. The slope bound yields $s'\ge ws$. Summing the conditional bound over the retained entries gives $w\le 2v'/v$ even if some retained slopes lost most of their mass.

By pointwise comparison with $O(w)$ times the uniform law on this piece and (4),
$$
 \|D\lambda\|_2^2
   \lesssim w^2\|\nu\|_2^2\left(\frac1{v'}+\frac1{\sqrt{s'}}\right)
        +\frac{w^4}{s'p}
   \lesssim \frac1{s^2v}.
$$
For the first inequality use $w^2/(s'v')\ll\|\nu\|_2^2$. For the second use $sv\lesssim p$ and $0<w\le1$. Cauchy gives $\langle D\lambda,R\rangle\gtrsim N\rho^4$, so (3) proves the second assertion.

## Two families with the same slopes

Follow the [affine energy reduction](paley-affine-energy.md#two-places-to-retain-multiplicities), including the reductions to a progression $P$ of rank $R$, $m=|P|$, $m,n\le\sqrt p$, with a fixed positive margin in (1). Use the same $X=P+P-P$, contracted steps $D$, cutoff $H=n/T$ and remaining columns $B'$. Assume $1\le T$, $mT\le\sqrt p$, $H\ge T^{1/3}$. We show
$$
                       \Gamma_*\lesssim m^2 n^3 T^{-7/9}.             \tag{5}
$$
The [earlier bound](paley-affine-energy.md#energy-of-rich-maps-on-the-remaining-columns) had exponent $5/7$.

Group the contributing maps by dyadic values of the maximum overlap $M_X(c)\asymp m/q$, the partner overlap $r_{B'}(c,t)\asymp n\tau$ and the number of such intercepts per slope in $[v,2v)$. Here $q\ge1$ up to absolute rank constants and $0<\tau\le1$. Let $s$ be the number of slopes. Select exactly $v$ intercepts per slope for the lower bounds below. Both $r_X(c,t)$ and $d_c=|D\cap cD|$ are at most $M_X(c)$ since $D$ lies in a translate of $X$. Thus this level's contribution to $\Gamma_*/(m^2 n^2 H)$ is
$$
       O(b),\qquad b=\frac{s v\tau^2}{q^2H}
                 =g\alpha\tau,\qquad
       g=s/q,\qquad \alpha=\frac{v\tau}{Hq}.
$$

The slope estimate on $D/D$ gives $s\lesssim q^2$. The third moment gives $sv\lesssim n\tau^{-3}$. Each selected map has overlap $\gg m/q$ in $Y=X+X-X$. Indeed take one witness in $X$ at the specified intercept and add differences from a fixed witness at the maximizing intercept to the other witnesses there. Thus $\sum_t r_Y(c,t)r_{B'}(c,t)\ll_R mnH$ implies $\alpha\ll_R1$. In particular
$$
                   b\lesssim q\alpha\tau,\qquad
                   b\lesssim T/(q^2\tau).                            \tag{6}
$$

If $v<\sqrt s$, the definition also gives $b\lesssim q\tau^2/H$. Combining its square with the second bound of (6) gives $b^3\lesssim T/H^2\le T^{1/3}$, which suffices. Otherwise take $v\ge\sqrt s$. We may assume $b\ge T^{2/9}$, since our goal is the reverse inequality up to logarithms. From $b^3\lesssim T\alpha^2\tau$ and (6),
$$
          \alpha,\tau\gtrsim T^{-1/3},\qquad q\lesssim T^{5/9}.        \tag{7}
$$

Apply (2) first to the selected family with $F=1_{B'}$, $N=n$, $\rho=\tau$. We have $v\lesssim Hq/\tau\lesssim n$ and $sv\lesssim nT\le p$.

For the second application let $Z=Y+X$, $N=mT$ and
$$
         F(u)=\frac{\#\{(b_1,z)\in B'\times Z:b_1-z=u\}}{C_R H}.
$$
Every fixed enlargement is covered by boundedly many translates of $X$, so $0\le F\le1$ with an appropriate constant $C_R$, and $\sum F\ll_R mT$. This use of a bounded density avoids needing a cover of the remaining columns.

For each selected slope, there are $\gg v mn\tau/q$ witnesses of $b_1-cb_2=y_1-cy_2$ from $B'$ and $Y$. For each $t=cx_2-x_1$ with $x_1,x_2\in X$ fix one representation. The witnesses give
$$
 b_1-(y_1+x_1)=c(b_2-(y_2+x_2))+t.
$$
For fixed $t$ the representation tuples are distinct and are counted in $R(c,t)$ with weight $(C_R H)^{-2}$. Hence $R(c,t)\gg_R mT\alpha$. There are at least $|X|^2/M_X(c)\gg_R m q$ choices of $t$. Take a common number $v'\asymp_R m q$ at each slope. Then $v'\gtrsim\sqrt s$, $v'\lesssim mT\le\sqrt p$ and $sv'\lesssim mT^{5/3}\le p$. This proves the hypotheses on the second family, with $\rho=\alpha$ up to a constant.

For $j=1$, the richness requirements follow from (7) and $N\ge T$ with $N$ polynomial in each application, so $N\rho^2\gtrsim N^{1/3}$. Writing $d=3\cdot2^j$, the two inequalities in (2) yield
$$
 s^{1+j/2}q\alpha\tau^{d-1}\lesssim T,\qquad
 s^{1+j/2}q\alpha^d\lesssim T.
$$
Use weights $d/(2d-2)$ and $(d-2)/(2d-2)$ to obtain $s^{1+j/2}q(\alpha\tau)^{d/2}\lesssim T$. Since $s\lesssim q^2$ this gives
$$
                         g^{3+j}(\alpha\tau)^{d/2}\lesssim T.         \tag{8}
$$
For $j=1$ this says $gb^3\lesssim T$. Thus $g\lesssim T^{1/3}$ and $\alpha,\tau\gtrsim T^{-1/9}$ by the assumed lower bound on $b$. Now $N\rho^4\gtrsim N^{5/9}$, so (8) also holds for $j=2$. Multiplication gives $b^9\lesssim T^2$. Summing the levels and using $H=n/T$ proves (5).

## Optimizing the threshold

Write $x=\log_p m$, $y=\log_p n$ after the size reduction. In the [two norm estimates](paley-affine-energy.md#choosing-the-cutoff) replace $T^{5/14}$ by $T^{7/18}$ in the denominator of the remaining-column bound. The cell argument is unchanged. Balancing the remaining bound against the appropriate expression inside the power in the cell bound now gives the table below, before short-template and logarithmic factors.

| Range | $T$ | Common exponent |
|---|---|---|
| $x\le1/4$ | $(p^{1/4}\sqrt n/m)^{18/19}$ | $(31/4-12x-13y)/19$ |
| $x\ge1/4$ | $(\sqrt p/m)^{9/13}$ | $(19/2-19x-13y)/26$ |

Both choices give $1\le T\le\sqrt p/m$. Also $T\le n^{3/4}$. In the first range (1) implies $x\ge31/48-13y/12\ge1/4-7y/24$ since $y\le1/2$. In the second, $19(1/2-x)\le13y$. Thus $H\ge n^{1/4}\ge T^{1/3}$. The common exponent is strictly negative with a fixed margin. Choosing the short length exponent sufficiently small as in the earlier proof gives (1).

## Where this iteration stops

The inequalities alone permit the following balanced boundary data, expressed as powers of a large parameter $s$. These are scalar values, with no claim of realizing them by actual sets.
$$
 p=s^{64/6},\quad m=n=s^{19/6},\quad
 T=s^{3/2},\quad q=s^{1/2},\quad \alpha=\tau=s^{-1/12}.
$$
Each family then has $sv=N$ with its own $N$. In a further iteration the formal bound $s^{1+j/2}v\rho^{3\cdot2^j}\lesssim N$ would have left-to-right ratio $s^{j/2-2^j/4}$. This is one for $j=1,2$ and smaller thereafter. Repeating just that inequality cannot improve the exponent. Progress here would require additional restrictions on the selected slopes or a stronger cell estimate. Even (1) still needs a source with bounded doubling.

The [probe](../../../scripts/probes/probe_paley_relative_weights.py) checks the distributions, common-image identity, translated witnesses and exponent arithmetic. Lean covers the concentration inequalities. Neither the analytic estimate nor the unrestricted Paley conjecture is claimed as a Lean theorem.
