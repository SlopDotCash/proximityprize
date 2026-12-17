# How many four-site traces can approach the Hasse endpoints?

Let $p$ be an odd prime and $\chi$ its quadratic character, with $\chi(0)=0$.
For arbitrary nonempty $A,B\subseteq\mathbb F_p$ of sizes $m,n$ and real
weights $|w_a|,|v_b|\le1$, write
$$
  \Delta=\left|\frac1{mn}\sum_{a\in A,b\in B}w_av_b\chi(a-b)\right|.
$$
There is an absolute $c>0$ such that for every fixed $\epsilon>0$,
for all sufficiently large primes and $p^{7/20+\epsilon}\le m\le\sqrt p$,
$$
   n\Delta^4\le \sqrt p\left(2-c\left(\frac{m^2}{p\log p}\right)^{2/3}\right).
                                                               \tag{1}
$$
The sets may overlap. The two sides may also be exchanged.

For instance take $m\sim\sqrt p/5$ and $n=\lfloor2\sqrt p\rfloor$.
Their product is below $p/2$, where the
[signed determinant bound](paley-signed-square-root.md#finite-row-estimate)
can allow full bias. Here $\Delta\le1-\Omega((\log p)^{-2/3})$.
This excludes, among other things, a rectangular table of quadratic
characters factoring into two sign vectors at these sizes.

The [consecutive moments](paley-consecutive-moments.md) use a common
test vector. Here we ask a different question about the fourth moment
itself. Hasse bounds every complete four-site trace separately. To
approach this bound on average, most four-subsets must correspond to
elliptic curves very near one of the two extremes. We count the
available parameters and bound how often the set can use them.

[Counting projectivities directly](paley-rich-projectivities.md)
removes the logarithm from (1) by a separate incidence argument.

## Counting extreme parameters

For $\lambda\ne0,1$ let $L(\lambda)=\sum_t\chi(t(t-1)(t-\lambda))$.
For $0<\tau\le1/2$ set
$$
 H_\tau=\{\lambda\ne0,1:|L(\lambda)|\ge(2-\tau)\sqrt p\}.
$$
Then
$$
                  |H_\tau|\ll p\tau^{3/2}+\sqrt p.                 \tag{2}
$$
Here is the uniformity argument. For $p>3$ take all nonsingular
short Weierstrass equations $y^2=x^3+ax+b$ and put
$X_{a,b}=(p+1-\#E_{a,b}(\mathbb F_p))/(2\sqrt p)$. For even $j>0$
[Murty and Prabhu, equation (11)](https://arxiv.org/pdf/1906.03534#page=6)
give $|\sum_{a,b}^* U_j(X_{a,b})|\ll j p^{3/2}$ for the Chebyshev
polynomials of the second kind. The sum is over the nonsingular models.
The dependence on $j$ matters when $\tau$ shrinks with $p$.

Expand $x^{2R}=\sum_{j=0}^R b_j U_{2j}(x)$ with
$$
 b_j=4^{-R}\left[\binom{2R}{R-j}-\binom{2R}{R-j-1}\right].
$$
This follows by substituting $2x=z+z^{-1}$ and using
$U_{2j}(x)=\sum_{i=-j}^j z^{2i}$. All coefficients are nonnegative,
$\sum(2j+1)b_j=1$ by evaluation at one, and
$b_0=4^{-R}\binom{2R}R/(R+1)\ll R^{-3/2}$. Consequently
$$
           \sum_{a,b}^* X_{a,b}^{2R}\ll p^2 R^{-3/2}+p^{3/2}.
$$
With $R=\lceil1/\tau\rceil$, each model with $|X|\ge1-\tau/2$
contributes at least an absolute positive constant. Each Legendre curve
can be put in short form by translation. Scaling that model by
$(a,b)\mapsto(u^4a,u^6b)$ gives at least $(p-1)/6$ models with the
same trace, since $a,b$ cannot both vanish. Each model can occur for
at most six parameters because
$$
    j(\lambda)=256(1-\lambda+\lambda^2)^3/(\lambda^2(1-\lambda)^2)
$$
has degree six. This proves (2).

## Normalization with its sign

For ordered distinct $a,b,c,d\in A$ write
$Q=\sum_t\chi((t-a)(t-b)(t-c)(t-d))$.
Set $x=1/(a-d)$, $y=1/(b-d)$, $z=1/(c-d)$, $s=y-x$ and
$\lambda=(z-x)/s$. Inverting at $d$ gives
$$
  Q+1=\sum_u\chi((1+(d-a)u)(1+(d-b)u)(1+(d-c)u)).
$$
Indeed for $t\ne d$, $u=1/(t-d)$ removes a fourth power, and $u=0$
supplies one. Substituting $u=x+sv$ gives
$$
           Q+1=\chi((d-a)(d-b)(d-c)s^3)L(\lambda).                 \tag{3}
$$
This also explains why considering both endpoints simultaneously
handles any choice of vertex signs.

For each fixed $d$ let $r_d(\lambda)$ be the number of ordered distinct
triples $x,y,z$ of the inverted set $(A\setminus\{d\}-d)^{-1}$
with this parameter, where inversion and translation act elementwise.
The [affine ratio estimate](paley-ratio-dispersion.md#uniform-dispersion-on-triple-ratios),
from [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2), gives
$\sum_\lambda r_d(\lambda)^2\ll m^4\log p$. Indeed each collision
matches two triples by an affine bijection, hence counts three
points of the Cartesian square on one line. The rich-line count
$O(m^4/(j-2)^3)$ for occupancy at least $j\ge3$ gives the logarithm.

By Cauchy–Schwarz and (2), the fraction of the $(m-1)_3$ triples
whose parameter belongs to $H_\tau$ is at most
$$
    O\left(\frac{\sqrt{p\log p}}m\tau^{3/4}
             +\frac{p^{1/4}\sqrt{\log p}}m\right).
$$
Here $(m)_j=m(m-1)\cdots(m-j+1)$. Take
$\tau=c_0(m^2/(p\log p))^{2/3}$ for a sufficiently small absolute $c_0$.
Already when $m/(p^{1/4}\sqrt{\log p})\to\infty$ this fraction is at
most half for all large $p$, uniformly in the pin $d$. By Hasse and (3),
$$
   \sum_{a,b,c,d\in A\ \mathrm{distinct}} |Q+1|
        \le(m)_4(2-\tau/2)\sqrt p .                                 \tag{4}
$$

## Repeated labels and the size threshold

Put $f(t)=m^{-1}\sum_{a\in A}w_a\chi(a-t)$. In $m^4\sum_t f(t)^4$,
the distinct terms cost at most the right side of (4) plus $(m)_4$.
A twice-repeated label and two singletons cost at most two per tuple,
by the complete two-point sum $-1$ and removal of one term.
A triple and a singleton cost one. The all-even patterns cost at most
$p$ each, with $3m^2-2m$ tuples. Thus by Hölder
$$
 n\Delta^4\le\sum_{t\in B} f(t)^4\le\sum_t f(t)^4
      \le(2-\tau/2)\sqrt p+O(1+p/m^2).
$$
The ratio of $p/m^2$ to $\tau\sqrt p$ is
$O(p^{7/6}(\log p)^{2/3}/m^{10/3})$, which tends to zero in (1).
In fact the same conclusion holds if
$m/(p^{7/20}(\log p)^{1/5})\to\infty$ and $m\le\sqrt p$.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTraceEndpoints.lean)
checks inversion and normalization for a multiplicative function with
the stated quadratic rules, the absolute sign, the finite transfer of
a nonnegative expansion to a tail bound, and the collision and deficit
inequalities. The trace formula, incidence estimate and asymptotic argument
are written mathematics. The [exact probe](../../../scripts/probes/probe_paley_trace_endpoints.py)
checks 29,664 orientations, 868 admissible cutoffs and 4,704 signings
over 17 primes, as well as the even-power expansions.

For $n=o(\sqrt p)$ the right side of (1) still permits $\Delta=1$.
Even at $m$ proportional to $\sqrt p$, the collision estimate allows
most parameters to lie in a set of size of order $p/\log p$. Reaching
the balanced sparse range requires control of the signs in (3) or a
different mechanism for cancellation.
