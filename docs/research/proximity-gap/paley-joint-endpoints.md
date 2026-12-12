# Four simultaneous Legendre traces at a fifth point

There is a stronger single-prime estimate than the
[five-site incidence bound](paley-five-site-gap.md) when the smaller
set is substantially below $\sqrt p$. Keep the same notation $m,n,\Delta$,
$m\le\sqrt p$, and put
$$
 J=\frac{m^4}{\log(2m)},\qquad
 T=\min\left\{(J/p^2)^{2/15},(J/p^{3/2})^{2/3}\right\}.
$$
For an absolute $c>0$, as $p$ tends to infinity through primes,
$$
   n\Delta^4\le (2-cT)\sqrt p
   \qquad\text{if}\qquad
   \frac{m}{p^{9/28}(\log p)^{1/7}}\longrightarrow\infty.                 \tag{1}
$$
The earlier exponents were $7/20$ from
[rich projectivities](paley-rich-projectivities.md) and $77/228$
from incidence counting at five sites. Those proofs still give useful
estimates, in particular the former has no logarithmic loss at
$m\asymp\sqrt p$. Equation (1) is a written argument using the
rich-projectivity bound and classical finite-field cohomology.
It does not rely on any December arithmetic manuscript.
It still permits $\Delta=1$ for $n=o(\sqrt p)$.

## Uniformity in the fourth point

Fix $x\in\mathbb F_p\setminus\{0,1\}$ and vary $y$ on
$U=\mathbb P^1\setminus\{0,1,x,\infty\}$. For the five points
$(\infty,0,1,x,y)$ the four cross-ratios involving $y$ are,
up to changes of ordering,
$$
 y,\qquad y/x,\qquad (y-1)/(x-1),\qquad x(y-1)/((x-1)y).
$$
Write $f_i$ for these four fractional linear maps. For $0<\tau\le1/2$
let $H_\tau$ be the set of extreme Legendre parameters of the
[trace endpoint argument](paley-trace-endpoints.md#counting-extreme-parameters).
The definition uses **absolute** trace, invariant under reordering by
the projective transformation rule. Uniformly in $x$,
$$
   \#\{y\in U(\mathbb F_p):f_i(y)\in H_\tau\text{ for all }i\}
                 \ll p\tau^6+\sqrt p .                                  \tag{2}
$$

Here is the proof with rank dependence. Take the rank-two Legendre
sheaf in odd characteristic with an auxiliary prime different from
$p$. Its geometric monodromy is $\mathrm{SL}_2$, it is pure of weight
one, and at $0,1,\infty$ its inertia is tame and projectively a
nontrivial unipotent block. See
[Katz, Sato–Tate theorems for finite-field Mellin transforms, §15](https://web.math.princeton.edu/~nmk/mellin186.pdf#page=52),
including the quadratic twist there. Equivalently at infinity change
$\lambda$ to $1/\lambda$ and scale the Legendre coordinate, which
introduces a quadratic twist.

The singular triples of the four pullbacks are all different. Each
is the complement of one of the four punctures in their union.
The connected geometric monodromy of their direct sum is
$\mathrm{SL}_2^4$. Indeed each projection is full since further
removing a point preserves geometric monodromy. A subdirect Lie
algebra of copies of the simple Lie algebra $\mathfrak{sl}_2$ is a
sum of diagonals. This follows by adding one factor at a time. The
kernel over the preceding factors is an ideal of the new simple
factor, and if zero the new factor is a simple quotient of the
previous sum. Any diagonal identification is impossible since an
inertia element at a puncture singular for just one member of the
pair acts trivially on the other, and a positive power in the
identity component still acts nontrivially. This is the
[independence argument of Goursat type](https://arxiv.org/pdf/1405.2293).

Let $X_i(y)$ denote minus the complete character sum for $f_i(y)$,
divided by $2\sqrt p$. For nonnegative $j_i$ not all zero,
$$
 \left|\sum_{y\in U(\mathbb F_p)}\prod_i U_{2j_i}(X_i(y))\right|
                 \le 2\sqrt p\prod_i(2j_i+1).                           \tag{3}
$$
Indeed tensor the symmetric powers $2j_i$ of the respective pullbacks,
each twisted by $j_i$ to weight zero. The resulting rank $R=\prod_i(2j_i+1)$
sheaf is tame at all four punctures. There are no geometric coinvariants
by the product monodromy and irreducibility of each symmetric power.
So compactly supported cohomology in degrees two and zero vanishes,
the latter by affineness and lissity. The Euler characteristic is
$(2-4)R$ by Grothendieck–Ogg–Shafarevich, giving dimension $2R$
in degree one. The trace formula and Deligne's weight bound give (3).
See [Fouvry, Kowalski and Michel, proof of Proposition 1.1](https://arxiv.org/pdf/1405.2293#page=28)
for the trace-formula method. We used the exact tame Euler characteristic
here to keep constants independent of the powers.

Take $s=\lceil1/\tau\rceil$. In the expansion
$z^{2s}=\sum_{j=0}^s b_j U_{2j}(z)$, the endpoint argument gives
$b_j\ge0$, $\sum_j b_j(2j+1)=1$ and $b_0\ll s^{-3/2}$. Expanding
$\prod_i X_i(y)^{2s}$ and summing, the constant term costs at most
$p b_0^4$. The remaining terms together cost at most $2\sqrt p$ by
(3). Each point counted by (2) contributes at least
$(1-\tau/2)^{8s}$, bounded below by a positive absolute constant.
This proves (2).

## From labels to signed discrepancy

If at least $9/10$ of distinct ordered quadruples from the set of
size $m$ have parameter in $H_\tau$, at least half of distinct ordered
five-tuples have **all five** parameters in $H_\tau$. The fifth
falling moment in the [five-site argument](paley-five-site-gap.md)
forces $\gg J$ distinct normalized pairs $(x,y)$ from these tuples.
The first parameter is $x$. Combining the one-point bound and (2) gives
$$
 J\ll(p\tau^{3/2}+\sqrt p)(p\tau^6+\sqrt p)
   \ll p^2\tau^{15/2}+p^{3/2}\tau^{3/2}+p .
$$
But $J/p\to\infty$ in the stated range. Take $\tau=c_0 T$ for a
sufficiently small absolute $c_0>0$ to get a contradiction.

At least a tenth of distinct quadruples therefore save $\tau\sqrt p$
against the Hasse bound. The
[repeated-label calculation](paley-trace-endpoints.md#repeated-labels-and-the-size-threshold)
gives $n\Delta^4\le(2-\tau/10)\sqrt p+O(1+p/m^2)$. Dividing the
error by $T\sqrt p$ costs at most a constant times the larger of
$$
   p^{23/30}(\log(2m))^{2/15}m^{-38/15},\qquad
   p^{3/2}(\log(2m))^{2/3}m^{-14/3}.
$$
These tend to zero above $p^{23/76}(\log p)^{1/19}$ and
$p^{9/28}(\log p)^{1/7}$ respectively with diverging ratios.
This proves (1).

The [integer probe](../../../scripts/probes/probe_paley_joint_endpoints.py)
checks the four normalizations, the symmetric-power expansion, small
instances of (3) and the threshold arithmetic. These finite checks
give no proof of the cohomological input.
