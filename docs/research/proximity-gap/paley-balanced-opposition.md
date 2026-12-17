# Weak Jacobi terms of both signs on nearly full restrictions

Take disjoint $N$-sets $A,C$ in an odd prime field with
$p^\beta\le N\le p^{1/4-\epsilon}$ for fixed $\beta,\epsilon>0$.
Let $\lambda=\min(\epsilon,1/32)$, $k=\lfloor N^{1-\lambda}\rfloor$,
$n=N-k$. There exist $n$-subsets on each side satisfying the following.
Write $Y=1-X$ for the [mixed ratio](paley-mixed-ratio-spectrum.md),
$m=p-1$, $c_\theta=J(\chi,\bar\theta)/m$ and
$b_\theta=c_\theta\mathbb E\theta(Y)$ on the subsets, using distinct
ordered sites within each side. Write $D_\theta$ for the operator norm
of the character matrix on the subsets divided by $n$. For both signs,
$$
 \sum_{D_\theta<n^{-1/400}}(\pm\operatorname{Re}b_\theta)_+
        \gg \sqrt p k^2/N^4.                                        \tag{1}
$$
Moreover $\gg p$ weak characters satisfy
$|\operatorname{Re}b_\theta|\gg k^2/(\sqrt p N^4)$, counting both signs
together. The net sum of all terms changes by $O(k/N)$ from the
original rectangle. Indeed this holds for every bounded array on
ordered quadruples or row-column pairs since the restriction
conditions on an event of probability $1-O(k/N)$.

## Uniform deletion cost

Apply the [six-site inequality](paley-six-site-spectrum.md) to all
characters with $D_\theta\ge n^{-1/400}$ on any disjoint $n$-sets.
If there are at least $m/n^{17/8}$ of them, the parameter $h$ there
is at most $n^{17/8}$. Each has $\mathbb E\theta(X)\ge n^{-4/400}/2$
for large $n$ by the fourth trace. Hence the twentieth power of
the mean absolute normalized character sum with unit coefficients
is at least $2^{-20}n^{-1/5}$. Its upper bound is
$$
 O(n^{-2}+n^{-1/2}\log(2p)+n^{15/4}/p)
 =O(n^{-1/4}\log(2p)),
$$
a contradiction since $n\gg p^\beta$. Thus all strong characters
together cost $O(\sqrt p/n^{17/8})=o(\sqrt p k^2/N^4)$ in absolute
mass since $2\lambda<1/8$. This uses prime-field incidence results.

## Balanced deletions

Choose $k$ disjoint ordered pairs on each side. Keep one endpoint
of each pair according to an independent uniform sign, keeping all
unpaired sites. There are $2k$ signs and exactly $n$ survivors per side.

Designate two pairs on each side. For each of the sixteen choices
of representatives take $Y$ and $Z=1-X^{-1}$ with pairs ordered by
index. We may arrange that at least half of the $\binom k2^2$
designations have all 32 values distinct. Indeed take independent
uniform injections of $2k$ slots on each side. For different choices,
expose the eight sites except one representative used only in the
first choice. Its prescribed cross-ratio determines that site, at
cost at most $1/(N-3)$. Within a choice the only coincidence requires
$X=-1$, at the same cost. Apply the union bound and average.

Let $L=(n(n-1))^2$. The real contribution is a multilinear polynomial
of degree at most four in the signs. Its coefficient at the product
of the four designated signs is
$$
 \operatorname{Re}U_\theta/(8L),\qquad
 U_\theta=c_\theta\sum_{i=1}^{32}\sigma_i\theta(y_i).
$$
Here the $y_i$ are the two values for each choice and $\sigma_i$
the product of its four endpoint signs. Indeed only quadruples
meeting all four pairs contribute. Four indicators supply $1/16$
and each orientation occurs twice among the four orderings.

For a good designation, orthogonality gives
$\sum|U_\theta|^2=32p/m+O(1/m)$ allowing the two exceptional
characters. Also $|\sum U_\theta^2|\le32^2\cdot2\sqrt p/m$ by the
[complete cubic calculation](paley-jacobi-opposition.md) applied at
each $y_i y_j$. Thus $\sum(\operatorname{Re}U_\theta)^2\ge8$ for
large primes. Individually $|U_\theta|\le32\sqrt p/m$.

Sum these real squares over good designations. Their total over
all characters is $\gg k^4$ and their maximum per character is
$O(k^4/p)$. Consequently $\gg p$ characters contribute $\gg k^4/p$
each. By orthogonality of sign monomials, for each of them
$$
 \mathbb E(\operatorname{Re}b_\theta)^2\gg k^4/(pL^2).
$$
Lower degree terms only increase the second moment.

Every real sign polynomial $F$ of degree at most $d$ satisfies
$\mathbb E F^4\le9^d(\mathbb E F^2)^2$. Indeed split $F=G+xH$
in its last sign and induct on the number of signs. For
$a=\mathbb E G^2,b=\mathbb E H^2$, the three terms after averaging
sum to at most $9^d(a^2+2ab+b^2/9)$ by Cauchy and the degree
bound $d-1$ for $H$. Constants are immediate. Cauchy on the event
$F^2\ge\mathbb E F^2/2$ gives probability at least $1/(4\cdot9^4)$
for $d=4$ and positive second moment. Averaging gives one choice of
signs attaining the claimed magnitudes on $\gg p$ characters.
The strong family has size $o(p)$.

The total absolute real mass is therefore $\gg\sqrt p k^2/N^4$.
This grows as a power since $\sqrt p/N^2\ge p^{2\epsilon}$ and
$N^{-2\lambda}\ge p^{-\epsilon/2}$. The signed sum has magnitude
at most one by Jacobi inversion. Splitting by sign and subtracting
the uniform strong cost proves (1).

## The net bias on a single preselected sparse family

Fix $0<\eta<1$ and $r=\lfloor n^{1-\eta}\rfloor$. There exists a
partition of the characters into $r$ inverse-stable bins of size
at most $2m/r$, independent of the rectangle. In every bin $B$,
uniformly on **all** disjoint $n$-rectangles and every cutoff $d$,
$$
 \left| r\sum_{\theta\in B,\ D_\theta<d} a_\theta
       -\sum_{D_\theta<d}a_\theta\right|\le n^{-\eta/4},             \tag{2}
$$
where $a_\theta$ can be $\operatorname{Re}b_\theta$ or either
of its positive and negative parts.

Indeed independently assign each inverse orbit to a uniform bin.
For a fixed test write $z_j$ for the retained sum in orbit $j$.
Then $|z_j|\le2\sqrt p/m$ and
$\sum z_j^2\le2\sum|b_\theta|^2\ll n^{-2}$ by Parseval and the
[four-site collision bound](paley-mixed-ratio-spectrum.md).
For the scaled bin estimate the variance is $O(r/n^2)$ and the
independent centered summands are bounded by $2r\sqrt p/m$.
At threshold $n^{-\eta/4}$ Bernstein's inequality has exponent
$\gg\min(n^{2-\eta/2}/r,\sqrt p n^{-\eta/4}/r)
\gg n^{1+\eta/2}$. Union bound over $p^{2n}$ rectangles, at most
$p$ cutoff patterns per rectangle, the three tests and all bins.
The same inequality for bin sizes gives failure probability
$O(r\exp(-c m/r))$. Thus a uniform partition exists with probability
tending to one.

If $\beta>1/5$, set $\gamma=(\beta-1/5)/2$ and choose $\sigma>0$
from the [scaling theorem](paley-scaling-convolution.md) with that
parameter. Take $d=\max(n^{-1/400},p^{-\sigma})$. The omitted
characters cost $O(p^{-\sigma})$ since $n\ge p^{1/5+\gamma}$.
In this case **every** bin in (2) on the chosen restrictions satisfies
$$
 r\sum_{\theta\in B,\ D_\theta<d} b_\theta
 =\mathbb E_{A,C}\chi(X)+O(k/N+n^{-\eta/4}+p^{-\sigma}),
$$
and each of the two opposing real masses there is
$\gg\sqrt p k^2/(rN^4)$. The sums are real by inverse symmetry.
Without $\beta>1/5$ the same net formula holds for $d>1$ with
the last error term removed, while the two weak masses still have
the same lower bounds. Therefore bounding the **scaled** net sum in
one such preselected bin by a power suffices for the original net
problem at these sizes. The argument does not supply that last bound.

The [finite replay](../../../scripts/probes/probe_paley_balanced_opposition.py)
checks the coefficients and the two kernel estimates over ten primes.
The asymptotic proof and concentration argument are written.
