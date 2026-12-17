# Five sites improve the single-prime signed Hasse gap

Let $p$ be an odd prime and $A,B\subseteq\mathbb F_p$ of sizes $m,n$ with $5\le m\le\sqrt p$. Let $\Delta$ be the largest absolute normalized quadratic-character sum over $A\times B$ with arbitrary real row and column weights of modulus at most one. Set
$$
      J=\frac{m^4}{\log(2m)},\qquad
      L=\min\left(J^{6/11},p^{1/5}J^{2/5}\right).
$$
Then for an absolute $c>0$,
$$
     n\Delta^4\le\sqrt p\left(2-c(L/p)^{2/3}\right)                          \tag{1}
$$
whenever $m/(p^{77/228}(\log p)^{2/19})\to\infty$ and $p$ is sufficiently large. This is a written deduction from the [rich projectivity theorem](paley-rich-projectivities.md), [trace endpoint estimate](paley-trace-endpoints.md) and [Lewko's point-line incidence estimate, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2). It lowers the previous exponent $7/20$ to $77/228$. Near $m\asymp\sqrt p$ use the original log-free estimate instead. For $n=o(\sqrt p)$ neither estimate rules out full bias.

## A dense family of quadruples forces many labels

Let $H\subset\mathbb F_p\setminus\{0,1\}$ contain the cross-ratios of at least $7/8$ of the ordered distinct quadruples from $A$. Use the convention in which the first three sites go to $\infty,0,1$ and the last is evaluated there. The distribution over ordered quadruples is unchanged by any fixed permutation of the labels. Write $h=|H|$. We claim $h\gg L$.

Normalize the first three sites in an ordered distinct five-tuple to $\infty,0,1$ and write $x,y$ for the last two images. At least half the tuples satisfy
$$
               x,\quad y,\quad y/x,\quad (1-y)/(1-x)\ \in H.             \tag{2}
$$
Indeed these are the cross-ratios of the ordered subtuples with indices $(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,3,4,5)$, each uniformly distributed on ordered distinct quadruples before evaluation. Apply the union bound.

The sum of squared multiplicities of the pairs $(x,y)$ from all ordered distinct five-tuples equals $\sum_g(k_g)_5$, where $k_g=|g(A)\cap A|$ and $g$ ranges over all projectivities. This follows by sharp three-transitivity, since matching the first three entries leaves precisely two equality tests. For $k_g\le140$ use $(k_g)_5\le140^2(k_g)_3$ and $\sum_g(k_g)_3=(m)_3^2$. For larger occupancies the rich-projectivity estimate gives $O(m^6/j^5)$ maps with $k_g\ge j$ for $140<j\le m$, since the point grid has size $m^2\le p$. Each dyadic range therefore costs $O(m^6)$. Cauchy yields at least $\gg J$ different pairs in (2).

Conversely let $E$ count all ordered pairs satisfying (2), writing $d_x$ for the number of choices of $y$ at $x$. Two such neighbors $y,z$ of $x$ give a point and a line
$$
        (u,v)=\left(\frac{x}{y},\frac{1-x}{1-z}\right)\in H^{-1}\times H^{-1},
             \qquad y u+(1-z)v=1.
$$
The line specifies $y,z$ uniquely by its constant term normalization, and the point recovers $x=yu$. Thus $\sum_x d_x^2$ is at most the incidence count of $h^2$ points and $h^2$ lines. Using the density term in the prime-field incidence theorem gives
$$
           E^2/h\le\sum_x d_x^2\ll h^{8/3}+h^4/p .
$$
In particular $J\ll E\ll h^{11/6}+h^{5/2}/\sqrt p$, proving the claim.

## Consequences for the signed fourth moment

By the endpoint estimate the set $H_\tau$ of Legendre parameters with absolute trace at least $(2-\tau)\sqrt p$ has cardinality $O(p\tau^{3/2}+\sqrt p)$. If $L/\sqrt p\to\infty$, choose $\tau=c_0(L/p)^{2/3}$ with a sufficiently small absolute $c_0>0$. Here $L\le p$. The preceding claim forces at least $1/8$ of the distinct ordered quadruples outside $H_\tau$. The absolute projective trace has the same magnitude after normalizing the first three sites, since the determinant transformation multiplies the product by vertex factors and a fourth power. Thus the mean absolute trace is at most $(2-\tau/8)\sqrt p$. The repeated-label calculation in the endpoint note gives
$$
                 n\Delta^4\le (2-\tau/8)\sqrt p+O(1+p/m^2).
$$
To absorb the error it suffices that $p^{7/6}/(m^2 L^{2/3})\to0$. For the two branches of $L$ these ratios are
$$
   p^{7/6}(\log(2m))^{4/11}m^{-38/11},
   \qquad
   p^{31/30}(\log(2m))^{4/15}m^{-46/15}.
$$
The first tends to zero under the stated condition. The second needs only $m\gg p^{31/92}(\log p)^{2/23}$ with diverging ratio. Both branches also give $L/\sqrt p\to\infty$ under the stated condition. This proves (1).

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFiveSiteGap.lean)
checks the injection into point-line incidences, the Cauchy inequality
and the fifth falling-moment summation for supplied tails. The
[joint trace argument](paley-joint-endpoints.md) applies the same
fifth-moment bound to all five subquadruples, lowering the threshold
further to $p^{9/28}(\log p)^{1/7}$ with diverging ratio.
