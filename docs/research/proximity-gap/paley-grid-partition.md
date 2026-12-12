# A finite Paley estimate from a random partition of the grid

Let $H$ have order $h=2^{30}$ in $\mathbb F_p^\times$. For
$h/16\le t\le15h/16$, $C\in H$, $z\in\mathbb F_p^\times\setminus H$,
choose $S$ uniformly among $t$-subsets of $H$ with product $C$.
Use the [locator](paley-locator-exchange.md) $L_S(z)=\prod_{x\in S}(z-x)$.

**Operator estimate on both named primes.** Take two such distributions
with arbitrary parameters, on the same field. Apply affine maps
$x\mapsto b_i+c_i x$ with $c_i\ne0$ and $b_1\ne b_2$, giving laws
$\nu_1,\nu_2$. At **every** pair of allowed evaluation points,
$$
         \left\|(\sqrt{\nu_1(x)}\chi(x-y)\sqrt{\nu_2(y)})_{x,y}\right\|_{\rm op}
                     <3/4.                                           \tag{1}
$$
Here $\chi(0)=0$. Equivalently, normalize the Paley matrix indexed
by supports by the square root of the product of its dimensions.
This allows arbitrary vertex weights with normalized second moments
at most one. Repeated labels retain their multiplicities. For the
uniform law on distinct labels the [almost-everywhere result](paley-locator-shifts.md)
applies at good points. Formula (1) uses uniform supports.

**Distinct values.** The following bounds hold for the entire
range of $t$ above, for each prescribed product and shift.

| Field | Minimum number of distinct values proved here |
|---|---:|
| Every prime $p\ge h^2$ supporting the grid | 1,152,921,502,459,363,330 |
| [First named prime](../../../ArkLib/Research/ProximityGap/Frontier/_PrizeShapePrimeP30.lean#L153) | 1,164,561,880,800,690,176 |
| [Second named prime](../../../ArkLib/Research/ProximityGap/Frontier/_PrizeShapePrimeP30Second.lean#L163) | 1,205,754,369,057,294,252 |

The key is that a uniform support can be sampled by splitting the
**grid** into two random halves and choosing a fixed number of sites
independently in each half. After conditioning on the two products,
the two locator factors are still independent. A bound on nearly
constant characters of the full grid then controls **both** factors.
It is important to check the law of the partition after conditioning.
A tiny probability of a bad partition before prescribing the product
need not give a small conditional probability by itself.

This is a written proof. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyGridPartition.lean)
checks the incidence surplus and clipping inequalities, part of
the conditioning estimate, recombination and numerical consequences.
The [exact verifier](../../../scripts/probes/probe_paley_grid_partition.py)
checks constants, divisors and 32 smaller splitting laws. The incidence,
character, Wronskian and Fourier estimates are used outside Lean.

## Which characters can contribute?

Write $N=p-1$, $M=N/h^2$, $G=H\times\mathbb F_p^\times$ and
$v_x=(x,z-x)$. For a character $\xi=(\psi,\theta)$ of $G$ put
$$
 m_\xi=\mathbb E_{x\in H}\xi(v_x),\qquad
 B_\gamma=\{\xi:|m_\xi|\ge1-\gamma\}.
$$
We first prove $|B_{0.03}|\le122M$ for $p\ge h^2$.

### Capping individual products

Choose distinct ordered anchors $a,b$ from $zH$. Write $P_{ab}$ for
the law of $(c-a)(d-a)/((c-b)(d-b))$ with independent uniform $c,d$
in $H$. Replace each atom exceeding $60/h^2$ by $60/h^2$, giving
a subprobability law $P'_{ab}$. Let $L$ be the mean mass removed.

Use the $h^2$ [anchor and partner points](paley-locator-exchange.md#keeping-separate-counts-on-each-line).
If a line contains $i$ anchor and $j$ partner points, at most
$4i(j-30)_+\le(i+j-30)_+^2$ ordered draws are removed. Let $k_\ell$
be its total occupancy. For $u>2$, apply
[Lewko's incidence bound](https://arxiv.org/pdf/2609.27023#page=2)
to the $l$ lines of occupancy greater than $u$. Since $h^2\le p$,
$$
 \sum_\ell(k_\ell-u)_+
 \le h^2+3(h^2l)^{2/3}-(u-2)l
 \le h^2+\frac{4h^4}{(u-2)^2}.
$$
The second inequality is the maximum over $l\ge0$. Multiply this estimate by two and integrate
from $30$ to $2h$, the maximum occupancy, to bound the sum of
squared excesses. Dividing by the number of
ordered draws gives
$$
              L\le L_0=\frac{4h^3+8h^4/28}{h^3(h-1)} .
$$

For $\xi\in B_{0.03}$ the average of $|\widehat P_{ab}(\theta)|$
is at least $1-0.12h/(h-1)$. Indeed the modulus is the square
of the modulus of the one-partner mean. Write $a=sz,b=rz$ with
$s,r\in H$. For $f(x)=\psi(x)\theta(z-x)$, the latter modulus
equals $|\mathbb E_c f(c/s)\overline{f(c/r)}|$, since the extra
factors are constant phases. The average of the inner mean over
$s\ne r$ is $(h|m_\xi|^2-1)/(h-1)$. Square and use Jensen.
Clipping loses at most $L$ on average.

For fixed $\theta$, Parseval on $H$ gives $\sum_\psi |m_\xi|^2=1$,
so the projection to $\theta$ is injective on $B_{0.03}$. Jensen
and Parseval on $\mathbb F_p^\times$, retaining the actual remaining
mass in the squared norm, give
$$
 |B_{0.03}|(1-0.12h/(h-1)-L)^2
  \le N\,\mathbb E_{a\ne b}\sum_y P'_{ab}(y)^2
  \le60M(1-L).
$$
Dividing by the square gives an increasing upper bound on
$0\le L\le L_0$, whose value at $L_0$ is below $122M$.

### When small products of characters form a subgroup

Put $\eta=7.8\cdot10^{-7}$ and $B=B_\eta$. By the phase distance
triangle inequality in the [period argument](paley-rectangular-trace.md#a-period-or-a-smaller-maximum-atom),
$B^j\subseteq B_{j^2\eta}$. In particular $|B^{195}|\le122M$.

If $B^j$ is not a subgroup then
$$
                      |B^j|\ge(2j+1)|B|/3.                            \tag{2}
$$
Indeed quotient by its stabilizer $K$. Every earlier power has
stabilizer contained in $K$. The identity and symmetry show that
the image of $B$ has size $q\ge3$, since an image of size one or
two would be a subgroup. Iterating [Kneser's theorem](https://arxiv.org/pdf/1303.3539#page=1)
in this quotient gives size at least $jq-j+1\ge(2j+1)q/3$.
As $B^j$ is a union of full $K$-cosets, this proves (2).

Thus either $|B|\le0.945M$ or there is a first $j\le195$ with
$J=B^j$ a subgroup. In the second case let $D=N/|J|$. Projection
onto $\theta$ is injective, so $J$ is cyclic and $D$ divides $N$.
Orthogonality gives
$$
 \Pr_{x,y\in H}(v_x/v_y\in J^\perp)
     =|J|^{-1}\sum_{\xi\in J}|m_\xi|^2\ge1-2j^2\eta.
$$
One coset of the common kernel $J^\perp$ therefore contains all but
$e\le2j^2\eta h$ site vectors. On those sites a generator
$(\psi,\theta)$ has constant value. The image of $\psi$ has order
dividing $|J|$, and $\theta$ has order $|J|$. Identifying its
cyclic image with the roots of unity of that order in $\mathbb F_p$
so that $\theta(y)$ maps to $y^D$ gives
$$
                       (z-x)^D=cx^b                                 \tag{3}
$$
for some integer $b$ and $c\ne0$. Scaling by elements of $H$ gives
weights $w_u=u^{-b}$ and $\lambda_{az}=c a^{D-b}$ with
$w_u(v-u)^D=\lambda_v$ at all but at most $e$ sites $u\in H$
for each $v\in zH$.

### An interpolation bound with erroneous sites

We use the [signed Wronskian construction](paley-signed-square-root.md)
for a general power. For every integer $e<s\le h/2$ the preceding
power relation implies
$$
             D\ge h(s-e)(h-s-e)/s-h+2s.                              \tag{4}
$$
Here $e$ can denote a real upper bound for the number of errors.
The case $D=N$ follows from $p\ge h^2$ and the stronger bound
$p-1\ge(h-1)^2+1$ when $s=1$, with the right side of (4)
maximal at $e=0,s=1$. Otherwise $D\le N/2$. Two distinct targets
share at least $h-2e$ good sites. The ratio of their two linear
forms is injective on those sites and its $D$th power is constant.
Thus $D\ge h-2e\ge h/2$, using $e\le0.06h$.

Let $P(X)=\prod_{u\in H}(X-u)$, $c_u=1/P'(u)$ and
$L=D+h-s-1$. For $\deg Q<s$ form
$$
              F_Q(X)=\sum_{u\in H} c_uw_uQ(u)(X-u)^L.
$$
Since $h-1\le L<p$, the shifted powers are independent by the
Vandermonde determinant on their top $h$ coefficients. Hence the
space has dimension $s$. Its Wronskian is nonzero because a basis
with distinct degrees below $p$ gives a nonzero leading determinant.
The degree is at most $s(L-s+1)=s(D+h-2s)$ by summing the largest
$s$ possible distinct degrees and subtracting $\binom s2$.

At a target $v$ impose vanishing of $Q$ on its erroneous sites.
This leaves at least $s-e$ dimensions. For $0\le j<h-s$ the Taylor
coefficient of order $j$ in $F_Q$ at $v$ is
$$
         \binom Lj\lambda_v\sum_{u\in H} c_u Q(u)(v-u)^{h-s-1-j}=0.
$$
Lagrange interpolation gives zero because the degree in $u$ is at
most $h-2$. Thus at least $s-e$ independent polynomials vanish to
order $h-s$. In a basis with increasing distinct orders at $v$,
the last $s-e$ orders are at least $h-s,h-s+1,\ldots$ for integral
$e$. Subtracting $\binom s2$ from the sum of orders yields at least
$(s-e)(h-s-e)$ for the Wronskian. For a real error bound use its
floor, which only strengthens the estimate. Summing over the $h$
targets proves (4).

The following comparisons use $e/h\le\min(0.06,2j^2\eta)$.

| First subgroup power | $s$ | Lower bound on $D/h^2$ |
|---|---:|---:|
| $j\le2$ | $h/512$ | $>0.994$ |
| $j=3$ | $h/128$ | $>0.99$ |
| $4\le j\le195$ | $h/4$ | $>0.52$ |

At $j=3$ the previous power has size at least $5|B|/3$ by (2).
For $j\ge4$ it has size at least $7|B|/3$. Each contradicts the
corresponding bound on $D=N/|J|$ when $|B|>0.945M$. These comparisons give
$$
      |B|\le0.945M
       \quad\text{or}\quad B\subseteq J=B^j,\quad
             j\le2,\qquad D>0.994h^2.                               \tag{5}
$$
In particular $|B|\le M/0.994$ in both cases.

## Subset Fourier estimates before and after splitting

For a uniform $n$-subset $E$ of $H$ take a uniform $r$-subset of
$E$. Denote its joint product Fourier coefficient conditional on
$E$ by $F_{E,r}(\xi)$. Use $n=h,r=t$ or $n=h/2$ and $r$ either
nearest integer to $t/2$. Put $V=r(n-r)/n$. We claim
$$
       \mathbb E_E |F_{E,r}(\xi)|
                \le 3\sqrt n\,\exp[-V(1-|m_\xi|)].                  \tag{6}
$$
The coefficient extraction from [the shift argument](paley-locator-shifts.md#from-individual-sites-to-subsets)
uses the circle of radius $r/(n-r)$. After normalizing each factor,
the integrand in absolute value is a product over $E$ of
$$
                  |1-\alpha+\alpha e^{iu}\xi(v_x)|,\qquad\alpha=r/n .
$$
At each angle its expectation over $E$ is at most the $n$th power
of the mean of the factors on $H$. This elementary symmetric mean
inequality follows by replacing two entries by their common average,
which preserves their sum and increases their product. Repeating
on a largest and smallest entry converges to the constant list by
decrease of the variance. The mean of the squares is at most
$1-2\alpha(1-\alpha)(1-|m_\xi|)$. Cauchy–Schwarz and $1-u\le e^{-u}$
give the exponential. The remaining factor is the reciprocal of
the probability of the mode $r$ of $\operatorname{Bin}(n,r/n)$.
At least $3/4$ of the mass lies within two standard deviations,
an interval with at most $4\sqrt V+1$ integers. Thus the reciprocal
is at most $3\sqrt n$ at these lengths. This proves (6), including
the absolute value **inside** the expectation.

For $R(E,r)=\sum_{\xi\notin B}|F_{E,r}(\xi)|$, (6) gives
$$
           \mathbb E R(E,r)<
          \begin{cases}
            10^{-6}M& n=h,\\
            0.00033M& n=h/2.
          \end{cases}                                                \tag{7}
$$
Indeed at most $122M$ characters in the tail belong to $B_{0.03}$,
and $V\eta$ exceeds 48 or 24 respectively. For the rest use
$0.03V>400$, $|G|=h^3M$ and $e^{-400}<2^{-400}$. The expected
sum of absolute coefficients over nontrivial pure grid characters
is less than $10^{-20}/h$ since their original means vanish.

## Distinct labels at every shift

For the full grid each prescribed grid product has probability
between $0.999/h$ and $1.001/h$ by (6). If the first branch of
(5) holds, Fourier inversion and (7) give each conditional atom
probability at most $(0.945+10^{-6})/(0.999h^2)<0.95/h^2$.

In the other branch let $\mu$ be the joint product law before
conditioning. By orthogonality, the part of the inversion formula
at $g$ coming from $J$ is exactly
$$
                     \frac{|J|}{|G|}\mu(gJ^\perp).
$$
If two site vectors belong to different cosets, a uniform $t$-subset
contains exactly one of these sites with probability
$2t(h-t)/(h(h-1))$. Swapping them pairs equiprobable outcomes in
different cosets. Thus each coset has probability at most
$1-15/256$. Applying (7) outside $J$ gives each conditional atom
probability at most
$$
                \frac{(1-15/256)/0.994+10^{-6}}{0.999h^2}
                       <0.95/h^2 .
$$
Both cases yield at least $20h^2/19$ values.

Finally if all the site vectors occupy one coset, the relation (3)
is exact. Taking $s=1,e=0$ in (4) gives $D\ge(h-1)^2+1$. All
joint products lie in one coset of $J^\perp$ and every point in
it occurs, since the main term $|J|/|G|$ exceeds the error in (7)
divided by $|G|$, using $|J|\ge|B|>0.945M$. For each first coordinate
this gives exactly $D$ labels by injectivity of the second projection
of $J$. The two named bounds in the table are the smallest divisors
of $p-1$ at least $(h-1)^2+1$. The verifier enumerates 2,368 and
2,976 divisors using the linked prime factorizations. Both minima
are smaller than $20h^2/19$.

## Conditioning the partition

Take a uniformly random $h/2$-subset $E$, then independent uniform
subsets of sizes $\lfloor t/2\rfloor,\lceil t/2\rceil$ in $E$ and
its complement. The union is a uniform $t$-subset by symmetry.

On each half require the sum of absolute nontrivial pure grid
coefficients to be at most $0.001$ and $R$ to be at most $0.1M$.
Before prescribing the total product, failure of the first test on
either half has probability at most $2\cdot10^{-17}/h$ by Markov.
Failure of the second on either half costs at most $0.0066$ by (7).

Now condition on total product $C$. The denominator is at least
$0.999/h$. Where the first test passes, each half gives each grid
product probability between $0.999/h$ and $1.001/h$ by inversion.
The convolution of those two laws has the same bounds. Thus the
conditional probability of any failure is at most
$$
                 \frac{0.0066\cdot1.001+2\cdot10^{-17}}{0.999}<0.01.
$$
This separates the cases where we may use $1.001/h$ for the
conditional likelihood from the exceptional case where we use one.

Condition further on the partition and on the two individual grid
products. The two locator values are then independent. On good
partitions (5) and the bound on $R$ give, in each half and for each
of its grid products, a maximum locator atom at most
$$
                 \frac{1/0.994+0.1}{0.999h^2}\le\frac1m,
                      \qquad m=7h^2/8 .                              \tag{8}
$$
Their product is the full locator value. Thus outside mixture mass
less than one percent we have two independent factors with this cap.

## An explicit sixth moment

Take the two named primes separately. In each, $m^2<p$. For good
components on both sides, absorb the affine scales into the factors
and use the [independent-factor argument](paley-locator-exchange.md#an-operator-bound-for-independent-factors).
By the convex decomposition there it suffices to treat uniform
$m$-sets $U,V,W,Q$ of nonzero factors. Denote the normalized
operator norm for the entries $\chi(vu-T-qw)$ by $D_*$, where
$T=b_2-b_1\ne0$. In that notation the block Gram estimate, now
using Jensen with exponent $3/2$ on the fourth power, gives
$$
 D_*^6\le\frac1m+\frac1{m^4}\sum_{x\ne y}\lambda(x,y)|G(x,y)|^3,\quad
 G(x,y)=\mathbb E_{w\in W}\chi((x-w)(y-w)).
$$
Here $\lambda$ counts copies $(vU-T)/q$ containing both points.
Expansion gives
$$
              \sum_{x,y}|G(x,y)|^6\le 25p+15p^2/m^3<26p.
$$
There are 15 pairings of six indices covering the all-even tuples,
each costing probability $1/m^3$. For every other tuple apply
[the Weil bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
to the product of its six linear factors. It has at most six distinct
roots and is not a constant times a square, so the complete sum is
at most $5\sqrt p$ in absolute value.

For the squared overlaps we need an explicit cubic occupancy bound
on an $m$-by-$m$ grid. For lines of nonzero finite slope and occupancy
$k\ge2$, use
$$
             k^3\le18k(k-1)+(k-3)_+^3 .
$$
The first term sums to at most $18m^4$. The same incidence surplus
bound as above with $m$ replacing $h$ gives
$$
 \sum_\ell(k_\ell-3)_+^3
 \le6\int_3^m (u-3)(m^2+4m^4/(u-2)^2)\,du
 \le (3+24\log m)m^4.
$$
In the [overlap sum](paley-locator-exchange.md#an-operator-bound-for-independent-factors)
Hölder handles both occupancies at least two, and occupancy one on
the reciprocal grid costs at most $m^4$ before the outer factor $m$.
Since $\log m<42$, we obtain
$\sum_{x\ne y}\lambda(x,y)^2\le1050m^5$. Hence
$$
               D_*^6\le 1/m+\sqrt{26\cdot1050\,p/m^3}<0.73^6
$$
for both primes.

Finally average over the independent mixture indices on the two
sides. In each component bound the absolute bilinear form by the
conditional norm times the two conditional $L^2$ input lengths.
The product of the squared lengths has expectation one for unit
inputs, by independence. Cauchy–Schwarz therefore bounds the
squared norm by the mean squared conditional norm. On bad components
use the trivial bound one. By (8) and the two exceptional masses the
result is at most $0.73^2+0.02<(3/4)^2$, proving (1).

The coefficient of a repeated label may be averaged over its support
fiber, since this reduces its $L^2$ norm. Conversely an input on
labels lifts isometrically to supports with the stated law. Without
that law the split need not have the required product distribution.
The argument also needs a nonzero difference of affine centers in
the overlap count. General Paley sets need not have this product representation.
