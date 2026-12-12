# Evaluating a locator at a deleted grid site

Use the [two named primes and locator families](paley-distinct-transfer.md),
with $h=2^{30}$, $H$ of order $h$, $E\subseteq H$ missing at most
$2^{16}$ sites and $h/16\le t\le15h/16$. The pointwise operator
estimates extend to **every nonzero evaluation point outside $E$**,
including a deleted member of $H$. The two affine centers must still
differ. Moreover on either side the uniform law on distinct labels
can be replaced by the uniform law on **any superset** of those
labels in the field.

* The norm is below $0.68$ under uniform support sampling.
* For uniform supersets, or one uniform superset and one support
  law, the gap from one exceeds $2^{-40}$ and $2^{-41}$ at the
  first and second primes respectively.

In particular the latter assertion covers the complete bad-scalar
sets of the padded construction below. Even a single additional bad
scalar could invalidate a claim of exact equality with the transferred
labels. It cannot invalidate this bound.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDeletedCenter.lean)
checks six clipping and numerical inequalities. The
[probe](../../../scripts/probes/probe_paley_deleted_center.py)
checks the rational comparisons and 313,024 ordered comparisons on
ten smaller grids. The proof uses the incidence and interpolation
estimates outside Lean.

## Character count when the two grids coincide

We allow $d=h-|E|\le2^{16}+1$ throughout the proof. This extra site
will be useful at the end. Let $z\in H\setminus E$, $N=p-1$,
$M=N/h^2$, $\rho=|E|/h$, $G=H\times\mathbb F_p^\times$ and
$v_x=(x,z-x)$ on $E$. Write
$$
 m_\xi=\mathbb E_{x\in E}\xi(v_x),\qquad
 B_\delta=\{\xi:|m_\xi|\ge1-\delta\},\qquad B=B_{0.03}.
$$
We prove $|B|<114M$. The off-grid proof used different anchor and
partner grids. Here an unordered pair can play either role. We charge
the loss from clipping together with the squared mass that remains.

### Two ranges of characters

By the phase triangle inequality $B^2\subseteq B_{0.12}$.
For each fixed $\theta$ the sum over $\psi$ of
$|m_{(\psi,\theta)}|^2$ is $1/\rho$ by Parseval, extending by
zero to $H$. Thus $\xi\mapsto\theta$ is injective on $B^2$.

Let $K$ be the stabilizer of $B^2$. Since $1\in B^2$, also
$K\subseteq B^2$. Orthogonality gives a coset of $K^\perp$ with at
least $0.88^2|E|$ site vectors. By the [power relation and Wronskian
argument](paley-grid-partition.md#an-interpolation-bound-with-erroneous-sites)
we have, for $s=h/2$ and $e=h-0.88^2|E|<0.23h$,
$$
       \frac N{|K|}\ge h(s-e)(h-s-e)/s-h+2s>h^2/7 .
$$
Here the same argument works for this larger error count. Two targets
share at least $h-2e>h/2$ good sites, giving the required lower bound
on the exponent for independence of the shifted powers. The case
$K=\{1\}$ is immediate. After scaling, the diagonal $u=v$ is always
among the erroneous sites because $z$ was deleted. Requiring $Q(u)=0$
there, as at every other error, leaves the interpolation proof
unchanged. By [Kneser's theorem](https://arxiv.org/pdf/1303.3539#page=1),
$$
                  |B^2\setminus B|\ge |B|-|K|>|B|-7M.               \tag{1}
$$

Choose independent $s,r\in H$, put $a=sz,b=rz$, and take the
subprobability law $P_{ab}$ giving mass $1/h^2$ for each ordered pair
of distinct $c,d'\in sE\cap rE$ at the value
$$
                     \frac{(c-a)(d'-a)}{(c-b)(d'-b)} .
$$
Set $P_{aa}=0$. Both anchors are excluded from the intersection.
Extend $f(x)=\psi(x)\theta(z-x)$ by zero on $H\setminus E$.
The average $\mathbb E_{c\in H} f(c/s)\overline{f(c/r)}$ is a
constant phase times the one-partner transform. Its mean over $s,r$
is $\rho^2|m_\xi|^2$. Squaring the one-partner transform, applying
Jensen to its modulus squared, and removing the two diagonals gives
$$
 \mathbb E_{a,b}|\widehat P_{ab}(\theta)|
 \ge \rho^4|m_\xi|^4-2/h
 >
 \begin{cases}
 0.885 & \xi\in B,\\
 0.599 & \xi\in B^2\setminus B .
 \end{cases}                                                        \tag{2}
$$

### Joint cost of clipping and the second moment

Cap each mass at $120/h^2$ giving $P'_{ab}$. Let $L$ be the mean
removed mass and $A=h^2\mathbb E_{a,b}\sum_y P'_{ab}(y)^2$.
Use the $Q=h(h-1)/2$ points $(x+y,xy)$ of unordered distinct sites
in $H$. For each anchor pair, a value specifies a line through the
anchor point by equating the affine forms $a^2-aS+T$ and
$b^2-bS+T$ up to that value. A line of occupancy $k$ admits at most
$2k$ ordered anchors and $2(k-1)$ ordered partners per anchor.
The anchor point itself cannot be a partner point.

For an ordered multiplicity $v$, the charge
$\min(v,120)^2+240(v-120)_+$ increases with $v$. Substitution gives
$$
 \frac{A+240L}{120}\le\frac4{h^4}\sum_\ell F(k_\ell),\qquad
 F(k)=
 \begin{cases}
 k(k-1)^2/60& k\le61,\\
 2k(k-1)-60k& k\ge61 .
 \end{cases}
$$
Bound $F(k)$ by $k(k-1)/2+J(k)$ where $J$ is zero through 31,
$k(k-1)(k-31)/60$ on $[31,61]$, and $3k(k-41)/2$ above 61.
The first term sums to $Q(Q-1)/2$. The second is convex with
derivative jump $31/2$ at 31, continuous derivative at 61 and
second derivative $(u-1)/10-29/30$ on the middle interval and
3 above it.

No line contains more than $h$ points, since fixing one site
determines the other except on a line consisting of pairs containing
one fixed site. For $u\ge31$ there are at most $Q^2$ lines of
occupancy above $u$, so the product of the point and line counts
is at most $p^3$. [Lewko's Theorem 1, equation (3)](https://arxiv.org/pdf/2609.27023#page=2)
and maximization over the line count give
$$
        \sum_\ell(k_\ell-u)_+\le Q+4Q^2/(u-1)^2 .
$$
Integrate against the second derivative measure of $J$ through $h$,
using $J'(h)<3h$. Including the pair term gives
$$
 \frac{A+240L}{120}
 \le \frac12+\frac6h+
 4\left(\frac{31}{1800}+\frac{\log 2}{10}
                -\frac{29}{1800}+\frac3{60}\right)<0.985.           \tag{3}
$$
In particular $L<0.4925$. The lower bounds in (2) remain positive
after subtracting $L$. Jensen, injectivity and Parseval therefore give
$$
       |B|(0.885-L)^2+|B^2\setminus B|(0.599-L)^2\le MA.
$$
If $|B|\ge114M$, (1) and (3) imply
$114(0.885-L)^2+107(0.599-L)^2+240L<118.2$.
The minimum of the left side is $3274208451/27625000>118.2$.
This proves the character count.

## Passing to labels

The [retained-grid proof](paley-distinct-transfer.md#nearly-constant-characters-on-the-retained-grid)
now applies. For $\eta=7.8\cdot10^{-7}$ we have
$B_\eta^{195}\subseteq B$ and the higher powers in that proof are
bounded by $114M$ in place of $122M$. The Wronskian uses the same
diagonal convention as above. In the Fourier tail split directly at
retained modulus $0.97$. Pure grid characters have mean of modulus
at most $d/(h-d)$. All numerical bounds continue to hold with the
extra deletion, also for the off-grid proof, as checked in the probe.
In particular the maximum support-law atom is at most $1/(0.99h^2)$.

For a uniform law on any superset of size $s$ of the label set,
the maximum atom is $1/s$ and the law dominates $(0.99h^2/s)\sigma$,
where $\sigma$ is the support law. These are precisely the two
inputs to [the change of law](paley-distinct-transfer.md#changing-the-label-law).
This proves the stated extension.

## Application to padded MCA

Take a domain whose $m$th powers give the full grid $H$, with $m$
sites per power value. Reserve a fiber over $a\in H$. Choose any $m-1$
sites on it and let $R$ be their monic locator. Work in dimension
$(t-2)m$, use $d_0=(-1)^tC$ and $u(Y)=(Y^t+d_0)/Y$.
For $z\ne0$ either outside $H$ or equal to $a$, use the rows
$$
        U(x)=\frac{R(x)u(x^m)}{x^m-z},\qquad W(x)=\frac{R(x)}{x^m-z}
$$
where defined. At a zero denominator put both rows equal to zero.
For each $t$-subset $S$ of $H\setminus\{a\}$ of product $C$ the
[divided difference](paley-locator-exchange.md#the-coding-interpretation)
at $\lambda=-f_S(z)$ gives a folded polynomial of degree below
$(t-2)m$ after substitution and multiplication by $R$. It agrees on
$tm+m-1$ sites, including the $m-1$ roots of $R$.
A common explanation would fit $W$ by some polynomial $q$ of degree
below $(t-2)m$ there. Discard the whole reserved fiber if necessary.
There remain at least $tm-1$ roots of
$(X^m-z)q(X)-R(X)$, a nonzero polynomial of degree at most
$(t-1)m-1$. This is impossible.

All the transferred labels therefore belong to the bad-scalar set,
including when the pole lies on the reserved fiber. For two such
constructions with distinct affine centers $-(z^t+d_0)/z$, the
uniform laws on the **entire** bad-scalar sets have the stated
gaps. This uses the set of all qualifying supports avoiding the
fiber. It does not require an assertion about all additional
agreements of the [padded lift](padded-deep-mca.md).

## If the locator is evaluated on a retained site

For arbitrary nonzero $z$ allow $z\in E$ in the locator problem.
The distinct-label set contains that of $E\setminus\{z\}$ so the
same distinct-label conclusion holds. For uniform supports the mass
avoiding $z$ is at least
$$
       \frac{|E|-t}{|E|}\frac{0.999}{1.001}>1/17,
$$
by the grid-product probabilities on both grids. The remaining
supports have locator value zero. Splitting off the avoiding
component on each side gives squared norm at most
$1-(1-0.68^2)/17^2<0.9991^2$ under two support laws. For a support
law and a uniform superset the gap exceeds $2^{-46}$ by retaining
just the avoiding component against the uniform superset. This
last argument concerns locator values only.
