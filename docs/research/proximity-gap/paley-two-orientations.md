# Choosing a Jacobi orientation lowers the deletion threshold to 1/6

Let $A,C$ have sizes $m,n\ge2$ in the projective line over an odd
prime field. They may intersect. Draw a uniform ordered quadruple of
**four distinct** labels $a,r\in A$ and $b,s\in C$.
Write $X=(a-b)(r-s)/((a-s)(r-b))$ using determinants for projective
labels. Then $X$ avoids zero and one. Put
$$
 Y=1-X,\quad Y'=1-X^{-1},\qquad z=Y^{-1},\quad w=(Y')^{-1}.
$$
The essential compatibility is $z+w=1$. Both parameters are nonzero.
For fixed $0<\gamma<1/3$ and $\sqrt{mn}\ge p^{1/6+\gamma}$, there
exists $\sigma=\sigma(\gamma)>0$ such that every pair of sums
$$
 P(Y)=\sum_{\theta\in H}a_\theta\theta(Y),\qquad
 R(Y')=\sum_{\theta\in J}b_\theta\theta(Y')
$$
with $|H|,|J|\le p^{1/2+\sigma}$ and coefficients of magnitude at most
$p^{-1/2}$ satisfies
$$
 \boxed{\qquad \mathbb E\min(|P(Y)|,|R(Y')|)\ll_\gamma p^{-\sigma}.\qquad}    \tag{1}
$$

When $m=n=N$ the threshold is $N\ge p^{1/6+\gamma}$.
The [fixed orientation bound](paley-scaling-convolution.md) applies
to disjoint balanced sets with $N\ge p^{1/5+\gamma}$ and $4N^2\le p$.

In particular the [Jacobi identity](paley-mixed-ratio-spectrum.md)
for $\chi(X)$ is valid in both orientations since $\chi(X)=\chi(X^{-1})$.
Take the sums above to be the portions to delete, dividing Jacobi
coefficients by two to meet the normalization and multiplying the
resulting estimate by two. At each
quadruple choose the expansion with smaller deleted magnitude.
The selected deletion costs a power saving even after multiplying
by arbitrary bounded weights on the original quadruples. The selection
may depend on the ratio and the two deleted sums alone. One can take
$J=H$ and use the same coefficients. This is a written proof with two
limitations. At this lower threshold it does not bound either fixed
orientation individually, and it does not control the sum of all
remaining terms.

## A direct localization lemma

Let $\mu$ be any probability law on $\mathbb F_p^\times$, and let
$$
 \left|\sum_{\theta\in I}a_\theta\theta(x)\right|\ge p^{-\sigma}/2
 \quad\text{on its support},\qquad
 |I|\le p^{1/2+\sigma},\quad |a_\theta|\le p^{-1/2}.
$$
Take
$$
 j_*=\left\lceil\log_{3/2}(6/\gamma)\right\rceil,\qquad
 k_*=2^{j_*+1}-1,\qquad \sigma=\frac{\gamma}{100 k_*}.
$$
Thus $\sigma\gg\gamma^{1+\log_{3/2}2}$. All estimates below are for
sufficiently large $p$ depending on $\gamma$.

Write $Q_j=\|\mu^{*j}\|_2^2$ for multiplicative convolution with
counting measure. Then
$$
 Q_j\ge p^{-1/2-\gamma/4}\qquad(1\le j\le k_*).                 \tag{2}
$$
Indeed take a unit-modulus weight $b(x)$ aligning the displayed sum,
$\nu=b\mu$ and $D_\theta=\sum_x\nu(x)\theta(x)$. Then
$\sum_{\theta\in I}|D_\theta|\ge p^{1/2-\sigma}/2$.
Since $|\nu^{*j}|\le\mu^{*j}$, Parseval and power means give
$$
 Q_j\ge\frac1{p-1}\sum_{\theta\in I}|D_\theta|^{2j}
 \ge 2^{-2j}p^{-1/2-(4j-1)\sigma},
$$
proving (2).

For some $j$ with $k=2j+1\le k_*$ we have
$$
                       Q_j^2/Q_k^3\le p^{1/2+\gamma}.             \tag{3}
$$
Otherwise write $e_j=-\log_p Q_j$ and iterate
$e_{2j+1}>(1/2+\gamma)/3+(2/3)e_j$ starting at $e_1\ge0$.
Then $e_{k_*}>(1/2+\gamma)(1-(2/3)^{j_*})>1/2+\gamma/4$,
contradicting (2).

Set $m=\mu^{*(2j)}$ and $n=\mu^{*k}$. Both are probability laws
bounded by $Q_j$ by Cauchy on two copies of $\mu^{*j}$ and averaging.
The nonnegative function
$$
 T(x)=Q_k^{-1}\sum_u m(u)n(xu)
 \quad\text{satisfies}\quad \mathbb E_{x\sim\mu} T(x)=1            \tag{4}
$$
by $\mu*m=n$.

## A bound on simultaneous large values

Let $S$ be the set of $z\ne0,1$ where both $|P(1/z)|$ and
$|R(1/(1-z))|$ are at least $p^{-\sigma}/2$. Suppose $S$ is
nonempty. Inverting the characters, apply (4) first to the uniform
law of $z$ on $S$. For the second application choose a fresh scale for the law of
$w=1-z$ assigning mass $T_1(z)/|S|$ at each such point.
This is a probability law by (4), and its support still meets the
second magnitude threshold. Thus
$$
           |S|=\sum_{z\in S}T_1(z)T_2(1-z).
$$
Write $A_i=Q_{j_i}$, $B_i=Q_{k_i}$ for the two applications.
Expanding and dropping the restriction on $z$ gives
$$
 |S|\le (B_1 B_2)^{-1}\sum_{x/u+y/v=1}
             m_1(u)m_2(v)n_1(x)n_2(y),                            \tag{5}
$$
with all four variables nonzero, since $x=zu$ and $y=(1-z)v$.

Treat $(x,y)$ as points of weights $n_1(x)n_2(y)/(A_1A_2)$ and
$(u,v)$ as lines $x/u+y/v=1$ of weights $m_1(u)m_2(v)/(A_1A_2)$.
The constant term prevents repeated lines. Both types of weights
are in $[0,1]$ with total mass $L=1/(A_1A_2)$.
Sample each point and each line independently with its weight as
probability. By
[Lewko's incidence theorem](https://arxiv.org/pdf/2609.27023#page=2)
(Theorem 1, arbitrary point and line sets over a prime field)
and Jensen, the expected count is $O(L^{4/3}+L+L^2/p)=O(L^{4/3})$,
since $1\le L\le p^{1+\gamma/2}$ by (2). Restoring the weights in
(5) and using (3) gives the field-level bound
$$
 |S|\ll\prod_{i=1}^2 (A_i^2/B_i^3)^{1/3}\le p^{1/3+2\gamma/3}.    \tag{6}
$$

## Back to the original rectangle

For $2mn\le p$ the [four-site collision argument](paley-pair-representations.md#counting-orbits-of-two-pairs)
gives $\sum_z \Pr[z]^2\ll 1/(mn)$. Here are the details for overlapping
sets. Let $R_z$ count valid quadruples. Equality of $z$ is equivalent
to equality of $X$. For a pair of quadruples with equal $X$ there is
a unique projectivity sending $(a,r,b,s)$ to $(b',s',a',r')$.
This double transposition preserves $X$. Its four input-output points
belong to $(A\times C)\cup(C\times A)$, with size at most $2mn$ even
for overlapping sets. Given the map and the ordered four hits one
recovers the two quadruples. Each map has at most $2\min(m,n)$ hits.
The same triple count and dyadic summation of the
[rich-projectivity bound](paley-rich-projectivities.md) thus give
$\sum_z R_z^2\ll(mn)^3$. At least one set has size at least six for
large $p$. If it is $C$, there are at least
$m(m-1)(n-2)(n-3)\gg(mn)^2$ valid quadruples. The other case follows
by reversing the roles. This proves the collision estimate.

For $2mn>p$ choose $2\le m'\le m$, $2\le n'\le n$ with
$p/4\le m'n'\le p/2$. For example, start at $(m,n)$ and repeatedly
decrease a size greater than two by one until the product first falls
to at most $p/2$. The last step retains at least half the product.
Sample subsets of these sizes independently on the two sides. Every
valid quadruple survives with the same positive probability
$$
  \frac{m'(m'-1)n'(n'-1)}{m(m-1)n(n-1)} .
$$
Each sampled law has squared norm $O(1/p)$. The original law is their
mixture with weights proportional to the numbers of surviving valid
quadruples, by the common survival probability. Convexity gives the
same bound for the original law. This weighting matters for overlapping
sets.

In both cases Cauchy and (6) give
$\Pr[z\in S]\ll\sqrt{|S|/\min(mn,p)}\ll p^{-2\gamma/3}$.
Both sums are at most $p^\sigma$ in magnitude, and off $S$
their minimum is at most $p^{-\sigma}/2$. This proves (1).

## What has been checked

[The Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTwoScales.lean)
proves the orientation identity, convolution duality, the normalization
in (4), the law after weighting by the first score and the mean of the
product of the two scores. It also proves a weighted second-moment
bound. [A second Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyThinning.lean)
proves the convexity step from sampled collision bounds and proportional
counts. The incidence input, scale selection and asymptotic conclusion
are written mathematics. The
[finite probe](../../../scripts/probes/probe_paley_two_orientations.py)
uses floating-point complex arithmetic for the localization and
incidence identities. It also verifies the mixture and collision
inequality using rational arithmetic on 521 sampled subrectangles.
The
[auxiliary-column calculation](paley-reanchoring-cost.md) explains
why introducing a uniform extra site retains the original sign.
