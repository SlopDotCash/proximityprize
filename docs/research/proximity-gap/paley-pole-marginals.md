# Exact sampling through several Paley inversions

Let $\chi$ be the quadratic character of the odd prime field.
Fix the two balanced progressions from the
[square cover](paley-square-cover.md#the-test)
before choosing any sets. Write $I_r(x)=1/(x-r)$.
An inverted rectangle is **admissible** when all its differences
are distinct and multiplication of those differences by either
progression is injective on the product. This property passes to
subrectangles.

A common inversion changes individual edge signs by vertex
factors. Its effect on a four-cycle product is always trivial.
Here we arrange that **each retained edge** has its original
sign under many distinct inversions. The selection can also
preserve the exact sampling probabilities of every two rows
and two columns, which is much stronger than finding one
rectangle of large mean.

The [larger-cell theorem](paley-sign-cells.md) extends the range
of parent sizes, reaches the expected count and goes above it.
It also preserves higher joint inclusion probabilities, with
poles only required to avoid the final labels.

## Selection theorem

Take disjoint $n$-sets $X,Y\subset\mathbb F_p$ and integers
$m\le n$ with $m\asymp p^\beta$, $n\asymp p^\alpha$,
$0<\beta<\alpha<1/8$. For every fixed $0<c<(\alpha-\beta)/\log 2$
we may take $k=\lfloor c\log p\rfloor$. For sufficiently large
$p$ there is a probability law on $m$-subsets $U\subset X$,
$V\subset Y$ and distinct poles $r_1,\ldots,r_k$ outside
$X\cup Y$ with the following properties.

* Each pair $I_{r_j}(U),I_{r_j}(V)$ is admissible, with
  $\chi(I_{r_j}(x)-I_{r_j}(y))=\chi(x-y)$ for all
  $x\in U,y\in V$. Each map acts on the same original labels.
* With $(t)_i=t(t-1)\cdots(t-i+1)$, for $D\subset X,E\subset Y$
  of sizes $i,j\le2$ one has exactly
  $$
     \Pr(D\subset U,\ E\subset V)
          =\frac{(m)_i(m)_j}{(n)_i(n)_j}.                            \tag{1}
  $$

The poles and the selected sets may be dependent. There is no
claim that the full law on subsets is the uniform product law.

More precisely, the theorem holds for any $k$ with
$$
                       n/2^k\ge m+256\sqrt m.                        \tag{2}
$$
The stated range for fixed $c$ follows because $n/(2^k m)$
then grows by a power. Conversely for $c>(\alpha-\beta)/\log 2$
some parents do not admit even one sign-preserving restriction
for $\lfloor c\log p\rfloor$ poles.

## A separating score

Consider a single block of steps with $s$ current labels on each side.
We want to keep exactly $t$ per side. Each pole will be uniform
outside the original labels and earlier poles. Require the pole
character $\chi(x-r)$ to equal $+1$ on retained rows and
$\tau=\chi(-1)$ on retained columns. Indeed
$$
        \chi(I_r(x)-I_r(y))
          =\tau\chi(x-r)\chi(y-r)\chi(x-y).
$$
The argument permits any prescribed signs per label and step,
if we allow the corresponding changes in edge signs.

Let $w_z$ be zero or one for each of the $2s$ labels. Index
coefficients by two-element subsets $D,E$ on the respective
sides. Take any real coefficients of sum zero, not all zero,
and set
$$
       F(w)=\sum_{D,E} c_{DE}\prod_{z\in D\cup E}w_z .
$$
It suffices to find a valid selection with $F>0$. Indeed, the
indicator vectors of retained blocks each have coordinate
sum $\binom t2^2$. The desired vector has the same coordinate
sum and constant entries. A separating linear functional could
therefore be centered by subtracting the mean of its coefficients.
Positivity for every such score implies inclusion of the desired
vector in the convex hull, giving the law. Summing over all
extensions of a smaller block to a two-by-two block then gives
the lower marginals, since the selected sizes are fixed.
For instance a retained row pair and single column have exactly
$t-1$ retained extensions on the column side.

We may first obtain $F>0$ with both sizes at least $t$.
Thinning each side uniformly and independently to $t$ multiplies
the conditional expected score by a strictly positive factor
common to all blocks. Admissibility and retained signs persist.

## Two poles control different halves of the score

Group the $k$ poles into blocks of length $b=2$ or $3$.
For one block put $B=2^b$, and seek
$$
                        t=\lfloor s/B-32\sqrt s\rfloor .
$$
Choose the poles independently outside the original labels
and previously used poles. A coincidence within this block
will count as failure. Let $z_{\ell i}$ be the character at
label $i$ for pole $\ell$, multiplied by the requested sign.
Retain a label when all signs agree with their requests, so
$$
                     w_i=B^{-1}\prod_{\ell=1}^b(1+z_{\ell i}).
$$

First replace the $z_{\ell i}$ by independent fair signs and
denote expectation in this model by $\mathbb E_0$. The $w_i$
are independent Bernoulli variables of mean $1/B$. The score
has mean zero. Normalize its coefficients so $\mathbb E_0 F^2=1$,
possible since its multilinear polynomial is nonzero. In the
orthonormal basis for these indicators write
$$
 F=\sum_{S\ne\varnothing} a_S\prod_{i\in S}
                 \frac{Bw_i-1}{\sqrt{B-1}},\qquad \sum_S a_S^2=1.
$$
Each $S$ uses at most two rows and two columns. Test this score
against the polynomial
$$
 G=\sum_S a_S \prod_{i\in S\cap X}z_{1i}
                 \prod_{i\in S\cap Y}z_{2i}.
$$
The test ignores the third pole if present. Each factor of
$F$ in this basis has correlation $1/\sqrt{B-1}$ with a
single one of its signs. Orthogonality across labels gives
$$
 \mathbb E_0 G^2=1,\qquad
 \mathbb E_0 FG=\sum_S a_S^2(B-1)^{-|S|/2}\ge1/49 .
$$

Return to the actual poles and write $\mathbb E$ for expectation.
The expectation of any nonconstant squarefree sign monomial
of bounded degree differs from the independent model by
$O(1/\sqrt p)$. Use independence between poles and the
[complete tuple bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean)
on the distinct labels at one active pole. The excluded
values cost $O((n+k)/p)$, which is smaller. Since there are
$O(s^4)$ coefficients $a_S$ and their squared sum is one,
both $F$ and $G$ have coefficient absolute sum $O(s^2)$
in the sign monomials. Thus
$$
     \mathbb E F=o(1),\quad \mathbb E F^2=1+o(1),\quad
     \mathbb E FG\ge1/49-o(1)
$$
with errors $O(s^4/\sqrt p)=o(1)$.

The point of $G$ is that its degree is at most two **in
each pole separately**. For a polynomial $P$ of degree at
most two in the signs from one pole, we claim
$$
            \mathbb E P^4\le(81+O(s^4/\sqrt p))(\mathbb E_0 P^2)^2 .
$$
In the independent model the general inequality for degree
$d$ is $\|P\|_4\le3^{d/2}\|P\|_2$. Indeed, writing $P=A+zD$
in its last sign, expansion and Cauchy–Schwarz bound the
fourth moment by $(\|A\|_4^2+3\|D\|_4^2)^2$. Induct on the
number of signs with degrees $d,d-1$. To transfer the result,
the coefficient absolute sum of $P$ is $O(s)(\mathbb E_0 P^2)^{1/2}$
by counting the monomials. Expand the fourth power and use
the tuple estimate as above.

In particular $\|G\|_4\le9+o(1)$ under the actual poles.
Indeed write $G=\sum_I z_{1,I}P_I(z_2)$ where $z_{1,I}$
denotes the monomial for $I$. Apply the single-pole estimate
first conditionally on the second pole, then use
$$
 \left\|\sum_I P_I^2\right\|_2
   \le\sum_I\|P_I\|_4^2
   \le(9+o(1))\sum_I\mathbb E_0 P_I^2=9+o(1).
$$
Hölder and interpolation now give
$$
  1/49-o(1)\le\|F\|_1^{1/2}\|F\|_2^{1/2}\|G\|_4,\qquad
  \mathbb E F_+ \ge \frac1{2\cdot81\cdot49^2}-o(1).
$$
This avoids a direct comparison of the fourth moment of $F$,
which could cost $O(s^8/\sqrt p)$.

## Controlling the sizes and iterating

For either retained size $N$, expansion through eight labels
gives
$$
 \mathbb E(N-s/B)^8
     \le (105/256+o(1))s^4 .
$$
In the independent model the leading terms come from the
$105$ pairings, each contributing at most $s^4(1/4)^4$
since the single-label variance is at most $1/4$. Other
nonzero terms have at most three distinct labels. The error
on transferring the expansion is $O(s^8/\sqrt p)=o(s^4)$.
Hence the chance of either size being too small is at most
$32^{-8}+o(1)$. Repeated poles cost $O(1/p)$, and the
[conflict count](paley-square-cover.md#getting-the-three-maximal-cardinalities)
bounds the failure probability of admissibility for any
of the entire current grids by $O(s^4/\sqrt p)=o(1)$.
Cauchy–Schwarz bounds the lost positive expectation by
$32^{-4}+o(1)$, strictly below $1/(2\cdot81\cdot49^2)-o(1)$.
Thus there is a successful positive-score outcome.

Use the resulting law conditionally on all earlier choices.
The factors in (1) telescope through each block and a final
independent uniform thinning to $m$ on both sides. At every
step $\sqrt t\ge\sqrt{s/B}-50$ for large $s$ since
$16\sqrt B<50$. As $B\ge4$, the accumulated loss in
square-root coordinates is at most $50\sum_{j\ge0}2^{-j}=100$.
Condition (2) ensures all intermediate sizes and the final size
are at least $m$ for large $p$. Every integer $k\ge2$ is a
sum of twos and threes. For $k=1$, use two poles and discard
one, since $n/m$ tends to infinity.

## A sharp upper limit on the leading constant

For the converse, sign preservation forces one common
pole-sign word on all retained rows, since the column side
is nonempty. For fixed poles and word, expand the product of
the $k$ character sign indicators, omitting the poles. The
corresponding cell has size at most
$p2^{-k}+O(k\sqrt p)$ by the complete tuple bound, since
the sum of the absolute expansion coefficients is one.
For $c>(\alpha-\beta)/\log 2$ a uniform random $n$-set has
expected intersection with that cell at most $mp^{-\gamma}$
for some $\gamma>0$. By choosing the $m$ successful positions
in an ordered sample without replacement, the chance of
at least $m$ hits is at most $(e p^{-\gamma})^m$.
There are at most $(2p)^k$ pole and word choices. With
probability tending to one none works, even when the
choices can depend on the row set. Choose any disjoint
column set to finish the counterexample.

## The exact bias gain

Let $f(x,y)=\chi(x-y)$ on $X\times Y$, with mean $\mu$,
and let $Z$ be its mean on the selected $U\times V$.
Every inverted chart has this same $Z$. Put
$$
 \lambda=\frac{n-m}{m(n-1)},\qquad
 a=\frac{1-\lambda}{n^2},\qquad b=\frac{\lambda}{n}.
$$
A single edge has normalized weight $w_e=1/m^2$ when
selected and zero otherwise. Equation (1) gives
$\mathbb E Z=\mu$ and for $e=(x,y),d=(x',y')$,
$$
       \mathbb E(w_e w_d)
          =(a+b\mathbf1_{x=x'})(a+b\mathbf1_{y=y'}).
$$
Indeed $a=(m-1)/(mn(n-1))$ is the probability of including
two different rows divided by $m^2$, and $a+b=1/(mn)$ is
the corresponding quantity for one repeated row.

Write $F_e=f(e)-\mu$. Expanding the centered second moment
gives the exact identity
$$
 \mathbb E Z^2-\mu^2
  =ab\sum_x\Big(\sum_y F_{xy}\Big)^2+
    ab\sum_y\Big(\sum_x F_{xy}\Big)^2+
    \lambda^2(1-\mu^2).
$$
The constant term vanishes by centering and disjointness
gives $\sum_e F_e^2=n^2(1-\mu^2)$. In particular some
outcome has
$$
                     Z^2\ge\mu^2+\lambda^2(1-\mu^2).                 \tag{3}
$$

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPoleMarginals.lean)
checks the finite lower bound and selection in (3) given
the moment identities, including the fiber-square expansion
and centering. Existence of the arithmetic law and the
asymptotic estimates above are written arguments.

## Why iteration alone does not finish Paley

For $\mu^2=1$ every retained rectangle is monochromatic.
For $m=o(n)$ the guaranteed improvement in (3) has scale
$(1-\mu^2)/m^2$. A matrix with constant row and column
averages attains equality in the second-moment lower bound.
Further, the product of signs on any four-cycle is unchanged
under *any* common inversion, since each vertex factor occurs
twice. Equation (1) makes the average over distinct selected
four-cycles exactly the original distinct four-cycle average
in expectation. Thus extra charts by themselves do not
supply independent samples of that arithmetic statistic.
An upper bound on it for arbitrary parents remains open.
