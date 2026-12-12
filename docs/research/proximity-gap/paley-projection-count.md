# How many projections can reproduce one rectangle?

A [projection estimate](paley-paired-arrangement.md) gives cancellation
against every adaptive partner outside a small exceptional set of
coefficients. A natural proposal is to start with a bad rectangle,
choose a lift depending on it and reproduce the rectangle so often
that some copy must have a good coefficient. A projectivity applied to
both sets preserves the normalized operator norm, since the difference
of two transformed labels is the original difference times two vertex
factors and a common scalar. Here the transformations can vary freely
with the coefficient.

The supply of such copies is too small for this argument. First we
give a moment bound for arbitrary sets. Then we show that a restriction
retaining the bias can have at most $d$ full projective copies in
distinct homogeneous directions in dimension $d$. This number is sharp.
We also treat arbitrary prescribed offsets.

The [Lean lemmas](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProjectionCount.lean)
prove the reciprocal root bound with arbitrary level and the underlying
finite double count. The geometric and asymptotic arguments below are
written proofs. The [probe](../../../scripts/probes/probe_paley_projection_count.py)
checks small cases by enumeration.

## Counting copies of any prescribed set

Let $d\ge2$, $k=d+2$, $X\subseteq\mathbb F_p^d$ of size $m>0$ and
$U\subseteq\mathbb F_p$ of size $M>0$. Prescribe any $g:X\to\mathbb F_p$.
For $v\in\mathbb F_p^d$ put $f_v(x)=g(x)+v\cdot x$ and write
$$
 \rho=\max_{\Pi\text{ affine hyperplane}} |X\cap\Pi|/m,\quad
 a_v=\max_y\Pr_X[f_v=y],\quad
 q_v=\max_{h\in{\rm PGL}_2(\mathbb F_p)}\Pr_X[f_v\in h(U)] .
$$
Only finite images count. Write $(M)_k$ for the number of ordered
distinct $k$-tuples from $U$. Then
$$
 \sum_v(a_v-\rho)_+^{d+1}\le1,\qquad
 \sum_v(q_v-(k-1)a_v-\rho)_+^k\le(k+1)(p-1)(M)_k.                 \tag{1}
$$

Indeed, draw $d+1$ independent uniform sites of $X$. For a particular
$v$, require that they all lie in a chosen largest fiber and be
affinely independent. At each step the previous affine span costs at
most $\rho$ in probability. Any successful tuple determines $v$
uniquely by subtracting the first equation from the others.

Next draw $k$ sites. For each $v$ choose a maximizing $h$. Require all
images to lie in $h(U)$ and be distinct, and the first $d+1$ sites to
be affinely independent. Previously used images cost at most
$(k-1)a_v$ at each step. This gives the second left side as a lower
bound on the expected count of successes.

Fix the sites $x_i$ with that independence and distinct labels $u_i$
in $U$. Choose a nonzero affine dependence $\lambda$ on the sites.
Write a nonaffine projectivity as $h(u)=b+c/(t-u)$ with $c\ne0$.
For fixed $c$, the equations $f_v(x_i)=h(u_i)$ imply
$$
 \sum_i\frac{\lambda_i}{t-u_i}=\frac{\sum_i\lambda_i g(x_i)}{c}.
$$
Clearing the denominators gives degree at most $k$ and evaluation at
a label with nonzero coefficient shows the polynomial is nonzero.
There are at most $k$ finite poles to try and one additional chart
$h(u)=b+cu$. For each choice the first $d+1$ equations determine
$v,b$ uniquely. Summing over the scales and labels proves (1).

In particular for $\kappa\ge4k\rho$ the number of $v$ with $q_v\ge\kappa$
is at most
$$
 (4k/\kappa)^{d+1}+(2/\kappa)^k(k+1)(p-1)(M)_k.                  \tag{2}
$$
Split at $a_v=\kappa/(2k)$ in (1).

## The comparison with the Gram moment

Assume $\rho\le p^{-\tau}$ for some fixed $\tau>0$.
For $2r>d+1$ and $2r\tau/k\ge(d+1)/2$, the projection estimate gives
$$
 \sum_v V_{r,2}(v)\ll_{d,r}p^{(d+3)/2}.
$$
Suppose a repeated copy on fraction $q$ of the rows and $b$ columns
has operator norm at least $\theta\sqrt{qmb}$. The Gram estimate
certifies
$$
 V_{r,2}(v)\ge b^2(q\theta^2-1/b)_+^{2r}.
$$
For an embedding of the row labels into $h(U)$, this lower bound
is at most $b^2 q_v^{2r}$, even at $\theta=1$. We allow a different
copy and partner at each $v$. The estimate still applies if the
embedding reuses labels.

For $2r\ge k$, (1) and the power sum inequality give
$$
 \sum_v q_v^{2r}\ll_{d,r}p^d\rho^{2r}+1+p(M)_k .
$$
Indeed split $q_v$ into at most $k\rho$, $(k-1)(a_v-\rho)_+$ and
the remaining positive part in (1). If $M\le p^\alpha$, $b\le p^\beta$
and
$$
                 (d+2)\alpha+2\beta<(d+1)/2,
$$
the sum of these certificates is $o(p^{(d+3)/2})$ for fixed sufficiently
large $r$. In dimension three this includes equal exponents below
$2/7$. For each fixed $\alpha<1/2$ and $\beta\le1$ it holds in all
sufficiently large fixed dimensions. This comparison concerns one
embedding certificate per vector. Additional contributions to the
moment could change the comparison.

## Retaining bias with very few copies

Let $A,B\subseteq\mathbb F_p$ have sizes at least $p^\alpha$ for fixed
$\alpha>0$. Take $0<\gamma<\alpha/(d+2)$. There exist restrictions
$U\subseteq A$, $W\subseteq B$ of size $\lfloor p^\gamma\rfloor$ such
that the absolute mean of $\chi(u-w)$ is at least the original absolute
mean minus $O(p^{-5})$. The following conclusions hold for either
restricted set, simultaneously for **every** lift.

In the homogeneous case $g=0$, fix one representative $v$ per
projective direction. Write $q_{v,h}=\Pr_X[v\cdot x\in h(U)]$.
For any family $\mathcal F$ of distinct pairs $([v],h)$,
$$
 \sum_{\mathcal F}q_{v,h}
 \le d+C\rho^{1/(d+1)}|\mathcal F|.                              \tag{3}
$$
Here and below $C$ can depend on $d,\alpha,\gamma$. If
$\rho\le p^{-\tau}$, arbitrary fixed offsets satisfy, for every
$T\subseteq\mathbb F_p^d$,
$$
 \sum_{v\in T}q_v\le d(p-1)+1+C p^{-\tau/(2d+3)}|T|.             \tag{4}
$$

### The restriction

Require the following property through $k=d+2$ terms. For any
$r\le k$, any partition $\pi$ of $r$ indices into $t$ groups, any
nonzero $\lambda_i$ and projectivities $h_i$, consider
$$
             \sum_{i=1}^r\lambda_i h_i(Z_{\pi(i)}).
$$
If this rational function is nonzero, all its zero tuples on distinct
labels of $U$ away from the poles must meet some fixed set of at most
$kK$ labels depending on the expression. Here $K$ is a constant.

To see this, take a uniform restriction of $A$ of size $n=\lfloor
p^\gamma\rfloor$. Clearing denominators leaves a nonzero polynomial
of degree at most $k$, with at most $k|A|^{t-1}$ zeros on $A^t$ by
the polynomial grid bound. The probability of $K$ pairwise disjoint
zero tuples with distinct entries is at most
$(k n^t/|A|)^K$ by sampling without replacement. There are
$O_k(p^{4k})$ expressions. Choose $K>(4k+5)/(\alpha-k\gamma)$
and take the union of a maximal disjoint family for each expression.
This proves the desired property except with probability $O(p^{-5})$.

Restrict $B$ independently. Orient the character by the sign of the
original mean. The expected oriented mean is unchanged. Conditioning on
both successes decreases it by at most $O(p^{-5})$, proving existence.

### Common support

Take $d+1$ different pairs. Their supports intersect in at most
$O(\rho m)$ sites. Indeed, choose a minimal linear dependence
$\sum_i\lambda_i v_i=0$ among the representatives. Every site in
the intersection supplies uniquely determined finite preimages
$u_i\in U$ with $v_i\cdot x=h_i(u_i)$. Group equal labels. A nonzero
rational expression as above forces some label into a bounded set,
so the sites lie on boundedly many hyperplanes. There are boundedly
many groupings.

For a rational identity with several groups, each group's sum is
constant because the variables are independent. The corresponding
proper subsum of the vectors is nonzero by minimality, again giving
a hyperplane. With just one group, the simple poles on the projective
line must cancel. Two projectivities with the same pole satisfy
$h_i=a h_j+b$, $a\ne0$, giving $(v_i-av_j)\cdot x=b$. If the
coefficient vanishes the representatives coincide and $a=1$. Then
the equation is inconsistent or the pairs coincide.

Write $D(x)$ for the number of incidences with $\mathcal F$. Counting
ordered distinct tuples gives
$$
 \mathbb E_X (D-d)_+^{d+1}\le\mathbb E_X(D)_{d+1}
                    \ll \rho|\mathcal F|^{d+1}.
$$
Taking the power mean proves (3). The same proof applies in dimension
$d+1$ because the restriction allowed $d+2$ terms.

### Offsets and sharpness

Set $\xi=p^{-(d+2)\tau/(2d+3)}$. From the graph $(x,g(x))$ remove
successive hyperplane sections containing at least $\xi m$ remaining
points, until none remain. Such sections cannot be vertical since
$\xi>\rho$. On each removed piece, $g(x)=a\cdot x+b$ and the original
hyperplane concentration relative to that piece is at most $\rho/\xi$.
Group the nonzero $v+a$ into at most $p-1$ classes, each using distinct
projective directions. Absorb the scalar and translation into $h$.
Using (3) in each class and allowing one constant projection gives
$d(p-1)+1+O((\rho/\xi)^{1/(d+1)}|T|)$ on that piece.

A remaining fraction $w>0$ has graph concentration at most $\xi/w$.
The vectors $(v,1)$ have distinct directions in dimension $d+1$.
Use (3) there. Weighting by $w$ costs at most
$(d+1)w+O(\xi^{1/(d+2)}|T|)$. Adding the other pieces with their
original weights proves (4).

For sharpness choose distinct $c_2,\ldots,c_d$ outside $U\cup W$ and set
$$
 X=\{(u,(u-c_2)^{-1},\ldots,(u-c_d)^{-1}):u\in U\}.
$$
Every hyperplane meets this set in at most $d$ points by clearing
denominators and evaluating at the poles. Each coordinate supplies
a full copy. With $g=0$, including all nonzero multiples and the
constant projection gives $d(p-1)+1$ coefficient vectors with $q_v=1$.
For $\rho\le p^{-\tau}$ the integer bounds from (3) and (4) give
at most $d$ homogeneous directions and at most $d(p-1)+1+o(p)$
vectors with arbitrary offsets.

Finally choose $0<c<\tau/(2d+3)$ and $2rc>d-1$. Apply (4) to the
vectors with $q_v\ge p^{-c}$, absorbing its error into the left side.
The remaining vectors contribute at most $p^{d-2rc}$. Thus
$\sum_v q_v^{2r}\le d(p-1)+1+o(p)$. Amplification by such copies
alone cannot force a contradiction with the projection estimate for
small equal-size restrictions. This leaves open how to exploit the
actual character values at the exceptional coefficients.

## Exact full coverage with several maps per coefficient

For the same restrictions there is a sharper result than (4).
Let $L\ge1$ be an integer, and choose up to $L$ projective images of
$U$ separately for each coefficient vector. For **arbitrary offsets**,
if $\rho L^{d+2}=o(1)$, at most $d(p-1)+1$ vectors can map all of $X$
into the respective unions, for sufficiently large $p$. Thus the
reciprocal construction above is optimal even with this extra freedom.

Suppose more vectors give full coverage. At each row select one
witnessing map and its label per vector. Fix $d+2$ distinct vectors
from the family. A witness group is specified by the label and the
pole on the projective line. We will cover the rows by
$O(L^{d+2})$ affine hyperplanes in the original space.

First consider rows where all $d+2$ groups are different. Fix the
chosen maps, at most $L^{d+2}$ possibilities, and choose a minimal
affine dependence on the vectors. It eliminates $g(x)$ as well as
$x$, leaving an equation $\sum_i\lambda_i h_i(u_i)=0$. Partition
the participating indices by equality of their labels. Within each
part all poles are different, so its rational sum is nonconstant
by its poles. The restriction property puts one label in a bounded
set. If there is another part, apply the same property again after
substituting this label. A constant term can be absorbed by translating
one remaining projectivity. Since each remaining part is nonconstant
the new equation is still nonzero. Now at least two outputs are fixed
up to boundedly many choices, including when all labels were equal.
Subtracting their equations gives a hyperplane since the vectors differ.

Otherwise choose two vectors $v,w$ from the fixed list with witnesses
in the same group, at cost $O(L^2)$ choices including the maps.
Write $h_v=a h_w+b$. We have
$$
            (1-a)g(x)+(v-aw)\cdot x=b.
$$
If $a=1$ this gives a hyperplane directly. Otherwise on these rows
$g(x)=b/(1-a)-c\cdot x$, where $c=(v-aw)/(1-a)$.
The directions of $v-c,w-c$ coincide and both are nonzero.
Choose $d$ further vectors in the full-coverage family, one at a time,
avoiding the lines through $c$ already used. At every step at most
$d(p-1)+1$ vectors are excluded. The choices depend on $c$ and the
family, independently of the row. For each choice of their witnessing
maps, at most $L^d$ possibilities, absorb the common translation and
direction scales into the maps. The [common support argument](#common-support)
on the resulting $d+1$ distinct homogeneous directions puts all such
rows on boundedly many hyperplanes.

This proves the stated cover and forces $1\ll\rho L^{d+2}$,
a contradiction. The argument uses full coverage when choosing
the additional directions. It does not imply the same statement
for arbitrary partial copies.
