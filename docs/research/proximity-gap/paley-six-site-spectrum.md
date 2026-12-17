# A six-site bound for the Mellin spectrum of a rectangle

Let $A,C$ be disjoint $N$-sets in the projective line over an odd prime
field, $3\le N$ and $4N^2\le p$. Write $\mu$ for the law of
$$
 X=\frac{(a-b)(r-s)}{(a-s)(r-b)}
$$
on uniform ordered distinct $a,r\in A$ and $b,s\in C$, interpreted
projectively. For any nonempty family $H$ of distinct multiplicative
characters of $\mathbb F_p^\times$ and any complex $|c_\theta|\le1$, put
$$
 f(x)=\frac1{|H|}\sum_{\theta\in H}c_\theta\theta(x),\quad
 t=\mathbb E_\mu|f(X)|,\qquad h=(p-1)/|H|.
$$
Then
$$
 \boxed{\quad t^{20}\ll N^{-2}+N^{-9}(h^4\log(2p)+h^6/p).\quad}       \tag{1}
$$
The phases and the family are arbitrary. In particular, the left side
controls the twentieth power of the mean of
$|\mathbb E W\theta(X)|$ over $\theta\in H$, for any fixed weight
$|W|\le1$ on ordered quadruples, by aligning the coefficients.

This is a written argument using the [rich projectivity
estimate](paley-rich-projectivities.md) and [Lewko's point-line
theorem](https://arxiv.org/pdf/2609.27023#page=2). The [finite probe](../../../scripts/probes/probe_paley_six_site_spectrum.py)
checks the six-site counting and samples the weighted inequalities
with floating-point complex arithmetic. The
[iterated estimate](paley-scaling-convolution.md) improves the
threshold for removing selected frequencies to $1/5$.

## Positivity before the six-site count

Set $K(x)=|H|^{-1}\sum_{\theta\in H}\theta(x)$.
Suppose $t>0$, set $S=\{x:|f(x)|\ge t/2\}$, and put
$b=f/|f|$ on $S$ and zero elsewhere. For independent $X,U$ of law $\mu$,
$$
 \begin{aligned}
 \mathbb E\mathbf1_S(U) |K(X/U)|
 &\ge \mathbb E\overline{b(X)} b(U) K(X/U)\\
 &= |H|^{-1}\sum_{\theta\in H}|\mathbb E\overline{b(X)}\theta(X)|^2
 \ge |\mathbb E\overline{b(X)} f(X)|^2\ge t^2/4 .
 \end{aligned}
$$
The penultimate step uses Cauchy on the character index. Hence
$\mathbb E\sqrt{|f(U)|}\,|K(X/U)|\ge (t/2)^{1/2}t^2/4$.

Condition on $a,b$ and take the nonnegative matrix
$$
 M_{(r,u),s}=\sqrt{|f(u)|}\,|K(X(a,r;b,s)/u)|,
$$
with $r,s$ sampled uniformly off their anchors and $u$ of law $\mu$.
Take two independent rows $(r_i,u_i)$ and two independent columns $s_j$.
Two applications of Cauchy give $\mathbb E\prod_{i,j} M_{(r_i,u_i),s_j}
\ge(\mathbb E M)^4$ for fixed anchors. Average and use Jensen. The
events $r_1=r_2$ and $s_1=s_2$ together cost at most $2/(N-1)$.
Consequently for a uniform distinct sextuple and independent $u_1,u_2$,
$$
 t^{10}\ll N^{-1}+
 \mathbb E\prod_i |f(u_i)|\prod_{i,j}|K(X_{ij}/u_i)|,                 \tag{2}
$$
where $X_{ij}=X(a,r_i;b,s_j)$.

## The scaled collinear triple

Send $a,b$ to $\infty,0$, respectively. In the resulting chart
$X_{ij}=1-s_j/r_i$. The array determines the projective orbit of the
ordered sextuple, since we can scale to $r_1=1$ and recover both columns
and then $r_2$. For fixed $u_1,u_2\ne0$ the three ordered points
$$
 (1/u_1,1/u_2),\quad (X_{11}/u_1,X_{21}/u_2),\quad
 (X_{12}/u_1,X_{22}/u_2)
$$
are collinear. Their first coordinates are pairwise distinct, as are
their second coordinates. The ordered triple determines both scalings
and the entire array.

Write $P$ for the array law. Its collision probability is $O(N^{-5})$.
Indeed, equality of two arrays requires a unique projectivity on the
six sites. On the grid $(A\cup C)^2$ of $4N^2$ points, at most
$O(N^6/k^5)$ maps have at least $k$ hits for $140<k\le2N$, by the
rich projectivity estimate. The sum of the sixth falling factorial
of hits is $O(N^7)$ by dyadic summation, using the count of at most
$(2N)^6$ ordered triple matches at bounded occupancy. Divide by
$(N)_3^4$. The identical fourth falling factorial argument gives
$\sum\mu^2\ll N^{-2}$. Moving infinity off the union is harmless.

Cauchy in (2) over arrays and scalings now bounds the square of the
expectation there by $O(N^{-9})$ times the weighted count of collinear
triples, using the squared norm of $P\otimes\mu\otimes\mu$. For the
first point each coordinate $z$ carries weight $|f(1/z)|^2$, and for
the others it carries $|K(z)|^2$.

## Weighted incidence bound

Independently include each nonzero field element $z$ in a random set
with probability $\max(|f(1/z)|^2,|K(z)|^2)$. Use two independent such
sets for the two coordinate axes. The expected number of ordered
distinct collinear triples in their grid dominates the weighted count
since the three coordinates on each axis are distinct. Each set has
expected size at most $2h$ by Parseval.

For a grid of maximum side size $d\ge1$ the number of ordered distinct
collinear triples is $O(d^4\log(2p)+d^6/p)$. Indeed lines with at most
$4+4d^2/p$ points contribute $O(d^4(1+d^2/p))$ by counting ordered
pairs. Above this cutoff, applying Lewko's theorem to the $k$-rich
lines and absorbing the linear line term and density term gives
$O(d^4/k^3+d^2/k)$ such lines. Sum dyadically up to $d$.
For $j=4,6$ we have $\mathbb E d^j\ll h^j$ by expanding ordinary powers
in falling factorials and using independence and $h\ge1$.
This proves (1) after squaring (2).

## A lower threshold for deleting strong characters

Let $H$ consist of all characters whose phase matrix on $A\times C$
has operator norm at least $\delta N$. Work in a finite chart, which
only changes unit row and column factors. For $\delta^4\ge4/N$ the
[four-cycle expansion](paley-active-pair-types.md) gives
$\mathbb E_\mu\theta(X)\ge\delta^4/2$ throughout $H$. Take $c_\theta=1$
in (1). When $N^{-2}=o(\delta^{80})$ this gives
$$
 |H|\ll pN^{-9/4}\delta^{-20}(\log(2p))^{1/4}
       +p^{5/6}N^{-3/2}\delta^{-40/3}.                             \tag{3}
$$
In particular for fixed $0<\gamma<5/18$,
$N\ge p^{2/9+\gamma}$ and $\delta=p^{-\gamma/100}$,
$|H|/\sqrt p\ll p^{-\gamma}$. Thus deleting these characters in the
[mixed-ratio Jacobi identity](paley-mixed-ratio-spectrum.md) costs
$O(p^{-\gamma})$ by the absolute Jacobi bound. The same is true for
the [elliptic trace correction](paley-principal-square.md) by its
Mellin bound (6). Both errors are uniform even pointwise in the ratio,
hence valid on every restriction. This improves the balanced threshold
$1/4$ for this deletion step. A signed sum over the remaining weak
phase matrices is still required for unrestricted Paley cancellation.

## Arbitrary sets of more than square-root many frequencies

Bound (1) holds unchanged for the law of $Y=1-X$. In fact,
$$
 Y=\frac{(a-r)(b-s)}{(a-s)(b-r)}.
$$
Fix the ordered distinct anchors $a,r\in A$ and use $b,s\in C$ as
row and column. Take independent uniform draws on $C$ for the two
variables, setting the matrix entry to zero on $b=s$. Its mean gains
the factor $(N-1)/N$ relative to the original conditional mean over
distinct pairs. In the fourfold product, every collision between a
row and a column now gives zero. Equal rows or equal columns cost
at most $2/N$. For $N\ge4$ the remaining sextuple is uniform on
$(N)_2(N)_4$ choices after conditioning on distinctness. The same
array and the same two collision bounds apply, since $Y=1-s/b$
in the chart taking $a,r$ to $\infty,0$, and all six sites belong
to the union. The case $N=3$ is absorbed by the first term of (1).

For either $Z=X$ or $Z=Y$ and $|d_\theta|\le C/\sqrt p$, let
$s=|H|/\sqrt p$. Applying (1) with $c_\theta=\sqrt p\,d_\theta/C$
gives
$$
 \left(\mathbb E\left|\sum_{\theta\in H} d_\theta\theta(Z)\right|\right)^{20}
 \ll_C s^{20}N^{-2}+p^2 N^{-9}(s^{16}\log(2p)+s^{14}).
$$
Consequently if $N\ge p^{2/9+\gamma}$ for fixed $0<\gamma<5/18$,
**any** set of at most $p^{1/2+\gamma/10}$ frequencies contributes
$O_{C,\gamma}(p^{-1/45}+p^{-\gamma/3})$ in mean absolute value.
Indeed the first term on the right is at most $p^{-4/9}$ and the
others total $O(p^{-37\gamma/5}\log(2p))$. Including the logarithm,
the resulting bound is $O_C(p^{-1/45}+p^{-37\gamma/100}(\log(2p))^{1/20})$.
This applies to arbitrary subsets of the weak terms in both
the Jacobi expansion at $Y$ and the elliptic correction at $X$.
It allows weights of modulus at most one on the original quadruples.
Renormalizing a restriction costs the reciprocal of its fraction.

## Sharpening the diagonal loss

In (1) one may replace $N^{-2}$ by $N^{-4}$, for both $X$ and $Y$.
In the matrix argument let $m$ denote the mean of the entries including
the anchor average. For $Y$ this includes the zeroed diagonal, so in
both cases $m\gg t^{5/2}$. Write $L=N-1$ for $X$ and $L=N$ for $Y$.
Keep the original normalization and insert indicators of distinct rows
and of distinct columns. First, for one row including its scaling, of
mean $d$, the average product at two columns, with the distinctness
indicator, is at least $d^2-d/L$ since an entry lies in $[0,1]$.
Averaging over the row and anchors gives a quantity $e\ge m^2-m/L$.
Next, for fixed anchors and columns, take each unscaled row's product
averaged over its scaling, including the column distinctness indicator.
These $L$ numbers again lie in $[0,1]$. The same argument on rows,
followed by averaging, gives a fourfold expectation with both indicators
at least $e^2-e/L$. When $m\ge 4/\sqrt L$, this is at least $m^4/8$.
Otherwise $t^{20}\ll m^8\ll N^{-4}$. For $Y$ the zeroed diagonal already
removes cross collisions. Thus the distinct sextuple proof gives the
claimed refinement.

In the arbitrary-frequency estimate the first term becomes
$s^{20}N^{-4}$. At $N\ge p^{2/9+\gamma}$ one can now take
$s\le p^{\gamma/3}$, since this first term is at most
$p^{-8/9+8\gamma/3}\le p^{-4/27}$ and the remaining terms total
$O(p^{-11\gamma/3}\log(2p))$. The resulting bound in mean absolute value
is $O_C(p^{-1/135}+p^{-11\gamma/60}(\log(2p))^{1/20})$.

## The collinear encoding in Lean

[PaleyScaledTriples](../../../ArkLib/Research/ProximityGap/Frontier/PaleyScaledTriples.lean)
uses the reciprocals of the row scalings and the normalized second row.
It gives a left inverse to the encoding and proves collinearity and
distinctness along both axes. The estimates for incidences and the
sums over characters remain written arguments.
