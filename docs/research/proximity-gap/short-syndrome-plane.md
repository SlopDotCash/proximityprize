# Short syndromes on a terminal plane

At $n=2^{30}$ and half rate, through **375,368,748 errors**, a list
overflow at any budget $B\ge250$ can be detected on a **line flat**,
under the [syndrome depth criterion](syndrome-depth.md). This is a
restriction on possible witnesses. It does not prove safety at those
radii. The support-count arguments work on arbitrary injective grids.

## Descending by coordinate cuts

Let $H$ be a parity check of rank $r=n-k$, $D=r+1$, $K=k-1=n-D$.
Work at radius $e<r$. A flat is an intersection of column spans
$W_J$ with $|J|\le e$. For each minimal support $J$ spanning the
nonzero flat $X$, injectivity of $H_J$ gives a unique linear section
$F:X\to\mathbb F_q^n$ supported on $J$, with $HF=\mathrm{id}$.
Conversely the exact support of any such section of size at most
$e$ is minimal. We count these sections. For example, when
$\binom{B+1}2<q$, any $B+1$ sections give that many distinct errors
on some syndrome by avoiding their pairwise coincidence spaces.
Conversely intersect the support spans of the errors in a list.
They remain minimal there, also for interleaved errors by considering
all syndrome components. A scalar witness can be repeated.

Suppose there are at least two sections. Cut $X$ by the kernel of
any active coordinate $F_a$. This is the flat
$X\cap W_{J\setminus\{a\}}$ by uniqueness. If all restrictions are
distinct, descend without loss. Stop on a line or when every such
hyperplane has a collision. Put $s=D-e$ and $h=2e-D$. Distinct
sections have support union of size at least $D$ by minimum
distance. A common restriction therefore has support size at most
$h$, and each colliding section loses at least $s$ coordinates.
If $3e<2D$, a common restriction and any other restriction have
combined size below $D$, so all sections coincide there. This is
impossible on two distinct hyperplanes, which exist since the
coordinates of an injective section span the dual.

Now assume $4e<3D$. Since $2h<D$, each cut has at most one
nonsingleton collision class. The short sections on two different
hyperplanes agree on the intersection by the same distance argument.
In dimension at least three choose cuts with three independent
normals. Glue the first two short sections on their sum $X$.
The third agrees there because its intersections with the first
two span it. Every active coordinate survives on at least two of
the three hyperplanes, so this section has support at most
$3h/2<e$. It is therefore among the sections counted. It collides
on each cut and loses three disjoint sets of at least $s$ sites,
contradicting $3s>e$. **Dimension at most two always suffices**
in this range.

## Three short supports

In a terminal plane let $M\ge2$ be the number of distinct coordinate
kernels. On line $i$ let $C_i$ be its collision class and $T_i$ the
support of its common restriction. No class includes every section,
since a collision on any other line would then identify two sections.
Comparing with a section outside the class gives $s\le |T_i|\le h$.
In fact each outside section has at least $D-|T_i|\ge2s$ active
coordinates outside $T_i$ on that line.

Any three distinct $T_i$ cover at least $D$ sites. Choose a nonzero
syndrome on each line. Their dependence, with all coefficients nonzero,
gives a codeword by combining the three corresponding short errors.
If zero, they extend linearly to one section of the plane. The same
$3h/2$ and $3s$ contradiction applies. Thus the codeword is nonzero.
In particular, for any $m$ chosen directions, writing $j_a$ for the
number of their short supports missing site $a$ gives
$$
 \sum_a j_a\ge m(n-h),\qquad
 \sum_a\binom{j_a}3\le K\binom m3.                              \tag{1}
$$
For all the numerical tests below $e$ can be an upper bound on the
actual radius. First apply descent and the three-support argument
at the actual radius, then relax the sizes to the displayed bounds.

## Basic test

Write $t=n-e$, $b=e-2s$. A section of support size $w$ outside
all classes loses at most $w-2s$ sites on each direction. These
losses partition its support, so $w\le M(w-2s)$ and $e\le Mb$.
If $(m-1)b<e$ and $M<m$, the classes cover all sections.

If $M\ge m$, take any $m$ classes. A section outside them has at
least $2s$ active sites outside each of their short supports.
Pad its support to size $e$. At least $2sm$ missing incidences
fall inside the padded set. Let
$P(N,L)=N\binom a3+c\binom a2$ for $L=aN+c$, $0\le c<N$.
This minimizes the summed triple count by balancing integer loads,
since first differences are nondecreasing. If $2st\ge Ke$, then
$2sm/e\ge Km/t$. Reducing total load to $m(n-h)=2sm+Km$ while
keeping at least $2sm$ inside, then moving excess inside load to
the outside, cannot increase the balanced minimum. Thus (1) implies
$$
               P(e,2sm)+P(t,Km)\le K\binom m3 .
$$
A strict reverse inequality shows that at most $m$ classes suffice
to cover every section.

Within a class choose $t$ zero coordinates per section outside its
short support. Two sections have at most $K$ common zero coordinates.
Counting pairs by site and applying Cauchy–Schwarz on at most $n-s$
sites gives class size at most $\lfloor(n-s)s/(t^2-K(n-s))\rfloor$
when the denominator is positive.

| Rate at $n=2^{30}$ | Errors through | $m$ | Triple excess | Terminal cap |
|---|---:|---:|---:|---:|
| 1/2 | 371277611 | 10 | 606 | 250 |
| 1/4 | 575218834 | 6 | 536871010 | 48 |
| 1/8 | 697932186 | 4 | 8 | 24 |
| 1/16 | 754974720 | 4 | 234881036 | 16 |

## Stronger half-rate test by simultaneous projections

Take $e=375368748$. Already $P(n,29(n-h))>K\binom{29}3$, so
$M\le28$. Use all $m=M$ directions. On a class of size $c$ with
$z=|T_i|$, each coordinate in $T_i$ has fixed nonzero restriction
on line $i$. Its functional is determined by its kernel among
$m-1$ other lines. Thus at each such site at least
$c^2/(m-1)-c$ ordered distinct pairs agree as functionals.
Together with the zero sites above this gives
$$
 c^2t^2/(n-z)-ct+z(c^2/(m-1)-c)\le Kc(c-1).
$$
Indeed two distinct sections agree as functionals at at most $K$
sites by evaluating at a syndrome where they differ. Consequently
$$
 c\le f(z)=\frac{s+h/(m-1)}{t^2/(n-z)+z/(m-1)-K}.
$$
The denominator $u$ is positive at $s$ and increasing. This upper
bound decreases convexly, since $u'^2-uu''/2>0$ by expansion and
$K>h/(m-1)$. For $m\le7$ the basic loss argument applies and
$mf(s)<251$. Otherwise put $a_0=\lfloor m(n-h)/n\rfloor$.
Each additional missing incidence in (1) costs at least
$\binom{a_0}2$ in the balanced minimum. Thus
$$
 \sum_i(h-|T_i|)\le R=
 \frac{K\binom m3-P(n,m(n-h))}{\binom{a_0}2}.
$$
By the chord of $f$, the union of the classes has size at most
$C=\lfloor mf(h)+(f(s)-f(h))R/(h-s)\rfloor\le130$.

If there were at least 251 sections, choose $l=251-C$ outside all
classes. Pad each support to $e$ and assign every added site any
kernel label among the $m$ lines. Its projected support on line
$i$ is the padded set minus sites labeled $i$, so it contains the
true projected support. Let $p_a$ be the fraction of chosen sections
active after padding at site $a$, and $p_{ai}$ the corresponding
projected fractions. Then $\sum p_a=e$, $\sum_i p_{ai}=(m-1)p_a$.
Each projection has at least $2s$ sites outside $T_i$, giving
$$
 \sum_a p_a\min(j_a,m-1)\ge 2sm .
$$

Two chosen projections on the same line are distinct, so their
support union has size at least $D$. Across all directions each
section has total projected size $(m-1)e$. Thus summed intersections
of a distinct pair are at most $2(m-1)e-mD=mh-2e$.
Including equal pairs and applying Cauchy–Schwarz gives
$$
 \sum_a p_a^2\le\frac m{(m-1)^2}\sum_{a,i}p_{ai}^2
 \le Q=\frac{m[(l-1)(mh-2e)+(m-1)e]}{l(m-1)^2}.
$$
For each $m=8,\ldots,28$ the verifier supplies rational
$(b,c,a,g)$ with $c,a,g>0$. Put
$$
 R_*=\min_{0\le j\le m,\ j\text{ integral},\ 0\le x\le1}
 \left[\binom j3-aj-(b+c\min(j,m-1))x+gx^2\right].
$$
Evaluate at the clipped quadratic vertex. Summing at $j_a,p_a$
and applying (1) would require
$$
 nR_*+be+am(n-h)+2csm-gQ\le K\binom m3.
$$
Every row gives the strict reverse inequality. Thus descent from
any list of more than 250 sections reaches a line without loss.

## A small obstruction

For $n=8,k=1,e=6$, syndromes are received words modulo constants.
Eligible spans impose equality outside their supports. Pair equalities
are available, so flats correspond to partitions into blocks of
equal coordinates. A partition with $b$ blocks has dimension $b-1$
and one minimal support per block of size at least two, its complement.
A line has at most two such supports while four pairs give four.
This concerns lines that are flats, not arbitrary one-dimensional
subspaces of a larger flat.

For $p=3\cdot2^{128}+25\cdot2^{68}+1$ the budget is three. The
[verifier](../../../scripts/probes/short_syndrome_plane.py) checks
$3^{(p-1)/2}=-1\bmod p$. Every prime divisor therefore has
multiplicative group order divisible by $2^{68}$, so $p<2^{136}$
forces primality. The field admits an eight-point cyclic grid.
Five errors allow at most two constants, and at six errors four
are attainable. Thus the line-only test can miss the first failure.

~~~sh
python3 -B scripts/probes/short_syndrome_plane.py
~~~
