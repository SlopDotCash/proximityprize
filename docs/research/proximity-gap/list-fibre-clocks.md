# What the time to interpolate reveals about the domain

## The two scales

Use the [eighth-rate setup and parameter extraction](list-projective-blocks.md).
The grid is $\mu_n$, $n=256h=2^{30}$, after rescaling an arbitrary smooth
coset. The prime satisfies the sponsor bounds. Let $M$ distinct scalar
polynomials of degree below $32h$ have at least $34h$ agreements each
with arbitrary data. Suppose
$$
 M\ge B=154095187621958656428822154526901524485.
$$
Write $d$ for the index of the field generated over the algebraic closure
by ratios of differences from one member. A constant field is impossible
since a line contains at most 112 such messages. Write $R$ for a generator.

**Theorem.**

1. Without a bound on the number of directions, $32h/37<d<h$ is
   impossible. Thus $d>32h/37$ forces the degree-$h$ classification
   of the earlier note.
2. If at most 512 projective evaluation directions on the differences
   remain after deleting at most $20h$ sites and ignoring zero rows,
   then $d=h$ or $h/2$. After changing the coordinate on the target,
   $$
     R=X^d\quad\text{or}\quad R=X^{d/2}+cX^{-d/2},
         \qquad c\in\mu_{2n/d}.
   $$

This still allows an arbitrary received word on either quotient.
There is no bound here for all lists at $34h$ hits.

### Motivation

A parameter of degree $d$ can hide as many as $d$ physical observations
behind one interpolation constraint. The usual interpolation count
loses track of the number actually hidden. There are two sources of
information about that number.

* On a multiplicative grid, equal values give points of the curve
  $R(x)=R(y)$ with both coordinates roots of unity. A component with many
  such points must be accounted for in a collision count. Even the
  simplest components have content. Together they form a group acting
  on the entire grid, so the size of their contribution is quantized.
* For a given message, start one clock at each hit and wait for the
  first $q+1$ distinct observations, enough to determine its polynomial
  in the parameter. The time needed depends on the distribution of hits.
  Summing the density of that time lets a list containing both diffuse
  and concentrated messages use one and the same counting argument.

The first observation supplies a second moment. The second turns this
moment into a bound on the list. It is important that the clocks use
the *physical* hits of the particular message. A fibre may contain many
different received symbols.

## 1. Collisions outside the symmetry group

Put $t=d/h<1$. Let $\Gamma$ consist of the transformations
$X\mapsto aX,a/X$ with $a\in\mu_n$ that fix $R$. Put $s=|\Gamma|/h$.
Then $sh$ is a power of two dividing $d$, since the transformations
belong to a group of order $2n$ and the degree over their fixed field
is $|\Gamma|$.

The number of ordered pairs in the grid with $R(x)=R(y)$ and
$y\notin\Gamma x$, divided by $h^2$, is at most
$$
 W(t,s)=\frac{512}{7}(t-s)+34(t-s)^2. \tag{1}
$$

Indeed, every irreducible component of the correspondence has equal
projection degrees $a$, by computing the degree of $R(x)=R(y)$ on its
normalization. Their sum is $d$ by separability. Components with
collinear monomial support are binomial in the torus, by factoring
a univariate Laurent polynomial over the algebraic closure. Equality
of projection degrees and irreducibility force $y=cx$ or $y=c/x$.
Those meeting the grid give exactly $\Gamma$.

On any remaining component the normalization has genus at most
$(a-1)^2$ by the bidegree genus formula. The zeros and poles of the
coordinates comprise at most $4a$ places. Thus the logarithmic Euler
characteristic $2g-2+|S|$ is at most $2a^2$. Put $u=x^n,v=y^n$.
The degree of the map to the normalization of the image is the size
of the stabilizer of this component under $\mu_n^2$, by the Kummer
extension or by taking a generic fibre of coordinatewise powering.
This size is at most $2a^2$. A stabilizing translation must multiply
the irreducible polynomial by a scalar and hence be annihilated by
two independent differences of exponents in the $a$-square. The
absolute determinant, at most $2a^2$, bounds the order of their
common kernel by integer diagonalization.

Consequently both functions on the image have degree at least
$n/(2a)>5$. Apply the [Wronskian inequality and Kummer pullback](quarter-split-wronskian-suborbits.md)
with exponents zero through five in each variable. Its independence
condition holds by the preceding degree bound and the characteristic
condition follows from $10na<p$. With $35$ nonconstant monomials the
number of places above grid points on the original component is at most
$$
 10na/35+17(2a^2).
$$
This covers singular points too, since each has at least one place
over it. Summing, using $\sum a\le d-sh$ and
$\sum a^2\le(d-sh)^2$ on these components, proves (1).

## 2. An exact interpolation identity

Use the expression $F=F_0+CD^q f_F(R)$ with $\deg f_F\le q$,
$R=A/D$ and $\deg C+qd<32h$ from the earlier note. Work in a target
coordinate finite on the grid. Discard $32h-qd$ sites including all
zeros of $C$. Measure retained sizes in units of $d$. Write $w_i$
for the masses of the fibres of $R$, and $y_i$ for the hit masses
of one message, trimmed to a fixed total. We have
$$
 0\le y_i\le w_i\le1,\qquad
 \sum w_i=N=224/t+q,\quad \sum y_i=T=2/t+q.
$$
Trimming uses whole sites. At any retained site, agreement specifies
the value of $f_F$.

Run independent exponential clocks of rates $y_i$, one per label,
with rate zero interpreted as never ringing. At time $b$, the
probability of exactly the labels of $I$ having rung is
$e^{-bT}\prod_{i\in I}(e^{by_i}-1)$. The rate of the next arrival
is $\sum_{j\notin I}y_j$. There are more than $q$ positive rates,
so the time of arrival number $q+1$ has total probability one. Thus
$$
 1=\int_0^\infty e^{-bT}
 \sum_{|I|=q}\prod_{i\in I}(e^{by_i}-1)\sum_{j\notin I}y_j\,db.
 \tag{2}
$$
The same identity follows by differentiating the sum of probabilities
of at most $q$ arrivals. The derivative cancels between consecutive
levels, leaving minus the displayed integrand.

For each $i\in I$, expand the corresponding factor as a sum over
the $dy_i$ physical hits there. Each summand is at most
$(e^{bw_i}-1)/(dw_i)$ by monotonicity of $(e^{bx}-1)/x$ for $x>0$.
For the last arrival use $1/d$ for each hit. Every choice of sites
at $q+1$ distinct labels with a distinguished last label can be used
by at most one message, by interpolation. Sum over the list and
then allow all retained sites. Bounding the last label's total
available mass outside $I$ by $N$ gives
$$
 M\le N\int_0^\infty e^{-bT} e_q(e^{bw_i}-1)\,db, \tag{3}
$$
where $e_q$ is the elementary symmetric polynomial.

## 3. Paying for (3) with the collision count

Assume $32/37<t<1$, so $q\le36$. Inside the symmetry orbits there
are at most $nsh$ ordered pairs. Thus
$$
 S=\sum w_i^2\le (256s+W(t,s))/t^2 .
$$
The right side increases in $s$ and decreases in $t$ for fixed $s$
in this range. Outside $t=7/8$, dyadic divisibility gives $s\le1/16$.
The following values are upper bounds for $N,S$ and lower bounds
for $G=T-q$.

| Case | $N_*$ | $S_*$ | $G_*$ |
|---|---:|---:|---:|
| $t\ne7/8$ | 295 | 130 | 2 |
| $t=7/8$ | 292 | 139 | $9/4$ |

For $b\ge1/2$, set $\theta=21/100$, $z=\theta/(e^b-1)$ and
$v=bz$. Write $f(x)=\log(1+z(e^{bx}-1))$. On $[0,1]$,
$$
 f(x)\le vx+(\log(1+\theta)-v)x^2.
$$
Indeed $f'''$ has the sign of $1-z-ze^{bx}$, which is nonnegative
since $e^{1/2}(1-\theta)>1+\theta$. Integrate the increasing
$f''$ with remainder weight $1-u$ at $ux$ for $0\le u\le1$.
Also $v$ decreases and is already below $\log(1+\theta)$ at $1/2$.

To extract the coefficient, let $a_i=z(e^{bw_i}-1)$ and take a sum
of independent Bernoulli variables of probabilities $a_i/(1+a_i)$.
The probability of sum $q$ is $z^q e_q(e^{bw_i}-1)/\prod(1+a_i)$.
Its variance $V$ is at least $Nv/(1+\theta)^2$. The modulus of the
characteristic function at $u\in[-\pi,\pi]$ is at most
$\exp(-2V\sin^2(u/2))$, by squaring each factor and using $1-x\le
e^{-x}$. Fourier inversion with $|\sin(u/2)|\ge |u|/\pi$ bounds
any atom by $\sqrt{\pi/(8V)}$, by extending the Gaussian integral
to the real line.

Use the quadratic estimate in the product and $z^{-1}e^{-b}>1$.
The resulting upper bound increases with $N,S$ even including the
factor $N$ outside the integral, since $N/\sqrt N$ increases.
The integrand in (3), including this prefactor, is therefore at most
$$
 N_* e^{-G_* b+(N_*-S_*)v}(1+\theta)^{S_*}
 \left(\frac{1-e^{-b}}{\theta}\right)^{36}
 \min\left(1,\frac{0.627(1+\theta)}{\sqrt{N_*v}}\right). \tag{4}
$$

On $0\le b\le1/2$ convexity gives $e^{bw_i}-1\le w_i(e^b-1)$,
so use $N_*(0.395 N_*)^{36}/36!$ since $0.395 N_*>36$. On
$[1/2,8]$ bound decreasing factors of (4) at the left and increasing
ones at the right of intervals of length $1/100$. Above 8 keep
$e^{-G_* b}$, freeze the positive exponential involving $v$ at 8,
and bound the last minimum and $1-e^{-b}$ by one.

The [rational replay](../../../scripts/probes/probe_list_fibre_clocks.py)
rounds the exponential series outwards at every term and bounds
the tail by one more copy of the last term. All arguments are in
$[0,35]$ and the series uses terms through 150. Upper bounds for
the three integrals in millionths of $B$ are as follows.

| Case | Below $1/2$ | Middle | Above 8 | Total upper bound |
|---|---:|---:|---:|---:|
| $t\ne7/8$ | 634 | 660467 | 1 | 661100 |
| $t=7/8$ | 434 | 854262 | 1 | 854696 |

Both contradict $M\ge B$. This proves the first assertion.

## 4. What 512 directions would imply

Let $r$ be the dimension of the span of the message differences.
As in [the 256-direction calculation](list-projective-blocks.md#1-count-the-free-coefficients-before-looking-for-a-map),
a dimension-$j$ affine restriction with $ah$ common zeros has
$$
 a+(j-1)(236-a)/512\le32\qquad(1\le j\le24).
$$
Counting possible hits on the variable sites now gives at most
$$
 \prod_{i=0}^{23}\frac{224\cdot512-20i}{2\cdot512+202i}<B
$$
if $r\le24$. Thus $r\ge25$ and $q\ge24$.

Use the primitive space of degree-$q$ forms $U$ on the parameter line
from the earlier calculation. For every positive integer $j$,
$$
 \dim U^j\ge1+\sum_{i=1}^j\min(q,1+i(r-2)).
$$
Indeed at the generic root of a section the first image has dimension
$r-1$. Multiply the image of each power by this first image. The
intermediate-field argument of the earlier note bounds the product
of two nonzero spaces of dimensions $a,b$ below by
$\min(q,a+b-1)$ in dimension. The proof there uses exactly the same
maximization, starting with these two spaces in place of two copies
of one space. The kernel at each step includes the preceding power
times the generic section. Adding the increments proves the inequality.

Evaluation on the good sites is injective for sevenfold products
of physical differences, whose degrees are below $224h$. Hence
$\dim U^7\le512$, implying $q\le92$. For every $j$ the codimension
of $U^j$ among degree-$jq$ forms is at most
$$
 \Delta(q)=\sum_{i\ge1}(q-1-23i)_+ .
$$
Take $j$ large enough that the full forms interpolate all distinct
parameter values on the good sites outside the common zeros.
Restriction to $U^j$ loses at most $\Delta(q)$ dimensions, and the
remaining evaluation rank is at most 512 by proportionality of
the original evaluation rows. Thus there are at most
$P=512+\Delta(q)$ such parameter values.

By the first assertion and the earlier degree-$h$ result, it suffices
to consider $0<t\le32/37$. There are at least $Lh=(204+qt)h$
good sites outside the common zeros. Cauchy's inequality for their
masses per parameter gives
$$
 L(L/P-s)\le W(t,s). \tag{5}
$$
Indeed subtract at most $sh$ partners per site from the ordered
pair count. In the ranges below $2L/P>s$, so substitution of the
lower bound for the number of sites is valid. For fixed $t$ the
left side minus the right side decreases with $s$ since
$L>512/7+68(t-s)$. For fixed $s$ it is concave in $t$ since
$q^2<34P$. The replay tests $24\le q\le92$ at the two endpoints
of each indicated interval.

| $s$ | interval for $t$ | lower bound for left minus right |
|---:|---|---:|
| $s\le1/16$ | $[1/16,\min(32/37,32/q)]$ | 4 |
| $s=1/8$ | $[1/8,\min(3/4,32/q)]$ | 9 |
| $s=1/4$ | $[1/4,\min(1/2,32/q)]$ | 16 |

In the first row use $s=1/16$ throughout. For $t<1/16$ the
capacity bound $Pt\ge L$ already fails since $P\le650$.
The other rows use $t/s$ integral. The omitted possibility
$s=1/4,t=3/4$ needs a different estimate. A fibre of mass $m$
in units of $h$ is partitioned into pieces of mass at most $s$ by
the action of $\Gamma$, intersected with the good nonzero sites.
Ordered pairs across pieces have mass at least $2s(m-s)$.
Indeed, maximize the sum of squares of piece sizes by filling one
piece at a time up to $s$. For $m=ks+a$, $0\le a<s$, subtracting
$ks^2+a^2$ from $m^2$ gives the claim. Thus (5) can be replaced by
$$
 2s(L-sP)\le W(t,s).
$$
The minimum gap in the reverse direction for $24\le q\le42$ is
$27/14$. Here $q\le42$ since $qt<32$.

Only $s=t=1/2$ remains. The transformations in $\Gamma$ now account
for the full extension degree. For rotations alone the invariant
$X^d$ has degree $d$. With a reflection, the rotation subgroup has
order $d/2$ and a reflection acts on $u=X^{d/2}$ by $u\mapsto c/u$
for $c\in\mu_{2n/d}$. The invariant $u+c/u$ again has degree $d$.
Thus the displayed invariants generate the fixed field in their
respective cases, proving the second assertion.

## 5. Why extracting the first scale can cost many messages

**Example.** On every grid here there is a list at $34h$ hits of size
above $2^{75}$ whose ratio field has index $h/2$, yet every subfamily
with index at least $h$ has size below $2^{66}$. One additional
message can make the index one while preserving these two bounds
on sizes. This population is well below $B$.

### A family indexed by two branch cuts

Use $u=X^{h/2}$ on the grid of 512 labels and the
[negative doubling tree](new-quotient.md). A complete cut chooses
exactly one node along each path from the root to a bottom leaf.
Require every node in the first four levels to split. Take 34 selected
nodes in each of the two root branches, with between 20 and 24
bottom leaves selected in total.

Start with $P=xy$. Apply $P\mapsto x+P^2$ four times and $P\mapsto P^2$
three times. The coefficients $a_j=[x^{34}y^j]P$ count choices in
one branch, recording its bottom leaves. The replay gives
$$
 N=\sum_j a_j=6155176696548,\qquad
 \sum_{20\le i+j\le24}a_i a_j=13316936274160501670552320 .
$$
For $T$ the 68 selected nodes write
$P_T(u)=\prod_{j\in T}(u-\zeta^j)$ with $\zeta$ primitive of order
512. All cuts are partitioned into at most 256 classes by the
remainder of $P_T$ modulo $D(u)=u(u^3-1)$. This is the even-phase
formula in the tree calculation. Fix a largest class and one
member $T_0$. The word $P_{T_0}/D$ off the pole and messages
$$
 F_T=(P_{T_0}-P_T)/D
$$
give at least 52019282320939459650595 distinct polynomials of
$u$-degree at most 63, each hitting all 68 selected fibres. None
of the selected labels is a pole.

### Rectangles in the two branches

For a subfamily with index at least $h$, its ratio field
$E\subset K(u)$ has $m=[K(u):E]\ge2$. We can assume the ratio
field is nonconstant, since a line has at most 112 messages.
The residual products $P_T$ lie on one affine $E$-line in $K(u)$,
because their differences are the message differences multiplied
by the same denominator up to sign.

Join two branch choices by an edge for each selected product
$A_i B_j=P_T$. If the graph has no rectangle, every pair of vertices
on one side has at most one common neighbor. Counting pairs of
neighbors and applying Cauchy gives at most $N^{3/2}+N<2^{64}$
edges. In a rectangle, dividing
$(A_i-A_{i'})B_j$ by $(A_i-A_{i'})B_{j'}$ shows that
$B_j/B_{j'}\in E$. The affine line contains two distinct points
proportional over $E$ and so passes through zero. Hence **all**
ratios $P_T/P_S$ in this subfamily belong to $E$.

### The root indicators now move in groups

Write $E=K(R)$ by the parameter extraction. Every variable root
of a product is a simple zero of some ratio $P_T/P_S$. Thus the
whole fibre of $R$ there is unramified and consists of $m$ distinct
roots of that ratio. Indeed the order downstairs and the local
index have product one, and all zeros of the ratio upstairs are
simple. In particular all those roots are grid labels. Every other
ratio has the same order at all of them. Comparing each cut to
the fixed cut $S$ that avoids the group shows that all $m$ indicators
are identical throughout the subfamily.

Explore the tree from the top in a fixed order, recording decisions
to select or to split. Omit constant indicators, previously determined
groups and forced bottom leaves. The recorded strings are prefix-free
because the procedure determines its own stopping point. At most 52
splits are recorded since 15 of the 67 splits are prescribed.
For $m\ge3$ there are at most 22 positive answers since $68/3<23$.
Padding with the two kinds of bits to the two prescribed maxima
therefore gives at most $\binom{74}{22}<2^{62}$ strings.

For $m=2$ the separable extension has a Möbius involution. If it
preserves exponent parity on the grid, every queried positive
answer pairs two nonbottom vertices. At most $(68-20)/2=24$ such
answers occur, giving at most $\binom{76}{24}<2^{66}$ strings.
Otherwise at most three transpositions are entirely among the even
exponents. In fact four such pairs would be pairs in $\mu_{256}$
whose monic quadratics lie in a pencil, by the equation of an
involution. By the [four-pair calculation](list-fibre-directions.md#two-finite-consequences)
they are all antipodal or have one common product. Three images
determine the map and either choice gives a parity-preserving
involution. Thus the bottom indicators and at most three bits
determine the cut. Bottom leaves occur in sibling pairs, giving
at most $8\sum_{i=10}^{12}\binom{128}i<2^{58}$ choices.

The full family therefore generates $K(u)$, since any proper ratio
subfield would have index at least $h$ in $K(X)$. To make it generate
$K(X)$ itself, choose 63 labels $I$ outside the reserved top levels
and away from the pole. Interpolate the word there by $g(u)$ of
degree at most 62. Add the single message $g(u)+X L_I(u)$ and set
the word on five reserved fibres to agree with it. No prescribed hit
is lost. The new message has physical degree below $32h$ and a ratio
using it recovers $X$ over $K(u)$. The bounds for the subfamilies
still hold after adding one to the four numerical estimates above.

## Verification boundary

Run the numerical replay with
`python3 scripts/probes/probe_list_fibre_clocks.py`.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListFibreClocks.lean)
treats the cancellation and integration in (2). The correspondence,
interpolation inequality, Fourier estimate and classification are
written mathematics. The combination of the collision count with
arrival times is the proposal tested here. No historical priority
claim is needed for the argument.
