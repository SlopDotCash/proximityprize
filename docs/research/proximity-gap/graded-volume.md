# More Taylor base points from a finite cover

Consider the last linear equation of degree pair $(15,8)$ in
[the half-rate count](half-cuts.md). Let $t$ count all jet factors
and $x$ those in slots one through four. The ordinary estimate
works for every such equation. Two refinements assume an upper
bound $\mu$ on its degree for $3t+2x$.
We bound the **isolated class** of targets with four independent
Taylor differentials, as in [graded base points](graded-bases.md).
For each row of the table the bound is
$$
                    Vk^4-\frac{M}{6}(k-3)^4.                 \tag{1}
$$

| $\mu$ | $V$ | $M$ | Ceiling at $k=2^{29}$ |
|---:|---:|---:|---:|
| Ordinary | $164875/72$ | $6335/2$ | 146382387859853961968721180274184786395 |
| 49 | $161011/72$ | $6123/2$ | 143391624836532490488596814928110524274 |
| 50 | $161977/72$ | $3088$ | 144139315592362858358627906264629089804 |

Here $M$ counts simple common zeros after deformation, divided by
the covering degree. Each fractional count is a
consequence of that division. These are written bounds for one cell.
Using them in a list bound requires accounting separately for the
other classes of trajectories.

## Degrees of the Taylor presentations

Work over the packed rational function field and assume $k\ge6$
and characteristic $p>k+3$ with $p\nmid36$. Use $w$ for derivative
weight on a monomial, with weights $0,1,2,3,4$. Besides $t,w$ use
the degree $\lambda=at+bx$. The following choices give
$\lambda(H)\le h=15a+2b$ for the last equation $H$.

| $\mu$ | $a$ | $b$ | $h$ |
|---:|---:|---:|---:|
| Ordinary | 1 | 0 | 15 |
| 49 | 3 | 2 | 49 |
| 50 | 2 | 1 | 32 |

In the ordinary row this simply repeats total degree. For $\mu=50$, $4t+2x\le50+t\le65$ and the left side is
even. In all three rows the level-one caps are $e=(14,5,h-a)$.

Write $z=Y_4$, $H=Sz-P_0$ and put
$$
 \mathcal L=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i},
 \quad R=\mathcal L S,\quad B=\mathcal L H,\quad
 C=B_z,\quad \mathcal V=S\mathcal L-B\partial_z .
$$
Use these three degree caps and the local weights of
[the Taylor numerator ideal](taylor-base-points.md#weighted-vanishing-of-the-taylor-numerators).

| Polynomial | Caps | Local weight |
|---|---|---:|
| $H$ | $(15,8,h)$ | |
| $S$ | $(14,4,h-a-b)$ | 3 |
| $R$ | $(14,5,h-a)$ | 1 |
| $B$ | $(15,9,h+b)$ | 2 |
| $C$ | $(14,5,h-a)$ | 1 |

Indeed $\mathcal L$ adds at most $(0,1,b)$ and a surviving last
partial saves $(1,4,a+b)$. Thus $\mathcal V$ adds at most $e$.
More precisely, fix presentations in the four displayed generators,
charging each occurrence its entire vector of caps. Acting on a
coefficient adds a factor $S$ or $B$. For generator substitutions use
$$
 \mathcal V S=SR,\qquad \mathcal V B=S\mathcal L B-BC,\qquad
 \mathcal V U=S\mathcal L U-BU_z\quad(U=R,C).
$$
In every case the local weight increases by at least one and the
assigned caps increase by at most $e$. On the regular trajectory
chart $S\ne0$ the numerators $N_j=S^j c_{4+j}$ satisfy
$$
 N_1=-B/5,\qquad (5+j)N_{j+1}=(\mathcal V-jR)N_j .
$$
It follows by induction that for $j\ge1$ they have presentations
of local weight at least $j+1$ and caps $(1,4,a+b)+je$.
Fix the four presentations $Q_i$ at $j=k-4,\ldots,k-1$. They
fit level $k$ and have local weight at least $k-3$.

## Lifting and deforming

Extend scalars to an algebraic closure. For the finite set of
targets choose constants $\xi_i$ avoiding their respective coordinate
values. Substitute
$$
                 Y_i=\xi_i+Z_i^m,\qquad m=36 .
$$
Each target has $m^5$ distinct lifts with invertible Jacobian since
the five $Z_i$ are nonzero and $p\nmid m$. Scale all caps by $m$,
giving the new variables the same weights as the old ones. The
substitution fits the scaled caps, including those on coefficients
in the fixed presentations. At the targets the four numerators
vanish with independent differentials on $H=0$ by hypothesis,
since the cleared denominators are units. The hypersurface is
smooth there since $S\ne0$. Thus the five lifted equations
$H,Q_1,\ldots,Q_4$ have invertible Jacobian there.

For a row of caps $(d,W,h')$ write $P(d,W,h')$ for the polytope
of nonnegative **real** exponents satisfying those bounds on
$t,w,\lambda$. Let $P_1,\ldots,P_5$ be the five polytopes of the
table, in order. At the other endpoint take independent generic
polynomials with all lattice monomials in $mP_i$. We show below
that they have $m^5M$ simple common zeros on the torus. Interpolate
the five generators linearly from their lifted values to this
endpoint, substituting them in the fixed presentations with their
lifted coefficient polynomials unchanged. All cap bounds and assigned
local weights persist. No derivative identity is required after
deformation.

As in [the deformation proof](graded-bases.md#two-deformations),
each simple endpoint solution lifts over the completed parameter
ring by its invertible Jacobian. The lifts belong to the smooth
zero-dimensional loci of their respective systems over the
parameter field, hence are algebraic over that field. Distinct
specializations give distinct lifts at each endpoint. In a common
algebraic closure the two populations are disjoint because the
moving $S$ is nonzero at the first and zero at the second.
We now work on the moving hypersurface.

## Counting simple common zeros

We give the volume argument to specify its behavior in positive
characteristic. For $A_i=mP_i\cap\mathbb Z^5$, the convex hull
of $A_i$ equals $mP_i$ by the vertex check below. Every $A_i$
contains zero and all five unit vectors. Map the torus into a
product of five projective spaces by the five monomial lists
$[Z^\alpha]_{\alpha\in A_i}$. Its closure $X$ is integral of
dimension five and contains the torus as an open subset. Indeed,
the ratios to the constant recover the original coordinates, and
on the all-nonzero open subset the image is a closed graph of
monomials in those coordinates.

Take one generic hyperplane from each projective factor. No point
of the boundary survives, as it has dimension at most four and
each point imposes five independent linear conditions on the five
coefficient lists. On the torus consider the incidence of a common
zero where the five differentials are dependent. At each fixed
point the five values and the five rows of first derivatives can
be prescribed arbitrarily using only the constants and unit
monomials. Thus this bad incidence has codimension at least six
in the coefficient space at that point. Its projection is not
dense. In particular the generic intersection consists of finitely
many simple points, with no separability assumption on the other
monomials.

Let $h_X(r)$ be the multigraded Hilbert function of the closure,
where $r=(r_1,\ldots,r_5)$. It counts the distinct exponent sums
$\sum_i r_i A_i$, with repetition meaning set addition, by restriction
to the dense torus. In sufficiently large multidegrees this is a
polynomial. For example, take a monomial initial ideal in the
polynomial ring of the five coordinate lists and use inclusion and
exclusion over its finitely many generators. Each term is a product
of shifted binomial polynomials. Its leading homogeneous part of
degree five is
$$
                \operatorname{vol}\left(\sum_i r_i mP_i\right).
                                                               \tag{2}
$$
To see this, fix a positive integer vector $r$ and let
$A=\sum_i r_i A_i$, $P=\operatorname{conv}(A)$. For $l\ge1$,
$lA\subset lP\cap\mathbb Z^5\subset(l+c)A$ for a fixed $c$.
Indeed round down the coefficients in a nonnegative expression for
a lattice point by elements of $A$ with coefficient sum $l$.
The remainder is a bounded nonnegative lattice vector, filled by
unit vectors and padded by zeros. The lattice count divided by
$l^5$ tends to $\operatorname{vol}(P)$ by Riemann summation.
This proves the degree bound and (2) on every positive integral
ray, determining the top polynomial. Homogeneity and continuity
extend (2) to nonnegative real arguments.

The number of simple points equals the mixed backward difference,
once in each variable, of $h_X$ in large multidegrees. Here are
details for the irrelevant loci. The Koszul complex of the five
linear forms is exact in positive degrees wherever some coordinate
in each projective group is nonzero. Locally there one has the
projective chart times five invertible scaling coordinates. At
common zeros the differentials give parameters in the smooth
chart, and elsewhere one form is a unit. Thus each positive
homology module is killed by a power of the product of the five
coordinate ideals. By finite generation its pieces vanish when
every degree is sufficiently large. The same applies to the
difference between the quotient ideal and the ideal of the reduced
points, since locally the intersection is simple. The reduced points
have eventual Hilbert function their cardinality by polynomial
separation and padding with forms nonvanishing at them. Taking
alternating dimensions now proves the difference formula.

Only the coefficient of $r_1\cdots r_5$ contributes to this
difference. Evaluating the top polynomial on the subset indicators
therefore gives the number of simple points divided by $m^5$ as
$$
 M=\sum_{\varnothing\ne I\subseteq\{1,\ldots,5\}}
       (-1)^{5-|I|}\operatorname{vol}\left(\sum_{i\in I}P_i\right).
                                                               \tag{3}
$$
The volumes here are ordinary Euclidean volumes with the unit
cube of volume one.

### Exact polytope check

For a single summand add the redundant inequality
$$
 3at+b(Z_1+2Z_2+3Z_3+3Z_4)
 \le 3ad+\min\{bW,3(h'-ad)\},
$$
where the $Z_i$ in this inequality denote exponents. This follows
both from the weight bound together with $t\le d$ and from
three times the $\lambda$ bound. Together with the five coordinate
bounds this gives nine common row normals. Scale the right sides
by 36. For a subset add the right sides, which always gives an
outer bound on the scaled Minkowski sum.

The [verifier](../../../scripts/probes/fourth_order_lists/graded_volume.py)
enumerates every independent choice of five rows. If its intersection
is feasible for the sum, the intersections using the same rows on
all summands are checked to be integral and feasible individually.
Their sum is the candidate vertex. Thus the outer bound is exact,
since each vertex arises this way. The singleton checks also prove
the required integrality. To compute volume, cone each face from
its first vertex over the facets that omit that vertex, recursively.
These facets are the maximal nonempty intersections with defining
hyperplanes omitting the vertex. The interiors of the resulting
simplices are disjoint, and absolute determinants divided by $5!$
give their volumes. Formula (3) gives respectively $191526612480$,
$185117197824$ and $186719551488$ simple points **before** dividing by $36^5$.

For the ordinary row there is a shorter check. For $d\ge W$
the first two caps alone give the simplex $w\le W$ in positive
slots with height $d-x$ in slot zero. Such polytopes add by adding
their two caps, since the positive coordinates may be split in
proportion to the weights $W$ and the resulting heights add.
Their volume is
$$
             \frac{5dW^4-(25/12)W^5}{24\cdot5!}.
$$
Thus (3) equals
$$
 \frac{\prod_i W_i}{24}
 \left(\sum_i d_i/W_i-25/12\right)=\frac{6335}{2}.
$$

## The hypersurface term

Write $l$ for filtration level and $s=ml$. The monomial count
on the moving hypersurface is at most the ambient count at $se$
minus that at $se-m(15,8,h)$ by multiplication by the moving $H$.
For fixed positive-slot exponents write $x$ for their sum and $w$
for their weight. The total degree cap before the subtraction is
$$
                  14s-\frac ba(x-2s)_+,\qquad w\le5s ,
$$
with the floor understood. Each positive-slot tuple gives one
choice of exponent in slot zero per allowed total degree starting
at $x$. The widths are positive for all sufficiently large $s$
since $x\le5s$. On common weight layers the cap decreases by $15m$
below the breakpoint and by $mh/a$ above it, except within $O(1)$
of the breakpoint. These decreases are integers since $a\mid m$.
The transition region contributes $O(s^3)$ to the difference.
There are also $8m$ top weight layers where the whole width counts.

For the coefficient of $s^4$ use the uniform positive-slot simplex
$w\le5$ with volume $5^4/(4!\,24)$ and the boundary layer $w=5$
with density $5^3/(3!\,24)$ per unit of weight. These follow by
scaling slots by $1,2,3,4$, or eliminating slot one on the boundary.
Ordinary lattice Riemann sums give both leading terms since slot
one has weight one. On these simplices $x$ has the law of a uniform
barycentric average of the knots
$$
             (5,5/2,5/3,5/4,0),\qquad (5,5/2,5/3,5/4)
$$
respectively. Write $P$ for the probability $x>2$ in the first
and $J$ for the mean of $(x-2)_+$ in the second. Then
$$
 P=\frac{318}{625},\qquad J=\frac{321}{500}.
$$
Indeed for $d+1$ distinct knots $u_i$ the upper tail at $y$ is
$\sum_i (u_i-y)_+^d/\prod_{j\ne i}(u_i-u_j)$.
The two-knot case is uniform on an interval. For the induction
condition on the last barycentric coordinate $r$ with density
$d(1-r)^{d-1}$. Integrating each term of the previous formula
gives the difference of the two endpoint powers divided by the
difference of their knots, and partial fractions combine the
terms at the last knot. Integrate the tail from two to infinity
for $J$.

After division by the cover degree the coefficient of $l^4/24$
is bounded by
$$
 V=\frac{625}{24}\left[
 15+\frac{2b}a P+\frac{32}5
       \left(14-\frac{125}{48}-\frac ba J\right)\right].
$$
Here $125/48$ is the boundary mean of $x$. In passing from $s$
to $l$, the common-layer decreases and the number of top layers
supply the fifth factor of $m$. Fixed bounded additions to the
caps do not affect these leading terms.

## Simultaneous interpolation

Apply [the interpolation argument](graded-bases.md#filtered-degree-and-the-subtraction)
at level $kr$ with $r$ tending to infinity. At a simple common zero
the moving $S,R,B,C$ form parameters on the hypersurface, with
weights $3,1,2,1$. Their monomials of weight below $(k-3)r$ fit
the filtration, since each generator uses at most its local weight
times the scaled level-one caps. They give
$((k-3)r)^4/(24\cdot6)+O(r^3)$ conditions per point. Fixed
separators among the common zeros preserve the corresponding
leading terms and increase weight at the others.

At a lifted target use ordinary monomials $Q^\alpha$ with
$|\alpha|<r$, multiplied by $S^{(k-3)(r-|\alpha|)}$ and fixed
separators among targets. These fit level $kr$ up to bounded
shifts, vanish to the required weight at all common zeros, and
have independent ordinary jets at the targets by triangularity
in degree. This gives $\binom{r+3}{4}$ conditions per lifted
target in addition to the base conditions. Comparing with the
hypersurface bound and cancelling $m^5$ proves (1).

Run the exact checks with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/graded_volume.py
~~~
