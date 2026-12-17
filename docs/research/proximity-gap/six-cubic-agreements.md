# Six agreements for cubics on sixteen sites

Let $G$ be a multiplicative coset of size sixteen in a field $F$.
Write $L(6)$ for the largest number of distinct messages of degree
below four having at least six agreements each with a common received
word on $G$. For interleaved messages, a site counts only when all rows
agree. In characteristic zero or characteristic $p>2^{66}$, at every
positive width,
$$
                         \boxed{21\le L(6)\le80}.
$$
The lower bound holds in every characteristic admitting $G$. At ten
errors this proves failure for budgets below 21 and safety for budgets
at least 80 under the stated characteristic hypothesis. The exact
maximum remains open. With the stronger characteristic condition
$p>2^{124}$ or in characteristic zero, a
[separate analysis of quadratic neighbors](quadratic-neighbors.md)
improves the upper bound to 56.

The [integer verifier](../../../scripts/probes/sixteen_cubics/six.py)
checks the finite steps in the proof. One is a small enumeration of
orderings on a real grid. The others concern arithmetic of sixteenth
roots and the explicit centre. This is a computer-assisted proof.

## Reduce to fourteen points and straight lines

Write $G=c\langle z\rangle$ with $z$ of order sixteen. Substitution
$X\mapsto cX$ preserves the degree bound and identifies agreement
sets. Work on the group. For a vector of width $r$ pack its entries
as coefficients of a polynomial in an indeterminate of degree below
$r$. This embeds the list in a scalar list over the rational function
field, preserving all agreements. Conversely, repeat a scalar list in
every row. Thus the upper argument may work over arbitrary field
extensions and the construction need only give scalar messages.

Fix a pair $a,b$ of sites and let $R$ interpolate the two received
values with degree at most one. Every cubic agreeing there has the form
$$
            f(X)=R(X)+(X-a)(X-b)\ell(X),\qquad \deg\ell\le1.
$$
On the other fourteen sites replace $w(x)$ by
$(w(x)-R(x))/((x-a)(x-b))$. Distinct listed cubics through the pair
give distinct affine functions through at least four of the resulting
graph points. We will show that there are at most ten such lines.
Counting pairs within agreement sets will then give
$$
                 \binom62 L(6)\le\binom{16}2\cdot10.
$$

## Fourteen real points admit at most ten lines with four hits

Suppose eleven distinct real projective lines each contain at least
four points of a fixed set of fourteen. A point of the set lies on
at most four chosen lines, since five through it would require
$1+5\cdot3>14$ points. There are at least two points on four lines
each, since $11\cdot4>14\cdot3+1$. Pick two such points $A,B$.

Make their join the line at infinity by a real projective change of
coordinates, with $A,B$ the vertical and horizontal directions. One
observation will be used twice. On a grid with $s$ distinct coordinates
on each axis, a line of finite nonzero slope through $s$ grid points
must match the coordinates in increasing or decreasing order. For
$s\ge2$ these are at most two lines, since two points determine a line.

* If the join was not chosen, the four vertical lines need at least
  twelve affine points, so all twelve remaining points lie on them.
  They also lie on the four horizontal lines. The three remaining
  chosen lines would each have to hit four points of this $4\times4$
  grid, which is impossible.
* If the join was chosen, there are three vertical and three horizontal
  lines. Each family covers at least nine affine points. At most ten
  points are affine since the join contains at least four. If exactly
  nine are affine they fill a $3\times3$ grid, and the four remaining
  chosen lines need at least three affine hits each. This is again
  impossible.

It remains to exclude ten affine points. The join contains exactly
four points of the set, say $A,B,C,D$. The grid contains at least
$9+9-10=8$ of the ten affine points. We need only **orders and ties**
among the coordinates. Number the three grid ranks on each axis by
$0,2,4$, leaving ranks $-1,1,3,5$ for the four gaps. These are labels.
No equal spacing is assumed.

1. If all nine grid cells are occupied, the extra point can have
   both coordinates in gaps or share one coordinate with the grid.
   This gives $4^2+2\cdot3\cdot4=40$ possibilities.
2. If the cell $(i,j)$ is missing, each family covers exactly nine
   points. Its three lines must each contain exactly three affine
   points. Thus the extra points have the form $(i,y),(x,j)$, with
   $x,y$ gap ranks. There are $9\cdot4^2=144$ possibilities.

From each remaining chosen line select four affine hits if possible,
otherwise three. In the latter case the line passes through $C$ or
$D$, so assign it one of these two directions. Each direction can be
assigned at most three lines since the join is already chosen. Allow
an unused direction.

For each of the 184 configurations, form every triple and quadruple
of affine points with distinct first coordinates and strictly monotone
second coordinates in that order. Take four such subsets. Each pair
must intersect in at most one point. Assign the triples to directions,
using symmetry to give the first triple direction zero if there is one.
For two triples in the same direction apply the following necessary
conditions for parallel lines $y=mx+b_1$ and $y=mx+b_2$.

* The triples are disjoint and have the same sign of slope.
* For a pair $(x,y),(u,v)$ from the first and second triples with
  $x=u$, the comparison $y>v$ decides $b_1>b_2$.
* If $y=v$, the same decision is $x<u$ for increasing triples and
  $x>u$ for decreasing triples.

All available decisions on a pair of triples must agree. The functions
**grids**, **monotone**, **can_be_parallel** and **four_rich_lines**
implement precisely this test. It allows extra configurations by
ignoring the spacings and by imposing no parallelism requirement on
four-point subsets.

| Stage | Count |
|---|---:|
| Coordinate orderings | 184 |
| Choices of four monotone subsets | 18,672 |
| Choices with pair intersections at most one | 1,248 |
| Direction assignments before the parallelism tests | 8,688 |
| Surviving assignments | 0 |

This proves the claimed bound for fourteen real points.

## Why the real bound applies to roots of unity

First work over $\mathbb C$. Choose a sixteenth root $a$ outside the
fourteen sites and put
$$
               t=\mathrm i\frac{x+a}{x-a},\qquad v=\frac{u}{x-a}.
$$
The $t$ coordinates are real and distinct since $x,a$ lie on the unit
circle. Every affine function of $x$, divided by $x-a$, becomes an
affine function of $t$. Project every ordinate by
$v\mapsto\operatorname{Re}(\lambda v)$ with the same complex $\lambda$.
For any finite list of lines choose $\lambda$ to preserve all
nonincidences with the fourteen points. Each nonzero discrepancy
excludes only a real line of possible $\lambda$. All incidences are
preserved automatically. The resulting lines are distinct because
two original distinct lines shared at most one of the points.
The real bound now applies.

For other coefficient fields use the collinear triples. Work in
$R=\mathbb Z[z]=\mathbb Z[Z]/(Z^8+1)$ with a complex primitive
sixteenth root $z$. On a triple of sites $a,b,c$ use the row
$$
                       (b-c,\ c-a,\ a-b)
$$
in those three positions and zeros elsewhere. Its dot product with
the ordinates is zero exactly for a collinear triple. Every matrix
of such rows on the fourteen sites has rank at most twelve, since
the constant and site vectors are independent in its kernel.

Here the norm of $D\in R$ is the product over all eight odd substitutions
$z\mapsto z^h$ modulo sixteen. It is the integer determinant of
multiplication by $D$ on $R$, by diagonalizing over $\mathbb C$.
If $D$ vanishes at both a primitive root $\xi$ and $\xi^{-1}$ in
characteristic $p$, then $p^2$ divides its norm. Indeed these distinct
roots give two independent evaluation functionals killing the
multiplication matrix modulo $p$ after scalar extension. Its rank
over $\mathbb F_p$ is therefore at most six, so at least two Smith
factors are divisible by $p$.

For a nonzero $r\times r$ minor $D$, Hadamard's inequality in the
eight embeddings gives $|N(D)|\le4096^r$. The verifier computes the
product of conjugate lengths of each full row as
$$
 \prod_{h=1,3,5,7}\sigma_h
   \left(\sum_j R_j\overline{R_j}\right),\qquad \sigma_h(z)=z^h ,
$$
where $R_j$ denotes a row entry. Conjugate embeddings have equal
lengths. Over the 560 triples from all sixteen sites, the maximum is
4096. Taking a subset of columns only decreases the lengths.
Every entry is divisible by $1-z$ of norm two, so $2^r\mid N(D)$.

Inverting all sites multiplies the row by $-1/(abc)$ and its columns
by $a,b,c$ respectively. The column scaling is common to all rows.
If the rank dropped at $\xi$, a nonzero minor of the original rank
would vanish at both $\xi$ and $\xi^{-1}$. The characteristic is odd,
so this would imply
$$
                p^2\le |N(D)|/2^r\le2048^r\le 2^{132}.
$$
This is impossible for $p>2^{66}$. Zero minors stay zero upon
specialization. Thus ranks agree in the stated characteristics,
including characteristic zero by the irreducibility of $Z^8+1$
over $\mathbb Q$.

Take the matrix of all collinear triples of a given received word.
Each other triple increases its rank when appended, since the
received word itself witnesses that its row is outside the span.
Over $\mathbb C$ this remains true by rank preservation. Choose an
ordinate vector in the kernel avoiding the finitely many proper
subspaces cut out by these other rows. This reproduces the exact
collinear triples. A pair of points together with all points forming
a collinear triple with that pair recovers its line's entire set of
hits. Consequently the number of lines with at least four hits is
preserved, completing the proof of the upper bound.

## A centre with twenty-one distinct six-hit cubics

The following table gives $w_i=w(z^i)$ as the coefficients of
$1,z,\ldots,z^7$. Set $w_i=0$ for $i=0,1,2,8,9,10$.

| $i$ | Coefficients |
|---:|---|
| 3 | $(-1,0,1,0,-1,0,0,0)$ |
| 4 | $(0,0,1,-1,-1,1,0,0)$ |
| 5 | $(1,0,-1,0,0,0,0,0)$ |
| 6 | $(0,-1,0,0,1,0,-1,-1)$ |
| 7 | $(1,0,0,0,0,0,0,0)$ |
| 11 | $(0,0,0,0,0,0,-1,0)$ |
| 12 | $(0,0,1,1,-1,-1,0,0)$ |
| 13 | $(1,0,1,0,0,0,0,0)$ |
| 14 | $(0,1,0,0,1,0,-1,1)$ |
| 15 | $(0,0,1,0,-1,0,1,0)$ |

For each four-subset $S$ of the sixteen exponents compute
$$
     Q_S(X)=\sum_{i\in S} w_i
               \prod_{j\in S\setminus\{i\}}\frac{2(X-z^j)}{z^i-z^j}.
$$
This is eight times the unique interpolating cubic. Its coefficients
lie in $R$ since for $u=z^{i-j}$ there is $k\in\{1,2,4,8\}$ with
$u^k=-1$ and
$$
            \frac2{z^i-z^j}=-z^{-j}\sum_{l=0}^{k-1}u^l.
$$
Deduplicate the coefficient tuples and compare $Q_S(z^i)$ with
$8w_i$ at every site. The verifier finds 1,165 cubics with four hits,
68 with five and 21 with six, exhausting all 1,820 four-subsets by
$1165+5\cdot68+15\cdot21=1820$.

The 21 six-hit supports are distinct. Each of the 210 nonzero
differences $Q_S(z^i)-8w_i$ for these cubics has norm a power of two.
The exponents and multiplicities are as follows.

| Exponent | 21 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 8 | 16 | 32 | 10 | 32 | 32 | 16 | 24 | 24 | 16 |

Thus no difference can become zero in any odd characteristic, since
then the product of its conjugates would also vanish. The six-hit
supports stay exact, proving the lower bound in every field with a
primitive sixteenth root.

There is a limitation to using a uniform bound after fixing two sites.
Each of the pairs of exponents $\{1,15\}$ and $\{9,15\}$ occurs in
seven of the 21 supports. Consequently even an optimal uniform cap
on each such sublist would yield at best $8\cdot7=56$ by the same
averaging argument.

## Changing one or two received symbols

For this particular centre the maximum list size after changing
exactly one symbol is **19**. After changing exactly two it is **18**.
These additional statements hold in characteristic zero or
$p>2^{66}$. They concern changes to the displayed centre only.

Each candidate with six hits after such a change already had four
hits, so it is among the interpolants above. All comparisons at each
site between their scaled values and $8w_i$, and between the scaled
values themselves, survive reduction. Indeed the verifier checks
$\bar v=z^{21-3i}v$ for every such value $v$ at site $i$. The largest
sum of absolute coefficients of a value is 2,560. If a nonzero
difference vanished at $\xi$ it would vanish at $\xi^{-1}$ too,
forcing $p^2$ to divide its norm, bounded by $5120^8<2^{132}$.
In particular this centre itself has exactly 21 listed cubics in
the stated characteristics.

For a set of one or two changed positions, count the hits outside
those positions. Six or more always suffice. With five a candidate
needs one matching new value, and with four it needs two. Only
values different from the original are allowed at changed positions.
For one position, maximize the votes from five-hit candidates.
For two positions, add the votes in the chosen row and column of
the table of new values. Subtract a vote whenever the same five-hit
candidate voted in both, and add one for every four-hit candidate
matching both. It suffices to check the Cartesian product of row and
column keys and every pair with a joint correction. Elsewhere there
is at most one nonzero marginal vote count. Each individual marginal
is attainable as a lower bound by choosing the other value arbitrarily.
This is the finite maximization performed by **neighbourhood**.

Packing a repeated scalar centre multiplies the original centre by a
common nonzero polynomial in the packing variable. Dividing by it
preserves the set of changed positions, so these upper bounds hold
at every positive width. Repetition realizes the two maxima there.

## Reproduction

Run **python3 -B scripts/probes/sixteen_cubics/six.py** from the
repository root with Python 3.10 or newer and assertions enabled.
The verifier uses only the standard library. The rank transfer and
the geometric reduction to the finite order test are written proofs.
No Lean verification of this bound is claimed.
