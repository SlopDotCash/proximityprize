# How many independent differences must a prediction set contain?

## Why look at an additive grid?

Imagine hiding the last agreement by making every possible prediction
a small integer. Integer intervals have a supply of multiplicative
identities. For instance, assign distinct small primes to the vertices
of a graph and put their products on its edges. Every alternating
product around an even cycle then cancels, even when all the edges
have different values. This passes a test based only on multiplicative
relations. The important question is whether the factors can be the
ones prescribed by the agreement labels.

On deleting one point from a 33-site interpolation problem, the new
predictions at a fixed query site lie on a translated and scaled copy
of the reciprocal coordinates of the deleted points. On deleting two
points from a marked agreement set, each new prediction has **two**
such factors. The scale stays fixed even for disjoint pairs. This
lets us test the additive structure of many predictions together.

The useful change in viewpoint is to look at the same factors in
two small finite geometries. A relation with small integer coefficients
lifts outside a counted set of primes. A low rational dimension after
lifting forces a low dimension in *both* geometries. The individual
projections have misleadingly crowded lines and planes. In the second
projection we only have to test the points that crowded together
in the first one. An edge count using the actual 33 vertices is
essential for the planes.

## Statements

Use the [scalar problem](list-structure.md#5-the-remaining-mathematical-question)
with $S$ any 254 labels in $\mu_{256}$, query $b\in\mu_{256}\setminus S$,
arbitrary data $w$ on $S$ and a set $P$ of allowed predictions at $b$.
Count distinct degree-at-most-31 polynomials with at least 33 hits and
prediction in $P$. Write $B=154095187621958656428822154526901524485$.
A grid of dimension $r$ and volume $V$ is
$$
 \left\{c+\sum_{i=1}^r n_i v_i:0\le n_i<L_i,\ n_i\in\mathbb Z\right\},
 \qquad V=\prod_i L_i .
$$
The positive integer side lengths, origin and field directions can be
chosen freely. Collisions are allowed.

| Condition on $P$ | List bound | Range of primes |
|---|---:|---|
| Contained in one arithmetic progression of length $\le 2^{22}$ | $<0.351B$ | BLS scalar prime, directly |
| Contained in one grid of dimension two and volume $\le 2^{22}$ | $<0.331B$ | all eligible primes with fewer than $2^{121}$ possible exceptions |
| Contained in one grid of dimension three and volume $\le 2^{22}$ | $<0.913B$ | all eligible primes with fewer than $2^{166}$ possible exceptions |

The exceptional sets are independent of the grid, word, query and
chosen agreement sets. The second row also excludes the union of
**three** such grids, even with unrelated directions and origins,
by counting each sublist. The first excludes the union of two such
progressions at BLS. The exception estimates alone give no guarantee
at any particular prime.

There is a consequence for **arbitrary** $P$. Outside fewer than
$2^{202}$ possible exceptional primes, take any list of size at least
$B$ and select one 33-set of hits per message. For more than $0.015B$
messages, at each of at least three different exterior sites there
are four exchanges as in §1 whose four prediction differences $D_i$
from the message satisfy
$$
  \sum_{i=1}^4 n_i D_i\ne 0
  \qquad(0<\max_i |n_i|\le 2^{34},\quad n_i\in\mathbb Z). \tag{1}
$$
Each quartet generates more than $2^{136}$ distinct sums with
coefficients in $[0,2^{34}]$. Each of the four differences is
between actual predictions. There is no requirement that the sums
be predictions. The example in §6 shows the importance of this
distinction.

These results concern one obstruction to the unrestricted eighth-rate
bound. The scalar problem itself remains open.

## 1. From a deletion to an exchange

If $F$ interpolates $w$ on a 33-set $U$ in degree at most 32 and
$\delta$ is its degree-32 coefficient, the prediction from $U-i$ is
$$
 F(b)-\delta L_U(b)/(b-i), \qquad L_U(Y)=\prod_{x\in U}(Y-x).
$$
Indeed subtract $\delta L_{U-i}$ to interpolate in degree below 32.
If $\delta=0$ all the predictions coincide.

Normalize $b=1$ by scaling the domain. For each message $f$ choose
a single 33-set $T$ of hits. Distinct messages share at most 31 of
these sites. For $a\in S\setminus T$ put an edge $xy$ on $T$ if
another selected set is $T-\{x,y\}+\{a,d\}$. Write $g$ for that
message. Its difference from $f$ is a nonzero multiple of
$L_{T-\{x,y\}}$, so $w(a)\ne f(a)$ and
$$
 g(1)-f(1)=s\,R_a(x,y),\quad
 s=(w(a)-f(a))\frac{L_T(1)}{L_T(a)},\quad
 R_a(x,y)=r_a(x)r_a(y),\quad r_a(x)=\frac{a-x}{1-x}. \tag{2}
$$
The edge determines $g$ by 32 hits, even if other hits exist.
The choice of one selector per message is important here.

Let $E$ be an upper bound on the sum of the edge counts over the 221
exterior labels for each message. For each 31-set $I$ count its
extensions $m_I$ in the list of size $M$, and put $N=\binom{254}{31}$.
The sum of the $m_I$ is $528M$. Each directed exchange has two gained
labels, giving
$$
 2\sum_I m_I(m_I-1)\le EM .
$$
Since $(m-t)(m-t-1)\ge0$ for integers $m,t$, we obtain
$$
 (2112t-E)M\le 2t(t+1)N . \tag{3}
$$
At $E=3428$ the continuous second moment would only give
$M<0.33378B$. Keeping the integer spacing in (3) allows three lists.

## 2. Lifting a small relation

For each $a$ choose a primitive root in the field so that $a$ has
exponent $d$ a power of two from 1 to 128. This is possible by
odd powering. Lift the chosen generator to $\zeta=\exp(2\pi i/256)$.
The choice can vary with $a$.

For fixed $k=3$ or $4$, consider $k$ distinct pairs $xy$ outside
$\{1,a\}$. A relation among their $R_a$ with integer coefficients
of magnitude at most $2^h$ may vanish after reduction but fail over
$\mathbb Q(\zeta)$. To count this event, multiply by all $2k$
denominator factors. The resulting nonzero algebraic integer has
absolute value at most $2^{h+2k+2}$ at each of the 128 embeddings.
The reduction vanishes at the chosen prime and its conjugate,
since complex conjugation sends every $r_a(x)$ to $r_a(x)/a$.
All denominators remain units at these two places. The primes are
distinct since the primitive root and its inverse are distinct.
Equivalently take the determinant of multiplication on the integral
power basis. Modulo $p$ its nullity is at least two by evaluation
at these two roots. Its determinant is divisible by $p^2$.

Every eligible $p$ exceeds $2^{254}$. Thus the number of possible
exceptional primes is at most
$$
 8\binom{\binom{254}{2}}k(2^{h+1}+1)^k
 \left\lfloor\frac{128(h+2k+2)}{508}\right\rfloor .
$$
The bound is below $2^{121},2^{166},2^{202}$ respectively at
$(k,h)=(3,23),(4,25),(4,34)$.

For a grid of dimension $r$, write each difference from (2) using
the differences of two grid coordinates. Any $r+1$ such integer
vectors satisfy a nonzero relation with coefficients of magnitude
at most $r!V$. Indeed take a maximal independent subfamily, a
nonzero minor on its rows, and one remaining vector. Expansion of
the minors gives the relation and the bound, also in smaller rank.
For rank zero take any basis coefficient. Since $s\ne0$, the same
relation holds among the $R_a$ modulo $p$. The first two counts
therefore give rational span of dimension at most $r$ after lifting.
For (1), failure to find a quartet at a given mark gives rational
span at most three by the third count.

## 3. Testing the dimension on a finite grid

At an auxiliary prime $q=1\bmod 256$ choose a primitive 256th
root $z$. Evaluate the lifted products by sending $\zeta$ to several
odd powers of $z$. If the rational span has dimension at most $r$,
every $r+1$ products satisfy a primitive integer relation. Divide
by the gcd **before** reducing. At least one coefficient survives
modulo $q$ and the relation holds simultaneously in every evaluation.
Products have nonzero coordinates because the endpoints avoid $1,a$.
Divide each column by its first entry. The remaining coordinates
lie on an affine line for three evaluations in dimension two or an
affine plane for four evaluations in dimension three. Repeating
this with other powers gives a second necessary test. This step
uses the rational dimension, so the original short relation need
not itself survive at $q$.

### Lines

The [line replay](../../../scripts/probes/probe_list_palette_lines.cpp)
uses $q=12289$, $z=11^{48}$ and powers $(1,3,5)$ then $(7,9,11)$.
First remove the following pairs.

* $xy=a$ costs at most 528 edges in total over all $a$.
* $\{a^2,-1\}$ for $d<64$ costs at most 66 in total, since each
  label in $T$ has at most two square roots.
* At $a=-1$ also remove antipodal pairs, at most 16 inside $T$.

On the remaining **full** grid of pairs the table gives upper
bounds for the number that can lie together on a line in both
projections. The two lines need not have related slopes.

| $d$ | Pairs | Largest first line | Lines checked again | Bound |
|---:|---:|---:|---:|---:|
| 1 | 32003 | 18 | 1371 | 12 |
| 2 | 32004 | 18 | 447 | 13 |
| 4 | 32004 | 18 | 453 | 13 |
| 8 | 32004 | 18 | 478 | 13 |
| 16 | 32004 | 19 | 468 | 13 |
| 32 | 32004 | 18 | 105 | 14 |
| 64 | 32005 | 18 | 7 | 17 |
| 128 | 31878 | 40 | 0 | 40 |

The first test groups by $x$ and by $kx+y$ for all $k$. If a bucket
has $n$ points and the target bound is $l<n$, any violating
second line has a pivot in the first $n-l$ positions. From each such
pivot count directions on the remaining points, adding identical
points to every direction. This keeps multiplicities throughout.

There are $128/d$ exterior candidates of each type. Charge 12 to
each of 221 sites and add the differences in the last column, even
at unavailable sites. Reinstating the removed edges costs at most
$$
 E=12\cdot221+120+2\cdot4+5\cdot2+28+528+66+16=3428.
$$
This gives the second row of the theorem with $t=4$ in (3).

The exceptional pair with the square has a purpose. At $d=1$ there
are already 13 nonmatching pairs of rational rank two *before*
removing it. In exponents they are
$$
 (2,126),(2,128),(2,130),(3,4),(4,128),(4,255),(65,193),
 (126,129),(128,130),(129,130),(129,255),(130,254),(130,255).
$$
Even adjoining the matching value $a$ preserves this dimension.
The exact check uses
$2/(1-\eta)=1+\eta+\cdots+\eta^{m/2-1}$ for $\eta$ of order
$m>1$ a power of two, followed by reduction modulo $X^{128}+1$.

### Planes

The [plane replay](../../../scripts/probes/probe_list_palette_planes.cpp)
uses $q=257$, $z=3$ and powers $(1,3,5,7)$ then $(9,11,13,15)$.
Set aside $a=-1$ altogether and remove $xy=a$ elsewhere. The
first buckets are given by $x$, $kx+y$ and $kx+ly+z'$, where
$(x,y,z')$ are the normalized coordinates and $k,l$ range over
the auxiliary field.

For each bucket the points label edges of a graph on the original
grid. Add edges to a forest whenever they join distinct components.
On 33 vertices at most 32 of these edges can be used. Thus at most
14 rejected edges in the whole bucket ensures a bound of 46.
This is why a first plane with 200 points can still be harmless.
Only the other buckets of size above 46 need the next test.

| $d$ | Pairs | Largest first plane | Planes checked again |
|---:|---:|---:|---:|
| 1 | 32004 | 208 | 1114 |
| 2 | 32005 | 194 | 1394 |
| 4 | 32005 | 196 | 1464 |
| 8 | 32005 | 193 | 1404 |
| 16 | 32005 | 194 | 1426 |
| 32 | 32005 | 188 | 1476 |
| 64 | 32005 | 192 | 1276 |

In each remaining bucket discard duplicate second points, lowering
the target 46 by the number discarded. The new target $l$ is
positive in every case. Split the distinct points into $l$ bins by
index modulo $l$. Any plane exceeding the target contains two
distinct points in one bin. For every such pair project along
its line, taking one nonzero coordinate of the direction as the
pivot. A plane through the pair is now a direction in the
two-dimensional quotient. Count the points of that direction
and add the points on the original line. All counts are at most
$l$. This proves the bound 46 on the original 33 vertices.

Reinstating the matches and the single excluded site gives
$E\le 221\cdot46+528+528=11222$. Use (3) at $t=11$.

## 4. A restriction on every prediction set outside the counted primes

Retain the sublist of messages that, in the original list, have
quartets as in (1) at **at most two** exterior sites. Deleting
messages preserves this property. Apply the plane test at every
other site and allow 528 instead of 46 at each of those two.
Then $E\le12186$. With $t=12$, (3) gives $M_{\rm sub}<0.985B$,
as claimed. This deduction is uniform in the choice of $P$.
The sumset conclusion follows by subtracting any two representations
using the given coefficient box.

## 5. A direct check at the BLS scalar prime

Put $t_x=1/(1-x)$. Since $r_a(y)=(a-1)(t_y-t_a)$,
two edges $xy,xz$ at the same exterior site $a$ give three
predictions which are a common affine image of
$t_a,t_y,t_z$ with nonzero scale. If the predictions are in an
arithmetic progression of length at most $H=2^{22}$, the ratio of
any two differences with common origin has the form $u/v$ modulo
$p$, with $|u|,|v|\le H$ and $v\ne0$.

Write the field generator as $7^{(p-1)/256}$. For every exponent
triple $1\le i<j<k\le255$ let $\lambda$ be the least nonnegative
residue of $(t_j-t_i)/(t_k-t_i)$, using exponents as subscripts.
Set $D=2^{64}$ and $X=\lfloor D\lambda/p\rfloor$. If
$v\lambda=u+mp$ with the indicated bounds, then
$$
 |vX-mD| < H+1 .
$$
Indeed the error is at most $D|u|/p$ plus an amount strictly
less than $|v|$. Therefore the lattice generated by $(D,0),(X,1)$
has a nonzero point in $[-H,H]^2$.

Run Euclid on $D,X$, keeping the absolute coefficients of $X$.
Up to reflecting the second coordinate, at the first remainder
$B'\le H$ the basis is $(A,C),(B',-D')$ with $A>H$ and
$B',C,D'\ge0$. If $D'>H$ the box contains no nonzero point.
For coefficients of opposite signs the second coordinate has
magnitude at least $D'$ when the second coefficient is nonzero.
For coefficients of the same sign and nonzero first coefficient
the first coordinate has magnitude at least $A$. The single-column
cases obey one of the same bounds.

Of the 2,731,135 triples, exactly 253 pass this necessary test.
They are the union, for $1\le i\le127$, of
$$
 \{i,128,256-i\},\qquad \{i,i+128,2i\}.
$$
The explanation is $t_x+t_{1/x}=1=2t_{-1}$ and
$t_x+t_{-x}=2t_{x^2}$. No pair lies in two different triples.
Consequently each graph in §1 has maximum degree two. A vertex
with three neighbors would give two different triples containing
the mark and the first neighbor.

Count the degree-two vertices over all exterior labels for a
fixed selector. Each uses a triple with two neighbors in $T$
and its third member outside $T$. Each such triple can be used
at most twice by the degree bound on either neighbor. At most
32 of the inverse triples are available. If the exponent 128 is
in $T$, each uses one of the other 32 labels, and otherwise each
uses an inverse pair in $T$. At most 33 doubling triples are
available since each label occurs in at most two of them.
Hence the sum of all degrees is at most $33\cdot221+2(32+33)$,
giving $E\le3711$. Use (3) with $t=4$.

## 6. A palette that imitates every local test at three marks

Here is a limitation of (1). A small alphabet can supply these
quartets at **every** colour on a common selector, without imposing
the exchange equations for any received word. Work outside the
exceptional set for $(4,34)$. Use exponents for the labels, query
exponent zero, and the three marks $a=1,11,13$. For each mark use
the seven deletion pairs
$$
 \{2a,ia\},\qquad i\in\{3,4,5,6,7,8,10\}.
$$
These use 24 labels in all, avoiding the query and marks.
Take the other missing label to be 255 and extend these 24 labels
arbitrarily to 33 avoiding the marks.

For the first mark, every four of the seven products have
independent columns over $\mathbb F_{257}$ under powers $(1,3,5,7)$.
The small replay checks all 35 determinants. This implies rational
independence of the lifts by the primitive relation test. Odd
powering gives the other two marks. By §2 each quartet satisfies (1)
in the prize field.

Take $P$ to be the set of subset sums of these 21 products,
so $|P|\le2^{21}$. For **any** colour choose a representation.
In each group of seven, at least four bits are equal. Toggling
one of these four bits at a time gives four other colours in
$P$, and the corresponding differences are the prescribed
products scaled by the same $+1$ or $-1$ at that mark.
They satisfy (1).

The obstruction left by this example is specific. Formula (2)
does not let the scale be chosen freely at each colour. It is
determined by a single word, the message and the locator. The
other endpoint of each edge also has to be a message, with its
own compatible exchanges. The example supplies neither of these
requirements. It refutes a proposed inference from local palette
richness alone.

## Verification boundary

Run `python3 scripts/probes/probe_list_palette_planes.py --full` for
the [arithmetic and BLS checks](../../../scripts/probes/probe_list_palette_planes.py)
and both C++ tables. The shorter invocation without the flag checks
the counts, the crowded line, the subset-sum example and the BLS
triples. The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ListPalettePlanes.lean)
covers algebraic identities, the Euclidean box test from the
basis inequalities, integer core counting and numerical implications.
The cyclotomic transfer, correspondence with the actual list and
finite enumerations are written or computational inputs. The
combination of the two projections with the forest count is a
proposal for this problem. No literature-wide priority is claimed.
