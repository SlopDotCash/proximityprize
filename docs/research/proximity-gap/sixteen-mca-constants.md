# The full MCA cutoff at length 16 and rate one sixteenth

The code consists of the constants. Write $B=\lfloor q/2^{128}\rfloor$
and put $m=45$ if $q\equiv2\pmod3$ and $m=46$ otherwise.
For **every** smooth length-16 domain over $\mathbb F_q$ and every
positive width, the first failing error count is as follows.

| Budget | First failure |
|---|---:|
| $0\le B\le7$ | $B$ |
| $8,9$ | 8 |
| 10 | 9 |
| 11 through 13 | 10 |
| 14 through 17 | 11 |
| 18 through 27 | 12 |
| 28 through $m-1$ | 13 |
| $m$ through 119 | 14 |
| 120 and above | none |

For a finite entry $e$ the safe nonnegative radii are exactly $\delta<e/16$.
For the last row every radius in $[0,1]$ is safe. This is a written
classification with [a finite verifier](../../../scripts/probes/probe_mca_sixteen_constants.py).
The combinatorial and projective parts are not Lean-verified.

## From challenges to weighted lines

Merge equal received pairs into points $(a,b)$ of weight equal to the
number of their occurrences. At $t=16-e$ required agreements a bad
scalar $z$ corresponds to a line $a+zb=c$ containing at least two
distinct points and weight at least $t$. Indeed only then does the folded
word have the same constant value there while the two individual rows
lack a simultaneous explanation. This is the [weighted-line argument](repetition-four-center-threshold.md).
The width reduction is [interleaving stability](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean).

For $0\le e\le7$ the [apolar bound](apolar-unique-range-all-rates.md)
gives at most $e+1$ bad scalars, attained by the spike. At $e=0$ use
the direct zero-error argument. This already handles $B=0$.
Henceforth $q\ge2^{128}$. The maximum through the remaining counts is

| Required $t$ | 8 | 7 | 6 | 5 | 4 | 3 | 2, 1 or 0 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Maximum bad scalars | 10 | 11 | 14 | 18 | 28 | $m$ | 120 |

One can realize distinct projective lines as distinct scalar challenges.
Given any configuration below, choose a line at infinity avoiding its
points and the intersections of every two designated lines. Fewer
than $16+\binom{120}{2}$ points need to be avoided. The $q^2+q+1$
choices and at most $q+1$ excluded per point suffice. Choose the
excluded direction away from those of all designated lines. We can
also add a point in general position at any step by avoiding all lines
through already chosen pairs. These choices use only the stated field size.

## The packing calculation

For $3\le t\le8$, split any weight above $t-1$ into $t-1$ at the old
point and new singletons. Every counted line remains rich, since any
line using a split point contains another positive weight. Pick one
line per bad scalar and shrink its marked subset of points to an
inclusion-minimal rich set. No pair can occur twice. A point of weight
$i$ occurs on at most $\lfloor(16-i)/(t-i)\rfloor$ lines since the
remaining weights on those lines are disjoint. It also occurs at most
as often as there are other points.

For each integer partition of 16 with parts at most $t-1$, let $n_i$
be the multiplicity of $i$, and $N=\sum n_i$. Form capacities
$$
  n_i n_j\ (i<j),\qquad \binom{n_i}2,\qquad
  n_i\min(N-1,\lfloor(16-i)/(t-i)\rfloor).
$$
For a minimal rich subset with point counts $v_i$, subtract the costs
$v_i v_j$, $\binom{v_i}2$, $v_i$ in these coordinates. The upper bound
at capacity $C$ is zero if nothing fits, and otherwise is the maximum
of $1+f(C-c)$ over fitting costs $c$. Each step uses at least one
pair. This recursion intentionally forgets which individual points
are used. It gives the claimed upper bounds for $t=4,\ldots,8$ and
46 for $t=3$. The only partitions that could reach 46 have either
three or four double points and all remaining weights one.

For $t=7,8$ use one point of weight $t-1$ off a line with $17-t$
singletons. The joining lines and the singleton line give $18-t$
directions. For $t=5,6$ use two such heavy points and $18-2t$
collinear singletons. Include the heavy pair and the singleton line
to get $2(18-2t)+2$. For $t=4$ take eight double points with no
collinear triple. For $t\le2$ take sixteen singletons with no
collinear triple. The matching upper bound there is the number of pairs.

## Why three agreements depend on the field

The remaining issue is related to the [orchard problem](https://link.springer.com/article/10.1007/s00454-023-00556-3).
A rich line through a double point consumes at least one pair involving
a double point. With four double points there are at most $6+32=38$
such lines, so reaching 46 requires eight lines through triples of the
eight singletons. With three double points the bound is $3+30=33$,
requiring thirteen lines through triples of ten singletons. In each
case this many triples is the maximum by the point degrees, since
each point belongs to at most $\lfloor(s-1)/2\rfloor$ triples among
$s$ points. The triples must come from distinct lines.

Select a triple on each of these lines. On eight points the unused
pairs form a perfect matching. On ten points the unused pairs form
a star with three leaves and a disjoint matching of size three.
Indeed the six unused pairs have positive odd degrees at ten vertices.
Number the star center 0 and its leaves 1 through 3. The three triples
at 0 pair up the remaining six points by a matching disjoint from the
unused matching, so the two matchings make a six-cycle. We can thus
fix the three triples at 0 and the unused pairs as in the verifier.

Enumerating triangle decompositions of the remaining pairs gives
eight labeled completions in the eight-point problem and eighteen
in the ten-point problem, with these fixed choices. Up to permutations
preserving the choices there are just three rows.

| Points | Selected triples |
|---|---|
| Eight | 024 036 057 127 135 146 256 347 |
| Ten, first | 045 067 089 123 146 158 179 247 259 268 348 357 369 |
| Ten, second | 045 067 089 124 136 158 179 238 257 269 347 359 468 |

Here is a projective test allowing even accidental extra collinearities.
No three points of a frame in the next table are collinear. Indeed
the unused graph has no triangle, so an extra collinear triple would
use a pair from a marked line. A fourth point on that line would need
three unused pairs to its marked points. Only the center 0 in the
ten-point problem has that many, and both ten-point frames exclude it.
Each frame also avoids containing an entire selected triple.

Send the ordered frame to the three coordinate points and $[1:1:1]$.
The next point $i$ lies on the line through points $j,k$. Give it
vector $P_j+xP_k$ as indicated below. Distinctness implies $x\ne0$.
Now construct each remaining point by intersecting two of its selected
lines whose defining pairs are already known. These are distinct lines,
so the cross products in the verifier are nonzero without any division.

| Row | Frame | Next $(i,j,k)$ | Subsequent points |
|---|---|---|---|
| Eight | 0123 | 402 | 657 |
| Ten, first | 1245 | 312 | 78906 |
| Ten, second | 1235 | 412 | 78906 |

In the first ten-point row the remaining determinants require
$x^2-3x+1=(2x-1)(x^2-x+1)=0$. At $2x=1$ the first polynomial times
four is $-1$. Otherwise subtraction gives $2x=0$, impossible in the
odd characteristic of a field with a smooth 16-grid.

In the second ten-point row the two determinants are
$(x-1)f(x),(x-1)g(x)$ for
$f=x^3-3x^2+2x-1$, $g=x^3-x+1$. At $x=1$ points 7 and 5 coincide.
Otherwise the identity
$$
 (6x^2+3x-7)f+(-6x^2+15x-2)g=5
$$
forces characteristic five. A field of this characteristic with
$16\mid q-1$ has even extension degree, hence $q\equiv1\pmod3$.

The eight-point row is the [Möbius–Kantor configuration](https://mathworld.wolfram.com/Moebius-KantorConfiguration.html).
Its last condition is $x^2-x+1=0$. Conversely, in the order 0 through
7 take the frame followed by
$$
          [1:0:x],\quad [1:x:1],\quad [1:x:x],\quad [0:x:1].
$$
At a root all eight selected determinants vanish. The other 48,
reduced to $a+bx$ modulo $x^2-x+1$, have $a^2+ab+b^2=1$ by the
integer verifier. Thus all eight points are distinct and no further
triple is collinear. This works even at the double root in characteristic
three. A root exists precisely when $q\not\equiv2\pmod3$, since its
negative is a root of $X^2+X+1$. Adding four generic double points
gives the full 46.

Finally, in every field under consideration there are seven triple lines
on eight points. Use $[t:t^2:t^3-1]$ for $t\in\mu_8$. The determinant
on three distinct parameters is their Vandermonde determinant times
their product minus one, with the subtraction inside the second factor.
Seven distinct exponent triples sum to zero modulo eight, and no line
can contain four. Adding the four double points gives 45. This proves
the remaining lower bound and the table.
