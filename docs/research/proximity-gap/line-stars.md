# Excluding four ordinary stars on sixteen sites

Let \(P=2^{128}-159\), \(z=5^{(P-1)/16}\) in \(\mathbb F_P\), and \(x_i=z^i\)
for \(i\in\mathbb Z/16\). Consider the sixteen points \((x_i,y_i)\).
Call a pair **ordinary** if its line contains just those two points.

**Claim.** If no line contains four points, the graph of ordinary pairs cannot
consist of four disjoint copies of \(K_{1,3}\). Such a graph would have twelve
edges, leaving \((120-12)/3=36\) lines containing exactly three points.

This is the last case in [the length-sixteen line bound](three-line-agreements.md).
That proof supplies the reduction to this graph and the transfer of complete
collinearity patterns. Here we use one consequence of transfer. If a pattern
is realizable, so is its relabelling by \(i\mapsto ui+v\) for odd \(u\).
Translation rescales the abscissae, and the odd multiplier acts by a
cyclotomic automorphism after lifting the pattern to characteristic zero.
The new ordinates in the reference field need only realize the relabelled
pattern. All searches below run in the one field \(\mathbb F_P\).

## What one star forces

Take a star with centre \(h\) and leaves \(a,b,d\). The pair \(a,b\)
belongs to a triple with a unique third site \(c\ne h\).
Subtract the affine function through that triple from every ordinate.
Exactly \(a,b,c\) now have ordinate zero. Put
\[
R=\mathbb Z/16\setminus\{a,b,c,h\}.
\]
Each of \(a,b\) has exactly one ordinary neighbour, namely \(h\).
Consequently, at either anchor \(q=a,b\), equal values of
\(y_i/(x_i-x_q)\) pair the twelve sites of \(R\) into a perfect matching.
No pair belongs to both matchings, as its line would also contain \(a,b\).

The two matchings form alternating even cycles. Choose one bipartition
\(U,V\) of their union, with six sites on each side. For each anchor,
multiplying the six equalities along its matching gives
\[
\frac{\prod_{i\in U} y_i}{\prod_{i\in V} y_i}
=\frac{\prod_{i\in U}(x_i-x_q)}{\prod_{i\in V}(x_i-x_q)} .
\]
Eliminating the nonzero ordinates leaves the necessary condition
\[
 \prod_{i\in U}\frac{x_i-x_a}{x_i-x_b}
 =
 \prod_{i\in V}\frac{x_i-x_a}{x_i-x_b}.
\tag{1}
\]

[The local check](../../../scripts/probes/sixteen_lines/line_verify.py)
tests every anchor pair and omitted pair \(\{c,h\}\), with
\(\binom{11}{5}=462\) unordered bipartitions available for each.
It squares one side of (1) and compares it with the total product.
[The star generator](../../../scripts/probes/sixteen_lines/star_verify.py)
also checks the two products directly for anchor pairs
\((0,1),(0,2),(0,4),(0,8)\), expands by all relabellings, and checks
equality with the full table.

A **record** specifies the centre, its three leaves and a third site for
each leaf pair. We retain all choices allowed by (1) for which two distinct
prescribed triples share at most one site. Either the leaves themselves are
a triple or the record specifies three distinct triples. The exhaustive
count gives 3,328 records and 14 choices of centre and leaf set up to
relabelling. For a star whose leaves form a triple, the only representative
is
\[
 h=0,\qquad \{a,b,d\}=\{1,8,9\}.
\]

## A star with collinear leaves

Use the representative above, subtract the leaf line and rescale to
\(y_2=1\). Write \(Q=\{1,8,9\}\) and
\(R=\mathbb Z/16\setminus(Q\cup\{0\})\). The twelve ordinates on \(R\)
are all nonzero. Each of the three anchors \(q\in Q\) yields a perfect
matching on \(R\) by equal slopes.

[The search](../../../scripts/probes/sixteen_lines/star_search.cpp)
grows the connected component of site 2 in the union of these matchings.
At an anchor, a slope already seen twice is paired, and one seen once
is open. Reject any multiplicity above two. If any slope \(v\) is open
at \(q\), branch over all unassigned partners \(j\), setting
\(y_j=v(x_j-x_q)\).

One additional bound speeds this search. For each unassigned \(j\),
form the multiset of values \(v(x_j-x_q)\) demanded by all open slopes
\((q,v)\). The largest multiplicity is an upper bound on how many of these
slopes \(j\) can close. Reject if the sum of these bounds over \(j\) falls
short of the number of open slopes. Every extension must supply a partner
for each open slope, so a genuine component can always follow its branch.
When no open slope remains, the assigned sites form a whole component.

The search visits 90,731 nodes. The only closed components it reaches
have size eight (seven assignments) or twelve (eight assignments).

An eight-site component leaves four sites that must carry three disjoint
perfect matchings. To see the obstruction, use coordinates
\[
 s_i=(x_i-x_1)/y_i,\qquad t_i=(x_i-x_8)/y_i .
\]
The map is injective since \(t_i-s_i=(x_1-x_8)/y_i\). The first two
matchings pair equal \(s\) and equal \(t\), respectively. On four sites
there are two distinct values of each, so the sites form the four corners
of a rectangle in these coordinates. The third matching must pair
opposite corners. Its reciprocal slope \((x_i-x_9)/y_i\) is
\(\alpha s_i+\beta t_i\) for nonzero \(\alpha,\beta\), since
\(x_9\) is distinct from both \(x_1,x_8\). Equality on both diagonals
forces
\(\alpha(s_1'-s_2')=\pm\beta(t_1'-t_2')\) for **both** signs,
where the primes label the two distinct values of each coordinate.
This is impossible in odd characteristic.

For each of the eight full assignments, direct evaluation of all
\(\binom{15}{3}=455\) collinearity determinants away from site 0 gives
exactly 19 zeros. These are the leaf line and the six pairs through each
of the three anchors. Restoring site 0 adds at most six triple lines
because its three leaves are ordinary neighbours. Thus this case yields
at most \(19+6=25\) triple lines, contradicting 36.

## Four stars with no collinear leaf set

Join four records on disjoint sets of four vertices. Reject overlaps
among their prescribed pairs, counting both ordinary edges and the three
pairs within each prescribed triple. Distinct stars cannot specify the
same triple, since each would need two of its own leaves in that triple.

For the first record choose centre 0 and each lexicographically least
leaf set in its orbit, keeping every allowed third-site choice.
Every realizable pattern has such a labelling. At each subsequent step,
choose a record covering the least unused vertex. The resulting **seeds**
are partial triple assignments. Representatives may repeat, which is
harmless for exclusion.

| Stars with collinear leaves | Seeds |
| ---: | ---: |
| 0 | 415,932 |
| 1 | 142,876 |
| 2 | 28,032 |
| 3 | 0 |
| 4 | 384 |
| Total | 587,224 |

Only the first row needs further work. For each of those seeds subtract
an affine function so that \(y_0=y_1=0\). Insert the two pinning equations
and the twelve prescribed triple equations
\[
 (x_b-x_c)y_a+(x_c-x_a)y_b+(x_a-x_b)y_c=0.
\]
Mark as available all pairs that are neither ordinary nor already covered
by a prescribed triple. At rank below 15 choose an available pair
\(a,b\) with the fewest possible third sites. Try every \(c\) such that
both \(a,c\) and \(b,c\) remain available, insert its triple equation and
remove the three pairs. Every completion must take one such branch because
each nonordinary pair lies on exactly one triple.

Rank 16 forces the zero word, which would put all sixteen points on one
line. At rank 15 the kernel is a line, so all nonzero solutions have the
same pattern. The verifier finds a generator by back substitution and
checks its slope classes at each site. An ordinary neighbour must occur
in a singleton class and every other neighbour in a class of size two.
A successful generator or a complete covering at rank below 15 would
stop the proof. Neither occurs.

| Initial rank including the pins | Seeds |
| ---: | ---: |
| 12 | 3,995 |
| 13 | 41,106 |
| 14 | 370,831 |

The search visits 1,387,185 nodes and checks 643,969 kernel generators.
No seed survives. This completes the four-star exclusion.

## Reproduction

Run from the repository root with Python 3 and a C++17 compiler supporting
unsigned 128-bit integers. The seed file consists of four seven-integer
records per line. Each record gives the centre, the three sorted leaves,
and the completing sites for the three leaf pairs in lexicographic order.

~~~sh
set -e
build=$(mktemp -d)
src=scripts/probes/sixteen_lines
python3 -B "$src/star_verify.py" "$build/seeds.txt"
c++ -O3 -std=c++17 "$src/star_search.cpp" -o "$build/star_search"
"$build/star_search" "$build/seeds.txt"
~~~

All counts are checked with assertions. The programs use exact modular
arithmetic. This is a computer-assisted proof for the stated finite case.
