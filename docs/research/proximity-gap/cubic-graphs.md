# Nine cubics with seven agreements on sixteen sites

Take nine distinct polynomials of degree below four, each agreeing
with a common received word on at least seven of sixteen distinct sites.
Choose seven hits for each word. Join two words by an edge when their
chosen sets intersect in three sites. No pair can share more, by the
root bound. This also holds for interleaved words by taking a coordinate
where the polynomials differ.

Suppose no edge belongs to three triangles. Then the following hold
for the chosen sets.

* Every pair of nonadjacent words has exactly two common hits.
* Fifteen sites have population four and one has population three.
  Its three users have graph degree four. All other words have degree five.
* There is an edge $AB$ with two common neighbors $C,D$, which are
  nonadjacent, such that the four words have **no common hit**.

If the triangle hypothesis holds for **every** choice of the seven
hits per word, then every word has exactly seven actual hits. This
last hypothesis applies after excluding any configuration of two
adjacent words with three common neighbors.

## Edge counts

Let $e$ be the number of edges, $r_i$ the site populations and $d_u$
the graph degrees. The populations sum to 63. Moving one unit from
a larger population to a smaller one strictly decreases the sum of
pair counts if they differ by at least two. Thus
$$
   93=15\binom42+\binom32\le\sum_i\binom{r_i}2
       \le 2\binom92+e.
$$
For every edge $uv$, its endpoints have at most two common neighbors,
so $d_u+d_v\le11$. Sum over edges and apply Cauchy to obtain
$$
            4e^2/9\le\sum_u d_u^2\le11e.
$$
It follows that $21\le e\le24$.

The [finite graph check](../../../scripts/probes/sixteen_cubics/graphs.py)
finds no graphs in this range with $e>21$. It enumerates nonincreasing
degree lists summing to $2e$ subject to the squared degree bound. At
each vertex it chooses all its neighbors among later vertices that
are still needed to complete the current degree. It rejects an edge
violating the degree-sum bound, a degree impossible to complete, or an
edge with more than two common neighbors already present. Consecutive
later vertices with equal degrees and identical adjacencies to all
earlier vertices can be permuted to put neighbors of the current vertex
first. This preserves all earlier choices, so at least one labeling of
every possible graph survives. The counts can include isomorphic graphs.

With $e=21$, both site inequalities are equalities. This proves the
population and nonedge claims. For a vertex $u$ the sum of intersections
with the other eight words is $16+d_u$. Counting at its seven sites
gives 21 unless it uses the sole site of population three, in which
case it gives 20. This proves the degree claim and excludes ten of
the 90 graph records.

## A diamond without a fourfold hit

In each of the other 80 records, the verifier checks that whenever
$AB$ has two common neighbors $C,D$, the latter are nonadjacent.
The four vertices form a diamond with unique central edge $AB$.
Different central edges therefore give different four-sets.

Suppose every such diamond has a common hit. Its four words then
occupy a whole site, different for each diamond. The verifier collects
these required sites together with the three degree-four words as the
population-three site. In each record some pair occurs in more required
sites than its intersection permits, a contradiction.

As a consequence, write $h_C=|A\cap B\cap C|$ and similarly for $D$.
For the diamond without a common hit, $h_C+h_D\le3$. Neither can equal
three. If $h_C=3$ then $C$ uses no other hit in $A\cup B$, whereas
$D$ has six hits there, none in the core $A\cap B$. Thus $C,D$
could share only the single hit of $D$ outside that union, contradicting
their intersection of size two. After exchanging $C,D$ we have
$h_C\le1$ and $h_D\le2$.

## Excluding extra hits

Assume the triangle hypothesis for all choices. An extra hit can only
be at the sole population-three site, since replacing a chosen hit by
an extra hit at a population-four site would give population five.
Suppose $U$ has such an eighth hit and restore it. Each of the three
words at that site was nonadjacent to $U$ by the root bound. Since
$U$ already had degree five, it now shares three hits with each other
word. Deleting $U$ leaves a 4-regular graph on eight vertices.

For any edge in this graph, drop a hit of $U$ outside the at most
six hits it shares with the endpoints. This makes $U$ an additional
common neighbor. Thus each edge in the 4-regular graph belongs to at
most one triangle. A triangle would send six edges to the five other
vertices, producing a second triangle on one of its edges. The graph
is therefore triangle-free. The four neighbors of any vertex must
each meet all four remaining vertices, giving $K_{4,4}$.

Dropping any of the eight hits of $U$ now removes three of its
neighbors. The five remaining neighbors meet both parts, with at
least three in one part. The edge from $U$ to a neighbor in the
opposite part belongs to at least three triangles, a contradiction.

Run `python3 -B scripts/probes/sixteen_cubics/graphs.py` at the
repository root with Python 3.10 or later. The argument is a written
proof with a finite check and uses no assumptions on the grid beyond
distinct sites.
