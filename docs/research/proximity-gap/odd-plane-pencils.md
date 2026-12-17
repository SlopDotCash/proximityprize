# Odd partners in a plane pencil

For a smooth 32-site coset at dimension two, the first MCA failure is
**29 errors** and the first list failure is **31 errors** for every
budget $1373\le\lfloor q/2^{128}\rfloor\le4959$ and every positive
finite width. This adds budget 1373 to the
[previous interval](affine-line-pencils.md). The safe real radii are
$[0,29/32)$ and $[0,31/32)$, respectively.

The new step concerns a full line with **two** sites. The planes through
it partition the other 30 sites. An odd-sized plane in that pencil
cannot be the only odd-sized plane. We will count the partners required
by this parity condition.

## Reduce to four plane types

Use the [line prices](affine-line-pencils.md) and the
[two local exclusions](tight-plane-exclusion.md). Work on an order-32
coset in characteristic zero or above $192^8$, or in the smooth
[budget band 1128–1412](hesse-budget-sieve.md). These assumptions
exclude the eight-point Hesse arrangement. As before count all
noncollinear spanned planes of size at least four, including any that
do not represent bad labels. A collinear configuration is immediate.

Suppose their count $M$ is at least 1374. Write $b_\pi$ and $\ell_K$
for the nonnegative plane and full three-site line surpluses from the
previous proof. With $U$ covered sites we have

$$
\sum_\pi b_\pi +\sum_K\ell_K+\frac{17}4(32-U)=1376-M\le2 .
$$

All sites are covered. A longest line cannot have $D\ge4$ sites. On
every possible plane through such a line the verified lower bound on
$b_\pi$ exceeds $2(x-D)/(32-D)$, where $x$ is the plane size. The
pencil partitions the other $32-D$ sites, already exceeding two.
The checker verifies this for 205,406 longest-line profiles.

For the 13,198 remaining profiles repeat the degree-sequence tests
of the previous proof with two units allowed. Exclude Fano and the
eight-point Hesse configuration also on subsets. At ten sites exclude
thirteen triples. For nine sites and ten triples use $E\le36$, and
for ten covered sites and twelve triples use $E\le49$. The surviving
planes with at least two full triples are exactly the following
possibilities in the relaxation. The last column gives a **fixed share**
of the plane surplus credited to each of its $a$ lines.

| $x$ | $a$ | local degrees | possible degrees on a line | $b_\pi$ at least | share |
|---:|---:|:---|:---|---:|---:|
| 5 | 2 | 11112 | 112 | 1/2 | 1/4 |
| 6 | 4 | 222222 | 222 | 1/5 | 1/20 |
| 7 | 6 | 2223333 | 233 | 0 | 0 |
| 9 | 10 | 333333444 | 333, 334, 344, 444 | 3/4 | 3/40 |

Each listed plane is active for all its three-site lines. Call the
seven- and nine-site planes **large**. The remaining possibilities
with $a\le1$ are ordinary three-point planes costing $1/4$, four-point
planes costing zero, and five-point planes costing $3/2$ or $7/4$.

## Charge lines by their local intersections

Write $r_i$ for local degrees and $d_i$ for global degrees in full
three-site lines. For a three-site line $K$ put
$c_{\pi K}=\sum_{i\in K}(r_i-1)$ and $p$ as in the earlier proof. Give
$K$ the charge

$$
G_K=\ell_K+\sum_{\pi\text{ active for }K}s_\pi
=\sum_{\pi\text{ active for }K}(p(c_{\pi K})+s_\pi)
  -7+\sum_{i\in K}\frac{17}{4d_i},
$$

where $s_\pi$ is the fixed share. In particular
$\sum G_K+\sum_{\pi:\,a\le1}b_\pi\le2$. Use
$\sum_\pi c_{\pi K}=\sum_{i\in K}(d_i-1)$. The following three
estimates are useful.

1. Each listed share satisfies $p(c)+s\ge3/4+c/4$.
   Also $17/(4d)+(d-1)/4\ge29/16$ for $1\le d\le15$.
   A line in at least three active planes therefore costs at least
   $3\cdot3/4+3\cdot29/16-7=11/16$. Call it costly. At most **two**
   lines are costly.
2. If a line belongs to no large plane, each active count is one or
   three. Then $p(c)+s\ge c/2$, and $17/(4d)+(d-1)/2\ge29/12$.
   Such a line costs at least $1/4$, so there are at most **eight**.
3. If a site has global degree one then every active plane for its
   line has shape 112 on that line. For this shape $p(1)+s=1$.
   The first site contributes $17/4$, and each other site contributes
   at least $25/8$ after including $d-1$ from the plane charges.
   The line costs at least $17/4+2\cdot25/8-7=7/2>2$. Hence
   **all sites have degree at least two**.

### Large planes have disjoint site sets

If two large planes share a site with no common three-site line through
it, each has at least two incident lines there. Pairing one such line
with the lines in the other plane gives at least two distinct active
planes in addition to its own. They are distinct because a plane
containing the outside line cannot contain two intersecting lines of
the other plane. Thus all four or more lines are costly.

If the planes share a three-site line, each has at least two sites of
degree at least three on it, by the table. Pick such a site common to
both choices. Each plane has at least two lines through that site
outside the other plane. Pair each outside line with three lines of
the opposite plane to get three distinct active planes. Again at
least four lines are costly. Both alternatives are impossible.

Since a line outside the large planes has only three sites, the at
most eight such lines can cover at most twelve outside sites at
degree at least two. Thus at least twenty sites are in large planes.
There must be **at least three** large planes.

## Pairing the odd planes

A seven-site plane contains $\binom72-3\cdot6=3$ full two-site
lines. A nine-site plane contains $\binom92-3\cdot10=6$. These demand
at least nine partners in total. For each such line choose another
odd plane in its pencil. Indeed $\sum_{\pi\supset K}(x_\pi-2)=30$
for a full two-site line $K$, so the number of odd summands is even.
No partner is large, by disjointness.

A partner can serve at most one demand from any one large plane, since
two distinct planes containing the same pair intersect exactly along
the line through that pair. Demands from distinct large planes use
disjoint pairs. A three-site partner thus serves at most one demand
and costs $1/4$. A five-site partner with at most one triple serves
at most two and costs at least $3/2$.

There is one more possible partner, a five-site plane with two triples.
Its triples intersect at the site of degree two. A full two-site line
there joins one noncentral site on each triple. Suppose such a pair
is also in a large plane. Each of the two triples is outside that large
plane, and meets it at a site of local degree at least two. Pairing
with lines through that site in the large plane gives at least two
distinct active planes besides the five-site plane. The latter cannot
contain any of those lines because its intersection with the large
plane is the two-site line. Both triples are therefore costly.

At most one five-site partner of this last type can occur. Its two
costly lines determine it uniquely. Their combined $G_K$ charge is at
least $22/16$, enough for all four two-site lines there at $1/4$
each. We do not add the five-site plane charge again. All other
partner costs came from planes with $a\le1$, outside the $G_K$ sum.
The nine demands therefore cost at least $9/4>2$. This contradiction
proves **$M\le1373$**.

## Scope and replay

As in [the 1374 argument](affine-line-pencils.md), scalar projection
preserves the chosen detecting triples, and 4960 labels are attainable
at three agreements. The list endpoint follows from interpolation on
two sites. Beyond the sieve band use the
[odd-characteristic 1410 bound](affine-four-hit-rigidity.md).
No claim about the exact smooth four-hit maximum follows.

    python3 -B scripts/probes/probe_odd_plane_pencils.py
    python3 -BO scripts/probes/probe_odd_plane_pencils.py
    scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.AffineLinePencils
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/OddPlanePencils.lean

The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/OddPlanePencils.lean)
checks the parity implication, site and line prices, the star count
given its incidence inputs, and the final integer contradiction.
The geometric reductions and partner choices are written. The local
classification uses exact enumeration and the previously verified
[projection census](tight-plane-exclusion.md).
