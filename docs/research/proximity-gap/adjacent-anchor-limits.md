# Optimal extra hits in the finite adjacent-anchor family

For the [two benchmark witnesses](adjacent-anchors.md) fix the sixteen
anchors, nine ordinary quotient roots, product exponent 3, and the
larger of the two dictionaries. Allow arbitrary allocations of its
tags. Every qualifying message can combine hits from different
anchors and from arbitrarily split allocations. The most extra
agreements attainable for a list exceeding the first budget are **14**.
For the second budget the maximum is **5**.

This is an optimality result inside the specified construction. It
places no restriction on other dictionaries, changes to the ordinary
part of the centre or polynomials outside this family. The first
failure for the unrestricted code is still unknown.

## Which assignments are covered

At each anchor allow every individual signed tag in the larger pool
after the rank cut at 2,400,000. Use the same tie rule as for the
witnesses. On the three representatives the last retained groups end
at ranks 2,400,000, 2,400,000 and 2,399,998 respectively, and the
smallest retained populations are 70, 62 and 62. The first-prime
selection lies inside this dictionary because its raw cutoff is
higher and every selected signed population is at least 85. The
lower verifier checks the latter inequality. No common assignment
to tied tags or symmetry among anchors is required.

Write \(h=2^{23}\). Use the ordinary symbols and \(h-1\) common zeros
of the construction. A candidate gets \(10h-1\) baseline hits.
The [single-anchor unit calculation](mu128-unit-ellipsoid-transfer.md#single-anchor-locator-values-and-roots-of-unity)
on each named prime says that equality of the locator values here is
equivalent to equality of the signed tags. In fact the unit calculation
gives equality of the leaf vectors for any two such supports, and the
phase then gives the sign. The normalization at an anchor permutes the
exponents by an odd multiplier, for which the same assertion holds.
Consequently each additional symbol at an anchor can help just one
tag there. Count an anchor and its tag together as one index \(v\).
Writing \(x_v\) for the number of sites allocated to that index,
\[
                     \sum_v x_v\le 15h+1 .
\]
Only this total restriction is needed in the upper bound. Let \(U\)
be the union of all supports served by at least one dictionary tag.
For \(T\in U\) let \(E_T\) list the incident indices. A support
outside \(U\) receives no extra hit.

## Paying for every qualifying support

Choose weights \(0\le w_T\le1\) so that for each \(v\)
\[
                   \sum_{T:\,v\in E_T} w_T\le c .
\]
If \(F\) is the family with \(\sum_{v\in E_T} x_v\ge g\), summing
the inequalities gives
\[
       g\sum_{T\in F} w_T\le \sum_v x_v\sum_{T:\,v\in E_T}w_T
                              \le c(15h+1).
\]
Add the upper bound \(\sum_{T\in U}(1-w_T)\) for the unpaid part.
Writing \(N=|U|\) and \(A=\sum_{T\in U}w_T\) gives
\[
                |F|\le N-A+\lfloor c(15h+1)/g\rfloor.
\]
All weights are multiples of one eighth. The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/AdjacentAnchorBudget.lean)
checks the weighted inequality after clearing this denominator and
the final two comparisons. The incidence data remain external.

## Computing the weights

Use the eight-element action in the construction. A vertex is an orbit
of individual indices. At an even anchor the stabilizer is trivial.
At an odd anchor the only additional operation is multiplication by
65 on the normalized exponents. The verifier pairs just the tags exchanged
by this operation. It does not merge two tags merely because their
populations are equal.

Here is the formula for the transformed sign. Let \(s\) be the sum
of exponent representatives and let \(P_3\) be the sum of the path
occupancies over leaves congruent to three modulo four. Multiplication
by 65 fixes the even indices. At an odd index it adds 64 for a
representative below 64 and subtracts 64 above 64. Let \(K\) count the
former minus the latter. The contribution to \(P_3\) modulo two counts
the chosen odd inverse-pair indices congruent to three modulo four
and the chosen nodes congruent to two modulo four. Each node of the
second kind has one such leaf child. Higher nodes have an even number
of such descendants. Summing exponent residues therefore gives
\(s=K+2P_3\bmod 4\). Thus the new sum is
\[
                   s+64K=65s-128P_3\bmod256 .
\]
On the two odd representatives \(s\) is even. The high sign bit
changes by \(s/2+P_3\bmod2\). The program checks the involution and
the population of every mate.

For each support orbit \(O\), put \(b_O=|O|\). Record an edge of
weight \(b_O\) with one vertex for every incident index of a
representative. Repeated vertices are essential here. Write
\(m_{Ov}\) for the multiplicity of the vertex containing \(v\), and
\(a_v\) for that vertex's orbit size. A credit \(d_O\) between 0 and
\(b_O\) gives every support of the orbit weight \(d_O/b_O\).
Its contribution to the load at \(v\) is exactly \(m_{Ov}d_O/a_v\).
This follows by transitivity on the individual indices of that vertex.
Only the proof weights are symmetric.

Start every vertex with capacity \(ca_v\). Give credits first to
edges of length one, where only the total for the vertex matters.
Next process edges of length two, then three, then all longer ones.
Within each pass use representative order 0, 1, 17 and increasing
signed rank within each representative. Ties use the mask enumeration
order of the [implementation](../../../scripts/probes/probe_adjacent_capacity.cpp).
Give each edge the largest integer credit up to its weight that fits
every remaining vertex capacity, subtracting its credit once per
occurrence. This enforces every load bound above. No optimality of
the weight selection algorithm is assumed.

The program checks the individual vertex population totals against
the independent signed rankings. The full union has **2,759,171,787**
supports and **3,790,338,464** incidences.

| Required gain | Price | Credit sum | Maximum possible by this bound | Budget |
|---:|---:|---:|---:|---:|
| 15 | 89 | 2,440,032,828 | 1,065,725,076 | 1,073,741,824 |
| 6 | 62 | 2,075,666,714 | 1,983,739,323 | 2,147,483,648 |

In each row even the relaxed allocation falls below budget. Monotonicity
and the two explicit allocations at the preceding gains prove the
claimed optima. The verifier uses Python 3.12 and a C++20 compiler
on a little-endian host with unsigned 128-bit arithmetic. The two
additional field checks use python-flint. The squared source
distance is at most 18 for two nine-element sets. Both basis orders
give just the origin in each prime's ellipsoid.

~~~sh
python3 -B scripts/probes/probe_adjacent_capacity.py
check=scripts/probes/probe_mu128_unit_ellipsoid.py
python3 -B "$check" --single-anchor --bound 18
python3 -B "$check" --single-anchor --bound 18 --reverse-basis
~~~
