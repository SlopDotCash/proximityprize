# Recovering a cut from the low bits of complete cubic sums

For a prime $p\equiv1\pmod4$ put $s_{ij}=\chi(i-j)$ and
$$
 C(i,j,k)=\sum_{x\in\mathbb F_p}\chi(x-i)\chi(x-j)\chi(x-k).
$$
The sums use all field labels. For each $i\in A$ make a graph on $B\setminus\{i\}$
by joining distinct $j,k$ when
$$
                    p-3+C(i,j,k)\equiv4\pmod8.
$$
Write $w_i$ for its clique number. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDistinctCubic.lean)
proves, for arbitrary finite sets including overlapping ones,
$$
 \left|\sum_{i\in A,j\in B}s_{ij}
   -\sum_{i\in A}(2w_i-|B\setminus\{i\}|-1)\right|\le |A|.
$$
The cliques here belong to auxiliary graphs defined by residues of cubic sums.
The estimate concerns the signed sum on the entire original rectangle.

## The three zero positions

Expand $\prod_{t\in\{i,j,k\}}(1+\chi(x-t))$ and sum over $x$.
The first moments vanish, each mixed second moment is $-1$, and the
third is $C$. Away from the three labels each summand is divisible by eight.
At a label the summand is four precisely when both incident signs are positive,
and otherwise zero. A triangle with zero, one, two or three positive edges
has respectively zero, zero, one or three such vertices. Thus the residue
test is exactly majority of the three edge signs. For $p\equiv3\pmod4$
the edge signs are antisymmetric and this majority step fails.

## Recovering the signed sum

The positive neighbors of $i$ form a clique in the auxiliary graph and the
negative neighbors an independent set. If the number of positive neighbors
is $d_i$ then $d_i\le w_i\le d_i+1$. The row sum is exactly
$2d_i-|B\setminus\{i\}|$, giving the stated error.

There is a robustness consequence on paper. For disjoint $A,B$ compare
two symmetric sign tables whose majority tests differ on $D$ triples with
one row in $A$ and an unordered pair in $B$. For row $i$, let $u_i,v_i$
count flips from positive to negative and vice versa. Two flips of the same
kind force a different majority, regardless of the change inside $B$.
Hence $\sum_i[\binom{u_i}2+\binom{v_i}2]\le D$. With $z_i=|u_i-v_i|$
this implies $\sum_i (z_i-1)_+^2\le2D$. The two cut sums differ by at most
$2|A|+\sqrt{8|A|D}$ by Cauchy–Schwarz.

This supplies an additional test for synthetic models that prescribe both
sides of a cut. The [integer array model](paley-integer-model.md) matches
bounded marginals on one set of labels. Matching these mixed marginal
residues on the union, with the same symmetry and diagonal zeros, would
force the cut to agree up to the error above. The missing estimate is
cancellation of the centered clique counts for every sparse column set.
A size bound on the individual complete cubic sums cannot predict their
residues modulo eight.

## The other prime class with extra labels

Here is a written variant for $p\equiv3\pmod4$. Orient $i\to j$ if
$s_{ij}=1$. In the same expansion the number of vertices with both
edges outgoing is zero for a directed cycle and one for a transitive
triangle. Thus $p-3+C(i,j,k)\equiv0\pmod8$ detects a directed cycle.

Fix $i$ and form the graph of cycles through $i$ on **all** other labels.
Every edge goes between the two classes of size $(p-1)/2$ determined by
$s_{ij}$. For $i\to j$ the number of completions $j\to x\to i$ equals
$$
 \tfrac14\sum_{x\notin\{i,j\}}(1+s_{jx})(1+s_{xi})=(p+1)/4.
$$
Indeed each linear sum contributes one after deleting the two labels,
and antisymmetry turns the mixed term into the negative of a complete
two-point sum, also one. Reversing the starting edge gives the same degree.

Two vertices in the same class must have a common neighbor since twice
their degree exceeds the size of the other class. Opposite classes have
none. Hence $s_{ij}s_{ik}$ is exactly $+1$ if and only if $j,k$ have
a common neighbor in this graph. These products recover the signs
up to simultaneous reversal by comparing edges sharing an endpoint,
then using an intermediate edge for disjoint pairs. In particular the
absolute rectangle sum is determined. Restricting the graph to $B$
can lose all the common neighbors, so this argument does not provide the
same local test as the symmetric case.
