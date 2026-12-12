# Packing square classes across disjoint grids

Can a single field explain the positive signs of Paley products if
we choose the lifts and the field after inspecting the whole cut?
For the [four-site](paley-four-odd.md) and
[larger sample](paley-odd-boundary.md) arguments the elementary
union bound loses the full field degree. A field of degree $m^B$
then threatens to overwhelm a probability of order $m^{-1}$.

There is a way to remove that loss. Use truncated counting on a
**product** of configurations, so a prime shared by several
configurations contributes just once. This excludes short relations
among the corrected classes of disjoint witnesses. The kernel can
then accommodate few disjoint witnesses. A second counting step
limits how many samples can pass through the remaining exceptional
labels.

This is a conditional written argument. Its external hypothesis is
the rational-point case of
[Theorem A in the Vojta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex),
with truncation once for the entire reduced divisor. We have not
verified that manuscript.

## Uniformity and the sample size

Fix $1\le s\le t$ integers and $B,C,\epsilon>0$. For every sufficiently
large prime $p$ and arbitrary $A,B_0\subseteq\mathbb F_p$ of sizes at
least $p^\epsilon$, there are disjoint $U\subseteq A,V\subseteq B_0$
with $|U|=|V|=m=\lceil p^\beta\rceil$ for sufficiently small fixed
$\beta>0$. For a prescribed kernel bounded by one in absolute value,
the absolute normalized sum drops by at most $O(p^{-\epsilon/2})$.

Take arbitrary rational projective lifts of the labels with their
prescribed reductions. Independently sample $2s$ rows and $2t$
columns uniformly with replacement, in either orientation. Put
$$
 F=\prod_{i=1}^{2s}\prod_{j=1}^{2t}[x_i,y_j],\qquad
 \operatorname{sf}(q)=\prod_{\ell:\,v_\ell(q)\ {\rm odd}}\ell ,
$$
where brackets denote determinants. On this **same** restriction,
for every choice of lifts, every number field $K$ of degree at most
$m^B$ and every twist $c\in\mathbb Q^\times$,
$$
 \Pr\{\exists q\in\mathbb Q^\times:
    \operatorname{sf}(q)\le m^C,\ cqF\in K^{\times2}\}
       \ll_{s,t,B,C,\epsilon} m^{-s}.                              \tag{1}
$$
For $s=t=1$ the right hand side can be taken to be $46/m$.
Only $q$ can depend on the sample. The exponent is sharp for $c=1$
by repeating each pair of rows, an event of probability $m^{-s}$.
All degrees are even, so projective rescalings do not affect (1).

## An exclusion for disjoint copies

Fix an integer $l>4B$ and write $\lambda=B/l<1/4$. We use two
kinds of configurations, with all vertices distinct within a copy.

* Complete bipartite graphs with even sides $6\le r,d\le4t$,
  normalized by three labels. Write $N=r+d$ and $h$ for the sum
  of the logarithmic heights of the $N-3$ moving labels.
* The [22-label graph](paley-four-odd.md#why-force-a-sparse-graph)
  with four row pairs, one central column pair and six auxiliary
  column pairs. Use the normalization there, with moving core height
  $h_c$ and total moving height $h_a$. We only need copies with
  $h_a\le109h_c+O(1)$, using the absolute constant in that proof.

Write $F_i$ for the product of the edge determinants in copy $i$.
Take $1\le j\le2l$ vertex-disjoint copies of a single shape. On
the product of the corresponding smooth compactifications take the
sum of the pullbacks of the reduced odd divisors. This is again
a reduced simple normal crossings divisor. The canonical classes
add and the external sum of the big bundles is big. At a good
finite place the intersection multiplicity is the sum across
copies, and its parity equals the parity of the valuation of
$\prod_i F_i$. Thus the [product truncation argument](paley-correction-budget.md)
gives, off a fixed proper locus, the following inequalities:
$$
 \log\operatorname{sf}\Big(\prod_i F_i\Big)
 \ \ge\
 \begin{cases}
   \displaystyle\frac{\sum_i h_i}{3N^3}-O_{j,N}(1)
        &\text{for complete grids},\\[4pt]
   \displaystyle\frac{\sum_i h_{c,i}}{14}
         -\frac{\sum_i h_{a,i}}{28\cdot109}-O_j(1)
        &\text{for the sparse graph}.
 \end{cases}                                                       \tag{2}
$$
Indeed the effective divisor comparisons and tolerances in
[the complete calculation](paley-odd-boundary.md#a-divisor-calculation-on-configurations)
and [the sparse calculation](paley-four-odd.md#paying-for-the-twelve-auxiliary-coordinates)
add over the factors. At a crossing we use
$2\mathbf1_{n>0}\le n+(n\bmod2)$ for the **total** multiplicity $n$.
Adding separate lower bounds for squarefree parts would be invalid.

Use the [strengthened generic restriction](paley-odd-boundary.md#excluding-all-exceptional-configurations-at-once)
with $M=\lceil m^a\rceil$ and fixed $a>1$ so large that
$$
  a/4>56C,\qquad a(N-3)/(3N^3)>12C\quad(12\le N\le8t).
$$
The product normalization is dominant because the labels in
different copies are disjoint. Pull back and clear the exceptional
polynomials for every ordered shape and copy count, including
the four-label height tests. There are finitely many fixed degrees
and arities. Taking $\beta$ sufficiently small gives the stated bias
loss and ensures every moving height is at least $\log(M/4)$ for
all lifts. With seven moving core labels in the sparse case, (2)
implies
$$
 \operatorname{sf}\Big(\prod_i F_i\Big)>m^{jL},
 \qquad L=12C\ \text{for complete grids},\quad
        L=56C\ \text{for sparse graphs}.                            \tag{3}
$$

Let $\mathcal H$ be the kernel from rational square classes to
square classes over $K$. Independent classes in it generate a
multiquadratic subfield, so $|\mathcal H|\le[K:\mathbb Q]\le m^B$.
Call a copy admissible if $[q_i F_i]\in\mathcal H$ for some
$\operatorname{sf}(q_i)\le m^L$, with the height requirement above
in the sparse case. Here square brackets around a single number
denote its rational square class.

For $D$ disjoint admissible copies of one shape, choose one such
$q_i$ per copy. The products of their classes over $l$-subsets are
all different. Equality for distinct subsets gives a nonempty
symmetric difference of size $j\le2l$ where the product of the
$F_i$ has squarefree part at most $m^{jL}$, contradicting (3).
Consequently
$$
                 \binom Dl\le m^B,\qquad D=O_l(m^\lambda).           \tag{4}
$$
A maximal disjoint family therefore supplies a set of
$O_{l,t}(m^\lambda)$ labels meeting every admissible copy, by
taking its union and combining the finitely many shapes.

## Four sites

For a twist $c$ let $E(C,c)$ count successful pairs of unordered
two-element subsets, one per side, using the test in (1).
Take a hitting set $Z$ from (4) for the sparse shape. Delete its
labels. Among the remaining labels there are at most $43m^3/4$
successes, both for $(C,c)$ and for $(2C,1)$.

Indeed, above this threshold the [sparse graph extraction](paley-four-odd.md#why-force-a-sparse-graph)
still works. Its entire pruning charge is at most $43m^3/4$ using
the original $m$, even if some labels have been deleted. Choose an
edge of maximum cross-ratio height after pruning. This gives the
required height comparison on the resulting graph. Its product
modulo squares comes from an even number of successful rectangles,
at most 28. The twist cancels and the product of their corrections
has squarefree part at most $m^{56C}$. Thus this is an admissible
copy avoiding $Z$, a contradiction.

Charging $m^3$ for each deleted label first gives
$E(2C,1)\ll m^{3+\lambda}$. To improve the charge, fix a row $x$,
and let $d_J$ count partners $x'$ for which $\{x,x'\},J$ succeeds
with parameters $(C,c)$. Two distinct partners give a success for
$(2C,1)$ on the pair of partners and $J$. For fixed $x$ each such
output has at most two ordered preimages. Hence
$$
 \sum_J d_J(d_J-1)\le 2E(2C,1),\qquad
 \Big(\sum_J d_J\Big)^2\le m^2\Big(2E(2C,1)+\sum_J d_J\Big)
                         \ll m^{5+\lambda}.
$$
The same estimate holds for a fixed column. Deleting all of $Z$
therefore costs $O(m^{(5+3\lambda)/2})=o(m^3)$ successes at
$(C,c)$. For large $m$ this proves $E(C,c)\le11m^3$. Four orderings
and at most $2m^3$ samples with a repeated site give (1).

## Larger samples, including unequal lengths

Suppose $t\ge2$. Keep only the labels of odd multiplicity in each
sample. Their supports have sizes $k,d$, both even. For fixed
supports the number of original tuples is
$$
                       O_{s,t}(m^{s+t-(k+d)/2}).
$$
Choose one occurrence per odd label and pair the remaining positions
inside each side. If a support is empty its probability is already
$O_{s,t}(m^{-s})$.

Take a hitting set $Z$ from (4) for all the complete shapes.
Fix the intersections of the two supports with $Z$, a total of
$h$ labels, at a cost of $O_{l,t}(m^{\lambda h})$ possibilities.
After possibly exchanging sides, let $u\le v$ be the numbers of
remaining labels. Then $u+v+h=k+d$ and $v\le2t$. Form the bipartite
graph of successes between outside $u$-subsets and outside
$v$-subsets with these fixed intersections.

**Common neighbors.** If two $v$-sets $J,J'$ differ in at least
six positions (symmetric difference), they have at most 16
common neighbors. Otherwise, relative to a base neighbor $I_0$,
the differences $I\triangle I_0$ span a binary space of dimension
at least five. Choose five independent differences. Their span
projects onto the full binary space on five pivot coordinates.
A word taking value one at all five pivots has weight at least
six by even parity.

If a generator already has weight at least six, take it, with weight
at most $2u\le4t$. Otherwise add generators in a representation
of the word until the first crossing of weight six. This produces
a word of weight at most $4+4=8\le4t$.

Express this word as the symmetric difference of an even number of
neighbors, at most six, by including the base neighbor if necessary.
Multiply the successful products on these neighbors against **both**
$J$ and $J'$. Fixed columns cancel between the two tests per neighbor.
Fixed rows cancel because the number of neighbors is even. The twist
cancels as well. Modulo squares the result is a complete grid on
the word and $J\triangle J'$, outside $Z$, with both sides even
between six and $4t$. The at most twelve corrections have combined
squarefree part at most $m^{12C}$. This contradicts the choice of $Z$.

**Counting.** For each $J$ there are $O_t(m^2)$ choices of $J'$
with symmetric difference less than six, since at most two elements
can be replaced. Write $E$ for the number of edges and $d_I$ for
the degrees on the smaller-support side. Counting ordered pairs
of neighbors at each $I$ gives
$$
  E^2/m^u\le\sum_I d_I^2\ll_t E m^2+m^{2v},\qquad
  E\ll_t m^{u+2}+m^{v+u/2}.
$$
This also works with an empty outside support. Since $u\le v\le2t$
and $t\ge2$,
$$
 \lambda h+\max(u+2,v+u/2)
 \le t+(u+v+h)/2=t+(k+d)/2 .
$$
Multiplying by the number of repetitions and summing the boundedly
many size patterns gives $O(m^{s+2t})$ successful tuples out of
$m^{2s+2t}$, proving (1).

For $t\ge2$ this argument also allows the twist to be the product
of two arbitrary maps from samples to nonzero rationals, one per side
(with nonzero values, and no algebraic constraint on these maps).
For each support independently draw a representative tuple with
the conditional law given that support. Run the graph argument
with the resulting fixed twists at its vertices. Each row factor
occurs twice and each column factor an even number of times in
the common-neighbor product. The resulting estimate is uniform
in the representatives. Averaging with the original support
probabilities recovers the claim for independently sampled tuples.

## Consequence for discrepancy

All determinants are units at the original prime. If the normalized
Paley sum on the restriction has magnitude $\delta$, two applications
of Jensen give
$$
  \mathbb E\chi_p(F)\ge\delta^{4st}.
$$
At least half the samples have positive sign, whereas for every
fixed choice in (1) only $O(m^{-s})$ of all samples admit that
explanation of their sign. Removing even an arbitrary subset of
the explainable samples changes the signed average by $O(m^{-s})$.
A hypothetical large discrepancy can thus survive the entire
exclusion. The restriction depends on the fixed exponents $B,C$.
Increasing either after choosing $\beta$ is not justified.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPackedFields.lean)
checks the injection into a finite group of exponent two, the
star inequality, the counting dichotomy, the support exponent,
the active-coordinate bound and the final pruning charge.
A [24-label refinement](paley-marked-paths.md) improves the
distinct four-site bound.
The product height theorem, its use in the selection, the graph
extractions and the asymptotic conclusion are written arguments.
