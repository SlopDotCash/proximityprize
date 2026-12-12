# Joint Fourier support of the three complementary matchings

Mikhail Izhutkin (@mashingaan)

The joint support needs at least **26,550 degrees before common gcd removal** and **24,835 afterwards** by the argument here. The [seven-column refinement](seven-columns.md) raises the latter bound to **25,707**. The first table isolates the rank argument. The second includes the exponent interval constraint. These are necessary conditions only. [Exact arithmetic and profile checks](../../../scripts/probes/probe_joint_matching_support.py)

At the first named half-rate MCA candidate, n = 2^30 and t = n/4+1, the three punctured error profiles yield the following necessary lower bounds on the number of different exponents in the union of the six pair differences. The argument works on a multiplicative subgroup of order n in any field admitting the stated punctured profile.

| Ordinary site counts (zero, two, three errors) | Original differences | After common gcd removal |
| --- | ---: | ---: |
| (0,5,0) | 26755 | 26755 |
| (0,3,1) | 29309 | 29309 |
| (1,6,0) | 24770 | 23170 |

The inputs are the [punctured four-word profiles](first-prime-punctured-four-list.md) and the simple-root observation in the [individual matching bound](half-successor-sparse-heads.md). Each pair of error sets meets at most once. The common gcd of the differences has roots only at all-correct ordinary sites and divides a difference having only simple grid roots.

## Two independent coefficient rows

Write F, G, H for the three products of differences on complementary pairs, formed either before or after gcd removal. They satisfy the signed Plucker relation by expansion. At a double-error site the matching joining the two correct heads gives zero. Both other matchings give nonzero values, since each factor compares an erroneous head with a correct one. Division by the gcd preserves this statement. Each matching can account for at most two such zero sites, since it contains two pairs and each error pair occurs at most once. There are at least three double-error sites, so at least two different zero patterns occur. The evaluation matrix has rank exactly two. This also proves rank two for the coefficient matrix.

All three products vanish at every ordinary single-error site. They also vanish at the all-correct site before division. Allowing the puncture, the union of their evaluation supports therefore has size at most r = 6, 5, 7 respectively before division, and 6, 5, 8 after division. The degree bound on the heads makes all product degrees less than n.

Take the three coefficient rows on any r cyclic indices in arithmetic progression with odd step. Fourier inversion expresses their restriction as the three evaluation rows on the common support multiplied by a nonsingular diagonal matrix and a rectangular Vandermonde matrix of full row rank. Indeed, the nodes are the inverse sites raised to the odd step, hence distinct, and the number of nodes is at most r. The restricted coefficient matrix still has rank two. In particular every such progression contains two linearly independent coefficient columns.

For the joint difference support S, these columns must lie in S+S. Summing the progression constraint over n cyclic starts at step one yields
$$
 2n\le r|S+S|\le r|S|(|S|+1)/2.
$$
The least integers satisfying this inequality give the table. The same argument applies separately to the union of any two matching product supports, since any two rows span the row space. In particular the all-correct profile after gcd removal still requires two independent columns in every eight-term odd-step progression even though its numerical lower bound matches the individual-product estimate.

## A stronger bound from the interval containing the exponents

All exponents in S lie in [0,n/2]. This allows an improvement in every row, including after common gcd removal.

| Ordinary site counts (zero, two, three errors) | Original differences | After common gcd removal |
| --- | ---: | ---: |
| (0,5,0) | 28677 | 28677 |
| (0,3,1) | 31414 | 31414 |
| (1,6,0) | 26550 | 24835 |

The following argument concerns only the integer exponent set. Its complex averages make no assumption about lifting finite-field coefficients.

Put s=|S| and k=floor(n/r). In each of the k disjoint blocks of r consecutive integers starting at 0, select two distinct sums supplied by the rank argument. For each chosen sum take one unordered representation. The ordered sum multiset has two copies of that representation unless it is diagonal. Add one copy of each diagonal pair to the multiset. The augmented multiset now has size s^2+s and contains four selected entries per block. In particular 4k is at most s^2+s.

For j in {1,2,4} set
$$
\theta_a=2\pi a/n-\pi/2,\qquad z_j=s^{-1}\sum_{a\in S}\exp(ij\theta_a).
$$
The original ordered pairs contribute $s^2 z_j^2$ to the sum of $f_j(u)=\exp(2\pi ij(u/n-1/2))$ over sums u. In a block, each selected value differs from the block integral average by at most $8\pi r/n$, by the derivative bound. The sum of the four selected values per block over all k blocks therefore differs from $(4/r)\int_0^{kr} f_j(u)\,du$ by at most $32\pi$. The full integral up to n is zero and the omitted interval has length less than r. Thus the selected contribution has magnitude below 112. The unselected augmented entries contribute at most $s^2+s-4k$ in magnitude, and removing the added diagonal costs at most s. It follows that
$$
s^2 |z_j|^2 \le s^2+2s-4k+112.
$$

Now let $x=\cos\theta_a$, which lies in [0,1] because a lies in the lower half of the degree interval. The identity
$$
16\cos\theta_a-8\cos(2\theta_a)+\cos(4\theta_a)-9
=8x(1-x)^2(x+2)\ge0
$$
forces $\max_{j\in\{1,2,4\}}|z_j|\ge9/25$ by averaging and taking real parts. Hence
$$
544s^2+1250s\ge2500\lfloor n/r\rfloor-70000.
$$
The second table gives the least positive integers satisfying this inequality. This obstruction uses only the length of the exponent interval and the two independent columns per block. It applies without any genericity condition on the six differences.
