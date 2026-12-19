# Testing proof strategies for the prime-field Paley conjecture

The goal is one bound uniform in the choice of prime and both subsets. Write $\chi$ for the quadratic character, including $\chi(0)=0$. For each $\epsilon>0$ we seek $\delta>0$ such that
$$
 \left|\sum_{a\in A,b\in B}\chi(a-b)\right|\le p^{-\delta}|A||B|
 \qquad(|A|,|B|\ge p^\epsilon,\ p\text{ sufficiently large}).
$$
This is the quadratic case of [Kim, Yip and Yoo, Conjecture 2.12](https://arxiv.org/html/2309.09124v3#S2.SS4). **This goal remains open in the repository.** A bound on cliques gives a useful test in the most biased case. The conjecture also has to rule out biases tending to zero more slowly than every negative power.

## A necessary condition for a biased rectangle

For every odd positive $N$ the [weighted spectral estimate](paley-spectral-core.md)
gives exact marginals and a relative bound $1/N$ on centered correlations.
For an $m$ by $n$ cut of absolute bias $\delta>0$, the weights use at least
$m\delta^{N+1}$ and $n\delta^{N+1}$ labels. They can have either sign.
To prove the conjecture by this route, one still needs to exclude these
weighted configurations for the quadratic character on large sparse sets.

## What complete cubic traces tell us

The [single-size statistic](paley-one-set.md) reduces the discrepancy
question to a uniform frequency bound for one residue modulo eight on
triples from a single set. The [mixed version](paley-regular-residues.md)
forces a common bias on many individual rows. Both leave an arithmetic
estimate on arbitrary sets open.

[Modulo eight](paley-distinct-tournament.md), complete cubic sums and the
field labels recover the signed matrix exactly for every odd prime. The
[local version](paley-distinct-cubic.md) for graph primes needs only the
rectangle labels and has error at most one per row. Both statements are
Lean theorems. An estimate on absolute trace size alone does not supply
the required residue distribution.

A [one-sided fourth moment](paley-distinct-positive.md) gives a sufficient
test on the original sets and a converse after retaining at least half of
each set. The remaining problem is to show that many triples cannot
simultaneously have too many positive fourth-row correlations on the same
sparse column set. The complete second moment leaves this possible.

## What the prize work supplies

The list problem points to a statistic that retains the actual signs. Puncture the binary words $x\mapsto\chi(x+b)$ to an arbitrary set $U$, completing a zero by one. A signed row sum records agreement with a binary center. A uniform bound on the number of distinct near-half agreements at **every** center, even after merging identical punctured words, would suffice. The [list equivalence](paley-labeled-row-decoding.md) proves this including the collisions. The operational Reed–Solomon formulas concern a different code. The [support comparison](paley-support-ranks.md) exhibits identical coding ranks with different quadratic discrepancy.

The most useful reduction from our point of view is the [four-site criterion](paley-four-site-rank.md). For a single set $X$, each failed four-column swap in $[I\mid P_X]$ over the ternary field contributes to a count $N$. If $n=|X|$, the exact signed fourth trace is
$$
 \operatorname{tr}((P_X P_X^*)^2)=n(n-1)(2n-3)
              +32\chi(-1)\left(N-\binom n4/4\right).
$$
A large rectangle forces a large trace. To prove the conjecture it suffices to save any fixed power of $p$ over $n^4$ for this trace at arbitrarily small polynomial sizes. It is especially useful that signs from projective changes of coordinates cancel in a trace. This makes it possible to use different coordinate systems without averaging away the desired quantity.

## Experiments in proving the missing estimate

### 1. Simultaneous signed interpolation

**Proposal.** The signed interpolation determinants work for every width, puncturing and vertex signing. Perhaps a large eigenvector spends more degree across its level sets than the separate inequalities suggest.

**Outcome.** Sorting the response, then integrating the optimal prefix costs, gives a squared operator cap $(1/2+\log(3)/4+o(1))n^2$ for $n\sim\sqrt p$. It cuts the upper singular proportion for $p\equiv1\bmod4$ to $0.738152+o(1)$, still far above $1/4$. For $|A||B|\le(p-1)/2$ every entrywise sign matrix passes these local inequalities even when all widths and restrictions are tested. That refutes the proposed implication from the inequalities alone. [Derivation, Lean endpoint and obstruction](paley-prefix-operator.md)

### 2. Keep the coefficients left after interpolation

**Proposal.** Two interpolants built from overlapping sites cannot spend their degrees independently. For a clique, expand the quotient after all forced roots are removed. The first Taylor coefficients at each site give differential equations. If the quotient degree is small, the pointwise equations become global. Testing them at the *other* roots should force the quotient to have impossible multiplicities. For a transitive tournament one can move the cut, retaining the logarithmic derivatives at every shared exterior site.

**Outcome.** For $p\equiv1\bmod4$ and clique size $n\ge6$ the [residual argument](paley-clique-residual-jets.md), [odd coefficients and infinity](paley-clique-odd-jets.md) and [short quotient calculation](paley-clique-short-quotient.md) give $2n^2-n+10\le p$. The comparison is to [Cochrane, Yip and Yoo, Corollary 4.6](https://arxiv.org/pdf/2608.02568#page=23), which forces residual degree at least four. The use of interpolation and differential identities is shared with that work. The distinguishing steps here are testing a variable-degree residual at every geometric pole and recentering its odd coefficients. This comparison does not establish bibliographic priority.

For $p\equiv3\bmod4$, [coupling shifted windows](paley-tournament-cuts.md) gives $n(n+1)\le2p+10$ for a projective set with zero singular four-sets, and an improvement from more windows. A separate stability argument forces a positive singular fraction already for $n/\sqrt p\to c>\sqrt2$. A single inconsistent sign can remove the high multiplicity of a root of the clique interpolant. Thus the exact polynomial argument has no immediate implication for a small signed bias.

### 3. Impose simultaneous compatibility of the puncturings

**Proposal.** After fixing two sites, all Mellin coefficients of the distribution of cross-ratios are constrained by positive semidefiniteness. Fixing more sites should detect an extreme fourth trace if these local tests determine how to assemble a single domain.

**Outcome.** Even conditioning on logarithmically many sites leaves a system of fractional moments with extreme fourth trace. The two-site spectral reduction is checked in Lean. At $p=83$ a finite test admits ten sites with zero singular mass through three anchors, while actual sets have at most nine. [Spectral reduction, proof and exact witnesses](paley-anchored-mellin-tests.md)

A stronger version asks whether every obstruction is caused by accidental algebraic coincidences. A [greedy selection theorem](paley-generic-restriction.md) allows a true biased rectangle to be restricted at very low cost until all sufficiently short algebraic relations are absent. In particular its four-site orbits are unique, and in every projective chart one can delete boundedly many sites to make sums and products of a fixed length unique up to permutation. Crucially, the same restrictions on which small sets may have nonzero mass are also consistent with the fractional countermodel. This refutes another proposed route through local compatibility. The selection theorem is useful independently because it reduces the general problem to domains with these properties.

### 4. Use the geometry of the actual lifts

**Proposal.** After squaring twice, the determinant of a pair of primitive row lifts specifies an integer lattice for the two character arguments. Its multiplier gives a family of correlations. Count how often each lattice can arise before applying multiplicative Parseval. This retains the dependence on the placement that is lost when all shifts are completed in the finite field.

**Outcome.** On dense subsets of the rational height-$H$ grid with $p^\epsilon\le H\le\lceil\sqrt p\rceil$ the fourth trace is $O_\xi(p^\xi H^6)$ at every odd prime. Relative to the trivial scale $H^8$ this suffices. The argument uses the external [Dirichlet zero-free theorem and verification record](https://math.mit.edu/~drew/grh/). The [Mellin estimates](paley-short-twisted-intervals.md), [lattice count and operator proof](paley-rational-height-operator.md) and [arbitrary-row variants](paley-height-arbitrary-rows.md) are written deductions. The external formalization is separate from the local Lean dependency graph.

**Why a covering proof fails.** The rational grid bound deteriorates when one keeps only a few sites from a large grid. For example, on the good sets above a grid of height $c m^{1/4}$ contains at most three sites in every chart. For a more general obstruction to summing over projective covers see the [counting argument for orbits](paley-orbit-covering-barrier.md). No argument here forces a biased set into a chart with sufficiently dense lifts.

### 5. Recover the configuration from its unweighted cross-ratios

**Proposal.** Once accidental multiplicative identities between three cross-ratios are absent, the unweighted support itself might remember the charts of the original set. If so, one could replace a uniform fourth-moment estimate by cancellation in a single structured character sum.

**Outcome.** This gives a [two-way criterion](paley-ratio-support.md). Quotients that are themselves ratios reveal exactly which pairs have a common ordered base triple. Maximal cliques in that graph are the normalized charts. Conversely three local tests on an abstract support make the average of its quadratic character the true average of signed four-site counts over a family of actual domains. A disjoint union construction shows that even the exact number of ratios, all the symmetries and logarithmically large components do not suffice. A power saving when the components have polynomial size is the missing assertion.

### 6. Amplify using rational combinations of independent sites

**Proposal.** Replace a site by a rational function of two or more sites. A formula carrying the old sign products to the new sign up to vertex weights could enlarge the sets before using a complete moment.

**Outcome.** The [rational amplification argument](paley-rational-amplification.md) rules out that universal rational identity except for a common fractional-linear change of single sites. It also gives cancellation for most charts whenever a mixed odd factor of the new sign moves under projectivities. This includes every rational output genuinely involving two sites against any nonconstant bounded-degree rational output on independent inputs. Three-site equivariant maps escape the chart argument. A square-field example has full signed bias and satisfies the typical-chart estimates. Independent changes of chart on the original edges leave only matched pair diagonals invariant, excluding even approximate uniform transfer by genuinely multi-input rational rules. Prime-field information is needed beyond those tests.

**Further result.** For a single shared parameter, the [rational family classification](paley-rational-families.md) identifies common projective postcomposition as the exact obstruction to cancellation for every fixed mask. Higher traces give power savings for every bounded-degree nonlinear rational function following a typical additive shift. The argument gives no improvement for an unmodified difference.

### 7. Replace interpolation by an equation for a logarithmic derivative

**Proposal.** Once the quotient has degree at least four, keep the remainders after interpolation at the residual roots. They should give a differential equation of small coefficient degree for the logarithmic derivative. Its many poles should then force polynomial identities in an independent variable.

**Outcome.** This gives a [growing residual improvement for cliques](paley-clique-riccati.md). The local equations exclude multiple roots and bound the residues at the remaining quotient roots. Their sum is too small for the coefficient fixed at infinity. An additional integer congruence handles the largest exceptional factor. The preliminary gain of $c p^{1/6}$ leads to a stronger inequality $5p\ge10n^2-4n+35$ for all sufficiently large eligible primes. The key steps are counting the vanishing orders at repeated roots, handling a quartic with two possible multiplicities, using the seventh centered coefficient on the quintic and comparing two quadratic equations when the determinant vanishes. The argument requires exact pair signs to start the interpolation, so a uniform estimate for signed rectangles remains separate.

### 8. Test the full row against a family of symmetric polynomials

**Proposal.** The central signed interpolation determinant splits at field shifts. Express the other widths as functions of the same row. Use the additional vanishing at balanced rows to consume the degree that could otherwise pay for rare, highly biased rows.

**Outcome.** A [staircase Schur identity](paley-staircase.md) couples every width to the central determinant and gives exact orders in terms of Euclidean remainders. The extra vanishing depends on the site labels. A [fractional model](paley-symmetric-multiplicity.md) can put polynomial mass on the all-positive row while matching all marginals on any fixed number of sites, all separate signed budgets and all bounded-degree symmetric multiplicity tests. These tests omit how the individual shifts fit together.

### 9. Keep the integer lift of an entire codeword

**Proposal.** Every signed response, including its value at infinity, reduces modulo $p$ to the half-rate projective Reed–Solomon code. If short integral lifts have a rigid enough form, the positions of the large entries might be controlled intrinsically.

**Outcome.** The [orthogonal basis and parity criterion](paley-integral-rs.md) retain all the information. The conjecture is equivalent to a bound on the sum of squares at coordinates whose parity differs from the normalized squared norm. This equivalence is sensitive to using the prime field. The [Lee weight argument](paley-lee.md) classifies a range of very short words, while [rounding and the fourth moment](paley-integral-concentration.md) reduce bounded absolute sums to a bounded part and a possible obstruction at the square-root scale. General signed sets of polynomial size need not have bounded absolute sum divided by $p$, so the argument does not give the required concentration bound.

### 10. Combine all thresholds after reducing a doubled word

**Proposal.** A determinant with repeated columns vanishes for trivial reasons. First divide the alternant by its Vandermonde with all variables independent. The resulting Schur polynomial still has a degree budget after identifying repeated variables, and its elementary symmetric functions of index below $p$ ignore a batch of $p$ identical constant signs. This gives access to the centered residues of the row sums. Doubling before centering makes the parity cost small enough to sum the estimates.

**Outcome.** The [periodic staircase bound](paley-periodic-staircase.md) eliminates the unbounded branch of the rounding argument for every fixed $K$. It gives a [classification above twice the prime](paley-lee-gaps.md), including all exact offsets near $2p$. The obstacle for discrepancy is quantitative. When $n$ columns are signed, the lower bound can be of order $p\log n$, whereas the absolute sum can be of order $p\sqrt n$. Even near this latter size the total squared norm budget $pn$ can accommodate $n$ entries of magnitude comparable to $n$ when $n^2=o(p)$. The new argument concerns all rows together.

### 11. Keep every coefficient vector, and force the row counts to be integers

**Proposal.** The periodic bound can be applied after division by two in the prime field. On a set of even size, sign sums become small integers off the zero rows and residues near half the prime on those rows. Their parity records the product of the signs. This gives a chance to constrain prescribed energy from complete products. A second possibility is to rule out a false configuration by testing every modular linear combination of the chosen columns.

**Outcome.** Two neighboring thresholds give a [joint inequality](paley-branch-energy.md) with equality at $p=17$ and six columns. The trace may be small, in which case the bound on prescribed energy is too weak. Worse, a [model with integer row counts](paley-integer-model.md) passes the entire family of periodic truncation inequalities, retains all the true zero rows and every bounded marginal up to a prescribed order, and still contains a polynomial-size all-positive rectangle. Its construction uses binary trace characters on blocks of rows and exact corrections on sign cubes. Neither the interpolation of each column at the named shifts nor the full matrix extension is enforced.

### 12. Transfer binary support to odd projections

**Proposal.** Replace a large Walsh coefficient by an exact relation over a binary quadratic residue code. Convolving a word with its nonsquare dilate forces every projection in half the directions to have odd counts. The reversed polynomial of a grid then has a square quotient. This halves the degree one needs to compare against the number of directions.

**Outcome.** The [projection argument](paley-local-degree.md) improves the leading square-root constant for the minimum distance of the prime-length binary codes to $\sqrt2$. Using three colors gives a corresponding $\sqrt3$ for the quaternary codes in the other two prime classes. Keeping the mixed coefficients past the interpolation gap [classifies equality and bounds complete split character sums](paley-odd-equality.md). The latter bound still allows all of a small prescribed set of rows to have the same sign. An arbitrary biased real sign matrix has no known implication of this kind for the convolution parity. The improvement applies to the coding and local-degree questions.

### 13. Control every partner by completing the space of forms

**Proposal.** A rational map is obtained from a pencil of binary forms. Two different columns determine the pencil. Instead of sampling the partner, sum a high power of the correlation over the whole pencil and then sum over pencils. The complete calculation can be done over extension fields, using the split character estimates from the repository.

**Outcome.** The [pencil moment bound](paley-pencil-moments.md) gives a power saving on a prescribed domain after almost every rational map of any fixed degree at least two. It works simultaneously for every polynomial-size partner chosen after the map. To transfer it back, multiply the original two linear forms by a common factor. In degree $h$ there are about $p^{h-1}$ such copies. The total moment bound still allows about $p^h$ exceptional pairs, leaving a factor of $p$ in the bound on the original moment.

### 14. Look for a single row at an original root

**Proposal.** In the symmetric sum kernel, choose a fixed-size subset with maximum total sum. If one row is small, changing that row for an exterior point controls the sum from the exterior point to the entire subset. Remove the subset and iterate. Opposite translations and a common dilation should then transfer a single test domain to all rectangles.

**Outcome.** The [one-row theorem](paley-one-row.md) proves this reduction with a deterministic error term. It suffices to choose one domain of size at least $p^{1-\beta}$ without opposite pairs and find one small internal row on each of its $\lceil p^\beta\rceil$-subsets, for arbitrarily small fixed $\beta$. The domain may lie entirely in the squares. This gives a vanishing resultant to prove for divisors of $X^{(p-1)/2}-1$. Detecting large rows by multiplication and rounding produces a polynomial of degree exactly $p-1$ as soon as one exceptional row exists. It cannot force the vanishing by a low-degree argument.

### 15. Compare moments in the first four extension fields

**Proposal.** A single bad complete sum has many possible spectra. Requiring its second, third and fourth extension sums to come from the same spectrum restricts them. Products of complete sums have known average signs because the sampled tuple has even length. This suggests optimizing the variance of a linear combination of the first two powers of each normalized eigenvalue.

**Outcome.** The [four-trace calculation](paley-four-traces.md) lowers the linear coefficient, for example from $63$ to $13$ at the tenth moment. It pays more for tuples with all multiplicities even. A linear remainder still permits large bias below the square-root scale. Also, [pulling a set back through a random split quadratic map](paley-pencil-moments.md#why-neither-quantifier-can-be-strengthened-by-this-average) preserves all the original responses up to small additive error. The quantifier fixing the input before choosing the map is essential.

### 16. Keep just one sign in the row test

**Proposal.** Restrict the affine dilations to the quadratic class making the desired cross sum positive. If the two internal terms can be controlled independently of the original sets, polarization will no longer require a lower bound on their internal sums.

**Outcome.** The extra term in the [signed average](paley-one-sided.md) is a difference kernel evaluated on squares of the output labels. Taking a domain without opposite pairs makes squaring injective and bounds this cost spectrally. It now suffices to find one row below a positive threshold on each admissible subset. Sets with bounded-degree coincidences can be excluded. The missing inequality still has to hold uniformly over the remaining sets.

### 17. Retain the entire histogram of each small group of columns

**Proposal.** Keep the actual prime-field labels, all signs including zeros, and the precise law for sampling an ordered tuple from an unknown set. One might hope that positivity on all observations involving logarithmically many columns would rule out too many very large responses.

**Outcome.** The [signed sampling example](paley-signed-sampling.md) keeps these local laws consistent, including arbitrarily rare observations. It achieves a power of $p$ in the sum of the normalized even powers. The obstruction fails positivity on the square of a sum over all columns, even though every individual summand in that expansion has a valid joint law. This separates local distributional checks from global constraints on one set.

### 18. Build the actual scalar list on a folded line

**Proposal.** Use the coefficient of $X^k$ to prescribe the sum of a $k+1$-site locator. Put the marker labels in a separate interval far enough from the root labels to force exactly one replacement. The zero evaluation site allows this construction on an ordinary finite grid.

**Outcome.** The [scalar list identity](paley-folded-list.md) counts exactly one listed word for each positive entry of an internal row. Its support witnesses failure of a joint explanation. The same construction works for any initial set of roots, even one giving maximal lists at every challenge in the test interval. Every pair of members of a list attains the pairwise hit bound. The missing estimate must use the specified quadratic roots and the restriction to challenges in the marker set.

### 19. Test global squares involving both sets of labels

**Proposal.** For each column use an indicator that it is constantly positive on the selected set. Force positivity of the square of any polynomial of bounded degree in these indicators and the site indicators together. This can see interactions among every pair of sites and columns, without first choosing a small group of labels.

**Outcome.** The [joint moment construction](paley-joint-positivity.md) prescribes the first $2d$ factorial moments of the number of constant columns by a signed combination of actual experiments. In the matrix indexed by mixed monomials, each nonconstant expansion term saves a square root after fixing all but two labels. For $\beta<1/(8d)$ this gives positivity on squares up to the stated degrees while preserving a large expected number of constant columns. The variance of its $(d+1)$st power is negative. The obstruction depends on $d$ and does not cover all possible degrees at fixed $\beta$.

### 20. Discard concentrated products of the root labels

**Proposal.** Squaring a row tests the character of $(x+y)(x+z)$. If a small number of highly repeated products drive the imbalance, a bound for collisions should remove that explanation. This uses the integer labels of the roots in each list.

**Outcome.** The [point-plane argument](paley-root-products.md) shows that a bias larger than every inverse power survives deleting $n^{3/2-\gamma}$ chosen product values on almost all of the rows, for each fixed $0<\gamma<1/2$. The corresponding assertion fails over quadratic subfields. The energy estimate bounds concentration of the products in a prime field, but a spread-out distribution can still give too much weight to squares. Uniform cancellation in the remaining sum is open.

### 21. Charge the diagonal to the original responses

**Proposal.** The Gram matrix contains a large diagonal even if there are no large responses. Test against odd powers of the column means, then use the tangent at each product of means to account for the diagonal. In the extension-field calculation put the first trace on the lower harmonic. This keeps the degree small on exceptional tuples and exposes a fourth moment in which repeated labels contribute positively on average.

**Outcome.** The [empirical transfer and four-trace bound](paley-gram-transfer.md) give $S_r^2+S_{2r}\le V_r$ and save a factor $p$ in the earlier error. At tuple length six the entire linear remainder cancels, but the error leaves a response bound of order $(p/m)^{3/2}$. For large fixed $r$ the linear remainder still allows $S_r$ of order $\sqrt p$. The two useful features occur at different orders.

### 22. Complete the family exactly at the interpolation threshold

**Proposal.** At $2r$ distinct points, the values of forms of degree $2r-2$ have just one parity check. Evaluate the character sum on that hyperplane exactly. Lower-degree forms can be retained by multiplying them by squares. This tests whether the cancellation at six sites can work at every order.

**Outcome.** The [parity-check calculation](paley-parity-check.md) cancels the leading term at every order, with error $O_r(1+(p/m)^r)$ for the Gram moment. The cost comes from all-even tuples, which force every form avoiding the sampled sites to contribute positively. At order four the identity separates split and irreducible quadratics for arbitrary signed weights and gives $V_2\le(5+o(1))p^2/m^2$. High orders in this completion have larger errors on sparse domains.

### 23. Move the product test by a nonzero shift

**Proposal.** A shifted product of two entries is a symmetric bilinear form in the labels. When its determinant is nonzero the corresponding projective involution is determined by the form. Count involutions placing four given inputs in a small target set, then use a covering argument to handle arbitrary vertex signs.

**Outcome.** The [involution bound](paley-involution-poles.md) gives a power saving after most common inversions for every translated sum and for every nonzero shift of a product at each of polynomially many prescribed centers. In contrast, for the product at zero shift the signed maximum is nearly one. Ordinary differences are preserved up to vertex signs. This rules out transporting the desired signed estimate by applying the same involution count at zero.

### 24. Recover a subset from the missing quadratic measurements

**Proposal.** Keep the quadratic evaluations on arbitrary unordered pairs before contracting against the site weights. The irreducible forms account for the energy missing from the split operator. If these rows determine the cut they might also force the required cancellation.

**Outcome.** The [complementary Gram identity](paley-pair-energy.md) bounds the cross-cycle norm by $p$. A modular interpolation argument shows that the split operator is invertible and that the irreducible squared measurements recover any cut with at least two points on each side up to complement. Those rank statements give no quantitative saving on sparse sets. The norm does strengthen the degree-four obstruction. Both extreme singular masses remain possible in the rank relaxation through $c\sqrt p$ for any fixed $0<c<1/\sqrt2$ and sufficiently large primes.

### 25. Fix the denominator and move the branch points

**Proposal.** Restrict the quadratic average to a line in the space of pencils. For a fixed source signing the responses over that line still enumerate all quadratic forms except one. With adaptive signs, expand the Gram power instead. The diagonal will cancel the leading term if the moving curve has an irreducible first cohomology representation. The problem is that several pairs of branch points can collide at once.

**Outcome.** The [prescribed denominator argument](paley-prescribed-pencils.md) solves the collision problem by splitting one cyclic group into two intervals. The resulting ordered collision operators act irreducibly in characteristic two. The written geometric argument gives a Gram remainder of order $\sqrt p$ for sufficiently high moments. This controls every signing for partners above $p^{1/4+\epsilon}$ after most shifts of a square, and also for the two other denominator types. A fixed source signing allows polynomial-size partners. Either estimate can miss the original linear map.

### 26. Count the exceptional maps on an entire surface

**Proposal.** For each bad map, the image of the second set has high correlation in a Gram matrix. Follow a walk from an image label to a bad map containing it, then to another image label. A high correlation persists through squaring the walk. On a bounded-degree surface, two image constraints usually leave only boundedly many maps. Remove pairs that leave a line of possibilities, and use point-curve incidence bounds to show that a walk using too many maps spreads too quickly.

**Outcome.** The [surface estimate](paley-projective-surfaces.md) gives a bound of $p^{1+\xi}/\max(m,n)$ on bad maps for sets of polynomial sizes $m,n$. This handles genuine differences at every nonzero shift after most common inversions. It gives a fixed-position estimate for $\chi(xy-c)$ on two sets of small additive doubling with $mn\max(m,n)\ge p^{1+2\xi}$ and $c\ne0$. At zero shift the conjugates of the identity yield only one map, so the same argument cannot bound the original discrepancy.

### 27. Combine the two averages with all the folded lists

**Proposal.** A large family of exceptional scalar lists specifies many signs of the very same function that occurs throughout the pencil and projective tests. Check whether those estimates already exclude the maximal lists, including when one can choose the scales after seeing the projective map.

**Outcome.** The [sparse modification construction](paley-sparse-scales.md) preserves the estimates while making every folded list maximal for a polynomial-size set of markers. Three scaled rows give a projective line, and two different labels on that line determine it. This bounds the cost of all possible scales. Exact multiplicativity fails in the modified example. The true character still has that additional constraint.

### 28. Replicate a weighted rectangle inside a larger progression

**Proposal.** A count of bad maps is useful at the identity if a single biased matrix forces many relative placements. Average a weighted progression over short steps. Retain the full second moment of visits to ordered image pairs. When the two sets admit many common steps, the two short progressions can instead be treated by cyclic convolution.

**Outcome.** The [amplification argument](paley-affine-amplification.md) gives operator norm savings in a common chart for two sets of bounded doubling and product of sizes above $p^{1/2+\epsilon}$. With one such set a concentration argument reaches below the balanced cube-root scale against arbitrary partners. There are also results for two different projective charts. Arbitrary source sets may expand too much under the required steps. The approach leaves that case open.

### 29. Charge all the large overlaps at once

**Proposal.** In the affine argument the concentrated part of the partner may meet many translates of the source progression. Use a difference between two partner points in a short cell as the step. A cluster of translates has a mixed ratio count that can be estimated without applying an individual discrepancy bound to every translate.

**Outcome.** The [mixed slope calculation](paley-mixed-slopes.md) balances the two contributions at $mn=p^{5/8}$ for one bounded-doubling set and an arbitrary partner. With two structured sets, [choosing the ratio of the amplification steps](paley-optimized-steps.md) independently of the original placement reaches $p^{1/6+\epsilon}$ for some pairs of directions. Aligned progressions do not gain from the ratio. Neither argument produces the required supply of steps on an arbitrary sparse source.

### 30. Count only the endpoints available at each step

**Proposal.** A single column and an ordered pair of nearby columns give different visit counts. Majorize both with functions having short Fourier support. Give every step its own function so that it only pays for its actual endpoints. Keep the zero frequency separate.

**Outcome.** The [Fourier packing argument](paley-dilation-packing.md) reaches $mn\ge p^{1/2+\epsilon}$ for one arithmetic progression against an arbitrary set, including arbitrary vertex weights. In one direction each nonzero frequency has few representations by integer factorization. For a bounded-rank box, the argument gives an explicit condition on the maximum multiplicity of products of a step and a dual frequency. An arbitrary source may supply neither a suitable box nor a useful multiplicity bound.

### 31. Measure repetitions of relative maps

**Proposal.** If many maps carry a large part of the partner back into itself, pairs of such maps share outputs. A third moment then forces their relative maps to repeat. Compare this energy with an upper bound obtained by varying the slopes. For clustered columns count the collisions of two ordered pairs from different cells using the unique affine map taking one pair to the other.

**Outcome.** The [energy estimate](paley-affine-energy.md) lowers the balanced exponent from $5/16$ to $43/144$ for a source of bounded doubling. The second count is necessary for this approach. For a partner consisting of many separated intervals, maps of slope one alone contradict the stronger collision bound one would like to use for every partner. The structured-source hypothesis remains in the replication and the translated incidence estimates.

### 32. Recover the pair statistic from a common span

**Proposal.** In the signed interpolation method take one coefficient space per column. Each pair of spaces measures an absolute Gram entry exactly. Try using their common span to give all pairs the same polynomial degree budget.

**Outcome.** The [shared span](paley-shared-span.md) is full unless a strict majority of rows are proportional on the chosen columns. Even knowing all the spans on three or more columns and all row restrictions retaining at least seven eighths of the rows can miss a constant bias in general sign tables. This leaves open an argument coupling pair spaces without replacing them by their span.

### 33. Find efficient projective copies inside a biased rectangle

**Proposal.** Even when a random set is expensive to cover, bias might force many returns under a suitable collection of projectivities. Use these returns to replicate the rectangle in small templates as in the progression proof.

**Outcome.** [Sampling inside any putative counterexample](paley-weighted-replication.md) can preserve its bias and bound every nonidentity projective overlap by a constant. For such restrictions even the exact norms of full template blocks cost too much under a triangle inequality with bounded reconstruction cost. This leaves open an inverse theorem on the original sets or an estimate retaining signs between blocks.

### 34. Use the same slopes on two different distributions

**Proposal.** A slope supporting many rich maps on the remaining partner also produces high overlap on the difference distribution of the partner and an enlarged progression. Use both families and iterate the relative-map bound on each.

**Outcome.** [Two iterations](paley-iterated-maps.md) give a product exponent of $8/13$ and a balanced exponent of $19/64$ with one bounded-doubling source. A scalar example saturates the first two inequalities and satisfies all their higher analogues. To continue this estimate one needs another constraint, for example on which slopes can be rich.

### 35. Lift a whole vector of traces

**Proposal.** In higher rank the step-frequency product lifts to an integer dot product. One dot product does not determine the individual coordinate products. If multiplication in a number field acts on the progression generators, lift all its basis multiples simultaneously. The resulting traces determine one algebraic product.

**Outcome.** [Counting divisors of that product](paley-field-packing.md) gives a uniform bound for varying fields of fixed degree with a cost determined by the multiplication matrices and the side lengths. In balanced boxes from fixed integral bases this recovers the rank-one product threshold. For generic pairs of directions there may be no quadratic relation of small height.

### 36. Let a contributing slope choose the cover

**Proposal.** Return to the original collision count. For one slope the admissible intercepts form a small sumset. Use this sumset to cover the partner and translate lines. For short character shifts keep the original progression.

**Outcome.** [Clustering at that slope](paley-intercept-cover.md) improves the balanced exponent to $8/27$ and the product exponent to $27/44$ for one bounded-doubling set. Charging both ends of directed edges recovers the loss from keeping only one size class of clusters. The argument uses the actual intercepts and still needs the progression on the source side.

### 37. Vary both derivative blocks and take the complementary source

**Proposal.** Put the two signed interpolation spaces in one determinant with two variable roots. Include conjugate roots in the count. The complementary source has opposite quadratic character sums but a disjoint zero set on the diagonal, giving a second determinant for an intersection calculation.

**Outcome.** [The intersection is completely accounted for](paley-jet-area.md). Its local lengths are explicit quartics in the absolute character sums, and all its points are rational. A plane curve of degree $L$ captures at most $O(Lp|A|)$ in squared sums. For all pairs of a small prescribed partner this still allows full bias. Prescribed pair contacts alone admit arbitrary sign tables by interpolation.

### 38. Erase every target pair

**Proposal.** Construct a coprime polynomial at the least possible degree by using the product of the two shifted powers in a single interpolation block. Exhaust the intersection estimate on each component separately, then test whether the estimate survives after omitting all target conditions.

**Outcome.** [The component argument](paley-jet-companion.md) gives uniqueness even after erasing the prescribed square for sets of comparable size $p^\beta$, $0<\beta<1/5$, for large primes. The missing implication is a quantitative one. Determining the trace from other contacts supplies no upper bound on that trace by itself.

### 39. Separate the signs of a squared contact

**Proposal.** Use weighted Gram matrices of the product and quotient interpolation blocks. Their cross block is identical. The two rank-one diagonal blocks leave a cofactor that can be evaluated by complementary interpolation.

**Outcome.** [The two factors](paley-signed-fiber.md) divide each squared order into consecutive triangular numbers. On each exterior fiber the quotient has an explicit divisor recovering signed correlations. A low-degree interpolation argument rules out independent sign choices. Control of the restricted divisor energy still requires an estimate using the prescribed labels.

### 40. Impose many polynomial conditions without changing the bias

**Proposal.** Restrict to one integer column sum, then choose multiplicities cancelling the moments of the labels and the sign products in the original field. The congruences might conflict with positive weights and a common bias.

**Outcome.** [The reduction](paley-divisible-contacts.md) works for any prescribed system of zero-constant polynomials within a degree budget. At logarithmic row count actual prime-field labels can still have bias tending to one with all sign products and many label moments annihilated. The restriction to polynomially many rows remains essential.

### 41. Compare both orientations at maximal correlation

**Proposal.** At equality in the rank-one degree bound, the two interpolation polynomials are pure powers of opposite locators. Their next coefficients should constrain one another.

**Outcome.** [The centered coefficients](paley-rank-one-equality.md) force simultaneous congruences. In the quadratic case, when both projective sets have size at least four, the sole exceptional sizes are six and eight at $p=73$. The Hessian quotient gives another constraint. Across all character orders there are only three exceptional parameter tuples, at $p=41,61,73$. The argument needs exact cancellation at the initial coefficients.

### 42. Keep every column and control many powers of its weight

**Proposal.** Solve the moment equations with weights from narrow prescribed lists, using one shared choice for every power. A large level set might then conflict with the rank of the weighted equations.

**Outcome.** [An additive basis argument](paley-power-lists.md) realizes every choice of targets in the column space, even with independent weighted row spaces. These conditions are available inside any large enough level, so the missing estimate must make additional use of the arithmetic of the labels.

### 43. Let each interpolation polynomial keep one extra factor

**Proposal.** Use the two residual roots as coordinates and compare expansions at a target where the logarithmic derivative of the source locator is nonzero. A third-order equation from both sets should impose an independent condition on the same expansion.

**Outcome.** [The fifth coefficient comparison](paley-rank-one-slack.md) and two integer resultants leave just three quadratic configurations up to projectivity. This also handles a residual root lying in its own source set. The first multiplicity step still requires all signs to factor.

### 44. Count poles when the residual has arbitrary degree

**Proposal.** Interpolate from the short side, take a logarithmic derivative to remove the high power on the long side, then compare two more coefficients. Repeated roots of the residual should cost at most two poles apiece.

**Outcome.** [The differential vanishes at every target](paley-rank-one-unequal.md), so an excess of targets forces many distinct residual roots. Equality in the degree count gives a second equation with one fewer degree available. The orbit at $p=79$ attains the first bound and defeats any unconditional improvement by one. The derivation still needs exact rank one.

### 45. Make the polynomial evaluations square

**Proposal.** If every column has the same large sum, products of its entries satisfy linear relations. Perhaps even a carefully selected subfamily cannot interpolate arbitrary values of the actual field labels while retaining enough bases for the low moments.

**Outcome.** [A square basis](paley-mask-basis.md) is available simultaneously for sign products and negative-entry indicators. Its supports use initial intervals of almost equal length on most of the chosen size-$k$ masks. An added block of vanishing relative size can carry the basis and contribute exactly zero to the bias.

### 46. Compare the agreement sets of two rows

**Proposal.** The half-sum and half-difference of two rows are signed indicators. Apply the prefix estimates to those supports, then average over a third row. Large average Gram correlations should force enough three-row volume to conflict with concentration in the top singular value.

**Outcome.** [The normalized fourth trace](paley-agreement-trace.md) is at most $0.638+o(1)$ when the rectangle has area asymptotically at least $p$ and both sides grow. Near the square root this gives an upper proportion $0.7285+o(1)$ for the singular minors at graph primes. These coupled tests still allow constant signs below area $(p-1)/2$.

### 47. Move an interpolation pole and test the resulting formal series

**Proposal.** If the rank-one interpolation leaves $o(\sqrt p)$ degrees, the residual terms are too small to encode many independent local expansions. Use both orientations to isolate a frequently occurring expansion, then move its center using a Riccati equation. This would allow specialization at points outside the original sets.

**Outcome.** The [degree-defect argument](paley-rank-one-defect.md) gives a written $\delta\sqrt p$ subtraction from the quadratic product bound. The fourth coefficient handles the exceptional cubic constraints. A [formal series calculation](paley-multiplier-primes.md) uses Frobenius at auxiliary primes to limit the residue possibilities to eight. The global sum of residues then contradicts near equality. This uses exact cancellation at all initial interpolation orders, a condition still missing for general bias.

### 48. Sum the target coefficients before eliminating them

**Proposal.** When the residual is linear, the two roots give a chart in which relations between the Taylor coefficients can be summed using residues. A few moments should suffice even when a coefficient in a single-site recurrence vanishes.

**Outcome.** The [moment determinants](paley-rank-one-moments.md) exclude one degree of slack in every character order above two. For equal sizes the first resultant has large prime divisors, including $67215979209739$. A fourth Taylor comparison removes all common prime divisors above $41$. For unequal sizes reversing the two sets suffices. This still requires rank one.

### 49. Compare to a binary center chosen from the top singular vector

**Proposal.** A comparison with an arbitrary center allows the weights to depend on the leading singular response. The disagreement bound then measures the gap from the spectral estimate. Use a freely chosen weight in Cauchy–Schwarz to compute this gap from the moments of a clipped prefix bound.

**Outcome.** The [weighted estimate](paley-weighted-trace.md) bounds the normalized fourth trace by $0.62803+o(1)$ at area $p$, hence the singular four-site proportion by $0.7210225+o(1)$ for principal sets of size asymptotic to $\sqrt p$ at graph primes. At area $0.952p$ a [four-block construction](paley-weighted-trace.md#a-limit-of-the-signed-determinant-estimates) passes every separate signed width estimate with trace above $0.63905$.

### 50. Fix the denominator and use the colors of a double cover

**Proposal.** Group the character factors in a projected Gram moment according to the column they come from. Concurrent hyperplanes need not obstruct cancellation if relations supported on one color cannot occur as coboundaries. A spare row label gives a direct test of this condition.

**Outcome.** For any prescribed source of size at least $p^\epsilon$, [most cubic projections](paley-paired-arrangement.md) have a power saving against every partner of size at least $p^\epsilon$, chosen after projection. This includes fixed cubic denominators and arbitrary prescribed offsets. The stronger joint sign estimate in four or more coordinates cannot hold in every direction. In particular, a fixed pair can agree everywhere on the first-coordinate image of a large quartic lift.

### 51. Force many equivalent projections of a bad rectangle

**Proposal.** Use a common projectivity of the two sets to preserve the operator norm and place copies in many directions of one lift. The partner can vary with the coefficient, so only the row labels need embedding.

**Outcome.** The [projection count](paley-projection-count.md) puts an upper bound on the sum of the Gram lower bounds supplied by one copy per coefficient. At small sizes this falls below the available moment budget even for bias one. Moreover, a restriction preserving the bias can have only $d$ full homogeneous directions in any sufficiently spread lift of dimension $d$. Allowing arbitrary offsets gives at most $d(p-1)+1+o(p)$ coefficient vectors.

### 52. Use the opposite signed maximum on every prefix

**Proposal.** Order the signed responses around the best binary input. The linear term of the chord bounding a squared row correlation can be integrated over the prefixes in this order. Each prefix is an input for the transposed matrix. Its energy is bounded by the smaller of the determinant estimate and the opposite full sign maximum.

**Outcome.** The [joint estimate](paley-joint-trace.md) gives a normalized fourth trace at most $0.614092431+1/b+2/b^2$ for area at least $p$ and smaller side $b$. It also improves eight thresholds below area $p$. The calculation retains the cost of partially overlapping negative neighborhoods. Local signed interpolation still accepts every sign matrix at area at most $(p-1)/2$.

### 53. Count which sampled rows must participate in an obstruction

**Proposal.** To prevent cohomological cancellation, a nonzero coefficient on a basis must survive the erasure relation after every unused index is adjoined. Count only bad intersections covering all those indices. Use two independent projections to remove a common matrix of weights.

**Outcome.** The [mixed projection bounds](paley-mixed-projections.md) improve the error from repeated sites to $O(p^t m^{-r})$ for the moment of order $2r$ on the cubic curve. They allow a fixed matrix of entrywise weights and adaptive injections of the column labels. They also rule out reproducing a biased rectangle by a diffuse signed combination of sufficiently small total variation. The [exact full-copy count](paley-projection-count.md#exact-full-coverage-with-several-maps-per-coefficient) permits several projectivities for each coefficient. Concentration on the identity remains possible.

### 54. Sample a projective involution from the actual rectangle

**Proposal.** Four inputs pick out the involution exchanging both pairs. Its negative determinant has exactly the sign of the four-corner product. Control the sampling probability of exceptional involutions by counting rich lines in the paired-products argument.

**Outcome.** For equal sides $n\ge p^{1/5+\epsilon}$ the [sampled operator](paley-paired-involutions.md) on the original two sets has power-saving expected norm after normalization. At $n\ge p^{1/4+\epsilon}$ we can include arbitrary prescribed entrywise weights. Conditioning on one determinant sign preserves both conclusions up to constants. We still need to use the independence of the original draws.

### 55. Localize the erasure argument at each flat

**Proposal.** A sampled tuple may have short affine dependencies. Erase a letter only at flats where its normal is independent of the other normals through that flat. Track which dependencies are necessary to keep a nonzero class through all these operations.

**Outcome.** The [contraction argument](paley-projection-contraction.md) gives an arbitrary-source moment error $O(p^{t-1}\rho^{r-1}+p^tm^{-r})$ with $\rho$ the largest hyperplane mass. It also works for independent projection experiments. The product of a line with a short moment curve shows that the error for affinely independent rows alone cannot suffice.

### 56. Remove large output fibers before testing a fixed matrix of weights

**Proposal.** Record both input and output labels. When the same output has too many high correlations, remove that fiber. A projectivity hits it at most once. The remaining bound on each fiber suggests cutting the spectrum of the matrix of tensor columns at the same scale.

**Outcome.** The [masked surface estimate](paley-masked-surface.md) recovers the same exceptional count as the unweighted calculation on any bounded-degree surface and over all projectivities. For sampled involutions the threshold with a fixed entrywise mask falls from $p^{1/4+\epsilon}$ to $p^{1/5+\epsilon}$. A mask adapted to the map itself could square every sign. The determinant sign remains open.

### 57. Retain all the three-label distributions

**Proposal.** Conditioning an involution on its determinant sign may disturb the original marginals. Perhaps using the estimates for the sampled operators together with those exact marginals will detect the sign.

**Outcome.** The [marginal construction](paley-paired-marginals.md) forces positive sign using a bounded density on the maps alone, keeping every proper marginal unchanged. Even tests that factor around a missing cross edge have discrepancy $O(n^{-1/2})$ between the two laws. The cost of reconstructing the sign from them is of order $\sqrt n$. A proof via these samples still has to use conditional independence or another property distinguishing the original law.

### 58. Close an alternating walk of projective involutions

**Proposal.** Resample one of the two pairs at a time and close the chain of labels. Its matrix trace retains a nonnegative moment of the four-corner signs. With one column at infinity the relative maps become affine, with a different center for each second row.

**Outcome.** The [projective walk](paley-involution-walk.md) has a power-saving operator estimate at every fixed positive size exponent in representations without projective special linear invariants. At sufficiently large fixed depth its identity probability times $p(p^2-1)$ equals one plus the scalar sign moment to arbitrary power accuracy. Improving the resulting leading constant from two to one with a power-saving error is equivalent to the unrestricted goal.

### 59. Count repeated rows in multiplicative copies at a shifted center

**Proposal.** A large character matrix on a set of products forces many row pairs with large correlation against the same labels. The shift changes which pairs can be reused. Move the center along with the rows to turn the multiplicative energy at that center into the triple energy of one larger set.

**Outcome.** The [shifted energy calculation](paley-shifted-energy.md) gives a power saving when $mn\max(m,n)\ge p^{1+\epsilon}$ for two sets with sufficiently small multiplicative doubling about distinct centers. The same argument covers an additive side of size $m$ and a multiplicative side of size $n$ under $m^2n\ge p^{1+\epsilon}$, without separating the centers. A common multiplicative center can have maximal energy. Arbitrary sets need not admit enough copies.

### 60. Use all available erasures twice and count the parallel pairs

**Proposal.** Erase a letter outside a closed set of sites. The surviving terms there must have its color. Use a different color to remove the survivors, then count degree-two configurations using the actual parallel lines on the source.

**Outcome.** The [two-pass estimate](paley-projection-closure.md) changes $p^{t-1}\rho^{r-1}$ to $p^{t-1}\rho^r$ in the projection moment when $r\ge D-2$ and $2r>D$. For two columns the example with a long line factor has this order. An exceptional coefficient can still include the identity.

### 61. Compare the same popular ratios in two different grids

**Proposal.** If the generators have few powers in common, count simultaneous ratio conditions on a narrow rectangular grid. If they have many powers in common, multiply by an element of the first progression and count the resulting ordinary differences. Both arguments have to control a set of labels carrying substantial mass, since a support bound alone allows a few popular labels to carry nearly all the character bias.

**Outcome.** The [two counts](paley-ratio-compression.md) give at least $N^{53/35-o(1)}$ labels at mass $N^{-o(1)}$. For shifted geometric progressions of length at least $p^{35/106+\epsilon}$ this gives a power saving with bounded weights on the first progression and a linear phase in the second exponent. For a common generator the threshold becomes $p^{5/16+\epsilon}$. The phase permits separation of the two product factors at logarithmic cost. Arbitrary column weights remain a problem below the cube-root threshold.

### 62. Resample a locator without changing its class

**Proposal.** The prescribed-product lists already give many possible messages. To handle their evaluation collisions, replace four agreement sites by four others with the same product. The ratio of locator evaluations is a product of four fractional-linear expressions. The paired-product incidence argument can bound its largest atom before we check whether the swap is valid.

**Outcome.** [Reversible exchanges](paley-locator-exchange.md) supply independent factors with both the uniform support law and the uniform distinct-label law. They imply a Paley operator saving at distinct centers for these families when the original grid has size at least $p^{1/6+\epsilon}$. The coding family is essential. Its labels can be much more numerous than the grid points. An unrestricted rectangle may have too few multiplicative factorizations.

### 63. Use the forced root in an average over evaluation points

**Proposal.** The joint character of a site and its shifted value controls the Fourier coefficient of the whole subset. A coefficient close to one forces many powers close to one. In a high moment, equal grid products mean that the difference of two locators already vanishes at zero.

**Outcome.** The [shift average](paley-locator-shifts.md) gives a nearly uniform law on all nonzero values outside a fraction $h^{-1/2+o(1)}$ of shifts for every polynomial grid size $h$. At length $2^{30}$ the exact bad-scalar count is $p-1$ at more than 99% of allowed shifts for both named primes. This gives operator cancellation there even at a common center. A small prescribed set of shifts can lie wholly inside the exceptional set.

### 64. Use every slope and exclude equal triples

**Proposal.** Keep a rectangular trace of the differences. Its smaller side has just the shared multipliers. Before counting incidences, average the difference multiplicities over all the original denominators. The pairs of equal triples already contribute a large term to the second moment, so separate them before applying Cauchy–Schwarz.

**Outcome.** The [weighted trace](paley-rectangular-trace.md) gives the progression threshold $17/52+\epsilon$ with one column phase. Applied to locator values at distinct centers it gives the ordinary mean threshold $17/104+\epsilon$ in the grid order. If the label laws have no small period, the operator bound improves too. This still relies on actual products and swaps in the support families.

### 65. Split the grid before conditioning on the product

**Proposal.** A valid exchange need only have positive probability in the asymptotic proof. At the named primes this can be prohibitively small. Instead sample the support through two independent random subsets of complementary halves of the grid. Average their absolute Fourier coefficients first, and isolate partitions on which conditioning on the grid product has high cost.

**Outcome.** The [partition argument](paley-grid-partition.md) gives an explicit normalized norm below $3/4$ on both named primes, for every allowed pair of shifts and distinct centers, under the uniform support law. A large set of nearly constant characters would force a multiplicative power matrix with few errors per row. Its Wronskian bounds the size of the set. Multiplicities remain essential to the partition law.

### 66. Move the centers while preserving each sign

**Proposal.** Replace $(x,y)$ by $(xr,t+y/r)$ where $x(r-1/r)=t$. This preserves the original quadratic sign after a row correction. If two independent multiplier choices retained comparable bias, the independent-factor argument might apply to a general rectangle.

**Outcome.** The [reciprocal swap](paley-reciprocal-swap.md) retains the original bias at typical centers only with a large cost in dependence. For balanced sets of polynomial size $m$ and hypothetical bias $p^{-o(1)}$, the squared density of the joint law relative to the independent choices must be at least $m^{1-o(1)}$ at almost every center. A four-site example over the prime field of order 43 loses all mean bias under independent recombination.

### 67. Isolate the pairs that can carry the signal

**Proposal.** Average a high even moment over all centers before choosing the joint law on lifts. Each unpinned value then costs at most twice the corresponding term of a complete character sum.

**Outcome.** The [higher moment bound](paley-reciprocal-swap.md#where-the-bias-must-come-from) saves a power outside identical and simultaneously negated pairs, even with a joint law chosen after seeing the center. This works for polynomial sizes $m\le p^{1/2-\epsilon}$ with one uniform marginal and for $m\le p^{1/4-\epsilon}$ without a marginal restriction. On the identical pairs the original rectangle survives unchanged.

### 68. Transfer a norm gap without factoring the distinct-label law

**Proposal.** Split off a multiple of the uniform support law from the uniform distinct-label law. The squared gain deteriorates with the number of labels, while the full-field estimate improves with that number.

**Outcome.** [Eliminating the two unknown sizes](paley-distinct-transfer.md) gives strict gaps above $2^{-40}$ and $2^{-41}$ at the named primes, allowing either convention on each side. The calculation also improves the support estimate to $0.68$ and permits $2^{16}$ arbitrary deletions. It requires an actual dispersed law on each set with a joint norm bound. That requirement remains unresolved on a general Paley rectangle.

### 69. Keep every pair marginal when moving the columns

**Proposal.** Apply one affine map to all transformed columns for each auxiliary label. Allow the law of the auxiliary label to depend on both tested labels, but insist that every pair remain independent and uniform. The separated matrices have power-saving operator norm at typical centers.

**Outcome.** [Alternating corrections on cubes](paley-affine-helper.md) allow exact recovery of any prescribed sign table with density at most $2+o(1)$, for arbitrary disjoint sets of size $n\to\infty$ with $n^{20}\le p$. Keeping just the pair marginals gives too much freedom. A reconstruction using a sum of products of bounded functions of pairs would need total absolute coefficient at least of order $n^{1/16}$.

### 70. Project one target onto two consecutive moments

**Proposal.** Distinct-index character products of consecutive lengths have small complete inner product compared with their two norms at the changeover between moment estimates. The same positive part of the target must have large projections onto both if the signed sum is large.

**Outcome.** The [joint estimate](paley-consecutive-moments.md) gives $\Delta\le(\sqrt{\sqrt3-1}+o(1))p^{-1/12}$ at sizes $p^{1/3}$ and $p^{5/6}$ and an analogous improvement for each consecutive pair of orders. At $(0.1\sqrt p,50\sqrt p)$ the signed determinant also forces energy outside the target and gives $\limsup\Delta<0.3973$. These improve constants in the specified regimes. The complete higher moment still costs order $\sqrt p$, which is too large for two smaller sets.

### 71. Use the same grid for anchors and partners

**Proposal.** At a deleted evaluation point, both anchor and partner pairs run over the same incidence configuration. Compare the squared masses and the removed masses in a single calculation, keeping the nearly constant characters and their products.

**Outcome.** [The overlapping-grid estimate](paley-deleted-center.md) extends the bounds to deleted sites. Uniform supersets still dominate a component of the support law, so the estimate now covers entire bad-scalar sets for the specified padded family despite possible extra labels. The argument still needs distinct affine centers.

### 72. Fill the last site by pairing reciprocal roots

**Proposal.** Choose the support from the orbits of $x\mapsto z^2/x$. Each pair contributes a fixed logarithmic derivative to the locator at $z$, so the same scalar also predicts the missing value on the pole fiber.

**Outcome.** The [reciprocal family](paley-reciprocal-fiber.md) fills the last site. Its label characters reduce to the deleted-site characters by squaring one frequency, with at most two preimages. On both named primes the construction has at least $0.49h^2$ distinct bad scalars, and comparison at different affine centers has normalized operator norm below $0.81$ for uniform paired supports. This does not address arbitrary sparse sets.

### 73. Move the additive shift by every shared power

**Proposal.** Let common multipliers vary the relative additive shift. Then both original progressions contribute to the difference count at full size. A mixed trace can use separate doubling estimates on the two sets. If common multipliers are scarce, the earlier shifted ratio estimate already suffices.

**Outcome.** [Common powers](paley-common-powers.md) give the threshold $p^{5/16+\epsilon}$ for two proper generalized geometric progressions of bounded rank with independent linear phases, and for multiplicative convolutions of two sets of bounded multiplicative doubling with separated weights. The ordinary mean on the locator families now has grid threshold $p^{5/32+\epsilon}$ for unrelated shifts. Control of the Fourier costs is still needed for arbitrary subsets.

### 74. Count extreme elliptic traces before averaging over signs

**Proposal.** A nearly sharp fourth moment requires a great many distinct four-site traces near a Hasse endpoint. Quantify the available parameters by expanding an even power of the normalized trace in symmetric powers. Compare this with how widely the labels spread under inversion at each of the four sites.

**Outcome.** [The endpoint estimate](paley-trace-endpoints.md) excludes full signed bias at $(\sqrt p/5,2\sqrt p)$ up to rounding. The gain over the Hasse coefficient there is of order $(\log p)^{-2/3}$. The repeated labels cost $O(p/m^2)$ in the fourth moment and the distinct labels still cost order $\sqrt p$. Thus taking absolute traces loses too much information for balanced small sets.

### 75. Count the rich projectivities without fixing an incidence

**Proposal.** Fixing one of four labels makes the collision estimate lose a logarithm. Interpolate directly on the space of matrices with an auxiliary evaluation point. A curve of solutions with high contact requires special treatment because zero differential in characteristic $p$ allows nonconstant functions.

**Outcome.** [The full incidence argument](paley-rich-projectivities.md) uses Frobenius and the first two derivatives of a fractional linear map. It gives at most $4375N^3/k^5$ projectivities with at least $k$ incidences among $N\le p$ points for $140<k\le\sqrt N$. The four-label estimate loses no logarithm. Five labels give a bound with a single logarithm. The absolute elliptic trace argument yields a fixed gap for every fixed $m/\sqrt p\in(0,1]$ at $n\sim2\sqrt p$ but still allows full bias for $n=o(\sqrt p)$.

### 76. Count rational square products by projection dimension

**Proposal.** The abc paper's moving binary forms bound a single dominant height. To handle comparable heights, pull the marked points back to a double cover carrying the entire square relation. At a divisor, total contact is even. Use several choices of independent coordinate differentials to turn this parity into positivity of the canonical divisor.

**Outcome.** [The square-product bound](paley-square-fibers.md) uses weak Bombieri–Lang and a fibered power to get uniformity in the form and twist. For $s$ coordinates from $b$ rational points and squarefree even degree $h>2s+2$ there are $O_{s,h}(b^{\lfloor s/2\rfloor})$ nonzero square products, with any fixed twist. With the external Dirichlet input this extends the Paley library argument to exponential heights. The remaining gap is the transition from rational squares to square residues at a single specified prime.

### 77. Count the odd boundary components of a whole rectangle

**Proposal.** Use the truncated Vojta inequality on the space of labeled configurations. At a collision involving both colors, only an odd number of labels of each color can change the square class. After a generic restriction, every fixed exceptional locus can be excluded even for lifts of unrestricted height.

**Outcome.** [The odd valuation bound](paley-odd-boundary.md) gives conditional concentration $O(m^{-t})$ for the product over $2t$ sampled rows and $2t$ sampled columns, $t\ge2$. It covers every rational twist and a prescribed polynomial range of squarefree parts after shrinking the restriction. The estimate is sharp by pairing. At the original prime the labels never collide, so this does not detect splitting there.

### 78. Use a shared Fourier variable for different steps

**Proposal.** Split the index intervals into residue classes so that both steps become the same. Control the sum of squared Fourier symbols over all residues on each short frequency interval. A long difference fiber forces the short integer steps that make this estimate useful.

**Outcome.** [The local Mellin estimate](paley-common-frequency.md) combines with the large difference-set estimate to give conditional cancellation for intersecting progressions at all slopes above length $p^{1/6+\epsilon}$. Fixed-degree polynomial phase weights reach $p^{1/8+\epsilon}$ by a rank-two energy argument. Arbitrary starting points can leave a large offset after the normalization.

### 79. Force four-site concentration through a sparse graph

**Proposal.** At density of order $1/m$ in the graph of pairs, extract four neighboring row pairs with enough pairwise common neighbors. Use a new column pair on each of the six links. Some columns then have degree four, so the divisor estimate gives height only on the ten central labels.

**Outcome.** [Choosing the heaviest surviving cross-ratio](paley-four-odd.md) bounds the remaining heights as well. Under truncated Vojta, the four-site small-squarefree-part probability is at most $46/m$ after any common twist on the selected restriction. Repetitions show the order is optimal. The squarefree restriction does not imply cancellation after reduction at the original prime.

### 80. Charge corrections across a full grid

**Proposal.** Work with the original sets. In a bounded-height chart, almost every determinant on a fixed large grid has a large part supported on primes dividing no other pair. Apply truncated Vojta to the whole grid to count repeated valuations. At high heights, separate ranges using the dimension of the field kernel, then test collisions of independent products within a range.

**Outcome.** [The correction threshold](paley-correction-budget.md) is sharp at $C=hk$ for all fixed even sample lengths $h,k\ge2$. The conditional obstruction applies without generic restriction or height bound. A field extension of polynomial degree cannot explain a positive proportion below this threshold. It does not force the original prime to distinguish different rational classes.

### 81. Keep the common residue until after choosing the phase

**Proposal.** At denominator $v$ the required symbols all use the same class modulo $v$. Approximate $v$ times their common frequency and absorb the extra rational phase into a character on principal units before applying multiplicative Parseval.

**Outcome.** [The improved estimate](paley-principal-units.md) removes a factor $v^{1/4}$ for arbitrary complex weights under Dirichlet nonvanishing. Its exact arithmetic test still covers at most $O(H^3)$ offsets at slope one in the short-length regime.

### 82. Divide out the repeated factors before summing characters

**Proposal.** Use a single list of popular divisors on the entire grid. Expand the correction test by finite differences on full prime powers. For the edge tested by a character, divide its determinant inside a projective residue class. Combine the Fourier symbols for different short coordinates at one frequency. Cells with unusually many shifted fractions force collinear integer points.

**Outcome.** [The conditional signed bound](paley-divisor-lists.md) passes the counting threshold at four sites and reaches every fixed exponent below $24/5$. It applies to arbitrary fixed lifts by covering low configurations with a small number of charts and partitioning the vertex sets. Controlling the signed contribution from the complementary large corrections would still be necessary.

### 83. Pack relations before counting the exceptional labels

**Proposal.** Avoid summing one bound per kernel class. Apply the
truncated height inequality to the product of disjoint witnesses.
One prime can then pay for only one crossing, even on this product.
Use the resulting restriction on short relations to find a small
set of labels meeting all witnesses. Control the cost of deleting
these labels by counting pairs of successful tests.

**Outcome.** [Packing](paley-packed-fields.md) removes the degree
factor for any fixed polynomial bound on the degree. Ordering common
neighbors by cross-ratio height gives a [24-label configuration](paley-marked-paths.md)
that separates genuine four-site events from repetitions. A large
bias would survive both exclusions.

### 84. Let the paths get longer

**Proposal.** Pick a time scale where a stationary random walk
gains little conditional entropy. This makes the interior of a path
unlikely to meet a short list chosen from its endpoints. Route a
subdivision through disjoint labels and place its core at a window
of maximum cross-ratio height.

**Outcome.** The [routed witness](paley-walk-witness.md) nearly
squares the saving on four distinct labels. It also rules out a
large class of explanations with arbitrary multiplicative vertex
factors. The argument sees a bounded kernel of rational classes
becoming squares in a single field. A modular square at the
given prime carries no such constraint.

### 85. Use many anchors to recover one label

**Proposal.** With a fixed polynomial height bound, put the
constraints on one site on a curve cut out by squaring coordinates.
More independent anchors increase the degree exponentially. Use
Walsh's bound to count possible sites. Encode the effect of all
unknown field factors through a small basis of rational ratios.

**Outcome.** The [anchor argument](paley-seed-compression.md)
gives an unconditional linear single-edge bound and a quadratic
count for four distinct labels, even with independent slot
functions. Both bounds are sharp in order. The height bound
and the scale chosen before sampling are essential to the count.

### 86. Recover the labels in the prime field

**Proposal.** Compare two collision witnesses that use the same
target but otherwise disjoint labels. A ratio eliminates an
arbitrary vertex factor. When two unknowns always occur together,
use interpolation in the other labels to recover them both.

**Outcome.** [Product reconstruction](paley-product-fibers.md)
bounds the number of samples sharing a product with a different
labeled graph by $O(m^{d-1})$. It gives almost maximal entropy
gain against small independent multipliers. A two-element
dictionary can force every sign even with this bound. The exact
entropy target for the uniform multiplier on squares remains open.

### 87. Identify the sharp loss under independent multiplication

**Proposal.** Count paths of equal endpoints in the multiplication
graph. Exclude short relations that change a labeled edge. Use the
reversed walk to test whether a repeated label can exchange only
part of its component.

**Outcome.** The [sharp list theorem](paley-noisy-products.md)
matches the example of multiplying by independent copies of
whole components. It remains sharp after correcting every edge
into the squares. The support size required for the exact
index-two entropy test exceeds the range of a fixed list.

### 88. Measure the leading error in recovery

**Proposal.** Represent all square ratios by the quotients of
two fixed progressions. Ensure both multiplication maps are
injective by excluding only a small set of ratios after common
inversion. Split by the two vertex signs to recover an unweighted
rectangle.

**Outcome.** The [square cover](paley-square-cover.md) gives an
exact intersection identity, an entropy formula, and a linear
test comparing one product set with a fixed progression. The
individual product sets can have maximum size even in the
monochromatic logarithmic example. A sharp upper bound on the
intersection at polynomial sizes is still needed.

### 89. Shift the progression on every edge

**Proposal.** Add a nonzero product of a row and a column
factor. Bound the concentration of relative shifts by following
two projections of a walk. Complete the progression and use
character orthogonality.

**Outcome.** The [signed estimate](paley-progression-shifts.md)
saves a power on arbitrary parent sets for almost every generator
with simultaneous control over all allowed shifts. The same
proof works for an array switched into the squares. Passing
back to zero requires an extra property of the additive grid.

### 90. Distinguish the same translate from the same progression

Adding an independent power on each side makes the two
progressions depend on one generator. A signed average over
that generator could hide large adapted cuts. The
[nonnegative four-factor average](paley-geometric-sumsets.md)
handles those cuts. A simple root belonging to only one
factor prevents the product from being a square. The count
uses the orders of roots over the algebraic closure, so the
argument includes short progressions and both singleton
parents. A separate collision estimate handles the passage
to ordinary sets. For the longest lengths the two-center
and torus estimates meet the short-length argument.

In the [rank-one shift problem](paley-progression-shifts.md#a-stronger-exponent-on-the-full-sets)
the same four labels have another use. The cross-ratio
eliminates the adaptive vertex factors and controls the
mean number of close pairs in a column. Neither method
bounds the term where two common additive translates
cancel exactly. Its coefficient before merging repeated
representations is $1/H$.

### 91. Preserve the law on four labels

A bias-preserving choice of one square cover can distort a
fourth moment. The [sampling argument](paley-pole-marginals.md)
instead uses a real score on two rows and two columns and
proves positivity for every separating functional. A second
polynomial uses one pole for rows and one for columns. Its
degree at each pole is at most two, which allows a fourth
moment estimate using just eight labels at that pole. This
leaves a square-root loss in the number of labels at each
block. The exact inclusion law survives iteration.

The [finite increment](paley-pole-marginals.md#the-exact-bias-gain)
uses the variance forced by the diagonal of the sampling
kernel. An upper bound on the original mean would require
a larger increment or a separate arithmetic obstruction.
The guaranteed increment vanishes at a monochromatic rectangle.

### 92. Separate matching centers and count prime strides

The [translated union formula](paley-translated-unions.md)
uses a line incidence bound to control duplicate representations
for small translating sets. Once a translating set exceeds
$p^{1/8}$, a subset of that size already pushes one of the
unions above the square-root threshold. The only terms that
remain come from matching centers.

For a square progression, one bad generator would force many
large windows at prime strides. Reduced rational slopes make
the corresponding pairs of field parameters distinct even
across generators. The existing torus moment thus bounds
the number of bad generators in absolute terms. It still
allows exceptional generators.

### 93. Separate rare label choices from the total number retained

For a long word of prescribed pole signs a single label can
be retained very rarely. Ordinary mean-square normalization
of the separating score then need not give a useful positive
margin. The [sign-cell proof](paley-sign-cells.md) conditions
on the labels carrying large coefficients and uses the dual
inequality to control the fourth moment of a test polynomial.
Keeping only sign products involving many poles makes the
singleton terms small enough to compare both retained counts
through logarithmic moment order.

The resulting distribution preserves all fixed moments through
a prescribed degree at sufficiently small polynomial sizes.
It can even be supported on outcomes above both expected
sizes. The same method preserves the unknown four-cycle
statistic. An independent upper bound on that statistic
would be needed for unrestricted discrepancy.

### 94. Use all the translating centers in the Gram estimate

The [intersection matrix](paley-translated-energy.md) bounds
the loss from keeping only one representation per label.
For large losses on both sides, rescale the chosen slices
into a single column set and count the row pairs they share.
When a map between copies has only one representation on
the centers, compare pairs of maps and keep two of their
slope restrictions. This lowers the sufficient exponent
from $3/8$ to $150/409$. Removing the repeated column
pairs spectrally improves it to $15/41$, with the limiting
case now coming from (8) in the note.

At the cube-root length even the diagonal of the copy count
prevents this estimate from saving a power. The formula
for the surviving matching blocks also leaves the unshifted
multiplicative case open.

### 95. Use two poles to isolate the quadratic coefficient

The [product comparison](paley-pole-spectrum.md) uses two
complete character sums on independent poles. The square-root
errors multiply, and the fourth-trace budget supplies the
additional saving needed after summing over characters.
The selected labels keep the exact joint marginals even
though all these spectral conditions hold simultaneously.

This works on arbitrary polynomial-size parents. It still
leaves the quadratic term at the identity comparison. Moving
the pair of zero and infinity as a set breaks the exceptional alignment and gives
a different test, in which that term disappears.

### 96. Cancel the row diagonal before summing over generators

The [geometric Gram moment](paley-geometric-gram.md) uses the
branch points associated to the exponents of odd multiplicity.
On asymmetric supports, the divided inertia operators detect
every distance. Their invariant spaces would force incompatible
conditions on the first and last nonzero coordinates. The
resulting trace main term cancels the row diagonal.

For [arbitrary adaptive rows](paley-geometric-adaptive.md)
the same generator may give many representations of a pair.
First rule out clustering in short multiplicative intervals.
Then count walks in which each exponent increment has a
different prime denominator. The endpoints recover those
denominators. This suffices for a power saving when the
product of the two sizes exceeds $p^{1/4}$ by a fixed power.
The moment budget alone permits all the labels at equality.

### 97. Compare the same responding rows in two directions

The [image bound](paley-response-images.md) tests every
restriction of a set of large responses. Repeatedly keeping
the labels that occur often gives a target whose size pays
for the maps retained. The [two-direction comparison](paley-direction-mixing.md)
uses a second such target on rows that still have many
first hits. A quotient of maps determines both of them
when the directions differ. This makes the incidence count
effective already for $r^2M^3\ge p^{2+\epsilon}$.
Near the square-root length one can instead use expansion,
including an [affine word calculation](paley-affine-words.md)
when the directions share a fixed point.

The gain is simultaneous control across independently
chosen column sets. Concentration in just one direction
remains possible in the estimates, and an arbitrary set
need not admit the required transformations.

### 98. Keep the signs when lifting each column to all its representations

If many maps send the columns into a small union, we can
exchange the number of maps and the number of columns.
The [comparison of different directions](paley-transverse-orbits.md)
uses this to enlarge the set of positions tested against
one template. At equal lengths above $p^{2/5+\epsilon}$
the simultaneous spectral bound now needs only a polynomial
number of transformations.

Inside one direction, the [signed average](paley-orbit-energy.md#keeping-the-phases)
retains the correlations of the two singular vectors.
Near the square-root length a large norm forces a large
output for a single character input. Applying the inequality
again to this input and its full output forces a character
on the row side too, even for arbitrary rows. The ratio
of the two characters is in the large spectrum of the columns.
For cosets in one subgroup these conditions are compatible
with a single large shifted character sum. Proving cancellation
in that sum requires more than the count of surviving twists.

## The remaining mathematical question

Take $h$ fixed but as large as needed before choosing a tiny fixed exponent $\beta>0$. Put $m=\lceil p^\beta\rceil$. Can the exact fourth trace on **every** good $2m$-set from the selection theorem be bounded by $O(m^4p^{-\eta})$ for some $\eta>0$? A proof for arbitrarily small such $\beta$ would close the original problem. Counting short multiplicative relations controls the average over characters, and localized positivity controls small conditional distributions. Both allow the designated quadratic coefficient to stay large in the estimates proved so far. A successful extension must use a further property of the joint distribution of the actual field labels.
