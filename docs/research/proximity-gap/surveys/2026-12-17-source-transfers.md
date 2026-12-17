# What transfers from the December source review?

The working question for each source was which step it changes in the
[grand challenge](https://proximityprize.org/). In particular a successful
MCA argument must account for a challenge that is nonjoint on **one**
qualifying support even if a different support is joint. The links below
pin the reviewed GitHub sources. These are source readings, without
independent builds of the external projects.

## An exact limit on the three-round accounting

[Saikat Kanjilal on two-weight Hardy inequalities](https://arxiv.org/abs/2611.16007)
uses reverse martingales and splitting atoms. Separating the integer atoms
of our nested caps led to the following finite sharpness result.
It uses no analytic estimate from that paper.

Fix a survivor and one additive degree coordinate in the
[removal calculation](../pp26-eighth.md). Write $B_i=E_i-s$ for the
remaining entry capacity in round $i$, $0\le i<m$, with
$B_0\ge\cdots\ge B_m=0$ integers. A removal vector has nonnegative integer
entries $r_i$ and must satisfy $\sum_{j\ge i}r_j\le B_i$. At nonnegative
rational prices $c_i$ let $M_{-1}=0$ and $M_i=\max_{0\le j\le i}c_j$.
Then

$$
 \max_r \sum_i c_i r_i
 = \sum_i (M_i-M_{i-1})B_i
 = \sum_j M_j(B_j-B_{j+1}).
$$

Replacing $c_i$ by $M_i$ and interchanging sums proves the upper bound.
Assign all $B_j-B_{j+1}$ units to a round $i\le j$ attaining $M_j$.
Any units assigned at or after round $t$ came from $j\ge t$, so together
they fit $B_t$. This attains the price with no splitting or rounding.
[Lean checks the maximum](../../../../ArkLib/Research/ProximityGap/Frontier/CascadeSharpness.lean)
for any number of rounds, with the input capacities specified by their
successive differences.

For the [projected eighth-rate calculation](../projected-eighth.md), run

```sh
python3 -BO scripts/probes/probe_retained_cascade.py --only sharpness
```

The [exact replay](../../../../scripts/probes/probe_retained_cascade.py)
uses all 84,322 distinct $(h,d,w)$ reservations including the empty one.
For height, jet degree and index respectively the maximum later price
divided by the Early price, rounded **up** to millionths, is
$0.420345,0.374651,0.453000$. Thus all three coordinates choose the
**same** first round. Even enforcing $H\ge D\ge W\ge3$ on a nonempty
aggregate removal leaves the price attainable in this relaxation.
In fact a single regular irreducible polynomial of exactly these grades
is $U_3+Z^{H-D}U_0^{D-W}U_1^W$, linear monic in $U_3$ with separant one.
This realizes the grades only. It supplies no interpolation or agreement
witness. To reduce the cost one must improve a price, shrink a cap, or
constrain which removed factors can actually appear. Merely tightening the
summation of these same terms cannot help.

## Changing the proof or construction

* [jonashertner/grand-capacity-rs](https://github.com/jonashertner/grand-capacity-rs/blob/a0acb2f3e46aa06e79347c25d5b35244cf8072e9/paper/main.tex) turns pair control into control of many rows under a global
  no-common-agreement promise. The direction argument can be used with
  different quantifiers. In our [operational lift](../operational-lossless-lift.md)
  we escape the kernels of all relevant support projections at once.
  This gives the scalar $P/q$ bound under the original witness-local condition.
  The [arbitrary-generator consequence](../operational-generator-lossless.md)
  only needs scalar line error below one, even for more seeds than field elements.
* [jonashertner/koala7014-proximity-gaps](https://github.com/jonashertner/koala7014-proximity-gaps/blob/70747ad77e0e6b601ca5292b28ceb729c1e0eaab/paper/main.tex) separates the auxiliary that isolates an object from the one used for
  persistence, with careful Frobenius accounting. This prompted a check of which
  bounds survive a change of auxiliary. Different removals may use different
  proper sections in the [retained cascade](../retained-cascade.md). A common
  pole or a common divisor cannot be inferred from common upper bounds.
* [Cochrane, Yip and Yoo](https://arxiv.org/abs/2608.02568) use differential
  identities for additive decompositions of multiplicative subgroups.
  The transferable step is to turn local Taylor information into one global
  vanishing count. In [the saturated determinant](../apolar-saturated-wronskian.md)
  inactive sites first rule out an identically vanishing determinant. One
  then charges the active sites on the normalized fiber product. A subgroup
  decomposition hypothesis is unnecessary for that argument.
* [Shuo Zhang](https://arxiv.org/abs/2612.10534) builds limit-periodic
  initial data through periodic approximations. This prompted a finite
  question about assembling choices at different sites. Our
  [local affine count](../affine-site-choices.md) allows arbitrary dependence
  between sites, including choices made in nested blocks. Sampling three
  labels obstructs such a construction if too many sites use only two
  functions. No differential-equation theorem is being invoked.
* [lyw-ops/paley-robust-cliques](https://github.com/lyw-ops/paley-robust-cliques/blob/a86575eb19cfe3bba0961883b9e2a52864fc076b/paper/main.tex) charges missing neighbors through ranks of Taylor data and uses
  signed triangles. In our setting the danger is charging a single image
  point for many branches. The [cyclic count](../apolar-orbit-weights.md)
  sums branch multiplicities and bounds their excess by a genus defect.
  A point count alone would give a false strengthening.
* [Egly443/lean-graph-extremal](https://github.com/Egly443/lean-graph-extremal/blob/cdd96c43e8cb0a95eba37eeaf8bf3ecf0e93baf9/GraphExtremal/Extremal/WeightShifting.lean) moves mass to an endpoint when a graph objective is convex along
  a nonedge. The extremum in the local-choice test goes the other way.
  We need a **lower** bound on a sum of cubes. Balancing masses and
  supporting tangents work even when the maximum occurs at a vertex.
* [So-Zes/oriented-subcubic-paley](https://github.com/So-Zes/oriented-subcubic-paley/blob/884fbb7e66d06390879675264ec98cf6653dac00/Draft/Certificates/PaleySpokes.lean) indexes finite witnesses by boundary data. This is useful when a
  general field argument stops at small orders. In the
  [scalar conic test](../conic-generator.md) each candidate plane can be
  checked against its available directions. Orders 17 and 19 genuinely
  behave differently for this construction.
* [lluiseriksson/erdos-lovasz-tihany-4-4-alpha-3-lean4](https://github.com/lluiseriksson/erdos-lovasz-tihany-4-4-alpha-3-lean4/blob/b73d8b8b4f6a402de2e387f59561c67a2f217471/paper/paper.tex) separates structural reductions for independence number at most
  three from small exceptional graphs. Our analogous split is by the
  size of a largest line, keeping exceptional small configurations explicit
  in the [four-site pencil argument](../affine-four-core-defect.md).
  A Ramsey cutoff for graphs does not give a cutoff for affine planes.
* [lluiseriksson/seidel-paley-snf-certificates-v2](https://github.com/lluiseriksson/seidel-paley-snf-certificates-v2/blob/6a821d5a2094a757963c278002a7f57ffb6b5d6b/paper/paper.tex) uses integral normal forms and cyclic carry counts to track the
  characteristic. For an integer minor a rank claim over the rationals
  still needs a prime-divisibility check before reduction. Our small-field
  controls therefore keep the prime in the certificate.
* [PrentendYan/paley-damage](https://github.com/PrentendYan/paley-damage/blob/3ab2ea934ab37df3e00b67384e732b12a0d78ead/README.md) separates a local game condition, a large-field character argument
  and finite decisions. Its documentation lists extra axioms for native
  evaluation. For the present project computations remain separately
  labelled until a kernel audit checks the corresponding theorem.

## Matching the target before using a bound

* [proximity-prize/proximity-prize](https://github.com/proximity-prize/proximity-prize/blob/b6e006810d99983abff2f36b8e9d0d87429bcb27/README.md) and its [contract comparison](https://github.com/proximity-prize/proximity-prize/blob/b6e006810d99983abff2f36b8e9d0d87429bcb27/ProximityPrize/Benchmark/ContractShape.lean) distinguish KoalaBear and
  binary profiles. A lower claim is at a specified point, while an upper
  claim covers a suffix of admissible radii. Neither by itself proves the
  two grand-challenge integer thresholds. We record an exact integer only
  with both adjacent sides established.
* [kz99/rs-ld-mca](https://github.com/kz99/rs-ld-mca/blob/9699ee7a6143f6efe1d8cfed84998a4f8c79c40f/RSListDecoding/Statements.lean) gives an all-rate formulation with a sufficiently large derivative
  order, interpolation and field-size hypotheses. Its [public interface](https://github.com/kz99/rs-ld-mca/blob/9699ee7a6143f6efe1d8cfed84998a4f8c79c40f/RSListDecoding/Main.lean)
  uses a field-power list bound. Such a bound by itself cannot certify
  $\lfloor q/2^{128}\rfloor$. The useful comparison is the independent
  control of derivative order, degree budget and multiplicity.
* [arche-research/arche-fold](https://github.com/arche-research/arche-fold/blob/f0406e88290c7f313bae841dc6d3409dcacf76e1/Arche/ArcFRS/AffineLineMCA.lean) gives folded-code affine-line results whose conclusion exhibits a
  joint set of blocks. Finding a joint set somewhere still permits a
  different nonjoint set. Unfolding the blocks also changes the code.
* [lamafab/rs-proximity-lean](https://github.com/lamafab/rs-proximity-lean/blob/2934aa00f8b881241a89f2f078b89741da6b0af4/RsProximity/ResearchDirection.lean) explicitly separates open capacity targets from the proved
  Crites–Stewart reduction. We use the implication to check how strong a
  proposed MCA statement would be, never an open target as a lemma.
* [zksecurity/proximity-expanders](https://github.com/zksecurity/proximity-expanders/blob/38cdbf325f3e0cb6483beadc2b830370e6db4c2a/LDPC/Theorems/Main.lean) controls a small number of violated local checks first, then
  treats the remaining pairs. For an RS code of dimension $k$ any $k$
  distinct values interpolate. A comparable check must therefore touch
  at least $k+1$ sites. The expansion estimate for sparse checks does
  not apply directly.
* [GUJustin/binary_field_gap_counterexamples](https://github.com/GUJustin/binary_field_gap_counterexamples/blob/62ae0f0f3742b139087162deaa2b3cacc3d8f41e/formalization/BinaryFieldCounterexamples.lean) uses additive subspaces in characteristic two. This is a warning
  against dropping the characteristic from a smooth-coset result. A field
  of even order has no multiplicative subgroup of order $2^{30}$.
* [calixtemaraquin/rs-proximity-gaps](https://github.com/calixtemaraquin/rs-proximity-gaps/blob/06369373ba6c46e9cd21512d2a6709610141d0ed/results/SUMMARY.md) reports different exact bad-label counts already at length eight,
  dimension four and two errors, seven at $p=17$ and six at $p=41$.
  Tiny cases are useful regression tests. Their counts do not transfer
  just because the evaluation sets have the same cyclic order.
* [Pseud0n1nja/reed-solomon-list-search](https://github.com/Pseud0n1nja/reed-solomon-list-search/blob/8cc1e508099d01d7c34b940117df0606eb2400ef/NEGATIVE_RESULT.md) finds 504 distinct labels for a particular BabyBear pole example
  and documents where its search for 505 stopped. A recount for one word
  proves a result for that word. It cannot exclude another received pair.
  Our endpoint checks similarly distinguish products, polynomials and
  actual finite labels after evaluation.
* [BenFrohman/frohmanian-tether-discrete-scaling-proximity](https://github.com/BenFrohman/frohmanian-tether-discrete-scaling-proximity/blob/a963e0c13540064a24c71fc838a61be61df7e3b7/technical_note.tex) suggests a Gram-matrix variance diagnostic. Near-equiangularity in
  a real embedding does not establish rank in the target field. The
  finite alternative used here is to count excess incidences before
  relaxing any integrality conditions.
* [brandon-eigenlabs/proximity-prize-commons-hub](https://github.com/brandon-eigenlabs/proximity-prize-commons-hub/blob/b0134efd3e366de7bfd4aa77948610fb5bf0dcd7/leads/pole-minors.md) records independent high-grade columns for a pole minor. Its
  [local-cut example](https://github.com/brandon-eigenlabs/proximity-prize-commons-hub/blob/b0134efd3e366de7bfd4aa77948610fb5bf0dcd7/leads/local-cut.md) shows why cancellations must be bounded
  on each component. A small-grade certificate cannot be extrapolated
  without controlling the growth of the minor.
* [MuncleUscles/pq-theory](https://github.com/MuncleUscles/pq-theory/blob/cba2385f4474a8c59372d1a554eb966e93e337fb/README.md#L90-L96) lists the proximity problem as an open task with a planned
  verification ladder. There is no additional RS theorem to import there.
* [odinfree/storm-ecdsa-harness](https://github.com/odinfree/storm-ecdsa-harness/blob/5c9df0ac969e6522900a5ff390d8d1c2156b09ca/skills/proximity-prize-campaign/references/campaign-gates.md) distinguishes a mathematical advance, a reproducible certificate,
  and a result checked against the live contest contract. Only that
  campaign workflow is relevant here. Passing a local build has no
  implication of acceptance by the sponsor.

The [progress log](../PROGRESS.md) tracks the results at their own
levels of verification. The [list experiment table](../grand-list-experiments.md)
and [MCA table](../full-prize-review.md) hold the separate numerical intervals.
