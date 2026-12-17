# Literature routes for the fixed-grid prize, 17 December 2026

This is a relevance screen of 91 references to 88 distinct papers. The
[hidden-derivative HTML version](https://arxiv.org/html/2609.05870v1)
and its abstract share one row. The papers numbered 2612.20746 and
2610.34377 each appeared twice. The screen used abstracts for broad
coverage and the relevant statements, hypotheses or proof steps in the
closest papers. It is not an independent verification of every paper.

## What changed in the argument

* **Cyclic progressions.** [Yuan and Zhu](https://arxiv.org/abs/2612.20746)
  work with a long primitive progression. The [occupancy calculation](pp26-orbit.md)
  keeps the true period of a single subgroup. It proves a finite improvement
  when valid local list bounds are available. It also constructs actual lists
  for which every cut of the tested kind sees too few hits, even if all
  lengths and nonnegative weights are allowed.
* **Additive interpolation.** [The additive certificate theorem](https://arxiv.org/pdf/2612.22617)
  applies to the all-site weight cutoff. The [Frobenius block theorem](frobenius-blocks.md)
  gives a separate Lean proof at the partial-agreement cutoff. For the four
  rates at length $2^{30}$ and $p\ge2^{254}$, a uniform additive certificate
  cannot cover two messages at any strict partial-agreement target.
* **Product ranks.** [The Schur-square classification](https://arxiv.org/abs/2612.22790)
  motivated an explicit check of distance hypotheses. The
  [direct hyperplane argument](pp26-squares.md) requires no MDS hypothesis
  on the list spaces. Later, the [cubic quotient](cubic-locator-quotient.md)
  used products indexed by independent deletions. The
  [dual count](pp26-dual-support.md) prices the rank lost through exceptional
  flats. These are deductions for the fixed list problem.
* **Intersections.** [Higher-order MDS at dimension three](https://arxiv.org/abs/2612.07795)
  suggests testing concurrent chords first. The
  [small-grid experiments](grand-list-experiments.md) retain the exceptional
  cases. [Hidden derivatives](https://arxiv.org/html/2609.05870v1) give a
  different way to constrain the candidate space. Keep the actual constants,
  specialization losses and support choices when applying them to one finite
  field.

## Reading the tables

The short links name the topic we examined. **Used** means there is a linked
calculation, test or argument. **Test** proposes a mathematical check or
extension. **Boundary** identifies a hypothesis or change of setting requiring
a separate proof. **Outside** means the screen found no useful transfer.
The rightmost column records implications for this problem in our own terms.
Rows marked Test are proposals, with no presumption of success or novelty.

### Codes, interpolation and verification

| Topic and source | Status | Implication or test |
|---|---|---|
| [Primitive progressions · 2612.20746](https://arxiv.org/abs/2612.20746) | Used | A complete subgroup returns to itself after one shift by its generator. The [cyclic calculation](pp26-orbit.md) tests both internal punctures and external shifts against the actual period. |
| [Schur squares · 2612.22790](https://arxiv.org/abs/2612.22790) | Used | Separate the minimum-distance cases before claiming a classification. Message and locator evaluation spaces need not be MDS. A direct hyperplane argument in [the square bound](pp26-squares.md) avoids that assumption. |
| [Modified Vandermonde matrices · 2612.22235](https://arxiv.org/abs/2612.22235) | Test | Track missing exponents in rational functions by individual generalized Vandermonde minors. An MDS construction alone gives no bound on multiple simultaneous coincidences. |
| [Subspace recovery · 2612.22155](https://arxiv.org/abs/2612.22155) | Boundary | Column-specific Frobenius maps separate coordinates over extensions. On the base prime field every such twist acts identically. |
| [Partial-bit completion · 2612.20690](https://arxiv.org/abs/2612.20690) | Test | Retain affine bases while propagating local linear constraints. Fix the hit pattern first, since a union over unknown supports need not be affine. |
| [Triorthogonal cyclic codes · 2610.08012](https://arxiv.org/abs/2610.08012) | Test | Translate cubic products of functions on a coset into sums of frequencies modulo n. Count the lost residues before converting a formal cubic dimension into a rank. |
| [Products of curves · 2612.19804](https://arxiv.org/abs/2612.19804) | Test | Slice a locator problem along fibres and compare local degrees with total degree. A uniform Cartesian distribution of points would require its own proof. |
| [Galois ring decoding · 2511.04135](https://arxiv.org/abs/2511.04135) | Test | A tree of reductions suggests charging collisions once at the first differing precision. This only counts field words if every terminal fibre is bounded and every desired word has a lift. |
| [Random MRD puncturing · 2612.18372](https://arxiv.org/abs/2612.18372) | Boundary | A low block degree can control singular specializations on a random sample. The chosen sites here are dependent and the distance is Hamming. |
| [Algebraic expanders · 2603.24788](https://arxiv.org/abs/2603.24788) | Test | Compare the exact lattice points in a clipped interpolation region with the number of constraints. Expansion of a separate incidence graph cannot certify this rank. |
| [Deep holes · 2610.31460](https://arxiv.org/abs/2610.31460) | Test | Use monomials and one-pole rational words as extreme centres. A classification requiring a grid close to the entire field cannot exhaust centres at the production length. |
| [Multiplicative local tests · 2612.16305](https://arxiv.org/abs/2612.16305) | Boundary | A tensor product can separate the two factors of a Schur product before restricting to the diagonal. Any dimension gain must survive that restriction. |
| [Self-orthogonal MDS codes · 2611.30048](https://arxiv.org/abs/2611.30048) | Test | Compute the diagonal duality weights on the actual grid before identifying the half-rate space with its orthogonal. Coordinate rescaling also changes the received word. |
| [Three-dimensional higher MDS · 2612.07795](https://arxiv.org/abs/2612.07795) | Used | Three concurrent disjoint chords supply a concrete small obstruction. [The secant and completion calculations](grand-list-experiments.md) keep concurrency possible on roots of unity. |
| [FFT hardware · 2612.07103](https://arxiv.org/abs/2612.07103) | Boundary | Evaluation throughput could accelerate a finite enumeration. It has no bearing on how many polynomials pass the same agreement condition. |
| [Inference verification · 2612.06368](https://arxiv.org/abs/2612.06368) | Boundary | A protocol benchmark measures prover and verifier cost. No implication to a worst-case list over all received words was identified. |
| [Random Gabidulin codes · 2612.01276](https://arxiv.org/abs/2612.01276) | Boundary | A high-probability statement for rank errors cannot certify the Hamming count at a particular root-of-unity grid. |
| [Watermarking · 2611.39688](https://arxiv.org/abs/2611.39688) | Outside | The distribution on encoded text supplies no transfer to the public evaluation problem. |
| [Self-orthogonal arcs · 2611.38114](https://arxiv.org/abs/2611.38114) | Boundary | An arc of maximal length can enforce strong rigidity. Here even the full smooth set can be sparse in the projective line. |
| [Linearized codes · 2611.34835](https://arxiv.org/abs/2611.34835) | Outside | The evaluation parameters in this problem are public and prescribed. Structure recovery is irrelevant to the desired bound. |
| [Hyperderivative deep holes · 2610.16643](https://arxiv.org/abs/2610.16643) | Test | A flag of vanishing Hasse derivatives records exact contact order. Count the underlying site once when translating back from an ordered derivative metric. |
| [Insertion and deletion · 2611.32240](https://arxiv.org/abs/2611.32240) | Boundary | The order of sites matters to common subsequences. A simultaneous coordinate permutation leaves the present agreement counts invariant. |
| [Hidden derivatives · 2609.05870](https://arxiv.org/abs/2609.05870) | Used | After specialization keep the exact agreement support, including additional hits. [The explicit budget calculation](higher-order-field-budgets.md) shows why an unspecified polynomial exponent alone cannot certify a finite target. |
| [Local linear conditions · 2610.38862](https://arxiv.org/abs/2610.38862) | Test | Stratify a bad configuration by the rank of its coefficient rows before counting support patterns. A transfer theorem for random codes still needs a deterministic rank bound here. |
| [ListFold · 2612.20259](https://arxiv.org/abs/2612.20259) | Boundary | Three extra random message evaluations filter the candidate set. Removing this conditioning needs an independent bound on the excluded candidates. |

### Incidence structures, local constraints and algebraic analogies

| Topic and source | Status | Implication or test |
|---|---|---|
| [Crosscap entanglement · 2612.11975](https://arxiv.org/abs/2612.11975) | Outside | A time average in a dynamical system offers no inequality for the largest support of a finite-field polynomial. |
| [Brownian feedback · 2612.16029](https://arxiv.org/abs/2612.16029) | Outside | Optimizing a sampling interval for correlated noise gives no distribution on worst-case agreement sets. |
| [Polynomial graph families · 2609.32077](https://arxiv.org/abs/2609.32077) | Test | Count small incidence motifs up to the action of the grid automorphism group. First check that the row labels preserve the symmetry being used. |
| [Graph curvature · 2612.06772](https://arxiv.org/abs/2612.06772) | Test | A matching of witness sites gives an upper bound on rank from the zero pattern. To obtain a rank lower bound, prove that some corresponding minor survives cancellation. |
| [Jordan schemes · 2611.30231](https://arxiv.org/abs/2611.30231) | Test | A difference set with constant nontrivial pair intersections is a stress case for arguments based only on pair counts. Check polynomial realizability separately. |
| [Paley eigenfunctions · 2611.25727](https://arxiv.org/abs/2611.25727) | Test | A very small Fourier support can coexist with large pointwise cancellation. Test shifted cosets as exceptional centres before assuming Fourier coefficients are generic. |
| [Distinguishing colourings · 2509.11992](https://arxiv.org/abs/2509.11992) | Boundary | A forbidden induced biclique controls graph asymmetry. A packing bound on common hits would have to yield the required induced condition first. |
| [Matrix rigidity · 2612.18599](https://arxiv.org/abs/2612.18599) | Test | An error matrix has both row sparsity and an affine rank bound. A rigidity theorem for one explicit matrix would require identifying that matrix inside every admissible list. |
| [Additive interpolation · 2612.22617](https://arxiv.org/abs/2612.22617) | Used | Compare the all-site threshold with the weight of the lightest t-subset. The [one-block argument](frobenius-blocks.md) also allows multiple powers within each block. |
| [Small-field distance enumeration · 2603.29942](https://arxiv.org/abs/2603.29942) | Test | Bit-slicing could provide an independent small-prime enumeration of incidence ranks. A characteristic transfer requires a separate integer minor check. |
| [Dickson polynomials · 2612.21297](https://arxiv.org/abs/2612.21297) | Test | Try paired parametrizations using x and a/x. A permutation of the whole prime field says little about two-to-one fibres on a subgroup. |
| [Generic plane multiplicities · 2612.18883](https://arxiv.org/abs/2612.18883) | Test | A transverse infinitesimal perturbation can exhibit a nonzero coefficient of a minor. The constant coefficient must still be checked when specializing back to the fixed sites. |
| [Quantum expander codes · 2606.22472](https://arxiv.org/abs/2606.22472) | Boundary | A local triple-product identity suggests a test on three message factors. It gives no dimension estimate for all shortened RS spaces. |
| [Partial modular observations · 2612.17488](https://arxiv.org/abs/2612.17488) | Outside | The agreement problem reveals exact prescribed symbols. No partial-observation recovery method is needed. |
| [Monoid atomicity · 2612.13869](https://arxiv.org/abs/2612.13869) | Boundary | An unbounded chain of denominators is a useful warning when taking limits. This problem has a finite polynomial degree cap and finite chains. |
| [Four-manifold decompositions · 2612.15771](https://arxiv.org/abs/2612.15771) | Outside | Homological minimality depends on topological data absent from the rank of an evaluation matrix. |
| [Persistent ranks · 2612.13321](https://arxiv.org/abs/2612.13321) | Test | Record all ranks after successive generic shortenings. The useful invariant is the dimension of each image, which can be computed directly by linear algebra. |
| [Value sets · 2609.05652](https://arxiv.org/abs/2609.05652) | Test | A large family of matching slopes could give several small projections of a set of pairs. Check the multiplicative index first. A fixed-index coset estimate does not cover arbitrarily sparse roots. |
| [MPC type checking · 2610.22047](https://arxiv.org/abs/2610.22047) | Boundary | Local proof obligations can be separated from the global statement. An SMT outcome is useful for exploration until an exact certificate or Lean proof checks it. |
| [Kernels of finite covers · 2612.04407](https://arxiv.org/abs/2612.04407) | Test | A global dimension bound can improve when every nonminimal local relation has a positive defect. Search for such a defect in a diagonal multiplication kernel before summing. |
| [Richelot graph · 2612.01492](https://arxiv.org/abs/2612.01492) | Outside | The components parameterize a different geometric moduli problem. No link to all rational locator maps was found. |
| [Products of bounded-degree polynomials · 2612.00841](https://arxiv.org/abs/2612.00841) | Test | Count small coordinate projections of sparse monomial supports before paying for every factor independently. A fixed modulus lower bound does not transfer to the growing characteristic. |
| [Homogeneous extensions · 2611.29718](https://arxiv.org/abs/2611.29718) | Boundary | Encoding a finite relation by a homogeneous map can increase degree and change the field. Both are fixed by the prize instance. |
| [Optimal polynomial intersection · 2604.09533](https://arxiv.org/abs/2604.09533) | Test | A guarantee of one polynomial meeting dense local lists could suggest a construction. A prize failure requires many distinct messages for the same singleton targets. |

### Specialization, finite fields and extension arguments

| Topic and source | Status | Implication or test |
|---|---|---|
| [Gröbner specialization · 2611.39419](https://arxiv.org/abs/2611.39419) | Test | Test the Hilbert function degree by degree and check the leading segment before moving a generic initial ideal to the grid. A single modular rank match is insufficient. |
| [Artin–Schreier curves · 2610.13279](https://arxiv.org/abs/2610.13279) | Boundary | A separable degree-p cover exceeds the available degree in the large-prime range. Its genus and p-rank classification cannot supply a small rational pencil. |
| [Mechanized STARK soundness · 2608.01965](https://arxiv.org/abs/2608.01965) | Test | Isolate the implication from an exact-support agreement lemma to a protocol probability. The earlier agreement lemma still needs its own quantitative proof in Lean. |
| [Vinogradov systems · 2611.34837](https://arxiv.org/abs/2611.34837) | Test | Use Newton identities to translate equal leading coefficients into collisions of power sums when the orders are invertible. The stated extension-degree limit and density threshold preclude direct application here. |
| [Cocycle lifting · 2509.16102](https://arxiv.org/abs/2509.16102) | Test | Track torsion primes before transporting a rank identity from characteristic zero. For a rectangular matrix a single nonvanishing maximal minor certifies the rank lower bound at every prime avoiding its factors. |
| [Frobenius collisions · 2607.09669](https://arxiv.org/abs/2607.09669) | Test | Reduce exponents on the multiplicative subgroup modulo its order before separating polynomial functions. Equal exponent classes allow cancellations even when the original monomials differ. |
| [Power maps in extensions · 2611.31199](https://arxiv.org/abs/2611.31199) | Boundary | An enumeration of small extension-field families cannot exhaust rational functions on an arbitrary prime-field grid. |
| [Subgroup sumsets · 2611.28533](https://arxiv.org/abs/2611.28533) | Test | Compare a proposed two-site collision model against the sumset of the complete subgroup. Large total image size need not control the largest fibre, particularly at zero. |
| [Power-function multiplicities · 2611.26174](https://arxiv.org/abs/2611.26174) | Test | Keep the entire histogram of difference multiplicities in a small exact probe. A bound for a single fixed power does not constrain arbitrary message differences. |
| [Möbius expansion · 2611.26661](https://arxiv.org/abs/2611.26661) | Test | Try two independent projections of the pair (x,1/x). Separate the coupled map x+λ/x from a sumset with two independent choices. The former has image at most n. |
| [Incidence expanders · 2611.24034](https://arxiv.org/abs/2611.24034) | Test | For the full subgroup A, the expression AA+A equals A+A. Any use for a worst-case support must preserve the two free choices when the agreement constraints are imposed. |
| [Superspecial curves · 2611.23694](https://arxiv.org/abs/2611.23694) | Outside | The relevant series here live on the rational line. No identification with the counted genus-two objects is available. |
| [Torsion and capacities · 2611.20238](https://arxiv.org/abs/2611.20238) | Outside | A symplectic embedding obstruction over cyclic coefficients gives no dimension bound for these polynomial subspaces. |
| [Exact linear repair · 2610.34377](https://arxiv.org/abs/2610.34377) | Boundary | Helper coordinates repair an erasure whose position is known. A single failed coordinate is a different quantifier from the union over unknown error supports. |

### Moments, cancellation and arithmetic geometry

| Topic and source | Status | Implication or test |
|---|---|---|
| [Landau problems · 2611.18825](https://arxiv.org/abs/2611.18825) | Outside | A conditional asymptotic over varying primes does not certify one fixed arithmetic determinant at the sponsor prime. |
| [Kloosterman moments · 2612.16798](https://arxiv.org/abs/2612.16798) | Boundary | A short interval of additive indices does not represent an arbitrary subset of powers of a root of unity. A replacement would need uniform bounds for those weights. |
| [Quadratic intersections · 2611.40098](https://arxiv.org/abs/2611.40098) | Test | For several lifted equations check both Jacobian rank and codimension. Existence of one integral zero would still give no upper bound on the number of exceptional supports. |
| [Quartic moments · 2611.39850](https://arxiv.org/abs/2611.39850) | Test | Identify coincidences of the first four power sums with a diagonal fourth-order system. An integral moment on a real box cannot bound a modular collision count without a lift. |
| [Hyperbolic orbits · 2611.26738](https://arxiv.org/abs/2611.26738) | Outside | The counting measure and continuous group action are absent in the finite evaluation space. |
| [Random multiplicative signs · 2611.05492](https://arxiv.org/abs/2611.05492) | Boundary | Signs at distinct primes may be modeled independently there. Signs of different minors of a common locator matrix cannot be assigned independently. |
| [Regularized spectral periods · 2609.01358](https://arxiv.org/abs/2609.01358) | Outside | No representation of the finite support count by the period in question is available. |
| [Sparse integer sequences · 2608.15807](https://arxiv.org/abs/2608.15807) | Boundary | Gaussian behavior for a sampling rule gives no worst-case estimate for an adversarial choice of sites. |
| [Hyperbolic lattice points · 2609.33829](https://arxiv.org/abs/2609.33829) | Outside | Spectral estimates for cocompact groups have no identified transfer to the cyclic evaluation domain. |
| [Hecke sums · 2609.15937](https://arxiv.org/abs/2609.15937) | Boundary | A low probabilistic moment by itself leaves rare high-multiplicity supports possible. A deterministic tail bound would be needed. |
| [Polynomial corners · 2609.13891](https://arxiv.org/abs/2609.13891) | Test | Seek a dense set of translated incidence pairs before applying a corners theorem. A small subset of a subgroup can have negligible density in the prime-field plane. |
| [Prime exponential sums · 2508.18394](https://arxiv.org/abs/2508.18394) | Boundary | A lower bound on oscillation over primes cannot certify uniform cancellation in an upper bound for a fixed field. |
| [Hyperplane averages · 2504.00363](https://arxiv.org/abs/2504.00363) | Test | The relevant average is over the normals from the evaluation curve. A bound averaged over all hyperplanes needs a restriction estimate to avoid paying for the ratio of the two populations. |
| [Function-field homology · 2606.26440](https://arxiv.org/abs/2606.26440) | Boundary | A character sum over a full polynomial family would require an explicit restriction to squarefree, fully split factors from one prescribed grid. |
| [Equivariant normality · 2405.12020](https://arxiv.org/abs/2405.12020) | Test | When a quotient by a group is used, distinguish normalization from quotient formation. For the grid action check that the group order is coprime to the characteristic. |
| [Maximal curves · 2609.19546](https://arxiv.org/abs/2609.19546) | Test | Kummer covers suggest testing how often a rational map has completely split fibres. Maximality over an extension supplies no guarantee of splitting on the prescribed base grid. |
| [Mahler measures · 2612.25106](https://arxiv.org/abs/2612.25106) | Test | Replace a maximum conjugate norm by a product over all conjugates before bounding exceptional primes. A continuum logarithmic average needs an explicit error term and separate treatment of zeros. |
| [Poincaré nonvanishing · 2612.25054](https://arxiv.org/abs/2612.25054) | Outside | Nonvanishing of an analytic series would require an identity connecting it to the exact evaluation minor. |
| [Euler beta weights · 2612.25020](https://arxiv.org/abs/2612.25020) | Test | Use the beta integral to evaluate a random deletion order, then convert the resulting inverse binomial weights to rationals before comparing to the budget. |
| [Eta powers · 2612.24994](https://arxiv.org/abs/2612.24994) | Boundary | Lacunarity of an infinite Fourier series does not force the missing coefficients of a finite locator polynomial. |
| [Elliptic conductor counts · 2612.24983](https://arxiv.org/abs/2612.24983) | Outside | Counting rational isomorphism classes by conductor leaves the fixed-field ranks and supports unaddressed. |
| [Adelic intersections · 2612.24895](https://arxiv.org/abs/2612.24895) | Test | Separate archimedean height cost from divisibility at a specific prime in a determinant proof. Integer norms already suffice when every coordinate is integral. |
| [Prime and squarefree sums · 2612.24886](https://arxiv.org/abs/2612.24886) | Outside | Squarefree integers in additive decompositions have no direct interpretation as the squarefree split polynomial divisors being counted. |
| [Correlations of zeros · 2612.24799](https://arxiv.org/abs/2612.24799) | Outside | A spacing distribution of analytic zeros cannot certify a finite support packing inequality. |
| [Central values · 2612.24776](https://arxiv.org/abs/2612.24776) | Boundary | Positivity for a weighted proportion leaves exceptional members. Here a single bad received word suffices for failure. |

The 88 rows comprise 5 Used, 41 Test, 25 Boundary, 17 Outside.
