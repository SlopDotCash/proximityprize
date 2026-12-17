# Companion challenge review, 17 December 2026

The [leaderboard](https://better.codes/) scores certified IRS reduction thresholds separately from the [two grand challenges](https://proximityprize.org/). The comparison below uses [promoted code cf695f23](https://github.com/proximity-prize/proximity-prize/tree/cf695f239dad8292310aab73e7e35d13f8ffe820), the five PRs open through #854 plus the historical comparisons below, and SlopDotCash main through `9b04e621a449790dd410efcad4868c4618d445c4`.

| Profile | Lower, maximize | Upper, minimize | Next centibit requires |
|---|---|---|---|
| KoalaBear sextic, 262,144 sites, width 8 | [70.14 at 432/1367](https://github.com/proximity-prize/proximity-prize/blob/cf695f239dad8292310aab73e7e35d13f8ffe820/ProximityPrize/SubmissionLower/Solution.lean), 179,302 agreements | [116.13 from index 122,369](https://github.com/proximity-prize/proximity-prize/blob/cf695f239dad8292310aab73e7e35d13f8ffe820/ProximityPrize/SubmissionUpper/Solution.lean) | 70.15 at 179,293 agreements, or 116.12 from index at most 122,362 |
| Binary degree-192 field, 2,097,152 sites, width 64 | [64.51 at 79,146,418/2²⁸](https://github.com/proximity-prize/proximity-prize/blob/cf695f239dad8292310aab73e7e35d13f8ffe820/ProximityPrize/SubmissionBinaryLower/Solution.lean), 1,478,821 agreements | [106.24 from index 917,441](https://github.com/proximity-prize/proximity-prize/blob/cf695f239dad8292310aab73e7e35d13f8ffe820/ProximityPrize/SubmissionBinaryUpper/Solution.lean) | 64.52 at 1,478,741 agreements, or 106.23 from index at most 917,378 |

The arithmetic uses `(Q-P)^12800 · 2^B ≤ Q^12800` for lower, with the reverse inequality for upper and integer centibits B. The minimum agreement at radius P/Q is `n - floor(nP/Q)`. Lower scores permit a rational radius inside each grid cell. Upper claims require a whole unsafe suffix starting at a grid point. These are score constraints. The additional [lower](https://github.com/proximity-prize/proximity-prize/blob/cf695f239dad8292310aab73e7e35d13f8ffe820/ProximityPrize/Benchmark/TargetLower.lean) and [upper](https://github.com/proximity-prize/proximity-prize/blob/cf695f239dad8292310aab73e7e35d13f8ffe820/ProximityPrize/Benchmark/TargetUpper.lean) proof obligations concern respectively the extractor's certified combination error at most 2⁻¹²⁸ and the winning-set density strictly greater than 2⁻¹²⁸ for every radius of that suffix.

## Promotions and open proposals through #854

We matched all 58 pull heads from #796 through #854 to GitHub (#836 was
not a pull request). Since `26c6d073`, the first-parent history contains
21 promotions. Neither the protected definitions nor the upper solutions
changed. The KoalaBear lower score rose by 36 centibits and the binary
lower score by 13.

| Track | Promoted PRs, oldest first | Latest score |
|---|---|---|
| KoalaBear lower | #796, #813, #814, #817, #819, #821, #827, #837, #839, #840, #843, #845, #846, #847, #849 | [70.14](https://github.com/proximity-prize/proximity-prize/pull/849#issuecomment-7817189430) |
| Binary lower | #802, #820, #825, #835, #844, #850 | [64.51](https://github.com/proximity-prize/proximity-prize/pull/850#issuecomment-7815350221) |

[The independent verifier](https://github.com/proximity-prize/proximity-prize/pull/849#issuecomment-7817189430)
confirmed #849 at 70.14. [Its promotion](https://github.com/proximity-prize/proximity-prize/commit/cf695f239dad8292310aab73e7e35d13f8ffe820)
changed 201 paths, all under `ProximityPrize/SubmissionLower`. The entire
track matches the reviewed head `39dda5a0` (Git tree
`485213a0d1375b5085d6b9384b65a1744d56ccb9`). The overhead ranges are
1–700, 701–3,521 and 3,522–34,611. The next centibit needs nine fewer
agreements.

The five open PRs at this snapshot are below. Scores and gains for open
proposals use the submitted radii. A benchmark dispatch alone does not
certify them. The comparison counts distinct modified Lean blobs absent
from both the promoted tree and the other four open proposals.

| PR | Head | Track and claim | Agreements | Gain in centibits | Unique blobs |
|---|---|---|---:|---:|---:|
| [#748](https://github.com/proximity-prize/proximity-prize/pull/748) | `a2a6e743` | Binary 64.11 at 78,735,958/2²⁸ | 1,482,028 | −40 | 175 |
| [#756](https://github.com/proximity-prize/proximity-prize/pull/756) | `caa0db7f` | Johnson and Guruswami–Sudan limits, documentation only | — | — | 0 |
| [#851](https://github.com/proximity-prize/proximity-prize/pull/851) | `fc1f097b` | KoalaBear 70.15 at 439/1389 | 179,293 | +1 | 154 |
| [#852](https://github.com/proximity-prize/proximity-prize/pull/852) | `745d3cb4` | KoalaBear 70.17 at 49/155 | 179,273 | +3 | 138 |
| [#854](https://github.com/proximity-prize/proximity-prize/pull/854) | `6cf6cdf3` | Binary 64.52 at 79,156,668/2²⁸ | 1,478,741 | +1 | 336 |

To exceed even the best pending scores by a centibit, a lower proof
would have to work at **179,264 or fewer** KoalaBear agreements (70.18)
or **1,478,661 or fewer** binary agreements (64.53). These are planning
targets. Only promoted scores set the live threshold.

### Local calculations and portable ideas

The [independent replay](../../scripts/integration/check_prize_contacts.py)
checks the list and MCA budget split, rank and anchor fees, and all three
overhead intervals at #843, #845–849, #851 and #852. For example, the
[closing argument in #852](https://github.com/proximity-prize/proximity-prize/blob/745d3cb4ce609d8ba606fdfa6257b275ac22f837/ProximityPrize/SubmissionLower/MasterBridge7000.lean)
uses 1–1,250, 1,251–3,476 and 3,477–34,669. The names of the propositions
still contain earlier endpoints. The split assigns 377,868,185,184,202
to lists and 274,602,859,926,210,885 to MCA. Together they exhaust
$\lfloor 2130706433^6 / 2^{128}\rfloor$.

The field-independent [order-two rank formula](https://github.com/proximity-prize/proximity-prize/blob/d5742fb0ce343026c0cb1e67db8538ff47acf447/ProximityPrize/SubmissionLower/TriNodeRank24T.lean#L57-L66)
from #843 counts contact conditions for a triangular set of jet exponents.
Each summand as a function of depth $S$ is $\max(0,S-h)$ for a threshold
$h$ fixed by the exponents. Counting these thresholds once and taking
two cumulative sums yields the ranks for every depth. This works for
separate weight, positive-degree and second-jet caps. With the first two
caps equal we reproduced all 512 values in each base and cumulative tail
table of #849, #851 and #852, **52,224 entries** in total.
This replays the combinatorial formula. A downstream application still
needs to identify the local map and account for the global degree cost.

The binary tree promoted in #850 is identical to the reviewed candidate
`e5dfa305` in that track. The competing #853 was closed. The two proofs
export the same theorem type and use different arguments.

* [#850's quintic comparison](https://github.com/proximity-prize/proximity-prize/blob/e5dfa305b9ca72e6bb4e996f5353c02cb1e8ed65/ProximityPrize/SubmissionBinaryLower/Sphere51.lean)
  uses separate lower and upper bounds for squared norms. The polynomial
  $(x-s)(x^2+ax+b)^2$ is nonpositive on off-diagonal inner products at
  most $s$. Replaying the coefficient conditions and strict inequality
  in `bound342` succeeds for 951 trillion and fails for 950 trillion with
  the same coefficients. Applying it requires the norm and pair bounds.
* [#853's linearized polynomials](https://github.com/proximity-prize/proximity-prize/blob/7f0d47d3f819f0746ceac3285c13ef9e2be1545f/ProximityPrize/SubmissionBinaryLower/JointMinor51.lean)
  use the specified binary polynomial basis. We recovered the three
  Frobenius decompositions, nine nonzero minors at indices 5–7 and
  decoder outputs $(1,0,0,0,0,0)$. Those coefficients are specific to
  this field. None of the local checks verifies an extractor proof.

### What transfers from the 64.52 proposal

[RKursatV’s coefficient test](https://github.com/proximity-prize/proximity-prize/blob/6cf6cdf3764fcf3d605fdf06b48eee2dd3a69bb5/ProximityPrize/SubmissionBinaryLower/JTop52.lean)
separates a triple product from pair products. In
[TripleCoefficient](../../ArkLib/Research/ProximityGap/Frontier/TripleCoefficient.lean),
take any positive scale $s$ and allow each factor arbitrary support in
$[0,s]$ together with $2s,4s,8s$. Multiply by a polynomial of degree below
$s$ and a polynomial supported on multiples of $8s$. Every pair term
misses the slot $8sn+7s+d$ for every $n$ and $0\le d<s$. If $d=n$
is the degree of the small multiplier and the other multiplier has
degree $8sn$, a triple contributes its coefficient at $7s$ times the
two leading coefficients. This identity works over any field.

The binary specialization uses $s=16$ and the 128th power for the
dilation. A nonzero coefficient at 112 obstructs the stated fractional
linear relation for all four multiplier degrees through **15**. The
original test needed degrees through four. The bound on the low band
matters. At degree 16, $X^{16}(X^{32}X^{64})$ already contributes at 112.

At `6cf6cdf3`, the independent replay gives the binary coefficient
1,021,429,033,484,112,475 from six permutations. It checks 12 decoder
coordinates, 75,747 parameter cases across 24 [grids](https://github.com/proximity-prize/proximity-prize/blob/6cf6cdf3764fcf3d605fdf06b48eee2dd3a69bb5/ProximityPrize/SubmissionBinaryLower/JGrid52.lean)
and seven small squares. The smallest degree slack is 69 and the smallest
dimension surplus is one. The program reads the vectors and grid shapes
from the pinned blobs. The branch conditions and costs were transcribed.
These arithmetic checks assume the frame and offset results. They
do not certify the full extractor or improve a submitted score.

## Earlier PRs and reusable work

* [#748](https://github.com/proximity-prize/proximity-prize/pull/748) at `a2a6e743` submits binary 64.11, 1,482,028 agreements. Its integer loss bounds specialize to the older binary proof. The promoted score is now 40 centibits higher.
* [#756](https://github.com/proximity-prize/proximity-prize/pull/756) at `caa0db7f` is a method limit. Pairwise Johnson requires at least 1,482,910 integer agreements for n = 2²¹, D = 2²⁰ − 1. Scoring 64.01 permits at most 1,482,831 after applying the agreement ceiling. The promoted certificates already exceed 64.00. The regression in this repository checks the scope of the Johnson argument.
* [#762](https://github.com/proximity-prize/proximity-prize/pull/762) at `d58f7857` uses the binary-domain locator's coefficients to restrict possible Frobenius exponents. At exponent nine it shows the final source has at most one marked domain zero (`NativeJointNineMarker6416.lean`).
* [#763](https://github.com/proximity-prize/proximity-prize/pull/763) at `fe4eb9d0` replaces the first discriminant estimate using a characteristic-two square identity and refined Hasse loss terms (`AlphaDiscBreaker6416.lean`).
* [#764](https://github.com/proximity-prize/proximity-prize/pull/764) at `d69907e3` separates full and partial Frobenius powers, bounding the logarithmic derivative from the parity of local orders (`TerminalPowerLog6416.lean`).

The three PRs #762–764 all claim 64.16 at 78,787,314/2²⁸ with identical `Solution.lean` blob `bc5b55c12c67c63e920effbf033d280599e11935`. Their proof trees differ. They have respectively 304, 206 and 230 modified Lean blobs absent from the baseline and other PR changes. [The benchmark scored #763 at 64.16](https://github.com/proximity-prize/proximity-prize/pull/763#issuecomment-7651039697) and promoted it on 12 December. The other two proposals closed after the new score became the threshold. Each changes only the binary lower track. Parity, the explicit 21-dimensional binary subspace, and characteristic-two power descent do not transfer directly to odd prime fields.

### Binary 64.17 promotion

[#765](https://github.com/proximity-prize/proximity-prize/pull/765) at `2101c2cec` scored 64.17 at 78,797,584/2²⁸. [The verifier](https://github.com/proximity-prize/proximity-prize/pull/765#issuecomment-7655057747) confirmed the improvement. The submission merged at 15:57 UTC on 12 December. All changes are confined to the binary lower track. Comparing it against #764 shows six added total-degree modules. The logarithmic derivative file is identical.

[PowerTotalProfileBudget6407](https://github.com/proximity-prize/proximity-prize/blob/2101c2cec61c4d5cda1ac80bd221a84d8015248f/ProximityPrize/SubmissionBinaryLower/PowerTotalProfileBudget6407.lean) charges a common order-two cost at each site and then corrects it using counts for four exceptional classes. This lets a cheaper site offset an expensive one. The [downstream rank argument](../../ArkLib/Research/ProximityGap/Frontier/McaAdaptiveContact.lean) applies that idea to finite families of linear maps. It permits signed corrections and retains the pointwise cost hypothesis at every site. The binary budgets and geometric estimates need separate proofs in the relevant field.

### Binary 64.18 and third-order tangent constraints

[#767](https://github.com/proximity-prize/proximity-prize/pull/767) at `b0b0f33b` scored 64.18 at 78,807,853/2²⁸. This permits 1,481,466 agreements, 80 fewer than #765. The next centibit requires at most 1,481,386. The 232 changes relative to `fe4eb9d0` stay within the binary lower track. [LowTangentThird6418](https://github.com/proximity-prize/proximity-prize/blob/b0b0f33b2fb52d8e24e53aef2c96e2d66b666e8e/ProximityPrize/SubmissionBinaryLower/LowTangentThird6418.lean) adds a third-order tangent estimate. [The Hasse loss argument](https://github.com/proximity-prize/proximity-prize/blob/b0b0f33b2fb52d8e24e53aef2c96e2d66b666e8e/ProximityPrize/SubmissionBinaryLower/AlphaDiscBreakerTransportLossHasse6418.lean) separates even multiplicities and higher derivatives by site type. We checked the radius, count and score from the submission tree. [The official score](https://github.com/proximity-prize/proximity-prize/pull/767#issuecomment-7655595348) was promoted at 16:30 UTC. The promoted tree matches the reviewed PR head byte for byte.

The [Frobenius order lemmas](../../ArkLib/Extensions/Data/Polynomial/FrobeniusOrder.lean) generalize the [first-discriminant argument](https://github.com/proximity-prize/proximity-prize/blob/b0b0f33b2fb52d8e24e53aef2c96e2d66b666e8e/ProximityPrize/SubmissionBinaryLower/AlphaDiscBreaker6418.lean) to prime characteristic p. At a point sᵖ, a root of order 1 + pk of aᵖ + X uᵖ forces a root of order k of u (order zero is allowed). Two unequal residues modulo p prevent cancellation. A second lemma bounds the total multiplicity retained by a nonzero derivative. It charges at most one unit at a root, and charges zero when p divides the multiplicity. [Regression examples](../../ArkLib/Tests/Data/Polynomial/FrobeniusOrder.lean) cover signed orders, characteristic three, and the binary even-multiplicity sum.

### Two reusable arguments from the next KoalaBear proposal

[#766](https://github.com/proximity-prize/proximity-prize/pull/766) at `eaccad169` claims 69.77 at 174/553, requiring 179,662 agreements. The [four-window proof](https://github.com/proximity-prize/proximity-prize/blob/eaccad16921ea207491a723c30b3ab80a1d5a120/ProximityPrize/SubmissionLower/Solution.lean) keeps the upper two windows. The [official verifier](https://github.com/proximity-prize/proximity-prize/actions/runs/48975774161) rejected this head with unsolved goals. The PR closed on 12 December. The promoted score remained 69.76 at review time.

The [formula for the seed weight](https://github.com/proximity-prize/proximity-prize/blob/eaccad16921ea207491a723c30b3ab80a1d5a120/ProximityPrize/SubmissionLower/Band2351_ZPack0534.lean#L605-L611) gives `(2 * 262144 * 133658 * i + A - 1) // A + 4` using integer division. At A = 179,662, the first value is 390,044. The [first claimed value](https://github.com/proximity-prize/proximity-prize/blob/eaccad16921ea207491a723c30b3ab80a1d5a120/ProximityPrize/SubmissionLower/Band2351_ZPack0534.lean#L824-L926) is 390,022. Checking i from 1 through 18 gives 18 discrepancies. All 18 claims match the old A = 179,672. The two general arguments below were checked independently of these tables.

[#768](https://github.com/proximity-prize/proximity-prize/pull/768) at [68a9cdeb](https://github.com/proximity-prize/proximity-prize/blob/68a9cdeb72795002b39968f0247c51170da4edac/ProximityPrize/SubmissionLower/Band2351_ZPack0534.lean#L719-L1000) retries 69.77. Its only change from #766 corrects 55 lines of seed and ordinate weights and the corresponding bill inputs. For A = 179,662 we recomputed all 18 seed values (390,044 through 7,020,716) and the ordinate value 390,047. We evaluated each pair of nonnegative degrees satisfying the stated sum limit in each of the 36 bills. All 11,844 integer inequalities held, with minimum slack 1,821,534,447,878,672. This replay checks the changed tables only. The [official verifier](https://github.com/proximity-prize/proximity-prize/actions/runs/48991925112/job/150740605096) subsequently rejected #768. It reported three failed tile checks in Jet4_Subcase2bAncillaryDefsD and syntax errors in JetShadow.

* [Two-direction filtration](../../ArkLib/Extensions/Data/LinearAlgebra/TwoDirectionFiltration.lean) bounds the sum of dimensions on an interval by its endpoints. The spaces are nested, the two operators commute and send each level into the preceding level. If both images of a vector stay at the same level, the vector must belong to the next smaller space. With $d_i$ the dimension at level $i$, the prefix estimate for $l \ge 1$ is $3\sum_{i=0}^{l-1}d_i \le (2l+1)d_0+(l-1)d_l$.
* [Transverse directions](../../ArkLib/Extensions/Data/Polynomial/Multivariate/TransverseDirections.lean) selects two common directions for a finite family of prime ideals in $n$ variables. Each ideal needs a pair of polynomials with a nonzero Jacobian minor modulo the ideal. Encoding the minors as univariate polynomials excludes at most $n^2-1$ parameters per ideal. For $r$ ideals, more than $r(n^2-1)$ candidate scalars suffice, including over finite fields. For four variables that is at most 15 excluded scalars per ideal.

Both results concern local linear algebra. Applying them to an IRS protocol still requires the concrete filtration, minor witnesses and global counting argument.

### Proposals #769 through #778

[The official benchmark](https://github.com/proximity-prize/proximity-prize/pull/770#issuecomment-7662243801)
scored #770 at 69.77. It merged at 23:46 UTC on 12 December.
[#769 failed the memory check](https://github.com/proximity-prize/proximity-prize/actions/runs/49001186372/job/150824056810)
while building `Band78A2_RescueTables`. The other four 69.77 proposals
[#771](https://github.com/proximity-prize/proximity-prize/pull/771#issuecomment-7662253814),
[#773](https://github.com/proximity-prize/proximity-prize/pull/773#issuecomment-7662254553),
[#775](https://github.com/proximity-prize/proximity-prize/pull/775#issuecomment-7662254171) and
[#776](https://github.com/proximity-prize/proximity-prize/pull/776#issuecomment-7662253342)
closed because a tie no longer qualified for promotion. The open PRs at
the #778 snapshot were #748, #756, #772, #774, #777 and #778.

| Proposal | Commit | Claimed lower score | Agreements | Reusable work or reason to omit |
|---|---|---:|---:|---|
| [#769](https://github.com/proximity-prize/proximity-prize/pull/769) | `5076f4f4` | 69.78 | 179,652 | General finite-difference ranks and exact order-two contact |
| [#770](https://github.com/proximity-prize/proximity-prize/pull/770) | `92c55a61` | 69.77 | 179,662 | Two replacement tiles and profile-specific selectors |
| [#771](https://github.com/proximity-prize/proximity-prize/pull/771) | `b4830903` | 69.77 | 179,662 | Revised caps, costs and numerical tables |
| [#772](https://github.com/proximity-prize/proximity-prize/pull/772) | `6ae079ef` | 64.19 | 1,481,386 | Weighted degree bound on the Sylvester determinant |
| [#773](https://github.com/proximity-prize/proximity-prize/pull/773) | `283b2722` | 69.77 | 179,662 | Symbolic powers and simultaneous degree bounds |
| [#774](https://github.com/proximity-prize/proximity-prize/pull/774) | `c41bb693` | 64.19 | 1,481,386 | Count simple roots outside a forbidden set |
| [#775](https://github.com/proximity-prize/proximity-prize/pull/775) | `c1092984` | 69.77 | 179,662 | Codimension interpolation and tail estimates |
| [#776](https://github.com/proximity-prize/proximity-prize/pull/776) | `6436eca2` | 69.77 | 179,662 | Combines files from #768 and #770 |
| [#777](https://github.com/proximity-prize/proximity-prize/pull/777) | `2507c0a1` | 69.79 | 179,643 | Revised overhead intervals and an updated anchor reserve |
| [#778](https://github.com/proximity-prize/proximity-prize/pull/778) | `f8d1d8fc` | 69.78 | 179,652 | Reduced low window and the #769 band starting at 2,351 |

At #768, all 17 nonpersistent tile layer tests fail. For example the
first needs 723,849,042,392,259,924 to be strictly below
699,449,443,392,357,312. The separate price checks succeed.
At #769 and #773 the layer bound increases to 724,709,925,348,046,239.
The minimum slack is 135,816,922,209,429. At #771 the first cap falls
from 57 to 44 and the cost multiplier rises. The minimum layer slack
is 144,922,143,522,549. At #770 two different tiles replace the old family.
The [integer replay](../../scripts/integration/check_prize_tiles.py) checks all 78 tiles.
The original replay used the #770 cost coefficients for #777.
Reading the coefficients from each submission's `bvpTerm` corrects
the two #777 prices to 52,427,388,259,121 and 82,503,359,389,458.
Both still pass. The corresponding #778 prices are 52,420,583,848,535
and 82,492,631,486,095. All nine revisions cover all 232 required shapes.
For each of #769, #770, #771 and #773 the 36 seed bills pass 11,844 integer checks. These checks only
concern those specific inequalities. The score decisions are recorded separately above.

Both #775 and #776 pass the two-tile check at all 232 shapes.
In #775 the old `Band2351_ZPack0534` file still uses 179,672 in
its seed weights, but the import graph from `Solution.lean` bypasses
that file. Its 36 bills replay at 179,672 and cannot certify 179,662.
In #776 that file is reachable, and replaying the 36 bills at
179,662 gives minimum slack 1,821,534,447,878,672. All 140 changed
or added lower-track Lean files at #776 match earlier revisions at
the same paths, 134 in #768 and the remaining six in #770.

Proposal #777 uses radius $1843/5856$. Both replacement tiles pass.
The six intermediate [overhead intervals](https://github.com/proximity-prize/proximity-prize/blob/2507c0a1a58bb4991860ab61d94fd3c1ff9f880e/ProximityPrize/SubmissionLower/Solution.lean)
start at 2,343, 2,347, 2,350, 2,369, 2,447 and 2,600. They cover all
integers through 2,753 without gaps. At each lower endpoint $w$, the
claimed cap equals
$274906505968848007-72292738613828-2130706433\lfloor(33929-w)/2\rfloor-33929-262144-1$.
These checks leave the internal counting arguments to the Lean verifier.

[Proposal #778](https://github.com/proximity-prize/proximity-prize/blob/f8d1d8fc337763cacb742b567d6cbec2592fdf39/ProximityPrize/SubmissionLower/Solution.lean)
uses $45/143$. The actual four window starts are 1, 2,351, 2,429 and 2,581.
They cover all overheads through 2,733. The solution switches at 2,351
even though a comment in `MasterBridge6978` describes a switch at 2,388.
At each start $w$, the cap equals
$274906527814426447-72254385898043-2130706433\lfloor(33911-w)/2\rfloor-33911-262144-1$.
The [affine bound](https://github.com/proximity-prize/proximity-prize/blob/f8d1d8fc337763cacb742b567d6cbec2592fdf39/ProximityPrize/SubmissionLower/NativeAffineShave6978.lean)
keeps the exact side length before dividing by the cubed agreement gap.
At agreement 179,652, degree 133,499 and width 66, this gives
2,074,012,758,665,855 for each of the five helpers. The
[arithmetic regression](../../scripts/tests/test_prize_windows.py) checks
every endpoint through the final bridge window in both proposals and
recomputes the 25 affine helper prices. The affine lemma,
the order-two peel rank and the symbolic Euler rank have the same source
as #769. The revised profile does not supply a stronger general rank bound.

The downstream research modules retain the general arguments with their
original attribution, separately from the numerical profiles.

* [Rank bound](../../ArkLib/Research/ProximityGap/Frontier/PrimeHDPeelRankLB.lean)
  and [order-two equality](../../ArkLib/Research/ProximityGap/Frontier/PrimeHDExactPeelRankD2.lean)
  work for the full box of grades and jets. Equality need not persist after
  imposing a further weighted-degree cutoff.
* [Frobenius extraction](../../ArkLib/Research/ProximityGap/Frontier/PrimeHDFrobeniusBox.lean)
  uses the [symbolic power argument](../../ArkLib/Research/ProximityGap/Frontier/PrimeHDSymbolicPower.lean)
  for primes of height at most two. The [slice rank estimates](../../ArkLib/Research/ProximityGap/Frontier/PrimeHDSliceRank.lean)
  retain their valuation hypotheses.
* [Resultant degree](../../ArkLib/Research/ProximityGap/Frontier/PrimeHDJetResultant.lean)
  gives the cap $nA+mB-wmn$ over commutative rings. [Exterior roots](../../ArkLib/Research/ProximityGap/Frontier/PrimeHDExteriorRoots.lean)
  bounds how many simple roots can be lost to a factor with zero derivative
  in positive characteristic.
* The [two-direction filtration](../../ArkLib/Extensions/Data/LinearAlgebra/TwoDirectionFiltration.lean)
  now interpolates codimension at each intermediate level. The prefix bound
  combines with an independent upper bound for the remaining levels.
* The [symbolic-order criterion](../../ArkLib/Extensions/Data/Polynomial/Multivariate/TransverseDirections.lean)
  uses one common factor in the prime for all members in a stated degree
  range, together with a derivative of that factor outside the prime.
  Under these hypotheses, membership in the symbolic power of order $r$
  is equivalent to divisibility by the factor to power $r$ through $r=p$.
  Increasing the order by testing a derivative requires $r<p$.

### Promotions and proposals through #796

The 785 PR heads through #796 matched the GitHub inventory. The first-parent
changes from 92c55a61 to 8a52ffa4 were the following three promotions.
The benchmark scored [#778](https://github.com/proximity-prize/proximity-prize/pull/778#issuecomment-7667803335)
at 69.78, [#779](https://github.com/proximity-prize/proximity-prize/pull/779#issuecomment-7667894883)
at 64.30 (78,931,037/2²⁸, 1,480,504 agreements) and
[#781](https://github.com/proximity-prize/proximity-prize/pull/781#issuecomment-7669129340)
at 64.36. Neither upper bound changed. The benchmark failed on #772, #774,
#780 and #785. The remaining closed proposals were cancelled (#777, #784,
#786–788, #791) or below the required improvement (#782, #783).

On 14 December UTC, the [benchmark scored #790 at 64.38](https://github.com/proximity-prize/proximity-prize/pull/790#issuecomment-7684233347).
The promoted head matches the previously reviewed commit. All 191 changed paths
belong to the binary lower track. [The #789 run was cancelled](https://github.com/proximity-prize/proximity-prize/pull/789#issuecomment-7685050314).
The open PRs at that snapshot were #748, #756, #793, #795 and #796. Scores for unpromoted
proposals below follow from the claimed radii alone.

| PR | Head | Radius | Score | Agreements | Main change reviewed |
|---|---|---|---:|---:|---|
| [#789](https://github.com/proximity-prize/proximity-prize/pull/789) | `3d68bc71` | 283/899 | 69.81 | 179,623 | Rank steps and wider three-tile cover |
| [#790](https://github.com/proximity-prize/proximity-prize/pull/790) | `26c6d073` | 79,013,116/2²⁸ | 64.38 | 1,479,863 | Binary fourth-order inequalities and moment tables |
| [#792](https://github.com/proximity-prize/proximity-prize/pull/792) | `b8ecdb5a` | 1843/5856 | 69.79 | 179,643 | Only Band2429_NearModel and Jet4_Subcase2bRoute differ from #791 |
| [#793](https://github.com/proximity-prize/proximity-prize/pull/793) | `51a6f768` | 79,054,142/2²⁸ | 64.42 | 1,479,542 | Binary alpha prices and tilted degree plans |
| [#795](https://github.com/proximity-prize/proximity-prize/pull/795) | `823a8228` | 295/937 | 69.82 | 179,613 | Revised jet descent and band tables |
| [#796](https://github.com/proximity-prize/proximity-prize/pull/796) | `3a002a1d` | 1843/5856 | 69.79 | 179,643 | Same KoalaBear lower tree as #792 |

After [the #792 run was cancelled](https://github.com/proximity-prize/proximity-prize/pull/792#issuecomment-7688913242),
[#796 entered the benchmark queue](https://github.com/proximity-prize/proximity-prize/pull/796#issuecomment-7689018305).
Its parent is the promoted commit `26c6d073`. All 588 files under
`ProximityPrize/SubmissionLower` match #792 exactly (Git tree
`cfafaeecbb4127dffbd406c6d71e69c6379bfa72`). The binary changes between
the two heads came from #790. The repeated radius clears 69.79 by arithmetic,
with 69.80 requiring at most 179,633 agreements. The benchmark subsequently
promoted #796. [#793 failed verification](https://github.com/proximity-prize/proximity-prize/pull/793#issuecomment-7690495767)
and [#795 was cancelled](https://github.com/proximity-prize/proximity-prize/pull/795#issuecomment-7694072836).

The independent [tile check](../../scripts/integration/check_prize_tiles.py)
recomputes the nonpersistent p30R3 cover and prices. The two tiles in #780,
#782, #784, #785, #791, #792 and #796 cover 232 shapes. The minimum price slack for #792
and #796 is 2,784,089,982,077. In #787, #789 and #795
the three tiles cover 318 shapes with minimum price slack 2,730,873,076,144,
2,730,873,076,144 and 2,729,941,834,974 respectively. The lift scales change from 133,437 to 133,455, 133,455 and 133,444. These local checks pass
even for failed submissions. No global score follows from them.

The [binary locator argument](https://github.com/proximity-prize/proximity-prize/blob/438dfb11fad9e9a89a5a91c5953d5b9577ee1e6e/ProximityPrize/SubmissionBinaryLower/AlphaDiscBreakerHasse2Local6430.lean#L216)
extends to commutative rings of exponential characteristic p.
For q = pᵐ, Hasse derivatives of a qth power vanish off multiples of q.
Given Jᵠ = M Eᵠ + S, the [downstream proof](../../ArkLib/Extensions/Data/Polynomial/FrobeniusOrder.lean)
eliminates the undifferentiated M term from the qth power of
E DᵢJ − J DᵢE without inverting E. The [acceptance client](../../ArkLib/Tests/Data/Polynomial/FrobeniusOrder.lean)
recovers the binary signs. This identity gives no profile-specific extractor
budget. A search of the Lean sources on the cited main and
[downstream #1463](https://github.com/SlopDotCash/proximityprize/tree/555682031fc1459b3e53e6fca10d28dd6c54db1a)
found no companion protocol claim to submit.

## Hasse derivatives and local multiplicity

A portable result comes from SinatrasC's [Jet4_HasseOrder](https://github.com/proximity-prize/proximity-prize/blob/4533893ea5c4fb012e057c68fb3f2381b0ceac26/ProximityPrize/SubmissionLower/Jet4_HasseOrder.lean), Git blob `92b6a823fa7bbd293ae863ec799ca95e5c422133`, Apache-2.0. The [downstream adaptation](../../ArkLib/Extensions/Data/Polynomial/Multivariate/HasseVanishing.lean) uses the existing `ArkLib.MvPolynomial.hasseDeriv`. Over perfect fields, vanishing of all Hasse derivatives below order d modulo a prime ideal implies membership in the dth power of the maximal ideal after localization. Failure of local membership gives a minimal derivative outside the prime with a quantitative total-degree drop.

The promoted [KoalaBear upper proof](https://github.com/proximity-prize/proximity-prize/blob/2101c2cec61c4d5cda1ac80bd221a84d8015248f/ProximityPrize/SubmissionUpper/OrbitPencil.lean) also illustrates a rational pencil on a 512-by-512 grid with 272 whole fibres and a 511-point core. Its specific counting constants depend on the challenge field and grid.

## Submission decision

**No eligible improvement found** on [downstream main 9b04e621](https://github.com/SlopDotCash/proximityprize/tree/9b04e621a449790dd410efcad4868c4618d445c4)
or in the integration snapshot `ad4c6844893e35f0a6eb1392b1a518c2865ec1d6`.
The half-rate bounds below concern first failure at length 2³⁰ over
primes at least the BLS scalar prime. The Lean production brackets
apply on smooth grids below 2²⁵⁶. The written arguments cover injective
grids. We inspected the declarations and searched the Lean tree for
`ProtocolClaim` and `ProtocolClaimUpper`. Neither occurs. Neither a
separate list or MCA bound at this length nor their combination in a
different field gives either protected target. No Lean build or official
verifier run was performed for this comparison.

| First-failure lower bound | Lean theorem | Written proof |
|---|---:|---:|
| Line MCA | [339,297,732](https://github.com/SlopDotCash/proximityprize/blob/9b04e621a449790dd410efcad4868c4618d445c4/ArkLib/Research/ProximityGap/Frontier/_S16L30OneCubicProduction.lean) | [346,051,825](https://github.com/SlopDotCash/proximityprize/blob/9b04e621a449790dd410efcad4868c4618d445c4/docs/research/proximity-gap/mca-polar-compression.md) |
| List | [347,782,882](https://github.com/SlopDotCash/proximityprize/blob/9b04e621a449790dd410efcad4868c4618d445c4/ArkLib/Research/ProximityGap/Frontier/TaperedBlsHalf.lean) | [351,491,825](https://github.com/SlopDotCash/proximityprize/blob/9b04e621a449790dd410efcad4868c4618d445c4/docs/research/proximity-gap/retained-boundary-list.md) |

### Earlier comparisons

At length 2³⁰ over primes at least the BLS scalar prime, the [progress ledger](https://github.com/SlopDotCash/proximityprize/blob/ae281c23e556a9be005f93136067be31f7984101/docs/research/proximity-gap/PROGRESS.md) records written half-rate first-failure lower bounds of [350,468,087 for list decoding](../research/proximity-gap/mixed-half.md) and [342,271,825 for MCA](../research/proximity-gap/mca-small-surfaces.md). We replayed the list calculation at 723,273,738 agreements and the MCA calculation at 731,470,000 agreements, including all 247,108 signed cases. The strongest global arguments here remain written. Separately, [PR #1774](https://github.com/SlopDotCash/proximityprize/pull/1774) gives a Lean theorem bounding the first half-rate list failure from below by 344,852,781 for every positive width on a smooth grid when the BLS scalar prime ≤ p < 2²⁵⁵. The floor is 344,919,094 for 2²⁵⁵ ≤ p < 2²⁵⁶. The protected targets require the combined extractor bound or the prescribed winning-set suffix on an extension-field profile. We found no matching `ProtocolClaim` or `ProtocolClaimUpper` candidate. The [older Toy leaderboard](proximity-prize-leaderboard.md) uses a different scalar. The [official verifier contract](https://github.com/proximity-prize/proximity-prize/blob/2101c2cec61c4d5cda1ac80bd221a84d8015248f/README.md) requires track-local proofs on pinned dependencies with only the permitted axioms and independent verification of the exact revision.

### Later operational list bounds

[PR #1796](https://github.com/SlopDotCash/proximityprize/pull/1796) improves both intervals at all four rates. At half rate the [staircase theorem](https://github.com/SlopDotCash/proximityprize/blob/b15c5df35b3d69a1b6cbed5a3d54cbfded277882/ArkLib/Research/ProximityGap/Frontier/StaircaseListBracket.lean) gives first-failure floors of 344,871,287 and 344,938,524 in the two prime ranges above. The [integer replay](../../scripts/probes/replay_staircase.py) gives the last safe counts, each one smaller than the corresponding floor. The grid is still of length 2³⁰ over a prime field. These advances leave the companion submission decision unchanged.

The [next list update](https://github.com/SlopDotCash/proximityprize/commit/fe29edb8764b6a15ed1825440d36e02f8cf1dfc2) gives written lower bounds for every injective grid in the prime-field setting. We reran the integer and rational checks at all three improved rates.

| Rate | Agreements | Safe errors | First-failure lower bound |
|---|---:|---:|---:|
| [1/2](../../scripts/probes/fourth_order_lists/short_half.py) | 723,237,535 | 350,504,289 | 350,504,290 |
| [1/4](../../scripts/probes/fourth_order_lists/twenty_nine_quarter.py) | 474,151,500 | 599,590,324 | 599,590,325 |
| [1/16](../../scripts/probes/fourth_order_lists/dual_sixteenth.py) | 204,297,571 | 869,444,253 | 869,444,254 |

The calculations leave the next integer open in each case. The [Lean witness lemmas](../../ArkLib/Research/ProximityGap/Frontier/SyndromeDepth.lean) cover the underlying rank and separation steps. These calculations do not establish the companion extractor claim.

At [0cb36db04](https://github.com/SlopDotCash/proximityprize/commit/0cb36db04)
the written first-failure floors increased to [350,504,916 at half rate](../../scripts/probes/fourth_order_lists/shift_half.py)
and [763,069,245 at eighth rate](../../scripts/probes/fourth_order_lists/refined_eighth.py).
Both arithmetic replays pass. The [syndrome criterion](../research/proximity-gap/syndrome-depth.md)
reduces the size of a witness for list overflow. The [prime-window result](../research/proximity-gap/prime-window-transfer.md)
controls an MCA upper bound in a separate family of prime fields. None
of these is an eligible improvement to a companion `ProtocolClaim`.

At [downstream main d68fcf4a](https://github.com/SlopDotCash/proximityprize/commit/d68fcf4a238bf479db8febc1a23c70043e7aeb1f),
the written half-rate first-failure floors are [351,391,825 for lists](https://github.com/SlopDotCash/proximityprize/blob/d68fcf4a238bf479db8febc1a23c70043e7aeb1f/docs/research/proximity-gap/combined-722350.md)
and [344,548,886 for line MCA](https://github.com/SlopDotCash/proximityprize/blob/d68fcf4a238bf479db8febc1a23c70043e7aeb1f/docs/research/proximity-gap/mca-derivative-products.md).
Both cover injective grids of length 2³⁰ over primes at least the BLS scalar prime
and every positive width. Lean checks numerical implications with geometric
inputs. At 549,453,955 agreements, [secant projections](https://github.com/SlopDotCash/proximityprize/blob/d68fcf4a238bf479db8febc1a23c70043e7aeb1f/docs/research/proximity-gap/secant-rank.md)
force a list exceeding the BLS budget to have combined affine dimension at
least 133 for messages and complementary locators. Larger dimensions remain
open. These results do not supply a companion certificate for either fixed profile.

## Reproduction

Use a local clone including pull-request refs. Promotions changed the
heads of #767, #849 and #850, so fetch the original submissions by full
hash for the historical checks. The Lean check assumes the downstream HasseDerivative module has been built. The [comparison script](../../scripts/integration/compare_prize.py) reads Git trees and checks exact score inequalities. It reports a null next target if the score would require an inadmissible radius. The unique blob count covers modified Lean contents under submission roots, excluding contents found elsewhere in the baseline ProximityPrize tree or among other PR changes. It neither executes candidate files nor verifies Lean proofs.

```sh
git clone --no-checkout https://github.com/proximity-prize/proximity-prize /tmp/prize
git -C /tmp/prize fetch origin '+refs/pull/*/head:refs/remotes/prs/*'
git -C /tmp/prize fetch origin \
  b0b0f33b2fb52d8e24e53aef2c96e2d66b666e8e:refs/historical/767 \
  39dda5a09c52ba9ad76d59401cea2efff010742b:refs/historical/849 \
  e5dfa305b9ca72e6bb4e996f5353c02cb1e8ed65:refs/historical/850
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  a100198d a2a6e743 caa0db7f d58f7857 fe4eb9d0 d69907e3
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  fe4eb9d0 a2a6e743 caa0db7f 2101c2cec eaccad16 b0b0f33b
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  2101c2ce a2a6e743 caa0db7f b0b0f33b 68a9cdeb
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  59161995 a2a6e743 caa0db7f 68a9cdeb
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  59161995 a2a6e743 caa0db7f 5076f4f4 92c55a61 b4830903 6ae079ef 283b2722 c41bb693 c1092984 6436eca2 2507c0a1
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  92c55a61 a2a6e743 caa0db7f 6ae079ef c41bb693 2507c0a1 f8d1d8fc
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  92c55a61 f8d1d8fc 438dfb11 8a52ffa4
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  8a52ffa4 823a8228 51a6f768 b8ecdb5a 768a429e 26c6d073 3d68bc71 1acdd93d e3cdf021 \
  1e9a187b f95db2af aa139af1 6e044f5e 95f5f4c2 3df71e1a 438dfb11 caa0db7f a2a6e743
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  26c6d073 a2a6e743 caa0db7f b8ecdb5a 51a6f768 823a8228 3a002a1d
python3 scripts/integration/compare_prize.py /tmp/prize \
  c66f7f38 a2a6e743 caa0db7f 39dda5a0 e5dfa305 fc1f097b 745d3cb4 7f0d47d3
python3 scripts/integration/compare_prize.py /tmp/prize \
  13d7a0f9 a2a6e743 caa0db7f 39dda5a0 fc1f097b 745d3cb4 6cf6cdf3
python3 scripts/integration/compare_prize.py /tmp/prize \
  cf695f23 a2a6e743 caa0db7f fc1f097b 745d3cb4 6cf6cdf3
python3 scripts/integration/check_prize_contacts.py /tmp/prize
python3 scripts/tests/test_check_prize_contacts.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TripleCoefficient.lean
python3 scripts/integration/check_prize_tiles.py /tmp/prize
uv run --no-project --python 3.12 python scripts/tests/test_check_prize_tiles.py
uv run --no-project --python 3.12 python scripts/tests/test_prize_windows.py
uv run --no-project --python 3.12 python scripts/tests/test_compare_prize.py
./scripts/pg-iterate.sh ArkLib/Extensions/Data/Polynomial/Multivariate/HasseVanishing.lean
```
