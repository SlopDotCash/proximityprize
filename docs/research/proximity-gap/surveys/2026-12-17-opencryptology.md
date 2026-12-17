# OpenCryptology and the Proximity Prize, September to 17 December 2026

**Start with [Polygero](https://opencryptology.org/2026/2481) and
[Elliptic Codes Beyond Johnson](https://opencryptology.org/2026/3310).**
The first gives a useful space for testing candidate received pairs.
The second suggests counting agreement sets with much shorter products.
For a verifier that can ask for extra evaluations, read
[BEEP](https://opencryptology.org/2026/2930) with
[DEEP Revisited](https://opencryptology.org/2026/3053).

## What the follow-up changed

The review covers **1,500 titles and abstracts**, with 28 papers retained.
The following results are our applications and extensions of the paper
ideas. The papers do not claim these finite endpoints.

| Rate | P1 list first failure at least | P2 list first failure at least | Application |
|---|---:|---:|---|
| 1/2 | 324,049,862 | 324,049,862 | [Half-rate comparison](../contact-half-limit.md) |
| 1/4 | 555,064,643 | 555,064,644 | [Component counts](../contact-components.md) |
| 1/8 | 714,302,916 | 714,302,916 | [Component support](../contact-support.md) |
| 1/16 | 823,352,014 | 823,352,015 | [Component support](../contact-support.md) |

* **List safety.** Dao, Kominers and Thaler, Gabizon and Vitto suggested
  keeping contact information when a differential equation splits.
  [Counting branches](../contact-branches.md) and then controlling
  repeated factors by the [reduced discriminant](../contact-discriminant.md)
  improves every named list floor. The table adds one
  to the largest certified safe integer. The bounds are written, with
  exact arithmetic, solver checks and selected Lean lemmas.
* **List failure.** Al Kindi's subgroup lift suggested testing whether
  several reserved fibres could contribute. After the [fourth roots](../fourth-root-palettes.md),
  [eight reserved fibres](../eighth-root-palettes.md) give 1,078,591,570
  and 2,170,772,363 messages. The P1 and P2 eighth-rate first-failure
  ceilings fall to **918,552,532** and **918,552,563**. Lean checks
  the algebraic identities and the scalar lift conditional on the
  finite family. The construction and census are external.
* **Ordinary MCA at P2.** Combining BEEP's affine graphs with the
  incidence counting suggested by Huang and Zhang gives
  [two stronger first-failure floors](../mca-covered-hits.md),
  **314,070,001** at half rate and **536,080,001** at quarter rate.
  These are written improvements of 40,000 and 50,000 safe errors.
* **Ordinary MCA at P1.** The Polygero rank test now gives
  [recovery under erasures](../shifted-pair-erasure.md),
  [exact distance for a fixed pattern](../shifted-check-distance.md), a
  [cubic restriction on each error set](../shifted-coset-cubic.md)
  and [bounds for nearby private sets](../shifted-marked-list.md)
  at the proposed P1 half-rate successor. The bound falls from seven at
  26,000 deletions to three at 1,200. Within 24 deletions there are at
  most two pairs of a private set and an unlabeled mark set. These bounds exclude families of
  witnesses. They leave the decision for arbitrary supports open.
* **Modified sampling.** The BEEP triple count extends to [higher
  moments](../deep-flat-moments.md). At the pinned BLS radii use
  [three replies from four draws](../deep-quartic-projection.md)
  or [two from six draws and 86–94 bits](../deep-paired-projection.md).
  [Weighted stages](../deep-weighted-stages.md) test the newer written
  radii too. With the extra checks enforced, eleven field draws and two
  replies give at least 173 bits overall at those four radii.
* **Complete folding test.** The [ListFold calculation](../deep-listfold.md)
  includes every binary fold and the terminal queries. The original
  checks need at most 229, 111, 74 and 55 queries at the pinned radii.
  A projected variant suffices with 215, 104, 69 and 52 at the larger
  radii. [Power sums](../deep-power-sums.md) then reduce the three-reply
  seed costs to **177, 177, 174 and 171** field draws, plus three later
  draws per fold. The [query samplers](../deep-fold-queries.md) lower
  the subsequent query costs to **4,591, 2,340, 1,601 and 1,230 bits**
  without extra queries, or 2,688, 1,355, 954 and 757 with at most
  10% more. These are interactive tests with fresh verifier randomness.

## Earlier experiments

The first pass identified 25 candidates. A second pass added Wang and
Xiang. A wider full-text search then added Block, Geren and Soni
on coordinate ordering and Cakan on the limitations of symbol expansion.
Applying the interpolation papers to the
existing contact proof raised all eight **written** list floors for the
two named primes. The exact first failures remain open. The current
[benchmark table](../full-prize-review.md#earlier-joint-lean-bracket-and-named-benchmark-fields)
keeps the checks in Lean separate from the written arguments.

* [New list certificates](../short-contact-profiles.md) add **102,906,
  47,086, 83,521 and 136,916 safe errors** in rate order. These use
  the first derivative, sharp local costs and smaller weight intervals.
  The [two-fibre allocation limit](../two-fibre-limit.md) explains why
  redistributing sites alone cannot improve the half-rate construction.
* [Shifted-pair extraction](../shifted-pair-extraction.md) sharpens the
  half-rate requirement to **codimension one** and identifies the missing
  site from a six-column computation. [Specialization](../shifted-pair-specialization.md)
  isolates the three splitting primes where the punctured four-word
  example exists at length 16. This census cannot decide length $2^{30}$.
* [Optimized first-order products](../short-first-order.md) add
  between 4,794,901 and 6,453,541 safe errors to the initial method.
  The first-order rank test has a sharp ceiling at every rate. Even
  perfect residual counting in this setup would fall short of the
  existing higher-order BLS results.
* [Charging pairs of labels](../pair-excess.md) gives a new conversion
  from joint lists to ordinary MCA. Lean checks the conditional implication
  for every linear code. At BLS the direct RS bounds remain stronger.
* [Projection and affine folding](../deep-batch-directions.md) extend
  the sample calculation to arbitrary widths and give an explicit
  obstruction to reusing samples. [Three simultaneous linear checks](../deep-linear-checks.md)
  remove the second batch for a modified check with a different verifier.
  Neither modified experiment moves the prize thresholds.

The three original applications below record the starting points for
these results. Their derivations are written with reproducible probes.

## What we could use

| Application | Result | What remains |
|---|---|---|
| [Ordinary MCA, a rank test](../shifted-pair-rank.md) | At the first prime, rate $1/2$, length $2^{30}$ and 268,435,457 errors, any over-budget pair must generate a shifted space of dimension at least $2^{30}-2$. The proof allows any positive finite width. | The high-rank cases survive. Use the test to reject low-rank candidate families before counting labels. |
| [Ordinary MCA and lists, short residual products](../short-residual-products.md) | Across four fixed profiles at length $2^{30}$, the exponents bounding bad scalar counts fall from 149–151 to 103–106 when only a small number of sites is used per product. At half rate this proves safety through 326,520,832 errors at BLS. | [Cubic Taylor interpolation](../shifted-cubic-mca.md) already reaches 334,677,595 there. The gain is relative to the full-product method alone. |
| [One modified fold, two sample batches](../deep-list-budget.md) | At the BLS scalar prime and the four [pinned list radii](../pinned-list-floors.md), a univariate sample followed by two fresh samples gives at least 136, 137, 138 and 140 bits respectively. The multilinear version gives at least 164 bits. | First replies must be fixed before the fresh samples. The probability averages over all samples and the final challenge. It gives neither ordinary MCA nor a full protocol guarantee. |

The distinction matters for the [two grand challenges](https://proximityprize.org/).
At error allowance $e$, a list counts codewords agreeing with **one**
word in at least $n-e$ sites. A bad scalar has a qualifying set on which
the combined word decodes but the two input words do not jointly decode.
A joint explanation elsewhere cannot fix that failure. Both counts must
stay within $B=\lfloor q/2^{128}\rfloor$ for the usual tolerance.
Safety through $e$ puts the first failure at least at $e+1$.
The first named prime has $B=2^{30}$. The BLS scalar field has a much
larger budget. See the [benchmark and sponsor tables](../full-prize-review.md).

## Eight priority papers

The first pass tested the first five papers and compared the last
three with the existing bounds. The follow-up used Dao, Kominers and
Thaler and Gabizon to [tighten the contact profiles](../short-contact-profiles.md)
and tested [allocations on two fibres](../two-fibre-limit.md) in the
subgroup construction suggested by Al Kindi.

| Paper and place to read | What carries over | Limit or decision |
|---|---|---|
| [2481 · Frigo and shelat, Polygero, §3](https://opencryptology.org/2026/2481.pdf) · Oct | Span the received rows and their coordinate shifts together with a higher-dimensional RS code. A nonjoint hit forces an extra dimension even after restriction to the hits. | The polynomial challenge changes the verifier. The [rank test](../shifted-pair-rank.md) instead counts ordinary scalars and includes an example where relaxing its rank condition fails. |
| [3310 · Vitto, Elliptic Codes Beyond Johnson, §§4–6](https://opencryptology.org/2026/3310.pdf#page=21) · Dec | Recover exact site residuals from jets and count independent products modulo the stage equation. We separate far witnesses with a short product and nearby ones with scalar factors. | The source uses elliptic codes. [The RS derivation](../short-residual-products.md) checks polynomial reconstruction and redoes the arithmetic at $2^{30}$, separately from replaying Table 2 at $2^{18}$. |
| [2930 · Bloemen and Garreta, BEEP, Thm 3.4 and Lemmas 3.7–3.10](https://opencryptology.org/2026/2930.pdf#page=14) · Nov | At most $e+1$ bad labels use a single affine graph of codewords. Every noncollinear triple gives a nonzero codeword annihilated by consistent samples. | The graph count works for raw witnesses. The probability estimate needs extra samples. Four independent univariate samples in one batch suffice at the pinned BLS list radii under the tested tail bound. |
| [3053 · Frolov, Thaler, Yogev and Zheng, DEEP Revisited, §3](https://opencryptology.org/2026/3053.pdf#page=7) · Nov | Use collisions in each list after the first reply, then count triples against fresh samples. The order of the replies changes the bound. | Theorem 3.1 has strict agreement and positive slack conditions. Our [two-word argument](../deep-list-budget.md) derives the zero-loss estimate directly for one fold. |
| [2617 · Manzur, MCA and List-Decoding, Thm 8.1](https://opencryptology.org/2026/2617.pdf#page=44) · Oct | Keep the finite list correction in the margin $G$. The [integer check](../short-residual-products.md#lists-and-the-cost-of-going-through-a-list-theorem) locates the last usable radius with each new list cap. | At half rate the list conversion reaches 178,017,295 errors versus 326,520,832 directly. With the larger pinned list caps even the first summand in (22) exceeds the BLS budget at one error. This limits the certificate. |
| [2056 · Dao, Kominers and Thaler, RS Beyond Johnson, §§5 and 8](https://opencryptology.org/2026/2056.pdf) · Sep | Track the actual derivative order and jet degree during elimination. Keep challenge degree separate from message degree and optimize the incidence split. Arbitrary prescribed RS sites are allowed. | The first-order limiting curve needs positive slack. The existing four [formal comparisons](../bounds-2026-12-17.md) already pass that curve for both tests. Higher orders still require finite degree and field checks. |
| [2245 · Al Kindi, near-capacity lists on subgroups, Thm 1.1](https://opencryptology.org/2026/2245.pdf) · Sep | For $n=hs$, $k=mh$, lifting fixed-product $(m+1)$-subsets gives at least $\binom{s-1}{m+1}/s$ words at $k+2h-1$ agreements. This is a concrete source of failure witnesses on smooth domains. | Replaying the [comparison](../bounds-2026-12-17.md) gives quotient sizes 256, 256, 256, 512 for the uniform field budget. The repo improves the first two ceilings and matches the others in that comparison. Smaller named primes need separate accounting. |
| [2048 · Gabizon, linear list bounds, Thms 1, 3 and 4](https://opencryptology.org/2026/2048.pdf) · Sep | The derivative constraints give a linear-size list in a band beyond Johnson. A useful check for small budgets is the constant multiplying $n$. | The [first-order optimization](../../../kb/gabizon-2048-body-read-2026-12-17.md) reaches error fractions about .3101, .5312, .6809, .7816. All fall below the pinned BLS list radii. A linear asymptotic bound alone cannot settle $B=n$ or $2n$. |

## Six papers that delimit the claims

| Paper | Insight for the prize |
|---|---|
| [2424 · Dao et al., binary-field counterexamples, Thm 5.4 and Cor 4.2](https://opencryptology.org/2026/2424.pdf) · Oct | Large lists of exceptional challenges can occur on binary additive domains. A multiplicative group in a finite binary field has odd order, excluding the required $2^{30}$ subgroup. The pair-collision count in the corollary is useful independently. Compare the [projective list transfer](../same-domain-list-to-mca.md). |
| [1894 · Kominers, Thaler and Zheng, general linear codes, Thm 1.1](https://opencryptology.org/2026/1894.pdf) · Sep | The general-code proximity guarantee at $1-(1-\Delta)^{1/3}$ is tight given distance $\Delta$ alone. A stronger uniform argument needs more structure, such as the polynomial root bound used above. |
| [2863 · Chiesa et al., Affine Combiners, §6](https://opencryptology.org/2026/2863.pdf#page=29) · Nov | Two random coefficients give a position-dependent fold and the main bound allows a lost agreement. The scalar lower construction is a useful check on any proposed improvement to the $e+1$ graph count. Conditioning the affine experiment on zero slope forfeits its guarantee. |
| [3188 · Cascudo et al., ListFold, Thm 1 and Lemmas 3–7](https://opencryptology.org/2026/3188.pdf#page=16) · Dec | Keep track of the three message evaluations used to filter candidates. Different openings can select different polynomials. [Count simultaneous replies](../deep-listfold.md) to certify the interactive test. Unfiltered candidates remain a separate problem. |
| [2133 · Li et al., folding linear codes, Thm 4.9](https://opencryptology.org/2026/2133.pdf) · Sep | A polynomial curve of candidate codewords can be counted by its degree and the number of error sites. At degree one the graph cost is $e+1$. The strongest applications use folded RS or multiplicity codes, which change the alphabet and positions. |
| [2958 · Cakan, multiplicity-code expansion, Lemma 22](https://opencryptology.org/2026/2958.pdf#page=105) · Nov | Count distinct coordinate and symbol pairs after restriction. In ordinary RS, [a pencil of messages](../deep-fold-queries.md#why-ordinary-symbols-need-a-worst-case-set-bound) can put the entire deficit on any $k-1$ sites. Derivatives separate those messages. |

## Seven methods worth retaining

| Paper | Useful test and its boundary |
|---|---|
| [2019 · Wang and Xiang, The Geometry of Zero Knowledge, Proposition B.3](https://opencryptology.org/2026/2019.pdf#page=50) · Sep | A minimax kernel bound limits how well a fixed number of linear checks can filter a list. With the single-difference BEEP estimate two outputs fall short. [Two differences](../deep-paired-projection.md) change that test. A [quartic extension construction](../deep-linear-checks.md) with three simultaneous outputs passes at all pinned BLS radii. |
| [3151 · Kudo and Yokoyama, Gröbner specialization, Thm 3.1](https://opencryptology.org/2026/3151.pdf#page=9) · Dec | Before transporting a homogeneous ideal calculation, compare the two Hilbert functions through the degree used and verify the required initial segment condition. The [punctured four-word census](../shifted-pair-specialization.md) demonstrates this distinction over all splitting primes at length 16. |
| [3123 · Huang and Zhang, expand-accumulate-accumulate codes, Lemma 20 and §8](https://opencryptology.org/2026/3123.pdf) · Nov | For three words, total agreements with one center are bounded by $n$ plus the three pair equality counts minus the triple equality count. For an application of the pair term see [joint list charges](../pair-excess.md). The random encoder estimates do not transfer to a fixed grid. |
| [2454 · Nguyen, Shamir leakage, §6.1](https://opencryptology.org/2026/2454.pdf) · Oct | Zeros on the complement of a dual support already count as agreements to zero. Grouping by support size before charging the remaining hits is useful. Leakage distance averages over a distribution, whereas the prize maximizes over received words. |
| [2806 · Gurkan, Novakovic and Rothblum, expander codes, Thm 8 and Lemma 11](https://opencryptology.org/2026/2806.pdf) · Nov | After puncturing, a distance guarantee on the relaxed code can force an identity. The key check is whether the restricted constraints still have that distance. RS parity checks lack the sparse checks assumed there. |
| [3043 · Cho, Jung and Kim, TB-IOPP, Lemma 4](https://opencryptology.org/2026/3043.pdf) · Nov | Distinguish distance on whole fibres from symbol Hamming distance. When local dimension fills a fibre of size $m$, one wrong symbol can spoil that fibre, losing a factor $m$. The [two-fibre allocation bound](../two-fibre-limit.md) counts individual sites. |
| [2433 · Block, Geren and Soni, distance preservation, p. 23](https://opencryptology.org/2026/2433.pdf#page=23) · Oct | Permute columns consistently before sampling. [Bit reversal](../deep-fold-queries.md) makes siblings contiguous at every binary layer. This allows sampling on the pair space with an exact finite error budget. |

## Seven applications and adjacent settings

These are useful when deciding what a proved RS bound would buy.

| Paper | Connection |
|---|---|
| [2681 · Ligero-IOP, Thms 15–17, 22 and 25](https://opencryptology.org/2026/2681.pdf) · Oct | Separate the original protocol's MCA input from the variant that buys a better rate with out-of-domain sampling. |
| [2147 · ReedWeave, Thms 2–3](https://opencryptology.org/2026/2147.pdf) · Sep | Track the shared challenge and how interleaving and folding change the length before substituting a numerical bound. |
| [2790 · Vector Commit-and-Reduce, Appendix D](https://opencryptology.org/2026/2790.pdf) · Nov | Canopy reduces opening claims to proximity claims. An existential generator with negligible error does not specify the scalar or the finite budget here. |
| [3324 · FUSE, Lemma 3.1](https://opencryptology.org/2026/3324.pdf) · Dec | Uses correlated agreement for low-degree parameter curves in unique decoding. The application illustrates where increasing a radius would need new analysis. |
| [2606 · Projected Goppa codes, Thms 2 and 5](https://opencryptology.org/2026/2606.pdf) · Oct | A binary Frobenius orbit is the local object. Preserving its projection is an additional hypothesis for transferring the test. |
| [2175 · Rotor, §5](https://opencryptology.org/2026/2175) · Sep | The conclusion holds after reduction to a lower precision ring. That reduction can change equality on a support. |
| [2081 · Rank-metric FRI for Gabidulin codes](https://opencryptology.org/2026/2081) · Sep | Folding respects Frobenius twists. A small rank of the error vector does not imply a small number of error sites. |

## Coverage and verification

The [complete screening ledger](2026-12-17-opencryptology.tsv) records each
paper ID, month, title, source link, decision, indexed phrase hits and
abstract digest. Counts reflect the linked ePrint listings as retrieved
on 17 December. December is partial. The separate manuscripts feed and
later revisions of papers first listed in older months are outside this
window.

| OpenCryptology listing | Unique papers | Abstracts matched | Retained |
|---|---:|---:|---:|
| [September](https://opencryptology.org/2026?month=9#papers) | 434 | 434 | 9 |
| [October](https://opencryptology.org/2026?month=10#papers) | 426 | 426 | 7 |
| [November](https://opencryptology.org/2026?month=11#papers) | 420 | 420 | 8 |
| [December to date](https://opencryptology.org/2026?month=12#papers) | 220 | 220 | 4 |
| **Total** | **1,500** | **1,500** | **28** |

1. Use the four month pages for membership, with ePrint IDs as keys.
   The snapshot runs from 2026/1850 through 2026/3354, excluding the five
   unlisted IDs 2020, 2127, 2564, 3010 and 3267. All titles matched the
   [IACR year index](https://eprint.iacr.org/2026/) by ID after whitespace
   normalization. The ledger hashes the UTF-8 abstract after stripping
   markup, decoding HTML entities and joining whitespace-separated tokens
   with one space. It contains no paper text or abstract copies.
2. Screen titles and abstracts programmatically across the entire set.
   Check RS, proximity and agreement terms as well as interpolation,
   MDS, list recovery, folding, algebraic geometry, specialization and
   related techniques. Review candidate results against the current
   code, field, budget, generator, distance and support quantifiers.
3. Cross-check the [OpenCryptology full-text index](https://opencryptology.org/llms.txt)
   with five quoted phrases and year 2026, following cursors past the
   window. There were 60 IDs for “list decoding”, 40 for “proximity gap”,
   24 for “correlated agreement”, 5 for “proximity prize” and 3 for
   “hidden derivative”, with 72 distinct IDs in the union. This is
   the phrase column in the main ledger. The wider sweep added 17
   searches. The [page index](2026-12-17-opencryptology-pages.tsv)
   records **1,360** distinct paper, phrase and page triples across
   **843** distinct pages and **159** papers, including 87 additional
   papers. Its 20 nonempty phrases plus “power decoding” and “subspace
   evasive” specify all 22 queries. New hits on 3351 and 3354 illustrate
   that indexing changes even during the review. A match may be a
   bibliography entry or a phrase with another meaning.
4. Read relevant sections of the strongest candidates and compare the
   assumptions with the [campaign exclusions](2026-11-27-no-go-map.md#8-a-filter-for-new-proposals).
   The last two adjacent settings use abstracts and indexed passages.
   The 1,472 entries marked Screened had no transfer worth retaining
   in this pass. This is a screening review with targeted full-text
   checks. It cannot exclude useful details hidden in other proofs or
   missed by the text extraction.

**Why some strong keyword matches were screened out.**
[Akita, Table 14](https://opencryptology.org/2026/1983.pdf#page=176)
matches four search phrases, including the prize by name in its
[bibliography](https://opencryptology.org/2026/1983.pdf#page=124).
Its comparison uses existing unique-decoding and Johnson guarantees.
[Ziren, p. 27](https://opencryptology.org/2026/2330.pdf#page=27)
uses the same two regimes for its parameter calculator. Neither
comparison supplies a new bound on exceptional scalars.
[Witness Semantic Security, p. 9](https://opencryptology.org/2026/3261.pdf#page=9)
has exceptional challenges in the title, but its list-decoding step
recovers a witness by Goldreich–Levin. It gives no list cap for a
fixed Reed–Solomon domain.
[Time-Space Tradeoffs, p. 43](https://opencryptology.org/2026/2406.pdf#page=43)
computes the forward map of a binary condenser using derivatives.
Its cost model supplies no scalar RS collision estimate. Likewise
[the algebraic geometry construction](https://opencryptology.org/2026/2494.pdf#page=12)
uses multiplication in an enlarged code, and
[SmallWood](https://opencryptology.org/2026/2880.pdf#page=17) uses a
different degree test. Neither identifies an additional constraint on
the ordinary challenge.

## Reproduce the applications

Run from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/probe_shifted_pair_rank.py
python3 -B scripts/probes/probe_short_residual_products.py
python3 -B scripts/probes/probe_deep_list_budget.py
python3 -B scripts/probes/probe_deep_fold_queries.py
python3 -B -m unittest discover -s scripts/tests -p 'test_opencryptology_transfers.py'
```

The tests replay extraction, contact, first-order rank, pair and
modified-fold probes. They run the short controls for both the
[fourth-root](../fourth-root-palettes.md#verification-boundary) and
[eighth-root](../eighth-root-palettes.md#reproduction-and-proof-boundary) censuses. For the longer computations use the [16-site sieve and
independent lift check](../shifted-pair-specialization.md#reproduce),
[allocation search](../two-fibre-limit.md), [interval verification](../short-contact-profiles.md)
the [full MCA replays](../mca-covered-hits.md#reproducing-the-integer-bill)
and the [affine fold recount](../deep-batch-directions.md). These notes
give the compiler, solver and input requirements for each run.

For the older baselines, run the [four-rate comparison](../../../../scripts/probes/probe_prize_comparison.py)
and [Gabizon comparison](../../../../scripts/probes/s14_gabizon_2048_compare.py).
These use historical snapshots. The current [list](../grand-list-experiments.md)
and [MCA](../full-prize-review.md) ledgers govern claims about the repository.
