# Delta Star research dossier

This is the canonical dossier for `SlopDotCash/proximityprize`. The complete dated v3
research record and v4 standalone update are consolidated below; their snapshots are
historical evidence, not live issue status or a new proof claim.

## Current proof status — 2026-11-29

The consolidated statement of the problem, of what is proved, of the conjectured answers and of
the precise missing theorems is [grand-challenge-theory.md](grand-challenge-theory.md). It
supersedes the narrative status below where they differ; the numerical ledger remains
[PROGRESS.md](PROGRESS.md) and the reviewer's table [full-prize-review.md](full-prize-review.md).

- **Sponsor regime.** Kernel-checked theorems bracket both challenges at all four rates for
  every prime $P_{\mathrm{BLS}}\le p<2^{256}$ and every smooth domain of order $2^{30}$, at every
  width: first failing list counts in [344,324,637; 524,288,001], [590,526,858; 796,917,761],
  [753,349,118; 931,135,489], [859,955,370; 1,002,438,657], and MCA counts in
  [332,922,881; 524,288,001], [570,425,345; 796,917,761], [734,003,201; 931,135,489],
  [843,055,105; 1,002,438,657], in descending rate order. For $p<2^{255}$ both rate-1/2
  ceilings drop to 524,287,992.
  [Theorem](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV4.lean)
- **Benchmark cells.** Three MCA cells are exact. The other thirteen are bracketed, and eight
  referee audits found no mathematical error in any endpoint chain
  ([audits](audits/README.md)). The rate-$1/8$ list ceilings 920,649,729 and 921,814,814 are
  now kernel-checked on every smooth domain of order $2^{30}$
  ([note](list-congruence-upper-bounds.md)).
- **What blocks closure.** For MCA, the classification of split pencils on $\mu_n$ is solved in
  characteristic zero but does not transfer to the named primes; three independent attempts and
  a referee found sharp obstructions for characteristic-free identities, norm size and point
  counting ([verdict](surveys/2026-11-28-transfer-wall-verdict.md)). For lists, the missing
  step is an inverse theorem for over-budget lists; it is proved at agreement $k+1$ conditionally
  on a lemma checked to $n=256$ ([report](surveys/2026-11-29-list-inverse-theorem.md)). The
  structured-profile prediction of the list answers is refuted at rate $1/8$ by the new
  kernel-checked ceilings.

## Proof status — 2026-11-27

Lean proves exact finite rank tests for the first failing MCA and list error counts on every supplied smooth code at the four prize rates. Some cryptographic-size instances have exact numerical results. At the two designated length-$2^{30}$ primes, three of the eight MCA counts have exact numerical values and the eight list counts have certified bounds. The referee manuscript states the literal real-radius conclusions and compares the operational cutoffs with Johnson and the relative minimum distance. [Manuscript](support-rank-thresholds.tex) · [Formal statements and reproduction](full-prize-review.md) · [Current numerical ledger](PROGRESS.md)

For the length-32 subgroup of $\mathbb F_{277^{16}}$, the list first failures at the four prize rates are **10, 16, 20 and 23 errors**. This is the only budget-three field of absolute degree at least 13 admitting such a subgroup. [Residue-degree proof and finite-field verification](mu32-residue-degree-list.md)

At all four prize rates, written proofs give length-independent worst-case list bounds strictly beyond the asymptotic Johnson radius on every injective grid, at every positive width. At quarter rate, agreement on $249n/500$ sites leaves at most 510,014 words in characteristic zero or $p>\max(50000,1000n)$. The numerical first-failure intervals for both designated primes remain in the review table. [All four bounds and characteristic hypotheses](full-prize-review.md) · [Quarter-rate four-term proof](quarter-list-four-term-uniform.md) · [Independent Riccati proof](quarter-list-uniform-length.md)

On the second named field the sixteenth-rate list first failure is at least **820,050,001 errors**. Counting split and irreducible quadratic components separately gains 248,118 errors in the budget-$2n$ bound. [Written proof and exact arithmetic verifier](sixteenth-quadratic-population.md)

At sixteenth rate on **both named fields**, every received word through **819,801,882 errors** has a list of at most $n=2^{30}$ words, at every positive width. The first-failure lower bounds increase by 1,073,742 and 536,871. The proof chooses a separate interpolation multiplicity at each site from the contact order of the primary factor there. [Proof and exact comparisons](sixteenth-list-factor-contact-orders.md)

At the first named half-rate MCA candidate, **268,435,457 errors**, the four required punctured polynomial heads must use **at least 25,707 monomial degrees in their differences** after removing their common polynomial factor. Before division at least 26,550 degrees are necessary. A [written joint support bound with exact arithmetic](joint-matching-support.md) uses rank two on short frequency progressions and three trigonometric moments of the exponent set. A [seven-column refinement](seven-columns.md) handles the six-overlap profile using a difference count and a separate eighth-root coset argument. At least three of the six pair differences have 16,384 terms or more. Each product of two complementary differences is nonzero at at most six sites, forcing at least $n/4$ of its coefficients to be nonzero by dyadic Fourier inversion. [Punctured-head proof and finite controls](half-successor-sparse-heads.md) · [Lean moment-support theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicMomentSupport.lean)

At eighth rate on the second named field, **709,206,474 errors** are safe for every center and every positive width. This raises the lower bound on the first failure by 536,871. The proof uses the contact orders of the coefficient of the quadratic derivative term and its ordinate derivatives. [Proof and rational certificate](eighth-list-quadratic-coefficient-contacts.md)

On the 64-site quotient of the first named quarter-rate grid, an improvement over **480,946,859** errors using any number of quotient words exists exactly when three heads already improve that count. This reduces the question on this quotient to a degree-at-most-15 map with score at least 37. On 64 sites, two disjoint equal-degree full fibers and seven sites in a third fiber force both full fibers to be invariant under negation. Six sites can occur without that symmetry. The latter result holds in characteristic zero and on both named fields. [Quotient proof, sharp witness, and checks](quarter-four-heads-64-fibers.md)

At the first named quarter-rate MCA candidate, **447,392,428 errors**, a witnessing pencil must use **at least eleven distinct monomial degrees**. The same minimum applies separately to each of the two triangle pencils required at the first named half-rate candidate, **268,435,457 errors**. A count of constant cosets and a packing bound for simultaneous exponent multiples give the obstruction on the full grid in its actual characteristic. On every normalized quotient of size at least $2^{28}$, arbitrary eight-term joint supports cannot improve the quarter-rate three-head witness. [Full-grid proof and verifier](quarter-pencil-frequency-compression.md) · [Coset interpolation and equality cases](quarter-split-coset-interpolation.md)

Every received word on the first named quarter-rate code is safe through **540,186,851 errors**, for every positive interleaving width. This raises the previous lower bound on the first possible list failure by 41,027. A single quotient cap controls the full degree-five weight interval, and tangency in squared class frequency bounds the four-anchor cofactor rank. [Proof and exact verifier](quarter-four-anchor-dual.md)

On the first named quarter-rate MCA grid, three targets of a cross ratio of four scaled monomials have score at most **$9n/16$** for every choice of exponents, coefficients and targets. Independently, the exact maximum over arbitrary coprime numerator and denominator with at most four monomial degrees in their combined support is **$9n/16$**; a cubic pulled back from 16 sites attains it. At the first undecided error count of 447,392,428, any witnessing reduced pencil must use at least six distinct degrees. The earliest failure within the four-degree family is 480,946,859. [All cross-ratio quotients](quarter-monomial-all-targets.md) · [Four- and five-degree bounds](quarter-sparse-pencil-scores.md) · [Lean projective power-graph bound](../../../ArkLib/Research/ProximityGap/Frontier/PowerProjectivityMatches.lean)

On either designated 512-site subgroup, seven matches between two independently scaled grids force a projectivity to be a scaling or reciprocal scaling. The sharp six-site example and all ordered four-point comparisons were checked over each prime. [Cross-ratio census and involution consequence](named-512-projectivities.md)

For complex dyadic roots of unity, a degree-$d$ rational function has three disjoint fibers of $d$ grid sites on the order-$N$ subgroup for some choice of that function exactly when **$3d\le N$ and the odd part of $d$ is 1 or 3**. The quintic elimination checks 70,216 exponent charts across all conductors, and the degree-ten obstruction follows from a divided difference. The classification holds on either named 128-site subgroup; at 256 sites the exclusion applies to the same labeled configuration tested at both primes. The full finite-field grid remains outside that transfer. [Degree spectrum and construction](dyadic-full-fiber-degree-spectrum.md)

For the single 130-bit field $\mathbb F_{5700000067^4}$ on sixteen sites, both challenges now have exact numerical answers at **all four rates**. In rate order $1/2,1/4,1/8,1/16$, MCA first fails at **3, 3, 3, 3** errors and list decoding first fails at **6, 8, 11, 12**. Four explicit cubics realize the quarter-rate boundary over every field with a sixteenth root of unity. The same thresholds hold for every budget-three field whose subfield generated by a primitive sixteenth root has extension index at most three. [All four proofs, characteristic range and field verification](sixteen-all-rate-thresholds.md) · [Pair-minor norm certificate](mu16-pair-rank-transfer.md)

For the first named quarter-rate MCA problem, the optimum among attacks whose scalar differences come from the 32-site power quotient after removal of a common locator is **480,946,859 errors**, even allowing arbitrarily many collinear scalar multipliers. An earlier unrestricted witness would require a different family. [Exact quotient-family result](quarter-four-heads-32-fibers.md) A separate proof covers the three collision fibers of the cross ratio of four scaled monomials with arbitrary exponents on the full subgroup. Their three-head score is at most $9n/16$. [Monomial cross-ratio bound](quarter-monomial-cross-ratio.md)

For the first-prime quarter-rate MCA problem, three arbitrary targets of a cross ratio of four scaled monomials cannot improve the known three-head witness on normalized quotients of **64 sites or at least 512 sites**. The subsequent [128- and 256-site census](quarter-monomial-all-targets.md) covers the two intermediate sizes. On 128 sites, independently, a projectivity agreeing with a power at five sites must be a scaling or reciprocal scaling. [64-site census](quarter-monomial-mu64.md) · [512 through the full grid](quarter-monomial-moderate-quotients.md)

For the first named field, a cross ratio of four scaled monomials of reduced degree below $N/4$ sends fewer than $9N/16$ sites into any three target values on every normalized dyadic quotient of size $262144\le N\le2^{30}$. This excludes arbitrary choices of the three target values at those sizes. [Proof and computational controls](quarter-monomial-target-compression.md)

An earlier step in the complex classification restricted the possible odd parts to **1, 3 or 5**. A reflection identity excludes degree nine; the two remaining minority-pair patterns exclude degree seven. The individual named 128-site and common labeled 256-site transfers also apply to these exclusions. [Degree-nine proof](dyadic-nine-fiber-descent.md) · [Degree-seven proof](dyadic-seven-fiber-descent.md)

On a complex grid of power-of-two roots of unity, a rational function with three disjoint fibers of $d$ distinct grid sites must have **odd part of $d$ at most nine**. This rules out all three production successor degrees in characteristic zero. It also applies on each named 128-site subgroup and to common labeled configurations on the two 256-site subgroups. Whether such fibers exist on the full named $2^{30}$-site grids remains open. [Dyadic descent and limits of finite-field transfer](dyadic-three-fiber-descent.md)

At the first named quarter rate, the [fourth-word reduction](quarter-fourth-word.md) gives an exact decision by three or four collinear heads through **474,924,268 errors**. If the unrestricted first failure precedes the [four-head first failure](quarter-mca-four-collinear.md), it does so by one error, requires a three-head score of **4 modulo 6** and has only one additional scalar. The proof gives a rank test for that scalar. Lean verifies the cancellation, overlap and numerical implications. The classification and reconstruction are written arguments, and the production rank search remains open.

At length $2^{30}$, the **first and second designated fields** are respectively safe through **705,448,378 and 708,669,603 errors at eighth rate**, and **818,728,140 and 819,265,011 errors at sixteenth rate**. The bounds cover all centers and positive widths. The first eighth-rate proof combines a bound on words outside the differential equation with logarithmic cofactors. The other three budgets follow from degree bounds on the remaining factors. [Four proofs and exact verifier](low-rate-named-adaptive-cofactors.md)

On the first named eighth-rate code all centers are safe through **707,327,426 errors**. The contact orders of two solution graphs at a singular point control how many independent residue rows that point can contribute. A preceding slope-count argument already gives 706,522,120. [Contact-order proof](eighth-list-resonant-collisions.md) · [Slope-count proof](eighth-list-collision-multiplicities.md)

On the first named eighth-rate code every received word is now safe through **705,985,249 errors**, a gain of 536,871. A quartic discriminant bounds each candidate outside the main differential equation. For candidates on the equation, the same mean agreement controls both terms of the cofactor rank bound. [Proof and exact verifier](eighth-list-coupled-cofactor.md)

At half rate, **4391/6250 agreement** suffices for a list cap of **1,800,021** at every length in characteristic zero or above 20,000. The first named field is safe through **319,373,768 errors**. The proof uses the joint vanishing of two pole factors and the integer orders four and five in the local interpolation bound. [Proof and reproducible comparisons](half-list-cubic-primary.md#a-half-rate-bound-at-43916250-agreement)

At half rate, **703/1000 agreement** gives a uniform list cap of **1,800,019** in characteristic zero or above 20,000. The first designated field is safe through **318,901,321 errors**. On the second field a separate proof gives safety through **321,048,805 errors**. It bounds completely split fibers of a degree-two first integral by comparing square classes at its two branch values. [Uniform proof](half-list-cubic-primary.md#an-additional-resultant-gives-7031000-agreement) · [Second-prime proof](half-list-second-darboux.md)

At half rate, agreement on $88n/125$ sites leaves at most **1,800,018** words for every length and every injective grid in characteristic zero or above 20,000. Both designated half-rate codes are safe through **317,827,579 errors**. At quarter rate the second designated code is safe through **549,755,813 errors**. A quartic primary and a pole count prove the second bound. [Half-rate proof](half-list-cubic-primary.md) · [Quarter-rate proof](quarter-list-second-quartic-darboux.md)

On the 16-site half-rate subgroup in characteristic zero or above $2^{109}$, the exact worst list at five errors is **three**. On eligible fields of budget three in this characteristic range, MCA first fails at **three** errors and list decoding at **six**. The proof transfers the complete five-site support census using determinant norms. [Proof, census and witnesses](mu16-septic-list-large-characteristic.md)

Three sixteenth-rate instances with budget three have exact numerical answers for both challenges. On the 8,192-site subgroup of $\mathbb F_{8191^{10}}$ the MCA and list first failures are 3 and 5,378. On the length-64 subgroup of the 130-bit prime specified in the second proof they are 3 and 44. On the 16,384-site subgroup of the first field they are 3 and 10,754. [Length 16,384 proof](two-norm-cosets-list.md) · [Length 8,192 proof](norm-one-elliptic-list.md) · [Length 64 proof](cubic-list-padding.md)

The historical graph dictionary in §2.1 conflates two conjectures. For the generalized
Paley graph with connection set a multiplicative subgroup of size $n$, the eigenvalues
away from the constant mode are additive Gauss periods. On the length-128 domain where
both coding prizes hold, one of these periods has magnitude greater than 64, exceeding
even $2\sqrt{128}$. The exact Ramanujan ceiling for a connected $n$-regular graph
is $2\sqrt{n-1}$ on nontrivial eigenvalues. The prime-field bound of order
$\sqrt{n\log(p/n)}$ is a separate open upper bound. [Joint theorem](../../../ArkLib/Research/ProximityGap/Frontier/PrizeInstancePaleySpectrum.lean)

The classical Paley graph has the nonzero squares as its connection set. Its discrepancy
conjecture asks for cancellation in sums of the quadratic character over differences
between two arbitrary sets of size greater than $p^\epsilon$. In coding language, this
requires controlling shifts that put too many symbols of an affine Reed–Solomon word in
one common quadratic class. The ledger gives the exact reduction, the finite bounds on
the two production domains, and the remaining quantifiers.
[Coding and Paley results](PROGRESS.md#2026-11-21--from-the-coding-prizes-to-classical-paley-discrepancy) ·
[Kim–Yip–Yoo, Conjecture 2.12](https://arxiv.org/html/2309.09124v3#S2.SS4)

Issue #164 closed on 2026-10-08 when PR #217 merged. That PR characterizes when a greatest good radius exists, and explicitly leaves the production threshold open. [Issue #164](https://github.com/SlopDotCash/proximityprize/issues/164) · [PR #217](https://github.com/SlopDotCash/proximityprize/pull/217)

## Coordination snapshot — 2026-09-06

[Issue #164](https://github.com/SlopDotCash/proximityprize/issues/164) is the consolidated
research and independent production-completion tracker. Former trackers #1 and #4 were
closed administratively. **The production theorem remains unproved.** The completion
contract requires both the BGK and incidence inputs, resolution of the attained-maximum
versus supremum translation, matching threshold bounds, and independent exact-commit
validation. The dated snapshots below do not supersede that contract.

[Issue #2](https://github.com/SlopDotCash/proximityprize/issues/2) tracks the remaining
cleanup and library/research separation. Pushes and PRs must target
`SlopDotCash/proximityprize`; never submit to `Verified-zkEVM/ArkLib`.
The [disproof log](DISPROOF_LOG.md) preserves the detailed anti-repeat record.

- [Standalone snapshot, 2026-08-16](#standalone-snapshot-2026-08-16)
- [Campaign dossier through 2026-07-11](#campaign-dossier-through-2026-07-11)

## Source correction: the all-word supply has the exact binomial budget

`ProximityGap.Ownership.explainableCoreSupply_iff` identifies the uniform supply
condition with `n.choose (k+m+1) ≤ B` for every evaluation domain. The zero
codeword explains every core. The all-word list consumer therefore requires
`n ≤ A` when `k+m+1 ≤ n` and supplies a budget at least `n.choose (k+m+1)`.
At `m = 0` its count inequality can force at most one bad scalar. The
production proximity theorem and polynomial worst-case list-size bounds in
the production sub-Johnson regime remain open.

## Source correction: the binder-floor route remains conditional

The retained campaign §9 says the binder obstruction is gone “at every scale” and
“unconditionally.” That is not established by the current Lean closure interface.
[`floor_closes_by_tzSupplyFamily`](../../../ArkLib/Research/ProximityGap/Frontier/_FloorLinnikTZClosure.lean) explicitly
requires `FloorLocalizationUniform FloorBad` and a uniform `TZPrimeSupply` family.
The later [floor-successor bridge](../../../ArkLib/Research/ProximityGap/Frontier/_FloorSuccessorTZBridge.lean) also
retains the localization hypothesis and a named analytic input. These are theorem
arguments, not newly discharged facts.

The [finite obstruction-norm module](../../../ArkLib/Research/ProximityGap/Frontier/_FloorSuccessorNorm.lean) proves
prime-divisor identification for the constants `2312` and `602176`. Its own scope
statement leaves the resultant identities and the floor-bad-to-divisibility
connection outside that Lean proof. Those finite arithmetic lemmas therefore do
not establish the uniform floor localization theorem.

This correction follows the checked-in theorem signatures and scope statements;
it is not a new compilation or an independent verification of the cited analytic
literature. The historical text below is retained for provenance. Neither its
old wording nor the conditional floor route closes the production threshold.

## Source correction: deployment measurements are not certified root bounds

The retained deployment paragraph describes an “exact-integer period-matrix
certificate.” The [underlying deployment note](../../kb/deltastar-466-deployment-certificates.md)
distinguishes exact integer matrix/trace checks from eigenvalues obtained by
floating-point eigensolvers and high-precision Rayleigh refinement. Its §6
explicitly leaves interval root isolation unfinished. The recorded procedure
therefore does not establish certified intervals or a guaranteed number of
correct digits for the spectral maximum.

The same note records a roughly 60.3 discrepancy between a floating third moment
and its integer reference despite a tiny second-moment residual. A small Parseval
residual alone is not an error bound for every period or the maximum. Its §6 also
places these deployment fields outside the production thin regime, so their
normalized values do not by themselves establish the production estimate.

This is a correction to the strength of the documented evidence, based on the
note's own method and caveats. The original computation has not been rerun here;
the retained checkpoint arrays have not been independently certified.

## Standalone snapshot 2026-08-16

<!-- BEGIN retained v4 dossier -->
# Delta Star dossier v4 — standalone state and post-v3 evidence

**Snapshot:** `SlopDotCash/proximityprize` `main` at `b72890393a68745ecc43f6b39470509b630c7192`
(2026-08-16 audit).

This is the current entry point for the standalone repository. It does not replace the detailed
mathematical and no-go record in
[`deltastar-DOSSIER-v3-2026-07-01.md`](DOSSIER.md#campaign-dossier-through-2026-07-11); v3 remains the full
campaign dossier through its 2026-07-11 §45 addendum. This document records the repository
migration, reconciles the current ledgers, and classifies the verified results that landed after
the v3 session-final snapshot.

**Coordination update (2026-09-05):** [#164](https://github.com/SlopDotCash/proximityprize/issues/164)
consolidates the former #1 research tracker and #4 completion gate. Their closure is administrative;
the production theorem remains open. The sections below retain the dated mathematical snapshot.
The merged #27 audit requires both the BGK sup-bound and an above-Johnson incidence input, and
records the attained-maximum versus supremum formulation mismatch. Follow #164 for the full
current completion contract; a bare BGK bound alone does not discharge it.

## 1. Current verdict

The production δ* conjecture is **OPEN / ON-BGK**.

The repository contains exact finite-instance pins, unconditional lower and upper components,
conditional production brackets, equivalent reductions, reproducible counterexamples, and a
large machine-checked no-go map. None of those artifacts alone proves the sponsor-equivalent
production statement. Issue
[#4](https://github.com/SlopDotCash/proximityprize/issues/4) remains blocked on the mathematical CORE
tracked by issue [#1](https://github.com/SlopDotCash/proximityprize/issues/1).

The exact production-completion gate remains:

1. state the sponsor-equivalent production parameters and quantifiers;
2. assemble both threshold inequalities through the canonical ledger;
3. discharge every production-facing hypothesis without `sorry`, `admit`, a new axiom, or
   hypothesis laundering;
4. audit `#print axioms`, the imported assumptions, and the parameter translation independently;
5. run the focused Proximity Gap checks, locked module build, and repository validation.

A toy instance, a bracket, an equivalent open `Prop`, or a conditional theorem is not closure.

## 2. Canonical repository and control plane

- Repository: [`SlopDotCash/proximityprize`](https://github.com/SlopDotCash/proximityprize).
- Integration branch: `main`; feature work uses focused branches.
- Mathematical CORE and campaign tracker:
  [#1](https://github.com/SlopDotCash/proximityprize/issues/1).
- Cleanup and upstream-carveout ledger:
  [#2](https://github.com/SlopDotCash/proximityprize/issues/2).
- Documentation and residual-census maintenance:
  [#3](https://github.com/SlopDotCash/proximityprize/issues/3).
- Production assembly and independent audit gate:
  [#4](https://github.com/SlopDotCash/proximityprize/issues/4).

The historical `lalalune/ArkLib` issues #466/#499/#505–#509, its
`research/proximity-prize` branch, and the former project board remain provenance only. They are
not current routing instructions.

## 3. Live mathematical surfaces

### 3.1 CORE Paley/BGK face

The binding analytic target remains square-root-scale cancellation for the adversarial smooth
multiplicative subgroup, equivalently the deep DC-subtracted-energy/orbit-class mass profile.
Two important no-go results carried forward from v3 are:

- `_G70DudleyFlatChainingLowerBound.lean`: flat-Dudley chaining already contains the desired
  pointwise control and cannot manufacture it from a weaker metric certificate.
- `_G73ShkredovMultiShiftExponentFloor.lean`: every finite Shkredov–Vyugin multi-shift choice
  stays strictly above exponent `1/2` at prize shape.

These are axiom-clean closures of proposed routes, not a proof of the missing cancellation bound.
The positive certificate still has to control a signed/correlated cross-arc, an orbit-class mass
profile, or an equivalent weighted single-embedding functional at the required scale.

### 3.2 Rate-`1/2` strip face

The conditional strip assembly exposes three production-facing open surfaces:

| face | current open content | status |
|---|---|---|
| F1 | Hilbert–Burch near-balance `ι ≤ 1`; parity-corrected gap is `≤ 2` for even total degree and `{1,3}` for odd total degree | OPEN / BGK-equivalent |
| F2 | `StripSyzygyControlledCeiling` on the dependent-stack range; the independent regime is capped at five | OPEN |
| F3 | union-rank realization `hrank` for the witness-support family | OPEN; overlap chaining is refuted |

The earlier parity-free generator-gap target `δ₂−δ₁ ≤ 1` is false. Consumers use `ι ≤ 1`, so
the parity correction changes the public description without silently changing a landed theorem.

## 4. Verified additions after the v3 session-final snapshot

The entries below are classified by what the checked artifact actually establishes. Migration and
Lean-4.30 repair commits preserve or restore existing results and are not counted as new
mathematical closures. The grouped ledger is the routing layer; theorem-by-theorem details remain
in [`docs/research/proximity-gap/DISPROOF_LOG.md`](DISPROOF_LOG.md), the frontier module docstrings, and the exact probes
under `scripts/probes/`.

### 4.1 Post-v3 grouped ledger

The v3 dossier's session-final snapshot was written on 2026-07-11 before the later G205+ and F1
arcs. The following table prevents those landed results from disappearing between that historical
snapshot and the standalone repository. A range denotes a related sequence, not a claim that every
integer in the range names a file.

| arc | machine-checked or reproducible outcome | honest classification and remaining wall |
|---|---|---|
| G205–G215 | Exact integer countermodels realize all late-Newton sign quadrants; collision-free weighted support does not control alignment; the partition engine, dyadic class-count cap, and sharp depth-two wall floor are proved. | Exact no-gos plus an unconditional lower floor. They do not give the signed upper/cancellation estimate. |
| G217–G250 | Mellin-phase, physical-space diagonal, near-definiteness, quotient-Jacobi fanout, bounded-mass eigenfamily, carrier-normalization, and Cartesian row-selection shortcuts are audited; the carrier-correct Parseval layer is discharged; a degree-two Krylov countermodel and sponsor discrepancy calibration are reproducible. | Exact reductions and route closures. The correlated signed row remains uncontrolled. |
| G252–G291 | Phase-histogram, balanced-move, conjugation, multiplier-sign, positivity, gauge/origin, joint-rank, DC-coordinate, single-Plancherel, termwise-Weil, carry-localization, bounded-conductor, and canonical-feature separators are refuted or sharply delimited. The sponsor covariance is isolated as a real signed inner product with a positive-Radon obstruction. | A broad no-go map; none of the refutations proves the required covariance inequality. |
| G295–G309 | The rank palindrome `A_r = A_(n+1-r)` and its reduced census are proved; the production rank lies inside the window; depth-one energy, sign oscillation, dilation transport, bounded-conductor, and odd-cubic transfer routes are calibrated or closed as shortcuts. | Structural identities and no-gos. The in-window sign genuinely oscillates, so no monotone/single-band certificate results. |
| G310–G318 | Exact-stdlib finite audits reach a prize-scale Proth prime for the dimension-two ceiling and below-ceiling pin; companion scale, carry, dilation, all-rank, antipodal-model, depth-three-floor, and rank-five/six guard checks record their precise finite scope. | Computational evidence plus small closed arithmetic pins. No field-uniform or production theorem is inferred from the probes. |
| G320–G326/G329 | G320 reproduces and extends the degree-two Krylov countermodel; G321 gives a second exact rank-palindrome witness; G322/G325 extend the `I_max` value pin through `m=50`; G326/G329 prove the finite and then universal tight decoupling chain; G324 records the naive depth-four floor `8m-7` with its extension hypothesis explicitly unproved. | Reproducibility improvements, exact algebraic extensions, and one hypothesis-scoped numerical floor. They sharpen p-independence/over-budget structure, not CORE. |
| G328/G330 | G328 gives the exact `p=17` spectrum collision; G330 proves injectivity and the 40-value image for every other prime `p = 1 mod 8`. | Exact spectrum-boundary classification. The full MCA census remains executable per-prime evidence. |
| BGK `C12` alignment audit | The favourable collision is reduced to the centered correlation of the actual shifted-intersection and adjacent-rank rows; cyclotomic half caps, separate spectral magnitudes, dilation-orbit compression, and canonical local support floors are all made exact. Countermodels show the marginal data do not fix the needed sign. | Exact reduction and no-go package. The missing input is joint arithmetic alignment of the two actual rows. |
| G139 `Phi` contract audit | The Sidon/accident bridge, injectivity/equivalence layers, arithmetic contract, and exact witness verifier make the proposed certificate reproducible at the stated fields. | A checked interface and finite witness audit, not a universal production certificate. |
| F1 middle-band arc | The numeric polytope exclusion is refuted by an infinite family; the region-syzygy interface separates numeric, region/syzygy, and genuine-stack realizability; SYZ70/SYZ71 locate and occupy the first algebraic/on-domain middle slot. | Refutation and narrowing. The over-budget genuine-stack lift and near-balance theorem remain open. |
| all-depth cyclic floor | The depth-three cyclic energy floor is lifted through every common-tail depth, with strict improvement over the swap floor on nontrivial support. | Unconditional lower-bound component, not the required upper/cancellation bound. |

This grouping records all post-v3 research families visible on canonical `main` at the snapshot;
the detailed ledgers remain authoritative for individual theorem names, hypotheses, probe-only
claims, and axiom reads.

### 4.2 SYZ70/SYZ71 — first middle slot and on-domain occupation

Landed by [PR #5](https://github.com/SlopDotCash/proximityprize/pull/5), merge
`73c2e17ddb63c374bb62c08297075a9b1aed9a5f`.

**Lean theorems:**

- `_SYZ70FirstOpenMiddleSlot.lean` proves that a balanced middle band first becomes
  arithmetically possible at degree profile `(6,6,6)`, where the singleton product degree is `7`,
  gap is `4`, imbalance is `2`, and the convention bridge gives cofactor degree `1`.
- `_SYZ71LinearMiddleSlot.lean` proves the linear-cofactor interface, the band-realizable
  `(n,k,t)=(20,10,2)` home, and the associated degree and budget facts.

**Computational evidence:**

- `probe_syz71_linear_middle_slot.py` and `probe_syz71_verify_f41.py` exhibit and verify an
  on-domain `F_41`, `μ_20` occupant. `_SYZ72F41MiddleSlotCertificate.lean` now kernel-checks that
  exact support partition and its minimum syzygy product-degree `7` as
  `SYZ72.zmod41_regionSyzygyRealizable`. The support sets partition the actual twenty powers of
  `2` in `F_41`; the proof checks the vanishing polynomials, a degree-seven syzygy, and the absence
  of any nonzero constant syzygy.

**SYZ72 addendum (2026-10-30).** The PR #5 rank test also accepts floor-attained constant-syzygy
triples. The strengthened test confirms the recorded `F_41` witness. A reproducible sweep of
sampled support pairs at 15 selected primes found witnesses at `p = 41, 61, 101` and found none
at the other 12 sampled primes. The probe separately certifies a witness at `p = 181` that the
sample missed. The production question remains open. See `DISPROOF_LOG.md`
`[SYZ72-middle-band-sampled-search]`.

**Stack-lift audit (2026-11-15).** The certified `F_41` and `F_181` region witnesses were also fed
to the SYZ52 exact per-scalar MCA classifier over 1,500 randomly sampled RS stacks each. The
observed maxima were 7/19 and 4/19, respectively; neither sample found an over-budget stack. This
is not an exhaustive lift test. The same replay corrected the historical `n=16`, `F_17` sampled
count from 18 to 17 (the field has only 17 finite scalars); 17 still exceeds the `n−1=15` budget.
The F1 genuine-stack lift remains open. See `DISPROOF_LOG.md`
`[SYZ72-middle-slot-stack-lift-audit]` and the reproducible probe
`scripts/probes/probe_syz72_middle_slot_stack_lift.py`.

**Consequence:** the first middle slot is not empty at the algebraic/domain-counting level. This
refutes an emptiness route and narrows F1 to the over-budget-stack lift. It does **not** discharge
`UniformSylvesterInjective`, `ι ≤ 1`, or production δ*.

The Lean certificate is for the region/syzygy layer only. As `F1RegionSyzygyInterface` specifies,
it does not produce codeword witnesses or an over-budget MCA stack, so the SYZ42/SYZ28 lift gate
and the production near-balance theorem remain open. Reproduce the formal check with
`scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_SYZ72F41MiddleSlotCertificate.lean`.

### 4.3 All-depth cyclic energy floor

Landed by [PR #7](https://github.com/SlopDotCash/proximityprize/pull/7), merge
`24060188e843d66dc93cfaa87be2ee41686d7c4e`.

`REnergyCyclicFloorAllDepth.lean` proves

```text
3 * |G|^(m+3) - 2 * |G|^(m+1) ≤ rEnergy G (m+3)
```

for every common-tail length `m`, by iterating the exact characteristic-`p` recursion from the
depth-three cyclic floor. It also proves strict improvement over the adjacent-swap floor for
nontrivial support. This is an unconditional reusable **lower** bound. It is not an upper energy
bound, characteristic transfer, capacity result, or CORE closure.
It is also not the strongest known lower bound: the cyclic floors are weaker than the
permutation-matching floor `rEnergy_ge_perm` (`|G|.descFactorial r * r! ≤ rEnergy G r`,
`_LowerBoundPermMatchingFloor.lean`) except for `|G| ≤ 5` at depth three and `|G| ≤ 4` at
depth four.

### 4.4 G330 order-eight spectrum boundary

Landed in standalone `main` by the port of ArkLib PR #541, merge
`7415bf4abcde33e756c1193f4b388e2b61fac8a1`.

`_G330SpectrumExactBoundary.lean` proves that for every prime `p ≡ 1 (mod 8)`, `p ≠ 17`, the
order-eight weight-{1,3} signed spectrum map is injective and its image has exactly `40` values.
Together with the explicit G328 collision, the spectrum-collision exceptional prime is exactly
`17`; the former tested-range cutoff is removed.

The full MCA bad-scalar census and the below-ceiling maximum remain per-prime executable evidence.
G330 is an exact spectrum boundary, not a field-uniform MCA or production δ* theorem.

### 4.5 Standalone migration and repair commits

Commit `8f68adbe652f54641269f8c4ae118f9cf88cb757` establishes the standalone repository and its
Lean-4.30 build surface. Subsequent repair, import, index, and generated-ledger commits restore the
campaign corpus on `main`. They are build and provenance facts; they do not upgrade conditional
mathematical claims to unconditional ones.

## 5. Residual census versus production completion

`scripts/residual_census.py` is a syntactic inventory of `ArkLib/**/*.lean` and `ProximityPrize/**/*.lean` only: it counts strict
`def ...Residual ... : Prop` declarations and triages their providers from source text, without
elaborating Lean. Residuals under `Research/` (including migrated campaign residuals) and named
`Prop`/structure hypotheses are outside its scope, and its `discharged` label marks a candidate
provider to review, not a verified proof. The current classification is the generated summary in
[`docs/wiki/residual-census.md`](../../wiki/residual-census.md) and
`scripts/residual_census.json`; quote totals from there, together with that scope.

Dated snapshots of the same inventory, retained as campaign addenda on the wiki page:

- 2026-07-11 (SYZ54): 108 strict declarations (62 open, 45 discharged, one refuted) and 76
  residual-like near misses;
- 2026-08-16 (`b72890393`): 117 strict declarations (69 open, 47 discharged, one refuted) and 79
  residual-like near misses.

Neither snapshot is the current total. The 2026-10-28 repository review found that the
classifier then in use labelled some conditional or instance-specific providers `discharged`
(equivalence lemmas, section and instance hypotheses, fixed-parameter instances). The hardened
classifier adds an `instance-only` status, so totals from before and after that change are not
comparable.

The strict census is not the production completion ledger. In particular,
`UniformSylvesterInjective`, `StripSyzygyControlledCeiling`, and `hrank` are theorem-facing named
Props or structure fields outside the strict `*Residual : Prop` pattern. A stable or falling
strict count therefore cannot by itself certify δ* closure.

## 6. Honesty classification

Use these categories in issues, PRs, and future dossier updates:

- **Exact pin:** both required inequalities or an exact finite classification are proved for the
  stated parameters.
- **Unconditional component:** a theorem with no new campaign assumption, but not the end-to-end
  target.
- **Conditional reduction/bracket:** a useful theorem whose named hypotheses remain open.
- **Computational evidence:** reproducible finite computation that is not a universal Lean theorem.
- **Refutation/no-go:** a theorem or reproducible witness that closes an attempted route.
- **Open residual:** a precisely stated missing input; naming it does not discharge it.

The v4 ledger includes unconditional components, exact reductions and finite classifications,
reproducible computational evidence, and a large family of refutations/no-gos. The production
conjecture remains open.

## 7. Reproduction and maintenance

Use the repository wrappers; never run a bare concurrent Lake build.

```bash
scripts/pg-warm.sh
scripts/pg-iterate.sh <changed-proximity-file>
./scripts/lake-locked.sh build <module>
python3 scripts/residual_census.py --wiki-out docs/wiki/residual-census.md
./scripts/validate.sh --docs
```

Residual regeneration preserves blockquotes whose first line begins with `Campaign addendum`.
Keep every addendum explicitly dated and worded as a snapshot, never as "the current totals":
the generated summary is the only current figure, and it must agree with
`scripts/residual_census.json` before publication.

## 8. Next work

1. For F1, address the over-budget-stack lift/near-balance surface without reusing the refuted
   empty-middle or uncorrected parity target.
2. For F2, control the syzygy-carrying dependent bulk rather than the already capped independent
   regime.
3. For F3, seek a span certificate that does not rely on the refuted overlap-chaining route.
4. For the analytic CORE, supply the missing square-root-scale signed/orbit-class certificate.
5. Attempt the production-completion gate in issue #164 only after one of those routes produces an unconditional production input.

<!-- END retained v4 dossier -->

## Campaign dossier through 2026-07-11

<!-- BEGIN retained v3 dossier -->
# Prove δ\* — the complete research dossier (v3)

> **🔁 This dossier supersedes v2 (issue #464, 179 comments) and #444 (1,190 comments).**
> Canonical in-tree copy: `docs/kb/deltastar-DOSSIER-v3-2026-07-01.md`. The Lean-side single-file
> workspace is [`ArkLib/Research/ProximityGap/LegacyWorkbench.lean`](../../../ArkLib/Research/ProximityGap/LegacyWorkbench.lean).
> Consolidated 2026-07-01 from: proximityprize.org + ABF26 (ePrint 2026/680); the FULL #464 thread
> (dossier v2 + all 179 comments, independently re-digested); the #444 record; the in-tree substrate
> (~1,611 `Frontier/` files, 59-entry `docs/research/proximity-gap/DISPROOF_LOG.md`, ~150 `deltastar-464-*` KB notes); and the
> recovered unpushed #444 workstation branch (see §12 — the "phantom bricks" are resolved).
>
> **Mission.** Pin **δ\*** — the mutual-correlated-agreement (= list-decoding) threshold — for
> *explicit* smooth-domain Reed–Solomon codes in the **window interior `(1−√ρ, 1−ρ−Θ(1/log n))`**,
> worst-case, with a *closed* proof (reducing only to known-proven mathematics). This resolves
> **both** grand challenges (Grand-MCA and Grand-LD — one threshold).
>
> **Honesty contract (non-negotiable).** Be **bold in exploration, strict in proof-claims**. A claim
> is "proven" only with an axiom-clean Lean declaration (`#print axioms ⊆ {propext, Classical.choice,
> Quot.sound}`, 0 `sorryAx`); everything else is a `conjecture` / probe / KB note. Refutations with
> machine countermodels are *wins*. Never fabricate closure. The open core is a recognized open
> problem in analytic number theory; carrying it as a named `Prop` is modularity, not incompleteness.

> **2026-07-10 rate-quarter correction.**  The exact first-prime prize instance is not confined
> to the above-Johnson window asserted by the July 1 snapshot.  The axiom-clean modules
> `_P1RateQuarterScaleConstruction.lean`, `_P1RateQuarterScaleBadCount.lean`, and
> `_P1RateQuarterScaleFinalConsumer.lean` construct `N+2` literal bad scalars and prove
> `mcaDeltaStar <= 23/48-2/(3N) < 1/2` for `N=2^30`, rate `1/4`, and error `2^-128`.
> `_P1RateQuarterOperationalBracket.lean` applies the full unique-decoding MCA bound at the
> exact rate-quarter radius `3/8`, proving the unconditional two-sided interval
> `3/8 <= mcaDeltaStar <= 23/48-2/(3N)` on that same concrete code and error target.
> Threshold-level reindexing transports the lower bound to the literal `evalCode` surface, and
> the degree-saturated common-factor construction proves there
> `mcaDeltaStar <= 43/96+1/(3N) < 1/2`.  Thus the unconditional literal-code bracket is
> `3/8 <= mcaDeltaStar <= 43/96+1/(3N) < 1/2`.  The endpoints do not match.  Exact equality at
> the upper endpoint is proved only under either `PredecessorStructuredFloorResidual
> canonicalDomain` or the guarded `CanonicalLargeBadFourPencilExtraction`; both are equivalent
> to the same uniform predecessor count, and neither is discharged.  Closing this interval and
> the separate asymptotic BGK wall remain open.  The predecessor residual is now localized further:
> any over-budget stack is quotient-rank two and every nonzero projective row combination is near
> the code (`_P1RateQuarterProjectiveStructuredSplit.lean`).  In every invertible row chart, the
> translated direction either has support above `55,920,000` or its zero-direction unsafety
> yields a threshold-size joint agreement transported back to the original rows; the safe branch
> pays at most `1,013,444,618+1<N` including the omitted projective slot
> (`_P1RateQuarterProjectiveExtremeZeroSplit.lean`).  For that fixed joint witness, ordinary
> exact-diagonal Johnson bounds the threshold joint-pair list by `5`, and every MCA event must
> escape the witness set.  Since `2(N-T)<N<3(N-T)`, an over-budget selection forces three scalars
> to share one fresh coordinate.  Bare MCA clauses do not make this charge injective: an explicit
> arbitrary set code over `F_3` refutes that inference.  Moreover a kernel-checked `RS[8,2]`
> example over `F_11` has three distinct bad scalars sharing a genuinely fresh coordinate at rate
> `1/4`, so even a generic-RS or rate-only triple exclusion is false.  The proposed P1-only
> `SharedFreshTripleFree` residual is now **REFUTED** as well.  On every injective literal-P1
> domain, a root-product construction gives a threshold joint set and a fixed fresh coordinate
> carrying `N-T+1=480,946,859` distinct bad scalars
> (`_P1RateQuarterSharedFreshTripleRefuted.lean`).  Its earlier bad-family consumer is logically
> valid but has a false premise.  The correct collinear replacement is global: a family whose
> decoded witnesses all lie on one fixed codeword pencil charges injectively to nonjoint mismatch
> coordinates, hence has size at most `N`
> (`_P1RateQuarterCollinearMismatchCharge.lean`).  The predecessor target therefore returns to
> genuinely non-collinear/simultaneous structure.  Conversely, the raw
> interleaved-collapse route is formally blocked because its arithmetic requires a uniform list cap
> `L<=1`, refuted at the zero stack.  Exact optimization of the improved BCHKS25 Equation (13)
> still permits `11,510,231,640,867`, between `10,719N` and `10,720N`, so its GS/Hensel route
> cannot fire from `N+1`.  Abstract pair/core/source-line constraints admit `N+1` events
> even at literal P1 parameters; the missing information is simultaneous divided-difference /
> Vandermonde interpolation rank across all witness supports.  The operator, global-pencil kernel,
> two-anchor gauge, and conditional jointness consumer are now axiom-clean.  The initially named
> universal `AnchoredKernelRigid` input is **REFUTED**: because it ranged over unrestricted
> polynomials, a domain-vanishing polynomial in any non-anchor component is a nonzero gauged-kernel
> element.  `_SupportDividedDifferenceUnrestrictedKernelRefuted.lean` proves this axiom-clean and
> replaces it by `DegreeAnchoredKernelRigid`, restricted to the actual decoded degree `<K`; the
> corrected residual still implies joint RS agreement.  Coefficient reconstruction and the exact
> gauged concrete matrix now connect concrete injectivity, and then a symbolic maximal-minor
> Vandermonde certificate, directly to this residual
> (`_SupportDividedDifferenceMaximalMinorBridge.lean`).  The exact P1 symbolic specialization and
> Bezout certificate remain open.  A first unconditional bootstrap theorem
> now discharges it whenever one anchor pair is jointly incident with every label on at least `K`
> coordinates: the divided-difference row forces `K` roots, hence the corresponding degree-`<K`
> polynomial is zero.  The iterative form is also axiom-clean: a rank ordering in which each new
> label has two lower-rank parents and a `K`-coordinate triple support forces full rigidity.  It
> does not fire on the existing `N=64` abstract countermodel, whose triple intersections are all
> `<K`, even though its complete divided-difference matrix has full rank for consecutive labels
> and for 15 additional random distinct-label trials over three smooth fields.  Thus the remaining
> A six-label subsystem is stronger still: fixing four labels to `0,1,2,3` over `F_193`, all
> `35,532` ordered distinct choices of the final two labels have full gauged rank `64`.  Three
> adjacent maximal minors sharing 63 rows certify this with common-zero counts `189 -> 1 -> 0`.
> Thus the
> remaining target is a distributed block-Vandermonde/GM-MDS rank theorem, plausibly with a
> collision-only determinant factorization, not triple-core bootstrap alone.  The Hall side now
> has a scalable axiom-clean localization: local codimension-two truncation loses at most `2` per
> coordinate, so every label subset `U` has projected budget at least `|U|*T-2N`.  Charging that
> loss against the complement labels' own incidences sharpens it to `|U|*T-2(N-T)` whenever two
> complement labels remain.  Since `3*(T-K)>2(N-T)`, **all subsets of size at least three are
> automatically Hall-safe** in an over-budget family.  Only singleton and pair subsets can
> obstruct the rank theorem.  Singleton failure is itself sparse: it forces more than `T-K`
> incidences on coordinates of total family multiplicity at most two.  Weighting low mass against
> the family's total incidence sharpens the census to **at most two singleton-Hall-bad labels**
> when exactly `N+1` labels are selected; the two gauge anchors can therefore be chosen to cover
> all singleton exceptions.  See
> Pair deficiency has an exact companion identity: pair budget plus the exact-multiplicity-three
> co-occurrence count equals the sum of the two singleton budgets.  Thus every remaining pair
> obstruction is carried entirely by coordinates containing those two labels and exactly one
> third label, and its exact-three count must strictly exceed the sum of both singleton surpluses
> above `K`.  Four vertex-disjoint singleton-safe pair obstructions are now ruled out end-to-end:
> their exact-three sets are proved disjoint and the eight-endpoint low-mass ledger exceeds `N`.
> Hence the pair-obstruction graph has matching number at most three.  The greedy
> maximal-matching argument and its concrete P1 instantiation are now formalized: there is a
> label set of cardinality at most six outside which every distinct singleton-safe pair has full
> `2K` projected budget.  See
> `deltastar-466-rate-quarter-thickened-isolated-upper-2026-07-10.md` and
> `deltastar-466-rate-quarter-common-factor-amplifier-2026-07-10.md`, plus
> `deltastar-466-rate-quarter-abstract-incidence-rank-barrier-2026-07-10.md`.

---

## 0. TL;DR — where the prize stands (2026-07-01)

1. **The prize is ONE inequality, now with an exact-rational target form.** Both grand challenges,
   all ~20 analytic faces, and every proven reduction funnel to:
   > **(CORE)** `M(μ_n) := max_{b ≢ 0 (mod p)} |Σ_{x∈μ_n} e_p(b·x)| ≤ C·√(n·log(p/n))`, `C = O(1)`
   > (conjecturally `C = √2`), for the dyadic subgroup `μ_n ⊂ F_p^×`, `n = 2^μ ≈ 2^30`, at the
   > Burgess barrier `p ≈ n^β`, `β ≈ 4`, uniformly to moment depth `r ≈ ln q ≈ 83–89`.

   New in #464: the **master-gap identity** pins `δ* = (1−ρ) − m*/n` — an exact rational with
   denominator `n`, where `m*` is the minimal degree-excess of a bad far line, bracketed
   `m* ∈ [m_floor, m_KKH26]` with the ceiling `m_KKH26 = Θ(n/log n)` **proven**
   (`kkh26_mcaDeltaStar_le_of_TZ`). Pinning δ\* ≡ computing the integer `m*` ≡ the wall.

2. **The wall is two-sided, necessary, and now exhaustively mapped.** The machine-checked two-sidedness
   is `ε_mca(C,δ) ≤ E/q ⟺ WorstCaseIncidenceBounded C δ E` (round 14, `_TwoSidedCapstone.lean`, both
   directions axiom-clean). [⚠️ **Corrected 2026-07-04, round 14:** the older phrasing `ERM-at-r ⟺
   M ≤ √((2r+1)n)`, "floor and ceiling are the same object", is *prose* — only the forward direction
   `ERM ⟹ bound` is formalized (`gaussianEnergyBound_of_ERM`), and raw ERM/`GaussianEnergyBound` is
   itself DC-crossover-refuted (§2.3); the sup-norm `M` is a *strictly lossy* projection of the moment
   tower `WallHolds` (`_R14SupNormWeakerThanWall.lean`), so `M` and the Wick tower are **not** the same
   object. Use the DC-subtracted `WallHolds`, and the outer iff above, as the machine-checked forms.]
   Every second-order / energy / spectral / LP method
   provably caps at Johnson / √p (the Meta-Theorem); no fifth structural door exists (the
   Tetrachotomy); the #464 campaign additionally closed the **entire door-(iv) gap-combinatorial
   face**, all **graph-relation reformulations**, **six non-period angles**, **three
   √-cancellation-breaking templates**, and **five beat-SOTA exponent mechanisms** (0 survivors,
   double-refereed). Twelve independent technologies re-derive `M(μ_n)` at their quantitative step:
   **plain-RS δ\* in the window IS the Paley/BGK object, provably**.

3. **The char-0 half is fully closed; the fixed-depth char-p side is closed too.** `E_r ≤ (2r−1)‼·n^r`
   is proven for all r in char 0 (Lam–Leung; Bessel; exact ladder E₂…E₃₃). New in #464: **every
   fixed-r face closes unconditionally off-BGK** (no finite-r cutoff — canonical width-four/resultant
   ladder discharged concretely at n = 16…32768). The entire residual is the **joint limit**
   `r ≈ ln q`, `n = 2^30`: the char-p wraparound transfer at logarithmic depth.

4. **The off-BGK floor route is RESOLVED — as obstruction-removal, not a bypass.** Floor-bad(16) =
   {17} and floor-bad(32) = {97} (exact validated scanners); the Thorner–Zaman sub-quartic
   least-prime exponent **12/5 is CONFIRMED unconditional** for dyadic moduli (2026-06-27, from the
   verbatim TZ paper: Siegel zero eliminated since the squarefree part d = 2 is fixed) — so the
   binder-family obstruction is removed **unconditionally** at every prize scale. But the meta-verdict
   stands: **δ\*-pin ⟹ floor-good, never conversely** — floor-goodness is necessary-not-sufficient;
   the window-interior δ\* remains gated on the wall.

5. **A genuinely new production interface exists: the line-list counting stack** (on main, verified:
   `LineListReduction` → zero-agreement strata → coordinate fibers → MDS uniqueness for `#S ≥ k` →
   singleton-defect → support-ratio covers), which discharges everything except **low-profile
   (`t < k`) fibers on large-zero-safe lines** — with exact failure scanners at every layer; the raw
   envelopes are all formally refuted. ✅ **UPDATE 2026-07-01: its prize-facing weld is RE-LANDED
   and referee-verified** (`LineListMCAWeld.lean`, `mcaDeltaStar_ge_of_farLineListBudgeted`, now
   with a proven coset dichotomy localizing the near branch to large-zero directions — see §12);
   the open production obligations are the far-line list budget `Λ ≤ L ≲ ρ·n` and the
   large-zero-direction budget (`hlow`).

6. **The evidence stays mildly favorable to the floor being TRUE** (δ\* strictly inside the window):
   `C ∈ [1.07, 1.49]` hugging √2 across eight octaves with no upward drift (~900 primes, to n=1024);
   the {log|η_b|} field is measured independent-Gaussian (NOT log-correlated — FHK killed by
   experiment); the GPU worst-case list is bounded deep in the interior. And it is **proven that
   numerics cannot decide it** (the deciding regimes are compute-infeasible).

7. **What survives as attack surface** (§6): the **windowed SumsetExtremal** crux; the **line-list
   low-profile obligations** (mixed-profile fits / second-witness multiplicity /
   `CandidateListExactSuccessor`); the **Hankel-positivity / Lax-pair spectral-shift** seam on the
   Jacobi turnover (the one non-magnitude door left ajar); the **uniform-in-μ floor-bad
   characterization**; ~~the di Benedetto effective-1/2 push~~ (**CLOSED 2026-07-01** —
   quantified-dead, double-refereed; the whole exponent-pushing axis is δ*-irrelevant by
   `deltaStar_determination_all_or_nothing`, see §6 item 5); plus a short
   list of unrun probes and bankable off-core wins (folded-RS pin, Binius domain dissolution,
   deployment-prime certificates).

8. **Bottom line: the prize is OPEN and ON-BGK.** The campaign's cumulative achievement is a
   complete, machine-checked cartography: a two-sided reduction to one open inequality, route
   elimination *as theorems*, a production-grade counting interface wired to the prize object, and an
   honest record (including recovering and resolving its own phantom-brick flags, §12).

---

## 1. The problem — exact target, formal objects, governing law

### 1.1 The prize (proximityprize.org + ABF26)

The Ethereum Foundation offers **$1,000,000** for two "grand challenges" on the Reed–Solomon codes
underpinning FRI/STIR/WHIR. Both fix `C := RS[F, L, k]` with **smooth** (dyadic FFT subgroup)
evaluation domain `L`, **constant rate** `ρ = k/|L| ∈ {1/2, 1/4, 1/8, 1/16}`, `|F|` large, and target
error `ε* = 2^−128`:

- **Challenge 1 (Grand MCA).** Determine the largest `δ*` with `ε_mca(C, δ*) ≤ ε*`.
- **Challenge 2 (Grand LD).** Determine the largest `δ*` with `|Λ(C^{≡m}, δ*)| ≤ ε*·|F|`.

The two thresholds coincide on the relevant window — **one δ\***.

### 1.2 The formal objects (in-tree, machine-checked)

- **`mcaEvent`** (ABF26 Def 4.3, `Errors.lean:216`); **`epsMCA`** (`Errors.lean:231`):
  `ε_mca(C,δ) := ⨆_{u} Pr_{γ←$F}[mcaEvent C δ (u 0) (u 1) γ]` — a **sup over ALL word stacks**.
- **`mcaDeltaStar`** (`MCAThresholdLedger.lean:86`): `δ*(C,ε*) := sSup {δ ≤ 1 : ε_mca(C,δ) ≤ ε*}`,
  with proven brackets `le_mcaDeltaStar_of_good` / `mcaDeltaStar_le_of_bad`.
- **Degeneracy guards (machine countermodels):** `candidate_floor_is_exact_REFUTED`,
  `candidate_uptocapacity_REFUTED`. The non-degenerate target is `mcaConjecture` /
  `mcaConjectureBound` (`GrandChallenges.lean:650/623`) — **not** the radius-one `grandMCAChallenge`.
- **NEW (#464): the windowed-guard discipline.** The in-tree `SumsetExtremal` predicate as literally
  written (all δ, no field-size guard) is **FALSE** (`not_sumsetExtremal`, countermodel at
  `RS[F₁₇, μ₈, k=2]`, δ=1/8: a 2-spike pencil beats every monomial stack). Any extremality/dominance
  hypothesis must carry the explicit prize-window guard `δ ∈ (1−√ρ, 1−ρ−Θ(1/log n))`, `q` large
  (`SumsetExtremalityGuard.lean`). Below-window countermodels kill degenerate Props, not the prize.

### 1.3 The prize regime (the constants that make it hard)

- Domain: dyadic `μ_n`, `n = 2^μ ≈ 2^30`, a **proper** subgroup (`n ∣ q−1`), index
  `m = (q−1)/n = 2^128`; `q ≈ n·2^128` (equivalently `p ≈ n^β`, `β ≈ 4–5` on the analytic diagonal).
- `ε* = 2^−128` ⟹ **budget `q·ε* ≈ n`**. **THIN:** `n ≈ q^{1/4..1/5} ≪ √q`.
- Window `(1−√ρ, 1−ρ−Θ(1/log n))`: Johnson `1−√ρ` achievable (ACFY24/Hab25, vacuous AT Johnson);
  capacity `1−ρ` proven impossible (Crites–Stewart 2025/2046, Diamond–Gruen, Kambiré).
- ⚠️ Never validate on the full group `n = q−1` (the #400 trap); always proper subgroups, large
  primes, multiple primes; exclude correlated directions `X^{n/2} = ±1`.

### 1.4 The governing law and the master-gap identity

> `δ* = sup{δ : I(δ) ≤ q·ε*}`, `I(δ) = max_{u₀,u₁} #{γ : u₀+γu₁ is δ-close to RS[k]}`
> (`badScalars_eq_explainable` + `FarCosetExplosion.mcaEvent_iff_line_explainable`).

Extremal lines are monomial directions (dilation equivariance). **NEW (#464), the master-gap form:**

> **`δ*(C) = (1−ρ) − m*/n`** — exact rational, denominator `n`, `m*` = minimal degree-excess of a
> bad far line; `m* ∈ [m_floor, m_KKH26]`, ceiling `m_KKH26 = Θ(n/log n)` **proven**
> (`kkh26_mcaDeltaStar_le_of_TZ`); `m* = m_KKH26 ⟺ M(μ_n,p) ≤ M_KKH26` via
> `_EnergyRatioMonotoneReduction`. **Pinning δ\* ≡ computing the integer `m*` ≡ the wall.**

---

## 2. The single open core — one object, all faces

> **CORE.** `M(n,p) = max_{b≠0} |η_b| ≤ C·√(n·log(p/n))`, `η_b = Σ_{x∈μ_n} e_p(bx)`, at `p ≈ n^4`,
> `n = 2^30` — equivalently the DC-subtracted char-p energy `A_r ≤ K^r·(2r−1)‼·n^r` at `r ≈ ln q`.

### 2.1 The Paley-graph dictionary

Liu–Zhou (Thm 115/116) / Podestá–Videla: the `η_b` are exactly the non-principal eigenvalues of the
generalized Paley graph `Cay(F_q, μ_n)`; `M ≤ 2√n ⟺ Ramanujan` = the Paley Graph Conjecture
(Kim–Yip–Yoo Conj 2.12, open). `M` is totally real (`−1 ∈ μ_n`); Parseval floor `M ≥ ≈√n`
unconditional (`GaussPeriodParsevalFloor`). The prize graph is NOT strongly Ramanujan
(`M/(2√n) = 1.34…2.43`); the target is the order `√(n log m)`.

### 2.2 Master reduction chain (axiom-clean)

`Σ_b η_b^r = q·N₀(G,r)`; DC-subtracted Parseval `Σ_{b≠0}|η_b|^{2r} = q·E_r − n^{2r}`
(`DCSubtractedMoment.sum_nonzero_moment`); moment method at `r ≈ ln q` gives `M ≤ √(2e)·√(n ln q)`
*conditional on the Wick bound at that depth*.

### 2.3 ⚠️ MANDATORY FORM — DC-subtracted energy `A_r`

Raw `E_r ≤ (2r−1)‼·n^r` is **FALSE at the prize** (DC term `n^{2r}/q` dominates for `n ≥ 64, r ≥ 8`;
`DCEnergyEssential.not_gaussianEnergyBound_of_deep`). Only `A_r = E_r − n^{2r}/q ≤ Wick` is
non-vacuous (`DCEnergyCorrection.DCEnergyBound`). The honest target is `E_r ≤ K^r·(2r−1)‼·n^r`,
`K = O(1)`, uniformly to `r ≈ ln q` — NOT `W_r = 0` (false; onset `r₀ = 5`).

### 2.4 The four canonical equivalent forms (state the core to an analyst in any of these)

- **(A) Wick moments at log depth:** `A_r ≤ K^r(2r−1)‼·n^r` to `r ≈ ln p ≈ 89`. Char-0 analogue is a
  theorem for all r. Residual = char-p wraparound: do short (`≤ 2 ln p`-term) ±1-relations of
  `2^μ`-th roots of unity vanish mod p more often than the Wick rate?
- **(B) Effective worst-case vertical Sato–Tate:** make Katz equidistribution of `{η_b}` effective,
  worst-case, sup-norm at conductor `m = 2^128`. (Effective-Katz is PROVEN VACUOUS in the thin regime
  — `effectiveKatz_vacuous_in_thin_regime` — so this form needs genuinely new machinery.)
- **(C) Wraparound Variance Law (arithmetic CLT):** `W_r = A_r − E_r^∞` concentrates at its DC mean
  `n^{2r}/p` with √-fluctuations, uniformly to `r ≈ log p`.
- **(D) Early Jacobi turnover:** the recurrence coefficients `b_k` of the empirical spectral measure
  follow Hermite (`b_k² = nk`) up to a turnover `k*`; `M = 2·max_k b_k`; core ⟺ `k* = O(log p)`.
  (The Toda/isospectral route is proven gauge — `todaTurnover_not_determined_by_invariants` — but the
  Hankel-*positivity* seam is open, §6.)

**The sharpest #464 localization (the independence form):** the measured `{log|η_b|}` field on the
`m` cosets is independent-complex-Gaussian — NOT log-correlated (killed FHK by experiment: measured
log-autocovariance ≈ 0.008/−0.085/0.02 vs log-correlated prediction 0.88/0.75/0.62). The prize =
**certifying the independence**: a centered sub-Gaussian tail `P(|η_b| > tn) ≤ exp(−ct²n)` to depth
`r ≈ log p`, equivalently `E_r^+(μ_n) − n^{2r}/p ≤ C^r·r!·n^r` at logarithmic depth. The difficulty
is certification, not distribution shape.

### 2.5 The prize-facing faces (all propositionally linked, in-tree)

| Face | In-tree name | One line |
|---|---|---|
| Far-line incidence | `OpenCoreConditionalPin.WorstCaseIncidenceBounded` | floor ⟸ incidence bound |
| Orbit-count | `OrbitCountPinNecessity`, `unionGrowth_iff_orbitGrowth` | combinatorial conversion |
| Char-sum | `WorstCaseIncompleteSumBound` | `∀b≠0, ‖η_b‖² ≤ M` |
| Energy | `DCEnergyBound` | DC-subtracted Wick at depth r |
| Signed-deep | `CrossFormBridge.dcEnergyBound_iff_signedDeepCancellation` | sign ⟺ orbit-count rate |
| Line-list | `LineListReduction` stack; weld `mcaDeltaStar_ge_of_farLineListBudgeted` re-landed in `LineListMCAWeld.lean` | floor ⟸ `Λ ≤ L ≲ ρn` on far lines |
| **Field closure (NEW)** | `floorClosureBudgetedMaxAtField_univ_iff_floorGood_and_worstCaseIncidenceBounded` | all-stack closure ≡ floor-good ∧ WCI |
| Stack domination (NEW) | `StackMaximizerDomination` | bounded dominating stack ⟺ WCI |
| Target | `mcaConjecture` (`GrandChallenges.lean:650`) | the prize predicate |

**The L²→L∞ verdict stands:** every proven input is L²/aggregate; the offset-magnitude set equals
the global spectrum (`lineEta_image_eq_globalImage`), `#dev = q−1`; bounding the worst offset IS
bounding M. **Moment-exponent quantification:** the pure 2r-th-moment route yields exponent
`θ(r,β) = (β+r−1)/(2r) > 1/2` always; non-triviality (`r > β−1`) coincides with the DC crossover
(`r > β`) where char-p Wick is already refuted; the prize `θ = 1/2` is the unattained `r → ∞`
limit. **The moment route is the route to Paley.** (`MomentExponentThreshold.lean` is re-landed;
see §12.)

---

## 3. SOTA and the external literature — why the wall stands

Object: `M(n) = max_a |Σ_{x∈H} e_p(ax)|`, `H = μ_n`, `n = p^γ`, `γ = 1/4`. At the prize point the
only proven bound is BGK `n^{1−o(1)}` — off the `√n` target by a half-power.

| Result | Bound | Status at β=4 |
|---|---|---|
| Weil / RH-curves | `(n−1)√p` | vacuous (0-dimensional `μ_n`) |
| Heath-Brown–Konyagin (Stepanov) | needs `n ≫ p^{1/3}` | vacuous |
| Shkredov energy | needs `n ≫ p^{1/3}` | vacuous + √-lossy |
| di Benedetto et al. 2003.06165 | `n^{1−31/2880}·(p^{1/72})` | boundary-vacuous (saving→0 at `n ↓ p^{1/4}`) |
| **BGK** | **`n^{1−o(1)}`** | only survivor; `o(1)` ineffective (BKT+BSG, non-constructive) |
| Paley Graph Conjecture | `≈√n` | OPEN everywhere |

- **Why di Benedetto dies at β=4:** the trilinear `p^{1/4}` prefactor eats the `191/2880` saving to
  `31/2880`; worse than trivial for `β > 191/40 = 4.775`. Campaign specialization with exact Sidon
  energies `T₂ = 3n²−3n`, `T₃ = 15n³−45n²+40n` (`_AvL_T3ClosedForm`, axiom-clean) reaches exponent
  `0.9583` at β=4 (≈3.9× the generic saving) — **SOTA-closeness, not closure**.
- **Unconditional plateau:** `M ≤ n^{1+2.25/r}` = Johnson at `r = log n`; the effective sum-product
  method is structurally dead at/below `p^{1/4}`.
- **#464 literature gates (each formalized as the precise missing transfer, in `Frontier/_D*.lean`):**
  D0 EVW homological vanishing — **airtight-killed for F_p** (Jacobi self-braiding non-torsion ⟹
  infinite Nichols algebra; function-field side untouched); D1 convolution-squaring bootstrap —
  consumer of the Paley start value, not a bootstrap; D2 Rogers–Siegel variance — gated on a
  pointwise prime-to-lattice coupling (would DECIDE the lower-tail sliver, §6); D3 Tsang high
  moments — range-gated (`2r ≤ β`, constant depth only); D4 MacMahon margins / permutation-insdel
  rank — no bad-mass bound / generic-locus gap (worst far config is non-generic: twisted `x^a(x+1)`
  gives 27 vs monomial 9 bad scalars at n=16); D5 ℓ-adic monodromy families — doubly blocked
  (`weil_exceeds_prize_by_2pow60`). Sawin–Shusterman short-sum sheaves stop exactly at the flatness
  wall (interval structure required, multiplicative subgroups excluded verbatim). Anti-resonance
  (Chapman–Mudgal 2605.15434) and non-backtracking Ihara–Bass (2606.27075) are **unrun probes** (§6).
- **No 2024–2026 paper crosses `n^{0.989} → n^{1/2}`** at β=4 for thin 2-power subgroups (multiple
  sweeps incl. a 67-paper harvest + three #464 sweeps of 29+26+35 papers against the foreclosure
  ledger). The missing analytic input does not exist in the literature.

---

## 4. Why every elementary route is dead — the theorem-level no-go landscape

### 4.1 The Meta-Theorem (second-order no-go)
Every second-order method (energy of any order, L²/Parseval, spectral λ₂, SDP/Delsarte-LP,
cumulants, the Shaw operator) provably caps at Johnson/√p (`MetaTheoremSecondOrderCap`,
`_MomentLadderExceedsPrize`). A winning method must be simultaneously **b-sensitive**,
**deterministic-archimedean**, and **genuinely L∞** — the probabilistic-EVT crown is killed
(periods are exchangeable, covariance distance-independent).

### 4.2 The Tetrachotomy (no fifth door)
(i) Algebraic geometry — CLOSED (0-dimensional; disc CFT-fixed ⟹ wall is archimedean);
(ii) additive combinatorics — engages the object but saturates at `n^{1−o(1)}`;
(iii) harmonic analysis — CLOSED (needs curvature; `μ_n` is flat);
(iv) probability/moments — works only at `r* ≈ ln p` where it IS the wall. 250+ generated
conjectures collapse into these four. **No fifth branch** (14 distant fields tested, zero survivors).

### 4.3 The Arithmetic Uncertainty Principle
`(knowable by magnitude)·(needed from phase) ≥ √m`: magnitude methods resolve to `√p` or Johnson;
the truth `√n` needs phase information provably absent. To violate it is to cross the Burgess
barrier. (Explains the wall's existence; not a key.)

### 4.4 #464 additions — the door-(iv) face and the bounded-complexity principle
- **Worst-b structure (all axiom-clean):** the worst frequency phase-aligns its coset halves
  (ρ(b\*) = 1.00000 exactly at every n) but is strictly imbalanced (median r(b\*) ≈ 0.83, a
  stationary O(1) band — an earlier "divergence" claim was corrected as a 3-point artifact);
  measured per-level tower growth `M(μ_n)/M(μ_{n/2}) = 1.74/1.54/1.46 > √2` kills recursive
  √2-descent (`no_sqrt_two_perLevel_thinning`); greedy heavier-half descent is exact but inert
  (`G/√n` grows); partition-depth invariance at every dyadic refinement.
- **The gap-combinatorial face is CLOSED:** gap values ≤ n/2+1, curvature = n, gap-DFT rank = n−1,
  longest run O(1) — all dilation-invariant or wrong-direction (`_DoorIVGap*`,
  `_DoorIVPhaseCurvatureGeneric`). The only remaining door-(iv) hope lives in the multiplicative
  `{b·x^m}` phase arithmetic that gap geometry coarsens away.
- **Graph-relation reformulations are tautological:** clique-cover, color, endpoint-second-witness,
  coordinate-overlap budgets each collapse to the original singleton cap
  (`relationCliqueCoverBudgeted_iff_codewordSingletonBudgeted_of_forbidden` etc.).
- **The bounded-complexity principle** (unifying cause, 6-framework assault, winsCount = 0 twice
  refereed): every √-cancellation-breaking method needs bounded complexity; the thin 2-power
  subgroup forces unbounded complexity (degree-`n/2` cyclotomic field, degree-`2^128` monomial lift,
  `(2w)^{n/4}` norm height — the improved bound, still exponential — flat geometry).
- **Symmetry-reduction trap:** orbit-summing any LP/SDP/eigenvalue program under μ_n's automorphisms
  regenerates `Σ e_p(bx)` verbatim — keep programs unsymmetrized. **AG point-counting trap:**
  incidence cohomology factors through the rank-~n character sheaf ⟹ Deligne vacuous.

### 4.5 The structured-prime lever is quantified-dead
Depth-R Stickelberger/prime-splitting ceiling `p ≤ w^{n/(4R)}` is non-vacuous only at `R ≈ n/8`,
super-polynomial at prize depth `R ≈ β ln n` (`_wf5M2_stickelberger_depth`). High-`v₂(p−1)` primes
are worst at β=3 but benign at β=4.

---

## 5. Discoveries and firsts (machinery and cartography — not a closure)

**Structural reductions / equivalences:**
- Two-sided prize ⟺ char-sum: the machine-checked form is the OUTER iff `ε_mca(C,δ) ≤ E/q ⟺
  WorstCaseIncidenceBounded` (`_TwoSidedCapstone.lean`, round 14, both directions axiom-clean). [The
  `_EnergyRatioMonotoneReduction` "`ERM-at-r ⟺ max‖η_c‖² ≤ (2r+1)n`" is forward-only in-tree
  (`gaussianEnergyBound_of_ERM`); the ⟺ is prose — the sup-norm is a lossy projection of the moment
  tower, round 14.]
- The Meta-Theorem + Tetrachotomy + AUP (route-elimination as theorems).
- Mandatory DC-subtraction (`DCEnergyEssential`) — invalidated a whole class of naive moment attacks.
- The Paley dictionary formalized (`GeneralizedPaleyRamanujan`, `GaussPeriodMomentBound`).
- I031 ⟷ #407 unification; I031 chaining entropy reduction proven **cosmetic**
  (`i031_chaining_cosmetic`: the `log(p/n)` collapse cancels under the outer 2r-th root).
- **NEW: the line-list counting stack** (verified on main) — and the claimed weld
  `mcaDeltaStar_ge_of_farLineListBudgeted` (first slack-free connection of list-counting to the
  actual `epsMCA`/`mcaDeltaStar` objects, with `aligned_line_lambda_ge_q` forcing the
  far-restriction). ⚠️ The weld file itself is a §12 phantom — re-land it before consuming.
- **NEW: the field-closure trichotomy** — all-stack sharp closure at a field ≡
  `¬FloorBad ∧ WorstCaseIncidenceBounded`; supply arguments (Linnik/TZ) can only discharge the
  floor-good half.

**Exact closed forms / identities:**
- Char-0 energy ladder E₂…E₃₃ (leading coeffs `(2r−1)‼` through E₁₃ = 25‼); char-0 cumulants; CGF
  `½ log I₀(2t)`; MGF = lattice theta (rank n, covolume p, `λ₁² = 2`, kissing number n).
- Over-determined incidence `2m³−2m²+1 = Θ(n³)` (Johnson cap); crossing law `D = z + S·O`.
- **NEW: exact per-line high-multiplicity identity**
  `(weight(e₁) + #{i: e₁ᵢ=0 ∧ e₀ᵢ≠0} − w)·#{γ: weight(e₀+γe₁) ≤ w} ≤ weight(e₁)` and the
  ratio-degree local gate: bad set empty-or-singleton `{−c}` classified exactly by `P = cQ`
  (`RatioMultiplicityBridge`, hypothesis-minimal).
- **NEW: MDS coordinate-fiber endpoint** `coordinateAgreementFiber_card_le_one_of_k_le` (`#S ≥ k ⟹`
  fiber ≤ 1) — the high-profile discharge that localizes everything to `t < k`.
- **NEW: the canonical width-four lane, closed at every fixed scale:** `canonicalRatioPoly n =
  (X⁴+1)^n − (X²+1)^n`; exact bad-prime sets n=16 → {17}, n=32 primitive → {97,641,673,1153}
  (Bezout certificates); resultant height gates (crude `2^{n+1}`-totient and sharp Landau/Mahler);
  concrete witness ladder n = 16, 32, 64, 128, 256, 512, 1024 … 32768
  (`CanonicalWidthFourConcreteTZ*.lean`); norm-height halving `|N(β)| ≤ (2w)^{n/4}` (verified n≤256).
- **NEW: moment-exponent threshold** `θ(r,β) = (β+r−1)/(2r)` (machine-checked: `θ > 1/2` always;
  non-triviality ⟺ DC-crossover).

**Invented instruments:** the Jacobi/recurrence-coefficient tool (form D); the Shaw value
`Sh(n) = limsup M/√(n log(p/n))`; the Wraparound Variance Law; the modular lower floor
`M ≥ √3·√n` (`_AvFloor_MomentRatioLowerBound`); the iid-Gumbel backward derivation (upper half
formalized: `prize_scale_bound_at_saddle` conditional on `DCEnergyBound`; inverted K ≈ 0.21 stable).

**The floor resolution (#464):** exact validated scanners (`floor_scan_exact.c`, reproduces n=16
ground truth exactly); floor-bad(16) = {17} (15.4M patterns), floor-bad(32) = {97} (15,366,400
patterns full-scan; 193/257/353/449/577/673 all GOOD); TZ sub-quartic 12/5 confirmed unconditional
for dyadic moduli; the Linnik rung instances + TZ arrow formalized
(`_FloorLinnikRungInstances`, `_FloorLinnikThornerZamanArrow`, `tzSupplyOne_gives_prime_below_prize`);
the guard lemma `canonicalN32PrimitiveBadPrimes_ne_singleton97` (width-four-bad ≠ floor-bad —
landed specifically to forbid a tempting conflation).

**Corrections to the record:** BCHKS-1.12 vacuity caught; master-gap off-by-one fixed; the proxy
artifact traced; phantom bricks recovered and resolved (§12); numerics-cannot-decide proven.

---

## 6. The live frontier — ranked open avenues (what a next agent should actually do)

### Tier 1 — the sharpest open surfaces

1. ~~**The windowed SumsetExtremal crux.**~~ **REFUTED AT SCALE 2026-07-01 (round 1, replicated):**
   at n=16, k=4, in-window a=7, a 2-Fourier-component direction (`x^4+c*x^14` shape) strictly beats
   every monomial (13-14 vs 9) at THREE primes across two v2 classes (65537/65617/65633),
   brute-verified witnesses; a = k+1 is direction-blind (`FirstInteriorLevelDirectionBlind`), so
   only a >= k+2 discriminates — and there spread wins. The monomial-extremality ansatz is FALSE
   in-window; the guard-cell catalogue route as designed is dead. See
   `deltastar-466-p5-replication-2026-07-01.md`, DISPROOF `466-r1-windowed-extremal-spread-beats`,
   commit `fe272cc43`. **Survivor (round-2 lane W1): the bounded spread-excess law**
   `worst_spread <= C*worst_mono` (measured C <= 1.56, conjectured C <= 2) — a weaker per-cell
   input that still feeds the weld's far-line budget; the excess is constant-factor, so all proven
   brackets are unaffected. Original statement (record): prove (or refute *in the window*): a ≥2-Fourier-component
   spread direction cannot beat every pure monomial component, for
   `δ ∈ (1−√ρ, 1−ρ−Θ(1/log n))`, `q` large. This = min-weight dual-RS hyperplane capture = the
   Paley eigenvalue in extremality clothing. Sockets built: `SumsetExtremalityGuard.lean`,
   `mcaDeltaStar_pin_of_finsetGuardCover(_orOutside)` (instantiate a real guard-cell catalogue and
   prove the outside-branch budget).
2. **Line-list production obligations** (the counting surface closest to the prize object):
   - ~~first, re-land the weld~~ **DONE 2026-07-01 (round 1, referee-verified, commits
     `537959141`/`bd546962c`)**: `mcaDeltaStar_ge_of_farLineListBudgeted` is a THEOREM (root
     `LineListMCAWeld.lean`), with a strengthened derivation: witness-farness is FREE from the
     `¬pairJointAgreesOn` clause (aligned directions carry ZERO bad scalars); direction-coset
     invariance makes the residual branch exactly the large-zero stratum; the far-restriction is
     proven both NECESSARY (`aligned_line_lambda_ge_q`, `not_uniform_lineListBudgeted_of_lt_card`,
     `not_forall_nonvanishing_lineListBudgeted_of_lt_field`) and SATISFIABLE. Historical round-1
     form at `Frontier/LineListMCAWeldRound1.lean` (nonvanishing-only consumer carries a vacuity
     warning). Its open inputs are the next bullets. Original task (record): re-derive from the chain
     (`badScalars_eq_explainable` → `explainableFilter_subset_lineBadScalars` →
     `lineBadScalars_card_le_lineAppearingCodewords_card_mul`); the substrate names all exist;
   - the **low-profile theorem**: bound exact-appearance fibers `D(t)` for `t < k` on large-zero-safe
     lines with combined fit `puncturedWeight + Σ_{t<a} choose(#zeroSet(u₁),t)·D(t) ≤ 2B`;
   - the **mixed-profile top-fit arithmetic**: prove/refute `Low/FullMixedChooseProfileTopSumsFit`,
     `FieldPow*TopFit` (contracted to the single endpoint `z = n` — "the next step is arithmetic,
     not API plumbing");
   - ~~the **second-witness / multiplicity floor**~~ **REFUTED-WITH-MECHANISM 2026-07-02 (round 4,
     lane L2)**: unique-witness bad scalars exist on EVERY hard line tested; the extremal lines are
     ALL-singleton (`{1w:56}` at n=8 a=3 saturation, both primes; n=16 a=7 `{1w:8,2w:1}`, both
     primes) — and this is a THEOREM: the incidence cap `Σ_γ #fiber(γ) ≤ C(n,a)` on far-direction
     lines makes the floor and near-extremality mutually exclusive (`NoUniqueBadScalarWitness ⟹
     #bad ≤ C(n,a)/2`), and ceiling saturation forces every fiber singleton. The
     pairwise-interpolation relation is dead (the extremal object is a PERFECT MATCHING bad scalar ↔
     private `a`-subset). KEPT: the incidence cap (strict strengthening of the direction-blind
     scalar ceiling to Σ-multiplicities, all levels `a ≥ k`, production vocabulary).
     `Frontier/_SecondWitnessFloor.lean` (compile VERIFIED 2026-07-02: pg-iterate ✅ 330s, all 11
     `#print axioms` = `[propext, Classical.choice, Quot.sound]`, no sorryAx; a=4 boundary row now
     2-prime replicated via `_out_466_second_witness_n8_q8273_a4.txt`),
     DISPROOF `466-r4-second-witness-floor-refuted`,
     kb `deltastar-466-second-witness-floor-refuted-2026-07-02.md`;
   - **`CandidateListExactSuccessor`**: the successor/renormalization law for the floor predicate
     (or its adjacent-rung counterexample `R(a) ∧ ¬R(a+1)`) — with prefix+successor+budgeted-max the
     in-tree `deltaStar_pin_of_*` consumers fire.
3. ~~**Hankel-positivity / Lax-pair spectral-shift on the Jacobi turnover**~~ **BOUNDED WINDOWS
   REFUTED 2026-07-01 (round 1):** the early recurrence window is ensemble-deterministic
   (`1−q_j = c_j(n)/p` — reads p, not the instance; countermodel pair 65617/65633: identical
   4-window to 7ppm, k\* differs 21%), so no O(1)-window Jacobi functional pins `k*` per-prime
   (DISPROOF `466-r1-hankel-bounded-window-refuted`). The seam survives ONLY as global variance
   certification = the independence form (§2.4). Kept diagnostics: the Hankel double-ratio Fermat
   anomaly detector (~52× at moment order 6, deployment-screening candidate); the spacing law
   `b_j² − b_{j−1}² ≤ (1+ε)n` (all instances); the exact j=1 ramp law (round-2 lane: j=2,3 proof).
   Original text (for the record): the Toda invariants provably don't determine `k*`; the
   spectral-shift inequality hope was — "the one surviving non-magnitude seam."
4. **Uniform-in-μ floor-bad characterization** ("floor-bad = {smallest prime ≡ 1 mod n}"): verified
   a = 4, 5; prove it uniform (the scanner + successor contracts are in place) — the only route
   terminating at a known theorem (least-prime-in-AP, now unconditional at 12/5). Remember the
   meta-verdict: this closes an obstruction, not the prize; the floor→δ\* arrow is a separate gap.
5. ~~**Bold attack #5: di Benedetto pushed to an effective 1/2 exponent at β=4.**~~ **CLOSED
   2026-07-01 (refutation-with-exact-constants, double-refereed by two independent sessions):**
   `Frontier/_BGKEffectiveHalfPlateau.lean` (commit `537959141`) + `probe_466_dibenedetto_push.py`.
   The sharpest explicit iterated-BGK (Shkredov 1705.09703 Cor. 16, per Kowalski 2401.04756
   Rem. 1.2(3)) gives n-saving exactly `1/16384` at β=4 (k = 12 squarings; clean applicability
   floor `2^768` ≫ prize `2^30`); the trilinear ceiling `1/24` (in-tree) dominates it 682×;
   saving 1/2 is unreachable at any depth (`1/2^{k+2} < 1/2` structurally, Shkredov Rem. 17);
   the multilinear chain with perfect energies IS the moment ladder (`θ(s,β)` dictionary,
   probe-verified). With `deltaStar_determination_all_or_nothing`, ANY fixed θ > 1/2 is
   δ*-irrelevant — the whole exponent-pushing axis is dead for the prize. See
   `deltastar-466-bgk-effective-half-plateau-2026-07-01.md` +
   `deltastar-466-exchange-rate-essay-2026-07-01.md` (the tariff-table re-ranking of this list
   toward the exact/counting surfaces: items 1, 2, and the integer form of 3).

### Tier 2 — decisive probes: ALL RUN, ALL DECIDED (rounds 1+4; section retained as record)

- **Anti-resonance dichotomy** (Chapman–Mudgal) — **KILLED r1**, `466-r1-antiresonance-bblind`
  (b-blind on μ_n).
- **Non-backtracking / Ihara–Bass** — **KILLED r1**, `466-r1-nonbacktracking-relabeling`
  (deterministic monotone relabeling on `Cay(F_p, μ_n)`; no sliver past √q).
- **D2 Rogers–Siegel decision** — **DECIDED r4: CONCENTRATION**,
  `466-r4-d2-lowertail-concentration` (all 2038 primes at n=16: x = M/√(n log(p/n)) ∈
  [1.104, 1.218], lower tail thinner than Gumbel; the ∃-form/anomaly sliver is closed; gate
  brick `_D2LowerTailConcentrationGate.lean`).
- **Tsang level-splitting** — **KILLED r4, vacuous**, `466-r4-tsang-levels-vacuous` (exact
  level decomposition `E_r = Σ_k e_k`: generic-prime wraparound `N_k ≡ 0` through r=6 (n=8) /
  r=4 (n=16); level 0 carries 100.1–104.2% of `E_r` in every cell; nonzero levels sub-smooth —
  nothing to split past the closed diagonal `2r ≤ β`;
  `deltastar-466-tsang-levels-vacuous-2026-07-01.md`).
- **Kravchuk moment-interlacing** — **KILLED r1**, `466-r1-kravchuk-weaker-than-johnson`
  (no in-window content; re-derives ≤ Johnson).
- **I031 Lamzouri-type union bound** — **KILLED r4, cosmetic at the tail too**,
  `466-r4-i031-tail-cosmetic` (exact identity: union-with-Markov-tail at depth r ≡ the
  quotient moment bound `(m·μ_{2r})^{1/2r}`; with `i031_chaining_cosmetic` the entropy
  reduction is cosmetic at BOTH recognized inputs — I031 fully closed;
  `deltastar-466-i031-tail-cosmetic-2026-07-01.md`).

### Tier 3 — bankable wins off the core (real value, no wall contact)

- **Folded-RS / subspace-design capacity pin** (JLR 2601.10047 Lemma 5.12 + GG25): MCA to capacity
  with zero character sums for folded RS — FRI/STIR/WHIR already fold. Lean-actionable via
  `curveDecodable_of_structured_close_set_budget`. (The naive fold→plain transfer is formally
  refuted — `FoldingTransferNoGo` — the folded pin itself is live.)
- **Additive/Binius domain dissolution**: for an F₂-subspace S the far-direction eigenvalue is 0 or
  |S| by orthogonality — the Johnson→capacity gap is a multiplicative-domain artifact; clean finite
  formalization (caveat: hardness may relocate to `S^⊥`-cosets).
- **Explicit ε\* certificates at deployment primes**: M = spectral radius of an f×f period matrix;
  Arb-computable for BabyBear (f=15) / KoalaBear (f=127); not Goldilocks.
- **ThornerZamanPNT discharge** (the B3 ceiling's named analytic input, "largely dischargeable");
  **landable bricks** flagged in-thread: `widthFourGood_of_resultantHeight`,
  `deployerFloor_iff_R1_and_R2`, compile `_AvDeployerFloorSeparation.lean` (currently a NON-COMPILED
  scaffold with explicit sorries), per-octave `resultantHeight_R32_le`/`_R64_le`, the
  `e2BadScalarSet` orbit census, pin `D_3`/`height(R_3)` exactly.
- **Function-field model theorem** (the F_p no-gos don't cover `F_q[t]` smooth domains; EVW is
  killed for F_p only).
- **B2 curve-decodability bricks**; **B4** (Crites–Stewart: "CA ⟹ MCA, unknown even for lines") —
  named exact open problem.

### The tool-shape principle (from the #464 killing fields)
Any future survivor must be an **L∞/sup-control method fed by computable second-order data** —
Talagrand γ₂/generic chaining is the canonical candidate shape (L∞-native; needs sub-Gaussian
increments under SOME metric — the needed increment sub-Gaussianity is currently exactly the open
Wick atom, but the Jacobi cocycle could conceivably supply a different metric).

### §6 addendum — 2026-07-10 evening (#506 refresh; landings after `fe7d48c6c`)

All items below are axiom-clean and in-tree on `research/proximity-prize`; none closes CORE.
The production δ* conjecture remains **open**.

- **Line-list lane (item 2) — within-Johnson side DISCHARGED.**
  `Frontier/_S2PuncturedJohnsonDischarge.lean` (commit `981b38e62`) proves
  `puncturedListBudget_of_johnson`: the `hlow`/low-profile obligation holds unconditionally
  whenever the punctured parameters sit inside the squared Johnson region (essentially
  `(a−s)² ≳ z(k−1)` up to `1/q` terms). The window probe
  `scripts/probes/probe_s2_punctured_johnson_window.py` (commit `dcf7ca728`, kb
  `deltastar-466-s2-johnson-window-probe-2026-07-10.md`) quantifies the discharged region at
  prize shapes: the surviving open region is a single beyond-Johnson `z`-band per line
  family. The open part of this lane is therefore pinned to exactly beyond-Johnson
  (Johnson-equivalent-hard per the hlow map); do not re-attack the within-Johnson side.
- **CORE lane — G75→G78→G81 localization; the open rung window is now FINITE in depth.**
  Shallow rungs were already sealed (r=2 unconditional via the Stepanov weld, §29/§41);
  `Frontier/_G81DeepRungDCRecovery.lean` (commit `2ee6e69f7`) seals the deep end
  unconditionally: `DCEnergyBound G r` holds outright once `(2r−1)!! ≥ |G|^r` (the crude
  ceiling `E_r ≤ |G|^{2r}` sits inside the Wick budget). Honest scope: prize depth
  `r ≈ log p ≪ n` remains far inside the still-open middle window — no prize contact.
  Along the way: G77+G78 (commits `e78e41383`, `1c7b20205`, `dc39c89e3`) close the signed
  `relationAnomaly` route as a Fourier gauge, and prove the #505 single-embedding qualifier
  has zero slack (`_G78WeightedRelationEmbeddingRigidity.lean`: the weighted signed
  structure is invariant under every primitive embedding `g ↦ g^a`, gcd(a,n)=1); the
  Kelley–Meka spread walk is loss-class-compatible but rank-one circular
  (`_G78KMSpreadCircularity.lean`). Synthesis:
  `deltastar-466-tool-shape-doctrine-v2-2026-07-10.md` (the single missing certificate is
  NON-Fourier anti-concentration) and workbench §5.9 doctrine addendum (commit `a87271b8b`).
- **Factorial padding repair arc (G79S/G80R → G81C → G83M/G84S/G84A/G85/G86).**
  `_G80RPrimitivePaddingEnvelopeRefuted.lean` (commit `c2cf969b2`) refutes the naive padding
  envelope exactly; the corrected reconstruction code and its exact cardinality
  `|Core|·(r desc s)²·(r−s)!·|A|^(r−s)` land in `_G81CRelativePaddingOrderCeiling.lean`,
  with saddle localization `_G79SPrimitivePaddingSaddleLocalization.lean` (landed in commit
  `b849784ce`) and the decoder chain completed through slot partition and endpoint
  assembly (`_G84SCorePaddingSlotPartition.lean`, `_G84AEndpointAssembly.lean`,
  `_G85EndpointAssemblyEquiv.lean` commits `cfa506a38`/`65893d439`,
  `_G86CoreOccurrenceEmbedding.lean` commit `03e7e895a`).
- **G80 arc-model arc.** `_G80SignedL1CertificatePinnedToWall.lean` (commit `4fc4db2e6`):
  the signed ℓ¹ certificate is pinned to the wall M (r-uniform, last-door closure).
  `_G80ArcOscillationWeld.lean` (commit `227597af5`) pays G78's owed arc model;
  `_G80ZArcArithmeticInstantiation.lean` (commit `f8323ecb4`) instantiates it end-to-end on
  `ZMod p`; converse direction `_G80YArcEquivalenceConverse.lean` (commit `486790cb6`);
  decoupling parallel-cap collapse `_G80DDecouplingParallelCapCollapse.lean` (`84aa3e0fc`).
- **G82/#507 production gate — CONDITIONAL pin, one hypothesis deep.** Audit note
  `deltastar-466-g82-production-gate-audit-2026-07-10.md` (commit `203395261`): the
  end-to-end gate already exists in `Frontier/_PrizeShapeRateHalfBracket.lean` —
  `firstPrime_rateHalf_deltaStar_eq_thirtyOneSixtyFour_of_predecessor_count` gives
  `mcaDeltaStar = 31/64` EXACTLY at production parameters (n = 2^30, rate 1/2,
  ε* = 2^-128) from ONE open hypothesis (the n-scalar bad-count cap at radius
  `31/64 − 2^-30`), with the unconditional bracket `178956971/2^30 ≤ δ* ≤ 31/64` around it.
  This is a conditional reduction, NOT a closure. G82 also lands the depth-two/three
  core-universe absorption + CRT transversality threshold
  (`_G82DepthTwoEnergySaddleBridge.lean`, `_G82TransversalityCRTThreshold.lean`, commits
  `74d694d8e`/`fc5989b0c`/`e80dabc8f`/`59b59f5d9`/`2cdde513a`/`cdca83b80`), and G83 the
  determinant coverage fence + free-orbit energy bridge
  (`_G83DeterminantCoverageFence.lean`, `_G83FreeOrbitEnergyBridge.lean`, commit
  `a0b363326`; maximal common cancellation `_G83MMaximalCommonCancellation.lean`).
- **Lane B2 re-pointed.** Literature sweep 2026-07-10 (commits `ddeed917f`/`9936ff7bb`, kb
  `deltastar-466-litsweep-2026-07-10.md`): analytic core unchanged; B2 curve-decodability
  now pointed at the GGSW 2607.08516 row-span LCL formulation; JLR withdrawal flagged.
- **OC tail ceilings.** Cross-prime stacking-census tail ceiling (commit `82637b6dd`) and
  cross-scale super-additivity no-go (commit `a7c580b97`).

### §6 addendum — 2026-07-11 (SYZ54: the SYZ18–SYZ53 rate-1/2 strip endgame)

All items below are axiom-clean and in-tree on `research/proximity-prize` (fork tip ≥ `d3b2ad631`).
The production δ* conjecture remains **OPEN / ON-BGK**; nothing here is a closure. This addendum
consolidates the SYZ arc's endgame — the rate-`1/2` strip route pursued in parallel with the CORE
Paley/BGK line of §6/§42. It supersedes no earlier result; it packages them.

- **The final assembly (SYZ40, `_SYZ40FinalAssembly.lean`).** The whole rate-`1/2` strip theorem is
  now **one assembled theorem** (`strip_theorem_of_master_hypothesis`) whose only substantive open
  input is a single named `Prop`, `UniformSylvesterInjective K n k` (SYZ38's `SylvesterInjective`
  quantified over every rate-`1/2` band-degree profile; SYZ39 characterizes it as a bounded-height
  resultant non-vanishing of **BGK type at `n = 2³⁰`**). Every input resisting a formal discharge is
  folded **explicitly** into `StripMasterHypothesis` — no hidden assumptions — with exactly three
  fields: `uniformSylvester` (THE open residual, spread branch `m ≥ 4`), `syzdimBridge` (SYZ36
  `d = syzdim`, probe-verified identity), `realizability` (SYZ22 `SuperadditiveUnion` MDS-shortening
  count). The **merged branch** (`m ≤ 3`) is fully **unconditional** (`merged_branch_unconditional`
  ← SYZ32 routing). No unconditional δ* delivered; the value is the single-hypothesis dependency
  structure.

- **The two-field fixed point (SYZ42/SYZ43 → `StripMasterHypothesis''`).** The master hypothesis
  reaches a **fixed point at two fields**: `uniformSylvester` and `realizabilityCore`. SYZ43
  (`realizabilityCore_of_mcaEvent_witnesses`) proves the realizability existence residue is
  **auto-instantiated** by any over-budget `mcaEvent` stack through the G87 syndrome bridge, leaving
  only a union-rank lower bound `hrank` — a residual *separate* from `uniformSylvester`. This is the
  hypothesis list a next agent must respect verbatim.

- **The census bridge and the conditional pin (SYZ46, `_SYZ46CensusBridge.lean`).** Wire (iv) of the
  SYZ33 header — `MCAThresholdLedger` count-bound ⇒ δ*-floor — is formalized at the **corrected**
  strip radius `357913940/2³⁰ < 1/3` (`stripNumerator = (2³⁰−1)/3`). The capstone
  `deltaStar_bracket_of_strip_master_hypothesis` gives the **conditional two-sided bracket**
  `357913941/2³⁰ ≤ δ* ≤ 358612991/2³⁰` (both endpoints near `1/3`, width `≈ 6.5·10⁻⁴`); the ceiling
  half is **unconditional** (SYZ6), only the floor consumes the hypotheses. Its complete honest
  hypothesis list is: (i) `StripMasterHypothesis''.uniformSylvester` (the sole substantive open
  input), (ii) the SYZ18/`twist_pair_indep` disjoint-support control, (iii)
  `realizabilityCore` reduced to `hrank`, (iv) the abstract-to-concrete `transport` from SYZ40's
  band-triple/union-budget conclusion through the G87 `mcaEvent`→syndrome bridge to the concrete
  smooth-domain `mcaBadCount` cap. **No equality/pin is claimed.** SYZ46 also machine-checks the
  **retraction** of its own vacuous first draft (`refutedPredecessorCensusBound_is_false`, driven by
  the SYZ3 `31/64`-predecessor over-budget witness) — the model episode for the campaign's
  no-laundering discipline.

- **THE central structural result — the BGK unification (SYZ49, `_SYZ49CyclotomicGcd.lean`).** The
  balanced-interior obstruction reduces **exactly** to the max level set of the cyclic rational
  function `R(ω) = W_BC(ω)/W_AC(ω)` on `μ_n`, and the level-set constancy **is literally the BGK
  additive-character wall**: over `𝔽_p` with `L` = discrete log,
  `L(R(ω)) = Σ_{s∈S_BC} L(ω−s) − Σ_{s∈S_AC} L(ω−s) (mod p−1)`, verified on all trials. So `R`
  constant on a set `A` ⟺ the additive discrete-log-sum phase is constant on `A`. **The μ-basis
  imbalance residual (non-BGK strip route) and the BGK character-sum bound (CORE route) are the SAME
  object** — max `R`-level = max additive-log-phase coincidence. This is the cleanest unification the
  campaign has produced: the two walls meet as one level-set statement. SYZ49 also **corrects SYZ48**
  — cyclotomic domain-membership is necessary but **not sufficient** (48 disjoint non-coset `(4,4,4)`
  witnesses at `μ₁₂⊂𝔽₃₇` reach level set `= a`, one verified `ι=2` on-domain), relocating the true
  gate to **band-realizability** (SYZ42 superadditive-union), not membership.

- **The anomaly-and-collapse episode — the model for small-field discipline (SYZ50→SYZ52→SYZ53).**
  SYZ50 found the balanced-interior region **meets** the band-realizable polytope (65 982 profiles;
  smallest `n=14,(4,4,4),t=2`), so no pure counting/Venn overflow closes `ι ≤ 1`, and the SYZ49
  `μ₁₂` witness is a whole-subgroup artifact (`n = 3d`, one domain point short of the band's
  `n ≥ 3d+1`). SYZ52 then **lifted** the band-realizable `μ₁₄` interior witnesses and found max
  `mca`-bad `= 19` — above the pencil ceiling `12`, the SYZ22 budget `13`, and `n=14` — with the
  SYZ32 merge shield provably **unavailable** (`overlap = d+t < k`, `merge_unavailable_of_realizable`).
  Read at face value over `𝔽₂₉` this "defeats the merge/yield accounting" and reads as a
  refutation candidate for δ*=1/3. **SYZ51** independently closed the conjectured assembly-bypass
  (pairwise directness ⇏ generation via the SYZ25 coplanar crack; block-scale profiles land in the
  SYZ47-blind balanced interior) — `uniformSylvester` is NOT removable. **The resolution: SYZ53
  `p`-scaling** ran the mandatory prime sweep with an exact big-int-safe per-subset RS-parity tool
  (rigorous, not sampled) and found the excess **collapses**: it peaks at `+9` near `p ≈ 113..197`
  (`~2⁷·⁶`), then falls through a threshold `p* ∈ (197, 1009)` to the generic pencil floor `3` and
  stays **flat through `p = 2³¹`** — deep below both ceiling and budget, and non-growing in `n`. At
  production field `P ~ 2¹⁵⁸ ≫ p*` the `ι=2` excess contributes **zero**. **δ*=1/3 SURVIVES**; the
  SYZ52 anomaly is a small-characteristic artifact (the G84/G85 first-moment prediction). The lesson,
  now doctrine: **never trust a small-p verdict — either way — always run the p-sweep**; a
  small-field over-budget count is a saturation-regime analogue artifact, and a small-field
  "in-budget" verdict is equally untrustworthy.

  **Exact finite-instance addendum (SYZ52 F17, 2026-11-16).** The new
  `_SYZ52F17ExplicitOverbudget.lean` certificate turns one `F₁₇`, `n=16`, `k=8` sampled stack
  into a kernel-checked instance: at radius `5/16` (agreement threshold `11`), every one of the
  17 field scalars has a folded degree-`<8` word and a support that cannot be jointly explained by
  two RS codewords. Thus this stack has exactly 17 MCA-bad scalars, exceeding both `n=16` and the
  stricter `n−1=15` comparison budget. It lies outside the unique-decoding window of
  `Hab25WindowCount.badScalars_card_le_of_window`: here `2n+k=40`, while
  `3⌈(1−δ)n⌉=33`, so the theorem's hypothesis fails. This pins down why that cap cannot simply be
  extended past its stated window. It is not an exhaustive maximum over stacks or a production-
  field result, and does not alter the SYZ53 prime-scaling conclusion or close production δ*.

- **The imbalance ladder is fully calibrated (SYZ44 + swarm SYZ53 half-gap).** SYZ44
  (`_SYZ44MuBasisDegreeSum.lean`) removes the μ-basis **degree-sum law** `δ₁+δ₂ = a+b+c` from the
  empirical column: it is a one-line Hilbert-function corollary of two standard graded-commutative-
  algebra inputs (`RankNullity` = large-`D` triple-Bézout surjectivity; `TwoRamp` = existence of a
  graded μ-basis over `K[X]`), collapsing the rate-`1/2` `SylvesterInjective` residual to the single
  imbalance bound `ι ≤ 1`. The **concurrent swarm SYZ53 result** (`_SYZ53GeneratorGapCalibration.lean`,
  Opus lane) proves the **exact functional identity** `ι = ⌊(δ₂−δ₁)/2⌋` (consuming only SYZ44's
  degree-sum law), whence `ι ≤ 1 ↔ δ₂−δ₁ ≤ 3` and `ι = 0 ↔ δ₂−δ₁ ≤ 1`. **Integrated verdict on the
  half-gap result:** it does **not** revise the SYZ44 chain — it consumes SYZ44's degree-sum law
  unchanged and strictly *sharpens* the downstream target, replacing SYZ52's loose one-sided ceiling
  `δ₂ ≤ ⌈S/2⌉+1` with the field-independently referee-measured near-balance gap `δ₂−δ₁ ≤ 1`, one full
  unit tighter. The remaining non-BGK spread-branch residual is therefore the crisp **Hilbert–Burch**
  statement: *the μ-basis of a balanced pairwise-coprime band triple has generator gap `δ₂−δ₁ ≤ 1`*
  (coprimality leaves no common factor to unbalance the column-degree split). This is the object to
  target — not the loose `δ₂` ceiling.

- **Current live-frontier ranking (rate-1/2 strip route).** The wall is the **balance statement
  `ι ≤ 1` at band-realizable interior profiles** — and SYZ49 shows this is **BGK-literal**: it is the
  additive-log-phase coincidence bound `Σ_{S_BC}L(ω−s) − Σ_{S_AC}L(ω−s)` constant on a level, the
  same character-sum wall as the CORE Paley/BGK object. Two provable-looking downstream targets, in
  rank order: (1) the Hilbert–Burch generator-gap `δ₂−δ₁ ≤ 1` on the balanced interior (non-BGK,
  standard commutative algebra, referee-confirmed) — closing it discharges `uniformSylvester` at rate
  `1/2`; (2) the `hrank` union-rank lower bound (SYZ42 realizability residue). Both feed the SYZ46
  conditional bracket. **CORE remains OPEN / ON-BGK**; no BGK-free strip and no unconditional δ*.

---

### §6 addendum — 2026-07-11 (SYZ67: **the one-question state** — canonical consolidation)

> **Primary entry point:** `docs/kb/deltastar-466-one-question-map-2026-07-11.md` is now THE single
> map of the open core (formal Lean name for every face, exact relations, proven surrounding theory,
> empirical status, the unity argument). This addendum is the narrative; the map is the reference.

All items in-tree on `research/proximity-prize` (fork tip `f71099aa6`, SYZ66). δ* remains **OPEN /
ON-BGK**; nothing here is a closure. This addendum supersedes no earlier result — it records the
point of **total convergence** the SYZ arc reached after SYZ54.

- **The μ-basis classical chain is COMPLETE and unconditional (SYZ61→SYZ65, ~1000 Mathlib-worthy
  lines).** The entire commutative-algebra column under the imbalance bound — once a stack of named
  textbook Props — is now proved Lean theory, all axiom-clean:
  - **SYZ61** (`9cca95f2a`, `_SYZ61MuBasisExistence.lean`) `syzygyKernel_free_rank_two`: the syzygy
    kernel of a coprime triple is `Module.Free` of `finrank = 2` (rank–nullity over the domain
    `K[X]`). UNCONDITIONAL.
  - **SYZ62** (`623aaeb4b`, `_SYZ62GradedExchange.lean`): product-degree grading `pdeg` + leading
    vector `lv`; reduces two-ramp generation to the single `GradedExchange` step (multi-step
    generation `span_of_gradedExchange` machine-checked via well-founded recursion on `WithBot ℕ`).
  - **SYZ63** (`6074262f8`, `_SYZ63ExchangeStep.lean`) `exists_gradedExchange` /
    `syzygyKernel_muBasis_span`: `GradedExchange` **discharged** for every rank-2 submodule of
    `K[X]³` (leading-vector exchange, `no_three_independent_lv` rank descent). The μ-basis
    *generation* statement is now a theorem, not a `Prop`. UNCONDITIONAL.
  - **SYZ64** (`d401c974e`, `_SYZ64WindowBookkeeping.lean`) `twoRamp_windowKD`: the μ-basis
    **window isomorphism** `SYZ60.MuBasisWindowIso` — hence `SYZ44.TwoRamp` — **discharged**
    (`pdeg_combo_eq` no-cancellation ⇒ injective windowed map). UNCONDITIONAL.
  - **SYZ65** (`5c8782254`, `_SYZ65RankNullity.lean`) `rankNullity_windowKD`,
    `degree_sum_unconditional`: `SYZ44.RankNullity` (degree-controlled Bézout surjectivity via
    cofactor-reduction descent) **discharged** ⇒ the **degree-sum law `δ₁+δ₂ = a+b+c` is now
    UNCONDITIONAL** (given only coprimality + generator degrees).
  So `SYZ44.degree_sum_of_hilbert`, formerly conditional on `RankNullity ∧ TwoRamp`, is a theorem.
  With the concurrent-swarm **SYZ53** exact identity `ι = ⌊(δ₂−δ₁)/2⌋`, the whole imbalance ladder
  collapses to one crisp **Hilbert–Burch** statement: *the μ-basis of a balanced pairwise-coprime
  band triple has generator gap `δ₂−δ₁ ≤ 1`.* That is the entire open content on the Sylvester side.

- **The SYZ66 sharp cap — 5 free scalars at strip radius, 6 forces syzygy (`f71099aa6`,
  `_SYZ66BadCountBridge.lean`).** SYZ60 collapsed the per-stack counting dictionary to one scalar
  residual `BadCountCeiling` (pick the admissible band's upper edge `2³⁰`; equivalence
  `countingDictionary_iff_badCountCeiling`). SYZ66 composes the G87 `mcaEvent`→syndrome→pencil
  bridge with the G86 rank-collapse dichotomy **at the strip radius** and proves the **independent /
  generic-position regime is capped at a constant 5** (`strip_independent_cap`,
  `r·(715827884−k)+1 ≤ 2(2³⁰−k)`, `k ≤ 2²⁹` ⟹ `r ≤ 5`; **sharp** — `r=5` realizable, `r=6`
  impossible for every `k`). Dually any `≥6` bad scalars **force a syzygy** among the bridge
  functionals (`strip_count_ge_six_forces_syzygy`). So the **whole `2³⁰` budget lives in
  syzygy-carrying stacks**; the residual is exactly `[6, 2³⁰]` and equals the single Prop
  `StripSyzygyControlledCeiling` (`badCountCeiling_of_syzygyControlled` discharges `≤5` from the
  cap). The independent bulk is closed unconditionally; the dependent bulk is the surviving gap.

- **The total-convergence statement.** After SYZ61→SYZ66 the rate-`1/2` conditional δ* bracket
  `357913941/2³⁰ ≤ δ* ≤ 358612991/2³⁰` depends on **exactly three open Props**, and each is a
  **face of one object — the syzygy structure of the witness-support family `{Sᵢ} ⊂ μ_n`**:
  1. **`uniformSylvester`** (F1) — reduced to the Hilbert–Burch gap `δ₂−δ₁ ≤ 1` on the balanced
     band-realizable interior; the classical column beneath it is proved (SYZ61–65).
  2. **`StripSyzygyControlledCeiling`** (F2, ≡ `BadCountCeiling` ≡ `CountingDictionary`) — the
     dependent bulk `[6, 2³⁰]`; independent regime proved capped at 5 (SYZ66).
  3. **`hrank`** (F3) — the union-rank realizability residue (SYZ22/SYZ42); cross-witness chaining
     proved a NO-GO in the strip (SYZ56).
  **These are one question.** SYZ49 (`_SYZ49CyclotomicGcd.lean`) proved the governing quantity of F1
  — the max level set of `R(ω)=W_BC/W_AC` on `μ_n` — **is literally the BGK additive-log-phase
  coincidence bound**, the same wall as the CORE Paley/BGK object; F2 (dependence-count) and F3
  (span) are the independence and generation sides of the rank of the *same* family `{Sᵢ}`, with
  their independent/chaining sides proved and their dependent/adversarial bulks open. This is the
  **BGK wall in its final coordinates**: three combinatorial faces of one level-set statement.

- **Honest production wire list (as it stands).** Conditional bracket (ceiling half unconditional
  via SYZ6) depends on **exactly**: (F1) `StripMasterHypothesis''.uniformSylvester` [open content
  `δ₂−δ₁ ≤ 1` = BGK level-set]; (F2) `StripSyzygyControlledCeiling` [open bulk `[6,2³⁰]`]; (F3)
  `hrank` union-rank; (support) SYZ18 `twist_pair_indep` [landed substrate]. **Everything else is
  proved theory** — merged branch, degree-sum law, TwoRamp, RankNullity, μ-basis
  freeness/rank/span/window, SYZ46 census-bridge, the SYZ49 BGK identification, and the SYZ58
  rate-`1/4` curve-event scope barrier (`epsMCACurve` ≠ prize object; a curve bound would
  contradict the proven `3/8 ≤ mcaDeltaStar` — barrier, not a pin). **CORE remains OPEN / ON-BGK**;
  no BGK-free strip and no unconditional δ*.

---

## 7. The synthesis essays (conceptual scaffolding)

- **Shaw value & the four doors** (`shaw-value-missing-mathematics-2026-06-18`) — prize ⟺
  `Sh(n) = O(1)`; 14 distant fields, zero survivors.
- **Arithmetic Uncertainty Principle** (`arithmetic-uncertainty-principle-essay-2026-06-19`).
- **Wraparound Variance Law** (`the-wraparound-variance-law-essay-2026-06-21`) — "nothing left to peel."
- **The expert-facing open problem** (`proximity-prize-open-problem-for-number-theorists-2026-06-21`)
  — forms (A)–(D) with the β=4 evidence table; any proof must use thinness load-bearingly.
- **iid-Gumbel backward derivation** (`backward-derivation-from-empirics-Mn-is-iid-Gumbel-2026-06-17`).
- **#464 essays:** the ∃/∀ deployer-vs-analyst separation (Claim 1 proven; R1 width-four closes
  unconditionally via crude Mahler; R2 corrected ON-BGK the same day); the outright-attack ledger
  (`deltastar-464-outright-attack-ledger-2026-06-27.md`) — four attacks written as proofs then
  refuted, residues = Tier-1 items 3 and 4 above; the independence localization (§2.4).

---

## 8. Dead / refuted ledger — do NOT re-attempt

> Full catalogue: `docs/research/proximity-gap/DISPROOF_LOG.md` (1.66MB, 59 tagged entries, current through 2026-06-27) +
> `docs/kb/deltastar-464-*.md` (~150 notes). Check both before trying anything.

**⛔ Reduces to the wall (proven):** line-decoding/collinearity; BCHKS-1.12-as-budget (vacuous);
crossCell tower iteration; even-moment face; restriction/extension; Gross–Koblitz/p-adic;
theta/AFE + de Finetti; circle method; Elekes–Szabó; polynomial method/slice-rank; hyper-Kloosterman;
random-RS transfer; cosh-MGF/Bessel saddle; per-coset descent; bilinear/cube/free-prob/RMT;
tropical/BKK; Carlitz/FF-RH; LP/SDP third route; theta/ideal-lattice; Delsarte/Beurling–Selberg;
Stepanov (fully closed); antipodal-tower descent; completion sums; OSV short-Weil; band dichotomy;
10 "new-math" relocations (Terwilliger, Bourgain–Gamburd, Amice/Iwasawa, Kelley–Meka/PFR, chaining
metric-blind, …); 50-/72-/100-/140-/250-conjecture sweeps (0 survivors); **#464:** six non-period
angles (bandlimited rigidity, syzygy rank, Hasse multiplicity, agreement-set energy, dyadic coset
rigidity, line-Johnson — all = the 2-power uncertainty failure, Loukaki); three √-breaking templates
(Weil lift `m = 2^128` vacuous; curvature methods flat; Bombieri–Vinogradov length ≫ Q²);
concentration/arc framing (3 routes); D0–D5 paper gates; FHK log-correlated (killed by experiment);
EVW (killed for F_p); first-moment good-prime averaging (`E_p[W_r] ≫ Wick` — the average prime is
bad); `_RatioIncrementWickLadder` (margin decay 22→11→2.7%); I031 chaining (cosmetic); Bilu/Arakelov
& adelic & Bogolyubov (wrong direction / phase-blind / size-only); Weil explicit formula;
large-sieve positive-proportion (still deep-r energy at r ≈ 128).

**⛔ Johnson-locked:** over-determined far-line count Θ(n³); Hab25 (nothing past Johnson);
plateau-dichotomy proxy; complete-homogeneous floor; unconditional `n^{1+2.25/r}`.

**❌ REFUTED-FALSE (machine countermodels):** raw `GaussianEnergyBound` past DC crossover;
`W_{r*} = 0`; guard-free `SumsetExtremal`; support-eligible line-list capstone
(`aligned_line_lambda_ge_q`); raw field-power fiber envelope (any `B < |F|^k`); raw singleton
field-power (any `2B < |F|^k`); ambient support-ratio below `|F|·choose(n,a)`; graph-relation
budgets (tautological); raw width-four `Cd₀NonCollision` (antipodal collision; repaired mod-sign);
"ramified ⟹ floor-bad" (97 unramified yet bad); floor-bad(32) = {257} and = {97,193,257,1153}
readings (exact scanner: {97}); Gumbel-fixed-K; small-ball/Halász; bad-set Sidon; √q-completion
resonator; per-frequency localization (thickness-invariant); odd/signed thin-cancellation; additive
large sieve; fewnomial; reverse LD⟹MCA; per-codeword heavy-scalar domination (spread factor
`(n−z)/(a−z) > n/a` favors the adversary); five beat-SOTA mechanisms (multilinear k-fold,
multiplicative-energy lever, shifted-Burgess r=4 [conditional on open E₄], 2-power-Stepanov tower,
free best-effort saturating 0.9583).

**⚠️ Artifacts:** thin-Sidon r_min advantage (decays); balance-enrichment (sampling artifact —
full scans show imbalance band); worst-b "divergence" (3-point artifact; median flat); "K_eff creep"
(saturates at n=256); "m\* ~ log n" (engine direction-cap artifact; far-line m\* is LINEAR n/4−1).

**🚫 Larp / vacuous:** DFT-uncertainty at 2-powers (Loukaki proves it CANNOT hold — why the prize
fixes 2^μ); `_AntipodalPlotkinHalfCap`; `_Close27_*` tautologies; FLOOR_A2 transitivity shell;
WraparoundVariance abstract-ring restatement; N9 codim-2; toy `deltaStar_pin_mu6_dim4`.

---

## 9. The off-BGK floor — RESOLVED as obstruction-removal (the #464 verdict)

- **The object:** floor-bad(n) = primes where some adjacent 7th-type pattern is realizable
  (`rank[M_A] = rank[M_A|b_A]`); binder family `w_g = x^{3n/4} + g·x^{n/2}`. 0-dimensional /
  divisibility question, genuinely not a character sum (defect count flat in p).
- **Resolved:** floor-bad(16) = {17}, floor-bad(32) = {97} (exact validated scanners, full pattern
  enumerations); the smallest-prime characterization holds at a = 4, 5. TZ sub-quartic **12/5
  unconditional** for dyadic moduli (Siegel zero eliminated, d = 2 fixed) ⟹ every prize prime
  (`p ≈ n^4`) is floor-good, **unconditionally** — the binder obstruction is gone at every scale.
- **The meta-verdict (§16 of v2, stands):** `ε_mca` is a sup over ALL stacks; the floor object is a
  lower bound for ONE direction; **δ\*-pin ⟹ floor-good, never conversely.** The floor was the
  campaign's one "different" route; it removes an obstruction and is provably incapable of
  supplying the prize.
- **Still open here:** the uniform-in-μ characterization (Tier-1 item 4); the floor→δ\* arrow;
  and the guard fact width-four-bad ≠ floor-bad (`ne_singleton97`) — two different finite objects.
- **The conjugate-count no-go guards the whole lane:** `|N(β)| ≤ (2r)^{n/2}` (improved: `(2w)^{n/4}`)
  is exponential regardless of sparsity — only inter-conjugate phase cancellation (= BGK) beats it;
  divisibility/existence questions survive, cancellation questions don't.

---

## 10. Numerical evidence (and the proof that numerics cannot decide it)

- **Wall constant** `C = M/√(n log(p/n))` at β=4: `1.07, 1.21, 1.31, 1.49, 1.42, 1.39, 1.28, 1.33`
  (n = 8…1024 single-prime column), mean ≈ 1.285, hugging √2, **no upward drift** (~900 primes).
  Worst `M/√(2n log p)` = 0.655…0.837 (β=4) and 0.79–0.82 (β=3 high-v₂, n=512/1024) — all < 1.
- **K_eff** (DC-subtracted): peak ≈ 0.60–0.67, flat n=32→256, saturating (the early "creep" resolved).
- **GPU worst-case list** (n=64, ρ=1/8): L=0 across δ∈[0.64,0.80]; explodes only within ~0.03 of
  capacity — floor-structure supported at that octave.
- **iid-Gumbel ratio** `M/(√n·a_m)`: 0.916…1.018 (n=8…256), centered on 1.0.
- **Independence experiment (#464):** log-field autocovariance ≈ 0 at all lags (kills FHK);
  `M/√(n log m)` decreasing 1.28 → 1.12.
- **Per-level tower band:** growth 1.74/1.54/1.46 (n=16/32/64) — above √2 at small n; its asymptotic
  fate is exactly the tower form of the core.
- **Why numerics cannot decide:** the wall lives at `r ≈ 89`, `n = 2^30`; exact probing caps at
  `r ≤ 6`, `n ≤ 1024`; the distinct-γ growth law is provably undecidable below n ≥ 256; the data is
  consistent with both prize-true and BGK-tight.

---

## 11. The substrate and how to continue (everything a fresh agent needs)

### 11.1 Start here (in order)
1. **This dossier** (`docs/kb/deltastar-DOSSIER-v3-2026-07-01.md`).
2. **`ArkLib/Research/ProximityGap/LegacyWorkbench.lean`** — the compiling
   single-file Lean workspace: exact target, regime, `#check`-verified substrate, walls, closure
   contract, `▼ YOUR CONJECTURE HERE ▼` slot, and the 2026-07-01 state-of-play section.
3. **`docs/research/proximity-gap/CLAUDE.md`** (auto-loaded; `AGENTS.md` is a copy) —
   build recipe, ledger, pitfalls.
4. **`docs/research/proximity-gap/DISPROOF_LOG.md`** + `docs/kb/deltastar-464-*.md` — check before re-trying ANYTHING.
5. `docs/wiki/residual-census.md` — named-residual conventions.

### 11.2 Build (mandatory — or you clog the 16-core box)
- The cone is 1,600+ files; `lake build` traces a 3,000+-job graph and takes the build lock.
  **Never bare `lake build`.** Warm once: `scripts/pg-warm.sh`. Iterate: `scripts/pg-iterate.sh
  <file>` (~30–75s, no lock, parallel). One real `./scripts/lake-locked.sh build <module>` before
  landing (autoImplicit differs between the fast path and the real build — declare every binder).
- CI gate: `scripts/forbidden_tokens.py` (catches bodyless `opaque` and `: True` laundering) — run
  it plus the KB pipeline (`check_generated.py`, `kb/lint.py`) per batch.
- Locate declarations by THEOREM name (`grep -rln 'theorem <name>'`), never by path. Keep a /tmp
  copy of in-flight files. Probe scripts go in `scripts/probes/`; a theorem must MATCH a probe
  before you trust it.

### 11.3 The core substrate API (import, don't re-derive)
- **Bracket engine:** `mcaDeltaStar`, `le_mcaDeltaStar_of_good`, `mcaDeltaStar_le_of_bad`,
  `unique_bad_gamma_common_witness`, `JohnsonListBound`, `epsMCA_interleaved_eq`.
- **Incidence/floor:** `OpenCoreConditionalPin.WorstCaseIncidenceBounded` + `worstCaseIncidence_pin`;
  `FarCosetExplosion.epsMCA_ge_far_incidence`; `GaussPeriodParsevalFloor`;
  `_PrizeFloorOfBGK.prizeFloor_window_of_BGK_and_incidence` (incidence ⟹ δ\*-window, airtight).
- **Line-list stack (NEW #464):** `LineListReduction`, `LineListAppearanceFiber*`,
  `LineListSupportRatio*`, `LineListIncidenceMultiplicity`, `LineListSingletonDefect*`,
  `LineListCodewordSingleton*` — with exact failure scanners at every layer; the residual is
  localized to low-t fibers. The prize-facing weld `LineListMCAWeld` is re-landed; remaining
  obligations are the low-profile/list-budget inputs.
- **Floor machinery (NEW #464):** `FloorNecessaryNotSufficient`, `FloorClosureSuccessorScanner`,
  `FloorClosurePrefixConsumer`, `FloorFiniteRungUniformityBarrier`, `FloorLevelDepthPrimeScaleGate`,
  `_FloorClosureContract`, `StackMaximizerDomination`, `_FloorLinnikRungInstances`,
  `_FloorLinnikThornerZamanArrow`.
- **Canonical width-four lane (NEW #464):** `E2W4CyclotomicNonCollision`,
  `CanonicalWidthFourBadPrimeSet`, `CanonicalWidthFourConcreteTZ{64…32768}`, `SharpResultantBound`.
- **Energy + DC trio:** `_AvL2_E*ClosedForm` (E₂…E₃₃), `_CharZeroWickEnergy` /
  `DyadicEnergyK1.zeroSumCount_le_doubleFactorial_dyadic`, `MetaTheoremSecondOrderCap`,
  `DCEnergyBound`, `DCSubtractedMoment`, `DCEnergyEssential`.
- **Gauss/Paley:** `SubgroupGaussSum*`, `GeneralizedPaleyRamanujan`, `GaussPeriodMomentBound`.
- **KKH26/TZ ceiling:** `kkh26_mcaDeltaStar_le(_of_not_dvd, _of_TZ)`, `KKH26ThornerZaman.TZPrimeSupply`,
  `tzPrimeSupply_{8..64}_*`, `_KKH26s128ThornerZamanBridge`.
- **Ratio-degree gate:** `RatioMultiplicityBridge` (`badWeight_empty_of_degree_exact` +
  empty-or-singleton dichotomy), `RatioProfileDegreeObstruction`, `HighMultiplicityBadCount`.
- **Guard rails:** `SumsetExtremalityGuard`, `_FixedParameterLimitTransferGate`,
  `_PolynomialThresholdDiagonalGate`, `_SubgroupExpSumPSavingGate` (ν ≥ 1/8 at β=4),
  `_BurgessShiftHolderExponentGate`, `FoldingTransferNoGo`, `DelsarteLPNoGo`.

### 11.4 File-naming conventions (`Frontier/`)
`_` prefix = scratch/in-flight until promoted. `_Av*` = avenue attacks; `_wf*` = workflow lanes;
`_DoorIV*` = door-(iv) bricks; `_AssaultV2_*` = the 2026-06-22 assault bank; `_D0…_D5*` = paper
gates; `LineList*` = the production counting stack; `*NoGo/*REFUTED/*Vacuous` = certified dead;
`Sweep_A##`, `O###` = DISPROOF_LOG IDs; `KKH26*/GG25*/Jo26*/Hab25*/ABF26*` = per-paper groups.

### 11.5 References
| tag | id | what |
|---|---|---|
| [ABF26] | 2026/680 | the prize paper; §4.5 `mcaConjecture`, §5 LD⇒MCA |
| [KKH26] | 2026/782 | explicit bad-line ceiling |
| [Jo26] | 2026/891 | general-generator factor; curve-decodability half |
| [GG25] | 2025/2054 | curve decodability (B2) |
| Chai–Fan | 2026/858, 2026/861 | FRI above Johnson via threshold-halving (protocol side, NOT δ\*); Conjecture 7.1 |
| ceilings | 2025/2046, 2025/2010 | up-to-capacity disproofs |
| [TZ24] | arXiv:2108.10878 | Thorner–Zaman; §3 powerful-modulus, θ = 12/5 for 2^a (CONFIRMED) |
| JLR | 2601.10047 | subspace-design capacity pin (folded) |
| NT core | BGK CRMA 2006; 2003.06165; 2309.09124 (PGC); 1809.09829; 2310.15378; 2505.22059; 1303.2729 | in `docs/references/proximity-gap-paley-spectrum/` |
| #464 gates | 2606.26440 (EVW), 2512.24080, 2606.24471, 2606.27020, 2606.10242, 2606.27323, 2606.22344, 2605.15434, 2606.27075, 2606.19075 | each with a formal `_D*`/gate verdict |

### 11.6 The split goal (don't conflate)
**(A) Protocol soundness above Johnson = RESOLVED** (Chai–Fan threshold-halving, ~2× query cost —
explicitly "does not claim the zero-loss proximity gap"). **(B) δ\*/zero-loss MCA = OPEN = this
dossier's mission.** Conflating them is the standing larp hazard.

---

## 12. Honesty audit — corrections, phantom-brick resolution, what not to cite

- **✅ The 2026-07-01 phantom flags are DISCHARGED (same day): `LineListMCAWeld.lean` and
  `MomentExponentThreshold.lean` re-derived and RE-LANDED** (commits `537959141` + umbrella
  `d6dcc2cfd`), **referee-verified by a second independent session** (independent real build,
  3541 jobs, all `#print axioms` = `[propext, Classical.choice, Quot.sound]`, 0 `sorry`). The
  re-landed weld is *stronger* than the #464 claim: `mcaDeltaStar_ge_of_farLineListBudgeted` now
  carries a **proven coset dichotomy** (`mcaEvent_direction_sub_codeword_iff` +
  `farFromCode_of_forall_coset_supportEligible`: every stack either shifts to a large-zero
  direction or is genuinely far), so the near branch is localized to large-zero directions
  (`hlow`) instead of a blanket hypothesis; the far restriction is proven FORCED
  (`aligned_line_lambda_ge_q` + `not_uniform_lineListBudgeted_of_lt_card` — a mid-flight
  first draft whose floor consumer quantified over all nonvanishing directions was caught by the
  referee session as vacuous-at-prize by its own refuter, and fixed before landing; kept as
  `Frontier/LineListMCAWeldRound1.lean`). Historical record of the original flags: both were
  claimed in the #464 thread (2026-06-26) but existed in no commit — the round-4
  ephemeral-worktree failure mode. Everything else headline-claimed in the thread verifies on
  main (spot-checked: the coordinate-fiber MDS endpoint, the field-closure trichotomy,
  `not_sumsetExtremal`, `ne_singleton97`, the TZ arrow, the door-IV bricks, the singleton-defect
  layer).
- **Phantom bricks (v2 §12): RESOLVED 2026-07-01.** Dossier v2 flagged `_DstarGrowthLaw`, `_OPSingleOrbit`,
  `_DyadicRecursionDstar`, `PrizeEquivalencePin`, `FloorResonanceEnergyBridge` (+ `_S2NonSymTower`)
  as "cited as landed but absent on every branch." The files were **recovered from an unpushed
  workstation branch** (now archived at `archive/444-charzero-dyadic-rigidity`, with ~83 committed +
  ~150 uncommitted #444-era files) and **all six compile axiom-clean against 2026-07-01 main**
  (`pg-iterate` + real build; `dStar3_gt_budget`, `OP_single_orbit_refuted`,
  `symmetric_dyadic_halving`, `no_second_order_route` etc. all `[propext, Classical.choice,
  Quot.sound]`) — landed with the recovery commit, so every previously-phantom citation now
  resolves. The #444 conclusions never depended on them (they were re-founded on
  `_MomentLadderExceedsPrize` / `_EnergyRatioMonotoneReduction` / `KambireDeepBandFloor` /
  `OverdetIncidenceMaxClosedForm`), and their contents are consistent with the settled verdicts
  (off-BGK routes dead; `O_P = n/8−1`; recursion refuted). The honesty lesson is operational:
  **push before the session ends; a cited brick must be verifiable on `main` at cite time.**
- **#464-era corrections (all caught in-thread, same-day):** guard-free `SumsetExtremal` false as
  written (fixed with window guards); the support-eligible line-list capstone vacuous
  (`aligned_line_lambda_ge_q`, replaced by the far-restricted form); R2 "off-BGK" retracted
  (Johnson ∨ wall); the r≤3 ladder-cutoff retracted (no finite-r cutoff); the width-four "Theorem 2"
  self-refuted pre-landing (`ne_singleton97` guard); the worst-b divergence corrected (median flat);
  balance-enrichment was a sampling artifact; CI was silently red until `3c6918435` (bodyless
  `opaque` + `: True` laundering — the binding gate is `forbidden_tokens.py`); round-4 lanes lost a
  genuine reduction to an ephemeral worktree (keep files, not just narratives); AssaultV3/V4 banked
  ~nothing new (redundancy — the wall is mapped); `_AvDeployerFloorSeparation.lean` is a NON-COMPILED
  scaffold (honestly labeled).
- **Standing retractions from v2 (still binding):** "δ\* climbs to capacity" (artifact);
  "prize ⟺ BCHKS-1.12 tight" (vacuous); `LamLeungUnconditionalQ` proves the foundation not the Wick
  bound; the S6 Betti/Deligne brick refuted on the math; `MomentRatioPeakAtTwo` self-refuted;
  "W₄ = 0 at Fermat 65537" false (W₄ = +4480).
- **The one forbidden move:** claiming `δ* = …` is a theorem with the open input silently
  discharged. A refutation is a win; never call the core closed.

---

## 13. Bottom line

δ\* for explicit smooth-domain RS in the window interior has been reduced — two-sidedly,
axiom-cleanly, and now with an exact rational target `δ* = (1−ρ) − m*/n` — to a single open
inequality: thin-subgroup BGK/Paley √-cancellation `M(μ_n) ≤ C√(n·log(p/n))` at β ≈ 4, `n = 2^30`,
depth `r ≈ ln q`. Every elementary, second-order, off-BGK, graph-theoretic, and literature-2026
route has been eliminated **as a theorem or a formal gate**; the fixed-depth side closes
unconditionally at every scale; the off-BGK floor is resolved as unconditional obstruction-removal;
and the one counting surface wired end-to-end to the prize (the line-list weld) has its residual
localized to a concrete low-profile fiber theorem. The evidence mildly favors the floor being true.
What remains is genuinely new mathematics: the windowed extremality crux, the low-profile counting
theorem, the Hankel/Lax-pair seam, the uniform floor characterization, and the un-run di Benedetto
push — plus a proof that must use thinness load-bearingly.

**The prize is OPEN and ON-BGK. Continue here.**

---

## 14. Round log — Round 1 (#466, 2026-07-01): plan → essay → 8-lane assault, double-refereed

Plan: `deltastar-466-research-plan-round1-2026-07-01.md`. Essay (5 new machineries, each
developed to its gap or death): `deltastar-466-essay-novel-mathematics-2026-07-01.md`.
Assault: 8 lanes + 8 independent skeptics (16 agents); all verdicts CONFIRMED (severities
minor/none). DISPROOF_LOG tags `466-r1-*`.

**(A) The §12 new-phantom flags are RESOLVED.** `LineListMCAWeld` re-derived and landed —
`Frontier/LineListMCAWeldRound1.lean` (8 thms; the weld is TRUE: `explainableScalars ⊆
lineBadScalars` holds; the far-free counting bound is genuine) **plus** the refined cone-level
`LineListMCAWeld.lean` supplying the REAL floor consumer `mcaDeltaStar_ge_of_farLineListBudgeted`
and `not_uniform_lineListBudgeted_of_lt_card`, which machine-confirms the skeptic's finding that
the non-far-restricted consumer is vacuous-in-practice (aligned directions force `Λ ≥ q` — the
same vacuity mode #464 once retracted; far-restriction is necessary AND sufficient).
`MomentExponentThreshold.lean` re-derived (ℚ-valued, sharper hypotheses, r=89 anchor). Both on
main (commit `537959141`).

**(B) Three Tier-2 probes RUN and CLOSED (never run before):** anti-resonance is **b-blind**
(dilation invariance washes out every residue-class statistic; future dichotomies must classify
coset-SETS); non-backtracking/Ihara–Bass is a **deterministic monotone relabeling** (the whole
spectral-preprocessing family closes; upgrades I037); Kravchuk moment-interlacing is **weaker
than Johnson** (semicircle `1/2+√(ρ(1−ρ)) > √ρ`; moments bound max agreement from BELOW only —
countermodel; joins the second-order cap).

**(C) The Hankel/Jacobi seam (Tier-1 #3) is REFUTED-for-bounded-windows** — countermodel pair
(65617/65633: identical 4-window, 21% different k*) + the mechanism: the early window is
ensemble-deterministic, `1−q_j = c_j(n)/p` (reads p, not the instance). Kept wins: the Hankel
double-ratio anomaly detector (Fermat at moment-order 6, ~52× amplification — deployment-prime
screening candidate); the pre-turnover bulge as a structured-prime signature; the exact j=1 ramp
law. The seam survives only as global variance certification = the independence form (no shortcut).

**(D) Windowed SumsetExtremal (Tier-1 #1) — crux RELOCATED:** at n=8 the first interior level
`a = k+1` is **direction-blind** (per-direction ceiling `C(n,k+1)` with generic saturation — an
identity in ALL n, so the discrimination question only has content at depth `a ≥ k+2`); at the
boundary a=4 all 340 directions tie at 9 (search-bounded, honest). n=16 interior (a=6,7 — the
first genuinely discriminating levels) launched.

**(E) Attack #5 (Tier-1 #5) EXECUTED AND CLOSED as a route to 1/2:** infimum exponent
`θ_min(β) = 1 − 1/(2β)` (7/8 at β=4) over the whole method family; binding = CS mass floor
`T_k ≥ n^{2k}/p` at depth `k=β`; unlimited-depth ladder reproduces the prize target (circularity
exact). Iterated-BGK quantified-dead (`_BGKEffectiveHalfPlateau.lean`: saving misses by 8192×;
Cor-16 floor `2^768` vs prize `2^30`). **SIDE-DISCOVERY (live):** bilinear (3,3) + √p-DFT
finisher ⟹ `M ≤ n^{8/9+o(1)}` at β=4 — beats the campaign's 0.9583 with one FEWER external
input (good-prime conditional, dies at β=6); independently re-derived by the skeptic; round-2
formalization lane.

**(F) Essay outcomes (machine-checked where claimed):** γ₂-chaining provably degenerates to the
union bound on flat-covariance exchangeable families (`_GammaTwoDegenerationGate.lean`,
axiom-clean) — chaining is the wall, not a route around it; vertical-MSS dead at both ends
(`_VerticalMSSGate.lean`, axiom-clean: min≤average + bad mean ⟹ vacuous); the typical-prime
sieve boundary `r_cross = β` confirmed (`probe_466_tps_boundary.py`) — three independent methods
(DC-crossover, moment-exponent θ, TPS) now agree the unconditional boundary is `r ≈ β`. Open
essay proposals CMK (Christoffel edge-crowding) and SST (sparse-section transference,
dilation-on-supports) went to round 2 with explicit lone-spike / section-statistics attacks.

**Net:** two phantom flags resolved, three Tier-2 slivers closed, two Tier-1 items closed
(one relocated, one executed-dead), one SOTA-adjacent discovery (n^{8/9}) pending
formalization, three new provable targets spun off (ramp law j=2,3; first-interior-level brick;
D4 scanner). **CORE unchanged: OPEN, ON-BGK.**

## 15. Round log — Round 2 (#466, 2026-07-01): the refute pass + the seven spun threads

7 lanes + skeptics (two skeptics lost to a rate limit; their lanes re-verified by the
orchestrator: compile ✅, anchors independently reproduced by two other lanes' verifiers).
Concurrently, a second session ran a round-2B (floorbad64, h-low map, P5 referee, CMK
depth gate) — merged here. DISPROOF tags `466-r2-*`.

**(A) CMK is REFUTED — and the essay's one new closure shape dies.** The lone-spike
countermodel (certified brackets, q = 2^40…2^120): the abstract equal-atom moment problem's
sharp answer IS the raw moment bound, `C(K) = 2K(1+o(1))`; positivity + equal masses + full
moment sequences add nothing; the essay's Hermite–Christoffel constant was a computational
error; **CMK ∘ TPS dies** (the spike realizes the slack). Standing filter: any future
"positivity upgrades a lossy moment input" proposal must first beat this countermodel.
Companion gate `_R2B_CMKDepthIrreducibility.lean` (depth cannot be traded for slack).

**(B) SST is structurally clarified — no new leverage.** Orbit-constancy is PROVABLE (shift =
unit multiple ⟹ isometry): the dilation-on-supports compression is exact factor-n bookkeeping
(the SST analogue of the I031 cosmetic collapse); the essay's bare statement is FALSE at 2-power
n without the antipodal `3^k−1` correction (dyadic Lam–Leung); measured genuine char-p defect =
**identically 0** across all sections at n=16 (exhaustive, r=2,3) and n=32 (full r=2 census) —
zero events, consistent with fixed-depth cleanliness. Surviving residue (named, open): the
multiplier action `S → kS` (not an isometry) cross-orbit correlation.

**(C) The n^{8/9} discovery is FORMALIZED** — `_BilinearDFTBeat.lean` (18 declarations,
axiom-clean): the bilinear (3,3) + √p-DFT chain survives a second full adversarial re-derivation
(exhaustive b-scan verification at p=4129; the splice direction, Parseval completion with no DC
leak, and T3-squared bookkeeping all check); exponent law `θ(β) = (12+β)/18`, saving `(6−β)/18`,
dominates the landed 23/24 for β < 17/3. Named hypotheses `Leg1PopularSumset` /
`Leg2DFTFinisher`; good-prime-conditional; `isPrizeClosure := false`;
`deltaStar_determination_all_or_nothing` keeps it honest (a fixed power saving cannot move δ\*).

**(D) The Jacobi ramp law is EXACT and formalized** — `_JacobiRampDefectLaw.lean` (6 theorems):
j=1 unconditional (`1−q₁ = (n−1)/(p−1) + n/(p−1)²` — the measured law is exactly the variance),
j=2 conditional on clean `E₂`/`T₃` with the structural payoff: the j=1 defect reads p only,
while j=2 carries an n-only char-0 Bessel floor `3/(2n)`. Ensemble MEAN only; instance turnover
and j≥3 (where the char-p defect enters) stay open.

**(E) First-interior brick landed; the discriminating depth at n=16 is k+3, not k+2.**
`FirstInteriorLevelDirectionBlind.lean` (axiom-clean): a = k+1 is direction-blind with ceiling
`C(n,k+1)` (thin corollary of `KKH26CeilingMarch.scalar_eq_of_shared_tuple`). n=16 completed
runs: a=6 (depth 2) is an exact p-INDEPENDENT tie at 89 across all three primes; a=7 (depth 3)
is where spread wins. **The P5 referee audit (466b) STRENGTHENED the refutation: spread worst
≥ 21 vs monomial 9 (ratio ≥ 2.33)** — so the bounded spread-excess law at C=2 is already dead;
**C=3 is the live constant** (`_SpreadExcessLaw.lean` carries the parameterized Prop + refuter
record). Depth-separation appears driven by near-degenerate directions (self-agreement a−1).

**(F) The 2-adic/Fermat family is an ARTIFACT — the real mechanism is generalized-Fermat.**
v₂-saturation exonerated (2/34 vs 0/34 controls; C-ratio 1.0145); the true resonant family is
`p = b^(2^s)+1` with `μ_n = ±⟨B⟩` a geometric progression: **η₁ = n − c_B exactly** (7/7
verified; c₂ = 6.789). Only B=2 beats the C plateau (≈1.70 asymptotic; ONE in-window witness at
β=3.2), and the B=2 supply ENDS at F₄ = 65537 (F₅ composite). Deployment avoid-list narrowed to
generalized-Fermat B ≤ 4; BabyBear-class exonerated. Ceiling-side tool; touches no floor.

**(G) D4 scanner: the depth-4 face mirrors D3.** Anchor `W₄(65537, n=16) = +4480` reproduced
exactly (by three independent implementations across lanes); NEW unconditional fact: `D4(n)` is
FINITE for every n (norm-height `8^{n/2}`), and the n=8 window is PROVABLY D4-clean
(`8^4 = n^4`); n=16: threshold-bad empty, exactly-bad ≈ {65537}; n=32 exhaustive scan (18,452
primes) confirms the pattern (see `_out_466_d4_scanner.txt` for the exact set). The
D4-conditional `n^{7/8}` has plausible good-prime supply, but the in-tree counting comparator
is vacuous at depth 4 — formal closure needs a structure theorem for depth-4 norm divisors.

**(H) Round-2B (concurrent session):** floor-bad(32) = {97} re-verified through p = 1217 with
the NEW exact count (32 realizable patterns = ONE translation orbit); **floor-bad(64) is
UNDECIDED at feasible compute** (pattern space 2.2·10¹⁵ ≈ 10⁷ CPU-hours) — Tier-1 item 4 is now
formally in the "numerics cannot decide" regime and needs the successor THEOREM
(`CandidateListExactSuccessor`) or nothing; the h-low map + `_R2B_LargeZeroWitnessSplit.lean`
advance the weld's near-branch; the referee vacuity theorem
(`not_uniform_lineListBudgeted_of_lt_card` consumer shape) landed.

**Survivor list after round 2 (the §6 re-rank):** ① line-list low-profile obligations
(`_LowProfileFiberBound` + `LargeZeroWitnessSplit` narrow them; the weld consumer is real) —
now clearly the primary open surface; ② the **bounded spread-excess law at C=3**
(`_SpreadExcessLaw.SpreadExcessLaw`, parameterized, refutable — the replacement for the dead
windowed SumsetExtremal); ③ uniform-in-μ floor-bad = the successor-theorem-or-nothing regime;
④ the SST multiplier-action residue; ⑤ the D4 structure theorem (payoff 7/8); ⑥ ramp law j=3
(first mean-ramp p-vs-n crossover); ⑦ the GF-ceiling brick (elementary, bankable). Dead this
round: CMK, CMK∘TPS, 2-adic-family, naive SST. **CORE unchanged: OPEN, ON-BGK.**

## 16. Round log — Rounds 4–6 (#466, 2026-07-01/02): the open-angle sweep, the deployment certificates, and the novel-mathematics round

Multi-agent workflows (Fable + Opus, ~90 agents), each verdict double-refereed. DISPROOF tags
`466-r4-*`/`466-r5-*`/`466-r6-*`.

**(A) Every remaining Tier-2/Tier-3 avenue DECIDED.** D2 Rogers–Siegel lower tail = **CONCENTRATION**
(`_D2LowerTailConcentrationGate.lean`; x ∈ [1.10,1.22]/[1.13,1.39] over ALL window primes at
n=16/32, strictly tighter than iid Gumbel; no anomaly class — the ∃-form lever is dead). Tsang
level-splitting = nothing to split (all excess is level-0/archimedean; generic wraparound
identically zero to r≤6/4). I031 tail = cosmetic (union-over-cosets ≡ the quotient moment bound
exactly, 9e-16 — the entropy reduction cancels at BOTH inputs; I031 fully closed). Mixed-topfit =
UNSAT at every prize shape (`MixedTopFitBudgetIncompatibility.lean`, 420/420, refereed — the
low-profile split is MANDATORY). Second-witness/multiplicity floor = REFUTED (`_SecondWitnessFloor.lean`
— extremal far lines force ALL bad scalars to be unique-witness singletons). Function-field model =
null (Carlitz analogue ~ random subspaces; Weil vacuous at q=2 the same way — F_q[t] is 0-dimensional too).

**(B) Deployment certificates — the wall at PRODUCTION scale.** BabyBear (`p = 15·2^27+1`, n=2²⁷,
f=15): exact-integer period-matrix certificate gives **M/√(n log(p/n)) = 1.304**, INSIDE the
measured [1.07,1.49] band, two octaves beyond all prior data (n≤1024); Parseval anchor
|S₂/(p−n)−1| = 2e-16. No-divergence confirmed at 2²⁷. (`deltastar-466-deployment-certificates.md`.)

**(C) D4 depth-4 face DIVERGES from D3** (exhaustive n=32, 13,319 primes; anchor W₄(65537,16)=+4480
reproduced): n=8 provably D4-clean (norm-height 8⁴=n⁴), n=16 0 K-bad, **n=32 92 K-bad in-window**
(max W₄/K-margin ratio 2.14). The bilinear n^{7/8} route's T4=O(n⁴) good-prime supply is NOT free
at n=32 — it needs a genuine depth-4 divisor structure theorem excluding the structured K-bad set;
the n^{8/9} (T3) route is unaffected. New exact value E₄⁰(32)=90,889,120.

**(D) The coset-SET language FOUND** (`deltastar-466-w8-*`): coarse arc-concentration functionals
(quarter-arc discrepancy, L2 arc energy) predict |η_b| and near-extremize at the worst coset —
the correct vocabulary for any future dichotomy, upgrading the round-1 residue-blindness kill from
"residues of b don't classify" to "coset-SET arc concentration does."

**(E) The novel-mathematics round — SEVEN out-of-distribution complete-proof attempts, all
developed to exact deaths, each a new standing filter.** Each proposer wrote a complete chain with
prize-point constants; two orthogonal refuters (arithmetic-vacuity + structural-reduction) and a
judge adjudicated. Verdicts:
- **N1 theta/cusp** (REDUCES_TO_WALL): the wraparound-lattice θ = Eisenstein + cusp, but the
  Eisenstein slot provably holds the VOLUME term (off by 10^{3·10⁹}), the Wick term is a
  weight-n/4 theta invisible to the weight-n/2 main-term slot, and the cusp Deligne transfer costs
  (2r)^{n/4} = the norm-height wall in automorphic clothing. FILTER: any weight-n/2 automorphic
  main-term proposal misfiles the Wick term.
- **N2 Weil-representation** (exact dictionary; the thin orbit stays an incomplete sum),
  **N3 homogeneous dynamics** (three sub-routes die on exact arithmetic — the Hecke union tax
  beats the τ-spectral gap; no dynamics in S at fixed p),
  **N5 SoS duality** (SELF-REFUTATION-WITH-STRUCTURE: the lone-spike measure IS a valid
  pseudo-distribution ⟹ the wall is an SoS lower bound; enumerates which techniques remain
  SoS-unrepresentable — dyadic induction, integrality, entropy compression),
  **N6 Shmerkin/Hochman entropy flattening** (triple relocation onto the wall).
- **N4 Lee–Yang / period-polynomial roots** (REDUCES_TO_WALL, dies TWICE): M = house of the Gauss
  period polynomial P_m; the Fujiwara max-form root bound binds at k=2 → √(2p) (worse than
  Johnson), and shallow-weighted real-rootedness tests are blind to the lone spike (the
  root-location twin of the CMK moment death).
- **N7 free-synthesis / Gauss-sum-phase dual** (REDUCES_TO_WALL, unitarily): the dual η ↔ g map is
  a unitary DFT and |g(χ)| = √p is flat, so M is a functional purely of the phases arg g(χ); the
  one new lever — Stickelberger/Gross–Koblitz p-adic data — is ARCHIMEDEAN-BLIND; the required
  argument-equidistribution is unitarily equivalent to the prize. FILTER: any p-adic/Stickelberger/
  Gross–Koblitz/Jacobi-sum/Iwasawa-only lever is phase-blind and cannot bound the house.

**Net (rounds 4–6):** ~20 axiom-clean bricks + ~18 DISPROOF entries; every Tier-2/Tier-3 avenue and
every OOD complete-proof route is now decided with a countermodel, exact identity, or standing
filter. **CORE unchanged: OPEN, ON-BGK.**

## 17. Round log — Round 7 (#466, 2026-07-02, Opus): the line-list weld CLOSURE ROUTE is closed

11 Opus lanes, double-refereed. DISPROOF tags `466-r7-*`.

**⛔ THE HEADLINE: the pure-coding-theory closure route is EXHAUSTED.** The line-list weld
(`mcaDeltaStar_ge_of_farLineListBudgeted`) reduces the δ\* floor to a far-line list budget; the
budget was to be certified through the fiber-counting stack. Its three successive sub-obligations
are now ALL refuted: mixed-topfit (`466-r2`, UNSAT at every prize shape), second-witness floor
(`466-r4`, all-singleton), and now — the last hope — the **z-COUPLED low-profile sum**
(`466-r7-lowprofile-coupled-carries-q`, `_LowProfileFiberCoupled.lean` axiom-clean countermodel):
it carries a q-power because `choose(z,t)` explodes (coup/true ratio 715× at n=16) **at the t≥k
MDS strata where D=1 is already proven** — so no low-profile fiber theorem can rescue it;
`choose(z,t)` is the killer, not `D(t)`. **Consequence:** the weld stays a valid *reduction*, but
the budget provably cannot be certified through the counting stack — the route that avoided the
analytic wall is closed, pushing everything back onto BGK/Paley.

**The surviving open surface, re-ranked after round 7:**
- **The floor successor as an ARITHMETIC theorem** (`466-r7-floor-successor-is-a-norm`, the round's
  most promising residue): the combinatorial 16→32 lift is REFUTED (orbit count 10→1), but the
  smallest-prime mechanism is DISCOVERED — **bad prime ⟺ p | Norm(β)**, β the fixed obstruction
  algebraic integer, Norm the cyclotomic resultant (char-0, p-independent). The floor successor is
  a resultant-divisibility question — the same 0-dimensional height object as the width-four/D3
  lane — not a pattern map. This *terminates at a theorem*, not the wall.
- **The D4 depth-4 divisor structure theorem** (from §16 C: n=32 has 92 in-window K-bad primes) —
  needed for the n^{7/8} bilinear route; the n^{8/9} route is unaffected.
- **The coset-SET arc-concentration language** (§16 D) — the correct vocabulary, no bound yet.
- **The analytic wall itself** — the DC-subtracted char-p Wick bound at depth r ≈ ln q.

**Also landed (all axiom-clean):** `_JacobiRampDefectLawJ3.lean` (j=3 ramp law — the char-0 floor
`F_3 = (18n−31)/(3n(2n−3)) ≈ 3/n` is DOUBLE the j=2 floor `3/(2n)`: the char-0 floor GROWS with
depth; + the `j*(n,p)` crossover characterization, the first quantitative statement of WHERE the
char-p defect enters the Jacobi window); `_SSTMultiplierAntipode.lean` (SST fully closed — the
multiplier action S→kS is a Galois twist `L_{kS}(h)=L_S(h^k)`, shares sparse-count but NOT the
transference quantity λ₁*); `_SpreadExcessLaw.lean` (the spread "excess" is an
elevated-self-agreement `agreemax=a−1` artifact, not spreadness — monomial baseline robustly 9,
spread 21 at n=16 a=7); `_GFCeilingInstance65537.lean` (|η₁| > 2√n at F₄, out-of-window β=3.2 —
docstring corrected to make NO in-window claim; re-confirms the round-2 GF mechanism); three
Mathlib-API-drift repairs.

**#313 Binius closeout:** math residuals done (4/4), but the cone is BUILD-RED — blocked on a
substrate `iteratedQuotientMap` API migration landed after the audit (all errors are index/API
drift, zero `sorry`). Kept OPEN with the honest status; per-site fix list in
`docs/kb/binius-313-closeout-2026-07-02.md`.

**CORE unchanged: OPEN, ON-BGK. The campaign has now closed every route that terminates anywhere
BUT the wall — except the floor-successor-as-norm, which terminates at a cyclotomic-resultant
divisibility (a genuine, non-wall theorem target).**

## 18. Round log — Round 8 (#466, 2026-07-02, Opus): the floor-successor sharpened; the D4 n^{7/8} route killed

3 lanes, double-refereed (all verifiers severity none). DISPROOF tags `466-r8-*`.

**(A) The floor-successor-as-norm is SHARPENED to a precise uniform conjecture — its shortcut
refuted.** The round-7 mechanism is verified exactly (independent Z[ζ_n] Bareiss recomputation):
floor-bad ⟺ `p | N(A) = Res(V_A, Φ_n)` (char-0, p-independent). n=16: N=2312=2³·17²; n=32: the
three orbit-rep norms have unique ≡1-mod-n factor = p_min(n) (17, 97). Germ landed axiom-clean
(`_FloorSuccessorNorm.lean`: `floorObstructionNorm_forces_pmin_{16,32}` — p prime ∧ p%n=1 ∧ p|R_n
→ p=p_min). **The "one canonical resultant resolves floor-bad(64)" shortcut is REFUTED** — the norm
is genuinely pattern-dependent; at n=64 the ≡1-mod-64 factor sets of the seven canonical
obstruction norms have EMPTY intersection, so no single char-0 resultant collapses the 2.2×10¹⁵
search and floor-bad(64) stays compute-hard. **The surviving non-wall target, now precise: the
uniform conjecture "unique ≡1-mod-n prime factor of R_n = p_min(n)" (verified n=16, 32).**

**(B) The D4 depth-4 n^{7/8} route is DEAD (decisive negative).** Census of all 92 in-window K-bad
primes at n=32 (exhaustive): they are ARITHMETICALLY GENERIC — 0 generalized-Fermat, 0 high-v₂,
47/92 at the minimal v₂=5 with a single-large-prime cofactor, spanning the whole window to
β=4.394. Countermodel: p=1391393=2⁵·43481 (43481 prime — the most generic form for p≡1 mod 32, yet
K-bad). No divisor structure theorem exists at depth 4, so the bilinear n^{7/8} route's T4=O(n⁴)
good-prime supply fails on positive-density generic K-badness. `_D4NormHeightFinite.lean` records
the unconditional finiteness (the `8^{n/2}` norm-height cutoff). **The n^{8/9} (T3) route is
UNAFFECTED** — it remains the best good-prime-conditional SOTA-closeness. (DISPROOF
`466-r8-d4-kbad-generic-no-structure-theorem`.)

**(C) B2 curve-decodability:** `_B2ExplainingCurveList.lean` axiom-clean and landed (a real bug
fixed); the structured/weld pair is code-complete, blocked only on the GG25 dependency build.

**THE STATE after 8 rounds.** Every Tier-1/2/3 avenue, all seven OOD complete-proof chains, and the
entire line-list closure route are decided. Two surviving open surfaces: (1) the uniform
floor-successor resultant conjecture (a *non-wall* target); (2) the analytic BGK/Paley wall.

## 19. Round log — Round 9 (#466, 2026-07-03, Opus): the LAST non-wall target refuted; the campaign converges to ONE open surface

6 lanes (4 floor-successor + 2 wall), double-refereed. DISPROOF `466-fs1/fs2/w1/w2-*`. This round
attacked both surviving targets directly and closed the first outright.

**⛔ (A) THE UNIFORM FLOOR-SUCCESSOR CONJECTURE IS FALSE (FS1, the decisive result).** The
conjecture floor-bad(n) = {p_min(n)} — true at n=16 ({17}) and n=32 ({97}) — is **REFUTED at
n=64: floor-bad(64) does NOT contain p_min = 193.** A COMPLETE scan of the entire adjacent-7th-type
pattern family (the whole ≈2.2×10¹⁵ family up to the exact Z/16 translation symmetry; 2012s/11
cores) found ZERO realizable patterns at p=193. The least-prime law is an n=16/32 **coincidence,
not a theorem**; the off-BGK floor route via a uniform successor law is CLOSED. This was enabled by
a NEW axiom-clean theorem — `_FloorComplementReform.lean` (real lake build): a pattern is
floor-realizable at p IFF its complement polynomial `Q_B` has vanishing coefficients at the middle
degrees `[n/8+1, n/4−1]`, which turns the scanner's degree-`5n/8` remainder test into a 7-coefficient
condition and enables a meet-in-the-middle that replaces the raw scan. **Completeness is PROVABLE**
(the Z/16 rotation-canonicalization is exhaustive, verified two ways + positive/negative controls +
an independent RREF algorithm agreeing on 0 — verifier severity none). floor-bad(64) over the full
window [193, 64⁴] is left open, but if nonempty it is NOT governed by a uniform law. (This does not
change §16 A: the off-BGK floor was already necessary-not-sufficient — δ\*-pin ⟹ floor-good, never
conversely.)

**(B) The floor-successor program, fully mapped.** FS2 (refuted, `_FloorPackingDensityRefuted.lean`):
the packing/density germ is dead — floor-badness is a sharp resultant-divisibility coincidence, not
metric density (min-gap = 1 at both floor-bad and floor-good primes; density inversion
`512/7681 < 256/769`). FS3 (partial): the resultant HEIGHT `2^{O(n log n)}` provably cannot force
the common factor = p_min — the conjecture is irreducible to a height bound; but
`_FloorSuccessorTZBridge.lean` (axiom-clean) wires the confirmed TZ 12/5 result to the floor closure
so the entire off-BGK floor rests on ONE named conjecture (now known to fail the clean form at n=64).
FS4 (partial, `_FloorSuccessorResultantBridge.lean`, axiom-clean): the realizability ⟹
resultant-divisibility bridge is machine-checked (reusing the width-four `CyclotomicResultantBound`
machinery).

**(C) The wall, sharpened to its cleanest form.** W1 (decided, `_WallBetaPlusOneLocalization.lean`,
axiom-clean, non-circular): the first unproven rung r = β+1 is ALREADY the wall. The exact split
`E_r^(p) = E_∞ + W_r` and `A_r ≤ Wick ⟺ WraparoundBelowDC := (W_r ≤ n^{2r}/p)`; the signed-cancellation
idea is REFUTED (`W_r` is a nonnegative count — nothing to cancel; the observed negative excess IS
the unsigned inequality whose proof is the wall). **The wall is now pinned to an exact scalar**: at
the prize (n=2³⁰, β=4, r=5) it demands `W_r` match its DC mean to relative precision `2^{−47}` — a
genuine √-cancellation statement, the sharpest possible localization of the open core. W2 (decided,
`_WallNewEnergyExhaustion.lean`, 19 decls): the exact-μ_n-energy exponent axis is EXHAUSTED — no beat
past `n^{8/9}` good-prime or `n^{1−o(1)}` unconditional (multiplicative energy `n³` enters only via
sum-product to the additive; T₄/T₆ reduce to the swept trilinear; the character 2nd moment is the
Parseval √n floor).

**═══ THE FINAL STATE after 9 rounds ═══**
**The surviving open surface is EXACTLY ONE object: the analytic BGK/Paley wall** — now reduced to
its cleanest form, the exact √-cancellation `W_r ≤ n^{2r}/p` of the wraparound below its DC mean at
r = β+1 (equivalently the DC-subtracted char-p Wick bound `A_r ≤ K^r(2r−1)‼·n^r` at depth
`r ≈ ln q`), the recognized ≈25-year-open thin-2-power square-root-cancellation problem. **Every
other route** — every Tier-1/2/3 lever, all seven OOD complete-proof chains, the entire line-list
closure route, and the floor-successor — **is decided, each with a countermodel, exact identity, or
standing filter.** The prize is a single, precisely-stated open inequality with a completely mapped
no-go landscape. **CORE OPEN, ON-BGK. No fabricated closure.**

<sub>🤖 Consolidated 2026-07-01 by Claude (Fable 5) from the full #464 record (dossier v2 + 179
comments, three independent digests), the in-tree substrate, the recovered #444 workstation branch,
and independent re-verification. No fabricated closure; the core is carried as a named open
`Prop`.</sub>

---

## 20. Round log — Round 10 (#466, 2026-07-04, Fable): two genuinely-new wall angles + a fresh literature sweep — all confirm the surface is exactly one object

Plan: `deltastar-466-research-plan-round10-2026-07-04.md`. Essay:
`deltastar-466-essay-round10-2026-07-04.md`. 3 lanes + 3 adversarial skeptics (7 agents), all verdicts
CONFIRMED (severity minor). DISPROOF tags `466-r10-*`. This round attacked the LAST surface (the wall
`W_r ≤ n^{2r}/p` at `r = β+1`) from two machineries checked absent from the 18k-line dead ledger, plus a
2024–2026 sweep. **All three confirm: the wall stands, one object.**

**(A) Automatic-sequence / substitutive Fourier analysis — REFUTED, but with a NEW observation.** The
dyadic-root phase sequence `k ↦ e_p(b·ζ^k)` (2-adic digits of `k ∈ Z/2^μ`; Allouche–Shallit /
Byszewski–Konieczny–Müllner Gowers-norm machinery). **New, previously-unrecorded fact:** the wraparound
solution set IS genuinely 2-adic-digit **structured** (pairwise-valuation `v₂(kᵢ−kⱼ)` deviates from the
digit-uniform null with χ²/dof in the hundreds–thousands; single-exponent popcount *exactly* uniform ⟹
structure is JOINT not marginal) and is **not dilation-closed** (only `u=1` fixes the wrap set) — so it
is NOT b-blind in the naive C1 sense. It dies three machine-checked ways anyway: (i) **count-neutral /
b-summed** — the wrap set is the equal-sum locus, on which the character weight `χ_b(0)=1` for every `b`,
so the structure is a property of the b-summed moment `E_r` and `W_r` already sits at/below its
digit-uniform DC mean (`W_r/DC ∈ [0.13, 0.98]`), no total to save; (ii) **sign-unstable in p** (the
deviation flips direction across primes, no fixed Gowers bias); (iii) **no μ-uniform automaton** (the
2-kernel base `ζ^{2^i}` has multiplicative order `n/2^i` shrinking to 1, so automatic-sequence
asymptotics do not apply — reconfirms [wf-NC/NC1]). Brick `_LaneAAutomaticBBlind.lean` (axiom-clean:
`char_weight_trivial_on_solset`, `solset_count_is_b_summed`). Probe `probe_466r10_automatic.py` (exact
enumeration, tuple-validated; skeptic re-derived every number via a disjoint char-0 convention).

**(B) Transfer-operator / dynamical-zeta spectral gap — REFUTED as GAUGE.** The doubling-map `x↦x²`
transfer operator on the dyadic tower, designed to beat the refuted naive √2-descent via a spectral gap.
Every operator invariant factors through the coset-invariant magnitude multiset `{‖η_b‖}`, whose
invariants are its power sums = the raw energy/moment ladder — so the spectrum is a reparameterization of
the moments (the `todaTurnover_not_determined_by_invariants` gauge shape), and its leading eigenvalue is a
bounded transient → the √2 mean-field rate forced by `M ~ √(n log m)` at fixed `log m` (regime-mute,
cannot separate prize-true from BGK-tight). Gauge test passed (same low moments ⟹ same spectrum). Brick
`_B_TransferOperatorGauge.lean` (4 axiom-clean thms). KB `deltastar-466-r10-laneB-*`.

**(C) Literature 2024–2026 — CLEAR (zero survivors).** Every genuinely-new √-cancellation result lives on
a structure the prize object lacks (Burgess intervals, function fields `F_q[t]`, the `p^{1/3}` energy
floor, non-abelian Bourgain–Gamburd); the closest hit (Kunisky) is index-2 and conjectural. The
BGK-only-survivor foreclosure ledger is unbroken through 2026-07. KB `deltastar-466-r10-laneC-*`.

**═══ STATE after 10 rounds ═══** Unchanged and reconfirmed from a new direction: **the surviving open
surface is EXACTLY ONE object, the wall `W_r ≤ n^{2r}/p` at `r = β+1`.** Both new machineries collapse to
the *same* cause the Meta-Theorem names (b-summed / gauge second-order data). **The one honest Round-11
candidate** is a genuine sub-question of the wall, not a new route: `JointPhaseFieldStructure` — does the
**joint** `(η_b, η_{ζb})` phase field carry b-sensitive information at deep `r` that is invisible to every
marginal-magnitude / moment functional? Round-10 lanes found the adjacent-coset joint *marginal-determined
at r=2*; a round is warranted only if a deep-`r` joint statistic can be exhibited that is (a) not a
function of the moment ladder and (b) b-sensitive. If it too collapses, that is another clean refutation —
the expected outcome for this wall. **CORE OPEN, ON-BGK. No fabricated closure.**

---

## 21. Round log — Round 11 (#466, 2026-07-04, Fable): the last sub-thread closed; the no-go cartography is COMPLETE

Plan: attack the ONE sub-thread round 10 declined to foreclose (`JointPhaseFieldStructure`) + a
completeness scout stress-testing the Tetrachotomy. Essay: `deltastar-466-essay-round11-2026-07-04.md`.
2 lanes + 2 adversarial skeptics (5 agents), both verdicts CONFIRMED (severity minor). DISPROOF `466-r11-*`.

**(A) JointPhaseFieldStructure — REFUTED, COLLAPSES at ALL depths (the last sub-thread closed).** The joint
two-frequency tower field `(η_b, η_{ζb})` — the two tower half-periods `A_b = η_b(μ_{n/2})`,
`B_b = η_{ζb}(μ_{n/2})`, `A_b + B_b = η_b(μ_n)` — is **exactly collinear** for every coset
(`max_b |sin(arg B_b − arg A_b)| < 3·10⁻¹¹`, n=8/16/32, ≥2 primes, full coset scan), because the index sets
are negation-closed for `4|n` (periods real up to a global phase — the logged `eta_real_of_neg_closed` /
[door-iv-common-ray-coherence] fact, here upgraded from the worst `b*` to ALL `b` and from `r=2` to ALL `r`).
Collinearity ⟹ the joint is 1-real-dimensional per coset; its only phase content is a sign bit
`s_b = (|η_b|²−|A_b|²−|B_b|²)/(2|A_b||B_b|)` **algebraic in the three magnitudes** (0 mismatches over
500–33 000 cosets/prime), so the joint reconstructs from `(|η_b|,|A_b|,|B_b|)` and every joint moment is a
symmetric function of the magnitude multiset = the moment ladder (**gauge**). The apparent "joint-vs-marginal
gap grows with r" is the trivial `||a|±|b|| vs √(a²+b²)` magnitude arithmetic with `s` fixed algebraically —
zero residual phase at any depth. This upgrades `[doorIV-joint-field-white]` from `r=2` to all `r`: per coset
the problem is 1-real-dimensional, so no depth admits a second-order-transcendent phase invariant. Brick
`_JointPhaseCollinearGauge.lean` (5 axiom-clean thms; real build 3311 jobs). Skeptic re-ran the probe
(0/33 000 mismatches), pg-iterated the brick, and independently confirmed `A_b` real to `1e-15` — a robust
rediscovery of a logged reality fact, not a delicate signal.

**(B) Completeness scout — the TETRACHOTOMY HOLDS (no fifth door).** Systematic stress-test of the "no fifth
door" claim across model-theoretic/o-minimal, condensed/perfectoid/prismatic/p-adic-Hodge, motivic/
determinantal, operator-algebraic/free-probability, random-matrix-universality-beyond-moments,
information-theoretic. Zero survivors — the campaign had already run a T01–T25 sweep (24 escape-theorems in 5
clusters) + 84 prior escapes, all dead. **Unifying category obstruction** (the deep reason): every p-adic /
cohomological / model-theoretic / spectral-invariant functor lands in a target with NO archimedean place (or
a signed/mean-zero object), whereas `W_r` is an **unsigned archimedean modulus** — so each candidate
sign-reverses, rank-collapses to the rank-`n` second moment, or needs an even moment, landing back in doors
(i)/(iii)/(iv). The naive third-order avatar `T3 = η_b²·conj(η_{ζb})` collapses even more cleanly:
`|T3| = |η_b|²·|η_{ζb}|` identically (magnitude = marginal product), only a mean-zero sign that cancels under
the coset sum.

**═══ THE CARTOGRAPHY IS COMPLETE (state after 11 rounds) ═══** With `JointPhaseFieldStructure` closed on
both its magnitude and phase faces, **no live sub-thread remains.** The surviving open surface is still
EXACTLY ONE object — the wall `W_r ≤ n^{2r}/p` at `r = β+1` — now the **sole irreducible open core**, with
every other approach (every Tier-1/2/3 lever, all seven OOD complete-proof chains, the line-list closure
route, the floor-successor, both round-10 machineries, and now the joint-phase sub-thread + the entire
fifth-door class) **decided, each with a countermodel, exact identity, or standing filter.** The final
refutable residue `UnsignedJointInvariant` ("there exists a b-sensitive UNSIGNED joint functional at prize
depth not a function of the `|η_b|`-multiset") is stated as the negation of the last conceivable escape;
round-11 data supports the standing conjecture that no such object exists (a "universal b-summed collapse").
**CORE OPEN, ON-BGK. No fabricated closure.** The campaign's product is a complete, machine-checked
cartography reducing a $1M grand challenge to one precisely-stated ≈25-year-open analytic inequality, with
route-elimination as theorems and every conceivable escape decided.

---

## 22. Round log — Round 12 (#466, 2026-07-04, Fable): the frontal assault ON the wall + the machine-checked CAPSTONE

After 11 rounds the cartography was complete (every escape decided). Round 12 does the two things the
elimination campaign never did: a **frontal attempt ON the wall itself** (not an escape route) and the
**machine-checked capstone** localizing the prize to one named Prop. Essay:
`deltastar-466-essay-round12-2026-07-04.md`. 2 lanes + 2 adversarial skeptics (5 agents); Lane F severity
**none**, Lane K severity minor. DISPROOF `466-r12-*`. Neither closes the wall — honestly.

**(F) Frontal norm/conjugate-count assault — REDUCES-TO-WALL, at an exact-finite step.** `W_r` is exactly the
count of sparse ±1 sums `α = Σεᵢhᵢ` of `2r` n-th roots with `p | N(α)`, `α ≠ 0` (identity: `p` splits
completely, so `α ≡ 0 mod 𝔭` with `α ≠ 0 ⟺ p | N(α)`; probe-validated exact at n=8). The one unconditional
magnitude tool — `|N(α)| ≤ (2r)^{n/2}` (in-tree `abs_norm_sum_rootsOfUnity_le`) — proves `W_r = 0` exactly
where `(2r)^{n/2} < p` (the conjugate gate `no_wraparound_at_depth`). **New landed content**
(`_FrontalConjugateGateCollapse.lean`, 4 axiom-clean thms, real build): at the prize `p = n^4` the gate is
**vacuous** — `gate_vacuous_at_prize` proves `(2r)^{n/2} ≥ p` for every `r ≥ 1` once `n ≥ 64` (since
`n^4 < 2^{n/2}`, even crossover at n=44; dyadic fails at 32, holds at 64), so the sole unconditional tool
certifies `W_r = 0` at NO rung on `[1, β+1]`. This sharpens the prior asymptotic `threshold_lt_saddle` to an
exact finite prize-point boundary. The residual is precisely the un-gated `WraparoundBelowDC` (the wall,
unchanged); a magnitude-only argument cannot enter it because `|N| = ∏|σ|` can exceed `p` with every
`|σ(α)| ≤ 2r` small — bounding the count of large-norm p-divisible sparse sums needs inter-conjugate PHASE
cancellation = BGK. Empirically the wall HOLDS at every measured post-onset rung (`W_r/(n^{2r}/p) ∈
[0.007, 0.615] < 1`, n=8/16/32, ≥2 primes, β=4).

**(K) The machine-checked capstone — CAPSTONE-PARTIAL.** `_WallCapstone.lean` (3 axiom-clean thms; skeptic
independently pg-iterated and verified every cited link is a real in-tree theorem faithfully applied — no
laundering) states the wall as ONE named Prop `WallHolds G := ∀ r, DCEnergyBound G r` (the ∀-r closure of
W1's `WraparoundBelowDC`, the wall verbatim) and proves: `charSum_of_wallHolds` (WallHolds ⟹ the
per-frequency sup-norm bound — the wall's whole analytic payload, DERIVED); `deltaStar_floor_of_charSumBound_of_budget`;
and the composite `wall_capstone` (a conjunction, so WallHolds is genuinely load-bearing). **The prize
localizes to `WallHolds ∧ RealizedIncidenceBudget`**, machine-checked, where `RealizedIncidenceBudget` is ONE
explicitly-named glue (the M→δ* far-coset law + naive incidence budget) that the wall does not supply, is
vacuous at the prize budget for nonzero B, and needs the open `√q·B` cancellation (Paley/BCHKS-1.12) — flagged,
NOT discharged; the moment-order optimization is passed as a parameter.

**═══ CARTOGRAPHY CAPSTONED (state after 12 rounds) ═══** The sole open core is a single named `Prop`
(`WallHolds`); the frontal magnitude route is machine-certified to bottom out exactly on it
(`gate_vacuous_at_prize`); and a compiled certificate (`wall_capstone`) localizes the prize onto it modulo one
honestly-named, prize-vacuous glue that is itself the recognized open `√q·B` cancellation. The wall is **not**
claimed closed — it remains genuine ≈25-year-open analytic number theory (square-root cancellation for thin
2-power subgroups; best proven at β=4 is BGK `n^{1−o(1)}`). **CORE OPEN, ON-BGK. No fabricated closure.**

---

## 23. Round log — Round 13 (#466, 2026-07-04, Fable): the capstone tightened — moment-order parameter removed, and the core is TWO distinct inputs (not one)

Round 12 left `CAPSTONE-PARTIAL` with two soft spots: (a) the moment-order optimization was an un-formalized
parameter, and (b) it was open whether the second conjunct is genuinely distinct from the wall. Round 13 settles
both. Essay: `deltastar-466-essay-round13-2026-07-04.md`. 2 lanes + 2 adversarial skeptics (5 agents); both
lanes independently reached **WORLD-II**, skeptics CONFIRMED (severity minor). DISPROOF `466-r13-*`.

**(M) The moment-order optimization is now AXIOM-CLEAN — caveat (a) discharged.** `_MomentOptimizedSupNorm.lean`
(real build 3320 jobs, 9 axiom-clean thms) proves `WallHolds G ∧ q≥e ⟹ ∀ b≠0, ‖η_b‖ ≤ √(2e·n·(ln q+1))`
directly from the DC-subtracted wall — the new Stirling-free arithmetic `(2r−1)‼ ≤ (2r)^r` (for Mathlib's
`Nat.doubleFactorial`) + the saddle `q^{1/r} ≤ e` at `r=⌈ln q⌉`. `_MomentWallWiringCheck.lean`'s
`wall_capstone_moment_closed` machine-verifies it composes into `wall_capstone`'s `B` slot (the two `WallHolds`
defs are definitionally equal — no glue lemma), so **the wall now supplies its own optimized sup-norm `B`, with
no free parameter.** (The crude Lean constant `√(2e)≈2.33` over-estimates the probe-measured sharp `≈1.43`;
non-load-bearing numeric.)

**(R) The core is TWO distinct open inputs, not one — the crux settled WORLD-II.** The wall's entire analytic
payload is the sup-norm `M = max_b ‖η_b‖` (lane M derives it from `WallHolds`). Round 13 proves `M` is
**necessary but not sufficient**: the machine-checked second-moment identity
`∑_{s₀} ‖I_H(s₀)‖² = q·∑_{b∈H} ‖η_b‖²` (`_R13HyperplaneSecondMoment.lean`, axiom-clean, pure additive-character
orthogonality) shows `M` controls only the **s₀-average** of the signed hyperplane incidence
`I_H(s₀) = ∑_{b∈H} conj(η_b)ψ(b·s₀)` (giving `‖I_H‖ ≤ √|H|·M` on average) — while the far-coset adversary picks
the **worst** `s₀` (which reaches the diagonal Gauss-period `|H|·M`-scale), and a **same-moduli two-spectra
witness** (identical `{‖η_b‖}` hence identical `M`, worst-case incidence differing by `√|H|`; probe, rel-diff
`2e-16` on the identity) proves the worst-case `√q·B` cancellation is **provably not a function of `M`**. So the
prize localizes to **`WallHolds ∧ HyperplaneCancellation`** — two genuinely distinct open Props: (1) `WallHolds`,
the moment/energy (Wick) bound = BGK proper, phase-blind; (2) `HyperplaneCancellation`, the worst-case
per-frequency √q·B cancellation = **BCHKS Conjecture 1.12**, a phase-correlation statement. The first does not
imply the second. This makes rigorous and machine-checks the two-input structure already implicit in
`CharSumDeltaStarBridge.lean`'s docstring, and **refines the §0/§2 "one inequality `M`" framing**: `M` (the
moment face) is one of two irreducible inputs.

> **REFINEMENT TO §0/§2 (honest correction, 2026-07-04):** the earlier TL;DR "the prize is ONE inequality
> `M ≤ C√(n log)`" is the *moment face* only. Round 13 machine-checks that `M` bounds just the **average**
> hyperplane incidence; the δ\*-floor also needs the **worst-case** `√q·B` cancellation (BCHKS-1.12), which is a
> distinct phase-correlation input not implied by any moment/energy bound. The core is **two** inputs: the Wick
> bound `WallHolds` (⟹ `M`) **and** `HyperplaneCancellation`. Both are open; both are ON-BGK (BCHKS-1.12 is the
> `√q`-cancellation form of the Paley-graph problem). Modeling caveat: the in-tree `V=F` syndrome hyperplane is
> degenerate (`{b:b·s₁=0}={0}`), so lane R models `H` as a nontrivial index-`deg` subgroup (the honest
> higher-dim analogue) — the two-input verdict is rigorous in that model and consistent with the in-tree bridge.

**═══ STATE after 13 rounds ═══** The capstone is tightened: `WallHolds` now discharges its full analytic
payload axiom-clean (the sup-norm `M`), and the prize is machine-checked to localize to **two** distinct named
open Props (`WallHolds ∧ HyperplaneCancellation`), the second provably not implied by the first. Both are
recognized open thin-2-power √-cancellation statements (BGK moment bound + BCHKS-1.12 worst-case cancellation).
The no-go cartography remains complete and every escape decided. **CORE OPEN, ON-BGK. No fabricated closure.**

---

## 24. Round log — Round 14 (#466, 2026-07-04, Fable): the two inputs are INDEPENDENT + the real machine-checked two-sided iff + an honesty correction to §0

Round 13 established the core is two distinct inputs; round 14 completes that thread (their relationship + the
two-sided iff) and corrects an over-stated §0 claim. Essay: `deltastar-466-essay-round14-2026-07-04.md`. 2 lanes
+ 2 adversarial skeptics (5 agents); Lane D severity minor, Lane I severity none. DISPROOF `466-r14-*`.

**(D) The two open inputs are INDEPENDENT — neither implies the other.** Round 13 proved `WallHolds ⇏
HyperplaneCancellation` (the wall's sup-norm `M` is phase-blind — controls only the `s₀`-average incidence).
Round 14 proves the REVERSE also fails, `HyperplaneCancellation ⇏ WallHolds`: `HyperplaneCancellation`'s only
spectral input is `M`, and the sole per-rung fact `M ≤ B` supplies is the Hölder projection
`A_r = ∑_{b∈H}‖η_b‖^{2r} ≤ |H|·B^{2r}` — which, with the wall's own `B² = 2e·n·(ln q+1)`, has the WRONG SHAPE
`(2e·n·ln q)^r` vs Wick `(2r−1)‼·n^r` and **strictly exceeds** the Wick RHS at `r=1` (`_R14SupNormWeakerThanWall.lean`,
3 axiom-clean thms: `supBound_sumPow_le`, `wick_lt_supProjection_r1`, `wallConst_sq_ge_n`; probe: overshoot 45–75×
at r=1 growing to `~10¹²` by r=15, at every n, ≥2 primes). So `M` (a single spectral radius) is a strictly lossy
projection of the whole moment tower and cannot recover it. **Verdict: the moment/energy layer (`WallHolds`, ⟹ the
Paley-graph sup-norm, strictly stronger than it) and the phase-correlation layer (`HyperplaneCancellation`,
BCHKS-1.12) are orthogonal — the prize needs BOTH; neither is the sole bottleneck.**

**(I) The real machine-checked two-sidedness: the OUTER iff.** `_TwoSidedCapstone.lean` (6 axiom-clean thms; skeptic
severity none) proves BOTH DIRECTIONS `ε_mca(C,δ) ≤ E/q ⟺ WorstCaseIncidenceBounded C δ E` — the NEW reverse
(`worstCaseIncidenceBounded_of_epsMCA_le`) unfolds `epsMCA` as the per-stack sup and cancels `q`. Sufficiency
`WorstCaseIncidenceBounded ⟹ δ ≤ mcaDeltaStar C (E/q)` is fully proven; necessity is proven pointwise with the named
`hGoodAt` (goodness at the non-attained sSup boundary, not laundered). The inner reduction of the incidence Prop to
`WallHolds ∧ HyperplaneCancellation` stays the open glue `IncidenceFromWallGlue` (the in-tree bridge budget is the
naive `⌈|G|+q·B⌉`, vacuous at prize; the non-vacuous form needs the `√q·B` `HyperplaneCancellation`). Verdict
IFF-PARTIAL-NAMED-GLUE.

**(⚠️ Honesty correction to §0/§5, folded above.)** The dossier's `ERM-at-r ⟺ M ≤ √((2r+1)n)`, "floor and ceiling
are the same object", was *prose*: only the forward `ERM ⟹ bound` is formalized (`gaussianEnergyBound_of_ERM`), raw
ERM is DC-crossover-refuted (n=32, r=6), and a whole-cone grep found no formalized ERM iff. The campaign's genuine
machine-checked two-sidedness is round 14's outer `ε_mca ⟺ incidence` iff — NOT an `ERM ⟺ M` iff. The sup-norm `M`
is a strictly lossy projection of the moment tower (Lane D), so `M` and the Wick tower are not the same object.

**═══ STATE after 14 rounds ═══** The reduction is now maximally sharpened and honest: the δ\*-floor is
machine-checked equivalent both ways to `WorstCaseIncidenceBounded` (outer iff); that Prop reduces (one-directional
named glue) to `WallHolds ∧ HyperplaneCancellation`, two **independent** open inputs — the phase-blind Wick moment
bound (BGK proper, ⟹ the Paley-graph sup-norm) and the phase-correlation worst-case `√q·B` cancellation (BCHKS-1.12)
— neither implying the other, both open, both ON-BGK. The no-go cartography is complete, capstoned, two-sided at the
outer layer, and every escape decided. **CORE OPEN, ON-BGK. No fabricated closure.**

## §25. Round 15 (2026-07-07) — the FIRST dedicated Problem-B structural round: the diagonal spike, the corrected off-diagonal B, and the χ/moment decompositions

Three lanes + three adversarial skeptics (all CONFIRMED, severity minor). DISPROOF tag
`466-r15-diagonal-spike-and-offdiag-moment`; bricks `_R15GaussDecompDiagonalSpike.lean`,
`_R15IncidenceMomentInterchange.lean` (both real-build verified, 3315 jobs, axiom-clean).

**Lane B1 (Gauss-sum decomposition).** Exact identity (verified to 1e-10, 33 (n,p,deg) cells):
`I_H(s₀) = (p·1_{s₀∈μ_n} − n)/deg + (1/deg)Σ_{χ≠χ₀} g(χ)·T_χ(s₀)`, `T_χ(s₀)=Σ_{x∈μ_n,x≠s₀}χ̄(s₀−x)`.
Consequences: (i) **Problem B over ALL offsets is FALSE** — the χ₀ term is a structural diagonal
spike `≈ |H|` at every `s₀ ∈ μ_n`; round 13's "worst/(√|H|·M) = 6.1→13.7" is exactly `√|H|/M`,
the trivial diagonal, fully explained — **B must be restated off-diagonal (`s₀ ∉ μ_n`) or
χ₀-subtracted** (a reformulation of the campaign Prop, NOT a refutation of BCHKS 1.12);
(ii) corrected off-diagonal B is empirically Θ(1)-true (ratio 0.61–1.61, no |H| growth over
×1000); (iii) **new unconditional partial bound** `‖I_H(s₀∉μ_n)‖ ≤ n√p` (beats the trivial
`|H|·M` budget by `n^{1.5}/deg` at prize scale); (iv) the corrected B reduces per-χ (√deg loss)
to square-root cancellation of the twisted thin-subgroup sums `T_χ` — the same wall, now a
cleaner scalar family; deg=2 face: `|Σ_{x∈μ_n}(s₀−x|p)| ≤ √2·M` (Legendre over the shifted
subgroup — Karatsuba/Shkredov shifted-subgroup literature is the round-16 lane).

**Lane B2 (s₀-moment tower).** `S_r = Σ_{s₀}‖I_H‖^{2r}` is the η-weighted 2r-energy of H; also
`I_H(s₀) = Σ_{t∈H/μ_n} conj(η_t)·η_{t·s₀}` (coset autocorrelation). Raw Wick-for-incidence is
probe-REFUTED (the same diagonal: `I_H(s₀∈μ_n) = Σ/n` EXACTLY); the **diagonal-subtracted tower
(D = {0}∪μ_n) obeys Wick at every probed scale with ratio < 1 decreasing in r** — the offset-side
mirror of Problem A's mandatory DC subtraction. Conditional interchange landed axiom-clean:
diagonal-subtracted Wick rung at `r=⌈ln q⌉` ⟹ off-diagonal B up to `√(2e·ln q)` (9 audited
declarations). The named open residual `WickForIncidenceAwayAt` reduces to the char-p deep-depth
object **with thick-H averaging in front — the one genuinely new lever**; round-16 target: the
r=2 rung unconditionally via Shkredov thick-subgroup E₄ (probe ratio 0.18–0.58, comfortable room).

**Lane A1 (audit).** The §6 "Hankel/Lax-pair seam" was already dead in-tree
(`_AssaultV2_JacobiToda.lean` isospectral kill + tags r1/r10/r11) — struck above. New loophole
check: interlacing under moment-window growth gives only LOWER bounds on M (Gauss-quadrature
edges converge to M from below at depth ≈ ln p); increments are Θ(√n) not O(1), so the
rank-one-update variant RELOCATES to Problem A verbatim. No A-side residual outside the ledger.

**═══ STATE after 15 rounds ═══** Problem B is now correctly stated (off-diagonal), structurally
decomposed two independent ways (χ-decomposition; s₀-moment tower), carries its first
unconditional nontrivial partial bound (`n√p`), and its moment face acquires the first genuinely
new lever since the two-Prop split (thick-H averaging). **CORE OPEN, ON-BGK. No fabricated
closure.**

> **Numbering note (2026-07-07 hygiene pass, round 24):** sections from here down were written by concurrent sessions and originally carried duplicated numbers (two §26s, two §27s, two §28s, two §30s). They have been renumbered into a single consistent sequence §26–§37; content is unchanged. Older notes citing '§32/§33 (rounds 22/23)' now correspond to §36/§37.

## §26. Round 16 (2026-07-07) — lane B2 first result: away-Wick refuted as universal, the diagonal made exact, and the constant-C corrected tower

DISPROOF tag `466-r16-away-wick-refuted-diag-exact`; brick `_R16DiagonalExactValue.lean`
(axiom-clean, real-build verified). Probes `probe_r16_b2_{quad,spikedom,spikeloc}.py` +
independent float128 recomputation of the decisive cell.

**The r15 named hypothesis is FALSE as stated.** `WickForIncidenceAwayAt` with `D = {0}∪μ_n`
and Wick constant `(2r−1)‼` has machine countermodels: `(p,n,deg) = (7681,64,8)` at β≈2.15
(`S'_2/Wick = 1.0048`, `S'_3/Wick = 1.0364`) and thin-`H` cells at β=4
(`deg≥128` at n=16, ratio up to 2.05). Failing offsets are unstructured (full order, ∉H,
∉μ_n+μ_n), arriving in exact μ_n-orbits — an EVT tail, not a hidden diagonal. In the
prize-shaped bulk (β≈4, deg≤32) all margins are 0.55–0.97: the constant is knife-edge.

**What landed axiom-clean.** (i) `incidenceSum_diag_exact`: for a subgroup `G` stabilizing `H`,
`I_H(s₀∈G) = Σ/|G|` exactly (pure reindexing, no primitivity) — the r15 spike bound upgraded to
an identity; (ii) exact μ_n-orbit invariance of the incidence field; (iii) `diagMass_exact`
closed form; (iv) `I_H(0) = conj(Σ_{b∈H}η_b)`; (v) the corrected named object
`WickAwayAtWithConstant … C` with rungs r=0,1 for all C≥1 and the moment bridge at depth
`⌈log(C·q)⌉` — the `√(2e log)`-loss interchange survives the correction verbatim.

**State.** Problem B's moment face now carries: an exact diagonal (no analytic content), a
refuted knife-edge constant, and a probe-calibrated corrected target (C=4 sufficient at every
probed cell; open at the prize instance). CORE OPEN, ON-BGK.

## §27. Round 16 (2026-07-07) — the round-15 openings cashed in: B's first unconditional theorem, the sound Prop layer, the r=2 lattice, the Legendre face

Four lanes + four skeptics (all CONFIRMED, minor). DISPROOF tag `466-r16-partialB-unconditional-and-r2-lattice`.
Bricks (all real-locked-build, axiom-clean): `_R16UnconditionalIncidenceBound.lean` (the FIRST
unconditional theorem-level partial Problem B: `‖I_H(s₀∉G)‖ ≤ |G|·((m−1)√q+1)/m ≤ n√q`, every thick
index-m subgroup, general m — glued from R15 resummation + #407 ConstantIndexGaussSumBound; deg=2
per-shift bound TIGHT), `_R16OffDiagonalHyperplaneCancellation.lean` (Prop-layer audit: nothing
formal was unsound — HyperplaneCancellation was docstring-only, V=F lineIncidence is offset-blind;
+ the corrected `OffDiagonalHyperplaneCancellation` Prop and its wiring from the R15 Wick tower at
C = √(2e⌈ln q⌉)), `_R16IncidenceR2Rung.lean` (r=2 rung lattice: diagonal quadruples = 2/3·Wick
unconditionally; open content = `StrongR2Rung` signed-quadruple cancellation, empirically true but
margin down to ~4% — a live falsification watch), `_R16LegendreCosetFace.lean` (face coset-invariant
⟹ m DOF; exact ℤ second moment |G|q−|G|²; face statistically INDEPENDENT of M per prime — a
distinct object sharing the value; Weil moments stall at k=2, unconditional max|W| ≲ 1.3·n^{3/2}).

**═══ STATE after 16 rounds ═══** Problem B (corrected, off-diagonal) now has: a formal Prop, a
sound consumer audit, an unconditional n√q theorem, an exact r=2 reduction lattice whose sole open
content is the signed quadruple cancellation (with a thin-margin falsification watch), and a deg=2
scalar face with exact averages over only m cosets. Problem A unchanged. **CORE OPEN, ON-BGK. No
fabricated closure.**

## §28. Round 17 (2026-07-07) — StrongR2Rung refuted in the bulk; r=2 closes modulo Weil; averaging proven Wick-flat

Three lanes + skeptics (all CONFIRMED, minor). DISPROOF tag `466-r17-strongr2rung-bulk-refuted-and-weil-r2`.

1. **Refutation win:** the constant-2 r=2 rung is DEAD in the β=4 bulk for deg ≥ 8 (deg-plateau law
   `S₂^D/Wick ≈ 1 − c/deg` — first campaign violation ABOVE β=4-onset norms); constant-3 survives
   all β ≥ 2.7. The live r=2 object is `WickAwayAtWithConstant` with C ∈ (2, 3].
2. **Conditional-proof win (`_R17QuadrupleWeilRung.lean`):** r=2 rung at explicit K(deg) reduces to
   textbook Weil (+ the R15 duality identity + hSig energy-equidistribution, probe-only) for
   p ≳ n⁴; **r=2 is the LAST Weil-closable rung** (rung r needs n^r ≲ √p). The wall is now the rung
   gap [3, ⌈ln q⌉].
3. **Exact identities (`_R17TchiMomentIdentities.lean`):** cross-χ and cross-offset second moments
   proven exactly Wick-flat (arbitrary G, arbitrary nontrivial MulChar; general two-point
   orthogonality new); fourth moment Wick-true at β=4 but value-useless (n^{3/2}).
4. **Literature (web-verified):** nothing published beats √p at n = p^{1/4} worst-shift
   (Karatsuba ≥ q^{1/2+ε}; bilinear Vinogradov √(q|A||B|)); r16 UNVERIFIED flags resolved.

**═══ STATE after 17 rounds ═══** The r=2 layer of corrected Problem B is fully mapped: constant-2
refuted in-bulk, constant-3 open-but-surviving, constant-K(deg) proven modulo textbook-Weil
formalization inputs in the prize regime. All second-moment averaging directions are exact
identities with zero slack. The open analytic content of the B-moment route is precisely rungs
3..⌈ln q⌉ of the diagonal-subtracted tower — the same deep-depth wall, now with exact rung
bookkeeping. **CORE OPEN, ON-BGK. No fabricated closure.**

## §29. Round 17 (2026-07-07) — the FIRST discharged rung: r=2 away-Wick at deg=2 is Weil-classical, via the exact QR bridge

DISPROOF tag `466-r17-deg2-weil-rung-discharged`; brick `_R17Deg2WeilRung.lean` (axiom-clean,
real-build verified, 10 audited declarations). Probe `probe_r17_deg2_weil_rung.py` (18 cells).

**The discovery.** For `H = QR` the incidence field collapses exactly:
`I_QR(s₀) = (q·1_G(s₀) − n + g·W(s₀))/2` with `W(s₀) = Σ_{y∈μ_n}χ(s₀−y)`, `|g|² = q` — so the
deg-2 face of corrected Problem B IS the shifted-subgroup character sum, and the r=2 rung is
the fourth moment of `W`: paired quadruples give the Wick main term, all-distinct quadruples
are Weil sums. The Weil error `3n⁴√q` is subdominant exactly for `√q ≳ n²` (β > 4) — which
CONTAINS the prize scaling (β ≈ 5.3).

**What landed (all machine-checked).** A self-contained real-quadratic-character calculus
(`IsRealQuadChar`: two-point orthogonality, twisted complete sums, `g·conj g = q` — no Mathlib
Gauss-sum import); the exact bridge; exact `ΣW = 0`, `ΣW² = n(q−n)`; the R-kernel split
`W² = (n−1_G) + R` with `ΣR ≤ 0` and `ΣR² ≤ 2n²q + 3n⁴√q` (quartic Weil, matching-pair count
exact); the third moment via Cauchy–Schwarz (no cubic input); and the theorem
**`wickAwayAt_two_of_weil`**: `√q ≥ 16n²` ⟹ the constant-1 r=2 rung
`WickForIncidenceAwayAt ψ μ_n QR ({0}∪μ_n) 2`, conditional only on the named
`WeilQuarticPairs` (Weil 1948; named-residual convention).

**State after 17 rounds.** Problem B now structurally mirrors Problem A: shallow tower rungs
are closed (r=1 unconditional; r=2 at deg=2 classical), and the genuinely-open content is
localized to deep depth `r ≈ ln q` (the moment-method demand) where Weil's `n^{2r}√q` loses to
the main term. At prize scaling the FIRST open rung at deg=2 is r=3 (needs β > 6; prize is
β ≈ 5.3). Round-18: general-deg `T_χ` version (same skeleton per χ), the r=3 boundary rung,
and the deep-rung wall — which is where BCHKS/Paley genuinely lives. CORE OPEN, ON-BGK; the
open region is now delimited from below by machine-checked classical mathematics.

## §30. Round 18 (2026-07-07) — hSig discharged; the r=2 rung reduced to exactly two formalization gaps; plateau explained; welding refuted

Four lanes + skeptics (all CONFIRMED, minor). DISPROOF tag `466-r18-hsig-discharged-weil-isolated-plateau-explained`.
Bricks: `_R18SigmaEquidistribution.lean` (hSig PROVEN for H=G_χ, q ≥ 16m²n²; sharp n(n−1)√q Gauss-sum
bound, saturated at Fermat cells), `_R18FourthMomentTwist.lean` (Weil input isolated to
`QuarticWeilInput` = Hasse genus ≤ 1, verbatim-absent from Mathlib; E₂-escape refuted),
`_R18PlateauLaw.lean` (plateau = variance depletion, exact S₁^D depletion identity, `DepletedWickR2`
target flat in deg), `_R18RungThreeDecomposition.lean` (sixth-moment master identity via cubeWeight
Parseval; 2/5 pairing law; rung-3 deficit exactly n at β=4; **tower-welding refuted** — the banked
E₃(μ_n) slice is negligible ≤ 1e-4 of Wick; open mass is cross-coset self-referential).

**═══ STATE after 18 rounds ═══** The corrected-B moment tower now has a complete r=2 story:
the rung is machine-checked modulo exactly TWO classical-mathematics formalization gaps
(ChiDecompositionOff, QuarticWeilInput) — everything else (hSig, Gauss-sum modulus, degeneracy
combinatorics, the assembly) is proven axiom-clean. Rungs ≥ 3 are the wall proper: each rung r
needs a factor n^{r−2} beyond square-root cancellation, the banked Problem-A energies live in a
negligible slice, and the dominant mass is self-referential. The two towers (A and B) do NOT weld.
**CORE OPEN, ON-BGK. No fabricated closure.**

## §31. Consolidation after rounds 15–18 (2026-07-07) — the corrected two-problem statement

Rounds 15–18 (two concurrent sessions, ~12 landed commits) materially updated what "Problem B"
is. The definitive statement of §0/round-14 should now be read with these corrections:

**Problem B, corrected statement (supersedes the raw round-13/14 form).** The BCHKS-1.12-shaped
input is the OFF-DIAGONAL incidence field: `D = {0} ∪ μ_n` must be deleted (the diagonal value
is the exact rational `I_H(s₀∈μ_n) = Σ/n` — `incidenceSum_diag_exact`, zero analytic content),
and the Wick tower carries a constant: the raw `(2r−1)‼` form is REFUTED as a universal
statement (float128 countermodels at low β and at thin `H`; tag
`466-r16-away-wick-refuted-diag-exact`), the corrected object is `WickAwayAtWithConstant`
(C = 4 probe-sufficient everywhere; plateau law `1 − c/deg` = exact variance depletion, r18).

**What is now CLOSED under named classical inputs (machine-checked):**
- rungs r = 0, 1 of the corrected tower — unconditional;
- rung r = 2 at deg = 2 — `wickAwayAt_two_of_weil` (+ `quadraticChar` instantiation): constant-1
  Wick for `√q ≥ 16n²`, conditional ONLY on `WeilQuarticPairs` (Weil 1948 — a pure
  Mathlib-formalization gap, not open math; the E2-escape is refuted, r18);
- the r = 2 rung reduction lattice at general deg through `QuarticWeilInput` (r18, peer session);
- the deg-2 face is TWO-SIDEDLY the thin-shifted-Legendre sup problem:
  `g·W = 2·I_QR + n` exactly off-diagonal (`_R18Deg2FaceConverse`) — corrected Problem B at
  deg 2 ⟺ Karatsuba's shifted-thin-subgroup cancellation, explicit constants both ways.

**What is genuinely OPEN (the delimited core, replacing "BCHKS 1.12" tout court):**
1. the r = 3 rung at deg = 2 in the β ∈ (4,6) gap (prize β ≈ 5.3): the sixth moment sits AT
   the Wick main term empirically while per-tuple Weil is vacuous — requires cancellation
   ACROSS the genus-2 Weil sums of the family `{∏(s−yᵢ)}_{y⃗∈μ_n⁶}` (vertical-Sato–Tate
   flavor); rung-3 master identity + tower-welding no-go landed (r18);
2. the deep-depth regime `r ≈ ln q` at every deg — the moment-method demand, where the wall
   (Paley/BGK/BCHKS) genuinely lives;
3. Problem A (`WallHolds`) — unchanged since round 12.

**Net effect on the prize statement.** `prize ⟺ WallHolds ∧ HyperplaneCancellation` stands,
but `HyperplaneCancellation`'s open content is now delimited from below by classical
mathematics: everything up to fourth moments is Weil-classical; the first open object is a
family-cancellation statement for sextic character sums; and its deg-2 face is a NAMED
classical open problem (Karatsuba). CORE OPEN, ON-BGK. No fabricated closure.

## §32. Round 19 (2026-07-07) — the duality debt paid; the tower names its fixed point

Four lanes + skeptics (CHIDECOMP severity NONE, rest minor). DISPROOF tag
`466-r19-chidecomp-discharged-tower-collapses-to-awaysup`. Bricks: `_R19ChiDecomposition.lean`
(ChiDecompositionOff + GaussSumSizeBound PROVEN verbatim in the R17 shapes; **r=2 rung = ONE named
input**), `_R19HasseAudit.lean` (±-paired quartic → Legendre cubic EXACT; residual
`LegendreCubicHasse`; minimal missing Mathlib statement pinned; complete quadratic evaluation −1
proven), `_R19DepletedConstant.lean` (C∞ = 3 exactly, envelope ~n^{−1.2}; DepletedWickR2-3
per-instance false; K m²→m modulo FamilyQuarticCubicBound; |X|²-version probe-refuted =
signed-vs-absolute gap), `_R19RungRecursion.lean` (**the tower collapses**: rung weights =
convolution powers of w, ŵ = I_H; sup-split recursion loss ≤ 2.7 flat; L_r ≤ 1 everywhere;
`AwaySupBound C` + tower_of_awaySupBound = the fixed-point equivalence). Plus concurrent-session
`_R18OrderTwoCharacterBridge.lean` (FourthMomentTwist wired to order-2 double-cover inputs).

**═══ STATE after 19 rounds ═══** The corrected-B tower is now a THEOREM-SHAPED object: rung 2 =
FourthMomentTwistBound alone (whose ±-paired quadratic face = elliptic Hasse, the pinned Mathlib
gap); rungs ≥ 3 ⟺ AwaySupBound (the prize sup itself) up to measured per-rung constant ≤ 3, with
sub-Wick monotonicity (W_{r+1} ≤ W_r) as the new standalone structural conjecture. The wall's
sharpest name: **AwaySupBound C at C = O(polylog q)**. **CORE OPEN, ON-BGK. No fabricated closure.**

## §33. GRAND CONSOLIDATION after rounds 15–27 (2026-07-07, two concurrent sessions) — the ladder normal form: what is closed, what is THE open object

**This section supersedes §0/§6 as the statement of the open core.** Read the machine-checked
chain in this order: `_R19JacobiFourierExpansion` → `_R20JacobiParseval` →
`_R21QuarticConvolutionCollapse` → `_R22SexticConvolutionCollapse` →
`_R23TripleConvEnergyInput` → `_R24InvolutionNoGo` → `_R25DualFamilyInstantiation` →
`_R26DiscreteLogExists` → `_R27FullTowerCollapse` (all axiom-clean, all unconditional after
r26; DISPROOF tags `466-r15-*` … `466-r27-*`).

**THE LADDER (the final normal form of corrected Problem B / HyperplaneCancellation).**
For every finite field F (q = card F), every divisor pair m·n = q−1, χ any nontrivial
multiplicative character, J the Jacobi coefficient sequence of the thin face on ℤ/m:

  `∑_{s≠0} ‖T(s)‖^{2r} = (q−1) · ∑_{c∈ℤ/m} ‖(J^{∗r})(c)‖²`   — EXACT, every r
  (`fullTower_collapse`), with `m·W_χ = χ·(T − 1)` the exact bridge to the face.

Rung status:
- **r = 1: PROVEN** (`jacobi_parseval`, pure orthogonality).
- **r = 2: PROVEN modulo textbook Weil** (`wickAwayAt_two_of_weil` + the r18 reduction
  lattice; the Weil input is a pure Mathlib-formalization gap, not open math).
- **r = 3: THE CALIBRATED OPEN CORE** (`TripleConvEnergyBound`, C = 40 probe-safe, Gaussian
  C = 6; per-tuple Weil provably insufficient for β ∈ (4,6) ∋ prize).
- **r ≈ ln q: the wall** (`IterConvEnergyWick` at deep depth) — the remaining content of
  `HyperplaneCancellation`; `WallHolds` is its A-side twin in the same Gauss-phase class.

**Closed strategy classes (do NOT re-attempt):** per-tuple Weil at r ≥ 3 in the gap (r18);
spike deletion at the Jacobi level — there is no spike (r23); renormalization descent — the
spectrum↦coefficients map is the DFT involution (r24); uniform Wick constant 1 — refuted with
countermodels (r16); constant-2 r=2 — refuted in the bulk (peer r17).

**Live routes:** (i) Katz vertical equidistribution for the Jacobi angle family along linear
conditions in ℤ/m (the literature route; would close r=3 and plausibly the gap window);
(ii) Hasse–Davenport exact angle relations along subgroup cosets of ℤ/m (unexplored exact
structure ON the ladder object); (iii) a genuinely new idea, now checkable directly against
`IterConvEnergyWick`. CORE OPEN, ON-BGK. No fabricated closure.

## §34. Round 20 (2026-07-07) — the Möbius discharge; the Stepanov program opens; the equivalence goes two-sided at depth

Four lanes + skeptics (one MAJOR correction recorded). DISPROOF tag
`466-r20-mobius-discharged-stepanov-scaffold-depth-twosided`. Bricks: `_R20QuadFaceBridge.lean` +
`_R20MobiusDischarge.lean` (cast bridge + the t = d + 1/s discovery: quartic scales by a perfect
square ⟹ NO cross-ratio machinery; **quadratic face of QuarticWeilInput = LegendreCubicHasse
ALONE**, all n⁴ tuples), `_R20StepanovScaffold.lean` (route decided; twist-negation halving:
one-sided `CubicStepanovUpper` suffices; ~1500–2500-line self-contained core, all Mathlib
ingredients present; must reuse in-tree Stepanov engines), `_R20SupSplitReverse.lean` (ρ ≤ N^{1/r}
unconditional ⟹ **tower ⟺ AwaySupBound two-sided with constant 3 at rungs ≥ log₃q**; below that
depth magnitude-only reverse REFUTED — the phase-deep zone), `_R20SubWickInterpolation.lean`
(log-convexity + ratio monotonicity + the depth-independence no-go; ⚠️ the "two-way collapse"
claim was corrected by the skeptic to one-way — sub-Wick monotonicity stays a live independent
conjecture). Plus concurrent `_R19ExplicitCharacterRung.lean`.

**═══ STATE after 20 rounds ═══** The proof-chain to the r=2 rung is now:
`CubicStepanovUpper` (one-sided Stepanov, pure formalization, ~2k lines) ⟹ `LegendreCubicHasse` ⟹
(Möbius, proven) quadratic face ⟹ (+ open higher-d faces) `FourthMomentTwistBound` ⟹ r=2 rung —
and above it, tower ⟺ `AwaySupBound` is a genuine two-sided theorem (constant 3) at all depths
≥ log₃q. The wall's residual: the head rungs r < log₃q (phase-deep, magnitude-only provably
insufficient), the higher-order-χ quartic faces, and AwaySupBound itself. **CORE OPEN, ON-BGK.
No fabricated closure.**

## §35. Round 21 (2026-07-07) — S1 done (core was in-tree); one uniform Hasse family; head rungs settled; expert statement v2

DISPROOF tag `466-r21-s1-done-orderblind-uniform-family-headrung-settled`. Bricks:
`_R21StepanovS1.lean` (cubic independence glue onto the in-tree #232 non-vanishing core;
CubicStepanovUpper = S2 mechanical linear algebra + S3 assembly), `_R21HigherDFaces.lean`
(order-blind substitution ⟹ ALL χ-orders reduce to `TripleLinearHasse`, per-tuple 2√p uniform in d
— the r=2 rung's complete formalization surface is ONE Hasse family), `_R21HeadRungDichotomy.lean`
(sub-Wick: automatic above (Λ−1)/2, phase-deep below — deleted as independent conjecture; exact
free-measure max Λ/(2r+1)), `deltastar-466-expert-statement-v2-2026-07-07.md` (definitive v2;
finding F1: "C∞=3 exactly" was probe-only — corrected).

**═══ STATE after 21 rounds ═══** The B-side is now: r=2 rung ⟸ TripleLinearHasse (one uniform
superelliptic Hasse family; its order-2 member ⟸ CubicStepanovUpper, whose hard core is in-tree
and whose remainder is mechanical); tower ⟺ AwaySupBound two-sided at depth ≥ log₃q; head rungs
= the wall's shadow (phase-deep, proven). **CORE OPEN, ON-BGK. No fabricated closure.**

## §36. Round 22 (2026-07-07) — S2 proven; the pipeline assembled; constants parametric everywhere

DISPROOF tag `466-r22-s2-done-pipeline-assembled-constant-parametric`. Bricks: `_R22StepanovS2.lean`
(S2 DONE — auxiliary-polynomial existence, zero residuals; char-p Hasse-derivative machinery
landed), `_R22StepanovAssembly.lean` (the full S2Output → CubicStepanovUpper → LegendreCubicHasseC
→ QuarticWeilInputC → rung pipeline, 18 theorems; NO consumer needs the sharp Hasse constant —
Cw parametric; S = 2#N⁺+3−q exact), `_R22Order2Link.lean` (d=2 family member welded as a theorem;
honest mass accounting: d=2 is 1/(m−1) of the family), `_R22SuperellipticIndependence.lean`
(d-generalization mapped; Kummer inputs proven; DBlockIndependence named with d=2 instance proven
from the in-tree core).

**═══ STATE after 22 rounds ═══** Remaining for the UNCONDITIONAL r=2 quadratic face: parameter
instantiation (m,J,D as explicit functions of q satisfying the two proven budgets), the Euler
criterion bridge, and small-q — pure arithmetic against proven interfaces. The d ≥ 4 bulk of the
family = the norm-fold construction (new work, mapped lemma-by-lemma). Above the rung: unchanged
(tower ⟺ AwaySupBound at depth; head rungs phase-deep). **CORE OPEN, ON-BGK. No fabricated
closure.**

## §37. Round 23 (2026-07-07) — 🏁 THE STEPANOV MILESTONE: the unconditional Hasse-type theorem lands; the r=2 quadratic face fires

DISPROOF tag `466-r23-MILESTONE-unconditional-stepanov-hasse`. Two independent parameter families
(PARAM K=169/49, MILESTONE K=625), both skeptic-verified at severity NONE:
**`legendreCubicHasseC_unconditional`** (every odd finite field, gap-free, zero named hypotheses,
no Weil input anywhere in the chain — pure Stepanov: S1 independence [in-tree #232 core] + S2
rank-nullity existence [r22] + Euler bridge + explicit ℕ-sqrt parameter arithmetic [this round])
and **`fourthMoment_quadChar_unconditional`** (Cw = 17; tight 11). To our knowledge the first
machine-checked elementary Weil/Hasse-type character-sum bound in any proof assistant.

**═══ STATE after 23 rounds ═══** The corrected-B r=2 rung: quadratic face UNCONDITIONAL;
remaining faces = the superelliptic d ≥ 4 family (norm-fold, mapped in r22). Above the rung:
tower ⟺ AwaySupBound (two-sided at depth), head rungs phase-deep. Problem A unchanged. The
campaign's first unconditional wall-adjacent THEOREM. **CORE OPEN, ON-BGK. No fabricated
closure.**

## §38. Round 24 (2026-07-07) — d=4 independence proven (new descent technique); the full-rung pipeline; the gate audit

DISPROOF tag `466-r24-dblock-d4-proven-supers2-fullrung-gate-audit`. Bricks:
`_R24DBlockIndependence.lean` (d=4 PROVEN — alternating-conjugate fold + extension-free quartic
descent, a genuinely new formalization technique; d=2^k iterates mechanically),
`_R24SuperellipticS2.lean` (d-block S2 chain conditional on DBlockIndependence alone),
`_R24FullRungAssembly.lean` (pipeline + `fullFamily_gate_impossible`: the full-family normalized
gate was NEVER live, even for sharp Weil — the live route is subfamily-Y), UPSTREAM hygiene
(EulerBridge import fix; dossier renumbered — rounds 22/23 logs now §36/§37; Mathlib PR plan).

**═══ STATE after 24 rounds ═══** r=2 rung: d=2 face UNCONDITIONAL (§37 milestone); d=4
independence PROVEN, its S2 machinery in place (parameter instantiation owed); d=8+ mechanical
descent iterations; full-family gate dead by theorem, subfamily-Y the live consumer. Above the
rung unchanged (AwaySupBound; head rungs phase-deep; Problem A). **CORE OPEN, ON-BGK. No
fabricated closure.**

## §39. Round 25 (2026-07-08) — d=8 proven (tower pattern found); non-squarefree kernel resolved; the subfamily gate honestly pinned

DISPROOF tag `466-r25-d8-proven-nonsquarefree-resolved-suby-not-free`. Bricks:
`_R25D8Descent.lean` (dBlockIndependence_eight; 2^k recursion: next descent = same descent over
K(√c), hypotheses stable — d=16 mechanical), `_R25D4Instantiate.lean` (s²·r radical fold; first
non-squarefree instance; quintic_kernel_fiber_bound = the pipeline's count supply, asymptotic
regime flagged), `_R25SubfamilyGate.lean` (subfamily-Y NOT free; original-H gate ⟺
HyperplaneTransferOff, refuted as exact identity; bounded-residual variant is the real target).
MATHLIB-drafts lane failed (nothing produced; redo owed).

**═══ STATE after 25 rounds ═══** The superelliptic Stepanov program: independence proven at
d ∈ {2,4,8} including the true non-squarefree kernels; the 2-power tower is a mechanical
recursion; fiber counts supplied to the pipeline. The rung's live consumer needs the
bounded-residual subfamily gate (cross-character cancellation — a genuinely analytic question).
**CORE OPEN, ON-BGK. No fabricated closure.**

## §40. Round 26 (2026-07-08) — the second face falls; the tower capstone; the mixed-moment pin

DISPROOF tag `466-r26-d4-face-unconditional-d16-tower-mixedmoment-pinned`. Bricks: `_R26D4Mirror.lean`
(**tripleLinearHasseC_d4_unconditional**, K=45, zero named hypotheses — the SECOND unconditional
face), `_R26D16.lean` (d=16 + the uniform `dBlockIndependence_two_pow` capstone, k ≤ 4),
`_R26ResidualL2CrossIdentity.lean` (new exact cross-χ identity with Jacobi modulus √q; per-part
splits provably overspend — the subfamily gate's open content = **Main–Res mixed-moment
cancellation**). MATHLIB debt now 2 rounds (owed).

**═══ STATE after 26 rounds ═══** The r=2 rung: two unconditional faces (d=2, d=4); independence
closed through d=16 with a uniform capstone; the one remaining analytic input for the live gate is
the Main–Res mixed moment. Above the rung unchanged. **CORE OPEN, ON-BGK. No fabricated closure.**

## §41. Round 27 (2026-07-08, Opus) — the mixed moment goes real; the rung fires at κ=1/2

DISPROOF tag `466-r27-mixed-moment-real-rung-fires-at-half`. Bricks: `_R27FMixedMoment.lean`
(+`_R28FMixedMomentGuards.lean`): M' and Res proven pointwise real in the rung regime ⟹ mixed
moment = real ∑(A+B)⁴; `_R27GMixedAudit.lean` (`mixed_rung_fires_at_half`): the composed RHS at
κ=1/2 is 0.919·budget < budget — **the subfamily rung is machine-checked to FIRE once
`MixedMainResHalfCS(½)` is supplied** (the cross-block 4-character decoupling object, exactly
pinned). `_R27GD8D16Mirrors.lean` (d=8/16 parameter backbone; blocked on non-squarefree
`dBlockIndependence_{eight,sixteen}_sqmul`); `_R27GGenericDescent.lean` (quadAdjoin extracted
generic; k=5 pattern confirmed; general-k induction still open).

**═══ STATE after 27 rounds ═══** The r=2 rung subfamily gate is reduced to a single precise
open object (`MixedMainResHalfCS(½)`, a Y×complement decoupling), and the rung is PROVEN to fire
once it lands (6.5% slack, machine-checked). Two unconditional faces (d=2,4); independence d ≤ 16;
mirror arithmetic + general-k skeleton in place. Above the rung unchanged. **CORE OPEN, ON-BGK.
No fabricated closure.**

## §42. Session 2026-07-10/11 — the graded r=3 ladder; the P1 D-charge cone completes; W15 closes at UD-plus; TWO CONES, ONE WALL

DISPROOF tags: `466-r3-hasse-davenport-coset-triple-collapse` →
`466-r3-fermat-fiber-product-pervariety-nogo` (B-side, R297–R304);
`rate-quarter-shared-fresh-coordinate-structure` →
`rate-quarter-small-pool-assembly` (P1 predecessor, 10 rungs);
`w15-lowprofile-mcaevent-support-ladder-floor` → `w15-multiblock-ladder`
(W15 parts 1–5). ~24 landed Frontier bricks, all axiom-clean
(`[propext, Classical.choice, Quot.sound]`, no `sorryAx`) unless flagged.

**(A) B-side r=3 rung — normal-formed to a graded ladder, lossless.**
R297 `_R297HasseDavenportCosetTriple.lean`: Hasse–Davenport product relation
collapses coset-diagonal triple products to depth-1
(`sum_cosetTripleProduct_eq_shiftedSum`); off-coset extension REFUTED — HD is
exactly coset-local. R298 `_R298MixedDepthCorrelation.lean`: mixed-depth
orthogonality REFUTED (18/18 cells), but two-sided localization landed —
`TripleConvEnergyBound` ⟺ `OffCosetRemainderEnergyBound` up to `2C+72`.
R299 `_R299PatternStratification.lean`: the (I2) m/2 pair-twist stratum is
r=2-REDUCIBLE (`pairTwistStratum_collapse`); with (I3) spent, every HD-type
exact collapse on the ladder is EXHAUSTED; TWO/DIST is the irreducible
carrier. R300 `_R300DistStratumAccounting.lean`: non-distinct strata priced
UNCONDITIONALLY by counting (≤ 144·m³·q³); the calibrated open core ⟺
`DistStratumEnergyBound` alone (two-sided, `2C+288`); rungs m=3, m=6
discharged at C=0 by `decide`. R301 `_R301CubicCyclotomyM9.lean`: m=9 rung
DISCHARGED unconditionally (`distStratumEnergyBound_rung_m9`, C=10, support
collapse + counting); cubic-cyclotomy (L,M) closed forms REFUTED with
mechanism (energy lives in ℚ(ζ₉), not the cubic subfield; Galois-averaged
integrality is probe-only, NOT formalized). First genuinely open m is 12.
R302 `_R302TraceFormulaPointCount.lean`: DIST DIAGONALIZES in the DFT
(`D̂(a) = Ŝ(a)³ − 3ŜP₂ + 2P₃`); new minimal Prop `FullDFTFlat K`
(∀a, ‖Ŝ(a)‖ ≤ K√(mq)); `FullDFTFlat K ⟹ DistStratumEnergyBound ((K³+9K+18)²)`
— a sextic moment became ONE pointwise quadratic bound on ONE exponential
sum. `K = √m` unconditional; probe sup ∈ [1.06, 4.7] flat in q. Fixed-variety
route refuted: the point-count identity's Weil main terms cancel IDENTICALLY
under Möbius (∑_{d∣m} μ(m/d) = 0). R303
`_R303FourthMomentInterpolation.lean`: m²q² 4th-moment target REFUTED BY
SCALE (floor m³q²); at corrected scale, named input `FourthMomentBound K₄`
(probe K₄ ∈ [0.67, 3.2]) ⟹ `DistStratumEnergyBound ((3K₄√K₄+1215)·√m)`;
diagonal Möbius weight φ(m) ≠ 0 (main term survives). R304
`_R304FermatFiberProduct.lean`: per-variety Weil–Deligne route is a NO-GO
(per-variety errors at q^{7/2} vs a q² signal — no main/error split, no
prize-scale q-threshold; the Betti/Adolphson–Sperber ceiling reproduces
exactly the unconditional K₄ = O(m)); exact diagonal extracted
(diagR ≤ 2m²q²) and named input `OffDiagQuadrupleBound K` landed (probe
K ≤ 1.21, median 0.25). **The final graded ladder, lossless:**
`OffDiagQuadrupleBound K` (O(1)) ⟹ `FourthMomentBound (2+K)` ⟹
`DistStratumEnergyBound` within √m; lossless form = `FullDFTFlat` (K=√m
unconditional). ALL THREE remain OPEN (probe-calibrated only). The open
content everywhere is the SAME object: cancellation across the Jacobi-angle
family (Katz vertical equidistribution, route (i)) — invisible to
fixed-variety point counting; no surrogate Prop named for it.

**(B) P1 rate-quarter predecessor — the D-charge/counting cone is COMPLETE.**
Structure arc: `_P1RateQuarterSharedFreshCoordinate.lean` (pencil transport,
witness incomparability, absorption dichotomy, collinear two-cover boost
≥ 352,321,537 ≥ k = 2^28) → `_P1RateQuarterNonCollinearTriple.lean`
(`triple_pencil_rigidity`, `shared_triple_dichotomy`; collapse-to-collinear
refuted by an explicit RS[32,8]/F₃₇ non-collinear triple) →
`_P1RateQuarterSharedFreshTripleRefuted.lean`
(`not_sharedFreshTripleFree`: the residual is FALSE on every injective P1
domain, via a 480,946,859-scalar shared-fresh family; the canonical-domain
generator-symbolic μ₁₆-coset certificate
`_P1RateQuarterSharedFreshTripleP1Refuted.lean` is an alternative witness)
— per-coordinate escape charges DEAD. Counting arc:
`_P1RateQuarterPencilCountCharge.lean` (exact rider caps, alignment ladder,
ten-rider Johnson crossover at A ≥ 539,356,427) →
`_P1RateQuarterThirdPencilExclusion.lean`
(`basePencilImageCap_canonicalDomain_refuted`: three pencils through one base
kernel-checked to EXIST — uniform base-pencil caps DEAD) →
`_P1RateQuarterLayerCakeBudget.lean` (exact layer caps; counting ADMITS
over-budget: `counting_admits_three_heavy_overBudget` — pure counting DEAD) →
`_P1RateQuarterTwoCoverWindow.lean`: the two-cover window is REALIZED, not
excluded (cyclotomic Davenport triple in ℤ[w]/(w⁸+1), weighted surplus
713,031,680 ≥ 704,643,071; honest scope: WEIGHTED mass, plain ≥2-cover count
662,700,032; NO bad scalars constructed — kills the exclusion route only) →
`_P1RateQuarterGlobalConsistencyCharge.lean`: NEW counting surface, the
global D-charge D := p₀ − u₀ − g₀·u1; **heavy window CLOSED**
(`three_heavy_riders_budget`: #bad ≤ 301,989,883 ≤ N, factor 3.55 below
budget) and the realized two-cover geometry is STERILE
(`base_row_stack_carries_no_riders`) →
`_P1RateQuarterDChargeDerecursion.lean`: exact dichotomy at pool boundary
F0 = 75,018,133 (`derecursion_boundary`); small pool F ≤ F0 closed at the
arithmetic level (greedy optimum 882,722,755 ≤ N — probe-pinned); stall band
above F0 →
`_P1RateQuarterMDSPoolSecondCharge.lean`: the second charge instantiates
literally, shrinks once, then DOUBLE-STALLS (`second_level_threshold_cap`:
level-2 threshold ≤ 193,887,475 < k−1; `threshold_collapse_stalls`:
permanent) →
`_P1RateQuarterSmallPoolAssembly.lean`: Z-relative Johnson landed
(`johnson_core_rel`, `dirFamily_johnson_on_Dzero`); ledger arithmetic
kernel-pinned (`ledger_histogram_le_N`: 882,722,755 ≤ N;
`ledger_uniform_caps_le_N`: 1,032,758,988 ≤ N); glue theorem
`predecessor_budget_of_smallPool_and_stall`. **The predecessor pin is now
exactly `SmallPoolClosure ∧ StallResidual`** — both honest named Props,
both OPEN: `SmallPoolClosure` is ONLY the marginal-partition counting glue
(every number discharged; layer-cake-style engineering), `StallResidual` is
the budget for bad families whose base pools all exceed F0. Also still open:
`GlobalConsistencySwarmResidual` (superseded-into/refined by the
derecursion). Kernel-refuted architectures this arc: per-coordinate charges,
collinear freeness, uniform base-pencil caps, bare counting, heavy
over-budget, flow contraction, pool-Johnson, iterated charges.

**(C) W15 line-list safe branch — bracketed and closed at UD-plus.**
Part 1 `_W15LargeZeroMcaEventFloor.lean`: pencil-scale budgets REFUTED —
unconditional n−a floor (`weld_hlow_forces_n_sub_a`). Part 2
`_W15SafeBranchLinearCeiling.lean`: unconditional ceiling
count ≤ Λ·|supp| (`safe_mcaEvent_filter_card_le_lambda_mul_support`); new
named residual `LargeZeroSafeLineListBudgeted` + upgraded weld consumer
`mcaDeltaStar_ge_of_farLineList_and_nearCodeList`; sub-Johnson the count
q-saturates (no unconditional linear ceiling exists there). Part 3
`_W15NearCodeJohnsonBudget.lean`: the residual DISCHARGED at UD-plus
2n+k ≤ 3a with L = 1 (`nearCodeList_one_of_two_n_add_k_le_three_a`) and at
the doubled-Johnson margin with L = n²/((2a−n)²−n(k−1)); composed corollary
`mcaDeltaStar_ge_with_safe_branch_discharged` (hfarL and hunsafe stay OPEN,
not claimed). Part 4 `_W15WindowTwoReference.lean`: L = 1 REFUTED in the
Johnson-to-doubled-Johnson window incl. the campaign shape (16,4,9)
(`campaign_rateQuarter_L_one_refuted`); `three_a_trichotomy` shows the
UD-plus discharge is tight up to a width-k gap. Part 5
`_W15MultiBlockRefuter.lean`: L = 2 not universal
(`not_largeZeroSafeLineListBudgeted_two`, Λ = 3 at (10,2,6)); campaign shape
capped at M = 2 constant blocks (`campaign_constant_cap`) with EMPIRICAL
ceiling Λ = 2 — measurement, not proof. Open content of the branch: the
window value of `LargeZeroSafeLineListBudgeted` (prove Λ ≤ 2 at shapes with
3(k−1) ≥ a, or refute non-constantly).

**(D) THE CONVERGENCE — two cones, one wall (machine-checked, not
conjecture).** The P1 counting cone's terminal branch (iii) — the
`StallResidual` stall band — is, by `pool_code_regimes` +
`threshold_collapse_stalls`, exactly agreement families of MDS/RS codes
BEYOND the Johnson radius: the prize wall itself. The B-side r=3 cone's
every open input (`OffDiagQuadrupleBound`/`FourthMomentBound`/`FullDFTFlat`)
is the same deep-cancellation class (square-root cancellation across the
Jacobi-angle family). Both independently-normal-formed cones terminate at
the beyond-Johnson wall; neither is a lane artifact.

**═══ STATE after this session ═══** Bracket UNCHANGED:
`3/8 ≤ mcaDeltaStar ≤ 43/96 + 1/(3·2^30) < 1/2`. NO closure is claimed.
Open named objects after this session: B-side — `OffDiagQuadrupleBound` /
`FourthMomentBound` / `FullDFTFlat` (probe-calibrated, all open; Katz family
cancellation is the content); P1 — `SmallPoolClosure` (glue only) ∧
`StallResidual` (beyond-Johnson band), plus the structured-floor route
(`PredecessorStructuredFloorResidual`); W15 — window
`LargeZeroSafeLineListBudgeted`, weld slots hfarL/hunsafe. Probe-only items
flagged as such above (small-pool greedy optimum, m=9 Galois-averaged
integrality, campaign-shape Λ = 2). **CORE OPEN, ON-BGK. No fabricated
closure.**

## §43. Session 2026-07-11 — SmallPoolClosure falls; the 8-round stall-band wall arc ends at SwarmResidual; FullDFTFlat absolute-K refuted; the r=3 log-only rung

DISPROOF tags: `rate-quarter-smallpool-closure-discharged` →
`rate-quarter-cluster-confinement` entries (P1, 8 rounds + referee audit);
`466-r3-fulldftflat-absolute-k-refuted`, `466-r3-sixth-moment-log-only-rung`
(B-side, R305–R306). All kernel results axiom-clean
(`[propext, Classical.choice, Quot.sound]`, no `sorryAx`; axiom lists read
manually per file) unless flagged probe-only.

**(P1-1) `SmallPoolClosure` DISCHARGED IN FULL.**
`_P1RateQuarterSmallPoolClosureDischarged.lean` proves
`smallPoolClosure_holds : ∀ dom, SmallPoolClosure dom` (9 theorems): fiber
partition + layer cake (`sum_layer_cake`) + Z-relative Johnson per level,
with the probe-swept caps now KERNEL for all F ≤ F0 = 75,018,133
(`cap_arith_m1` ≤ 657,668,325; `cap_arith_m2` ≤ 7; `cap_arith_m3` ≤ 5;
one-variable coefficientwise dominations, no nlinarith); ledger
`smallPool_budget`: #bad ≤ 1 + 657,668,325 + 7 + 5·(F0−2) = 1,032,758,988
≤ N. Upgraded consumer `predecessor_budget_of_stall`: the counting-branch
pin's open content is `StallResidual` ALONE.

**(P1-2) Adversarial referee audit — chain SURVIVES.** Independent
re-verification (`lake env lean`, full axiom lists) of both files; dichotomy
coverage, quantifier order, marginal partition, and every constant
independently recomputed exact (Johnson boundary TRUE at F0, FALSE at F0+1;
pinned products 657668326·378645484 = 249,023,141,609,739,784 >
998723691·249341378 = 249,023,141,355,186,198). ONE finding (vocabulary gap,
not a math hole), then CLOSED same day:
`_P1RateQuarterStallBadCountBridge.lean` (5 theorems) lands
`badFamilyData_of_mcaEvents` (choice Skolemization),
`badCount_le_N_of_stall`, `epsMCA_predecessor_le_prizeEpsilon_of_stall`, and
`predecessorDelta_le_mcaDeltaStar_of_stall` — StallResidual now implies the
counting branch literally in the `mcaDeltaStar` currency, per evaluation
domain. NOT claimed: any discharge of StallResidual itself.

**(P1-3) Stall-band CENSUS.** `_P1RateQuarterStallBandCensus.lean`
(15+1 theorems) + exhaustive probe: extremal stall families are TWO-PENCIL
COVERS at capacity 2(N−T+1) = 961,893,718 ≈ 0.898·N (μ₁₆ = 16 = N EXACTLY —
zero slack, so any StallResidual discharge MUST use the real-ratio
inequality 2(T−1) > N; scale-free counting cannot work).
`stall_budget_of_single_pencil` (#bad ≤ N−T+1 = 480,946,859) and
`stall_budget_of_two_pencil_cover` / `stallResidual_of_pencil_pair_cover`
are unconditional theorems on those subclasses; `threePencil_cap_overflows`.

**(P1-4) Harvest cap.** `_P1RateQuarterPencilHarvestCap.lean` (11 theorems):
ratio collision = an exact DIMENSION COUNT (probe: solution dim
= max(0, 2k − Σ|ov|) exactly); kernel rung 3(T−1) − N = 704,643,071 > 2k =
536,870,912; `stall_budget_of_three_pencil_cover` (third margin ≥ 5:
1,058,083,090 ≤ N; `margin_four_fails` — 5 is sharp; probe-forced margin is
T−k = 324,359,510) and `stall_budget_of_four_pencil_cover` (1,068,770,798
≤ N). Margins are HYPOTHESES here, probe-forced only.

**(P1-5) Dimension deficit.** `_P1RateQuarterDimensionDeficit.lean`
(6+1 theorems): the universal pure-degree argument is REFUTED (explicit
Bezout toy escape at k=3, q=17 — the dimension formula is generic-rank
only); landed instead: forced coincidence
`fullyAligned_triple_pairwise_overlap_ge` (every overlap ≥ 3(T−1)−N−2(k−1)
= 167,772,161), `symmetric_escape_excluded` (first unconditional exclusion
inside the escape class), and the conditional route via the named residual
`FullyAlignedTripleFree` (NOT a tautology, per the toy escape).

**(P1-6) Stepanov weld → ADVERSARIAL-DOMAIN REFUTATION.**
`_P1RateQuarterStepanovWeld.lean` (8+1 theorems:
`P_sub_one_factorization`, `escape_modulus_divides`,
`escape_window_exact_fit`, `coset_pencil_identity`, …): P−1 = 2³⁶·(2¹²²+3)
with 7 | 2¹²²+3, so the escape modulus n = 7·2²⁵ = 234,881,024 divides P−1
with the EXACT fit 3n = M+1 (M = 704,643,071). End-to-end synthetic census
(q=1009, n=144, N=613, T=349, k=150): #bad = 614 > N = 613 — StallResidual
and FullyAlignedTripleFree are FALSE for evaluation domains containing
three cosets of the order-n subgroup. The counting branch CANNOT close
domain-uniformly; the open content is a DOMAIN condition. HONESTY: the F_P
refuting construction is probe-verified, NOT Lean-formalized (flagged
engineering).

**(P1-7) DYADIC RESTORATION.** `_P1RateQuarterDyadicDomainEscape.lean`
(5+2 theorems: `dyadic_window_empty`, `no_dyadic_binomial_escape`,
`two_level_blocked`, …): a binomial escape needs subgroup order in
[234,881,024, 268,435,455] ⊂ (2²⁷, 2²⁸) strictly — NO 2-power qualifies:
the refutation does not transport to the literal prize domain μ_{2^30};
smoothness is load-bearing. Two-level variants blocked by triple-point
counting (deficit 2²⁴+1); literal-dyadic census (μ₂₅₆ ⊂ F₆₅₅₃₇) found no
over-budget family. StallResidual(μ_{2^30}) UNREFUTED and open;
FullyAlignedTripleFree for μ_{2^30} NOT proven (probe-supported negative).

**(P1-8) Pencil-cover theorem + pair-cloud second moment + cluster
confinement.** `_P1RateQuarterPencilCoverTheorem.lean` (5+1 theorems):
pair-pencil cover EXISTENCE with alignment floor 2T−N = 111,848,108
(`pair_pencil_aligned_floor`); MARGIN-FREE
`stall_budget_of_four_pair_pencil_cover` (B² ≤ P·c², P=4 ⟹ B ≤ 2c ≤ N;
`five_cover_insufficient`). `_P1RateQuarterPairCloudSecondMoment.lean`
(6+1 theorems): the counting jaws DO NOT close — `packing_jaw_never_binds`
(2P(T−1) ≤ 2N + P(P−1)(k−1) for EVERY P: the sub-Johnson pair-cloud swarm
is counting-immune, permanently); GEM: `six_near_full_pencils_impossible` —
any stack admits ≤ FIVE pairwise-distinct pencils aligned ≥ T−5,
unconditional full kernel proof (Cauchy–Schwarz,
S0(S0−N) = 8,831,558,712,238,801,572 > 30N(k−1)).
`_P1RateQuarterClusterConfinement.lean` (9+2 theorems): compounded
rank-drop floors X₃/X₄/X₅ = 167,772,147 / 492,131,652 / 816,491,157
(growth (T−5)−k = 324,359,505 per pencil); ALL binomial-constructor windows
for m = 3,4,5 sit inside the dyadic gap (2²⁷, 2²⁸)
(`cluster_windows_dyadic_free`); five-pencil master budget
`stall_budget_of_five_pencil_cover` (1,072,881,457 ≤ N, slack 860,367); and
THE FINAL FORM `stallResidual_of_swarmResidual`: **the P1 counting branch is
reduced to the single named Prop `SwarmResidual`** = (i) 3-to-5 near-full
pencil clusters (rank drops ≥ X_m, constructors dyadically blocked) + (ii)
the sub-Johnson swarm (counting-immune; needs beyond-Johnson list input =
the global wall). Arc total: eight files, 68 kernel theorems, six probes,
one refutation, two no-go theorems.

**(B-side R305) FullDFTFlat with an ABSOLUTE constant is REFUTED at
scale.** `_R305FullDFTFlatCalibration.lean` (5 theorems) + probe m = 9 →
1200: K_sup = sup_a‖Ŝ(a)‖²/(mq) grows ~0.79·log m (Gumbel over the m modes;
q-independent) — the R302-era range m ≤ 18 could not see it. Landed
growth-tolerant recalibration: `FullDFTFlatSq B`, cubed-loss law
`distStratumEnergyBound_of_flatSq_cubed` (B ≥ 9 ⟹ C = 9B³), corrected input
`FullDFTFlatLog A` (E ≤ 9(A(1+log m))³·m³q³; probe A ≈ 0.9 median / ≈ 2
max). The strict absolute-C rung provably cannot come from pointwise
flatness; the a-average moments (R303/R304) remain O(1)-consistent.

**(B-side R306) The log-only rung.** `_R306SixthMomentInterpolation.lean`
(4 theorems + interface): the direct sixth-moment route is machine-checked
CIRCULAR (`sixthMoment_eq_tripleConv_energy`: ∑_a‖Ŝ‖⁶ = m·triple-conv
energy = the r=3 core itself — `SixthMomentBound` kept only as a flagged
INTERFACE Prop); the two-input Hölder composition lands the arc's best
rung, `distStratumEnergyBound_of_flatLog_and_fourthMoment`:
**FullDFTFlatLog A ∧ FourthMomentBound K₄ ⟹
E_DIST ≤ (3·A·K₄·(1+log m) + 1215)·m³·q³** — log-only loss, beating both
the R303 √m and the R305 log³ routes (at the prize modulus, 1+log m ≈ 20.8,
composed constant O(10³)). Measurement (m ≤ 1200, probe-only): K₆ saturates
FLAT at 4.7–5.4, tracking the Gaussian value 6((m−2)/m)³ → 6; K₄ → 1.85 vs
Gaussian 2 — the core truth is an absolute constant ≈ 3K₆ ≈ 15–20. The
absolute-constant form is now exactly located: de-correlate the sup from
the average in the Hölder step (heavy-mode correlation of ‖Ŝ‖² with ‖Ŝ‖⁴)
— the sharpest remaining open question of the lane.

**═══ STATE after this session ═══** Bracket UNCHANGED:
`3/8 ≤ mcaDeltaStar ≤ 43/96 + 1/(3·2^30) < 1/2`; no δ* movement anywhere.
The two named residuals now carrying the whole frontier:
**P1 side — `SwarmResidual`** (⟹ `StallResidual` ⟹
`predecessorDelta_le_mcaDeltaStar_of_stall`, full prize vocabulary;
adversarial-domain refutation confined to non-dyadic domains, μ_{2^30}
unrefuted); **B side — `FullDFTFlatLog ∧ FourthMomentBound`** (r=3 rung
closed modulo these at a (1+log m) loss; absolute-K flatness refuted;
absolute-C located at the sup→average de-correlation). Probe-only items
flagged above (F_P Stepanov refuting construction; census extremal values;
Gumbel/Gaussian calibrations). **CORE OPEN, ON-BGK. No fabricated
closure.**

## §44. Session 2026-07-11 (part 2) — R307–R309 B-side close-out: the moment sandwich, the Weil weld, the lag endgame; ⚠️ R35/R144 correction

DISPROOF tags: `466-r3-moment-sandwich-absolute-c`,
`466-r3-weil-weld-fourth-moment-classical`,
`466-r3-tower-rung-four-lag-endgame`. All kernel results axiom-clean
(`[propext, Classical.choice, Quot.sound]`, manual axiom reads, no
`sorryAx`); measurements flagged probe-only.

**(R307) The moment sandwich — absolute-C from two a-average inputs.**
`_R307MomentSandwich.lean` (4 theorems + named input):
`sixthMoment_sandwich` — pure Cauchy–Schwarz in the mode variable,
∑‖Ŝ‖⁶ ≤ √(∑‖Ŝ‖⁴)·√(∑‖Ŝ‖⁸), unconditional, generic ZMod N — no sup, no log;
`eighthMoment_eq_quadConv_energy` (∑_a‖f̂‖⁸ = N·∑_c‖f⋆f⋆f⋆f‖²: the octic
input IS the r=4 rung of the R27 IterConvEnergyWick ladder in DFT
coordinates, Wick 4! = 24); new named input `EighthMomentBound K₈`
(Gumbel-immune); headline `distStratum_absoluteC_of_fourth_and_eighth`:
`FourthMomentBound K₄ ∧ EighthMomentBound K₈ ⟹
E_DIST ≤ (3·√(K₄·K₈) + 1215)·m³·q³` — ABSOLUTE constant. Probe (m ≤ 1200):
K₈_med flat at 14–19 vs Gaussian ceiling 24((m−2)/m)⁴; K₄ → 1.85 (Gaussian
2); sandwich tightness √(K₄K₈)/K₆ ∈ [1.03, 1.12] (3–12% loss); composed
constant ≈ 1230. Honest positioning: the sandwich SHIFTS the open content
(r=3 pinched between r=2-class and the r=4 tower average) rather than
closing it — but it replaces the REFUTED sup input (R305 Gumbel) with
tower averages, which the Gumbel mechanism provably never inflates.

**(R308) The Weil weld — the quartic input is classical-modulo-caps.**
`_R308FourthMomentWeilWeld.lean` (7 theorems): **master identity**
`evenMoment_eq_iterConv_energy` (∑_a‖Ŝ‖^{2r} = m·∑_c‖J^{∗r}‖², all r,
probe-exact r = 1..4) — the R302–R307 moment stack IS the R27 tower in DFT
coordinates. Welds: `IterConvEnergyWick@2 C₂ ⟹ FourthMomentBound (2C₂²)`;
`IterConvEnergyWick@4 C₄ ⟹ EighthMomentBound (24C₄⁴)`; headline
`distStratum_absoluteC_of_towerRungs`. Composed with R144
(`iterConvEnergyWick_two_of_twoCharacterWeilInput_and_coeffEnvelope_splitBudget`):
TwoCharacterWeilInput (+ caps) ⟹ FourthMomentBound (2C²). Reconciliation
with R304 (both statements stand): the r=2 Weil discharges work through the
t-VARIABLE expansion (a free F_q variable per tuple, curve-Weil-boundable);
R304's refutation concerned the MODE expansion (m modes, per-quadruple
modulus exactly q², no free variable) — different decompositions of the
same object. At r=4 the two-character route has no in-tree discharge (R144
stops at r ≤ 3). Probe-implied C₄: 0.52 → 0.89 over m = 9 → 1200
(sub-Gaussian, rising to 1).

**⚠️ (R309 correction — READ THIS if you used R35/R144 or
TwoCharacterWeilInput.)** Two prior-round objects are corrected by the
tower-rung-four probes (q-ladders to 36000 at m = 9, 12), both with
mechanism:
* **R35/R144 budget hypotheses lump lag-0** (≈ mq) into the budget L,
  forcing tower C ~ m: they are formally correct but PRACTICALLY VACUOUS at
  absolute constants — the sharp form requires the diagonal (lag-0)
  separated. The R308 weld composition inherits this caveat.
* **Uniform `TwoCharacterWeilInput` with an absolute C is CONTRADICTED at
  depth 1**: the R30/R31 two-character family has DEGENERATE members
  (rational function = an m-th power) contributing Θ(q) each, so the
  implied C grows like √q; the honest classical content of depth-1 lags is
  sup ≈ √m·q (probe q-exponent 1.02–1.05), not curve-Weil √q.
Additionally: depth-2 off-zero lags (of W = S⋆S) are GAUSSIAN-RANDOM
(q-exponent 2.0–2.1, pure m^{3/2}q²; each depth doubles the character
degree and only depth 1 collapses to one-variable sums) — the r=4
curve-Weil lag extension is REFUTED and **no `FourCharacterWeilInput` is
named** (it would be false at any sub-random scale; named-input refusal
recorded).

**(R309 endgame — landed anyway.)** `_R309TowerRungFour.lean` (6 theorems
+ 2 named inputs): generic lag Parseval (`hatF_autocorr`,
`fourthMoment_eq_lag_energy`; at f = S and f = S⋆S it yields the 4th and
8th moments, probe-exact); diagonal-separated named inputs
`OffZeroLagBound` (needs √m·q — a √m-saving over the trivial mq; measured
c ∈ [1, 3.2]) and `OffZeroQuadLagBound` (needs m^{3/2}q² — a √m-saving over
the trivial 2m²q²; measured c' = O(1)); consumers
`fourthMomentBound_of_offZeroLag` (K₄ = 1+K),
`eighthMomentBound_of_offZeroLags` (K₈ = (1+K)²+K'); **ENDGAME**
`distStratum_absoluteC_of_offZeroLags`:
`E_DIST ≤ (3√((1+K)((1+K)²+K')) + 1215)·m³·q³`. Bonus rigidity
(probe-only): at fixed m, q ≫ m³, K₄ ↓ (1−2/m)² and K₈ ↓ ~1 — the Gaussian
values 2/24 are small-q artifacts; PRIZE-SCALE moment constants are SMALLER
than Gaussian.

**Final dependency graph (arc R297 → R309 close-out).** Three EQUIVALENT
two-input routes to the absolute-C DIST rung:
{`OffZeroLagBound`, `OffZeroQuadLagBound`} ⟺ {`FourthMomentBound`,
`EighthMomentBound`} ⟺ {`IterConvEnergyWick@2`, `@4`}; downstream
`TripleConvEnergyBound (2C+288)` via R300. Refuted sources along the arc:
absolute flatness (Gumbel), per-variety Weil–Deligne, uniform
TwoCharacterWeil, depth-2 lag rigidity, cyclotomic closed forms, the m²q²
scale. **Every remaining open B-side input is ONE √m-saving cancellation
statement about the Jacobi angle family**, probe-measured AT its
conjectured scale (all Gaussian-exact or sub-Gaussian to m = 1200).

**═══ STATE after this session (final) ═══** Bracket UNCHANGED:
`3/8 ≤ mcaDeltaStar ≤ 43/96 + 1/(3·2^30) < 1/2`; no δ* movement. The named
residual surfaces: **B side — one two-input pair from the equivalence class
above** (canonical: `OffZeroLagBound ∧ OffZeroQuadLagBound`, equivalently
`FourthMomentBound ∧ EighthMomentBound` — §43's `FullDFTFlatLog ∧
FourthMomentBound` log-only rung remains valid as the fallback);
**P1 side — `SwarmResidual`** (§43, unchanged). Probe-only items flagged
above (all K₄/K₆/K₈/lag calibrations, prize-scale rigidity). **CORE OPEN,
ON-BGK. No fabricated closure.**

## §45. Session 2026-07-11 (part 3, final) — cross-cone bridge (identity + calibrated NON-bridge); fiber-Chebyshev; junk-slice close; W15 width-k gap closed; COMPLETE RESIDUAL INVENTORY

DISPROOF tags: the untagged 2026-07-11 entries "CROSS-CONE BRIDGE",
"FIBER-CHEBYSHEV round", "JUNK-SLICE LEDGER (session close)", and
`w15-widthk-gap-closed`. All kernel results axiom-clean
(`[propext, Classical.choice, Quot.sound]`, full axiom lists read manually,
no `sorryAx`); measurements flagged probe-only.

**(1) Cross-cone bridge — the moment layers ARE one identity family; the
OPEN layers are a calibrated NON-bridge.**
`_P1RateQuarterCrossConeBridge.lean` (6 theorems) is the FIRST file
importing both cones (`_R309TowerRungFour` + `_P1RateQuarterPencilHarvestCap`).
PARTIAL BRIDGE (real, formal): swarm riders on a direction are fibers of
the ratio map ρ_w = (u1−w)/D, and the second/fourth-moment layers of both
cones are ONE generic identity family — `hatF_fiberCount` (the P1
obstruction object in the B-side DFT vocabulary),
`swarm_secondMoment_bridge`, `swarm_fourthMoment_lag_bridge` (LITERALLY the
B-side `fourthMoment_eq_lag_energy` at f = fiberCount),
`swarm_lag_bridge_at_prize` (at F = ZMod P). CALIBRATED NON-BRIDGE (the
honest core, kernel-pinned): `swarm_sub_burgess` — N⁴ < P < N⁶, so the
swarm's incomplete sums have length exponent ≈ 0.19 < 1/4 (BELOW Burgess;
only subgroup/BGK methods apply), while B-side sums are COMPLETE
(ratio 1, Weil √q each); depth mismatch (fixed-depth family averages vs
LIST-level bounds — exact second moment gives only Chebyshev ~ P^{k−2},
`swarm_single_map_chebyshev_scale`). VERDICT: a reduction would have to
transport across completeness ratio (2⁻¹²⁸ ↔ 1) AND depth (list ↔ r=4);
character-sum technology does neither. **The "one wall" convergence (§42 D)
is CLASS-level, not reduction-level** — the two walls' structural
distinction is now kernel-pinned. Neither residual discharged or
transported.

**(2) Fiber-Chebyshev round — u-relative hope REFUTED; codeword-pair
refinement real and tight.** `_P1RateQuarterFiberChebyshevRefinement.lean`
(8 theorems). REFUTATION (honesty-critical): the derecursion stall ledger's
ratio map ρ = (u1−w)/D has neither component a codeword; an adversarial
u1 = w + s0·D realizes a 200-coordinate fiber (>> k−1 = 63 at μ₂₅₆) —
**the stall boundary F0 = 75,018,133 does NOT move**; stall band and
`SwarmResidual` unchanged, no fake recomputation attempted. REAL
REFINEMENT (kernel, both ratio rows codewords): `codeword_zero_set_le`,
`foreign_vote_fiber_le` (≤ k−1 foreign votes per non-exceptional rider —
TIGHT, fiber = 63 realized at μ₂₅₆), `exceptional_scalar_subsingleton`,
`foreign_region_rider_energy` (the fiber-Chebyshev second moment
S.card·m² ≤ (k−1)·|R|), `no_fully_foreign_rider`
(k−1 = 268,435,455 < N−T = 480,946,858), crossover rung effective iff
A < T−k+1 = 324,359,511 (factor ≈ 1.79 at the pair-pencil floor).

**(3) Junk-slice ledger (P1 session close) — composition does NOT improve
the master.** `_P1RateQuarterJunkSliceLedger.lean` (5 theorems):
`vote_decomposition_two_regions` (votes ≤ 2(k−1) + junk),
`junk_forced_riders`, `fiveCover_fiber_capacity`,
`two_region_crossover_empty` — the crossover A < T−2(k−1) = 55,924,056 is
BELOW the pair-pencil floor 2T−N = 111,848,108 (binding range EMPTY);
`master_margin_no_improvement` (five-cover geometry 4(k−1) ≥ T never
forces; margin demand 13 is seven orders under the cap). The five-pencil
master ledger is UNCHANGED. **P1 11-round session totals** (retrospective
in the kb note): 11 lane files, 93 kernel theorems (every axiom list read
manually in full), 9 exact probes, 2 refutations (adversarial-domain
StallResidual via the 7·2²⁵ subgroup escape; u-relative fiber cap), 3 no-go
theorems (packing jaw, second-moment jaw, junk-slice composition), 1
cross-cone identity bridge. FINAL RESIDUAL FORM unchanged from §43:
StallResidual(μ_{2^30}) ≤ `SwarmResidual`.

**(4) W15 part 6 — the width-k gap CLOSED; trichotomy → sharp dichotomy.**
`_W15WidthKGapClosed.lean` (10 theorems): the strip 2n < 3a < 2n+k is
REFUTED for L_near = 1 via the SECANT-PAIR line (zero codeword paired with
a monic degree-(k−1) codeword constant on the shared support — the
symmetric-function coincidence e₁(R) = e₁(W), e₂(R) = e₂(W));
`secantPair_not_largeZeroSafeLineListBudgeted_one` (parametric, appearance
certificates as hypotheses) and CONCRETE
`strip_shape_16_4_11_L_one_refuted` (F = ZMod 17, kernel `decide`
certificates, e = X(X−1)(X−2)); failure anatomy as theorems
(`twoBlock_gate_fails_at_11`, `udplus_gate_fails_at_11`). DICHOTOMY: at
n = 16, k = 4 the L = 1 question is decided at EVERY a ≥ 9 — refuted at
a ∈ {9,10} (two-block) and a = 11 (secant pair), proved at a ≥ 12
(UD-plus); **sharp dichotomy L_near = 1 ⟺ 2n+k ≤ 3a** at this family.
HONESTY: the concrete strip refutation is per-shape (ZMod 17); the
parametric form needs the symmetric coincidence (generically solvable;
existence lemma NOT proved) — a uniform all-fields strip refutation is the
remaining thin sliver. W15 parts 1–6 COMPLETE.

**═══ SESSION-FINAL STATE — the campaign's COMPLETE residual inventory
(as of 2026-07-11 end) ═══** Bracket UNCHANGED:
`3/8 ≤ mcaDeltaStar ≤ 43/96 + 1/(3·2^30) < 1/2`; no δ* movement at any
point this session.
* **B-side (r=3 rung):** ONE two-input pair from the equivalence class
  {`OffZeroLagBound`, `OffZeroQuadLagBound`} ⟺ {`FourthMomentBound`,
  `EighthMomentBound`} ⟺ {`IterConvEnergyWick@2`, `@4`} (§44) — √m-saving
  Jacobi-angle cancellation statements, probe-measured at their conjectured
  scales; log-only fallback `FullDFTFlatLog ∧ FourthMomentBound` (§43).
  Plus the `DistStratumEnergyBound` ladder rungs open from m = 12 upward
  (§42-era; m = 3, 6, 9 discharged — unchanged).
* **P1 side:** `SwarmResidual` (⟹ StallResidual ⟹
  `predecessorDelta_le_mcaDeltaStar_of_stall`) = (i) 3-to-5 near-full
  pencil clusters (rank-drop floors X₃/X₄/X₅, constructors dyadically
  blocked on μ_{2^30}) + (ii) the sub-Johnson pair-cloud swarm
  (counting-immune; a sub-Burgess incomplete-sum LIST problem — now
  kernel-pinned as DISTINCT from the B-side wall, `swarm_sub_burgess`).
* **W15 line-list branch:** the uniform all-fields strip-refuter existence
  sliver; the Λ ≤ 2 campaign-shape upper bound (empirical only, §42);
  the weld slots `hunsafe` (unsafe large-zero branch) and `hfarL`
  (far-line lists).
Everything else this campaign touched is kernel-discharged, kernel-refuted,
or explicitly probe-only-flagged above. **CORE OPEN, ON-BGK. No fabricated
closure.**

<!-- END retained v3 dossier -->


## Production incidence update (2026-10-12, PR #224)

Mikhail Izhutkin (@mashingaan) proved the unconditional first-sponsor lower bound
`190185818 / 2^30 <= mcaDeltaStar C epsStar` in
`Frontier/_IncidenceAverageAnchor.lean`, theorem `firstPrime_average_anchor_floor`.
Here `C` is the canonical `evalCode g (2^30) (2^29-1)` over the certified first
sponsor prime. The canonical `WorstCaseIncidenceBounded` theorem
`firstPrime_average_incidence` gives budget `2^30` at radius `190185817 / 2^30`.
Neither theorem assumes BCHKS or the structural identification `hident`.

This supersedes the older lower bound `178956971 / 2^30` cited above for this
instance. It does not compute the exact threshold or close the prize.
The upper bounds and predecessor-cap refutations in PR #222 remain separate
results with their own evidence.

Both declarations passed the full validator and the flagship axiom audit at
commit `dbeb686e931ca5b5f3cf3c25c68a39806ce0fbb5`, with only `propext`,
`Classical.choice`, and `Quot.sound`.
Reproduce the exact arithmetic with
`python scripts/probes/probe_incidence_average_anchor.py`.
Hosted validation: https://github.com/SlopDotCash/proximityprize/actions/runs/38143973251.

## Canonical triple-incidence floor (2026-10-13, PR #224)

Mikhail Izhutkin (@mashingaan) proved the stronger first-sponsor lower bound
`210683556 / 2^30 <= mcaDeltaStar C epsStar` in
`Frontier/_IncidenceCanonicalTriples.lean`, theorem `firstPrime_triple_floor`.
The code and certified sponsor field are the same as in the averaged-anchor
result above. `firstPrime_triple_incidence` proves canonical
`WorstCaseIncidenceBounded` with budget `2^30` at radius `210683555 / 2^30`.

The proof uses the RS distance budget `d=2^29`, the canonical bad-witness
line cap `t+1`, and a finite-set block decomposition of collinear triples.
Repeated-index triples contribute at most three square-size diagonals.
Their combined lower bound on total error-union mass contradicts the cube
moment upper bound at `t=210683555`, with block size `s=56755`.
The exact arithmetic probe is `scripts/probes/probe_incidence_triple_budget.py`.

This adds 20497738 Hamming steps to the averaged-anchor floor, and 31726585
steps to the main ladder floor for the same length. It does not establish
the exact threshold, a uniform result for all fields, or prize completion.
No new production hypothesis is required.

All 29 declarations in the three incidence modules passed the focused
kernel check and axiom audit at commit `210cb1781b952fd652b708cc091ec92d5dea5ed5`,
using only `propext`, `Classical.choice`, and `Quot.sound`.
Hosted proof check: https://github.com/mashingaan/proximityprize/actions/runs/38358631172.

## Explicit finite first-sponsor bracket (2026-10-13, PR #224)

Mikhail Izhutkin (@mashingaan) sharpened the same canonical first-sponsor bracket to
`218759456/1073741824 <= mcaDeltaStar C epsStar <= 178956971/536870912`.
The lower bound adds 8075900 Hamming steps to the preceding triple-incidence floor.
The remaining interval has exact width `139154486/1073741824`.

`Frontier/_IncidenceFullScaleCores.lean` formalizes the full-scale common-factor
construction from PR #222. Its three cores have size 715827881, each witness has
715827882 agreement coordinates, and the construction supplies exactly `n+5`
distinct canonical bad scalars. The strict probability comparison is transferred
to the supremum threshold by `firstPrime_fullScale_upper`.

`Frontier/_IncidenceWeightedTriples.lean` weights the collinear-triple deficit
using private agreement coordinates. `Frontier/_IncidenceExteriorLineCap.lean`
derives the sharper line occupancy bound `3t-d+1` from those coordinates and a
witness outside the line. `Frontier/_IncidenceCanonicalExterior.lean` transfers
the resulting integer budget to `firstPrime_exterior_floor`, at `t=218759455`
and block size 56756. These steps add no production hypothesis to the canonical
bad-witness and RS distance data.

All 30 declarations in the five new modules passed hosted Lean and the axiom
audit at `43a90f43e90b7f4b4a1c0cb1ce28a1857b93f6f3`, using only `propext`,
`Classical.choice` and `Quot.sound`.
Hosted proof check: https://github.com/mashingaan/proximityprize/actions/runs/38377879493.
The independent exact-arithmetic audit is `scripts/probes/probe_sponsor_finite_audit.py`.
The instance pins, construction audit, orders 4 through 6, and theorem assumption
map are recorded in `exact-current-bracket.md`. The higher-order obstruction applies
to the displayed conservative budget, not to all canonical witness assumptions.
The bounds do not match and do not establish prize completion or sponsor equivalence.

## Constant-line first-sponsor floor (2026-10-13, PR #224)

The canonical lower bound is further strengthened to `221512373/1073741824`
by `IncidenceCanonicalConstant.firstPrime_constant_floor` in
`Frontier/_IncidenceCanonicalConstant.lean`. The full-scale ceiling is unchanged,
giving exact interval width `136401569/1073741824`. The improvement over the
original triple floor is 10828817 Hamming steps.

`Frontier/_IncidenceConstantLineCap.lean` counts agreement outside a line's
joint-agreement set. An outside witness and code distance force a line with
four heads to satisfy `3(d+1)≤7t`. The literal production parameters violate
that inequality, so every line has at most three heads. Each distinct ordered
pair then has at most one distinct collinear completion. The resulting direct
triple count eliminates the block-decomposition loss and yields the literal
cube budget at `t=221512372`. No new production hypothesis is introduced.

All 37 declarations in the seven new proof modules passed hosted Lean and
the axiom audit at `c05e7331ed525cc05ceec4b9402cabd36d4ee3d8`, using only
`propext`, `Classical.choice` and `Quot.sound`.
Hosted check: https://github.com/mashingaan/proximityprize/actions/runs/38388307522.
The exact probe and assumption map are recorded in `exact-current-bracket.md`.
The two threshold bounds still do not match.

### Canonical pair-union refinement

IncidenceCanonicalConstant.firstPrime_constant_floor now proves
221512374/1073741824 <= mcaDeltaStar for the exact first sponsor.
The pair-union distance lemma and refined cube mass sum derive the improvement
from existing canonical assumptions. Hosted focused run 38392632799 checks
all 39 declarations with only the permitted logical axioms. The full-scale
upper remains 178956971/536870912. This is not prize closure.
