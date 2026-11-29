# First-prime half-rate MCA: an exact allocation criterion on 17,605,043 counts

Cell: first named prime `P1 = 2^30 (2^128 + 192) + 1`, rate `1/2`, `n = 2^30 = 4h`, `k = 2^29`,
budget `B = floor(P1/2^128) = n`. The first failing error count lies in
`[268,435,457; 313,174,699]`, both ends kernel-checked
([audit](audits/2026-11-28-p1-mca-half.md)). This note does **not** move either end. It reduces
the first `17,605,043` counts of the window to one explicit finite test, kernel-checks that
reduction in both directions, and identifies the algebraic object behind the first two counts.

Labels: **KERNEL-CHECKED** means the `lean-check` wrapper returned OK on the final file, with
`#print axioms` reporting only `propext`, `Classical.choice`, `Quot.sound`. **WRITTEN PROOF**,
**COMPUTED** (saved script), **CONDITIONAL**, **CONJECTURED** as in the campaign guide.

## 1. The allocation criterion (KERNEL-CHECKED)

[P1HalfFourHeadAllocationIff.lean](../../../ArkLib/Research/ProximityGap/Frontier/P1HalfFourHeadAllocationIff.lean)

Let `dom : I ↪ F` be injective. `HasFourHeadAllocation dom k T` asks for

* four distinct polynomials `f_0 = 0, f_1, f_2, f_3` of degree at most `k - 2`, and
* a choice, at every coordinate `x`, of either a *hole* or one head `i(x)`,

such that every head's *occupied core* `K_i = {x occupied : f_i(x) = f_{i(x)}(x)}` has at least
`T` coordinates, and the *capacity*

  `#{occupied x : some f_i(x) ≠ f_{i(x)}(x)} + Σ_{holes x} #{f_0(x), …, f_3(x)}`

exceeds `n`. This is the 15-partition allocation test of
[four-head-partition-allocation.md](four-head-partition-allocation.md): choosing a head at `x`
chooses the block of its equality class, and "capacity > n" is "excess (1) > 0".

**Theorem (`over_budget_iff_allocation`).** For `0 ≤ j ≤ 17,605,042`, every finite field of
characteristic above `6,404` with more than `16 n^2` elements, every injective domain of length
`2^30` and every positive interleaving width,

  `n/|F| < ε_MCA((268,435,457 + j)/n)  ⇔  HasFourHeadAllocation dom 2^29 (805,306,366 - j)`.

**Theorem (`firstPrime_mcaDeltaStar_ge_iff`).** On the literal first-prime code at every
positive width, for `0 ≤ j ≤ 17,605,042`,

  `(268,435,458 + j)/2^30 ≤ δ*_MCA  ⇔  ¬ HasFourHeadAllocation firstDomain 2^29 (805,306,366 - j)`.

So on `[268,435,457; 286,040,499]` the first failing count is
`268,435,457 + min{j : HasFourHeadAllocation firstDomain 2^29 (805,306,366 - j)}`, if that
minimum is at most `17,605,042`, and the first failure exceeds `286,040,499` otherwise. The
allocation test is monotone in `T` (`HasFourHeadAllocation.mono`).

*Necessity* (`allocation_of_cover`, new). The kernel-checked four-head cover
`CarbonMCAP1HalfQuarticInterval.four_collinear_cover_interval` gives four collinear heads
`W_i = W_a + f_i · (A_0, R_0)` covering every bad scalar, with cores of size `≥ t - 1` and a
coprime nonconstant direction. Take the multipliers `f_i` (degree `≤ k - 1 - s ≤ k - 2`) and
choose at each coordinate any head whose joint core contains it, or a hole. Two heads agree at a
coordinate iff their multipliers agree, because the direction never vanishes there; hence each
occupied core contains the joint core. Every bad label has a fresh coordinate outside its head's
joint core (no joint explanation). An occupied coordinate is fresh for at most one label (the
primitive-direction scalar `-A_0(x)/R_0(x)`) and for none if all four heads agree there; a hole
is fresh for at most one label per distinct head value. Summing gives `#bad ≤ capacity`.

*Sufficiency* is `FourHeadPartitionAllocation.realize` (already in tree), using
`capacity ≤ 4n` (`capacity_le`) for the field-size condition.

Before this note the allocation test was kernel-checked only in the sufficiency direction
(`realize`); its necessity was a written argument (the written test covers
`268,435,457 ≤ e ≤ 286,331,153`; the `290,654` counts above `286,040,499` remain written-only).
At the single count `268,435,457` the separate punctured-list criterion
`HalfSuccessorListEquivalence.first_prime_iff` was already kernel-checked.

## 2. Hole conservation and the defect of a four-tuple (KERNEL-CHECKED)

Let `T` be the core requirement, `m(x)` the number of occupied cores containing `x`.

**`holes_bound`.** `3·|holes| + 8T + 12 ≤ 3n + 6k` for every allocation of four distinct
polynomials of degree `≤ k - 2` with all cores `≥ T` (no capacity hypothesis). Proof: sum
`(m - 2)(m - 3) ≥ 0` (value `6` at holes) and use `Σ m = Σ |K_i| ≥ 4T`,
`Σ m^2 = Σ_{i,j} |K_i ∩ K_j|`, `|K_i ∩ K_j| ≤ #roots(f_i - f_j) ≤ k - 2`.

**`capacity_le_holes`.** `capacity + #{occupied unanimous x} ≤ n + 3·|holes|`.

**`holes_of_over_budget`** ([P1HalfFourFiberStratum.lean](../../../ArkLib/Research/ProximityGap/Frontier/P1HalfFourFiberStratum.lean)).
An overrun at `268,435,457 + j` (`j ≤ 17,605,042`) has an allocation with
`1 ≤ |holes|` and `3·|holes| ≤ 4 + 8j`. At `j = 0` there is exactly one hole (it plays the role
of the puncture of the punctured four-word list, see §3); at `j = 1` there are between one and
four.

**Defect.** At each coordinate the four values `f_i(x)` have one of five equality types; charge
`3, 2, 4, 0, 3` to *all distinct, 2+1+1, 2+2, 3+1, all equal*. The defect `W(f)` is the sum of
the charges over the domain, and `tripleCount(f)` the number of exact `3+1` coordinates.
[P1HalfAllocationDefect.lean](../../../ArkLib/Research/ProximityGap/Frontier/P1HalfAllocationDefect.lean)

* **`site_ineq`.** For four values in any type with decidable equality and every option
  (hole or head), `3·labels + 6·m + charge ≤ 15 + #ordered equal pairs`. Kernel-checked by
  `decide` over all `4^4` patterns and five options after canonical relabeling. The equality
  cases are: hole at an all-distinct coordinate, largest block at every other type
  (`probe_site_inequality.py` prints the slack table).
* **`defect_bound`.** Any allocation with cores `≥ T` and capacity `> n` has
  `W(f) + 24T + 27 ≤ 12n + 12k` (sum `site_ineq`; ordered equal pairs total
  `≤ 12(k - 2)` by root counting).
* **`near_pencil_of_over_budget`.** An overrun at `268,435,457 + j` (`j ≤ 17,605,042`) forces
  four distinct polynomials `f_0 = 0, f_1, f_2, f_3` of degree `≤ 536,870,910` with
  `W(f) ≤ 21 + 24j`; in particular their values split exactly `3+1` at all but at most
  `(21 + 24j)/2` coordinates of the domain.
* **`firstPrime_safe_of_tripleCount`.** On `P1`, if every such four-tuple on the canonical
  subgroup has `2·(n - tripleCount(f)) > 21 + 24j`, then `(268,435,458 + j)/2^30 ≤ δ*_MCA`
  at every positive width.

So the lower end of the window is bounded through **one extremal integer** (a sufficient
condition for safety, not an equivalence):
`M_31 = max tripleCount(f)` over four distinct polynomials of degree `≤ 2^29 - 2` on
`μ_{2^30} ⊂ F_P1`: the first failure is at least
`268,435,457 + max(0, min(17,605,043, ⌈(2(n - M_31) - 21)/24⌉))`. In particular **`M_31 ≤ n - 11`
would make 268,435,457 safe**, and `M_31 < 862,481,310 ≈ 0.803 n` would push the first failure
past `286,040,499`.

**`tripleCount_le`** (KERNEL-CHECKED). `tripleCount(f) + 4 ≤ 2k` for every four distinct
polynomials of degree `≤ k - 2`: an exact `3+1` coordinate has `f_0 = f_1` or `f_2 = f_3` there
(`triple_pair`, by `decide`), and each of these two differences has at most `k - 2` roots.

**`first_count_tripleCount`** (KERNEL-CHECKED). An overrun at `268,435,457` errors forces a
four-tuple with `n - 10 ≤ tripleCount(f) ≤ n - 4`. By the error-pattern classification of
[first-prime-punctured-four-list.md](first-prime-punctured-four-list.md) an actual overrun there
has `tripleCount = n - 6, n - 8` or `n - 5` (five, six or three overlap sites; WRITTEN PROOF).
With that classification `M_31 ≤ n - 9` already suffices for safety at `268,435,457` (WRITTEN
PROOF; the kernel-checked sufficient condition is `M_31 ≤ n - 11`). The converse fails: a
four-tuple with triple count in `[n - 10, n - 4]` need not come from an overrun. An exact
four-fiber pencil (triple count `n - 4`) yields allocations only at the second count; at
`n = 16` its best total punctured agreement is 39, below the 40 an overrun needs.

WRITTEN PROOF (structure of large triple counts). With `Σ_l |S_l| ≥ n - c` every pair bound is
within `c - 4` of tight, so `f_1 = L_{S_2} L_{S_3} u_1`, `f_2 = L_{S_1} L_{S_3} u_2`,
`f_3 = L_{S_1} L_{S_2} u_3` and `L_{S_2} u_1 - L_{S_1} u_2 = L_{S_0} u_{12}` (and its three
analogues) with all cofactors `u` of degree `≤ c - 4`. In particular, at every point of `S_0`
where the cofactors do not all vanish, `(L_{S_1} : L_{S_2} : L_{S_3})` equals
`(u_1 : u_2 : u_3)`, a point of a rational curve of degree `≤ c - 4`.
For `c = 4` the cofactors are constants and the four `L_{S_l}` are four full fibers of one pencil.

## 3. The first two counts

### `268,435,457` (`j = 0`)

Exactly one hole (KERNEL-CHECKED, `holes_of_over_budget`). The allocation test at
`T = 805,306,366` and the punctured four-word list of
`HalfSuccessorListEquivalence.first_prime_iff` are both kernel-checked equivalent to failure, hence
to each other; directly, the unique hole is the puncture and the occupied values form the
punctured received word (WRITTEN PROOF). The list forces two coupled three-full-fiber pencils of
degree `2^28 - 1` (`HalfSuccessorSplitWronskian`, KERNEL-CHECKED in tree). Over `C` these do not exist (odd part
`2^28 - 1 > 3`). **The existence of the list over `F_P1` is not decided here.**

### `268,435,458` (`j = 1`): the next count and its object

If `268,435,457` is safe, the next unresolved count is `268,435,458`. By §1 failure there is
equivalent to `HasFourHeadAllocation firstDomain 2^29 805,306,365` (KERNEL-CHECKED). By §2 every
such allocation has `1 ≤ |holes| ≤ 4` (KERNEL-CHECKED). The exact conservation law behind
`holes_bound` is KERNEL-CHECKED as `holes_identity`: for every allocation,

  `Σ_{i≠j} |K_i ∩ K_j| + 6n = 4 Σ_i |K_i| + 6·|holes| + 2·N_1 + 2·N_4`,   `N_r = #{x : m(x) = r}`.

With `σ_1 = 12(k - 2) - Σ_{i≠j} |K_i ∩ K_j| ≥ 0` and `σ_2 = Σ_i |K_i| - 4T ≥ 0` this reads
`6·|holes| + 2·N_1 + 2·N_4 + σ_1 + 4·σ_2 = 12(k - 2) - 16T + 6n = 8 + 16j` at
`T = 805,306,366 - j`. At `j = 1` the four strata have slack `18, 12, 6, 0` for
`|holes| = 1, 2, 3, 4`. Every punctured four-word list of the first count lies in the one-hole
stratum.

**The four-hole stratum is exactly the four-full-fiber pencils of degree `2^28 - 1`**
(both directions KERNEL-CHECKED).

* KERNEL-CHECKED (`over_budget_of_four_fiber_pencil`): if four pairwise disjoint sets `S_0..S_3`
  of `268,435,455` coordinates have monic locators with `L_2 = α L_0 + β L_1` and
  `L_3 = γ L_0 + δ L_1`, then `f = (0, L_2 L_3, β L_1 L_3, δ L_1 L_2)` with the four leftover
  coordinates as holes is an allocation with cores `3·268,435,455 = 805,306,365` and capacity
  `n + 12`; one received pair has at least `2^30 + 12` bad scalars at `268,435,458` errors (any
  injective length-`2^30` domain, `|F| > (2^30 + 12)^2`). Nondegeneracy
  (`α, β, γ, δ, βγ - αδ ≠ 0`) follows from disjointness. Turning these bad scalars into
  `δ*_MCA ≤ 268,435,458/2^30` on `P1` also needs the `P1` budget comparison and
  `mcaDeltaStar_le_of_bad`; that composition is not stated as one theorem here.
* KERNEL-CHECKED (converse, `four_fiber_pencil_of_four_holes`): an allocation of four distinct
  polynomials of degree `≤ 536,870,910` with cores `≥ 805,306,365` and exactly four holes on any
  injective length-`2^30` domain yields four pairwise disjoint sets of `268,435,455` coordinates
  whose locators satisfy `L_2 = α L_0 + β L_1`, `L_3 = γ L_0 + δ L_1`. Proof: all slacks in
  `holes_identity` vanish, so every non-hole coordinate lies in exactly three cores, the
  missed-head classes `C_l` have `h - 1` elements, `f_i - f_j` vanishes on `C_k ∪ C_l` and is a
  nonzero multiple of `L_{C_k} L_{C_l}` by degree, and the triangles `(0,1,2)`, `(0,1,3)` give
  the pencil relations.

Over `C` this stratum is empty (three full fibers already need odd part `1` or `3`,
[dyadic-full-fiber-degree-spectrum.md](dyadic-full-fiber-degree-spectrum.md)). COMPUTED
(`probe_four_fiber_pencil_small.py`): the `n = 16` analogue (four disjoint 3-subsets of `μ_16`
with locators in one pencil) occurs among the primes `p ≡ 1 mod 16` below `1,300` only at
`p = 17`, where `μ_16 = F_17^×` (1,040 such quadruples), and at none of the other 24 primes.

## 4. What stops a decision at `268,435,457`

* The list forces three-split pencils of degree `d = 2^28 - 1` on `μ_{2^30}`. Every
  characteristic-zero exclusion in tree is Archimedean or cyclotomic (log-sine independence,
  dyadic descent). Transfer to `F_P1` needs each relevant cyclotomic integer to have norm below
  `P1 ≈ 2^158`, but its norm is only bounded by about `(4d)^{2^29}`. Odd degree rules out every
  pullback, rotation and reciprocal-involution structure (in tree), so a configuration over
  `F_P1` would have to be sporadic at full size.
* CONJECTURED (heuristic count): the expected number of three-split pencils of degree `d` on
  `μ_n ⊂ F_p` is about `(number of unordered triples of disjoint d-subsets) / p^{d-1}`, since a
  pencil imposes `d - 1` conditions on three monic locators. For `n = 2^30`, `d = 2^28 - 1`,
  `p = P1` the multinomial count is about `4^n = 2^{2·2^30}` and `p^{d-1} ≈ 2^{39.5·2^30}`, so
  the expectation is about `2^{-37.5·2^30}`. The same count at `n = 16`, `d = 5` gives about
  `24` at `p = 17`, `0.02` at `p = 97` and `10^{-12}` near `p = 3·10^4`, in line with the in-tree
  census in which degree-5 pencils on `μ_16` occur only at `p = 17`. So the list is expected not
  to exist and `268,435,457` is expected to be safe.
* We know of no Stepanov-type or character-sum argument that bounds three nearly full fibers of
  a rational map of degree about `n/4` on a subgroup of order `n`; the known bounds are effective
  only for maps of degree far below `n`.

**What would finish the job.** For the lower end it suffices to show `M_31 ≤ n - 11` on
`μ_{2^30} ⊂ F_P1` (no four polynomials of degree `≤ 2^29 - 2` split exactly `3+1` at `n - 10`
or more coordinates); more generally `M_31 < n - (21 + 24j)/2` gives safety at
`268,435,457 + j`. For the upper end within `[268,435,457; 286,040,499]` one needs a four-tuple
with an allocation as in §1, hence `tripleCount ≥ 862,481,310 ≈ 0.803 n`. The best known
four-head configuration, the pulled-back septic quartet of
[rate-half-seven-twenty-fourths.md](rate-half-seven-twenty-fourths.md), has 12 triple fibers out
of 16, so `tripleCount ≈ 0.75 n`; this is consistent with its threshold `313,174,699` lying
outside the window.

## 5. Files

| File | Status |
|---|---|
| `ArkLib/Research/ProximityGap/Frontier/P1HalfFourHeadAllocationIff.lean` | KERNEL-CHECKED |
| `ArkLib/Research/ProximityGap/Frontier/P1HalfAllocationDefect.lean` | KERNEL-CHECKED |
| `ArkLib/Research/ProximityGap/Frontier/P1HalfFourFiberStratum.lean` | KERNEL-CHECKED |
| `scripts/probes/p1_mca_half/probe_window_constants.py` | COMPUTED, passes |
| `scripts/probes/p1_mca_half/probe_site_inequality.py` | COMPUTED, passes |
| `scripts/probes/p1_mca_half/probe_four_fiber_pencil_small.py` | COMPUTED |
| `scripts/probes/p1_mca_half/probe_pencil_heuristic.py` | COMPUTED (numbers of the heuristic in §4) |

The three modules import `CarbonMCAP1HalfQuarticInterval`, `FourHeadPartitionAllocation` and
`HalfSuccessorListEquivalence`.
