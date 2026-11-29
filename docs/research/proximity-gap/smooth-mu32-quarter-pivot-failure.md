# Universal `2n + 2` Quarter-Rate Johnson-Pivot Failure on the Smooth Subgroup `μ₃₂`

## Summary

Complementing the production-scale domain-independent barrier
[`QuarterPivotDomainIndependentBarrier.lean`](../../../ArkLib/Research/ProximityGap/Frontier/QuarterPivotDomainIndependentBarrier.lean)
(where `d - 1 ∤ 2^30` prevents embedding the 3-coset pencil into `μ_{2^30}`),
[`SmoothMu32QuarterPivotFailure.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SmoothMu32QuarterPivotFailure.lean)
proves in Lean 4 (zero `sorry`, zero custom axioms, no characteristic exclusions) that at the toy
length `n = 32, k = 8, d = 7`, at the last integer error count below the finite-length Johnson
radius, `e = 17 = n/2 + 1` (`t = 15 = 2d + 1`), the Reed–Solomon code on the **literal smooth
dyadic subgroup `H = μ₃₂`** has at least `66 = 2n + 2 > 2n` distinct MCA-bad scalars for one
explicit received pair. This holds in **every** finite field `F` containing a primitive 32nd root of unity
`ζ` with `2145 = Choose(66, 2) ≤ |F|`, including both designated production prime fields
`ZMod PrizeShapePrimeP30.P` and `ZMod PrizeShapePrimeP30Second.P`.

## Scope: what "pivot failure" does and does not mean

"Pivot failure" is a statement about a **count**: the number of bad scalars at `e = 17` exceeds
`2n = 64`. It becomes a statement about the threshold `mcaDeltaStar` only when the field size
makes `2n` the integer budget, i.e. when `⌊|F| · ε*⌋ = 2n`.

"Finite-length Johnson radius" here always means the distance-based radius
`1 - √((k-1)/n) = 1 - √(7/32) ≈ 0.5323`. The error fraction `17/32 = 0.53125` lies below it but
**above** the rate-based radius `1 - √(k/n) = 1/2` (that is, `e = 16`). Proximity-gap theorems
stated for `δ < 1 - √ρ` therefore do not cover this error count, and nothing here contradicts
them.

- **Toy prime `10177`, tolerance `1/159`** (`⌊10177/159⌋ = 64 = 2n`): here the count does cross
  the budget, and the module proves `mcaDeltaStar ≤ 17/32 < 1 - √(7/32)`.
- **Designated primes, `n = 32`:** the kernel-checked bound is only `66 / P ≤ epsMCA`, and
  `66 / P₁ ≈ 2^-152`, `66 / P₂ ≈ 2^-153`, far below the prize tolerance `ε* = 2^-128`. The two
  designated-prime corollaries therefore say **nothing** about `mcaDeltaStar` at tolerance
  `2^-128` for this length-32 code, and they are not counterexamples to anything at prize scale.
- **Nothing in this module concerns `n = 2^30`.**

## Characteristic-Free `D = 3` Split Pencil on `μ₁₆` Lifted to `μ₃₂`

Let `ζ ∈ F` have exact order `32` and put `w := ζ^2` (exact order `16`, forcing `w^8 = -1`,
`w^2 ≠ 1`, and `char F ≠ 2` automatically). Over the universal cyclotomic ring `ℤ[w]/(w^8 + 1)`,
the exact polynomial identity

$$(Y - 1)(Y - w)(Y + 1) - w^2 (Y - w^2)(Y + w)(Y + w^2) = (1 - w^2)(Y - w^3)(Y - w^5)(Y - w^7)$$

holds with cofactor `(-Y + w - w Y^2 + w^6 Y + w^7 - w^9)(w^8 + 1)`.
Substituting `Y = X^2` yields two degree-`6` polynomials `g₁₂(X)` and `g₁₃(X)` whose root sets
inside `μ₃₂` (together with `g₁₂ - g₁₃`) are three disjoint 6-element subsets:

- `B₁₂` (`x.val % 16 ∈ {0, 1, 8}`): 6 roots of `g₁₂(X)`,
- `B₁₃` (`x.val % 16 ∈ {2, 9, 10}`): 6 roots of `g₁₃(X)`,
- `B₂₃` (`x.val % 16 ∈ {3, 5, 7}`): 6 roots of `g₁₂(X) - g₁₃(X)`.

The remaining 14 elements of `μ₃₂` partition into `E₁` (`% 16 = 4`, size 2), `E₂` (`% 16 = 6`,
size 2), `E₃` (`% 16 = 11`, size 2), and `B_rem` (`% 16 ∈ {12, 13, 14, 15}`, size 8).

Because `|F| ≥ 2145 > 16`, there exists a scalar `c ∈ F` avoiding `{0, 1}` and the at most 14
ratios `g₁₃(x) / g₁₂(x)` on `E₁ ∪ E₂ ∪ E₃ ∪ B_rem`. Defining the four degree-`≤ 7` heads
`(0, 0, 0)`, `(0, X g₁₂, g₁₂)`, `(0, X g₁₃, g₁₃)`, and `(g₁₂, c X g₁₂, c g₁₂)` gives four
14-site cores (`14 + 1 = 15 = t`) and `6·1 + 18·2 + 8·3 = 66 = 2n + 2` fresh events with
injective `key(ev)₁ = -dom(site ev)` handed directly to
`LinearPencilFreshLabels.mass_of_distinct_fresh_labels`.

## Kernel-Checked Main Theorems

1. **`smooth_mu32_universal_quarter_pivot_failure`**: Universal over every finite field `F`
   with `orderOf ζ = 32` and `2145 ≤ |F|`, at every positive interleaving width:
   `17 / 32 < 1 - √(7 / 32)` and `66 / |F| ≤ epsMCA (RS(smoothDom ζ, 8)^⋈ width) (17 / 32)`.
2. **`smooth_mu32_first_prime_quarter_pivot_failure`**: The same two statements instantiated on
   `μ₃₂ ⊂ μ_{2^30}` inside `ZMod PrizeShapePrimeP30.P` via `g ^ (2^25)` (count only; see Scope).
3. **`smooth_mu32_second_prime_quarter_pivot_failure`**: The same two statements instantiated on
   `μ₃₂ ⊂ μ_{2^30}` inside `ZMod PrizeShapePrimeP30Second.P` via `g ^ (2^25)` (count only).
4. **`smooth_mu32_f10177_quarter_pivot_failure`**: Concrete budget-`2n` failure on literal
   `μ₃₂ ⊂ ZMod 10177` at tolerance `1/159` (`⌊10177/159⌋ = 64 = 2n < 66`), proving
   `1/159 < epsMCA` and `mcaDeltaStar ≤ 17/32 < 1 - √(7/32)` strictly below finite Johnson.

All four have `#print axioms` reports limited to `propext`, `Classical.choice`, `Quot.sound`.

## Significance and Limits

- Together with `smooth_mu16_f1009_quarter_pivot_failure` (`n = 16`, 34 bad scalars, already in
  `QuarterPivotDomainIndependentBarrier.lean`), this gives two toy lengths, `n = 16` and
  `n = 32`, at which the bad-scalar count at the quarter-rate finite-Johnson pivot exceeds `2n`
  on the literal smooth subgroup `H = μ_n`. A proof of safety at the production pivot
  (`n = 2^30`, `e = 536,870,913`, `H = μ_{2^30}`) therefore cannot be a statement that holds
  uniformly for all dyadic smooth subgroups with a `2n` count budget: that statement is false at
  `n = 16` and `n = 32`.
- **Not proved here (expectation only):** that `n = 32` is the *last* dyadic length at which a
  lifted 3-split pencil of this kind produces `2n + 2` bad scalars. That expectation rests on
  `DyadicSplitPencilSqrtBound.lean`, whose `m ≤ 10` ceiling for non-descending split pencils on
  `μ₆₄` is conditional on its `DepthLForcing` hypothesis and, over the designated primes, on the
  written complex-ratio transfer notes; no Lean theorem states the "last length" claim, and other
  (non-split-pencil) constructions are not excluded.
- The result neither proves nor refutes MCA safety at `n = 2^30`.

## Verification

- Lean module: `ArkLib/Research/ProximityGap/Frontier/SmoothMu32QuarterPivotFailure.lean`
- Independent verification probe: `scripts/probes/probe_smooth_mu32_quarter_pivot.py`
  (checks the pencil identity at the 32 points of `μ₃₂`, the bucket sizes, the four 14-site cores
  and the 66 distinct keys in `ZMod 10177` and in both designated primes; the characteristic-free
  identity over `ℤ[w]/(w^8 + 1)` is the private Lean lemma `split_identity`, which the probe does not
  re-derive symbolically; in `ZMod 10177` it also finds an explicit separating
  `(a, b)` and checks that each of the 66 resulting scalars puts the line point within `t = 15`
  agreements of a degree-`≤ 7` head. The probe does not itself check the "no joint agreement"
  half of the MCA event; that half is discharged in Lean by the fresh-site mismatch and the
  `k ≤ |core|` uniqueness argument).
