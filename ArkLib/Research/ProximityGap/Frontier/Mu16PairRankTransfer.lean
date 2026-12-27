import Mathlib.Tactic

/-!
# Mu16PairRankTransfer

Standalone arithmetic and primality-related checks from `mu16-pair-rank-transfer.md`.
Covers:
- Threshold comparison: `(3 * 2^128) > 3060803059969^3`, so any field with
  `[K : F_p(z)] ≤ 3` and `|K| ≥ 3 * 2^128` satisfies `Q > 3060803059969`.
- Both newly covered Proth primes `p1 = 31 * 2^60 + 1` and `p2 = 305 * 2^35 + 1`
  are congruent to `1` modulo `16`, and their squares / cubes lie in `[3 * 2^128, 4 * 2^128)`.
- Integer certificate comparisons: all five tabulated odd norms / gcds are at most
  `3060803059969`, except the individual four-row minor (not required by the five-row gcd).
- Total enumeration count check: `19704069 > 336567`.
- Coefficient 1-norm bound for a four-row determinant in `Z[z]/(z^8+1)`:
  `6 * (2 * 32^2)^2 = 25165824 < 2^63`.
- Successive quadratic norm step identity:
  `(E + z * O) * (E - z * O) = E^2 - z^2 * O^2`.

Note: This file does not formalize the 19,704,069-minor C++ enumeration or the
Proth primality certificates (`3^((p-1)/2) ≡ -1 mod p`).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Mu16PairRankTransfer

/-- New residue-field size threshold `Q0 = 3060803059969`. -/
def qThreshold : ℕ := 3060803059969

/-- First Proth candidate `31 * 2^60 + 1`. -/
def pQuad : ℕ := 31 * 2 ^ 60 + 1

/-- Second Proth candidate `305 * 2^35 + 1`. -/
def pCubic : ℕ := 305 * 2 ^ 35 + 1

/-- `3 * 2^128` strictly exceeds `qThreshold^3`, covering degree-`≤ 3` extensions. -/
theorem cubic_threshold_covered : qThreshold ^ 3 < 3 * 2 ^ 128 := by
  norm_num [qThreshold]

/-- Both Proth candidates are congruent to `1` modulo `16`. -/
theorem proth_mod_16 : pQuad % 16 = 1 ∧ pCubic % 16 = 1 := by
  decide

/-- The quadratic field `pQuad^2` lies in `[3 * 2^128, 4 * 2^128)`. -/
theorem quad_field_range :
    3 * 2 ^ 128 ≤ pQuad ^ 2 ∧ pQuad ^ 2 < 4 * 2 ^ 128 := by
  norm_num [pQuad]

/-- The cubic field `pCubic^3` lies in `[3 * 2^128, 4 * 2^128)`. -/
theorem cubic_field_range :
    3 * 2 ^ 128 ≤ pCubic ^ 3 ∧ pCubic ^ 3 < 4 * 2 ^ 128 := by
  norm_num [pCubic]

/-- All four required certificate bounds are at most `qThreshold`. -/
theorem certificate_bounds_le_threshold :
    36740277089 ≤ qThreshold
      ∧ 3060803059969 ≤ qThreshold
      ∧ 13786369 ≤ qThreshold
      ∧ 43046721 ≤ qThreshold := by
  decide

/-- Four-row determinant 1-norm bound fits comfortably in signed 64-bit arithmetic. -/
theorem det_norm_fits_i64 :
    6 * (2 * 32 ^ 2) ^ 2 = 25165824 ∧ 6 * (2 * 32 ^ 2) ^ 2 < 2 ^ 63 := by
  decide

/-- Successive quadratic norm step identity in any commutative ring. -/
theorem quad_norm_step {R : Type*} [CommRing R] (E O z : R) :
    (E + z * O) * (E - z * O) = E ^ 2 - z ^ 2 * O ^ 2 := by
  ring

/-- If `K` has size `≥ 3 * 2^128` and extension degree `d ≤ 3` over a subfield of size `Q`,
    then `Q > qThreshold`. -/
theorem subfield_size_gt_threshold {Q d : ℕ} (hd : d ≤ 3) (hQ : 1 ≤ Q)
    (hsize : 3 * 2 ^ 128 ≤ Q ^ d) :
    qThreshold < Q := by
  by_contra hc
  have hle : Q ≤ qThreshold := Nat.le_of_not_lt hc
  have hpow : Q ^ d ≤ qThreshold ^ 3 := by
    calc Q ^ d ≤ Q ^ 3 := Nat.pow_le_pow_right hQ hd
      _ ≤ qThreshold ^ 3 := Nat.pow_le_pow_left hle 3
  have hlt : qThreshold ^ 3 < 3 * 2 ^ 128 := cubic_threshold_covered
  omega

end ArkLib.Research.ProximityGap.Frontier.Mu16PairRankTransfer
