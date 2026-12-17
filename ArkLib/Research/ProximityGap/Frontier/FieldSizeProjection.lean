/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.OperationalGeneratorProduction

/-! # Projection from an absolute exceptional-set bound

Separation needs fewer exceptional scalars than the field size. Use the
absolute count before comparison with the sponsor tolerance. This applies
to both smaller named primes, and to finite extensions of large enough
characteristic, with no condition on the shape of the injected grid.
-/

set_option autoImplicit false

namespace ProximityGap.FieldSizeProjection

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket McaProjectionProduction
open scoped NNReal ENNReal

/-- Absolute bound on exceptional scalars before any normalization. -/
def limit : ℕ := BlsScalarSubgroup.P / 2 ^ 128

/-- An absolute count less than the alphabet size guarantees a separating scalar. -/
theorem ratio_lt_one {b q : ℕ} (h : b < q) : (b : ℝ≥0∞) / (q : ℝ≥0∞) < 1 := by
  have hq : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [ENNReal.div_lt_iff (Or.inl hq) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast h

private theorem arithmetic (j : Fin 4) :
    let n := Fintype.card (Fin (2 ^ 30))
    let k := prizeDimension (ι := Fin (2 ^ 30)) j
    0 < k ∧ k ≤ n ∧ listRadius j < n - k + 1 ∧
      2 * listRadius j ≤ n - k + 1 + mcaRadius j := by
  simp only [prizeDimension, Fintype.card_fin]
  fin_cases j <;> decide

variable {F : Type} [Field F] [Fintype F]

/-- The exceptional-set count holds without an order hypothesis on the field.
Only the characteristic has to reach the code dimension. -/
theorem absolute_error (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F) :
    epsMCA (F := F)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F))
      (gridPt (ι := Fin (2 ^ 30)) (mcaRadius j)) ≤
        (limit : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  let c := PositiveJetCoverMca.profile j
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have ha : c.A + mcaRadius j = 2 ^ 30 := by fin_cases j <;> decide
  rw [hk] at hp ⊢
  have hchar : ringChar F = 0 ∨ max (c.k - 1) c.v < ringChar F :=
    Or.inr (lt_of_lt_of_le (by fin_cases j <;> decide) hp)
  exact SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => PositiveJetCoverMca.recover j D u w hchar)

/-- An explicit order condition for any requested number of bits at the same radii. -/
theorem binary_bound (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    {b : ℕ} (hq : limit * 2 ^ b ≤ Fintype.card F) :
    epsMCA (F := F)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F))
      (gridPt (ι := Fin (2 ^ 30)) (mcaRadius j)) ≤ 1 / ((2 ^ b : ℕ) : ℝ≥0∞) := by
  apply (absolute_error D j hp).trans
  exact (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by positivity)).mpr
    ((Nat.le_div_iff_mul_le (by positivity)).mpr hq)

/-- The raw count yields 31 and 32 bits respectively on the two benchmark primes.
At these radii this bound alone does not reach 128 bits on either one. -/
theorem benchmark_orders :
    let p₁ := 365375409332725729550921208179070755120141565953
    let p₂ := 730750818665451459101842416358141509841924915201
    2 ^ 127 ≤ p₁ ∧ p₁ < p₂ ∧
      limit * 2 ^ 31 ≤ p₁ ∧ p₁ < limit * 2 ^ 32 ∧
      limit * 2 ^ 32 ≤ p₂ ∧ p₂ < limit * 2 ^ 33 := by decide

/-- All four full list comparisons, including smaller fields than the BLS prime. -/
theorem lambda_eq {κ : Type} [Finite κ] [Nonempty κ]
    (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hq : limit < Fintype.card F) {δ : ℝ} (hδ : δ * (2 ^ 30 : ℝ) < listRadius j + 1) :
    let C := (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
      Set (Fin (2 ^ 30) → F))
    Lambda (interleavedCodeSet (κ := κ) C) δ = Lambda C δ := by
  classical
  obtain ⟨hk, hkn, hE, hL⟩ := arithmetic j
  let _ := Fintype.ofFinite κ
  let _ : NeZero (prizeDimension (ι := Fin (2 ^ 30)) j) := ⟨hk.ne'⟩
  apply McaListProjection.rs_lambda_eq D hkn hE hL
    ((absolute_error D j hp).trans_lt (ratio_lt_one hq))
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hδ

/-- On the same fields, arbitrary generators preserve their own error upon
interleaving through the scalar line radius. No bound on seed count is needed. -/
theorem generator_eq {S ℓ κ : Type} [SampleableType S] [Fintype ℓ] [Nonempty κ]
    (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hq : limit < Fintype.card F) (G : Generator S ℓ F) {δ : ℝ}
    (hδ : δ ≤ (gridPt (ι := Fin (2 ^ 30)) (mcaRadius j) : ℝ)) :
    let C := ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j)
    mcaError G (C^⋈κ) δ = mcaError G C δ := by
  classical
  let : SampleableType F := SampleableType.ofFintype _
  apply OperationalGeneratorLossless.mcaError_interleaved_eq_of_line_lt_one
  have hline := (absolute_error D j hp).trans_lt (ratio_lt_one hq)
  rw [epsMCA_eq_mcaError] at hline
  exact (mcaError_mono _ _ hδ).trans_lt hline

/-- The order guard already holds starting from any prime at least 2^127. -/
theorem prime_guards {p : ℕ} [Fact p.Prime] (hp : 2 ^ 127 ≤ p) (j : Fin 4) :
    prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar (ZMod p) ∧
      limit < Fintype.card (ZMod p) := by
  rw [ZMod.ringChar_zmod_n, ZMod.card]
  exact ⟨(prizeDimension_le j).trans ((by decide : 2 ^ 30 ≤ 2 ^ 127).trans hp),
    lt_of_lt_of_le (by decide) hp⟩

#print axioms absolute_error
#print axioms binary_bound
#print axioms benchmark_orders
#print axioms lambda_eq
#print axioms generator_eq
#print axioms prime_guards

end ProximityGap.FieldSizeProjection
