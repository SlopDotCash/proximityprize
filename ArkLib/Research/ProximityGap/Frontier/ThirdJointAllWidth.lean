/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointProfileList
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.Capacity.CodewordBound
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved.AgreementBounds

/-! # Lists from joint caps at every interleaving width

The counted interpolation theorem applies to an arbitrary center over a
field of sufficiently large characteristic. Apply it first to scalar lists
and then over the rational function field of the prime field. The budget
is paid once, independently of the number of coordinates.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointProfileList
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open scoped ENNReal
noncomputable section

variable {k A m V c J u b B : ℕ} {W K : ℕ → ℕ}

/-- An integral bound for the full charge controls the scalar closed ball. -/
theorem Sound.scalar (h : Sound (2 ^ 30) k A m V c J u b W K)
    (price : GradedPinnedLists.charge 2 (2 ^ 30) A k c V J u b ≤ (B : ℚ))
    {F : Type} [Field F]
    (ch : ringChar F = 0 ∨ max (k-1) (RecursiveResultantLists.height 3 c V) < ringChar F)
    (dom : Fin (2 ^ 30) ↪ F) :
    Code.Lambda (code dom k : Set (Fin (2 ^ 30) → F)) (1 - (A : ℝ) / 2 ^ 30) ≤ (B : ℕ∞) := by
  classical
  let g : ℝ := ((A - k : ℕ) : ℝ) / 2 ^ 30
  have threshold : capacityAgreementThreshold g (2 ^ 30) k = A := by
    have he : g * ((2 ^ 30 : ℕ) : ℝ) = ((A - k : ℕ) : ℝ) := by dsimp [g]; ring
    rw [capacityAgreementThreshold, he, Nat.ceil_natCast, Nat.add_sub_of_le h.kA]
  have rad : capacityRadius g (2 ^ 30) k = 1 - (A : ℝ) / 2 ^ 30 := by
    dsimp [capacityRadius, g]
    rw [Nat.cast_sub h.kA]
    ring
  rw [← rad, ← Nat.ceil_natCast (R := ℝ) B]
  apply lambda_le_ceil_of_closePolynomialSet_bound (show 0 ≤ g by dsimp [g]; positivity)
    (by positivity)
  intro f
  rw [threshold]
  obtain ⟨list, hlist, hcard⟩ := h.close_list ch dom f
  have hq : (list.card : ℚ) ≤ B := hcard.trans price
  have hn : list.card ≤ B := by exact_mod_cast hq
  rw [← hlist]
  refine ⟨list.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact_mod_cast hn

/-- The same charge controls every width on any injective prime-field grid. -/
theorem Sound.all_width (h : Sound (2 ^ 30) k A m V c J u b W K)
    (price : GradedPinnedLists.charge 2 (2 ^ 30) A k c V J u b ≤ (B : ℚ))
    {q : ℕ} [Fact q.Prime] (hq : RecursiveResultantLists.height 3 c V < q)
    (dom : Fin (2 ^ 30) ↪ ZMod q) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom k : Set (Fin (2 ^ 30) → ZMod q))) (1 - (A : ℝ) / 2 ^ 30) ≤ (B : ℕ∞) := by
  let φ := algebraMap (ZMod q) (RatFunc (ZMod q))
  have hn : 2 ^ 30 ≤ q := by simpa using Fintype.card_le_of_injective dom dom.injective
  have ch : ringChar (RatFunc (ZMod q)) = q := ringChar.eq _ q
  have hk : k - 1 < q :=
    (Nat.sub_lt (by have := h.two; omega) one_pos).trans_le ((h.kA.trans h.An).trans hn)
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar price (Or.inr ((max_lt hk hq).trans_eq ch.symm)) (dom.trans ⟨φ, φ.injective⟩))

#print axioms Sound.scalar
#print axioms Sound.all_width
end
end ProximityGap.ThirdJointProfileList
