/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicOneTagSharp
import ArkLib.Research.ProximityGap.Frontier.ScalarConicTwoTagPlanes
import ArkLib.Research.ProximityGap.Frontier.ScalarConicZeroTag

/-! # Ordinary scalar conic sharpness over fields of order at least twenty-three

All input words and all supports of at most three scalar coordinates are covered.
The auxiliary private tags belong to the syndrome, not to the output alphabet.
The canonical operational result uses exactly two scalar output rows.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic.Sharp23
open ConicGenerator Finset Code ProximityGap.Jo26Gen
open scoped BigOperators NNReal ENNReal ProbabilityTheory
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- Universal sharp seed count, with no restriction on the input syndromes. -/
theorem bad_count_le (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hq : 23 ≤ Fintype.card F) (u v : Syn F) :
    (Finset.univ.filter (Bad u v)).card ≤ Fintype.card F := by
  by_cases h0 : (active u v).card = 0
  · have he : active u v = ∅ := Finset.card_eq_zero.mp h0
    have hz (i : Option F) : u.1 i = 0 ∧ v.1 i = 0 := by
      have hh : i ∉ active u v := by simp [he]
      simpa only [mem_active,not_or,not_not] using hh
    have hu : u = (0,u.2) := Prod.ext (funext fun i => (hz i).1) rfl
    have hv : v = (0,v.2) := Prod.ext (funext fun i => (hz i).2) rfl
    rw [hu,hv]
    simp only [zero_bad_iff_incidence h2 h3]
    exact incidence_count_le h2 _ _
  · by_cases h1 : (active u v).card = 1
    · exact (one_tag_count_le_23 h2 u v h1).trans hq
    · by_cases h2' : (active u v).card = 2
      · exact (two_tags_count_le_16 h2 u v h2').trans (by omega)
      · by_cases h3' : (active u v).card = 3
        · exact (three_tags_count_le_21 h2 u v h3').trans (by omega)
        · exact (many_tags_count_le_four u v (by omega)).trans (by omega)

open Classical in
theorem scalar_count_le (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hq : 23 ≤ Fintype.card F) (u : Fin 2 → Coord F → F) :
    (Finset.univ.filter (genMCAEvent (generator (F := F))
      (code (F := F) : Set (Coord F → F)) (radius F) u)).card ≤ Fintype.card F := by
  simp only [event_iff_bad]
  exact bad_count_le h2 h3 hq _ _

/-- Exact worst scalar error, taking the supremum over every received pair. -/
theorem eps_base_eq (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hq : 23 ≤ Fintype.card F) :
    epsMCAGen (generator (F := F)) (code (F := F) : Set (Coord F → F)) (radius F) =
      (Fintype.card F : ℝ≥0∞) / (Fintype.card F+1) := by
  classical
  apply le_antisymm
  · unfold epsMCAGen
    refine iSup_le fun u => ?_
    rw [Pr_uniform_eq_natCast_div,Fintype.card_option,Nat.cast_add,Nat.cast_one]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (scalar_count_le h2 h3 hq u)) _
  · exact eps_base_ge h2 h3

/-- The standard finite sampler is installed internally. -/
theorem canonical_scalar_sharpness (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hq : 23 ≤ Fintype.card F) :
    letI := SampleableType.ofFintype (Option F)
    CoreDefinitions.mcaError (generator (F := F)) code (radius F : ℝ) =
        (Fintype.card F : ℝ≥0∞) / (Fintype.card F+1) ∧
    CoreDefinitions.mcaError (generator (F := F))
      (Code.ModuleCode.moduleInterleavedCode F F (Fin 2) (Coord F) code)
      (radius F : ℝ) = 1 := by
  letI := SampleableType.ofFintype (Option F)
  constructor
  · rw [← ProximityGap.OperationalGeneratorJo26.epsMCAGen_eq_mcaError]
    exact eps_base_eq h2 h3 hq
  · exact canonical_wide_eq_one h2

/-- Characteristic at least five and order at least twenty-three suffice. -/
theorem canonical_scalar_sharpness_of_char_ge_five
    (hp : 5 ≤ ringChar F) (hq : 23 ≤ Fintype.card F) :
    letI := SampleableType.ofFintype (Option F)
    CoreDefinitions.mcaError (generator (F := F)) code (radius F : ℝ) =
        (Fintype.card F : ℝ≥0∞) / (Fintype.card F+1) ∧
    CoreDefinitions.mcaError (generator (F := F))
      (Code.ModuleCode.moduleInterleavedCode F F (Fin 2) (Coord F) code)
      (radius F : ℝ) = 1 := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hh := CharP.ringChar_of_prime_eq_zero Nat.prime_two h
    omega
  have h3 : (3 : F) ≠ 0 := by
    intro h
    have hh := CharP.ringChar_of_prime_eq_zero Nat.prime_three h
    omega
  exact canonical_scalar_sharpness h2 h3 (by omega)

/-- Equality in the literal width-two factor of Jo26 Theorem 4.2. -/
theorem canonical_scalar_factor (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hq : 23 ≤ Fintype.card F) :
    letI := SampleableType.ofFintype (Option F)
    CoreDefinitions.mcaError (generator (F := F))
      (Code.ModuleCode.moduleInterleavedCode F F (Fin 2) (Coord F) code)
      (radius F : ℝ) =
      ((Fintype.card F ^ 2 - 1 : ℕ) : ℝ≥0∞) /
        ((Fintype.card F ^ 2 - Fintype.card F ^ (2 - 1) : ℕ) : ℝ≥0∞) *
        CoreDefinitions.mcaError (generator (F := F)) code (radius F : ℝ) := by
  letI := SampleableType.ofFintype (Option F)
  obtain ⟨hb,hw⟩ := canonical_scalar_sharpness h2 h3 hq
  rw [hb,hw,ConicGenerator.width_two_factor,
    ENNReal.div_mul_div_cancel (by simp) (by simp),
    ENNReal.div_self (by positivity) (by simp)]

/-- The ordinary scalar code has strictly smaller error than its width-two code. -/
theorem canonical_scalar_strict (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hq : 23 ≤ Fintype.card F) :
    letI := SampleableType.ofFintype (Option F)
    CoreDefinitions.mcaError (generator (F := F)) code (radius F : ℝ) <
      CoreDefinitions.mcaError (generator (F := F))
        (Code.ModuleCode.moduleInterleavedCode F F (Fin 2) (Coord F) code)
        (radius F : ℝ) := by
  letI := SampleableType.ofFintype (Option F)
  obtain ⟨hb,hw⟩ := canonical_scalar_sharpness h2 h3 hq
  rw [hb,hw,ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by simp)),one_mul]
  exact ENNReal.lt_add_right (by simp) (by simp)

#print axioms bad_count_le
#print axioms eps_base_eq
#print axioms canonical_scalar_sharpness
#print axioms canonical_scalar_sharpness_of_char_ge_five
#print axioms canonical_scalar_factor
#print axioms canonical_scalar_strict
end ScalarConic.Sharp23
