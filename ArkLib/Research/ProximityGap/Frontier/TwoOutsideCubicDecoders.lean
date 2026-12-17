/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier._HalfPredecessorCoreFreshDecode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Two outside decoders through one missing symbol

Cramer's rule fills a missing pair on two prescribed decoder lines.
A four-anchor discrepancy certifies nonjointness on any eight-site
support, including decoders outside the selected affine heads.
The 29-label cyclotomic certificate remains an external exact computation.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.TwoOutsideCubicDecoders
open Polynomial
open scoped NNReal
variable {F : Type} [Field F]

/-- The homogeneous hole coordinates satisfy both equations before division. -/
theorem homogeneous_hole (a b c d f g : F) :
    a * (f * d - g * b) + b * (a * g - c * f) = (a * d - b * c) * f ∧
    c * (f * d - g * b) + d * (a * g - c * f) = (a * d - b * c) * g := by
  constructor <;> ring

/-- Unlike a single-line completion, two transverse decoders fix the hole uniquely. -/
theorem unique_hole (a b c d f g : F) (transverse : a * d - b * c ≠ 0) :
    ∃! v : F × F, a * v.1 + b * v.2 = f ∧ c * v.1 + d * v.2 = g := by
  refine ⟨((f * d - g * b) / (a * d - b * c), (a * g - c * f) / (a * d - b * c)), ?_, ?_⟩
  · have clear (r s h : F)
        (eq : r * (f * d - g * b) + s * (a * g - c * f) = (a * d - b * c) * h) :
        r * ((f * d - g * b) / (a * d - b * c)) + s * ((a * g - c * f) / (a * d - b * c)) = h := by
      calc
        _ = (r * (f * d - g * b) + s * (a * g - c * f)) / (a * d - b * c) := by ring
        _ = ((a * d - b * c) * h) / (a * d - b * c) := by rw [eq]
        _ = h := by simp [transverse]
    exact ⟨clear a b f (homogeneous_hole a b c d f g).1,
      clear c d g (homogeneous_hole a b c d f g).2⟩
  · intro v hv
    apply Prod.ext
    · apply (eq_div_iff transverse).mpr
      linear_combination d * hv.1 - b * hv.2
    · apply (eq_div_iff transverse).mpr
      linear_combination a * hv.2 - c * hv.1

/-- A nonzero two-by-two minor excludes coincidence of finite annihilator labels. -/
theorem distinct_labels (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0)
    (minor : a * d - b * c ≠ 0) : -a / b ≠ -c / d := by
  intro h
  have h' := (div_eq_div_iff hb hd).mp h
  apply minor
  linear_combination -h'

/-- Four anchors determine both cubic rows. A discrepancy at any other marked
site rules out a joint explanation, while an arbitrary cubic may decode the fold.
This applies to the two outside decoders in the 29-label construction. -/
theorem outside_event [Finite F]
    (domain : Fin 16 ↪ F) (u v : Fin 16 → F)
    (S T : Finset (Fin 16)) (size : S.card = 8) (anchors : T.card = 4)
    (subset : T ⊆ S) (j : Fin 16) (marked : j ∈ S)
    (a b f : F[X]) (ha : a.degree < 4) (hb : b.degree < 4) (hf : f.degree < 4)
    (fit : ∀ i ∈ T, a.eval (domain i) = u i ∧ b.eval (domain i) = v i)
    (different : (a.eval (domain j), b.eval (domain j)) ≠ (u j, v j))
    (γ : F) (fold : ∀ i ∈ S, f.eval (domain i) = u i + γ * v i) :
    mcaEvent (ReedSolomon.code domain 4 : Set (Fin 16 → F)) (1 / 2) u v γ := by
  classical
  let _ := Fintype.ofFinite F
  let rows : Code.WordStack F (Fin 2) (Fin 16) := ![u, v]
  have not_joint :=
    ArkLib.ProximityGap.Frontier.HalfPredecessorCoreFreshDecode.not_pairJointAgreesOn_insert_core
      domain 4 rows T j a b ha hb (by omega) (by simpa [rows] using fit)
      (by simpa [rows] using different)
  refine ⟨S, ?_, ⟨fun i => f.eval (domain i), ?_, ?_⟩, ?_⟩
  · norm_num [size, ← NNReal.coe_le_coe, NNReal.coe_sub (by norm_num : (1:ℝ≥0) / 2 ≤ 1)]
  · exact ReedSolomon.mem_code_of_polynomial_of_degree_lt_of_eval f hf fun i => rfl
  · simpa only [smul_eq_mul] using fold
  · rintro ⟨v₀, hv₀, v₁, hv₁, agree⟩
    apply not_joint
    refine ⟨v₀, hv₀, v₁, hv₁, ?_⟩
    intro i hi
    have hiS : i ∈ S := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact marked
      · exact subset hi
    simpa [rows] using agree i hiS

#print axioms homogeneous_hole
#print axioms unique_hole
#print axioms distinct_labels
#print axioms outside_event
end ProximityGap.TwoOutsideCubicDecoders
