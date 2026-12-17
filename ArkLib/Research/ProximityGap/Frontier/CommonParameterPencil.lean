/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Independence of the blocks of a rational pencil

For coprime polynomials A and B, a homogeneous relation in A and B
whose coefficient polynomials have degree below deg A is trivial.
This is the independence step in the common - parameter descent. No
restriction on the characteristic, or on the roots of A and B, is used.
-/

namespace ProximityGap.CommonParameterPencil

open Polynomial

variable {F : Type*} [Field F]

/-- The list `[c₀,...,c_q]` represents ∑ cᵢ Aⁱ B^(q-i). -/
noncomputable def pencilEval (A B : F[X]) : List F[X] → F[X]
  | [] => 0
  | c :: cs => c * B ^ cs.length + A * pencilEval A B cs

/-- Reduction modulo A removes the first block; cancellation repeats this
for every block. This proves uniqueness for rational - pencil expansions. -/
theorem blocks_zero {A B : F[X]} (hA : A ≠ 0) (hcop : IsCoprime A B)
    (cs : List F[X]) (hdeg : ∀ c ∈ cs, c.natDegree < A.natDegree)
    (hz : pencilEval A B cs = 0) : ∀ c ∈ cs, c = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hdvd : A ∣ c * B ^ cs.length := by
      refine ⟨-pencilEval A B cs, ?_⟩
      have h := hz
      simp only [pencilEval] at h
      calc
        c * B ^ cs.length = -(A * pencilEval A B cs) := eq_neg_of_add_eq_zero_left h
        _ = A * -pencilEval A B cs := (mul_neg _ _).symm
    have hc : c = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt
      (hcop.pow_right.dvd_of_dvd_mul_right hdvd) (hdeg c (by simp))
    have ht : pencilEval A B cs = 0 := by
      simpa only [pencilEval, hc, zero_mul, zero_add, mul_eq_zero, hA, false_or] using hz
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · exact h ▸ hc
    · exact ih (fun w hw => hdeg w (List.mem_cons_of_mem _ hw)) ht v h

/-- The converse needs no coprimality or degree condition. -/
theorem eval_zero_of_blocks_zero (A B : F[X]) (cs : List F[X])
    (h : ∀ c ∈ cs, c = 0) : pencilEval A B cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [pencilEval, h c (by simp), zero_mul,
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv)), mul_zero, add_zero]

theorem eval_zero_iff {A B : F[X]} (hA : A ≠ 0) (hcop : IsCoprime A B)
    (cs : List F[X]) (hdeg : ∀ c ∈ cs, c.natDegree < A.natDegree) :
    pencilEval A B cs = 0 ↔ ∀ c ∈ cs, c = 0 :=
  ⟨blocks_zero hA hcop cs hdeg, eval_zero_of_blocks_zero A B cs⟩

#print axioms blocks_zero
#print axioms eval_zero_of_blocks_zero
#print axioms eval_zero_iff

end ProximityGap.CommonParameterPencil
