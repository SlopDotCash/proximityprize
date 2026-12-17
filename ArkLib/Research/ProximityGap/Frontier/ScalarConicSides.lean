/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicCode

/-! # Seven, rather than nine, sides in every quadratic plane

The infinity sides cannot contribute three when the finite quadratic equations
have degree two. The exact universal label count is at most seven.
-/
namespace ScalarConic
open ConicGenerator Finset Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def side (k : Fin 3) (i : Option F) : Quad F :=
  match i with
  | none => (0,1,(k.val : F))
  | some x => (1,2*x+(k.val+1),x*(x+(k.val+1)))

def dot (h v : Quad F) : F := h.1*v.1+h.2.1*v.2.1+h.2.2*v.2.2

lemma quadratic_root_bound (r s t c : F) (h2 : (2 : F) ≠ 0)
    (hn : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) :
    (Finset.univ.filter (fun x : F => r+s*(2*x+c)+t*x*(x+c)=0)).card ≤ 2 := by
  let p : F[X] := C t * X^2 + C (2*s+t*c)*X + C (r+s*c)
  have hp : p ≠ 0 := by
    intro hz
    have ht := congrArg (fun f : F[X] => f.coeff 2) hz
    have hs := congrArg (fun f : F[X] => f.coeff 1) hz
    have hr := congrArg (fun f : F[X] => f.coeff 0) hz
    simp [p] at ht hs hr
    have hs0 : s = 0 := by simpa [ht,h2] using hs
    have hr0 : r = 0 := by simpa [hs0] using hr
    exact hn.elim (fun h => h hr0) (fun h => h.elim (fun h => h hs0) (fun h => h ht))
  have hdeg : p.natDegree ≤ 2 := by
    dsimp [p]
    compute_degree
  apply (Polynomial.card_le_degree_of_subset_roots ?_).trans hdeg
  intro x hx
  apply (Polynomial.mem_roots hp).mpr
  have hx0 := (Finset.mem_filter.mp hx).2
  change p.eval x = 0
  simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination hx0

lemma linear_root_bound (r s c : F) (h2 : (2 : F) ≠ 0) (hs : s ≠ 0) :
    (Finset.univ.filter (fun x : F => r+s*(2*x+c)=0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx := (Finset.mem_filter.mp hx).2
  have hy := (Finset.mem_filter.mp hy).2
  apply mul_left_cancel₀ (mul_ne_zero h2 hs)
  linear_combination hx-hy

lemma infinity_side_bound (h : Quad F) (h2 : (2 : F) ≠ 0) (ht : h.2.2 ≠ 0) :
    (Finset.univ.filter (fun k : Fin 3 => dot h (side k none) = 0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro k hk l hl
  have hk := (Finset.mem_filter.mp hk).2
  have hl := (Finset.mem_filter.mp hl).2
  have he : (k.val : F) = (l.val : F) := by
    apply mul_left_cancel₀ ht
    simp only [dot,side,mul_zero,zero_add,mul_one] at hk hl
    linear_combination hk-hl
  fin_cases k <;> fin_cases l <;> norm_num at he <;> norm_num
  all_goals first
    | exact False.elim (h2 he)
    | exact False.elim (h2 he.symm)
    | exact False.elim (one_ne_zero (show (1 : F) = 0 by linear_combination he))
    | exact False.elim (one_ne_zero (show (1 : F) = 0 by linear_combination -he))

/-- Total labels over all three side families. Distinct projective directions
are no more numerous than these labels. Works in every odd finite field. -/
theorem side_label_count_le_seven (h : Quad F) (hn : h ≠ 0) (h2 : (2 : F) ≠ 0) :
    (∑ k : Fin 3, (Finset.univ.filter (fun i : Option F => dot h (side k i) = 0)).card) ≤ 7 := by
  have hsplit (k : Fin 3) :
      (Finset.univ.filter (fun i : Option F => dot h (side k i) = 0)).card =
      (Finset.univ.filter (fun x : F => dot h (side k (some x)) = 0)).card +
        if dot h (side k none) = 0 then 1 else 0 := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_option]
    omega
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hinf : (∑ k : Fin 3, if dot h (side k none) = 0 then 1 else 0) =
      (Finset.univ.filter (fun k : Fin 3 => dot h (side k none) = 0)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [hinf]
  by_cases ht : h.2.2 = 0
  · by_cases hs : h.2.1 = 0
    · have hr : h.1 ≠ 0 := by intro hr; apply hn; ext <;> simp_all
      have hz (k : Fin 3) : (Finset.univ.filter (fun x : F => dot h (side k (some x)) = 0)).card = 0 := by
        simp [dot,side,ht,hs,hr]
      simp_rw [hz]
      have hc := Finset.card_filter_le (s := (Finset.univ : Finset (Fin 3)))
        (p := fun k => dot h (side k none) = 0)
      simp only [Finset.card_univ,Fintype.card_fin] at hc
      simpa using hc.trans (by decide : 3 ≤ 7)
    · have hf (k : Fin 3) : (Finset.univ.filter (fun x : F => dot h (side k (some x)) = 0)).card ≤ 1 := by
        simpa [dot,side,ht] using linear_root_bound h.1 h.2.1 (k.val+1) h2 hs
      have hb := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => hf k)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hb
      have hz : (Finset.univ.filter (fun k : Fin 3 => dot h (side k none) = 0)).card = 0 := by
        simp [dot,side,ht,hs]
      omega
  · have hf (k : Fin 3) : (Finset.univ.filter (fun x : F => dot h (side k (some x)) = 0)).card ≤ 2 := by
      convert quadratic_root_bound h.1 h.2.1 h.2.2 (k.val+1) h2 (Or.inr (Or.inr ht)) using 1
      congr 1; ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,dot,side,mul_one]
      congr 1 <;> ring
    have hb := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => hf k)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hb
    have hi := infinity_side_bound h h2 ht
    omega

#print axioms quadratic_root_bound
#print axioms side_label_count_le_seven
end ScalarConic
