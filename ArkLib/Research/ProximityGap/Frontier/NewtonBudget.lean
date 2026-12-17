/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonProfile
import ArkLib.Research.ProximityGap.Frontier.TracePrimitive

/-! # Global Newton pair and discriminant budgets

The last row of the determinant saves the difference between the
nominal and actual degrees of the leading coefficient. Together with
the leading multiplicity in the local estimate, this supplies the
full discriminant budget, even at leading-coefficient zeros.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.NewtonSylvester

variable {K : Type*} [Field K]

/-- Weighted coefficient budget with a saving on the last coefficient. -/
def DegreeBound (F : K[X][X]) (d D E b : ℕ) : Prop :=
  ∀ j ≤ d, (F.coeff j).natDegree + j*D + (if j = d then b else 0) ≤ d*D + E

private theorem degree_entry {F : K[X][X]} {d n D E b i j : ℕ}
    (h : DegreeBound F d D E b) (hl : j ≤ i) (hu : i ≤ j+d) (hj : j < n) :
    (F.coeff (i-j)).natDegree + i*D + (if i+1 = d+n then b else 0) ≤
      d*D+E+j*D := by
  have hb := h (i-j) (by omega)
  have hd := congrArg (· * D) (Nat.sub_add_cancel hl)
  rw [add_mul] at hd
  split_ifs at hb ⊢ <;> omega

private theorem deg_det (F G : K[X][X]) {m n D E H b : ℕ}
    (hm : 0 < m) (hf : DegreeBound F m D E b) (hg : DegreeBound G n D H b) :
    (resultant F G m n).natDegree ≤ m*n*D+n*E+m*H-b := by
  classical
  let A := sylvester F G m n
  let R (r : Fin (m+n)) : ℕ := r.val*D + (if r.val+1 = m+n then b else 0)
  let T : Fin (m+n) → ℕ :=
    Fin.addCases (fun j => n*D+H+j.val*D) (fun j => m*D+E+j.val*D)
  have hentry (r j : Fin (m+n)) (hne : A r j ≠ 0) :
      (A r j).natDegree + R r ≤ T j := by
    induction j using Fin.addCases with
    | left k =>
        simp only [A, sylvester, Matrix.of_apply, Fin.addCases_left, T] at hne ⊢
        split_ifs at hne ⊢ with hi
        · have h := degree_entry hg hi.1 hi.2 k.isLt
          rw [Nat.add_comm n m, add_assoc] at h
          exact h
        · exact (hne rfl).elim
    | right k =>
        simp only [A, sylvester, Matrix.of_apply, Fin.addCases_right, T] at hne ⊢
        split_ifs at hne ⊢ with hi
        · have h := degree_entry hf hi.1 hi.2 k.isLt
          rw [add_assoc] at h
          exact h
        · exact (hne rfl).elim
  have hsum : (∑ j, T j) + b = m*n*D+n*E+m*H + ∑ r, R r := by
    have he : ∑ r : Fin (m+n), (if r.val+1 = m+n then b else 0) = b := by
      let last : Fin (m+n) := ⟨m+n-1,by omega⟩
      rw [sum_eq_single last]
      · exact ite_eq_left (by dsimp [last]; omega)
      · intro r _ hn
        exact ite_eq_right (fun h => hn (Fin.ext (by dsimp [last]; omega)))
      · simp
    unfold R
    rw [sum_add_distrib, he, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [T, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
      Fin.val_natAdd, add_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    ring
  rw [resultant, Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  change (↑↑(Equiv.Perm.sign σ) * ∏ i, A (σ i) i).natDegree ≤ _
  by_cases hz : ∃ i, A (σ i) i = 0
  · obtain ⟨i,hi⟩ := hz
    rw [prod_eq_zero (f := fun j => A (σ j) j) (mem_univ i) hi,
      mul_zero,natDegree_zero]
    exact Nat.zero_le _
  push Not at hz
  have h := sum_le_sum (s := univ) fun i _ => hentry (σ i) i (hz i)
  rw [sum_add_distrib, Equiv.sum_comp σ R] at h
  have hp := natDegree_prod_le univ (fun i => A (σ i) i)
  apply natDegree_mul_le.trans
  rw [natDegree_intCast,zero_add]
  omega

private theorem derivative_degree {F : K[X][X]} {d D E b : ℕ}
    (hd : 0 < d) (hf : DegreeBound F d D E b) :
    DegreeBound F.derivative (d-1) D E b := by
  intro j hj
  have h := hf (j+1) (by omega)
  rw [coeff_derivative]
  have hmul : (F.coeff (j+1) * (j+1 : K[X])).natDegree ≤ (F.coeff (j+1)).natDegree := by
    apply natDegree_mul_le.trans
    rw [← Nat.cast_add_one, natDegree_natCast, add_zero]
  have ht : (d-1)*D+D = d*D := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ _ from hd)]
  rw [Nat.succ_mul] at h
  split_ifs at h ⊢ <;> omega

/-- Removing the leading coefficient saves its whole nominal degree,
including any slack in the actual degree bound. -/
theorem discriminant_factor {F : K[X][X]} {D E : ℕ}
    (hd : 0 < F.natDegree) (hd' : F.derivative.natDegree = F.natDegree-1)
    (hf : DegreeBound F F.natDegree D E 0)
    (hne : resultant F F.derivative ≠ 0) :
    ∃ P : K[X], resultant F F.derivative = F.leadingCoeff * P ∧
      P.natDegree ≤ F.natDegree * (F.natDegree-1) * D + 2 * (F.natDegree-1) * E := by
  have hb : F.leadingCoeff.natDegree ≤ E := by
    have h := hf F.natDegree le_rfl
    rw [coeff_natDegree] at h
    omega
  let b := E - F.leadingCoeff.natDegree
  have hF : DegreeBound F F.natDegree D E b := by
    intro j hj
    by_cases he : j = F.natDegree
    · subst j
      rw [coeff_natDegree, ite_eq_left rfl]
      dsimp [b]
      omega
    · rw [ite_eq_right he]
      simpa using hf j hj
  have hdiv : F.leadingCoeff ∣ resultant F F.derivative := by
    rw [hd', resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨P,hp⟩ := hdiv
  refine ⟨P,hp,?_⟩
  have hdg := deg_det F F.derivative hd hF (derivative_degree hd hF)
  have hprod : F.leadingCoeff * P ≠ 0 := by rw [← hp]; exact hne
  rw [← hd', hp, natDegree_mul (left_ne_zero_of_mul hprod)
    (right_ne_zero_of_mul hprod), hd'] at hdg
  dsimp [b] at hdg
  have hmul : (F.natDegree-1)*E+E = F.natDegree*E := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ _ from hd)]
  rw [mul_assoc 2, two_mul]
  omega

/-- Sum over any distinct sites and arbitrary received ordinates. -/
theorem pair_budget {F G : K[X][X]} {D E H S : ℕ} (I : Finset K)
    (y : K → K) (x z : K → ℕ → ℕ) (hS : 0 < S) (hd : 0 < F.natDegree)
    (hf : DegreeBound F F.natDegree D E 0) (hg : DegreeBound G G.natDegree D H 0)
    (hx : ∀ a ∈ I, Diagram (taylor (C (y a)) F) a S (x a))
    (hz : ∀ a ∈ I, Diagram (taylor (C (y a)) G) a S (z a))
    (hne : resultant F G ≠ 0) :
    (∑ a ∈ I, ∑ i ∈ range S, x a i * z a i) ≤
      S * (F.natDegree*G.natDegree*D+G.natDegree*E+F.natDegree*H) := by
  calc
    _ ≤ ∑ a ∈ I, S * (resultant F G).rootMultiplicity a := by
      exact sum_le_sum fun a ha =>
        pair_of_diagrams hS (by omega) (hx a ha) (hz a ha) hne
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left S ((TraceCentre.content_charge I _).trans
        (by simpa using deg_det F G hd hf hg))

/-- Diagonal budget, including sites of degree drop. -/
theorem diagonal_budget {F : K[X][X]} {D E S : ℕ} (I : Finset K)
    (y : K → K) (x : K → ℕ → ℕ) (hS : 0 < S) (hd : 0 < F.natDegree)
    (hd' : F.derivative.natDegree = F.natDegree-1)
    (hf : DegreeBound F F.natDegree D E 0)
    (hx : ∀ a ∈ I, Diagram (taylor (C (y a)) F) a S (x a))
    (hne : resultant F F.derivative ≠ 0) :
    (∑ a ∈ I, ∑ i ∈ range S, x a i * (x a i - 1)) ≤
      S * (F.natDegree*(F.natDegree-1)*D+2*(F.natDegree-1)*E) := by
  obtain ⟨P,hp,hdeg⟩ := discriminant_factor hd hd' hf hne
  have hprod : F.leadingCoeff * P ≠ 0 := by rw [← hp]; exact hne
  calc
    _ ≤ ∑ a ∈ I, S * P.rootMultiplicity a := by
      apply sum_le_sum
      intro a ha
      have h := diagonal_of_diagram hS hd hd' (hx a ha) hne
      rw [hp,rootMultiplicity_mul hprod,mul_add] at h
      omega
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left S ((TraceCentre.content_charge I P).trans hdeg)

#print axioms pair_budget
#print axioms diagonal_budget

end ProximityGap.NewtonSylvester
