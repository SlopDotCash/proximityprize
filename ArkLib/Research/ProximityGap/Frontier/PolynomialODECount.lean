/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PolynomialFlowCount

/-! # A denominator-free regular count for explicit polynomial ODEs

For an equation P^(r) = H(x,P,...,P^(r-1)), ordinary differentiation is a
polynomial vector field on r state variables. With affine state weights
u+b*i and a grade cap J on H, its increment is b+(J-(u+b*r)). This replaces
the doubled loss of the general implicit equation. No initial hypersurface
factor is needed, since the highest jet is already eliminated.
-/
set_option autoImplicit false
namespace ProximityGap.PolynomialODE
open MvPolynomial Finset WeightedPinnedTaylor PolynomialFlow
noncomputable section
variable {F : Type*} [Field F] {r n A k u b J : ℕ}

def jets (P : Polynomial F) : Fin r → Polynomial F := fun i => Polynomial.derivative^[i.val] P

def vector (H : MvPolynomial (Option (Fin r)) F) (i : Fin r) :
    MvPolynomial (Option (Fin r)) F :=
  if h : i.val + 1 < r then X (some ⟨i.val + 1, h⟩) else H

/-- An explicit polynomial ODE, in ordinary rather than Hasse derivatives. -/
def Solves (H : MvPolynomial (Option (Fin r)) F) (P : Polynomial F) : Prop :=
  Polynomial.derivative^[r] P = aeval (state (jets (r := r) P)) H

theorem trajectory (H : MvPolynomial (Option (Fin r)) F)
    (P : Polynomial F) (hP : Solves H P) : Trajectory (vector H) (jets P) := by
  intro i
  unfold vector
  split_ifs with hi
  · rw [aeval_X]
    change Polynomial.derivative (Polynomial.derivative^[i.val] P) =
      Polynomial.derivative^[i.val + 1] P
    rw [Function.iterate_succ_apply']
  · have he : i.val + 1 = r := by omega
    change Polynomial.derivative (Polynomial.derivative^[i.val] P) = _
    have hh : Polynomial.derivative (Polynomial.derivative^[i.val] P) =
        Polynomial.derivative^[r] P := by
      simpa only [Nat.succ_eq_add_one, he] using (Function.iterate_succ_apply' Polynomial.derivative i.val P).symm
    rw [hh]
    exact hP

/-- The last polynomial velocity spends one loss, not twice the loss. -/
theorem vector_degree (H : MvPolynomial (Option (Fin r)) F)
    (hJ : H.weightedTotalDegree (fun o : Option (Fin r) => o.elim 0 (weight u b)) ≤ J) :
    ∀ i, (vector H i).weightedTotalDegree
      (fun o : Option (Fin r) => o.elim 0 (weight u b)) ≤
      weight u b i + (b + AffineGradeTaylor.loss r u b J) := by
  intro i
  unfold vector
  split_ifs with hi
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply X_mem_restrictWeightedDegree
    simp only [Option.elim_some, weight, Nat.mul_add, Nat.mul_one]
    omega
  · have he : i.val + 1 = r := by omega
    apply hJ.trans
    have hx : b * r = b * i.val + b := by
      calc
        b * r = b * (i.val + 1) := congrArg (b * ·) he.symm
        _ = _ := by ring
    unfold weight AffineGradeTaylor.loss
    omega

/-- In the Taylor range, the density price pays for each initial coordinate. -/
theorem coordinate_price (hrk : r ≤ k) (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (i : Fin r) :
    (weight u b i : ℚ) ≤ rate n A k (max u (b + AffineGradeTaylor.loss r u b J)) := by
  let C := max u (b + AffineGradeTaylor.loss r u b J)
  have huC : u ≤ C := le_max_left _ _
  have hbC : b ≤ C := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hi : weight u b i ≤ k * C := by
    calc
      _ ≤ C + C * i.val := Nat.add_le_add huC (Nat.mul_le_mul_right _ hbC)
      _ = (i.val + 1) * C := by ring
      _ ≤ k * C := Nat.mul_le_mul_right _ (by omega)
  apply (Nat.cast_le.mpr hi).trans
  unfold rate
  apply (le_div_iff₀ (by exact_mod_cast hk.trans_le hkA : (0 : ℚ) < A)).mpr
  have h : k * C * A ≤ k * n * C := by
    calc
      _ ≤ k * C * n := Nat.mul_le_mul_left _ hAn
      _ = _ := by ring
  exact_mod_cast h

/-- An unconditional agreement bound for finite families solving one explicit
polynomial ODE over any field. The required factorials and weights are nonzero.
There is no separant hypothesis, no hypersurface factor, and no product guard. -/
theorem count (hr : 0 < r) (H : MvPolynomial (Option (Fin r)) F)
    (hJ : H.weightedTotalDegree (fun o : Option (Fin r) => o.elim 0 (weight u b)) ≤ J)
    (hu : 0 < u) (hweights : ∀ i : Fin r, (weight u b i : F) ≠ 0)
    (hrk : r ≤ k) (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ∀ j < k, (j.factorial : F) ≠ 0)
    (S : Finset (Polynomial F)) (hdeg : ∀ P ∈ S, P.degree < k)
    (hsol : ∀ P ∈ S, Solves H P)
    (hA : ∀ P ∈ S, A ≤ {j | P.eval (dom j) = y j}.ncard) :
    (S.card : ℚ) ≤ rate n A k (max u (b + AffineGradeTaylor.loss r u b J)) ^ r /
      (∏ i : Fin r, weight u b i : ℕ) := by
  classical
  let i₀ : Fin r := ⟨0, hr⟩
  let T := S.image (jets (r := r))
  have hzero (P : Polynomial F) : jets (r := r) P i₀ = P := rfl
  have hinj : Function.Injective (jets (r := r) (F := F)) := by
    intro P Q he
    exact congrFun he i₀
  have hproj : Set.InjOn (fun z : Fin r → Polynomial F => z i₀) T := by
    intro z hz t ht he
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hz
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp ht
    exact congrArg jets he
  have hb := PolynomialFlow.count (vector H) (weight u b)
    (b + AffineGradeTaylor.loss r u b J) (vector_degree H hJ)
    (fun i => Nat.add_pos_left hu _) hweights i₀ (by
      simpa only [i₀, weight, mul_zero, add_zero] using coordinate_price
        (u := u) (b := b) (J := J) hrk hk hkA hAn)
    dom y hk hkA hAn hchar T hproj (by
      intro z hz
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hz
      exact hdeg P hP) (by
      intro z hz
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hz
      exact trajectory H P (hsol P hP)) (by
      intro z hz
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hz
      exact hA P hP)
  simpa only [T, card_image_of_injective S hinj, Fintype.card_fin,
    i₀, weight, mul_zero, add_zero] using hb

#print axioms trajectory
#print axioms vector_degree
#print axioms coordinate_price
#print axioms count
end
end ProximityGap.PolynomialODE
