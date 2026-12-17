/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedRank
import ArkLib.Research.ProximityGap.Frontier.MinimumNormHits

/-! # Simultaneous integer orders from a variance lower bound

Scale centered marginals by the ratio of required energy to actual
energy. The centered gain is exact and the quadratic cost only decreases.
This construction avoids square roots.
-/

set_option autoImplicit false
open Finset
namespace ProximityGap.GradedCurvature
open MinimumNormHits

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
private theorem abs_budget {l V : ℝ} (hl : 0 < l) (hv : V ≤ 1/1000)
    (z : κ → ℝ) (hsq : ∑ x, (z x)^2 ≤ Fintype.card κ * (l^2*V)) :
    ∑ x, |z x| ≤ Fintype.card κ * (l/30) := by
  have hsite (x : κ) : 60*l*|z x| ≤ l^2 + 900*(z x)^2 := by
    have h := sq_nonneg (l-30*|z x|)
    rw [sub_sq, mul_pow, sq_abs] at h
    linarith
  have h := sum_le_sum (s := univ) fun x _ => hsite x
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ] at h
  have hn : 0 ≤ (Fintype.card κ : ℝ)*l^2 := by positivity
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 60*l)
  linarith only [h,hsq,mul_le_mul_of_nonneg_left hv hn,hn]

/-- One choice of integer orders for all words, paying the aggregate
rank debit just once. Set (a,v) to (1,0) for the signed half-rate
schedule, or (1/2,1/8) to halve the linear penalty. -/
theorem integer_orders [Nonempty κ] (I : Finset ι) (r : ι → Row)
    {F : Finset (Finset κ)} (hne : F.Nonempty) {A : ℕ}
    (hsize : ∀ J ∈ F, J.card = A) {s m l V : ℝ}
    (hs : (A : ℝ) = Fintype.card κ * s) (hs₀ : 0 ≤ s)
    (hl : 0 < l) (hm : l*s ≤ m) (hv : 0 < V) (hv' : V ≤ 1/1000)
    (hbound : ∀ w : Finset κ → ℝ, (∀ J ∈ F, 0 ≤ w J) → (∑ J ∈ F, w J) = 1 →
      Fintype.card κ * (V+s^2) ≤ ∑ x, (∑ J ∈ F, w J * hit ℝ J x) ^ 2)
    (a v : ℝ) (ha : 1/2 ≤ a) (hc : 0 ≤ v)
    (hb : ∀ u : ℝ, 0 ≤ u → 2*u ≤ u^2+2*(a*u+v)) :
    ∃ y : κ → ℕ,
      (∀ J ∈ F, (m-1)*A + l*(Fintype.card κ * V) ≤ (↑(∑ x ∈ J, y x) : ℝ)) ∧
      (∑ x, rank I r (y x)) ≤ Fintype.card κ * rank I r m +
        I.card * Fintype.card κ * (9*(l^2*V)/14 + 3*a*(l/30) + 15*v) := by
  obtain ⟨p,hp,hmin⟩ := exists_minimizer hne
  obtain ⟨w,hw,hw₁,hpw⟩ := distribution hp
  have hmoment : Fintype.card κ * (V+s^2) ≤ energy p := by
    unfold energy
    simp_rw [hpw]
    exact hbound w hw hw₁
  let E := ∑ x, (p x-s)^2
  have he : Fintype.card κ * V ≤ E := by
    unfold E
    rw [centered_energy hsize hs hp, hs]
    linarith only [hmoment]
  have he₀ : 0 < E := lt_of_lt_of_le (by positivity) he
  let L := l*(Fintype.card κ * V)/E
  have hL : 0 ≤ L := div_nonneg (by positivity) he₀.le
  have hL' : L ≤ l := (div_le_iff₀ he₀).mpr (mul_le_mul_of_nonneg_left he hl.le)
  have hLE : L*E = l*(Fintype.card κ * V) := div_mul_cancel₀ _ he₀.ne'
  let z := fun x => L*(p x-s)
  let y := orders p s m L
  refine ⟨y,?_,?_⟩
  · intro J hJ
    rw [← hLE]
    exact floor_hits hsize hs hp hmin m L hL hJ
  have hround (x : κ) (_ : x ∈ univ) : (y x : ℝ) ≤ m+z x := by
    apply Nat.floor_le
    linarith only [hm,mul_le_mul_of_nonneg_right hL' hs₀,
      mul_nonneg hL ((mass hsize hp).1 x).1]
  have hzero : ∑ x, z x = 0 := by
    simp only [z,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
      (mass hsize hp).2,hs,sub_self,mul_zero]
  have hsq : ∑ x, (z x)^2 ≤ Fintype.card κ * (l^2*V) := by
    simp only [z,mul_pow,← mul_sum]
    change L^2*E ≤ _
    rw [sq,mul_assoc,hLE]
    have h := mul_le_mul_of_nonneg_right hL' (by positivity : 0 ≤ l*(Fintype.card κ * V))
    exact h.trans_eq (by ring)
  have habs := abs_budget hl hv' z hsq
  rw [← card_univ (α := κ)] at hsq habs ⊢
  exact debit I r univ m a v z (fun x => y x) ha hc hb hround hzero hsq habs

#print axioms integer_orders
end ProximityGap.GradedCurvature
