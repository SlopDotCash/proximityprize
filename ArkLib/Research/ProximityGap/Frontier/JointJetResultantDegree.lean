/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.JetResultantDegree

/-! # Simultaneous degree and derivative-index budgets for singular elimination

The coefficient transport follows `JetSeparantElimination.coefficient_degree`;
the determinant estimate is `WeightedJetResultant.sharp_degree_le`. Keeping the
eliminated exponent gives the subtraction `m² d`, where `d` is its weight.
No weighted regular-chart or geometric pullback estimate is used here.
-/
set_option autoImplicit false
namespace ProximityGap.JointJetResultantDegree
open PolynomialDifferential MvPolynomial JetSeparantElimination
noncomputable section
variable {F : Type*} [CommRing F] {r : ℕ}

/-- The independent variable has weight zero; jet `i` has weight `w i`. -/
def jetWeight (w : ℕ → ℕ) : JetVariable r → ℕ
  | none => 0
  | some i => w i

/-- Coefficient extraction preserves the complete budget, including the removed jet. -/
theorem coefficient_weight (Q : DifferentialPolynomial F (r + 1)) (w : ℕ → ℕ)
    {J j : ℕ} (hQ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (hj : (presentation r Q).coeff j ≠ 0) :
    ((presentation r Q).coeff j).weightedTotalDegree (jetWeight w) + w (r + 1) * j ≤ J := by
  classical
  let v : Option (JetVariable r) → ℕ := fun x => x.elim (w (r + 1)) (jetWeight w)
  have hr : (rename (varEquiv r) Q).weightedTotalDegree v ≤ J := by
    apply le_trans _ hQ
    rw [rename_eq_aeval]
    apply weightedTotalDegree_aeval_le_of_le (jetWeight w) v _ Q
    intro x
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply X_mem_restrictWeightedDegree
    cases x with
    | none => simp [v, jetWeight]
    | some i =>
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [v, jetWeight]
  have hs (u) (hu : u ∈ ((presentation r Q).coeff j).support) :
      u.weight (jetWeight w) + w (r + 1) * j ≤ J := by
    change u ∈ ((optionEquivLeft F (JetVariable r) (rename (varEquiv r) Q)).coeff j).support at hu
    have h := (le_weightedTotalDegree v ((mem_support_coeff_optionEquivLeft F).mp hu)).trans hr
    rw [show v = (fun x => x.elim (w (r + 1)) (jetWeight w)) from rfl,
      Finsupp.weight_optionElim] at h
    omega
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hj
  have hjJ := hs u hu
  have hd : ((presentation r Q).coeff j).weightedTotalDegree (jetWeight w) ≤ J - w (r+1)*j := by
    apply Finset.sup_le
    intro a ha
    have := hs a ha
    omega
  omega

/-- The derivative-resultant bound with the eliminated weight fully deducted.
The guards ensure natural subtraction does not hide an impossible budget. -/
theorem derivative_resultant {σ : Type*} (w : σ → ℕ) (P : Polynomial (MvPolynomial σ F))
    {m J d : ℕ} (hm : 0 < m) (hmd : m * d ≤ J)
    (hP : ∀ j, P.coeff j ≠ 0 → (P.coeff j).weightedTotalDegree w + d * j ≤ J) :
    (Polynomial.resultant P P.derivative m (m - 1)).weightedTotalDegree w ≤
      (2 * m - 1) * J - m * m * d := by
  have hd : d ≤ J := by nlinarith
  have hG (j : ℕ) (hj : P.derivative.coeff j ≠ 0) :
      (P.derivative.coeff j).weightedTotalDegree w + d * j ≤ J - d := by
    have hn : P.coeff (j + 1) ≠ 0 := by
      intro hz
      apply hj
      simp [Polynomial.coeff_derivative, hz]
    have he := hP (j + 1) hn
    have hh : (P.derivative.coeff j).weightedTotalDegree w ≤
        (P.coeff (j+1)).weightedTotalDegree w := by
      rw [Polynomial.coeff_derivative,
        ← mem_restrictWeightedDegree_iff_weightedTotalDegree_le]
      have ht : (j + 1) • P.coeff (j+1) ∈
          restrictWeightedDegree (R := F) w ((P.coeff (j+1)).weightedTotalDegree w) :=
        (restrictWeightedDegree (R := F) w _).toAddSubmonoid.nsmul_mem
          (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr le_rfl) _
      simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm] using ht
    rw [Nat.mul_add, Nat.mul_one] at he
    omega
  have h := WeightedJetResultant.sharp_degree_le w P P.derivative m (m-1) d J (J-d) hP hG
  have he : (m - 1)*J + m*(J-d) - m*(m-1)*d = (2*m-1)*J - m*m*d := by
    have hm1 : m - 1 + 1 = m := by omega
    have h2m : 2*m-1 = m+(m-1) := by omega
    have hJ : J-d+d = J := Nat.sub_add_cancel hd
    have hfirst : (m-1)*J + m*(J-d) + m*d = (2*m-1)*J := by nlinarith
    have hsecond : m*(m-1)*d + m*d = m*m*d := by nlinarith
    omega
  exact he ▸ h

/-- A singular elimination obeys this bound for every assignment of jet weights.
The highest jet must be active. There is no characteristic guard for degree alone. -/
theorem lower_weight (Q : DifferentialPolynomial F (r + 1)) (w : ℕ → ℕ)
    {J : ℕ} (hQ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (hm : 0 < jetDegree Q (Fin.last (r + 1))) :
    (lower Q).weightedTotalDegree (jetWeight w) ≤
      (2 * jetDegree Q (Fin.last (r + 1)) - 1) * J -
        jetDegree Q (Fin.last (r + 1)) ^ 2 * w (r + 1) := by
  have hn : presentation r Q ≠ 0 := by
    intro hz
    have hh := presentation_degree Q
    rw [hz, Polynomial.natDegree_zero] at hh
    omega
  have hh := coefficient_weight Q w hQ (Polynomial.leadingCoeff_ne_zero.mpr hn)
  rw [presentation_degree] at hh
  have hmd : jetDegree Q (Fin.last (r + 1)) * w (r + 1) ≤ J := by nlinarith
  simpa only [lower, pow_two] using derivative_resultant (jetWeight w) (presentation r Q)
    hm hmd (fun j hj => coefficient_weight Q w hQ hj)

/-- The cap envelope increases while the eliminated degree fits the weighted budget. -/
theorem envelope_mono {m c J d : ℕ} (hm : 0 < m) (hmc : m ≤ c) (hc : c * d ≤ J) :
    (2*m-1)*J-m*m*d ≤ (2*c-1)*J-c*c*d := by
  have hm1 : 2*m-1+1 = 2*m := by omega
  have hc1 : 2*c-1+1 = 2*c := by omega
  have hsub : (c+m)*d ≤ 2*J := by nlinarith
  have hmcd : c-m+m=c := by omega
  have hdiff : (2*c-1)*J+m*m*d ≥ (2*m-1)*J+c*c*d := by
    nlinarith [Nat.zero_le ((c-m)*(2*J-(c+m)*d)), Nat.sub_add_cancel hsub]
  omega

/-- A usable uniform cap, with its necessary compatibility guard. -/
theorem lower_weight_cap (Q : DifferentialPolynomial F (r + 1)) (w : ℕ → ℕ)
    {J c : ℕ} (hQ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (hm : 0 < jetDegree Q (Fin.last (r + 1)))
    (hc : jetDegree Q (Fin.last (r + 1)) ≤ c) (hcJ : c * w (r + 1) ≤ J) :
    (lower Q).weightedTotalDegree (jetWeight w) ≤ (2*c-1)*J-c^2*w (r+1) :=
  (lower_weight Q w hQ hm).trans (by simpa only [pow_two] using envelope_mono hm hc hcJ)

/-- Simultaneous total-degree and derivative-index caps. The top cap can always
be chosen as the minimum of the supplied cap, `V`, and `W / (r+1)`. -/
theorem lower_joint (Q : DifferentialPolynomial F (r + 1)) {V W c : ℕ}
    (hV : jetTotalDegree Q ≤ V) (hW : Q.weightedTotalDegree (jetWeight id) ≤ W)
    (hm : 0 < jetDegree Q (Fin.last (r + 1)))
    (hc : jetDegree Q (Fin.last (r + 1)) ≤ c) (hcV : c ≤ V) (hcW : c * (r + 1) ≤ W) :
    jetTotalDegree (lower Q) ≤ (2*c-1)*V-c^2 ∧
    (lower Q).weightedTotalDegree (jetWeight id) ≤ (2*c-1)*W-(r+1)*c^2 := by
  constructor
  · have h := lower_weight_cap Q (fun _ => 1) hV hm hc (by simpa using hcV)
    have he : jetWeight (r := r) (fun _ => 1) = jetDegreeWeight := by
      funext x
      cases x <;> rfl
    rw [he] at h
    simpa only [jetTotalDegree, mul_one] using h
  · simpa only [id_eq, Nat.mul_comm (c^2) (r+1)] using lower_weight_cap Q id hW hm hc hcW

/-- The derivative-index budget supplies a highest-jet cap, even at weight zero. -/
theorem top_weight_le (Q : DifferentialPolynomial F (r + 1)) (w : ℕ → ℕ) {J : ℕ}
    (hQ : Q.weightedTotalDegree (jetWeight w) ≤ J) :
    jetDegree Q (Fin.last (r + 1)) * w (r + 1) ≤ J := by
  by_cases hm : jetDegree Q (Fin.last (r + 1)) = 0
  · simp [hm]
  have hn : presentation r Q ≠ 0 := by
    intro hz
    apply hm
    simpa [hz] using (presentation_degree Q).symm
  have hh := coefficient_weight Q w hQ (Polynomial.leadingCoeff_ne_zero.mpr hn)
  rw [presentation_degree] at hh
  nlinarith

/-- Automatic compatible cap: the input degree and index caps are used together. -/
theorem lower_joint_min (Q : DifferentialPolynomial F (r + 1)) {V W c : ℕ}
    (hV : jetTotalDegree Q ≤ V) (hW : Q.weightedTotalDegree (jetWeight id) ≤ W)
    (hm : 0 < jetDegree Q (Fin.last (r + 1)))
    (hc : jetDegree Q (Fin.last (r + 1)) ≤ c) :
    let C := min c (min V (W / (r+1)))
    jetTotalDegree (lower Q) ≤ (2*C-1)*V-C^2 ∧
    (lower Q).weightedTotalDegree (jetWeight id) ≤ (2*C-1)*W-(r+1)*C^2 := by
  dsimp only
  have ht : jetDegree Q (Fin.last (r+1)) ≤ W / (r+1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (top_weight_le Q id hW)
  exact lower_joint Q hV hW hm (le_min hc (le_min ((jetDegree_le_total Q _).trans hV) ht))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((Nat.le_div_iff_mul_le (by omega)).mp ((min_le_right _ _).trans (min_le_right _ _)))

/-- The improved bound is strictly below the old coarse bound on every active stage. -/
theorem envelope_lt_coarse {c V : ℕ} (hc : 0 < c) (hV : 0 < V) :
    (2*c-1)*V-c^2 < 2*c*V := by
  have h : 2*c-1+1=2*c := by omega
  have hs : (2*c-1)*V-c^2 ≤ (2*c-1)*V := Nat.sub_le _ _
  nlinarith

/-- A linear combination of the two caps controls any affine progression of jet weights. -/
theorem affine_weight_le (Q : DifferentialPolynomial F r) {V W : ℕ}
    (hV : jetTotalDegree Q ≤ V) (hW : Q.weightedTotalDegree (jetWeight id) ≤ W)
    (u b : ℕ) : Q.weightedTotalDegree (jetWeight (fun i => u+b*i)) ≤ u*V+b*W := by
  classical
  have he : jetWeight (r := r) (fun i => u+b*i) =
      fun x => u*jetDegreeWeight x+b*jetWeight id x := by
    funext x
    cases x <;> simp [jetWeight, jetDegreeWeight]
  apply Finset.sup_le
  intro a ha
  have hv := (le_weightedTotalDegree jetDegreeWeight ha).trans hV
  have hw := (le_weightedTotalDegree (jetWeight id) ha).trans hW
  have he' : a.weight (jetWeight (fun i => u+b*i)) =
      u*a.weight jetDegreeWeight+b*a.weight (jetWeight id) := by
    rw [he]
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [he']
  exact Nat.add_le_add (Nat.mul_le_mul_left u hv) (Nat.mul_le_mul_left b hw)

/-- Affine jet weights retain both deductions in a single resultant bound. -/
theorem lower_affine_joint (Q : DifferentialPolynomial F (r + 1)) {V W c : ℕ}
    (hV : jetTotalDegree Q ≤ V) (hW : Q.weightedTotalDegree (jetWeight id) ≤ W)
    (hm : 0 < jetDegree Q (Fin.last (r + 1)))
    (hc : jetDegree Q (Fin.last (r + 1)) ≤ c) (hcV : c ≤ V) (hcW : c * (r + 1) ≤ W)
    (u b : ℕ) :
    (lower Q).weightedTotalDegree (jetWeight (fun i => u+b*i)) ≤
      (2*c-1)*(u*V+b*W)-c^2*(u+b*(r+1)) := by
  apply lower_weight_cap Q (fun i => u+b*i) (affine_weight_le Q hV hW u b) hm hc
  have h := Nat.add_le_add (Nat.mul_le_mul_left u hcV) (Nat.mul_le_mul_left b hcW)
  nlinarith

/-- The natural subtraction in an active compatible envelope is exact. -/
theorem envelope_add {m J d : ℕ} (hm : 0 < m) (hJ : m * d ≤ J) :
    ((2*m-1)*J-m^2*d)+m^2*d=(2*m-1)*J := by
  apply Nat.sub_add_cancel
  have h2 : 2*m-1=m+(m-1) := by omega
  have hm1 : m-1+1=m := by omega
  nlinarith [Nat.mul_le_mul_left (2*m-1) hJ, Nat.zero_le ((m-1)*m*d)]

/-- Active-factor envelopes are superadditive. Thus factoring between eliminations
cannot increase the combined degree or index budget. -/
theorem envelope_superadd {m n J K d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hJ : m * d ≤ J) (hK : n * d ≤ K) :
    ((2*m-1)*J-m^2*d)+((2*n-1)*K-n^2*d) ≤
      (2*(m+n)-1)*(J+K)-(m+n)^2*d := by
  have h₁ := envelope_add hm hJ
  have h₂ := envelope_add hn hK
  have h₃ := envelope_add (by omega : 0 < m+n) (by nlinarith : (m+n)*d ≤ J+K)
  have hm1 : 2*m-1+1=2*m := by omega
  have hn1 : 2*n-1+1=2*n := by omega
  have hmn : 2*(m+n)-1+1=2*(m+n) := by omega
  nlinarith [Nat.mul_le_mul_left (2*n) hJ, Nat.mul_le_mul_left (2*m) hK]

/-- A retained inactive factor pays its own weight and can be added to an active budget. -/
theorem envelope_inactive {m J K d : ℕ} (hm : 0 < m) (hJ : m * d ≤ J) :
    ((2*m-1)*J-m^2*d)+K ≤ (2*m-1)*(J+K)-m^2*d := by
  have h₁ := envelope_add hm hJ
  have h₂ := envelope_add hm (hJ.trans (Nat.le_add_right J K))
  have hm1 : 1 ≤ 2*m-1 := by omega
  nlinarith

/-- An inactive highest jet is removed by its constant coefficient. Its weight
is unchanged; replacing it by the empty Sylvester determinant would lose solutions. -/
theorem inactive_coefficient (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (ht : jetDegree Q (Fin.last (r + 1)) = 0) :
    (presentation r Q).coeff 0 ≠ 0 ∧
    (∀ w : ℕ → ℕ, ((presentation r Q).coeff 0).weightedTotalDegree (jetWeight w) ≤
      Q.weightedTotalDegree (jetWeight w)) ∧
    ∀ P : Polynomial F, differentialSpecialization ((presentation r Q).coeff 0) P =
      differentialSpecialization Q P := by
  have he : presentation r Q = Polynomial.C ((presentation r Q).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero ((presentation_degree Q).trans ht)
  have hn : (presentation r Q).coeff 0 ≠ 0 := by
    intro hz
    apply hQ
    apply (presentation r).injective
    rw [he, hz]
    simp only [map_zero]
  refine ⟨hn, ?_, ?_⟩
  · intro w
    simpa only [Nat.mul_zero, Nat.add_zero] using coefficient_weight Q w le_rfl hn
  · intro P
    have h := presentation_eval Q P
    rwa [he, Polynomial.map_C, Polynomial.eval_C] at h

/-- A nonzero lower equation for all singular solutions, with both improved budgets.
Irreducibility and the explicit nonzero degree cast are used only for nonvanishing. -/
theorem singular_lower_joint {K : Type*} [Field K]
    (Q : DifferentialPolynomial K (r + 1)) (hQ : Irreducible Q) {V W c : ℕ}
    (hV : jetTotalDegree Q ≤ V) (hW : Q.weightedTotalDegree (jetWeight id) ≤ W)
    (hc : jetDegree Q (Fin.last (r + 1)) ≤ c) (hcV : c ≤ V) (hcW : c * (r + 1) ≤ W)
    (hchar : (jetDegree Q (Fin.last (r + 1)) : K) ≠ 0) :
    lower Q ≠ 0 ∧
    jetTotalDegree (lower Q) ≤ (2*c-1)*V-c^2 ∧
    (lower Q).weightedTotalDegree (jetWeight id) ≤ (2*c-1)*W-(r+1)*c^2 ∧
    ∀ P : Polynomial K, differentialSpecialization Q P = 0 →
      differentialSpecialization (separant Q (Fin.last (r+1))) P = 0 →
      differentialSpecialization (lower Q) P = 0 := by
  have hm : 0 < jetDegree Q (Fin.last (r+1)) := by
    by_contra h
    have hz : jetDegree Q (Fin.last (r+1)) = 0 := by omega
    exact hchar (by simp [hz])
  have hb := lower_joint Q hV hW hm hc hcV hcW
  exact ⟨lower_ne_zero_of_degree hQ hchar, hb.1, hb.2, singular_solution Q hm⟩

#print axioms lower_affine_joint
#print axioms envelope_add
#print axioms envelope_superadd
#print axioms envelope_inactive
#print axioms inactive_coefficient
#print axioms top_weight_le
#print axioms lower_joint_min
#print axioms envelope_lt_coarse
#print axioms affine_weight_le
#print axioms singular_lower_joint
#print axioms coefficient_weight
#print axioms derivative_resultant
#print axioms lower_weight
#print axioms envelope_mono
#print axioms lower_weight_cap
#print axioms lower_joint
end
end ProximityGap.JointJetResultantDegree
