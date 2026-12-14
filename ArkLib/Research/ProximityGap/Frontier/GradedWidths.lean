/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedQuotient
import ArkLib.Data.Polynomial.Differential.JetDegree
import ArkLib.Data.MvPolynomial.WeightedDegree.Products

/-! # Graded quotient division at the actual coefficient widths

Use additive budgets even for the weak caps. Subtraction in the naturals
would accidentally keep a constant term after a cap has been exceeded.
The strict fifth inequality counts the actual specialization width.
-/
set_option autoImplicit false
open Finset Module MvPolynomial PolynomialDifferential
noncomputable section
namespace ProximityGap.GradedQuotient

structure Window where
  D : ℕ
  v : ℕ
  W : ℕ
  c : ℕ
  α : ℕ
  β : ℕ
  C : ℕ
  L : ℕ
  γ : ℕ

def orderWt : JetVariable 4 → ℕ
  | none => 0
  | some j => j.val

def lastWt : JetVariable 4 → ℕ
  | none => 0
  | some j => if j.val = 4 then 1 else 0

def gradeWt (r : Window) : JetVariable 4 → ℕ
  | none => 0
  | some j => r.α + if j.val = 0 then 0 else r.β

variable {K : Type*} [Field K] (r : Window) (G : DifferentialPolynomial K 4)

def exponents (i bonus : ℕ) : Set (JetVariable 4 →₀ ℕ) :=
  {e | e.weight jetDegreeWeight + i * weightedTotalDegree jetDegreeWeight G ≤ r.v ∧
       e.weight orderWt + i * weightedTotalDegree orderWt G ≤ r.W ∧
       e.weight lastWt + i * weightedTotalDegree lastWt G ≤ r.c ∧
       e.weight (gradeWt r) + i * weightedTotalDegree (gradeWt r) G ≤ r.C ∧
       e.weight (differentialWeight r.D) +
         i * (weightedTotalDegree (differentialWeight r.D) G + r.γ) < r.L + bonus}

def windowSpace (i bonus : ℕ) : Submodule K (DifferentialPolynomial K 4) :=
  restrictSupport K (exponents r G i bonus)

theorem exponents_finite (hD : 4 < r.D) (i bonus : ℕ) :
    (exponents r G i bonus).Finite := by
  have hp : ∀ j : JetVariable 4, differentialWeight r.D j ≠ 0 := by
    rintro (_|j)
    · exact one_ne_zero
    · simp only [differentialWeight]
      have := j.isLt
      omega
  apply (MvPolynomial.weightedDegreeSupport_finite _ hp (r.L + bonus)).subset
  intro e he
  exact (Nat.le_add_right _ _).trans he.2.2.2.2.le

theorem window_finite (hD : 4 < r.D) (i bonus : ℕ) :
    FiniteDimensional K (windowSpace r G i bonus) := by
  let : Finite (exponents r G i bonus) := (exponents_finite r G hD i bonus).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K (exponents r G i bonus))

theorem window_rank (i bonus : ℕ) :
    finrank K (windowSpace r G i bonus) = (exponents r G i bonus).ncard :=
  (Module.finrank_eq_nat_card_basis (basisRestrictSupport K (exponents r G i bonus))).trans
    (Nat.card_coe_set_eq _)

private theorem dominates {Q : DifferentialPolynomial K 4} (hg : G ≠ 0) (hq : Q ≠ 0)
    {e : JetVariable 4 →₀ ℕ} (he : e ∈ Q.support) (w : JetVariable 4 → ℕ) :
    ∃ b ∈ (G*Q).support, weightedTotalDegree w G + e.weight w ≤ b.weight w := by
  obtain ⟨b,hb,hmax⟩ := Finset.exists_mem_eq_sup (G*Q).support
    (MvPolynomial.support_nonempty.mpr (mul_ne_zero hg hq)) (Finsupp.weight w)
  change weightedTotalDegree w (G*Q) = b.weight w at hmax
  rw [weightedTotalDegree_mul w G Q hg hq] at hmax
  refine ⟨b,hb,le_trans ?_ hmax.le⟩
  exact Nat.add_le_add_left (Finset.le_sup (f := Finsupp.weight w) he) _

theorem divide_window (hg : G ≠ 0) (i : ℕ) (Q : DifferentialPolynomial K 4)
    (h : G * Q ∈ windowSpace r G i 0) : Q ∈ windowSpace r G (i+1) r.γ := by
  by_cases hq : Q = 0
  · rw [hq]
    exact Submodule.zero_mem _
  have ha : ∀ b ∈ (G*Q).support, b ∈ exponents r G i 0 :=
    fun _ hb => h hb
  change (↑Q.support : Set _) ⊆ exponents r G (i+1) r.γ
  intro e he
  have drop (w : JetVariable 4 → ℕ) (c : ℕ)
      (hw : ∀ b ∈ (G*Q).support, b.weight w + i * weightedTotalDegree w G ≤ c) :
      e.weight w + (i+1) * weightedTotalDegree w G ≤ c := by
    obtain ⟨b,hb,hmax⟩ := dominates G hg hq he w
    have := hw b hb
    rw [Nat.succ_mul]
    omega
  refine ⟨drop _ _ (fun b hb => (ha b hb).1), drop _ _ (fun b hb => (ha b hb).2.1),
    drop _ _ (fun b hb => (ha b hb).2.2.1), drop _ _ (fun b hb => (ha b hb).2.2.2.1), ?_⟩
  obtain ⟨b,hb,hmax⟩ := dominates G hg hq he (differentialWeight r.D)
  have := (ha b hb).2.2.2.2
  rw [Nat.succ_mul]
  omega

theorem enlarge_window (i : ℕ) : windowSpace r G i 0 ≤ windowSpace r G i r.γ := by
  apply restrictSupport_mono
  intro e he
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.trans_le (Nat.add_le_add_left
    (Nat.zero_le _) _)⟩

theorem terminal_window (hl : 0 < weightedTotalDegree lastWt G) :
    windowSpace r G (r.c+1) 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro Q hQ
  change Q = 0
  by_contra h
  obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr h
  have hm : e ∈ exponents r G (r.c+1) 0 := hQ he
  have h₁ := hm.2.2.1
  have h₂ := Nat.mul_le_mul_left (r.c+1) (show 1 ≤ weightedTotalDegree lastWt G from hl)
  omega

/-- A simultaneous kernel larger than the monomial losses yields an equation
escaping G, still in the original kernel after restoring its removed factors. -/
theorem escape_window (C : Submodule K (DifferentialPolynomial K 4))
    (hD : 4 < r.D) (hg : G ≠ 0) (hl : 0 < weightedTotalDegree lastWt G)
    (hs : ∑ i ∈ range (r.c+1), ((exponents r G (i+1) r.γ).ncard -
      (exponents r G (i+1) 0).ncard) <
      finrank K (windowSpace r G 0 0 ⊓ C : Submodule K (DifferentialPolynomial K 4))) :
    ∃ i < r.c+1, ∃ Q ∈ windowSpace r G i 0, G^i * Q ∈ C ∧ ¬ G ∣ Q := by
  apply escape G C (fun i => windowSpace r G i 0)
    (fun i => windowSpace r G (i+1) r.γ) (r.c+1)
    (fun _ _ => window_finite r G hD _ _) (fun _ _ => enlarge_window r G _)
    (fun i _ => divide_window r G hg i) (terminal_window r G hl)
  simpa only [window_rank] using hs

#print axioms window_rank
#print axioms divide_window
#print axioms escape_window
end ProximityGap.GradedQuotient
