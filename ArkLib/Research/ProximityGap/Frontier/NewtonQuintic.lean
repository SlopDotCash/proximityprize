/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonBudget
import ArkLib.Research.ProximityGap.Frontier.NewtonMesh
import ArkLib.Research.ProximityGap.Frontier.NewtonFace

/-! # The limiting degree-eighteen Newton partition

For the cube of a squarefree quintic the first and last faces suffice.
The diagonal charge gains a unit whenever the diagram is nonconstant.
This uses actual resultants and contact at arbitrary received ordinates.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.NewtonSylvester.Quintic

variable {K : Type*} [Field K] {F : K[X][X]} {a y : K} {x : ℕ → ℕ}

/-- The average height of a quintic Newton diagram is the ordinary
order read at its last face. -/
theorem area (hx : Diagram F a 60 x) (hd : F.natDegree = 5)
    (hp : ∃ j, F.coeff j ≠ 0 ∧ (F.coeff j).rootMultiplicity a = 0) :
    (F.coeff (x 0)).rootMultiplicity a = 0 ∧
    ∑ i ∈ range 60, x i = 60 * ((F.coeff (x 59)).rootMultiplicity a + x 59) := by
  have mesh : ∀ d, 0 < d → d ≤ F.natDegree → d ∣ 60 := by
    intro d h₁ h₂
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  have init := hx.parameter (by decide) (by omega) mesh hp 0
  rw [range_zero, sum_empty] at init
  refine ⟨by omega, ?_⟩
  have acc (t : ℕ) : ∑ i ∈ range t, x i =
      60 * (F.coeff (x t)).rootMultiplicity a + t * x t := by
    induction t with
    | zero => simpa using init.symm
    | succ t ih =>
      have hm := hx.antitone (Nat.le_succ t)
      have h₁ : (t+1)*(x t - x (t+1)) + (t+1)*x (t+1) = t*x t + x t := by
        rw [← mul_add, Nat.sub_add_cancel hm, Nat.succ_mul]
      rw [sum_range_succ, ih, hx.step mesh, add_assoc, add_assoc, h₁]
  rw [show 60 = 59+1 by rfl, sum_range_succ, acc 59, mul_add]
  omega

/-- Strict convexity at index zero, followed by integrality of the
order of the polynomial discriminant. -/
theorem variance {b z : ℕ} (ha : ∑ i ∈ range 60, x i = 60*b)
    (hz : ∑ i ∈ range 60, x i * (x i - 1) ≤ 60*z) :
    b*(b-1) + (if b < x 0 then 1 else 0) ≤ z := by
  let bonus := if b < x 0 then 1 else 0
  have hsite (i : ℕ) :
      2*b*x i + (if i = 0 then bonus else 0) ≤ x i*(x i-1) + x i + b*b := by
    have he : x i*(x i-1)+x i = x i*x i := by
      by_cases h : x i = 0
      · simp [h]
      · rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ x i by omega)]
    rw [he]
    by_cases h : i = 0
    · subst i
      simp only [ite_true, bonus]
      split
      · zify
        have h' : (b : ℤ) + 1 ≤ x 0 := by omega
        nlinarith [sq_nonneg ((x 0 : ℤ)-b-1)]
      · zify
        nlinarith [sq_nonneg ((x 0 : ℤ)-b)]
    · rw [ite_eq_right h, add_zero]
      zify
      nlinarith [sq_nonneg ((x i : ℤ)-b)]
  have h := sum_le_sum (s := range 60) fun i _ => hsite i
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ha, sum_const,
    card_range, smul_eq_mul, sum_ite_eq', ite_eq_left (by decide : 0 ∈ range 60)] at h
  have eq : b*(b-1)+b = b*b := by
    by_cases hb : b = 0
    · simp [hb]
    · rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ b by omega)]
  change b * (b-1) + bonus ≤ z
  have hb : bonus ≤ 1 := by unfold bonus; split <;> decide
  have he : 2*b*(60*b) = 120*(b*b) := by ring
  omega

open TraceBands TraceBands.Forward

private theorem length_three (u : ℕ) : loss 3 u = 3-u := by
  by_cases h : u < 3
  · rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> decide
  unfold loss
  rw [List.getElem?_eq_none (show (losses 3).length ≤ u by
    change 3 ≤ u; omega)]
  simp [Nat.sub_eq_zero_of_le (by omega : 3 ≤ u)]

/-- For a cube, every mark is controlled by its two extreme faces.
The extra discriminant order is available precisely when the
ordinary order is strictly below the specialized multiplicity. -/
theorem local_constraints {B : Key → K[X][X]} {e : Key} {c P : K[X]} {g : ℕ}
    (hchar : (637560 : K) ≠ 0) (hw : wt e = 8) (hr : e.r ≤ 1) (hl : len e = 3)
    (hc : c ≠ 0) (hb : B e = C c * F^3) (hcontact : Contact B a y g)
    (hd : F.natDegree = 5) (hd' : F.derivative.natDegree = F.natDegree-1)
    (hprim : F.map (evalRingHom a) ≠ 0)
    (hne : resultant F F.derivative ≠ 0)
    (hdisc : resultant F F.derivative = F.leadingCoeff * P) :
    ∃ b s : ℕ, b ≤ s ∧ s ≤ 5 ∧
      g ≤ 3*s+2*c.rootMultiplicity a ∧ g ≤ 3*b+c.rootMultiplicity a+3 ∧
      b*(b-1)+(if b < s then 1 else 0) ≤ P.rootMultiplicity a := by
  let R := taylor (C y) F
  have hdeg : R.natDegree = 5 := (natDegree_taylor _ _).trans hd
  have hn : R ≠ 0 := by intro h; simp [h] at hdeg
  obtain ⟨x,hx⟩ := exists_diagram R a 60 hn
  have hprim' : R.map (evalRingHom a) ≠ 0 := by
    unfold R
    rw [map_taylor]
    simpa using hprim
  have hp : ∃ j, R.coeff j ≠ 0 ∧ (R.coeff j).rootMultiplicity a = 0 := by
    obtain ⟨j,hj⟩ := support_nonempty.mpr hprim'
    rw [mem_support_iff, coeff_map, coe_evalRingHom] at hj
    refine ⟨j, ?_, rootMultiplicity_eq_zero hj⟩
    intro he
    simp [he] at hj
  obtain ⟨hi,harea⟩ := area hx hdeg hp
  let b := (R.coeff (x 59)).rootMultiplicity a + x 59
  have hbs : b ≤ x 0 := by
    have hle := sum_le_sum (s := range 60) fun i _ => hx.antitone (Nat.zero_le i)
    rw [harea, sum_const, card_range, smul_eq_mul] at hle
    exact Nat.le_of_mul_le_mul_left hle (by decide)
  have hmin : ∀ f ∈ Forward.support, wt f = 8 → len f < len e → B f = 0 := by
    intro f hf h1 h2
    have h3 := ((Forward.mem_support f).mp hf).2
    rw [hl] at h2
    unfold len at h2
    unfold wt at h1
    omega
  have band (t : ℕ) :
      g + (3-(c.rootMultiplicity a + 3*(R.coeff (x t)).rootMultiplicity a)) ≤
      3*x t + 3 + (c.rootMultiplicity a + 3*(R.coeff (x t)).rootMultiplicity a) := by
    have hf := (content_face a 60 (t+1) hc).mul
      ((hx.face t).pow (by decide) 3) (by decide)
    have hz : translated B a y e (c.rootMultiplicity a + 3*(R.coeff (x t)).rootMultiplicity a)
        (3*x t) ≠ 0 := by
      unfold translated
      rw [hb,taylor_mul,taylor_C,taylor_pow]
      simpa only [zero_add,mixed,R] using hf.nonzero
    have h := length_of_contact hchar hw hr hmin hcontact hz
    rw [hl, length_three] at h
    exact h
  refine ⟨b,x 0,hbs,(hx.bound 0).trans hdeg.le,?_,?_,?_⟩
  · have h := band 0
    omega
  · have h := band 59
    dsimp only [b]
    omega
  · apply variance harea
    have h := diagonal_of_diagram (by decide : 0 < 60) (by omega : 0 < F.natDegree)
      hd' (y := y) hx hne
    have hprod : F.leadingCoeff * P ≠ 0 := by rw [← hdisc]; exact hne
    rw [hdisc,rootMultiplicity_mul hprod,mul_add] at h
    omega

#print axioms local_constraints

end ProximityGap.NewtonSylvester.Quintic
