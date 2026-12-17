/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaJetContact

/-! # Partial restoration at a multiple point

When t divisions receive no extra order, restoring j of those powers
suffices if b j ≥ t². Track the product of the two local orders. -/

set_option autoImplicit false

namespace ProximityGap.McaPartialRestoration

open Polynomial
open McaTaylorRestoration (expand expand_ne_zero one_partial restore)
open McaTriangularLayer (Dir grade countJet freeChart jetPoint restore_at_message)

/-- If f has order r and the leftover factor has order c, the section
with j restored powers has order at least c + j(r−1). -/
theorem orders {b t r c j : ℕ} (ht : t < b) (hr : 1 ≤ r)
    (hj : t * t ≤ b * j) (hb : b ≤ t * r + c) :
    b - t ≤ r * (c + j * (r - 1)) := by
  have hb0 : 0 < b := by omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left, Nat.sub_le_iff_le_add]
  by_cases h : t * (1 + s) ≤ b
  · have key : t * (2 + s) ≤ b + (1 + s) * j := by
      apply Nat.le_of_mul_le_mul_left _ hb0
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le ht.le
      rw [hw] at h hj ⊢
      nlinarith only [Nat.mul_le_mul_left (1 + s) hj, Nat.mul_le_mul_left w h]
    nlinarith only [Nat.mul_le_mul_left s key, Nat.mul_le_mul_left (1 + s) hb]
  · have key : t ≤ (1 + s) * j := by
      apply Nat.le_of_mul_le_mul_left _ hb0
      nlinarith only [Nat.mul_le_mul_left (1 + s) hj, Nat.mul_le_mul_left t (le_of_not_ge h)]
    nlinarith only [Nat.mul_le_mul_left s key, le_of_not_ge h, Nat.zero_le ((1 + s) * c)]

variable {R σ : Type*} [CommRing R] [IsDomain R]

private theorem order_mul (p q : R[X]) (hp : p ≠ 0) (hq : q ≠ 0) (t : ℕ) :
    (p ^ t * q).rootMultiplicity 0 =
      t * p.rootMultiplicity 0 + q.rootMultiplicity 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, rootMultiplicity_mul
      (mul_ne_zero hp (mul_ne_zero (pow_ne_zero t hp) hq)), ih, Nat.succ_mul]
    omega

theorem partial_order (a : σ → R) (l : σ) {f g : MvPolynomial σ R} (hf : f ≠ 0)
    {b t j : ℕ} (ht : t < b) (hj : t * t ≤ b * j) (hv : X ∣ expand a f)
    (h : X ^ b ∣ expand a (f ^ t * g)) :
    ∃ u : ℕ, b - t ≤ (expand a f).rootMultiplicity 0 * u ∧
      X ^ u ∣ expand a ((MvPolynomial.pderiv l f) ^ j * g) := by
  have hp := expand_ne_zero a hf
  have hr : 1 ≤ (expand a f).rootMultiplicity 0 := by
    simpa [le_rootMultiplicity_iff hp] using hv
  by_cases hg : g = 0
  · refine ⟨b, ?_, by simp [hg]⟩
    exact (Nat.sub_le b t).trans (Nat.le_mul_of_pos_left _ hr)
  have hq := expand_ne_zero a hg
  have hb : b ≤ (expand a f ^ t * expand a g).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff (mul_ne_zero (pow_ne_zero t hp) hq), map_zero, sub_zero]
    simpa only [map_mul, map_pow] using h
  rw [order_mul _ _ hp hq] at hb
  refine ⟨_, orders ht hr hj hb, ?_⟩
  have hf' := pow_rootMultiplicity_dvd (expand a f) 0
  have hg' := pow_rootMultiplicity_dvd (expand a g) 0
  rw [map_zero, sub_zero] at hf' hg'
  rw [map_mul, map_pow, pow_add, mul_comm _ (_ - 1), pow_mul, mul_comm]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (one_partial a l hf') j) hg'

omit [IsDomain R] in
/-- Ordinary vanishing of the equation gives positive Taylor order. -/
theorem vanishes (a : σ → R) (f : MvPolynomial σ R) (h : MvPolynomial.eval a f = 0) :
    X ∣ expand a f := by
  have he : (expand a f).eval 0 = MvPolynomial.C (MvPolynomial.eval a f) := by
    clear h
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [h, map_zero] at he
  exact X_dvd_iff.mpr (by simpa only [← coeff_zero_eq_eval_zero] using he)

/-- Of q+t common factors, q are fully restored and j of the last t
are reinstated. The hypothesis on the weight pays only for q. -/
theorem at_message {F : Type*} [Field F] (sites : Finset F) (b s : F → F) (z : F)
    (P : F[X]) {D N m μ q t j : ℕ} (hD : D ≤ sites.card) (hP : P.natDegree ≤ D)
    (hit : ∀ x ∈ sites, P.eval x = b x + s x * z) (l : Dir)
    {f g : MvPolynomial Dir F[X]} (hf : f ≠ 0)
    (hv : MvPolynomial.eval (jetPoint z P) f = 0)
    (ht : t < μ) (hj : t * t ≤ μ * j)
    (weight : ∀ d ∈ (f ^ (q + t) * g).support,
      ((f ^ (q + t) * g).coeff d).natDegree + grade countJet d * D ≤ N)
    (cutoff : N + (μ + q - 1) * (sites.card - D) < m * sites.card)
    (contact : ∀ x ∈ sites, MvPolynomial.C ((X - C x) ^ m) ∣
      freeChart (X - C x) (C (b x)) (C (s x)) (f ^ (q + t) * g)) :
    ∃ u : ℕ, μ - t ≤ (expand (jetPoint z P) f).rootMultiplicity 0 * u ∧
      X ^ u ∣ expand (jetPoint z P) ((MvPolynomial.pderiv l f) ^ (j + q) * g) := by
  rw [pow_add, mul_assoc]
  apply partial_order _ _ hf ht hj (vanishes _ _ hv)
  rw [mul_left_comm]
  simp only [pow_add, mul_assoc] at weight contact
  exact restore_at_message sites b s z P hD hP hit l hf weight cutoff contact

/-- The number of plane monomials of degree below r+u, less upper bounds
for the two spaces of multiples. All dimensions are doubled. -/
theorem plane (r u : ℕ) :
    (r + u) * (r + u + 1) = r * (r + 1) + u * (u + 1) + 2 * r * u := by ring

/-- With b=121 and a delay of twenty, restoring just three copies
fails the product estimate at order six. Four suffice at all orders. -/
theorem control :
    6 * (1 + 3 * (6 - 1)) < 121 - 20 ∧
    ∀ r c : ℕ, 1 ≤ r → 121 ≤ 20 * r + c → 101 ≤ r * (c + 4 * (r - 1)) := by
  refine ⟨by decide, fun r c hr hb => ?_⟩
  exact orders (t := 20) (b := 121) (j := 4) (by decide) hr (by decide) hb

end ProximityGap.McaPartialRestoration
