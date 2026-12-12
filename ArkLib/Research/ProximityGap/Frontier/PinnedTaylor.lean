/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Taylor coefficients and pinned evaluations

For polynomials of degree below `k`, the first `k-a` Taylor coefficients
together with the values at `a` distinct sites away from the centre determine
the polynomial linearly. Thus on a locus with the evaluations pinned,
any additional evaluation is an affine function of the shorter Taylor prefix.
The centre may lie in any extension field containing the sites.
-/

namespace ProximityGap.PinnedTaylor
open Polynomial

noncomputable section

variable {F : Type*} [Field F]

/-- Root counting after translation. The first coefficients vanish at the centre
and all remaining prescribed roots are distinct from that centre. -/
theorem eq_zero_of_pins {k : ℕ} {s : Finset F} {ξ : F} (hξ : ξ ∉ s)
    {p : F[X]} (hp : p.degree < k)
    (hc : ∀ j < k - s.card, (taylor ξ p).coeff j = 0)
    (hs : ∀ x ∈ s, p.eval x = 0) : p = 0 := by
  obtain ⟨q, hq⟩ := X_pow_dvd_iff.mpr hc
  by_contra hn
  have ht : taylor ξ p ≠ 0 := by
    intro h
    exact hn (taylor_injective ξ (h.trans (map_zero _).symm))
  have hqn : q ≠ 0 := by
    intro h
    exact ht (by rw [hq, h, mul_zero])
  have hd : (taylor ξ p).degree < k := by rw [degree_taylor]; exact hp
  rw [degree_eq_natDegree ht] at hd
  have hd' : (taylor ξ p).natDegree < k := WithBot.coe_lt_coe.mp hd
  rw [hq, natDegree_mul (pow_ne_zero _ X_ne_zero) hqn, natDegree_X_pow] at hd'
  apply hqn
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero q
    (f := fun i : s => i.val - ξ) ?_ ?_ ?_
  · intro i j hij
    apply Subtype.ext
    change i.val - ξ = j.val - ξ at hij
    simpa using congrArg (fun x => x + ξ) hij
  · intro i
    have he : (taylor ξ p).eval (i.val - ξ) = 0 := by
      rw [taylor_eval, sub_add_cancel]
      exact hs _ i.property
    rw [hq, eval_mul, eval_pow, eval_X] at he
    have hi : i.val ≠ ξ := fun e => hξ (e ▸ i.property)
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hi))
  · rw [Fintype.card_coe]
    omega

/-- The two groups of observations, as a linear map on the degree cutoff. -/
def observe (k : ℕ) (s : Finset F) (ξ : F) :
    degreeLT F k →ₗ[F] ((Fin (k - s.card) → F) × (s → F)) :=
  LinearMap.prod
    (LinearMap.pi fun i : Fin (k - s.card) =>
      ((lcoeff F i.val).comp (taylor ξ)).comp (degreeLT F k).subtype)
    (LinearMap.pi fun x : s => (leval x.val).comp (degreeLT F k).subtype)

/-- Distinct pins replace as many Taylor coordinates as there are sites. -/
theorem observe_injective (k : ℕ) {s : Finset F} {ξ : F} (hξ : ξ ∉ s) :
    Function.Injective (observe k s ξ) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  apply Subtype.ext
  refine eq_zero_of_pins hξ (mem_degreeLT.mp p.property) ?_ ?_
  · intro j hj
    exact congrArg (fun v : (Fin (k - s.card) → F) × (s → F) => v.1 ⟨j, hj⟩) hp
  · intro x hx
    exact congrArg (fun v : (Fin (k - s.card) → F) × (s → F) => v.2 ⟨x, hx⟩) hp

/-- A single linear decoder works for every polynomial and target site. -/
theorem linear_decoder (k : ℕ) {s : Finset F} {ξ : F} (hξ : ξ ∉ s) :
    ∃ D : ((Fin (k - s.card) → F) × (s → F)) →ₗ[F] degreeLT F k,
      ∀ p : degreeLT F k, D (observe k s ξ p) = p := by
  obtain ⟨D, hD⟩ := (observe k s ξ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (observe_injective k hξ))
  exact ⟨D, fun p => DFunLike.congr_fun hD p⟩

/-- A linear functional expressed in the standard coordinate functions. -/
private theorem coordinate_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → F) →ₗ[F] F) (x : ι → F) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → F) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp [mul_comm]

/-- The weights depend on the sites, centre and target, independently of the
polynomial. No assumptions on the characteristic or target are needed. -/
theorem eval_weights (k : ℕ) {s : Finset F} {ξ : F} (hξ : ξ ∉ s) (z : F) :
    ∃ a : Fin (k - s.card) → F, ∃ b : s → F,
      ∀ p : F[X], p.degree < k →
        p.eval z = (∑ i, a i * (taylor ξ p).coeff i.val) +
          ∑ x : s, b x * p.eval x.val := by
  classical
  obtain ⟨D, hD⟩ := linear_decoder k hξ
  let L := (leval z).comp ((degreeLT F k).subtype.comp D)
  let A := L.comp (LinearMap.inl F (Fin (k - s.card) → F) (s → F))
  let B := L.comp (LinearMap.inr F (Fin (k - s.card) → F) (s → F))
  refine ⟨fun i => A (Pi.single i 1), fun i => B (Pi.single i 1), ?_⟩
  intro p hp
  let q : degreeLT F k := ⟨p, mem_degreeLT.mpr hp⟩
  let u : Fin (k - s.card) → F := fun i => (taylor ξ p).coeff i.val
  let v : s → F := fun x => p.eval x.val
  have h : L (u, v) = p.eval z := by
    change (D (observe k s ξ q)).val.eval z = p.eval z
    rw [hD]
  calc
    p.eval z = L (u, v) := h.symm
    _ = L ((u, 0)+(0, v)) := by simp
    _ = A u + B v := map_add L _ _
    _ = _ := by rw [coordinate_expansion A u, coordinate_expansion B v]

/-- Once the evaluations on `s` are fixed, their contribution is a constant. -/
theorem eval_affine (k : ℕ) {s : Finset F} {ξ : F} (hξ : ξ ∉ s) (z : F) (y : s → F) :
    ∃ a : Fin (k - s.card) → F, ∃ c : F, ∀ p : F[X], p.degree < k →
      (∀ x : s, p.eval x.val = y x) →
      p.eval z = (∑ i, a i * (taylor ξ p).coeff i.val) + c := by
  obtain ⟨a, b, h⟩ := eval_weights k hξ z
  refine ⟨a, ∑ x, b x * y x, ?_⟩
  intro p hp hy
  rw [h p hp]
  simp_rw [hy]

end

/-- The shorter Taylor prefix pays for the incidence ratio after removing
pinned sites. This is the comparison with denominators cleared. -/
theorem shortened_incidence {a k A n : ℕ} (hak : a ≤ k) (hkA : k ≤ A) (hAn : A ≤ n) :
    (k - a) * (n - a) * A ≤ k * n * (A - a) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hak
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkA
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAn
  simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
  calc
    _ ≤ _ + a * (b * (a + (b + c)) + (a + (b + (c + d))) * c) := Nat.le_add_right _ _
    _ = _ := by ring

end ProximityGap.PinnedTaylor

#print axioms ProximityGap.PinnedTaylor.eq_zero_of_pins
#print axioms ProximityGap.PinnedTaylor.linear_decoder
#print axioms ProximityGap.PinnedTaylor.eval_weights
#print axioms ProximityGap.PinnedTaylor.eval_affine
#print axioms ProximityGap.PinnedTaylor.shortened_incidence
