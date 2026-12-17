/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineCompatibilityReserve
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineComponentLoss

/-! # Joint weight and loss after repeated-factor extraction

Compatibility pays for the full cofactor. Nonlinear repeated copies pay by the
full discriminant bound. This gives a single-factor budget without assuming a
squarefree parent, and a two-branch form usable by existing section prices.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineCompatibilityBudget
open Polynomial Finset SecondPrimeCoordinateWeight ReceivedLineSharedLoss
open ReceivedLineCofactorSelection ReceivedLineCompatibilityReserve
open ReceivedLineComponentLoss ReceivedLineHeightDiscount WeightedSylvesterDegree
variable {K F I : Type} [Field K] [Field F] [Fintype I]

open Classical in
/-- The discriminant pays compatibility's charge for repeated nonlinear copies. -/
theorem nonlinear_charge (f : K[X][X][X]) (hi : Irreducible f) (hb : 2 ≤ f.natDegree)
    (hchar : (f.natDegree : K) ≠ 0) (dom : I ↪ K) (u v : I → K) (d e : ℕ)
    (hrange : 2 * Fintype.card I ≤ 3 * (e + d)) :
    (f.natDegree : ℤ) * ((Fintype.card I : ℤ) - e - d) ≤
      weight d f + 2 * loss d e f dom u v := by
  have hl := loss_degree_lower f d e hi hb hchar dom u v
  have hw : f.natDegree * d ≤ weight d f :=
    (Nat.le_add_left _ _).trans (coeff_weight_le d f
      (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hi.ne_zero))))
  have hw' : (f.natDegree : ℤ) * d ≤ weight d f := by exact_mod_cast hw
  have hr : 2 * (Fintype.card I : ℤ) ≤ 3 * ((e : ℤ) + d) := by exact_mod_cast hrange
  have hm := mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg f.natDegree)
  nlinarith only [hl,hw',hm]

open Classical in
/-- The coarse resultant cutoff already used in production suffices for the
full repeated-cofactor compatibility charge. -/
theorem factor_charge (φ : F →+* K) (Q f : K[X][X][X])
    (hQ : Q ≠ 0) (hi : Irreducible f) (hb : 2 ≤ f.natDegree) (hd : f ∣ Q)
    (hchar : (f.natDegree : K) ≠ 0) (m s : ℕ)
    (ht : TotalDegreeLe f m) (hQt : TotalDegreeLe Q s)
    (G : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + Q.natDegree * m < G.card)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ)
    (hq : ∀ z ∈ G, (q z).natDegree ≤ d)
    (herr : ∀ z ∈ G, (univ.filter fun i => (q z).eval (dom i) ≠ u i + φ z * v i).card ≤ e)
    (hrange : 2 * Fintype.card I ≤ 3 * (e + d)) :
    (weight d f : ℤ) + 2 * loss d e f dom u v+
      (Q.natDegree - f.natDegree : ℕ) * ((Fintype.card I : ℤ) - e - d) ≤
      weight d Q + 2 * loss d e Q dom u v := by
  obtain ⟨a,H,ha,hfac,hH,hnd⟩ := maximal_power Q f hQ hi hd
  have hHdiv : H ∣ Q := hfac ▸ dvd_mul_left H (f ^ a)
  have hHt := totalDegreeLe_of_dvd Q H hQ hHdiv hQt
  have hdeg : Q.natDegree = a * f.natDegree + H.natDegree := by
    rw [hfac,natDegree_mul (pow_ne_zero _ hi.ne_zero) hH,natDegree_pow]
  have hlarge' : f.natDegree * s + H.natDegree * m - f.natDegree * H.natDegree + m < G.card := by
    have ha1 : 1 ≤ a := ha
    have hab := Nat.mul_le_mul_right f.natDegree ha1
    have hm := Nat.mul_le_mul_right m (show H.natDegree + 1 ≤ Q.natDegree by omega)
    nlinarith only [hlarge, hm,
      Nat.sub_le (f.natDegree * s + H.natDegree * m) (f.natDegree * H.natDegree)]
  have hc := large_family_reserve φ f H hi hb hnd m s ht hHt G q hroot hlarge'
    dom u v d e hq herr
  have hf := nonlinear_charge f hi hb hchar dom u v d e hrange
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hm := mul_le_mul_of_nonneg_left hf (show (0 : ℤ) ≤ (a : ℤ) - 1 by omega)
  rw [hfac, weight_mul d _ _ (pow_ne_zero _ hi.ne_zero) hH, weight_pow f hi.ne_zero,
    loss_mul d e _ _ (pow_ne_zero _ hi.ne_zero) hH, loss_pow d e a f hi.ne_zero]
  have hbQ : f.natDegree ≤ Q.natDegree := natDegree_le_of_dvd hd hQ
  have hsub : ((Q.natDegree - f.natDegree : ℕ) : ℤ) =
      ((a : ℤ) - 1) * f.natDegree + H.natDegree := by
    rw [Nat.cast_sub hbQ,hdeg]
    push_cast
    ring
  rw [← hfac, hsub]
  push_cast
  nlinarith only [hc,hm]

open Classical in
/-- Numeric parent caps bound the factor's combined weight and signed loss. -/
theorem factor_charge_cap (φ : F →+* K) (Q f : K[X][X][X])
    (hQ : Q ≠ 0) (hi : Irreducible f) (hb : 2 ≤ f.natDegree) (hd : f ∣ Q)
    (hchar : (f.natDegree : K) ≠ 0) (m s : ℕ)
    (ht : TotalDegreeLe f m) (hQt : TotalDegreeLe Q s)
    (G : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + Q.natDegree * m < G.card)
    (dom : I ↪ K) (u v : I → K) (d e W R : ℕ)
    (hq : ∀ z ∈ G, (q z).natDegree ≤ d)
    (herr : ∀ z ∈ G, (univ.filter fun i => (q z).eval (dom i) ≠ u i + φ z * v i).card ≤ e)
    (hrange : 2 * Fintype.card I ≤ 3 * (e + d)) (hW : weight d Q ≤ W)
    (hR : R ≤ ∑ i, receivedOrder Q (dom i) (u i) (v i)) :
    (weight d f : ℤ) + 2 * loss d e f dom u v+
      (Q.natDegree - f.natDegree : ℕ) * ((Fintype.card I : ℤ) - e - d) ≤
      W + 2 * (W + e * Q.natDegree - R : ℕ) := by
  have hh := factor_charge φ Q f hQ hi hb hd hchar m s ht hQt G q hroot hlarge
    dom u v d e hq herr hrange
  have hl : loss d e Q dom u v ≤ (W + e * Q.natDegree - R : ℕ) := by
    unfold loss
    have hw' : (weight d Q : ℤ) ≤ W := by exact_mod_cast hW
    have hr' : (R : ℤ) ≤ ∑ i, (receivedOrder Q (dom i) (u i) (v i) : ℤ) := by exact_mod_cast hR
    have hn : (W : ℤ) + e * Q.natDegree - R ≤ (W + e * Q.natDegree - R : ℕ) := by omega
    linarith
  have hw' : (weight d Q : ℤ) ≤ W := by exact_mod_cast hW
  linarith

open Classical in
/-- A weight split converts the correlated budget to the old contact interface.
All subtractions are natural, so negative budgets are safely included. -/
theorem split_contact (n d t e W l b R w c k : ℕ) (δ : ℤ)
    (hte : t + e = n) (_hdt : d ≤ t) (_hb : b ≤ l)
    (hc : c = W - (l - b) * d - k) (hh : c < w)
    (hcharge : (w : ℤ) + 2 * δ + (l - b : ℕ) * ((n : ℤ) - e - d) ≤ W + 2 * (W + e * l - R : ℕ))
    (hW : (l - b) * d + k ≤ W) (htd : 2 * d ≤ t) (hk : k ≤ (l - b) * (t - 2 * d)) :
    δ ≤ ((W + e * l - R) - (((l - b) * (t - 2 * d) - k) / 2) : ℕ) := by
  have he : (w : ℤ) ≥ (W : ℤ) - (l - b : ℕ) * d - k + 1 := by
    have hc' : c + (l - b) * d + k = W := by omega
    have hh' : (W : ℤ) + 1 ≤ (w : ℤ) + (l - b : ℕ) * d + k := by
      exact_mod_cast (show W + 1 ≤ w + (l - b) * d + k by omega)
    linarith
  have ht' : ((t - 2 * d : ℕ) : ℤ) = (t : ℤ) - 2 * d := by
    rw [Nat.cast_sub htd]; push_cast; rfl
  have hdiv := Nat.div_mul_le_self ((l - b) * (t - 2 * d) - k) 2
  have hround : (2 : ℤ) * (((l - b) * (t - 2 * d) - k) / 2 : ℕ) ≤
      (l - b : ℕ) * ((t : ℤ) - 2 * d) - k := by
    have hc := (show (2 : ℤ) * (((l - b) * (t - 2 * d) - k) / 2 : ℕ) ≤
        (((l - b) * (t - 2 * d) - k : ℕ) : ℤ) by
          exact_mod_cast (show 2 * (((l - b) * (t - 2 * d) - k) / 2) ≤
            (l - b) * (t - 2 * d) - k by omega))
    rw [Nat.cast_sub hk, Nat.cast_mul, ht'] at hc
    exact hc
  have hnt : (n : ℤ) - e - d = (t : ℤ) - d := by omega
  rw [hnt] at hcharge
  have hδ : δ ≤ ((W + e * l - R : ℕ) : ℤ) - (((l - b) * (t - 2 * d) - k) / 2 : ℕ) := by nlinarith
  omega

#print axioms nonlinear_charge
#print axioms factor_charge
#print axioms factor_charge_cap
#print axioms split_contact
end ArkLib.ProximityGap.Frontier.ReceivedLineCompatibilityBudget
