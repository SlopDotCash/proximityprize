/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineComponentLoss

/-! # Excluding large actual section families from a small parent loss

The cofactor avoiding-section theorem supplies an upper loss, while the full
nonlinear discriminant supplies a lower loss. Their comparison excludes actual
large component families in low-loss sectors; no loss bound on the factor is
assumed. This is separate from the new numerical quarter-rate certificate.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineLossExclusion
open Polynomial Finset SecondPrimeCoordinateWeight ReceivedLineHeightDiscount
open ReceivedLineComponentLoss
variable {K F I : Type} [Field K] [Field F] [Fintype I] [DecidableEq K]

/-- Every sufficiently large nonlinear section family spends a minimum amount
of the actual parent loss, proportional to its actual value degree. -/
theorem large_family_charge
    (φ : F →+* K) (Q f : K[X][X][X])
    (hQ : Q ≠ 0) (hi : Irreducible f) (hb : 2 ≤ f.natDegree) (hdvd : f ∣ Q)
    (hchar : (f.natDegree : K) ≠ 0)
    {m s : ℕ} (hf : WeightedSylvesterDegree.TotalDegreeLe f m)
    (hQt : WeightedSylvesterDegree.TotalDegreeLe Q s)
    (G : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + Q.natDegree * m < G.card)
    (dom : I ↪ K) (u v : I → K) (d e W R : ℕ)
    (hq : ∀ z ∈ G, (q z).natDegree ≤ d)
    (herr : ∀ z ∈ G, (Finset.univ.filter fun x =>
      (q z).eval (dom x) ≠ u x + φ z * v x).card ≤ e)
    (hw : weight d Q ≤ W) (hr : R ≤ ∑ x, receivedOrder Q (dom x) (u x) (v x))
    (hn : Fintype.card I ≤ 2 * e + d) :
    f.natDegree * (2 * e + d - Fintype.card I) ≤ 2 * (W + e * Q.natDegree - R) := by
  have hu := ReceivedLineCofactorSelection.factor_order φ Q f hQ hi (by omega) hdvd
    hf hQt G q hroot hlarge dom u v d e W R hq herr hw hr
  have hupper : weight d f + e * f.natDegree ≤
      (∑ x, receivedOrder f (dom x) (u x) (v x)) + (W + e * Q.natDegree - R) := by omega
  have hupperZ : (weight d f : ℤ) + e * f.natDegree ≤
      (∑ x, (receivedOrder f (dom x) (u x) (v x) : ℤ))+
      ((W + e * Q.natDegree - R : ℕ) : ℤ) := by exact_mod_cast hupper
  have hl := loss_degree_lower f d e hi hb hchar dom u v
  unfold ReceivedLineSharedLoss.loss at hl
  have hcast : ((f.natDegree * (2 * e + d - Fintype.card I) : ℕ) : ℤ) =
      (f.natDegree : ℤ) * (2 * (e : ℤ) + d - Fintype.card I) := by
    rw [Nat.cast_mul, Nat.cast_sub hn]
    push_cast
    rfl
  rw [← hcast] at hl
  have hh : ((f.natDegree * (2 * e + d - Fintype.card I) : ℕ) : ℤ) ≤
      2 * ((W + e * Q.natDegree - R : ℕ) : ℤ) := by omega
  exact_mod_cast hh

/-- A deficient loss budget forces the actual assigned label count below the
proved resultant cutoff. No negative-parent or low-degree sector is omitted. -/
theorem family_le_of_loss_deficit
    (φ : F →+* K) (Q f : K[X][X][X])
    (hQ : Q ≠ 0) (hi : Irreducible f) (hb : 2 ≤ f.natDegree) (hdvd : f ∣ Q)
    (hchar : (f.natDegree : K) ≠ 0)
    {m s : ℕ} (hf : WeightedSylvesterDegree.TotalDegreeLe f m)
    (hQt : WeightedSylvesterDegree.TotalDegreeLe Q s)
    (G : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (dom : I ↪ K) (u v : I → K) (d e W R : ℕ)
    (hq : ∀ z ∈ G, (q z).natDegree ≤ d)
    (herr : ∀ z ∈ G, (Finset.univ.filter fun x =>
      (q z).eval (dom x) ≠ u x + φ z * v x).card ≤ e)
    (hw : weight d Q ≤ W) (hr : R ≤ ∑ x, receivedOrder Q (dom x) (u x) (v x))
    (hn : Fintype.card I ≤ 2 * e + d)
    (hdeficit : 2 * (W + e * Q.natDegree - R) < f.natDegree * (2 * e + d - Fintype.card I)) :
    G.card ≤ f.natDegree * s + Q.natDegree * m := by
  by_contra hh
  have hlarge : f.natDegree * s + Q.natDegree * m < G.card := by omega
  have h := large_family_charge φ Q f hQ hi hb hdvd hchar hf hQt G q hroot hlarge
    dom u v d e W R hq herr hw hr hn
  omega

#print axioms large_family_charge
#print axioms family_le_of_loss_deficit
end ArkLib.ProximityGap.Frontier.ReceivedLineLossExclusion
