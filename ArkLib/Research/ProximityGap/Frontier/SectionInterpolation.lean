/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SectionJets
import ArkLib.Research.ProximityGap.Frontier.SectionFraction

/-! # From local parameters on the fraction graph to the base Hilbert function -/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert
open Module
variable {K A T : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Local interpolation using the single-fraction graph even saves
a factor 4/3 over the common threefold charge of SectionPopulation. -/
theorem fractionInterpolation [Fintype T] [DecidableEq T]
    (F : ℕ → Submodule K A) (t S : A) (hm : Monotone F)
    (hf : ∀ n, FiniteDimensional K (F n)) (hs : Function.Injective (fun a : A => S*a))
    (den : ∀ n a, a ∈ F n → S*a ∈ F (n+1))
    (num : ∀ n a, a ∈ F n → (t*S)*a ∈ F (n+2))
    (x y z : A) (d L : ℕ)
    (hx : ∀ n f, f ∈ graph F t n → x*f ∈ graph F t (d+n))
    (hy : ∀ n f, f ∈ graph F t n → y*f ∈ graph F t (d+n))
    (hz : ∀ n f, f ∈ graph F t n → z*f ∈ graph F t (d+n))
    (J : T → LocalChart K x y z) (sep : T → A) (hsep : ∀ i, sep i ∈ graph F t L)
    (delta : ∀ i j, (J i).read 0 0 0 (sep j) = if i = j then 1 else 0) (r : ℕ) :
    Fintype.card T * r^3 ≤ 12 * finrank K (F (d*r+(L+1))) := by
  have h := jetLower _ (graph_finite F t hf) (graph_mono F t hm)
    x y z d L hx hy hz J sep hsep delta r
  have hi := fractionBound F t S hf hs den num (d*r+L)
  have hg := graph_finite F t hf (d*r+L+1)
  have hv := hf (d*r+L+1)
  have inc := Submodule.finrank_mono (graph_mono F t hm (show d*r+L ≤ d*r+L+1 by omega))
  have inc' := Submodule.finrank_mono (hm (show d*r+L ≤ d*r+L+1 by omega))
  rw [← Nat.add_assoc]
  omega

#print axioms fractionInterpolation
end ProximityGap.SectionHilbert
