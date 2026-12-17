/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaFreeChart
import ArkLib.Research.ProximityGap.Frontier.McaTaylorWeight
import ArkLib.Research.ProximityGap.Frontier.PrimeHDSymbolicEulerRank

/-! # Simultaneous variation of an actual polynomial message and scalar

The divided jet at a marked agreement lifts to the free chart. The
uniform weight bound and contact hypotheses concern the original
auxiliary before any divisions. -/

set_option autoImplicit false

namespace ProximityGap.McaTriangularLayer

open Polynomial
open McaTaylorRestoration (expand)
open ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank (taylor_remainder_dvd_general)

noncomputable section
variable {F : Type*} [Field F]

/-- The point of the five-dimensional affine space for label z and message P. -/
def jetPoint (z : F) (P : F[X]) (i : Dir) : F[X] :=
  if i.val = 0 then C z else hasseDeriv (i.val - 1) P

theorem jet_degree (z : F) {P : F[X]} {D : ℕ} (h : P.natDegree ≤ D) (i : Dir) :
    (jetPoint z P i).natDegree ≤ countJet i * D := by
  by_cases hi : i.val = 0
  · simp [jetPoint, countJet, hi]
  · simp only [jetPoint, countJet, hi, ↓reduceIte, one_mul]
    exact (natDegree_hasseDeriv_le P _).trans ((Nat.sub_le _ _).trans h)

theorem jet_backward {P : F[X]} {x z b s : F} (h : P.eval x = b + s * z) :
    ∃ e : F[X], jetPoint z P 1 =
      backward (X - C x) (C b) (C s) (jetPoint z P 0)
        (jetPoint z P 2) (jetPoint z P 3) (jetPoint z P 4) e := by
  obtain ⟨e, he⟩ := taylor_remainder_dvd_general 3 P x _ h
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 by rfl,
    Nat.reduceAdd, map_add, map_mul] at he
  refine ⟨-e, ?_⟩
  change hasseDeriv 0 P = backward (X - C x) (C b) (C s) (C z)
    (hasseDeriv 1 P) (hasseDeriv 2 P) (hasseDeriv 3 P) (-e)
  rw [hasseDeriv_zero']
  unfold backward
  linear_combination he

theorem marked_layer {P : F[X]} {x z b s : F} (hit : P.eval x = b + s * z)
    {Q : MvPolynomial Dir F[X]} {m : ℕ}
    (chart : MvPolynomial.C ((X - C x) ^ m) ∣ freeChart (X - C x) (C b) (C s) Q)
    (r : ℕ) :
    MvPolynomial.C ((X - C x) ^ m) ∣
      change (X - C x) (C s) ((expand (jetPoint z P) Q).coeff r) := by
  obtain ⟨e, he⟩ := jet_backward hit
  exact layer_contact he chart r

/-- An auxiliary of weight ≤ N, divisible by the ith power of f,
gives a restored section of full Taylor order μ at an actual message
with the marked hits. The substituted jet partial may be any one of
the five partials. In particular it may be the last jet partial. -/
theorem restore_at_message (sites : Finset F) (b s : F → F) (z : F) (P : F[X])
    {D N m μ i : ℕ} (hD : D ≤ sites.card) (hP : P.natDegree ≤ D)
    (hit : ∀ x ∈ sites, P.eval x = b x + s x * z)
    (j : Dir) {f g : MvPolynomial Dir F[X]} (hf : f ≠ 0)
    (weight : ∀ d ∈ (f ^ i * g).support,
      ((f ^ i * g).coeff d).natDegree + grade countJet d * D ≤ N)
    (cutoff : N + (μ + i - 1) * (sites.card - D) < m * sites.card)
    (contact : ∀ x ∈ sites, MvPolynomial.C ((X - C x) ^ m) ∣
      freeChart (X - C x) (C (b x)) (C (s x)) (f ^ i * g)) :
    X ^ μ ∣ expand (jetPoint z P) ((MvPolynomial.pderiv j f) ^ i * g) := by
  refine restore_on_chart sites (jetPoint z P) (fun x => C (s x)) j hf i μ D m hD ?_ ?_
  · intro r _ d hd
    obtain ⟨hr, hw⟩ := weight_bound _ _ D N (jet_degree z hP) weight r d hd
    exact ⟨hr, lt_of_le_of_lt (Nat.add_le_add_right hw _) cutoff⟩
  · intro r _ x hx
    exact marked_layer (hit x hx) (contact x hx) r

/-- Taking no factors out gives full five-variable order directly. -/
theorem order_at_message (sites : Finset F) (b s : F → F) (z : F) (P : F[X])
    {D N m μ : ℕ} (hD : D ≤ sites.card) (hP : P.natDegree ≤ D)
    (hit : ∀ x ∈ sites, P.eval x = b x + s x * z)
    {Q : MvPolynomial Dir F[X]} (weight : ∀ d ∈ Q.support,
      (Q.coeff d).natDegree + grade countJet d * D ≤ N)
    (cutoff : N + (μ - 1) * (sites.card - D) < m * sites.card)
    (contact : ∀ x ∈ sites, MvPolynomial.C ((X - C x) ^ m) ∣
      freeChart (X - C x) (C (b x)) (C (s x)) Q) :
    X ^ μ ∣ expand (jetPoint z P) Q := by
  simpa using restore_at_message sites b s z P (i := 0) (μ := μ) (N := N) (m := m)
    hD hP hit 4 (f := 1) (g := Q) one_ne_zero (by simpa using weight) cutoff
    (by simpa using contact)

end
end ProximityGap.McaTriangularLayer
