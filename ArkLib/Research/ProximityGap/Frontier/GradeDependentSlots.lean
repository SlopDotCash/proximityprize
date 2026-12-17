/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradeDependentCertificate
import ArkLib.Research.ProximityGap.Frontier.PositiveJetSlots

/-! # Exact source counts for nested grade supports

The first-jet cap may depend on both total degree and top-jet exponent.
Shrinking caps with total degree retains precisely the support inclusion
needed by `GradeDependentRank`, while preserving the existing recovery caps.
The location-slot calculation extends `PositiveJetSlots.source_slots`.
-/
set_option autoImplicit false
namespace ProximityGap.GradeDependentSlots
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderBlockCounts PositiveJetSlots
open private makeExponent total_eq deriv_eq
  from ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
open private valid from ArkLib.Research.ProximityGap.Frontier.PositiveJetSlots
noncomputable section
/-- Selected monomials, with the exact location-degree budget. -/
abbrev Slots (D L e : ℕ) (f : ℕ → ℕ → ℕ) (C : ℕ → ℕ) :=
  Σ b : Fin (e + 1), Σ t : Fin (C b.val + 1),
    Σ a : Fin (width (f t.val) t.val b.val), Fin (L + a.val + 2 * b.val - D * t.val)
private theorem constraints {D L e : ℕ} {f : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (s : Slots D L e f C) :
    s.1.val ≤ s.2.1.val ∧ s.2.2.1.val + s.1.val ≤ s.2.1.val ∧
      s.2.2.1.val ≤ f s.2.1.val s.1.val := valid s.2.2.1.isLt

private def exponent {D L e : ℕ} {f : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (s : Slots D L e f C) :=
  makeExponent s.2.2.2.val (s.2.1.val - s.2.2.1.val - s.1.val) s.2.2.1.val s.1.val
private theorem total {D L e : ℕ} {f : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (s : Slots D L e f C) :
    totalJetDegree (exponent s) = s.2.1.val := by
  rw [total_eq]
  change s.2.1.val - s.2.2.1.val - s.1.val + s.2.2.1.val + s.1.val = s.2.1.val
  have := (constraints s).2.1
  omega
private def column {D L W e : ℕ} {f : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hD : 0 < D)
    (hshape : ∀ t b, b ≤ e → f t b + 2 * b ≤ W) (s : Slots D L e f C) :
    ↥(partitionSupportExponents D 2 W ((L + W:ℕ):ℝ) hD) :=
  ⟨exponent s, by
    rw [mem_partitionSupportExponents]
    have hb : s.1.val ≤ e := Nat.le_of_lt_succ s.1.isLt
    have ha : s.2.2.1.val + 2 * s.1.val ≤ W := by
      have := (constraints s).2.2
      have := hshape s.2.1.val s.1.val hb
      omega
    refine ⟨?_,?_⟩
    · rw [deriv_eq]
      exact ha
    · rw [total]
      change ((s.2.2.2.val + D * s.2.1.val:ℕ):ℝ) < (L + W:ℕ)
      have hx := s.2.2.2.isLt
      exact_mod_cast (show s.2.2.2.val + D * s.2.1.val < L + W by omega)
    ⟩

private theorem column_injective {D L W e : ℕ} {f : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hD : 0 < D)
    (hshape : ∀ t b, b ≤ e → f t b + 2 * b ≤ W) :
    Function.Injective (column (L := L) (e := e) (f := f) (C := C) hD hshape) := by
  rintro ⟨⟨b, hb⟩,⟨t, ht⟩,⟨a, ha⟩,⟨x, hx⟩⟩ ⟨⟨b',hb'⟩,⟨t',ht'⟩,⟨a',ha'⟩,⟨x',hx'⟩⟩ he
  have ex := congrArg (fun c => c.val none) he
  have ea := congrArg (fun c => c.val (some 1)) he
  have eb := congrArg (fun c => c.val (some 2)) he
  have et := congrArg (fun c => totalJetDegree c.val) he
  change x = x' at ex
  change a = a' at ea
  change b = b' at eb
  simp only [column, total] at et
  subst b' a' t' x'
  rfl
private theorem weight {D L e : ℕ} {f : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hD : 2 ≤ D) (s : Slots D L e f C) :
    Finsupp.weight (differentialWeight D) (exponent s) < L := by
  have hq := (constraints s).2.1
  have hx := s.2.2.2.isLt
  have he : Finsupp.weight (differentialWeight D) (exponent s) =
      s.2.2.2.val + (s.2.1.val - s.2.2.1.val - s.1.val) * D +
        s.2.2.1.val * (D - 1) + s.1.val * (D - 2) := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_succ,
      exponent, makeExponent, differentialWeight, Nat.mul_comm, Nat.add_assoc]
  rw [he]
  have h0 : s.2.1.val - s.2.2.1.val - s.1.val + s.2.2.1.val + s.1.val = s.2.1.val := by omega
  have h1 : D - 1 + 1 = D := by omega
  have h2 : D - 2 + 2 = D := by omega
  have hx' : s.2.2.2.val + D * s.2.1.val < L + s.2.2.1.val + 2 * s.1.val := by omega
  nlinarith
/-- Exact scalar source dimension, after summing the location and first-jet indices. -/
def budget (D L e H : ℕ) (f : ℕ → ℕ → ℕ) (C : ℕ → ℕ) : ℕ :=
  ∑ b ∈ range (e + 1), ∑ t ∈ range (C b + 1),
    let q := width (f t) t b
    (q * (L - D * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t)
/-- Closed scalar count; the ceiling condition makes natural subtraction exact. -/
theorem source_slots {D L e H : ℕ} {f : ℕ → ℕ → ℕ} {C : ℕ → ℕ}
    (hcap : ∀ b ≤ e, D * C b ≤ L) :
    (∑ s : Slots D L e f C, (H + 1 - totalJetDegree (exponent s))) = budget D L e H f C := by
  classical
  simp only [total]
  rw [Fintype.sum_sigma]
  unfold budget
  rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ t ∈ range (C b + 1),
    (width (f t) t b * (L - D * t + 2 * b) +
      width (f t) t b * (width (f t) t b - 1) / 2) * (H + 1 - t)) (e + 1)]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun t =>
    (width (f t) t b.val * (L - D * t + 2 * b.val) +
      width (f t) t b.val * (width (f t) t b.val - 1) / 2) * (H + 1 - t)) (C b.val + 1)]
  refine sum_congr rfl fun t _ => ?_
  have hd : D * t.val ≤ L := (Nat.mul_le_mul_left D (by omega : t.val ≤ C b.val)).trans
    (hcap b.val (by omega))
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hw (a : Fin (width (f t.val) t.val b.val)) :
      L + a.val + 2 * b.val - D * t.val = (L - D * t.val + 2 * b.val) + a.val := by omega
  simp only [hw]
  rw [← sum_mul, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => a), sum_range_id]
/-- Exact-location interpolation with a separate total-degree cap in each top class. -/
theorem certificate_with_height {F : Type} [Field F] {D W e m n A k ν H : ℕ}
    (f : ℕ → ℕ → ℕ) (C : ℕ → ℕ)
    (cut : ℕ → ℕ → ℕ × ℕ) (parent : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ))
    (hD : 2 ≤ D) (hkD : k ≤ D + 1) (hshape : ∀ t b, b ≤ e → f t b + 2 * b ≤ W)
    (hnested : ∀ b, Antitone (fun t => f t b)) (hmono : Antitone C)
    (hν : C 0 ≤ ν) (hcap : ∀ b ≤ e, D * C b ≤ m * A)
    (dom : Fin n ↪ F) (w : Fin n → F[X]) (hw : ∀ i, (w i).natDegree ≤ 1)
    (hbudget : 0 < m * A)
    (hs : n * GradeDependentCertificate.rowSlots m W e f ν H cut parent <
      budget D (m * A) e H f C) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 ν 2 H dom w,
      jetDegree cert.Q (Fin.last 2) ≤ e ∧ ClassCapMixedChain.Stays cert.Q C 0 ∧
      ∀ u ∈ cert.Q.support, (cert.Q.coeff u).natDegree + totalJetDegree u ≤ H := by
  classical
  let J : Slots D (m * A) e f C ↪
      ↥(partitionSupportExponents D 2 W ((m * A + W : ℕ) : ℝ) (by omega)) :=
    ⟨column (by omega) hshape, column_injective (by omega) hshape⟩
  have ht (s : Slots D (m * A) e f C) : totalJetDegree (J s).val ≤ ν := by
    rw [show totalJetDegree (J s).val = s.2.1.val from total s]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans ((hmono (Nat.zero_le _)).trans hν)
  obtain ⟨cert, hsup, hheight⟩ := GradeDependentCertificate.certificate_with_height (H := H)
    e f cut parent (by omega) hkD dom w hw
    J ht (fun s t hts => by
      change (s.2.2.1.val, s.1.val) ∈ positiveSet e (f t)
      apply mem_positiveSet.mpr
      refine ⟨by omega, ?_⟩
      have hc := (constraints s).2.2
      have hh : t ≤ s.2.1.val := by
        change t ≤ totalJetDegree (exponent s) at hts
        rwa [total] at hts
      exact hc.trans (hnested s.1.val hh)) (fun s => weight hD s) hbudget (by
      change n * GradeDependentCertificate.rowSlots m W e f ν H cut parent <
        ∑ s : Slots D (m * A) e f C, (H + 1 - totalJetDegree (exponent s))
      rwa [source_slots hcap])
  refine ⟨cert, ?_, ?_, hheight⟩
  · rw [jetDegree, MvPolynomial.degreeOf_le_iff]
    intro u hu
    obtain ⟨s, rfl⟩ := hsup u hu
    change s.1.val ≤ e
    omega
  · intro u hu i hi
    obtain ⟨s, rfl⟩ := hsup u hu
    change i ≤ s.1.val + 0 at hi
    rw [show totalJetDegree (J s).val = s.2.1.val from total s, Nat.add_zero]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans (hmono (by omega))

#print axioms source_slots
#print axioms certificate_with_height
end
end ProximityGap.GradeDependentSlots
