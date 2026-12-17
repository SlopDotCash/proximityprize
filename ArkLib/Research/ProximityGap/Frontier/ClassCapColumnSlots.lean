/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedColumnCertificate
import ArkLib.Research.ProximityGap.Frontier.ClassCapMixedChain
/-! # Class-dependent source caps with exact location degrees
For `X ^ x Y₀ ^ (t - a - b) Y₁ ^ a Y₂ ^ b`, specialization weight is
`x + D * t - a - 2 * b`. Count the extra `a + 2 * b` location slots exactly.
The total - degree ceiling may depend on the top exponent `b`.
-/
set_option autoImplicit false
namespace ProximityGap.ClassCapColumnSlots
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderBlockCounts
open private makeExponent total_eq deriv_eq
  from ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
noncomputable section
/-- Number of allowed first-jet exponents in a fixed `(t,b)` class. -/
def width (W t b : ℕ) := if b ≤ t then min (t - b) (W - 2 * b) + 1 else 0
private theorem valid {W t b a : ℕ} (ha : a < width W t b) :
    b ≤ t ∧ a + b ≤ t ∧ a + 2 * b ≤ W ∨ W < 2 * b := by
  unfold width at ha
  split at ha
  · by_cases hb : 2 * b ≤ W
    · left; constructor
      · assumption
      · have := Nat.le_min.mp (Nat.le_of_lt_succ ha)
        omega
    · right; omega
  · omega
/-- Selected monomials, with the exact location-degree budget. -/
abbrev Slots (D L W : ℕ) (C : ℕ → ℕ) :=
  Σ b : Fin (W / 2 + 1), Σ t : Fin (C b.val + 1),
    Σ a : Fin (width W t.val b.val), Fin (L + a.val + 2 * b.val - D * t.val)
private theorem constraints {D L W : ℕ} {C : ℕ → ℕ} (s : Slots D L W C) :
    s.1.val ≤ s.2.1.val ∧ s.2.2.1.val + s.1.val ≤ s.2.1.val ∧
      s.2.2.1.val + 2 * s.1.val ≤ W := by
  have hb := s.1.isLt
  have hh := valid s.2.2.1.isLt
  have : 2 * s.1.val ≤ W := by omega
  exact hh.resolve_right (by omega)
private def exponent {D L W : ℕ} {C : ℕ → ℕ} (s : Slots D L W C) :=
  makeExponent s.2.2.2.val (s.2.1.val - s.2.2.1.val - s.1.val) s.2.2.1.val s.1.val
private theorem total {D L W : ℕ} {C : ℕ → ℕ} (s : Slots D L W C) :
    totalJetDegree (exponent s) = s.2.1.val := by
  rw [total_eq]
  change s.2.1.val - s.2.2.1.val - s.1.val + s.2.2.1.val + s.1.val = s.2.1.val
  have := (constraints s).2.1
  omega
private def column {D L W : ℕ} {C : ℕ → ℕ} (hD : 0 < D) (s : Slots D L W C) :
    ↥(partitionSupportExponents D 2 W ((L + W:ℕ):ℝ) hD) :=
  ⟨exponent s, by
    rw [mem_partitionSupportExponents]
    refine ⟨?_,?_⟩
    · rw [deriv_eq]
      exact (constraints s).2.2
    · rw [total]
      change ((s.2.2.2.val + D * s.2.1.val:ℕ):ℝ) < (L + W:ℕ)
      have hx := s.2.2.2.isLt
      have ha := (constraints s).2.2
      exact_mod_cast (show s.2.2.2.val + D * s.2.1.val < L + W by omega)⟩
private theorem column_injective {D L W : ℕ} {C : ℕ → ℕ} (hD : 0 < D) :
    Function.Injective (column (L := L) (W := W) (C := C) hD) := by
  rintro ⟨⟨b, hb⟩,⟨t, ht⟩,⟨a, ha⟩,⟨x, hx⟩⟩ ⟨⟨b',hb'⟩,⟨t',ht'⟩,⟨a',ha'⟩,⟨x',hx'⟩⟩ he
  have ex := congrArg (fun c => c.val none) he
  have ea := congrArg (fun c => c.val (some 1)) he
  have eb := congrArg (fun c => c.val (some 2)) he
  have et := congrArg (fun c => totalJetDegree c.val) he
  change x=x' at ex
  change a=a' at ea
  change b=b' at eb
  simp only [column, total] at et
  subst b' a' t' x'
  rfl
private theorem weight {D L W : ℕ} {C : ℕ → ℕ} (hD : 2 ≤ D) (s : Slots D L W C) :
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
def budget (D L W H : ℕ) (C : ℕ → ℕ) : ℕ :=
  ∑ b ∈ range (W / 2 + 1), ∑ t ∈ range (C b + 1),
    let q := width W t b
    (q * (L - D * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t)
/-- Closed scalar count; the ceiling condition makes natural subtraction exact. -/
theorem source_slots {D L W H : ℕ} {C : ℕ → ℕ}
    (hcap : ∀ b ≤ W / 2, D * C b ≤ L) :
    (∑ s : Slots D L W C, (H + 1 - totalJetDegree (exponent s))) = budget D L W H C := by
  classical
  simp only [total]
  rw [Fintype.sum_sigma]
  unfold budget
  rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ t ∈ range (C b + 1),
    (width W t b * (L - D * t + 2 * b) +
      width W t b * (width W t b - 1) / 2) * (H + 1 - t)) (W / 2 + 1)]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun t =>
    (width W t b.val * (L - D * t + 2 * b.val) +
      width W t b.val * (width W t b.val - 1) / 2) * (H + 1 - t)) (C b.val + 1)]
  refine sum_congr rfl fun t _ => ?_
  have hd : D * t.val ≤ L := (Nat.mul_le_mul_left D (by omega : t.val ≤ C b.val)).trans
    (hcap b.val (by omega))
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hw (a : Fin (width W t.val b.val)) :
      L + a.val + 2 * b.val - D * t.val = (L - D * t.val + 2 * b.val) + a.val := by omega
  simp only [hw]
  rw [← sum_mul, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => a), sum_range_id]
/-- Exact-location interpolation with a separate total-degree cap in each top class. -/
theorem certificate {F : Type} [Field F] {D W m n A k ν H : ℕ} (C : ℕ → ℕ)
    (hD : 2 ≤ D) (hkD : k ≤ D + 1) (hmono : Antitone C)
    (hν : C 0 ≤ ν) (hcap : ∀ b ≤ W / 2, D * C b ≤ m * A)
    (dom : Fin n ↪ F) (w : Fin n → F[X]) (hw : ∀ i, (w i).natDegree ≤ 1)
    (hbudget : 0 < m * A)
    (hs : n * GradedColumnCertificate.rowSlots m W ν H < budget D (m * A) W H C) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 ν 2 H dom w,
      jetDegree cert.Q (Fin.last 2) ≤ W / 2 ∧ ClassCapMixedChain.Stays cert.Q C 0 := by
  classical
  let J : Slots D (m * A) W C ↪ ↥(partitionSupportExponents D 2 W ((m * A + W:ℕ):ℝ) (by omega)) :=
    ⟨column (by omega), column_injective (by omega)⟩
  have ht (s : Slots D (m * A) W C) : totalJetDegree (J s).val ≤ ν := by
    rw [show totalJetDegree (J s).val = s.2.1.val from total s]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans ((hmono (Nat.zero_le _)).trans hν)
  obtain ⟨cert, hsup⟩ := GradedColumnCertificate.certificate (H := H) (by omega) hkD dom w hw
    J ht (fun s => weight hD s) hbudget (by
      change n * GradedColumnCertificate.rowSlots m W ν H <
        ∑ s : Slots D (m * A) W C, (H + 1 - totalJetDegree (exponent s))
      rwa [source_slots hcap])
  refine ⟨cert, ?_, ?_⟩
  · rw [jetDegree, MvPolynomial.degreeOf_le_iff]
    intro u hu
    obtain ⟨s, rfl⟩ := hsup u hu
    change s.1.val ≤ W / 2
    omega
  · intro u hu i hi
    obtain ⟨s, rfl⟩ := hsup u hu
    change i ≤ s.1.val + 0 at hi
    rw [show totalJetDegree (J s).val = s.2.1.val from total s, Nat.add_zero]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans (hmono (by omega))
#print axioms source_slots
#print axioms certificate
end
end ProximityGap.ClassCapColumnSlots
