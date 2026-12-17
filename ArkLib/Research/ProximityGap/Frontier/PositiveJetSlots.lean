/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PositiveJetCertificate
import ArkLib.Research.ProximityGap.Frontier.ClassCapMixedChain
/-! # Shaped positive-jet supports with exact location degrees
For `X ^ x Y₀ ^ (t - a - b) Y₁ ^ a Y₂ ^ b`, specialization weight is
`x + D * t - a - 2 * b`. Count the extra `a + 2 * b` location slots exactly.
Both the first-jet ceiling and the total-degree ceiling may depend on `b`.
The source-slot construction extends `ClassCapColumnSlots`.
-/
set_option autoImplicit false
namespace ProximityGap.PositiveJetSlots
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderBlockCounts
open private makeExponent total_eq deriv_eq
  from ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
noncomputable section
/-- Allowed positive-jet pairs, with a separate first-jet cap for every top exponent. -/
def positiveSet (e : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (range (e+1)).biUnion fun b => (range (f b+1)).image fun a => (a,b)

@[simp] theorem mem_positiveSet {e a b : ℕ} {f : ℕ → ℕ} :
    (a,b) ∈ positiveSet e f ↔ b ≤ e ∧ a ≤ f b := by
  simp [positiveSet]

/-- Number of first-jet exponents compatible with total degree t. -/
def width (f : ℕ → ℕ) (t b : ℕ) := if b ≤ t then min (t-b) (f b)+1 else 0

private theorem valid {t b a : ℕ} {f : ℕ → ℕ} (ha : a < width f t b) :
    b ≤ t ∧ a+b ≤ t ∧ a ≤ f b := by
  unfold width at ha
  split at ha
  · have := Nat.le_min.mp (Nat.le_of_lt_succ ha)
    omega
  · omega

/-- Closed count of an origin block on a shaped positive support. -/
theorem count_eq (e : ℕ) (f : ℕ → ℕ) (t lo hi : ℕ) :
    PositiveJetRank.count (positiveSet e f) t lo hi =
      ∑ b ∈ range (e+1), (min (width f t b) (hi-2*b) - (lo-2*b)) := by
  classical
  let S := (positiveSet e f).filter fun q => q.1+q.2 ≤ t ∧ lo ≤ q.1+2*q.2 ∧ q.1+2*q.2 < hi
  let T := Σ b : Fin (e+1), Fin (min (width f t b.val) (hi-2*b.val) - (lo-2*b.val))
  let eqv : ↥S ≃ T :=
    { toFun := fun q => by
        rcases q with ⟨⟨a,b⟩,hq⟩
        have hp : b ≤ e ∧ a ≤ f b := mem_positiveSet.mp (mem_filter.mp hq).1
        have hc : a+b ≤ t ∧ lo ≤ a+2*b ∧ a+2*b < hi := (mem_filter.mp hq).2
        refine ⟨⟨b, by omega⟩, ⟨a-(lo-2*b), ?_⟩⟩
        have hw : a < width f t b := by
          unfold width
          rw [ite_eq_left (by omega)]
          omega
        change a-(lo-2*b) < min (width f t b) (hi-2*b) - (lo-2*b)
        omega
      invFun := fun s => by
        rcases s with ⟨⟨b,hb⟩,⟨a,ha⟩⟩
        change a < min (width f t b) (hi-2*b) - (lo-2*b) at ha
        refine ⟨((lo-2*b)+a,b), ?_⟩
        have hw : 0 < width f t b := by omega
        have hbt : b ≤ t := by unfold width at hw; split at hw <;> omega
        have hw' : width f t b = min (t-b) (f b)+1 := ite_eq_left hbt
        rw [hw'] at ha
        apply mem_filter.mpr
        refine ⟨mem_positiveSet.mpr ⟨by omega, by omega⟩, ?_⟩
        dsimp
        omega
      left_inv := by
        intro q
        have hq := (mem_filter.mp q.property).2
        apply Subtype.ext
        apply Prod.ext
        · dsimp; omega
        · rfl
      right_inv := by
        rintro ⟨⟨b,hb⟩,⟨a,ha⟩⟩
        simp }
  change S.card = _
  rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range
    (fun b => min (width f t b) (hi-2*b) - (lo-2*b)) (e+1)

/-- Selected monomials, with the exact location-degree budget. -/
abbrev Slots (D L e : ℕ) (f C : ℕ → ℕ) :=
  Σ b : Fin (e + 1), Σ t : Fin (C b.val + 1),
    Σ a : Fin (width f t.val b.val), Fin (L + a.val + 2 * b.val - D * t.val)
private theorem constraints {D L e : ℕ} {f C : ℕ → ℕ} (s : Slots D L e f C) :
    s.1.val ≤ s.2.1.val ∧ s.2.2.1.val+s.1.val ≤ s.2.1.val ∧
      s.2.2.1.val ≤ f s.1.val := valid s.2.2.1.isLt

private def exponent {D L e : ℕ} {f C : ℕ → ℕ} (s : Slots D L e f C) :=
  makeExponent s.2.2.2.val (s.2.1.val - s.2.2.1.val - s.1.val) s.2.2.1.val s.1.val
private theorem total {D L e : ℕ} {f C : ℕ → ℕ} (s : Slots D L e f C) :
    totalJetDegree (exponent s) = s.2.1.val := by
  rw [total_eq]
  change s.2.1.val - s.2.2.1.val - s.1.val + s.2.2.1.val + s.1.val = s.2.1.val
  have := (constraints s).2.1
  omega
private def column {D L W e : ℕ} {f C : ℕ → ℕ} (hD : 0 < D)
    (hshape : ∀ b ≤ e, f b + 2 * b ≤ W) (s : Slots D L e f C) :
    ↥(PositiveJetRank.exponents D W ((L+W:ℕ):ℝ) (positiveSet e f) hD) :=
  ⟨exponent s, by
    rw [PositiveJetRank.mem_exponents]
    have hb : s.1.val ≤ e := Nat.le_of_lt_succ s.1.isLt
    have ha : s.2.2.1.val+2*s.1.val ≤ W := by
      have := (constraints s).2.2
      have := hshape s.1.val hb
      omega
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [deriv_eq]
      exact ha
    · rw [total]
      change ((s.2.2.2.val+D*s.2.1.val:ℕ):ℝ) < (L+W:ℕ)
      have hx := s.2.2.2.isLt
      exact_mod_cast (show s.2.2.2.val+D*s.2.1.val < L+W by omega)
    · change (s.2.2.1.val,s.1.val) ∈ positiveSet e f
      exact mem_positiveSet.mpr ⟨hb,(constraints s).2.2⟩⟩

private theorem column_injective {D L W e : ℕ} {f C : ℕ → ℕ} (hD : 0 < D)
    (hshape : ∀ b ≤ e, f b + 2 * b ≤ W) :
    Function.Injective (column (L := L) (e := e) (f := f) (C := C) hD hshape) := by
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
private theorem weight {D L e : ℕ} {f C : ℕ → ℕ} (hD : 2 ≤ D) (s : Slots D L e f C) :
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
def budget (D L e H : ℕ) (f C : ℕ → ℕ) : ℕ :=
  ∑ b ∈ range (e + 1), ∑ t ∈ range (C b + 1),
    let q := width f t b
    (q * (L - D * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t)
/-- Closed scalar count; the ceiling condition makes natural subtraction exact. -/
theorem source_slots {D L e H : ℕ} {f C : ℕ → ℕ}
    (hcap : ∀ b ≤ e, D * C b ≤ L) :
    (∑ s : Slots D L e f C, (H + 1 - totalJetDegree (exponent s))) = budget D L e H f C := by
  classical
  simp only [total]
  rw [Fintype.sum_sigma]
  unfold budget
  rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ t ∈ range (C b + 1),
    (width f t b * (L - D * t + 2 * b) +
      width f t b * (width f t b - 1) / 2) * (H + 1 - t)) (e + 1)]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun t =>
    (width f t b.val * (L - D * t + 2 * b.val) +
      width f t b.val * (width f t b.val - 1) / 2) * (H + 1 - t)) (C b.val + 1)]
  refine sum_congr rfl fun t _ => ?_
  have hd : D * t.val ≤ L := (Nat.mul_le_mul_left D (by omega : t.val ≤ C b.val)).trans
    (hcap b.val (by omega))
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hw (a : Fin (width f t.val b.val)) :
      L + a.val + 2 * b.val - D * t.val = (L - D * t.val + 2 * b.val) + a.val := by omega
  simp only [hw]
  rw [← sum_mul, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => a), sum_range_id]
/-- Exact-location interpolation with a separate total-degree cap in each top class. -/
theorem certificate {F : Type} [Field F] {D W e m n A k ν H : ℕ} (f C : ℕ → ℕ)
    (hD : 2 ≤ D) (hkD : k ≤ D + 1) (hshape : ∀ b ≤ e, f b + 2 * b ≤ W) (hmono : Antitone C)
    (hν : C 0 ≤ ν) (hcap : ∀ b ≤ e, D * C b ≤ m * A)
    (dom : Fin n ↪ F) (w : Fin n → F[X]) (hw : ∀ i, (w i).natDegree ≤ 1)
    (hbudget : 0 < m * A)
    (hs : n * PositiveJetCertificate.rowSlots m W (positiveSet e f) ν H <
      budget D (m * A) e H f C) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 ν 2 H dom w,
      jetDegree cert.Q (Fin.last 2) ≤ e ∧ ClassCapMixedChain.Stays cert.Q C 0 := by
  classical
  let J : Slots D (m * A) e f C ↪
      ↥(PositiveJetRank.exponents D W ((m * A + W : ℕ) : ℝ) (positiveSet e f) (by omega)) :=
    ⟨column (by omega) hshape, column_injective (by omega) hshape⟩
  have ht (s : Slots D (m * A) e f C) : totalJetDegree (J s).val ≤ ν := by
    rw [show totalJetDegree (J s).val = s.2.1.val from total s]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans ((hmono (Nat.zero_le _)).trans hν)
  obtain ⟨cert, hsup⟩ :=
    PositiveJetCertificate.certificate (H := H) (positiveSet e f) (by omega) hkD dom w hw
    J ht (fun s => weight hD s) hbudget (by
      change n * PositiveJetCertificate.rowSlots m W (positiveSet e f) ν H <
        ∑ s : Slots D (m * A) e f C, (H + 1 - totalJetDegree (exponent s))
      rwa [source_slots hcap])
  refine ⟨cert, ?_, ?_⟩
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
#print axioms count_eq
#print axioms source_slots
#print axioms certificate
end
end ProximityGap.PositiveJetSlots
