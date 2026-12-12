/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._R19HasseAudit
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integer lifts of the extended half-rate Reed–Solomon code

Index the projective line by an optional field element, using `none` for infinity.
The symmetric Paley matrix sends the entire integer lattice bijectively onto
the lifts, and multiplies squared length by the prime.
-/

namespace ProximityGap.PaleyIntegralRS

open Finset Polynomial ArkLib.ProximityGap.Frontier.R19HasseAudit

variable {p : ℕ} [Fact p.Prime]

/-- Use a sum at finite sites to make the matrix symmetric in both prime classes. -/
noncomputable def entry : Option (ZMod p) → Option (ZMod p) → ℤ
  | none, none => 0
  | some _, none => 1
  | none, some _ => 1
  | some t, some u => quadraticChar (ZMod p) (t + u)

/-- Unnormalized integer Paley transform. -/
noncomputable def transform (c : Option (ZMod p) → ℤ) (t : Option (ZMod p)) : ℤ :=
  ∑ u, entry t u * c u

private theorem symm_entry (t u : Option (ZMod p)) : entry t u = entry u t := by
  cases t <;> cases u <;> simp [entry, add_comm]

private theorem gram (hp : p ≠ 2) (t u : Option (ZMod p)) :
    ∑ b, entry b t * entry b u = if t = u then (p : ℤ) else 0 := by
  have hodd : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hz (v : ZMod p) : ∑ b, quadraticChar (ZMod p) (b + v) = 0 := by
    rw [← quadraticChar_sum_zero hodd]
    exact Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl
  rw [Fintype.sum_option]
  cases t with
  | none => cases u <;> simp [entry, -quadraticChar_apply, hz, ZMod.card]
  | some t =>
    cases u with
    | none => simp [entry, -quadraticChar_apply, hz]
    | some u =>
      simp only [entry, one_mul, Option.some.injEq]
      by_cases he : t = u
      · subst u
        rw [ite_eq_left rfl]
        have hsq (b : ZMod p) :
            quadraticChar (ZMod p) (b + t) * quadraticChar (ZMod p) (b + t) =
              1 - (if b = -t then 1 else 0 : ℤ) := by
          by_cases hb : b = -t
          · simp [hb]
          rw [ite_eq_right hb, sub_zero, ← map_mul, ← sq, quadraticChar_sq_one']
          exact fun h => hb (eq_neg_of_add_eq_zero_left h)
        simp only [hsq]
        simp [sum_sub_distrib, ZMod.card]
      · have h := sum_quadraticChar_quadratic hodd
          (show -t ≠ -u from fun h => he (neg_injective h))
        simp only [sub_neg_eq_add, map_mul] at h
        rw [h, ite_eq_right he, add_neg_cancel]

/-- Inversion without division. -/
theorem twice (hp : p ≠ 2) (c : Option (ZMod p) → ℤ) (t : Option (ZMod p)) :
    transform (transform c) t = (p : ℤ) * c t := by
  unfold transform
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, symm_entry t, gram hp]
  simp

/-- The squared norm is scaled exactly. -/
theorem energy (hp : p ≠ 2) (c : Option (ZMod p) → ℤ) :
    ∑ t, transform c t ^ 2 = (p : ℤ) * ∑ u, c u ^ 2 := by
  calc
    _ = ∑ t, ∑ u, (entry u t * transform c t) * c u := by
      refine sum_congr rfl fun t _ => ?_
      rw [sq, show transform c t * transform c t = transform c t *
        ∑ u, entry t u * c u from rfl, mul_sum]
      exact sum_congr rfl fun u _ => by rw [symm_entry u]; ring
    _ = ∑ u, transform (transform c) u * c u := by
      rw [sum_comm]
      simp only [transform, sum_mul]
    _ = _ := by simp_rw [twice hp, mul_assoc, ← sq, mul_sum]

/-- Reduction is a degree at most `p/2` evaluation word with the top coefficient
at infinity. -/
def IsLift (f : Option (ZMod p) → ℤ) : Prop :=
  ∃ F : (ZMod p)[X], F.natDegree ≤ p / 2 ∧
    (f none : ZMod p) = F.coeff (p / 2) ∧ ∀ t, (f (some t) : ZMod p) = F.eval t

private theorem odd_eq (hp : p ≠ 2) : p / 2 + p / 2 = p - 1 := by
  have ho := (Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) hp)
  obtain ⟨k, hk⟩ := ho
  omega

private theorem sum_eval (F : (ZMod p)[X]) (h : F.natDegree ≤ p - 1) :
    ∑ t, F.eval t = -F.coeff (p - 1) := by
  have htop : ∑ t : ZMod p, t ^ (p - 1) = -1 := by
    have hp1 := (Fact.out : p.Prime).one_lt
    have hv (t : ZMod p) : t ^ (p - 1) = 1 - if t = 0 then 1 else 0 := by
      by_cases ht : t = 0
      · simp [ht, zero_pow (show p - 1 ≠ 0 by omega)]
      rw [ite_eq_right ht, sub_zero]
      exact ZMod.pow_card_sub_one_eq_one ht
    simp [hv, sum_sub_distrib, ZMod.card]
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le h)]
  rw [sum_comm, sum_range_succ]
  simp_rw [← mul_sum]
  rw [sum_eq_zero, zero_add, htop, mul_neg_one]
  intro i hi
  rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by
    simpa only [ZMod.card] using mem_range.mp hi), mul_zero]

private theorem orthogonal (hp : p ≠ 2) {f g : Option (ZMod p) → ℤ}
    (hf : IsLift f) (hg : IsLift g) : (p : ℤ) ∣ ∑ i, f i * g i := by
  obtain ⟨F, hd, hi, he⟩ := hf
  obtain ⟨G, hd', hi', he'⟩ := hg
  have h : (F*G).natDegree ≤ p - 1 :=
    natDegree_mul_le.trans ((Nat.add_le_add hd hd').trans_eq (odd_eq hp))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum, Fintype.sum_option]
  simp only [Int.cast_mul, hi, hi', he, he', ← eval_mul]
  rw [sum_eval _ h, ← odd_eq hp, coeff_mul_add_eq_of_natDegree_le hd hd']
  ring

private theorem row (hp : p ≠ 2) (u : Option (ZMod p)) : IsLift (entry u) := by
  have hd : 0 < p / 2 := by have := (Fact.out : p.Prime).two_le; omega
  cases u with
  | none => exact ⟨1, by simp, by simp [entry, coeff_one, hd.ne'], by simp [entry]⟩
  | some u =>
    have hodd : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    refine ⟨(X + C u) ^ (p / 2), by simp, ?_, ?_⟩
    · have h := ((monic_X_add_C u).pow (p / 2)).coeff_natDegree
      simpa [entry] using h.symm
    · intro t
      rw [entry, quadraticChar_eq_pow_of_char_ne_two' hodd, ZMod.card]
      simp [add_comm u t]

private theorem add_lifts (f : Option (ZMod p) → Option (ZMod p) → ℤ)
    (hf : ∀ i, IsLift (f i)) (c : Option (ZMod p) → ℤ) :
    IsLift (fun t => ∑ i, f i t * c i) := by
  choose F hd hi he using hf
  refine ⟨∑ i, C (c i : ZMod p) * F i, ?_, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_C_mul_le _ _).trans (hd i)
  · simp [hi, mul_comm]
  · intro t
    simp [he, eval_finsetSum, mul_comm]

/-- An integer vector reduces to the extended half-rate code exactly when it
has a unique integral Paley expansion. -/
theorem lift_iff (hp : p ≠ 2) (f : Option (ZMod p) → ℤ) :
    IsLift f ↔ ∃! c, transform c = f := by
  constructor
  · intro hf
    have hdiv (t : Option (ZMod p)) : (p : ℤ) ∣ transform f t :=
      orthogonal hp (row hp t) hf
    choose c hc using hdiv
    have hcancel : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    refine ⟨c, funext fun t => mul_left_cancel₀ hcancel ?_, ?_⟩
    · calc
        _ = transform (transform f) t := by
          change (p : ℤ) * (∑ u, entry t u * c u) = ∑ u, entry t u * transform f u
          simp_rw [hc, mul_sum]
          exact sum_congr rfl fun u _ => by ring
        _ = _ := twice hp f t
    · intro b hb
      funext t
      apply mul_left_cancel₀ hcancel
      rw [← hc, ← twice hp b t, hb]
  · rintro ⟨c, rfl, -⟩
    have hcol (i : Option (ZMod p)) : IsLift (fun t => entry t i) := by
      rw [show (fun t => entry t i) = entry i from funext fun t => symm_entry t i]
      exact row hp i
    exact add_lifts (fun i t => entry t i) hcol c

/-- The unique zero in each row is at the reflected site. -/
def reflect : Option (ZMod p) ≃ Option (ZMod p) where
  toFun := Option.map Neg.neg
  invFun := Option.map Neg.neg
  left_inv t := by cases t <;> simp
  right_inv t := by cases t <;> simp

private theorem mod_two_entry (t u : Option (ZMod p)) :
    (entry t u : ZMod 2) = 1 - if u = reflect t then 1 else 0 := by
  cases t with
  | none => cases u <;> simp [entry, reflect]
  | some t =>
    cases u with
    | none => simp [entry, reflect]
    | some u =>
      change (quadraticChar (ZMod p) (t+u) : ZMod 2) =
        1 - if some u = some (-t) then 1 else 0
      by_cases h : u = -t
      · simp [h]
      have ht : t+u ≠ 0 := fun he => h (eq_neg_of_add_eq_zero_right he)
      rw [ite_eq_right (mt Option.some.inj h), sub_zero,
        ← ZMod.pow_card (quadraticChar (ZMod p) (t+u) : ZMod 2), ← Int.cast_pow,
        quadraticChar_sq_one ht, Int.cast_one]

/-- The parity at each site recovers the parity of the corresponding coefficient. -/
theorem parity (c : Option (ZMod p) → ℤ) (t : Option (ZMod p)) :
    (transform c t : ZMod 2) =
      ((∑ i, c i ^ 2 : ℤ) : ZMod 2) - (c (reflect t) : ZMod 2) := by
  unfold transform
  simp only [Int.cast_sum, Int.cast_mul, mod_two_entry, sub_mul, one_mul,
    sum_sub_distrib, ite_mul, zero_mul, Int.cast_pow, ZMod.pow_card]
  simp

/-- Coordinates of opposite parity to a given squared coefficient length. -/
def defects (n : ℤ) (f : Option (ZMod p) → ℤ) : Finset (Option (ZMod p)) :=
  univ.filter fun i => (f i : ZMod 2) ≠ (n : ZMod 2)

private theorem cost (z : ℤ) :
    (if (z : ZMod 2) ≠ 0 then (1 : ℤ) else 0) ≤ z ^ 2 := by
  split
  · have hz : z ≠ 0 := by rintro rfl; simp_all
    rcases lt_or_gt_of_ne hz with h | h
    · nlinarith [show z ≤ -1 by omega]
    · nlinarith [show 1 ≤ z by omega]
  · exact sq_nonneg _

/-- The maximal parity count singles out exactly the signed sets. -/
theorem defect_bound (c : Option (ZMod p) → ℤ) :
    let n := ∑ i, c i ^ 2
    let B := defects n (transform c)
    (B.card : ℤ) ≤ n ∧ ((B.card : ℤ) = n ↔ ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) := by
  intro n B
  have count : (B.card : ℤ) = ∑ i, if (c i : ZMod 2) ≠ 0 then (1 : ℤ) else 0 := by
    calc
      _ = ∑ _i ∈ B, (1 : ℤ) := by simp
      _ = _ := by
        unfold B defects
        rw [sum_filter]
        refine Fintype.sum_equiv reflect _ _ fun i => ?_
        simp only [parity, n, ne_eq, sub_eq_self]
  rw [count]
  have hle := fun i (_ : i ∈ (univ : Finset (Option (ZMod p)))) => cost (c i)
  refine ⟨sum_le_sum hle, ?_⟩
  unfold n
  rw [sum_eq_sum_iff_of_le hle]
  constructor
  · intro h i
    have hi := h i (mem_univ i)
    split at hi
    · exact Or.inr (sq_eq_one_iff.mp hi.symm)
    · exact Or.inl (sq_eq_zero_iff.mp hi.symm)
  · intro h i _
    rcases h i with h | h | h <;> simp [h]

#print axioms parity
#print axioms defect_bound

#print axioms twice
#print axioms energy
#print axioms lift_iff

end ProximityGap.PaleyIntegralRS
