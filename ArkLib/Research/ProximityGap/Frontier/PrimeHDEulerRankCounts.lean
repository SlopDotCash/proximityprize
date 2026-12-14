/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from jonashertner's submission to proximity-prize/proximity-prize PR #769,
commit 5076f4f44b0f2b5243ec4e39eeef26d7ead61bd3,
ProximityPrize/SubmissionLower/SymbolicEulerRank.lean.
Reorganized for the downstream research namespace and module boundaries.
-/

import ArkLib.Research.ProximityGap.Frontier.PrimeHDSymbolicEulerRank

/-!
# Closed forms for Euler block counts in orders two to four
-/

namespace ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank

open Polynomial MvPolynomial Finset
open scoped BigOperators Polynomial

/-! ### 7. Exact Closed-Form Pure-Kernel Evaluators for `D = 2, 3, 4` -/

/-- Exact `D = 2` prefix count: `#{ (e₁, e₂) : e₁ + e₂ = jd ∧ e₁ + 2 e₂ ≤ hi }`. -/
def pref2 (jd hi : ℕ) : ℕ :=
  if hi < jd then 0 else min hi (2 * jd) + 1 - jd

/-- Exact `D = 3` prefix count: `#{ (e₁, e₂, e₃) : e₁ + e₂ + e₃ = jd ∧ e₁ + 2 e₂ + 3 e₃ ≤ hi }`. -/
def pref3 (jd hi : ℕ) : ℕ :=
  if hi < jd then 0
  else
    let R := min (hi - jd) (2 * jd)
    ((R + 2) * (R + 2)) / 4 - (R - jd) * (R - jd + 1) / 2

/-- Exact `D = 4` prefix count via `pref3` sum over `e₄`. -/
def pref4 (jd hi : ℕ) : ℕ :=
  if hi < jd then 0
  else
    ∑ e4 ∈ Finset.range (min jd ((hi - jd) / 3) + 1), pref3 (jd - e4) (hi - 4 * e4)

/-- Strict prefix count `pref(jd, lo - 1)` with `0` at `lo = 0`. -/
def prefLt (pf : ℕ → ℕ → ℕ) (jd lo : ℕ) : ℕ :=
  if lo = 0 then 0 else pf jd (lo - 1)

/-- Generic fast `B0` evaluator parameterized by an exact prefix counter `pf`. -/
def B0OfPref (D : ℕ) (pf : ℕ → ℕ → ℕ) (m B J : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (B + 1),
    ∑ k ∈ Finset.range (m + J - s),
      let lo := J - k
      let hiBase := m + J - 1 - k
      let dom := ∑ jd ∈ Finset.range (s + 1), (pf jd J - prefLt pf jd lo)
      let targ :=
        ∑ a0 ∈ Finset.range (min s ((hiBase - lo) / (D + 1)) + 1),
          (pf (s - a0) (hiBase - (D + 1) * a0) - prefLt pf (s - a0) lo)
      min dom targ

/-- Tail-free balanced binary-splitting range sum for fast pure-kernel `ℕ` evaluation. -/
def sumPow2 (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2 f a d + sumPow2 f (a + 2 ^ d) d

theorem sumPow2_eq (f : ℕ → ℕ) (d : ℕ) : ∀ a,
    sumPow2 f a d = ∑ j ∈ Finset.range (2 ^ d), f (a + j) := by
  induction d with
  | zero => intro a; simp [sumPow2]
  | succ d ih =>
    intro a
    rw [sumPow2, ih a, ih (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_assoc]

/-- Structural-recursion range sum matching `Finset.sum (Finset.range n)` without list overhead. -/
def sumRangeFast (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeFast f n + f n

theorem sumRangeFast_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeFast f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeFast, ih, Finset.sum_range_succ]

/-- Exact set of tail exponents `(e_1, ..., e_D)` with `sum = jd` and `idx ≤ hi`. -/
noncomputable def tailPrefixFinset (D jd hi : ℕ) : Finset (Fin (D + 1) →₀ ℕ) :=
  (boxExpFinset D jd hi).filter fun e => e 0 = 0 ∧ grade e = jd

theorem mem_tailPrefixFinset {D jd hi : ℕ} {e : Fin (D + 1) →₀ ℕ} :
    e ∈ tailPrefixFinset D jd hi ↔ e 0 = 0 ∧ grade e = jd ∧ jetIdx e ≤ hi := by
  simp only [tailPrefixFinset, Finset.mem_filter, mem_boxExpFinset_iff]
  constructor
  · rintro ⟨⟨_, hhi⟩, h0, hg⟩; exact ⟨h0, hg, hhi⟩
  · rintro ⟨h0, hg, hhi⟩; exact ⟨⟨hg.le, hhi⟩, h0, hg⟩

private theorem card_tailPrefix_diff (D jd lo hi : ℕ) (hle : lo ≤ hi) :
    ((boxExpFinset D jd hi).filter fun e => e 0 = 0 ∧ grade e = jd ∧ lo ≤ jetIdx e).card =
      (tailPrefixFinset D jd hi).card -
        (if lo = 0 then 0 else (tailPrefixFinset D jd (lo - 1)).card) := by
  by_cases h0 : lo = 0
  · subst h0
    simp only [Nat.zero_le, and_true, ↓reduceIte, Nat.sub_zero, tailPrefixFinset]
  · rw [ite_eq_right h0]
    let A := (boxExpFinset D jd hi).filter fun e => e 0 = 0 ∧ grade e = jd ∧ lo ≤ jetIdx e
    let B := tailPrefixFinset D jd (lo - 1)
    let U := tailPrefixFinset D jd hi
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e hA hB
      simp only [A, Finset.mem_filter] at hA
      rw [mem_tailPrefixFinset] at hB
      omega
    have hunion : A ∪ B = U := by
      ext e
      simp only [A, B, U, Finset.mem_union, Finset.mem_filter, mem_tailPrefixFinset,
        mem_boxExpFinset_iff]
      constructor
      · rintro (⟨⟨_, hhi⟩, hz, hg, _⟩ | ⟨hz, hg, hlo⟩)
        · exact ⟨hz, hg, hhi⟩
        · exact ⟨hz, hg, by omega⟩
      · rintro ⟨hz, hg, hhi⟩
        by_cases h : lo ≤ jetIdx e
        · exact Or.inl ⟨⟨hg.le, hhi⟩, hz, hg, h⟩
        · exact Or.inr ⟨hz, hg, by omega⟩
    have hcard : A.card + B.card = U.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    change A.card = U.card - B.card
    omega

/-- Splitting any `(grade = s)` exponent slice by `a0 = e 0` reduces `blockDomExp.card`
and `blockTargExp.card` directly to `tailPrefixFinset.card`. -/
theorem B0_eq_B0OfPref {D : ℕ} {pf : ℕ → ℕ → ℕ}
    (hpf : ∀ jd hi, (tailPrefixFinset D jd hi).card = pf jd hi)
    (m B J : ℕ) :
    B0 D m B J = B0OfPref D pf m B J := by
  unfold B0 B0OfPref
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro k hk
  have hk_lt : k < m + J - s := Finset.mem_range.mp hk
  unfold blockB0
  have hdom :
      (blockDomExp D J s k).card =
        ∑ jd ∈ Finset.range (s + 1), (pf jd J - prefLt pf jd (J - k)) := by
    have hpart :
        blockDomExp D J s k =
          (Finset.range (s + 1)).biUnion fun jd =>
            ((boxExpFinset D jd J).filter fun e => e 0 = 0 ∧ grade e = jd ∧ J - k ≤ jetIdx e).image
              (fun e => e + Finsupp.single 0 (s - jd)) := by
      ext e
      simp only [mem_blockDomExp, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_filter, mem_boxExpFinset_iff]
      constructor
      · rintro ⟨hs, hlo, hJ⟩
        let e_t : Fin (D + 1) →₀ ℕ := e - Finsupp.single 0 (e 0)
        have he0 : e 0 ≤ s := by rw [← hs, grade_eq_add_jdiff]; omega
        have het0 : e_t 0 = 0 := by simp [e_t]
        have het_add : e_t + Finsupp.single 0 (e 0) = e := by
          ext i
          by_cases hi : i = 0
          · subst hi; simp [e_t]
          · simp [e_t, Finsupp.single_eq_of_ne hi]
        have hgt : grade e_t = s - e 0 := by
          have := congrArg grade het_add
          rw [grade_add, grade_single, hs] at this
          omega
        have hjt : jetIdx e_t = jetIdx e := by
          have := congrArg jetIdx het_add
          rw [jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero] at this
          exact this
        refine ⟨s - e 0, by omega, e_t, ⟨⟨hgt.le, by rw [hjt]; exact hJ⟩, het0, hgt, by rw [hjt]; exact hlo⟩, ?_⟩
        have hsub : s - (s - e 0) = e 0 := by omega
        rw [hsub, het_add]
      · rintro ⟨jd, hjd, e_t, ⟨⟨_, hJ⟩, het0, hgt, hlo⟩, rfl⟩
        rw [grade_add, grade_single, hgt, jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero]
        exact ⟨by omega, hlo, hJ⟩
    rw [hpart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro jd _
      rw [Finset.card_image_of_injective]
      · rw [card_tailPrefix_diff D jd (J - k) J (Nat.sub_le J k), hpf jd J]
        unfold prefLt
        split_ifs with hz
        · rfl
        · rw [hpf jd (J - k - 1)]
      · intro a b hab
        exact add_right_cancel hab
    · intro jd1 h1m jd2 h2m hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
      obtain ⟨e1, ⟨_, h10, _, _⟩, rfl⟩ := h1
      obtain ⟨e2, ⟨_, h20, _, _⟩, heq⟩ := h2
      have h0 := congrArg (fun f : Fin (D + 1) →₀ ℕ => f 0) heq
      simp only [Finsupp.coe_add, Pi.add_apply, h10, h20, zero_add, Finsupp.single_eq_same] at h0
      have hle1 : jd1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1m)
      have hle2 : jd2 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2m)
      omega
  have htarg :
      (blockTargExp D m J s k).card =
        ∑ a0 ∈ Finset.range (min s ((m + J - 1 - k - (J - k)) / (D + 1)) + 1),
          (pf (s - a0) (m + J - 1 - k - (D + 1) * a0) - prefLt pf (s - a0) (J - k)) := by
    by_cases hm0 : m = 0
    · subst hm0
      have hempty : blockTargExp D 0 J s k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [mem_blockTargExp] at he
        omega
      rw [hempty, Finset.card_empty]
      symm
      apply Finset.sum_eq_zero
      intro a0 _
      have hlo_pos : 1 ≤ J - k := by omega
      have hhi_le : 0 + J - 1 - k - (D + 1) * a0 ≤ J - k - 1 := by omega
      have hle_pf : pf (s - a0) (0 + J - 1 - k - (D + 1) * a0) ≤ prefLt pf (s - a0) (J - k) := by
        unfold prefLt
        rw [ite_eq_right (by omega : J - k ≠ 0), ← hpf, ← hpf]
        apply Finset.card_le_card
        intro e he
        rw [mem_tailPrefixFinset] at he ⊢
        exact ⟨he.1, he.2.1, he.2.2.trans hhi_le⟩
      omega
    · have hhi_ge : J - k ≤ m + J - 1 - k := by omega
      have hpart :
          blockTargExp D m J s k =
            (Finset.range (min s ((m + J - 1 - k - (J - k)) / (D + 1)) + 1)).biUnion fun a0 =>
              ((boxExpFinset D (s - a0) (m + J - 1 - k - (D + 1) * a0)).filter
                fun e => e 0 = 0 ∧ grade e = s - a0 ∧ J - k ≤ jetIdx e).image
                (fun e => e + Finsupp.single 0 a0) := by
        ext e
        simp only [mem_blockTargExp, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_filter, mem_boxExpFinset_iff]
        constructor
        · rintro ⟨hs, hlo, hlt⟩
          let e_t : Fin (D + 1) →₀ ℕ := e - Finsupp.single 0 (e 0)
          have he0_s : e 0 ≤ s := by rw [← hs, grade_eq_add_jdiff]; omega
          have he0_div : e 0 ≤ (m + J - 1 - k - (J - k)) / (D + 1) := by
            rw [Nat.le_div_iff_mul_le (Nat.succ_pos D)]
            have hmul_le : (D + 1) * e 0 ≤ m + J - 1 - k - (J - k) := by omega
            simpa [Nat.mul_comm] using hmul_le
          have het0 : e_t 0 = 0 := by simp [e_t]
          have het_add : e_t + Finsupp.single 0 (e 0) = e := by
            ext i
            by_cases hi : i = 0
            · subst hi; simp [e_t]
            · simp [e_t, Finsupp.single_eq_of_ne hi]
          have hgt : grade e_t = s - e 0 := by
            have := congrArg grade het_add
            rw [grade_add, grade_single, hs] at this
            omega
          have hjt : jetIdx e_t = jetIdx e := by
            have := congrArg jetIdx het_add
            rw [jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero] at this
            exact this
          refine ⟨e 0, by omega, e_t, ⟨⟨hgt.le, by rw [hjt]; omega⟩, het0, hgt, by rw [hjt]; exact hlo⟩, het_add⟩
        · rintro ⟨a0, ha0, e_t, ⟨⟨_, hhi⟩, het0, hgt, hlo⟩, rfl⟩
          have ha0_s : a0 ≤ s := by omega
          have ha0_mul : (D + 1) * a0 ≤ m + J - 1 - k - (J - k) := by
            have h1 : a0 ≤ (m + J - 1 - k - (J - k)) / (D + 1) := by omega
            exact (Nat.mul_le_mul_left (D + 1) h1).trans (Nat.mul_div_le _ (D + 1))
          rw [grade_add, grade_single, hgt, jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero]
          have he0_eq : (e_t + Finsupp.single 0 a0 : Fin (D + 1) →₀ ℕ) 0 = a0 := by simp [het0]
          rw [he0_eq]
          exact ⟨by omega, hlo, by omega⟩
      rw [hpart, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro a0 ha0
        have ha0_mul : (D + 1) * a0 ≤ m + J - 1 - k - (J - k) := by
          have h1 : a0 ≤ (m + J - 1 - k - (J - k)) / (D + 1) := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0); omega
          exact (Nat.mul_le_mul_left (D + 1) h1).trans (Nat.mul_div_le _ (D + 1))
        rw [Finset.card_image_of_injective]
        · rw [card_tailPrefix_diff D (s - a0) (J - k) (m + J - 1 - k - (D + 1) * a0) (by omega),
            hpf (s - a0) (m + J - 1 - k - (D + 1) * a0)]
          unfold prefLt
          split_ifs with hz
          · rfl
          · rw [hpf (s - a0) (J - k - 1)]
        · intro a b hab; exact add_right_cancel hab
      · intro a1 _ a2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
        obtain ⟨e1, ⟨_, h10, _, _⟩, rfl⟩ := h1
        obtain ⟨e2, ⟨_, h20, _, _⟩, heq⟩ := h2
        have h0 := congrArg (fun f : Fin (D + 1) →₀ ℕ => f 0) heq
        simp only [Finsupp.coe_add, Pi.add_apply, h10, h20, zero_add, Finsupp.single_eq_same] at h0
        exact hne h0.symm
  rw [hdom, htarg]

/-! ### 8. Exact `tailPrefixFinset.card = pref2 / pref3 / pref4` Proofs -/

theorem card_tailPrefix_2 (jd hi : ℕ) : (tailPrefixFinset 2 jd hi).card = pref2 jd hi := by
  unfold pref2
  by_cases hlt : hi < jd
  · rw [ite_eq_left hlt]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_tailPrefixFinset] at he
    have := jdiff_le_jetIdx e
    rw [grade_eq_add_jdiff, he.1, zero_add] at he
    omega
  · rw [ite_eq_right hlt]
    let S := Finset.range (min hi (2 * jd) + 1 - jd)
    have hbij : tailPrefixFinset 2 jd hi =
        S.image (fun e2 => Finsupp.equivFunOnFinite.symm ![0, jd - e2, e2]) := by
      ext e
      simp only [mem_tailPrefixFinset, Finset.mem_image, S, Finset.mem_range]
      constructor
      · rintro ⟨h0, hg, hhi⟩
        have hg' : e 0 + e 1 + e 2 = jd := by
          simpa [grade, Fin.sum_univ_three, add_assoc] using hg
        have hi' : e 1 + 2 * e 2 ≤ hi := by
          simpa [jetIdx, Fin.sum_univ_three] using hhi
        refine ⟨e 2, by omega, ?_⟩
        ext i; fin_cases i <;> simp <;> omega
      · rintro ⟨e2, he2, rfl⟩
        refine ⟨by simp, ?_, ?_⟩
        · simp [grade, Fin.sum_univ_three]; omega
        · simp [jetIdx, Fin.sum_univ_three]; omega
    rw [hbij, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hab

private theorem sum_half_succ (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), (r / 2 + 1) = ((R + 2) * (R + 2)) / 4 := by
  induction R with
  | zero => decide
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd R with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k + 2) * (k + k + 2) / 4 = (k + 1) * (k + 1) := by
        have : (k + k + 2) * (k + k + 2) = 4 * ((k + 1) * (k + 1)) := by ring
        rw [this, Nat.mul_div_right _ (by decide)]
      have h2 : (k + k + 1 + 2) * (k + k + 1 + 2) / 4 = (k + 1) * (k + 2) := by
        have : (k + k + 1 + 2) * (k + k + 1 + 2) = 4 * ((k + 1) * (k + 2)) + 1 := by ring
        rw [this]
        omega
      have h3 : (k + k + 1) / 2 = k := by omega
      rw [h1, h2, h3]
      ring
    · have h1 : (2 * k + 1 + 2) * (2 * k + 1 + 2) / 4 = (k + 1) * (k + 2) := by
        have : (2 * k + 1 + 2) * (2 * k + 1 + 2) = 4 * ((k + 1) * (k + 2)) + 1 := by ring
        rw [this]
        omega
      have h2 : (2 * k + 1 + 1 + 2) * (2 * k + 1 + 1 + 2) / 4 = (k + 2) * (k + 2) := by
        have : (2 * k + 1 + 1 + 2) * (2 * k + 1 + 1 + 2) = 4 * ((k + 2) * (k + 2)) := by ring
        rw [this, Nat.mul_div_right _ (by decide)]
      have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, h3]
      ring

private theorem sum_sub_range (R jd : ℕ) :
    ∑ r ∈ Finset.range (R + 1), (r - jd) = (R - jd) * (R - jd + 1) / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : R < jd
    · simp [Nat.sub_eq_zero_of_le (by omega : R ≤ jd),
        Nat.sub_eq_zero_of_le (by omega : R + 1 ≤ jd)]
    · let t := R - jd
      have ht : R + 1 - jd = t + 1 := by omega
      change t * (t + 1) / 2 + (R + 1 - jd) = (R + 1 - jd) * (R + 1 - jd + 1) / 2
      rw [ht]
      have hd1 : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
      have hd2 : 2 ∣ (t + 1) * (t + 1 + 1) := (Nat.even_mul_succ_self (t + 1)).two_dvd
      have heq : 2 * (t * (t + 1) / 2 + (t + 1)) = 2 * ((t + 1) * (t + 1 + 1) / 2) := by
        rw [Nat.mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
        ring
      omega

theorem card_tailPrefix_3 (jd hi : ℕ) : (tailPrefixFinset 3 jd hi).card = pref3 jd hi := by
  unfold pref3
  by_cases hlt : hi < jd
  · rw [ite_eq_left hlt]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_tailPrefixFinset] at he
    have := jdiff_le_jetIdx e
    rw [grade_eq_add_jdiff, he.1, zero_add] at he
    omega
  · rw [ite_eq_right hlt]
    dsimp only
    let R := min (hi - jd) (2 * jd)
    have hR1 : R ≤ hi - jd := min_le_left _ _
    have hR2 : R ≤ 2 * jd := min_le_right _ _
    have hpart :
        tailPrefixFinset 3 jd hi =
          (Finset.range (R + 1)).biUnion fun r =>
            (Finset.range (r / 2 + 1 - (r - jd))).image fun t =>
              let e3 := (r - jd) + t
              Finsupp.equivFunOnFinite.symm ![0, jd + e3 - r, r - 2 * e3, e3] := by
      ext e
      simp only [mem_tailPrefixFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨h0, hg, hhi⟩
        have hg' : e 0 + e 1 + e 2 + e 3 = jd := by
          simpa [grade, Fin.sum_univ_four, add_assoc] using hg
        have hi' : e 1 + 2 * e 2 + 3 * e 3 ≤ hi := by
          simpa [jetIdx, Fin.sum_univ_four, add_assoc] using hhi
        let r := e 2 + 2 * e 3
        have hr_le : r ≤ R := by dsimp only [R, r]; omega
        have he3_lo : r - jd ≤ e 3 := by dsimp only [r]; omega
        have he3_hi : e 3 ≤ r / 2 := by dsimp only [r]; omega
        refine ⟨r, by omega, e 3 - (r - jd), by omega, ?_⟩
        ext i; fin_cases i <;> simp [r] <;> omega
      · rintro ⟨r, hr, t, ht, rfl⟩
        have hrR : r ≤ R := Nat.lt_succ_iff.mp hr
        have hr1 : r ≤ hi - jd := hrR.trans hR1
        have hr2 : r ≤ 2 * jd := hrR.trans hR2
        have he3_le : (r - jd) + t ≤ r / 2 := by omega
        have h2e3 : 2 * ((r - jd) + t) ≤ r := by omega
        refine ⟨by simp, ?_, ?_⟩
        · simp [grade, Fin.sum_univ_four]; omega
        · simp [jetIdx, Fin.sum_univ_four]; omega
    rw [hpart, Finset.card_biUnion]
    · have hsum_eq :
          (∑ r ∈ Finset.range (R + 1),
              ((Finset.range (r / 2 + 1 - (r - jd))).image fun t =>
                let e3 := (r - jd) + t
                Finsupp.equivFunOnFinite.symm ![0, jd + e3 - r, r - 2 * e3, e3]).card) =
          ∑ r ∈ Finset.range (R + 1), (r / 2 + 1 - (r - jd)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro a b hab
        have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hab
        simp at h3
        omega
      rw [hsum_eq]
      have hle_each (r : ℕ) (hr : r ∈ Finset.range (R + 1)) : r - jd ≤ r / 2 + 1 := by
        have : r ≤ 2 * jd := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega
        omega
      have hadd :
          (∑ r ∈ Finset.range (R + 1), (r / 2 + 1 - (r - jd))) +
            (∑ r ∈ Finset.range (R + 1), (r - jd)) =
          ∑ r ∈ Finset.range (R + 1), (r / 2 + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        exact Nat.sub_add_cancel (hle_each r hr)
      rw [sum_half_succ R, sum_sub_range R jd] at hadd
      exact Nat.eq_sub_of_add_eq hadd
    · intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      obtain ⟨t1, ht1, rfl⟩ := h1
      obtain ⟨t2, ht2, heq⟩ := h2
      have h2' := congrArg (fun f : Fin 4 →₀ ℕ => f 2) heq
      have h3' := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq
      simp at h2' h3'
      omega

theorem card_tailPrefix_4 (jd hi : ℕ) : (tailPrefixFinset 4 jd hi).card = pref4 jd hi := by
  unfold pref4
  by_cases hlt : hi < jd
  · rw [ite_eq_left hlt]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_tailPrefixFinset] at he
    have := jdiff_le_jetIdx e
    rw [grade_eq_add_jdiff, he.1, zero_add] at he
    omega
  · rw [ite_eq_right hlt]
    let m4 := min jd ((hi - jd) / 3)
    have hm4_1 : m4 ≤ jd := min_le_left _ _
    have hm4_2 : m4 ≤ (hi - jd) / 3 := min_le_right _ _
    have hpart :
        tailPrefixFinset 4 jd hi =
          (Finset.range (m4 + 1)).biUnion fun e4 =>
            (tailPrefixFinset 3 (jd - e4) (hi - 4 * e4)).image fun e3 =>
              Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin 4 => e3 i) e4) := by
      ext e
      simp only [mem_tailPrefixFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨h0, hg, hhi⟩
        have hg' : e 0 + e 1 + e 2 + e 3 + e 4 = jd := by
          simpa [grade, Fin.sum_univ_five, add_assoc] using hg
        have hi' : e 1 + 2 * e 2 + 3 * e 3 + 4 * e 4 ≤ hi := by
          simpa [jetIdx, Fin.sum_univ_five, add_assoc] using hhi
        have he4_div : e 4 ≤ (hi - jd) / 3 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]
          omega
        let e3 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => e i.castSucc)
        refine ⟨e 4, by dsimp only [m4]; omega, e3, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · change e (0 : Fin 4).castSucc = 0; exact h0
          · simp [e3, grade, Fin.sum_univ_four]; omega
          · simp [e3, jetIdx, Fin.sum_univ_four]; omega
        · ext i
          refine Fin.lastCases ?_ ?_ i
          · change Fin.snoc (α := fun _ => ℕ) (fun j : Fin 4 => e3 j) (e 4) (Fin.last 4) = e 4
            exact Fin.snoc_last (α := fun _ => ℕ) (e 4) (fun j : Fin 4 => e3 j)
          · intro j; simp [e3]
      · rintro ⟨e4, he4, e3, ⟨h30, h3g, h3hi⟩, rfl⟩
        have he4_le : e4 ≤ jd := by omega
        have h4e4 : 4 * e4 ≤ hi := by
          have h1 : e4 ≤ (hi - jd) / 3 := by omega
          have h2 : 3 * e4 ≤ hi - jd := (Nat.mul_le_mul_left 3 h1).trans (Nat.mul_div_le _ 3)
          omega
        have hlast :
            Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin 4 => e3 i) e4) (Fin.last 4) = e4 :=
          Fin.snoc_last (α := fun _ => ℕ) e4 (fun i : Fin 4 => e3 i)
        have hcast (j : Fin 4) :
            Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin 4 => e3 i) e4) j.castSucc = e3 j :=
          Fin.snoc_castSucc (α := fun _ => ℕ) e4 (fun i : Fin 4 => e3 i) j
        refine ⟨by simp [h30], ?_, ?_⟩
        · unfold grade
          rw [Fin.sum_univ_castSucc, hlast]
          simp_rw [hcast]
          change grade e3 + e4 = jd
          omega
        · unfold jetIdx
          rw [Fin.sum_univ_castSucc, hlast]
          simp_rw [hcast, Fin.val_castSucc, Fin.val_last]
          change jetIdx e3 + 4 * e4 ≤ hi
          omega
    rw [hpart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro e4 _
      rw [Finset.card_image_of_injective, card_tailPrefix_3]
      intro a b hab
      ext i
      have hi_eq := congrArg (fun f : Fin 5 →₀ ℕ => f i.castSucc) hab
      simpa using hi_eq
    · intro a1 _ a2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, heq⟩ := h2
      have h4 := congrArg (fun f : Fin 5 →₀ ℕ => f (Fin.last 4)) heq
      simp at h4
      exact hne h4.symm

theorem B0_eq_fast2 (m B J : ℕ) : B0 2 m B J = B0OfPref 2 pref2 m B J :=
  B0_eq_B0OfPref card_tailPrefix_2 m B J

theorem B0_eq_fast3 (m B J : ℕ) : B0 3 m B J = B0OfPref 3 pref3 m B J :=
  B0_eq_B0OfPref card_tailPrefix_3 m B J

theorem B0_eq_fast4 (m B J : ℕ) : B0 4 m B J = B0OfPref 4 pref4 m B J :=
  B0_eq_B0OfPref card_tailPrefix_4 m B J

/-! ### 9. Faster Euler block counts -/

/-- Fast structural evaluator for `B0OfPref` avoiding `Finset.range` list construction. -/
def B0Fast (D : ℕ) (pf : ℕ → ℕ → ℕ) (m B J : ℕ) : ℕ :=
  sumRangeFast
    (fun s =>
      sumRangeFast
        (fun k =>
          let lo := J - k
          let hiBase := m + J - 1 - k
          let dom := sumRangeFast (fun jd => pf jd J - prefLt pf jd lo) (s + 1)
          let targ :=
            sumRangeFast
              (fun a0 => pf (s - a0) (hiBase - (D + 1) * a0) - prefLt pf (s - a0) lo)
              (min s ((hiBase - lo) / (D + 1)) + 1)
          min dom targ)
        (m + J - s))
    (B + 1)

theorem B0Fast_eq_B0OfPref (D : ℕ) (pf : ℕ → ℕ → ℕ) (m B J : ℕ) :
    B0Fast D pf m B J = B0OfPref D pf m B J := by
  unfold B0Fast B0OfPref
  rw [sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro s _
  rw [sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro k _
  simp only [sumRangeFast_eq]

/-- `O(1)` closed form for `∑ jd ∈ range (s + 1), pref2 jd hi`. -/
def sumPref2 (s hi : ℕ) : ℕ :=
  let u := min s hi
  let m := min u (hi / 2)
  let s1 := (m + 1) * (m + 2) / 2
  let k := u - m
  let s2 := k * (hi + 1) - k * (2 * m + k + 1) / 2
  s1 + s2

private theorem sumPref2_eq (s hi : ℕ) :
    sumPref2 s hi = ∑ jd ∈ Finset.range (s + 1), pref2 jd hi := by
  induction s with
  | zero =>
    unfold sumPref2 pref2
    simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold sumPref2 pref2
    dsimp only
    by_cases hhi : hi < s + 1
    · rw [ite_eq_left hhi, add_zero]
      have hmin1 : min (s + 1) hi = hi := min_eq_right (by omega)
      have hmin2 : min s hi = hi := min_eq_right (by omega)
      rw [hmin1, hmin2]
    · rw [ite_eq_right hhi]
      have hmin1 : min (s + 1) hi = s + 1 := min_eq_left (by omega)
      have hmin2 : min s hi = s := min_eq_left (by omega)
      rw [hmin1, hmin2]
      by_cases hhalf : s + 1 ≤ hi / 2
      · have hm1 : min (s + 1) (hi / 2) = s + 1 := min_eq_left hhalf
        have hm2 : min s (hi / 2) = s := min_eq_left (by omega)
        have h2s : min hi (2 * (s + 1)) = 2 * (s + 1) := min_eq_right (by omega)
        rw [hm1, hm2, h2s]
        have hz1 : s + 1 - (s + 1) = 0 := Nat.sub_self _
        have hz2 : s - s = 0 := Nat.sub_self _
        rw [hz1, hz2]
        simp only [zero_mul, Nat.zero_div, Nat.sub_zero, add_zero]
        have hd1 : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
        have hd2 : 2 ∣ (s + 1 + 1) * (s + 1 + 2) := (Nat.even_mul_succ_self (s + 1 + 1)).two_dvd
        have heq : 2 * ((s + 1 + 1) * (s + 1 + 2) / 2) =
            2 * ((s + 1) * (s + 2) / 2 + (2 * (s + 1) + 1 - (s + 1))) := by
          conv_lhs => rw [Nat.mul_div_cancel' hd2]
          conv_rhs => rw [Nat.mul_add, Nat.mul_div_cancel' hd1]
          have hsub : 2 * (s + 1) + 1 - (s + 1) = s + 2 := by omega
          rw [hsub]
          ring
        omega
      · have hm1 : min (s + 1) (hi / 2) = hi / 2 := min_eq_right (by omega)
        have hm2 : min s (hi / 2) = hi / 2 := min_eq_right (by omega)
        have h2s : min hi (2 * (s + 1)) = hi := min_eq_left (by omega)
        rw [hm1, hm2, h2s]
        set m := hi / 2
        set k := s - m
        have hk1 : s + 1 - m = k + 1 := by omega
        change (m + 1) * (m + 2) / 2 +
            ((s + 1 - m) * (hi + 1) - (s + 1 - m) * (2 * m + (s + 1 - m) + 1) / 2) =
          (m + 1) * (m + 2) / 2 +
            (k * (hi + 1) - k * (2 * m + k + 1) / 2) + (hi + 1 - (s + 1))
        rw [hk1]
        conv_rhs => rw [add_assoc]
        congr 1
        have hpar1 : 2 ∣ k * (2 * m + k + 1) := by
          rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (2 * m + (t + t) + 1), by ring⟩
          · rw [ht]; exact ⟨(2 * t + 1) * (m + t + 1), by ring⟩
        have hpar2 : 2 ∣ (k + 1) * (2 * m + (k + 1) + 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (2 * m + (t + t) + 1), by ring⟩
          · rw [ht]; exact ⟨(2 * t + 1) * (m + t + 1), by ring⟩
        have hstep : (k + 1) * (2 * m + (k + 1) + 1) / 2 =
            k * (2 * m + k + 1) / 2 + (s + 1) := by
          have h2 : 2 * ((k + 1) * (2 * m + (k + 1) + 1) / 2) =
              2 * (k * (2 * m + k + 1) / 2 + (s + 1)) := by
            conv_lhs => rw [Nat.mul_div_cancel' hpar2]
            conv_rhs => rw [Nat.mul_add, Nat.mul_div_cancel' hpar1]
            have hks : k + m = s := by omega
            nlinarith
          omega
        have hle1 : k * (2 * m + k + 1) / 2 ≤ k * (hi + 1) := by
          have : k * (2 * m + k + 1) ≤ 2 * (k * (hi + 1)) := by
            have : 2 * m + k + 1 ≤ 2 * (hi + 1) := by omega
            calc
              k * (2 * m + k + 1) ≤ k * (2 * (hi + 1)) := Nat.mul_le_mul_left k this
              _ = 2 * (k * (hi + 1)) := by ring
          omega
        have hle2 : s + 1 ≤ hi + 1 := by omega
        rw [hstep, Nat.add_mul, one_mul]
        omega

/-- Ultra-fast pure-kernel `D = 2` rank evaluator (`sumPref2` inside `dom`). -/
def B0Fast2 (m B J : ℕ) : ℕ :=
  sumRangeFast
    (fun s =>
      sumRangeFast
        (fun k =>
          let lo := J - k
          let hiBase := m + J - 1 - k
          let dom := sumPref2 s J - (if lo = 0 then 0 else sumPref2 s (lo - 1))
          let targ :=
            sumRangeFast
              (fun a0 => pref2 (s - a0) (hiBase - 3 * a0) - prefLt pref2 (s - a0) lo)
              (min s ((hiBase - lo) / 3) + 1)
          min dom targ)
        (m + J - s))
    (B + 1)

private theorem pref2_mono {jd a b : ℕ} (h : a ≤ b) : pref2 jd a ≤ pref2 jd b := by
  unfold pref2
  split_ifs <;> omega

theorem B0_2_eq_B0Fast2 (m B J : ℕ) : B0 2 m B J = B0Fast2 m B J := by
  rw [B0_eq_fast2, ← B0Fast_eq_B0OfPref]
  unfold B0Fast B0Fast2
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro s _
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  congr 1
  rw [sumRangeFast_eq, sumPref2_eq]
  by_cases h0 : J - k = 0
  · simp [h0, prefLt]
  · simp only [ite_eq_right h0, prefLt, sumPref2_eq]
    have hle : ∀ jd ∈ Finset.range (s + 1), pref2 jd (J - k - 1) ≤ pref2 jd J := fun jd _ =>
      pref2_mono (by omega)
    have hadd :
        (∑ jd ∈ Finset.range (s + 1), (pref2 jd J - pref2 jd (J - k - 1))) +
          (∑ jd ∈ Finset.range (s + 1), pref2 jd (J - k - 1)) =
        ∑ jd ∈ Finset.range (s + 1), pref2 jd J := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro jd hjd
      exact Nat.sub_add_cancel (hle jd hjd)
    omega

/-- `O(1)` closed form for `∑ a0 ∈ range n, pref2 (s - a0) (hiBase - 3 * a0)` when `n ≤ s + 1`. -/
def sumPref2Diag (s hiBase n : ℕ) : ℕ :=
  if n = 0 ∨ hiBase < s then 0
  else
    let U := min (n - 1) ((hiBase - s) / 2)
    let k1 := if hiBase ≤ 2 * s then 0 else min (U + 1) (hiBase - 2 * s)
    let sum1 := k1 * (s + 1) - k1 * (k1 - 1) / 2
    let k2 := U + 1 - k1
    let sum2 := k2 * (hiBase - s + 1) - k2 * (k1 + U)
    sum1 + sum2

private theorem sumPref2Diag_eq (s hiBase n : ℕ) (hn : n ≤ s + 1)
    (h3 : ∀ a0 < n, 3 * a0 ≤ hiBase) :
    sumPref2Diag s hiBase n = ∑ a0 ∈ Finset.range n, pref2 (s - a0) (hiBase - 3 * a0) := by
  induction n with
  | zero => simp [sumPref2Diag]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (by omega) (fun a0 ha => h3 a0 (by omega))]
    have h3n : 3 * n ≤ hiBase := h3 n (Nat.lt_succ_self n)
    unfold sumPref2Diag
    by_cases hhs : hiBase < s
    · have hlt : hiBase - 3 * n < s - n := by omega
      simp [hhs, pref2, hlt]
    · have hne : ¬ (n + 1 = 0 ∨ hiBase < s) := by omega
      rw [ite_eq_right hne]
      dsimp only
      by_cases hn0 : n = 0
      · subst hn0
        simp only [true_or, ↓reduceIte, zero_add, Nat.sub_self, Nat.zero_min,
          Nat.mul_zero, Nat.sub_zero]
        unfold pref2
        rw [ite_eq_right hhs]
        by_cases h2 : hiBase ≤ 2 * s
        · rw [ite_eq_left h2]
          have hmin : min hiBase (2 * s) = hiBase := min_eq_left h2
          rw [hmin]
          omega
        · rw [ite_eq_right h2]
          have hmin : min hiBase (2 * s) = 2 * s := min_eq_right (by omega)
          have hmin1 : min 1 (hiBase - 2 * s) = 1 := min_eq_left (by omega)
          rw [hmin, hmin1]
          omega
      · have hne0 : ¬ (n = 0 ∨ hiBase < s) := by omega
        rw [ite_eq_right hne0]
        set M := (hiBase - s) / 2 with hMdef
        by_cases hnM : M < n
        · have hmin1 : min (n + 1 - 1) M = M := by
            rw [Nat.add_sub_cancel]; exact min_eq_right (by omega)
          have hmin0 : min (n - 1) M = M := min_eq_right (by omega)
          rw [hmin1, hmin0]
          have hlt : hiBase - 3 * n < s - n := by omega
          have hz : pref2 (s - n) (hiBase - 3 * n) = 0 := by
            unfold pref2; exact ite_eq_left hlt
          rw [hz, add_zero]
        · have hmin1 : min (n + 1 - 1) M = n := by
            rw [Nat.add_sub_cancel]; exact min_eq_left (by omega)
          have hmin0 : min (n - 1) M = n - 1 := min_eq_left (by omega)
          rw [hmin1, hmin0, Nat.sub_add_cancel (by omega : 1 ≤ n)]
          have hge : s - n ≤ hiBase - 3 * n := by omega
          have hp : pref2 (s - n) (hiBase - 3 * n) =
              min (hiBase - 3 * n) (2 * (s - n)) + 1 - (s - n) := by
            unfold pref2; exact ite_eq_right (by omega)
          rw [hp]
          obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          by_cases h2 : hiBase ≤ 2 * s
          · simp only [ite_eq_left h2, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, zero_add]
            have hmin_p : min (hiBase - 3 * (q + 1)) (2 * (s - (q + 1))) = hiBase - 3 * (q + 1) :=
              min_eq_left (by omega)
            rw [hmin_p]
            have h1 : (q + 1 + 1) * (hiBase - s + 1) =
                (q + 1) * (hiBase - s + 1) + (hiBase - s + 1) := by ring
            have h2' : (q + 1 + 1) * (q + 1) = (q + 1) * q + 2 * (q + 1) := by ring
            have hle_a : (q + 1) * q ≤ (q + 1) * (hiBase - s + 1) :=
              Nat.mul_le_mul_left (q + 1) (by omega)
            have hle_b : (q + 1 + 1) * (q + 1) ≤ (q + 1 + 1) * (hiBase - s + 1) :=
              Nat.mul_le_mul_left (q + 1 + 1) (by omega)
            omega
          · simp only [ite_eq_right h2]
            set d := hiBase - 2 * s with hddef
            by_cases hnd : q + 1 + 1 ≤ d
            · have hm1 : min (q + 1 + 1) d = q + 1 + 1 := min_eq_left hnd
              have hm0 : min (q + 1) d = q + 1 := min_eq_left (by omega)
              rw [hm1, hm0, Nat.sub_self, Nat.sub_self]
              simp only [Nat.zero_mul, Nat.sub_zero, add_zero, Nat.add_sub_cancel]
              have hmin_p : min (hiBase - 3 * (q + 1)) (2 * (s - (q + 1))) = 2 * (s - (q + 1)) :=
                min_eq_right (by omega)
              rw [hmin_p]
              have hd1 : 2 ∣ (q + 1 + 1) * (q + 1) := by
                have := (Nat.even_mul_succ_self (q + 1)).two_dvd
                rwa [Nat.mul_comm] at this
              have hd0 : 2 ∣ (q + 1) * q := by
                rw [Nat.mul_comm]
                exact (Nat.even_mul_succ_self q).two_dvd
              have hstep : (q + 1 + 1) * (q + 1) / 2 = (q + 1) * q / 2 + (q + 1) := by
                have h2eq : 2 * ((q + 1 + 1) * (q + 1) / 2) = 2 * ((q + 1) * q / 2 + (q + 1)) := by
                  conv_lhs => rw [Nat.mul_div_cancel' hd1]
                  conv_rhs => rw [Nat.mul_add, Nat.mul_div_cancel' hd0]
                  ring
                omega
              have hle0 : (q + 1) * q / 2 ≤ (q + 1) * (s + 1) := by
                have hqle : q ≤ 2 * (s + 1) := by omega
                have hmul : (q + 1) * q ≤ (q + 1) * (2 * (s + 1)) :=
                  Nat.mul_le_mul_left (q + 1) hqle
                have hmul2 : (q + 1) * (2 * (s + 1)) = 2 * ((q + 1) * (s + 1)) := by ring
                omega
              have hle1 : (q + 1 + 1) * (q + 1) / 2 ≤ (q + 1 + 1) * (s + 1) := by
                have hqle : q + 1 ≤ 2 * (s + 1) := by omega
                have hmul : (q + 1 + 1) * (q + 1) ≤ (q + 1 + 1) * (2 * (s + 1)) :=
                  Nat.mul_le_mul_left (q + 1 + 1) hqle
                have hmul2 : (q + 1 + 1) * (2 * (s + 1)) = 2 * ((q + 1 + 1) * (s + 1)) := by ring
                omega
              rw [hstep, Nat.add_mul, one_mul]
              omega
            · have hm1 : min (q + 1 + 1) d = d := min_eq_right (by omega)
              have hm0 : min (q + 1) d = d := min_eq_right (by omega)
              rw [hm1, hm0]
              have hmin_p : min (hiBase - 3 * (q + 1)) (2 * (s - (q + 1))) = hiBase - 3 * (q + 1) :=
                min_eq_left (by omega)
              rw [hmin_p]
              have hk : q + 1 + 1 - d = (q + 1 - d) + 1 := by omega
              rw [hk]
              set k := q + 1 - d with hkdef
              have hstep2 : (k + 1) * (d + (q + 1)) = k * (d + q) + 2 * (q + 1) := by
                have hdn : d + k = q + 1 := by omega
                nlinarith
              have hle0 : k * (d + q) ≤ k * (hiBase - s + 1) :=
                Nat.mul_le_mul_left k (by omega)
              have hle1 : (k + 1) * (d + (q + 1)) ≤ (k + 1) * (hiBase - s + 1) :=
                Nat.mul_le_mul_left (k + 1) (by omega)
              rw [hstep2, Nat.add_mul, one_mul]
              omega

/-- `O(1)` closed form for the `D = 2` target cardinality in block `(s, k)`. -/
def targ2O1 (s hiBase lo : ℕ) : ℕ :=
  let n := min s ((hiBase - lo) / 3) + 1
  let pos := sumPref2Diag s hiBase n
  let neg :=
    if lo = 0 then 0
    else sumPref2 s (lo - 1) - (if s < n then 0 else sumPref2 (s - n) (lo - 1))
  pos - neg

private theorem sum_pref2_tail (s n hi : ℕ) (hn : n ≤ s + 1) :
    ∑ a0 ∈ Finset.range n, pref2 (s - a0) hi =
      sumPref2 s hi - (if s < n then 0 else sumPref2 (s - n) hi) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    by_cases hsn : s < n + 1
    · have hns : n = s := by omega
      subst hns
      simp only [Nat.lt_succ_self, ↓reduceIte, Nat.sub_zero, Nat.sub_self]
      have hnot : ¬ (n < n) := Nat.lt_irrefl n
      rw [ite_eq_right hnot, sumPref2_eq, sumPref2_eq]
      simp only [Finset.sum_range_one, zero_add]
      have hle : pref2 0 hi ≤ ∑ jd ∈ Finset.range (n + 1), pref2 jd hi :=
        Finset.single_le_sum (f := fun jd => pref2 jd hi) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.succ_pos n))
      omega
    · have hnot0 : ¬ (s < n) := by omega
      rw [ite_eq_right hsn, ite_eq_right hnot0, sumPref2_eq, sumPref2_eq, sumPref2_eq]
      have hsucc : s - n = (s - (n + 1)) + 1 := by omega
      have hsplit :
          ∑ jd ∈ Finset.range (s - n + 1), pref2 jd hi =
            (∑ jd ∈ Finset.range (s - (n + 1) + 1), pref2 jd hi) + pref2 (s - n) hi := by
        rw [Finset.sum_range_succ, hsucc]
      have hle1 : ∑ jd ∈ Finset.range (s - n + 1), pref2 jd hi ≤
          ∑ jd ∈ Finset.range (s + 1), pref2 jd hi :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega

private theorem targ2O1_eq (s hiBase lo : ℕ) (hlo : lo ≤ hiBase) :
    targ2O1 s hiBase lo =
      ∑ a0 ∈ Finset.range (min s ((hiBase - lo) / 3) + 1),
        (pref2 (s - a0) (hiBase - 3 * a0) - prefLt pref2 (s - a0) lo) := by
  set n := min s ((hiBase - lo) / 3) + 1 with hndef
  have hn : n ≤ s + 1 := by dsimp only [n]; omega
  have h3 : ∀ a0 < n, 3 * a0 ≤ hiBase := by
    intro a0 ha0
    have ha_div : a0 ≤ (hiBase - lo) / 3 := by dsimp only [n] at ha0; omega
    have h3a : 3 * a0 ≤ hiBase - lo :=
      (Nat.mul_le_mul_left 3 ha_div).trans (Nat.mul_div_le _ 3)
    omega
  have hle_each : ∀ a0 ∈ Finset.range n,
      prefLt pref2 (s - a0) lo ≤ pref2 (s - a0) (hiBase - 3 * a0) := by
    intro a0 ha0
    unfold prefLt
    by_cases h0 : lo = 0
    · simp [h0]
    · rw [ite_eq_right h0]
      have ha_div : a0 ≤ (hiBase - lo) / 3 := by
        have := Finset.mem_range.mp ha0; dsimp only [n] at this; omega
      have h3a : 3 * a0 ≤ hiBase - lo :=
        (Nat.mul_le_mul_left 3 ha_div).trans (Nat.mul_div_le _ 3)
      exact pref2_mono (by omega)
  have hadd :
      (∑ a0 ∈ Finset.range n, (pref2 (s - a0) (hiBase - 3 * a0) - prefLt pref2 (s - a0) lo)) +
        (∑ a0 ∈ Finset.range n, prefLt pref2 (s - a0) lo) =
      ∑ a0 ∈ Finset.range n, pref2 (s - a0) (hiBase - 3 * a0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a0 ha0
    exact Nat.sub_add_cancel (hle_each a0 ha0)
  have hpos : sumPref2Diag s hiBase n =
      ∑ a0 ∈ Finset.range n, pref2 (s - a0) (hiBase - 3 * a0) :=
    sumPref2Diag_eq s hiBase n hn h3
  have hneg :
      (if lo = 0 then 0 else sumPref2 s (lo - 1) - (if s < n then 0 else sumPref2 (s - n) (lo - 1))) =
        ∑ a0 ∈ Finset.range n, prefLt pref2 (s - a0) lo := by
    by_cases h0 : lo = 0
    · simp [h0, prefLt]
    · rw [ite_eq_right h0, ← sum_pref2_tail s n (lo - 1) hn]
      apply Finset.sum_congr rfl
      intro a0 _
      simp [prefLt, h0]
  unfold targ2O1
  dsimp only
  rw [← hndef, hpos, hneg]
  omega

/-- `O(B * (m + J))` exact pure-kernel evaluator for `B0 2 m B J` (zero inner loops!). -/
def B0Fast2O1 (m B J : ℕ) : ℕ :=
  sumRangeFast
    (fun s =>
      let domJ := sumPref2 s J
      sumRangeFast
        (fun k =>
          let lo := J - k
          let hiBase := m + J - 1 - k
          let dom := domJ - (if lo = 0 then 0 else sumPref2 s (lo - 1))
          let targ := if m = 0 then 0 else targ2O1 s hiBase lo
          min dom targ)
        (m + J - s))
    (B + 1)

theorem B0_2_eq_B0Fast2O1 (m B J : ℕ) : B0 2 m B J = B0Fast2O1 m B J := by
  rw [B0_2_eq_B0Fast2]
  unfold B0Fast2 B0Fast2O1
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro s _
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  congr 1
  rw [sumRangeFast_eq]
  by_cases hm0 : m = 0
  · subst hm0
    rw [ite_eq_left rfl]
    apply Finset.sum_eq_zero
    intro a0 _
    have hlt : k < J - s := by simpa using Finset.mem_range.mp hk
    have hlo_pos : 1 ≤ J - k := by omega
    have hle : pref2 (s - a0) (0 + J - 1 - k - 3 * a0) ≤ prefLt pref2 (s - a0) (J - k) := by
      unfold prefLt
      rw [ite_eq_right (by omega : J - k ≠ 0)]
      exact pref2_mono (by omega)
    omega
  · rw [ite_eq_right hm0]
    exact (targ2O1_eq s (m + J - 1 - k) (J - k) (by omega)).symm

/-- `O(B * (J + tail))` cutpoint upper bound for `B0 2 m B J`, collapsing `k ∈ [J, cut s)`
to a single multiplication `(cut s - J) * sumPref2 s J`. -/
def B0Cut2 (m B J : ℕ) (cut : ℕ → ℕ) : ℕ :=
  sumRangeFast
    (fun s =>
      let Kmax := m + J - s
      let c := min (cut s) Kmax
      let c0 := min c J
      let domJ := sumPref2 s J
      let part1 :=
        sumRangeFast (fun k => domJ - (if J - k = 0 then 0 else sumPref2 s (J - k - 1))) c0
      let part2 := (c - c0) * domJ
      let part3 :=
        sumRangeFast
          (fun t =>
            let k := c + t
            if m = 0 then 0 else targ2O1 s (m + J - 1 - k) (J - k))
          (Kmax - c)
      part1 + part2 + part3)
    (B + 1)

theorem B0_2_le_B0Cut2 (m B J : ℕ) (cut : ℕ → ℕ) :
    B0 2 m B J ≤ B0Cut2 m B J cut := by
  rw [B0_2_eq_B0Fast2O1]
  unfold B0Fast2O1 B0Cut2
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_le_sum
  intro s _
  dsimp only
  set Kmax := m + J - s
  set c := min (cut s) Kmax
  set c0 := min c J
  have hcK : c ≤ Kmax := min_le_right _ _
  have hc0c : c0 ≤ c := min_le_left _ _
  have hc0J : c0 ≤ J := min_le_right _ _
  rw [sumRangeFast_eq, sumRangeFast_eq, sumRangeFast_eq]
  have hsplit1 : Kmax = c + (Kmax - c) := by omega
  have hsplit2 : c = c0 + (c - c0) := by omega
  let fDom := fun k => sumPref2 s J - (if J - k = 0 then 0 else sumPref2 s (J - k - 1))
  let fTarg := fun k => if m = 0 then 0 else targ2O1 s (m + J - 1 - k) (J - k)
  change (∑ k ∈ Finset.range Kmax, min (fDom k) (fTarg k)) ≤
    (∑ k ∈ Finset.range c0, fDom k) + (c - c0) * sumPref2 s J +
      ∑ t ∈ Finset.range (Kmax - c), fTarg (c + t)
  conv_lhs => rw [hsplit1, Finset.sum_range_add]
  have hleft :
      ∑ k ∈ Finset.range c, min (fDom k) (fTarg k) ≤
        (∑ k ∈ Finset.range c0, fDom k) + (c - c0) * sumPref2 s J := by
    calc
      ∑ k ∈ Finset.range c, min (fDom k) (fTarg k)
          ≤ ∑ k ∈ Finset.range c, fDom k := Finset.sum_le_sum fun k _ => min_le_left _ _
      _ = (∑ k ∈ Finset.range c0, fDom k) + ∑ t ∈ Finset.range (c - c0), fDom (c0 + t) := by
          conv_lhs => rw [hsplit2, Finset.sum_range_add]
      _ = (∑ k ∈ Finset.range c0, fDom k) + (c - c0) * sumPref2 s J := by
          congr 1
          have hconst : ∀ t ∈ Finset.range (c - c0), fDom (c0 + t) = sumPref2 s J := by
            intro t ht
            have hlt : t < c - c0 := Finset.mem_range.mp ht
            have hJle : J ≤ c0 + t := by
              by_cases hcJ : c ≤ J
              · have : c0 = c := min_eq_left hcJ; omega
              · have : c0 = J := min_eq_right (by omega); omega
            simp [fDom, Nat.sub_eq_zero_of_le hJle]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hright :
      ∑ t ∈ Finset.range (Kmax - c), min (fDom (c + t)) (fTarg (c + t)) ≤
        ∑ t ∈ Finset.range (Kmax - c), fTarg (c + t) :=
    Finset.sum_le_sum fun t _ => min_le_right _ _
  exact Nat.add_le_add hleft hright

end ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank
