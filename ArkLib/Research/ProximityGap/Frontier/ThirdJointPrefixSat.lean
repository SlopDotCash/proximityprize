/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixCount

/-! # Pure-`ℕ` saturated fast evaluator for `ThirdJointPrefixCount.row`

When `n ≥ m` (which holds uniformly across the entire rate `1/8` and `1/16`
production prefixes since `h - W ≥ m`), the scalar-prefix length `n` never
truncates `slice m n a q`. Factoring out the saturated region (`q + 1 ≥ pCut`
and `a ≥ aCut`) and simplifying `progression m 4 p₁` to `p₁ * m - 2 * p₁ * (p₁ - 1)`
cuts kernel evaluation work substantially with zero `Int` or list overhead.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSat
open Finset ThirdJointPrefixArithmetic ThirdJointPrefixCount ThirdOrderAllWidthLists

/-- Fast pure-`ℕ` evaluation of `slice m m a q` with saturated shortcut. -/
def sliceFast (m pCut aCut satVal a q : ℕ) : ℕ :=
  if pCut ≤ q + 1 ∧ aCut ≤ a then satVal
  else
    let p := min (q + 1) (a / 3 + 1)
    let p1 := min p pCut
    let t1 := p1 * m - 2 * p1 * (p1 - 1)
    let r := min (m - p) (a + 1 - 2 * q - p)
    let t2 :=
      if m ≤ 2 * p + 2 * q then 0
      else
        let r1 := min r ((m - 2 * p - 2 * q + 1) / 2)
        r1 * (m - 2 * p - 2 * q) - r1 * (r1 - 1)
    if m ≤ p + r + a then t1 + t2
    else
      let s := min (m - p - r) (m - p - r - a)
      t1 + t2 + (s * (m - p - r - a) - s * (s - 1) / 2)

private theorem prog_sat (m d n : ℕ) (hd : 0 < d) :
    progression m d n = progression m d (min n ((m + d - 1) / d)) := by
  unfold progression
  simp only [min_assoc, min_self]

private theorem prog4_eq (m p : ℕ) :
    let p1 := min p ((m + 3) / 4)
    progression m 4 p = p1 * m - 2 * p1 * (p1 - 1) := by
  dsimp only
  unfold progression
  have hq : min p ((m + 4 - 1) / 4) = min p ((m + 3) / 4) := by congr 2
  dsimp only
  rw [hq]
  set p1 := min p ((m + 3) / 4)
  have hdvd : 2 ∣ p1 * (p1 - 1) := (Nat.even_mul_pred_self p1).two_dvd
  have h4 : 4 * (p1 * (p1 - 1) / 2) = 2 * p1 * (p1 - 1) := by
    have := Nat.mul_div_cancel' hdvd
    calc 4 * (p1 * (p1 - 1) / 2)
        = 2 * (2 * (p1 * (p1 - 1) / 2)) := by ring
      _ = 2 * (p1 * (p1 - 1)) := by rw [this]
      _ = 2 * p1 * (p1 - 1) := by ring
  rw [h4]

private theorem prog2_eq (M r : ℕ) :
    let r1 := min r ((M + 1) / 2)
    progression M 2 r = r1 * M - r1 * (r1 - 1) := by
  dsimp only
  unfold progression
  have hq : min r ((M + 2 - 1) / 2) = min r ((M + 1) / 2) := by congr 2
  dsimp only
  rw [hq]
  set r1 := min r ((M + 1) / 2)
  have hdvd : 2 ∣ r1 * (r1 - 1) := (Nat.even_mul_pred_self r1).two_dvd
  rw [Nat.mul_div_cancel' hdvd]

private theorem prog1_eq (M s : ℕ) :
    let s1 := min s M
    progression M 1 s = s1 * M - s1 * (s1 - 1) / 2 := by
  dsimp only
  unfold progression
  have hq : min s ((M + 1 - 1) / 1) = min s M := by congr 1; omega
  dsimp only
  rw [hq, Nat.one_mul]

private theorem prog_zero_of_le {m d n : ℕ} (hd : 0 < d) (hm : m = 0) :
    progression m d n = 0 := by
  subst hm
  unfold progression
  have hq : (d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
  simp [hq]

theorem sliceFast_eq (m n pCut aCut satVal a q : ℕ)
    (hmn : m ≤ n)
    (hpCut : pCut = (m + 3) / 4)
    (ha1 : 3 * (pCut - 1) ≤ aCut)
    (ha2 : m ≤ aCut + pCut)
    (h4m : m ≤ 4 * pCut - 2)
    (hsat : satVal = progression m 4 pCut) :
    ThirdJointPrefixArithmetic.slice m n a q = sliceFast m pCut aCut satVal a q := by
  have hslice_m : ThirdJointPrefixArithmetic.slice m n a q =
      ThirdJointPrefixArithmetic.slice m m a q := by
    unfold ThirdJointPrefixArithmetic.slice
    set pn := min n (min (q + 1) (a / 3 + 1))
    set pm := min m (min (q + 1) (a / 3 + 1))
    have hpm : min pn ((m + 3) / 4) = min pm ((m + 3) / 4) := by
      dsimp [pn, pm]
      have hcut : (m + 3) / 4 ≤ m := by omega
      omega
    have ht1 : progression m 4 pn = progression m 4 pm := by
      rw [prog_sat m 4 pn (by decide), prog_sat m 4 pm (by decide)]
      have h1 : (m + 4 - 1) / 4 = (m + 3) / 4 := by omega
      rw [h1, hpm]
    by_cases hpm_eq : pn = pm
    · dsimp only
      rw [ht1, hpm_eq]
      set rn := min (n - pm) (a + 1 - 2 * q - pm)
      set rm := min (m - pm) (a + 1 - 2 * q - pm)
      have ht2 : progression (m - 2 * pm - 2 * q) 2 rn =
          progression (m - 2 * pm - 2 * q) 2 rm := by
        rw [prog_sat _ 2 rn (by decide), prog_sat _ 2 rm (by decide)]
        congr 1; dsimp [rn, rm]; omega
      have ht3 : progression (m - pm - rn - a) 1 (n - pm - rn) =
          progression (m - pm - rm - a) 1 (m - pm - rm) := by
        by_cases hrm : rm = rn
        · rw [← hrm, prog_sat _ 1 (n - pm - rm) (by decide), prog_sat _ 1 (m - pm - rm) (by decide)]
          congr 1; omega
        · have h0 : m - pm - rm - a = 0 := by dsimp [rn, rm] at *; omega
          have h0' : m - pm - rn - a = 0 := by omega
          rw [h0, h0', prog_zero_of_le (by decide) rfl, prog_zero_of_le (by decide) rfl]
      rw [ht2, ht3]
    · have hmlt : m < min (q + 1) (a / 3 + 1) := by dsimp [pn, pm] at *; omega
      have hpm_m : pm = m := by dsimp [pm]; omega
      have hpn_ge : m ≤ pn := by dsimp [pn]; omega
      have h2_0 : m - 2 * pm - 2 * q = 0 := by omega
      have h2_0' : m - 2 * pn - 2 * q = 0 := by omega
      have h3_0 : m - pm - min (m - pm) (a + 1 - 2 * q - pm) - a = 0 := by omega
      have h3_0' : m - pn - min (n - pn) (a + 1 - 2 * q - pn) - a = 0 := by omega
      dsimp only
      rw [ht1, h2_0, h2_0', h3_0, h3_0',
          prog_zero_of_le (by decide) rfl, prog_zero_of_le (by decide) rfl,
          prog_zero_of_le (by decide) rfl, prog_zero_of_le (by decide) rfl]
  rw [hslice_m]
  unfold sliceFast ThirdJointPrefixArithmetic.slice
  by_cases hs : pCut ≤ q + 1 ∧ aCut ≤ a
  · rw [ite_eq_left hs]
    have ha3 : pCut ≤ a / 3 + 1 := by omega
    have hp_cut : min (min m (min (q + 1) (a / 3 + 1))) ((m + 3) / 4) =
        min pCut ((m + 3) / 4) := by omega
    have ht1 : progression m 4 (min m (min (q + 1) (a / 3 + 1))) = satVal := by
      rw [hsat, prog_sat m 4 _ (by decide), prog_sat m 4 pCut (by decide)]
      have h1 : (m + 4 - 1) / 4 = (m + 3) / 4 := by omega
      rw [h1, hp_cut]
    have h2 : m - 2 * min m (min (q + 1) (a / 3 + 1)) - 2 * q = 0 := by omega
    have h3 : m - min m (min (q + 1) (a / 3 + 1)) -
        min (m - min m (min (q + 1) (a / 3 + 1)))
          (a + 1 - 2 * q - min m (min (q + 1) (a / 3 + 1))) - a = 0 := by omega
    dsimp only
    rw [ht1, h2, h3, prog_zero_of_le (by decide) rfl, prog_zero_of_le (by decide) rfl]
    simp only [Nat.add_zero]
  · rw [ite_eq_right hs]
    set p := min (q + 1) (a / 3 + 1)
    set pm := min m p
    have ht1 : progression m 4 pm = min p pCut * m - 2 * min p pCut * (min p pCut - 1) := by
      rw [prog4_eq m pm]
      have he : min pm ((m + 3) / 4) = min p pCut := by dsimp [pm]; omega
      rw [he]
    have hpm_case : ∀ (_ : ¬ (m ≤ p + min (m - p) (a + 1 - 2 * q - p) + a)), pm = p := by
      intro hlt; dsimp [pm]; omega
    by_cases h3 : m ≤ p + min (m - p) (a + 1 - 2 * q - p) + a
    · rw [ite_eq_left h3]
      have h3m : m - pm - min (m - pm) (a + 1 - 2 * q - pm) - a = 0 := by
        dsimp [pm]
        by_cases hpm : p ≤ m
        · rw [min_eq_right hpm]; omega
        · rw [min_eq_left (by omega : m ≤ p)]
          simp only [Nat.sub_self, Nat.min_eq_left (Nat.zero_le _), Nat.zero_sub]
      by_cases h2 : m ≤ 2 * p + 2 * q
      · rw [ite_eq_left h2]
        have h2m : m - 2 * pm - 2 * q = 0 := by
          dsimp [pm]
          by_cases hpm : p ≤ m
          · rw [min_eq_right hpm]; omega
          · rw [min_eq_left (by omega : m ≤ p)]; omega
        dsimp only
        rw [ht1, h2m, h3m, prog_zero_of_le (by decide) rfl, prog_zero_of_le (by decide) rfl]
      · rw [ite_eq_right h2]
        have hpm_eq : pm = p := by dsimp [pm]; omega
        dsimp only
        rw [hpm_eq] at ht1 h3m ⊢
        rw [ht1, prog2_eq (m - 2 * p - 2 * q) _, h3m, prog_zero_of_le (by decide) rfl, Nat.add_zero]
    · rw [ite_eq_right h3]
      have hpm_eq : pm = p := hpm_case h3
      dsimp only
      rw [hpm_eq] at ht1 ⊢
      by_cases h2 : m ≤ 2 * p + 2 * q
      · rw [ite_eq_left h2]
        have h2m : m - 2 * p - 2 * q = 0 := by omega
        rw [ht1, h2m, prog_zero_of_le (by decide) rfl,
            prog1_eq (m - p - min (m - p) (a + 1 - 2 * q - p) - a) _]
      · rw [ite_eq_right h2, ht1, prog2_eq (m - 2 * p - 2 * q) _,
            prog1_eq (m - p - min (m - p) (a + 1 - 2 * q - p) - a) _]

/-- Fast row evaluator with saturated `slice` shortcut. -/
def rowFast (m W K pCut aCut satVal l : ℕ) : ℕ :=
  sumTo (fun j =>
    sumTo (fun i =>
      sliceFast m pCut aCut satVal (allowance i j (W - i - 2 * j - 3 * l) (K - j - l)) (K - j - l))
      (W + 1 - 3 * l - 2 * j))
    (min (K - l) ((W - 3 * l) / 2) + 1)

theorem row_eq_rowFast (m W K n pCut aCut satVal l : ℕ)
    (hmn : m + W ≤ n)
    (hpCut : pCut = (m + 3) / 4)
    (ha1 : 3 * (pCut - 1) ≤ aCut)
    (ha2 : m ≤ aCut + pCut)
    (h4m : m ≤ 4 * pCut - 2)
    (hsat : satVal = progression m 4 pCut) :
    ThirdJointPrefixCount.row m W K n l = rowFast m W K pCut aCut satVal l := by
  unfold ThirdJointPrefixCount.row rowFast
  simp only [sumTo_eq]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  exact sliceFast_eq m (n - i - j - l) pCut aCut satVal _ _ (by omega) hpCut ha1 ha2 h4m hsat

/-- Half-open slice of rows `[a, b)` using `rowFast`. -/
def rowBlock (m W K pCut aCut satVal a b : ℕ) : ℕ :=
  sumTo (fun r => rowFast m W K pCut aCut satVal (a + r)) (b - a)

theorem rowBlock_eq (m W K pCut aCut satVal a b : ℕ) :
    rowBlock m W K pCut aCut satVal a b =
      ∑ l ∈ Ico a b, rowFast m W K pCut aCut satVal l := by
  rw [rowBlock, sumTo_eq, sum_Ico_eq_sum_range]

theorem rowBlock_add (m W K pCut aCut satVal a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    rowBlock m W K pCut aCut satVal a b + rowBlock m W K pCut aCut satVal b c =
      rowBlock m W K pCut aCut satVal a c := by
  simp only [rowBlock_eq]
  exact sum_Ico_consecutive _ hab hbc

theorem advance_block {m W K pCut aCut satVal a b x y : ℕ} (hab : a ≤ b)
    (prev : rowBlock m W K pCut aCut satVal 0 a = x)
    (next : rowBlock m W K pCut aCut satVal a b = y) :
    rowBlock m W K pCut aCut satVal 0 b = x + y := by
  rw [← rowBlock_add m W K pCut aCut satVal 0 a b (Nat.zero_le _) hab, prev, next]

theorem advance_row {f : ℕ → ℕ} {i a b : ℕ}
    (prev : sumTo f i = a) (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

theorem rankPrefix_eq_rowBlock (m W K n pCut aCut satVal : ℕ)
    (hmn : m + W ≤ n)
    (hpCut : pCut = (m + 3) / 4)
    (ha1 : 3 * (pCut - 1) ≤ aCut)
    (ha2 : m ≤ aCut + pCut)
    (h4m : m ≤ 4 * pCut - 2)
    (hsat : satVal = progression m 4 pCut) :
    ThirdJointPrefixCount.rankPrefix m W K n =
      rowBlock m W K pCut aCut satVal 0 (min K (W / 3) + 1) := by
  rw [ThirdJointPrefixCount.rankPrefix, sumTo_eq, rowBlock_eq, sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro l _
  simpa only [Nat.zero_add, Nat.sub_zero] using
    row_eq_rowFast m W K n pCut aCut satVal l hmn hpCut ha1 ha2 h4m hsat

#print axioms sliceFast_eq
#print axioms row_eq_rowFast
#print axioms rankPrefix_eq_rowBlock
end ProximityGap.ThirdJointPrefixSat
