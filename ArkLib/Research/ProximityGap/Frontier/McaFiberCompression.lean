/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaCommonDenominator
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting sets of nearly complete fibers

A local exponential weight controls the total number of compressed masks.
The geometric estimate on the whole partition is a separate hypothesis.
See docs/research/proximity-gap/mca-fiber-compression.md.
-/

set_option autoImplicit false
namespace ProximityGap.McaFiberCompression
open Finset Real

private theorem mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (x y : ℝ) :
    exp (a*x + b*y) ≤ a * exp x + b * exp y :=
  convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb h

private theorem exp_two (n : ℕ) : exp ((n : ℝ) * log 2) = 2^n := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem neg_two (n : ℕ) : exp (-((n : ℝ) * log 2)) = (2^n)⁻¹ := by
  rw [Real.exp_neg, exp_two]

/-- Normalized excess over half occupancy. -/
def excess (x : ℝ) : ℝ := max (2*x-1) 0

private theorem local_bound (x : ℝ) (lo : 1 / 9 ≤ x) (hi : x ≤ 1) :
    exp (-(4 * excess x * log 2)) + exp (-(10 * (1-x) * log 2)) ≤ 1 + x/15 := by
  have h4 : exp (-(4 * log 2)) = 1/16 := by have h := neg_two 4; norm_num at h ⊢; exact h
  have h5 : exp (-(5 * log 2)) = 1/32 := by have h := neg_two 5; norm_num at h ⊢; exact h
  have h8 : exp (-(8 * log 2)) = 1/256 := by have h := neg_two 8; norm_num at h ⊢; exact h
  rcases le_total x (1/2) with h | h
  · let a := (9-18*x)/7
    let b := (18*x-2)/7
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; linarith
    have hs : a+b = 1 := by unfold a b; ring
    have hm := mix ha hb hs (-(8*log 2)) (-(5*log 2))
    have he : -(10 * (1-x) * log 2) ≤ a * -(8*log 2) + b * -(5*log 2) := by
      unfold a b
      nlinarith [mul_nonneg (show 0 ≤ 1-2*x by linarith) (show 0 ≤ log 2 by positivity)]
    rw [excess, max_eq_right (by linarith : 2*x-1 ≤ 0), mul_zero, zero_mul,
      neg_zero, Real.exp_zero]
    have hh := (Real.exp_le_exp.mpr he).trans hm
    rw [h8,h5] at hh
    unfold a b at hh
    linarith
  · let a := 2-2*x
    let b := 2*x-1
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; linarith
    have hs : a+b = 1 := by unfold a b; ring
    have hl := mix ha hb hs 0 (-(4*log 2))
    have hr := mix ha hb hs (-(5*log 2)) 0
    rw [Real.exp_zero,h4] at hl
    rw [Real.exp_zero,h5] at hr
    rw [excess, max_eq_left hb]
    have e₁ : -(4 * (2*x-1) * log 2) = a*0 + b * -(4*log 2) := by unfold a b; ring
    have e₂ : -(10 * (1-x) * log 2) = a * -(5*log 2) + b*0 := by unfold a b; ring
    rw [e₁,e₂]
    refine (add_le_add hl hr).trans ?_
    unfold a b
    linarith

/-- The two choices for a retained fiber have small combined weight. -/
theorem binary_weight (x : ℝ) (lo : 1 / 9 ≤ x) (hi : x ≤ 1) :
    1 + exp ((4 * excess x - 10 * (1-x)) * log 2) ≤
      exp ((4 * excess x + x/10) * log 2) := by
  have hx : 1 + x/15 ≤ exp (x/10 * log 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [mul_nonneg (show 0 ≤ x by linarith)
      (show 0 ≤ log 2 - 2/3 by linarith [Real.log_two_gt_d9])]
  have h := mul_le_mul_of_nonneg_left ((local_bound x lo hi).trans hx)
    (Real.exp_pos (4 * excess x * log 2)).le
  rw [mul_add, ← exp_add, ← exp_add, ← exp_add, add_neg_cancel, exp_zero] at h
  convert h using 2 <;> ring_nf

variable {I : Type*}

/-- Each retained set uses at least 15s/32 excess and at most s/32 deficit.
The curvature hypothesis on the partition limits the number of sets to 2^84. -/
theorem compressed (Y : Finset I) (r : I → ℝ) (s : ℝ) (J : Finset (Finset I))
    (hY : ∀ i ∈ Y, 1 / 9 ≤ r i ∧ r i ≤ 1)
    (hr : ∑ i ∈ Y, r i ≤ s)
    (hw : ∑ i ∈ Y, excess (r i) ≤ 2 * s / 5 + 14)
    (hj : ∀ A ∈ J, A ⊆ Y ∧ 15 * s / 32 ≤ ∑ i ∈ A, excess (r i) ∧
      ∑ i ∈ A, (1 - r i) ≤ s / 32) :
    J.card ≤ 2^84 := by
  rcases J.eq_empty_or_nonempty with he | ⟨A,hA⟩
  · simp [he]
  obtain ⟨hsub,hlo,_⟩ := hj A hA
  have hmin := hlo.trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => le_max_right (2*r i - 1) 0))
  let f := fun i => exp ((4 * excess (r i) - 10 * (1-r i)) * log 2)
  let z := (4 * (15*s/32) - 10 * (s/32)) * log 2
  have logpos : 0 ≤ log 2 := by positivity
  have charge (B : Finset I) (hB : B ∈ J) : exp z ≤ ∏ i ∈ B, f i := by
    obtain ⟨_,h₁,h₂⟩ := hj B hB
    unfold f z
    rw [← Real.exp_sum, ← sum_mul, sum_sub_distrib, ← mul_sum, ← mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) logpos)
  have h : (J.card : ℝ) * exp z ≤ (2:ℝ)^84 * exp z := by
    calc
      _ = ∑ _B ∈ J, exp z := by simp
      _ ≤ ∑ B ∈ J, ∏ i ∈ B, f i := sum_le_sum charge
      _ ≤ ∑ B ∈ Y.powerset, ∏ i ∈ B, f i := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun B hB => mem_powerset.mpr (hj B hB).1
        · intro B _ _
          exact prod_nonneg fun i _ => (exp_pos _).le
      _ = ∏ i ∈ Y, (1 + f i) := (prod_one_add Y).symm
      _ ≤ ∏ i ∈ Y, exp ((4 * excess (r i) + r i/10) * log 2) :=
        prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (exp_pos _).le)
          (fun i hi => binary_weight _ (hY i hi).1 (hY i hi).2)
      _ ≤ _ := by
        rw [← Real.exp_sum, ← sum_mul, sum_add_distrib, ← mul_sum, ← sum_div,
          ← exp_two 84, ← exp_add]
        apply Real.exp_le_exp.mpr
        unfold z
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ logpos
        norm_num
        linarith
  exact_mod_cast (le_of_mul_le_mul_right h (exp_pos z))

variable {X : Type*} [DecidableEq X]

/-- Small fibers lose at most one site for eight missing roots. -/
theorem thin (A : Finset I) (b : I → ℕ) (d m : ℕ)
    (h : ∀ i ∈ A, 9 * b i ≤ d) (hh : ∑ i ∈ A, (d - b i) ≤ 8 * m) :
    ∑ i ∈ A, b i ≤ m := by
  have hsum : ∑ i ∈ A, 8 * b i ≤ 8 * m := by
    refine (sum_le_sum ?_).trans hh
    intro i hi
    have := h i hi
    omega
  rw [← mul_sum] at hsum
  omega

/-- The compression preserves three times the deletion allowance. -/
theorem trim (S C J : Finset X) (m : ℕ) (hS : 132 * m ≤ S.card)
    (h : (S \ C).card + 2 * (C \ S).card ≤ 3 * m)
    (hJ : J ⊆ C) (hsmall : (C \ J).card ≤ m) :
    128*m + 3 * (J \ S).card ≤ J.card := by
  have h₁ := card_sdiff_add_card S C
  have h₂ := card_sdiff_add_card C S
  rw [union_comm C S] at h₂
  have h₃ := card_sdiff_add_card_eq_card hJ
  have h₄ : (J \ S).card ≤ (C \ S).card :=
    card_le_card fun i hi => mem_sdiff.mpr ⟨hJ (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
  omega

/-- Three witnesses with a common compressed set have enough common sites
to interpolate a message of dimension k. -/
theorem triple (A B C J : Finset X) (k : ℕ)
    (ha : k + 3 * (J \ A).card ≤ J.card)
    (hb : k + 3 * (J \ B).card ≤ J.card)
    (hc : k + 3 * (J \ C).card ≤ J.card) :
    k ≤ (A ∩ B ∩ C).card := by
  have h : J ⊆ (A ∩ B ∩ C) ∪ ((J \ A) ∪ (J \ B) ∪ (J \ C)) := by
    intro x hx
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have h' := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl)) _))
  omega

variable [DecidableEq I]

/-- After interpolation caps each class, the BLS budget dominates even
a union over 4096 maps. -/
theorem labels {T : Type*} (L : Finset T) (Y : Finset I) (r : I → ℝ) (s : ℝ)
    (J : T → Finset I)
    (hY : ∀ i ∈ Y, 1 / 9 ≤ r i ∧ r i ≤ 1)
    (hr : ∑ i ∈ Y, r i ≤ s)
    (hw : ∑ i ∈ Y, excess (r i) ≤ 2 * s / 5 + 14)
    (hj : ∀ t ∈ L, J t ⊆ Y ∧ s / 2 ≤ ∑ i ∈ J t, r i ∧
      ∑ i ∈ J t, (1 - r i) ≤ s / 32)
    (hcap : ∀ B ∈ L.image J, (L.filter fun t => J t = B).card ≤ 2 ^ 30) :
    L.card ≤ 2^114 ∧ 4096 * L.card < 154095187621958656428822154526901524485 := by
  have h : (L.image J).card ≤ 2^84 := by
    refine compressed Y r s _ hY hr hw ?_
    intro B hB
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hB
    obtain ⟨hs,hm,hd⟩ := hj t ht
    refine ⟨hs,?_,hd⟩
    have hsum : ∑ i ∈ J t, (r i - (1-r i)) ≤ ∑ i ∈ J t, excess (r i) :=
      sum_le_sum fun i _ => le_trans (by linarith : r i - (1-r i) ≤ 2*r i-1) (le_max_left _ _)
    rw [sum_sub_distrib] at hsum
    linarith
  have hl : L.card ≤ 2^114 := by
    calc
      _ = ∑ B ∈ L.image J, (L.filter fun t => J t = B).card :=
        card_eq_sum_card_fiberwise fun t ht => mem_image_of_mem J ht
      _ ≤ ∑ _B ∈ L.image J, 2^30 := sum_le_sum hcap
      _ = (L.image J).card * 2^30 := by simp
      _ ≤ 2^114 := by omega
  exact ⟨hl, by omega⟩


/-- A label with j full fibers can be charged to all of its (j-q)-subsets.
If each such subset supports at most n labels, the binomial denominator
saves enough even with an arbitrary fixed set of additional sites. -/
theorem shadow {T : Type*} (L : Finset T) (Y : Finset I) (F : T → Finset I)
    (j q n t : ℕ) (hY : Y.card ≤ t) (hq : q ≤ j)
    (hf : ∀ i ∈ L, F i ⊆ Y ∧ (F i).card = j)
    (hcap : ∀ B ∈ Y.powersetCard (j - q),
      (L.filter fun i => B ⊆ F i).card ≤ n) :
    L.card * (t+q).choose q ≤ n * (t+q).choose ((t+q)/2) := by
  classical
  have h : L.card * j.choose q ≤ t.choose (j-q) * n := by
    calc
      _ = ∑ i ∈ L, ((F i).powersetCard (j-q)).card := by
        rw [← Nat.choose_symm hq]
        simp only [card_powersetCard]
        rw [sum_congr (s₂ := L) (g := fun _ => j.choose (j-q)) rfl
          (fun i hi => by rw [(hf i hi).2])]
        simp
      _ = ∑ B ∈ Y.powersetCard (j-q), (L.filter fun i => B ⊆ F i).card := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [← card_filter]
        congr 1
        ext B
        simp only [mem_powersetCard, mem_filter]
        exact ⟨fun h => ⟨⟨h.1.trans (hf i hi).1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
      _ ≤ ∑ _B ∈ Y.powersetCard (j-q), n := sum_le_sum hcap
      _ ≤ _ := by
        simp only [sum_const, smul_eq_mul, card_powersetCard]
        exact Nat.mul_le_mul_right n (Nat.choose_le_choose _ hY)
  have hm := Nat.mul_le_mul_left ((t+q).choose q) h
  have hid := Nat.choose_mul (n := t+q) hq
  rw [Nat.add_sub_cancel] at hid
  apply le_trans _ (Nat.mul_le_mul_left n (Nat.choose_le_middle j (t+q)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hq)
  calc
    _ = (t+q).choose q * (L.card * j.choose q) := by ring
    _ ≤ _ := hm
    _ = n * ((t+q).choose q * t.choose (j-q)) := by ring
    _ = _ := by rw [← hid]; ring

/-- Cost of taking a three- or four-fiber shadow in the two degree ranges. -/
theorem shadow_budget (M t q : ℕ)
    (h : M * (t + q).choose q ≤ 2 ^ 30 * (t + q).choose ((t + q) / 2))
    (hcase : t = 119 ∧ q = 4 ∨ t = 112 ∧ q = 3 ∨ t = 92 ∧ q = 0) :
    M ≤ 154095187621958656428822154526901524485 := by
  suffices hnum : 2^30 * (t+q).choose ((t+q)/2) <
      154095187621958656428822154526901524486 * (t+q).choose q by
    have := Nat.lt_of_mul_lt_mul_right (h.trans_lt hnum)
    omega
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [Nat.choose_eq_descFactorial_div_factorial] <;> decide

open Polynomial McaCommonDenominator

variable {F : Type*} [Field F] [DecidableEq F]

/-- Triple intersections put all messages on one affine line.
A bad witness then has a site that determines its scalar. -/
theorem interpolate (G L : Finset F) (u v : F → F) (k : ℕ)
    (S : F → Finset F) (f : F → F[X])
    (hg : 1 ≤ G.card) (hs : ∀ i ∈ L, S i ⊆ G)
    (h : ∀ i ∈ L, Bad (S i) u v k i (f i))
    (hi : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, k ≤ (S a ∩ S b ∩ S c).card) :
    L.card ≤ G.card := by
  by_cases hl : L.card ≤ 1
  · exact hl.trans hg
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge hl)
  let q := C (a - b)⁻¹ * (f a - f b)
  have qd : q.natDegree < k := lt_of_le_of_lt (natDegree_C_mul_le _ _)
    (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (h a ha).deg (h b hb).deg))
  have same (i : F) (hi' : i ∈ L) : f i - C i * q = f a - C a * q := by
    let P := f i - C i * q - (f a - C a * q)
    apply sub_eq_zero.mp
    by_contra hn
    have hP : P.natDegree < k := by
      apply lt_of_le_of_lt (natDegree_sub_le _ _)
      exact max_lt
        (lt_of_le_of_lt (natDegree_sub_le _ _)
          (max_lt (h i hi').deg (lt_of_le_of_lt (natDegree_C_mul_le _ _) qd)))
        (lt_of_le_of_lt (natDegree_sub_le _ _)
          (max_lt (h a ha).deg (lt_of_le_of_lt (natDegree_C_mul_le _ _) qd)))
    have hroot : (S a ∩ S b ∩ S i).card ≤ P.natDegree := by
      apply card_le_degree_of_subset_roots
      intro x hx
      obtain ⟨habx,hix⟩ := mem_inter.mp hx
      obtain ⟨hax,hbx⟩ := mem_inter.mp habx
      apply (mem_roots hn).mpr
      have hq : q.eval x = v x := by
        unfold q
        rw [eval_mul, eval_C, eval_sub, (h a ha).fit _ hax, (h b hb).fit _ hbx,
          add_sub_add_left_eq_sub, ← sub_mul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hab),
          one_mul]
      simp only [IsRoot, eval_sub, eval_mul, eval_C, (h a ha).fit _ hax, (h i hi').fit _ hix, hq]
      ring
    exact (hi a ha b hb i hi').not_gt (lt_of_le_of_lt hroot hP)
  have miss (i : F) (hi' : i ∈ L) : ∃ x ∈ S i, q.eval x ≠ v x := by
    by_contra! hx
    exact (h i hi').miss ⟨q, qd, hx⟩
  choose! y hy hn using miss
  refine card_le_card_of_injOn y (fun i hi' => hs i hi' (hy i hi')) ?_
  intro i hi' j hj hij
  have hw := congrArg (eval (y i)) ((same i hi').trans (same j hj).symm)
  have hyj : y i ∈ S j := hij.symm ▸ hy j hj
  simp only [eval_sub, eval_mul, eval_C, (h i hi').fit _ (hy i hi'), (h j hj).fit _ hyj] at hw
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hn i hi'))
  rw [zero_mul]
  linear_combination -hw

omit [DecidableEq I] in
/-- Safety for a family charging all of its shadows to sets of sites
large enough to absorb three times each deletion count. -/
theorem shadow_safety (G L : Finset F) (u v : F → F) (k : ℕ)
    (S : F → Finset F) (f : F → F[X])
    (hg : G.card = 2 ^ 30) (hs : ∀ i ∈ L, S i ⊆ G)
    (h : ∀ i ∈ L, Bad (S i) u v k i (f i))
    (Y : Finset I) (J : F → Finset I) (R : Finset I → Finset F)
    (j q t : ℕ) (hY : Y.card ≤ t) (hq : q ≤ j)
    (hf : ∀ i ∈ L, J i ⊆ Y ∧ (J i).card = j)
    (hR : ∀ B ∈ Y.powersetCard (j - q), ∀ i ∈ L, B ⊆ J i →
      k + 3 * (R B \ S i).card ≤ (R B).card)
    (hcase : t = 119 ∧ q = 4 ∨ t = 112 ∧ q = 3 ∨ t = 92 ∧ q = 0) :
    L.card ≤ 154095187621958656428822154526901524485 := by
  classical
  refine shadow_budget _ t q (shadow L Y J j q _ t hY hq hf ?_) hcase
  intro B hB
  rw [← hg]
  refine interpolate G _ u v k S f (by omega)
    (fun i hi => hs i (mem_filter.mp hi).1) (fun i hi => h i (mem_filter.mp hi).1) ?_
  intro a ha b hb c hc
  exact triple _ _ _ (R B) k
    (hR B hB a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
    (hR B hB b (mem_filter.mp hb).1 (mem_filter.mp hb).2)
    (hR B hB c (mem_filter.mp hc).1 (mem_filter.mp hc).2)

/-- An exact relation on pairs of complementary locators automatically
lifts to the message products when all discrepancies fit below the distance.
In particular the dependent mask has no new discrepancy sites. -/
theorem simultaneous (G B : Finset F) (u v : F → F) (E f : F → F[X])
    (D : F → Finset F) (a : F) (c : F → F) (k w : ℕ)
    (hfit : ∀ i ∈ insert a B, ∀ x ∈ G, x ∉ D i →
      (E i).eval x * (f i).eval x = (E i).eval x * (u x + i * v x))
    (hdeg : ∀ i ∈ insert a B, (E i).natDegree ≤ w ∧ (f i).natDegree < k)
    (hsize : k + w + (D a).card + (B.biUnion D).card ≤ G.card)
    (h₀ : E a = ∑ i ∈ B, C (c i) * E i)
    (h₁ : C a * E a = ∑ i ∈ B, C (c i) * (C i * E i)) :
    E a * f a = ∑ i ∈ B, C (c i) * (E i * f i) ∧
      ∀ x ∈ G, x ∉ B.biUnion D → (E a).eval x ≠ 0 →
        (f a).eval x = u x + a * v x := by
  let P := ∑ i ∈ B, C (c i) * (E i * f i)
  have hP (x : F) (hx : x ∈ G) (ho : x ∉ B.biUnion D) :
      P.eval x = (E a).eval x * (u x + a * v x) := by
    have hx₀ := congrArg (eval x) h₀
    have hx₁ := congrArg (eval x) h₁
    simp only [eval_finsetSum, eval_mul, eval_C] at hx₀ hx₁
    have he : (E a).eval x * (u x + a * v x) =
        (E a).eval x * u x + a * (E a).eval x * v x := by ring
    unfold P
    rw [he, hx₁, hx₀, sum_mul, sum_mul, ← sum_add_distrib, eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    have hm : x ∉ D i := fun h => ho (mem_biUnion.mpr ⟨i,hi,h⟩)
    rw [eval_mul, eval_mul, eval_C, hfit i (mem_insert_of_mem hi) x hx hm]
    ring
  have hd (i : F) (hi : i ∈ insert a B) : (E i * f i).natDegree < k + w := by
    obtain ⟨he,hf⟩ := hdeg i hi
    exact lt_of_le_of_lt (natDegree_mul_le (p := E i) (q := f i)) (by omega)
  have heq : E a * f a = P := by
    apply sub_eq_zero.mp
    by_contra hn
    have hdeg' := hd a (mem_insert_self _ _)
    have hsum : P.natDegree ≤ k + w - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      apply le_trans (natDegree_C_mul_le _ _)
      have := hd i (mem_insert_of_mem hi)
      omega
    have hp := natDegree_sub_le (E a * f a) P
    have hroot : (G \ (D a ∪ B.biUnion D)).card ≤ (E a * f a - P).natDegree := by
      apply card_le_degree_of_subset_roots
      intro x hx
      obtain ⟨hg,ho⟩ := mem_sdiff.mp hx
      rw [mem_union, not_or] at ho
      apply (mem_roots hn).mpr
      rw [IsRoot, eval_sub, eval_mul, hP x hg ho.2, hfit a (mem_insert_self _ _) x hg ho.1,
        sub_self]
    have hmiss : G.card ≤ (G \ (D a ∪ B.biUnion D)).card + (D a ∪ B.biUnion D).card :=
      card_le_card_sdiff_add_card
    have := card_union_le (D a) (B.biUnion D)
    omega
  refine ⟨heq, ?_⟩
  intro x hx ho hz
  apply mul_left_cancel₀ hz
  rw [← eval_mul, heq, hP x hx ho]

#print axioms simultaneous
#print axioms interpolate
#print axioms shadow_safety
#print axioms shadow
#print axioms shadow_budget
#print axioms thin
#print axioms trim
#print axioms triple
#print axioms labels
#print axioms compressed
end ProximityGap.McaFiberCompression
