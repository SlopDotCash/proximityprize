/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive correlations on ordered, distinct row quadruples

All four rows use the same prescribed columns. Successive erasures give exact
factorial moments. For the inverse direction, fix three rows before choosing
the fourth-row set, then remove their common ternary column weight.
-/

namespace ProximityGap.PaleyDistinctPositive

open Finset

variable {α β : Type*} [DecidableEq α]

/-- Ordered sampling without replacement. -/
def moment (A : Finset α) (f : α → ℤ) : ℕ → ℤ
  | 0 => 1
  | k+1 => ∑ x ∈ A, f x * moment (A.erase x) f k

private theorem moments (A : Finset α) (f : α → ℤ) (hf : ∀ x, |f x| ≤ 1) :
    let W := ∑ x ∈ A, f x
    let N := ∑ x ∈ A, f x ^ 2
    moment A f 1 = W ∧ moment A f 2 = W ^ 2 - N ∧
    moment A f 3 = W ^ 3 - (3*N-2)*W ∧
    moment A f 4 = W ^ 4 - (6*N-8)*W^2 + 3*N^2 - 6*N := by
  let W := ∑ x ∈ A, f x
  let N := ∑ x ∈ A, f x ^ 2
  have h1 (S : Finset α) : moment S f 1 = ∑ x ∈ S, f x := by simp [moment]
  have h2 (S : Finset α) : moment S f 2 =
      (∑ x ∈ S, f x)^2 - ∑ x ∈ S, f x ^ 2 := by
    rw [moment, pow_two, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [h1, sum_erase_eq_sub hx]
    ring
  have sign (x : α) : f x = -1 ∨ f x = 0 ∨ f x = 1 := by
    have := abs_le.mp (hf x)
    omega
  have h3 (S : Finset α) : moment S f 3 =
      (∑ x ∈ S, f x)^3 - (3*(∑ x ∈ S, f x ^ 2)-2)*(∑ x ∈ S, f x) := by
    let w := ∑ x ∈ S, f x
    let n := ∑ x ∈ S, f x ^ 2
    calc
      _ = ∑ x ∈ S, ((w^2-n+2)*f x - 2*w*f x^2) := by
        rw [moment]
        refine sum_congr rfl fun x hx => ?_
        rw [h2, sum_erase_eq_sub hx, sum_erase_eq_sub hx]
        change f x * ((w - f x)^2 - (n - f x^2)) = _
        rcases sign x with h|h|h <;> rw [h] <;> ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum]; unfold n w; ring
  refine ⟨h1 A, h2 A, h3 A, ?_⟩
  calc
    _ = ∑ x ∈ A, ((W^3-(3*N-8)*W)*f x + (3*N-6-3*W^2)*f x^2) := by
      rw [moment]
      refine sum_congr rfl fun x hx => ?_
      rw [h3, sum_erase_eq_sub hx, sum_erase_eq_sub hx]
      change f x * ((W - f x)^3 - (3*(N - f x^2)-2)*(W-f x)) = _
      rcases sign x with h|h|h <;> rw [h] <;> ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; unfold N W; ring

private theorem cost (A : Finset α) (f : α → ℤ) (hf : ∀ x, |f x| ≤ 1) :
    (∑ x ∈ A, f x)^4 ≤ 2 * moment A f 4 + 30*(A.card : ℤ)^2 := by
  have hn : ∑ x ∈ A, f x ^ 2 ≤ (A.card : ℤ) := by
    simpa using sum_le_sum (s := A) (f := fun x => f x ^ 2) (g := fun _ => (1 : ℤ))
      (fun x _ => by have := abs_le.mp (hf x); nlinarith)
  let N := ∑ x ∈ A, f x ^ 2
  let W := ∑ x ∈ A, f x
  have hN : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have hs : N^2 ≤ (A.card : ℤ)^2 := by gcongr
  rw [(moments A f hf).2.2.2]
  by_cases h : N = 0
  · change W^4 ≤ 2*(W^4 - (6*N-8)*W^2 + 3*N^2 - 6*N) + _
    rw [h]
    nlinarith [sq_nonneg (W^2)]
  · change W^4 ≤ 2*(W^4 - (6*N-8)*W^2 + 3*N^2 - 6*N) + _
    have : 1 ≤ N := by omega
    nlinarith [sq_nonneg (W^2-6*N+8)]

/-- The last row is tested against the product of the first three. -/
def corr (B : Finset β) (K : α → β → ℤ) (a b c d : α) : ℤ :=
  ∑ t ∈ B, (K a t * K b t * K c t) * K d t

/-- Ordered distinct quadruples whose correlation exceeds the supplied threshold. -/
def count (A : Finset α) (B : Finset β) (K : α → β → ℤ) (T : ℤ) : ℤ :=
  ∑ a ∈ A, ∑ b ∈ A.erase a, ∑ c ∈ (A.erase a).erase b,
    ((((A.erase a).erase b).erase c).filter (fun d => T < corr B K a b c d)).card

omit [DecidableEq α] in
private theorem triple (K : α → β → ℤ) (hK : ∀ a t, |K a t| ≤ 1) (a b c : α) (t : β) :
    |K a t * K b t * K c t| ≤ 1 := by
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (1:ℤ)*1*1 := by gcongr <;> apply hK
    _ = _ := by norm_num

/-- Exact signed conversion, with no completion in the column variable. -/
theorem signed (A : Finset α) (B : Finset β) (K : α → β → ℤ) :
    ∑ t ∈ B, moment A (fun x => K x t) 4 =
    ∑ a ∈ A, ∑ b ∈ A.erase a, ∑ c ∈ (A.erase a).erase b,
      ∑ d ∈ ((A.erase a).erase b).erase c, corr B K a b c d := by
  simp only [moment, mul_one, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun t _ => by ring

/-- Large discrepancy gives many strictly positive, large correlations.
The cost for sampling without replacement is quadratic in the row count. -/
theorem forward (A : Finset α) (B : Finset β) (K : α → β → ℤ)
    (hK : ∀ a t, |K a t| ≤ 1) (T : ℤ) (hT : 0 ≤ T) :
    (∑ a ∈ A, ∑ t ∈ B, K a t)^4 ≤ (B.card : ℤ)^3 *
      (2 * (T * (A.card : ℤ)^4 + (B.card - T)*count A B K T) +
        B.card * (30*(A.card : ℤ)^2)) := by
  let w (t : β) := ∑ a ∈ A, K a t
  have h1 : (∑ t ∈ B, w t)^2 ≤ B.card * ∑ t ∈ B, w t ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ t ∈ B, w t ^ 2)^2 ≤ B.card * ∑ t ∈ B, w t ^ 4 := by
    simp_rw [show (4:ℕ) = 2 * 2 by decide, pow_mul]
    exact sq_sum_le_card_mul_sum_sq
  have h3 := sum_le_sum (s := B) (fun t _ => cost A (fun a => K a t) (fun a => hK a t))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h3
  have h4 : (∑ t ∈ B, moment A (fun x => K x t) 4) - (B.card - T)*count A B K T ≤
      T * (A.card : ℤ)^4 := by
    rw [signed, count]
    simp only [mul_sum, ← sum_sub_distrib]
    have bound (a b c : α) (S : Finset α) :
        (∑ d ∈ S, corr B K a b c d) -
          (B.card - T) * ((S.filter fun d => T < corr B K a b c d).card : ℤ) ≤ S.card * T := by
      rw [← nsmul_eq_mul, ← sum_const, mul_comm (B.card - T), ← nsmul_eq_mul,
        ← sum_const, sum_filter, ← sum_sub_distrib]
      refine sum_le_sum fun d _ => ?_
      have hc : corr B K a b c d ≤ B.card := by
        unfold corr
        apply le_trans (b := ∑ _ ∈ B, (1:ℤ)) _ (by simp)
        refine sum_le_sum fun t _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        simpa using mul_le_mul (triple K hK a b c t) (hK d t) (abs_nonneg _) zero_le_one
      split <;> omega
    calc
      _ ≤ ∑ _a ∈ A, ∑ _b ∈ A, ∑ _c ∈ A, (A.card : ℤ)*T := by
        refine sum_le_sum fun a _ => ?_
        apply le_trans (sum_le_sum (g := fun _ => ∑ _c ∈ A, (A.card : ℤ)*T) ?_)
        · exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) (by intros; positivity)
        intro b _
        apply le_trans (sum_le_sum (g := fun _ => (A.card : ℤ)*T) ?_)
        · exact sum_le_sum_of_subset_of_nonneg ((erase_subset ..).trans (erase_subset ..))
            (by intros; positivity)
        intro c _
        apply (bound a b c _).trans
        gcongr
        exact ((erase_subset ..).trans (erase_subset ..)).trans (erase_subset ..)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  rw [sum_comm]
  calc
    _ = ((∑ t ∈ B, w t)^2)^2 := by unfold w; ring
    _ ≤ ((B.card : ℤ) * ∑ t ∈ B, w t ^ 2)^2 := by gcongr
    _ = (B.card : ℤ)^2 * (∑ t ∈ B, w t ^ 2)^2 := mul_pow ..
    _ ≤ (B.card : ℤ)^2 * (B.card * ∑ t ∈ B, w t ^ 4) := by gcongr
    _ = (B.card : ℤ)^3 * ∑ t ∈ B, w t ^ 4 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h3.trans (by linarith)

omit [DecidableEq α] in
private theorem dense (B : Finset β) (u f : β → ℤ) (hu : ∀ t, |u t| ≤ 1) (H : ℤ)
    (h : ∀ V ⊆ B, B.card ≤ 2 * V.card → |∑ t ∈ V, f t| ≤ H) :
    (∑ t ∈ B, u t * f t) ≤ 3*H := by
  classical
  have dichotomy (V : Finset β) (hV : V ⊆ B) :
      |∑ t ∈ V, f t| ≤ H ∨ |(∑ t ∈ B, f t) - ∑ t ∈ V, f t| ≤ H := by
    by_cases hc : B.card ≤ 2 * V.card
    · exact .inl (h V hV hc)
    right
    rw [← sum_sdiff_eq_sub hV]
    exact h _ sdiff_subset (by rw [card_sdiff_of_subset hV]; omega)
  let P := B.filter (fun t => u t = 1)
  let N := B.filter (fun t => u t = -1)
  have e : (∑ t ∈ B, u t * f t) = (∑ t ∈ P, f t) - ∑ t ∈ N, f t := by
    simp only [P, N, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    have := abs_le.mp (hu t)
    have : u t = 1 ∨ u t = -1 ∨ u t = 0 := by omega
    rcases this with ht|ht|ht <;> simp [ht]
  rw [e]
  have hf := abs_le.mp (h B Subset.rfl (by omega))
  rcases dichotomy P (filter_subset ..) with hp|hp <;>
    rcases dichotomy N (filter_subset ..) with hn|hn <;>
      have := abs_le.mp hn <;> have := abs_le.mp hp <;> omega

/-- Many positive correlations force an unweighted cut containing at least
half of each input. The fourth-row filter may depend on all three anchors. -/
theorem converse (A : Finset α) (B : Finset β) (K : α → β → ℤ)
    (hK : ∀ a t, |K a t| ≤ 1) (T H : ℤ)
    (h : 6 * (A.card : ℤ)^3 * H < (T+1) * count A B K T) :
    ∃ U ⊆ A, A.card ≤ 2 * U.card ∧ ∃ V ⊆ B, B.card ≤ 2 * V.card ∧
      H < |∑ d ∈ U, ∑ t ∈ V, K d t| := by
  by_contra! hcut
  have hH : 0 ≤ H := (abs_nonneg _).trans (hcut A Subset.rfl (by omega) B Subset.rfl (by omega))
  have bound (a b c : α) :
      (T+1) * (((((A.erase a).erase b).erase c).filter
        (fun d => T < corr B K a b c d)).card : ℤ) ≤ 6*H := by
    let U := (((A.erase a).erase b).erase c).filter (fun d => T < corr B K a b c d)
    have hU : U ⊆ A := (filter_subset ..).trans
      (((erase_subset ..).trans (erase_subset ..)).trans (erase_subset ..))
    let u (t : β) := K a t * K b t * K c t
    let f (t : β) := ∑ d ∈ U, K d t
    calc
      _ = ∑ _ ∈ U, (T+1) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ d ∈ U, corr B K a b c d := sum_le_sum fun d hd =>
        Int.add_one_le_of_lt (mem_filter.mp hd).2
      _ = ∑ t ∈ B, u t * f t := by unfold corr f; rw [sum_comm]; simp only [mul_sum, u]
      _ ≤ 3*(2*H) := by
        apply dense B u f (triple K hK a b c)
        intro V hV hv
        unfold f
        rw [sum_comm]
        by_cases hc : A.card ≤ 2 * U.card
        · exact (hcut U hU hc V hV hv).trans (by omega)
        have he := sum_sdiff hU (f := fun d => ∑ t ∈ V, K d t)
        have h₁ := abs_le.mp (hcut A Subset.rfl (by omega) V hV hv)
        have h₂ := abs_le.mp (hcut (A \ U) sdiff_subset
          (by rw [card_sdiff_of_subset hU]; omega) V hV hv)
        rw [abs_le]
        omega
      _ = _ := by ring
  apply h.not_ge
  unfold count
  simp only [mul_sum]
  calc
    _ ≤ ∑ _a ∈ A, ∑ _b ∈ A, ∑ _c ∈ A, 6*H := by
      refine sum_le_sum fun a _ => ?_
      apply le_trans (sum_le_sum (g := fun _ => ∑ _c ∈ A, 6*H) ?_)
      · exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) (by intros; positivity)
      intro b _
      apply le_trans (sum_le_sum (g := fun _ => 6*H) (fun c _ => bound a b c))
      exact sum_le_sum_of_subset_of_nonneg ((erase_subset ..).trans (erase_subset ..))
        (by intros; positivity)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

variable {p : ℕ} [Fact p.Prime]

/-- The Paley kernel, retaining the zero on the diagonal. -/
def paley (a t : ZMod p) : ℤ := quadraticChar (ZMod p) (a - t)

private theorem small (a t : ZMod p) : |paley a t| ≤ 1 := by
  unfold paley
  by_cases he : a - t = 0
  · simp [he]
  rcases quadraticChar_dichotomy he with h|h <;> simp [h]

/-- A single threshold at the inverse scale k suffices. -/
theorem paley_forward (A B : Finset (ZMod p)) (k : ℤ) (hk : 0 < k)
    (hm : k ≤ (A.card : ℤ)^2)
    (hq : k * count A B paley (B.card / k) ≤ (A.card : ℤ)^4) :
    k * (∑ a ∈ A, ∑ t ∈ B, quadraticChar (ZMod p) (a-t))^4 ≤
      34 * ((A.card : ℤ)*B.card)^4 := by
  let m : ℤ := A.card
  let n : ℤ := B.card
  let T := n / k
  let Q := count A B paley T
  have hn : 0 ≤ n := by unfold n; positivity
  have ht : 0 ≤ T := Int.ediv_nonneg hn hk.le
  have hq0 : 0 ≤ Q := by unfold Q count; positivity
  have h₁ : k*T*m^4 ≤ n*m^4 :=
    mul_le_mul_of_nonneg_right (Int.mul_ediv_self_le hk.ne') (by positivity)
  have h₂ : (n-T)*(k*Q) ≤ n*m^4 :=
    mul_le_mul (by omega) hq (by positivity) hn
  have h₃ : k*m^2 ≤ m^4 := by
    rw [show m^4 = m^2*m^2 by ring]
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left (forward A B paley small T ht) hk.le).trans
  change k*(n^3*(2*(T*m^4 + (n-T)*Q) + n*(30*m^2))) ≤ 34*(m*n)^4
  have h₄ := mul_le_mul_of_nonneg_left h₃ hn
  have h₅ : k*(2*(T*m^4 + (n-T)*Q) + n*(30*m^2)) ≤ 34*n*m^4 := by
    linarith only [h₁,h₂,h₄]
  calc
    _ = n^3 * (k*(2*(T*m^4 + (n-T)*Q) + n*(30*m^2))) := by ring
    _ ≤ n^3 * (34*n*m^4) := by gcongr
    _ = _ := by ring

/-- Failure of the same single-threshold test produces a dense subrectangle
with relative discrepancy exceeding the reciprocal of six times k squared. -/
theorem paley_converse (A B : Finset (ZMod p)) (k : ℤ) (hk : 0 < k)
    (hq : (A.card : ℤ)^4 < k * count A B paley (B.card / k)) :
    ∃ U ⊆ A, A.card ≤ 2 * U.card ∧ ∃ V ⊆ B, B.card ≤ 2 * V.card ∧
      (A.card : ℤ)*B.card < 6*k^2*|∑ d ∈ U, ∑ t ∈ V, quadraticChar (ZMod p) (d-t)| := by
  let m : ℤ := A.card
  let n : ℤ := B.card
  let T := n / k
  let Q := count A B paley T
  let H := m*n / (6*k^2)
  have hm : 0 ≤ m := by unfold m; positivity
  have hn : 0 ≤ n := by unfold n; positivity
  have ht : n < k*(T+1) := (Int.ediv_lt_iff_lt_mul hk).mp (by unfold T; omega) |>.trans_eq
    (mul_comm _ _)
  have hq0 : 0 < Q := by
    by_contra! h
    exact hq.not_ge ((mul_nonpos_of_nonneg_of_nonpos hk.le h).trans (by positivity))
  have hH : 6*k^2*H ≤ m*n := Int.mul_ediv_self_le (by positivity)
  have h : 6*m^3*H < (T+1)*Q := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ k^2 by positivity)
    calc
      _ = m^3*(6*k^2*H) := by ring
      _ ≤ m^3*(m*n) := by gcongr
      _ = n*m^4 := by ring
      _ ≤ n*(k*Q) := mul_le_mul_of_nonneg_left hq.le hn
      _ < (k*(T+1))*(k*Q) := by gcongr
      _ = _ := by ring
  obtain ⟨U,hU,hu,V,hV,hv,hs⟩ := converse A B paley small T H h
  refine ⟨U,hU,hu,V,hV,hv,?_⟩
  rw [mul_comm (6*k^2)]
  exact (Int.ediv_lt_iff_lt_mul (by positivity : 0 < 6*k^2)).mp hs

#print axioms signed
#print axioms forward
#print axioms converse
#print axioms paley_forward
#print axioms paley_converse

end ProximityGap.PaleyDistinctPositive
