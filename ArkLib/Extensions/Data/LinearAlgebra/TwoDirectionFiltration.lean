/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from ECUsam's KoalaBear lower submission in proximity-prize/proximity-prize
at eaccad16921ea207491a723c30b3ab80a1d5a120, ProximityPrize/SubmissionLower/
Shadow.lean, Interval.lean and ShadowBridge.lean.
The codimension and tail estimates adapt patternrecognition9-del's Jet4_BinaryLayers.lean
and Jet4_BinarySum.lean from the same directory at c109298498a435096982e80ea3a7ec3e61ae45d6.
This version omits numerical certificates and derives bounds over the natural numbers.
-/

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dimension bounds for a filtration with two commuting operators

Let `V` be a decreasing sequence of finite-dimensional subspaces. Suppose `A` and
`B` commute and each sends `V (n+1)` into `V n`. If their induced maps on successive
quotients are jointly injective, the drop in dimension from layer `n` to layer
`n+1`, divided by `n+1`, is nonincreasing. This is `shadow_two`.

`sum_finrank_le` bounds the sum of dimensions on a half-open interval by its endpoint
dimensions. Adjacent intervals can therefore share an endpoint without counting
that layer twice. `prefix_sum_le` simplifies the coefficients for a prefix.
`codim_ratio` bounds a single layer by interpolation with a later layer.
`sum_lt_of_tail` combines this bound with an independent estimate of the remaining sum.
The ambient space may be infinite dimensional and the field has arbitrary characteristic.
-/

set_option autoImplicit false

namespace ArkLib.TwoDirectionFiltration

open Module Finset

section Layers
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- A bound on the kernel modulo T suffices for the comparison of dimension drops. -/
private theorem step_le (f : E →ₗ[K] E) (U X T Y : Submodule K E)
    [FiniteDimensional K X] [FiniteDimensional K Y]
    (hUX : U ≤ X) (hTY : T ≤ Y)
    (hxy : ∀ x ∈ X, f x ∈ Y) (hu : ∀ x ∈ X, f x ∈ T → x ∈ U) :
    finrank K X - finrank K U ≤ finrank K Y - finrank K T := by
  let g : X →ₗ[K] E ⧸ T := (T.mkQ.comp f).domRestrict X
  let p : Y →ₗ[K] E ⧸ T := T.mkQ.domRestrict Y
  have hr : LinearMap.range g ≤ LinearMap.range p := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨f x, hxy x x.property⟩, rfl⟩
  let i : LinearMap.ker g →ₗ[K] U :=
    (X.subtype.comp (LinearMap.ker g).subtype).codRestrict U (by
      intro x
      apply hu x.val x.val.property
      exact (Submodule.Quotient.mk_eq_zero T).mp x.property)
  let j : T →ₗ[K] LinearMap.ker p :=
    (Submodule.inclusion hTY).codRestrict _ (by
      intro x
      exact (Submodule.Quotient.mk_eq_zero T).mpr x.property)
  have hi : Function.Injective i := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun v : U => v.val) h))
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (congrArg (fun v : LinearMap.ker p => v.val.val) h)
  have : FiniteDimensional K U := Submodule.finiteDimensional_of_le hUX
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have ht := LinearMap.finrank_le_finrank_of_injective hj
  have hs := Submodule.finrank_mono hr
  have hg := g.finrank_range_add_finrank_ker
  have hp := p.finrank_range_add_finrank_ker
  omega

variable (V : ℕ → Submodule K E) (A B : E →ₗ[K] E)

private def flag : ℕ → ℕ → Submodule K E
  | n, 0 => V (n+1)
  | 0, _+1 => V 0
  | n+1, j+1 => V (n+1) ⊓ (flag n j).comap A

private theorem flag_le (hv : Antitone V) (n j : ℕ) : flag V A n j ≤ V n := by
  cases j with
  | zero => rw [flag]; exact hv (Nat.le_succ _)
  | succ j => cases n with
    | zero => rw [flag]
    | succ n => rw [flag]; exact inf_le_left

private theorem flag_mono (hv : Antitone V)
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n)
    (n j : ℕ) : flag V A n j ≤ flag V A n (j+1) := by
  induction n generalizing j with
  | zero =>
    rw [flag]
    exact flag_le V A hv 0 j
  | succ n ih =>
    cases j with
    | zero =>
      rw [flag, flag, flag]
      exact fun x hx => ⟨hv (Nat.le_succ _) hx, ha (n+1) x hx⟩
    | succ j =>
      rw [flag, flag]
      exact fun _ hx => ⟨hx.1, ih j hx.2⟩

private theorem flag_full (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n) (n : ℕ) :
    flag V A n (n+1) = V n := by
  induction n with
  | zero => rw [flag]
  | succ n ih =>
    rw [flag, ih]
    exact le_antisymm inf_le_left (fun x hx => ⟨hx, ha n x hx⟩)

private theorem flag_B (hb : ∀ n, ∀ x ∈ V (n+1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x))
    (n j : ℕ) (x : E) (hx : x ∈ flag V A (n+1) j) :
    B x ∈ flag V A n j := by
  induction j generalizing n x with
  | zero =>
    rw [flag] at hx ⊢
    exact hb (n+1) x hx
  | succ j ih =>
    rw [flag] at hx
    cases n with
    | zero => rw [flag]; exact hb 0 x hx.1
    | succ n =>
      rw [flag]
      refine ⟨hb (n+1) x hx.1, ?_⟩
      change A (B x) ∈ flag V A n j
      rw [comm]
      exact ih n (A x) hx.2

private theorem flag_detect (comm : ∀ x, A (B x) = B (A x))
    {N : ℕ} (detect : ∀ n < N, ∀ x ∈ V (n+1), A x ∈ V (n+1) →
      B x ∈ V (n+1) → x ∈ V (n+2))
    (n j : ℕ) (hn : n < N) (hj : j ≤ n) (x : E)
    (hx : x ∈ flag V A (n+1) (j+1)) (hy : B x ∈ flag V A n j) :
    x ∈ flag V A (n+1) j := by
  induction j generalizing n x with
  | zero =>
    rw [flag, flag] at hx
    rw [flag] at hy ⊢
    exact detect n hn x hx.1 hx.2 hy
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [flag] at hx hy ⊢
      refine ⟨hx.1, ih n (by omega) (by omega) (A x) hx.2 ?_⟩
      rw [← comm]
      exact hy.2

private theorem adjacent_sum (n : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ j ≤ n, b (j+1) ≤ a j) (hb : ∀ j ≤ n, b j ≤ a j) :
    (n+1) * (∑ j ∈ Finset.range (n+2), b j) ≤
    (n+2) * (∑ j ∈ Finset.range (n+1), a j) := by
  calc
    _ = (∑ j ∈ Finset.range (n+2), j * b j) +
        ∑ j ∈ Finset.range (n+2), (n+1-j) * b j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Nat.add_mul, Nat.add_sub_of_le (by have := Finset.mem_range.mp hj; omega)]
    _ = ∑ j ∈ Finset.range (n+1), ((j+1) * b (j+1) + (n+1-j) * b j) := by
      rw [Finset.sum_range_succ' (fun j => j * b j),
        Finset.sum_range_succ (fun j => (n+1-j) * b j), zero_mul,
        Nat.sub_self, zero_mul, add_zero, add_zero, Finset.sum_add_distrib]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      apply (Nat.add_le_add (Nat.mul_le_mul_left _ (ha j hj'))
        (Nat.mul_le_mul_left _ (hb j hj'))).trans
      rw [← Nat.add_mul, show j + 1 + (n + 1 - j) = n + 2 by omega]

private noncomputable def inc (n j : ℕ) := finrank K (flag V A n (j+1)) - finrank K (flag V A n j)

private theorem sum_inc (hv : Antitone V) [∀ i, FiniteDimensional K (V i)]
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), inc V A n j) =
      finrank K (V n) - finrank K (V (n+1)) := by
  have hs (m : ℕ) : (∑ j ∈ Finset.range m, inc V A n j) + finrank K (V (n+1)) =
      finrank K (flag V A n m) := by
    induction m with
    | zero => rw [Finset.sum_range_zero, zero_add, flag]
    | succ m ih =>
      rw [Finset.sum_range_succ, add_comm _ (inc V A n m), add_assoc, ih, inc]
      have : FiniteDimensional K (flag V A n (m+1)) :=
        Submodule.finiteDimensional_of_le (flag_le V A hv n (m+1))
      exact Nat.sub_add_cancel (Submodule.finrank_mono (flag_mono V A hv ha n m))
  have h := hs (n+1)
  rw [flag_full V A ha n] at h
  omega

/-- Two commuting directions, jointly injective on each positive graded piece,
give the binary homogeneous shadow inequality. -/
theorem shadow_two (hv : Antitone V) [∀ i, FiniteDimensional K (V i)]
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n)
    (hb : ∀ n, ∀ x ∈ V (n+1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x)) (n : ℕ)
    (detect : ∀ i < n+1, ∀ x ∈ V (i+1), A x ∈ V (i+1) →
      B x ∈ V (i+1) → x ∈ V (i+2)) :
    (n+1) * (finrank K (V (n+1)) - finrank K (V (n+2))) ≤
    (n+2) * (finrank K (V n) - finrank K (V (n+1))) := by
  have hfinite (m j : ℕ) : FiniteDimensional K (flag V A m j) :=
    Submodule.finiteDimensional_of_le (flag_le V A hv m j)
  rw [← sum_inc V A hv ha (n+1), ← sum_inc V A hv ha n]
  apply adjacent_sum
  · intro j hj
    apply step_le A _ _ _ _ (flag_mono V A hv ha _ _) (flag_mono V A hv ha _ _)
    · intro x hx
      rw [flag] at hx
      exact hx.2
    · intro x hx h
      rw [flag] at hx ⊢
      exact ⟨hx.1, h⟩
  · intro j hj
    exact step_le B _ _ _ _ (flag_mono V A hv ha _ _) (flag_mono V A hv ha _ _)
      (flag_B V A B hb comm n (j+1))
      (flag_detect V A B comm detect n j (Nat.lt_succ_self _) hj)

end Layers

/-- Discrete maximum principle on a finite interval. -/
private theorem max_principle (h : ℕ → ℤ) (a b : ℕ) (ha : h a = 0) (hb : h b = 0)
    (hconv : ∀ i, a < i → i < b →
      (i : ℤ) * (h i - h (i+1)) ≤ ((i : ℤ)+1) * (h (i-1) - h i)) :
    ∀ i, a ≤ i → i ≤ b → h i ≤ 0 := by
  intro i hi hi'
  by_contra! pos
  let s := Icc a b
  have hmem : i ∈ s := mem_Icc.mpr ⟨hi,hi'⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image s h ⟨i,hmem⟩
  let t := s.filter (fun j => h j = h x)
  have htx : x ∈ t := mem_filter.mpr ⟨hx,rfl⟩
  let y := t.min' ⟨x,htx⟩
  have hty : y ∈ t := min'_mem t _
  obtain ⟨hsy,hy⟩ := mem_filter.mp hty
  have hpos : 0 < h y := by rw [hy]; exact lt_of_lt_of_le pos (hmax i hmem)
  obtain ⟨hay,hyb⟩ := mem_Icc.mp hsy
  have al : a < y := lt_of_le_of_ne hay (by intro he; rw [← he, ha] at hpos; omega)
  have bl : y < b := lt_of_le_of_ne hyb (by intro he; rw [he, hb] at hpos; omega)
  have hprev : y - 1 ∈ s := mem_Icc.mpr ⟨by omega,by omega⟩
  have hp : h (y-1) < h y := by
    rw [hy]
    refine lt_of_le_of_ne (hmax _ hprev) ?_
    intro he
    have : y ≤ y-1 := min'_le t _ (mem_filter.mpr ⟨hprev,he⟩)
    omega
  have hn : h (y+1) ≤ h y := by
    rw [hy]
    exact hmax _ (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hn0 := mul_nonneg (Int.natCast_nonneg y) (sub_nonneg.mpr hn)
  have hp0 := mul_neg_of_pos_of_neg (by omega : 0 < (y:ℤ)+1) (sub_neg.mpr hp)
  exact (not_lt_of_ge (hn0.trans (hconv y al bl))) hp0

private def t (i : ℕ) : ℤ := (i : ℤ) * (i + 1)

private def Curved (u : ℕ → ℤ) (a b : ℕ) : Prop :=
  ∀ i, a < i → i < b →
      (i : ℤ) * (u i - u (i+1)) ≤ ((i : ℤ)+1) * (u (i-1) - u i)

private theorem chord (u : ℕ → ℤ) {a b : ℕ} (hc : Curved u a b)
    (i : ℕ) (ha : a ≤ i) (hb : i ≤ b) :
    (t b - t a) * u i ≤ (t b - t i) * u a + (t i - t a) * u b := by
  let h (j : ℕ) := (t b - t a) * u j - ((t b - t j) * u a + (t j - t a) * u b)
  have hpos : 0 ≤ t b - t a := by
    unfold t
    have hab : (a : ℤ) ≤ b := by omega
    exact sub_nonneg.mpr (mul_le_mul hab (by omega) (by omega) (by omega))
  have hc' : Curved h a b := by
    intro j hj hj'
    have H := mul_le_mul_of_nonneg_left (hc j hj hj') hpos
    unfold h t at *
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_add, Nat.cast_one]
    linarith only [H]
  exact sub_nonpos.mp (max_principle h a b (by unfold h; ring) (by unfold h; ring) hc' i ha hb)

private theorem sum_t (a l : ℕ) :
    3 * (∑ i ∈ range l, (t (a+i) - t a)) =
      (l : ℤ) * (l-1) * (3 * a + l + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold t
    push_cast
    ring

private def cost (a l : ℕ) : ℤ := (l : ℤ) * (l - 1) * (3 * a + l + 1)

/-- An interval of ranks is charged using only its two endpoint values.
The coefficient of each endpoint is integral and the endpoint on the right
is excluded from the sum, so adjacent bounds may be added. -/
private theorem interval (u : ℕ → ℤ) (a l : ℕ) (hc : Curved u a (a+l)) :
    3 * (t (a+l) - t a) * (∑ i ∈ range l, u (a+i)) ≤
      (3 * (t (a+l) - t a) * l - cost a l) * u a + cost a l * u (a+l) := by
  let D := t (a+l) - t a
  have aux : ∀ i ∈ range l, D * u (a+i) ≤
      D * u a + (t (a+i) - t a) * (u (a+l) - u a) := by
    intro i hi
    have hil := mem_range.mp hi
    have hi' := chord u hc (a+i) (by omega) (by omega)
    unfold D
    linarith only [hi']
  have hh := Finset.sum_le_sum aux
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      card_range, nsmul_eq_mul, ← Finset.sum_mul] at hh
  have hi := mul_le_mul_of_nonneg_left hh (by decide : (0:ℤ) ≤ 3)
  rw [mul_add, ← mul_assoc 3 (∑ i ∈ range l, (t (a+i) - t a)), sum_t] at hi
  unfold cost
  unfold D at hi
  linarith only [hi]

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : ℕ → Submodule K E) (A B : E →ₗ[K] E)
    [∀ i, FiniteDimensional K (V i)]

private theorem curved_of_shadow (hv : Antitone V)
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n)
    (hb : ∀ n, ∀ x ∈ V (n+1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x)) {a b : ℕ}
    (detect : ∀ i, i + 1 < b → ∀ x ∈ V (i+1), A x ∈ V (i+1) →
      B x ∈ V (i+1) → x ∈ V (i+2)) :
    Curved (fun n => (finrank K (V n) : ℤ)) a b := by
  intro i hi hi'
  cases i with
  | zero => omega
  | succ j =>
    have eq := shadow_two V A B hv ha hb comm j
      (fun i hi => detect i (by omega))
    have h1 : finrank K (V (j+1)) ≤ finrank K (V j) :=
      Submodule.finrank_mono (hv (Nat.le_succ j))
    have h2 : finrank K (V (j+2)) ≤ finrank K (V (j+1)) :=
      Submodule.finrank_mono (hv (Nat.le_succ (j+1)))
    have h := (Int.ofNat_le.mpr eq)
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub h1,
      Int.natCast_sub h2] at h
    push_cast at h ⊢
    rw [add_assoc (j : ℤ) 1 1]
    exact h

/-- Control a half-open interval of dimensions by its two endpoints.
The coefficients are integers after cancelling the length of the interval. -/
theorem sum_finrank_le (hv : Antitone V)
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n)
    (hb : ∀ n, ∀ x ∈ V (n+1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x)) (a l : ℕ)
    (detect : ∀ i < a+l, ∀ x ∈ V (i+1), A x ∈ V (i+1) →
      B x ∈ V (i+1) → x ∈ V (i+2)) :
    3 * (2*a+l+1) * (∑ i ∈ range l, finrank K (V (a+i))) ≤
      (l+1) * (3*a+2*l+1) * finrank K (V a) +
      (l-1) * (3*a+l+1) * finrank K (V (a+l)) := by
  cases l with
  | zero => simp
  | succ l =>
    have h := interval (fun i => (finrank K (V i) : ℤ)) a (l+1)
      (curved_of_shadow V A B hv ha hb comm (fun i hi => detect i (by omega)))
    rw [Nat.succ_sub_one]
    apply Int.ofNat_le.mp
    unfold t cost at h
    push_cast at h ⊢
    apply le_of_mul_le_mul_left _ (show 0 < (l : ℤ) + 1 by omega)
    linarith only [h]

/-- If the terminal space is zero, the second term drops out entirely. -/
theorem prefix_sum_le (hv : Antitone V)
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n)
    (hb : ∀ n, ∀ x ∈ V (n+1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x)) (l : ℕ)
    (detect : ∀ i < l, ∀ x ∈ V (i+1), A x ∈ V (i+1) →
      B x ∈ V (i+1) → x ∈ V (i+2)) :
    3 * (∑ i ∈ range l, finrank K (V i)) ≤
      (2*l+1) * finrank K (V 0) + (l-1) * finrank K (V l) := by
  have h := sum_finrank_le V A B hv ha hb comm 0 l (by rwa [Nat.zero_add])
  have rank_zero_add (i : ℕ) : finrank K (V (0+i)) = finrank K (V i) :=
    congrArg (fun j => finrank K (V j)) (Nat.zero_add i)
  simp only [rank_zero_add, Nat.mul_zero, Nat.zero_add] at h
  apply Nat.le_of_mul_le_mul_left (c := l+1) _ (Nat.succ_pos _)
  linarith only [h]

/-- The codimension in the initial layer grows at most quadratically.
Only detection through order `s - 1` is required. -/
theorem codim_ratio (hv : Antitone V)
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n)
    (hb : ∀ n, ∀ x ∈ V (n+1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x)) {r s : ℕ} (hrs : r ≤ s)
    (detect : ∀ i, i + 1 < s → ∀ x ∈ V (i+1), A x ∈ V (i+1) →
      B x ∈ V (i+1) → x ∈ V (i+2)) :
    r * (r+1) * (finrank K (V 0) - finrank K (V s)) ≤
      s * (s+1) * (finrank K (V 0) - finrank K (V r)) := by
  have h := chord (fun i => (finrank K (V i) : ℤ))
    (curved_of_shadow V A B hv ha hb comm detect) r (Nat.zero_le r) hrs
  have bd (i : ℕ) : finrank K (V i) ≤ finrank K (V 0) :=
    Submodule.finrank_mono (hv (Nat.zero_le i))
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (bd s), Int.natCast_mul,
    Int.natCast_mul, Int.natCast_sub (bd r)]
  unfold t at h
  push_cast at h ⊢
  linarith only [h]

private theorem sum_quadratic (t : ℕ) :
    3 * (∑ r ∈ Icc 1 t, r * (r+1)) = t * (t+1) * (t+2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by ext; simp; omega
    rw [he, sum_insert (by simp), mul_add, ih]
    ring

/-- Bound the initial terms using only the ratio at one endpoint and its dimension
bound. This form also applies to dimensions obtained by methods other than commuting maps. -/
theorem sum_lt_of_tail {C N s v tail target : ℕ} {d : ℕ → ℕ}
    (ratio : ∀ r ≤ s, r * (r+1) * (C - d s) ≤ s * (s+1) * (C - d r))
    (bd : ∀ r ≤ s, d r ≤ C) (pos : 0 < s) (hs : s ≤ N) (hv : d s ≤ v)
    (htail : (∑ r ∈ Icc s N, d r) ≤ tail)
    (hcheck : (s-1) * (2*C+v) + 3*tail < 3*target) :
    (∑ r ∈ Icc 1 N, d r) < target := by
  have prefixBound : 3 * (∑ r ∈ Icc 1 (s-1), d r) ≤ (s-1) * (2*C+v) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [Nat.succ_sub_one]
    let m := (t+1)*(t+2)
    have h (r : ℕ) (hr : r ∈ Icc 1 t) :
        r * (r+1) * (C-v) + m * d r ≤ m * C := by
      have hrt := (mem_Icc.mp hr).2.trans (Nat.le_succ _)
      have h1 := (Nat.mul_le_mul_left (r*(r+1)) (Nat.sub_le_sub_left hv C)).trans
        (ratio r hrt)
      apply le_trans (Nat.add_le_add_right h1 _)
      change m * (C-d r) + m * d r ≤ m * C
      rw [← mul_add, Nat.sub_add_cancel (bd r hrt)]
    have hh := sum_le_sum h
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, Nat.card_Icc, smul_eq_mul,
      Nat.add_sub_cancel] at hh
    have h3 := Nat.mul_le_mul_left 3 hh
    rw [mul_add, ← mul_assoc, sum_quadratic] at h3
    have e : t * (t+1) * (t+2) = t*m := by unfold m; ring
    rw [e] at h3
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by unfold m; positivity)
    nlinarith only [h3, Nat.mul_le_mul_left (t*m) (show C ≤ (C-v)+v by omega)]
  have sp : Icc 1 N = Icc 1 (s-1) ∪ Icc s N := by ext; simp; omega
  rw [sp, sum_union (by rw [disjoint_left]; intro r h1 h2; simp at h1 h2; omega)]
  omega

end ArkLib.TwoDirectionFiltration
