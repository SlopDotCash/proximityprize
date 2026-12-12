/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TraceBandLink

/-! # From full forward contact to the weight-eight block estimates

A jet is given by its bivariate coefficients at each of the 52 positive
monomials. At a fixed received point use the global coefficients of the
substitution Y₀ - y = TZ₀ and Yᵢ = Zᵢ₋₁ + TZᵢ. These are indexed by the
parameter power, zeroth exponent and four positive exponents of the output.
No vanishing conditions on individual input summands are assumed.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

open Finset Polynomial

namespace ProximityGap.TraceBands.Forward

private def keys : List Key :=
  ((List.range 9).flatMap fun i => (List.range 5).flatMap fun j =>
    (List.range 3).flatMap fun a => (List.range 2).map fun r =>
      (⟨i,j,a,r⟩ : Key)).filter fun f => decide (wt f ≤ 8)

def support : Finset Key := keys.toFinset

theorem mem_support (e : Key) : e ∈ support ↔ wt e ≤ 8 ∧ e.r ≤ 1 := by
  simp only [support, List.mem_toFinset, keys, List.mem_filter, List.mem_flatMap,
    List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, -, j, -, a, -, r, hr, rfl⟩, hw⟩
    exact ⟨hw, Nat.le_of_lt_succ hr⟩
  · rintro ⟨hw,hr⟩
    unfold wt at hw
    exact ⟨⟨e.i, by omega, e.j, by omega, e.a, by omega, e.r, by omega, rfl⟩, hw⟩

/-- Number of ways to choose the upper slots. Starting at slot four the
output determines each choice uniquely. Impossible choices give zero. -/
def ways (k f : Key) : ℕ :=
  let x := k.a + k.r - f.r
  let y := k.j + x - f.a
  let z := k.i + y - f.j
  if k.r ≤ f.r ∧ f.r ≤ k.a + k.r ∧ x ≤ f.a ∧ f.a ≤ k.j + x ∧
      y ≤ f.j ∧ f.j ≤ k.i + y ∧ z ≤ f.i then
    f.r.choose k.r * f.a.choose x * f.j.choose y * f.i.choose z
  else 0

theorem ways_bounds {k f : Key} (h : ways k f ≠ 0) :
    len k ≤ len f ∧ wt f ≤ wt k + len f := by
  unfold ways at h
  dsimp only at h
  split at h
  · unfold len wt
    omega
  · contradiction

private def sign (f : Key) : ℤ := (-1)^(wt f)

private def check : Bool := keys.all fun f => keys.all fun e =>
  decide ((keys.map fun k =>
    if ways k f = 0 then (0 : ℤ)
    else (entry e k : ℤ) * (sign k * (ways k f : ℤ))).sum =
      if e = f then sign f else 0)

set_option maxHeartbeats 8000000 in
private theorem checked : check = true := by decide +kernel

private theorem inverse_int {e f : Key} (he : e ∈ support) (hf : f ∈ support) :
    ∑ k ∈ support, (entry e k : ℤ) * (sign k * (ways k f : ℤ)) =
      if e = f then sign f else 0 := by
  have h := checked
  simp only [check, List.all_eq_true, decide_eq_true_eq] at h
  have hn : keys.Nodup := by decide +kernel
  unfold support at he hf ⊢
  rw [List.sum_toFinset _ hn, ← h f (List.mem_toFinset.mp hf) e (List.mem_toFinset.mp he)]
  congr 1
  apply List.map_congr_left
  intro k _
  by_cases hz : ways k f = 0 <;> simp [hz]

variable {K : Type*} [Field K]

noncomputable section

/-- Inverse matrix identity for a general field. -/
private theorem inverse_field {e f : Key} (he : e ∈ support) (hf : f ∈ support) :
    ∑ k ∈ support, (entry e k : K) * ((sign k : K) * (ways k f : K)) =
      if e = f then (sign f : K) else 0 := by
  have h := congrArg (fun z : ℤ => (z : K)) (inverse_int he hf)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, apply_ite, Int.cast_zero] using h

/-- Coefficient at T^u (Y₀-y)^j in the translated bivariate input. -/
def translated (B : Key → K[X][X]) (a y : K) (f : Key) (u j : ℕ) : K :=
  (taylor a ((taylor (C y) (B f)).coeff j)).coeff u

/-- Coefficient at T^q Z₀^d Z^k after the forward substitution.
For each source f the parameter power spent is
d + len k + wt k - wt f, and the input ordinate power is d + len k - len f. -/
def output (B : Key → K[X][X]) (a y : K) (q d : ℕ) (k : Key) : K :=
  ∑ f ∈ support, (ways k f : K) *
    if len f ≤ d + len k ∧ d + len k + wt k ≤ q + wt f then
      translated B a y f (q + wt f - (d + len k + wt k)) (d + len k - len f)
    else 0

/-- Global forward contact, with cancellations between all source terms. -/
def Contact (B : Key → K[X][X]) (a y : K) (g : ℕ) : Prop :=
  ∀ q d k, q < g → output B a y q d k = 0

private def source (B : Key → K[X][X]) (a y : K) (u t : ℕ) (f : Key) : K :=
  if len f ≤ t ∧ 8 ≤ u + wt f then translated B a y f (u + wt f - 8) (t - len f)
  else 0

private def column (B : Key → K[X][X]) (a y : K) (u t : ℕ) (k : Key) : K :=
  (sign k : K) * ∑ f ∈ support, (ways k f : K) * source B a y u t f

private theorem column_zero {B : Key → K[X][X]} {a y : K} {g u t : ℕ} {k : Key}
    (hc : Contact B a y g) (hl : wt k + u + t < g + 8) :
    column B a y u t k = 0 := by
  unfold column
  suffices ∑ f ∈ support, (ways k f : K) * source B a y u t f = 0 by rw [this, mul_zero]
  by_cases hh : len k ≤ t ∧ 8 ≤ wt k + u + t
  · rw [← hc (wt k + u + t - 8) (t - len k) k (by omega)]
    apply sum_congr rfl
    intro f _
    unfold source
    congr 1
    split <;> split
    · congr 1 <;> omega
    · omega
    · omega
    · rfl
  · apply sum_eq_zero
    intro f _
    by_cases hz : ways k f = 0
    · simp [hz]
    obtain ⟨h₁,h₂⟩ := ways_bounds hz
    have : ¬(len f ≤ t ∧ 8 ≤ u + wt f) := by omega
    simp [source, this]

private theorem row_value (B : Key → K[X][X]) (a y : K) (u t : ℕ)
    {e : Key} (he : e ∈ support) :
    row support (column B a y u t) e = (sign e : K) * source B a y u t e := by
  unfold row column
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ f ∈ support, (if e = f then (sign f : K) else 0) * source B a y u t f := by
      apply sum_congr rfl
      intro f hf
      rw [← inverse_field he hf, Finset.sum_mul]
      simp only [mul_assoc]
    _ = _ := by simp [ite_mul, he]

/-- Grouping yields the complete block hypotheses at every parameter
and ordinate power. The input needs only a shortest top key and contact. -/
theorem isBlock_of_contact {B : Key → K[X][X]} {a y : K} {g : ℕ} {e : Key}
    (hw : wt e = 8) (hr : e.r ≤ 1)
    (hmin : ∀ f ∈ support, wt f = 8 → len f < len e → B f = 0)
    (hc : Contact B a y g) (u j : ℕ) :
    IsBlock g u j e (translated B a y e u j) := by
  let t := j + len e
  let S := support.filter fun k => g + 8 ≤ wt k + u + t
  let v := column B a y u t
  let Q := ∑ k ∈ S, term k (v k)
  have hall (f : Key) : extract f Q = row support v f := by
    rw [show Q = ∑ k ∈ S, term k (v k) from rfl, extract_block]
    apply Finset.sum_subset (filter_subset _ _)
    intro k hk hn
    have hlt : wt k + u + t < g + 8 := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hk,h⟩)
    rw [show v k = 0 from column_zero hc hlt, mul_zero]
  have hval (f : Key) (hf : f ∈ support) :
      extract f Q = (sign f : K) * source B a y u t f := by
    rw [hall]
    exact row_value B a y u t hf
  have hbad (f : Key) (hf : 1 < f.r) : extract f Q = 0 := by
    rw [hall]
    apply sum_eq_zero
    intro k hk
    have hk' := ((mem_support k).mp hk).2
    simp [entry, Nat.choose_eq_zero_of_lt (show k.r < f.r by omega)]
  refine ⟨S, v, Q, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hval e ((mem_support e).mpr ⟨hw.le,hr⟩)]
    simp [source, sign, hw, t]
  · intro k hk
    obtain ⟨hk,hb⟩ := mem_filter.mp hk
    exact ⟨((mem_support k).mp hk).1, ((mem_support k).mp hk).2, by dsimp [t] at hb; omega⟩
  · intro f hf
    by_cases hr' : f.r ≤ 1
    · rw [hval f ((mem_support f).mpr ⟨by omega,hr'⟩)]
      simp [source, show ¬8 ≤ u + wt f by omega]
    · exact hbad f (by omega)
  · intro f hf hl
    by_cases hr' : f.r ≤ 1
    · have hm := (mem_support f).mpr ⟨hf.le,hr'⟩
      rw [hval f hm]
      simp [source, translated, hmin f hm hf hl]
    · exact hbad f (by omega)

theorem length_of_contact {B : Key → K[X][X]} {a y : K} {g u j : ℕ} {e : Key}
    (hchar : (637560 : K) ≠ 0) (hw : wt e = 8) (hr : e.r ≤ 1)
    (hmin : ∀ f ∈ support, wt f = 8 → len f < len e → B f = 0)
    (hc : Contact B a y g) (hne : translated B a y e u j ≠ 0) :
    g + loss (len e) u ≤ j + len e + u := by
  obtain ⟨S,v,Q,hq,hb,hs,hlow,hshort⟩ := isBlock_of_contact hw hr hmin hc u j
  exact polynomial_length_bound hchar hw hr hq (hb.symm ▸ hne) hs hlow hshort

theorem primitive_of_contact {B : Key → K[X][X]} {a y : K} {g : ℕ} {e : Key}
    {c : K[X]} {P R : K[X][X]}
    (hchar : (637560 : K) ≠ 0) (hw : wt e = 8) (hr : e.r ≤ 1) (hl : len e = 6)
    (hmin : ∀ f ∈ support, wt f = 8 → len f < len e → B f = 0)
    (hc : Contact B a y g) (hb : B e = C c * (P * R))
    (hcc : c ≠ 0) (hP : P.map (evalRingHom a) ≠ 0) (hR : R.map (evalRingHom a) ≠ 0) :
    (g - (R.map (evalRingHom a)).rootMultiplicity y) + 9 ≤
      TraceCentre.ceiling (c.rootMultiplicity a) + (P.map (evalRingHom a)).rootMultiplicity y := by
  apply contact_of_blocks hchar hw hr hl hcc hP hR
  intro u j
  have h := isBlock_of_contact hw hr hmin hc u j
  unfold translated at h
  rw [hb] at h
  exact h

#print axioms isBlock_of_contact
#print axioms length_of_contact
#print axioms primitive_of_contact

end

end ProximityGap.TraceBands.Forward
