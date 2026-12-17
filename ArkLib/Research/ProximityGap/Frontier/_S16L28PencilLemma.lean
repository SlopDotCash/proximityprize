/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-! # The local object at agreement `k + r`: a pencil of degree `r + 1` (swarm 2026-12-16, lane 28)

Setting of `docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md` §0. A received
word modulo `RS[K, G, k]` is a functional `Φ` on `K[X]_{<N}`; a set `T` of `e = N - r` sites is a
raw member at agreement `k + r` iff `Φ (X^j Z_T) = 0` for `j < r`, and then
`Φ = ∑_{x ∈ T} c_x ev_x` on `K[X]_{<N}` (error vector `c`). Theorem R1 of that survey (agreement
`k + 1`) rests on Lemma 3.2: for `r = 1` the members through `T \ {x, y}` are the 2-cycles of one
Moebius involution. This file proves the statement for every `r`, in the form used by lane 28:

* `sum_pow_div_dS`: `∑_{x ∈ S} x^j / Z_S'(x) = 0` for `j + 2 ≤ |S|` (from Mathlib's
  `Lagrange.coeff_eq_sum`).
* `const_of_moments`: conversely, a weight vector `u` on `S` with `∑ u_x x^j = 0` for all
  `j + 2 ≤ |S|` satisfies `u_x Z_S'(x) = u_{x'} Z_S'(x')` for all `x, x' ∈ S`.
* `pencil_iff` (**pencil lemma**): for `S ⊆ T`, `R = T \ S`, `|S| = r + 1` and any polynomial `F`,
  `Φ (X^j Z_R F) = 0` for all `j < r`  iff  `F(x) · ν(x)` is constant on `S`, where
  `ν(x) = c_x Z_R(x) Z_S'(x)` (`= c_x Z_T'(x)`, `dS_split`). The admissible `F` of degree
  `≤ r + 1` therefore form the pencil spanned by `Z_S` and the interpolant of `1/ν` on `S`.
* `member_iff`: the raw members `R ∪ S'` through `R` are exactly the sets `S'` (disjoint from
  `R`) with `Z_{S'} · ν` constant on `S`.
* `members_disjoint`: if `T` is an exact member (`c_x ≠ 0` on `S`), two different monic members
  `S', S''` of size `|S|` through `R` are disjoint. So the members through `R` are fibres of one
  rational map of degree `r + 1` (for `r = 1`: the 2-cycles of an involution; for `r = 2`: the
  fibres of a degree-3 map, i.e. a pencil of binary cubics).

What this is and is not: an exact, field-independent description of the local object at
agreement `k + r`. It bounds no list by itself. The number of fibres of a degree-3 map inside
`μ_{2^ν}` (at most 3 for `n ≤ 128`, exact probe `scripts/probes/s16_l28_cubic_fibres.c`) is
a separate computational statement, not proved here.
-/

set_option autoImplicit false

namespace ProximityGap.S16L28

open Finset Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- `dS S x = ∏_{y ∈ S, y ≠ x} (x - y)`; for `x ∈ S` this is `Z_S'(x)`. -/
def dS (S : Finset K) (x : K) : K := ∏ y ∈ S.erase x, (x - y)

/-- The locator `Z_A = ∏_{y ∈ A} (X - y)`. -/
noncomputable def loc (A : Finset K) : K[X] := ∏ y ∈ A, (X - C y)

/-- The centre functional `Φ f = ∑_{x ∈ T} c_x f(x)` of an error vector `c` supported on `T`. -/
def phi (T : Finset K) (c : K → K) (f : K[X]) : K := ∑ x ∈ T, c x * f.eval x

theorem eval_loc (A : Finset K) (x : K) : (loc A).eval x = ∏ y ∈ A, (x - y) := by
  simp [loc, eval_prod]

theorem eval_loc_eq_zero {A : Finset K} {x : K} (hx : x ∈ A) : (loc A).eval x = 0 := by
  rw [eval_loc]
  exact prod_eq_zero hx (sub_self x)

theorem eval_loc_ne_zero {A : Finset K} {x : K} (hx : x ∉ A) : (loc A).eval x ≠ 0 := by
  rw [eval_loc, prod_ne_zero_iff]
  intro y hy h
  exact hx (by rw [sub_eq_zero.mp h]; exact hy)

theorem dS_ne_zero (S : Finset K) (x : K) : dS S x ≠ 0 := by
  rw [dS, prod_ne_zero_iff]
  intro y hy h
  rw [sub_eq_zero] at h
  subst h
  simp at hy

theorem loc_union {A B : Finset K} (h : Disjoint A B) : loc (A ∪ B) = loc A * loc B := by
  simp [loc, prod_union h]

/-- `Z_T'(x) = Z_R(x) Z_S'(x)` for `x ∈ S`, `R = T \ S`. -/
theorem dS_split {T S : Finset K} (hST : S ⊆ T) {x : K} (hx : x ∈ S) :
    dS T x = (loc (T \ S)).eval x * dS S x := by
  have hxT : x ∉ T \ S := fun h => (mem_sdiff.mp h).2 hx
  have hdecomp : T.erase x = (T \ S) ∪ S.erase x := by
    ext y
    simp only [mem_erase, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hyx, hyT⟩
      by_cases hyS : y ∈ S
      · exact Or.inr ⟨hyx, hyS⟩
      · exact Or.inl ⟨hyT, hyS⟩
    · rintro (⟨hyT, hyS⟩ | ⟨hyx, hyS⟩)
      · exact ⟨fun h => hyS (h ▸ hx), hyT⟩
      · exact ⟨hyx, hST hyS⟩
  have hdisj : Disjoint (T \ S) (S.erase x) := by
    rw [disjoint_left]
    intro y hy hy'
    exact (mem_sdiff.mp hy).2 (mem_of_mem_erase hy')
  rw [dS, hdecomp, prod_union hdisj, eval_loc, dS]

/-- Vanishing moments: `∑_{x ∈ S} x^j / Z_S'(x) = 0` whenever `j + 2 ≤ |S|`. -/
theorem sum_pow_div_dS (S : Finset K) {j : ℕ} (hj : j + 2 ≤ S.card) :
    ∑ x ∈ S, x ^ j / dS S x = 0 := by
  have hdeg : (X ^ j : K[X]).degree < (S.card : WithBot ℕ) := by
    rw [degree_X_pow]
    exact_mod_cast (by omega : j < S.card)
  have h := Lagrange.coeff_eq_sum (s := S) (v := id) (Set.injOn_id _) hdeg
  have hne : S.card - 1 ≠ j := by omega
  simp only [coeff_X_pow, hne, ↓reduceIte, eval_pow, eval_X, id_eq] at h
  simp only [dS]
  exact h.symm

/-- Converse: weights `u` on `S` orthogonal to `1, x, …, x^{|S|-2}` are proportional to
`1 / Z_S'`. -/
theorem const_of_moments (S : Finset K) (u : K → K)
    (h : ∀ j, j + 2 ≤ S.card → ∑ x ∈ S, u x * x ^ j = 0) :
    ∀ x ∈ S, ∀ x' ∈ S, u x * dS S x = u x' * dS S x' := by
  intro x hx x' hx'
  by_cases hxx : x = x'
  · rw [hxx]
  -- the test polynomial vanishing on `S \ {x, x'}`
  set A := (S.erase x).erase x' with hA
  have hx'A : x' ∈ S.erase x := mem_erase.mpr ⟨Ne.symm hxx, hx'⟩
  have hxA : x ∈ S.erase x' := mem_erase.mpr ⟨hxx, hx⟩
  have hcardA : A.card + 2 = S.card := by
    rw [hA, card_erase_of_mem hx'A, card_erase_of_mem hx]
    have : 2 ≤ S.card := by
      have h2 : ({x, x'} : Finset K) ⊆ S := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact hx
        · rw [mem_singleton.mp hy]; exact hx'
      have := card_le_card h2
      rw [card_pair hxx] at this
      exact this
    omega
  -- orthogonality to every polynomial of degree ≤ |S| - 2
  have horth : ∑ z ∈ S, u z * (loc A).eval z = 0 := by
    have hdeg : (loc A).natDegree = A.card := by
      simp only [loc]
      rw [natDegree_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)]
      simp
    calc ∑ z ∈ S, u z * (loc A).eval z
        = ∑ z ∈ S, u z * ∑ i ∈ range ((loc A).natDegree + 1), (loc A).coeff i * z ^ i := by
          refine sum_congr rfl fun z _ => ?_
          rw [eval_eq_sum_range]
      _ = ∑ i ∈ range ((loc A).natDegree + 1), (loc A).coeff i * ∑ z ∈ S, u z * z ^ i := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
          ring
      _ = 0 := by
          refine sum_eq_zero fun i hi => ?_
          rw [h i (by rw [mem_range] at hi; omega), mul_zero]
  -- only `x` and `x'` survive
  have hsplit : ∑ z ∈ S, u z * (loc A).eval z
      = u x * (loc A).eval x + u x' * (loc A).eval x' := by
    rw [← add_sum_erase S _ hx, ← add_sum_erase (S.erase x) _ hx'A]
    have hrest : ∑ z ∈ (S.erase x).erase x', u z * (loc A).eval z = 0 :=
      sum_eq_zero fun z hz => by rw [eval_loc_eq_zero (by rw [hA]; exact hz), mul_zero]
    rw [hrest, add_zero]
  have hdx : dS S x = (x - x') * (loc A).eval x := by
    rw [dS, ← mul_prod_erase (S.erase x) _ hx'A, eval_loc]
  have hdx' : dS S x' = (x' - x) * (loc A).eval x' := by
    have hA' : A = (S.erase x').erase x := by rw [hA, erase_right_comm]
    rw [dS, ← mul_prod_erase (S.erase x') _ hxA, eval_loc, hA']
  rw [hdx, hdx']
  have key : u x * (loc A).eval x = -(u x' * (loc A).eval x') := by
    rw [hsplit] at horth
    linear_combination horth
  linear_combination (x - x') * key

/-- **Pencil lemma.** For `S ⊆ T`, `R = T \ S` and any polynomial `F`, the conditions
`Φ (X^j Z_R F) = 0` (`j + 2 ≤ |S|`, i.e. `j < r` with `|S| = r + 1`) hold iff
`F(x) · c_x Z_R(x) Z_S'(x)` is constant on `S`. -/
theorem pencil_iff (T S : Finset K) (hST : S ⊆ T) (c : K → K) (F : K[X]) :
    (∀ j, j + 2 ≤ S.card → phi T c (X ^ j * loc (T \ S) * F) = 0) ↔
      ∃ l : K, ∀ x ∈ S, F.eval x * (c x * (loc (T \ S)).eval x * dS S x) = l := by
  set u : K → K := fun x => c x * (loc (T \ S)).eval x * F.eval x with hu
  have hphi : ∀ j, phi T c (X ^ j * loc (T \ S) * F) = ∑ x ∈ S, u x * x ^ j := by
    intro j
    rw [phi]
    have hsub : ∑ x ∈ S, c x * (X ^ j * loc (T \ S) * F).eval x
        = ∑ x ∈ T, c x * (X ^ j * loc (T \ S) * F).eval x := by
      refine sum_subset hST fun x hxT hxS => ?_
      rw [eval_mul, eval_mul, eval_loc_eq_zero (mem_sdiff.mpr ⟨hxT, hxS⟩)]
      ring
    rw [← hsub]
    refine sum_congr rfl fun x _ => ?_
    simp only [hu, eval_mul, eval_pow, eval_X]
    ring
  constructor
  · intro h
    have hm : ∀ j, j + 2 ≤ S.card → ∑ x ∈ S, u x * x ^ j = 0 := fun j hj => by
      rw [← hphi j]; exact h j hj
    have hc := const_of_moments S u hm
    rcases S.eq_empty_or_nonempty with hS | ⟨x0, hx0⟩
    · exact ⟨0, by simp [hS]⟩
    · refine ⟨u x0 * dS S x0, fun x hx => ?_⟩
      rw [← hc x hx x0 hx0]
      simp only [hu]
      ring
  · rintro ⟨l, hl⟩ j hj
    rw [hphi j]
    have hux : ∀ x ∈ S, u x = l / dS S x := by
      intro x hx
      rw [eq_div_iff (dS_ne_zero S x), ← hl x hx]
      simp only [hu]
      ring
    rw [sum_congr rfl fun x hx => by rw [hux x hx]]
    have := sum_pow_div_dS S hj
    calc ∑ x ∈ S, l / dS S x * x ^ j = l * ∑ x ∈ S, x ^ j / dS S x := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          ring
      _ = 0 := by rw [this, mul_zero]

/-- Members through `R = T \ S`: `R ∪ S'` (with `S'` disjoint from `R`) is a raw member iff
`Z_{S'} · ν` is constant on `S`, `ν(x) = c_x Z_R(x) Z_S'(x)`. -/
theorem member_iff (T S S' : Finset K) (hST : S ⊆ T) (hdisj : Disjoint (T \ S) S')
    (c : K → K) :
    (∀ j, j + 2 ≤ S.card → phi T c (X ^ j * loc ((T \ S) ∪ S')) = 0) ↔
      ∃ l : K, ∀ x ∈ S, (loc S').eval x * (c x * (loc (T \ S)).eval x * dS S x) = l := by
  rw [← pencil_iff T S hST c (loc S')]
  simp only [loc_union hdisj, mul_assoc]

/-- Two different members through `R` of the same size `|S|` are disjoint, when `T` is an exact
member on `S` (`c_x ≠ 0` there): the members through `R` are the fibres of one rational map of
degree `|S| = r + 1`. -/
theorem members_disjoint (T S S₁ S₂ : Finset K) (hST : S ⊆ T) (c : K → K)
    (hc : ∀ x ∈ S, c x ≠ 0)
    (h₁ : Disjoint (T \ S) S₁) (h₂ : Disjoint (T \ S) S₂)
    (hcard₁ : S₁.card = S.card) (hcard₂ : S₂.card = S.card)
    (m₁ : ∀ j, j + 2 ≤ S.card → phi T c (X ^ j * loc ((T \ S) ∪ S₁)) = 0)
    (m₂ : ∀ j, j + 2 ≤ S.card → phi T c (X ^ j * loc ((T \ S) ∪ S₂)) = 0)
    (hne : S₁ ≠ S₂) : Disjoint S₁ S₂ := by
  obtain ⟨l₁, hl₁⟩ := (member_iff T S S₁ hST h₁ c).mp m₁
  obtain ⟨l₂, hl₂⟩ := (member_iff T S S₂ hST h₂ c).mp m₂
  set ν : K → K := fun x => c x * (loc (T \ S)).eval x * dS S x with hν
  have hR : ∀ x ∈ S, x ∉ T \ S := fun x hx h => (mem_sdiff.mp h).2 hx
  have hνne : ∀ x ∈ S, ν x ≠ 0 := fun x hx =>
    mul_ne_zero (mul_ne_zero (hc x hx) (eval_loc_ne_zero (hR x hx))) (dS_ne_zero S x)
  -- G = l₂ Z_{S₁} - l₁ Z_{S₂} vanishes on S
  set G : K[X] := C l₂ * loc S₁ - C l₁ * loc S₂ with hG
  have hGS : ∀ x ∈ S, G.eval x = 0 := by
    intro x hx
    have e1 := hl₁ x hx
    have e2 := hl₂ x hx
    have hν0 := hνne x hx
    simp only [hG, eval_sub, eval_mul, eval_C]
    apply mul_right_cancel₀ hν0
    simp only [zero_mul]
    change (loc S₁).eval x * ν x = l₁ at e1
    change (loc S₂).eval x * ν x = l₂ at e2
    linear_combination l₂ * e1 - l₁ * e2
  have hmon₁ : (loc S₁).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hmon₂ : (loc S₂).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hdeg₁ : (loc S₁).natDegree = S.card := by
    simp only [loc]; rw [natDegree_prod_of_monic _ _ fun y _ => monic_X_sub_C y]; simp [hcard₁]
  have hdeg₂ : (loc S₂).natDegree = S.card := by
    simp only [loc]; rw [natDegree_prod_of_monic _ _ fun y _ => monic_X_sub_C y]; simp [hcard₂]
  rw [disjoint_left]
  intro y hy₁ hy₂
  have hyS : y ∉ S := by
    intro hyS
    -- then l₁ = 0, so Z_{S₁} vanishes on S, so S₁ = S; likewise S₂ = S
    have l10 : l₁ = 0 := by rw [← hl₁ y hyS, eval_loc_eq_zero hy₁, zero_mul]
    have l20 : l₂ = 0 := by rw [← hl₂ y hyS, eval_loc_eq_zero hy₂, zero_mul]
    have sub : ∀ (S' : Finset K), S'.card = S.card →
        (∀ x ∈ S, (loc S').eval x * ν x = 0) → S' = S := by
      intro S' hc' hz
      have hsub : S ⊆ S' := by
        intro x hx
        have := hz x hx
        rcases mul_eq_zero.mp this with h | h
        · rw [eval_loc] at h
          obtain ⟨z, hz', hz0⟩ := prod_eq_zero_iff.mp h
          rw [sub_eq_zero.mp hz0]; exact hz'
        · exact absurd h (hνne x hx)
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    have e₁ : S₁ = S := sub S₁ hcard₁ fun x hx => by rw [← l10]; exact hl₁ x hx
    have e₂ : S₂ = S := sub S₂ hcard₂ fun x hx => by rw [← l20]; exact hl₂ x hx
    exact hne (e₁.trans e₂.symm)
  -- G has |S| + 1 roots and degree ≤ |S|, so G = 0
  have hGy : G.eval y = 0 := by
    simp only [hG, eval_sub, eval_mul, eval_C, eval_loc_eq_zero hy₁, eval_loc_eq_zero hy₂]
    ring
  have hGdeg : G.degree < ((insert y S).card : WithBot ℕ) := by
    rw [card_insert_of_notMem hyS]
    have h1 : (C l₂ * loc S₁).degree ≤ S.card := by
      calc (C l₂ * loc S₁).degree ≤ (C l₂).degree + (loc S₁).degree := degree_mul_le _ _
        _ ≤ 0 + (loc S₁).degree := by gcongr; exact degree_C_le
        _ = S.card := by rw [zero_add, degree_eq_natDegree hmon₁.ne_zero, hdeg₁]
    have h2 : (C l₁ * loc S₂).degree ≤ S.card := by
      calc (C l₁ * loc S₂).degree ≤ (C l₁).degree + (loc S₂).degree := degree_mul_le _ _
        _ ≤ 0 + (loc S₂).degree := by gcongr; exact degree_C_le
        _ = S.card := by rw [zero_add, degree_eq_natDegree hmon₂.ne_zero, hdeg₂]
    calc G.degree ≤ max (C l₂ * loc S₁).degree (C l₁ * loc S₂).degree := degree_sub_le _ _
      _ ≤ S.card := max_le h1 h2
      _ < ((S.card + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self _
  have hG0 : G = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (insert y S) hGdeg
    (fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact hGy
      · exact hGS x hx)
  -- compare leading coefficients: l₂ = l₁, then Z_{S₁} = Z_{S₂}
  have hcoef := congrArg (fun P : K[X] => P.coeff S.card) hG0
  simp only [hG, coeff_sub, coeff_C_mul, coeff_zero] at hcoef
  have lc1 : (loc S₁).coeff S.card = 1 := by
    rw [← hdeg₁]; exact hmon₁
  have lc2 : (loc S₂).coeff S.card = 1 := by
    rw [← hdeg₂]; exact hmon₂
  rw [lc1, lc2, mul_one, mul_one, sub_eq_zero] at hcoef
  have hl0 : l₁ ≠ 0 := by
    intro h0
    -- then Z_{S₁} vanishes on S, but y ∈ S₁ \ S and |S₁| = |S| (pigeonhole)
    have hsub : S ⊆ S₁ := by
      intro x hx
      have := hl₁ x hx
      rw [h0] at this
      rcases mul_eq_zero.mp this with h | h
      · rw [eval_loc] at h
        obtain ⟨z, hz', hz0⟩ := prod_eq_zero_iff.mp h
        rw [sub_eq_zero.mp hz0]; exact hz'
      · exact absurd h (hνne x hx)
    have := card_le_card (insert_subset hy₁ hsub)
    rw [card_insert_of_notMem hyS] at this
    omega
  have hloc : loc S₁ = loc S₂ := by
    have : C l₁ * loc S₁ = C l₁ * loc S₂ := by
      rw [hG, hcoef] at hG0
      exact sub_eq_zero.mp hG0
    exact mul_left_cancel₀ (by simpa using hl0) this
  apply hne
  ext z
  constructor
  · intro hz
    have h0 : (loc S₂).eval z = 0 := by rw [← hloc]; exact eval_loc_eq_zero hz
    rw [eval_loc] at h0
    obtain ⟨w, hw, hw0⟩ := prod_eq_zero_iff.mp h0
    rw [sub_eq_zero.mp hw0]; exact hw
  · intro hz
    have h0 : (loc S₁).eval z = 0 := by rw [hloc]; exact eval_loc_eq_zero hz
    rw [eval_loc] at h0
    obtain ⟨w, hw, hw0⟩ := prod_eq_zero_iff.mp h0
    rw [sub_eq_zero.mp hw0]; exact hw

#print axioms sum_pow_div_dS
#print axioms const_of_moments
#print axioms pencil_iff
#print axioms member_iff
#print axioms members_disjoint

end ProximityGap.S16L28
