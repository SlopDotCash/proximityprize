/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sampling without repeating a fiber

A univariate capacity estimate converts a bound on a product of linear factors
into a lower bound for the total weight of samples of a specified cardinality.
The derivative proof keeps the loss down to a single factorial ratio.
-/

set_option autoImplicit false

namespace ProximityGap.McaSamplingCapacity
open Polynomial Real

private theorem derivative_splits {p : ℝ[X]} (hs : p.Splits) : p.derivative.Splits := by
  rw [splits_iff_card_roots]
  apply le_antisymm (card_roots' _)
  have := card_roots_le_derivative p
  rw [← hs.natDegree_eq_card_roots] at this
  have hd := natDegree_derivative_le p
  omega

private theorem roots_growth (s : Multiset ℝ) (x y : ℝ) (hy : 0 ≤ y)
    (h : ∀ z ∈ s, z < x) :
    (s.map (x + y - ·)).prod ≤
      (s.map (x - ·)).prod * exp (y * (s.map fun z => 1 / (x-z)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    have hz := sub_pos.mpr (h z (by simp))
    have hr : ∀ a ∈ s, a < x := fun a ha => h a (Multiset.mem_cons_of_mem ha)
    have hp : 0 ≤ (s.map (x+y - ·)).prod := by
      apply Multiset.prod_nonneg
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      linarith [hr b hb]
    have hf : x+y-z ≤ (x-z) * exp (y * (1/(x-z))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hz.le)
      field_simp
      exact le_of_eq (by ring)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, mul_add, exp_add]
    refine (mul_le_mul hf (ih hr) hp (mul_nonneg hz.le (exp_pos _).le)).trans ?_
    exact le_of_eq (by ring)

private theorem reciprocal_sum (s : Multiset ℝ) (x : ℝ) (h : ∀ z ∈ s, z < x) :
    0 ≤ (s.map fun z => 1 / (x-z)).sum ∧
    (s ≠ 0 → 0 < (s.map fun z => 1 / (x-z)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    have hz := sub_pos.mpr (h z (by simp))
    have hr := (ih fun a ha => h a (Multiset.mem_cons_of_mem ha)).1
    have hp := add_pos_of_pos_of_nonneg (one_div_pos.mpr hz) hr
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨hp.le, fun _ => hp⟩

private theorem growth {p : ℝ[X]} (hs : p.Splits) (hp : ∀ t : ℝ, 0 ≤ t → 0 < p.eval t)
    (hd : 0 < p.natDegree) (x : ℝ) (hx : 0 ≤ x) :
    0 < p.derivative.eval x ∧
    p.eval (x + p.eval x / p.derivative.eval x) ≤ p.eval x * exp 1 := by
  have px := hp x hx
  have hroot (z : ℝ) (hz : z ∈ p.roots) : z < x := by
    by_contra! hz'
    exact (hp z (hx.trans hz')).ne' (isRoot_of_mem_roots hz)
  have hn : p.roots ≠ 0 := by
    rw [hs.natDegree_eq_card_roots] at hd
    exact fun he => by simp [he] at hd
  have he := hs.eval_derivative_div_eval_of_ne_zero px.ne'
  have hq := (reciprocal_sum p.roots x hroot).2 hn
  rw [← he] at hq
  have hx' : 0 < p.derivative.eval x := (div_pos_iff_of_pos_right px).mp hq
  refine ⟨hx', ?_⟩
  have hl : 0 ≤ p.leadingCoeff := by
    have hn' : 0 ≤ (p.roots.map (x - ·)).prod := by
      apply Multiset.prod_nonneg
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      exact (sub_pos.mpr (hroot b hb)).le
    rw [hs.eval_eq_prod_roots] at px
    exact (pos_of_mul_pos_left px hn').le
  let y := p.eval x / p.derivative.eval x
  have hg := roots_growth p.roots x y (div_pos px hx').le hroot
  have hc : y * (p.derivative.eval x / p.eval x) = 1 := by
    unfold y
    field_simp
  rw [← he, hc] at hg
  change p.eval (x+y) ≤ _
  rw [hs.eval_eq_prod_roots (x+y),hs.eval_eq_prod_roots x,mul_assoc]
  exact mul_le_mul_of_nonneg_left hg hl

private theorem arithmetic_mean (r : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * (x / r)^r ≤ ((x+y) / (↑r+1))^(r+1) := by
  by_cases hr : r = 0
  · subst r
    simpa using hx
  by_cases he : x = 0
  · subst x
    rw [zero_div, zero_pow hr, mul_zero]
    positivity
  have h : 0 < x := lt_of_le_of_ne hx (Ne.symm he)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  let b := x / r
  let a := (x+y) / (↑r+1)
  have hb : 0 < b := div_pos h hr'
  have ha : 0 < a := by unfold a; positivity
  have hsum : (1 + (↑(r+1) : ℝ) * (a/b-1)) * b = y := by
    unfold a b
    push_cast
    field_simp
    ring
  have hpow := one_add_mul_sub_le_pow (show -1 ≤ a/b by linarith [div_pos ha hb]) (r+1)
  change y * b^r ≤ a^(r+1)
  calc
    _ = (1 + (↑(r+1) : ℝ) * (a/b-1)) * b^(r+1) := by rw [pow_succ', ← mul_assoc, hsum]
    _ ≤ (a/b)^(r+1) * b^(r+1) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = a^(r+1) := by rw [← mul_pow, div_mul_cancel₀ _ hb.ne']

/-- Capacity controls a single coefficient with the Poisson loss.
The degree used for the capacity can be strictly less than the degree of the polynomial. -/
theorem capacity (r : ℕ) (p : ℝ[X]) (a : ℝ) (ha : 0 ≤ a)
    (hs : p.Splits) (hp : ∀ t : ℝ, 0 ≤ t → 0 < p.eval t) (hd : r ≤ p.natDegree)
    (hc : ∀ t : ℝ, 0 ≤ t → a * (t/r)^r ≤ p.eval t) :
    a ≤ r.factorial * p.coeff r * exp 1 ^ r := by
  induction r generalizing p a with
  | zero => simpa [coeff_zero_eq_eval_zero] using hc 0 le_rfl
  | succ r ih =>
    have hd' : 0 < p.natDegree := by omega
    have hd'' : r ≤ p.derivative.natDegree := by rw [natDegree_derivative]; omega
    have hg := growth hs hp hd'
    have hstep (x : ℝ) (hx : 0 ≤ x) :
        a / exp 1 * (x / r)^r ≤ p.derivative.eval x := by
      obtain ⟨hx', hxy⟩ := hg x hx
      have hpos := hp x hx
      let y := p.eval x / p.derivative.eval x
      have hy : 0 < y := div_pos hpos hx'
      have h := hc (x+y) (by positivity)
      rw [Nat.cast_succ] at h
      have hh := (mul_le_mul_of_nonneg_left (arithmetic_mean r x y hx hy.le) ha).trans
        (h.trans hxy)
      apply le_of_mul_le_mul_left _ hy
      rw [div_mul_eq_mul_div a (exp 1), ← mul_div_assoc]
      apply (div_le_iff₀ (exp_pos _)).mpr
      rw [show y * p.derivative.eval x = p.eval x from div_mul_cancel₀ _ hx'.ne']
      linarith
    have h := ih p.derivative (a / exp 1) (by positivity) (derivative_splits hs)
      (fun t ht => (hg t ht).1) hd'' hstep
    rw [coeff_derivative] at h
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    convert (div_le_iff₀ (exp_pos _)).mp h using 1
    ring


open Finset

variable {I T : Type*}

/-- Total weight of all samples of exactly r different classes. -/
def samples (S : Finset I) (b : I → ℝ) (r : ℕ) : ℝ :=
  ∑ J ∈ S.powersetCard r, ∏ i ∈ J, b i

private theorem coefficient (S : Finset I) (b : I → ℝ) (r : ℕ) :
    (∏ i ∈ S, (C (b i) * X + 1 : ℝ[X])).coeff r = samples S b r := by
  classical
  have he : S.powersetCard r = S.powerset.filter (fun A => A.card = r) := by
    ext A
    simp
  rw [prod_add_one, finsetSum_coeff, samples, he, sum_filter]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow]
  simp [eq_comm]

/-- A bound on the generating function for all nonnegative arguments
gives a lower bound on the weight of each witness's samples. -/
theorem samples_lower (S : Finset I) (b : I → ℝ) (r : ℕ) (hr : r ≤ S.card)
    (hb : ∀ i ∈ S, 0 < b i)
    (hc : ∀ t : ℝ, 0 ≤ t → t ^ r ≤ ∏ i ∈ S, (b i * t + 1)) :
    (r : ℝ) ^ r ≤ r.factorial * samples S b r * exp 1 ^ r := by
  let f (i : I) : ℝ[X] := C (b i) * X + 1
  have hd (i : I) (hi : i ∈ S) : (f i).natDegree = 1 := by
    unfold f
    rw [← C_1, natDegree_add_C, natDegree_C_mul_X _ (hb i hi).ne']
  have hs : (∏ i ∈ S, f i).Splits :=
    Splits.prod fun i hi => Splits.of_natDegree_le_one (hd i hi).le
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < (∏ i ∈ S, f i).eval t := by
    rw [eval_prod]
    refine prod_pos fun i hi => ?_
    simp only [f, eval_add, eval_mul, eval_C, eval_X, eval_one]
    have := hb i hi
    positivity
  have hn : (∏ i ∈ S, f i).natDegree = S.card := by
    rw [natDegree_prod S f (fun i hi he => by simpa [he] using hd i hi),
      sum_congr rfl hd]
    simp
  rw [← coefficient]
  refine capacity r (∏ i ∈ S, f i) _ (by positivity) hs hp (by omega) ?_
  intro t ht
  rw [eval_prod, ← mul_pow]
  simp only [f, eval_add, eval_mul, eval_X, eval_C, eval_one]
  by_cases h : r = 0
  · simpa [h] using hc t ht
  rw [mul_div_cancel₀ _ (by exact_mod_cast h : (r : ℝ) ≠ 0)]
  exact hc t ht

/-- Charge every label to all its interpolation bases. Some samples may
not be bases for any label, which only increases the upper bound. -/
theorem count [DecidableEq I] (L : Finset T) (S : Finset I) (J : T → Finset I) (b : I → ℝ)
    (r N : ℕ) (α : ℝ) (ha : 0 < α) (hb : ∀ i ∈ S, 0 < b i)
    (hj : ∀ t ∈ L, J t ⊆ S ∧ r ≤ (J t).card)
    (hc : ∀ t ∈ L, ∀ x : ℝ, 0 ≤ x → x ^ r ≤ ∏ i ∈ J t, (b i * x + 1))
    (hcap : ∀ A ∈ S.powersetCard r, (L.filter fun t => A ⊆ J t).card ≤ N) :
    (L.card : ℝ) * r^r * α^r ≤
      N * (∏ i ∈ S, (α * b i + 1)) * r.factorial * exp 1 ^ r := by
  classical
  have hp (A : Finset I) (hA : A ⊆ S) : 0 ≤ ∏ i ∈ A, b i :=
    prod_nonneg fun i hi => (hb i (hA hi)).le
  have hs : ∑ t ∈ L, samples (J t) b r ≤ N * samples S b r := by
    have he (t : T) (ht : t ∈ L) :
        samples (J t) b r = ∑ A ∈ S.powersetCard r,
          if A ⊆ J t then (∏ i ∈ A, b i) else 0 := by
      have hh : (J t).powersetCard r = (S.powersetCard r).filter (fun A => A ⊆ J t) := by
        ext A
        simp only [mem_powersetCard, mem_filter]
        exact ⟨fun h => ⟨⟨h.1.trans (hj t ht).1,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
      rw [samples, hh, sum_filter]
    rw [sum_congr rfl he, sum_comm, samples, mul_sum]
    refine sum_le_sum fun A hA => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap A hA)
      (hp A (mem_powersetCard.mp hA).1)
  have hu : α ^ r * samples S b r ≤ ∏ i ∈ S, (α * b i + 1) := by
    rw [samples, mul_sum, prod_add_one]
    have sub : S.powersetCard r ⊆ S.powerset := fun A hA =>
      mem_powerset.mpr (mem_powersetCard.mp hA).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · refine le_of_eq (sum_congr rfl fun A hA => ?_)
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hA).2]
    · intro A hA _
      exact prod_nonneg fun i hi => (mul_pos ha (hb i (mem_powerset.mp hA hi))).le
  have hl := sum_le_sum (s := L) (fun t ht =>
    samples_lower (J t) b r (hj t ht).2 (fun i hi => hb i ((hj t ht).1 hi)) (hc t ht))
  rw [sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum] at hl
  calc
    _ ≤ r.factorial * (N * samples S b r) * exp 1 ^ r * α ^ r := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hl.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity))
    _ = N * (α ^ r * samples S b r) * r.factorial * exp 1 ^ r := by ring
    _ ≤ _ := by gcongr


/-- Odds associated to a normalized class size. -/
noncomputable def odds (z : ℝ) : ℝ := z * exp ((1-z)/z * log (1-z))

private theorem odds_pos {z : ℝ} (hz : 0 < z) : 0 < odds z :=
  mul_pos hz (exp_pos _)

/-- A single class supports every requested exponent up to its size. -/
theorem local_weight {x z u : ℝ} (hx : 0 < x) (hz : 0 < z) (hz' : z < 1)
    (hu : 0 ≤ u) (hu' : u ≤ z) :
    exp (u * log x) ≤ odds z * x + 1 := by
  have h : exp (z * log x) ≤ odds z * x + 1 := by
    have hp : 0 < 1-z := sub_pos.mpr hz'
    have he := convexOn_exp.2 (Set.mem_univ (log x + (1-z)/z * log (1-z)))
      (Set.mem_univ (-log (1-z))) hz.le hp.le (by ring)
    simp only [smul_eq_mul, exp_add, exp_log hx, exp_neg, exp_log hp, mul_inv_cancel₀ hp.ne'] at he
    rw [← exp_add] at he
    rw [show z * (log x + (1-z)/z * log (1-z)) + (1-z) * -log (1-z) = z * log x by
      field_simp; ring] at he
    unfold odds
    convert he using 1
    ring
  rcases le_total x 1 with hsmall | hbig
  · exact (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu
      (log_nonpos hx.le hsmall))).trans (le_add_of_nonneg_left (mul_pos (odds_pos hz) hx).le)
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu' (log_nonneg hbig))).trans h

theorem generating (A : Finset I) (z : I → ℝ) (r : ℕ) (hr : 0 < r)
    (hz : ∀ i ∈ A, 0 < z i ∧ z i < 1) (hm : r ≤ ∑ i ∈ A, z i) :
    ∀ x : ℝ, 0 ≤ x → x ^ r ≤ ∏ i ∈ A, (odds (z i) * x + 1) := by
  intro x hx
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [zero_pow hr.ne']
  let scale := (r : ℝ) / (∑ i ∈ A, z i)
  have hp : 0 < ∑ i ∈ A, z i := lt_of_lt_of_le (by positivity) hm
  have he : ∑ i ∈ A, scale * z i * log x = r * log x := by
    unfold scale
    rw [← sum_mul, ← mul_sum, div_mul_cancel₀ _ hp.ne']
  have hscale : 0 ≤ scale := by unfold scale; positivity
  have hscale' : scale ≤ 1 := (div_le_one hp).mpr hm
  rw [← exp_log h, ← exp_nat_mul, ← he, exp_sum, exp_log h]
  refine prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i hi => ?_
  obtain ⟨ha,hb⟩ := hz i hi
  exact local_weight h ha hb (mul_nonneg hscale ha.le) (mul_le_of_le_one_left ha.le hscale')

/-- Weighted counting for arbitrary response classes. A label only needs
enough total size, even when some of the classes are very small. -/
theorem weighted [DecidableEq I] (L : Finset T) (S : Finset I) (J : T → Finset I)
    (z : I → ℝ) (r N : ℕ) (α : ℝ) (ha : 0 < α) (hr : 0 < r)
    (hz : ∀ i ∈ S, 0 < z i ∧ z i < 1)
    (hj : ∀ t ∈ L, J t ⊆ S ∧ r ≤ ∑ i ∈ J t, z i)
    (hcap : ∀ A ∈ S.powersetCard r, (L.filter fun t => A ⊆ J t).card ≤ N) :
    (L.card : ℝ) * r^r * α^r ≤
      N * (∏ i ∈ S, (α * odds (z i) + 1)) * r.factorial * exp 1 ^ r := by
  refine count L S J (fun i => odds (z i)) r N α ha
    (fun i hi => odds_pos (hz i hi).1) ?_ ?_ hcap
  · intro t ht
    obtain ⟨hs,hm⟩ := hj t ht
    refine ⟨hs, ?_⟩
    have he := hm.trans (sum_le_sum (g := fun _ => (1 : ℝ))
      (fun i hi => (hz i (hs hi)).2.le))
    simpa using he
  · intro t ht
    obtain ⟨hs,hm⟩ := hj t ht
    exact generating _ z _ hr (fun i hi => hz i (hs hi)) hm


section Flow
variable [DecidableEq I]

private theorem extend_sum (J : Finset I) (r : ℕ) (w : I → ℝ)
    (p : Finset I → ℝ) :
    (∑ A ∈ J.powersetCard (r+1), ∑ i ∈ A, w i * p (A.erase i)) =
      ∑ A ∈ J.powersetCard r, ∑ i ∈ J \ A, w i * p A := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1.erase a.2, a.2⟩) (fun b _ => ⟨insert b.2 b.1, b.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨A,i⟩ ha
    obtain ⟨hA,hi⟩ := mem_sigma.mp ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
      by simpa [hc] using card_erase_of_mem hi⟩,
      mem_sdiff.mpr ⟨hs hi,notMem_erase _ _⟩⟩
  · rintro ⟨A,i⟩ ha
    obtain ⟨hA,hi⟩ := mem_sigma.mp ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi' hs,
      (card_insert_of_notMem hn).trans (congrArg (·+1) hc)⟩, mem_insert_self _ _⟩
  · rintro ⟨A,i⟩ ha
    simp [insert_erase (mem_sigma.mp ha).2]
  · rintro ⟨A,i⟩ ha
    simp [erase_insert (mem_sdiff.mp (mem_sigma.mp ha).2).2]

/-- The mass entering each layer of the subset lattice is at least
one whenever the available total weight is at least the target. -/
theorem flow (J : Finset I) (w : I → ℝ) (p : Finset I → ℝ) (l : ℝ) (r : ℕ)
    (hj : l ≤ ∑ i ∈ J, w i) (hz : l * p ∅ = 1)
    (hp : ∀ A ⊆ J, A.card ≤ r → 0 ≤ p A)
    (he : ∀ A ⊆ J, A.Nonempty → A.card ≤ r →
      (l - ∑ i ∈ A, w i) * p A = ∑ i ∈ A, w i * p (A.erase i)) :
    1 ≤ ∑ A ∈ J.powersetCard r, (l - ∑ i ∈ A, w i) * p A := by
  induction r with
  | zero => simp [hz]
  | succ r ih =>
    have h := ih (fun A hs hc => hp A hs (by omega))
      (fun A hs hn hc => he A hs hn (by omega))
    refine h.trans ?_
    have hx (A : Finset I) (hA : A ∈ J.powersetCard (r+1)) :
        (l - ∑ i ∈ A, w i) * p A = ∑ i ∈ A, w i * p (A.erase i) := by
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
      exact he A hs (card_pos.mp (by omega)) hc.le
    rw [sum_congr rfl hx, extend_sum]
    refine sum_le_sum fun A hA => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    rw [← sum_mul, sum_sdiff_eq_sub hs]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hj _) (hp A hs (by omega))

/-- Exact without-replacement bound. The recurrence can be realized
by integrating the generating polynomial or by adding the last site. -/
theorem integrated (L : Finset T) (S : Finset I) (J : T → Finset I)
    (w : I → ℝ) (l : ℝ) (p : Finset I → ℝ) (r N : ℕ)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1) (hr : (r : ℝ) < l)
    (hj : ∀ t ∈ L, J t ⊆ S ∧ l ≤ ∑ i ∈ J t, w i)
    (hz : l * p ∅ = 1) (hp : ∀ A ⊆ S, A.card ≤ r → 0 ≤ p A)
    (he : ∀ A ⊆ S, A.Nonempty → A.card ≤ r →
      (l - ∑ i ∈ A, w i) * p A = ∑ i ∈ A, w i * p (A.erase i))
    (hcap : ∀ A ∈ S.powersetCard r, (L.filter fun t => A ⊆ J t).card ≤ N) :
    (L.card : ℝ) ≤ N * (l * ∑ A ∈ S.powersetCard r, p A) := by
  classical
  let f (A : Finset I) := (l - ∑ i ∈ A, w i) * p A
  have hl (t : T) (ht : t ∈ L) :
      (1 : ℝ) ≤ ∑ A ∈ S.powersetCard r, if A ⊆ J t then f A else 0 := by
    obtain ⟨hs,hm⟩ := hj t ht
    have hd : (S.powersetCard r).filter (fun A => A ⊆ J t) = (J t).powersetCard r := by
      ext A
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
    rw [← sum_filter,hd]
    exact flow (J t) w p l r hm hz (fun A ha => hp A (ha.trans hs))
      (fun A ha => he A (ha.trans hs))
  have h := sum_le_sum hl
  rw [sum_const, nsmul_eq_mul, mul_one, sum_comm] at h
  refine h.trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun A hA => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  have hh : ∑ i ∈ A, w i ≤ (r : ℝ) := by
    simpa [hc] using sum_le_sum (s := A) (g := fun _ => (1 : ℝ))
      (fun i hi => (hw i (hs hi)).2)
  have h0 : 0 ≤ ∑ i ∈ A, w i := sum_nonneg fun i hi => (hw i (hs hi)).1
  have pp := hp A hs hc.le
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul (by exact_mod_cast hcap A hA)
    (mul_le_mul_of_nonneg_right (sub_le_self _ h0) pp)
    (mul_nonneg (sub_nonneg.mpr (hh.trans hr.le)) pp) (by positivity)

end Flow

#print axioms flow
#print axioms integrated

#print axioms capacity
#print axioms samples_lower
#print axioms count
#print axioms local_weight
#print axioms generating
#print axioms weighted

end ProximityGap.McaSamplingCapacity
