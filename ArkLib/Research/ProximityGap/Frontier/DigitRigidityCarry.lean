/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-! # The carry lemma for negacyclic integer sequences

An element of `ℤ[X]/(X^m + 1)` is recorded by its coefficient sequence extended to all
integers by `b (i + m) = -b i`. Multiplication by `X^u - g` is `carryOp u g`. For odd `u`
and `g ≥ 2` it raises the largest coefficient from `M` to at least `(g - 1) * M + 1`, so a
nonzero multiple of `z` such factors has a coefficient of size at least `bound`, which is
`z + 1` for `g = 2`. This is the maximum-norm statement used for generalized Fermat primes in
`docs/research/proximity-gap/digit-rigidity-generalized-fermat.md`. It is a model result and
proves no prize statement. -/

namespace ProximityGap.DigitRigidity

/-- Multiplication by `X^u - g` on negacyclic coefficient sequences. -/
def carryOp (u : ℕ) (g : ℤ) (b : ℤ → ℤ) : ℤ → ℤ := fun i => b (i - u) - g * b i

theorem carryOp_antiperiodic {m : ℕ} (u : ℕ) (g : ℤ) {b : ℤ → ℤ}
    (hb : ∀ i, b (i + m) = -b i) (i : ℤ) :
    carryOp u g b (i + m) = -carryOp u g b i := by
  have e : i + (m : ℤ) - u = i - u + m := by ring
  simp only [carryOp, e, hb]
  ring

theorem antiperiodic_sub_mul {m : ℕ} {b : ℤ → ℤ} (hb : ∀ i, b (i + m) = -b i)
    (i : ℤ) (k : ℕ) : b (i - k * m) = (-1) ^ k * b i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hb (i - ((k + 1 : ℕ) : ℤ) * m)
    have e : i - ((k + 1 : ℕ) : ℤ) * m + m = i - (k : ℤ) * m := by push_cast; ring
    rw [e, ih] at h
    linear_combination h

theorem abs_sub_mul {m : ℕ} {b : ℤ → ℤ} (hb : ∀ i, b (i + m) = -b i)
    (i : ℤ) (k : ℕ) : |b (i - k * m)| = |b i| := by
  rw [antiperiodic_sub_mul hb, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem abs_add_mul {m : ℕ} {b : ℤ → ℤ} (hb : ∀ i, b (i + m) = -b i)
    (i : ℤ) (k : ℕ) : |b (i + k * m)| = |b i| := by
  have h := abs_sub_mul hb (i + k * m) k
  rw [add_sub_cancel_right] at h
  exact h.symm

/-- An antiperiodic integer sequence attains its largest absolute value. -/
theorem exists_max {m : ℕ} (hm : 0 < m) {b : ℤ → ℤ} (hb : ∀ i, b (i + m) = -b i) :
    ∃ i₀, ∀ i, |b i| ≤ |b i₀| := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range m) (fun j : ℕ => |b j|)
    ⟨0, Finset.mem_range.mpr hm⟩
  refine ⟨j, fun i => ?_⟩
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hr0 := Int.emod_nonneg i hmz.ne'
  have hr1 := Int.emod_lt_of_pos i hmz
  have hdecomp : i % m + i / m * m = i := by
    have := Int.emod_add_ediv_mul i m
    linarith [mul_comm (m : ℤ) (i / m)]
  have habs : |b i| = |b (i % m)| := by
    have key : |b (i % m + i / m * m)| = |b (i % m)| := by
      rcases Int.eq_nat_or_neg (i / m) with ⟨k, hk | hk⟩
      · rw [hk]; exact abs_add_mul hb _ k
      · rw [hk]
        have e : i % m + -(k : ℤ) * m = i % m - k * m := by ring
        rw [e]; exact abs_sub_mul hb _ k
    rwa [hdecomp] at key
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hr0
  have hrm : r < m := by
    have : (r : ℤ) < m := hr ▸ hr1
    exact_mod_cast this
  rw [habs, hr]
  exact hj r (Finset.mem_range.mpr hrm)

/-- At an index carrying the maximum, a non-strict bound forces the shifted entry to agree. -/
theorem step_eq {g M x y : ℤ} (hx : |x| = M) (hy : |y| ≤ M)
    (h : |y - g * x| ≤ (g - 1) * M) : y = x := by
  have hM : 0 ≤ M := hx ▸ abs_nonneg x
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rcases (abs_eq hM).mp hx with hxM | hxM
  · rw [hxM] at h1 h2 ⊢; linarith
  · rw [hxM] at h1 h2 ⊢; linarith

/-- **Carry lemma.** For odd `u` and a nonzero antiperiodic sequence with largest absolute
value `M`, some entry of `(X^u - g) b` has absolute value at least `(g - 1) * M + 1`. -/
theorem carry_lemma {m : ℕ} {u : ℕ} (hu : Odd u) {g : ℤ}
    {b : ℤ → ℤ} (hb : ∀ i, b (i + m) = -b i) {M : ℤ} (hM : ∀ i, |b i| ≤ M)
    {i₀ : ℤ} (hi₀ : |b i₀| = M) (hpos : 0 < M) :
    ∃ i, (g - 1) * M + 1 ≤ |carryOp u g b i| := by
  by_contra hcon
  replace hcon : ∀ i, |carryOp u g b i| < (g - 1) * M + 1 :=
    fun i => lt_of_not_ge fun h => hcon ⟨i, h⟩
  have hle : ∀ i, |b (i - u) - g * b i| ≤ (g - 1) * M :=
    fun i => Int.lt_add_one_iff.mp (hcon i)
  have hall : ∀ k : ℕ, b (i₀ - k * u) = b i₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hx : |b (i₀ - k * u)| = M := by rw [ih]; exact hi₀
      have hstep := step_eq hx (hM _) (hle (i₀ - k * u))
      have e : i₀ - ((k + 1 : ℕ) : ℤ) * u = i₀ - k * u - u := by push_cast; ring
      rw [e, hstep, ih]
  have h1 := hall m
  have h2 := antiperiodic_sub_mul hb i₀ u
  rw [hu.neg_one_pow] at h2
  have e : i₀ - (u : ℤ) * m = i₀ - (m : ℤ) * u := by ring
  rw [e, h1] at h2
  have h0 : b i₀ = 0 := by linarith
  rw [h0, abs_zero] at hi₀
  omega

/-- The carry lemma with a lower bound in place of the exact maximum. -/
theorem carry_bound {m : ℕ} (hm : 0 < m) {u : ℕ} (hu : Odd u) {g : ℤ} (hg : 2 ≤ g)
    {b : ℤ → ℤ} (hb : ∀ i, b (i + m) = -b i) {B : ℤ} (hB : 1 ≤ B)
    (hex : ∃ i, B ≤ |b i|) :
    ∃ i, (g - 1) * B + 1 ≤ |carryOp u g b i| := by
  obtain ⟨i₀, hmax⟩ := exists_max hm hb
  obtain ⟨i₁, hi₁⟩ := hex
  have hBM : B ≤ |b i₀| := le_trans hi₁ (hmax i₁)
  obtain ⟨i, hi⟩ := carry_lemma (g := g) hu hb hmax rfl (by linarith)
  refine ⟨i, le_trans ?_ hi⟩
  have := mul_le_mul_of_nonneg_left hBM (by linarith : (0 : ℤ) ≤ g - 1)
  linarith

/-- The lower bound `B_z`: `B_0 = 1`, `B_t = (g_t - 1) B_{t-1} + 1`. -/
def bound : List (ℕ × ℤ) → ℤ
  | [] => 1
  | p :: l => (p.2 - 1) * bound l + 1

/-- Multiplication by the product of the factors `X^u - g` listed in `l`. -/
def iter : List (ℕ × ℤ) → (ℤ → ℤ) → ℤ → ℤ
  | [], b => b
  | p :: l, b => carryOp p.1 p.2 (iter l b)

theorem one_le_bound (l : List (ℕ × ℤ)) (hl : ∀ p ∈ l, Odd p.1 ∧ 2 ≤ p.2) : 1 ≤ bound l := by
  induction l with
  | nil => simp [bound]
  | cons p l ih =>
    have h2 : 2 ≤ p.2 := (hl p (List.mem_cons_self ..)).2
    have hb := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have := mul_nonneg (by linarith : (0 : ℤ) ≤ p.2 - 1) (by linarith : (0 : ℤ) ≤ bound l)
    simp only [bound]
    linarith

theorem iter_antiperiodic {m : ℕ} (l : List (ℕ × ℤ)) {b : ℤ → ℤ}
    (hb : ∀ i, b (i + m) = -b i) : ∀ i, iter l b (i + m) = -iter l b i := by
  induction l with
  | nil => exact hb
  | cons p l ih => exact carryOp_antiperiodic p.1 p.2 ih

/-- **Digit rigidity.** A nonzero negacyclic sequence multiplied by `z` factors `X^u - g`
with `u` odd and `g ≥ 2` has an entry of absolute value at least `bound`. -/
theorem digit_rigidity {m : ℕ} (hm : 0 < m) (l : List (ℕ × ℤ))
    (hl : ∀ p ∈ l, Odd p.1 ∧ 2 ≤ p.2) {b : ℤ → ℤ} (hb : ∀ i, b (i + m) = -b i)
    (hne : ∃ i, b i ≠ 0) : ∃ i, bound l ≤ |iter l b i| := by
  induction l with
  | nil =>
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Int.one_le_abs hi⟩
  | cons p l ih =>
    have hl' : ∀ q ∈ l, Odd q.1 ∧ 2 ≤ q.2 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨hu, hg⟩ := hl p (List.mem_cons_self ..)
    exact carry_bound hm hu hg (iter_antiperiodic l hb) (one_le_bound l hl') (ih hl')

/-- For `g = 2` the bound is `z + 1`. -/
theorem bound_two (us : List ℕ) : bound (us.map fun u => (u, (2 : ℤ))) = us.length + 1 := by
  induction us with
  | nil => simp [bound]
  | cons u us ih => simp only [List.map_cons, bound, ih, List.length_cons]; push_cast; ring

end ProximityGap.DigitRigidity

#print axioms ProximityGap.DigitRigidity.digit_rigidity
#print axioms ProximityGap.DigitRigidity.bound_two
