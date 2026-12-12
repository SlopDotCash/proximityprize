/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered tangent descent at a quotient stage

The local input is a one-step chain rule and propagation of an error modulo
the equation. The global inputs bound one degree increment, the total
separant contact and the number of roots of a nonzero specialization.
We never interchange tangent derivations. The proof first specializes the
chain rule for an ordered word, then descends from the largest index sum.
-/

namespace ProximityGap.TangentContact

/-- A signed cutoff. The difference i-h is taken in the natural numbers. -/
def cutoff (m A D Δ : ℤ) (i h : ℕ) : ℤ :=
  m * A - h * (Δ + (2 * (A - D) + 7)) - ((i - h : ℕ) : ℤ) * (Δ + (A - D + 4))

/-- The first h successive quotient steps keep the same cutoff.
Every subsequent step costs the product degree plus the contact allowance. -/
theorem cutoff_step (m A D Δ : ℤ) (i h : ℕ) :
    cutoff m A D Δ i h - cutoff m A D Δ (i + 1) h =
      if i < h then 0 else Δ + (A - D + 4) := by
  unfold cutoff
  split
  · rw [Nat.sub_eq_zero_of_le (by omega : i ≤ h),
      Nat.sub_eq_zero_of_le (by omega : i + 1 ≤ h), sub_self]
  · rw [show i + 1 - h = i - h + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring

#print axioms cutoff_step

/-- The last order suffices, even when the quotient index exceeds the order. -/
theorem root_test {m A D Δ s : ℤ} {i h r : ℕ} (ha : D ≤ A)
    (hs : 0 ≤ s) (hc : s ≤ Δ + (A - D + 4)) (hr : r ≤ h) :
    cutoff m A D Δ i h + r * (Δ - 2 * D + 7) ≤
      m * A + ((r : ℤ) - i) * s - 2 * r * A := by
  have step := mul_nonneg (show 0 ≤ (h : ℤ) - r by omega)
    (show 0 ≤ Δ + (2 * (A - D) + 7) - s by omega)
  unfold cutoff
  by_cases hi : i ≤ h
  · rw [Nat.sub_eq_zero_of_le hi, Nat.cast_zero]
    linarith [mul_nonneg (show 0 ≤ (h : ℤ) - i by omega) hs]
  · rw [Nat.cast_sub (by omega : h ≤ i)]
    linarith [mul_nonneg (show 0 ≤ (i : ℤ) - h by omega) (sub_nonneg.mpr hc)]

#print axioms root_test

variable {Q V W : Type*} [AddCommMonoid V] [AddCommMonoid W]

/-- Ordered composition, with the first entry acting first. -/
def run {X : Type*} (op : ℕ → X → X) : List ℕ → X → X
  | [], x => x
  | j :: js, x => run op js (op j x)

/-- Local data at one hit. The map 'lift' is forward substitution and 'ev'
then specializes to the given trajectory. T and S multiply by the local
parameter before and after specialization. An error may include a multiple
of the defining equation. -/
structure Chart (Q V W : Type*) [AddCommMonoid V] [AddCommMonoid W]
    (op : ℕ → Q → Q) (tr : Q → W) where
  lift : Q → V
  ev : V →+ W
  T : V →+ V
  S : W →+ W
  B : ℕ → V →+ V
  g : ℤ
  ord : W → ℤ
  error : ℤ → V → Prop
  specialize : ∀ x, ev (lift x) = tr x
  shift : ∀ x, ev (T x) = S (ev x)
  regular : ∀ y, y ≠ 0 → S y ≠ 0
  order_shift : ∀ y, y ≠ 0 → ord (S y) = ord y + 1
  commute : ∀ j x, B j (T x) = T (B j x)
  chain : ∀ j, j < 4 → ∀ x,
    B j (lift x) = T (T (lift (op j x))) + T (lift (op (j + 1) x))
  gain : ∀ j b x, j < 4 → error b x → error (b + g) (B j x)
  bound : ∀ b x, error b x → ev x ≠ 0 → b ≤ ord (ev x)

variable {op : ℕ → Q → Q} {tr : Q → W}

namespace Chart

variable (c : Chart Q V W op tr)

/-- Local composition in the same order as the tangent word. -/
def localRun (js : List ℕ) (x : V) : V := run (fun j => c.B j) js x

private theorem distribute (js : List ℕ) (x y : V) :
    c.localRun js (x + y) = c.localRun js x + c.localRun js y := by
  induction js generalizing x y with
  | nil => rfl
  | cons j js ih =>
    change c.localRun js (c.B j (x + y)) = _
    rw [map_add, ih]
    rfl

private theorem move_shift (js : List ℕ) (x : V) :
    c.localRun js (c.T x) = c.T (c.localRun js x) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    change c.localRun js (c.B j (c.T x)) = _
    rw [c.commute, ih]
    rfl

/-- The only term of the original index sum carries two shifts per letter.
Only words of the same length and strictly larger sum have to vanish. -/
theorem leading (js : List ℕ) (x : Q) (valid : ∀ j ∈ js, j < 4)
    (higher : ∀ ks : List ℕ, ks.length = js.length → js.sum < ks.sum →
      tr (run op ks x) = 0) :
    c.ev (c.localRun js (c.lift x)) = c.S^[2 * js.length] (tr (run op js x)) := by
  induction js generalizing x with
  | nil => exact c.specialize x
  | cons j js ih =>
    have hj := valid j (by simp)
    have rest : ∀ k ∈ js, k < 4 := fun k hk => valid k (by simp [hk])
    have a := ih (op j x) rest (fun ks len gt => higher (j :: ks)
      (by simp [len]) (by simp; omega))
    have b := ih (op (j+1) x) rest (fun ks len gt => higher ((j+1) :: ks)
      (by simp [len]) (by simp; omega))
    have kill : tr (run op js (op (j+1) x)) = 0 :=
      higher ((j+1) :: js) rfl (by simp)
    have zero (r : ℕ) : c.S^[r] 0 = 0 := by
      induction r with
      | zero => rfl
      | succ r ih' => rw [Function.iterate_succ_apply', ih', map_zero]
    change c.ev (c.localRun js (c.B j (c.lift x))) = _
    rw [c.chain j hj, c.distribute, c.move_shift, c.move_shift, c.move_shift, map_add,
      c.shift, c.shift, c.shift, a, b, kill, zero, map_zero, add_zero]
    rw [List.length_cons, Nat.mul_succ, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    rfl

#print axioms leading

theorem order_iterate (r : ℕ) {y : W} (hy : y ≠ 0) :
    c.S^[r] y ≠ 0 ∧ c.ord (c.S^[r] y) = c.ord y + r := by
  induction r with
  | zero => simp [hy]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨c.regular _ ih.1, by rw [c.order_shift _ ih.1, ih.2]; omega⟩

private theorem accumulated (js : List ℕ) (valid : ∀ j ∈ js, j < 4)
    {b : ℤ} {x : V} (init : c.error b x) :
    c.error (b + js.length * c.g) (c.localRun js x) := by
  induction js generalizing b x with
  | nil => simpa [localRun, run] using init
  | cons j js ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one,
      show b + ((js.length : ℤ) + 1) * c.g = b + c.g + js.length * c.g by ring]
    exact ih (fun k hk => valid k (by simp [hk])) (c.gain j b x (valid j (by simp)) init)

/-- Ordered local contact for a trajectory on which the derivative is nonzero. -/
theorem contact {m : ℤ} {i : ℕ} {x : Q} (init : c.error (max 0 (m - i * c.g)) (c.lift x))
    (js : List ℕ) (valid : ∀ j ∈ js, j < 4)
    (higher : ∀ ks : List ℕ, ks.length = js.length → js.sum < ks.sum →
      tr (run op ks x) = 0)
    (hne : tr (run op js x) ≠ 0) :
    m + ((js.length : ℤ) - i) * c.g - 2 * js.length ≤ c.ord (tr (run op js x)) := by
  have h := c.bound _ _ (c.accumulated js valid init)
  rw [c.leading js x valid higher] at h
  obtain ⟨nz, eq⟩ := c.order_iterate (2 * js.length) hne
  have bound := h nz
  rw [eq, Nat.cast_mul, Nat.cast_ofNat] at bound
  linarith [le_max_right (0 : ℤ) (m - i * c.g)]

#print axioms contact

end Chart

variable [Zero Q]

private theorem zero_run (preserve : ∀ j, op j 0 = 0) (js : List ℕ) :
    run op js 0 = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [run, preserve, ih]

private theorem degree_run (preserve : ∀ j, op j 0 = 0) (deg : Q → ℤ) {inc : ℤ}
    (step : ∀ j, j < 4 → ∀ x, op j x ≠ 0 → deg (op j x) ≤ deg x + inc)
    (js : List ℕ) (valid : ∀ j ∈ js, j < 4) (x : Q)
    (nz : run op js x ≠ 0) :
    deg (run op js x) ≤ deg x + js.length * inc := by
  induction js generalizing x with
  | nil => simp [run]
  | cons j js ih =>
    rw [run] at nz
    have hop : op j x ≠ 0 := by
      intro hx
      rw [hx, zero_run preserve] at nz
      exact nz rfl
    rw [run, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [ih (fun k hk => valid k (by simp [hk])) (op j x) nz,
      step j (valid j (by simp)) x hop]

private theorem valid_word (preserve : ∀ j, op j 0 = 0)
    (stop : ∀ j, 4 ≤ j → ∀ x, op j x = 0) (js : List ℕ) (x : Q)
    (nonzero : run op js x ≠ 0) : (∀ j ∈ js, j < 4) ∧ js.sum ≤ 3 * js.length := by
  induction js generalizing x with
  | nil => simp
  | cons j js ih =>
    rw [run] at nonzero
    have hj : j < 4 := by
      by_cases h : 4 ≤ j
      · rw [stop j h, zero_run preserve] at nonzero
        exact (nonzero rfl).elim
      omega
    obtain ⟨valid, total⟩ := ih (op j x) nonzero
    constructor
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hj
      exact valid k hk
    · rw [List.sum_cons, List.length_cons]
      omega

/-- Descending index sums suffice at each length. The initial quotient condition
and all local bounds are required only on the selected hits. The root hypothesis
is the usual upper bound by degree for nonzero specializations. -/
theorem ordered_vanish {I : Type*} (E : Finset I) (C : I → Chart Q V W op tr)
    {m D Δ : ℤ} {i h : ℕ} (x : Q) (deg : Q → ℤ)
    (preserve : ∀ j, op j 0 = 0) (stop : ∀ j, 4 ≤ j → ∀ x, op j x = 0)
    (tr_zero : tr 0 = 0)
    (step : ∀ j, j < 4 → ∀ y, op j y ≠ 0 → deg (op j y) ≤ deg y + (Δ - 2 * D + 7))
    (roots : ∀ y, tr y ≠ 0 → (∑ a ∈ E, (C a).ord (tr y)) ≤ deg y)
    (ha : D ≤ E.card)
    (nonneg : ∀ a ∈ E, 0 ≤ (C a).g)
    (cap : (∑ a ∈ E, (C a).g) ≤ Δ + ((E.card : ℤ) - D + 4))
    (init : ∀ a ∈ E, (C a).error (max 0 (m - i * (C a).g)) ((C a).lift x))
    (small : deg x < cutoff m E.card D Δ i h)
    (js : List ℕ) (hr : js.length ≤ h) :
    tr (run op js x) = 0 := by
  generalize he : 3 * js.length - js.sum = deficit
  induction deficit using Nat.strong_induction_on generalizing js with
  | ind deficit ih =>
    by_contra hne
    have nz : run op js x ≠ 0 := fun hx => hne (hx ▸ tr_zero)
    obtain ⟨valid, total⟩ := valid_word preserve stop js x nz
    have higher (ks : List ℕ) (len : ks.length = js.length) (gt : js.sum < ks.sum) :
        tr (run op ks x) = 0 := by
      by_cases zero : run op ks x = 0
      · rw [zero, tr_zero]
      have hsum := (valid_word preserve stop ks x zero).2
      exact ih (3 * ks.length - ks.sum) (by omega) ks (by omega) rfl
    have localSum := Finset.sum_le_sum (s := E)
      (fun a ha => (C a).contact (init a ha) js valid higher hne)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at localSum
    have test := root_test (m := m) (i := i) ha (Finset.sum_nonneg nonneg) cap hr
    linarith [degree_run preserve deg step js valid x nz, roots _ hne]

#print axioms ordered_vanish

namespace Sharp

open Polynomial
variable {F : Type*} [Field F]

/-- On polynomials in the single coordinate H₃, the third tangent acts by
multiplying the ordinary derivative by T⁴ · (-T)³. -/
noncomputable def third (p : Polynomial (Polynomial F)) : Polynomial (Polynomial F) :=
  C (X ^ 4 * (-X) ^ 3) * derivative p

private theorem third_iterate (p : Polynomial (Polynomial F)) (r : ℕ) :
    third^[r] p = C ((X ^ 4 * (-X) ^ 3) ^ r) * derivative^[r] p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, third, derivative_C_mul, ← mul_assoc, ← map_mul,
      ← pow_succ', Function.iterate_succ_apply']

/-- With factorial nonzero, the reduced one-coordinate example has Q of
order 4r and equation of order 5 on the forward slice U₃=U₄=1. At the zero
trajectory the r-fold tangent has order exactly 7r. -/
theorem sharp_orders (r : ℕ) (hf : (r.factorial : F) ≠ 0) :
    natTrailingDegree ((-(X ^ 4) : F[X]) ^ r) = 4 * r ∧
    natTrailingDegree (X ^ 5 : F[X]) = 5 ∧
    natTrailingDegree (eval (0 : F[X]) (third^[r] (X ^ r))) = 7 * r ∧
    7 * r + 2 * r = 4 * r + r * 5 := by
  have form (k : ℕ) : (-(X ^ k) : F[X]) ^ r = C ((-1 : F) ^ r) * X ^ (k * r) := by
    rw [map_pow, map_neg, map_one, pow_mul, ← mul_pow, neg_one_mul]
  have factor : ((X : F[X]) ^ 4 * (-X) ^ 3) = -(X ^ 7) := by ring
  refine ⟨?_, natTrailingDegree_X_pow _, ?_, by omega⟩
  · rw [form, natTrailingDegree_mul_X_pow (C_ne_zero.mpr
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))), natTrailingDegree_C, zero_add]
  · rw [third_iterate, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one, eval_mul, eval_C, eval_C, factor, form,
      mul_right_comm, ← C_eq_natCast, ← map_mul]
    rw [natTrailingDegree_mul_X_pow (C_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hf)),
      natTrailingDegree_C, zero_add]

#print axioms sharp_orders

end Sharp

end ProximityGap.TangentContact
