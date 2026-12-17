/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Eight integral recovery rows at derivative index six

The normalized column indexed by (i,j,l) represents x^j y^l (1+x-y+z)^i.
The finite statements here do not limit the degree of the original
value variable. The passage from a homogeneous block to these columns
is explained in docs/research/proximity-gap/mca-eighth-integral-rows.md.
-/
set_option autoImplicit false

namespace ProximityGap.McaEighthIntegralRows

/-- Input indices (i,j,l) and output exponents (b,c,e). -/
abbrev Index := ℕ × ℕ × ℕ

def weight (m : Index) : ℕ := m.1 + 2*m.2.1 + 3*m.2.2

/-- The integer coefficient of the output monomial in one normalized column. -/
def entry (m r : Index) : ℤ :=
  let b := r.1 - m.2.1
  let c := r.2.1 - m.2.2
  let e := r.2.2
  if m.2.1 ≤ r.1 ∧ m.2.2 ≤ r.2.1 ∧ b+c+e ≤ m.1 then
    (-1:ℤ)^c * Nat.choose m.1 b * Nat.choose (m.1-b) c * Nat.choose (m.1-b-c) e
  else 0

abbrev Form := List (ℤ × Index)

/-- True selects Q, false selects R. The fourth case works for every a ≥ 3. -/
def row (a : ℕ) (q : Bool) : Form :=
  match a, q with
  | 0, true =>
      [(1,1,1,0), (-3,0,1,0), (4,1,0,0), (-12,0,0,0)]
  | 0, false =>
      [(1,3,0,0), (-2,2,0,0), (2,1,0,0), (-2,0,0,0)]
  | 1, true =>
      [(1,2,1,0), (1,2,0,0), (3,0,1,0), (1,4,0,0),
       (2,0,2,0), (-4,1,0,0), (2,1,0,1), (30,0,0,0),
       (-8,0,0,1)]
  | 1, false =>
      [(1,3,0,0), (-1,2,0,0), (-1,4,0,0), (-2,1,0,0),
       (1,1,0,1), (10,0,0,0), (-3,0,0,1)]
  | 2, true =>
      [(2,1,2,0), (4,1,0,0), (3,2,0,1), (3,2,1,0),
       (-3,1,0,1), (1,3,1,0), (2,4,0,0), (4,0,2,0),
       (-1,0,1,0), (15,0,0,1), (-30,0,0,0), (5,0,1,1)]
  | 2, false =>
      [(1,3,0,0), (-2,2,0,1), (-4,1,0,0), (3,1,0,1),
       (-1,3,1,0), (-2,4,0,0), (-1,1,2,0), (-1,2,1,0),
       (1,0,1,0), (-5,0,0,1), (-1,0,1,1), (10,0,0,0)]
  | _, true =>
      [(2,2,0,1), (2,2,1,0), (1,1,1,1), (2,1,2,0)]
  | _, false =>
      [(1,3,0,0), (1,0,3,0), (1,1,2,0), (1,2,1,0)]

def target (q : Bool) : Index := if q then (1,1,1) else (0,3,0)

def response : Form → Index → ℤ
  | [], _ => 0
  | (z,r)::xs, m => z * entry m r + response xs m

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
private theorem table :
    ∀ a : Fin 4, ∀ q : Bool, ∀ i : Fin 7, ∀ j : Fin 4, ∀ l : Fin 2,
      let m := (i.val, j.val, l.val)
      weight m ≤ 6 → (a.val = 3 ∨ 6 ≤ a.val + weight m) →
      response (row a.val q) m = if m = target q then 1 else 0 := by
  decide +kernel

private theorem bounded :
    ∀ a : Fin 4, ∀ q : Bool, ∀ r ∈ row a.val q, weight r.2 ≤ a.val + 3 := by
  decide +kernel

theorem response_eq (a : ℕ) (q : Bool) (m : Index)
    (hl : m.2.2 ≤ 1) (hi : weight m ≤ 6) (lo : 6 ≤ a + weight m) :
    response (row (min a 3) q) m = if m = target q then 1 else 0 := by
  obtain ⟨i,j,l⟩ := m
  simp only [weight] at hi lo
  exact table ⟨min a 3, by omega⟩ q ⟨i, by omega⟩ ⟨j, by omega⟩
    ⟨l, by exact Nat.lt_succ_of_le hl⟩ hi (by simp only [weight]; omega)

variable {R : Type*} [CommRing R]

/-- Coefficients after the normalized change of variables, by linearity. -/
def output (s : Finset Index) (v : Index → R) (r : Index) : R :=
  ∑ m ∈ s, (entry m r : R) * v m

def eval : Form → (Index → R) → R
  | [], _ => 0
  | (z,r)::xs, v => (z:R) * v r + eval xs v

private theorem expand (f : Form) (s : Finset Index) (v : Index → R) :
    eval f (output s v) = ∑ m ∈ s, (response f m : R) * v m := by
  induction f with
  | nil => simp [eval, response]
  | cons zr xs ih =>
    obtain ⟨z,r⟩ := zr
    rw [eval, ih]
    simp only [output, response, Int.cast_add, Int.cast_mul, add_mul,
      Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]

private theorem zero_eval (f : Form) (v : Index → R)
    (h : ∀ r ∈ f, v r.2 = 0) : eval f v = 0 := by
  induction f with
  | nil => rfl
  | cons zr xs ih =>
    obtain ⟨z,r⟩ := zr
    rw [eval, h (z,r) (List.mem_cons_self ..), mul_zero, zero_add]
    exact ih fun r hr => h r (List.mem_cons_of_mem _ hr)

/-- Vanishing through weight a+3 kills the designated coefficient in
any commutative ring, with no division and no bound on a. -/
theorem recover (a : ℕ) (q : Bool) (s : Finset Index) (v : Index → R)
    (ht : target q ∈ s)
    (hs : ∀ m ∈ s, m.2.2 ≤ 1 ∧ weight m ≤ 6 ∧ 6 ≤ a + weight m)
    (h : ∀ r, weight r ≤ a+3 → output s v r = 0) : v (target q) = 0 := by
  have hz : eval (row (min a 3) q) (output s v) = 0 := by
    apply zero_eval
    intro r hr
    apply h
    exact (bounded ⟨min a 3, by omega⟩ q r hr).trans (by simp)
  rw [expand, Finset.sum_eq_single_of_mem (target q) ht] at hz
  · obtain ⟨hl,hi,lo⟩ := hs _ ht
    rw [response_eq a q _ hl hi lo, ite_eq_left rfl, Int.cast_one, one_mul] at hz
    exact hz
  · intro m hm hne
    obtain ⟨hl,hi,lo⟩ := hs m hm
    rw [response_eq a q _ hl hi lo, ite_eq_right hne, Int.cast_zero, zero_mul]

/-- In a normalized homogeneous block, a surviving Q or R coefficient at
T-degree a and value degree b forces the weighted order bound. -/
theorem weighted_order (a b g : ℕ) (q : Bool) (s : Finset Index) (v : Index → R)
    (ht : target q ∈ s)
    (hs : ∀ m ∈ s, m.2.2 ≤ 1 ∧ weight m ≤ 6 ∧ 6 ≤ a + weight m)
    (h : ∀ r, a + b + weight r < g + 3 → output s v r = 0)
    (hn : v (target q) ≠ 0) : g ≤ 2*a + b := by
  by_contra hgt
  apply hn
  apply recover a q s v ht hs
  intro r hr
  exact h r (by omega)

/-- The short ordinary C row retains one extra order through order six. -/
theorem short_C (T C B E H : R) :
    T*(C + T^3*B - T^2*E - 2*T^5*H) + (-T^4*B + 2*T^6*H) +
      (T^3*E + T^6*H) = T*C + T^6*H := by ring

/-- The short ordinary P row retains one extra order through order seven. -/
theorem short_P (T P E H : R) :
    T*(P + T^3*E + T^6*H) + (-T^4*E - 2*T^7*H) = T*P - T^7*H := by ring

#print axioms response_eq
#print axioms recover
#print axioms weighted_order
#print axioms short_C
#print axioms short_P

end ProximityGap.McaEighthIntegralRows
