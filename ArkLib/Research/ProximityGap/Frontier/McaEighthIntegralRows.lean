/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Integral recovery rows at derivative index six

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

/-! ## All six highest-index coefficients

Choose the first nonzero coefficient in the order below. For an input
at T-degree a, the order increment over a plus the value degree is at
most the number of jets. The bound can be made smaller at low a.
-/

/-- Index-six inputs in the chosen order. -/
def top (k : Fin 6) : Index :=
  match k.val with
  | 0 => (1,1,1)
  | 1 => (0,3,0)
  | 2 => (2,2,0)
  | 3 => (3,0,1)
  | 4 => (4,1,0)
  | _ => (6,0,0)

/-- Lower-index columns are always admitted. -/
def position (m : Index) : ℕ :=
  match m with
  | (1,1,1) => 0
  | (0,3,0) => 1
  | (2,2,0) => 2
  | (3,0,1) => 3
  | (4,1,0) => 4
  | (6,0,0) => 5
  | _ => 6

def jets (k : Fin 6) : ℕ := (top k).1 + (top k).2.1 + (top k).2.2

/-- The only positive losses in the weighted estimate. -/
def loss (k : Fin 6) (a : ℕ) : ℕ :=
  match k.val, a with
  | 2, 1 | 2, 2 | 3, 1 | 3, 2 => 1
  | 4, 1 | 4, 2 | 4, 3 => 1
  | 5, 1 | 5, 2 | 5, 3 => 2
  | 5, 4 => 1
  | _, _ => 0

def increment (k : Fin 6) (a : ℕ) := min (jets k) (a + loss k a)

/-- Two rows for v⁴u recover twice the coefficient. -/
def scale (k : Fin 6) (a : ℕ) : ℤ :=
  if k.val = 4 ∧ (a = 1 ∨ a = 2) then 2 else 1

def topRow (k : Fin 6) (a : ℕ) : Form :=
  match k.val, a with
  | 0, _ => row (min a 3) true
  | 1, _ => row (min a 3) false
  | 2, 0 =>
      [(1,2,0,0), (-4,1,0,0), (9,0,0,0)]
  | 2, 1 =>
      [(1,3,0,0), (-1,2,0,0), (-2,1,0,1), (6,1,0,0), (-35,0,0,0),
       (9,0,0,1)]
  | 2, 2 =>
      [(1,4,0,0), (3,1,0,1), (-4,1,0,0), (-5,0,0,0), (2,1,2,0),
       (4,2,1,0), (4,3,0,0), (4,0,0,1), (4,0,1,1), (4,0,2,0)]
  | 2, 3 =>
      [(1,4,0,0), (2,1,2,0), (4,2,1,0), (3,3,0,0), (1,1,0,1),
       (-1,1,0,0), (-9,0,0,0), (-1,5,0,0), (4,0,1,1), (4,0,2,0),
       (1,2,0,1), (6,0,0,1)]
  | 2, _ =>
      [(6,4,0,0), (1,2,2,0), (3,3,1,0)]
  | 3, 0 =>
      [(1,0,1,0), (6,0,0,0)]
  | 3, 1 =>
      [(-1,0,2,0), (-2,0,1,0), (3,0,0,1), (-15,0,0,0)]
  | 3, 2 =>
      [(3,2,1,0), (3,3,0,0), (2,0,2,0), (1,0,1,0), (-4,1,0,0),
       (3,1,0,1), (15,0,0,0), (1,1,2,0), (1,4,0,0), (-5,0,0,1),
       (1,0,1,1)]
  | 3, 3 =>
      [(1,3,1,0), (3,4,0,0), (10,0,0,1), (-15,0,0,0), (6,0,1,1),
       (6,0,2,0), (3,2,0,1), (3,3,0,0), (3,1,2,0), (6,2,1,0)]
  | 3, _ =>
      [(1,3,1,0), (1,3,0,1)]
  | 4, 0 =>
      [(1,1,0,0), (-6,0,0,0)]
  | 4, 1 =>
      [(1,3,0,0), (-1,2,0,0), (-5,0,0,1), (25,0,0,0)]
  | 4, 2 =>
      [(4,2,1,0), (4,3,0,0), (4,0,2,0), (4,0,1,0), (-6,1,0,0),
       (5,1,0,1), (25,0,0,0), (-10,0,0,1), (3,4,0,0)]
  | 4, 3 =>
      [(-1,1,2,0), (-2,2,1,0), (1,1,0,1), (-1,1,0,0), (15,0,0,0),
       (1,4,0,0), (-9,0,0,1), (-4,0,1,1), (-4,0,2,0), (-2,2,0,1)]
  | 4, 4 =>
      [(1,5,0,0), (3,2,0,1), (3,3,0,0), (3,1,2,0), (6,2,1,0),
       (5,0,0,1), (-6,0,0,0), (4,0,1,1), (4,0,2,0), (2,3,1,0),
       (6,4,0,0)]
  | 4, _ =>
      [(5,5,0,0), (1,4,1,0)]
  | _, 0 =>
      [(1,0,0,0)]
  | _, 1 =>
      [(1,0,0,1), (-5,0,0,0)]
  | _, 2 =>
      [(1,4,0,0), (1,1,0,1), (-1,1,0,0), (5,0,0,0), (-2,0,0,1),
       (1,2,1,0), (1,3,0,0), (1,0,2,0), (1,0,1,0)]
  | _, 3 =>
      [(1,2,0,1), (1,3,0,0), (-10,0,0,0), (3,0,1,1), (3,0,2,0),
       (6,0,0,1), (1,1,2,0), (2,2,1,0)]
  | _, 4 =>
      [(-1,3,1,0), (-3,4,0,0), (-3,0,1,1), (-3,0,2,0), (5,0,0,0),
       (-4,0,0,1), (-2,2,0,1), (-2,3,0,0), (-2,1,2,0), (-4,2,1,0)]
  | _, 5 =>
      [(1,5,0,0), (1,3,1,0), (3,4,0,0), (1,2,0,1), (1,3,0,0),
       (1,1,2,0), (2,2,1,0), (1,0,1,1), (1,0,2,0), (1,0,0,1),
       (-1,0,0,0)]
  | _, _ =>
      [(1,6,0,0)]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 24000000 in
private theorem top_table :
    ∀ k : Fin 6, ∀ a : Fin 7, ∀ i : Fin 7, ∀ j : Fin 4, ∀ l : Fin 2,
      let m := (i.val, j.val, l.val)
      weight m ≤ 6 → 6 ≤ a.val + weight m → k.val ≤ position m →
      response (topRow k a.val) m = if m = top k then scale k a.val else 0 := by
  decide +kernel

private theorem top_bounded :
    ∀ k : Fin 6, ∀ a : Fin 7, ∀ r ∈ topRow k a.val,
      weight r.2 + jets k ≤ 6 + increment k a.val := by
  decide +kernel

theorem top_response (k : Fin 6) (a : ℕ) (m : Index)
    (hl : m.2.2 ≤ 1) (hi : weight m ≤ 6) (lo : 6 ≤ a + weight m)
    (hk : k.val ≤ position m) :
    response (topRow k (min a 6)) m =
      if m = top k then scale k (min a 6) else 0 := by
  obtain ⟨i,j,l⟩ := m
  simp only [weight] at hi lo
  exact top_table k ⟨min a 6, by omega⟩ ⟨i, by omega⟩ ⟨j, by omega⟩
    ⟨l, by exact Nat.lt_succ_of_le hl⟩ hi (by simp only [weight]; omega) hk

/-- The normalized vanishing hypothesis implies exact scaled recovery over
any commutative ring. No bound on the homogeneous degree is needed. -/
theorem top_recover (k : Fin 6) (a : ℕ) (s : Finset Index) (v : Index → R)
    (ht : top k ∈ s)
    (hs : ∀ m ∈ s, m.2.2 ≤ 1 ∧ weight m ≤ 6 ∧ 6 ≤ a + weight m ∧ k.val ≤ position m)
    (h : ∀ r, weight r + jets k ≤ 6 + increment k (min a 6) → output s v r = 0) :
    (scale k (min a 6) : R) * v (top k) = 0 := by
  have hz : eval (topRow k (min a 6)) (output s v) = 0 := by
    apply zero_eval
    intro r hr
    exact h r.2 (top_bounded k ⟨min a 6, by omega⟩ r hr)
  rw [expand, Finset.sum_eq_single_of_mem (top k) ht] at hz
  · obtain ⟨hl,hi,lo,hk⟩ := hs _ ht
    rw [top_response k a _ hl hi lo hk, ite_eq_left rfl] at hz
    exact hz
  · intro m hm hne
    obtain ⟨hl,hi,lo,hk⟩ := hs m hm
    rw [top_response k a _ hl hi lo hk, ite_eq_right hne, Int.cast_zero, zero_mul]

/-- Both contacts, including the lossless specialization at a = 0.
Only v⁴u at a = 1 or a = 2 needs an assumption about doubling. -/
theorem top_order (k : Fin 6) (a b g : ℕ) (s : Finset Index) (v : Index → R)
    (ht : top k ∈ s)
    (hs : ∀ m ∈ s, m.2.2 ≤ 1 ∧ weight m ≤ 6 ∧ 6 ≤ a + weight m ∧ k.val ≤ position m)
    (h : ∀ r, a + b + jets k + weight r < g + 6 → output s v r = 0)
    (hn : v (top k) ≠ 0)
    (h₂ : k.val = 4 → a = 1 ∨ a = 2 → (2:R) * v (top k) ≠ 0) :
    g ≤ a + b + increment k (min a 6) := by
  by_contra hz
  have hzero := top_recover k a s v ht hs (fun r hr => h r (by omega))
  unfold scale at hzero
  split at hzero
  · rename_i he
    apply h₂ he.1 (by omega)
    simpa using hzero
  · apply hn
    simpa using hzero

/-- Characteristic-two obstructions to the two divisions in the table.
Take coefficient one on the listed columns and zero elsewhere. -/
def binaryBlock (second : Bool) : List Index :=
  if second then
    [(0,1,1), (1,0,1), (1,2,0), (2,0,1), (2,1,0), (4,0,0), (4,1,0), (6,0,0)]
  else
    [(0,1,1), (1,2,0), (3,1,0), (4,1,0)]

set_option maxRecDepth 10000 in
private theorem binary_table :
    ∀ t : Bool, let a := if t then 2 else 1
    (4,1,0) ∈ binaryBlock t ∧ (binaryBlock t).Nodup ∧
    (∀ m ∈ binaryBlock t, m.2.2 ≤ 1 ∧ weight m ≤ 6 ∧ 6 ≤ a + weight m ∧ 4 ≤ position m) ∧
    ∀ b : Fin 5, ∀ c : Fin 3, ∀ e : Fin 2,
      let r := (b.val, c.val, e.val)
      weight r ≤ a+2 → ((binaryBlock t).map (fun m => entry m r)).sum % 2 = 0 := by
  decide +kernel

/-- The target occurs once, yet every observed coefficient is even. -/
theorem binary_obstruction (t : Bool) :
    let a := if t then 2 else 1
    (4,1,0) ∈ binaryBlock t ∧ (binaryBlock t).Nodup ∧
    (∀ m ∈ binaryBlock t, m.2.2 ≤ 1 ∧ weight m ≤ 6 ∧ 6 ≤ a + weight m ∧ 4 ≤ position m) ∧
    ∀ r, weight r ≤ a+2 → ((binaryBlock t).map (fun m => entry m r)).sum % 2 = 0 := by
  obtain ⟨ht,hd,hs,h⟩ := binary_table t
  refine ⟨ht,hd,hs,?_⟩
  rintro ⟨b,c,e⟩ hr
  simp only [weight] at hr
  have hu : (if t then 2 else 1 : ℕ) ≤ 2 := by split <;> decide
  exact h ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨e, by omega⟩ hr

#print axioms binary_obstruction
#print axioms top_response
#print axioms top_recover
#print axioms top_order

end ProximityGap.McaEighthIntegralRows
