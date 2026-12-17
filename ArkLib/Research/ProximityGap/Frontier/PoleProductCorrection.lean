/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Product corrections preserving a reciprocal pole label

The integer leaf signature combines all node coefficients using the exact
negative-doubling relation. Equal signatures suffice for equal pole statistics;
no converse, finite-field independence, or production census is asserted here.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.PoleProductCorrection

/-- A complete binary tree with one label at every node. -/
@[reducible] def Tree (A : Type*) : ℕ → Type _
  | 0 => A
  | n + 1 => A × Tree A n × Tree A n

/-- The root label. -/
def root {A : Type*} : {n : ℕ} → Tree A n → A
  | 0, x => x
  | _ + 1, x => x.1

/-- Leaves in left-to-right order. -/
def leaves {A : Type*} : {n : ℕ} → Tree A n → List A
  | 0, x => [x]
  | _ + 1, x => leaves x.2.1 ++ leaves x.2.2

/-- A sufficient integer label, without rational coefficients. -/
def signature : {n : ℕ} → Tree ℤ n → List ℤ
  | 0, d => [d]
  | _ + 1, d => (signature d.2.1 ++ signature d.2.2).map (fun z => -2 * z + d.1)

variable {F : Type*} [Field F]

/-- All Cayley values in a negative-doubling tree satisfy this relation. -/
def Coherent : {n : ℕ} → Tree F n → Prop
  | 0, _ => True
  | _ + 1, x => root x.2.1 + root x.2.2 = -2 * x.1 ∧
      Coherent x.2.1 ∧ Coherent x.2.2

/-- The sum of the node coefficients times their field values. -/
def statistic : {n : ℕ} → Tree ℤ n → Tree F n → F
  | 0, d, c => (d : F) * c
  | _ + 1, d, c => (d.1 : F) * c.1 + statistic d.2.1 c.2.1 +
      statistic d.2.2 c.2.2

/-- Integer/field scalar product; the uses below have equal list lengths. -/
def dot : List ℤ → List F → F
  | x :: xs, y :: ys => (x : F) * y + dot xs ys
  | _, _ => 0

private theorem dot_append (a b : List ℤ) (x y : List F) (h : a.length = x.length) :
    dot (a ++ b) (x ++ y) = dot a x + dot b y := by
  induction a generalizing x with
  | nil => have hx : x = [] := List.length_eq_zero_iff.mp h.symm; subst x; simp [dot]
  | cons z a ih =>
    cases x with
    | nil => simp at h
    | cons w x =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [dot, ih x h, add_assoc]

private theorem dot_affine (a : List ℤ) (x : List F) (b : ℤ)
    (h : a.length = x.length) :
    dot (a.map (fun z => -2 * z + b)) x = -2 * dot a x + (b : F) * x.sum := by
  induction a generalizing x with
  | nil => have hx : x = [] := List.length_eq_zero_iff.mp h.symm; subst x; simp [dot]
  | cons z a ih =>
    cases x with
    | nil => simp at h
    | cons w x =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.map_cons, dot, List.sum_cons]
      rw [ih x h]
      push_cast
      ring

omit [Field F] in
private theorem lengths {n : ℕ} (d : Tree ℤ n) (c : Tree F n) :
    (signature d).length = (leaves c).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [signature, leaves, List.length_map, List.length_append]
    rw [ih d.2.1 c.2.1, ih d.2.2 c.2.2]

/-- The sum of the leaf values is a known multiple of the root value. -/
theorem leaves_sum {n : ℕ} (c : Tree F n) (hc : Coherent c) :
    (leaves c).sum = (-2 : F) ^ n * root c := by
  induction n with
  | zero => simp [leaves, root]
  | succ n ih =>
    rcases hc with ⟨hr, hl, ht⟩
    change (leaves c.2.1 ++ leaves c.2.2).sum = (-2 : F) ^ (n + 1) * c.1
    rw [List.sum_append, ih c.2.1 hl, ih c.2.2 ht]
    rw [← mul_add, hr, pow_succ]
    ring

/-- The whole node statistic is represented by its integer leaf signature. -/
theorem signature_evaluates {n : ℕ} (d : Tree ℤ n) (c : Tree F n)
    (hc : Coherent c) :
    dot (signature d) (leaves c) = (-2 : F) ^ n * statistic d c := by
  induction n with
  | zero => simp [signature, leaves, dot, statistic]
  | succ n ih =>
    rcases hc with ⟨hr, hl, ht⟩
    simp only [signature, leaves]
    rw [dot_affine _ _ d.1 (by
        simp only [List.length_append]
        rw [lengths d.2.1 c.2.1, lengths d.2.2 c.2.2]),
      dot_append _ _ _ _ (lengths _ _), ih d.2.1 c.2.1 hl,
      ih d.2.2 c.2.2 ht, List.sum_append, leaves_sum c.2.1 hl,
      leaves_sum c.2.2 ht]
    simp only [statistic, pow_succ]
    have hh : (-2 : F) ^ n * root c.2.1 + (-2 : F) ^ n * root c.2.2 =
        (-2 : F) ^ n * (-2 * c.1) := by rw [← mul_add, hr]
    rw [hh]
    ring

/-- Equal integer signatures give equal pole statistics in every field of
characteristic other than two, without a prime-size or injectivity premise. -/
theorem equal_signature {n : ℕ} (d e : Tree ℤ n) (c : Tree F n)
    (hc : Coherent c) (h2 : (2 : F) ≠ 0) (he : signature d = signature e) :
    statistic d c = statistic e c := by
  apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr h2))
  rw [← signature_evaluates d c hc, ← signature_evaluates e c hc, he]

/-- The relation used in the integer tree reduction, at two opposite children. -/
theorem cayley_children (j t : F) (hjt : j * t ^ 2 = 1)
    (ht : 1 - t ≠ 0) (hm : 1 + t ≠ 0) (hj : 1 - j ≠ 0) :
    (1 + t) / (1 - t) + (1 - t) / (1 + t) = -2 * ((1 + j) / (1 - j)) := by
  field_simp
  linear_combination -4 * hjt

/-- Squared Cayley values have a different tree multiplier. This is the
additional occupancy statistic needed at second order. -/
theorem cayley_square_children (j t : F) (hjt : j * t ^ 2 = 1)
    (ht : 1 - t ≠ 0) (hm : 1 + t ≠ 0) (hj : 1 - j ≠ 0) :
    (((1 + t) / (1 - t)) ^ 2 - 1) + (((1 - t) / (1 + t)) ^ 2 - 1) =
      4 * (((1 + j) / (1 - j)) ^ 2 - 1) := by
  have hs := cayley_children j t hjt ht hm hj
  have hp : ((1 + t) / (1 - t)) * ((1 - t) / (1 + t)) = 1 := by field_simp
  calc
    _ = (((1 + t) / (1 - t)) + ((1 - t) / (1 + t))) ^ 2 -
        2 * (((1 + t) / (1 - t)) * ((1 - t) / (1 + t))) - 2 := by ring
    _ = _ := by rw [hs, hp]; ring

open Polynomial
/-- Three selected roots in the local product correction. -/
def shortBlock (j : F) : F[X] := (X - C j) * (X ^ 2 - C j)
/-- The five-root alternative, multiplied by its parameter to avoid division. -/
def longBlock (j : F) : F[X] := (C j * X - 1) * (X ^ 4 - C j)

/-- Value, first derivative, and the nonzero second-order correction.
The last identity retains the term that a repeated-pole construction must pay. -/
theorem block_jets (j : F) :
    (longBlock j).eval 1 = -(shortBlock j).eval 1 ∧
    (longBlock j).derivative.eval 1 =
      -((shortBlock j).derivative.eval 1 + (shortBlock j).eval 1) ∧
    (longBlock j).derivative.derivative.eval 1 =
      -(shortBlock j).derivative.derivative.eval 1 -
        2 * (shortBlock j).derivative.eval 1 + 12 * j := by
  simp [longBlock, shortBlock, derivative_mul, derivative_pow]
  constructor
  · ring
  constructor <;> ring

/-- The only opposite-orientation ambiguity between two different depths:
`1 - (-2)^u = (-2)^v - 1` forces depths one and two, in either order. -/
theorem opposite_depth_collision (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (h : (-2 : ℤ) ^ u + (-2 : ℤ) ^ v = 2) :
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  have power_four (k : ℕ) (hk : (-2 : ℤ) ^ k = 4) : k = 2 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))
    have hh := congrArg Int.natAbs hk
    norm_num [Int.natAbs_pow] at hh ⊢
    exact hh
  by_cases h1 : u = 1
  · left
    refine ⟨h1, power_four v ?_⟩
    simp only [h1, pow_one] at h
    omega
  by_cases h2 : v = 1
  · right
    refine ⟨power_four u ?_, h2⟩
    simp only [h2, pow_one] at h
    omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ u by omega)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ v by omega)
  rw [ha, hb, pow_add, pow_add] at h
  norm_num only [even_two, Even.neg_pow, pow_two] at h
  omega

/-- Difference and sum of squares determine an ordered pair up to simultaneous
negation and exchange. -/
theorem two_moment_pair (x y u v : ℤ) (hs : x - y = u - v)
    (hq : x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2) :
    (x = u ∧ y = v) ∨ (x = -v ∧ y = -u) := by
  have hh : 2 * ((x - u) * (x + v)) = 0 := by
    linear_combination hq + (x + y - u + v) * hs
  have hp : (x - u) * (x + v) = 0 := by omega
  rcases mul_eq_zero.mp hp with h | h
  · left; constructor <;> omega
  · right; constructor <;> omega

private theorem signed_power_injective {a b : ℕ}
    (h : (-2 : ℤ) ^ a = (-2 : ℤ) ^ b) : a = b := by
  have hh := congrArg Int.natAbs h
  norm_num [Int.natAbs_pow] at hh
  exact hh

private theorem signed_power_ne_neg (a b : ℕ) : (-2 : ℤ) ^ a ≠ -(-2 : ℤ) ^ b := by
  intro h
  have hh := congrArg Int.natAbs h
  norm_num [Int.natAbs_pow] at hh
  subst b
  have hn : (-2 : ℤ) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hn (by omega)

/-- Joint first- and second-order INTEGER leaf labels distinguish the two
selected depths on every path, at arbitrary height. This does not assert
injectivity of either label after evaluation in a finite field. -/
theorem joint_depth_injective (a b c d : ℕ)
    (h₁ : (-2 : ℤ) ^ a - (-2 : ℤ) ^ b = (-2 : ℤ) ^ c - (-2 : ℤ) ^ d)
    (h₂ : (4 : ℤ) ^ a + (4 : ℤ) ^ b = (4 : ℤ) ^ c + (4 : ℤ) ^ d) :
    a = c ∧ b = d := by
  have sq (k : ℕ) : ((-2 : ℤ) ^ k) ^ 2 = (4 : ℤ) ^ k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hh := two_moment_pair ((-2 : ℤ) ^ a) ((-2 : ℤ) ^ b)
    ((-2 : ℤ) ^ c) ((-2 : ℤ) ^ d) h₁ (by simpa only [sq] using h₂)
  rcases hh with ⟨ha,hb⟩ | ⟨ha,_⟩
  · exact ⟨signed_power_injective ha, signed_power_injective hb⟩
  · exact (signed_power_ne_neg a d ha).elim

#print axioms leaves_sum
#print axioms signature_evaluates
#print axioms equal_signature
#print axioms cayley_children
#print axioms cayley_square_children
#print axioms block_jets
#print axioms opposite_depth_collision
#print axioms two_moment_pair
#print axioms joint_depth_injective
end ProximityGap.PoleProductCorrection
