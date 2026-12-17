/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.NormNum

/-!
# Rigidity of two simultaneous uniform path charts

Negation of dyadic roots exchanges the two child labels at every fork of
negative doubling. If both charts have uniform path sums, the labels at every
fork agree. This statement is over integers and has no finite-field converse.
The application to locator remainders is written in the companion note.
-/
set_option autoImplicit false
namespace ProximityGap.AntipodalChartRigidity

/-- A finite labelled binary tree. -/
inductive Tree where
  | leaf (label : ℤ)
  | node (label : ℤ) (left right : Tree)
  deriving DecidableEq

/-- The label at the root. -/
def root : Tree → ℤ
  | .leaf a => a
  | .node a _ _ => a

/-- Replace just the root label. -/
def reroot (a : ℤ) : Tree → Tree
  | .leaf _ => .leaf a
  | .node _ l r => .node a l r

/-- Exchange sibling root labels at every fork, leaving this root fixed. -/
def exchange : Tree → Tree
  | .leaf a => .leaf a
  | .node a l r => .node a (reroot (root r) (exchange l))
      (reroot (root l) (exchange r))

/-- `u` is the ordinary path sum. `v` is the exchanged path sum with
this root omitted, so a parent's exchange can supply the other root. -/
def Joint : Tree → ℤ → ℤ → Prop
  | .leaf a, u, v => u = a ∧ v = 0
  | .node a l r, u, v => ∃ w x y : ℤ,
      Joint l w x ∧ Joint r w y ∧ x + root r = y + root l ∧
      u = a + w ∧ v = x + root r

/-- All sibling labels agree, including inside either subtree. -/
def Symmetric : Tree → Prop
  | .leaf _ => True
  | .node _ l r => root l = root r ∧ Symmetric l ∧ Symmetric r

/-- Two uniform charts force equal chart sums and equality at every fork. -/
theorem joint_rigid (t : Tree) (u v : ℤ) (h : Joint t u v) :
    u = root t + v ∧ Symmetric t := by
  induction t generalizing u v with
  | leaf a =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [root], trivial⟩
  | node a l r il ir =>
    obtain ⟨w, x, y, hl, hr, he, hu, hv⟩ := h
    obtain ⟨el, sl⟩ := il w x hl
    obtain ⟨er, sr⟩ := ir w y hr
    have eq : root l = root r := by omega
    exact ⟨by simp only [root]; omega, eq, sl, sr⟩

/-- Replacing a root by its own label does nothing. -/
theorem reroot_self (t : Tree) : reroot (root t) t = t := by
  cases t <;> rfl

/-- Sibling symmetry is the exact fixed-point condition for the exchange. -/
theorem symmetric_fixed (t : Tree) (h : Symmetric t) : exchange t = t := by
  induction t with
  | leaf a => rfl
  | node a l r il ir =>
    obtain ⟨eq, hl, hr⟩ := h
    simp only [exchange, il hl, ir hr]
    rw [← eq, reroot_self, eq, reroot_self]

/-- In particular the two-chart family lies in the antipodally paired family. -/
theorem joint_fixed (t : Tree) (u v : ℤ) (h : Joint t u v) : exchange t = t :=
  symmetric_fixed t (joint_rigid t u v h).2

/-- Every root-to-leaf path has the specified integer sum. -/
def Uniform : Tree → ℤ → Prop
  | .leaf a, u => u = a
  | .node a l r, u => ∃ w : ℤ, Uniform l w ∧ Uniform r w ∧ u = a + w

/-- A change at the root translates every path sum equally. -/
theorem uniform_reroot (t : Tree) (a u : ℤ) :
    Uniform (reroot a t) u ↔ Uniform t (u - a + root t) := by
  cases t with
  | leaf b => simp only [Uniform, reroot, root]; omega
  | node b l r =>
    simp only [Uniform, reroot, root]
    constructor
    · rintro ⟨w, hl, hr, hw⟩
      exact ⟨w, hl, hr, by omega⟩
    · rintro ⟨w, hl, hr, hw⟩
      exact ⟨w, hl, hr, by omega⟩

/-- The exchange fixes the top label. -/
theorem root_exchange (t : Tree) : root (exchange t) = root t := by
  cases t <;> rfl

/-- The joint recursion follows from the two ordinary uniform-path conditions. -/
theorem joint_of_uniform (t : Tree) (u v : ℤ)
    (h : Uniform t u) (hx : Uniform (exchange t) (root t + v)) : Joint t u v := by
  induction t generalizing u v with
  | leaf a =>
    simp only [Uniform, exchange, root] at h hx
    exact ⟨h, by omega⟩
  | node a l r il ir =>
    obtain ⟨w, hl, hr, hu⟩ := h
    obtain ⟨z, hxl, hxr, hz⟩ := hx
    have hxl' := (uniform_reroot (exchange l) (root r) z).mp hxl
    have hxr' := (uniform_reroot (exchange r) (root l) z).mp hxr
    rw [root_exchange] at hxl' hxr'
    have jl : Joint l w (z - root r) := il w (z - root r) hl (by
      convert hxl' using 1; omega)
    have jr : Joint r w (z - root l) := ir w (z - root l) hr (by
      convert hxr' using 1; omega)
    exact ⟨w, z - root r, z - root l, jl, jr, by omega, hu, by
      simp only [root] at hz
      omega⟩

/-- Two uniform charts force invariance and the same path target. -/
theorem uniform_exchange_rigid (t : Tree) (u w : ℤ)
    (h : Uniform t u) (hx : Uniform (exchange t) w) :
    exchange t = t ∧ u = w := by
  have j : Joint t u (w - root t) := joint_of_uniform t u (w - root t) h (by
    convert hx using 1; omega)
  exact ⟨joint_fixed t u (w - root t) j, by
    have := (joint_rigid t u (w - root t) j).1
    omega⟩

end ProximityGap.AntipodalChartRigidity
#print axioms ProximityGap.AntipodalChartRigidity.joint_rigid
#print axioms ProximityGap.AntipodalChartRigidity.reroot_self
#print axioms ProximityGap.AntipodalChartRigidity.symmetric_fixed
#print axioms ProximityGap.AntipodalChartRigidity.joint_fixed

#print axioms ProximityGap.AntipodalChartRigidity.uniform_reroot
#print axioms ProximityGap.AntipodalChartRigidity.root_exchange
#print axioms ProximityGap.AntipodalChartRigidity.joint_of_uniform
#print axioms ProximityGap.AntipodalChartRigidity.uniform_exchange_rigid
