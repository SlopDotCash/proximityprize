/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (c58c040c3d40a1dc3fd637c6a05e60adef321906).
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.PowTwo
public import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis
public import ArkLib.Data.Lattices.Vectors

/-!
# Sliced inputs for the outer commitment

In [DBKVBGLZT26], §4.5, equations (43)–(44), one matrix acts on consecutive ranges
of blocks. Each slice pads the end of each polynomial's range separately. Within
one block, the columns run over inner rows, subcolumns and digits, in that order.
Each subcolumn takes consecutive coefficients from the inner ring.

The layout works for every positive slice count, including counts that are not
powers of two and counts that produce empty slices.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
    Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus

namespace Akita

/-- Dimensions of the two views of the same inner-image digits. -/
structure SliceLayout where
  /-- Number of polynomials in the commitment. -/
  claims : ℕ
  /-- Number of blocks of each polynomial. -/
  blocks : ℕ
  /-- Number of applications of the outer matrix. -/
  slices : ℕ
  /-- Number of rows of the inner matrix. -/
  rows : ℕ
  /-- Number of digits of each inner image entry. -/
  digits : ℕ
  /-- Base-two logarithm of the inner ring degree. -/
  inner : ℕ
  /-- Base-two logarithm of the outer ring degree. -/
  outer : ℕ
  /-- The slices cover all blocks. -/
  positive : 0 < slices
  /-- The outer degree divides the inner degree. -/
  le : outer ≤ inner

namespace SliceLayout

variable (L : SliceLayout)

/-- Slots per polynomial in each slice, including padding. -/
def length : ℕ := (L.blocks + L.slices - 1) / L.slices

/-- Number of columns in the outer matrix. -/
def width : ℕ := L.claims * (L.length * (L.rows * (2 ^ (L.inner - L.outer) * L.digits)))

/-- Inner-image digits indexed by polynomial and block, with the digit varying fastest. -/
abbrev Digits (q : ℕ) [Fact (Nat.Prime q)] :=
  Fin L.claims → Fin L.blocks → PolyVec (PrimePowTwoRing q L.inner) (L.rows * L.digits)

/-- First block of a slice. The boundary after the last slice is the block count. -/
def start (s : ℕ) : ℕ := s * L.blocks / L.slices

/-- The block at a given slot, or no block when the slot holds padding. -/
def block (s : Fin L.slices) (u : Fin L.length) : Option (Fin L.blocks) :=
  if h : L.start s + u.val < L.start (s.val + 1) then
    some ⟨L.start s + u.val, h.trans_le
      (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ s.isLt))⟩
  else none

/-- The rightmost index varies fastest in a flattened outer column. -/
def column :
    (Fin L.claims × Fin L.length × Fin L.rows × Fin (2 ^ (L.inner - L.outer)) × Fin L.digits) ≃
      Fin L.width :=
  let pair := finProdFinEquiv (m := 2 ^ (L.inner - L.outer)) (n := L.digits)
  let row := ((Equiv.refl (Fin L.rows)).prodCongr pair).trans finProdFinEquiv
  let slot := ((Equiv.refl (Fin L.length)).prodCongr row).trans finProdFinEquiv
  ((Equiv.refl (Fin L.claims)).prodCongr slot).trans finProdFinEquiv

/-- Subcolumn and coefficient within that subcolumn identify one inner coefficient. -/
def coordinate : Fin (2 ^ (L.inner - L.outer)) × Fin (2 ^ L.outer) ≃ Fin (2 ^ L.inner) :=
  finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.sub_add_cancel L.le]))

variable {q : ℕ} [Fact (Nat.Prime q)]

/-- Repack each polynomial's selected blocks at the outer degree and pad with zero. -/
def input (x : L.Digits q) (s : Fin L.slices) : PolyVec (PrimePowTwoRing q L.outer) L.width :=
  fun j ↦
    let (p, u, r, y, d) := L.column.symm j
    (Rq.powTwoCoeffEquiv L.outer).symm fun k ↦
      match L.block s u with
      | none => 0
      | some i => (x p i (finProdFinEquiv (r, d))).1.coeff (L.coordinate (y, k)).val

/-- Read one outer coefficient at its structured column index. -/
theorem input_column (x : L.Digits q) (s : Fin L.slices) (p : Fin L.claims) (u : Fin L.length)
    (r : Fin L.rows) (y : Fin (2 ^ (L.inner - L.outer))) (d : Fin L.digits)
    (k : Fin (2 ^ L.outer)) :
    (L.input x s (L.column (p, u, r, y, d))).1.coeff k.val =
      match L.block s u with
      | none => 0
      | some i => (x p i (finProdFinEquiv (r, d))).1.coeff (L.coordinate (y, k)).val := by
  change Rq.powTwoCoeffEquiv L.outer (L.input x s (L.column (p, u, r, y, d))) k = _
  simp [input]

/-- Each coefficient either vanishes for every input or reads a fixed inner coefficient. -/
theorem input_coeff (s : Fin L.slices) (j : Fin L.width) (k : Fin (2 ^ L.outer)) :
    (∀ x : L.Digits q, (L.input x s j).1.coeff k.val = 0) ∨
    ∃ p i t, ∃ l : Fin (2 ^ L.inner), ∀ x : L.Digits q,
      (L.input x s j).1.coeff k.val = (x p i t).1.coeff l.val := by
  obtain ⟨⟨p, u, r, y, d⟩, rfl⟩ := L.column.surjective j
  cases h : L.block s u with
  | none => exact .inl fun x ↦ by rw [input_column, h]
  | some i =>
    exact .inr ⟨p, i, finProdFinEquiv (r, d), L.coordinate (y, k), fun x ↦ by rw [input_column, h]⟩

private theorem start_succ_le (s : ℕ) : L.start (s + 1) ≤ L.start s + L.length := by
  have fits : L.blocks ≤ L.length * L.slices := by
    have quotient := Nat.div_add_mod (L.blocks + L.slices - 1) L.slices
    have := Nat.mod_lt (L.blocks + L.slices - 1) L.positive
    rw [Nat.mul_comm]
    unfold length
    omega
  rw [start, Nat.succ_mul]
  exact (Nat.div_le_div_right (Nat.add_le_add_left fits _)).trans_eq
    (Nat.add_mul_div_right _ _ L.positive)

/-- Every block occurs in some slice before the padding starts. -/
theorem exists_block (i : Fin L.blocks) :
    ∃ s u, L.block s u = some i := by
  have h : i.val < L.start L.slices := by
    rw [start, Nat.mul_div_cancel_left _ L.positive]
    exact i.isLt
  have ex : ∃ n, i.val < L.start n := ⟨_, h⟩
  have upper := Nat.find_spec ex
  have last := Nat.find_min' ex h
  cases hn : Nat.find ex with
  | zero =>
    rw [hn] at upper
    simp [start] at upper
  | succ s =>
    rw [hn] at upper last
    have lower := Nat.le_of_not_lt (Nat.find_min ex (show s < Nat.find ex by omega))
    have := L.start_succ_le s
    let u : Fin L.length := ⟨i.val - L.start s, by omega⟩
    have hi : L.start s + u.val = i.val := Nat.add_sub_of_le lower
    refine ⟨⟨s, Nat.lt_of_succ_le last⟩, u, ?_⟩
    simp [block, hi, upper]

/-- Equality of all slice inputs forces equality of the original inner-image digits. -/
theorem input_injective : Function.Injective (L.input (q := q)) := by
  intro x x' h
  funext p i t
  apply (Rq.powTwoCoeffEquiv L.inner).injective
  funext l
  obtain ⟨s, u, hu⟩ := L.exists_block i
  obtain ⟨⟨r, d⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨y, k⟩, rfl⟩ := L.coordinate.surjective l
  have eq := congrArg (fun v ↦ (v s (L.column (p, u, r, y, d))).1.coeff k.val) h
  simp only [input_column, hu] at eq
  exact eq

end SliceLayout
end Akita
