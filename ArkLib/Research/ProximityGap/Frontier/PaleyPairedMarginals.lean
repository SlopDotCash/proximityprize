/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.Fintype.Basic

/-!
# Three-coordinate marginals do not determine the paired Paley sign

At p = 17 take U = {0,1,2,3} and V = {4,8,12,16}. All arithmetic
below uses nonnegative integer representatives. The sign residues are
1 and 16. The standard mass is one on every draw with distinct rows.
-/

namespace ProximityGap.PaleyPairedMarginals

abbrev Label := Fin 4

def col (c : Label) : ℕ := 4*(c.val+1)

def sign (a b c d : Label) : ℕ :=
  let pair := fun j => (col j-a.val)*(col j-b.val)
  (pair c * pair d)^8 % 17

def weight (a b c d : Label) : ℕ :=
  if a = b then 0 else if c = d then 1 else if sign a b c d = 1 then 3 else 0

def sum4 (f : Label → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3

/-- At each fixed ordered row pair, eight of sixteen draws have positive sign. -/
theorem balanced : ∀ a b : Label, a ≠ b →
    sum4 (fun c => sum4 fun d => if sign a b c d = 1 then 1 else 0) = 8 := by
  decide

/-- The new density is bounded by three, and all of its mass has positive sign. -/
theorem supported : ∀ a b c d : Label, a ≠ b →
    (sign a b c d = 1 ∨ sign a b c d = 16) ∧ weight a b c d ≤ 3 ∧
    (weight a b c d ≠ 0 → sign a b c d = 1) := by
  decide

/-- All four proper marginals agree exactly, including repeated columns. -/
theorem marginals : ∀ i j k : Label,
    sum4 (fun a => weight a i j k) = 3 ∧
    sum4 (fun b => weight i b j k) = 3 ∧
    sum4 (fun c => weight i j c k) = (if i = j then 0 else 4) ∧
    sum4 (fun d => weight i j k d) = (if i = j then 0 else 4) := by
  decide

/-- The fixed point equation of the trace-zero matrix on a column.
A, B, C represent its entries modulo 17 as in PaleyPairedInvolutions. -/
def fixed (A B C : ℕ) (x : Label) : Prop :=
  (C*col x^2) % 17 = (2*A*col x+B) % 17

instance (A B C : ℕ) (x : Label) : Decidable (fixed A B C x) := by
  unfold fixed
  infer_instance

def density (A B C : ℕ) : ℕ :=
  if ∃ x : Label, fixed A B C x then 1
  else if (A^2+B*C)^8 % 17 = 1 then 3 else 0

/-- On all admissible draws this weight can be read from the involution alone. -/
theorem from_line : ∀ a b c d : Label, a ≠ b →
    let C := (col c+col d-a.val-b.val) % 17
    let A := (col c*col d+17-a.val*b.val) % 17
    let B := (C*a.val*b.val+17*6-A*(a.val+b.val)) % 17
    weight a b c d = density A B C := by
  decide

#print axioms balanced
#print axioms supported
#print axioms marginals
#print axioms from_line

end ProximityGap.PaleyPairedMarginals
