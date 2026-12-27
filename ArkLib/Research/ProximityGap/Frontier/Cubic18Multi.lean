/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.Cubic18Cost

/-! # Multi-candidate `(h, i, j, 0)` parent selection for `Cubic18`

Takes the exact minimum of `Cubic18.evalBlock` over a base parent plan and
a finite list of extra `(h, i, j)` triples, reusing `Cubic18.eval_eq` and
`CubicParentGrade.blockCost` directly with zero geometric changes.
-/
set_option autoImplicit false
namespace ProximityGap.Cubic18Multi
open ProximityGap.Cubic18

/-- Pure value minimum over extra `(h, i, j)` candidates starting from `acc`. -/
def foldMin (m W e T : ℕ) (f : ℕ → ℕ → ℕ) (t z q : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ) → ℕ
  | acc, [] => acc
  | acc, (h, i, j) :: rest =>
    foldMin m W e T f t z q (min acc (evalBlock m W e T f t z q h i j)) rest

/-- Witness parent achieving `foldMin`. -/
def foldParent (m W e T : ℕ) (f : ℕ → ℕ → ℕ) (t z q : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)
  | p0, _, [] => p0
  | p0, acc, (h, i, j) :: rest =>
    let v := evalBlock m W e T f t z q h i j
    if v < acc then foldParent m W e T f t z q (plan W e T t h i j) v rest
    else foldParent m W e T f t z q p0 acc rest

theorem fold_eq (m W e T : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ t < T, ∀ b, f t b = W - 2 * b) (t z q : ℕ)
    (cands : List (ℕ × ℕ × ℕ)) (p0 : Option (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ)
    (hp0 : CubicParentGrade.blockCost m W e (f t) t z (0, q) p0 = acc) :
    CubicParentGrade.blockCost m W e (f t) t z (0, q)
      (foldParent m W e T f t z q p0 acc cands) =
      foldMin m W e T f t z q acc cands := by
  induction cands generalizing p0 acc with
  | nil => exact hp0
  | cons c rest ih =>
    rcases c with ⟨h, i, j⟩
    simp only [foldParent, foldMin]
    set v := evalBlock m W e T f t z q h i j
    by_cases hv : v < acc
    · simp only [hv, ite_true, Nat.min_eq_right (Nat.le_of_lt hv)]
      exact ih (plan W e T t h i j) v (eval_eq m W e T f hf t z q h i j)
    · simp only [hv, ite_false, Nat.min_eq_left (Nat.le_of_not_lt hv)]
      exact ih p0 acc hp0

/-- Fast block cost using `Cubic18.fast` plus extra `(h, i, j)` candidates. -/
def fastMulti (m W e T : ℕ) (f : ℕ → ℕ → ℕ) (extra : ℕ → ℕ → List (ℕ × ℕ × ℕ))
    (t z : ℕ) : ℕ :=
  foldMin m W e T f t z (top m W e T t z) (fast m W e T f t z) (extra t z)

/-- Corresponding parent witness for `Cubic18.certificate_with_index`. -/
def parentMulti (m W e T : ℕ) (f : ℕ → ℕ → ℕ) (extra : ℕ → ℕ → List (ℕ × ℕ × ℕ))
    (t z : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  foldParent m W e T f t z (top m W e T t z) (parent m W e T t z) (fast m W e T f t z) (extra t z)

theorem block_cost_multi (m W e T : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ t < T, ∀ b, f t b = W - 2 * b) (extra : ℕ → ℕ → List (ℕ × ℕ × ℕ)) (t z : ℕ) :
    CubicParentGrade.blockCost m W e (f t) t z (0, top m W e T t z)
      (parentMulti m W e T f extra t z) =
      fastMulti m W e T f extra t z :=
  fold_eq m W e T f hf t z (top m W e T t z) (extra t z)
    (parent m W e T t z) (fast m W e T f t z) (block_cost m W e T f hf t z)

end ProximityGap.Cubic18Multi
