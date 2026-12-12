/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Negative doubling on the nonzero residues modulo 512

A path is stored with the last edge first. The root exponent is 256.
At an internal exponent j the children are 256 − j/2 and 512 − j/2.
The two ranges are disjoint, and the exponent of each parent is even,
so each step can be inverted.
-/

namespace ProximityGap.CubicNodeLabels

/-- Nodes of a complete binary tree with the given number of levels. -/
def Node : ℕ → Type
  | 0 => Empty
  | d + 1 => Option (Bool × Node d)

/-- Each pair of child labels is opposite, and the parent is the inverse square. -/
def Valid {F : Type} [Field F] : (d : ℕ) → (Node d → F) → Prop
  | 0, _ => True
  | 1, _ => True
  | d + 2, f =>
    (f none * (f (some (true, none))) ^ 2 = 1) ∧
    (f (some (false, none)) = -f (some (true, none))) ∧
    Valid (d + 1) (fun x => f (some (true, x))) ∧
    Valid (d + 1) (fun x => f (some (false, x)))

private def path : (d : ℕ) → Node d → List Bool
  | 0 => fun i => Empty.elim i
  | d + 1 => fun i => Option.elim (show Option (Bool × Node d) from i) []
      (fun p => path d p.2 ++ [p.1])

private theorem path_length (d : ℕ) (i : Node d) : (path d i).length < d := by
  induction d with
  | zero => exact Empty.elim i
  | succ d ih =>
    change Option (Bool × Node d) at i
    cases i with
    | none => exact Nat.zero_lt_succ _
    | some p =>
      change (path d p.2 ++ [p.1]).length < d + 1
      simpa using ih p.2

private theorem path_inj (d : ℕ) : Function.Injective (path d) := by
  induction d with
  | zero => exact fun i => Empty.elim i
  | succ d ih =>
    intro i j eq
    change Option (Bool × Node d) at i j
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some p =>
        change [] = path d p.2 ++ [p.1] at eq
        simp at eq
    | some p =>
      cases j with
      | none =>
        change path d p.2 ++ [p.1] = [] at eq
        simp at eq
      | some q =>
        change path d p.2 ++ [p.1] = path d q.2 ++ [q.1] at eq
        obtain ⟨h, k⟩ := List.append_inj' eq rfl
        exact congrArg some (Prod.ext (List.cons.inj k).1 (ih h))

private def walk : List Bool → ℕ
  | [] => 256
  | b :: s => (if b then 256 else 512) - walk s / 2

private theorem walk_dvd (s : List Bool) (k : ℕ) (h : s.length + k ≤ 8) :
    2 ^ k ∣ walk s := by
  induction s generalizing k with
  | nil =>
    exact Nat.pow_dvd_pow 2 (show k ≤ 8 by simpa using h)
  | cons b s ih =>
    rw [List.length_cons] at h
    have hd := ih (k + 1) (by omega)
    rw [pow_succ'] at hd
    rw [walk]
    apply Nat.dvd_sub _ (Nat.dvd_div_of_mul_dvd hd)
    cases b
    · exact Nat.pow_dvd_pow 2 (show k ≤ 9 by omega)
    · exact Nat.pow_dvd_pow 2 (show k ≤ 8 by omega)

private theorem walk_even (s : List Bool) (h : s.length < 8) : 2 ∣ walk s :=
  walk_dvd s 1 h

private theorem walk_range (s : List Bool) (h : s.length ≤ 8) :
    0 < walk s ∧ walk s < 512 := by
  induction s with
  | nil => decide
  | cons b s ih =>
    rw [List.length_cons] at h
    obtain ⟨h0, h1⟩ := ih (by omega)
    have he := walk_even s h
    cases b <;> simp only [walk, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem walk_cons_ne (b : Bool) (s : List Bool) (h : s.length < 8) :
    walk (b :: s) ≠ 256 := by
  obtain ⟨h0, h1⟩ := walk_range s h.le
  have he := walk_even s h
  cases b <;> simp only [walk, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem walk_inj (s t : List Bool) (hs : s.length ≤ 8) (ht : t.length ≤ 8)
    (eq : walk s = walk t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t => exact (walk_cons_ne b t ht eq.symm).elim
  | cons b s ih =>
    cases t with
    | nil => exact (walk_cons_ne b s hs eq).elim
    | cons c t =>
      obtain ⟨s0, s1⟩ := walk_range s (Nat.le_of_lt (show s.length < 8 from hs))
      obtain ⟨t0, t1⟩ := walk_range t (Nat.le_of_lt (show t.length < 8 from ht))
      have es := walk_even s hs
      have et := walk_even t ht
      have both : b = c ∧ walk s = walk t := by
        cases b <;> cases c <;> simp [walk] at eq ⊢ <;> omega
      rw [List.length_cons] at hs ht
      exact congrArg₂ List.cons both.1 (ih t (by omega) (by omega) both.2)

variable {F : Type} [Field F]

private theorem valid_from (ζ : F) (hz : IsPrimitiveRoot ζ 512)
    (d : ℕ) (s : List Bool) (h : d + s.length ≤ 9) :
    Valid d (fun i => ζ ^ walk (path d i ++ s)) := by
  induction d generalizing s with
  | zero => exact True.intro
  | succ d ih =>
    cases d with
    | zero => exact True.intro
    | succ d =>
      obtain ⟨h0, h1⟩ := walk_range s (by omega)
      have he := walk_even s (by omega)
      have hn : ζ ^ 256 = -1 :=
        (IsPrimitiveRoot.pow (by decide : 0 < 512) hz
          (show 512 = 256 * 2 by rfl)).eq_neg_one_of_two_right
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ζ ^ walk s * (ζ ^ (256 - walk s / 2)) ^ 2 = 1
        rw [← pow_mul, ← pow_add, show walk s + (256 - walk s / 2) * 2 = 512 by omega]
        exact hz.pow_eq_one
      · change ζ ^ (512 - walk s / 2) = -ζ ^ (256 - walk s / 2)
        rw [show 512 - walk s / 2 = 256 + (256 - walk s / 2) by omega,
          pow_add, hn, neg_one_mul]
      · change Valid (d + 1) (fun x => ζ ^ walk ((path (d + 1) x ++ [true]) ++ s))
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact ih (true :: s) (by rw [List.length_cons]; omega)
      · change Valid (d + 1) (fun x => ζ ^ walk ((path (d + 1) x ++ [false]) ++ s))
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact ih (false :: s) (by rw [List.length_cons]; omega)

/-- The 511 nodes have distinct nonzero indices and the required child labels. -/
theorem labels (ζ : F) (hz : IsPrimitiveRoot ζ 512) :
    ∃ e : Node 9 ↪ Fin 512, (∀ i, e i ≠ 0) ∧ Valid 9 (fun i => ζ ^ (e i).val) := by
  have hlen (i : Node 9) : (path 9 i).length ≤ 8 := Nat.le_of_lt_succ (path_length 9 i)
  let e : Node 9 ↪ Fin 512 :=
    ⟨fun i => ⟨walk (path 9 i), (walk_range _ (hlen i)).2⟩,
      fun i j eq => path_inj 9 (walk_inj _ _ (hlen i) (hlen j) (congrArg Fin.val eq))⟩
  refine ⟨e, ?_, ?_⟩
  · intro i hi
    exact (walk_range _ (hlen i)).1.ne' (congrArg Fin.val hi)
  · change Valid 9 (fun i => ζ ^ walk (path 9 i))
    simpa only [List.append_nil] using valid_from ζ hz 9 [] (by decide)

#print axioms labels

end ProximityGap.CubicNodeLabels
