/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Independent evaluations on a mixed kernel and the dimension-134 prices

The geometric construction of the evaluation witnesses, the rank-one descent and the
contraction comparison are in mixed-cut-rank.md. Here we prove the dimension inequality
for those witnesses, select the applicable profile and certify its integer price.
-/

namespace ProximityGap.MixedCutRank

open Module

/-- If q relations have diagonally independent evaluations after one cut, the cut
costs at least q dimensions in the relation space. -/
theorem cut_loss {F E G : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup G] [Module F G] [FiniteDimensional F E] {q : ℕ}
    (cut : E →ₗ[F] G) (v : Fin q → E) (ev : Fin q → G →ₗ[F] F)
    (diag : ∀ i, ev i (cut (v i)) ≠ 0)
    (off : ∀ i j, i ≠ j → ev i (cut (v j)) = 0) :
    q + finrank F (LinearMap.ker cut) ≤ finrank F E := by
  have li : LinearIndependent F (fun i => cut (v i)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h := congrArg (ev i) ha
    rw [map_zero, map_sum, Finset.sum_eq_single i] at h
    · rw [map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (diag i)
    · intro j _ hji
      rw [map_smul, off i j (Ne.symm hji), smul_zero]
    · simp
  have lim : LinearIndependent F (fun i => cut.rangeRestrict (v i)) :=
    li.of_comp (LinearMap.range cut).subtype
  have h := lim.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact (Nat.add_le_add_right h _).trans_eq cut.finrank_range_add_finrank_ker

/-- Direct binomial evaluation avoids expanding Pascal recursion in the kernel. -/
def binom (n j : ℕ) : ℕ :=
  if j ≤ n then n.factorial / (j.factorial * (n - j).factorial) else 0

theorem binom_eq (n j : ℕ) : binom n j = n.choose j := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹j ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def budget : ℕ := 154095187621958656428822154526901524485

/-- The mixed differences of the selected rank floor are 0, 1 or -1.
The probe reconstructs both support lists from monotonicity and concavity. -/
structure Profile where
  p : ℕ
  positive : List (ℕ × ℕ)
  negative : List (ℕ × ℕ)

def full45 : Profile :=
  ⟨8,
   [(2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,2), (3,3),
     (3,4), (3,5), (4,2), (4,3), (4,4), (4,5), (5,2), (6,2), (7,2),
     (8,2), (9,2), (10,2), (11,2), (12,2), (13,2), (14,2)],
   [(3,8), (4,6), (4,7), (6,5), (7,5), (8,5), (9,4), (10,4), (11,4),
     (12,3), (13,3), (14,3)]⟩

def full54 : Profile :=
  ⟨8,
   [(2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,2), (3,3),
     (3,4), (4,2), (4,3), (4,4), (5,2), (5,3), (5,4), (6,2), (7,2),
     (8,2), (9,2), (10,2), (11,2), (12,2), (13,2), (14,2)],
   [(3,8), (4,7), (5,5), (5,6), (7,4), (8,4), (9,4), (10,4), (11,3),
     (12,3), (13,3), (14,3)]⟩

def fullMiddle : Profile :=
  ⟨8,
   [(2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,2), (3,3),
     (3,4), (3,5), (4,2), (4,3), (4,4), (5,2), (5,3), (5,5), (6,2),
     (7,2), (8,2), (9,2), (10,2), (11,2), (12,2), (13,2), (14,2)],
   [(3,7), (3,8), (4,5), (5,4), (5,6), (7,5), (8,5), (9,4), (10,4),
     (11,3), (12,3), (13,3), (14,3)]⟩

def wideMiddle : Profile :=
  ⟨11,
   [(2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10),
     (2,11), (3,2), (3,3), (3,4), (3,5), (4,2), (4,3), (5,2), (5,3),
     (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2), (13,2), (14,2)],
   [(3,9), (3,10), (3,11), (4,8), (5,7), (6,6), (7,5), (8,5), (9,4),
     (10,4), (11,3), (12,3), (13,3), (14,3)]⟩

def wide54 : Profile :=
  ⟨11,
   [(2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10),
     (2,11), (3,2), (3,3), (3,4), (4,2), (4,3), (4,4), (5,2), (5,3),
     (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2), (13,2), (14,2)],
   [(3,10), (3,11), (4,8), (4,9), (5,7), (6,6), (7,5), (8,4), (9,4),
     (10,4), (11,3), (12,3), (13,3), (14,3)]⟩

def early45 : Profile :=
  ⟨8,
   [(2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,2), (3,3),
     (3,4), (3,5), (4,2), (4,3), (4,4), (5,2), (6,2), (7,2), (8,2),
     (9,2), (10,2), (11,2), (12,2), (13,2), (14,2), (15,2), (16,2), (17,2),
     (18,2)],
   [(3,7), (3,8), (4,6), (11,5), (12,5), (13,4), (14,4), (15,4), (16,3),
     (17,3), (18,3)]⟩

def late45 : Profile :=
  ⟨9,
   [(2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (3,2),
     (3,3), (3,4), (3,5), (4,2), (4,3), (4,4), (5,2), (6,2), (7,2),
     (8,2), (9,2), (10,2), (11,2), (12,2), (13,2), (14,2), (15,2), (16,2),
     (17,2), (18,2)],
   [(3,8), (3,9), (4,6), (4,7), (11,5), (12,5), (13,4), (14,4), (15,4),
     (16,3), (17,3), (18,3)]⟩

/-- A mixed difference at (i,j) costs a binomial path sum.
The last two terms correct the two-dimensional pencil edge. -/
def price (r : ℕ) (a : Profile) : ℕ :=
  let path := fun z : ℕ × ℕ => binom (136 - z.1 - z.2) (r + 1 - z.1)
  let edge := ((List.range 9).map fun b => binom (133 - a.p * (b + 1)) (r - 1)).sum
  binom 134 r + (a.negative.map path).sum + edge -
    ((a.positive.map path).sum + binom (134 - a.p) r)

def side45 (r : ℕ) : Profile := if r < 65 then early45 else late45

def profiles (r : ℕ) : List Profile :=
  [full45, full54, fullMiddle, wideMiddle, wide54, side45 r]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem checked :
    (List.range 25).all (fun i =>
      let r := 55 + i
      (profiles r).all (fun a => decide (price r a ≤ budget))) = true := by
  decide +kernel

theorem all_prices {r : ℕ} (lo : 55 ≤ r) (hi : r ≤ 79)
    {a : Profile} (mem : a ∈ profiles r) : price r a ≤ budget := by
  have h := List.all_eq_true.mp checked (r - 55) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [show 55 + (r - 55) = r by omega] at h
  exact of_decide_eq_true (List.all_eq_true.mp h a mem)

/-- Bounds on mixed kernel dimensions. The first four implications are successive
single-point cuts. The next four are obtained from cut_loss with two or three witnesses. -/
structure Cuts where
  k35 : ℕ
  k53 : ℕ
  k44 : ℕ
  k45 : ℕ
  k54 : ℕ
  k55 : ℕ
  r35 : 0 < k35 → k35 + 1 ≤ k45
  r53 : 0 < k53 → k53 + 1 ≤ k54
  r44 : 0 < k44 → k44 + 1 ≤ k54
  c44 : 0 < k44 → k44 + 1 ≤ k45
  r45 : 0 < k45 → 2 + k54 ≤ k55
  r54 : 0 < k54 → 2 + k45 ≤ k55
  c35 : 0 < k35 → 3 + k54 ≤ k55
  c53 : 0 < k53 → 3 + k45 ≤ k55

/-- Inputs from the geometric proof. The degrees are those on the common parameter line.
A one-dimensional kernel which becomes two-dimensional after undoing one cut yields
a pencil on that side. The short-pencil exclusions give the factor four. -/
structure Degrees (r : ℕ) (k : Cuts) where
  d : ℕ
  c : ℕ
  first : r + 6 ≤ d
  second : (134 - r) + 13 ≤ c
  later : 65 ≤ r → r + 7 ≤ d
  msg35 : k.k35 = 1 → k.k45 = 2 → 4 * ((r - 1) / 2) ≤ d
  msg44 : k.k44 = 1 → k.k54 = 2 → 4 * ((r - 1) / 3) ≤ d
  loc53 : k.k53 = 1 → k.k54 = 2 → 4 * ((134 - r) / 2) ≤ c

/-- Each implication records one written contraction bound at the indicated rank
and degree floors. The common rank floor 21 is included explicitly in the premise. -/
def Contraction (r M : ℕ) (k : Cuts) (e : Degrees r k) : Prop :=
  k.k55 ≤ 4 → r + 6 ≤ e.d → (134 - r) + 13 ≤ e.c →
    (k.k45 = 0 → M ≤ price r full45) ∧
    (k.k54 = 0 → M ≤ price r full54) ∧
    (k.k35 = 0 → k.k53 = 0 → k.k44 = 0 → M ≤ price r fullMiddle) ∧
    (k.k35 = 0 → k.k53 = 0 → r + 9 ≤ e.d → M ≤ price r wideMiddle) ∧
    (k.k54 ≤ 1 → r + 9 ≤ e.d → M ≤ price r wide54) ∧
    (k.k45 ≤ 1 → (134 - r) + 17 ≤ e.c → (65 ≤ r → r + 7 ≤ e.d) →
      M ≤ price r (side45 r))

/-- With the indicated external inputs, any over-budget population needs at
least five independent relations after shortening both sides to dimension five. -/
theorem five_relations {r M : ℕ} (lo : 55 ≤ r) (hi : r ≤ 79)
    (k : Cuts) (e : Degrees r k) (bounds : Contraction r M k e) (over : budget < M) :
    5 ≤ k.k55 := by
  by_contra! h
  obtain ⟨a, b, c, d, f, g⟩ := bounds (by omega) e.first e.second
  have fail : ∀ p ∈ profiles r, M ≤ price r p → False := fun _ hp hM =>
    (not_le_of_gt over) (hM.trans (all_prices lo hi hp))
  have x : 0 < k.k45 := Nat.pos_of_ne_zero fun z => fail _ (by simp [profiles]) (a z)
  have y : 0 < k.k54 := Nat.pos_of_ne_zero fun z => fail _ (by simp [profiles]) (b z)
  have x' := k.r54 y
  have y' := k.r45 x
  by_cases h53 : 0 < k.k53
  · have u := k.r53 h53
    have v := k.c53 h53
    have w := e.loc53 (by omega) (by omega)
    exact fail _ (by simp [profiles]) (g (by omega) (by omega) e.later)
  by_cases h35 : 0 < k.k35
  · have u := k.r35 h35
    have v := k.c35 h35
    have w := e.msg35 (by omega) (by omega)
    exact fail _ (by simp [profiles]) (f (by omega) (by omega))
  by_cases h44 : 0 < k.k44
  · have u := k.r44 h44
    have w := e.msg44 (by omega) (by omega)
    exact fail _ (by simp [profiles]) (d (by omega) (by omega) (by omega))
  exact fail _ (by simp [profiles]) (c (by omega) (by omega) (by omega))

#print axioms cut_loss
#print axioms all_prices
#print axioms five_relations

end ProximityGap.MixedCutRank
