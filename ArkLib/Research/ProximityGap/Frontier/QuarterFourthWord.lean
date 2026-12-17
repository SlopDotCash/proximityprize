/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots

/-! # A fourth rational word against three quarter-rate cores

The degree window starts at d, one above the three-head cap. Distinct
quotients then have too many common hits on singly owned sites.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterFourthWord
open Finset Polynomial

private abbrev n : ℕ := 1073741824
private abbrev d : ℕ := 268435455
private abbrev D : ℕ := 268435454

/-- In either branch the raw degree is b, pair intersections cost at most
3b, and L counts the marked sites retained by a reduced pencil of degree m.
The two alternatives in the first hypothesis are respectively the folded
outsider and four heads with one fresh agreement per assigned label. -/
theorem large_degree {T b v₀ v₁ v₂ v₃ v₄ m L : ℕ}
    (ht : 592794965 ≤ T)
    (profile : (b ≤ 2*d-1 ∧ 4*T+1 ≤ v₁+2*v₂+3*v₃+4*v₄) ∨
      (b ≤ 2*D ∧ 4*T ≤ v₁+2*v₂+3*v₃+4*v₄))
    (grid : v₀+v₁+v₂+v₃+v₄ = n) (pairs : v₂+3*v₃+6*v₄ ≤ 3*b)
    (deg : m+v₃+2*v₄ ≤ b) (marks : v₂+m+v₃+2*v₄ ≤ L+b)
    (noThree : m ≤ D → 2*L+2*n+3*D ≤ 6*T+3*m) :
    d ≤ m ∧ m + 4*T ≤ 2*D+2*n ∧ 671088657 + 3*m ≤ 2*L ∧
      6*T+3*m+67108877 ≤ 2*L+2*n+3*D := by
  unfold n d D at *
  rcases profile with h | h <;> omega

/-- Three rich populations can be short by at most two labels here.
Even one extra primary core agreement or an incorrectly owned pair or
triple would cost too much. -/
theorem tight_primary {a b T h z y c x r E V : ℕ}
    (pos : 1 ≤ a) (small : b ≤ 2)
    (grid : h+z+y+c = n) (own : z+2*y+3*c = E)
    (full : 3*T ≤ E) (pairs : y ≤ x) (triples : c ≤ r)
    (capacity : V+6*T = 3*n+2*x+3*r) (cap : V+3*(a-1) ≤ n)
    (labels : n+1+c ≤ n+2*h+b) :
    a = 1 ∧ E = 3*T ∧ x = y ∧ r = c ∧ n+1 ≤ V+b ∧
      V+r = n+2*h ∧ z+3*T+2*h = 2*n+r := by
  unfold n at *
  omega

/-- Convert deficits in a schedule with at least three labels per head
into filled cores. At most three units of capacity are lost per hole used. -/
theorem fill_holes {holes deficit cost resource sites : ℕ}
    (fresh : sites+1+3*deficit ≤ resource)
    (capacity : resource ≤ sites+3*holes)
    (loss : cost ≤ 3*deficit) :
    deficit ≤ holes ∧ sites+1 ≤ resource-cost := by omega

/-- The degree lower bound forces a large number of hits on singletons.
The order v₃+2v₄ equals c+v+w in the notation below. -/
theorem singles {t h c u v w m a : ℕ}
    (hits : t ≤ h+u+v+w)
    (cancel : m+c+v+w+a ≤ 2*d)
    (large : d ≤ m) :
    t+a+c ≤ h+d+u := by omega

variable {F : Type*} [Field F] [DecidableEq F]

/-- A determinant zero on more sites than its degree vanishes identically.
The equations are multiplied through, so their use at a pole is valid. -/
theorem common_ratio (A B Z : Finset F) (f : F → F) (N L N' L' : F[X])
    (hA : A ⊆ Z) (hB : B ⊆ Z)
    (atA : ∀ x ∈ A, N.eval x = L.eval x * f x)
    (atB : ∀ x ∈ B, N'.eval x = L'.eval x * f x)
    {a t h c : ℕ} (ht : 592794966 ≤ t)
    (cover : Z.card+2*h+3*(t-1) ≤ 2*n+c)
    (hitsA : t+a+c ≤ h+d+A.card) (hitsB : t+a+c ≤ h+d+B.card)
    (dn : N.natDegree ≤ d) (dn' : N'.natDegree ≤ d)
    (dl : L.natDegree ≤ a) (dl' : L'.natDegree ≤ a) :
    N*L' = N'*L := by
  have small := card_le_card (union_subset hA hB)
  have count := card_union_add_card_inter A B
  have more : d+a < (A ∩ B).card := by
    unfold n d at *
    omega
  have deg : (N*L' - N'*L).natDegree ≤ d+a := by
    exact natDegree_sub_le _ _ |>.trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add dn dl'))
      (natDegree_mul_le.trans (Nat.add_le_add dn' dl)))
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : ↥(A ∩ B) => (x : F))
    Subtype.val_injective
  · intro x
    obtain ⟨a₀, b₀⟩ := mem_inter.mp x.property
    rw [eval_sub, eval_mul, eval_mul, atA _ a₀, atB _ b₀]
    exact sub_eq_zero.mpr (by ac_rfl)
  · simpa using deg.trans_lt more

/-- A single exceptional scalar with no fourth polynomial head requires
these degree, score and error bounds. -/
theorem lone {t h z y r u v w m L : ℕ}
    (ht : 592794966 ≤ t) (hz : z+3*(t-1) = 2*n)
    (hr : 2*h = r) (grid : h+z+y+r = n)
    (hits : t ≤ h+u+v+w) (roots : u+2*v+3*w ≤ 3*d)
    (enough : u ≤ z) (deg : m+r+v+w+1 ≤ 2*d)
    (large : d ≤ m) (marks : y+u+m+r+w+1 ≤ L+2*d) :
    t+474924269 ≤ n ∧ 11184814 ≤ r ∧ m ≤ 307582289 ∧
      715827893+3*m ≤ 2*L ∧ z+d+1 < 2*u := by
  unfold n d at *
  omega

/-- A polynomial fourth word with two exceptional labels can be converted
to one fresh site per label by changing ownership at some holes. -/
theorem two_labels {T h z u v w : ℕ}
    (ht : 592794965 ≤ T) (sing : z+3*T ≤ 2*n+1)
    (roots : u+2*v+3*w ≤ 3*D)
    (needed : 2*T ≤ 2*(u+v+w)+h) :
    u ≤ z → u+v+w < T ∧ 2*(T-(u+v+w)) ≤ h ∧
      w+11184814 ≤ 2*(h-(T-(u+v+w))) := by
  unfold n D at *
  omega

/-- A polynomial fourth word can never have the whole required support
on the covered sites of a tight triple. This also allows the two-label case. -/
theorem fourth_short {T z u v w : ℕ}
    (ht : 592794965 ≤ T) (sing : z+3*T ≤ 2*n+1)
    (roots : u+2*v+3*w ≤ 3*D) (singHits : u ≤ z) :
    u+v+w+5592407 ≤ T := by
  unfold n D at *
  omega

/-- Recover a rational fourth word from any nonzero linear-system solution.
The equations apply on a fixed subset even if a denominator vanishes. -/
theorem recover (A : Finset F) (f : F → F) (N L P Q : F[X]) {s d₀ : ℕ}
    (atA : ∀ x ∈ A, N.eval x = L.eval x * f x)
    (atP : ∀ x ∈ A, P.eval x = Q.eval x * f x)
    (dn : N.natDegree ≤ d₀) (dl : L.natDegree ≤ 1)
    (dp : P.natDegree ≤ d₀+s) (dq : Q.natDegree ≤ 1+s)
    (many : d₀+1+s < A.card) : P*L = N*Q := by
  have deg : (P*L - N*Q).natDegree ≤ d₀+1+s := by
    apply (natDegree_sub_le _ _).trans
    have a := natDegree_mul_le (p := P) (q := L)
    have b := natDegree_mul_le (p := N) (q := Q)
    omega
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : A => (x : F))
    Subtype.val_injective
  · intro x
    rw [eval_sub, eval_mul, eval_mul, atA _ x.property, atP _ x.property]
    exact sub_eq_zero.mpr (by ac_rfl)
  · simpa using deg.trans_lt many

/-- At the first four-head step an allocation with a hole has one of
three profiles. The cross ratio has degree n/4+1 or n/4+2, and misses at
most one root across all three fibers. -/
theorem first_step {v₀ v₁ v₂ v₃ v₄ m L : ℕ}
    (hole : 1 ≤ v₀) (grid : v₀+v₁+v₂+v₃+v₄ = n)
    (hits : 4*603979774 ≤ v₁+2*v₂+3*v₃+4*v₄)
    (pairs : v₂+3*v₃+6*v₄ ≤ 6*D)
    (deg : m+v₃+2*v₄ ≤ 2*D) (marks : v₂+m+v₃+2*v₄ ≤ L+2*D)
    (cap : L ≤ 3*m) :
    v₀ = 1 ∧ v₁+v₄ ≤ 1 ∧ v₁+2*v₂+3*v₃+4*v₄ = 4*603979774 ∧
      v₃+2*v₄ = 268435450+v₁ ∧ v₂+3*v₃+6*v₄+1 = 6*D+v₁+v₄ ∧
      m+v₁ = 268435458 ∧ 3*m+v₁+v₄ ≤ L+1 := by
  unfold n D at *
  omega

/-- For a full triangle, omitting the single owner, if any, gives the
only possible exceptional index. The triangle common sites consist of the
threefold sites omitting i and all fourfold sites. -/
theorem full_triangle {z q triples deficit own_single omitted : ℕ}
    (shape : z+q+deficit = 1) (count : triples+2*q = 268435450+z)
    (balance : 603979774 + triples + 2*q + deficit =
      3*D + omitted + own_single)
    (noSingle : own_single = 0) :
    omitted + q + 201326591 = D := by
  unfold D at *
  omega

#print axioms first_step
#print axioms full_triangle
#print axioms large_degree
#print axioms tight_primary
#print axioms fill_holes
#print axioms common_ratio
#print axioms lone
#print axioms two_labels
#print axioms fourth_short
#print axioms recover

end ProximityGap.QuarterFourthWord
