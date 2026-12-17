/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.Polynomial.FiniteDomainQuotient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A sharp change in the agreement condition for two rows with a common denominator

At k+d agreements every message is forced by an identity of polynomials.
At k+d-1 agreements the only extra term is a scalar times the agreement locator.
Roots of the common denominator on the evaluation grid are allowed.
-/

namespace ProximityGap.McaCommonDenominator

open Finset Polynomial

variable {F : Type*} [Field F] {k d : ℕ} {G : Finset F} {u v : F → F}

/-- Clearing by a nonzero polynomial gives two low-degree numerators.
No cancellation is assumed at any root of the multiplier. -/
structure Certificate (G : Finset F) (u v : F → F) (k d : ℕ) where
  D : F[X]
  A : F[X]
  B : F[X]
  nz : D ≠ 0
  degD : D.natDegree ≤ d
  degA : A.natDegree < k + d
  degB : B.natDegree < k + d
  first : ∀ x ∈ G, D.eval x * u x = A.eval x
  second : ∀ x ∈ G, D.eval x * v x = B.eval x

/-- A folded message agrees on S and the direction has no message there. -/
structure Bad (S : Finset F) (u v : F → F) (k : ℕ) (t : F) (p : F[X]) : Prop where
  deg : p.natDegree < k
  fit : ∀ x ∈ S, p.eval x = u x + t * v x
  miss : ¬ ∃ b : F[X], b.natDegree < k ∧ ∀ x ∈ S, b.eval x = v x

variable (H : Certificate G u v k d) {S : Finset F} {t : F} {p : F[X]}

private theorem residual (hs : S ⊆ G) (h : Bad S u v k t p) :
    ZeroOn S (H.A + C t * H.B - H.D * p) ∧
      (H.A + C t * H.B - H.D * p).natDegree < k + d := by
  constructor
  · intro x hx
    rw [eval_sub, eval_add, eval_mul, eval_mul, eval_C, h.fit x hx,
      ← H.first x (hs hx), ← H.second x (hs hx)]
    ring
  · refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (natDegree_add_le _ _)
        (max_lt H.degA (lt_of_le_of_lt (natDegree_C_mul_le _ _) H.degB))
    · have h₁ := H.degD
      have h₂ := h.deg
      exact lt_of_le_of_lt (natDegree_mul_le (p := H.D) (q := p)) (by omega)

/-- Immediately below the agreement threshold the residual has constant quotient. -/
theorem adjacent (hs : S ⊆ G) (hc : k + d ≤ S.card + 1) (h : Bad S u v k t p) :
    ∃ c : F, H.A + C t * H.B - H.D * p = C c * Lagrange.nodal S id := by
  obtain ⟨hz, hd⟩ := residual H hs h
  obtain ⟨q, ⟨hq, dq⟩, _⟩ := hz.existsUnique_quotient
  refine ⟨q.coeff 0, ?_⟩
  rw [← eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)]
  exact hq

/-- At the threshold the residual vanishes identically. -/
theorem forced (hs : S ⊆ G) (hc : k + d ≤ S.card) (h : Bad S u v k t p) :
    H.D * p = H.A + C t * H.B := by
  obtain ⟨hz, hd⟩ := residual H hs h
  apply Eq.symm
  apply sub_eq_zero.mp
  by_contra hn
  have hh : S.card ≤ (H.A + C t * H.B - H.D * p).natDegree :=
    card_le_degree_of_subset_roots (fun x hx => (mem_roots hn).mpr (hz x hx))
  omega

/-- A family with vanishing residuals either has at most one member or injects
into the roots of the denominator on the grid. -/
theorem zero_residual_count (T : Finset F) (R : F → Finset F) (f : F → F[X])
    (hs : ∀ t ∈ T, R t ⊆ G) (h : ∀ t ∈ T, Bad (R t) u v k t (f t))
    (he : ∀ t ∈ T, H.D * f t = H.A + C t * H.B) :
    T.card ≤ 1 ∨ T.card ≤ H.D.natDegree := by
  classical
  by_cases ht : T.card ≤ 1
  · exact Or.inl ht
  right
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge ht)
  let q := C (a - b)⁻¹ * (f a - f b)
  have qd : q.natDegree < k := lt_of_le_of_lt (natDegree_C_mul_le _ _)
    (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (h a ha).deg (h b hb).deg))
  have qe : H.D * q = H.B := by
    unfold q
    rw [mul_left_comm, mul_sub, he a ha, he b hb, add_sub_add_left_eq_sub, ← sub_mul,
      ← map_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), map_one, one_mul]
  have same (i : F) (hi : i ∈ T) : f i - C i * q = f a - C a * q := by
    refine mul_left_cancel₀ H.nz ?_
    rw [mul_sub, mul_sub, he i hi, he a ha, mul_left_comm H.D (C i),
      mul_left_comm H.D (C a), qe, add_sub_cancel_right, add_sub_cancel_right]
  have miss (i : F) (hi : i ∈ T) : ∃ x ∈ R i, q.eval x ≠ v x := by
    by_contra! hx
    exact (h i hi).miss ⟨q, qd, hx⟩
  choose! y hy hn using miss
  have root (i : F) (hi : i ∈ T) : H.D.eval (y i) = 0 := by
    by_contra nz
    apply hn i hi
    apply mul_left_cancel₀ nz
    rw [H.second _ (hs i hi (hy i hi)), ← eval_mul, qe]
  have inj : Set.InjOn y ↑T := by
    intro i hi j hj hij
    have hw := congrArg (eval (y i)) ((same i hi).trans (same j hj).symm)
    have hyj : y i ∈ R j := hij.symm ▸ hy j hj
    simp only [eval_sub, eval_mul, eval_C, (h i hi).fit _ (hy i hi),
      (h j hj).fit _ hyj] at hw
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hn i hi))
    rw [zero_mul]
    linear_combination -hw
  refine le_trans (card_le_card_of_injOn y (t := G.filter fun x => H.D.eval x = 0)
    (fun i hi => mem_filter.mpr ⟨hs i hi (hy i hi), root i hi⟩) inj) ?_
  exact card_le_degree_of_subset_roots
    (fun x hx => (mem_roots H.nz).mpr (mem_filter.mp hx).2)

include H in
/-- For every positive certificate degree, at most d distinct bad scalars
can have at least k+d agreements. The witnesses may use different sites. -/
theorem bound (hd : 0 < d) (T : Finset F) (R : F → Finset F) (f : F → F[X])
    (hs : ∀ t ∈ T, R t ⊆ G) (h : ∀ t ∈ T, Bad (R t) u v k t (f t))
    (hc : ∀ t ∈ T, k + d ≤ (R t).card) :
    T.card ≤ d := by
  have he := zero_residual_count H T R f hs h
    (fun i hi => forced H (hs i hi) (hc i hi) (h i hi))
  exact he.elim (fun h₁ => le_trans h₁ hd) (fun h₂ => le_trans h₂ H.degD)

/-- Every root of the denominator on the grid is a compulsory agreement
for a nonzero residual at the adjacent step. -/
theorem compulsory (hs : S ⊆ G) (hc : k + d ≤ S.card + 1) (h : Bad S u v k t p)
    (hne : H.D * p ≠ H.A + C t * H.B) {x : F} (hx : x ∈ G) (hz : H.D.eval x = 0) :
    x ∈ S := by
  obtain ⟨c, he⟩ := adjacent H hs hc h
  have cn : c ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, zero_mul] at he
    exact hne (sub_eq_zero.mp he).symm
  have hh := congrArg (eval x) he
  simp only [eval_add, eval_sub, eval_mul, eval_C, ← H.first x hx, ← H.second x hx,
    hz, zero_mul, mul_zero, add_zero, sub_zero] at hh
  by_contra hout
  have hn : (Lagrange.nodal S id).eval x ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro y hy hxy
    exact hout ((show x = y from hxy).symm ▸ hy)
  exact (mul_ne_zero cn hn) hh.symm

#print axioms compulsory
#print axioms adjacent
#print axioms forced
#print axioms zero_residual_count
#print axioms bound

end ProximityGap.McaCommonDenominator
