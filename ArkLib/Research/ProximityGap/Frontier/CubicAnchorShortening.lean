/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Shortening a family of projective MCA witnesses on common hits

The shortened rows depend only on the anchor. All hit equivalences are
pointwise, including additional hits beyond the required set. The incidence
identity works for supports of different sizes. The residual affine packing
argument in `cubic-anchor-shortening.md` is written mathematics.
-/

set_option autoImplicit false
noncomputable section

namespace ProximityGap.CubicAnchorShortening

open Polynomial Finset

variable {ι F : Type*} [Field F] [DecidableEq ι] (x : ι ↪ F) (A : Finset ι)

/-- Only values away from the anchor are used. -/
def shorten (u : ι → F) (i : ι) : F :=
  (u i - (Lagrange.interpolate A x u).eval (x i)) / (Lagrange.nodal A x).eval (x i)

/-- The same shortened pair works for every homogeneous choice of label. -/
theorem shorten_combination (u v : ι → F) (s t : F) (i : ι) :
    shorten x A (s • u + t • v) i =
      s * shorten x A u i + t * shorten x A v i := by
  simp only [shorten, map_add, map_smul, eval_add, eval_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem interp_bound (u : ι → F) :
    (Lagrange.interpolate A x u).natDegree ≤ A.card :=
  natDegree_le_of_degree_le (Lagrange.degree_interpolate_lt u x.injective.injOn).le

omit [DecidableEq ι] in
private theorem away {i : ι} (hi : i ∉ A) :
    (Lagrange.nodal A x).eval (x i) ≠ 0 := by
  apply Lagrange.eval_nodal_not_at_node
  intro j hj he
  exact hi (x.injective he ▸ hj)

/-- Two disjoint shortenings agree exactly with shortening by the union. -/
theorem shorten_twice (B : Finset ι) (hAB : Disjoint A B) (u : ι → F)
    {i : ι} (hi : i ∉ A ∪ B) :
    shorten x B (shorten x A u) i = shorten x (A ∪ B) u i := by
  have hA : i ∉ A := fun h => hi (mem_union_left _ h)
  have hB : i ∉ B := fun h => hi (mem_union_right _ h)
  have hW : Lagrange.nodal (A ∪ B) x = Lagrange.nodal A x * Lagrange.nodal B x := by
    simp only [Lagrange.nodal_eq, prod_union hAB]
  have hI : Lagrange.interpolate A x u +
      Lagrange.nodal A x * Lagrange.interpolate B x (shorten x A u) =
      Lagrange.interpolate (A ∪ B) x u := by
    apply Lagrange.eq_interpolate_of_eval_eq _ x.injective.injOn
    · apply lt_of_le_of_lt (degree_add_le _ _)
      apply max_lt
      · exact lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ x.injective.injOn)
          (Nat.cast_le.mpr (card_le_card subset_union_left))
      · apply lt_of_le_of_lt (degree_mul_le _ _)
        rw [Lagrange.degree_nodal, card_union_of_disjoint hAB, Nat.cast_add]
        exact WithBot.add_lt_add_left (WithBot.natCast_ne_bot _)
          (Lagrange.degree_interpolate_lt _ x.injective.injOn)
    · intro j hj
      rw [eval_add, eval_mul]
      rcases mem_union.mp hj with hj | hj
      · rw [Lagrange.eval_nodal_at_node hj, zero_mul, add_zero]
        exact Lagrange.eval_interpolate_at_node u x.injective.injOn hj
      · have hout : j ∉ A := fun ha => disjoint_left.mp hAB ha hj
        rw [Lagrange.eval_interpolate_at_node _ x.injective.injOn hj, shorten,
          mul_div_cancel₀ _ (away x A hout), add_sub_cancel]
  simp only [shorten, ← hI, hW, eval_add, eval_mul]
  have a := away x A hA
  have b := away x B hB
  field_simp
  ring


/-- Factor the discrepancy and preserve the entire agreement pattern. -/
theorem shorten_decoder (u : ι → F) (p : F[X]) {k : ℕ} (hk : A.card < k)
    (hp : p.natDegree < k) (ha : ∀ i ∈ A, p.eval (x i) = u i) :
    ∃ q : F[X], q.natDegree < k - A.card ∧
      ∀ i, i ∉ A → (p.eval (x i) = u i ↔ q.eval (x i) = shorten x A u i) := by
  let I := Lagrange.interpolate A x u
  have hd : Lagrange.nodal A x ∣ p - I := by
    rw [Lagrange.nodal_eq]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      apply isCoprime_X_sub_C_of_isUnit_sub
      exact (sub_ne_zero.mpr (x.injective.ne hij)).isUnit
    · intro i hi
      apply dvd_iff_isRoot.mpr
      change (p - I).eval (x i) = 0
      rw [eval_sub, ha i hi, show I.eval (x i) = u i from
        Lagrange.eval_interpolate_at_node u x.injective.injOn hi, sub_self]
  obtain ⟨q, hq⟩ := hd
  refine ⟨q, ?_, ?_⟩
  · by_cases hz : q = 0
    · simp [hz, Nat.sub_pos_of_lt hk]
    have hdeg : (p - I).natDegree < k :=
      lt_of_le_of_lt (natDegree_sub_le p I) (max_lt hp ((interp_bound x A u).trans_lt hk))
    rw [hq, natDegree_mul Lagrange.nodal_ne_zero hz, Lagrange.natDegree_nodal] at hdeg
    omega
  · intro i hi
    have h := congrArg (Polynomial.eval (x i)) hq
    rw [eval_sub, eval_mul] at h
    rw [shorten, eq_div_iff (away x A hi), mul_comm, ← h]
    exact (sub_left_inj).symm

/-- Existence of a row explanation, independent of which witness was selected. -/
def Fits (k : ℕ) (S : Finset ι) (u : ι → F) : Prop :=
  ∃ p : F[X], p.natDegree < k ∧ ∀ i ∈ S, p.eval (x i) = u i


/-- Division and locator extension are inverse tests of joint explainability. -/
theorem fits_iff (u : ι → F) {S : Finset ι} {k : ℕ} (hk : A.card < k) (ha : A ⊆ S) :
    Fits x k S u ↔ Fits x (k - A.card) (S \ A) (shorten x A u) := by
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨q, hq, h⟩ := shorten_decoder x A u p hk hp (fun i hi => he i (ha hi))
    exact ⟨q, hq, fun i hi => (h i (mem_sdiff.mp hi).2).mp (he i (mem_sdiff.mp hi).1)⟩
  · rintro ⟨q, hq, he⟩
    refine ⟨Lagrange.interpolate A x u + Lagrange.nodal A x * q, ?_, ?_⟩
    · have bound := natDegree_mul_le (p := Lagrange.nodal A x) (q := q)
      rw [Lagrange.natDegree_nodal] at bound
      exact lt_of_le_of_lt (natDegree_add_le _ _)
        (max_lt ((interp_bound x A u).trans_lt hk) (by omega))
    · intro i hi
      rw [eval_add, eval_mul]
      by_cases h : i ∈ A
      · rw [Lagrange.eval_nodal_at_node h, zero_mul, add_zero]
        exact Lagrange.eval_interpolate_at_node u x.injective.injOn h
      · rw [he i (mem_sdiff.mpr ⟨hi, h⟩), shorten, mul_div_cancel₀ _ (away x A h)]
        exact add_sub_cancel _ _

/-- The nonjoint condition is equivalent on the same shortened set. -/
theorem nonjoint_iff (u v : ι → F) {S : Finset ι} {k : ℕ}
    (hk : A.card < k) (ha : A ⊆ S) :
    (¬ (Fits x k S u ∧ Fits x k S v)) ↔
      ¬ (Fits x (k - A.card) (S \ A) (shorten x A u) ∧
         Fits x (k - A.card) (S \ A) (shorten x A v)) := by
  rw [fits_iff x A u hk ha, fits_iff x A v hk ha]

variable {Λ : Type*}

/-- Each selected label contributes its full residual size to the next level. -/
theorem sum_children (labels : Finset Λ) (hits : Λ → Finset ι) (sites : Finset ι)
    (sub : ∀ z ∈ labels, hits z ⊆ sites) :
    (∑ i ∈ sites \ A, (labels.filter fun z => insert i A ⊆ hits z).card) =
      ∑ z ∈ labels.filter (fun z => A ⊆ hits z), ((hits z).card - A.card) := by
  simp only [card_filter]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl ?_
  intro z hz
  by_cases h : A ⊆ hits z
  · simp only [insert_subset_iff, h, and_true, ite_true]
    rw [← card_filter]
    have he : (sites \ A).filter (fun i => i ∈ hits z) = hits z \ A := by
      ext i
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub z hz h.1, h.2⟩, h.1⟩⟩
    rw [he, card_sdiff_of_subset h]
  · simp [insert_subset_iff, h]

/-- The nested integer bound conditional on the child counts. -/
theorem child_bound (labels : Finset Λ) (hits : Λ → Finset ι) (sites : Finset ι)
    (sub : ∀ z ∈ labels, hits z ⊆ sites) (t B : ℕ)
    (size : ∀ z ∈ labels, t ≤ (hits z).card)
    (cap : ∀ i ∈ sites \ A, (labels.filter fun z => insert i A ⊆ hits z).card ≤ B) :
    (labels.filter fun z => A ⊆ hits z).card * (t - A.card) ≤ (sites \ A).card * B := by
  apply le_trans _ (show (∑ i ∈ sites \ A, (labels.filter fun z => insert i A ⊆ hits z).card)
    ≤ (sites \ A).card * B from by simpa using sum_le_sum cap)
  rw [sum_children A labels hits sites sub, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum (fun z hz => Nat.sub_le_sub_right (size z (mem_filter.mp hz).1) _)

/-- Once the short-support charge is paid, a nine-support can lose
at most 4+10u more than it contributes. Longer supports lose nothing. -/
theorem long_price (m r u : ℕ) (hm : 9 ≤ m) (hx : m ≤ 12) (hr : r ≤ u) (hu : u ≤ 4) :
    40 * r + 10 * ((m.choose 4 - 15 * r) / 5) + 6 * 56 ≤
      80 + 6 * m.choose 3 + (if m = 9 then 4 + 10 * u else 0) := by
  have cases : m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    norm_num [Nat.choose] <;> omega

/-- Summed triple prices are short by at least 32 at 67 labels. The
three-unit allowance covers all pairs of saturated cores. -/
theorem weak_slack (u n₉ : ℕ) (hu : u ≤ 4)
    (pairs : 8 * n₉ + 15 * u ≤ 44 + 3 * (u * (u - 1) / 2) + 3) :
    80 * 67 + 80 * u + (4 + 10 * u) * n₉ + 32 ≤ 6 * (67 * 56 - 5 * 560) := by
  have cases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

omit [DecidableEq ι] in
/-- For the guarded bound, count covered pairs from the total incidences of
critical cores and a chosen subfamily of ordinary cores. The second-moment
bound allows one common pair unless both cores are ordinary. -/
theorem covered_pairs (covered : Finset ι) (d : ι → ℕ) (p i : ℕ)
    (total : ∑ a ∈ covered, d a = 15 * (p + i))
    (moment : ∑ a ∈ covered, d a ^ 2 ≤
      15 * (p + i) + 2 * ((p + i).choose 2 + 2 * i.choose 2)) :
    (15 * (p + i)) ^ 2 ≤
      covered.card * (15 * (p + i) + 2 * ((p + i).choose 2 + 2 * i.choose 2)) := by
  have h := sum_mul_sq_le_sq_mul_sq covered (fun _ : ι => (1 : ℕ)) d
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, total] at h
  exact h.trans (Nat.mul_le_mul_left _ moment)

/-- The three side points of a projective triangle cannot be collinear
and their opposite cevians concurrent in odd characteristic. These are
the four remaining Fano incidences after choosing coordinate vertices. -/
theorem no_fano (a b c d e f x y z : F) (two : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hx : x ≠ 0)
    (xy : a * y = b * x) (xz : c * z = d * x) (yz : e * z = f * y)
    (det : a * d * e + b * c * f = 0) : False := by
  have h : a * d * e = b * c * f := by
    apply mul_right_cancel₀ hx
    calc
      _ = a * e * (d * x) := by ring
      _ = a * c * (e * z) := by rw [← xz]; ring
      _ = c * f * (a * y) := by rw [yz]; ring
      _ = _ := by rw [xy]; ring
  rw [← h, ← two_mul] at det
  exact mul_ne_zero two (mul_ne_zero (mul_ne_zero ha hd) he) det

/-- At most one row may have more than five exterior hits if there
are 57 outsiders. The surviving short rows violate the triple count. -/
theorem one_head_cutoff (short long sat : ℕ) (pair : 10 * short + 15 * long ≤ 36 * 16)
    (triples : 10 * short ≤ 6 * 84 + 4 * sat) (hs : sat ≤ 11) :
    short + long + 9 ≤ 65 := by omega

/-- At most two rows per exclusive triple when both heads are full.
Each other row spends at least three exterior pairs. -/
theorem two_head_cutoff (few many : ℕ) (pair : few + 3 * many ≤ 6 * 16)
    (exclusive : few ≤ 2 * 10) : few + many + 18 ≤ 65 := by omega

#print axioms shorten_combination
#print axioms shorten_twice
#print axioms shorten_decoder
#print axioms fits_iff
#print axioms nonjoint_iff
#print axioms sum_children
#print axioms child_bound
#print axioms long_price
#print axioms weak_slack
#print axioms covered_pairs
#print axioms no_fano
#print axioms one_head_cutoff
#print axioms two_head_cutoff

end ProximityGap.CubicAnchorShortening
