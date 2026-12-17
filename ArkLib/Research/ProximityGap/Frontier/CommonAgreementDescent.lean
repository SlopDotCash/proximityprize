/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Root charges and agreement preservation in a common - parameter descent

The geometric normalization is supplied explicitly. These lemmas justify
charging completely inactive fibres to a nonzero residual polynomial,
and recovering a single received value from a nonvanishing representative.
-/

namespace ProximityGap.CommonAgreementDescent

open Polynomial Finset

variable {K I : Type*} [Field K]

/-- A common zero of a polynomial family belongs to its fixed factor if
the normalized values have no common zero there. -/
theorem common_zero_in_factor (F : K[X]) (p : I → K[X]) (t x : K)
    (hzero : ∀ i, F.eval x * (p i).eval t = 0)
    (hbase : ∃ i, (p i).eval t ≠ 0) : F.eval x = 0 := by
  obtain ⟨i, hi⟩ := hbase
  exact (mul_eq_zero.mp (hzero i)).resolve_right hi

/-- The vanisher of the common marked hits divides the fixed message factor.
The nonvanishing hypothesis is precisely base - point - freeness on those hits. -/
theorem common_hits_divide (T : Finset K)
    (F : K[X]) (p : I → K[X]) (t : K → K)
    (hzero : ∀ x ∈ T, ∀ i, F.eval x * (p i).eval (t x) = 0)
    (hbase : ∀ x ∈ T, ∃ i, (p i).eval (t x) ≠ 0) :
    (∏ x ∈ T, (X - C x)) ∣ F := by
  apply Finset.prod_dvd_of_coprime
  · intro x _ y _ hxy
    exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy
  · intro x hx
    exact Polynomial.dvd_iff_isRoot.mpr
      (common_zero_in_factor F p (t x) x (hzero x hx) (hbase x hx))

/-- Completely inactive disjoint fibres spend their full cardinality in
the root budget of the residual common factor. -/
theorem inactive_charge {J : Type*} (T : Finset J)
    (fib : J → Finset K) (h : ℕ) (R : K[X]) (hR : R ≠ 0)
    (hdisj : Set.PairwiseDisjoint (↑T : Set J) fib)
    (hsize : ∀ j ∈ T, (fib j).card = h)
    (hroot : ∀ j ∈ T, ∀ x ∈ fib j, R.eval x = 0) :
    T.card * h ≤ R.natDegree := by
  classical
  have bound : (T.biUnion fib).card ≤ R.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
    exact (Polynomial.mem_roots hR).mpr (hroot j hj x hx)
  rw [card_biUnion hdisj] at bound
  calc
    T.card * h = ∑ j ∈ T, h := by simp
    _ = ∑ j ∈ T, (fib j).card := sum_congr rfl (fun j hj => (hsize j hj).symm)
    _ ≤ R.natDegree := bound

/-- The exact degree identity leaves enough active parameter values.
Here q=d + c + ell is the full root palette and z counts inactive fibres. -/
theorem active_palette_bound {q d c ell h g z residual L : ℕ}
    (hq : q = d + c + ell)
    (hdegree : residual + g = ell * h) (hcharge : z * h ≤ residual)
    (hL : (L - 1) * h < g) (hLpos : 0 < L) :
    d + c + L ≤ q - z := by
  have hz : z + L ≤ ell := by
    by_contra hbad
    have he : ell ≤ z + (L - 1) := by omega
    have hm := Nat.mul_le_mul_right h he
    rw [Nat.add_mul] at hm
    omega
  omega

/-- At a representative where the common multiplier is nonzero, every
marked candidate gives the same normalized received value. -/
theorem quotient_agreement (p : I → K[X]) (Q : I → K[X])
    (tau y scale : K) (hs : scale ≠ 0)
    (hmark : ∀ i, (Q i).eval tau ≠ 0 → y = scale * (p i).eval tau)
    (i : I) (hi : (Q i).eval tau ≠ 0) :
    (p i).eval tau = y / scale := by
  rw [hmark i hi, mul_div_cancel_left₀ _ hs]

/-- A nonzero quotient locator loses at most its degree in an arbitrary
selected quotient grid. This permits puncturing after removing inactive fibres. -/
theorem quotient_hit_count [DecidableEq K] (T : Finset K)
    (p Q : K[X]) (y : K → K) (hQ : Q ≠ 0) (c : ℕ)
    (hdeg : Q.natDegree ≤ c)
    (hmark : ∀ x ∈ T, Q.eval x ≠ 0 → p.eval x = y x) :
    T.card - c ≤ (T.filter (fun x => p.eval x = y x)).card := by
  classical
  have roots : (T.filter (fun x => Q.eval x = 0)).card ≤ c := by
    apply le_trans (Polynomial.card_le_degree_of_subset_roots ?_) hdeg
    intro x hx
    exact (Polynomial.mem_roots hQ).mpr (mem_filter.mp hx).2
  have sub : T.filter (fun x => Q.eval x ≠ 0) ⊆ T.filter (fun x => p.eval x = y x) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
      hmark x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩
  have partition : (T.filter (fun x => Q.eval x = 0)).card +
      (T.filter (fun x => Q.eval x ≠ 0)).card = T.card := by
    simpa only [ne_eq] using card_filter_add_card_filter_not
      (s := T) (p := fun x => Q.eval x = 0)
  have bound := card_le_card sub
  omega

/-- One center simultaneously serves every label on the active palette. -/
theorem quotient_center (T : Finset K)
    (fib : K → Finset K) (scale Y : K → K) (p Q : I → K[X])
    (hactive : ∀ t ∈ T, ∃ x ∈ fib t, scale x ≠ 0)
    (hmark : ∀ t ∈ T, ∀ x ∈ fib t, ∀ i,
      (Q i).eval t ≠ 0 → Y x = scale x * (p i).eval t) :
    ∃ y : K → K, ∀ t ∈ T, ∀ i, (Q i).eval t ≠ 0 → (p i).eval t = y t := by
  classical
  let rep (t : K) (ht : t ∈ T) := Classical.choose (hactive t ht)
  let y (t : K) := if ht : t ∈ T then Y (rep t ht) / scale (rep t ht) else 0
  refine ⟨y, ?_⟩
  intro t ht i hi
  have hr := Classical.choose_spec (hactive t ht)
  change (p i).eval t = if ht : t ∈ T then Y (rep t ht) / scale (rep t ht) else 0
  rw [dite_eq_left ht]
  exact quotient_agreement p Q t (Y (rep t ht)) (scale (rep t ht)) hr.2
    (fun j hj => hmark t ht (rep t ht) hr.1 j hj) i hi

/-- Descent on a marked fibre palette, with all candidates retained.
The polynomial normalization and its degree identity are explicit inputs.
The output center and selected grid are constructed, not assumed. -/
theorem descend [DecidableEq K] (T : Finset K) (fib : K → Finset K)
    (scale Y : K → K) (p Q : I → K[X]) (R : K[X])
    (d c ell h g L : ℕ) (hR : R ≠ 0)
    (hdisj : Set.PairwiseDisjoint (↑T : Set K) fib)
    (hsize : ∀ t ∈ T, (fib t).card = h)
    (hq : T.card = d + c + ell) (hdegree : R.natDegree + g = ell * h)
    (hL : (L - 1) * h < g) (hLpos : 0 < L)
    (hroot : ∀ t ∈ T, ∀ x ∈ fib t, scale x = 0 → R.eval x = 0)
    (hmark : ∀ t ∈ T, ∀ x ∈ fib t, ∀ i,
      (Q i).eval t ≠ 0 → Y x = scale x * (p i).eval t)
    (hQ : ∀ i, Q i ≠ 0) (hdeg : ∀ i, (Q i).natDegree ≤ c) :
    ∃ S : Finset K, S ⊆ T ∧ S.card = d + c + L ∧
      ∃ y : K → K, ∀ i, d + L ≤ (S.filter (fun t => (p i).eval t = y t)).card := by
  classical
  let bad := T.filter (fun t => ∀ x ∈ fib t, scale x = 0)
  let good := T.filter (fun t => ¬ ∀ x ∈ fib t, scale x = 0)
  have charge : bad.card * h ≤ R.natDegree := by
    apply inactive_charge bad fib h R hR
    · intro t ht u hu htu
      exact hdisj (mem_filter.mp ht).1 (mem_filter.mp hu).1 htu
    · intro t ht
      exact hsize t (mem_filter.mp ht).1
    · intro t ht x hx
      exact hroot t (mem_filter.mp ht).1 x hx ((mem_filter.mp ht).2 x hx)
  have total : bad.card + good.card = T.card := by
    exact card_filter_add_card_filter_not (s := T)
      (p := fun t => ∀ x ∈ fib t, scale x = 0)
  have enough : d + c + L ≤ good.card := by
    have hh := active_palette_bound hq hdegree charge hL hLpos
    omega
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq enough
  have hST : S ⊆ T := hS.trans (filter_subset _ _)
  have active : ∀ t ∈ S, ∃ x ∈ fib t, scale x ≠ 0 := by
    intro t ht
    have hb := (mem_filter.mp (hS ht)).2
    simpa only [not_forall, not_imp, exists_prop] using hb
  obtain ⟨y, hy⟩ := quotient_center S fib scale Y p Q active
    (fun t ht => hmark t (hST ht))
  refine ⟨S, hST, hcard, y, ?_⟩
  intro i
  have hc := quotient_hit_count S (p i) (Q i) y (hQ i) c (hdeg i)
    (fun t ht => hy t ht i)
  rw [hcard] at hc
  omega

#print axioms common_zero_in_factor
#print axioms common_hits_divide
#print axioms inactive_charge
#print axioms active_palette_bound
#print axioms quotient_agreement
#print axioms quotient_hit_count
#print axioms quotient_center
#print axioms descend

end ProximityGap.CommonAgreementDescent
