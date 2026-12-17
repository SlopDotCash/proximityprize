/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Interpolation at partial agreement with Frobenius blocks

The grid has an arbitrary cyclic labelling (or any finite additive group labelling).
Its evaluation points have no required group structure. Multiplicities may be zero.
A uniform weight test must hold on *every* set of the specified cardinality.
-/

set_option autoImplicit false
noncomputable section

namespace ProximityGap.FrobeniusBlocks
open Polynomial Finset

variable {I K : Type*} [Field K]

/-- Averaging translates of one set suffices for the uniform test. -/
theorem average [Fintype I] [AddGroup I] (m : I → ℕ) {W t : ℕ}
    (ht : t ≤ Fintype.card I)
    (h : ∀ S : Finset I, S.card = t → W < ∑ i ∈ S, m i) :
    Fintype.card I * W < t * ∑ i, m i := by
  obtain ⟨S, _, he⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using ht)
  have hx (x : I) : W < ∑ i ∈ S, m (i + x) := by
    simpa only [sum_map, Equiv.coe_toEmbedding, Equiv.coe_addRight] using
      h (S.map (Equiv.addRight x).toEmbedding) (by simpa using he)
  calc
    Fintype.card I * W = ∑ _x : I, W := by simp
    _ < ∑ x : I, ∑ i ∈ S, m (i + x) := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => hx x)
    _ = ∑ _i ∈ S, ∑ x : I, m x := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addLeft i) m
    _ = t * ∑ x, m x := by simp [he]

/-- A coefficient that survives vertical translation carries all remaining horizontal
multiplicities. The sites need only be distinct. -/
theorem degree_charge (x : I ↪ K) {f : K[X]} (hf : f ≠ 0)
    (m : I → ℕ) (S : Finset I)
    (h : ∀ i ∈ S, (X - C (x i)) ^ m i ∣ f) :
    ∑ i ∈ S, m i ≤ f.natDegree := by
  have hd : ∏ i ∈ S, (X - C (x i)) ^ m i ∣ f :=
    prod_dvd_of_coprime (fun _ _ _ _ hij =>
      (Polynomial.pairwise_coprime_X_sub_C x.injective hij).pow) h
  have he := natDegree_le_of_dvd hd hf
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)] at he
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using he

/-- Numerical comparison in a form avoiding all division. The smaller block ends at H,
the larger begins no earlier than p times the scale P. -/
theorem jump {n D p a t W M P H : ℕ}
    (ht : t ≤ n)
    (hgap : t * (n - D) * a ≤ (n - t) * (p * D))
    (hlow : M ≤ W + (n - D) * H)
    (hH : H ≤ a * P) (hhigh : p * D * P ≤ W) :
    t * M ≤ n * W := by
  have hu : t * ((n - D) * H) ≤ (n - t) * W := by
    calc
      _ ≤ t * ((n - D) * (a * P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH)
      _ = t * (n - D) * a * P := by ring
      _ ≤ (n - t) * (p * D) * P := Nat.mul_le_mul_right _ hgap
      _ = (n - t) * (p * D * P) := by ring
      _ ≤ (n - t) * W := Nat.mul_le_mul_left _ hhigh
  calc
    _ ≤ t * (W + (n - D) * H) := Nat.mul_le_mul_left t hlow
    _ ≤ (t + (n - t)) * W := by rw [mul_add, add_mul]; exact Nat.add_le_add_left hu _
    _ = n * W := by rw [Nat.add_sub_of_le ht]

/-- The weight upper bound only constrains nonzero coefficients. -/
def Weighted (Q : K[X][X]) (D W : ℕ) : Prop :=
  ∀ j ∈ Q.support, (Q.coeff j).natDegree + D * j ≤ W

/-- Coefficients in the translated Y-coordinate express the local multiplicity condition. -/
def Contact (Q : K[X][X]) (x : I ↪ K) (y : I → K) (m : I → ℕ) : Prop :=
  ∀ i j, (X - C (x i)) ^ (m i - j) ∣ (Q.comp (X + C (C (y i)))).coeff j

theorem bound_eval {Q : K[X][X]} {D W : ℕ} (h : Weighted Q D W)
    {f : K[X]} (hf : f.natDegree ≤ D) : (Q.eval f).natDegree ≤ W := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply natDegree_mul_le.trans
  rw [natDegree_pow, mul_comm j]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right j hf) _).trans (h j hj)

theorem contact_eval {Q : K[X][X]} {x : I ↪ K} {y : I → K} {m : I → ℕ}
    (h : Contact Q x y m) {f : K[X]} {i : I} (hi : f.eval (x i) = y i) :
    (X - C (x i)) ^ m i ∣ Q.eval f := by
  let z := f - C (y i)
  have hz : X - C (x i) ∣ z := by
    rw [dvd_iff_isRoot]
    simp [Polynomial.IsRoot, z, hi]
  have ev : Q.eval f = (Q.comp (X + C (C (y i)))).eval z := by
    simp [eval_comp, z]
  rw [ev, eval_eq_sum, Polynomial.sum_def]
  apply Finset.dvd_sum
  intro j _
  exact (pow_dvd_pow (X - C (x i)) (show m i ≤ m i - j + j by omega)).trans
    (by rw [pow_add]; exact mul_dvd_mul (h i j) (pow_dvd_pow_of_dvd hz j))

/-- Root forcing on any set of agreements with total multiplicity greater than W. -/
theorem root {Q : K[X][X]} {x : I ↪ K} {y : I → K} {m : I → ℕ}
    {D W : ℕ} (hw : Weighted Q D W) (hc : Contact Q x y m)
    {f : K[X]} (hf : f.natDegree ≤ D) (S : Finset I)
    (hs : W < ∑ i ∈ S, m i) (ha : ∀ i ∈ S, f.eval (x i) = y i) :
    Q.eval f = 0 := by
  by_contra hh
  exact hs.not_ge ((degree_charge x hh m S (fun i hi => contact_eval hc (ha i hi))).trans
    (bound_eval hw hf))

/-- Frobenius substitution does not increase the number of distinct polynomial roots. -/
theorem one_block {p : ℕ} [ExpChar K p] {A : K[X][X]} (hA : A ≠ 0)
    (e : ℕ) (L : Finset K[X])
    (h : ∀ f ∈ L, (expand K[X] (p ^ e) A).eval f = 0) :
    L.card ≤ A.natDegree := by
  classical
  let g : K[X] ↪ K[X] := ⟨iterateFrobenius K[X] p e, iterateFrobenius_inj K[X] p e⟩
  rw [← card_map (f := g)]
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  change z ∈ L.map g at hz
  obtain ⟨f, hf, rfl⟩ := mem_map.mp hz
  rw [mem_roots hA]
  simpa [g, Polynomial.IsRoot, expand_eval, iterateFrobenius_def] using h f hf

/-- The last coefficient below the next power of p cannot mix with a higher block
under vertical translation, even if the exponents within a block are consecutive. -/
theorem unchanged {p e H : ℕ} [ExpChar K p] {Q : K[X][X]} (z : K[X])
    (hH : 0 < H) (hh : H < p ^ e)
    (hi : ∀ j ∈ Q.support, H < j → p ^ e ∣ j) :
    (Q.comp (X + C z)).coeff H = Q.coeff H := by
  rw [comp_eq_sum_left, Polynomial.coeff_sum, Polynomial.sum_def]
  rw [Finset.sum_eq_single H]
  · simp [coeff_C_mul, coeff_X_add_C_pow]
  · intro j hj hne
    rw [coeff_C_mul]
    rcases lt_or_gt_of_ne hne with h | h
    · have hz : ((X + C z) ^ j).natDegree < H := by
        rw [natDegree_pow, natDegree_X_add_C, mul_one]
        exact h
      rw [coeff_eq_zero_of_natDegree_lt hz, mul_zero]
    obtain ⟨b, rfl⟩ := hi j hj h
    have he : (X + C z) ^ (p ^ e * b) =
        expand K[X] (p ^ e) ((X + C z ^ p ^ e) ^ b) := by
      rw [pow_mul, add_pow_expChar_pow, map_pow, map_add, expand_X, map_pow, expand_C]
    have hn : ¬p ^ e ∣ H := fun hd => hh.not_ge (Nat.le_of_dvd hH hd)
    rw [he, coeff_expand (hH.trans hh), ite_eq_right hn, mul_zero]
  · intro h
    simp [notMem_support_iff.mp h]

variable [Fintype I]

/-- An exposed coefficient forces a lower bound for the interpolation weight even
when each site has a different local multiplicity. -/
theorem price {p e H : ℕ} [ExpChar K p] {Q : K[X][X]}
    {x : I ↪ K} {y : I → K} {m : I → ℕ} {D W : ℕ}
    (hw : Weighted Q D W) (hc : Contact Q x y m) (hD : D ≤ Fintype.card I)
    (hn : H ∈ Q.support) (hH : 0 < H) (hh : H < p ^ e)
    (hi : ∀ j ∈ Q.support, H < j → p ^ e ∣ j) :
    ∑ i, m i ≤ W + (Fintype.card I - D) * H := by
  have hd : ∑ i, (m i - H) ≤ (Q.coeff H).natDegree := by
    apply degree_charge x (mem_support_iff.mp hn) (fun i => m i - H) univ
    intro i _
    rw [← unchanged (C (y i)) hH hh hi]
    exact hc i H
  calc
    _ ≤ ∑ i, (m i - H + H) := sum_le_sum (by intros; omega)
    _ = ∑ i, (m i - H) + Fintype.card I * H := by simp [sum_add_distrib]
    _ = ∑ i, (m i - H) + D * H + (Fintype.card I - D) * H := by
      rw [add_assoc, ← add_mul, Nat.add_sub_of_le hD]
    _ ≤ _ := Nat.add_le_add_right ((Nat.add_le_add_right hd _).trans (hw H hn)) _

/-- Allowed positive exponents in the bivariate certificate. -/
def Blocks (Q : K[X][X]) (p a : ℕ) : Prop :=
  ∀ j ∈ Q.support, 0 < j → ∃ e u : ℕ, 0 < u ∧ u ≤ a ∧ j = u * p ^ e

theorem compress {Q : K[X][X]} {b a : ℕ} (hb : 0 < b)
    (h : ∀ j ∈ Q.support, b ∣ j ∧ j ≤ a * b) :
    ∃ A : K[X][X], A.natDegree ≤ a ∧ expand K[X] b A = Q := by
  refine ⟨contract b Q, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_contract hb.ne']
    apply notMem_support_iff.mp
    exact fun hm => (Nat.mul_lt_mul_of_pos_right hj hb).not_ge (h _ hm).2
  · apply Polynomial.ext
    intro j
    rw [coeff_expand hb]
    split_ifs with hbj
    · rw [coeff_contract hb.ne', Nat.div_mul_cancel hbj]
    · exact (notMem_support_iff.mp fun hj => hbj (h _ hj).1).symm

/-- At the uniform t-hit threshold, only one positive Frobenius block can occur.
There is no a priori bound on the largest exponent or on the local multiplicities. -/
theorem collapse [AddGroup I] {p a D W t : ℕ} [ExpChar K p] {Q : K[X][X]}
    {x : I ↪ K} {y : I → K} {m : I → ℕ}
    (hw : Weighted Q D W) (hc : Contact Q x y m)
    (hp : 0 < p) (ha : a < p) (hb : Blocks Q p a)
    (hD : D ≤ Fintype.card I) (ht : t ≤ Fintype.card I)
    (hgap : t * (Fintype.card I - D) * a ≤ (Fintype.card I - t) * (p * D))
    (hu : ∀ S : Finset I, S.card = t → W < ∑ i ∈ S, m i) :
    ∃ e : ℕ, ∃ A : K[X][X], A.natDegree ≤ a ∧ expand K[X] (p ^ e) A = Q := by
  classical
  let T := Q.support.filter (0 < ·)
  by_cases ht0 : T.Nonempty
  · obtain ⟨l, hl, hmin⟩ := T.exists_min_image id ht0
    obtain ⟨hls, hlp⟩ := mem_filter.mp hl
    obtain ⟨e, u, hu0, hua, hlu⟩ := hb l hls hlp
    have hP : 0 < p ^ e := pow_pos hp _
    have hlower : p ^ e ≤ l := by rw [hlu]; exact Nat.le_mul_of_pos_left _ hu0
    have hupper : l ≤ a * p ^ e := by rw [hlu]; exact Nat.mul_le_mul_right _ hua
    have hs : a * p ^ e < p ^ (e + 1) := by
      rw [pow_succ, mul_comm (p ^ e)]
      exact Nat.mul_lt_mul_of_pos_right ha hP
    let U := Q.support.filter (· ≤ a * p ^ e)
    obtain ⟨H, hHU, hmax⟩ := U.exists_max_image id
      ⟨l, mem_filter.mpr ⟨hls, hupper⟩⟩
    obtain ⟨hHs, hHa⟩ := mem_filter.mp hHU
    have hH : 0 < H := hlp.trans_le (hmax l (mem_filter.mpr ⟨hls, hupper⟩))
    have hhi : ∀ j ∈ Q.support, H < j → p ^ (e+1) ∣ j := by
      intro j hj hjH
      obtain ⟨f, v, _, hva, rfl⟩ := hb j hj (hH.trans hjH)
      have hef : e < f := by
        by_contra! hle
        exact hjH.not_ge (hmax _ (mem_filter.mpr
          ⟨hj, Nat.mul_le_mul hva (Nat.pow_le_pow_right hp hle)⟩))
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hef) _
    have hcost := price hw hc hD hHs hH (hHa.trans_lt hs) hhi
    refine ⟨e, compress hP ?_⟩
    intro j hj
    by_cases hj0 : j = 0
    · simp [hj0]
    have hjp := Nat.pos_of_ne_zero hj0
    obtain ⟨f, v, hv, hva, rfl⟩ := hb j hj hjp
    have hef : e ≤ f := by
      by_contra! hfe
      have hlt : v * p ^ f < p ^ (f + 1) := by
        rw [pow_succ, mul_comm (p ^ f)]
        exact Nat.mul_lt_mul_of_pos_right (hva.trans_lt ha) (pow_pos hp _)
      exact (hlt.trans_le (Nat.pow_le_pow_right hp hfe)).not_ge
        (hlower.trans (hmin _ (mem_filter.mpr ⟨hj, hjp⟩)))
    refine ⟨dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hef) _, ?_⟩
    rcases hef.eq_or_lt with rfl | hef'
    · exact Nat.mul_le_mul_right _ hva
    have hij : p * D * p ^ e ≤ W := by
      calc
        _ = D * p ^ (e + 1) := by rw [pow_succ]; ring
        _ ≤ D * (v * p ^ f) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hp hef').trans
          (Nat.le_mul_of_pos_left _ hv))
        _ ≤ _ := (Nat.le_add_left _ _).trans (hw _ hj)
    exact False.elim ((average m ht hu).not_ge (jump ht hgap hcost hHa hij))
  · refine ⟨0, compress (pow_pos hp _) ?_⟩
    intro j hj
    have hz : j = 0 := Nat.eq_zero_of_not_pos (fun h => ht0 ⟨j, mem_filter.mpr ⟨hj, h⟩⟩)
    simp [hz]


/-- A uniform partial-agreement certificate with block width a can cover at most a
distinct messages when the gap inequality holds. -/
theorem list_bound [AddGroup I] {p a D W t : ℕ} [ExpChar K p] {Q : K[X][X]}
    {x : I ↪ K} {y : I → K} {m : I → ℕ}
    (hne : Q ≠ 0) (hw : Weighted Q D W) (hc : Contact Q x y m)
    (hp : 0 < p) (ha : a < p) (hb : Blocks Q p a)
    (hD : D ≤ Fintype.card I) (ht : t ≤ Fintype.card I)
    (hgap : t * (Fintype.card I - D) * a ≤ (Fintype.card I - t) * (p * D))
    (hu : ∀ S : Finset I, S.card = t → W < ∑ i ∈ S, m i)
    (L : Finset K[X])
    (hL : ∀ f ∈ L, f.natDegree ≤ D ∧
      ∃ S : Finset I, S.card = t ∧ ∀ i ∈ S, f.eval (x i) = y i) :
    L.card ≤ a := by
  obtain ⟨e, A, he, hA⟩ := collapse hw hc hp ha hb hD ht hgap hu
  have hn : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact hne hA.symm
  apply le_trans _ he
  apply one_block (p := p) hn e
  intro f hf
  obtain ⟨hd, S, hs, hagree⟩ := hL f hf
  rw [hA]
  exact root hw hc hd S (hu S hs) hagree

/-- One numerical check covers every strict partial agreement t and every rate in
the prize family at n = 2^30 for p at least 2^254. -/
theorem production_gap {p D t a : ℕ}
    (hp : 2^254 ≤ p) (hD : 67108863 ≤ D) (ht : t < 1073741824) (ha : a ≤ 2^219) :
    t * (1073741824 - D) * a ≤ (1073741824 - t) * (p * D) := by
  calc
    _ ≤ 1073741823 * (1073741824 - 67108863) * 2^219 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.sub_le_sub_left hD _)) ha
    _ ≤ 1 * (2^254 * 67108863) := by decide +kernel
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp hD)

#print axioms average
#print axioms degree_charge
#print axioms root
#print axioms one_block
#print axioms unchanged
#print axioms price
#print axioms collapse
#print axioms list_bound
#print axioms production_gap

end ProximityGap.FrobeniusBlocks
