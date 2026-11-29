/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.P1HalfFourHeadAllocationIff

/-! # Near-four-fiber structure of every first-prime half-rate overrun

Let four distinct scalar polynomials `f_0, …, f_3` of degree at most `k - 2` be evaluated on an
injective domain. At each coordinate their four values form one of five equality types:
all distinct, one pair (`2+1+1`), two pairs (`2+2`), exactly three equal (`3+1`), or all equal.
The **defect** of the tuple charges `3, 2, 4, 0, 3` for these types.

`defect_bound`: if an allocation of the tuple has every occupied core of size at least `T` and
capacity above the block length `n`, then

  `defect + 24 T + 27 ≤ 12 n + 12 k`.

The proof is one exhaustive per-coordinate inequality
`3·(labels) + 6·(core multiplicity) + defect ≤ 15 + (ordered equal pairs)` over all `4^4`
equality patterns and five options (checked by `decide`), summed over the domain, with the
ordered equal pairs bounded by `12 (k - 2)` through root counting.

At rate `1/2` on length `2^30` with `T = 805,306,366 - j` the right side gives
`defect ≤ 21 + 24 j`. Combined with the kernel-checked allocation criterion
(`P1HalfFourHeadAllocationIff`):

* `near_pencil_of_over_budget`: for `j ≤ 17,605,042`, more than `2^30` bad scalars at
  `268,435,457 + j` errors force four distinct polynomials of degree at most `536,870,910`
  whose values split exactly `3+1` at all but at most `(21 + 24 j)/2` coordinates.
* `firstPrime_safe_of_tripleCount`: on the first named prime, if no such four-tuple has at least
  `2^30 - (21 + 24 j)/2` exact-`3+1` coordinates on the canonical subgroup, then
  `(268,435,458 + j)/2^30 ≤ δ*_MCA` at every positive interleaving width.
-/

set_option autoImplicit false

noncomputable section

namespace ArkLib.ProximityGap.Frontier.P1HalfAllocationDefect

open Polynomial Finset Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge
open P1HalfFourHeadAllocationIff
open _root_.ProximityGap.FourHeadPartitionAllocation
  (occupiedCore capacity ordinary holes background)
open scoped NNReal ENNReal

/-! ## The per-coordinate inequality -/

section Site

variable {α : Type*} [DecidableEq α]

/-- Ordered pairs of distinct heads with equal values at one coordinate. -/
def sitePairs (v : Fin 4 → α) : ℕ :=
  ((univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 ≠ p.2 ∧ v p.1 = v p.2).card

/-- The defect charge `3, 2, 4, 0, 3` of the equality types with `0, 2, 4, 6, 12` ordered equal
pairs (all distinct, `2+1+1`, `2+2`, `3+1`, all equal). -/
def siteDefect (v : Fin 4 → α) : ℕ :=
  if sitePairs v = 0 then 3 else if sitePairs v = 2 then 2 else
    if sitePairs v = 4 then 4 else if sitePairs v = 6 then 0 else 3

/-- Labels supplied by one coordinate of an allocation: the number of distinct values at a hole,
and one label at a non-unanimous occupied coordinate. -/
def siteVal (v : Fin 4 → α) : Option (Fin 4) → ℕ
  | none => (univ.image v).card
  | some i0 => if ∃ i, v i ≠ v i0 then 1 else 0

/-- Number of occupied cores containing the coordinate. -/
def siteMult (v : Fin 4 → α) : Option (Fin 4) → ℕ
  | none => 0
  | some i0 => (univ.filter fun i => v i = v i0).card

theorem fin_site_ineq : ∀ (a b c d : Fin 4) (o : Option (Fin 4)),
    3 * siteVal ![a, b, c, d] o + 6 * siteMult ![a, b, c, d] o + siteDefect ![a, b, c, d] ≤
      15 + sitePairs ![a, b, c, d] := by
  decide

/-- Canonical relabeling of a four-value pattern by first occurrence. -/
private def canon (v : Fin 4 → α) : Fin 4 → Fin 4 := fun i =>
  if v 0 = v i then 0 else if v 1 = v i then 1 else if v 2 = v i then 2 else 3

private theorem canon_spec (v : Fin 4 → α) (i : Fin 4) : v (canon v i) = v i := by
  unfold canon
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · fin_cases i <;> simp_all

private theorem canon_eq_iff (v : Fin 4 → α) (i j : Fin 4) :
    canon v i = canon v j ↔ v i = v j := by
  constructor
  · intro h
    rw [← canon_spec v i, ← canon_spec v j, h]
  · intro h
    unfold canon
    rw [h]

private theorem sitePairs_canon (v : Fin 4 → α) : sitePairs (canon v) = sitePairs v := by
  unfold sitePairs
  congr 1
  apply filter_congr
  intro p _
  rw [canon_eq_iff]

private theorem siteDefect_canon (v : Fin 4 → α) : siteDefect (canon v) = siteDefect v := by
  unfold siteDefect
  rw [sitePairs_canon]

private theorem siteVal_canon (v : Fin 4 → α) (o : Option (Fin 4)) :
    siteVal (canon v) o = siteVal v o := by
  cases o with
  | none =>
    change (univ.image (canon v)).card = (univ.image v).card
    have himg : (univ.image (canon v)).image v = univ.image v := by
      rw [image_image]
      congr 1
      funext i
      exact canon_spec v i
    rw [← himg]
    symm
    apply card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_coe.mp hb)
    have hv : v i = v j := by
      have h1 := canon_spec v i
      have h2 := canon_spec v j
      exact h1.symm.trans (hab.trans h2)
    exact (canon_eq_iff v i j).mpr hv
  | some i0 =>
    change (if ∃ i, canon v i ≠ canon v i0 then 1 else 0) =
      (if ∃ i, v i ≠ v i0 then 1 else 0)
    have hiff : (∃ i, canon v i ≠ canon v i0) ↔ (∃ i, v i ≠ v i0) := by
      simp only [ne_eq, canon_eq_iff]
    by_cases h : ∃ i, v i ≠ v i0
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]

private theorem siteMult_canon (v : Fin 4 → α) (o : Option (Fin 4)) :
    siteMult (canon v) o = siteMult v o := by
  cases o with
  | none => rfl
  | some i0 =>
    change (univ.filter fun i => canon v i = canon v i0).card =
      (univ.filter fun i => v i = v i0).card
    congr 1
    apply filter_congr
    intro i _
    exact canon_eq_iff v i i0

/-- **Exhaustive per-coordinate inequality** for four values in any type with decidable
equality and every allocation option. -/
theorem site_ineq (v : Fin 4 → α) (o : Option (Fin 4)) :
    3 * siteVal v o + 6 * siteMult v o + siteDefect v ≤ 15 + sitePairs v := by
  rw [← siteVal_canon, ← siteMult_canon, ← siteDefect_canon, ← sitePairs_canon]
  have h := fin_site_ineq (canon v 0) (canon v 1) (canon v 2) (canon v 3) o
  have he : ![canon v 0, canon v 1, canon v 2, canon v 3] = canon v := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

theorem fin_triple_pair : ∀ (a b c d : Fin 4), sitePairs ![a, b, c, d] = 6 → a = b ∨ c = d := by
  decide

/-- At an exact `3+1` coordinate one of the two complementary pairs `{0,1}`, `{2,3}` agrees. -/
theorem triple_pair (v : Fin 4 → α) (h : sitePairs v = 6) : v 0 = v 1 ∨ v 2 = v 3 := by
  rw [← sitePairs_canon] at h
  have he : ![canon v 0, canon v 1, canon v 2, canon v 3] = canon v := by
    funext i
    fin_cases i <;> rfl
  rcases fin_triple_pair (canon v 0) (canon v 1) (canon v 2) (canon v 3) (by rwa [he]) with
    h1 | h1
  · exact Or.inl ((canon_eq_iff v 0 1).mp h1)
  · exact Or.inr ((canon_eq_iff v 2 3).mp h1)

/-- Every coordinate that is not an exact `3+1` split has defect at least two. -/
theorem two_le_siteDefect (v : Fin 4 → α) (h : sitePairs v ≠ 6) : 2 ≤ siteDefect v := by
  unfold siteDefect
  split_ifs <;> omega

end Site

/-! ## Summation over the domain -/

section Global

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- Total defect of a four-tuple on the domain. -/
def defect (dom : I ↪ F) (f : Fin 4 → F[X]) : ℕ :=
  ∑ x : I, siteDefect (fun i => (f i).eval (dom x))

/-- Number of coordinates where the four values split exactly `3+1`. -/
def tripleCount (dom : I ↪ F) (f : Fin 4 → F[X]) : ℕ :=
  (univ.filter fun x => sitePairs (fun i => (f i).eval (dom x)) = 6).card

omit [Fintype F] [DecidableEq I] in
theorem two_mul_card_le_defect (dom : I ↪ F) (f : Fin 4 → F[X]) :
    2 * (Fintype.card I - tripleCount dom f) ≤ defect dom f := by
  classical
  have hsplit := (univ : Finset I).card_filter_add_card_filter_not
    (fun x => sitePairs (fun i => (f i).eval (dom x)) = 6)
  rw [card_univ] at hsplit
  have hle : ∑ x ∈ univ.filter (fun x => ¬ sitePairs (fun i => (f i).eval (dom x)) = 6), 2 ≤
      defect dom f := by
    unfold defect
    calc ∑ x ∈ univ.filter (fun x => ¬ sitePairs (fun i => (f i).eval (dom x)) = 6), 2
        ≤ ∑ x ∈ univ.filter (fun x => ¬ sitePairs (fun i => (f i).eval (dom x)) = 6),
            siteDefect (fun i => (f i).eval (dom x)) :=
          sum_le_sum fun x hx => two_le_siteDefect _ (mem_filter.mp hx).2
      _ ≤ ∑ x : I, siteDefect (fun i => (f i).eval (dom x)) :=
          sum_le_sum_of_subset (filter_subset _ _)
  rw [sum_const, smul_eq_mul] at hle
  unfold tripleCount
  omega

/-- **Universal triple-count ceiling.** Four distinct polynomials of degree at most `k - 2`
split exactly `3+1` at no more than `2k - 4` coordinates. -/
theorem tripleCount_le (dom : I ↪ F) (f : Fin 4 → F[X]) {k : ℕ}
    (hinj : Function.Injective f) (hdeg : ∀ i, (f i).natDegree + 2 ≤ k) :
    tripleCount dom f + 4 ≤ 2 * k := by
  classical
  have hsub : (univ.filter fun x => sitePairs (fun i => (f i).eval (dom x)) = 6) ⊆
      (univ.filter fun x => (f 0 - f 1).eval (dom x) = 0) ∪
        (univ.filter fun x => (f 2 - f 3).eval (dom x) = 0) := by
    intro x hx
    rcases triple_pair _ (mem_filter.mp hx).2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by rw [eval_sub, sub_eq_zero]; exact h⟩)
    · exact mem_union_right _
        (mem_filter.mpr ⟨mem_univ _, by rw [eval_sub, sub_eq_zero]; exact h⟩)
  have h1 := ArkLib.CS25.card_domain_roots_le dom (f 0 - f 1)
    (sub_ne_zero.mpr (hinj.ne (by decide)))
  have h2 := ArkLib.CS25.card_domain_roots_le dom (f 2 - f 3)
    (sub_ne_zero.mpr (hinj.ne (by decide)))
  have d1 := natDegree_sub_le (f 0) (f 1)
  have d2 := natDegree_sub_le (f 2) (f 3)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  have e0 := hdeg 0
  have e1 := hdeg 1
  have e2 := hdeg 2
  have e3 := hdeg 3
  unfold tripleCount
  omega

omit [Fintype F] in
private theorem capacity_eq_sum (dom : I ↪ F) (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)) :
    capacity dom f choice = ∑ x : I, siteVal (fun i => (f i).eval (dom x)) (choice x) := by
  classical
  have hpt (x : I) : siteVal (fun i => (f i).eval (dom x)) (choice x) =
      (if x ∈ ordinary dom f choice then 1 else 0) +
      (if x ∈ holes choice then (univ.image fun i => (f i).eval (dom x)).card else 0) := by
    cases hc : choice x with
    | none =>
      have hno : x ∉ ordinary dom f choice := by
        intro ho
        have h1 := (mem_filter.mp ho).2.1
        rw [hc] at h1
        simp at h1
      have hh : x ∈ holes choice := mem_filter.mpr ⟨mem_univ _, hc⟩
      rw [if_neg hno, if_pos hh, zero_add]
      change (univ.image fun i => (f i).eval (dom x)).card = _
      rfl
    | some i0 =>
      have hnh : x ∉ holes choice := by
        intro hh
        have h2 := (mem_filter.mp hh).2
        rw [hc] at h2
        exact Option.some_ne_none _ h2
      rw [if_neg hnh, add_zero]
      change (if ∃ i, (f i).eval (dom x) ≠ (f i0).eval (dom x) then 1 else 0) = _
      have hiff : x ∈ ordinary dom f choice ↔ ∃ i, (f i).eval (dom x) ≠ (f i0).eval (dom x) := by
        constructor
        · intro ho
          obtain ⟨i, hi⟩ := (mem_filter.mp ho).2.2
          refine ⟨i, ?_⟩
          unfold background at hi
          rwa [hc, Option.getD_some] at hi
        · intro hex
          refine mem_filter.mpr ⟨mem_univ _, by rw [hc]; rfl, ?_⟩
          obtain ⟨i, hi⟩ := hex
          refine ⟨i, ?_⟩
          unfold background
          rwa [hc, Option.getD_some]
      by_cases h : ∃ i, (f i).eval (dom x) ≠ (f i0).eval (dom x)
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (mt hiff.mp h)]
  rw [sum_congr rfl (fun x _ => hpt x), sum_add_distrib]
  unfold capacity
  have hord_sum : (∑ x : I, if x ∈ ordinary dom f choice then 1 else 0) =
      (ordinary dom f choice).card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  have hhole_sum : (∑ x : I, if x ∈ holes choice then
      (univ.image fun i => (f i).eval (dom x)).card else 0) =
      ∑ x : ↥(holes choice), (univ.image fun i => (f i).eval (dom x.val)).card := by
    rw [sum_ite_mem, univ_inter, ← sum_coe_sort]
  rw [hord_sum, hhole_sum]

omit [Fintype F] in
private theorem cores_eq_sum (dom : I ↪ F) (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)) :
    ∑ i : Fin 4, (occupiedCore dom f choice i).card =
      ∑ x : I, siteMult (fun i => (f i).eval (dom x)) (choice x) := by
  classical
  rw [ArkLib.Coverage.sum_card_eq_sum_degree (occupiedCore dom f choice)]
  apply sum_congr rfl
  intro x _
  cases hc : choice x with
  | none =>
    change _ = 0
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro i _ hxi
    have h1 := (mem_filter.mp hxi).2.1
    rw [hc] at h1
    simp at h1
  | some i0 =>
    change _ = (univ.filter fun i => (f i).eval (dom x) = (f i0).eval (dom x)).card
    congr 1
    apply filter_congr
    intro i _
    constructor
    · intro hxi
      have h2 := (mem_filter.mp hxi).2.2
      unfold background at h2
      rwa [hc, Option.getD_some] at h2
    · intro he
      refine mem_filter.mpr ⟨mem_univ _, by rw [hc]; rfl, ?_⟩
      unfold background
      rwa [hc, Option.getD_some]

private theorem pairs_sum_le (dom : I ↪ F) (f : Fin 4 → F[X]) {k : ℕ}
    (hinj : Function.Injective f) (hdeg : ∀ i, (f i).natDegree + 2 ≤ k) :
    ∑ x : I, sitePairs (fun i => (f i).eval (dom x)) ≤ 12 * (k - 2) := by
  classical
  have h1 (x : I) : sitePairs (fun i => (f i).eval (dom x)) =
      ∑ p : Fin 4 × Fin 4,
        if p.1 ≠ p.2 ∧ (f p.1).eval (dom x) = (f p.2).eval (dom x) then 1 else 0 := by
    unfold sitePairs
    rw [card_filter]
  rw [sum_congr rfl (fun x _ => h1 x), sum_comm]
  have h2 (p : Fin 4 × Fin 4) :
      (∑ x : I, if p.1 ≠ p.2 ∧ (f p.1).eval (dom x) = (f p.2).eval (dom x) then 1 else 0) ≤
        if p.1 ≠ p.2 then k - 2 else 0 := by
    by_cases hp : p.1 ≠ p.2
    · rw [if_pos hp]
      have hsub : (∑ x : I,
          if p.1 ≠ p.2 ∧ (f p.1).eval (dom x) = (f p.2).eval (dom x) then 1 else 0) =
          (univ.filter fun x => (f p.1 - f p.2).eval (dom x) = 0).card := by
        rw [card_filter]
        apply sum_congr rfl
        intro x _
        simp [hp, sub_eq_zero]
      rw [hsub]
      have hne : f p.1 - f p.2 ≠ 0 := sub_ne_zero.mpr (hinj.ne hp)
      have hr := ArkLib.CS25.card_domain_roots_le dom (f p.1 - f p.2) hne
      have hd := natDegree_sub_le (f p.1) (f p.2)
      have d1 := hdeg p.1
      have d2 := hdeg p.2
      omega
    · rw [if_neg hp]
      apply le_of_eq
      apply sum_eq_zero
      intro x _
      rw [if_neg (fun h => hp h.1)]
  calc (∑ p : Fin 4 × Fin 4, ∑ x : I,
        if p.1 ≠ p.2 ∧ (f p.1).eval (dom x) = (f p.2).eval (dom x) then 1 else 0)
      ≤ ∑ p : Fin 4 × Fin 4, (if p.1 ≠ p.2 then k - 2 else 0) := sum_le_sum fun p _ => h2 p
    _ = 12 * (k - 2) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
      simp <;> omega

/-- **Defect bound.** An allocation of four distinct polynomials of degree at most `k - 2` with
all occupied cores of size at least `T` and capacity above the block length satisfies
`defect + 24 T + 27 ≤ 12 n + 12 k`. -/
theorem defect_bound (dom : I ↪ F) (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)) {k T : ℕ}
    (hinj : Function.Injective f) (hdeg : ∀ i, (f i).natDegree + 2 ≤ k)
    (hcore : ∀ i, T ≤ (occupiedCore dom f choice i).card)
    (hcap : Fintype.card I < capacity dom f choice) :
    defect dom f + 24 * T + 27 ≤ 12 * Fintype.card I + 12 * k := by
  classical
  have hk : 2 ≤ k := by have := hdeg 0; omega
  have hsite := sum_le_sum (s := (univ : Finset I)) (fun x _ =>
    site_ineq (fun i => (f i).eval (dom x)) (choice x))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at hsite
  rw [← capacity_eq_sum, ← cores_eq_sum] at hsite
  have hpairs := pairs_sum_le dom f hinj hdeg
  have hcs : 4 * T ≤ ∑ i : Fin 4, (occupiedCore dom f choice i).card := by
    have := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hcore i)
    simpa using this
  unfold defect
  omega

end Global

/-! ## The first-prime half-rate window -/

section Window

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [Nonempty I]
  [DecidableEq I]

/-- **Near-four-fiber structure across `17,605,043` counts.** More than `2^30` bad scalars at
`268,435,457 + j` errors (`j ≤ 17,605,042`, characteristic above `6,404`) force four distinct
polynomials of degree at most `536,870,910`, normalized by `f 0 = 0`, with defect at most
`21 + 24 j`; in particular their four values split exactly `3+1` at all but at most
`(21 + 24 j)/2` coordinates. -/
theorem near_pencil_of_over_budget {p : ℕ} [CharP F p] (hp : 6404 < p) (dom : I ↪ F)
    (hn : Fintype.card I = 1073741824) {j : ℕ} (hj : j ≤ 17605042)
    (u : WordStack F (Fin 2) I)
    (hG : 1073741824 < (badScalars dom 536870912 (radius j) u).card) :
    ∃ f : Fin 4 → F[X], f 0 = 0 ∧ Function.Injective f ∧ (∀ i, (f i).natDegree ≤ 536870910) ∧
      defect dom f ≤ 21 + 24 * j ∧
      2 * (1073741824 - tripleCount dom f) ≤ 21 + 24 * j := by
  obtain ⟨f, choice, h0, hinj, hdeg, hcore, hcap⟩ :=
    allocation_of_over_budget hp dom hn hj u hG
  have hd := defect_bound dom f choice hinj hdeg hcore hcap
  have h2 := two_mul_card_le_defect dom f
  rw [hn] at hd h2
  refine ⟨f, h0, hinj, fun i => by have := hdeg i; omega, by omega, by omega⟩

/-- **The first open count.** More than `2^30` bad scalars at `268,435,457` errors force four
distinct polynomials of degree at most `536,870,910` whose values split exactly `3+1` at between
`2^30 - 10` and `2^30 - 4` coordinates. -/
theorem first_count_tripleCount {p : ℕ} [CharP F p] (hp : 6404 < p) (dom : I ↪ F)
    (hn : Fintype.card I = 1073741824) (u : WordStack F (Fin 2) I)
    (hG : 1073741824 < (badScalars dom 536870912 (radius 0) u).card) :
    ∃ f : Fin 4 → F[X], f 0 = 0 ∧ Function.Injective f ∧ (∀ i, (f i).natDegree ≤ 536870910) ∧
      1073741814 ≤ tripleCount dom f ∧ tripleCount dom f ≤ 1073741820 := by
  obtain ⟨f, h0, hinj, hdeg, _, h2⟩ := near_pencil_of_over_budget hp dom hn (j := 0) (by omega) u hG
  have hle := tripleCount_le dom f (k := 536870912) hinj (fun i => by have := hdeg i; omega)
  exact ⟨f, h0, hinj, hdeg, by omega, by omega⟩

open _root_.ProximityGap.FourHeadWitness (firstDomain)

private abbrev P := PrizeShapePrimeP30.P
private abbrev g := PrizeShapePrimeP30.g
local instance : Fact P.Prime := ⟨PrizeShapePrimeP30.prime_P⟩

/-- **Lower-endpoint criterion by triple counts.** On the first named prime, if every four
distinct polynomials of degree at most `536,870,910` with `f 0 = 0` split exactly `3+1` at fewer
than `2^30 - (21 + 24 j)/2` coordinates of the canonical subgroup (`j ≤ 17,605,042`), then
`(268,435,458 + j)/2^30 ≤ δ*_MCA` at every positive interleaving width. -/
theorem firstPrime_safe_of_tripleCount {j : ℕ} (hj : j ≤ 17605042) (width : ℕ) [NeZero width]
    (hcount : ∀ f : Fin 4 → (ZMod P)[X], f 0 = 0 → Function.Injective f →
      (∀ i, (f i).natDegree ≤ 536870910) →
      21 + 24 * j < 2 * (1073741824 - tripleCount firstDomain f)) :
    ((268435458 + j : ℕ) : ℝ≥0) / 1073741824 ≤
      mcaDeltaStar (F := ZMod P) ((RateHalfApolarThreshold.code g) ^⋈ (Fin width))
        (epsStar : ℝ≥0∞) := by
  apply (firstPrime_mcaDeltaStar_ge_iff hj width).mpr
  intro hall
  obtain ⟨f, choice, h0, hinj, hdeg, hcore, hcap⟩ := hall
  have hd := defect_bound firstDomain f choice hinj hdeg hcore hcap
  have h2 := two_mul_card_le_defect firstDomain f
  have hc := hcount f h0 hinj (fun i => by have := hdeg i; omega)
  have hn : Fintype.card (Fin (2^30)) = 1073741824 := by simp
  rw [hn] at hd h2
  omega

end Window

#print axioms site_ineq
#print axioms defect_bound
#print axioms near_pencil_of_over_budget
#print axioms tripleCount_le
#print axioms first_count_tripleCount
#print axioms firstPrime_safe_of_tripleCount

end ArkLib.ProximityGap.Frontier.P1HalfAllocationDefect
