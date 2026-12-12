/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ListCongruenceEighthDP
import ArkLib.Research.ProximityGap.Frontier.ReservedFiberList
import ArkLib.Research.ProximityGap.Frontier.SmoothDomainMcaEquivalence
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ListDecodability.SymbolMap
import ArkLib.ToMathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-! # Rate-1/8 over-budget closed balls via 16-anchor quotient congruence

Using the 16 reserved anchor fibers `μ₁₆ ⊂ μ₁₂₈` and the 8-tree signature decomposition
of `μ₁₂₈ \ μ₁₆` from `ListCongruenceEighthDP`, we construct explicit closed-ball interleaved
Reed–Solomon lists on every smooth coset of order `2^30` in a finite field (and on the cyclic
domain of any unit of order `2^30` in any field), at every positive interleaving width `m ≥ 1`:

- **First designated prime (`p₁`)**: radius **`920,649,729` errors** (`g = 2,097,152 = h/4`),
  with at least `1,111,144,352 > 2^30` distinct codewords in one closed Hamming ball.
- **Second designated prime (`p₂`)**: radius **`921,814,814` errors** (`g = 932,067 = ⌊h/9⌋`),
  with at least `2,153,561,952 > 2^31` distinct codewords in one closed Hamming ball.

These are upper bounds on the first failing list error count at rate `1/8`. For comparison, the
repository's ceilings when this file was reviewed were `920,811,049` and `921,826,181`
(`docs/research/proximity-gap/staggered-locator-anchors.md`, a written construction with an
executable integer certificate), so these values are lower by `161,320` and `11,367`. They say
nothing about the safe side of the interval.
-/

namespace ProximityGap.ListCongruenceEighthR16

open Finset Polynomial Code ReservedFiberList ListCongruenceEighthDP
open SmoothDomainMcaEquivalence

set_option maxRecDepth 8000
set_option linter.style.longFile 2400

-- `mitmOverlapBound` is used here only through its soundness theorem
-- `card_le_mitmOverlapBound` and the kernel-evaluated totals `w32_overlap_val`,
-- `w30_overlap_val`, `w34_overlap_val`. Keeping it irreducible in this file stops the
-- elaborator from trying to evaluate the dynamic program when it compares closed `ℕ` terms.
attribute [local irreducible] mitmOverlapBound

section Lifting
variable {I J F A : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Field F]

omit [Fintype J] [Field F] in
/-- Self-contained fiber-splitting construction (matching `ReciprocalFiberLists.split_fiber`). -/
private theorem split_fiber [DecidableEq F] (sites : Finset J) (modes : Finset A) (g : ℕ) (base : J → F)
    (pattern : A → J → F) (hcap : modes.card * g ≤ sites.card) :
    ∃ center : J → F, (∀ j ∉ sites, center j = base j) ∧
      ∀ a ∈ modes, g ≤ (sites.filter fun j => center j = pattern a j).card := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥modes × Fin g) (β := ↥sites) (by simpa using hcap)
  let site (u : ↥modes × Fin g) : J := emb u
  let center (j : J) : F := if h : ∃ u, site u = j then pattern h.choose.1 j else base j
  have assigned (u : ↥modes × Fin g) : center (site u) = pattern u.1 (site u) := by
    have h : ∃ v, site v = site u := ⟨u, rfl⟩
    have hu : h.choose = u := emb.injective (Subtype.ext h.choose_spec)
    simp only [center, dite_eq_left h, hu]
  refine ⟨center, ?_, ?_⟩
  · intro j hj
    have h : ¬ ∃ u, site u = j := by
      rintro ⟨u, rfl⟩
      exact hj (emb u).property
    simp only [center, dite_eq_right h]
  · intro a ha
    let f (i : Fin g) : ↥(sites.filter fun j => center j = pattern a j) :=
      ⟨site (⟨a, ha⟩, i), Finset.mem_filter.mpr ⟨(emb _).property, assigned _⟩⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have he : site (⟨a, ha⟩, i) = site (⟨a, ha⟩, j) := congrArg
        (fun t : ↥(sites.filter fun x => center x = pattern a x) => (t : J)) hij
      exact congrArg Prod.snd (emb.injective (Subtype.ext he))
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hinj

omit [Fintype J] [Field F] in
/-- Multi-fiber splitting construction (matching `ReciprocalFiberLists.split_fibers`). -/
private theorem split_fibers {K : Type*} [DecidableEq F] (address : J → K) (sites : K → Finset J)
    (hs : ∀ k j, j ∈ sites k → address j = k) (modes : K → Finset A) (g : ℕ)
    (base : J → F) (pattern : K → A → J → F)
    (hcap : ∀ k, (modes k).card * g ≤ (sites k).card) :
    ∃ center : J → F, (∀ j, j ∉ sites (address j) → center j = base j) ∧
      ∀ k a, a ∈ modes k → g ≤ ((sites k).filter fun j => center j = pattern k a j).card := by
  classical
  choose word outside hits using fun k => split_fiber (sites k) (modes k) g base
    (pattern k) (hcap k)
  refine ⟨fun j => word (address j) j, fun j hj => outside _ _ hj, ?_⟩
  intro k a ha
  have he := Finset.filter_congr (s := sites k)
    (p := fun j => word (address j) j = pattern k a j)
    (q := fun j => word k j = pattern k a j) (fun j hj => by rw [hs k j hj])
  rw [he]
  exact hits k a ha

/-- Monic locator of quotient roots indexed by a selected set. -/
noncomputable def locator (a : I → F) (S : Finset I) : F[X] := ∏ i ∈ S, (X - C (a i))

/-- Multi-anchor locator list lower bound (self-contained equivalent of
`TwoAnchorListWitness.locator_list_lower_many`). -/
theorem locator_list_lower_many [Nonempty J] (D : I × J ↪ F) (a : I ↪ F) (ha : ∀ i, a i ≠ 0)
    (hpowers : ∀ x, D x ^ Fintype.card J = a x.1)
    (res : Finset I) (K : I → Finset F) (empty : ∀ i ∉ res, K i = ∅)
    (family : Finset (Finset I)) (c : F) (b g : ℕ) (hb : 0 < b)
    (hS : ∀ S ∈ family, S.card = b + 1 ∧ Disjoint S res)
    (hconst : ∀ S ∈ family, (locator a S).eval 0 = c)
    (hanchor : ∀ S ∈ family, ∃ i ∈ res, (locator a S).eval (a i) ∈ K i)
    (cap : ∀ i, (K i).card * g ≤ Fintype.card J)
    (htotal : (∑ i ∈ res, (K i).card * g) + (Fintype.card J - 1) ≤ res.card * Fintype.card J) :
    (family.card : ℕ∞) ≤ Lambda (ReedSolomon.code D (b * Fintype.card J) : Set (I × J → F))
      (((Fintype.card (I × J) - ((b + 1) * Fintype.card J + (Fintype.card J - 1) + g) : ℕ) : ℝ)
        / Fintype.card (I × J)) := by
  classical
  let h := Fintype.card J
  have hpos : 0 < h := Fintype.card_pos
  let Rpoly : F[X] := X ^ (b + 1) + C c
  let q (S : Finset I) := (Rpoly - locator a S).divX
  let val (i : I) (v : F) := (Rpoly.eval (a i) - v) / a i
  have hRm : Rpoly.Monic := monic_X_pow_add_C c (by omega)
  have hRd : Rpoly.natDegree = b + 1 := natDegree_X_pow_add_C
  have hd (S : Finset I) (hs : S ∈ family) : (q S).natDegree < b := by
    have hLm : (locator a S).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hLd : (locator a S).natDegree = b + 1 := by
      rw [locator, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simpa [natDegree_X_sub_C] using (hS S hs).1
    have hdiff : (Rpoly - locator a S).natDegree < b + 1 := by
      by_cases h0 : Rpoly - locator a S = 0
      · rw [h0, natDegree_zero]; omega
      · have hle : (Rpoly - locator a S).natDegree ≤ b + 1 :=
          (natDegree_sub_le_of_le hRd.le hLd.le).trans_eq (max_self _)
        refine lt_of_le_of_ne hle fun heq => ?_
        have hlc : (Rpoly - locator a S).coeff (b + 1) = 0 := by
          have hc1 : Rpoly.coeff (b + 1) = 1 := by rw [← hRd, coeff_natDegree]; exact hRm.leadingCoeff
          have hc2 : (locator a S).coeff (b + 1) = 1 := by
            rw [← hLd, coeff_natDegree]; exact hLm.leadingCoeff
          rw [coeff_sub, hc1, hc2, sub_self]
        have hne : (Rpoly - locator a S).coeff (b + 1) ≠ 0 := by
          rw [← heq]; exact leadingCoeff_ne_zero.mpr h0
        exact hne hlc
    change (Rpoly - locator a S).divX.natDegree < b
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  have he (S : Finset I) (hs : S ∈ family) (i : I) :
      (q S).eval (a i) = val i ((locator a S).eval (a i)) := by
    have hzero : (Rpoly - locator a S).coeff 0 = 0 := by
      simp [coeff_zero_eq_eval_zero, Rpoly, hconst S hs]
    have h1 := congrArg (eval (a i)) (divX_mul_X_add (Rpoly - locator a S))
    rw [hzero, C_0, add_zero, eval_mul, eval_X, eval_sub] at h1
    exact (eq_div_iff (ha i)).mpr h1
  let K' (i : I) : Finset F := (K i).image (val i)
  have hK'card (i : I) : (K' i).card * g ≤ (K i).card * g :=
    Nat.mul_le_mul_right g (card_image_le (s := K i) (f := val i))
  have cap' (i : I) : (K' i).card * g ≤ h := (hK'card i).trans (cap i)
  have htotal' : (∑ i ∈ res, (K' i).card * g) + (h - 1) ≤ res.card * h :=
    (Nat.add_le_add_right (sum_le_sum fun i _ => hK'card i) _).trans htotal
  choose A hA cA using fun i => exists_subset_card_eq (s := (univ : Finset J))
    (show (K' i).card * g ≤ univ.card by simpa using cap' i)
  let sites (i : I) := ({i} : Finset I) ×ˢ A i
  have addr (i : I) (x : I × J) (hx : x ∈ sites i) : x.1 = i :=
    mem_singleton.mp (mem_product.mp hx).1
  let occupied := res.biUnion sites
  let region := res ×ˢ (univ : Finset J)
  have occRegion : occupied ⊆ region := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact mem_product.mpr ⟨(addr i x hx) ▸ hi, mem_univ _⟩
  have occCard : occupied.card ≤ ∑ i ∈ res, (K' i).card * g := by
    simpa [occupied, sites, cA] using (card_biUnion_le (s := res) (t := sites))
  have spare : h - 1 ≤ (region \ occupied).card := by
    rw [card_sdiff_of_subset occRegion]
    have hr : region.card = res.card * h := by simp [region, h]
    rw [hr]
    omega
  obtain ⟨Z, hZ, cZ⟩ := exists_subset_card_eq spare
  let H : F[X] := ∏ x ∈ Z, (X - C (D x))
  let base (x : I × J) := H.eval (D x) * val x.1 0
  let pattern (v : F) (x : I × J) := H.eval (D x) * v
  obtain ⟨w, off, hit⟩ := split_fibers Prod.fst sites addr K' g base
    (fun _ => pattern) (fun i => by simp [sites, cA])
  let f (S : Finset I) := H * (q S).comp (X ^ h)
  let word (S : Finset I) (x : I × J) := (f S).eval (D x)
  have value (S : Finset I) (x : I × J) : word S x = H.eval (D x) * (q S).eval (a x.1) := by
    simp [word, f, hpowers, h]
  have hz (x : I × J) : H.eval (D x) = 0 ↔ x ∈ Z := by
    simp [H, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, D.injective.eq_iff]
  have outside (x : I × J) (hx : x.1 ∉ res) : x ∉ sites x.1 ∧ x ∉ Z := by
    have hk0 : K' x.1 = ∅ := by simp [K', empty _ hx]
    have ha0 : A x.1 = ∅ := card_eq_zero.mp (by rw [cA, hk0]; simp)
    exact ⟨by simp [sites, ha0], fun hz' => hx (mem_product.mp (mem_sdiff.mp (hZ hz')).1).1⟩
  have hag (S : Finset I) (hSf : S ∈ family) (i : I) :
      (q S).eval (a i) = val i 0 ↔ i ∈ S := by
    rw [he S hSf i, show val i ((locator a S).eval (a i)) = val i 0 ↔
      (locator a S).eval (a i) = 0 by simp [val, div_left_inj' (ha i)]]
    simp [locator, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, a.injective.eq_iff]
  have ordinary (S : Finset I) (hSf : S ∈ family) (x : I × J) (hx : x.1 ∉ res) :
      word S x = w x ↔ x.1 ∈ S := by
    obtain ⟨ho, hz'⟩ := outside x hx
    rw [off x ho, value]
    exact (mul_right_inj' (fun e => hz' ((hz x).mp e))).trans (hag S hSf _)
  have hinj : Set.InjOn word (family : Set (Finset I)) := by
    intro S hSf T hTf heq
    ext i
    by_cases hi : i ∈ res
    · exact iff_of_false (fun h => Finset.disjoint_left.mp (hS S hSf).2 h hi)
        (fun h => Finset.disjoint_left.mp (hS T hTf).2 h hi)
    let x : I × J := (i, Classical.choice ‹Nonempty J›)
    exact (ordinary S hSf x hi).symm.trans ((congrFun heq x) ▸ ordinary T hTf x hi)
  have hmemb : (↑(family.image word) : Set (I × J → F)) ⊆ closeCodewordsRel
      (ReedSolomon.code D (b * h) : Set (I × J → F)) w
      (((Fintype.card (I × J) - ((b + 1) * h + (h - 1) + g) : ℕ) : ℝ) / Fintype.card (I × J)) := by
    rw [← closeCodewords_eq_closeCodewordsRel]
    intro u hu
    obtain ⟨S, hSf, rfl⟩ := mem_image.mp hu
    refine ⟨ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval (f S) ?_ (fun _ => rfl), ?_⟩
    · have hd1 := hd S hSf
      have hd' := Nat.mul_le_mul_right h (show (q S).natDegree + 1 ≤ b by omega)
      rw [Nat.add_mul, one_mul] at hd'
      apply natDegree_mul_le.trans_lt
      rw [show H.natDegree = h - 1 by simpa [H] using cZ, natDegree_comp, natDegree_X_pow]
      omega
    let plain := S ×ˢ (univ : Finset J)
    let extra := occupied.filter fun x => word S x = w x
    have own (x : I × J) (hx : x ∈ plain) : x.1 ∉ res :=
      Finset.disjoint_left.mp (hS S hSf).2 (mem_product.mp hx).1
    have d₁ : Disjoint plain Z :=
      Finset.disjoint_left.mpr (fun _ hx => (outside _ (own _ hx)).2)
    have d₂ : Disjoint (plain ∪ Z) extra := by
      apply Finset.disjoint_left.mpr
      intro x hx he'
      have occ := (mem_filter.mp he').1
      rcases mem_union.mp hx with hor | hzr
      · exact own x hor (mem_product.mp (occRegion occ)).1
      · exact (mem_sdiff.mp (hZ hzr)).2 occ
    have eg : g ≤ extra.card := by
      obtain ⟨i, hi, hval⟩ := hanchor S hSf
      have hval' : (q S).eval (a i) ∈ K' i := he S hSf i ▸ mem_image_of_mem _ hval
      apply (hit i _ hval').trans (card_le_card _)
      intro x hx
      obtain ⟨hs, hw⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hs⟩,
        by simpa [value, pattern, addr i x hs] using hw.symm⟩
    have sub : (plain ∪ Z) ∪ extra ⊆ univ.filter (fun x => w x = word S x) := by
      intro x hx
      apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hor | hzr
        · exact ((ordinary S hSf x (own x hor)).mpr (mem_product.mp hor).1).symm
        · have ho : x ∉ sites x.1 := by
            intro hx'
            have hi := (mem_product.mp (mem_sdiff.mp (hZ hzr)).1).1
            exact (mem_sdiff.mp (hZ hzr)).2 (mem_biUnion.mpr ⟨x.1, hi, hx'⟩)
          rw [off x ho, value, show base x = H.eval (D x) * val x.1 0 from rfl, (hz x).mpr hzr]
          simp
      · exact (mem_filter.mp hx).2.symm
    have hcard := card_le_card sub
    rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁, card_product, card_univ,
      (hS S hSf).1, cZ] at hcard
    rw [mem_hammingBall_iff]
    change (univ.filter fun x => w x ≠ word S x).card ≤ _
    change (b + 1) * h + (h - 1) + extra.card ≤ _ at hcard
    let yes := univ.filter fun x => w x = word S x
    have heq : (univ.filter fun x => w x ≠ word S x) = (univ : Finset (I × J)) \ yes := by
      ext x; simp [yes]
    rw [heq, card_sdiff_of_subset (subset_univ _), card_univ]
    apply Nat.sub_le_sub_left
    exact (Nat.add_le_add_left eg _).trans hcard
  have bound := encard_le_Lambda_of_subset_closeCodewordsRel hmemb
  rwa [Set.encard_coe_eq_coe_finsetCard, card_image_of_injOn hinj] at bound

omit [DecidableEq I] [DecidableEq J] in
/-- Transporting an interleaved list along a scaled domain equivalence. -/
private theorem list_le_of_scale {D : I ↪ F} {E : J ↪ F} (e : I ≃ J) (a : Fˣ)
    (he : ∀ i, D i = (a : F) * E (e i)) (k width : ℕ) (δ : ℝ) :
    Lambda (interleavedCodeSet (κ := Fin width) (ReedSolomon.code E k : Set (J → F))) δ ≤
      Lambda (interleavedCodeSet (κ := Fin width) (ReedSolomon.code D k : Set (I → F))) δ := by
  classical
  let move (w : J → Fin width → F) : I → Fin width → F := w ∘ e
  have hinj : Function.Injective move := fun w v h => funext fun j => by
    simpa [move] using congrFun h (e.symm j)
  apply Lambda_le_iff_forall_encard_le.mpr
  intro center
  apply le_trans _ (encard_closeCodewordsRel_le_Lambda _ _ (move center))
  rw [← hinj.injOn.encard_image]
  apply Set.encard_mono
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hwC, hd⟩ := mem_closeCodewordsRel_iff.mp hw
  apply mem_closeCodewordsRel_iff.mpr
  refine ⟨fun j => mem_code_scale e a he (hwC j), ?_⟩
  simpa only [relHammingDist_coe, move, hammingDist_comp_equiv, Fintype.card_congr e] using hd
end Lifting

/-! ## Universal reciprocal-norm identity on `μ₁₂₈` (characteristic-free) -/

section Norms
variable {F : Type} [Field F]

/-- Reciprocal norm factor `(1 - z^j)(1 - z^(128 - j))` on `μ₁₂₈`. -/
private def nrm (z : F) (j : ℕ) : F := (1 - z ^ j) * (1 - z ^ (128 - j))

/-- Odd exponent associated with global leaf `lf : Fin 32`. -/
private def leafExp (lf : Fin 32) : ℕ :=
  let u := 2 * (lf.val / 4) + 1
  match lf.val % 4 with
  | 0 => u
  | 1 => 64 - u
  | 2 => 32 - u
  | _ => 32 + u

private theorem nrm_reflect (z : F) (j : ℕ) (hj : j ≤ 128) :
    nrm z (128 - j) = nrm z j := by
  unfold nrm
  rw [Nat.sub_sub_self hj]
  ring

private theorem nrm_double (z : F) (h64 : z ^ 64 = -1) (j : ℕ) (hj : j ≤ 64) :
    nrm z (2 * j) = nrm z j * nrm z (64 - j) := by
  have h1 : z ^ (128 - j) = -z ^ (64 - j) := by
    rw [show 128 - j = 64 + (64 - j) by omega, pow_add, h64, neg_one_mul]
  have h2 : z ^ (128 - (64 - j)) = -z ^ j := by
    rw [show 128 - (64 - j) = 64 + j by omega, pow_add, h64, neg_one_mul]
  unfold nrm
  rw [show 128 - 2 * j = (64 - j) * 2 by omega, show 2 * j = j * 2 by omega,
    pow_mul, pow_mul, h1, h2]
  ring

private theorem nrm_treeElem (z : F) (h64 : z ^ 64 = -1) (t : Fin 8) (i : Fin 14) :
    nrm z (treeElem t i).val =
      ∏ lf : Fin 32, nrm z (leafExp lf) ^ elemLeafBit (treeElem t i) lf := by
  let u := 2 * t.val + 1
  have hu : u ≤ 15 := by omega
  have hlf (k : Fin 4) : leafExp ⟨4 * t.val + k.val, by omega⟩ =
      match k.val with | 0 => u | 1 => 64 - u | 2 => 32 - u | _ => 32 + u := by
    unfold leafExp
    have hd : (4 * t.val + k.val) / 4 = t.val := by omega
    have hm : (4 * t.val + k.val) % 4 = k.val := by omega
    simp [hd, hm, u]
  have hprod_4 :
      ∏ lf : Fin 32, nrm z (leafExp lf) ^ elemLeafBit (treeElem t i) lf =
        nrm z u ^ (if pairHitsLeaf ⟨i.val / 2, by omega⟩ 0 then 1 else 0) *
        nrm z (64 - u) ^ (if pairHitsLeaf ⟨i.val / 2, by omega⟩ 1 then 1 else 0) *
        nrm z (32 - u) ^ (if pairHitsLeaf ⟨i.val / 2, by omega⟩ 2 then 1 else 0) *
        nrm z (32 + u) ^ (if pairHitsLeaf ⟨i.val / 2, by omega⟩ 3 then 1 else 0) := by
    let S4 : Finset (Fin 32) :=
      {⟨4 * t.val, by omega⟩, ⟨4 * t.val + 1, by omega⟩,
       ⟨4 * t.val + 2, by omega⟩, ⟨4 * t.val + 3, by omega⟩}
    have hrest : ∀ lf ∈ (univ : Finset (Fin 32)), lf ∉ S4 →
        nrm z (leafExp lf) ^ elemLeafBit (treeElem t i) lf = 1 := by
      intro lf _ hnot
      rw [elemLeafBit_treeElem]
      have hne : lf.val / 4 ≠ t.val := by
        intro heq
        apply hnot
        have hm : lf.val % 4 = 0 ∨ lf.val % 4 = 1 ∨ lf.val % 4 = 2 ∨ lf.val % 4 = 3 := by omega
        rcases hm with h0 | h1 | h2 | h3 <;>
          simp only [S4, mem_insert, mem_singleton, Fin.ext_iff] <;> omega
      simp [hne]
    rw [← Finset.prod_subset (subset_univ S4) hrest]
    have h01 : (⟨4 * t.val, by omega⟩ : Fin 32) ∉
        ({⟨4 * t.val + 1, by omega⟩, ⟨4 * t.val + 2, by omega⟩, ⟨4 * t.val + 3, by omega⟩} : Finset (Fin 32)) := by
      simp [Fin.ext_iff]
    have h12 : (⟨4 * t.val + 1, by omega⟩ : Fin 32) ∉
        ({⟨4 * t.val + 2, by omega⟩, ⟨4 * t.val + 3, by omega⟩} : Finset (Fin 32)) := by
      simp [Fin.ext_iff]
    have h23 : (⟨4 * t.val + 2, by omega⟩ : Fin 32) ∉ ({⟨4 * t.val + 3, by omega⟩} : Finset (Fin 32)) := by
      simp [Fin.ext_iff]
    simp only [S4, Finset.prod_insert h01, Finset.prod_insert h12, Finset.prod_insert h23,
      Finset.prod_singleton]
    have hb (k : Fin 4) :
        elemLeafBit (treeElem t i) ⟨4 * t.val + k.val, by omega⟩ =
          if pairHitsLeaf ⟨i.val / 2, by omega⟩ k then 1 else 0 := by
      rw [elemLeafBit_treeElem]
      have hd : (4 * t.val + k.val) / 4 = t.val := by omega
      have hm : (⟨(4 * t.val + k.val) % 4, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
      simp only [hd, hm, true_and]
    have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
    have hl0 := hlf 0; have hl1 := hlf 1; have hl2 := hlf 2; have hl3 := hlf 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      add_zero] at hb0 hb1 hb2 hb3 hl0 hl1 hl2 hl3
    rw [hb0, hb1, hb2, hb3, hl0, hl1, hl2, hl3]
    ring
  rw [hprod_4]
  have hd2 : nrm z (2 * u) = nrm z u * nrm z (64 - u) := nrm_double z h64 u (by omega)
  have hd2r : nrm z (64 - 2 * u) = nrm z (32 - u) * nrm z (32 + u) := by
    rw [show 64 - 2 * u = 2 * (32 - u) by omega, show 32 + u = 64 - (32 - u) by omega]
    exact nrm_double z h64 (32 - u) (by omega)
  have hd4 : nrm z (4 * u) = nrm z u * nrm z (64 - u) * nrm z (32 - u) * nrm z (32 + u) := by
    rw [show 4 * u = 2 * (2 * u) by omega, nrm_double z h64 (2 * u) (by omega), hd2, hd2r]
    ring
  fin_cases i <;> dsimp only
  · -- 0: 4*u
    simpa [treeElem, pairHitsLeaf, u] using hd4
  · -- 1: 128 - 4*u
    rw [show (treeElem t ⟨1, by omega⟩).val = 128 - 4 * u by simp [treeElem, u], nrm_reflect z (4 * u) (by omega)]
    simpa [pairHitsLeaf] using hd4
  · -- 2: 2*u
    simpa [treeElem, pairHitsLeaf, u] using hd2
  · -- 3: 128 - 2*u
    rw [show (treeElem t ⟨3, by omega⟩).val = 128 - 2 * u by simp [treeElem, u], nrm_reflect z (2 * u) (by omega)]
    simpa [pairHitsLeaf] using hd2
  · -- 4: 64 - 2*u
    simpa [treeElem, pairHitsLeaf, u] using hd2r
  · -- 5: 64 + 2*u
    rw [show (treeElem t ⟨5, by omega⟩).val = 128 - (64 - 2 * u) by simp [treeElem, u]; omega,
      nrm_reflect z (64 - 2 * u) (by omega)]
    simpa [pairHitsLeaf] using hd2r
  · -- 6: u
    simp [treeElem, pairHitsLeaf, u]
  · -- 7: 128 - u
    rw [show (treeElem t ⟨7, by omega⟩).val = 128 - u by simp [treeElem, u], nrm_reflect z u (by omega)]
    simp [pairHitsLeaf]
  · -- 8: 64 - u
    simp [treeElem, pairHitsLeaf, u]
  · -- 9: 64 + u
    rw [show (treeElem t ⟨9, by omega⟩).val = 128 - (64 - u) by simp [treeElem, u]; omega,
      nrm_reflect z (64 - u) (by omega)]
    simp [pairHitsLeaf]
  · -- 10: 32 - u
    simp [treeElem, pairHitsLeaf, u]
  · -- 11: 96 + u
    rw [show (treeElem t ⟨11, by omega⟩).val = 128 - (32 - u) by simp [treeElem, u]; omega,
      nrm_reflect z (32 - u) (by omega)]
    simp [pairHitsLeaf]
  · -- 12: 32 + u
    simp [treeElem, pairHitsLeaf, u]
  · -- 13: 96 - u
    rw [show (treeElem t ⟨13, by omega⟩).val = 128 - (32 + u) by simp [treeElem, u]; omega,
      nrm_reflect z (32 + u) (by omega)]
    simp [pairHitsLeaf]

private theorem prod_nrm_eq_leaf_prod (z : F) (h64 : z ^ 64 = -1)
    (S : Finset (Fin 128)) (hS : Disjoint S reserve) :
    ∏ j ∈ S, nrm z j.val = ∏ lf : Fin 32, nrm z (leafExp lf) ^ leafCount S lf := by
  have each (j : Fin 128) (hj : j ∈ S) :
      nrm z j.val = ∏ lf : Fin 32, nrm z (leafExp lf) ^ elemLeafBit j lf := by
    obtain ⟨t, i, rfl⟩ := exists_treeElem_of_not_mem_reserve j (Finset.disjoint_left.mp hS hj)
    exact nrm_treeElem z h64 t i
  rw [Finset.prod_congr rfl each, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro lf _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- At every anchor `a : Fin 16`, two equal-sized sets with the same quotient product
and the same shifted 32-leaf signature have equal squared locator values at `z^(8*a)`
(hence equal up to a sign `±1`). -/
theorem locator_sq_eq_at_anchor (z : F) (hz0 : z ≠ 0) (h64 : z ^ 64 = -1) (a : Fin 16)
    (S T : Finset (Fin 128)) (hS : Disjoint S reserve) (hT : Disjoint T reserve)
    (hcard : S.card = T.card)
    (hsum : (∑ j ∈ S, j.val) % 128 = (∑ j ∈ T, j.val) % 128)
    (hsig : ∀ lf : Fin 32, leafCount (shiftSet a S) lf = leafCount (shiftSet a T) lf) :
    (∏ j ∈ S, (z ^ (anchor a).val - z ^ j.val)) ^ 2 =
      (∏ j ∈ T, (z ^ (anchor a).val - z ^ j.val)) ^ 2 := by
  have h128 : z ^ 128 = 1 := by
    rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul, h64]; ring
  have hpow (n : ℕ) : z ^ n = z ^ (n % 128) := by
    conv_lhs => rw [← Nat.div_add_mod n 128, pow_add, pow_mul, h128, one_pow, one_mul]
  have hinv (j : Fin 128) : (z ^ j.val)⁻¹ = z ^ (128 - j.val) := by
    apply mul_left_cancel₀ (pow_ne_zero j.val hz0)
    rw [mul_inv_cancel₀ (pow_ne_zero j.val hz0), ← pow_add, Nat.add_sub_of_le j.isLt.le, h128]
  have expand (U : Finset (Fin 128)) (hU : Disjoint U reserve) :
      (∏ j ∈ U, (z ^ (anchor a).val - z ^ j.val)) ^ 2 =
        (z ^ (anchor a).val) ^ (2 * U.card) *
        ((-1 : F) ^ U.card * z ^ ((∑ j ∈ shiftSet a U, j.val) % 128) *
          ∏ lf : Fin 32, nrm z (leafExp lf) ^ leafCount (shiftSet a U) lf) := by
    have hfac (j : Fin 128) :
        z ^ (anchor a).val - z ^ j.val = z ^ (anchor a).val * (1 - z ^ (shiftElem a j).val) := by
      rw [mul_sub, mul_one, ← pow_add, hpow ((anchor a).val + (shiftElem a j).val), hpow j.val]
      congr 2
      simp only [anchor, shiftElem]
      have ha := a.isLt; have hj := j.isLt
      omega
    rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_mul_distrib, Finset.prod_const,
      mul_pow, ← pow_mul, mul_comm U.card 2]
    congr 1
    rw [← Finset.prod_image (f := fun k : Fin 128 => 1 - z ^ k.val)
      (fun x _ y _ h => shiftElem_injective a h)]
    change (∏ k ∈ shiftSet a U, (1 - z ^ k.val)) ^ 2 = _
    have hsq (k : Fin 128) : (1 - z ^ k.val) ^ 2 = (-z ^ k.val) * nrm z k.val := by
      unfold nrm
      rw [← hinv k]
      have hne : z ^ k.val ≠ 0 := pow_ne_zero k.val hz0
      field_simp [hne]
      ring
    rw [← Finset.prod_pow, Finset.prod_congr rfl (fun k _ => hsq k), Finset.prod_mul_distrib,
      Finset.prod_neg, Finset.prod_pow_eq_pow_sum, shiftSet_card, hpow,
      prod_nrm_eq_leaf_prod z h64 _ ((shiftSet_disjoint_reserve a U).mpr hU)]
  have hshift_sum (U : Finset (Fin 128)) :
      (∑ j ∈ shiftSet a U, j.val) % 128 = ((∑ j ∈ U, j.val) % 128 + U.card * (128 - 8 * a.val)) % 128 := by
    rw [shiftSet, Finset.sum_image (fun x _ y _ h => shiftElem_injective a h),
      Finset.sum_nat_mod, Nat.add_mod, Nat.mod_mod]
    have hstep (j : Fin 128) : (shiftElem a j).val % 128 = (j.val + (128 - 8 * a.val)) % 128 := by
      simp only [shiftElem, Nat.mod_mod]
      have ha := a.isLt; have hj := j.isLt
      omega
    rw [Finset.sum_congr rfl (fun j _ => hstep j), ← Finset.sum_nat_mod,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.add_mod]
  rw [expand S hS, expand T hT, hcard, hshift_sum S, hshift_sum T, hcard, hsum]
  congr 2
  exact Finset.prod_congr rfl fun lf _ => by rw [hsig lf]
end Norms

/-! ## The 16-anchor signature pool (`W₃₂`, `W₃₀`, `W₃₄`) and exact overlap accounting -/

/-- The 80 candidate signature classes across all 16 anchors:
- `w32 a` (`a : Fin 16`): `8 × (1,1,1,1)` at anchor `a`
- `w30 k idx` (`k : Fin 8, idx : Fin 4`): the 4 `W₃₀` signatures in `anchorBlock (2k)` at even anchor `2k`
- `w34 k idx` (`k : Fin 8, idx : Fin 4`): the 4 `W₃₄` signatures in `anchorBlock (2k+1)` at odd anchor `2k+1` -/
inductive SlotId where
  | w32 (a : Fin 16)
  | w30 (k : Fin 8) (idx : Fin 4)
  | w34 (k : Fin 8) (idx : Fin 4)
deriving DecidableEq

private def slotEquiv : SlotId ≃ Fin 16 ⊕ (Fin 8 × Fin 4) ⊕ (Fin 8 × Fin 4) where
  toFun
    | .w32 a => Sum.inl a
    | .w30 k idx => Sum.inr (Sum.inl (k, idx))
    | .w34 k idx => Sum.inr (Sum.inr (k, idx))
  invFun
    | Sum.inl a => .w32 a
    | Sum.inr (Sum.inl (k, idx)) => .w30 k idx
    | Sum.inr (Sum.inr (k, idx)) => .w34 k idx
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with a | ⟨k, idx⟩ | ⟨k, idx⟩ <;> rfl

instance : Fintype SlotId := Fintype.ofEquiv _ slotEquiv.symm

/-- Anchor served by a `SlotId`. -/
def slotAnchor : SlotId → Fin 16
  | .w32 a => a
  | .w30 k _ => ⟨2 * k.val, by omega⟩
  | .w34 k _ => ⟨2 * k.val + 1, by omega⟩

/-- Local-mask lists specifying the exact signature of a `SlotId` (after shifting to its anchor). -/
def slotLists : SlotId → Fin 8 → List LocalMask
  | .w32 _ => fun _ => list1111
  | .w30 k idx =>
    let (t1, t2) := blockTrees (anchorBlock ⟨2 * k.val, by omega⟩)
    let ta := if idx.val < 2 then t1 else t2
    let alt := if idx.val % 2 = 0 then list0011 else list1100
    singlePerturbed ta alt
  | .w34 k idx =>
    let (t1, t2) := blockTrees (anchorBlock ⟨2 * k.val + 1, by omega⟩)
    let ta := if idx.val < 2 then t1 else t2
    let alt := if idx.val % 2 = 0 then list1122 else list2211
    singlePerturbed ta alt

/-- Exact 32-leaf target vector of a `SlotId` (after shifting to its anchor). -/
def slotSig (s : SlotId) (lf : Fin 32) : ℕ :=
  let t : Fin 8 := ⟨lf.val / 4, by omega⟩
  let r := lf.val % 4
  match s with
  | .w32 _ => 1
  | .w30 k idx =>
    let (t1, t2) := blockTrees (anchorBlock ⟨2 * k.val, by omega⟩)
    let ta := if idx.val < 2 then t1 else t2
    if t = ta then
      if idx.val % 2 = 0 then (if r < 2 then 0 else 1) else (if r < 2 then 1 else 0)
    else 1
  | .w34 k idx =>
    let (t1, t2) := blockTrees (anchorBlock ⟨2 * k.val + 1, by omega⟩)
    let ta := if idx.val < 2 then t1 else t2
    if t = ta then
      if idx.val % 2 = 0 then (if r < 2 then 1 else 2) else (if r < 2 then 2 else 1)
    else 1

/-- Exact set of degree-17 subsets `S ⊆ Fin 128 \ reserve` matching `s : SlotId`. -/
def slotSet (s : SlotId) : Finset (Finset (Fin 128)) :=
  (Fintype.piFinset fun t : Fin 8 => (slotLists s t).toFinset).filter
      (fun x => ∑ t : Fin 8, localDeg (x t) = 17)
    |>.image fun x => shiftSet (-slotAnchor s) (toFinset x)

private theorem mem_slotSet_iff (s : SlotId) (S : Finset (Fin 128)) :
    S ∈ slotSet s ↔
      S.card = 17 ∧ Disjoint S reserve ∧ ∀ lf : Fin 32, leafCount (shiftSet (slotAnchor s) S) lf = slotSig s lf := by
  have hlist_iff (t : Fin 8) (m : LocalMask) :
      m ∈ slotLists s t ↔ ∀ k : Fin 4, localLeaf m k = slotSig s ⟨4 * t.val + k.val, by omega⟩ := by
    have hdiv (k : Fin 4) : (4 * t.val + k.val) / 4 = t.val := by omega
    have hmod (k : Fin 4) : (4 * t.val + k.val) % 4 = k.val := by omega
    cases s with
    | w32 a =>
      simp only [slotLists, list1111, mem_genMasks, slotSig]
      constructor
      · intro h k; fin_cases k <;> simp_all
      · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    | w30 k idx =>
      let ta : Fin 8 := if idx.val < 2 then (blockTrees (anchorBlock ⟨2 * k.val, by omega⟩)).1
        else (blockTrees (anchorBlock ⟨2 * k.val, by omega⟩)).2
      have hfin (j : Fin 4) : (⟨(4 * t.val + j.val) / 4, by omega⟩ : Fin 8) = t := Fin.ext (hdiv j)
      have hsig_eq (j : Fin 4) : slotSig (.w30 k idx) ⟨4 * t.val + j.val, by omega⟩ =
          if t = ta then
            if idx.val % 2 = 0 then (if j.val < 2 then 0 else 1) else (if j.val < 2 then 1 else 0)
          else 1 := by
        simp only [slotSig, hfin, hmod, ta]
      have hlist_eq : slotLists (.w30 k idx) t =
          if t = ta then (if idx.val % 2 = 0 then list0011 else list1100) else list1111 := by
        simp only [slotLists, singlePerturbed, ta]
      rw [hlist_eq]
      simp_rw [hsig_eq]
      by_cases ht : t = ta
      · simp only [eq_true ht, ↓reduceIte]
        by_cases hmod2 : idx.val % 2 = 0
        · simp only [eq_true hmod2, ↓reduceIte, list0011, mem_genMasks]
          exact ⟨fun h j => by fin_cases j <;> simp [h], fun h => ⟨h 0, h 1, h 2, h 3⟩⟩
        · simp only [eq_false hmod2, ↓reduceIte, list1100, mem_genMasks]
          exact ⟨fun h j => by fin_cases j <;> simp [h], fun h => ⟨h 0, h 1, h 2, h 3⟩⟩
      · simp only [eq_false ht, ↓reduceIte, list1111, mem_genMasks]
        exact ⟨fun h j => by fin_cases j <;> simp [h], fun h => ⟨h 0, h 1, h 2, h 3⟩⟩
    | w34 k idx =>
      let ta : Fin 8 := if idx.val < 2 then (blockTrees (anchorBlock ⟨2 * k.val + 1, by omega⟩)).1
        else (blockTrees (anchorBlock ⟨2 * k.val + 1, by omega⟩)).2
      have hfin (j : Fin 4) : (⟨(4 * t.val + j.val) / 4, by omega⟩ : Fin 8) = t := Fin.ext (hdiv j)
      have hsig_eq (j : Fin 4) : slotSig (.w34 k idx) ⟨4 * t.val + j.val, by omega⟩ =
          if t = ta then
            if idx.val % 2 = 0 then (if j.val < 2 then 1 else 2) else (if j.val < 2 then 2 else 1)
          else 1 := by
        simp only [slotSig, hfin, hmod, ta]
      have hlist_eq : slotLists (.w34 k idx) t =
          if t = ta then (if idx.val % 2 = 0 then list1122 else list2211) else list1111 := by
        simp only [slotLists, singlePerturbed, ta]
      rw [hlist_eq]
      simp_rw [hsig_eq]
      by_cases ht : t = ta
      · simp only [eq_true ht, ↓reduceIte]
        by_cases hmod2 : idx.val % 2 = 0
        · simp only [eq_true hmod2, ↓reduceIte, list1122, mem_genMasks]
          exact ⟨fun h j => by fin_cases j <;> simp [h], fun h => ⟨h 0, h 1, h 2, h 3⟩⟩
        · simp only [eq_false hmod2, ↓reduceIte, list2211, mem_genMasks]
          exact ⟨fun h j => by fin_cases j <;> simp [h], fun h => ⟨h 0, h 1, h 2, h 3⟩⟩
      · simp only [eq_false ht, ↓reduceIte, list1111, mem_genMasks]
        exact ⟨fun h j => by fin_cases j <;> simp [h], fun h => ⟨h 0, h 1, h 2, h 3⟩⟩
  constructor
  · intro hS
    simp only [slotSet, mem_image, mem_filter, Fintype.mem_piFinset, List.mem_toFinset] at hS
    obtain ⟨x, ⟨hxL, hxdeg⟩, rfl⟩ := hS
    refine ⟨by rw [shiftSet_card, toFinset_card, hxdeg],
      (shiftSet_disjoint_reserve _ _).mpr (toFinset_disjoint_reserve x), fun lf => ?_⟩
    rw [shiftSet_comp, neg_add_cancel, shiftSet_zero]
    let t0 : Fin 8 := ⟨lf.val / 4, by omega⟩
    let k0 : Fin 4 := ⟨lf.val % 4, by omega⟩
    have hlf : lf = ⟨4 * t0.val + k0.val, by omega⟩ := Fin.ext (by dsimp only [t0, k0]; omega)
    rw [hlf, leafCount_toFinset]
    exact (hlist_iff t0 (x t0)).mp (hxL t0) k0
  · rintro ⟨hcard, hdisj, hsig⟩
    let S' := shiftSet (slotAnchor s) S
    have hdisj' : Disjoint S' reserve := (shiftSet_disjoint_reserve _ _).mpr hdisj
    let x := ofFinset S'
    have hx : toFinset x = S' := toFinset_ofFinset S' hdisj'
    simp only [slotSet, mem_image, mem_filter, Fintype.mem_piFinset, List.mem_toFinset]
    refine ⟨x, ⟨fun t => ?_, ?_⟩, ?_⟩
    · rw [hlist_iff]
      intro k
      rw [← leafCount_toFinset, hx]
      exact hsig ⟨4 * t.val + k.val, by omega⟩
    · rw [← toFinset_card, hx, shiftSet_card, hcard]
    · rw [hx, shiftSet_comp, add_neg_cancel, shiftSet_zero]

/-- Exact cardinality of each `slotSet s`. -/
theorem card_slotSet (s : SlotId) :
    (slotSet s).card = match s with
      | .w32 _ => 2967470080
      | .w30 _ _ => 1794637824
      | .w34 _ _ => 1761255424 := by
  have hinj : Function.Injective (fun x : GlobalMask => shiftSet (-slotAnchor s) (toFinset x)) := by
    intro x y h
    apply toFinset_injective
    have := congrArg (shiftSet (slotAnchor s)) h
    simpa only [shiftSet_comp, neg_add_cancel, shiftSet_zero] using this
  unfold slotSet
  rw [Finset.card_image_of_injective _ hinj]
  have hnd : ∀ t, (slotLists s t).Nodup := by
    intro t
    cases s with
    | w32 a => exact nodup_lists.1
    | w30 k idx =>
      simp only [slotLists, singlePerturbed]
      split_ifs <;> first | exact nodup_lists.1 | exact nodup_lists.2.1 | exact nodup_lists.2.2.1
    | w34 k idx =>
      simp only [slotLists, singlePerturbed]
      split_ifs <;> first | exact nodup_lists.1 | exact nodup_lists.2.2.2.1 | exact nodup_lists.2.2.2.2.1
  have hprod_len (ta : Fin 8) (alt : List LocalMask) (halt : alt.length ≤ 72) :
      (∏ t : Fin 8, (singlePerturbed ta alt t).length) < radix := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ ta)]
    have h1 : (singlePerturbed ta alt ta).length ≤ 72 := by simpa [singlePerturbed] using halt
    have h2 : ∏ t ∈ univ.erase ta, (singlePerturbed ta alt t).length = 38 ^ 7 := by
      have hc : ∀ t ∈ univ.erase ta, (singlePerturbed ta alt t).length = 38 := by
        intro t ht; simp [singlePerturbed, (mem_erase.mp ht).1, len_lists.1]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, card_erase_of_mem (mem_univ ta), card_univ,
        Fintype.card_fin]
    rw [h2]
    exact (Nat.mul_le_mul_right (38 ^ 7) h1).trans_lt (by decide : 72 * 38 ^ 7 < radix)
  have hcard : (∏ t : Fin 8, (slotLists s t).length) < radix := by
    cases s with
    | w32 a =>
      have hc : ∀ t : Fin 8, (slotLists (.w32 a) t).length = 38 := fun _ => by simp [slotLists, len_lists.1]
      rw [Finset.prod_congr rfl fun t _ => hc t, Finset.prod_const, card_univ, Fintype.card_fin]
      decide
    | w30 k idx =>
      simp only [slotLists]
      apply hprod_len
      split_ifs <;> simp [len_lists.2.1, len_lists.2.2.1]
    | w34 k idx =>
      simp only [slotLists]
      apply hprod_len
      split_ifs <;> simp [len_lists.2.2.2.1, len_lists.2.2.2.2]
  rw [card_piFinset_deg (slotLists s) hnd hcard 17]
  have hprod_pert (ta : Fin 8) (alt : List LocalMask) :
      (∏ t : Fin 8, listPoly (singlePerturbed ta alt t)) =
        listPoly list1111 ^ 7 * listPoly alt := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ ta)]
    have h1 : listPoly (singlePerturbed ta alt ta) = listPoly alt := by simp [singlePerturbed]
    have h2 : ∏ t ∈ univ.erase ta, listPoly (singlePerturbed ta alt t) = listPoly list1111 ^ 7 := by
      have hc : ∀ t ∈ univ.erase ta, listPoly (singlePerturbed ta alt t) = listPoly list1111 := by
        intro t ht; simp [singlePerturbed, (mem_erase.mp ht).1]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, card_erase_of_mem (mem_univ ta), card_univ,
        Fintype.card_fin]
    rw [h1, h2, mul_comm]
  cases s with
  | w32 a =>
    simpa [slotLists] using exact_singleton_polys.1
  | w30 k idx =>
    simp only [slotLists]
    rw [hprod_pert]
    split_ifs
    · exact exact_singleton_polys.2.1
    · exact exact_singleton_polys.2.2.1
  | w34 k idx =>
    simp only [slotLists]
    rw [hprod_pert]
    split_ifs
    · exact exact_singleton_polys.2.2.2.1
    · exact exact_singleton_polys.2.2.2.2

attribute [irreducible] slotSet

/-- Total leaf weight of a `SlotId` (`32`, `30`, or `34`). -/
def slotWeight : SlotId → ℕ
  | .w32 _ => 32
  | .w30 _ _ => 30
  | .w34 _ _ => 34

private theorem slotSig_sum (s : SlotId) : ∑ lf : Fin 32, slotSig s lf = slotWeight s := by
  revert s; decide +kernel

private theorem slotSig_blockWeight_w30 (k : Fin 8) (idx : Fin 4) (b : Fin 4) :
    (∑ lf : Fin 32, if blockOfTree ⟨lf.val / 4, by omega⟩ = b then slotSig (.w30 k idx) lf else 0) =
      if b = anchorBlock ⟨2 * k.val, by omega⟩ then 6 else 8 := by
  revert k idx b; decide +kernel

private theorem slotSig_halfWeight_w30 (k : Fin 8) (idx : Fin 4) (h : Fin 2) :
    (∑ lf : Fin 32, if halfOfTree ⟨lf.val / 4, by omega⟩ = h then slotSig (.w30 k idx) lf else 0) =
      if h = halfOfTree (blockTrees (anchorBlock ⟨2 * k.val, by omega⟩)).1 then 14 else 16 := by
  revert k idx h; decide +kernel

private theorem slotSig_blockWeight_w34 (k : Fin 8) (idx : Fin 4) (b : Fin 4) :
    (∑ lf : Fin 32, if blockOfTree ⟨lf.val / 4, by omega⟩ = b then slotSig (.w34 k idx) lf else 0) =
      if b = anchorBlock ⟨2 * k.val + 1, by omega⟩ then 10 else 8 := by
  revert k idx b; decide +kernel

private theorem slotSig_halfWeight_w34 (k : Fin 8) (idx : Fin 4) (h : Fin 2) :
    (∑ lf : Fin 32, if halfOfTree ⟨lf.val / 4, by omega⟩ = h then slotSig (.w34 k idx) lf else 0) =
      if h = halfOfTree (blockTrees (anchorBlock ⟨2 * k.val + 1, by omega⟩)).1 then 18 else 16 := by
  revert k idx h; decide +kernel

private theorem shift_coset_ne_w30 :
    (∀ x y : Fin 8, (⟨2 * y.val, by omega⟩ : Fin 16) - ⟨2 * x.val, by omega⟩ = 4 →
      halfOfTree (blockTrees (anchorBlock ⟨2 * x.val, by omega⟩)).1 ≠
      halfOfTree (blockTrees (anchorBlock ⟨2 * y.val, by omega⟩)).1) ∧
    (∀ x y : Fin 8, (⟨2 * y.val, by omega⟩ : Fin 16) - ⟨2 * x.val, by omega⟩ = 8 →
      anchorBlock ⟨2 * x.val, by omega⟩ ≠ anchorBlock ⟨2 * y.val, by omega⟩) ∧
    (∀ x y : Fin 8, (⟨2 * y.val, by omega⟩ : Fin 16) - ⟨2 * x.val, by omega⟩ = 12 →
      halfOfTree (blockTrees (anchorBlock ⟨2 * x.val, by omega⟩)).1 ≠
      halfOfTree (blockTrees (anchorBlock ⟨2 * y.val, by omega⟩)).1) := by
  decide +kernel

private theorem shift_coset_ne_w34 :
    (∀ x y : Fin 8, (⟨2 * y.val + 1, by omega⟩ : Fin 16) - ⟨2 * x.val + 1, by omega⟩ = 4 →
      halfOfTree (blockTrees (anchorBlock ⟨2 * x.val + 1, by omega⟩)).1 ≠
      halfOfTree (blockTrees (anchorBlock ⟨2 * y.val + 1, by omega⟩)).1) ∧
    (∀ x y : Fin 8, (⟨2 * y.val + 1, by omega⟩ : Fin 16) - ⟨2 * x.val + 1, by omega⟩ = 8 →
      anchorBlock ⟨2 * x.val + 1, by omega⟩ ≠ anchorBlock ⟨2 * y.val + 1, by omega⟩) ∧
    (∀ x y : Fin 8, (⟨2 * y.val + 1, by omega⟩ : Fin 16) - ⟨2 * x.val + 1, by omega⟩ = 12 →
      halfOfTree (blockTrees (anchorBlock ⟨2 * x.val + 1, by omega⟩)).1 ≠
      halfOfTree (blockTrees (anchorBlock ⟨2 * y.val + 1, by omega⟩)).1) := by
  decide +kernel

private theorem slotSig_w30_outside (x : Fin 8) (i : Fin 4) (l : Fin 32)
    (hl : l ∈ leavesOutsideBlock (anchorBlock ⟨2 * x.val, by omega⟩)) :
    slotSig (.w30 x i) l = 1 := by
  revert x i l hl; decide +kernel

private theorem slotSig_w34_outside (x : Fin 8) (i : Fin 4) (l : Fin 32)
    (hl : l ∈ leavesOutsideBlock (anchorBlock ⟨2 * x.val + 1, by omega⟩)) :
    slotSig (.w34 x i) l = 1 := by
  revert x i l hl; decide +kernel

/-- Total leaf weight of any subset in `slotSet s` (`32`, `30`, or `34`, all even!). -/
private theorem totalWeight_of_mem_slotSet (s : SlotId) (S : Finset (Fin 128)) (hS : S ∈ slotSet s) :
    totalWeight S = slotWeight s := by
  obtain ⟨_, hdisj, hsig⟩ := (mem_slotSet_iff s S).mp hS
  rw [← totalWeight_shift (slotAnchor s) S hdisj]
  unfold totalWeight
  rw [Finset.sum_congr rfl fun lf _ => hsig lf]
  exact slotSig_sum s

theorem even_sum_of_mem_slotSet (s : SlotId) (S : Finset (Fin 128)) (hS : S ∈ slotSet s) :
    (∑ j ∈ S, j.val) % 2 = 0 := by
  have hdisj := ((mem_slotSet_iff s S).mp hS).2.1
  have hw := totalWeight_of_mem_slotSet s S hS
  apply even_sum_of_even_totalWeight S hdisj
  cases s <;> simp [slotWeight] at hw <;> simp [hw]

/-- Distinct `SlotId`s at the same anchor have distinct signatures, hence disjoint `slotSet`s. -/
private theorem disjoint_same_anchor {s₁ s₂ : SlotId} (hne : s₁ ≠ s₂)
    (ha : slotAnchor s₁ = slotAnchor s₂) : Disjoint (slotSet s₁) (slotSet s₂) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  have hsig1 := ((mem_slotSet_iff s₁ S).mp h1).2.2
  have hsig2 := ((mem_slotSet_iff s₂ S).mp h2).2.2
  rw [← ha] at hsig2
  have hsame : ∀ lf : Fin 32, slotSig s₁ lf = slotSig s₂ lf := fun lf => (hsig1 lf).symm.trans (hsig2 lf)
  have hcontra : ∀ x y : SlotId, x ≠ y → slotAnchor x = slotAnchor y →
      ∃ lf : Fin 32, slotSig x lf ≠ slotSig y lf := by decide +kernel
  obtain ⟨lf, hne_lf⟩ := hcontra s₁ s₂ hne ha
  exact hne_lf (hsame lf)

/-- Cross-family pairs (`w32` vs `w30`/`w34`, `w30` vs `w34`) are disjoint by `totalWeight`. -/
private theorem disjoint_diff_weight {s₁ s₂ : SlotId}
    (hw : slotWeight s₁ ≠ slotWeight s₂) :
    Disjoint (slotSet s₁) (slotSet s₂) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  exact hw ((totalWeight_of_mem_slotSet s₁ S h1).symm.trans (totalWeight_of_mem_slotSet s₂ S h2))

/-- Inside any `μ₄`-coset of anchors (`a₂ - a₁ ∈ {4, 8, 12}`), `w30` and `w34` slots are
provably disjoint by `blockWeight_shift8` and `halfWeight_shift{4,12}`. -/
private theorem blockWeight_slotSet_w30 (k : Fin 8) (idx : Fin 4) (b : Fin 4)
    (S : Finset (Fin 128)) (hS : S ∈ slotSet (.w30 k idx)) :
    blockWeight b (shiftSet ⟨2 * k.val, by omega⟩ S) =
      if b = anchorBlock ⟨2 * k.val, by omega⟩ then 6 else 8 := by
  have hsig := ((mem_slotSet_iff (.w30 k idx) S).mp hS).2.2
  have heq : blockWeight b (shiftSet ⟨2 * k.val, by omega⟩ S) =
      ∑ lf : Fin 32, if blockOfTree ⟨lf.val / 4, by omega⟩ = b then slotSig (.w30 k idx) lf else 0 :=
    Finset.sum_congr rfl fun lf _ => by
      by_cases hb : blockOfTree ⟨lf.val / 4, by omega⟩ = b
      · simp only [hb, ↓reduceIte]; exact hsig lf
      · simp only [hb, ↓reduceIte]
  rw [heq]
  exact slotSig_blockWeight_w30 k idx b

private theorem halfWeight_slotSet_w30 (k : Fin 8) (idx : Fin 4) (h : Fin 2)
    (S : Finset (Fin 128)) (hS : S ∈ slotSet (.w30 k idx)) :
    halfWeight h (shiftSet ⟨2 * k.val, by omega⟩ S) =
      if h = halfOfTree (blockTrees (anchorBlock ⟨2 * k.val, by omega⟩)).1 then 14 else 16 := by
  have hsig := ((mem_slotSet_iff (.w30 k idx) S).mp hS).2.2
  have heq : halfWeight h (shiftSet ⟨2 * k.val, by omega⟩ S) =
      ∑ lf : Fin 32, if halfOfTree ⟨lf.val / 4, by omega⟩ = h then slotSig (.w30 k idx) lf else 0 :=
    Finset.sum_congr rfl fun lf _ => by
      by_cases hh : halfOfTree ⟨lf.val / 4, by omega⟩ = h
      · simp only [hh, ↓reduceIte]; exact hsig lf
      · simp only [hh, ↓reduceIte]
  rw [heq]
  exact slotSig_halfWeight_w30 k idx h

private theorem blockWeight_slotSet_w34 (k : Fin 8) (idx : Fin 4) (b : Fin 4)
    (S : Finset (Fin 128)) (hS : S ∈ slotSet (.w34 k idx)) :
    blockWeight b (shiftSet ⟨2 * k.val + 1, by omega⟩ S) =
      if b = anchorBlock ⟨2 * k.val + 1, by omega⟩ then 10 else 8 := by
  have hsig := ((mem_slotSet_iff (.w34 k idx) S).mp hS).2.2
  have heq : blockWeight b (shiftSet ⟨2 * k.val + 1, by omega⟩ S) =
      ∑ lf : Fin 32, if blockOfTree ⟨lf.val / 4, by omega⟩ = b then slotSig (.w34 k idx) lf else 0 :=
    Finset.sum_congr rfl fun lf _ => by
      by_cases hb : blockOfTree ⟨lf.val / 4, by omega⟩ = b
      · simp only [hb, ↓reduceIte]; exact hsig lf
      · simp only [hb, ↓reduceIte]
  rw [heq]
  exact slotSig_blockWeight_w34 k idx b

private theorem halfWeight_slotSet_w34 (k : Fin 8) (idx : Fin 4) (h : Fin 2)
    (S : Finset (Fin 128)) (hS : S ∈ slotSet (.w34 k idx)) :
    halfWeight h (shiftSet ⟨2 * k.val + 1, by omega⟩ S) =
      if h = halfOfTree (blockTrees (anchorBlock ⟨2 * k.val + 1, by omega⟩)).1 then 18 else 16 := by
  have hsig := ((mem_slotSet_iff (.w34 k idx) S).mp hS).2.2
  have heq : halfWeight h (shiftSet ⟨2 * k.val + 1, by omega⟩ S) =
      ∑ lf : Fin 32, if halfOfTree ⟨lf.val / 4, by omega⟩ = h then slotSig (.w34 k idx) lf else 0 :=
    Finset.sum_congr rfl fun lf _ => by
      by_cases hh : halfOfTree ⟨lf.val / 4, by omega⟩ = h
      · simp only [hh, ↓reduceIte]; exact hsig lf
      · simp only [hh, ↓reduceIte]
  rw [heq]
  exact slotSig_halfWeight_w34 k idx h

private theorem disjoint_w30_same_coset (k₁ k₂ : Fin 8) (idx₁ idx₂ : Fin 4)
    (hne : k₁ ≠ k₂) (hcoset : k₁.val % 2 = k₂.val % 2) :
    Disjoint (slotSet (.w30 k₁ idx₁)) (slotSet (.w30 k₂ idx₂)) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  let a1 : Fin 16 := ⟨2 * k₁.val, by omega⟩
  let a2 : Fin 16 := ⟨2 * k₂.val, by omega⟩
  have hd : a2 - a1 = 4 ∨ a2 - a1 = 8 ∨ a2 - a1 = 12 := by
    have : (a2 - a1).val = 4 ∨ (a2 - a1).val = 8 ∨ (a2 - a1).val = 12 := by
      simp only [Fin.val_sub, a1, a2]; omega
    rcases this with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  have hshift : shiftSet a2 S = shiftSet (a2 - a1) (shiftSet a1 S) := by
    rw [shiftSet_comp, add_sub_cancel]
  rcases hd with h4 | h8 | h12
  · have hdiff := shift_coset_ne_w30.1 k₁ k₂ h4
    have e1 := halfWeight_slotSet_w30 k₁ idx₁ (halfOfTree (blockTrees (anchorBlock a1)).1) S h1
    have e2 := halfWeight_slotSet_w30 k₂ idx₂ (halfOfTree (blockTrees (anchorBlock a1)).1) S h2
    rw [hshift, h4, halfWeight_shift4] at e2
    dsimp only [a1] at e1 e2
    simp only [ite_true, eq_false hdiff, ite_false] at e1 e2
    omega
  · have hdiff := shift_coset_ne_w30.2.1 k₁ k₂ h8
    have e1 := blockWeight_slotSet_w30 k₁ idx₁ (anchorBlock a1) S h1
    have e2 := blockWeight_slotSet_w30 k₂ idx₂ (anchorBlock a1) S h2
    rw [hshift, h8, blockWeight_shift8] at e2
    dsimp only [a1] at e1 e2
    simp only [ite_true, eq_false hdiff, ite_false] at e1 e2
    omega
  · have hdiff := shift_coset_ne_w30.2.2 k₁ k₂ h12
    have e1 := halfWeight_slotSet_w30 k₁ idx₁ (halfOfTree (blockTrees (anchorBlock a1)).1) S h1
    have e2 := halfWeight_slotSet_w30 k₂ idx₂ (halfOfTree (blockTrees (anchorBlock a1)).1) S h2
    rw [hshift, h12, halfWeight_shift12] at e2
    dsimp only [a1] at e1 e2
    simp only [ite_true, eq_false hdiff, ite_false] at e1 e2
    omega

private theorem disjoint_w34_same_coset (k₁ k₂ : Fin 8) (idx₁ idx₂ : Fin 4)
    (hne : k₁ ≠ k₂) (hcoset : k₁.val % 2 = k₂.val % 2) :
    Disjoint (slotSet (.w34 k₁ idx₁)) (slotSet (.w34 k₂ idx₂)) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  let a1 : Fin 16 := ⟨2 * k₁.val + 1, by omega⟩
  let a2 : Fin 16 := ⟨2 * k₂.val + 1, by omega⟩
  have hd : a2 - a1 = 4 ∨ a2 - a1 = 8 ∨ a2 - a1 = 12 := by
    have : (a2 - a1).val = 4 ∨ (a2 - a1).val = 8 ∨ (a2 - a1).val = 12 := by
      simp only [Fin.val_sub, a1, a2]; omega
    rcases this with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  have hshift : shiftSet a2 S = shiftSet (a2 - a1) (shiftSet a1 S) := by
    rw [shiftSet_comp, add_sub_cancel]
  rcases hd with h4 | h8 | h12
  · have hdiff := shift_coset_ne_w34.1 k₁ k₂ h4
    have e1 := halfWeight_slotSet_w34 k₁ idx₁ (halfOfTree (blockTrees (anchorBlock a1)).1) S h1
    have e2 := halfWeight_slotSet_w34 k₂ idx₂ (halfOfTree (blockTrees (anchorBlock a1)).1) S h2
    rw [hshift, h4, halfWeight_shift4] at e2
    dsimp only [a1] at e1 e2
    simp only [ite_true, eq_false hdiff, ite_false] at e1 e2
    omega
  · have hdiff := shift_coset_ne_w34.2.1 k₁ k₂ h8
    have e1 := blockWeight_slotSet_w34 k₁ idx₁ (anchorBlock a1) S h1
    have e2 := blockWeight_slotSet_w34 k₂ idx₂ (anchorBlock a1) S h2
    rw [hshift, h8, blockWeight_shift8] at e2
    dsimp only [a1] at e1 e2
    simp only [ite_true, eq_false hdiff, ite_false] at e1 e2
    omega
  · have hdiff := shift_coset_ne_w34.2.2 k₁ k₂ h12
    have e1 := halfWeight_slotSet_w34 k₁ idx₁ (halfOfTree (blockTrees (anchorBlock a1)).1) S h1
    have e2 := halfWeight_slotSet_w34 k₂ idx₂ (halfOfTree (blockTrees (anchorBlock a1)).1) S h2
    rw [hshift, h12, halfWeight_shift12] at e2
    dsimp only [a1] at e1 e2
    simp only [ite_true, eq_false hdiff, ite_false] at e1 e2
    omega

/-- Bound on pairwise `W₃₂` intersection via `mitmOverlapBound`. -/
private theorem card_inter_w32_le (a₁ a₂ : Fin 16) :
    (slotSet (.w32 a₁) ∩ slotSet (.w32 a₂)).card ≤
      mitmOverlapBound (a₂ - a₁) leaves8 (fun _ => list1111) := by
  let Iset := slotSet (.w32 a₁) ∩ slotSet (.w32 a₂)
  let f (S : Finset (Fin 128)) : GlobalMask := ofFinset (shiftSet a₁ S)
  let target := (Fintype.piFinset fun _ : Fin 8 => list1111.toFinset).filter fun x =>
    (∑ t : Fin 8, localDeg (x t) = 17) ∧
    ∀ lf ∈ leaves8, leafCount (shiftSet (a₂ - a₁) (toFinset x)) lf = 1
  have hinj : Set.InjOn f (Iset : Set (Finset (Fin 128))) := by
    intro S₁ h1 S₂ h2 heq
    rw [Finset.mem_coe, Finset.mem_inter] at h1 h2
    have hd1 := ((mem_slotSet_iff (.w32 a₁) S₁).mp h1.1).2.1
    have hd2 := ((mem_slotSet_iff (.w32 a₁) S₂).mp h2.1).2.1
    have hs := congrArg toFinset heq
    rw [toFinset_ofFinset _ ((shiftSet_disjoint_reserve _ _).mpr hd1),
      toFinset_ofFinset _ ((shiftSet_disjoint_reserve _ _).mpr hd2)] at hs
    have := congrArg (shiftSet (-a₁)) hs
    simpa only [shiftSet_comp, add_neg_cancel, shiftSet_zero] using this
  have hsub : Iset.image f ⊆ target := by
    intro x hx
    simp only [target, mem_filter, Fintype.mem_piFinset, List.mem_toFinset]
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_inter.mp hS
    obtain ⟨hc1, hd1, hsig1⟩ := (mem_slotSet_iff (.w32 a₁) S).mp h1
    obtain ⟨_, _, hsig2⟩ := (mem_slotSet_iff (.w32 a₂) S).mp h2
    have hto : toFinset (f S) = shiftSet a₁ S :=
      toFinset_ofFinset _ ((shiftSet_disjoint_reserve _ _).mpr hd1)
    refine ⟨fun t => ?_, ?_, fun lf _ => ?_⟩
    · rw [list1111, mem_genMasks]
      have hk (k : Fin 4) : localLeaf (f S t) k = 1 := by
        rw [← leafCount_toFinset, hto]
        exact hsig1 ⟨4 * t.val + k.val, by omega⟩
      exact ⟨hk 0, hk 1, hk 2, hk 3⟩
    · rw [← toFinset_card, hto, shiftSet_card, hc1]
    · rw [hto, shiftSet_comp, add_sub_cancel]
      exact hsig2 lf
  have hcard1111 : (∏ _ : Fin 8, list1111.length) < radix := by
    simp only [len_lists.1, Finset.prod_const, card_univ, Fintype.card_fin]; decide
  change Iset.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans
    (card_le_mitmOverlapBound (a₂ - a₁) leaves8 _ (fun _ => nodup_lists.1) hcard1111)

/-- Bound on cross-coset `W₃₀` block-pair intersection (all 4 × 4 = 16 pairs at once!). -/
private theorem sum_inter_w30_block_le (k₁ k₂ : Fin 8) :
    ∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4, (slotSet (.w30 k₁ idx₁) ∩ slotSet (.w30 k₂ idx₂)).card ≤
      let a1 : Fin 16 := ⟨2 * k₁.val, by omega⟩
      let a2 : Fin 16 := ⟨2 * k₂.val, by omega⟩
      let (t1, t2) := blockTrees (anchorBlock a1)
      let lvs := leavesOutsideBlock (anchorBlock a2)
      mitmOverlapBound (a2 - a1) lvs (singlePerturbed t1 list0011Both) +
      mitmOverlapBound (a2 - a1) lvs (singlePerturbed t2 list0011Both) := by
  dsimp only
  let a1 : Fin 16 := ⟨2 * k₁.val, by omega⟩
  let a2 : Fin 16 := ⟨2 * k₂.val, by omega⟩
  let b1 := anchorBlock a1
  let b2 := anchorBlock a2
  let t1 := (blockTrees b1).1
  let t2 := (blockTrees b1).2
  let lvs := leavesOutsideBlock b2
  let U2 := univ.biUnion fun idx₂ : Fin 4 => slotSet (.w30 k₂ idx₂)
  have hdisj2 (i j : Fin 4) (h : i ≠ j) :
      Disjoint (slotSet (.w30 k₂ i)) (slotSet (.w30 k₂ j)) :=
    disjoint_same_anchor (by intro he; cases he; exact h rfl) rfl
  have hinner (idx₁ : Fin 4) :
      ∑ idx₂ : Fin 4, (slotSet (.w30 k₁ idx₁) ∩ slotSet (.w30 k₂ idx₂)).card =
        (slotSet (.w30 k₁ idx₁) ∩ U2).card := by
    rw [Finset.inter_biUnion, Finset.card_biUnion]
    intro i _ j _ h
    exact (hdisj2 i j h).mono Finset.inter_subset_right Finset.inter_subset_right
  simp_rw [hinner]
  have hdisj1 (i j : Fin 4) (h : i ≠ j) :
      Disjoint (slotSet (.w30 k₁ i)) (slotSet (.w30 k₁ j)) :=
    disjoint_same_anchor (by intro he; cases he; exact h rfl) rfl
  have hsplit :
      (∑ idx₁ : Fin 4, (slotSet (.w30 k₁ idx₁) ∩ U2).card) =
        ((slotSet (.w30 k₁ 0) ∪ slotSet (.w30 k₁ 1)) ∩ U2).card +
        ((slotSet (.w30 k₁ 2) ∪ slotSet (.w30 k₁ 3)) ∩ U2).card := by
    have h4 : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.union_inter_distrib_right]
    rw [Finset.card_union_of_disjoint ((hdisj1 0 1 (by decide)).mono inter_subset_left inter_subset_left),
      Finset.card_union_of_disjoint ((hdisj1 2 3 (by decide)).mono inter_subset_left inter_subset_left)]
    omega
  rw [hsplit]
  have hbound_half (half : Bool) :
      ((if half then slotSet (.w30 k₁ 2) ∪ slotSet (.w30 k₁ 3)
        else slotSet (.w30 k₁ 0) ∪ slotSet (.w30 k₁ 1)) ∩ U2).card ≤
      mitmOverlapBound (a2 - a1) lvs (singlePerturbed (if half then t2 else t1) list0011Both) := by
    let ta := if half then t2 else t1
    let lhs := (if half then slotSet (.w30 k₁ 2) ∪ slotSet (.w30 k₁ 3)
                else slotSet (.w30 k₁ 0) ∪ slotSet (.w30 k₁ 1)) ∩ U2
    let f (S : Finset (Fin 128)) : GlobalMask := ofFinset (shiftSet a1 S)
    let target := (Fintype.piFinset fun t : Fin 8 => (singlePerturbed ta list0011Both t).toFinset).filter
      fun x => (∑ t : Fin 8, localDeg (x t) = 17) ∧
        ∀ lf ∈ lvs, leafCount (shiftSet (a2 - a1) (toFinset x)) lf = 1
    have hdisj_mem : ∀ S ∈ lhs, Disjoint S reserve ∧ S.card = 17 := by
      intro S hS
      have h1 := (mem_inter.mp hS).1
      cases half with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mem_union] at h1
        rcases h1 with h | h <;> exact ⟨((mem_slotSet_iff _ S).mp h).2.1, ((mem_slotSet_iff _ S).mp h).1⟩
      | true =>
        simp only [↓reduceIte, mem_union] at h1
        rcases h1 with h | h <;> exact ⟨((mem_slotSet_iff _ S).mp h).2.1, ((mem_slotSet_iff _ S).mp h).1⟩
    have hinj : Set.InjOn f lhs := by
      intro S₁ h1 S₂ h2 heq
      rw [Finset.mem_coe] at h1 h2
      have hs := congrArg toFinset heq
      rw [toFinset_ofFinset _ ((shiftSet_disjoint_reserve _ _).mpr (hdisj_mem S₁ h1).1),
        toFinset_ofFinset _ ((shiftSet_disjoint_reserve _ _).mpr (hdisj_mem S₂ h2).1)] at hs
      have := congrArg (shiftSet (-a1)) hs
      simpa only [shiftSet_comp, add_neg_cancel, shiftSet_zero] using this
    have hlvs_one (lf : Fin 32) (hlf : lf ∈ lvs) (idx₂ : Fin 4) :
        slotSig (.w30 k₂ idx₂) lf = 1 :=
      slotSig_w30_outside k₂ idx₂ lf hlf
    have hsub : lhs.image f ⊆ target := by
      intro x hx
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
      have hto : toFinset (f S) = shiftSet a1 S :=
        toFinset_ofFinset _ ((shiftSet_disjoint_reserve _ _).mpr (hdisj_mem S hS).1)
      obtain ⟨hleft, hright⟩ := mem_inter.mp hS
      obtain ⟨idx₂, _, hS2⟩ := mem_biUnion.mp hright
      simp only [target, mem_filter, Fintype.mem_piFinset, List.mem_toFinset]
      refine ⟨fun t => ?_, ?_, fun lf hlf => ?_⟩
      · have hcheck (idx₁ : Fin 4) (hidx : (if idx₁.val < 2 then t1 else t2) = ta)
            (hmem : S ∈ slotSet (.w30 k₁ idx₁)) : f S t ∈ singlePerturbed ta list0011Both t := by
          have hsig := ((mem_slotSet_iff (.w30 k₁ idx₁) S).mp hmem).2.2
          have hloc (k : Fin 4) : localLeaf (f S t) k = slotSig (.w30 k₁ idx₁) ⟨4 * t.val + k.val, by omega⟩ := by
            rw [← leafCount_toFinset, hto]; exact hsig ⟨4 * t.val + k.val, by omega⟩
          simp only [singlePerturbed]
          by_cases ht : t = ta
          · subst ht
            simp only [↓reduceIte, list0011Both, List.mem_append, list0011, list1100, mem_genMasks]
            have h0 := hloc 0; have h1 := hloc 1; have h2 := hloc 2; have h3 := hloc 3
            simp only [slotSig, show (blockTrees (anchorBlock ⟨2 * k₁.val, by omega⟩)) = (t1, t2) from rfl,
              hidx] at h0 h1 h2 h3
            have hdiv (j : Fin 4) : (⟨(4 * ta.val + j.val) / 4, by omega⟩ : Fin 8) = ta :=
              Fin.ext (by dsimp only; omega)
            simp only [hdiv, ite_true] at h0 h1 h2 h3
            by_cases hm : idx₁.val % 2 = 0
            · left; simp only [hm, ite_true] at h0 h1 h2 h3
              exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩
            · right; simp only [eq_false hm, ite_false] at h0 h1 h2 h3
              exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩
          · simp only [ht, ite_false, list1111, mem_genMasks]
            have h0 := hloc 0; have h1 := hloc 1; have h2 := hloc 2; have h3 := hloc 3
            simp only [slotSig, show (blockTrees (anchorBlock ⟨2 * k₁.val, by omega⟩)) = (t1, t2) from rfl,
              hidx] at h0 h1 h2 h3
            have hdiv (j : Fin 4) : (⟨(4 * t.val + j.val) / 4, by omega⟩ : Fin 8) ≠ ta := by
              intro he; apply ht; exact Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega)
            simp only [hdiv, ite_false] at h0 h1 h2 h3
            exact ⟨h0, h1, h2, h3⟩
        cases half with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, mem_union] at hleft
          rcases hleft with h | h
          · exact hcheck 0 (by simp [ta]) h
          · exact hcheck 1 (by simp [ta]) h
        | true =>
          simp only [↓reduceIte, mem_union] at hleft
          rcases hleft with h | h
          · exact hcheck 2 (by simp [ta]) h
          · exact hcheck 3 (by simp [ta]) h
      · rw [← toFinset_card, hto, shiftSet_card, (hdisj_mem S hS).2]
      · rw [hto, shiftSet_comp, add_sub_cancel]
        exact (((mem_slotSet_iff (.w30 k₂ idx₂) S).mp hS2).2.2 lf).trans (hlvs_one lf hlf idx₂)
    have hnd : ∀ t, (singlePerturbed ta list0011Both t).Nodup := by
      intro t; simp only [singlePerturbed]; split_ifs
      · exact nodup_lists.2.2.2.2.2.1
      · exact nodup_lists.1
    have hcard : (∏ t : Fin 8, (singlePerturbed ta list0011Both t).length) < radix := by
      calc ∏ t : Fin 8, (singlePerturbed ta list0011Both t).length ≤ ∏ _ : Fin 8, 38 :=
            Finset.prod_le_prod fun t _ => by
              simp only [singlePerturbed]; split_ifs
              · simp [list0011Both, len_lists.2.1, len_lists.2.2.1]
              · simp [len_lists.1]
        _ = 38 ^ 8 := by simp
        _ < radix := by decide
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (card_le_mitmOverlapBound (a2 - a1) lvs _ hnd hcard)
  exact Nat.add_le_add (hbound_half false) (hbound_half true)

/-- Bound on cross-coset `W₃₄` block-pair intersection (all 4 × 4 = 16 pairs at once!). -/
private theorem sum_inter_w34_block_le (k₁ k₂ : Fin 8) :
    ∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4, (slotSet (.w34 k₁ idx₁) ∩ slotSet (.w34 k₂ idx₂)).card ≤
      let a1 : Fin 16 := ⟨2 * k₁.val + 1, by omega⟩
      let a2 : Fin 16 := ⟨2 * k₂.val + 1, by omega⟩
      let (t1, t2) := blockTrees (anchorBlock a1)
      let lvs := leavesOutsideBlock (anchorBlock a2)
      mitmOverlapBound (a2 - a1) lvs (singlePerturbed t1 list1122Both) +
      mitmOverlapBound (a2 - a1) lvs (singlePerturbed t2 list1122Both) := by
  dsimp only
  let a1 : Fin 16 := ⟨2 * k₁.val + 1, by omega⟩
  let a2 : Fin 16 := ⟨2 * k₂.val + 1, by omega⟩
  let b1 := anchorBlock a1
  let b2 := anchorBlock a2
  let t1 := (blockTrees b1).1
  let t2 := (blockTrees b1).2
  let lvs := leavesOutsideBlock b2
  let U2 := univ.biUnion fun idx₂ : Fin 4 => slotSet (.w34 k₂ idx₂)
  have hdisj2 (i j : Fin 4) (h : i ≠ j) :
      Disjoint (slotSet (.w34 k₂ i)) (slotSet (.w34 k₂ j)) :=
    disjoint_same_anchor (by intro he; cases he; exact h rfl) rfl
  have hinner (idx₁ : Fin 4) :
      ∑ idx₂ : Fin 4, (slotSet (.w34 k₁ idx₁) ∩ slotSet (.w34 k₂ idx₂)).card =
        (slotSet (.w34 k₁ idx₁) ∩ U2).card := by
    rw [Finset.inter_biUnion, Finset.card_biUnion]
    intro i _ j _ h
    exact (hdisj2 i j h).mono Finset.inter_subset_right Finset.inter_subset_right
  simp_rw [hinner]
  have hdisj1 (i j : Fin 4) (h : i ≠ j) :
      Disjoint (slotSet (.w34 k₁ i)) (slotSet (.w34 k₁ j)) :=
    disjoint_same_anchor (by intro he; cases he; exact h rfl) rfl
  have hsplit :
      (∑ idx₁ : Fin 4, (slotSet (.w34 k₁ idx₁) ∩ U2).card) =
        ((slotSet (.w34 k₁ 0) ∪ slotSet (.w34 k₁ 1)) ∩ U2).card +
        ((slotSet (.w34 k₁ 2) ∪ slotSet (.w34 k₁ 3)) ∩ U2).card := by
    have h4 : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.union_inter_distrib_right]
    rw [Finset.card_union_of_disjoint ((hdisj1 0 1 (by decide)).mono inter_subset_left inter_subset_left),
      Finset.card_union_of_disjoint ((hdisj1 2 3 (by decide)).mono inter_subset_left inter_subset_left)]
    omega
  rw [hsplit]
  have hbound_half (half : Bool) :
      ((if half then slotSet (.w34 k₁ 2) ∪ slotSet (.w34 k₁ 3)
        else slotSet (.w34 k₁ 0) ∪ slotSet (.w34 k₁ 1)) ∩ U2).card ≤
      mitmOverlapBound (a2 - a1) lvs (singlePerturbed (if half then t2 else t1) list1122Both) := by
    let ta := if half then t2 else t1
    let lhs := (if half then slotSet (.w34 k₁ 2) ∪ slotSet (.w34 k₁ 3)
                else slotSet (.w34 k₁ 0) ∪ slotSet (.w34 k₁ 1)) ∩ U2
    let f (S : Finset (Fin 128)) : GlobalMask := ofFinset (shiftSet a1 S)
    let target := (Fintype.piFinset fun t : Fin 8 => (singlePerturbed ta list1122Both t).toFinset).filter
      fun x => (∑ t : Fin 8, localDeg (x t) = 17) ∧
        ∀ lf ∈ lvs, leafCount (shiftSet (a2 - a1) (toFinset x)) lf = 1
    have hdisj_mem : ∀ S ∈ lhs, Disjoint S reserve ∧ S.card = 17 := by
      intro S hS
      have h1 := (mem_inter.mp hS).1
      cases half with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mem_union] at h1
        rcases h1 with h | h <;> exact ⟨((mem_slotSet_iff _ S).mp h).2.1, ((mem_slotSet_iff _ S).mp h).1⟩
      | true =>
        simp only [↓reduceIte, mem_union] at h1
        rcases h1 with h | h <;> exact ⟨((mem_slotSet_iff _ S).mp h).2.1, ((mem_slotSet_iff _ S).mp h).1⟩
    have hinj : Set.InjOn f lhs := by
      intro S₁ h1 S₂ h2 heq
      rw [Finset.mem_coe] at h1 h2
      have hs := congrArg toFinset heq
      rw [toFinset_ofFinset _ ((shiftSet_disjoint_reserve _ _).mpr (hdisj_mem S₁ h1).1),
        toFinset_ofFinset _ ((shiftSet_disjoint_reserve _ _).mpr (hdisj_mem S₂ h2).1)] at hs
      have := congrArg (shiftSet (-a1)) hs
      simpa only [shiftSet_comp, add_neg_cancel, shiftSet_zero] using this
    have hlvs_one (lf : Fin 32) (hlf : lf ∈ lvs) (idx₂ : Fin 4) :
        slotSig (.w34 k₂ idx₂) lf = 1 :=
      slotSig_w34_outside k₂ idx₂ lf hlf
    have hsub : lhs.image f ⊆ target := by
      intro x hx
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
      have hto : toFinset (f S) = shiftSet a1 S :=
        toFinset_ofFinset _ ((shiftSet_disjoint_reserve _ _).mpr (hdisj_mem S hS).1)
      obtain ⟨hleft, hright⟩ := mem_inter.mp hS
      obtain ⟨idx₂, _, hS2⟩ := mem_biUnion.mp hright
      simp only [target, mem_filter, Fintype.mem_piFinset, List.mem_toFinset]
      refine ⟨fun t => ?_, ?_, fun lf hlf => ?_⟩
      · have hcheck (idx₁ : Fin 4) (hidx : (if idx₁.val < 2 then t1 else t2) = ta)
            (hmem : S ∈ slotSet (.w34 k₁ idx₁)) : f S t ∈ singlePerturbed ta list1122Both t := by
          have hsig := ((mem_slotSet_iff (.w34 k₁ idx₁) S).mp hmem).2.2
          have hloc (k : Fin 4) : localLeaf (f S t) k = slotSig (.w34 k₁ idx₁) ⟨4 * t.val + k.val, by omega⟩ := by
            rw [← leafCount_toFinset, hto]; exact hsig ⟨4 * t.val + k.val, by omega⟩
          simp only [singlePerturbed]
          by_cases ht : t = ta
          · subst ht
            simp only [↓reduceIte, list1122Both, List.mem_append, list1122, list2211, mem_genMasks]
            have h0 := hloc 0; have h1 := hloc 1; have h2 := hloc 2; have h3 := hloc 3
            simp only [slotSig, show (blockTrees (anchorBlock ⟨2 * k₁.val + 1, by omega⟩)) = (t1, t2) from rfl,
              hidx] at h0 h1 h2 h3
            have hdiv (j : Fin 4) : (⟨(4 * ta.val + j.val) / 4, by omega⟩ : Fin 8) = ta :=
              Fin.ext (by dsimp only; omega)
            simp only [hdiv, ite_true] at h0 h1 h2 h3
            by_cases hm : idx₁.val % 2 = 0
            · left; simp only [hm, ite_true] at h0 h1 h2 h3
              exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩
            · right; simp only [eq_false hm, ite_false] at h0 h1 h2 h3
              exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩
          · simp only [ht, ite_false, list1111, mem_genMasks]
            have h0 := hloc 0; have h1 := hloc 1; have h2 := hloc 2; have h3 := hloc 3
            simp only [slotSig, show (blockTrees (anchorBlock ⟨2 * k₁.val + 1, by omega⟩)) = (t1, t2) from rfl,
              hidx] at h0 h1 h2 h3
            have hdiv (j : Fin 4) : (⟨(4 * t.val + j.val) / 4, by omega⟩ : Fin 8) ≠ ta := by
              intro he; apply ht; exact Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega)
            simp only [hdiv, ite_false] at h0 h1 h2 h3
            exact ⟨h0, h1, h2, h3⟩
        cases half with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, mem_union] at hleft
          rcases hleft with h | h
          · exact hcheck 0 (by simp [ta]) h
          · exact hcheck 1 (by simp [ta]) h
        | true =>
          simp only [↓reduceIte, mem_union] at hleft
          rcases hleft with h | h
          · exact hcheck 2 (by simp [ta]) h
          · exact hcheck 3 (by simp [ta]) h
      · rw [← toFinset_card, hto, shiftSet_card, (hdisj_mem S hS).2]
      · rw [hto, shiftSet_comp, add_sub_cancel]
        exact (((mem_slotSet_iff (.w34 k₂ idx₂) S).mp hS2).2.2 lf).trans (hlvs_one lf hlf idx₂)
    have hnd : ∀ t, (singlePerturbed ta list1122Both t).Nodup := by
      intro t; simp only [singlePerturbed]; split_ifs
      · exact nodup_lists.2.2.2.2.2.2
      · exact nodup_lists.1
    have hcard : (∏ t : Fin 8, (singlePerturbed ta list1122Both t).length) < radix := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ ta)]
      have h1 : (singlePerturbed ta list1122Both ta).length = 144 := by
        simp [singlePerturbed, list1122Both, len_lists.2.2.2.1, len_lists.2.2.2.2]
      have h2 : ∏ t ∈ univ.erase ta, (singlePerturbed ta list1122Both t).length = 38 ^ 7 := by
        have hc : ∀ t ∈ univ.erase ta, (singlePerturbed ta list1122Both t).length = 38 := by
          intro t ht; simp [singlePerturbed, (mem_erase.mp ht).1, len_lists.1]
        rw [Finset.prod_congr rfl hc, Finset.prod_const, card_erase_of_mem (mem_univ ta), card_univ,
          Fintype.card_fin]
      rw [h1, h2]; decide
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (card_le_mitmOverlapBound (a2 - a1) lvs _ hnd hcard)
  exact Nat.add_le_add (hbound_half false) (hbound_half true)

private theorem sum_w32_foldl_eq (g : Fin 16 → ℕ) :
    (∑ a₁ : Fin 16, ∑ a₂ : Fin 16,
      if a₁ ≠ a₂ then g (if (a₂ - a₁).val ≤ 8 then a₂ - a₁ else a₁ - a₂) else 0) =
    2 * (([1, 2, 3, 4, 5, 6, 7] : List (Fin 16)).foldl (fun acc d => acc + 16 * g d) 0 + 8 * g 8) := by
  have hfold :
      ([1, 2, 3, 4, 5, 6, 7] : List (Fin 16)).foldl (fun acc d => acc + 16 * g d) 0 + 8 * g 8 =
      (∑ d ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 16)), 16 * g d) + 8 * g 8 := by
    simp only [List.foldl_cons, List.foldl_nil, zero_add, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    omega
  rw [hfold]
  have h1 (a₁ : Fin 16) :
      (∑ a₂ : Fin 16, if a₁ ≠ a₂ then g (if (a₂ - a₁).val ≤ 8 then a₂ - a₁ else a₁ - a₂) else 0) =
      2 * (∑ d ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 16)), g d) + g 8 := by
    let e : Fin 16 ≃ Fin 16 := Equiv.addLeft a₁
    rw [← Equiv.sum_comp e]
    have hsimpl (d : Fin 16) :
        (if a₁ ≠ e d then g (if (e d - a₁).val ≤ 8 then e d - a₁ else a₁ - e d) else 0) =
        if d ≠ 0 then g (if d.val ≤ 8 then d else -d) else 0 := by
      have hne : (a₁ ≠ a₁ + d) ↔ d ≠ 0 := by simp
      change (if a₁ ≠ a₁ + d then g (if (a₁ + d - a₁).val ≤ 8 then a₁ + d - a₁ else a₁ - (a₁ + d)) else 0) = _
      simp only [add_sub_cancel_left, sub_add_cancel_left, hne]
    simp_rw [hsimpl]
    have huniv : (univ : Finset (Fin 16)) =
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, ne_eq, not_true_eq_false, ite_false, ite_true,
      Fin.val_one, Fin.val_two, show (3 : Fin 16).val = 3 from rfl,
      show (4 : Fin 16).val = 4 from rfl, show (5 : Fin 16).val = 5 from rfl,
      show (6 : Fin 16).val = 6 from rfl, show (7 : Fin 16).val = 7 from rfl,
      show (8 : Fin 16).val = 8 from rfl, show (9 : Fin 16).val = 9 from rfl,
      show (10 : Fin 16).val = 10 from rfl, show (11 : Fin 16).val = 11 from rfl,
      show (12 : Fin 16).val = 12 from rfl, show (13 : Fin 16).val = 13 from rfl,
      show (14 : Fin 16).val = 14 from rfl, show (15 : Fin 16).val = 15 from rfl,
      show -(9 : Fin 16) = 7 from rfl, show -(10 : Fin 16) = 6 from rfl,
      show -(11 : Fin 16) = 5 from rfl, show -(12 : Fin 16) = 4 from rfl,
      show -(13 : Fin 16) = 3 from rfl, show -(14 : Fin 16) = 2 from rfl,
      show -(15 : Fin 16) = 1 from rfl]
    norm_num
    omega
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum]
  omega

private theorem sum_even_cross_foldl_eq (T : Fin 16 → Fin 16 → ℕ) :
    (∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
      T ⟨2 * k₁.val, by omega⟩ ⟨2 * k₂.val, by omega⟩) =
    ([0, 4, 8, 12] : List (Fin 16)).foldl (fun acc a1 =>
      ([2, 6, 10, 14] : List (Fin 16)).foldl (fun acc2 a2 => acc2 + T a1 a2) acc) 0 := by
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, List.foldl_cons, List.foldl_nil, zero_add]
  have h0 : (⟨2 * (0 : Fin 8).val, by omega⟩ : Fin 16) = 0 := rfl
  have h1 : (⟨2 * (1 : Fin 8).val, by omega⟩ : Fin 16) = 2 := rfl
  have h2 : (⟨2 * (2 : Fin 8).val, by omega⟩ : Fin 16) = 4 := rfl
  have h3 : (⟨2 * (3 : Fin 8).val, by omega⟩ : Fin 16) = 6 := rfl
  have h4 : (⟨2 * (4 : Fin 8).val, by omega⟩ : Fin 16) = 8 := rfl
  have h5 : (⟨2 * (5 : Fin 8).val, by omega⟩ : Fin 16) = 10 := rfl
  have h6 : (⟨2 * (6 : Fin 8).val, by omega⟩ : Fin 16) = 12 := rfl
  have h7 : (⟨2 * (7 : Fin 8).val, by omega⟩ : Fin 16) = 14 := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  ac_rfl

private theorem sum_odd_cross_foldl_eq (T : Fin 16 → Fin 16 → ℕ) :
    (∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
      T ⟨2 * k₁.val + 1, by omega⟩ ⟨2 * k₂.val + 1, by omega⟩) =
    ([1, 5, 9, 13] : List (Fin 16)).foldl (fun acc a1 =>
      ([3, 7, 11, 15] : List (Fin 16)).foldl (fun acc2 a2 => acc2 + T a1 a2) acc) 0 := by
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, List.foldl_cons, List.foldl_nil, zero_add]
  have h0 : (⟨2 * (0 : Fin 8).val + 1, by omega⟩ : Fin 16) = 1 := rfl
  have h1 : (⟨2 * (1 : Fin 8).val + 1, by omega⟩ : Fin 16) = 3 := rfl
  have h2 : (⟨2 * (2 : Fin 8).val + 1, by omega⟩ : Fin 16) = 5 := rfl
  have h3 : (⟨2 * (3 : Fin 8).val + 1, by omega⟩ : Fin 16) = 7 := rfl
  have h4 : (⟨2 * (4 : Fin 8).val + 1, by omega⟩ : Fin 16) = 9 := rfl
  have h5 : (⟨2 * (5 : Fin 8).val + 1, by omega⟩ : Fin 16) = 11 := rfl
  have h6 : (⟨2 * (6 : Fin 8).val + 1, by omega⟩ : Fin 16) = 13 := rfl
  have h7 : (⟨2 * (7 : Fin 8).val + 1, by omega⟩ : Fin 16) = 15 := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  ac_rfl

/-! ### Kernel-safe assembly of the ordered overlap bound

The kernel evaluates closed natural-number terms whenever it has to compare two closed
arithmetic expressions that are not syntactically identical: `HAdd.hAdd` and `HMul.hMul`
are projections with `abbrev` hints, so they are unfolded to `Nat.add` and `Nat.mul` before
their arguments are compared, and the kernel's literal extension for `Nat.add`/`Nat.mul`
then reduces both closed arguments to numerals. For the closed `slotSet` sums this would
enumerate `slotSet`, and for `w32OverlapTotal` (whose body is a sum) it would rerun the
`W₃₂` dynamic program. The bound is therefore assembled from lemmas that are generic in the
slot family `F`, in the pairwise bound `M`, and in the `NeZero 16` instance used by the
`Fin 16` literals. These are instantiated only at the end, where every comparison the kernel
makes is between syntactically identical terms or between open terms. -/

/-- Ordered off-diagonal overlap of the `W₃₂` slots of a slot family. -/
private def ov32 (F : SlotId → Finset (Finset (Fin 128))) : ℕ :=
  ∑ a₁ : Fin 16, ∑ a₂ : Fin 16, if a₁ ≠ a₂ then (F (.w32 a₁) ∩ F (.w32 a₂)).card else 0

/-- Ordered off-diagonal overlap of the `W₃₀` slots of a slot family. -/
private def ov30 (F : SlotId → Finset (Finset (Fin 128))) : ℕ :=
  ∑ k₁ : Fin 8, ∑ idx₁ : Fin 4, ∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
    if (k₁, idx₁) ≠ (k₂, idx₂) then (F (.w30 k₁ idx₁) ∩ F (.w30 k₂ idx₂)).card else 0

/-- Ordered off-diagonal overlap of the `W₃₄` slots of a slot family. -/
private def ov34 (F : SlotId → Finset (Finset (Fin 128))) : ℕ :=
  ∑ k₁ : Fin 8, ∑ idx₁ : Fin 4, ∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
    if (k₁, idx₁) ≠ (k₂, idx₂) then (F (.w34 k₁ idx₁) ∩ F (.w34 k₂ idx₂)).card else 0

/-- For a slot family whose slots of different total weight are disjoint, the ordered
off-diagonal overlap splits into the three weight families. -/
private theorem ordered_overlap_split (F : SlotId → Finset (Finset (Fin 128)))
    (hcross : ∀ s₁ s₂ : SlotId, slotWeight s₁ ≠ slotWeight s₂ → Disjoint (F s₁) (F s₂)) :
    (∑ s₁ : SlotId, ∑ s₂ : SlotId, if s₁ ≠ s₂ then (F s₁ ∩ F s₂).card else 0) =
      ov32 F + ov30 F + ov34 F := by
  -- Split the sum over `SlotId` into the 3 disjoint families `w32`, `w30`, `w34`!
  have hsplit (f : SlotId → ℕ) :
      ∑ s : SlotId, f s =
        (∑ a : Fin 16, f (.w32 a)) +
        (∑ k : Fin 8, ∑ idx : Fin 4, f (.w30 k idx)) +
        (∑ k : Fin 8, ∑ idx : Fin 4, f (.w34 k idx)) := by
    rw [← Equiv.sum_comp slotEquiv.symm]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, slotEquiv, Equiv.coe_fn_symm_mk]
    rw [add_assoc]
  -- Cross-family intersections vanish identically.
  have hzero_cross : ∀ s₁ s₂ : SlotId,
      slotWeight s₁ ≠ slotWeight s₂ →
      (if s₁ ≠ s₂ then (F s₁ ∩ F s₂).card else 0) = 0 := by
    intro s₁ s₂ h
    split_ifs
    · exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (hcross s₁ s₂ h))
    · rfl
  rw [hsplit]
  simp_rw [hsplit]
  have h1 : ∀ a₁ : Fin 16,
      (∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if (SlotId.w32 a₁) ≠ SlotId.w30 k₂ idx₂ then (F (.w32 a₁) ∩ F (.w30 k₂ idx₂)).card else 0) = 0 :=
    fun a₁ => Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun idx₂ _ =>
      hzero_cross _ _ (by simp [slotWeight])
  have h2 : ∀ a₁ : Fin 16,
      (∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if (SlotId.w32 a₁) ≠ SlotId.w34 k₂ idx₂ then (F (.w32 a₁) ∩ F (.w34 k₂ idx₂)).card else 0) = 0 :=
    fun a₁ => Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun idx₂ _ =>
      hzero_cross _ _ (by simp [slotWeight])
  have h3 : ∀ k₁ : Fin 8, ∀ idx₁ : Fin 4,
      (∑ a₂ : Fin 16,
        if (SlotId.w30 k₁ idx₁) ≠ SlotId.w32 a₂ then (F (.w30 k₁ idx₁) ∩ F (.w32 a₂)).card else 0) = 0 :=
    fun k₁ idx₁ => Finset.sum_eq_zero fun a₂ _ => hzero_cross _ _ (by simp [slotWeight])
  have h4 : ∀ k₁ : Fin 8, ∀ idx₁ : Fin 4,
      (∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if (SlotId.w30 k₁ idx₁) ≠ SlotId.w34 k₂ idx₂ then (F (.w30 k₁ idx₁) ∩ F (.w34 k₂ idx₂)).card else 0) = 0 :=
    fun k₁ idx₁ => Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun idx₂ _ =>
      hzero_cross _ _ (by simp [slotWeight])
  have h5 : ∀ k₁ : Fin 8, ∀ idx₁ : Fin 4,
      (∑ a₂ : Fin 16,
        if (SlotId.w34 k₁ idx₁) ≠ SlotId.w32 a₂ then (F (.w34 k₁ idx₁) ∩ F (.w32 a₂)).card else 0) = 0 :=
    fun k₁ idx₁ => Finset.sum_eq_zero fun a₂ _ => hzero_cross _ _ (by simp [slotWeight])
  have h6 : ∀ k₁ : Fin 8, ∀ idx₁ : Fin 4,
      (∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if (SlotId.w34 k₁ idx₁) ≠ SlotId.w30 k₂ idx₂ then (F (.w34 k₁ idx₁) ∩ F (.w30 k₂ idx₂)).card else 0) = 0 :=
    fun k₁ idx₁ => Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun idx₂ _ =>
      hzero_cross _ _ (by simp [slotWeight])
  simp only [h1, h2, h3, h4, h5, h6, add_zero, zero_add]
  have heq32 :
      (∑ a₁ : Fin 16, ∑ a₂ : Fin 16,
        if SlotId.w32 a₁ ≠ SlotId.w32 a₂ then (F (.w32 a₁) ∩ F (.w32 a₂)).card else 0) =
      ∑ a₁ : Fin 16, ∑ a₂ : Fin 16,
        if a₁ ≠ a₂ then (F (.w32 a₁) ∩ F (.w32 a₂)).card else 0 := by
    apply Finset.sum_congr rfl; intro a₁ _; apply Finset.sum_congr rfl; intro a₂ _
    have : (SlotId.w32 a₁ ≠ SlotId.w32 a₂) ↔ a₁ ≠ a₂ := by simp
    simp [this]
  have heq30 :
      (∑ k₁ : Fin 8, ∑ idx₁ : Fin 4, ∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if SlotId.w30 k₁ idx₁ ≠ SlotId.w30 k₂ idx₂ then (F (.w30 k₁ idx₁) ∩ F (.w30 k₂ idx₂)).card else 0) =
      ∑ k₁ : Fin 8, ∑ idx₁ : Fin 4, ∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if (k₁, idx₁) ≠ (k₂, idx₂) then (F (.w30 k₁ idx₁) ∩ F (.w30 k₂ idx₂)).card else 0 := by
    apply Finset.sum_congr rfl; intro k₁ _; apply Finset.sum_congr rfl; intro idx₁ _
    apply Finset.sum_congr rfl; intro k₂ _; apply Finset.sum_congr rfl; intro idx₂ _
    have : (SlotId.w30 k₁ idx₁ ≠ SlotId.w30 k₂ idx₂) ↔ (k₁, idx₁) ≠ (k₂, idx₂) := by simp
    simp [this]
  have heq34 :
      (∑ k₁ : Fin 8, ∑ idx₁ : Fin 4, ∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if SlotId.w34 k₁ idx₁ ≠ SlotId.w34 k₂ idx₂ then (F (.w34 k₁ idx₁) ∩ F (.w34 k₂ idx₂)).card else 0) =
      ∑ k₁ : Fin 8, ∑ idx₁ : Fin 4, ∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if (k₁, idx₁) ≠ (k₂, idx₂) then (F (.w34 k₁ idx₁) ∩ F (.w34 k₂ idx₂)).card else 0 := by
    apply Finset.sum_congr rfl; intro k₁ _; apply Finset.sum_congr rfl; intro idx₁ _
    apply Finset.sum_congr rfl; intro k₂ _; apply Finset.sum_congr rfl; intro idx₂ _
    have : (SlotId.w34 k₁ idx₁ ≠ SlotId.w34 k₂ idx₂) ↔ (k₁, idx₁) ≠ (k₂, idx₂) := by simp
    simp [this]
  rw [heq32, heq30, heq34]
  rfl

/-- `W₃₂` part for a generic family and a generic pairwise bound `M`. The `NeZero 16`
instance is a variable, so the `Fin 16` literals on the right are open terms. -/
private theorem ov32_le_of [NeZero 16] (F : SlotId → Finset (Finset (Fin 128)))
    (M : Fin 16 → List (Fin 32) → (Fin 8 → List LocalMask) → ℕ)
    (hM : ∀ a₁ a₂ : Fin 16,
      (F (.w32 a₁) ∩ F (.w32 a₂)).card ≤ M (a₂ - a₁) leaves8 (fun _ => list1111)) :
    ov32 F ≤ 2 * (([1, 2, 3, 4, 5, 6, 7] : List (Fin 16)).foldl
      (fun acc d => acc + 16 * M d leaves8 (fun _ => list1111)) 0 +
      8 * M 8 leaves8 (fun _ => list1111)) := by
  have hsym (a₁ a₂ : Fin 16) :
      (F (.w32 a₁) ∩ F (.w32 a₂)).card ≤
        M (if (a₂ - a₁).val ≤ 8 then a₂ - a₁ else a₁ - a₂) leaves8 (fun _ => list1111) := by
    split_ifs
    · exact hM a₁ a₂
    · rw [Finset.inter_comm]; exact hM a₂ a₁
  have hstep1 :
      ov32 F ≤ ∑ a₁ : Fin 16, ∑ a₂ : Fin 16,
        if a₁ ≠ a₂ then
          M (if (a₂ - a₁).val ≤ 8 then a₂ - a₁ else a₁ - a₂) leaves8 (fun _ => list1111)
        else 0 := by
    unfold ov32
    apply Finset.sum_le_sum; intro a₁ _; apply Finset.sum_le_sum; intro a₂ _
    by_cases hne : a₁ ≠ a₂
    · simp only [eq_true hne, ↓reduceIte]; exact hsym a₁ a₂
    · simp only [eq_false hne, ↓reduceIte, le_rfl]
  exact hstep1.trans_eq (sum_w32_foldl_eq fun d => M d leaves8 (fun _ => list1111))

/-- `w32OverlapTotal` unfolded, with its `Fin 16` literals over an arbitrary `NeZero 16`
instance. The instance variable keeps the right side open, so the kernel compares the two
sides structurally instead of evaluating the dynamic program. -/
private theorem w32OverlapTotal_eq_foldl [NeZero 16] :
    w32OverlapTotal = ([1, 2, 3, 4, 5, 6, 7] : List (Fin 16)).foldl
      (fun acc d => acc + 16 * mitmOverlapBound d leaves8 (fun _ => list1111)) 0 +
      8 * mitmOverlapBound 8 leaves8 (fun _ => list1111) := rfl

private theorem ov32_slotSet_le_aux [NeZero 16] : ov32 slotSet ≤ 2 * w32OverlapTotal := by
  rw [w32OverlapTotal_eq_foldl]
  exact ov32_le_of slotSet mitmOverlapBound card_inter_w32_le

/-- `W₃₂ × W₃₂` ordered off-diagonal pairs: at most `2 * 318,821,152`. -/
private theorem ov32_slotSet_le : ov32 slotSet ≤ 2 * 318821152 := by
  have h := ov32_slotSet_le_aux
  rw [w32_overlap_val] at h
  exact h

private theorem ov30_slotSet_le_aux : ov30 slotSet ≤ 2 * w30OverlapTotal := by
  unfold ov30
  have hpair (k₁ k₂ : Fin 8) :
      (∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4,
        if (k₁, idx₁) ≠ (k₂, idx₂) then (slotSet (.w30 k₁ idx₁) ∩ slotSet (.w30 k₂ idx₂)).card else 0) =
      if k₁.val % 2 = k₂.val % 2 then 0
      else ∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4, (slotSet (.w30 k₁ idx₁) ∩ slotSet (.w30 k₂ idx₂)).card := by
    split_ifs with hcos
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs with hne
      · by_cases hk : k₁ = k₂
        · subst hk
          have hij : i ≠ j := fun h => hne (by simp [h])
          exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
            (disjoint_same_anchor (by intro h; cases h; exact hij rfl) rfl))
        · exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
            (disjoint_w30_same_coset k₁ k₂ i j hk hcos))
      · rfl
    · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      have hne : (k₁, i) ≠ (k₂, j) := fun h => hcos (by cases h; rfl)
      simp [hne]
  have hswap :
      (∑ k₁ : Fin 8, ∑ idx₁ : Fin 4, ∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if (k₁, idx₁) ≠ (k₂, idx₂) then (slotSet (.w30 k₁ idx₁) ∩ slotSet (.w30 k₂ idx₂)).card else 0) =
      ∑ k₁ : Fin 8, ∑ k₂ : Fin 8,
        if k₁.val % 2 = k₂.val % 2 then 0
        else ∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4, (slotSet (.w30 k₁ idx₁) ∩ slotSet (.w30 k₂ idx₂)).card := by
    apply Finset.sum_congr rfl; intro k₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k₂ _
    exact hpair k₁ k₂
  rw [hswap]
  -- Split `(k₁, k₂)` into `(even, odd)` and `(odd, even)` (equal by `inter_comm`!).
  let f (k₁ k₂ : Fin 8) : ℕ :=
    ∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4, (slotSet (.w30 k₁ idx₁) ∩ slotSet (.w30 k₂ idx₂)).card
  have hf_sym (k₁ k₂ : Fin 8) : f k₁ k₂ = f k₂ k₁ := by
    unfold f
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [Finset.inter_comm]
  have hsplit8 :
      (∑ k₁ : Fin 8, ∑ k₂ : Fin 8, if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) =
      2 * ∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), f k₁ k₂ := by
    have huniv : (univ : Finset (Fin 8)) = {0, 2, 4, 6} ∪ {1, 3, 5, 7} := by decide
    have hdisj : Disjoint ({0, 2, 4, 6} : Finset (Fin 8)) {1, 3, 5, 7} := by decide
    rw [huniv, Finset.sum_union hdisj]
    have h1 : ∀ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)),
        (∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)) ∪ {1, 3, 5, 7},
          if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) =
        ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), f k₁ k₂ := by
      intro k₁ hk1
      rw [Finset.sum_union hdisj]
      have hz : ∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)),
          (if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) = 0 := by
        apply Finset.sum_eq_zero; intro k₂ hk2
        have : k₁.val % 2 = k₂.val % 2 := by
          revert k₁ hk1 k₂ hk2; decide
        simp [this]
      rw [hz, zero_add]
      apply Finset.sum_congr rfl; intro k₂ hk2
      have : k₁.val % 2 ≠ k₂.val % 2 := by revert k₁ hk1 k₂ hk2; decide
      simp [this]
    have h2 : ∀ k₁ ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
        (∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)) ∪ {1, 3, 5, 7},
          if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) =
        ∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), f k₁ k₂ := by
      intro k₁ hk1
      rw [Finset.sum_union hdisj]
      have hz : ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
          (if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) = 0 := by
        apply Finset.sum_eq_zero; intro k₂ hk2
        have : k₁.val % 2 = k₂.val % 2 := by revert k₁ hk1 k₂ hk2; decide
        simp [this]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro k₂ hk2
      have : k₁.val % 2 ≠ k₂.val % 2 := by revert k₁ hk1 k₂ hk2; decide
      simp [this]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have heq2 : (∑ k₁ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), ∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), f k₁ k₂) =
        ∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), f k₁ k₂ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => hf_sym k₂ k₁
    rw [heq2, two_mul]
  rw [hsplit8]
  apply Nat.mul_le_mul_left 2
  let term30 (a1 a2 : Fin 16) : ℕ :=
    let (t1, t2) := blockTrees (anchorBlock a1)
    let lvs := leavesOutsideBlock (anchorBlock a2)
    mitmOverlapBound (a2 - a1) lvs (singlePerturbed t1 list0011Both) +
    mitmOverlapBound (a2 - a1) lvs (singlePerturbed t2 list0011Both)
  calc
    ∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), f k₁ k₂
      ≤ ∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
          term30 ⟨2 * k₁.val, by omega⟩ ⟨2 * k₂.val, by omega⟩ := by
        apply Finset.sum_le_sum; intro k₁ _; apply Finset.sum_le_sum; intro k₂ _
        exact sum_inter_w30_block_le k₁ k₂
    _ = w30OverlapTotal := by
        have hw : w30OverlapTotal =
            ([0, 4, 8, 12] : List (Fin 16)).foldl (fun acc a1 =>
              ([2, 6, 10, 14] : List (Fin 16)).foldl (fun acc2 a2 => acc2 + term30 a1 a2) acc) 0 := by
          unfold w30OverlapTotal
          refine congrFun (congrFun (congrArg List.foldl ?_) 0) _
          funext acc a1
          refine congrFun (congrFun (congrArg List.foldl ?_) acc) _
          funext acc2 a2
          dsimp only [term30]; rw [add_assoc]
        rw [hw]
        exact sum_even_cross_foldl_eq term30

/-- `W₃₀ × W₃₀` ordered off-diagonal pairs: at most `2 * 479,432,768`. -/
private theorem ov30_slotSet_le : ov30 slotSet ≤ 2 * 479432768 := by
  have h := ov30_slotSet_le_aux
  rw [w30_overlap_val] at h
  exact h

private theorem ov34_slotSet_le_aux : ov34 slotSet ≤ 2 * w34OverlapTotal := by
  unfold ov34
  have hpair (k₁ k₂ : Fin 8) :
      (∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4,
        if (k₁, idx₁) ≠ (k₂, idx₂) then (slotSet (.w34 k₁ idx₁) ∩ slotSet (.w34 k₂ idx₂)).card else 0) =
      if k₁.val % 2 = k₂.val % 2 then 0
      else ∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4, (slotSet (.w34 k₁ idx₁) ∩ slotSet (.w34 k₂ idx₂)).card := by
    split_ifs with hcos
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs with hne
      · by_cases hk : k₁ = k₂
        · subst hk
          have hij : i ≠ j := fun h => hne (by simp [h])
          exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
            (disjoint_same_anchor (by intro h; cases h; exact hij rfl) rfl))
        · exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
            (disjoint_w34_same_coset k₁ k₂ i j hk hcos))
      · rfl
    · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      have hne : (k₁, i) ≠ (k₂, j) := fun h => hcos (by cases h; rfl)
      simp [hne]
  have hswap :
      (∑ k₁ : Fin 8, ∑ idx₁ : Fin 4, ∑ k₂ : Fin 8, ∑ idx₂ : Fin 4,
        if (k₁, idx₁) ≠ (k₂, idx₂) then (slotSet (.w34 k₁ idx₁) ∩ slotSet (.w34 k₂ idx₂)).card else 0) =
      ∑ k₁ : Fin 8, ∑ k₂ : Fin 8,
        if k₁.val % 2 = k₂.val % 2 then 0
        else ∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4, (slotSet (.w34 k₁ idx₁) ∩ slotSet (.w34 k₂ idx₂)).card := by
    apply Finset.sum_congr rfl; intro k₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k₂ _
    exact hpair k₁ k₂
  rw [hswap]
  let f (k₁ k₂ : Fin 8) : ℕ :=
    ∑ idx₁ : Fin 4, ∑ idx₂ : Fin 4, (slotSet (.w34 k₁ idx₁) ∩ slotSet (.w34 k₂ idx₂)).card
  have hf_sym (k₁ k₂ : Fin 8) : f k₁ k₂ = f k₂ k₁ := by
    unfold f
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [Finset.inter_comm]
  have hsplit8 :
      (∑ k₁ : Fin 8, ∑ k₂ : Fin 8, if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) =
      2 * ∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), f k₁ k₂ := by
    have huniv : (univ : Finset (Fin 8)) = {0, 2, 4, 6} ∪ {1, 3, 5, 7} := by decide
    have hdisj : Disjoint ({0, 2, 4, 6} : Finset (Fin 8)) {1, 3, 5, 7} := by decide
    rw [huniv, Finset.sum_union hdisj]
    have h1 : ∀ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)),
        (∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)) ∪ {1, 3, 5, 7},
          if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) =
        ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), f k₁ k₂ := by
      intro k₁ hk1
      rw [Finset.sum_union hdisj]
      have hz : ∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)),
          (if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) = 0 := by
        apply Finset.sum_eq_zero; intro k₂ hk2
        have : k₁.val % 2 = k₂.val % 2 := by revert k₁ hk1 k₂ hk2; decide
        simp [this]
      rw [hz, zero_add]
      apply Finset.sum_congr rfl; intro k₂ hk2
      have : k₁.val % 2 ≠ k₂.val % 2 := by revert k₁ hk1 k₂ hk2; decide
      simp [this]
    have h2 : ∀ k₁ ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
        (∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)) ∪ {1, 3, 5, 7},
          if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) =
        ∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), f k₁ k₂ := by
      intro k₁ hk1
      rw [Finset.sum_union hdisj]
      have hz : ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
          (if k₁.val % 2 = k₂.val % 2 then 0 else f k₁ k₂) = 0 := by
        apply Finset.sum_eq_zero; intro k₂ hk2
        have : k₁.val % 2 = k₂.val % 2 := by revert k₁ hk1 k₂ hk2; decide
        simp [this]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro k₂ hk2
      have : k₁.val % 2 ≠ k₂.val % 2 := by revert k₁ hk1 k₂ hk2; decide
      simp [this]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have heq2 : (∑ k₁ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), ∑ k₂ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), f k₁ k₂) =
        ∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), f k₁ k₂ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => hf_sym k₂ k₁
    rw [heq2, two_mul]
  rw [hsplit8]
  apply Nat.mul_le_mul_left 2
  let term34 (a1 a2 : Fin 16) : ℕ :=
    let (t1, t2) := blockTrees (anchorBlock a1)
    let lvs := leavesOutsideBlock (anchorBlock a2)
    mitmOverlapBound (a2 - a1) lvs (singlePerturbed t1 list1122Both) +
    mitmOverlapBound (a2 - a1) lvs (singlePerturbed t2 list1122Both)
  calc
    ∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)), f k₁ k₂
      ≤ ∑ k₁ ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∑ k₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
          term34 ⟨2 * k₁.val + 1, by omega⟩ ⟨2 * k₂.val + 1, by omega⟩ := by
        apply Finset.sum_le_sum; intro k₁ _; apply Finset.sum_le_sum; intro k₂ _
        exact sum_inter_w34_block_le k₁ k₂
    _ = w34OverlapTotal := by
        have hw : w34OverlapTotal =
            ([1, 5, 9, 13] : List (Fin 16)).foldl (fun acc a1 =>
              ([3, 7, 11, 15] : List (Fin 16)).foldl (fun acc2 a2 => acc2 + term34 a1 a2) acc) 0 := by
          unfold w34OverlapTotal
          refine congrFun (congrFun (congrArg List.foldl ?_) 0) _
          funext acc a1
          refine congrFun (congrFun (congrArg List.foldl ?_) acc) _
          funext acc2 a2
          dsimp only [term34]; rw [add_assoc]
        rw [hw]
        exact sum_odd_cross_foldl_eq term34

/-- `W₃₄ × W₃₄` ordered off-diagonal pairs: at most `2 * 492,664,000`. -/
private theorem ov34_slotSet_le : ov34 slotSet ≤ 2 * 492664000 := by
  have h := ov34_slotSet_le_aux
  rw [w34_overlap_val] at h
  exact h

private theorem add3_le {x y z a b c : ℕ} (hx : x ≤ 2 * a) (hy : y ≤ 2 * b) (hz : z ≤ 2 * c) :
    x + y + z ≤ 2 * (a + b + c) := by
  omega

/-- Total ordered off-diagonal overlap across all 80 `SlotId`s is at most `2 * 1,290,917,920`. -/
theorem total_ordered_overlap_le :
    (∑ s₁ : SlotId, ∑ s₂ : SlotId, if s₁ ≠ s₂ then (slotSet s₁ ∩ slotSet s₂).card else 0) ≤
      2 * (318821152 + 479432768 + 492664000) := by
  rw [ordered_overlap_split slotSet fun _ _ h => disjoint_diff_weight h]
  exact add3_le ov32_slotSet_le ov30_slotSet_le ov34_slotSet_le

/-! ## Signed-slot Bonferroni pigeonhole + Universal smooth-domain rate-1/8 theorems -/

/-- Generic ordered pairwise intersection sum over a finite family of finite sets. -/
private theorem sum_inter_card_eq_biUnion {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (F : α → Finset β) :
    (∑ s₁ : α, ∑ s₂ : α, if s₁ ≠ s₂ then (F s₁ ∩ F s₂).card else 0) =
    ∑ S ∈ univ.biUnion F, ∑ s₁ : α, ∑ s₂ : α,
      if s₁ ≠ s₂ ∧ S ∈ F s₁ ∧ S ∈ F s₂ then 1 else 0 := by
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s₂ _
  by_cases hne : s₁ ≠ s₂
  · conv_rhs => simp only [eq_true hne, ↓reduceIte]
    have hstep_s :
        (∑ S ∈ univ.biUnion F, if s₁ ≠ s₂ ∧ S ∈ F s₁ ∧ S ∈ F s₂ then 1 else 0) =
        ((univ.biUnion F).filter fun S => S ∈ F s₁ ∧ S ∈ F s₂).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun S _ => by simp only [eq_true hne, true_and]
    rw [hstep_s]
    apply congrArg Finset.card
    ext S
    rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun h => h.2, fun h => ⟨⟨s₁, mem_univ _, h.1⟩, h⟩⟩
  · simp [hne]

/-- Even quotient-product bucket `((∑ j ∈ S, j.val) % 128) / 2` in `Fin 64`. -/
def prodBucket (S : Finset (Fin 128)) : Fin 64 :=
  ⟨((∑ j ∈ S, j.val) % 128) / 2, by omega⟩

/-- Universal 16-anchor signed-slot theorem on ANY cyclic order-`2^30` subgroup in ANY field. -/
theorem cyclic_eighth_list_lower {F : Type} [Field F] [DecidableEq F]
    (g : Fˣ) (hg : orderOf g = 2 ^ 30)
    (w : SlotId → ℕ) (hw : ∀ s, w s ≤ 2)
    (gain B width : ℕ) (hwidth : 0 < width)
    (hcap : ∀ a : Fin 16, (∑ s : SlotId, if slotAnchor s = a then w s else 0) * gain ≤ 8388608)
    (htotal : (∑ s : SlotId, w s) * gain + (8388608 - 1) ≤ 16 * 8388608)
    (hbudget : 128 * B + 2 * (318821152 + 479432768 + 492664000) < ∑ s : SlotId, w s * (slotSet s).card) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (cyclicDomain (M := 128) (s := 8388608) g hg) (16 * 8388608) :
        Set (Fin 128 × Fin 8388608 → F)))
      (((128 * 8388608 - (17 * 8388608 + (8388608 - 1) + gain) : ℕ) : ℝ) / (128 * 8388608 : ℕ)) := by
  classical
  -- The fiber size `8388608 = 2^23` is written as a literal throughout this proof. Binding it
  -- with `let` makes every arithmetic side condition such as `2 ^ 30 = 8388608 * 128` an open
  -- term for the kernel, which then cannot use its literal arithmetic.
  let z : F := (g : F) ^ 8388608
  have hz0 : z ≠ 0 := pow_ne_zero 8388608 (Units.ne_zero g)
  have h128 : z ^ 128 = 1 := by
    change ((g : F) ^ 8388608) ^ 128 = 1
    rw [← pow_mul]
    have hp := pow_orderOf_eq_one g
    rw [hg] at hp
    exact congrArg Units.val hp
  have h64 : z ^ 64 = -1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_left ?_
    · rw [← pow_mul]; exact h128
    · intro h1
      have hp : g ^ (8388608 * 64) = 1 :=
        Units.ext (by change (g : F) ^ (8388608 * 64) = 1; rwa [pow_mul])
      have hdvd := orderOf_dvd_of_pow_eq_one hp
      rw [hg] at hdvd
      exact (by decide : ¬(2 ^ 30 ∣ 8388608 * 64 : Prop)) hdvd
  let D := cyclicDomain (M := 128) (s := 8388608) g hg
  let a := cyclicLabels (M := 128) (s := 8388608) (by decide : 0 < 8388608) g hg
  have hlabel (i : Fin 128) : a i = z ^ i.val := by
    change (g : F) ^ (8388608 * i.val) = _; rw [pow_mul]
  have heval (S : Finset (Fin 128)) (i : Fin 128) :
      (locator a S).eval (a i) = ∏ j ∈ S, (z ^ i.val - z ^ j.val) := by
    simp [locator, eval_prod, hlabel]
  -- Pick one representative locator value `rep s k` for each `(s : SlotId, k : Fin 64)`.
  let rep (s : SlotId) (k : Fin 64) : F :=
    if h : ∃ S ∈ slotSet s, prodBucket S = k then
      (locator a h.choose).eval (a (anchor (slotAnchor s)))
    else 0
  have hrep (s : SlotId) (S : Finset (Fin 128)) (hS : S ∈ slotSet s) :
      (locator a S).eval (a (anchor (slotAnchor s))) = rep s (prodBucket S) ∨
      (locator a S).eval (a (anchor (slotAnchor s))) = -rep s (prodBucket S) := by
    have hex : ∃ T ∈ slotSet s, prodBucket T = prodBucket S := ⟨S, hS, rfl⟩
    simp only [rep, dite_eq_left hex]
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [heval, heval]
    have hT := hex.choose_spec.1
    have hbk := congrArg Fin.val hex.choose_spec.2
    have hevS := even_sum_of_mem_slotSet s S hS
    have hevT := even_sum_of_mem_slotSet s hex.choose hT
    have hsum : (∑ j ∈ S, j.val) % 128 = (∑ j ∈ hex.choose, j.val) % 128 := by
      have hbk' : (∑ j ∈ hex.choose, j.val) % 128 / 2 = (∑ j ∈ S, j.val) % 128 / 2 := hbk
      omega
    obtain ⟨hcS, hdS, hsS⟩ := (mem_slotSet_iff s S).mp hS
    obtain ⟨hcT, hdT, hsT⟩ := (mem_slotSet_iff s hex.choose).mp hT
    exact locator_sq_eq_at_anchor z hz0 h64 (slotAnchor s) S hex.choose hdS hdT
      (hcS.trans hcT.symm) hsum (fun lf => (hsS lf).trans (hsT lf).symm)
  -- For `(b : Bool, k : Fin 64)`, define the retained family `G b k`.
  let U := univ.biUnion slotSet
  let hit (b : Bool) (s : SlotId) (S : Finset (Fin 128)) : Prop :=
    S ∈ slotSet s ∧ (w s = 2 ∨ (w s = 1 ∧
      decide ((locator a S).eval (a (anchor (slotAnchor s))) = rep s (prodBucket S)) = b))
  let G (cfg : Bool × Fin 64) : Finset (Finset (Fin 128)) :=
    U.filter fun S => prodBucket S = cfg.2 ∧ ∃ s : SlotId, hit cfg.1 s S
  -- Pointwise Bonferroni inequality over `Bool`:
  -- `1(S ∈ G false) + 1(S ∈ G true) + ordered_pairs(S) ≥ ∑_{s : S ∈ slotSet s} w s`!
  have hpointwise (S : Finset (Fin 128)) :
      (∑ s : SlotId, if S ∈ slotSet s then w s else 0) ≤
      (if ∃ s : SlotId, hit false s S then 1 else 0) +
      (if ∃ s : SlotId, hit true s S then 1 else 0) +
      ∑ s₁ : SlotId, ∑ s₂ : SlotId,
        if s₁ ≠ s₂ ∧ S ∈ slotSet s₁ ∧ S ∈ slotSet s₂ then 1 else 0 := by
    let hits := univ.filter fun s : SlotId => S ∈ slotSet s
    let h2 := hits.filter fun s => w s = 2
    let h1 := hits.filter fun s => w s = 1
    have hsum_w : (∑ s : SlotId, if S ∈ slotSet s then w s else 0) = 2 * h2.card + h1.card := by
      rw [← Finset.sum_filter]
      have hterm (s : SlotId) : w s = (if w s = 2 then 2 else 0) + (if w s = 1 then 1 else 0) := by
        have := hw s; split_ifs <;> omega
      calc
        ∑ s ∈ hits, w s = ∑ s ∈ hits, ((if w s = 2 then 2 else 0) + (if w s = 1 then 1 else 0)) :=
          Finset.sum_congr rfl fun s _ => hterm s
        _ = (∑ s ∈ hits, if w s = 2 then 2 else 0) + (∑ s ∈ hits, if w s = 1 then 1 else 0) :=
          Finset.sum_add_distrib
        _ = 2 * h2.card + h1.card := by
          simp only [h2, h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, one_mul]
    have hpairs :
        (∑ s₁ : SlotId, ∑ s₂ : SlotId,
          if s₁ ≠ s₂ ∧ S ∈ slotSet s₁ ∧ S ∈ slotSet s₂ then 1 else 0) =
        hits.card * (hits.card - 1) := by
      have h1' : (∑ s₁ : SlotId, ∑ s₂ : SlotId,
          if s₁ ≠ s₂ ∧ S ∈ slotSet s₁ ∧ S ∈ slotSet s₂ then 1 else 0) =
          ∑ s₁ ∈ hits, (hits.erase s₁).card := by
        have hstep (s₁ : SlotId) :
            (∑ s₂ : SlotId, if s₁ ≠ s₂ ∧ S ∈ slotSet s₁ ∧ S ∈ slotSet s₂ then 1 else 0) =
            if S ∈ slotSet s₁ then (hits.erase s₁).card else 0 := by
          by_cases hs1 : S ∈ slotSet s₁
          · conv_rhs => simp only [hs1, ↓reduceIte]
            have : (hits.erase s₁) = univ.filter (fun s₂ => s₁ ≠ s₂ ∧ S ∈ slotSet s₁ ∧ S ∈ slotSet s₂) := by
              ext s₂; simp [hits, hs1, ne_comm]
            rw [this, Finset.card_filter]
          · simp [hs1]
        simp_rw [hstep, ← Finset.sum_filter]; rfl
      rw [h1']
      have hc : ∀ s₁ ∈ hits, (hits.erase s₁).card = hits.card - 1 := fun s₁ hs1 =>
        Finset.card_erase_of_mem hs1
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hle_sum : h2.card + h1.card ≤ hits.card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset (filter_subset _ _) (filter_subset _ _))
      · rw [Finset.disjoint_left]; intro s ha hb
        simp only [h2, h1, mem_filter] at ha hb; omega
    rw [hsum_w, hpairs]
    by_cases hr0 : hits.card = 0
    · omega
    by_cases hr1 : hits.card = 1
    · rcases (show h2.card = 1 ∧ h1.card = 0 ∨ h2.card = 0 ∧ h1.card = 1 ∨ h2.card = 0 ∧ h1.card = 0 by omega)
        with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < h2.card)
        simp only [h2, hits, mem_filter, mem_univ, true_and] at hs
        have hf : ∃ s, hit false s S := ⟨s, hs.1, Or.inl hs.2⟩
        have ht : ∃ s, hit true s S := ⟨s, hs.1, Or.inl hs.2⟩
        simp only [hf, ht, ha, hb, ite_true]; omega
      · obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < h1.card)
        simp only [h1, hits, mem_filter, mem_univ, true_and] at hs
        cases hb' : decide ((locator a S).eval (a (anchor (slotAnchor s))) = rep s (prodBucket S))
        · have hf : ∃ s, hit false s S := ⟨s, hs.1, Or.inr ⟨hs.2, hb'⟩⟩
          simp only [hf, ha, hb, ite_true]; omega
        · have ht : ∃ s, hit true s S := ⟨s, hs.1, Or.inr ⟨hs.2, hb'⟩⟩
          simp only [ht, ha, hb, ite_true]; omega
      · omega
    by_cases hr2 : hits.card = 2
    · by_cases hh2 : 0 < h2.card
      · obtain ⟨s, hs⟩ := Finset.card_pos.mp hh2
        simp only [h2, hits, mem_filter, mem_univ, true_and] at hs
        have hf : ∃ s, hit false s S := ⟨s, hs.1, Or.inl hs.2⟩
        have ht : ∃ s, hit true s S := ⟨s, hs.1, Or.inl hs.2⟩
        simp only [hf, ht, ite_true, hr2]
        omega
      · by_cases hh1 : 0 < h1.card
        · obtain ⟨s, hs⟩ := Finset.card_pos.mp hh1
          simp only [h1, hits, mem_filter, mem_univ, true_and] at hs
          cases hb' : decide ((locator a S).eval (a (anchor (slotAnchor s))) = rep s (prodBucket S))
          · have hf : ∃ s, hit false s S := ⟨s, hs.1, Or.inr ⟨hs.2, hb'⟩⟩
            simp only [hf, ite_true, hr2]; omega
          · have ht : ∃ s, hit true s S := ⟨s, hs.1, Or.inr ⟨hs.2, hb'⟩⟩
            simp only [ht, ite_true, hr2]; omega
        · omega
    · -- `hits.card ≥ 3` ⇒ `hits.card * (hits.card - 1) ≥ 2 * hits.card ≥ 2 * h2.card + h1.card`!
      have hge : 2 * hits.card ≤ hits.card * (hits.card - 1) := by
        have h3 : 2 ≤ hits.card - 1 := by omega
        exact (Nat.mul_le_mul_left hits.card h3).trans_eq' (mul_comm _ _)
      omega
  -- Sum `hpointwise` over `S ∈ U` to get `∑ cfg, (G cfg).card + ordered_overlap ≥ ∑ s, w s * (slotSet s).card`.
  have hsum_G :
      ∑ s : SlotId, w s * (slotSet s).card ≤
      (∑ cfg : Bool × Fin 64, (G cfg).card) +
      ∑ s₁ : SlotId, ∑ s₂ : SlotId, if s₁ ≠ s₂ then (slotSet s₁ ∩ slotSet s₂).card else 0 := by
    have hL : (∑ s : SlotId, w s * (slotSet s).card) =
        ∑ S ∈ U, ∑ s : SlotId, if S ∈ slotSet s then w s else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      rw [← Finset.sum_filter]
      have hf : U.filter (fun S => S ∈ slotSet s) = slotSet s := by
        ext S; simp [U]
        exact fun h => ⟨s, h⟩
      rw [hf, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR1 : (∑ cfg : Bool × Fin 64, (G cfg).card) =
        ∑ S ∈ U, ((if ∃ s, hit false s S then 1 else 0) + (if ∃ s, hit true s S then 1 else 0)) := by
      simp_rw [G, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro S _
      rw [Fintype.sum_prod_type]
      have hb (b : Bool) :
          (∑ k : Fin 64, if prodBucket S = k ∧ ∃ s, hit b s S then 1 else 0) =
            if ∃ s, hit b s S then 1 else 0 := by
        by_cases hhit : ∃ s, hit b s S
        · simp [hhit]
        · simp [hhit]
      rw [Fintype.sum_bool, hb, hb, add_comm]
    have hR2 :
        (∑ s₁ : SlotId, ∑ s₂ : SlotId, if s₁ ≠ s₂ then (slotSet s₁ ∩ slotSet s₂).card else 0) =
        ∑ S ∈ U, ∑ s₁ : SlotId, ∑ s₂ : SlotId,
          if s₁ ≠ s₂ ∧ S ∈ slotSet s₁ ∧ S ∈ slotSet s₂ then 1 else 0 :=
      sum_inter_card_eq_biUnion slotSet
    rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S _ => hpointwise S
  -- Pigeonhole on `cfg : Bool × Fin 64` (`card = 128`)!
  have hex_cfg : ∃ cfg : Bool × Fin 64, B < (G cfg).card := by
    by_contra! hle
    have h1 : ∑ cfg : Bool × Fin 64, (G cfg).card ≤ 128 * B := by
      calc ∑ cfg : Bool × Fin 64, (G cfg).card ≤ ∑ _ : Bool × Fin 64, B := Finset.sum_le_sum fun c _ => hle c
        _ = 128 * B := by simp
    have hov := total_ordered_overlap_le
    have hlt := lt_of_lt_of_le hbudget (hsum_G.trans (Nat.add_le_add h1 hov))
    exact Nat.lt_irrefl _ hlt
  obtain ⟨⟨b0, k0⟩, hpop⟩ := hex_cfg
  -- Build the 16 anchor palettes `K : Fin 128 → Finset F` (supported on `reserve`).
  let tile (s : SlotId) : Finset F :=
    if w s = 2 then {rep s k0, -rep s k0}
    else if w s = 1 then {if b0 then rep s k0 else -rep s k0}
    else ∅
  have htile_card (s : SlotId) : (tile s).card ≤ w s := by
    by_cases h2 : w s = 2
    · simp only [tile, h2, ite_true]; exact Finset.card_le_two
    · by_cases h1 : w s = 1
      · simp [tile, h1]
      · simp [tile, h2, h1]
  let K (i : Fin 128) : Finset F :=
    (univ.filter fun s : SlotId => anchor (slotAnchor s) = i).biUnion tile
  have hK_empty (i : Fin 128) (hi : i ∉ ListCongruenceEighthDP.reserve) : K i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨s, hs, _⟩ := mem_biUnion.mp hv
    exact hi ((mem_reserve_iff i).mpr ⟨slotAnchor s, (mem_filter.mp hs).2⟩)
  have hK_card_anchor (a0 : Fin 16) :
      (K (anchor a0)).card ≤ ∑ s : SlotId, if slotAnchor s = a0 then w s else 0 := by
    calc
      (K (anchor a0)).card
        ≤ ∑ s ∈ univ.filter (fun s : SlotId => anchor (slotAnchor s) = anchor a0), (tile s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ univ.filter (fun s : SlotId => anchor (slotAnchor s) = anchor a0), w s :=
          Finset.sum_le_sum fun s _ => htile_card s
      _ = ∑ s : SlotId, if slotAnchor s = a0 then w s else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro s _
          have : (anchor (slotAnchor s) = anchor a0) ↔ slotAnchor s = a0 := anchor_injective.eq_iff
          simp [this]
  have hK_cap (i : Fin 128) : (K i).card * gain ≤ 8388608 := by
    by_cases hi : i ∈ ListCongruenceEighthDP.reserve
    · obtain ⟨a0, rfl⟩ := (mem_reserve_iff i).mp hi
      exact (Nat.mul_le_mul_right gain (hK_card_anchor a0)).trans (hcap a0)
    · simp [hK_empty i hi]
  have hK_total : (∑ i ∈ ListCongruenceEighthDP.reserve, (K i).card * gain) + (8388608 - 1) ≤
      ListCongruenceEighthDP.reserve.card * 8388608 := by
    have hres_img : ListCongruenceEighthDP.reserve = univ.image anchor := by
      ext i; simp [mem_reserve_iff]
    rw [reserve_card]
    have hsum_le : ∑ i ∈ ListCongruenceEighthDP.reserve, (K i).card * gain ≤ (∑ s : SlotId, w s) * gain := by
      rw [hres_img, Finset.sum_image (fun x _ y _ h => anchor_injective h), ← Finset.sum_mul]
      apply Nat.mul_le_mul_right gain
      calc
        ∑ a0 : Fin 16, (K (anchor a0)).card
          ≤ ∑ a0 : Fin 16, ∑ s : SlotId, if slotAnchor s = a0 then w s else 0 :=
            Finset.sum_le_sum fun a0 _ => hK_card_anchor a0
        _ = ∑ s : SlotId, ∑ a0 : Fin 16, if slotAnchor s = a0 then w s else 0 := Finset.sum_comm
        _ = ∑ s : SlotId, w s := Finset.sum_congr rfl fun s _ => by simp
    exact (Nat.add_le_add_right hsum_le (8388608 - 1)).trans htotal
  -- Apply `locator_list_lower_many` on `family := G (b0, k0)`!
  let c : F := (-1 : F) ^ 17 * z ^ (2 * k0.val)
  have hshape (S : Finset (Fin 128)) (hS : S ∈ G (b0, k0)) :
      S.card = 16 + 1 ∧ Disjoint S ListCongruenceEighthDP.reserve := by
    obtain ⟨_, s, hs, _⟩ := (mem_filter.mp hS).2
    obtain ⟨hc, hd, _⟩ := (mem_slotSet_iff s S).mp hs
    exact ⟨hc, hd⟩
  have hconst (S : Finset (Fin 128)) (hS : S ∈ G (b0, k0)) : (locator a S).eval 0 = c := by
    obtain ⟨hU, hbk, s, hs, _⟩ := mem_filter.mp hS
    have hev := even_sum_of_mem_slotSet s S hs
    have hcard := ((mem_slotSet_iff s S).mp hs).1
    have hres : (∑ j ∈ S, j.val) % 128 = 2 * k0.val := by
      have := congrArg Fin.val hbk
      simp only [prodBucket] at this; omega
    have hpow (n : ℕ) : z ^ n = z ^ (n % 128) := by
      conv_lhs => rw [← Nat.div_add_mod n 128, pow_add, pow_mul, h128, one_pow, one_mul]
    simp only [locator, eval_prod, eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg,
      hcard, hlabel, Finset.prod_pow_eq_pow_sum, c]
    rw [hpow (∑ j ∈ S, j.val), hres]
  have hanchor (S : Finset (Fin 128)) (hS : S ∈ G (b0, k0)) :
      ∃ i ∈ ListCongruenceEighthDP.reserve, (locator a S).eval (a i) ∈ K i := by
    obtain ⟨_, hbk, s, hs, hw_or⟩ := mem_filter.mp hS
    refine ⟨anchor (slotAnchor s), (mem_reserve_iff _).mpr ⟨slotAnchor s, rfl⟩,
      mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, rfl⟩, ?_⟩⟩
    have hposs := hrep s S hs
    rw [hbk] at hposs
    rcases hw_or with h2 | ⟨h1, hsign⟩
    · simp only [tile, h2, ite_true, mem_insert, mem_singleton]
      exact hposs
    · simp only [tile, h1, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, mem_singleton]
      rw [hbk] at hsign
      dsimp only at hsign hposs
      cases b0 with
      | true =>
        simp only [↓reduceIte]
        exact of_decide_eq_true hsign
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne := of_decide_eq_false hsign
        exact hposs.resolve_left hne
  have hlower := locator_list_lower_many D a (fun i => Units.ne_zero (g ^ (8388608 * i.val)))
    (cyclicDomain_pow (M := 128) (by decide : 0 < 8388608) g hg)
    ListCongruenceEighthDP.reserve K hK_empty
    (G (b0, k0)) c 16 gain (by omega) hshape hconst hanchor
    (fun i => by rw [Fintype.card_fin]; exact hK_cap i)
    (by rw [Fintype.card_fin]; exact hK_total)
  have hpop' : (B : ℕ∞) < (G (b0, k0)).card := by exact_mod_cast hpop
  let repW (x : F) : Fin width → F := fun _ => x
  have hrepW : Function.Injective repW := fun x y he => congrFun he ⟨0, hwidth⟩
  apply lt_of_lt_of_le _ (Lambda_le_of_injective_comp (e := repW) hrepW
    (C := (ReedSolomon.code D (16 * 8388608) : Set (Fin 128 × Fin 8388608 → F)))
    (D := interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code D (16 * 8388608) : Set (Fin 128 × Fin 8388608 → F)))
    (fun _ hC _ => hC) _)
  simpa only [Fintype.card_prod, Fintype.card_fin] using hpop'.trans_le hlower

/-! ## Explicit weight vectors for `p₁` (`920,649,729`) and `p₂` (`921,814,814`) -/

/-- Weight vector for `p₁`: 16×`W₃₂` (2 slots each) + 8×`W₃₀` (2 slots each) + 6×`W₃₄` (2 slots each)
= 60 slots total, max 4 per anchor, giving `g = 2,097,152` and **`920,649,729` errors**. -/
def weightsP1 : SlotId → ℕ
  | .w32 _ => 2
  | .w30 _ idx => if idx.val = 0 then 2 else 0
  | .w34 k idx => if k.val < 6 ∧ idx.val = 0 then 2 else 0

/-- Weight vector for `p₂`: 16×`W₃₂` (2 slots each) + 8×`W₃₀` (7 slots each: `2+2+2+1`) +
8×`W₃₄` (7 anchors with 6 slots `2+2+2+0` and 1 anchor with 5 slots `2+2+1+0`)
= 135 slots total, max 9 per anchor, giving `g = 932,067` and **`921,814,814` errors**. -/
def weightsP2 : SlotId → ℕ
  | .w32 _ => 2
  | .w30 _ idx => if idx.val < 3 then 2 else 1
  | .w34 k idx =>
    if k.val < 7 then (if idx.val < 3 then 2 else 0)
    else (if idx.val < 2 then 2 else if idx.val = 2 then 1 else 0)

private theorem p1_checks :
    (∀ s, weightsP1 s ≤ 2) ∧
    (∀ a : Fin 16, (∑ s : SlotId, if slotAnchor s = a then weightsP1 s else 0) * 2097152 ≤ 8388608) ∧
    (∑ s : SlotId, weightsP1 s) * 2097152 + (8388608 - 1) ≤ 16 * 8388608 ∧
    128 * 1111144351 + 2 * (318821152 + 479432768 + 492664000) <
      ∑ s : SlotId, weightsP1 s *
        (match s with | .w32 _ => 2967470080 | .w30 _ _ => 1794637824 | .w34 _ _ => 1761255424) ∧
    128 * 8388608 - (17 * 8388608 + (8388608 - 1) + 2097152) = 920649729 := by
  decide +kernel

private theorem p2_checks :
    (∀ s, weightsP2 s ≤ 2) ∧
    (∀ a : Fin 16, (∑ s : SlotId, if slotAnchor s = a then weightsP2 s else 0) * 932067 ≤ 8388608) ∧
    (∑ s : SlotId, weightsP2 s) * 932067 + (8388608 - 1) ≤ 16 * 8388608 ∧
    128 * 2153561951 + 2 * (318821152 + 479432768 + 492664000) <
      ∑ s : SlotId, weightsP2 s *
        (match s with | .w32 _ => 2967470080 | .w30 _ _ => 1794637824 | .w34 _ _ => 1761255424) ∧
    128 * 8388608 - (17 * 8388608 + (8388608 - 1) + 932067) = 921814814 := by
  decide +kernel

/-- Cyclic-domain rate-1/8 over-budget ball for budgets `B < 1,111,144,352` (covers `p₁`):
**`920,649,729` errors**, in every field with a unit of order `2^30`, at every width `m ≥ 1`. -/
theorem universal_cyclic_eighth_p1 {F : Type} [Field F] [DecidableEq F]
    (g : Fˣ) (hg : orderOf g = 2 ^ 30) (B width : ℕ) (hw : 0 < width)
    (hB : B < 1111144352) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (cyclicDomain (M := 128) (s := 8388608) g hg) (2 ^ 27) :
        Set (Fin 128 × Fin 8388608 → F)))
      ((920649729 : ℝ) / (2 ^ 30 : ℕ)) := by
  obtain ⟨hw1, hcap, htot, hbud, herr⟩ := p1_checks
  have hbud' : 128 * B + 2 * (318821152 + 479432768 + 492664000) <
      ∑ s : SlotId, weightsP1 s * (slotSet s).card := by
    simp_rw [card_slotSet]; omega
  have hmain := cyclic_eighth_list_lower g hg weightsP1 hw1 2097152 B width hw hcap htot hbud'
  rw [herr] at hmain
  simpa only [Nat.cast_ofNat, show (16 * 8388608 : ℕ) = 2 ^ 27 by decide,
    show (128 * 8388608 : ℕ) = 2 ^ 30 by decide] using hmain

/-- Cyclic-domain rate-1/8 over-budget ball for budgets `B < 2,153,561,952` (covers `p₂`):
**`921,814,814` errors**, in every field with a unit of order `2^30`, at every width `m ≥ 1`. -/
theorem universal_cyclic_eighth_p2 {F : Type} [Field F] [DecidableEq F]
    (g : Fˣ) (hg : orderOf g = 2 ^ 30) (B width : ℕ) (hw : 0 < width)
    (hB : B < 2153561952) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (cyclicDomain (M := 128) (s := 8388608) g hg) (2 ^ 27) :
        Set (Fin 128 × Fin 8388608 → F)))
      ((921814814 : ℝ) / (2 ^ 30 : ℕ)) := by
  obtain ⟨hw2, hcap, htot, hbud, herr⟩ := p2_checks
  have hbud' : 128 * B + 2 * (318821152 + 479432768 + 492664000) <
      ∑ s : SlotId, weightsP2 s * (slotSet s).card := by
    simp_rw [card_slotSet]; omega
  have hmain := cyclic_eighth_list_lower g hg weightsP2 hw2 932067 B width hw hcap htot hbud'
  rw [herr] at hmain
  simpa only [Nat.cast_ofNat, show (16 * 8388608 : ℕ) = 2 ^ 27 by decide,
    show (128 * 8388608 : ℕ) = 2 ^ 30 by decide] using hmain

/-- Smooth-coset rate-1/8 over-budget ball for `B < 1,111,144,352` (`920,649,729` errors). -/
theorem smooth_eighth_p1 {F I : Type} [Field F] [DecidableEq F] [Finite F] [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (B width : ℕ) (hw : 0 < width) (hB : B < 1111144352) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code D (2 ^ 27) : Set (I → F)))
      ((920649729 : ℝ) / (2 ^ 30 : ℕ)) := by
  classical
  obtain ⟨sites, hsite⟩ := coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let : Fintype H := Fintype.ofEquiv I sites
  have hc : Nat.card H = 2 ^ 30 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr sites, hn]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have ho : orderOf g = 2 ^ 30 := hg.trans hc
  have hu : orderOf g.val = 2 ^ 30 := (orderOf_injective H.subtype Subtype.val_injective g).trans ho
  let A := Fin 128 × Fin 8388608
  let idx : A ≃ Fin (8388608 * 128) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let point (j : A) : H := g ^ (idx j).val
  let powers : A ≃ H := Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun j t he => idx.injective (Fin.ext ((IsPrimitiveRoot.iff_orderOf.mpr ho).pow_inj
      (idx j).isLt (idx t).isLt he)), by rw [← Nat.card_eq_fintype_card (α := H), hc]
                                         simp only [A, Fintype.card_prod, Fintype.card_fin]; decide⟩)
  let e := sites.trans powers.symm
  have scale (j : I) :
      D j = (ReedSolomon.Smooth.a D : F) * cyclicDomain (M := 128) (s := 8388608) g.val hu (e j) := by
    rw [hsite]
    apply congrArg (_ * ·)
    have h : sites j = point (e j) := (powers.apply_symm_apply (sites j)).symm
    exact congrArg (fun x : H => ((x : Fˣ) : F)) h
  exact (universal_cyclic_eighth_p1 g.val hu B width hw hB).trans_le
    (list_le_of_scale e (ReedSolomon.Smooth.a D) scale _ _ _)

/-- Smooth-coset rate-1/8 over-budget ball for `B < 2,153,561,952` (`921,814,814` errors). -/
theorem smooth_eighth_p2 {F I : Type} [Field F] [DecidableEq F] [Finite F] [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (B width : ℕ) (hw : 0 < width) (hB : B < 2153561952) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code D (2 ^ 27) : Set (I → F)))
      ((921814814 : ℝ) / (2 ^ 30 : ℕ)) := by
  classical
  obtain ⟨sites, hsite⟩ := coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let : Fintype H := Fintype.ofEquiv I sites
  have hc : Nat.card H = 2 ^ 30 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr sites, hn]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have ho : orderOf g = 2 ^ 30 := hg.trans hc
  have hu : orderOf g.val = 2 ^ 30 := (orderOf_injective H.subtype Subtype.val_injective g).trans ho
  let A := Fin 128 × Fin 8388608
  let idx : A ≃ Fin (8388608 * 128) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let point (j : A) : H := g ^ (idx j).val
  let powers : A ≃ H := Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun j t he => idx.injective (Fin.ext ((IsPrimitiveRoot.iff_orderOf.mpr ho).pow_inj
      (idx j).isLt (idx t).isLt he)), by rw [← Nat.card_eq_fintype_card (α := H), hc]
                                         simp only [A, Fintype.card_prod, Fintype.card_fin]; decide⟩)
  let e := sites.trans powers.symm
  have scale (j : I) :
      D j = (ReedSolomon.Smooth.a D : F) * cyclicDomain (M := 128) (s := 8388608) g.val hu (e j) := by
    rw [hsite]
    apply congrArg (_ * ·)
    have h : sites j = point (e j) := (powers.apply_symm_apply (sites j)).symm
    exact congrArg (fun x : H => ((x : Fˣ) : F)) h
  exact (universal_cyclic_eighth_p2 g.val hu B width hw hB).trans_le
    (list_le_of_scale e (ReedSolomon.Smooth.a D) scale _ _ _)

/-! ## Designated-prime specializations (`p₁` and `p₂`) -/

namespace First
open ArkLib.ProximityGap.PrizeShapePrimeP30
local instance : Fact P.Prime := ⟨prime_P⟩

def generator : (ZMod P)ˣ := Units.mk0 g (by decide)
theorem order : orderOf generator = 2 ^ 30 := by rw [← orderOf_units]; exact orderOf_g

/-- The first designated prime `p₁` has at least `1,111,144,352 > P / 2^128` distinct
rate-1/8 codewords in a closed ball of **`920,649,729` errors** at every positive width. -/
theorem over_budget (width : ℕ) (hw : 0 < width) :
    ((P / 2 ^ 128 : ℕ) : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (cyclicDomain (M := 128) (s := 8388608) generator order) (2 ^ 27) :
        Set (Fin 128 × Fin 8388608 → ZMod P)))
      ((920649729 : ℝ) / (2 ^ 30 : ℕ)) :=
  universal_cyclic_eighth_p1 generator order (P / 2 ^ 128) width hw (by decide)
end First

namespace Second
open ArkLib.ProximityGap.PrizeShapePrimeP30Second
local instance : Fact P.Prime := ⟨prime_P⟩

def generator : (ZMod P)ˣ := Units.mk0 g (by decide)
theorem order : orderOf generator = 2 ^ 30 := by rw [← orderOf_units]; exact orderOf_g

/-- The second designated prime `p₂` has at least `2,153,561,952 > P / 2^128` distinct
rate-1/8 codewords in a closed ball of **`921,814,814` errors** at every positive width. -/
theorem over_budget (width : ℕ) (hw : 0 < width) :
    ((P / 2 ^ 128 : ℕ) : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (cyclicDomain (M := 128) (s := 8388608) generator order) (2 ^ 27) :
        Set (Fin 128 × Fin 8388608 → ZMod P)))
      ((921814814 : ℝ) / (2 ^ 30 : ℕ)) :=
  universal_cyclic_eighth_p2 generator order (P / 2 ^ 128) width hw (by decide)
end Second

#print axioms universal_cyclic_eighth_p1
#print axioms universal_cyclic_eighth_p2
#print axioms smooth_eighth_p1
#print axioms smooth_eighth_p2
#print axioms First.over_budget
#print axioms Second.over_budget
end ProximityGap.ListCongruenceEighthR16
