/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TwoAnchorListWitness
import ArkLib.Research.ProximityGap.Frontier.SmoothDomainMcaEquivalence
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second
import ArkLib.ToMathlib.InformationTheory.Hamming

/-!
# A 16-anchor certificate for the rate-sixteenth list

The finite input to the lift is a family of nine-subsets of the quotient,
the allowed locator values at the anchors and the incidence histogram.
The actual enumeration of these data is external to Lean. This module
checks the overlap correction, allocation and the implication for the
canonical interleaved list on every supplied smooth coset.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.AdjacentAnchorList
open Finset Code TwoAnchorListWitness ReservedFiberList SmoothDomainMcaEquivalence

/-- Incidences before correcting for multiple serving anchors. -/
structure Allocation where
  bins : List ℕ
  gain : ℕ
  perFibre : ℕ
  total : ℕ
  individual : perFibre * gain ≤ 8388608
  combined : total * gain + (8388608 - 1) ≤ 16 * 8388608

def Allocation.number (r : Allocation) : ℕ :=
  ∑ j ∈ range 17, r.bins[j]?.getD 0 / j

def Allocation.errors (r : Allocation) : ℕ :=
  1073741824 - (9 * 8388608 + (8388608 - 1) + r.gain)

def first : Allocation where
  bins :=
    [0, 956844620, 216824424, 50179308, 21813772, 7643600, 3430764, 1407364,
     911704, 430056, 269680, 120692, 76752, 30784, 25088, 6120, 5888]
  gain := 14
  perFibre := 599186
  total := 8987792
  individual := by decide
  combined := by decide

def second : Allocation where
  bins :=
    [0, 1843302220, 571718008, 162635460, 65373576, 27491140, 14979072, 7907004,
     4643480, 2276928, 1367200, 748924, 468408, 225472, 132552, 40080, 18880]
  gain := 5
  perFibre := 1602185
  total := 25165824
  individual := by decide
  combined := by decide

theorem histogram : first.number = 1089949296 ∧ second.number = 2209948679 := by
  norm_num [Allocation.number, first, second, sum_range_succ]

/-- Count a support with j chosen labels only once, even for j = 16. -/
theorem distinct_count (r : Allocation) {α I : Type} [DecidableEq I]
    (s : Finset α) (reserve : Finset I) (hits : α → Finset I)
    (hr : reserve.card = 16) (hs : ∀ x ∈ s, (hits x).Nonempty ∧ hits x ⊆ reserve)
    (counts : ∀ j ∈ range 17,
      (∑ i ∈ reserve, (s.filter fun x => (hits x).card = j ∧ i ∈ hits x).card) =
        r.bins[j]?.getD 0) :
    s.card = r.number := by
  classical
  have he (j : ℕ) (hj : j ∈ range 17) :
      (s.filter fun x => (hits x).card = j).card = r.bins[j]?.getD 0 / j := by
    let T := s.filter fun x => (hits x).card = j
    have hmul : r.bins[j]?.getD 0 = T.card * j := by
      rw [← counts j hj]
      calc
        _ = ∑ i ∈ reserve, (T.filter fun x => i ∈ hits x).card := by
          simp only [T, filter_filter]
        _ = ∑ x ∈ T, (reserve.filter fun i => i ∈ hits x).card := by
          simp only [card_filter]
          rw [sum_comm]
        _ = ∑ _x ∈ T, j := by
          apply sum_congr rfl
          intro x hx
          obtain ⟨hxs,hxj⟩ := mem_filter.mp hx
          have hsub := (hs x hxs).2
          have hset : (reserve.filter fun i => i ∈ hits x) = hits x := by
            ext i
            exact mem_filter.trans ⟨And.right, fun h => ⟨hsub h,h⟩⟩
          rw [hset,hxj]
        _ = _ := by simp
    by_cases h : j = 0
    · subst j
      have hz : T = ∅ := eq_empty_of_forall_notMem fun x hx =>
        (card_pos.mpr (hs x (mem_filter.mp hx).1).1).ne' (mem_filter.mp hx).2
      change T.card = _
      rw [hz, card_empty, Nat.div_zero]
    · rw [hmul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h)]
  unfold Allocation.number
  refine (card_eq_sum_card_fiberwise (f := fun x => (hits x).card) (t := range 17)
    (s := s) ?_).trans (sum_congr rfl he)
  intro x hx
  apply mem_range.mpr
  change (hits x).card < 17
  have := card_le_card (hs x hx).2
  omega

/-- Both incidence budgets fit, including the common roots. -/
theorem capacity :
    (8 : ℕ) * 599186 + 4 * 531183 + 4 * 517393 = first.total ∧
    (8 : ℕ) * 1602185 + 4 * 1551688 + 4 * 1535398 = second.total ∧
    first.errors = 989855731 ∧ second.errors = 989855740 ∧
    1089949296 = ArkLib.ProximityGap.PrizeShapePrimeP30.P / 2 ^ 128 + 16207472 ∧
    2209948679 = ArkLib.ProximityGap.PrizeShapePrimeP30Second.P / 2 ^ 128 + 62465031 := by
  decide +kernel

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

/-- Finite quotient data checked by the accompanying program. -/
structure Certificate (r : Allocation) [DecidableEq I] (a : I ↪ F) where
  reserve : Finset I
  palette : I → Finset F
  family : Finset (Finset I)
  c : F
  hits : Finset I → Finset I
  anchors : reserve.card = 16
  empty : ∀ i ∉ reserve, palette i = ∅
  shape : ∀ S ∈ family, S.card = 9 ∧ Disjoint S reserve
  constant : ∀ S ∈ family, (locator a S).eval 0 = c
  serves : ∀ S ∈ family, (hits S).Nonempty ∧ hits S ⊆ reserve
  values : ∀ S ∈ family, ∀ i ∈ hits S, (locator a S).eval (a i) ∈ palette i
  perAnchor : ∀ i, (palette i).card ≤ r.perFibre
  total : ∑ i ∈ reserve, (palette i).card ≤ r.total
  counts : ∀ j ∈ range 17,
    (∑ i ∈ reserve, (family.filter fun S => (hits S).card = j ∧ i ∈ hits S).card) =
      r.bins[j]?.getD 0

/-- The finite certificate gives the actual list count at the advertised
radius, at any positive width. -/
theorem list_at_radius {r : Allocation} [DecidableEq I] [Nonempty J] (hI : Fintype.card I = 128)
    (hJ : Fintype.card J = 8388608) (D : I × J ↪ F) (a : I ↪ F)
    (ha : ∀ i, a i ≠ 0) (hpowers : ∀ x, D x ^ Fintype.card J = a x.1)
    (cert : Certificate r a) (width : ℕ) (hw : 0 < width) :
    (r.number : ℕ∞) ≤ Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code D 67108864 : Set (I × J → F))) ((r.errors : ℝ) / 1073741824) := by
  classical
  have count := distinct_count r cert.family cert.reserve cert.hits cert.anchors
    cert.serves cert.counts
  have cap (i : I) : (cert.palette i).card * r.gain ≤ Fintype.card J := by
    rw [hJ]
    exact (Nat.mul_le_mul_right _ (cert.perAnchor i)).trans r.individual
  have total : (∑ i ∈ cert.reserve, (cert.palette i).card * r.gain) + (Fintype.card J - 1) ≤
      cert.reserve.card * Fintype.card J := by
    rw [← sum_mul, cert.anchors]
    rw [hJ]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ cert.total) _).trans r.combined
  have supplied : ∀ S ∈ cert.family, ∃ i ∈ cert.reserve,
      (locator a S).eval (a i) ∈ cert.palette i := by
    intro S hS
    obtain ⟨i,hi⟩ := (cert.serves S hS).1
    exact ⟨i,(cert.serves S hS).2 hi,cert.values S hS i hi⟩
  have raw := locator_list_lower_many D a ha hpowers cert.reserve cert.palette cert.empty
    cert.family cert.c 8 r.gain (by decide) cert.shape cert.constant supplied cap total
  rw [count, Fintype.card_prod,hI,hJ] at raw
  let rep (x : F) : Fin width → F := fun _ => x
  have hrp : Function.Injective rep := fun _ _ he => congrFun he ⟨0,hw⟩
  refine le_trans ?_ (Lambda_le_of_injective_comp (e := rep) hrp
    (C := (ReedSolomon.code D 67108864 : Set (I × J → F)))
    (D := interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code D 67108864 : Set (I × J → F))) (fun _ hc _ => hc) _)
  rw [show (128 : ℕ) * 8388608 = 1073741824 by decide,
      show (8 : ℕ) * 8388608 = 67108864 by decide,
      show (8 + 1 : ℕ) * 8388608 = 9 * 8388608 by decide, Nat.cast_ofNat] at raw
  exact raw

/-- Transport the list along an arbitrary reindexing and unit scaling of the sites. -/
private theorem transfer (r : Allocation) (D : I ↪ F) (E : J ↪ F)
    (e : I ≃ J) (a : Fˣ) (he : ∀ i, D i = (a : F) * E (e i)) (width : ℕ) :
    Lambda (interleavedCodeSet (κ := Fin width) (ReedSolomon.code E 67108864 :
        Set (J → F))) ((r.errors : ℝ) / 1073741824) ≤
    Lambda (interleavedCodeSet (κ := Fin width) (ReedSolomon.code D 67108864 :
        Set (I → F))) ((r.errors : ℝ) / 1073741824) := by
  classical
  let move (w : J → Fin width → F) : I → Fin width → F := w ∘ e
  have hi : Function.Injective move := fun _ _ h => funext fun j => by
    simpa [move] using congrFun h (e.symm j)
  apply Lambda_le_iff_forall_encard_le.mpr
  intro center
  apply le_trans _ (encard_closeCodewordsRel_le_Lambda _ _ (move center))
  rw [← hi.injOn.encard_image]
  apply Set.encard_mono
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨hc,hd⟩ := mem_closeCodewordsRel_iff.mp hw
  apply mem_closeCodewordsRel_iff.mpr
  refine ⟨fun j => mem_code_scale e a he (hc j), ?_⟩
  simpa only [relHammingDist_coe, move, hammingDist_comp_equiv, Fintype.card_congr e] using hd

/-- Given the finite quotient certificate at each generator, the lower
bound holds for every smooth coset, in every positive width. -/
theorem smooth_bound {r : Allocation} [DecidableEq F] [Finite F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (width : ℕ) (hw : 0 < width)
    (data : ∀ g : Fˣ, ∀ hg : orderOf g = 8388608 * 128,
      Nonempty (Certificate r (cyclicLabels (M := 128) (s := 8388608) (by decide) g hg))) :
    (r.number : ℕ∞) ≤ Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code D 67108864 : Set (I → F))) ((r.errors : ℝ) / 1073741824) := by
  classical
  obtain ⟨sites,hsite⟩ := coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let : Fintype H := Fintype.ofEquiv I sites
  have hc : Nat.card H = 2 ^ 30 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr sites, hn]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have ho : orderOf g = 8388608 * 128 := hg.trans hc
  have hu : orderOf g.val = 8388608 * 128 :=
    (orderOf_injective H.subtype Subtype.val_injective g).trans ho
  let A := Fin 128 × Fin 8388608
  let idx : A ≃ Fin (8388608 * 128) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let point (j : A) : H := g ^ (idx j).val
  let powers : A ≃ H := Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun j t he => idx.injective (Fin.ext ((IsPrimitiveRoot.iff_orderOf.mpr ho).pow_inj
      (idx j).isLt (idx t).isLt he)), by
        rw [← Nat.card_eq_fintype_card (α := H), hc]
        simp only [A, Fintype.card_prod, Fintype.card_fin]
        decide⟩)
  let e := sites.trans powers.symm
  let E := cyclicDomain (M := 128) (s := 8388608) g.val hu
  let a := cyclicLabels (M := 128) (s := 8388608) (by decide) g.val hu
  have scale (j : I) : D j = (ReedSolomon.Smooth.a D : F) * E (e j) := by
    rw [hsite]
    apply congrArg (_ * ·)
    have h : sites j = point (e j) := (powers.apply_symm_apply (sites j)).symm
    exact congrArg (fun x : H => ((x : Fˣ) : F)) h
  obtain ⟨cert⟩ := data g.val hu
  have nz : ∀ i, a i ≠ 0 := fun i => Units.ne_zero (g.val ^ (8388608 * i.val))
  exact (list_at_radius (Fintype.card_fin _) (Fintype.card_fin _) E a nz
    (cyclicDomain_pow (by decide) g.val hu) cert width hw).trans
    (transfer r D E e _ scale width)

/-- At the first named field size, the resulting interleaved list
strictly exceeds the 128-bit integer budget. The quotient witness
remains an explicit finite input, as in the scalar lift. -/
theorem first_prime_failure [DecidableEq F] [Fintype F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (hq : Fintype.card F = ArkLib.ProximityGap.PrizeShapePrimeP30.P)
    (width : ℕ) (hw : 0 < width)
    (data : ∀ g : Fˣ, ∀ hg : orderOf g = 8388608 * 128,
      Nonempty (Certificate first (cyclicLabels (M := 128) (s := 8388608) (by decide) g hg))) :
    ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (interleavedCodeSet (κ := Fin width) (ReedSolomon.code D 67108864 :
        Set (I → F))) ((989855731 : ℝ) / 1073741824) := by
  have h := smooth_bound D hn width hw data
  rw [histogram.1] at h
  apply lt_of_lt_of_le _ h
  rw [hq, ArkLib.ProximityGap.PrizeShapePrimeP30.P_div_two_pow_128]
  norm_num

/-- At the second named field size, the resulting interleaved list
strictly exceeds the 128-bit integer budget. The quotient witness
remains an explicit finite input, as in the scalar lift. -/
theorem second_prime_failure [DecidableEq F] [Fintype F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (hq : Fintype.card F = ArkLib.ProximityGap.PrizeShapePrimeP30Second.P)
    (width : ℕ) (hw : 0 < width)
    (data : ∀ g : Fˣ, ∀ hg : orderOf g = 8388608 * 128,
      Nonempty (Certificate second (cyclicLabels (M := 128) (s := 8388608) (by decide) g hg))) :
    ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (interleavedCodeSet (κ := Fin width) (ReedSolomon.code D 67108864 :
        Set (I → F))) ((989855740 : ℝ) / 1073741824) := by
  have h := smooth_bound D hn width hw data
  rw [histogram.2] at h
  apply lt_of_lt_of_le _ h
  rw [hq, ArkLib.ProximityGap.PrizeShapePrimeP30Second.P_div_two_pow_128]
  norm_num

#print axioms second_prime_failure
#print axioms first_prime_failure
#print axioms smooth_bound
#print axioms histogram
#print axioms distinct_count
#print axioms capacity
#print axioms list_at_radius
end ProximityGap.AdjacentAnchorList
