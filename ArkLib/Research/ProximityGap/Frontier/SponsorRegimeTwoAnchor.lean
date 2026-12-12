/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TwoAnchorListWitness
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ListDecodability.SymbolMap
import ArkLib.ToMathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-! # One full anchor plus one partial anchor: summed agreement gains

`TwoAnchorListWitness.locator_list_lower` and `ListCongruenceEighthR16.locator_list_lower_many`
give every listed word the sites of one slot. Here a word gains at two reserved fibers at once:
the whole fiber over the anchor `p`, where every member has the same locator value `v`, and
`g` sites of the fiber over `q`, where the member's locator value lies in a palette `K` with
`|K| g ≤ h`. A third reserved fiber `r` carries the `h - 1` common roots. The closed ball of
radius `n - ((b+1) h + (h-1) + h + g)` errors then contains every member as a distinct codeword
of `RS[D, b h]`.
-/

namespace ProximityGap.SponsorRegimeTwoAnchor

open Finset Polynomial Code

section Lifting
variable {I J F A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]

omit [Fintype J] [Field F] in
/-- Fiber splitting (the construction of `ListCongruenceEighthR16.split_fiber`). -/
theorem split_fiber [DecidableEq F] (sites : Finset J) (modes : Finset A) (g : ℕ)
    (base : J → F) (pattern : A → J → F) (hcap : modes.card * g ≤ sites.card) :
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

open TwoAnchorListWitness in
/-- **Summed two-anchor lift.** Every member of `family` has `b + 1` roots outside the three
reserved fibers `p, q, r`, the common constant `c`, the common value `v` at `a p`, and its value
at `a q` in the palette `K`, with `|K| g ≤ h`. Then all members are distinct codewords of
`RS[D, b h]` in one closed ball of radius `n - ((b+1) h + (h-1) + h + g)` errors. -/
theorem locator_list_lower_pq [Nonempty J] (D : I × J ↪ F) (a : I ↪ F) (ha : ∀ i, a i ≠ 0)
    (hpowers : ∀ x, D x ^ Fintype.card J = a x.1)
    (p q r : I) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (v : F) (K : Finset F) (family : Finset (Finset I)) (c : F) (b g : ℕ) (hb : 0 < b)
    (hS : ∀ S ∈ family, S.card = b + 1 ∧ p ∉ S ∧ q ∉ S ∧ r ∉ S)
    (hconst : ∀ S ∈ family, (locator a S).eval 0 = c)
    (hp : ∀ S ∈ family, (locator a S).eval (a p) = v)
    (hq : ∀ S ∈ family, (locator a S).eval (a q) ∈ K)
    (cap : K.card * g ≤ Fintype.card J) :
    (family.card : ℕ∞) ≤ Lambda (ReedSolomon.code D (b * Fintype.card J) : Set (I × J → F))
      (((Fintype.card (I × J) - ((b + 1) * Fintype.card J + (Fintype.card J - 1) +
        Fintype.card J + g) : ℕ) : ℝ) / Fintype.card (I × J)) := by
  classical
  let h := Fintype.card J
  have hpos : 0 < h := Fintype.card_pos
  let Rpoly : F[X] := X ^ (b + 1) + C c
  let qS (S : Finset I) := (Rpoly - locator a S).divX
  let val (i : I) (u : F) := (Rpoly.eval (a i) - u) / a i
  have hRm : Rpoly.Monic := monic_X_pow_add_C c (by omega)
  have hRd : Rpoly.natDegree = b + 1 := natDegree_X_pow_add_C
  have hd (S : Finset I) (hs : S ∈ family) : (qS S).natDegree < b := by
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
          have hc1 : Rpoly.coeff (b + 1) = 1 := by
            rw [← hRd, coeff_natDegree]; exact hRm.leadingCoeff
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
      (qS S).eval (a i) = val i ((locator a S).eval (a i)) := by
    have hzero : (Rpoly - locator a S).coeff 0 = 0 := by
      simp [coeff_zero_eq_eval_zero, Rpoly, hconst S hs]
    have h1 := congrArg (eval (a i)) (divX_mul_X_add (Rpoly - locator a S))
    rw [hzero, C_0, add_zero, eval_mul, eval_X, eval_sub] at h1
    exact (eq_div_iff (ha i)).mpr h1
  let K' : Finset F := K.image (val q)
  have cap' : K'.card * g ≤ h := (Nat.mul_le_mul_right g card_image_le).trans cap
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let Z : Finset (I × J) := ({r} : Finset I) ×ˢ (univ.erase j₀)
  have cZ : Z.card = h - 1 := by
    simp [Z, card_erase_of_mem, h]
  let H : F[X] := ∏ x ∈ Z, (X - C (D x))
  have hz (x : I × J) : H.eval (D x) = 0 ↔ x ∈ Z := by
    simp [H, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, D.injective.eq_iff]
  obtain ⟨wq, -, hitq⟩ := split_fiber (univ : Finset J) K' g
    (fun j => H.eval (D (q, j)) * val q 0) (fun u j => H.eval (D (q, j)) * u)
    (by simpa using cap')
  let w (x : I × J) : F :=
    if x.1 = p then H.eval (D x) * val p v
    else if x.1 = q then wq x.2 else H.eval (D x) * val x.1 0
  let f (S : Finset I) := H * (qS S).comp (X ^ h)
  let word (S : Finset I) (x : I × J) := (f S).eval (D x)
  have value (S : Finset I) (x : I × J) : word S x = H.eval (D x) * (qS S).eval (a x.1) := by
    simp [word, f, hpowers, h]
  have hag (S : Finset I) (hSf : S ∈ family) (i : I) :
      (qS S).eval (a i) = val i 0 ↔ i ∈ S := by
    rw [he S hSf i, show val i ((locator a S).eval (a i)) = val i 0 ↔
      (locator a S).eval (a i) = 0 by simp [val, div_left_inj' (ha i)]]
    simp [locator, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, a.injective.eq_iff]
  have notZ (x : I × J) (hx : x.1 ≠ r) : x ∉ Z := by
    intro hx'
    exact hx (mem_singleton.mp (mem_product.mp hx').1)
  have ordinary (S : Finset I) (hSf : S ∈ family) (x : I × J) (hxp : x.1 ≠ p) (hxq : x.1 ≠ q)
      (hxr : x.1 ≠ r) : word S x = w x ↔ x.1 ∈ S := by
    have hw : w x = H.eval (D x) * val x.1 0 := by simp [w, hxp, hxq]
    rw [hw, value]
    exact (mul_right_inj' (fun e => notZ x hxr ((hz x).mp e))).trans (hag S hSf _)
  have hinj : Set.InjOn word (family : Set (Finset I)) := by
    intro S hSf T hTf heq
    ext i
    by_cases hip : i = p
    · rw [hip]; exact iff_of_false (hS S hSf).2.1 (hS T hTf).2.1
    by_cases hiq : i = q
    · rw [hiq]; exact iff_of_false (hS S hSf).2.2.1 (hS T hTf).2.2.1
    by_cases hir : i = r
    · rw [hir]; exact iff_of_false (hS S hSf).2.2.2 (hS T hTf).2.2.2
    let x : I × J := (i, j₀)
    exact (ordinary S hSf x hip hiq hir).symm.trans
      ((congrFun heq x) ▸ ordinary T hTf x hip hiq hir)
  have hmemb : (↑(family.image word) : Set (I × J → F)) ⊆ closeCodewordsRel
      (ReedSolomon.code D (b * h) : Set (I × J → F)) w
      (((Fintype.card (I × J) - ((b + 1) * h + (h - 1) + h + g) : ℕ) : ℝ) /
        Fintype.card (I × J)) := by
    rw [← closeCodewords_eq_closeCodewordsRel]
    intro u hu
    obtain ⟨S, hSf, rfl⟩ := mem_image.mp hu
    refine ⟨ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval (f S) ?_ (fun _ => rfl), ?_⟩
    · have hd1 := hd S hSf
      have hd' := Nat.mul_le_mul_right h (show (qS S).natDegree + 1 ≤ b by omega)
      rw [Nat.add_mul, one_mul] at hd'
      apply natDegree_mul_le.trans_lt
      rw [show H.natDegree = h - 1 by simpa [H] using cZ, natDegree_comp, natDegree_X_pow]
      omega
    obtain ⟨hcard, hpS, hqS, hrS⟩ := hS S hSf
    let uS := val q ((locator a S).eval (a q))
    have huS : uS ∈ K' := mem_image_of_mem _ (hq S hSf)
    let plain := S ×ˢ (univ : Finset J)
    let Pf := ({p} : Finset I) ×ˢ (univ : Finset J)
    let Qs := ({q} : Finset I) ×ˢ ((univ : Finset J).filter fun j => wq j = H.eval (D (q, j)) * uS)
    have own (x : I × J) (hx : x ∈ plain) : x.1 ∈ S := (mem_product.mp hx).1
    have inZ (x : I × J) (hx : x ∈ Z) : x.1 = r := mem_singleton.mp (mem_product.mp hx).1
    have inP (x : I × J) (hx : x ∈ Pf) : x.1 = p := mem_singleton.mp (mem_product.mp hx).1
    have inQ (x : I × J) (hx : x ∈ Qs) : x.1 = q := mem_singleton.mp (mem_product.mp hx).1
    have d₁ : Disjoint plain Z := Finset.disjoint_left.mpr fun x hx hx' =>
      hrS ((inZ x hx') ▸ own x hx)
    have d₂ : Disjoint (plain ∪ Z) Pf := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      rcases mem_union.mp hx with h1 | h1
      · exact hpS ((inP x hx') ▸ own x h1)
      · exact hpr ((inP x hx').symm.trans (inZ x h1))
    have d₃ : Disjoint ((plain ∪ Z) ∪ Pf) Qs := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      rcases mem_union.mp hx with h1 | h1
      · rcases mem_union.mp h1 with h2 | h2
        · exact hqS ((inQ x hx') ▸ own x h2)
        · exact hqr ((inQ x hx').symm.trans (inZ x h2))
      · exact hpq ((inP x h1).symm.trans (inQ x hx'))
    have cQ : g ≤ Qs.card := by
      rw [card_product, card_singleton, one_mul]
      exact hitq uS huS
    have sub : ((plain ∪ Z) ∪ Pf) ∪ Qs ⊆ univ.filter (fun x => w x = word S x) := by
      intro x hx
      apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · rcases mem_union.mp hx with hx | hx
          · have h1 := own x hx
            exact ((ordinary S hSf x (fun e => hpS (e ▸ h1)) (fun e => hqS (e ▸ h1))
              (fun e => hrS (e ▸ h1))).mpr h1).symm
          · have h1 := inZ x hx
            have hxp : x.1 ≠ p := fun e => hpr (e.symm.trans h1)
            have hxq : x.1 ≠ q := fun e => hqr (e.symm.trans h1)
            have h0 : H.eval (D x) = 0 := (hz x).mpr hx
            simp only [w, hxp, hxq, ite_false, value, h0, zero_mul]
        · have h1 := inP x hx
          have hval : (qS S).eval (a p) = val p v := by rw [he S hSf p, hp S hSf]
          rw [show w x = H.eval (D x) * val p v by simp [w, h1], value, h1, hval]
      · have h1 := inQ x hx
        have hqp : q ≠ p := fun e => hpq e.symm
        have hj := (mem_filter.mp (mem_product.mp hx).2).2
        have hx2 : x = (q, x.2) := Prod.ext h1 rfl
        have hval : (qS S).eval (a q) = uS := he S hSf q
        rw [show w x = wq x.2 by simp [w, h1, hqp], value, h1, hval, hj, ← hx2]
    have hcard2 := card_le_card sub
    rw [card_union_of_disjoint d₃, card_union_of_disjoint d₂, card_union_of_disjoint d₁,
      card_product, card_univ, hcard, cZ] at hcard2
    have cPf : Pf.card = h := by simp [Pf, h]
    rw [cPf] at hcard2
    rw [mem_hammingBall_iff]
    change (univ.filter fun x => w x ≠ word S x).card ≤ _
    let yes := univ.filter fun x => w x = word S x
    have heq : (univ.filter fun x => w x ≠ word S x) = (univ : Finset (I × J)) \ yes := by
      ext x; simp [yes]
    rw [heq, card_sdiff_of_subset (subset_univ _), card_univ]
    apply Nat.sub_le_sub_left
    exact (Nat.add_le_add_left cQ _).trans hcard2
  have bound := encard_le_Lambda_of_subset_closeCodewordsRel hmemb
  rwa [Set.encard_coe_eq_coe_finsetCard, card_image_of_injOn hinj] at bound

end Lifting

end ProximityGap.SponsorRegimeTwoAnchor

#print axioms ProximityGap.SponsorRegimeTwoAnchor.locator_list_lower_pq
