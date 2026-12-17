/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SponsorPaddedDeepMca
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeTwoAnchor

/-! # Physical anchor slots in a padded divided difference

The outer centre may vary inside a power fibre. Only the candidate polynomial
and the direction must factor through the power map before multiplication by
the common locator. This lets us spend a bounded palette at a second anchor.
-/

set_option autoImplicit false
namespace ProximityGap.McaAnchorLift
open Finset Polynomial Code ArkLib.ProximityGap.QuotientCore ProximityPrize
open scoped NNReal ENNReal

variable {I J F : Type} [Fintype I] [Fintype J] [Field F] [Fintype F] [DecidableEq F]

/-- Use site-specific targets on the physical domain. Each witness can choose its own
support, containing either common zeros or sites fitting its quotient polynomial. -/
theorem physical [Nonempty I] (D : I ↪ F) (E : J ↪ F) (π : I → J)
    {m j B : ℕ} (hm : 0 < m) (hj : 0 < j) (hp : ∀ i, D i ^ m = E (π i))
    (Z : Finset I) (hc : Z.card = m - 1) (u : I → F) (P : Finset F[X])
    (hd : ∀ f ∈ P, f.natDegree ≤ j)
    (hroom : j * P.card.choose 2 < (Fintype.card F - Fintype.card J) * (P.card - B))
    (δ : ℝ≥0) (hs : ∀ f ∈ P, ∃ R : Finset I, j*m + m ≤ R.card ∧
      (1 - δ) * Fintype.card I ≤ R.card ∧ ∀ i ∈ R, u i = f.eval (E (π i)) ∨ i ∈ Z) :
    ((B + 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code D (j * m) : Set (I → F)) δ := by
  classical
  obtain ⟨z,hz,hsep⟩ := DeepListMcaTransfer.exists_deep_image_gt E P hd hroom
  let vals := (P.image (fun f => f.eval z)).map (Equiv.neg F).toEmbedding
  let v₀ := fun i => (Lagrange.nodal Z D).eval (D i) * u i * (D i ^ m - z)⁻¹
  let v₁ := fun i => (Lagrange.nodal Z D).eval (D i) * (D i ^ m - z)⁻¹
  have hne (i : I) : D i ^ m ≠ z := by rw [hp]; exact hz (π i)
  refine le_trans ?_ (MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
    (ReedSolomon.code D (j * m) : Set (I → F)) δ ![v₀,v₁] vals ?_)
  · apply ENNReal.div_le_div_right
    exact_mod_cast (show B + 1 ≤ vals.card by simpa [vals] using hsep)
  intro γ hγ
  obtain ⟨_,himg,rfl⟩ := mem_map.mp hγ
  obtain ⟨f,hf,rfl⟩ := mem_image.mp himg
  obtain ⟨R,hR,hr,hfit⟩ := hs f hf
  obtain ⟨q,hq⟩ := quotient_exists f z m
  have hqd := quotient_natDegree_le (r := j + 1) hm (by omega) (by simpa using hd f hf) hq
  have hdeg : (Lagrange.nodal Z D * q).natDegree < j * m := by
    have hmul := natDegree_mul_le (p := Lagrange.nodal Z D) (q := q)
    rw [Lagrange.natDegree_nodal, hc] at hmul
    have hdim : j * m = (j-1)*m + m := by
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    rw [show j + 1-2 = j-1 by omega] at hqd
    omega
  refine ⟨R, hr, ⟨fun i => (Lagrange.nodal Z D * q).eval (D i),
    ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval _ hdeg (fun _ => rfl), ?_⟩, ?_⟩
  · intro i hi
    change (Lagrange.nodal Z D * q).eval (D i) = v₀ i + -(f.eval z) * v₁ i
    dsimp [v₀,v₁]
    rw [eval_mul]
    rcases hfit i hi with hi | hi
    · have he := congrArg (eval (D i)) hq
      simp only [eval_sub, eval_C, eval_mul, eval_comp, eval_pow, eval_X] at he
      rw [hi, ← hp i]
      field_simp [sub_ne_zero.mpr (hne i)]
      linear_combination -(Lagrange.nodal Z D).eval (D i) * he
    · simp [Lagrange.eval_nodal_at_node (v := D) hi]
  · rintro ⟨_,_,v,hv,hjoint⟩
    let : NeZero (j * m) := ⟨(Nat.mul_pos hj hm).ne'⟩
    obtain ⟨b,hb,he'⟩ := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hv
    exact PaddedDeepMca.no_direction D Z R z hne (by omega) hR b hb
      (fun i hi => (he' i).trans (hjoint i hi).2)


open TwoAnchorListWitness in
/-- A common product, a full anchor at p, a palette at q and common zeros above r.
The degree bound drops from b to b - 1 before the power substitution. -/
theorem locator_failure [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    (D : I × J ↪ F) (a : I ↪ F) (ha : ∀ i, a i ≠ 0)
    (hpowers : ∀ x, D x ^ Fintype.card J = a x.1)
    (p q r : I) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (v : F) (K : Finset F) (family : Finset (Finset I)) (c : F) (b g : ℕ) (hb : 1 < b)
    (hS : ∀ S ∈ family, S.card = b + 1 ∧ p ∉ S ∧ q ∉ S ∧ r ∉ S)
    (hconst : ∀ S ∈ family, (locator a S).eval 0 = c)
    (hp : ∀ S ∈ family, (locator a S).eval (a p) = v)
    (hq : ∀ S ∈ family, (locator a S).eval (a q) ∈ K)

    (cap : K.card * g ≤ Fintype.card J) {B : ℕ}
    (room : (b-1) * family.card.choose 2 <
      (Fintype.card F - Fintype.card I) * (family.card - B))
    (δ : ℝ≥0) (rad : (1-δ) * Fintype.card (I × J) ≤
      (((b+1) * Fintype.card J + (Fintype.card J-1) + Fintype.card J + g : ℕ) : ℝ≥0)) :
    ((B+1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code D ((b-1) * Fintype.card J) : Set (I × J → F)) δ := by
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

  obtain ⟨wq, -, hitq⟩ := SponsorRegimeTwoAnchor.split_fiber (univ : Finset J) K' g
    (fun _ => val q 0) (fun u _ => u) (by simpa using cap')
  let w (x : I × J) : F :=
    if x.1 = p then val p v else if x.1 = q then wq x.2 else val x.1 0
  have hag (S : Finset I) (hSf : S ∈ family) (i : I) :
      (qS S).eval (a i) = val i 0 ↔ i ∈ S := by
    rw [he S hSf i, show val i ((locator a S).eval (a i)) = val i 0 ↔
      (locator a S).eval (a i) = 0 by simp [val, div_left_inj' (ha i)]]
    simp [locator, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, a.injective.eq_iff]

  have hinj : Set.InjOn qS (family : Set (Finset I)) := by
    intro S hSf T hTf heq
    ext i
    rw [← hag S hSf, heq, hag T hTf]
  apply physical D a Prod.fst hpos (by omega) hpowers Z cZ w (family.image qS)
  · intro f hf
    obtain ⟨S,hS',rfl⟩ := mem_image.mp hf
    have := hd S hS'
    omega
  · rwa [card_image_of_injOn hinj]
  intro f hf
  obtain ⟨S,hSf,rfl⟩ := mem_image.mp hf
  obtain ⟨hcard, hpS, hqS, hrS⟩ := hS S hSf
  let uS := val q ((locator a S).eval (a q))
  have huS : uS ∈ K' := mem_image_of_mem _ (hq S hSf)
  let plain := S ×ˢ (univ : Finset J)
  let Pf := ({p} : Finset I) ×ˢ (univ : Finset J)
  let Qs := ({q} : Finset I) ×ˢ ((univ : Finset J).filter fun j => wq j = uS)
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
  have cPf : Pf.card = h := by simp [Pf, h]
  have hcard2 : (b+1)*h + (h-1) + h + g ≤ (((plain ∪ Z) ∪ Pf) ∪ Qs).card := by
    rw [card_union_of_disjoint d₃, card_union_of_disjoint d₂, card_union_of_disjoint d₁,
      card_product, card_univ, hcard, cZ, cPf]
    exact Nat.add_le_add_left cQ _
  refine ⟨_, ?_, rad.trans (Nat.cast_le.mpr hcard2), ?_⟩
  · apply le_trans _ hcard2
    have hl := Nat.mul_le_mul_right h (show b-1 ≤ b+1 by omega)
    dsimp [h] at *
    omega
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · have h1 := own x hx
        have hxp : x.1 ≠ p := fun e => hpS (e ▸ h1)
        have hxq : x.1 ≠ q := fun e => hqS (e ▸ h1)
        left
        simpa [w,hxp,hxq] using ((hag S hSf _).mpr h1).symm
      · exact Or.inr hx
    · left
      have hx' := inP x hx
      simp [w,hx',he S hSf p,hp S hSf]
  · left
    have hx' := inQ x hx
    have hj : wq x.2 = uS := (mem_filter.mp (mem_product.mp hx).2).2
    simp [w,hx',Ne.symm hpq,hj,uS,he S hSf q]

#print axioms physical
#print axioms locator_failure
end ProximityGap.McaAnchorLift
