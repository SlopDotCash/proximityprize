/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicSelection
import ArkLib.Research.ProximityGap.Frontier.CubicJoint
import ArkLib.Research.ProximityGap.Frontier.CubicCoset

/-!
# From uniform path selections to a simultaneous list

The normalized products on every tree with path count u are the root
entry raised to u, times the image of one 512th root of unity. The
coefficient of the population polynomial then supplies enough distinct
locators for the quarter-rate lift.
-/

namespace ProximityGap.CubicSynthesis

open Finset Polynomial CubicTreeCount CubicNodeLabels CubicSelection CubicJoint

variable {F : Type} [Field F]

private def firstPath : (d : ℕ) → CubicTreeCount.Path d
  | 0 => ()
  | n + 1 => (true, firstPath n)

/-- Algebraic step at an internal vertex. This uses no cancellation of
a locator in the quotient by the cubic. -/
private theorem combine (a b r : F) (E L R : Pair F) (j k : ℕ) (hr : r ^ 512 = 1)
    (root : E = phase r * (L * R)) :
    E ^ j * (phase a * L ^ k * (phase b * R ^ k)) =
      phase (a * b * (r⁻¹) ^ k) * E ^ (j + k) := by
  have hn : r ≠ 0 := by intro h; simp [h] at hr
  have hs : phase (r⁻¹) * phase r = (1 : Pair F) := by
    rw [← map_mul, inv_mul_cancel₀ hn, map_one]
  have h : phase (r⁻¹) * E = L * R := by rw [root, ← mul_assoc, hs, one_mul]
  rw [map_mul, map_mul, map_pow, pow_add]
  calc
    _ = (phase a * phase b) * E ^ j * (L * R) ^ k := by rw [mul_pow]; ring
    _ = _ := by rw [← h, mul_pow]; ring

theorem normalized (d : ℕ) (f : Node (d + 1) → F)
    (hf : ∀ i, f i ^ 512 = 1) (hv : Valid (d + 1) f)
    (t : CubicTreeCount.Tree (d + 1)) (u : ℕ) (hu : ∀ p, pathCount (d + 1) t p = u) :
    ∃ a : F, a ^ 512 = 1 ∧
      (∏ x ∈ selected (d + 1) t, entry (f x)) = phase a * entry (f none) ^ u := by
  induction d generalizing u with
  | zero =>
    refine ⟨1, one_pow _, ?_⟩
    have eq : t.1.toNat = u := by simpa [pathCount] using hu (true, ())
    rw [selected_prod, selected_zero, selected_zero, prod_empty, prod_empty, eq, map_one]
    simp
  | succ d ih =>
    rw [Valid] at hv
    obtain ⟨hp, hm, hl, hr⟩ := hv
    let k := u - t.1.toNat
    have left (p : CubicTreeCount.Path (d + 1)) :
        t.1.toNat + pathCount (d + 1) t.2.1 p = u := hu (true, p)
    have right (p : CubicTreeCount.Path (d + 1)) :
        t.1.toNat + pathCount (d + 1) t.2.2 p = u := hu (false, p)
    have sz : t.1.toNat + k = u := by
      have := left (firstPath (d + 1))
      unfold k
      omega
    obtain ⟨a, ha, ea⟩ := ih (fun x => f (some (true, x))) (fun _ => hf _) hl t.2.1 k
      (fun p => Nat.add_left_cancel ((left p).trans sz.symm))
    obtain ⟨b, hb, eb⟩ := ih (fun x => f (some (false, x))) (fun _ => hf _) hr t.2.2 k
      (fun p => Nat.add_left_cancel ((right p).trans sz.symm))
    refine ⟨a * b * ((f none)⁻¹) ^ k, ?_, ?_⟩
    · rw [mul_pow, mul_pow, ha, hb, ← pow_mul, Nat.mul_comm k, pow_mul, inv_pow,
        hf none, inv_one, one_pow, one_mul, one_mul]
    · rw [selected_prod, ea, eb, ← sz]
      apply combine _ _ _ _ _ _ _ _ (hf none)
      rw [hm]
      exact split_entry _ _ hp

#print axioms normalized

/-- The population has one label in Fin 512 per locator. Equal labels
give the entire divisibility required by the interpolation construction. -/
theorem families (ζ : F) (hz : IsPrimitiveRoot ζ 512) (d : ℕ)
    (e : Node (d + 1) ↪ Fin 512) (hn : ∀ i, e i ≠ 0)
    (hv : Valid (d + 1) (fun i => ζ ^ (e i).val)) :
    ∃ (sets : Finset (Finset (Fin 512))) (label : Finset (Fin 512) → Fin 512),
      (balanced (d + 1) 3 132).card ≤ sets.card ∧
      (∀ S ∈ sets, S.card = 132 ∧ 0 ∉ S) ∧
      ∀ S ∈ sets, ∀ T ∈ sets, label S = label T → CubicLocatorLift.denom F ∣
        CubicLocatorLift.loc (fun i : Fin 512 => ζ ^ i.val) S -
        CubicLocatorLift.loc (fun i : Fin 512 => ζ ^ i.val) T := by
  classical
  let embed (t : CubicTreeCount.Tree (d + 1)) := (selected (d + 1) t).map e
  let sets := (balanced (d + 1) 3 132).image embed
  let a (i : Fin 512) := ζ ^ i.val
  let f := fun i => a (e i)
  have hpow (i) : f i ^ 512 = 1 := by
    unfold f a
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have shape (S) (hs : S ∈ sets) : S.card = 132 ∧ 0 ∉ S := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    refine ⟨?_, ?_⟩
    · unfold embed; rw [card_map, selected_card]
      exact (mem_balanced.mp ht).2
    · intro hm
      obtain ⟨x, _, hx⟩ := mem_map.mp hm
      exact hn x hx
  let good (S : Finset (Fin 512)) (j : Fin 512) :=
    (∏ i ∈ S, entry (a i)) = phase (a j) * entry (f none) ^ 3
  have chooseLabel (S : Finset (Fin 512)) : ∃ j, S ∈ sets → good S j := by
    by_cases h : S ∈ sets
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      obtain ⟨v, h1, he⟩ := normalized d f hpow hv t 3 (mem_balanced.mp ht).1
      obtain ⟨i, hi, hr⟩ := hz.eq_pow_of_pow_eq_one h1
      refine ⟨⟨i, hi⟩, fun _ => ?_⟩
      unfold good embed
      rw [prod_map, show a ⟨i, hi⟩ = v from hr]
      exact he
    · exact ⟨0, fun hs => (h hs).elim⟩
  choose lab hl using chooseLabel
  refine ⟨sets, lab, ?_, shape, ?_⟩
  · have inj : Function.Injective embed :=
      (Finset.map_injective e).comp (selected_injective (d + 1))
    unfold sets
    rw [card_image_of_injective _ inj]
  · intro S hs T ht he
    apply same_remainder a S T ((shape S hs).1.trans (shape T ht).1.symm)
    exact (hl S hs).trans ((congrArg (fun j => phase (a j) * entry (f none) ^ 3) he).trans
      (hl T ht).symm)

/-- Quarter-rate construction on any grid presented by its power fibres. -/
theorem cyclic [DecidableEq F] (ζ : F) (hz : IsPrimitiveRoot ζ 512)
    (D : Fin 512 × Fin 2097152 ↪ F)
    (powers : ∀ i j, D (i, j) ^ 2097152 = ζ ^ i.val) :
    ∃ (w : Fin 512 × Fin 2097152 → F) (words : Finset (Fin 512 × Fin 2097152 → F)),
      1523565898729716373901726759818351373228935 ≤ words.card ∧
      ∀ v ∈ words, (∃ P : F[X], P.natDegree < 268435456 ∧ ∀ x, v x = P.eval (D x)) ∧
        (univ.filter fun x => v x ≠ w x).card ≤ 794820609 := by
  obtain ⟨e, hn, hv⟩ := labels ζ hz
  obtain ⟨sets, label, pop, data, same⟩ := families ζ hz 8 e hn hv
  rw [show 8 + 1 = 9 by rfl, cubic_tree_population] at pop
  let a : Fin 512 ↪ F :=
    ⟨fun i => ζ^i.val, fun i j h => Fin.ext (hz.pow_inj i.isLt j.isLt h)⟩
  have ha (i : Fin 512) : (a i) ^ 512 = 1 := by
    change (ζ ^ i.val) ^ 512 = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  exact CubicLocatorLift.quarter D a 0 (pow_zero ζ) ha (Fintype.card_fin _)
    (Fintype.card_fin _) powers sets label pop data same

#print axioms families
#print axioms cyclic

variable {I : Type} [Fintype I] [DecidableEq F]

/-- The explicit coset form of the smooth-domain hypothesis. -/
theorem coset_list (D : I ↪ F) (H : Subgroup Fˣ) (a : Fˣ)
    (hc : (↑(univ.image D) : Set F) = (fun x : Fˣ => (a : F) * (x : F)) '' (H : Set Fˣ))
    (hn : Fintype.card I = 1073741824) :
    ∃ (w : I → F) (words : Finset (I → F)),
      1523565898729716373901726759818351373228935 ≤ words.card ∧
      ∀ v ∈ words, (∃ P : F[X], P.natDegree < 268435456 ∧ ∀ x, v x = P.eval (D x)) ∧
        (univ.filter fun x => v x ≠ w x).card ≤ 794820609 := by
  classical
  have hx (i : I) : ∃ h : H, D i = (a : F) * ((h : Fˣ) : F) := by
    have hi : D i ∈ (↑(univ.image D) : Set F) := mem_image_of_mem D (mem_univ i)
    obtain ⟨x, hx, he⟩ := hc ▸ hi
    exact ⟨⟨x, hx⟩, he.symm⟩
  choose z hz using hx
  have hi : Function.Injective z := fun i j hij => D.injective (by rw [hz i, hz j, hij])
  have hs : Function.Surjective z := by
    intro v
    have hv : (a : F) * ((v : Fˣ) : F) ∈ (↑(univ.image D) : Set F) :=
      hc ▸ ⟨v.val, v.property, rfl⟩
    obtain ⟨i,_, he⟩ := mem_image.mp hv
    exact ⟨i, Subtype.ext (Units.ext (mul_left_cancel₀ a.ne_zero ((hz i).symm.trans he)))⟩
  exact CubicCoset.quarter D H (Equiv.ofBijective z ⟨hi, hs⟩) a a.ne_zero hz hn cyclic

/-- At every positive width and field size below 2 ^ 256, one received word
has more than the prize budget of distinct degree-bounded evaluations at
distance at most 794820609. -/
theorem quarter_failure [Fintype F] (D : I ↪ F) (H : Subgroup Fˣ) (a : Fˣ)
    (hc : (↑(univ.image D) : Set F) = (fun x : Fˣ => (a : F) * (x : F)) '' (H : Set Fˣ))
    (hn : Fintype.card I = 1073741824) (hq : Fintype.card F < 2 ^ 256)
    (width : ℕ) (hw : 0 < width) :
    ∃ (w : I → Fin width → F) (words : Finset (I → Fin width → F)),
      Fintype.card F / 2 ^ 128 < words.card ∧
      ∀ v ∈ words, (∀ j, ∃ P : F[X], P.natDegree < 268435456 ∧ ∀ x, v x j = P.eval (D x)) ∧
        (univ.filter fun x => v x ≠ w x).card ≤ 794820609 := by
  obtain ⟨w, words, pop, ok⟩ := coset_list D H a hc hn
  let j0 : Fin width := ⟨0, hw⟩
  let dup : (I → F) ↪ (I → Fin width → F) :=
    ⟨fun v i _ => v i, fun _ _ eq => funext fun i => congrFun (congrFun eq i) j0⟩
  refine ⟨dup w, words.map dup, ?_, ?_⟩
  · rw [card_map]
    omega
  · intro v hv
    obtain ⟨f, hf, rfl⟩ := mem_map.mp hv
    obtain ⟨deg, dist⟩ := ok f hf
    refine ⟨fun _ => deg, le_trans (card_le_card ?_) dist⟩
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro he
    exact (mem_filter.mp hi).2 (funext fun _ => he)

#print axioms coset_list
#print axioms quarter_failure

end ProximityGap.CubicSynthesis
