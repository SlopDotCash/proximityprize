/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLift
import ArkLib.Research.ProximityGap.Frontier.PolePalette

/-! # Using a pole fibre for the common zeros in an MCA witness

The quotient locators all agree at zero and at one. Cancel these two
linear factors before passing to a divided difference on the physical
domain. Common zeros use the fibre at one, leaving all ordinary fibres
available for the locator.
-/

set_option autoImplicit false
namespace ProximityGap.McaPoleFailure
open Finset Polynomial Code PolePalette
open scoped NNReal ENNReal

variable {I J F : Type} [Fintype I] [Fintype J] [Field F] [Fintype F]

set_option maxHeartbeats 1600000 in
-- The degree and collision estimates are applied on a dependent product domain.
/-- A family of size larger than the field budget gives a failure, subject to
the collision bound. Only the two special quotient positions must be omitted. -/
theorem realize [Nonempty I] [Nonempty J]
    (D : I × J ↪ F) (a : I ↪ F) (ha : ∀ i, a i ≠ 0)
    (powers : ∀ x, D x ^ Fintype.card J = a x.1)
    (p q : I) (hp : a p = 1) (hne : q ≠ p) (c v : F)
    (family : Finset (Finset I)) (palette : Finset F) {b g B : ℕ} (hb : 0 < b)
    (data : ∀ S ∈ family, S.card = b + 3 ∧ p ∉ S ∧ q ∉ S ∧
      (loc a S).eval 0 = c ∧ (loc a S).eval 1 = v ∧ (loc a S).eval (a q) ∈ palette)
    (cap : palette.card * g ≤ Fintype.card J)
    (room : b * family.card.choose 2 < (Fintype.card F - Fintype.card I) * (family.card - B))
    (δ : ℝ≥0) (rad : (1 - δ) * Fintype.card (I × J) ≤
      (((b + 3) * Fintype.card J + (Fintype.card J - 1) + g : ℕ) : ℝ≥0)) :
    ((B + 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code D (b * Fintype.card J) : Set (I × J → F)) δ := by
  classical
  have hpos : 0 < family.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.zero_sub, mul_zero] at room
    omega
  obtain ⟨S₀, h₀⟩ := card_pos.mp hpos
  obtain ⟨_, _, _, hc₀, hv₀, _⟩ := data S₀ h₀
  let R := loc a S₀
  let f := fun S => quotient R (loc a S)
  let val := fun (i : I) (z : F) => (R.eval (a i) - z) / (a i * (a i - 1))
  have unit (i : I) (hi : i ≠ p) : a i ≠ 1 := by rw [← hp]; exact a.injective.ne hi
  have mon (S : Finset I) (hs : S ∈ family) : (loc a S).IsMonicOfDegree (b + 1 + 2) :=
    ⟨by simpa [loc] using (data S hs).1, monic_prod_X_sub_C _ _⟩
  have spec (S : Finset I) (hs : S ∈ family) : (f S).natDegree ≤ b ∧
      ∀ i, i ≠ p → (f S).eval (a i) = val i ((loc a S).eval (a i)) := by
    obtain ⟨_, _, _, hc, hv, _⟩ := data S hs
    have h := quotient_spec (by omega) R _ (mon S₀ h₀) (mon S hs)
      (hc.trans hc₀.symm) (hv.trans hv₀.symm)
    exact ⟨Nat.le_of_lt_succ h.1, fun i hi => h.2 _ (ha i) (unit i hi)⟩
  have ordinary (S : Finset I) (hs : S ∈ family) (i : I) (hi : i ≠ p) :
      (f S).eval (a i) = val i 0 ↔ i ∈ S := by
    have den := mul_ne_zero (ha i) (sub_ne_zero.mpr (unit i hi))
    rw [(spec S hs).2 i hi]
    simp [val, div_left_inj' den, loc, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero,
      a.injective.eq_iff]
  have inj : Set.InjOn f (family : Set (Finset I)) := by
    intro S hs T ht e
    ext i
    by_cases hi : i = p
    · subst i
      simp [(data S hs).2.1, (data T ht).2.1]
    rw [← ordinary S hs i hi, ← ordinary T ht i hi, e]
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let Z := ({p} : Finset I) ×ˢ ((univ : Finset J).erase j₀)
  have cz : Z.card = Fintype.card J - 1 := by simp [Z, card_erase_of_mem]
  obtain ⟨serve, -, hit⟩ := SponsorRegimeTwoAnchor.split_fiber (univ : Finset J)
    palette g (fun _ => (0 : F)) (fun z _ => z) (by simpa using cap)
  let u := fun x : I × J => val x.1 (if x.1 = q then serve x.2 else 0)
  apply McaAnchorLift.physical D a Prod.fst (Fintype.card_pos (α := J)) hb powers Z cz u
    (family.image f)
  · intro P hP
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hP
    exact (spec S hs).1
  · rwa [card_image_of_injOn inj]
  intro P hP
  obtain ⟨S, hs, rfl⟩ := mem_image.mp hP
  obtain ⟨sz, sp, sq, _, _, hv⟩ := data S hs
  let A := S ×ˢ (univ : Finset J)
  let T := ({q} : Finset I) ×ˢ ((univ : Finset J).filter fun j =>
    serve j = (loc a S).eval (a q))
  have az : Disjoint A Z := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ hi hz
    have e : i = p := mem_singleton.mp (mem_product.mp hz).1
    exact sp (e ▸ (mem_product.mp hi).1)
  have at' : Disjoint (A ∪ Z) T := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ hi ht
    have e : i = q := mem_singleton.mp (mem_product.mp ht).1
    subst i
    rcases mem_union.mp hi with hA | hZ
    · exact sq (mem_product.mp hA).1
    · exact hne (mem_singleton.mp (mem_product.mp hZ).1)
  have ct : g ≤ T.card := by
    rw [card_product, card_singleton, one_mul]
    exact hit _ hv
  have size : (b + 3) * Fintype.card J + (Fintype.card J - 1) + g ≤ (A ∪ Z ∪ T).card := by
    rw [card_union_of_disjoint at', card_union_of_disjoint az, cz]
    simpa [A, sz] using Nat.add_le_add_left ct ((b + 3) * Fintype.card J + (Fintype.card J - 1))
  refine ⟨_, ?_, rad.trans (Nat.cast_le.mpr size), ?_⟩
  · rw [Nat.add_mul] at size
    omega
  rintro ⟨i,j⟩ h
  rcases mem_union.mp h with h | ht
  · rcases mem_union.mp h with ha | hz
    · have hi : i ∈ S := (mem_product.mp ha).1
      have hiq : i ≠ q := fun e => sq (e ▸ hi)
      have hip : i ≠ p := fun e => sp (e ▸ hi)
      left
      simpa [u, hiq] using ((ordinary S hs i hip).mpr hi).symm
    · exact Or.inr hz
  · have e : i = q := mem_singleton.mp (mem_product.mp ht).1
    subst i
    have he := (mem_filter.mp (mem_product.mp ht).2).2
    left
    simp [u, he, (spec S hs).2 q hne]

#print axioms realize
end ProximityGap.McaPoleFailure
