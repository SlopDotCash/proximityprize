/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ListDecodability.SymbolMap
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic

/-!
# A list from distinct poles outside the evaluation domain

The label of a locator at an off-domain point is a unit. Keeping that
one missing value per point gives a strict comparison with short Laurent
centres when the latter have sufficiently small relative error.
-/

set_option autoImplicit false
namespace ProximityGap.ListSplitPoles
open Finset Polynomial Code

variable {I F : Type} [Fintype I] [Field F]

noncomputable def locator (D : I ↪ F) (S : Finset I) : F[X] :=
  ∏ i ∈ S, (X - C (D i))

omit [Fintype I] in
theorem locator_eval (D : I ↪ F) (S : Finset I) (x : F) :
    (locator D S).eval x = ∏ i ∈ S, (x - D i) := by
  simp [locator, eval_prod]

/-- A family of same-size locators with the same values at the prescribed
points determines distinct codewords in one closed ball. -/
theorem one_ball (D : I ↪ F) (P : Finset F) (off : ∀ x ∈ P, ∀ i, x ≠ D i)
    (A : Finset (Finset I)) {k t : ℕ} (hk : 0 < k) (ht : t = k + P.card)
    (sizes : ∀ S ∈ A, S.card = t) (S₀ : Finset I) (h₀ : S₀ ∈ A)
    (same : ∀ S ∈ A, ∀ x ∈ P, (locator D S₀).eval x = (locator D S).eval x) :
    (A.card : ℕ∞) ≤ Lambda (ReedSolomon.code D k : Set (I → F))
      (((Fintype.card I - t : ℕ) : ℝ) / Fintype.card I) := by
  classical
  let Q : F[X] := ∏ x ∈ P, (X - C x)
  have qdeg : Q.natDegree = P.card := by simp [Q]
  have qmon : Q.Monic := monic_prod_X_sub_C id P
  have qsite (i : I) : Q.eval (D i) ≠ 0 := by
    simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr (off x hx i).symm
  have mon (S : Finset I) (h : S ∈ A) : (locator D S).IsMonicOfDegree t :=
    ⟨by simp [locator, sizes S h], monic_prod_X_sub_C D S⟩
  have div (S : Finset I) (h : S ∈ A) :
      ∃ f : F[X], locator D S₀ - locator D S = Q * f := by
    change Q ∣ locator D S₀ - locator D S
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab =>
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit) ?_
    intro x hx
    rw [dvd_iff_isRoot, IsRoot, eval_sub, same S h x hx, sub_self]
  choose! f hf using div
  have small (S : Finset I) (h : S ∈ A) : (f S).natDegree < k := by
    by_cases z : f S = 0
    · simpa [z] using hk
    have lt := IsMonicOfDegree.natDegree_sub_lt (by omega) (mon S₀ h₀) (mon S h)
    rw [hf S h, natDegree_mul qmon.ne_zero z, qdeg] at lt
    omega
  let w (i : I) := (locator D S₀).eval (D i) / Q.eval (D i)
  let u (S : Finset I) (i : I) := (f S).eval (D i)
  have hit (S : Finset I) (h : S ∈ A) (i : I) : w i = u S i ↔ i ∈ S := by
    have e := congrArg (eval (D i)) (hf S h)
    rw [eval_sub, eval_mul] at e
    have key : (locator D S).eval (D i) = 0 ↔ i ∈ S := by
      simp [locator_eval, prod_eq_zero_iff, sub_eq_zero, D.injective.eq_iff]
    rw [← key]
    dsimp [w, u]
    rw [div_eq_iff (qsite i), mul_comm, ← e]
    exact ⟨fun he => by linear_combination he, fun he => by rw [he, sub_zero]⟩
  have inj : Set.InjOn u (A : Set (Finset I)) := by
    intro S hS T hT hu
    ext i
    rw [← hit S hS i, ← hit T hT i, hu]
  have sub : (↑(A.image u) : Set (I → F)) ⊆ closeCodewordsRel
      (ReedSolomon.code D k : Set (I → F)) w
      (((Fintype.card I - t : ℕ) : ℝ) / Fintype.card I) := by
    rw [← closeCodewords_eq_closeCodewordsRel]
    intro v hv
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hv
    refine ⟨ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval (f S)
      (small S hS) (fun _ => rfl), ?_⟩
    rw [mem_hammingBall_iff]
    change (univ.filter fun i => w i ≠ u S i).card ≤ _
    have eq : (univ.filter fun i => w i ≠ u S i) = univ \ S := by
      ext i
      simp [ne_eq, hit S hS]
    rw [eq, card_sdiff_of_subset (subset_univ _), card_univ, sizes S hS]
  have bound := encard_le_Lambda_of_subset_closeCodewordsRel sub
  rwa [Set.encard_coe_eq_coe_finsetCard, card_image_of_injOn inj] at bound

/-- Given an allowed set of constant terms and a set of additional poles,
there is a single list with at least the mean number of locators per label.
The characteristic and the location of the remaining poles are arbitrary. -/
theorem split_poles [Fintype F] (D : I ↪ F) (B U : Finset F)
    (h₀ : ∀ i, (0 : F) ≠ D i) (hn : 0 ∉ B) (off : ∀ b ∈ B, ∀ i, b ≠ D i)
    {k t : ℕ} (hk : 0 < k) (ht : t = k + (B.card + 1)) (fits : t ≤ Fintype.card I)
    (allowed : ∀ S : Finset I, S.card = t → (locator D S).eval 0 ∈ U) :
    ∃ L : ℕ, (Fintype.card I).choose t ≤ U.card * (Fintype.card F - 1)^B.card * L ∧
      (L : ℕ∞) ≤ Lambda (ReedSolomon.code D k : Set (I → F))
        (((Fintype.card I - t : ℕ) : ℝ) / Fintype.card I) := by
  classical
  let sets := (univ : Finset I).powersetCard t
  have ne : sets.Nonempty := by
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq
      (show t ≤ (univ : Finset I).card by simpa using fits)
    exact ⟨S, mem_powersetCard.mpr ⟨hS,hs⟩⟩
  let labels := U ×ˢ Fintype.piFinset (fun _ : B => (univ : Finset F).erase 0)
  let key (S : Finset I) : F × (B → F) :=
    ((locator D S).eval 0, fun b => (locator D S).eval b.val)
  have maps (S : Finset I) (hs : S ∈ sets) : key S ∈ labels := by
    refine mem_product.mpr ⟨allowed _ (mem_powersetCard.mp hs).2, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro b
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    change (locator D S).eval b.val ≠ 0
    rw [locator_eval]
    exact prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (off b.val b.property i)
  have count : labels.card = U.card * (Fintype.card F - 1)^B.card := by
    simp [labels, card_erase_of_mem]
  let A (z : F × (B → F)) := sets.filter fun S => key S = z
  obtain ⟨S₀,h₀s,hmax⟩ := sets.exists_max_image (fun S => (A (key S)).card) ne
  have in₀ : S₀ ∈ A (key S₀) := mem_filter.mpr ⟨h₀s,rfl⟩
  refine ⟨(A (key S₀)).card, ?_, ?_⟩
  · have ub (z) (_ : z ∈ labels) : (A z).card ≤ (A (key S₀)).card := by
      rcases (A z).eq_empty_or_nonempty with h | ⟨S,h⟩
      · simp [h]
      obtain ⟨hs,hz⟩ := mem_filter.mp h
      exact hz ▸ hmax S hs
    calc
      (Fintype.card I).choose t = sets.card := by simp [sets]
      _ = ∑ z ∈ labels, (A z).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _z ∈ labels, (A (key S₀)).card := sum_le_sum ub
      _ = _ := by rw [sum_const, smul_eq_mul, count]
  · have reg (b : F) (hb : b ∈ insert 0 B) (i : I) : b ≠ D i := by
      rcases mem_insert.mp hb with rfl | h
      · exact h₀ i
      exact off b h i
    refine one_ball D _ reg _ hk (by rw [card_insert_of_notMem hn, ht])
      (fun S h => (mem_powersetCard.mp (mem_filter.mp h).1).2) S₀ in₀ ?_
    intro S h b hb
    have e := (mem_filter.mp h).2.symm
    rcases mem_insert.mp hb with rfl | hb
    · exact congrArg Prod.fst e
    exact congrFun (congrArg Prod.snd e) ⟨b,hb⟩

/-- The scalar list lower bound on any multiplicative coset. The field
must have room for r distinct off-domain points including the origin. -/
theorem coset_list [Fintype F] (D : I ↪ F) {n k r : ℕ} (hn : Fintype.card I = n)
    {c : F} (hc : c ≠ 0) (grid : ∀ i, (D i) ^ n = c)
    (hk : 0 < k) (hr : 0 < r) (fits : k + r ≤ n) (room : n + r ≤ Fintype.card F) :
    ∃ L : ℕ, n.choose (k + r) ≤ n * (Fintype.card F - 1) ^ (r - 1) * L ∧
      (L : ℕ∞) ≤ Lambda (ReedSolomon.code D k : Set (I → F))
        (((n - (k + r) : ℕ) : ℝ) / n) := by
  classical
  have pos : 0 < n := by omega
  have h₀ (i : I) : (0 : F) ≠ D i := by
    intro e
    have h := grid i
    rw [← e, zero_pow pos.ne'] at h
    exact hc h.symm
  let V := insert 0 (univ.image D)
  have cv : V.card ≤ n + 1 := by
    refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
    simpa [hn] using (card_image_le (s := univ) (f := (D : I → F)))
  obtain ⟨B,hB,cB⟩ := exists_subset_card_eq (s := univ \ V) (n := r - 1) (by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega)
  have away (b : F) (hb : b ∈ B) := (mem_sdiff.mp (hB hb)).2
  have bn : 0 ∉ B := fun h => away _ h (mem_insert_self ..)
  have off (b : F) (hb : b ∈ B) (i : I) : b ≠ D i := by
    rintro rfl
    exact away _ hb (mem_insert_of_mem (mem_image_of_mem D (mem_univ i)))
  let U := nthRootsFinset n (((-1 : F) ^ n * c) ^ (k + r))
  have cu : U.card ≤ n := by
    unfold U
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have allowed (S : Finset I) (hs : S.card = k + r) : (locator D S).eval 0 ∈ U := by
    rw [locator_eval, mem_nthRootsFinset pos, ← prod_pow]
    calc
      _ = ∏ _i ∈ S, ((-1 : F) ^ n * c) := by
        apply prod_congr rfl
        intro i _
        rw [zero_sub, ← neg_one_mul, mul_pow, grid]
      _ = _ := by rw [prod_const, hs]
  obtain ⟨L,hL,hball⟩ := split_poles D B U h₀ bn off hk (by omega) (by omega) allowed
  rw [hn,cB] at hL
  rw [hn] at hball
  exact ⟨L,hL.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cu)),hball⟩

#print axioms locator_eval
#print axioms one_ball
#print axioms split_poles
#print axioms coset_list
end ProximityGap.ListSplitPoles
