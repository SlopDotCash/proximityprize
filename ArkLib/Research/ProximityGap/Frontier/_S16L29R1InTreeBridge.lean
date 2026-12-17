/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29R1Rate12N64
import ArkLib.Data.CodingTheory.ReedSolomon
import ArkLib.Data.CodingTheory.ListDecodability

/-!
# Lane 29 — Theorem R1 at `n = 64` against the in-tree list definitions

`n = 64`, rate `1/2` (`ReedSolomon.code (dom64 hζ) 32`), agreement `33`, i.e. Hamming radius
`31` (`Code.closeCodewords … y 31`), characteristic `0`:

* `closeCodewords_n64_charZero`: for every received word `y : Fin 64 → F` the list
  `Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32) y 31` is finite with at most
  `27,767,032,438,524,099 = C(64,31)/64` elements;
* `closeCodewords_n64_charZero_attained`: some `y` attains this.

`dom64 hζ : Fin 64 ↪ F` is `i ↦ ζ^i` for a primitive `64`-th root of unity `ζ`.
The same bound over any field (e.g. `𝔽_p`) holds conditionally on lane 18's
`ClassifiesTriples ζ 5` (`closeCodewords_n64_of_classifies`).
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- `μ_64` as an evaluation domain `i ↦ ζ^i`. -/
noncomputable def dom64 {ζ : F} (hζ : IsPrimitiveRoot ζ 64) : Fin 64 ↪ F :=
  ⟨fun i => ζ ^ (i : ℕ), fun i j h => Fin.ext (hζ.pow_inj i.2 j.2 h)⟩

theorem map_dom64 {ζ : F} (hζ : IsPrimitiveRoot ζ 64) : univ.map (dom64 hζ) = muSet ζ 64 := by
  ext x
  simp only [mem_map, mem_univ, true_and, muSet, mem_image, mem_range, dom64]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- A received word `y : Fin 64 → F` read as a function on `F`. -/
noncomputable def wordFun {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (y : Fin 64 → F) : F → F :=
  fun x => y (Function.invFun (dom64 hζ) x)

omit [DecidableEq F] in
theorem wordFun_dom {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (y : Fin 64 → F) (i : Fin 64) :
    wordFun hζ y (dom64 hζ i) = y i := by
  simp only [wordFun, Function.leftInverse_invFun (dom64 hζ).injective i]

theorem card_agr_add_hammingDist {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (y : Fin 64 → F)
    (p : F[X]) :
    (agr (muSet ζ 64) (wordFun hζ y) p).card
      + hammingDist y (ReedSolomon.evalOnPoints (dom64 hζ) p) = 64 := by
  have h1 : agr (muSet ζ 64) (wordFun hζ y) p
      = (univ.filter (fun i => p.eval (dom64 hζ i) = y i)).map (dom64 hζ) := by
    rw [agr, ← map_dom64 hζ, filter_map]
    congr 1
    exact filter_congr (fun i _ => by simp only [Function.comp_apply, wordFun_dom])
  have h2 : hammingDist y (ReedSolomon.evalOnPoints (dom64 hζ) p)
      = (univ.filter (fun i => ¬ p.eval (dom64 hζ i) = y i)).card := by
    simp only [hammingDist]
    apply congrArg card
    exact filter_congr (fun i _ => by
      simp only [ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk]
      exact ne_comm)
  rw [h1, h2, card_map, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

theorem isMem_of_mem_closeCodewords {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (y c : Fin 64 → F)
    (hc : c ∈ Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31) :
    ∃ p : F[X], IsMem (muSet ζ 64) (wordFun hζ y) 32 p ∧
      ReedSolomon.evalOnPoints (dom64 hζ) p = c := by
  obtain ⟨hcode, hball⟩ := hc
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hcode
  refine ⟨p, ⟨mem_degreeLT.mp hp, ?_⟩, rfl⟩
  have := card_agr_add_hammingDist hζ y p
  simp only [Code.mem_hammingBall_iff] at hball
  have hb : hammingDist y (ReedSolomon.evalOnPoints (dom64 hζ) p) ≤ 31 := by convert hball
  omega

theorem finite_isMem (ζ : F) (u : F → F) :
    {p : F[X] | IsMem (muSet ζ 64) u 32 p}.Finite := by
  apply Set.Finite.of_finite_image (f := err (muSet ζ 64) u)
  · apply ((muSet ζ 64).powerset : Set (Finset F)).toFinite.subset
    rintro _ ⟨p, -, rfl⟩
    exact mem_coe.mpr (mem_powerset.mpr (filter_subset _ _))
  · intro p hp q hq h
    exact eq_of_err_eq hp hq h

/-- Generic transfer: a bound on lists of `IsMem` polynomials gives the in-tree list bound. -/
theorem closeCodewords_le_of {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (B : ℕ)
    (hB : ∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) → L.card ≤ B)
    (y : Fin 64 → F) :
    (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31).Finite ∧
      (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31).ncard
        ≤ B := by
  set M := {p : F[X] | IsMem (muSet ζ 64) (wordFun hζ y) 32 p}
  have hM : M.Finite := finite_isMem ζ _
  have hsub : Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31
      ⊆ (ReedSolomon.evalOnPoints (dom64 hζ)) '' M := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := isMem_of_mem_closeCodewords hζ y c hc
    exact ⟨p, hp, rfl⟩
  have hfin : ((ReedSolomon.evalOnPoints (dom64 hζ)) '' M).Finite := hM.image _
  refine ⟨hfin.subset hsub, ?_⟩
  calc _ ≤ ((ReedSolomon.evalOnPoints (dom64 hζ)) '' M).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ M.ncard := Set.ncard_image_le hM
    _ = hM.toFinset.card := Set.ncard_eq_toFinset_card M hM
    _ ≤ B := hB _ _ (fun p hp => hM.mem_toFinset.mp hp)

/-- Evaluation on `μ_64` is injective on polynomials of degree `< 32`. -/
theorem evalOnPoints_injOn {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (L : Finset F[X])
    (hL : ∀ p ∈ L, p.degree < 32) :
    Set.InjOn (ReedSolomon.evalOnPoints (dom64 hζ)) (L : Set F[X]) := by
  intro p hp q hq h
  apply eq_of_degree_sub_lt_of_eval_finset_eq (muSet ζ 64)
  · rw [(dom_muSet hζ (by norm_num)).card_eq]
    calc (p - q).degree ≤ max p.degree q.degree := degree_sub_le _ _
      _ < 32 := max_lt (hL p hp) (hL q hq)
      _ ≤ 64 := by norm_num
  · intro x hx
    rw [← map_dom64 hζ] at hx
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact congrFun h i

/-- Generic attainment transfer. -/
theorem closeCodewords_ge_of {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (B : ℕ)
    (hB : ∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) → L.card ≤ B)
    (u : F → F) (L : Finset F[X]) (hL : ∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) :
    L.card ≤ (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F))
      (fun i => u (dom64 hζ i)) 31).ncard := by
  set y : Fin 64 → F := fun i => u (dom64 hζ i)
  have hagr : ∀ p, agr (muSet ζ 64) (wordFun hζ y) p = agr (muSet ζ 64) u p := by
    intro p
    apply filter_congr
    intro x hx
    rw [← map_dom64 hζ] at hx
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    rw [wordFun_dom]
  have hsub : ((L.image (ReedSolomon.evalOnPoints (dom64 hζ)) : Finset (Fin 64 → F)) :
      Set (Fin 64 → F)) ⊆
      Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31 := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hc)
    obtain ⟨hdeg, hcard⟩ := hL p hp
    refine ⟨Submodule.mem_map_of_mem (mem_degreeLT.mpr hdeg), ?_⟩
    simp only [Code.mem_hammingBall_iff]
    have := card_agr_add_hammingDist hζ y p
    rw [hagr] at this
    have hb : hammingDist y (ReedSolomon.evalOnPoints (dom64 hζ) p) ≤ 31 := by omega
    convert hb
  have hfin := (closeCodewords_le_of hζ B hB y).1
  calc L.card = (L.image (ReedSolomon.evalOnPoints (dom64 hζ))).card :=
        (card_image_of_injOn (evalOnPoints_injOn hζ L (fun p hp => (hL p hp).1))).symm
    _ = ((L.image (ReedSolomon.evalOnPoints (dom64 hζ)) : Finset (Fin 64 → F)) :
        Set (Fin 64 → F)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

/-- **`n = 64`, rate `1/2`, agreement `33` (radius `31`), characteristic `0`, in-tree lists.**
Every list `Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32) y 31` is finite with at most
`27,767,032,438,524,099 = C(64,31)/64` codewords. -/
theorem closeCodewords_n64_charZero [CharZero F] {ζ : F} (hζ : IsPrimitiveRoot ζ 64)
    (y : Fin 64 → F) :
    (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31).Finite ∧
      (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31).ncard
        ≤ 27767032438524099 :=
  closeCodewords_le_of hζ _ (r1_rate_half_n64_charZero hζ).1 y

/-- **The bound is attained** (`n = 64`, rate `1/2`, radius `31`, characteristic `0`). -/
theorem closeCodewords_n64_charZero_attained [CharZero F] {ζ : F} (hζ : IsPrimitiveRoot ζ 64) :
    ∃ y : Fin 64 → F,
      (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31).ncard
        = 27767032438524099 := by
  obtain ⟨u, L, hL, hc⟩ := (r1_rate_half_n64_charZero hζ).2.1
  refine ⟨fun i => u (dom64 hζ i), le_antisymm (closeCodewords_n64_charZero hζ _).2 ?_⟩
  rw [← hc]
  exact closeCodewords_ge_of hζ _ (r1_rate_half_n64_charZero hζ).1 u L hL

/-- **Any field, conditional on `ClassifiesTriples ζ 5`** (lane 18): same bound and attainment.
Over `𝔽_p` this is a conditional result; the hypothesis is not proved here for any `p`. -/
theorem closeCodewords_n64_of_classifies {ζ : F} (hζ : IsPrimitiveRoot ζ 64)
    (hcl : S16L18IL3.ClassifiesTriples ζ 5) :
    (∀ y : Fin 64 → F,
      (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31).ncard
        ≤ 27767032438524099) ∧
    ∃ y : Fin 64 → F,
      (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → F)) y 31).ncard
        = 27767032438524099 := by
  have hR := r1_rate_half_n64_of_classifies hζ hcl
  refine ⟨fun y => (closeCodewords_le_of hζ _ hR.1 y).2, ?_⟩
  obtain ⟨u, L, hL, hc⟩ := hR.2.1
  refine ⟨fun i => u (dom64 hζ i), le_antisymm (closeCodewords_le_of hζ _ hR.1 _).2 ?_⟩
  rw [← hc]
  exact closeCodewords_ge_of hζ _ hR.1 u L hL

#print axioms closeCodewords_n64_charZero
#print axioms closeCodewords_n64_charZero_attained
#print axioms closeCodewords_n64_of_classifies

end ArkLib.ProximityGap.Frontier.S16L29R1
