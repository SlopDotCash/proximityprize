/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29R1Rate12Pow2
import ArkLib.Research.ProximityGap.Frontier._S16L29R1InTreeBridge

/-!
# Lane 29 — Theorem R1 at rate `1/2`, all `n = 2^ν ≥ 64`, against the in-tree list definitions

`domN hζ : Fin n ↪ F` is `i ↦ ζ^i`. Code: `ReedSolomon.code (domN hζ) (n/2)`. Radius:
`n/2 - 1`, which is agreement `n/2 + 1`.

* `closeCodewords_pow2_charZero`: in characteristic `0`, every list
  `Code.closeCodewords (ReedSolomon.code (domN hζ) (2^(ν-1))) y (2^(ν-1) - 1)` is finite, with
  at most `C(n, n/2 - 1)/n` codewords.
* `closeCodewords_pow2_charZero_attained`: some `y` attains this.
* `closeCodewords_pow2_of_charP`: the bound and its attainment in every field of characteristic
  `p > 12^(n/2)`, unconditionally.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- `μ_n` as an evaluation domain `i ↦ ζ^i`. -/
noncomputable def domN {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) :
    Fin n ↪ F :=
  ⟨fun i => ζ ^ (i : ℕ), fun i j h => Fin.ext (hζ.pow_inj i.2 j.2 h)⟩

theorem map_domN {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) :
    univ.map (domN hζ) = muSet ζ n := by
  ext x
  simp only [mem_map, mem_univ, true_and, muSet, mem_image, mem_range, domN]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- A received word `y : Fin n → F` read as a function on `F`. -/
noncomputable def wordFunN {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (y : Fin n → F) :
    F → F := by
  classical
  exact fun x => if h : ∃ i, domN hζ i = x then y h.choose else 0

theorem wordFunN_dom {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (y : Fin n → F) (i : Fin n) :
    wordFunN hζ y (domN hζ i) = y i := by
  have h : ∃ j, domN hζ j = domN hζ i := ⟨i, rfl⟩
  simp only [wordFunN, dite_eq_left h]
  rw [(domN hζ).injective h.choose_spec]

theorem card_agr_add_hammingDistN {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (y : Fin n → F)
    (p : F[X]) :
    (agr (muSet ζ n) (wordFunN hζ y) p).card
      + hammingDist y (ReedSolomon.evalOnPoints (domN hζ) p) = n := by
  have h1 : agr (muSet ζ n) (wordFunN hζ y) p
      = (univ.filter (fun i => p.eval (domN hζ i) = y i)).map (domN hζ) := by
    rw [agr, ← map_domN hζ, filter_map]
    congr 1
    exact filter_congr (fun i _ => by simp only [Function.comp_apply, wordFunN_dom])
  have h2 : hammingDist y (ReedSolomon.evalOnPoints (domN hζ) p)
      = (univ.filter (fun i => ¬ p.eval (domN hζ i) = y i)).card := by
    simp only [hammingDist]
    apply congrArg card
    exact filter_congr (fun i _ => by
      simp only [ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk]
      exact ne_comm)
  rw [h1, h2, card_map, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

theorem isMem_of_mem_closeCodewordsN {ζ : F} {n k : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hkn : k + 1 ≤ n)
    (y c : Fin n → F)
    (hc : c ∈ Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y
      (n - k - 1)) :
    ∃ p : F[X], IsMem (muSet ζ n) (wordFunN hζ y) k p ∧
      ReedSolomon.evalOnPoints (domN hζ) p = c := by
  obtain ⟨hcode, hball⟩ := hc
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hcode
  refine ⟨p, ⟨mem_degreeLT.mp hp, ?_⟩, rfl⟩
  have := card_agr_add_hammingDistN hζ y p
  simp only [Code.mem_hammingBall_iff] at hball
  have hb : hammingDist y (ReedSolomon.evalOnPoints (domN hζ) p) ≤ n - k - 1 := by convert hball
  omega

theorem finite_isMemN (ζ : F) (n k : ℕ) (u : F → F) :
    {p : F[X] | IsMem (muSet ζ n) u k p}.Finite := by
  apply Set.Finite.of_finite_image (f := err (muSet ζ n) u)
  · apply ((muSet ζ n).powerset : Set (Finset F)).toFinite.subset
    rintro _ ⟨p, -, rfl⟩
    exact mem_coe.mpr (mem_powerset.mpr (filter_subset _ _))
  · intro p hp q hq h
    exact eq_of_err_eq hp hq h

/-- Generic transfer: a bound on lists of `IsMem` polynomials gives the in-tree list bound. -/
theorem closeCodewords_le_ofN {ζ : F} {n k : ℕ} (hζ : IsPrimitiveRoot ζ n) (hkn : k + 1 ≤ n)
    (B : ℕ)
    (hB : ∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      L.card ≤ B)
    (y : Fin n → F) :
    (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y
      (n - k - 1)).Finite ∧
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y (n - k - 1)).ncard
        ≤ B := by
  set M := {p : F[X] | IsMem (muSet ζ n) (wordFunN hζ y) k p}
  have hM : M.Finite := finite_isMemN ζ n k _
  have hsub : Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y (n - k - 1)
      ⊆ (ReedSolomon.evalOnPoints (domN hζ)) '' M := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := isMem_of_mem_closeCodewordsN hζ hkn y c hc
    exact ⟨p, hp, rfl⟩
  have hfin : ((ReedSolomon.evalOnPoints (domN hζ)) '' M).Finite := hM.image _
  refine ⟨hfin.subset hsub, ?_⟩
  calc _ ≤ ((ReedSolomon.evalOnPoints (domN hζ)) '' M).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ M.ncard := Set.ncard_image_le hM
    _ = hM.toFinset.card := Set.ncard_eq_toFinset_card M hM
    _ ≤ B := hB _ _ (fun p hp => hM.mem_toFinset.mp hp)

/-- Evaluation on `μ_n` is injective on polynomials of degree `< k`. -/
theorem evalOnPoints_injOnN {ζ : F} {n k : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (hkn : k ≤ n) (L : Finset F[X])
    (hL : ∀ p ∈ L, p.degree < k) :
    Set.InjOn (ReedSolomon.evalOnPoints (domN hζ)) (L : Set F[X]) := by
  intro p hp q hq h
  apply eq_of_degree_sub_lt_of_eval_finset_eq (muSet ζ n)
  · rw [(dom_muSet hζ hn).card_eq]
    calc (p - q).degree ≤ max p.degree q.degree := degree_sub_le _ _
      _ < k := max_lt (hL p hp) (hL q hq)
      _ ≤ n := by exact_mod_cast hkn
  · intro x hx
    rw [← map_domN hζ] at hx
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact congrFun h i

/-- Generic attainment transfer. -/
theorem closeCodewords_ge_ofN {ζ : F} {n k : ℕ} (hζ : IsPrimitiveRoot ζ n) (hkn : k + 1 ≤ n)
    (B : ℕ)
    (hB : ∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      L.card ≤ B)
    (u : F → F) (L : Finset F[X]) (hL : ∀ p ∈ L, IsMem (muSet ζ n) u k p) :
    L.card ≤ (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F))
      (fun i => u (domN hζ i)) (n - k - 1)).ncard := by
  set y : Fin n → F := fun i => u (domN hζ i)
  have hagr : ∀ p, agr (muSet ζ n) (wordFunN hζ y) p = agr (muSet ζ n) u p := by
    intro p
    apply filter_congr
    intro x hx
    rw [← map_domN hζ] at hx
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    rw [wordFunN_dom]
  have hsub : ((L.image (ReedSolomon.evalOnPoints (domN hζ)) : Finset (Fin n → F)) :
      Set (Fin n → F)) ⊆
      Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y (n - k - 1) := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hc)
    obtain ⟨hdeg, hcard⟩ := hL p hp
    refine ⟨Submodule.mem_map_of_mem (mem_degreeLT.mpr hdeg), ?_⟩
    simp only [Code.mem_hammingBall_iff]
    have := card_agr_add_hammingDistN hζ y p
    rw [hagr] at this
    have hb : hammingDist y (ReedSolomon.evalOnPoints (domN hζ) p) ≤ n - k - 1 := by omega
    convert hb
  have hfin := (closeCodewords_le_ofN hζ hkn B hB y).1
  calc L.card = (L.image (ReedSolomon.evalOnPoints (domN hζ))).card :=
        (card_image_of_injOn (evalOnPoints_injOnN hζ (by omega) (by omega) L
          (fun p hp => (hL p hp).1))).symm
    _ = ((L.image (ReedSolomon.evalOnPoints (domN hζ)) : Finset (Fin n → F)) :
        Set (Fin n → F)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

theorem pow2_half_succ_le (ν : ℕ) (hν : 1 ≤ ν) : 2 ^ (ν - 1) + 1 ≤ 2 ^ ν := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

theorem pow2_sub_half (ν : ℕ) (hν : 1 ≤ ν) :
    2 ^ ν - 2 ^ (ν - 1) - 1 = 2 ^ (ν - 1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  omega

/-- **`n = 2^ν ≥ 64`, rate `1/2`, radius `n/2 - 1`, characteristic `0`, in-tree lists.** -/
theorem closeCodewords_pow2_charZero [CharZero F] {ζ : F} (ν : ℕ) (hν : 6 ≤ ν)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν)) (y : Fin (2 ^ ν) → F) :
    (Code.closeCodewords (ReedSolomon.code (domN hζ) (2 ^ (ν - 1)) : Set (Fin (2 ^ ν) → F)) y
      (2 ^ (ν - 1) - 1)).Finite ∧
    (Code.closeCodewords (ReedSolomon.code (domN hζ) (2 ^ (ν - 1)) : Set (Fin (2 ^ ν) → F)) y
      (2 ^ (ν - 1) - 1)).ncard ≤ (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν := by
  have hkn : 2 ^ (ν - 1) + 1 ≤ 2 ^ ν := pow2_half_succ_le ν (by omega)
  have h := closeCodewords_le_ofN hζ hkn _ (r1_rate_half_pow2_charZero ν hν hζ).1 y
  rwa [pow2_sub_half ν (by omega)] at h

/-- **The bound is attained** (`n = 2^ν ≥ 64`, rate `1/2`, characteristic `0`). -/
theorem closeCodewords_pow2_charZero_attained [CharZero F] {ζ : F} (ν : ℕ) (hν : 6 ≤ ν)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    ∃ y : Fin (2 ^ ν) → F,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) (2 ^ (ν - 1)) : Set (Fin (2 ^ ν) → F))
        y (2 ^ (ν - 1) - 1)).ncard = (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν := by
  have hkn : 2 ^ (ν - 1) + 1 ≤ 2 ^ ν := pow2_half_succ_le ν (by omega)
  obtain ⟨u, L, hL, hc⟩ := (r1_rate_half_pow2_charZero ν hν hζ).2.1
  refine ⟨fun i => u (domN hζ i), le_antisymm (closeCodewords_pow2_charZero ν hν hζ _).2 ?_⟩
  rw [← hc]
  have h := closeCodewords_ge_ofN hζ hkn _ (r1_rate_half_pow2_charZero ν hν hζ).1 u L hL
  rwa [pow2_sub_half ν (by omega)] at h

/-- **`n = 2^ν ≥ 64`, rate `1/2`, radius `n/2 - 1`, any field of characteristic
`p > 12^(n/2)` (unconditional), in-tree lists.** -/
theorem closeCodewords_pow2_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    {ζ : K} (ν : ℕ) (hν : 6 ≤ ν) (hp : 12 ^ (2 ^ (ν - 1)) < p)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    (∀ y : Fin (2 ^ ν) → K,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) (2 ^ (ν - 1)) : Set (Fin (2 ^ ν) → K))
        y (2 ^ (ν - 1) - 1)).ncard ≤ (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν) ∧
    ∃ y : Fin (2 ^ ν) → K,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) (2 ^ (ν - 1)) : Set (Fin (2 ^ ν) → K))
        y (2 ^ (ν - 1) - 1)).ncard = (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν := by
  have hkn : 2 ^ (ν - 1) + 1 ≤ 2 ^ ν := pow2_half_succ_le ν (by omega)
  have hR := r1_rate_half_pow2_of_charP p ν hν hp hζ
  have hle : ∀ y : Fin (2 ^ ν) → K,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) (2 ^ (ν - 1)) : Set (Fin (2 ^ ν) → K))
        y (2 ^ (ν - 1) - 1)).ncard ≤ (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν := by
    intro y
    have h := (closeCodewords_le_ofN hζ hkn _ hR.1 y).2
    rwa [pow2_sub_half ν (by omega)] at h
  refine ⟨hle, ?_⟩
  obtain ⟨u, L, hL, hc⟩ := hR.2.1
  refine ⟨fun i => u (domN hζ i), le_antisymm (hle _) ?_⟩
  rw [← hc]
  have h := closeCodewords_ge_ofN hζ hkn _ hR.1 u L hL
  rwa [pow2_sub_half ν (by omega)] at h

#print axioms closeCodewords_pow2_charZero
#print axioms closeCodewords_pow2_charZero_attained
#print axioms closeCodewords_pow2_of_charP

end ArkLib.ProximityGap.Frontier.S16L29R1
