/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import ArkLib.Research.ProximityGap.Frontier.SimultaneousPoleLists
import ArkLib.Data.CodingTheory.ReedSolomon
import ArkLib.Data.CodingTheory.ListDecodability

/-!
# In-tree `ArkLib` bridge for `SimultaneousPoleLists`

Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)

Connects the standalone Mathlib-only theorems of `ProximityGap.SimultaneousPoleLists`
(`realize_simultaneous_poles`, `uniform_simultaneous_poles`, `list_size_entropy_lower_bound`,
`beats_al_kindi_entropy`) directly to ArkLib's canonical `ReedSolomon.code` and
`Code.closeCodewords` definitions on any multiplicative coset `α * μ_n` (`n = 4 * 2^d * h`,
`k = n / 2`, radius `e = n - (k + 4 * h - 1)`).

* `closeCodewords_simultaneous_poles`: exact finite lower bound
  `2 * s * ncard ≥ (P d v).coeff (2^d)` inside `Code.closeCodewords (ReedSolomon.code dom k) y e`.
* `closeCodewords_uniform_simultaneous_poles`: uniform lower bound
  `C(d - 1)^2 ≤ 2 * s * (2^d - 1) * ncard`.
* `closeCodewords_entropy_lower_bound`: `2^((entropyConst - ε) / η) ≤ ncard` for all `ε > 0`
  and all sufficiently large `d, h`, in every field with a primitive `n`-th root of unity and on
  every multiplicative coset `α * μ_n`.
* `closeCodewords_beats_al_kindi_entropy`: unconditional concrete bound `2^(2.028 / η) ≤ ncard`
  strictly exceeding Al Kindi's `c = 2` entropy coefficient (`ePrint 2026/2245`).

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SimultaneousPoleListsBridge

open Finset Polynomial ProximityGap.SimultaneousPoleLists

/-- Multiplicative coset evaluation domain `i ↦ α * ω^i` as an embedding `Fin n ↪ F`. -/
def cosetDom {F : Type*} [Field F] {n : ℕ} {ω : F} (hω : IsPrimitiveRoot ω n) (α : Fˣ) :
    Fin n ↪ F :=
  ⟨fun i => (α : F) * ω ^ (i : ℕ), by
    intro i j h
    dsimp only at h
    exact Fin.ext (hω.pow_inj i.2 j.2 (mul_left_cancel₀ α.ne_zero h))⟩

private theorem card_close_of_polys {F : Type*} [Field F] [DecidableEq F]
    {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {ω : F} (hω : IsPrimitiveRoot ω (4 * 2 ^ d * h)) (α : Fˣ)
    (W : Fin 1 → Fin (4 * 2 ^ d * h) → F)
    (L : Finset (Fin 1 → F[X]))
    (hdeg : ∀ f ∈ L, ∀ r : Fin 1, (f r).natDegree < (4 * 2 ^ d * h) / 2)
    (hinj : Set.InjOn (fun f : Fin 1 → F[X] => fun r (i : Fin (4 * 2 ^ d * h)) =>
      (f r).eval ((fun j : Fin (4 * 2 ^ d * h) => (α : F) * ω ^ (j : ℕ)) i)) (L : Set _))
    (hagr : ∀ f ∈ L, (4 * 2 ^ d * h) / 2 + 4 * h - 1 ≤ (univ.filter fun i : Fin (4 * 2 ^ d * h) =>
      ∀ r : Fin 1, (f r).eval ((α : F) * ω ^ (i : ℕ)) = W r i).card) :
    let n := 4 * 2 ^ d * h
    let k := n / 2
    let e := n - (k + 4 * h - 1)
    let dom := cosetDom hω α
    let y : Fin n → F := W 0
    (Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).Finite ∧
    L.card ≤ (Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).ncard := by
  let n := 4 * 2 ^ d * h
  let k := n / 2
  let e := n - (k + 4 * h - 1)
  let dom := cosetDom hω α
  let y : Fin n → F := W 0
  have hfin : (Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).Finite := by
    have hfin_set : {c : Fin n → F | c ∈ (ReedSolomon.code dom k : Set (Fin n → F)) ∧
        hammingDist y c ≤ e}.Finite := by
      apply Set.Finite.of_finite_image (f := fun c : Fin n → F => univ.filter (fun i => c i ≠ y i))
      · exact ((univ : Finset (Fin n)).powerset : Set (Finset (Fin n))).toFinite.subset
          (fun _ _ => mem_coe.mpr (mem_powerset.mpr (subset_univ _)))
      · intro c1 hc1 c2 hc2 heq
        obtain ⟨p1, hp1, rfl⟩ := Submodule.mem_map.mp hc1.1
        obtain ⟨p2, hp2, rfl⟩ := Submodule.mem_map.mp hc2.1
        have hd1 : p1.degree < k := mem_degreeLT.mp hp1
        have hd2 : p2.degree < k := mem_degreeLT.mp hp2
        have hag_eq : univ.filter (fun i : Fin n => (ReedSolomon.evalOnPoints dom p1) i = y i)
            = univ.filter (fun i : Fin n => (ReedSolomon.evalOnPoints dom p2) i = y i) := by
          ext i; have := Finset.ext_iff.mp heq i
          simp only [mem_filter, mem_univ, true_and, ne_eq] at this ⊢; tauto
        have hcard_ag : k ≤ (univ.filter (fun i : Fin n =>
            (ReedSolomon.evalOnPoints dom p1) i = y i)).card := by
          have htot := card_filter_add_card_filter_not
            (s := (univ : Finset (Fin n))) (fun i => (ReedSolomon.evalOnPoints dom p1) i = y i)
          rw [card_univ, Fintype.card_fin] at htot
          have hhd : hammingDist y (ReedSolomon.evalOnPoints dom p1)
              = (univ.filter (fun i : Fin n => ¬ (ReedSolomon.evalOnPoints dom p1) i = y i)).card := by
            simp only [hammingDist]; apply congrArg card
            exact filter_congr (fun i _ => ne_comm)
          have h1 := hc1.2
          have hs_ge : 8 ≤ 4 * 2 ^ d := by
            have : 2 ≤ 2 ^ d := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
            omega
          omega
        have hpeq : p1 = p2 := by
          apply eq_of_degree_sub_lt_of_eval_finset_eq
            ((univ.filter (fun i : Fin n => (ReedSolomon.evalOnPoints dom p1) i = y i)).image dom)
          · calc (p1 - p2).degree ≤ max p1.degree p2.degree := degree_sub_le _ _
              _ < k := max_lt hd1 hd2
              _ ≤ _ := by
                  rw [card_image_of_injective _ dom.injective]
                  exact_mod_cast hcard_ag
          · intro x hx
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
            have hi2 : i ∈ univ.filter (fun j : Fin n => (ReedSolomon.evalOnPoints dom p2) j = y j) :=
              hag_eq ▸ hi
            have h1 := (mem_filter.mp hi).2
            have h2 := (mem_filter.mp hi2).2
            simp only [ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
            exact h1.trans h2.symm
        rw [hpeq]
    refine hfin_set.subset ?_
    intro c ⟨hc, hb⟩
    refine ⟨hc, ?_⟩
    simp only [Code.mem_hammingBall_iff] at hb
    convert hb
  refine ⟨hfin, ?_⟩
  let emb : (Fin 1 → F[X]) → (Fin n → F) := fun f => ReedSolomon.evalOnPoints dom (f 0)
  have hmem : ∀ f ∈ L, emb f ∈ Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e := by
    intro f hf
    have hfdeg : (f 0).degree < k := by
      by_cases hz : f 0 = 0
      · simp [hz]
      · exact (natDegree_lt_iff_degree_lt hz).mp (hdeg f hf 0)
    refine ⟨Submodule.mem_map_of_mem (mem_degreeLT.mpr hfdeg), ?_⟩
    simp only [Code.mem_hammingBall_iff]
    have htot := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => (f 0).eval (dom i) = W 0 i)
    rw [card_univ, Fintype.card_fin] at htot
    have hhd : hammingDist y (emb f)
        = (univ.filter (fun i : Fin n => ¬ (f 0).eval (dom i) = W 0 i)).card := by
      simp only [hammingDist, emb, y]; apply congrArg card
      exact filter_congr (fun i _ => by
        simp only [ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk]; exact ne_comm)
    have hfilt : (univ.filter (fun i : Fin n => ∀ r : Fin 1, (f r).eval ((α : F) * ω ^ (i : ℕ)) = W r i)).card
        = (univ.filter (fun i : Fin n => (f 0).eval (dom i) = W 0 i)).card := by
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, dom, cosetDom]
      exact ⟨fun h => h 0, fun h r => by rw [Fin.eq_zero r]; exact h⟩
    have hag := hagr f hf
    rw [hfilt] at hag
    have hhd_le : hammingDist y (emb f) ≤ e := by omega
    convert hhd_le
  have hinj_emb : Set.InjOn emb (L : Set _) := by
    intro f hf g hg heq
    apply hinj hf hg
    funext r i
    rw [Fin.eq_zero r]
    have := congrFun heq i
    change (f 0).eval ((α : F) * ω ^ (i : ℕ)) = (g 0).eval ((α : F) * ω ^ (i : ℕ)) at this
    exact this
  have hsub : (L.image emb : Set (Fin n → F))
      ⊆ Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e := by
    intro c hc; rw [mem_coe, mem_image] at hc
    obtain ⟨f, hf, rfl⟩ := hc; exact hmem f hf
  calc L.card = (L.image emb).card := (card_image_of_injOn hinj_emb).symm
    _ = (L.image emb : Set (Fin n → F)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

/-- Exact `Code.closeCodewords` realization of `realize_simultaneous_poles` on any coset `α * μ_n`. -/
theorem closeCodewords_simultaneous_poles {F : Type*} [Field F] [DecidableEq F]
    {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (v : ℕ)
    {ω : F} (hω : IsPrimitiveRoot ω (4 * 2 ^ d * h)) (α : Fˣ) :
    let s := 4 * 2 ^ d
    let n := s * h
    let k := n / 2
    let e := n - (k + 4 * h - 1)
    let dom := cosetDom hω α
    ∃ y : Fin n → F,
      (Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).Finite ∧
      2 * s * (Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).ncard
        ≥ (P d v).coeff (2 ^ d) := by
  obtain ⟨W, L, hcard, hdeg, hinj, hagr⟩ := realize_simultaneous_poles hd hh (width := 1) le_rfl v hω α
  obtain ⟨hfin, hle⟩ := card_close_of_polys hd hh hω α W L hdeg hinj hagr
  exact ⟨W 0, hfin, hcard.trans (Nat.mul_le_mul_left _ hle)⟩

/-- Uniform finite `Code.closeCodewords` lower bound using `C(d - 1)^2 / (2 * s * (2^d - 1))`. -/
theorem closeCodewords_uniform_simultaneous_poles {F : Type*} [Field F] [DecidableEq F]
    {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {ω : F} (hω : IsPrimitiveRoot ω (4 * 2 ^ d * h)) (α : Fˣ) :
    let s := 4 * 2 ^ d
    let n := s * h
    let k := n / 2
    let e := n - (k + 4 * h - 1)
    let dom := cosetDom hω α
    ∃ y : Fin n → F,
      (Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).Finite ∧
      ProximityGap.SimultaneousPoleLists.C (d - 1) ^ 2 ≤ 2 * s * (2 ^ d - 1)
        * (Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).ncard := by
  obtain ⟨W, L, hcard, hdeg, hinj, hagr⟩ := uniform_simultaneous_poles hd hh (width := 1) le_rfl hω α
  obtain ⟨hfin, hle⟩ := card_close_of_polys hd hh hω α W L hdeg hinj hagr
  exact ⟨W 0, hfin, hcard.trans (Nat.mul_le_mul_left _ hle)⟩

/-- Headline `Code.closeCodewords` entropy lower bound: `|L| ≥ 2^((entropyConst - ε) / η)`
in every field with a primitive `4 * 2^d * h`-th root of unity and on every coset `α * μ_n`. -/
theorem closeCodewords_entropy_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ D H : ℕ, 1 ≤ D ∧ 1 ≤ H ∧ ∀ d ≥ D, ∀ h ≥ H,
    ∀ (F : Type*) [Field F] [DecidableEq F] (ω : F)
      (hω : IsPrimitiveRoot ω (4 * 2 ^ d * h)) (α : Fˣ),
      let s := 4 * 2 ^ d
      let n := s * h
      let k := n / 2
      let e := n - (k + 4 * h - 1)
      let η : ℝ := (4 - 1 / (h : ℝ)) / (s : ℝ)
      let dom := cosetDom hω α
      ∃ y : Fin n → F,
        (Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).Finite ∧
        (2 : ℝ) ^ ((entropyConst - ε) / η)
          ≤ ((Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).ncard : ℝ) := by
  obtain ⟨D, H, hD, hH, hall⟩ := list_size_entropy_lower_bound hε
  refine ⟨D, H, hD, hH, fun d hd h hh F _ _ ω hω α => ?_⟩
  obtain ⟨W, L, hcard, hdeg, hinj, hagr⟩ := hall d hd h hh 1 le_rfl F ω hω α
  obtain ⟨hfin, hle⟩ := card_close_of_polys (d := d) (h := h) (by omega) (by omega) hω α W L hdeg hinj hagr
  exact ⟨W 0, hfin, hcard.trans (by exact_mod_cast hle)⟩

/-- Concrete unconditional `Code.closeCodewords` theorem beating Al Kindi's `c = 2`:
`2^(2.028 / η) ≤ ncard` in every field with a primitive `4 * 2^d * h`-th root of unity and
on every multiplicative coset `α * μ_n`. -/
theorem closeCodewords_beats_al_kindi_entropy :
    ∃ D H : ℕ, 1 ≤ D ∧ 1 ≤ H ∧ ∀ d ≥ D, ∀ h ≥ H,
    ∀ (F : Type*) [Field F] [DecidableEq F] (ω : F)
      (hω : IsPrimitiveRoot ω (4 * 2 ^ d * h)) (α : Fˣ),
      let s := 4 * 2 ^ d
      let n := s * h
      let k := n / 2
      let e := n - (k + 4 * h - 1)
      let η : ℝ := (4 - 1 / (h : ℝ)) / (s : ℝ)
      let dom := cosetDom hω α
      ∃ y : Fin n → F,
        (Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).Finite ∧
        (2 : ℝ) ^ ((2028 / 1000 : ℝ) / η)
          ≤ ((Code.closeCodewords (ReedSolomon.code dom k : Set (Fin n → F)) y e).ncard : ℝ) := by
  obtain ⟨D, H, hD, hH, hall⟩ := beats_al_kindi_entropy
  refine ⟨D, H, hD, hH, fun d hd h hh F _ _ ω hω α => ?_⟩
  obtain ⟨W, L, hcard, hdeg, hinj, hagr⟩ := hall d hd h hh 1 le_rfl F ω hω α
  obtain ⟨hfin, hle⟩ := card_close_of_polys (d := d) (h := h) (by omega) (by omega) hω α W L hdeg hinj hagr
  exact ⟨W 0, hfin, hcard.trans (by exact_mod_cast hle)⟩


end ArkLib.ProximityGap.Frontier.SimultaneousPoleListsBridge
