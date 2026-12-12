/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeCeilings

/-!
# Counting sibling scores for half-rate lists

We allow an arbitrary score on the 125 sibling signatures and a finite
set of permitted totals. At size 129 we only need a stride of 58, since
the 18 block sizes sum to a number between 72 and 180. Two digit extractions
then count assignments and their possible signature vectors independently.
-/

namespace ProximityGap.SiblingScore

open Finset SponsorRegimeCeilings

set_option maxRecDepth 20000

abbrev Triple := Fin 5 × Fin 5 × Fin 5
abbrev Assignment := Fin 9 × Fin 2 → Fin 272

variable (cost : Triple → ℕ) (mask : Finset ℕ)

/-- Weighted sizes on the 17 types. -/
def wt (t u : Fin 17) : ℕ := typeSize t + typeSize u + 58 * cost (tripOf t u)

def pair (x : Fin 272 × Fin 272) : ℕ := wt cost (typeOf x.1) (typeOf x.2)

theorem pairs_sum (B : ℕ) :
    ∑ x : Fin 272 × Fin 272, B ^ pair cost x =
      ∑ t1 : Fin 17, ∑ t2 : Fin 17, typeCount t1 * typeCount t2 * B ^ wt cost t1 t2 := by
  rw [Fintype.sum_prod_type]
  have h1 (s1 : Fin 272) : ∑ s2 : Fin 272, B ^ pair cost (s1, s2) =
      ∑ t2 : Fin 17, typeCount t2 * B ^ wt cost (typeOf s1) t2 := by
    have := sum_typeOf (fun t2 => B ^ wt cost (typeOf s1) t2)
    simpa [pair, smul_eq_mul] using this
  simp only [h1]
  have := sum_typeOf (fun t1 => ∑ t2 : Fin 17, typeCount t2 * B ^ wt cost t1 t2)
  rw [this]
  apply sum_congr rfl
  intro t1 _
  rw [smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro t2 _
  ring

def total (F : Fin 9 → Fin 272 × Fin 272) : ℕ := ∑ i, pair cost (F i)

theorem sum_total (B : ℕ) :
    ∑ F : Fin 9 → Fin 272 × Fin 272, B ^ total cost F =
      (∑ x : Fin 272 × Fin 272, B ^ pair cost x) ^ 9 := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]
  apply sum_congr rfl
  intro F _
  rw [total, ← prod_pow_eq_pow_sum]

def population : ℕ :=
  ∑ c ∈ mask,
    (∑ t : Fin 17, ∑ u : Fin 17, typeCount t * typeCount u * (2 ^ 150) ^ wt cost t u) ^ 9
      / (2 ^ 150) ^ (129 + 58 * c) % 2 ^ 150

def volume : ℕ :=
  ∑ c ∈ mask, (∑ x : Triple, (2 ^ 64) ^ cost x) ^ 9 / (2 ^ 64) ^ c % 2 ^ 64

@[irreducible] noncomputable def picks : Finset Assignment :=
  univ.filter fun f => totalSize f = 129 ∧ (∑ i, cost (dvec f i)) ∈ mask

@[irreducible] noncomputable def ball : Finset (Fin 9 → Triple) :=
  univ.filter fun v => (∑ i, cost (v i)) ∈ mask

theorem mem_picks (f : Assignment) :
    f ∈ picks cost mask ↔ totalSize f = 129 ∧ (∑ i, cost (dvec f i)) ∈ mask := by
  unfold picks
  simp

theorem mem_ball (v : Fin 9 → Triple) :
    v ∈ ball cost mask ↔ (∑ i, cost (v i)) ∈ mask := by
  unfold ball
  simp

theorem size_min (F : Fin 9 → Fin 272 × Fin 272) :
    72 ≤ ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2)) := by
  have ht : ∀ i : Fin 17, 4 ≤ typeSize i := by decide
  calc
    72 = ∑ _i : Fin 9, 8 := by simp
    _ ≤ _ := sum_le_sum fun _ _ => Nat.add_le_add (ht _) (ht _)

set_option linter.constructorNameAsVariable false in
theorem card_picks : (picks cost mask).card = population cost mask := by
  classical
  let S (F : Fin 9 → Fin 272 × Fin 272) :=
    ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2))
  let C (F : Fin 9 → Fin 272 × Fin 272) :=
    ∑ i, cost (tripOf (typeOf (F i).1) (typeOf (F i).2))
  have he : (picks cost mask).card = (univ.filter fun F => S F = 129 ∧ C F ∈ mask).card := by
    apply card_equiv pairEquiv
    intro f
    simp only [mem_picks, mem_filter, mem_univ, true_and, S, C, totalSize_eq, dvec,
      pairEquiv, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, card_allowed]
  have hc : (univ : Finset (Fin 9 → Fin 272 × Fin 272)).card < 2 ^ 150 := by
    rw [card_univ]
    exact card_vec_le
  rw [he, card_eq_sum_card_fiberwise (f := C) (t := mask), population]
  · apply sum_congr rfl
    intro c hcm
    rw [← pairs_sum, ← sum_total, QuotientSignatureCensus.digit_count _ (total cost) _ _ hc]
    refine congrArg Finset.card ?_
    ext F
    have hl : 72 ≤ S F := size_min F
    have hu : S F ≤ 180 := size_lt F
    have hw : total cost F = S F + 58 * C F := by
      simp only [total, pair, wt, sum_add_distrib, mul_sum, S, C]
    simp only [mem_filter, mem_univ, true_and, hw]
    constructor
    · rintro ⟨⟨h, _⟩, rfl⟩
      rw [h]
    · intro h
      have hC : C F = c := by omega
      exact ⟨⟨by omega, hC.symm ▸ hcm⟩, hC⟩
  · intro F hF
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hF
    exact mem_coe.mpr hF.2

theorem card_ball : (ball cost mask).card = volume cost mask := by
  classical
  have hc : (univ : Finset (Fin 9 → Triple)).card < 2 ^ 64 := by
    simp only [card_univ, Triple, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    norm_num
  let C (v : Fin 9 → Triple) := ∑ i, cost (v i)
  have hs : (∑ v : Fin 9 → Triple, (2 ^ 64) ^ C v) = (∑ x : Triple, (2 ^ 64) ^ cost x) ^ 9 := by
    rw [Finset.sum_pow', Fintype.piFinset_univ]
    apply sum_congr rfl
    intro v _
    rw [show C v = ∑ i, cost (v i) from rfl, ← prod_pow_eq_pow_sum]
  rw [card_eq_sum_card_fiberwise (f := C) (t := mask), volume]
  · apply sum_congr rfl
    intro c hcm
    rw [← hs, QuotientSignatureCensus.digit_count _ C _ _ hc]
    refine congrArg Finset.card ?_
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_ball, C]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hcm, h⟩⟩
  · intro v hv
    change v ∈ ball cost mask at hv
    exact (mem_ball cost mask v).mp hv

#print axioms card_picks
#print axioms card_ball

end ProximityGap.SiblingScore
