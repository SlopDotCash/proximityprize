/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.FibreSpecialization
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Sharp bound for rational-rank-one difference families on fibres

Formalizes the section "A sharper count for one rational direction" of
`docs/research/proximity-gap/fibre-difference-rank.md` over an arbitrary field `F`,
stacked on `ProximityGap.FibreSpecialization` (PR N) and
`ProximityGap.FibreDifferenceRank` (PR L `#5234`).

Main results:
1. `exists_primitive_of_ratRank_eq_one`: if `U ≤ F[X]` is nonzero with `ratRank U h = 1`
   (`0 < h`), there exists a nonzero primitive polynomial `H : F[X]` (the gcd of its
   quotient columns is a unit) such that every `f ∈ U` factors as `f = H * m.comp (X ^ h)`
   for some `m : F[X]`.
2. `esymm_lower_bound`: for any `1 ≤ t ≤ N`, `1 ≤ γ < 2`, and `z : Fin N → ℚ` with
   `∀ a, 0 ≤ z a ∧ z a ≤ 1` and `(t - 1 : ℚ) + γ ≤ ∑ a, z a`, the elementary symmetric sum
   of order `t` satisfies
   `1 + (t : ℚ) * (γ - 1) ≤ ∑ T ∈ Finset.powersetCard t Finset.univ, ∏ a ∈ T, z a`.
3. `card_le_rank_one_sharp`: double-counting over `t`-subsets of `N` full size-`h` fibres
   of `X ^ h` yields `(L.card : ℚ) ≤ C(N, t) / (1 + t * ((A - D) / h - 1))` for some
   `1 ≤ t ≤ D / h + 1`.
4. `bls_rank_one_sharp_bound` and `bls_rank_one_card_le`: at `n = 2^30`, `N = 128`,
   `h = 2^23`, `k = 2^29`, `D = 2^29 - 1`, `A = 549453955`, every rational-rank-one list
   satisfies `L.card ≤ 725770155553428100798824961374652798`, and `212` such families fit
   inside `B_BLS` (`bls_rank_one_212_fit_in_budget`).

Note: This completes the Lean 4 formalization of `fibre-difference-rank.md`. Covering
unrestricted lists (`RankReview.listAnswer`) across all families remains open.
-/

set_option autoImplicit false

namespace ProximityGap.FibreRankOneSharp

open Polynomial Finset
open ProximityGap.FibreDifferenceRank
open ProximityGap.FibreSpecialization
open scoped BigOperators

section PrimitiveGenerator

variable {F : Type*} [Field F]

/-- Every nonzero subspace `U ≤ F[X]` with `ratRank U h = 1` admits a nonzero primitive
generator `H` (no non-unit divides all quotient columns `col h H j`) such that every
`f ∈ U` factors as `H * m.comp (X ^ h)` for some `m : F[X]`. -/
theorem exists_primitive_of_ratRank_eq_one {h : ℕ} (hh : 0 < h) (U : Submodule F F[X])
    (hR1 : ratRank U h = 1) :
    ∃ H : F[X], H ≠ 0 ∧
      (∀ p : F[X], (∀ j : Fin h, p ∣ col h H j) → IsUnit p) ∧
      ∀ f ∈ U, ∃ m : F[X], f = H * m.comp (X ^ h) := by
  classical
  -- Pick a nonzero f0 ∈ U (since ratRank U h = 1 > 0).
  have hne_bot : ∃ f0 ∈ U, f0 ≠ (0 : F[X]) := by
    by_contra hall
    push Not at hall
    have hbot : colRatSpan U h = ⊥ := by
      unfold colRatSpan
      rw [Submodule.span_eq_bot]
      rintro _ ⟨f, hf, rfl⟩
      rw [hall f hf]
      ext j; simp [colRat, col_zero hh]
    rw [ratRank, hbot, finrank_bot] at hR1
    omega
  obtain ⟨f0, hf0U, hf0ne⟩ := hne_bot
  -- Extract gcd g of all quotient columns of f0.
  let g : F[X] := Finset.univ.gcd fun j : Fin h => col h f0 j
  have hcol_ne : ∃ j0 : Fin h, col h f0 j0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf0ne (eq_zero_of_col_eq_zero hh hall)
  obtain ⟨j0, hj0⟩ := hcol_ne
  have hg_dvd : ∀ j : Fin h, g ∣ col h f0 j := fun j => Finset.gcd_dvd (Finset.mem_univ j)
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hd := hg_dvd j0
    rw [hg0, zero_dvd_iff] at hd
    exact hj0 hd
  choose hcol_q hhcol_q using hg_dvd
  -- Assemble primitive polynomial H from the divided columns hcol_q.
  let H : F[X] := ∑ j : Fin h, X ^ j.1 * (hcol_q j).comp (X ^ h)
  have hcol_H : ∀ j : Fin h, col h H j = hcol_q j := fun j =>
    col_sum_X_pow_mul_comp hh hcol_q j
  have hf0_eq_H : f0 = H * g.comp (X ^ h) := by
    conv_lhs => rw [eq_sum_X_pow_mul_col_comp hh f0]
    simp_rw [hhcol_q, Polynomial.mul_comp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hH_ne : H ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hf0_eq_H
    exact hf0ne hf0_eq_H
  have hH_prim : ∀ p : F[X], (∀ j : Fin h, p ∣ col h H j) → IsUnit p := by
    intro p hp
    have hpg : p * g ∣ g := by
      refine Finset.dvd_gcd fun j _ => ?_
      have hj := hp j
      rw [hcol_H j] at hj
      obtain ⟨c, hc⟩ := hj
      exact ⟨c, by rw [hhcol_q j, hc]; ring⟩
    obtain ⟨c, hc⟩ := hpg
    have hpc : p * c = 1 := by
      have : g * (p * c) = g * 1 := by
        calc g * (p * c) = p * g * c := by ring
          _ = g := hc.symm
          _ = g * 1 := (mul_one g).symm
      exact mul_left_cancel₀ hg_ne this
    exact isUnit_iff_exists_inv.mpr ⟨c, hpc⟩
  -- colRat h H spans colRatSpan U h (since it is nonzero in a 1-dimensional space).
  have hH_rat_ne : colRat h H ≠ 0 := by
    intro h0
    apply hH_ne
    apply eq_zero_of_col_eq_zero hh
    intro j
    apply RatFunc.algebraMap_injective F
    simpa [colRat] using congr_fun h0 j
  have hf0_rat : colRat h f0 = algebraMap F[X] (RatFunc F) g • colRat h H := by
    ext j
    change algebraMap F[X] (RatFunc F) (col h f0 j) =
      algebraMap F[X] (RatFunc F) g * algebraMap F[X] (RatFunc F) (col h H j)
    rw [hhcol_q j, hcol_H j, map_mul]
  have hH_mem : colRat h H ∈ colRatSpan U h := by
    have hg_rat_ne : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg_ne
    have hsmul : (algebraMap F[X] (RatFunc F) g)⁻¹ • colRat h f0 = colRat h H := by
      rw [hf0_rat, smul_smul, inv_mul_cancel₀ hg_rat_ne, one_smul]
    rw [← hsmul]
    exact Submodule.smul_mem _ _ (colRat_mem_colRatSpan hf0U)
  refine ⟨H, hH_ne, hH_prim, ?_⟩
  intro f hfU
  -- Show colRat h f is a RatFunc F-multiple of colRat h H (two vectors in dim-1 space).
  have hdep : ¬ LinearIndependent (RatFunc F)
      (![(⟨colRat h f, colRat_mem_colRatSpan hfU⟩ : colRatSpan U h),
        ⟨colRat h H, hH_mem⟩]) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact absurd (hle.trans_eq hR1) (by omega)
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hcsum, idx, hidx⟩ := hdep
  have hrel : c 0 • colRat h f + c 1 • colRat h H = 0 := by
    have := congr_arg Subtype.val hcsum
    simpa [Fin.sum_univ_two, Submodule.coe_sum] using this
  have hc0_ne : c 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hrel
    have hc1_0 : c 1 = 0 := (smul_eq_zero.mp hrel).resolve_right hH_rat_ne
    fin_cases idx
    · exact hidx h0
    · exact hidx hc1_0
  let r : RatFunc F := -(c 1) / c 0
  have hcol_rat : ∀ j : Fin h, colRat h f j = r * colRat h H j := by
    intro j
    have hj := congr_fun hrel j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    dsimp only [r]
    field_simp [hc0_ne]
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_left hj
  -- Clear denominators using r = a / b, remove gcd(a, b), apply primitivity of H.
  let a : F[X] := r.num
  let b : F[X] := r.denom
  have hb_ne : b ≠ 0 := RatFunc.denom_ne_zero r
  have hpoly_eq : ∀ j : Fin h, b * col h f j = a * col h H j := by
    intro j
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_mul]
    have hden_ne : algebraMap F[X] (RatFunc F) b ≠ 0 := RatFunc.algebraMap_ne_zero hb_ne
    have hr : algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b = r :=
      RatFunc.num_div_denom r
    have h1 := hcol_rat j
    change algebraMap F[X] (RatFunc F) (col h f j) =
      r * algebraMap F[X] (RatFunc F) (col h H j) at h1
    rw [h1, ← hr]
    field_simp [hden_ne]
  let d : F[X] := EuclideanDomain.gcd a b
  have hd_ne : d ≠ 0 := by
    intro hd0
    exact hb_ne (zero_dvd_iff.mp (hd0 ▸ EuclideanDomain.gcd_dvd_right a b))
  obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := EuclideanDomain.gcd_dvd_right a b
  have hb'_ne : b' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hb'; exact hb_ne hb'
  have hcop : IsCoprime b' a' := by
    refine ⟨EuclideanDomain.gcdB a b, EuclideanDomain.gcdA a b, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
    have hcancel : d * (EuclideanDomain.gcdB a b * b' + EuclideanDomain.gcdA a b * a') =
        d * 1 := by
      calc d * (EuclideanDomain.gcdB a b * b' + EuclideanDomain.gcdA a b * a')
          = (d * a') * EuclideanDomain.gcdA a b + (d * b') * EuclideanDomain.gcdB a b := by ring
        _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [← ha', ← hb']
        _ = d := hbez.symm
        _ = d * 1 := (mul_one d).symm
    exact mul_left_cancel₀ hd_ne hcancel
  have hred_eq : ∀ j : Fin h, b' * col h f j = a' * col h H j := by
    intro j
    apply mul_left_cancel₀ hd_ne
    calc d * (b' * col h f j) = (d * b') * col h f j := by ring
      _ = b * col h f j := by rw [← hb']
      _ = a * col h H j := hpoly_eq j
      _ = (d * a') * col h H j := by rw [ha']
      _ = d * (a' * col h H j) := by ring
  have hb'_dvd_H : ∀ j : Fin h, b' ∣ col h H j := fun j =>
    hcop.dvd_of_dvd_mul_left ⟨col h f j, (hred_eq j).symm⟩
  obtain ⟨u, hu⟩ := hH_prim b' hb'_dvd_H
  let m : F[X] := (↑u⁻¹ : F[X]) * a'
  refine ⟨m, ?_⟩
  have hcol_m : ∀ j : Fin h, col h f j = m * col h H j := by
    intro j
    have h1 := hred_eq j
    rw [← hu] at h1
    calc col h f j = (↑u⁻¹ : F[X]) * ((u : F[X]) * col h f j) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : F[X]) * (a' * col h H j) := by rw [h1]
      _ = m * col h H j := by ring
  conv_lhs => rw [eq_sum_X_pow_mul_col_comp hh f]
  conv_rhs => rw [eq_sum_X_pow_mul_col_comp hh H]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcol_m j, Polynomial.mul_comp]
  ring

end PrimitiveGenerator

section EsymmLowerBound

/-- Elementary symmetric polynomial of degree `t` in `z : Fin N → ℚ`. -/
def esymm {N : ℕ} (t : ℕ) (z : Fin N → ℚ) : ℚ :=
  ∑ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin N)), ∏ a ∈ T, z a

/-- Splitting `esymm t z` along two distinct coordinates `a ≠ b`:
moving `z a ↦ z a + ε`, `z b ↦ z b - ε` changes `esymm t z` by
`(ε * (z b - z a) - ε²) * C_{a,b}` with `C_{a,b} ≥ 0`. -/
private lemma esymm_shift_eq {N t : ℕ} (z : Fin N → ℚ) {a b : Fin N} (hab : a ≠ b) (ε : ℚ) :
    let z' : Fin N → ℚ := fun x => if x = a then z a + ε else if x = b then z b - ε else z x
    let rest := (Finset.univ.erase a).erase b
    esymm t z' = esymm t z +
      (ε * (z b - z a) - ε ^ 2) *
        (if 2 ≤ t then ∑ S ∈ Finset.powersetCard (t - 2) rest, ∏ x ∈ S, z x else 0) := by
  intro z' rest
  let U : Finset (Fin N) := Finset.univ
  have hdiff : esymm t z' - esymm t z =
      ∑ T ∈ U.powersetCard t, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x) := by
    unfold esymm; rw [Finset.sum_sub_distrib]
  have hz'_rest : ∀ x ∈ rest, z' x = z x := fun x hx => by
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [z', hxa, hxb]
  have ha_not : a ∉ rest := fun h =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hb_not : b ∉ rest := fun h => (Finset.mem_erase.mp h).1 rfl
  -- Partition U.powersetCard t into four disjoint classes by membership of a, b.
  let P00 := (U.powersetCard t).filter fun T => a ∉ T ∧ b ∉ T
  let P10 := (U.powersetCard t).filter fun T => a ∈ T ∧ b ∉ T
  let P01 := (U.powersetCard t).filter fun T => a ∉ T ∧ b ∈ T
  let P11 := (U.powersetCard t).filter fun T => a ∈ T ∧ b ∈ T
  have hpart : esymm t z' - esymm t z =
      (∑ T ∈ P00, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x)) +
      (∑ T ∈ P10, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x)) +
      (∑ T ∈ P01, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x)) +
      (∑ T ∈ P11, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x)) := by
    rw [hdiff]
    have h1 : ∀ T ∈ U.powersetCard t,
        (a ∉ T ∧ b ∉ T) ∨ (a ∈ T ∧ b ∉ T) ∨ (a ∉ T ∧ b ∈ T) ∨ (a ∈ T ∧ b ∈ T) := fun T _ => by
      by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> tauto
    have hd1 : Disjoint P00 P10 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
    have hd2 : Disjoint (P00 ∪ P10) P01 := Finset.disjoint_left.mpr fun T hT h3 => by
      rcases Finset.mem_union.mp hT with h | h
      · exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp h3).2.2
      · exact (Finset.mem_filter.mp h3).2.1 (Finset.mem_filter.mp h).2.1
    have hd3 : Disjoint ((P00 ∪ P10) ∪ P01) P11 := Finset.disjoint_left.mpr fun T hT h4 => by
      have h4' := (Finset.mem_filter.mp h4).2
      rcases Finset.mem_union.mp hT with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_filter.mp h).2.1 h4'.1
        · exact (Finset.mem_filter.mp h).2.2 h4'.2
      · exact (Finset.mem_filter.mp h).2.1 h4'.1
    have hunion : ((P00 ∪ P10) ∪ P01) ∪ P11 = U.powersetCard t := by
      ext T; constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      · intro h
        rcases h1 T h with h' | h' | h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, h'⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, h'⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, h'⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, h'⟩)
    rw [← hunion, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hP00 : ∑ T ∈ P00, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x) = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    have ⟨_, hna, hnb⟩ := Finset.mem_filter.mp hT
    have heq : ∏ x ∈ T, z' x = ∏ x ∈ T, z x := Finset.prod_congr rfl fun x hx => by
      have hxa : x ≠ a := fun h => hna (h ▸ hx)
      have hxb : x ≠ b := fun h => hnb (h ▸ hx)
      simp [z', hxa, hxb]
    rw [heq, sub_self]
  have hP10_01 : (∑ T ∈ P10, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x)) +
      (∑ T ∈ P01, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x)) = 0 := by
    by_cases ht0 : t = 0
    · subst ht0
      have h10 : P10 = ∅ := by
        ext T; simp only [P10, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.card_eq_zero, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, rfl⟩ ha; exact (Finset.notMem_empty a ha).elim
      have h01 : P01 = ∅ := by
        ext T; simp only [P01, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.card_eq_zero, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, rfl⟩ _ hb; exact (Finset.notMem_empty b hb).elim
      simp [h10, h01]
    have hs10 : ∑ T ∈ P10, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x) =
        ε * ∑ S ∈ rest.powersetCard (t - 1), ∏ x ∈ S, z x := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun T _ => T.erase a) ?_ ?_ ?_ ?_
      · intro T hT
        have ⟨hTm, haT, hbT⟩ := Finset.mem_filter.mp hT
        have ⟨_, hTc⟩ := Finset.mem_powersetCard.mp hTm
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_,
          by rw [Finset.card_erase_of_mem haT]; omega⟩
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
        have hxb : x ≠ b := fun h => hbT (h ▸ hxT)
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
      · intro T1 hT1 T2 hT2 heq
        have ha1 := (Finset.mem_filter.mp hT1).2.1
        have ha2 := (Finset.mem_filter.mp hT2).2.1
        rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
      · intro S hS
        have ⟨hSr, hSc⟩ := Finset.mem_powersetCard.mp hS
        have hnaS : a ∉ S := fun h => ha_not (hSr h)
        have hnbS : b ∉ S := fun h => hb_not (hSr h)
        refine ⟨insert a S, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem hnaS]; omega⟩,
            Finset.mem_insert_self a S, fun h => by
              rcases Finset.mem_insert.mp h with h | h
              · exact hab h.symm
              · exact hnbS h⟩,
          Finset.erase_insert hnaS⟩
      · intro T hT
        have ⟨_, haT, hbT⟩ := Finset.mem_filter.mp hT
        rw [← Finset.mul_prod_erase T z' haT, ← Finset.mul_prod_erase T z haT]
        have heq_rest : ∏ x ∈ T.erase a, z' x = ∏ x ∈ T.erase a, z x :=
          Finset.prod_congr rfl fun x hx => by
            have hxa := (Finset.mem_erase.mp hx).1
            have hxb : x ≠ b := fun h => hbT (h ▸ (Finset.mem_erase.mp hx).2)
            simp [z', hxa, hxb]
        rw [heq_rest]
        simp only [z', ↓reduceIte]; ring
    have hs01 : ∑ T ∈ P01, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x) =
        (-ε) * ∑ S ∈ rest.powersetCard (t - 1), ∏ x ∈ S, z x := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun T _ => T.erase b) ?_ ?_ ?_ ?_
      · intro T hT
        have ⟨hTm, haT, hbT⟩ := Finset.mem_filter.mp hT
        have ⟨_, hTc⟩ := Finset.mem_powersetCard.mp hTm
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_,
          by rw [Finset.card_erase_of_mem hbT]; omega⟩
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
        have hxa : x ≠ a := fun h => haT (h ▸ hxT)
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
      · intro T1 hT1 T2 hT2 heq
        have hb1 := (Finset.mem_filter.mp hT1).2.2
        have hb2 := (Finset.mem_filter.mp hT2).2.2
        rw [← Finset.insert_erase hb1, ← Finset.insert_erase hb2, heq]
      · intro S hS
        have ⟨hSr, hSc⟩ := Finset.mem_powersetCard.mp hS
        have hnaS : a ∉ S := fun h => ha_not (hSr h)
        have hnbS : b ∉ S := fun h => hb_not (hSr h)
        refine ⟨insert b S, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem hnbS]; omega⟩,
            fun h => by
              rcases Finset.mem_insert.mp h with h | h
              · exact hab h
              · exact hnaS h,
            Finset.mem_insert_self b S⟩,
          Finset.erase_insert hnbS⟩
      · intro T hT
        have ⟨_, haT, hbT⟩ := Finset.mem_filter.mp hT
        rw [← Finset.mul_prod_erase T z' hbT, ← Finset.mul_prod_erase T z hbT]
        have heq_rest : ∏ x ∈ T.erase b, z' x = ∏ x ∈ T.erase b, z x :=
          Finset.prod_congr rfl fun x hx => by
            have hxb := (Finset.mem_erase.mp hx).1
            have hxa : x ≠ a := fun h => haT (h ▸ (Finset.mem_erase.mp hx).2)
            simp [z', hxa, hxb]
        rw [heq_rest]
        simp only [z', hab.symm, ↓reduceIte]; ring
    rw [hs10, hs01]; ring
  have hP11 : ∑ T ∈ P11, ((∏ x ∈ T, z' x) - ∏ x ∈ T, z x) =
      (ε * (z b - z a) - ε ^ 2) *
        (if 2 ≤ t then ∑ S ∈ rest.powersetCard (t - 2), ∏ x ∈ S, z x else 0) := by
    by_cases ht2 : 2 ≤ t
    · simp only [ht2, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_bij (fun T _ => (T.erase a).erase b) ?_ ?_ ?_ ?_
      · intro T hT
        have ⟨hTm, haT, hbT⟩ := Finset.mem_filter.mp hT
        have ⟨_, hTc⟩ := Finset.mem_powersetCard.mp hTm
        have hbTa : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbT⟩
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, by
          rw [Finset.card_erase_of_mem hbTa, Finset.card_erase_of_mem haT]; omega⟩
        have hxb := (Finset.mem_erase.mp hx).1
        have hxa := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
      · intro T1 hT1 T2 hT2 heq
        have ⟨_, ha1, hb1⟩ := Finset.mem_filter.mp hT1
        have ⟨_, ha2, hb2⟩ := Finset.mem_filter.mp hT2
        have hb1' : b ∈ T1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb1⟩
        have hb2' : b ∈ T2.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb2⟩
        rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2,
          ← Finset.insert_erase hb1', ← Finset.insert_erase hb2', heq]
      · intro S hS
        have ⟨hSr, hSc⟩ := Finset.mem_powersetCard.mp hS
        have hnaS : a ∉ S := fun h => ha_not (hSr h)
        have hnbS : b ∉ S := fun h => hb_not (hSr h)
        have hna_ib : a ∉ insert b S := fun h => by
          rcases Finset.mem_insert.mp h with h | h
          · exact hab h
          · exact hnaS h
        refine ⟨insert a (insert b S), Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem hna_ib, Finset.card_insert_of_notMem hnbS]; omega⟩,
            Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b S)⟩,
          by rw [Finset.erase_insert hna_ib, Finset.erase_insert hnbS]⟩
      · intro T hT
        have ⟨_, haT, hbT⟩ := Finset.mem_filter.mp hT
        have hbTa : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbT⟩
        rw [← Finset.mul_prod_erase T z' haT, ← Finset.mul_prod_erase (T.erase a) z' hbTa,
          ← Finset.mul_prod_erase T z haT, ← Finset.mul_prod_erase (T.erase a) z hbTa]
        have heq_rest : ∏ x ∈ (T.erase a).erase b, z' x = ∏ x ∈ (T.erase a).erase b, z x :=
          Finset.prod_congr rfl fun x hx => by
            have hxb := (Finset.mem_erase.mp hx).1
            have hxa := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [z', hxa, hxb]
        rw [heq_rest]
        simp only [z', hab.symm, ↓reduceIte]; ring
    · simp only [ht2, ↓reduceIte, mul_zero]
      have h11 : P11 = ∅ := by
        ext T; simp only [P11, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, hTc⟩ haT hbT
        have hsub : ({a, b} : Finset (Fin N)) ⊆ T := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact haT
          · rw [Finset.mem_singleton.mp hx]; exact hbT
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hab, hTc] at this; omega
      simp [h11]
  linarith [hpart, hP00, hP10_01, hP11]

/-- Monotonicity of `esymm t` on nonnegative vectors. -/
private lemma esymm_mono {N t : ℕ} {z₁ z₂ : Fin N → ℚ}
    (h0 : ∀ a, 0 ≤ z₁ a) (hle : ∀ a, z₁ a ≤ z₂ a) :
    esymm t z₁ ≤ esymm t z₂ := by
  have hprod : ∀ S : Finset (Fin N), ∏ a ∈ S, z₁ a ≤ ∏ a ∈ S, z₂ a := fun S => by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hnn : 0 ≤ ∏ x ∈ s, z₁ x := Finset.prod_nonneg fun x _ => h0 x
      exact mul_le_mul (hle a) ih hnn ((h0 a).trans (hle a))
  exact Finset.sum_le_sum fun T _ => hprod T

/-- Evaluation of `esymm t z` when `t` coordinates equal `1`, one coordinate equals `δ`,
and all remaining coordinates equal `0`. -/
private lemma esymm_at_boundary {N t : ℕ} (ht : 1 ≤ t) (htN : t < N) (δ : ℚ) (hδ : 0 ≤ δ) :
    ∀ z : Fin N → ℚ, (∀ a, 0 ≤ z a ∧ z a ≤ 1) →
      (Finset.univ.filter fun a => z a = 1).card = t →
      (Finset.univ.filter fun a => 0 < z a ∧ z a < 1).card ≤ 1 →
      ∑ a : Fin N, z a = (t : ℚ) + δ →
      esymm t z = 1 + (t : ℚ) * δ := by
  intro z hz hones hfrac hsum
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hrest0 : ∀ a, z a ≠ 1 → z a = 0 := by
      intro a hne
      have htot := hsum
      let ones := Finset.univ.filter fun x => z x = 1
      have hsplit : ∑ x : Fin N, z x = (∑ x ∈ ones, z x) + ∑ x ∈ onesᶜ, z x :=
        (Finset.sum_add_sum_compl ones z).symm
      have hon : ∑ x ∈ ones, z x = (t : ℚ) := by
        rw [Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2]
        simp [ones, hones]
      rw [hsplit, hon, add_zero] at htot
      have hc0 : ∑ x ∈ onesᶜ, z x = 0 := by linarith
      have ham : a ∈ onesᶜ := Finset.mem_compl.mpr (by simp [ones, hne])
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => (hz x).1).mp hc0 a ham
    unfold esymm
    let ones := Finset.univ.filter fun x => z x = 1
    rw [Finset.sum_eq_single ones]
    · simp only [add_zero, mul_zero]
      exact Finset.prod_eq_one fun x hx => (Finset.mem_filter.mp hx).2
    · intro T hTm hne
      have hTc := (Finset.mem_powersetCard.mp hTm).2
      have hnot_sub : ¬ T ⊆ ones := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [hones, hTc]))
      obtain ⟨x, hxT, hxno⟩ := Finset.not_subset.mp hnot_sub
      have hzx0 : z x = 0 := hrest0 x (by simp [ones] at hxno; exact hxno)
      exact Finset.prod_eq_zero hxT hzx0
    · intro hn; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hones⟩) hn
  · have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    let ones := Finset.univ.filter fun x => z x = 1
    let frac := Finset.univ.filter fun x => 0 < z x ∧ z x < 1
    have hsplit : ∑ x : Fin N, z x = (∑ x ∈ ones, z x) + ∑ x ∈ onesᶜ, z x :=
      (Finset.sum_add_sum_compl ones z).symm
    have hon : ∑ x ∈ ones, z x = (t : ℚ) := by
      rw [Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2]
      simp [ones, hones]
    have hcomp_sum : ∑ x ∈ onesᶜ, z x = δ := by linarith
    have hfrac_ne : frac.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ x ∈ onesᶜ, z x = 0 := fun x hx => by
        have hne1 : z x ≠ 1 := by simp [ones] at hx; exact hx
        have hnfrac : ¬ (0 < z x ∧ z x < 1) := by
          intro h; have : x ∈ frac := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
          simp [hempty] at this
        have ⟨h0, h1⟩ := hz x
        have hlt1 : z x < 1 := lt_of_le_of_ne h1 hne1
        by_contra hne0
        exact hnfrac ⟨lt_of_le_of_ne h0 (Ne.symm hne0), hlt1⟩
      rw [Finset.sum_eq_zero hall0] at hcomp_sum
      linarith
    have hfrac_card : frac.card = 1 := le_antisymm hfrac (Finset.card_pos.mpr hfrac_ne)
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hfrac_card
    have hb_mem : b ∈ frac := by simp [hb_eq]
    have hb_no : b ∉ ones := fun h => by
      have h1 := (Finset.mem_filter.mp h).2
      have h2 := (Finset.mem_filter.mp hb_mem).2.2
      linarith
    have hother0 : ∀ x, x ∉ ones → x ≠ b → z x = 0 := fun x hxno hxb => by
      have hne1 : z x ≠ 1 := by simp [ones] at hxno; exact hxno
      have hnfrac : x ∉ frac := by simp [hb_eq, hxb]
      have ⟨h0, h1⟩ := hz x
      by_contra hne0
      have hpos : 0 < z x := lt_of_le_of_ne h0 (Ne.symm hne0)
      have hlt1 : z x < 1 := lt_of_le_of_ne h1 hne1
      exact hnfrac (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, hlt1⟩)
    have hzb : z b = δ := by
      have hb_comp : b ∈ onesᶜ := Finset.mem_compl.mpr hb_no
      rw [← Finset.add_sum_erase onesᶜ z hb_comp] at hcomp_sum
      have her0 : ∑ x ∈ onesᶜ.erase b, z x = 0 := Finset.sum_eq_zero fun x hx =>
        hother0 x (Finset.mem_compl.mp (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
      linarith
    -- Compute esymm t z over subsets contained in insert b ones.
    let sub1 := (Finset.univ.powersetCard t).filter fun T => T ⊆ ones
    let sub2 := (Finset.univ.powersetCard t).filter fun T => b ∈ T ∧ T.erase b ⊆ ones
    have hd : Disjoint sub1 sub2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => hb_no (h1 h2.1)
    have hrest0 : ∀ T ∈ Finset.univ.powersetCard t, T ∉ sub1 ∪ sub2 → ∏ x ∈ T, z x = 0 := by
      intro T hTm hn
      simp only [Finset.mem_union, sub1, sub2, Finset.mem_filter, not_or, not_and] at hn
      by_cases hbT : b ∈ T
      · have hnot : ¬ T.erase b ⊆ ones := hn.2 hTm hbT
        obtain ⟨x, hxE, hxno⟩ := Finset.not_subset.mp hnot
        exact Finset.prod_eq_zero (Finset.mem_erase.mp hxE).2
          (hother0 x hxno (Finset.mem_erase.mp hxE).1)
      · have hnot : ¬ T ⊆ ones := hn.1 hTm
        obtain ⟨x, hxT, hxno⟩ := Finset.not_subset.mp hnot
        exact Finset.prod_eq_zero hxT (hother0 x hxno (fun h => hbT (h ▸ hxT)))
    unfold esymm
    have hsum_eq : ∑ T ∈ Finset.univ.powersetCard t, ∏ x ∈ T, z x =
        (∑ T ∈ sub1, ∏ x ∈ T, z x) + ∑ T ∈ sub2, ∏ x ∈ T, z x := by
      rw [← Finset.sum_union hd]
      refine (Finset.sum_subset (fun T hT => ?_) (fun T hTm hn => hrest0 T hTm hn)).symm
      rcases Finset.mem_union.mp hT with h | h <;> exact (Finset.mem_filter.mp h).1
    rw [hsum_eq]
    have hs1 : ∑ T ∈ sub1, ∏ x ∈ T, z x = 1 := by
      have hsub1_eq : sub1 = {ones} := by
        ext T; simp only [sub1, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_singleton]; constructor
        · rintro ⟨⟨_, hTc⟩, hsub⟩
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hones, hTc])
        · rintro rfl; exact ⟨⟨Finset.subset_univ _, hones⟩, Subset.rfl⟩
      rw [hsub1_eq, Finset.sum_singleton]
      exact Finset.prod_eq_one fun x hx => (Finset.mem_filter.mp hx).2
    have hs2 : ∑ T ∈ sub2, ∏ x ∈ T, z x = (t : ℚ) * δ := by
      have hbij : ∑ T ∈ sub2, ∏ x ∈ T, z x = ∑ S ∈ ones.powersetCard (t - 1), δ := by
        refine Finset.sum_bij (fun T _ => T.erase b) ?_ ?_ ?_ ?_
        · intro T hT
          have ⟨hTm, hbT, hsub⟩ := Finset.mem_filter.mp hT
          have hTc := (Finset.mem_powersetCard.mp hTm).2
          exact Finset.mem_powersetCard.mpr ⟨hsub, by rw [Finset.card_erase_of_mem hbT]; omega⟩
        · intro T1 hT1 T2 hT2 heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp hT1).2.1,
            ← Finset.insert_erase (Finset.mem_filter.mp hT2).2.1, heq]
        · intro S hS
          have ⟨hsub, hSc⟩ := Finset.mem_powersetCard.mp hS
          have hnbS : b ∉ S := fun h => hb_no (hsub h)
          refine ⟨insert b S, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [Finset.card_insert_of_notMem hnbS]; omega⟩,
              Finset.mem_insert_self b S, by rw [Finset.erase_insert hnbS]; exact hsub⟩,
            Finset.erase_insert hnbS⟩
        · intro T hT
          have ⟨_, hbT, hsub⟩ := Finset.mem_filter.mp hT
          rw [← Finset.mul_prod_erase T z hbT, hzb,
            Finset.prod_eq_one fun x hx => (Finset.mem_filter.mp (hsub hx)).2, mul_one]
      rw [hbij, Finset.sum_const, Finset.card_powersetCard, hones, nsmul_eq_mul]
      have hch : Nat.choose t (t - 1) = t := by
        rw [← Nat.choose_symm (by omega : t - 1 ≤ t)]
        have : t - (t - 1) = 1 := by omega
        rw [this, Nat.choose_one_right]
      rw [hch]
    rw [hs1, hs2]

/-- **Elementary symmetric boundary-pushing inequality:**
for `1 ≤ t < N`, `1 ≤ γ < 2`, and `z : Fin N → ℚ` in `[0, 1]^N` with
`∑ z ≥ t - 1 + γ`, we have `esymm t z ≥ 1 + t * (γ - 1)`. -/
theorem esymm_lower_bound {N t : ℕ} (ht : 1 ≤ t) (htN : t < N) {γ : ℚ}
    (hγ1 : 1 ≤ γ) (hγ2 : γ < 2) (z : Fin N → ℚ)
    (hz : ∀ a, 0 ≤ z a ∧ z a ≤ 1)
    (hsum : (t - 1 : ℚ) + γ ≤ ∑ a : Fin N, z a) :
    1 + (t : ℚ) * (γ - 1) ≤ esymm t z := by
  -- First reduce sum to exact target C = (t - 1) + γ by shrinking coordinates.
  have hex_exact : ∃ z0 : Fin N → ℚ, (∀ a, 0 ≤ z0 a ∧ z0 a ≤ 1) ∧
      (∀ a, z0 a ≤ z a) ∧ ∑ a : Fin N, z0 a = (t - 1 : ℚ) + γ := by
    have hC_nn : 0 ≤ (t - 1 : ℚ) + γ := by linarith [show (1 : ℚ) ≤ t by exact_mod_cast ht]
    have hsum_pos : 0 < ∑ a : Fin N, z a := by
      linarith [show (1 : ℚ) ≤ (t : ℚ) by exact_mod_cast ht, hγ1, hsum]
    let s : ℚ := ((t - 1 : ℚ) + γ) / ∑ a : Fin N, z a
    have hs0 : 0 ≤ s := div_nonneg hC_nn (le_of_lt hsum_pos)
    have hs1 : s ≤ 1 := (div_le_one hsum_pos).mpr hsum
    refine ⟨fun a => s * z a, fun a => ⟨mul_nonneg hs0 (hz a).1,
      (mul_le_mul_of_nonneg_right hs1 (hz a).1).trans (by linarith [(hz a).2])⟩,
      fun a => mul_le_of_le_one_left (hz a).1 hs1, ?_⟩
    rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ (ne_of_gt hsum_pos)
  obtain ⟨z0, hz0, hz0_le, hz0_sum⟩ := hex_exact
  suffices hmin : 1 + (t : ℚ) * (γ - 1) ≤ esymm t z0 from
    hmin.trans (esymm_mono (fun a => (hz0 a).1) hz0_le)
  -- Strong induction on the number of fractional entries in (0, 1).
  let fracCount (y : Fin N → ℚ) : ℕ :=
    (Finset.univ.filter fun a => 0 < y a ∧ y a < 1).card
  have hind : ∀ k : ℕ, ∀ y : Fin N → ℚ, fracCount y = k →
      (∀ a, 0 ≤ y a ∧ y a ≤ 1) → ∑ a : Fin N, y a = (t - 1 : ℚ) + γ →
      1 + (t : ℚ) * (γ - 1) ≤ esymm t y := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y hyk hy hysum
      by_cases hle1 : fracCount y ≤ 1
      · -- At most 1 fractional entry: exact boundary evaluation.
        let ones := Finset.univ.filter fun a => y a = 1
        let frac := Finset.univ.filter fun a => 0 < y a ∧ y a < 1
        have hcomp_bound : 0 ≤ ∑ a ∈ onesᶜ, y a ∧ ∑ a ∈ onesᶜ, y a < 1 := by
          have hnn : 0 ≤ ∑ a ∈ onesᶜ, y a := Finset.sum_nonneg fun a _ => (hy a).1
          have hlt : ∑ a ∈ onesᶜ, y a < 1 := by
            by_cases hfe : frac = ∅
            · have hz0' : ∀ a ∈ onesᶜ, y a = 0 := fun a ha => by
                have hne1 : y a ≠ 1 := by simp [ones] at ha; exact ha
                have : a ∉ frac := by simp [hfe]
                simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at this
                have ⟨h0, h1⟩ := hy a
                have hlt1 : y a < 1 := lt_of_le_of_ne h1 hne1
                by_contra hne0; exact absurd hlt1 (this (lt_of_le_of_ne h0 (Ne.symm hne0)))
              rw [Finset.sum_eq_zero hz0']; norm_num
            · have hfc1 : frac.card = 1 :=
                le_antisymm hle1 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfe))
              obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hfc1
              have hbm : b ∈ frac := by simp [hb]
              have hbn : b ∉ ones := fun h => by linarith [(Finset.mem_filter.mp h).2,
                (Finset.mem_filter.mp hbm).2.2]
              have hbcomp : b ∈ onesᶜ := Finset.mem_compl.mpr hbn
              rw [← Finset.add_sum_erase onesᶜ y hbcomp]
              have h0 : ∑ a ∈ onesᶜ.erase b, y a = 0 := Finset.sum_eq_zero fun a ha => by
                have hab : a ≠ b := (Finset.mem_erase.mp ha).1
                have ha_no : a ∉ ones := Finset.mem_compl.mp (Finset.mem_erase.mp ha).2
                have hne1 : y a ≠ 1 := by simp [ones] at ha_no; exact ha_no
                have hnf : a ∉ frac := by simp [hb, hab]
                have ⟨h0, h1⟩ := hy a
                by_contra hne0
                exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ a,
                  lt_of_le_of_ne h0 (Ne.symm hne0), lt_of_le_of_ne h1 hne1⟩)
              rw [h0, add_zero]; exact (Finset.mem_filter.mp hbm).2.2
          exact ⟨hnn, hlt⟩
        have hsplit : ∑ a : Fin N, y a = (ones.card : ℚ) + ∑ a ∈ onesᶜ, y a := by
          rw [← Finset.sum_add_sum_compl ones y]
          congr 1
          rw [Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_eq : ones.card = t := by
          have h1 : (t : ℚ) ≤ (ones.card : ℚ) + ∑ a ∈ onesᶜ, y a := by linarith
          have h2 : (ones.card : ℚ) + ∑ a ∈ onesᶜ, y a < (t : ℚ) + 1 := by linarith
          have hc1 : (t : ℚ) - 1 < (ones.card : ℚ) := by linarith [hcomp_bound.2]
          have hc2 : (ones.card : ℚ) < (t : ℚ) + 1 := by linarith [hcomp_bound.1]
          have hn1 : t ≤ ones.card := by
            have : (t - 1 : ℤ) < (ones.card : ℤ) := by exact_mod_cast hc1
            omega
          have hn2 : ones.card ≤ t := by
            have : (ones.card : ℤ) < (t + 1 : ℤ) := by exact_mod_cast hc2
            omega
          exact le_antisymm hn2 hn1
        have hsum_t : ∑ a : Fin N, y a = (t : ℚ) + (γ - 1) := by linarith
        exact (esymm_at_boundary ht htN (γ - 1) (by linarith) y hy hcard_eq
          hle1 hsum_t).symm.le
      · -- At least 2 fractional entries: push a pair to the boundary preserving sum.
        have hge2 : 1 < fracCount y := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hge2
        have ⟨ha0, ha1⟩ := (Finset.mem_filter.mp ha).2
        have ⟨hb0, hb1⟩ := (Finset.mem_filter.mp hb).2
        let εp : ℚ := min (1 - y a) (y b)
        let εm : ℚ := min (y a) (1 - y b)
        have hεp_pos : 0 < εp := lt_min (by linarith) hb0
        have hεm_pos : 0 < εm := lt_min ha0 (by linarith)
        let C : ℚ := if 2 ≤ t then
            ∑ S ∈ Finset.powersetCard (t - 2) ((Finset.univ.erase a).erase b), ∏ x ∈ S, y x
          else 0
        have hC_nn : 0 ≤ C := by
          dsimp only [C]; split_ifs
          · exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun x _ => (hy x).1
          · exact le_refl 0
        let ε : ℚ := if y b ≤ y a then εp else -εm
        let y' : Fin N → ℚ := fun x => if x = a then y a + ε else if x = b then y b - ε else y x
        have hesymm_le : esymm t y' ≤ esymm t y := by
          have hsh := esymm_shift_eq (t := t) y hab ε
          change esymm t y' = esymm t y + (ε * (y b - y a) - ε ^ 2) * C at hsh
          have hquad : ε * (y b - y a) - ε ^ 2 ≤ 0 := by
            dsimp only [ε]; split_ifs with hba
            · have : εp * (y b - y a) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (le_of_lt hεp_pos) (by linarith)
              nlinarith [sq_nonneg εp]
            · have : (-εm) * (y b - y a) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              nlinarith [sq_nonneg εm]
          linarith [mul_nonpos_of_nonpos_of_nonneg hquad hC_nn]
        have hy'_bounds : ∀ x, 0 ≤ y' x ∧ y' x ≤ 1 := fun x => by
          dsimp only [y', ε]; split_ifs with hxa hxb hba
          · exact ⟨by linarith [hεp_pos], by linarith [min_le_left (1 - y a) (y b)]⟩
          · exact ⟨by linarith [min_le_left (y a) (1 - y b)], by linarith [hεm_pos]⟩
          · exact ⟨by linarith [min_le_right (1 - y a) (y b)], by linarith [hεp_pos]⟩
          · exact ⟨by linarith [hεm_pos], by linarith [min_le_right (y a) (1 - y b)]⟩
          · exact hy x
        have hy'_sum : ∑ x : Fin N, y' x = (t - 1 : ℚ) + γ := by
          have hb_ea : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          have hs1 : ∑ x : Fin N, y' x =
              y' a + (y' b + ∑ x ∈ (Finset.univ.erase a).erase b, y' x) := by
            rw [← Finset.add_sum_erase Finset.univ y' (Finset.mem_univ a),
              ← Finset.add_sum_erase (Finset.univ.erase a) y' hb_ea]
          have hs2 : ∑ x : Fin N, y x = y a + (y b + ∑ x ∈ (Finset.univ.erase a).erase b, y x) := by
            rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ a),
              ← Finset.add_sum_erase (Finset.univ.erase a) y hb_ea]
          have hrest_eq : ∑ x ∈ (Finset.univ.erase a).erase b, y' x =
              ∑ x ∈ (Finset.univ.erase a).erase b, y x :=
            Finset.sum_congr rfl fun x hx => by
              have hxb := (Finset.mem_erase.mp hx).1
              have hxa := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [y', hxa, hxb]
          have hya' : y' a = y a + ε := by simp [y']
          have hyb' : y' b = y b - ε := by simp [y', hab.symm]
          linarith
        have hlt_frac : fracCount y' < fracCount y := by
          let F1 := Finset.univ.filter fun x => 0 < y' x ∧ y' x < 1
          let F0 := Finset.univ.filter fun x => 0 < y x ∧ y x < 1
          have hsub : F1 ⊆ F0 := fun x hx => by
            have ⟨h0, h1⟩ := (Finset.mem_filter.mp hx).2
            by_cases hxa : x = a
            · subst hxa; exact ha
            · by_cases hxb : x = b
              · subst hxb; exact hb
              · simp [y', hxa, hxb] at h0 h1
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0, h1⟩
          have hnot : a ∉ F1 ∨ b ∉ F1 := by
            by_cases hba : y b ≤ y a
            · rcases min_cases (1 - y a) (y b) with ⟨he, _⟩ | ⟨he, _⟩
              · left; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and, y', ε,
                  ↓reduceIte, hba, εp, he]; intro ⟨_, hlt⟩; linarith
              · right; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and, y', ε,
                  hab.symm, ↓reduceIte, hba, εp, he]; intro ⟨hgt, _⟩; linarith
            · rcases min_cases (y a) (1 - y b) with ⟨he, _⟩ | ⟨he, _⟩
              · left; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and, y', ε,
                  ↓reduceIte, hba, εm, he]; intro ⟨hgt, _⟩; linarith
              · right; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and, y', ε,
                  hab.symm, ↓reduceIte, hba, εm, he]; intro ⟨_, hlt⟩; linarith
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩)
          rcases hnot with hn | hn
          · rw [show F1 = F0 from heq] at hn; exact hn ha
          · rw [show F1 = F0 from heq] at hn; exact hn hb
        exact (ih (fracCount y') (by omega) y' rfl hy'_bounds hy'_sum).trans hesymm_le
  exact hind (fracCount z0) z0 rfl hz0 hz0_sum

end EsymmLowerBound

section RankOneSharpBound

variable {F : Type*} [Field F]

/-- **Sharp rational-rank-one list bound** from `fibre-difference-rank.md`:
if `L` has `≥ 2` distinct degree-`≤ D` polynomials on `N` full size-`h` fibres of `X ^ h`,
each with `≥ A` hits where `h ≤ A - D < 2 * h`, and `ratRank (diffSpan L) h = 1`,
then there exists `1 ≤ t ≤ D / h + 1` such that
`(L.card : ℚ) ≤ C(N, t) / (1 + t * ((A - D) / h - 1))`. -/
theorem card_le_rank_one_sharp [DecidableEq F] {N h D A : ℕ}
    (hh : 0 < h) (hDA : D < A) (hgam1 : h ≤ A - D) (hgam2 : A - D < 2 * h)
    (hD_lt_Nh : D / h + 1 < N)
    (S : Fin N → Fin h → F) (z : Fin N → F) (w : Fin N → Fin h → F)
    (hz_inj : Function.Injective z)
    (hpow : ∀ a j, (S a j) ^ h = z a)
    (hS_inj : ∀ a, Function.Injective (S a))
    (L : Finset F[X])
    (hdeg : ∀ f ∈ L, f.natDegree ≤ D)
    (hhits : ∀ f ∈ L, A ≤ (Finset.univ.filter fun p : Fin N × Fin h =>
      f.eval (S p.1 p.2) = w p.1 p.2).card)
    (hcard : 2 ≤ L.card)
    (hR1 : ratRank (diffSpan L) h = 1) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ D / h + 1 ∧
      (L.card : ℚ) ≤ (Nat.choose N t : ℚ) /
        (1 + (t : ℚ) * (((A - D : ℕ) : ℚ) / (h : ℚ) - 1)) := by
  classical
  obtain ⟨H, hH_ne, _, hfac⟩ := exists_primitive_of_ratRank_eq_one hh (diffSpan L) hR1
  -- Bound H.natDegree ≤ D from any two distinct messages in L.
  obtain ⟨f1, hf1, f2, hf2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  obtain ⟨m12, hm12⟩ := hfac (f1 - f2) (sub_mem_diffSpan hf1 hf2)
  have hH_deg_le_D : H.natDegree ≤ D := by
    have hne : f1 - f2 ≠ 0 := sub_ne_zero.mpr h12
    have hmn : m12.comp (X ^ h) ≠ 0 := fun h0 => hne (by rw [hm12, h0, mul_zero])
    have hleD : (f1 - f2).natDegree ≤ D :=
      (Polynomial.natDegree_sub_le f1 f2).trans (max_le (hdeg f1 hf1) (hdeg f2 hf2))
    rw [hm12, Polynomial.natDegree_mul hH_ne hmn] at hleD
    omega
  let t : ℕ := (D - H.natDegree) / h + 1
  have ht1 : 1 ≤ t := Nat.succ_pos _
  have ht_le : t ≤ D / h + 1 := Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le D _)) 1
  have htN : t < N := lt_of_le_of_lt ht_le hD_lt_Nh
  -- For any two distinct f, g ∈ L, their multiplier has natDegree < t.
  have hmult_deg : ∀ f ∈ L, ∀ g ∈ L, f ≠ g →
      ∃ m : F[X], m ≠ 0 ∧ m.natDegree < t ∧ f - g = H * m.comp (X ^ h) := by
    intro f hf g hg hfg
    obtain ⟨m, hm⟩ := hfac (f - g) (sub_mem_diffSpan hf hg)
    have hne : f - g ≠ 0 := sub_ne_zero.mpr hfg
    have hm_ne : m ≠ 0 := fun h0 => hne (by simp [hm, h0])
    have hcomp_ne : m.comp (X ^ h) ≠ 0 := fun h0 => hne (by rw [hm, h0, mul_zero])
    have hdeg_fg : (f - g).natDegree ≤ D :=
      (Polynomial.natDegree_sub_le f g).trans (max_le (hdeg f hf) (hdeg g hg))
    have hdeg_comp : (m.comp (X ^ h)).natDegree = m.natDegree * h := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    rw [hm, Polynomial.natDegree_mul hH_ne hcomp_ne, hdeg_comp] at hdeg_fg
    refine ⟨m, hm_ne, ?_, hm⟩
    have : m.natDegree ≤ (D - H.natDegree) / h := by
      rw [Nat.le_div_iff_mul_le hh]; omega
    omega
  -- Per-fibre non-H-root hit counts cnt f a.
  let cnt (f : F[X]) (a : Fin N) : ℕ :=
    (Finset.univ.filter fun j : Fin h => H.eval (S a j) ≠ 0 ∧ f.eval (S a j) = w a j).card
  let zf (f : F[X]) (a : Fin N) : ℚ := (cnt f a : ℚ) / (h : ℚ)
  have hH_roots_le : (Finset.univ.filter fun p : Fin N × Fin h => H.eval (S p.1 p.2) = 0).card ≤
      H.natDegree := by
    let allS : Finset F := Finset.univ.image fun p : Fin N × Fin h => S p.1 p.2
    have hS_inj_all : Function.Injective fun p : Fin N × Fin h => S p.1 p.2 := by
      rintro ⟨a1, j1⟩ ⟨a2, j2⟩ heq
      have hz_eq : z a1 = z a2 := by
        have := congr_arg (· ^ h) heq
        simpa [hpow] using this
      have ha : a1 = a2 := hz_inj hz_eq
      subst ha
      have hj : j1 = j2 := hS_inj a1 heq
      subst hj; rfl
    calc (Finset.univ.filter fun p : Fin N × Fin h => H.eval (S p.1 p.2) = 0).card
        = ((Finset.univ.filter fun p : Fin N × Fin h => H.eval (S p.1 p.2) = 0).image
            fun p => S p.1 p.2).card :=
          (Finset.card_image_of_injective _ hS_inj_all).symm
      _ ≤ H.roots.toFinset.card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hH_ne]
          exact (Finset.mem_filter.mp hp).2
      _ ≤ H.roots.card := Multiset.toFinset_card_le _
      _ ≤ H.natDegree := Polynomial.card_roots' H
  let γ : ℚ := ((A - D : ℕ) : ℚ) / (h : ℚ)
  have hγ1 : 1 ≤ γ := (one_le_div (by exact_mod_cast hh)).mpr (by exact_mod_cast hgam1)
  have hγ2 : γ < 2 := (div_lt_iff₀ (by exact_mod_cast hh)).mpr (by exact_mod_cast hgam2)
  have hzf_esymm : ∀ f ∈ L, 1 + (t : ℚ) * (γ - 1) ≤ esymm t (zf f) := by
    intro f hf
    refine esymm_lower_bound ht1 htN hγ1 hγ2 (zf f) (fun a => ?_) ?_
    · refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
      refine (div_le_one (by exact_mod_cast hh)).mpr ?_
      have := Finset.card_le_univ (Finset.univ.filter fun j : Fin h =>
        H.eval (S a j) ≠ 0 ∧ f.eval (S a j) = w a j)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    · have hsum_cnt : ∑ a : Fin N, cnt f a =
          (Finset.univ.filter fun p : Fin N × Fin h =>
            H.eval (S p.1 p.2) ≠ 0 ∧ f.eval (S p.1 p.2) = w p.1 p.2).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [cnt]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have htot_ge : A - H.natDegree ≤ ∑ a : Fin N, cnt f a := by
        rw [hsum_cnt]
        let hits := Finset.univ.filter fun p : Fin N × Fin h => f.eval (S p.1 p.2) = w p.1 p.2
        let bad := Finset.univ.filter fun p : Fin N × Fin h => H.eval (S p.1 p.2) = 0
        have hsub : hits \ bad ⊆ Finset.univ.filter fun p : Fin N × Fin h =>
            H.eval (S p.1 p.2) ≠ 0 ∧ f.eval (S p.1 p.2) = w p.1 p.2 := by
          intro p hp
          have ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ p,
            by simp [bad] at hp2; exact hp2, (Finset.mem_filter.mp hp1).2⟩
        calc A - H.natDegree
            ≤ hits.card - bad.card :=
              (Nat.sub_le_sub_right (hhits f hf) _).trans (Nat.sub_le_sub_left hH_roots_le _)
          _ ≤ (hits \ bad).card := Finset.le_card_sdiff bad hits
          _ ≤ _ := Finset.card_le_card hsub
      have hht : (t - 1) * h + (A - D) ≤ A - H.natDegree := by
        have h1 : (D - H.natDegree) / h * h ≤ D - H.natDegree := Nat.div_mul_le_self _ _
        have ht_sub : t - 1 = (D - H.natDegree) / h := Nat.succ_sub_one _
        rw [ht_sub]; omega
      have hnat_sum : ((t - 1) * h + (A - D) : ℕ) ≤ ∑ a : Fin N, cnt f a :=
        hht.trans htot_ge
      have hq_sum : ∑ a : Fin N, zf f a = ((∑ a : Fin N, cnt f a : ℕ) : ℚ) / (h : ℚ) := by
        simp only [zf, div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
      rw [hq_sum]
      have hlhs_eq : (t - 1 : ℚ) + γ = (((t - 1) * h + (A - D) : ℕ) : ℚ) / (h : ℚ) := by
        have hne : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [γ]
        conv_rhs => rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht1]
        field_simp [hne]; ring
      rw [hlhs_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnat_sum) (Nat.cast_nonneg _)
  -- Double counting: each t-subset with one chosen non-H-root site per fibre hits ≤ 1 message.
  have huniq : ∀ T : Finset (Fin N), T.card = t → ∀ ch : Fin N → Fin h,
      (∀ a ∈ T, H.eval (S a (ch a)) ≠ 0) →
      (L.filter fun f => ∀ a ∈ T, f.eval (S a (ch a)) = w a (ch a)).card ≤ 1 := by
    intro T hTc ch hch
    refine Finset.card_le_one.mpr fun f hf g hg => ?_
    by_contra hfg
    obtain ⟨m, hm_ne, hm_deg, hfm⟩ := hmult_deg f (Finset.mem_filter.mp hf).1
      g (Finset.mem_filter.mp hg).1 hfg
    have hroots : T.image z ⊆ m.roots.toFinset := by
      intro rz hrz
      obtain ⟨a, haT, rfl⟩ := Finset.mem_image.mp hrz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hm_ne]
      have h1 := (Finset.mem_filter.mp hf).2 a haT
      have h2 := (Finset.mem_filter.mp hg).2 a haT
      have hev : (f - g).eval (S a (ch a)) = 0 := by simp [h1, h2]
      rw [hfm, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
        hpow a (ch a)] at hev
      exact (mul_eq_zero.mp hev).resolve_left (hch a haT)
    have hcard_r := Finset.card_le_card hroots
    rw [Finset.card_image_of_injective T hz_inj, hTc] at hcard_r
    have hle_deg := (Multiset.toFinset_card_le m.roots).trans (Polynomial.card_roots' m)
    omega
  have hprod_bound : ∀ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin N)),
      ∑ f ∈ L, ∏ a ∈ T, cnt f a ≤ h ^ t := by
    intro T hTm
    have hTc := (Finset.mem_powersetCard.mp hTm).2
    let choices : Finset (T → Fin h) := Finset.univ
    let good (f : F[X]) (ch : T → Fin h) : Prop :=
      ∀ a : T, H.eval (S a.1 (ch a)) ≠ 0 ∧ f.eval (S a.1 (ch a)) = w a.1 (ch a)
    have hcnt_eq : ∀ f : F[X], ∏ a ∈ T, cnt f a =
        (choices.filter fun ch => good f ch).card := by
      intro f
      let sets : T → Finset (Fin h) := fun a =>
        Finset.univ.filter fun j => H.eval (S a.1 j) ≠ 0 ∧ f.eval (S a.1 j) = w a.1 j
      have hp : ∏ a ∈ T, cnt f a = ∏ a : T, (sets a).card := by
        rw [← Finset.prod_attach T]; rfl
      rw [hp, ← Fintype.card_piFinset]
      refine Finset.card_bij (fun ch _ => fun a => ch a) ?_ ?_ ?_ |>.symm
      · intro ch hch
        rw [Fintype.mem_piFinset]
        intro a
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hch).2 a⟩
      · intro c1 _ c2 _ heq; exact heq
      · intro ch hch
        refine ⟨ch, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, rfl⟩
        exact (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hch) a)).2
    have hswap : ∑ f ∈ L, (choices.filter fun ch => good f ch).card =
        ∑ ch ∈ choices, (L.filter fun f => good f ch).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    calc ∑ f ∈ L, ∏ a ∈ T, cnt f a
        = ∑ ch ∈ choices, (L.filter fun f => good f ch).card := by
          simp_rw [hcnt_eq]; exact hswap
      _ ≤ ∑ _ch ∈ choices, 1 := by
          refine Finset.sum_le_sum fun ch _ => ?_
          by_cases hHok : ∀ a : T, H.eval (S a.1 (ch a)) ≠ 0
          · let ch' : Fin N → Fin h := fun a =>
              if ha : a ∈ T then ch ⟨a, ha⟩ else ⟨0, hh⟩
            have hch'_ok : ∀ a ∈ T, H.eval (S a (ch' a)) ≠ 0 := fun a ha => by
              simp [ch', ha, hHok ⟨a, ha⟩]
            have hsub : L.filter (fun f => good f ch) ⊆
                L.filter (fun f => ∀ a ∈ T, f.eval (S a (ch' a)) = w a (ch' a)) := by
              intro f hf
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, fun a ha => ?_⟩
              simp [ch', ha, ((Finset.mem_filter.mp hf).2 ⟨a, ha⟩).2]
            exact (Finset.card_le_card hsub).trans (huniq T hTc ch' hch'_ok)
          · have hempty : L.filter (fun f => good f ch) = ∅ := by
              ext f; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ hg; exact hHok fun a => (hg a).1
            simp [hempty]
      _ = h ^ t := by
          simp [choices, Fintype.card_pi, hTc]
  -- Aggregate over f ∈ L and T ∈ powersetCard t univ.
  have hht_pos : (0 : ℚ) < (h : ℚ) ^ t := pow_pos (by exact_mod_cast hh) t
  have hden_pos : (0 : ℚ) < 1 + (t : ℚ) * (γ - 1) := by
    nlinarith [show (0 : ℚ) < t by exact_mod_cast ht1, hγ1]
  have hmain : (L.card : ℚ) * (1 + (t : ℚ) * (γ - 1)) ≤ (Nat.choose N t : ℚ) := by
    have h1 : (L.card : ℚ) * (1 + (t : ℚ) * (γ - 1)) ≤ ∑ f ∈ L, esymm t (zf f) := by
      calc (L.card : ℚ) * (1 + (t : ℚ) * (γ - 1))
          = ∑ _f ∈ L, (1 + (t : ℚ) * (γ - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ L, esymm t (zf f) := Finset.sum_le_sum hzf_esymm
    have h2 : ∑ f ∈ L, esymm t (zf f) =
        (∑ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin N)),
          ((∑ f ∈ L, ∏ a ∈ T, cnt f a : ℕ) : ℚ)) / (h : ℚ) ^ t := by
      unfold esymm
      rw [Finset.sum_comm]
      simp only [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T hTm => ?_
      have hTc := (Finset.mem_powersetCard.mp hTm).2
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [zf, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hTc,
        Nat.cast_prod, inv_pow]
    have h3 : (∑ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin N)),
          ((∑ f ∈ L, ∏ a ∈ T, cnt f a : ℕ) : ℚ)) ≤
        (Nat.choose N t : ℚ) * (h : ℚ) ^ t := by
      calc _ ≤ ∑ _T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin N)), (h : ℚ) ^ t :=
            Finset.sum_le_sum fun T hTm => by exact_mod_cast hprod_bound T hTm
        _ = (Nat.choose N t : ℚ) * (h : ℚ) ^ t := by
            simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [h2] at h1
    exact h1.trans ((div_le_iff₀ hht_pos).mpr h3)
  exact ⟨t, ht1, ht_le, (le_div_iff₀ hden_pos).mpr hmain⟩

end RankOneSharpBound

section BLSSharp

/-- Exact rational monotonicity on `1 ≤ t ≤ 63`: for `N = 128` and `0 < ε < 1`,
`C(128, t) / (1 + t * ε) ≤ C(128, 64) / (1 + 64 * ε)`. -/
theorem choose128_ratio_le_64 {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℕ)
    (ht1 : 1 ≤ t) (ht64 : t ≤ 64) :
    (Nat.choose 128 t : ℚ) / (1 + (t : ℚ) * ε) ≤
      (Nat.choose 128 64 : ℚ) / (1 + 64 * ε) := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ 63 →
      (Nat.choose 128 k : ℚ) / (1 + (k : ℚ) * ε) ≤
        (Nat.choose 128 (k + 1) : ℚ) / (1 + ((k + 1 : ℕ) : ℚ) * ε) := by
    intro k hk1 hk63
    have hd1 : (0 : ℚ) < 1 + (k : ℚ) * ε := by positivity
    have hd2 : (0 : ℚ) < 1 + ((k + 1 : ℕ) : ℚ) * ε := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hch : (k + 1) * Nat.choose 128 (k + 1) = (128 - k) * Nat.choose 128 k := by
      have := Nat.choose_succ_right_eq 128 k
      linarith
    have hchQ : ((k + 1 : ℕ) : ℚ) * (Nat.choose 128 (k + 1) : ℚ) =
        ((128 - k : ℕ) : ℚ) * (Nat.choose 128 k : ℚ) := by exact_mod_cast hch
    have hck_pos : (0 : ℚ) ≤ (Nat.choose 128 k : ℚ) := Nat.cast_nonneg _
    have hk_le : (k : ℚ) ≤ 63 := by exact_mod_cast hk63
    have hk_ge : (1 : ℚ) ≤ k := by exact_mod_cast hk1
    have hdiff : ((k + 1 : ℕ) : ℚ) * (1 + ((k + 1 : ℕ) : ℚ) * ε) ≤
        ((128 - k : ℕ) : ℚ) * (1 + (k : ℚ) * ε) := by
      push_cast
      have h128 : ((128 - k : ℕ) : ℚ) = 128 - (k : ℚ) := by
        exact_mod_cast Nat.cast_sub (by omega : k ≤ 128)
      rw [h128]
      have hquad : 0 ≤ 2 * (k : ℚ) * (63 - (k : ℚ)) * ε :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (le_of_lt hε0)
      linarith
    have hk1_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hdiff hck_pos
    have hfinal : ((k + 1 : ℕ) : ℚ) *
        ((Nat.choose 128 k : ℚ) * (1 + ((k + 1 : ℕ) : ℚ) * ε)) ≤
        ((k + 1 : ℕ) : ℚ) *
        ((Nat.choose 128 (k + 1) : ℚ) * (1 + (k : ℚ) * ε)) := by
      calc ((k + 1 : ℕ) : ℚ) *
            ((Nat.choose 128 k : ℚ) * (1 + ((k + 1 : ℕ) : ℚ) * ε))
          = (((k + 1 : ℕ) : ℚ) * (1 + ((k + 1 : ℕ) : ℚ) * ε)) * (Nat.choose 128 k : ℚ) := by ring
        _ ≤ (((128 - k : ℕ) : ℚ) * (1 + (k : ℚ) * ε)) * (Nat.choose 128 k : ℚ) := hmul
        _ = (((128 - k : ℕ) : ℚ) * (Nat.choose 128 k : ℚ)) *
            (1 + (k : ℚ) * ε) := by ring
        _ = (((k + 1 : ℕ) : ℚ) * (Nat.choose 128 (k + 1) : ℚ)) *
            (1 + (k : ℚ) * ε) := by rw [← hchQ]
        _ = ((k + 1 : ℕ) : ℚ) *
            ((Nat.choose 128 (k + 1) : ℚ) * (1 + (k : ℚ) * ε)) := by ring
    exact le_of_mul_le_mul_left hfinal hk1_pos
  have hdesc : ∀ d : ℕ, d ≤ 64 - t →
      (Nat.choose 128 t : ℚ) / (1 + (t : ℚ) * ε) ≤
        (Nat.choose 128 (t + d) : ℚ) / (1 + ((t + d : ℕ) : ℚ) * ε) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (hstep (t + d) (by omega) (by omega))
  have h := hdesc (64 - t) le_rfl
  rw [show t + (64 - t) = 64 by omega] at h
  exact h

/-- Multiplicative check for `Nat.choose 128 64`, avoiding deep Pascal recursion. -/
def checkChoose128 : ℕ → ℕ → ℕ → Prop
  | 0, num, den => num = 23951146041928082866135587776380551750 * den
  | j + 1, num, den => checkChoose128 j (num * (128 - j)) (den * (j + 1))

/-- Exact value of `Nat.choose 128 64` via `64! * C(128, 64) = ∏_{j<64} (128 - j)`. -/
theorem choose128_64_eq : Nat.choose 128 64 = 23951146041928082866135587776380551750 := by
  have hprod : ∀ k : ℕ,
      (∏ j ∈ Finset.range k, (j + 1)) * Nat.choose 128 k = ∏ j ∈ Finset.range k, (128 - j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hch : Nat.choose 128 (k + 1) * (k + 1) = Nat.choose 128 k * (128 - k) :=
        Nat.choose_succ_right_eq 128 k
      calc (∏ j ∈ Finset.range k, (j + 1)) * (k + 1) * Nat.choose 128 (k + 1)
          = (∏ j ∈ Finset.range k, (j + 1)) * (Nat.choose 128 (k + 1) * (k + 1)) := by ring
        _ = (∏ j ∈ Finset.range k, (j + 1)) * (Nat.choose 128 k * (128 - k)) := by rw [hch]
        _ = ((∏ j ∈ Finset.range k, (j + 1)) * Nat.choose 128 k) * (128 - k) := by ring
        _ = (∏ j ∈ Finset.range k, (128 - j)) * (128 - k) := by rw [ih]
  have hden_pos : 0 < ∏ j ∈ Finset.range 64, (j + 1) :=
    Finset.prod_pos fun j _ => Nat.succ_pos j
  have hgo : ∀ m : ℕ, ∀ num den : ℕ,
      checkChoose128 m num den →
      num * (∏ j ∈ Finset.range m, (128 - j)) =
        23951146041928082866135587776380551750 * (den * ∏ j ∈ Finset.range m, (j + 1)) := by
    intro m
    induction m with
    | zero => intro num den h; simpa [checkChoose128] using h
    | succ m ih =>
      intro num den h
      have h1 := ih (num * (128 - m)) (den * (m + 1)) h
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc num * ((∏ j ∈ Finset.range m, (128 - j)) * (128 - m))
          = (num * (128 - m)) * (∏ j ∈ Finset.range m, (128 - j)) := by ring
        _ = 23951146041928082866135587776380551750 *
            ((den * (m + 1)) * ∏ j ∈ Finset.range m, (j + 1)) := h1
        _ = 23951146041928082866135587776380551750 *
            (den * ((∏ j ∈ Finset.range m, (j + 1)) * (m + 1))) := by ring
  have hok : checkChoose128 64 1 1 := by simp only [checkChoose128]
  have hmul : ∏ j ∈ Finset.range 64, (128 - j) =
      23951146041928082866135587776380551750 * (∏ j ∈ Finset.range 64, (j + 1)) := by
    simpa using hgo 64 1 1 hok
  have h64 := hprod 64
  apply Nat.eq_of_mul_eq_mul_left hden_pos
  rw [h64, hmul, mul_comm]

/-- Exact BLS rational-rank-one constant from `fibre-difference-rank.md`. -/
def BLS_R1_CAP : ℕ := 725770155553428100798824961374652798

/-- Exact check for all `1 ≤ t ≤ 64` at `N = 128, h = 2^23, D = 2^29 - 1, A = 549453955`. -/
theorem bls_rank_one_sharp_bound (t : ℕ) (ht1 : 1 ≤ t) (ht64 : t ≤ 64) :
    (Nat.choose 128 t : ℚ) /
        (1 + (t : ℚ) * (((549453955 - (2 ^ 29 - 1) : ℕ) : ℚ) / ((2 ^ 23 : ℕ) : ℚ) - 1)) <
      (BLS_R1_CAP + 1 : ℚ) := by
  let ε : ℚ := ((549453955 - (2 ^ 29 - 1) : ℕ) : ℚ) / ((2 ^ 23 : ℕ) : ℚ) - 1
  have hε0 : 0 < ε := by dsimp only [ε]; norm_num
  have hε1 : ε < 1 := by dsimp only [ε]; norm_num
  have hle := choose128_ratio_le_64 hε0 hε1 t ht1 ht64
  refine lt_of_le_of_lt hle ?_
  have hden : (0 : ℚ) < 1 + 64 * ε := by linarith
  rw [div_lt_iff₀ hden, choose128_64_eq]
  dsimp only [ε, BLS_R1_CAP]
  norm_num

/-- **End-to-end BLS rational-rank-one theorem:**
at `n = 2^30`, `N = 128` full size-`2^23` fibres, `k = 2^29`, `A = 549453955`,
every list with `ratRank (diffSpan L) (2^23) = 1` has size at most `BLS_R1_CAP`. -/
theorem bls_rank_one_card_le {F : Type*} [Field F] [DecidableEq F]
    (S : Fin 128 → Fin (2 ^ 23) → F) (z : Fin 128 → F) (w : Fin 128 → Fin (2 ^ 23) → F)
    (hz_inj : Function.Injective z)
    (hpow : ∀ a j, (S a j) ^ (2 ^ 23) = z a)
    (hS_inj : ∀ a, Function.Injective (S a))
    (L : Finset F[X])
    (hdeg : ∀ f ∈ L, f.natDegree ≤ 2 ^ 29 - 1)
    (hhits : ∀ f ∈ L, 549453955 ≤ (Finset.univ.filter fun p : Fin 128 × Fin (2 ^ 23) =>
      f.eval (S p.1 p.2) = w p.1 p.2).card)
    (hR1 : ratRank (diffSpan L) (2 ^ 23) = 1) :
    L.card ≤ BLS_R1_CAP := by
  by_cases h2 : 2 ≤ L.card
  · obtain ⟨t, ht1, ht64, hbound⟩ := card_le_rank_one_sharp
      (N := 128) (h := 2 ^ 23) (D := 2 ^ 29 - 1) (A := 549453955)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      S z w hz_inj hpow hS_inj L hdeg hhits h2 hR1
    have ht64' : t ≤ 64 := le_trans ht64 (by norm_num)
    have hlt := lt_of_le_of_lt hbound (bls_rank_one_sharp_bound t ht1 ht64')
    have hltN : L.card < BLS_R1_CAP + 1 := by exact_mod_cast hlt
    omega
  · unfold BLS_R1_CAP; omega

/-- Exactly `212` rational-rank-one families of size `BLS_R1_CAP` fit inside `B_BLS`. -/
theorem bls_rank_one_212_fit_in_budget :
    212 * BLS_R1_CAP ≤ B_BLS ∧ B_BLS < 213 * BLS_R1_CAP := by
  unfold BLS_R1_CAP B_BLS; norm_num

end BLSSharp

end ProximityGap.FibreRankOneSharp
