/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.EighthDyadicHeadDirections
import ArkLib.Research.ProximityGap.Frontier.MobiusSubgroupBound

/-!
# Birationality of near-saturated eighth-rate quartets at 671,088,640 errors

At length `n = 2^30`, dimension `k = 2^27`, degree `d = k - 1 = 134,217,727`, and error count
`e = 5k = 671,088,640`, any second-prime MCA overrun under the written quartet reduction requires
four rich polynomial heads with no three collinear and sorted deficits `(1, 1, 1, q)` (`1 ≤ q ≤ 5`),
giving core-incidence slack `0 ≤ s ≤ q - 1 ≤ 4` (`PowerSlopeCoincidences` previously ruled out
proper rational covers `q₀ ≥ 2` only at `s = 0`). This module closes **all** proper rational
decompositions (`q₀ = max (deg P) (deg Q) ≥ 2`) across **all five** profiles `0 ≤ s ≤ 4`:
1. `canonicalize_cover`, `coincidence_fibers_le` (`≤ 4 * ℓ`), and `fiber_repeated_slopes_le_two`.
2. `no_cover_deg_ge_three`: over any field, `q₀ ≥ 3` caps total labels at `1,989,134,162 < 2n`.
3. `quadratic_deck_involution`, `involution_cover_cap`, `no_quadratic_cover`, and
   `no_proper_rational_cover`: over `[CharP K p]` (`p > 2^40`), caps all `q₀ ≥ 2` covers below `2n`.

Scope: the theorems bound the number of site labels (scalars realized by one of four abstract heads
`W : Fin 4 → K[X] × K[X]` at some site) plus an arbitrary allowance `other ≤ 20,607,410`, for
quartets with total core incidence `n + 4d - s`. They do not mention `epsMCA` or `mcaDeltaStar`.
The reduction from an over-budget received pair at `671,088,640` errors to such a quartet is the
written quartet reduction and is not checked here; indecomposable quartets are not treated, so
safety at `671,088,640` errors is not decided.
-/
set_option autoImplicit false
set_option linter.style.longFile 1600
namespace ArkLib.ProximityGap.Frontier.CarbonMCAP2EighthCovers
open Finset Polynomial
open scoped Classical
open ArkLib.ProximityGap.Frontier.HalfPredecessorRateQuarterDeterminantMultiplicity
open ArkLib.ProximityGap.Frontier.EighthDyadicHeadDirections
open ProximityGap.MobiusSubgroupBound

/-- Evaluation-domain size `n = 2^30`. -/
abbrev n : ℕ := 1073741824
/-- Reed-Solomon dimension `k = 2^27` at rate `1/8`. -/
abbrev k : ℕ := 134217728
/-- Maximum polynomial degree `d = k - 1 = 134,217,727`. -/
abbrev d : ℕ := 134217727

/-! ## Section 1: Near-saturated site-multiplicity bounds (`0 ≤ s ≤ 4`) -/
private def bit (b : Fin 4 → Bool) (i : Fin 4) : ℕ := if b i then 1 else 0
private def bcount (b : Fin 4 → Bool) : ℕ := ∑ i, bit b i
private def bcharge (b : Fin 4 → Bool) (j : Fin 4) : ℕ :=
  bit b (triangleIndices j 0) + bit b (triangleIndices j 1) + bit b (triangleIndices j 2) - 1

private theorem point_partition : ∀ b : Fin 4 → Bool,
    (if bcount b = 0 then 1 else 0) + (if bcount b = 1 then 1 else 0) +
      (if bcount b = 2 then 1 else 0) + (if bcount b = 3 then 1 else 0) +
      (if bcount b = 4 then 1 else 0) = 1 ∧
    (if bcount b = 1 then 1 else 0) + 2 * (if bcount b = 2 then 1 else 0) +
      3 * (if bcount b = 3 then 1 else 0) + 4 * (if bcount b = 4 then 1 else 0) = bcount b ∧
    2 * (if bcount b = 2 then 1 else 0) + 5 * (if bcount b = 3 then 1 else 0) +
      8 * (if bcount b = 4 then 1 else 0) = ∑ j : Fin 4, bcharge b j := by decide

/-- Exact site-multiplicity bounds for all `0 ≤ s ≤ 4` and `r ≤ s`. -/
theorem near_saturated_multiplicity_bounds {s r x₀ x₁ x₂ x₃ x₄ : ℕ}
    (hs : s ≤ 4) (hr : r ≤ s) (hpart : x₀ + x₁ + x₂ + x₃ + x₄ = n)
    (hsum : x₁ + 2 * x₂ + 3 * x₃ + 4 * x₄ + s = n + 4 * d)
    (htri : 2 * x₂ + 5 * x₃ + 8 * x₄ ≤ 8 * d) :
    2 * x₀ + x₃ + 2 * x₄ ≤ 2 * s ∧ r + x₀ + x₃ + x₄ ≤ 12 ∧
    536870892 ≤ (x₂ + x₃ + x₄) - r ∧ x₁ ≤ 536870928 := by
  simp only [n, d] at *; omega

private noncomputable def headMult {K I : Type} [Field K]
    (dom : I ↪ K) (u v : I → K) (W : Fin 4 → K[X] × K[X]) (x : I) : ℕ :=
  (univ.filter fun i : Fin 4 => AgreesAt (u x) (v x) (dom x) (W i)).card

private noncomputable def multCount {K I : Type} [Field K] [Fintype I]
    (dom : I ↪ K) (u v : I → K) (W : Fin 4 → K[X] × K[X]) (j : ℕ) : ℕ :=
  (univ.filter fun x : I => headMult dom u v W x = j).card

private theorem physical_multiplicity_counts_of_tri_deg {K I : Type} [Field K] [Fintype I]
    (dom : I ↪ K) (u v : I → K) (W : Fin 4 → K[X] × K[X]) {D : ℕ}
    (htr_deg : ∀ j : Fin 4, (threeLineDeterminant
      (W (triangleIndices j 0)) (W (triangleIndices j 1))
      (W (triangleIndices j 2))).natDegree ≤ D)
    (htr : ∀ j : Fin 4, threeLineDeterminant
      (W (triangleIndices j 0)) (W (triangleIndices j 1)) (W (triangleIndices j 2)) ≠ 0) :
    multCount dom u v W 0 + multCount dom u v W 1 + multCount dom u v W 2 +
      multCount dom u v W 3 + multCount dom u v W 4 = Fintype.card I ∧
    multCount dom u v W 1 + 2 * multCount dom u v W 2 + 3 * multCount dom u v W 3 +
      4 * multCount dom u v W 4 = ∑ x : I, headMult dom u v W x ∧
    2 * multCount dom u v W 2 + 5 * multCount dom u v W 3 +
      8 * multCount dom u v W 4 ≤ 4 * D := by
  let b (x : I) (i : Fin 4) : Bool := decide (AgreesAt (u x) (v x) (dom x) (W i))
  have hm (x : I) : bcount (b x) = headMult dom u v W x := by
    dsimp only [headMult]
    rw [Finset.card_filter]; simp only [bcount, bit, b]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : AgreesAt (u x) (v x) (dom x) (W i) <;> simp [h]
  have hxc (j : ℕ) : multCount dom u v W j = ∑ x : I, if bcount (b x) = j then 1 else 0 := by
    simp only [multCount, ← hm, Finset.card_filter]
  have hp1 := Finset.sum_congr (s₁ := (univ : Finset I)) rfl fun x _ => (point_partition (b x)).1
  have hp2 := Finset.sum_congr (s₁ := (univ : Finset I)) rfl fun x _ => (point_partition (b x)).2.1
  have hp3 := Finset.sum_congr (s₁ := (univ : Finset I)) rfl fun x _ => (point_partition (b x)).2.2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hp1 hp2 hp3
  have hface (j : Fin 4) : (∑ x : I, bcharge (b x) j) ≤ D := by
    have h1 := sum_coreCount_sub_one_le_natDegree dom u v
      (W (triangleIndices j 0)) (W (triangleIndices j 1)) (W (triangleIndices j 2)) univ (htr j)
    have heq : ∀ x : I, bcharge (b x) j = coreCount (u x) (v x) (dom x)
        (W (triangleIndices j 0)) (W (triangleIndices j 1)) (W (triangleIndices j 2)) - 1 := by
      intro x; simp [bcharge, bit, b, coreCount]
    simp_rw [heq]; exact h1.trans (htr_deg j)
  have hsum4 : (∑ x : I, ∑ j : Fin 4, bcharge (b x) j) ≤ 4 * D := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin 4, ∑ x : I, bcharge (b x) j ≤ ∑ _j : Fin 4, D :=
          Finset.sum_le_sum fun j _ => hface j
      _ = 4 * D := by simp [Finset.sum_const, smul_eq_mul]
  have hm_sum : (∑ x : I, bcount (b x)) = ∑ x : I, headMult dom u v W x :=
    Finset.sum_congr rfl fun x _ => hm x
  simp only [← hxc, hm_sum] at hp1 hp2 hp3
  exact ⟨hp1, hp2, hp3.le.trans hsum4⟩

/-- Physical 4-head core counts satisfy the partition, total-core, and 4-triangle bounds. -/
theorem physical_multiplicity_counts {K I : Type} [Field K] [Fintype I]
    (dom : I ↪ K) (u v : I → K) (W : Fin 4 → K[X] × K[X])
    (hdeg : ∀ i, (W i).1.natDegree ≤ d ∧ (W i).2.natDegree ≤ d)
    (htr : ∀ j : Fin 4, threeLineDeterminant
      (W (triangleIndices j 0)) (W (triangleIndices j 1)) (W (triangleIndices j 2)) ≠ 0) :
    multCount dom u v W 0 + multCount dom u v W 1 + multCount dom u v W 2 +
      multCount dom u v W 3 + multCount dom u v W 4 = Fintype.card I ∧
    multCount dom u v W 1 + 2 * multCount dom u v W 2 + 3 * multCount dom u v W 3 +
      4 * multCount dom u v W 4 = ∑ x : I, headMult dom u v W x ∧
    2 * multCount dom u v W 2 + 5 * multCount dom u v W 3 +
      8 * multCount dom u v W 4 ≤ 8 * d := by
  have htr_deg : ∀ j : Fin 4, (threeLineDeterminant
      (W (triangleIndices j 0)) (W (triangleIndices j 1))
      (W (triangleIndices j 2))).natDegree ≤ 2 * d := fun j => by
    have h2 := natDegree_threeLineDeterminant_le_two_mul_sub_two (k := d + 1)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 0)).1)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 0)).2)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 1)).1)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 1)).2)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 2)).1)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 2)).2)
    omega
  obtain ⟨hp1, hp2, hp3⟩ := physical_multiplicity_counts_of_tri_deg dom u v W htr_deg htr
  exact ⟨hp1, hp2, hp3.trans (by ring_nf; exact le_rfl)⟩

/-! ## Section 2: Homogeneous rational pullbacks `homogComp` and projective evaluation -/
section HomogComp
variable {K : Type} [Field K]

/-- Homogeneous degree-`ℓ` pullback `∑_{j=0}^ℓ f_j P^j Q^{ℓ-j}` of `f` along `(P, Q)`. -/
noncomputable def homogComp (f : K[X]) (ℓ : ℕ) (P Q : K[X]) : K[X] :=
  ∑ j ∈ range (ℓ + 1), C (f.coeff j) * P ^ j * Q ^ (ℓ - j)

/-- Projective point `[P(x) : Q(x)] ∈ Option K` (`none` = `[1 : 0]`, `some c` = `[c : 1]`). -/
noncomputable def projMap (P Q : K[X]) (x : K) : Option K :=
  if Q.eval x = 0 then none else some (P.eval x / Q.eval x)

/-- Evaluation of a degree-`≤ ℓ` polynomial on `Option K` (`none` reads `coeff ℓ`). -/
noncomputable def evalProj (f : K[X]) (ℓ : ℕ) (y : Option K) : K :=
  match y with | some c => f.eval c | none => f.coeff ℓ

/-- Nonvanishing projective scale factor at `x : K`. -/
noncomputable def scaleAt (ℓ : ℕ) (P Q : K[X]) (x : K) : K :=
  if Q.eval x = 0 then (P.eval x) ^ ℓ else (Q.eval x) ^ ℓ

theorem scaleAt_ne_zero {P Q : K[X]} (hcop : IsCoprime P Q) (ℓ : ℕ) (x : K) :
    scaleAt ℓ P Q x ≠ 0 := by
  unfold scaleAt; split_ifs with hq
  · obtain ⟨u, v, huv⟩ := hcop; have hv := congrArg (Polynomial.eval x) huv
    simp only [eval_add, eval_mul, eval_one, hq, mul_zero, add_zero] at hv
    exact pow_ne_zero ℓ (fun h0 => by simp [h0] at hv)
  · exact pow_ne_zero ℓ hq

theorem eval_homogComp {f P Q : K[X]} {ℓ : ℕ} (hf : f.natDegree ≤ ℓ) (x : K) :
    (homogComp f ℓ P Q).eval x = scaleAt ℓ P Q x * evalProj f ℓ (projMap P Q x) := by
  unfold homogComp scaleAt projMap evalProj
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C]
  split_ifs with hq
  · rw [Finset.sum_eq_single ℓ]
    · simp [mul_comm]
    · intro j hj hne; have hlt : j < ℓ := by have hmem := mem_range.mp hj; omega
      rw [hq, zero_pow (by omega : ℓ - j ≠ 0), mul_zero]
    · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_self ℓ)) hnot
  · dsimp only; rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : j ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hqpow : (Q.eval x) ^ j ≠ 0 := pow_ne_zero j hq
    rw [div_pow, show (Q.eval x) ^ ℓ = (Q.eval x) ^ j * (Q.eval x) ^ (ℓ - j) by
      rw [← pow_add, Nat.add_sub_of_le hle]]
    calc f.coeff j * P.eval x ^ j * Q.eval x ^ (ℓ - j)
        = (Q.eval x ^ j * (P.eval x ^ j / Q.eval x ^ j)) * f.coeff j * Q.eval x ^ (ℓ - j) := by
          rw [mul_div_cancel₀ _ hqpow]; ring
      _ = Q.eval x ^ j * Q.eval x ^ (ℓ - j) * (f.coeff j * (P.eval x ^ j / Q.eval x ^ j)) := by ring

@[simp]
theorem homogComp_zero (ℓ : ℕ) (P Q : K[X]) : homogComp (0 : K[X]) ℓ P Q = 0 := by simp [homogComp]

theorem homogComp_add (f g : K[X]) (ℓ : ℕ) (P Q : K[X]) :
    homogComp (f + g) ℓ P Q = homogComp f ℓ P Q + homogComp g ℓ P Q := by
  unfold homogComp; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_add, map_add]; ring

theorem homogComp_sub (f g : K[X]) (ℓ : ℕ) (P Q : K[X]) :
    homogComp (f - g) ℓ P Q = homogComp f ℓ P Q - homogComp g ℓ P Q := by
  unfold homogComp; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_sub, map_sub]; ring

theorem homogComp_C_mul (c : K) (f : K[X]) (ℓ : ℕ) (P Q : K[X]) :
    homogComp (C c * f) ℓ P Q = C c * homogComp f ℓ P Q := by
  unfold homogComp; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul, C_mul]; ring

theorem homogComp_mul {f g : K[X]} {ℓ m : ℕ} (hf : f.natDegree ≤ ℓ) (hg : g.natDegree ≤ m)
    (P Q : K[X]) : homogComp f ℓ P Q * homogComp g m P Q = homogComp (f * g) (ℓ + m) P Q := by
  unfold homogComp; rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S := range (ℓ + 1) ×ˢ range (m + 1)
  have hmaps : ∀ p ∈ S, p.1 + p.2 ∈ range (ℓ + m + 1) := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_product.mp hp; simp only [mem_range] at h1 h2 ⊢; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun u _ => ?_
  have hterm : ∀ p ∈ S.filter (fun p => p.1 + p.2 = u),
      (C (f.coeff p.1) * P ^ p.1 * Q ^ (ℓ - p.1)) * (C (g.coeff p.2) * P ^ p.2 * Q ^ (m - p.2)) =
      C (f.coeff p.1 * g.coeff p.2) * (P ^ u * Q ^ (ℓ + m - u)) := fun p hp => by
    obtain ⟨hpS, hsum⟩ := mem_filter.mp hp; obtain ⟨h1, h2⟩ := mem_product.mp hpS
    simp only [mem_range] at h1 h2; have hsub : (ℓ - p.1) + (m - p.2) = ℓ + m - u := by omega
    calc (C (f.coeff p.1) * P ^ p.1 * Q ^ (ℓ - p.1)) * (C (g.coeff p.2) * P ^ p.2 * Q ^ (m - p.2))
        = (C (f.coeff p.1) * C (g.coeff p.2)) * (P ^ p.1 * P ^ p.2) *
            (Q ^ (ℓ - p.1) * Q ^ (m - p.2)) := by ring
      _ = C (f.coeff p.1 * g.coeff p.2) * P ^ (p.1 + p.2) * Q ^ ((ℓ - p.1) + (m - p.2)) := by
          rw [← C_mul, ← pow_add, ← pow_add]
      _ = C (f.coeff p.1 * g.coeff p.2) * (P ^ u * Q ^ (ℓ + m - u)) := by rw [hsum, hsub, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, Polynomial.coeff_mul]
  have hcoeff_eq : (∑ x ∈ S.filter (fun p => p.1 + p.2 = u), f.coeff x.1 * g.coeff x.2) =
      ∑ x ∈ Finset.antidiagonal u, f.coeff x.1 * g.coeff x.2 := by
    refine Finset.sum_subset (fun _ hp => Finset.mem_antidiagonal.mpr (mem_filter.mp hp).2)
      fun x hx hnot => ?_
    have hsum : x.1 + x.2 = u := Finset.mem_antidiagonal.mp hx
    have hout : ¬ (x.1 < ℓ + 1 ∧ x.2 < m + 1) := fun hboth =>
      hnot (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hboth.1, mem_range.mpr hboth.2⟩, hsum⟩)
    by_cases hx1 : ℓ < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hx1), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by omega)), mul_zero]
  rw [hcoeff_eq, mul_assoc]

/-- The 3-line determinant commutes with `homogComp` up to `h^2`. -/
theorem threeLineDeterminant_homogComp (B₀ : K[X] × K[X]) (h P Q : K[X]) (ℓ : ℕ)
    (W₀ : Fin 4 → K[X] × K[X]) (hdeg : ∀ i, (W₀ i).1.natDegree ≤ ℓ ∧ (W₀ i).2.natDegree ≤ ℓ)
    (i₀ i₁ i₂ : Fin 4) :
    let W (i : Fin 4) : K[X] × K[X] :=
      (B₀.1 + h * homogComp (W₀ i).1 ℓ P Q, B₀.2 + h * homogComp (W₀ i).2 ℓ P Q)
    threeLineDeterminant (W i₀) (W i₁) (W i₂) =
      h ^ 2 * homogComp (threeLineDeterminant (W₀ i₀) (W₀ i₁) (W₀ i₂)) (2 * ℓ) P Q := by
  intro W
  have hd (a b : Fin 4) :
      ((W₀ a).1 - (W₀ b).1).natDegree ≤ ℓ ∧ ((W₀ a).2 - (W₀ b).2).natDegree ≤ ℓ :=
    ⟨(natDegree_sub_le _ _).trans (max_le (hdeg a).1 (hdeg b).1),
     (natDegree_sub_le _ _).trans (max_le (hdeg a).2 (hdeg b).2)⟩
  have h1 : (W i₁).1 - (W i₀).1 = h * homogComp ((W₀ i₁).1 - (W₀ i₀).1) ℓ P Q := by
    dsimp [W]; rw [homogComp_sub]; ring
  have h2 : (W i₂).2 - (W i₀).2 = h * homogComp ((W₀ i₂).2 - (W₀ i₀).2) ℓ P Q := by
    dsimp [W]; rw [homogComp_sub]; ring
  have h3 : (W i₁).2 - (W i₀).2 = h * homogComp ((W₀ i₁).2 - (W₀ i₀).2) ℓ P Q := by
    dsimp [W]; rw [homogComp_sub]; ring
  have h4 : (W i₂).1 - (W i₀).1 = h * homogComp ((W₀ i₂).1 - (W₀ i₀).1) ℓ P Q := by
    dsimp [W]; rw [homogComp_sub]; ring
  unfold threeLineDeterminant; rw [h1, h2, h3, h4]
  have hm1 := homogComp_mul (hd i₁ i₀).1 (hd i₂ i₀).2 P Q
  have hm2 := homogComp_mul (hd i₁ i₀).2 (hd i₂ i₀).1 P Q
  rw [show ℓ + ℓ = 2 * ℓ by ring] at hm1 hm2
  rw [show (h * homogComp ((W₀ i₁).1 - (W₀ i₀).1) ℓ P Q) *
      (h * homogComp ((W₀ i₂).2 - (W₀ i₀).2) ℓ P Q) -
      (h * homogComp ((W₀ i₁).2 - (W₀ i₀).2) ℓ P Q) *
      (h * homogComp ((W₀ i₂).1 - (W₀ i₀).1) ℓ P Q) =
      h ^ 2 * (homogComp ((W₀ i₁).1 - (W₀ i₀).1) ℓ P Q *
        homogComp ((W₀ i₂).2 - (W₀ i₀).2) ℓ P Q -
        homogComp ((W₀ i₁).2 - (W₀ i₀).2) ℓ P Q *
        homogComp ((W₀ i₂).1 - (W₀ i₀).1) ℓ P Q) by ring, hm1, hm2, ← homogComp_sub]

/-! ## Section 3: Canonicalization of coprime rational covers -/
/-- Exact degree of `homogComp f ℓ P Q` when `P.natDegree = q₀ > Q.natDegree` and
`f.coeff ℓ ≠ 0`. -/
theorem natDegree_homogComp_eq {f P Q : K[X]} {ℓ q₀ : ℕ}
    (hq₀ : 1 ≤ q₀) (hP : P.natDegree = q₀) (hQ : Q.natDegree < q₀) (htop : f.coeff ℓ ≠ 0) :
    (homogComp f ℓ P Q).natDegree = ℓ * q₀ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · simp [homogComp]
  · have hPne : P ≠ 0 := fun h0 => by simp [h0] at hP; omega
    unfold homogComp; rw [Finset.sum_range_succ]
    have hlast : (C (f.coeff ℓ) * P ^ ℓ * Q ^ (ℓ - ℓ)).natDegree = ℓ * q₀ := by
      simp only [Nat.sub_self, pow_zero, mul_one]
      rw [natDegree_C_mul htop,
        natDegree_pow' (pow_ne_zero ℓ (leadingCoeff_ne_zero.mpr hPne)), hP]
    have hpos : 0 < ℓ * q₀ := Nat.mul_pos hℓpos hq₀
    have hinit : (∑ j ∈ range ℓ, C (f.coeff j) * P ^ j * Q ^ (ℓ - j)).natDegree < ℓ * q₀ := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (range ℓ) _ ?_)
        (Nat.sub_lt hpos (by decide : 0 < 1))
      intro j hj
      have hjlt : j < ℓ := mem_range.mp hj
      have h1 : (C (f.coeff j) * P ^ j).natDegree ≤ j * q₀ :=
        (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by rw [hP]))
      have h2 : (Q ^ (ℓ - j)).natDegree ≤ (ℓ - j) * (q₀ - 1) :=
        natDegree_pow_le.trans (Nat.mul_le_mul_left _ (by omega))
      refine natDegree_mul_le.trans ((Nat.add_le_add h1 h2).trans ?_)
      have hident : j * q₀ + (ℓ - j) * (q₀ - 1) + (ℓ - j) = ℓ * q₀ := by
        have hq1 : (q₀ - 1) + 1 = q₀ := by omega
        calc j * q₀ + (ℓ - j) * (q₀ - 1) + (ℓ - j) = j * q₀ + (ℓ - j) * ((q₀ - 1) + 1) := by ring
          _ = (j + (ℓ - j)) * q₀ := by rw [hq1]; ring
          _ = ℓ * q₀ := by rw [Nat.add_sub_of_le hjlt.le]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt (hinit.trans_eq hlast.symm)]
    exact hlast

private theorem homogComp_one_add_mul_pow (c : K) (P' Q' : K[X]) :
    ∀ j : ℕ, homogComp ((1 + C c * X) ^ j) j P' Q' = (Q' + C c * P') ^ j
  | 0 => by simp [homogComp]
  | j + 1 => by
    have hdeg1 : (1 + C c * (X : K[X])).natDegree ≤ 1 := (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le c X).trans natDegree_X_le))
    have hdegj : ((1 + C c * (X : K[X])) ^ j).natDegree ≤ j :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j hdeg1)
    have hbase : homogComp (1 + C c * X) 1 P' Q' = Q' + C c * P' := by
      unfold homogComp; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [coeff_one, coeff_X]
    rw [pow_succ, ← homogComp_mul hdegj hdeg1 P' Q', homogComp_one_add_mul_pow c P' Q' j,
      hbase, pow_succ]

private theorem homogComp_X_pow (P' Q' : K[X]) :
    ∀ m : ℕ, homogComp (X ^ m) m P' Q' = P' ^ m
  | 0 => by simp [homogComp]
  | m + 1 => by
    rw [pow_succ, ← homogComp_mul (natDegree_X_pow_le m) natDegree_X_le P' Q',
      homogComp_X_pow P' Q' m]
    have hx : homogComp (X : K[X]) 1 P' Q' = P' := by
      unfold homogComp; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [coeff_X]
    rw [hx, pow_succ]

/-- Any primitive 6-polynomial tuple `(A, B)` of nonconstant maximum degree `≤ m` factoring through
coprime `(P, Q)` of degree `q₀ = max (deg P) (deg Q) ≥ 2` reduces to a coprime pair `(P', Q')`
with `P'.natDegree = q₀`, `Q'.natDegree < q₀`, and `1 ≤ ℓ'`, `ℓ' * q₀ ≤ m`. -/
theorem canonicalize_cover {P Q : K[X]} {q₀ ℓ m : ℕ}
    (hq₀ : 2 ≤ q₀) (hcop : IsCoprime P Q) (hmax : max P.natDegree Q.natDegree = q₀)
    (A B fA fB : Fin 3 → K[X]) (uA uB : Fin 3 → K[X])
    (hprim : ∑ i : Fin 3, (uA i * A i + uB i * B i) = 1)
    (hnonconst : ∃ i : Fin 3, 0 < (A i).natDegree ∨ 0 < (B i).natDegree)
    (hm : ∀ i : Fin 3, (A i).natDegree ≤ m ∧ (B i).natDegree ≤ m)
    (hfdeg : ∀ i : Fin 3, (fA i).natDegree ≤ ℓ ∧ (fB i).natDegree ≤ ℓ)
    (hA : ∀ i : Fin 3, A i = homogComp (fA i) ℓ P Q)
    (hB : ∀ i : Fin 3, B i = homogComp (fB i) ℓ P Q) :
    ∃ (P' Q' : K[X]) (ℓ' : ℕ) (gA gB : Fin 3 → K[X]),
      IsCoprime P' Q' ∧ P'.natDegree = q₀ ∧ Q'.natDegree < q₀ ∧ 1 ≤ ℓ' ∧ ℓ' * q₀ ≤ m ∧
      (∀ i : Fin 3, (gA i).natDegree ≤ ℓ' ∧ (gB i).natDegree ≤ ℓ') ∧
      (∀ i : Fin 3, A i = homogComp (gA i) ℓ' P' Q') ∧
      (∀ i : Fin 3, B i = homogComp (gB i) ℓ' P' Q') := by
  have step1 : ∃ (P₁ Q₁ : K[X]) (hA₁ hB₁ : Fin 3 → K[X]),
      IsCoprime P₁ Q₁ ∧ P₁.natDegree = q₀ ∧ Q₁.natDegree < q₀ ∧
      (∀ i : Fin 3, (hA₁ i).natDegree ≤ ℓ ∧ (hB₁ i).natDegree ≤ ℓ) ∧
      (∀ i : Fin 3, A i = homogComp (hA₁ i) ℓ P₁ Q₁) ∧
      (∀ i : Fin 3, B i = homogComp (hB₁ i) ℓ P₁ Q₁) := by
    by_cases hQlt : Q.natDegree < q₀
    · exact ⟨P, Q, fA, fB, hcop, by omega, hQlt, hfdeg, hA, hB⟩
    · have hQle : Q.natDegree ≤ q₀ := (le_max_right P.natDegree Q.natDegree).trans_eq hmax
      have hPle : P.natDegree ≤ q₀ := (le_max_left P.natDegree Q.natDegree).trans_eq hmax
      have hQeq : Q.natDegree = q₀ := by omega
      have hQne : Q ≠ 0 := fun h0 => by simp [h0] at hQeq; omega
      let β := Q.coeff q₀
      have hβ : β ≠ 0 := by dsimp only [β]; rw [← hQeq]; exact leadingCoeff_ne_zero.mpr hQne
      let c := P.coeff q₀ / β; let P₁ := Q; let Q₁ := P - C c * Q
      have hPsum : Q₁ + C c * P₁ = P := sub_add_cancel P (C c * Q)
      have hcop₁ : IsCoprime P₁ Q₁ := by
        obtain ⟨u, v, huv⟩ := hcop
        refine ⟨u * C c + v, u, ?_⟩
        calc (u * C c + v) * P₁ + u * Q₁ = u * (Q₁ + C c * P₁) + v * Q := by ring
          _ = 1 := by rw [hPsum, huv]
      have hQ₁lt : Q₁.natDegree < q₀ := by
        have hQ₁le : Q₁.natDegree ≤ q₀ :=
          (natDegree_sub_le _ _).trans (max_le hPle ((natDegree_C_mul_le c Q).trans hQle))
        by_contra hge; have hQ₁eq : Q₁.natDegree = q₀ := by omega
        have hQ₁ne : Q₁ ≠ 0 := fun h0 => by simp [h0] at hQ₁eq; omega
        have hlead : Q₁.coeff q₀ ≠ 0 := by rw [← hQ₁eq]; exact leadingCoeff_ne_zero.mpr hQ₁ne
        exact hlead (by
          simp only [Q₁, coeff_sub, coeff_C_mul, c, β, div_mul_cancel₀ _ hβ, sub_self])
      let tr (f : K[X]) : K[X] :=
        ∑ j ∈ range (ℓ + 1), C (f.coeff j) * ((1 + C c * X) ^ j * X ^ (ℓ - j))
      have h1deg : (1 + C c * (X : K[X])).natDegree ≤ 1 := (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le c X).trans natDegree_X_le))
      have htr_deg (f : K[X]) : (tr f).natDegree ≤ ℓ := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hjle : j ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have h1 : ((1 + C c * (X : K[X])) ^ j).natDegree ≤ j :=
          natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j h1deg)
        exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
          ((Nat.add_le_add h1 (natDegree_X_pow_le (ℓ - j))).trans_eq (by omega)))
      have htr_eq (f : K[X]) : homogComp (tr f) ℓ P₁ Q₁ = homogComp f ℓ P Q := by
        have hsum_hom : ∀ s : Finset ℕ, ∀ g : ℕ → K[X],
            homogComp (∑ j ∈ s, g j) ℓ P₁ Q₁ = ∑ j ∈ s, homogComp (g j) ℓ P₁ Q₁ := by
          intro s g; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => rw [Finset.sum_insert ha, homogComp_add, ih, Finset.sum_insert ha]
        dsimp [tr]; rw [hsum_hom]; conv_rhs => unfold homogComp
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hd1 : ((1 + C c * (X : K[X])) ^ j).natDegree ≤ j :=
          natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j h1deg)
        have hmul := homogComp_mul hd1 (natDegree_X_pow_le (ℓ - j)) P₁ Q₁
        rw [Nat.add_sub_of_le hjle] at hmul
        rw [homogComp_C_mul, ← hmul, homogComp_one_add_mul_pow, homogComp_X_pow, hPsum]
        dsimp [P₁]; ring
      exact ⟨P₁, Q₁, fun i => tr (fA i), fun i => tr (fB i), hcop₁, hQeq, hQ₁lt,
        fun i => ⟨htr_deg _, htr_deg _⟩,
        fun i => by rw [htr_eq, hA i], fun i => by rw [htr_eq, hB i]⟩
  obtain ⟨P₁, Q₁, hA₁, hB₁, hcop₁, hP₁, hQ₁, hdeg₁, hAeq₁, hBeq₁⟩ := step1
  suffices hshrink : ∀ (L : ℕ) (gA gB : Fin 3 → K[X]),
      (∀ i : Fin 3, (gA i).natDegree ≤ L ∧ (gB i).natDegree ≤ L) →
      (∀ i : Fin 3, A i = homogComp (gA i) L P₁ Q₁) →
      (∀ i : Fin 3, B i = homogComp (gB i) L P₁ Q₁) →
      ∃ (ℓ' : ℕ) (kA kB : Fin 3 → K[X]),
        1 ≤ ℓ' ∧ ℓ' * q₀ ≤ m ∧ (∀ i : Fin 3, (kA i).natDegree ≤ ℓ' ∧ (kB i).natDegree ≤ ℓ') ∧
        (∀ i : Fin 3, A i = homogComp (kA i) ℓ' P₁ Q₁) ∧
        (∀ i : Fin 3, B i = homogComp (kB i) ℓ' P₁ Q₁) by
    obtain ⟨ℓ', kA, kB, h1, h2, h3, h4, h5⟩ := hshrink ℓ hA₁ hB₁ hdeg₁ hAeq₁ hBeq₁
    exact ⟨P₁, Q₁, ℓ', kA, kB, hcop₁, hP₁, hQ₁, h1, h2, h3, h4, h5⟩
  intro L; induction L with
  | zero =>
    intro gA gB _ hAg hBg; exfalso; obtain ⟨i, hi⟩ := hnonconst
    have hA0 : (A i).natDegree = 0 := by rw [hAg i]; simp [homogComp]
    have hB0 : (B i).natDegree = 0 := by rw [hBg i]; simp [homogComp]
    omega
  | succ L ih =>
    intro gA gB hgdeg hAg hBg
    by_cases htop : ∃ i : Fin 3, (gA i).coeff (L + 1) ≠ 0 ∨ (gB i).coeff (L + 1) ≠ 0
    · obtain ⟨i, hi | hi⟩ := htop
      · have hd := natDegree_homogComp_eq (by omega : 1 ≤ q₀) hP₁ hQ₁ hi
        rw [← hAg i] at hd; exact ⟨L + 1, gA, gB, by omega, hd ▸ (hm i).1, hgdeg, hAg, hBg⟩
      · have hd := natDegree_homogComp_eq (by omega : 1 ≤ q₀) hP₁ hQ₁ hi
        rw [← hBg i] at hd; exact ⟨L + 1, gA, gB, by omega, hd ▸ (hm i).2, hgdeg, hAg, hBg⟩
    · push Not at htop
      have hfactor (f : K[X]) (h0 : f.coeff (L + 1) = 0) :
          homogComp f (L + 1) P₁ Q₁ = Q₁ * homogComp f L P₁ Q₁ := by
        unfold homogComp
        rw [Finset.sum_range_succ, h0, map_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [show L + 1 - j = (L - j) + 1 by omega, pow_succ]; ring
      have hQ₁dvd1 : Q₁ ∣ 1 := by
        rw [← hprim]; refine Finset.dvd_sum fun i _ => dvd_add ?_ ?_
        · rw [hAg i, hfactor _ (htop i).1]; exact ⟨uA i * homogComp (gA i) L P₁ Q₁, by ring⟩
        · rw [hBg i, hfactor _ (htop i).2]; exact ⟨uB i * homogComp (gB i) L P₁ Q₁, by ring⟩
      have hQ₁eqC : Q₁ = C (Q₁.coeff 0) :=
        eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hQ₁dvd1))
      have hdegL (f : K[X]) (hf : f.natDegree ≤ L + 1) (h0 : f.coeff (L + 1) = 0) :
          (C (Q₁.coeff 0) * f).natDegree ≤ L := by
        apply (natDegree_C_mul_le _ _).trans; by_contra hgt
        have heq : f.natDegree = L + 1 := by omega
        have hne : f ≠ 0 := fun hz => by simp [hz] at heq
        exact leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq, h0])
      exact ih (fun i => C (Q₁.coeff 0) * gA i) (fun i => C (Q₁.coeff 0) * gB i)
        (fun i => ⟨hdegL _ (hgdeg i).1 (htop i).1, hdegL _ (hgdeg i).2 (htop i).2⟩)
        (fun i => by rw [homogComp_C_mul, ← hQ₁eqC, ← hfactor _ (htop i).1, hAg i])
        (fun i => by rw [homogComp_C_mul, ← hQ₁eqC, ← hfactor _ (htop i).2, hBg i])

/-! ## Section 4: Projective coincidence-fiber and slope bounds on `Option K` -/

/-- A nonzero polynomial `T` of `natDegree ≤ M` vanishes projectively at at most `M` points
of `Option K`. -/
theorem card_projZeros_le {T : K[X]} {M : ℕ} (hT : T ≠ 0) (hdeg : T.natDegree ≤ M)
    (Y : Finset (Option K)) (hzero : ∀ y ∈ Y, evalProj T M y = 0) : Y.card ≤ M := by
  let Yfin : Finset K := Y.biUnion fun y => match y with | some c => {c} | none => ∅
  have hYfin_roots : Yfin.card ≤ T.natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hT Function.injective_id.injOn
    intro c hc; obtain ⟨y, hy, hcy⟩ := mem_biUnion.mp hc; cases y with
    | none => simp at hcy
    | some c' => simp only [mem_singleton] at hcy; subst hcy; exact hzero (some c) hy
  have herase_sub : Y.erase none ⊆ Yfin.image Option.some := fun y hy => by
    obtain ⟨hne, hyY⟩ := mem_erase.mp hy; cases y with
    | none => exact absurd rfl hne
    | some c => exact mem_image.mpr ⟨c, mem_biUnion.mpr ⟨some c, hyY, by simp⟩, rfl⟩
  have herase_le : (Y.erase none).card ≤ T.natDegree :=
    (card_le_card herase_sub).trans (card_image_le.trans hYfin_roots)
  by_cases hnone : none ∈ Y
  · have hcoeff0 : T.coeff M = 0 := hzero none hnone
    have hlt : T.natDegree < M := by
      by_contra hge; have heq : T.natDegree = M := by omega
      exact leadingCoeff_ne_zero.mpr hT (by rw [Polynomial.leadingCoeff, heq, hcoeff0])
    have := card_erase_add_one hnone; omega
  · rw [erase_eq_of_notMem hnone] at herase_le; exact herase_le.trans hdeg

private theorem evalProj_sub (f g : K[X]) (ℓ : ℕ) (y : Option K) :
    evalProj (f - g) ℓ y = evalProj f ℓ y - evalProj g ℓ y := by
  cases y <;> simp [evalProj]

private theorem evalProj_mul {f g : K[X]} {ℓ m : ℕ} (hf : f.natDegree ≤ ℓ) (hg : g.natDegree ≤ m)
    (y : Option K) :
    evalProj (f * g) (ℓ + m) y = evalProj f ℓ y * evalProj g m y := by
  cases y with
  | some c => simp [evalProj]
  | none =>
    simp only [evalProj, Polynomial.coeff_mul]
    exact Finset.sum_eq_single (ℓ, m)
      (fun p hp hne => by
        have hsum : p.1 + p.2 = ℓ + m := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : ℓ < p.1
        · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hp1), zero_mul]
        · have hp2 : m < p.2 := by by_contra hle; apply hne; ext <;> omega
          rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt hp2), mul_zero])
      (fun hnot => by simp [Finset.mem_antidiagonal] at hnot)

/-- Downstairs 4-triangle bound: at most `4 * ℓ` projective fibers in `Option K` carry a
coincidence between two distinct downstairs heads. -/
theorem coincidence_fibers_le (W₀ : Fin 4 → K[X] × K[X]) (ℓ : ℕ)
    (hdeg : ∀ i, (W₀ i).1.natDegree ≤ ℓ ∧ (W₀ i).2.natDegree ≤ ℓ)
    (htr : ∀ j : Fin 4, threeLineDeterminant
      (W₀ (triangleIndices j 0)) (W₀ (triangleIndices j 1)) (W₀ (triangleIndices j 2)) ≠ 0)
    (Y : Finset (Option K))
    (hcoinc : ∀ y ∈ Y, ∃ a b : Fin 4, a ≠ b ∧
      evalProj (W₀ a).1 ℓ y = evalProj (W₀ b).1 ℓ y ∧
      evalProj (W₀ a).2 ℓ y = evalProj (W₀ b).2 ℓ y) :
    Y.card ≤ 4 * ℓ := by
  let T (j : Fin 4) := threeLineDeterminant
    (W₀ (triangleIndices j 0)) (W₀ (triangleIndices j 1)) (W₀ (triangleIndices j 2))
  have hTdeg (j : Fin 4) : (T j).natDegree ≤ 2 * ℓ := by
    have h := natDegree_threeLineDeterminant_le_two_mul_sub_two (k := ℓ + 1)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 0)).1)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 0)).2)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 1)).1)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 1)).2)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 2)).1)
      (Nat.lt_succ_of_le (hdeg (triangleIndices j 2)).2)
    exact h.trans (by omega)
  have hTeval (j : Fin 4) (y : Option K) :
      evalProj (T j) (2 * ℓ) y =
        (evalProj (W₀ (triangleIndices j 1)).1 ℓ y - evalProj (W₀ (triangleIndices j 0)).1 ℓ y) *
          (evalProj (W₀ (triangleIndices j 2)).2 ℓ y - evalProj (W₀ (triangleIndices j 0)).2 ℓ y) -
        (evalProj (W₀ (triangleIndices j 1)).2 ℓ y - evalProj (W₀ (triangleIndices j 0)).2 ℓ y) *
          (evalProj (W₀ (triangleIndices j 2)).1 ℓ y -
            evalProj (W₀ (triangleIndices j 0)).1 ℓ y) := by
    have hd (a b : Fin 4) :
        ((W₀ a).1 - (W₀ b).1).natDegree ≤ ℓ ∧ ((W₀ a).2 - (W₀ b).2).natDegree ≤ ℓ :=
      ⟨(natDegree_sub_le _ _).trans (max_le (hdeg a).1 (hdeg b).1),
       (natDegree_sub_le _ _).trans (max_le (hdeg a).2 (hdeg b).2)⟩
    dsimp [T, threeLineDeterminant]
    rw [evalProj_sub, show 2 * ℓ = ℓ + ℓ by ring, evalProj_mul (hd _ _).1 (hd _ _).2,
      evalProj_mul (hd _ _).2 (hd _ _).1, evalProj_sub, evalProj_sub, evalProj_sub, evalProj_sub]
  have hpair (y : Option K) (j₁ j₂ : Fin 4) (hj : j₁ ≠ j₂)
      (z₁ : evalProj (T j₁) (2 * ℓ) y = 0) (z₂ : evalProj (T j₂) (2 * ℓ) y = 0) :
      2 ≤ (univ.filter fun j : Fin 4 => evalProj (T j) (2 * ℓ) y = 0).card := by
    conv_lhs => rw [← card_pair hj]
    refine card_le_card fun j hmem => mem_filter.mpr ⟨mem_univ j, ?_⟩
    rcases mem_insert.mp hmem with rfl | h1
    · exact z₁
    · rw [mem_singleton.mp h1]; exact z₂
  have htwo (y : Option K) (hy : y ∈ Y) :
      2 ≤ (univ.filter fun j : Fin 4 => evalProj (T j) (2 * ℓ) y = 0).card := by
    obtain ⟨a, b, hab, he1, he2⟩ := hcoinc y hy
    have hz0 (h0 : (evalProj (W₀ 1).1 ℓ y - evalProj (W₀ 0).1 ℓ y) *
          (evalProj (W₀ 2).2 ℓ y - evalProj (W₀ 0).2 ℓ y) -
        (evalProj (W₀ 1).2 ℓ y - evalProj (W₀ 0).2 ℓ y) *
          (evalProj (W₀ 2).1 ℓ y - evalProj (W₀ 0).1 ℓ y) = 0) :
        evalProj (T 0) (2 * ℓ) y = 0 := (hTeval 0 y).trans h0
    have hz1 (h0 : (evalProj (W₀ 1).1 ℓ y - evalProj (W₀ 0).1 ℓ y) *
          (evalProj (W₀ 3).2 ℓ y - evalProj (W₀ 0).2 ℓ y) -
        (evalProj (W₀ 1).2 ℓ y - evalProj (W₀ 0).2 ℓ y) *
          (evalProj (W₀ 3).1 ℓ y - evalProj (W₀ 0).1 ℓ y) = 0) :
        evalProj (T 1) (2 * ℓ) y = 0 := (hTeval 1 y).trans h0
    have hz2 (h0 : (evalProj (W₀ 2).1 ℓ y - evalProj (W₀ 0).1 ℓ y) *
          (evalProj (W₀ 3).2 ℓ y - evalProj (W₀ 0).2 ℓ y) -
        (evalProj (W₀ 2).2 ℓ y - evalProj (W₀ 0).2 ℓ y) *
          (evalProj (W₀ 3).1 ℓ y - evalProj (W₀ 0).1 ℓ y) = 0) :
        evalProj (T 2) (2 * ℓ) y = 0 := (hTeval 2 y).trans h0
    have hz3 (h0 : (evalProj (W₀ 2).1 ℓ y - evalProj (W₀ 1).1 ℓ y) *
          (evalProj (W₀ 3).2 ℓ y - evalProj (W₀ 1).2 ℓ y) -
        (evalProj (W₀ 2).2 ℓ y - evalProj (W₀ 1).2 ℓ y) *
          (evalProj (W₀ 3).1 ℓ y - evalProj (W₀ 1).1 ℓ y) = 0) :
        evalProj (T 3) (2 * ℓ) y = 0 := (hTeval 3 y).trans h0
    have fin4 (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
      rcases x with ⟨_ | _ | _ | _ | m, hx⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · omega
    rcases fin4 a with rfl | rfl | rfl | rfl <;>
      rcases fin4 b with rfl | rfl | rfl | rfl
    · exact absurd rfl hab
    · refine hpair y 0 1 (by decide) (hz0 ?_) (hz1 ?_) <;> (rw [he1, he2]; ring)
    · refine hpair y 0 2 (by decide) (hz0 ?_) (hz2 ?_) <;> (rw [he1, he2]; ring)
    · refine hpair y 1 2 (by decide) (hz1 ?_) (hz2 ?_) <;> (rw [he1, he2]; ring)
    · refine hpair y 0 1 (by decide) (hz0 ?_) (hz1 ?_) <;> (rw [he1, he2]; ring)
    · exact absurd rfl hab
    · refine hpair y 0 3 (by decide) (hz0 ?_) (hz3 ?_) <;> (rw [he1, he2]; ring)
    · refine hpair y 1 3 (by decide) (hz1 ?_) (hz3 ?_) <;> (rw [he1, he2]; ring)
    · refine hpair y 0 2 (by decide) (hz0 ?_) (hz2 ?_) <;> (rw [he1, he2]; ring)
    · refine hpair y 0 3 (by decide) (hz0 ?_) (hz3 ?_) <;> (rw [he1, he2]; ring)
    · exact absurd rfl hab
    · refine hpair y 2 3 (by decide) (hz2 ?_) (hz3 ?_) <;> (rw [he1, he2]; ring)
    · refine hpair y 1 2 (by decide) (hz1 ?_) (hz2 ?_) <;> (rw [he1, he2]; ring)
    · refine hpair y 1 3 (by decide) (hz1 ?_) (hz3 ?_) <;> (rw [he1, he2]; ring)
    · refine hpair y 2 3 (by decide) (hz2 ?_) (hz3 ?_) <;> (rw [he1, he2]; ring)
    · exact absurd rfl hab
  have hsum :
      2 * Y.card ≤ ∑ j : Fin 4, (Y.filter fun y => evalProj (T j) (2 * ℓ) y = 0).card := by
    calc 2 * Y.card = ∑ _y ∈ Y, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ Y, (univ.filter fun j : Fin 4 => evalProj (T j) (2 * ℓ) y = 0).card :=
          Finset.sum_le_sum htwo
      _ = ∑ y ∈ Y, ∑ j : Fin 4, if evalProj (T j) (2 * ℓ) y = 0 then 1 else 0 := by
          simp only [Finset.card_filter]
      _ = ∑ j : Fin 4, ∑ y ∈ Y, if evalProj (T j) (2 * ℓ) y = 0 then 1 else 0 := Finset.sum_comm
      _ = ∑ j : Fin 4, (Y.filter fun y => evalProj (T j) (2 * ℓ) y = 0).card := by
          simp only [Finset.card_filter]
  have hupper :
      (∑ j : Fin 4, (Y.filter fun y => evalProj (T j) (2 * ℓ) y = 0).card) ≤ 8 * ℓ := by
    calc ∑ j : Fin 4, (Y.filter fun y => evalProj (T j) (2 * ℓ) y = 0).card
        ≤ ∑ _j : Fin 4, (2 * ℓ) := Finset.sum_le_sum fun j _ =>
          card_projZeros_le (htr j) (hTdeg j) _ (fun y hy => (mem_filter.mp hy).2)
      _ = 8 * ℓ := by simp [Finset.sum_const, smul_eq_mul]; ring
  omega

/-- Finite slopes from any repeated value of a 4-point tuple `pts : Fin 4 → K × K` to any
value with distinct ordinate. -/
noncomputable def fiberRepeatedSlopes (pts : Fin 4 → K × K) : Finset K :=
  (univ.filter fun p : Fin 4 × Fin 4 =>
    (∃ j : Fin 4, j ≠ p.1 ∧ pts j = pts p.1) ∧ (pts p.2).2 ≠ (pts p.1).2).image
    fun p => -(((pts p.2).1 - (pts p.1).1) / ((pts p.2).2 - (pts p.1).2))

/-- At any single coincidence fiber, `fiberRepeatedSlopes pts` has size at most `2`. -/
theorem fiber_repeated_slopes_le_two (pts : Fin 4 → K × K) :
    (fiberRepeatedSlopes pts).card ≤ 2 := by
  let valid (p : Fin 4 × Fin 4) : Prop :=
    (∃ j : Fin 4, j ≠ p.1 ∧ pts j = pts p.1) ∧ (pts p.2).2 ≠ (pts p.1).2
  let slope (p : Fin 4 × Fin 4) : K :=
    -(((pts p.2).1 - (pts p.1).1) / ((pts p.2).2 - (pts p.1).2))
  let V := univ.filter valid
  change (V.image slope).card ≤ 2
  rcases V.eq_empty_or_nonempty with hV0 | ⟨p₀, hp₀⟩
  · simp [hV0]
  obtain ⟨⟨j₀, hj₀ne, hj₀eq⟩, _⟩ := (mem_filter.mp hp₀).2
  let i₀ := p₀.1; let R : Finset (Fin 4) := (univ.erase i₀).erase j₀
  have hRcard : R.card = 2 := by
    have h1 : (univ.erase i₀).card = 3 := by
      rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    have h2 : R.card = (univ.erase i₀).card - 1 :=
      card_erase_of_mem (mem_erase.mpr ⟨hj₀ne, mem_univ j₀⟩)
    rw [h2, h1]
  by_cases hsame : ∀ p ∈ V, pts p.1 = pts i₀
  · have hsub : V.image slope ⊆ R.image (fun m => slope (i₀, m)) := fun z hz => by
      obtain ⟨p, hpV, rfl⟩ := mem_image.mp hz
      have hp1 : pts p.1 = pts i₀ := hsame p hpV
      have hp2ne : (pts p.2).2 ≠ (pts p.1).2 := (mem_filter.mp hpV).2.2
      refine mem_image.mpr ⟨p.2, mem_erase.mpr ⟨fun he => hp2ne (by rw [he, hj₀eq, hp1]),
        mem_erase.mpr ⟨fun he => hp2ne (by rw [he, hp1]), mem_univ _⟩⟩, ?_⟩
      dsimp [slope]; rw [hp1]
    exact (card_le_card hsub).trans (card_image_le.trans (by omega))
  · push Not at hsame; obtain ⟨p₁, hp₁V, hp₁ne⟩ := hsame
    obtain ⟨⟨j₁, hj₁ne, hj₁eq⟩, _⟩ := (mem_filter.mp hp₁V).2; set i₁ := p₁.1
    have hi₁R : i₁ ∈ R := mem_erase.mpr ⟨fun he => hp₁ne (by rw [he, hj₀eq]),
      mem_erase.mpr ⟨fun he => hp₁ne (by rw [he]), mem_univ _⟩⟩
    have hj₁R : j₁ ∈ R := mem_erase.mpr ⟨fun he => hp₁ne (hj₁eq.symm.trans (by rw [he, hj₀eq])),
      mem_erase.mpr ⟨fun he => hp₁ne (hj₁eq.symm.trans (by rw [he])), mem_univ _⟩⟩
    have hPairSub : ({i₁, j₁} : Finset (Fin 4)) ⊆ R := fun m hm => by
      rcases mem_insert.mp hm with rfl | hm'
      · exact hi₁R
      · rw [mem_singleton.mp hm']; exact hj₁R
    have hPairEq : ({i₁, j₁} : Finset (Fin 4)) = R :=
      eq_of_subset_of_card_le hPairSub (by rw [hRcard, card_pair hj₁ne.symm])
    have hall (m : Fin 4) : pts m = pts i₀ ∨ pts m = pts i₁ := by
      by_cases hm0 : m = i₀
      · exact Or.inl (hm0 ▸ rfl)
      by_cases hmj0 : m = j₀
      · exact Or.inl (hmj0 ▸ hj₀eq)
      have hmR : m ∈ R := mem_erase.mpr ⟨hmj0, mem_erase.mpr ⟨hm0, mem_univ m⟩⟩
      rw [← hPairEq] at hmR; rcases mem_insert.mp hmR with rfl | hmj1
      · exact Or.inr rfl
      · exact Or.inr ((mem_singleton.mp hmj1) ▸ hj₁eq)
    have hsub1 : V.image slope ⊆ {slope (i₀, i₁)} := fun z hz => by
      obtain ⟨p, hpV, rfl⟩ := mem_image.mp hz
      have hne2 : (pts p.2).2 ≠ (pts p.1).2 := (mem_filter.mp hpV).2.2
      rw [mem_singleton]; rcases hall p.1 with h1 | h1 <;> rcases hall p.2 with h2 | h2
      · exfalso; exact hne2 (by rw [h1, h2])
      · dsimp [slope]; rw [h1, h2]
      · dsimp [slope]; rw [h1, h2, neg_inj,
          div_eq_div_iff (sub_ne_zero.mpr (by rw [← h2, ← h1]; exact hne2))
            (sub_ne_zero.mpr (by rw [← h1, ← h2]; exact hne2.symm))]; ring
      · exfalso; exact hne2 (by rw [h1, h2])
    exact (card_le_card hsub1).trans (by simp)

end HomogComp

/-! ## Section 5: Quadratic Sylvester deck involution -/
section QuadraticDeck
variable {K : Type} [Field K]

private theorem eval_deg_le_two {P : K[X]} (hP : P.natDegree ≤ 2) (x : K) :
    P.eval x = P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring

private theorem eval_deg_le_one {Q : K[X]} (hQ : Q.natDegree ≤ 1) (x : K) :
    Q.eval x = Q.coeff 1 * x + Q.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ),
    Finset.sum_range_succ, Finset.sum_range_one]; ring

/-- For coprime `(P, Q)` with `P.natDegree = 2` and `Q.natDegree < 2`, the Sylvester coefficients
satisfy `a * (-a) - b * c ≠ 0`, and fiber partners obey `a * x + b = y * (c * x - a)`. -/
theorem quadratic_deck_involution {P Q : K[X]}
    (hcop : IsCoprime P Q) (hP : P.natDegree = 2) (hQ : Q.natDegree < 2) :
    let a := -(P.coeff 2 * Q.coeff 0)
    let b := P.coeff 0 * Q.coeff 1 - P.coeff 1 * Q.coeff 0
    let c := P.coeff 2 * Q.coeff 1
    a * (-a) - b * c ≠ 0 ∧
    (∀ x y : K, x ≠ y → projMap P Q x = projMap P Q y → a * x + b = y * (c * x - a)) ∧
    (b = 0 ∧ c = 0 → ∀ x : K, projMap P Q (-x) = projMap P Q x) ∧
    (a = 0 → b / c ≠ 0 ∧ (∀ x : K, x ≠ 0 → projMap P Q ((b / c) / x) = projMap P Q x) ∧
      (∀ x y : K, x ≠ y → projMap P Q x = projMap P Q y → x * y = b / c)) := by
  intro a b c
  have hPne : P ≠ 0 := fun h0 => by simp [h0] at hP
  have hp₂ : P.coeff 2 ≠ 0 := by rw [← hP]; exact leadingCoeff_ne_zero.mpr hPne
  have hQle : Q.natDegree ≤ 1 := by omega
  have hPle : P.natDegree ≤ 2 := hP.le
  obtain ⟨u, v, huv⟩ := hcop
  have hdet_pos : a ^ 2 + b * c ≠ 0 := by
    rw [show a ^ 2 + b * c = P.coeff 2 * (P.coeff 2 * Q.coeff 0 ^ 2 -
        P.coeff 1 * Q.coeff 0 * Q.coeff 1 + P.coeff 0 * Q.coeff 1 ^ 2) by dsimp [a, b, c]; ring]
    apply mul_ne_zero hp₂; by_cases hq₁ : Q.coeff 1 = 0
    · simp only [hq₁, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      have hq₀ : Q.coeff 0 ≠ 0 := fun hq₀0 => by
        have hQzero : Q = 0 := by
          ext m; rcases m with _ | _ | m
          · exact hq₀0
          · exact hq₁
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hQzero, mul_zero, add_zero] at huv
        have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one ⟨u, mul_comm u P ▸ huv.symm⟩); omega
      exact mul_ne_zero hp₂ (pow_ne_zero 2 hq₀)
    · let x₀ := -(Q.coeff 0 / Q.coeff 1)
      have hQx₀ : Q.eval x₀ = 0 := by rw [eval_deg_le_one hQle]; dsimp [x₀]; field_simp [hq₁]; ring
      have hPx₀ : P.eval x₀ ≠ 0 := fun h0 => by
        have hv0 := congrArg (Polynomial.eval x₀) huv
        simp [hQx₀, h0] at hv0
      rw [show P.coeff 2 * Q.coeff 0 ^ 2 - P.coeff 1 * Q.coeff 0 * Q.coeff 1 +
          P.coeff 0 * Q.coeff 1 ^ 2 = Q.coeff 1 ^ 2 * P.eval x₀ by
        rw [eval_deg_le_two hPle]; dsimp [x₀]; field_simp [hq₁]; ring]
      exact mul_ne_zero (pow_ne_zero 2 hq₁) hPx₀
  have hdet : a * (-a) - b * c ≠ 0 := fun h0 => hdet_pos (by linear_combination -h0)
  have hcoll :
      ∀ x y : K, x ≠ y → projMap P Q x = projMap P Q y → a * x + b = y * (c * x - a) := by
    intro x y hxy heq; unfold projMap at heq
    by_cases hqx : Q.eval x = 0 <;> by_cases hqy : Q.eval y = 0 <;>
      simp only [hqx, hqy, ↓reduceIte] at heq
    · exfalso; rw [eval_deg_le_one hQle] at hqx hqy
      have hsub : Q.coeff 1 * (x - y) = 0 := by linear_combination hqx - hqy
      have hq₁0 : Q.coeff 1 = 0 := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hxy)
      have hq₀0 : Q.coeff 0 = 0 := by rw [hq₁0, zero_mul, zero_add] at hqx; exact hqx
      apply hdet_pos; dsimp [a, b, c]; rw [hq₁0, hq₀0]; ring
    · nomatch heq
    · nomatch heq
    · have heq' : P.eval x / Q.eval x = P.eval y / Q.eval y := Option.some.inj heq
      have hcross : P.eval x * Q.eval y - P.eval y * Q.eval x = 0 := by
        have h := (div_eq_div_iff hqx hqy).mp heq'; linear_combination h
      rw [eval_deg_le_two hPle, eval_deg_le_two hPle,
        eval_deg_le_one hQle, eval_deg_le_one hQle] at hcross
      have hid : (P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0) * (Q.coeff 1 * y + Q.coeff 0) -
          (P.coeff 2 * y ^ 2 + P.coeff 1 * y + P.coeff 0) * (Q.coeff 1 * x + Q.coeff 0) =
          (x - y) * (y * (c * x - a) - (a * x + b)) := by dsimp [a, b, c]; ring
      rw [hid] at hcross
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left (sub_ne_zero.mpr hxy))).symm
  have hneg : b = 0 ∧ c = 0 → ∀ x : K, projMap P Q (-x) = projMap P Q x := by
    rintro ⟨hb0, hc0⟩ x
    have hq₁0 : Q.coeff 1 = 0 := (mul_eq_zero.mp hc0).resolve_left hp₂
    have ha_ne : a ≠ 0 := fun ha0 => hdet_pos (by rw [ha0, hb0, hc0]; ring)
    have hq₀_ne : Q.coeff 0 ≠ 0 := fun h0 => ha_ne (by dsimp [a]; rw [h0, mul_zero, neg_zero])
    have hp₁0 : P.coeff 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp
      (by dsimp [b] at hb0; rw [hq₁0, mul_zero, zero_sub] at hb0; exact hb0))).resolve_right hq₀_ne
    simp [projMap, show P.eval (-x) = P.eval x by
      rw [eval_deg_le_two hPle, eval_deg_le_two hPle, hp₁0]; ring,
      show Q.eval (-x) = Q.eval x by rw [eval_deg_le_one hQle, eval_deg_le_one hQle, hq₁0]; ring]
  have hrec : a = 0 → b / c ≠ 0 ∧
      (∀ x : K, x ≠ 0 → projMap P Q ((b / c) / x) = projMap P Q x) ∧
      (∀ x y : K, x ≠ y → projMap P Q x = projMap P Q y → x * y = b / c) := by
    intro ha0
    have hq₀0 : Q.coeff 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp ha0)).resolve_left hp₂
    have hbc_ne : b * c ≠ 0 := fun h0 => hdet_pos (by rw [ha0, h0]; ring)
    have hb_ne : b ≠ 0 := left_ne_zero_of_mul hbc_ne
    have hc_ne : c ≠ 0 := right_ne_zero_of_mul hbc_ne
    have hq₁_ne : Q.coeff 1 ≠ 0 := right_ne_zero_of_mul hc_ne
    have hlam_eq : b / c = P.coeff 0 / P.coeff 2 := by
      dsimp [b, c]; rw [hq₀0, mul_zero, sub_zero]
      exact mul_div_mul_right (P.coeff 0) (P.coeff 2) hq₁_ne
    refine ⟨div_ne_zero hb_ne hc_ne, fun x hx => ?_, fun x y hxy heq => ?_⟩
    · have hlam_ne : b / c ≠ 0 := div_ne_zero hb_ne hc_ne
      have hp₀_ne : P.coeff 0 ≠ 0 := fun h0 => hlam_ne (by rw [hlam_eq, h0, zero_div])
      have hQx : Q.eval x ≠ 0 := by
        rw [eval_deg_le_one hQle, hq₀0, add_zero]; exact mul_ne_zero hq₁_ne hx
      have hQy : Q.eval ((b / c) / x) ≠ 0 := by
        rw [eval_deg_le_one hQle, hq₀0, add_zero]
        exact mul_ne_zero hq₁_ne (div_ne_zero hlam_ne hx)
      unfold projMap; simp only [hQy, hQx, ↓reduceIte]; congr 1
      rw [eval_deg_le_two hPle, eval_deg_le_two hPle,
        eval_deg_le_one hQle, eval_deg_le_one hQle, hq₀0, add_zero, add_zero, hlam_eq]
      field_simp [hp₂, hq₁_ne, hx, hp₀_ne]; ring
    · have hrel := hcoll x y hxy heq; rw [ha0, zero_mul, zero_add, sub_zero] at hrel
      exact (eq_div_iff hc_ne).mpr (by linear_combination -hrel)
  exact ⟨hdet, hcoll, hneg, hrec⟩

end QuadraticDeck

/-! ## Section 6: Finite-subgroup involution stars & main cover exclusions (`0 ≤ s ≤ 4`) -/

section MainExclusions

variable {K I : Type} [Field K] [Fintype I]

/-- Finite folded-agreement scalars produced against `(u i, v i)` by the four heads at site `i`. -/
noncomputable def siteLabels (dom : I ↪ K) (u v : I → K) (W : Fin 4 → K[X] × K[X]) (i : I) :
    Finset K :=
  (univ.filter fun α : Fin 4 => (W α).2.eval (dom i) ≠ v i).image
    fun α => -(((W α).1.eval (dom i) - u i) / ((W α).2.eval (dom i) - v i))

omit [Fintype I] in
private theorem siteLabels_card_le_four (dom : I ↪ K) (u v : I → K)
    (W : Fin 4 → K[X] × K[X]) (i : I) :
    (siteLabels dom u v W i).card ≤ 4 :=
  card_image_le.trans ((card_filter_le _ _).trans (by simp))

omit [Fintype I] in
private theorem siteLabels_card_le_three_of_owner (dom : I ↪ K) (u v : I → K)
    (W : Fin 4 → K[X] × K[X]) (i : I) {β : Fin 4}
    (hβ : AgreesAt (u i) (v i) (dom i) (W β)) :
    (siteLabels dom u v W i).card ≤ 3 := by
  unfold siteLabels
  have hsub : (univ.filter fun α : Fin 4 => (W α).2.eval (dom i) ≠ v i) ⊆ univ.erase β :=
    fun α hα => mem_erase.mpr ⟨fun he => (mem_filter.mp hα).2 (he ▸ hβ.2), mem_univ α⟩
  exact card_image_le.trans ((card_le_card hsub).trans (by simp))

private theorem card_biUnion_le_mul {α β : Type} (S : Finset α) (f : α → Finset β) (c : ℕ)
    (hc : ∀ x ∈ S, (f x).card ≤ c) :
    (S.biUnion f).card ≤ c * S.card := by
  calc (S.biUnion f).card ≤ ∑ x ∈ S, (f x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, c := Finset.sum_le_sum hc
    _ = c * S.card := by simp [Nat.mul_comm]

omit [Fintype I] in
/-- On a regular site `i` (`h(dom i) ≠ 0`), head ownership and finite folded-agreement slopes
depend only on the projective fiber `y = projMap P Q (dom i)`. -/
private theorem siteLabels_subset_fiberSlopes
    (dom : I ↪ K) (u v : I → K) (B₀ : K[X] × K[X]) (h P Q : K[X]) (ℓ : ℕ)
    (W₀ : Fin 4 → K[X] × K[X]) (hcop : IsCoprime P Q)
    (hdeg : ∀ α, (W₀ α).1.natDegree ≤ ℓ ∧ (W₀ α).2.natDegree ≤ ℓ)
    {i : I} (hreg : h.eval (dom i) ≠ 0) {β₁ β₂ : Fin 4} (hne : β₁ ≠ β₂)
    (h1 : AgreesAt (u i) (v i) (dom i)
      (B₀.1 + h * homogComp (W₀ β₁).1 ℓ P Q, B₀.2 + h * homogComp (W₀ β₁).2 ℓ P Q))
    (h2 : AgreesAt (u i) (v i) (dom i)
      (B₀.1 + h * homogComp (W₀ β₂).1 ℓ P Q, B₀.2 + h * homogComp (W₀ β₂).2 ℓ P Q)) :
    let W (α : Fin 4) : K[X] × K[X] :=
      (B₀.1 + h * homogComp (W₀ α).1 ℓ P Q, B₀.2 + h * homogComp (W₀ α).2 ℓ P Q)
    let y := projMap P Q (dom i)
    let pts (α : Fin 4) : K × K := (evalProj (W₀ α).1 ℓ y, evalProj (W₀ α).2 ℓ y)
    pts β₁ = pts β₂ ∧ siteLabels dom u v W i ⊆ fiberRepeatedSlopes pts := by
  intro W y pts
  let sc := h.eval (dom i) * scaleAt ℓ P Q (dom i)
  have hsc : sc ≠ 0 := mul_ne_zero hreg (scaleAt_ne_zero hcop ℓ (dom i))
  have heval (α : Fin 4) :
      (W α).1.eval (dom i) = B₀.1.eval (dom i) + sc * (pts α).1 ∧
      (W α).2.eval (dom i) = B₀.2.eval (dom i) + sc * (pts α).2 := by
    dsimp [W, pts, sc, y]
    rw [eval_add, eval_mul, eval_homogComp (hdeg α).1,
      eval_add, eval_mul, eval_homogComp (hdeg α).2]
    exact ⟨by ring, by ring⟩
  have hpts_eq : pts β₁ = pts β₂ := by
    have ha1 := (heval β₁).1.symm.trans (h1.1.trans (h2.1.symm.trans (heval β₂).1))
    have ha2 := (heval β₁).2.symm.trans (h1.2.trans (h2.2.symm.trans (heval β₂).2))
    ext
    · exact mul_left_cancel₀ hsc (add_left_cancel ha1)
    · exact mul_left_cancel₀ hsc (add_left_cancel ha2)
  refine ⟨hpts_eq, fun z hz => ?_⟩
  obtain ⟨α, hα, rfl⟩ := mem_image.mp hz
  have hne_v : (W α).2.eval (dom i) ≠ v i := (mem_filter.mp hα).2
  have hpts2_ne : (pts α).2 ≠ (pts β₁).2 :=
    fun heq => hne_v (by rw [(heval α).2, heq, ← (heval β₁).2, h1.2])
  unfold fiberRepeatedSlopes
  refine mem_image.mpr
    ⟨(β₁, α), mem_filter.mpr ⟨mem_univ _, ⟨β₂, hne.symm, hpts_eq.symm⟩, hpts2_ne⟩, ?_⟩
  rw [← h1.1, ← h1.2, (heval α).1, (heval β₁).1, (heval α).2, (heval β₁).2,
    show B₀.1.eval (dom i) + sc * (pts α).1 - (B₀.1.eval (dom i) + sc * (pts β₁).1) =
      sc * ((pts α).1 - (pts β₁).1) by ring,
    show B₀.2.eval (dom i) + sc * (pts α).2 - (B₀.2.eval (dom i) + sc * (pts β₁).2) =
      sc * ((pts α).2 - (pts β₁).2) by ring,
    mul_div_mul_left _ _ hsc]

/-- **Degree `q₀ ≥ 3` cover exclusion (`0 ≤ s ≤ 4`)**: over **any** field `K`, if a near-saturated
quartet (`0 ≤ s ≤ 4`, locator degree `r ≤ s`) factors through `(P, Q)` with `3 * ℓ ≤ d - r`, then
the quartet's site labels (`siteLabels`) plus up to `20,607,410` residual labels number at most
`1,989,134,162 < 2n`. -/
theorem no_cover_deg_ge_three
    (dom : I ↪ K) (u v : I → K) (B₀ : K[X] × K[X]) (h P Q : K[X]) {s r ℓ other : ℕ}
    (hn : Fintype.card I = n) (hs : s ≤ 4) (hr : r ≤ s) (hh : h ≠ 0) (hhdeg : h.natDegree ≤ r)
    (hcop : IsCoprime P Q) (hℓ : 3 * ℓ ≤ d - r)
    (W₀ : Fin 4 → K[X] × K[X]) (hW₀deg : ∀ α, (W₀ α).1.natDegree ≤ ℓ ∧ (W₀ α).2.natDegree ≤ ℓ)
    (W : Fin 4 → K[X] × K[X])
    (hW : ∀ α,
      W α = (B₀.1 + h * homogComp (W₀ α).1 ℓ P Q, B₀.2 + h * homogComp (W₀ α).2 ℓ P Q))
    (hWdeg : ∀ α, (W α).1.natDegree ≤ d ∧ (W α).2.natDegree ≤ d)
    (htr : ∀ j : Fin 4, threeLineDeterminant
      (W (triangleIndices j 0)) (W (triangleIndices j 1)) (W (triangleIndices j 2)) ≠ 0)
    (hinc :
      (∑ x : I, (univ.filter fun α : Fin 4 => AgreesAt (u x) (v x) (dom x) (W α)).card) + s =
        n + 4 * d)
    (hother : other ≤ 20607410) :
    (univ.biUnion (siteLabels dom u v W)).card + other ≤ 1989134162 := by
  obtain ⟨hpart, hsum, htri⟩ := physical_multiplicity_counts dom u v W hWdeg htr
  rw [hn] at hpart; change (∑ x : I, headMult dom u v W x) + s = n + 4 * d at hinc
  have hsum' : multCount dom u v W 1 + 2 * multCount dom u v W 2 +
      3 * multCount dom u v W 3 + 4 * multCount dom u v W 4 + s = n + 4 * d := by omega
  obtain ⟨h2x0, _, _, hx1⟩ := near_saturated_multiplicity_bounds hs hr hpart hsum' htri
  have hx0 : multCount dom u v W 0 ≤ 4 := by omega
  have htr₀ (j : Fin 4) : threeLineDeterminant
      (W₀ (triangleIndices j 0)) (W₀ (triangleIndices j 1)) (W₀ (triangleIndices j 2)) ≠ 0 := by
    intro hz; apply htr j
    have heq := threeLineDeterminant_homogComp B₀ h P Q ℓ W₀ hW₀deg
      (triangleIndices j 0) (triangleIndices j 1) (triangleIndices j 2)
    simpa only [← hW, hz, homogComp_zero, mul_zero] using heq
  let Z : Finset I := univ.filter fun x => h.eval (dom x) = 0
  let S₀ : Finset I := univ.filter fun x => headMult dom u v W x = 0
  let S₁ : Finset I := univ.filter fun x => headMult dom u v W x = 1
  let Ereg : Finset I := univ.filter fun x => h.eval (dom x) ≠ 0 ∧ 2 ≤ headMult dom u v W x
  have hZcard : Z.card ≤ r := (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh
    dom.injective.injOn fun _ hx => (mem_filter.mp hx).2).trans hhdeg
  have hcover : (univ : Finset I) ⊆ Z ∪ S₀ ∪ S₁ ∪ Ereg := fun x _ => by
    by_cases hz : h.eval (dom x) = 0
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ x, hz⟩)))
    by_cases hm0 : headMult dom u v W x = 0
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_univ x, hm0⟩)))
    by_cases hm1 : headMult dom u v W x = 1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ x, hm1⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x, hz, by omega⟩)
  let Y : Finset (Option K) := Ereg.image fun x => projMap P Q (dom x)
  let fiberSlopes (y : Option K) : Finset K :=
    fiberRepeatedSlopes fun α => (evalProj (W₀ α).1 ℓ y, evalProj (W₀ α).2 ℓ y)
  have hEreg_sub : Ereg.biUnion (siteLabels dom u v W) ⊆ Y.biUnion fiberSlopes := by
    intro z hz; obtain ⟨x, hxE, hzx⟩ := mem_biUnion.mp hz
    obtain ⟨_, hreg, hm2⟩ := mem_filter.mp hxE
    obtain ⟨β₁, hβ₁, β₂, hβ₂, hne⟩ :=
      Finset.one_lt_card.mp (show 1 < headMult dom u v W x by omega)
    have hsub := (siteLabels_subset_fiberSlopes dom u v B₀ h P Q ℓ W₀ hcop hW₀deg hreg hne
      (by rw [← hW β₁]; exact (mem_filter.mp hβ₁).2)
      (by rw [← hW β₂]; exact (mem_filter.mp hβ₂).2)).2
    have hW_eq : (fun α => (B₀.1 + h * homogComp (W₀ α).1 ℓ P Q,
        B₀.2 + h * homogComp (W₀ α).2 ℓ P Q)) = W := funext fun α => (hW α).symm
    rw [hW_eq] at hsub
    exact mem_biUnion.mpr ⟨projMap P Q (dom x), mem_image_of_mem _ hxE, hsub hzx⟩
  have hYcard : Y.card ≤ 4 * ℓ := by
    refine coincidence_fibers_le W₀ ℓ hW₀deg htr₀ Y fun y hy => ?_
    obtain ⟨x, hxE, rfl⟩ := mem_image.mp hy; obtain ⟨_, hreg, hm2⟩ := mem_filter.mp hxE
    obtain ⟨β₁, hβ₁, β₂, hβ₂, hne⟩ :=
      Finset.one_lt_card.mp (show 1 < headMult dom u v W x by omega)
    have hpts := (siteLabels_subset_fiberSlopes dom u v B₀ h P Q ℓ W₀ hcop hW₀deg hreg hne
      (by rw [← hW β₁]; exact (mem_filter.mp hβ₁).2)
      (by rw [← hW β₂]; exact (mem_filter.mp hβ₂).2)).1
    exact ⟨β₁, β₂, hne, congrArg Prod.fst hpts, congrArg Prod.snd hpts⟩
  have hEreg_card : (Ereg.biUnion (siteLabels dom u v W)).card ≤ 8 * ℓ :=
    (card_le_card hEreg_sub).trans ((card_biUnion_le_mul Y fiberSlopes 2
      fun _ _ => fiber_repeated_slopes_le_two _).trans (by omega))
  have hZ_labels : (Z.biUnion (siteLabels dom u v W)).card ≤ 4 * r :=
    (card_biUnion_le_mul Z _ 4 fun x _ => siteLabels_card_le_four dom u v W x).trans
      (Nat.mul_le_mul_left 4 hZcard)
  have hS0_labels : (S₀.biUnion (siteLabels dom u v W)).card ≤ 4 * multCount dom u v W 0 :=
    card_biUnion_le_mul S₀ _ 4 fun x _ => siteLabels_card_le_four dom u v W x
  have hS1_labels : (S₁.biUnion (siteLabels dom u v W)).card ≤ 3 * multCount dom u v W 1 :=
    card_biUnion_le_mul S₁ _ 3 fun x hx => by
      obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp (mem_filter.mp hx).2
      have hmem : β ∈ univ.filter (fun α : Fin 4 => AgreesAt (u x) (v x) (dom x) (W α)) := by
        rw [hβ]; exact mem_singleton_self β
      exact siteLabels_card_le_three_of_owner dom u v W x (mem_filter.mp hmem).2
  have hunion_sub : univ.biUnion (siteLabels dom u v W) ⊆
      Z.biUnion (siteLabels dom u v W) ∪ S₀.biUnion (siteLabels dom u v W) ∪
      S₁.biUnion (siteLabels dom u v W) ∪ Ereg.biUnion (siteLabels dom u v W) := by
    intro z hz; obtain ⟨x, hx, hzx⟩ := mem_biUnion.mp hz
    rcases mem_union.mp (hcover hx) with h123 | h4
    · rcases mem_union.mp h123 with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_biUnion.mpr ⟨x, h1, hzx⟩)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_biUnion.mpr ⟨x, h2, hzx⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨x, h3, hzx⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x, h4, hzx⟩)
  have c1 := (card_le_card hunion_sub).trans (card_union_le _ _)
  have c2 := card_union_le
    (Z.biUnion (siteLabels dom u v W) ∪ S₀.biUnion (siteLabels dom u v W))
    (S₁.biUnion (siteLabels dom u v W))
  have c3 := card_union_le (Z.biUnion (siteLabels dom u v W)) (S₀.biUnion (siteLabels dom u v W))
  simp only [d] at hℓ; omega

private theorem exists_index_of_pow_eq_one_aux {m : ℕ} (hm : m ≠ 0)
    (dom : I ↪ K) (hn : Fintype.card I = m) (hpow : ∀ i : I, (dom i) ^ m = 1)
    {z : K} (hz : z ^ m = 1) : ∃ i : I, dom i = z := by
  by_contra hno; push Not at hno
  let H : Finset K := univ.image dom
  have hHcard : H.card = m := by rw [card_image_of_injective _ dom.injective, card_univ, hn]
  have hzH : z ∉ H := fun hmem => by obtain ⟨i, _, hi⟩ := mem_image.mp hmem; exact hno i hi
  let P : K[X] := X ^ m - C 1
  have hPdeg : P.natDegree = m := natDegree_X_pow_sub_C _
  have hPne : P ≠ 0 := fun h0 => hm (by simpa [h0] using hPdeg.symm)
  have hroots : (insert z H).card ≤ P.natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hPne Function.injective_id.injOn
    intro x hx; rcases mem_insert.mp hx with rfl | hxH
    · simp [P, hz]
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hxH; simp [P, hpow i]
  rw [card_insert_of_notMem hzH, hHcard, hPdeg] at hroots; omega

private theorem exists_index_of_pow_eq_one
    (dom : I ↪ K) (hn : Fintype.card I = n) (hpow : ∀ i : I, (dom i) ^ n = 1)
    {z : K} (hz : z ^ n = 1) : ∃ i : I, dom i = z :=
  exists_index_of_pow_eq_one_aux (by decide : n ≠ 0) dom hn hpow hz

/-- **Homothetic involution star cap (`0 ≤ s ≤ 4`)**: if `τ : I → I` is an involution (`τ ∘ τ = id`)
with at most `2` fixed points preserving `projMap P Q ∘ dom`, then the quartet's site labels plus
up to `20,607,410` residual labels number at most **`1,899,655,770 < 2n`**. -/
theorem involution_cover_cap
    (dom : I ↪ K) (u v : I → K) (B₀ : K[X] × K[X]) (h P Q : K[X]) {s r ℓ other : ℕ}
    (hn : Fintype.card I = n) (hs : s ≤ 4) (hr : r ≤ s) (hh : h ≠ 0) (hhdeg : h.natDegree ≤ r)
    (hcop : IsCoprime P Q)
    (W₀ : Fin 4 → K[X] × K[X]) (hW₀deg : ∀ α, (W₀ α).1.natDegree ≤ ℓ ∧ (W₀ α).2.natDegree ≤ ℓ)
    (W : Fin 4 → K[X] × K[X])
    (hW : ∀ α,
      W α = (B₀.1 + h * homogComp (W₀ α).1 ℓ P Q, B₀.2 + h * homogComp (W₀ α).2 ℓ P Q))
    (hWdeg : ∀ α, (W α).1.natDegree ≤ d ∧ (W α).2.natDegree ≤ d)
    (htr : ∀ j : Fin 4, threeLineDeterminant
      (W (triangleIndices j 0)) (W (triangleIndices j 1)) (W (triangleIndices j 2)) ≠ 0)
    (hinc :
      (∑ x : I, (univ.filter fun α : Fin 4 => AgreesAt (u x) (v x) (dom x) (W α)).card) + s =
        n + 4 * d)
    (τ : I → I) (hτ : ∀ i, τ (τ i) = i)
    (hfix : (univ.filter fun i : I => τ i = i).card ≤ 2)
    (hinv_proj : ∀ i, projMap P Q (dom (τ i)) = projMap P Q (dom i))
    (hother : other ≤ 20607410) :
    (univ.biUnion (siteLabels dom u v W)).card + other ≤ 1899655770 := by
  obtain ⟨hpart, hsum, htri⟩ := physical_multiplicity_counts dom u v W hWdeg htr
  rw [hn] at hpart
  change (∑ x : I, headMult dom u v W x) + s = n + 4 * d at hinc
  have hsum' : multCount dom u v W 1 + 2 * multCount dom u v W 2 +
      3 * multCount dom u v W 3 + 4 * multCount dom u v W 4 + s = n + 4 * d := by omega
  obtain ⟨_, hbad12, _, _⟩ := near_saturated_multiplicity_bounds hs hr hpart hsum' htri
  let eqv := Fintype.equivFin I
  set Fix : Finset I := univ.filter fun i => τ i = i
  have hFix_le : Fix.card ≤ 2 := hfix
  let Rorb : Finset I := univ.filter fun i => eqv i < eqv (τ i)
  have hτ_inj : Function.Injective τ := Function.Involutive.injective hτ
  have hdis_R_τR : Disjoint Rorb (Rorb.image τ) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi2
    have h1 : eqv (τ j) < eqv (τ (τ j)) := (mem_filter.mp hi1).2
    rw [hτ j] at h1; exact lt_asymm h1 (mem_filter.mp hj).2
  have hdis_Fix : Disjoint (Rorb ∪ Rorb.image τ) Fix := by
    rw [Finset.disjoint_left]; intro i hi hif
    have hti : τ i = i := (mem_filter.mp hif).2
    rcases mem_union.mp hi with h1 | h2
    · have hlt := (mem_filter.mp h1).2; rw [hti] at hlt; exact lt_irrefl _ hlt
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h2
      have hlt := (mem_filter.mp hj).2; rw [hτ j] at hti; rw [← hti] at hlt
      exact lt_irrefl _ hlt
  have huniv_eq : Rorb ∪ Rorb.image τ ∪ Fix = univ := by
    ext i; simp only [mem_univ, iff_true]
    rcases lt_trichotomy (eqv i) (eqv (τ i)) with hlt | heq | hgt
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ i, hlt⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ i, (eqv.injective heq).symm⟩)
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨τ i, ?_, hτ i⟩))
      exact mem_filter.mpr ⟨mem_univ _, by rwa [hτ i]⟩
  have hcard_part : 2 * Rorb.card + Fix.card = n := by
    have hc := congrArg Finset.card huniv_eq
    rw [card_union_of_disjoint hdis_Fix, card_union_of_disjoint hdis_R_τR,
      card_image_of_injective _ hτ_inj, card_univ, hn] at hc; omega
  let BadSite : Finset I := univ.filter fun x =>
    h.eval (dom x) = 0 ∨ headMult dom u v W x = 0 ∨ 3 ≤ headMult dom u v W x
  have hBadSite_le : BadSite.card ≤ 12 := by
    let Z := univ.filter fun x => h.eval (dom x) = 0
    let S₀ := univ.filter fun x => headMult dom u v W x = 0
    let S₃ := univ.filter fun x => headMult dom u v W x = 3
    let S₄ := univ.filter fun x => headMult dom u v W x = 4
    have hZle : Z.card ≤ r := (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh
      dom.injective.injOn fun _ hx => (mem_filter.mp hx).2).trans hhdeg
    have hsub : BadSite ⊆ Z ∪ S₀ ∪ S₃ ∪ S₄ := fun x hx => by
      have hm4 : headMult dom u v W x ≤ 4 := (card_filter_le _ _).trans (by simp)
      rcases (mem_filter.mp hx).2 with hz | hm0 | hm34
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_univ x, hz⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_univ x, hm0⟩)))
      · by_cases hm3 : headMult dom u v W x = 3
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ x, hm3⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x, by omega⟩)
    have c1 := (card_le_card hsub).trans (card_union_le _ _)
    have c2 := card_union_le (Z ∪ S₀) S₃; have c3 := card_union_le Z S₀
    have hs0 : S₀.card = multCount dom u v W 0 := rfl
    have hs3 : S₃.card = multCount dom u v W 3 := rfl
    have hs4 : S₄.card = multCount dom u v W 4 := rfl
    omega
  let BadOrb : Finset I := Rorb.filter fun i => i ∈ BadSite ∨ τ i ∈ BadSite
  have hBadOrb_le : BadOrb.card ≤ 12 := by
    let pick (i : I) : I := if i ∈ BadSite then i else τ i
    have hinj : Set.InjOn pick ↑BadOrb := fun i₁ hi₁ i₂ hi₂ heq => by
      have h1 := mem_filter.mp hi₁; have h2 := mem_filter.mp hi₂; dsimp [pick] at heq
      by_cases b1 : i₁ ∈ BadSite <;> by_cases b2 : i₂ ∈ BadSite <;>
        simp only [b1, b2, ↓reduceIte] at heq
      · exact heq
      · exact absurd (heq ▸ mem_image_of_mem τ h2.1) (Finset.disjoint_left.mp hdis_R_τR h1.1)
      · exact absurd (heq.symm ▸ mem_image_of_mem τ h1.1) (Finset.disjoint_left.mp hdis_R_τR h2.1)
      · exact hτ_inj heq
    have himg : BadOrb.image pick ⊆ BadSite := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; dsimp [pick]
      split_ifs with hb
      · exact hb
      · exact ((mem_filter.mp hi).2).resolve_left hb
    exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card himg).trans hBadSite_le)
  let orbLabels (i : I) : Finset K := siteLabels dom u v W i ∪ siteLabels dom u v W (τ i)
  have hlocal (i : I) (hi : i ∈ Rorb) :
      2 * (orbLabels i).card + 3 * (headMult dom u v W i + headMult dom u v W (τ i)) ≤
        16 + (if i ∈ BadOrb then 24 else 0) := by
    by_cases hbad : i ∈ BadOrb
    · simp only [hbad, ↓reduceIte]
      have hM : (orbLabels i).card ≤ 8 := (card_union_le _ _).trans (Nat.add_le_add
        (siteLabels_card_le_four dom u v W i) (siteLabels_card_le_four dom u v W (τ i)))
      have hm_le1 : headMult dom u v W i ≤ 4 := (card_filter_le _ _).trans (by simp)
      have hm_le2 : headMult dom u v W (τ i) ≤ 4 := (card_filter_le _ _).trans (by simp)
      by_cases hsum7 : headMult dom u v W i + headMult dom u v W (τ i) ≤ 7
      · omega
      · have hm4_1 : headMult dom u v W i = 4 := by omega
        have hm4_2 : headMult dom u v W (τ i) = 4 := by omega
        have hall1 : ∀ α : Fin 4, AgreesAt (u i) (v i) (dom i) (W α) := by
          have heq : (univ.filter fun α : Fin 4 => AgreesAt (u i) (v i) (dom i) (W α)) = univ :=
            eq_of_subset_of_card_le (subset_univ _)
              (by change (univ : Finset (Fin 4)).card ≤ headMult dom u v W i; rw [hm4_1]; simp)
          intro α; have hmem : α ∈ univ := mem_univ α; rw [← heq] at hmem
          exact (mem_filter.mp hmem).2
        have hall2 : ∀ α : Fin 4, AgreesAt (u (τ i)) (v (τ i)) (dom (τ i)) (W α) := by
          have heq : (univ.filter fun α : Fin 4 =>
              AgreesAt (u (τ i)) (v (τ i)) (dom (τ i)) (W α)) = univ :=
            eq_of_subset_of_card_le (subset_univ _)
              (by change (univ : Finset (Fin 4)).card ≤ headMult dom u v W (τ i); rw [hm4_2]; simp)
          intro α; have hmem : α ∈ univ := mem_univ α; rw [← heq] at hmem
          exact (mem_filter.mp hmem).2
        have hemp1 : siteLabels dom u v W i = ∅ := by
          unfold siteLabels; rw [image_eq_empty, filter_eq_empty_iff]
          exact fun α _ => not_not.mpr (hall1 α).2
        have hemp2 : siteLabels dom u v W (τ i) = ∅ := by
          unfold siteLabels; rw [image_eq_empty, filter_eq_empty_iff]
          exact fun α _ => not_not.mpr (hall2 α).2
        rw [hm4_1, hm4_2]; simp [orbLabels, hemp1, hemp2]
    · simp only [hbad, ↓reduceIte, add_zero]
      have hnot1 : i ∉ BadSite := fun hb => hbad (mem_filter.mpr ⟨hi, Or.inl hb⟩)
      have hnot2 : τ i ∉ BadSite := fun hb => hbad (mem_filter.mpr ⟨hi, Or.inr hb⟩)
      simp only [BadSite, mem_filter, mem_univ, true_and] at hnot1 hnot2
      push Not at hnot1 hnot2
      obtain ⟨hreg1, hm1_ne0, hm1_le2⟩ := hnot1; obtain ⟨hreg2, hm2_ne0, hm2_le2⟩ := hnot2
      obtain ⟨β₁, hβ₁⟩ := Finset.card_pos.mp (show 0 < headMult dom u v W i by omega)
      obtain ⟨β₂, hβ₂⟩ := Finset.card_pos.mp (show 0 < headMult dom u v W (τ i) by omega)
      have hag1 : AgreesAt (u i) (v i) (dom i) (W β₁) := (mem_filter.mp hβ₁).2
      have hag2 : AgreesAt (u (τ i)) (v (τ i)) (dom (τ i)) (W β₂) := (mem_filter.mp hβ₂).2
      let y := projMap P Q (dom i)
      let pts (α : Fin 4) : K × K := (evalProj (W₀ α).1 ℓ y, evalProj (W₀ α).2 ℓ y)
      let Pset : Finset (K × K) := univ.image pts
      let wt (p : K × K) : ℕ := (univ.filter fun α : Fin 4 => pts α = p).card
      let dir (p q : K × K) : Option K :=
        if q.2 = p.2 then none else some (-((q.1 - p.1) / (q.2 - p.2)))
      have hsymm (p q : K × K) : dir p q = dir q p := by
        dsimp [dir]
        by_cases hqp : q.2 = p.2
        · simp [hqp]
        · have hpq : p.2 ≠ q.2 := fun he => hqp he.symm
          simp only [hqp, hpq, ↓reduceIte, Option.some.injEq, neg_inj]
          rw [div_eq_div_iff (sub_ne_zero.mpr hqp) (sub_ne_zero.mpr hpq)]; ring
      have htot_wt : ∑ p ∈ Pset, wt p = 4 := by
        simpa only [Pset, wt, card_univ, Fintype.card_fin] using
          (Finset.card_eq_sum_card_image pts univ).symm
      have hpos_wt (p : K × K) (hp : p ∈ Pset) : 1 ≤ wt p := by
        obtain ⟨α, _, rfl⟩ := mem_image.mp hp
        exact card_pos.mpr ⟨α, mem_filter.mpr ⟨mem_univ α, rfl⟩⟩
      have hwt_eq : ∀ (x : I) (hxreg : h.eval (dom x) ≠ 0) (hyx : projMap P Q (dom x) = y)
          (β : Fin 4) (hβ : AgreesAt (u x) (v x) (dom x) (W β)),
          wt (pts β) = headMult dom u v W x ∧
          (siteLabels dom u v W x).image Option.some ⊆ star Pset dir (pts β) := by
        intro x hxreg hyx β hβ
        let sc := h.eval (dom x) * scaleAt ℓ P Q (dom x)
        have hsc : sc ≠ 0 := mul_ne_zero hxreg (scaleAt_ne_zero hcop ℓ (dom x))
        have hev (α : Fin 4) :
            (W α).1.eval (dom x) = B₀.1.eval (dom x) + sc * (pts α).1 ∧
            (W α).2.eval (dom x) = B₀.2.eval (dom x) + sc * (pts α).2 := by
          rw [hW α]; dsimp [pts, sc]
          rw [← hyx, eval_add, eval_mul, eval_homogComp (hW₀deg α).1,
            eval_add, eval_mul, eval_homogComp (hW₀deg α).2]
          exact ⟨by ring, by ring⟩
        have hiff (α : Fin 4) : pts α = pts β ↔ AgreesAt (u x) (v x) (dom x) (W α) := by
          constructor
          · intro hp_eq
            exact ⟨by rw [(hev α).1, hp_eq, ← (hev β).1, hβ.1],
              by rw [(hev α).2, hp_eq, ← (hev β).2, hβ.2]⟩
          · rintro ⟨ha1, ha2⟩
            have e1 := (hev α).1.symm.trans (ha1.trans (hβ.1.symm.trans (hev β).1))
            have e2 := (hev α).2.symm.trans (ha2.trans (hβ.2.symm.trans (hev β).2))
            ext
            · exact mul_left_cancel₀ hsc (add_left_cancel e1)
            · exact mul_left_cancel₀ hsc (add_left_cancel e2)
        refine ⟨congrArg Finset.card (filter_congr fun α _ => hiff α), fun oz hoz => ?_⟩
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hoz; obtain ⟨α, hα, rfl⟩ := mem_image.mp hz
        have hne_p2 : (pts α).2 ≠ (pts β).2 :=
          fun he => (mem_filter.mp hα).2 (by rw [(hev α).2, he, ← (hev β).2, hβ.2])
        refine mem_image.mpr ⟨pts α, mem_erase.mpr
          ⟨fun he => hne_p2 (congrArg Prod.snd he), mem_image_of_mem pts (mem_univ α)⟩, ?_⟩
        dsimp [dir]; simp only [hne_p2, ↓reduceIte, Option.some.injEq]
        rw [← hβ.1, ← hβ.2, (hev α).1, (hev β).1, (hev α).2, (hev β).2,
          show B₀.1.eval (dom x) + sc * (pts α).1 - (B₀.1.eval (dom x) + sc * (pts β).1) =
            sc * ((pts α).1 - (pts β).1) by ring,
          show B₀.2.eval (dom x) + sc * (pts α).2 - (B₀.2.eval (dom x) + sc * (pts β).2) =
            sc * ((pts α).2 - (pts β).2) by ring,
          mul_div_mul_left _ _ hsc]
      obtain ⟨hwt1, hsub1⟩ := hwt_eq i hreg1 rfl β₁ hag1
      obtain ⟨hwt2, hsub2⟩ := hwt_eq (τ i) hreg2 (hinv_proj i) β₂ hag2
      have htwo := two_stars Pset wt dir hsymm htot_wt hpos_wt
        (mem_image_of_mem pts (mem_univ β₁)) (mem_image_of_mem pts (mem_univ β₂))
        (by omega) (by omega)
      have himg_sub : (orbLabels i).image Option.some ⊆
          star Pset dir (pts β₁) ∪ star Pset dir (pts β₂) := by
        dsimp only [orbLabels]; rw [image_union]; exact union_subset_union hsub1 hsub2
      have hcard_orb : (orbLabels i).card ≤
          (star Pset dir (pts β₁) ∪ star Pset dir (pts β₂)).card := by
        rw [← card_image_of_injective (orbLabels i) (Option.some_injective K)]
        exact card_le_card himg_sub
      omega
  have hsum_local := Finset.sum_le_sum (s := Rorb) hlocal
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_local
  have hbad_sum : (∑ i ∈ Rorb, if i ∈ BadOrb then 24 else 0) = 24 * BadOrb.card := by
    have hfilt_eq : Rorb.filter (fun i => i ∈ BadOrb) = BadOrb := by
      ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
    rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hbad_sum] at hsum_local
  have hsum_m :
      (∑ i ∈ Rorb, headMult dom u v W i + ∑ i ∈ Rorb, headMult dom u v W (τ i)) +
        ∑ i ∈ Fix, headMult dom u v W i = ∑ x : I, headMult dom u v W x := by
    rw [← Finset.sum_image (f := headMult dom u v W) (s := Rorb) (fun _ _ _ _ h => hτ_inj h),
      ← Finset.sum_union hdis_R_τR, ← Finset.sum_union hdis_Fix, huniv_eq]
  have hFix_m : (∑ i ∈ Fix, headMult dom u v W i) ≤ 4 * Fix.card := by
    calc ∑ i ∈ Fix, headMult dom u v W i ≤ ∑ _i ∈ Fix, 4 :=
          Finset.sum_le_sum fun _ _ => (card_filter_le _ _).trans (by simp)
      _ = 4 * Fix.card := by simp [Nat.mul_comm]
  have hFix_labels : (Fix.biUnion (siteLabels dom u v W)).card ≤ 4 * Fix.card :=
    card_biUnion_le_mul Fix _ 4 fun i _ => siteLabels_card_le_four dom u v W i
  have hunion_all : univ.biUnion (siteLabels dom u v W) =
      Rorb.biUnion orbLabels ∪ Fix.biUnion (siteLabels dom u v W) := by
    ext z; simp only [mem_biUnion, mem_union, orbLabels]
    constructor
    · rintro ⟨x, _, hzx⟩
      rcases mem_union.mp (huniv_eq.symm ▸ mem_univ x) with hxR | hxF
      · rcases mem_union.mp hxR with hx1 | hx2
        · exact Or.inl ⟨x, hx1, Or.inl hzx⟩
        · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx2; exact Or.inl ⟨j, hj, Or.inr hzx⟩
      · exact Or.inr ⟨x, hxF, hzx⟩
    · rintro (⟨i, _, hzx | hzx⟩ | ⟨i, _, hzx⟩)
      · exact ⟨i, mem_univ i, hzx⟩
      · exact ⟨τ i, mem_univ (τ i), hzx⟩
      · exact ⟨i, mem_univ i, hzx⟩
  have hcard_all : (univ.biUnion (siteLabels dom u v W)).card ≤
      (∑ i ∈ Rorb, (orbLabels i).card) + 4 * Fix.card := by
    rw [hunion_all]; exact (card_union_le _ _).trans (Nat.add_le_add card_biUnion_le hFix_labels)
  simp only [n, d] at hinc hcard_part; omega

/-- **Quadratic (`q₀ = 2`) cover exclusion (`0 ≤ s ≤ 4`)**: over any `[CharP K p]` (`p > 2^40`),
no near-saturated quartet on `H = μ_{2^30}` can factor through coprime `(P, Q)` of degree `2`. -/
theorem no_quadratic_cover {p : ℕ} [CharP K p]
    (hp : p.Prime) (hbig : 2 ^ 40 < p)
    (dom : I ↪ K) (hn : Fintype.card I = n) (hpow : ∀ i : I, (dom i) ^ n = 1)
    (u v : I → K) (B₀ : K[X] × K[X]) (h P Q : K[X]) {s r ℓ other : ℕ}
    (hs : s ≤ 4) (hr : r ≤ s) (hh : h ≠ 0) (hhdeg : h.natDegree ≤ r)
    (hcop : IsCoprime P Q) (hP : P.natDegree = 2) (hQ : Q.natDegree < 2) (hℓ : 2 * ℓ ≤ d - r)
    (W₀ : Fin 4 → K[X] × K[X]) (hW₀deg : ∀ α, (W₀ α).1.natDegree ≤ ℓ ∧ (W₀ α).2.natDegree ≤ ℓ)
    (W : Fin 4 → K[X] × K[X])
    (hW : ∀ α,
      W α = (B₀.1 + h * homogComp (W₀ α).1 ℓ P Q, B₀.2 + h * homogComp (W₀ α).2 ℓ P Q))
    (hWdeg : ∀ α, (W α).1.natDegree ≤ d ∧ (W α).2.natDegree ≤ d)
    (htr : ∀ j : Fin 4, threeLineDeterminant
      (W (triangleIndices j 0)) (W (triangleIndices j 1)) (W (triangleIndices j 2)) ≠ 0)
    (hinc :
      (∑ x : I, (univ.filter fun α : Fin 4 => AgreesAt (u x) (v x) (dom x) (W α)).card) + s =
        n + 4 * d)
    (hother : other ≤ 20607410) :
    (univ.biUnion (siteLabels dom u v W)).card + other ≤ 1899655770 := by
  obtain ⟨hdet, hcoll, hneg, hrec⟩ := quadratic_deck_involution hcop hP hQ
  set a := -(P.coeff 2 * Q.coeff 0); set b := P.coeff 0 * Q.coeff 1 - P.coeff 1 * Q.coeff 0
  set c := P.coeff 2 * Q.coeff 1
  have hx_ne0 (i : I) : dom i ≠ 0 := fun hz => by
    have hp1 := hpow i; rw [hz, zero_pow (by decide : n ≠ 0)] at hp1; exact zero_ne_one hp1
  have htr₀ (j : Fin 4) : threeLineDeterminant
      (W₀ (triangleIndices j 0)) (W₀ (triangleIndices j 1)) (W₀ (triangleIndices j 2)) ≠ 0 := by
    intro hz; apply htr j
    have heq := threeLineDeterminant_homogComp B₀ h P Q ℓ W₀ hW₀deg
      (triangleIndices j 0) (triangleIndices j 1) (triangleIndices j 2)
    simpa only [← hW, hz, homogComp_zero, mul_zero] using heq
  obtain ⟨hpart, hsum, htri⟩ := physical_multiplicity_counts dom u v W hWdeg htr
  rw [hn] at hpart; change (∑ x : I, headMult dom u v W x) + s = n + 4 * d at hinc
  have hsum' : multCount dom u v W 1 + 2 * multCount dom u v W 2 +
      3 * multCount dom u v W 3 + 4 * multCount dom u v W 4 + s = n + 4 * d := by omega
  obtain ⟨_, _, hEreg_floor, _⟩ := near_saturated_multiplicity_bounds hs hr hpart hsum' htri
  let Ereg : Finset I := univ.filter fun i : I => h.eval (dom i) ≠ 0 ∧ 2 ≤ headMult dom u v W i
  have hEreg_card : 536870892 ≤ Ereg.card := by
    let Z := univ.filter fun i : I => h.eval (dom i) = 0
    let M2 := univ.filter fun i : I => 2 ≤ headMult dom u v W i
    have hZle : Z.card ≤ r := (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh
      dom.injective.injOn fun _ hx => (mem_filter.mp hx).2).trans hhdeg
    have hM2_eq : M2.card = multCount dom u v W 2 + multCount dom u v W 3 +
        multCount dom u v W 4 := by
      let S₂ := univ.filter fun x => headMult dom u v W x = 2
      let S₃ := univ.filter fun x => headMult dom u v W x = 3
      let S₄ := univ.filter fun x => headMult dom u v W x = 4
      have hsub : M2 = S₂ ∪ S₃ ∪ S₄ := by
        ext x; have hm4 : headMult dom u v W x ≤ 4 := (card_filter_le _ _).trans (by simp)
        simp only [M2, S₂, S₃, S₄, mem_filter, mem_union, mem_univ, true_and]; omega
      have hd23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun x h1 h2 => by
        have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; omega
      have hd234 : Disjoint (S₂ ∪ S₃) S₄ := Finset.disjoint_left.mpr fun x h12 h4 => by
        have e4 := (mem_filter.mp h4).2; rcases mem_union.mp h12 with h2 | h3
        · have e2 := (mem_filter.mp h2).2; omega
        · have e3 := (mem_filter.mp h3).2; omega
      rw [hsub, card_union_of_disjoint hd234, card_union_of_disjoint hd23]
      rfl
    have hM2_sub : M2 ⊆ Ereg ∪ Z := fun x hx => by
      by_cases hz : h.eval (dom x) = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x, hz⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ x, hz, (mem_filter.mp hx).2⟩)
    have hc := (card_le_card hM2_sub).trans (card_union_le Ereg Z); omega
  let Spair : Finset I := univ.filter fun i : I =>
    ∃ j : I, j ≠ i ∧ projMap P Q (dom i) = projMap P Q (dom j)
  have hsolo_le_coinc : (Ereg \ Spair).card ≤ 4 * ℓ := by
    have hinj : Set.InjOn (fun i : I => projMap P Q (dom i)) ↑(Ereg \ Spair) :=
      fun i₁ hi₁ i₂ _ heq => by
        by_contra hne
        exact (mem_sdiff.mp hi₁).2 (mem_filter.mpr ⟨mem_univ i₁, i₂, Ne.symm hne, heq⟩)
    rw [← card_image_of_injOn hinj]
    refine coincidence_fibers_le W₀ ℓ hW₀deg htr₀ _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨_, hreg, hm2⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    obtain ⟨β₁, hβ₁, β₂, hβ₂, hne⟩ :=
      Finset.one_lt_card.mp (show 1 < headMult dom u v W x by omega)
    have hpts := (siteLabels_subset_fiberSlopes dom u v B₀ h P Q ℓ W₀ hcop hW₀deg hreg hne
      (by rw [← hW β₁]; exact (mem_filter.mp hβ₁).2)
      (by rw [← hW β₂]; exact (mem_filter.mp hβ₂).2)).1
    exact ⟨β₁, β₂, hne, congrArg Prod.fst hpts, congrArg Prod.snd hpts⟩
  by_cases hbc0 : b = 0 ∧ c = 0
  · have hneg1_pow : (-1 : K) ^ n = 1 := by
      rw [show n = 2 * 536870912 by decide, pow_mul, neg_one_sq, one_pow]
    have hneg_pow (i : I) : (-dom i) ^ n = 1 := by rw [neg_pow, hneg1_pow, one_mul, hpow i]
    let τ (i : I) : I := Classical.choose (exists_index_of_pow_eq_one dom hn hpow (hneg_pow i))
    have hτ_dom (i : I) : dom (τ i) = -dom i :=
      Classical.choose_spec (exists_index_of_pow_eq_one dom hn hpow (hneg_pow i))
    have hτ_inv (i : I) : τ (τ i) = i := dom.injective (by rw [hτ_dom, hτ_dom, neg_neg])
    have hfix0 : (univ.filter fun i : I => τ i = i).card ≤ 2 := by
      have hemp : (univ.filter fun i : I => τ i = i) = ∅ := by
        rw [filter_eq_empty_iff]; intro i _ heq
        have hdom := congrArg dom heq; rw [hτ_dom] at hdom
        have h2 : (2 : K) * dom i = 0 := by linear_combination -hdom
        have h2ne : (2 : K) ≠ 0 := fun h20 => by
          have hle := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K p 2).mp h20); omega
        exact hx_ne0 i ((mul_eq_zero.mp h2).resolve_left h2ne)
      simp [hemp]
    exact involution_cover_cap dom u v B₀ h P Q hn hs hr hh hhdeg hcop W₀ hW₀deg W hW hWdeg
      htr hinc τ hτ_inv hfix0 (fun i => by rw [hτ_dom]; exact hneg hbc0 (dom i)) hother
  · by_cases ha0 : a = 0
    · obtain ⟨hlam_ne, hlam_proj, hlam_prod⟩ := hrec ha0
      set lam := b / c
      by_cases hlam_in : lam ^ n = 1
      · have hrec_pow (i : I) : (lam / dom i) ^ n = 1 := by rw [div_pow, hlam_in, hpow i, div_one]
        let τ (i : I) : I := Classical.choose (exists_index_of_pow_eq_one dom hn hpow (hrec_pow i))
        have hτ_dom (i : I) : dom (τ i) = lam / dom i :=
          Classical.choose_spec (exists_index_of_pow_eq_one dom hn hpow (hrec_pow i))
        have hτ_inv (i : I) : τ (τ i) = i :=
          dom.injective (by rw [hτ_dom, hτ_dom, div_div_cancel₀ hlam_ne])
        have hfix2 : (univ.filter fun i : I => τ i = i).card ≤ 2 := by
          let Fpoly : K[X] := X ^ 2 - C lam
          have hFdeg : Fpoly.natDegree = 2 := natDegree_X_pow_sub_C _
          have hFne : Fpoly ≠ 0 := fun h0 => by simp [h0] at hFdeg
          refine (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hFne
            dom.injective.injOn ?_).trans hFdeg.le
          intro i hi
          have heq := congrArg dom (mem_filter.mp hi).2; rw [hτ_dom] at heq
          have hsq : dom i ^ 2 = lam := by
            have hd := (div_eq_iff (hx_ne0 i)).mp heq; linear_combination -hd
          simp [Fpoly, hsq]
        exact involution_cover_cap dom u v B₀ h P Q hn hs hr hh hhdeg hcop W₀ hW₀deg W hW hWdeg
          htr hinc τ hτ_inv hfix2
          (fun i => by rw [hτ_dom]; exact hlam_proj (dom i) (hx_ne0 i)) hother
      · exfalso
        have hemp : Spair = ∅ := by
          rw [filter_eq_empty_iff]; intro i _ ⟨j, hji, heq⟩
          have hxy := hlam_prod (dom i) (dom j) (fun he => hji (dom.injective he).symm) heq
          exact hlam_in (by rw [← hxy, mul_pow, hpow i, hpow j, mul_one])
        rw [hemp, sdiff_empty] at hsolo_le_coinc; simp only [d] at hℓ; omega
    · exfalso
      have hdiag : b ≠ 0 ∨ c ≠ 0 := by tauto
      let partner (i : Spair) : I := Classical.choose (mem_filter.mp i.property).2
      have hpartner_spec (i : Spair) :
          partner i ≠ i.val ∧ projMap P Q (dom i.val) = projMap P Q (dom (partner i)) :=
        Classical.choose_spec (mem_filter.mp i.property).2
      have hSpair_le : Spair.card ≤ 3143679 := by
        rw [← Fintype.card_coe Spair]
        exact production_graph_graded hp hbig
          (fun i : Spair => dom i.val) (fun i : Spair => dom (partner i))
          (fun i₁ i₂ he => Subtype.ext (dom.injective he))
          (fun i => by simpa [n] using hpow i.val)
          (fun i => by simpa [n] using hpow (partner i))
          hdet hdiag (Or.inl ha0)
          (fun i => by
            have hne : dom i.val ≠ dom (partner i) :=
              fun he => (hpartner_spec i).1 (dom.injective he).symm
            simpa [sub_eq_add_neg] using
              hcoll (dom i.val) (dom (partner i)) hne (hpartner_spec i).2)
      have hdiff_card : Ereg.card ≤ (Ereg \ Spair).card + Spair.card := by
        have h1 := card_sdiff_add_card_inter Ereg Spair
        have h2 : (Ereg ∩ Spair).card ≤ Spair.card := card_le_card inter_subset_right
        omega
      simp only [d] at hℓ; omega

/-- **Master birationality theorem across all five near-saturated profiles (`0 ≤ s ≤ 4`)**:
Over any `[CharP K p]` (`p > 2^40`) and on the `2^30`-th roots of unity, a near-saturated quartet
(total core incidence `n + 4d - s`) whose primitive difference tuple `(A, B)` factors through a
coprime rational cover `(P, Q)` of degree `q₀ = max P.natDegree Q.natDegree ≥ 2` has at most
`1,989,134,162 < 2n` site labels, including the residual allowance `other ≤ 20,607,410`. -/
theorem no_proper_rational_cover {p : ℕ} [CharP K p]
    (hp : p.Prime) (hbig : 2 ^ 40 < p)
    (dom : I ↪ K) (hn : Fintype.card I = n) (hpow : ∀ i : I, (dom i) ^ n = 1)
    (u v : I → K) (W : Fin 4 → K[X] × K[X])
    (h : K[X]) (A B uA uB fA fB : Fin 3 → K[X]) (P Q : K[X]) {s r q₀ ℓ other : ℕ}
    (hs : s ≤ 4) (hr : r ≤ s) (hh : h ≠ 0) (hhdeg : h.natDegree ≤ r)
    (hq₀ : 2 ≤ q₀) (hcop : IsCoprime P Q) (hmax : max P.natDegree Q.natDegree = q₀)
    (hprim : ∑ i : Fin 3, (uA i * A i + uB i * B i) = 1)
    (hm : ∀ i : Fin 3, (A i).natDegree ≤ d - r ∧ (B i).natDegree ≤ d - r)
    (hfdeg : ∀ i : Fin 3, (fA i).natDegree ≤ ℓ ∧ (fB i).natDegree ≤ ℓ)
    (hA : ∀ i : Fin 3, A i = homogComp (fA i) ℓ P Q)
    (hB : ∀ i : Fin 3, B i = homogComp (fB i) ℓ P Q)
    (hW_diff : ∀ i : Fin 3, W i.succ = ((W 0).1 + h * A i, (W 0).2 + h * B i))
    (hWdeg : ∀ α : Fin 4, (W α).1.natDegree ≤ d ∧ (W α).2.natDegree ≤ d)
    (htr : ∀ j : Fin 4, threeLineDeterminant
      (W (triangleIndices j 0)) (W (triangleIndices j 1)) (W (triangleIndices j 2)) ≠ 0)
    (hinc :
      (∑ x : I, (univ.filter fun α : Fin 4 => AgreesAt (u x) (v x) (dom x) (W α)).card) + s =
        n + 4 * d)
    (hother : other ≤ 20607410) :
    (univ.biUnion (siteLabels dom u v W)).card + other ≤ 1989134162 := by
  have hnonconst : ∃ i : Fin 3, 0 < (A i).natDegree ∨ 0 < (B i).natDegree := by
    by_contra hall0; push Not at hall0
    let dA : Fin 4 → K[X] := Fin.cases 0 A
    let dB : Fin 4 → K[X] := Fin.cases 0 B
    have hd_rep (α : Fin 4) : (W α).1 = (W 0).1 + h * dA α ∧ (W α).2 = (W 0).2 + h * dB α :=
      Fin.cases (motive := fun α => (W α).1 = (W 0).1 + h * dA α ∧ (W α).2 = (W 0).2 + h * dB α)
        (by simp [dA, dB])
        (fun i => ⟨congrArg Prod.fst (hW_diff i), congrArg Prod.snd (hW_diff i)⟩) α
    have hd_deg0 (α : Fin 4) : (dA α).natDegree = 0 ∧ (dB α).natDegree = 0 :=
      Fin.cases (motive := fun α => (dA α).natDegree = 0 ∧ (dB α).natDegree = 0)
        (by simp [dA, dB]) (fun i => ⟨Nat.eq_zero_of_le_zero (hall0 i).1,
          Nat.eq_zero_of_le_zero (hall0 i).2⟩) α
    have hdiff_le (α β : Fin 4) : ((W α).1 - (W β).1).natDegree ≤ r ∧
        ((W α).2 - (W β).2).natDegree ≤ r := by
      have e1 : (W α).1 - (W β).1 = h * (dA α - dA β) := by
        rw [(hd_rep α).1, (hd_rep β).1]; ring
      have e2 : (W α).2 - (W β).2 = h * (dB α - dB β) := by
        rw [(hd_rep α).2, (hd_rep β).2]; ring
      have hs1 : (dA α - dA β).natDegree = 0 := Nat.eq_zero_of_le_zero
        ((natDegree_sub_le _ _).trans (by rw [(hd_deg0 α).1, (hd_deg0 β).1]; exact le_rfl))
      have hs2 : (dB α - dB β).natDegree = 0 := Nat.eq_zero_of_le_zero
        ((natDegree_sub_le _ _).trans (by rw [(hd_deg0 α).2, (hd_deg0 β).2]; exact le_rfl))
      exact ⟨by rw [e1]; exact natDegree_mul_le.trans (by omega),
        by rw [e2]; exact natDegree_mul_le.trans (by omega)⟩
    have htr_deg2r : ∀ j : Fin 4, (threeLineDeterminant
        (W (triangleIndices j 0)) (W (triangleIndices j 1))
        (W (triangleIndices j 2))).natDegree ≤ 2 * r := fun j => by
      unfold threeLineDeterminant
      have d10 := hdiff_le (triangleIndices j 1) (triangleIndices j 0)
      have d20 := hdiff_le (triangleIndices j 2) (triangleIndices j 0)
      exact (natDegree_sub_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
    obtain ⟨hpart, hsum, htri2r⟩ :=
      physical_multiplicity_counts_of_tri_deg dom u v W htr_deg2r htr
    rw [hn] at hpart
    change (∑ x : I, headMult dom u v W x) + s = n + 4 * d at hinc
    simp only [n, d] at hpart hinc; omega
  obtain ⟨P', Q', ℓ', gA, gB, hcop', hP', hQ', _, hℓ'mul, hgdeg, hAg, hBg⟩ :=
    canonicalize_cover hq₀ hcop hmax A B fA fB uA uB hprim hnonconst hm hfdeg hA hB
  let W₀ : Fin 4 → K[X] × K[X] := Fin.cases (0, 0) (fun i => (gA i, gB i))
  have hW₀deg (α : Fin 4) : (W₀ α).1.natDegree ≤ ℓ' ∧ (W₀ α).2.natDegree ≤ ℓ' :=
    Fin.cases (motive := fun α => (W₀ α).1.natDegree ≤ ℓ' ∧ (W₀ α).2.natDegree ≤ ℓ')
      (by simp [W₀]) (fun i => hgdeg i) α
  have hW_hom (α : Fin 4) : W α = ((W 0).1 + h * homogComp (W₀ α).1 ℓ' P' Q',
      (W 0).2 + h * homogComp (W₀ α).2 ℓ' P' Q') :=
    Fin.cases (motive := fun α => W α = ((W 0).1 + h * homogComp (W₀ α).1 ℓ' P' Q',
      (W 0).2 + h * homogComp (W₀ α).2 ℓ' P' Q')) (by simp [W₀])
      (fun i => by simp only [W₀, Fin.cases_succ, ← hAg i, ← hBg i]; exact hW_diff i) α
  by_cases hq3 : 3 ≤ q₀
  · have h3ℓ : 3 * ℓ' ≤ d - r :=
      (Nat.mul_comm 3 ℓ').trans_le ((Nat.mul_le_mul_left ℓ' hq3).trans hℓ'mul)
    exact no_cover_deg_ge_three dom u v (W 0) h P' Q' hn hs hr hh hhdeg hcop' h3ℓ W₀ hW₀deg
      W hW_hom hWdeg htr hinc hother
  · have hq2 : q₀ = 2 := by omega
    subst hq2
    exact (no_quadratic_cover hp hbig dom hn hpow u v (W 0) h P' Q' hs hr hh hhdeg hcop'
      hP' hQ' (by rwa [Nat.mul_comm]) W₀ hW₀deg W hW_hom hWdeg htr hinc hother).trans (by decide)

end MainExclusions

#print axioms near_saturated_multiplicity_bounds
#print axioms physical_multiplicity_counts
#print axioms canonicalize_cover
#print axioms coincidence_fibers_le
#print axioms fiber_repeated_slopes_le_two
#print axioms quadratic_deck_involution
#print axioms no_cover_deg_ge_three
#print axioms involution_cover_cap
#print axioms no_quadratic_cover
#print axioms no_proper_rational_cover
end ArkLib.ProximityGap.Frontier.CarbonMCAP2EighthCovers
