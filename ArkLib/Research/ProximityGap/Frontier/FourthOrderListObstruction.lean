/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TieredSeparantLists

/-! # Order-four separant stages of large jet weight do not fit a 128-bit budget at length `2^30`

A regular separant stage of order `r` and jet weight `j` is charged
`P_r(A) · j · (1 + 2K(j-1))^r` (`directJetStageCharge`, `TieredSeparantLists.charge`). The
incidence product `P_r(A)` is at least one for every agreement `A ≤ n`. At order four and
message dimension `k = 2^30/2^(i+1)` this leaves at least `j (1 + 2k(j-1))^4`, which already
exceeds `2^128` at the jet weights `j₀ = 4, 7, 10, 17` (rates `1/2, 1/4, 1/8, 1/16`). The bound
`j₀` is least among agreement-independent thresholds: at `A = 2^30` the weight `j₀ - 1` costs at
most `2^128` (`below`).

Every list bound available for an order-four profile with derivative budget `W ≥ 4` contains the
stage of the top jet weight `ν`: the common-order sum `directJetCommonOrderSum (2^30) A k k ν 4`
and the tiered sum `tieredSum (2^30) A k k ν e 4` with `e ≥ 1`. Both exceed
`2^128 > ⌊p/2^128⌋` once `ν ≥ j₀`, for every prime `p < 2^256` (`order_four_exceeds`). On the
full partition support the jet cap cannot be chosen smaller than `⌈L/D⌉ - 1`, because the pure
powers of `Y₀` are eligible (`jet_cap_forced`).

This does **not** say that order four never fits a sponsor budget. A profile whose jet degree is
below `j₀`, for instance on a support truncated by total jet degree
(`CappedPartitionSupport`), can fit: at rate `1/16` and the BLS budget the profile `v = 6`,
`W = 4`, `m = 2` certifies 694,901,464 errors. Every such profile found certifies fewer errors
than order three at every rate. Without any budget, truncated order-four supports with coarse
degree `k - 1` reach at most 198,229,260 / 467,597,246 / 669,719,072 / 813,207,488 errors in the
scanned range. Both facts are computed in `scripts/probes/fourth_order_lists/order4_truncated.py`
and are not formalised here.

## Main statements

* `charge_gt`: every order-four stage of jet weight `j ≥ j₀ i` costs more than `2^128`.
* `common_gt`, `tiered_gt`: the order-four common-order and tiered sums with jet cap `ν ≥ j₀ i`
  exceed `2^128`.
* `order_four_exceeds`: both exceed the integer budget `⌊p/2^128⌋` of every `p < 2^256`.
* `below`: the weights `j₀ i - 1` cost at most `2^128` at `A = 2^30`.
* `jet_cap_forced`: a jet cap for the partition support is at least every `t` with `D t < L`.
-/

namespace ProximityGap.FourthOrderListObstruction

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Finset TieredSeparantLists

/-- The message dimensions `2^29, 2^28, 2^27, 2^26` of the four prize rates at length `2^30`. -/
def dim : Fin 4 → ℕ := ![536870912, 268435456, 134217728, 67108864]

/-- The least order-four jet weight whose charge exceeds `2^128` at every agreement. -/
def j₀ : Fin 4 → ℕ := ![4, 7, 10, 17]

theorem dim_spec (i : Fin 4) : dim i * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

theorem incidence_one_le {n A : ℕ} (k : ℕ) (hAn : A ≤ n) (d : ℕ) :
    1 ≤ dimensionSensitiveIncidenceProduct n A k 1 d :=
  dimensionSensitiveIncidenceProduct_mono_dimension (n := n) (A := A) (k := k) (b := 1) hAn
    Nat.zero_lt_one (Nat.zero_le d)

theorem weight_mono (K r : ℕ) {j j' : ℕ} (h : j ≤ j') :
    j * (1 + 2*K*(j-1))^r ≤ j' * (1 + 2*K*(j'-1))^r :=
  Nat.mul_le_mul h (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h 1)) 1) r)

theorem threshold (i : Fin 4) : 2^128 < j₀ i * (1 + 2 * dim i * (j₀ i - 1))^4 := by
  fin_cases i <;> decide

/-- `j₀` is least among agreement-independent thresholds: at `A = 2^30` the incidence product is
one and the weight `j₀ i - 1` costs at most `2^128`. -/
theorem below (i : Fin 4) :
    charge (2^30) (2^30) (dim i) (dim i) 4 (j₀ i - 1) ≤ 2^128 := by
  fin_cases i <;>
  · simp only [charge, dim, j₀]
    norm_num [dimensionSensitiveIncidenceProduct]

/-- **Order-four stages are too expensive.** At every agreement `A ≤ 2^30`, an order-four stage
of jet weight at least `j₀ i` is charged more than `2^128`. -/
theorem charge_gt (i : Fin 4) {A j : ℕ} (hA : A ≤ 2^30) (hj : j₀ i ≤ j) :
    (2^128 : ℚ) < charge (2^30) A (dim i) (dim i) 4 j := by
  unfold charge
  have h1 := incidence_one_le (dim i) hA 4
  have hnat : 2^128 < j * (1 + 2 * dim i * (j - 1))^4 :=
    (threshold i).trans_le (weight_mono _ _ hj)
  have hq : (2^128 : ℚ) < (j : ℚ) * ((1 + 2 * dim i * (j - 1) : ℕ) : ℚ)^4 := by
    exact_mod_cast hnat
  calc (2^128 : ℚ) < (j : ℚ) * ((1 + 2 * dim i * (j - 1) : ℕ) : ℚ)^4 := hq
    _ ≤ dimensionSensitiveIncidenceProduct (2^30) A (dim i) 1 4 *
          ((j : ℚ) * ((1 + 2 * dim i * (j - 1) : ℕ) : ℚ)^4) :=
      le_mul_of_one_le_left (by positivity) h1
    _ = dimensionSensitiveIncidenceProduct (2^30) A (dim i) 1 4 * (j : ℚ) *
          ((1 + 2 * dim i * (j - 1) : ℕ) : ℚ)^4 := (mul_assoc _ _ _).symm

/-- The order-four common-order sum with jet cap `ν ≥ j₀ i` exceeds `2^128`. -/
theorem common_gt (i : Fin 4) {A ν : ℕ} (hA : A ≤ 2^30) (hν : j₀ i ≤ ν) :
    (2^128 : ℚ) < directJetCommonOrderSum (2^30) A (dim i) (dim i) ν 4 := by
  rw [common_eq]
  exact (charge_gt i hA hν).trans_le (single_le_sum (fun _ _ => charge_nonneg _ _ _ _ _ _)
    (mem_range.mpr (Nat.lt_succ_self ν)))

/-- The order-four tiered sum with at least one order-four stage and jet cap `ν ≥ j₀ i` exceeds
`2^128`. -/
theorem tiered_gt (i : Fin 4) {A ν e : ℕ} (hA : A ≤ 2^30) (hν : j₀ i ≤ ν) (he : 1 ≤ e) :
    (2^128 : ℚ) < tieredSum (2^30) A (dim i) (dim i) ν e 4 := by
  unfold tieredSum
  have htop := single_le_sum (f := fun l => charge (2^30) A (dim i) (dim i) 4 (ν - l))
    (fun _ _ => charge_nonneg _ _ _ _ _ _) (mem_range.mpr (show 0 < e by omega))
  simp only [Nat.sub_zero] at htop
  have hcom : 0 ≤ directJetCommonOrderSum (2^30) A (dim i) (dim i) ν (4 - 1) := by
    rw [common_eq]
    exact sum_nonneg fun _ _ => charge_nonneg _ _ _ _ _ _
  linarith [charge_gt i hA hν]

/-- Every integer budget `⌊p/2^128⌋` with `p < 2^256` is below `2^128`. -/
theorem budget_lt {p : ℕ} (hp : p < 2^256) : p / 2^128 < 2^128 :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hp)

/-- **Order four with jet cap at least `j₀` does not fit the sponsor budgets.** For every
`p < 2^256`, every agreement `A ≤ 2^30` and every jet cap `ν ≥ j₀ i`, the order-four common-order
sum and every order-four tiered sum with at least one top-order stage exceed `⌊p/2^128⌋`. Jet caps
below `j₀ i` are not covered. -/
theorem order_four_exceeds (i : Fin 4) {p A ν e : ℕ} (hp : p < 2^256) (hA : A ≤ 2^30)
    (hν : j₀ i ≤ ν) (he : 1 ≤ e) :
    ((p / 2^128 : ℕ) : ℚ) < directJetCommonOrderSum (2^30) A (dim i) (dim i) ν 4 ∧
      ((p / 2^128 : ℕ) : ℚ) < tieredSum (2^30) A (dim i) (dim i) ν e 4 := by
  have hb : ((p / 2^128 : ℕ) : ℚ) < 2^128 := by exact_mod_cast budget_lt hp
  exact ⟨hb.trans (common_gt i hA hν), hb.trans (tiered_gt i hA hν he)⟩

/-- A jet cap of the (untruncated) partition support is at least every `t` with `D t < L`: the
pure power `Y₀^t` is eligible. A support truncated by total jet degree has no such constraint. -/
theorem jet_cap_forced {D d W ν t : ℕ} {L : ℝ}
    (hν : ∀ u, PartitionSupportEligible D d W L u → totalJetDegree u ≤ ν)
    (ht : ((D * t : ℕ) : ℝ) < L) : t ≤ ν := by
  have hu : PartitionSupportEligible D d W L (Finsupp.single (some 0) t) := by
    refine ⟨?_, ?_⟩
    · simp [fullDerivativeJetWeight, jetDerivativeWeight, Finsupp.weight_single]
    · simpa [totalJetDegree, Finsupp.weight_single, jetDegreeWeight] using ht
  simpa [totalJetDegree, Finsupp.weight_single, jetDegreeWeight] using hν _ hu

end ProximityGap.FourthOrderListObstruction

#print axioms ProximityGap.FourthOrderListObstruction.charge_gt

#print axioms ProximityGap.FourthOrderListObstruction.below

#print axioms ProximityGap.FourthOrderListObstruction.common_gt

#print axioms ProximityGap.FourthOrderListObstruction.tiered_gt

#print axioms ProximityGap.FourthOrderListObstruction.order_four_exceeds

#print axioms ProximityGap.FourthOrderListObstruction.jet_cap_forced
