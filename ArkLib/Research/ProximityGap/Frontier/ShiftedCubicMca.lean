/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ShapedCubicMca
import ArkLib.Research.ProximityGap.Frontier.ShiftedHeightChain

/-! # Cubic MCA bounds with a decreasing coefficient degree

A monomial of jet degree t receives a coefficient of scalar degree at
most H - t. After z top-jet differentiations, every surviving term
came from t ≥ z. This gives the coefficient budget H - z at that stage.
The rank witnesses and supports are exactly those of ShapedCubicMca.
-/
set_option autoImplicit false
namespace ProximityGap.ShiftedCubicMca
open ShapedCubicMca (top shape cap parent cut topCut)
open private cap_antitone from ArkLib.Research.ProximityGap.Frontier.ShapedCubicMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.CubicParentMca
open StratifiedSecondOrderProduction SharpMixedChain
private abbrev length30 := 1073741824

/-- All constants in sponsor rate order. -/
def profile : Fin 4 → ColumnBudgetMca.Profile
  | 0 => ⟨739064229, 536870912, 45, 19, 61, 1080, 547008121, 75223, 81097483838556, 20883,
      68746237359920, 27232577755011046137975⟩
  | 1 => ⟨497041839, 268435456, 41, 25, 75, 1468, 281346203, 92004, 99428652053261, 66923,
      110869186121778, 16453621708831227577990⟩
  | 2 => ⟨334308381, 134217728, 40, 31, 98, 1938, 146215636, 109984, 119139901506036, 210703,
      175367866928043, 9719905860204171627001⟩
  | 3 => ⟨225561402, 67108864, 39, 39, 129, 2312, 77288845, 132034, 143447112529905, 627087,
      262241823979271, 5347762994482184504452⟩

private theorem cap_le (i : Fin 4) (b : ℕ) : cap i b ≤ (profile i).v :=
  (cap_antitone i (Nat.zero_le b)).trans (by fin_cases i <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the graded row count and the exact-location class-cap source count.
theorem counts (i : Fin 4) : let c := profile i
    length30 * CubicParentCertificate.rowSlots c.m c.W
      (top i) (shape i) c.v c.H (cut i) (parent i) <
      PositiveJetSlots.budget (c.k - 1) (c.m * c.A) (top i) c.H (shape i) (cap i) := by
  dsimp only
  unfold cut
  rw [CubicSupportBudget.rows_eq _ _ _ _ _ _ (topCut i) (parent i)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide),
    slots_eq (by fin_cases i <;> decide) (by
      intro b _
      have := cap_le i b
      have : (profile i).v + 1 ≤ 2 ^ 8 := by fin_cases i <;> decide
      omega)]
  fin_cases i <;> decide +kernel

/-- Rounded cubic coefficients, one for each surviving top-derivative stage. -/
def priceThree : Fin 4 → ℕ → ℕ
  | 0, z =>
    [20883, 20864, 20845, 20825, 20806, 20787, 20767, 20748
      ].getD z 0
  | 1, z =>
    [66923, 66877, 66832, 66786, 66741, 66695, 66649, 66604, 66558, 66513, 66467
      ].getD z 0
  | 2, z =>
    [210703, 210594, 210486, 210377, 210268, 210160, 210051, 209942, 209833, 209725, 209616,
      209507
      ].getD z 0
  | 3, z =>
    [627087, 626816, 626545, 626274, 626002, 625731, 625460, 625189, 624918, 624646, 624375,
      624104, 623833, 623561
      ].getD z 0
/-- Rounded quadratic coefficients at the same decreasing scalar heights. -/
def priceTwo : Fin 4 → ℕ → ℕ
  | 0, z =>
    [68746237359920, 68683951386280, 68621665412640, 68559379439001, 68497093465361,
      68434807491721, 68372521518081, 68310235544442
      ].getD z 0
  | 1, z =>
    [110869186121778, 110795762231087, 110722338340396, 110648914449705, 110575490559014,
      110502066668323, 110428642777632, 110355218886941, 110281794996250,
      110208371105559, 110134947214868
      ].getD z 0
  | 2, z =>
    [175367866928043, 175280312623033, 175192758318022, 175105204013012, 175017649708002,
      174930095402992, 174842541097981, 174754986792971, 174667432487961,
      174579878182951, 174492323877940, 174404769572930
      ].getD z 0
  | 3, z =>
    [262241823979271, 262132611804888, 262023399630505, 261914187456122, 261804975281739,
      261695763107356, 261586550932972, 261477338758589, 261368126584206,
      261258914409823, 261149702235440, 261040490061057, 260931277886674,
      260822065712291
      ].getD z 0

set_option maxRecDepth 10000 in
private theorem units (i : Fin 4) : let c := profile i
    (∀ z < top i, coeffThree length30 c.k c.L c.A (c.H - z) ≤ priceThree i z) ∧
    (∀ z < top i, coeffTwo length30 c.k c.L c.A (c.H - z) ≤ priceTwo i z) ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro z hz
    fin_cases i <;> norm_num [top] at hz <;> interval_cases z <;>
      norm_num [profile, priceThree, coeffThree, SharpMixedChain.factor,
        dimensionSensitiveIncidenceProduct, length30]
  · intro z hz
    fin_cases i <;> norm_num [top] at hz <;> interval_cases z <;>
      norm_num [profile, priceTwo, coeffTwo, SharpMixedChain.factor,
        dimensionSensitiveIncidenceProduct, length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [profile, stageUnit,
      dimensionSensitiveIncidenceProduct, length30]

/-- The fully paid exceptional-set cardinality caps. -/
def charge : Fin 4 → ℕ :=
  ![153987025892453957922230104079771066640, 154022623002575354976256014503147314186,
      154031330318233668760407853610130943603, 154040636810215222979370789584582677098]

set_option maxRecDepth 10000 in
theorem payment (i : Fin 4) : let c := profile i
    c.H + ShiftedHeightChain.cost c.k c.B c.v (top i) 0
      (cap i) (priceThree i) (priceTwo i) = charge i ∧
      charge i ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 2000000 in
-- Specialization of the chain estimate unfolds all three sets of production constants.
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars.
The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (i : Fin 4) (dom : Fin length30 ↪ F)
    (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max ((profile i).k - 1) (profile i).v < ringChar F) :
    let c := profile i
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < c.k →
      c.A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) c.k z P := by
  let c := profile i
  have hd : 0 < c.k - 1 := by fin_cases i <;> decide
  have hcap (b : ℕ) (_ : b ≤ top i) : (c.k - 1) * cap i b ≤ c.m * c.A :=
    (Nat.mul_le_mul_left _ (cap_le i b)).trans (by fin_cases i <;> decide)
  have hshape : ∀ b ≤ top i, shape i b + 2 * b ≤ c.W := by
    have hh : ∀ b : Fin (top i + 1), shape i b.val + 2 * b.val ≤ c.W := by
      fin_cases i <;> decide
    intro b hb
    exact hh ⟨b, by omega⟩
  obtain ⟨cert, he, hsupp, hheight⟩ :=
      CubicParentSlots.certificate_with_height (H := c.H)
    (m := c.m) (A := c.A) (W := c.W) (ν := c.v) (e := top i) (shape i) (cap i) (cut i) (parent i)
    (by fin_cases i <;> decide) (show c.k ≤ c.k - 1 + 1 by omega)
    hshape (cap_antitone i) (by fin_cases i <;> decide) hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by fin_cases i <;> decide) (counts i)
  apply ActualHeightAgreement.line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) hchar
  intro stages term chain
  have hsum := ShiftedHeightChain.chain_bound chain (by fin_cases i <;> decide : 0 < c.k)
    (units i).1 (units i).2.1 (units i).2.2
    (cap i) c.v (top i) 0 cert.jetTotalDegree_le he hsupp
    (show ShiftedJetHeight.Stays cert.Q c.H 0 from hheight) (le_refl _)
  apply (add_le_add le_rfl hsum).trans
  exact_mod_cast ((payment i).1.le.trans (payment i).2)
#print axioms payment
#print axioms counts
#print axioms recover
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error counts at tolerance 2^(-128). -/
def safe : Fin 4 → ℕ := ![334677595,576699985,739433443,848180422]

theorem gain (j : Fin 4) :
    safe j = ShapedCubicMca.safe j + ![3724,3850,3398,3132] j := by
  fin_cases j <;> decide

variable {p : ℕ} [Fact p.Prime]

/-- Safety on all injective prime-field grids, without the smoothness assumption. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let c := profile j
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have ha : c.A + safe j = 2 ^ 30 := by fin_cases j <;> decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (c.k - 1) c.v < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by fin_cases j <;> decide) hlo
  have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => recover j D u w hchar)
  rw [epsMCA_eq_mcaError] at heps
  rw [hk]
  refine heps.trans ?_
  rw [ZMod.card, threshold_eq]
  exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
    (Nat.div_le_div_right hlo)

/-- The improved closed safe counts hold at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) (safe j)) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D j

/-- Improved lower endpoints with the previously proved failure bounds. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ CubicParentMca.ceiling j := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := CubicParentMca.production hlo hhi D j
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (safety hlo D j) he, hu⟩

#print axioms gain
#print axioms safety
#print axioms all_width
#print axioms production
end ProximityGap.ShiftedCubicMca
