/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdGradedSlots

/-! # Production-length graded third-order interpolation

At the half-rate agreement count 729192939, the actual received-curve
certificate exists on every injective grid and every received line, over
any field. This is an interpolation theorem, not MCA safety. The generic
order-three geometric charge exceeds the sponsor budget.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdGradedProduction
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open ThirdOrderOriginBlocks ThirdOrderAllWidthLists ThirdOrderTieredLists
open ThirdTriangularGrade ThirdGradedSlots
abbrev n : ℕ := 1073741824
abbrev k : ℕ := 536870912
abbrev A : ℕ := 729192939
abbrev m : ℕ := 108
abbrev W : ℕ := 62
abbrev v : ℕ := 146
abbrev H : ℕ := 6315

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
-- The kernel evaluates the full production sum over the selected jet exponents.
/-- The complete scalar row count, checked by kernel reduction. -/
theorem rows : ThirdGradedCertificate.rowSlots m W v H = 172960078584 := by
  rw [ThirdGradedCertificate.rowSlots, ← sumTo_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
-- The kernel evaluates the full production sum over the selected jet exponents.
/-- The source count includes the scalar-height discount on every monomial. -/
theorem columns : source (k-1) (m*A) W v H = 185714479457171051277 := by
  have he : source (k-1) (m*A) W v H =
      sumTo (fun t => fastBelow3 t (W+1) * (m*A-(k-1)*t) * (H+1-t)) (v+1) := by
    rw [source, sumTo_eq]
    apply sum_congr rfl
    intro t ht
    rw [countBelow3_eq_fast' t (by rw [mem_range] at ht; dsimp [v] at ht; omega)
      (W+1) (by decide)]
  rw [he]
  decide +kernel

/-- Strict scalar surplus at n=2^30, before any geometric recovery estimate. -/
theorem surplus : n * ThirdGradedCertificate.rowSlots m W v H + 9199203554061 =
    source (k-1) (m*A) W v H := by
  rw [rows,columns]
  decide

/-- The production interpolation certificate exists without a field-size,
characteristic, smoothness or matrix-rank hypothesis. All extension-field
specializations and degree-bounded message identities are part of its type. -/
theorem certificate {F : Type} [Field F] (dom : Fin n ↪ F) (w : Fin n → F[X])
    (hw : ∀ i, (w i).natDegree ≤ 1) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 v 3 H dom w,
      (∀ u ∈ cert.Q.support, fullDerivativeJetWeight u ≤ W) ∧
      ∀ u, cert.Q.coeff u ∈ Polynomial.degreeLT F (H+1-totalJetDegree u) := by
  exact ThirdGradedSlots.certificate (m := m) (by decide : 0 < k-1) (by decide)
    dom w hw (by decide) (by have := surplus; omega)
#print axioms rows
#print axioms columns
#print axioms surplus
#print axioms certificate
end ProximityGap.ThirdGradedProduction
