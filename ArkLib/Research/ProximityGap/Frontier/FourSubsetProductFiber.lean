/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PrescribedProductList

/-! # A prescribed four-subset fiber on the cyclic group of order thirty-two -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace ProximityGap.FourSubsetProductFiber
open Finset Polynomial

def supports : Finset (Finset (Fin 32)) :=
  (univ.powersetCard 4).filter fun S => (∑ i ∈ S, i.val) % 32 = 2

theorem supports_card : supports.card = 1128 := by decide

#print axioms supports_card
end ProximityGap.FourSubsetProductFiber
