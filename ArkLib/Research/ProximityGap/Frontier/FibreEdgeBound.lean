/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FibreEdgeSum
import ArkLib.Research.ProximityGap.Frontier.LargeFibreClass

/-! # An integral lower bound on shift agreements -/

set_option autoImplicit false
open Finset
namespace ProximityGap.WeightedFibreJohnson

/-- A line valid for every integral vote count. -/
def Charge (d c : ℕ) : Prop := ∀ t : ℕ, d*t+t ≤ t^2+c

theorem evenCharge (q : ℕ) : Charge (2*q) (q*(q+1)) := by
  intro t
  rcases le_or_gt t q with h | h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (u*u), Nat.zero_le u]
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ t from h)
    nlinarith [Nat.zero_le (u*u), Nat.zero_le u]

theorem oddCharge (q : ℕ) : Charge (2*q+1) ((q+1)^2) := by
  intro t
  have h := Nat.add_le_add (evenCharge q t) (evenCharge (q+1) t)
  linarith only [h]

variable {Y M K : Type*} [Fintype Y] [Fintype M] [Fintype K] [DecidableEq K]

theorem Large.edge {V : Y → M → K} {a L d c e : ℕ}
    (hv : Large V a L) (σ : Equiv.Perm M) (h1 : Charge d c) (h2 : Charge (2*d) (2*c+e)) :
    4*d*L*a ≤ (L*(L-1)+4*c)*(Fintype.card Y * Fintype.card M) +
      2*e*«matches» V σ := by
  obtain ⟨G,h,step,score,sep⟩ := hv
  have hit : L*a ≤ ∑ i, ∑ y, weight V y (G i y) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => score i)
  have mass := voteEnergy_le G sep
  rw [Fintype.card_fin] at mass
  have hsum := edgeSum V σ G d c e h1 h2
  have hcap := Nat.mul_le_mul_left (Fintype.card M) mass
  have hrow := Nat.mul_le_mul_left (L*(L-1)*Fintype.card M) step
  linarith only [hsum, hcap, hrow, Nat.mul_le_mul_left (2*d) hit]

#print axioms Large.edge
end ProximityGap.WeightedFibreJohnson
