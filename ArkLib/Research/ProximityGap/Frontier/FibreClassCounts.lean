/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FibreClassSeparation
import ArkLib.Research.ProximityGap.Frontier.FibrePackingIntegral
import ArkLib.Research.ProximityGap.Frontier.FibreEdgeBound

/-! # Counting different classes at one fixed shift

The root bound controls the intersections of agreement sets for distinct
classes. A second incidence count then limits how many classes can each
contain a specified number of candidates.
-/
set_option autoImplicit false
open Polynomial Finset
namespace ProximityGap.WeightedFibreJohnson

/-- An integer certificate excludes t classes of L candidates each. -/
def Excludes (n a L t : ℕ) : Prop :=
  ∃ b q d c e : ℕ, Charge d c ∧ Charge (2*d) (2*c+e) ∧
    (L*(L-1)+4*c)*n + 2*e*(b-1) < 4*d*L*a ∧
    n*(2*q*(q+1)+t*(t-1)) < 4*q*t*b

variable {K Y M I : Type*} [Field K] [DecidableEq K] [Fintype K]
    [Fintype Y] [Fintype M] [Fintype I]

theorem Excludes.bound {n a L t k : ℕ} (cert : Excludes n a L t)
    (U : K → K) (F : I → K[X]) (D : Y × M ↪ K)
    (r : ℕ) (σ : Equiv.Perm M) {τ : K}
    (shift : ∀ y x, D (y, σ x) = τ * D (y, x)) (nz : ∀ i, D i ≠ 0)
    (size : Fintype.card Y * Fintype.card M = n) (rate : 2*k ≤ n)
    (deg : ∀ i, (F i).natDegree < k)
    (diff : ∀ i j, i ≠ j → (F i-F j).comp (C τ * X) ≠ C (τ^r)*(F i-F j))
    (many : ∀ i, Large (translated U (F i) D r) a L) :
    Fintype.card I < t := by
  classical
  obtain ⟨b,q,d,c,u,h1,h2,hb,hq⟩ := cert
  by_contra! bad
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card I by simpa using bad)
  let V := fun i => translated U (F (e i)) D r
  let S := fun i => univ.filter fun z : Y × M => V i z.1 z.2 = V i z.1 (σ z.2)
  have score (i : Fin t) : b ≤ (S i).card := by
    have eq : (S i).card = «matches» (V i) σ := by
      simp only [S, «matches», card_filter, Fintype.sum_prod_type]
    rw [eq]
    by_contra! small
    have h := (many (e i)).edge σ h1 h2
    rw [size] at h
    apply hb.not_ge
    exact h.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left (2*u) (show «matches» (V i) σ ≤ b-1 by omega)) _)
  have sep (i j : Fin t) (hne : i ≠ j) :
      2*(S i ∩ S j).card ≤ Fintype.card (Y × M) := by
    have eq : (S i ∩ S j).card = simultaneous U (F (e i)) (F (e j)) D r σ := by
      have inter : S i ∩ S j = (univ.filter fun z : Y × M =>
          V i z.1 z.2 = V i z.1 (σ z.2) ∧ V j z.1 z.2 = V j z.1 (σ z.2)) := by
        ext z
        simp [S]
      rw [inter]
      simp only [simultaneous, V, card_filter, Fintype.sum_prod_type]
    rw [eq, Fintype.card_prod, size]
    exact (Nat.mul_le_mul_left 2 (simultaneous_lt U (F (e i)) (F (e j)) D r σ
      shift nz (deg _) (deg _) (diff _ _ (e.injective.ne hne))).le).trans rate
  have no := packMatchesIntegral S score sep q
  rw [Fintype.card_fin, Fintype.card_prod, size] at no
  exact hq.not_ge no

/-- At the 68-case agreement threshold, classes of size at least
10, 11, 13 and 15 number at most 15, 5, 4 and 1 respectively. -/
theorem atMark {a : ℕ} (ha : 722350000 ≤ a) :
    Excludes (2^30) a 10 16 ∧ Excludes (2^30) a 11 6 ∧
    Excludes (2^30) a 13 5 ∧ Excludes (2^30) a 15 2 := by
  have up (d L : ℕ) := Nat.mul_le_mul_left (4*d*L) ha
  exact ⟨⟨768786648,11,7,16,24,oddCharge 3,evenCharge 7,
      lt_of_lt_of_le (by decide) (up 7 10),by decide⟩,
    ⟨785253960,4,8,20,32,evenCharge 4,evenCharge 8,
      lt_of_lt_of_le (by decide) (up 8 11),by decide⟩,
    ⟨792692566,3,10,30,50,evenCharge 5,evenCharge 10,
      lt_of_lt_of_le (by decide) (up 10 13),by decide⟩,
    ⟨805386620,1,11,36,60,oddCharge 5,evenCharge 11,
      lt_of_lt_of_le (by decide) (up 11 15),by decide⟩⟩

/-- The uniqueness test for 15 candidates has a little slack. -/
theorem unique15 {a : ℕ} (ha : 722335409 ≤ a) : Excludes (2^30) a 15 2 := by
  exact ⟨805306369,1,11,36,60,oddCharge 5,evenCharge 11,
    lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left (4*11*15) ha), by decide⟩

/-- At the joint caps threshold, the corresponding class sizes
10, 11, 13 and 16 occur at most 17, 5, 4 and 1 times respectively. -/
theorem atJointCaps {a : ℕ} (ha : 722292558 ≤ a) :
    Excludes (2^30) a 10 18 ∧ Excludes (2^30) a 11 6 ∧
    Excludes (2^30) a 13 5 ∧ Excludes (2^30) a 16 2 := by
  have up (d L : ℕ) := Nat.mul_le_mul_left (4*d*L) ha
  exact ⟨⟨768451570,12,7,16,24,oddCharge 3,evenCharge 7,
      lt_of_lt_of_le (by decide) (up 7 10),by decide⟩,
    ⟨784938029,4,8,20,32,evenCharge 4,evenCharge 8,
      lt_of_lt_of_le (by decide) (up 8 11),by decide⟩,
    ⟨792393868,3,10,30,50,evenCharge 5,evenCharge 10,
      lt_of_lt_of_le (by decide) (up 10 13),by decide⟩,
    ⟨809958475,1,12,42,72,evenCharge 6,evenCharge 12,
      lt_of_lt_of_le (by decide) (up 12 16),by decide⟩⟩

/-- At the coupled boundary threshold, the corresponding class sizes
10, 11, 13 and 16 occur at most 17, 5, 4 and 1 times respectively. -/
theorem atBoundary {a : ℕ} (ha : 722283000 ≤ a) :
    Excludes (2^30) a 10 18 ∧ Excludes (2^30) a 11 6 ∧
    Excludes (2^30) a 13 5 ∧ Excludes (2^30) a 16 2 := by
  have up (d L : ℕ) := Nat.mul_le_mul_left (4*d*L) ha
  exact ⟨⟨768395815,12,7,16,24,oddCharge 3,evenCharge 7,
      lt_of_lt_of_le (by decide) (up 7 10),by decide⟩,
    ⟨784885460,4,8,20,32,evenCharge 4,evenCharge 8,
      lt_of_lt_of_le (by decide) (up 8 11),by decide⟩,
    ⟨792344166,3,10,30,50,evenCharge 5,evenCharge 10,
      lt_of_lt_of_le (by decide) (up 10 13),by decide⟩,
    ⟨809907499,1,12,42,72,evenCharge 6,evenCharge 12,
      lt_of_lt_of_le (by decide) (up 12 16),by decide⟩⟩

#print axioms atBoundary
#print axioms atJointCaps
#print axioms Excludes.bound
#print axioms atMark
#print axioms unique15
end ProximityGap.WeightedFibreJohnson
