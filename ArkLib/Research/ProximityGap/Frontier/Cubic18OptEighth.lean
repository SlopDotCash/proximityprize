/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.Cubic18Multi
import ArkLib.Research.ProximityGap.Frontier.Cubic18Index
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicChain
import ArkLib.Research.ProximityGap.Frontier.McaPoleProduction

/-! # Multi-candidate cubic-parent MCA certificate at rate 1/8 -/
set_option autoImplicit false
set_option Elab.async false
namespace ProximityGap.Cubic18Opt.Eighth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open ProximityGap.Cubic18 ProximityGap.Cubic18Multi
open S16L27PinnedMca (price)
open S16L30Region (pcostOne)
open SecondOrderPrimeFieldCuts (balanced)

abbrev length30 : ℕ := 1073741824
def A : ℕ := 328797688
def H : ℕ := 14354
def Rc : ℕ := 438309616
def cap (_ : ℕ) : ℕ := 320
def shape (_t b : ℕ) : ℕ := 100 - 2 * b

theorem nested (b : ℕ) : Antitone (fun t => shape t b) :=
  fun _ _ _ => le_rfl

theorem shape_bound (t b : ℕ) (hb : b ≤ 45) : shape t b + 2 * b ≤ 100 := by
  unfold shape
  omega

theorem triangle_shape : ∀ t < 321, ∀ b, shape t b = 100 - 2 * b :=
  fun _ _ _ => rfl

def extra (t z : ℕ) : List (ℕ × ℕ × ℕ) :=
  match t with
  | 49 => if z = 92 then [(1, 3, 0)] else []
  | 50 => if z = 91 then [(1, 3, 0)] else []
  | 51 => if z = 90 then [(1, 3, 0)] else []
  | 52 =>
    match z with
    | 88 => [(4, 5, 0)]
    | 89 => [(1, 3, 0)]
    | _ => []
  | 53 =>
    match z with
    | 87 => [(4, 5, 0)]
    | 88 => [(1, 3, 0)]
    | _ => []
  | 54 =>
    match z with
    | 86 => [(4, 5, 0)]
    | 87 => [(1, 3, 0)]
    | _ => []
  | 55 =>
    match z with
    | 84 => [(7, 7, 0)]
    | 85 => [(4, 5, 0)]
    | 86 => [(1, 3, 0)]
    | _ => []
  | 56 =>
    match z with
    | 83 => [(7, 7, 0)]
    | 84 => [(4, 5, 0)]
    | 85 => [(1, 3, 0)]
    | _ => []
  | 57 =>
    match z with
    | 82 => [(7, 7, 0)]
    | 83 => [(4, 5, 0)]
    | 84 => [(1, 3, 0)]
    | _ => []
  | 58 =>
    match z with
    | 81 => [(7, 7, 1)]
    | 82 => [(4, 5, 0)]
    | 83 => [(1, 3, 0)]
    | _ => []
  | 59 =>
    match z with
    | 80 => [(7, 7, 2)]
    | 81 => [(4, 5, 0)]
    | 82 => [(1, 3, 0)]
    | _ => []
  | 60 =>
    match z with
    | 79 => [(7, 7, 3)]
    | 80 => [(4, 5, 0)]
    | 81 => [(1, 3, 0)]
    | _ => []
  | 61 =>
    match z with
    | 78 => [(7, 7, 4)]
    | 79 => [(4, 5, 1)]
    | 80 => [(1, 3, 0)]
    | _ => []
  | 62 =>
    match z with
    | 77 => [(7, 7, 5)]
    | 78 => [(4, 5, 2)]
    | 79 => [(1, 3, 0)]
    | _ => []
  | 63 =>
    match z with
    | 76 => [(7, 7, 6)]
    | 77 => [(4, 5, 3)]
    | 78 => [(1, 3, 0)]
    | _ => []
  | 64 =>
    match z with
    | 75 => [(7, 7, 7)]
    | 76 => [(4, 5, 4)]
    | 77 => [(1, 3, 1)]
    | _ => []
  | 65 =>
    match z with
    | 74 => [(7, 7, 8)]
    | 75 => [(4, 5, 5)]
    | 76 => [(1, 3, 2)]
    | _ => []
  | 66 =>
    match z with
    | 73 => [(7, 7, 9)]
    | 74 => [(4, 5, 6)]
    | 75 => [(1, 3, 3)]
    | _ => []
  | 67 =>
    match z with
    | 72 => [(7, 7, 10)]
    | 73 => [(4, 5, 7)]
    | 74 => [(1, 3, 4)]
    | _ => []
  | 68 =>
    match z with
    | 71 => [(7, 7, 11)]
    | 72 => [(4, 5, 8)]
    | 73 => [(1, 3, 5)]
    | _ => []
  | 69 =>
    match z with
    | 70 => [(7, 7, 12)]
    | 71 => [(4, 5, 9)]
    | 72 => [(1, 3, 6)]
    | _ => []
  | 70 =>
    match z with
    | 69 => [(7, 7, 13)]
    | 70 => [(4, 5, 10)]
    | 71 => [(1, 3, 7)]
    | _ => []
  | 71 =>
    match z with
    | 68 => [(7, 7, 14)]
    | 69 => [(4, 5, 11)]
    | 70 => [(1, 3, 8)]
    | _ => []
  | 72 =>
    match z with
    | 67 => [(7, 7, 15)]
    | 68 => [(4, 5, 12)]
    | 69 => [(1, 3, 9)]
    | _ => []
  | 73 =>
    match z with
    | 66 => [(7, 7, 16)]
    | 67 => [(4, 5, 13)]
    | 68 => [(1, 3, 10)]
    | _ => []
  | 74 =>
    match z with
    | 65 => [(7, 7, 17)]
    | 66 => [(4, 5, 14)]
    | 67 => [(1, 3, 11)]
    | _ => []
  | 75 =>
    match z with
    | 64 => [(7, 7, 18)]
    | 65 => [(4, 5, 15)]
    | 66 => [(1, 3, 12)]
    | _ => []
  | 76 =>
    match z with
    | 63 => [(7, 7, 19)]
    | 64 => [(4, 5, 16)]
    | 65 => [(1, 3, 13)]
    | _ => []
  | 77 =>
    match z with
    | 62 => [(7, 7, 20)]
    | 63 => [(4, 5, 17)]
    | 64 => [(1, 3, 14)]
    | _ => []
  | 78 =>
    match z with
    | 61 => [(7, 7, 21)]
    | 62 => [(4, 5, 18)]
    | 63 => [(1, 3, 15)]
    | _ => []
  | 79 =>
    match z with
    | 60 => [(7, 7, 22)]
    | 61 => [(4, 5, 19)]
    | 62 => [(1, 3, 16)]
    | _ => []
  | 80 =>
    match z with
    | 59 => [(7, 7, 23)]
    | 60 => [(4, 5, 20)]
    | 61 => [(1, 3, 17)]
    | _ => []
  | 81 =>
    match z with
    | 58 => [(7, 7, 24)]
    | 59 => [(4, 5, 21)]
    | 60 => [(1, 3, 18)]
    | _ => []
  | 82 =>
    match z with
    | 57 => [(7, 7, 25)]
    | 58 => [(4, 5, 22)]
    | 59 => [(1, 3, 19)]
    | _ => []
  | 83 =>
    match z with
    | 56 => [(7, 7, 26)]
    | 57 => [(4, 5, 23)]
    | 58 => [(1, 3, 20)]
    | _ => []
  | 84 =>
    match z with
    | 55 => [(7, 7, 27)]
    | 56 => [(4, 5, 24)]
    | 57 => [(1, 3, 21)]
    | _ => []
  | 85 =>
    match z with
    | 54 => [(7, 7, 28)]
    | 55 => [(4, 5, 25)]
    | 56 => [(1, 3, 22)]
    | _ => []
  | 86 =>
    match z with
    | 53 => [(7, 7, 29)]
    | 54 => [(4, 5, 26)]
    | 55 => [(1, 3, 23)]
    | _ => []
  | 87 =>
    match z with
    | 52 => [(7, 7, 30)]
    | 53 => [(4, 5, 27)]
    | 54 => [(1, 3, 24)]
    | _ => []
  | 88 =>
    match z with
    | 51 => [(7, 7, 31)]
    | 52 => [(4, 5, 28)]
    | 53 => [(1, 3, 25)]
    | _ => []
  | 89 =>
    match z with
    | 50 => [(7, 7, 32)]
    | 51 => [(4, 5, 29)]
    | 52 => [(1, 3, 26)]
    | _ => []
  | 90 =>
    match z with
    | 49 => [(7, 7, 33)]
    | 50 => [(4, 5, 30)]
    | 51 => [(1, 3, 27)]
    | _ => []
  | 91 =>
    match z with
    | 48 => [(7, 7, 34)]
    | 49 => [(4, 5, 31)]
    | 50 => [(1, 3, 28)]
    | _ => []
  | 92 =>
    match z with
    | 47 => [(7, 7, 35)]
    | 48 => [(4, 5, 32)]
    | 49 => [(1, 3, 29)]
    | _ => []
  | 93 =>
    match z with
    | 47 => [(4, 5, 33)]
    | 48 => [(1, 3, 30)]
    | _ => []
  | 94 =>
    match z with
    | 46 => [(4, 5, 34)]
    | 47 => [(1, 3, 31)]
    | _ => []
  | 95 => if z = 46 then [(1, 3, 32)] else []
  | 96 => if z = 45 then [(1, 3, 33)] else []
  | _ => []

def cut (t z : ℕ) := (0, top 131 100 45 321 t z)
def parents := parentMulti 131 100 45 321 shape extra
def grade (t : ℕ) :=
  balanced (fastMulti 131 100 45 321 shape extra t) 0 231 8 * (H + 1 - t)

private theorem balanced_cost (f : ℕ → ℕ) (n : ℕ) (h : n ≤ 2 ^ 8) :
    ∑ i ∈ range n, f i = balanced f 0 n 8 := by
  simp [SecondOrderPrimeFieldCuts.balanced_eq f 8 0 n h]

theorem rows_eq_sum :
    GradeDependentCertificate.rowSlots 131 100 45 shape 320 H cut parents =
      ∑ t ∈ range 321, grade t := by
  unfold GradeDependentCertificate.rowSlots grade
  refine sum_congr rfl fun t _ => congrArg (· * (H + 1 - t)) ?_
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ (by norm_num)]
  exact sum_congr rfl fun z _ => block_cost_multi 131 100 45 321 shape triangle_shape extra t z

theorem chunk_step {g : ℕ → ℕ} {a b c x y : ℕ} (hab : a + b = c) (hb : b ≤ 2 ^ 8)
    (hx : ∑ i ∈ range a, g i = x) (hy : balanced g a b 8 = y) :
    ∑ i ∈ range c, g i = x + y := by
  subst hab
  rw [sum_range_add, ← SecondOrderPrimeFieldCuts.balanced_eq g 8 a b hb, hx, hy]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : balanced grade 0 10 8 = 392210379 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : balanced grade 10 10 8 = 2186210004 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : balanced grade 20 10 8 = 5188659129 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : balanced grade 30 10 8 = 8967407754 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : balanced grade 40 10 8 = 13070489294 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : balanced grade 50 10 8 = 16604070950 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : balanced grade 60 10 8 = 18537351531 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : balanced grade 70 10 8 = 18684012187 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : balanced grade 80 10 8 = 17498513327 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : balanced grade 90 10 8 = 15454894164 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : balanced grade 100 10 8 = 12989901685 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : balanced grade 110 10 8 = 10626105685 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : balanced grade 120 10 8 = 8507535185 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : balanced grade 130 10 8 = 6633680185 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : balanced grade 140 10 8 = 5004030685 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : balanced grade 150 10 8 = 3618076685 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : balanced grade 160 10 8 = 2475308185 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : balanced grade 170 10 8 = 1574080952 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : balanced grade 180 10 8 = 906037378 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : balanced grade 190 10 8 = 455549559 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : balanced grade 200 10 8 = 186868574 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk21 : balanced grade 210 10 8 = 52904370 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk22 : balanced grade 220 10 8 = 6274989 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk23 : balanced grade 230 10 8 = 14125 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk24 : balanced grade 240 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk25 : balanced grade 250 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk26 : balanced grade 260 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk27 : balanced grade 270 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk28 : balanced grade 280 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk29 : balanced grade 290 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk30 : balanced grade 300 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk31 : balanced grade 310 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk32 : balanced grade 320 1 8 = 0 := by decide +kernel

theorem rows_total : ∑ t ∈ range 321, grade t = 169620186961 := by
  have h0 := chunk_step (a := 0) (c := 10) (x := 0) rfl (by norm_num) (by simp) chunk0
  have h1 := chunk_step (c := 20) rfl (by norm_num) h0 chunk1
  have h2 := chunk_step (c := 30) rfl (by norm_num) h1 chunk2
  have h3 := chunk_step (c := 40) rfl (by norm_num) h2 chunk3
  have h4 := chunk_step (c := 50) rfl (by norm_num) h3 chunk4
  have h5 := chunk_step (c := 60) rfl (by norm_num) h4 chunk5
  have h6 := chunk_step (c := 70) rfl (by norm_num) h5 chunk6
  have h7 := chunk_step (c := 80) rfl (by norm_num) h6 chunk7
  have h8 := chunk_step (c := 90) rfl (by norm_num) h7 chunk8
  have h9 := chunk_step (c := 100) rfl (by norm_num) h8 chunk9
  have h10 := chunk_step (c := 110) rfl (by norm_num) h9 chunk10
  have h11 := chunk_step (c := 120) rfl (by norm_num) h10 chunk11
  have h12 := chunk_step (c := 130) rfl (by norm_num) h11 chunk12
  have h13 := chunk_step (c := 140) rfl (by norm_num) h12 chunk13
  have h14 := chunk_step (c := 150) rfl (by norm_num) h13 chunk14
  have h15 := chunk_step (c := 160) rfl (by norm_num) h14 chunk15
  have h16 := chunk_step (c := 170) rfl (by norm_num) h15 chunk16
  have h17 := chunk_step (c := 180) rfl (by norm_num) h16 chunk17
  have h18 := chunk_step (c := 190) rfl (by norm_num) h17 chunk18
  have h19 := chunk_step (c := 200) rfl (by norm_num) h18 chunk19
  have h20 := chunk_step (c := 210) rfl (by norm_num) h19 chunk20
  have h21 := chunk_step (c := 220) rfl (by norm_num) h20 chunk21
  have h22 := chunk_step (c := 230) rfl (by norm_num) h21 chunk22
  have h23 := chunk_step (c := 240) rfl (by norm_num) h22 chunk23
  have h24 := chunk_step (c := 250) rfl (by norm_num) h23 chunk24
  have h25 := chunk_step (c := 260) rfl (by norm_num) h24 chunk25
  have h26 := chunk_step (c := 270) rfl (by norm_num) h25 chunk26
  have h27 := chunk_step (c := 280) rfl (by norm_num) h26 chunk27
  have h28 := chunk_step (c := 290) rfl (by norm_num) h27 chunk28
  have h29 := chunk_step (c := 300) rfl (by norm_num) h28 chunk29
  have h30 := chunk_step (c := 310) rfl (by norm_num) h29 chunk30
  have h31 := chunk_step (c := 320) rfl (by norm_num) h30 chunk31
  have h32 := chunk_step (c := 321) rfl (by norm_num) h31 chunk32
  rw [h32]

theorem slots9 :
    GradeDependentSlots.budget (134217728 - 1) (131 * A) 45 H shape cap =
      balanced (fun b => balanced (fun t =>
        let q := PositiveJetSlots.width (shape t) t b
        (q * (131 * A - (134217728 - 1) * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t))
          0 (cap b + 1) 9) 0 (45 + 1) 8 := by
  rw [GradeDependentSlots.budget, SecondOrderPrimeFieldCuts.balanced_eq _ 8 0 _ (by norm_num)]
  refine sum_congr rfl fun b _ => ?_
  rw [SecondOrderPrimeFieldCuts.balanced_eq _ 9 0 _ (by norm_num [cap])]
  simp only [Nat.zero_add]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_total :
    GradeDependentSlots.budget (134217728 - 1) (131 * A) 45 H shape cap =
      182128289632263610568 := by
  rw [slots9]
  decide +kernel

theorem counts :
    length30 * GradeDependentCertificate.rowSlots 131 100 45 shape 320 H cut parents <
      GradeDependentSlots.budget (134217728 - 1) (131 * A) 45 H shape cap := by
  rw [rows_eq_sum, rows_total, source_total]
  decide

theorem price_le : price length30 A 134217728 ≤ Rc := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, div_le_iff₀ hA]
  have h : 134217728 * length30 ≤ Rc * A := by decide
  exact_mod_cast h

theorem escape :
    (((length30 - 134217728) / max 1 (2 * H) + 2 : ℕ) : ℚ) ≤
      price length30 A 134217728 := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, le_div_iff₀ hA]
  have h : ((length30 - 134217728) / max 1 (2 * H) + 2) * A ≤ 134217728 * length30 := by
    decide
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem charge_eq : pcostOne Rc H 100 320 45 = 154090066142720921000464285094668303826 := by
  decide +kernel

theorem payment : pcostOne Rc H 100 320 45 ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  rw [charge_eq]
  decide

theorem region_ok : S16L30Region.RegionOK 320 100 := by decide

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget at rate 1/8. -/
theorem recover {F : Type} [Field F] (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (134217728 - 1) 320 < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (134217728 : ℕ) →
      A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) 134217728 z P := by
  have hcap : ∀ b ≤ 45, (134217728 - 1) * cap b ≤ 131 * A := fun _ _ =>
    show (134217728 - 1) * 320 ≤ 131 * A by decide
  obtain ⟨cert, he, hidx⟩ := certificate_with_index (D := 134217728 - 1) (k := 134217728) (H := H)
    (m := 131) (A := A) (W := 100) (ν := 320) (e := 45)
    shape cap cut parents (by decide) (by decide) shape_bound nested
    (fun _ _ _ => le_rfl) le_rfl hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide) counts
  obtain ⟨E, hE, hgood⟩ := S16L30Region.line_onecubic (k := 134217728) (A := A) (Rc := Rc)
    dom u w cert (by norm_num) (by decide) (by decide) hchar he hidx region_ok escape price_le
  exact ⟨E, hE.trans payment, hgood⟩

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error count at rate 1/8. -/
def safe : ℕ := 744944136

/-- Numerical gain over `Cubic18.Eighth.safe` (744940681). -/
theorem gain : safe = 744940681 + 3455 := by decide

variable {p : ℕ} [Fact p.Prime]

/-- Safety at rate 1/8 on all injective prime-field grids. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 2))
      ((gridPt (ι := Fin (2 ^ 30)) safe : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 2 = 134217728 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  have ha : A + safe = 2 ^ 30 := by decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (134217728 - 1) 320 < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by decide) hlo
  have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => recover D u w hchar)
  rw [epsMCA_eq_mcaError] at heps
  rw [hk]
  refine heps.trans ?_
  rw [ZMod.card, threshold_eq]
  exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
    (Nat.div_le_div_right hlo)

/-- The improved safe count holds at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 2) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) safe) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D

/-- Bounds on the first failure on each smooth grid in the sponsor band. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 2) = some e ∧
      safe + 1 ≤ e.val ∧ e.val ≤ 926941185 := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := CubicParentMca.production hlo hhi D 2
  exact ⟨e, he, mca_floor_of_safe D (a := safe) (by rw [Fintype.card_fin]; decide)
    (safety hlo D) he, hu⟩

#print axioms rows_eq_sum
#print axioms counts
#print axioms payment
#print axioms recover
#print axioms safety
#print axioms all_width
#print axioms production
#print axioms gain
end ProximityGap.Cubic18Opt.Eighth
