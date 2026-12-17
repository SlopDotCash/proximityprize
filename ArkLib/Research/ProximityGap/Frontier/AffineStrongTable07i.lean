/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineMixedDirections07i

/-! # A verified mixed-core lower envelope for five-rich planes

The certificate retains all three/four-core flags and the true corrected
triple release. The finite table has no geometric assumptions hidden in code.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
namespace ProximityGap.AffineStrongCertificate07i
open ProximityGap.AffineMixedDirections07i

def n44 (w b : ℕ) := min (min (b*(b-1)) (4*b*((w-1)/3-1)))
  (if w=16 then 4*(4*b-w)+24 else if w=14 then 2*((57*b-12*w)/8) else b*(b-1))
def n34 (s a b w : ℕ) := min (min (a*b) (min (3*a*((s-1)/3)) (4*b*((s-1)/2))))
  (min (3*a+w*residual s 1) (min (6*a+w*residual s 2) (min (9*a+w*residual s 3)
    (min (12*a+w*residual s 4) (15*a+w*residual s 5)))))
def n33 (s a : ℕ) := min (a*(a-1)) (3*a*((s-1)/2-1))
def floorT (s a b : ℕ) := max ((s-1).choose 2)
  (max ((s-3)*a+2*(s-4)*b)
    (if s=5 ∨ (s-5).choose 2 < a+3*b then s.choose 3-a-4*b else 0))
def Valid (s a b w : ℕ) : Prop :=
  w ≤ 4*b ∧ 4*b ≤ w*((w-1)/3) ∧
  8*b ≤ n44 w b+2*w ∧ 16*b ≤ n44 w b+6*w ∧
  (s=5 → a+2*b ≤ 2) ∧ (s=12 → b=9 → a=0) ∧
  (w=13 → b ≤ 10) ∧ (w=14 → b ≤ 12) ∧ (w=16 → b ≤ 17) ∧ (s=13 → 3*a+8*b ≤ 96) ∧
  floorT s a b+a+4*b ≤ s.choose 3
instance (s a b w : ℕ) : Decidable (Valid s a b w) := inferInstanceAs (Decidable (_ ∧ _))
def Check (s a b w : ℕ) : Prop :=
  203*(10000000+11553970*(4*b-w)+2477845*n44 w b+1783600*n34 s a b w+295805*n33 s a) ≤
    1000000*(203*floorT s a b+7*a*(s-3)+29*b*(s-4))+
    2030*(61343*a*(s-3)+385715*b*(s-4))
instance (s a b w : ℕ) : Decidable (Check s a b w) := inferInstanceAs (Decidable (_ ≤ _))

private theorem table_5 :
    ∀ a : Fin (5*((5-1)/2)/3+1),
    ∀ b : Fin (((5).choose 2-3*a.val)/6+1), ∀ w : Fin (5+1),
    Valid 5 a.val b.val w.val → Check 5 a.val b.val w.val := by
  decide +kernel

private theorem table_6 :
    ∀ a : Fin (6*((6-1)/2)/3+1),
    ∀ b : Fin (((6).choose 2-3*a.val)/6+1), ∀ w : Fin (6+1),
    Valid 6 a.val b.val w.val → Check 6 a.val b.val w.val := by
  decide +kernel

private theorem table_7 :
    ∀ a : Fin (7*((7-1)/2)/3+1),
    ∀ b : Fin (((7).choose 2-3*a.val)/6+1), ∀ w : Fin (7+1),
    Valid 7 a.val b.val w.val → Check 7 a.val b.val w.val := by
  decide +kernel

private theorem table_8 :
    ∀ a : Fin (8*((8-1)/2)/3+1),
    ∀ b : Fin (((8).choose 2-3*a.val)/6+1), ∀ w : Fin (8+1),
    Valid 8 a.val b.val w.val → Check 8 a.val b.val w.val := by
  decide +kernel

private theorem table_9 :
    ∀ a : Fin (9*((9-1)/2)/3+1),
    ∀ b : Fin (((9).choose 2-3*a.val)/6+1), ∀ w : Fin (9+1),
    Valid 9 a.val b.val w.val → Check 9 a.val b.val w.val := by
  decide +kernel

private theorem table_10 :
    ∀ a : Fin (10*((10-1)/2)/3+1),
    ∀ b : Fin (((10).choose 2-3*a.val)/6+1), ∀ w : Fin (10+1),
    Valid 10 a.val b.val w.val → Check 10 a.val b.val w.val := by
  decide +kernel

private theorem table_11 :
    ∀ a : Fin (11*((11-1)/2)/3+1),
    ∀ b : Fin (((11).choose 2-3*a.val)/6+1), ∀ w : Fin (11+1),
    Valid 11 a.val b.val w.val → Check 11 a.val b.val w.val := by
  decide +kernel

private theorem table_12 :
    ∀ a : Fin (12*((12-1)/2)/3+1),
    ∀ b : Fin (((12).choose 2-3*a.val)/6+1), ∀ w : Fin (12+1),
    Valid 12 a.val b.val w.val → Check 12 a.val b.val w.val := by
  decide +kernel

private theorem table_13 :
    ∀ a : Fin (13*((13-1)/2)/3+1),
    ∀ b : Fin (((13).choose 2-3*a.val)/6+1), ∀ w : Fin (13+1),
    Valid 13 a.val b.val w.val → Check 13 a.val b.val w.val := by
  decide +kernel

private theorem table_14 :
    ∀ a : Fin (14*((14-1)/2)/3+1),
    ∀ b : Fin (((14).choose 2-3*a.val)/6+1), ∀ w : Fin (14+1),
    Valid 14 a.val b.val w.val → Check 14 a.val b.val w.val := by
  decide +kernel

private theorem table_15 :
    ∀ a : Fin (15*((15-1)/2)/3+1),
    ∀ b : Fin (((15).choose 2-3*a.val)/6+1), ∀ w : Fin (15+1),
    Valid 15 a.val b.val w.val → Check 15 a.val b.val w.val := by
  decide +kernel

private theorem table_16 :
    ∀ a : Fin (16*((16-1)/2)/3+1),
    ∀ b : Fin (((16).choose 2-3*a.val)/6+1), ∀ w : Fin (16+1),
    Valid 16 a.val b.val w.val → Check 16 a.val b.val w.val := by
  decide +kernel

private theorem table_17 :
    ∀ a : Fin (17*((17-1)/2)/3+1),
    ∀ b : Fin (((17).choose 2-3*a.val)/6+1), ∀ w : Fin (17+1),
    Valid 17 a.val b.val w.val → Check 17 a.val b.val w.val := by
  decide +kernel

private theorem table_18 :
    ∀ a : Fin (18*((18-1)/2)/3+1),
    ∀ b : Fin (((18).choose 2-3*a.val)/6+1), ∀ w : Fin (18+1),
    Valid 18 a.val b.val w.val → Check 18 a.val b.val w.val := by
  decide +kernel

private theorem table_19 :
    ∀ a : Fin (19*((19-1)/2)/3+1),
    ∀ b : Fin (((19).choose 2-3*a.val)/6+1), ∀ w : Fin (19+1),
    Valid 19 a.val b.val w.val → Check 19 a.val b.val w.val := by
  decide +kernel

theorem table : ∀ z : Fin 15,
    ∀ a : Fin ((z.val+5)*((z.val+4)/2)/3+1),
    ∀ b : Fin (((z.val+5).choose 2-3*a.val)/6+1),
    ∀ w : Fin (z.val+6),
    Valid (z.val+5) a.val b.val w.val → Check (z.val+5) a.val b.val w.val := by
  intro z
  fin_cases z
  · exact table_5
  · exact table_6
  · exact table_7
  · exact table_8
  · exact table_9
  · exact table_10
  · exact table_11
  · exact table_12
  · exact table_13
  · exact table_14
  · exact table_15
  · exact table_16
  · exact table_17
  · exact table_18
  · exact table_19

/-- Large planes use the mixed point capacity, avoiding an extensive profile table. -/
def LargePoint (s r j : ℕ) : Prop :=
  1218*(11553970*(j-1)+2477845*j*(j-1)+1783600*r*j+295805*r*(r-1)) ≤
    628452580*(s-3)*r+1766102175*(s-4)*j
instance (s r j : ℕ) : Decidable (LargePoint s r j) := inferInstanceAs (Decidable (_ ≤ _))
theorem large_table : ∀ s : Fin 13, ∀ r : Fin 16, ∀ j : Fin 11,
    2*r.val+3*j.val ≤ s.val+19 → LargePoint (s.val+20) r.val j.val := by decide +kernel

#print axioms table
#print axioms large_table
end ProximityGap.AffineStrongCertificate07i
