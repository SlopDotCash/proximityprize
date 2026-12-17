/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TelescopingQuotient

/-!
# Graded primary cost at sixteenth rate

Recompute the two ambient volumes, charge at the supplied maximizing residual pair,
and every budget comparison after clearing denominators. The geometric estimates,
rank and moment inputs, critical cut, proper-intersection bound and maximizing
pair require the external argument and enumeration in graded-primary.md.
-/

namespace ProximityGap.GradedPrimary

open TelescopingQuotient

/-- All charges are scaled by 288 times the fourth power of the agreement count. -/
def checkWithMargins (n A l v W L jets moment rank auxRank auxJets auxMoment auxWeight loss
    ceiling first contact slack auxDegree : Nat) : Bool :=
  let k := n / 16
  let D := k - 1
  let x := k * n
  let V := 2 * v / l
  let T := 2 * W / l
  let K2 := A ^ 2 + 2 * x * A + 4 * x ^ 2
  let K3 := K2 * A + 8 * x ^ 3
  let volume4 := W ^ 4 * (60 * v - 25 * W)
  let volume3 := T ^ 3 * (192 * V - 88 * T)
  let primary := volume4 * K2 * A ^ 2 + (volume3 + 2092712878435) * K3 * A
  let s := v / l - 15
  let t := W / l - 9
  let a := 2 * (s - 1)
  let f := 2 * t - 7
  let deletion := f ^ 2 * (12 * f * (s * 10600 + auxDegree * t) + (36 * a - 25 * f) * t * 10600)
  let total := primary + deletion * x ^ 3 * A + 9 * 317129 * x ^ 4
  let scale := 288 * A ^ 4
  decide (0 < contact ∧ 0 < slack ∧ n - A + 1 = first ∧
    6 ≤ k ∧ k < A ∧ A < n ∧ W ≤ v ∧ T ≤ V ∧
    V = 261 ∧ T = 113 ∧ l ^ 3 ≤ 108 * (l - 3) ^ 2 ∧ n < bls ∧
    D * v < L ∧ L * jets > D * moment + n * rank + L ∧
    2850 * A = L + (l - 1) * (A - D) + contact ∧
    8000 * A / D = auxDegree ∧ auxDegree ≤ 24758 ∧ auxWeight ≤ 10600 * auxJets ∧
    8000 * A * auxJets + auxWeight =
      D * auxMoment + n * auxRank + loss + slack ∧
    s = 115 ∧ t = 47 ∧ f ≤ a ∧
    (ceiling - 1) * scale < total ∧ total ≤ ceiling * scale ∧ ceiling < bls)

def check (n A l v W L jets moment rank auxRank auxJets auxMoment auxWeight loss
    ceiling : Nat) : Bool :=
  checkWithMargins n A l v W L jets moment rank auxRank auxJets auxMoment auxWeight loss
    ceiling 866089155 58799759 217376769846637506286 24754

theorem rate_16 :
    check (2 ^ 30) 207652670 66 8642 3734 582615962286
      2405946545370524 12224113927751286418 541467661842871322
      251401596398537735661 410302812695955647 5977241354865627280600
      3409198948120593045165 10537519835333380878655515415
      152366121390993977203088955364354510590 = true := by
  decide +kernel

#print axioms rate_16

end ProximityGap.GradedPrimary
