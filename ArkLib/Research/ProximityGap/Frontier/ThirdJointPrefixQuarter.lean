/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank0
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank1
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank2
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank3
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank4
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank5
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank6
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank7
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank8
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank9
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank10
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank11
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank12
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank13
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank14
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank15
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank16
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank17
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank18
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank19
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank20
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank21
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank22
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank23
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank24
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank25
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank26
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank27
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank28
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank29
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank30
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarterRank31

/-! # Assembled joint-prefix sum for ThirdJointRateQuarter (rate 1/4)

Combines all 146 independently kernel-checked prefix rows into
`ThirdJointRateQuarter.Counts.prefixRank`.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarter
open ThirdOrderAllWidthLists ThirdJointPrefixCount

private theorem append_block {a b x y : ℕ}
    (prior : sumTo (row 541 437 194 943) a = x)
    (next : sumTo (fun i => row 541 437 194 943 (a + i)) b = y) :
    sumTo (row 541 437 194 943) (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

theorem prefixRank : rankPrefix 541 437 194 943 = 174736876947 := by
  change sumTo (row 541 437 194 943) 146 = _
  have h0 : sumTo (row 541 437 194 943) 1 = 2921592464 := by
    simpa only [Nat.zero_add] using ThirdJointPrefixQuarterRank0.blockSum
  have h1 : sumTo (row 541 437 194 943) 2 = 5813404535 :=
    append_block (b := 1) (y := 2891812071) h0 ThirdJointPrefixQuarterRank1.blockSum
  have h2 : sumTo (row 541 437 194 943) 3 = 8675618477 :=
    append_block (b := 1) (y := 2862213942) h1 ThirdJointPrefixQuarterRank2.blockSum
  have h3 : sumTo (row 541 437 194 943) 4 = 11508418687 :=
    append_block (b := 1) (y := 2832800210) h2 ThirdJointPrefixQuarterRank3.blockSum
  have h4 : sumTo (row 541 437 194 943) 6 = 17086526404 :=
    append_block (b := 2) (y := 5578107717) h3 ThirdJointPrefixQuarterRank4.blockSum
  have h5 : sumTo (row 541 437 194 943) 8 = 22549247082 :=
    append_block (b := 2) (y := 5462720678) h4 ThirdJointPrefixQuarterRank5.blockSum
  have h6 : sumTo (row 541 437 194 943) 10 = 27898136909 :=
    append_block (b := 2) (y := 5348889827) h5 ThirdJointPrefixQuarterRank6.blockSum
  have h7 : sumTo (row 541 437 194 943) 12 = 33134790209 :=
    append_block (b := 2) (y := 5236653300) h6 ThirdJointPrefixQuarterRank7.blockSum
  have h8 : sumTo (row 541 437 194 943) 14 = 38260814050 :=
    append_block (b := 2) (y := 5126023841) h7 ThirdJointPrefixQuarterRank8.blockSum
  have h9 : sumTo (row 541 437 194 943) 16 = 43277734572 :=
    append_block (b := 2) (y := 5016920522) h8 ThirdJointPrefixQuarterRank9.blockSum
  have h10 : sumTo (row 541 437 194 943) 18 = 48186968171 :=
    append_block (b := 2) (y := 4909233599) h9 ThirdJointPrefixQuarterRank10.blockSum
  have h11 : sumTo (row 541 437 194 943) 20 = 52989825451 :=
    append_block (b := 2) (y := 4802857280) h10 ThirdJointPrefixQuarterRank11.blockSum
  have h12 : sumTo (row 541 437 194 943) 22 = 57687515449 :=
    append_block (b := 2) (y := 4697689998) h11 ThirdJointPrefixQuarterRank12.blockSum
  have h13 : sumTo (row 541 437 194 943) 24 = 62281149901 :=
    append_block (b := 2) (y := 4593634452) h12 ThirdJointPrefixQuarterRank13.blockSum
  have h14 : sumTo (row 541 437 194 943) 26 = 66771747583 :=
    append_block (b := 2) (y := 4490597682) h13 ThirdJointPrefixQuarterRank14.blockSum
  have h15 : sumTo (row 541 437 194 943) 28 = 71160238663 :=
    append_block (b := 2) (y := 4388491080) h14 ThirdJointPrefixQuarterRank15.blockSum
  have h16 : sumTo (row 541 437 194 943) 30 = 75447469053 :=
    append_block (b := 2) (y := 4287230390) h15 ThirdJointPrefixQuarterRank16.blockSum
  have h17 : sumTo (row 541 437 194 943) 33 = 81690105709 :=
    append_block (b := 3) (y := 6242636656) h16 ThirdJointPrefixQuarterRank17.blockSum
  have h18 : sumTo (row 541 437 194 943) 36 = 87708882755 :=
    append_block (b := 3) (y := 6018777046) h17 ThirdJointPrefixQuarterRank18.blockSum
  have h19 : sumTo (row 541 437 194 943) 39 = 93505721889 :=
    append_block (b := 3) (y := 5796839134) h18 ThirdJointPrefixQuarterRank19.blockSum
  have h20 : sumTo (row 541 437 194 943) 42 = 99082228423 :=
    append_block (b := 3) (y := 5576506534) h19 ThirdJointPrefixQuarterRank20.blockSum
  have h21 : sumTo (row 541 437 194 943) 45 = 104439724331 :=
    append_block (b := 3) (y := 5357495908) h20 ThirdJointPrefixQuarterRank21.blockSum
  have h22 : sumTo (row 541 437 194 943) 49 = 111244189381 :=
    append_block (b := 4) (y := 6804465050) h21 ThirdJointPrefixQuarterRank22.blockSum
  have h23 : sumTo (row 541 437 194 943) 53 = 117663409952 :=
    append_block (b := 4) (y := 6419220571) h22 ThirdJointPrefixQuarterRank23.blockSum
  have h24 : sumTo (row 541 437 194 943) 57 = 123701126061 :=
    append_block (b := 4) (y := 6037716109) h23 ThirdJointPrefixQuarterRank24.blockSum
  have h25 : sumTo (row 541 437 194 943) 62 = 130718144315 :=
    append_block (b := 5) (y := 7017018254) h24 ThirdJointPrefixQuarterRank25.blockSum
  have h26 : sumTo (row 541 437 194 943) 67 = 137153689915 :=
    append_block (b := 5) (y := 6435545600) h25 ThirdJointPrefixQuarterRank26.blockSum
  have h27 : sumTo (row 541 437 194 943) 73 = 144120927765 :=
    append_block (b := 6) (y := 6967237850) h26 ThirdJointPrefixQuarterRank27.blockSum
  have h28 : sumTo (row 541 437 194 943) 81 = 152156290325 :=
    append_block (b := 8) (y := 8035362560) h27 ThirdJointPrefixQuarterRank28.blockSum
  have h29 : sumTo (row 541 437 194 943) 91 = 160254285579 :=
    append_block (b := 10) (y := 8097995254) h28 ThirdJointPrefixQuarterRank29.blockSum
  have h30 : sumTo (row 541 437 194 943) 109 = 169800586260 :=
    append_block (b := 18) (y := 9546300681) h29 ThirdJointPrefixQuarterRank30.blockSum
  have h31 : sumTo (row 541 437 194 943) 146 = 174736876947 :=
    append_block (b := 37) (y := 4936290687) h30 ThirdJointPrefixQuarterRank31.blockSum
  exact h31

#print axioms prefixRank
end ProximityGap.ThirdJointPrefixQuarter
