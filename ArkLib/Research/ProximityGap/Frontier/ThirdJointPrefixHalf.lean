/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank0
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank1
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank2
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank3
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank4
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank5
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank6
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank7
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank8
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank9
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank10
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank11
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank12
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank13
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank14
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalfRank15

/-! # Assembled joint-prefix sum for ThirdJointRateHalf (rate 1/2)

Combines all 118 independently kernel-checked prefix rows into
`ThirdJointRateHalf.Counts.prefixRank`.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalf
open ThirdOrderAllWidthLists ThirdJointPrefixCount

private theorem append_block {a b x y : ℕ}
    (prior : sumTo (row 598 353 152 775) a = x)
    (next : sumTo (fun i => row 598 353 152 775 (a + i)) b = y) :
    sumTo (row 598 353 152 775) (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

theorem prefixRank : rankPrefix 598 353 152 775 = 131684739521 := by
  change sumTo (row 598 353 152 775) 118 = _
  have h0 : sumTo (row 598 353 152 775) 2 = 5436032005 := by
    simpa only [Nat.zero_add] using ThirdJointPrefixHalfRank0.blockSum
  have h1 : sumTo (row 598 353 152 775) 5 = 13358341137 :=
    append_block (b := 3) (y := 7922309132) h0 ThirdJointPrefixHalfRank1.blockSum
  have h2 : sumTo (row 598 353 152 775) 8 = 21003979728 :=
    append_block (b := 3) (y := 7645638591) h1 ThirdJointPrefixHalfRank2.blockSum
  have h3 : sumTo (row 598 353 152 775) 11 = 28374357270 :=
    append_block (b := 3) (y := 7370377542) h2 ThirdJointPrefixHalfRank3.blockSum
  have h4 : sumTo (row 598 353 152 775) 14 = 35470712905 :=
    append_block (b := 3) (y := 7096355635) h3 ThirdJointPrefixHalfRank4.blockSum
  have h5 : sumTo (row 598 353 152 775) 17 = 42294147542 :=
    append_block (b := 3) (y := 6823434637) h4 ThirdJointPrefixHalfRank5.blockSum
  have h6 : sumTo (row 598 353 152 775) 21 = 50969224735 :=
    append_block (b := 4) (y := 8675077193) h5 ThirdJointPrefixHalfRank6.blockSum
  have h7 : sumTo (row 598 353 152 775) 25 = 59163037221 :=
    append_block (b := 4) (y := 8193812486) h6 ThirdJointPrefixHalfRank7.blockSum
  have h8 : sumTo (row 598 353 152 775) 29 = 66877654647 :=
    append_block (b := 4) (y := 7714617426) h7 ThirdJointPrefixHalfRank8.blockSum
  have h9 : sumTo (row 598 353 152 775) 34 = 75850281849 :=
    append_block (b := 5) (y := 8972627202) h8 ThirdJointPrefixHalfRank9.blockSum
  have h10 : sumTo (row 598 353 152 775) 39 = 84081999926 :=
    append_block (b := 5) (y := 8231718077) h9 ThirdJointPrefixHalfRank10.blockSum
  have h11 : sumTo (row 598 353 152 775) 45 = 92989693919 :=
    append_block (b := 6) (y := 8907693993) h10 ThirdJointPrefixHalfRank11.blockSum
  have h12 : sumTo (row 598 353 152 775) 53 = 103240226371 :=
    append_block (b := 8) (y := 10250532452) h11 ThirdJointPrefixHalfRank12.blockSum
  have h13 : sumTo (row 598 353 152 775) 63 = 113521950317 :=
    append_block (b := 10) (y := 10281723946) h12 ThirdJointPrefixHalfRank13.blockSum
  have h14 : sumTo (row 598 353 152 775) 81 = 125546178809 :=
    append_block (b := 18) (y := 12024228492) h13 ThirdJointPrefixHalfRank14.blockSum
  have h15 : sumTo (row 598 353 152 775) 118 = 131684739521 :=
    append_block (b := 37) (y := 6138560712) h14 ThirdJointPrefixHalfRank15.blockSum
  exact h15

#print axioms prefixRank
end ProximityGap.ThirdJointPrefixHalf
