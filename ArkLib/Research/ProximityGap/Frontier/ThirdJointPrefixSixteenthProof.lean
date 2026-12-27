/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank0
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank1
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank2
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank3
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank4
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank5
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank6
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank7
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank8
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank9
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank10
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank11
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank12
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank13
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank14
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank15
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank16
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank17
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank18
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank19
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank20
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank21
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank22
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthRank23

/-! # Assembled unconditional prefix rank at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthProof
open ThirdJointPrefixSat

theorem prefixRank : ThirdJointPrefixCount.rankPrefix 526 631 271 1599 = 409401473708 := by
  rw [rankPrefix_eq_rowBlock 526 631 271 1599 132 394 34848
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
  have h0 : rowBlock 526 631 271 132 394 34848 0 0 = 0 := rfl
  have h1 : rowBlock 526 631 271 132 394 34848 0 4 = 19416006411 :=
    advance_block (by decide : 0 ≤ 4) h0 ThirdJointPrefixSixteenthRank0.block
  have h2 : rowBlock 526 631 271 132 394 34848 0 7 = 33586760823 :=
    advance_block (by decide : 4 ≤ 7) h1 ThirdJointPrefixSixteenthRank1.block
  have h3 : rowBlock 526 631 271 132 394 34848 0 10 = 47426271036 :=
    advance_block (by decide : 7 ≤ 10) h2 ThirdJointPrefixSixteenthRank2.block
  have h4 : rowBlock 526 631 271 132 394 34848 0 13 = 60938230353 :=
    advance_block (by decide : 10 ≤ 13) h3 ThirdJointPrefixSixteenthRank3.block
  have h5 : rowBlock 526 631 271 132 394 34848 0 17 = 78451019994 :=
    advance_block (by decide : 13 ≤ 17) h4 ThirdJointPrefixSixteenthRank4.block
  have h6 : rowBlock 526 631 271 132 394 34848 0 20 = 91213008047 :=
    advance_block (by decide : 17 ≤ 20) h5 ThirdJointPrefixSixteenthRank5.block
  have h7 : rowBlock 526 631 271 132 394 34848 0 24 = 107739150838 :=
    advance_block (by decide : 20 ≤ 24) h6 ThirdJointPrefixSixteenthRank6.block
  have h8 : rowBlock 526 631 271 132 394 34848 0 27 = 119771109990 :=
    advance_block (by decide : 24 ≤ 27) h7 ThirdJointPrefixSixteenthRank7.block
  have h9 : rowBlock 526 631 271 132 394 34848 0 31 = 135337109541 :=
    advance_block (by decide : 27 ≤ 31) h8 ThirdJointPrefixSixteenthRank8.block
  have h10 : rowBlock 526 631 271 132 394 34848 0 36 = 154040702739 :=
    advance_block (by decide : 31 ≤ 36) h9 ThirdJointPrefixSixteenthRank9.block
  have h11 : rowBlock 526 631 271 132 394 34848 0 40 = 168410873994 :=
    advance_block (by decide : 36 ≤ 40) h10 ThirdJointPrefixSixteenthRank10.block
  have h12 : rowBlock 526 631 271 132 394 34848 0 44 = 182263415565 :=
    advance_block (by decide : 40 ≤ 44) h11 ThirdJointPrefixSixteenthRank11.block
  have h13 : rowBlock 526 631 271 132 394 34848 0 49 = 198864065778 :=
    advance_block (by decide : 44 ≤ 49) h12 ThirdJointPrefixSixteenthRank12.block
  have h14 : rowBlock 526 631 271 132 394 34848 0 54 = 214685735079 :=
    advance_block (by decide : 49 ≤ 54) h13 ThirdJointPrefixSixteenthRank13.block
  have h15 : rowBlock 526 631 271 132 394 34848 0 60 = 232667989877 :=
    advance_block (by decide : 54 ≤ 60) h14 ThirdJointPrefixSixteenthRank14.block
  have h16 : rowBlock 526 631 271 132 394 34848 0 66 = 249584997586 :=
    advance_block (by decide : 60 ≤ 66) h15 ThirdJointPrefixSixteenthRank15.block
  have h17 : rowBlock 526 631 271 132 394 34848 0 72 = 265469879214 :=
    advance_block (by decide : 66 ≤ 72) h16 ThirdJointPrefixSixteenthRank16.block
  have h18 : rowBlock 526 631 271 132 394 34848 0 79 = 282744781334 :=
    advance_block (by decide : 72 ≤ 79) h17 ThirdJointPrefixSixteenthRank17.block
  have h19 : rowBlock 526 631 271 132 394 34848 0 87 = 300902011558 :=
    advance_block (by decide : 79 ≤ 87) h18 ThirdJointPrefixSixteenthRank18.block
  have h20 : rowBlock 526 631 271 132 394 34848 0 96 = 319402714034 :=
    advance_block (by decide : 87 ≤ 96) h19 ThirdJointPrefixSixteenthRank19.block
  have h21 : rowBlock 526 631 271 132 394 34848 0 107 = 339380268090 :=
    advance_block (by decide : 96 ≤ 107) h20 ThirdJointPrefixSixteenthRank20.block
  have h22 : rowBlock 526 631 271 132 394 34848 0 120 = 359426694300 :=
    advance_block (by decide : 107 ≤ 120) h21 ThirdJointPrefixSixteenthRank21.block
  have h23 : rowBlock 526 631 271 132 394 34848 0 139 = 382091609906 :=
    advance_block (by decide : 120 ≤ 139) h22 ThirdJointPrefixSixteenthRank22.block
  have h24 : rowBlock 526 631 271 132 394 34848 0 211 = 409401473708 :=
    advance_block (by decide : 139 ≤ 211) h23 ThirdJointPrefixSixteenthRank23.block
  exact h24

#print axioms prefixRank
end ProximityGap.ThirdJointPrefixSixteenthProof
