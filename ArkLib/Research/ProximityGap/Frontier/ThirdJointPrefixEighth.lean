/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank0
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank1
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank2
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank3
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank4
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank5
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank6
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank7
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank8
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank9
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank10
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank11
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank12
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank13
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank14
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank15
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank16
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank17
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank18
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank19
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank20
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank21
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank22
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank23
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank24
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank25
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank26
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank27
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank28
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank29
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank30
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank31
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank32
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank33
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank34
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank35
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank36
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank37
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank38
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank39
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank40
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank41
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank42
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank43
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank44
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank45
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank46
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank47
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank48
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank49
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank50
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank51
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank52
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank53
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighthRank54

/-! # Assembled joint-prefix sum for ThirdJointRateEighth (rate 1/8)

Combines all 176 independently kernel-checked prefix rows into
`ThirdJointRateEighth.Counts.prefixRank`.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighth
open ThirdOrderAllWidthLists ThirdJointPrefixCount

private theorem append_block {a b x y : ℕ}
    (prior : sumTo (row 530 525 231 1220) a = x)
    (next : sumTo (fun i => row 530 525 231 1220 (a + i)) b = y) :
    sumTo (row 530 525 231 1220) (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

theorem prefixRank : rankPrefix 530 525 231 1220 = 262140585147 := by
  change sumTo (row 530 525 231 1220) 176 = _
  have h0 : sumTo (row 530 525 231 1220) 1 = 3713962119 := by
    simpa only [Nat.zero_add] using ThirdJointPrefixEighthRank0.blockSum
  have h1 : sumTo (row 530 525 231 1220) 2 = 7394752820 :=
    append_block (b := 1) (y := 3680790701) h0 ThirdJointPrefixEighthRank1.blockSum
  have h2 : sumTo (row 530 525 231 1220) 3 = 11042508574 :=
    append_block (b := 1) (y := 3647755754) h1 ThirdJointPrefixEighthRank2.blockSum
  have h3 : sumTo (row 530 525 231 1220) 4 = 14657365709 :=
    append_block (b := 1) (y := 3614857135) h2 ThirdJointPrefixEighthRank3.blockSum
  have h4 : sumTo (row 530 525 231 1220) 5 = 18239460408 :=
    append_block (b := 1) (y := 3582094699) h3 ThirdJointPrefixEighthRank4.blockSum
  have h5 : sumTo (row 530 525 231 1220) 6 = 21788928707 :=
    append_block (b := 1) (y := 3549468299) h4 ThirdJointPrefixEighthRank5.blockSum
  have h6 : sumTo (row 530 525 231 1220) 7 = 25305906493 :=
    append_block (b := 1) (y := 3516977786) h5 ThirdJointPrefixEighthRank6.blockSum
  have h7 : sumTo (row 530 525 231 1220) 8 = 28790529502 :=
    append_block (b := 1) (y := 3484623009) h6 ThirdJointPrefixEighthRank7.blockSum
  have h8 : sumTo (row 530 525 231 1220) 9 = 32242933317 :=
    append_block (b := 1) (y := 3452403815) h7 ThirdJointPrefixEighthRank8.blockSum
  have h9 : sumTo (row 530 525 231 1220) 10 = 35663253366 :=
    append_block (b := 1) (y := 3420320049) h8 ThirdJointPrefixEighthRank9.blockSum
  have h10 : sumTo (row 530 525 231 1220) 11 = 39051624920 :=
    append_block (b := 1) (y := 3388371554) h9 ThirdJointPrefixEighthRank10.blockSum
  have h11 : sumTo (row 530 525 231 1220) 12 = 42408183091 :=
    append_block (b := 1) (y := 3356558171) h10 ThirdJointPrefixEighthRank11.blockSum
  have h12 : sumTo (row 530 525 231 1220) 13 = 45733062830 :=
    append_block (b := 1) (y := 3324879739) h11 ThirdJointPrefixEighthRank12.blockSum
  have h13 : sumTo (row 530 525 231 1220) 14 = 49026398925 :=
    append_block (b := 1) (y := 3293336095) h12 ThirdJointPrefixEighthRank13.blockSum
  have h14 : sumTo (row 530 525 231 1220) 15 = 52288325999 :=
    append_block (b := 1) (y := 3261927074) h13 ThirdJointPrefixEighthRank14.blockSum
  have h15 : sumTo (row 530 525 231 1220) 16 = 55518979684 :=
    append_block (b := 1) (y := 3230653685) h14 ThirdJointPrefixEighthRank15.blockSum
  have h16 : sumTo (row 530 525 231 1220) 17 = 58718503090 :=
    append_block (b := 1) (y := 3199523406) h15 ThirdJointPrefixEighthRank16.blockSum
  have h17 : sumTo (row 530 525 231 1220) 18 = 61887041544 :=
    append_block (b := 1) (y := 3168538454) h16 ThirdJointPrefixEighthRank17.blockSum
  have h18 : sumTo (row 530 525 231 1220) 19 = 65024741460 :=
    append_block (b := 1) (y := 3137699916) h17 ThirdJointPrefixEighthRank18.blockSum
  have h19 : sumTo (row 530 525 231 1220) 20 = 68131750385 :=
    append_block (b := 1) (y := 3107008925) h18 ThirdJointPrefixEighthRank19.blockSum
  have h20 : sumTo (row 530 525 231 1220) 21 = 71208217045 :=
    append_block (b := 1) (y := 3076466660) h19 ThirdJointPrefixEighthRank20.blockSum
  have h21 : sumTo (row 530 525 231 1220) 22 = 74254291391 :=
    append_block (b := 1) (y := 3046074346) h20 ThirdJointPrefixEighthRank21.blockSum
  have h22 : sumTo (row 530 525 231 1220) 23 = 77270124645 :=
    append_block (b := 1) (y := 3015833254) h21 ThirdJointPrefixEighthRank22.blockSum
  have h23 : sumTo (row 530 525 231 1220) 24 = 80255869346 :=
    append_block (b := 1) (y := 2985744701) h22 ThirdJointPrefixEighthRank23.blockSum
  have h24 : sumTo (row 530 525 231 1220) 25 = 83211679396 :=
    append_block (b := 1) (y := 2955810050) h23 ThirdJointPrefixEighthRank24.blockSum
  have h25 : sumTo (row 530 525 231 1220) 26 = 86137710106 :=
    append_block (b := 1) (y := 2926030710) h24 ThirdJointPrefixEighthRank25.blockSum
  have h26 : sumTo (row 530 525 231 1220) 28 = 91901062071 :=
    append_block (b := 2) (y := 5763351965) h25 ThirdJointPrefixEighthRank26.blockSum
  have h27 : sumTo (row 530 525 231 1220) 30 = 97547197657 :=
    append_block (b := 2) (y := 5646135586) h26 ThirdJointPrefixEighthRank27.blockSum
  have h28 : sumTo (row 530 525 231 1220) 32 = 103077414768 :=
    append_block (b := 2) (y := 5530217111) h27 ThirdJointPrefixEighthRank28.blockSum
  have h29 : sumTo (row 530 525 231 1220) 34 = 108493038268 :=
    append_block (b := 2) (y := 5415623500) h28 ThirdJointPrefixEighthRank29.blockSum
  have h30 : sumTo (row 530 525 231 1220) 36 = 113795421453 :=
    append_block (b := 2) (y := 5302383185) h29 ThirdJointPrefixEighthRank30.blockSum
  have h31 : sumTo (row 530 525 231 1220) 38 = 118985947523 :=
    append_block (b := 2) (y := 5190526070) h30 ThirdJointPrefixEighthRank31.blockSum
  have h32 : sumTo (row 530 525 231 1220) 40 = 124066031054 :=
    append_block (b := 2) (y := 5080083531) h31 ThirdJointPrefixEighthRank32.blockSum
  have h33 : sumTo (row 530 525 231 1220) 42 = 129037119470 :=
    append_block (b := 2) (y := 4971088416) h32 ThirdJointPrefixEighthRank33.blockSum
  have h34 : sumTo (row 530 525 231 1220) 44 = 133900694515 :=
    append_block (b := 2) (y := 4863575045) h33 ThirdJointPrefixEighthRank34.blockSum
  have h35 : sumTo (row 530 525 231 1220) 46 = 138658250707 :=
    append_block (b := 2) (y := 4757556192) h34 ThirdJointPrefixEighthRank35.blockSum
  have h36 : sumTo (row 530 525 231 1220) 48 = 143311203675 :=
    append_block (b := 2) (y := 4652952968) h35 ThirdJointPrefixEighthRank36.blockSum
  have h37 : sumTo (row 530 525 231 1220) 50 = 147860858915 :=
    append_block (b := 2) (y := 4549655240) h36 ThirdJointPrefixEighthRank37.blockSum
  have h38 : sumTo (row 530 525 231 1220) 52 = 152308415875 :=
    append_block (b := 2) (y := 4447556960) h37 ThirdJointPrefixEighthRank38.blockSum
  have h39 : sumTo (row 530 525 231 1220) 54 = 156654972307 :=
    append_block (b := 2) (y := 4346556432) h38 ThirdJointPrefixEighthRank39.blockSum
  have h40 : sumTo (row 530 525 231 1220) 57 = 162987593811 :=
    append_block (b := 3) (y := 6332621504) h39 ThirdJointPrefixEighthRank40.blockSum
  have h41 : sumTo (row 530 525 231 1220) 60 = 169098181907 :=
    append_block (b := 3) (y := 6110588096) h40 ThirdJointPrefixEighthRank41.blockSum
  have h42 : sumTo (row 530 525 231 1220) 63 = 174989287528 :=
    append_block (b := 3) (y := 5891105621) h41 ThirdJointPrefixEighthRank42.blockSum
  have h43 : sumTo (row 530 525 231 1220) 66 = 180663137953 :=
    append_block (b := 3) (y := 5673850425) h42 ThirdJointPrefixEighthRank43.blockSum
  have h44 : sumTo (row 530 525 231 1220) 69 = 186122332485 :=
    append_block (b := 3) (y := 5459194532) h43 ThirdJointPrefixEighthRank44.blockSum
  have h45 : sumTo (row 530 525 231 1220) 73 = 193071848657 :=
    append_block (b := 4) (y := 6949516172) h44 ThirdJointPrefixEighthRank45.blockSum
  have h46 : sumTo (row 530 525 231 1220) 77 = 199649885707 :=
    append_block (b := 4) (y := 6578037050) h45 ThirdJointPrefixEighthRank46.blockSum
  have h47 : sumTo (row 530 525 231 1220) 81 = 205861338067 :=
    append_block (b := 4) (y := 6211452360) h46 ThirdJointPrefixEighthRank47.blockSum
  have h48 : sumTo (row 530 525 231 1220) 86 = 213116885061 :=
    append_block (b := 5) (y := 7255546994) h47 ThirdJointPrefixEighthRank48.blockSum
  have h49 : sumTo (row 530 525 231 1220) 91 = 219814581251 :=
    append_block (b := 5) (y := 6697696190) h48 ThirdJointPrefixEighthRank49.blockSum
  have h50 : sumTo (row 530 525 231 1220) 97 = 227126460895 :=
    append_block (b := 6) (y := 7311879644) h49 ThirdJointPrefixEighthRank50.blockSum
  have h51 : sumTo (row 530 525 231 1220) 104 = 234674581935 :=
    append_block (b := 7) (y := 7548121040) h50 ThirdJointPrefixEighthRank51.blockSum
  have h52 : sumTo (row 530 525 231 1220) 113 = 242863982923 :=
    append_block (b := 9) (y := 8189400988) h51 ThirdJointPrefixEighthRank52.blockSum
  have h53 : sumTo (row 530 525 231 1220) 127 = 252372908552 :=
    append_block (b := 14) (y := 9508925629) h52 ThirdJointPrefixEighthRank53.blockSum
  have h54 : sumTo (row 530 525 231 1220) 176 = 262140585147 :=
    append_block (b := 49) (y := 9767676595) h53 ThirdJointPrefixEighthRank54.blockSum
  exact h54

#print axioms prefixRank
end ProximityGap.ThirdJointPrefixEighth
