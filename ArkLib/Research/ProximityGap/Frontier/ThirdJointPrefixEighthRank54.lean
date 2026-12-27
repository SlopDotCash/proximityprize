/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 127..175 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank54
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_127_0 : block 530 525 231 1220 127 0 16 = 188878903 := by decide +kernel
private theorem b_127_1 : block 530 525 231 1220 127 16 32 = 154101690 := by decide +kernel
private theorem b_127_2 : block 530 525 231 1220 127 32 48 = 115448807 := by decide +kernel
private theorem b_127_3 : block 530 525 231 1220 127 48 64 = 67012071 := by decide +kernel
private theorem b_127_4 : block 530 525 231 1220 127 64 73 = 10954740 := by decide +kernel
private theorem row_127 : row 530 525 231 1220 127 = 536396211 := by
  rw [row_eq_block 530 525 231 1220 127]
  have h0 : block 530 525 231 1220 127 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 127 0 16 = 188878903 := advance (by decide) h0 b_127_0
  have h2 : block 530 525 231 1220 127 0 32 = 342980593 := advance (by decide) h1 b_127_1
  have h3 : block 530 525 231 1220 127 0 48 = 458429400 := advance (by decide) h2 b_127_2
  have h4 : block 530 525 231 1220 127 0 64 = 525441471 := advance (by decide) h3 b_127_3
  have h5 : block 530 525 231 1220 127 0 73 = 536396211 := advance (by decide) h4 b_127_4
  exact h5
private theorem b_128_0 : block 530 525 231 1220 128 0 16 = 186369891 := by decide +kernel
private theorem b_128_1 : block 530 525 231 1220 128 16 32 = 150941756 := by decide +kernel
private theorem b_128_2 : block 530 525 231 1220 128 32 48 = 111464621 := by decide +kernel
private theorem b_128_3 : block 530 525 231 1220 128 48 64 = 61755175 := by decide +kernel
private theorem b_128_4 : block 530 525 231 1220 128 64 71 = 7631593 := by decide +kernel
private theorem row_128 : row 530 525 231 1220 128 = 518163036 := by
  rw [row_eq_block 530 525 231 1220 128]
  have h0 : block 530 525 231 1220 128 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 128 0 16 = 186369891 := advance (by decide) h0 b_128_0
  have h2 : block 530 525 231 1220 128 0 32 = 337311647 := advance (by decide) h1 b_128_1
  have h3 : block 530 525 231 1220 128 0 48 = 448776268 := advance (by decide) h2 b_128_2
  have h4 : block 530 525 231 1220 128 0 64 = 510531443 := advance (by decide) h3 b_128_3
  have h5 : block 530 525 231 1220 128 0 71 = 518163036 := advance (by decide) h4 b_128_4
  exact h5
private theorem b_129_0 : block 530 525 231 1220 129 0 16 = 183792143 := by decide +kernel
private theorem b_129_1 : block 530 525 231 1220 129 16 32 = 147702846 := by decide +kernel
private theorem b_129_2 : block 530 525 231 1220 129 32 48 = 107368554 := by decide +kernel
private theorem b_129_3 : block 530 525 231 1220 129 48 64 = 56358375 := by decide +kernel
private theorem b_129_4 : block 530 525 231 1220 129 64 70 = 4942684 := by decide +kernel
private theorem row_129 : row 530 525 231 1220 129 = 500164602 := by
  rw [row_eq_block 530 525 231 1220 129]
  have h0 : block 530 525 231 1220 129 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 129 0 16 = 183792143 := advance (by decide) h0 b_129_0
  have h2 : block 530 525 231 1220 129 0 32 = 331494989 := advance (by decide) h1 b_129_1
  have h3 : block 530 525 231 1220 129 0 48 = 438863543 := advance (by decide) h2 b_129_2
  have h4 : block 530 525 231 1220 129 0 64 = 495221918 := advance (by decide) h3 b_129_3
  have h5 : block 530 525 231 1220 129 0 70 = 500164602 := advance (by decide) h4 b_129_4
  exact h5
private theorem b_130_0 : block 530 525 231 1220 130 0 16 = 181144315 := by decide +kernel
private theorem b_130_1 : block 530 525 231 1220 130 16 32 = 144383616 := by decide +kernel
private theorem b_130_2 : block 530 525 231 1220 130 32 48 = 103168355 := by decide +kernel
private theorem b_130_3 : block 530 525 231 1220 130 48 64 = 50834791 := by decide +kernel
private theorem b_130_4 : block 530 525 231 1220 130 64 68 = 2767009 := by decide +kernel
private theorem row_130 : row 530 525 231 1220 130 = 482298086 := by
  rw [row_eq_block 530 525 231 1220 130]
  have h0 : block 530 525 231 1220 130 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 130 0 16 = 181144315 := advance (by decide) h0 b_130_0
  have h2 : block 530 525 231 1220 130 0 32 = 325527931 := advance (by decide) h1 b_130_1
  have h3 : block 530 525 231 1220 130 0 48 = 428696286 := advance (by decide) h2 b_130_2
  have h4 : block 530 525 231 1220 130 0 64 = 479531077 := advance (by decide) h3 b_130_3
  have h5 : block 530 525 231 1220 130 0 68 = 482298086 := advance (by decide) h4 b_130_4
  exact h5
private theorem b_131_0 : block 530 525 231 1220 131 0 16 = 178425063 := by decide +kernel
private theorem b_131_1 : block 530 525 231 1220 131 16 32 = 140982722 := by decide +kernel
private theorem b_131_2 : block 530 525 231 1220 131 32 48 = 98849987 := by decide +kernel
private theorem b_131_3 : block 530 525 231 1220 131 48 64 = 45167079 := by decide +kernel
private theorem b_131_4 : block 530 525 231 1220 131 64 67 = 1254312 := by decide +kernel
private theorem row_131 : row 530 525 231 1220 131 = 464679163 := by
  rw [row_eq_block 530 525 231 1220 131]
  have h0 : block 530 525 231 1220 131 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 131 0 16 = 178425063 := advance (by decide) h0 b_131_0
  have h2 : block 530 525 231 1220 131 0 32 = 319407785 := advance (by decide) h1 b_131_1
  have h3 : block 530 525 231 1220 131 0 48 = 418257772 := advance (by decide) h2 b_131_2
  have h4 : block 530 525 231 1220 131 0 64 = 463424851 := advance (by decide) h3 b_131_3
  have h5 : block 530 525 231 1220 131 0 67 = 464679163 := advance (by decide) h4 b_131_4
  exact h5
private theorem b_132_0 : block 530 525 231 1220 132 0 16 = 175633043 := by decide +kernel
private theorem b_132_1 : block 530 525 231 1220 132 16 32 = 137498820 := by decide +kernel
private theorem b_132_2 : block 530 525 231 1220 132 32 48 = 94422624 := by decide +kernel
private theorem b_132_3 : block 530 525 231 1220 132 48 64 = 39368743 := by decide +kernel
private theorem b_132_4 : block 530 525 231 1220 132 64 65 = 280901 := by decide +kernel
private theorem row_132 : row 530 525 231 1220 132 = 447204131 := by
  rw [row_eq_block 530 525 231 1220 132]
  have h0 : block 530 525 231 1220 132 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 132 0 16 = 175633043 := advance (by decide) h0 b_132_0
  have h2 : block 530 525 231 1220 132 0 32 = 313131863 := advance (by decide) h1 b_132_1
  have h3 : block 530 525 231 1220 132 0 48 = 407554487 := advance (by decide) h2 b_132_2
  have h4 : block 530 525 231 1220 132 0 64 = 446923230 := advance (by decide) h3 b_132_3
  have h5 : block 530 525 231 1220 132 0 65 = 447204131 := advance (by decide) h4 b_132_4
  exact h5
private theorem b_133_0 : block 530 525 231 1220 133 0 16 = 172766911 := by decide +kernel
private theorem b_133_1 : block 530 525 231 1220 133 16 32 = 133930566 := by decide +kernel
private theorem b_133_2 : block 530 525 231 1220 133 32 48 = 89870624 := by decide +kernel
private theorem b_133_3 : block 530 525 231 1220 133 48 64 = 33422055 := by decide +kernel
private theorem row_133 : row 530 525 231 1220 133 = 429990156 := by
  rw [row_eq_block 530 525 231 1220 133]
  have h0 : block 530 525 231 1220 133 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 133 0 16 = 172766911 := advance (by decide) h0 b_133_0
  have h2 : block 530 525 231 1220 133 0 32 = 306697477 := advance (by decide) h1 b_133_1
  have h3 : block 530 525 231 1220 133 0 48 = 396568101 := advance (by decide) h2 b_133_2
  have h4 : block 530 525 231 1220 133 0 64 = 429990156 := advance (by decide) h3 b_133_3
  exact h4
private theorem b_134_0 : block 530 525 231 1220 134 0 16 = 169825323 := by decide +kernel
private theorem b_134_1 : block 530 525 231 1220 134 16 32 = 130276616 := by decide +kernel
private theorem b_134_2 : block 530 525 231 1220 134 32 48 = 85204640 := by decide +kernel
private theorem b_134_3 : block 530 525 231 1220 134 48 62 = 27626060 := by decide +kernel
private theorem row_134 : row 530 525 231 1220 134 = 412932639 := by
  rw [row_eq_block 530 525 231 1220 134]
  have h0 : block 530 525 231 1220 134 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 134 0 16 = 169825323 := advance (by decide) h0 b_134_0
  have h2 : block 530 525 231 1220 134 0 32 = 300101939 := advance (by decide) h1 b_134_1
  have h3 : block 530 525 231 1220 134 0 48 = 385306579 := advance (by decide) h2 b_134_2
  have h4 : block 530 525 231 1220 134 0 62 = 412932639 := advance (by decide) h3 b_134_3
  exact h4
private theorem b_135_0 : block 530 525 231 1220 135 0 16 = 166806935 := by decide +kernel
private theorem b_135_1 : block 530 525 231 1220 135 16 32 = 126534389 := by decide +kernel
private theorem b_135_2 : block 530 525 231 1220 135 32 48 = 80408608 := by decide +kernel
private theorem b_135_3 : block 530 525 231 1220 135 48 61 = 22400323 := by decide +kernel
private theorem row_135 : row 530 525 231 1220 135 = 396150255 := by
  rw [row_eq_block 530 525 231 1220 135]
  have h0 : block 530 525 231 1220 135 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 135 0 16 = 166806935 := advance (by decide) h0 b_135_0
  have h2 : block 530 525 231 1220 135 0 32 = 293341324 := advance (by decide) h1 b_135_1
  have h3 : block 530 525 231 1220 135 0 48 = 373749932 := advance (by decide) h2 b_135_2
  have h4 : block 530 525 231 1220 135 0 61 = 396150255 := advance (by decide) h3 b_135_3
  exact h4
private theorem b_136_0 : block 530 525 231 1220 136 0 16 = 163710403 := by decide +kernel
private theorem b_136_1 : block 530 525 231 1220 136 16 32 = 122702503 := by decide +kernel
private theorem b_136_2 : block 530 525 231 1220 136 32 48 = 75494752 := by decide +kernel
private theorem b_136_3 : block 530 525 231 1220 136 48 59 = 17629832 := by decide +kernel
private theorem row_136 : row 530 525 231 1220 136 = 379537490 := by
  rw [row_eq_block 530 525 231 1220 136]
  have h0 : block 530 525 231 1220 136 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 136 0 16 = 163710403 := advance (by decide) h0 b_136_0
  have h2 : block 530 525 231 1220 136 0 32 = 286412906 := advance (by decide) h1 b_136_1
  have h3 : block 530 525 231 1220 136 0 48 = 361907658 := advance (by decide) h2 b_136_2
  have h4 : block 530 525 231 1220 136 0 59 = 379537490 := advance (by decide) h3 b_136_3
  exact h4
private theorem b_137_0 : block 530 525 231 1220 137 0 16 = 160534383 := by decide +kernel
private theorem b_137_1 : block 530 525 231 1220 137 16 32 = 118777048 := by decide +kernel
private theorem b_137_2 : block 530 525 231 1220 137 32 48 = 70446624 := by decide +kernel
private theorem b_137_3 : block 530 525 231 1220 137 48 58 = 13456491 := by decide +kernel
private theorem row_137 : row 530 525 231 1220 137 = 363214546 := by
  rw [row_eq_block 530 525 231 1220 137]
  have h0 : block 530 525 231 1220 137 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 137 0 16 = 160534383 := advance (by decide) h0 b_137_0
  have h2 : block 530 525 231 1220 137 0 32 = 279311431 := advance (by decide) h1 b_137_1
  have h3 : block 530 525 231 1220 137 0 48 = 349758055 := advance (by decide) h2 b_137_2
  have h4 : block 530 525 231 1220 137 0 58 = 363214546 := advance (by decide) h3 b_137_3
  exact h4
private theorem b_138_0 : block 530 525 231 1220 138 0 16 = 157277531 := by decide +kernel
private theorem b_138_1 : block 530 525 231 1220 138 16 32 = 114757845 := by decide +kernel
private theorem b_138_2 : block 530 525 231 1220 138 32 48 = 65276832 := by decide +kernel
private theorem b_138_3 : block 530 525 231 1220 138 48 56 = 9762768 := by decide +kernel
private theorem row_138 : row 530 525 231 1220 138 = 347074976 := by
  rw [row_eq_block 530 525 231 1220 138]
  have h0 : block 530 525 231 1220 138 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 138 0 16 = 157277531 := advance (by decide) h0 b_138_0
  have h2 : block 530 525 231 1220 138 0 32 = 272035376 := advance (by decide) h1 b_138_1
  have h3 : block 530 525 231 1220 138 0 48 = 337312208 := advance (by decide) h2 b_138_2
  have h4 : block 530 525 231 1220 138 0 56 = 347074976 := advance (by decide) h3 b_138_3
  exact h4
private theorem b_139_0 : block 530 525 231 1220 139 0 16 = 153938503 := by decide +kernel
private theorem b_139_1 : block 530 525 231 1220 139 16 32 = 110639601 := by decide +kernel
private theorem b_139_2 : block 530 525 231 1220 139 32 48 = 59968544 := by decide +kernel
private theorem b_139_3 : block 530 525 231 1220 139 48 55 = 6693879 := by decide +kernel
private theorem row_139 : row 530 525 231 1220 139 = 331240527 := by
  rw [row_eq_block 530 525 231 1220 139]
  have h0 : block 530 525 231 1220 139 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 139 0 16 = 153938503 := advance (by decide) h0 b_139_0
  have h2 : block 530 525 231 1220 139 0 32 = 264578104 := advance (by decide) h1 b_139_1
  have h3 : block 530 525 231 1220 139 0 48 = 324546648 := advance (by decide) h2 b_139_2
  have h4 : block 530 525 231 1220 139 0 55 = 331240527 := advance (by decide) h3 b_139_3
  exact h4
private theorem b_140_0 : block 530 525 231 1220 140 0 16 = 150515955 := by decide +kernel
private theorem b_140_1 : block 530 525 231 1220 140 16 32 = 106423394 := by decide +kernel
private theorem b_140_2 : block 530 525 231 1220 140 32 48 = 54534752 := by decide +kernel
private theorem b_140_3 : block 530 525 231 1220 140 48 53 = 4129700 := by decide +kernel
private theorem row_140 : row 530 525 231 1220 140 = 315603801 := by
  rw [row_eq_block 530 525 231 1220 140]
  have h0 : block 530 525 231 1220 140 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 140 0 16 = 150515955 := advance (by decide) h0 b_140_0
  have h2 : block 530 525 231 1220 140 0 32 = 256939349 := advance (by decide) h1 b_140_1
  have h3 : block 530 525 231 1220 140 0 48 = 311474101 := advance (by decide) h2 b_140_2
  have h4 : block 530 525 231 1220 140 0 53 = 315603801 := advance (by decide) h3 b_140_3
  exact h4
private theorem b_141_0 : block 530 525 231 1220 141 0 16 = 147008543 := by decide +kernel
private theorem b_141_1 : block 530 525 231 1220 141 16 32 = 102102494 := by decide +kernel
private theorem b_141_2 : block 530 525 231 1220 141 32 48 = 48958240 := by decide +kernel
private theorem b_141_3 : block 530 525 231 1220 141 48 52 = 2218831 := by decide +kernel
private theorem row_141 : row 530 525 231 1220 141 = 300288108 := by
  rw [row_eq_block 530 525 231 1220 141]
  have h0 : block 530 525 231 1220 141 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 141 0 16 = 147008543 := advance (by decide) h0 b_141_0
  have h2 : block 530 525 231 1220 141 0 32 = 249111037 := advance (by decide) h1 b_141_1
  have h3 : block 530 525 231 1220 141 0 48 = 298069277 := advance (by decide) h2 b_141_2
  have h4 : block 530 525 231 1220 141 0 52 = 300288108 := advance (by decide) h3 b_141_3
  exact h4
private theorem b_142_0 : block 530 525 231 1220 142 0 16 = 143414923 := by decide +kernel
private theorem b_142_1 : block 530 525 231 1220 142 16 32 = 97679290 := by decide +kernel
private theorem b_142_2 : block 530 525 231 1220 142 32 48 = 43252384 := by decide +kernel
private theorem b_142_3 : block 530 525 231 1220 142 48 50 = 838484 := by decide +kernel
private theorem row_142 : row 530 525 231 1220 142 = 285185081 := by
  rw [row_eq_block 530 525 231 1220 142]
  have h0 : block 530 525 231 1220 142 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 142 0 16 = 143414923 := advance (by decide) h0 b_142_0
  have h2 : block 530 525 231 1220 142 0 32 = 241094213 := advance (by decide) h1 b_142_1
  have h3 : block 530 525 231 1220 142 0 48 = 284346597 := advance (by decide) h2 b_142_2
  have h4 : block 530 525 231 1220 142 0 50 = 285185081 := advance (by decide) h3 b_142_3
  exact h4
private theorem b_143_0 : block 530 525 231 1220 143 0 16 = 139733751 := by decide +kernel
private theorem b_143_1 : block 530 525 231 1220 143 16 32 = 93145561 := by decide +kernel
private theorem b_143_2 : block 530 525 231 1220 143 32 48 = 37399584 := by decide +kernel
private theorem b_143_3 : block 530 525 231 1220 143 48 49 = 140715 := by decide +kernel
private theorem row_143 : row 530 525 231 1220 143 = 270419611 := by
  rw [row_eq_block 530 525 231 1220 143]
  have h0 : block 530 525 231 1220 143 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 143 0 16 = 139733751 := advance (by decide) h0 b_143_0
  have h2 : block 530 525 231 1220 143 0 32 = 232879312 := advance (by decide) h1 b_143_1
  have h3 : block 530 525 231 1220 143 0 48 = 270278896 := advance (by decide) h2 b_143_2
  have h4 : block 530 525 231 1220 143 0 49 = 270419611 := advance (by decide) h3 b_143_3
  exact h4
private theorem b_144_0 : block 530 525 231 1220 144 0 16 = 135963683 := by decide +kernel
private theorem b_144_1 : block 530 525 231 1220 144 16 32 = 88505061 := by decide +kernel
private theorem b_144_2 : block 530 525 231 1220 144 32 47 = 31413600 := by decide +kernel
private theorem row_144 : row 530 525 231 1220 144 = 255882344 := by
  rw [row_eq_block 530 525 231 1220 144]
  have h0 : block 530 525 231 1220 144 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 144 0 16 = 135963683 := advance (by decide) h0 b_144_0
  have h2 : block 530 525 231 1220 144 0 32 = 224468744 := advance (by decide) h1 b_144_1
  have h3 : block 530 525 231 1220 144 0 47 = 255882344 := advance (by decide) h2 b_144_2
  exact h3
private theorem b_145_0 : block 530 525 231 1220 145 0 16 = 132103375 := by decide +kernel
private theorem b_145_1 : block 530 525 231 1220 145 16 32 = 83748024 := by decide +kernel
private theorem b_145_2 : block 530 525 231 1220 145 32 46 = 25848371 := by decide +kernel
private theorem row_145 : row 530 525 231 1220 145 = 241699770 := by
  rw [row_eq_block 530 525 231 1220 145]
  have h0 : block 530 525 231 1220 145 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 145 0 16 = 132103375 := advance (by decide) h0 b_145_0
  have h2 : block 530 525 231 1220 145 0 32 = 215851399 := advance (by decide) h1 b_145_1
  have h3 : block 530 525 231 1220 145 0 46 = 241699770 := advance (by decide) h2 b_145_2
  exact h3
private theorem b_146_0 : block 530 525 231 1220 146 0 16 = 128151483 := by decide +kernel
private theorem b_146_1 : block 530 525 231 1220 146 16 32 = 78879623 := by decide +kernel
private theorem b_146_2 : block 530 525 231 1220 146 32 44 = 20730424 := by decide +kernel
private theorem row_146 : row 530 525 231 1220 146 = 227761530 := by
  rw [row_eq_block 530 525 231 1220 146]
  have h0 : block 530 525 231 1220 146 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 146 0 16 = 128151483 := advance (by decide) h0 b_146_0
  have h2 : block 530 525 231 1220 146 0 32 = 207031106 := advance (by decide) h1 b_146_1
  have h3 : block 530 525 231 1220 146 0 44 = 227761530 := advance (by decide) h2 b_146_2
  exact h3
private theorem b_147_0 : block 530 525 231 1220 147 0 16 = 124106663 := by decide +kernel
private theorem b_147_1 : block 530 525 231 1220 147 16 32 = 73888493 := by decide +kernel
private theorem b_147_2 : block 530 525 231 1220 147 32 43 = 16200575 := by decide +kernel
private theorem row_147 : row 530 525 231 1220 147 = 214195731 := by
  rw [row_eq_block 530 525 231 1220 147]
  have h0 : block 530 525 231 1220 147 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 147 0 16 = 124106663 := advance (by decide) h0 b_147_0
  have h2 : block 530 525 231 1220 147 0 32 = 197995156 := advance (by decide) h1 b_147_1
  have h3 : block 530 525 231 1220 147 0 43 = 214195731 := advance (by decide) h2 b_147_2
  exact h3
private theorem b_148_0 : block 530 525 231 1220 148 0 16 = 119967571 := by decide +kernel
private theorem b_148_1 : block 530 525 231 1220 148 16 32 = 68781280 := by decide +kernel
private theorem b_148_2 : block 530 525 231 1220 148 32 41 = 12142140 := by decide +kernel
private theorem row_148 : row 530 525 231 1220 148 = 200890991 := by
  rw [row_eq_block 530 525 231 1220 148]
  have h0 : block 530 525 231 1220 148 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 148 0 16 = 119967571 := advance (by decide) h0 b_148_0
  have h2 : block 530 525 231 1220 148 0 32 = 188748851 := advance (by decide) h1 b_148_1
  have h3 : block 530 525 231 1220 148 0 41 = 200890991 := advance (by decide) h2 b_148_2
  exact h3
private theorem b_149_0 : block 530 525 231 1220 149 0 16 = 115732863 := by decide +kernel
private theorem b_149_1 : block 530 525 231 1220 149 16 32 = 63544966 := by decide +kernel
private theorem b_149_2 : block 530 525 231 1220 149 32 40 = 8699223 := by decide +kernel
private theorem row_149 : row 530 525 231 1220 149 = 187977052 := by
  rw [row_eq_block 530 525 231 1220 149]
  have h0 : block 530 525 231 1220 149 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 149 0 16 = 115732863 := advance (by decide) h0 b_149_0
  have h2 : block 530 525 231 1220 149 0 32 = 179277829 := advance (by decide) h1 b_149_1
  have h3 : block 530 525 231 1220 149 0 40 = 187977052 := advance (by decide) h2 b_149_2
  exact h3
private theorem b_150_0 : block 530 525 231 1220 150 0 16 = 111401195 := by decide +kernel
private theorem b_150_1 : block 530 525 231 1220 150 16 32 = 58187724 := by decide +kernel
private theorem b_150_2 : block 530 525 231 1220 150 32 38 = 5752572 := by decide +kernel
private theorem row_150 : row 530 525 231 1220 150 = 175341491 := by
  rw [row_eq_block 530 525 231 1220 150]
  have h0 : block 530 525 231 1220 150 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 150 0 16 = 111401195 := advance (by decide) h0 b_150_0
  have h2 : block 530 525 231 1220 150 0 32 = 169588919 := advance (by decide) h1 b_150_1
  have h3 : block 530 525 231 1220 150 0 38 = 175341491 := advance (by decide) h2 b_150_2
  exact h3
private theorem b_151_0 : block 530 525 231 1220 151 0 16 = 106971223 := by decide +kernel
private theorem b_151_1 : block 530 525 231 1220 151 16 32 = 52694829 := by decide +kernel
private theorem b_151_2 : block 530 525 231 1220 151 32 37 = 3449651 := by decide +kernel
private theorem row_151 : row 530 525 231 1220 151 = 163115703 := by
  rw [row_eq_block 530 525 231 1220 151]
  have h0 : block 530 525 231 1220 151 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 151 0 16 = 106971223 := advance (by decide) h0 b_151_0
  have h2 : block 530 525 231 1220 151 0 32 = 159666052 := advance (by decide) h1 b_151_1
  have h3 : block 530 525 231 1220 151 0 37 = 163115703 := advance (by decide) h2 b_151_2
  exact h3
private theorem b_152_0 : block 530 525 231 1220 152 0 16 = 102441603 := by decide +kernel
private theorem b_152_1 : block 530 525 231 1220 152 16 32 = 47076035 := by decide +kernel
private theorem b_152_2 : block 530 525 231 1220 152 32 35 = 1668568 := by decide +kernel
private theorem row_152 : row 530 525 231 1220 152 = 151186206 := by
  rw [row_eq_block 530 525 231 1220 152]
  have h0 : block 530 525 231 1220 152 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 152 0 16 = 102441603 := advance (by decide) h0 b_152_0
  have h2 : block 530 525 231 1220 152 0 32 = 149517638 := advance (by decide) h1 b_152_1
  have h3 : block 530 525 231 1220 152 0 35 = 151186206 := advance (by decide) h2 b_152_2
  exact h3
private theorem b_153_0 : block 530 525 231 1220 153 0 16 = 97810991 := by decide +kernel
private theorem b_153_1 : block 530 525 231 1220 153 16 32 = 41314856 := by decide +kernel
private theorem b_153_2 : block 530 525 231 1220 153 32 34 = 560219 := by decide +kernel
private theorem row_153 : row 530 525 231 1220 153 = 139686066 := by
  rw [row_eq_block 530 525 231 1220 153]
  have h0 : block 530 525 231 1220 153 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 153 0 16 = 97810991 := advance (by decide) h0 b_153_0
  have h2 : block 530 525 231 1220 153 0 32 = 139125847 := advance (by decide) h1 b_153_1
  have h3 : block 530 525 231 1220 153 0 34 = 139686066 := advance (by decide) h2 b_153_2
  exact h3
private theorem b_154_0 : block 530 525 231 1220 154 0 16 = 93078043 := by decide +kernel
private theorem b_154_1 : block 530 525 231 1220 154 16 32 = 35422681 := by decide +kernel
private theorem row_154 : row 530 525 231 1220 154 = 128500724 := by
  rw [row_eq_block 530 525 231 1220 154]
  have h0 : block 530 525 231 1220 154 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 154 0 16 = 93078043 := advance (by decide) h0 b_154_0
  have h2 : block 530 525 231 1220 154 0 32 = 128500724 := advance (by decide) h1 b_154_1
  exact h2
private theorem b_155_0 : block 530 525 231 1220 155 0 16 = 88241415 := by decide +kernel
private theorem b_155_1 : block 530 525 231 1220 155 16 31 = 29523520 := by decide +kernel
private theorem row_155 : row 530 525 231 1220 155 = 117764935 := by
  rw [row_eq_block 530 525 231 1220 155]
  have h0 : block 530 525 231 1220 155 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 155 0 16 = 88241415 := advance (by decide) h0 b_155_0
  have h2 : block 530 525 231 1220 155 0 31 = 117764935 := advance (by decide) h1 b_155_1
  exact h2
private theorem b_156_0 : block 530 525 231 1220 156 0 16 = 83299288 := by decide +kernel
private theorem b_156_1 : block 530 525 231 1220 156 16 29 = 24063757 := by decide +kernel
private theorem row_156 : row 530 525 231 1220 156 = 107363045 := by
  rw [row_eq_block 530 525 231 1220 156]
  have h0 : block 530 525 231 1220 156 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 156 0 16 = 83299288 := advance (by decide) h0 b_156_0
  have h2 : block 530 525 231 1220 156 0 29 = 107363045 := advance (by decide) h1 b_156_1
  exact h2
private theorem b_157_0 : block 530 525 231 1220 157 0 16 = 78248388 := by decide +kernel
private theorem b_157_1 : block 530 525 231 1220 157 16 28 = 19183128 := by decide +kernel
private theorem row_157 : row 530 525 231 1220 157 = 97431516 := by
  rw [row_eq_block 530 525 231 1220 157]
  have h0 : block 530 525 231 1220 157 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 157 0 16 = 78248388 := advance (by decide) h0 b_157_0
  have h2 : block 530 525 231 1220 157 0 28 = 97431516 := advance (by decide) h1 b_157_1
  exact h2
private theorem b_158_0 : block 530 525 231 1220 158 0 16 = 73087792 := by decide +kernel
private theorem b_158_1 : block 530 525 231 1220 158 16 26 = 14765789 := by decide +kernel
private theorem row_158 : row 530 525 231 1220 158 = 87853581 := by
  rw [row_eq_block 530 525 231 1220 158]
  have h0 : block 530 525 231 1220 158 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 158 0 16 = 73087792 := advance (by decide) h0 b_158_0
  have h2 : block 530 525 231 1220 158 0 26 = 87853581 := advance (by decide) h1 b_158_1
  exact h2
private theorem b_159_0 : block 530 525 231 1220 159 0 16 = 67812687 := by decide +kernel
private theorem b_159_1 : block 530 525 231 1220 159 16 25 = 10954740 := by decide +kernel
private theorem row_159 : row 530 525 231 1220 159 = 78767427 := by
  rw [row_eq_block 530 525 231 1220 159]
  have h0 : block 530 525 231 1220 159 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 159 0 16 = 67812687 := advance (by decide) h0 b_159_0
  have h2 : block 530 525 231 1220 159 0 25 = 78767427 := advance (by decide) h1 b_159_1
  exact h2
private theorem b_160_0 : block 530 525 231 1220 160 0 16 = 62423563 := by decide +kernel
private theorem b_160_1 : block 530 525 231 1220 160 16 23 = 7631593 := by decide +kernel
private theorem row_160 : row 530 525 231 1220 160 = 70055156 := by
  rw [row_eq_block 530 525 231 1220 160]
  have h0 : block 530 525 231 1220 160 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 160 0 16 = 62423563 := advance (by decide) h0 b_160_0
  have h2 : block 530 525 231 1220 160 0 23 = 70055156 := advance (by decide) h1 b_160_1
  exact h2
private theorem b_161_0 : block 530 525 231 1220 161 0 16 = 56914014 := by decide +kernel
private theorem b_161_1 : block 530 525 231 1220 161 16 22 = 4942684 := by decide +kernel
private theorem row_161 : row 530 525 231 1220 161 = 61856698 := by
  rw [row_eq_block 530 525 231 1220 161]
  have h0 : block 530 525 231 1220 161 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 161 0 16 = 56914014 := advance (by decide) h0 b_161_0
  have h2 : block 530 525 231 1220 161 0 22 = 61856698 := advance (by decide) h1 b_161_1
  exact h2
private theorem b_162_0 : block 530 525 231 1220 162 0 16 = 51285997 := by decide +kernel
private theorem b_162_1 : block 530 525 231 1220 162 16 20 = 2767009 := by decide +kernel
private theorem row_162 : row 530 525 231 1220 162 = 54053006 := by
  rw [row_eq_block 530 525 231 1220 162]
  have h0 : block 530 525 231 1220 162 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 162 0 16 = 51285997 := advance (by decide) h0 b_162_0
  have h2 : block 530 525 231 1220 162 0 20 = 54053006 := advance (by decide) h1 b_162_1
  exact h2
private theorem b_163_0 : block 530 525 231 1220 163 0 16 = 45531459 := by decide +kernel
private theorem b_163_1 : block 530 525 231 1220 163 16 19 = 1254312 := by decide +kernel
private theorem row_163 : row 530 525 231 1220 163 = 46785771 := by
  rw [row_eq_block 530 525 231 1220 163]
  have h0 : block 530 525 231 1220 163 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 163 0 16 = 45531459 := advance (by decide) h0 b_163_0
  have h2 : block 530 525 231 1220 163 0 19 = 46785771 := advance (by decide) h1 b_163_1
  exact h2
private theorem b_164_0 : block 530 525 231 1220 164 0 16 = 39653878 := by decide +kernel
private theorem b_164_1 : block 530 525 231 1220 164 16 17 = 280901 := by decide +kernel
private theorem row_164 : row 530 525 231 1220 164 = 39934779 := by
  rw [row_eq_block 530 525 231 1220 164]
  have h0 : block 530 525 231 1220 164 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 164 0 16 = 39653878 := advance (by decide) h0 b_164_0
  have h2 : block 530 525 231 1220 164 0 17 = 39934779 := advance (by decide) h1 b_164_1
  exact h2
private theorem row_165 : row 530 525 231 1220 165 = 33643500 := by decide +kernel
private theorem row_166 : row 530 525 231 1220 166 = 27790535 := by decide +kernel
private theorem row_167 : row 530 525 231 1220 167 = 22521151 := by decide +kernel
private theorem row_168 : row 530 525 231 1220 168 = 17712746 := by decide +kernel
private theorem row_169 : row 530 525 231 1220 169 = 13512402 := by decide +kernel
private theorem row_170 : row 530 525 231 1220 170 = 9796296 := by decide +kernel
private theorem row_171 : row 530 525 231 1220 171 = 6713343 := by decide +kernel
private theorem row_172 : row 530 525 231 1220 172 = 4138481 := by decide +kernel
private theorem row_173 : row 530 525 231 1220 173 = 2222476 := by decide +kernel
private theorem row_174 : row 530 525 231 1220 174 = 839009 := by decide +kernel
private theorem row_175 : row 530 525 231 1220 175 = 140715 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (127 + r)) 49 = 9767676595 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 1 = 536396211 := advanceRow h0 row_127
  have h2 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 2 = 1054559247 := advanceRow h1 row_128
  have h3 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 3 = 1554723849 := advanceRow h2 row_129
  have h4 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 4 = 2037021935 := advanceRow h3 row_130
  have h5 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 5 = 2501701098 := advanceRow h4 row_131
  have h6 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 6 = 2948905229 := advanceRow h5 row_132
  have h7 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 7 = 3378895385 := advanceRow h6 row_133
  have h8 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 8 = 3791828024 := advanceRow h7 row_134
  have h9 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 9 = 4187978279 := advanceRow h8 row_135
  have h10 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 10 = 4567515769 := advanceRow h9 row_136
  have h11 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 11 = 4930730315 := advanceRow h10 row_137
  have h12 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 12 = 5277805291 := advanceRow h11 row_138
  have h13 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 13 = 5609045818 := advanceRow h12 row_139
  have h14 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 14 = 5924649619 := advanceRow h13 row_140
  have h15 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 15 = 6224937727 := advanceRow h14 row_141
  have h16 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 16 = 6510122808 := advanceRow h15 row_142
  have h17 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 17 = 6780542419 := advanceRow h16 row_143
  have h18 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 18 = 7036424763 := advanceRow h17 row_144
  have h19 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 19 = 7278124533 := advanceRow h18 row_145
  have h20 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 20 = 7505886063 := advanceRow h19 row_146
  have h21 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 21 = 7720081794 := advanceRow h20 row_147
  have h22 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 22 = 7920972785 := advanceRow h21 row_148
  have h23 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 23 = 8108949837 := advanceRow h22 row_149
  have h24 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 24 = 8284291328 := advanceRow h23 row_150
  have h25 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 25 = 8447407031 := advanceRow h24 row_151
  have h26 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 26 = 8598593237 := advanceRow h25 row_152
  have h27 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 27 = 8738279303 := advanceRow h26 row_153
  have h28 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 28 = 8866780027 := advanceRow h27 row_154
  have h29 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 29 = 8984544962 := advanceRow h28 row_155
  have h30 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 30 = 9091908007 := advanceRow h29 row_156
  have h31 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 31 = 9189339523 := advanceRow h30 row_157
  have h32 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 32 = 9277193104 := advanceRow h31 row_158
  have h33 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 33 = 9355960531 := advanceRow h32 row_159
  have h34 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 34 = 9426015687 := advanceRow h33 row_160
  have h35 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 35 = 9487872385 := advanceRow h34 row_161
  have h36 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 36 = 9541925391 := advanceRow h35 row_162
  have h37 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 37 = 9588711162 := advanceRow h36 row_163
  have h38 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 38 = 9628645941 := advanceRow h37 row_164
  have h39 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 39 = 9662289441 := advanceRow h38 row_165
  have h40 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 40 = 9690079976 := advanceRow h39 row_166
  have h41 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 41 = 9712601127 := advanceRow h40 row_167
  have h42 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 42 = 9730313873 := advanceRow h41 row_168
  have h43 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 43 = 9743826275 := advanceRow h42 row_169
  have h44 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 44 = 9753622571 := advanceRow h43 row_170
  have h45 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 45 = 9760335914 := advanceRow h44 row_171
  have h46 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 46 = 9764474395 := advanceRow h45 row_172
  have h47 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 47 = 9766696871 := advanceRow h46 row_173
  have h48 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 48 = 9767535880 := advanceRow h47 row_174
  have h49 : sumTo (fun r => row 530 525 231 1220 (127 + r)) 49 = 9767676595 := advanceRow h48 row_175
  exact h49

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank54
