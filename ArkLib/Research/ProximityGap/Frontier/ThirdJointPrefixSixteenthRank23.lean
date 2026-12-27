/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 139 through 210 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank23
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_139 : r 139 = 981721512 := by decide +kernel
private theorem row_140 : r 140 = 961068467 := by decide +kernel
private theorem row_141 : r 141 = 940542085 := by decide +kernel
private theorem row_142 : r 142 = 920050066 := by decide +kernel
private theorem row_143 : r 143 = 899690218 := by decide +kernel
private theorem row_144 : r 144 = 879369584 := by decide +kernel
private theorem row_145 : r 145 = 859187241 := by decide +kernel
private theorem row_146 : r 146 = 839049557 := by decide +kernel
private theorem row_147 : r 147 = 819056896 := by decide +kernel
private theorem row_148 : r 148 = 799114933 := by decide +kernel
private theorem row_149 : r 149 = 779325337 := by decide +kernel
private theorem row_150 : r 150 = 759593072 := by decide +kernel
private theorem row_151 : r 151 = 740021130 := by decide +kernel
private theorem row_152 : r 152 = 720513746 := by decide +kernel
private theorem row_153 : r 153 = 701175253 := by decide +kernel
private theorem row_154 : r 154 = 681909139 := by decide +kernel
private theorem row_155 : r 155 = 662821096 := by decide +kernel
private theorem row_156 : r 156 = 643813847 := by decide +kernel
private theorem row_157 : r 157 = 624994461 := by decide +kernel
private theorem row_158 : r 158 = 606264878 := by decide +kernel
private theorem row_159 : r 159 = 587733562 := by decide +kernel
private theorem row_160 : r 160 = 569301652 := by decide +kernel
private theorem row_161 : r 161 = 551079025 := by decide +kernel
private theorem row_162 : r 162 = 532966001 := by decide +kernel
private theorem row_163 : r 163 = 515073888 := by decide +kernel
private theorem row_164 : r 164 = 497302169 := by decide +kernel
private theorem row_165 : r 165 = 479763601 := by decide +kernel
private theorem row_166 : r 166 = 462356812 := by decide +kernel
private theorem row_167 : r 167 = 445196026 := by decide +kernel
private theorem row_168 : r 168 = 428178998 := by decide +kernel
private theorem row_169 : r 169 = 411421437 := by decide +kernel
private theorem row_170 : r 170 = 394820207 := by decide +kernel
private theorem row_171 : r 171 = 378492520 := by decide +kernel
private theorem row_172 : r 172 = 362334331 := by decide +kernel
private theorem row_173 : r 173 = 346464373 := by decide +kernel
private theorem row_174 : r 174 = 330777674 := by decide +kernel
private theorem row_175 : r 175 = 315394506 := by decide +kernel
private theorem row_176 : r 176 = 300208952 := by decide +kernel
private theorem row_177 : r 177 = 285342841 := by decide +kernel
private theorem row_178 : r 178 = 270689293 := by decide +kernel
private theorem row_179 : r 179 = 256371712 := by decide +kernel
private theorem row_180 : r 180 = 242282237 := by decide +kernel
private theorem row_181 : r 181 = 228545865 := by decide +kernel
private theorem row_182 : r 182 = 215053736 := by decide +kernel
private theorem row_183 : r 183 = 201932458 := by decide +kernel
private theorem row_184 : r 184 = 189072154 := by decide +kernel
private theorem row_185 : r 185 = 176601061 := by decide +kernel
private theorem row_186 : r 186 = 164408267 := by decide +kernel
private theorem row_187 : r 187 = 152623656 := by decide +kernel
private theorem row_188 : r 188 = 141135263 := by decide +kernel
private theorem row_189 : r 189 = 130074637 := by decide +kernel
private theorem row_190 : r 190 = 119328742 := by decide +kernel
private theorem row_191 : r 191 = 109030810 := by decide +kernel
private theorem row_192 : r 192 = 99066716 := by decide +kernel
private theorem row_193 : r 193 = 89571393 := by decide +kernel
private theorem row_194 : r 194 = 80429609 := by decide +kernel
private theorem row_195 : r 195 = 71778016 := by decide +kernel
private theorem row_196 : r 196 = 63500257 := by decide +kernel
private theorem row_197 : r 197 = 55734721 := by decide +kernel
private theorem row_198 : r 198 = 48363908 := by decide +kernel
private theorem row_199 : r 199 = 41527962 := by decide +kernel
private theorem row_200 : r 200 = 35108222 := by decide +kernel
private theorem row_201 : r 201 = 29246605 := by decide +kernel
private theorem row_202 : r 202 = 23823271 := by decide +kernel
private theorem row_203 : r 203 = 18981928 := by decide +kernel
private theorem row_204 : r 204 = 14601539 := by decide +kernel
private theorem row_205 : r 205 = 10827621 := by decide +kernel
private theorem row_206 : r 206 = 7537922 := by decide +kernel
private theorem row_207 : r 207 = 4879786 := by decide +kernel
private theorem row_208 : r 208 = 2729728 := by decide +kernel
private theorem row_209 : r 209 = 1236937 := by decide +kernel
private theorem row_210 : r 210 = 276677 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 139 211 = 27309863802 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (139 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (139 + k)) 1 = 981721512 :=
    advance_row h0 row_139
  have h2 : sumTo (fun k => r (139 + k)) 2 = 1942789979 :=
    advance_row h1 row_140
  have h3 : sumTo (fun k => r (139 + k)) 3 = 2883332064 :=
    advance_row h2 row_141
  have h4 : sumTo (fun k => r (139 + k)) 4 = 3803382130 :=
    advance_row h3 row_142
  have h5 : sumTo (fun k => r (139 + k)) 5 = 4703072348 :=
    advance_row h4 row_143
  have h6 : sumTo (fun k => r (139 + k)) 6 = 5582441932 :=
    advance_row h5 row_144
  have h7 : sumTo (fun k => r (139 + k)) 7 = 6441629173 :=
    advance_row h6 row_145
  have h8 : sumTo (fun k => r (139 + k)) 8 = 7280678730 :=
    advance_row h7 row_146
  have h9 : sumTo (fun k => r (139 + k)) 9 = 8099735626 :=
    advance_row h8 row_147
  have h10 : sumTo (fun k => r (139 + k)) 10 = 8898850559 :=
    advance_row h9 row_148
  have h11 : sumTo (fun k => r (139 + k)) 11 = 9678175896 :=
    advance_row h10 row_149
  have h12 : sumTo (fun k => r (139 + k)) 12 = 10437768968 :=
    advance_row h11 row_150
  have h13 : sumTo (fun k => r (139 + k)) 13 = 11177790098 :=
    advance_row h12 row_151
  have h14 : sumTo (fun k => r (139 + k)) 14 = 11898303844 :=
    advance_row h13 row_152
  have h15 : sumTo (fun k => r (139 + k)) 15 = 12599479097 :=
    advance_row h14 row_153
  have h16 : sumTo (fun k => r (139 + k)) 16 = 13281388236 :=
    advance_row h15 row_154
  have h17 : sumTo (fun k => r (139 + k)) 17 = 13944209332 :=
    advance_row h16 row_155
  have h18 : sumTo (fun k => r (139 + k)) 18 = 14588023179 :=
    advance_row h17 row_156
  have h19 : sumTo (fun k => r (139 + k)) 19 = 15213017640 :=
    advance_row h18 row_157
  have h20 : sumTo (fun k => r (139 + k)) 20 = 15819282518 :=
    advance_row h19 row_158
  have h21 : sumTo (fun k => r (139 + k)) 21 = 16407016080 :=
    advance_row h20 row_159
  have h22 : sumTo (fun k => r (139 + k)) 22 = 16976317732 :=
    advance_row h21 row_160
  have h23 : sumTo (fun k => r (139 + k)) 23 = 17527396757 :=
    advance_row h22 row_161
  have h24 : sumTo (fun k => r (139 + k)) 24 = 18060362758 :=
    advance_row h23 row_162
  have h25 : sumTo (fun k => r (139 + k)) 25 = 18575436646 :=
    advance_row h24 row_163
  have h26 : sumTo (fun k => r (139 + k)) 26 = 19072738815 :=
    advance_row h25 row_164
  have h27 : sumTo (fun k => r (139 + k)) 27 = 19552502416 :=
    advance_row h26 row_165
  have h28 : sumTo (fun k => r (139 + k)) 28 = 20014859228 :=
    advance_row h27 row_166
  have h29 : sumTo (fun k => r (139 + k)) 29 = 20460055254 :=
    advance_row h28 row_167
  have h30 : sumTo (fun k => r (139 + k)) 30 = 20888234252 :=
    advance_row h29 row_168
  have h31 : sumTo (fun k => r (139 + k)) 31 = 21299655689 :=
    advance_row h30 row_169
  have h32 : sumTo (fun k => r (139 + k)) 32 = 21694475896 :=
    advance_row h31 row_170
  have h33 : sumTo (fun k => r (139 + k)) 33 = 22072968416 :=
    advance_row h32 row_171
  have h34 : sumTo (fun k => r (139 + k)) 34 = 22435302747 :=
    advance_row h33 row_172
  have h35 : sumTo (fun k => r (139 + k)) 35 = 22781767120 :=
    advance_row h34 row_173
  have h36 : sumTo (fun k => r (139 + k)) 36 = 23112544794 :=
    advance_row h35 row_174
  have h37 : sumTo (fun k => r (139 + k)) 37 = 23427939300 :=
    advance_row h36 row_175
  have h38 : sumTo (fun k => r (139 + k)) 38 = 23728148252 :=
    advance_row h37 row_176
  have h39 : sumTo (fun k => r (139 + k)) 39 = 24013491093 :=
    advance_row h38 row_177
  have h40 : sumTo (fun k => r (139 + k)) 40 = 24284180386 :=
    advance_row h39 row_178
  have h41 : sumTo (fun k => r (139 + k)) 41 = 24540552098 :=
    advance_row h40 row_179
  have h42 : sumTo (fun k => r (139 + k)) 42 = 24782834335 :=
    advance_row h41 row_180
  have h43 : sumTo (fun k => r (139 + k)) 43 = 25011380200 :=
    advance_row h42 row_181
  have h44 : sumTo (fun k => r (139 + k)) 44 = 25226433936 :=
    advance_row h43 row_182
  have h45 : sumTo (fun k => r (139 + k)) 45 = 25428366394 :=
    advance_row h44 row_183
  have h46 : sumTo (fun k => r (139 + k)) 46 = 25617438548 :=
    advance_row h45 row_184
  have h47 : sumTo (fun k => r (139 + k)) 47 = 25794039609 :=
    advance_row h46 row_185
  have h48 : sumTo (fun k => r (139 + k)) 48 = 25958447876 :=
    advance_row h47 row_186
  have h49 : sumTo (fun k => r (139 + k)) 49 = 26111071532 :=
    advance_row h48 row_187
  have h50 : sumTo (fun k => r (139 + k)) 50 = 26252206795 :=
    advance_row h49 row_188
  have h51 : sumTo (fun k => r (139 + k)) 51 = 26382281432 :=
    advance_row h50 row_189
  have h52 : sumTo (fun k => r (139 + k)) 52 = 26501610174 :=
    advance_row h51 row_190
  have h53 : sumTo (fun k => r (139 + k)) 53 = 26610640984 :=
    advance_row h52 row_191
  have h54 : sumTo (fun k => r (139 + k)) 54 = 26709707700 :=
    advance_row h53 row_192
  have h55 : sumTo (fun k => r (139 + k)) 55 = 26799279093 :=
    advance_row h54 row_193
  have h56 : sumTo (fun k => r (139 + k)) 56 = 26879708702 :=
    advance_row h55 row_194
  have h57 : sumTo (fun k => r (139 + k)) 57 = 26951486718 :=
    advance_row h56 row_195
  have h58 : sumTo (fun k => r (139 + k)) 58 = 27014986975 :=
    advance_row h57 row_196
  have h59 : sumTo (fun k => r (139 + k)) 59 = 27070721696 :=
    advance_row h58 row_197
  have h60 : sumTo (fun k => r (139 + k)) 60 = 27119085604 :=
    advance_row h59 row_198
  have h61 : sumTo (fun k => r (139 + k)) 61 = 27160613566 :=
    advance_row h60 row_199
  have h62 : sumTo (fun k => r (139 + k)) 62 = 27195721788 :=
    advance_row h61 row_200
  have h63 : sumTo (fun k => r (139 + k)) 63 = 27224968393 :=
    advance_row h62 row_201
  have h64 : sumTo (fun k => r (139 + k)) 64 = 27248791664 :=
    advance_row h63 row_202
  have h65 : sumTo (fun k => r (139 + k)) 65 = 27267773592 :=
    advance_row h64 row_203
  have h66 : sumTo (fun k => r (139 + k)) 66 = 27282375131 :=
    advance_row h65 row_204
  have h67 : sumTo (fun k => r (139 + k)) 67 = 27293202752 :=
    advance_row h66 row_205
  have h68 : sumTo (fun k => r (139 + k)) 68 = 27300740674 :=
    advance_row h67 row_206
  have h69 : sumTo (fun k => r (139 + k)) 69 = 27305620460 :=
    advance_row h68 row_207
  have h70 : sumTo (fun k => r (139 + k)) 70 = 27308350188 :=
    advance_row h69 row_208
  have h71 : sumTo (fun k => r (139 + k)) 71 = 27309587125 :=
    advance_row h70 row_209
  have h72 : sumTo (fun k => r (139 + k)) 72 = 27309863802 :=
    advance_row h71 row_210
  exact h72

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank23
