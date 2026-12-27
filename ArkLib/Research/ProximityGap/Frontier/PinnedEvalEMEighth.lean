/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEM

/-! # Chunked EM polynomial certificate for pinned rate 1/8 (BLS) -/
set_option autoImplicit false
namespace ProximityGap.PinnedEvalEMEighth
open ProximityGap.TiltedHilbertEM

def m : ℕ := 68000
def W : ℕ := 68898
def v : ℕ := 160104
def c : ℕ := 17142
def B : ℕ := 162599
def L : ℕ := 21489466516141
def tT : ℕ := 10351
def tEnd : ℕ := 136899
def k : ℕ := 2 ^ 30 / 8

def segs0 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (false, true, 10351, 14569, 2, 0),
  (false, true, 14569, 16678, 3, 0),
  (false, true, 16678, 18787, 1, 40),
  (false, true, 18787, 23005, 3507, 46),
  (false, true, 23005, 25114, 11616, 40),
  (false, true, 25114, 27224, 15108, 36),
  (false, true, 27224, 29333, 18243, 34),
  (false, true, 29333, 31442, 21238, 31),
]
def segs1 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (false, true, 31442, 33551, 23997, 28),
  (false, true, 33551, 35661, 26466, 25),
  (false, true, 35661, 37770, 28667, 24),
  (false, true, 37770, 39879, 30779, 23),
  (false, true, 39879, 41988, 32827, 22),
  (false, true, 41988, 44098, 34774, 22),
  (true, true, 44098, 45591, 36710, 22),
  (true, true, 45591, 47085, 38093, 21),
]
def segs2 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 47085, 50073, 39419, 20),
  (true, true, 50073, 51567, 41890, 19),
  (true, true, 51567, 53061, 43067, 18),
  (true, true, 53061, 56049, 44195, 17),
  (true, true, 56049, 57542, 46289, 16),
  (true, true, 57542, 59036, 47272, 15),
  (true, true, 59036, 62024, 48208, 14),
  (true, true, 62024, 65012, 49938, 13),
]
def segs3 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 65012, 68000, 51555, 12),
  (true, false, 68000, 70153, 53037, 12),
  (true, false, 70153, 72306, 54109, 11),
  (true, false, 72306, 74459, 55098, 11),
  (true, false, 74459, 76612, 56092, 10),
  (true, false, 76612, 78765, 56999, 10),
  (true, false, 78765, 79841, 57876, 10),
  (true, false, 79841, 80918, 58320, 9),
]
def segs4 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 80918, 83071, 58730, 9),
  (true, false, 83071, 84147, 59522, 9),
  (true, false, 84147, 85224, 59923, 8),
  (true, false, 85224, 87377, 60292, 8),
  (true, false, 87377, 88453, 60999, 8),
  (true, false, 88453, 89530, 61359, 7),
  (true, false, 89530, 91683, 61686, 7),
  (true, false, 91683, 92759, 62307, 7),
]
def segs5 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 92759, 93836, 62625, 6),
  (true, false, 93836, 95989, 62912, 6),
  (true, false, 95989, 98142, 63439, 6),
  (true, false, 98142, 100295, 63969, 5),
  (true, false, 100295, 102449, 64413, 5),
  (true, false, 102449, 106755, 64860, 4),
  (true, false, 106755, 108908, 65587, 3),
  (true, false, 108908, 111061, 65868, 3),
]
def segs6 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 111061, 112137, 66123, 3),
  (true, false, 112137, 113214, 66259, 2),
  (true, false, 113214, 115367, 66367, 2),
  (true, false, 115367, 117520, 66541, 2),
  (true, false, 117520, 119674, 66727, 1),
  (true, false, 119674, 123980, 66835, 1),
  (true, false, 123980, 125056, 66991, 1),
  (true, false, 125056, 126133, 67037, 0),
]
def segs7 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 126133, 128286, 67065, 0),
  (true, false, 128286, 132592, 67096, 0),
  (true, false, 132592, 134745, 67103, 0),
  (true, false, 134745, 135014, 67104, 0),
  (true, false, 135014, 135148, 67104, 8),
  (true, false, 135148, 135283, 67149, 24),
  (true, false, 135283, 135822, 67284, 24),
  (true, false, 135822, 136899, 67823, 24),
]

def segs : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) :=
  segs0 ++ segs1 ++ segs2 ++ segs3 ++ segs4 ++ segs5 ++ segs6 ++ segs7

def rankEM : ℤ :=
  sumPreEM m W c B tT + (segs.map fun s =>
    sumLayerSegEM m W c B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2).sum

def srcEM : ℤ × ℤ := sumSourceEM W v c B
def NloEM : ℤ := (L : ℤ) * srcEM.1 - ((k - 1 : ℕ) : ℤ) * srcEM.2

private def sumChunk (l : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ)) : ℤ :=
  (l.map fun s =>
    sumLayerSegEM m W c B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2).sum

private theorem h0 : sumChunk segs0 = 11227659861914190719946492486 := by
  decide +kernel
private theorem h1 : sumChunk segs1 = 19516237119139224845727015456 := by
  decide +kernel
private theorem h2 : sumChunk segs2 = 17368880017185541048296028692 := by
  decide +kernel
private theorem h3 : sumChunk segs3 = 7573887209908802868433594284 := by
  decide +kernel
private theorem h4 : sumChunk segs4 = 2417077070532853243552542816 := by
  decide +kernel
private theorem h5 : sumChunk segs5 = 1122235515882506805737300352 := by
  decide +kernel
private theorem h6 : sumChunk segs6 = 148190721141378216145089984 := by
  decide +kernel
private theorem h7 : sumChunk segs7 = 43422713538754646173666224 := by
  decide +kernel

private theorem hpre : sumPreEM m W c B tT = 197557500549421710467400000 := by
  decide +kernel

private theorem hsrc : srcEM =
    (7361761226900882535777600, 701763068330687075368981080000) := by
  decide +kernel

theorem surplus : (2 ^ 30 : ℤ) * rankEM < NloEM := by
  have hr : rankEM = sumPreEM m W c B tT +
      (sumChunk segs0 + sumChunk segs1 + sumChunk segs2 + sumChunk segs3 +
       sumChunk segs4 + sumChunk segs5 + sumChunk segs6 + sumChunk segs7) := by
    simp only [rankEM, segs, sumChunk, List.map_append, List.sum_append]
  rw [hr, hpre, h0, h1, h2, h3, h4, h5, h6, h7, NloEM, hsrc]
  norm_num [L, k]

end ProximityGap.PinnedEvalEMEighth
