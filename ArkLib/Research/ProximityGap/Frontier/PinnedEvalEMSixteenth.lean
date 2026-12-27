/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEM

/-! # Chunked EM polynomial certificate for pinned rate 1/16 (BLS) -/
set_option autoImplicit false
namespace ProximityGap.PinnedEvalEMSixteenth
open ProximityGap.TiltedHilbertEM

def m : ℕ := 60100
def W : ℕ := 73388
def v : ℕ := 187864
def c : ℕ := 17496
def B : ℕ := 171728
def L : ℕ := 12607540665643
def tT : ℕ := 2143
def tEnd : ℕ := 133489
def k : ℕ := 2 ^ 30 / 16

def segs0 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (false, true, 2143, 13717, 1, 0),
  (false, true, 13717, 15163, 1, 5),
  (false, true, 15163, 16610, 296, 54),
  (false, true, 16610, 19504, 3604, 52),
  (false, true, 19504, 22397, 9902, 48),
  (false, true, 22397, 25291, 15687, 47),
  (false, true, 25291, 28184, 21386, 43),
  (false, true, 28184, 29631, 26571, 38),
]
def segs1 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (false, true, 29631, 31078, 28834, 35),
  (false, true, 31078, 32524, 30944, 33),
  (false, true, 32524, 33971, 32936, 30),
  (false, true, 33971, 35418, 34747, 27),
  (false, true, 35418, 36865, 36366, 25),
  (false, true, 36865, 39758, 37884, 23),
  (false, true, 39758, 41205, 40644, 22),
  (false, true, 41205, 42652, 41983, 21),
]
def segs2 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (false, true, 42652, 44098, 43259, 21),
  (false, true, 44098, 45545, 44538, 20),
  (false, true, 45545, 48439, 45755, 20),
  (true, true, 48439, 49896, 48161, 19),
  (true, true, 49896, 51354, 49331, 18),
  (true, true, 51354, 54269, 50454, 17),
  (true, true, 54269, 55726, 52512, 16),
  (true, true, 55726, 57184, 53484, 15),
]
def segs3 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 57184, 60100, 54402, 14),
  (true, false, 60100, 61246, 56078, 13),
  (true, false, 61246, 62393, 56704, 12),
  (true, false, 62393, 64686, 57279, 12),
  (true, false, 64686, 66979, 58405, 11),
  (true, false, 66979, 69273, 59469, 10),
  (true, false, 69273, 71566, 60425, 10),
  (true, false, 71566, 73860, 61381, 9),
]
def segs4 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 73860, 76153, 62249, 9),
  (true, false, 76153, 77300, 63091, 9),
  (true, false, 77300, 78447, 63520, 8),
  (true, false, 78447, 80740, 63915, 8),
  (true, false, 80740, 81886, 64671, 8),
  (true, false, 81886, 83033, 65055, 7),
  (true, false, 83033, 85326, 65407, 7),
  (true, false, 85326, 86473, 66070, 7),
]
def segs5 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 86473, 87620, 66410, 6),
  (true, false, 87620, 89913, 66720, 6),
  (true, false, 89913, 92207, 67283, 6),
  (true, false, 92207, 94500, 67850, 5),
  (true, false, 94500, 96794, 68324, 5),
  (true, false, 96794, 101380, 68801, 4),
  (true, false, 101380, 103673, 69578, 3),
  (true, false, 103673, 105967, 69878, 3),
]
def segs6 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 105967, 107113, 70150, 3),
  (true, false, 107113, 108260, 70295, 2),
  (true, false, 108260, 110554, 70409, 2),
  (true, false, 110554, 112847, 70593, 2),
  (true, false, 112847, 115141, 70790, 1),
  (true, false, 115141, 119728, 70903, 1),
  (true, false, 119728, 120874, 71068, 1),
  (true, false, 120874, 122021, 71116, 0),
]
def segs7 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 122021, 124315, 71145, 0),
  (true, false, 124315, 128902, 71175, 0),
  (true, false, 128902, 131195, 71182, 0),
  (true, false, 131195, 131338, 71185, 9),
  (true, false, 131338, 131481, 71239, 24),
  (true, false, 131481, 131768, 71382, 24),
  (true, false, 131768, 132342, 71669, 24),
  (true, false, 132342, 133489, 72243, 24),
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

private theorem h0 : sumChunk segs0 = 7955805562556384987087475630 := by
  decide +kernel
private theorem h1 : sumChunk segs1 = 13668896396531465459288731990 := by
  decide +kernel
private theorem h2 : sumChunk segs2 = 14440926494182012596194726544 := by
  decide +kernel
private theorem h3 : sumChunk segs3 = 9788501138249550914442058092 := by
  decide +kernel
private theorem h4 : sumChunk segs4 = 3244706730817516468239705948 := by
  decide +kernel
private theorem h5 : sumChunk segs5 = 1510988087910555856118534424 := by
  decide +kernel
private theorem h6 : sumChunk segs6 = 212148903346477930708286076 := by
  decide +kernel
private theorem h7 : sumChunk segs7 = 65839800932596470308346852 := by
  decide +kernel

private theorem hpre : sumPreEM m W c B tT = 355666334550128639289600 := by
  decide +kernel

private theorem hsrc : srcEM =
    (10489233032308270545916800, 1156370013889823106685059110400) := by
  decide +kernel

theorem surplus : (2 ^ 30 : ℤ) * rankEM < NloEM := by
  have hr : rankEM = sumPreEM m W c B tT +
      (sumChunk segs0 + sumChunk segs1 + sumChunk segs2 + sumChunk segs3 +
       sumChunk segs4 + sumChunk segs5 + sumChunk segs6 + sumChunk segs7) := by
    simp only [rankEM, segs, sumChunk, List.map_append, List.sum_append]
  rw [hr, hpre, h0, h1, h2, h3, h4, h5, h6, h7, NloEM, hsrc]
  norm_num [L, k]

end ProximityGap.PinnedEvalEMSixteenth
