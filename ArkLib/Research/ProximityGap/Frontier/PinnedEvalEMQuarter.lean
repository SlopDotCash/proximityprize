/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEM

/-! # Chunked EM polynomial certificate for pinned rate 1/4 (BLS) -/
set_option autoImplicit false
namespace ProximityGap.PinnedEvalEMQuarter
open ProximityGap.TiltedHilbertEM

def m : ℕ := 78940
def W : ℕ := 64391
def v : ℕ := 140584
def c : ℕ := 16652
def B : ℕ := 155826
def L : ℕ := 37778290240846
def tT : ℕ := 20249
def tEnd : ℕ := 140585
def k : ℕ := 2 ^ 30 / 4

def segs0 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (false, true, 20249, 22386, 1, 28),
  (false, true, 22386, 24524, 2442, 30),
  (false, true, 24524, 28799, 5109, 29),
  (false, true, 28799, 30936, 10272, 29),
  (false, true, 30936, 33074, 12881, 27),
  (false, true, 33074, 35212, 15303, 26),
  (false, true, 35212, 37350, 17641, 25),
  (true, true, 37350, 39949, 19904, 26),
]
def segs1 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 39949, 41248, 22713, 25),
  (true, true, 41248, 42548, 24064, 24),
  (true, true, 42548, 45147, 25381, 23),
  (true, true, 45147, 47747, 27871, 22),
  (true, true, 47747, 50346, 30239, 21),
  (true, true, 50346, 52946, 32492, 20),
  (true, true, 52946, 54245, 34633, 19),
  (true, true, 54245, 55545, 35671, 18),
]
def segs2 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 55545, 56845, 36649, 18),
  (true, true, 56845, 58145, 37619, 17),
  (true, true, 58145, 60744, 38548, 16),
  (true, true, 60744, 62043, 40266, 15),
  (true, true, 62043, 63343, 41090, 14),
  (true, true, 63343, 65942, 41864, 14),
  (true, true, 65942, 67242, 43367, 14),
  (true, true, 67242, 68542, 44126, 13),
]
def segs3 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 68542, 71141, 44849, 13),
  (true, true, 71141, 72441, 46252, 13),
  (true, true, 72441, 73741, 46940, 13),
  (true, true, 73741, 75040, 47644, 12),
  (true, true, 75040, 76340, 48309, 12),
  (true, true, 76340, 78940, 48963, 12),
  (true, false, 78940, 79903, 50246, 12),
  (true, false, 79903, 80866, 50728, 11),
]
def segs4 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 80866, 82792, 51189, 11),
  (true, false, 82792, 84718, 52072, 11),
  (true, false, 84718, 85681, 52933, 11),
  (true, false, 85681, 86645, 53371, 10),
  (true, false, 86645, 88571, 53778, 10),
  (true, false, 88571, 89534, 54570, 10),
  (true, false, 89534, 90498, 54972, 9),
  (true, false, 90498, 92424, 55347, 9),
]
def segs5 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 92424, 94351, 56058, 9),
  (true, false, 94351, 98203, 56769, 8),
  (true, false, 98203, 102056, 58055, 7),
  (true, false, 102056, 103019, 59162, 7),
  (true, false, 103019, 103982, 59439, 6),
  (true, false, 103982, 105909, 59685, 6),
  (true, false, 105909, 106872, 60155, 6),
  (true, false, 106872, 107835, 60396, 5),
]
def segs6 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 107835, 109762, 60610, 5),
  (true, false, 109762, 111688, 61000, 5),
  (true, false, 111688, 113614, 61395, 4),
  (true, false, 113614, 115540, 61715, 4),
  (true, false, 115540, 117467, 62041, 3),
  (true, false, 117467, 119393, 62293, 3),
  (true, false, 119393, 121320, 62516, 3),
  (true, false, 121320, 125173, 62747, 2),
]
def segs7 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 125173, 126136, 63051, 2),
  (true, false, 126136, 127099, 63131, 1),
  (true, false, 127099, 129026, 63189, 1),
  (true, false, 129026, 130952, 63273, 1),
  (true, false, 130952, 132879, 63336, 1),
  (true, false, 132879, 134805, 63420, 0),
  (true, false, 134805, 136732, 63448, 0),
  (true, false, 136732, 140585, 63469, 0),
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

private theorem h0 : sumChunk segs0 = 23782443851482842889369041210 := by
  decide +kernel
private theorem h1 : sumChunk segs1 = 22650270067498100691368939928 := by
  decide +kernel
private theorem h2 : sumChunk segs2 = 12897001638353343411214870926 := by
  decide +kernel
private theorem h3 : sumChunk segs3 = 7312422028082741275819741836 := by
  decide +kernel
private theorem h4 : sumChunk segs4 = 3670987479078486743718799608 := by
  decide +kernel
private theorem h5 : sumChunk segs5 = 1954854895275715288543746636 := by
  decide +kernel
private theorem h6 : sumChunk segs6 = 436909882815827065057600488 := by
  decide +kernel
private theorem h7 : sumChunk segs7 = 44530042103823400575724068 := by
  decide +kernel

private theorem hpre : sumPreEM m W c B tT = 3035857103243727697925500800 := by
  decide +kernel

private theorem hsrc : srcEM =
    (5397944358762839323075200, 456539122761966236275084233600) := by
  decide +kernel

theorem surplus : (2 ^ 30 : ℤ) * rankEM < NloEM := by
  have hr : rankEM = sumPreEM m W c B tT +
      (sumChunk segs0 + sumChunk segs1 + sumChunk segs2 + sumChunk segs3 +
       sumChunk segs4 + sumChunk segs5 + sumChunk segs6 + sumChunk segs7) := by
    simp only [rankEM, segs, sumChunk, List.map_append, List.sum_append]
  rw [hr, hpre, h0, h1, h2, h3, h4, h5, h6, h7, NloEM, hsrc]
  norm_num [L, k]

end ProximityGap.PinnedEvalEMQuarter
