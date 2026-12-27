/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEM

/-! # Chunked EM polynomial certificate for pinned rate 1/2 (BLS) -/
set_option autoImplicit false
namespace ProximityGap.PinnedEvalEMHalf
open ProximityGap.TiltedHilbertEM

def m : ℕ := 94500
def W : ℕ := 56388
def v : ℕ := 126832
def c : ℕ := 15338
def B : ℕ := 134542
def L : ℕ := 68553026942222
def tT : ℕ := 38112
def tEnd : ℕ := 126833
def k : ℕ := 2 ^ 30 / 2

def segs0 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 38112, 52209, 1, 24),
  (true, true, 52209, 59257, 14098, 24),
  (true, true, 59257, 60138, 21146, 22),
  (true, true, 60138, 61019, 21956, 17),
  (true, true, 61019, 62781, 22586, 17),
  (true, true, 62781, 66306, 23846, 17),
  (true, true, 66306, 69830, 26355, 17),
  (true, true, 69830, 71592, 28855, 17),
]
def segs1 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 71592, 72473, 30097, 17),
  (true, true, 72473, 73354, 30711, 17),
  (true, true, 73354, 74235, 31321, 17),
  (true, true, 74235, 75116, 31942, 16),
  (true, true, 75116, 76878, 32542, 16),
  (true, true, 76878, 77759, 33713, 16),
  (true, true, 77759, 78640, 34305, 15),
  (true, true, 78640, 80403, 34871, 15),
]
def segs2 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 80403, 81284, 35967, 15),
  (true, true, 81284, 82165, 36521, 14),
  (true, true, 82165, 83927, 37051, 14),
  (true, true, 83927, 84808, 38077, 14),
  (true, true, 84808, 85689, 38581, 14),
  (true, true, 85689, 86570, 39096, 13),
  (true, true, 86570, 87451, 39586, 13),
  (true, true, 87451, 89213, 40068, 13),
]
def segs3 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, true, 89213, 90094, 41017, 13),
  (true, true, 90094, 90975, 41481, 13),
  (true, true, 90975, 91856, 41957, 12),
  (true, true, 91856, 92737, 42409, 12),
  (true, true, 92737, 94500, 42853, 12),
  (true, false, 94500, 95510, 43725, 12),
  (true, false, 95510, 96015, 44218, 12),
  (true, false, 96015, 96520, 44470, 11),
]
def segs4 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 96520, 97530, 44711, 11),
  (true, false, 97530, 98541, 45180, 11),
  (true, false, 98541, 99551, 45638, 11),
  (true, false, 99551, 100056, 46090, 11),
  (true, false, 100056, 100562, 46320, 10),
  (true, false, 100562, 102583, 46543, 10),
  (true, false, 102583, 103593, 47377, 10),
  (true, false, 103593, 104603, 47798, 9),
]
def segs5 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 104603, 106624, 48186, 9),
  (true, false, 106624, 107129, 48935, 9),
  (true, false, 107129, 107634, 49125, 8),
  (true, false, 107634, 108645, 49306, 8),
  (true, false, 108645, 110666, 49647, 8),
  (true, false, 110666, 111171, 50306, 8),
  (true, false, 111171, 111676, 50474, 7),
  (true, false, 111676, 112686, 50631, 7),
]
def segs6 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 112686, 113696, 50928, 7),
  (true, false, 113696, 114707, 51214, 7),
  (true, false, 114707, 115717, 51510, 6),
  (true, false, 115717, 116728, 51774, 6),
  (true, false, 116728, 117738, 52026, 6),
  (true, false, 117738, 118749, 52267, 6),
  (true, false, 118749, 119759, 52517, 5),
  (true, false, 119759, 120770, 52736, 5),
]
def segs7 : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) := [
  (true, false, 120770, 121780, 52943, 5),
  (true, false, 121780, 122285, 53145, 5),
  (true, false, 122285, 122791, 53250, 4),
  (true, false, 122791, 123801, 53346, 4),
  (true, false, 123801, 124812, 53520, 4),
  (true, false, 124812, 125822, 53685, 4),
  (true, false, 125822, 126327, 53843, 4),
  (true, false, 126327, 126833, 53928, 3),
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

private theorem h0 : sumChunk segs0 = 42036684634522382699806514304 := by
  decide +kernel
private theorem h1 : sumChunk segs1 = 5846372183323769950462394328 := by
  decide +kernel
private theorem h2 : sumChunk segs2 = 4034859182154578234390847240 := by
  decide +kernel
private theorem h3 : sumChunk segs3 = 2219940204271825188427654452 := by
  decide +kernel
private theorem h4 : sumChunk segs4 = 1535741542552671315643658988 := by
  decide +kernel
private theorem h5 : sumChunk segs5 = 840382339314367309258562988 := by
  decide +kernel
private theorem h6 : sumChunk segs6 = 395788621135353665840038224 := by
  decide +kernel
private theorem h7 : sumChunk segs7 = 128283792682242981243155868 := by
  decide +kernel

private theorem hpre : sumPreEM m W c B tT = 26828054353135405322647065600 := by
  decide +kernel

private theorem hsrc : srcEM =
    (3239402353033717166371200, 245906953673629093488046636800) := by
  decide +kernel

theorem surplus : (2 ^ 30 : ℤ) * rankEM < NloEM := by
  have hr : rankEM = sumPreEM m W c B tT +
      (sumChunk segs0 + sumChunk segs1 + sumChunk segs2 + sumChunk segs3 +
       sumChunk segs4 + sumChunk segs5 + sumChunk segs6 + sumChunk segs7) := by
    simp only [rankEM, segs, sumChunk, List.map_append, List.sum_append]
  rw [hr, hpre, h0, h1, h2, h3, h4, h5, h6, h7, NloEM, hsrc]
  norm_num [L, k]

end ProximityGap.PinnedEvalEMHalf
