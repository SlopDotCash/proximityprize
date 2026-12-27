/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.Cubic18Multi
import ArkLib.Research.ProximityGap.Frontier.Cubic18Index
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicChain
import ArkLib.Research.ProximityGap.Frontier.McaPoleProduction

/-! # Multi-candidate cubic-parent MCA certificate at rate 1/16 -/
set_option autoImplicit false
set_option Elab.async false
namespace ProximityGap.Cubic18Opt.Sixteenth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open ProximityGap.Cubic18 ProximityGap.Cubic18Multi
open S16L27PinnedMca (price)
open S16L30Region (pcostOne)
open SecondOrderPrimeFieldCuts (balanced)

abbrev length30 : ℕ := 1073741824
def A : ℕ := 221268407
def H : ℕ := 17976
def Rc : ℕ := 325656948
def cap (_ : ℕ) : ℕ := 424
def shape (_t b : ℕ) : ℕ := 120 - 2 * b

theorem nested (b : ℕ) : Antitone (fun t => shape t b) :=
  fun _ _ _ => le_rfl

theorem shape_bound (t b : ℕ) (hb : b ≤ 49) : shape t b + 2 * b ≤ 120 := by
  unfold shape
  omega

theorem triangle_shape : ∀ t < 425, ∀ b, shape t b = 120 - 2 * b :=
  fun _ _ _ => rfl

def extra (t z : ℕ) : List (ℕ × ℕ × ℕ) :=
  match t with
  | 44 => if z = 118 then [(0, 1, 0)] else []
  | 45 =>
    match z with
    | 116 => [(0, 2, 0)]
    | 117 => [(0, 1, 0)]
    | _ => []
  | 46 =>
    match z with
    | 114 => [(0, 3, 0)]
    | 115 => [(0, 2, 0)]
    | 116 => [(0, 1, 0)]
    | _ => []
  | 47 =>
    match z with
    | 112 => [(0, 4, 0)]
    | 113 => [(0, 3, 0)]
    | 114 => [(0, 2, 0)]
    | 115 => [(0, 1, 0)]
    | _ => []
  | 48 =>
    match z with
    | 110 => [(0, 5, 0)]
    | 111 => [(0, 4, 0)]
    | 112 => [(0, 3, 0)]
    | 113 => [(0, 2, 0)]
    | 114 => [(0, 1, 0)]
    | _ => []
  | 49 =>
    match z with
    | 108 => [(0, 6, 0)]
    | 109 => [(0, 5, 0)]
    | 110 => [(0, 4, 0)]
    | 111 => [(0, 3, 0)]
    | 112 => [(0, 2, 0)]
    | 113 => [(0, 1, 0)]
    | _ => []
  | 50 =>
    match z with
    | 107 => [(0, 6, 0)]
    | 108 => [(0, 5, 0)]
    | 109 => [(0, 4, 0)]
    | 110 => [(0, 3, 0)]
    | 111 => [(0, 2, 0)]
    | 112 => [(0, 1, 0)]
    | _ => []
  | 51 =>
    match z with
    | 106 => [(0, 6, 0)]
    | 107 => [(0, 5, 0)]
    | 108 => [(0, 4, 0)]
    | 109 => [(0, 3, 0)]
    | 110 => [(0, 2, 0)]
    | 111 => [(0, 1, 0)]
    | _ => []
  | 52 =>
    match z with
    | 104 => [(0, 7, 0)]
    | 105 => [(0, 6, 0)]
    | 106 => [(0, 5, 0)]
    | 107 => [(0, 4, 0)]
    | 108 => [(0, 3, 0)]
    | 109 => [(0, 2, 0)]
    | 110 => [(0, 1, 0)]
    | _ => []
  | 53 =>
    match z with
    | 103 => [(0, 7, 0)]
    | 104 => [(0, 6, 0)]
    | 105 => [(0, 5, 0)]
    | 106 => [(0, 4, 0)]
    | 107 => [(0, 3, 0)]
    | 108 => [(0, 2, 0)]
    | 109 => [(0, 1, 0)]
    | _ => []
  | 54 =>
    match z with
    | 102 => [(0, 7, 0)]
    | 103 => [(0, 6, 0)]
    | 104 => [(0, 5, 0)]
    | 105 => [(0, 4, 0)]
    | 106 => [(0, 3, 0)]
    | 107 => [(0, 2, 0)]
    | 108 => [(0, 1, 0)]
    | _ => []
  | 55 =>
    match z with
    | 100 => [(3, 9, 0)]
    | 101 => [(0, 7, 0)]
    | 102 => [(0, 6, 0)]
    | 103 => [(0, 5, 0)]
    | 104 => [(0, 4, 0)]
    | 105 => [(0, 3, 0)]
    | 106 => [(0, 2, 0)]
    | 107 => [(0, 1, 0)]
    | _ => []
  | 56 =>
    match z with
    | 99 => [(3, 9, 0)]
    | 100 => [(0, 7, 0)]
    | 101 => [(0, 6, 0)]
    | 102 => [(0, 5, 0)]
    | 103 => [(0, 4, 0)]
    | 104 => [(0, 3, 0)]
    | 105 => [(0, 2, 0)]
    | 106 => [(0, 1, 0)]
    | _ => []
  | 57 =>
    match z with
    | 98 => [(3, 9, 0)]
    | 99 => [(0, 7, 0)]
    | 100 => [(0, 6, 0)]
    | 101 => [(0, 5, 0)]
    | 102 => [(0, 4, 0)]
    | 103 => [(0, 3, 0)]
    | 104 => [(0, 2, 0)]
    | 105 => [(0, 1, 0)]
    | _ => []
  | 58 =>
    match z with
    | 96 => [(6, 11, 0)]
    | 97 => [(3, 9, 0)]
    | 98 => [(0, 7, 0)]
    | 99 => [(0, 6, 0)]
    | 100 => [(0, 5, 0)]
    | 101 => [(0, 4, 0)]
    | 102 => [(0, 3, 0)]
    | 103 => [(0, 2, 0)]
    | 104 => [(0, 1, 0)]
    | _ => []
  | 59 =>
    match z with
    | 95 => [(6, 11, 0)]
    | 96 => [(3, 9, 0)]
    | 97 => [(0, 7, 0)]
    | 98 => [(0, 6, 0)]
    | 99 => [(0, 5, 0)]
    | 100 => [(0, 4, 0)]
    | 101 => [(0, 3, 0)]
    | 102 => [(0, 2, 0)]
    | 103 => [(0, 1, 0)]
    | _ => []
  | 60 =>
    match z with
    | 94 => [(6, 11, 0)]
    | 95 => [(3, 9, 0)]
    | 96 => [(0, 7, 0)]
    | 97 => [(0, 6, 0)]
    | 98 => [(0, 5, 0)]
    | 99 => [(0, 4, 0)]
    | 100 => [(0, 3, 0)]
    | 101 => [(0, 2, 0)]
    | 102 => [(0, 1, 0)]
    | _ => []
  | 61 =>
    match z with
    | 92 => [(9, 13, 0)]
    | 93 => [(6, 11, 0)]
    | 94 => [(3, 9, 0)]
    | 95 => [(0, 7, 0)]
    | 96 => [(0, 6, 0)]
    | 97 => [(0, 5, 0)]
    | 98 => [(0, 4, 0)]
    | 99 => [(0, 3, 0)]
    | 100 => [(0, 2, 0)]
    | 101 => [(0, 1, 0)]
    | _ => []
  | 62 =>
    match z with
    | 91 => [(9, 13, 0)]
    | 92 => [(6, 11, 0)]
    | 93 => [(3, 9, 0)]
    | 94 => [(0, 7, 0)]
    | 95 => [(0, 6, 0)]
    | 96 => [(0, 5, 0)]
    | 97 => [(0, 4, 0)]
    | 98 => [(0, 3, 0)]
    | 99 => [(0, 2, 0)]
    | 100 => [(0, 1, 0)]
    | _ => []
  | 63 =>
    match z with
    | 90 => [(9, 13, 0)]
    | 91 => [(6, 11, 0)]
    | 92 => [(3, 9, 0)]
    | 93 => [(0, 7, 0)]
    | 94 => [(0, 6, 0)]
    | 95 => [(0, 5, 0)]
    | 96 => [(0, 4, 0)]
    | 97 => [(0, 3, 0)]
    | 98 => [(0, 2, 0)]
    | 99 => [(0, 1, 0)]
    | _ => []
  | 64 =>
    match z with
    | 88 => [(12, 15, 0)]
    | 89 => [(9, 13, 0)]
    | 90 => [(6, 11, 0)]
    | 91 => [(3, 9, 0)]
    | 92 => [(0, 7, 0)]
    | 93 => [(0, 6, 0)]
    | 94 => [(0, 5, 0)]
    | 95 => [(0, 4, 0)]
    | 96 => [(0, 3, 0)]
    | 97 => [(0, 2, 0)]
    | 98 => [(0, 1, 0)]
    | _ => []
  | 65 =>
    match z with
    | 87 => [(12, 15, 0)]
    | 88 => [(9, 13, 0)]
    | 89 => [(6, 11, 0)]
    | 90 => [(3, 9, 0)]
    | 91 => [(0, 7, 0)]
    | 92 => [(0, 6, 0)]
    | 93 => [(0, 5, 0)]
    | 94 => [(0, 4, 0)]
    | 95 => [(0, 3, 0)]
    | 96 => [(0, 2, 0)]
    | 97 => [(0, 1, 0)]
    | _ => []
  | 66 =>
    match z with
    | 86 => [(12, 15, 0)]
    | 87 => [(9, 13, 0)]
    | 88 => [(6, 11, 0)]
    | 89 => [(3, 9, 0)]
    | 90 => [(0, 7, 0)]
    | 91 => [(0, 6, 0)]
    | 92 => [(0, 5, 0)]
    | 93 => [(0, 4, 0)]
    | 94 => [(0, 3, 0)]
    | 95 => [(0, 2, 0)]
    | 96 => [(0, 1, 0)]
    | _ => []
  | 67 =>
    match z with
    | 84 => [(15, 17, 0)]
    | 85 => [(12, 15, 0)]
    | 86 => [(9, 13, 0)]
    | 87 => [(6, 11, 0)]
    | 88 => [(3, 9, 0)]
    | 89 => [(0, 7, 0)]
    | 90 => [(0, 6, 0)]
    | 91 => [(0, 5, 0)]
    | 92 => [(0, 4, 0)]
    | 93 => [(0, 3, 0)]
    | 94 => [(0, 2, 0)]
    | 95 => [(0, 1, 0)]
    | _ => []
  | 68 =>
    match z with
    | 83 => [(15, 17, 0)]
    | 84 => [(12, 15, 0)]
    | 85 => [(9, 13, 0)]
    | 86 => [(6, 11, 0)]
    | 87 => [(3, 9, 0)]
    | 88 => [(0, 7, 0)]
    | 89 => [(0, 6, 0)]
    | 90 => [(0, 5, 0)]
    | 91 => [(0, 4, 0)]
    | 92 => [(0, 3, 0)]
    | 93 => [(0, 2, 0)]
    | 94 => [(0, 1, 0)]
    | _ => []
  | 69 =>
    match z with
    | 82 => [(15, 17, 0)]
    | 83 => [(12, 15, 0)]
    | 84 => [(9, 13, 0)]
    | 85 => [(6, 11, 0)]
    | 86 => [(3, 9, 0)]
    | 87 => [(0, 7, 0)]
    | 88 => [(0, 6, 0)]
    | 89 => [(0, 5, 0)]
    | 90 => [(0, 4, 0)]
    | 91 => [(0, 3, 0)]
    | 92 => [(0, 2, 0)]
    | 93 => [(0, 1, 0)]
    | _ => []
  | 70 =>
    match z with
    | 80 => [(18, 19, 0)]
    | 81 => [(15, 17, 0)]
    | 82 => [(12, 15, 0)]
    | 83 => [(9, 13, 0)]
    | 84 => [(6, 11, 0)]
    | 85 => [(3, 9, 0)]
    | 86 => [(0, 7, 0)]
    | 87 => [(0, 6, 0)]
    | 88 => [(0, 5, 0)]
    | 89 => [(0, 4, 0)]
    | 90 => [(0, 3, 0)]
    | 91 => [(0, 2, 0)]
    | 92 => [(0, 1, 0)]
    | _ => []
  | 71 =>
    match z with
    | 79 => [(18, 19, 0)]
    | 80 => [(15, 17, 0)]
    | 81 => [(12, 15, 0)]
    | 82 => [(9, 13, 0)]
    | 83 => [(6, 11, 0)]
    | 84 => [(3, 9, 0)]
    | 85 => [(0, 7, 0)]
    | 86 => [(0, 6, 0)]
    | 87 => [(0, 5, 0)]
    | 88 => [(0, 4, 0)]
    | 89 => [(0, 3, 0)]
    | 90 => [(0, 2, 0)]
    | 91 => [(0, 1, 0)]
    | _ => []
  | 72 =>
    match z with
    | 78 => [(18, 19, 0)]
    | 79 => [(15, 17, 0)]
    | 80 => [(12, 15, 0)]
    | 81 => [(9, 13, 0)]
    | 82 => [(6, 11, 0)]
    | 83 => [(3, 9, 0)]
    | 84 => [(0, 7, 0)]
    | 85 => [(0, 6, 0)]
    | 86 => [(0, 5, 0)]
    | 87 => [(0, 4, 0)]
    | 88 => [(0, 3, 0)]
    | 89 => [(0, 2, 0)]
    | 90 => [(0, 1, 0)]
    | _ => []
  | 73 =>
    match z with
    | 77 => [(18, 19, 0)]
    | 78 => [(15, 17, 0)]
    | 79 => [(12, 15, 0)]
    | 80 => [(9, 13, 0)]
    | 81 => [(6, 11, 0)]
    | 82 => [(3, 9, 0)]
    | 83 => [(0, 7, 0)]
    | 84 => [(0, 6, 0)]
    | 85 => [(0, 5, 0)]
    | 86 => [(0, 4, 0)]
    | 87 => [(0, 3, 0)]
    | 88 => [(0, 2, 0)]
    | 89 => [(0, 1, 0)]
    | _ => []
  | 74 =>
    match z with
    | 76 => [(18, 19, 0)]
    | 77 => [(15, 17, 0)]
    | 78 => [(12, 15, 0)]
    | 79 => [(9, 13, 0)]
    | 80 => [(6, 11, 0)]
    | 81 => [(3, 9, 0)]
    | 82 => [(0, 7, 0)]
    | 83 => [(0, 6, 0)]
    | 84 => [(0, 5, 0)]
    | 85 => [(0, 4, 0)]
    | 86 => [(0, 3, 0)]
    | 87 => [(0, 2, 0)]
    | 88 => [(0, 1, 0)]
    | _ => []
  | 75 =>
    match z with
    | 75 => [(18, 19, 1)]
    | 76 => [(15, 17, 0)]
    | 77 => [(12, 15, 0)]
    | 78 => [(9, 13, 0)]
    | 79 => [(6, 11, 0)]
    | 80 => [(3, 9, 0)]
    | 81 => [(0, 7, 0)]
    | 82 => [(0, 6, 0)]
    | 83 => [(0, 5, 0)]
    | 84 => [(0, 4, 0)]
    | 85 => [(0, 3, 0)]
    | 86 => [(0, 2, 0)]
    | 87 => [(0, 1, 0)]
    | _ => []
  | 76 =>
    match z with
    | 74 => [(18, 19, 2)]
    | 75 => [(15, 17, 0)]
    | 76 => [(12, 15, 0)]
    | 77 => [(9, 13, 0)]
    | 78 => [(6, 11, 0)]
    | 79 => [(3, 9, 0)]
    | 80 => [(0, 7, 0)]
    | 81 => [(0, 6, 0)]
    | 82 => [(0, 5, 0)]
    | 83 => [(0, 4, 0)]
    | 84 => [(0, 3, 0)]
    | 85 => [(0, 2, 0)]
    | 86 => [(0, 1, 0)]
    | _ => []
  | 77 =>
    match z with
    | 73 => [(18, 19, 3)]
    | 74 => [(15, 17, 0)]
    | 75 => [(12, 15, 0)]
    | 76 => [(9, 13, 0)]
    | 77 => [(6, 11, 0)]
    | 78 => [(3, 9, 0)]
    | 79 => [(0, 7, 0)]
    | 80 => [(0, 6, 0)]
    | 81 => [(0, 5, 0)]
    | 82 => [(0, 4, 0)]
    | 83 => [(0, 3, 0)]
    | 84 => [(0, 2, 0)]
    | 85 => [(0, 1, 0)]
    | _ => []
  | 78 =>
    match z with
    | 72 => [(18, 19, 4)]
    | 73 => [(15, 17, 1)]
    | 74 => [(12, 15, 0)]
    | 75 => [(9, 13, 0)]
    | 76 => [(6, 11, 0)]
    | 77 => [(3, 9, 0)]
    | 78 => [(0, 7, 0)]
    | 79 => [(0, 6, 0)]
    | 80 => [(0, 5, 0)]
    | 81 => [(0, 4, 0)]
    | 82 => [(0, 3, 0)]
    | 83 => [(0, 2, 0)]
    | 84 => [(0, 1, 0)]
    | _ => []
  | 79 =>
    match z with
    | 71 => [(18, 19, 5)]
    | 72 => [(15, 17, 2)]
    | 73 => [(12, 15, 0)]
    | 74 => [(9, 13, 0)]
    | 75 => [(6, 11, 0)]
    | 76 => [(3, 9, 0)]
    | 77 => [(0, 7, 0)]
    | 78 => [(0, 6, 0)]
    | 79 => [(0, 5, 0)]
    | 80 => [(0, 4, 0)]
    | 81 => [(0, 3, 0)]
    | 82 => [(0, 2, 0)]
    | 83 => [(0, 1, 0)]
    | _ => []
  | 80 =>
    match z with
    | 70 => [(18, 19, 6)]
    | 71 => [(15, 17, 3)]
    | 72 => [(12, 15, 0)]
    | 73 => [(9, 13, 0)]
    | 74 => [(6, 11, 0)]
    | 75 => [(3, 9, 0)]
    | 76 => [(0, 7, 0)]
    | 77 => [(0, 6, 0)]
    | 78 => [(0, 5, 0)]
    | 79 => [(0, 4, 0)]
    | 80 => [(0, 3, 0)]
    | 81 => [(0, 2, 0)]
    | 82 => [(0, 1, 0)]
    | _ => []
  | 81 =>
    match z with
    | 69 => [(18, 19, 7)]
    | 70 => [(15, 17, 4)]
    | 71 => [(12, 15, 1)]
    | 72 => [(9, 13, 0)]
    | 73 => [(6, 11, 0)]
    | 74 => [(3, 9, 0)]
    | 75 => [(0, 7, 0)]
    | 76 => [(0, 6, 0)]
    | 77 => [(0, 5, 0)]
    | 78 => [(0, 4, 0)]
    | 79 => [(0, 3, 0)]
    | 80 => [(0, 2, 0)]
    | 81 => [(0, 1, 0)]
    | _ => []
  | 82 =>
    match z with
    | 68 => [(18, 19, 8)]
    | 69 => [(15, 17, 5)]
    | 70 => [(12, 15, 2)]
    | 71 => [(9, 13, 0)]
    | 72 => [(6, 11, 0)]
    | 73 => [(3, 9, 0)]
    | 74 => [(0, 7, 0)]
    | 75 => [(0, 6, 0)]
    | 76 => [(0, 5, 0)]
    | 77 => [(0, 4, 0)]
    | 78 => [(0, 3, 0)]
    | 79 => [(0, 2, 0)]
    | 80 => [(0, 1, 0)]
    | _ => []
  | 83 =>
    match z with
    | 67 => [(18, 19, 9)]
    | 68 => [(15, 17, 6)]
    | 69 => [(12, 15, 3)]
    | 70 => [(9, 13, 0)]
    | 71 => [(6, 11, 0)]
    | 72 => [(3, 9, 0)]
    | 73 => [(0, 7, 0)]
    | 74 => [(0, 6, 0)]
    | 75 => [(0, 5, 0)]
    | 76 => [(0, 4, 0)]
    | 77 => [(0, 3, 0)]
    | 78 => [(0, 2, 0)]
    | 79 => [(0, 1, 0)]
    | _ => []
  | 84 =>
    match z with
    | 66 => [(18, 19, 10)]
    | 67 => [(15, 17, 7)]
    | 68 => [(12, 15, 4)]
    | 69 => [(9, 13, 1)]
    | 70 => [(6, 11, 0)]
    | 71 => [(3, 9, 0)]
    | 72 => [(0, 7, 0)]
    | 73 => [(0, 6, 0)]
    | 74 => [(0, 5, 0)]
    | 75 => [(0, 4, 0)]
    | 76 => [(0, 3, 0)]
    | 77 => [(0, 2, 0)]
    | 78 => [(0, 1, 0)]
    | _ => []
  | 85 =>
    match z with
    | 65 => [(18, 19, 11)]
    | 66 => [(15, 17, 8)]
    | 67 => [(12, 15, 5)]
    | 68 => [(9, 13, 2)]
    | 69 => [(6, 11, 0)]
    | 70 => [(3, 9, 0)]
    | 71 => [(0, 7, 0)]
    | 72 => [(0, 6, 0)]
    | 73 => [(0, 5, 0)]
    | 74 => [(0, 4, 0)]
    | 75 => [(0, 3, 0)]
    | 76 => [(0, 2, 0)]
    | 77 => [(0, 1, 0)]
    | _ => []
  | 86 =>
    match z with
    | 64 => [(18, 19, 12)]
    | 65 => [(15, 17, 9)]
    | 66 => [(12, 15, 6)]
    | 67 => [(9, 13, 3)]
    | 68 => [(6, 11, 0)]
    | 69 => [(3, 9, 0)]
    | 70 => [(0, 7, 0)]
    | 71 => [(0, 6, 0)]
    | 72 => [(0, 5, 0)]
    | 73 => [(0, 4, 0)]
    | 74 => [(0, 3, 0)]
    | 75 => [(0, 2, 0)]
    | 76 => [(0, 1, 0)]
    | _ => []
  | 87 =>
    match z with
    | 63 => [(18, 19, 13)]
    | 64 => [(15, 17, 10)]
    | 65 => [(12, 15, 7)]
    | 66 => [(9, 13, 4)]
    | 67 => [(6, 11, 1)]
    | 68 => [(3, 9, 0)]
    | 69 => [(0, 7, 0)]
    | 70 => [(0, 6, 0)]
    | 71 => [(0, 5, 0)]
    | 72 => [(0, 4, 0)]
    | 73 => [(0, 3, 0)]
    | 74 => [(0, 2, 0)]
    | 75 => [(0, 1, 0)]
    | _ => []
  | 88 =>
    match z with
    | 62 => [(18, 19, 14)]
    | 63 => [(15, 17, 11)]
    | 64 => [(12, 15, 8)]
    | 65 => [(9, 13, 5)]
    | 66 => [(6, 11, 2)]
    | 67 => [(3, 9, 0)]
    | 68 => [(0, 7, 0)]
    | 69 => [(0, 6, 0)]
    | 70 => [(0, 5, 0)]
    | 71 => [(0, 4, 0)]
    | 72 => [(0, 3, 0)]
    | 73 => [(0, 2, 0)]
    | 74 => [(0, 1, 0)]
    | _ => []
  | 89 =>
    match z with
    | 61 => [(18, 19, 15)]
    | 62 => [(15, 17, 12)]
    | 63 => [(12, 15, 9)]
    | 64 => [(9, 13, 6)]
    | 65 => [(6, 11, 3)]
    | 66 => [(3, 9, 0)]
    | 67 => [(0, 7, 0)]
    | 68 => [(0, 6, 0)]
    | 69 => [(0, 5, 0)]
    | 70 => [(0, 4, 0)]
    | 71 => [(0, 3, 0)]
    | 72 => [(0, 2, 0)]
    | 73 => [(0, 1, 0)]
    | _ => []
  | 90 =>
    match z with
    | 60 => [(18, 19, 16)]
    | 61 => [(15, 17, 13)]
    | 62 => [(12, 15, 10)]
    | 63 => [(9, 13, 7)]
    | 64 => [(6, 11, 4)]
    | 65 => [(3, 9, 1)]
    | 66 => [(0, 7, 0)]
    | 67 => [(0, 6, 0)]
    | 68 => [(0, 5, 0)]
    | 69 => [(0, 4, 0)]
    | 70 => [(0, 3, 0)]
    | 71 => [(0, 2, 0)]
    | 72 => [(0, 1, 0)]
    | _ => []
  | 91 =>
    match z with
    | 59 => [(18, 19, 17)]
    | 60 => [(15, 17, 14)]
    | 61 => [(12, 15, 11)]
    | 62 => [(9, 13, 8)]
    | 63 => [(6, 11, 5)]
    | 64 => [(3, 9, 2)]
    | 65 => [(0, 7, 0)]
    | 66 => [(0, 6, 0)]
    | 67 => [(0, 5, 0)]
    | 68 => [(0, 4, 0)]
    | 69 => [(0, 3, 0)]
    | 70 => [(0, 2, 0)]
    | 71 => [(0, 1, 0)]
    | _ => []
  | 92 =>
    match z with
    | 58 => [(18, 19, 18)]
    | 59 => [(15, 17, 15)]
    | 60 => [(12, 15, 12)]
    | 61 => [(9, 13, 9)]
    | 62 => [(6, 11, 6)]
    | 63 => [(3, 9, 3)]
    | 64 => [(0, 7, 0)]
    | 65 => [(0, 6, 0)]
    | 66 => [(0, 5, 0)]
    | 67 => [(0, 4, 0)]
    | 68 => [(0, 3, 0)]
    | 69 => [(0, 2, 0)]
    | 70 => [(0, 1, 0)]
    | _ => []
  | 93 =>
    match z with
    | 57 => [(18, 19, 19)]
    | 58 => [(15, 17, 16)]
    | 59 => [(12, 15, 13)]
    | 60 => [(9, 13, 10)]
    | 61 => [(6, 11, 7)]
    | 62 => [(3, 9, 4)]
    | 63 => [(0, 7, 1)]
    | 64 => [(0, 6, 0)]
    | 65 => [(0, 5, 0)]
    | 66 => [(0, 4, 0)]
    | 67 => [(0, 3, 0)]
    | 68 => [(0, 2, 0)]
    | 69 => [(0, 1, 0)]
    | _ => []
  | 94 =>
    match z with
    | 56 => [(18, 19, 20)]
    | 57 => [(15, 17, 17)]
    | 58 => [(12, 15, 14)]
    | 59 => [(9, 13, 11)]
    | 60 => [(6, 11, 8)]
    | 61 => [(3, 9, 5)]
    | 62 => [(0, 7, 2)]
    | 63 => [(0, 6, 0)]
    | 64 => [(0, 5, 0)]
    | 65 => [(0, 4, 0)]
    | 66 => [(0, 3, 0)]
    | 67 => [(0, 2, 0)]
    | 68 => [(0, 1, 0)]
    | _ => []
  | 95 =>
    match z with
    | 55 => [(18, 19, 21)]
    | 56 => [(15, 17, 18)]
    | 57 => [(12, 15, 15)]
    | 58 => [(9, 13, 12)]
    | 59 => [(6, 11, 9)]
    | 60 => [(3, 9, 6)]
    | 61 => [(0, 7, 3)]
    | 62 => [(0, 6, 0)]
    | 63 => [(0, 5, 0)]
    | 64 => [(0, 4, 0)]
    | 65 => [(0, 3, 0)]
    | 66 => [(0, 2, 0)]
    | 67 => [(0, 1, 0)]
    | _ => []
  | 96 =>
    match z with
    | 54 => [(18, 19, 22)]
    | 55 => [(15, 17, 19)]
    | 56 => [(12, 15, 16)]
    | 57 => [(9, 13, 13)]
    | 58 => [(6, 11, 10)]
    | 59 => [(3, 9, 7)]
    | 60 => [(0, 7, 4)]
    | 61 => [(0, 6, 1)]
    | 62 => [(0, 5, 0)]
    | 63 => [(0, 4, 0)]
    | 64 => [(0, 3, 0)]
    | 65 => [(0, 2, 0)]
    | 66 => [(0, 1, 0)]
    | _ => []
  | 97 =>
    match z with
    | 53 => [(18, 19, 23)]
    | 54 => [(15, 17, 20)]
    | 55 => [(12, 15, 17)]
    | 56 => [(9, 13, 14)]
    | 57 => [(6, 11, 11)]
    | 58 => [(3, 9, 8)]
    | 59 => [(0, 7, 5)]
    | 60 => [(0, 6, 2)]
    | 61 => [(0, 5, 0)]
    | 62 => [(0, 4, 0)]
    | 63 => [(0, 3, 0)]
    | 64 => [(0, 2, 0)]
    | 65 => [(0, 1, 0)]
    | _ => []
  | 98 =>
    match z with
    | 52 => [(18, 19, 24)]
    | 53 => [(15, 17, 21)]
    | 54 => [(12, 15, 18)]
    | 55 => [(9, 13, 15)]
    | 56 => [(6, 11, 12)]
    | 57 => [(3, 9, 9)]
    | 58 => [(0, 7, 6)]
    | 59 => [(0, 6, 3)]
    | 60 => [(0, 5, 0)]
    | 61 => [(0, 4, 0)]
    | 62 => [(0, 3, 0)]
    | 63 => [(0, 2, 0)]
    | 64 => [(0, 1, 0)]
    | _ => []
  | 99 =>
    match z with
    | 51 => [(18, 19, 25)]
    | 52 => [(15, 17, 22)]
    | 53 => [(12, 15, 19)]
    | 54 => [(9, 13, 16)]
    | 55 => [(6, 11, 13)]
    | 56 => [(3, 9, 10)]
    | 57 => [(0, 7, 7)]
    | 58 => [(0, 6, 4)]
    | 59 => [(0, 5, 1)]
    | 60 => [(0, 4, 0)]
    | 61 => [(0, 3, 0)]
    | 62 => [(0, 2, 0)]
    | 63 => [(0, 1, 0)]
    | _ => []
  | 100 =>
    match z with
    | 50 => [(18, 19, 26)]
    | 51 => [(15, 17, 23)]
    | 52 => [(12, 15, 20)]
    | 53 => [(9, 13, 17)]
    | 54 => [(6, 11, 14)]
    | 55 => [(3, 9, 11)]
    | 56 => [(0, 7, 8)]
    | 57 => [(0, 6, 5)]
    | 58 => [(0, 5, 2)]
    | 59 => [(0, 4, 0)]
    | 60 => [(0, 3, 0)]
    | 61 => [(0, 2, 0)]
    | 62 => [(0, 1, 0)]
    | _ => []
  | 101 =>
    match z with
    | 50 => [(15, 17, 24)]
    | 51 => [(12, 15, 21)]
    | 52 => [(9, 13, 18)]
    | 53 => [(6, 11, 15)]
    | 54 => [(3, 9, 12)]
    | 55 => [(0, 7, 9)]
    | 56 => [(0, 6, 6)]
    | 57 => [(0, 5, 3)]
    | 58 => [(0, 4, 0)]
    | 59 => [(0, 3, 0)]
    | 60 => [(0, 2, 0)]
    | 61 => [(0, 1, 0)]
    | _ => []
  | 102 =>
    match z with
    | 49 => [(15, 17, 25)]
    | 50 => [(12, 15, 22)]
    | 51 => [(9, 13, 19)]
    | 52 => [(6, 11, 16)]
    | 53 => [(3, 9, 13)]
    | 54 => [(0, 7, 10)]
    | 55 => [(0, 6, 7)]
    | 56 => [(0, 5, 4)]
    | 57 => [(0, 4, 1)]
    | 58 => [(0, 3, 0)]
    | 59 => [(0, 2, 0)]
    | 60 => [(0, 1, 0)]
    | _ => []
  | 103 =>
    match z with
    | 49 => [(12, 15, 23)]
    | 50 => [(9, 13, 20)]
    | 51 => [(6, 11, 17)]
    | 52 => [(3, 9, 14)]
    | 53 => [(0, 7, 11)]
    | 54 => [(0, 6, 8)]
    | 55 => [(0, 5, 5)]
    | 56 => [(0, 4, 2)]
    | 57 => [(0, 3, 0)]
    | 58 => [(0, 2, 0)]
    | 59 => [(0, 1, 0)]
    | _ => []
  | 104 =>
    match z with
    | 48 => [(12, 15, 24)]
    | 49 => [(9, 13, 21)]
    | 50 => [(6, 11, 18)]
    | 51 => [(3, 9, 15)]
    | 52 => [(0, 7, 12)]
    | 53 => [(0, 6, 9)]
    | 54 => [(0, 5, 6)]
    | 55 => [(0, 4, 3)]
    | 56 => [(0, 3, 0)]
    | 57 => [(0, 2, 0)]
    | 58 => [(0, 1, 0)]
    | _ => []
  | 105 =>
    match z with
    | 48 => [(9, 13, 22)]
    | 49 => [(6, 11, 19)]
    | 50 => [(3, 9, 16)]
    | 51 => [(0, 7, 13)]
    | 52 => [(0, 6, 10)]
    | 53 => [(0, 5, 7)]
    | 54 => [(0, 4, 4)]
    | 55 => [(0, 3, 1)]
    | 56 => [(0, 2, 0)]
    | 57 => [(0, 1, 0)]
    | _ => []
  | 106 =>
    match z with
    | 47 => [(9, 13, 23)]
    | 48 => [(6, 11, 20)]
    | 49 => [(3, 9, 17)]
    | 50 => [(0, 7, 14)]
    | 51 => [(0, 6, 11)]
    | 52 => [(0, 5, 8)]
    | 53 => [(0, 4, 5)]
    | 54 => [(0, 3, 2)]
    | 55 => [(0, 2, 0)]
    | 56 => [(0, 1, 0)]
    | _ => []
  | 107 =>
    match z with
    | 47 => [(6, 11, 21)]
    | 48 => [(3, 9, 18)]
    | 49 => [(0, 7, 15)]
    | 50 => [(0, 6, 12)]
    | 51 => [(0, 5, 9)]
    | 52 => [(0, 4, 6)]
    | 53 => [(0, 3, 3)]
    | 54 => [(0, 2, 0)]
    | 55 => [(0, 1, 0)]
    | _ => []
  | 108 =>
    match z with
    | 46 => [(6, 11, 22)]
    | 47 => [(3, 9, 19)]
    | 48 => [(0, 7, 16)]
    | 49 => [(0, 6, 13)]
    | 50 => [(0, 5, 10)]
    | 51 => [(0, 4, 7)]
    | 52 => [(0, 3, 4)]
    | 53 => [(0, 2, 1)]
    | 54 => [(0, 1, 0)]
    | _ => []
  | 109 =>
    match z with
    | 46 => [(3, 9, 20)]
    | 47 => [(0, 7, 17)]
    | 48 => [(0, 6, 14)]
    | 49 => [(0, 5, 11)]
    | 50 => [(0, 4, 8)]
    | 51 => [(0, 3, 5)]
    | 52 => [(0, 2, 2)]
    | 53 => [(0, 1, 0)]
    | _ => []
  | 110 =>
    match z with
    | 45 => [(3, 9, 21)]
    | 46 => [(0, 7, 18)]
    | 47 => [(0, 6, 15)]
    | 48 => [(0, 5, 12)]
    | 49 => [(0, 4, 9)]
    | 50 => [(0, 3, 6)]
    | 51 => [(0, 2, 3)]
    | 52 => [(0, 1, 0)]
    | _ => []
  | 111 =>
    match z with
    | 45 => [(0, 7, 19)]
    | 46 => [(0, 6, 16)]
    | 47 => [(0, 5, 13)]
    | 48 => [(0, 4, 10)]
    | 49 => [(0, 3, 7)]
    | 50 => [(0, 2, 4)]
    | 51 => [(0, 1, 1)]
    | _ => []
  | 112 =>
    match z with
    | 44 => [(0, 7, 20)]
    | 45 => [(0, 6, 17)]
    | 46 => [(0, 5, 14)]
    | 47 => [(0, 4, 11)]
    | 48 => [(0, 3, 8)]
    | 49 => [(0, 2, 5)]
    | 50 => [(0, 1, 2)]
    | _ => []
  | 113 =>
    match z with
    | 44 => [(0, 6, 18)]
    | 45 => [(0, 5, 15)]
    | 46 => [(0, 4, 12)]
    | 47 => [(0, 3, 9)]
    | 48 => [(0, 2, 6)]
    | 49 => [(0, 1, 3)]
    | _ => []
  | 114 =>
    match z with
    | 43 => [(0, 6, 19)]
    | 44 => [(0, 5, 16)]
    | 45 => [(0, 4, 13)]
    | 46 => [(0, 3, 10)]
    | 47 => [(0, 2, 7)]
    | 48 => [(0, 1, 4)]
    | _ => []
  | 115 =>
    match z with
    | 43 => [(0, 5, 17)]
    | 44 => [(0, 4, 14)]
    | 45 => [(0, 3, 11)]
    | 46 => [(0, 2, 8)]
    | 47 => [(0, 1, 5)]
    | _ => []
  | 116 =>
    match z with
    | 43 => [(0, 4, 15)]
    | 44 => [(0, 3, 12)]
    | 45 => [(0, 2, 9)]
    | 46 => [(0, 1, 6)]
    | _ => []
  | 117 =>
    match z with
    | 43 => [(0, 3, 13)]
    | 44 => [(0, 2, 10)]
    | 45 => [(0, 1, 7)]
    | _ => []
  | 118 =>
    match z with
    | 43 => [(0, 2, 11)]
    | 44 => [(0, 1, 8)]
    | _ => []
  | 119 => if z = 43 then [(0, 1, 9)] else []
  | _ => []

def cut (t z : ℕ) := (0, top 129 120 49 425 t z)
def parents := parentMulti 129 120 49 425 shape extra
def grade (t : ℕ) :=
  balanced (fastMulti 129 120 49 425 shape extra t) 0 249 8 * (H + 1 - t)

private theorem balanced_cost (f : ℕ → ℕ) (n : ℕ) (h : n ≤ 2 ^ 8) :
    ∑ i ∈ range n, f i = balanced f 0 n 8 := by
  simp [SecondOrderPrimeFieldCuts.balanced_eq f 8 0 n h]

theorem rows_eq_sum :
    GradeDependentCertificate.rowSlots 129 120 49 shape 424 H cut parents =
      ∑ t ∈ range 425, grade t := by
  unfold GradeDependentCertificate.rowSlots grade
  refine sum_congr rfl fun t _ => congrArg (· * (H + 1 - t)) ?_
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ (by norm_num)]
  exact sum_congr rfl fun z _ => block_cost_multi 129 120 49 425 shape triangle_shape extra t z

theorem chunk_step {g : ℕ → ℕ} {a b c x y : ℕ} (hab : a + b = c) (hb : b ≤ 2 ^ 8)
    (hx : ∑ i ∈ range a, g i = x) (hy : balanced g a b 8 = y) :
    ∑ i ∈ range c, g i = x + y := by
  subst hab
  rw [sum_range_add, ← SecondOrderPrimeFieldCuts.balanced_eq g 8 a b hb, hx, hy]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : balanced grade 0 10 8 = 483310839 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : balanced grade 10 10 8 = 2691001764 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : balanced grade 20 10 8 = 6377340189 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : balanced grade 30 10 8 = 11001576114 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : balanced grade 40 10 8 = 16030936701 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : balanced grade 50 10 8 = 20780049293 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : balanced grade 60 10 8 = 24302453680 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : balanced grade 70 10 8 = 26483823942 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : balanced grade 80 10 8 = 26779357149 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : balanced grade 90 10 8 = 25453163449 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : balanced grade 100 10 8 = 23086123265 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : balanced grade 110 10 8 = 20069473223 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : balanced grade 120 10 8 = 16674783790 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : balanced grade 130 10 8 = 13471922618 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : balanced grade 140 10 8 = 10635229327 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : balanced grade 150 10 8 = 8164093930 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : balanced grade 160 10 8 = 6056499455 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : balanced grade 170 10 8 = 4301958342 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : balanced grade 180 10 8 = 2885218635 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : balanced grade 190 10 8 = 1790901260 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : balanced grade 200 10 8 = 1002754234 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk21 : balanced grade 210 10 8 = 487705572 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk22 : balanced grade 220 10 8 = 189233607 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk23 : balanced grade 230 10 8 = 47819834 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk24 : balanced grade 240 10 8 = 4096842 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk25 : balanced grade 250 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk26 : balanced grade 260 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk27 : balanced grade 270 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk28 : balanced grade 280 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk29 : balanced grade 290 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk30 : balanced grade 300 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk31 : balanced grade 310 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk32 : balanced grade 320 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk33 : balanced grade 330 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk34 : balanced grade 340 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk35 : balanced grade 350 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk36 : balanced grade 360 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk37 : balanced grade 370 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk38 : balanced grade 380 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk39 : balanced grade 390 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk40 : balanced grade 400 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk41 : balanced grade 410 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk42 : balanced grade 420 5 8 = 0 := by decide +kernel

theorem rows_total : ∑ t ∈ range 425, grade t = 269250827054 := by
  have h0 := chunk_step (a := 0) (c := 10) (x := 0) rfl (by norm_num) (by simp) chunk0
  have h1 := chunk_step (c := 20) rfl (by norm_num) h0 chunk1
  have h2 := chunk_step (c := 30) rfl (by norm_num) h1 chunk2
  have h3 := chunk_step (c := 40) rfl (by norm_num) h2 chunk3
  have h4 := chunk_step (c := 50) rfl (by norm_num) h3 chunk4
  have h5 := chunk_step (c := 60) rfl (by norm_num) h4 chunk5
  have h6 := chunk_step (c := 70) rfl (by norm_num) h5 chunk6
  have h7 := chunk_step (c := 80) rfl (by norm_num) h6 chunk7
  have h8 := chunk_step (c := 90) rfl (by norm_num) h7 chunk8
  have h9 := chunk_step (c := 100) rfl (by norm_num) h8 chunk9
  have h10 := chunk_step (c := 110) rfl (by norm_num) h9 chunk10
  have h11 := chunk_step (c := 120) rfl (by norm_num) h10 chunk11
  have h12 := chunk_step (c := 130) rfl (by norm_num) h11 chunk12
  have h13 := chunk_step (c := 140) rfl (by norm_num) h12 chunk13
  have h14 := chunk_step (c := 150) rfl (by norm_num) h13 chunk14
  have h15 := chunk_step (c := 160) rfl (by norm_num) h14 chunk15
  have h16 := chunk_step (c := 170) rfl (by norm_num) h15 chunk16
  have h17 := chunk_step (c := 180) rfl (by norm_num) h16 chunk17
  have h18 := chunk_step (c := 190) rfl (by norm_num) h17 chunk18
  have h19 := chunk_step (c := 200) rfl (by norm_num) h18 chunk19
  have h20 := chunk_step (c := 210) rfl (by norm_num) h19 chunk20
  have h21 := chunk_step (c := 220) rfl (by norm_num) h20 chunk21
  have h22 := chunk_step (c := 230) rfl (by norm_num) h21 chunk22
  have h23 := chunk_step (c := 240) rfl (by norm_num) h22 chunk23
  have h24 := chunk_step (c := 250) rfl (by norm_num) h23 chunk24
  have h25 := chunk_step (c := 260) rfl (by norm_num) h24 chunk25
  have h26 := chunk_step (c := 270) rfl (by norm_num) h25 chunk26
  have h27 := chunk_step (c := 280) rfl (by norm_num) h26 chunk27
  have h28 := chunk_step (c := 290) rfl (by norm_num) h27 chunk28
  have h29 := chunk_step (c := 300) rfl (by norm_num) h28 chunk29
  have h30 := chunk_step (c := 310) rfl (by norm_num) h29 chunk30
  have h31 := chunk_step (c := 320) rfl (by norm_num) h30 chunk31
  have h32 := chunk_step (c := 330) rfl (by norm_num) h31 chunk32
  have h33 := chunk_step (c := 340) rfl (by norm_num) h32 chunk33
  have h34 := chunk_step (c := 350) rfl (by norm_num) h33 chunk34
  have h35 := chunk_step (c := 360) rfl (by norm_num) h34 chunk35
  have h36 := chunk_step (c := 370) rfl (by norm_num) h35 chunk36
  have h37 := chunk_step (c := 380) rfl (by norm_num) h36 chunk37
  have h38 := chunk_step (c := 390) rfl (by norm_num) h37 chunk38
  have h39 := chunk_step (c := 400) rfl (by norm_num) h38 chunk39
  have h40 := chunk_step (c := 410) rfl (by norm_num) h39 chunk40
  have h41 := chunk_step (c := 420) rfl (by norm_num) h40 chunk41
  have h42 := chunk_step (c := 425) rfl (by norm_num) h41 chunk42
  rw [h42]

theorem slots9 :
    GradeDependentSlots.budget (67108864 - 1) (129 * A) 49 H shape cap =
      balanced (fun b => balanced (fun t =>
        let q := PositiveJetSlots.width (shape t) t b
        (q * (129 * A - (67108864 - 1) * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t))
          0 (cap b + 1) 9) 0 (49 + 1) 8 := by
  rw [GradeDependentSlots.budget, SecondOrderPrimeFieldCuts.balanced_eq _ 8 0 _ (by norm_num)]
  refine sum_congr rfl fun b _ => ?_
  rw [SecondOrderPrimeFieldCuts.balanced_eq _ 9 0 _ (by norm_num [cap])]
  simp only [Nat.zero_add]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_total :
    GradeDependentSlots.budget (67108864 - 1) (129 * A) 49 H shape cap =
      289105874998106852995 := by
  rw [slots9]
  decide +kernel

theorem counts :
    length30 * GradeDependentCertificate.rowSlots 129 120 49 shape 424 H cut parents <
      GradeDependentSlots.budget (67108864 - 1) (129 * A) 49 H shape cap := by
  rw [rows_eq_sum, rows_total, source_total]
  decide

theorem price_le : price length30 A 67108864 ≤ Rc := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, div_le_iff₀ hA]
  have h : 67108864 * length30 ≤ Rc * A := by decide
  exact_mod_cast h

theorem escape :
    (((length30 - 67108864) / max 1 (2 * H) + 2 : ℕ) : ℚ) ≤
      price length30 A 67108864 := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, le_div_iff₀ hA]
  have h : ((length30 - 67108864) / max 1 (2 * H) + 2) * A ≤ 67108864 * length30 := by
    decide
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem charge_eq : pcostOne Rc H 120 424 49 = 154093168027548104703217603462616144376 := by
  decide +kernel

theorem payment : pcostOne Rc H 120 424 49 ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  rw [charge_eq]
  decide

theorem region_ok : S16L30Region.RegionOK 424 120 := by decide

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget at rate 1/16. -/
theorem recover {F : Type} [Field F] (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (67108864 - 1) 424 < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (67108864 : ℕ) →
      A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) 67108864 z P := by
  have hcap : ∀ b ≤ 49, (67108864 - 1) * cap b ≤ 129 * A := fun _ _ =>
    show (67108864 - 1) * 424 ≤ 129 * A by decide
  obtain ⟨cert, he, hidx⟩ := certificate_with_index (D := 67108864 - 1) (k := 67108864) (H := H)
    (m := 129) (A := A) (W := 120) (ν := 424) (e := 49)
    shape cap cut parents (by decide) (by decide) shape_bound nested
    (fun _ _ _ => le_rfl) le_rfl hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide) counts
  obtain ⟨E, hE, hgood⟩ := S16L30Region.line_onecubic (k := 67108864) (A := A) (Rc := Rc)
    dom u w cert (by norm_num) (by decide) (by decide) hchar he hidx region_ok escape price_le
  exact ⟨E, hE.trans payment, hgood⟩

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error count at rate 1/16. -/
def safe : ℕ := 852473417

/-- Numerical gain over `Cubic18.Sixteenth.safe` (852453928). -/
theorem gain : safe = 852453928 + 19489 := by decide

variable {p : ℕ} [Fact p.Prime]

/-- Safety at rate 1/16 on all injective prime-field grids. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 3))
      ((gridPt (ι := Fin (2 ^ 30)) safe : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = 67108864 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  have ha : A + safe = 2 ^ 30 := by decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (67108864 - 1) 424 < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by decide) hlo
  have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => recover D u w hchar)
  rw [epsMCA_eq_mcaError] at heps
  rw [hk]
  refine heps.trans ?_
  rw [ZMod.card, threshold_eq]
  exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
    (Nat.div_le_div_right hlo)

/-- The improved safe count holds at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 3) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) safe) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D

/-- Bounds on the first failure on each smooth grid in the sponsor band. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 3) = some e ∧
      safe + 1 ≤ e.val ∧ e.val ≤ 1000341505 := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := CubicParentMca.production hlo hhi D 3
  exact ⟨e, he, mca_floor_of_safe D (a := safe) (by rw [Fintype.card_fin]; decide)
    (safety hlo D) he, hu⟩

#print axioms rows_eq_sum
#print axioms counts
#print axioms payment
#print axioms recover
#print axioms safety
#print axioms all_width
#print axioms production
#print axioms gain
end ProximityGap.Cubic18Opt.Sixteenth
