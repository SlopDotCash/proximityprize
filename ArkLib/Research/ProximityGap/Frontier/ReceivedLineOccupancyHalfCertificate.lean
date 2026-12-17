/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineOccupancyPopulation

/-! # P2 half safety through 311,950,000 errors

Rebalanced interpolation surfaces and shared companion-degree allocation improve
the operational half-rate bound. This certificate uses six heads and the ordinary
cofactor contact cap; the occupancy excess is not positive at these head counts.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyHalfCertificate
open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge SecondPrimeEighthAssembly
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline ReceivedLineOccupancyPopulation
open FixedHassePopulation (Level)
open QuadraticOwnershipSurface
open scoped NNReal ENNReal

/-- Conditioned primaries at rate `1/4` (`p = 0, …, 9`). -/
def halfPrim : ℕ → Shape
  | 0 => ⟨44, 62, 37652, 0⟩
  | 1 => ⟨44, 61, 35875, 1⟩
  | 2 => ⟨44, 60, 34154, 1⟩
  | 3 => ⟨44, 59, 32490, 1⟩
  | 4 => ⟨44, 58, 30881, 1⟩
  | 5 => ⟨44, 57, 29325, 1⟩
  | _ => ⟨44, 56, 27823, 1⟩

/-- Conditioned companions at rate `1/4`. -/
def halfComp : ℕ → Shape
  | 0 => ⟨87, 123, 3673, 0⟩
  | 1 => ⟨87, 121, 3555, 2⟩
  | 2 => ⟨87, 119, 3440, 2⟩
  | 3 => ⟨87, 117, 3326, 2⟩
  | 4 => ⟨87, 115, 3214, 2⟩
  | 5 => ⟨87, 113, 3105, 2⟩
  | _ => ⟨87, 111, 2997, 2⟩

/-- Residual cutoffs at rate `1/4` (each at least the head threshold `1,218,555`). -/
def halfL : ℕ → ℕ
  | 0 => 4858922
  | 1 => 4557730
  | 2 => 4270726
  | 3 => 3997564
  | 4 => 3737727
  | 5 => 3490710
  | _ => 3256185

/-- Polar levels at rate `1/4`, outermost first. These are the unanchored fallback ladders. -/
def halfLevels : ℕ → List (ℕ × ℕ)
  | 0 => [(38, 32), (19, 16), (9, 8), (4, 4), (2, 2), (1, 1)]
  | 1 => [(36, 31), (18, 15), (9, 8), (4, 4), (2, 2), (1, 1)]
  | 2 => [(35, 30), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)]
  | 3 => [(35, 30), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)]
  | 4 => [(34, 29), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)]
  | 5 => [(34, 29), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)]
  | _ => [(33, 28), (16, 14), (8, 7), (4, 4), (2, 2), (1, 1)]

/-- Head caps at rate `1/4`. -/
def halfCap : ℕ → ℕ
  | 0 => 0
  | 1 => 311950001
  | 2 => 623900002
  | 3 => 935850003
  | 4 => 1247800004
  | 5 => 1379217908
  | _ => 1400774896

set_option maxHeartbeats 8000000 in
-- Elaborate the full triangular array of certified jet choices.
/-- Kernel-replayed jet choices, indexed by conditioning, actual parent degree,
and factor degree. A zero code selects the fully proved fallback price. -/
def halfConfig : ℕ → Config
  | 0 => ⟨0, 0, 0, 1, 0, 1⟩
  | 1 => ⟨0, 0, 0, 1, 0, 1⟩
  | 2 => ⟨0, 0, 0, 1, 0, 1⟩
  | 3 => ⟨0, 0, 0, 1, 0, 1⟩
  | 4 => ⟨0, 0, 0, 1, 0, 1⟩
  | 5 => ⟨0, 0, 0, 1, 0, 1⟩
  | _ => ⟨0, 0, 0, 1, 0, 1⟩

theorem half_config : ∀ p < 7, Valid 1073741824 536870911 761791824 761791569 p (halfConfig p) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private def halfJetCodes0 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 10100],
      [0, 0, 10100, 10100],
      [0, 0, 10100, 10100, 10100],
      ([0, 0] ++ List.replicate 4 10100),
      ([0, 0] ++ List.replicate 5 10100),
      ([0, 0] ++ List.replicate 6 10100),
      ([0, 0] ++ List.replicate 7 10100),
      ([0, 0] ++ List.replicate 8 10100),
      ([0, 0] ++ List.replicate 9 10100),
      ([0, 0] ++ List.replicate 10 10100),
      ([0, 0] ++ List.replicate 11 10100),
      ([0, 0] ++ List.replicate 12 10100),
      ([0, 0] ++ List.replicate 13 10100),
      ([0, 0] ++ List.replicate 14 10100),
      ([0, 0] ++ List.replicate 15 10100),
      ([0, 0] ++ List.replicate 16 10100),
      ([0, 0] ++ List.replicate 17 10100),
      ([0, 0] ++ List.replicate 18 10100),
      ([0, 0] ++ List.replicate 19 10100),
      ([0, 0] ++ List.replicate 20 10100),
      ([0, 0] ++ List.replicate 21 10100),
      ([0, 0] ++ List.replicate 22 10100),
      ([0, 0] ++ List.replicate 23 10100),
      ([0, 0] ++ List.replicate 24 10100),
      ([0, 0] ++ List.replicate 25 10100),
      ([0, 0] ++ List.replicate 26 10100),
      ([0, 0] ++ List.replicate 27 10100),
      ([0, 0] ++ List.replicate 28 10100),
      ([0, 0] ++ List.replicate 29 10100),
      ([0, 0] ++ List.replicate 30 10100),
      ([0, 0] ++ List.replicate 31 10100),
      ([0, 0] ++ List.replicate 32 10100),
      ([0, 0] ++ List.replicate 33 10100),
      ([0, 0] ++ List.replicate 34 10100),
      ([0, 0] ++ List.replicate 35 10100),
      ([0, 0] ++ List.replicate 36 10100),
      ([0, 0] ++ List.replicate 37 10100),
      ([0, 0] ++ List.replicate 38 10100),
      ([0, 0] ++ List.replicate 39 10100),
      ([0, 0] ++ List.replicate 40 10100),
      ([0, 0] ++ List.replicate 41 10100),
      ([0, 0] ++ List.replicate 42 10100),
      ([0, 0] ++ List.replicate 43 10100),
      ([0, 0] ++ List.replicate 44 10100),
      ([0, 0] ++ List.replicate 45 10100),
      ([0, 0] ++ List.replicate 46 10100),
      ([0, 0] ++ List.replicate 47 10100),
      ([0, 0] ++ List.replicate 48 10100),
      ([0, 0] ++ List.replicate 49 10100),
      ([0, 0] ++ List.replicate 50 10100),
      ([0, 0] ++ List.replicate 51 10100),
      ([0, 0] ++ List.replicate 52 10100),
      ([0, 0] ++ List.replicate 53 10100),
      ([0, 0] ++ List.replicate 54 10100),
      ([0, 0] ++ List.replicate 32 10100 ++ [50400] ++ List.replicate 7 60500 ++ [50400] ++
        List.replicate 14
        10100),
      ([0, 0] ++ List.replicate 29 10100 ++ [50400] ++ List.replicate 15 60500 ++ List.replicate
        11 10100),
      ([0, 0] ++ List.replicate 27 10100 ++ [50400] ++ List.replicate 7 60500 ++ List.replicate 10
        70600 ++ [60500,
        60500, 60500] ++ List.replicate 9 10100),
      ([0, 0] ++ List.replicate 27 10100 ++ List.replicate 5 60500 ++ List.replicate 16 70600 ++
        [60500, 60500,
        60500] ++ List.replicate 7 10100),
      ([0, 0] ++ List.replicate 26 10100 ++ [50400] ++ List.replicate 4 60500 ++ [70600, 70600,
        70600] ++
        List.replicate 10 80700 ++ List.replicate 7 70600 ++ [60500, 60500] ++ List.replicate 6
          10100),
      ([0, 0] ++ List.replicate 26 10100 ++ [50400, 60500, 60500, 60500, 70600, 70600, 70600,
        80700, 80700, 80700]
        ++ List.replicate 6 90800 ++ List.replicate 5 80700 ++ List.replicate 6 70600 ++ [60500,
          60500] ++
        List.replicate 5 10100),
      ([0, 0] ++ List.replicate 26 10100 ++ [50400, 60500, 60500, 60500, 70600, 70600, 80700,
        80700, 80700, 90800]
        ++ List.replicate 8 100900 ++ [90800, 90800] ++ List.replicate 4 80700 ++ List.replicate 4
          70600 ++ [60500,
        60500] ++ List.replicate 5 10100)]

set_option maxHeartbeats 1000000 in
private def halfJetCodes1 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 10100],
      [0, 0, 10100, 10100],
      [0, 0, 10100, 10100, 10100],
      ([0, 0] ++ List.replicate 4 10100),
      ([0, 0] ++ List.replicate 5 10100),
      ([0, 0] ++ List.replicate 6 10100),
      ([0, 0] ++ List.replicate 7 10100),
      ([0, 0] ++ List.replicate 8 10100),
      ([0, 0] ++ List.replicate 9 10100),
      ([0, 0] ++ List.replicate 10 10100),
      ([0, 0] ++ List.replicate 11 10100),
      ([0, 0] ++ List.replicate 12 10100),
      ([0, 0] ++ List.replicate 13 10100),
      ([0, 0] ++ List.replicate 14 10100),
      ([0, 0] ++ List.replicate 15 10100),
      ([0, 0] ++ List.replicate 16 10100),
      ([0, 0] ++ List.replicate 17 10100),
      ([0, 0] ++ List.replicate 18 10100),
      ([0, 0] ++ List.replicate 19 10100),
      ([0, 0] ++ List.replicate 20 10100),
      ([0, 0] ++ List.replicate 21 10100),
      ([0, 0] ++ List.replicate 22 10100),
      ([0, 0] ++ List.replicate 23 10100),
      ([0, 0] ++ List.replicate 24 10100),
      ([0, 0] ++ List.replicate 25 10100),
      ([0, 0] ++ List.replicate 26 10100),
      ([0, 0] ++ List.replicate 27 10100),
      ([0, 0] ++ List.replicate 28 10100),
      ([0, 0] ++ List.replicate 29 10100),
      ([0, 0] ++ List.replicate 30 10100),
      ([0, 0] ++ List.replicate 31 10100),
      ([0, 0] ++ List.replicate 32 10100),
      ([0, 0] ++ List.replicate 33 10100),
      ([0, 0] ++ List.replicate 34 10100),
      ([0, 0] ++ List.replicate 35 10100),
      ([0, 0] ++ List.replicate 36 10100),
      ([0, 0] ++ List.replicate 37 10100),
      ([0, 0] ++ List.replicate 38 10100),
      ([0, 0] ++ List.replicate 39 10100),
      ([0, 0] ++ List.replicate 40 10100),
      ([0, 0] ++ List.replicate 41 10100),
      ([0, 0] ++ List.replicate 42 10100),
      ([0, 0] ++ List.replicate 43 10100),
      ([0, 0] ++ List.replicate 44 10100),
      ([0, 0] ++ List.replicate 45 10100),
      ([0, 0] ++ List.replicate 46 10100),
      ([0, 0] ++ List.replicate 47 10100),
      ([0, 0] ++ List.replicate 48 10100),
      ([0, 0] ++ List.replicate 49 10100),
      ([0, 0] ++ List.replicate 50 10100),
      ([0, 0] ++ List.replicate 51 10100),
      ([0, 0] ++ List.replicate 52 10100),
      ([0, 0] ++ List.replicate 53 10100),
      ([0, 0] ++ List.replicate 54 10100),
      ([0, 0] ++ List.replicate 55 10100),
      ([0, 0] ++ List.replicate 56 10100),
      ([0, 0] ++ List.replicate 57 10100),
      ([0, 0] ++ List.replicate 58 10100),
      ([0, 0] ++ List.replicate 59 10100),
      ([0, 0] ++ List.replicate 60 10100)]

set_option maxHeartbeats 1000000 in
private def halfJetCodes2 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 10100],
      [0, 0, 10100, 10100],
      [0, 0, 10100, 10100, 10100],
      ([0, 0] ++ List.replicate 4 10100),
      ([0, 0] ++ List.replicate 5 10100),
      ([0, 0] ++ List.replicate 6 10100),
      ([0, 0] ++ List.replicate 7 10100),
      ([0, 0] ++ List.replicate 8 10100),
      ([0, 0] ++ List.replicate 9 10100),
      ([0, 0] ++ List.replicate 10 10100),
      ([0, 0] ++ List.replicate 11 10100),
      ([0, 0] ++ List.replicate 12 10100),
      ([0, 0] ++ List.replicate 13 10100),
      ([0, 0] ++ List.replicate 14 10100),
      ([0, 0] ++ List.replicate 15 10100),
      ([0, 0] ++ List.replicate 16 10100),
      ([0, 0] ++ List.replicate 17 10100),
      ([0, 0] ++ List.replicate 18 10100),
      ([0, 0] ++ List.replicate 19 10100),
      ([0, 0] ++ List.replicate 20 10100),
      ([0, 0] ++ List.replicate 21 10100),
      ([0, 0] ++ List.replicate 22 10100),
      ([0, 0] ++ List.replicate 23 10100),
      ([0, 0] ++ List.replicate 24 10100),
      ([0, 0] ++ List.replicate 25 10100),
      ([0, 0] ++ List.replicate 26 10100),
      ([0, 0] ++ List.replicate 27 10100),
      ([0, 0] ++ List.replicate 28 10100),
      ([0, 0] ++ List.replicate 29 10100),
      ([0, 0] ++ List.replicate 30 10100),
      ([0, 0] ++ List.replicate 31 10100),
      ([0, 0] ++ List.replicate 32 10100),
      ([0, 0] ++ List.replicate 33 10100),
      ([0, 0] ++ List.replicate 34 10100),
      ([0, 0] ++ List.replicate 35 10100),
      ([0, 0] ++ List.replicate 36 10100),
      ([0, 0] ++ List.replicate 37 10100),
      ([0, 0] ++ List.replicate 38 10100),
      ([0, 0] ++ List.replicate 39 10100),
      ([0, 0] ++ List.replicate 40 10100),
      ([0, 0] ++ List.replicate 41 10100),
      ([0, 0] ++ List.replicate 42 10100),
      ([0, 0] ++ List.replicate 43 10100),
      ([0, 0] ++ List.replicate 44 10100),
      ([0, 0] ++ List.replicate 45 10100),
      ([0, 0] ++ List.replicate 46 10100),
      ([0, 0] ++ List.replicate 47 10100),
      ([0, 0] ++ List.replicate 48 10100),
      ([0, 0] ++ List.replicate 49 10100),
      ([0, 0] ++ List.replicate 50 10100),
      ([0, 0] ++ List.replicate 51 10100),
      ([0, 0] ++ List.replicate 52 10100),
      ([0, 0] ++ List.replicate 53 10100),
      ([0, 0] ++ List.replicate 54 10100),
      ([0, 0] ++ List.replicate 55 10100),
      ([0, 0] ++ List.replicate 56 10100),
      ([0, 0] ++ List.replicate 57 10100),
      ([0, 0] ++ List.replicate 58 10100),
      ([0, 0] ++ List.replicate 59 10100)]

set_option maxHeartbeats 1000000 in
private def halfJetCodes3 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 20200],
      [0, 0, 20200, 20200],
      [0, 0, 20200, 20200, 20200],
      ([0, 0] ++ List.replicate 4 20200),
      ([0, 0] ++ List.replicate 5 20200),
      ([0, 0] ++ List.replicate 6 20200),
      ([0, 0] ++ List.replicate 7 20200),
      ([0, 0] ++ List.replicate 8 20200),
      ([0, 0] ++ List.replicate 9 20200),
      ([0, 0] ++ List.replicate 10 20200),
      ([0, 0] ++ List.replicate 11 20200),
      ([0, 0] ++ List.replicate 12 20200),
      ([0, 0] ++ List.replicate 13 20200),
      ([0, 0] ++ List.replicate 14 20200),
      ([0, 0] ++ List.replicate 15 20200),
      ([0, 0] ++ List.replicate 16 20200),
      ([0, 0] ++ List.replicate 17 20200),
      ([0, 0] ++ List.replicate 18 20200),
      ([0, 0] ++ List.replicate 19 20200),
      ([0, 0] ++ List.replicate 20 20200),
      ([0, 0] ++ List.replicate 21 20200),
      ([0, 0] ++ List.replicate 22 20200),
      ([0, 0] ++ List.replicate 23 20200),
      ([0, 0] ++ List.replicate 24 20200),
      ([0, 0] ++ List.replicate 25 20200),
      ([0, 0] ++ List.replicate 26 20200),
      ([0, 0] ++ List.replicate 27 20200),
      ([0, 0] ++ List.replicate 28 20200),
      ([0, 0] ++ List.replicate 29 20200),
      ([0, 0] ++ List.replicate 30 20200),
      ([0, 0] ++ List.replicate 31 20200),
      ([0, 0] ++ List.replicate 32 20200),
      ([0, 0] ++ List.replicate 33 20200),
      ([0, 0] ++ List.replicate 34 20200),
      ([0, 0] ++ List.replicate 35 20200),
      ([0, 0] ++ List.replicate 36 20200),
      ([0, 0] ++ List.replicate 37 20200),
      ([0, 0] ++ List.replicate 38 20200),
      ([0, 0] ++ List.replicate 39 20200),
      ([0, 0] ++ List.replicate 40 20200),
      ([0, 0] ++ List.replicate 41 20200),
      ([0, 0] ++ List.replicate 42 20200),
      ([0, 0] ++ List.replicate 43 20200),
      ([0, 0] ++ List.replicate 44 20200),
      ([0, 0] ++ List.replicate 45 20200),
      ([0, 0] ++ List.replicate 46 20200),
      ([0, 0] ++ List.replicate 47 20200),
      ([0, 0] ++ List.replicate 48 20200),
      ([0, 0] ++ List.replicate 49 20200),
      ([0, 0] ++ List.replicate 50 20200),
      ([0, 0] ++ List.replicate 51 20200),
      ([0, 0] ++ List.replicate 52 20200),
      ([0, 0] ++ List.replicate 53 20200),
      ([0, 0] ++ List.replicate 54 20200),
      ([0, 0] ++ List.replicate 55 20200),
      ([0, 0] ++ List.replicate 56 20200),
      ([0, 0] ++ List.replicate 57 20200),
      ([0, 0] ++ List.replicate 58 20200)]

set_option maxHeartbeats 1000000 in
private def halfJetCodes4 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 30200],
      [0, 0, 30200, 30200],
      [0, 0, 30200, 30200, 30200],
      ([0, 0] ++ List.replicate 4 30200),
      ([0, 0] ++ List.replicate 5 30200),
      ([0, 0] ++ List.replicate 6 30200),
      ([0, 0] ++ List.replicate 7 30200),
      ([0, 0] ++ List.replicate 8 30200),
      ([0, 0] ++ List.replicate 9 30200),
      ([0, 0] ++ List.replicate 10 30200),
      ([0, 0] ++ List.replicate 11 30200),
      ([0, 0] ++ List.replicate 12 30200),
      ([0, 0] ++ List.replicate 13 30200),
      ([0, 0] ++ List.replicate 14 30200),
      ([0, 0] ++ List.replicate 15 30200),
      ([0, 0] ++ List.replicate 16 30200),
      ([0, 0] ++ List.replicate 17 30200),
      ([0, 0] ++ List.replicate 18 30200),
      ([0, 0] ++ List.replicate 19 30200),
      ([0, 0] ++ List.replicate 20 30200),
      ([0, 0] ++ List.replicate 21 30200),
      ([0, 0] ++ List.replicate 22 30200),
      ([0, 0] ++ List.replicate 23 30200),
      ([0, 0] ++ List.replicate 24 30200),
      ([0, 0] ++ List.replicate 25 30200),
      ([0, 0] ++ List.replicate 26 30200),
      ([0, 0] ++ List.replicate 27 30200),
      ([0, 0] ++ List.replicate 28 30200),
      ([0, 0] ++ List.replicate 29 30200),
      ([0, 0] ++ List.replicate 30 30200),
      ([0, 0] ++ List.replicate 31 30200),
      ([0, 0] ++ List.replicate 32 30200),
      ([0, 0] ++ List.replicate 33 30200),
      ([0, 0] ++ List.replicate 34 30200),
      ([0, 0] ++ List.replicate 35 30200),
      ([0, 0] ++ List.replicate 36 30200),
      ([0, 0] ++ List.replicate 37 30200),
      ([0, 0] ++ List.replicate 38 30200),
      ([0, 0] ++ List.replicate 39 30200),
      ([0, 0] ++ List.replicate 40 30200),
      ([0, 0] ++ List.replicate 41 30200),
      ([0, 0] ++ List.replicate 42 30200),
      ([0, 0] ++ List.replicate 43 30200),
      ([0, 0] ++ List.replicate 44 30200),
      ([0, 0] ++ List.replicate 17 30200 ++ List.replicate 10 30300 ++ List.replicate 18 30200),
      ([0, 0] ++ List.replicate 13 30200 ++ List.replicate 21 30300 ++ List.replicate 12 30200),
      ([0, 0] ++ List.replicate 12 30200 ++ List.replicate 26 30300 ++ List.replicate 9 30200),
      ([0, 0] ++ List.replicate 10 30200 ++ List.replicate 31 30300 ++ List.replicate 7 30200),
      ([0, 0] ++ List.replicate 10 30200 ++ List.replicate 35 30300 ++ List.replicate 4 30200),
      ([0, 0] ++ List.replicate 9 30200 ++ List.replicate 38 30300 ++ [30200, 30200, 30200]),
      ([0, 0] ++ List.replicate 9 30200 ++ List.replicate 40 30300 ++ [30200, 30200]),
      ([0, 0] ++ List.replicate 8 30200 ++ List.replicate 44 30300),
      ([0, 0] ++ List.replicate 8 30200 ++ List.replicate 45 30300),
      ([0, 0] ++ List.replicate 8 30200 ++ List.replicate 46 30300),
      ([0, 0] ++ List.replicate 9 30200 ++ List.replicate 46 30300),
      ([0, 0] ++ List.replicate 9 30200 ++ List.replicate 47 30300),
      ([0, 0] ++ List.replicate 9 30200 ++ List.replicate 48 30300)]

set_option maxHeartbeats 1000000 in
private def halfJetCodes5 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 40300],
      [0, 0, 40300, 40300],
      [0, 0, 40300, 40300, 40300],
      ([0, 0] ++ List.replicate 4 40300),
      ([0, 0] ++ List.replicate 5 40300),
      ([0, 0] ++ List.replicate 6 40300),
      ([0, 0] ++ List.replicate 7 40300),
      ([0, 0] ++ List.replicate 8 40300),
      ([0, 0] ++ List.replicate 9 40300),
      ([0, 0] ++ List.replicate 10 40300),
      ([0, 0] ++ List.replicate 11 40300),
      ([0, 0] ++ List.replicate 12 40300),
      ([0, 0] ++ List.replicate 13 40300),
      ([0, 0] ++ List.replicate 14 40300),
      ([0, 0] ++ List.replicate 15 40300),
      ([0, 0] ++ List.replicate 16 40300),
      ([0, 0] ++ List.replicate 17 40300),
      ([0, 0] ++ List.replicate 18 40300),
      ([0, 0] ++ List.replicate 19 40300),
      ([0, 0] ++ List.replicate 20 40300),
      ([0, 0] ++ List.replicate 21 40300),
      ([0, 0] ++ List.replicate 22 40300),
      ([0, 0] ++ List.replicate 23 40300),
      ([0, 0] ++ List.replicate 24 40300),
      ([0, 0] ++ List.replicate 25 40300),
      ([0, 0] ++ List.replicate 26 40300),
      ([0, 0] ++ List.replicate 27 40300),
      ([0, 0] ++ List.replicate 28 40300),
      ([0, 0] ++ List.replicate 29 40300),
      ([0, 0] ++ List.replicate 30 40300),
      ([0, 0] ++ List.replicate 31 40300),
      ([0, 0] ++ List.replicate 32 40300),
      ([0, 0] ++ List.replicate 33 40300),
      ([0, 0] ++ List.replicate 34 40300),
      ([0, 0] ++ List.replicate 35 40300),
      ([0, 0] ++ List.replicate 36 40300),
      ([0, 0] ++ List.replicate 37 40300),
      ([0, 0] ++ List.replicate 38 40300),
      ([0, 0] ++ List.replicate 39 40300),
      ([0, 0] ++ List.replicate 40 40300),
      ([0, 0] ++ List.replicate 41 40300),
      ([0, 0] ++ List.replicate 42 40300),
      ([0, 0] ++ List.replicate 43 40300),
      ([0, 0] ++ List.replicate 44 40300),
      ([0, 0] ++ List.replicate 45 40300),
      ([0, 0] ++ List.replicate 46 40300),
      ([0, 0] ++ List.replicate 47 40300),
      ([0, 0] ++ List.replicate 48 40300),
      ([0, 0] ++ List.replicate 30 40300 ++ [40400, 40400, 40400] ++ List.replicate 16 40300),
      ([0, 0] ++ List.replicate 25 40300 ++ List.replicate 15 40400 ++ List.replicate 10 40300),
      ([0, 0] ++ List.replicate 23 40300 ++ List.replicate 20 40400 ++ List.replicate 8 40300),
      ([0, 0] ++ List.replicate 22 40300 ++ List.replicate 24 40400 ++ List.replicate 6 40300),
      ([0, 0] ++ List.replicate 22 40300 ++ List.replicate 26 40400 ++ List.replicate 5 40300),
      ([0, 0] ++ List.replicate 21 40300 ++ List.replicate 10 40400 ++ List.replicate 8 90801 ++
        List.replicate 11
        40400 ++ List.replicate 4 40300),
      ([0, 0] ++ List.replicate 21 40300 ++ List.replicate 8 40400 ++ List.replicate 13 90801 ++
        List.replicate 10
        40400 ++ [40300, 40300, 40300]),
      ([0, 0] ++ List.replicate 21 40300 ++ List.replicate 7 40400 ++ List.replicate 16 90801 ++
        List.replicate 9
        40400 ++ [40300, 40300, 40300])]

set_option maxHeartbeats 1000000 in
private def halfJetCodes6 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 50400],
      [0, 0, 50400, 50400],
      [0, 0, 50400, 50400, 50400],
      ([0, 0] ++ List.replicate 4 50400),
      ([0, 0] ++ List.replicate 5 50400),
      ([0, 0] ++ List.replicate 6 50400),
      ([0, 0] ++ List.replicate 7 50400),
      ([0, 0] ++ List.replicate 8 50400),
      ([0, 0] ++ List.replicate 9 50400),
      ([0, 0] ++ List.replicate 10 50400),
      ([0, 0] ++ List.replicate 11 50400),
      ([0, 0] ++ List.replicate 12 50400),
      ([0, 0] ++ List.replicate 13 50400),
      ([0, 0] ++ List.replicate 14 50400),
      ([0, 0] ++ List.replicate 15 50400),
      ([0, 0] ++ List.replicate 16 50400),
      ([0, 0] ++ List.replicate 17 50400),
      ([0, 0] ++ List.replicate 18 50400),
      ([0, 0] ++ List.replicate 19 50400),
      ([0, 0] ++ List.replicate 20 50400),
      ([0, 0] ++ List.replicate 21 50400),
      ([0, 0] ++ List.replicate 22 50400),
      ([0, 0] ++ List.replicate 23 50400),
      ([0, 0] ++ List.replicate 24 50400),
      ([0, 0] ++ List.replicate 25 50400),
      ([0, 0] ++ List.replicate 26 50400),
      ([0, 0] ++ List.replicate 27 50400),
      ([0, 0] ++ List.replicate 28 50400),
      ([0, 0] ++ List.replicate 29 50400),
      ([0, 0] ++ List.replicate 30 50400),
      ([0, 0] ++ List.replicate 31 50400),
      ([0, 0] ++ List.replicate 32 50400),
      ([0, 0] ++ List.replicate 33 50400),
      ([0, 0] ++ List.replicate 34 50400),
      ([0, 0] ++ List.replicate 35 50400),
      ([0, 0] ++ List.replicate 36 50400),
      ([0, 0] ++ List.replicate 37 50400),
      ([0, 0] ++ List.replicate 38 50400),
      ([0, 0] ++ List.replicate 39 50400),
      ([0, 0] ++ List.replicate 40 50400),
      ([0, 0] ++ List.replicate 41 50400),
      ([0, 0] ++ List.replicate 42 50400),
      ([0, 0] ++ List.replicate 43 50400),
      ([0, 0] ++ List.replicate 44 50400),
      ([0, 0] ++ List.replicate 45 50400),
      ([0, 0] ++ List.replicate 46 50400),
      ([0, 0] ++ List.replicate 47 50400),
      ([0, 0] ++ List.replicate 48 50400),
      ([0, 0] ++ List.replicate 49 50400),
      ([0, 0] ++ List.replicate 50 50400),
      ([0, 0] ++ List.replicate 51 50400),
      ([0, 0] ++ List.replicate 30 50400 ++ List.replicate 12 60500 ++ List.replicate 10 50400),
      ([0, 0] ++ List.replicate 29 50400 ++ List.replicate 16 60500 ++ List.replicate 8 50400),
      ([0, 0] ++ List.replicate 28 50400 ++ List.replicate 19 60500 ++ List.replicate 7 50400),
      ([0, 0] ++ List.replicate 28 50400 ++ List.replicate 21 60500 ++ List.replicate 6 50400)]

private def halfJetCodes : ℕ → List (List ℕ)
  | 0 => halfJetCodes0
  | 1 => halfJetCodes1
  | 2 => halfJetCodes2
  | 3 => halfJetCodes3
  | 4 => halfJetCodes4
  | 5 => halfJetCodes5
  | _ => halfJetCodes6

/-- Decode a finite choice and compute its exact positive-gap reserve. -/
def halfJets (p l b : ℕ) : Level :=
  let code := ((halfJetCodes p).getD l []).getD b 0
  let s := code / 10000
  let a := code / 100%100
  let r := code%100
  let M := (s + 2).choose 2
  let P := p * (r + 2).choose 2
  let V := p * r * (r + 1) * (r + 2) / 3
  ⟨s,a,r,a * M * 761791824 + V * 536870911-
    ((a + 2).choose 3 * 1073741824 + s * (s + 1) * (s + 2) / 3 * 536870911+
      a * P * (761791824 - 761791569) + 761791569 * V)⟩

/-- The quadratic row certificates for the primary surfaces. -/
def halfEprim : ℕ → Envelope
  | 0 => ⟨6, 223573680, 0, 0⟩
  | 1 => ⟨6, 213018300, 9573086, 107498⟩
  | 2 => ⟨6, 202795560, 9113580, 102336⟩
  | 3 => ⟨6, 192911406, 8669301, 97347⟩
  | 4 => ⟨6, 183353964, 8239713, 92523⟩
  | 5 => ⟨6, 174111330, 7824266, 87856⟩
  | _ => ⟨6, 165189492, 7423255, 83353⟩

/-- The quadratic row certificates for the companion surfaces. -/
def halfEcomp : ℕ → Envelope
  | 0 => ⟨6, 83726016, 0, 0⟩
  | 1 => ⟨6, 81015792, 3688396, 41644⟩
  | 2 => ⟨6, 78374472, 3567654, 40272⟩
  | 3 => ⟨6, 75756168, 3448026, 38928⟩
  | 4 => ⟨6, 73183896, 3330546, 37608⟩
  | 5 => ⟨6, 70680432, 3216136, 36308⟩
  | _ => ⟨6, 68200224, 3102920, 35036⟩

theorem half_heads : ∀ j < 63,
    IntegerQuadraticHeads.headMass 1073741824 311950000 536870911 761791569 j
        ≤ halfCap (min j 6) := by
  decide +kernel

theorem half_shapes : ∀ p < 6 + 1,
    Room (halfPrim p) (halfEprim p) 1073741824 536870911 761791824 761791569 p ∧
      Room (halfComp p) (halfEcomp p) 1073741824 536870911 761791824 761791569 p := by
  decide +kernel

theorem half_cuts : ∀ p < 6 + 1,1218555 ≤ halfL p ∧
    (halfPrim p).b * (halfComp p).s + (halfComp p).b * (halfPrim p).s ≤ halfL p ∧
    1 ≤ (halfComp p).s ∧ (halfComp p).s < halfL p + 1 ∧
    ((halfComp p).s * (halfL p + 1 - (halfComp p).s) +
        3 * (halfL p + 1) * ((halfComp p).s - 1)) * 1073741824 <
      (halfL p + 1) * (halfL p + 1 - (halfComp p).s) * (761791824 - 536870911) := by
  decide +kernel

theorem half_char : ∀ p < 6 + 1,
    max ((2 * (halfPrim p).b - 2) * ((halfPrim p).weight 761791824 536870911 p - 1))
      (halfPrim p).b ≤ 4089298511110 := by
  decide +kernel

private def halfAlphaRows : ℕ → List ℕ
  | 0 => ([0, 0] ++ List.replicate 61 283211)
  | 1 => ([0, 0] ++ List.replicate 60 224532)
  | 2 => ([0, 0] ++ List.replicate 59 81750)
  | 3 => ([0, 0] ++ List.replicate 58 141325)
  | 4 => ([0, 0] ++ List.replicate 57 171574)
  | 5 => ([0, 0] ++ List.replicate 56 169646)
  | _ => ([0, 0] ++ List.replicate 55 181910)

def halfAlpha (p l : ℕ) : ℕ := (halfAlphaRows p).getD l 0

private def halfBetaRows : ℕ → List ℕ
  | 0 => List.replicate 63 4858922
  | 1 => List.replicate 62 4557730
  | 2 => List.replicate 61 4270726
  | 3 => List.replicate 60 3997564
  | 4 => List.replicate 59 3737727
  | 5 => List.replicate 58 3490710
  | _ => List.replicate 57 3256185

def halfBeta (p l : ℕ) : ℕ := (halfBetaRows p).getD l 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
-- Reduce the seven shape tables for every residual factor degree in the kernel.
theorem half_table : ∀ p < 6 + 1, ∀ l < (halfPrim p).b + 1,
    halfL p ≤ halfBeta p l ∧
    halfCap p + (halfPrim p).s + halfAlpha p l * (halfComp p).s + halfBeta p l * l
      ≤ 2128333349 ∧
    ∀ b < l + 1,2 ≤ b → Row 1073741824 536870911 761791824 761791569
      (halfPrim p) (halfComp p) p (halfConfig p) (halfLevels p) (halfJets p) l b
      (halfAlpha p l) (halfBeta p l) := by
  decide +kernel


#print axioms half_config
#print axioms half_heads
#print axioms half_shapes
#print axioms half_cuts
#print axioms half_char
#print axioms half_table
end ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyHalfCertificate
