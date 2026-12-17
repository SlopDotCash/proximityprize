/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineOccupancyPopulation

/-! # P2 quarter safety with the integer-occupancy reserve

Nine conditioned heads now supply an integer-occupancy reserve for all cofactors.
The companion degree is allocated once. All actual parent and factor degrees are covered.
This proves safety through 531,935,000 errors under the stated field guards.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyQuarterCertificate
open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge SecondPrimeEighthAssembly
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline ReceivedLineOccupancyPopulation
open FixedHassePopulation (Level)
open QuadraticOwnershipSurface
open scoped NNReal ENNReal

/-- Conditioned primaries at rate `1/4` (`p = 0, …, 9`). -/
def quarterPrim : ℕ → Shape
  | 0 => ⟨28, 55, 18555, 0⟩
  | 1 => ⟨28, 54, 17588, 1⟩
  | 2 => ⟨28, 53, 16654, 1⟩
  | 3 => ⟨28, 52, 15755, 1⟩
  | 4 => ⟨28, 51, 14889, 1⟩
  | 5 => ⟨28, 50, 14055, 1⟩
  | 6 => ⟨28, 49, 13253, 1⟩
  | 7 => ⟨28, 48, 12483, 1⟩
  | 8 => ⟨28, 47, 11743, 1⟩
  | _ => ⟨28, 46, 11033, 1⟩

/-- Conditioned companions at rate `1/4`. -/
def quarterComp : ℕ → Shape
  | 0 => ⟨53, 106, 2043, 0⟩
  | 1 => ⟨53, 104, 1970, 2⟩
  | 2 => ⟨53, 102, 1898, 2⟩
  | 3 => ⟨53, 100, 1827, 2⟩
  | 4 => ⟨53, 98, 1758, 2⟩
  | 5 => ⟨53, 96, 1690, 2⟩
  | 6 => ⟨53, 94, 1623, 2⟩
  | 7 => ⟨53, 92, 1558, 2⟩
  | 8 => ⟨53, 90, 1494, 2⟩
  | _ => ⟨54, 90, 1431, 2⟩

/-- Residual cutoffs at rate `1/4` (each at least the head threshold `2,077,872`). -/
def quarterL : ℕ → ℕ
  | 0 => 2079195
  | 1 => 2077872
  | 2 => 2077872
  | 3 => 2077872
  | 4 => 2077872
  | 5 => 2077872
  | 6 => 2077872
  | 7 => 2077872
  | 8 => 2077872
  | _ => 2077872

/-- Polar levels at rate `1/4`, outermost first. These are the unanchored fallback ladders. -/
def quarterLevels : ℕ → List (ℕ × ℕ)
  | 0 => [(33, 24), (32, 23), (16, 11), (8, 6), (4, 3), (2, 2), (1, 1)]
  | 1 => [(32, 23), (31, 22), (15, 11), (7, 5), (3, 2), (1, 1)]
  | 2 => [(31, 22), (30, 21), (15, 11), (7, 5), (3, 2), (1, 1)]
  | 3 => [(30, 21), (18, 13), (10, 7), (6, 4), (3, 2), (1, 1)]
  | 4 => [(30, 21), (29, 21), (14, 10), (7, 5), (3, 2), (1, 1)]
  | 5 => [(29, 21), (17, 12), (10, 7), (6, 4), (3, 2), (1, 1)]
  | 6 => [(29, 21), (28, 20), (14, 10), (7, 5), (3, 2), (1, 1)]
  | 7 => [(29, 21), (28, 20), (14, 10), (7, 5), (3, 2), (1, 1)]
  | 8 => [(29, 21), (28, 20), (14, 10), (7, 5), (3, 2), (1, 1)]
  | _ => [(29, 21), (28, 20), (14, 10), (7, 5), (3, 2), (1, 1)]

/-- Head caps at rate `1/4`. -/
def quarterCap : ℕ → ℕ
  | 0 => 0
  | 1 => 531935001
  | 2 => 1063870002
  | 3 => 1580998788
  | 4 => 1571127472
  | 5 => 1723760932
  | 6 => 1670795594
  | 7 => 1775399374
  | 8 => 1714802363
  | _ => 1790588328

set_option maxHeartbeats 8000000 in
-- Elaborate the full triangular array of certified jet choices.
/-- Kernel-replayed jet choices, indexed by conditioning, actual parent degree,
and factor degree. A zero code selects the fully proved fallback price. -/
def quarterConfig : ℕ → Config
  | 0 => ⟨0, 0, 1, 2, 273371369, 4⟩
  | 1 => ⟨0, 0, 1, 2, 273371369, 4⟩
  | 2 => ⟨0, 0, 1, 2, 273371369, 4⟩
  | 3 => ⟨0, 1, 2, 2, 546741718, 4⟩
  | 4 => ⟨1, 2, 2, 4, 576355154, 6⟩
  | 5 => ⟨1, 3, 6, 10, 2216580308, 16⟩
  | 6 => ⟨1, 4, 12, 18, 4403547180, 30⟩
  | 7 => ⟨2, 4, 10, 14, 3925905182, 24⟩
  | 8 => ⟨2, 5, 18, 24, 7206356000, 42⟩
  | _ => ⟨3, 6, 18, 30, 7841938536, 48⟩

theorem quarter_config :
    ∀ p < 10, Valid 1073741824 268435455 541806824 541806569 p (quarterConfig p) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private def quarterJetCodes0 : List (List ℕ) := [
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
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 7 30200 ++ List.replicate 15 10100),
      ([0, 0] ++ List.replicate 9 10100 ++ List.replicate 13 30200 ++ List.replicate 12 10100),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 17 30200 ++ List.replicate 10 10100),
      ([0, 0] ++ List.replicate 7 10100 ++ List.replicate 20 30200 ++ List.replicate 9 10100),
      ([0, 0] ++ List.replicate 7 10100 ++ List.replicate 23 30200 ++ List.replicate 7 10100),
      ([0, 0] ++ List.replicate 6 10100 ++ List.replicate 26 30200 ++ List.replicate 6 10100),
      ([0, 0] ++ List.replicate 6 10100 ++ List.replicate 28 30200 ++ List.replicate 5 10100),
      ([0, 0] ++ List.replicate 6 10100 ++ List.replicate 30 30200 ++ List.replicate 4 10100),
      ([0, 0] ++ List.replicate 6 10100 ++ List.replicate 31 30200 ++ List.replicate 4 10100),
      ([0, 0] ++ List.replicate 6 10100 ++ List.replicate 33 30200 ++ [10100, 10100, 10100]),
      ([0, 0] ++ List.replicate 6 10100 ++ List.replicate 21 30200 ++ [40300] ++ List.replicate 13
        30200 ++ [10100,
        10100]),
      ([0, 0] ++ List.replicate 7 10100 ++ List.replicate 17 30200 ++ List.replicate 9 40300 ++
        List.replicate 9
        30200 ++ [10100, 10100]),
      ([0, 0] ++ List.replicate 7 10100 ++ List.replicate 16 30200 ++ List.replicate 13 40300 ++
        List.replicate 8
        30200 ++ [10100]),
      ([0, 0] ++ List.replicate 7 10100 ++ List.replicate 15 30200 ++ List.replicate 6 40300 ++
        [50400, 50400,
        60400, 50400, 50400, 50400] ++ List.replicate 4 40300 ++ List.replicate 7 30200 ++ [10100]),
      ([0, 0] ++ List.replicate 7 10100 ++ List.replicate 15 30200 ++ List.replicate 4 40300 ++
        [50400] ++
        List.replicate 9 60400 ++ [50400, 40300, 40300, 40300] ++ List.replicate 7 30200),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 13 30200 ++ List.replicate 4 40300 ++
        [50400] ++
        List.replicate 4 60400 ++ List.replicate 5 70500 ++ List.replicate 4 60400 ++ [40300,
          40300, 40300] ++
        List.replicate 6 30200),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 13 30200 ++ List.replicate 4 40300 ++
        [50400, 60400,
        60400] ++ List.replicate 10 70500 ++ [60400, 60400, 60400, 40300, 40300, 40300] ++
          List.replicate 5 30200),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 13 30200 ++ List.replicate 4 40300 ++
        [60400, 60400,
        60400] ++ List.replicate 4 70500 ++ List.replicate 5 80600 ++ List.replicate 4 70500 ++
          [60400, 60400,
        40300, 40300] ++ List.replicate 5 30200),
      ([0, 0] ++ List.replicate 9 10100 ++ List.replicate 13 30200 ++ [40300, 40300, 40300, 60400,
        60400, 70500,
        70500, 70500, 80600, 80600, 90600, 90600, 100700, 100700, 90600, 90600, 80600, 80600,
          70500, 70500, 70500,
        60400, 60400, 40300, 40300] ++ List.replicate 4 30200),
      ([0, 0] ++ List.replicate 9 10100 ++ List.replicate 13 30200 ++ [40300, 40300, 40300, 60400,
        60400, 70500,
        70500, 70500, 80600, 90600] ++ List.replicate 7 100700 ++ [90600, 90600, 80600, 70500,
          70500, 70500, 60400,
        40300, 40300] ++ List.replicate 4 30200),
      ([0, 0] ++ List.replicate 9 10100 ++ List.replicate 13 30200 ++ [40300, 40300, 40300, 50400,
        60400, 70500,
        70500, 80600, 90600] ++ List.replicate 4 100700 ++ [110800, 110800, 110800] ++
          List.replicate 4 100700 ++
        [90600, 80600, 70500, 70500, 70500, 60400, 40300, 40300, 30200, 30200, 30200]),
      ([0, 0] ++ List.replicate 10 10100 ++ List.replicate 12 30200 ++ [40300, 40300, 40300,
        50400, 60400, 70500,
        70500, 80600, 90600, 100700, 100700] ++ List.replicate 8 110800 ++ [100700, 100700,
          100700, 90600, 80600,
        70500, 70500, 60400, 40300, 40300, 30200, 30200, 30200])]

set_option maxHeartbeats 1000000 in
private def quarterJetCodes1 : List (List ℕ) := [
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
      ([0, 0] ++ List.replicate 13 10100 ++ List.replicate 5 30200 ++ List.replicate 15 10100),
      ([0, 0] ++ List.replicate 10 10100 ++ List.replicate 12 30200 ++ List.replicate 12 10100),
      ([0, 0] ++ List.replicate 9 10100 ++ List.replicate 16 30200 ++ List.replicate 10 10100),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 20 30200 ++ List.replicate 8 10100),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 22 30200 ++ List.replicate 7 10100),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 24 30200 ++ List.replicate 6 10100),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 26 30200 ++ List.replicate 5 10100),
      ([0, 0] ++ List.replicate 7 10100 ++ List.replicate 29 30200 ++ List.replicate 4 10100),
      ([0, 0] ++ List.replicate 7 10100 ++ List.replicate 31 30200 ++ [10100, 10100, 10100]),
      ([0, 0] ++ List.replicate 7 10100 ++ List.replicate 32 30200 ++ [10100, 10100, 10100]),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 17 30200 ++ List.replicate 6 40300 ++
        List.replicate 10
        30200 ++ [10100, 10100]),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 15 30200 ++ List.replicate 11 40300 ++
        List.replicate 8
        30200 ++ [10100, 10100]),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 15 30200 ++ List.replicate 6 40300 ++
        [50400, 50400,
        50400] ++ List.replicate 5 40300 ++ List.replicate 7 30200 ++ [10100]),
      ([0, 0] ++ List.replicate 8 10100 ++ List.replicate 14 30200 ++ List.replicate 4 40300 ++
        [50400] ++
        List.replicate 9 60401 ++ [40300, 40300, 40300] ++ List.replicate 6 30200 ++ [10100]),
      ([0, 0] ++ List.replicate 9 10100 ++ List.replicate 13 30200 ++ [40300, 40300, 40300, 50400]
        ++
        List.replicate 5 60401 ++ [70501, 70501] ++ List.replicate 5 60401 ++ [40300, 40300,
          40300] ++
        List.replicate 6 30200),
      ([0, 0] ++ List.replicate 9 10100 ++ List.replicate 13 30200 ++ [40300, 40300, 40300, 60401,
        60401, 60401] ++
        List.replicate 9 70501 ++ [60401, 60401, 60401, 40300, 40300] ++ List.replicate 6 30200),
      ([0, 0] ++ List.replicate 9 10100 ++ List.replicate 13 30200 ++ [40300, 40300, 40300, 60401,
        60401, 70501,
        70501, 70501] ++ List.replicate 7 80601 ++ [70501, 70501, 60401, 60401, 60401, 40300,
          40300] ++
        List.replicate 5 30200),
      ([0, 0] ++ List.replicate 10 10100 ++ List.replicate 12 30200 ++ [40300, 40300, 40300,
        60401, 60401, 70501,
        70501, 80601, 80601, 90602, 90602, 100702, 100702, 90602, 90602, 90602, 80601, 80601,
          70501, 70501, 70501,
        60401, 40300, 40300] ++ List.replicate 4 30200),
      ([0, 0] ++ List.replicate 10 10100 ++ List.replicate 12 30200 ++ [40300, 40300, 40300,
        60401, 60401, 70501,
        70501, 80601, 90602] ++ List.replicate 8 100702 ++ [90602, 80601, 80601, 70501, 70501,
          60401, 40300, 40300]
        ++ List.replicate 4 30200),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 11 30200 ++ [40300, 40300, 40300,
        60401, 60401, 70501,
        70501, 90602] ++ List.replicate 4 100702 ++ [110802, 110802, 110802] ++ List.replicate 4
          100702 ++ [90602,
        80601, 70501, 70501, 70501, 60401, 40300] ++ List.replicate 4 30200),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 12 30200 ++ [40300, 40300, 60401,
        60401, 70501, 70501,
        90602, 100702, 100702] ++ List.replicate 8 110802 ++ [100702, 100702, 100702, 90602,
          80601, 70501, 70501,
        60401, 40300, 40300, 30200, 30200, 30200])]

set_option maxHeartbeats 1000000 in
private def quarterJetCodes2 : List (List ℕ) := [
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
      ([0, 0] ++ List.replicate 14 10100 ++ List.replicate 9 30200 ++ List.replicate 12 10100),
      ([0, 0] ++ List.replicate 12 10100 ++ List.replicate 15 30200 ++ List.replicate 9 10100),
      ([0, 0] ++ List.replicate 12 10100 ++ List.replicate 17 30200 ++ List.replicate 8 10100),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 20 30200 ++ List.replicate 7 10100),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 22 30200 ++ List.replicate 6 10100),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 24 30200 ++ List.replicate 5 10100),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 26 30200 ++ List.replicate 4 10100),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 28 30200 ++ [10100, 10100, 10100]),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 14 30200 ++ List.replicate 6 40300 ++
        List.replicate 9
        30200 ++ [10100, 10100, 10100]),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 13 30200 ++ List.replicate 11 40300 ++
        List.replicate 7
        30200 ++ [10100, 10100]),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 12 30200 ++ List.replicate 4 40300 ++
        List.replicate 7
        60401 ++ [40300, 40300, 40300] ++ List.replicate 6 30200 ++ [10100, 10100]),
      ([0, 0] ++ List.replicate 11 10100 ++ List.replicate 11 30200 ++ List.replicate 4 40300 ++
        List.replicate 11
        60401 ++ [40300, 40300] ++ List.replicate 6 30200 ++ [10100]),
      ([0, 0] ++ List.replicate 12 10100 ++ List.replicate 10 30200 ++ [40300, 40300, 40300,
        60401, 60401, 60401]
        ++ List.replicate 8 70501 ++ [60401, 60401, 60401, 40300, 40300] ++ List.replicate 5 30200
          ++ [10100]),
      ([0, 0] ++ List.replicate 12 10100 ++ List.replicate 10 30200 ++ [40300, 40300, 40300,
        60401, 60401, 70501,
        70501, 70501] ++ List.replicate 6 80601 ++ [70501, 70501, 60401, 60401, 60401, 40300,
          40300] ++
        List.replicate 5 30200),
      ([0, 0] ++ List.replicate 12 10100 ++ List.replicate 10 30200 ++ [40300, 40300, 60401,
        60401, 60401, 70501,
        70501, 80601, 90602, 90602, 100702, 100702, 90602, 90602, 90602, 80601, 70501, 70501,
          60401, 70501, 60401,
        40300] ++ List.replicate 5 30200),
      ([0, 0] ++ List.replicate 13 10100 ++ List.replicate 9 30200 ++ [40300, 40300, 40300, 60401,
        70501, 70501,
        80601, 90602] ++ List.replicate 8 100702 ++ [90602, 80601, 80601, 70501, 70501, 60401,
          40300, 40300] ++
        List.replicate 4 30200),
      ([0, 0] ++ List.replicate 13 10100 ++ List.replicate 10 30200 ++ [40300, 40300, 60401,
        70501, 70501, 80601]
        ++ List.replicate 5 100702 ++ [110802] ++ List.replicate 5 100702 ++ [90602, 80601, 70501,
          70501, 70501,
        60401, 40300] ++ List.replicate 4 30200),
      ([0, 0] ++ List.replicate 14 10100 ++ List.replicate 9 30200 ++ [40300, 40300, 60401, 60401,
        70501, 80601,
        100702, 100702, 100702] ++ List.replicate 7 110802 ++ [100702, 100702, 100702, 90602,
          80601, 70501, 70501,
        60401, 40300] ++ List.replicate 4 30200)]

set_option maxHeartbeats 1000000 in
private def quarterJetCodes3 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 20100],
      [0, 0, 20100, 20100],
      [0, 0, 20100, 20100, 20100],
      ([0, 0] ++ List.replicate 4 20100),
      ([0, 0] ++ List.replicate 5 20100),
      ([0, 0] ++ List.replicate 6 20100),
      ([0, 0] ++ List.replicate 7 20100),
      ([0, 0] ++ List.replicate 8 20100),
      ([0, 0] ++ List.replicate 9 20100),
      ([0, 0] ++ List.replicate 10 20100),
      ([0, 0] ++ List.replicate 11 20100),
      ([0, 0] ++ List.replicate 12 20100),
      ([0, 0] ++ List.replicate 13 20100),
      ([0, 0] ++ List.replicate 14 20100),
      ([0, 0] ++ List.replicate 15 20100),
      ([0, 0] ++ List.replicate 16 20100),
      ([0, 0] ++ List.replicate 17 20100),
      ([0, 0] ++ List.replicate 18 20100),
      ([0, 0] ++ List.replicate 19 20100),
      ([0, 0] ++ List.replicate 20 20100),
      ([0, 0] ++ List.replicate 21 20100),
      ([0, 0] ++ List.replicate 22 20100),
      ([0, 0] ++ List.replicate 23 20100),
      ([0, 0] ++ List.replicate 24 20100),
      ([0, 0] ++ List.replicate 25 20100),
      ([0, 0] ++ List.replicate 26 20100),
      ([0, 0] ++ List.replicate 27 20100),
      ([0, 0] ++ List.replicate 28 20100),
      ([0, 0] ++ List.replicate 29 20100),
      ([0, 0] ++ List.replicate 30 20100),
      ([0, 0] ++ List.replicate 9 20100 ++ List.replicate 8 20200 ++ List.replicate 14 20100),
      ([0, 0] ++ List.replicate 7 20100 ++ List.replicate 7 20200 ++ [30200, 30200] ++
        List.replicate 5 20200 ++
        List.replicate 11 20100),
      ([0, 0] ++ List.replicate 7 20100 ++ List.replicate 4 20200 ++ List.replicate 11 30200 ++
        [20200, 20200] ++
        List.replicate 9 20100),
      ([0, 0] ++ List.replicate 6 20100 ++ List.replicate 4 20200 ++ List.replicate 15 30200 ++
        [20200] ++
        List.replicate 8 20100),
      ([0, 0] ++ List.replicate 6 20100 ++ [20200, 20200, 20200] ++ List.replicate 18 30200 ++
        [20200, 20200] ++
        List.replicate 6 20100),
      ([0, 0] ++ List.replicate 5 20100 ++ [20200, 20200, 20200] ++ List.replicate 21 30200 ++
        [20200, 20200] ++
        List.replicate 5 20100),
      ([0, 0] ++ List.replicate 5 20100 ++ [20200, 20200, 20200] ++ List.replicate 24 30200 ++
        List.replicate 5
        20100),
      ([0, 0] ++ List.replicate 5 20100 ++ [20200, 20200, 20200] ++ List.replicate 25 30200 ++
        [20200] ++
        List.replicate 4 20100),
      ([0, 0] ++ List.replicate 5 20100 ++ [20200, 20200, 20200] ++ List.replicate 27 30200 ++
        [20200, 20100,
        20100, 20100]),
      ([0, 0] ++ List.replicate 5 20100 ++ [20200, 20200, 20200] ++ List.replicate 29 30200 ++
        [20200, 20100,
        20100]),
      ([0, 0] ++ List.replicate 6 20100 ++ [20200, 20200] ++ List.replicate 31 30200 ++ [20100,
        20100]),
      ([0, 0] ++ List.replicate 6 20100 ++ [20200, 20200] ++ List.replicate 32 30200 ++ [20200,
        20100]),
      ([0, 0] ++ List.replicate 6 20100 ++ [20200, 20200] ++ List.replicate 19 30200 ++
        List.replicate 4 40300 ++
        List.replicate 11 30200 ++ [20100]),
      ([0, 0] ++ List.replicate 6 20100 ++ [20200, 20200, 20200] ++ List.replicate 16 30200 ++
        List.replicate 4
        40300 ++ [60401, 60401, 40300, 40300, 40300] ++ List.replicate 9 30200 ++ [20200]),
      ([0, 0] ++ List.replicate 7 20100 ++ [20200, 20200] ++ List.replicate 15 30200 ++ [40300,
        40300] ++
        List.replicate 9 60401 ++ [40300, 40300] ++ List.replicate 8 30200),
      ([0, 0] ++ List.replicate 7 20100 ++ [20200, 20200] ++ List.replicate 14 30200 ++ [40300,
        40300] ++
        List.replicate 4 60401 ++ List.replicate 5 70501 ++ List.replicate 4 60401 ++ [40300] ++
          List.replicate 7
        30200),
      ([0, 0] ++ List.replicate 7 20100 ++ [20200, 20200, 20200] ++ List.replicate 13 30200 ++
        [40300, 40300,
        60401, 60401] ++ List.replicate 10 70501 ++ [60401, 60401, 60401, 40300] ++ List.replicate
          6 30200),
      ([0, 0] ++ List.replicate 7 20100 ++ [20200, 20200, 20200] ++ List.replicate 13 30200 ++
        [40300, 40300,
        60401, 60401, 70501, 70501, 80602, 80602, 80602, 90602, 90602, 80602, 80602, 70501, 70501,
          70501, 60401,
        60401, 60401] ++ List.replicate 6 30200),
      ([0, 0] ++ List.replicate 8 20100 ++ [20200, 20200] ++ List.replicate 13 30200 ++ [40300,
        40300, 60401,
        70501, 70501, 80602, 90602, 90602] ++ List.replicate 4 100702 ++ [90602, 90602, 80602,
          80602, 70501, 70501,
        70501, 60401, 40300] ++ List.replicate 5 30200),
      ([0, 0] ++ List.replicate 8 20100 ++ [20200, 20200, 20200] ++ List.replicate 12 30200 ++
        [40300, 40300,
        60401, 70501, 70501, 80602, 90602] ++ List.replicate 8 100702 ++ [90602, 90602, 80602,
          70501, 70501, 70501,
        60401] ++ List.replicate 5 30200),
      ([0, 0] ++ List.replicate 9 20100 ++ [20200, 20200] ++ List.replicate 13 30200 ++ [40300,
        60401, 70501,
        70501, 80602, 100702, 100702, 100702] ++ List.replicate 5 110802 ++ [100702, 100702,
          100702, 90602, 80602,
        80602, 70501, 70501, 60401, 40300] ++ List.replicate 4 30200)]

set_option maxHeartbeats 1000000 in
private def quarterJetCodes4 : List (List ℕ) := [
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
      ([0, 0] ++ List.replicate 25 30200 ++ List.replicate 8 40300 ++ List.replicate 10 30200),
      ([0, 0] ++ List.replicate 24 30200 ++ [40300, 40300] ++ List.replicate 7 70501 ++ [40300,
        40300] ++
        List.replicate 9 30200),
      ([0, 0] ++ List.replicate 24 30200 ++ [40300] ++ List.replicate 11 70501 ++ [40300, 40300]
        ++ List.replicate
        7 30200),
      ([0, 0] ++ List.replicate 23 30200 ++ [40300] ++ List.replicate 14 70501 ++ [40300, 40300]
        ++ List.replicate
        6 30200),
      ([0, 0] ++ List.replicate 23 30200 ++ [40300] ++ List.replicate 16 70501 ++ [40300] ++
        List.replicate 6
        30200),
      ([0, 0] ++ List.replicate 23 30200 ++ [40300] ++ List.replicate 6 70501 ++ List.replicate 4
        110802 ++
        List.replicate 9 70501 ++ List.replicate 5 30200),
      ([0, 0] ++ List.replicate 23 30200 ++ [40300] ++ List.replicate 4 70501 ++ List.replicate 9
        110802 ++
        List.replicate 7 70501 ++ List.replicate 5 30200),
      ([0, 0] ++ List.replicate 24 30200 ++ List.replicate 4 70501 ++ List.replicate 11 110802 ++
        List.replicate 7
        70501 ++ List.replicate 4 30200)]

set_option maxHeartbeats 1000000 in
private def quarterJetCodes5 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 40200],
      [0, 0, 40200, 40200],
      [0, 0, 40200, 40200, 40200],
      ([0, 0] ++ List.replicate 4 40200),
      ([0, 0] ++ List.replicate 5 40200),
      ([0, 0] ++ List.replicate 6 40200),
      ([0, 0] ++ List.replicate 7 40200),
      ([0, 0] ++ List.replicate 8 40200),
      ([0, 0] ++ List.replicate 9 40200),
      ([0, 0] ++ List.replicate 10 40200),
      ([0, 0] ++ List.replicate 11 40200),
      ([0, 0] ++ List.replicate 12 40200),
      ([0, 0] ++ List.replicate 13 40200),
      ([0, 0] ++ List.replicate 14 40200),
      ([0, 0] ++ List.replicate 15 40200),
      ([0, 0] ++ List.replicate 16 40200),
      ([0, 0] ++ List.replicate 17 40200),
      ([0, 0] ++ List.replicate 18 40200),
      ([0, 0] ++ List.replicate 19 40200),
      ([0, 0] ++ List.replicate 20 40200),
      ([0, 0] ++ List.replicate 21 40200),
      ([0, 0] ++ List.replicate 22 40200),
      ([0, 0] ++ List.replicate 23 40200),
      ([0, 0] ++ List.replicate 24 40200),
      ([0, 0] ++ List.replicate 25 40200),
      ([0, 0] ++ List.replicate 26 40200),
      ([0, 0] ++ List.replicate 27 40200),
      ([0, 0] ++ List.replicate 28 40200),
      ([0, 0] ++ List.replicate 29 40200),
      ([0, 0] ++ List.replicate 30 40200),
      ([0, 0] ++ List.replicate 31 40200),
      ([0, 0] ++ List.replicate 32 40200),
      ([0, 0] ++ List.replicate 33 40200),
      ([0, 0] ++ List.replicate 34 40200),
      ([0, 0] ++ List.replicate 20 40200 ++ [40300] ++ List.replicate 14 40200),
      ([0, 0] ++ List.replicate 17 40200 ++ List.replicate 9 40300 ++ List.replicate 10 40200),
      ([0, 0] ++ List.replicate 16 40200 ++ List.replicate 13 40300 ++ List.replicate 8 40200),
      ([0, 0] ++ List.replicate 15 40200 ++ List.replicate 16 40300 ++ List.replicate 7 40200),
      ([0, 0] ++ List.replicate 15 40200 ++ List.replicate 19 40300 ++ List.replicate 5 40200),
      ([0, 0] ++ List.replicate 14 40200 ++ List.replicate 21 40300 ++ List.replicate 5 40200),
      ([0, 0] ++ List.replicate 14 40200 ++ List.replicate 23 40300 ++ List.replicate 4 40200),
      ([0, 0] ++ List.replicate 14 40200 ++ List.replicate 25 40300 ++ [40200, 40200, 40200]),
      ([0, 0] ++ List.replicate 14 40200 ++ List.replicate 27 40300 ++ [40200, 40200]),
      ([0, 0] ++ List.replicate 14 40200 ++ List.replicate 28 40300 ++ [40200, 40200]),
      ([0, 0] ++ List.replicate 14 40200 ++ List.replicate 29 40300 ++ [40200, 40200]),
      ([0, 0] ++ List.replicate 14 40200 ++ List.replicate 14 40300 ++ List.replicate 5 90601 ++
        List.replicate 12
        40300 ++ [40200]),
      ([0, 0] ++ List.replicate 15 40200 ++ List.replicate 12 40300 ++ List.replicate 9 90601 ++
        List.replicate 10
        40300 ++ [40200]),
      ([0, 0] ++ List.replicate 15 40200 ++ List.replicate 12 40300 ++ [90601, 90601] ++
        List.replicate 6 100701 ++
        [90601, 90601, 90601] ++ List.replicate 9 40300 ++ [40200]),
      ([0, 0] ++ List.replicate 16 40200 ++ List.replicate 10 40300 ++ [90601, 90601] ++
        List.replicate 9 100701 ++
        [90601, 90601, 90601] ++ List.replicate 9 40300)]

set_option maxHeartbeats 1000000 in
private def quarterJetCodes6 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 50300],
      [0, 0, 50300, 50300],
      [0, 0, 50300, 50300, 50300],
      ([0, 0] ++ List.replicate 4 50300),
      ([0, 0] ++ List.replicate 5 50300),
      ([0, 0] ++ List.replicate 6 50300),
      ([0, 0] ++ List.replicate 7 50300),
      ([0, 0] ++ List.replicate 8 50300),
      ([0, 0] ++ List.replicate 9 50300),
      ([0, 0] ++ List.replicate 10 50300),
      ([0, 0] ++ List.replicate 11 50300),
      ([0, 0] ++ List.replicate 12 50300),
      ([0, 0] ++ List.replicate 13 50300),
      ([0, 0] ++ List.replicate 14 50300),
      ([0, 0] ++ List.replicate 15 50300),
      ([0, 0] ++ List.replicate 16 50300),
      ([0, 0] ++ List.replicate 17 50300),
      ([0, 0] ++ List.replicate 18 50300),
      ([0, 0] ++ List.replicate 19 50300),
      ([0, 0] ++ List.replicate 20 50300),
      ([0, 0] ++ List.replicate 21 50300),
      ([0, 0] ++ List.replicate 22 50300),
      ([0, 0] ++ List.replicate 23 50300),
      ([0, 0] ++ List.replicate 24 50300),
      ([0, 0] ++ List.replicate 25 50300),
      ([0, 0] ++ List.replicate 26 50300),
      ([0, 0] ++ List.replicate 27 50300),
      ([0, 0] ++ List.replicate 28 50300),
      ([0, 0] ++ List.replicate 29 50300),
      ([0, 0] ++ List.replicate 30 50300),
      ([0, 0] ++ List.replicate 31 50300),
      ([0, 0] ++ List.replicate 32 50300),
      ([0, 0] ++ List.replicate 33 50300),
      ([0, 0] ++ List.replicate 34 50300),
      ([0, 0] ++ List.replicate 35 50300),
      ([0, 0] ++ List.replicate 36 50300),
      ([0, 0] ++ List.replicate 37 50300),
      ([0, 0] ++ List.replicate 38 50300),
      ([0, 0] ++ List.replicate 24 50300 ++ [50400, 50400, 50400] ++ List.replicate 12 50300),
      ([0, 0] ++ List.replicate 22 50300 ++ List.replicate 9 50400 ++ List.replicate 9 50300),
      ([0, 0] ++ List.replicate 21 50300 ++ List.replicate 13 50400 ++ List.replicate 7 50300),
      ([0, 0] ++ List.replicate 20 50300 ++ List.replicate 6 50400 ++ List.replicate 5 70500 ++
        List.replicate 5
        50400 ++ List.replicate 6 50300),
      ([0, 0] ++ List.replicate 20 50300 ++ List.replicate 4 50400 ++ List.replicate 10 70500 ++
        List.replicate 4
        50400 ++ List.replicate 5 50300),
      ([0, 0] ++ List.replicate 20 50300 ++ [50400, 50400, 50400, 70500, 70500, 70500] ++
        List.replicate 4 110701
        ++ List.replicate 6 70500 ++ List.replicate 4 50400 ++ List.replicate 4 50300),
      ([0, 0] ++ List.replicate 20 50300 ++ [50400, 50400, 70500, 70500, 110701, 110701] ++
        List.replicate 6 110801
        ++ [110701] ++ List.replicate 5 70500 ++ [50400, 50400, 50400] ++ List.replicate 4 50300),
      ([0, 0] ++ List.replicate 20 50300 ++ [50400, 50400, 70500, 70500, 110701] ++ List.replicate
        9 110801 ++
        [110701, 110701] ++ List.replicate 4 70500 ++ [50400, 50400, 50400, 50300, 50300, 50300]),
      ([0, 0] ++ List.replicate 20 50300 ++ [50400, 50400, 50400, 70500, 110701] ++ List.replicate
        11 110801 ++
        [110701] ++ List.replicate 6 70500 ++ [50400, 50300, 50300, 50300]),
      ([0, 0] ++ List.replicate 21 50300 ++ [50400, 50400, 70500, 110701] ++ List.replicate 13
        110801 ++ [110701]
        ++ List.replicate 5 70500 ++ [50400, 50300, 50300, 50300])]

set_option maxHeartbeats 1000000 in
private def quarterJetCodes7 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 60300],
      [0, 0, 60300, 60300],
      [0, 0, 60300, 60300, 60300],
      ([0, 0] ++ List.replicate 4 60300),
      ([0, 0] ++ List.replicate 5 60300),
      ([0, 0] ++ List.replicate 6 60300),
      ([0, 0] ++ List.replicate 7 60300),
      ([0, 0] ++ List.replicate 8 60300),
      ([0, 0] ++ List.replicate 9 60300),
      ([0, 0] ++ List.replicate 10 60300),
      ([0, 0] ++ List.replicate 11 60300),
      ([0, 0] ++ List.replicate 12 60300),
      ([0, 0] ++ List.replicate 13 60300),
      ([0, 0] ++ List.replicate 14 60300),
      ([0, 0] ++ List.replicate 15 60300),
      ([0, 0] ++ List.replicate 16 60300),
      ([0, 0] ++ List.replicate 17 60300),
      ([0, 0] ++ List.replicate 18 60300),
      ([0, 0] ++ List.replicate 19 60300),
      ([0, 0] ++ List.replicate 20 60300),
      ([0, 0] ++ List.replicate 21 60300),
      ([0, 0] ++ List.replicate 22 60300),
      ([0, 0] ++ List.replicate 23 60300),
      ([0, 0] ++ List.replicate 24 60300),
      ([0, 0] ++ List.replicate 25 60300),
      ([0, 0] ++ List.replicate 26 60300),
      ([0, 0] ++ List.replicate 27 60300),
      ([0, 0] ++ List.replicate 28 60300),
      ([0, 0] ++ List.replicate 29 60300),
      ([0, 0] ++ List.replicate 30 60300),
      ([0, 0] ++ List.replicate 31 60300),
      ([0, 0] ++ List.replicate 32 60300),
      ([0, 0] ++ List.replicate 33 60300),
      ([0, 0] ++ List.replicate 16 60300 ++ List.replicate 7 60400 ++ List.replicate 11 60300),
      ([0, 0] ++ List.replicate 15 60300 ++ List.replicate 12 60400 ++ List.replicate 8 60300),
      ([0, 0] ++ List.replicate 14 60300 ++ List.replicate 16 60400 ++ List.replicate 6 60300),
      ([0, 0] ++ List.replicate 14 60300 ++ List.replicate 18 60400 ++ List.replicate 5 60300),
      ([0, 0] ++ List.replicate 14 60300 ++ List.replicate 20 60400 ++ List.replicate 4 60300),
      ([0, 0] ++ List.replicate 13 60300 ++ List.replicate 23 60400 ++ [60300, 60300, 60300]),
      ([0, 0] ++ List.replicate 13 60300 ++ List.replicate 12 60400 ++ [70500, 70500, 70500] ++
        List.replicate 9
        60400 ++ [60300, 60300, 60300]),
      ([0, 0] ++ List.replicate 13 60300 ++ List.replicate 9 60400 ++ List.replicate 10 70500 ++
        List.replicate 7
        60400 ++ [60300, 60300]),
      ([0, 0] ++ List.replicate 13 60300 ++ List.replicate 8 60400 ++ List.replicate 13 70500 ++
        List.replicate 6
        60400 ++ [60300, 60300]),
      ([0, 0] ++ List.replicate 13 60300 ++ List.replicate 8 60400 ++ List.replicate 15 70500 ++
        List.replicate 6
        60400 ++ [60300]),
      ([0, 0] ++ List.replicate 14 60300 ++ List.replicate 6 60400 ++ List.replicate 5 70500 ++
        List.replicate 4
        130901 ++ List.replicate 9 70500 ++ List.replicate 5 60400 ++ [60300]),
      ([0, 0] ++ List.replicate 14 60300 ++ List.replicate 7 60400 ++ [70500, 70500, 70500] ++
        List.replicate 8
        130901 ++ List.replicate 8 70500 ++ [60400, 70500, 60400, 60400, 60400]),
      ([0, 0] ++ List.replicate 14 60300 ++ List.replicate 7 60400 ++ [70500, 70500, 70500] ++
        List.replicate 10
        130901 ++ List.replicate 9 70500 ++ [60400, 60400, 60400]),
      ([0, 0] ++ List.replicate 15 60300 ++ List.replicate 6 60400 ++ [70500] ++ List.replicate 14
        130901 ++
        List.replicate 8 70500 ++ [60400, 60400, 60400])]

set_option maxHeartbeats 1000000 in
private def quarterJetCodes8 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 70300],
      [0, 0, 70300, 70300],
      [0, 0, 70300, 70300, 70300],
      ([0, 0] ++ List.replicate 4 70300),
      ([0, 0] ++ List.replicate 5 70300),
      ([0, 0] ++ List.replicate 6 70300),
      ([0, 0] ++ List.replicate 7 70300),
      ([0, 0] ++ List.replicate 8 70300),
      ([0, 0] ++ List.replicate 9 70300),
      ([0, 0] ++ List.replicate 10 70300),
      ([0, 0] ++ List.replicate 11 70300),
      ([0, 0] ++ List.replicate 12 70300),
      ([0, 0] ++ List.replicate 13 70300),
      ([0, 0] ++ List.replicate 14 70300),
      ([0, 0] ++ List.replicate 15 70300),
      ([0, 0] ++ List.replicate 16 70300),
      ([0, 0] ++ List.replicate 17 70300),
      ([0, 0] ++ List.replicate 18 70300),
      ([0, 0] ++ List.replicate 19 70300),
      ([0, 0] ++ List.replicate 20 70300),
      ([0, 0] ++ List.replicate 21 70300),
      ([0, 0] ++ List.replicate 22 70300),
      ([0, 0] ++ List.replicate 23 70300),
      ([0, 0] ++ List.replicate 24 70300),
      ([0, 0] ++ List.replicate 25 70300),
      ([0, 0] ++ List.replicate 26 70300),
      ([0, 0] ++ List.replicate 27 70300),
      ([0, 0] ++ List.replicate 28 70300),
      ([0, 0] ++ List.replicate 29 70300),
      ([0, 0] ++ List.replicate 11 70300 ++ List.replicate 7 70400 ++ List.replicate 12 70300),
      ([0, 0] ++ List.replicate 10 70300 ++ List.replicate 12 70400 ++ List.replicate 9 70300),
      ([0, 0] ++ List.replicate 9 70300 ++ List.replicate 15 70400 ++ List.replicate 8 70300),
      ([0, 0] ++ List.replicate 9 70300 ++ List.replicate 18 70400 ++ List.replicate 6 70300),
      ([0, 0] ++ List.replicate 9 70300 ++ List.replicate 20 70400 ++ List.replicate 5 70300),
      ([0, 0] ++ List.replicate 9 70300 ++ List.replicate 22 70400 ++ List.replicate 4 70300),
      ([0, 0] ++ List.replicate 8 70300 ++ List.replicate 25 70400 ++ [70300, 70300, 70300]),
      ([0, 0] ++ List.replicate 8 70300 ++ List.replicate 26 70400 ++ [70300, 70300, 70300]),
      ([0, 0] ++ List.replicate 8 70300 ++ List.replicate 28 70400 ++ [70300, 70300]),
      ([0, 0] ++ List.replicate 8 70300 ++ List.replicate 30 70400 ++ [70300]),
      ([0, 0] ++ List.replicate 8 70300 ++ List.replicate 15 70400 ++ List.replicate 7 70500 ++
        List.replicate 9
        70400 ++ [70300]),
      ([0, 0] ++ List.replicate 8 70300 ++ List.replicate 14 70400 ++ List.replicate 11 70500 ++
        List.replicate 8
        70400),
      ([0, 0] ++ List.replicate 9 70300 ++ List.replicate 12 70400 ++ List.replicate 14 70500 ++
        List.replicate 7
        70400),
      ([0, 0] ++ List.replicate 9 70300 ++ List.replicate 12 70400 ++ List.replicate 16 70500 ++
        List.replicate 6
        70400),
      ([0, 0] ++ List.replicate 10 70300 ++ List.replicate 11 70400 ++ List.replicate 18 70500 ++
        List.replicate 5
        70400),
      ([0, 0] ++ List.replicate 10 70300 ++ List.replicate 11 70400 ++ List.replicate 19 70500 ++
        [70400, 70500,
        70400, 70400, 70400]),
      ([0, 0] ++ List.replicate 11 70300 ++ List.replicate 9 70400 ++ List.replicate 23 70500 ++
        [70400, 70400,
        70400])]

set_option maxHeartbeats 1000000 in
private def quarterJetCodes9 : List (List ℕ) := [
      [0],
      [0, 0],
      [0, 0, 80400],
      [0, 0, 80400, 80400],
      [0, 0, 80400, 80400, 80400],
      ([0, 0] ++ List.replicate 4 80400),
      ([0, 0] ++ List.replicate 5 80400),
      ([0, 0] ++ List.replicate 6 80400),
      ([0, 0] ++ List.replicate 7 80400),
      ([0, 0] ++ List.replicate 8 80400),
      ([0, 0] ++ List.replicate 9 80400),
      ([0, 0] ++ List.replicate 10 80400),
      ([0, 0] ++ List.replicate 11 80400),
      ([0, 0] ++ List.replicate 12 80400),
      ([0, 0] ++ List.replicate 13 80400),
      ([0, 0] ++ List.replicate 14 80400),
      ([0, 0] ++ List.replicate 15 80400),
      ([0, 0] ++ List.replicate 16 80400),
      ([0, 0] ++ List.replicate 17 80400),
      ([0, 0] ++ List.replicate 18 80400),
      ([0, 0] ++ List.replicate 19 80400),
      ([0, 0] ++ List.replicate 20 80400),
      ([0, 0] ++ List.replicate 21 80400),
      ([0, 0] ++ List.replicate 22 80400),
      ([0, 0] ++ List.replicate 23 80400),
      ([0, 0] ++ List.replicate 24 80400),
      ([0, 0] ++ List.replicate 25 80400),
      ([0, 0] ++ List.replicate 26 80400),
      ([0, 0] ++ List.replicate 27 80400),
      ([0, 0] ++ List.replicate 28 80400),
      ([0, 0] ++ List.replicate 29 80400),
      ([0, 0] ++ List.replicate 30 80400),
      ([0, 0] ++ List.replicate 31 80400),
      ([0, 0] ++ List.replicate 32 80400),
      ([0, 0] ++ List.replicate 33 80400),
      ([0, 0] ++ List.replicate 34 80400),
      ([0, 0] ++ List.replicate 19 80400 ++ List.replicate 6 80500 ++ List.replicate 10 80400),
      ([0, 0] ++ List.replicate 18 80400 ++ List.replicate 10 80500 ++ List.replicate 8 80400),
      ([0, 0] ++ List.replicate 17 80400 ++ List.replicate 13 80500 ++ List.replicate 7 80400),
      ([0, 0] ++ List.replicate 16 80400 ++ List.replicate 16 80500 ++ List.replicate 6 80400),
      ([0, 0] ++ List.replicate 16 80400 ++ List.replicate 18 80500 ++ List.replicate 5 80400),
      ([0, 0] ++ List.replicate 16 80400 ++ List.replicate 20 80500 ++ List.replicate 4 80400),
      ([0, 0] ++ List.replicate 16 80400 ++ List.replicate 10 80500 ++ [80600, 80600, 80600] ++
        List.replicate 9
        80500 ++ [80400, 80400, 80400]),
      ([0, 0] ++ List.replicate 16 80400 ++ List.replicate 8 80500 ++ List.replicate 9 80600 ++
        List.replicate 6
        80500 ++ [80400, 80400, 80400]),
      ([0, 0] ++ List.replicate 16 80400 ++ List.replicate 8 80500 ++ List.replicate 11 80600 ++
        List.replicate 6
        80500 ++ [80400, 80400]),
      ([0, 0] ++ List.replicate 17 80400 ++ List.replicate 6 80500 ++ List.replicate 14 80600 ++
        List.replicate 5
        80500 ++ [80400, 80400]),
      ([0, 0] ++ List.replicate 16 80400 ++ List.replicate 6 80500 ++ List.replicate 17 80600 ++
        List.replicate 4
        80500 ++ [80400, 80400])]

private def quarterJetCodes : ℕ → List (List ℕ)
  | 0 => quarterJetCodes0
  | 1 => quarterJetCodes1
  | 2 => quarterJetCodes2
  | 3 => quarterJetCodes3
  | 4 => quarterJetCodes4
  | 5 => quarterJetCodes5
  | 6 => quarterJetCodes6
  | 7 => quarterJetCodes7
  | 8 => quarterJetCodes8
  | _ => quarterJetCodes9

/-- Decode a finite choice and compute its exact positive-gap reserve. -/
def quarterJets (p l b : ℕ) : Level :=
  let code := ((quarterJetCodes p).getD l []).getD b 0
  let s := code / 10000
  let a := code / 100%100
  let r := code%100
  let M := (s + 2).choose 2
  let P := p * (r + 2).choose 2
  let V := p * r * (r + 1) * (r + 2) / 3
  ⟨s,a,r,a * M * 541806824 + V * 268435455-
    ((a + 2).choose 3 * 1073741824 + s * (s + 1) * (s + 2) / 3 * 268435455+
      a * P * (541806824 - 541806569) + 541806569 * V)⟩

/-- The quadratic row certificates for the primary surfaces. -/
def quarterEprim : ℕ → Envelope
  | 0 => ⟨6, 45180492, 0, 0⟩
  | 1 => ⟨6, 42824880, 3005369, 52685⟩
  | 2 => ⟨6, 40549656, 2845656, 49884⟩
  | 3 => ⟨6, 38359698, 2691936, 47190⟩
  | 4 => ⟨6, 36250124, 2543853, 44593⟩
  | 5 => ⟨6, 34218522, 2401256, 42094⟩
  | 6 => ⟨6, 32264856, 2264119, 39689⟩
  | 7 => ⟨6, 30389184, 2132474, 37382⟩
  | 8 => ⟨6, 28586556, 2005941, 35163⟩
  | _ => ⟨6, 26857080, 1884564, 33036⟩

/-- The quadratic row certificates for the companion surfaces. -/
def quarterEcomp : ℕ → Envelope
  | 0 => ⟨6, 17400960, 0, 0⟩
  | 1 => ⟨6, 16774182, 1248538, 23032⟩
  | 2 => ⟨6, 16155990, 1202322, 22176⟩
  | 3 => ⟨6, 15546432, 1156812, 21348⟩
  | 4 => ⟨6, 14954014, 1112538, 20528⟩
  | 5 => ⟨6, 14370342, 1069018, 19736⟩
  | 6 => ⟨6, 13795128, 1026044, 18940⟩
  | 7 => ⟨6, 13237422, 984514, 18184⟩
  | 8 => ⟨6, 12688014, 943482, 17424⟩
  | _ => ⟨6, 12603150, 919842, 16680⟩

theorem quarter_heads : ∀ j < 56,
    IntegerQuadraticHeads.headMass 1073741824 531935000 268435455 541806569 j
        ≤ quarterCap (min j 9) := by
  decide +kernel

theorem quarter_shapes : ∀ p < 9 + 1,
    Room (quarterPrim p) (quarterEprim p) 1073741824 268435455 541806824 541806569 p ∧
      Room (quarterComp p) (quarterEcomp p) 1073741824 268435455 541806824 541806569 p := by
  decide +kernel

theorem quarter_cuts : ∀ p < 9 + 1,2077872 ≤ quarterL p ∧
    (quarterPrim p).b * (quarterComp p).s + (quarterComp p).b * (quarterPrim p).s ≤ quarterL p ∧
    1 ≤ (quarterComp p).s ∧ (quarterComp p).s < quarterL p + 1 ∧
    ((quarterComp p).s * (quarterL p + 1 - (quarterComp p).s) +
        3 * (quarterL p + 1) * ((quarterComp p).s - 1)) * 1073741824 <
      (quarterL p + 1) * (quarterL p + 1 - (quarterComp p).s) * (541806824 - 268435455) := by
  decide +kernel

theorem quarter_char : ∀ p < 9 + 1,
    max ((2 * (quarterPrim p).b - 2) * ((quarterPrim p).weight 541806824 268435455 p - 1))
      (quarterPrim p).b ≤ 1638423835668 := by
  decide +kernel

private def quarterAlphaRows : ℕ → List ℕ
  | 0 => [0, 0] ++ List.replicate 54 344919
  | 1 => [0, 0] ++ List.replicate 53 309319
  | 2 => [0, 0] ++ List.replicate 52 276982
  | 3 => [0, 0] ++ List.replicate 51 249195
  | 4 => [0, 0] ++ List.replicate 50 205940
  | 5 => [0, 0] ++ List.replicate 49 181379
  | 6 => [0, 0] ++ List.replicate 48 151136
  | 7 => [0, 0] ++ List.replicate 47 119582
  | 8 => [0, 0] ++ List.replicate 46 144222
  | _ => [0, 0] ++ List.replicate 45 132212

def quarterAlpha (p l : ℕ) : ℕ := (quarterAlphaRows p).getD l 0

private def quarterBetaRows : ℕ → List ℕ
  | 0 => [2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195,
    2079195, 2079195,
    2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195,
      2079195, 2079195,
    2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195,
      2079195, 2079195,
    2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195,
      2079195, 2079195,
    2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2079195, 2284350, 2546989]
  | 1 => [2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
    2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2266677, 2545363]
  | 2 => [2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
    2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2148593, 2441483]
  | 3 => [2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
    2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2129788]
  | 4 => [2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
    2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2139397, 2370056, 2493445]
  | 5 => [2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
    2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872]
  | 6 => [2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
    2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2282103,
    2425741, 2508592, 2545352]
  | 7 => [2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
    2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2330876,
      2779161, 3047079,
    3225203, 3428446]
  | 8 => [2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
    2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872]
  | _ => [2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
    2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872,
    2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872, 2077872,
      2077872, 2077872]

def quarterBeta (p l : ℕ) : ℕ := (quarterBetaRows p).getD l 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
-- Reduce the ten shape tables for every residual factor degree in the kernel.
theorem quarter_table : ∀ p < 9 + 1, ∀ l < (quarterPrim p).b + 1,
    quarterL p ≤ quarterBeta p l ∧
    quarterCap p + (quarterPrim p).s + quarterAlpha p l * (quarterComp p).s + quarterBeta p l * l
      ≤ 2147042784 ∧
    ∀ b < l + 1,2 ≤ b → Row 1073741824 268435455 541806824 541806569
      (quarterPrim p) (quarterComp p) p (quarterConfig p) (quarterLevels p) (quarterJets p) l b
      (quarterAlpha p l) (quarterBeta p l) := by
  decide +kernel


#print axioms quarter_config
#print axioms quarter_heads
#print axioms quarter_shapes
#print axioms quarter_cuts
#print axioms quarter_char
#print axioms quarter_table
end ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyQuarterCertificate
