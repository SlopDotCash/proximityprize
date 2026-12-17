/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileHalfRank2

/-! Kernel values of the local-rank slices 47 through 68 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileHalfRank3
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_47 : row 47 = 1245880859 := by decide +kernel
private theorem row_48 : row 48 = 1217866006 := by decide +kernel
private theorem row_49 : row 49 = 1189926771 := by decide +kernel
private theorem row_50 : row 50 = 1162193814 := by decide +kernel
private theorem row_51 : row 51 = 1134545082 := by decide +kernel
private theorem row_52 : row 52 = 1107112706 := by decide +kernel
private theorem row_53 : row 53 = 1079773740 := by decide +kernel
private theorem row_54 : row 54 = 1052661804 := by decide +kernel
private theorem row_55 : row 55 = 1025653041 := by decide +kernel
private theorem row_56 : row 56 = 998882578 := by decide +kernel
private theorem row_57 : row 57 = 972225629 := by decide +kernel
private theorem row_58 : row 58 = 945818846 := by decide +kernel
private theorem row_59 : row 59 = 919536496 := by decide +kernel
private theorem row_60 : row 60 = 893516774 := by decide +kernel
private theorem row_61 : row 61 = 867632982 := by decide +kernel
private theorem row_62 : row 62 = 842024876 := by decide +kernel
private theorem row_63 : row 63 = 816564775 := by decide +kernel
private theorem row_64 : row 64 = 791394014 := by decide +kernel
private theorem row_65 : row 65 = 766383911 := by decide +kernel
private theorem row_66 : row 66 = 741677398 := by decide +kernel
private theorem row_67 : row 67 = 717144774 := by decide +kernel
private theorem row_68 : row 68 = 692930586 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (47 + a)) 22 = 21181347462 := by
  have h0 : sumTo (fun a => row (47 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (47 + a)) 1 = 1245880859 :=
    advance h0 row_47
  have h2 : sumTo (fun a => row (47 + a)) 2 = 2463746865 :=
    advance h1 row_48
  have h3 : sumTo (fun a => row (47 + a)) 3 = 3653673636 :=
    advance h2 row_49
  have h4 : sumTo (fun a => row (47 + a)) 4 = 4815867450 :=
    advance h3 row_50
  have h5 : sumTo (fun a => row (47 + a)) 5 = 5950412532 :=
    advance h4 row_51
  have h6 : sumTo (fun a => row (47 + a)) 6 = 7057525238 :=
    advance h5 row_52
  have h7 : sumTo (fun a => row (47 + a)) 7 = 8137298978 :=
    advance h6 row_53
  have h8 : sumTo (fun a => row (47 + a)) 8 = 9189960782 :=
    advance h7 row_54
  have h9 : sumTo (fun a => row (47 + a)) 9 = 10215613823 :=
    advance h8 row_55
  have h10 : sumTo (fun a => row (47 + a)) 10 = 11214496401 :=
    advance h9 row_56
  have h11 : sumTo (fun a => row (47 + a)) 11 = 12186722030 :=
    advance h10 row_57
  have h12 : sumTo (fun a => row (47 + a)) 12 = 13132540876 :=
    advance h11 row_58
  have h13 : sumTo (fun a => row (47 + a)) 13 = 14052077372 :=
    advance h12 row_59
  have h14 : sumTo (fun a => row (47 + a)) 14 = 14945594146 :=
    advance h13 row_60
  have h15 : sumTo (fun a => row (47 + a)) 15 = 15813227128 :=
    advance h14 row_61
  have h16 : sumTo (fun a => row (47 + a)) 16 = 16655252004 :=
    advance h15 row_62
  have h17 : sumTo (fun a => row (47 + a)) 17 = 17471816779 :=
    advance h16 row_63
  have h18 : sumTo (fun a => row (47 + a)) 18 = 18263210793 :=
    advance h17 row_64
  have h19 : sumTo (fun a => row (47 + a)) 19 = 19029594704 :=
    advance h18 row_65
  have h20 : sumTo (fun a => row (47 + a)) 20 = 19771272102 :=
    advance h19 row_66
  have h21 : sumTo (fun a => row (47 + a)) 21 = 20488416876 :=
    advance h20 row_67
  have h22 : sumTo (fun a => row (47 + a)) 22 = 21181347462 :=
    advance h21 row_68
  exact h22

#print axioms block
end ProximityGap.WeightedProfileHalfRank3
