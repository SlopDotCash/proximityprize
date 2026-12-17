/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixHalfRank2

/-! Kernel values of the local-rank slices 44 through 65 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixHalfRank3
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_44 : row 44 = 1412270512 := by decide +kernel
private theorem row_45 : row 45 = 1382921790 := by decide +kernel
private theorem row_46 : row 46 = 1353632418 := by decide +kernel
private theorem row_47 : row 47 = 1324532829 := by decide +kernel
private theorem row_48 : row 48 = 1295500255 := by decide +kernel
private theorem row_49 : row 49 = 1266666576 := by decide +kernel
private theorem row_50 : row 50 = 1237908155 := by decide +kernel
private theorem row_51 : row 51 = 1209358337 := by decide +kernel
private theorem row_52 : row 52 = 1180892598 := by decide +kernel
private theorem row_53 : row 53 = 1152645766 := by decide +kernel
private theorem row_54 : row 54 = 1124492412 := by decide +kernel
private theorem row_55 : row 55 = 1096568865 := by decide +kernel
private theorem row_56 : row 56 = 1068748773 := by decide +kernel
private theorem row_57 : row 57 = 1041169984 := by decide +kernel
private theorem row_58 : row 58 = 1013705205 := by decide +kernel
private theorem row_59 : row 59 = 986493821 := by decide +kernel
private theorem row_60 : row 60 = 959407580 := by decide +kernel
private theorem row_61 : row 61 = 932587422 := by decide +kernel
private theorem row_62 : row 62 = 905904118 := by decide +kernel
private theorem row_63 : row 63 = 879500181 := by decide +kernel
private theorem row_64 : row 64 = 853245387 := by decide +kernel
private theorem row_65 : row 65 = 827283840 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (44 + a)) 22 = 24505436824 := by
  have h0 : sumTo (fun a => row (44 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (44 + a)) 1 = 1412270512 :=
    advance h0 row_44
  have h2 : sumTo (fun a => row (44 + a)) 2 = 2795192302 :=
    advance h1 row_45
  have h3 : sumTo (fun a => row (44 + a)) 3 = 4148824720 :=
    advance h2 row_46
  have h4 : sumTo (fun a => row (44 + a)) 4 = 5473357549 :=
    advance h3 row_47
  have h5 : sumTo (fun a => row (44 + a)) 5 = 6768857804 :=
    advance h4 row_48
  have h6 : sumTo (fun a => row (44 + a)) 6 = 8035524380 :=
    advance h5 row_49
  have h7 : sumTo (fun a => row (44 + a)) 7 = 9273432535 :=
    advance h6 row_50
  have h8 : sumTo (fun a => row (44 + a)) 8 = 10482790872 :=
    advance h7 row_51
  have h9 : sumTo (fun a => row (44 + a)) 9 = 11663683470 :=
    advance h8 row_52
  have h10 : sumTo (fun a => row (44 + a)) 10 = 12816329236 :=
    advance h9 row_53
  have h11 : sumTo (fun a => row (44 + a)) 11 = 13940821648 :=
    advance h10 row_54
  have h12 : sumTo (fun a => row (44 + a)) 12 = 15037390513 :=
    advance h11 row_55
  have h13 : sumTo (fun a => row (44 + a)) 13 = 16106139286 :=
    advance h12 row_56
  have h14 : sumTo (fun a => row (44 + a)) 14 = 17147309270 :=
    advance h13 row_57
  have h15 : sumTo (fun a => row (44 + a)) 15 = 18161014475 :=
    advance h14 row_58
  have h16 : sumTo (fun a => row (44 + a)) 16 = 19147508296 :=
    advance h15 row_59
  have h17 : sumTo (fun a => row (44 + a)) 17 = 20106915876 :=
    advance h16 row_60
  have h18 : sumTo (fun a => row (44 + a)) 18 = 21039503298 :=
    advance h17 row_61
  have h19 : sumTo (fun a => row (44 + a)) 19 = 21945407416 :=
    advance h18 row_62
  have h20 : sumTo (fun a => row (44 + a)) 20 = 22824907597 :=
    advance h19 row_63
  have h21 : sumTo (fun a => row (44 + a)) 21 = 23678152984 :=
    advance h20 row_64
  have h22 : sumTo (fun a => row (44 + a)) 22 = 24505436824 :=
    advance h21 row_65
  exact h22

#print axioms block
end ProximityGap.TaperedPrefixHalfRank3
