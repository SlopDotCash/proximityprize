/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Domain

/-!
# Folding pairs in the Binius64 domain

Even and odd indices select the two points that map to one point in the next domain.
-/

@[expose] public section

namespace Binius.Binius64

/-- The even point of a folding pair is its additive-NTT twiddle. -/
theorem gaoMateerPoint_even (d j : Nat) (h : d + 1 ≤ 128) :
    gaoMateerPoint (d + 1) (2 * j) = gaoMateerTwiddle d j :=
  AdditiveNTT.GaoMateer.point_even gaoMateerBasis gaoMateerBasis_zero d j h

/-- The odd point of a folding pair is the twiddle plus one. -/
theorem gaoMateerPoint_odd (d j : Nat) (h : d + 1 ≤ 128) :
    gaoMateerPoint (d + 1) (2 * j + 1) = gaoMateerTwiddle d j + 1 :=
  AdditiveNTT.GaoMateer.point_odd gaoMateerBasis gaoMateerBasis_zero d j h

/-- The folding map sends the even point of each pair to its indexed point in the
domain of half the size. -/
theorem gaoMateerStep_twiddle (d j : Nat) (h : d + 1 ≤ 128) :
    gaoMateerStep (gaoMateerTwiddle d j) = gaoMateerPoint d j :=
  AdditiveNTT.GaoMateer.step_twiddle gaoMateerStep gaoMateerSeed gaoMateerStep_eq d j h

end Binius.Binius64
