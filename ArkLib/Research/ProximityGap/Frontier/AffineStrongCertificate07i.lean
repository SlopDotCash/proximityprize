/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineStrongTable07i
set_option autoImplicit false
namespace ProximityGap.AffineStrongCertificate07i
/-- Local price with unrestricted actual intersection and triple counts. -/
theorem local_price (s a b w H T N44 N34 N33 : ℕ)
    (lo : 5 ≤ s) (hi : s ≤ 19) (ws : w ≤ s) (id : H+w=4*b)
    (pa : 3*a ≤ s*((s-1)/2)) (pair : 3*a+6*b ≤ s.choose 2)
    (pop : 4*b ≤ w*((w-1)/3))
    (tan1 : 8*b ≤ N44+2*w) (tan2 : 16*b ≤ N44+6*w)
    (e44 : N44 ≤ n44 w b) (e34 : N34 ≤ n34 s a b w) (e33 : N33 ≤ n33 s a)
    (five : s=5 → a+2*b ≤ 2) (twelve : s=12 → b=9 → a=0)
    (thirteen : w=13 → b ≤ 10) (fourteen : w=14 → b ≤ 12) (sixteen : w=16 → b ≤ 17) (mixed13 : s=13 → 3*a+8*b ≤ 96)
    (density : (s-1).choose 2 ≤ T) (flags : (s-3)*a+2*(s-4)*b ≤ T)
    (debit : T+a+4*b ≤ s.choose 3)
    (dense : s=5 ∨ (s-5).choose 2 < a+3*b → T+a+4*b=s.choose 3) :
    203*(10000000+11553970*H+2477845*N44+1783600*N34+295805*N33) ≤
      1000000*(203*T+7*a*(s-3)+29*b*(s-4))+
      2030*(61343*a*(s-3)+385715*b*(s-4)) := by
  have lower : floorT s a b ≤ T := by
    unfold floorT
    apply max_le density
    apply max_le flags
    split_ifs with hd
    · have := dense hd; omega
    · exact Nat.zero_le _
  have valid : Valid s a b w :=
    ⟨by omega,pop,by omega,by omega,five,twelve,thirteen,fourteen,sixteen,mixed13,by omega⟩
  have aa : a < s*((s-1)/2)/3+1 := by omega
  have bb : b < (s.choose 2-3*a)/6+1 := by omega
  have raw := table ⟨s-5,by omega⟩
    ⟨a,by simpa only [Nat.sub_add_cancel lo,show s-5+4=s-1 by omega] using aa⟩
    ⟨b,by simpa only [Nat.sub_add_cancel lo] using bb⟩ ⟨w,by change w < s-5+6; omega⟩
    (by simpa only [Nat.sub_add_cancel lo] using valid)
  have cert : Check s a b w := by simpa only [Nat.sub_add_cancel lo] using raw
  unfold Check at cert
  have he : H=4*b-w := by omega
  rw [he]
  omega

/-- The verified point price, with every mixed local capacity state retained. -/
private theorem point_table : ∀ r : Fin 16, ∀ j : Fin 11, 2*r.val+3*j.val ≤ 31 →
    3557894*r.val+16200030*j.val ≤ 26162854+6932382*(j.val-1)+
      1486707*j.val*(j.val-1)+1070160*r.val*j.val+177483*r.val*(r.val-1) := by decide

theorem point_price (r j : ℕ) (cap : 2*r+3*j ≤ 31) :
    3557894*r+16200030*j ≤ 26162854+6932382*(j-1)+
      1486707*j*(j-1)+1070160*r*j+177483*r*(r-1) :=
  point_table ⟨r,by omega⟩ ⟨j,by omega⟩ cap

/-- A finite point certificate for every large plane. -/
theorem large_point (s r j : ℕ) (lo : 20 ≤ s) (hi : s ≤ 32)
    (cap : 2*r+3*j ≤ s-1) : LargePoint s r j := by
  have hh := large_table ⟨s-20,by omega⟩ ⟨r,by omega⟩ ⟨j,by omega⟩
  dsimp only at hh
  simp only [Nat.sub_add_cancel lo,show s-20+19=s-1 by omega] at hh
  exact hh cap

#print axioms local_price
#print axioms point_price
#print axioms large_point
end ProximityGap.AffineStrongCertificate07i
