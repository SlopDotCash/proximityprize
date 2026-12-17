/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaDerivativeProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Moving the primary equation at half rate

For the written argument in mca-moving-primary.md, prove the intersection
discount from the packing and log-concavity inequalities. Check the two
large-index charges and the closing comparison with the smaller indices.
The varieties, ranks, volumes and application to witnesses are external. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace ProximityGap.McaMovingPrimary

open McaReservedDegree (k n bls roundUp)
open McaMixedGraph (border coeff)

def A : ℕ := 729172631
def H : ℕ := 4400
def γ := A - (k - 1)
def r : ℕ := 21286092
def dim := 108*A*3815109597 - ((k-1)*327826102314 + n*115891868908)

theorem ranks :
    γ = 192301720 ∧ dim = 4093352025492110 ∧
    γ*(r-1) < dim ∧ dim ≤ γ*r ∧ 4*147*(H+1) < r := by decide

/-- A decreasing log-concave sequence can be used even when entries vanish. -/
private theorem ratio {x y z : ℚ} (hy : 0 ≤ y) (hz : z ≤ y)
    (hl : x*z ≤ y^2) (h : y ≤ (3/20)*x) : z ≤ (3/20)*y := by
  by_cases hx : 0 < x
  · apply le_of_mul_le_mul_left _ hx
    nlinarith [mul_le_mul_of_nonneg_right h hy]
  · linarith

/-- Let a through e be the normalized mixed intersections with one through
five moving factors. Packing the unit boxes forces a lower bound on the
sum of the discarded fixed and moving terms. -/
theorem discount {a b c d e : ℚ} (ha : a ≤ 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcb : c ≤ b) (hdc : d ≤ c) (hed : e ≤ d)
    (l2 : a*c ≤ b^2) (l3 : b*d ≤ c^2) (l4 : c*e ≤ d^2)
    (pack : 120*21286092 ≤ (1545759859041/4) *
      ((1/10)^5 + 5*a*(1/10)^4 + 10*b*(1/10)^3 +
        10*c*(1/10)^2 + 5*d*(1/10) + e)) :
    21/100 ≤ (7/5)*(1-a+b) := by
  by_contra! h
  have h2 : b ≤ (3/20)*a := by linarith
  have h3 := ratio hb hcb l2 h2
  have h4 := ratio hc hdc l3 h3
  have h5 := ratio hd hed l4 h4
  linarith

/-- The tight Newton comparison changes sign one step later. -/
theorem endpoint :
    let s := 170366451409854180582285230
    let b := 6224613957857255105000
    (729200000-A)*b < s ∧ s < (729200001-A)*b := by decide

def overhead :=
  let q := 3*(k*n)^2 + 2*k*n*A + A^2
  let z := 59802656*(coeff A) + q*(6*H*146*4) + (2*k*n+A)*A*(2*H*146)
  40*H + roundUp (27*z + 3*q*11871007539200) (27*A^2)

/-- Use P² W = 33403745349781/32, v P W = 23065954956857/48 and
P⁵ = 1545759859041/4. Round the overhead separately. -/
def shortCap :=
  overhead + roundUp ((k+4)^3 * (3*33403745349781 + 2*23065954956857)) 192

def movingCap :=
  overhead + roundUp ((k+4)^3 * (25*33403745349781 - 42*1545759859041)) 800

theorem high :
    overhead = 37018524531640048576635643253737489 ∧
    shortCap = 117982359613063406530794472616406424780 ∧
    movingCap = 149009898244699792673620564077371371223 := by decide

open McaReservedDegree (Triple hess plus dot fits grad)
open McaMixedGraph (top scale frozen locator)

/-- Updated rows for the two removals before freezing, the first two
ordinary derivative prices and the final pair. All intervening prices
fit in the previous pool after cancelling the common multiplier. -/
def pool := top (hess (H,146,31) (7300,203,87))
  (plus frozen (hess (399,9,3) (15300000,17656,7332)))

def den := 4320*A^2
def reserve := 146*10^34

theorem pool_bounds :
    let one : Triple := (146,H-146,0)
    let two : Triple := (2*64*146-64^2, 2*64*(H-146),
      2*H*146-146^2-2*H*64+64^2)
    fits (scale (4320*(2*k*n+A)*A) one) (scale (coeff A) pool) = true ∧
    fits (scale (2160*border A) two) (scale (coeff A) pool) = true ∧
    fits (scale 540 (grad (H,146,64))) pool = true ∧
    fits (hess (H,62,19) (14000,325,139)) pool = true ∧
    fits McaDerivativeProducts.pool pool = true ∧
    pool.2.2*coeff A ≥ frozen.2.2*coeff A + reserve*den := by decide

/-- Section heights and mixed coefficients with denominator 2592, in
order of index from 32 through 59. The final entry contracts grades 4–6. -/
def rows : List (ℕ × Triple × ℕ) :=
  [(7201,(30212405832,1080981612072,11981415380144),0),
   (6819,(32345802288,1150724820816,12326102150928),0),
   (6470,(34554519600,1222613386128,12671225426752),0),
   (6196,(36838802208,1298594857536,13039432002608),0),
   (5959,(39198894552,1377608737896,13416504086184),0),
   (5737,(41635041072,1458855137232,13792928738080),0),
   (5559,(44147486208,1544011526736,14186376926648),0),
   (5402,(46736474400,1632195772128,14586300031632),0),
   (5255,(49402250088,1722905967672,14987183579656),0),
   (5134,(52145057712,1817346682656,15400410188504),0),
   (5027,(54965141712,1914955087392,15819684810360),0),
   (4927,(57862746528,2015335531152,16240934495632),0),
   (4844,(60838116600,2119448965248,16672332870452),0),
   (4770,(63891496368,2226811766112,17108927237976),0),
   (4702,(67023130272,2337260267088,17548927382056),0),
   (4645,(70233262752,2451436322832,17997154315088),0),
   (4595,(73522138248,2569088010168,18450966665976),0),
   (4549,(76890001200,2689982206128,18908132838592),0),
   (4511,(80337096048,2814733794816,19372880228888),0),
   (4477,(83863667232,2942965936368,19841890523856),0),
   (4448,(87469959192,3074929519392,20316551578036),0),
   (4424,(91156216368,3210760230336,20797320444968),0),
   (4403,(109130489514,3463002845388,20314764122346),219559415304123),
   (4386,(109130489514,3459763320696,20294848048086),219411964191537),
   (4372,(109130489514,3457095476832,20278446575166),219290533863525),
   (4360,(109130489514,3454808753520,20264388169806),219186450725229),
   (4352,(109130489514,3453284271312,20255015899566),219117061966365),
   (4345,(112655411388,3535055242596,20043587477736),264782645659998)]

def price (i : ℕ) :=
  let e := 32+i
  let w := if e < 54 then e else max 58 e
  let (h,row,extra) := rows[i]!
  let q := den*(k+4)^3
  let edge := hess (H,146,w) (h,146,62)
  let active := plus (scale q row) (scale (2592*border A) edge)
  let common := scale (2592*coeff A) pool
  let unit := top active common
  let z := H*unit.1 + 146*unit.2.1 + e*active.2.2 + (62-e)*common.2.2 + q*extra
  40*H + roundUp z (2592*den)

def budget : ℕ := 152968725117636410060394955553767001131
def reduced : ℕ := 151671747682369510882091961351501985909

theorem ceilings :
    40*H + roundUp (coeff A * dot (H,146,62) pool) den ≤ reduced ∧
    (List.range 27).all (fun i => decide (price i ≤ reduced)) = true ∧
    price 22 = reduced ∧ price 27 = budget ∧
    shortCap ≤ budget ∧ movingCap ≤ budget := by decide

def six (d h v w : ℕ) :=
  let l := (2300,d,6)
  roundUp (dot l (hess l (h,v,w))*coeff A) den

def fees := McaDerivativeProducts.fees.take 6 ++
  [locator + six 15 1500000 1496 616, six 20 2300000 2312 1020]

/-- At e=59 only index three is possible. From index four onwards
the reduced prefix applies, and the reserve pays for each survivor. -/
theorem fees_fit :
    (fees.take 2).foldl max 0 ≤ 3*reserve ∧
    (List.range 8).all (fun i =>
      decide (reduced + fees[i]! ≤ budget + (3+i/2)*reserve)) = true ∧
    2^128*budget < bls ∧ n+1-A = 344569194 := by decide

theorem tolerance {p labels : ℕ} (hp : bls ≤ p)
    (h : labels ≤ shortCap ∨ labels ≤ movingCap ∨ labels ≤ budget) :
    2^128*labels < p := by
  have hb : labels ≤ budget := by
    rcases h with h | h | h
    · exact h.trans ceilings.2.2.2.2.1
    · exact h.trans ceilings.2.2.2.2.2
    · exact h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (lt_of_lt_of_le fees_fit.2.2.1 hp)

end ProximityGap.McaMovingPrimary
