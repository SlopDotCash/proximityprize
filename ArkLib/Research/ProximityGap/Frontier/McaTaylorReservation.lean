/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaReservedDegree

/-!
# Charge the final factors out of the remaining derivative index

The smaller interpolation spaces have their own populations and ranks.
The finite prices, ranks and coverage by the indicated cases are inputs
from `mca-taylor-reservation.md`. Here the two final factors can occur in
either order. The common six-unit threshold leaves only one extra payment.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace ProximityGap.McaTaylorReservation

open McaReservedDegree (n k bls Triple)

def A : ℕ := 728956929
def H : ℕ := 6516

/-- The recovered Taylor order, jet ceiling, population, first moment,
local rank and sum of division populations. -/
abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def rows : List Row :=
  [(13, 5426, 109304186365909854, 347885248806697287558,
    121965074486138941805, 3746975490746685072),
   (6, 5429, 849901658369457968, 2721947874560141601858,
    936290107963166221805, 55567369926875886441),
   (7, 5429, 849901658369457968, 2721947874560141601858,
    936290107963166221805, 54599217176769224556),
   (2, 5430, 1704692292093771419, 5462636179033222840788,
    1875895915821274621805, 120684429245270872181),
   (14, 5426, 849414902821149854, 2719305765669228447558,
    936290107963166221805, 48735965688303926595),
   (35, 5418, 848111967219228712, 2712240602039761073606,
    936290107742522192843, 30392856928883500065),
   (52, 5412, 256640101971238348, 818450348828447616894,
    284830077877138485325, 2906880833615789349),
   (56, 5411, 279297578137890306, 890793420764371261590,
    309886231019764898595, 2298795620191406899),
   (57, 5411, 290650948732138306, 927098267881443061590,
    322414308250747474595, 2244058914324401647),
   (46, 5415, 279512078211414625, 891954616733206790434,
    309886235120052582031, 4962619264488441154),
   (54, 5412, 279351256871382348, 891083930070030192894,
    309886232457304757325, 2888283337272037407),
   (54, 5412, 279351256871382348, 891083930070030192894,
    309886232457304757325, 2630412566623062766)]

def passes (r : Row) : Bool :=
  let (μ, v, size, moment, rank, lost) := r
  let γ := A - (k - 1)
  let top := 4000*A - (μ - 1)*γ
  decide ((top - 1)/(k - 1) = v ∧ v ≤ 5431 ∧
    (k - 1)*moment + n*rank + γ*lost < top*size)

theorem dimensions :
    (108*A - 1)/(k - 1) = 146 ∧
    108*A*5686061985 = (k - 1)*489115654650 + n*172347379476 + 25833951068646 ∧
    rows.length = 12 ∧ rows.all passes = true := by decide

/-- The limiting signed comparison and its sensitivity to one lost mark. -/
theorem signed_boundary {a : ℕ} (ha : a ≤ 728960000) :
    (728960000 - a)*15384739686949246320 <
      3071*15384739686949246320 + 13958060102835786206 ↔ A ≤ a := by
  unfold A
  omega

/-- Three coordinate prices and the price of all additional grades. -/
abbrev Price := Triple × ℕ

def prices : List Price :=
  [((972118550465689282462188685140260, 42624768464253478777068596214099461,
     1176661704557167888569238233502920702), 0),
   ((2106250006357922832683069372017595, 25745175418406457358199946792651477,
     874340022087941992370332371089229737), 0),
   ((353869123996934177736344846306688, 23518801224751082391379439340109258,
     130105547844226225705224085666224078), 0),
   ((1017132421254611528131888039102250, 95911292622472944137830350598031315,
     592998032542436846440075307408762367), 0),
   ((821084270905642812341990458735413, 41532945702748694233999076501329879,
     1064646576648510238739307952982067127), 0),
   ((1769063693865741171458091500860613, 104120077311403833127030628590026123,
     1211163021668216037241844883437883856), 0),
   ((3860077332694989605402630163062122, 192483221531031739337834471515699509,
     1242035367414001877974017840468588812), 0),
   ((4319749719519209504282081503356699, 196875863001687969534596706205701418,
     1221916717611282333021608823588821948), 8200870316927668364157905767275953890),
   ((4830083685790649809166383444767492, 214676480288953113704528557120441762,
     1161624990584907096743515737381396405), 18828259983434876846460560764497912473),
   ((4363560132466677625597861558592709, 163833519714350070773361964079741941,
     1066628789786908323780868348105517533), 0),
   ((4479738670439261675376330294695430, 152525195088993131111145261073591902,
     949554001634213139151328085477595982), 6416409763806321817717641517592653719),
   ((5098418743230019441828346312836816, 168288919022872092704524073638488006,
     910443451755592666036946883685148616), 15028940919119666836282485060305909468)]

def pool : Triple :=
  (2106250006357922832683069372017595, 104120077311403833127030628590026123,
   1211163021668216037241844883437883856)

def frozen : ℕ := 35747630651257963556972416064500177

/-- Each slot contains its true index and an upper bound for its fee. -/
def slots : List (ℕ × ℕ) :=
  [(0, 0),
   (3, 111500367598890068457656036369147778),
   (3, 637849061009533823054104239633681676),
   (4, 480819035495467681705484550050933902),
   (4, 931767710442511599157288733459928852),
   (5, 5876653347754833005567095484742699592),
   (5, 5640996234633600735995698528186150156),
   (6, 3685497436384430726082309035805451797),
   (6, 13267117323723460466103035905777547233),
   (7, 10436430341186701818562747676935542941),
   (8, 13611398945159995471441246302245726866)]

def extra (j : ℕ) : ℕ := if 6 ≤ j then 61 * 10^35 else 0

def covered (t u : ℕ × ℕ) : Bool :=
  decide (t.1 + u.1 ≤ 8 →
    t.2 + u.2 ≤ (t.1 + u.1)*pool.2.2 + extra (t.1 + u.1))

theorem slot_table : slots.all (fun t => slots.all (covered t)) = true := by decide

/-- Paying two final fees leaves the common index rate on the exact complement. -/
theorem reserve {t u : ℕ × ℕ} (ht : t ∈ slots) (hu : u ∈ slots)
    {r b : ℕ} (hz : t.1 + u.1 ≤ 8) (hs : r + (t.1 + u.1) ≤ b) :
    r * pool.2.2 + t.2 + u.2 ≤ b * pool.2.2 + extra b := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp slot_table t ht) u hu
  unfold covered at hc
  have hf := of_decide_eq_true hc hz
  have hmon : extra (t.1 + u.1) ≤ extra b := by
    unfold extra
    split_ifs <;> omega
  rw [Nat.add_assoc]
  apply le_trans (Nat.add_le_add_left hf _)
  rw [← Nat.add_assoc, ← Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) hmon

def chosen (e : ℕ) (short : Bool) : Price :=
  if e = 0 then ((0, 0, 0), 0)
  else
    let i := if e ≤ 53 then 6 else if e ≤ 58 then 7 else 8
    prices[i + (if short then 3 else 0)]?.getD ((0, 0, 0), 0)

def baseCost (e : ℕ) (short : Bool) : ℕ :=
  let ((a, b, c), tail) := chosen e short
  1000*H + H * max a pool.1 + 146 * max b pool.2.1 + e*c + tail + frozen

def bill (e : ℕ) (short : Bool) : ℕ :=
  baseCost e short + ((62 - e) * pool.2.2 + extra (62 - e))

def cap : ℕ := 154 * 10^36

def within (e : ℕ) : Bool := decide (bill e false ≤ cap ∧ bill e true ≤ cap)

theorem all_cases :
    (prices.take 6).all (fun p => decide (p.1.1 ≤ pool.1 ∧ p.1.2.1 ≤ pool.2.1 ∧
      p.1.2.2 ≤ pool.2.2 ∧ p.2 = 0)) = true ∧ prices.length = 12 ∧
    within 0 = true ∧ (List.range 31).all (fun i => within (i+32)) = true ∧
    2^128*cap < bls ∧ n + 1 - A = 344784896 := by decide

/-- Conditional on the geometric bound for the actual allocation, all choices
of terminal slots, height case and large index meet the target tolerance. -/
theorem tolerance {P labels e r : ℕ} (short : Bool) (hp : bls ≤ P)
    (he : e = 0 ∨ 32 ≤ e ∧ e ≤ 62) {t u : ℕ × ℕ} (ht : t ∈ slots) (hu : u ∈ slots)
    (hz : t.1 + u.1 ≤ 8) (hs : r + (t.1 + u.1) ≤ 62 - e)
    (h : labels ≤ baseCost e short + (r * pool.2.2 + t.2 + u.2)) :
    2^128 * labels < P := by
  obtain ⟨_, _, zero, cases', capLt, _⟩ := all_cases
  have valid : within e = true := by
    rcases he with rfl | ⟨lo, hi⟩
    · exact zero
    · have hv := List.all_eq_true.mp cases' (e-32) (List.mem_range.mpr (by omega))
      change within (e - 32 + 32) = true at hv
      rwa [Nat.sub_add_cancel lo] at hv
  have le : bill e short ≤ cap := by
    unfold within at valid
    have hboth := of_decide_eq_true valid
    cases short
    · exact hboth.1
    · exact hboth.2
  have bound : labels ≤ bill e short :=
    h.trans (Nat.add_le_add_left (reserve ht hu hz hs) _)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (bound.trans le)) (lt_of_lt_of_le capLt hp)

#print axioms dimensions
#print axioms signed_boundary
#print axioms reserve
#print axioms tolerance

end ProximityGap.McaTaylorReservation
