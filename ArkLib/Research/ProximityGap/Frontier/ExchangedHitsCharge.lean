/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Exchange ratio identity and two-unit neighbor charge allocation

Standalone Mathlib-only formalization of §2 of
`docs/research/proximity-gap/exchanged-hits.md` (lines `65–120`), which is also cited
by `docs/research/proximity-gap/coupled-half-fibres.md` (line `204`) as the charge
rule giving every exchange at least two units with zero charge on antipodal outside
pairs.

Main results (over an arbitrary field `F`):
1. **`locator` and `exchange_ratio_identity`:** for finite sets `A, A' ⊆ F` with
   `C = A ∩ A'`, `D = A \ A'`, `T = A' \ A`, if `g - f = lam • locator C` (`lam ≠ 0`)
   and `g` matches `y` at distinct `u, v ∈ T` with nonzero residuals
   `r u = y u - f u`, `r v = y v - f v`, then
   `∏ x ∈ D, (x - u) / (x - v) = ((locator A).eval u * r v) / ((locator A).eval v * r u)`.
2. **`neighbor_unique_of_removed_triple`:** fixing `C = A \ D` and one new hit `u`
   where `(locator C).eval u ≠ 0` uniquely determines `lam` and the neighbor `g`.
3. **`pairCharge`, `pairCharge_symm`, `pairCharge_neg`, `charge_allocation_ge_two`,
   `finset_charge_allocation_ge_four`:** over any field `F` with `(2 : F) ≠ 0`, for
   any disjoint triples `D, T ⊆ F \ {0}`, the symmetric charge rule assigns `0` to
   every antipodal pair `{u, -u}` and total charge at least `2` across the three
   unordered pairs of `T` (equivalently at least `4` summed over ordered distinct
   pairs in `T`).

Note: Closes §2 of `exchanged-hits.md` unconditionally over any field of
characteristic `≠ 2`. Finite BLS/length-64/128 charge maxima and connecting to
`RankReview.listAnswer` remain open.
-/

set_option autoImplicit false

namespace ProximityGap.ExchangedHitsCharge

open Polynomial Finset
open scoped BigOperators

section ExchangeIdentity

variable {F : Type*} [Field F]

/-- Monic vanishing polynomial (locator) `L_S(X) = ∏_{s ∈ S} (X - s)`. -/
noncomputable def locator (S : Finset F) : F[X] :=
  ∏ s ∈ S, (X - C s)

lemma eval_locator (S : Finset F) (x : F) :
    (locator S).eval x = ∏ s ∈ S, (x - s) := by
  classical
  unfold locator
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ih]

lemma eval_locator_ne_zero {S : Finset F} {x : F} (hx : x ∉ S) :
    (locator S).eval x ≠ 0 := by
  rw [eval_locator]
  exact Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr fun h => hx (h ▸ hs)

/-- Uniqueness of the neighbor determined by a fixed common hit set `C` and one
outside residual: `g₁ - f = lam₁ • locator C` and `g₂ - f = lam₂ • locator C`
agreeing at `u ∉ C` coincide. -/
theorem neighbor_unique_of_removed_triple {S : Finset F} {f g₁ g₂ y : F[X]}
    {lam₁ lam₂ u : F}
    (h1 : g₁ - f = Polynomial.C lam₁ * locator S)
    (h2 : g₂ - f = Polynomial.C lam₂ * locator S)
    (hu : u ∉ S) (he1 : g₁.eval u = y.eval u) (he2 : g₂.eval u = y.eval u) :
    lam₁ = lam₂ ∧ g₁ = g₂ := by
  have hLC : (locator S).eval u ≠ 0 := eval_locator_ne_zero hu
  have hev1 : lam₁ * (locator S).eval u = y.eval u - f.eval u := by
    have := congr_arg (Polynomial.eval u) h1
    simpa [he1] using this.symm
  have hev2 : lam₂ * (locator S).eval u = y.eval u - f.eval u := by
    have := congr_arg (Polynomial.eval u) h2
    simpa [he2] using this.symm
  have hlam : lam₁ = lam₂ := mul_right_cancel₀ hLC (hev1.trans hev2.symm)
  refine ⟨hlam, ?_⟩
  rw [hlam] at h1
  exact sub_left_inj.mp (h1.trans h2.symm)

/-- Equation (2) of `exchanged-hits.md`: for `A, A' ⊆ F` with `C = A ∩ A'`,
`D = A \ A'`, `T = A' \ A`, a neighbor `g - f = lam • locator C` (`lam ≠ 0`)
matching `y` at `u, v ∈ T` satisfies
`∏ x ∈ D, (x - u) / (x - v) = (L_A(u) * r v) / (L_A(v) * r u)`. -/
theorem exchange_ratio_identity [DecidableEq F] {A A' : Finset F} {f g : F[X]} {y : F → F}
    {lam u v : F}
    (hdiff : g - f = Polynomial.C lam * locator (A ∩ A'))
    (hlam : lam ≠ 0)
    (hu : u ∈ A' \ A) (hv : v ∈ A' \ A)
    (hgu : g.eval u = y u) (hgv : g.eval v = y v) :
    let r : F → F := fun x => y x - f.eval x
    ∏ x ∈ A \ A', (x - u) / (x - v) =
      ((locator A).eval u * r v) / ((locator A).eval v * r u) := by
  dsimp only
  set Cset := A ∩ A'
  set D := A \ A'
  have huA : u ∉ A := (Finset.mem_sdiff.mp hu).2
  have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
  have huC : u ∉ Cset := fun h => huA (Finset.mem_inter.mp h).1
  have hvC : v ∉ Cset := fun h => hvA (Finset.mem_inter.mp h).1
  have hdisj : Disjoint Cset D := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : Cset ∪ D = A := by
    ext x; simp only [Finset.mem_union, Cset, D, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : x ∈ A' <;> simp [h]
  have hloc_split : ∀ x : F, (locator A).eval x = (locator Cset).eval x * (locator D).eval x := by
    intro x
    rw [eval_locator, eval_locator, eval_locator, ← Finset.prod_union hdisj, hunion]
  have hres : ∀ x : F, g.eval x = y x → y x - f.eval x = lam * (locator Cset).eval x := by
    intro x hx
    have := congr_arg (Polynomial.eval x) hdiff
    simpa [hx] using this
  have hru : y u - f.eval u = lam * (locator Cset).eval u := hres u hgu
  have hrv : y v - f.eval v = lam * (locator Cset).eval v := hres v hgv
  have hLCu : (locator Cset).eval u ≠ 0 := eval_locator_ne_zero huC
  have hLCv : (locator Cset).eval v ≠ 0 := eval_locator_ne_zero hvC
  have hLDv : (locator D).eval v ≠ 0 := eval_locator_ne_zero fun h => hvA (Finset.mem_sdiff.mp h).1
  have hprod_neg : ∏ x ∈ D, (x - u) / (x - v) = (locator D).eval u / (locator D).eval v := by
    rw [eval_locator, eval_locator, ← Finset.prod_div_distrib]
    have hflip : ∀ x : F, (x - u) / (x - v) = (u - x) / (v - x) := by
      intro x
      have h1 : x - u = -(u - x) := by ring
      have h2 : x - v = -(v - x) := by ring
      rw [h1, h2, neg_div_neg_eq]
    exact Finset.prod_congr rfl fun x _ => hflip x
  rw [hprod_neg, hloc_split u, hloc_split v, hru, hrv]
  field_simp [hlam, hLCu, hLCv, hLDv]

end ExchangeIdentity

section ChargeAllocation

/-- Helper: two distinct unordered pairs inside a 3-element set share an element. -/
private lemma triple_pairs_share {α : Type*} {a b c e d₁ d₂ d₃ : α}
    (ha : a = d₁ ∨ a = d₂ ∨ a = d₃) (hb : b = d₁ ∨ b = d₂ ∨ b = d₃)
    (hc : c = d₁ ∨ c = d₂ ∨ c = d₃) (he : e = d₁ ∨ e = d₂ ∨ e = d₃)
    (hab : a ≠ b) (hce : c ≠ e) :
    (a = c ∧ b = e) ∨ (a = e ∧ b = c) ∨
    (a = c ∧ b ≠ e) ∨ (a = e ∧ b ≠ c) ∨ (b = c ∧ a ≠ e) ∨ (b = e ∧ a ≠ c) := by
  by_cases hac : a = c
  · by_cases hbe : b = e
    · exact Or.inl ⟨hac, hbe⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hac, hbe⟩))
  by_cases hae : a = e
  · by_cases hbc : b = c
    · exact Or.inr (Or.inl ⟨hae, hbc⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hae, hbc⟩)))
  by_cases hbc : b = c
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, hae⟩))))
  by_cases hbe : b = e
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbe, hac⟩))))
  exfalso
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
  first | exact hab rfl | exact hce rfl | exact hac rfl | exact hae rfl
        | exact hbc rfl | exact hbe rfl

variable {F : Type*} [Field F]

/-- Outside pair `{u, v}` is reflected by `D` if two distinct `a, b ∈ D` satisfy `a * b = u * v`. -/
def isReflected (D : Finset F) (u v : F) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ a * b = u * v

/-- `D` contains an antipodal pair `{a, -a}`. -/
def hasAntipodal (D : Finset F) : Prop :=
  ∃ a ∈ D, -a ∈ D

/-- Denominator-free version of the nonreflected double-charge test: some distinct `a, b ∈ D`
satisfy `a / b ∈ {u / v, v / u}` or `a * b = -u * v`. -/
def hasRatioOrNegProd (D : Finset F) (u v : F) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ (a * v = b * u ∨ a * u = b * v ∨ a * b = -(u * v))

/-- The §2 charge assigned to an outside pair `{u, v}` with respect to removed triple `D`. -/
noncomputable def pairCharge (D : Finset F) (u v : F) : ℕ :=
  open scoped Classical in
  if v = -u then 0
  else if isReflected D u v then
    if hasAntipodal D ∨ (-u ∈ D ∧ -v ∈ D) then 1 else 0
  else if hasRatioOrNegProd D u v then 2 else 1

lemma pairCharge_neg (D : Finset F) (u : F) : pairCharge D u (-u) = 0 := by
  unfold pairCharge; simp

lemma pairCharge_symm (D : Finset F) (u v : F) : pairCharge D u v = pairCharge D v u := by
  classical
  have hanti : (v = -u) ↔ (u = -v) := by
    constructor <;> intro h <;> linear_combination h
  have href : isReflected D u v ↔ isReflected D v u := by
    simp only [isReflected, mul_comm u v]
  have hrat : hasRatioOrNegProd D u v ↔ hasRatioOrNegProd D v u := by
    simp only [hasRatioOrNegProd, mul_comm u v]
    constructor <;> rintro ⟨a, ha, b, hb, hab, h⟩ <;> exact ⟨a, ha, b, hb, hab, by tauto⟩
  have hmem : (-u ∈ D ∧ -v ∈ D) ↔ (-v ∈ D ∧ -u ∈ D) := and_comm
  unfold pairCharge
  simp only [hanti, href, hrat, hmem]

/-- Case of a reflected pair against a nonreflected pair sharing product up to sign. -/
private lemma charge_ge_two_antipodal_triple (h2 : (2 : F) ≠ 0)
    {d₁ d₂ d₃ u w : F}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hd3 : d₃ ≠ 0)
    (hwu : w ≠ u) (hwnu : w ≠ -u) :
    let D : Finset F := open scoped Classical in {d₁, d₂, d₃}
    2 ≤ pairCharge D u (-u) + pairCharge D u w + pairCharge D (-u) w := by
  classical
  dsimp only
  set D : Finset F := {d₁, d₂, d₃}
  rw [pairCharge_neg, zero_add]
  have h1 : w ≠ -u := hwnu
  by_cases hr1 : isReflected D u w
  · by_cases hr2 : isReflected D (-u) w
    · rcases hr1 with ⟨a, ha, b, hb, hab, hprod1⟩
      rcases hr2 with ⟨c, hc, e, he, hce, hprod2⟩
      have hpa : a = d₁ ∨ a = d₂ ∨ a = d₃ := by simpa [D] using ha
      have hpb : b = d₁ ∨ b = d₂ ∨ b = d₃ := by simpa [D] using hb
      have hpc : c = d₁ ∨ c = d₂ ∨ c = d₃ := by simpa [D] using hc
      have hpe : e = d₁ ∨ e = d₂ ∨ e = d₃ := by simpa [D] using he
      have han : ∀ x ∈ D, x ≠ 0 := by
        intro x hx; rcases (by simpa [D] using hx : x = d₁ ∨ x = d₂ ∨ x = d₃) with rfl | rfl | rfl
        · exact hd1
        · exact hd2
        · exact hd3
      have hanti : hasAntipodal D := by
        rcases triple_pairs_share hpa hpb hpc hpe hab hce with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exfalso
          have h0 : (2 : F) * (a * b) = 0 := by linear_combination hprod1 + hprod2
          exact mul_ne_zero h2 (mul_ne_zero (han a ha) (han b hb)) h0
        · exfalso
          have h0 : (2 : F) * (a * b) = 0 := by linear_combination hprod1 + hprod2
          exact mul_ne_zero h2 (mul_ne_zero (han a ha) (han b hb)) h0
        · refine ⟨b, hb, ?_⟩
          have : e = -b := mul_left_cancel₀ (han a ha) (by linear_combination hprod1 + hprod2)
          rwa [← this]
        · refine ⟨b, hb, ?_⟩
          have : c = -b := mul_left_cancel₀ (han a ha) (by linear_combination hprod1 + hprod2)
          rwa [← this]
        · refine ⟨a, ha, ?_⟩
          have : e = -a := mul_left_cancel₀ (han b hb) (by linear_combination hprod1 + hprod2)
          rwa [← this]
        · refine ⟨a, ha, ?_⟩
          have : c = -a := mul_left_cancel₀ (han b hb) (by linear_combination hprod1 + hprod2)
          rwa [← this]
      have hr1' : isReflected D u w := ⟨a, ha, b, hb, hab, hprod1⟩
      have hr2' : isReflected D (-u) w := ⟨c, hc, e, he, hce, hprod2⟩
      have hc1 : pairCharge D u w = 1 := by
        unfold pairCharge; simp [h1, hr1', hanti]
      have hc2 : pairCharge D (-u) w = 1 := by
        unfold pairCharge; simp [hwu, hr2', hanti]
      omega
    · obtain ⟨a, ha, b, hb, hab, hprod1⟩ := hr1
      have hrat : hasRatioOrNegProd D (-u) w :=
        ⟨a, ha, b, hb, hab, Or.inr (Or.inr (by linear_combination hprod1))⟩
      have hc2 : pairCharge D (-u) w = 2 := by
        unfold pairCharge; simp [hwu, hr2, hrat]
      omega
  · by_cases hr2 : isReflected D (-u) w
    · obtain ⟨a, ha, b, hb, hab, hprod2⟩ := hr2
      have hrat : hasRatioOrNegProd D u w :=
        ⟨a, ha, b, hb, hab, Or.inr (Or.inr (by linear_combination hprod2))⟩
      have hc1 : pairCharge D u w = 2 := by
        unfold pairCharge; simp [h1, hr1, hrat]
      omega
    · have hc1 : 1 ≤ pairCharge D u w := by
        unfold pairCharge; simp only [h1, hr1, ↓reduceIte]; split_ifs <;> omega
      have hc2 : 1 ≤ pairCharge D (-u) w := by
        have h2' : w ≠ -(-u) := by simpa using hwu
        unfold pairCharge; simp only [h2', hr2, ↓reduceIte]; split_ifs <;> omega
      omega

/-- Helper: product of two distinct elements in `{d₁, d₂, d₃}` is one of the 3 pair products. -/
private lemma pair_prod_of_mem_triple {a b d₁ d₂ d₃ : F}
    (ha : a = d₁ ∨ a = d₂ ∨ a = d₃) (hb : b = d₁ ∨ b = d₂ ∨ b = d₃) (hab : a ≠ b) :
    a * b = d₁ * d₂ ∨ a * b = d₁ * d₃ ∨ a * b = d₂ * d₃ := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (mul_comm _ _)
  · exact (hab rfl).elim
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (mul_comm _ _))
  · exact Or.inr (Or.inr (mul_comm _ _))
  · exact (hab rfl).elim

/-- Helper: if `D = {d₁, d₂, d₃}` reflects all three pairs of `{t₁, t₂, t₃}` with
pairwise distinct nonzero `tᵢ` disjoint from `D`, then `-t₁, -t₂, -t₃ ∈ D`. -/
private lemma neg_mem_of_all_reflected
    {d₁ d₂ d₃ t₁ t₂ t₃ : F}
    (ht1 : t₁ ≠ 0) (ht2 : t₂ ≠ 0) (ht3 : t₃ ≠ 0)
    (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃)
    (hd_ne_t : ∀ d ∈ (open scoped Classical in ({d₁, d₂, d₃} : Finset F)),
      d ≠ t₁ ∧ d ≠ t₂ ∧ d ≠ t₃)
    (hr12 : isReflected (open scoped Classical in ({d₁, d₂, d₃} : Finset F)) t₁ t₂)
    (hr13 : isReflected (open scoped Classical in ({d₁, d₂, d₃} : Finset F)) t₁ t₃)
    (hr23 : isReflected (open scoped Classical in ({d₁, d₂, d₃} : Finset F)) t₂ t₃) :
    open scoped Classical in
    -t₁ ∈ ({d₁, d₂, d₃} : Finset F) ∧
    -t₂ ∈ ({d₁, d₂, d₃} : Finset F) ∧
    -t₃ ∈ ({d₁, d₂, d₃} : Finset F) := by
  classical
  set D : Finset F := {d₁, d₂, d₃}
  have solve : ∀ {x y z : F}, x ∈ D → y ∈ D → z ∈ D →
      x * y = t₁ * t₂ → x * z = t₁ * t₃ → y * z = t₂ * t₃ →
      -t₁ ∈ D ∧ -t₂ ∈ D ∧ -t₃ ∈ D := by
    intro x y z hx hy hz hxy hxz hyz
    have hsq : (x - t₁) * (x + t₁) = 0 := by
      have hx2 : x ^ 2 * (t₂ * t₃) = t₁ ^ 2 * (t₂ * t₃) := by
        calc x ^ 2 * (t₂ * t₃) = x ^ 2 * (y * z) := by rw [hyz]
          _ = (x * y) * (x * z) := by ring
          _ = (t₁ * t₂) * (t₁ * t₃) := by rw [hxy, hxz]
          _ = t₁ ^ 2 * (t₂ * t₃) := by ring
      have : x ^ 2 = t₁ ^ 2 := mul_right_cancel₀ (mul_ne_zero ht2 ht3) hx2
      linear_combination this
    have hxt1 : x = -t₁ := by
      rcases mul_eq_zero.mp hsq with h | h
      · exact ((hd_ne_t x hx).1 (sub_eq_zero.mp h)).elim
      · exact eq_neg_of_add_eq_zero_left h
    have hyt2 : y = -t₂ := mul_left_cancel₀ ht1 (by linear_combination -hxy + y * hxt1)
    have hzt3 : z = -t₃ := mul_left_cancel₀ ht1 (by linear_combination -hxz + z * hxt1)
    exact ⟨hxt1 ▸ hx, hyt2 ▸ hy, hzt3 ▸ hz⟩
  have h12 : t₁ * t₂ = d₁ * d₂ ∨ t₁ * t₂ = d₁ * d₃ ∨ t₁ * t₂ = d₂ * d₃ := by
    obtain ⟨a, ha, b, hb, hab, hp⟩ := hr12
    rw [← hp]; exact pair_prod_of_mem_triple (by simpa [D] using ha) (by simpa [D] using hb) hab
  have h13 : t₁ * t₃ = d₁ * d₂ ∨ t₁ * t₃ = d₁ * d₃ ∨ t₁ * t₃ = d₂ * d₃ := by
    obtain ⟨a, ha, b, hb, hab, hp⟩ := hr13
    rw [← hp]; exact pair_prod_of_mem_triple (by simpa [D] using ha) (by simpa [D] using hb) hab
  have h23 : t₂ * t₃ = d₁ * d₂ ∨ t₂ * t₃ = d₁ * d₃ ∨ t₂ * t₃ = d₂ * d₃ := by
    obtain ⟨a, ha, b, hb, hab, hp⟩ := hr23
    rw [← hp]; exact pair_prod_of_mem_triple (by simpa [D] using ha) (by simpa [D] using hb) hab
  have hm1 : d₁ ∈ D := by simp [D]
  have hm2 : d₂ ∈ D := by simp [D]
  have hm3 : d₃ ∈ D := by simp [D]
  have hne1 : t₁ * t₂ ≠ t₁ * t₃ := fun h => ht23 (mul_left_cancel₀ ht1 h)
  have hne2 : t₁ * t₂ ≠ t₂ * t₃ := fun h => ht13 (mul_right_cancel₀ ht2 (by linear_combination h))
  have hne3 : t₁ * t₃ ≠ t₂ * t₃ := fun h => ht12 (mul_right_cancel₀ ht3 h)
  rcases h12 with p12 | p12 | p12 <;>
  rcases h13 with p13 | p13 | p13 <;>
  rcases h23 with p23 | p23 | p23
  all_goals
    first
    | exact (hne1 (p12.trans p13.symm)).elim
    | exact (hne2 (p12.trans p23.symm)).elim
    | exact (hne3 (p13.trans p23.symm)).elim
    | exact solve hm1 hm2 hm3 (by linear_combination -p12)
        (by linear_combination -p13) (by linear_combination -p23)
    | exact solve hm1 hm3 hm2 (by linear_combination -p12)
        (by linear_combination -p13) (by linear_combination -p23)
    | exact solve hm2 hm1 hm3 (by linear_combination -p12)
        (by linear_combination -p13) (by linear_combination -p23)
    | exact solve hm2 hm3 hm1 (by linear_combination -p12)
        (by linear_combination -p13) (by linear_combination -p23)
    | exact solve hm3 hm1 hm2 (by linear_combination -p12)
        (by linear_combination -p13) (by linear_combination -p23)
    | exact solve hm3 hm2 hm1 (by linear_combination -p12)
        (by linear_combination -p13) (by linear_combination -p23)

/-- Helper: when no pair in `T` is antipodal and only `{v, w}` is nonreflected,
`{v, w}` receives charge `2`. -/
private lemma charge_two_of_two_reflected {d₁ d₂ d₃ u v w : F}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hd3 : d₃ ≠ 0)
    (hu : u ≠ 0) (hvw : v ≠ w) (hwnv : w ≠ -v)
    (hr1 : isReflected (open scoped Classical in ({d₁, d₂, d₃} : Finset F)) u v)
    (hr2 : isReflected (open scoped Classical in ({d₁, d₂, d₃} : Finset F)) u w)
    (hnr : ¬ isReflected (open scoped Classical in ({d₁, d₂, d₃} : Finset F)) v w) :
    2 ≤ pairCharge (open scoped Classical in ({d₁, d₂, d₃} : Finset F)) v w := by
  classical
  set D : Finset F := {d₁, d₂, d₃}
  obtain ⟨a, ha, b, hb, hab, hp1⟩ := hr1
  obtain ⟨c, hc, e, he, hce, hp2⟩ := hr2
  have han : ∀ x ∈ D, x ≠ 0 := by
    intro x hx; rcases (by simpa [D] using hx : x = d₁ ∨ x = d₂ ∨ x = d₃) with rfl | rfl | rfl
    · exact hd1
    · exact hd2
    · exact hd3
  have hpa : a = d₁ ∨ a = d₂ ∨ a = d₃ := by simpa [D] using ha
  have hpb : b = d₁ ∨ b = d₂ ∨ b = d₃ := by simpa [D] using hb
  have hpc : c = d₁ ∨ c = d₂ ∨ c = d₃ := by simpa [D] using hc
  have hpe : e = d₁ ∨ e = d₂ ∨ e = d₃ := by simpa [D] using he
  have hrat : hasRatioOrNegProd D v w := by
    rcases triple_pairs_share hpa hpb hpc hpe hab hce with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩
    · exact (hvw (mul_left_cancel₀ hu (hp1.symm.trans hp2))).elim
    · exact (hvw (mul_left_cancel₀ hu (by linear_combination -hp1 + hp2))).elim
    · exact ⟨b, hb, e, he, hne, Or.inl (mul_left_cancel₀ (han a ha)
        (by linear_combination w * hp1 - v * hp2))⟩
    · exact ⟨b, hb, c, hc, hne, Or.inl (mul_left_cancel₀ (han a ha)
        (by linear_combination w * hp1 - v * hp2))⟩
    · exact ⟨a, ha, e, he, hne, Or.inl (mul_left_cancel₀ (han b hb)
        (by linear_combination w * hp1 - v * hp2))⟩
    · exact ⟨a, ha, c, hc, hne, Or.inl (mul_left_cancel₀ (han b hb)
        (by linear_combination w * hp1 - v * hp2))⟩
  have hnr' : ¬ isReflected D v w := hnr
  have hc : pairCharge D v w = 2 := by
    unfold pairCharge; simp [hwnv, hnr', hrat]
  omega

/-- Main theorem of `exchanged-hits.md` §2: over any field `F` with `(2 : F) ≠ 0`,
for any disjoint triples `D = {d₁, d₂, d₃}` and `T = {t₁, t₂, t₃}` in `F \ {0}`,
the total charge over the three unordered pairs of `T` is at least `2`. -/
theorem charge_allocation_ge_two (h2 : (2 : F) ≠ 0)
    {d₁ d₂ d₃ t₁ t₂ t₃ : F}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hd3 : d₃ ≠ 0)
    (ht1 : t₁ ≠ 0) (ht2 : t₂ ≠ 0) (ht3 : t₃ ≠ 0)
    (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃)
    (hdisj : open scoped Classical in
      Disjoint ({d₁, d₂, d₃} : Finset F) ({t₁, t₂, t₃} : Finset F)) :
    let D : Finset F := open scoped Classical in {d₁, d₂, d₃}
    2 ≤ pairCharge D t₁ t₂ + pairCharge D t₁ t₃ + pairCharge D t₂ t₃ := by
  classical
  dsimp only
  set D : Finset F := {d₁, d₂, d₃}
  by_cases ha12 : t₂ = -t₁
  · subst ha12
    have h := charge_ge_two_antipodal_triple h2 hd1 hd2 hd3 ht13.symm ht23.symm
    dsimp only at h
    convert h using 2
  by_cases ha13 : t₃ = -t₁
  · subst ha13
    have h := charge_ge_two_antipodal_triple h2 hd1 hd2 hd3 ht12.symm ht23
    dsimp only at h
    rw [pairCharge_symm _ (-t₁) t₂] at h
    have heq : ({d₁, d₂, d₃} : Finset F) = D := by ext x; simp [D]
    rw [heq] at h; omega
  by_cases ha23 : t₃ = -t₂
  · subst ha23
    have h := charge_ge_two_antipodal_triple h2 hd1 hd2 hd3 ht12 ht13
    dsimp only at h
    rw [pairCharge_symm _ t₂ t₁, pairCharge_symm _ (-t₂) t₁] at h
    have heq : ({d₁, d₂, d₃} : Finset F) = D := by ext x; simp [D]
    rw [heq] at h; omega
  have heqD : ({d₁, d₂, d₃} : Finset F) = D := by ext x; simp [D]
  have hd_ne_t : ∀ d ∈ D, d ≠ t₁ ∧ d ≠ t₂ ∧ d ≠ t₃ := fun d hd => by
    have hn := Finset.disjoint_left.mp hdisj hd
    exact ⟨fun h => hn (by simp [h]), fun h => hn (by simp [h]), fun h => hn (by simp [h])⟩
  have hge1 : ∀ u v : F, v ≠ -u → ¬ isReflected D u v → 1 ≤ pairCharge D u v := by
    intro u v h1 h2'; unfold pairCharge; simp only [h1, h2', ↓reduceIte]; split_ifs <;> omega
  by_cases hr12 : isReflected D t₁ t₂
  · by_cases hr13 : isReflected D t₁ t₃
    · by_cases hr23 : isReflected D t₂ t₃
      · have hneg := neg_mem_of_all_reflected ht1 ht2 ht3 ht12 ht13 ht23 hd_ne_t hr12 hr13 hr23
        have hm1 : -t₁ ∈ D := hneg.1
        have hm2 : -t₂ ∈ D := hneg.2.1
        have hm3 : -t₃ ∈ D := hneg.2.2
        have hc12 : pairCharge D t₁ t₂ = 1 := by
          unfold pairCharge
          simp only [ha12, hr12, hm1, hm2, and_self, or_true, ↓reduceIte]
        have hc13 : pairCharge D t₁ t₃ = 1 := by
          unfold pairCharge
          simp only [ha13, hr13, hm1, hm3, and_self, or_true, ↓reduceIte]
        have hc23 : pairCharge D t₂ t₃ = 1 := by
          unfold pairCharge
          simp only [ha23, hr23, hm2, hm3, and_self, or_true, ↓reduceIte]
        omega
      · have h := charge_two_of_two_reflected hd1 hd2 hd3 ht1 ht23 ha23 hr12 hr13 hr23
        rw [heqD] at h; omega
    · by_cases hr23 : isReflected D t₂ t₃
      · have hr21 : isReflected D t₂ t₁ := by simpa [isReflected, mul_comm] using hr12
        have h := charge_two_of_two_reflected hd1 hd2 hd3 ht2 ht13 ha13 hr21 hr23 hr13
        rw [heqD] at h; omega
      · have h1 := hge1 t₁ t₃ ha13 hr13
        have h2' := hge1 t₂ t₃ ha23 hr23
        omega
  · by_cases hr13 : isReflected D t₁ t₃
    · by_cases hr23 : isReflected D t₂ t₃
      · have hr31 : isReflected D t₃ t₁ := by simpa [isReflected, mul_comm] using hr13
        have hr32 : isReflected D t₃ t₂ := by simpa [isReflected, mul_comm] using hr23
        have h := charge_two_of_two_reflected hd1 hd2 hd3 ht3 ht12 ha12 hr31 hr32 hr12
        rw [heqD] at h; omega
      · have h1 := hge1 t₁ t₂ ha12 hr12
        have h2' := hge1 t₂ t₃ ha23 hr23
        omega
    · have h1 := hge1 t₁ t₂ ha12 hr12
      have h2' := hge1 t₁ t₃ ha13 hr13
      omega

/-- `Finset` form of `charge_allocation_ge_two`: summing `pairCharge D u v` over all
ordered distinct pairs `(u, v)` in a triple `T ⊆ F \ {0}` disjoint from a triple
`D ⊆ F \ {0}` yields at least `4`. -/
theorem finset_charge_allocation_ge_four (h2 : (2 : F) ≠ 0) {D T : Finset F}
    (hD_card : D.card = 3) (hT_card : T.card = 3)
    (hD0 : (0 : F) ∉ D) (hT0 : (0 : F) ∉ T) (hdisj : Disjoint D T) :
    open scoped Classical in
    4 ≤ ∑ u ∈ T, ∑ v ∈ T.erase u, pairCharge D u v := by
  classical
  obtain ⟨d1, d2, d3, hd12, hd13, hd23, rfl⟩ := Finset.card_eq_three.mp hD_card
  obtain ⟨t1, t2, t3, ht12, ht13, ht23, rfl⟩ := Finset.card_eq_three.mp hT_card
  have hd1 : d1 ≠ 0 := fun h => hD0 (by simp [h])
  have hd2 : d2 ≠ 0 := fun h => hD0 (by simp [h])
  have hd3 : d3 ≠ 0 := fun h => hD0 (by simp [h])
  have ht1 : t1 ≠ 0 := fun h => hT0 (by simp [h])
  have ht2 : t2 ≠ 0 := fun h => hT0 (by simp [h])
  have ht3 : t3 ≠ 0 := fun h => hT0 (by simp [h])
  have hmain := charge_allocation_ge_two h2 hd1 hd2 hd3 ht1 ht2 ht3 ht12 ht13 ht23 hdisj
  have hsum : ∑ u ∈ ({t1, t2, t3} : Finset F),
      ∑ v ∈ ({t1, t2, t3} : Finset F).erase u, pairCharge {d1, d2, d3} u v =
      2 * (pairCharge {d1, d2, d3} t1 t2 + pairCharge {d1, d2, d3} t1 t3 +
        pairCharge {d1, d2, d3} t2 t3) := by
    have hs1 : ({t1, t2, t3} : Finset F).erase t1 = {t2, t3} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl | rfl⟩
        · exact (h1 rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨ht12.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨ht13.symm, Or.inr (Or.inr rfl)⟩
    have hs2 : ({t1, t2, t3} : Finset F).erase t2 = {t1, t3} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact (h1 rfl).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨ht12, Or.inl rfl⟩
        · exact ⟨ht23.symm, Or.inr (Or.inr rfl)⟩
    have hs3 : ({t1, t2, t3} : Finset F).erase t3 = {t1, t2} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (h1 rfl).elim
      · rintro (rfl | rfl)
        · exact ⟨ht13, Or.inl rfl⟩
        · exact ⟨ht23, Or.inr (Or.inl rfl)⟩
    rw [Finset.sum_insert (by simp [ht12, ht13]),
      Finset.sum_insert (by simp [ht23]), Finset.sum_singleton, hs1, hs2, hs3,
      Finset.sum_insert (by simp [ht23]), Finset.sum_singleton,
      Finset.sum_insert (by simp [ht13]), Finset.sum_singleton,
      Finset.sum_insert (by simp [ht12]), Finset.sum_singleton,
      pairCharge_symm {d1, d2, d3} t2 t1,
      pairCharge_symm {d1, d2, d3} t3 t1,
      pairCharge_symm {d1, d2, d3} t3 t2]
    ring
  rw [hsum]; omega

end ChargeAllocation

end ProximityGap.ExchangedHitsCharge
