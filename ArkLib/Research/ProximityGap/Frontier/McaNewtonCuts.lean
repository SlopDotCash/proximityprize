/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaGridDiscriminant
import ArkLib.Research.ProximityGap.Frontier.NewtonFace
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! # Newton vertices from local roots

Indexed roots allow repetitions. A cut selects constants from the
factors strictly below the slope. The cut at zero measures the local
content before negative orders are clipped. Subtracting this content
gives the exposed vertex at every positive cut, and the difference
between consecutive vertices determines the packet divisibility. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Polynomial
namespace ProximityGap.McaNewtonCuts
open NewtonSylvester

variable {ι E F : Type*} [Field E] [Field F]

/-- Indices strictly below the cut. Equal slopes move together. -/
def below (s : Finset ι) (w : ι → ℚ) (t : ℚ) := s.filter fun i => w i < t

def ordinate (s : Finset ι) (w : ι → ℚ) (t : ℚ) := s.card - (below s w t).card

def mass (s : Finset ι) (w : ι → ℚ) (t : ℚ) := ∑ i ∈ s, min (w i) t

/-- Weight of the selected term. -/
theorem mass_eq (s : Finset ι) (w : ι → ℚ) (t : ℚ) :
    mass s w t = (ordinate s w t : ℚ) * t + ∑ i ∈ below s w t, w i := by
  classical
  have h : below s w t ⊆ s := filter_subset _ _
  unfold mass
  rw [← sum_sdiff h]
  have he : (∑ i ∈ s \ below s w t, min (w i) t) =
      ∑ _i ∈ s \ below s w t, t := by
    refine sum_congr rfl fun i hi => min_eq_right (le_of_not_gt fun lt => ?_)
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, lt⟩)
  rw [he, sum_const, nsmul_eq_mul, card_sdiff_of_subset h]
  exact congrArg ((ordinate s w t : ℚ) * t + ·)
    (sum_congr rfl fun i hi => min_eq_left (mem_filter.mp hi).2.le)

/-- Missing even one strictly cheaper constant makes the weight strictly larger. -/
theorem subset_cost (s A : Finset ι) (w : ι → ℚ) (t : ℚ) (h : A ⊆ s) :
    mass s w t ≤ ((s.card - A.card : ℕ) : ℚ) * t + ∑ i ∈ A, w i ∧
    (¬ below s w t ⊆ A →
      mass s w t < ((s.card - A.card : ℕ) : ℚ) * t + ∑ i ∈ A, w i) := by
  classical
  have hr : (∑ _i ∈ s \ A, t) = ((s.card - A.card : ℕ) : ℚ) * t := by
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset h]
  have hm : (∑ i ∈ A, min (w i) t) ≤ ∑ i ∈ A, w i :=
    sum_le_sum fun i _ => min_le_left _ _
  unfold mass
  rw [← sum_sdiff h, ← hr]
  have hl : ∀ i ∈ s \ A, min (w i) t ≤ t := fun _ _ => min_le_right _ _
  refine ⟨add_le_add (sum_le_sum hl) hm, fun miss => add_lt_add_of_lt_of_le ?_ hm⟩
  obtain ⟨i, hi⟩ := sdiff_nonempty.mpr miss
  obtain ⟨hi, ha⟩ := mem_sdiff.mp hi
  obtain ⟨hs, lt⟩ := mem_filter.mp hi
  exact sum_lt_sum hl ⟨i, mem_sdiff.mpr ⟨hs, ha⟩, (min_le_left _ _).trans_lt lt⟩

/-- The centered polynomial is over the base polynomial ring. The factorization
is only required after mapping to the valued field. -/
structure Split (ι F E : Type*) [Field F] [Field E] where
  p : F[X][X]
  y : F
  φ : F[X] →+* E
  ν : AddValuation E (WithTop ℚ)
  param : ν (φ (X - C y)) = ((1 : ℚ) : WithTop ℚ)
  units : ∀ q : F[X], q.eval y ≠ 0 → ν (φ q) = 0
  s : Finset ι
  r : ι → E
  a : E
  ha : a ≠ 0
  split : p.map φ = C a * ∏ i ∈ s, (X - C (r i))

namespace Split
variable (d : Split ι F E)

def lead : ℚ := (d.ν d.a).untop (d.ν.ne_top_iff.mpr d.ha)

theorem lead_eq : (d.lead : WithTop ℚ) = d.ν d.a := by
  unfold lead
  rw [WithTop.coe_untop]

/-- Cap only above. The zero root gets 1 and poles remain negative. -/
def w (i : ι) : ℚ :=
  (min (d.ν (d.r i)) ((1 : ℚ) : WithTop ℚ)).untop
    ((min_le_right _ _).trans_lt (WithTop.coe_lt_top (1 : ℚ))).ne

theorem w_eq (i : ι) :
    (d.w i : WithTop ℚ) = min (d.ν (d.r i)) ((1 : ℚ) : WithTop ℚ) := by
  unfold w
  rw [WithTop.coe_untop]

theorem w_le (i : ι) : (d.w i : WithTop ℚ) ≤ d.ν (d.r i) := by
  rw [d.w_eq]
  exact min_le_left _ _

theorem w_exact (i : ι) (hi : d.w i < 1) : (d.w i : WithTop ℚ) = d.ν (d.r i) := by
  have h := WithTop.coe_lt_coe.mpr hi
  rw [d.w_eq] at h ⊢
  exact min_eq_left (le_of_not_gt fun gt => by rw [min_eq_right gt.le] at h; exact lt_irrefl _ h)

def term (A : Finset ι) : E := ∏ i ∈ A, -d.r i

theorem term_le (A : Finset ι) :
    ((∑ i ∈ A, d.w i : ℚ) : WithTop ℚ) ≤ d.ν (d.term A) := by
  classical
  unfold term
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_insert hi, prod_insert hi, WithTop.coe_add, d.ν.map_mul, d.ν.map_neg]
    exact add_le_add (d.w_le i) ih

theorem term_eq (A : Finset ι) (h : ∀ i ∈ A, d.w i < 1) :
    ((∑ i ∈ A, d.w i : ℚ) : WithTop ℚ) = d.ν (d.term A) := by
  classical
  unfold term
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_insert hi, prod_insert hi, WithTop.coe_add, d.ν.map_mul, d.ν.map_neg,
      d.w_exact i (h i (mem_insert_self _ _)), ih (fun j hj => h j (mem_insert_of_mem hj))]

theorem vieta (k : ℕ) (hk : k ≤ d.s.card) :
    d.φ (d.p.coeff k) = d.a * ∑ A ∈ d.s.powersetCard (d.s.card - k), d.term A := by
  classical
  rw [← coeff_map, d.split, coeff_C_mul]
  simpa only [term, map_neg, ← sub_eq_add_neg] using
    congrArg (d.a * ·) (Finset.prod_X_add_C_coeff d.s (fun i => -d.r i) hk)

/-- The sharp coefficient identity, before any packet or content argument. -/
theorem sharp (t : ℚ) (ht : t ≤ 1) :
    d.ν (d.φ (d.p.coeff (ordinate d.s d.w t))) =
      ((d.lead + ∑ i ∈ below d.s d.w t, d.w i : ℚ) : WithTop ℚ) := by
  classical
  let B := below d.s d.w t
  have hb : B ⊆ d.s := filter_subset _ _
  have hc := card_le_card hb
  have hj : d.s.card - ordinate d.s d.w t = B.card := by
    change d.s.card - (d.s.card - B.card) = B.card
    omega
  have hm : B ∈ d.s.powersetCard B.card := mem_powersetCard.mpr ⟨hb, rfl⟩
  have hv : ((∑ i ∈ B, d.w i : ℚ) : WithTop ℚ) = d.ν (d.term B) :=
    d.term_eq B fun i hi => (mem_filter.mp hi).2.trans_le ht
  have strict : d.ν (d.term B) <
      d.ν (∑ A ∈ (d.s.powersetCard B.card).erase B, d.term A) := by
    rw [← hv]
    refine d.ν.map_lt_sum WithTop.coe_ne_top fun A hA => ?_
    obtain ⟨hne, hmem⟩ := mem_erase.mp hA
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hmem
    have miss : ¬ B ⊆ A := fun h => hne (eq_of_subset_of_card_le h hcard.le).symm
    have lt := (subset_cost d.s A d.w t hsub).2 miss
    rw [mass_eq, hcard] at lt
    change (ordinate d.s d.w t : ℚ) * t + (∑ i ∈ B, d.w i) <
      (ordinate d.s d.w t : ℚ) * t + ∑ i ∈ A, d.w i at lt
    have lt' : (∑ i ∈ B, d.w i) < ∑ i ∈ A, d.w i :=
      lt_of_add_lt_add_left lt
    exact (WithTop.coe_lt_coe.mpr lt').trans_le (d.term_le A)
  rw [d.vieta (ordinate d.s d.w t) (Nat.sub_le _ _), hj, d.ν.map_mul,
    ← add_sum_erase _ d.term hm,
    d.ν.map_add_eq_of_lt_left strict, WithTop.coe_add, d.lead_eq, ← hv]

theorem mapped (k : ℕ) (hk : d.p.coeff k ≠ 0) :
    d.ν (d.φ (d.p.coeff k)) =
      (((d.p.coeff k).rootMultiplicity d.y : ℚ) : WithTop ℚ) := by
  rw [McaRootPackets.order_map _ hk d.y d.φ d.ν d.param d.units, WithTop.coe_natCast]

def u (t : ℚ) := (d.p.coeff (ordinate d.s d.w t)).rootMultiplicity d.y

theorem vertex (t : ℚ) (ht : t ≤ 1) :
    d.p.coeff (ordinate d.s d.w t) ≠ 0 ∧
    (d.u t : ℚ) = d.lead + ∑ i ∈ below d.s d.w t, d.w i := by
  have hv := d.sharp t ht
  have hn : d.p.coeff (ordinate d.s d.w t) ≠ 0 := by
    intro hz
    rw [hz, map_zero, d.ν.map_zero] at hv
    exact WithTop.top_ne_coe hv
  rw [d.mapped _ hn] at hv
  exact ⟨hn, WithTop.coe_injective hv⟩

theorem vertex_cost (t : ℚ) (ht : t ≤ 1) :
    (d.u t : ℚ) + (ordinate d.s d.w t : ℚ) * t = d.lead + mass d.s d.w t := by
  rw [(d.vertex t ht).2, mass_eq]
  ring

theorem coeff_bound (t : ℚ) (k : ℕ) (hk : d.p.coeff k ≠ 0) :
    d.lead + mass d.s d.w t ≤ ((d.p.coeff k).rootMultiplicity d.y : ℚ) + k * t ∧
    (ordinate d.s d.w t < k →
      d.lead + mass d.s d.w t < ((d.p.coeff k).rootMultiplicity d.y : ℚ) + k * t) := by
  classical
  have hn : (d.p.map d.φ).coeff k ≠ 0 := by
    rw [coeff_map, ← d.ν.ne_top_iff, d.mapped k hk]
    exact WithTop.coe_ne_top
  have hk' := le_natDegree_of_ne_zero hn
  rw [d.split, natDegree_C_mul d.ha, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)] at hk'
  simp only [natDegree_X_sub_C, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at hk'
  let b := mass d.s d.w t - k * t
  let T := d.s.powersetCard (d.s.card - k)
  have each (A : Finset ι) (hA : A ∈ T) :
      (b : WithTop ℚ) ≤ d.ν (d.term A) ∧
      (ordinate d.s d.w t < k → (b : WithTop ℚ) < d.ν (d.term A)) := by
    obtain ⟨hs, he⟩ := mem_powersetCard.mp hA
    have hh := subset_cost d.s A d.w t hs
    have he' : d.s.card - A.card = k := by omega
    rw [he'] at hh
    refine ⟨(WithTop.coe_le_coe.mpr (show b ≤ ∑ i ∈ A, d.w i by
      dsimp [b]; linarith only [hh.1])).trans (d.term_le A), fun hgt => ?_⟩
    have miss : ¬ below d.s d.w t ⊆ A := by
      intro hsub
      have hh' := card_le_card hsub
      unfold ordinate at hgt
      omega
    exact (WithTop.coe_lt_coe.mpr (show b < ∑ i ∈ A, d.w i by
      dsimp [b]; linarith only [hh.2 miss])).trans_le (d.term_le A)
  have he := d.mapped k hk
  rw [d.vieta k hk', d.ν.map_mul, ← d.lead_eq] at he
  have finite : d.ν (∑ A ∈ T, d.term A) ≠ ⊤ := by
    intro htop
    change (d.lead : WithTop ℚ) + d.ν (∑ A ∈ T, d.term A) = _ at he
    rw [htop, WithTop.add_top] at he
    exact WithTop.top_ne_coe he
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp finite
  change (d.lead : WithTop ℚ) + d.ν (∑ A ∈ T, d.term A) = _ at he
  rw [← hv, ← WithTop.coe_add] at he
  have hv' := WithTop.coe_injective he
  have le : b ≤ v := WithTop.coe_le_coe.mp
    ((d.ν.map_le_sum (s := T) (f := d.term) (g := (b : WithTop ℚ))
      fun A hA => (each A hA).1).trans_eq hv.symm)
  constructor
  · unfold b at le
    linarith only [le, hv']
  · intro hgt
    have lt : b < v := WithTop.coe_lt_coe.mp
      ((d.ν.map_lt_sum (s := T) (f := d.term) (g := (b : WithTop ℚ)) WithTop.coe_ne_top
        fun A hA => (each A hA).2 hgt).trans_eq hv.symm)
    unfold b at lt
    linarith only [lt, hv']

/-- Natural site order of the content. -/
def c : ℕ := d.u 0

theorem content_eq : (d.c : ℚ) = d.lead + ∑ i ∈ d.s, min (d.w i) 0 := by
  simpa only [c, mass, mul_zero, add_zero] using d.vertex_cost 0 zero_le_one

theorem content_le (k : ℕ) (hk : d.p.coeff k ≠ 0) :
    d.c ≤ (d.p.coeff k).rootMultiplicity d.y := by
  have h := (d.coeff_bound 0 k hk).1
  rw [← d.vertex_cost 0 zero_le_one, mul_zero, mul_zero, add_zero, add_zero] at h
  exact_mod_cast (show (d.c : ℚ) ≤ ((d.p.coeff k).rootMultiplicity d.y : ℚ) from h)

theorem content_zero (hp : d.p.map (evalRingHom d.y) ≠ 0) : d.c = 0 := by
  obtain ⟨k, hk⟩ := support_nonempty.mpr hp
  rw [mem_support_iff, coeff_map, coe_evalRingHom] at hk
  have hn : d.p.coeff k ≠ 0 := by intro he; simp [he] at hk
  have h := d.content_le k hn
  rw [rootMultiplicity_eq_zero (show ¬ IsRoot (d.p.coeff k) d.y from hk)] at h
  exact Nat.eq_zero_of_le_zero h

/-- The clipped order, including zero for a pole and one for a zero root. -/
def x (i : ι) : ℚ := max 0 (d.w i)

theorem x_lower (i : ι) (hi : 0 < d.x i) : (d.x i : WithTop ℚ) ≤ d.ν (d.r i) := by
  have hp : 0 < d.w i := by
    by_contra hn
    rw [x, max_eq_left (not_lt.mp hn)] at hi
    exact lt_irrefl _ hi
  simpa only [x, max_eq_right hp.le] using d.w_le i

theorem x_le_one (i : ι) : d.x i ≤ 1 := by
  apply max_le zero_le_one
  apply WithTop.coe_le_coe.mp
  rw [d.w_eq]
  exact min_le_right _ _

theorem ord_eq (t : ℚ) (h : 0 < t) :
    ordinate d.s d.w t = ordinate d.s d.x t := by
  simp only [ordinate, below, x, max_lt_iff, h, true_and]

theorem ord_count (t : ℚ) :
    ordinate d.s d.x t = (d.s.filter fun i => t ≤ d.x i).card := by
  classical
  have h := card_filter_add_card_filter_not (s := d.s) (p := fun i => d.x i < t)
  simp only [not_lt] at h
  unfold ordinate below
  omega

/-- The positive-cut coefficient has exactly the content plus the clipped
prefix sum as its order. This includes the cut at one. -/
theorem normalized (t : ℚ) (h : 0 < t) (ht : t ≤ 1) :
    (d.u t : ℚ) = d.c + ∑ i ∈ below d.s d.x t, d.x i := by
  classical
  have hm : mass d.s d.w t = mass d.s d.w 0 + mass d.s d.x t := by
    unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold x
    rcases le_total (d.w i) 0 with h' | h'
    · rw [max_eq_left h', min_eq_left h', min_eq_left (h'.trans h.le),
        min_eq_left h.le, add_zero]
    · rw [max_eq_right h', min_eq_right h', zero_add]
  have hu := d.vertex_cost t ht
  rw [hm, d.ord_eq t h, mass_eq d.s d.x t] at hu
  have hc : (d.c : ℚ) = d.lead + mass d.s d.w 0 := d.content_eq
  linarith only [hu, hc]

/-- Actual mixed Taylor coefficient at the indicated site and ordinate. -/
theorem unit_term (t : ℚ) (ht : t ≤ 1) :
    mixed d.y d.p (d.u t) (ordinate d.s d.w t) ≠ 0 := by
  have h := TraceCentre.content_term (a := d.y) (d.vertex t ht).1 (q := 1) (by simp)
  rw [mul_one] at h
  exact h

private theorem of_mixed {v k : ℕ} (h : mixed d.y d.p v k ≠ 0) :
    d.p.coeff k ≠ 0 ∧ (d.p.coeff k).rootMultiplicity d.y ≤ v := by
  refine ⟨fun hz => h (by simp [mixed, hz]), ?_⟩
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  unfold mixed at h
  exact natTrailingDegree_le_of_ne_zero h

/-- Tie rule as in NewtonSylvester.Face. -/
theorem face (t : ℚ) (ht : t ≤ 1) (S i : ℕ) (hs : 0 < S)
    (he : (S : ℚ) * t = i) :
    Face d.y S i d.p (d.u t) (ordinate d.s d.w t) := by
  have hs' : (0 : ℚ) < S := by exact_mod_cast hs
  have scale (v k : ℕ) :
      (S : ℚ) * ((v : ℚ) + k * t) = ((S*v + i*k : ℕ) : ℚ) := by
    push_cast
    rw [← he]
    ring
  constructor
  · exact d.unit_term t ht
  · intro v k h
    obtain ⟨hn, hv⟩ := d.of_mixed h
    have hv' : ((d.p.coeff k).rootMultiplicity d.y : ℚ) ≤ v := by exact_mod_cast hv
    have hle := (d.coeff_bound t k hn).1.trans (add_le_add_left hv' (k * t))
    rw [← d.vertex_cost t ht] at hle
    have hc := mul_le_mul_of_nonneg_left hle hs'.le
    rw [scale, scale] at hc
    exact_mod_cast hc
  · intro v k h hgt
    obtain ⟨hn, hv⟩ := d.of_mixed h
    have hv' : ((d.p.coeff k).rootMultiplicity d.y : ℚ) ≤ v := by exact_mod_cast hv
    have hlt := ((d.coeff_bound t k hn).2 hgt).trans_le (add_le_add_left hv' (k * t))
    rw [← d.vertex_cost t ht] at hlt
    have hc := mul_lt_mul_of_pos_left hlt hs'
    rw [scale, scale] at hc
    exact_mod_cast hc

/-- Return the local unit after removing the exact site power, as well
as the term used by coefficient recovery. No condition on the leading unit. -/
theorem lower_vertex (t : ℚ) (h : 0 < t) (ht : t ≤ 1) :
    let j := (d.s.filter fun i => t ≤ d.x i).card
    ∃ n : ℕ, (n : ℚ) = d.c + ∑ i ∈ below d.s d.x t, d.x i ∧
      mixed d.y d.p n j ≠ 0 ∧
      ∃ q : F[X], d.p.coeff j = (X - C d.y)^n * q ∧ q.eval d.y ≠ 0 := by
  dsimp only
  rw [← d.ord_count t, ← d.ord_eq t h]
  obtain ⟨q, hq, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    (d.vertex t ht).1 d.y
  exact ⟨d.u t, d.normalized t h ht, d.unit_term t ht, q, hq,
    fun hz => hn (dvd_iff_isRoot.mpr hz)⟩

/-- One normalized polynomial works simultaneously for all cuts. The face
of the original polynomial shifts by exactly the removed site order. -/
theorem normalized_faces :
    ∃ R : F[X][X], d.p = C ((X - C d.y)^d.c) * R ∧
      R.map (evalRingHom d.y) ≠ 0 ∧
      ∀ t : ℚ, 0 < t → t ≤ 1 →
        let j := (d.s.filter fun i => t ≤ d.x i).card
        ∃ n : ℕ, (n : ℚ) = ∑ i ∈ below d.s d.x t, d.x i ∧
          mixed d.y R n j ≠ 0 ∧
          ∀ S i : ℕ, 0 < S → (S : ℚ) * t = i → Face d.y S i R n j := by
  have hd : C ((X - C d.y)^d.c) ∣ d.p := by
    rw [C_dvd_iff_dvd_coeff]
    intro k
    by_cases hk : d.p.coeff k = 0
    · rw [hk]; exact dvd_zero _
    · exact (le_rootMultiplicity_iff hk).mp (d.content_le k hk)
  obtain ⟨R, hr⟩ := hd
  have shift (v k : ℕ) : mixed d.y d.p (v + d.c) k = mixed d.y R v k := by
    unfold mixed
    rw [hr, coeff_C_mul, taylor_mul, taylor_pow, taylor_X_sub_C, coeff_X_pow_mul]
  have spec : R.map (evalRingHom d.y) ≠ 0 := by
    have hu := d.unit_term 0 zero_le_one
    have hs := shift 0 (ordinate d.s d.w 0)
    rw [zero_add] at hs
    change mixed d.y d.p d.c (ordinate d.s d.w 0) ≠ 0 at hu
    rw [hs, mixed, taylor_coeff_zero] at hu
    intro hz
    have hh := congrArg (fun f : F[X] => f.coeff (ordinate d.s d.w 0)) hz
    exact hu (by simpa only [coeff_map, coe_evalRingHom, coeff_zero] using hh)
  refine ⟨R, hr, spec, ?_⟩
  intro t h ht
  dsimp only
  rw [← d.ord_count t, ← d.ord_eq t h]
  have le : d.c ≤ d.u t := d.content_le _ (d.vertex t ht).1
  let n := d.u t - d.c
  have en : n + d.c = d.u t := Nat.sub_add_cancel le
  have he : (n : ℚ) = ∑ i ∈ below d.s d.x t, d.x i := by
    have hc : (n : ℚ) + d.c = d.u t := by exact_mod_cast en
    linarith only [hc, d.normalized t h ht]
  have hn : mixed d.y R n (ordinate d.s d.w t) ≠ 0 := by
    rw [← shift, en]
    exact d.unit_term t ht
  refine ⟨n, he, hn, ?_⟩
  intro S i hs hi
  have hf := d.face t ht S i hs hi
  rw [← en] at hf
  constructor
  · exact hn
  · intro v k hv
    have hh := hf.least (v + d.c) k (by rwa [shift])
    simp only [mul_add] at hh
    omega
  · intro v k hv hlt
    have hh := hf.last (v + d.c) k (by rwa [shift]) hlt
    simp only [mul_add] at hh
    omega

/-- A strict cut immediately after t. Using 1 as a sentinel handles the
last fractional value without a separate maximum case. -/
private theorem next_cut (t : ℚ) (ht : t < 1) :
    ∃ b : ℚ, t < b ∧ b ≤ 1 ∧ ∀ i ∈ d.s, t < d.x i → b ≤ d.x i := by
  let T := (insert (1 : ℚ) (d.s.image d.x)).filter fun v => t < v
  have h1 : 1 ∈ T := mem_filter.mpr ⟨mem_insert_self _ _, ht⟩
  have he : T.Nonempty := ⟨1, h1⟩
  refine ⟨T.min' he, (mem_filter.mp (T.min'_mem he)).2, T.min'_le 1 h1, ?_⟩
  intro i hi hv
  exact T.min'_le _ (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem d.x hi), hv⟩)

/-- Difference of actual integral exponents, independent of local content. -/
theorem packet_step (t : ℚ) (h : 0 < t) (ht : t < 1) :
    ∃ b : ℚ, t < b ∧ b ≤ 1 ∧
      (d.u b : ℚ) - d.u t = ((d.s.filter fun i => d.x i = t).card : ℚ) * t := by
  classical
  obtain ⟨b, hb, hb', hnext⟩ := d.next_cut t ht
  have sub : below d.s d.x t ⊆ below d.s d.x b := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans hb⟩
  have diff : below d.s d.x b \ below d.s d.x t = d.s.filter fun i => d.x i = t := by
    ext i
    simp only [below, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨⟨hi, hlt⟩, hn⟩
      exact ⟨hi, le_antisymm (le_of_not_gt fun gt => hlt.not_ge (hnext i hi gt))
        (le_of_not_gt fun lt => hn ⟨hi, lt⟩)⟩
    · rintro ⟨hi, he⟩
      rw [he]
      exact ⟨⟨hi, hb⟩, fun hn => lt_irrefl _ hn.2⟩
  have sep := sum_sdiff (f := d.x) sub
  rw [diff] at sep
  have hf : (∑ i ∈ d.s.filter (fun i => d.x i = t), d.x i) =
      ∑ _i ∈ d.s.filter (fun i => d.x i = t), t :=
    sum_congr rfl fun i hi => (mem_filter.mp hi).2
  rw [hf, sum_const, nsmul_eq_mul] at sep
  refine ⟨b, hb, hb', ?_⟩
  rw [d.normalized b (h.trans hb) hb', d.normalized t h ht.le]
  linarith only [sep]

/-- The reduced denominator divides the number of roots with that slope. -/
theorem packet_dvd (t : ℚ) (h : 0 < t) (ht : t < 1) :
    t.den ∣ (d.s.filter fun i => d.x i = t).card := by
  obtain ⟨b, _, _, he⟩ := d.packet_step t h ht
  let n := (d.s.filter fun i => d.x i = t).card
  change (d.u b : ℚ) - d.u t = (n : ℚ) * t at he
  change t.den ∣ n
  by_cases hn : n = 0
  · rw [hn]; exact dvd_zero _
  let m : ℤ := (d.u b : ℤ) - d.u t
  have eq : Rat.divInt m n = t := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff (by exact_mod_cast hn : (n : ℚ) ≠ 0)]
    rw [mul_comm t]
    simpa only [m, Int.cast_sub, Int.cast_natCast] using he
  have hd := Rat.den_dvd m n
  rw [eq] at hd
  exact Int.natCast_dvd_natCast.mp hd

end Split

/-- The local nonvanishing hypothesis is weaker than global primitivity. -/
theorem primitive_specializes {P : F[X][X]} (hp : P.IsPrimitive) (y : F) :
    P.map (evalRingHom y) ≠ 0 := by
  intro hz
  apply not_isUnit_X_sub_C y
  apply hp
  rw [C_dvd_iff_dvd_coeff]
  intro k
  rw [dvd_iff_isRoot, IsRoot.def]
  have he := congrArg (fun q : F[X] => q.coeff k) hz
  simpa [coeff_map] using he

variable {P : F[X][X]} {y z : F}

/-- Translate a grid factorization. Only P ≠ 0 is needed, even for constants. -/
def ofChart (g : McaGridDiscriminant.Chart P y z E) (hp : P ≠ 0) : Split E F E where
  p := taylor (C z) P
  y := y
  φ := g.φ
  ν := g.ν
  param := g.param
  units := g.units
  s := g.roots
  r := id
  a := g.φ P.leadingCoeff
  ha := by
    apply g.ν.ne_top_iff.mp
    rw [McaRootPackets.order_map _ (leadingCoeff_ne_zero.mpr hp) y g.φ g.ν g.param g.units,
      ← WithTop.coe_natCast]
    exact WithTop.coe_ne_top
  split := by
    rw [map_taylor, g.split, taylor_mul, taylor_C]
    apply congrArg (C (g.φ P.leadingCoeff) * ·)
    let b := g.φ (C z)
    change taylorAlgHom b (∏ i ∈ g.roots, (X - C (i + b))) =
      ∏ i ∈ g.roots, (X - C i)
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    change taylor b (X - C (i + b)) = X - C i
    rw [map_sub, taylor_X, taylor_C, map_add, add_sub_add_right_eq_sub]

theorem chart_content_zero (g : McaGridDiscriminant.Chart P y z E) (hp : P ≠ 0)
    (hunit : P.map (evalRingHom y) ≠ 0) : (ofChart g hp).c = 0 := by
  apply Split.content_zero
  change (taylor (C z) P).map (evalRingHom y) ≠ 0
  rw [map_taylor]
  simpa using hunit

/-- Direct consumer for a primitive grid factor. The ordinate is the number
at or above the cut, including zero roots. Both scales are computed from t. -/
theorem chart_vertex (g : McaGridDiscriminant.Chart P y z E) (hp : P.IsPrimitive)
    (t : ℚ) (h : 0 < t) (ht : t ≤ 1) :
    let d := ofChart g hp.ne_zero
    ∃ n : ℕ, (n : ℚ) = ∑ i ∈ below g.roots d.x t, d.x i ∧
      Face y t.den t.num.toNat (taylor (C z) P) n
        (g.roots.filter fun i => t ≤ d.x i).card := by
  let d := ofChart g hp.ne_zero
  have hc : d.c = 0 := chart_content_zero g hp.ne_zero (primitive_specializes hp y)
  have he : (t.den : ℚ) * t = t.num.toNat := by
    rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr h.le)]
  have hf := d.face t ht t.den t.num.toNat (Rat.den_pos _) he
  rw [d.ord_eq t h, d.ord_count t] at hf
  have hn := d.normalized t h ht
  rw [hc, Nat.cast_zero, zero_add] at hn
  exact ⟨d.u t, hn, hf⟩

/-- Replace potentially loose root scores by the actual clipped orders,
retaining the chosen valuation and the translated factorization. -/
def exactChart (g : McaGridDiscriminant.Chart P y z E) (hp : P ≠ 0) :
    McaGridDiscriminant.Chart P y z E :=
  { g with
    x := (ofChart g hp).x
    lower := fun i _ hi => (ofChart g hp).x_lower i hi }

#print axioms Split.sharp
#print axioms Split.lower_vertex
#print axioms Split.face
#print axioms Split.normalized_faces
#print axioms Split.packet_dvd
#print axioms chart_content_zero
#print axioms chart_vertex
#print axioms exactChart
end ProximityGap.McaNewtonCuts
end
