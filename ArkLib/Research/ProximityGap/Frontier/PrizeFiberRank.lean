/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Common zeros in a rank-two fibre

The linear-algebra and counting steps of the low-growth locator-pencil
argument. These statements concern actual subspaces of functions and finite
sets; polynomial height, pencil growth and the global separation construction
are not implicit hypotheses of an end-to-end list theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ProximityGap.PrizeFiberRank

open Module

/-- A nonzero functional on a space of dimension at most two has a
one-dimensional kernel as soon as it contains a nonzero vector. -/
theorem proportional_in_kernel {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (ev : E →ₗ[K] K) (he : ev ≠ 0)
    (hd : finrank K E ≤ 2) (f g : E) (hf : f ≠ 0) (hfx : ev f = 0)
    (hgx : ev g = 0) : ∃ c : K, c • f = g := by
  have hdimker := Module.Dual.finrank_ker_add_one_of_ne_zero he
  let fk : ev.ker := ⟨f, hfx⟩
  let gk : ev.ker := ⟨g, hgx⟩
  have hfk : fk ≠ 0 := by
    intro h
    exact hf (congrArg (fun z : ev.ker => (z : E)) h)
  have hpos : 0 < finrank K ev.ker :=
    (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := ev.ker)).mpr ⟨fk, hfk⟩
  have hk : finrank K ev.ker = 1 := by omega
  have hcg : ∃ c : K, c • fk = gk :=
    exists_smul_eq_of_finrank_eq_one (K := K) (V := ev.ker) (x := fk) hk hfk gk
  obtain ⟨c, hc⟩ := hcg
  exact ⟨c, congrArg (fun z : ev.ker => (z : E)) hc⟩

/-- In a space of dimension at most two, a nonzero evaluation has kernel
of dimension at most one. A nonzero function vanishing there spans that kernel. -/
theorem proportional_of_common_zero
    {K X : Type*} [Field K] (V : Submodule K (X → K))
    [FiniteDimensional K V] (hdim : finrank K V ≤ 2)
    (anchor f g : V) (x : X) (ha : anchor.val x ≠ 0)
    (hf : f ≠ 0) (hfx : f.val x = 0) (hgx : g.val x = 0) :
    ∃ c : K, c • f = g := by
  let ev : V →ₗ[K] K := (LinearMap.proj x).comp V.subtype
  have hev : ev ≠ 0 := by
    intro h
    apply ha
    have := LinearMap.congr_fun h anchor
    simpa [ev] using this
  exact proportional_in_kernel ev hev hdim f g hf hfx hgx

/-- Two subsets of a finite set, each containing at least `g` sites,
meet whenever the ambient set has fewer than `2*g` sites. -/
theorem large_subsets_meet {X : Type*} [DecidableEq X]
    (F S T : Finset X) (g : ℕ) (hS : S ⊆ F) (hT : T ⊆ F)
    (hs : g ≤ S.card) (ht : g ≤ T.card) (hF : F.card < 2 * g) :
    (S ∩ T).Nonempty := by
  have hu : (S ∪ T).card ≤ F.card :=
    Finset.card_le_card (Finset.union_subset hS hT)
  have hi := Finset.card_union_add_card_inter S T
  apply Finset.card_pos.mp
  omega

/-- Pairwise intersecting zero sets in a rank-two function space have a common
zero even without a nowhere-zero anchor. If the family spans a line, one zero
suffices; otherwise the intersection of two independent members kills its span. -/
theorem common_zero_of_rank_two
    {K X J : Type*} [Field K] [Nonempty J]
    (V : Submodule K (X → K)) [FiniteDimensional K V]
    (hdim : finrank K V ≤ 2) (v : J → V) (S : J → Set X)
    (hzero : ∀ j x, x ∈ S j → (v j).val x = 0)
    (hpair : ∀ j k, (S j ∩ S k).Nonempty) :
    ∃ x, (∃ j, x ∈ S j) ∧ ∀ j, (v j).val x = 0 := by
  classical
  by_cases hn : ∃ j, v j ≠ 0
  · obtain ⟨j, hj⟩ := hn
    by_cases hline : ∀ k, ∃ c : K, c • v j = v k
    · obtain ⟨x, hx, _⟩ := hpair j j
      refine ⟨x, ⟨j, hx⟩, ?_⟩
      intro k
      obtain ⟨c, hc⟩ := hline k
      rw [← hc]
      change c * (v j).val x = 0
      rw [hzero j x hx, mul_zero]
    · obtain ⟨k, hk⟩ := not_forall.mp hline
      obtain ⟨z, hzj, hzk⟩ := hpair j k
      let ev : V →ₗ[K] K := (LinearMap.proj z).comp V.subtype
      have hev : ev = 0 := by
        by_contra he
        exact hk (proportional_in_kernel ev he hdim (v j) (v k) hj
          (hzero j z hzj) (hzero k z hzk))
      refine ⟨z, ⟨j, hzj⟩, ?_⟩
      intro l
      exact LinearMap.congr_fun hev (v l)
  · obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨x, hx, _⟩ := hpair j j
    refine ⟨x, ⟨j, hx⟩, ?_⟩
    intro k
    have hk : v k = 0 := by by_contra h; exact hn ⟨k, h⟩
    rw [hk]
    rfl

/-- On fewer than `2*g` sites, a rank-two family of locators each vanishing
on a prescribed `g`-site overlap has a common zero on one of those overlaps.
This includes locators restricting to the zero function. -/
theorem common_zero_of_large_overlaps
    {K X J : Type*} [Field K] [Fintype X] [Nonempty J]
    (V : Submodule K (X → K)) [FiniteDimensional K V]
    (hdim : finrank K V ≤ 2) (v : J → V)
    (S : J → Finset X) (g : ℕ)
    (hzero : ∀ j x, x ∈ S j → (v j).val x = 0)
    (hsize : ∀ j, g ≤ (S j).card) (hF : Fintype.card X < 2 * g) :
    ∃ x, (∃ j, x ∈ S j) ∧ ∀ j, (v j).val x = 0 := by
  classical
  apply common_zero_of_rank_two V hdim v
    (fun j => (S j : Set X)) hzero
  intro j k
  obtain ⟨x, hx⟩ := large_subsets_meet Finset.univ (S j) (S k) g
    (Finset.subset_univ _) (Finset.subset_univ _) (hsize j) (hsize k)
    (by simpa using hF)
  exact ⟨x, Finset.mem_inter.mp hx⟩

/-- Distinct bad fibre values consume disjoint sets of at least `g` marked
sites. No rank or polynomial hypothesis is needed for this count. -/
theorem bad_fibre_count {X Y : Type*} [DecidableEq Y]
    (T : Finset X) (bad : Finset Y) (t : X → Y) (g : ℕ)
    (hg : 0 < g) (hbad : ∀ y ∈ bad, g ≤ (T.filter (fun x => t x = y)).card) :
    bad.card ≤ T.card / g := by
  apply (Nat.le_div_iff_mul_le hg).mpr
  calc
    bad.card * g = ∑ _y ∈ bad, g := by simp
    _ ≤ ∑ y ∈ bad, (T.filter (fun x => t x = y)).card :=
      Finset.sum_le_sum hbad
    _ = (T.filter (fun x => t x ∈ bad)).card :=
      Finset.sum_card_fiberwise_eq_card_filter T bad t
    _ ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)

/-- An injective copy killed by a linear map gives a rank bound on its image. -/
theorem range_bound_of_killed_injection
    {K E W Z : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z]
    (j : E →ₗ[K] W) (q : W →ₗ[K] Z)
    (hj : Function.Injective j) (hqj : q.comp j = 0) (d : ℕ)
    (hd : finrank K W ≤ finrank K E + d) : finrank K q.range ≤ d := by
  have hle : j.range ≤ q.ker := LinearMap.range_le_ker_iff.mpr hqj
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hj] at hdim
  have hnull := q.finrank_range_add_finrank_ker
  omega

/-- Evaluation on an arbitrary family of field points. -/
noncomputable def gridEval {K X : Type*} [Field K] (x : X → K) :
    Polynomial K →ₗ[K] (X → K) := LinearMap.pi (fun i => Polynomial.leval (x i))

/-- The actual polynomial pencil product space `aV + bV`. -/
noncomputable def pencilSpace {K : Type*} [Field K] (V : Submodule K (Polynomial K))
    (a b : Polynomial K) : Submodule K (Polynomial K) :=
  V.map (LinearMap.mulLeft K a) ⊔ V.map (LinearMap.mulLeft K b)

/-- Small pencil growth bounds the restriction rank on each finite fibre.
The fibre need not be reduced, complete, or defined over an algebraic closure;
only the displayed evaluation identities and nonvanishing denominator matter. -/
theorem fibre_rank_of_pencil_growth
    {K X : Type*} [Field K] (V : Submodule K (Polynomial K))
    [FiniteDimensional K V] (a b : Polynomial K) (α : K) (x : X → K)
    (hpoly : a - α • b ≠ 0)
    (hfibre : ∀ i, a.eval (x i) = α * b.eval (x i))
    (hb : ∀ i, b.eval (x i) ≠ 0) (d : ℕ)
    (hgrowth : finrank K (pencilSpace V a b) ≤ finrank K V + d) :
    finrank K (V.map (gridEval x)) ≤ d := by
  let W := pencilSpace V a b
  let : FiniteDimensional K W := Submodule.finiteDimensional_sup _ _
  have hleft (v : V) : a * v.val ∈ W :=
    (show V.map (LinearMap.mulLeft K a) ≤ W from le_sup_left)
      (Submodule.mem_map.mpr ⟨v.val, v.property, rfl⟩)
  have hright (v : V) : b * v.val ∈ W :=
    (show V.map (LinearMap.mulLeft K b) ≤ W from le_sup_right)
      (Submodule.mem_map.mpr ⟨v.val, v.property, rfl⟩)
  have hkill (v : V) : (a - α • b) * v.val ∈ W := by
    rw [sub_mul, smul_mul_assoc]
    exact W.sub_mem (hleft v) (W.smul_mem α (hright v))
  let j : V →ₗ[K] W :=
    ((LinearMap.mulLeft K (a - α • b)).domRestrict V).codRestrict W hkill
  let q : W →ₗ[K] (X → K) := (gridEval x).domRestrict W
  have hj : Function.Injective j := by
    intro v w h
    apply Subtype.ext
    exact mul_left_cancel₀ hpoly (congrArg (fun z : W => z.val) h)
  have hqj : q.comp j = 0 := by
    ext v i
    change ((a - α • b) * v.val).eval (x i) = 0
    simp [hfibre i]
  have hq := range_bound_of_killed_injection j q hj hqj d hgrowth
  let jb : V →ₗ[K] W := ((LinearMap.mulLeft K b).domRestrict V).codRestrict W hright
  let ev : V →ₗ[K] (X → K) := (gridEval x).domRestrict V
  let scale : (X → K) →ₗ[K] (X → K) :=
    { toFun := fun f i => b.eval (x i) * f i
      map_add' := by intro f g; ext i; exact mul_add _ _ _
      map_smul' := by intro c f; ext i; exact mul_left_comm _ _ _ }
  have hscale : Function.Injective scale := by
    intro f g h
    funext i
    exact mul_left_cancel₀ (hb i) (congrFun h i)
  have heq : scale.comp ev = q.comp jb := by
    ext v i
    exact (Polynomial.eval_mul).symm
  have hle : (q.comp jb).range ≤ q.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨jb v, rfl⟩
  have hdim := Submodule.finrank_mono hle
  rw [← heq, LinearMap.range_comp] at hdim
  have hsame := (Submodule.equivMapOfInjective scale hscale ev.range).finrank_eq
  have hev : ev.range = V.map (gridEval x) := by
    ext f
    constructor
    · rintro ⟨v, rfl⟩
      exact Submodule.mem_map.mpr ⟨v.val, v.property, rfl⟩
    · intro hf
      obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp hf
      exact ⟨⟨v, hv⟩, he⟩
  rw [← hev]
  omega

/-- The infinity fibre is covered by exchanging numerator and denominator. -/
theorem fibre_rank_at_infinity
    {K X : Type*} [Field K] (V : Submodule K (Polynomial K))
    [FiniteDimensional K V] (a b : Polynomial K) (x : X → K)
    (hb : b ≠ 0) (hfibre : ∀ i, b.eval (x i) = 0)
    (ha : ∀ i, a.eval (x i) ≠ 0) (d : ℕ)
    (hgrowth : finrank K (pencilSpace V a b) ≤ finrank K V + d) :
    finrank K (V.map (gridEval x)) ≤ d := by
  apply fibre_rank_of_pencil_growth V b a 0 x (by simpa using hb)
    (by simpa using hfibre) ha d
  unfold pencilSpace
  rw [sup_comm]
  exact hgrowth

/-- Actual polynomial locators on a finite fibre with pencil growth at most
two have a common zero on a prescribed overlap. No nowhere-zero anchor or
characteristic restriction is required for this local theorem. -/
theorem polynomial_fibre_common_zero
    {K X J : Type*} [Field K] [Fintype X] [Nonempty J]
    (V : Submodule K (Polynomial K)) [FiniteDimensional K V]
    (a b : Polynomial K) (α : K) (x : X → K)
    (hpoly : a - α • b ≠ 0)
    (hfibre : ∀ i, a.eval (x i) = α * b.eval (x i))
    (hb : ∀ i, b.eval (x i) ≠ 0)
    (hgrowth : finrank K (pencilSpace V a b) ≤ finrank K V + 2)
    (v : J → V) (S : J → Finset X) (g : ℕ)
    (hzero : ∀ j i, i ∈ S j → (v j).val.eval (x i) = 0)
    (hsize : ∀ j, g ≤ (S j).card) (hF : Fintype.card X < 2 * g) :
    ∃ i, (∃ j, i ∈ S j) ∧ ∀ j, (v j).val.eval (x i) = 0 := by
  let W := V.map (gridEval x)
  let vv : J → W := fun j => ⟨gridEval x (v j).val,
    Submodule.mem_map.mpr ⟨(v j).val, (v j).property, rfl⟩⟩
  have hd := fibre_rank_of_pencil_growth V a b α x hpoly hfibre hb 2 hgrowth
  exact common_zero_of_large_overlaps W hd vv S g hzero hsize hF

/-- Successive intersections with an injective translate. A member of stage
`l` is the endpoint of a length-`l` chain staying in `V`. -/
def chainSpace {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : Submodule K E) (t : E →ₗ[K] E) : ℕ → Submodule K E
  | 0 => V
  | l + 1 => V ⊓ (chainSpace V t l).map t

theorem chainSpace_le {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : Submodule K E) (t : E →ₗ[K] E) (l : ℕ) : chainSpace V t l ≤ V := by
  cases l with
  | zero => exact le_rfl
  | succ l => exact inf_le_left

/-- Each additional step loses at most the growth of `V + tV`. The ambient
space can be infinite dimensional and the field has arbitrary characteristic. -/
theorem chain_codimension_bound
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : Submodule K E) [FiniteDimensional K V]
    (t : E →ₗ[K] E) (ht : Function.Injective t) (c : ℕ)
    (hgrowth : finrank K ↥(V ⊔ V.map t) ≤ finrank K V + c) (l : ℕ) :
    finrank K V ≤ finrank K (chainSpace V t l) + c * l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    let : FiniteDimensional K (chainSpace V t l) :=
      Submodule.finiteDimensional_of_le (chainSpace_le V t l)
    have hsum : V ⊔ (chainSpace V t l).map t ≤ V ⊔ V.map t :=
      sup_le_sup_left (Submodule.map_mono (chainSpace_le V t l)) V
    have hdim := Submodule.finrank_mono hsum
    have hid := V.finrank_sup_add_finrank_inf_eq ((chainSpace V t l).map t)
    have hmap : finrank K ((chainSpace V t l).map t) =
        finrank K (chainSpace V t l) :=
      (Submodule.equivMapOfInjective t ht (chainSpace V t l)).finrank_eq.symm
    rw [hmap] at hid
    change finrank K V ≤ finrank K ↥(V ⊓ (chainSpace V t l).map t) + c * (l + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- A chain-space member has a starting point in the original space. -/
theorem chainSpace_endpoint
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : Submodule K E) (t : E →ₗ[K] E) (l : ℕ) {v : E}
    (hv : v ∈ chainSpace V t l) : ∃ u ∈ V, (t : E → E)^[l] u = v := by
  induction l generalizing v with
  | zero => exact ⟨v, hv, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, htw⟩ := Submodule.mem_map.mp hv.2
    obtain ⟨u, hu, hpow⟩ := ih hw
    exact ⟨u, hu, by rw [Function.iterate_succ_apply', hpow, htw]⟩

/-- Strictly fewer than `dim V` lost dimensions give a nonzero chain,
including both nonzero endpoints in `V`. -/
theorem nonzero_chain_of_small_growth
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : Submodule K E) [FiniteDimensional K V]
    (t : E →ₗ[K] E) (ht : Function.Injective t) (c l : ℕ)
    (hgrowth : finrank K ↥(V ⊔ V.map t) ≤ finrank K V + c)
    (hl : c * l < finrank K V) :
    ∃ u ∈ V, ∃ v ∈ V, u ≠ 0 ∧ v ≠ 0 ∧ (t : E → E)^[l] u = v := by
  let : FiniteDimensional K (chainSpace V t l) :=
    Submodule.finiteDimensional_of_le (chainSpace_le V t l)
  have hd := chain_codimension_bound V t ht c hgrowth l
  have hp : 0 < finrank K (chainSpace V t l) := by omega
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero
    (R := K) (M := chainSpace V t l)).mp hp
  have hv0 : (v : E) ≠ 0 := by
    intro h
    exact hv (Subtype.ext h)
  obtain ⟨u, hu, heq⟩ := chainSpace_endpoint V t l v.property
  refine ⟨u, hu, v, chainSpace_le V t l v.property, ?_, hv0, heq⟩
  intro hu0
  apply hv0
  rw [← heq, hu0]
  exact Function.iterate_fixed (map_zero t) l

/-- The endpoints of a nonzero rational-multiplication chain already force
its height bound. This uses coprimality, not a numerical approximation. -/
theorem chain_endpoint_height
    {K : Type*} [Field K] (a b v w : Polynomial K) (l e : ℕ)
    (hab : IsCoprime a b) (hv : v ≠ 0) (hw : w ≠ 0)
    (hchain : a ^ l * v = b ^ l * w)
    (hve : v.natDegree ≤ e) (hwe : w.natDegree ≤ e) :
    l * max a.natDegree b.natDegree ≤ e := by
  have ha : a ^ l ∣ w := hab.pow.dvd_of_dvd_mul_left
    (show a ^ l ∣ b ^ l * w by rw [← hchain]; exact dvd_mul_right _ _)
  have hb : b ^ l ∣ v := hab.symm.pow.dvd_of_dvd_mul_left
    (show b ^ l ∣ a ^ l * v by rw [hchain]; exact dvd_mul_right _ _)
  have hda := (Polynomial.natDegree_le_of_dvd ha hw).trans hwe
  have hdb := (Polynomial.natDegree_le_of_dvd hb hv).trans hve
  rw [Polynomial.natDegree_pow] at hda hdb
  rw [mul_max]
  exact max_le hda hdb

/-- The half-dimensional chain bound gives height below twice the overlap
as soon as `e < 2*g*floor((m-1)/2)`. -/
theorem height_lt_twice_overlap {h e m g : ℕ}
    (hchain : ((m - 1) / 2) * h ≤ e)
    (he : e < ((m - 1) / 2) * (2 * g)) : h < 2 * g := by
  by_contra hn
  have := Nat.mul_le_mul_left ((m - 1) / 2) (show 2 * g ≤ h by omega)
  omega

def budget : ℕ := 154095187621958656428822154526901524485

/-- Efficient binomial evaluation, with a theorem identifying the usual binomial. -/
def binom (n k : ℕ) : ℕ := Nat.fast_choose n k

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  simp only [binom, ← Nat.choose_eq_fast_choose]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- All splits surviving the elementary binomial bound pass even with 48
bad fibres. No generic-root theorem is used in this numerical certificate. -/
theorem all_split_comparisons :
    (List.range 20).all (fun k => decide
      (binom 135 (57 + k) < budget * (57 + k + 1 - 48))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The elementary sum-133 binomial bound leaves only these twenty splits. -/
theorem outside_split_comparisons :
    (List.range 134).all (fun r => decide
      (r < 57 ∨ 76 < r → binom 133 r < budget)) = true := by
  decide +kernel

/-- Every split outside the checked interval is already below budget. -/
theorem outside_split_inequality {r : ℕ} (hr : r ≤ 133)
    (hout : r < 57 ∨ 76 < r) : (133).choose r < budget := by
  have h := (List.all_eq_true.mp outside_split_comparisons) r
    (List.mem_range.mpr (by omega))
  have hi : r < 57 ∨ 76 < r → (133).choose r < budget := by
    simpa only [decide_eq_true_eq, binom_eq] using h
  exact hi hout

/-- A typed inequality at every relevant split, extracted from the kernel check. -/
theorem split_inequality {r : ℕ} (hr : 57 ≤ r) (hr' : r ≤ 76) :
    (135).choose r < budget * (r + 1 - 48) := by
  have h := (List.all_eq_true.mp all_split_comparisons) (r - 57)
    (List.mem_range.mpr (by omega))
  have he : 57 + (r - 57) = r := by omega
  simpa [he, binom_eq] using h

/-- The broader agreement window has at most 48 bad fibres; the chain
has height below twice the overlap and below the agreement count. -/
theorem agreement_window {A m : ℕ}
    (hA : 548055722 ≤ A) (hAn : A ≤ 1073741824) (hm : 58 ≤ m) :
    0 < A - 536870911 ∧ A / (A - 536870911) ≤ 48 ∧
    1073741824 - A < ((m - 1) / 2) * (2 * (A - 536870911)) ∧
    1073741824 - A < A := by
  have hg : 0 < A - 536870911 := by omega
  have hm' : 28 ≤ (m - 1) / 2 := by omega
  have hmul := Nat.mul_le_mul_right (2 * (A - 536870911)) hm'
  refine ⟨hg, ?_, ?_, ?_⟩
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hg).mpr
    omega
  · omega
  · omega

/-- At the named predecessor the sharper bad-fibre allowance is 43. -/
theorem predecessor_parameters :
    549453955 - 536870911 = 12583044 ∧
    1073741824 - 549453955 = 524287869 ∧
    549453955 / 12583044 = 43 := by decide +kernel

/-- Once separation supplies its dimensional inequality, the checked binomial
comparison contradicts a list above budget. -/
theorem no_overflow_of_separation {M r S c : ℕ}
    (hr : 57 ≤ r) (hr' : r ≤ 76) (hc : c ≤ 48) (hS : r + S - 1 ≤ 135)
    (hsep : M * (r + 1 - c) ≤ (r + S - 1).choose r) : M < budget := by
  have hbin := split_inequality hr hr'
  have hchoose := Nat.choose_le_choose r hS
  have hfactor : r + 1 - 48 ≤ r + 1 - c := by omega
  have hmul := Nat.mul_le_mul_left M hfactor
  have hprod : M * (r + 1 - 48) < budget * (r + 1 - 48) := by omega
  exact Nat.lt_of_mul_lt_mul_right hprod

#print axioms proportional_in_kernel
#print axioms proportional_of_common_zero
#print axioms large_subsets_meet
#print axioms common_zero_of_rank_two
#print axioms common_zero_of_large_overlaps
#print axioms bad_fibre_count

#print axioms range_bound_of_killed_injection
#print axioms fibre_rank_at_infinity
#print axioms polynomial_fibre_common_zero
#print axioms fibre_rank_of_pencil_growth
#print axioms chain_codimension_bound
#print axioms chainSpace_endpoint
#print axioms nonzero_chain_of_small_growth
#print axioms chain_endpoint_height
#print axioms height_lt_twice_overlap
#print axioms outside_split_comparisons
#print axioms outside_split_inequality
#print axioms all_split_comparisons
#print axioms split_inequality
#print axioms agreement_window
#print axioms predecessor_parameters
#print axioms no_overflow_of_separation

end ProximityGap.PrizeFiberRank
