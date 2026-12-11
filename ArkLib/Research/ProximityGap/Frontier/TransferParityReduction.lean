/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # A parity-lemma reduction for three full fibres

Three pairwise disjoint sets `F 0, F 1, F 2` of `d` points ("fibres") lie in a finite domain `G`
with an involution `neg` and a two-colouring `par` (the two parity classes; `neg` preserves the
class).  The *one-class parity hypothesis* `PL` says: if a fibre has at least `m` points in one
class, the other two fibres are `neg`-stable on the opposite class.  The *two-class hypothesis*
`PLstar` says: if a fibre has at least `k` points in each class, the other two fibres are
`neg`-stable.  In characteristic zero both hold with `m = k = 3` for three full fibres of a
split pencil on the complex `2`-power roots of unity (the in-tree three-centre parity lemma,
applied with each fibre as the test set for the locator ratio of the other two).  Over a prime
field neither is known; they are the hypotheses of the reduction.

`reduction`: if `m + k = d + 1` and every class has fewer than `3m` points, the hypotheses force
all three fibres to be `neg`-stable, provided two `neg`-stable fibres force the third
(`closure`).  For a pencil this closure holds: `pencil_closure` proves it for monic locators
satisfying a linear relation with nonzero coefficients.  `pencil_parity_reduction` assembles the
two, and `no_odd_degree` gives the contradiction for odd `d` (a `neg`-stable set has even size).

`heron` is the identity that survives when the pencil is pushed through `x ↦ x²`: with
`c = αa + βb`, `c' = αa' + βb'` (values of the locators at `x` and `-x`), the norms satisfy the
Heron relation up to the square of the antipodal cross-Wronskian `ab' - a'b`.  It holds in every
commutative ring, so it carries no characteristic-dependent information.

`loc_descent` and `pencil_descent` carry out the antipodal descent: the locator of a
`neg`-stable set is the locator of its squares composed with `X²`, and a pencil with stable fibres
descends to a pencil of half the degree on the squared fibres.

`PLone` and `PLtwo` are the general one-ratio hypotheses: they quantify over all disjoint
equal-size supports and all test sets in the domain, and mention no pencil.  `pencil_instances`
derives from them the instances used by the reduction (`ratio_on_fibre`: the locator ratio of
two fibres is constant on the third).  `quarter_successor_excluded` (degree `2^28 - 2` on a domain
with classes of `2^29` points, descending to a domain with classes of `2^28` points) and
`half_degree_excluded` (degree `2^28 - 1`) are the production statements.  The production side
conditions (`production_quarter_level30`, `production_quarter_level29`,
`production_half_level30`) are the exact thresholds at `n = 2^30` and, after one antipodal
descent of the quarter-rate pencil, at `n = 2^29`.
-/

set_option autoImplicit false
open Finset Polynomial

namespace ArkLib.ProximityGap.Frontier.TransferParityReduction

section Combinatorics
variable {X : Type*} [DecidableEq X]

/-- `S` is closed under `neg` on the points of class `b`. -/
def StableOn (neg : X → X) (par : X → Bool) (b : Bool) (S : Finset X) : Prop :=
  ∀ x ∈ S, par x = b → neg x ∈ S

/-- `S` is closed under `neg`. -/
def Stable (neg : X → X) (S : Finset X) : Prop :=
  ∀ x ∈ S, neg x ∈ S

/-- Number of points of `S` in class `b`. -/
def cnt (par : X → Bool) (b : Bool) (S : Finset X) : ℕ :=
  (S.filter (fun x => par x = b)).card

omit [DecidableEq X] in
theorem stable_of_stableOn {neg : X → X} {par : X → Bool} {S : Finset X}
    (h0 : StableOn neg par false S) (h1 : StableOn neg par true S) : Stable neg S := by
  intro x hx
  cases h : par x
  · exact h0 x hx h
  · exact h1 x hx h

omit [DecidableEq X] in
theorem cnt_add (par : X → Bool) (S : Finset X) :
    cnt par true S + cnt par false S = S.card := by
  unfold cnt
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => par x = true)
  simpa only [Bool.not_eq_true] using h

/-- The three class-`v` parts of pairwise disjoint subsets of `G` fit into the class-`v` part of
`G`. -/
theorem three_le (par : X → Bool) (v : Bool) (G : Finset X) (F : Fin 3 → Finset X)
    (hsub : ∀ i, F i ⊆ G) (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    cnt par v (F 0) + cnt par v (F 1) + cnt par v (F 2) ≤ cnt par v G := by
  unfold cnt
  have d01 := Finset.disjoint_filter_filter (p := fun x => par x = v) (q := fun x => par x = v)
    (hdisj 0 1 (by decide))
  have d02 := Finset.disjoint_filter_filter (p := fun x => par x = v) (q := fun x => par x = v)
    (hdisj 0 2 (by decide))
  have d12 := Finset.disjoint_filter_filter (p := fun x => par x = v) (q := fun x => par x = v)
    (hdisj 1 2 (by decide))
  rw [← card_union_of_disjoint d01,
    ← card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02, d12⟩)]
  apply card_le_card
  intro x hx
  simp only [mem_union, mem_filter] at hx ⊢
  rcases hx with (⟨h, hp⟩ | ⟨h, hp⟩) | ⟨h, hp⟩
  · exact ⟨hsub 0 h, hp⟩
  · exact ⟨hsub 1 h, hp⟩
  · exact ⟨hsub 2 h, hp⟩

/-- **The reduction.**  One-class and two-class parity hypotheses with `m + k = d + 1` and
classes of fewer than `3m` points force every fibre to be `neg`-stable, given that two stable
fibres force the third. -/
theorem reduction (neg : X → X) (par : X → Bool) (G : Finset X) (N d m k : ℕ)
    (F : Fin 3 → Finset X)
    (hsub : ∀ i, F i ⊆ G)
    (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hcard : ∀ i, (F i).card = d)
    (hclass : ∀ b, cnt par b G ≤ N)
    (hmk : m + k = d + 1) (h3 : N < 3 * m)
    (PL : ∀ i b, m ≤ cnt par b (F i) → ∀ j, j ≠ i → StableOn neg par (!b) (F j))
    (PLstar : ∀ i, k ≤ cnt par true (F i) → k ≤ cnt par false (F i) →
      ∀ j, j ≠ i → Stable neg (F j))
    (closure : ∀ i j, i ≠ j → Stable neg (F i) → Stable neg (F j) → ∀ l, Stable neg (F l)) :
    ∀ l, Stable neg (F l) := by
  by_cases h1 : ∃ i, k ≤ cnt par true (F i) ∧ k ≤ cnt par false (F i)
  · obtain ⟨i, hi1, hi2⟩ := h1
    have hS := PLstar i hi1 hi2
    fin_cases i
    · exact closure 1 2 (by decide) (hS 1 (by decide)) (hS 2 (by decide))
    · exact closure 0 2 (by decide) (hS 0 (by decide)) (hS 2 (by decide))
    · exact closure 0 1 (by decide) (hS 0 (by decide)) (hS 1 (by decide))
  · simp only [not_exists, not_and, not_le] at h1
    have maj : ∀ i, ∃ b, m ≤ cnt par b (F i) := by
      intro i
      have hsum := cnt_add par (F i)
      rw [hcard i] at hsum
      by_cases hk : k ≤ cnt par true (F i)
      · have := h1 i hk
        exact ⟨true, by omega⟩
      · exact ⟨false, by omega⟩
    choose b hb using maj
    -- two fibres whose majority classes differ make the third fibre stable
    have key : ∀ i j l : Fin 3, b i ≠ b j → l ≠ i → l ≠ j → Stable neg (F l) := by
      intro i j l hbij hli hlj
      have s1 := PL i (b i) (hb i) l hli
      have s2 := PL j (b j) (hb j) l hlj
      have hbj : b j = !b i := by
        revert hbij; cases b i <;> cases b j <;> simp
      rw [hbj, Bool.not_not] at s2
      cases hbi : b i
      · rw [hbi] at s1 s2; exact stable_of_stableOn s2 s1
      · rw [hbi] at s1 s2; exact stable_of_stableOn s1 s2
    have cnt3 := fun v => three_le par v G F hsub hdisj
    cases h0 : b 0 <;> cases h1' : b 1 <;> cases h2 : b 2
    · exfalso
      have e0 := hb 0; have e1 := hb 1; have e2 := hb 2
      rw [h0] at e0; rw [h1'] at e1; rw [h2] at e2
      have := cnt3 false; have := hclass false; omega
    · exact closure 0 1 (by decide) (key 1 2 0 (by rw [h1', h2]; decide) (by decide) (by decide))
        (key 0 2 1 (by rw [h0, h2]; decide) (by decide) (by decide))
    · exact closure 0 2 (by decide) (key 2 1 0 (by rw [h2, h1']; decide) (by decide) (by decide))
        (key 0 1 2 (by rw [h0, h1']; decide) (by decide) (by decide))
    · exact closure 1 2 (by decide) (key 2 0 1 (by rw [h2, h0]; decide) (by decide) (by decide))
        (key 1 0 2 (by rw [h1', h0]; decide) (by decide) (by decide))
    · exact closure 1 2 (by decide) (key 2 0 1 (by rw [h2, h0]; decide) (by decide) (by decide))
        (key 1 0 2 (by rw [h1', h0]; decide) (by decide) (by decide))
    · exact closure 0 2 (by decide) (key 2 1 0 (by rw [h2, h1']; decide) (by decide) (by decide))
        (key 0 1 2 (by rw [h0, h1']; decide) (by decide) (by decide))
    · exact closure 0 1 (by decide) (key 1 2 0 (by rw [h1', h2]; decide) (by decide) (by decide))
        (key 0 2 1 (by rw [h0, h2]; decide) (by decide) (by decide))
    · exfalso
      have e0 := hb 0; have e1 := hb 1; have e2 := hb 2
      rw [h0] at e0; rw [h1'] at e1; rw [h2] at e2
      have := cnt3 true; have := hclass true; omega

/-- A set closed under a fixed-point-free involution has even size. -/
theorem even_card_of_stable (neg : X → X) (hinv : ∀ x, neg (neg x) = x) :
    ∀ (S : Finset X), (∀ x ∈ S, neg x ≠ x) → Stable neg S → Even S.card := by
  intro S
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    intro hfix hS
    rcases S.eq_empty_or_nonempty with hE | ⟨x, hx⟩
    · subst hE
      simp only [card_empty] at h
      subst h
      exact ⟨0, rfl⟩
    · have hnx : neg x ∈ S := hS x hx
      have hne : neg x ≠ x := hfix x hx
      have h2 : 1 < S.card := Finset.one_lt_card.mpr ⟨x, hx, neg x, hnx, hne.symm⟩
      have hmem : neg x ∈ S.erase x := mem_erase.mpr ⟨hne, hnx⟩
      have hcard : ((S.erase x).erase (neg x)).card + 2 = c := by
        rw [card_erase_of_mem hmem, card_erase_of_mem hx]
        omega
      have hst : Stable neg ((S.erase x).erase (neg x)) := by
        intro y hy
        simp only [mem_erase] at hy ⊢
        obtain ⟨hy1, hy2, hy3⟩ := hy
        refine ⟨?_, ?_, hS y hy3⟩
        · intro hyx
          apply hy2
          rw [← hinv y, hyx, hinv x]
        · intro hyx
          apply hy1
          rw [← hyx, hinv y]
      have hfix' : ∀ y ∈ (S.erase x).erase (neg x), neg y ≠ y := by
        intro y hy
        exact hfix y (mem_of_mem_erase (mem_of_mem_erase hy))
      have hev := ih _ (by omega) _ rfl hfix' hst
      rw [← hcard]
      exact hev.add even_two

end Combinatorics

section Poly
variable {K : Type*} [Field K] [DecidableEq K]

/-- The monic locator of a finite set of field elements. -/
noncomputable def loc (S : Finset K) : K[X] := ∏ s ∈ S, (X - C s)

/-- The locator of a `neg`-stable set is even or odd. -/
theorem loc_comp_neg (S : Finset K) (hS : ∀ s ∈ S, -s ∈ S) :
    (loc S).comp (-X) = C ((-1) ^ S.card) * loc S := by
  unfold loc
  rw [Polynomial.prod_comp]
  have himg : S.image (fun s => -s) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_image] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      exact hS s hs
    · exact (card_image_of_injective _ neg_injective).ge
  have hfac : ∀ s ∈ S, (X - C s).comp (-X) = C (-1) * (X - C (-s)) := by
    intro s _
    simp only [sub_comp, X_comp, C_comp, map_neg, map_one]
    ring
  rw [prod_congr rfl hfac, prod_mul_distrib, prod_const, ← C_pow]
  congr 1
  conv_rhs => rw [← himg]
  rw [prod_image (fun a _ b _ hab => by simpa using hab)]

omit [DecidableEq K] in
/-- A locator that is mapped to a nonzero multiple of itself by `X ↦ -X` has a `neg`-stable
root set. -/
theorem stable_of_comp (S : Finset K) (u : K) (hu : u ≠ 0)
    (h : (loc S).comp (-X) = C u * loc S) : ∀ s ∈ S, -s ∈ S := by
  intro s hs
  have h1 : ((loc S).comp (-X)).eval (-s) = 0 := by
    rw [eval_comp]
    simp only [eval_neg, eval_X, neg_neg, loc, eval_prod, eval_sub, eval_C]
    exact prod_eq_zero hs (sub_self s)
  rw [h, eval_mul, eval_C] at h1
  have h2 : (loc S).eval (-s) = 0 := (mul_eq_zero.mp h1).resolve_left hu
  simp only [loc, eval_prod, eval_sub, eval_X, eval_C] at h2
  obtain ⟨t, ht, hzero⟩ := prod_eq_zero_iff.mp h2
  have ht' : t = -s := by linear_combination -hzero
  rw [← ht']
  exact ht

omit [DecidableEq K] in
/-- In a linear relation with nonzero coefficient on `R`, if `P` and `Q` are multiplied by the
same `C u` under `X ↦ -X`, so is `R`. -/
theorem comp_of_relation (P Q R : K[X]) (a b c u : K) (hc : c ≠ 0)
    (hrel : C a * P + C b * Q + C c * R = 0)
    (hP : P.comp (-X) = C u * P) (hQ : Q.comp (-X) = C u * Q) :
    R.comp (-X) = C u * R := by
  have hR : C c * R = -(C a * P + C b * Q) := by linear_combination hrel
  have hcomp : C c * R.comp (-X) = C c * (C u * R) := by
    have e : (C c * R).comp (-X) = (-(C a * P + C b * Q)).comp (-X) := by rw [hR]
    simp only [mul_comp, C_comp, neg_comp, add_comp, hP, hQ] at e
    rw [e]
    linear_combination (-(C u)) * hR
  have hC : (C c : K[X]) ≠ 0 := by rwa [Ne, C_eq_zero]
  exact mul_left_cancel₀ hC hcomp

/-- **Closure for a pencil.**  Three locators of `d`-point sets in a linear relation with nonzero
coefficients: if two root sets are `neg`-stable, so is the third. -/
theorem pencil_closure (F : Fin 3 → Finset K) (d : ℕ) (hcard : ∀ i, (F i).card = d)
    (coef : Fin 3 → K) (hcoef : ∀ i, coef i ≠ 0)
    (hrel : C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) = 0) :
    ∀ i j, i ≠ j → Stable (fun x : K => -x) (F i) → Stable (fun x : K => -x) (F j) →
      ∀ l, Stable (fun x : K => -x) (F l) := by
  have hu : ((-1 : K) ^ d) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have ev : ∀ i, Stable (fun x : K => -x) (F i) →
      (loc (F i)).comp (-X) = C ((-1) ^ d) * loc (F i) := by
    intro i hi
    rw [loc_comp_neg (F i) hi, hcard i]
  have back : ∀ i, (loc (F i)).comp (-X) = C ((-1) ^ d) * loc (F i) →
      Stable (fun x : K => -x) (F i) := fun i h => stable_of_comp (F i) _ hu h
  have r01 : C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) = 0 := hrel
  have r02 : C (coef 0) * loc (F 0) + C (coef 2) * loc (F 2) + C (coef 1) * loc (F 1) = 0 := by
    linear_combination hrel
  have r10 : C (coef 1) * loc (F 1) + C (coef 0) * loc (F 0) + C (coef 2) * loc (F 2) = 0 := by
    linear_combination hrel
  have r12 : C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) + C (coef 0) * loc (F 0) = 0 := by
    linear_combination hrel
  have r20 : C (coef 2) * loc (F 2) + C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) = 0 := by
    linear_combination hrel
  have r21 : C (coef 2) * loc (F 2) + C (coef 1) * loc (F 1) + C (coef 0) * loc (F 0) = 0 := by
    linear_combination hrel
  intro i j hij hi hj l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
    | exact hi
    | exact hj
    | exact absurd rfl hij
    | exact back 2 (comp_of_relation _ _ _ _ _ _ _ (hcoef 2) r01 (ev 0 hi) (ev 1 hj))
    | exact back 1 (comp_of_relation _ _ _ _ _ _ _ (hcoef 1) r02 (ev 0 hi) (ev 2 hj))
    | exact back 2 (comp_of_relation _ _ _ _ _ _ _ (hcoef 2) r10 (ev 1 hi) (ev 0 hj))
    | exact back 0 (comp_of_relation _ _ _ _ _ _ _ (hcoef 0) r12 (ev 1 hi) (ev 2 hj))
    | exact back 1 (comp_of_relation _ _ _ _ _ _ _ (hcoef 1) r20 (ev 2 hi) (ev 0 hj))
    | exact back 0 (comp_of_relation _ _ _ _ _ _ _ (hcoef 0) r21 (ev 2 hi) (ev 1 hj))

/-- **Pencil form of the reduction.**  For three disjoint `d`-point fibres in a domain `G` of a
field, whose locators satisfy a linear relation with nonzero coefficients, the one-class
hypothesis `PL` (threshold `m`) and the two-class hypothesis `PLstar` (threshold `k`) with
`m + k = d + 1` and classes of fewer than `3m` points force all three fibres to be stable under
`x ↦ -x`. -/
theorem pencil_parity_reduction (G : Finset K) (par : K → Bool) (N d m k : ℕ)
    (F : Fin 3 → Finset K)
    (hsub : ∀ i, F i ⊆ G) (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hcard : ∀ i, (F i).card = d) (hclass : ∀ b, cnt par b G ≤ N)
    (coef : Fin 3 → K) (hcoef : ∀ i, coef i ≠ 0)
    (hrel : C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) = 0)
    (hmk : m + k = d + 1) (h3 : N < 3 * m)
    (PL : ∀ i b, m ≤ cnt par b (F i) → ∀ j, j ≠ i →
      StableOn (fun x : K => -x) par (!b) (F j))
    (PLstar : ∀ i, k ≤ cnt par true (F i) → k ≤ cnt par false (F i) →
      ∀ j, j ≠ i → Stable (fun x : K => -x) (F j)) :
    ∀ l, Stable (fun x : K => -x) (F l) :=
  reduction (fun x : K => -x) par G N d m k F hsub hdisj hcard hclass hmk h3 PL PLstar
    (pencil_closure F d hcard coef hcoef hrel)

/-- **Odd degree.**  Under the same hypotheses, if `0 ∉ G`, `2 ≠ 0` and `d` is odd, there is no
such pencil. -/
theorem no_odd_degree (G : Finset K) (par : K → Bool) (N d m k : ℕ)
    (F : Fin 3 → Finset K)
    (hsub : ∀ i, F i ⊆ G) (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hcard : ∀ i, (F i).card = d) (hclass : ∀ b, cnt par b G ≤ N)
    (coef : Fin 3 → K) (hcoef : ∀ i, coef i ≠ 0)
    (hrel : C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) = 0)
    (hmk : m + k = d + 1) (h3 : N < 3 * m)
    (PL : ∀ i b, m ≤ cnt par b (F i) → ∀ j, j ≠ i →
      StableOn (fun x : K => -x) par (!b) (F j))
    (PLstar : ∀ i, k ≤ cnt par true (F i) → k ≤ cnt par false (F i) →
      ∀ j, j ≠ i → Stable (fun x : K => -x) (F j))
    (h2 : (2 : K) ≠ 0) (h0 : (0 : K) ∉ G) (hodd : Odd d) : False := by
  have hst := pencil_parity_reduction G par N d m k F hsub hdisj hcard hclass coef hcoef hrel
    hmk h3 PL PLstar 0
  have hfix : ∀ x ∈ F 0, -x ≠ x := by
    intro x hx hxx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hsub 0 hx)
    have : (2 : K) * x = 0 := by linear_combination -hxx
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · exact hx0 h
  have hev := even_card_of_stable (fun x : K => -x) (fun x => neg_neg x) (F 0) hfix hst
  rw [hcard 0] at hev
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- The set of squares of a finite set. -/
def sqSet (S : Finset K) : Finset K := S.image (fun s => s ^ 2)

/-- **Antipodal descent of a locator.**  If `S` is closed under `x ↦ -x`, `0 ∉ S` and `2 ≠ 0`,
then `loc S = (loc (sqSet S)).comp (X ^ 2)` and `S` has twice as many points as `sqSet S`. -/
theorem loc_descent (h2 : (2 : K) ≠ 0) :
    ∀ (S : Finset K), (0 : K) ∉ S → (∀ s ∈ S, -s ∈ S) →
      loc S = (loc (sqSet S)).comp (X ^ 2) ∧ 2 * (sqSet S).card = S.card := by
  intro S
  induction hc : S.card using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    intro h0 hS
    rcases S.eq_empty_or_nonempty with hE | ⟨x, hx⟩
    · subst hE
      simp only [card_empty] at hc
      subst hc
      simp [loc, sqSet]
    · have hnx : -x ∈ S := hS x hx
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      have hne : -x ≠ x := by
        intro hxx
        have h2x : (2 : K) * x = 0 := by linear_combination -hxx
        rcases mul_eq_zero.mp h2x with h | h
        · exact h2 h
        · exact hx0 h
      have hmem : -x ∈ S.erase x := mem_erase.mpr ⟨hne, hnx⟩
      have hSeq : S = insert x (insert (-x) ((S.erase x).erase (-x))) := by
        rw [insert_erase hmem, insert_erase hx]
      have hxS' : x ∉ insert (-x) ((S.erase x).erase (-x)) := by
        rw [mem_insert, not_or]
        exact ⟨fun h => hne h.symm, fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl⟩
      have hnxS' : -x ∉ (S.erase x).erase (-x) := fun h => (mem_erase.mp h).1 rfl
      have h0' : (0 : K) ∉ (S.erase x).erase (-x) :=
        fun h => h0 (mem_of_mem_erase (mem_of_mem_erase h))
      have hst' : ∀ s ∈ (S.erase x).erase (-x), -s ∈ (S.erase x).erase (-x) := by
        intro y hy
        simp only [mem_erase] at hy ⊢
        obtain ⟨hy1, hy2, hy3⟩ := hy
        refine ⟨?_, ?_, hS y hy3⟩
        · intro h; apply hy2; linear_combination -h
        · intro h; apply hy1; linear_combination -h
      have hcardS : S.card = ((S.erase x).erase (-x)).card + 1 + 1 := by
        conv_lhs => rw [hSeq]
        rw [card_insert_of_notMem hxS', card_insert_of_notMem hnxS']
      obtain ⟨ih1, ih2⟩ := ih _ (by omega) _ rfl h0' hst'
      have himg : sqSet S = insert (x ^ 2) (sqSet ((S.erase x).erase (-x))) := by
        unfold sqSet
        conv_lhs => rw [hSeq]
        simp only [image_insert, neg_sq, insert_idem]
      have hx2 : x ^ 2 ∉ sqSet ((S.erase x).erase (-x)) := by
        unfold sqSet
        simp only [mem_image]
        rintro ⟨s, hs, hsx⟩
        have hfac : (s - x) * (s + x) = 0 := by linear_combination hsx
        rcases mul_eq_zero.mp hfac with h | h
        · exact (mem_erase.mp (mem_of_mem_erase hs)).1 (by linear_combination h)
        · exact (mem_erase.mp hs).1 (by linear_combination h)
      refine ⟨?_, ?_⟩
      · have ih1' : (∏ s ∈ sqSet ((S.erase x).erase (-x)), (X - C s)).comp (X ^ 2) =
            ∏ s ∈ (S.erase x).erase (-x), (X - C s) := ih1.symm
        rw [himg]
        conv_lhs => rw [hSeq]
        simp only [loc, prod_insert hxS', prod_insert hnxS', prod_insert hx2]
        rw [mul_comp, ih1']
        simp only [sub_comp, X_comp, C_comp]
        simp only [map_neg, map_pow]
        ring
      · rw [himg, card_insert_of_notMem hx2]
        omega

/-- **Descent of a pencil.**  If the three fibres are closed under `x ↦ -x` (with `0 ∉`, `2 ≠ 0`),
the squared fibres are pairwise disjoint, have half the size, and their locators satisfy the same
linear relation. -/
theorem pencil_descent (h2 : (2 : K) ≠ 0) (F : Fin 3 → Finset K)
    (h0 : ∀ i, (0 : K) ∉ F i) (hst : ∀ i, ∀ s ∈ F i, -s ∈ F i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (coef : Fin 3 → K)
    (hrel : C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) = 0) :
    (C (coef 0) * loc (sqSet (F 0)) + C (coef 1) * loc (sqSet (F 1)) +
        C (coef 2) * loc (sqSet (F 2)) = 0) ∧
      (∀ i, 2 * (sqSet (F i)).card = (F i).card) ∧
      (∀ i j, i ≠ j → Disjoint (sqSet (F i)) (sqSet (F j))) := by
  have hd := fun i => loc_descent h2 (F i) (h0 i) (hst i)
  refine ⟨?_, fun i => (hd i).2, ?_⟩
  · have e : (C (coef 0) * loc (sqSet (F 0)) + C (coef 1) * loc (sqSet (F 1)) +
        C (coef 2) * loc (sqSet (F 2))).comp (X ^ 2) = 0 := by
      simp only [add_comp, mul_comp, C_comp]
      rw [← (hd 0).1, ← (hd 1).1, ← (hd 2).1]
      exact hrel
    rcases comp_eq_zero_iff.mp e with h | ⟨_, h⟩
    · exact h
    · exfalso
      have hdeg := congrArg natDegree h
      simp only [natDegree_X_pow, natDegree_C] at hdeg
      exact absurd hdeg (by norm_num)
  · intro i j hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    simp only [sqSet, mem_image] at hyi hyj
    obtain ⟨s, hs, rfl⟩ := hyi
    obtain ⟨t, ht, hts⟩ := hyj
    have hfac : (t - s) * (t + s) = 0 := by linear_combination hts
    rcases mul_eq_zero.mp hfac with h | h
    · have hts' : t = s := by linear_combination h
      rw [hts'] at ht
      exact Finset.disjoint_left.mp (hdisj i j hij) hs ht
    · have hts' : t = -s := by linear_combination h
      rw [hts'] at ht
      exact Finset.disjoint_left.mp (hdisj i j hij) (hst i s hs) ht

/-- The one-class parity hypothesis `PL(s)` on a domain `G`, for ratios of two locators (no
pencil assumed): a ratio constant on `s` points of one class forces both supports to be closed
under `x ↦ -x` on the other class. -/
def PLone (G : Finset K) (par : K → Bool) (s : ℕ) : Prop :=
  ∀ (A B T : Finset K) (ε : Bool) (v : K), A ⊆ G → B ⊆ G → Disjoint A B → A.card = B.card →
    T ⊆ G → Disjoint T A → Disjoint T B → (∀ t ∈ T, par t = ε) → s ≤ T.card →
    (∀ t ∈ T, (loc A).eval t = v * (loc B).eval t) →
    StableOn (fun x : K => -x) par (!ε) A ∧ StableOn (fun x : K => -x) par (!ε) B

/-- The two-class parity hypothesis `PL*(s)` on a domain `G`. -/
def PLtwo (G : Finset K) (par : K → Bool) (s : ℕ) : Prop :=
  ∀ (A B T : Finset K) (v : K), A ⊆ G → B ⊆ G → Disjoint A B → A.card = B.card →
    T ⊆ G → Disjoint T A → Disjoint T B → s ≤ cnt par true T → s ≤ cnt par false T →
    (∀ t ∈ T, (loc A).eval t = v * (loc B).eval t) →
    Stable (fun x : K => -x) A ∧ Stable (fun x : K => -x) B

omit [DecidableEq K] in
/-- Removing one index of `Fin 3` leaves the other two. -/
theorem erase_three : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
    (Finset.univ : Finset (Fin 3)).erase i = {j, l} := by decide

/-- On a fibre of a pencil, the locator ratio of the other two fibres is constant. -/
theorem ratio_on_fibre (F : Fin 3 → Finset K) (coef : Fin 3 → K) (hcoef : ∀ i, coef i ≠ 0)
    (hrel : C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) = 0)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∀ t ∈ F i, (loc (F j)).eval t = (-(coef l) / coef j) * (loc (F l)).eval t := by
  intro t ht
  have hz : (loc (F i)).eval t = 0 := by
    simp only [loc, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_eq_zero ht (sub_self t)
  have e : ∑ q, coef q * (loc (F q)).eval t = 0 := by
    have h := congrArg (eval t) hrel
    simp only [eval_add, eval_mul, eval_C, eval_zero] at h
    rw [Fin.sum_univ_three]
    exact h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), erase_three i j l hij hil hjl,
    Finset.sum_pair hjl, hz] at e
  rw [div_mul_eq_mul_div, eq_div_iff (hcoef j)]
  linear_combination e

/-- The general hypotheses imply the pencil instances used by `pencil_parity_reduction`. -/
theorem pencil_instances (G : Finset K) (par : K → Bool) (m k : ℕ) (F : Fin 3 → Finset K)
    (hsub : ∀ i, F i ⊆ G) (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (d : ℕ)
    (hcard : ∀ i, (F i).card = d) (coef : Fin 3 → K) (hcoef : ∀ i, coef i ≠ 0)
    (hrel : C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) = 0)
    (hPL : PLone G par m) (hPLs : PLtwo G par k) :
    (∀ i b, m ≤ cnt par b (F i) → ∀ j, j ≠ i →
        StableOn (fun x : K => -x) par (!b) (F j)) ∧
      (∀ i, k ≤ cnt par true (F i) → k ≤ cnt par false (F i) →
        ∀ j, j ≠ i → Stable (fun x : K => -x) (F j)) := by
  have third : ∀ i j : Fin 3, i ≠ j → ∃ l, i ≠ l ∧ j ≠ l := by decide
  constructor
  · intro i b hb j hji
    obtain ⟨l, hil, hjl⟩ := third i j (Ne.symm hji)
    have hrat := ratio_on_fibre F coef hcoef hrel i j l (Ne.symm hji) hil hjl
    have hT : ((F i).filter (fun x => par x = b)) ⊆ F i := filter_subset _ _
    exact (hPL (F j) (F l) ((F i).filter (fun x => par x = b)) b (-(coef l) / coef j)
      (hsub j) (hsub l) (hdisj j l hjl) (by rw [hcard, hcard]) (hT.trans (hsub i))
      (disjoint_of_subset_left hT (hdisj i j (Ne.symm hji)))
      (disjoint_of_subset_left hT (hdisj i l hil))
      (fun t ht => (mem_filter.mp ht).2) hb
      (fun t ht => hrat t (hT ht))).1
  · intro i hk1 hk2 j hji
    obtain ⟨l, hil, hjl⟩ := third i j (Ne.symm hji)
    have hrat := ratio_on_fibre F coef hcoef hrel i j l (Ne.symm hji) hil hjl
    exact (hPLs (F j) (F l) (F i) (-(coef l) / coef j) (hsub j) (hsub l) (hdisj j l hjl)
      (by rw [hcard, hcard]) (hsub i) (hdisj i j (Ne.symm hji)) (hdisj i l hil) hk1 hk2 hrat).1

end Poly

/-- **What survives squaring.**  With `c = αa + βb` and `c' = αa' + βb'` (the values of three
pencil members at `x` and at `-x`), the products `aa', bb', cc'` (values of the norms under
`x ↦ x²`) satisfy the Heron relation up to the square of the cross-Wronskian `ab' - a'b`. -/
theorem heron {R : Type*} [CommRing R] (a a' b b' α β : R) :
    ((α * a + β * b) * (α * a' + β * b') - α ^ 2 * (a * a') - β ^ 2 * (b * b')) ^ 2
      - 4 * (α ^ 2 * (a * a')) * (β ^ 2 * (b * b')) = α ^ 2 * β ^ 2 * (a * b' - a' * b) ^ 2 := by
  ring

/-- Exact side conditions at `n = 2^30`, `d = 2^28 - 2` (each parity class has `2^29` points):
`m = 178956971`, `k = 89478484`. -/
theorem production_quarter_level30 :
    (2 ^ 29 : ℕ) < 3 * 178956971 ∧ 178956971 + 89478484 = (2 ^ 28 - 2) + 1 := by
  norm_num

/-- Exact side conditions after one antipodal descent: `n = 2^29`, `d = 2^27 - 1` (odd), each
class has `2^28` points: `m = 89478486`, `k = 44739242`. -/
theorem production_quarter_level29 :
    (2 ^ 28 : ℕ) < 3 * 89478486 ∧ 89478486 + 44739242 = (2 ^ 27 - 1) + 1 ∧ Odd (2 ^ 27 - 1) := by
  refine ⟨by norm_num, by norm_num, ⟨67108863, by norm_num⟩⟩

/-- Exact side conditions at `n = 2^30`, `d = 2^28 - 1` (odd): `m = 178956971`,
`k = 89478485`. -/
theorem production_half_level30 :
    (2 ^ 29 : ℕ) < 3 * 178956971 ∧ 178956971 + 89478485 = (2 ^ 28 - 1) + 1 ∧
      Odd (2 ^ 28 - 1) := by
  refine ⟨by norm_num, by norm_num, ⟨134217727, by norm_num⟩⟩

/-- The class-size condition `N < 3m` fails for `m - 1` at both levels: the chosen `m` is the least,
and `k = d + 1 - m` the greatest, value this argument allows. -/
theorem thresholds_sharp :
    3 * (178956971 - 1) ≤ (2 ^ 29 : ℕ) ∧ 3 * (89478486 - 1) ≤ (2 ^ 28 : ℕ) := by
  norm_num


section Production
variable {K : Type*} [Field K] [DecidableEq K]

/-- **Conditional exclusion of the quarter-rate successor pencil (H_q).**  Let `G` be a domain
(the order-`2^30` subgroup) with classes of at most `2^29` points, `G'` a domain containing the
squares of `G` (the order-`2^29` subgroup) with classes of at most `2^28` points.  Assume the
one-ratio hypotheses `PL(178956971)` and `PL*(89478484)` on `G`, and `PL(89478486)` and
`PL*(44739242)` on `G'`.  Then three pairwise disjoint `(2^28 - 2)`-point subsets of `G` never
have locators satisfying a linear relation with nonzero coefficients. -/
theorem quarter_successor_excluded (h2 : (2 : K) ≠ 0)
    (G : Finset K) (par : K → Bool) (hG0 : (0 : K) ∉ G) (hclass : ∀ b, cnt par b G ≤ 2 ^ 29)
    (G' : Finset K) (par' : K → Bool) (hG0' : (0 : K) ∉ G')
    (hclass' : ∀ b, cnt par' b G' ≤ 2 ^ 28) (hsq : ∀ x ∈ G, x ^ 2 ∈ G')
    (PL30 : PLone G par 178956971) (PLs30 : PLtwo G par 89478484)
    (PL29 : PLone G' par' 89478486) (PLs29 : PLtwo G' par' 44739242)
    (F : Fin 3 → Finset K) (coef : Fin 3 → K)
    (hsub : ∀ i, F i ⊆ G) (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hcard : ∀ i, (F i).card = 2 ^ 28 - 2) (hcoef : ∀ i, coef i ≠ 0)
    (hrel : C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) = 0) :
    False := by
  obtain ⟨PLa, PLb⟩ :=
    pencil_instances G par _ _ F hsub hdisj _ hcard coef hcoef hrel PL30 PLs30
  have hst := pencil_parity_reduction G par (2 ^ 29) (2 ^ 28 - 2) 178956971 89478484 F hsub hdisj
    hcard hclass coef hcoef hrel (by norm_num) (by norm_num) PLa PLb
  have h0 : ∀ i, (0 : K) ∉ F i := fun i h => hG0 (hsub i h)
  obtain ⟨hrel', hcard2, hdisj'⟩ := pencil_descent h2 F h0 hst hdisj coef hrel
  have hcard' : ∀ i, (sqSet (F i)).card = 2 ^ 27 - 1 := by
    intro i
    have h := hcard2 i
    rw [hcard i] at h
    omega
  have hsub' : ∀ i, sqSet (F i) ⊆ G' := by
    intro i y hy
    simp only [sqSet, mem_image] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    exact hsq s (hsub i hs)
  obtain ⟨PLa', PLb'⟩ := pencil_instances G' par' _ _ (fun i => sqSet (F i)) hsub' hdisj' _
    hcard' coef hcoef hrel' PL29 PLs29
  exact no_odd_degree G' par' (2 ^ 28) (2 ^ 27 - 1) 89478486 44739242 (fun i => sqSet (F i))
    hsub' hdisj' hcard' hclass' coef hcoef hrel' (by norm_num) (by norm_num) PLa' PLb' h2 hG0'
    ⟨67108863, by norm_num⟩

/-- **Conditional exclusion of the half-rate pencils (H_h).**  Under `PL(178956971)` and
`PL*(89478485)` on `G` (classes of at most `2^29` points), three pairwise disjoint
`(2^28 - 1)`-point subsets of `G` never have locators satisfying a linear relation with nonzero
coefficients. -/
theorem half_degree_excluded (h2 : (2 : K) ≠ 0)
    (G : Finset K) (par : K → Bool) (hG0 : (0 : K) ∉ G) (hclass : ∀ b, cnt par b G ≤ 2 ^ 29)
    (PL30 : PLone G par 178956971) (PLs30 : PLtwo G par 89478485)
    (F : Fin 3 → Finset K) (coef : Fin 3 → K)
    (hsub : ∀ i, F i ⊆ G) (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hcard : ∀ i, (F i).card = 2 ^ 28 - 1) (hcoef : ∀ i, coef i ≠ 0)
    (hrel : C (coef 0) * loc (F 0) + C (coef 1) * loc (F 1) + C (coef 2) * loc (F 2) = 0) :
    False := by
  obtain ⟨PLa, PLb⟩ :=
    pencil_instances G par _ _ F hsub hdisj _ hcard coef hcoef hrel PL30 PLs30
  exact no_odd_degree G par (2 ^ 29) (2 ^ 28 - 1) 178956971 89478485 F hsub hdisj hcard hclass
    coef hcoef hrel (by norm_num) (by norm_num) PLa PLb h2 hG0 ⟨134217727, by norm_num⟩

end Production

#print axioms reduction
#print axioms even_card_of_stable
#print axioms pencil_closure
#print axioms pencil_parity_reduction
#print axioms no_odd_degree
#print axioms heron
#print axioms production_quarter_level30
#print axioms production_quarter_level29
#print axioms production_half_level30
#print axioms thresholds_sharp
#print axioms loc_descent
#print axioms pencil_descent
#print axioms erase_three
#print axioms ratio_on_fibre
#print axioms pencil_instances
#print axioms quarter_successor_excluded
#print axioms half_degree_excluded

end ArkLib.ProximityGap.Frontier.TransferParityReduction
