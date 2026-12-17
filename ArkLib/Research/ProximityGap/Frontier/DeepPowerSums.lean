/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Bounding a simultaneous fibre by pure leading powers

The variables are indexed by `ι`, the finite set of distinct solutions by `X`.
A weighted triangular relation on each coordinate suffices. There is no
formal-polynomial or algebraic-closure assumption in this counting step.
See `deep-power-sums.md` for the application to sampled openings.
-/

set_option autoImplicit false
namespace ProximityGap.DeepPowerSums

variable {ι X K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Evaluation of one monomial on a finite configuration. -/
def mono (v : X → ι → K) (x : X) (a : ι → ℕ) : K := ∏ i, v x i ^ a i

/-- A pure power in variable `i`. -/
def axis (i : ι) (d : ℕ) : ι → ℕ := fun j => if j = i then d else 0

omit [DecidableEq ι] in
theorem mono_add (v : X → ι → K) (x : X) (a b : ι → ℕ) :
    mono v x (a + b) = mono v x a * mono v x b := by
  simp only [mono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mono_axis (v : X → ι → K) (x : X) (i : ι) (d : ℕ) :
    mono v x (axis i d) = v x i ^ d := by
  unfold mono axis
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- A signed measure that kills every monomial vanishes at each atom.
Remove one other atom at a time by multiplying by a linear factor. -/
theorem isolate [DecidableEq X] (v : X → ι → K) (hv : Function.Injective v)
    (x : X) (s : Finset X) (hx : x ∉ s) (f : X → K)
    (h : ∀ a, ∑ y ∈ insert x s, f y * mono v y a = 0) : f x = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa [mono] using h 0
  | @insert y s hy ih =>
    simp only [Finset.mem_insert, not_or] at hx
    obtain ⟨i, hi⟩ : ∃ i, v x i ≠ v y i := by
      by_contra! he
      exact hx.1 (hv (funext he))
    let g : X → K := fun z => f z * (v z i - v y i)
    have hg : ∀ a, ∑ z ∈ insert x s, g z * mono v z a = 0 := by
      intro a
      have hz : ∑ z ∈ insert x (insert y s), g z * mono v z a = 0 := by
        calc
          _ = (∑ z ∈ insert x (insert y s), f z * mono v z (a + axis i 1)) -
              (∑ z ∈ insert x (insert y s), f z * mono v z a) * v y i := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro z _
            rw [mono_add, mono_axis, pow_one]
            unfold g
            ring
          _ = 0 := by rw [h, h, zero_mul, sub_zero]
      rw [Finset.insert_comm, Finset.sum_insert (by simp [Ne.symm hx.1, hy])] at hz
      simpa [g] using hz
    exact (mul_eq_zero.mp (ih hx.2 g hg)).resolve_right (sub_ne_zero.mpr hi)

/-- The weighted degree used in the triangular reduction. -/
def score (w a : ι → ℕ) : ℕ := ∑ i, w i * a i

omit [DecidableEq ι] in
theorem score_add (w a b : ι → ℕ) : score w (a + b) = score w a + score w b := by
  simp only [score, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]

variable [Fintype X]

/-- An equation for the pure power in each variable, with a strict decrease
in the same weighted degree. Rows may have arbitrary lower cross terms. -/
structure Reduction (v : X → ι → K) (limit w : ι → ℕ) (J : Type*) where
  terms : ι → Finset J
  powers : J → (ι → ℕ)
  coeff : ι → J → K
  drop : ∀ i t, t ∈ terms i → score w (powers t) < score w (axis i (limit i))
  eqn : ∀ x i, mono v x (axis i (limit i)) = ∑ t ∈ terms i, coeff i t * mono v x (powers t)

variable {v : X → ι → K} {limit w : ι → ℕ} {J : Type*}

/-- A measure killing the small monomial box kills all monomials. -/
theorem reduce (r : Reduction v limit w J) (f : X → K)
    (hbox : ∀ a, (∀ i, a i < limit i) → ∑ x, f x * mono v x a = 0)
    (a : ι → ℕ) : ∑ x, f x * mono v x a = 0 := by
  induction a using (measure (score w)).wf.induction with
  | h a ih =>
    by_cases ha : ∀ i, a i < limit i
    · exact hbox a ha
    obtain ⟨i, hi⟩ := not_forall.mp ha
    let b : ι → ℕ := a - axis i (limit i)
    have hab : b + axis i (limit i) = a := by
      funext j
      by_cases hji : j = i
      · subst j
        simpa [b, axis] using Nat.sub_add_cancel (Nat.le_of_not_gt hi)
      · simp [b, axis, hji]
    have hl : ∀ t ∈ r.terms i, ∑ x, f x * mono v x (b + r.powers t) = 0 := by
      intro t ht
      apply ih
      change score w (b + r.powers t) < score w a
      have hh := Nat.add_lt_add_left (r.drop i t ht) (score w b)
      rwa [← score_add, ← score_add, hab] at hh
    calc
      _ = ∑ x, ∑ t ∈ r.terms i, r.coeff i t * (f x * mono v x (b + r.powers t)) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [← hab, mono_add, r.eqn, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro t _
        rw [mono_add]
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro t ht
        rw [← Finset.mul_sum, hl t ht, mul_zero]

/-- A common solution set injectively parametrized by its coordinates
has size at most the product of the pure leading exponents. -/
theorem fibre_card [Fintype K] (hv : Function.Injective v)
    (r : Reduction v limit w J) : Fintype.card X ≤ ∏ i, limit i := by
  classical
  let M : (X → K) → ((i : ι) → Fin (limit i)) → K :=
    fun f a => ∑ x, f x * mono v x (fun i => (a i).val)
  have hinj : Function.Injective M := by
    intro f g he
    have hb : ∀ a, (∀ i, a i < limit i) → ∑ x, (f x - g x) * mono v x a = 0 := by
      intro a ha
      simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact congrFun he (fun i => ⟨a i, ha i⟩)
    funext x
    apply sub_eq_zero.mp
    apply isolate v hv x (Finset.univ.erase x) (by simp) (fun y => f y - g y)
    rw [Finset.insert_erase (Finset.mem_univ x)]
    exact reduce r _ hb
  have hn := Fintype.card_le_of_injective M hinj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_pi] at hn
  simp only [Fintype.card_fin] at hn
  exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := K))).mp hn

/-- Sum over a row of monic polynomials, with a separate power shift
for each variable. The degree is the last index, included in the row. -/
def row (v : X → ι → K) (x : X) (d : ℕ) (e : ι → ℕ) (c : ℕ → K) : K :=
  ∑ p ∈ Finset.univ ×ˢ Finset.range (d + 1), c p.2 * v x p.1 ^ (p.2 + e p.1)

theorem score_axis (w : ι → ℕ) (i : ι) (d : ℕ) :
    score w (axis i d) = w i * d := by
  unfold score axis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The common fibre bound for the weighted evaluations of a monic
row-echelon basis. Targets are arbitrary, allowing some sampled variables
to have been fixed in advance. Only the strict comparisons between the
leading degrees must be supplied. -/
theorem power_sum_card [Fintype K] (hv : Function.Injective v)
    (d e w : ι → ℕ) (c : ι → ℕ → K) (target : ι → K)
    (hmonic : ∀ i, c i (d i) = 1)
    (hw : ∀ i, 0 < w i) (he : ∀ i, 0 < e i)
    (hdiag : ∀ i j, i ≠ j → w j * (d i + e j) < w i * (d i + e i))
    (heq : ∀ x i, row v x (d i) e (c i) = target i) :
    Fintype.card X ≤ ∏ i, (d i + e i) := by
  classical
  let all (i : ι) := (Finset.univ : Finset ι) ×ˢ Finset.range (d i + 1)
  let rest (i : ι) := (all i).erase (i, d i)
  let terms (i : ι) := insert none ((rest i).image some)
  let powers : Option (ι × ℕ) → ι → ℕ :=
    fun t => t.elim 0 (fun p => axis p.1 (p.2 + e p.1))
  let coeff : ι → Option (ι × ℕ) → K :=
    fun i t => t.elim (target i) (fun p => -c i p.2)
  refine fibre_card (w := w) hv (J := Option (ι × ℕ))
    ⟨terms, powers, coeff, ?_, ?_⟩
  · intro i t ht
    rw [score_axis]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · change score w 0 < _
      simp only [score, Pi.zero_apply, Nat.mul_zero, Finset.sum_const_zero]
      exact Nat.mul_pos (hw i) (by have := he i; omega)
    obtain ⟨⟨j, a⟩, hp, rfl⟩ := Finset.mem_image.mp ht
    change score w (axis j (a + e j)) < _
    rw [score_axis]
    have ha : a ≤ d i := by
      simpa [all, Nat.lt_succ_iff] using (Finset.mem_erase.mp hp).2
    by_cases hji : i = j
    · subst j
      have hne : a ≠ d i := by simpa using (Finset.mem_erase.mp hp).1
      exact Nat.mul_lt_mul_of_pos_left (by omega) (hw i)
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left (w j) (Nat.add_le_add_right ha _)) (hdiag i j hji)
  · intro x i
    have hn : none ∉ (rest i).image some := by simp
    have hm : (i, d i) ∈ all i := by simp [all]
    have hr := heq x i
    unfold row at hr
    rw [← Finset.add_sum_erase _ _ hm] at hr
    simp only [hmonic, one_mul] at hr
    rw [Finset.sum_insert hn, Finset.sum_image (by
      intro a _ b _ h; exact Option.some.inj h)]
    simp only [powers, Option.elim_none, Option.elim_some, coeff, mono_axis, neg_mul,
      Finset.sum_neg_distrib]
    have h0 : mono v x 0 = 1 := by simp [mono]
    rw [h0, mul_one, ← hr]
    exact (add_neg_cancel_right _ _).symm

/-- Clear denominators while extending a finite sequence of prescribed
adjacent weight ratios. -/
theorem ratios (s : ℕ → ℕ) (hs : ∀ i, 0 < s i) (n : ℕ) :
    ∃ w : ℕ → ℕ, (∀ i, 0 < w i) ∧
      ∀ i, i < n → w (i+1) * s i = w i * (s i + 2) := by
  induction n with
  | zero => exact ⟨fun _ => 1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hstep⟩ := ih
    refine ⟨fun i => if i = n + 1 then w n * (s n + 2) else w i * s n, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact Nat.mul_pos (hw n) (by omega)
      · exact Nat.mul_pos (hw i) (hs n)
    intro i hi
    by_cases he : i = n
    · subst i
      simp only [ite_true, Nat.ne_of_lt (Nat.lt_succ_self n), ite_false]
      ring
    · simp only [show i + 1 ≠ n + 1 by omega, show i ≠ n + 1 by omega, ite_false]
      calc
        _ = w (i + 1) * s i * s n := by ring
        _ = _ := by rw [hstep i (by omega)]; ring

/-- The adjacent score difference changes sign at the midpoint between
two successive leading degrees. -/
theorem adjacent (a b D e x : ℕ) (ha : 0 < a) (hD : 0 < D)
    (h : b * D = a * (D + 2)) :
    (D < 2 * (x + e) → a * (x + (e + 1)) < b * (x + e)) ∧
    (2 * (x + e) < D → b * (x + e) < a * (x + (e + 1))) := by
  have left : D * (a * (x + (e + 1))) = a * (D * (x + e) + D) := by ring
  have right : D * (b * (x + e)) = a * (D * (x + e) + 2 * (x + e)) := by
    calc
      _ = b * D * (x + e) := by ring
      _ = _ := by rw [h]; ring
  constructor
  · intro hh
    apply (Nat.mul_lt_mul_left hD).mp
    rw [left, right]
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hh _) ha
  · intro hh
    apply (Nat.mul_lt_mul_left hD).mp
    rw [left, right]
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hh _) ha

/-- Explicit positive weights for all cross comparisons. The leading
degree in row i is d i, and the shifts descend from n to one. -/
theorem diagonal (n : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i j, i < j → j < n → d i < d j) :
    ∃ w : ℕ → ℕ, (∀ i, 0 < w i) ∧ ∀ t i, t < n → i < n → t ≠ i →
      w i * (d t + (n-i)) < w t * (d t + (n-t)) := by
  let s := fun i => max 1 (d i + d (i+1) + 2*(n-(i+1)))
  have hs : ∀ i, 0 < s i := fun i => by unfold s; omega
  obtain ⟨w, hw, hstep⟩ := ratios s hs n
  refine ⟨w, hw, ?_⟩
  intro t i ht hi hne
  let F := fun j => w j * (d t + (n-j))
  have hseq : ∀ j, j+1 < n → (j < t → F j < F (j+1)) ∧ (t ≤ j → F (j+1) < F j) := by
    intro j hj
    have hnext := hd j (j+1) (by omega) hj
    have hjj := adjacent _ _ _ (n-(j+1)) (d t) (hw j) (hs j) (hstep j (by omega))
    change (j < t → w j * (d t + (n-j)) < _) ∧ (t ≤ j → _ < w j * (d t + (n-j)))
    rw [show n-j = n-(j+1)+1 by omega]
    constructor
    · intro hjt
      apply hjj.1
      by_cases he : j+1 = t
      · subst t; unfold s; omega
      have := hd (j+1) t (by omega) ht
      unfold s; omega
    · intro htj
      apply hjj.2
      by_cases he : t = j
      · subst j; unfold s; omega
      have := hd t j (by omega) (by omega)
      unfold s; omega
  change F i < F t
  rcases lt_or_gt_of_ne (Ne.symm hne) with hit | hti
  · suffices ∀ b, i < b → b ≤ t → F i < F b from this t hit (by omega)
    intro b
    induction b with
    | zero => omega
    | succ b ih =>
      intro hib hbt
      have h := (hseq b (by omega)).1 (by omega)
      by_cases he : i = b
      · exact he.symm ▸ h
      · exact lt_trans (ih (by omega) (by omega)) h
  · suffices ∀ b, t < b → b < n → F b < F t from this i hti hi
    intro b
    induction b with
    | zero => omega
    | succ b ih =>
      intro htb hbn
      have h := (hseq b hbn).2 (by omega)
      by_cases he : t = b
      · subst b; exact h
      · exact lt_trans h (ih (by omega) (by omega))

/-- With j distinct monic leading degrees below k, any prescribed
j outputs on the j sampled points occur on at most k^j tuples. -/
theorem joint_card [Fintype K] (j k : ℕ) (v : X → Fin j → K) (hv : Function.Injective v)
    (d : ℕ → ℕ) (hd : ∀ a b, a < b → b < j → d a < d b) (hk : ∀ i, i < j → d i < k)
    (c : Fin j → ℕ → K) (target : Fin j → K) (hc : ∀ i, c i (d i.val) = 1)
    (heq : ∀ x i, row v x (d i.val) (fun a => j - a.val) (c i) = target i) :
    Fintype.card X ≤ k ^ j := by
  obtain ⟨w, hw, hdiag⟩ := diagonal j d hd
  have hl : ∀ i : Fin j, d i.val + (j - i.val) ≤ k := by
    intro i
    have step : ∀ b, i.val ≤ b → b < j → d i.val + b ≤ d b + i.val := by
      intro b
      induction b with
      | zero =>
        intro h _
        rw [show i.val = 0 by omega]
      | succ b ih =>
        intro h hbj
        by_cases e : i.val = b + 1
        · rw [e]
        have := hd b (b+1) (by omega) hbj
        have := ih (by omega) (by omega)
        omega
    have hi := i.isLt
    have := step (j-1) (by omega) (by omega)
    have := hk (j-1) (by omega)
    omega
  calc
    _ ≤ ∏ i : Fin j, (d i.val + (j - i.val)) :=
      power_sum_card hv (fun i => d i.val) (fun i => j - i.val) (fun i => w i.val)
        c target hc (fun i => hw i.val) (fun i => Nat.sub_pos_of_lt i.isLt)
        (fun a b h => hdiag _ _ a.isLt b.isLt (fun he => h (Fin.ext he))) heq
    _ ≤ ∏ _i : Fin j, k := Finset.prod_le_prod (fun i _ => hl i)
    _ = _ := by simp

#print axioms joint_card
#print axioms isolate
#print axioms reduce
#print axioms fibre_card
#print axioms power_sum_card
#print axioms diagonal

end ProximityGap.DeepPowerSums
