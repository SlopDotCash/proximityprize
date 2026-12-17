/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Detecting a list from low moments of its error sets

Integer weights on subsets need not have bounded size. Only the number of
positive atoms on one side of a comparison is bounded. In applications
each atom is the error set of a message and its weight counts choices of
a marked set of hits.
-/

set_option autoImplicit false
namespace ProximityGap.ListErrorMoments
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Sum the weights of all error patterns containing a given set. -/
def moment (s : Finset (Finset ι)) (f : Finset ι → ℤ) (u : Finset ι) : ℤ :=
  ∑ a ∈ s.filter (fun a => u ⊆ a), f a

omit [DecidableEq ι] in
private theorem positive_exists (s : Finset (Finset ι)) (f : Finset ι → ℤ)
    (tot : ∑ a ∈ s, f a = 0) (nz : ∃ a ∈ s, f a ≠ 0) :
    ∃ a ∈ s, 0 < f a := by
  by_contra! h
  obtain ⟨a, ha, ne⟩ := nz
  have z : ∑ b ∈ s, f b < ∑ _b ∈ s, (0 : ℤ) :=
    sum_lt_sum h ⟨a, ha, lt_of_le_of_ne (h a ha) ne⟩
  simp [tot] at z

/-- A nonzero signed discrepancy invisible on all sets of size at most
`r` needs at least `2^r` strictly positive coefficients. -/
theorem positive_lower (r : ℕ) (s : Finset (Finset ι)) (f : Finset ι → ℤ)
    (zero : ∀ u : Finset ι, u.card ≤ r → moment s f u = 0)
    (nz : ∃ a ∈ s, f a ≠ 0) :
    2 ^ r ≤ (s.filter fun a => 0 < f a).card := by
  induction r generalizing s with
  | zero =>
    have tot : ∑ a ∈ s, f a = 0 := by simpa [moment] using zero ∅ (by simp)
    obtain ⟨a, ha, hp⟩ := positive_exists s f tot nz
    rw [pow_zero]
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hp⟩⟩
  | succ r ih =>
    have tot : ∑ a ∈ s, f a = 0 := by simpa [moment] using zero ∅ (by simp)
    obtain ⟨a, ha, pa⟩ := positive_exists s f tot nz
    obtain ⟨b, hb, pb⟩ := positive_exists s (fun x => -f x)
      (by rw [sum_neg_distrib, tot, neg_zero]) ⟨a, ha, neg_ne_zero.mpr pa.ne'⟩
    have sep : ∃ i : ι, (i ∈ a ∧ i ∉ b) ∨ (i ∈ b ∧ i ∉ a) := by
      by_contra! no
      have eq : a = b := by
        ext i
        specialize no i
        tauto
      rw [eq] at pa
      omega
    obtain ⟨i, hi⟩ := sep
    let yes := s.filter fun a => i ∈ a
    let no := s.filter fun a => i ∉ a
    have pos (u : Finset ι) (hu : u.card ≤ r) : moment yes f u = 0 := by
      have hc : (insert i u).card ≤ r + 1 :=
        (card_insert_le i u).trans (Nat.add_le_add_right hu 1)
      simpa [moment, yes, filter_filter, insert_subset_iff] using zero _ hc
    have neg (u : Finset ι) (hu : u.card ≤ r) : moment no f u = 0 := by
      have h : moment yes f u + moment no f u = moment s f u := by
        unfold moment yes no
        simp only [filter_filter]
        simpa only [filter_filter, and_comm] using
          sum_filter_add_sum_filter_not (s.filter (fun a => u ⊆ a)) (fun a => i ∈ a) f
      rw [pos u hu, zero u (by omega), zero_add] at h
      exact h
    have y : ∃ x ∈ yes, f x ≠ 0 := by
      rcases hi with h | h
      · exact ⟨a, mem_filter.mpr ⟨ha, h.1⟩, pa.ne'⟩
      · exact ⟨b, mem_filter.mpr ⟨hb, h.1⟩, by omega⟩
    have n : ∃ x ∈ no, f x ≠ 0 := by
      rcases hi with h | h
      · exact ⟨b, mem_filter.mpr ⟨hb, h.2⟩, by omega⟩
      · exact ⟨a, mem_filter.mpr ⟨ha, h.2⟩, pa.ne'⟩
    have partition : (yes.filter fun a => 0 < f a).card +
        (no.filter fun a => 0 < f a).card = (s.filter fun a => 0 < f a).card := by
      simpa only [yes, no, filter_filter, and_comm] using
        card_filter_add_card_filter_not (s := s.filter fun a => 0 < f a) (fun a => i ∈ a)
    rw [← partition, pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih yes pos y) (ih no neg n)

/-- A competing nonnegative distribution may have arbitrarily many atoms.
If the original is sparse, the moments still force equality. -/
theorem unique_of_sparse (r : ℕ) (s : Finset (Finset ι)) (f g : Finset ι → ℤ)
    (nonneg : ∀ a ∈ s, 0 ≤ g a)
    (small : (s.filter fun a => 0 < f a).card < 2 ^ r)
    (same : ∀ u : Finset ι, u.card ≤ r → moment s f u = moment s g u) :
    ∀ a ∈ s, f a = g a := by
  intro a ha
  by_contra h
  have z (u : Finset ι) (hu : u.card ≤ r) :
      moment s (fun x => f x - g x) u = 0 := by
    simpa only [moment, sum_sub_distrib, sub_eq_zero] using same u hu
  have le := positive_lower r s _ z ⟨a, ha, sub_ne_zero.mpr h⟩
  refine small.not_ge (le.trans (card_le_card ?_))
  intro b hb
  obtain ⟨hs, hh⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hs, by have := nonneg b hs; omega⟩

/-- One error pattern contributes once per window in which all required
errors occur, weighted by the number of ways to mark the hits. -/
def contribution (g x u : Finset ι) (t r : ℕ) : ℤ :=
  ∑ j ∈ g.powersetCard (t + r),
    if u ⊆ x ∩ j then (↑((j \ x).card.choose t) : ℤ) else 0

private theorem one_window (g x u j : Finset ι) (t : ℕ)
    (hu : u ⊆ x) (hj : j ⊆ g) :
    (if u ⊆ x ∩ j then (↑((j \ x).card.choose t) : ℤ) else 0) =
      ∑ v ∈ (g \ x).powersetCard t, if v ∪ u ⊆ j then (1 : ℤ) else 0 := by
  by_cases h : u ⊆ j
  · rw [ite_eq_left (subset_inter hu h), sum_boole]
    have eq : ((g \ x).powersetCard t).filter (fun v => v ∪ u ⊆ j) =
        (j \ x).powersetCard t := by
      ext v
      simp only [mem_filter, mem_powersetCard, union_subset_iff, h, and_true]
      constructor
      · rintro ⟨⟨hv, ht⟩, hvj⟩
        exact ⟨fun i hi => mem_sdiff.mpr ⟨hvj hi, (mem_sdiff.mp (hv hi)).2⟩, ht⟩
      · rintro ⟨hv, ht⟩
        exact ⟨⟨fun i hi => mem_sdiff.mpr ⟨hj (mem_sdiff.mp (hv hi)).1,
          (mem_sdiff.mp (hv hi)).2⟩, ht⟩, fun i hi => (mem_sdiff.mp (hv hi)).1⟩
    rw [eq, card_powersetCard]
  · rw [ite_eq_right (fun e => h (e.trans inter_subset_right))]
    exact (sum_eq_zero fun v _ => ite_eq_right (fun e => h (subset_union_right.trans e))).symm

/-- Double counting removes the bias from messages with extra hits. -/
theorem contribution_eq (g x u : Finset ι) (t r : ℕ)
    (hx : x ⊆ g) (hu : u.card ≤ r) :
    contribution g x u t r =
      (↑((g.card - (t + u.card)).choose (r - u.card)) : ℤ) *
      (if u ⊆ x then (↑((g \ x).card.choose t) : ℤ) else 0) := by
  unfold contribution
  by_cases h : u ⊆ x
  · rw [ite_eq_left h]
    trans ∑ j ∈ g.powersetCard (t+r), ∑ v ∈ (g \ x).powersetCard t,
          if v ∪ u ⊆ j then (1 : ℤ) else 0
    · exact sum_congr rfl fun j hj => one_window g x u j t h (mem_powersetCard.mp hj).1
    rw [sum_comm]
    trans ∑ _v ∈ (g \ x).powersetCard t,
        (↑((g.card - (t + u.card)).choose (r - u.card)) : ℤ)
    · apply sum_congr rfl
      intro v hv
      obtain ⟨hs, ht⟩ := mem_powersetCard.mp hv
      have sub : v ∪ u ⊆ g := union_subset (hs.trans sdiff_subset) (h.trans hx)
      have dis : Disjoint v u := (disjoint_of_subset_left hs disjoint_sdiff_self_left).mono_right h
      have card : (v ∪ u).card = t + u.card := (card_union_of_disjoint dis).trans (by rw [ht])
      rw [sum_boole, card_filter_powersetCard_subset _ _ _ sub (by omega), card,
        Nat.add_sub_add_left]
    · rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
  · rw [ite_eq_right h, mul_zero]
    exact sum_eq_zero fun _ _ => ite_eq_right (fun e => h (e.trans inter_subset_left))

/-- The aggregated window statistic is a known multiple of a Boolean moment. -/
theorem window_moment (g u : Finset ι) (s : Finset (Finset ι)) (t r : ℕ)
    (sub : ∀ x ∈ s, x ⊆ g) (hu : u.card ≤ r) :
    ∑ x ∈ s, contribution g x u t r =
      (↑((g.card - (t + u.card)).choose (r - u.card)) : ℤ) *
        moment s (fun x => ↑((g \ x).card.choose t)) u := by
  unfold moment
  rw [sum_filter, mul_sum]
  exact sum_congr rfl fun x hx => contribution_eq g x u t r (sub x hx) hu

/-- Actual weights count the possible marks on the complement. -/
def marks (g : Finset ι) (s : Finset (Finset ι)) (t : ℕ) (x : Finset ι) : ℤ :=
  if x ∈ s then ↑((g \ x).card.choose t) else 0

/-- For a family of distinct error sets, the observed sums admit a
nonnegative explanation with at most B atoms exactly when there are at
most B error sets. No size restriction is made on the actual family. -/
theorem budget_iff (g : Finset ι) (s : Finset (Finset ι)) (t r B : ℕ)
    (room : t + r ≤ g.card) (cut : B < 2 ^ r)
    (sub : ∀ x ∈ s, x ⊆ g) (valid : ∀ x ∈ s, t ≤ (g \ x).card) :
    s.card ≤ B ↔
      ∃ f : Finset ι → ℤ, (∀ a ∈ g.powerset, 0 ≤ f a) ∧
        (g.powerset.filter fun a => 0 < f a).card ≤ B ∧
        ∀ u : Finset ι, u.card ≤ r →
          ∑ x ∈ s, contribution g x u t r =
          (↑((g.card - (t + u.card)).choose (r - u.card)) : ℤ) *
            moment g.powerset f u := by
  have hs : s ⊆ g.powerset := fun x hx => mem_powerset.mpr (sub x hx)
  have pos (x : Finset ι) : 0 < marks g s t x ↔ x ∈ s := by
    unfold marks
    by_cases h : x ∈ s
    · rw [ite_eq_left h]
      exact iff_of_true (by exact_mod_cast Nat.choose_pos (valid x h)) h
    · simp [h]
  have supp : (g.powerset.filter fun a => 0 < marks g s t a) = s := by
    ext x
    rw [mem_filter, pos]
    exact and_iff_right_of_imp fun h => hs h
  have hwin (u : Finset ι) (hu : u.card ≤ r) :
      ∑ x ∈ s, contribution g x u t r =
        (↑((g.card - (t + u.card)).choose (r - u.card)) : ℤ) *
          moment g.powerset (marks g s t) u := by
    rw [window_moment g u s t r sub hu]
    congr 1
    unfold moment
    rw [← sum_subset (filter_subset_filter (fun a => u ⊆ a) hs) (f := marks g s t) ?_]
    · apply sum_congr rfl
      intro a ha
      exact (ite_eq_left (mem_filter.mp ha).1).symm
    · intro a ha h
      exact ite_eq_right fun e => h (mem_filter.mpr ⟨e, (mem_filter.mp ha).2⟩)
  constructor
  · intro small
    refine ⟨marks g s t, ?_, by rwa [supp], hwin⟩
    intro a _
    unfold marks
    split <;> simp
  · rintro ⟨f, _, few, test⟩
    have same : ∀ u : Finset ι, u.card ≤ r →
        moment g.powerset f u = moment g.powerset (marks g s t) u := by
      intro u hu
      have nz : (↑((g.card - (t + u.card)).choose (r - u.card)) : ℤ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (n := g.card - (t + u.card))
          (k := r - u.card) (by omega)).ne'
      exact mul_left_cancel₀ nz ((test u hu).symm.trans (hwin u hu))
    have eq := unique_of_sparse r g.powerset f (marks g s t)
      (by intro a _; unfold marks; split <;> simp) (few.trans_lt cut) same
    have eqs : (g.powerset.filter fun a => 0 < f a) = s := by
      rw [← supp]
      exact filter_congr fun a ha => by rw [eq a ha]
    rwa [eqs] at few

section Decoder
variable {α : Type*}

/-- The decoder sees the errors on its own sites. A blank is the empty
family, whereas a perfect local answer is the singleton containing ∅. -/
def answers (book : Finset α) (err : α → Finset ι) (t : ℕ) (j : Finset ι) :
    Finset (Finset ι) :=
  (book.filter fun a => t ≤ (j \ err a).card).image fun a => err a ∩ j

/-- Local decoding is unique for a code with fewer than k common hits
between different messages. This includes joint hits in any width. -/
theorem local_unique (g j : Finset ι) (book : Finset α) (err : α → Finset ι)
    (k t r : ℕ) (dist : ∀ a ∈ book, ∀ b ∈ book, a ≠ b →
      (g \ (err a ∪ err b)).card < k)
    (slack : k + r ≤ t) (sub : j ⊆ g) (size : j.card = t + r) :
    (book.filter fun a => t ≤ (j \ err a).card).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨ha, h₁⟩ := mem_filter.mp ha
  obtain ⟨hb, h₂⟩ := mem_filter.mp hb
  by_contra h
  have h₃ := dist a ha b hb h
  have h₄ : (j \ err a) ∪ (j \ err b) ⊆ j := union_subset sdiff_subset sdiff_subset
  have h₅ : (j \ err a) ∩ (j \ err b) ⊆ g \ (err a ∪ err b) := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hxa).1,
      fun he => (mem_union.mp he).elim (mem_sdiff.mp hxa).2 (mem_sdiff.mp hxb).2⟩
  have := card_union_add_card_inter (j \ err a) (j \ err b)
  have u := card_le_card h₄
  have i := card_le_card h₅
  omega

/-- This statistic uses only the unordered tally of local answers. -/
def tally (g u : Finset ι) (book : Finset α) (err : α → Finset ι) (t r : ℕ) : ℤ :=
  ∑ j ∈ g.powersetCard (t+r), ∑ v ∈ answers book err t j,
    if u ⊆ v then (↑((t+r-v.card).choose t) : ℤ) else 0

theorem tally_eq (g u : Finset ι) (book : Finset α) (err : α → Finset ι)
    (k t r : ℕ) (dist : ∀ a ∈ book, ∀ b ∈ book, a ≠ b →
      (g \ (err a ∪ err b)).card < k)
    (slack : k + r ≤ t) :
    tally g u book err t r =
      ∑ a ∈ book.filter (fun a => t ≤ (g \ err a).card), contribution g (err a) u t r := by
  unfold tally contribution
  rw [sum_comm (s := book.filter _)]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hj
  have uniq := local_unique g j book err k t r dist slack sub size
  unfold answers
  have hinj : Set.InjOn (fun a => err a ∩ j)
      ↑(book.filter fun a => t ≤ (j \ err a).card) :=
    fun a ha b hb _ => card_le_one.mp uniq a ha b hb
  rw [sum_image hinj, sum_filter, sum_filter]
  apply sum_congr rfl
  intro a _
  have card : (j \ err a).card = t + r - (err a ∩ j).card := by rw [card_sdiff, size]
  by_cases h : t ≤ (j \ err a).card
  · have hg : t ≤ (g \ err a).card :=
      h.trans (card_le_card (fun _ he => mem_sdiff.mpr
        ⟨sub (mem_sdiff.mp he).1, (mem_sdiff.mp he).2⟩))
    rw [ite_eq_left h, ite_eq_left hg, card]
  · simp [h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

/-- A list test stated directly in terms of local decoder outputs and
an integer budget. No bound on the actual number of candidates is assumed. -/
theorem decoder_budget_iff (g : Finset ι) (book : Finset α) (err : α → Finset ι)
    (k t r B : ℕ) (dist : ∀ a ∈ book, ∀ b ∈ book, a ≠ b →
      (g \ (err a ∪ err b)).card < k)
    (domain : ∀ a ∈ book, err a ⊆ g)
    (slack : k + r ≤ t) (room : t + r ≤ g.card) (cut : B < 2 ^ r) :
    (book.filter fun a => t ≤ (g \ err a).card).card ≤ B ↔
      ∃ f : Finset ι → ℤ, (∀ a ∈ g.powerset, 0 ≤ f a) ∧
        (g.powerset.filter fun a => 0 < f a).card ≤ B ∧
        ∀ u : Finset ι, u.card ≤ r → tally g u book err t r =
          (↑((g.card - (t + u.card)).choose (r - u.card)) : ℤ) *
            moment g.powerset f u := by
  let good := book.filter fun a => t ≤ (g \ err a).card
  have inj : Set.InjOn err ↑good := by
    intro a ha b hb e
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
    by_contra h
    have l := dist a h₁ b (mem_filter.mp hb).1 h
    rw [← e, union_idempotent] at l
    omega
  have sub : ∀ x ∈ good.image err, x ⊆ g := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact domain a (mem_filter.mp ha).1
  have valid : ∀ x ∈ good.image err, t ≤ (g \ x).card := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp ha).2
  have eq (u : Finset ι) : tally g u book err t r =
      ∑ x ∈ good.image err, contribution g x u t r := by
    rw [tally_eq g u book err k t r dist slack, sum_image inj]
  simp_rw [eq]
  simpa only [card_image_of_injOn inj] using
    budget_iff g (good.image err) t r B room cut sub valid

#print axioms local_unique
#print axioms tally_eq
#print axioms decoder_budget_iff

end Decoder

/-- A short subset of one error set distinguishes it from every member
of a bounded competing family. This also gives a product of site forms
separating one message from those competitors. -/
theorem private_test (x : Finset ι) (s : Finset (Finset ι)) (e d m B : ℕ)
    (size : x.card ≤ e) (few : s.card ≤ B)
    (sep : ∀ y ∈ s, y.card ≤ e ∧ e + d + 1 ≤ (x ∪ y).card)
    (cut : B * (e - (d + 1)) ^ m < e ^ m) :
    ∃ u : Finset ι, u ⊆ x ∧ u.card ≤ m ∧ ∀ y ∈ s, ¬ u ⊆ y := by
  classical
  rcases s.eq_empty_or_nonempty with hs | ⟨y, hy⟩
  · exact ⟨∅, empty_subset _, by simp, by simp [hs]⟩
  have dx : d + 1 ≤ x.card := by
    obtain ⟨a, b⟩ := sep y hy
    have := card_union_le x y
    omega
  have strict : B * (x.card - (d+1)) ^ m < x.card ^ m := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (e ^ m))
    calc
      B * (x.card - (d+1)) ^ m * e ^ m =
          B * ((x.card - (d+1))*e)^m := by rw [mul_pow]; ring
      _ ≤ B * ((e - (d+1))*x.card)^m := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        have de : d + 1 ≤ e := dx.trans size
        rw [Nat.sub_mul, Nat.sub_mul, mul_comm x.card e]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left (d+1) size) _
      _ = B * (e - (d+1)) ^ m * x.card ^ m := by rw [mul_pow]; ring
      _ < e ^ m * x.card ^ m :=
        Nat.mul_lt_mul_of_pos_right cut (pow_pos (by omega) m)
      _ = _ := mul_comm _ _
  let bad (y : Finset ι) := Fintype.piFinset fun _ : Fin m => x ∩ y
  have badCount : (s.biUnion bad).card ≤ s.card * (x.card - (d+1)) ^ m := by
    apply card_biUnion_le_card_mul
    intro z hz
    unfold bad
    rw [Fintype.card_piFinset_const]
    apply Nat.pow_le_pow_left
    have := card_union_add_card_inter x z
    obtain ⟨a, b⟩ := sep z hz
    omega
  have h : (s.biUnion bad).card < (Fintype.piFinset fun _ : Fin m => x).card := by
    rw [Fintype.card_piFinset_const]
    exact lt_of_le_of_lt (badCount.trans (Nat.mul_le_mul_right _ few)) strict
  obtain ⟨f, hf, free⟩ := exists_mem_notMem_of_card_lt_card h
  have mem := Fintype.mem_piFinset.mp hf
  refine ⟨univ.image f, ?_, card_image_le.trans (by simp), ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact mem i
  · intro z hz hsub
    exact free (mem_biUnion.mpr ⟨z, hz, Fintype.mem_piFinset.mpr fun i =>
      mem_inter.mpr ⟨mem i, hsub (mem_image_of_mem f (mem_univ i))⟩⟩)

/-- Integer cuts for the four rates in descending order. -/
theorem private_cuts :
    2^128 * (524287966 - (12582946 + 1)) ^ 3653 < (524287966 : ℕ) ^ 3653 ∧
    2^128 * (794820608 - (10485760 + 1)) ^ 6681 < (794820608 : ℕ) ^ 6681 ∧
    2^128 * (931135488 - (8388608 + 1)) ^ 9804 < (931135488 : ℕ) ^ 9804 ∧
    2^128 * (1002438656 - (4194304 + 1)) ^ 21161 < (1002438656 : ℕ) ^ 21161 := by
  decide +kernel

#print axioms private_test
#print axioms private_cuts

#print axioms budget_iff
#print axioms contribution_eq
#print axioms window_moment
#print axioms positive_lower
#print axioms unique_of_sparse

end ProximityGap.ListErrorMoments
