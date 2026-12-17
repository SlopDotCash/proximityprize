import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Short integer kernels and distinct omissions

Finite-box pigeonholing gives a nonzero bounded integer kernel vector. The
rational-rank version keeps actual rows, so coefficient bounds are preserved.
Primitive normalization makes the two-omission consequence valid over every
field, with no characteristic bound. All but one omission have rank strictly
greater than one quarter of the number of columns.
-/

namespace ArkLib.ProximityGap.PrizePigeonhole

open scoped BigOperators

/-- A box of integer inputs has its image in a symmetric box. -/
theorem box_sum_bound {J : Type*} [Fintype J] (v : J → ℤ) (R A : ℕ)
    (hv : ∀ j, |v j| ≤ R) (x : J → Fin (A + 1)) :
    |∑ j, v j * (x j : ℕ)| ≤ (Fintype.card J * R * A : ℕ) := by
  calc
    _ ≤ ∑ j, |v j * (x j : ℕ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : J, (R : ℤ) * A := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      apply mul_le_mul (hv j)
      · exact_mod_cast Nat.le_of_lt_succ (x j).isLt
      · exact Int.natCast_nonneg _
      · exact Int.natCast_nonneg _
    _ = _ := by simp; ring

/-- Pigeonhole lemma, with arbitrary finite sets of rows and columns.
No positivity, independence, or rank assumption is needed beyond the strict
box cardinality comparison. -/
theorem short_integer_kernel {I J : Type*} [Fintype I] [Fintype J]
    (v : I → J → ℤ) (R A : ℕ) (hv : ∀ i j, |v i j| ≤ R)
    (hbox : (2 * Fintype.card J * R * A + 1) ^ Fintype.card I <
      (A + 1) ^ Fintype.card J) :
    ∃ b : J → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ A) ∧
      ∀ i, ∑ j, v i j * b j = 0 := by
  classical
  let B := Fintype.card J * R * A
  let f (x : J → Fin (A + 1)) (i : I) : Fin (2 * B + 1) :=
    ⟨((∑ j, v i j * (x j : ℕ)) + (B : ℤ)).toNat, by
      have h := abs_le.mp (box_sum_bound (v i) R A (hv i) x)
      push_cast at h
      apply (Int.toNat_lt (by dsimp [B]; omega)).mpr
      push_cast
      dsimp [B] at *
      omega⟩
  have hc : Fintype.card (I → Fin (2 * B + 1)) <
      Fintype.card (J → Fin (A + 1)) := by
    simpa [B, Fintype.card_fun, Nat.mul_assoc] using hbox
  obtain ⟨x, y, hxy, hmap⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨fun j => (x j : ℤ) - (y j : ℤ), ?_, ?_, ?_⟩
  · intro h
    apply hxy
    funext j
    apply Fin.ext
    have he := congrFun h j
    dsimp at he
    omega
  · intro j
    have hx := (x j).isLt
    have hy := (y j).isLt
    apply abs_le.mpr
    constructor <;> dsimp <;> omega
  · intro i
    have he := congrArg (fun z => ((z i).val : ℤ)) hmap
    have hx := abs_le.mp (box_sum_bound (v i) R A (hv i) x)
    have hy := abs_le.mp (box_sum_bound (v i) R A (hv i) y)
    push_cast at hx hy
    dsimp [f] at he
    rw [Int.toNat_of_nonneg (by dsimp [B]; omega),
      Int.toNat_of_nonneg (by dsimp [B]; omega)] at he
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    linarith

/-- Pairing with a fixed vector, as a linear functional. -/
def dotRight {K J : Type*} [Field K] [Fintype J] (b : J → K) :
    (J → K) →ₗ[K] K where
  toFun v := ∑ j, v j * b j
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum, mul_assoc]

/-- A relation on generators annihilates their entire linear span. -/
theorem dot_zero_of_mem_span {K I J : Type*} [Field K] [Fintype J]
    (v : I → J → K) (b : J → K) (hb : ∀ i, ∑ j, v i j * b j = 0)
    {w : J → K} (hw : w ∈ Submodule.span K (Set.range v)) :
    ∑ j, w j * b j = 0 := by
  have hs : Submodule.span K (Set.range v) ≤ LinearMap.ker (dotRight b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hb i
  exact hs hw

/-- The exponent is the rational row rank, irrespective of the number of rows.
The proof selects original independent rows; it never clears denominators in
an arbitrary rational basis. -/
theorem short_integer_kernel_of_rank {I J : Type*} [Fintype I] [Fintype J]
    (v : I → J → ℤ) (R A : ℕ) (hv : ∀ i j, |v i j| ≤ R)
    (hbox : (2 * Fintype.card J * R * A + 1) ^
        Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i j => (v i j : ℚ)))) <
      (A + 1) ^ Fintype.card J) :
    ∃ b : J → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ A) ∧
      ∀ i, ∑ j, v i j * b j = 0 := by
  classical
  obtain ⟨T, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ
    (fun i j => (v i j : ℚ))
  let : Fintype T := Fintype.ofInjective a ha
  have hr : Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun i j => (v i j : ℚ)))) =
      Fintype.card T := by
    rw [← hspan, finrank_span_eq_card hli]
  obtain ⟨b, hb, hbound, hker⟩ := short_integer_kernel
    (fun t => v (a t)) R A (fun t => hv (a t)) (by simpa [hr] using hbox)
  refine ⟨b, hb, hbound, fun i => ?_⟩
  have he : ∑ j, (v i j : ℚ) * (b j : ℚ) = 0 := by
    apply dot_zero_of_mem_span (fun t j => (v (a t) j : ℚ))
      (fun j => (b j : ℚ)) (fun t => by exact_mod_cast hker t)
    change (fun j => (v i j : ℚ)) ∈ Submodule.span ℚ
      (Set.range ((fun i j => (v i j : ℚ)) ∘ a))
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  exact_mod_cast he

/-- Every bounded nonzero integer kernel vector can be made primitive,
without increasing its height or changing its kernel equations. -/
theorem primitive_integer_kernel {I J : Type*} [Fintype J]
    (v : I → J → ℤ) (A : ℕ) (b : J → ℤ) (hb : b ≠ 0)
    (hbound : ∀ j, |b j| ≤ A) (hker : ∀ i, ∑ j, v i j * b j = 0) :
    ∃ g : J → ℤ, (∀ j, |g j| ≤ A) ∧
      (∀ i, ∑ j, v i j * g j = 0) ∧ Finset.univ.gcd g = 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  let d := Finset.univ.gcd b
  have hd : d ≠ 0 := by
    intro hd
    exact hj ((Finset.gcd_eq_zero_iff.mp hd) j (Finset.mem_univ _))
  obtain ⟨g, hg, hprim⟩ := Finset.extract_gcd b
    (show (Finset.univ : Finset J).Nonempty from ⟨j, Finset.mem_univ _⟩)
  have hfactor : ∀ j, b j = d * g j := fun j => hg j (Finset.mem_univ _)
  refine ⟨g, ?_, ?_, hprim⟩
  · intro j
    have h := hbound j
    rw [hfactor j, abs_mul] at h
    have hdpos : 1 ≤ |d| := by have := abs_pos.mpr hd; omega
    have hgpos := abs_nonneg (g j)
    nlinarith
  · intro i
    have h : d * (∑ j, v i j * g j) = 0 := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ j, v i j * b j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hfactor j]
          ring
        _ = 0 := hker i
    exact (mul_eq_zero.mp h).resolve_left hd

/-- A primitive integer vector is nonzero after mapping to any field.
No lower bound on the characteristic is needed. -/
theorem primitive_reduction_nonzero {K J : Type*} [Field K] [Fintype J]
    (b : J → ℤ) (hb : Finset.univ.gcd b = 1) : ∃ j, (b j : K) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hdiv : (ringChar K : ℤ) ∣ Finset.univ.gcd b := by
    apply Finset.dvd_gcd
    intro j _
    exact (CharP.intCast_eq_zero_iff K (ringChar K) (b j)).mp (h j)
  rw [hb] at hdiv
  have hn : ringChar K ∣ 1 := Int.natCast_dvd_natCast.mp hdiv
  exact CharP.char_ne_one K (ringChar K) (Nat.dvd_one.mp hn)

/-- Integer relations remain valid on the reduced row span over every field,
including arbitrary extension fields in positive characteristic. -/
theorem reduced_span_annihilated {K I J : Type*} [Field K] [Fintype J]
    (v : I → J → ℤ) (b : J → ℤ) (hb : ∀ i, ∑ j, v i j * b j = 0)
    {w : J → K}
    (hw : w ∈ Submodule.span K (Set.range (fun i j => (v i j : K)))) :
    ∑ j, w j * (b j : K) = 0 := by
  apply dot_zero_of_mem_span (fun i j => (v i j : K)) (fun j => (b j : K)) _ hw
  intro i
  have h := congrArg (Int.castRingHom K) (hb i)
  simpa using h

/-- A half-rank matrix needs only height `2*s*R`, improving the conservative
height `4*s*R` in the motivating argument. The zero-rank case is included. -/
theorem half_rank_box {s r R A : ℕ} (hs : 0 < s) (hA : 0 < A)
    (hheight : 2 * s * R ≤ A) (hr : 2 * r ≤ s) :
    (2 * s * R * A + 1) ^ r < (A + 1) ^ s := by
  by_cases hzero : r = 0
  · subst r
    simpa using (pow_lt_pow_right₀ (by omega : 1 < A + 1) hs)
  have hbase : 2 * s * R * A + 1 < (A + 1) ^ 2 := by
    have h := Nat.mul_le_mul_right A hheight
    nlinarith
  calc
    _ < ((A + 1) ^ 2) ^ r := Nat.pow_lt_pow_left hbase hzero
    _ = (A + 1) ^ (2 * r) := (pow_mul _ _ _).symm
    _ ≤ (A + 1) ^ s := pow_le_pow_right₀ (by omega) hr

/-- The greedy exclusion rule, stated over any field and an ordered finite
set of sites. Coefficients are integers supported strictly before the site. -/
def GreedySeparated {K : Type*} [Field K] {s : ℕ}
    (A : ℕ) (τ lam : Fin s → K) : Prop :=
  ∀ (j : Fin s) (b : Fin s → ℤ), (∀ i, |b i| ≤ A) →
    (∀ i, j ≤ i → b i = 0) →
    (∑ i, (b i : K) * lam i) ≠ 0 →
    (∑ i, (b i : K) * (τ i * lam i)) ≠ τ j * (∑ i, (b i : K) * lam i)

/-- The last coefficient nonzero in the field contradicts the greedy rule.
Integer coefficients after it can be discarded even if they vanish only after
reduction. -/
theorem greedy_no_reduced_short_relation {K : Type*} [Field K] {s A : ℕ}
    (τ lam : Fin s → K) (hlam : ∀ j, lam j ≠ 0)
    (hgreedy : GreedySeparated A τ lam)
    (b : Fin s → ℤ) (hb : ∃ j, (b j : K) ≠ 0) (hbound : ∀ j, |b j| ≤ A)
    (hX : ∑ i, (b i : K) * lam i = 0)
    (hY : ∑ i, (b i : K) * (τ i * lam i) = 0) : False := by
  classical
  let T := Finset.univ.filter (fun i => (b i : K) ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := hb
    exact ⟨i, by simp [T, hi]⟩
  let j := T.max' hT
  have hj : (b j : K) ≠ 0 := (Finset.mem_filter.mp (T.max'_mem hT)).2
  have hlast (i : Fin s) (hi : j < i) : (b i : K) = 0 := by
    by_contra hne
    have hm : i ≤ j := T.le_max' i (by simp [T, hne])
    exact (not_lt_of_ge hm) hi
  let c (i : Fin s) : ℤ := if i < j then b i else 0
  have hc : ∀ i, |c i| ≤ A := by
    intro i
    by_cases he : i < j <;> simp [c, he, hbound i]
  have hsupport : ∀ i, j ≤ i → c i = 0 := by
    intro i hi
    simp [c, not_lt.mpr hi]
  have hsplit (w : Fin s → K) :
      (∑ i, (b i : K) * w i) = (∑ i, (c i : K) * w i) + (b j : K) * w j := by
    calc
      _ = ∑ i, ((c i : K) * w i + if i = j then (b j : K) * w j else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases lt_trichotomy i j with hi | hi | hi
        · simp [c, hi, ne_of_lt hi]
        · simp [c, hi]
        · simp [c, not_lt.mpr (le_of_lt hi), ne_of_gt hi, hlast i hi]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hnonzero : (b j : K) * lam j ≠ 0 := mul_ne_zero hj (hlam j)
  have hx := hsplit lam
  have hy := hsplit (fun i => τ i * lam i)
  have hcX : (∑ i, (c i : K) * lam i) ≠ 0 := by
    intro h
    apply hnonzero
    rw [hX, h, zero_add] at hx
    exact hx.symm
  apply hgreedy j c hc hsupport hcX
  have hx' : (∑ i, (c i : K) * lam i) = -((b j : K) * lam j) := by
    rw [hX] at hx
    exact eq_neg_of_add_eq_zero_left hx.symm
  have hy' : (∑ i, (c i : K) * (τ i * lam i)) = -((b j : K) * (τ j * lam j)) := by
    rw [hY] at hy
    exact eq_neg_of_add_eq_zero_left hy.symm
  rw [hx', hy']
  ring

/-- A convenient version when all short nonzero integers survive reduction. -/
theorem greedy_no_short_relation {K : Type*} [Field K] {s A : ℕ}
    (τ lam : Fin s → K) (hlam : ∀ j, lam j ≠ 0)
    (hcast : ∀ z : ℤ, |z| ≤ A → (z : K) = 0 → z = 0)
    (hgreedy : GreedySeparated A τ lam)
    (b : Fin s → ℤ) (hb : b ≠ 0) (hbound : ∀ j, |b j| ≤ A)
    (hX : ∑ i, (b i : K) * lam i = 0)
    (hY : ∑ i, (b i : K) * (τ i * lam i) = 0) : False := by
  apply greedy_no_reduced_short_relation τ lam hlam hgreedy b _ hbound hX hY
  by_contra h
  push Not at h
  exact hb (funext (fun j => hcast (b j) (hbound j) (h j)))

/-- For characteristic `p > A`, no nonzero integer of height at most `A`
vanishes. This holds in every extension of the prime field. -/
theorem small_int_cast_ne_zero {K : Type*} [Field K] (p A : ℕ) [CharP K p]
    (hAp : A < p) (z : ℤ) (hz : |z| ≤ A) (hzero : (z : K) = 0) : z = 0 := by
  apply Int.eq_zero_of_abs_lt_dvd ((CharP.intCast_eq_zero_iff K p z).mp hzero)
  exact lt_of_le_of_lt hz (by exact_mod_cast hAp)

/-- The dimension of the rational span of the integer rows. -/
noncomputable def rationalRowRank {I J : Type*} [Fintype J] (v : I → J → ℤ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i j => (v i j : ℚ))))

/-- Stacking two matrices costs at most the sum of their rational ranks. -/
theorem rationalRowRank_stack_le {I₁ I₂ J : Type*} [Fintype J]
    (v : I₁ → J → ℤ) (w : I₂ → J → ℤ) :
    rationalRowRank (Sum.elim v w) ≤ rationalRowRank v + rationalRowRank w := by
  have hrange : Set.range (fun i j => (Sum.elim v w i j : ℚ)) =
      Set.range (fun i j => (v i j : ℚ)) ∪ Set.range (fun i j => (w i j : ℚ)) := by
    ext z
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  unfold rationalRowRank
  rw [hrange, Submodule.span_union]
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℚ (Set.range (fun i j => (v i j : ℚ))))
    (Submodule.span ℚ (Set.range (fun i j => (w i j : ℚ))))
  omega

/-- Pairings against two distinct omission rows force pairings against both
`lam` and `τ*lam` to vanish. No common row basis is needed. -/
theorem two_omission_pairings {K J : Type*} [Field K] [Fintype J]
    (τ lam b : J → K) (c x y : K) (hc : c ≠ 0) (hxy : x ≠ y)
    (hx : ∑ i, (-lam i * (c * τ i - x)) * b i = 0)
    (hy : ∑ i, (-lam i * (c * τ i - y)) * b i = 0) :
    (∑ i, b i * lam i) = 0 ∧ (∑ i, b i * (τ i * lam i)) = 0 := by
  let X := ∑ i, b i * lam i
  let Y := ∑ i, b i * (τ i * lam i)
  have he (t : K) : (∑ i, (-lam i * (c * τ i - t)) * b i) = t * X - c * Y := by
    dsimp [X, Y]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hx hy
  have hmul : (x - y) * X = 0 := by linear_combination hx - hy
  have hX : X = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
  have hY : Y = 0 := by
    rw [hX, mul_zero, zero_sub, neg_eq_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left hc
  exact ⟨hX, hY⟩

/-- Two distinct omission rows cannot belong to bounded integer row spaces
whose combined rational rank is at most half the number of columns.

All hypotheses are local: an arbitrary field, the greedy tuple condition,
nonzero weights and scale, and two independent integer matrices. -/
theorem two_omissions_rank_obstruction {K I₁ I₂ : Type*} [Field K]
    [Fintype I₁] [Fintype I₂] {s R A : ℕ}
    (v : I₁ → Fin s → ℤ) (w : I₂ → Fin s → ℤ)
    (hv : ∀ i j, |v i j| ≤ R) (hw : ∀ i j, |w i j| ≤ R)
    (hs : 0 < s) (hA : 0 < A) (hheight : 2 * s * R ≤ A)
    (τ lam : Fin s → K) (hlam : ∀ j, lam j ≠ 0)
    (hgreedy : GreedySeparated A τ lam)
    (c x y : K) (hc : c ≠ 0) (hxy : x ≠ y)
    (hx : (fun j => -lam j * (c * τ j - x)) ∈
      Submodule.span K (Set.range (fun i j => (v i j : K))))
    (hy : (fun j => -lam j * (c * τ j - y)) ∈
      Submodule.span K (Set.range (fun i j => (w i j : K)))) :
    s < 2 * (rationalRowRank v + rationalRowRank w) := by
  by_contra h
  have hr : 2 * rationalRowRank (Sum.elim v w) ≤ s := by
    have ht := rationalRowRank_stack_le v w
    omega
  have hbnd : ∀ i j, |Sum.elim v w i j| ≤ R := by
    intro i j
    cases i with
    | inl i => exact hv i j
    | inr i => exact hw i j
  obtain ⟨b, hb, hbound, hker⟩ := short_integer_kernel_of_rank (Sum.elim v w) R A hbnd
    (by simpa [rationalRowRank] using half_rank_box hs hA hheight hr)
  obtain ⟨g, hg, hgker, hgprim⟩ := primitive_integer_kernel
    (Sum.elim v w) A b hb hbound hker
  have hX := reduced_span_annihilated (K := K) v g (fun i => hgker (Sum.inl i)) hx
  have hY := reduced_span_annihilated (K := K) w g (fun i => hgker (Sum.inr i)) hy
  obtain ⟨hzeroX, hzeroY⟩ := two_omission_pairings τ lam (fun j => (g j : K)) c x y hc hxy hX hY
  exact greedy_no_reduced_short_relation τ lam hlam hgreedy g
    (primitive_reduction_nonzero (K := K) g hgprim) hg hzeroX hzeroY

/-- A pairwise half-rank obstruction leaves at most one rank at most `s/4`.
The conclusion uses integers, avoiding division and rounding conventions. -/
theorem at_most_one_low_rank {O : Type*} [Fintype O] (r : O → ℕ) (s : ℕ)
    (hpair : ∀ i j, i ≠ j → s < 2 * (r i + r j)) :
    (Finset.univ.filter (fun i => 4 * r i ≤ s)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have h := hpair i j hne
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  omega

/-- For a family of omissions with distinct marked sites, all but at most one
have rank strictly above `s/4`. Row index sets may vary with the omission.
In particular, `k+2` marked sites supply at least `k+1` counted omissions. -/
theorem many_omissions_high_rank {K O : Type*} [Field K] [Fintype O]
    (I : O → Type*) [∀ o, Fintype (I o)] {s R A : ℕ}
    (v : ∀ o, I o → Fin s → ℤ) (hv : ∀ o i j, |v o i j| ≤ R)
    (hs : 0 < s) (hA : 0 < A) (hheight : 2 * s * R ≤ A)
    (τ lam : Fin s → K) (hlam : ∀ j, lam j ≠ 0)
    (hgreedy : GreedySeparated A τ lam)
    (c : K) (hc : c ≠ 0) (x : O → K) (hx : Function.Injective x)
    (hrow : ∀ o, (fun j => -lam j * (c * τ j - x o)) ∈
      Submodule.span K (Set.range (fun i j => (v o i j : K)))) :
    Fintype.card O ≤
      (Finset.univ.filter (fun o => s < 4 * rationalRowRank (v o))).card + 1 := by
  classical
  have hpair : ∀ i j, i ≠ j → s < 2 * (rationalRowRank (v i) + rationalRowRank (v j)) := by
    intro i j hij
    exact two_omissions_rank_obstruction (v i) (v j) (hv i) (hv j)
      hs hA hheight τ lam hlam hgreedy c (x i) (x j) hc
      (fun h => hij (hx h)) (hrow i) (hrow j)
  have hlow := at_most_one_low_rank (fun o => rationalRowRank (v o)) s hpair
  have htotal := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset O)) (fun o => 4 * rationalRowRank (v o) ≤ s)
  simp only [not_le, Finset.card_univ] at htotal
  omega

#print axioms many_omissions_high_rank
#print axioms two_omissions_rank_obstruction
#print axioms short_integer_kernel_of_rank
#print axioms short_integer_kernel
#print axioms primitive_integer_kernel
#print axioms primitive_reduction_nonzero
#print axioms greedy_no_reduced_short_relation
#print axioms half_rank_box
#print axioms rationalRowRank_stack_le
#print axioms two_omission_pairings

end ArkLib.ProximityGap.PrizePigeonhole
