/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The shared-label bound for Reed–Solomon lists

Let `u i` and `v i` be vectors indexed by labels, with coordinatewise
disjoint supports on each label and intersecting supports across labels.
If the two families span spaces of dimensions at most `r + 1` and `s + 1`,
there are at most `(r + s).choose r` labels.

For a Reed–Solomon list take `u i = y - f i` and `v i` the locator of the
unmarked sites of the `i`-th message, both evaluated on the grid. This gives
inequality (1) of `docs/research/proximity-gap/shared-locator-rank.md` with
no hypothesis on the field, the grid or the number of agreements beyond the
dimension of the code. It is the `labels` input of `SecantBudget.Inputs`.

The bound is attained by unions of cosets (see the note). It gives no upper
bound on the two dimensions of an arbitrary list.
-/

set_option autoImplicit false

open Finset Polynomial Module

namespace ProximityGap.SharedLabelBound

variable {F : Type*} [Field F] {ι Ω : Type*}

/-- For one label, at most `d` coordinates separate it from every other label
inside a space of dimension at most `d + 1`. The coordinates are nonzero on the
second vector of the label, and each competitor is nonzero at one of them. -/
theorem exists_sites [Fintype Ω] (u v : ι → Ω → F) (i : ι) (x₀ : Ω) (hx₀ : v i x₀ ≠ 0)
    (hui : u i ≠ 0) (hdiag : ∀ x, u i x * v i x = 0)
    (hcross : ∀ j, j ≠ i → ∃ x, u j x * v i x ≠ 0) :
    ∀ (d : ℕ) (W : Submodule F (Ω → F)), finrank F W ≤ d + 1 → u i ∈ W →
      ∃ xs : Fin d → Ω, (∀ l, v i (xs l) ≠ 0) ∧
        ∀ j, j ≠ i → u j ∈ W → ∃ l, u j (xs l) ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro W hW hi
    refine ⟨Fin.elim0, fun l => l.elim0, fun j hj hjW => ?_⟩
    exfalso
    obtain ⟨x, hx⟩ := hcross j hj
    obtain ⟨g, hg⟩ := finrank_le_one_iff.mp (show finrank F W ≤ 1 by omega)
    obtain ⟨a, ha⟩ := hg ⟨u i, hi⟩
    obtain ⟨b, hb⟩ := hg ⟨u j, hjW⟩
    have ha' : a • (g : Ω → F) = u i := congrArg Subtype.val ha
    have hb' : b • (g : Ω → F) = u j := congrArg Subtype.val hb
    have hgx : u i x = a * (g : Ω → F) x := by rw [← ha']; rfl
    have hjx : u j x = b * (g : Ω → F) x := by rw [← hb']; rfl
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hui (by rw [← ha', zero_smul])
    have hzero : u i x * v i x = 0 := hdiag x
    apply hx
    have : u j x = b * a⁻¹ * u i x := by
      rw [hjx, hgx]; field_simp
    rw [this, mul_assoc, hzero, mul_zero]
  | succ d ih =>
    intro W hW hi
    by_cases hcomp : ∃ j, j ≠ i ∧ u j ∈ W
    · obtain ⟨j, hj, hjW⟩ := hcomp
      obtain ⟨x, hx⟩ := hcross j hj
      have hvx : v i x ≠ 0 := right_ne_zero_of_mul hx
      have hujx : u j x ≠ 0 := left_ne_zero_of_mul hx
      have huix : u i x = 0 := by
        rcases mul_eq_zero.mp (hdiag x) with h | h
        · exact h
        · exact absurd h hvx
      let K : Submodule F (Ω → F) := LinearMap.ker (LinearMap.proj x : (Ω → F) →ₗ[F] F)
      have hK : ∀ w : Ω → F, w ∈ K ↔ w x = 0 := fun w => by
        simp [K, LinearMap.mem_ker]
      have hlt : W ⊓ K < W := by
        refine lt_of_le_of_ne inf_le_left fun h => hujx ?_
        have hmem : u j ∈ W ⊓ K := by rw [h]; exact hjW
        exact (hK _).mp hmem.2
      have hrank : finrank F (W ⊓ K : Submodule F (Ω → F)) ≤ d + 1 := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      obtain ⟨xs, hv, hsel⟩ := ih (W ⊓ K) hrank ⟨hi, (hK _).mpr huix⟩
      refine ⟨Fin.cons x xs, ?_, ?_⟩
      · intro l
        refine Fin.cases ?_ (fun l' => ?_) l
        · simpa using hvx
        · simpa using hv l'
      · intro j' hj' hj'W
        by_cases h0 : u j' x = 0
        · obtain ⟨l, hl⟩ := hsel j' hj' ⟨hj'W, (hK _).mpr h0⟩
          exact ⟨l.succ, by simpa using hl⟩
        · exact ⟨0, by simpa using h0⟩
    · exact ⟨fun _ => x₀, fun _ => hx₀, fun j hj hjW => (hcomp ⟨j, hj, hjW⟩).elim⟩

/-- A matrix of products of `r` coordinates of vectors from a space of dimension
`d` has rank at most the number of monomials of degree `r` in `d` variables. -/
theorem rank_prod_le [Fintype ι] [Fintype Ω] [DecidableEq ι] (v : ι → Ω → F) (r : ℕ)
    (xs : ι → Fin r → Ω) :
    (Matrix.of fun i j : ι => ∏ l, v j (xs i l)).rank ≤
      (finrank F (Submodule.span F (Set.range v)) + r - 1).choose r := by
  classical
  let V := Submodule.span F (Set.range v)
  let d := finrank F V
  let b : Basis (Fin d) F V := Module.finBasis F V
  have hmem : ∀ j, v j ∈ V := fun j => Submodule.subset_span ⟨j, rfl⟩
  let c : ι → Fin d → F := fun j a => b.repr ⟨v j, hmem j⟩ a
  have hv : ∀ j x, v j x = ∑ a, c j a * (b a : Ω → F) x := by
    intro j x
    have h1 := b.sum_repr ⟨v j, hmem j⟩
    have h2 : ((∑ a, b.repr ⟨v j, hmem j⟩ a • b a : V) : Ω → F) = v j :=
      congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    have h3 := congrFun h2 x
    rw [Finset.sum_apply] at h3
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h3
    exact h3.symm
  let tau : (Fin r → Fin d) → Sym (Fin d) r := fun σ => ⟨Finset.univ.val.map σ, by simp⟩
  let A : Matrix ι (Sym (Fin d) r) F := fun i τ =>
    ∑ σ ∈ Finset.univ.filter (fun σ => tau σ = τ), ∏ l, (b (σ l) : Ω → F) (xs i l)
  let B : Matrix (Sym (Fin d) r) ι F := fun τ j => (τ.val.map (c j)).prod
  have hfac : (Matrix.of fun i j : ι => ∏ l, v j (xs i l)) = A * B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    show _ = ∑ τ, A i τ * B τ j
    simp only [A, B]
    calc ∏ l, v j (xs i l)
        = ∏ l, ∑ a, c j a * (b a : Ω → F) (xs i l) :=
          Finset.prod_congr rfl fun l _ => hv j (xs i l)
      _ = ∑ σ : Fin r → Fin d, ∏ l, (c j (σ l) * (b (σ l) : Ω → F) (xs i l)) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = ∑ σ : Fin r → Fin d,
            (∏ l, (b (σ l) : Ω → F) (xs i l)) * ((tau σ).val.map (c j)).prod := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib, mul_comm]
          congr 1
          simp [tau, Finset.prod]
          rfl
      _ = ∑ τ, (∑ σ ∈ Finset.univ.filter (fun σ => tau σ = τ),
            ∏ l, (b (σ l) : Ω → F) (xs i l)) * (τ.val.map (c j)).prod := by
          rw [← Finset.sum_fiberwise (s := Finset.univ) (g := tau)]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [(Finset.mem_filter.mp hσ).2]
  rw [hfac]
  calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Sym (Fin d) r) := Matrix.rank_le_card_width A
    _ = (d + r - 1).choose r := by rw [Sym.card_sym_eq_choose, Fintype.card_fin]

/-- **Shared-label bound.** Labels with coordinatewise disjoint supports on each
label and intersecting supports across labels, in spaces of dimensions at most
`r + 1` and `s + 1`, number at most `(r + s).choose r`. -/
theorem card_le_choose [Fintype ι] [Fintype Ω] (u v : ι → Ω → F) (r s : ℕ)
    (hdiag : ∀ i x, u i x * v i x = 0)
    (hcross : ∀ i j, j ≠ i → ∃ x, u j x * v i x ≠ 0)
    (hu : finrank F (Submodule.span F (Set.range u)) ≤ r + 1)
    (hv : finrank F (Submodule.span F (Set.range v)) ≤ s + 1) :
    Fintype.card ι ≤ (r + s).choose r := by
  classical
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hsmall | hbig
  · exact (Nat.lt_succ_iff.mp hsmall).trans (Nat.choose_pos (Nat.le_add_right r s))
  have other : ∀ i : ι, ∃ j, j ≠ i := fun i => by
    by_contra h
    push Not at h
    have : Fintype.card ι ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
    omega
  have hui : ∀ i, u i ≠ 0 := by
    intro i h0
    obtain ⟨j, hj⟩ := other i
    obtain ⟨x, hx⟩ := hcross j i hj.symm
    apply hx
    rw [h0]
    simp
  have hx0 : ∀ i, ∃ x, v i x ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := other i
    obtain ⟨x, hx⟩ := hcross i j hj
    exact ⟨x, right_ne_zero_of_mul hx⟩
  choose x0 hx0 using hx0
  have sel : ∀ i, ∃ xs : Fin r → Ω, (∀ l, v i (xs l) ≠ 0) ∧
      ∀ j, j ≠ i → ∃ l, u j (xs l) ≠ 0 := by
    intro i
    obtain ⟨xs, h1, h2⟩ := exists_sites u v i (x0 i) (hx0 i) (hui i) (hdiag i) (hcross i) r
      (Submodule.span F (Set.range u)) hu (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨xs, h1, fun j hj => h2 j hj (Submodule.subset_span ⟨j, rfl⟩)⟩
  choose xs hxs1 hxs2 using sel
  have hdiagM : (Matrix.of fun i j : ι => ∏ l, v j (xs i l)) =
      Matrix.diagonal (fun i => ∏ l, v i (xs i l)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.of_apply]
      obtain ⟨l, hl⟩ := hxs2 i j (Ne.symm hij)
      have hz : v j (xs i l) = 0 := by
        rcases mul_eq_zero.mp (hdiag j (xs i l)) with h | h
        · exact absurd h hl
        · exact h
      exact Finset.prod_eq_zero (Finset.mem_univ l) hz
  have hrank := rank_prod_le v r xs
  rw [hdiagM, Matrix.rank_diagonal] at hrank
  have hall : Fintype.card {i // (∏ l, v i (xs i l)) ≠ 0} = Fintype.card ι :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun i =>
      Finset.prod_ne_zero_iff.mpr fun l _ => hxs1 i l)
  rw [hall] at hrank
  exact hrank.trans (Nat.choose_le_choose r (by omega))

section ReedSolomon

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Evaluation of polynomials on the grid, as a linear map. -/
noncomputable def ev (dom : I ↪ F) : F[X] →ₗ[F] (I → F) :=
  LinearMap.pi fun x => Polynomial.leval (dom x)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem ev_apply (dom : I ↪ F) (g : F[X]) (x : I) : ev dom g x = g.eval (dom x) := rfl

/-- The locator of the sites outside `S`. -/
noncomputable def locator (dom : I ↪ F) (S : Finset I) : F[X] :=
  ∏ x ∈ Sᶜ, (X - C (dom x))

theorem locator_eval_eq_zero (dom : I ↪ F) (S : Finset I) {x : I} (hx : x ∉ S) :
    (locator dom S).eval (dom x) = 0 := by
  rw [locator, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_compl.mpr hx) (by simp)

theorem locator_eval_ne_zero (dom : I ↪ F) (S : Finset I) {x : I} (hx : x ∈ S) :
    (locator dom S).eval (dom x) ≠ 0 := by
  rw [locator, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun x' hx' => ?_
  have hne : x ≠ x' := fun h => (Finset.mem_compl.mp hx') (h ▸ hx)
  simpa [sub_eq_zero] using fun h => hne (dom.injective h)

omit [Fintype I] [DecidableEq I] in
/-- A family in an affine space of dimension at most `r`, evaluated and
translated, spans dimension at most `r + 1`. -/
theorem finrank_span_le (dom : I ↪ F) [Fintype ι] (g : ι → F[X]) (w : ι → I → F) (t : I → F)
    (c : F) (hw : ∀ i, w i = t + c • ev dom (g i)) (r : ℕ)
    (hr : finrank F (vectorSpan F (Set.range g)) ≤ r) :
    finrank F (Submodule.span F (Set.range w)) ≤ r + 1 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · have : Set.range w = ∅ := Set.range_eq_empty w
    rw [this, Submodule.span_empty, finrank_bot]
    omega
  let P : Submodule F (I → F) := Submodule.span F {w i0}
  let Q : Submodule F (I → F) := (vectorSpan F (Set.range g)).map (ev dom)
  have hle : Submodule.span F (Set.range w) ≤ P ⊔ Q := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hdiff : g j - g i0 ∈ vectorSpan F (Set.range g) := by
      have := vsub_mem_vectorSpan F (Set.mem_range_self (f := g) j)
        (Set.mem_range_self (f := g) i0)
      simpa [vsub_eq_sub] using this
    have hsplit : w j = w i0 + c • ev dom (g j - g i0) := by
      rw [hw j, hw i0, map_sub, smul_sub]
      abel
    rw [hsplit]
    exact Submodule.add_mem_sup (Submodule.subset_span rfl)
      (Submodule.smul_mem _ c (Submodule.mem_map_of_mem hdiff))
  calc finrank F (Submodule.span F (Set.range w))
      ≤ finrank F (P ⊔ Q : Submodule F (I → F)) := Submodule.finrank_mono hle
    _ ≤ finrank F P + finrank F Q := Submodule.finrank_add_le_finrank_add_finrank P Q
    _ ≤ 1 + r := by
        refine Nat.add_le_add ?_ ((Submodule.finrank_map_le _ _).trans hr)
        simpa using finrank_span_le_card ({w i0} : Set (I → F))
    _ = r + 1 := Nat.add_comm 1 r

/-- **The label inequality for Reed–Solomon lists.** On an injective grid over
any field, distinct messages of degree below `k`, each agreeing with one
received word on a marked set of at least `k` sites, number at most
`(r + s).choose r`. Here `r` and `s` bound the affine dimensions of the
messages and of the locators of the unmarked sites. -/
theorem list_card_le_choose [Fintype ι] (dom : I ↪ F) (y : I → F) (k r s : ℕ)
    (f : ι → F[X]) (S : ι → Finset I)
    (hinj : Function.Injective f) (hdeg : ∀ i, (f i).degree < k)
    (hS : ∀ i, k ≤ (S i).card)
    (hagree : ∀ i, ∀ x ∈ S i, (f i).eval (dom x) = y x)
    (hr : finrank F (vectorSpan F (Set.range f)) ≤ r)
    (hs : finrank F (vectorSpan F (Set.range fun i => locator dom (S i))) ≤ s) :
    Fintype.card ι ≤ (r + s).choose r := by
  classical
  let u : ι → I → F := fun i x => y x - (f i).eval (dom x)
  let v : ι → I → F := fun i x => (locator dom (S i)).eval (dom x)
  refine card_le_choose u v r s ?_ ?_ ?_ ?_
  · intro i x
    by_cases hx : x ∈ S i
    · simp [u, hagree i x hx]
    · simp [v, locator_eval_eq_zero dom (S i) hx]
  · intro i j hji
    by_contra hall
    push Not at hall
    apply hji
    apply hinj
    have hcard : k ≤ ((S i).map dom).card := by simpa using hS i
    refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq ((S i).map dom)
      (lt_of_lt_of_le (hdeg j) (by exact_mod_cast hcard))
      (lt_of_lt_of_le (hdeg i) (by exact_mod_cast hcard)) ?_
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    have h0 := hall x
    rcases mul_eq_zero.mp h0 with h | h
    · have : y x = (f j).eval (dom x) := sub_eq_zero.mp h
      rw [← this, hagree i x hx]
    · exact absurd h (locator_eval_ne_zero dom (S i) hx)
  · exact finrank_span_le dom f u y (-1) (fun i => by ext x; simp [u, sub_eq_add_neg]) r hr
  · exact finrank_span_le dom (fun i => locator dom (S i)) v 0 1
      (fun i => by ext x; simp [v]) s hs

/-- The budget `⌊p / 2^128⌋` of the BLS12-381 scalar prime. -/
def blsBudget : ℕ := 154095187621958656428822154526901524485

set_option maxRecDepth 4096 in
private theorem central_130 : (130).choose 65 ≤ blsBudget := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num : 65 ≤ 130)]
  decide +kernel

theorem choose_le_blsBudget {N r : ℕ} (hN : N ≤ 130) : N.choose r ≤ blsBudget :=
  (Nat.choose_le_choose r hN).trans ((Nat.choose_le_middle r 130).trans central_130)

/-- **Combined dimension at least 131.** A list above the BLS scalar budget,
with at least `k` marked agreements per message, has affine dimensions of
messages and unmarked-site locators summing to at least 131. This holds on
every injective grid over every field, for every `k` and every marking. -/
theorem bls_dimension [Fintype ι] (dom : I ↪ F) (y : I → F) (k r s : ℕ)
    (f : ι → F[X]) (S : ι → Finset I)
    (hinj : Function.Injective f) (hdeg : ∀ i, (f i).degree < k)
    (hS : ∀ i, k ≤ (S i).card)
    (hagree : ∀ i, ∀ x ∈ S i, (f i).eval (dom x) = y x)
    (hr : finrank F (vectorSpan F (Set.range f)) ≤ r)
    (hs : finrank F (vectorSpan F (Set.range fun i => locator dom (S i))) ≤ s)
    (hover : blsBudget < Fintype.card ι) : 131 ≤ r + s := by
  by_contra hlt
  have h1 := list_card_le_choose dom y k r s f S hinj hdeg hS hagree hr hs
  have h2 : (r + s).choose r ≤ blsBudget := choose_le_blsBudget (by omega)
  omega

end ReedSolomon

#print axioms card_le_choose
#print axioms list_card_le_choose
#print axioms bls_dimension

end ProximityGap.SharedLabelBound
