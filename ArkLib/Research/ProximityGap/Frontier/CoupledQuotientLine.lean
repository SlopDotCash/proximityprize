/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.FibreSpecialization

/-!
# Quotient-line Bézout gcd removal and `i + d ≤ t ≤ i + d + s` bounds

Stacked on `FibreSpecialization.lean` (PR N, `#5236`). Formalizes the
"Polynomial families on the finer quotient" section of
`docs/research/proximity-gap/coupled-half-fibres.md` (lines `134–162`) unconditionally
over an arbitrary field `F`:

1. **Polynomial gcd removal and Bézout (`exists_bezout_sum_eq_gcd`,
   `exists_primitive_poly_family`):** for any finite family `P : Fin i → F[X]` not all
   zero, removing a greatest common divisor `G` leaves a primitive family `Q`
   (`∀ H, (∀ k, H ∣ Q k) → IsUnit H`) with a Bézout identity `∑ A_k Q_k = 1`, so any
   rational multiplier `num / den` sending every `P_k` into `F[X]` (`den ∣ num * P_k`)
   satisfies `den ∣ num * G` (hence is polynomial after multiplying by `G`), and
   `F`-linear independence is preserved. `natDegree_multiplier_le` gives
   `G.natDegree + 1 ≤ (129 - t) * g` from `(G * Q.comp (X ^ g)).natDegree < 128 * g`.
2. **Unequal-row-limit specialization inequality (`unequal_row_specialization`):**
   generalizes the Lagrange + strictly-proper Euclidean-division proof of
   `FibreSpecialization.specialization_inequality` to arbitrary row degree limits
   `lim : Fin R → ℕ`: for `U ≤ (Fin R → F[X])` with full rational rank `R` and row
   limits `lim`, `R ≤ finrank F U` and
   `finrank F U + ∑ a, (R - finrank F (evalSubspace U z a)) ≤ ∑ r, lim r`.
3. **Exceptional-line degree bounds (`coupled_line_t_lower`, `coupled_line_t_upper`,
   `coupled_line_t_bounds`, `coupled_line_active_mass`):** when `char F ≠ 2`,
   `ratRank 𝒫 2 = 2`, `finrank F 𝒫 = i`, every `p ∈ 𝒫` has `p = 0 ∨ p.natDegree < t`,
   and `d` nonzero points `u_j` with distinct squares satisfy `p(u_j) = λ_j p(-u_j)`
   for all `p ∈ 𝒫`, decomposing into even and odd rows over `F[Y^2]` proves
   `i + d ≤ t`. Together with `deg H + 1 ≤ (129 - t) * g` and `(q + z - d) * g`
   distinct roots of `H ≠ 0` (`s = 128 - i - q - z`), this yields
   `i + d ≤ t ≤ i + d + s`, `t ≤ 128`, and active mass `≥ (127 + t) * g` on any
   `256 * g`-element domain.

Note: Closes the pure-algebra `m = 2` exceptional-line section of
`coupled-half-fibres.md`. Connecting the BLS exchange triple check (`≤ 8` / `≤ 252`)
and `RankReview.listAnswer` remains open.
-/

set_option autoImplicit false

namespace ProximityGap.CoupledQuotientLine

open Polynomial Finset
open ProximityGap.FibreDifferenceRank ProximityGap.FibreSpecialization
open scoped BigOperators Matrix

section BezoutGcd

variable {F : Type*} [Field F]

/-- Bézout identity in `F[X]` for any finite family without requiring `DecidableEq F`:
produces a common divisor `G` of `P` on `s` that is divisible by every common divisor
and expressed as an `F[X]`-linear combination `∑ k ∈ s, A k * P k = G`. -/
theorem exists_bezout_sum_eq_gcd {ι : Type*} (s : Finset ι)
    (P : ι → F[X]) :
    ∃ (G : F[X]) (A : ι → F[X]),
      (∀ k ∈ s, G ∣ P k) ∧
      (∀ H : F[X], (∀ k ∈ s, H ∣ P k) → H ∣ G) ∧
      ∑ k ∈ s, A k * P k = G := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ => dvd_zero _, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨g2, B, hg2_dvd, hg2_univ, hB⟩ := ih
    set g1 := P a
    set g := EuclideanDomain.gcd g1 g2
    have hbez : g = g1 * EuclideanDomain.gcdA g1 g2 + g2 * EuclideanDomain.gcdB g1 g2 :=
      EuclideanDomain.gcd_eq_gcd_ab g1 g2
    refine ⟨g, fun k => if k = a then EuclideanDomain.gcdA g1 g2
      else EuclideanDomain.gcdB g1 g2 * B k, ?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkt
      · exact EuclideanDomain.gcd_dvd_left g1 g2
      · exact (EuclideanDomain.gcd_dvd_right g1 g2).trans (hg2_dvd k hkt)
    · intro H hH
      exact EuclideanDomain.dvd_gcd (hH a (Finset.mem_insert_self a t))
        (hg2_univ H fun b hb => hH b (Finset.mem_insert_of_mem hb))
    · rw [Finset.sum_insert ha]; dsimp only; rw [ite_eq_left rfl]
      have hrest : ∑ k ∈ t,
          (if k = a then EuclideanDomain.gcdA g1 g2
            else EuclideanDomain.gcdB g1 g2 * B k) * P k =
          EuclideanDomain.gcdB g1 g2 * g2 := by
        calc ∑ k ∈ t,
              (if k = a then EuclideanDomain.gcdA g1 g2
                else EuclideanDomain.gcdB g1 g2 * B k) * P k
            = ∑ k ∈ t, EuclideanDomain.gcdB g1 g2 * (B k * P k) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hne : k ≠ a := fun h => ha (h ▸ hk)
              simp [hne, mul_assoc]
          _ = EuclideanDomain.gcdB g1 g2 * ∑ k ∈ t, B k * P k :=
              (Finset.mul_sum _ _ _).symm
          _ = EuclideanDomain.gcdB g1 g2 * g2 := by rw [hB]
      rw [hrest, hbez]; ring

/-- Removing a polynomial gcd `G` from a nonzero finite family `P : Fin i → F[X]`
produces a primitive family `Q` with a Bézout identity `∑ A k * Q k = 1`, ensuring any
rational multiplier mapping all `P k` into `F[X]` maps `G` into `F[X]`, while preserving
`F`-linear independence. -/
theorem exists_primitive_poly_family {i : ℕ} (P : Fin i → F[X])
    (hP : ∃ k, P k ≠ 0) :
    ∃ (G : F[X]) (Q : Fin i → F[X]),
      G ≠ 0 ∧
      (∀ k, P k = G * Q k) ∧
      (∀ H : F[X], (∀ k, H ∣ Q k) → IsUnit H) ∧
      (∃ A : Fin i → F[X], ∑ k, A k * Q k = 1) ∧
      (∀ (num den : F[X]), (∀ k, den ∣ num * P k) → den ∣ num * G) ∧
      (LinearIndependent F P → LinearIndependent F Q) := by
  classical
  obtain ⟨G, A, hG_dvd, _, hA⟩ := exists_bezout_sum_eq_gcd (Finset.univ : Finset (Fin i)) P
  have hG_ne : G ≠ 0 := by
    obtain ⟨k, hk⟩ := hP
    intro h0
    have hd : G ∣ P k := hG_dvd k (Finset.mem_univ k)
    rw [h0, zero_dvd_iff] at hd
    exact hk hd
  let Q : Fin i → F[X] := fun k => P k / G
  have hPQ : ∀ k, P k = G * Q k := fun k =>
    (EuclideanDomain.mul_div_cancel' hG_ne (hG_dvd k (Finset.mem_univ k))).symm
  have hAQ : ∑ k, A k * Q k = 1 := by
    apply mul_left_cancel₀ hG_ne
    calc G * ∑ k, A k * Q k
        = ∑ k, A k * (G * Q k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, A k * P k := Finset.sum_congr rfl fun k _ => by rw [← hPQ k]
      _ = G := hA
      _ = G * 1 := (mul_one G).symm
  have hunit : ∀ H : F[X], (∀ k, H ∣ Q k) → IsUnit H := fun H hH =>
    isUnit_of_dvd_one (by rw [← hAQ]; exact Finset.dvd_sum fun k _ =>
      dvd_mul_of_dvd_right (hH k) _)
  have hmult : ∀ (num den : F[X]), (∀ k, den ∣ num * P k) → den ∣ num * G := by
    intro num den hd
    have heq : num * G = ∑ k, A k * (num * P k) := by
      calc num * G = num * ∑ k, A k * P k := by rw [hA]
        _ = ∑ k, A k * (num * P k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hd k) _
  have hli : LinearIndependent F P → LinearIndependent F Q := by
    intro hliP
    rw [Fintype.linearIndependent_iff] at hliP ⊢
    intro c hc
    apply hliP c
    calc ∑ k, c k • P k
        = ∑ k, G * (c k • Q k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hPQ k, Algebra.smul_def, Algebra.smul_def]; ring
      _ = G * ∑ k, c k • Q k := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hc, mul_zero]
  exact ⟨G, Q, hG_ne, hPQ, hunit, ⟨A, hAQ⟩, hmult, hli⟩

/-- Degree bound after clearing `G`: if `G ≠ 0`, `Q ≠ 0` has `deg = t - 1` (`1 ≤ t`),
and `G * Q.comp (X ^ g)` has degree `< 128 * g`, then `G.natDegree + 1 ≤ (129 - t) * g`
and `t ≤ 128`. -/
lemma natDegree_multiplier_le {g t : ℕ} (hg : 0 < g) {G Q : F[X]}
    (hG : G ≠ 0) (hQ : Q ≠ 0) (hQdeg : Q.natDegree = t - 1) (ht : 1 ≤ t)
    (hprod : (G * Q.comp (X ^ g)).natDegree < 128 * g) :
    G.natDegree + 1 ≤ (129 - t) * g ∧ t ≤ 128 := by
  have hcomp_deg : (Q.comp (X ^ g)).natDegree = (t - 1) * g := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hQdeg]
  have hcomp_ne : Q.comp (X ^ g) ≠ 0 := by
    intro h0
    have hlc := Polynomial.leadingCoeff_comp (p := Q) (q := X ^ g)
      (by rw [Polynomial.natDegree_X_pow]; exact hg.ne')
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    have hq_lc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hx_lc : (X ^ g : F[X]).leadingCoeff = 1 :=
      Polynomial.monic_X_pow g |>.leadingCoeff
    rw [hx_lc, one_pow, mul_one] at hlc
    exact hq_lc hlc.symm
  rw [Polynomial.natDegree_mul hG hcomp_ne, hcomp_deg] at hprod
  have ht128 : t ≤ 128 := by
    have : (t - 1) * g < 128 * g := by omega
    have : t - 1 < 128 := Nat.lt_of_mul_lt_mul_right this
    omega
  have hmul : (129 - t) * g + (t - 1) * g = 128 * g := by
    have : (129 - t) + (t - 1) = 128 := by omega
    rw [← Nat.add_mul, this]
  exact ⟨by linarith, ht128⟩

end BezoutGcd

section UnequalRowSpecialization

variable {F : Type*} [Field F]

/-- Linearly independent rows of a square matrix over a field yield a unit determinant. -/
private lemma isUnit_det_of_li_rows_local {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hli : LinearIndependent K M) :
    IsUnit M.det := by
  have hinj : Function.Injective (Matrix.mulVecLin Mᵀ) := by
    intro x y hxy
    have hsub : Mᵀ.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have hdep : ∑ i : Fin n, (x - y) i • M i = 0 := by
      ext k
      have hk := congr_fun hsub k
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hli (x - y) hdep))
  have hsurj : Function.Surjective (Matrix.mulVecLin Mᵀ) :=
    LinearMap.injective_iff_surjective.mp hinj
  let eM : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) ⟨hinj, hsurj⟩
  let N : Matrix (Fin n) (Fin n) K := fun i j => eM.symm (Pi.single j 1) i
  have hmul : Mᵀ * N = 1 := by
    ext i j
    have h := congr_fun (eM.apply_symm_apply (Pi.single j 1)) i
    change ∑ k : Fin n, Mᵀ i k * eM.symm (Pi.single j 1) k =
      (Pi.single j (1 : K) : Fin n → K) i at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    convert h using 1
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdet1 : Mᵀ.det * N.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
  rw [Matrix.det_transpose] at hdet1
  exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet1⟩

/-- Evaluation of a vector-polynomial subspace `U ≤ (Fin R → F[X])` at `z : F`. -/
noncomputable def vecEvalAt {R : ℕ} (U : Submodule F (Fin R → F[X])) (z : F) :
    U →ₗ[F] (Fin R → F) where
  toFun u r := (u.1 r).eval z
  map_add' u v := by ext r; simp
  map_smul' c u := by ext r; simp

/-- Rational-function span of `U ≤ (Fin R → F[X])` inside `Fin R → RatFunc F`. -/
noncomputable def vecRatSpan {R : ℕ} (U : Submodule F (Fin R → F[X])) :
    Submodule (RatFunc F) (Fin R → RatFunc F) :=
  Submodule.span (RatFunc F)
    ((fun (f : Fin R → F[X]) r => algebraMap F[X] (RatFunc F) (f r)) '' (U : Set (Fin R → F[X])))

/-- Unequal-row-limit specialization inequality over an arbitrary field `F`:
for `U ≤ (Fin R → F[X])` with row degree limits `lim : Fin R → ℕ`, full rational rank
`R`, and `d` distinct evaluation points `z : Fin d → F`:
`R ≤ finrank F U` and `finrank F U + ∑ a, (R - finrank F (range (vecEvalAt U (z a)))) ≤ ∑ lim`. -/
theorem unequal_row_specialization {R d : ℕ} (lim : Fin R → ℕ)
    (U : Submodule F (Fin R → F[X])) [FiniteDimensional F U]
    (hdeg : ∀ f ∈ U, ∀ r : Fin R, f r = 0 ∨ (f r).natDegree < lim r)
    (hfull : Module.finrank (RatFunc F) (vecRatSpan U) = R)
    (z : Fin d → F) (hz_inj : Function.Injective z) :
    R ≤ Module.finrank F U ∧
    Module.finrank F U +
      ∑ a : Fin d, (R - Module.finrank F (LinearMap.range (vecEvalAt U (z a)))) ≤
      ∑ r : Fin R, lim r := by
  classical
  let toRat : (Fin R → F[X]) → (Fin R → RatFunc F) :=
    fun f r => algebraMap F[X] (RatFunc F) (f r)
  have htoRat_add : ∀ f g, toRat (f + g) = toRat f + toRat g := fun f g => by
    ext r; simp [toRat, map_add]
  have htoRat_smul : ∀ (c : F) f,
      toRat (c • f) = algebraMap F (RatFunc F) c • toRat f := fun c f => by
    ext r
    change algebraMap F[X] (RatFunc F) (c • f r) =
      algebraMap F (RatFunc F) c * algebraMap F[X] (RatFunc F) (f r)
    rw [Polynomial.smul_eq_C_mul, map_mul]; congr 1
  -- Show R ≤ finrank F U.
  have hR_le : R ≤ Module.finrank F U := by
    let b := Module.finBasis F U
    let s : Set (Fin R → RatFunc F) := Set.range (fun k => toRat (b k).1)
    have hsp : vecRatSpan U ≤ Submodule.span (RatFunc F) s := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f, hf, rfl⟩
      have hval : f = ∑ k, b.repr ⟨f, hf⟩ k • (b k).1 := by
        have h1 := congr_arg Subtype.val ((b.sum_repr ⟨f, hf⟩).symm)
        rw [Submodule.coe_sum] at h1; exact h1
      rw [hval]
      have hsum : toRat (∑ k, b.repr ⟨f, hf⟩ k • (b k).1) =
          ∑ k, algebraMap F (RatFunc F) (b.repr ⟨f, hf⟩ k) • toRat (b k).1 := by
        induction (Finset.univ : Finset (Fin (Module.finrank F U))) using Finset.induction_on with
        | empty => ext r; simp [toRat]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, htoRat_add, htoRat_smul, ih]
      change toRat (∑ k, b.repr ⟨f, hf⟩ k • (b k).1) ∈ Submodule.span (RatFunc F) s
      rw [hsum]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    calc R = Module.finrank (RatFunc F) (vecRatSpan U) := hfull.symm
      _ ≤ Module.finrank (RatFunc F) (Submodule.span (RatFunc F) s) := Submodule.finrank_mono hsp
      _ ≤ (Finset.univ.image (fun k => toRat (b k).1)).card := by
          have : (↑(Finset.univ.image (fun k => toRat (b k).1)) : Set _) = s := by
            ext x; simp [s]
          rw [← this]; exact finrank_span_finset_le_card _
      _ ≤ (Finset.univ : Finset (Fin (Module.finrank F U))).card := Finset.card_image_le
      _ = Module.finrank F U := Finset.card_fin _
  refine ⟨hR_le, ?_⟩
  -- Pick R elements of U forming a RatFunc F-basis of Fin R → RatFunc F.
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ :=
    exists_linearIndependent (RatFunc F) (toRat '' (U : Set (Fin R → F[X])))
  have : Finite s := hli_s.finite
  let : Fintype s := Fintype.ofFinite s
  have hs_card : Fintype.card s = R := by
    have h1 := finrank_span_eq_card hli_s
    rw [Subtype.range_coe, hspan_s] at h1
    exact h1.symm.trans hfull
  let es : Fin R ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  have hpick : ∀ k : Fin R, ∃ u : U, toRat u.1 = (es k).1 := fun k => by
    obtain ⟨f, hf, heq⟩ := hs_sub (es k).2
    exact ⟨⟨f, hf⟩, heq⟩
  choose u hu using hpick
  let B : Matrix (Fin R) (Fin R) F[X] := fun r k => (u k).1 r
  let B_K : Matrix (Fin R) (Fin R) (RatFunc F) := B.map (algebraMap F[X] (RatFunc F))
  have hli_cols : LinearIndependent (RatFunc F) B_Kᵀ := by
    have h1 := hli_s.comp es es.injective
    have heq : B_Kᵀ = (Subtype.val ∘ es) := by
      ext k r; exact congr_fun (hu k) r
    rw [heq]; exact h1
  have hBK_unit : IsUnit B_K.det := by
    have := isUnit_det_of_li_rows_local B_Kᵀ hli_cols
    rwa [Matrix.det_transpose] at this
  -- Target space: Π r, polyLT F (lim r).
  let Target := ∀ r : Fin R, polyLT F (lim r)
  let π : U →ₗ[F] Target :=
    { toFun := fun f r => ⟨f.1 r, hdeg f.1 f.2 r⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_inj : Function.Injective π := by
    intro f g hfg
    apply Subtype.ext; funext r
    exact congr_arg Subtype.val (congr_fun hfg r)
  let W (a : Fin d) : Submodule F (Fin R → F) := LinearMap.range (vecEvalAt U (z a))
  let Φ : Target →ₗ[F] (∀ a : Fin d, (Fin R → F) ⧸ W a) :=
    { toFun := fun v a => Submodule.Quotient.mk (fun r => (v r).1.eval (z a))
      map_add' := fun v w => by
        funext a
        change Submodule.Quotient.mk (p := W a) (fun r => ((v + w) r).1.eval (z a)) =
          Submodule.Quotient.mk (p := W a) (fun r => (v r).1.eval (z a)) +
          Submodule.Quotient.mk (p := W a) (fun r => (w r).1.eval (z a))
        rw [← Submodule.Quotient.mk_add]; congr 1; funext r
        exact Polynomial.eval_add
      map_smul' := fun c v => by
        funext a
        change Submodule.Quotient.mk (p := W a) (fun r => ((c • v) r).1.eval (z a)) =
          c • Submodule.Quotient.mk (p := W a) (fun r => (v r).1.eval (z a))
        rw [← Submodule.Quotient.mk_smul]; congr 1; funext r
        exact Polynomial.eval_smul c (v r).1 (z a) }
  have hrange_le_ker : LinearMap.range π ≤ LinearMap.ker Φ := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]; ext a
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨f, rfl⟩
  -- Surjectivity of Φ by Lagrange interpolation + Euclidean division per row.
  have hΦ_surj : Function.Surjective Φ := by
    intro t
    have hlift : ∀ a : Fin d, ∃ y : Fin R → F, Submodule.Quotient.mk y = t a := fun a =>
      Submodule.Quotient.mk_surjective (W a) (t a)
    choose y hy using hlift
    let v : Fin R → F[X] := fun r =>
      Lagrange.interpolate Finset.univ z (fun a => y a r)
    have hv_eval : ∀ (a : Fin d) (r : Fin R), (v r).eval (z a) = y a r := fun a r =>
      Lagrange.eval_interpolate_at_node (r := fun a => y a r)
        hz_inj.injOn (Finset.mem_univ a)
    let v_K : Fin R → RatFunc F := fun r => algebraMap F[X] (RatFunc F) (v r)
    let w : Fin R → RatFunc F := B_K⁻¹.mulVec v_K
    let m : Fin R → F[X] := fun k => (w k).num / (w k).denom
    let s_rem : Fin R → F[X] := fun k => (w k).num % (w k).denom
    let r_poly : Fin R → F[X] := fun r => v r - ∑ k : Fin R, B r k * m k
    have hr_deg : ∀ r : Fin R, r_poly r = 0 ∨ (r_poly r).natDegree < lim r := by
      intro r
      by_cases hzero : r_poly r = 0
      · exact Or.inl hzero
      right
      let Q : F[X] := ∏ k : Fin R, (w k).denom
      have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => RatFunc.denom_ne_zero (w k)
      have hQ_r_eq : Q * r_poly r =
          ∑ k : Fin R, B r k * s_rem k * ∏ k' ∈ Finset.univ.erase k, (w k').denom := by
        apply RatFunc.algebraMap_injective F
        have h1 : B_K.mulVec w = v_K := by
          simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B_K hBK_unit]
        have h2 : algebraMap F[X] (RatFunc F) (r_poly r) =
            ∑ k : Fin R, B_K r k * (algebraMap F[X] (RatFunc F) (s_rem k) /
              algebraMap F[X] (RatFunc F) (w k).denom) := by
          dsimp only [r_poly]; rw [map_sub, map_sum]
          have hv_eq : algebraMap F[X] (RatFunc F) (v r) =
              ∑ k : Fin R, B_K r k * w k := (congr_fun h1 r).symm
          rw [hv_eq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, show algebraMap F[X] (RatFunc F) (B r k) = B_K r k from rfl, ← mul_sub]
          congr 1
          have hden_ne : algebraMap F[X] (RatFunc F) (w k).denom ≠ 0 :=
            RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (w k))
          have hwk_eq : algebraMap F[X] (RatFunc F) (w k).num /
              algebraMap F[X] (RatFunc F) (w k).denom = w k := RatFunc.num_div_denom (w k)
          have hdiv_mod : (w k).denom * m k + s_rem k = (w k).num :=
            EuclideanDomain.div_add_mod (w k).num (w k).denom
          conv_lhs => rw [← hwk_eq, ← hdiv_mod]
          rw [map_add, map_mul]; field_simp [hden_ne]; ring
        rw [map_mul, h2, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hQ_split : Q = (w k).denom * ∏ k' ∈ Finset.univ.erase k, (w k').denom :=
          (Finset.mul_prod_erase Finset.univ (fun k' => (w k').denom) (Finset.mem_univ k)).symm
        have hden_ne : algebraMap F[X] (RatFunc F) (w k).denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (w k))
        rw [hQ_split, map_mul, map_mul, map_mul,
          show B_K r k = algebraMap F[X] (RatFunc F) (B r k) from rfl]
        field_simp [hden_ne]
      have hlim_pos : 0 < lim r := by
        by_contra h0
        have hl0 : lim r = 0 := by omega
        have hall0 : ∀ k : Fin R, B r k = 0 := fun k => by
          rcases hdeg (u k).1 (u k).2 r with h | h
          · exact h
          · omega
        have hrow0 : ∀ k : Fin R, B_K r k = 0 := fun k => by
          change algebraMap F[X] (RatFunc F) (B r k) = 0; rw [hall0 k, map_zero]
        have hdet0 : B_K.det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero r hrow0
        exact isUnit_iff_ne_zero.mp hBK_unit hdet0
      have hsum_lt : (Q * r_poly r).natDegree < lim r + Q.natDegree := by
        rw [hQ_r_eq]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun k _ => ?_⟩
        change (B r k * s_rem k * ∏ k' ∈ Finset.univ.erase k, (w k').denom).natDegree <
          lim r + Q.natDegree
        by_cases hsk : s_rem k = 0
        · simp [hsk]; omega
        by_cases hBrk : B r k = 0
        · simp [hBrk]; omega
        have hB_lt : (B r k).natDegree < lim r := by
          rcases hdeg (u k).1 (u k).2 r with h | h
          · exact (hBrk h).elim
          · exact h
        have hprod_ne : ∏ k' ∈ Finset.univ.erase k, (w k').denom ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k' _ => RatFunc.denom_ne_zero (w k')
        have hrem_lt : (s_rem k).natDegree < (w k).denom.natDegree :=
          Polynomial.natDegree_lt_natDegree hsk
            (EuclideanDomain.mod_lt (w k).num (RatFunc.denom_ne_zero (w k)))
        have hQ_deg : Q.natDegree = (w k).denom.natDegree +
            (∏ k' ∈ Finset.univ.erase k, (w k').denom).natDegree := by
          have hQ_split : Q = (w k).denom * ∏ k' ∈ Finset.univ.erase k, (w k').denom :=
            (Finset.mul_prod_erase Finset.univ (fun k' => (w k').denom) (Finset.mem_univ k)).symm
          rw [hQ_split, Polynomial.natDegree_mul (RatFunc.denom_ne_zero (w k)) hprod_ne]
        rw [Polynomial.natDegree_mul (mul_ne_zero hBrk hsk) hprod_ne,
          Polynomial.natDegree_mul hBrk hsk]
        omega
      rw [Polynomial.natDegree_mul hQ_ne hzero] at hsum_lt
      omega
    refine ⟨fun r => ⟨r_poly r, hr_deg r⟩, ?_⟩
    ext a; rw [← hy a]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]; symm
    rw [Submodule.Quotient.eq]
    have hdiff : y a - (fun r => (r_poly r).eval (z a)) =
        ∑ k : Fin R, (m k).eval (z a) • (fun r => (u k).1 r |>.eval (z a)) := by
      ext r
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r_poly, B,
        Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, hv_eval, mul_comm]
      ring
    rw [hdiff]
    exact Submodule.sum_mem (W a) fun k _ => Submodule.smul_mem (W a) _ ⟨u k, rfl⟩
  -- Dimension count via rank-nullity.
  have hfin_dom : Module.finrank F Target = ∑ r : Fin R, lim r := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun r _ => finrank_polyLT (lim r)
  have hfin_cod : Module.finrank F (∀ a : Fin d, (Fin R → F) ⧸ W a) =
      ∑ a : Fin d, (R - Module.finrank F (W a)) := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hq := Submodule.finrank_quotient_add_finrank (W a)
    rw [Module.finrank_fin_fun] at hq
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, hfin_cod, hfin_dom] at hrn
  have hle_ker : Module.finrank F U ≤ Module.finrank F (LinearMap.ker Φ) := by
    rw [← LinearMap.finrank_range_of_inj hπ_inj]
    exact Submodule.finrank_mono hrange_le_ker
  dsimp only [W] at hrn
  omega

end UnequalRowSpecialization

section ExceptionalLine

variable {F : Type*} [Field F]

/-- Lower bound `i + d ≤ t` on the exceptional line (`coupled-half-fibres.md:152-162`):
for `char F ≠ 2`, `P ≤ F[X]` with `finrank F P = i`, `ratRank P 2 = 2`, degree `< t`,
and `d` nonzero points `u_j` with distinct squares where `p(u_j) = λ_j p(-u_j)` for all
`p ∈ P`, decomposing into even and odd rows over `F[Y^2]` gives `i + d ≤ t`. -/
theorem coupled_line_t_lower {t d : ℕ} (h2 : (2 : F) ≠ 0)
    (P : Submodule F F[X]) [FiniteDimensional F P]
    (ht_deg : ∀ p ∈ P, p = 0 ∨ p.natDegree < t)
    (hR2 : ratRank P 2 = 2)
    (u : Fin d → F) (hu_ne : ∀ j, u j ≠ 0)
    (hu_sq_inj : Function.Injective (fun j => (u j) ^ 2))
    (hcoupled : ∀ j : Fin d, ∃ lam : F, ∀ p ∈ P, p.eval (u j) = lam * p.eval (-(u j))) :
    Module.finrank F P + d ≤ t := by
  let eoMap : F[X] →ₗ[F] (Fin 2 → F[X]) :=
    { toFun := fun p r => col 2 p r
      map_add' := fun p q => by funext r; exact col_add (by decide : 0 < 2) p q r
      map_smul' := fun c p => by funext r; exact col_smul (by decide : 0 < 2) c p r }
  have heo_inj : Function.Injective eoMap := by
    intro p q hpq
    have hsub : eoMap (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_col_eq_zero (by decide : 0 < 2) fun r => congr_fun hsub r)
  let U : Submodule F (Fin 2 → F[X]) := P.map eoMap
  have hfinU : Module.finrank F U = Module.finrank F P :=
    (Submodule.equivMapOfInjective eoMap heo_inj P).finrank_eq.symm
  let lim : Fin 2 → ℕ := fun r => if r.1 = 0 then (t + 1) / 2 else t / 2
  have hdegU : ∀ f ∈ U, ∀ r : Fin 2, f r = 0 ∨ (f r).natDegree < lim r := by
    rintro _ ⟨p, hp, rfl⟩ r
    change col 2 p r = 0 ∨ (col 2 p r).natDegree < lim r
    by_cases h0 : col 2 p r = 0
    · exact Or.inl h0
    right
    rcases ht_deg p hp with rfl | hlt
    · simp [col_zero (by decide : 0 < 2)] at h0
    by_contra hge
    push Not at hge
    have hlc : (col 2 p r).coeff (col 2 p r).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr h0
    rw [coeff_col (by decide : 0 < 2)] at hlc
    have hidx : t ≤ r.1 + (col 2 p r).natDegree * 2 := by
      fin_cases r
      · change (t + 1) / 2 ≤ (col 2 p 0).natDegree at hge
        change t ≤ 0 + (col 2 p 0).natDegree * 2; omega
      · change t / 2 ≤ (col 2 p 1).natDegree at hge
        change t ≤ 1 + (col 2 p 1).natDegree * 2; omega
    exact hlc (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have hfullU : Module.finrank (RatFunc F) (vecRatSpan U) = 2 := by
    have heq : vecRatSpan U = colRatSpan P 2 := by
      unfold vecRatSpan colRatSpan
      congr 1; ext v; simp [U, eoMap]
      rfl
    rw [heq]; exact hR2
  let z : Fin d → F := fun j => (u j) ^ 2
  have hspec := (unequal_row_specialization lim U hdegU hfullU z hu_sq_inj).2
  have hW_le1 : ∀ j : Fin d,
      Module.finrank F (LinearMap.range (vecEvalAt U (z j))) ≤ 1 := by
    intro j
    obtain ⟨lam, hlam⟩ := hcoupled j
    let α : F := 1 - lam
    let β : F := u j * (1 + lam)
    have hnz : α ≠ 0 ∨ β ≠ 0 := by
      by_cases hα : α = 0
      · right
        have hl : lam = 1 := (sub_eq_zero.mp hα).symm
        dsimp only [β]; rw [hl]
        have : (1 + 1 : F) = 2 := one_add_one_eq_two
        rw [this]; exact mul_ne_zero (hu_ne j) h2
      · exact Or.inl hα
    let φ : (Fin 2 → F) →ₗ[F] F :=
      { toFun := fun v => α * v 0 + β * v 1
        map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hle_ker : LinearMap.range (vecEvalAt U (z j)) ≤ LinearMap.ker φ := by
      rintro _ ⟨⟨_, p, hp, rfl⟩, rfl⟩
      rw [LinearMap.mem_ker]
      have hpu := eval_eq_sum_col_eval (by decide : 0 < 2) p (x := u j) (z := z j) rfl
      have hpm := eval_eq_sum_col_eval (by decide : 0 < 2) p (x := -(u j)) (z := z j)
        (neg_sq (u j))
      rw [Fin.sum_univ_two] at hpu hpm
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one] at hpu hpm
      have heq := hlam p hp
      rw [hpu, hpm] at heq
      change α * (col 2 p 0).eval (z j) + β * (col 2 p 1).eval (z j) = 0
      dsimp only [α, β]; linear_combination heq
    have hφ_surj : Function.Surjective φ := by
      intro c
      rcases hnz with hα | hβ
      · exact ⟨fun r => if r = 0 then c / α else 0, by simp [φ, mul_div_cancel₀ c hα]⟩
      · exact ⟨fun r => if r = 1 then c / β else 0, by simp [φ, mul_div_cancel₀ c hβ]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn
    exact (Submodule.finrank_mono hle_ker).trans (by omega)
  have hsum_ge : d ≤ ∑ j : Fin d,
      (2 - Module.finrank F (LinearMap.range (vecEvalAt U (z j)))) := by
    calc d = ∑ _j : Fin d, (1 : ℕ) := by simp
      _ ≤ ∑ j : Fin d, (2 - Module.finrank F (LinearMap.range (vecEvalAt U (z j)))) :=
          Finset.sum_le_sum fun j _ => by have := hW_le1 j; omega
  have hsum_lim : ∑ r : Fin 2, lim r = t := by
    rw [Fin.sum_univ_two]; change (t + 1) / 2 + t / 2 = t; omega
  rw [hfinU, hsum_lim] at hspec
  omega

/-- Upper bound `t ≤ 128 ∧ t ≤ i + d + s` on the exceptional line
(`coupled-half-fibres.md:142, 149-155`) from `deg H + 1 ≤ (129 - t) * g` and a set
`Z` of at least `(q + z - d) * g` roots of `H ≠ 0`. -/
theorem coupled_line_t_upper {g t i q z d s : ℕ} (_hg : 0 < g)
    {H : F[X]} (hH_ne : H ≠ 0)
    (hH_deg : H.natDegree + 1 ≤ (129 - t) * g)
    (hsum : i + q + z ≤ 128) (hs_eq : s = 128 - i - q - z) (hd : d ≤ q + z)
    (Z : Finset F) (hZ_card : (q + z - d) * g ≤ Z.card)
    (hZ_roots : ∀ x ∈ Z, H.eval x = 0) :
    t ≤ 128 ∧ t ≤ i + d + s := by
  have hcard_le : Z.card ≤ H.natDegree := by
    classical
    have hsub : Z ⊆ H.roots.toFinset := fun x hx =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH_ne).mpr (hZ_roots x hx))
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le H.roots).trans (Polynomial.card_roots' H))
  have hmul : (q + z - d) * g < (129 - t) * g := by omega
  have hlt : q + z - d < 129 - t := Nat.lt_of_mul_lt_mul_right hmul
  omega

/-- Combined exceptional-line degree sandwich `i + d ≤ t ≤ i + d + s ∧ t ≤ 128`. -/
theorem coupled_line_t_bounds {g t q z d s : ℕ} (hg : 0 < g) (h2 : (2 : F) ≠ 0)
    (P : Submodule F F[X]) [FiniteDimensional F P]
    (ht_deg : ∀ p ∈ P, p = 0 ∨ p.natDegree < t)
    (hR2 : ratRank P 2 = 2)
    (u : Fin d → F) (hu_ne : ∀ j, u j ≠ 0)
    (hu_sq_inj : Function.Injective (fun j => (u j) ^ 2))
    (hcoupled : ∀ j : Fin d, ∃ lam : F, ∀ p ∈ P, p.eval (u j) = lam * p.eval (-(u j)))
    {H : F[X]} (hH_ne : H ≠ 0)
    (hH_deg : H.natDegree + 1 ≤ (129 - t) * g)
    (hsum : Module.finrank F P + q + z ≤ 128)
    (hs_eq : s = 128 - Module.finrank F P - q - z) (hd : d ≤ q + z)
    (Z : Finset F) (hZ_card : (q + z - d) * g ≤ Z.card)
    (hZ_roots : ∀ x ∈ Z, H.eval x = 0) :
    Module.finrank F P + d ≤ t ∧ t ≤ Module.finrank F P + d + s ∧ t ≤ 128 := by
  have hlo := coupled_line_t_lower h2 P ht_deg hR2 u hu_ne hu_sq_inj hcoupled
  have hhi := coupled_line_t_upper hg hH_ne hH_deg hsum hs_eq hd Z hZ_card hZ_roots
  exact ⟨hlo, hhi.2, hhi.1⟩

/-- Active-mass lower bound (`coupled-half-fibres.md:142-144`): if `H ≠ 0` satisfies
`H.natDegree + 1 ≤ (129 - t) * g` and `t ≤ 128`, then any `256 * g`-element domain `D`
contains at least `(127 + t) * g + 1` active sites where `H.eval x ≠ 0`. -/
theorem coupled_line_active_mass {g t : ℕ} (ht : t ≤ 128)
    {H : F[X]} (hH_ne : H ≠ 0) (hH_deg : H.natDegree + 1 ≤ (129 - t) * g)
    (D : Finset F) (hD : D.card = 256 * g) :
    open scoped Classical in
    (127 + t) * g + 1 ≤ (D.filter fun x => H.eval x ≠ 0).card := by
  classical
  have hroots : (D.filter fun x => H.eval x = 0).card ≤ H.natDegree := by
    have hsub : (D.filter fun x => H.eval x = 0) ⊆ H.roots.toFinset := fun x hx =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH_ne).mpr (Finset.mem_filter.mp hx).2)
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le H.roots).trans (Polynomial.card_roots' H))
  have hpart : (D.filter fun x => H.eval x ≠ 0).card +
      (D.filter fun x => H.eval x = 0).card = D.card := by
    have := Finset.card_filter_add_card_filter_not (s := D) (p := fun x => H.eval x ≠ 0)
    simpa [not_not] using this
  have hmul : (127 + t) * g + (129 - t) * g = 256 * g := by
    have : t ≤ 129 := by omega
    zify [this]; ring
  omega

end ExceptionalLine

end ProximityGap.CoupledQuotientLine
