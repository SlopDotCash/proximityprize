/-
Odd-degree `-`-invariant saturated planar quartets vanish identically.

For any field `F` with `char F ≠ 2`, any `d : ℕ`, and any three plane polynomial curves
`(fa, ga), (fb, gb), (fc, gc) ∈ F[X]²` of degree at most `2 * d + 1`, suppose `S_ab, S_ac, S_bc`
are pairwise-disjoint, negation-invariant finite subsets of `Fˣ` (i.e. `x ≠ 0` and `-x ∈ S` for
all `x ∈ S`) on which the corresponding pairs agree, with
`S_ab.card + S_ac.card + S_bc.card ≥ 4 * d + 2` (e.g. any triangle of a saturated quartet of
odd degree `D = 2 * d + 1`, where `|S_ab| + |S_ac| + |S_bc| = 2 * D = 4 * d + 2`).

Writing each polynomial as `p(X) = p⁺(X²) + X * p⁻(X²)` yields `deg p⁺, deg p⁻ ≤ d`.
Each of the four cross-determinants `D_{ε₁, ε₂} = u^{ε₁} * q^{ε₂} - p^{ε₁} * v^{ε₂}` has
degree at most `2 * d` and vanishes on the disjoint union `Sq(S_ab) ∪ Sq(S_ac) ∪ Sq(S_bc)` of
cardinality at least `2 * d + 1`, so all four vanish identically, forcing the triangle
determinant `(fb - fa) * (gc - ga) - (fc - fa) * (gb - ga)` to be identically `0`.

Sharpness: at even degree `D = 2 * d`, `deg p⁺ ≤ d` gives `deg D_{+,+} ≤ 2 * d = |U|`,
so `D_{+,+}` can be nonzero (matching the existence of even-degree `-`-invariant quartets).
At odd degree `D = 2 * d + 1`, the hypothesis `S_ij = -S_ij` cannot be weakened to paired
edges `S_kl = -S_ij` (e.g. `E32` and the parametric families `Fam1`/`Fam2` satisfy `S_kl = -S_ij`).
-/
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace OddDegNegInvariant

open Polynomial

variable {F : Type*} [Field F]

/-- Even part `p⁺` of `p` such that `p = p⁺(X²) + X * p⁻(X²)`. -/
noncomputable def evenPart (p : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (p.natDegree / 2 + 1), monomial i (p.coeff (2 * i))

/-- Odd part `p⁻` of `p` such that `p = p⁺(X²) + X * p⁻(X²)`. -/
noncomputable def oddPart (p : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (p.natDegree / 2 + 1), monomial i (p.coeff (2 * i + 1))

lemma evenPart_natDegree_le (p : F[X]) : (evenPart p).natDegree ≤ p.natDegree / 2 := by
  unfold evenPart
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  rw [Finset.mem_range] at hi
  exact (natDegree_monomial_le _).trans (by omega)

lemma oddPart_natDegree_le (p : F[X]) : (oddPart p).natDegree ≤ p.natDegree / 2 := by
  unfold oddPart
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  rw [Finset.mem_range] at hi
  exact (natDegree_monomial_le _).trans (by omega)

lemma evenPart_oddPart_decomp (p : F[X]) :
    p = (evenPart p).comp (X ^ 2) + X * (oddPart p).comp (X ^ 2) := by
  ext n
  have hev : ((evenPart p).comp (X ^ 2)).coeff n =
      if Even n then p.coeff n else 0 := by
    unfold evenPart
    rw [sum_comp, show (∑ i ∈ Finset.range (p.natDegree / 2 + 1),
        (monomial i (p.coeff (2 * i))).comp (X ^ 2)).coeff n =
        ∑ i ∈ Finset.range (p.natDegree / 2 + 1),
        ((monomial i (p.coeff (2 * i))).comp (X ^ 2)).coeff n from
      map_sum (lcoeff F n) _ _]
    simp_rw [monomial_comp, coeff_C_mul]
    by_cases hn : Even n
    · rcases hn with ⟨k, rfl⟩
      rw [ite_eq_left ⟨k, rfl⟩]
      rw [Finset.sum_congr rfl (fun i _ => by
        have hx : ((X ^ 2) ^ i : F[X]).coeff (k + k) = if i = k then 1 else 0 := by
          rw [← pow_mul, coeff_X_pow]
          by_cases hik : i = k <;> simp [hik, two_mul]; omega
        rw [hx, mul_ite, mul_one, mul_zero])]
      rw [Finset.sum_ite_eq']
      by_cases hk : k ∈ Finset.range (p.natDegree / 2 + 1)
      · rw [ite_eq_left hk, two_mul]
      · rw [ite_eq_right hk]
        rw [Finset.mem_range] at hk
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hx : ((X ^ 2) ^ i : F[X]).coeff n = 0 := by
        rw [← pow_mul, coeff_X_pow, ite_eq_right]
        intro h; exact hn ⟨i, by omega⟩
      rw [hx, mul_zero]
  have hodd : (X * (oddPart p).comp (X ^ 2)).coeff n =
      if Even n then 0 else p.coeff n := by
    cases n with
    | zero => simp
    | succ m =>
      rw [coeff_X_mul]
      unfold oddPart
      rw [sum_comp, show (∑ i ∈ Finset.range (p.natDegree / 2 + 1),
          (monomial i (p.coeff (2 * i + 1))).comp (X ^ 2)).coeff m =
          ∑ i ∈ Finset.range (p.natDegree / 2 + 1),
          ((monomial i (p.coeff (2 * i + 1))).comp (X ^ 2)).coeff m from
        map_sum (lcoeff F m) _ _]
      simp_rw [monomial_comp, coeff_C_mul]
      by_cases hm : Even m
      · rcases hm with ⟨k, rfl⟩
        have hns : ¬ Even (k + k + 1) := by
          rintro ⟨j, hj⟩; omega
        rw [ite_eq_right hns]
        rw [Finset.sum_congr rfl (fun i _ => by
          have hx : ((X ^ 2) ^ i : F[X]).coeff (k + k) = if i = k then 1 else 0 := by
            rw [← pow_mul, coeff_X_pow]
            by_cases hik : i = k <;> simp [hik, two_mul]; omega
          rw [hx, mul_ite, mul_one, mul_zero])]
        rw [Finset.sum_ite_eq']
        by_cases hk : k ∈ Finset.range (p.natDegree / 2 + 1)
        · rw [ite_eq_left hk, two_mul]
        · rw [ite_eq_right hk]
          rw [Finset.mem_range] at hk
          exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · have hs : Even (m + 1) := by
          rcases Nat.not_even_iff_odd.mp hm with ⟨k, rfl⟩
          exact ⟨k + 1, by omega⟩
        rw [ite_eq_left hs]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hx : ((X ^ 2) ^ i : F[X]).coeff m = 0 := by
          rw [← pow_mul, coeff_X_pow, ite_eq_right]
          intro h; exact hm ⟨i, by omega⟩
        rw [hx, mul_zero]
  rw [coeff_add, hev, hodd]
  by_cases hn : Even n <;> simp [hn]

lemma eval_even_odd_eq_zero (h2 : (2 : F) ≠ 0) {p : F[X]} {x : F}
    (hx : x ≠ 0) (hp : p.eval x = 0) (hpn : p.eval (-x) = 0) :
    (evenPart p).eval (x ^ 2) = 0 ∧ (oddPart p).eval (x ^ 2) = 0 := by
  have hd := evenPart_oddPart_decomp p
  have h1 : (evenPart p).eval (x ^ 2) + x * (oddPart p).eval (x ^ 2) = 0 := by
    have := congrArg (eval x) hd
    simpa [eval_add, eval_mul, eval_X, eval_comp, eval_pow] using this.symm.trans hp
  have h2e : (evenPart p).eval (x ^ 2) - x * (oddPart p).eval (x ^ 2) = 0 := by
    have := congrArg (eval (-x)) hd
    simp only [eval_add, eval_mul, eval_X, eval_comp, eval_pow, neg_sq] at this
    rw [hpn] at this
    linear_combination -this
  have hev : (evenPart p).eval (x ^ 2) = 0 := by
    have : (2 : F) * (evenPart p).eval (x ^ 2) = 0 := by linear_combination h1 + h2e
    exact (mul_eq_zero.mp this).resolve_left h2
  have hodd : (oddPart p).eval (x ^ 2) = 0 := by
    have : (2 : F) * x * (oddPart p).eval (x ^ 2) = 0 := by linear_combination h1 - h2e
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hx)
  exact ⟨hev, hodd⟩

lemma card_image_sq_of_neg_inv [DecidableEq F] (h2 : (2 : F) ≠ 0) {S : Finset F}
    (h0 : ∀ x ∈ S, x ≠ 0) (hneg : ∀ x ∈ S, -x ∈ S) :
    2 * (S.image (fun x : F => x ^ 2)).card = S.card := by
  classical
  have hfib : ∀ y ∈ S.image (fun x : F => x ^ 2),
      (S.filter (fun x => x ^ 2 = y)).card = 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hset : S.filter (fun z => z ^ 2 = x ^ 2) = {x, -x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsq⟩
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      · rintro (rfl | rfl)
        · exact ⟨hx, rfl⟩
        · exact ⟨hneg x hx, neg_sq x⟩
    rw [hset, Finset.card_pair]
    intro heq
    have : (2 : F) * x = 0 := by linear_combination heq
    exact (mul_ne_zero h2 (h0 x hx)) this
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun x : F => x ^ 2)
    (s := S) (t := S.image (fun x : F => x ^ 2)) (fun x hx => Finset.mem_image_of_mem _ hx)
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma disjoint_image_sq_of_neg_inv [DecidableEq F] {S T : Finset F}
    (hdisj : Disjoint S T) (hnegT : ∀ x ∈ T, -x ∈ T) :
    Disjoint (S.image (fun x : F => x ^ 2)) (T.image (fun x : F => x ^ 2)) := by
  classical
  rw [Finset.disjoint_left]
  intro y hyS hyT
  rcases Finset.mem_image.mp hyS with ⟨x, hxS, rfl⟩
  rcases Finset.mem_image.mp hyT with ⟨z, hzT, hsq⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm with rfl | rfl
  · exact Finset.disjoint_left.mp hdisj hxS hzT
  · exact Finset.disjoint_left.mp hdisj hxS (hnegT z hzT)

/-- Triangle determinant of three plane polynomial curves. -/
noncomputable def triDet (fa ga fb gb fc gc : F[X]) : F[X] :=
  (fb - fa) * (gc - ga) - (fc - fa) * (gb - ga)

/-- **Universal odd-degree `-`-invariant vanishing theorem.**
If `char F ≠ 2`, three plane curves `(fa, ga), (fb, gb), (fc, gc) ∈ F[X]²` all have degree
at most `2 * d + 1`, and `S_ab, S_ac, S_bc ⊆ Fˣ` are pairwise-disjoint `-`-invariant agreement
sets with `|S_ab| + |S_ac| + |S_bc| ≥ 4 * d + 2`, then `triDet = 0` identically. -/
theorem odd_deg_neg_invariant_triDet_eq_zero (h2 : (2 : F) ≠ 0) (d : ℕ)
    (fa ga fb gb fc gc : F[X])
    (hfa : fa.natDegree ≤ 2 * d + 1) (hga : ga.natDegree ≤ 2 * d + 1)
    (hfb : fb.natDegree ≤ 2 * d + 1) (hgb : gb.natDegree ≤ 2 * d + 1)
    (hfc : fc.natDegree ≤ 2 * d + 1) (hgc : gc.natDegree ≤ 2 * d + 1)
    (Sab Sac Sbc : Finset F)
    (h0ab : ∀ x ∈ Sab, x ≠ 0) (h0ac : ∀ x ∈ Sac, x ≠ 0) (h0bc : ∀ x ∈ Sbc, x ≠ 0)
    (hnab : ∀ x ∈ Sab, -x ∈ Sab) (hnac : ∀ x ∈ Sac, -x ∈ Sac) (hnbc : ∀ x ∈ Sbc, -x ∈ Sbc)
    (hd12 : Disjoint Sab Sac) (hd13 : Disjoint Sab Sbc) (hd23 : Disjoint Sac Sbc)
    (hab_f : ∀ x ∈ Sab, fa.eval x = fb.eval x) (hab_g : ∀ x ∈ Sab, ga.eval x = gb.eval x)
    (hac_f : ∀ x ∈ Sac, fa.eval x = fc.eval x) (hac_g : ∀ x ∈ Sac, ga.eval x = gc.eval x)
    (hbc_f : ∀ x ∈ Sbc, fb.eval x = fc.eval x) (hbc_g : ∀ x ∈ Sbc, gb.eval x = gc.eval x)
    (hcard : 4 * d + 2 ≤ Sab.card + Sac.card + Sbc.card) :
    triDet fa ga fb gb fc gc = 0 := by
  classical
  set df1 := fb - fa
  set dg1 := gb - ga
  set df2 := fc - fa
  set dg2 := gc - ga
  have hdf1 : df1.natDegree ≤ 2 * d + 1 := (natDegree_sub_le _ _).trans (max_le hfb hfa)
  have hdg1 : dg1.natDegree ≤ 2 * d + 1 := (natDegree_sub_le _ _).trans (max_le hgb hga)
  have hdf2 : df2.natDegree ≤ 2 * d + 1 := (natDegree_sub_le _ _).trans (max_le hfc hfa)
  have hdg2 : dg2.natDegree ≤ 2 * d + 1 := (natDegree_sub_le _ _).trans (max_le hgc hga)
  set U := Sab.image (fun x : F => x ^ 2) ∪ Sac.image (fun x : F => x ^ 2) ∪
    Sbc.image (fun x : F => x ^ 2)
  have hU12 := disjoint_image_sq_of_neg_inv hd12 hnac
  have hU13 := disjoint_image_sq_of_neg_inv hd13 hnbc
  have hU23 := disjoint_image_sq_of_neg_inv hd23 hnbc
  have hUcard : 2 * d + 1 ≤ U.card := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hU13, hU23⟩)
    have h2u := Finset.card_union_of_disjoint hU12
    have hc1 := card_image_sq_of_neg_inv h2 h0ab hnab
    have hc2 := card_image_sq_of_neg_inv h2 h0ac hnac
    have hc3 := card_image_sq_of_neg_inv h2 h0bc hnbc
    change 2 * d + 1 ≤
      (Sab.image (fun x : F => x ^ 2) ∪ Sac.image (fun x : F => x ^ 2) ∪
        Sbc.image (fun x : F => x ^ 2)).card
    omega
  have hcross_zero : ∀ (u v : F[X]), u.natDegree ≤ d → v.natDegree ≤ d →
      ∀ (a b : F[X]), a.natDegree ≤ d → b.natDegree ≤ d →
      (∀ y ∈ Sab.image (fun x : F => x ^ 2), u.eval y = 0 ∧ v.eval y = 0) →
      (∀ y ∈ Sac.image (fun x : F => x ^ 2), a.eval y = 0 ∧ b.eval y = 0) →
      (∀ y ∈ Sbc.image (fun x : F => x ^ 2), u.eval y = a.eval y ∧ v.eval y = b.eval y) →
      u * b - a * v = 0 := by
    intro u v hu hv a b ha hb hz1 hz2 hz3
    have hdeg : (u * b - a * v).natDegree < U.card := by
      have h1 : (u * b).natDegree ≤ 2 * d := (natDegree_mul_le).trans (by omega)
      have h2m : (a * v).natDegree ≤ 2 * d := (natDegree_mul_le).trans (by omega)
      have h3 : (u * b - a * v).natDegree ≤ 2 * d := (natDegree_sub_le _ _).trans (max_le h1 h2m)
      omega
    by_contra hne
    have hsub : U ⊆ (u * b - a * v).roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      simp only [U, Finset.mem_union] at hy
      simp only [eval_sub, eval_mul]
      rcases hy with (hy1 | hy2) | hy3
      · rcases hz1 y hy1 with ⟨huy, hvy⟩; rw [huy, hvy]; ring
      · rcases hz2 y hy2 with ⟨hay, hby⟩; rw [hay, hby]; ring
      · rcases hz3 y hy3 with ⟨huy, hvy⟩; rw [huy, hvy]; ring
    have hle :=
      (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    omega
  have hdeg_e : ∀ p : F[X], p.natDegree ≤ 2 * d + 1 → (evenPart p).natDegree ≤ d :=
    fun p hp => (evenPart_natDegree_le p).trans (by omega)
  have hdeg_o : ∀ p : F[X], p.natDegree ≤ 2 * d + 1 → (oddPart p).natDegree ≤ d :=
    fun p hp => (oddPart_natDegree_le p).trans (by omega)
  have hz_ab : ∀ y ∈ Sab.image (fun x : F => x ^ 2),
      ((evenPart df1).eval y = 0 ∧ (oddPart df1).eval y = 0) ∧
      ((evenPart dg1).eval y = 0 ∧ (oddPart dg1).eval y = 0) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine ⟨eval_even_odd_eq_zero h2 (h0ab x hx) ?_ ?_,
            eval_even_odd_eq_zero h2 (h0ab x hx) ?_ ?_⟩
    · simp [df1, hab_f x hx]
    · simp [df1, hab_f (-x) (hnab x hx)]
    · simp [dg1, hab_g x hx]
    · simp [dg1, hab_g (-x) (hnab x hx)]
  have hz_ac : ∀ y ∈ Sac.image (fun x : F => x ^ 2),
      ((evenPart df2).eval y = 0 ∧ (oddPart df2).eval y = 0) ∧
      ((evenPart dg2).eval y = 0 ∧ (oddPart dg2).eval y = 0) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine ⟨eval_even_odd_eq_zero h2 (h0ac x hx) ?_ ?_,
            eval_even_odd_eq_zero h2 (h0ac x hx) ?_ ?_⟩
    · simp [df2, hac_f x hx]
    · simp [df2, hac_f (-x) (hnac x hx)]
    · simp [dg2, hac_g x hx]
    · simp [dg2, hac_g (-x) (hnac x hx)]
  have hz_bc : ∀ y ∈ Sbc.image (fun x : F => x ^ 2),
      ((evenPart df1).eval y = (evenPart df2).eval y ∧
       (oddPart df1).eval y = (oddPart df2).eval y) ∧
      ((evenPart dg1).eval y = (evenPart dg2).eval y ∧
       (oddPart dg1).eval y = (oddPart dg2).eval y) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hf_sub : (df1 - df2).eval x = 0 := by simp [df1, df2, hbc_f x hx]
    have hf_subn : (df1 - df2).eval (-x) = 0 := by simp [df1, df2, hbc_f (-x) (hnbc x hx)]
    have hg_sub : (dg1 - dg2).eval x = 0 := by simp [dg1, dg2, hbc_g x hx]
    have hg_subn : (dg1 - dg2).eval (-x) = 0 := by simp [dg1, dg2, hbc_g (-x) (hnbc x hx)]
    have hef := eval_even_odd_eq_zero h2 (h0bc x hx) hf_sub hf_subn
    have heg := eval_even_odd_eq_zero h2 (h0bc x hx) hg_sub hg_subn
    have hev_lin : ∀ p q : F[X], (evenPart (p - q)).eval (x ^ 2) =
        (evenPart p).eval (x ^ 2) - (evenPart q).eval (x ^ 2) := by
      intro p q
      have hrel : (evenPart (p - q)).comp (X ^ 2) + X * (oddPart (p - q)).comp (X ^ 2) =
          ((evenPart p).comp (X ^ 2) + X * (oddPart p).comp (X ^ 2)) -
          ((evenPart q).comp (X ^ 2) + X * (oddPart q).comp (X ^ 2)) := by
        calc (evenPart (p - q)).comp (X ^ 2) + X * (oddPart (p - q)).comp (X ^ 2)
            = p - q := (evenPart_oddPart_decomp (p - q)).symm
          _ = ((evenPart p).comp (X ^ 2) + X * (oddPart p).comp (X ^ 2)) -
              ((evenPart q).comp (X ^ 2) + X * (oddPart q).comp (X ^ 2)) := by
                rw [← evenPart_oddPart_decomp p, ← evenPart_oddPart_decomp q]
      have h1 : (evenPart (p - q)).eval (x ^ 2) + x * (oddPart (p - q)).eval (x ^ 2) =
          ((evenPart p).eval (x ^ 2) - (evenPart q).eval (x ^ 2)) +
          x * ((oddPart p).eval (x ^ 2) - (oddPart q).eval (x ^ 2)) := by
        have := congrArg (eval x) hrel
        simp only [eval_add, eval_sub, eval_mul, eval_X, eval_comp, eval_pow] at this
        linear_combination this
      have h2x : (evenPart (p - q)).eval (x ^ 2) - x * (oddPart (p - q)).eval (x ^ 2) =
          ((evenPart p).eval (x ^ 2) - (evenPart q).eval (x ^ 2)) -
          x * ((oddPart p).eval (x ^ 2) - (oddPart q).eval (x ^ 2)) := by
        have := congrArg (eval (-x)) hrel
        simp only [eval_add, eval_sub, eval_mul, eval_X, eval_comp, eval_pow, neg_sq] at this
        linear_combination this
      have : (2 : F) * ((evenPart (p - q)).eval (x ^ 2) -
          ((evenPart p).eval (x ^ 2) - (evenPart q).eval (x ^ 2))) = 0 := by
        linear_combination h1 + h2x
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
    have hodd_lin : ∀ p q : F[X], (oddPart (p - q)).eval (x ^ 2) =
        (oddPart p).eval (x ^ 2) - (oddPart q).eval (x ^ 2) := by
      intro p q
      have hrel : (evenPart (p - q)).comp (X ^ 2) + X * (oddPart (p - q)).comp (X ^ 2) =
          ((evenPart p).comp (X ^ 2) + X * (oddPart p).comp (X ^ 2)) -
          ((evenPart q).comp (X ^ 2) + X * (oddPart q).comp (X ^ 2)) := by
        calc (evenPart (p - q)).comp (X ^ 2) + X * (oddPart (p - q)).comp (X ^ 2)
            = p - q := (evenPart_oddPart_decomp (p - q)).symm
          _ = ((evenPart p).comp (X ^ 2) + X * (oddPart p).comp (X ^ 2)) -
              ((evenPart q).comp (X ^ 2) + X * (oddPart q).comp (X ^ 2)) := by
                rw [← evenPart_oddPart_decomp p, ← evenPart_oddPart_decomp q]
      have h1 : (evenPart (p - q)).eval (x ^ 2) + x * (oddPart (p - q)).eval (x ^ 2) =
          ((evenPart p).eval (x ^ 2) - (evenPart q).eval (x ^ 2)) +
          x * ((oddPart p).eval (x ^ 2) - (oddPart q).eval (x ^ 2)) := by
        have := congrArg (eval x) hrel
        simp only [eval_add, eval_sub, eval_mul, eval_X, eval_comp, eval_pow] at this
        linear_combination this
      have h2x : (evenPart (p - q)).eval (x ^ 2) - x * (oddPart (p - q)).eval (x ^ 2) =
          ((evenPart p).eval (x ^ 2) - (evenPart q).eval (x ^ 2)) -
          x * ((oddPart p).eval (x ^ 2) - (oddPart q).eval (x ^ 2)) := by
        have := congrArg (eval (-x)) hrel
        simp only [eval_add, eval_sub, eval_mul, eval_X, eval_comp, eval_pow, neg_sq] at this
        linear_combination this
      have : (2 : F) * x * ((oddPart (p - q)).eval (x ^ 2) -
          ((oddPart p).eval (x ^ 2) - (oddPart q).eval (x ^ 2))) = 0 := by
        linear_combination h1 - h2x
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 (h0bc x hx)))
    exact ⟨⟨sub_eq_zero.mp (by rw [← hev_lin]; exact hef.1),
            sub_eq_zero.mp (by rw [← hodd_lin]; exact hef.2)⟩,
           ⟨sub_eq_zero.mp (by rw [← hev_lin]; exact heg.1),
            sub_eq_zero.mp (by rw [← hodd_lin]; exact heg.2)⟩⟩
  have hpp := hcross_zero (evenPart df1) (evenPart dg1) (hdeg_e df1 hdf1) (hdeg_e dg1 hdg1)
    (evenPart df2) (evenPart dg2) (hdeg_e df2 hdf2) (hdeg_e dg2 hdg2)
    (fun y hy => ⟨(hz_ab y hy).1.1, (hz_ab y hy).2.1⟩)
    (fun y hy => ⟨(hz_ac y hy).1.1, (hz_ac y hy).2.1⟩)
    (fun y hy => ⟨(hz_bc y hy).1.1, (hz_bc y hy).2.1⟩)
  have hpo := hcross_zero (evenPart df1) (oddPart dg1) (hdeg_e df1 hdf1) (hdeg_o dg1 hdg1)
    (evenPart df2) (oddPart dg2) (hdeg_e df2 hdf2) (hdeg_o dg2 hdg2)
    (fun y hy => ⟨(hz_ab y hy).1.1, (hz_ab y hy).2.2⟩)
    (fun y hy => ⟨(hz_ac y hy).1.1, (hz_ac y hy).2.2⟩)
    (fun y hy => ⟨(hz_bc y hy).1.1, (hz_bc y hy).2.2⟩)
  have hop := hcross_zero (oddPart df1) (evenPart dg1) (hdeg_o df1 hdf1) (hdeg_e dg1 hdg1)
    (oddPart df2) (evenPart dg2) (hdeg_o df2 hdf2) (hdeg_e dg2 hdg2)
    (fun y hy => ⟨(hz_ab y hy).1.2, (hz_ab y hy).2.1⟩)
    (fun y hy => ⟨(hz_ac y hy).1.2, (hz_ac y hy).2.1⟩)
    (fun y hy => ⟨(hz_bc y hy).1.2, (hz_bc y hy).2.1⟩)
  have hoo := hcross_zero (oddPart df1) (oddPart dg1) (hdeg_o df1 hdf1) (hdeg_o dg1 hdg1)
    (oddPart df2) (oddPart dg2) (hdeg_o df2 hdf2) (hdeg_o dg2 hdg2)
    (fun y hy => ⟨(hz_ab y hy).1.2, (hz_ab y hy).2.2⟩)
    (fun y hy => ⟨(hz_ac y hy).1.2, (hz_ac y hy).2.2⟩)
    (fun y hy => ⟨(hz_bc y hy).1.2, (hz_bc y hy).2.2⟩)
  unfold triDet
  change df1 * dg2 - df2 * dg1 = 0
  rw [evenPart_oddPart_decomp df1, evenPart_oddPart_decomp dg1,
      evenPart_oddPart_decomp df2, evenPart_oddPart_decomp dg2]
  have hc1 := congrArg (fun p : F[X] => p.comp (X ^ 2)) hpp
  have hc2 := congrArg (fun p : F[X] => p.comp (X ^ 2)) hpo
  have hc3 := congrArg (fun p : F[X] => p.comp (X ^ 2)) hop
  have hc4 := congrArg (fun p : F[X] => p.comp (X ^ 2)) hoo
  simp only [sub_comp, mul_comp, zero_comp] at hc1 hc2 hc3 hc4
  linear_combination hc1 + X * hc2 + X * hc3 + X ^ 2 * hc4

#print axioms odd_deg_neg_invariant_triDet_eq_zero

end OddDegNegInvariant
