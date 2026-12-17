/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaHermiteRows
import ArkLib.Research.ProximityGap.Frontier.McaShiftedRank

/-! # The signed comparison from a finite degree cutoff

Restrict the polynomial coefficients of each column to degrees below
a common cutoff minus the column weight. Only the row outputs must
interpolate arbitrary marked jets. The kernel of evaluation can be
bounded by the smaller column space, without choosing any minors.
-/

set_option autoImplicit false
namespace ProximityGap.McaSignedDimension

open Module LinearMap Finset Polynomial McaHermiteRows McaTwoMarkBounds

section
variable {F V U W T : Type*} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [AddCommGroup T] [Module F T]

/-- A surjective jet projection cannot increase the codimension of
the evaluation image. Only an upper bound on the kernel is needed. -/
theorem projection (E : V →ₗ[F] W) (M : U →ₗ[F] V) (π : W →ₗ[F] T)
    (hk : ker E ≤ range M) (hπ : Function.Surjective π) :
    finrank F V + finrank F T ≤
      finrank F W + finrank F U + finrank F (range (π.comp E)) := by
  let L := π.domRestrict (range E)
  have hk' : finrank F (ker E) ≤ finrank F U :=
    (Submodule.finrank_mono hk).trans M.finrank_range_le
  have hle : finrank F (ker L) ≤ finrank F (ker π) := by
    let a : ker L →ₗ[F] ker π :=
      ((range E).subtype.comp (ker L).subtype).codRestrict (ker π)
        (fun x => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property))
    apply LinearMap.finrank_le_finrank_of_injective (f := a)
    intro x y h
    have hx : (a x).val = (a y).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hx)
  have he := E.finrank_range_add_finrank_ker
  have hp := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top] at hp
  have hd := L.finrank_range_add_finrank_ker
  have hh : range L = range (π.comp E) := by
    unfold L
    rw [LinearMap.range_comp, LinearMap.range_domRestrict]
  rw [hh] at hd
  omega

/-- The restrictions on different sites may have overlapping sources. -/
theorem sum_ranges {Y : Type*} [Fintype Y] {B : Y → Type*}
    [∀ y, AddCommGroup (B y)] [∀ y, Module F (B y)]
    [∀ y, FiniteDimensional F (B y)] (L : V →ₗ[F] (∀ y, B y)) :
    finrank F (range L) ≤
      ∑ y, finrank F (range ((LinearMap.proj y).comp L)) := by
  let A (y : Y) := (LinearMap.proj y).comp L
  let sub : range L →ₗ[F] (∀ y, range (A y)) :=
    LinearMap.pi fun y => ((LinearMap.proj y).comp (range L).subtype).codRestrict
      (range (A y)) fun x => by
        obtain ⟨v,u,rfl⟩ := x
        exact ⟨u,rfl⟩
  have hi : Function.Injective sub := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi_fintype] at hb
  exact hb

end


variable {F : Type} [Field F] {I O K : Type}
  [Fintype I] [Fintype O] [Fintype K]

/-- Each column loses its own weight from the common cutoff. -/
abbrev Columns (F : Type) [Field F] (H : ℕ) (w : O → ℕ) :=
  (o : O) → degreeLT F (H - w o)

theorem count (F : Type) [Field F] (H : ℕ) (w : O → ℕ)
    (hw : ∀ o, w o ≤ H) :
    finrank F (Columns F H w) + ∑ o, w o = Fintype.card O * H := by
  rw [finrank_pi_fintype, ← sum_add_distrib]
  have he (o : O) : finrank F (degreeLT F (H - w o)) + w o = H := by
    rw [(degreeLTEquiv F _).finrank_eq, finrank_fin_fun, Nat.sub_add_cancel (hw o)]
  simp only [he, sum_const, card_univ, smul_eq_mul]

variable [DecidableEq F] (s : Finset F) (marks : I → Finset F) (q : F → ℕ)
    (H : ℕ) (w : O → ℕ) (w' : K → ℕ)
    (E : Columns F H w →ₗ[F] (I → degreeLT F H))
    (M : Columns F H w' →ₗ[F] Columns F H w)

/-- Project the global evaluation onto the marked Taylor coordinates
at a single site. -/
noncomputable def atSite (y : ↥s) :=
  (LinearMap.proj y).comp ((jets s q marks H).comp E)

/-- The signed comparison using arbitrary global column weights. -/
theorem signed (hH : ∑ y ∈ s, q y ≤ H)
    (hw : ∀ o, w o ≤ H) (hw' : ∀ k, w' k ≤ H)
    (hcard : Fintype.card O = Fintype.card I + Fintype.card K)
    (hk : ker E ≤ range M) (R R' : F → ℕ)
    (hlocal : ∀ y : ↥s, finrank F (range (atSite s marks q H w E y)) +
      R' y.val ≤ R y.val) :
    (∑ y ∈ s, multiplicity univ marks y * q y) + (∑ y ∈ s, R' y) + (∑ k, w' k)
      ≤ (∑ o, w o) + ∑ y ∈ s, R y := by
  have hj := projection E M (jets s q marks H) hk (jets_surjective s q marks H hH)
  have hc : finrank F (I → degreeLT F H) = Fintype.card I * H := by
    rw [finrank_pi_fintype]
    simp [(degreeLTEquiv F H).finrank_eq]
  rw [finrank_target, hc] at hj
  have he := sum_ranges ((jets s q marks H).comp E)
  have hb := sum_le_sum (s := univ) (fun y _ => hlocal y)
  rw [sum_add_distrib] at hb
  have hl : finrank F (range ((jets s q marks H).comp E)) + (∑ y ∈ s, R' y)
      ≤ ∑ y ∈ s, R y := by
    rw [← sum_attach s R', ← sum_attach s R]
    exact (Nat.add_le_add_right he _).trans hb
  have ho := count F H w hw
  rw [hcard, add_mul] at ho
  have hi := count F H w' hw'
  omega

/-- The dimension obstruction gives a concrete section outside the
image of multiplication. The local costs can be rational upper
bounds, for example supporting-line bounds on rank differences. -/
theorem escape (hH : ∑ y ∈ s, q y ≤ H)
    (hw : ∀ o, w o ≤ H) (hw' : ∀ k, w' k ≤ H)
    (hcard : Fintype.card O = Fintype.card I + Fintype.card K)
    (loss : F → ℚ)
    (hlocal : ∀ y : ↥s, (finrank F (range (atSite s marks q H w E y)) : ℚ) ≤ loss y.val)
    (hlt : (∑ o, (w o : ℚ)) - ∑ k, (w' k : ℚ) <
      ∑ y ∈ s, ((multiplicity univ marks y : ℚ) * q y - loss y)) :
    ∃ v, E v = 0 ∧ v ∉ range M := by
  by_contra! hall
  have hk : ker E ≤ range M := fun v hv => hall v (mem_ker.mp hv)
  let r (y : F) := if hy : y ∈ s then finrank F (range (atSite s marks q H w E ⟨y, hy⟩)) else 0
  have hr (y : ↥s) : r y.val = finrank F (range (atSite s marks q H w E y)) := by
    simp [r, y.property]
  have h := signed s marks q H w w' E M hH hw hw' hcard hk r (fun _ => 0)
    (fun y => by rw [hr, add_zero])
  simp only [sum_const_zero, add_zero] at h
  have hc := (Nat.cast_le (α := ℚ)).mpr h
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hc
  have hs : (∑ y ∈ s, (r y : ℚ)) ≤ ∑ y ∈ s, loss y := by
    refine sum_le_sum fun y hy => ?_
    have he := hr ⟨y, hy⟩
    change r y = _ at he
    rw [he]
    exact hlocal ⟨y,hy⟩
  rw [sum_sub_distrib] at hlt
  linarith only [hs, hc, hlt]

/-- The two marked order estimates and the degree credit suffice for
a section. No local or global determinant estimate is assumed. -/
theorem two_marks (hH : ∑ y ∈ s, q y ≤ H)
    (hw : ∀ o, w o ≤ H) (hw' : ∀ k, w' k ≤ H)
    (hcard : Fintype.card O = Fintype.card I + Fintype.card K)
    (A : ℕ) (a g credit : F → ℚ) (R R' : ℚ → ℚ)
    (b θ η Q δ γ D lam J J' : ℚ)
    (hweight : (∑ o, (w o : ℚ)) - (∑ k, (w' k : ℚ)) ≤
      D * (J - J') - Fintype.card K * δ)
    (hne : s.Nonempty) (hsub : ∀ i, marks i ⊆ s) (hsize : ∀ i, (marks i).card = A)
    (ha : ∀ i, ∑ y ∈ marks i, a y ≤ Q)
    (hg : ∀ i, ∑ y ∈ marks i, g y ≤ δ + γ)
    (hη : 0 ≤ η) (hθη : η ≤ θ) (hK : (Fintype.card I : ℚ) * θ ≤ Fintype.card K)
    (hQ : D * lam ≤ Q)
    (hcredit : ∑ y ∈ s, credit y ≤ (s.card : ℚ) * (δ - Q))
    (hq : ∀ y ∈ s, (q y : ℚ) = cutoff b θ η (a y) (g y))
    (hrank : ∀ y : ↥s, (finrank F (range (atSite s marks q H w E y)) : ℚ) ≤
      R (q y.val) - R' (q y.val - g y.val))
    (hlocal : ∀ y ∈ s,
      0 < Fintype.card I * (b * A - η * γ) + (Fintype.card K - Fintype.card I * θ) *
        D * lam - D * (J - J') + (Fintype.card K - Fintype.card I * η) * credit y -
        (s.card : ℚ) * (R (q y) - R' (q y - g y))) :
    ∃ v, E v = 0 ∧ v ∉ range M := by
  apply escape s marks q H w w' E M hH hw hw' hcard (fun y => R (q y) - R' (q y - g y)) hrank
  have ht := determinant_budget_lt univ s marks A a g credit R R' (Fintype.card I)
    (Fintype.card K) b θ η Q δ γ D lam J J' hne (by simp)
    (fun i _ => hsub i) (fun i _ => hsize i) (fun i _ => ha i) (fun i _ => hg i)
    hη hθη hK hQ hcredit (fun y hy => by
      have he := hlocal y hy
      rw [hq y hy] at he
      exact he)
  apply (hweight.trans_lt ht).trans_eq
  refine sum_congr rfl fun y hy => ?_
  rw [hq y hy, sub_sub_eq_add_sub]
  ring

omit [Fintype O] in
/-- Derive a site bound before restricting to the global degree cutoff.
Only the free chart calculation uses all polynomial coefficients. -/
theorem site_loss (y : ↥s) {V U C C' : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    [AddCommGroup C] [Module F C] [FiniteDimensional F C]
    [AddCommGroup C'] [Module F C']
    (A : V →ₗ[F] C) (A' : U →ₗ[F] C') (mul : U →ₗ[F] V)
    (ev : V →ₗ[F] (↥(univ.filter fun i => y.val ∈ marks i) → Fin (q y.val) → F))
    (hi : range (atSite s marks q H w E y) ≤ range ev)
    (hf : ker A ≤ ker ev) (hs : ker (A.comp mul) ≤ ker A')
    (hv : ev.comp mul = 0) :
    (finrank F (range (atSite s marks q H w E y)) : ℚ) ≤
      finrank F (range A) - (finrank F (range A') : ℚ) := by
  rw [le_sub_iff_add_le]
  exact_mod_cast McaShiftedRank.shifted_rank_of_range_le A A' mul ev
    (atSite s marks q H w E y) hi hf hs hv

/-- The weight of a multiplier is charged on every inner column. -/
theorem cost (D δ : ℕ) (t : O → ℕ) (t' : K → ℕ) :
    (∑ o, ((D * t o : ℕ) : ℚ)) - (∑ k, ((δ + D * t' k : ℕ) : ℚ)) =
      D * ((∑ o, (t o : ℚ)) - ∑ k, (t' k : ℚ)) - Fintype.card K * (δ : ℚ) := by
  simp only [Nat.cast_mul, Nat.cast_add, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul]
  ring

#print axioms site_loss
#print axioms cost
#print axioms escape
#print axioms two_marks
#print axioms projection
#print axioms sum_ranges
#print axioms count
#print axioms signed
end ProximityGap.McaSignedDimension
