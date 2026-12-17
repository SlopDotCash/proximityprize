import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Ring.Aut

/-!
# Rank amplification under commuting semilinear shifts

The rank is the dimension over the coefficient field, including when the shifts
act nontrivially on that field. No rank inequality is an assumption.
-/

namespace ArkLib.ProximityGap.PrizeGaloisRank

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open Module Submodule
open scoped BigOperators Pointwise

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Semilinear equivalences preserve the dimension of a span. -/
theorem finrank_span_image (σ : K ≃+* K) (e : LinearEquiv (σ : K →+* K) (σ' := (σ.symm : K →+* K)) V V) (s : Set V) :
    finrank K (span K (e '' s)) = finrank K (span K s) := by
  change finrank K (span K (e.toLinearMap '' s)) = _
  rw [Submodule.span_image e.toLinearMap]
  let f := e.submoduleMap (span K s)
  exact (congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv σ f.toAddEquiv σ.bijective
      (fun c x => f.map_smulₛₗ c x))).symm

/-- A finite sum of subspaces has dimension at most the sum of dimensions. -/
theorem finrank_finset_sup_le {J : Type*} (s : Finset J) (U : J → Submodule K V) :
    finrank K ↥(s.sup U) ≤ ∑ j ∈ s, finrank K (U j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U j) (s.sup U)
    omega

/-- The span of all rows with a label in `A`. Labels are retained even when rows coincide. -/
def orbitSpace {G I : Type*} (w : G → I → V) (A : Set G) : Submodule K V :=
  span K (Set.range (fun x : ↥(A : Set G) × I => w x.1 x.2))

variable {G I : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
  (σ : G → K ≃+* K) (T : ∀ g, LinearEquiv (σ g : K →+* K) (σ' := ((σ g).symm : K →+* K)) V V) (w : G → I → V)
  (hw : ∀ g h i, T g (w h i) = w (g * h) i)

include σ T hw

/-- Uniformly shifting a basis and counting its surviving labels proves the
lower bound for every subset of a finite group; commutativity is unnecessary. -/
theorem orbit_rank_density (A : Finset G) :
    A.card * finrank K (orbitSpace (K := K) w Set.univ) ≤
      Fintype.card G * finrank K (orbitSpace (K := K) w (A : Set G)) := by
  classical
  obtain ⟨J, b, hb, hspan, hli⟩ := exists_linearIndependent' K
    (fun x : ↥(Set.univ : Set G) × I => w x.1 x.2)
  let : Fintype J := Fintype.ofInjective b hb
  let v : J → V := fun j => w (b j).1 (b j).2
  have hr : finrank K (orbitSpace (K := K) w Set.univ) = Fintype.card J := by
    rw [orbitSpace, ← hspan, finrank_span_eq_card hli]
  let S (g : G) : Finset J := Finset.univ.filter (fun j => g * (b j).1.val ∈ A)
  have hbound (g : G) : (S g).card ≤ finrank K (orbitSpace (K := K) w (A : Set G)) := by
    have hind : LinearIndependent K (fun j : S g => v j) :=
      hli.comp (fun j : S g => j.val) Subtype.val_injective
    have hd := finrank_span_eq_card hind
    have hinc : span K ((T g) '' Set.range (fun j : S g => v j)) ≤
        orbitSpace (K := K) w (A : Set G) := by
      apply span_le.mpr
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      apply subset_span
      refine ⟨(⟨g * (b j).1.val, ?_⟩, (b j).2), ?_⟩
      · exact (Finset.mem_filter.mp j.property).2
      · exact (hw g (b j).1 (b j).2).symm
    have hm := Submodule.finrank_mono hinc
    rw [finrank_span_image (σ g) (T g), hd, Fintype.card_coe] at hm
    exact hm
  have hcount (j : J) : ∑ g : G, (if g * (b j).1.val ∈ A then 1 else 0 : ℕ) =
      A.card := by
    have h := Equiv.sum_comp (Equiv.mulRight (b j).1.val)
      (fun g : G => if g ∈ A then 1 else 0 : G → ℕ)
    calc
      _ = ∑ g : G, (if g ∈ A then 1 else 0 : ℕ) := h
      _ = A.card := by simp
  have htotal : ∑ g : G, (S g).card = Fintype.card J * A.card := by
    simp only [S, Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [hcount]
    simp
  have hsum := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset G)) => hbound g)
  rw [htotal] at hsum
  simpa [hr, Nat.mul_comm] using hsum

omit [Fintype G] in
/-- Commuting shifts give the mixed product bound. -/
theorem orbit_rank_product (hcomm : ∀ a b : G, a * b = b * a) (A B : Finset G) :
    finrank K (orbitSpace (K := K) w (↑(A * B) : Set G)) ≤
      finrank K (orbitSpace (K := K) w (A : Set G)) *
        finrank K (orbitSpace (K := K) w (B : Set G)) := by
  classical
  obtain ⟨J, b, hb, hspan, hli⟩ := exists_linearIndependent' K
    (fun x : ↥(A : Set G) × I => w x.1 x.2)
  let : Fintype J := Fintype.ofInjective b hb
  let v : J → V := fun j => w (b j).1 (b j).2
  have hr : finrank K (orbitSpace (K := K) w (A : Set G)) = Fintype.card J := by
    rw [orbitSpace, ← hspan, finrank_span_eq_card hli]
  let U (j : J) : Submodule K V :=
    span K (Set.range (fun t : B => T t (v j)))
  have hdim (j : J) : finrank K (U j) ≤
      finrank K (orbitSpace (K := K) w (B : Set G)) := by
    have hinc : U j ≤ span K ((T (b j).1) ''
        Set.range (fun x : ↥(B : Set G) × I => w x.1 x.2)) := by
      apply span_le.mpr
      rintro _ ⟨t, rfl⟩
      apply subset_span
      refine ⟨w t (b j).2, ⟨(t, (b j).2), rfl⟩, ?_⟩
      change T (b j).1 (w t (b j).2) = T t (w (b j).1 (b j).2)
      rw [hw, hw, hcomm]
    have h := Submodule.finrank_mono hinc
    rw [finrank_span_image] at h
    exact h
  have hcover : orbitSpace (K := K) w (↑(A * B) : Set G) ≤ Finset.univ.sup U := by
    apply span_le.mpr
    rintro _ ⟨⟨g, i⟩, rfl⟩
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.mem_mul.mp g.property
    have hbase : w a i ∈ span K (Set.range v) := by
      change w a i ∈ span K (Set.range ((fun x : ↥(A : Set G) × I => w x.1 x.2) ∘ b))
      rw [hspan]
      exact subset_span ⟨(⟨a, ha⟩, i), rfl⟩
    have hmem := Submodule.apply_mem_span_image_of_mem_span (T c).toLinearMap hbase
    have hle : span K ((T c).toLinearMap '' Set.range v) ≤ Finset.univ.sup U := by
      apply span_le.mpr
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      apply (Finset.le_sup (f := U) (Finset.mem_univ j))
      exact subset_span ⟨⟨c, hc⟩, rfl⟩
    have h := hle hmem
    change T c (w a i) ∈ Finset.univ.sup U at h
    rw [hw, hcomm c a, hac] at h
    exact h
  calc
    _ ≤ finrank K ↥(Finset.univ.sup U) := Submodule.finrank_mono hcover
    _ ≤ ∑ j : J, finrank K (U j) := finrank_finset_sup_le Finset.univ U
    _ ≤ ∑ _j : J, finrank K (orbitSpace (K := K) w (B : Set G)) :=
      Finset.sum_le_sum (fun j _ => hdim j)
    _ = _ := by simp [hr]

/-- Both rank bounds combined, for two possibly different sets of shifts. -/
theorem orbit_rank_amplification (hcomm : ∀ a b : G, a * b = b * a) (A B : Finset G) :
    (A * B).card * finrank K (orbitSpace (K := K) w Set.univ) ≤
      Fintype.card G * (finrank K (orbitSpace (K := K) w (A : Set G)) *
        finrank K (orbitSpace (K := K) w (B : Set G))) := by
  exact (orbit_rank_density σ T w hw (A * B)).trans
    (Nat.mul_le_mul_left _ (orbit_rank_product σ T w hw hcomm A B))

/-- The square-rank form used immediately before equation (5). -/
theorem orbit_rank_square (hcomm : ∀ a b : G, a * b = b * a) (A : Finset G) :
    (A * A).card * finrank K (orbitSpace (K := K) w Set.univ) ≤
      Fintype.card G * finrank K (orbitSpace (K := K) w (A : Set G)) ^ 2 := by
  simpa [pow_two] using orbit_rank_amplification σ T w hw hcomm A A

omit σ T w hw in
/-- Applying a field automorphism coordinatewise is semilinear, not generally linear. -/
def coordinateShift {D : Type*} (e : K ≃+* K) :
    LinearEquiv (e : K →+* K) (σ' := (e.symm : K →+* K)) (D → K) (D → K) where
  toFun v j := e (v j)
  invFun v j := e.symm (v j)
  map_add' x y := by ext j; exact e.map_add (x j) (y j)
  map_smul' c x := by ext j; exact e.map_mul c (x j)
  left_inv x := by ext j; exact e.symm_apply_apply (x j)
  right_inv x := by ext j; exact e.apply_symm_apply (x j)

omit σ T w hw in
/-- A directly usable field-automorphism specialization. The homomorphism may
have a kernel, and rows may coincide or vanish. -/
theorem galois_orbit_rank_square {H D : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] [Fintype D] (ρ : H →* RingAut K) (E : I → D → K) (A : Finset H) :
    (A * A).card * finrank K (orbitSpace (K := K)
      (fun g i j => ρ g (E i j)) Set.univ) ≤
      Fintype.card H * finrank K (orbitSpace (K := K)
        (fun g i j => ρ g (E i j)) (A : Set H)) ^ 2 := by
  apply orbit_rank_square (fun g => ρ g) (fun g => coordinateShift (ρ g))
    (fun g i j => ρ g (E i j)) _ (fun a b => mul_comm a b) A
  intro g h i
  ext j
  change ρ g (ρ h (E i j)) = ρ (g * h) (E i j)
  rw [map_mul]
  rfl

#print axioms finrank_span_image
#print axioms orbit_rank_density
#print axioms orbit_rank_product
#print axioms orbit_rank_amplification
#print axioms orbit_rank_square
#print axioms galois_orbit_rank_square

end ArkLib.ProximityGap.PrizeGaloisRank
