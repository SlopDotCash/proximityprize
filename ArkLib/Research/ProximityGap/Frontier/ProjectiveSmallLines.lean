/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SmallGraphLines
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Explicit universal projective chart for small full-line exclusions

The chart uses one indeterminate over an arbitrary field. For a nonzero
homogeneous vector (a,b,c), put D=a+Tb+T²c, N=b+T³c and map it to
(N/D,c/D). Distinct projective points have distinct first coordinates:
the coefficients 0, 2 and 3 of the cross product recover all three minors.
Every projective line becomes a nonvertical full graph line, in every
characteristic. No generic-element or finite-field size hypothesis is used.
-/
set_option autoImplicit false

namespace ProximityGap.ProjectiveSmallLines
noncomputable section
open scoped Classical
open Finset Polynomial
variable {I F : Type*} [DecidableEq I] [Field F] [DecidableEq F]

/-- Homogeneous representatives, with separation expressed by the three minors. -/
structure Sites (I F : Type*) [Field F] where
  point : I → Fin 3 → F
  nonzero : ∀ i, point i 0 ≠ 0 ∨ point i 1 ≠ 0 ∨ point i 2 ≠ 0
  separated : ∀ i j,
    point i 1 * point j 0 = point j 1 * point i 0 →
    point i 1 * point j 2 = point j 1 * point i 2 →
    point i 2 * point j 0 = point j 2 * point i 0 → i=j

/-- In three coordinates, nonzero means at least one coordinate is nonzero. -/
theorem coordinates_nonzero (v : Fin 3 → F) (hv : v ≠ 0) :
    v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
  by_contra! hn
  apply hv
  funext k
  fin_cases k <;> simp_all

/-- Equal projective minors imply proportionality, without a characteristic restriction. -/
theorem proportional_of_minors (v w : Fin 3 → F) (hw : w ≠ 0)
    (h01 : v 1*w 0=w 1*v 0) (h12 : v 1*w 2=w 1*v 2) (h20 : v 2*w 0=w 2*v 0) :
    ∃ a : F, a • w=v := by
  have hcross (k l : Fin 3) : v k*w l=v l*w k := by
    fin_cases k <;> fin_cases l <;> dsimp <;>
      first | ring | linear_combination h01 | linear_combination -h01
            | linear_combination h12 | linear_combination -h12
            | linear_combination h20 | linear_combination -h20
  have hn : ∃ k : Fin 3, w k ≠ 0 := by
    rcases coordinates_nonzero w hw with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨k,hk⟩ := hn
  refine ⟨v k/w k,?_⟩
  funext l
  change (v k/w k)*w l=v l
  calc
    _ = (v k*w l)/w k := by ring
    _ = (v l*w k)/w k := by rw [hcross]
    _ = v l := mul_div_cancel_right₀ _ hk

/-- Any injective family of Mathlib projective points supplies the concrete
homogeneous model; separation is proved, not assumed by the caller. -/
def ofProjective (points : I ↪ Projectivization F (Fin 3 → F)) : Sites I F where
  point i := (points i).rep
  nonzero i := coordinates_nonzero _ (points i).rep_ne_zero
  separated i j h01 h12 h20 := by
    apply points.injective
    have he := (Projectivization.mk_eq_mk_iff' F _ _ (points i).rep_ne_zero
      (points j).rep_ne_zero).mpr
        (proportional_of_minors _ _ (points j).rep_ne_zero h01 h12 h20)
    simpa only [Projectivization.mk_rep] using he

/-- The generic denominator is nonzero on every projective point. -/
def den (v : Fin 3 → F) : Polynomial F := C (v 0) + X*C (v 1) + X^2*C (v 2)

/-- A numerator whose cross coefficients detect all projective minors. -/
def num (v : Fin 3 → F) : Polynomial F := C (v 1) + X^3*C (v 2)

def rat (p : Polynomial F) : RatFunc F := algebraMap (Polynomial F) (RatFunc F) p

theorem rat_injective : Function.Injective (rat : Polynomial F → RatFunc F) :=
  RatFunc.algebraMap_injective F

theorem den_ne_zero (v : Fin 3 → F) (hv : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) : den v ≠ 0 := by
  intro he
  have h0 := congrArg (fun p : Polynomial F => p.coeff 0) he
  have h1 := congrArg (fun p : Polynomial F => p.coeff 1) he
  have h2 := congrArg (fun p : Polynomial F => p.coeff 2) he
  simp [den] at h0 h1 h2
  tauto

theorem rat_den_ne_zero (S : Sites I F) (i : I) : rat (den (S.point i)) ≠ 0 := by
  exact fun h => den_ne_zero _ (S.nonzero i) (rat_injective (by simpa [rat] using h))

/-- The first coordinate of the universal chart. -/
def abscissa (S : Sites I F) (i : I) : RatFunc F := rat (num (S.point i))/rat (den (S.point i))

/-- The second coordinate of the universal chart. -/
def ordinate (S : Sites I F) (i : I) : RatFunc F := rat (C (S.point i 2))/rat (den (S.point i))

theorem cross_identity (v w : Fin 3 → F) :
    num v*den w-num w*den v =
    C (v 1*w 0-w 1*v 0) + X^2*C (v 1*w 2-w 1*v 2) +
      X^3*C (v 2*w 0-w 2*v 0) + X^4*C (v 2*w 1-w 2*v 1) := by
  simp only [num,den,map_sub,map_mul]
  ring

/-- One indeterminate suffices to give all projective sites distinct abscissas. -/
theorem abscissa_injective (S : Sites I F) : Function.Injective (abscissa S) := by
  intro i j he
  have he' := (div_eq_div_iff (rat_den_ne_zero S i) (rat_den_ne_zero S j)).mp he
  have hp : num (S.point i)*den (S.point j)-num (S.point j)*den (S.point i)=0 := by
    apply rat_injective
    simpa [rat,map_sub,map_mul] using sub_eq_zero.mpr he'
  rw [cross_identity] at hp
  have h0 := congrArg (fun p : Polynomial F => p.coeff 0) hp
  have h2 := congrArg (fun p : Polynomial F => p.coeff 2) hp
  have h3 := congrArg (fun p : Polynomial F => p.coeff 3) hp
  norm_num only [coeff_add,coeff_C,coeff_mul_C,coeff_X_pow,coeff_zero] at h0 h2 h3
  simp only [ite_true,ite_false,zero_mul,one_mul,zero_add,add_zero] at h0 h2 h3
  exact S.separated i j (sub_eq_zero.mp h0) (sub_eq_zero.mp h2) (sub_eq_zero.mp h3)

/-- Distinct projective points as an injective evaluation domain. -/
def domain (S : Sites I F) : I ↪ RatFunc F := ⟨abscissa S,abscissa_injective S⟩

/-- Coefficient of the first graph coordinate after changing basis. -/
def slopePoly (a b : F) : Polynomial F := C b-X*C a

/-- Coefficient of the second coordinate, nonzero for every genuine line. -/
def lineDen (a b c : F) : Polynomial F := C c-X^2*C a-X^3*C b+X^4*C a

theorem lineDen_ne_zero (a b c : F) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : lineDen a b c ≠ 0 := by
  intro he
  have h0 := congrArg (fun p : Polynomial F => p.coeff 0) he
  have h3 := congrArg (fun p : Polynomial F => p.coeff 3) he
  have h4 := congrArg (fun p : Polynomial F => p.coeff 4) he
  simp [lineDen] at h0 h3 h4
  tauto

theorem line_identity (v : Fin 3 → F) (a b c : F) :
    C a*den v+slopePoly a b*num v+lineDen a b c*C (v 2) =
      C (a*v 0+b*v 1+c*v 2) := by
  simp only [den,num,slopePoly,lineDen,map_add,map_sub,map_mul]
  ring

/-- The original homogeneous linear equation is preserved exactly. -/
theorem chart_relation (S : Sites I F) (i : I) (a b c : F) :
    rat (lineDen a b c)*ordinate S i + rat (slopePoly a b)*abscissa S i + rat (C a) =
    rat (C (a*S.point i 0+b*S.point i 1+c*S.point i 2))/rat (den (S.point i)) := by
  have he : rat (C a)*rat (den (S.point i)) + rat (slopePoly a b)*rat (num (S.point i)) +
      rat (lineDen a b c)*rat (C (S.point i 2)) = rat (C (a*S.point i 0+b*S.point i 1+c*S.point i 2)) := by
    simpa only [rat,map_add,map_mul] using
      congrArg (rat : Polynomial F → RatFunc F) (line_identity (S.point i) a b c)
  have hn := rat_den_ne_zero S i
  dsimp only [ordinate,abscissa]
  apply (eq_div_iff hn).mpr
  calc
    _ = rat (lineDen a b c)*rat (C (S.point i 2)) +
        rat (slopePoly a b)*rat (num (S.point i)) + rat (C a)*rat (den (S.point i)) := by
      rw [add_mul,add_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn]
    _ = _ := by linear_combination he

/-- The full intersection with a projective line; the coefficient vector is nonzero. -/
def Full (S : Sites I F) (P K : Finset I) : Prop :=
  ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    ∀ i, i ∈ K ↔ i ∈ P ∧ a*S.point i 0+b*S.point i 1+c*S.point i 2=0

/-- Every full projective line becomes one full nonvertical graph line. -/
theorem full_graph (S : Sites I F) (P K : Finset I) (h : Full S P K) :
    FourteenGraphLines.Full (domain S) (ordinate S) P K := by
  obtain ⟨a,b,c,hn,hfull⟩ := h
  let R := rat (lineDen a b c)
  let U := rat (slopePoly a b)
  let A := rat (C a)
  have hR : R ≠ 0 := fun hz => lineDen_ne_zero a b c hn (rat_injective (by simpa [R,rat] using hz))
  refine ⟨-U/R,-A/R,?_⟩
  intro i
  rw [hfull i]
  apply and_congr_right
  intro hip
  have he := chart_relation S i a b c
  change R*ordinate S i+U*abscissa S i+A = _ at he
  have hc : a*S.point i 0+b*S.point i 1+c*S.point i 2=0 ↔
      R*ordinate S i+U*abscissa S i+A=0 := by
    rw [he,div_eq_zero_iff]
    have hnD := rat_den_ne_zero S i
    simp only [hnD,or_false]
    constructor
    · intro hz
      simp [hz,rat]
    · intro hz
      have hp : C (a*S.point i 0+b*S.point i 1+c*S.point i 2) = (0 : Polynomial F) :=
        rat_injective (by simpa [rat] using hz)
      exact C_eq_zero.mp hp
  rw [hc]
  change R*ordinate S i+U*abscissa S i+A=0 ↔ ordinate S i=(-U/R)*abscissa S i+(-A/R)
  field_simp
  constructor <;> intro hz <;> linear_combination hz

/-- Base-field characteristic exclusions are preserved in the chart field. -/
theorem nat_ne_zero (n : ℕ) (hn : (n : F) ≠ 0) : (n : RatFunc F) ≠ 0 := by
  let f : F →+* RatFunc F := (algebraMap (Polynomial F) (RatFunc F)).comp C
  simpa only [map_natCast,map_zero] using f.injective.ne hn

/-- Universal thirteen-site projective exclusion. Full lines of other sizes are allowed. -/
theorem thirteen_bound (S : Sites I F) (P : Finset I) (L : Finset (Finset I))
    (hP : P.card=13) (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full S P K)
    (h3 : (3 : F) ≠ 0) : L.card ≤ 10 :=
  SmallGraphLines.at_most_ten (domain S) (ordinate S) P L hP hs
    (fun K hk => full_graph S P K (hf K hk)) (nat_ne_zero 3 h3)

/-- Universal fourteen-site projective exclusion, including its full chart. -/
theorem fourteen_bound (S : Sites I F) (P : Finset I) (L : Finset (Finset I))
    (hP : P.card=14) (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full S P K)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : L.card ≤ 12 :=
  FourteenGraphLines.at_most_twelve (domain S) (ordinate S) P L hP hs
    (fun K hk => full_graph S P K (hf K hk)) (nat_ne_zero 2 h2) (nat_ne_zero 3 h3)

/-- Universal sixteen-site projective exclusion in characteristic zero or above seven. -/
theorem sixteen_bound (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p)
    (S : Sites I F) (P : Finset I) (L : Finset (Finset I))
    (hP : P.card=16) (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full S P K) : L.card ≤ 17 :=
  SmallGraphLines.at_most_seventeen (domain S) (ordinate S) P L hP hs
    (fun K hk => full_graph S P K (hf K hk))
    (fun n hn hn8 => nat_ne_zero n (FourPointDifferences.small_casts_ne_zero p hp n hn hn8))

/-- The sixteen-site intersection price for actual projective full lines. -/
theorem sixteen_pair_bound (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p)
    (S : Sites I F) (P : Finset I) (L : Finset (Finset I))
    (hP : P.card=16) (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full S P K)
    (hcover : ∀ i ∈ P, 1 ≤ FourLineHighSites.degree L i) :
    (SmallFourLineIncidence.intersectingPairs L).card / 2 ≤ 2*(4*L.card-P.card)+12 :=
  SmallGraphLines.intersecting_pairs_bound (domain S) (ordinate S) P L hP hs
    (fun K hk => full_graph S P K (hf K hk)) hcover
    (fun n hn hn8 => nat_ne_zero n (FourPointDifferences.small_casts_ne_zero p hp n hn hn8))

/-- Universal twelve-site dual exclusion, proved without a duality assumption. -/
theorem twelve_no_three_line (S : Sites I F) (P : Finset I) (L : Finset (Finset I))
    (hP : P.card=12) (hL : L.card=9) (hs : ∀ K ∈ L, K.card=4)
    (hf : ∀ K ∈ L, Full S P K) (h3 : (3 : F) ≠ 0)
    (K : Finset I) (hK : K.card=3) (hfull : Full S P K) : False :=
  SmallGraphLines.twelve_no_three_line (domain S) (ordinate S) P L hP hL hs
    (fun K hk => full_graph S P K (hf K hk)) (nat_ne_zero 3 h3) K hK
    (full_graph S P K hfull)

end
end ProximityGap.ProjectiveSmallLines
