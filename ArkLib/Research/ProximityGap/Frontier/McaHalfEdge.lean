import ArkLib.Research.ProximityGap.Frontier.McaFiveRows

/-! # Index five with shortest length two

Keep the WC column. The coordinates h and w in one block of letter degree
N = s + 2 are coefficients of H and U M at the SAME exponent pair (a,s).
Here H = [WC]f and M = [vW²]f + 2[v²C]f. -/

set_option autoImplicit false
namespace McaHalfEdge
open McaFiveRows

/-- The first three lines recover WC. The others recover UM and its mixtures. -/
abbrev Identities {R : Type*} [CommRing R] (d : ℕ) (r : ℕ → ℕ → ℕ → R)
    (h w : R) : Prop :=
  let A := r 0 0 0
  let B := r 1 0 0
  let C := r 0 1 0
  let D := r 0 0 1
  let E := r 1 1 0
  let F := r 3 0 0
  let G := r 0 2 0
  let L := r 1 0 1
  (d ≤ 0 → h = 3 * B - 5 * A - 2 * C + E) ∧
  (d ≤ 1 → h = 10 * A - 4 * D + E + G + L) ∧
  (h = E + 2 * G + L + r 0 1 1) ∧
  (w = 3 * F + 4 * r 2 1 0 + r 1 2 0 + 2 * r 2 0 1) ∧
  (d ≤ 0 → w = 15 * A + 2 * C + r 2 0 0 - 3 * B) ∧
  (d ≤ 1 → w + 2 * h = 3 * B - 20 * A + 5 * D - 2 * C + 2 * E + F) ∧
  (d ≤ 2 → w + 4 * h = 15 * A - 9 * D + 4 * G - B + 5 * L +
    4 * E + 2 * r 2 1 0 + 3 * F + r 4 0 0)

/-- The integer coefficient calculation includes (0,1,1). -/
theorem column (c : Col) (hc : index c ≤ 5) :
    Identities (5 - index c) (row c) (delta (0,1,1) c)
      (delta (1,2,0) c + 2 * delta (2,0,1) c) := by
  have table : ∀ i : Fin 6, ∀ j : Fin 3, ∀ l : Fin 2,
      let t : Col := (i.val, j.val, l.val)
      index t ≤ 5 → Identities (5 - index t) (row t) (delta (0,1,1) t)
        (delta (1,2,0) t + 2 * delta (2,0,1) t) := by
    decide +kernel
  obtain ⟨i,j,l⟩ := c
  have hi : i + 2 * j + 3 * l ≤ 5 := hc
  exact table ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨l, by omega⟩ hc

/-- Repetitions and arbitrary omissions are allowed. -/
structure Block (ι R : Type*) (a : ℕ) where
  S : Finset ι
  col : ι → Col
  coeff : ι → R
  ok : ∀ i ∈ S, index (col i) ≤ 5 ∧ 5 ≤ index (col i) + a

/-- Chart conditions with the factor U already included in w. -/
structure Chart {R : Type*} [CommRing R] (g a s : ℕ) (h w : R) : Prop where
  support : (h = 0 ∧ w = 0) ∨ g ≤ a + s + min a 2
  edge : 2 * a + s = g → w + (2 : R) * a * h = 0

namespace Block

variable {ι R : Type*} [CommRing R] {a g s : ℕ} (B : Block ι R a)

def coord (t : Col) : R := ∑ i ∈ B.S, (delta t (B.col i) : R) * B.coeff i

def out (u v r : ℕ) : R := ∑ i ∈ B.S, (row (B.col i) u v r : R) * B.coeff i

def h : R := B.coord (0,1,1)

def w : R := B.coord (1,2,0) + 2 * B.coord (2,0,1)

/-- Transfer integer identities by linearity over every commutative ring. -/
theorem identities : Identities a B.out B.h B.w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro ha
    simp only [h, w, coord, out, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hv, hl⟩ := B.ok i hi
    obtain ⟨e1,e2,e3,e4,e5,e6,e7⟩ := column _ hv
  on_goal 1 => have e := e1 (by omega)
  on_goal 2 => have e := e2 (by omega)
  on_goal 3 => have e := e3
  on_goal 4 => have e := e4
  on_goal 5 => have e := e5 (by omega)
  on_goal 6 => have e := e6 (by omega)
  on_goal 7 => have e := e7 (by omega)
  all_goals
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, add_mul,
      sub_mul, mul_assoc] using congrArg (fun z : ℤ => (z : R) * B.coeff i) e

/-- Outside exponent a + s - 3, expressed without truncated subtraction. -/
def Low (g s : ℕ) : Prop :=
  ∀ u v r : ℕ, a + s + (u + 2 * v + 3 * r) < g + 3 → B.out u v r = 0

/-- All three edge equations, including the s = 0 boundary. -/
theorem mix (low : B.Low g s) (ha : a ≤ 2) (hs : 2 * a + s ≤ g) :
    B.w + (2 : R) * a * B.h = 0 := by
  obtain ⟨_, _, _, _, m0, m1, m2⟩ := B.identities
  unfold Low at low
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with e | e | e
  · simp (disch := omega) [e, m0 (by omega), low]
  · simp (disch := omega) [e, m1 (by omega), low]
  · have two : (2 : R) * (2 : R) = 4 := by ring
    simp (disch := omega) [e, two, m2 ha, low]

/-- Joint support for H and UM with recovery digits 012222. -/
theorem recover (low : B.Low g s) (above : a + s + min a 2 < g) :
    B.h = 0 ∧ B.w = 0 := by
  obtain ⟨h0, h1, h5, w5, _⟩ := B.identities
  have rows := low
  unfold Low at rows
  by_cases ha : a ≤ 1
  · have hh : B.h = 0 := by
      by_cases hz : a = 0
      · rw [h0 hz.le]
        simp (disch := omega) [rows]
      rw [h1 ha]
      simp (disch := omega) [rows]
    exact ⟨hh, by simpa only [hh, mul_zero, add_zero] using B.mix low (by omega) (by omega)⟩
  rw [h5, w5]
  simp (disch := omega) [rows]

theorem chart (low : B.Low g s) : Chart g a s B.h B.w := by
  by_cases hlt : a + s + min a 2 < g
  · obtain ⟨hh, hw⟩ := B.recover low hlt
    exact ⟨Or.inl ⟨hh, hw⟩, fun _ => by rw [hh, hw, mul_zero, add_zero]⟩
  exact ⟨Or.inr (by omega), fun he => B.mix low (by omega) he.le⟩

end Block

end McaHalfEdge

namespace McaHalfEdge

section Coefficients
variable {R : Type*} [CommRing R] {g a s b d q : ℕ} {h w : R}

/-- Low coefficients of UM - U H' + g H vanish, in doubled weights. -/
theorem cancel (C : Chart g a s h w) (low : 2 * a + s ≤ g) :
    w - (s : R) * h + (g : R) * h = 0 := by
  rcases C.support with ⟨rfl, rfl⟩ | hs
  · ring
  have e : 2 * a + s = g := by omega
  rw [← e]
  push_cast
  convert C.edge e using 1
  ring

/-- At a tight site the leading coefficient of U(M - H') is nonzero
provided the image of g and H[0,g] are nonzero and have nonzero product. -/
theorem leading (C : Chart g 0 g h w) (hne : (g : R) * h ≠ 0) :
    w - (g : R) * h ≠ 0 := by
  have hw : w = 0 := by simpa using C.edge (by omega)
  simpa [hw] using hne

/-- When U has weight b/d in [0,1], either endpoint of the lower
envelope can be active. Move all subtractions across inequalities. -/
private theorem ordinary {g a s b d q : ℕ} (hbd : b ≤ d)
    (hs : g ≤ a + s + min a 2)
    (h₀ : q + b ≤ g * b) (h₂ : q + 5 * b ≤ 2 * d + g * b) :
    q + b ≤ a * d + s * b := by
  have he := Nat.mul_le_mul_right b hs
  simp only [Nat.add_mul] at he
  by_cases ha : a ≤ 1
  · rw [min_eq_left (by omega : a ≤ 2)] at he
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
      simp only [zero_mul, one_mul] at * <;> omega
  rw [min_eq_right (by omega : 2 ≤ a)] at he
  have hr := Nat.mul_le_mul_left (a - 2) hbd
  rw [Nat.sub_mul, Nat.sub_mul] at hr
  have hd := Nat.mul_le_mul_right d (by omega : 2 ≤ a)
  omega

/-- q is measured in 1/d units after dividing by U. The first alternative
gives the extra half unit even for a non-reduced presentation of 1/2. -/
def Allowed (g d b q : ℕ) : Prop :=
  (2 * b = d ∧ q ≤ g * b) ∨ (q + b ≤ g * b ∧ q + 5 * b ≤ 2 * d + g * b)

/-- A single coefficient statement for both the ordinary and improved estimates. -/
theorem cancel_below (C : Chart g a s h w) (hbd : b ≤ d)
    (hq : Allowed g d b q) (low : a * d + s * b < q + b) :
    w - (s : R) * h + (g : R) * h = 0 := by
  rcases hq with ⟨rfl,hq⟩ | ⟨h₀,h₂⟩
  · apply cancel C
    by_contra! hgt
    have hh := Nat.mul_le_mul_right b (show g + 1 ≤ 2 * a + s by omega)
    rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc, Nat.mul_comm 2 (a * b),
      Nat.mul_assoc, Nat.mul_comm b 2] at hh
    omega
  rcases C.support with ⟨rfl, rfl⟩ | hs
  · ring
  exact False.elim (low.not_ge (ordinary hbd hs h₀ h₂))

end Coefficients

open Polynomial McaSimpleCancellation

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

private theorem nat_le (v : Valuation K Γ) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero, v.map_zero]; exact zero_le
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih (le_of_eq v.map_one)

/-- Valuation gain at a root, with the value of V supplied by its expansion. -/
theorem root_bound (v : Valuation K Γ) {ρ : Γ} (hp : 0 < ρ) (hle : ρ ≤ 1)
    {T U V : K} {g d b q : ℕ} (hbd : b ≤ d) (hq : Allowed g d b q)
    (ht : v T = ρ ^ d) (hu : v U = ρ ^ b)
    (S : Finset (ℕ × ℕ)) (h w : ℕ × ℕ → K)
    (hc : ∀ i ∈ S, Chart g i.1 i.2 (h i) (w i))
    (hi : ∀ i ∈ S, v (h i) ≤ 1 ∧ v (w i) ≤ 1)
    (root : ∑ i ∈ S, h i * (T ^ i.1 * U ^ i.2) = 0)
    (ev : U * V = ∑ i ∈ S, (w i - (i.2 : K) * h i) * (T ^ i.1 * U ^ i.2)) :
    v V ≤ ρ ^ q := by
  apply (mul_le_mul_iff_right₀ (pow_pos hp b)).mp
  rw [← pow_add, ← hu, ← v.map_mul]
  have eq : U * V = ∑ i ∈ S,
      (w i - (i.2 : K) * h i + (g : K) * h i) * (T ^ i.1 * U ^ i.2) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc (g : K), ← Finset.mul_sum,
      root, mul_zero, add_zero]
    exact ev
  rw [eq]
  apply v.map_sum_le
  intro i hmem
  by_cases low : i.1 * d + i.2 * b < q + b
  · rw [cancel_below (hc i hmem) hbd hq low, zero_mul, v.map_zero]
    exact zero_le
  obtain ⟨hh, hw⟩ := hi i hmem
  have mul {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le hx).trans hy
  have unit := v.map_add_le (v.map_sub_le hw (mul (nat_le v i.2) hh))
    (mul (nat_le v g) hh)
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow, ht, hu, ← pow_mul, ← pow_mul, ← pow_add]
  exact (mul_le_of_le_one_left zero_le unit).trans
    (pow_le_pow_of_le_one hp.le hle (by rw [Nat.mul_comm d, Nat.mul_comm b]; omega))

/-- Evaluate the actual polynomial derivative in the ordinate. -/
theorem polynomial_bound (v : Valuation K Γ) {ρ : Γ} (hp : 0 < ρ) (hle : ρ ≤ 1)
    {T U : K} {g d b q : ℕ} (hbd : b ≤ d) (hq : Allowed g d b q)
    (ht : v T = ρ ^ d) (hu : v U = ρ ^ b)
    (S : Finset (ℕ × ℕ)) (h w : ℕ × ℕ → K)
    (hc : ∀ i ∈ S, Chart g i.1 i.2 (h i) (w i))
    (hi : ∀ i ∈ S, v (h i) ≤ 1 ∧ v (w i) ≤ 1)
    (M : K[X]) (hM : X * M = expandAt T S w) (root : (expandAt T S h).eval U = 0) :
    v ((M - derivative (expandAt T S h)).eval U) ≤ ρ ^ q := by
  apply root_bound v hp hle hbd hq ht hu S h w hc hi
  · simpa only [expandAt, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_assoc] using root
  have wm := congrArg (Polynomial.eval U) hM
  simp only [expandAt, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at wm
  rw [eval_sub, mul_sub, wm]
  simp only [expandAt, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
    eval_mul, eval_pow, eval_C, eval_X, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a,s⟩ _
  cases s <;> simp [pow_succ] <;> ring

end McaHalfEdge

namespace McaHalfEdge
open Polynomial McaSimpleCancellation McaFiveRows

/-- Finite packet of dehomogenized blocks. The length guard ensures no
length-three coordinate survives when N = 2. -/
structure Packet (ι K : Type*) where
  S : Finset (ℕ × ℕ)
  B : ∀ i : ℕ × ℕ, Block ι K i.1
  fits : ∀ i ∈ S, ∀ j ∈ (B i).S,
    let c := (B i).col j
    c.1 + c.2.1 + c.2.2 ≤ i.2 + 2

namespace Packet
variable {ι K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (P : Packet ι K) {g : ℕ}

def h (i : ℕ × ℕ) := (P.B i).h
def w (i : ℕ × ℕ) := (P.B i).w

def Low (g : ℕ) := ∀ i ∈ P.S, (P.B i).Low g i.2

noncomputable def H (T : K) := expandAt T P.S P.h
noncomputable def M (T : K) : K[X] :=
  ∑ i ∈ P.S, C (P.w i * T ^ i.1) * X ^ (i.2 - 1)

noncomputable def V (T : K) : K[X] := P.M T - derivative (P.H T)

/-- A missing length-three column contributes zero, even in characteristic two. -/
theorem w_zero {i : ℕ × ℕ} (hi : i ∈ P.S) (hz : i.2 = 0) : P.w i = 0 := by
  have van (t : Col) (ht : t.1 + t.2.1 + t.2.2 = 3) : (P.B i).coord t = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hne : (P.B i).col j ≠ t := by
      intro he
      have hlen := P.fits i hi j hj
      dsimp only at hlen
      rw [he, ht, hz] at hlen
      omega
    simp [delta, hne]
  unfold w Block.w
  rw [van _ rfl, van _ rfl, mul_zero, add_zero]

/-- The companion polynomial has exactly the desired shifted coefficient sum. -/
theorem mul_M (T : K) : X * P.M T = expandAt T P.S P.w := by
  unfold M expandAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases hz : i.2 = 0
  · simp [P.w_zero hi hz]
  rw [mul_comm X, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i.2)]

/-- All the analytic inputs apart from the valuation and root are bounds on
the two actual coordinates and vanishing of low row sums. -/
theorem bound (v : Valuation K Γ) {ρ : Γ} (hp : 0 < ρ) (hle : ρ ≤ 1)
    {T U : K} {d b q : ℕ} (hbd : b ≤ d) (hq : Allowed g d b q)
    (ht : v T = ρ ^ d) (hu : v U = ρ ^ b)
    (low : P.Low g) (hi : ∀ i ∈ P.S, v (P.h i) ≤ 1 ∧ v (P.w i) ≤ 1)
    (root : (P.H T).eval U = 0) :
    v ((P.V T).eval U) ≤ ρ ^ q :=
  polynomial_bound v hp hle hbd hq ht hu P.S P.h P.w
    (fun i hmem => (P.B i).chart (low i hmem)) hi (P.M T) (P.mul_M T) root

/-- With v(T) = ρ² and v(U) = ρ, the gain after dividing by U is
from exponent g - 1 to exponent g. No multiplicity assumption is needed. -/
theorem half (v : Valuation K Γ) {ρ : Γ} (hp : 0 < ρ) (hle : ρ ≤ 1)
    {T U : K} (ht : v T = ρ ^ 2) (hu : v U = ρ)
    (low : P.Low g) (hi : ∀ i ∈ P.S, v (P.h i) ≤ 1 ∧ v (P.w i) ≤ 1)
    (root : (P.H T).eval U = 0) :
    v ((P.V T).eval U) ≤ ρ ^ g :=
  P.bound v hp hle (b := 1) (by omega : 1 ≤ 2) (Or.inl ⟨rfl, by simp⟩)
    ht (by simpa only [pow_one] using hu) low hi root

private theorem at_zero (f : ℕ × ℕ → K) (hg : (0,g) ∈ P.S) :
    (expandAt 0 P.S f).coeff g = f (0,g) := by
  rw [expandAt, finsetSum_coeff, Finset.sum_eq_single_of_mem _ hg]
  · simp [coeff_C_mul_X_pow]
  rintro ⟨a,s⟩ _ hne
  cases a with
  | zero =>
    have hs : g ≠ s := by intro e; exact hne (by rw [e])
    simp [coeff_C_mul_X_pow, hs]
  | succ a => simp

/-- The zero companion case is impossible if the initial H coefficient and
the image of g in K are nonzero. We test the actual polynomial at T = 0. -/
theorem tight (low : P.Low g) (hg : (0,g) ∈ P.S) (hchar : (g : K) ≠ 0)
    (hh : P.h (0,g) ≠ 0) : P.V 0 ≠ 0 := by
  have he := leading ((P.B (0,g)).chart (low _ hg)) (mul_ne_zero hchar hh)
  have eq : (X * P.V 0).coeff g = P.w (0,g) - (g : K) * P.h (0,g) := by
    rw [V, mul_sub, coeff_sub, P.mul_M, P.at_zero _ hg]
    cases g with
    | zero => simp
    | succ n =>
      rw [coeff_X_mul, coeff_derivative, H, P.at_zero _ hg, Nat.cast_succ, mul_comm (P.h _)]
  intro hz
  rw [hz, mul_zero, coeff_zero] at eq
  exact he eq.symm

end Packet
end McaHalfEdge

namespace McaHalfEdge.Packet
open Polynomial McaSimpleCancellation McaFiveRows
variable {ι K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (P : Packet ι K) {g : ℕ}

/-- Valuation bounds on the original family suffice, including repeated columns. -/
theorem integral (v : Valuation K Γ)
    (hc : ∀ i ∈ P.S, ∀ j ∈ (P.B i).S, v ((P.B i).coeff j) ≤ 1) :
    ∀ i ∈ P.S, v (P.h i) ≤ 1 ∧ v (P.w i) ≤ 1 := by
  intro i hi
  have coord (t : Col) : v ((P.B i).coord t) ≤ 1 := by
    apply v.map_sum_le
    intro j hj
    by_cases h : (P.B i).col j = t
    · simpa [delta, h] using hc i hi j hj
    simp [delta, h]
  refine ⟨coord _, v.map_add_le (coord _) ?_⟩
  rw [v.map_mul]
  have htwo : v (2 : K) ≤ 1 := by simpa using nat_le v 2
  exact (mul_le_of_le_one_left zero_le htwo).trans (coord _)

/-- Natural subtraction clips a negative lower bound to zero. -/
def baseOrder (g d b : ℕ) : ℕ := min (g * b - b) (2 * d + g * b - 5 * b)

/-- Ordinary slope estimate. Both inequalities may be strict, so a value with
order above one can be tested at the clipped weight b = d, even if U is zero.
This bound needs no root equation. -/
theorem clipped (v : Valuation K Γ) {ρ : Γ} (hp : 0 < ρ) (hle : ρ ≤ 1)
    {T U : K} {d b : ℕ} (hbd : b ≤ d) (ht : v T ≤ ρ ^ d) (hu : v U ≤ ρ ^ b)
    (low : P.Low g) (hi : ∀ i ∈ P.S, v (P.h i) ≤ 1 ∧ v (P.w i) ≤ 1) :
    v ((P.V T).eval U) ≤ ρ ^ baseOrder g d b := by
  have eq : (P.V T).eval U = ∑ i ∈ P.S,
      (P.w i - (i.2 : K) * P.h i) * (T ^ i.1 * U ^ (i.2 - 1)) := by
    simp only [V, M, H, expandAt, eval_sub, derivative_sum, derivative_C_mul_X_pow,
      eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [eq]
  apply v.map_sum_le
  intro i hmem
  by_cases hz : i.2 = 0
  · rw [P.w_zero hmem hz, hz, Nat.cast_zero, zero_mul, sub_zero, zero_mul, v.map_zero]
    exact zero_le
  have hs : (P.h i = 0 ∧ P.w i = 0) ∨ g ≤ i.1 + i.2 + min i.1 2 :=
    ((P.B i).chart (low i hmem)).support
  rcases hs with ⟨hh,hw⟩ | hs
  · rw [hh, hw, mul_zero, sub_zero, zero_mul, v.map_zero]
    exact zero_le
  have weight : baseOrder g d b ≤ d * i.1 + b * (i.2 - 1) := by
    by_cases hq : baseOrder g d b = 0
    · omega
    have h := ordinary (q := baseOrder g d b) hbd hs
      (by unfold baseOrder at *; omega) (by unfold baseOrder at *; omega)
    rw [Nat.mul_comm d, Nat.mul_comm b, Nat.sub_mul, one_mul]
    omega
  obtain ⟨hh, hw⟩ := hi i hmem
  have hprod : v ((i.2 : K) * P.h i) ≤ 1 := by
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le (nat_le v i.2)).trans hh
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow]
  refine (mul_le_of_le_one_left zero_le (v.map_sub_le hw hprod)).trans ?_
  refine (mul_le_mul' (pow_le_pow_left₀ zero_le ht i.1)
    (pow_le_pow_left₀ zero_le hu (i.2 - 1))).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one hp.le hle weight

end McaHalfEdge.Packet
