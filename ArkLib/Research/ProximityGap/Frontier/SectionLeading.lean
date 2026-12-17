/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Batteries.Tactic.OpenPrivate
import ArkLib.Research.ProximityGap.Frontier.SectionEnvelope

/-! # Uniform cubic bound for the initial proper intersection

The normalization is 1728 times the Hilbert function, or 288 times
the usual normalized degree. The quadratic error holds at every level.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert
open MvPolynomial Module
open private finite_slice from ArkLib.Research.ProximityGap.Frontier.SectionHilbert

def phi288 (a b d w u z : ℕ) : ℕ :=
  b^2 * (12*b*(d*z+u*w) + (36*a-25*b)*w*z)

theorem phi288_mono {a b d w u z U Z : ℕ} (hu : u ≤ U) (hz : z ≤ Z) :
    phi288 a b d w u z ≤ phi288 a b d w U Z := by
  unfold phi288
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hz)
      (Nat.mul_le_mul_right _ hu))) (Nat.mul_le_mul_left _ hz))

private theorem cubic (x y b c r : ℕ) :
    (x*r+y)*(b*r+c)^2 ≤ x*b^2*r^3 + (x+y)*(b+c)^2*(r+1)^2 := by
  apply le_of_eq_of_le (show (x*r+y)*(b*r+c)^2 =
    x*b^2*r^3 + (x*(2*b*c)*r^2+x*c^2*r+y*(b*r+c)^2) by ring)
  apply Nat.add_le_add_left
  have hr : r ≤ (r+1)^2 := by nlinarith
  have ht : r^2 ≤ (r+1)^2 := Nat.pow_le_pow_left (by omega) _
  have hc : b*r+c ≤ (b+c)*(r+1) := by nlinarith
  have h1 := Nat.mul_le_mul_left (x*(2*b*c)) ht
  have h2 := Nat.mul_le_mul_left (x*c^2) hr
  have h3 := Nat.mul_le_mul_left y (Nat.pow_le_pow_left hc 2)
  linarith only [h1,h2,h3,Nat.zero_le (x*b^2*(r+1)^2)]

set_option maxHeartbeats 900000 in
private theorem envelope (h A n M N b r L : ℕ)
    (hh : h + N*(13*n*(n+1)*(n+2)) ≤
      M*(12*(n+1)*(n+2)*(n+3)) + N*(3*(A+L+31)*(n+1)*(n+2)))
    (hn : b*r ≤ 12*n) (hn' : 12*n ≤ b*r+11) :
    1728*h + N*13*b^3*r^3 ≤
      M*((12*b*r+12*47)*(b*r+47)^2) + N*((36*A+36*(L+31))*(b*r+47)^2) := by
  have hl := Nat.mul_le_mul_left (13*N) (Nat.pow_le_pow_left hn 3)
  have he := Nat.mul_le_mul_left N (Nat.zero_le (13*n*(3*n+2)))
  have ht : 12*(n+3) ≤ b*r+47 := by omega
  have hm := Nat.mul_le_mul_left (12*M) (Nat.pow_le_pow_left ht 3)
  have hp := Nat.mul_le_mul_left (36*N*(A+L+31)) (Nat.pow_le_pow_left ht 2)
  have h1 := Nat.zero_le (1728*M*12*(n+3)*(3*n+7))
  have h2 := Nat.zero_le (1728*N*3*(A+L+31)*(3*n+7))
  linarith only [hh,hl,he,hm,hp,h1,h2]

private theorem coefficient {a b d w u z : ℕ} (hab : b ≤ a) (hwd : w ≤ d) :
    phi288 a b d w u z + w*z*13*b^3 =
      ((d-w)*z+u*w)*(12*b*b^2) + w*z*(36*a*b^2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hwd
  have he : 36*a-25*b + 25*b = 36*a := Nat.sub_add_cancel (by omega)
  rw [Nat.add_sub_cancel_left]
  unfold phi288
  linarith only [congrArg (fun t => b^2*w*z*t) he]

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

def hilbert (φ : MvPolynomial (Fin 5) K →ₐ[K] R) (a b r : ℕ) : ℕ :=
  finrank K ((slice K (fun j : Fin 5 => j.val) (a*r) (b*r) 0 0).map φ.toLinearMap)

set_option maxHeartbeats 900000 in
/-- Every level satisfies the leading estimate with a quadratic error,
even on the wall b = a. The section caps can exceed the actual degrees. -/
theorem leading {H G : MvPolynomial (Fin 5) K} (hH : Prime H) (proper : ¬ H ∣ G)
    (φ : MvPolynomial (Fin 5) K →ₐ[K] R) (hh : φ H = 0) (hg : φ G = 0)
    {a b d w U Z : ℕ} (hd : deg H = d) (hw : weightedTotalDegree (fun j => j.val) H = w)
    (hu : deg G ≤ U) (hz : weightedTotalDegree (fun j => j.val) G ≤ Z)
    (hwd : w ≤ d) (hab : b ≤ a) :
    ∃ C : ℕ, ∀ r : ℕ, 1728 * hilbert φ a b r ≤ phi288 a b d w U Z*r^3 + C*(r+1)^2 := by
  let u := deg G
  let z := weightedTotalDegree (fun j => j.val) G
  let M := (d-w)*z+u*w
  let N := w*z
  let p := 11+d+u
  let q := 36*(p+(w+z)+31)
  refine ⟨M*((12*b+12*47)*(b+47)^2) + N*((36*a+q)*(b+47)^2), fun r => ?_⟩
  let n := (b*r+11)/12
  let A := a*r+p
  have hn : b*r ≤ 12*n := by unfold n; omega
  have hn' : 12*n ≤ b*r+11 := by unfold n; omega
  have ha : 12*n+d+u ≤ A := by
    have := Nat.mul_le_mul_right r hab
    unfold A p
    omega
  have h := polynomialBound hH proper φ hh hg hd hw (show deg G = u from rfl)
    (show weightedTotalDegree (fun j => j.val) G = z from rfl) hwd ha
  have hle : slice K (fun j : Fin 5 => j.val) (a*r) (b*r) 0 0 ≤
      slice K (fun j : Fin 5 => j.val) A (12*n) 0 0 := by
    intro P hP i hi
    have h' : i ∈ indices (fun j : Fin 5 => j.val) (a*r) (b*r) 0 0 := hP hi
    exact ⟨h'.1.trans (Nat.le_add_right _ _),h'.2.trans hn⟩
  have hf := finite_slice (fun j : Fin 5 => j.val) A (12*n) K 0 0
  have hl := Submodule.finrank_mono (Submodule.map_mono (f := φ.toLinearMap) hle)
  have e := envelope _ A n M N b r (w+z) h hn hn'
  rw [show 36*A+36*(w+z+31) = 36*a*r+q by unfold A q; ring] at e
  have e1 := Nat.mul_le_mul_left M (cubic (12*b) (12*47) b 47 r)
  have e2 := Nat.mul_le_mul_left N (cubic (36*a) q b 47 r)
  have e3 : (phi288 a b d w u z + N*13*b^3)*r^3 =
      (M*(12*b*b^2) + N*(36*a*b^2))*r^3 :=
    congrArg (· * r^3) (coefficient hab hwd)
  have e4 := Nat.mul_le_mul_right (r^3) (phi288_mono (a := a) (b := b) (d := d) (w := w) hu hz)
  change phi288 a b d w u z*r^3 ≤ _ at e4
  unfold hilbert
  linarith only [hl,e,e1,e2,e3,e4]

#print axioms leading
end ProximityGap.SectionHilbert
