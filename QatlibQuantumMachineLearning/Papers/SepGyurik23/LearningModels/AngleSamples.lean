/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Recovering a one-frequency response from three examples

[SepGyurik23], §5.2, p. 26. The parameter is real with period 2π.
Distinct sample phases make the interpolation matrix nonsingular.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.SepGyurik23

/-- A first harmonic, expressed relative to the first sample angle. -/
noncomputable def harmonic (a c x y θ : ℝ) : ℝ :=
  c + x * Real.cos (θ-a) + y * Real.sin (θ-a)

/-- The determinant after subtracting the first row factors into three
half-angle sines, one for each pair of sampled phases. -/
theorem sample_determinant (u v : ℝ) :
    (Real.cos (2*u)-1)*Real.sin (2*v) - (Real.cos (2*v)-1)*Real.sin (2*u) =
      4 * Real.sin u * Real.sin v * Real.sin (v-u) := by
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_sub]
  linear_combination 4 * Real.sin v * Real.cos v * (Real.sin_sq_add_cos_sq u) -
    4 * Real.sin u * Real.cos u * (Real.sin_sq_add_cos_sq v)

/-- Values at three pairwise distinct phases determine all three coefficients.
Each nonzero half-angle sine precisely excludes one coincidence modulo 2π. -/
theorem three_phase_unique (a u v c x y d s t : ℝ)
    (hu : Real.sin u ≠ 0) (hv : Real.sin v ≠ 0) (huv : Real.sin (v-u) ≠ 0)
    (h0 : harmonic a c x y a = harmonic a d s t a)
    (h1 : harmonic a c x y (a+2*u) = harmonic a d s t (a+2*u))
    (h2 : harmonic a c x y (a+2*v) = harmonic a d s t (a+2*v)) :
    c = d ∧ x = s ∧ y = t := by
  simp [harmonic] at h0 h1 h2
  let U := Real.cos (2*u)-1
  let V := Real.cos (2*v)-1
  let J := Real.sin (2*u)
  let K := Real.sin (2*v)
  have d0 : U*K-V*J ≠ 0 := by
    dsimp [U,K,V,J]
    rw [sample_determinant]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hu) hv) huv
  have eq1 : U*(x-s)+J*(y-t)=0 := by dsimp [U,J]; linarith
  have eq2 : V*(x-s)+K*(y-t)=0 := by dsimp [V,K]; linarith
  have ex : (U*K-V*J)*(x-s)=0 := by linear_combination K*eq1-J*eq2
  have ey : (U*K-V*J)*(y-t)=0 := by linear_combination U*eq2-V*eq1
  have hx := (mul_eq_zero.mp ex).resolve_left d0
  have hy := (mul_eq_zero.mp ey).resolve_left d0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Three distinct real angles can provide the same phase. The sine and zero
responses agree at all three yet differ at π/2. -/
theorem repeated_phase_counterexample :
    (0 : ℝ) < 2*Real.pi ∧ 2*Real.pi < 4*Real.pi ∧
      Real.sin 0 = 0 ∧ Real.sin (2*Real.pi) = 0 ∧ Real.sin (4*Real.pi) = 0 ∧
      Real.sin (Real.pi/2) = 1 := by
  have h : Real.sin (4*Real.pi) = 0 := by
    rw [show (4:ℝ)*Real.pi = 2*Real.pi + 2*Real.pi by ring, Real.sin_add]
    simp
  exact ⟨by positivity, by linarith [Real.pi_pos], Real.sin_zero, Real.sin_two_pi, h, Real.sin_pi_div_two⟩

/-- Reconstruct a response using its values at 0, π/2 and π, in this order. -/
noncomputable def readThree (z q p θ : ℝ) : ℝ :=
  (z+p)/2 + (z-p)/2*Real.cos θ + (q-(z+p)/2)*Real.sin θ

/-- Three deliberately spaced samples recover the response at every angle. -/
theorem read_three_exact (c x y θ : ℝ) :
    let f := fun t => c+x*Real.cos t+y*Real.sin t
    readThree (f 0) (f (Real.pi/2)) (f Real.pi) θ = f θ := by
  dsimp only
  simp [readThree]
  ring

/-- Absolute errors of at most ε in each supplied sample cause prediction
error at most 4ε at every angle for the three spaced evaluations. -/
theorem read_three_error (z q p z' q' p' θ ε : ℝ)
    (h0 : |z-z'|≤ε) (h1 : |q-q'|≤ε) (h2 : |p-p'|≤ε) :
    |readThree z q p θ - readThree z' q' p' θ| ≤ 4*ε := by
  let a := ((z-z')+(p-p'))/2
  let b := ((z-z')-(p-p'))/2
  have ha : |a| ≤ ε := by
    dsimp [a]; rw [abs_div]; norm_num
    have h := abs_add_le (z-z') (p-p')
    linarith
  have hb : |b| ≤ ε := by
    dsimp [b]; rw [abs_div]; norm_num
    have h := abs_sub (z-z') (p-p')
    linarith
  have hd : |(q-q')-a| ≤ 2*ε := (abs_sub _ _).trans (by linarith)
  have hcos : |b*Real.cos θ| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hb
  have hsin : |((q-q')-a)*Real.sin θ| ≤ 2*ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hd
  have he : readThree z q p θ - readThree z' q' p' θ =
      a+b*Real.cos θ+((q-q')-a)*Real.sin θ := by dsimp [readThree,a,b]; ring
  rw [he]
  calc
    _ ≤ |a+b*Real.cos θ| + |((q-q')-a)*Real.sin θ| := abs_add_le _ _
    _ ≤ (|a|+|b*Real.cos θ|) + |((q-q')-a)*Real.sin θ| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

end Qatlib.Papers.SepGyurik23
