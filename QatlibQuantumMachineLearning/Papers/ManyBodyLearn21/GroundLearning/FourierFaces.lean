/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Boundary values in the cube Fourier estimate

[ManyBodyLearn21], Appendix F.2, equations (F19)–(F24). For a function on
the cube, integration by parts produces a boundary term. Periodic matching
removes it. A smooth one-qubit density family realizes a response for which
the printed tail estimate fails under the ordinary cube gradient assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ManyBodyLearn21

open Matrix MeasureTheory Set AddCircle
open scoped BigOperators ComplexOrder

/-- A one-qubit mixed state with populations (1+x)/2 and (1−x)/2. -/
noncomputable def rampState (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![(((1+x)/2:ℝ):ℂ), (((1-x)/2:ℝ):ℂ)]

/-- On the closed parameter interval the matrices are positive, trace one,
and have Pauli Z expectation exactly x. -/
theorem ramp_state_response (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    (rampState x).PosSemidef ∧ (rampState x).trace = 1 ∧
    ((diagonal ![(1:ℂ),-1]) * rampState x).trace.re = x := by
  have h0 : 0 ≤ (1+x)/2 := by linarith [hx.1]
  have h1 : 0 ≤ (1-x)/2 := by linarith [hx.2]
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact Complex.zero_le_real.mpr h0
    · exact Complex.zero_le_real.mpr h1
  · simp [rampState]
    ring
  · simp [rampState, Fin.sum_univ_two]
    ring

/-- At cutoff 3/4 only the zero Fourier mode is retained. Its actual
coefficient for x on the uniform cube is zero. -/
theorem ramp_cutoff :
    (∀ k : ℤ, |(k:ℝ)| ≤ 3/4 ↔ k = 0) ∧
    fourierCoeffOn (by norm_num : (-1:ℝ)<1) (fun x : ℝ => (x:ℂ)) 0 = 0 := by
  constructor
  · intro k
    constructor
    · intro h
      have hh : |(k:ℝ)| < 1 := by linarith
      have hi : |k| < 1 := by exact_mod_cast hh
      obtain ⟨hl,hr⟩ := abs_lt.mp hi
      omega
    · rintro rfl
      norm_num
  · rw [fourierCoeffOn_eq_integral]
    simp only [Int.neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_ofReal, integral_id]
    norm_num

/-- The actual normalized squared error of the zero-mode truncation is 1/3.
The mean squared derivative equals one, so (F21) with cutoff 3/4 gives
a strictly smaller right-hand side. -/
theorem cube_truncation_fails :
    (∫ x : ℝ in -1..1, (x-0)^2)/2 = 1/3 ∧
    (∫ x : ℝ in -1..1, (deriv (fun y : ℝ => y) x)^2)/2 = 1 ∧
    1/(Real.pi^2*(3/4:ℝ)^2) < 1/3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sub_zero, integral_pow]
    norm_num
  · simp
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]

/-- Matching endpoint values restores the derivative multiplier on the
original length-two interval for every nonzero Fourier mode. -/
theorem periodic_gradient_coeff (f f' : ℝ → ℂ) (k : ℤ) (hk : k ≠ 0)
    (he : f 1 = f (-1)) (hd : ∀ x ∈ Set.uIcc (-1:ℝ) 1, HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume (-1) 1) :
    (Real.pi * Complex.I * k) * fourierCoeffOn (by norm_num : (-1:ℝ)<1) f k =
      fourierCoeffOn (by norm_num : (-1:ℝ)<1) f' k := by
  rw [fourierCoeffOn_of_hasDerivAt (by norm_num : (-1:ℝ)<1) hk hd hi, he]
  simp only [sub_self, mul_zero, zero_sub]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp
  ring

/-- The whole high-frequency tail on a length-two interval is bounded by
the source constant once endpoint matching and a square-integrable derivative
are present. Integration by parts and Parseval supply the gradient energy. -/
theorem periodic_tail_bound (f f' : ℝ → ℂ) (Λ : ℝ) (hΛ : 0 < Λ)
    (he : f 1 = f (-1)) (hd : ∀ x ∈ Set.uIcc (-1:ℝ) 1, HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume (-1) 1)
    (hL : MemLp f' 2 (volume.restrict (Ioc (-1:ℝ) 1))) :
    (∑' k : ℤ, if Λ < |(k:ℝ)| then
      ‖fourierCoeffOn (by norm_num : (-1:ℝ)<1) f k‖^2 else 0) ≤
      ((∫ x in (-1:ℝ)..1, ‖f' x‖^2)/2)/(Real.pi^2*Λ^2) := by
  let cut := fun k : ℤ => if Λ < |(k:ℝ)| then
    ‖fourierCoeffOn (by norm_num : (-1:ℝ)<1) f k‖^2 else 0
  let d := fun k : ℤ => ‖fourierCoeffOn (by norm_num : (-1:ℝ)<1) f' k‖^2
  let c := Real.pi^2*Λ^2
  have hc : 0<c := by dsimp [c]; positivity
  have hpt (k : ℤ) : cut k ≤ d k/c := by
    dsimp [cut]
    split_ifs with h
    · have hk : k ≠ 0 := by rintro rfl; simp at h; linarith
      have hn := congrArg norm (periodic_gradient_coeff f f' k hk he hd hi)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one, Complex.norm_intCast] at hn
      rw [le_div_iff₀ hc]
      dsimp [d,c]
      rw [← hn]
      have hb : (Real.pi*Λ)^2 ≤ (Real.pi*|(k:ℝ)|)^2 := by gcongr
      nlinarith only [mul_le_mul_of_nonneg_right hb
        (sq_nonneg ‖fourierCoeffOn (by norm_num : (-1:ℝ)<1) f k‖)]
    · exact div_nonneg (sq_nonneg _) hc.le
  have hsum := hasSum_sq_fourierCoeffOn (by norm_num : (-1:ℝ)<1) hL
  have hmaj : Summable (fun k => d k/c) := hsum.summable.div_const _
  have hcut : Summable cut := Summable.of_nonneg_of_le
    (fun k => by dsimp [cut]; split_ifs <;> positivity) hpt hmaj
  calc
    _ ≤ ∑' k, d k/c := hcut.tsum_le_tsum hpt hmaj
    _ = _ := by rw [tsum_div_const]; dsimp [d,c]; rw [hsum.tsum_eq]; simp; ring

end Qatlib.Papers.ManyBodyLearn21
