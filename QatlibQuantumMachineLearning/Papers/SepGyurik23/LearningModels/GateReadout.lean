/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.CliffordWalk.Euler
public import QatlibQuantumMachineLearning.Papers.SepGyurik23.LearningModels.AngleSamples
import Mathlib.Tactic

/-!
# Single-gate expectation is a first harmonic

[SepGyurik23], §5.2 p. 26. The fixed gates before and after the varied
rotation are absorbed into the input density operator and the observable.
The resulting coefficients are independent of the angle.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.SepGyurik23

open Qatlib.Foundations.MatrixAlgebra.CliffordWalk Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Output expectation after a rotation with generator P and full angle θ. -/
noncomputable def gateReadout (P O ρ : Matrix I I ℂ) (θ : ℝ) : ℝ :=
  (O * (rotation P (θ/2) * ρ * (rotation P (θ/2)).conjTranspose)).trace.re

/-- Expand the exponential conjugation in the three angle-independent matrices
ρ, PρP and i(ρP−Pρ). -/
theorem rotation_conjugation (P ρ : Matrix I I ℂ) (hsq : P*P=1)
    (hh : P.conjTranspose=P) (u : ℝ) :
    rotation P u * ρ * (rotation P u).conjTranspose =
      ((Real.cos u:ℂ)^2) • ρ + ((Real.sin u:ℂ)^2) • (P*ρ*P) +
      ((Real.sin u:ℂ)*(Real.cos u:ℂ)) • (Complex.I • (ρ*P-P*ρ)) := by
  rw [rotation_euler_complex P hsq u]
  let c : ℝ := Real.cos u
  let s : ℝ := Real.sin u
  change (((c:ℂ) • 1 + (-Complex.I * (s:ℂ)) • P) * ρ *
    ((c:ℂ) • 1 + (-Complex.I * (s:ℂ)) • P).conjTranspose) = _
  have hs : star (-Complex.I * (s:ℂ)) = Complex.I * (s:ℂ) := by
    simp
  have hc : star (c:ℂ) = (c:ℂ) := by simp
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    hh, hc, hs, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, smul_sub]
  change _ = ((c:ℂ)^2) • ρ + ((s:ℂ)^2) • (P*ρ*P) +
    ((((s:ℂ)*(c:ℂ))*Complex.I) • (ρ*P)-(((s:ℂ)*(c:ℂ))*Complex.I) • (P*ρ))
  have hI : ((-Complex.I * (s:ℂ)) * (Complex.I * (s:ℂ))) = (s:ℂ)^2 := by
    linear_combination -(s:ℂ)^2 * Complex.I_mul_I
  simp only [mul_comm (Complex.I * (s:ℂ)) (-Complex.I * (s:ℂ)), hI]
  module

/-- The actual exponential gate gives a cosine coefficient, a sine coefficient
and a constant determined solely by the fixed density and readout operators. -/
theorem physical_first_harmonic (P O ρ : Matrix I I ℂ) (hsq : P*P=1)
    (hh : P.conjTranspose=P) :
    let a := (O*ρ).trace.re
    let b := (O*(P*ρ*P)).trace.re
    let d := (Complex.I * (O*(ρ*P-P*ρ)).trace).re
    ∀ θ, gateReadout P O ρ θ = (a+b)/2 + (a-b)/2*Real.cos θ + d/2*Real.sin θ := by
  intro a b d θ
  unfold gateReadout
  rw [rotation_conjugation P ρ hsq hh]
  simp only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.add_re, Complex.re_ofReal_mul]
  change Real.cos (θ/2)^2*a + Real.sin (θ/2)^2*b + (Real.sin (θ/2)*Real.cos (θ/2))*d = _
  have hc := Real.cos_two_mul (θ/2)
  have hs := Real.sin_two_mul (θ/2)
  rw [show 2*(θ/2) = θ by ring] at hc hs
  rw [hc,hs]
  linear_combination b * Real.sin_sq_add_cos_sq (θ/2)

/-- Three evaluations at specified angles reconstruct the measured exponential
circuit at every requested angle, with no information about the fixed gates. -/
theorem three_gate_queries (P O ρ : Matrix I I ℂ) (hsq : P*P=1) (hh : P.conjTranspose=P)
    (θ : ℝ) :
    let f := gateReadout P O ρ
    readThree (f 0) (f (Real.pi/2)) (f Real.pi) θ = f θ := by
  simp only [physical_first_harmonic P O ρ hsq hh]
  exact read_three_exact _ _ _ _

/-- Two pure one-qubit preparations with the same X rotation and Y readout
give the zero and negative-sine responses. Hence phase aliasing occurs in
the actual circuit expectation family. -/
theorem qubit_alias_responses :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0,-Complex.I;Complex.I,0]
    let zero : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
    let plus : Matrix (Fin 2) (Fin 2) ℂ := !![1/2,1/2;1/2,1/2]
    ∀ θ, gateReadout X Y zero θ = -Real.sin θ ∧ gateReadout X Y plus θ = 0 := by
  intro X Y zero plus θ
  have hsq : X*X=1 := by dsimp [X]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hh : X.conjTranspose=X := by dsimp [X]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [physical_first_harmonic X Y zero hsq hh θ, physical_first_harmonic X Y plus hsq hh θ]
  dsimp [X,Y,zero,plus]
  norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two, Complex.I_mul_I, Complex.mul_re, Complex.mul_im]

/-- Measuring the identity after any Hermitian-generator rotation has the
constant response tr ρ. This readout does not encode a decision outcome. -/
theorem identity_readout (P ρ : Matrix I I ℂ) (hh : P.conjTranspose=P) (θ : ℝ) :
    gateReadout P 1 ρ θ = ρ.trace.re := by
  unfold gateReadout
  have hu : (rotation P (θ/2)).conjTranspose * rotation P (θ/2) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (rotation_unitary P hh (θ/2))
  rw [one_mul, Matrix.trace_mul_cycle, hu, one_mul]

end Qatlib.Papers.SepGyurik23
