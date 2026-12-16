/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.TangentProject.EnergyGradient
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.TangentProject.ProjectedHessian
public import QatlibQuantumMachineLearning.Papers.RiemCircuit26.HessianGeometry.RiemannianHessian

@[expose] public section

/-!
# Cost derivatives on the unitary group

Relates the real part of the matrix cost to `energy` and connects ambient derivatives to the
unitary-group gradient and Hessian expressions. For Hermitian observable and state data, tangent
directional derivatives are represented by the real Frobenius pairing and the projected gradient
derivative is `hessianTangent`. See [LaiEtAl2026].

## Main statements

* `actual_gradient_representation`: represents the tangent derivative of the real cost.
* `actual_hessian_projected_fderiv`: identifies the projected derivative of the gradient
  extension.

## References

* [Lai et al., 2026][LaiEtAl2026]
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Qatlib.Papers.RiemCircuit26.AccessGeometry
open Qatlib.Papers.RiemCircuit26.HessianGeometry
open Qatlib.Foundations.MatrixGeometry.TangentProject

/-- The real part of `cost O ψ U` equals `energy O ψ U` [LaiEtAl2026]. -/
theorem actual_cost_eq {p : ℕ} (O ψ U : Mat p) : (cost O ψ U).re = energy O ψ U := by
  simp only [cost, energy, stateMap, Matrix.mul_assoc]

/-- For Hermitian `O` and `ψ`, unitary `U`, and tangent `V`, the real cost derivative in
direction `V` is the real Frobenius pairing of `comm O (U * ψ * Uᴴ) * U` with `V`
[LaiEtAl2026]. -/
theorem actual_gradient_representation {p : ℕ} (O ψ U V : Mat p)
    (hO : Oᴴ = O) (hψ : ψᴴ = ψ) (hU : U ∈ Matrix.unitaryGroup (Fin p) ℂ)
    (hV : IsTangent U V) :
    fderiv ℝ (fun W : Mat p => (cost O ψ W).re) U V =
      realFrob (comm O (U * ψ * Uᴴ) * U) V := by
  have he : (fun W : Mat p => (cost O ψ W).re) = energy O ψ :=
    funext (actual_cost_eq O ψ)
  rw [he, energy_fderiv_frobenius O ψ U V hO hψ]
  have ho := project_orthogonal U ((2 : ℝ) • (O * U * ψ)) V hU hV
  rw [realFrob_sub_left, project_energy_gradient O ψ U hO hψ] at ho
  change realFrob ((2 : ℝ) • (O * U * ψ)) V = realFrob (gradientExtension O ψ U) V
  linarith

/-- For Hermitian data, unitary `U`, and skew-Hermitian `Ω`, the tangent projection of the
derivative of `gradientExtension` in direction `Ω * U` equals `hessianTangent O (U * ψ * Uᴴ)
Ω U` [LaiEtAl2026]. -/
theorem actual_hessian_projected_fderiv {p : ℕ} (O ψ U Ω : Mat p)
    (hO : Oᴴ = O) (hψ : ψᴴ = ψ) (hU : U ∈ Matrix.unitaryGroup (Fin p) ℂ)
    (hΩ : Ωᴴ = -Ω) :
    project U (fderiv ℝ (gradientExtension O ψ) U (Ω * U)) =
      hessianTangent O (U * ψ * Uᴴ) Ω U := by
  rw [projected_gradient_fderiv O ψ U Ω hO hψ hU hΩ]
  unfold lieHessian bracket stateMap hessianTangent hessianMap hessianL HessianGeometry.comm
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- For Hermitian data, unitary `U`, and skew-Hermitian `Ω`, the corresponding `hessianTangent`
value is tangent at `U`. -/
theorem actual_hessian_tangent {p : ℕ} (O ψ U Ω : Mat p)
    (hO : Oᴴ = O) (hψ : ψᴴ = ψ) (hU : U ∈ Matrix.unitaryGroup (Fin p) ℂ)
    (hΩ : Ωᴴ = -Ω) : IsTangent U (hessianTangent O (U * ψ * Uᴴ) Ω U) := by
  rw [← actual_hessian_projected_fderiv O ψ U Ω hO hψ hU hΩ]
  exact project_tangent _ _
