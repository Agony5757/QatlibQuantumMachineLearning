/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PrincipalMeasurement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Stability of the scaled principal projector

The bias calculation in [PurifyLearn24], Eq. (B8), has separate
contributions from estimating the small-register principal projector
and estimating its eigenvalue. Keeping the estimated eigenvalue at
least half the ideal one makes the inverse-weight contribution finite.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace Qatlib.Papers.PurifyLearn24.MainResults

private theorem principal_inverse {z w ε : ℝ} (hz : 0 < z) (hε : 0 ≤ ε)
    (hsmall : ε ≤ z / 2) (herr : |w - z| ≤ ε) : |w⁻¹ - z⁻¹| ≤ 2 * ε / z ^ 2 := by
  have hw : z / 2 ≤ w := by linarith [(abs_le.mp herr).1]
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw
  have heq : w⁻¹ - z⁻¹ = (z - w) / (z * w) := by
    field_simp [hz.ne', hwpos.ne']
  rw [heq, abs_div, abs_sub_comm z w, abs_of_pos (mul_pos hz hwpos)]
  calc
    _ ≤ ε / (z * w) := by gcongr
    _ ≤ ε / (z ^ 2 / 2) := div_le_div_of_nonneg_left hε (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hw hz.le])
    _ = _ := by ring

/-- Trace-norm bias of the scaled projector in Eq. (B8), in terms of
unscaled projector error `ρ` and eigenvalue error `ε`. -/
theorem principal_scale {B : Type} [Fintype B] [DecidableEq B] (P Q : Matrix B B ℂ)
    {z w ε ρ : ℝ} (hz : 0 < z) (hε : 0 ≤ ε) (hsmall : ε ≤ z / 2)
    (herr : |w - z| ≤ ε) (hproj : (Q - P).traceNorm ≤ ρ) (hQ : Q.traceNorm = 1) :
    (((w : ℂ)⁻¹ • Q) - ((z : ℂ)⁻¹ • P)).traceNorm ≤ ρ / z + 2 * ε / z ^ 2 := by
  have hsplit : (w : ℂ)⁻¹ • Q - (z : ℂ)⁻¹ • P =
      (z : ℂ)⁻¹ • (Q - P) + ((w : ℂ)⁻¹ - (z : ℂ)⁻¹) • Q := by
    rw [smul_sub, sub_smul]
    abel
  have hfirst : ((z : ℂ)⁻¹ • (Q - P)).traceNorm ≤ ρ / z := by
    rw [Matrix.traceNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz,
      div_eq_mul_inv, mul_comm ρ]
    exact mul_le_mul_of_nonneg_left hproj (inv_nonneg.mpr hz.le)
  have hsecond : (((w : ℂ)⁻¹ - (z : ℂ)⁻¹) • Q).traceNorm ≤ 2 * ε / z ^ 2 := by
    rw [Matrix.traceNorm_smul, hQ, mul_one, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact principal_inverse hz hε hsmall herr
  rw [hsplit]
  exact (Matrix.traceNorm_add_le _ _).trans (add_le_add hfirst hsecond)

/-- The separate eigenvalue and projector estimates give the bias of the
physical small-register scaled observable against the ideal large readout. -/
theorem principal_approx {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ψ : Matrix A B ℂ) (O : Matrix A A ℂ) (u : A → ℂ) (v : B → ℂ) (Q : Matrix B B ℂ)
    {z w ε ρ : ℝ} (hz : 0 < z) (hε : 0 ≤ ε) (hsmall : ε ≤ z / 2)
    (hpair : (ψ *ᵥ fun b => star (v b)) = (Real.sqrt z : ℂ) • u)
    (herr : |w - z| ≤ ε) (hproj : (Q - Matrix.vecMulVec v (fun b => star (v b))).traceNorm ≤ ρ)
    (hQ : Q.traceNorm = 1) :
    ‖(pureState ψ * (O ⊗ₖ ((w : ℂ)⁻¹ • Q))).trace -
        (O * Matrix.vecMulVec u (fun a => star (u a))).trace‖ ≤
      (ρ / z + 2 * ε / z ^ 2) * ‖(ψᴴ * O * ψ)ᵀ‖ :=
  (principal_bias ψ O u v _ hz hpair).trans (mul_le_mul_of_nonneg_right
    (principal_scale _ Q hz hε hsmall herr hproj hQ) (norm_nonneg _))

end Qatlib.Papers.PurifyLearn24.MainResults
