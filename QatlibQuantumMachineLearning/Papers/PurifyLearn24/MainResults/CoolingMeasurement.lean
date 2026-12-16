/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CoolingSamples
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Product-basis measurement for virtual cooling

[PurifyLearn24], Appendix B.2 measures the desired large-register
observable and the computed small-register observable in their own
eigenbases. The resulting joint Born law has mean equal to the trace
against the product observable, even when the small observable was
computed from an approximate marginal.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Kronecker ComplexOrder

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Born probabilities of a product of local basis changes on one copy
of the bipartite pure state. The basis-change matrices have the basis
vectors as columns. -/
noncomputable def coolingLaw (ψ : Matrix A B ℂ) (hψ : (pureState ψ).trace = 1)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) : FinDist (A × B) := by
  let W := TensorGate U.val V.val
  let R := Wᴴ * pureState ψ * W
  have hW : W ∈ Matrix.unitaryGroup (A × B) ℂ := tensorGate_unitary U.property V.property
  have hp : (pureState ψ).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star (fun z : A × B => ψ z.1 z.2)
  have hR : R.PosSemidef := hp.conjTranspose_mul_mul_same W
  have htr : R.trace = 1 := by
    dsimp [R]
    rw [Matrix.trace_mul_cycle, show W * Wᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hW,
      Matrix.one_mul, hψ]
  refine ⟨fun i => (R i i).re, fun i => (Complex.nonneg_iff.mp (hR.diag_nonneg (i := i))).1, ?_⟩
  simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using
    congrArg Complex.re htr

/-- Multiplying the two measured eigenvalues has the physical mean
given by the expectation of the tensor product observable. -/
theorem cooling_law_mean (ψ : Matrix A B ℂ) (hψ : (pureState ψ).trace = 1)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (a : A → ℝ) (b : B → ℝ) (O : Matrix A A ℂ) (T : Matrix B B ℂ)
    (hO : O = U.val * Matrix.diagonal (fun i => (a i : ℂ)) * U.valᴴ)
    (hT : T = V.val * Matrix.diagonal (fun j => (b j : ℂ)) * V.valᴴ) :
    (coolingLaw ψ hψ U V).expect (fun i => a i.1 * b i.2) =
      (Matrix.trace (pureState ψ * (O ⊗ₖ T))).re := by
  let W := TensorGate U.val V.val
  let d : A × B → ℝ := fun i => a i.1 * b i.2
  have hd : Matrix.diagonal (fun i => (a i : ℂ)) ⊗ₖ Matrix.diagonal (fun j => (b j : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_kronecker_diagonal]
    congr 1
    ext ⟨i, j⟩
    simp [d]
  have hdiag : O ⊗ₖ T = W * Matrix.diagonal (fun i => (d i : ℂ)) * Wᴴ := by
    symm
    simp only [hO, hT, W, TensorGate, Matrix.conjTranspose_kronecker, ← hd]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [hdiag, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  let R := Wᴴ * pureState ψ * W
  change ∑ i, (R i i).re * d i = (Matrix.trace (R * Matrix.diagonal fun i => (d i : ℂ))).re
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- The local spectral measurements for Theorem 4 attain the shot bound
for virtual cooling. Each sample measures one purification. -/
theorem cooling_phys (ψ : Matrix A B ℂ) (hψ : (pureState ψ).trace = 1)
    (O : Matrix A A ℂ) (t : ℕ) (hO : O.IsHermitian)
    (hT : (traceFirst (pureState ψ) ^ t).IsHermitian)
    {C ε η : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hη : 0 < η)
    (hbound : ∀ i : A × B, |hO.eigenvalues i.1 * hT.eigenvalues i.2| ≤ C) :
    (coolingLaw ψ hψ hO.eigenvectorUnitary hT.eigenvectorUnitary).probEvent
      (L := coolingShots C ε η) (fun ω => ε < |FinDist.avg
        (fun i : A × B => hO.eigenvalues i.1 * hT.eigenvalues i.2) ω -
          (Matrix.trace (O * traceSecond (pureState ψ) ^ (t + 1))).re|) ≤ η := by
  apply cooling_shots ψ O t _ _ hC hε hη hbound
  apply cooling_law_mean
  · exact hO.spectral_theorem
  · exact hT.spectral_theorem

end Qatlib.Papers.PurifyLearn24.MainResults
