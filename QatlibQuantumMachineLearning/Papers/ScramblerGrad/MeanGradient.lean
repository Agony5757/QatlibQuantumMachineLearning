module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {J N : Type*} [Fintype J] [Fintype N] [DecidableEq N]

/-- A finite weighted unitary design matches the Haar first conjugation moment
when its average conjugation sends each matrix to its normalized trace times the identity. -/
def MatchesFirstMoment (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ) : Prop :=
  ∀ H : Matrix N N ℂ,
    (∑ j, (weight j : ℂ) • ((target j : Matrix N N ℂ) * H *
      (target j : Matrix N N ℂ).conjTranspose)) =
        (H.trace / Fintype.card N : ℂ) • 1

/-- The real cost of Eq. (4), written in cyclic trace form for the input
density matrix and the unitary ansatz output. -/
def learningCost (H ρ : Matrix N N ℂ) (U V : Matrix.unitaryGroup N ℂ) : ℝ :=
  (((V : Matrix N N ℂ) * H * (V : Matrix N N ℂ).conjTranspose) *
    ((U : Matrix N N ℂ) * ρ * (U : Matrix N N ℂ).conjTranspose)).trace.re

private theorem cost_sum (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ)
    (hdesign : MatchesFirstMoment weight target) (H ρ : Matrix N N ℂ)
    (hρ : ρ.trace = 1) (U : Matrix.unitaryGroup N ℂ) :
    ∑ j, weight j * learningCost H ρ U (target j) = (H.trace / Fintype.card N).re := by
  let X := (U : Matrix N N ℂ) * ρ * (U : Matrix N N ℂ).conjTranspose
  have hu : (U : Matrix N N ℂ).conjTranspose * (U : Matrix N N ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.property
  have hx : X.trace = 1 := by
    dsimp [X]
    rw [Matrix.trace_mul_comm, ← mul_assoc, hu, one_mul, hρ]
  let A (j : J) := (target j : Matrix N N ℂ) * H *
    (target j : Matrix N N ℂ).conjTranspose
  change ∑ j, weight j * ((A j * X).trace).re = (H.trace / Fintype.card N).re
  calc
    _ = (∑ j, ((weight j : ℂ) • A j * X).trace).re := by
      change ∑ j, weight j * ((A j * X).trace).re =
        Complex.reLm (∑ j, ((weight j : ℂ) • A j * X).trace)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mul_assoc, Matrix.trace_smul]
      simp [Complex.mul_re]
    _ = (((∑ j, (weight j : ℂ) • A j) * X).trace).re := by
      rw [Finset.sum_mul, Matrix.trace_sum]
    _ = _ := by
      rw [show (∑ j, (weight j : ℂ) • A j) = (H.trace / Fintype.card N : ℂ) • 1
        from hdesign H, smul_mul_assoc, one_mul, Matrix.trace_smul, hx, smul_eq_mul, mul_one]

/-- Proposition 1 for finite weighted designs. Along any differentiable
parameter slice of the unitary ansatz, the target-averaged cost derivative is zero.
Only the first moment of the design is needed. -/
theorem mean_cost_deriv_zero (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ)
    (hdesign : MatchesFirstMoment weight target) (H ρ : Matrix N N ℂ)
    (hρ : ρ.trace = 1) (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (g : J → ℝ)
    (hgrad : ∀ j, HasDerivAt (fun t => learningCost H ρ (U t) (target j)) (g j) θ) :
    ∑ j, weight j * g j = 0 := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hgrad j).const_mul (weight j))
  have heq : (fun t => ∑ j, weight j * learningCost H ρ (U t) (target j)) =
      (fun _ : ℝ => (H.trace / Fintype.card N).re) := by
    funext t
    exact cost_sum weight target hdesign H ρ hρ (U t)
  rw [heq] at hsum
  exact hsum.unique (hasDerivAt_const θ (H.trace / Fintype.card N).re)

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
