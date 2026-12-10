module

import QatlibQuantumMachineLearning.Papers.ScramblerGrad.Concentration
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open QatlibQuantumMachineLearning.Papers.ScramblerGrad

private def observable : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def generator : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def basisState : Fin 2 → ℂ := ![1, 0]

example {J : Type*} [Fintype J] (weight : J → ℝ) (target : J → Matrix.unitaryGroup (Fin 2) ℂ)
    (hFirst : MatchesFirstMoment weight target) (hSecond : MatchesSecondMoment weight target)
    (U : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (atIdentity : U 0 = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (Fin 2) (Fin 2) ℂ) i j)
      (((-Complex.I) • generator * (U 0 : Matrix (Fin 2) (Fin 2) ℂ)) i j) 0) :
    let g := fun s => deriv (fun t => learningCost observable (pureDensity basisState) (U t) (target s)) 0
    let v := (∑ s, weight s * (g s)^2) - (∑ s, weight s * g s)^2
    v = 4 / 3 ∧ v ≤ 2 := by
  have hH : observable.IsHermitian := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [observable, Matrix.conjTranspose_apply]
  have hG : generator.IsHermitian := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [generator, Matrix.conjTranspose_apply]
  have hψ : star basisState ⬝ᵥ basisState = 1 := by
    norm_num [basisState, dotProduct, Fin.sum_univ_two, Pi.star_apply]
  have hZ2 : observable * observable = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [observable, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hX2 : generator * generator = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [generator, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hcoef : traceCoefficient observable = 2 / 3 := by
    rw [traceCoefficient, pow_two observable, hZ2]
    norm_num [observable, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have htrace : (pureDensity basisState * generator).trace = 0 := by
    rw [pureDensity, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
    norm_num [generator, basisState, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.star_apply]
  have hnorm : (pureDensity basisState).trace = 1 := by
    rw [pureDensity, Matrix.trace_vecMulVec, dotProduct_comm, hψ]
  have hvar : generatorVariance generator basisState = 1 := by
    rw [generatorVariance, pow_two generator, hX2, Matrix.mul_one, hnorm, htrace]
    norm_num
  have h := finite_design_gradient_variance weight target hFirst hSecond observable generator
    hH hG U 0 basisState hψ hU
  dsimp only at h ⊢
  have hone : ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  rw [atIdentity, hone, Matrix.one_mulVec, hcoef, hvar] at h
  norm_num at h
  refine ⟨h, ?_⟩
  have htrScale : (observable ^ 2).trace.re ≤ 1 * (Fintype.card (Fin 2) : ℝ) := by
    rw [pow_two, hZ2]
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hGenScale : ‖generator ^ 2‖ ≤ 1 := by
    rw [pow_two, hX2, norm_one]
  have hbound := finite_gradient_variance_le weight target hFirst hSecond observable generator
    hH hG U 0 basisState hψ hU (by decide) 1 1 htrScale hGenScale
  norm_num at hbound
  linarith only [hbound]
