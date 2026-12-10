module

import QatlibQuantumMachineLearning.Papers.ScramblerGrad.PureVariance
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Matrix
open QatlibQuantumMachineLearning.Papers.ScramblerGrad

private def σX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def zeroState : Fin 2 → ℂ := ![1, 0]

example : ((densityTangent σX (pureDensity zeroState)) ^ 2).trace = 2 := by
  have hu : star zeroState ⬝ᵥ zeroState = 1 := by
    norm_num [zeroState, dotProduct, Fin.sum_univ_two, Pi.star_apply]
  have hXX : σX * σX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [σX, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have htrace : (pureDensity zeroState * σX).trace = 0 := by
    rw [pureDensity, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
    norm_num [σX, zeroState, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.star_apply]
  have hnorm : (pureDensity zeroState).trace = 1 := by
    rw [pureDensity, Matrix.trace_vecMulVec, dotProduct_comm]
    exact hu
  rw [trace_tangent_square σX zeroState hu, pow_two σX, hXX, mul_one, htrace, hnorm]
  norm_num
