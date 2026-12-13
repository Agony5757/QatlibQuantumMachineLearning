module

import QatlibQuantumMachineLearning.Papers.ClassicalNTK25.CliffordNTKEstimation

/-! Ordinary consumer for `ClassicalNTK25` (`arXiv:2508.04498v2`). -/

set_option autoImplicit false

namespace ClassicalNTK25Consumer

open QatlibQuantumMachineLearning.Papers.ClassicalNTK25
open scoped Matrix BigOperators
open Complex Matrix

example (A B C θ : ℝ) :
    HasDerivAt (fun t => A + B * Real.cos t + C * Real.sin t)
      ((1 / 2 : ℝ) * ((A + B * Real.cos (θ + Real.pi / 2) + C * Real.sin (θ + Real.pi / 2)) -
        (A + B * Real.cos (θ - Real.pi / 2) + C * Real.sin (θ - Real.pi / 2)))) θ :=
  (lemma1_and_prop2_second_moment_matching A B C θ 0 0 1 0 0).1

example {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Matrix α α ℂ) (hPh : Pᴴ = P) (hP2 : P * P = 1) (hanti : P * Q = -(Q * P)) :
    (pauliRot P (Real.pi / 2))ᴴ * Q * pauliRot P (Real.pi / 2) = Complex.I • (P * Q) ∧
      (pauliRot P Real.pi)ᴴ * Q * pauliRot P Real.pi = -Q :=
  ⟨((lemma2_to_lemma6_clifford_conjugation_and_ops P Q hPh hP2 0 1 1 1 1 1 (by decide)).2.1 hanti).2.2.1,
   ((lemma2_to_lemma6_clifford_conjugation_and_ops P Q hPh hP2 0 1 1 1 1 1 (by decide)).2.1 hanti).2.2.2.1⟩

example :
    (8 * (1 : ℝ) ^ 2 * 10 ^ 2) / (3 * 40 ^ 2) * Real.log (2 / (2 * Real.exp (-6))) = 1 ∧
      ∀ k : Fin 4,
        (40 : ℝ) ≤ |((1 / 2 : ℝ) * ((∑ _j : Fin 10, Real.cos (fourAngle k + Real.pi / 2)) -
          (∑ _j : Fin 10, Real.cos (fourAngle k - Real.pi / 2)))) ^ 2 - 50| :=
  ⟨erratum_e001_theorem3_counterexample.2.2.2.2.1,
   fun k => (erratum_e001_theorem3_counterexample.2.2.2.2.2 k).2⟩

example (L m eps delta N : ℝ)
    (hL : 0 < L) (hm : 0 < m) (heps : 0 < eps) (hd0 : 0 < delta)
    (hN : (8 * L ^ 2 * m ^ 4) / (3 * eps ^ 2) * Real.log (2 / delta) ≤ N) :
    2 * Real.exp (-(3 * N * eps ^ 2) / (8 * L ^ 2 * m ^ 4)) ≤ delta :=
  (corrected_ntk_concentration_and_theorem4_perturbation L m eps delta 1 1 N
    hL hm heps hd0 (by norm_num) (by norm_num) 0 0 0 0 0 0 0
    (by norm_num) (by norm_num) (by norm_num)).1 hN

end ClassicalNTK25Consumer
