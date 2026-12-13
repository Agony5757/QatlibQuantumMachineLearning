module

import QatlibQuantumMachineLearning.Papers.QNNDynTrans24.LotkaVolterraAndHaarTransition

/-! Ordinary consumer for `QNNDynTrans24` (`arXiv:2311.18144v2`). -/

set_option autoImplicit false

namespace QNNDynTrans24Consumer

open QatlibQuantumMachineLearning.Papers.QNNDynTrans24

example (η lam C K₀ t : ℝ) (hη : 0 < η) (hlam : 0 < lam) (hC : 0 < C) (hCK : C < K₀) (ht : 0 ≤ t) :
    2 * lam * lvFrozenKernelEps η lam C K₀ t ≤ (K₀ - C) * Real.exp (-(η * C) * t) :=
  (thm1_lotka_volterra_conservation_and_three_branches.2.2.1 η lam C K₀ t hη hlam hC hCK ht).2.2.2.2.2

example (L d O₀ : ℝ) (hL : 0 < L) (hd : 0 < d) (hO : 1 < O₀) :
    thm3PrintedK L d O₀ (O₀ - 1) < 0 ∧ thm3PrintedK L d O₀ (min (1 - O₀) 0) = 0 :=
  let h := thm3_lemma2_restricted_haar_and_erratum_e001.1 L d O₀ hL hd hO
  ⟨h.2.1, h.2.2.2⟩

example (L d trO2 trO3 trO4 : ℝ) (hL : 0 < L) (hd : 1 < d) (htr2 : 0 < trO2) :
    haarVarK0Traceless L d trO2 trO4 / (L * trO2 / (2 * d ^ 2)) ^ 2 = 3 / L + trO4 / trO2 ^ 2 :=
  (lemma4_thm5_haar_moments_and_fluctuation L d trO2 trO3 trO4 1 hL hd htr2).2.2.2

end QNNDynTrans24Consumer
