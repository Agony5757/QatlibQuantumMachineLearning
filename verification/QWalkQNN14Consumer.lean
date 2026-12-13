module

import QatlibQuantumMachineLearning.Papers.QWalkQNN14.HypercubeStochasticQWalk

/-! Ordinary consumer for `QWalkQNN14` (`arXiv:1404.0159v1`). -/

set_option autoImplicit false

namespace QWalkQNN14Consumer

open QatlibQuantumMachineLearning.Papers.QWalkQNN14
open scoped Matrix BigOperators

example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (updateCoin p)ᴴ * updateCoin p = 1 ↔ p = 1 / 2 :=
  (eq9_to_eq11_coin_unitarity_dichotomy 4 (by decide) 0 (by norm_num) (by norm_num) p hp0 hp1).2.2.1

example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (biasedHadamardCoin p)ᴴ * biasedHadamardCoin p = 1 :=
  (eq9_to_eq11_coin_unitarity_dichotomy 4 (by decide) 0 (by norm_num) (by norm_num) p hp0 hp1).2.2.2

example (κ γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρᴴ = ρ) :
    Matrix.trace (gklsGen κ γ 0 (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ρ) = 0 ∧
      (gklsGen κ γ 0 (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ρ)ᴴ =
        gklsGen κ γ 0 (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ρ ∧
      gklsGen κ γ 0 (fun _ : Fin 1 => edgeJump (0 : Fin 2) 1) (basisProj 1) = 0 ∧
      gklsGen κ γ 0 (fun _ : Fin 1 => edgeJump (0 : Fin 2) 1) ρ 1 1 = (γ : ℂ) * ρ 0 0 := by
  have h := eq5_gkls_trace_hermiticity_and_sink_stationarity (α := Fin 2) (ι := Fin 1) κ γ 0
    (by simp) (fun _ => 1) ρ 1 (by simp) (fun _ => 0) (fun _ => 1) (by decide)
  exact ⟨h.1, h.2.1 hρ, h.2.2.1, by simpa using h.2.2.2⟩

example : (∀ x y : Fin 3 → Bool, hammingDist (swap01 x) (swap01 y) = hammingDist x y) ∧
    (∀ x : Fin 3 → Bool, minSinkDist ![false, true, true] ![true, false, true] (swap01 x) =
      minSinkDist ![false, true, true] ![true, false, true] x) ∧
    hammingDist ![false, false, true] ![false, true, true] = 1 :=
  ⟨fig5_fig6_hypercube_symmetry_and_erratum_e001.2.2.2.1,
   fig5_fig6_hypercube_symmetry_and_erratum_e001.2.2.2.2.1,
   fig5_fig6_hypercube_symmetry_and_erratum_e001.2.2.2.2.2.1⟩

end QWalkQNN14Consumer
