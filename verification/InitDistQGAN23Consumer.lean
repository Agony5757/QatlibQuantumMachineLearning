module

import QatlibQuantumMachineLearning.Papers.InitDistQGAN23.ProductBornAndLabelReplacement

/-! Ordinary consumer for `InitDistQGAN23` (`arXiv:2306.12303v2`). -/

set_option autoImplicit false

namespace InitDistQGAN23Consumer

open QatlibQuantumMachineLearning.Papers.InitDistQGAN23
open scoped BigOperators Matrix

example (θ₁ θ₂ : ℝ) (θ : Fin 3 → ℝ) (σ : (Fin 3 → Bool) ≃ (Fin 3 → Bool)) :
    ryGate θ₁ * ryGate θ₂ = ryGate (θ₁ + θ₂) ∧
      (∑ x : Fin 3 → Bool, bornDist θ x = 1) ∧
      (∑ y : Fin 3 → Bool, relabeled θ σ y = 1) := by
  have h := eq4_eq14_to_eq16_ry_group_and_born_normalization θ₁ θ₂ θ σ
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩

example (u : ℕ → ℝ) (hu0 : 0 < u 0) (n : ℕ)
    (hr : ∀ i ∈ Finset.Icc 1 n, 1 / 2 ≤ u i / u (i - 1) ∧ u i / u (i - 1) ≤ 1)
    (r : ℝ) (hr2 : 1 / 2 ≤ r) (hr1 : r ≤ 1) :
    Real.pi / 2 < printedAngle (1 / 2 : ℝ) ∧
      ryProb (printedAngle (1 / 2 : ℝ)) false = 1 / 4 ∧
      (0 ≤ correctedAngle r ∧ correctedAngle r ≤ Real.pi / 2) ∧
      ryProb (correctedAngle r) false = r ∧
      (∏ i ∈ Finset.Icc 1 n, condRatio u i = u n / u 0) := by
  by_cases h1 : r = 1
  · subst h1
    have h := algorithm1_errata_e001_e002_and_corrected_rule u hu0 n hr (1 / 2) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨h.2.1.2, h.2.2.1.2.1, ?_, ?_, h.2.2.2.2.2.2.2⟩
    · unfold correctedAngle
      rw [Real.sqrt_one, Real.arccos_one]
      exact ⟨by norm_num, by linarith [Real.pi_pos]⟩
    · unfold ryProb ryAmp correctedAngle
      simp [Real.arccos_one]
  · have hlt : r < 1 := lt_of_le_of_ne hr1 h1
    have h := algorithm1_errata_e001_e002_and_corrected_rule u hu0 n hr r 1
      hr2 hr1 (by norm_num) (by norm_num) hlt
    exact ⟨h.2.1.2, h.2.2.1.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end InitDistQGAN23Consumer
