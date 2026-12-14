module

import QatlibQuantumMachineLearning.Papers.NuclearSpinQK19.NMREchoKernel

/-! Ordinary consumer for `NuclearSpinQK19` (`arXiv:1911.12021v1`). -/

namespace NuclearSpinQK19Consumer

open scoped Matrix
open QatlibQuantumMachineLearning.Papers.NuclearSpinQK19

example {d : ℕ} (Iz Ui Uj : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (magFeature Iz Ui * magFeature Iz Uj) =
      Matrix.trace ((Ujᴴ * Ui) * Iz * (Ujᴴ * Ui)ᴴ * Iz) :=
  magnetization_gram_psd_and_echo_identity.2.2 Iz Ui Uj

example {d : ℕ} (Iz Ui Uj : Matrix (Fin d) (Fin d) ℂ)
    (hIz : Iz.IsHermitian) (hUi : Uiᴴ * Ui = 1) (hUj : Ujᴴ * Uj = 1) :
    |nmrKernel Iz Ui Uj| ≤ hsNormSq Iz :=
  (magnetization_gram_psd_and_echo_identity.2.1 Iz Ui Uj hIz hUi hUj).2

example {d : ℕ} (Iz Ui Uj R : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ)
    (hd : 0 < d) (hIz : Iz.IsHermitian) (hR : R.IsHermitian) (htr0 : Matrix.trace Iz = 0)
    (hWW' : (Ujᴴ * Ui) * (Ujᴴ * Ui)ᴴ = 1) (hW'W : (Ujᴴ * Ui)ᴴ * (Ujᴴ * Ui) = 1) :
    |(Matrix.trace ((Ujᴴ * Ui) * (((1 / (d : ℝ) : ℝ) : ℂ) • (1 + (ε : ℂ) • Iz + R)) *
        (Ujᴴ * Ui)ᴴ * Iz)).re - (ε / (d : ℝ)) * nmrKernel Iz Ui Uj| ≤
      (1 / (d : ℝ)) * Real.sqrt (hsNormSq R) * Real.sqrt (hsNormSq Iz) :=
  (thermal_linear_response_and_remainder_bound Iz Ui Uj R ε hd hIz hR htr0 hWW' hW'W).2

example {d : ℕ} (Iz V₀ : Matrix (Fin d) (Fin d) ℂ) (Rz : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (h0 : Rz 0 = 1) (hadd : ∀ x y, Rz (x + y) = Rz x * Rz y)
    (hadj : ∀ x, (Rz x)ᴴ = Rz (-x)) (hcomm : ∀ x, Rz x * Iz = Iz * Rz x) (x y : ℝ) :
    nmrKernel Iz (Rz x * V₀ * (Rz x)ᴴ) (Rz y * V₀ * (Rz y)ᴴ) =
      nmrKernel Iz (Rz (x - y) * V₀ * (Rz (x - y))ᴴ) (Rz 0 * V₀ * (Rz 0)ᴴ) :=
  ((phase_covariance_and_shift_invariance Iz V₀ Rz h0 hadd hadj hcomm).2.1 x y).1

end NuclearSpinQK19Consumer
