module

import QatlibQuantumMachineLearning.Papers.PosnerQNN16.PosnerTwoLayerNetwork

/-! Ordinary consumer for `PosnerQNN16` (`arXiv:1601.07137v2`). -/

set_option autoImplicit false

namespace PosnerQNN16Consumer

open QatlibQuantumMachineLearning.Papers.PosnerQNN16
open scoped Matrix BigOperators

example (θ : ℝ) (t : Fin 4) (v : Fin 4 → ℝ) :
    (twoLevelBias (1 : Fin 4) (by decide) θ)ᵀ * twoLevelBias (1 : Fin 4) (by decide) θ = 1 ∧
      (basisSwap t *ᵥ v) t = v 0 :=
  ⟨(twoLevelBias_and_basisSwap_orthogonal (1 : Fin 4) (by decide) θ t v).2.1,
   (twoLevelBias_and_basisSwap_orthogonal (1 : Fin 4) (by decide) θ t v).2.2.2⟩

example (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (f : Fin (2 ^ n) → Fin (2 ^ n)) (b : Fin (2 ^ n))
    (hgt : 1 / Real.sqrt 2 < (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ)) *
      (Real.cos θ ^ (2 ^ n - 1) + ∑ i ∈ Finset.range (2 ^ n - 1), Real.cos θ ^ i * Real.sin θ)) :
    1 / 2 < ((basisSwap (f b) *ᵥ applyBiasSeq θ (2 ^ n - 1) (by
      have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      omega) (fun _ => 1 / Real.sqrt ((2 ^ n : ℕ) : ℝ))) (f b)) ^ 2 :=
  (eq3_target_amplitude_and_success_prob n hn θ f b).2.2.2 hgt

example (n : ℕ) (hn : 1 ≤ n) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧
      1 / Real.sqrt 2 <
        (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ)) *
          (Real.cos θ ^ (2 ^ n - 1) +
            ∑ i ∈ Finset.range (2 ^ n - 1), Real.cos θ ^ i * Real.sin θ) :=
  (eq3_angle_existence_all_n n hn).1

end PosnerQNN16Consumer
