module

import QatlibQuantumMachineLearning.Papers.QNNCapacity19.CapacityBoundAndInterpolation

/-! Ordinary consumer for `QNNCapacity19` (`arXiv:1908.01364v1`). -/

set_option autoImplicit false

namespace QNNCapacity19Consumer

open QatlibQuantumMachineLearning.Papers.QNNCapacity19
open scoped Matrix

example {Θ : Type*} [Fintype Θ] (N m : ℕ)
    (eval : Θ → (Fin N → Fin (2 ^ m))) (hsurj : Function.Surjective eval) :
    2 ^ (N * m) ≤ Fintype.card Θ ∧
    ((N * m : ℕ) : ℝ) ≤ Real.logb 2 (Fintype.card Θ : ℝ) := by
  have h := eq1_capacity_pigeonhole_bound N m eval hsurj
  exact ⟨h.1, h.2.1⟩

example (M m Nw : ℕ) (hm : 0 < m) (hsep : Nw < 2 ^ (2 * M) - 1)
    (Mmax c Ns : ℝ) (hMmax : 0 < Mmax) (hc : 0 < c) (hNs : 0 < Ns) :
    m * Nw < m * ((2 ^ M) ^ 2 - 1) ∧
    (Nw : ℝ) * Real.logb 2 (Mmax / (c / Real.sqrt Ns)) =
      (Nw : ℝ) * (Real.logb 2 (Mmax / c) + (1 / 2 : ℝ) * Real.logb 2 Ns) := by
  have h := quantum_param_and_shot_noise_scaling M m Nw hm hsep Mmax c Ns hMmax hc hNs
  exact ⟨h.2.1, h.2.2⟩

example {N : ℕ} (R_out : Matrix (Fin N) (Fin N) ℝ) (hinv : IsUnit R_out.det)
    (Q₀ Q₁ : Finset ℝ) (hcard : Q₀.card ≤ 2) :
    (∀ y : Fin N → ℝ, ∃! w : Fin N → ℝ, R_out *ᵥ w = y) ∧
    ¬ ∀ y : Fin 2 → ℝ, (∀ i, y i = 0 ∨ y i = 1) →
        ∃ w : Fin 2 → ℝ, w 0 ∈ Q₀ ∧ w 1 ∈ Q₁ ∧ (!![(1 : ℝ), 1; 0, 1]) *ᵥ w = y := by
  have h := supplement_full_rank_interpolation_and_erratum_e001 R_out hinv
  exact ⟨h.1, h.2.2 Q₀ Q₁ hcard⟩

end QNNCapacity19Consumer
