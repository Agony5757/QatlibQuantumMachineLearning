module

import QatlibQuantumMachineLearning.Papers.SpinQRC25.SpinReservoirDynamics

/-! Ordinary consumer for `SpinQRC25` (`arXiv:2508.12383v2`). -/

set_option autoImplicit false

namespace SpinQRC25Consumer

open QatlibQuantumMachineLearning.Papers.SpinQRC25
open scoped Matrix

example {T1 Tphi p : ℝ} (hT1 : 0 < T1) (hTphi : 0 < Tphi) (hp_lo : -1 ≤ p) (hp_hi : p ≤ 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (lindbladRelax T1 Tphi p ρ) = 0 ∧
    lindbladRelax T1 Tphi p (rhoEq p) = 0 ∧
    lindbladRelax T1 Tphi p ρ 0 1 = -((invT2 T1 Tphi : ℝ) : ℂ) * ρ 0 1 :=
  let h := lindblad_relaxation_equilibrium_and_eqE8 hT1 hTphi hp_lo hp_hi
  ⟨h.1 ρ, h.2.1, (h.2.2.2.1 ρ).1⟩

example {d : ℕ} (U ρ σ : Matrix (Fin d) (Fin d) ℂ) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    Matrix.trace ((U * (ρ - σ) * Uᴴ)ᴴ * (U * (ρ - σ) * Uᴴ)) =
      Matrix.trace ((ρ - σ)ᴴ * (ρ - σ)) :=
  fading_memory_contraction_vs_unitary_invariance.2 U ρ σ hUl hUr

example {N : ℕ} (ν : Fin (N + 1) → ℝ) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
    (q' : Fin N → Bool) (t : ℝ) :
    isingEnergy ν J (consSpin true q') - isingEnergy ν J (consSpin false q') =
      -(2 * Real.pi * ν 0 + Real.pi * ∑ n : Fin N, spinSign (q' n) * J 0 n.succ) :=
  (time_multiplexed_duality_and_ising_eqB3.2.1 ν J q' t).1

end SpinQRC25Consumer
