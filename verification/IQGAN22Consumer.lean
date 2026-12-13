module

import QatlibQuantumMachineLearning.Papers.IQGAN22.IQGANFidelityAndCost

/-! Ordinary consumer for `IQGAN22` (`arXiv:2210.16857v2`). -/

set_option autoImplicit false

namespace IQGAN22Consumer

open QatlibQuantumMachineLearning.Papers.IQGAN22

example (θρ θσ : ℝ) (k : ℤ) :
    realFidelity (angleState (θρ + 2 * (k : ℝ) * Real.pi)) (angleState θσ) =
      realFidelity (angleState θρ) (angleState θσ) :=
  (swap_test_and_angle_encoding_periodicity.2.1 θρ θσ k).2

example (a b : Fin 2 → ℝ)
    (ha : (∑ i : Fin 2, a i ^ 2) = 1) (hb : (∑ j : Fin 2, b j ^ 2) = 1) :
    realFidelity (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then 1 / Real.sqrt 2 else 0)
      (fun p => a p.1 * b p.2) ≤ 1 / 2 :=
  (product_generator_reachability_and_bell_obstruction.2.2 a b ha hb).1

example (n b : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (iqganCost n b).twoQG < (eqganCost n b).twoQG ∧
    (iqganCost n b).params < (qugan21Cost n b).params :=
  let h := table3_hardware_cost_comparison n b hn hb
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

end IQGAN22Consumer
