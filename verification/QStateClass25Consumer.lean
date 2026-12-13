module

import QatlibQuantumMachineLearning.Papers.QStateClass25.DilationCircuitsAndSeparability

/-! Ordinary consumer for `QStateClass25` (`arXiv:2504.06622v1`). -/

set_option autoImplicit false

namespace QStateClass25Consumer

open QatlibQuantumMachineLearning.Papers.QStateClass25
open scoped Matrix

example (nf α β p : ℝ) (hnf0 : 0 ≤ nf) (hnf1 : nf ≤ 1) (hp0 : -1 ≤ p) (hp1 : p ≤ 1) :
    (adK0 nf)ᴴ * adK0 nf + (adK1 nf)ᴴ * adK1 nf = 1 :=
  (eq4_to_eq8_kraus_completeness nf α β p hnf0 hnf1 hp0 hp1).1

example (K DL DR : Matrix (Fin 2) (Fin 2) ℂ)
    (hDR_h : DRᴴ = DR) (hDL_h : DLᴴ = DL)
    (hR : Kᴴ * K + DR * DR = 1) (hL : K * Kᴴ + DL * DL = 1)
    (hint : K * DR = DL * K)
    (nf q0 : ℝ) (hnf0 : 0 ≤ nf) (hnf1 : nf ≤ 1) (hq0 : 0 ≤ q0) (hq1 : q0 ≤ 1) :
    (blockDilation K DL DR)ᴴ * blockDilation K DL DR = 1 ∧ (adDR1 0)ᴴ ≠ adDL1 0 := by
  have h := eq9_to_eq13_block_dilation_unitarity_and_erratum_e001 K DL DR hDR_h hDL_h hR hL hint
    nf q0 hnf0 hnf1 hq0 hq1
  exact ⟨h.1.1, h.2.2.2.2.2.1⟩

example (α β : ℂ) (nf q0 : ℝ) (hnf0 : 0 ≤ nf) (hnf1 : nf ≤ 1) (hq0 : 0 ≤ q0) (hq1 : q0 ≤ 1) :
    twoQubitDet (blockDilation (rtnK0 q0) (rtnK0 (1 - q0)) (rtnK0 (1 - q0)) *ᵥ
      fun p => if p.1 = 0 then (if p.2 = 0 then α else β) else 0) = 0 :=
  (fig2A_two_qubit_separability_constraints α β nf q0 hnf0 hnf1 hq0 hq1).2.2.1

example (a b n1 n2 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hn10 : 0 ≤ n1) (hn11 : n1 ≤ 1) (hn20 : 0 ≤ n2) (hn21 : n2 ≤ 1) :
    a ^ 2 + b ^ 2 + 2 * a * b * n1 = 1 - 2 * a * b * (1 - n1) :=
  (fig2B_three_qubit_purity_classes a b n1 n2 ha hb hab hn10 hn11 hn20 hn21).1

end QStateClass25Consumer
