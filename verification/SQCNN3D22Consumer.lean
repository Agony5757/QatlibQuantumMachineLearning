module

import QatlibQuantumMachineLearning.Papers.SQCNN3D22.Scalable3DQCNN

/-! Ordinary consumer for `SQCNN3D22` (`arXiv:2210.09728v1`). -/

set_option autoImplicit false

namespace SQCNN3D22Consumer

open QatlibQuantumMachineLearning.Papers.SQCNN3D22
open scoped Matrix

example (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    (controlledU U)ᴴ * controlledU U = 1 ∧ reuploadSteps 2 4 = 2 :=
  ⟨reuploading_cu_unitarity_and_observable_range.2.2.1 U hU,
   reuploading_cu_unitarity_and_observable_range.2.1.1⟩

example {D M : ℕ} (hD : 1 ≤ D) (hM : 2 ≤ M) (ψ : Fin M → Fin D → ℂ)
    (hnorm : ∀ m : Fin M, (∑ i : Fin D, ‖ψ m i‖ ^ 2) = 1) :
    ((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1)) ≤ rfLoss ψ ∧ rfLoss ψ ≤ 1 :=
  let h := rf_loss_bounds_welch_floor_and_orthogonality.1 hD hM ψ hnorm
  ⟨h.2.2.1, h.2.1⟩

example {C B D M : ℕ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hD : 1 ≤ D) (hM : 2 ≤ M)
    (p : Fin B → Fin C → ℝ) (hp_pos : ∀ b c, 0 < p b c) (hp_le1 : ∀ b c, p b c ≤ 1)
    (ψ : Fin B → Fin M → Fin D → ℂ)
    (hnorm : ∀ b m, (∑ i : Fin D, ‖ψ b m i‖ ^ 2) = 1)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    lam * max 0 (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1))) ≤
      (1 / (B : ℝ)) * ∑ b : Fin B, (crossEntropyLoss (p b) + lam * rfLoss (ψ b)) :=
  (cross_entropy_and_joint_loss_lower_bound hC hB hD hM p hp_pos hp_le1 ψ hnorm lam hlam).2

end SQCNN3D22Consumer
