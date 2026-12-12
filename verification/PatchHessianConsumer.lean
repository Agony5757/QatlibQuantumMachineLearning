module

import QatlibQuantumMachineLearning.Papers.PatchLoss25.PatchCircuitAndLoss
import QatlibQuantumMachineLearning.Papers.PatchLoss25.PatchHessian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.PatchLoss25

namespace QatlibQuantumMachineLearning.Verification.PatchLoss25

/-- The true mixed Hessian between independent blocks is entirely due to the loss curvature. -/
theorem cross_block {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : ι → E → F} {C : F → ℝ}
    (hy : ∀ p, ContDiff ℝ 2 (y p)) (hC : ContDiff ℝ 2 C) (x u v : E)
    (j k : ι) (hne : j ≠ k) (hu : ∀ p, p ≠ j → ∀ t, fderiv ℝ (y p) t u = 0)
    (hv : ∀ p, p ≠ k → ∀ t, fderiv ℝ (y p) t v = 0) :
    fderiv ℝ (fderiv ℝ (C ∘ patchMean y)) x u v =
      (Fintype.card ι : ℝ)⁻¹ ^ 2 *
        fderiv ℝ (fderiv ℝ C) (patchMean y x) (fderiv ℝ (y j) x u) (fderiv ℝ (y k) x v) := by
  obtain ⟨h, hz⟩ := independent_patch_hessian hy hC x u v j k hu hv
  rw [h, hz hne, map_zero, mul_zero, add_zero]

/-- One active patch induces a gradient rescaled by the whole patch count. -/
theorem local_gradient {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : ι → E → F} {C : F → ℝ} (hy : ∀ p, Differentiable ℝ (y p))
    (hC : Differentiable ℝ C) (x u : E) (j : ι)
    (hu : ∀ p, p ≠ j → fderiv ℝ (y p) x u = 0) :
    fderiv ℝ (C ∘ patchMean y) x u =
      (Fintype.card ι : ℝ)⁻¹ * fderiv ℝ C (patchMean y x) (fderiv ℝ (y j) x u) := by
  rw [patch_gradient hy hC, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun p _ => hu p)]

/-- For a shared local bias direction, the support size enters both prefactors. -/
theorem local_curvature {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : ι → E → F} {C : F → ℝ}
    (hy : ∀ p, Differentiable ℝ (y p)) (hy' : ∀ p, Differentiable ℝ (fderiv ℝ (y p)))
    (hC : Differentiable ℝ C) (hC' : Differentiable ℝ (fderiv ℝ C))
    (x u : E) (s : Finset ι) (A D : ℝ)
    (hoff : ∀ p, p ∉ s → fderiv ℝ (y p) x u = 0)
    (hoff' : ∀ p, p ∉ s → fderiv ℝ (fderiv ℝ (y p)) x u u = 0)
    (hon : ∀ p ∈ s, ‖fderiv ℝ (y p) x u‖ ≤ A)
    (hon' : ∀ p ∈ s, ‖fderiv ℝ (fderiv ℝ (y p)) x u u‖ ≤ D) :
    ‖fderiv ℝ (fderiv ℝ (C ∘ patchMean y)) x u u‖ ≤
      (Fintype.card ι : ℝ)⁻¹ ^ 2 *
        (‖fderiv ℝ (fderiv ℝ C) (patchMean y x)‖ * (s.card * A) * (s.card * A)) +
      (Fintype.card ι : ℝ)⁻¹ * (‖fderiv ℝ C (patchMean y x)‖ * (s.card * D)) := by
  have h := patch_sum_bound (fun p => fderiv ℝ (y p) x u) s hoff hon
  exact patch_hessian_bound hy hy' hC hC' x u u h h
    (patch_sum_bound (fun p => fderiv ℝ (fderiv ℝ (y p)) x u u) s hoff' hon')

/-- With every patch reading cos θ, the curvature at 0 is −1 for every positive patch count. -/
theorem cosine_shared (ι : Type*) [Fintype ι] [Nonempty ι] :
    fderiv ℝ (fderiv ℝ ((id : ℝ → ℝ) ∘ patchMean (fun _ : ι => Real.cos))) 0 1 1 = -1 := by
  rw [shared_patch_hessian, Function.id_comp]
  have hc : ContDiff ℝ 2 Real.cos := Real.contDiff_cos
  have hd := ((hc.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) 0
  have he := fderiv_clm_apply hd (differentiableAt_const (c := (1 : ℝ)))
  have hfun : (fun x => fderiv ℝ Real.cos x 1) = fun x => -Real.sin x :=
    funext fun _ => Real.deriv_cos
  rw [hfun] at he
  have he' := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) he
  simp only [fderiv_apply_one_eq_deriv, deriv.fun_neg, Real.deriv_sin, Real.cos_zero,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, deriv_const', map_zero, zero_add] at he'
  exact he'.symm

/-- The largest configuration in Table 2 has 155,648 angles and 196 shared biases. -/
theorem table_two_endpoint :
    Fintype.card (Fin 16 × TrainSlot 200) = 155648 ∧
    Fintype.card ((Fin 16 × TrainSlot 200) ⊕ (Fin 14 × Fin 14)) = 155844 := by
  exact distributed_parameter_counts 16 200 (by decide)

/-- The Figure A1 depth-`d` 8-qubit circuit is unitary and every Pauli readout lies in `[-1, 1]`. -/
theorem figure_a1_unitary_and_bounded (d : ℕ)
    (x : Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ) (Φ : TrainSlot d → ℝ) (k : Fin 10) :
    patchCircuit d x Φ ∈ Matrix.unitaryGroup (Qatlib.Foundations.PureStateMath.Reg 8) ℂ ∧
    |patchReadout d x Φ k| ≤ 1 :=
  ⟨patchCircuit_unitary d x Φ, patchReadout_abs_le_one d x Φ k⟩

/-- The `c = 100` scaled softmax cross-entropy loss has uniform global gradient norm ≤ 200,
Hessian norm ≤ 20000, and positive-semidefinite curvature everywhere. -/
theorem scaled_ce_global_constants (label : Fin 10) (y u : Fin 10 → ℝ) :
    ‖fderiv ℝ (scaledCrossEntropyLoss 100 label) y‖ ≤ 200 ∧
    ‖fderiv ℝ (fderiv ℝ (scaledCrossEntropyLoss 100 label)) y‖ ≤ 20000 ∧
    0 ≤ fderiv ℝ (fderiv ℝ (scaledCrossEntropyLoss 100 label)) y u u := by
  obtain ⟨hg, hh, hpsd⟩ := scaledCrossEntropyLoss_deriv_bounds (K := Fin 10) 100 label y
  exact ⟨hg.trans_eq (by norm_num), hh.trans_eq (by norm_num), hpsd u⟩

/-- End-to-end consumer invocation of `distributed_qnn_scaled_ce_hessian` for the 8-qubit
Figure A1 architecture averaged across `n` patches under `c = 100` softmax cross-entropy. -/
theorem figure_a1_distributed_hessian {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (label : Fin 10)
    (x : ι → E → Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ)
    (Φ : ι → E → TrainSlot d → ℝ)
    (hx : ∀ p b r l q, ContDiff ℝ 2 fun θ => x p θ b r l q)
    (hΦ : ∀ p s, ContDiff ℝ 2 fun θ => Φ p θ s)
    (θ u v : E) {A B D : ℝ}
    (hu : ‖∑ p, fderiv ℝ (fun t => patchReadout d (x p t) (Φ p t)) θ u‖ ≤ A)
    (hv : ‖∑ p, fderiv ℝ (fun t => patchReadout d (x p t) (Φ p t)) θ v‖ ≤ B)
    (huv : ‖∑ p, fderiv ℝ (fderiv ℝ (fun t => patchReadout d (x p t) (Φ p t))) θ u v‖ ≤ D) :
    let y : ι → E → Fin 10 → ℝ := fun p t => patchReadout d (x p t) (Φ p t)
    let C : (Fin 10 → ℝ) → ℝ := scaledCrossEntropyLoss 100 label
    ‖fderiv ℝ (fderiv ℝ (C ∘ patchMean y)) θ u v‖ ≤
      (Fintype.card ι : ℝ)⁻¹ ^ 2 * (20000 * A * B) +
      (Fintype.card ι : ℝ)⁻¹ * (200 * D) :=
  (distributed_qnn_scaled_ce_hessian d label x Φ hx hΦ θ u v hu hv huv).2

end QatlibQuantumMachineLearning.Verification.PatchLoss25
