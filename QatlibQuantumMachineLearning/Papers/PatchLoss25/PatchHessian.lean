module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Positivity

/-!
# Hessian of a loss on averaged patch predictions

Equations (2), (4) and (5) of arXiv:2504.19239v2. A single input image is fixed.
All patch readouts have the same parameter domain, so shared positional biases
and independent circuit parameters are covered by the same derivative formula.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.PatchLoss25

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Average of the vector readouts of all patches, as a function of the parameters. -/
noncomputable def patchMean (y : ι → E → F) : E → F :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ p, y p

private theorem mean_diff {y : ι → E → F} (hy : ∀ p, Differentiable ℝ (y p)) :
    Differentiable ℝ (patchMean y) :=
  (Differentiable.sum (u := Finset.univ) (fun p _ => hy p)).const_smul _

private theorem mean_deriv {y : ι → E → F} (hy : ∀ p, Differentiable ℝ (y p)) :
    fderiv ℝ (patchMean y) = patchMean (fun p => fderiv ℝ (y p)) := by
  funext x
  have h : ∀ p ∈ Finset.univ, DifferentiableAt ℝ (y p) x := fun p _ => hy p x
  unfold patchMean
  rw [fderiv_const_smul (DifferentiableAt.sum h), fderiv_sum h]
  simp only [Pi.smul_apply, Finset.sum_apply]

private theorem chain_hessian {y : E → F} {C : F → ℝ}
    (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (fderiv ℝ y))
    (hC : Differentiable ℝ C) (hC' : Differentiable ℝ (fderiv ℝ C)) (x u v : E) :
    fderiv ℝ (fderiv ℝ (C ∘ y)) x u v =
      fderiv ℝ (fderiv ℝ C) (y x) (fderiv ℝ y x u) (fderiv ℝ y x v) +
        fderiv ℝ C (y x) (fderiv ℝ (fderiv ℝ y) x u v) := by
  have h : fderiv ℝ (C ∘ y) =
      fun t => ((fderiv ℝ C ∘ y) t).comp (fderiv ℝ y t) :=
    funext fun t => fderiv_comp t (hC (y t)) (hy t)
  rw [h, fderiv_clm_comp ((hC'.comp hy) x) (hy' x),
    fderiv_comp x (hC' (y x)) (hy x), add_comm]
  rfl

/-- Equation (4) in any parameter direction, with all active patches retained. -/
theorem patch_gradient {y : ι → E → F} {C : F → ℝ}
    (hy : ∀ p, Differentiable ℝ (y p)) (hC : Differentiable ℝ C) (x u : E) :
    fderiv ℝ (C ∘ patchMean y) x u =
      (Fintype.card ι : ℝ)⁻¹ *
        fderiv ℝ C (patchMean y x) (∑ p, fderiv ℝ (y p) x u) := by
  rw [fderiv_comp x (hC _) (mean_diff hy x), mean_deriv hy]
  simp [patchMean, Finset.sum_apply]

/-- Equation (5): evaluate both actual Fréchet derivatives in directions `u` and `v`.
The outer loss can include the logit rescaling in (3) and the final classifier loss. -/
theorem patch_hessian {y : ι → E → F} {C : F → ℝ}
    (hy : ∀ p, Differentiable ℝ (y p)) (hy' : ∀ p, Differentiable ℝ (fderiv ℝ (y p)))
    (hC : Differentiable ℝ C) (hC' : Differentiable ℝ (fderiv ℝ C)) (x u v : E) :
    fderiv ℝ (fderiv ℝ (C ∘ patchMean y)) x u v =
      (Fintype.card ι : ℝ)⁻¹ ^ 2 *
        fderiv ℝ (fderiv ℝ C) (patchMean y x)
          (∑ p, fderiv ℝ (y p) x u) (∑ p, fderiv ℝ (y p) x v) +
      (Fintype.card ι : ℝ)⁻¹ *
        fderiv ℝ C (patchMean y x) (∑ p, fderiv ℝ (fderiv ℝ (y p)) x u v) := by
  have hm : Differentiable ℝ (fderiv ℝ (patchMean y)) := by
    rw [mean_deriv hy]
    exact mean_diff hy'
  rw [chain_hessian (mean_diff hy) hm hC hC', mean_deriv hy, mean_deriv hy']
  simp [patchMean, Finset.sum_apply, sq, mul_assoc, Finset.mul_sum]

/-- Suppression requires controlling both sums of first derivatives and the
sum of second derivatives. The loss constants are their actual operator norms. -/
theorem patch_hessian_bound {y : ι → E → F} {C : F → ℝ}
    (hy : ∀ p, Differentiable ℝ (y p)) (hy' : ∀ p, Differentiable ℝ (fderiv ℝ (y p)))
    (hC : Differentiable ℝ C) (hC' : Differentiable ℝ (fderiv ℝ C)) (x u v : E)
    {A B D : ℝ}
    (hu : ‖∑ p, fderiv ℝ (y p) x u‖ ≤ A)
    (hv : ‖∑ p, fderiv ℝ (y p) x v‖ ≤ B)
    (huv : ‖∑ p, fderiv ℝ (fderiv ℝ (y p)) x u v‖ ≤ D) :
    ‖fderiv ℝ (fderiv ℝ (C ∘ patchMean y)) x u v‖ ≤
      (Fintype.card ι : ℝ)⁻¹ ^ 2 * (‖fderiv ℝ (fderiv ℝ C) (patchMean y x)‖ * A * B) +
      (Fintype.card ι : ℝ)⁻¹ * (‖fderiv ℝ C (patchMean y x)‖ * D) := by
  rw [patch_hessian hy hy' hC hC']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_left
      ((fderiv ℝ (fderiv ℝ C) (patchMean y x)).le_of_opNorm₂_le_of_le le_rfl hu hv)
      (sq_nonneg _)
  · rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left
      ((fderiv ℝ C (patchMean y x)).le_opNorm_of_le huv) (by positivity)

/-- A patch with identically vanishing first derivative in direction `v`
contributes no mixed second derivative in that direction. -/
private theorem inactive_second {f : E → F} (hf : Differentiable ℝ (fderiv ℝ f))
    (x u v : E) (hv : ∀ t, fderiv ℝ f t v = 0) :
    fderiv ℝ (fderiv ℝ f) x u v = 0 := by
  have he : (fun t => fderiv ℝ f t v) = fun _ => (0 : F) := funext hv
  have h := fderiv_clm_apply (hf x) (differentiableAt_const (c := v))
  rw [he] at h
  simpa using (congrArg (fun A : E →L[ℝ] F => A u) h).symm

omit [NormedSpace ℝ F] in
/-- Restrict the active summands to a local support. A direction affecting `s.card`
patches with norm at most `A` can contribute at most `s.card * A` in total. -/
theorem patch_sum_bound (z : ι → F) (s : Finset ι) {A : ℝ}
    (hoff : ∀ p, p ∉ s → z p = 0) (hon : ∀ p ∈ s, ‖z p‖ ≤ A) :
    ‖∑ p, z p‖ ≤ (s.card : ℝ) * A := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun p _ hp => hoff p hp)]
  exact (norm_sum_le s z).trans ((Finset.sum_le_sum hon).trans_eq (by simp))

/-- Equation (6), assuming each chosen direction acts on just one patch.
The mixed derivative of the readout vanishes across distinct patches. -/
theorem independent_patch_hessian {y : ι → E → F} {C : F → ℝ}
    (hy : ∀ p, ContDiff ℝ 2 (y p)) (hC : ContDiff ℝ 2 C) (x u v : E)
    (j k : ι) (hu : ∀ p, p ≠ j → ∀ t, fderiv ℝ (y p) t u = 0)
    (hv : ∀ p, p ≠ k → ∀ t, fderiv ℝ (y p) t v = 0) :
    fderiv ℝ (fderiv ℝ (C ∘ patchMean y)) x u v =
      (Fintype.card ι : ℝ)⁻¹ ^ 2 *
        fderiv ℝ (fderiv ℝ C) (patchMean y x)
          (fderiv ℝ (y j) x u) (fderiv ℝ (y k) x v) +
      (Fintype.card ι : ℝ)⁻¹ *
        fderiv ℝ C (patchMean y x) (fderiv ℝ (fderiv ℝ (y k)) x u v) ∧
      (j ≠ k → fderiv ℝ (fderiv ℝ (y k)) x u v = 0) := by
  have hy' : ∀ p, Differentiable ℝ (fderiv ℝ (y p)) :=
    fun p => ((hy p).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  constructor
  · rw [patch_hessian (fun p => (hy p).differentiable (by decide)) hy'
      (hC.differentiable (by decide)) ((hC.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun p _ hp => hu p hp x),
        Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun p _ hp => hv p hp x),
        Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
          (fun p _ hp => inactive_second (hy' p) x u v (hv p hp))]
  · intro hne
    rw [(hy k).contDiffAt.isSymmSndFDerivAt (by simp) u v]
    exact inactive_second (hy' k) x v u (hu k hne.symm)

/-- With identical, fully shared readouts, every replication count gives
the original Hessian. The prefactors in (5) alone cannot enforce decay. -/
theorem shared_patch_hessian (ι : Type*) [Fintype ι] [Nonempty ι]
    (f : E → F) (C : F → ℝ) :
    fderiv ℝ (fderiv ℝ (C ∘ patchMean (fun _ : ι => f))) = fderiv ℝ (fderiv ℝ (C ∘ f)) := by
  have h : patchMean (fun _ : ι => f) = f := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    unfold patchMean
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]
  rw [h]

/-- Trainable slots in Figure A1. The three stacks have `3*d-1` ordinary V₁
blocks and a final V₂. Each of the two W blocks has two sequences with four
trainable layers, and each layer carries eight distinct rotation angles. -/
abbrev TrainSlot (d : ℕ) :=
  ((Fin (3 * d - 1) × Fin 2 × Fin 8) ⊕ (Fin 2 × Fin 8)) ⊕
    (Fin 2 × Fin 2 × Fin 4 × Fin 8)

/-- Figure A1 counts per patch: variational angles, fixed feature positions
and CZ gates. The last V₂ block omits the CZ ring. -/
theorem patch_gate_counts (d : ℕ) (hd : 0 < d) :
    Fintype.card (TrainSlot d) = 48 * d + 128 ∧
    Fintype.card (Fin 2 × Fin 2 × Fin 2 × Fin 8) = 64 ∧
    Fintype.card ((Fin (3 * d - 1) ⊕ Fin 2) × Fin 8) = 24 * d + 8 := by
  simp [TrainSlot]
  omega

/-- Table 2 counts only the QNN angles. The 196 shared pixel biases
are indexed once per image grid, independently of the number of patches. -/
theorem distributed_parameter_counts (n d : ℕ) (hd : 0 < d) :
    Fintype.card (Fin n × TrainSlot d) = n * (48 * d + 128) ∧
    Fintype.card ((Fin n × TrainSlot d) ⊕ (Fin 14 × Fin 14)) = n * (48 * d + 128) + 196 := by
  simp [Fintype.card_prod, (patch_gate_counts d hd).1]

end QatlibQuantumMachineLearning.Papers.PatchLoss25
