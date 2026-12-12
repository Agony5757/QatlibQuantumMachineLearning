module

public import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LateLayerCounterexample

/-!
# A late gradient that survives at every depth

Section 5.2 of arXiv:2402.08721v6 also asks whether non-unital noise can
permit trainability. Complete damping resets the early qubit. A late Y
rotation converts its longitudinal polarization into a transverse signal.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LateLayerExample

open Matrix

/-- Full damping has zero linear part and meets any positive early cutoff. -/
theorem reset_linear_zero (v : Fin 3 → ℝ) :
    vecNorm (krausCoherenceMatrix normalizedPauli (amplitudeDampingKraus 1) *ᵥ v) = 0 := by
  apply le_antisymm _ (vecNorm_nonneg _)
  simpa using amplitudeDamping_contracts (γ := 1) (by norm_num) le_rfl v

/-- Any nonempty prefix ending in full amplitude damping prepares the ground state. -/
theorem reset_prefix (prefixAngles : List ℝ) (α : ℝ) (ρ : MState (Fin 2)) :
    (run 1 (by norm_num) (by norm_num) (prefixAngles ++ [α]) ρ).M.mat =
      !![1, 0; 0, 0] := by
  induction prefixAngles generalizing ρ with
  | cons θ angles ih => exact ih _
  | nil =>
    let σ := rotZ α ρ
    change MatrixMap.of_kraus (amplitudeDampingKraus 1) (amplitudeDampingKraus 1) σ.M.mat = _
    rw [amplitudeDamping_apply (by norm_num : (0 : ℝ) ≤ 1) le_rfl]
    have ht : σ.M.mat 0 0 + σ.M.mat 1 1 = 1 := by
      rw [← Matrix.trace_fin_two]
      exact σ.tr'
    simp
    exact ht

/-- Kraus matrix of the Pauli Y rotation in the penultimate layer. -/
noncomputable def yGate (θ : ℝ) (_ : Unit) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Real.cos (θ / 2), -Real.sin (θ / 2); Real.sin (θ / 2), Real.cos (θ / 2)]

/-- The real rotation defines a trace-preserving channel. -/
theorem yGate_complete (θ : ℝ) : (∑ k, (yGate θ k)ᴴ * yGate θ k) = 1 := by
  have h : (Real.sin (θ / 2) : ℂ)^2 + (Real.cos (θ / 2) : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  rw [Fintype.sum_unique]
  unfold yGate
  generalize Real.sin (θ / 2) = s, Real.cos (θ / 2) = c at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination h

/-- Full resets in the early layers, then a Y rotation, half damping, identity
and half damping. The Pauli X readout probes the transverse component. -/
noncomputable def resetCost (early : List ℝ) (α θ : ℝ) (ρ : MState (Fin 2)) : ℝ :=
  let σ := run 1 (by norm_num) (by norm_num) (early ++ [α]) ρ
  let U := CPTPMap.of_kraus_CPTPMap (yGate θ) (yGate_complete θ)
  costX (run (1 / 2) (by norm_num) (by norm_num) [0, 0] (U σ))

/-- The reset prefix erases the input dependence and leaves a depth-independent sinusoid. -/
theorem resetCost_formula (early : List ℝ) (α θ : ℝ) (ρ : MState (Fin 2)) :
    resetCost early α θ ρ = Real.sin θ / 2 := by
  unfold resetCost
  rw [two_late_readout]
  change (MatrixMap.of_kraus (yGate θ) (yGate θ)
    (run 1 (by norm_num) (by norm_num) (early ++ [α]) ρ).M.mat 1 0).re = _
  rw [reset_prefix, MatrixMap.of_kraus_eq_sum_conj, LinearMap.sum_apply, Fintype.sum_unique]
  change ((yGate θ () * (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
    (yGate θ ())ᴴ) 1 0).re = _
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa only [show (2 : ℝ) * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  rw [hs]
  unfold yGate
  generalize Real.sin (θ / 2) = s, Real.cos (θ / 2) = c
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The late gradient has magnitude one half at the origin, for every input
and every depth, even though all noise layers strictly contract. -/
theorem resetCost_late_derivative (early : List ℝ) (α : ℝ) (ρ : MState (Fin 2)) :
    deriv (fun θ => resetCost early α θ ρ) 0 = 1 / 2 := by
  simp_rw [resetCost_formula]
  simp

end QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LateLayerExample

namespace QatlibQuantumMachineLearning.Papers.NonUnitalBP24

open Matrix

/-- A deterministic repair of the inference from Eq. (90b) to the scalar
parameter-shift signal in Eq. (59). The displacement after the shifted gate
must survive, and the observable must see its propagated direction. -/
theorem late_gradient_of_overlap {m : ℕ} (T Δ : Matrix (Fin m) (Fin m) ℝ)
    (w d h : Fin m → ℝ) {pt pl pw σ δ α : ℝ}
    (hpt : 0 ≤ pt) (hpl : 0 ≤ pl) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    (hT : ∀ v, vecNorm (T *ᵥ v) ≤ pt * vecNorm v)
    (hΔ : ∀ v, vecNorm (Δ *ᵥ v) ≤ 2 * pl * vecNorm v)
    (hw : vecNorm w ≤ pw) (hlower : ∀ v, σ * vecNorm v ≤ vecNorm (T *ᵥ v))
    (hsignal : δ ≤ vecNorm (Δ *ᵥ d))
    (hoverlap : α * vecNorm (T *ᵥ (Δ *ᵥ d)) ≤ |dotProduct (T *ᵥ (Δ *ᵥ d)) h|) :
    (α * (σ * δ) - 2 * (pt * pl * pw) * vecNorm h) / 2 ≤
      |dotProduct (T *ᵥ (Δ *ᵥ (w + d))) h / 2| := by
  obtain ⟨hsplit, hmem, htail, _⟩ :=
    theorem3_nonunital_late_layer_decomp T Δ w d hpt hpl hT hΔ hw hlower
  have he := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hsignal hσ).trans htail) hα).trans hoverlap
  have hb := (abs_dotProduct_le_vecNorm_mul _ h).trans
    (mul_le_mul_of_nonneg_right hmem (vecNorm_nonneg h))
  rw [hsplit, add_dotProduct, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (dotProduct (T *ᵥ (Δ *ᵥ w)) h + dotProduct (T *ᵥ (Δ *ᵥ d)) h)
    (dotProduct (T *ᵥ (Δ *ᵥ w)) h)
  rw [add_sub_cancel_left] at htri
  linarith

end QatlibQuantumMachineLearning.Papers.NonUnitalBP24
