module

import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.AmplitudeDamping

open Matrix QatlibQuantumMachineLearning.Papers.NonUnitalBP24

#check @krausCoherenceMatrix_entry
#check @krausCoherenceShift_entry
#check @prop1_kraus_coherence
#check @amplitudeDamping_output_coords

/-- Nonzero physical amplitude damping has a nonzero coherence shift. -/
example {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    krausCoherenceShift normalizedPauli (amplitudeDampingKraus γ) ≠ 0 := by
  rw [amplitudeDamping_shift hγ.le hγ1]
  intro h
  have hz : γ * (Real.sqrt 2)⁻¹ = 0 := congrFun h (2 : Fin 3)
  exact (mul_pos hγ (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))).ne' hz

/-- Repeated physical amplitude damping supplies the contraction and shift bounds used
by the theorem on the noise-induced limit set. -/
example {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (L : ℕ)
    (ρ : MState (Fin 2)) (h : Fin 3 → ℝ) (c₀ : ℝ) :
    let p := Real.sqrt (1 - γ)
    let C := γ * (Real.sqrt 2)⁻¹
    let Ω : Fin L → Matrix (Fin 3) (Fin 3) ℝ :=
      fun _ => krausCoherenceMatrix normalizedPauli (amplitudeDampingKraus γ)
    let c : Fin L → Fin 3 → ℝ :=
      fun _ => krausCoherenceShift normalizedPauli (amplitudeDampingKraus γ)
    let v₀ := coherenceCoords normalizedPauli ρ.M.mat
    let vL := coherenceCoords normalizedPauli
      (((fun σ => amplitudeDampingChannel γ hγ.le hγ1 σ)^[L]) ρ).M.mat
    let dL := layeredShift L Ω c
    let Λ := vecNorm h * C / (1 - p)
    |(c₀ + dotProduct vL h) - (c₀ + dotProduct dL h)| ≤ vecNorm h * (p ^ L * vecNorm v₀) ∧
      c₀ - Λ ≤ c₀ + dotProduct dL h ∧ c₀ + dotProduct dL h ≤ c₀ + Λ := by
  intro p C Ω c v₀ vL dL Λ
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hp1 : p < 1 := by
    have hsq : p ^ 2 = 1 - γ := Real.sq_sqrt (sub_nonneg.mpr hγ1)
    nlinarith
  have hC : 0 ≤ C := mul_nonneg hγ.le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hvL : vL = layeredCoherence L Ω c v₀ := amplitudeDamping_iterate_coords hγ.le hγ1 ρ L
  rw [hvL]
  exact theorem1_and_nils_interval hp0 hp1 hC Ω c
    (fun _ => amplitudeDamping_contracts hγ.le hγ1)
    (fun _ => (amplitudeDamping_shift_norm hγ.le hγ1).le) v₀ h c₀
