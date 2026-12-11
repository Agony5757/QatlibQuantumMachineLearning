module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.CliffordAxisCycle
public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliSupportReduction

/-! Diagonal second-moment decay from Clifford symmetry and reduced purity. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open MeasureTheory
open scoped RealInnerProductSpace

variable {n : ℕ} [MeasurableSpace (MState (Reg n))]

/-- A Clifford-axis-invariant distribution has diagonal Pauli feature
second moments bounded by two thirds to the power of the support size.
The proof averages the three axes on every support site and uses the
purity bound of the reduced state on those sites. -/
theorem clifford_pauli_moment_le (μ : Measure (MState (Reg n))) [IsProbabilityMeasure μ]
    (hInvariant : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) μ μ)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) μ) (p : Fin n → Fin 4) :
    (∫ ρ, (pauliStateFeature p ρ)^2 ∂μ) ≤ (2/3 : ℝ)^pauliWeight p := by
  let sites := Finset.univ.filter fun i => p i ≠ 0
  let axisWord (r : Fin sites.card → Fin 3) (j : Fin sites.card) := (r j).succ
  let moment (r : Fin n → Fin 4) := ∫ ρ, (pauliStateFeature r ρ)^2 ∂μ
  have hInjective : Function.Injective axisWord := by
    intro r t h
    funext j
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val (congrFun h j)))
  have hSame (r : Fin sites.card → Fin 3) : moment (extendPauliSupport sites (axisWord r)) =
      moment p := by
    symm
    apply pauli_moment_same_support μ hInvariant hMeas
    intro j
    by_cases hj : p j = 0
    · have hout : j ∉ sites := by simp [sites, hj]
      simp [hj, extendPauliSupport, hout]
    · have hin : j ∈ sites := by simp [sites, hj]
      simp [hj, extendPauliSupport, hin, axisWord, Fin.succ_ne_zero]
  have hSquare (r : Fin n → Fin 4) : Integrable (fun ρ => (pauliStateFeature r ρ)^2) μ := by
    apply Integrable.of_mem_Icc (0 : ℝ) 1 ((hMeas r).pow_const 2)
    apply ae_of_all
    intro ρ
    have hBound : |pauliStateFeature r ρ| ≤ 1 :=
      observable_expectation_abs_le_one (pauliObservable r) ρ pauli_observable_opNorm_le
    exact ⟨sq_nonneg _, by
      simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hBound⟩
  have hPoint (ρ : MState (Reg n)) :
      (∑ r : Fin sites.card → Fin 3,
        (pauliStateFeature (extendPauliSupport sites (axisWord r)) ρ)^2) ≤
        (2 : ℝ)^sites.card := by
    let f (a : Fin sites.card → Fin 4) := (pauliStateFeature (extendPauliSupport sites a) ρ)^2
    change (∑ r, f (axisWord r)) ≤ _
    rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hInjective h)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => sq_nonneg (pauliStateFeature (extendPauliSupport sites a) ρ))).trans
      (sum_pauli_features_on_support_le sites ρ)
  have hTotal :
      (∑ r : Fin sites.card → Fin 3, moment (extendPauliSupport sites (axisWord r))) ≤
        (2 : ℝ)^sites.card := by
    unfold moment
    rw [← integral_finsetSum _ (fun r _ => hSquare (extendPauliSupport sites (axisWord r)))]
    have h := integral_mono (integrable_finsetSum Finset.univ
      (fun r _ => hSquare (extendPauliSupport sites (axisWord r))))
      (integrable_const ((2 : ℝ)^sites.card)) hPoint
    simpa only [integral_const, probReal_univ, one_smul] using h
  simp_rw [hSame] at hTotal
  have hTotal' : (3 : ℝ)^sites.card * moment p ≤ (2 : ℝ)^sites.card := by
    simpa [Fintype.card_fun] using hTotal
  change moment p ≤ (2 / 3 : ℝ)^sites.card
  rw [div_pow, le_div_iff₀ (by positivity : 0 < (3 : ℝ)^sites.card)]
  rwa [mul_comm]

/-- A low-degree coefficient approximation predicts physical channel
expectations on locally Clifford-invariant inputs. The error estimate
accounts for inaccurate retained coefficients and the high-degree tail. -/
theorem clifford_channel_prediction_error_le (μ : Measure (MState (Reg n)))
    [IsProbabilityMeasure μ]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) μ μ)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) μ μ)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) μ)
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ)
    (predicted : (Fin n → Fin 4) → ℝ) (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hLow : ∀ p, pauliWeight p ≤ k → |processPauliCoefficient E O p - predicted p| ≤ ε)
    (hHigh : ∀ p, k < pauliWeight p → predicted p = 0) :
    (∫ ρ, (inner ℝ O (E ρ).M - pauliPrediction predicted ρ)^2 ∂μ) ≤
      ∑ p, if pauliWeight p ≤ k then ε^2 else
        (2/3 : ℝ)^(k+1) * (processPauliCoefficient E O p)^2 := by
  have hChannel (ρ : MState (Reg n)) :
      inner ℝ O (E ρ).M = pauliPrediction (processPauliCoefficient E O) ρ :=
    channel_expectation_pauli_expansion E O ρ
  simp_rw [hChannel]
  exact pauli_truncated_prediction_mean_square_le μ hPauli hMeas
    (clifford_pauli_moment_le μ hCycle hMeas) (processPauliCoefficient E O) predicted k ε hε hLow hHigh

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
