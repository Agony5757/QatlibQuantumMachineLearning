module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! Centered variance comparisons for probability measures on compact spaces. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Concepts.Probability

open MeasureTheory

private theorem centered_square {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Continuous g) (a : ℝ) :
    (∫ x, (g x - a)^2 ∂μ) =
      ((∫ x, (g x)^2 ∂μ) - (∫ x, g x ∂μ)^2) + ((∫ x, g x ∂μ) - a)^2 := by
  have h1 : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => (g x)^2) μ :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : Integrable (fun x => (g x)^2 - (2 * a) * g x) μ :=
    h2.sub (h1.const_mul (2 * a))
  calc
    _ = ∫ x, (g x)^2 - (2 * a) * g x + a^2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    _ = _ := by
      rw [integral_add hsub (integrable_const (a^2)),
        integral_sub h2 (h1.const_mul (2 * a)), integral_const_mul]
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring

/-- A multiplicative comparison of expected squares around every center
also compares the variances around the respective means. -/
theorem centered_variance_order {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (g : X → ℝ) (hg : Continuous g)
    (ε : ℝ)
    (h : ∀ a : ℝ, (1 - ε) * (∫ x, (g x - a)^2 ∂μ) ≤ ∫ x, (g x - a)^2 ∂ν ∧
      (∫ x, (g x - a)^2 ∂ν) ≤ (1 + ε) * (∫ x, (g x - a)^2 ∂μ)) :
    let v (ρ : Measure X) := (∫ x, (g x)^2 ∂ρ) - (∫ x, g x ∂ρ)^2
    (1 - ε) * v μ ≤ v ν ∧ v ν ≤ (1 + ε) * v μ := by
  intro v
  have hLower := (h (∫ x, g x ∂ν)).1
  have hUpper := (h (∫ x, g x ∂μ)).2
  rw [centered_square μ g hg, centered_square ν g hg, sub_self, zero_pow (by decide), add_zero]
    at hLower
  rw [centered_square μ g hg, centered_square ν g hg, sub_self, zero_pow (by decide), add_zero]
    at hUpper
  refine ⟨?_, ?_⟩
  · by_cases hε : ε ≤ 1
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (sub_nonneg.mpr hε)).trans hLower
    · have hv (ρ : Measure X) [IsProbabilityMeasure ρ] : 0 ≤ v ρ := by
        have heq := centered_square ρ g hg (∫ x, g x ∂ρ)
        rw [sub_self, zero_pow (by decide), add_zero] at heq
        dsimp only [v]
        rw [← heq]
        exact integral_nonneg (fun _ => sq_nonneg _)
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hv μ)).trans (hv ν)
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hUpper

/-- Pointwise bounds on measures give the same multiplicative bounds on the
centered variance of every continuous real-valued response. -/
theorem centered_variance_of_measure_bounds
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : X → ℝ) (hg : Continuous g) (ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hLo : ENNReal.ofReal (1 - ε) • μ ≤ ν) (hHi : ν ≤ ENNReal.ofReal (1 + ε) • μ) :
    let v (ρ : Measure X) := (∫ x, (g x)^2 ∂ρ) - (∫ x, g x ∂ρ)^2
    (1 - ε) * v μ ≤ v ν ∧ v ν ≤ (1 + ε) * v μ := by
  apply centered_variance_order μ ν g hg ε
  intro a
  let f := fun x => (g x - a)^2
  have hf : Continuous f := (hg.sub continuous_const).pow 2
  have hμ : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hν : Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (ρ : Measure X) : 0 ≤ᵐ[ρ] f :=
    Filter.Eventually.of_forall fun x => sq_nonneg (g x - a)
  have lower := integral_mono_measure hLo (hn ν) hν
  have upper := integral_mono_measure hHi (hn _) (hμ.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hε₁), smul_eq_mul] at lower
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + ε), smul_eq_mul] at upper
  exact ⟨lower, upper⟩

end QatlibQuantumMachineLearning.Concepts.Probability
