module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.ProbabilityMoments
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix

/-! The normalized Haar probability measure on the complex unitary group. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open MeasureTheory TopologicalSpace
open scoped Matrix ComplexConjugate Kronecker

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Each entry of a unitary matrix has norm at most one, as its column has
total squared norm one. -/
theorem unitary_entry_norm_le_one (u : Matrix.unitaryGroup N ℂ) (i j : N) :
    ‖(u : Matrix N N ℂ) i j‖ ≤ 1 := by
  have hU : (u : Matrix N N ℂ).conjTranspose * (u : Matrix N N ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp u.property
  have hCol := congrFun (congrFun hU j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hCol
  change (∑ k, conj ((u : Matrix N N ℂ) k j) * (u : Matrix N N ℂ) k j) = (1 : ℂ) at hCol
  have hNorm : (∑ k, ‖(u : Matrix N N ℂ) k j‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] using hCol
  have hSingle : ‖(u : Matrix N N ℂ) i j‖ ^ 2 ≤ ∑ k, ‖(u : Matrix N N ℂ) k j‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖(u : Matrix N N ℂ) k j‖) (Finset.mem_univ i)
  rw [hNorm] at hSingle
  nlinarith only [hSingle, norm_nonneg ((u : Matrix N N ℂ) i j)]

/-- The finite-dimensional unitary group is closed in the finite product
of complex unit disks. -/
theorem complex_unitary_isCompact : IsCompact (Matrix.unitaryGroup N ℂ : Set (Matrix N N ℂ)) := by
  have hBox : IsCompact {A : Matrix N N ℂ | ∀ i j, A i j ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply hBox.of_isClosed_subset isClosed_unitary
  intro A hA i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact unitary_entry_norm_le_one ⟨A,hA⟩ i j

/-- The entire unitary group as the positive compact set used to normalize Haar measure. -/
def unitaryUniverse : PositiveCompacts (Matrix.unitaryGroup N ℂ) where
  carrier := Set.univ
  isCompact' := (isCompact_iff_compactSpace.mp complex_unitary_isCompact).isCompact_univ
  interior_nonempty' := by
    rw [interior_univ]
    exact ⟨1, Set.mem_univ _⟩

/-- Haar measure normalized on the whole compact unitary group. -/
noncomputable def normalizedUnitaryHaar
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] :
    Measure (Matrix.unitaryGroup N ℂ) :=
  Measure.haarMeasure unitaryUniverse

/-- The normalized Haar measure has total mass one. -/
instance [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] :
    IsProbabilityMeasure (normalizedUnitaryHaar (N := N)) where
  measure_univ := Measure.haarMeasure_self (K₀ := unitaryUniverse)

/-- Left multiplication preserves the normalized Haar measure. -/
instance [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] :
    Measure.IsMulLeftInvariant (normalizedUnitaryHaar (N := N)) := by
  unfold normalizedUnitaryHaar
  infer_instance

local instance : CompactSpace (Matrix.unitaryGroup N ℂ) :=
  isCompact_iff_compactSpace.mp complex_unitary_isCompact

/-- The first conjugation entries are integrable under the normalized Haar
measure by continuity on the compact unitary group. -/
theorem integrable_haar_conjugation_entry
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (H : Matrix N N ℂ) (i j : N) :
    Integrable (fun v : Matrix.unitaryGroup N ℂ =>
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose) i j) normalizedUnitaryHaar := by
  have hContinuous : Continuous (fun v : Matrix.unitaryGroup N ℂ =>
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose) i j) := by fun_prop
  exact hContinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The entries of the raw two-copy expression in Eq. (A1) are integrable
under normalized Haar measure. -/
theorem integrable_haar_two_copy_entry
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (i j a b : N × N) :
    Integrable (fun v : Matrix.unitaryGroup N ℂ =>
      let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
      W i a * star (W j b)) normalizedUnitaryHaar := by
  have hContinuous : Continuous (fun v : Matrix.unitaryGroup N ℂ =>
      let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
      W i a * star (W j b)) := by
    dsimp only [Matrix.kroneckerMap_apply]
    have hEntry (k l : N) : Continuous (fun v : Matrix.unitaryGroup N ℂ => (v : Matrix N N ℂ) k l) :=
      (continuous_apply l).comp ((continuous_apply k).comp continuous_subtype_val)
    exact ((hEntry i.1 a.1).mul (hEntry i.2 a.2)).mul
      (((hEntry j.1 b.1).mul (hEntry j.2 b.2)).star)
  exact hContinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
