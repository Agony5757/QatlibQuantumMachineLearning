/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTPhaseRecovery
public import Mathlib.MeasureTheory.Group.Arithmetic

@[expose] public section

/-!
# Borel phase correction

All classical steps in HKOT Proposition 2.3 are measurable, including
the branch at zero in phase normalization and row-ratio denominators.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Matrix

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

local instance hkotPhaseEntriesMeasurable (D : ℕ) :
    MeasurableSpace (Matrix (Fin D) (Fin D) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin D → Fin D → ℂ))

/-- Taking an entry is measurable in the entrywise sigma algebra. -/
theorem hkot_matrix_entry_measurable (i j : Fin D) : Measurable (fun A : Mat => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Taking a matrix adjoint is measurable in the entrywise sigma algebra. -/
theorem hkot_matrix_adjoint_measurable : Measurable (fun A : Mat => Aᴴ) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact continuous_star.measurable.comp (hkot_matrix_entry_measurable j i)

/-- Matrix multiplication is measurable in the entrywise sigma algebra. -/
theorem hkot_matrix_mul_measurable : Measurable (fun A : Mat × Mat => A.1 * A.2) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun A : Mat × Mat => ∑ a, A.1 i a * A.2 a j)
  exact Finset.measurable_sum _ (fun a _ =>
    ((hkot_matrix_entry_measurable i a).comp measurable_fst).mul
      ((hkot_matrix_entry_measurable a j).comp measurable_snd))

/-- Diagonal assembly is measurable in the entrywise sigma algebra. -/
theorem hkot_matrix_diagonal_measurable :
    Measurable (diagonal : (Fin D → ℂ) → Mat) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases h : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq] using (measurable_pi_apply i : Measurable
      (fun a : Fin D → ℂ => a i))
  · simpa only [Matrix.diagonal_apply_ne _ h] using (measurable_const : Measurable (fun _ : Fin D → ℂ => (0 : ℂ)))

/-- The actual unit-circle normalization is measurable, including the explicit zero branch. -/
theorem hkot_unit_phase_measurable : Measurable hkotUnitPhase := by
  unfold hkotUnitPhase
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))

/-- Coordinatewise medians of the actual totalized row ratios are Borel. -/
theorem hkot_phase_median_measurable (F : Mat) (k j : Fin D) :
    Measurable (fun A : Mat => hkotPhaseMedian A F k j) := by
  have hr (i : Fin D) : Measurable (fun A : Mat => hkotPhaseRatio A F k i j) :=
    ((hkot_matrix_entry_measurable i j).div measurable_const).div
      ((hkot_matrix_entry_measurable i k).div measurable_const)
  have hre := (hkot_real_median_continuous k).measurable.comp
    (Measurable.of_eval (fun i => Complex.continuous_re.measurable.comp (hr i)))
  have him := (hkot_real_median_continuous k).measurable.comp
    (Measurable.of_eval (fun i => Complex.continuous_im.measurable.comp (hr i)))
  have hc : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
    by
      have he : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) =
          fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
        funext p
        apply Complex.ext <;> simp
      rw [he]
      exact (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact hc.measurable.comp (hre.prodMk him)

/-- The output of the full phase correction is Borel as a function of the two learned matrices. -/
theorem hkot_recover_phases_measurable (F : Mat) (k : Fin D) :
    Measurable (fun p : Mat × Mat => hkotRecoverPhases F p.1 p.2 k) := by
  let A (p : Mat × Mat) := p.2ᴴ * p.1
  have hA : Measurable A := hkot_matrix_mul_measurable.comp
    ((hkot_matrix_adjoint_measurable.comp measurable_snd).prodMk measurable_fst)
  let R (p : Mat × Mat) := diagonal (fun j => hkotUnitPhase (hkotPhaseMedian (A p) F k j))
  have hR : Measurable R := hkot_matrix_diagonal_measurable.comp
    (Measurable.of_eval (fun j => hkot_unit_phase_measurable.comp ((hkot_phase_median_measurable F k j).comp hA)))
  exact hkot_matrix_mul_measurable.comp
    (measurable_fst.prodMk (hkot_matrix_adjoint_measurable.comp hR))

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
