/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTNoiseTail

@[expose] public section

/-!
# Simultaneous column accuracy and bounded orthogonal noise

The base learning step of [Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
uses both the per-column tolerance and the matrix norm in one trial.
These bounds hold simultaneously on the same physical records and their
analytic Haar completions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)

/-- The measured per-column failure allowances fit within one hundredth for
every dimension with a nonempty orthogonal sphere. -/
theorem hkot_column_union_error (hD : 2 ≤ D) :
    (D : ℝ) * Real.exp (-5 * (D : ℝ)) ≤ 1 / 100 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have h32 : (32 : ℝ) ≤ Real.exp 5 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) h2 5
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have hden : (32 : ℝ) ^ D ≤ Real.exp (5 * D) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h32 D
  have hnum : (D : ℝ) ≤ 2 ^ D := by exact_mod_cast (D.lt_two_pow_self.le)
  calc
    _ = (D : ℝ) / Real.exp (5 * D) := by rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
    _ ≤ 2 ^ D / (32 : ℝ) ^ D := div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (1 / 16 : ℝ) ^ D := by rw [← div_pow]; norm_num
    _ ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
    _ ≤ _ := by norm_num

/-- With one joint success event, the actual per-column operator errors satisfy their
chosen tolerance and the physical orthogonal noise matrix has operator norm at most forty. -/
theorem hkot_physical_columns_joint_good (k : Fin D) (l : J) (ψ : Fin D → QState (Fin D))
    (hψ : ∀ i, Normalized (ψ i))
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (ψ i) : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (hD : Fintype.card J + 1 = D) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    let N := hkotRawCopyCount D ε
    let γ := gkktHaarVectorLaw l
    let μ i := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw (ψ i))
    1 - (1 / 50 : ℝ) ≤ (Measure.pi (fun i => (μ i).prod γ)).real
      {r : Fin D → (Fin N → QState (Fin D)) × QState J |
        (∀ i, hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε / 2) ∧
        ‖hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i)
          (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i)))‖ ≤ 40} := by
  classical
  intro N γ μ
  let : Nonempty J := ⟨l⟩
  have hcard : 0 < Fintype.card J := Fintype.card_pos
  have hd : 2 ≤ D := by omega
  let : ∀ i, IsProbabilityMeasure (gkktHaarMeasurementLaw (ψ i)) :=
    fun i => ⟨gkkt_haar_measurement_univ (ψ i) (hψ i)⟩
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => by dsimp only [μ]; infer_instance
  let : IsProbabilityMeasure γ := ⟨gkkt_haar_vector_univ l⟩
  let ν := Measure.pi (fun i => (μ i).prod γ)
  let Rec := Fin N → QState (Fin D)
  let X := Fin D → Rec × QState J
  let W (r : X) := hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i)
    (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i)))
  let B (i : Fin D) := {r : Rec | Real.sqrt ε / 2 < hkotRecordError (ψ i) r}
  let C (i : Fin D) := (fun r : X => (r i).1) ⁻¹' B i
  let L := {r : X | 40 < ‖W r‖}
  have hB (i : Fin D) : MeasurableSet (B i) :=
    measurableSet_lt measurable_const (hkot_record_error_measurable (ψ i))
  have hC (i : Fin D) : MeasurableSet (C i) := (measurable_fst.comp (measurable_pi_apply i)) (hB i)
  have hW : Continuous (hkotColumnMatrix (D := D)) := hkot_column_matrix_continuous
  have hmW : Measurable (fun r : X => ‖W r‖) := hW.norm.measurable.comp (Measurable.of_eval (fun i =>
    ((hkot_direction_in_measurable (ψ i) (e i)).comp
      (hkot_completed_direction_measurable (ψ i) (hψ i) (e i))).comp (measurable_pi_apply i)))
  have hL : MeasurableSet L := measurableSet_lt measurable_const hmW
  have hlocal (i : Fin D) : ν.real (C i) ≤ Real.exp (-5 * (D : ℝ)) := by
    have hp := (measurePreserving_fst (μ := μ i) (ν := γ)).comp
      (measurePreserving_eval (μ := fun i => (μ i).prod γ) i)
    have hEq : ν.real (C i) = (μ i).real (B i) :=
      hp.measureReal_preimage (hB i).nullMeasurableSet
    rw [hEq]
    exact hkot_raw_operator_failure D k (ψ i) (hψ i) hε hε'
  have hfail : ν.real (⋃ i, C i) ≤ 1 / 100 := by
    calc
      _ ≤ ∑ i, ν.real (C i) := measureReal_iUnion_fintype_le C
      _ ≤ ∑ _i : Fin D, Real.exp (-5 * (D : ℝ)) := Finset.sum_le_sum (fun i _ => hlocal i)
      _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  exact hkot_column_union_error hd
  have hnoise : ν.real L ≤ 1 / 100 := hkot_physical_noise_source_tail k l ψ hψ e hD
  have hbad : ν.real ((⋃ i, C i) ∪ L) ≤ 1 / 50 :=
    (measureReal_union_le _ _).trans ((add_le_add hfail hnoise).trans_eq (by norm_num))
  have hgood :
      {r : X | (∀ i, hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε / 2) ∧ ‖W r‖ ≤ 40} =
        ((⋃ i, C i) ∪ L)ᶜ := by
    ext r
    simp [C, B, L, not_lt]
  change _ ≤ ν.real {r : X | (∀ i, hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε / 2) ∧ ‖W r‖ ≤ 40}
  rw [hgood, measureReal_compl ((MeasurableSet.iUnion hC).union hL), probReal_univ]
  linarith only [hbad]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
