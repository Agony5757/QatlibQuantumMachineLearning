/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AmplificationReadout
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ForwardSubstitution
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.PhyslibBridge

@[expose] public section

/-!
# Amplification lower bound for forward preparation queries

[TangWright2025], Theorem 1.4 of
[the second arXiv version](https://arxiv.org/abs/2507.23787v2), uses the
two-marked readout of Proposition 4.2 to distinguish the twisted diagonal
ensembles with the original number of queries. Theorem 4.3 gives the lower
bound for each fixed-budget forward word on a promised set of inputs.

The proof chooses the bias using the promised amplitude and the dimension
of the diagonal oracle. Reindexing the data and flag gives the source
preparation oracle dimension `2*d`.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.AmpInvReqTang26
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open Qatlib.Papers.AmpInvReqTang26.QueryBounds
open Qatlib.Papers.AmpInvReqTang26.Reductions

/-- A diagonal run uses the source forward recursion with the identity phase assignment. -/
theorem run_diag_eq_forward_run {d a : ℕ} (Alg : ForwardQueryAlgorithm d a)
    (n : ℕ) (u : Fin d → ℂ) :
    runDiag Alg n u = AccessModel.run id Alg n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runDiag, AccessModel.run, ih]
    rfl

/-- The diagonal word for the two-marked source preparation preserves its computational-basis readout. -/
theorem compiled_amplification_out_prob {d anc : ℕ} (hd : 1 < d)
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (n : ℕ)
    (u : Fin d → ℂ) (b : Bool) :
    outProbDiag (compileTwoTraceForward hd Alg n (fun x => amplificationDecision hd x.1)) n u b =
      amplificationOutProb hd Alg n u b := by
  unfold outProbDiag amplificationOutProb
  rw [run_diag_eq_forward_run, compile_two_trace_forward_run]
  exact (forwardRegister d anc).symm.sum_comp fun x => if amplificationDecision hd x.1 = b then
    ‖preparationRun Alg (twoTracePreparation d hd u) n x‖ ^ 2 else 0

/-- The word from Proposition 4.2 directly solves the diagonal query task used in Theorem 4.3. -/
theorem compiled_proposition42 :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ (q : ℕ) (hq0 : 0 < q) (hq : C ≤ q) (d : ℕ) (hd : 1 < d)
        (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1),
        (C : ℝ) / eps ^ 2 ≤ (d : ℝ) →
        ∀ (anc n : ℕ) (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (a₀ : ℝ),
        a₀ ≤ 0.49 * eps →
        Alg.start = ((⟨0, by omega⟩ : Fin d), false) → Alg.goodData = (fun x => !x.2) →
        SolvesAmplification Alg n a₀ →
        0.9 ≤ problem41Success q hq0 eps he.le he1
          (compileTwoTraceForward hd Alg n (fun x => amplificationDecision hd x.1)) n := by
  obtain ⟨C, hC, hprop⟩ := actual_proposition42
  refine ⟨C, hC, ?_⟩
  intro q hq0 hq d hd eps he he1 hdim anc n Alg a₀ ha₀ hstart hgood haa
  simpa only [problem41Success, distProbDiag, compiled_amplification_out_prob, phase, Function.comp_def] using
    hprop q hq0 hq d hd eps he he1 hdim anc n Alg a₀ ha₀ hstart hgood haa

end

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open Qatlib.Papers.AmpInvReqTang26.QueryBounds

/-- The bias in the proof of Theorem 1.4 is the larger of four times the
promised good amplitude and the dimension-dependent concentration threshold. -/
theorem flagged_amplification_query_bound :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (d anc : ℕ) (aStar : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (hd : 1 < d),
        0 < aStar → aStar < 0.125 → 4 * C < (d : ℝ) →
        Alg.start = ((⟨0, by omega⟩ : Fin d), false) → Alg.goodData = (fun x => !x.2) →
        SolvesAmplification Alg n aStar →
        1 / (12 * (max (4 * aStar) (Real.sqrt (C / (d : ℝ)))) ^ 2) ≤ (n : ℝ) := by
  obtain ⟨C, hC, hprop⟩ := compiled_proposition42
  refine ⟨(C : ℝ), by exact_mod_cast (show 1 ≤ C by omega), ?_⟩
  intro d anc aStar n Alg hd ha haSmall hdLarge hstart hgood hAA
  let δ := max (4 * aStar) (Real.sqrt ((C : ℝ) / (d : ℝ)))
  let q : ℕ := ⌈max (1 / δ ^ 2) (C : ℝ)⌉₊
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdiv : (0 : ℝ) ≤ (C : ℝ) / d := div_nonneg (by positivity) hdR.le
  have hδa : 4 * aStar ≤ δ := le_max_left _ _
  have hδd : Real.sqrt ((C : ℝ) / d) ≤ δ := le_max_right _ _
  have hδ : 0 < δ := (mul_pos (by norm_num) ha).trans_le hδa
  have hδsmall : δ < 1 / 2 := by
    refine max_lt (by linarith) ?_
    apply (Real.sqrt_lt hdiv (by norm_num)).2
    apply (div_lt_iff₀ hdR).2
    linarith
  have hdim : (C : ℝ) / δ ^ 2 ≤ d := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hδd 2
    rw [Real.sq_sqrt hdiv] at hsq
    exact (div_le_iff₀ (sq_pos_of_pos hδ)).2
      (by simpa only [mul_comm] using (div_le_iff₀ hdR).1 hsq)
  have hpromise : aStar ≤ 0.49 * δ := by linarith
  have hq₁ : 1 / δ ^ 2 ≤ (q : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hqC : C ≤ q := by
    exact_mod_cast (show (C : ℝ) ≤ q from (le_max_right _ _).trans (Nat.le_ceil _))
  have hq₀ : 0 < q := by omega
  have hδ₁ : δ ≤ 1 := by linarith
  have hsucc := hprop q hq₀ hqC d hd δ hδ hδ₁ hdim anc n Alg aStar hpromise hstart hgood hAA
  exact theorem43_amplification_query_lower_bound hδ hδsmall hq₁ _ n
    ((show (5 / 6 : ℝ) ≤ 0.9 by norm_num).trans hsucc)

section RelabelAmplification

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq A]

/-- Relabeling the data coordinates transports the partial trace of the
algorithm's output by the same basis equivalence. -/
theorem relabel_preparation_output (e : I ≃ J) (Alg : PreparationAlgorithm I A)
    (X : Matrix I I ℂ) (n : ℕ) :
    preparationOutput (relabelPreparationAlgorithm e Alg) (relabelGate e X) n =
      relabelGate e (preparationOutput Alg X n) := by
  unfold preparationOutput
  rw [relabel_preparation_run]
  rfl

/-- Relabeling the coordinates of the prepared column transports its normalized
good component by the same basis equivalence. -/
theorem relabel_preparation_good_vector (e : I ≃ J) (Alg : PreparationAlgorithm I A)
    (X : Matrix I I ℂ) :
    preparationGoodVector (relabelPreparationAlgorithm e Alg).start
        (relabelPreparationAlgorithm e Alg).goodData (relabelGate e X) =
      relabelState e (preparationGoodVector Alg.start Alg.goodData X) := by
  unfold preparationGoodVector
  change (fun i => if Alg.goodData (e.symm i) then
    relabelGate e X i (e Alg.start) /
      (preparationAmplitude (e Alg.start) (Alg.goodData ∘ e.symm) (relabelGate e X) : ℂ)
    else 0) = _
  rw [relabel_preparation_amplitude]
  funext i
  simp [relabelState, relabelGate, Matrix.reindex_apply]

/-- The amplification contract is preserved by a relabeling of the oracle
basis, including the amplitude promise and the trace-distance accuracy. -/
theorem relabel_solves_amplification (e : I ≃ J) (Alg : PreparationAlgorithm I A)
    (n : ℕ) (aStar : ℝ) (hAlg : SolvesAmplification Alg n aStar) :
    SolvesAmplification (relabelPreparationAlgorithm e Alg) n aStar := by
  intro X hX ha hapos
  let Y := relabelGate e.symm X
  have hY : Yᴴ * Y = 1 := by
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff']
    apply Matrix.submatrix_equiv_mem_unitary.mpr
    exact Matrix.mem_unitaryGroup_iff'.mpr (by
      simpa only [Matrix.star_eq_conjTranspose] using hX)
  have hXY : relabelGate e Y = X := by
    simpa only [Y, Equiv.symm_symm] using relabelGate_relabelGate e.symm X
  have hamp : preparationAmplitude (relabelPreparationAlgorithm e Alg).start
      (relabelPreparationAlgorithm e Alg).goodData (relabelGate e Y) =
        preparationAmplitude Alg.start Alg.goodData Y :=
    relabel_preparation_amplitude e Alg.start Alg.goodData Y
  rw [← hXY, hamp] at ha hapos
  let v := preparationGoodVector Alg.start Alg.goodData Y
  have hproj : Matrix.vecMulVec (relabelState e v) (star (relabelState e v)) =
      relabelGate e (Matrix.vecMulVec v (star v)) := by
    ext i j
    rfl
  rw [← hXY, relabel_preparation_output, relabel_preparation_good_vector]
  change ((relabelGate e (preparationOutput Alg Y n) -
    Matrix.vecMulVec (relabelState e v) (star (relabelState e v))).traceNorm / 2) ≤ 0.01
  rw [hproj]
  change ((preparationOutput Alg Y n - Matrix.vecMulVec v (star v)).submatrix
    e.symm e.symm).traceNorm / 2 ≤ 0.01
  rw [traceNorm_submatrix_equiv]
  exact hAlg Y hY ha hapos

end RelabelAmplification

/-- Splitting on the larger bias term gives the exact minimum of the two
query lower bounds in the proof of Theorem 1.4. -/
theorem amplification_bias_bound_eq_min {C d aStar : ℝ} (hC : 0 < C) (hd : 0 < d)
    (ha : 0 < aStar) :
    1 / (12 * (max (4 * aStar) (Real.sqrt (C / d))) ^ 2) =
      min (1 / (192 * aStar ^ 2)) (d / (12 * C)) := by
  have hroot : 0 ≤ Real.sqrt (C / d) := Real.sqrt_nonneg _
  have hrootSq : (Real.sqrt (C / d)) ^ 2 = C / d := Real.sq_sqrt (by positivity)
  have hscaled :
      1 / (12 * (4 * aStar) ^ 2) = 1 / (192 * aStar ^ 2) := by ring_nf
  have hdim : 1 / (12 * (Real.sqrt (C / d)) ^ 2) = d / (12 * C) := by
    rw [hrootSq]
    field_simp
  rw [← hscaled, ← hdim]
  rcases le_total (4 * aStar) (Real.sqrt (C / d)) with h | h
  · rw [max_eq_right h, min_eq_right]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by norm_num))
  · rw [max_eq_left h, min_eq_left]
    exact one_div_le_one_div_of_le (by rw [hrootSq]; positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hroot h 2) (by norm_num))

/-- **Theorem 1.4** of [TangWright2025] for fixed forward preparation words.
For an oracle of dimension `2*d` with the prescribed zero input and good
flag, the number of queries is at least a uniform positive constant times
`min (2*d) (1/aStar^2)` on the promise `a ≥ aStar` in the source
small-amplitude, large-dimension regime. -/
theorem theorem1_4_forward_amplification :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (aStar : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Fin anc)) (hd : 0 < d),
        0 < aStar → aStar < 0.125 → 8 * C < ((2 * d : ℕ) : ℝ) →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesAmplification Alg n aStar →
        c * min ((2 * d : ℕ) : ℝ) (1 / aStar ^ 2) ≤ (n : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := flagged_amplification_query_bound
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let c := min (1 / 192 : ℝ) (1 / (24 * C))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c, C, hc, hC, ?_⟩
  intro d anc aStar n Alg hd ha haSmall hdLarge hstart hgood hAA
  let e := sourceFlagEncoding d
  let lifted := relabelPreparationAlgorithm e.symm Alg
  have hzero : lifted.start = ((⟨0, hd⟩ : Fin d), false) := by
    change e.symm Alg.start = _
    rw [hstart, ← source_flag_encoding_zero hd]
    exact e.symm_apply_apply _
  have hflag : lifted.goodData = (fun x => !x.2) := by
    funext x
    change Alg.goodData (e x) = _
    rw [hgood]
    exact source_flag_encoding_good x
  have hlarge : 4 * C < (d : ℝ) := by
    push_cast at hdLarge
    linarith
  have hd' : 1 < d := by
    by_contra! h
    have : (d : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hn := hbound d anc aStar n lifted hd' ha haSmall hlarge hzero hflag
    (relabel_solves_amplification e.symm Alg n aStar hAA)
  rw [amplification_bias_bound_eq_min hCpos hdR ha] at hn
  apply le_trans _ hn
  push_cast
  refine le_min ?_ ?_
  · calc
      c * min (2 * (d : ℝ)) (1 / aStar ^ 2) ≤ c * (1 / aStar ^ 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ ≤ (1 / 192) * (1 / aStar ^ 2) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = 1 / (192 * aStar ^ 2) := by ring
  · calc
      c * min (2 * (d : ℝ)) (1 / aStar ^ 2) ≤ c * (2 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
      _ ≤ (1 / (24 * C)) * (2 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = d / (12 * C) := by ring

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
