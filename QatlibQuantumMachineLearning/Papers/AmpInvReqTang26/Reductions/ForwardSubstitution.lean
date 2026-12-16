/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ActualEstReduce
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.QueryBounds.Theorems
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ActualMarking
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Fixed forward-query compilation and the estimation lower bound

[TangWright2025], Propositions 2.8 and 4.2 of
[the second arXiv version](https://arxiv.org/abs/2507.23787v2), build marked
preparations from one forward diagonal oracle surrounded by fixed gates.
For a fixed query budget, the compiler absorbs those gates into neighboring
interleavings and preserves the query count, full state, and Boolean readout.

For Theorem 1.5, the single-marked preparation and Proposition 2.8's
threshold readout give a diagonal-ensemble distinguisher. Theorem 3.1 then
gives the forward-query lower bound for the oracle of dimension `2*d` in
Problem 1.1, with the prescribed zero input and good flag.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section ForwardCompilation

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.MarkingOracle
open Qatlib.Papers.AmpInvReqTang26
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open Qatlib.Papers.AmpInvReqTang26.Reductions

/-- The input workspace consists of a data index, the marking flag, and the
preparation algorithm's original auxiliary index. -/
abbrev PreparationRegister (d anc : ℕ) := (Fin d × Bool) × Fin anc

/-- Pack the Boolean flag into the auxiliary coordinate, preserving the
physical data index on which the diagonal oracle acts. -/
def forwardRegister (d anc : ℕ) : PreparationRegister d anc ≃ Fin d × Fin (2 * anc) :=
  (Equiv.prodAssoc (Fin d) Bool (Fin anc)).trans
    (Equiv.prodCongr (Equiv.refl (Fin d))
      ((Equiv.prodCongr boolEquivFin2 (Equiv.refl (Fin anc))).trans finProdFinEquiv))

/-- The forward diagonal call on the original flagged workspace. -/
def markingDiagonal {d : ℕ} (anc : ℕ) (u : Fin d → ℂ) :
    Matrix (PreparationRegister d anc) (PreparationRegister d anc) ℂ :=
  preparationQuery (liftFlag (Matrix.diagonal u))

/-- After packing the workspace the original diagonal call is exactly the
oracle of the source forward-query model. -/
theorem marking_diagonal_relabel {d anc : ℕ} (u : Fin d → ℂ) :
    relabelGate (forwardRegister d anc) (markingDiagonal anc u) = queryMat id u := by
  simp only [markingDiagonal, preparationQuery, liftFlag,
    ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, mul_one]
  change (Matrix.diagonal (fun p : PreparationRegister d anc => u p.1.1)).submatrix
    (forwardRegister d anc).symm (forwardRegister d anc).symm = _
  rw [Matrix.submatrix_diagonal_equiv]
  rfl

/-- The fixed preparation gate placed immediately before the diagonal call. -/
def markingBefore {d : ℕ} (anc : ℕ) (T : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (PreparationRegister d anc) (PreparationRegister d anc) ℂ :=
  preparationQuery (liftFlag T)

/-- The fixed inverse preparation and flag gates placed just after the diagonal call. -/
def markingAfter {d : ℕ} (anc : ℕ) (marked : Fin d → Bool) (T : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (PreparationRegister d anc) (PreparationRegister d anc) ℂ :=
  preparationQuery (markMatrix (fun _ => true) * markMatrix marked * liftFlag Tᴴ)

/-- The actual marked preparation factors through exactly one diagonal operation on the data. -/
theorem preparation_query_factored {d : ℕ} (anc : ℕ) (marked : Fin d → Bool)
    (T : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) :
    preparationQuery (zeroGoodCircuit marked T (Matrix.diagonal u)) =
      markingAfter anc marked T * markingDiagonal anc u * markingBefore anc T := by
  have hLift : liftFlag (Tᴴ * Matrix.diagonal u * T) =
      liftFlag Tᴴ * liftFlag (Matrix.diagonal u) * liftFlag T := by
    simp only [liftFlag, ← Matrix.mul_kronecker_mul, mul_one]
  rw [zeroGoodCircuit, markingCircuit, hLift]
  simp only [markingAfter, markingDiagonal, markingBefore, preparationQuery,
    ← Matrix.mul_kronecker_mul, mul_one, Matrix.mul_assoc]

/-- Absorb the fixed gates into adjacent interleavings. The final interleaving
returns the same workspace state as the original algorithm. -/
def markingInterleave {d anc : ℕ} (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc))
    (marked : Fin d → Bool) (T : Matrix (Fin d) (Fin d) ℂ) (n t : ℕ) :
    Matrix (PreparationRegister d anc) (PreparationRegister d anc) ℂ :=
  (if t < n then markingBefore anc T else 1) * Alg.step t *
    (if t = 0 then 1 else markingAfter anc marked T)

/-- The exact-count compiler preserves arbitrary Boolean post-processing of the
recorded basis outcome. -/
def compileMarkingForward {d anc : ℕ} (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc))
    (marked : Fin d → Bool) (T : Matrix (Fin d) (Fin d) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ)
    (label : PreparationRegister d anc → Bool) : ForwardQueryAlgorithm d (2 * anc) where
  init := relabelState (forwardRegister d anc) Alg.init
  hinit := normalized_relabelState (forwardRegister d anc) Alg.hinit
  step t := relabelGate (forwardRegister d anc) (markingInterleave Alg marked T n t)
  hstep t := by
    have hbefore : markingBefore anc T ∈ Matrix.unitaryGroup (PreparationRegister d anc) ℂ :=
      Matrix.kronecker_mem_unitary (liftFlag_unitary T hT) (one_mem _)
    have hafter : markingAfter anc marked T ∈ Matrix.unitaryGroup (PreparationRegister d anc) ℂ := by
      apply Matrix.kronecker_mem_unitary _ (one_mem _)
      exact mul_mem (mul_mem (markMatrix_unitary _) (markMatrix_unitary _))
        (liftFlag_unitary Tᴴ (by simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hT))
    have hfirst : (if t < n then markingBefore anc T else 1) ∈
        Matrix.unitaryGroup (PreparationRegister d anc) ℂ := by
      split_ifs
      · exact hbefore
      · exact one_mem _
    have hlast : (if t = 0 then 1 else markingAfter anc marked T) ∈
        Matrix.unitaryGroup (PreparationRegister d anc) ℂ := by
      split_ifs
      · exact one_mem _
      · exact hafter
    have hstep : Alg.step t ∈ Matrix.unitaryGroup (PreparationRegister d anc) ℂ :=
      (Matrix.mem_unitaryGroup_iff').2 (by
        simpa only [Matrix.star_eq_conjTranspose] using Alg.hstep t)
    have hp : markingInterleave Alg marked T n t ∈ Matrix.unitaryGroup (PreparationRegister d anc) ℂ :=
      mul_mem (mul_mem hfirst hstep) hlast
    have hre : relabelGate (forwardRegister d anc) (markingInterleave Alg marked T n t) ∈
        Matrix.unitaryGroup (Fin d × Fin (2 * anc)) ℂ :=
      Matrix.submatrix_equiv_mem_unitary.mpr hp
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hre
  good y := label ((forwardRegister d anc).symm y)

/-- Every compiled prefix is the corresponding original prefix, with the fixed
pre-query gate already applied exactly when another query remains. -/
theorem compile_marking_prefix {d anc : ℕ} (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc))
    (marked : Fin d → Bool) (T : Matrix (Fin d) (Fin d) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ)
    (label : PreparationRegister d anc → Bool) (u : Fin d → ℂ) (t : ℕ) (ht : t ≤ n) :
    AccessModel.run id (compileMarkingForward Alg marked T hT n label) t u =
      relabelState (forwardRegister d anc)
        (ApplyGate (if t < n then markingBefore anc T else 1)
          (preparationRun Alg (zeroGoodCircuit marked T (Matrix.diagonal u)) t)) := by
  let e := forwardRegister d anc
  let X := zeroGoodCircuit marked T (Matrix.diagonal u)
  induction t with
  | zero =>
    change ApplyGate (relabelGate e (markingInterleave Alg marked T n 0))
      (relabelState e Alg.init) =
        relabelState e (ApplyGate (if 0 < n then markingBefore anc T else 1)
          (ApplyGate (Alg.step 0) Alg.init))
    rw [applyGate_relabelGate]
    simp only [markingInterleave, ite_true, mul_one, applyGate_mul]
  | succ t ih =>
    have ht' : t < n := by omega
    rw [AccessModel.run, ih ht'.le, ite_eq_left ht']
    change ApplyGate (relabelGate e (markingInterleave Alg marked T n (t + 1)))
      (ApplyGate (queryMat id u) (relabelState e (ApplyGate (markingBefore anc T)
        (preparationRun Alg X t)))) =
      relabelState e (ApplyGate (if t + 1 < n then markingBefore anc T else 1)
        (ApplyGate (Alg.step (t + 1)) (ApplyGate (preparationQuery X) (preparationRun Alg X t))))
    rw [← marking_diagonal_relabel (anc := anc), applyGate_relabelGate, applyGate_relabelGate]
    rw [show preparationQuery X =
      markingAfter anc marked T * markingDiagonal anc u * markingBefore anc T from
      preparation_query_factored anc marked T u]
    simp only [markingInterleave, Nat.succ_ne_zero, ite_false, applyGate_mul]

/-- At the chosen query budget the compiled circuit agrees with the original
marked-preparation circuit on the entire output state. -/
theorem compile_marking_final {d anc : ℕ} (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc))
    (marked : Fin d → Bool) (T : Matrix (Fin d) (Fin d) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ)
    (label : PreparationRegister d anc → Bool) (u : Fin d → ℂ) :
    AccessModel.run id (compileMarkingForward Alg marked T hT n label) n u =
      relabelState (forwardRegister d anc)
        (preparationRun Alg (zeroGoodCircuit marked T (Matrix.diagonal u)) n) := by
  simpa only [lt_self_iff_false, ite_false, applyGate_one] using
    compile_marking_prefix Alg marked T hT n label u n le_rfl

/-- The literal query word whose interleaving matrices are supplied by the algorithm. -/
def fixedForwardWord {I : Type} (step : ℕ → Matrix I I ℂ) : ℕ → Circuit I
  | 0 => [.gate (step 0)]
  | t + 1 => fixedForwardWord step t ++ [.query, .gate (step (t + 1))]

/-- A fixed forward word has one query per appended query and interleaving pair. -/
theorem fixed_forward_word_query_count {I : Type} (step : ℕ → Matrix I I ℂ) (n : ℕ) :
    QueryCount (fixedForwardWord step n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fixedForwardWord, queryCount_append, ih]
    rfl


/-- Executing a fixed query word reproduces any recurrence with exactly its
initialization and its successive forward-query updates. -/
theorem run_fixed_forward_word {I : Type} [Fintype I] [DecidableEq I]
    (step : ℕ → Matrix I I ℂ) (oracle : Matrix I I ℂ) (init : QState I)
    (state : ℕ → QState I) (hzero : state 0 = ApplyGate (step 0) init)
    (hsucc : ∀ t, state (t + 1) = ApplyGate (step (t + 1)) (ApplyGate oracle (state t)))
    (n : ℕ) :
    Run oracle (fixedForwardWord step n) init = state n := by
  induction n with
  | zero => exact hzero.symm
  | succ n ih =>
    rw [fixedForwardWord, run_append, ih, hsucc]
    rfl

/-- For every Boolean readout of the recorded basis outcome, the compiled
probability is exactly its mass in the preparation algorithm's final state. -/
theorem compile_marking_out_prob {d anc : ℕ}
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc))
    (marked : Fin d → Bool) (T : Matrix (Fin d) (Fin d) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ)
    (label : PreparationRegister d anc → Bool) (u : Fin d → ℂ) (b : Bool) :
    outProb id (compileMarkingForward Alg marked T hT n label) n u b =
      ∑ x, if label x = b then
        ‖preparationRun Alg (zeroGoodCircuit marked T (Matrix.diagonal u)) n x‖ ^ 2 else 0 := by
  unfold outProb
  rw [compile_marking_final]
  exact (forwardRegister d anc).symm.sum_comp fun x => if label x = b then
    ‖preparationRun Alg (zeroGoodCircuit marked T (Matrix.diagonal u)) n x‖ ^ 2 else 0

/-- Both literal words use exactly `n` calls, and a run of the compiled
diagonal word produces the relabeled state of the original word. -/
theorem marking_forward_word_count_and_state {d anc : ℕ}
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc))
    (marked : Fin d → Bool) (T : Matrix (Fin d) (Fin d) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ)
    (label : PreparationRegister d anc → Bool) (u : Fin d → ℂ) :
    let C := compileMarkingForward Alg marked T hT n label
    QueryCount (fixedForwardWord Alg.step n) = n ∧
    QueryCount (fixedForwardWord C.step n) = n ∧
    Run (queryMat id u) (fixedForwardWord C.step n) C.init =
      relabelState (forwardRegister d anc)
        (Run (preparationQuery (zeroGoodCircuit marked T (Matrix.diagonal u)))
          (fixedForwardWord Alg.step n) Alg.init) := by
  let C := compileMarkingForward Alg marked T hT n label
  have hc := run_fixed_forward_word C.step (queryMat id u) C.init
    (fun t => AccessModel.run id C t u) rfl (fun _ => rfl) n
  have hs := run_fixed_forward_word Alg.step
    (preparationQuery (zeroGoodCircuit marked T (Matrix.diagonal u))) Alg.init
    (preparationRun Alg (zeroGoodCircuit marked T (Matrix.diagonal u))) rfl (fun _ => rfl) n
  refine ⟨fixed_forward_word_query_count _ _, fixed_forward_word_query_count _ _, ?_⟩
  change Run (queryMat id u) (fixedForwardWord C.step n) C.init = _
  rw [hc, hs]
  exact compile_marking_final Alg marked T hT n label u

/-- The query access model sees only the complex phase assigned to each index. -/
theorem run_phase_assignment {d a : ℕ} {S : Type} (φ : S → ℂ) (U : Fin d → S)
    (C : ForwardQueryAlgorithm d a) (n : ℕ) :
    AccessModel.run φ C n U = AccessModel.run id C n (φ ∘ U) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AccessModel.run, AccessModel.run, ih]
    rfl

/-- Compile the single-marked preparation used for trace estimation. -/
def compileTraceForward {d anc : ℕ} (hd : 0 < d)
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (n : ℕ)
    (label : PreparationRegister d anc → Bool) : ForwardQueryAlgorithm d (2 * anc) :=
  compileMarkingForward Alg (fun i => decide (i = (⟨0, hd⟩ : Fin d))) (sourcePreparation d)
    (sourcePreparation_unitary d hd) n label

/-- Compile the two-marked preparation used for the amplification reduction. -/
def compileTwoTraceForward {d anc : ℕ} (hd : 1 < d)
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (n : ℕ)
    (label : PreparationRegister d anc → Bool) : ForwardQueryAlgorithm d (2 * anc) :=
  compileMarkingForward Alg (fun i => decide (i = (⟨0, by omega⟩ : Fin d) ∨ i = ⟨1, hd⟩))
    (sourcePreparation d) (sourcePreparation_unitary d (by omega)) n label

/-- The one-marked source preparation and its compiled diagonal algorithm
have the same full final state up to the flag and workspace relabeling. -/
theorem compile_trace_forward_run {d anc : ℕ} {S : Type} (hd : 0 < d)
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (n : ℕ)
    (label : PreparationRegister d anc → Bool) (φ : S → ℂ) (U : Fin d → S) :
    AccessModel.run φ (compileTraceForward hd Alg n label) n U =
      relabelState (forwardRegister d anc) (preparationRun Alg (tracePreparation d hd (φ ∘ U)) n) := by
  rw [run_phase_assignment]
  exact compile_marking_final Alg _ _ _ n label (φ ∘ U)

/-- The two-marked source preparation and its compiled diagonal algorithm
have the same full final state up to the flag and workspace relabeling. -/
theorem compile_two_trace_forward_run {d anc : ℕ} {S : Type} (hd : 1 < d)
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (n : ℕ)
    (label : PreparationRegister d anc → Bool) (φ : S → ℂ) (U : Fin d → S) :
    AccessModel.run φ (compileTwoTraceForward hd Alg n label) n U =
      relabelState (forwardRegister d anc) (preparationRun Alg (twoTracePreparation d hd (φ ∘ U)) n) := by
  rw [run_phase_assignment]
  exact compile_marking_final Alg _ _ _ n label (φ ∘ U)

end ForwardCompilation

noncomputable section EstimationLowerBound

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open Qatlib.Papers.AmpInvReqTang26.Reductions
open Qatlib.Papers.AmpInvReqTang26.QueryBounds

/-- Increasing the strict error tolerance preserves the estimator's success guarantee. -/
theorem solves_estimation_mono {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] {Alg : PreparationAlgorithm I A} {n : ℕ}
    {s t : ℝ} (hst : s ≤ t) (h : SolvesEstimation Alg n s) :
    SolvesEstimation Alg n t := by
  intro X hX
  refine (h X hX).trans (Finset.sum_le_sum fun x _ => ?_)
  by_cases hs : |Alg.value x - preparationAmplitude Alg.start Alg.goodData X| < s
  · rw [ite_eq_left hs, ite_eq_left (hs.trans_le hst)]
  · rw [ite_eq_right hs]
    split_ifs <;> positivity

/-- The Boolean output of the compiled diagonal word is precisely the
thresholded trace-estimation readout of Proposition 2.8. -/
theorem compiled_trace_estimator_out_prob {d anc : ℕ} {S : Type} (hd : 0 < d)
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (n : ℕ)
    (eps : ℝ) (φ : S → ℂ) (U : Fin d → S) (b : Bool) :
    outProb φ (compileTraceForward hd Alg n (fun x => traceDecision eps (Alg.value x))) n U b =
      traceEstimatorOutProb eps hd φ Alg n U b := by
  unfold outProb traceEstimatorOutProb
  rw [compile_trace_forward_run]
  exact (forwardRegister d anc).symm.sum_comp fun x => if traceDecision eps (Alg.value x) = b then
    ‖preparationRun Alg (tracePreparation d hd (φ ∘ U)) n x‖ ^ 2 else 0

/-- The original estimator's forward-query count must satisfy the bound
from the biased trace instance with bias `max (eps/0.05) (sqrt (C/d))`. -/
theorem flagged_estimation_query_bound :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (d anc : ℕ) (eps : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (hd : 0 < d),
        0 < eps → eps < 0.025 → 4 * C < (d : ℝ) →
        Alg.start = ((⟨0, hd⟩ : Fin d), false) → Alg.goodData = (fun x => !x.2) →
        SolvesEstimation Alg n eps →
        1 / (12 * (max (eps / 0.05) (Real.sqrt (C / (d : ℝ)))) ^ 2) ≤ (n : ℝ) := by
  obtain ⟨C₀, hprop⟩ := actual_proposition28
  let C : ℕ := max C₀ 4800
  have hC : 1 ≤ (C : ℝ) := by
    exact_mod_cast (show 1 ≤ C by dsimp [C]; omega)
  refine ⟨C, hC, ?_⟩
  intro d anc eps n Alg hd he heSmall hdLarge hstart hgood hest
  let δ := max (eps / 0.05) (Real.sqrt ((C : ℝ) / (d : ℝ)))
  let q : ℕ := ⌈max (1 / eps ^ 2) (C : ℝ)⌉₊
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv : (0 : ℝ) ≤ (C : ℝ) / d := div_nonneg (by positivity) hdR.le
  have hde : eps / 0.05 ≤ δ := le_max_left _ _
  have hds : Real.sqrt ((C : ℝ) / d) ≤ δ := le_max_right _ _
  have hδ : 0 < δ := (div_pos he (by norm_num)).trans_le hde
  have hδsmall : δ < 1 / 2 := by
    apply max_lt
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.05)).2
      rw [show (1 / 2 : ℝ) * 0.05 = 0.025 by norm_num]
      exact heSmall
    · have hroot : (C : ℝ) / d < (1 / 2 : ℝ) ^ 2 := by
        apply (div_lt_iff₀ hdR).2
        nlinarith
      exact (Real.sqrt_lt hdiv (by norm_num)).2 hroot
  have hdim : (C : ℝ) / δ ^ 2 ≤ d := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hds 2
    rw [Real.sq_sqrt hdiv] at hsq
    exact (div_le_iff₀ (sq_pos_of_pos hδ)).2
      (by simpa only [mul_comm] using (div_le_iff₀ hdR).1 hsq)
  have herror : eps ≤ 0.05 * δ := by
    simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.05)).1 hde
  have hqsize : max C₀ 4800 ≤ q := by
    exact_mod_cast (show (C : ℝ) ≤ q from (le_max_right _ _).trans (Nat.le_ceil _))
  have hqeps : 1 / eps ^ 2 ≤ (q : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have heδ : eps ≤ δ := by nlinarith
  have hqδ : 1 / δ ^ 2 ≤ (q : ℝ) :=
    (one_div_le_one_div_of_le (sq_pos_of_pos he) (pow_le_pow_left₀ he.le heδ 2)).trans hqeps
  have hδone : δ ≤ 1 := by linarith
  have hq0 : 0 < q := by omega
  have hsucc := hprop q hqsize d hd δ hδ hδone hdim anc n Alg hstart hgood
    (solves_estimation_mono herror hest)
  let compiled := compileTraceForward hd Alg n (fun x => traceDecision δ (Alg.value x))
  have hbound : (2 / 3 : ℝ) ≤ successProb q hq0 δ hδ.le hδone compiled n := by
    apply (show (2 / 3 : ℝ) ≤ 0.9 by norm_num).trans
    simpa only [successProb, distProb, compiled, compiled_trace_estimator_out_prob] using hsucc
  exact theorem31_estimation_query_lower_bound hδ hδsmall hqδ compiled n hbound


section RelabelPreparation

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq A]

/-- Rename the oracle basis and leave the algorithm's auxiliary register and
the values of its measurement results unchanged. -/
def relabelPreparationAlgorithm (e : I ≃ J) (Alg : PreparationAlgorithm I A) :
    PreparationAlgorithm J A where
  start := e Alg.start
  goodData := Alg.goodData ∘ e.symm
  init := relabelState (Equiv.prodCongr e (Equiv.refl A)) Alg.init
  hinit := normalized_relabelState _ Alg.hinit
  step t := relabelGate (Equiv.prodCongr e (Equiv.refl A)) (Alg.step t)
  hstep t := by
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff']
    apply Matrix.submatrix_equiv_mem_unitary.mpr
    exact Matrix.mem_unitaryGroup_iff'.mpr (by
      simpa only [Matrix.star_eq_conjTranspose] using Alg.hstep t)
  value := Alg.value ∘ (Equiv.prodCongr e (Equiv.refl A)).symm

omit [Fintype I] [DecidableEq I] in
private theorem relabel_preparation_query (e : I ≃ J) (X : Matrix I I ℂ) :
    relabelGate (Equiv.prodCongr e (Equiv.refl A)) (preparationQuery (A := A) X) =
      preparationQuery (relabelGate e X) := by
  change relabelGate (Equiv.prodCongr e (Equiv.refl A)) (TensorGate X 1) =
    TensorGate (relabelGate e X) (1 : Matrix A A ℂ)
  rw [relabelGate_prodCongr]
  rfl

/-- Renaming the oracle basis preserves the full output state after any
number of queries, up to the same renaming. -/
theorem relabel_preparation_run (e : I ≃ J) (Alg : PreparationAlgorithm I A)
    (X : Matrix I I ℂ) (n : ℕ) :
    preparationRun (relabelPreparationAlgorithm e Alg) (relabelGate e X) n =
      relabelState (Equiv.prodCongr e (Equiv.refl A)) (preparationRun Alg X n) := by
  let f := Equiv.prodCongr e (Equiv.refl A)
  induction n with
  | zero => exact applyGate_relabelGate f (Alg.step 0) Alg.init
  | succ n ih =>
    rw [preparationRun, ih, ← relabel_preparation_query]
    change ApplyGate (relabelGate f (Alg.step (n + 1)))
      (ApplyGate (relabelGate f (preparationQuery X)) (relabelState f (preparationRun Alg X n))) = _
    rw [applyGate_relabelGate, applyGate_relabelGate]
    rfl

omit [DecidableEq I] [DecidableEq J] in
/-- The good amplitude of the prepared column is unchanged by a basis rename. -/
theorem relabel_preparation_amplitude (e : I ≃ J) (start : I) (good : I → Bool)
    (X : Matrix I I ℂ) :
    preparationAmplitude (e start) (good ∘ e.symm) (relabelGate e X) =
      preparationAmplitude start good X := by
  unfold preparationAmplitude preparationGoodMass
  congr 1
  simpa only [Function.comp_apply, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply] using (e.symm.sum_comp fun i =>
      if good i then ‖X i start‖ ^ 2 else 0)

/-- A basis rename transports a fixed-budget estimator for all unitary oracles,
without changing the tolerance or the readout mass. -/
theorem relabel_solves_estimation (e : I ≃ J) (Alg : PreparationAlgorithm I A)
    (n : ℕ) (eps : ℝ) (hAlg : SolvesEstimation Alg n eps) :
    SolvesEstimation (relabelPreparationAlgorithm e Alg) n eps := by
  intro X hX
  let Y := relabelGate e.symm X
  have hY : Yᴴ * Y = 1 := by
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff']
    apply Matrix.submatrix_equiv_mem_unitary.mpr
    exact Matrix.mem_unitaryGroup_iff'.mpr (by simpa only [Matrix.star_eq_conjTranspose] using hX)
  have hXY : relabelGate e Y = X := by
    simpa only [Y, Equiv.symm_symm] using relabelGate_relabelGate e.symm X
  rw [← hXY, relabel_preparation_run]
  have hamp : preparationAmplitude (relabelPreparationAlgorithm e Alg).start
      (relabelPreparationAlgorithm e Alg).goodData (relabelGate e Y) =
        preparationAmplitude Alg.start Alg.goodData Y :=
    relabel_preparation_amplitude e Alg.start Alg.goodData Y
  rw [hamp]
  let f := Equiv.prodCongr e (Equiv.refl A)
  let readMass := fun x : I × A =>
    if |Alg.value x - preparationAmplitude Alg.start Alg.goodData Y| < eps then
      ‖preparationRun Alg Y n x‖ ^ 2 else 0
  change (∑ x : J × A, readMass (f.symm x)) ≥ 0.99
  rw [f.symm.sum_comp]
  exact hAlg Y hY

end RelabelPreparation

/-- In computational order, the flag-zero sector occupies the first half
of the oracle coordinates. -/
def sourceFlagEncoding (d : ℕ) : (Fin d × Bool) ≃ Fin (2 * d) :=
  (Equiv.prodCongr (Equiv.refl (Fin d)) boolEquivFin2).trans
    ((Equiv.prodComm (Fin d) (Fin 2)).trans finProdFinEquiv)

/-- The specified all-zero preparation input is the zeroth oracle coordinate. -/
theorem source_flag_encoding_zero {d : ℕ} (hd : 0 < d) :
    sourceFlagEncoding d (⟨0, hd⟩, false) = ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [sourceFlagEncoding, boolEquivFin2, finProdFinEquiv]

/-- The first half of the oracle basis is exactly the source good flag. -/
theorem source_flag_encoding_good {d : ℕ} (x : Fin d × Bool) :
    decide ((sourceFlagEncoding d x).val < d) = !x.2 := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [sourceFlagEncoding, boolEquivFin2, finProdFinEquiv, i.isLt]

/-- The scalar large-dimension scaling of the trace instance uses oracle
dimension `2*d`, with the factor of two absorbed into the uniform constant. -/
theorem full_oracle_dimension_scaling {C d eps n : ℝ} (hC : 0 < C) (hd : 0 < d)
    (heps : 0 < eps)
    (hbound : 1 / (12 * (max (eps / 0.05) (Real.sqrt (C / d))) ^ 2) ≤ n) :
    min (1 / 4800) (1 / (24 * C)) * min (2 * d) (1 / eps ^ 2) ≤ n := by
  let c := min (1 / 4800 : ℝ) (1 / (24 * C))
  have hc : 0 ≤ c := le_min (by norm_num) (by positivity)
  rcases le_total (eps / 0.05) (Real.sqrt (C / d)) with hleft | hright
  · rw [max_eq_right hleft, Real.sq_sqrt (div_nonneg hC.le hd.le)] at hbound
    calc c * min (2 * d) (1 / eps ^ 2) ≤ c * (2 * d) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hc
      _ ≤ (1 / (24 * C)) * (2 * d) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / (12 * (C / d)) := by field_simp; ring
      _ ≤ n := hbound
  · rw [max_eq_left hright] at hbound
    calc c * min (2 * d) (1 / eps ^ 2) ≤ c * (1 / eps ^ 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hc
      _ ≤ (1 / 4800) * (1 / eps ^ 2) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = 1 / (12 * (eps / 0.05) ^ 2) := by field_simp; ring
      _ ≤ n := hbound

/-- **Theorem 1.5** of [TangWright2025] for the forward-query model of
Problem 1.1. On an oracle of dimension `2*d` with its prescribed zero input
and flag-zero good sector, any fixed-budget estimator uses at least
`c * min (2*d) (1/eps^2)` queries in the source asymptotic regime. -/
theorem theorem1_5_forward_estimation :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (eps : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Fin anc)) (hd : 0 < d),
        0 < eps → eps < 0.025 → 8 * C < ((2 * d : ℕ) : ℝ) →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesEstimation Alg n eps →
        c * min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) ≤ (n : ℝ) := by
  obtain ⟨C, hC, htrace⟩ := flagged_estimation_query_bound
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨min (1 / 4800) (1 / (24 * C)), C, lt_min (by norm_num) (by positivity), hC, ?_⟩
  intro d anc eps n Alg hd he hes hdLarge hstart hgood hsolves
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
  have hlarge' : 4 * C < (d : ℝ) := by
    push_cast at hdLarge
    linarith
  have h := htrace d anc eps n lifted hd he hes hlarge' hzero hflag
    (relabel_solves_estimation e.symm Alg n eps hsolves)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    full_oracle_dimension_scaling hCpos (by exact_mod_cast hd) he h

end EstimationLowerBound

end Qatlib.Papers.AmpInvReqTang26.Reductions
