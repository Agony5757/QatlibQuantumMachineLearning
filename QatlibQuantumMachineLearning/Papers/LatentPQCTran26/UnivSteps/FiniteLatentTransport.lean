/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdversarySearch.MarkedSupport.MarkedColumns
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Shared-latent trace transport for decoded quantum states

[TranEtAl2026], §III.C(iv)–(v), Eqs. (22)–(23), couples the outputs of two
decoders using one latent sample. For a finite latent law, the diagonal
transport plan has the two prescribed marginals and bounds its trace-distance
cost by the expected decoder operator error. The output matrices come from
unitary preparation and a partial trace.

[arXiv:2605.28690v3](https://arxiv.org/html/2605.28690v3)
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace Qatlib.Papers.LatentPQCTran26.UnivSteps

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport
open Qatlib.Concepts.ReferenceError.DensityToRaw
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The decoder output prepares a joint pure state and discards its ancillary factor. -/
noncomputable def reducedDecoderState (U : Matrix (I × J) (I × J) ℂ)
    (ψ : QState (I × J)) : Matrix I I ℂ :=
  Matrix.traceRight (outerProduct (ApplyGate U ψ))

/-- A unitary decoder applied to a normalized joint input produces a density operator. -/
theorem reduced_decoder_density (U : Matrix (I × J) (I × J) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (I × J) ℂ)
    (ψ : QState (I × J)) (hψ : Normalized ψ) :
    (reducedDecoderState U ψ).PosSemidef ∧ (reducedDecoderState U ψ).trace = 1 := by
  have h := outerProduct_density (normalized_applyGate hU hψ)
  exact ⟨h.1.traceRight, (Matrix.traceRight_trace _).trans h.2⟩

/-- The half trace norm between reduced decoder outputs is bounded by the
Euclidean operator norm of the difference of the joint unitaries. -/
theorem reduced_decoder_trace_distance_le (U V : Matrix (I × J) (I × J) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (I × J) ℂ) (hV : V ∈ Matrix.unitaryGroup (I × J) ℂ)
    (ψ : QState (I × J)) (hψ : Normalized ψ) :
    (reducedDecoderState U ψ - reducedDecoderState V ψ).traceNorm / 2 ≤ ‖U - V‖ := by
  let u := ApplyGate U ψ
  let v := ApplyGate V ψ
  have hnorm := (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ
  have hu : ‖toEuclidean_fromVec u‖ = 1 :=
    (norm_applyGate_of_mem_unitaryGroup hU ψ).trans hnorm
  have hv : ‖toEuclidean_fromVec v‖ = 1 :=
    (norm_applyGate_of_mem_unitaryGroup hV ψ).trans hnorm
  have hdist : u - v = ApplyGate (U - V) ψ :=
    (Matrix.sub_mulVec U V ψ).symm
  have hcontract := traceRight_hermitian_trace_contraction
    (outerProduct u - outerProduct v)
    ((outerProduct_posSemidef u).isHermitian.sub (outerProduct_posSemidef v).isHermitian)
  rw [Matrix.traceRight_sub] at hcontract
  have hpure := pure_raw_trace_difference u v
  rw [hu, hv, hdist] at hpure
  have hop := norm_applyGate_le (U - V) ψ
  rw [hnorm, mul_one] at hop
  change (Matrix.traceRight (outerProduct u) - Matrix.traceRight (outerProduct v)).traceNorm / 2 ≤ _
  linarith only [hcontract, hpure, hop]

/-- Coupling a finite latent sample with itself puts all mass on pairs with equal labels. -/
def sharedLatentPlan {Z : Type*} [Fintype Z] [DecidableEq Z] (p : FinDist Z) (i j : Z) : ℝ :=
  if i = j then p.prob i else 0

/-- The shared-latent plan couples the two decoded ensembles, with expected trace distance
bounded by the latent expectation of the joint operator error. -/
theorem shared_latent_transport_le {Z : Type*} [Fintype Z] [DecidableEq Z]
    (p : FinDist Z) (U V : Z → Matrix (I × J) (I × J) ℂ)
    (hU : ∀ z, U z ∈ Matrix.unitaryGroup (I × J) ℂ)
    (hV : ∀ z, V z ∈ Matrix.unitaryGroup (I × J) ℂ)
    (ψ : QState (I × J)) (hψ : Normalized ψ) :
    (∀ i j, 0 ≤ sharedLatentPlan p i j) ∧
      (∀ i, ∑ j, sharedLatentPlan p i j = p.prob i) ∧
      (∀ j, ∑ i, sharedLatentPlan p i j = p.prob j) ∧
      (∑ i, ∑ j, sharedLatentPlan p i j *
        ((reducedDecoderState (U i) ψ - reducedDecoderState (V j) ψ).traceNorm / 2)) ≤
          ∑ i, p.prob i * ‖U i - V i‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j <;> simp [sharedLatentPlan, h, p.nonneg]
  · intro i
    simp [sharedLatentPlan]
  · intro j
    simp [sharedLatentPlan]
  · simp only [sharedLatentPlan, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (reduced_decoder_trace_distance_le _ _ (hU i) (hV i) ψ hψ)
        (p.nonneg i)

end Qatlib.Papers.LatentPQCTran26.UnivSteps
