/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.TraceConcent.Concentration
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.RootLaws.Lemma23

@[expose] public section

/-!
# Normalized traces distinguish the phase ensembles

Zero mean and a separated nonzero mean lead to distinct normalized-trace magnitude windows with
probability at least `0.99`. The unbiased result is specialized to the actual root ensemble,
while the biased statements retain explicit mean-window hypotheses. This development supports
the treatment in [TangWright2025].

## Main statements

* `lemma27_ensemble0_abstract`: the zero-mean concentration window.
* `lemma27_ensemble1_abstract`: the nonzero-mean concentration window.
* `lemma27_ensemble0`: the actual unbiased trace bound.

## References

* [Tang and Wright, 2025][TangWright2025]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Matrix

namespace Qatlib.Papers.AmpInvReqTang26.TraceConcent

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open Qatlib.Papers.AmpInvReqTang26.RootLaws

/-- The mass of the complement of a decidable event under a finite probability law is one minus
its mass. -/
theorem eventMass_compl {X : Type} [Fintype X] (p : FinDist X) (E : X → Prop)
    [DecidablePred E] :
    eventMass p (fun x => ¬ E x) = 1 - eventMass p E := by
  have h : eventMass p E + eventMass p (fun x => ¬ E x) = 1 := by
    rw [eventMass, eventMass,
      Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := E)
        (f := p.prob)]
    exact p.sum_one
  linarith

/-- The normalized phase sum equals its centered deviation plus its expected trace. -/
theorem trace_eq_deviation_add_expected {d : ℕ} {X : Fin d → Type}
    [∀ i, Fintype (X i)] (p : ∀ i, FinDist (X i)) (phi : ∀ i, X i → ℂ)
    (ω : ∀ i, X i) :
    ((d : ℝ)⁻¹ : ℂ) * ∑ i, phi i (ω i) =
      traceDeviation p phi ω + expectedTrace p phi := by
  unfold traceDeviation expectedTrace
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- For independent unit phases with zero expected trace, positive `ε`, and `d ≥ 48/(0.1 *
ε)^2`, the normalized trace magnitude is below `0.1 * ε` with probability at least `0.99`. -/
theorem lemma27_ensemble0_abstract {d : ℕ} (hd : 0 < d) {X : Fin d → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : ∀ i, FinDist (X i)) (phi : ∀ i, X i → ℂ)
    (hunit : ∀ i x, ‖phi i x‖ = 1) (hE0 : expectedTrace p phi = 0)
    (ε : ℝ) (hε : 0 < ε) (hdC : 48 / (0.1 * ε) ^ 2 ≤ (d : ℝ)) :
    eventMass (independent p)
      (fun ω => ‖((d : ℝ)⁻¹ : ℂ) * ∑ i, phi i (ω i)‖ < 0.1 * ε) ≥ 0.99 := by
  classical
  have ht : 0 < 0.1 * ε := by positivity
  have hconc := trace_concentration hd p phi hunit (0.1 * ε) ht hdC
  have hcompl := eventMass_compl (independent p)
    (fun ω => 0.1 * ε ≤ ‖traceDeviation p phi ω‖)
  have hmono : eventMass (independent p)
        (fun ω => ¬ (0.1 * ε ≤ ‖traceDeviation p phi ω‖)) ≤
      eventMass (independent p)
        (fun ω => ‖((d : ℝ)⁻¹ : ℂ) * ∑ i, phi i (ω i)‖ < 0.1 * ε) := by
    apply eventMass_mono
    intro ω hω
    have hdev : ‖traceDeviation p phi ω‖ < 0.1 * ε := not_le.mp hω
    rw [trace_eq_deviation_add_expected, hE0, add_zero]
    exact hdev
  calc eventMass (independent p)
        (fun ω => ‖((d : ℝ)⁻¹ : ℂ) * ∑ i, phi i (ω i)‖ < 0.1 * ε)
      ≥ eventMass (independent p) (fun ω => ¬ (0.1 * ε ≤ ‖traceDeviation p phi ω‖)) :=
        hmono
    _ = 1 - eventMass (independent p) (fun ω => 0.1 * ε ≤ ‖traceDeviation p phi ω‖) :=
        hcompl
    _ ≥ 0.99 := by linarith

/-- Under the stated unit-phase, mean-window, and dimension hypotheses, the normalized trace
magnitude is at least `0.2 * ε` with probability at least `0.99`. -/
theorem lemma27_ensemble1_abstract {d : ℕ} (hd : 0 < d) {X : Fin d → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : ∀ i, FinDist (X i)) (phi : ∀ i, X i → ℂ)
    (hunit : ∀ i x, ‖phi i x‖ = 1) (ε : ℝ) (hε : 0 < ε)
    (hE1lower : ε / 2 < ‖expectedTrace p phi‖)
    (hE1upper : ‖expectedTrace p phi‖ < ε)
    (hdC : 48 / (0.1 * ε) ^ 2 ≤ (d : ℝ)) :
    eventMass (independent p)
      (fun ω => 0.2 * ε ≤ ‖((d : ℝ)⁻¹ : ℂ) * ∑ i, phi i (ω i)‖) ≥ 0.99 := by
  classical
  have ht : 0 < 0.1 * ε := by positivity
  have hconc := trace_concentration hd p phi hunit (0.1 * ε) ht hdC
  have hcompl := eventMass_compl (independent p)
    (fun ω => 0.1 * ε ≤ ‖traceDeviation p phi ω‖)
  have hmono : eventMass (independent p)
        (fun ω => ¬ (0.1 * ε ≤ ‖traceDeviation p phi ω‖)) ≤
      eventMass (independent p)
        (fun ω => 0.2 * ε ≤ ‖((d : ℝ)⁻¹ : ℂ) * ∑ i, phi i (ω i)‖) := by
    apply eventMass_mono
    intro ω hω
    have hdev : ‖traceDeviation p phi ω‖ < 0.1 * ε := not_le.mp hω
    rw [trace_eq_deviation_add_expected]
    have htri : ‖expectedTrace p phi‖ ≤
        ‖expectedTrace p phi + traceDeviation p phi ω‖ +
          ‖traceDeviation p phi ω‖ := by
      have h := norm_add_le (expectedTrace p phi + traceDeviation p phi ω)
        (-(traceDeviation p phi ω))
      simpa using! h
    rw [add_comm (traceDeviation p phi ω) (expectedTrace p phi)]
    nlinarith [htri, hE1lower, hdev, hε]
  calc eventMass (independent p)
        (fun ω => 0.2 * ε ≤ ‖((d : ℝ)⁻¹ : ℂ) * ∑ i, phi i (ω i)‖)
      ≥ eventMass (independent p) (fun ω => ¬ (0.1 * ε ≤ ‖traceDeviation p phi ω‖)) :=
        hmono
    _ = 1 - eventMass (independent p) (fun ω => 0.1 * ε ≤ ‖traceDeviation p phi ω‖) :=
        hcompl
    _ ≥ 0.99 := by linarith

/-- The expected normalized trace of the uniform root ensemble is zero when `q > 1`. -/
theorem expectedTrace_ensemble0 {d q : ℕ} (hq : 1 < q) :
    expectedTrace (fun _ : Fin d => mu0 q (by omega))
      (fun _ : Fin d => phase q) = 0 := by
  unfold expectedTrace
  have hsum : (∑ _i : Fin d, cExpect (mu0 q (by omega)) (phase q)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact cExpect_mu0_phase q hq
  rw [hsum, mul_zero]

/-- For `q > 1`, positive `ε`, and `d ≥ 48/(0.1 * ε)^2`, the actual unbiased ensemble has
normalized trace magnitude below `0.1 * ε` with probability at least `0.99` [Tang and
Wright, Lemma 2.7][TangWright2025]. -/
theorem lemma27_ensemble0 {d : ℕ} (hd : 0 < d) {q : ℕ} (hq : 1 < q)
    (ε : ℝ) (hε : 0 < ε) (hdC : 48 / (0.1 * ε) ^ 2 ≤ (d : ℝ)) :
    eventMass (ensemble0 d q (by omega))
      (fun U => ‖normTrace (phase q) U‖ < 0.1 * ε) ≥ 0.99 := by
  have hq0 : 0 < q := by omega
  have h := lemma27_ensemble0_abstract hd
    (p := fun _ : Fin d => mu0 q hq0) (phi := fun _ : Fin d => phase q)
    (fun _ k => norm_phase q k) (expectedTrace_ensemble0 (d := d) hq) ε hε hdC
  simpa [ensemble0, normTrace] using! h

/-- Independent unit phases whose expected normalized trace has norm strictly between `ε/2` and
`ε` have trace magnitude at least `0.2 * ε` with probability at least `0.99`, under the
stated dimension bound. -/
theorem lemma27_ensemble1 {d : ℕ} (hd : 0 < d) {X : Fin d → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : ∀ i, FinDist (X i)) (phi : ∀ i, X i → ℂ)
    (hunit : ∀ i x, ‖phi i x‖ = 1) (ε : ℝ) (hε : 0 < ε)
    (hE1lower : ε / 2 < ‖expectedTrace p phi‖)
    (hE1upper : ‖expectedTrace p phi‖ < ε)
    (hdC : 48 / (0.1 * ε) ^ 2 ≤ (d : ℝ)) :
    eventMass (independent p)
      (fun ω => 0.2 * ε ≤ ‖((d : ℝ)⁻¹ : ℂ) * ∑ i, phi i (ω i)‖) ≥ 0.99 :=
  lemma27_ensemble1_abstract hd p phi hunit ε hε hE1lower hE1upper hdC

end Qatlib.Papers.AmpInvReqTang26.TraceConcent
