/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ActualMarking
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.TraceConcent.ActualMixture
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.GoodEvent

@[expose] public section

/-!
# Amplification readout for the twisted diagonal ensembles

[TangWright2025], Proposition 4.2, amplifies the two marked coordinates
of a single prepared column and reads their computational-basis labels.
The proof uses their exact amplitudes and the output trace-distance guarantee
for the original fixed preparation-query word.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open Qatlib.Papers.AmpInvReqTang26.Reductions
open Qatlib.Papers.AmpInvReqTang26.RootLaws
open Qatlib.Papers.AmpInvReqTang26.TraceConcent
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.GoodEvent
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Concepts.MixedFidelity.FidelityMetric

/-- The ordinary normalized trace, the first marked coefficient of the prepared column. -/
def markedTraceZero {d : ℕ} (u : Fin d → ℂ) : ℂ := normTrace id u

/-- The phase-twisted normalized trace, the second marked coefficient of the prepared column. -/
def markedTraceOne {d : ℕ} (u : Fin d → ℂ) : ℂ :=
  (d : ℂ)⁻¹ * ∑ k, star (phase d k) * u k

/-- The good probability of the actual double-marked preparation is the sum
of the two squared trace magnitudes. -/
theorem two_trace_preparation_good_mass (d : ℕ) (hd : 1 < d) (u : Fin d → ℂ) :
    preparationGoodMass ((⟨0, by omega⟩ : Fin d), false)
      (fun x : Fin d × Bool => !x.2) (twoTracePreparation d hd u) =
        ‖markedTraceZero u‖ ^ 2 + ‖markedTraceOne u‖ ^ 2 := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, hd⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [i₀, i₁] at hval
  unfold preparationGoodMass
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true,
    ite_false, zero_add, twoTracePreparation_good_entry]
  have hsplit (i : Fin d) :
      ‖(if i = i₀ then markedTraceZero u else if i = i₁ then markedTraceOne u else 0)‖ ^ 2 =
        (if i = i₀ then ‖markedTraceZero u‖ ^ 2 else 0) +
        (if i = i₁ then ‖markedTraceOne u‖ ^ 2 else 0) := by
    by_cases h0 : i = i₀
    · subst i
      simp [h01]
    · by_cases h1 : i = i₁
      · subst i
        simp [Ne.symm h01]
      · simp [h0, h1]
  change (∑ i : Fin d,
    ‖(if i = i₀ then markedTraceZero u else if i = i₁ then markedTraceOne u else 0)‖ ^ 2) = _
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The normalized good vector of the double-marked preparation is supported
on the two data labels at flag zero, with their exact normalized coefficients. -/
theorem two_trace_preparation_good_state (d : ℕ) (hd : 1 < d) (u : Fin d → ℂ)
    (x : Fin d × Bool) :
    preparationGoodVector ((⟨0, by omega⟩ : Fin d), false)
      (fun p : Fin d × Bool => !p.2) (twoTracePreparation d hd u) x =
      if x.2 then 0 else
        if x.1 = (⟨0, by omega⟩ : Fin d) then
          markedTraceZero u / (Real.sqrt (‖markedTraceZero u‖ ^ 2 + ‖markedTraceOne u‖ ^ 2) : ℂ)
        else if x.1 = (⟨1, hd⟩ : Fin d) then
          markedTraceOne u / (Real.sqrt (‖markedTraceZero u‖ ^ 2 + ‖markedTraceOne u‖ ^ 2) : ℂ)
        else 0 := by
  obtain ⟨i, b⟩ := x
  cases b
  · simp only [preparationGoodVector, preparationAmplitude, two_trace_preparation_good_mass,
      Bool.not_false, ite_true, Bool.false_eq_true, ite_false, twoTracePreparation_good_entry]
    change (if i = (⟨0, by omega⟩ : Fin d) then markedTraceZero u else
      if i = (⟨1, hd⟩ : Fin d) then markedTraceOne u else 0) / _ = _
    split_ifs <;> simp
  · simp [preparationGoodVector]

/-- The distinguisher reads the first data register. It reports the twisted
ensemble on observing label one. -/
def amplificationDecision {d : ℕ} (hd : 1 < d) (x : Fin d × Bool) : Bool :=
  decide (x.1 = (⟨1, hd⟩ : Fin d))

/-- Output-label mass in the original fixed amplification word supplied
with the source double-marked preparation. -/
def amplificationOutProb {d anc : ℕ} (hd : 1 < d)
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc))
    (n : ℕ) (u : Fin d → ℂ) (b : Bool) : ℝ :=
  ∑ x, if amplificationDecision hd x.1 = b then
    ‖preparationRun Alg (twoTracePreparation d hd u) n x‖ ^ 2 else 0

/-- The reported branch mass is nonnegative for every preparation and label. -/
private theorem amplification_out_prob_nonneg {d anc : ℕ} (hd : 1 < d)
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (n : ℕ)
    (u : Fin d → ℂ) (b : Bool) : 0 ≤ amplificationOutProb hd Alg n u b := by
  apply Finset.sum_nonneg
  intro x hx
  split_ifs <;> positivity

/-- The diagonal of the reduced output is the sum of the corresponding workspace Born weights. -/
private theorem preparation_output_diagonal {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] (Alg : PreparationAlgorithm I A)
    (X : Matrix I I ℂ) (n : ℕ) (i : I) :
    (preparationOutput Alg X n i i).re = ∑ a, ‖preparationRun Alg X n (i, a)‖ ^ 2 := by
  simp_rw [preparationOutput, Complex.re_sum, mul_comm (preparationRun Alg X n (i, _)),
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- A single Born outcome changes by at most the trace norm of the state difference. -/
private theorem abs_real_diagonal_le_trace_norm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (i : I) : |(A i i).re| ≤ A.traceNorm := by
  have htrace : ((Aᴴ * A).trace).re = ∑ j, ∑ k, ‖A k j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hentry : ‖A i i‖ ^ 2 ≤ ((Aᴴ * A).trace).re := by
    rw [htrace]
    calc ‖A i i‖ ^ 2 ≤ ∑ k, ‖A k i‖ ^ 2 :=
          Finset.single_le_sum (f := fun k : I => ‖A k i‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ j, ∑ k, ‖A k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j : I => ∑ k : I, ‖A k j‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Complex.abs_re_le_norm _).trans
    ((sq_le_sq₀ (norm_nonneg _) (Matrix.traceNorm_nonneg _)).mp
      (hentry.trans (hilbertSchmidt_le_traceNorm_sq A)))

/-- The source strong-to-weak amplitude ratio gives at least 0.99 ideal Born mass. -/
private theorem good_label_mass (eps : ℝ) (he : 0 < eps) (strong weak : ℂ)
    (hs : 0.49 * eps ≤ ‖strong‖) (hw : ‖weak‖ ≤ 0.01 * eps) :
    0.99 ≤ ‖strong‖ ^ 2 / (‖strong‖ ^ 2 + ‖weak‖ ^ 2) := by
  have hp : 0 < ‖strong‖ := (show (0 : ℝ) < 0.49 * eps by positivity).trans_le hs
  have hsum : 0 < ‖strong‖ ^ 2 + ‖weak‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)
  apply (le_div_iff₀ hsum).2
  have hratio : 49 * ‖weak‖ ≤ ‖strong‖ := by nlinarith
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 49 * ‖weak‖) hratio 2
  nlinarith [sq_nonneg ‖weak‖]

/-- On either source high-probability event, the corresponding measured
label of the amplified word has probability at least `0.95`. -/
theorem amplification_readout_on_good_event {d anc : ℕ} (hd : 1 < d)
    (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (n : ℕ)
    (eps a₀ : ℝ) (he : 0 < eps) (ha₀ : a₀ ≤ 0.49 * eps)
    (hstart : Alg.start = ((⟨0, by omega⟩ : Fin d), false))
    (hgood : Alg.goodData = (fun x => !x.2)) (haa : SolvesAmplification Alg n a₀)
    (u : Fin d → ℂ) (hu : ∀ i, ‖u i‖ = 1) (b : Bool)
    (hs : 0.49 * eps ≤ ‖if b then markedTraceOne u else markedTraceZero u‖)
    (hw : ‖if b then markedTraceZero u else markedTraceOne u‖ ≤ 0.01 * eps) :
    0.95 ≤ amplificationOutProb hd Alg n u b := by
  let X := twoTracePreparation d hd u
  let s := if b then markedTraceOne u else markedTraceZero u
  let w := if b then markedTraceZero u else markedTraceOne u
  let j : Fin d := if b then ⟨1, hd⟩ else ⟨0, by omega⟩
  let i : Fin d × Bool := (j, false)
  let a := Real.sqrt (‖markedTraceZero u‖ ^ 2 + ‖markedTraceOne u‖ ^ 2)
  have hab : preparationAmplitude Alg.start Alg.goodData X = a := by
    rw [hstart, hgood, preparationAmplitude, two_trace_preparation_good_mass]
  have haa₀ : ‖s‖ ≤ a := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    cases b
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hapos : 0 < a := (show (0 : ℝ) < 0.49 * eps by positivity).trans_le (hs.trans haa₀)
  have hX : Xᴴ * X = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp (twoTracePreparation_unitary d hd u hu))
  have hdist := haa X hX (by rw [hab]; exact ha₀.trans (hs.trans haa₀)) (by rwa [hab])
  let v := preparationGoodVector Alg.start Alg.goodData X
  let ρ := preparationOutput Alg X n
  let σ := Matrix.vecMulVec v (star v)
  have hv : v i = s / (a : ℂ) := by
    dsimp only [v, X]
    rw [hstart, hgood, two_trace_preparation_good_state]
    cases b <;> simp [i, j, s, a, Fin.ext_iff]
  have hmass : (0.99 : ℝ) ≤ (σ i i).re := by
    have h := good_label_mass eps he s w hs hw
    have hnorm : (σ i i).re = ‖v i‖ ^ 2 := by
      change (v i * star (v i)).re = _
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm, hv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hapos,
      div_pow, Real.sq_sqrt (by positivity : 0 ≤ ‖markedTraceZero u‖^2 + ‖markedTraceOne u‖^2)]
    cases b <;> simpa [s, w, add_comm] using h
  have hentry := abs_real_diagonal_le_trace_norm (ρ - σ) i
  rw [Matrix.sub_apply, Complex.sub_re] at hentry
  have hρ : (0.95 : ℝ) ≤ (ρ i i).re := by
    have h := (abs_le.mp hentry).1
    change (ρ - σ).traceNorm / 2 ≤ 0.01 at hdist
    linarith
  have hlabel : amplificationDecision hd i = b := by
    cases b <;> simp [amplificationDecision, i, j, Fin.ext_iff]
  refine hρ.trans ?_
  change (preparationOutput Alg X n i i).re ≤ _
  rw [preparation_output_diagonal, amplificationOutProb, Fintype.sum_prod_type]
  have hsel : (∑ k : Fin anc, ‖preparationRun Alg X n (i, k)‖ ^ 2) =
      ∑ k : Fin anc, if amplificationDecision hd i = b then
        ‖preparationRun Alg X n (i, k)‖ ^ 2 else 0 := by rw [hlabel]; simp
  rw [hsel]
  exact Finset.single_le_sum
    (f := fun x : Fin d × Bool => ∑ k : Fin anc, if amplificationDecision hd x = b then
      ‖preparationRun Alg X n (x, k)‖ ^ 2 else 0)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ i)

/-- The mass of an intersection is at least the sum of the two event masses minus one. -/
private theorem event_inter_lower {S : Type} [Fintype S] (p : FinDist S)
    (E F : S → Prop) [DecidablePred E] [DecidablePred F] :
    eventMass p E + eventMass p F - 1 ≤ eventMass p (fun x => E x ∧ F x) := by
  simp only [eventMass, Finset.sum_filter]
  rw [← p.sum_one, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hE : E x <;> by_cases hF : F x <;> simp [hE, hF, p.nonneg x]

/-- A unit-phase trace lies strictly within the given tolerance of its mean with mass at least 0.99. -/
private theorem trace_within_mean_mass {d : ℕ} (hd : 0 < d) {S : Type}
    [Fintype S] [DecidableEq S] (p : FinDist S) (φ : Fin d → S → ℂ)
    (hunit : ∀ i x, ‖φ i x‖ = 1) (t : ℝ) (ht : 0 < t)
    (hdim : 48 / t ^ 2 ≤ (d : ℝ)) :
    0.99 ≤ eventMass (independent fun _ : Fin d => p)
      (fun U => ‖(d : ℂ)⁻¹ * ∑ i, φ i (U i) -
        expectedTrace (fun _ : Fin d => p) φ‖ < t) := by
  have htail := trace_concentration hd (fun _ : Fin d => p) φ hunit t ht hdim
  have hcompl := eventMass_compl (independent fun _ : Fin d => p)
    (fun U => t ≤ ‖traceDeviation (fun _ : Fin d => p) φ U‖)
  refine (show 0.99 ≤ eventMass (independent fun _ : Fin d => p)
      (fun U => ¬ t ≤ ‖traceDeviation (fun _ : Fin d => p) φ U‖) by linarith).trans ?_
  apply eventMass_mono
  intro U hU
  have htrace : (d : ℂ)⁻¹ * ∑ i, φ i (U i) =
      traceDeviation (fun _ : Fin d => p) φ U + expectedTrace (fun _ : Fin d => p) φ := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
      trace_eq_deviation_add_expected (fun _ : Fin d => p) φ U
  rw [htrace, add_sub_cancel_right]
  exact not_le.mp hU

/-- Multiplying all samples by a fixed coefficient multiplies their complex expectation by it. -/
private theorem cexpect_fixed_phase {S : Type} [Fintype S]
    (p : FinDist S) (φ : S → ℂ) (w : ℂ) :
    cExpect p (fun x => w * φ x) = w * cExpect p φ := by
  unfold cExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The ordinary trace is large and the zero-mean weighted trace is small on a common event. -/
private theorem marked_trace_pair_mass {d : ℕ} (hd : 0 < d) {S : Type} [Fintype S]
    [DecidableEq S] (p : FinDist S) (φ : S → ℂ) (hφ : ∀ x, ‖φ x‖ = 1)
    (w : Fin d → ℂ) (hw : ∀ i, ‖w i‖ = 1) (hwzero : ∑ i, w i = 0)
    (eps : ℝ) (he : 0 < eps) (hmean : eps / 2 < ‖cExpect p φ‖)
    (hdim : 48 / (0.01 * eps) ^ 2 ≤ (d : ℝ)) :
    0.98 ≤ eventMass (independent fun _ : Fin d => p)
      (fun U => 0.49 * eps ≤ ‖markedTraceZero (φ ∘ U)‖ ∧
        ‖(d : ℂ)⁻¹ * ∑ i, w i * φ (U i)‖ ≤ 0.01 * eps) := by
  classical
  let E : (Fin d → S) → Prop := fun U =>
    0.49 * eps ≤ ‖markedTraceZero (φ ∘ U)‖
  let F : (Fin d → S) → Prop := fun U =>
    ‖(d : ℂ)⁻¹ * ∑ i, w i * φ (U i)‖ ≤ 0.01 * eps
  have hem : expectedTrace (fun _ : Fin d => p) (fun _ => φ) = cExpect p φ :=
    actual_expected_trace hd p φ
  have hzero : expectedTrace (fun _ : Fin d => p) (fun i x => w i * φ x) = 0 := by
    unfold expectedTrace
    simp_rw [cexpect_fixed_phase, ← Finset.sum_mul, hwzero, zero_mul, mul_zero]
  have hp := trace_within_mean_mass hd p (fun _ : Fin d => φ) (fun _ => hφ)
    (0.01 * eps) (by positivity) hdim
  rw [hem] at hp
  have hE : 0.99 ≤ eventMass (independent fun _ : Fin d => p) E := by
    refine hp.trans ?_
    apply eventMass_mono
    intro U hU
    change ‖markedTraceZero (φ ∘ U) - cExpect p φ‖ < 0.01 * eps at hU
    have htri := norm_sub_norm_le (cExpect p φ) (markedTraceZero (φ ∘ U))
    rw [norm_sub_rev] at htri
    change 0.49 * eps ≤ ‖markedTraceZero (φ ∘ U)‖
    linarith
  have htwounit (i : Fin d) (x : S) : ‖w i * φ x‖ = 1 := by
    rw [norm_mul, hw, hφ, one_mul]
  have hp' := trace_within_mean_mass hd p (fun i x => w i * φ x) htwounit
    (0.01 * eps) (by positivity) hdim
  rw [hzero] at hp'
  have hF : 0.99 ≤ eventMass (independent fun _ : Fin d => p) F := by
    refine hp'.trans ?_
    apply eventMass_mono
    intro U hU
    rw [sub_zero] at hU
    exact hU.le
  change 0.98 ≤ eventMass (independent fun _ : Fin d => p) (fun U => E U ∧ F U)
  refine (show (0.98 : ℝ) ≤ eventMass (independent fun _ : Fin d => p) E +
    eventMass (independent fun _ : Fin d => p) F - 1 by linarith).trans
      (event_inter_lower (independent fun _ : Fin d => p) E F)

/-- After the source phase twist, the second marked coefficient is the
original ordinary trace. -/
theorem marked_trace_one_after_twist {d : ℕ} (u : Fin d → ℂ) :
    markedTraceOne (fun i => u i * phase d i) = markedTraceZero u := by
  unfold markedTraceOne markedTraceZero normTrace
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hunit : star (phase d i) * phase d i = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_phase, one_pow, Complex.ofReal_one]
  calc star (phase d i) * (u i * phase d i) = (star (phase d i) * phase d i) * u i := by ring
    _ = id (u i) := by rw [hunit, one_mul]; rfl

/-- **Proposition 4.2** of [TangWright2025]. One invocation of a fixed-word
amplification routine followed by the computational-basis readout distinguishes
the two ensembles with average success at least `0.9`. The amplitude promise
is needed only on the outcomes with large marked trace. -/
theorem actual_proposition42 :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ (q : ℕ) (hq0 : 0 < q) (hq : C ≤ q) (d : ℕ) (hd : 1 < d)
        (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1),
        (C : ℝ) / eps ^ 2 ≤ (d : ℝ) →
        ∀ (anc n : ℕ) (Alg : PreparationAlgorithm (Fin d × Bool) (Fin anc)) (a₀ : ℝ),
        a₀ ≤ 0.49 * eps →
        Alg.start = ((⟨0, by omega⟩ : Fin d), false) → Alg.goodData = (fun x => !x.2) →
        SolvesAmplification Alg n a₀ →
        let p := ensemble1 d q eps hq0 he.le he1
        0.9 ≤ (1 / 2) *
          (p.expect (fun U => amplificationOutProb hd Alg n (phaseEps q ∘ U) false) +
           p.expect (fun U =>
             amplificationOutProb hd Alg n (fun i => phaseEps q (U i) * phase d i) true)) := by
  classical
  obtain ⟨Q, hQ⟩ := actual_biased_mean_window
  let C := max (max Q 2) 480000
  have h2 : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C, h2, ?_⟩
  intro q hq0 hq d hd eps he he1 hdim anc n Alg a₀ ha₀ hstart hgood haa
  have hd0 : 0 < d := by omega
  let μ := muEps eps q hq0 he.le he1
  let p := ensemble1 d q eps hq0 he.le he1
  let φ := phaseEps q
  have hφ (x : Fin q ⊕ Fin (halfCount q)) : ‖φ x‖ = 1 := by
    cases x with
    | inl k => exact norm_phase q k
    | inr k => exact norm_rightPhase q k
  have hmean : eps / 2 < ‖cExpect μ φ‖ := (hQ q (by dsimp [C] at hq; omega) eps he he1).2.1
  have hdsmall : 48 / (0.01 * eps) ^ 2 ≤ (d : ℝ) := by
    have hscale : 48 / (0.01 * eps) ^ 2 = (480000 : ℝ) / eps ^ 2 := by
      field_simp
      ring
    rw [hscale]
    apply le_trans _ hdim
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_max_right (max Q 2) 480000) (sq_nonneg _)
  have hmzero : ∑ i : Fin d, star (phase d i) = 0 := by
    change ∑ i : Fin d, (starRingEnd ℂ) (phase d i) = 0
    rw [← map_sum, phase_sum_zero d hd, map_zero]
  have hmpos := phase_sum_zero d hd
  let E : (Fin d → Fin q ⊕ Fin (halfCount q)) → Prop := fun U =>
    0.49 * eps ≤ ‖markedTraceZero (φ ∘ U)‖ ∧ ‖markedTraceOne (φ ∘ U)‖ ≤ 0.01 * eps
  let F : (Fin d → Fin q ⊕ Fin (halfCount q)) → Prop := fun U =>
    0.49 * eps ≤ ‖markedTraceOne (fun i => φ (U i) * phase d i)‖ ∧
      ‖markedTraceZero (fun i => φ (U i) * phase d i)‖ ≤ 0.01 * eps
  have hE : 0.98 ≤ eventMass p E :=
    marked_trace_pair_mass hd0 μ φ hφ (fun i => star (phase d i))
      (fun i => by rw [norm_star, norm_phase]) hmzero eps he hmean hdsmall
  have hF : 0.98 ≤ eventMass p F := by
    have hf := marked_trace_pair_mass hd0 μ φ hφ (phase d) (norm_phase d) hmpos eps he hmean hdsmall
    refine hf.trans ?_
    apply eventMass_mono
    intro U hU
    refine ⟨?_, ?_⟩
    · rw [marked_trace_one_after_twist]
      exact hU.1
    · simpa only [markedTraceZero, normTrace, id_eq, mul_comm (φ (U _)) (phase d _)] using hU.2
  have hplain : (0.95 : ℝ) * 0.98 ≤ p.expect
      (fun U => amplificationOutProb hd Alg n (φ ∘ U) false) := by
    apply expect_ge_on_good p E _ (fun U => amplification_out_prob_nonneg hd Alg n _ _)
      0.95 0.98 (by norm_num) _ hE
    intro U hU
    exact amplification_readout_on_good_event hd Alg n eps a₀ he ha₀ hstart hgood haa
      (φ ∘ U) (fun i => hφ _) false hU.1 hU.2
  have htwist : (0.95 : ℝ) * 0.98 ≤ p.expect
      (fun U => amplificationOutProb hd Alg n (fun i => φ (U i) * phase d i) true) := by
    apply expect_ge_on_good p F _ (fun U => amplification_out_prob_nonneg hd Alg n _ _)
      0.95 0.98 (by norm_num) _ hF
    intro U hU
    apply amplification_readout_on_good_event hd Alg n eps a₀ he ha₀ hstart hgood haa
      (fun i => φ (U i) * phase d i) _ true hU.1 hU.2
    intro i
    rw [norm_mul, hφ, norm_phase, one_mul]
  change 0.9 ≤ (1 / 2) * (p.expect _ + p.expect _)
  nlinarith

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
