module

public import QatlibQuantumMachineLearning.Papers.LearningExperiments21.MaskedLikelihood
public import QatlibQuantumMachineLearning.Papers.LearningExperiments21.PauliOverlap
public import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion

/-!
# Conventional Pauli learning in Appendix D.3

An arbitrary finite-outcome single-copy POVM can depend on the full classical
history. The same POVM policy is evaluated on the null state and the two
signed Pauli alternatives, and the sign is hidden before any observations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint word_unitary)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open Qatlib.Papers.NoisyLearn26.MainResults (LayerTree tvDist)
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open scoped BigOperators ComplexOrder

noncomputable section
@[expose] public section

private theorem pauli_trace_zero {n : ℕ} (a : NonidentityPauli n) :
    (pauliWord a.val).trace = 0 := by
  have hsite : ∃ k, a.val k ≠ 0 := by
    by_contra! h
    exact a.property (funext h)
  obtain ⟨k, hk⟩ := hsite
  simp only [trace, diag_apply, pauliWord]
  change (∑ i : Fin n → Bool, ∏ j, pauliBool (a.val j) (i j) (i j)) = 0
  rw [← Fintype.prod_sum (fun j (b : Bool) => pauliBool (a.val j) b b)]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  revert hk
  generalize a.val k = v
  fin_cases v <;>
    simp [pauliBool, pauliYBool, Qatlib.Foundations.PureStateMath.PauliX,
      Qatlib.Foundations.PureStateMath.PauliZ, Qatlib.Foundations.PureStateMath.permMatrix]

private theorem pauliWord_sq {n : ℕ} (a : Fin n → Fin 4) :
    pauliWord a * pauliWord a = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (word_unitary a)
  rwa [Matrix.star_eq_conjTranspose, word_adjoint] at h

/-- The positive Pauli eigenspace effect, scaled by two, is positive semidefinite. -/
theorem pauli_one_add_pos {n : ℕ} (a : Fin n → Fin 4) :
    (1 + pauliWord a).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 + pauliWord a)
  rw [conjTranspose_add, conjTranspose_one, word_adjoint] at h
  have he : (1 + pauliWord a) * (1 + pauliWord a) = (2 : ℂ) • (1 + pauliWord a) := by
    simp only [add_mul, mul_add, one_mul, mul_one, pauliWord_sq, two_smul]
    abel
  have h' := (he ▸ h).smul (Complex.zero_le_real.mpr (by norm_num : 0 ≤ (1 / 2 : ℝ)))
  simpa [smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num] using h'

/-- The negative Pauli eigenspace effect, scaled by two, is positive semidefinite. -/
theorem pauli_one_sub_pos {n : ℕ} (a : Fin n → Fin 4) :
    (1 - pauliWord a).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - pauliWord a)
  rw [conjTranspose_sub, conjTranspose_one, word_adjoint] at h
  have he : (1 - pauliWord a) * (1 - pauliWord a) = (2 : ℂ) • (1 - pauliWord a) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, pauliWord_sq, two_smul]
    abel
  have h' := (he ▸ h).smul (Complex.zero_le_real.mpr (by norm_num : 0 ≤ (1 / 2 : ℝ)))
  simpa [smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num] using h'

private theorem pauli_perturbation_pos {n : ℕ} (a : Fin n → Fin 4) (s : ℝ)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) : (1 + (s : ℂ) • pauliWord a).PosSemidef := by
  have hplus := (pauli_one_add_pos a).smul (Complex.zero_le_real.mpr
    (show 0 ≤ (1 + s) / 2 by linarith [hs.1]))
  have hminus := (pauli_one_sub_pos a).smul (Complex.zero_le_real.mpr
    (show 0 ≤ (1 - s) / 2 by linarith [hs.2]))
  convert hplus.add hminus using 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

/-- The common null state in the conventional experiment. -/
def pauliNullState (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • 1

/-- The hard alternative, with a signed amplitude multiplying a traceless Pauli. -/
def pauliAlternativeState {n : ℕ} (a : NonidentityPauli n) (s : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • (1 + (s : ℂ) • pauliWord a.val)

private theorem pauliScale_nonneg (n : ℕ) : 0 ≤ ((2 : ℂ) ^ n)⁻¹ := by
  have h : 0 ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hc : ((2 : ℂ) ^ n)⁻¹ = (↑(((2 : ℝ) ^ n)⁻¹) : ℂ) := by push_cast; rfl
  rw [hc]
  exact Complex.zero_le_real.mpr h

theorem pauliNullState_pos {n : ℕ} : (pauliNullState n).PosSemidef :=
  Matrix.PosSemidef.one.smul (pauliScale_nonneg n)

theorem pauliNullState_trace {n : ℕ} : (pauliNullState n).trace = 1 := by
  have hdim : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
  simp [pauliNullState, trace_smul, trace_one, hdim]

theorem pauliAlternativeState_pos {n : ℕ} (a : NonidentityPauli n) (s : ℝ)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) : (pauliAlternativeState a s).PosSemidef :=
  (pauli_perturbation_pos a.val s hs).smul (pauliScale_nonneg n)

theorem pauliAlternativeState_trace {n : ℕ} (a : NonidentityPauli n) (s : ℝ) :
    (pauliAlternativeState a s).trace = 1 := by
  simp [pauliAlternativeState, trace_smul, trace_add, pauli_trace_zero, Reg]

/-- On the null state, the selected nonidentity Pauli has zero expectation. -/
theorem pauliNull_expectation {n : ℕ} (a : NonidentityPauli n) :
    (trace (pauliWord a.val * pauliNullState n)).re = 0 := by
  simp [pauliNullState, trace_smul, pauli_trace_zero]

/-- The alternative state's expectation in its own Pauli direction is its signed amplitude. -/
theorem pauliAlternative_expectation {n : ℕ} (a : NonidentityPauli n) (s : ℝ) :
    (trace (pauliWord a.val * pauliAlternativeState a s)).re = s := by
  have hdim : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
  have ht : (trace (pauliWord a.val * pauliAlternativeState a s)) = (s : ℂ) := by
    simp only [pauliAlternativeState, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      pauliWord_sq, trace_smul, trace_add, smul_eq_mul, pauli_trace_zero, zero_add, trace_one,
      hdim, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  rw [ht, Complex.ofReal_re]

/-- A conventional policy chooses an arbitrary finite-outcome POVM after each history. -/
structure ConventionalPauliPolicy (n t : ℕ) (O : Type*) [Fintype O] where
  effect : (i : Fin t) → (Fin i.val → O) → O → Matrix (Reg n) (Reg n) ℂ
  pos : ∀ i history o, (effect i history o).PosSemidef
  complete : ∀ i history, (∑ o, effect i history o) = 1

/-- The adaptive classical-memory tree with its single-copy Born probabilities. -/
def ConventionalPauliPolicy.learningTree {n t : ℕ} {O : Type*} [Fintype O]
    (policy : ConventionalPauliPolicy n t O) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : LayerTree O t where
  kernel i history o := (trace (policy.effect i history o * ρ)).re
  kernel_nonneg i history o := trace_mul_nonneg (policy.pos i history o) hρ
  kernel_sum_one i history := by
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, policy.complete, one_mul, htr,
      Complex.one_re]

/-- A rescaled Pauli overlap, with zero assigned to a zero effect. -/
def pauliTilt {n : ℕ} (a : NonidentityPauli n) (s : ℝ) (E : Matrix (Reg n) (Reg n) ℂ) : ℝ :=
  s * (trace (E * pauliWord a.val)).re / E.trace.re

private theorem real_trace_nonneg {n : ℕ} (E : Matrix (Reg n) (Reg n) ℂ) (hE : E.PosSemidef) :
    0 ≤ E.trace.re := by
  simpa only [mul_one] using trace_mul_nonneg hE Matrix.PosSemidef.one

private theorem effect_eq_zero_of_trace_re {n : ℕ} (E : Matrix (Reg n) (Reg n) ℂ)
    (hE : E.PosSemidef) (hzero : E.trace.re = 0) : E = 0 := by
  apply hE.trace_eq_zero_iff.mp
  apply Complex.ext
  · simpa using hzero
  · have h : star E.trace = E.trace := by rw [← trace_conjTranspose, hE.isHermitian.eq]
    have him := congrArg Complex.im h
    change -E.trace.im = E.trace.im at him
    simp only [Complex.zero_im]
    linarith

private theorem tilt_mem_Icc {n : ℕ} (a : NonidentityPauli n) (s : ℝ)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (E : Matrix (Reg n) (Reg n) ℂ) (hE : E.PosSemidef) :
    pauliTilt a s E ∈ Set.Icc (-1 : ℝ) 1 := by
  have ht := real_trace_nonneg E hE
  rcases ht.eq_or_lt with hzero | hpos
  · simp [pauliTilt, hzero.symm]
  have hplus := trace_mul_nonneg hE (pauli_one_add_pos a.val)
  have hminus := trace_mul_nonneg hE (pauli_one_sub_pos a.val)
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, trace_add, trace_sub,
    Complex.add_re, Complex.sub_re] at hplus hminus
  have hoverlap : |(trace (E * pauliWord a.val)).re| ≤ E.trace.re := abs_le.mpr
    ⟨by linarith, by linarith⟩
  apply abs_le.mp
  rw [pauliTilt, abs_div, abs_mul, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  rw [one_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hs)).trans hoverlap

/-- A positive effect gives a Born likelihood linear in the signed Pauli tilt. -/
theorem pauli_alternative_born_factor {n : ℕ} (a : NonidentityPauli n) (s : ℝ)
    (E : Matrix (Reg n) (Reg n) ℂ) (hE : E.PosSemidef) :
    (trace (E * pauliAlternativeState a s)).re =
      (trace (E * pauliNullState n)).re * (1 + pauliTilt a s E) := by
  rcases (real_trace_nonneg E hE).eq_or_lt with hzero | hpos
  · simp [effect_eq_zero_of_trace_re E hE hzero.symm, pauliTilt]
  simp only [pauliAlternativeState, pauliNullState, pauliTilt, Matrix.mul_smul, Matrix.mul_add,
    Matrix.mul_one, trace_smul, trace_add, smul_eq_mul]
  have hscale : ((2 : ℂ) ^ n)⁻¹ = (↑(((2 : ℝ) ^ n)⁻¹) : ℂ) := by push_cast; rfl
  rw [hscale]
  simp only [Complex.re_ofReal_mul, Complex.add_re]
  field_simp [hpos.ne']

/-- The squared Pauli tilts of a positive effect sum to at most the density-operator bound. -/
theorem pauli_tilt_moment_le {n : ℕ} (s : ℝ) (E : Matrix (Reg n) (Reg n) ℂ) (hE : E.PosSemidef) :
    (∑ a : NonidentityPauli n, (pauliTilt a s E) ^ 2) ≤ s ^ 2 * ((2 : ℝ) ^ n - 1) := by
  rcases (real_trace_nonneg E hE).eq_or_lt with hzero | hpos
  · have hd : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    simp only [pauliTilt, hzero.symm, div_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hd)
  let A : Matrix (Reg n) (Reg n) ℂ := (↑(E.trace.re)⁻¹ : ℂ) • E
  have hA : A.PosSemidef := hE.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le))
  have hre : (↑E.trace.re : ℂ) = E.trace := by
    have h : star E.trace = E.trace := by rw [← trace_conjTranspose, hE.isHermitian.eq]
    have him := congrArg Complex.im h
    change -E.trace.im = E.trace.im at him
    apply Complex.ext
    · exact Complex.ofReal_re _
    · simp only [Complex.ofReal_im]
      linarith
  have htr : A.trace = 1 := by
    change (trace ((↑(E.trace.re)⁻¹ : ℂ) • E)) = 1
    rw [trace_smul, smul_eq_mul, Complex.ofReal_inv, hre]
    apply inv_mul_cancel₀
    exact fun h => hpos.ne' (by simp [h])
  have hfactor (a : NonidentityPauli n) :
      pauliTilt a s E = s * (trace (pauliWord a.val * A)).re := by
    simp only [pauliTilt, A, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, trace_mul_comm (pauliWord a.val)]
    ring
  simp only [hfactor, mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (nonidentity_pauli_overlap_sum_le A hA htr) (sq_nonneg s)

/-- Averaged over the nonidentity labels, (t) separate-copy experiments can
distinguish the hidden sign alternative from the null only with the stated
transcript total variation. -/
theorem conventional_pauli_average_tv_le {n t : ℕ} {O : Type*} [Fintype O]
    [Nonempty (NonidentityPauli n)] (policy : ConventionalPauliPolicy n t O) :
    let nul := policy.learningTree (pauliNullState n) pauliNullState_pos pauliNullState_trace
    let pos := fun a : NonidentityPauli n => policy.learningTree (pauliAlternativeState a (9 / 10))
      (pauliAlternativeState_pos a _ (by constructor <;> norm_num)) (pauliAlternativeState_trace a _)
    let neg := fun a : NonidentityPauli n => policy.learningTree (pauliAlternativeState a (-9 / 10))
      (pauliAlternativeState_pos a _ (by constructor <;> norm_num)) (pauliAlternativeState_trace a _)
    (∑ a, tvDist (layerTreeLaw nul).prob (hiddenSignLaw (layerTreeLaw (pos a))
      (layerTreeLaw (neg a))).prob) / Fintype.card (NonidentityPauli n) ≤
      (t : ℝ) * (((9 / 10 : ℝ) ^ 2 * ((2 : ℝ) ^ n - 1)) / Fintype.card (NonidentityPauli n)) := by
  dsimp only
  apply masked_layerTree_average_tv_le _
    _ _ (fun a i history o => pauliTilt a (9 / 10) (policy.effect i history o))
  · intro a i history o
    exact tilt_mem_Icc a _ (by constructor <;> norm_num) _ (policy.pos i history o)
  · intro a i history o
    exact pauli_alternative_born_factor a _ _ (policy.pos i history o)
  · intro a i history o
    change (trace (policy.effect i history o * pauliAlternativeState a (-9 / 10))).re = _
    rw [pauli_alternative_born_factor a _ _ (policy.pos i history o)]
    let p := (trace (policy.effect i history o * pauliNullState n)).re
    change p * (1 + pauliTilt a (-9 / 10) (policy.effect i history o)) =
      p * (1 - pauliTilt a (9 / 10) (policy.effect i history o))
    unfold pauliTilt
    ring
  · intro i history o
    have hc : (Fintype.card (NonidentityPauli n) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [div_mul_cancel₀ _ hc]
    exact pauli_tilt_moment_le _ _ (policy.pos i history o)

end
end
end QatlibQuantumMachineLearning.Papers.LearningExperiments21
