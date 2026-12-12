module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliPreparation

/-!
# One quantum statistical query for a set of Pauli coefficients

In arXiv:2310.02254v3, Eqs. (11), (53), (78)–(80), the input register is
first. We include the factor 2⁻ⁿ in the outer product, so that the vector
before forming the outer product consists of the unscaled matrix entries.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis
open ProcessShadow23 (pauli_word_trace_mul)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The input-output pair in Eq. (11) has amplitude proportional to U(output,input). -/
def entries (A : Matrix (Reg n) (Reg n) ℂ) (ij : Reg n × Reg n) : ℂ := A ij.2 ij.1

/-- Normalized Choi density of a unitary, allowing arbitrary matrices in algebraic identities. -/
noncomputable def choi (A : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  ((1 / 2 : ℂ)^n) • vecMulVec (entries A) (star (entries A))

/-- The Hilbert–Schmidt product in the input-first register order. -/
theorem entries_dot (A B : Matrix (Reg n) (Reg n) ℂ) :
    star (entries A) ⬝ᵥ entries B = (Aᴴ * B).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, entries,
    Matrix.trace, diag_apply, mul_apply, conjTranspose_apply]

/-- Choi operators are positive semidefinite. -/
theorem choi_psd (A : Matrix (Reg n) (Reg n) ℂ) : (choi A).PosSemidef := by
  have h : 0 ≤ (1 / 2 : ℂ)^n := by
    simp
  exact (Matrix.posSemidef_vecMulVec_self_star (entries A)).smul h

/-- For unitary input the Choi operator has trace one. -/
theorem choi_trace (U : Matrix.unitaryGroup (Reg n) ℂ) : (choi U.val).trace = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [choi, Matrix.trace_smul, trace_vecMulVec, dotProduct_comm, entries_dot,
    ← Matrix.star_eq_conjTranspose, h]
  simp [Matrix.trace_one, smul_eq_mul]

/-- The observable in Lemma 3.3, a sum of Pauli Choi projectors. -/
noncomputable def pauliTest (T : Finset (Fin n → Fin 4)) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  ∑ p ∈ T, choi (pauliWord p)

/-- Distinct Pauli Choi projectors have orthogonal ranges. -/
theorem pauli_choi_mul (p q : Fin n → Fin 4) :
    choi (pauliWord p) * choi (pauliWord q) = if p = q then choi (pauliWord p) else 0 := by
  rw [choi, choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot,
    word_adjoint, pauli_word_trace_mul, vecMulVec_smul, smul_smul, smul_smul]
  by_cases h : p = q
  · subst q
    simp
  · simp [h]

/-- The subset observable is an orthogonal projection. -/
theorem pauliTest_projector (T : Finset (Fin n → Fin 4)) :
    (pauliTest T).IsHermitian ∧ pauliTest T * pauliTest T = pauliTest T := by
  have h : (pauliTest T).PosSemidef := Matrix.posSemidef_sum T (fun p _ => choi_psd _)
  refine ⟨h.isHermitian, ?_⟩
  unfold pauliTest
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Matrix.mul_sum]
  simp [pauli_choi_mul, hp]

/-- Summing over every Pauli word gives the identity on both registers. -/
theorem pauliTest_univ (n : ℕ) : pauliTest (n := n) Finset.univ = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h (p : Fin n → Fin 4) : star (pauliWord p l k) = pauliWord p k l :=
    congrArg (fun B => B k l) (word_adjoint p)
  simp only [pauliTest, Matrix.sum_apply, choi, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    Pi.star_apply, entries, h, ← mul_assoc, word_resolution, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj, eq_comm]

/-- Both effects are positive, giving the required contraction observable for Eq. (53). -/
theorem pauliTest_effect (T : Finset (Fin n → Fin 4)) :
    0 ≤ pauliTest T ∧ pauliTest T ≤ 1 := by
  have pos (S : Finset (Fin n → Fin 4)) : 0 ≤ pauliTest S :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_sum S fun _ _ => choi_psd _)
  have h : pauliTest T + pauliTest Tᶜ = 1 := by
    rw [← pauliTest_univ n]
    exact Finset.sum_add_sum_compl T (fun p => choi (pauliWord p))
  exact ⟨pos T, h ▸ le_add_of_nonneg_right (pos Tᶜ)⟩

/-- Born weight of one Pauli word, including complex Fourier coefficients. -/
theorem pauli_choi_born (A : Matrix (Reg n) (Reg n) ℂ) (p : Fin n → Fin 4) :
    (choi (pauliWord p) * choi A).trace = (‖pauliCoefficient A p‖ ^ 2 : ℝ) := by
  have hc : entries (pauliWord p) ⬝ᵥ star (entries A) =
      star ((pauliWord p * A).trace) := by
    rw [dotProduct_comm, star_dotProduct, entries_dot, word_adjoint]
  rw [choi, choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot,
    word_adjoint, vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_vecMulVec, hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp only [pauliCoefficient, smul_eq_mul, map_mul, map_pow, map_div₀, map_one, map_ofNat,
    Complex.star_def]
  ring

/-- Eqs. (78)–(79). A single Choi observable measures precisely the selected Fourier mass. -/
theorem pauliTest_mass (A : Matrix (Reg n) (Reg n) ℂ) (T : Finset (Fin n → Fin 4)) :
    (pauliTest T * choi A).trace.re = ∑ p ∈ T, ‖pauliCoefficient A p‖ ^ 2 := by
  simp only [pauliTest, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
    pauli_choi_born, Complex.ofReal_re]

/-- Parseval for an arbitrary unitary follows by querying the complete basis. -/
theorem pauli_mass_one (U : Matrix.unitaryGroup (Reg n) ℂ) :
    ∑ p, ‖pauliCoefficient U.val p‖ ^ 2 = 1 := by
  rw [← pauliTest_mass, pauliTest_univ, Matrix.one_mul, choi_trace, Complex.one_re]

/-- A physical trace-one state on the doubled register. -/
noncomputable def choiState (U : Matrix.unitaryGroup (Reg n) ℂ) : MState (Reg n × Reg n) where
  M := ⟨choi U.val, (choi_psd U.val).isHermitian.isSelfAdjoint⟩
  nonneg := HermitianMat.zero_le_iff.mpr (choi_psd U.val)
  tr := by
    change (choi U.val).trace.re = 1
    rw [choi_trace, Complex.one_re]

/-- The observable meets the operator-norm condition of Eq. (53), even for the empty set. -/
theorem pauliTest_norm (T : Finset (Fin n → Fin 4)) : ‖pauliTest T‖ ≤ 1 := by
  obtain ⟨hh, he⟩ := pauliTest_projector T
  have h : ‖star (pauliTest T) * pauliTest T‖ = ‖pauliTest T‖ * ‖pauliTest T‖ :=
    CStarRing.norm_star_mul_self
  rw [Matrix.star_eq_conjTranspose, hh.eq, he] at h
  nlinarith

/-- Validity of a state-query response as in Eq. (53). -/
def accepts (ρ : MState (Reg n × Reg n)) (M : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ)
    (τ reply : ℝ) : Prop :=
  M.IsHermitian ∧ ‖M‖ ≤ 1 ∧ 0 ≤ τ ∧ |reply - (M * ρ.M.mat).trace.re| ≤ τ

/-- Lemma 3.3. The legal replies to this single query are exactly the τ-estimates
of the desired subset mass. The observable depends only on the requested words. -/
theorem one_query_iff (U : Matrix.unitaryGroup (Reg n) ℂ) (T : Finset (Fin n → Fin 4))
    (τ reply : ℝ) (hτ : 0 ≤ τ) :
    accepts (choiState U) (pauliTest T) τ reply ↔
      |reply - ∑ p ∈ T, ‖pauliCoefficient U.val p‖ ^ 2| ≤ τ := by
  change ((pauliTest T).IsHermitian ∧ ‖pauliTest T‖ ≤ 1 ∧ 0 ≤ τ ∧
    |reply - (pauliTest T * choi U.val).trace.re| ≤ τ) ↔ _
  rw [pauliTest_mass]
  exact ⟨fun h => h.2.2.2, fun h => ⟨(pauliTest_projector T).1, pauliTest_norm T, hτ, h⟩⟩

end QatlibQuantumMachineLearning.Papers.UnitaryQSQ23
