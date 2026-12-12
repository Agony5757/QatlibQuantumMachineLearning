module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliPredictionError
public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.SupportMultiplicity
public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliPreparation

/-! Repair and counterexample for the coefficient count in arXiv:2402.08721v6,
Section 3.4, Eqs. (35)–(36). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.NonUnitalBP24

open ProcessShadow23 (pauliWeight)

/-- All nonidentity Pauli terms of a K-local decomposition, before testing whether
their coefficients vanish. -/
def nonidentityPauliTerms (n K : ℕ) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter fun p => 0 < pauliWeight p ∧ pauliWeight p ≤ K

/-- Every weight-k subset of sites allows three choices of Pauli letter at each site. -/
theorem nonidentityPauliTerms_card (n K : ℕ) :
    (nonidentityPauliTerms n K).card = ∑ k ∈ Finset.Icc 1 K, n.choose k * 3 ^ k := by
  have hset : nonidentityPauliTerms n K =
      Finset.univ.filter (fun p : Fin n → Fin 4 => pauliWeight p ∈ Finset.Icc 1 K) := by
    ext p
    simp [nonidentityPauliTerms, Nat.succ_le_iff]
  rw [hset, ← Finset.sum_card_fiberwise_eq_card_filter _ _ pauliWeight]
  exact Finset.sum_congr rfl fun k _ => TraceQKernel23.card_pauliWords_weight n k

private theorem choose_le_choose_of_le_half {n k K : ℕ} (hk : k ≤ K) (hK : K ≤ n / 2) :
    n.choose k ≤ n.choose K := by
  induction hk using Nat.decreasingInduction with
  | self => rfl
  | of_succ j hj ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (hj.trans_le hK)).trans ih

/-- The corrected support-count estimate. The restriction K ≤ n/2 is needed only for
the bound by the largest weight, not for the binomial sum. -/
theorem localPauli_count_le_factorial {n K : ℕ} (hK : 0 < K) (hhalf : K ≤ n / 2) :
    (∑ k ∈ Finset.Icc 1 K, (n.choose k : ℝ) * 3 ^ k) ≤
      3 ^ K * (n : ℝ) ^ K / ((K - 1).factorial : ℝ) := by
  have fact : (K.factorial : ℝ) = (K : ℝ) * ((K - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    simp [Nat.factorial_succ]
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hf0 : (((K - 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (K - 1))
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 K, (n.choose K : ℝ) * 3 ^ K := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := (Finset.mem_Icc.mp hk).2
      exact mul_le_mul
        (by exact_mod_cast choose_le_choose_of_le_half hk' hhalf)
        (pow_le_pow_right₀ (by norm_num) hk') (by positivity) (by positivity)
    _ = (K : ℝ) * ((n.choose K : ℝ) * 3 ^ K) := by simp
    _ ≤ (K : ℝ) * (((n : ℝ) ^ K / (K.factorial : ℝ)) * 3 ^ K) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div K n) (by positivity)) (by positivity)
    _ = _ := by rw [fact]; field_simp

/-- The Euclidean norm of the coefficients of all nonidentity normalized Pauli words. -/
noncomputable def nonidentityCoefficientNorm {n : ℕ} (h : (Fin n → Fin 4) → ℝ) : ℝ :=
  Real.sqrt (∑ p ∈ Finset.univ.filter (fun p => 0 < pauliWeight p), (h p) ^ 2)

/-- The normalization-independent part of the repaired Eq. (36). Coefficients in the
paper's convention multiply the Hilbert–Schmidt-normalized Pauli basis. -/
theorem localPauli_coefficientNorm_le_binomial {n K : ℕ} (h : (Fin n → Fin 4) → ℝ)
    {hmax : ℝ} (hmax_nonneg : 0 ≤ hmax)
    (hlocal : ∀ p, K < pauliWeight p → h p = 0)
    (hbounded : ∀ p ∈ nonidentityPauliTerms n K, |h p| ≤ hmax) :
    nonidentityCoefficientNorm h ≤
      hmax * Real.sqrt (∑ k ∈ Finset.Icc 1 K, (n.choose k : ℝ) * 3 ^ k) := by
  let W := nonidentityPauliTerms n K
  have hsum : (∑ p ∈ Finset.univ.filter (fun p => 0 < pauliWeight p), (h p) ^ 2) =
      ∑ p ∈ W, (h p) ^ 2 := by
    symm
    apply Finset.sum_subset
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    · intro p hp hp'
      have hwp : K < pauliWeight p := by
        have hp0 := (Finset.mem_filter.mp hp).2
        simp [W, nonidentityPauliTerms, hp0] at hp'
        exact hp'
      simp [hlocal p hwp]
  have hcount : (W.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, (n.choose k : ℝ) * 3 ^ k := by
    exact_mod_cast (nonidentityPauliTerms_card n K).le
  unfold nonidentityCoefficientNorm
  rw [hsum, ← Real.sqrt_sq hmax_nonneg, ← Real.sqrt_mul (sq_nonneg hmax)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _p ∈ W, hmax ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← sq_abs (h p)]
      exact (sq_le_sq₀ (abs_nonneg _) hmax_nonneg).mpr (hbounded p hp)
    _ = (W.card : ℝ) * hmax ^ 2 := by simp
    _ ≤ hmax ^ 2 * ∑ k ∈ Finset.Icc 1 K, (n.choose k : ℝ) * 3 ^ k := by
      rw [mul_comm (W.card : ℝ)]
      exact mul_le_mul_of_nonneg_left hcount (sq_nonneg _)

/-- Corrected Eq. (36) when the coefficient maximum uses absolute values and all
three Pauli letters at a nonidentity site are allowed. -/
theorem localPauli_coefficientNorm_le_factorial {n K : ℕ} (h : (Fin n → Fin 4) → ℝ)
    (hK : 0 < K) (hhalf : K ≤ n / 2) {hmax : ℝ} (hmax_nonneg : 0 ≤ hmax)
    (hlocal : ∀ p, K < pauliWeight p → h p = 0)
    (hbounded : ∀ p ∈ nonidentityPauliTerms n K, |h p| ≤ hmax) :
    nonidentityCoefficientNorm h ≤
      hmax * Real.sqrt (3 ^ K * (n : ℝ) ^ K / ((K - 1).factorial : ℝ)) :=
  (localPauli_coefficientNorm_le_binomial h hmax_nonneg hlocal hbounded).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (localPauli_count_le_factorial hK hhalf))
      hmax_nonneg)

/-- Assign unit coefficients to X, Y and Z at either site, and zero elsewhere. -/
def twoQubitOneLocalCoefficients (p : Fin 2 → Fin 4) : ℝ := if pauliWeight p = 1 then 1 else 0

/-- Only weight-one words have a nonzero coefficient. -/
theorem twoQubitOneLocalCoefficients_local (p : Fin 2 → Fin 4) (hp : 1 < pauliWeight p) :
    twoQubitOneLocalCoefficients p = 0 := by
  simp [twoQubitOneLocalCoefficients, hp.ne']

/-- All six active coefficients have magnitude one. -/
theorem twoQubitOneLocalCoefficients_abs_le_one (p : Fin 2 → Fin 4) :
    |twoQubitOneLocalCoefficients p| ≤ 1 := by
  unfold twoQubitOneLocalCoefficients
  split_ifs <;> norm_num

/-- The coefficient maximum equals one and is attained. -/
theorem twoQubitOneLocalCoefficients_attains_one :
    ∃ p, twoQubitOneLocalCoefficients p = 1 := by
  refine ⟨![(1 : Fin 4), 0], ?_⟩
  have hp : pauliWeight (![(1 : Fin 4), 0]) = 1 := by decide
  simp [twoQubitOneLocalCoefficients, hp]

/-- Six single-site Pauli letters give squared norm six. -/
theorem twoQubitOneLocalCoefficients_norm :
    nonidentityCoefficientNorm twoQubitOneLocalCoefficients = Real.sqrt 6 := by
  unfold nonidentityCoefficientNorm
  congr 1
  simp only [twoQubitOneLocalCoefficients, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast

/-- The literal finite-width bound in Eq. (36) would give √2 for this 1-local
two-qubit example. Its actual coefficient norm is √6. -/
theorem eq36_counterexample_two_qubits :
    Real.sqrt 2 < nonidentityCoefficientNorm twoQubitOneLocalCoefficients := by
  rw [twoQubitOneLocalCoefficients_norm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)


open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint)
open ProcessShadow23 (pauli_word_trace_mul)

/-- Reciprocal square root of the register dimension. -/
noncomputable def pauliScale (n : ℕ) : ℝ := (Real.sqrt ((2 : ℝ) ^ n))⁻¹

/-- A Hamiltonian constructed from the paper's Hilbert–Schmidt-normalized words. -/
noncomputable def normalizedPauliHamiltonian {n : ℕ} (h : (Fin n → Fin 4) → ℝ) :
    Matrix (Reg n) (Reg n) ℂ :=
  ∑ p, (((h p * pauliScale n : ℝ) : ℂ)) • pauliWord p

/-- Real Pauli coordinates reconstruct a Hermitian observable. -/
theorem normalizedPauliHamiltonian_hermitian {n : ℕ} (h : (Fin n → Fin 4) → ℝ) :
    (normalizedPauliHamiltonian h).IsHermitian := by
  change (normalizedPauliHamiltonian h)ᴴ = normalizedPauliHamiltonian h
  simp [normalizedPauliHamiltonian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    word_adjoint]

/-- Coefficient recovery in exactly the normalization used by Eq. (36). -/
theorem normalizedPauliHamiltonian_coefficient {n : ℕ} (h : (Fin n → Fin 4) → ℝ)
    (p : Fin n → Fin 4) :
    pauliScale n * (pauliWord p * normalizedPauliHamiltonian h).trace.re = h p := by
  have hr0 : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have hr : pauliScale n ^ 2 * (2 : ℝ)^n = 1 := by
    rw [pauliScale, inv_pow, Real.sq_sqrt hr0.le, inv_mul_cancel₀ hr0.ne']
  have hp (w : Fin n → Fin 4) : (pauliWord p * pauliWord w).trace.re =
      if p = w then (2 : ℝ)^n else 0 := by
    rw [pauli_word_trace_mul]
    split_ifs
    · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
    · exact Complex.zero_re
  simp only [normalizedPauliHamiltonian, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, hp, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ = h p * (pauliScale n ^ 2 * (2 : ℝ)^n) := by ring
    _ = h p := by rw [hr, mul_one]

/-- The counterexample represents a Hermitian Hamiltonian with no weights above one,
and the coefficients recovered from the normalized Pauli basis have the claimed norm. -/
theorem eq36_counterexample_physical_hamiltonian :
    let H := normalizedPauliHamiltonian twoQubitOneLocalCoefficients
    let h := fun p : Fin 2 → Fin 4 => pauliScale 2 * (pauliWord p * H).trace.re
    H.IsHermitian ∧ (∀ p, 1 < pauliWeight p → h p = 0) ∧
      (∀ p, |h p| ≤ 1) ∧ Real.sqrt 2 < nonidentityCoefficientNorm h := by
  dsimp only
  simp only [normalizedPauliHamiltonian_coefficient]
  exact ⟨normalizedPauliHamiltonian_hermitian _, twoQubitOneLocalCoefficients_local,
    twoQubitOneLocalCoefficients_abs_le_one, eq36_counterexample_two_qubits⟩

/-- Even for a literal index cutoff of one in §3.4, a negative first
coefficient and zero elsewhere have signed maximum zero. The first word
may be any weight-one Pauli in the chosen ordering. -/
theorem eq36_signed_maximum_failure (a : Fin 2 → Fin 4) (ha : pauliWeight a = 1) :
    let h := fun p => if p = a then (-1 : ℝ) else 0
    (normalizedPauliHamiltonian h).IsHermitian ∧
    (∀ p, p ≠ a → h p = 0) ∧ (∀ p, h p ≤ 0) ∧
    (∃ p, 0 < pauliWeight p ∧ h p = 0) ∧ nonidentityCoefficientNorm h = 1 := by
  intro h
  have hb : pauliWeight (fun _ : Fin 2 => (1 : Fin 4)) = 2 := by decide
  have hne : (fun _ : Fin 2 => (1 : Fin 4)) ≠ a := by
    intro he
    rw [he, ha] at hb
    contradiction
  refine ⟨normalizedPauliHamiltonian_hermitian h, fun p hp => ite_eq_right hp, ?_,
    ⟨_, by rw [hb]; decide, ite_eq_right hne⟩, ?_⟩
  · intro p
    unfold h
    split <;> norm_num
  · unfold nonidentityCoefficientNorm
    rw [Finset.sum_eq_single_of_mem a (by simp [ha])]
    · simp [h]
    · intro p _ hp
      simp [h, hp]

end QatlibQuantumMachineLearning.Papers.NonUnitalBP24
