module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.LayeredGenerator

/-! A signed decomposition stress test for the assumptions of Theorem 5. -/

public section

set_option autoImplicit false

open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator Kronecker BigOperators

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

private def sz : Matrix Bool Bool ℂ := Matrix.diagonal fun i => if i then -1 else 1
private def sx : Matrix Bool Bool ℂ := Matrix.of fun i j => if i = j then 0 else 1

private theorem sz_hermitian : sz.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [sz]

private theorem sx_hermitian : sx.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [sx]

private theorem sz_sq : sz * sz = 1 := by
  ext i j
  cases i <;> cases j <;> simp [sz, Matrix.mul_apply]

private theorem sx_sq : sx * sx = 1 := by
  ext i j
  cases i <;> cases j <;> simp [sx, Matrix.mul_apply]

private theorem sz_trace : sz.trace = 0 := by simp [sz, Matrix.trace_diagonal]

/-- Pauli Z on the first qubit of a finite composite system. -/
def signedAxisZ : Matrix (Bool × K) (Bool × K) ℂ := sz ⊗ₖ (1 : Matrix K K ℂ)

/-- Pauli X on the first qubit, with a fixed identity on the remaining system. -/
def signedAxisX : Matrix (Bool × K) (Bool × K) ℂ := sx ⊗ₖ (1 : Matrix K K ℂ)

omit [Fintype K] [Nonempty K] in
private theorem signed_axis_z_hermitian : (signedAxisZ (K := K)).IsHermitian := by
  unfold Matrix.IsHermitian signedAxisZ
  rw [Matrix.conjTranspose_kronecker, sz_hermitian.eq, Matrix.conjTranspose_one]

omit [Fintype K] [Nonempty K] in
private theorem signed_axis_x_hermitian : (signedAxisX (K := K)).IsHermitian := by
  unfold Matrix.IsHermitian signedAxisX
  rw [Matrix.conjTranspose_kronecker, sx_hermitian.eq, Matrix.conjTranspose_one]

omit [Nonempty K] in
private theorem signed_axis_z_square : (signedAxisZ (K := K)) ^ 2 = 1 := by
  rw [signedAxisZ, pow_two, ← Matrix.mul_kronecker_mul, sz_sq, Matrix.one_mul, Matrix.one_kronecker_one]

omit [Nonempty K] in
private theorem signed_axis_x_square : (signedAxisX (K := K)) ^ 2 = 1 := by
  rw [signedAxisX, pow_two, ← Matrix.mul_kronecker_mul, sx_sq, Matrix.one_mul, Matrix.one_kronecker_one]

omit [Nonempty K] in
private theorem signed_axis_z_trace : (signedAxisZ (K := K)).trace = 0 := by
  rw [signedAxisZ, Matrix.trace_kronecker, sz_trace, zero_mul]

omit [Fintype K] [Nonempty K] in
private theorem signed_axis_x_diag (i : Bool × K) : signedAxisX i i = 0 := by
  simp [signedAxisX, Matrix.kroneckerMap_apply, sx]

/-- The full observable of the signed decomposition test is d times
the first-qubit Pauli Z, where d is the system dimension. -/
noncomputable def signedAmplifiedObservable : Matrix (Bool × K) (Bool × K) ℂ :=
  (Fintype.card (Bool × K) : ℂ) • signedAxisZ

omit [Nonempty K] in
private theorem amplified_hermitian : (signedAmplifiedObservable (K := K)).IsHermitian := by
  unfold Matrix.IsHermitian signedAmplifiedObservable
  rw [Matrix.conjTranspose_smul, signed_axis_z_hermitian]
  congr
  simp

omit [Nonempty K] in
private theorem amplified_trace_coefficient :
    traceCoefficient (signedAmplifiedObservable (K := K)) =
      (Fintype.card (Bool × K) : ℝ)^3 / ((Fintype.card (Bool × K) : ℝ)^2 - 1) := by
  have hsquare : (signedAmplifiedObservable (K := K)) ^ 2 =
      ((Fintype.card (Bool × K) : ℂ) ^ 2) • (1 : Matrix (Bool × K) (Bool × K) ℂ) := by
    rw [signedAmplifiedObservable, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_two, ← pow_two, signed_axis_z_square]
  rw [traceCoefficient, hsquare, signedAmplifiedObservable, Matrix.trace_smul,
    Matrix.trace_smul, signed_axis_z_trace, Matrix.trace_one]
  simp only [smul_eq_mul, mul_zero, Complex.zero_re]
  rw [show (Fintype.card (Bool × K) : ℂ) ^ 2 * Fintype.card (Bool × K) =
      Complex.ofReal ((Fintype.card (Bool × K) : ℝ) ^ 3) by push_cast; ring]
  simp only [Complex.ofReal_re, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero]

/-- The first qubit is initially zero and the rest of the system is in basis state k. -/
def signedZeroBasis (k : K) : Bool × K → ℂ := Pi.single (false, k) 1

omit [Fintype K] [Nonempty K] in
private theorem zero_basis_density (k : K) :
    pureDensity (signedZeroBasis k) = Matrix.single (false, k) (false, k) 1 := by
  ext a b
  simp only [pureDensity, signedZeroBasis, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply,
    Matrix.single_apply]
  split_ifs <;> simp_all
  grind

omit [Nonempty K] in
private theorem zero_basis_generator_variance (k : K) :
    generatorVariance signedAxisX (signedZeroBasis k) = 1 := by
  rw [generatorVariance, signed_axis_x_square, Matrix.mul_one, zero_basis_density,
    Matrix.trace_single_mul, signed_axis_x_diag]
  simp

/-- The unitary path for the signed decomposition witness. -/
noncomputable def signedAmplifiedAnsatz (θ : ℝ) : Matrix.unitaryGroup (Bool × K) ℂ :=
  singleLayerCircuit signedAxisX signed_axis_x_hermitian 1 1 θ

omit [Nonempty K] in
private theorem signed_amp_ansatz_zero :
    (signedAmplifiedAnsatz (K := K) 0 : Matrix (Bool × K) (Bool × K) ℂ) = 1 := by
  simp [signedAmplifiedAnsatz, singleLayerCircuit, generatorExponential]

/-- The first-qubit witness has variance 2d³/(d²−1) under normalized
Haar for the actual learned cost. -/
theorem signed_amplified_haar_variance [MeasurableSpace (Matrix.unitaryGroup (Bool × K) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Bool × K) ℂ)] (k : K) :
    let g := fun v => deriv (fun θ => learningCost signedAmplifiedObservable
      (pureDensity (signedZeroBasis k)) (signedAmplifiedAnsatz θ) v) 0
    (∫ v, (g v)^2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 =
      2 * (Fintype.card (Bool × K) : ℝ)^3 / ((Fintype.card (Bool × K) : ℝ)^2 - 1) := by
  have hd : 1 < Fintype.card (Bool × K) := by
    have hK := Fintype.card_pos (α := K)
    simp only [Fintype.card_prod, Fintype.card_bool]
    omega
  have hψ : star (signedZeroBasis k) ⬝ᵥ signedZeroBasis k = 1 := by
    simp only [signedZeroBasis, dotProduct, Pi.star_apply, Pi.single_apply]
    simp [apply_ite]
  have hDerivative (i j : Bool × K) :=
    single_layer_circuit_hasDerivAt signedAxisX signed_axis_x_hermitian 1 1 0 i j
  have hDerivative' (i j : Bool × K) :
      HasDerivAt (fun t => ((signedAmplifiedAnsatz (K := K) t :
        Matrix.unitaryGroup (Bool × K) ℂ) : Matrix (Bool × K) (Bool × K) ℂ) i j)
        (((-Complex.I) • (signedAxisX (K := K)) *
          ((signedAmplifiedAnsatz (K := K) 0 : Matrix.unitaryGroup (Bool × K) ℂ) :
            Matrix (Bool × K) (Bool × K) ℂ)) i j) 0 := by
    simpa [signedAmplifiedAnsatz] using hDerivative i j
  dsimp only
  rw [normalized_haar_gradient_variance hd signedAmplifiedObservable signedAxisX
    amplified_hermitian signed_axis_x_hermitian signedAmplifiedAnsatz 0
    (signedZeroBasis k) hψ hDerivative',
    signed_amp_ansatz_zero, Matrix.one_mulVec, amplified_trace_coefficient,
    zero_basis_generator_variance, mul_one, mul_div_assoc]

/-- The two coefficients in the trace-bounded signed decomposition. -/
noncomputable def signedAmplifiedWeight (r : Bool) : ℝ :=
  (1 + (if r then -1 else 1) * Fintype.card (Bool × K)) / 2

/-- The two system factors are the first-qubit Pauli Z and its negative. -/
def signedAmplifiedFactor (r : Bool) : Matrix (Bool × K) (Bool × K) ℂ :=
  if r then -signedAxisZ else signedAxisZ

omit [Nonempty K] in
/-- The normalized signed coefficients reconstruct the full observable.
Their Hermitian factors have zero trace and pair trace bounded by d. -/
theorem signed_amplified_decomposition :
    (∑ r, signedAmplifiedWeight (K := K) r) = 1 ∧
    (∑ r, (signedAmplifiedWeight (K := K) r : ℂ) • signedAmplifiedFactor r) =
      (signedAmplifiedObservable (K := K)) ∧
    (∀ r, (signedAmplifiedFactor (K := K) r).IsHermitian) ∧
    (∀ r, (signedAmplifiedFactor (K := K) r).trace = 0) ∧
    (∀ r s, ‖(signedAmplifiedFactor (K := K) r * signedAmplifiedFactor s).trace‖ ≤
      Fintype.card (Bool × K)) := by
  have hsq : (signedAxisZ (K := K)) * signedAxisZ = 1 := by
    rw [← pow_two, signed_axis_z_square]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.sum_bool, signedAmplifiedWeight, Bool.false_eq_true, ite_false,
      ite_true, one_mul, neg_one_mul]
    ring
  · rw [Fintype.sum_bool]
    simp only [signedAmplifiedFactor, signedAmplifiedWeight, Bool.false_eq_true, ite_false,
      ite_true, one_mul, neg_one_mul, smul_neg]
    rw [add_comm, ← sub_eq_add_neg, ← sub_smul]
    unfold signedAmplifiedObservable
    congr 1
    push_cast
    ring
  · intro r
    cases r <;> simp [signedAmplifiedFactor, Matrix.IsHermitian, signed_axis_z_hermitian.eq]
  · intro r
    cases r <;> simp [signedAmplifiedFactor, signed_axis_z_trace]
  · intro r s
    cases r <;> cases s <;> simp [signedAmplifiedFactor, hsq, Matrix.trace_one]

/-- The local Pauli generator of the witness has squared operator norm one. -/
theorem signed_axis_generator_norm : ‖(signedAxisX (K := K)) ^ 2‖ = 1 := by
  rw [signed_axis_x_square, norm_one]

/-- The exact variance of this family grows at least linearly in the
dimension, for any basis state on a nonempty additional system. -/
theorem signed_amplified_haar_variance_ge_dimension
    [MeasurableSpace (Matrix.unitaryGroup (Bool × K) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Bool × K) ℂ)] (k : K) :
    let g := fun v => deriv (fun θ => learningCost signedAmplifiedObservable
      (pureDensity (signedZeroBasis k)) (signedAmplifiedAnsatz θ) v) 0
    2 * Fintype.card (Bool × K) ≤
      (∫ v, (g v)^2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 := by
  dsimp only
  rw [signed_amplified_haar_variance]
  have hd : (1 : ℝ) < Fintype.card (Bool × K) := by
    norm_cast
    have hK := Fintype.card_pos (α := K)
    simp only [Fintype.card_prod, Fintype.card_bool]
    omega
  apply (le_div_iff₀ (by nlinarith)).mpr
  nlinarith

/-- For one plus m qubits, the actual Haar variance is at least twice
the dimension 2^(m+1), with the remaining qubits initially zero. -/
theorem signed_amplified_qubit_variance (m : ℕ)
    [MeasurableSpace (Matrix.unitaryGroup (Bool × (Fin m → Bool)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Bool × (Fin m → Bool)) ℂ)] :
    let g := fun v => deriv (fun θ => learningCost signedAmplifiedObservable
      (pureDensity (signedZeroBasis (fun _ : Fin m => false))) (signedAmplifiedAnsatz θ) v) 0
    (2 : ℝ) * 2^(m + 1) ≤
      (∫ v, (g v)^2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 := by
  simpa [Fintype.card_prod, Fintype.card_fun, pow_succ, mul_comm] using
    signed_amplified_haar_variance_ge_dimension (fun _ : Fin m => false)

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
