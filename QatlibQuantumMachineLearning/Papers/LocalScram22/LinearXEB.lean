module

public import QatlibQuantumMachineLearning.Concepts.UnitaryDesign.TracelessNorm
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment

/-!
# Linear XEB local cost observable and Haar / 2-design average (Theorem 2, Appendices C–D)

Formalizes the single-qubit output probability distribution `p(V, x)`, the linear
cross-entropy benchmark (XEB) local observable `O_χ(V)` of Garcia et al.
(arXiv:2205.06679v3, Eqs. 2.7, 2.10–2.11), the exact traceless norm formula
`Δ(O_χ) = 4 ∑_x p(V, x)² - 2` (Eq. C.1), the exact unitary 2-design and normalized
Haar expectation `∫ dV Δ(O_χ(V)) = 2 / (2^n + 1)` (Eq. C.2, Theorem 2), the
operator-norm bound of Appendix C, and the trace-square inequality of Appendix D.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.LocalScram22

open MeasureTheory
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
open QatlibQuantumMachineLearning.Papers.ScramblerGrad
open scoped Matrix Kronecker Matrix.Norms.L2Operator

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The local computational-basis projector `|x⟩⟨x| ⊗ I_B` on subsystem `A × B`. -/
def subsystemProjector (x : A) : Matrix (A × B) (A × B) ℂ :=
  (Matrix.single x x (1 : ℂ)) ⊗ₖ (1 : Matrix B B ℂ)

omit [Fintype A] [Fintype B] in
/-- The projector `|x⟩⟨x| ⊗ I_B` is Hermitian. -/
theorem subsystemProjector_isHermitian (x : A) :
    (subsystemProjector (B := B) x).IsHermitian := by
  change ((Matrix.single x x (1 : ℂ)) ⊗ₖ (1 : Matrix B B ℂ))ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases hi : x = i <;> by_cases hj : x = j <;> simp [hi, hj]

/-- The projector `|x⟩⟨x| ⊗ I_B` is idempotent. -/
theorem subsystemProjector_mul_self (x : A) :
    subsystemProjector (B := B) x * subsystemProjector (B := B) x =
      subsystemProjector (B := B) x := by
  unfold subsystemProjector
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp only [Matrix.single_apply]
    by_cases hi : x = i <;> by_cases hj : x = j <;> simp [hi, hj]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

omit [Fintype B] in
/-- Summing `|x⟩⟨x| ⊗ I_B` over all basis labels `x : A` gives the identity matrix. -/
theorem sum_subsystemProjector :
    ∑ x : A, subsystemProjector (B := B) x = (1 : Matrix (A × B) (A × B) ℂ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, subsystemProjector, Matrix.kroneckerMap_apply, Matrix.single_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁]
    · by_cases hb : b₁ = b₂ <;> simp [hb]
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (Finset.mem_univ a₁) h
  · simp only [ha, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : x = a₁
    · subst h1
      simp [ha]
    · simp [h1]

/-- The trace of `|x⟩⟨x| ⊗ I_B` equals `|B|`. -/
theorem trace_subsystemProjector (x : A) :
    (subsystemProjector (B := B) x).trace = (Fintype.card B : ℂ) := by
  unfold subsystemProjector
  rw [Matrix.trace_kronecker, Matrix.trace_one, Matrix.trace_single_eq_same, one_mul]

/-- The probability `p(V, x) = Tr(V |ψ⟩⟨ψ| V† (|x⟩⟨x| ⊗ I_B))` of measuring outcome `x`
on subsystem `A` (Eq. 2.7). -/
noncomputable def subsystemBornProb (V : Matrix.unitaryGroup (A × B) ℂ)
    (ψ : A × B → ℂ) (x : A) : ℝ :=
  (((V : Matrix (A × B) (A × B) ℂ) * pureDensity ψ *
      (V : Matrix (A × B) (A × B) ℂ).conjTranspose) *
    subsystemProjector x).trace.re

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
private theorem pureDensity_isHermitian (ψ : A × B → ℂ) :
    (pureDensity ψ).IsHermitian := by
  ext i j
  simp [pureDensity, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

omit [DecidableEq A] [DecidableEq B] in
private theorem trace_pureDensity (ψ : A × B → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (pureDensity ψ).trace = 1 := by
  rw [pureDensity, Matrix.trace_vecMulVec, dotProduct_comm, hψ]

omit [DecidableEq A] [DecidableEq B] in
private theorem trace_pureDensity_sq (ψ : A × B → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (pureDensity ψ * pureDensity ψ).trace = 1 := by
  rw [pureDensity, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    Matrix.vecMul_vecMulVec, hψ, one_smul, hψ]

private theorem conj_pureDensity_isHermitian (V : Matrix.unitaryGroup (A × B) ℂ)
    (ψ : A × B → ℂ) :
    ((V : Matrix (A × B) (A × B) ℂ) * pureDensity ψ *
      (V : Matrix (A × B) (A × B) ℂ).conjTranspose).IsHermitian := by
  change ((V : Matrix (A × B) (A × B) ℂ) * pureDensity ψ *
      (V : Matrix (A × B) (A × B) ℂ)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (pureDensity_isHermitian ψ).eq, Matrix.mul_assoc]

private theorem trace_hermitian_mul_eq_ofReal {I : Type*} [Fintype I]
    {X Y : Matrix I I ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X * Y).trace = ((X * Y).trace.re : ℂ) := by
  have hstar : star (X * Y).trace = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq,
      Matrix.trace_mul_comm]
  rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
  exact hstar.symm

/-- For any normalized pure state `ψ`, the subsystem probabilities `p(V, x)` sum to `1`. -/
theorem sum_subsystemBornProb_eq_one (V : Matrix.unitaryGroup (A × B) ℂ)
    (ψ : A × B → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ x : A, subsystemBornProb V ψ x = 1 := by
  unfold subsystemBornProb
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, sum_subsystemProjector,
    Matrix.mul_one, Matrix.trace_mul_cycle]
  have hU : (V : Matrix (A × B) (A × B) ℂ).conjTranspose * (V : Matrix (A × B) (A × B) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp V.property
  rw [hU, Matrix.one_mul, trace_pureDensity ψ hψ, Complex.one_re]

/-- The local single-qubit observable `O_χ(V) = ∑_{x=0}^1 (2 p(V, x) - 1) |x⟩⟨x|`
for the linear cross-entropy benchmark (Eq. 2.11). -/
noncomputable def linearXEBObservable (V : Matrix.unitaryGroup (Fin 2 × B) ℂ)
    (ψ : Fin 2 × B → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun x => ((2 * subsystemBornProb V ψ x - 1 : ℝ) : ℂ)

/-- The linear XEB cost function `χ(V) = 2 ∑_{x=0}^1 p(V, x) q(x) - 1` (Eq. 2.10). -/
noncomputable def linearXEBCost (V : Matrix.unitaryGroup (Fin 2 × B) ℂ)
    (ψ : Fin 2 × B → ℂ) (q : Fin 2 → ℝ) : ℝ :=
  2 * (∑ x : Fin 2, subsystemBornProb V ψ x * q x) - 1

/-- Writing the linear XEB cost as the expectation value of the local observable
`O_χ ⊗ I_B` (Eqs. 2.10–2.11). -/
theorem linearXEBCost_eq_local_expectation (V : Matrix.unitaryGroup (Fin 2 × B) ℂ)
    (ψ : Fin 2 × B → ℂ) (ρ : Matrix (Fin 2 × B) (Fin 2 × B) ℂ)
    (hρ : ρ.IsHermitian) (hTr : ρ.trace = 1) :
    linearXEBCost V ψ (fun x => (ρ * subsystemProjector x).trace.re) =
      (ρ * (linearXEBObservable V ψ ⊗ₖ (1 : Matrix B B ℂ))).trace.re := by
  have hdiag :
      linearXEBObservable V ψ ⊗ₖ (1 : Matrix B B ℂ) =
        ∑ x : Fin 2, ((2 * subsystemBornProb V ψ x - 1 : ℝ) : ℂ) •
          subsystemProjector (B := B) x := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [linearXEBObservable, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, subsystemProjector,
      Matrix.single_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro x _ hx
        simp [hx]
      · intro h
        exact absurd (Finset.mem_univ a₁) h
    · simp only [ha, ↓reduceIte, zero_mul]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : x = a₁
      · subst h1
        simp [ha]
      · simp [h1]
  rw [hdiag, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hsumq : ∑ x : Fin 2, (ρ * subsystemProjector (B := B) x).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, sum_subsystemProjector,
      Matrix.mul_one, hTr, Complex.one_re]
  unfold linearXEBCost
  have hterm (x : Fin 2) :
      (ρ * (((2 * subsystemBornProb V ψ x - 1 : ℝ) : ℂ) •
          subsystemProjector (B := B) x)).trace.re =
        (2 * subsystemBornProb V ψ x - 1) * (ρ * subsystemProjector (B := B) x).trace.re := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have htr := trace_hermitian_mul_eq_ofReal hρ (subsystemProjector_isHermitian (B := B) x)
    conv_lhs => rw [htr]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hterm]
  have hexp :
      ∑ x : Fin 2, (2 * subsystemBornProb V ψ x - 1) *
          (ρ * subsystemProjector (B := B) x).trace.re =
        2 * (∑ x : Fin 2, subsystemBornProb V ψ x *
          (ρ * subsystemProjector (B := B) x).trace.re) -
        ∑ x : Fin 2, (ρ * subsystemProjector (B := B) x).trace.re := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hexp, hsumq]

/-- The linear XEB observable `O_χ(V)` is Hermitian. -/
theorem linearXEBObservable_isHermitian (V : Matrix.unitaryGroup (Fin 2 × B) ℂ)
    (ψ : Fin 2 × B → ℂ) :
    (linearXEBObservable V ψ).IsHermitian := by
  change (Matrix.diagonal fun x => ((2 * subsystemBornProb V ψ x - 1 : ℝ) : ℂ))ᴴ = _
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp

/-- The linear XEB observable `O_χ(V)` is traceless for every normalized pure input `ψ`. -/
theorem linearXEBObservable_trace_eq_zero (V : Matrix.unitaryGroup (Fin 2 × B) ℂ)
    (ψ : Fin 2 × B → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (linearXEBObservable V ψ).trace = 0 := by
  unfold linearXEBObservable
  rw [Matrix.trace_diagonal]
  have hsum : ∑ x : Fin 2, (2 * subsystemBornProb V ψ x - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_subsystemBornProb_eq_one V ψ hψ]
    simp
  calc
    ∑ x : Fin 2, ((2 * subsystemBornProb V ψ x - 1 : ℝ) : ℂ)
        = ((∑ x : Fin 2, (2 * subsystemBornProb V ψ x - 1) : ℝ) : ℂ) := by
          push_cast; rfl
    _ = 0 := by rw [hsum, Complex.ofReal_zero]

/-- Equation (C.1): `Δ(O_χ(V)) = 4 ∑_x p(V, x)² - 2` for every normalized pure input `ψ`. -/
theorem tracelessHSNormSq_linearXEBObservable (V : Matrix.unitaryGroup (Fin 2 × B) ℂ)
    (ψ : Fin 2 × B → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    tracelessHSNormSq (linearXEBObservable V ψ) =
      4 * (∑ x : Fin 2, subsystemBornProb V ψ x ^ 2) - 2 := by
  unfold linearXEBObservable
  rw [tracelessHSNormSq_diagonal]
  have hsum0 : ∑ x : Fin 2, (2 * subsystemBornProb V ψ x - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_subsystemBornProb_eq_one V ψ hψ]
    simp
  rw [hsum0, zero_pow (by norm_num), zero_div, sub_zero]
  have hsq :
      ∑ x : Fin 2, (2 * subsystemBornProb V ψ x - 1) ^ 2 =
        4 * (∑ x : Fin 2, subsystemBornProb V ψ x ^ 2) -
          4 * (∑ x : Fin 2, subsystemBornProb V ψ x) + 2 := by
    have h1 : ∀ x : Fin 2,
        (2 * subsystemBornProb V ψ x - 1) ^ 2 =
          4 * subsystemBornProb V ψ x ^ 2 - 4 * subsystemBornProb V ψ x + 1 := fun x => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [hsq, sum_subsystemBornProb_eq_one V ψ hψ]
  ring

/-- The traceless Pauli-Z-like observable `2(|x⟩⟨x| ⊗ I_B) - I` whose expectation in
`V |ψ⟩⟨ψ| V†` equals `2 p(V, x) - 1`. -/
private def shiftedProjector (x : Fin 2) : Matrix (Fin 2 × B) (Fin 2 × B) ℂ :=
  (2 : ℂ) • subsystemProjector (B := B) x - (1 : Matrix (Fin 2 × B) (Fin 2 × B) ℂ)

omit [Fintype B] in
private theorem shiftedProjector_isHermitian (x : Fin 2) :
    (shiftedProjector (B := B) x).IsHermitian := by
  change ((2 : ℂ) • subsystemProjector (B := B) x - 1)ᴴ = _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    (subsystemProjector_isHermitian x).eq]
  simp [shiftedProjector]

private theorem shiftedProjector_trace (x : Fin 2) :
    (shiftedProjector (B := B) x).trace = 0 := by
  unfold shiftedProjector
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, trace_subsystemProjector,
    smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

private theorem shiftedProjector_mul_self (x : Fin 2) :
    shiftedProjector (B := B) x * shiftedProjector (B := B) x = 1 := by
  unfold shiftedProjector
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, smul_smul,
    subsystemProjector_mul_self]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem shiftedProjector_expect_eq (V : Matrix.unitaryGroup (Fin 2 × B) ℂ)
    (ψ : Fin 2 × B → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (x : Fin 2) :
    ((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
        (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose *
        shiftedProjector x).trace =
      ((2 * subsystemBornProb V ψ x - 1 : ℝ) : ℂ) := by
  have hreal := trace_hermitian_mul_eq_ofReal
    (conj_pureDensity_isHermitian V ψ) (shiftedProjector_isHermitian (B := B) x)
  rw [hreal]
  congr 1
  unfold shiftedProjector subsystemBornProb
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re]
  have h2 : ((2 : ℂ) * (((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
      (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose) *
      subsystemProjector x).trace).re =
      2 * (((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
      (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose) *
      subsystemProjector x).trace.re := by
    simp [Complex.mul_re]
  have htr : (((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
      (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose)).trace = 1 := by
    rw [Matrix.trace_mul_cycle]
    have hU : (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose *
        (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp V.property
    rw [hU, Matrix.one_mul, trace_pureDensity ψ hψ]
  rw [h2, htr, Complex.one_re]

/-- Equation (C.2) for any unitary 2-design probability measure `μ` on `U(2 |B|)`:
the average traceless norm squared of the linear XEB observable is exactly
`2 / (2 |B| + 1)`. -/
theorem design_avg_tracelessHSNormSq_linearXEB [Nonempty B]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × B) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin 2 × B) ℂ))
    (hMoment : MatchesSecondMomentMeasure μ)
    (ψ : Fin 2 × B → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∫ V, tracelessHSNormSq (linearXEBObservable V ψ) ∂μ) =
      2 / (2 * (Fintype.card B : ℝ) + 1) := by
  have hcard : Fintype.card (Fin 2 × B) = 2 * Fintype.card B := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hposB : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm_eq (V : Matrix.unitaryGroup (Fin 2 × B) ℂ) :
      tracelessHSNormSq (linearXEBObservable V ψ) =
        ∑ x : Fin 2, (2 * subsystemBornProb V ψ x - 1) ^ 2 := by
    unfold linearXEBObservable
    rw [tracelessHSNormSq_diagonal]
    have hsum0 : ∑ x : Fin 2, (2 * subsystemBornProb V ψ x - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_subsystemBornProb_eq_one V ψ hψ]
      simp
    rw [hsum0, zero_pow (by norm_num), zero_div, sub_zero]
  have hsingle (x : Fin 2) :
      Integrable (fun V : Matrix.unitaryGroup (Fin 2 × B) ℂ =>
        (2 * subsystemBornProb V ψ x - 1) ^ 2) μ ∧
      (∫ V : Matrix.unitaryGroup (Fin 2 × B) ℂ,
        (2 * subsystemBornProb V ψ x - 1) ^ 2 ∂μ) =
        1 / (2 * (Fintype.card B : ℝ) + 1) := by
    have hCross := integral_traceless_cross_moment hMoment
      (pureDensity ψ) (pureDensity ψ) (shiftedProjector x) (shiftedProjector x)
      (shiftedProjector_trace x)
    have hIntC : Integrable (fun V : Matrix.unitaryGroup (Fin 2 × B) ℂ =>
        ((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
          (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose * shiftedProjector x).trace *
        ((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
          (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose * shiftedProjector x).trace) μ := by
      have hTwo (V : Matrix.unitaryGroup (Fin 2 × B) ℂ) :
          ((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
              (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose * shiftedProjector x).trace *
          ((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
              (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose * shiftedProjector x).trace =
          ∑ i : (Fin 2 × B) × (Fin 2 × B), ∑ j : (Fin 2 × B) × (Fin 2 × B),
            ∑ a : (Fin 2 × B) × (Fin 2 × B), ∑ b : (Fin 2 × B) × (Fin 2 × B),
              ((pureDensity ψ ⊗ₖ pureDensity ψ) a b *
                (shiftedProjector x ⊗ₖ shiftedProjector x) j i) *
              (((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) ⊗ₖ
                (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ)) i a *
              star (((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) ⊗ₖ
                (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ)) j b)) := by
        set U : Matrix (Fin 2 × B) (Fin 2 × B) ℂ := (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ)
        set W : Matrix ((Fin 2 × B) × (Fin 2 × B)) ((Fin 2 × B) × (Fin 2 × B)) ℂ := U ⊗ₖ U
        set K : Matrix ((Fin 2 × B) × (Fin 2 × B)) ((Fin 2 × B) × (Fin 2 × B)) ℂ :=
          pureDensity ψ ⊗ₖ pureDensity ψ
        set D : Matrix ((Fin 2 × B) × (Fin 2 × B)) ((Fin 2 × B) × (Fin 2 × B)) ℂ :=
          shiftedProjector (B := B) x ⊗ₖ shiftedProjector (B := B) x
        have hfact :
            (U * pureDensity ψ * Uᴴ * shiftedProjector x).trace *
            (U * pureDensity ψ * Uᴴ * shiftedProjector x).trace =
            (W * K * Wᴴ * D).trace := by
          rw [← Matrix.trace_kronecker]
          congr 1
          dsimp only [W, K, D]
          rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
            Matrix.mul_kronecker_mul]
        rw [hfact]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      simp_rw [hTwo]
      exact integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ =>
          integrable_finsetSum _ fun a _ =>
            integrable_finsetSum _ fun b _ => (hMoment.2 i j a b).1.const_mul _
    have hFunEq :
        (fun V : Matrix.unitaryGroup (Fin 2 × B) ℂ =>
          ((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
            (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose * shiftedProjector x).trace *
          ((V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ) * pureDensity ψ *
            (V : Matrix (Fin 2 × B) (Fin 2 × B) ℂ).conjTranspose * shiftedProjector x).trace) =
        fun V => (((2 * subsystemBornProb V ψ x - 1) ^ 2 : ℝ) : ℂ) := by
      funext V
      rw [shiftedProjector_expect_eq V ψ hψ x]
      push_cast
      ring
    rw [hFunEq] at hIntC hCross
    have hIntR : Integrable (fun V : Matrix.unitaryGroup (Fin 2 × B) ℂ =>
        (2 * subsystemBornProb V ψ x - 1) ^ 2) μ := by
      have h := Complex.reCLM.integrable_comp hIntC
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h
    refine ⟨hIntR, ?_⟩
    have hRe := congrArg Complex.re hCross
    have hLHS :
        (∫ V : Matrix.unitaryGroup (Fin 2 × B) ℂ,
          (((2 * subsystemBornProb V ψ x - 1) ^ 2 : ℝ) : ℂ) ∂μ).re =
        ∫ V : Matrix.unitaryGroup (Fin 2 × B) ℂ,
          (2 * subsystemBornProb V ψ x - 1) ^ 2 ∂μ := by
      change Complex.reCLM (∫ V, (((2 * subsystemBornProb V ψ x - 1) ^ 2 : ℝ) : ℂ) ∂μ) = _
      rw [← Complex.reCLM.integral_comp_comm hIntC]
      rfl
    rw [hLHS] at hRe
    rw [hRe, trace_pureDensity_sq ψ hψ, trace_pureDensity ψ hψ, shiftedProjector_mul_self,
      Matrix.trace_one, hcard]
    set d : ℝ := 2 * (Fintype.card B : ℝ)
    have hd_pos : 0 < d := by positivity
    have hd1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hd_sub : (d : ℂ) - 1 ≠ 0 := by
      have hge : (2 : ℝ) ≤ d := by
        dsimp only [d]
        have : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
        linarith
      have hne : d - 1 ≠ 0 := by linarith
      exact_mod_cast hne
    have hd_add : (d : ℂ) + 1 ≠ 0 := by
      have hne : d + 1 ≠ 0 := by linarith
      exact_mod_cast hne
    have hd_sq : (d : ℂ) ^ 2 - 1 ≠ 0 := by
      have hfac : (d : ℂ) ^ 2 - 1 = ((d : ℂ) - 1) * ((d : ℂ) + 1) := by ring
      rw [hfac]
      exact mul_ne_zero hd_sub hd_add
    have hcalc :
        ((1 - 1 * 1 / ((2 * Fintype.card B : ℕ) : ℂ)) /
          (((2 * Fintype.card B : ℕ) : ℂ) ^ 2 - 1)) * ((2 * Fintype.card B : ℕ) : ℂ) =
        (((1 / (d + 1) : ℝ) : ℂ)) := by
      have hcast : ((2 * Fintype.card B : ℕ) : ℂ) = (d : ℂ) := by
        dsimp only [d]
        push_cast
        rfl
      rw [hcast]
      push_cast
      field_simp [hd1, hd_sq, hd_add]
      ring
    rw [hcalc, Complex.ofReal_re]
  simp_rw [hterm_eq]
  rw [integral_finsetSum _ fun x _ => (hsingle x).1]
  simp_rw [(hsingle _).2]
  rw [Fin.sum_univ_two]
  ring

/-- Equation (C.2) under normalized Haar measure on `U(2 |B|)`. -/
theorem haar_avg_tracelessHSNormSq_linearXEB [Nonempty B]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × B) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2 × B) ℂ)]
    (ψ : Fin 2 × B → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∫ V, tracelessHSNormSq (linearXEBObservable V ψ) ∂normalizedUnitaryHaar) =
      2 / (2 * (Fintype.card B : ℝ) + 1) := by
  have hDim : 1 < Fintype.card (Fin 2 × B) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hpos : 1 ≤ Fintype.card B := Fintype.card_pos
    omega
  exact design_avg_tracelessHSNormSq_linearXEB normalizedUnitaryHaar
    (normalized_haar_matches_second_moment hDim) ψ hψ

/-- Theorem 2 (Eq. C.2) on `n ≥ 1` qubits: for `V` drawn from the normalized Haar
measure on `U(2^n)`, `∫ dV Δ(O_χ(V)) = 2 / (2^n + 1)`. -/
theorem haar_avg_tracelessHSNormSq_linearXEB_qubits (n : ℕ) (hn : 1 ≤ n)
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    (ψ : Fin 2 × (Fin (n - 1) → Fin 2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∫ V, tracelessHSNormSq (linearXEBObservable V ψ) ∂normalizedUnitaryHaar) =
      2 / ((2 : ℝ) ^ n + 1) := by
  rw [haar_avg_tracelessHSNormSq_linearXEB ψ hψ]
  have hcard : Fintype.card (Fin (n - 1) → Fin 2) = 2 ^ (n - 1) := by
    simp
  rw [hcard]
  push_cast
  have hpow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ, mul_comm]
  rw [hpow]

/-- Appendix C operator-norm bound: pointwise `‖O_χ(V)‖² ≤ Δ(O_χ(V))` since `Tr(O_χ) = 0`. -/
theorem opNorm_sq_linearXEBObservable_le (V : Matrix.unitaryGroup (Fin 2 × B) ℂ)
    (ψ : Fin 2 × B → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ‖linearXEBObservable V ψ‖ ^ 2 ≤ tracelessHSNormSq (linearXEBObservable V ψ) := by
  have htr : (linearXEBObservable V ψ).trace = 0 := linearXEBObservable_trace_eq_zero V ψ hψ
  have hpart : tracelessPart (linearXEBObservable V ψ) = linearXEBObservable V ψ := by
    unfold tracelessPart
    rw [htr, zero_div, zero_smul, sub_zero]
  unfold tracelessHSNormSq
  rw [hpart]
  exact l2_opNorm_sq_le_hsNormSq _

/-- Appendix D inequality for any `2 × 2` Hermitian observable `O_E`:
`(Tr O_E)² ≤ 2 Tr(O_E²)`. -/
theorem trace_sq_le_two_trace_mul_self_fin2 {O : Matrix (Fin 2) (Fin 2) ℂ}
    (hO : O.IsHermitian) :
    (O.trace.re) ^ 2 ≤ 2 * (O * O).trace.re := by
  have h := tracelessHSNormSq_nonneg O
  rw [tracelessHSNormSq_eq_trace_sub hO, Fintype.card_fin] at h
  norm_num at h
  linarith

end QatlibQuantumMachineLearning.Papers.LocalScram22
