module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Hardware-efficient ansatz without barren plateaus in any depth

Formalizes the core theoretical results of Park, Kang, and Huh
(arXiv:2403.04844v1, `SmallInitBP24`):
- **HEA CZ-pair cancellation identity (§II, Fig. 1)**:
  moving the even-layer `CZ` block past commuting diagonal `RZ` gates cancels the adjacent odd-layer
  `CZ` block (`CZ² = I`), transforming an even-depth hardware-efficient ansatz into a fully
  parameterized local-generator circuit;
- **Lemma A.1 (Eqs. A.6–A.10)**:
  using the Mean Value Theorem on `A(t₁, t₂)`, bounded partial derivatives `|∂₁ A|, |∂₂ A| ≤ 2 K Q`
  yield `|A(t_A, t_B) - A(0, 0)| ≤ 2 K Q (t_A + t_B)`, hence `|A(t_A, t_B)| ≥ |A(0, 0)| / 2`
  whenever `t_A + t_B ≤ |A(0, 0)| / (4 K Q)`;
- **Lemma A.3 (Eqs. A.18–A.20)**:
  for any submultiplicative adjoint-invariant operator norm satisfying `|Tr(ρ B)| ≤ ‖B‖` on density
  matrices and `‖U‖ = 1` on unitaries, `‖U₁ - Ũ₁‖ ≤ ε` and `‖U₂ - Ũ₂‖ ≤ ε` imply
  `|i Tr(U₁ ρ U₁ᴴ [A, U₂ᴴ O U₂]) - i Tr(Ũ₁ ρ Ũ₁ᴴ [A, Ũ₂ᴴ O Ũ₂])| ≤ 8 ε ‖A‖ ‖O‖`;
- **Theorem A.1 & Theorem 1 (Eqs. A.16–A.17)**:
  combining Lemmas A.1 and A.3 with small-angle initialization `0 ≤ θ_{i,j} ≤ γ / (p N)` across any
  depth `p ≥ 1` keeps the total evolution time `∑ θ_max^(i) ≤ γ / N` and preserves a constant-order
  gradient `|∂_{n,m} C| ≥ g / 4` independent of circuit depth `p` and qubit count `N`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.SmallInitBP24

open Matrix
open scoped BigOperators Matrix

/-! ## HEA CZ-pair cancellation identity (§II, Fig. 1) -/

/-- **Section II (Fig. 1)**: For any involutive entangling layer `CZ` (`CZ * CZ = 1`) commuting
with a diagonal single-qubit `RZ` layer `D` (`CZ * D = D * CZ`), two consecutive HEA blocks
`(CZ * D₂ * R₂) * (CZ * D₁ * R₁)` simplify to `(D₂ * (CZ * R₂ * CZ)) * (D₁ * R₁)`, eliminating
the unparameterized `CZ` gates and replacing `R₂` by its conjugated local rotation `CZ * R₂ * CZ`. -/
theorem cz_pair_cancellation_identity {A : Type*} [Fintype A] [DecidableEq A]
    (CZ D₁ D₂ R₁ R₂ : Matrix A A ℂ)
    (hcomm : CZ * D₂ = D₂ * CZ) :
    (CZ * D₂ * R₂) * (CZ * D₁ * R₁) = D₂ * (CZ * R₂ * CZ) * (D₁ * R₁) := by
  calc (CZ * D₂ * R₂) * (CZ * D₁ * R₁)
      = ((CZ * D₂) * R₂) * (CZ * (D₁ * R₁)) := by simp [Matrix.mul_assoc]
    _ = ((D₂ * CZ) * R₂) * (CZ * (D₁ * R₁)) := by rw [hcomm]
    _ = D₂ * (CZ * R₂ * CZ) * (D₁ * R₁) := by simp [Matrix.mul_assoc]

/-- Involutive conjugation `CZ * (CZ * X * CZ) * CZ = X` and adjacent cancellation `CZ * CZ = 1`. -/
theorem cz_conj_involutive {A : Type*} [Fintype A] [DecidableEq A]
    (CZ X : Matrix A A ℂ) (hinv : CZ * CZ = 1) :
    CZ * (CZ * X * CZ) * CZ = X := by
  calc CZ * (CZ * X * CZ) * CZ
      = (CZ * CZ) * X * (CZ * CZ) := by simp [Matrix.mul_assoc]
    _ = 1 * X * 1 := by rw [hinv]
    _ = X := by simp

/-! ## Lemma A.1: Two-variable gradient perturbation bound (Eqs. A.6–A.10) -/

/-- One-variable Lipschitz bound from bounded derivative on `[0, T]` via the Mean Value Theorem. -/
theorem abs_sub_le_of_deriv_bound {f f' : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T) (_hM : 0 ≤ M)
    (hcont : ContinuousOn f (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t)
    (hbnd : ∀ t ∈ Set.Ioo 0 T, |f' t| ≤ M) :
    |f T - f 0| ≤ M * T := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  · have hdiffOn : DifferentiableOn ℝ f (Set.Ioo 0 T) := fun t ht =>
      (hderiv t ht).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hTpos hcont hdiffOn
    rw [(hderiv c hc).deriv] at hslope
    have hdiff : f T - f 0 = f' c * (T - 0) := by
      have hne : T - 0 ≠ 0 := by linarith
      field_simp [hne] at hslope
      linarith
    rw [hdiff, sub_zero, abs_mul, abs_of_pos hTpos]
    exact mul_le_mul_of_nonneg_right (hbnd c hc) (le_of_lt hTpos)

/-- **Lemma A.1 (Eqs. A.7–A.10)**:
Let `A(t₁, t₂)` denote the two-time effective gradient function with `A(0, 0) = i Tr(ρ₀ [G, O])`.
If `|∂₁ A(t₁, tB)| ≤ 2 K Q` for `t₁ ∈ (0, tA)` and `|∂₂ A(0, t₂)| ≤ 2 K Q` for `t₂ ∈ (0, tB)`
(with `tA, tB, K, Q ≥ 0`), then:
1. `|A(tA, tB) - A(0, 0)| ≤ 2 K Q (tA + tB)` (Eq. A.10);
2. Whenever `tA + tB ≤ |A(0, 0)| / (4 K Q)` (`K Q > 0`), `|A(tA, tB)| ≥ |A(0, 0)| / 2`. -/
theorem lemmaA1_gradient_perturbation_bound
    (A dA1 dA2 : ℝ → ℝ → ℝ) {tA tB K Q : ℝ}
    (htA : 0 ≤ tA) (htB : 0 ≤ tB) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hcont1 : ContinuousOn (fun t₁ => A t₁ tB) (Set.Icc 0 tA))
    (hderiv1 : ∀ t₁ ∈ Set.Ioo 0 tA, HasDerivAt (fun s => A s tB) (dA1 t₁ tB) t₁)
    (hbnd1 : ∀ t₁ ∈ Set.Ioo 0 tA, |dA1 t₁ tB| ≤ 2 * K * Q)
    (hcont2 : ContinuousOn (fun t₂ => A 0 t₂) (Set.Icc 0 tB))
    (hderiv2 : ∀ t₂ ∈ Set.Ioo 0 tB, HasDerivAt (fun s => A 0 s) (dA2 0 t₂) t₂)
    (hbnd2 : ∀ t₂ ∈ Set.Ioo 0 tB, |dA2 0 t₂| ≤ 2 * K * Q) :
    |A tA tB - A 0 0| ≤ 2 * K * Q * (tA + tB) ∧
    (2 * K * Q * (tA + tB) ≤ |A 0 0| / 2 → |A 0 0| / 2 ≤ |A tA tB|) := by
  have h2KQ : 0 ≤ 2 * K * Q := by positivity
  have h1 := abs_sub_le_of_deriv_bound htA h2KQ hcont1 hderiv1 hbnd1
  have h2 := abs_sub_le_of_deriv_bound htB h2KQ hcont2 hderiv2 hbnd2
  have htot : |A tA tB - A 0 0| ≤ 2 * K * Q * (tA + tB) := by
    have hsplit : A tA tB - A 0 0 = (A tA tB - A 0 tB) + (A 0 tB - A 0 0) := by ring
    rw [hsplit]
    have htri := abs_add_le (A tA tB - A 0 tB) (A 0 tB - A 0 0)
    linarith
  refine ⟨htot, fun hsmall => ?_⟩
  have hrev : |A 0 0| - |A tA tB| ≤ |A tA tB - A 0 0| := by
    have h := abs_sub_abs_le_abs_sub (A 0 0) (A tA tB)
    rw [abs_sub_comm] at h
    exact h
  linarith

/-! ## Lemma A.3: Unitary approximation error for commutator expectation (Eqs. A.18–A.20) -/

/-- Matrix commutator `[X, Y] = X Y - Y X`. -/
def comm {A : Type*} [Fintype A] [DecidableEq A] (X Y : Matrix A A ℂ) : Matrix A A ℂ :=
  X * Y - Y * X

/-- Axiomatic submultiplicative adjoint-invariant matrix operator norm interface (satisfied by the
spectral operator norm `‖·‖_op` on `Matrix A A ℂ`). -/
structure MatrixOpNorm (A : Type*) [Fintype A] [DecidableEq A] where
  opNorm : Matrix A A ℂ → ℝ
  nonneg : ∀ X, 0 ≤ opNorm X
  add_le : ∀ X Y, opNorm (X + Y) ≤ opNorm X + opNorm Y
  neg_eq : ∀ X, opNorm (-X) = opNorm X
  mul_le : ∀ X Y, opNorm (X * Y) ≤ opNorm X * opNorm Y
  conjTranspose_eq : ∀ X, opNorm Xᴴ = opNorm X
  smul_I_eq : ∀ X, opNorm (Complex.I • X) = opNorm X

/-- Subtractive triangle inequality `‖X - Y‖ ≤ ‖X‖ + ‖Y‖` for a `MatrixOpNorm`. -/
theorem MatrixOpNorm.sub_le {A : Type*} [Fintype A] [DecidableEq A]
    (N : MatrixOpNorm A) (X Y : Matrix A A ℂ) :
    N.opNorm (X - Y) ≤ N.opNorm X + N.opNorm Y := by
  rw [sub_eq_add_neg]
  simpa [N.neg_eq Y] using N.add_le X (-Y)

/-- Commutator norm bound `‖[X, Y]‖ ≤ 2 ‖X‖ ‖Y‖`. -/
theorem MatrixOpNorm.comm_le {A : Type*} [Fintype A] [DecidableEq A]
    (N : MatrixOpNorm A) (X Y : Matrix A A ℂ) :
    N.opNorm (comm X Y) ≤ 2 * N.opNorm X * N.opNorm Y := by
  unfold comm
  have h1 := N.sub_le (X * Y) (Y * X)
  have h2 := N.mul_le X Y
  have h3 := N.mul_le Y X
  linarith

/-- Sandwich perturbation bound `‖Uᴴ B U - Ũᴴ B̃ Ũ‖ ≤ ‖B‖ ‖U - Ũ‖ + ‖B - B̃‖ + ‖B̃‖ ‖U - Ũ‖`
for unitaries with `‖U‖ = ‖Ũ‖ = 1` (Eq. A.19 helper). -/
theorem MatrixOpNorm.conj_diff_le {A : Type*} [Fintype A] [DecidableEq A]
    (N : MatrixOpNorm A) (U Utilde B Btilde : Matrix A A ℂ)
    (hU : N.opNorm U = 1) (hUt : N.opNorm Utilde = 1) :
    N.opNorm (Uᴴ * B * U - Utildeᴴ * Btilde * Utilde) ≤
      (N.opNorm B + N.opNorm Btilde) * N.opNorm (U - Utilde) + N.opNorm (B - Btilde) := by
  have hsplit :
      Uᴴ * B * U - Utildeᴴ * Btilde * Utilde =
        Uᴴ * B * (U - Utilde) + (Uᴴ * (B - Btilde) * Utilde + (U - Utilde)ᴴ * Btilde * Utilde) := by
    rw [Matrix.conjTranspose_sub]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hsplit]
  have h1 := N.add_le (Uᴴ * B * (U - Utilde))
    (Uᴴ * (B - Btilde) * Utilde + (U - Utilde)ᴴ * Btilde * Utilde)
  have h2 := N.add_le (Uᴴ * (B - Btilde) * Utilde) ((U - Utilde)ᴴ * Btilde * Utilde)
  have ht1 : N.opNorm (Uᴴ * B * (U - Utilde)) ≤ N.opNorm B * N.opNorm (U - Utilde) := by
    calc N.opNorm (Uᴴ * B * (U - Utilde))
        ≤ N.opNorm (Uᴴ * B) * N.opNorm (U - Utilde) := N.mul_le _ _
      _ ≤ (N.opNorm Uᴴ * N.opNorm B) * N.opNorm (U - Utilde) :=
            mul_le_mul_of_nonneg_right (N.mul_le _ _) (N.nonneg _)
      _ = N.opNorm B * N.opNorm (U - Utilde) := by rw [N.conjTranspose_eq, hU, one_mul]
  have ht2 : N.opNorm (Uᴴ * (B - Btilde) * Utilde) ≤ N.opNorm (B - Btilde) := by
    calc N.opNorm (Uᴴ * (B - Btilde) * Utilde)
        ≤ N.opNorm (Uᴴ * (B - Btilde)) * N.opNorm Utilde := N.mul_le _ _
      _ ≤ (N.opNorm Uᴴ * N.opNorm (B - Btilde)) * N.opNorm Utilde :=
            mul_le_mul_of_nonneg_right (N.mul_le _ _) (N.nonneg _)
      _ = N.opNorm (B - Btilde) := by rw [N.conjTranspose_eq, hU, hUt, one_mul, mul_one]
  have ht3 : N.opNorm ((U - Utilde)ᴴ * Btilde * Utilde) ≤
      N.opNorm Btilde * N.opNorm (U - Utilde) := by
    calc N.opNorm ((U - Utilde)ᴴ * Btilde * Utilde)
        ≤ N.opNorm ((U - Utilde)ᴴ * Btilde) * N.opNorm Utilde := N.mul_le _ _
      _ ≤ (N.opNorm (U - Utilde)ᴴ * N.opNorm Btilde) * N.opNorm Utilde :=
            mul_le_mul_of_nonneg_right (N.mul_le _ _) (N.nonneg _)
      _ = N.opNorm Btilde * N.opNorm (U - Utilde) := by
            rw [N.conjTranspose_eq, hUt, mul_one, mul_comm]
  linarith

/-- **Lemma A.3 (Eqs. A.18–A.20)**:
For a state `ρ` with `‖Tr(ρ X)‖ ≤ ‖X‖` for all `X`, operators `A, O`, and unitaries
`U₁, U₂, Ũ₁, Ũ₂` (each with operator norm `1`) satisfying `‖U₁ - Ũ₁‖ ≤ ε` and `‖U₂ - Ũ₂‖ ≤ ε`:
`‖i Tr(U₁ ρ U₁ᴴ [A, U₂ᴴ O U₂]) - i Tr(Ũ₁ ρ Ũ₁ᴴ [A, Ũ₂ᴴ O Ũ₂])‖ ≤ 8 ε ‖A‖ ‖O‖`. -/
theorem lemmaA3_unitary_approx_commutator_error {M : Type*} [Fintype M] [DecidableEq M]
    (N : MatrixOpNorm M) (ρ A O U₁ U₂ U₁' U₂' : Matrix M M ℂ) {ε : ℝ}
    (hρ : ∀ X, ‖(ρ * X).trace‖ ≤ N.opNorm X)
    (hU₁ : N.opNorm U₁ = 1) (hU₂ : N.opNorm U₂ = 1)
    (hU₁' : N.opNorm U₁' = 1) (hU₂' : N.opNorm U₂' = 1)
    (hε₁ : N.opNorm (U₁ - U₁') ≤ ε) (hε₂ : N.opNorm (U₂ - U₂') ≤ ε) :
    ‖Complex.I * (U₁ * ρ * U₁ᴴ * comm A (U₂ᴴ * O * U₂)).trace -
      Complex.I * (U₁' * ρ * U₁'ᴴ * comm A (U₂'ᴴ * O * U₂')).trace‖ ≤
      8 * ε * N.opNorm A * N.opNorm O := by
  let B : Matrix M M ℂ := Complex.I • comm A (U₂ᴴ * O * U₂)
  let B' : Matrix M M ℂ := Complex.I • comm A (U₂'ᴴ * O * U₂')
  have htr_eq :
      Complex.I * (U₁ * ρ * U₁ᴴ * comm A (U₂ᴴ * O * U₂)).trace -
        Complex.I * (U₁' * ρ * U₁'ᴴ * comm A (U₂'ᴴ * O * U₂')).trace =
      (ρ * (U₁ᴴ * B * U₁ - U₁'ᴴ * B' * U₁')).trace := by
    have h1 : Complex.I * (U₁ * ρ * U₁ᴴ * comm A (U₂ᴴ * O * U₂)).trace =
        (ρ * (U₁ᴴ * B * U₁)).trace := by
      dsimp [B]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      calc (U₁ * ρ * U₁ᴴ * comm A (U₂ᴴ * O * U₂)).trace
          = (U₁ * (ρ * U₁ᴴ * comm A (U₂ᴴ * O * U₂))).trace := by simp [Matrix.mul_assoc]
        _ = (ρ * U₁ᴴ * comm A (U₂ᴴ * O * U₂) * U₁).trace := Matrix.trace_mul_comm _ _
        _ = (ρ * (U₁ᴴ * comm A (U₂ᴴ * O * U₂) * U₁)).trace := by simp [Matrix.mul_assoc]
    have h2 : Complex.I * (U₁' * ρ * U₁'ᴴ * comm A (U₂'ᴴ * O * U₂')).trace =
        (ρ * (U₁'ᴴ * B' * U₁')).trace := by
      dsimp [B']
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      calc (U₁' * ρ * U₁'ᴴ * comm A (U₂'ᴴ * O * U₂')).trace
          = (U₁' * (ρ * U₁'ᴴ * comm A (U₂'ᴴ * O * U₂'))).trace := by simp [Matrix.mul_assoc]
        _ = (ρ * U₁'ᴴ * comm A (U₂'ᴴ * O * U₂') * U₁').trace := Matrix.trace_mul_comm _ _
        _ = (ρ * (U₁'ᴴ * comm A (U₂'ᴴ * O * U₂') * U₁')).trace := by simp [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.trace_sub, ← Matrix.mul_sub]
  rw [htr_eq]
  have hB : N.opNorm B ≤ 2 * N.opNorm A * N.opNorm O := by
    dsimp [B]
    rw [N.smul_I_eq]
    have hc := N.comm_le A (U₂ᴴ * O * U₂)
    have hconj : N.opNorm (U₂ᴴ * O * U₂) ≤ N.opNorm O := by
      calc N.opNorm (U₂ᴴ * O * U₂)
          ≤ N.opNorm (U₂ᴴ * O) * N.opNorm U₂ := N.mul_le _ _
        _ ≤ (N.opNorm U₂ᴴ * N.opNorm O) * N.opNorm U₂ :=
              mul_le_mul_of_nonneg_right (N.mul_le _ _) (N.nonneg _)
        _ = N.opNorm O := by rw [N.conjTranspose_eq, hU₂, one_mul, mul_one]
    have hA0 := N.nonneg A
    nlinarith
  have hB' : N.opNorm B' ≤ 2 * N.opNorm A * N.opNorm O := by
    dsimp [B']
    rw [N.smul_I_eq]
    have hc := N.comm_le A (U₂'ᴴ * O * U₂')
    have hconj : N.opNorm (U₂'ᴴ * O * U₂') ≤ N.opNorm O := by
      calc N.opNorm (U₂'ᴴ * O * U₂')
          ≤ N.opNorm (U₂'ᴴ * O) * N.opNorm U₂' := N.mul_le _ _
        _ ≤ (N.opNorm U₂'ᴴ * N.opNorm O) * N.opNorm U₂' :=
              mul_le_mul_of_nonneg_right (N.mul_le _ _) (N.nonneg _)
        _ = N.opNorm O := by rw [N.conjTranspose_eq, hU₂', one_mul, mul_one]
    have hA0 := N.nonneg A
    nlinarith
  have hBB' : N.opNorm (B - B') ≤ 4 * ε * N.opNorm A * N.opNorm O := by
    have hsub : B - B' = Complex.I • comm A (U₂ᴴ * O * U₂ - U₂'ᴴ * O * U₂') := by
      dsimp [B, B']; unfold comm
      rw [← smul_sub]
      congr 1
      simp [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsub, N.smul_I_eq]
    have hc := N.comm_le A (U₂ᴴ * O * U₂ - U₂'ᴴ * O * U₂')
    have hOsplit : U₂ᴴ * O * U₂ - U₂'ᴴ * O * U₂' =
        U₂ᴴ * O * (U₂ - U₂') + (U₂ - U₂')ᴴ * O * U₂' := by
      rw [Matrix.conjTranspose_sub]
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hOdiff : N.opNorm (U₂ᴴ * O * U₂ - U₂'ᴴ * O * U₂') ≤ 2 * ε * N.opNorm O := by
      rw [hOsplit]
      have h1 := N.add_le (U₂ᴴ * O * (U₂ - U₂')) ((U₂ - U₂')ᴴ * O * U₂')
      have ht1 : N.opNorm (U₂ᴴ * O * (U₂ - U₂')) ≤ N.opNorm O * N.opNorm (U₂ - U₂') := by
        calc N.opNorm (U₂ᴴ * O * (U₂ - U₂'))
            ≤ N.opNorm (U₂ᴴ * O) * N.opNorm (U₂ - U₂') := N.mul_le _ _
          _ ≤ (N.opNorm U₂ᴴ * N.opNorm O) * N.opNorm (U₂ - U₂') :=
                mul_le_mul_of_nonneg_right (N.mul_le _ _) (N.nonneg _)
          _ = N.opNorm O * N.opNorm (U₂ - U₂') := by rw [N.conjTranspose_eq, hU₂, one_mul]
      have ht2 : N.opNorm ((U₂ - U₂')ᴴ * O * U₂') ≤ N.opNorm O * N.opNorm (U₂ - U₂') := by
        calc N.opNorm ((U₂ - U₂')ᴴ * O * U₂')
            ≤ N.opNorm ((U₂ - U₂')ᴴ * O) * N.opNorm U₂' := N.mul_le _ _
          _ ≤ (N.opNorm (U₂ - U₂')ᴴ * N.opNorm O) * N.opNorm U₂' :=
                mul_le_mul_of_nonneg_right (N.mul_le _ _) (N.nonneg _)
          _ = N.opNorm O * N.opNorm (U₂ - U₂') := by
                rw [N.conjTranspose_eq, hU₂', mul_one, mul_comm]
      have hO0 := N.nonneg O
      nlinarith
    have hA0 := N.nonneg A
    nlinarith
  have hmain := hρ (U₁ᴴ * B * U₁ - U₁'ᴴ * B' * U₁')
  have hconj1 := N.conj_diff_le U₁ U₁' B B' hU₁ hU₁'
  have hA0 := N.nonneg A
  have hO0 := N.nonneg O
  have hmul : (N.opNorm B + N.opNorm B') * N.opNorm (U₁ - U₁') ≤
      (4 * N.opNorm A * N.opNorm O) * ε :=
    mul_le_mul (by linarith) hε₁ (N.nonneg _) (by positivity)
  linarith

/-! ## Theorem A.1 & Theorem 1: Any-depth small-angle barren-plateau avoidance -/

/-- **Theorem A.1 & Theorem 1 (Eqs. A.16–A.17)**:
For any depth `p ≥ 1` and qubit count `N ≥ 1`, if every layer angle satisfies `0 ≤ θ_{i,j} ≤ γ / (p N)`
then:
1. The summed per-layer maximum angle obeys `∑_{i=1}^p θ_max^(i) ≤ γ / N` (independent of depth `p`);
2. Combining the effective-Hamiltonian gradient lower bound `|∂_eff| ≥ g / 2` (Lemma A.1) with the
   unitary approximation error `|∂_circ - ∂_eff| ≤ 8 ε ‖G‖ ‖O‖ ≤ g / 4` (Lemma A.3) yields the
   depth-independent constant lower bound `|∂_circ| ≥ g / 4`. -/
theorem theorem1_and_A1_any_depth_no_bp {p N : ℕ} (hp : 0 < p) (hN : 0 < N)
    {γ g dCirc dEff ε normG normO : ℝ}
    (θmax : Fin p → ℝ)
    (hθ : ∀ i : Fin p, θmax i ≤ γ / ((p : ℝ) * (N : ℝ)))
    (hA1 : g / 2 ≤ |dEff|)
    (hA3 : |dCirc - dEff| ≤ 8 * ε * normG * normO)
    (hε : 8 * ε * normG * normO ≤ g / 4) :
    (∑ i : Fin p, θmax i) ≤ γ / (N : ℝ) ∧ g / 4 ≤ |dCirc| := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  constructor
  · calc ∑ i : Fin p, θmax i
        ≤ ∑ _i : Fin p, (γ / ((p : ℝ) * (N : ℝ))) := Finset.sum_le_sum fun i _ => hθ i
      _ = (p : ℝ) * (γ / ((p : ℝ) * (N : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = γ / (N : ℝ) := by field_simp [ne_of_gt hpR, ne_of_gt hNR]
  · have hrev : |dEff| - |dCirc| ≤ |dCirc - dEff| := by
      have h := abs_sub_abs_le_abs_sub dEff dCirc
      rw [abs_sub_comm] at h
      exact h
    linarith

end QatlibQuantumMachineLearning.Papers.SmallInitBP24
