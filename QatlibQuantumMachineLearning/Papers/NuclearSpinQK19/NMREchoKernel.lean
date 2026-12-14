module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Experimental Quantum Kernel Machine Learning with Nuclear Spins in a Solid (`NuclearSpinQK19`)

Formalizes the mathematical core of
Takeru Kusumoto, Kosuke Mitarai, Keisuke Fujii, Masahiro Kitagawa, and Makoto Negoro,
"Experimental quantum kernel machine learning with nuclear spins in a solid"
(`arXiv:1911.12021v1`):

1. **Hermitian Magnetization Feature Map, Gram PSD & Cyclic Echo Identity (Sec. II.B, Eqs. 5–7)**:
   - For Hermitian `I_z` and arbitrary unitaries `U(x)`, `A(x) = U(x) I_z U(x)ᴴ` is Hermitian;
   - `k_NMR(x_i, x_j) = Re Tr(A(x_i) A(x_j))` is real-valued, symmetric, and positive semidefinite
     with constant diagonal `Tr(I_z^2)` and Cauchy-Schwarz bound `|k_NMR(x_i, x_j)| ≤ Tr(I_z^2)`;
   - Exact cyclic Loschmidt-echo readout identity Eq. (7):
     `Tr(A(x_i) A(x_j)) = Tr((U(x_j)ᴴ U(x_i)) I_z (U(x_i)ᴴ U(x_j)) I_z)`.
2. **Thermal-State Linear-Response Expansion & Explicit Remainder Bound (Sec. II.B, Eq. 8)**:
   - For traceless Hermitian `I_z` (`Tr(I_z) = 0`) and thermal state `ρ_eq = (1/d)(1 + ε I_z + R)`,
     evolving by `W = U(x_j)ᴴ U(x_i)` and measuring `I_z` yields the exact identity
     `Re Tr(W ρ_eq Wᴴ I_z) = (ε / d) k_NMR(x_i, x_j) + (1 / d) Re Tr(W R Wᴴ I_z)`
     (the identity component vanishes identically since `W 1 Wᴴ = 1` and `Tr(I_z) = 0`), with
     explicit Hilbert-Schmidt remainder bound `|Re Tr(W R Wᴴ I_z)| ≤ ‖R‖_HS ‖I_z‖_HS`.
3. **Phase-Rotated Hamiltonian Covariance & Shift-Invariance (Sec. III, Eqs. 9–10)**:
   - Under phase-covariant 1D evolution `U(x) = R_z(x) V₀ R_z(x)ᴴ` where `R_z` is a one-parameter
     unitary group commuting with `I_z` (`R_z(x) R_z(y) = R_z(x + y)`, `R_z(x)ᴴ = R_z(-x)`,
     `R_z(x) I_z = I_z R_z(x)`), `A(x) = R_z(x) (V₀ I_z V₀ᴴ) R_z(x)ᴴ` and the 1D kernel depends
     strictly on the difference `x_i - x_j` and is even (`k_NMR(x_i, x_j) = k_NMR(x_i - x_j, 0) = k_NMR(x_j - x_i, 0)`);
   - Under D-dimensional Eq. (9) sequential phase-rotated evolutions `∏_k R_z(x_k) V_k R_z(x_k)ᴴ`,
     a common shift `x ↦ x + δ · 1` conjugates the product unitary by `R_z(δ)`, leaving the kernel
     strictly invariant under joint uniform phase shifts.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NuclearSpinQK19

open scoped BigOperators Matrix ComplexConjugate

/-- Squared Hilbert-Schmidt norm `‖A‖_HS^2 = ∑_{a,b} ‖A a b‖^2`. -/
noncomputable def hsNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ‖A a b‖ ^ 2

/-- Magnetization feature operator `A(U) = U I_z Uᴴ` (Sec. II.B). -/
def magFeature {d : ℕ} (Iz U : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  U * Iz * Uᴴ

/-- NMR magnetization overlap kernel `k_NMR(U_i, U_j) = Re Tr(A(U_i) A(U_j))` (Eqs. 5–6). -/
noncomputable def nmrKernel {d : ℕ} (Iz Ui Uj : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Matrix.trace (magFeature Iz Ui * magFeature Iz Uj)).re

/-- **Theorem 1 (Hermitian Magnetization Feature, Gram PSD, Diagonal/Cauchy-Schwarz & Eq. 7 Echo)**:
For any Hermitian `I_z` and unitary family `U : Fin M → Matrix (Fin d) (Fin d) ℂ`:
(i) Every `magFeature Iz (U i)` is Hermitian, `nmrKernel Iz (U i) (U j)` is symmetric and PSD
    (`∑_i ∑_j c_i c_j k_NMR(i, j) = hsNormSq (∑_i c_i • A_i) ≥ 0`);
(ii) Every diagonal entry equals `hsNormSq Iz` and `|nmrKernel Iz (U i) (U j)| ≤ hsNormSq Iz`;
(iii) **Eq. (7) Cyclic Loschmidt-Echo Identity**:
      `Tr(A(U_i) A(U_j)) = Tr((U_jᴴ U_i) I_z (U_jᴴ U_i)ᴴ I_z)`. -/
theorem magnetization_gram_psd_and_echo_identity :
    (∀ {d M : ℕ} (Iz : Matrix (Fin d) (Fin d) ℂ) (U : Fin M → Matrix (Fin d) (Fin d) ℂ),
      Iz.IsHermitian →
      (∀ i, (magFeature Iz (U i)).IsHermitian) ∧
      (∀ i j, nmrKernel Iz (U i) (U j) = nmrKernel Iz (U j) (U i)) ∧
      (∀ c : Fin M → ℝ,
        ∑ i : Fin M, ∑ j : Fin M, c i * c j * nmrKernel Iz (U i) (U j) =
          hsNormSq (∑ i : Fin M, (c i : ℂ) • magFeature Iz (U i)) ∧
        0 ≤ ∑ i : Fin M, ∑ j : Fin M, c i * c j * nmrKernel Iz (U i) (U j))) ∧
    (∀ {d : ℕ} (Iz Ui Uj : Matrix (Fin d) (Fin d) ℂ),
      Iz.IsHermitian → Uiᴴ * Ui = 1 → Ujᴴ * Uj = 1 →
      nmrKernel Iz Ui Ui = hsNormSq Iz ∧
      |nmrKernel Iz Ui Uj| ≤ hsNormSq Iz) ∧
    (∀ {d : ℕ} (Iz Ui Uj : Matrix (Fin d) (Fin d) ℂ),
      Matrix.trace (magFeature Iz Ui * magFeature Iz Uj) =
        Matrix.trace ((Ujᴴ * Ui) * Iz * (Ujᴴ * Ui)ᴴ * Iz)) := by
  have htr_hs : ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian →
      (Matrix.trace (A * A)).re = hsNormSq A := by
    intro d A hA
    unfold hsNormSq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hba : A b a = starRingEnd ℂ (A a b) := by
      have h := congr_fun (congr_fun hA b) a
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
    rw [hba, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hfeat_herm : ∀ {d : ℕ} (Iz U : Matrix (Fin d) (Fin d) ℂ),
      Iz.IsHermitian → (magFeature Iz U).IsHermitian := by
    intro d Iz U hIz
    unfold Matrix.IsHermitian magFeature
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hIz, Matrix.mul_assoc]
  have htr_cs : ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ),
      A.IsHermitian → B.IsHermitian →
      |(Matrix.trace (A * B)).re| ^ 2 ≤ hsNormSq A * hsNormSq B := by
    intro d A B hA hB
    have hre : (Matrix.trace (A * B)).re =
        ∑ a : Fin d, ∑ b : Fin d, (A a b * starRingEnd ℂ (B a b)).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : B b a = starRingEnd ℂ (B a b) := by
        have h := congr_fun (congr_fun hB b) a
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
      rw [hba]
    have habs : |(Matrix.trace (A * B)).re| ≤ ∑ a : Fin d, ∑ b : Fin d, ‖A a b‖ * ‖B a b‖ := by
      rw [hre]
      calc
        |∑ a : Fin d, ∑ b : Fin d, (A a b * starRingEnd ℂ (B a b)).re|
          ≤ ∑ a : Fin d, |∑ b : Fin d, (A a b * starRingEnd ℂ (B a b)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, |(A a b * starRingEnd ℂ (B a b)).re| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, ‖A a b‖ * ‖B a b‖ := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            calc
              |(A a b * starRingEnd ℂ (B a b)).re| ≤ ‖A a b * starRingEnd ℂ (B a b)‖ :=
                Complex.abs_re_le_norm _
              _ = ‖A a b‖ * ‖B a b‖ := by rw [norm_mul, RCLike.norm_conj]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    simp only [Fintype.sum_prod_type] at hcs
    have hsq : |(Matrix.trace (A * B)).re| ^ 2 ≤ (∑ a : Fin d, ∑ b : Fin d, ‖A a b‖ * ‖B a b‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact le_trans hsq hcs
  refine ⟨?_, ?_, ?_⟩
  · intro d M Iz U hIz
    refine ⟨fun i => hfeat_herm Iz (U i) hIz, fun i j => by unfold nmrKernel; rw [Matrix.trace_mul_comm], fun c => ?_⟩
    set S : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin M, (c i : ℂ) • magFeature Iz (U i)
    have hS_herm : S.IsHermitian := by
      unfold Matrix.IsHermitian
      change (∑ i : Fin M, (c i : ℂ) • magFeature Iz (U i))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hfeat_herm Iz (U i) hIz]
    have hquad : ∑ i : Fin M, ∑ j : Fin M, c i * c j * nmrKernel Iz (U i) (U j) =
        (Matrix.trace (S * S)).re := by
      dsimp only [S]
      unfold nmrKernel
      rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
        Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hquad, htr_hs S hS_herm]
    exact ⟨rfl, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  · intro d Iz Ui Uj hIz hUi hUj
    have hdiag : ∀ U : Matrix (Fin d) (Fin d) ℂ, Uᴴ * U = 1 →
        hsNormSq (magFeature Iz U) = hsNormSq Iz := by
      intro U hU
      rw [← htr_hs (magFeature Iz U) (hfeat_herm Iz U hIz), ← htr_hs Iz hIz]
      unfold magFeature
      have htr_eq : Matrix.trace ((U * Iz * Uᴴ) * (U * Iz * Uᴴ)) = Matrix.trace (Iz * Iz) := by
        calc
          Matrix.trace ((U * Iz * Uᴴ) * (U * Iz * Uᴴ))
            = Matrix.trace (U * Iz * (Uᴴ * U) * Iz * Uᴴ) := by simp [Matrix.mul_assoc]
          _ = Matrix.trace (U * Iz * Iz * Uᴴ) := by rw [hU, Matrix.mul_one]
          _ = Matrix.trace (Uᴴ * (U * Iz * Iz)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((Uᴴ * U) * (Iz * Iz)) := by simp [Matrix.mul_assoc]
          _ = Matrix.trace (Iz * Iz) := by rw [hU, Matrix.one_mul]
      rw [htr_eq]
    have hUi_diag : nmrKernel Iz Ui Ui = hsNormSq Iz := by
      unfold nmrKernel
      rw [htr_hs (magFeature Iz Ui) (hfeat_herm Iz Ui hIz), hdiag Ui hUi]
    refine ⟨hUi_diag, ?_⟩
    have hcs := htr_cs (magFeature Iz Ui) (magFeature Iz Uj)
      (hfeat_herm Iz Ui hIz) (hfeat_herm Iz Uj hIz)
    rw [hdiag Ui hUi, hdiag Uj hUj] at hcs
    have hnn : 0 ≤ hsNormSq Iz :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_le : |nmrKernel Iz Ui Uj| ^ 2 ≤ (hsNormSq Iz) ^ 2 := by
      unfold nmrKernel; simpa [sq] using hcs
    nlinarith [abs_nonneg (nmrKernel Iz Ui Uj)]
  · intro d Iz Ui Uj
    unfold magFeature
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      Matrix.trace (Ui * Iz * Uiᴴ * (Uj * Iz * Ujᴴ))
        = Matrix.trace ((Ui * Iz * Uiᴴ * Uj * Iz) * Ujᴴ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Ujᴴ * (Ui * Iz * Uiᴴ * Uj * Iz)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Ujᴴ * Ui * Iz * (Uiᴴ * Uj) * Iz) := by simp [Matrix.mul_assoc]

/-- **Theorem 2 (Thermal-State Linear-Response Identity & Explicit Remainder Bound, Eq. 8)**:
For any dimension `d ≥ 1`, traceless Hermitian `I_z` (`Tr(I_z) = 0`), unitaries `U_i, U_j`
(`W = U_jᴴ U_i` with `W * Wᴴ = 1` and `Wᴴ * W = 1`), inverse-temperature scale `ε : ℝ`, and
arbitrary Hermitian remainder `R` forming `ρ_eq = (1 / d) • (1 + ε • I_z + R)`:
(i) The identity background cancels identically:
    `Re Tr(W ρ_eq Wᴴ I_z) = (ε / d) * nmrKernel Iz U_i U_j + (1 / d) * Re Tr(W R Wᴴ I_z)`;
(ii) The linear-response discrepancy obeys the exact Hilbert-Schmidt remainder bound:
     `|Re Tr(W ρ_eq Wᴴ I_z) - (ε / d) * nmrKernel Iz U_i U_j| ≤ (1 / d) * √(hsNormSq R) * √(hsNormSq Iz)`. -/
theorem thermal_linear_response_and_remainder_bound :
    ∀ {d : ℕ} (Iz Ui Uj R : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ),
      0 < d → Iz.IsHermitian → R.IsHermitian → Matrix.trace Iz = 0 →
      (Ujᴴ * Ui) * (Ujᴴ * Ui)ᴴ = 1 → (Ujᴴ * Ui)ᴴ * (Ujᴴ * Ui) = 1 →
      let W := Ujᴴ * Ui
      let ρeq : Matrix (Fin d) (Fin d) ℂ := ((1 / (d : ℝ) : ℝ) : ℂ) • (1 + (ε : ℂ) • Iz + R)
      (Matrix.trace (W * ρeq * Wᴴ * Iz)).re =
        (ε / (d : ℝ)) * nmrKernel Iz Ui Uj + (1 / (d : ℝ)) * (Matrix.trace (W * R * Wᴴ * Iz)).re ∧
      |(Matrix.trace (W * ρeq * Wᴴ * Iz)).re - (ε / (d : ℝ)) * nmrKernel Iz Ui Uj| ≤
        (1 / (d : ℝ)) * Real.sqrt (hsNormSq R) * Real.sqrt (hsNormSq Iz) := by
  intro d Iz Ui Uj R ε hd hIz hR htr0 hWW' hW'W W ρeq
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : Matrix.trace (W * (1 : Matrix (Fin d) (Fin d) ℂ) * Wᴴ * Iz) = 0 := by
    rw [Matrix.mul_one, hWW', Matrix.one_mul, htr0]
  have heq : (Matrix.trace (W * ρeq * Wᴴ * Iz)).re =
      (ε / (d : ℝ)) * nmrKernel Iz Ui Uj + (1 / (d : ℝ)) * (Matrix.trace (W * R * Wᴴ * Iz)).re := by
    dsimp only [ρeq]
    have hexp : W * (((1 / (d : ℝ) : ℝ) : ℂ) • (1 + (ε : ℂ) • Iz + R)) * Wᴴ * Iz =
        ((1 / (d : ℝ) : ℝ) : ℂ) • (W * 1 * Wᴴ * Iz + (ε : ℂ) • (W * Iz * Wᴴ * Iz) + W * R * Wᴴ * Iz) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    rw [hexp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, h1, zero_add,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hecho := (magnetization_gram_psd_and_echo_identity.2.2 Iz Ui Uj).symm
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    unfold nmrKernel
    rw [← hecho]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsub : (ε / (d : ℝ)) * nmrKernel Iz Ui Uj + (1 / (d : ℝ)) * (Matrix.trace (W * R * Wᴴ * Iz)).re -
      (ε / (d : ℝ)) * nmrKernel Iz Ui Uj = (1 / (d : ℝ)) * (Matrix.trace (W * R * Wᴴ * Iz)).re := by ring
  rw [hsub, abs_mul, abs_of_pos (div_pos one_pos hdpos)]
  -- Bound |Re Tr(W R Wᴴ I_z)| ≤ √(hsNormSq R) * √(hsNormSq I_z)
  have hWRW_herm : (W * R * Wᴴ).IsHermitian := by
    simpa [magFeature] using (magnetization_gram_psd_and_echo_identity.1 R (fun _ : Fin 1 => W) hR).1 0
  have htr_hs : ∀ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian → (Matrix.trace (A * A)).re = hsNormSq A := by
    intro A hA
    unfold hsNormSq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hba : A b a = starRingEnd ℂ (A a b) := by
      have h := congr_fun (congr_fun hA b) a
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
    rw [hba, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hWRW_norm : hsNormSq (W * R * Wᴴ) = hsNormSq R := by
    rw [← htr_hs (W * R * Wᴴ) hWRW_herm, ← htr_hs R hR]
    have htr_eq : Matrix.trace ((W * R * Wᴴ) * (W * R * Wᴴ)) = Matrix.trace (R * R) := by
      calc
        Matrix.trace ((W * R * Wᴴ) * (W * R * Wᴴ))
          = Matrix.trace (W * R * (Wᴴ * W) * R * Wᴴ) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (W * R * R * Wᴴ) := by rw [hW'W, Matrix.mul_one]
        _ = Matrix.trace (Wᴴ * (W * R * R)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Wᴴ * W) * (R * R)) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (R * R) := by rw [hW'W, Matrix.one_mul]
    rw [htr_eq]
  have hcs_sq : |(Matrix.trace (W * R * Wᴴ * Iz)).re| ^ 2 ≤ hsNormSq R * hsNormSq Iz := by
    have hre : (Matrix.trace ((W * R * Wᴴ) * Iz)).re =
        ∑ a : Fin d, ∑ b : Fin d, ((W * R * Wᴴ) a b * starRingEnd ℂ (Iz a b)).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : Iz b a = starRingEnd ℂ (Iz a b) := by
        have h := congr_fun (congr_fun hIz b) a
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
      rw [hba]
    have habs : |(Matrix.trace ((W * R * Wᴴ) * Iz)).re| ≤
        ∑ a : Fin d, ∑ b : Fin d, ‖(W * R * Wᴴ) a b‖ * ‖Iz a b‖ := by
      rw [hre]
      calc
        |∑ a : Fin d, ∑ b : Fin d, ((W * R * Wᴴ) a b * starRingEnd ℂ (Iz a b)).re|
          ≤ ∑ a : Fin d, |∑ b : Fin d, ((W * R * Wᴴ) a b * starRingEnd ℂ (Iz a b)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, |((W * R * Wᴴ) a b * starRingEnd ℂ (Iz a b)).re| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, ‖(W * R * Wᴴ) a b‖ * ‖Iz a b‖ := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            calc
              |((W * R * Wᴴ) a b * starRingEnd ℂ (Iz a b)).re|
                ≤ ‖(W * R * Wᴴ) a b * starRingEnd ℂ (Iz a b)‖ := Complex.abs_re_le_norm _
              _ = ‖(W * R * Wᴴ) a b‖ * ‖Iz a b‖ := by rw [norm_mul, RCLike.norm_conj]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖(W * R * Wᴴ) p.1 p.2‖) (fun p => ‖Iz p.1 p.2‖)
    simp only [Fintype.sum_prod_type] at hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hle : |(Matrix.trace ((W * R * Wᴴ) * Iz)).re| ^ 2 ≤ hsNormSq (W * R * Wᴴ) * hsNormSq Iz :=
      le_trans hsq hcs
    rwa [hWRW_norm] at hle
  have hR_nn : 0 ≤ hsNormSq R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hIz_nn : 0 ≤ hsNormSq Iz := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs_abs : |(Matrix.trace (W * R * Wᴴ * Iz)).re| ≤ Real.sqrt (hsNormSq R) * Real.sqrt (hsNormSq Iz) := by
    rw [← Real.sqrt_mul hR_nn]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hmul := mul_le_mul_of_nonneg_left hcs_abs (div_pos one_pos hdpos).le
  linarith

/-- **Theorem 3 (Phase-Rotated Hamiltonian Covariance & Shift-Invariance, Sec. III Eqs. 9–10)**:
Suppose `R_z : ℝ → Matrix (Fin d) (Fin d) ℂ` is a one-parameter unitary phase group commuting with
`I_z` (`R_z(0) = 1`, `R_z(x + y) = R_z(x) * R_z(y)`, `R_z(x)ᴴ = R_z(-x)`, `R_z(x) * I_z = I_z * R_z(x)`).
(i) **1D Difference-Only & Even Kernel**: Under `U(x) = R_z(x) * V₀ * R_z(x)ᴴ` (from Eq. 10),
    `magFeature Iz (U x) = R_z(x) * (V₀ * Iz * V₀ᴴ) * R_z(x)ᴴ`, and for all `x_i, x_j : ℝ`,
    `nmrKernel Iz (U x_i) (U x_j) = nmrKernel Iz (U (x_i - x_j)) (U 0)` and
    `nmrKernel Iz (U (x_i - x_j)) (U 0) = nmrKernel Iz (U (x_j - x_i)) (U 0)`.
(ii) **D-Dimensional Joint Phase-Shift Invariance (Eq. 9)**: For any finite list of evolutions
     `U_seq xs = (xs.map fun x => R_z x * V₀ * R_z xᴴ).prod`, shifting every coordinate uniformly
     by `δ` conjugates `U_seq (xs.map (· + δ)) = R_z δ * U_seq xs * R_z δᴴ`, so
     `nmrKernel Iz (U_seq (xs.map (· + δ))) (U_seq (ys.map (· + δ))) = nmrKernel Iz (U_seq xs) (U_seq ys)`. -/
theorem phase_covariance_and_shift_invariance :
    ∀ {d : ℕ} (Iz V₀ : Matrix (Fin d) (Fin d) ℂ) (Rz : ℝ → Matrix (Fin d) (Fin d) ℂ),
      Rz 0 = 1 →
      (∀ x y, Rz (x + y) = Rz x * Rz y) →
      (∀ x, (Rz x)ᴴ = Rz (-x)) →
      (∀ x, Rz x * Iz = Iz * Rz x) →
      let U1 : ℝ → Matrix (Fin d) (Fin d) ℂ := fun x => Rz x * V₀ * (Rz x)ᴴ
      (∀ x, magFeature Iz (U1 x) = Rz x * (V₀ * Iz * V₀ᴴ) * (Rz x)ᴴ) ∧
      (∀ x y, nmrKernel Iz (U1 x) (U1 y) = nmrKernel Iz (U1 (x - y)) (U1 0) ∧
        nmrKernel Iz (U1 (x - y)) (U1 0) = nmrKernel Iz (U1 (y - x)) (U1 0)) ∧
      (∀ (xs ys : List ℝ) (δ : ℝ),
        let Useq : List ℝ → Matrix (Fin d) (Fin d) ℂ := fun l => (l.map U1).prod
        Useq (xs.map (· + δ)) = Rz δ * Useq xs * (Rz δ)ᴴ ∧
        nmrKernel Iz (Useq (xs.map (· + δ))) (Useq (ys.map (· + δ))) =
          nmrKernel Iz (Useq xs) (Useq ys)) := by
  intro d Iz V₀ Rz h0 hadd hadj hcomm U1
  have hunitL : ∀ x, (Rz x)ᴴ * Rz x = 1 := fun x => by
    rw [hadj x, ← hadd (-x) x, neg_add_cancel, h0]
  have hunitR : ∀ x, Rz x * (Rz x)ᴴ = 1 := fun x => by
    rw [hadj x, ← hadd x (-x), add_neg_cancel, h0]
  have hconj_A : ∀ x, magFeature Iz (U1 x) = Rz x * (V₀ * Iz * V₀ᴴ) * (Rz x)ᴴ := by
    intro x
    unfold magFeature
    dsimp only [U1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      Rz x * V₀ * (Rz x)ᴴ * Iz * (Rz x * (V₀ᴴ * (Rz x)ᴴ))
        = Rz x * V₀ * (Rz x)ᴴ * (Iz * Rz x) * V₀ᴴ * (Rz x)ᴴ := by simp [Matrix.mul_assoc]
      _ = Rz x * V₀ * (((Rz x)ᴴ * Rz x) * Iz) * V₀ᴴ * (Rz x)ᴴ := by
            rw [← hcomm x]; simp [Matrix.mul_assoc]
      _ = Rz x * (V₀ * Iz * V₀ᴴ) * (Rz x)ᴴ := by rw [hunitL x, Matrix.one_mul]; simp [Matrix.mul_assoc]
  have hdiff : ∀ x y, nmrKernel Iz (U1 x) (U1 y) = nmrKernel Iz (U1 (x - y)) (U1 0) := by
    intro x y
    unfold nmrKernel
    rw [hconj_A x, hconj_A y, hconj_A (x - y), hconj_A 0, h0, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
    set B := V₀ * Iz * V₀ᴴ
    have htr : Matrix.trace (Rz x * B * (Rz x)ᴴ * (Rz y * B * (Rz y)ᴴ)) =
        Matrix.trace (Rz (x - y) * B * (Rz (x - y))ᴴ * B) := by
      have hxy1 : (Rz y)ᴴ * Rz x = Rz (x - y) := by
        rw [hadj y, ← hadd (-y) x, sub_eq_add_neg, add_comm]
      have hxy2 : (Rz x)ᴴ * Rz y = (Rz (x - y))ᴴ := by
        rw [hadj x, hadj (x - y), ← hadd (-x) y]; congr 1; ring
      calc
        Matrix.trace (Rz x * B * (Rz x)ᴴ * (Rz y * B * (Rz y)ᴴ))
          = Matrix.trace ((Rz x * B * ((Rz x)ᴴ * Rz y) * B) * (Rz y)ᴴ) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace ((Rz y)ᴴ * (Rz x * B * ((Rz x)ᴴ * Rz y) * B)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((Rz y)ᴴ * Rz x) * B * ((Rz x)ᴴ * Rz y) * B) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (Rz (x - y) * B * (Rz (x - y))ᴴ * B) := by rw [hxy1, hxy2]
    rw [htr]
  have hseq : ∀ (l : List ℝ) (δ : ℝ),
      ((l.map (· + δ)).map U1).prod = Rz δ * (l.map U1).prod * (Rz δ)ᴴ := by
    intro l δ
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, Matrix.mul_one, hunitR δ]
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih]
      have hhd : U1 (hd + δ) = Rz δ * U1 hd * (Rz δ)ᴴ := by
        dsimp only [U1]
        rw [hadd hd δ, show Rz hd * Rz δ = Rz δ * Rz hd by rw [← hadd hd δ, ← hadd δ hd, add_comm],
          Matrix.conjTranspose_mul]
        simp [Matrix.mul_assoc]
      rw [hhd]
      calc
        Rz δ * U1 hd * (Rz δ)ᴴ * (Rz δ * (List.map U1 tl).prod * (Rz δ)ᴴ)
          = Rz δ * U1 hd * ((Rz δ)ᴴ * Rz δ) * (List.map U1 tl).prod * (Rz δ)ᴴ := by simp [Matrix.mul_assoc]
        _ = Rz δ * (U1 hd * (List.map U1 tl).prod) * (Rz δ)ᴴ := by
            rw [hunitL δ, Matrix.mul_one]; simp [Matrix.mul_assoc]
  refine ⟨hconj_A, fun x y => ⟨hdiff x y, ?_⟩, fun xs ys δ => ?_⟩
  · rw [← hdiff x y, ← hdiff y x]
    unfold nmrKernel
    rw [Matrix.trace_mul_comm]
  · dsimp only
    refine ⟨hseq xs δ, ?_⟩
    rw [hseq xs δ, hseq ys δ]
    have hconj_gen : ∀ A : Matrix (Fin d) (Fin d) ℂ,
        magFeature Iz (Rz δ * A * (Rz δ)ᴴ) = Rz δ * magFeature Iz A * (Rz δ)ᴴ := by
      intro A
      unfold magFeature
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Rz δ * A * (Rz δ)ᴴ * Iz * (Rz δ * (Aᴴ * (Rz δ)ᴴ))
          = Rz δ * A * (Rz δ)ᴴ * (Iz * Rz δ) * Aᴴ * (Rz δ)ᴴ := by simp [Matrix.mul_assoc]
        _ = Rz δ * A * (((Rz δ)ᴴ * Rz δ) * Iz) * Aᴴ * (Rz δ)ᴴ := by
              rw [← hcomm δ]; simp [Matrix.mul_assoc]
        _ = Rz δ * (A * Iz * Aᴴ) * (Rz δ)ᴴ := by rw [hunitL δ, Matrix.one_mul]; simp [Matrix.mul_assoc]
    unfold nmrKernel
    rw [hconj_gen, hconj_gen]
    set P := magFeature Iz (List.map U1 xs).prod
    set Q := magFeature Iz (List.map U1 ys).prod
    have htr : Matrix.trace (Rz δ * P * (Rz δ)ᴴ * (Rz δ * Q * (Rz δ)ᴴ)) = Matrix.trace (P * Q) := by
      calc
        Matrix.trace (Rz δ * P * (Rz δ)ᴴ * (Rz δ * Q * (Rz δ)ᴴ))
          = Matrix.trace (Rz δ * P * ((Rz δ)ᴴ * Rz δ) * Q * (Rz δ)ᴴ) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace ((Rz δ * P * Q) * (Rz δ)ᴴ) := by rw [hunitL δ, Matrix.mul_one]
        _ = Matrix.trace ((Rz δ)ᴴ * (Rz δ * P * Q)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((Rz δ)ᴴ * Rz δ) * (P * Q)) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (P * Q) := by rw [hunitL δ, Matrix.one_mul]
    rw [htr]

end QatlibQuantumMachineLearning.Papers.NuclearSpinQK19
