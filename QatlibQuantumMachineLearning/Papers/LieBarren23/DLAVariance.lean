module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence

/-!
# A Lie Algebraic Theory of Barren Plateaus for Deep Parameterized Quantum Circuits

Formalizes the core theoretical results of Ragone, Bakalov, Sauvage, Kemper, Ortiz Marrero,
Larocca, and Cerezo (arXiv:2309.09342v3, Nature Communications 2024, `LieBarren23`):
- **Hilbert–Schmidt `g`-projection and `g`-purity (Eqs. 7, 60–61, Lemma 4)**:
  exact orthonormal Hermitian basis identity `P_g(H) = Re Tr(H_g²) = ∑_j (Re ⟨B_j, H⟩)²` and
  Bessel upper bound `P_g(H) ≤ Re Tr(H²)`;
- **Commutant / abelian flatness (Lemma 1, Eq. 41)**:
  if `O` or `ρ` commutes with the generated group `G`, the loss `ℓ_θ(ρ, O)` is constant,
  `E[ℓ] = Re Tr(ρ O)` and `Var[ℓ] = 0`;
- **Reductive DLA mean & variance decomposition (Proposition 1, Theorem 1, Eqs. 6–10, 40)**:
  exact center-only mean `Re Tr(ρ_{g_k} O_{g_k})` and semisimple-only additive variance
  `Var = ∑_j P_{g_j}(ρ) P_{g_j}(O) / dim(g_j)`, with zero mean when `g` is centerless;
- **Three sources of barren plateaus (Corollary 1, Eq. 65)**:
  whenever `‖O‖₂² ≤ 2^n` and `P_g(ρ) ≤ 1`, exponential scaling `Ω(b^n)` (`b > 2`) in any of
  `dim(g)`, `1 / P_g(ρ)`, or `1 / P_g(O)` implies exponential variance decay `O((b/2)^(-n))`;
- **Approximate `G`-design variance convergence (Theorem 3, Eqs. 87–91)**:
  finite-depth variance deviation `|Var_{E_L} - Var_G| ≤ (A_2 + 2 A_1) ‖O‖₁²` from first- and
  second-moment operator errors.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.LieBarren23

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open scoped BigOperators Matrix

/-! ## Hilbert–Schmidt inner product, `g`-projection, and `g`-purity (Lemma 4) -/

/-- Hilbert–Schmidt inner product `⟨A, B⟩ = Tr(Aᴴ B)` on `Matrix A A ℂ`. -/
def hsInner {A : Type*} [Fintype A] [DecidableEq A] (X Y : Matrix A A ℂ) : ℂ :=
  (Xᴴ * Y).trace

/-- Trace of the product of two Hermitian matrices is real: `star (Tr(X Y)) = Tr(X Y)`. -/
theorem trace_mul_hermitian_real {A : Type*} [Fintype A] [DecidableEq A]
    {X Y : Matrix A A ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    star (X * Y).trace = (X * Y).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq, Matrix.trace_mul_comm]

/-- For Hermitian matrices `X, Y`, `hsInner X Y` equals its real part coerced to `ℂ`. -/
theorem hsInner_hermitian_eq_ofReal {A : Type*} [Fintype A] [DecidableEq A]
    {X Y : Matrix A A ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hsInner X Y = ((hsInner X Y).re : ℂ) := by
  have hst : star (hsInner X Y) = hsInner X Y := by
    unfold hsInner
    rw [hX.eq]
    exact trace_mul_hermitian_real hX hY
  rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
  exact hst.symm

/-- Orthogonal projection `H_g = ∑_j (Re ⟨B_j, H⟩) B_j` onto the span of an HS-orthonormal
Hermitian basis `B : Fin d → Matrix A A ℂ` of `i g` (Eq. 60). -/
def gProj {A : Type*} [Fintype A] [DecidableEq A] {d : ℕ}
    (B : Fin d → Matrix A A ℂ) (H : Matrix A A ℂ) : Matrix A A ℂ :=
  ∑ j : Fin d, ((hsInner (B j) H).re : ℂ) • B j

/-- `g`-purity `P_g(H) = ∑_j (Re ⟨B_j, H⟩)²` in an HS-orthonormal Hermitian basis of `i g` (Eq. 61). -/
def gPurity {A : Type*} [Fintype A] [DecidableEq A] {d : ℕ}
    (B : Fin d → Matrix A A ℂ) (H : Matrix A A ℂ) : ℝ :=
  ∑ j : Fin d, (hsInner (B j) H).re ^ 2

/-- For any matrix `X`, `Re Tr(Xᴴ X) = ∑_{a,b} ‖X_{ab}‖² ≥ 0`. -/
theorem hsNormSq_nonneg {A : Type*} [Fintype A] [DecidableEq A] (X : Matrix A A ℂ) :
    0 ≤ (hsInner X X).re := by
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have h : (star (X b a) * X b a).re = ‖X b a‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h]
  exact sq_nonneg _

/-- **Lemma 4 & Bessel bound (Eqs. 7, 60–61, 65)**:
For any HS-orthonormal Hermitian basis `{B_j}_{j=1}^d` of `i g` and Hermitian operator `H`:
1. `P_g(H) = Re Tr(H_g²)` (exact `g`-purity identity, Eq. 7 / Eq. 61);
2. `0 ≤ P_g(H) ≤ Re Tr(H²)` (Bessel inequality `P_g(H) ≤ ‖H‖₂²`). -/
theorem lemma4_gPurity_eq_trace_and_bessel {A : Type*} [Fintype A] [DecidableEq A] {d : ℕ}
    (B : Fin d → Matrix A A ℂ) (hBh : ∀ j, (B j).IsHermitian)
    (hBorth : ∀ j k, hsInner (B j) (B k) = if j = k then 1 else 0)
    (H : Matrix A A ℂ) (hH : H.IsHermitian) :
    gPurity B H = (gProj B H * gProj B H).trace.re ∧
    0 ≤ gPurity B H ∧
    gPurity B H ≤ (H * H).trace.re := by
  have hHg_herm : (gProj B H).IsHermitian := by
    unfold Matrix.IsHermitian gProj
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hBh j).eq]
  have hinner_Hg : hsInner (gProj B H) (gProj B H) = (gPurity B H : ℂ) := by
    unfold hsInner
    rw [hHg_herm.eq]
    unfold gProj gPurity
    rw [Matrix.sum_mul, Matrix.trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
    have hinner_k :
        ∑ k : Fin d, (B j * (((hsInner (B k) H).re : ℂ) • B k)).trace =
          ((hsInner (B j) H).re : ℂ) := by
      have hterm (k : Fin d) :
          (B j * (((hsInner (B k) H).re : ℂ) • B k)).trace =
            if j = k then ((hsInner (B k) H).re : ℂ) else 0 := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        have horth : (B j * B k).trace = if j = k then 1 else 0 := by
          have := hBorth j k
          unfold hsInner at this
          rw [(hBh j).eq] at this
          exact this
        rw [horth]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hinner_k]
    ring
  have hcross : hsInner (gProj B H) H = (gPurity B H : ℂ) := by
    unfold hsInner
    rw [hHg_herm.eq]
    unfold gProj gPurity
    rw [Matrix.sum_mul, Matrix.trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hBjH : (B j * H).trace = ((hsInner (B j) H).re : ℂ) := by
      have h1 := hsInner_hermitian_eq_ofReal (hBh j) hH
      have h2 : (B j * H).trace = hsInner (B j) H := by
        unfold hsInner; rw [(hBh j).eq]
      rw [h2]
      exact h1
    rw [hBjH]
    ring
  have hcross2 : hsInner H (gProj B H) = (gPurity B H : ℂ) := by
    have h1 : hsInner H (gProj B H) = star (hsInner (gProj B H) H) := by
      unfold hsInner
      rw [hH.eq, hHg_herm.eq]
      rw [Matrix.trace_mul_comm, trace_mul_hermitian_real hHg_herm hH]
    rw [h1, hcross, Complex.star_def, Complex.conj_ofReal]
  have hEq : gPurity B H = (gProj B H * gProj B H).trace.re := by
    have h := congrArg Complex.re hinner_Hg
    unfold hsInner at h
    rw [hHg_herm.eq, Complex.ofReal_re] at h
    exact h.symm
  have hNonneg : 0 ≤ gPurity B H :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBessel : gPurity B H ≤ (H * H).trace.re := by
    have hdiff_nonneg := hsNormSq_nonneg (H - gProj B H)
    have hexp : hsInner (H - gProj B H) (H - gProj B H) =
        hsInner H H - hsInner H (gProj B H) - hsInner (gProj B H) H +
          hsInner (gProj B H) (gProj B H) := by
      unfold hsInner
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      ring
    rw [hexp, hcross, hcross2, hinner_Hg] at hdiff_nonneg
    have hHH : (hsInner H H).re = (H * H).trace.re := by
      unfold hsInner; rw [hH.eq]
    have hsimp : (hsInner H H - (gPurity B H : ℂ) - (gPurity B H : ℂ) + (gPurity B H : ℂ)).re =
        (H * H).trace.re - gPurity B H := by
      simp [hHH]
    rw [hsimp] at hdiff_nonneg
    linarith
  exact ⟨hEq, hNonneg, hBessel⟩

/-! ## Commutant / abelian flatness (Lemma 1, Eq. 41) -/

/-- Real VQA loss `ℓ_U(ρ, O) = Re Tr(U ρ Uᴴ O)`. -/
def vqaLoss {A : Type*} [Fintype A] [DecidableEq A]
    (ρ O U : Matrix A A ℂ) : ℝ :=
  (U * ρ * Uᴴ * O).trace.re

/-- **Lemma 1 (Eq. 41)**: If either `O` or `ρ` commutes with every unitary `U` in the support
of an ensemble `μ` (`U ∈ unitaryGroup A ℂ`), then `ℓ_U(ρ, O) = Re Tr(ρ O)` identically,
so `E_μ[ℓ] = Re Tr(ρ O)` and `Var_μ[ℓ] = 0`. -/
theorem lemma1_commuting_loss_flat {A Θ : Type*} [Fintype A] [DecidableEq A] [Fintype Θ]
    (μ : FinDist Θ) (U : Θ → Matrix A A ℂ)
    (hU : ∀ θ, U θ ∈ Matrix.unitaryGroup A ℂ)
    (ρ O : Matrix A A ℂ)
    (hcomm : (∀ θ, U θ * ρ = ρ * U θ) ∨ (∀ θ, O * U θ = U θ * O)) :
    (∀ θ, vqaLoss ρ O (U θ) = (ρ * O).trace.re) ∧
    μ.expect (fun θ => vqaLoss ρ O (U θ)) = (ρ * O).trace.re ∧
    μ.expect (fun θ => (vqaLoss ρ O (U θ) - μ.expect (fun θ' => vqaLoss ρ O (U θ'))) ^ 2) = 0 := by
  have hconst : ∀ θ, vqaLoss ρ O (U θ) = (ρ * O).trace.re := by
    intro θ
    unfold vqaLoss
    have hu1 : U θ * (U θ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp (hU θ))
    have hu2 : (U θ)ᴴ * U θ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (hU θ))
    rcases hcomm with hρ | hO
    · calc (U θ * ρ * (U θ)ᴴ * O).trace.re
          = (ρ * (U θ * (U θ)ᴴ) * O).trace.re := by rw [hρ θ]; simp [Matrix.mul_assoc]
        _ = (ρ * O).trace.re := by rw [hu1, Matrix.mul_one]
    · calc (U θ * ρ * (U θ)ᴴ * O).trace.re
          = (O * (U θ * ρ * (U θ)ᴴ)).trace.re := by rw [Matrix.trace_mul_comm]
        _ = ((O * U θ) * ρ * (U θ)ᴴ).trace.re := by simp [Matrix.mul_assoc]
        _ = (U θ * (O * ρ) * (U θ)ᴴ).trace.re := by rw [hO θ]; simp [Matrix.mul_assoc]
        _ = ((U θ)ᴴ * U θ * (O * ρ)).trace.re := by
              rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = (O * ρ).trace.re := by rw [hu2, Matrix.one_mul]
        _ = (ρ * O).trace.re := by rw [Matrix.trace_mul_comm]
  have hmean : μ.expect (fun θ => vqaLoss ρ O (U θ)) = (ρ * O).trace.re := by
    unfold expect
    simp_rw [hconst]
    rw [← Finset.sum_mul, μ.sum_one, one_mul]
  have hvar : μ.expect (fun θ => (vqaLoss ρ O (U θ) - μ.expect (fun θ' => vqaLoss ρ O (U θ'))) ^ 2) = 0 := by
    rw [hmean]
    unfold expect
    simp_rw [hconst]
    simp
  exact ⟨hconst, hmean, hvar⟩

/-! ## Theorem 1: Reductive DLA exact mean and variance formula (Eqs. 6–10) -/

/-- **Theorem 1 & Proposition 1 (Eqs. 8–10, 40)**:
Suppose the loss decomposes across the reductive DLA ideals `g = g_1 ⊕ ... ⊕ g_{k-1} ⊕ g_k` as
`ℓ(θ) = c_center + ∑_j ℓ_j(θ)`, where the center contribution `c_center` is constant, each simple
ideal component `ℓ_j` has zero mean (`E[ℓ_j] = 0`) and exact second moment
`E[ℓ_j²] = P_{g_j}(ρ) P_{g_j}(O) / dim(g_j)`, and distinct simple ideals are uncorrelated
(`E[ℓ_j ℓ_l] = 0` for `j ≠ l`). Then:
1. `E[ℓ] = c_center` (vanishing when `c_center = 0`, i.e., centerless DLA);
2. `Var[ℓ] = ∑_j P_{g_j}(ρ) P_{g_j}(O) / dim(g_j)` (Eq. 9). -/
theorem theorem1_reductive_dla_mean_and_var {Θ : Type*} [Fintype Θ] {k : ℕ}
    (μ : FinDist Θ) (cCenter : ℝ) (comp : Fin k → Θ → ℝ)
    (Pρ PO dimG : Fin k → ℝ)
    (hmean0 : ∀ j, μ.expect (comp j) = 0)
    (hvar_j : ∀ j, μ.expect (fun θ => (comp j θ) ^ 2) = Pρ j * PO j / dimG j)
    (hcross : ∀ j l, j ≠ l → μ.expect (fun θ => comp j θ * comp l θ) = 0) :
    let loss : Θ → ℝ := fun θ => cCenter + ∑ j : Fin k, comp j θ
    μ.expect loss = cCenter ∧
    μ.expect (fun θ => (loss θ - μ.expect loss) ^ 2) =
      ∑ j : Fin k, Pρ j * PO j / dimG j := by
  intro loss
  have hsum_mean : μ.expect (fun θ => ∑ j : Fin k, comp j θ) = 0 := by
    unfold expect
    have hswap :
        ∑ θ : Θ, μ.prob θ * ∑ j : Fin k, comp j θ =
          ∑ j : Fin k, μ.expect (comp j) := by
      unfold expect
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    simp [hmean0]
  have hE : μ.expect loss = cCenter := by
    dsimp [loss]
    unfold expect at hsum_mean ⊢
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, μ.sum_one, one_mul, hsum_mean, add_zero]
  refine ⟨hE, ?_⟩
  rw [hE]
  have hsub (θ : Θ) : (loss θ - cCenter) ^ 2 = (∑ j : Fin k, comp j θ) ^ 2 := by
    dsimp [loss]; ring
  simp_rw [hsub]
  unfold expect
  have hexp :
      ∑ θ : Θ, μ.prob θ * (∑ j : Fin k, comp j θ) ^ 2 =
        ∑ j : Fin k, ∑ l : Fin k, μ.expect (fun θ => comp j θ * comp l θ) := by
    unfold expect
    have hsq (θ : Θ) :
        μ.prob θ * (∑ j : Fin k, comp j θ) ^ 2 =
          ∑ j : Fin k, ∑ l : Fin k, μ.prob θ * (comp j θ * comp l θ) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hexp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simpa [sq] using hvar_j j
  · intro l _ hlj; exact hcross j l (Ne.symm hlj)
  · intro h; exact absurd (Finset.mem_univ j) h

/-! ## Corollary 1: Three sources of barren plateaus (Eq. 65) -/

/-- **Corollary 1 (Eq. 65)**:
For a simple DLA with exact variance `Var = P_g(ρ) P_g(O) / dim(g)` satisfying `0 ≤ P_g(ρ) ≤ 1`,
`0 ≤ P_g(O) ≤ 2^n`, and `1 ≤ dim(g)`:
1. (Expressiveness) If `dim(g) ≥ c₀ * b^n` with `c₀ > 0`, `b > 2`, then
   `Var ≤ (1 / c₀) * (b / 2)^(-n)`;
2. (Initial-state generalized entanglement) If `P_g(ρ) ≤ (1 / c₀) * b^(-n)` with `c₀ > 0`, `b > 2`,
   then `Var ≤ (1 / c₀) * (b / 2)^(-n)`;
3. (Observable generalized nonlocality) If `P_g(O) ≤ (1 / c₀) * b^(-n)` with `c₀ > 0`, `b > 2`,
   then `Var ≤ (1 / c₀) * b^(-n)`. -/
theorem corollary1_three_bp_sources (n : ℕ) {Pρ PO dimG c₀ b : ℝ}
    (hPρ0 : 0 ≤ Pρ) (hPρ1 : Pρ ≤ 1)
    (hPO0 : 0 ≤ PO) (hPO_ub : PO ≤ (2 : ℝ) ^ n)
    (hdim : 1 ≤ dimG) (hc₀ : 0 < c₀) (hb : 2 < b) :
    (c₀ * b ^ n ≤ dimG → Pρ * PO / dimG ≤ (1 / c₀) * ((b / 2) ^ n)⁻¹) ∧
    (Pρ ≤ (1 / c₀) * (b ^ n)⁻¹ → Pρ * PO / dimG ≤ (1 / c₀) * ((b / 2) ^ n)⁻¹) ∧
    (PO ≤ (1 / c₀) * (b ^ n)⁻¹ → Pρ * PO / dimG ≤ (1 / c₀) * (b ^ n)⁻¹) := by
  have hb0 : 0 < b := by linarith
  have hbn : 0 < b ^ n := pow_pos hb0 n
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdim0 : 0 < dimG := by linarith
  have hratio : (2 : ℝ) ^ n / b ^ n = ((b / 2) ^ n)⁻¹ := by
    rw [div_pow, inv_div]
  refine ⟨?_, ?_, ?_⟩
  · intro hbig
    have hnum : Pρ * PO ≤ (2 : ℝ) ^ n := by nlinarith
    have hden : 0 < c₀ * b ^ n := mul_pos hc₀ hbn
    calc Pρ * PO / dimG
        ≤ (2 : ℝ) ^ n / dimG := div_le_div_of_nonneg_right hnum (le_of_lt hdim0)
      _ ≤ (2 : ℝ) ^ n / (c₀ * b ^ n) := div_le_div_of_nonneg_left (le_of_lt h2n) hden hbig
      _ = (1 / c₀) * ((2 : ℝ) ^ n / b ^ n) := by ring
      _ = (1 / c₀) * ((b / 2) ^ n)⁻¹ := by rw [hratio]
  · intro hsmall
    have h1 : Pρ * PO ≤ ((1 / c₀) * (b ^ n)⁻¹) * (2 : ℝ) ^ n :=
      mul_le_mul hsmall hPO_ub hPO0 (by positivity)
    calc Pρ * PO / dimG
        ≤ Pρ * PO / 1 := div_le_div_of_nonneg_left (mul_nonneg hPρ0 hPO0) (by norm_num) hdim
      _ = Pρ * PO := div_one _
      _ ≤ ((1 / c₀) * (b ^ n)⁻¹) * (2 : ℝ) ^ n := h1
      _ = (1 / c₀) * ((2 : ℝ) ^ n / b ^ n) := by ring
      _ = (1 / c₀) * ((b / 2) ^ n)⁻¹ := by rw [hratio]
  · intro hsmall
    have h1 : Pρ * PO ≤ 1 * ((1 / c₀) * (b ^ n)⁻¹) :=
      mul_le_mul hPρ1 hsmall hPO0 (by norm_num)
    calc Pρ * PO / dimG
        ≤ Pρ * PO / 1 := div_le_div_of_nonneg_left (mul_nonneg hPρ0 hPO0) (by norm_num) hdim
      _ = Pρ * PO := div_one _
      _ ≤ (1 / c₀) * (b ^ n)⁻¹ := by simpa using h1

/-! ## Theorem 3: Approximate `G`-design variance convergence (Eqs. 87–91) -/

/-- **Theorem 3 (Eqs. 87–91)**:
Given finite-depth and Haar-`G` first and second moments `m1L, m2L, m1G, m2G` satisfying
`|m2L - m2G| ≤ A2 * normO^2`, `|m1L - m1G| ≤ A1 * normO`, and `|m1L + m1G| ≤ 2 * normO`
(`normO ≥ 0`), the variance deviation satisfies:
`|(m2L - m1L^2) - (m2G - m1G^2)| ≤ (A2 + 2 * A1) * normO^2`.
In particular, for an `ε`-approximate `G` 2-design (`A1 ≤ ε`, `A2 ≤ ε`), the variance error is
at most `3 * ε * normO^2`. -/
theorem theorem3_approx_design_variance_diff {m1L m2L m1G m2G A1 A2 normO : ℝ}
    (hnorm : 0 ≤ normO)
    (h2 : |m2L - m2G| ≤ A2 * normO ^ 2)
    (h1diff : |m1L - m1G| ≤ A1 * normO)
    (h1sum : |m1L + m1G| ≤ 2 * normO) :
    |(m2L - m1L ^ 2) - (m2G - m1G ^ 2)| ≤ (A2 + 2 * A1) * normO ^ 2 := by
  have hsplit :
      (m2L - m1L ^ 2) - (m2G - m1G ^ 2) =
        (m2L - m2G) - (m1L + m1G) * (m1L - m1G) := by ring
  rw [hsplit]
  have htri :
      |(m2L - m2G) - (m1L + m1G) * (m1L - m1G)| ≤
        |m2L - m2G| + |(m1L + m1G) * (m1L - m1G)| := abs_sub _ _
  have hprod :
      |(m1L + m1G) * (m1L - m1G)| ≤ (2 * normO) * (A1 * normO) := by
    rw [abs_mul]
    exact mul_le_mul h1sum h1diff (abs_nonneg _) (by positivity)
  linarith

end QatlibQuantumMachineLearning.Papers.LieBarren23
