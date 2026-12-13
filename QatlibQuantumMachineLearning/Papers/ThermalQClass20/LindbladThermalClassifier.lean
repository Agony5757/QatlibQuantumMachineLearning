module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# A Thermal Quantum Classifier (`ThermalQClass20`):
# Multi-Bath Lindblad Steady State, Virtual-Temperature Convexity, Linear Half-Space Separation, Quantitative High-Temperature Arithmetic-Mean Limit, and Finite-Temperature Discrepancy

Formalization of the mathematical and open-system classification results of:
* Ufuk Korkmaz, Deniz Türkpençe, Tahir Çetin Akıncı, and Serhat Şeker,
  "A thermal quantum classifier",
  arXiv:1905.00293v2 (2020).

Covers:
* **Section 3 Eqs. (10)–(11) & Appendix A Eqs. (21)–(23) (pp. 6–7, 15–16)**:
  - Two-level spin-1/2 Lindblad master equation coupled to `N` thermal reservoirs with rates `Γ_i > 0`
    and Bose-Einstein occupation numbers `n̄_i > 0`:
    `ρ̇ = -(i ω / 2)[σ_z, ρ] + ∑_i (Γ_i / 2) ((n̄_i + 1) D[σ_-](ρ) + n̄_i D[σ_+](ρ))`.
  - Exact trace preservation (`Tr(thermalGen ω Γ nbar ρ) = 0` for all `ρ`).
  - Exact unique steady-state density matrix `ρ_ss = diag(p_e, p_g)` solving `thermalGen ω Γ nbar ρ_ss = 0`,
    with `p_e > 0`, `p_g > 0`, `p_e + p_g = 1`, exact population ratio Eq. (11) & Eq. (23):
    `p_g / p_e = (∑_i (n̄_i + 1) Γ_i) / (∑_i n̄_i Γ_i) = 1 + (∑_i Γ_i) / (∑_i n̄_i Γ_i) > 1`,
    and uniqueness of the stationary population ratio & vanishing off-diagonal coherences for any
    stationary state `thermalGen ω Γ nbar ρ = 0`.
* **Section 2–3 Eqs. (7), (9) & Section 3.1 (pp. 5–9)**:
  - Bose-Einstein occupation `boseOcc ω T = (exp(ω / T) - 1)⁻¹` (units `ℏ = k_B = 1`) is positive
    and strictly increasing on `T > 0`, with exact inverse `T(n̄) = ω / log(1 + 1/n̄)`.
  - Steady-state virtual temperature `T_S = ω / log(p_g / p_e)` is strictly positive, reproduces
    `T_S = T₀` when all baths share temperature `T₀`, satisfies the exact convex-envelope sandwich
    `T_min ≤ T_S ≤ T_max` whenever `0 < T_min ≤ T_i ≤ T_max`, and implements an exact linear
    half-space classifier in coupling-rate space `Γ`:
    `T_S ≥ τ ↔ ∑_i Γ_i (boseOcc ω T_i - boseOcc ω τ) ≥ 0`.
* **Section 3 Eq. (12) & Appendix A Eqs. (24)–(29) (pp. 7, 16)**:
  - **Quantitative high-temperature arithmetic-mean convergence**: for equal couplings `Γ_i = Γ > 0`
    and `N ≥ 1` baths with `0 < ω < T_i` for all `i`, the steady-state virtual temperature obeys the
    exact non-asymptotic bound `T̄_N - ω ≤ T_S < T̄_N + ω` (i.e. `|T_S - T̄_N| ≤ ω`), where
    `T̄_N = (1/N) ∑_i T_i`, yielding Eq. (12) `(T_S)_ss → T̄_N` as `ω → 0⁺` (`T_i / ω → ∞`).
  - **Finite-temperature boundary witness**: at `ω = 1`, `N = 2`, `Γ₁ = Γ₂ = 1`, `T₁ = 1 / log 2`,
    `T₂ = 1 / log 4`, the exact steady-state temperature `T_S = 1 / log(5/2)` strictly exceeds the
    arithmetic mean `T̄_2 = 3 / (4 log 2)` (equivalent to `2⁴ = 16 > 125/8 = (5/2)³`), proving that
    Eq. (12) is strictly an asymptotic high-temperature limit rather than a finite-temperature identity.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ThermalQClass20

open scoped BigOperators Matrix

/-! ## Section 1: Two-Level Spin-1/2 Lindblad Generator & Steady State (Eqs. (10)–(11), (21)–(23)) -/

/-- Spin-1/2 Pauli `σ_z = |e⟩⟨e| - |g⟩⟨g|` (index `0 = |e⟩`, `1 = |g⟩`). -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Lowering jump operator `σ_- = |g⟩⟨e|` (Appendix A, p. 15). -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Raising jump operator `σ_+ = |e⟩⟨g|` (Appendix A, p. 15). -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Lindblad dissipator `D[L](ρ) = 2 L ρ L† - L† L ρ - ρ L† L` (Appendix A Eq. (21)). -/
def lindbladDiss (L ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ) • (L * ρ * Lᴴ) - Lᴴ * L * ρ - ρ * (Lᴴ * L)

/-- Multi-reservoir Lindblad master-equation generator Eqs. (10), (21) (`ℏ = 1`). -/
noncomputable def thermalGen {N : ℕ} (ω : ℝ) (Γ nbar : Fin N → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I * ((ω / 2 : ℝ) : ℂ)) • (sigmaZ * ρ - ρ * sigmaZ) +
    ∑ i : Fin N, (((Γ i / 2 : ℝ) : ℂ) •
      (((nbar i + 1 : ℝ) : ℂ) • lindbladDiss sigmaMinus ρ +
       ((nbar i : ℝ) : ℂ) • lindbladDiss sigmaPlus ρ))

/-- Stationary diagonal density matrix `ρ_ss = diag(p_e, p_g)` solving Eqs. (10)–(11). -/
noncomputable def steadyStateRho {N : ℕ} (Γ nbar : Fin N → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let sG := ∑ i : Fin N, Γ i
  let sN := ∑ i : Fin N, Γ i * nbar i
  let pe : ℝ := sN / (sG + 2 * sN)
  let pg : ℝ := (sG + sN) / (sG + 2 * sN)
  !![(pe : ℂ), 0; 0, (pg : ℂ)]

/-- Bose-Einstein thermal occupation `n̄(ω, T) = (exp(ω / T) - 1)⁻¹` (Eq. (7), `ℏ = k_B = 1`). -/
noncomputable def boseOcc (ω T : ℝ) : ℝ := (Real.exp (ω / T) - 1)⁻¹

/-- Effective steady-state virtual temperature Eq. (9) + Eq. (11) (`ℏ = k_B = 1`). -/
noncomputable def steadyVirtualTemp {N : ℕ} (ω : ℝ) (Γ T : Fin N → ℝ) : ℝ :=
  ω / Real.log (1 + (∑ i : Fin N, Γ i) / (∑ i : Fin N, Γ i * boseOcc ω (T i)))

/-- **Eqs. (10)–(11) & Appendix A Eqs. (21)–(23): Lindblad Trace Preservation, Exact Steady State,
and Unique Stationary Population Ratio.**
For any `N ≥ 1`, `ω : ℝ`, positive relaxation rates `Γ_i > 0`, and positive bath occupations `n̄_i > 0`:
(i) `Tr(thermalGen ω Γ nbar ρ) = 0` for every `2 × 2` matrix `ρ`;
(ii) `ρ_ss = steadyStateRho Γ nbar` has `p_e > 0`, `p_g > 0`, `p_e + p_g = 1`, solves
     `thermalGen ω Γ nbar ρ_ss = 0`, and achieves the exact population ratio Eq. (11) & Eq. (23):
     `p_g / p_e = (∑_i (n̄_i + 1) Γ_i) / (∑_i n̄_i Γ_i) = 1 + (∑_i Γ_i) / (∑_i n̄_i Γ_i) > 1`;
(iii) Uniqueness: any stationary matrix `ρ` with `thermalGen ω Γ nbar ρ = 0` has vanishing
      off-diagonal coherences (`ρ 0 1 = 0`, `ρ 1 0 = 0`) and satisfies
      `(∑_i n̄_i Γ_i) * ρ 1 1 = (∑_i (n̄_i + 1) Γ_i) * ρ 0 0`. -/
theorem eq10_eq11_eq23_lindblad_steady_state_and_population_ratio
    {N : ℕ} (hN : 0 < N) (ω : ℝ) (Γ nbar : Fin N → ℝ)
    (hΓ : ∀ i, 0 < Γ i) (hn : ∀ i, 0 < nbar i) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    let sG := ∑ i : Fin N, Γ i
    let sN := ∑ i : Fin N, Γ i * nbar i
    let pe := sN / (sG + 2 * sN)
    let pg := (sG + sN) / (sG + 2 * sN)
    Matrix.trace (thermalGen ω Γ nbar ρ) = 0 ∧
    (0 < pe ∧ 0 < pg ∧ pe + pg = 1) ∧
    thermalGen ω Γ nbar (steadyStateRho Γ nbar) = 0 ∧
    (pg / pe = (∑ i : Fin N, (nbar i + 1) * Γ i) / (∑ i : Fin N, nbar i * Γ i) ∧
     pg / pe = 1 + sG / sN ∧
     1 < pg / pe) ∧
    (thermalGen ω Γ nbar ρ = 0 →
      ρ 0 1 = 0 ∧ ρ 1 0 = 0 ∧
      ((sN : ℂ) * ρ 1 1 = ((sG + sN : ℝ) : ℂ) * ρ 0 0)) := by
  dsimp only
  have hneU : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  set sG : ℝ := ∑ i : Fin N, Γ i
  set sN : ℝ := ∑ i : Fin N, Γ i * nbar i
  have hsG : 0 < sG := Finset.sum_pos (fun i _ => hΓ i) hneU
  have hsN : 0 < sN := Finset.sum_pos (fun i _ => mul_pos (hΓ i) (hn i)) hneU
  have hden : 0 < sG + 2 * sN := by linarith
  have hsum_cast1 : (∑ i : Fin N, ((Γ i : ℂ) * (nbar i : ℂ))) = (sN : ℂ) := by
    dsimp only [sN]; push_cast; rfl
  have hsum_cast2 : (∑ i : Fin N, (Γ i : ℂ)) = (sG : ℂ) := by
    dsimp only [sG]; push_cast; rfl
  -- Explicit entry formulas for `thermalGen ω Γ nbar M` for ANY 2×2 matrix `M`.
  have hentry : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      thermalGen ω Γ nbar M 0 0 =
        ((sN : ℂ) * M 1 1 - ((sG + sN : ℝ) : ℂ) * M 0 0) ∧
      thermalGen ω Γ nbar M 1 1 =
        (((sG + sN : ℝ) : ℂ) * M 0 0 - (sN : ℂ) * M 1 1) ∧
      thermalGen ω Γ nbar M 0 1 =
        (-Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) * M 0 1 ∧
      thermalGen ω Γ nbar M 1 0 =
        (Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) * M 1 0 := by
    intro M
    have hDm : lindbladDiss sigmaMinus M = !![-(2 : ℂ) * M 0 0, -M 0 1; -M 1 0, (2 : ℂ) * M 0 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [lindbladDiss, sigmaMinus, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_zero, Fin.mk_one, Fin.isValue,
          smul_eq_mul, star_zero, star_one] <;> ring
    have hDp : lindbladDiss sigmaPlus M = !![(2 : ℂ) * M 1 1, -M 0 1; -M 1 0, -(2 : ℂ) * M 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [lindbladDiss, sigmaPlus, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_zero, Fin.mk_one, Fin.isValue,
          smul_eq_mul, star_zero, star_one] <;> ring
    have hCz : sigmaZ * M - M * sigmaZ = !![(0 : ℂ), (2 : ℂ) * M 0 1; -(2 : ℂ) * M 1 0, (0 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [sigmaZ, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_zero,
          Fin.mk_one, Fin.isValue] <;> ring
    have h00 : thermalGen ω Γ nbar M 0 0 = (sN : ℂ) * M 1 1 - ((sG + sN : ℝ) : ℂ) * M 0 0 := by
      unfold thermalGen
      rw [hDm, hDp, hCz]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
        Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_add]
      have hterm : ∀ i : Fin N,
          ((Γ i / 2 : ℝ) : ℂ) *
            (((nbar i + 1 : ℝ) : ℂ) * (-(2 : ℂ) * M 0 0) + ((nbar i : ℝ) : ℂ) * ((2 : ℂ) * M 1 1)) =
            (Γ i : ℂ) * (nbar i : ℂ) * M 1 1 - ((Γ i : ℂ) + (Γ i : ℂ) * (nbar i : ℂ)) * M 0 0 := by
        intro i; push_cast; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
        hsum_cast1, hsum_cast2]
      push_cast; ring
    have h11 : thermalGen ω Γ nbar M 1 1 = ((sG + sN : ℝ) : ℂ) * M 0 0 - (sN : ℂ) * M 1 1 := by
      unfold thermalGen
      rw [hDm, hDp, hCz]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, zero_add]
      have hterm : ∀ i : Fin N,
          ((Γ i / 2 : ℝ) : ℂ) *
            (((nbar i + 1 : ℝ) : ℂ) * ((2 : ℂ) * M 0 0) + ((nbar i : ℝ) : ℂ) * (-(2 : ℂ) * M 1 1)) =
            ((Γ i : ℂ) + (Γ i : ℂ) * (nbar i : ℂ)) * M 0 0 - (Γ i : ℂ) * (nbar i : ℂ) * M 1 1 := by
        intro i; push_cast; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
        hsum_cast1, hsum_cast2]
      push_cast; ring
    have h01 : thermalGen ω Γ nbar M 0 1 =
        (-Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) * M 0 1 := by
      unfold thermalGen
      rw [hDm, hDp, hCz]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      have hterm : ∀ i : Fin N,
          ((Γ i / 2 : ℝ) : ℂ) *
            (((nbar i + 1 : ℝ) : ℂ) * -M 0 1 + ((nbar i : ℝ) : ℂ) * -M 0 1) =
            -(((Γ i : ℂ) * (1 / 2 : ℂ) + (Γ i : ℂ) * (nbar i : ℂ)) * M 0 1) := by
        intro i; push_cast; ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, hsum_cast1, hsum_cast2]
      push_cast; ring
    have h10 : thermalGen ω Γ nbar M 1 0 =
        (Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) * M 1 0 := by
      unfold thermalGen
      rw [hDm, hDp, hCz]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      have hterm : ∀ i : Fin N,
          ((Γ i / 2 : ℝ) : ℂ) *
            (((nbar i + 1 : ℝ) : ℂ) * -M 1 0 + ((nbar i : ℝ) : ℂ) * -M 1 0) =
            -(((Γ i : ℂ) * (1 / 2 : ℂ) + (Γ i : ℂ) * (nbar i : ℂ)) * M 1 0) := by
        intro i; push_cast; ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, hsum_cast1, hsum_cast2]
      push_cast; ring
    exact ⟨h00, h11, h01, h10⟩
  have htr : Matrix.trace (thermalGen ω Γ nbar ρ) = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, (hentry ρ).1, (hentry ρ).2.1]
    ring
  have hprob : 0 < sN / (sG + 2 * sN) ∧ 0 < (sG + sN) / (sG + 2 * sN) ∧
      sN / (sG + 2 * sN) + (sG + sN) / (sG + 2 * sN) = 1 := by
    refine ⟨div_pos hsN hden, div_pos (by linarith) hden, ?_⟩
    field_simp [ne_of_gt hden]
    ring
  have hss : thermalGen ω Γ nbar (steadyStateRho Γ nbar) = 0 := by
    have ⟨e00, e11, e01, e10⟩ := hentry (steadyStateRho Γ nbar)
    ext i j
    fin_cases i <;> fin_cases j
    · change thermalGen ω Γ nbar (steadyStateRho Γ nbar) 0 0 = 0
      rw [e00]
      simp only [steadyStateRho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hdenC : ((sG + 2 * sN : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hden
      change (sN : ℂ) * (((sG + sN) / (sG + 2 * sN) : ℝ) : ℂ) -
        ((sG + sN : ℝ) : ℂ) * ((sN / (sG + 2 * sN) : ℝ) : ℂ) = 0
      push_cast
      field_simp [hdenC]
      ring
    · change thermalGen ω Γ nbar (steadyStateRho Γ nbar) 0 1 = 0
      rw [e01]; simp [steadyStateRho]
    · change thermalGen ω Γ nbar (steadyStateRho Γ nbar) 1 0 = 0
      rw [e10]; simp [steadyStateRho]
    · change thermalGen ω Γ nbar (steadyStateRho Γ nbar) 1 1 = 0
      rw [e11]
      simp only [steadyStateRho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hdenC : ((sG + 2 * sN : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hden
      change ((sG + sN : ℝ) : ℂ) * ((sN / (sG + 2 * sN) : ℝ) : ℂ) -
        (sN : ℂ) * (((sG + sN) / (sG + 2 * sN) : ℝ) : ℂ) = 0
      push_cast
      field_simp [hdenC]
      ring
  have hratio : ((sG + sN) / (sG + 2 * sN)) / (sN / (sG + 2 * sN)) =
      (∑ i : Fin N, (nbar i + 1) * Γ i) / (∑ i : Fin N, nbar i * Γ i) ∧
      ((sG + sN) / (sG + 2 * sN)) / (sN / (sG + 2 * sN)) = 1 + sG / sN ∧
      1 < ((sG + sN) / (sG + 2 * sN)) / (sN / (sG + 2 * sN)) := by
    have hnum : (∑ i : Fin N, (nbar i + 1) * Γ i) = sG + sN := by
      have : ∀ i : Fin N, (nbar i + 1) * Γ i = Γ i + Γ i * nbar i := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib]
      rfl
    have hden' : (∑ i : Fin N, nbar i * Γ i) = sN := by
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hmain : ((sG + sN) / (sG + 2 * sN)) / (sN / (sG + 2 * sN)) = (sG + sN) / sN := by
      field_simp [ne_of_gt hden, ne_of_gt hsN]
    refine ⟨by rw [hmain, hnum, hden'], ?_, ?_⟩
    · rw [hmain]; field_simp [ne_of_gt hsN]; ring
    · rw [hmain, one_lt_div hsN]; linarith
  refine ⟨htr, hprob, hss, hratio, ?_⟩
  intro hzero
  have ⟨e00, _, e01, e10⟩ := hentry ρ
  have h00z : (sN : ℂ) * ρ 1 1 - ((sG + sN : ℝ) : ℂ) * ρ 0 0 = 0 := by
    rw [← e00, hzero]; rfl
  have h01z : (-Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) * ρ 0 1 = 0 := by
    rw [← e01, hzero]; rfl
  have h10z : (Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) * ρ 1 0 = 0 := by
    rw [← e10, hzero]; rfl
  have hne01 : (-Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    linarith
  have hne10 : (Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    linarith
  exact ⟨(mul_eq_zero.mp h01z).resolve_left hne01,
    (mul_eq_zero.mp h10z).resolve_left hne10,
    sub_eq_zero.mp h00z⟩

/-! ## Section 2: Virtual-Temperature Convexity & Linear Half-Space Classifier (Eqs. (7), (9)) -/

private lemma boseOcc_pos {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) : 0 < boseOcc ω T := by
  unfold boseOcc
  have h1 : 1 < Real.exp (ω / T) := Real.one_lt_exp_iff.mpr (div_pos hω hT)
  exact inv_pos.mpr (sub_pos.mpr h1)

private lemma boseOcc_strictMono {ω T₁ T₂ : ℝ} (hω : 0 < ω) (hT₁ : 0 < T₁) (h12 : T₁ < T₂) :
    boseOcc ω T₁ < boseOcc ω T₂ := by
  unfold boseOcc
  have hT₂ : 0 < T₂ := lt_trans hT₁ h12
  have hdiv : ω / T₂ < ω / T₁ := div_lt_div_of_pos_left hω hT₁ h12
  have hexp : Real.exp (ω / T₂) < Real.exp (ω / T₁) := Real.exp_lt_exp.mpr hdiv
  have hpos : 0 < Real.exp (ω / T₂) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hω hT₂))
  exact inv_strictAnti₀ hpos (by linarith)

private lemma boseOcc_mono {ω T₁ T₂ : ℝ} (hω : 0 < ω) (hT₁ : 0 < T₁) (h12 : T₁ ≤ T₂) :
    boseOcc ω T₁ ≤ boseOcc ω T₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (boseOcc_strictMono hω hT₁ hlt)

private lemma virtualTemp_inv_boseOcc {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    ω / Real.log (1 + 1 / boseOcc ω T) = T := by
  unfold boseOcc
  rw [one_div, inv_inv]
  have heq : 1 + (Real.exp (ω / T) - 1) = Real.exp (ω / T) := by ring
  rw [heq, Real.log_exp]
  field_simp [ne_of_gt hω, ne_of_gt hT]

/-- **Eqs. (7), (9) & Section 3.1 (pp. 5–9): Virtual-Temperature Convexity and Linear Half-Space Separation.**
For `N ≥ 1`, `ω > 0`, `Γ_i > 0`, and bath temperatures `T_i > 0`:
(i) Equal-temperature thermalization: if `∀ i, T i = T₀` (`T₀ > 0`), then `steadyVirtualTemp ω Γ T = T₀`;
(ii) Temperature sandwich: if `0 < T_min ≤ T i ≤ T_max` for all `i`, then
     `T_min ≤ steadyVirtualTemp ω Γ T ≤ T_max` (in particular `0 < steadyVirtualTemp ω Γ T`);
(iii) Exact linear half-space decision boundary in coupling-rate space `Γ`: for every threshold `τ > 0`,
      `τ ≤ steadyVirtualTemp ω Γ T ↔ 0 ≤ ∑ i, Γ i * (boseOcc ω (T i) - boseOcc ω τ)`! -/
theorem eq7_eq9_virtual_temperature_convexity_and_linear_classifier
    {N : ℕ} (hN : 0 < N) (ω : ℝ) (hω : 0 < ω) (Γ T : Fin N → ℝ)
    (hΓ : ∀ i, 0 < Γ i) (hT : ∀ i, 0 < T i)
    (Tmin Tmax τ : ℝ) (hTmin : 0 < Tmin) (hτ : 0 < τ)
    (hlo : ∀ i, Tmin ≤ T i) (hhi : ∀ i, T i ≤ Tmax) :
    ((∀ i, T i = Tmin) → steadyVirtualTemp ω Γ T = Tmin) ∧
    (Tmin ≤ steadyVirtualTemp ω Γ T ∧ steadyVirtualTemp ω Γ T ≤ Tmax) ∧
    (τ ≤ steadyVirtualTemp ω Γ T ↔
      0 ≤ ∑ i : Fin N, Γ i * (boseOcc ω (T i) - boseOcc ω τ)) := by
  have hneU : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  set sG : ℝ := ∑ i : Fin N, Γ i
  set sN : ℝ := ∑ i : Fin N, Γ i * boseOcc ω (T i)
  have hsG : 0 < sG := Finset.sum_pos (fun i _ => hΓ i) hneU
  have hsN : 0 < sN := Finset.sum_pos (fun i _ => mul_pos (hΓ i) (boseOcc_pos hω (hT i))) hneU
  have hlog_pos : 0 < Real.log (1 + sG / sN) :=
    Real.log_pos (by have := div_pos hsG hsN; linarith)
  have hTmax_pos : 0 < Tmax := lt_of_lt_of_le hTmin (le_trans (hlo ⟨0, hN⟩) (hhi ⟨0, hN⟩))
  -- Equivalence `t ≤ steadyVirtualTemp ω Γ T ↔ boseOcc ω t ≤ sN / sG` for any `t > 0`.
  have hiff_le : ∀ t : ℝ, 0 < t →
      (t ≤ steadyVirtualTemp ω Γ T ↔ boseOcc ω t ≤ sN / sG) := by
    intro t ht
    have hbt_pos : 0 < boseOcc ω t := boseOcc_pos hω ht
    have hlog_t : Real.log (1 + 1 / boseOcc ω t) = ω / t := by
      unfold boseOcc
      rw [one_div, inv_inv, show 1 + (Real.exp (ω / t) - 1) = Real.exp (ω / t) by ring, Real.log_exp]
    unfold steadyVirtualTemp
    change t ≤ ω / Real.log (1 + sG / sN) ↔ boseOcc ω t ≤ sN / sG
    rw [le_div_iff₀ hlog_pos]
    have hstep1 : t * Real.log (1 + sG / sN) ≤ ω ↔ Real.log (1 + sG / sN) ≤ ω / t := by
      rw [le_div_iff₀ ht, mul_comm]
    rw [hstep1, ← hlog_t]
    rw [Real.log_le_log_iff (by have := div_pos hsG hsN; linarith)
      (by have := div_pos one_pos hbt_pos; linarith)]
    constructor
    · intro h
      have h1 : sG / sN ≤ 1 / boseOcc ω t := by linarith
      rw [div_le_div_iff₀ hsN hbt_pos] at h1
      rw [le_div_iff₀ hsG]
      linarith
    · intro h
      have h1 : boseOcc ω t * sG ≤ sN := (le_div_iff₀ hsG).mp h
      have h2 : sG / sN ≤ 1 / boseOcc ω t := by
        rw [div_le_div_iff₀ hsN hbt_pos]; linarith
      linarith
  have hiff_ge : ∀ t : ℝ, 0 < t →
      (steadyVirtualTemp ω Γ T ≤ t ↔ sN / sG ≤ boseOcc ω t) := by
    intro t ht
    have hbt_pos : 0 < boseOcc ω t := boseOcc_pos hω ht
    have hlog_t : Real.log (1 + 1 / boseOcc ω t) = ω / t := by
      unfold boseOcc
      rw [one_div, inv_inv, show 1 + (Real.exp (ω / t) - 1) = Real.exp (ω / t) by ring, Real.log_exp]
    unfold steadyVirtualTemp
    change ω / Real.log (1 + sG / sN) ≤ t ↔ sN / sG ≤ boseOcc ω t
    rw [div_le_iff₀ hlog_pos]
    have hstep1 : ω ≤ t * Real.log (1 + sG / sN) ↔ ω / t ≤ Real.log (1 + sG / sN) := by
      rw [div_le_iff₀ ht, mul_comm]
    rw [hstep1, ← hlog_t]
    rw [Real.log_le_log_iff (by have := div_pos one_pos hbt_pos; linarith)
      (by have := div_pos hsG hsN; linarith)]
    constructor
    · intro h
      have h1 : 1 / boseOcc ω t ≤ sG / sN := by linarith
      rw [div_le_div_iff₀ hbt_pos hsN] at h1
      rw [div_le_iff₀ hsG]
      linarith
    · intro h
      have h1 : sN ≤ boseOcc ω t * sG := (div_le_iff₀ hsG).mp h
      have h2 : 1 / boseOcc ω t ≤ sG / sN := by
        rw [div_le_div_iff₀ hbt_pos hsN]; linarith
      linarith
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro heq
    have hsN_eq : sN = sG * boseOcc ω Tmin := by
      dsimp only [sN, sG]
      simp_rw [heq, ← Finset.sum_mul]
    unfold steadyVirtualTemp
    change ω / Real.log (1 + sG / sN) = Tmin
    rw [hsN_eq]
    have hrat : sG / (sG * boseOcc ω Tmin) = 1 / boseOcc ω Tmin := by
      field_simp [ne_of_gt hsG, ne_of_gt (boseOcc_pos hω hTmin)]
    rw [hrat]
    exact virtualTemp_inv_boseOcc hω hTmin
  · rw [hiff_le Tmin hTmin, le_div_iff₀ hsG]
    calc boseOcc ω Tmin * sG = ∑ i : Fin N, Γ i * boseOcc ω Tmin := by
          dsimp only [sG]; rw [mul_comm, Finset.sum_mul]
      _ ≤ ∑ i : Fin N, Γ i * boseOcc ω (T i) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (boseOcc_mono hω hTmin (hlo i)) (le_of_lt (hΓ i))
  · rw [hiff_ge Tmax hTmax_pos, div_le_iff₀ hsG]
    calc ∑ i : Fin N, Γ i * boseOcc ω (T i)
        ≤ ∑ i : Fin N, Γ i * boseOcc ω Tmax :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (boseOcc_mono hω (hT i) (hhi i)) (le_of_lt (hΓ i))
      _ = boseOcc ω Tmax * sG := by dsimp only [sG]; rw [mul_comm, Finset.sum_mul]
  · rw [hiff_le τ hτ, le_div_iff₀ hsG]
    have hlin : (∑ i : Fin N, Γ i * (boseOcc ω (T i) - boseOcc ω τ)) =
        sN - boseOcc ω τ * sG := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm sG]
    rw [hlin]
    constructor <;> intro h <;> linarith

/-! ## Section 3: Quantitative High-Temperature Arithmetic-Mean Limit (Eq. (12), Eqs. (24)–(29)) & Finite-Temperature Witness -/

/-- **Eq. (12) & Appendix A Eqs. (24)–(29): Non-Asymptotic High-Temperature Arithmetic-Mean Bound
and Finite-Temperature Discrepancy Witness.**
(i) **Quantitative Eq. (12) bound**: For ANY `N ≥ 1`, equal coupling rates `Γ_i = Γ > 0`, bath
    temperatures `T_i > 0`, and frequency `0 < ω` satisfying `ω < T_i` for every `i`, the exact
    steady-state virtual temperature `T_S` and the arithmetic mean `T̄_N = (1/N) ∑_i T_i` satisfy:
      `T̄_N - ω ≤ steadyVirtualTemp ω (fun _ => Γ) T ∧ steadyVirtualTemp ω (fun _ => Γ) T < T̄_N + ω`,
    hence `|steadyVirtualTemp ω (fun _ => Γ) T - T̄_N| ≤ ω` (proving Eq. (12) `T_S → T̄_N` as `ω → 0⁺`);
(ii) **Finite-temperature strict discrepancy**: At `ω = 1`, `N = 2`, `Γ₁ = Γ₂ = 1`,
     `T₁ = 1 / log 2`, `T₂ = 1 / log 4`, the exact steady-state temperature `1 / log(5/2)` strictly
     exceeds the arithmetic mean `(T₁ + T₂) / 2 = 3 / (4 log 2)` (equivalent to `16 > 125/8`),
     showing that Eq. (12) is strictly an asymptotic high-temperature identity rather than exact at
     finite temperature. -/
theorem eq12_eq24_to_eq29_high_temp_limit_and_finite_temp_gap
    {N : ℕ} (hN : 0 < N) (ω Γ : ℝ) (hω : 0 < ω) (hΓ : 0 < Γ)
    (T : Fin N → ℝ) (hωT : ∀ i, ω < T i) :
    let Tbar : ℝ := (∑ i : Fin N, T i) / (N : ℝ)
    let Ts : ℝ := steadyVirtualTemp ω (fun _ => Γ) T
    (Tbar - ω ≤ Ts ∧ Ts < Tbar + ω ∧ |Ts - Tbar| ≤ ω) ∧
    (let T2 : Fin 2 → ℝ := ![1 / Real.log 2, 1 / Real.log 4]
     (T2 0 + T2 1) / 2 < steadyVirtualTemp 1 (fun _ => 1) T2) := by
  dsimp only
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT : ∀ i, 0 < T i := fun i => lt_trans hω (hωT i)
  -- Elementary Bose-Einstein sandwich for `0 < x < 1`: `1/x - 1 ≤ (exp x - 1)⁻¹ < 1/x`.
  have hbose_bounds : ∀ i : Fin N, T i / ω - 1 ≤ boseOcc ω (T i) ∧ boseOcc ω (T i) < T i / ω := by
    intro i
    set x := ω / T i
    have hx0 : 0 < x := div_pos hω (hT i)
    have hx1 : x < 1 := (div_lt_one (hT i)).mpr (hωT i)
    have hexp_gt : x < Real.exp x - 1 := by
      have := Real.add_one_lt_exp (ne_of_gt hx0)
      linarith
    have hexp_pos : 0 < Real.exp x - 1 := lt_trans hx0 hexp_gt
    have hub : boseOcc ω (T i) < T i / ω := by
      unfold boseOcc
      have hinv : (Real.exp x - 1)⁻¹ < x⁻¹ := inv_strictAnti₀ hx0 hexp_gt
      have hxinv : x⁻¹ = T i / ω := by dsimp only [x]; rw [inv_div]
      rwa [hxinv] at hinv
    have hlb : T i / ω - 1 ≤ boseOcc ω (T i) := by
      unfold boseOcc
      have h1mx : 1 - x ≤ Real.exp (-x) := by
        have := Real.add_one_le_exp (-x); linarith
      have h1mx_pos : 0 < 1 - x := by linarith
      have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
        rw [le_inv_comm₀ (Real.exp_pos x) h1mx_pos, ← Real.exp_neg]
        exact h1mx
      have hexp_sub_le : Real.exp x - 1 ≤ x / (1 - x) := by
        have h : (1 - x)⁻¹ - 1 = x / (1 - x) := by
          field_simp [ne_of_gt h1mx_pos]; ring
        linarith
      have hinv : (x / (1 - x))⁻¹ ≤ (Real.exp x - 1)⁻¹ :=
        inv_anti₀ hexp_pos hexp_sub_le
      have hsimp : (x / (1 - x))⁻¹ = T i / ω - 1 := by
        dsimp only [x]
        field_simp [ne_of_gt hω, ne_of_gt (hT i), ne_of_gt h1mx_pos]
      rwa [hsimp] at hinv
    exact ⟨hlb, hub⟩
  -- Average occupation `nEff = (1/N) ∑_i boseOcc ω (T i)` satisfies `Tbar / ω - 1 ≤ nEff < Tbar / ω`.
  have hneU : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  set Tbar : ℝ := (∑ i : Fin N, T i) / (N : ℝ)
  set nEff : ℝ := (∑ i : Fin N, boseOcc ω (T i)) / (N : ℝ)
  have hTbar_gt : ω < Tbar := by
    dsimp only [Tbar]
    rw [lt_div_iff₀ hNR]
    have hsum : (N : ℝ) * ω = ∑ _i : Fin N, ω := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, hsum]
    exact Finset.sum_lt_sum_of_nonempty hneU fun i _ => hωT i
  have hnEff_pos : 0 < nEff :=
    div_pos (Finset.sum_pos (fun i _ => boseOcc_pos hω (hT i)) hneU) hNR
  have hsum_div : (∑ i : Fin N, T i / ω) = (∑ i : Fin N, T i) / ω := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hnEff_lb : Tbar / ω - 1 ≤ nEff := by
    dsimp only [nEff, Tbar]
    have hsum : ∑ i : Fin N, (T i / ω - 1) ≤ ∑ i : Fin N, boseOcc ω (T i) :=
      Finset.sum_le_sum fun i _ => (hbose_bounds i).1
    rw [Finset.sum_sub_distrib, hsum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hNR)
    have hlhs : ((∑ i : Fin N, T i) / ω - (N : ℝ)) / (N : ℝ) =
        ((∑ i : Fin N, T i) / (N : ℝ)) / ω - 1 := by
      field_simp [ne_of_gt hω, ne_of_gt hNR]
    linarith
  have hnEff_ub : nEff < Tbar / ω := by
    dsimp only [nEff, Tbar]
    have hsum : ∑ i : Fin N, boseOcc ω (T i) < ∑ i : Fin N, (T i / ω) :=
      Finset.sum_lt_sum_of_nonempty hneU fun i _ => (hbose_bounds i).2
    rw [hsum_div] at hsum
    have hdiv := div_lt_div_of_pos_right hsum hNR
    have hrhs : ((∑ i : Fin N, T i) / ω) / (N : ℝ) = ((∑ i : Fin N, T i) / (N : ℝ)) / ω := by
      field_simp [ne_of_gt hω, ne_of_gt hNR]
    linarith
  -- Cancel equal coupling `Γ` in `steadyVirtualTemp`.
  have hTs_eq : steadyVirtualTemp ω (fun _ => Γ) T = ω / Real.log (1 + 1 / nEff) := by
    unfold steadyVirtualTemp
    have hnum : (∑ _i : Fin N, Γ) = (N : ℝ) * Γ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hden : (∑ i : Fin N, Γ * boseOcc ω (T i)) = Γ * ((N : ℝ) * nEff) := by
      dsimp only [nEff]
      rw [← Finset.mul_sum]
      field_simp [ne_of_gt hNR]
    rw [hnum, hden]
    have hrat : (N : ℝ) * Γ / (Γ * ((N : ℝ) * nEff)) = 1 / nEff := by
      field_simp [ne_of_gt hΓ, ne_of_gt hNR, ne_of_gt hnEff_pos]
    rw [hrat]
  -- Logarithm sandwich: `1 / (nEff + 1) < log(1 + 1 / nEff) ≤ 1 / nEff`.
  have hlog_ub : Real.log (1 + 1 / nEff) ≤ 1 / nEff := by
    have h := Real.log_le_sub_one_of_pos (by have := div_pos one_pos hnEff_pos; linarith : 0 < 1 + 1 / nEff)
    linarith
  have hlog_lb : 1 / (nEff + 1) < Real.log (1 + 1 / nEff) := by
    have hnp : nEff + 1 ≠ 0 := by linarith
    have harg : (1 + 1 / nEff)⁻¹ = nEff / (nEff + 1) := by
      field_simp [ne_of_gt hnEff_pos, hnp]
    have hpos : 0 < nEff / (nEff + 1) := div_pos hnEff_pos (by linarith)
    have hne1 : nEff / (nEff + 1) ≠ 1 := by
      intro h
      have := (div_eq_one_iff_eq hnp).mp h
      linarith
    have hlt := Real.log_lt_sub_one_of_pos hpos hne1
    rw [← harg, Real.log_inv, harg] at hlt
    have hrhs : 1 - nEff / (nEff + 1) = 1 / (nEff + 1) := by
      field_simp [hnp]; ring
    linarith
  have hlog_pos : 0 < Real.log (1 + 1 / nEff) := lt_trans (div_pos one_pos (by linarith)) hlog_lb
  have hTs_lb : Tbar - ω ≤ steadyVirtualTemp ω (fun _ => Γ) T := by
    rw [hTs_eq]
    have h1 : ω * nEff ≤ ω / Real.log (1 + 1 / nEff) := by
      rw [le_div_iff₀ hlog_pos]
      have := mul_le_mul_of_nonneg_left hlog_ub (le_of_lt (mul_pos hω hnEff_pos))
      have hr : ω * nEff * (1 / nEff) = ω := by field_simp [ne_of_gt hnEff_pos]
      linarith
    have h2 : Tbar - ω ≤ ω * nEff := by
      have := mul_le_mul_of_nonneg_left hnEff_lb (le_of_lt hω)
      have hl : ω * (Tbar / ω - 1) = Tbar - ω := by field_simp [ne_of_gt hω]
      linarith
    linarith
  have hTs_ub : steadyVirtualTemp ω (fun _ => Γ) T < Tbar + ω := by
    rw [hTs_eq]
    have hnp : nEff + 1 ≠ 0 := by linarith
    have h1 : ω / Real.log (1 + 1 / nEff) < ω * (nEff + 1) := by
      rw [div_lt_iff₀ hlog_pos]
      have := mul_lt_mul_of_pos_left hlog_lb (mul_pos hω (by linarith : 0 < nEff + 1))
      have hl : ω * (nEff + 1) * (1 / (nEff + 1)) = ω := by
        field_simp [hnp]
      linarith
    have h2 : ω * (nEff + 1) < Tbar + ω := by
      have := mul_lt_mul_of_pos_left hnEff_ub hω
      have hr : ω * (Tbar / ω) = Tbar := by field_simp [ne_of_gt hω]
      linarith
    linarith
  refine ⟨⟨hTs_lb, hTs_ub, abs_le.mpr ⟨by linarith, by linarith⟩⟩, ?_⟩
  -- Part (ii): Explicit finite-temperature strict discrepancy at `T₁ = 1 / log 2`, `T₂ = 1 / log 4`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog4_pos : 0 < Real.log 4 := by rw [hlog4_eq]; linarith
  have hb0 : boseOcc 1 (1 / Real.log 2) = 1 := by
    unfold boseOcc
    rw [one_div_one_div, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hb1 : boseOcc 1 (1 / Real.log 4) = 1 / 3 := by
    unfold boseOcc
    rw [one_div_one_div, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hTs2 : steadyVirtualTemp 1 (fun _ => (1 : ℝ)) ![1 / Real.log 2, 1 / Real.log 4] =
      1 / Real.log (5 / 2 : ℝ) := by
    unfold steadyVirtualTemp
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, hb0, hb1]
    norm_num
  rw [hTs2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hmean2 : (1 / Real.log 2 + 1 / Real.log 4) / 2 = 3 / (4 * Real.log 2) := by
    rw [hlog4_eq]; field_simp [ne_of_gt hlog2_pos]; ring
  rw [hmean2]
  have hlog52_pos : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) hlog52_pos]
  -- Goal: `3 * Real.log (5 / 2) < 1 * (4 * Real.log 2)` ↔ `(5 / 2)^3 < 2^4` (`125 / 8 < 16`).
  have hpow_lt : ((5 / 2 : ℝ) ^ (3 : ℕ)) < ((2 : ℝ) ^ (4 : ℕ)) := by norm_num
  have hlog_lt := Real.log_lt_log (by positivity : (0 : ℝ) < (5 / 2 : ℝ) ^ (3 : ℕ)) hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  linarith

end QatlibQuantumMachineLearning.Papers.ThermalQClass20
