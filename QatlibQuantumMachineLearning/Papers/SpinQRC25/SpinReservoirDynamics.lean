module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# High-Accuracy Temporal Prediction via Experimental Quantum Reservoir Computing in Correlated Spins
# (`SpinQRC25`):
# Lindblad T₁/T₂ Relaxation Superoperator (Eqs. E4–E8), Contractive Fading Memory vs. Unitary
# Distance Preservation (Appendix I), and Ising Time-Multiplexed Heisenberg Spectrum (Eqs. B2–B3)

Formalization of the mathematical and open-system quantum-dynamics results of:
* Yanjun Hou, Juncheng Hua, Ze Wu, Wei Xia, Yuquan Chen, Xiaopeng Li, Zhaokai Li, Xinhua Peng,
  and Jiangfeng Du,
  "High-Accuracy Temporal Prediction via Experimental Quantum Reservoir Computing in Correlated Spins",
  arXiv:2508.12383v2 (2026).

Covers:
* **Appendix E & Appendix I, Eqs. (1), (E4)–(E8) (pp. 2, 13, 18)**:
  - Single-spin Lindblad relaxation superoperator `R[ρ]` with collapse operators
    `L_+ = √((1 - p)/(2 T_1)) σ_+`, `L_- = √((1 + p)/(2 T_1)) σ_-`, `L_z = √(1/(2 T_φ)) σ_z`:
    - Exact trace preservation `Tr(R[ρ]) = 0` for every `2 × 2` matrix `ρ`;
    - Exact thermal equilibrium fixed point `R[ρ_eq] = 0` where `ρ_eq = (1/2) diag(1 + p, 1 - p)`
      (Eq. E7);
    - Exact longitudinal relaxation rate `d(p_z)/dt = -(p_z - p) / T_1` and closed-form solution
      `p_z(t) = p + (p_z(0) - p) exp(-t / T_1)` via `HasDerivAt`;
    - Exact transverse decoherence rate `d(ρ_{01})/dt = -((2 T_1)^{-1} + T_φ^{-1}) ρ_{01}`
      deriving Eq. (E8) `T_2^{-1} = (2 T_1)^{-1} + T_φ^{-1}` directly from the three Lindblad jump
      operators, together with its exact exponential decay solution via `HasDerivAt`;
    - Exponential fading-memory contraction under `n`-step relaxation vs. strict Frobenius-distance
      preservation under pure unitary dynamics `ρ ↦ U ρ Uᴴ` (explaining why `C_STM` vanishes under
      purely unitary evolution in Appendix I, Fig. 12(a)).
* **Appendix B, Eqs. (B1)–(B3) (p. 10)**:
  - Exact Heisenberg-Schrödinger duality for time-multiplexed linear readout:
    `∑_j w_j Tr[Φ_j(ρ) O_j] + b = Tr[ρ (∑_j w_j Φ_j†(O_j))] + b` (Eq. B2).
  - Exact `N`-spin Ising internal Hamiltonian
    `H = ∑_i π ν_i σ_z^{(i)} + ∑_{i < j} (π / 2) J_{ij} σ_z^{(i)} σ_z^{(j)}` transition-frequency
    formula (Eq. B3): for every spectator bitstring `q : Fin (N - 1) → Bool`, the energy difference
    `E(1, q) - E(0, q)` equals `-(2 π ν_0 + π ∑_n (-1)^{q_n} J_{0, n+1})`, yielding the `2^{N-1}`
    Heisenberg coherences `exp(-i ω(q) t)` of `e^{i H t} (|1⟩⟨0|_0 ⊗ I) e^{-i H t}`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.SpinQRC25

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Single-Spin Lindblad Relaxation, Eq. (E8), & Fading Memory Contraction -/

/-- Single-spin raising operator `σ_+ = |1⟩⟨0|` (Eq. E6, p. 13). -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Single-spin lowering operator `σ_- = |0⟩⟨1|` (Eq. E6, p. 13). -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Single-spin Pauli-`Z` matrix `σ_z = diag(1, -1)`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Single-jump Lindblad dissipator `(1/2) (2 L ρ L† - L† L ρ - ρ L† L)`. -/
noncomputable def lindbladTerm (L ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((2 : ℂ) • (L * ρ * Lᴴ) - Lᴴ * L * ρ - ρ * Lᴴ * L)

/-- Single-spin relaxation superoperator `R[ρ]` from Eqs. (E5)–(E6) parameterized by longitudinal
relaxation time `T1`, pure dephasing time `Tphi`, and equilibrium polarization `p ∈ [-1, 1]`. -/
noncomputable def lindbladRelax (T1 Tphi p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let Lp : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt ((1 - p) / (2 * T1)) : ℝ) : ℂ) • sigmaPlus
  let Lm : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt ((1 + p) / (2 * T1)) : ℝ) : ℂ) • sigmaMinus
  let Lz : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt (1 / (2 * Tphi)) : ℝ) : ℂ) • sigmaZ
  lindbladTerm Lp ρ + lindbladTerm Lm ρ + lindbladTerm Lz ρ

/-- Thermal equilibrium density matrix `ρ_eq = (1/2) diag(1 + p, 1 - p)` (Eq. E7, p. 13). -/
noncomputable def rhoEq (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + p) / 2 : ℝ) : ℂ), 0; 0, (((1 - p) / 2 : ℝ) : ℂ)]

/-- Effective transverse decoherence rate `T_2^{-1} = (2 T_1)^{-1} + T_φ^{-1}` (Eq. E8, p. 13). -/
noncomputable def invT2 (T1 Tphi : ℝ) : ℝ := (2 * T1)⁻¹ + Tphi⁻¹

private lemma lindbladTerm_smul_real (c : ℝ) (A ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    lindbladTerm ((c : ℂ) • A) ρ = (((c ^ 2 : ℝ) : ℂ)) • lindbladTerm A ρ := by
  unfold lindbladTerm
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Theorem 1 (Lindblad `T_1`/`T_2` Master Equation, Eq. (E7) Equilibrium, & Eq. (E8) Rate Law)**:
For all `T1 > 0`, `Tphi > 0`, and spin polarization `p ∈ [-1, 1]`:
(i) Exact trace preservation: `Matrix.trace (lindbladRelax T1 Tphi p ρ) = 0` for every `2 × 2` `ρ`;
(ii) Exact equilibrium fixed point (Eq. E7): `lindbladRelax T1 Tphi p (rhoEq p) = 0`;
(iii) Longitudinal relaxation (p. 13): for any trace-1 matrix (`ρ 0 0 + ρ 1 1 = 1`),
      `(lindbladRelax T1 Tphi p ρ) 0 0 - (lindbladRelax T1 Tphi p ρ) 1 1 =
       -((T1⁻¹ : ℝ) : ℂ) * ((ρ 0 0 - ρ 1 1) - (p : ℂ))`;
(iv) Transverse decoherence (deriving Eq. E8): for every `ρ`,
     `(lindbladRelax T1 Tphi p ρ) 0 1 = -((invT2 T1 Tphi : ℝ) : ℂ) * ρ 0 1` and
     `(lindbladRelax T1 Tphi p ρ) 1 0 = -((invT2 T1 Tphi : ℝ) : ℂ) * ρ 1 0`;
(v) Closed-form exponential trajectories via `HasDerivAt`:
    - `p_z(t) = p + (pz0 - p) * exp(-t / T1)` solves `dp_z/dt = -(p_z - p) / T1`;
    - `c(t) = c0 * exp(-t * invT2 T1 Tphi)` solves `dc/dt = -invT2 T1 Tphi * c(t)`. -/
theorem lindblad_relaxation_equilibrium_and_eqE8
    {T1 Tphi p : ℝ} (hT1 : 0 < T1) (hTphi : 0 < Tphi) (hp_lo : -1 ≤ p) (hp_hi : p ≤ 1) :
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (lindbladRelax T1 Tphi p ρ) = 0) ∧
    lindbladRelax T1 Tphi p (rhoEq p) = 0 ∧
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ 0 0 + ρ 1 1 = 1 →
      lindbladRelax T1 Tphi p ρ 0 0 - lindbladRelax T1 Tphi p ρ 1 1 =
        -((T1⁻¹ : ℝ) : ℂ) * ((ρ 0 0 - ρ 1 1) - (p : ℂ))) ∧
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      lindbladRelax T1 Tphi p ρ 0 1 = -((invT2 T1 Tphi : ℝ) : ℂ) * ρ 0 1 ∧
      lindbladRelax T1 Tphi p ρ 1 0 = -((invT2 T1 Tphi : ℝ) : ℂ) * ρ 1 0) ∧
    (∀ (pz0 c0 t : ℝ),
      HasDerivAt (fun s : ℝ => p + (pz0 - p) * Real.exp (-s / T1))
        (-(p + (pz0 - p) * Real.exp (-t / T1) - p) / T1) t ∧
      HasDerivAt (fun s : ℝ => c0 * Real.exp (-s * invT2 T1 Tphi))
        (-invT2 T1 Tphi * (c0 * Real.exp (-t * invT2 T1 Tphi))) t) := by
  have hrelax_eq : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      lindbladRelax T1 Tphi p ρ =
        (((1 - p) / (2 * T1) : ℝ) : ℂ) • lindbladTerm sigmaPlus ρ +
        (((1 + p) / (2 * T1) : ℝ) : ℂ) • lindbladTerm sigmaMinus ρ +
        ((1 / (2 * Tphi) : ℝ) : ℂ) • lindbladTerm sigmaZ ρ := by
    intro ρ
    unfold lindbladRelax
    dsimp only
    rw [lindbladTerm_smul_real, lindbladTerm_smul_real, lindbladTerm_smul_real,
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
      Real.sq_sqrt (div_nonneg (by norm_num) (by linarith))]
  have hentry : ∀ (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      lindbladRelax T1 Tphi p ρ 0 0 =
        (((1 + p) / (2 * T1) : ℝ) : ℂ) * ρ 1 1 - (((1 - p) / (2 * T1) : ℝ) : ℂ) * ρ 0 0 ∧
      lindbladRelax T1 Tphi p ρ 1 1 =
        (((1 - p) / (2 * T1) : ℝ) : ℂ) * ρ 0 0 - (((1 + p) / (2 * T1) : ℝ) : ℂ) * ρ 1 1 ∧
      lindbladRelax T1 Tphi p ρ 0 1 = -((invT2 T1 Tphi : ℝ) : ℂ) * ρ 0 1 ∧
      lindbladRelax T1 Tphi p ρ 1 0 = -((invT2 T1 Tphi : ℝ) : ℂ) * ρ 1 0 := by
    intro ρ
    have hT1C : (T1 : ℂ) ≠ 0 := by exact_mod_cast hT1.ne'
    have hTphiC : (Tphi : ℂ) ≠ 0 := by exact_mod_cast hTphi.ne'
    rw [hrelax_eq ρ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [lindbladTerm, sigmaPlus, sigmaMinus, sigmaZ, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      ring
    · simp [lindbladTerm, sigmaPlus, sigmaMinus, sigmaZ, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      ring
    · simp [lindbladTerm, sigmaPlus, sigmaMinus, sigmaZ, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      unfold invT2
      push_cast
      field_simp [hT1C, hTphiC]
      ring
    · simp [lindbladTerm, sigmaPlus, sigmaMinus, sigmaZ, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      unfold invT2
      push_cast
      field_simp [hT1C, hTphiC]
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ρ
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have ⟨h00, h11, _, _⟩ := hentry ρ
    rw [h00, h11]; ring
  · ext i j
    have ⟨h00, h11, h01, h10⟩ := hentry (rhoEq p)
    have hT1C : (T1 : ℂ) ≠ 0 := by exact_mod_cast hT1.ne'
    fin_cases i <;> fin_cases j
    · change lindbladRelax T1 Tphi p (rhoEq p) 0 0 = 0
      rw [h00]; simp only [rhoEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; field_simp [hT1C]; ring
    · change lindbladRelax T1 Tphi p (rhoEq p) 0 1 = 0
      rw [h01]; simp [rhoEq]
    · change lindbladRelax T1 Tphi p (rhoEq p) 1 0 = 0
      rw [h10]; simp [rhoEq]
    · change lindbladRelax T1 Tphi p (rhoEq p) 1 1 = 0
      rw [h11]; simp only [rhoEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; field_simp [hT1C]; ring
  · intro ρ htr
    have ⟨h00, h11, _, _⟩ := hentry ρ
    have hT1C : (T1 : ℂ) ≠ 0 := by exact_mod_cast hT1.ne'
    rw [h00, h11]
    have hρ11 : ρ 1 1 = 1 - ρ 0 0 := by linear_combination htr
    rw [hρ11]
    push_cast
    field_simp [hT1C]
    ring
  · intro ρ
    exact ⟨(hentry ρ).2.2.1, (hentry ρ).2.2.2⟩
  · intro pz0 c0 t
    constructor
    · have hlin : HasDerivAt (fun s : ℝ => -s / T1) (-(1 : ℝ) / T1) t := by
        simpa using ((hasDerivAt_id t).neg).div_const T1
      have hexp := (Real.hasDerivAt_exp (-t / T1)).comp t hlin
      have hfull := (hexp.const_mul (pz0 - p)).const_add p
      refine hfull.congr_deriv ?_
      field_simp [hT1.ne']
      ring
    · have hlin : HasDerivAt (fun s : ℝ => -s * invT2 T1 Tphi) (-(1 : ℝ) * invT2 T1 Tphi) t :=
        ((hasDerivAt_id t).neg).mul_const (invT2 T1 Tphi)
      have hexp := (Real.hasDerivAt_exp (-t * invT2 T1 Tphi)).comp t hlin
      have hfull := hexp.const_mul c0
      refine hfull.congr_deriv ?_
      ring

/-! ## Section 2: Fading-Memory Contraction vs. Unitary Distance Preservation (Appendix I) -/

/-- **Theorem 2 (Exponential Fading-Memory Contraction vs. Unitary Invariance, Eq. 1 & Appendix I)**:
(i) For any two initial single-spin states `(pz1, c1)` and `(pz2, c2)` evolved for `n` steps of
    duration `τ > 0` under relaxation parameters `T1 > 0, Tphi > 0`, their longitudinal and
    transverse separations contract geometrically by `exp(-n τ / T1)` and `exp(-n τ * invT2 T1 Tphi)`,
    both strictly `< 1` for `n ≥ 1`.
(ii) Conversely, for any finite-dimensional unitary operator `U` (`Uᴴ * U = 1`, `U * Uᴴ = 1`),
     purely unitary evolution `ρ ↦ U ρ Uᴴ` preserves the Hilbert-Schmidt (Frobenius) inner product
     and distance identically:
     `Tr((U (ρ - σ) Uᴴ)ᴴ (U (ρ - σ) Uᴴ)) = Tr((ρ - σ)ᴴ (ρ - σ))`,
     so initial-state differences never decay under purely unitary dynamics (Appendix I, p. 18). -/
theorem fading_memory_contraction_vs_unitary_invariance :
    (∀ {T1 Tphi τ : ℝ} (_hT1 : 0 < T1) (_hTphi : 0 < Tphi) (_hτ : 0 < τ) (n : ℕ) (_hn : 1 ≤ n)
      (p pz1 pz2 c1 c2 : ℝ),
      let r1 := Real.exp (-((n : ℝ) * τ) / T1)
      let r2 := Real.exp (-((n : ℝ) * τ) * invT2 T1 Tphi)
      0 < r1 ∧ r1 < 1 ∧ 0 < r2 ∧ r2 < 1 ∧
      |(p + (pz1 - p) * r1) - (p + (pz2 - p) * r1)| = r1 * |pz1 - pz2| ∧
      |c1 * r2 - c2 * r2| = r2 * |c1 - c2|) ∧
    (∀ {d : ℕ} (U ρ σ : Matrix (Fin d) (Fin d) ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
      Matrix.trace ((U * (ρ - σ) * Uᴴ)ᴴ * (U * (ρ - σ) * Uᴴ)) =
        Matrix.trace ((ρ - σ)ᴴ * (ρ - σ))) := by
  refine ⟨?_, ?_⟩
  · intro T1 Tphi τ hT1 hTphi hτ n hn p pz1 pz2 c1 c2
    dsimp only
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hinv2 : 0 < invT2 T1 Tphi := by
      unfold invT2
      have h1 : 0 < (2 * T1)⁻¹ := inv_pos.mpr (by linarith)
      have h2 : 0 < Tphi⁻¹ := inv_pos.mpr hTphi
      linarith
    have hr1_pos : 0 < Real.exp (-((n : ℝ) * τ) / T1) := Real.exp_pos _
    have hr1_lt1 : Real.exp (-((n : ℝ) * τ) / T1) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hn_pos hτ)) hT1
    have hr2_pos : 0 < Real.exp (-((n : ℝ) * τ) * invT2 T1 Tphi) := Real.exp_pos _
    have hr2_lt1 : Real.exp (-((n : ℝ) * τ) * invT2 T1 Tphi) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hn_pos hτ)) hinv2
    refine ⟨hr1_pos, hr1_lt1, hr2_pos, hr2_lt1, ?_, ?_⟩
    · have hdiff : (p + (pz1 - p) * Real.exp (-((n : ℝ) * τ) / T1)) -
          (p + (pz2 - p) * Real.exp (-((n : ℝ) * τ) / T1)) =
          Real.exp (-((n : ℝ) * τ) / T1) * (pz1 - pz2) := by ring
      rw [hdiff, abs_mul, abs_of_pos hr1_pos]
    · have hdiff : c1 * Real.exp (-((n : ℝ) * τ) * invT2 T1 Tphi) -
          c2 * Real.exp (-((n : ℝ) * τ) * invT2 T1 Tphi) =
          Real.exp (-((n : ℝ) * τ) * invT2 T1 Tphi) * (c1 - c2) := by ring
      rw [hdiff, abs_mul, abs_of_pos hr2_pos]
  · intro d U ρ σ hUl _hUr
    let Δ := ρ - σ
    have hconj : (U * Δ * Uᴴ)ᴴ = U * Δᴴ * Uᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc
      Matrix.trace ((U * Δ * Uᴴ)ᴴ * (U * Δ * Uᴴ))
        = Matrix.trace ((U * Δᴴ * Uᴴ) * (U * Δ * Uᴴ)) := by rw [hconj]
      _ = Matrix.trace (U * (Δᴴ * (Uᴴ * U) * Δ) * Uᴴ) := by
            congr 1; simp [Matrix.mul_assoc]
      _ = Matrix.trace (U * (Δᴴ * Δ) * Uᴴ) := by
            rw [hUl, Matrix.mul_one]
      _ = Matrix.trace ((Uᴴ * U) * (Δᴴ * Δ)) := by
            rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
      _ = Matrix.trace (Δᴴ * Δ) := by
            rw [hUl, Matrix.one_mul]

/-! ## Section 3: Time-Multiplexed Readout Duality & Ising Heisenberg Spectrum (Eqs. B2–B3) -/

/-- Spin eigenvalue `s(false) = +1` (`|0⟩`), `s(true) = -1` (`|1⟩`) of `σ_z`. -/
def spinSign (b : Bool) : ℝ := if b then -1 else 1

/-- Energy eigenvalue of the `N`-spin Ising internal Hamiltonian
`H = ∑_i π ν_i σ_z^{(i)} + ∑_{i < j} (π / 2) J_{ij} σ_z^{(i)} σ_z^{(j)}` on computational basis
state `q : Fin N → Bool` (Eq. B3, p. 10). -/
noncomputable def isingEnergy {N : ℕ} (ν : Fin N → ℝ) (J : Fin N → Fin N → ℝ)
    (q : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, Real.pi * ν i * spinSign (q i)) +
  ∑ i : Fin N, ∑ j : Fin N,
    if i.1 < j.1 then (Real.pi / 2) * J i j * spinSign (q i) * spinSign (q j) else 0

/-- Prepend spin-0 state `b0` to the spectator configuration `q' : Fin N → Bool`. -/
def consSpin {N : ℕ} (b0 : Bool) (q' : Fin N → Bool) : Fin (N + 1) → Bool :=
  Fin.cases b0 q'

/-- **Theorem 3 (Heisenberg-Schrödinger Readout Duality Eq. (B2) & Ising Transition Frequency
Formula Eq. (B3), Appendix B)**:
(i) For any linear readout weights `w : Fin K → ℂ`, unitary evolutions `U_j`, and observables
    `O_j`, the time-multiplexed readout `∑_j w_j Tr(U_j ρ U_jᴴ O_j) + b` equals
    `Tr(ρ (∑_j w_j U_jᴴ O_j U_j)) + b` (Eq. B2).
(ii) For an `(N + 1)`-spin Ising Hamiltonian `H` (Eq. B3) with frequencies `ν` and couplings `J`,
     and EVERY spectator bitstring `q' : Fin N → Bool` (`2^N` configurations in total for `N + 1`
     spins, i.e., `2^{(N+1) - 1}` coherences), the exact energy shift across the spin-0 flip
     `|0, q'⟩ → |1, q'⟩` is
     `isingEnergy ν J (consSpin true q') - isingEnergy ν J (consSpin false q') =
       -(2 * Real.pi * ν 0 + Real.pi * ∑ n : Fin N, spinSign (q' n) * J 0 n.succ)`,
     so `exp(i E(1, q') t) * exp(-i E(0, q') t) = exp(-i (2π ν_0 + π ∑_n (-1)^{q'_n} J_{0,n+1}) t)`,
     reproducing Eq. (B3) exactly and confirming `Fintype.card (Fin N → Bool) = 2 ^ N` coherences. -/
theorem time_multiplexed_duality_and_ising_eqB3 :
    (∀ {d K : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (U O : Fin K → Matrix (Fin d) (Fin d) ℂ)
      (w : Fin K → ℂ) (b : ℂ),
      (∑ j : Fin K, w j * Matrix.trace (U j * ρ * (U j)ᴴ * O j)) + b =
        Matrix.trace (ρ * ∑ j : Fin K, w j • ((U j)ᴴ * O j * U j)) + b) ∧
    (∀ {N : ℕ} (ν : Fin (N + 1) → ℝ) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
      (q' : Fin N → Bool) (t : ℝ),
      let ω := 2 * Real.pi * ν 0 + Real.pi * ∑ n : Fin N, spinSign (q' n) * J 0 n.succ
      isingEnergy ν J (consSpin true q') - isingEnergy ν J (consSpin false q') = -ω ∧
      Complex.exp (Complex.I * (isingEnergy ν J (consSpin true q') : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (isingEnergy ν J (consSpin false q') : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) ∧
    (∀ N : ℕ, Fintype.card (Fin N → Bool) = 2 ^ N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d K ρ U O w b
    congr 1
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    calc
      Matrix.trace (U j * ρ * (U j)ᴴ * O j)
        = Matrix.trace ((U j * ρ) * ((U j)ᴴ * O j)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (((U j)ᴴ * O j) * (U j * ρ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((U j)ᴴ * O j * U j) * ρ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * ((U j)ᴴ * O j * U j)) := Matrix.trace_mul_comm _ _
  · intro N ν J q' t
    dsimp only
    have hE : isingEnergy ν J (consSpin true q') - isingEnergy ν J (consSpin false q') =
        -(2 * Real.pi * ν 0 + Real.pi * ∑ n : Fin N, spinSign (q' n) * J 0 n.succ) := by
      unfold isingEnergy
      have h1 :
          (∑ i : Fin (N + 1), Real.pi * ν i * spinSign (consSpin true q' i)) -
          (∑ i : Fin (N + 1), Real.pi * ν i * spinSign (consSpin false q' i)) =
          -(2 * Real.pi * ν 0) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [consSpin, Fin.cases_zero, Fin.cases_succ]
        have hst : spinSign true = -1 := rfl
        have hsf : spinSign false = 1 := rfl
        rw [hst, hsf]
        ring
      have h2 :
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            if i.1 < j.1 then
              (Real.pi / 2) * J i j * spinSign (consSpin true q' i) * spinSign (consSpin true q' j)
            else 0) -
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            if i.1 < j.1 then
              (Real.pi / 2) * J i j * spinSign (consSpin false q' i) * spinSign (consSpin false q' j)
            else 0) =
          -(Real.pi * ∑ n : Fin N, spinSign (q' n) * J 0 n.succ) := by
        have hsplit : ∀ b0 : Bool,
            (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
              if i.1 < j.1 then
                (Real.pi / 2) * J i j * spinSign (consSpin b0 q' i) * spinSign (consSpin b0 q' j)
              else 0) =
            (∑ j : Fin (N + 1),
              if (0 : Fin (N + 1)).1 < j.1 then
                (Real.pi / 2) * J 0 j * spinSign (consSpin b0 q' 0) * spinSign (consSpin b0 q' j)
              else 0) +
            (∑ i : Fin N, ∑ j : Fin (N + 1),
              if i.succ.1 < j.1 then
                (Real.pi / 2) * J i.succ j * spinSign (consSpin b0 q' i.succ) *
                  spinSign (consSpin b0 q' j)
              else 0) := fun b0 => Fin.sum_univ_succ _
        rw [hsplit true, hsplit false]
        have htail :
            (∑ i : Fin N, ∑ j : Fin (N + 1),
              if i.succ.1 < j.1 then
                (Real.pi / 2) * J i.succ j * spinSign (consSpin true q' i.succ) *
                  spinSign (consSpin true q' j)
              else 0) =
            (∑ i : Fin N, ∑ j : Fin (N + 1),
              if i.succ.1 < j.1 then
                (Real.pi / 2) * J i.succ j * spinSign (consSpin false q' i.succ) *
                  spinSign (consSpin false q' j)
              else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hij
          · have hj0 : j ≠ 0 := by intro h; subst h; simp at hij
            obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
            simp [consSpin]
          · rfl
        rw [htail]
        have hhead :
            (∑ j : Fin (N + 1),
              if (0 : Fin (N + 1)).1 < j.1 then
                (Real.pi / 2) * J 0 j * spinSign (consSpin true q' 0) * spinSign (consSpin true q' j)
              else 0) -
            (∑ j : Fin (N + 1),
              if (0 : Fin (N + 1)).1 < j.1 then
                (Real.pi / 2) * J 0 j * spinSign (consSpin false q' 0) * spinSign (consSpin false q' j)
              else 0) =
            -(Real.pi * ∑ n : Fin N, spinSign (q' n) * J 0 n.succ) := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add,
            Fin.val_succ, Nat.zero_lt_succ, consSpin, Fin.cases_zero, Fin.cases_succ]
          have hst : spinSign true = -1 := rfl
          have hsf : spinSign false = 1 := rfl
          rw [hst, hsf, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
        linarith
      linarith
    refine ⟨hE, ?_⟩
    rw [← Complex.exp_add]
    congr 1
    have hEC : (isingEnergy ν J (consSpin true q') : ℂ) - (isingEnergy ν J (consSpin false q') : ℂ) =
        -((2 * Real.pi * ν 0 + Real.pi * ∑ n : Fin N, spinSign (q' n) * J 0 n.succ : ℝ) : ℂ) := by
      exact_mod_cast hE
    calc
      Complex.I * (isingEnergy ν J (consSpin true q') : ℂ) * (t : ℂ) +
        -Complex.I * (isingEnergy ν J (consSpin false q') : ℂ) * (t : ℂ)
        = Complex.I * ((isingEnergy ν J (consSpin true q') : ℂ) -
            (isingEnergy ν J (consSpin false q') : ℂ)) * (t : ℂ) := by ring
      _ = Complex.I * (-((2 * Real.pi * ν 0 + Real.pi * ∑ n : Fin N, spinSign (q' n) * J 0 n.succ : ℝ) : ℂ)) * (t : ℂ) := by
            rw [hEC]
      _ = -Complex.I * ((2 * Real.pi * ν 0 + Real.pi * ∑ n : Fin N, spinSign (q' n) * J 0 n.succ : ℝ) : ℂ) * (t : ℂ) := by ring
  · intro N
    simp [Fintype.card_bool, Fintype.card_fin]

end QatlibQuantumMachineLearning.Papers.SpinQRC25
