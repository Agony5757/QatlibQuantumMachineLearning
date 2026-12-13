module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Supervised Learning with a Quantum Classifier Using a Multi-Level System (`QuditClass19`):
# Phase-Encoded Qudit Normalization, Class-Mixture Born Risk Identity, Argmax/Single-Shot Distinctions, and Parameter-Count Regime Audit

Formalization of the mathematical, circuit-structural, and parameter-resource results of:
* Soumik Adhikary, Siddharth Dangwal, and Debanjan Bhowmik,
  "Supervised learning with a quantum classifier using a multi-level system",
  arXiv:1908.08385v1 (2019).

Covers:
* **Section 2.1 Eqs. (1)–(2) (p. 3)**:
  - Generalized Hadamard / quantum Fourier matrix `H^(N)_{j,k} = (1 / √N) exp(i 2π j k / N)`
    is exact unitary (`(H^(N))ᴴ H^(N) = I`) for every `N ≥ 1` and reduces to the standard
    Hadamard `(1 / √2) [[1, 1], [1, -1]]` at `N = 2`.
  - Phase-encoded qudit state `|ψ(x)⟩ = exp(i S₃ (∑_j w_j x_j)) H^(N) |0⟩` with
    `S₃ = diag(-(N-1)/2, …, (N-1)/2)` is exactly unit-normalized (`∑_k ‖ψ_k(x)‖² = 1`)
    and its pure projector `|ψ(x)⟩⟨ψ(x)|` is Hermitian with unit trace.
* **Sections 2.3–2.4 Eqs. (4)–(6) (pp. 4–6)**:
  - For any nonempty class ensembles (`m_k ≥ 1`), the class density matrix
    `ρ_k = (1 / m_k) ∑_i |ψ(x_{k,i})⟩⟨ψ(x_{k,i})|` is Hermitian with unit trace; after
    applying any common unitary `U`, `U ρ_k Uᴴ` equals the class average of transformed
    pure projectors and has exact diagonal Born probability
    `p_k = Tr(π_k U ρ_k Uᴴ) = (1 / m_k) ∑_i ‖(U |ψ(x_{k,i})⟩)_k‖²`.
  - The weighted Born risk Eq. (6) `E = (1 / M) ∑_k m_k (1 - p_k)` equals the exact
    empirical average `(1 / M) ∑_{k,i} (1 - ‖(U |ψ(x_{k,i})⟩)_k‖²)` and lies in `[0, 1]`.
  - **Risk vs. argmax misclassification distinction (Eq. (4) vs. Eq. (6))**: any misclassified
    sample (`∃ b ≠ k, p_k ≤ p_b`) satisfies `p_k ≤ 1/2` (hence `1/2 ≤ 1 - p_k`), yet
    `p = (3/4, 1/4)` achieves 0% misclassification while retaining Born risk `1/4 > 0`.
  - **Single-shot variance boundary (§2.4)**: measuring a single copy of `U ρ_k Uᴴ` in the
    computational basis yields a Bernoulli `{0, 1}` outcome with variance `p_k (1 - p_k) > 0`
    for every `p_k ∈ (0, 1)` (reaching `1/4` at `p_k = 1/2`), so one measurement shot does not
    directly return the exact ensemble probability `p_k`.
* **Section 4 & Table 1 (pp. 7, 10)**:
  - Quantum parameter count `d + (N² - 1)` vs. the paper's 0-hidden-layer FCNN count `(N + 1) d`
    satisfies `d + (N² - 1) < (N + 1) d ↔ N² - 1 < N d` (for `N ≥ 1`), which holds whenever
    `d ≥ N ≥ 1` (covering CANCER, SONAR, IRIS, IRIS(2)) and FAILS for `d < N` (e.g., `d = 2, N = 3`:
    `10 > 8`, and `d = 2, N = 4`: `17 > 10` and `17 > 12 = N d + N`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QuditClass19

open scoped BigOperators Matrix

/-! ## Section 1: Generalized Hadamard & Phase-Encoded Qudit State (Eqs. (1)–(2)) -/

/-- Generalized Hadamard / `N`-level QFT gate `H^(N)` of Eq. (2):
`(H^(N))_{j,k} = (1 / √N) exp(i · 2π j k / N)`. -/
noncomputable def genHadamard (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k =>
    (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)))

/-- Diagonal spin-`S₃` eigenvalues `-(N-1)/2, …, (N-1)/2` of Section 2.1 Eq. (1). -/
noncomputable def s3Eigenval (N : ℕ) (k : Fin N) : ℝ :=
  (k : ℝ) - ((N : ℝ) - 1) / 2

/-- Phase-encoded `N`-level qudit state `|ψ(x)⟩ = exp(i S₃ (w · x)) H^(N) |0⟩` of Eq. (1). -/
noncomputable def encodedQudit {N d : ℕ} (w x : Fin d → ℝ) : Fin N → ℂ :=
  fun k =>
    (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((s3Eigenval N k * (∑ j : Fin d, w j * x j) : ℝ) : ℂ)))

/-- Pure-state density matrix `|ψ⟩⟨ψ|` on `Fin N`. -/
def pureRho {N : ℕ} (ψ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => ψ a * star (ψ b)

/-- Class ensemble density matrix `ρ_k = (1 / m_k) ∑_i |ψ_i⟩⟨ψ_i|` of Eq. (5). -/
noncomputable def classRho {N m : ℕ} (ψ : Fin m → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (((1 / (m : ℝ) : ℝ) : ℂ)) • ∑ i : Fin m, pureRho (ψ i)

/-- Single-qudit quantum classifier parameter count `d + (N² - 1)` (§4 p. 10). -/
def qClassifierParams (d N : ℕ) : ℕ := d + (N ^ 2 - 1)

/-- Paper's stated 0-hidden-layer classical FCNN weight count `(N + 1) d` (§4 p. 10). -/
def fcnnPaperParams (d N : ℕ) : ℕ := (N + 1) * d

/-- Standard affine 0-hidden-layer FCNN parameter count `N d + N` (`W ∈ ℝ^{N × d}`, `b ∈ ℝ^N`). -/
def fcnnAffineParams (d N : ℕ) : ℕ := N * d + N

private lemma geom_root_unity_sum {N : ℕ} (hN : 0 < N) (a b : Fin N) (hab : a ≠ b) :
    ∑ j : Fin N,
      Complex.exp (Complex.I *
        (((2 * Real.pi * (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℝ) : ℂ))) = 0 := by
  let ζ : ℂ :=
    Complex.exp (Complex.I * (((2 * Real.pi * ((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℝ) : ℂ)))
  have hterm : ∀ j : Fin N,
      Complex.exp (Complex.I *
        (((2 * Real.pi * (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℝ) : ℂ))) = ζ ^ (j : ℕ) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) N]
  have hζN : ζ ^ N = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg :
        (N : ℂ) * (Complex.I * (((2 * Real.pi * ((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℝ) : ℂ))) =
          (((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hNc]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I ((b : ℤ) - (a : ℤ))
  have hζne : ζ ≠ 1 := by
    intro h1
    dsimp only [ζ] at h1
    have h1' : Complex.exp ((((2 * Real.pi * ((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
      simpa [mul_comm] using h1
    rw [Complex.exp_eq_one_iff] at h1'
    rcases h1' with ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hk' : (((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℂ) = (k : ℂ) := by
      have : (((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          (((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
              = (((2 * Real.pi * ((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
                  push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h2 hpi) hI) this
    have hkR : ((b : ℝ) - (a : ℝ)) / (N : ℝ) = (k : ℝ) := by
      have := congrArg Complex.re hk'
      simpa using this
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlt1 : |(b : ℝ) - (a : ℝ)| < (N : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.1, Nat.cast_nonneg (α := ℝ) b.1,
        (Nat.cast_lt (α := ℝ)).mpr a.2, (Nat.cast_lt (α := ℝ)).mpr b.2]
    have habs : |(k : ℝ)| < 1 := by
      rw [← hkR, abs_div, abs_of_pos hNr]
      exact (div_lt_one hNr).mpr hlt1
    have hk0 : k = 0 := by
      have hk1 : |k| < 1 := by
        have : ((|k| : ℤ) : ℝ) < (1 : ℝ) := by simpa [Int.cast_abs] using habs
        exact_mod_cast this
      have ⟨hkl, hkr⟩ := abs_lt.mp hk1
      omega
    subst hk0
    rw [Int.cast_zero] at hkR
    have hba : (b : ℝ) - (a : ℝ) = 0 := (div_eq_zero_iff.mp hkR).resolve_right hNr.ne'
    have hbaN : (b : ℕ) = (a : ℕ) := by
      have : (b : ℝ) = (a : ℝ) := sub_eq_zero.mp hba
      exact_mod_cast this
    exact hab (Fin.ext hbaN.symm)
  have hgeom := geom_sum_mul ζ N
  rw [hζN, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

/-- **Theorem 1 (Section 2.1 Eqs. (1)–(2))**:
(i) The generalized Hadamard / QFT matrix `H^(N)` is unitary (`(H^(N))ᴴ H^(N) = 1`) for every
    `N ≥ 1`;
(ii) At `N = 2`, `H^(2)` equals the standard Hadamard `(1 / √2) [[1, 1], [1, -1]]`;
(iii) For every `N ≥ 1`, `w, x : Fin d → ℝ`, the phase-encoded qudit state `encodedQudit w x`
      is unit-normalized (`∑ k, ‖ψ_k‖² = 1` and `∑ k, star ψ_k * ψ_k = 1`);
(iv) Its pure density matrix `pureRho (encodedQudit w x)` is Hermitian with unit trace `1`. -/
theorem eq1_eq2_phase_qudit_and_generalized_hadamard :
    (∀ (N : ℕ), 0 < N → (genHadamard N)ᴴ * genHadamard N = 1) ∧
    (genHadamard 2 =
      (((1 / Real.sqrt 2 : ℝ) : ℂ)) • !![(1 : ℂ), 1; 1, -1]) ∧
    (∀ {N d : ℕ} (_hN : 0 < N) (w x : Fin d → ℝ),
      (∑ k : Fin N, ‖encodedQudit (N := N) w x k‖ ^ 2 = 1) ∧
      (∑ k : Fin N, star (encodedQudit (N := N) w x k) * encodedQudit (N := N) w x k = 1) ∧
      (pureRho (encodedQudit (N := N) w x))ᴴ = pureRho (encodedQudit (N := N) w x) ∧
      Matrix.trace (pureRho (encodedQudit (N := N) w x)) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, genHadamard, Matrix.of_apply,
      Matrix.one_apply]
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hterm : ∀ j : Fin N,
        star ((((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((2 * Real.pi * (j : ℝ) * (a : ℝ) / (N : ℝ) : ℝ) : ℂ)))) *
          ((((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((2 * Real.pi * (j : ℝ) * (b : ℝ) / (N : ℝ) : ℝ) : ℂ)))) =
        (((1 / (N : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            (((2 * Real.pi * (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℝ) : ℂ))) := by
      intro j
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj :
          (starRingEnd ℂ) (Complex.I * (((2 * Real.pi * (j : ℝ) * (a : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
            -(Complex.I * (((2 * Real.pi * (j : ℝ) * (a : ℝ) / (N : ℝ) : ℝ) : ℂ))) := by
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hconj]
      have hsq : (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) * (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) =
          (((1 / (N : ℝ) : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [one_div_mul_one_div, Real.mul_self_sqrt hNr.le]
      calc
        (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (((2 * Real.pi * (j : ℝ) * (a : ℝ) / (N : ℝ) : ℝ) : ℂ)))) *
          ((((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((2 * Real.pi * (j : ℝ) * (b : ℝ) / (N : ℝ) : ℝ) : ℂ))))
            = ((((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) * (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ))) *
              (Complex.exp (-(Complex.I * (((2 * Real.pi * (j : ℝ) * (a : ℝ) / (N : ℝ) : ℝ) : ℂ)))) *
               Complex.exp (Complex.I * (((2 * Real.pi * (j : ℝ) * (b : ℝ) / (N : ℝ) : ℝ) : ℂ)))) := by
                ring
        _ = (((1 / (N : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              (((2 * Real.pi * (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) : ℝ) : ℂ))) := by
            rw [hsq, ← Complex.exp_add]
            congr 2
            push_cast
            ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, sub_self, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast
      field_simp [hNc]
    · simp only [hab, ↓reduceIte]
      rw [geom_root_unity_sum hN a b hab, mul_zero]
  · ext j k
    fin_cases j <;> fin_cases k
    · simp [genHadamard]
    · simp [genHadamard]
    · simp [genHadamard]
    · simp only [genHadamard, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Nat.cast_one, Nat.cast_ofNat, mul_one]
      have h11 : (![![(1 : ℂ), 1], ![1, -1]] : Fin 2 → Fin 2 → ℂ) ⟨1, by omega⟩ ⟨1, by omega⟩ = -1 := rfl
      have harg :
          Complex.I * (((2 * Real.pi / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h11, harg, Complex.exp_pi_mul_I]
  · intro N d hN w x
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hnorm : ∀ k : Fin N, ‖encodedQudit (N := N) w x k‖ ^ 2 = 1 / (N : ℝ) := by
      intro k
      simp only [encodedQudit, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (Complex.I * (((s3Eigenval N k * (∑ j : Fin d, w j * x j) : ℝ) : ℂ)))‖ = 1 := by
        rw [mul_comm]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp, mul_one, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hNr)),
        div_pow, one_pow, Real.sq_sqrt hNr.le]
    have hstar : ∀ k : Fin N,
        star (encodedQudit (N := N) w x k) * encodedQudit (N := N) w x k =
          (((1 / (N : ℝ) : ℝ) : ℂ)) := by
      intro k
      have := Complex.mul_conj (encodedQudit (N := N) w x k)
      rw [mul_comm, Complex.normSq_eq_norm_sq, hnorm k] at this
      simpa [Complex.star_def] using this
    have hsumR : ∑ k : Fin N, ‖encodedQudit (N := N) w x k‖ ^ 2 = 1 := by
      simp_rw [hnorm]
      simp [Finset.sum_const, hNr.ne']
    have hsumC : ∑ k : Fin N, star (encodedQudit (N := N) w x k) * encodedQudit (N := N) w x k = 1 := by
      simp_rw [hstar]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast
      field_simp [hNc]
    refine ⟨hsumR, hsumC, ?_, ?_⟩
    · ext a b
      simp [Matrix.conjTranspose_apply, pureRho, mul_comm]
    · simp only [Matrix.trace, Matrix.diag, pureRho, Matrix.of_apply]
      simpa [mul_comm] using hsumC

/-! ## Section 2: Class Mixtures, Weighted Born Risk Identity, & Distinctions (Eqs. (4)–(6)) -/

/-- **Theorem 2 (Sections 2.3–2.4 Eqs. (4)–(6))**:
(i) For any nonempty class counts `m : Fin N → ℕ` (`∀ k, 0 < m k`), unit-normalized class states
    `ψ k i`, and unitary `U` (`Uᴴ U = 1`), each class density matrix `ρ_k = classRho (ψ k)` is
    Hermitian with unit trace, propagates as `U ρ_k Uᴴ = (1 / m_k) ∑_i |U ψ_{k,i}⟩⟨U ψ_{k,i}|`
    with unit trace, and yields diagonal Born probability
    `(U ρ_k Uᴴ)_{k,k} = (1 / m_k) ∑_i ‖(U ψ_{k,i})_k‖²`;
(ii) The class-weighted Born risk Eq. (6) `E = (1 / M) ∑_k m_k (1 - p_k)` equals the exact
     empirical average `(1 / M) ∑_{k,i} (1 - ‖(U ψ_{k,i})_k‖²)` and satisfies `0 ≤ E ≤ 1`;
(iii) **Risk vs. argmax misclassification (Eq. (4) vs. Eq. (6))**: for any normalized distribution
      `p : Fin N → ℝ` on outcomes, if `∃ b ≠ k, p k ≤ p b` (misclassified under Eq. (4)), then
      `p k ≤ 1 / 2` and `1 / 2 ≤ 1 - p k`; conversely, `p = ![3/4, 1/4]` achieves strict argmax
      correctness (`p 1 < p 0`) while retaining positive Born risk `1 - p 0 = 1/4 > 0`;
(iv) **Single-shot variance boundary (§2.4)**: for any `p ∈ (0, 1)`, a single computational-basis
     measurement shot on `U ρ_k Uᴴ` has Bernoulli variance `p (1 - p) > 0` (`1/4` at `p = 1/2`),
     distinguishing a single-shot sample from direct readout of the ensemble probability `p`. -/
theorem eq5_eq6_class_mixture_born_risk_and_distinctions :
    (∀ {N : ℕ}, 0 < N → ∀ (m : Fin N → ℕ), (∀ k, 0 < m k) →
      ∀ (ψ : (k : Fin N) → Fin (m k) → Fin N → ℂ),
      (∀ k i, ∑ a : Fin N, star (ψ k i a) * ψ k i a = 1) →
      ∀ (U : Matrix (Fin N) (Fin N) ℂ), Uᴴ * U = 1 →
      (∀ k : Fin N,
        (classRho (ψ k))ᴴ = classRho (ψ k) ∧
        Matrix.trace (classRho (ψ k)) = 1 ∧
        U * classRho (ψ k) * Uᴴ =
          (((1 / (m k : ℝ) : ℝ) : ℂ)) • ∑ i : Fin (m k), pureRho (U.mulVec (ψ k i)) ∧
        Matrix.trace (U * classRho (ψ k) * Uᴴ) = 1 ∧
        (U * classRho (ψ k) * Uᴴ) k k =
          ((((1 / (m k : ℝ)) * ∑ i : Fin (m k), ‖(U.mulVec (ψ k i)) k‖ ^ 2 : ℝ) : ℂ))) ∧
      (let M : ℝ := ∑ k : Fin N, (m k : ℝ)
       let p : Fin N → ℝ := fun k => (1 / (m k : ℝ)) * ∑ i : Fin (m k), ‖(U.mulVec (ψ k i)) k‖ ^ 2
       let E : ℝ := (1 / M) * ∑ k : Fin N, (m k : ℝ) * (1 - p k)
       E = (1 / M) * ∑ k : Fin N, ∑ i : Fin (m k), (1 - ‖(U.mulVec (ψ k i)) k‖ ^ 2) ∧
       0 ≤ E ∧ E ≤ 1)) ∧
    (∀ {N : ℕ} (p : Fin N → ℝ), (∀ a, 0 ≤ p a) → (∑ a : Fin N, p a = 1) →
      ∀ (k b : Fin N), b ≠ k → p k ≤ p b →
      p k ≤ 1 / 2 ∧ 1 / 2 ≤ 1 - p k) ∧
    (let p2 : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     (∑ a : Fin 2, p2 a = 1) ∧ p2 1 < p2 0 ∧ 1 - p2 0 = 1 / 4 ∧ (0 : ℝ) < 1 - p2 0) ∧
    ((∀ p : ℝ, 0 < p → p < 1 → 0 < p * (1 - p)) ∧
     ((1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN m hm ψ hψ U hU
    have hUpure : ∀ (φ : Fin N → ℂ),
        U * pureRho φ * Uᴴ = pureRho (U.mulVec φ) := by
      intro φ
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureRho, Matrix.of_apply,
        Matrix.mulVec, dotProduct, star_sum, star_mul]
      calc
        ∑ c : Fin N, (∑ d : Fin N, U a d * (φ d * star (φ c))) * star (U b c)
            = ∑ c : Fin N, ∑ d : Fin N, (U a d * φ d) * (star (φ c) * star (U b c)) := by
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun d _ => by ring
        _ = ∑ d : Fin N, ∑ c : Fin N, (U a d * φ d) * (star (φ c) * star (U b c)) :=
              Finset.sum_comm
        _ = (∑ d : Fin N, U a d * φ d) * (∑ c : Fin N, star (φ c) * star (U b c)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    have hUnorm : ∀ (φ : Fin N → ℂ),
        (∑ a : Fin N, star (φ a) * φ a = 1) →
        ∑ a : Fin N, star (U.mulVec φ a) * U.mulVec φ a = 1 := by
      intro φ hφ
      have hquad : ∑ a : Fin N, star (U.mulVec φ a) * U.mulVec φ a =
          ∑ b : Fin N, ∑ c : Fin N, star (φ b) * ((Uᴴ * U) b c * φ c) := by
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        calc
          ∑ a : Fin N, (∑ b : Fin N, star (φ b) * star (U a b)) * (∑ c : Fin N, U a c * φ c)
              = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
                  star (φ b) * (star (U a b) * U a c * φ c) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun c _ => by ring
          _ = ∑ b : Fin N, ∑ a : Fin N, ∑ c : Fin N,
                  star (φ b) * (star (U a b) * U a c * φ c) := Finset.sum_comm
          _ = ∑ b : Fin N, ∑ c : Fin N, ∑ a : Fin N,
                  star (φ b) * (star (U a b) * U a c * φ c) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b : Fin N, ∑ c : Fin N, star (φ b) * ((∑ a : Fin N, star (U a b) * U a c) * φ c) := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
      rw [hquad, hU]
      simpa [Matrix.one_apply] using hφ
    have hUnormR : ∀ k i, ∑ a : Fin N, ‖(U.mulVec (ψ k i)) a‖ ^ 2 = 1 := by
      intro k i
      have hC := hUnorm (ψ k i) (hψ k i)
      have hterm : ∀ a : Fin N, star (U.mulVec (ψ k i) a) * U.mulVec (ψ k i) a =
          ((‖(U.mulVec (ψ k i)) a‖ ^ 2 : ℝ) : ℂ) := by
        intro a
        have := Complex.mul_conj (U.mulVec (ψ k i) a)
        rw [mul_comm, Complex.normSq_eq_norm_sq] at this
        simpa [Complex.star_def] using this
      have hC' : ((∑ a : Fin N, ‖(U.mulVec (ψ k i)) a‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum]
        simpa only [hterm] using hC
      exact_mod_cast hC'
    have hprob_le : ∀ k i, ‖(U.mulVec (ψ k i)) k‖ ^ 2 ≤ 1 := by
      intro k i
      have hsum := hUnormR k i
      calc
        ‖(U.mulVec (ψ k i)) k‖ ^ 2
            ≤ ∑ a : Fin N, ‖(U.mulVec (ψ k i)) a‖ ^ 2 :=
              Finset.single_le_sum (f := fun a => ‖(U.mulVec (ψ k i)) a‖ ^ 2)
                (fun a _ => sq_nonneg _) (Finset.mem_univ k)
        _ = 1 := hsum
    constructor
    · intro k
      have hmkC : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm k).ne'
      have hHerm : (classRho (ψ k))ᴴ = classRho (ψ k) := by
        ext a b
        simp only [Matrix.conjTranspose_apply, classRho, Matrix.smul_apply, Matrix.sum_apply,
          pureRho, Matrix.of_apply, smul_eq_mul, star_mul, star_sum]
        rw [mul_comm, Complex.star_def, Complex.conj_ofReal]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by
          rw [starRingEnd_self_apply]
      have hTr : Matrix.trace (classRho (ψ k)) = 1 := by
        simp only [classRho, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
        have htr_i : ∀ i : Fin (m k), Matrix.trace (pureRho (ψ k i)) = 1 := by
          intro i
          simp only [Matrix.trace, Matrix.diag, pureRho, Matrix.of_apply]
          simpa [mul_comm] using hψ k i
        simp_rw [htr_i]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        field_simp [hmkC]
      have hProp : U * classRho (ψ k) * Uᴴ =
          (((1 / (m k : ℝ) : ℝ) : ℂ)) • ∑ i : Fin (m k), pureRho (U.mulVec (ψ k i)) := by
        simp only [classRho, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => hUpure (ψ k i)
      have hTrU : Matrix.trace (U * classRho (ψ k) * Uᴴ) = 1 := by
        rw [hProp]
        simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
        have htr_i : ∀ i : Fin (m k), Matrix.trace (pureRho (U.mulVec (ψ k i))) = 1 := by
          intro i
          simp only [Matrix.trace, Matrix.diag, pureRho, Matrix.of_apply]
          simpa [mul_comm] using hUnorm (ψ k i) (hψ k i)
        simp_rw [htr_i]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        field_simp [hmkC]
      have hDiag : (U * classRho (ψ k) * Uᴴ) k k =
          ((((1 / (m k : ℝ)) * ∑ i : Fin (m k), ‖(U.mulVec (ψ k i)) k‖ ^ 2 : ℝ) : ℂ)) := by
        rw [hProp]
        simp only [Matrix.smul_apply, Matrix.sum_apply, pureRho, Matrix.of_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have := Complex.mul_conj (U.mulVec (ψ k i) k)
        rw [Complex.normSq_eq_norm_sq] at this
        simpa [Complex.star_def] using this
      exact ⟨hHerm, hTr, hProp, hTrU, hDiag⟩
    · dsimp only
      have hMpos : (0 : ℝ) < ∑ k : Fin N, (m k : ℝ) := by
        have k0 : Fin N := ⟨0, hN⟩
        exact lt_of_lt_of_le (Nat.cast_pos.mpr (hm k0))
          (Finset.single_le_sum (fun k _ => Nat.cast_nonneg (m k)) (Finset.mem_univ k0))
      have hEq :
          (1 / ∑ k : Fin N, (m k : ℝ)) *
              ∑ k : Fin N, (m k : ℝ) *
                (1 - 1 / (m k : ℝ) * ∑ i : Fin (m k), ‖(U.mulVec (ψ k i)) k‖ ^ 2) =
          (1 / ∑ k : Fin N, (m k : ℝ)) *
              ∑ k : Fin N, ∑ i : Fin (m k), (1 - ‖(U.mulVec (ψ k i)) k‖ ^ 2) := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmkR : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm k).ne'
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, mul_sub, mul_one]
        field_simp [hmkR]
      refine ⟨hEq, ?_, ?_⟩
      · rw [hEq]
        refine mul_nonneg (div_nonneg zero_le_one hMpos.le) ?_
        refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => ?_
        linarith [hprob_le k i]
      · rw [hEq]
        have hsum_le : ∑ k : Fin N, ∑ i : Fin (m k), (1 - ‖(U.mulVec (ψ k i)) k‖ ^ 2) ≤
            ∑ k : Fin N, (m k : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc
            ∑ i : Fin (m k), (1 - ‖(U.mulVec (ψ k i)) k‖ ^ 2)
                ≤ ∑ _i : Fin (m k), (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ => by linarith [sq_nonneg ‖(U.mulVec (ψ k i)) k‖]
            _ = (m k : ℝ) := by simp
        calc
          (1 / ∑ k : Fin N, (m k : ℝ)) *
              ∑ k : Fin N, ∑ i : Fin (m k), (1 - ‖(U.mulVec (ψ k i)) k‖ ^ 2)
              ≤ (1 / ∑ k : Fin N, (m k : ℝ)) * ∑ k : Fin N, (m k : ℝ) :=
                mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hMpos.le)
          _ = 1 := one_div_mul_cancel hMpos.ne'
  · intro N p hp0 hp1 k b hbk hmiss
    have hpair : p k + p b ≤ ∑ a : Fin N, p a := by
      have hsub : ({k, b} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hp0 a)
      rw [Finset.sum_pair hbk.symm] at hle
      exact hle
    rw [hp1] at hpair
    constructor <;> linarith
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨?_, ?_⟩
    · intro p hp0 hp1
      exact mul_pos hp0 (sub_pos.mpr hp1)
    · norm_num

/-! ## Section 3: Parameter-Count Comparison & Boundary Audit (§4 p. 10 & Table 1) -/

/-- **Theorem 3 (Section 4 p. 10 & Table 1)**:
(i) For every `d : ℕ` and `N ≥ 1`, `qClassifierParams d N < fcnnPaperParams d N` holds if and only
    if `N² - 1 < N * d`;
(ii) Whenever `d ≥ N ≥ 1`, `qClassifierParams d N < fcnnPaperParams d N` holds unconditionally,
     covering all four Table 1 benchmarks: CANCER `(27, 2): 30 < 81`, SONAR `(60, 2): 63 < 180`,
     IRIS `(4, 3): 12 < 16`, and IRIS(2) `(4, 2): 7 < 12`;
(iii) **Boundary witness (`d < N`)**: at `(d, N) = (2, 3)` we have `qClassifierParams 2 3 = 10 > 8 = fcnnPaperParams 2 3`,
      and at `(d, N) = (2, 4)` we have `qClassifierParams 2 4 = 17 > 10 = fcnnPaperParams 2 4` and
      `17 > 12 = fcnnAffineParams 2 4`, proving §4's parameter-reduction claim requires the `d ≥ N` regime;
(iv) For every `d > N`, the standard 0-hidden-layer affine count `fcnnAffineParams d N = N d + N`
     is strictly smaller than the paper's `(N + 1) d`. -/
theorem sec4_parameter_count_comparison_and_boundary :
    (∀ (d N : ℕ), 1 ≤ N →
      (qClassifierParams d N < fcnnPaperParams d N ↔ N ^ 2 - 1 < N * d)) ∧
    (∀ (d N : ℕ), 1 ≤ N → N ≤ d → qClassifierParams d N < fcnnPaperParams d N) ∧
    (qClassifierParams 27 2 = 30 ∧ fcnnPaperParams 27 2 = 81 ∧
     qClassifierParams 60 2 = 63 ∧ fcnnPaperParams 60 2 = 180 ∧
     qClassifierParams 4 3 = 12 ∧ fcnnPaperParams 4 3 = 16 ∧
     qClassifierParams 4 2 = 7 ∧ fcnnPaperParams 4 2 = 12) ∧
    (fcnnPaperParams 2 3 < qClassifierParams 2 3 ∧
     fcnnPaperParams 2 4 < qClassifierParams 2 4 ∧
     fcnnAffineParams 2 4 < qClassifierParams 2 4) ∧
    (∀ (d N : ℕ), N < d → fcnnAffineParams d N < fcnnPaperParams d N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d N hN
    unfold qClassifierParams fcnnPaperParams
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    have hmul : (N + 1) * d = N * d + d := by ring
    rw [hmul]
    omega
  · intro d N hN hNd
    unfold qClassifierParams fcnnPaperParams
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    have h2 : N ^ 2 ≤ N * d := by nlinarith
    have hmul : (N + 1) * d = N * d + d := by ring
    rw [hmul]
    omega
  · unfold qClassifierParams fcnnPaperParams
    norm_num
  · unfold qClassifierParams fcnnPaperParams fcnnAffineParams
    norm_num
  · intro d N hNd
    unfold fcnnAffineParams fcnnPaperParams
    have hmul : (N + 1) * d = N * d + d := by ring
    rw [hmul]
    omega

end QatlibQuantumMachineLearning.Papers.QuditClass19
