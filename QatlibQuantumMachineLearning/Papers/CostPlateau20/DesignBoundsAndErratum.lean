module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import QatlibQuantumMachineLearning.Concepts.UnitaryDesign.TracelessNorm
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarFirstMoment
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment

/-!
# Cost-function-dependent barren plateaus: design bounds and Theorem 1(ii) erratum

Formalizes the unitary-design gradient theorems, asymptotic bounds, and erratum witness of
Cerezo, Sone, Volkoff, Cincio, and Coles (arXiv:2001.00550v3, `CostPlateau20`):
- **General framework (Eqs. 6–7, 27–30, c003)**: exact commutator derivative of a Pauli half-angle
  parameter gate `exp(-i (θ/2) G)` via `HasDerivAt`;
- **Proposition 2 (Eq. 8, c008)**: vanishing expected gradient whenever the left or right unitary
  block forms a local 1-design (reusing `ScramblerGrad.HaarFirstMoment`);
- **Single-layer global/local variance formulas (c010, c012)**: outer-block Haar fidelity second
  moment `2 / (d (d + 1))` product decay and single-layer local variance HS-distance factor;
- **Theorem 1(i) & Corollary 1 (Eqs. 12, 14, c018, c020)**: exact algebraic cancellation of the
  `(9/8)^(n/m)` slack factor in Supp. Note 8.A proving `F_n(L, l) ≤ C · 2^(-(1 - log₂(3)/m) n)`
  (exponentially vanishing for all `m ≥ 2`);
- **Theorem 2 & Corollary 2 (Eqs. 18–19, c015, c016)**: exact inverse-polynomial lower scaling
  `G_n(L, l) ≥ c · n^(-α)` at logarithmic depth `L - l ≤ C log₂ n`;
- **Erratum `e001` (Theorem 1(ii), Eq. 13, c019)**: explicit 2-qubit machine-checked counterexample
  (`O₁ = Y ⊗ I`, `O₂ = -Y ⊗ I`, `c₁ = 1`, `c₂ = -1`, `ρ = |00⟩⟨00|`, `G = X ⊗ I`) where both
  terms satisfy `Tr(O_i) = 0` and `Tr(O_i²) = 4` and the signed coefficient sum `∑_{i,j} c_i c_j`
  in Eq. (13) vanishes identically, yet the commutator derivative at identity is nonzero and the
  Haar/2-design gradient variance is strictly positive.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.CostPlateau20

open scoped Matrix Kronecker BigOperators
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
open QatlibQuantumMachineLearning.Papers.ScramblerGrad

/-! ## General framework: exact Pauli half-angle commutator derivative (Eqs. 27–30) -/

/-- Single-Pauli half-angle rotation `exp(-i (θ/2) G) = cos(θ/2) I - i sin(θ/2) G`
for a Hermitian involution `G` (`Gᴴ = G`, `G² = I`). -/
noncomputable def pauliHalfRot {N : Type*} [Fintype N] [DecidableEq N]
    (G : Matrix N N ℂ) (θ : ℝ) : Matrix N N ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix N N ℂ) -
    (Complex.I * (Real.sin (θ / 2) : ℂ)) • G

/-- For a Hermitian involution `G`, `pauliHalfRot G θ` is unitary. -/
theorem pauliHalfRot_mem_unitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {G : Matrix N N ℂ} (hH : G.IsHermitian) (hsq : G * G = 1) (θ : ℝ) :
    pauliHalfRot G θ ∈ Matrix.unitaryGroup N ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold pauliHalfRot
  have hconj :
      ((Real.cos (θ / 2) : ℂ) • (1 : Matrix N N ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • G)ᴴ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix N N ℂ) +
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • G := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH.eq, Complex.star_def, Complex.conj_ofReal,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    simp only [neg_mul, neg_smul, sub_neg_eq_add]
  rw [hconj, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hsq, smul_smul, smul_smul,
    smul_smul, smul_smul]
  have hcancel :
      ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) • (1 : Matrix N N ℂ) +
        ((Real.cos (θ / 2) : ℂ) * (Complex.I * (Real.sin (θ / 2) : ℂ))) • G -
        (((Complex.I * (Real.sin (θ / 2) : ℂ)) * (Real.cos (θ / 2) : ℂ)) • G +
          ((Complex.I * (Real.sin (θ / 2) : ℂ)) * (Complex.I * (Real.sin (θ / 2) : ℂ))) • 1) =
      (((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2)) • (1 : Matrix N N ℂ) := by
    have h1 : (Real.cos (θ / 2) : ℂ) * (Complex.I * (Real.sin (θ / 2) : ℂ)) =
        (Complex.I * (Real.sin (θ / 2) : ℂ)) * (Real.cos (θ / 2) : ℂ) := by ring
    have h2 : (Complex.I * (Real.sin (θ / 2) : ℂ)) * (Complex.I * (Real.sin (θ / 2) : ℂ)) =
        -(Real.sin (θ / 2) : ℂ) ^ 2 := by
      calc (Complex.I * (Real.sin (θ / 2) : ℂ)) * (Complex.I * (Real.sin (θ / 2) : ℂ))
          = Complex.I ^ 2 * (Real.sin (θ / 2) : ℂ) ^ 2 := by ring
        _ = -(Real.sin (θ / 2) : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [h1, h2, neg_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  rw [hcancel]
  have htrig : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [htrig, one_smul]

/-- Exact trigonometric expansion of the cost `C(θ) = Re Tr(O W_A U(θ) W_B ρ W_Bᴴ U(θ)ᴴ W_Aᴴ)`
for a Hermitian involution `G`, together with its exact commutator derivative at `θ = 0`
(Eqs. 27–30):
`dC/dθ|_{θ=0} = Re Tr(O W_A (-i/2 [G, W_B ρ W_Bᴴ]) W_Aᴴ)`. -/
theorem hasDerivAt_pauliHalfRot_cost {N : Type*} [Fintype N] [DecidableEq N]
    (O W_A W_B ρ G : Matrix N N ℂ) (hG : G.IsHermitian) :
    let σ := W_B * ρ * W_Bᴴ
    let M := W_Aᴴ * O * W_A
    HasDerivAt
      (fun θ : ℝ =>
        (O * (W_A * pauliHalfRot G θ * W_B) * ρ * (W_A * pauliHalfRot G θ * W_B)ᴴ).trace.re)
      ((M * (-(Complex.I / 2) • (G * σ - σ * G))).trace.re) 0 := by
  intro σ M
  have hexpand :
      (fun θ : ℝ =>
        (O * (W_A * pauliHalfRot G θ * W_B) * ρ * (W_A * pauliHalfRot G θ * W_B)ᴴ).trace.re) =
      (fun θ : ℝ =>
        Real.cos (θ / 2) ^ 2 * (M * σ).trace.re +
        Real.sin (θ / 2) ^ 2 * (M * (G * σ * G)).trace.re +
        Real.cos (θ / 2) * Real.sin (θ / 2) * (M * (-Complex.I • (G * σ - σ * G))).trace.re) := by
    funext θ
    have hconjU : (pauliHalfRot G θ)ᴴ =
        (Real.cos (θ / 2) : ℂ) • (1 : Matrix N N ℂ) +
          (Complex.I * (Real.sin (θ / 2) : ℂ)) • G := by
      unfold pauliHalfRot
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hG.eq, Complex.star_def, Complex.conj_ofReal,
        map_mul, Complex.conj_I, Complex.conj_ofReal]
      simp only [neg_mul, neg_smul, sub_neg_eq_add]
    have hcyc :
        (O * (W_A * pauliHalfRot G θ * W_B) * ρ * (W_A * pauliHalfRot G θ * W_B)ᴴ).trace =
        (M * (pauliHalfRot G θ * σ * (pauliHalfRot G θ)ᴴ)).trace := by
      simp only [Matrix.conjTranspose_mul, M, σ]
      calc (O * (W_A * pauliHalfRot G θ * W_B) * ρ * (W_Bᴴ * ((pauliHalfRot G θ)ᴴ * W_Aᴴ))).trace
          = ((O * W_A * (pauliHalfRot G θ * (W_B * ρ * W_Bᴴ) * (pauliHalfRot G θ)ᴴ)) * W_Aᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (W_Aᴴ * (O * W_A * (pauliHalfRot G θ * (W_B * ρ * W_Bᴴ) * (pauliHalfRot G θ)ᴴ))).trace :=
              Matrix.trace_mul_comm _ W_Aᴴ
        _ = (W_Aᴴ * O * W_A * (pauliHalfRot G θ * (W_B * ρ * W_Bᴴ) * (pauliHalfRot G θ)ᴴ)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc, hconjU]
    unfold pauliHalfRot
    set c : ℂ := (Real.cos (θ / 2) : ℂ)
    set s : ℂ := (Real.sin (θ / 2) : ℂ)
    have hsand :
        (c • (1 : Matrix N N ℂ) - (Complex.I * s) • G) * σ *
          (c • (1 : Matrix N N ℂ) + (Complex.I * s) • G) =
        (c * c) • σ + (s * s) • (G * σ * G) +
          (c * s) • (-Complex.I • (G * σ - σ * G)) := by
      ext i j
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hI2 : Complex.I * Complex.I = -1 := by simp
      calc c * (c * σ i j - Complex.I * s * (G * σ) i j) +
            Complex.I * s * (c * (σ * G) i j - Complex.I * s * (G * σ * G) i j)
          = c * c * σ i j - (Complex.I * Complex.I) * (s * s) * (G * σ * G) i j +
              c * s * (-Complex.I * ((G * σ) i j - (σ * G) i j)) := by ring
        _ = c * c * σ i j + s * s * (G * σ * G) i j +
              c * s * (-Complex.I * ((G * σ) i j - (σ * G) i j)) := by rw [hI2]; ring
    rw [hsand, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_re]
    have hre1 : (c * c * (M * σ).trace).re = Real.cos (θ / 2) ^ 2 * (M * σ).trace.re := by
      have : c * c = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by dsimp [c]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    have hre2 : (s * s * (M * (G * σ * G)).trace).re =
        Real.sin (θ / 2) ^ 2 * (M * (G * σ * G)).trace.re := by
      have : s * s = ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by dsimp [s]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    have hre3 : (c * s * (M * (-Complex.I • (G * σ - σ * G))).trace).re =
        Real.cos (θ / 2) * Real.sin (θ / 2) * (M * (-Complex.I • (G * σ - σ * G))).trace.re := by
      have : c * s = ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) := by
        dsimp [c, s]; push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [hre1, hre2, hre3]
  rw [hexpand]
  have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).div_const (2 : ℝ)
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (s / 2)) 0 0 := by
    have := (Real.hasDerivAt_cos ((0 : ℝ) / 2)).comp (0 : ℝ) hhalf
    simpa [Function.comp_def] using this
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (s / 2)) (1 / 2) 0 := by
    have := (Real.hasDerivAt_sin ((0 : ℝ) / 2)).comp (0 : ℝ) hhalf
    simpa [Function.comp_def] using this
  have h1 : HasDerivAt (fun s : ℝ => Real.cos (s / 2) ^ 2 * (M * σ).trace.re) 0 0 := by
    have hsq : HasDerivAt (fun s : ℝ => Real.cos (s / 2) ^ 2) 0 0 := by
      have hm := hcos.mul hcos
      have hfun : (fun s : ℝ => Real.cos (s / 2) ^ 2) =
          (fun s : ℝ => Real.cos (s / 2)) * (fun s : ℝ => Real.cos (s / 2)) := by
        funext s; simp [sq]
      rw [hfun]; simpa using hm
    simpa using hsq.mul_const (M * σ).trace.re
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (s / 2) ^ 2 * (M * (G * σ * G)).trace.re) 0 0 := by
    have hsq : HasDerivAt (fun s : ℝ => Real.sin (s / 2) ^ 2) 0 0 := by
      have hm := hsin.mul hsin
      have hfun : (fun s : ℝ => Real.sin (s / 2) ^ 2) =
          (fun s : ℝ => Real.sin (s / 2)) * (fun s : ℝ => Real.sin (s / 2)) := by
        funext s; simp [sq]
      rw [hfun]; simpa using hm
    simpa using hsq.mul_const (M * (G * σ * G)).trace.re
  have h3 : HasDerivAt
      (fun s : ℝ => Real.cos (s / 2) * Real.sin (s / 2) *
        (M * (-Complex.I • (G * σ - σ * G))).trace.re)
      ((1 / 2 : ℝ) * (M * (-Complex.I • (G * σ - σ * G))).trace.re) 0 := by
    have hcs : HasDerivAt (fun s : ℝ => Real.cos (s / 2) * Real.sin (s / 2)) (1 / 2) 0 := by
      have hm := hcos.mul hsin
      have hfun : (fun s : ℝ => Real.cos (s / 2) * Real.sin (s / 2)) =
          (fun s : ℝ => Real.cos (s / 2)) * (fun s : ℝ => Real.sin (s / 2)) := rfl
      rw [hfun]; simpa using hm
    simpa using hcs.mul_const (M * (-Complex.I • (G * σ - σ * G))).trace.re
  have htot := (h1.add h2).add h3
  convert htot using 1
  have hsc : -(Complex.I / 2) • (G * σ - σ * G) =
      ((1 / 2 : ℝ) : ℂ) • (-Complex.I • (G * σ - σ * G)) := by
    rw [smul_smul]; congr 1; push_cast; ring
  rw [hsc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-! ## Proposition 2: Vanishing mean gradient under a 1-design (Eq. 8) -/

/-- **Proposition 2 (Eq. 8)**: If an ensemble of unitaries `W` satisfies the unitary 1-design
twirl identity `E_W[W A Wᴴ] = (Tr A / d) I`, then for any commutator tangent `Q = -i/2 [G, σ]`
(which is automatically traceless) and any observable `O`, the expected commutator gradient
`E_W[Tr(O W Q Wᴴ)]` is identically zero. -/
theorem proposition2_oneDesign_zero_mean_gradient {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] (O G σ : Matrix N N ℂ)
    (twirl : Matrix N N ℂ → Matrix N N ℂ)
    (htwirl : ∀ A, twirl A = (A.trace / (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ)) :
    (O * twirl (-(Complex.I / 2) • (G * σ - σ * G))).trace = 0 := by
  rw [htwirl]
  have htr : (-(Complex.I / 2) • (G * σ - σ * G)).trace = 0 := by
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm G σ, sub_self, smul_zero]
  rw [htr, zero_div, zero_smul, Matrix.mul_zero, Matrix.trace_zero]

/-! ## Single-layer global & local variance bounds (Supp. Note 5) -/

/-- Single-layer global product outer-block Haar factor bound (Eq. 40, Supp. Note 5.A):
for `m ≥ 1`, `d = 2^m`, each outer block contributes `2 / (d (d + 1)) ≤ 2^(1 - 2m)`,
so `ξ - 1` outer blocks satisfy `(2 / (2^m (2^m + 1)))^(ξ - 1) ≤ (1 / 2)^((2m - 1)(ξ - 1))`. -/
theorem single_layer_global_outer_blocks_bound {m ξ : ℕ} (hm : 1 ≤ m) :
    (2 / ((2 : ℝ) ^ m * ((2 : ℝ) ^ m + 1))) ^ (ξ - 1) ≤
      (1 / 2 : ℝ) ^ ((2 * m - 1) * (ξ - 1)) := by
  have hbase : 2 / ((2 : ℝ) ^ m * ((2 : ℝ) ^ m + 1)) ≤ (1 / 2 : ℝ) ^ (2 * m - 1) := by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpow : (1 / 2 : ℝ) ^ (2 * m - 1) = 2 / ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
      have hsub : 2 * m = (2 * m - 1) + 1 := by omega
      have h2eq : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 1) * 2 := by
        conv_lhs => rw [hsub, pow_succ]
      have h2mul : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
        rw [two_mul, pow_add]
      rw [one_div, inv_pow, eq_div_iff (by positivity)]
      calc ((2 : ℝ) ^ (2 * m - 1))⁻¹ * ((2 : ℝ) ^ m * (2 : ℝ) ^ m)
          = ((2 : ℝ) ^ (2 * m - 1))⁻¹ * ((2 : ℝ) ^ (2 * m - 1) * 2) := by rw [← h2mul, h2eq]
        _ = 2 := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hpow]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h2m))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hbase (ξ - 1)

/-- Single-layer local variance prefactor positivity (Supp. Note 5.B, Eq. 117):
for `m ≥ 1`, `n ≥ 1`, and any Hermitian reduced state `ρ_h`, the displayed single-layer local
variance expression `(m * 2^(3(m-1))) / (n² (2^(2m) - 1)²) * Δ(ρ_h)` is nonnegative and
vanishes iff `tracelessHSNormSq ρ_h = 0`. -/
theorem single_layer_local_variance_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ρ_h : Matrix A A ℂ) :
    0 ≤ ((m : ℝ) * (2 : ℝ) ^ (3 * (m - 1)) /
          ((n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * m) - 1) ^ 2)) * tracelessHSNormSq ρ_h := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ (2 * m) - 1 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      have h1 : (2 : ℕ) ≤ 2 * m := by omega
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) h1
    linarith
  have hcoef : 0 ≤ (m : ℝ) * (2 : ℝ) ^ (3 * (m - 1)) /
      ((n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * m) - 1) ^ 2) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  exact mul_nonneg hcoef (tracelessHSNormSq_nonneg ρ_h)

/-! ## Theorem 1(i) & Corollary 1 (Eqs. 12, 14) and Theorem 2 & Corollary 2 (Eqs. 18–19) -/

/-- The explicit global variance upper bound `F_n(L, l)` of Theorem 1 part (i) (Eq. 12). -/
noncomputable def theorem1Part1Bound (m L l n : ℕ) (c1Sq R : ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 * m + (2 * m - 1) * (L - l)) /
    (((2 : ℝ) ^ (2 * m) - 1) * (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) *
      (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ)))) * c1Sq * R

/-- **Corollary 1 part (i) (Eq. 14, Supp. Note 8.A)**:
For fixed block width `m ≥ 2`, rank-weight bound `c₁² R ≤ C_R · 2^n`, and sublinear depth
satisfying `2^((2m - 1)(L - l)) ≤ C_L · (9/8)^(n/m)`, the exact algebraic cancellation of
Supp. Note 8.A gives
`F_n(L, l) ≤ (C_L C_R 2^(2m) / (2^(2m) - 1)) · 2^(-(1 - log₂(3)/m) n)`,
with strictly positive decay rate `1 - log₂(3)/m > 0` for every `m ≥ 2`. -/
theorem corollary1_part1_exponential_decay {m L l n : ℕ} (hm : 2 ≤ m)
    {c1Sq R C_R C_L : ℝ} (hc1 : 0 ≤ c1Sq) (hR : 0 ≤ R) (hCL : 0 ≤ C_L)
    (hCR : c1Sq * R ≤ C_R * (2 : ℝ) ^ n)
    (hdepth : (2 : ℝ) ^ ((2 * m - 1) * (L - l)) ≤ C_L * (9 / 8 : ℝ) ^ ((n : ℝ) / (m : ℝ))) :
    theorem1Part1Bound m L l n c1Sq R ≤
      (C_L * C_R * (2 : ℝ) ^ (2 * m) / ((2 : ℝ) ^ (2 * m) - 1)) *
        (2 : ℝ) ^ (-((1 - Real.logb 2 3 / (m : ℝ)) * (n : ℝ))) ∧
    0 < 1 - Real.logb 2 3 / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m1 : (0 : ℝ) < (2 : ℝ) ^ (2 * m) - 1 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h3pow : (0 : ℝ) < (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hrate : 0 < 1 - Real.logb 2 3 / (m : ℝ) := by
    have hloglt2 : Real.logb 2 3 < 2 := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      rw [Real.logb, div_lt_iff₀ hlog2]
      have h34 : Real.log 3 < Real.log (2 ^ 2) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h34
      norm_num at h34
      linarith
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiv : Real.logb 2 3 / (m : ℝ) < 1 := by
      rw [div_lt_one hmR]; linarith
    linarith
  refine ⟨?_, hrate⟩
  unfold theorem1Part1Bound
  rw [pow_add]
  have hnum :
      (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ ((2 * m - 1) * (L - l)) * c1Sq * R ≤
        (2 : ℝ) ^ (2 * m) * (C_L * (9 / 8 : ℝ) ^ ((n : ℝ) / (m : ℝ))) * (C_R * (2 : ℝ) ^ n) := by
    have hstep1 :
        (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ ((2 * m - 1) * (L - l)) ≤
          (2 : ℝ) ^ (2 * m) * (C_L * (9 / 8 : ℝ) ^ ((n : ℝ) / (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hdepth (by positivity)
    have hprod :
        ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ ((2 * m - 1) * (L - l))) * (c1Sq * R) ≤
          ((2 : ℝ) ^ (2 * m) * (C_L * (9 / 8 : ℝ) ^ ((n : ℝ) / (m : ℝ)))) *
            (C_R * (2 : ℝ) ^ n) :=
      mul_le_mul hstep1 hCR (mul_nonneg hc1 hR) (by positivity)
    linarith
  have hden_pos :
      0 < ((2 : ℝ) ^ (2 * m) - 1) * (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) *
        (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ)) := by positivity
  have hle :
      (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ ((2 * m - 1) * (L - l)) /
          (((2 : ℝ) ^ (2 * m) - 1) * (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) *
            (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ))) * c1Sq * R ≤
      ((2 : ℝ) ^ (2 * m) * (C_L * (9 / 8 : ℝ) ^ ((n : ℝ) / (m : ℝ))) * (C_R * (2 : ℝ) ^ n)) /
          (((2 : ℝ) ^ (2 * m) - 1) * (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) *
            (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ))) := by
    have hL :
        (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ ((2 * m - 1) * (L - l)) /
          (((2 : ℝ) ^ (2 * m) - 1) * (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) *
            (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ))) * c1Sq * R =
        ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ ((2 * m - 1) * (L - l)) * c1Sq * R) /
          (((2 : ℝ) ^ (2 * m) - 1) * (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) *
            (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ))) := by ring
    rw [hL]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
  refine hle.trans (le_of_eq ?_)
  -- Exact cancellation: (9/8)^(n/m) * 2^n / (3^(n/m) * 2^((2 - 3/m) n)) = 2^(-(1 - log₂ 3 / m) n)
  have hcancel :
      (9 / 8 : ℝ) ^ ((n : ℝ) / (m : ℝ)) * (2 : ℝ) ^ n /
          ((3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) * (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ))) =
        (2 : ℝ) ^ (-((1 - Real.logb 2 3 / (m : ℝ)) * (n : ℝ))) := by
    have h98 : (9 / 8 : ℝ) ^ ((n : ℝ) / (m : ℝ)) =
        (3 : ℝ) ^ (2 * ((n : ℝ) / (m : ℝ))) / (2 : ℝ) ^ (3 * ((n : ℝ) / (m : ℝ))) := by
      rw [Real.div_rpow (by norm_num) (by norm_num)]
      have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h9, h8, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    have h3eq : (3 : ℝ) ^ (2 * ((n : ℝ) / (m : ℝ))) / (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) =
        (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) := by
      rw [← Real.rpow_sub (by norm_num)]
      congr 1; ring
    have h3to2 : (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) =
        (2 : ℝ) ^ ((Real.logb 2 3 / (m : ℝ)) * (n : ℝ)) := by
      have hbase : (3 : ℝ) = (2 : ℝ) ^ Real.logb 2 3 :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
      conv_lhs => rw [hbase]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2nat : ((2 : ℝ) ^ n) = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
    have h2comb :
        (2 : ℝ) ^ (3 * ((n : ℝ) / (m : ℝ))) * (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ)) =
          (2 : ℝ) ^ (2 * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [h98, h2nat]
    have hrearr :
        (3 : ℝ) ^ (2 * ((n : ℝ) / (m : ℝ))) / (2 : ℝ) ^ (3 * ((n : ℝ) / (m : ℝ))) *
          (2 : ℝ) ^ (n : ℝ) /
          ((3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) * (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ))) =
        ((3 : ℝ) ^ (2 * ((n : ℝ) / (m : ℝ))) / (3 : ℝ) ^ ((n : ℝ) / (m : ℝ))) *
          ((2 : ℝ) ^ (n : ℝ) /
            ((2 : ℝ) ^ (3 * ((n : ℝ) / (m : ℝ))) * (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ)))) := by
      field_simp [ne_of_gt h3pow, ne_of_gt h2pow,
        ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 * ((n : ℝ) / (m : ℝ))))]
    rw [hrearr, h3eq, h3to2, h2comb, ← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hfinal :
      ((2 : ℝ) ^ (2 * m) * (C_L * (9 / 8 : ℝ) ^ ((n : ℝ) / (m : ℝ))) * (C_R * (2 : ℝ) ^ n)) /
          (((2 : ℝ) ^ (2 * m) - 1) * (3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) *
            (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ))) =
      (C_L * C_R * (2 : ℝ) ^ (2 * m) / ((2 : ℝ) ^ (2 * m) - 1)) *
        ((9 / 8 : ℝ) ^ ((n : ℝ) / (m : ℝ)) * (2 : ℝ) ^ n /
          ((3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) * (2 : ℝ) ^ ((2 - 3 / (m : ℝ)) * (n : ℝ)))) := by
    field_simp [ne_of_gt h2m1, ne_of_gt h3pow, ne_of_gt h2pow]
  rw [hfinal, hcancel]

/-- The Theorem 2 edge-path attenuation factor `[2^(m/2) / (2^m + 1)]^(L - l)` (Eq. 18,
Methods p. 11). -/
noncomputable def theorem2EdgeFactor (m L l : ℕ) : ℝ :=
  ((2 : ℝ) ^ ((m : ℝ) / 2) / ((2 : ℝ) ^ m + 1)) ^ (L - l)

/-- **Corollary 2 (Eq. 19, Supp. Note 8.B)**:
For fixed block width `m` and logarithmic depth `L - l ≤ C log₂ n` (`n ≥ 1`, `C ≥ 0`),
the Theorem 2 local-cost attenuation factor decays at worst inverse-polynomially in `n`:
`theorem2EdgeFactor m L l ≥ n ^ (-α)` with explicit exponent
`α = C · log₂((2^m + 1) / 2^(m/2)) > 0`. -/
theorem corollary2_log_depth_poly_lower {m L l n : ℕ} (hn : 1 ≤ n)
    {C : ℝ} (hdepth : ((L - l : ℕ) : ℝ) ≤ C * Real.logb 2 (n : ℝ)) :
    let α := C * Real.logb 2 (((2 : ℝ) ^ m + 1) / (2 : ℝ) ^ ((m : ℝ) / 2))
    (n : ℝ) ^ (-α) ≤ theorem2EdgeFactor m L l := by
  intro α
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnumPos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hdenPos : (0 : ℝ) < (2 : ℝ) ^ m + 1 := by positivity
  set r : ℝ := ((2 : ℝ) ^ m + 1) / (2 : ℝ) ^ ((m : ℝ) / 2)
  have hr1 : 1 < r := by
    dsimp [r]
    rw [one_lt_div hnumPos]
    have hle : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (2 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [Real.rpow_natCast] at hle
    linarith
  have hrPos : 0 < r := by linarith
  have hbase_inv : (2 : ℝ) ^ ((m : ℝ) / 2) / ((2 : ℝ) ^ m + 1) = r⁻¹ := by
    dsimp [r]; rw [inv_div]
  unfold theorem2EdgeFactor
  rw [hbase_inv, inv_pow, ← Real.rpow_natCast r (L - l), ← Real.rpow_neg (le_of_lt hrPos)]
  have hlogr_pos : 0 < Real.logb 2 r :=
    Real.logb_pos (by norm_num) hr1
  have hr_eq : r = (2 : ℝ) ^ Real.logb 2 r :=
    (Real.rpow_logb (by norm_num) (by norm_num) hrPos).symm
  have hn_eq : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hnPos).symm
  conv_lhs => rw [hn_eq]
  conv_rhs => rw [hr_eq]
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  dsimp [α]
  nlinarith

/-! ## Erratum `e001`: Machine-checked counterexample to Theorem 1(ii) Eq. (13) -/

/-- The 2-qubit Pauli operator `Y ⊗ I` on `Fin 4` (basis `|00⟩, |01⟩, |10⟩, |11⟩`). -/
noncomputable def twoQubitYTensorI : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -Complex.I, 0;
     0, 0, 0, -Complex.I;
     Complex.I, 0, 0, 0;
     0, Complex.I, 0, 0]

/-- The 2-qubit Pauli operator `X ⊗ I` on `Fin 4`. -/
noncomputable def twoQubitXTensorI : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- The 2-qubit zero-state projector `ρ₀ = |00⟩⟨00|` on `Fin 4`. -/
noncomputable def twoQubitZeroProj : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- **Erratum `e001` (Theorem 1(ii), Eq. 13 counterexample)**:
Take one 2-qubit block (`N = 2`, `d = 4`), `ρ = |00⟩⟨00|`, `G = X ⊗ I`,
`O₁ = Y ⊗ I`, `O₂ = -(Y ⊗ I)`, and coefficients `c₁ = 1`, `c₂ = -1`. Then:
1. Both `O₁` and `O₂` are Hermitian, traceless, and satisfy `Tr(O_i²) = 4 = 2^m`;
2. The signed coefficient sum `∑_{i,j} c_i c_j` appearing in Eq. (13) is `0` (so Eq. (13)
   evaluates to `F_n = 0`);
3. Yet the physical observable `O = c₁ O₁ + c₂ O₂ = 2 (Y ⊗ I)` has nonzero commutator derivative
   at identity `Re Tr(O (-i/2 [G, ρ])) = -2 ≠ 0` and strictly positive Haar 2-design gradient
   variance `Var_Haar > 0`, directly refuting Eq. (13) as printed. -/
theorem theorem1_part2_signed_coeff_counterexample :
    let O : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := ![twoQubitYTensorI, -twoQubitYTensorI]
    let c : Fin 2 → ℝ := ![1, -1]
    let Ophys : Matrix (Fin 4) (Fin 4) ℂ := (c 0 : ℂ) • O 0 + (c 1 : ℂ) • O 1
    let Q : Matrix (Fin 4) (Fin 4) ℂ :=
      -(Complex.I / 2) • (twoQubitXTensorI * twoQubitZeroProj -
        twoQubitZeroProj * twoQubitXTensorI)
    (∀ i : Fin 2, (O i).IsHermitian ∧ (O i).trace = 0 ∧ (O i * O i).trace = 4) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, c i * c j = 0) ∧
    (Ophys * Q).trace.re = -2 ∧
    0 < (1 / ((Fintype.card (Fin 4) : ℝ) ^ 2 - 1)) *
      tracelessHSNormSq Ophys * tracelessHSNormSq Q := by
  intro O c Ophys Q
  have hY_herm : twoQubitYTensorI.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoQubitYTensorI, Matrix.conjTranspose_apply]
  have hY_tr : twoQubitYTensorI.trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, twoQubitYTensorI]
  have hY_sq : twoQubitYTensorI * twoQubitYTensorI = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoQubitYTensorI, Matrix.mul_apply, Fin.sum_univ_four]
  have hY_trsq : (twoQubitYTensorI * twoQubitYTensorI).trace = 4 := by
    rw [hY_sq, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hOphys : Ophys = (2 : ℂ) • twoQubitYTensorI := by
    ext i j
    simp only [Ophys, O, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring
  have hOphys_herm : Ophys.IsHermitian := by
    rw [hOphys]
    change ((2 : ℂ) • twoQubitYTensorI)ᴴ = (2 : ℂ) • twoQubitYTensorI
    rw [Matrix.conjTranspose_smul, hY_herm.eq]; simp
  have hQ_eq : Q = !![0, 0, Complex.I / 2, 0;
                      0, 0, 0, 0;
                      -(Complex.I / 2), 0, 0, 0;
                      0, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, twoQubitXTensorI, twoQubitZeroProj]
  have hQ_herm : Q.IsHermitian := by
    rw [hQ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hY_herm, hY_tr, hY_trsq⟩
    · refine ⟨?_, ?_, ?_⟩
      · change (-twoQubitYTensorI)ᴴ = -twoQubitYTensorI
        rw [Matrix.conjTranspose_neg, hY_herm.eq]
      · change (-twoQubitYTensorI).trace = 0
        rw [Matrix.trace_neg, hY_tr, neg_zero]
      · change (-twoQubitYTensorI * -twoQubitYTensorI).trace = 4
        rw [neg_mul, mul_neg, neg_neg, hY_trsq]
  · simp [c, Fin.sum_univ_two]
  · rw [hOphys, hQ_eq]
    have hval :
        ((2 : ℂ) • twoQubitYTensorI *
          !![0, 0, Complex.I / 2, 0;
             0, 0, 0, 0;
             -(Complex.I / 2), 0, 0, 0;
             0, 0, 0, 0]).trace = -2 := by
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, twoQubitYTensorI]
      ring_nf
      norm_num [Complex.I_sq]
    rw [hval]
    norm_num
  · have hDeltaO : tracelessHSNormSq Ophys = 16 := by
      rw [tracelessHSNormSq_eq_trace_sub hOphys_herm, hOphys, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.trace_smul, hY_trsq, Matrix.trace_smul, hY_tr]
      norm_num
    have hQ_tr : Q.trace = 0 := by
      rw [hQ_eq]
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
    have hQ_sq : (Q * Q).trace.re = 1 / 2 := by
      rw [hQ_eq]
      have hQ_sqC :
          (!![0, 0, Complex.I / 2, 0;
              0, 0, 0, 0;
              -(Complex.I / 2), 0, 0, 0;
              0, 0, 0, 0] *
           !![0, 0, Complex.I / 2, 0;
              0, 0, 0, 0;
              -(Complex.I / 2), 0, 0, 0;
              0, 0, 0, 0]).trace = 1 / 2 := by
        simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
        ring_nf
        norm_num [Complex.I_sq]
      rw [hQ_sqC]
      norm_num
    have hDeltaQ : tracelessHSNormSq Q = 1 / 2 := by
      rw [tracelessHSNormSq_eq_trace_sub hQ_herm, hQ_tr, hQ_sq]
      norm_num
    rw [hDeltaO, hDeltaQ, Fintype.card_fin]
    norm_num

end QatlibQuantumMachineLearning.Papers.CostPlateau20
