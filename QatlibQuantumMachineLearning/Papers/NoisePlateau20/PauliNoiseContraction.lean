module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QatlibQuantumMachineLearning.Concepts.PauliOverlap.Parseval
public import QatlibQuantumMachineLearning.Concepts.UnitaryDesign.TracelessNorm

/-!
# Noise-induced barren plateaus: Pauli noise contraction and involution shift identity

Formalizes the Pauli-basis operator and noise-channel primitives of Wang, Fontana, Cerezo,
Sharma, Sone, Cincio, and Coles (arXiv:2007.14384v6, `NoisePlateau20`):
- **Supplementary Lemma 3 (Eqs. 49–53, c004)**: unitary preservation of the identity Pauli
  coefficient and Hilbert–Schmidt norm, together with `‖A‖_HS² = 2ⁿ ∑_w |a_w|²` via
  `Concepts.PauliOverlap.sum_sq_pauli_overlaps`;
- **Supplementary Lemma 4 (Eqs. 54–55, c005)**: tensor local Pauli channel diagonal action
  `𝒩(P_w) = (∏_{j : w_j ≠ 0} q_{j, w_j}) P_w`, self-adjointness, weight-wise contraction
  `|q_w| ≤ q^{wt(w)} ≤ q` for every non-identity word `w ≠ 0`, and exact `2 → 2` traceless
  Hilbert–Schmidt contraction `‖𝒩(A_tl)‖_HS² ≤ q² ‖A_tl‖_HS²`;
- **Supplementary Lemma 8 (Eq. 72, c009)**: exact Hermitian involution shift identity
  `exp(-i π P / 4) A exp(i π P / 4) - exp(i π P / 4) A exp(-i π P / 4) = -i [P, A]`;
- **Supplementary Lemmas 5, 6, 7 (Eqs. 56–71, c006–c008)**: multi-layer depolarizing
  `(1 - p)^(2k) n` and Pauli sandwiched `D_2` contraction `q^(2 c l) n` (`c = 1 / (2 ln 2)`),
  and trace-norm decay `‖ρ_l - I/2ⁿ‖₁ ≤ √(2 ln 2 · n) q^(c l)`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.NoisePlateau20

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.PauliClifford.PauliBasis
open QatlibQuantumMachineLearning.Concepts.PauliOverlap
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ## Pauli basis orthogonality and Supplementary Lemma 3 -/

/-- The Pauli weight of a word `w : Fin n → Fin 4`: number of non-identity sites (`w j ≠ 0`). -/
def pauliWeight {n : ℕ} (w : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun j : Fin n => w j ≠ 0).card

/-- Single-qubit Pauli trace orthogonality: `Tr(pauliBool a * pauliBool b) = if a = b then 2 else 0`. -/
theorem trace_pauliBool_mul (a b : Fin 4) :
    Matrix.trace (pauliBool a * pauliBool b) = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      pauliBool, pauliYBool, PauliX, PauliZ, permMatrix] <;>
    ring_nf

/-- Tensor-product Pauli orthogonality:
`Tr(pauliWord u * pauliWord w) = if u = w then 2^n else 0`. -/
theorem trace_pauliWord_mul {n : ℕ} (u w : Fin n → Fin 4) :
    Matrix.trace (pauliWord u * pauliWord w) = if u = w then (2 : ℂ) ^ n else 0 := by
  have htr : Matrix.trace (pauliWord u * pauliWord w) =
      ∏ j : Fin n, Matrix.trace (pauliBool (u j) * pauliBool (w j)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliWord]
    simp_rw [← Finset.prod_mul_distrib]
    have hstep (x : Reg n) :
        (∑ y : Reg n, ∏ j : Fin n, pauliBool (u j) (x j) (y j) * pauliBool (w j) (y j) (x j)) =
        ∏ j : Fin n, ∑ b : Bool, pauliBool (u j) (x j) b * pauliBool (w j) b (x j) :=
      (Fintype.prod_sum (fun j b => pauliBool (u j) (x j) b * pauliBool (w j) b (x j))).symm
    simp_rw [hstep]
    rw [← Fintype.prod_sum
      (fun j x => ∑ b : Bool, pauliBool (u j) x b * pauliBool (w j) b x)]
  rw [htr]
  simp_rw [trace_pauliBool_mul]
  by_cases h : u = w
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : Fin n, u j ≠ w j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- The all-identity Pauli word `w = 0` equals the identity matrix `1`. -/
theorem pauliWord_zero {n : ℕ} : pauliWord (0 : Fin n → Fin 4) = 1 := by
  have h0 : pauliBool (0 : Fin 4) = (1 : Matrix Bool Bool ℂ) := by
    ext a b; cases a <;> cases b <;> simp [pauliBool]
  ext x y
  simp only [pauliWord, Pi.zero_apply, h0, Matrix.one_apply]
  simp only [Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

/-- The identity Pauli coefficient of `A` is `Tr(A) / 2^n`. -/
theorem pauliCoefficient_zero {n : ℕ} (A : Matrix (Reg n) (Reg n) ℂ) :
    pauliCoefficient A 0 = (1 / 2 : ℂ) ^ n * A.trace := by
  unfold pauliCoefficient
  rw [pauliWord_zero, Matrix.one_mul]

/-- Every Pauli word has `L2` operator norm at most `1` (in fact it is unitary). -/
theorem opNorm_pauliWord_le_one {n : ℕ} (w : Fin n → Fin 4) :
    ‖pauliWord w‖ ≤ 1 := by
  have hu := word_unitary w
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖Matrix.toEuclideanLin (pauliWord w) x‖ ≤ ‖x‖
  have hsq : ‖Matrix.toEuclideanLin (pauliWord w) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdot :
        ((∑ i : Reg n, ‖(Matrix.toEuclideanLin (pauliWord w) x) i‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Reg n, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      have hlhs :
          ((∑ i : Reg n, ‖(Matrix.toEuclideanLin (pauliWord w) x) i‖ ^ 2 : ℝ) : ℂ) =
          dotProduct (star (pauliWord w *ᵥ x.ofLp)) (pauliWord w *ᵥ x.ofLp) := by
        simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : star ((pauliWord w *ᵥ x.ofLp) i) * (pauliWord w *ᵥ x.ofLp) i =
            ((‖(pauliWord w *ᵥ x.ofLp) i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        exact hmul.symm
      have hrhs :
          ((∑ i : Reg n, ‖x i‖ ^ 2 : ℝ) : ℂ) =
          dotProduct (star x.ofLp) x.ofLp := by
        simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : star (x.ofLp i) * x.ofLp i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        exact hmul.symm
      rw [hlhs, hrhs]
      calc dotProduct (star (pauliWord w *ᵥ x.ofLp)) (pauliWord w *ᵥ x.ofLp)
          = dotProduct (star x.ofLp ᵥ* (pauliWord w)ᴴ) (pauliWord w *ᵥ x.ofLp) := by
              rw [Matrix.star_mulVec]
        _ = dotProduct ((star x.ofLp ᵥ* (pauliWord w)ᴴ) ᵥ* pauliWord w) x.ofLp := by
              rw [Matrix.dotProduct_mulVec]
        _ = dotProduct (star x.ofLp ᵥ* ((pauliWord w)ᴴ * pauliWord w)) x.ofLp := by
              rw [Matrix.vecMul_vecMul]
        _ = dotProduct (star x.ofLp) x.ofLp := by rw [hu, Matrix.vecMul_one]
    exact_mod_cast hdot
  have h1 : ‖Matrix.toEuclideanLin (pauliWord w) x‖ ^ 2 ≤ ‖x‖ ^ 2 := le_of_eq hsq
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (pauliWord w) x), norm_nonneg x]

/-- **Supplementary Lemma 3(a)**: unitary conjugation preserves the identity Pauli coefficient
`pauliCoefficient (U * A * Uᴴ) 0 = pauliCoefficient A 0`. -/
theorem suppLemma3_unitary_preserves_identity_coeff {n : ℕ}
    {U : Matrix (Reg n) (Reg n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (A : Matrix (Reg n) (Reg n) ℂ) :
    pauliCoefficient (U * A * Uᴴ) 0 = pauliCoefficient A 0 := by
  rw [pauliCoefficient_zero, pauliCoefficient_zero]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [Matrix.trace_mul_cycle U A Uᴴ, hU, Matrix.one_mul]

/-- **Supplementary Lemma 3(b)**: unitary conjugation preserves squared Hilbert–Schmidt norm. -/
theorem suppLemma3_unitary_preserves_hsNormSq {n : ℕ}
    {U : Matrix (Reg n) (Reg n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (A : Matrix (Reg n) (Reg n) ℂ) :
    hsNormSq (U * A * Uᴴ) = hsNormSq A := by
  have hU1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [Matrix.star_eq_conjTranspose] at hU1
  unfold hsNormSq
  congr 1
  calc ((U * A * Uᴴ)ᴴ * (U * A * Uᴴ)).trace
      = (U * Aᴴ * (Uᴴ * U) * A * Uᴴ).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ((U * Aᴴ * A) * Uᴴ).trace := by rw [hU1, Matrix.mul_one]
    _ = (Uᴴ * (U * Aᴴ * A)).trace := Matrix.trace_mul_comm _ Uᴴ
    _ = ((Uᴴ * U) * (Aᴴ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace := by rw [hU1, Matrix.one_mul]

/-- **Supplementary Lemma 3(c) (Eq. 53)**: for a Hermitian matrix `A`, its squared
Hilbert–Schmidt norm equals `2ⁿ` times the sum of squared real Pauli coefficients. -/
theorem suppLemma3_hsNormSq_eq_pauli_sum {n : ℕ}
    {A : Matrix (Reg n) (Reg n) ℂ} (hA : A.IsHermitian) :
    hsNormSq A = (2 : ℝ) ^ n * ∑ w : Fin n → Fin 4, (pauliCoefficient A w).re ^ 2 := by
  have hparseval := sum_sq_pauli_overlaps A hA
  have hre (w : Fin n → Fin 4) :
      (pauliCoefficient A w).re = (1 / 2 : ℝ) ^ n * (Matrix.trace (pauliWord w * A)).re := by
    unfold pauliCoefficient
    have hcast : ((1 / 2 : ℂ) ^ n) = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  have hsum :
      ∑ w : Fin n → Fin 4, (pauliCoefficient A w).re ^ 2 =
        ((1 / 2 : ℝ) ^ n) ^ 2 * ∑ w : Fin n → Fin 4, (Matrix.trace (pauliWord w * A)).re ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hre w, mul_pow]
  rw [hsum, hparseval]
  unfold hsNormSq
  rw [hA.eq]
  have hpair : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc (A * A).trace.re
      = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) ^ 2 * (A * A).trace.re := by rw [hpair]; ring
    _ = (2 : ℝ) ^ n * (((1 / 2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ n * (A * A).trace.re)) := by ring

/-! ## Supplementary Lemma 4: Tensor local Pauli channel action and contraction -/

/-- Single-qubit Pauli channel eigenvalue on site `j` for letter `a : Fin 4` (`0 ↦ 1`,
`1 ↦ qX j`, `2 ↦ qY j`, `3 ↦ qZ j`). -/
def pauliSiteRate {n : ℕ} (qX qY qZ : Fin n → ℝ) (j : Fin n) (a : Fin 4) : ℝ :=
  if a = 0 then 1
  else if a = 1 then qX j
  else if a = 2 then qY j
  else qZ j

/-- Eigenvalue `q_w = ∏_j q_{j, w_j}` of the tensor local Pauli channel `𝒩 = 𝒩_1 ⊗ … ⊗ 𝒩_n`
on Pauli word `w`. -/
def pauliChannelEigenvalue {n : ℕ} (qX qY qZ : Fin n → ℝ) (w : Fin n → Fin 4) : ℝ :=
  ∏ j : Fin n, pauliSiteRate qX qY qZ j (w j)

/-- Action of the tensor local Pauli noise channel `𝒩 = 𝒩_1 ⊗ … ⊗ 𝒩_n` on an `n`-qubit matrix `A`,
defined diagonally in the Pauli basis (Eq. 7 / Eq. 54). -/
noncomputable def tensorPauliChannel {n : ℕ} (qX qY qZ : Fin n → ℝ)
    (A : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ w : Fin n → Fin 4,
    ((pauliChannelEigenvalue qX qY qZ w : ℂ) * pauliCoefficient A w) • pauliWord w

/-- **Supplementary Lemma 4(a) (Eq. 54)**: the tensor local Pauli channel acts diagonally on
every Pauli word: `𝒩(P_w) = q_w P_w`. -/
theorem suppLemma4_tensorPauliChannel_pauliWord {n : ℕ}
    (qX qY qZ : Fin n → ℝ) (w : Fin n → Fin 4) :
    tensorPauliChannel qX qY qZ (pauliWord w) =
      (pauliChannelEigenvalue qX qY qZ w : ℂ) • pauliWord w := by
  unfold tensorPauliChannel
  rw [Finset.sum_eq_single w]
  · unfold pauliCoefficient
    rw [trace_pauliWord_mul]
    simp only [↓reduceIte]
    have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    rw [h1, mul_one]
  · intro u _ huw
    unfold pauliCoefficient
    rw [trace_pauliWord_mul]
    simp only [huw, ↓reduceIte, mul_zero, zero_smul]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

/-- The tensor local Pauli channel is self-adjoint with respect to the Hilbert–Schmidt inner
product: `Tr(O 𝒩(A)) = Tr(𝒩(O) A)`. -/
theorem tensorPauliChannel_selfAdjoint {n : ℕ}
    (qX qY qZ : Fin n → ℝ) (O A : Matrix (Reg n) (Reg n) ℂ) :
    Matrix.trace (O * tensorPauliChannel qX qY qZ A) =
      Matrix.trace (tensorPauliChannel qX qY qZ O * A) := by
  have hL : Matrix.trace (O * tensorPauliChannel qX qY qZ A) =
      ∑ w : Fin n → Fin 4,
        (pauliChannelEigenvalue qX qY qZ w : ℂ) *
          pauliCoefficient A w * Matrix.trace (pauliWord w * O) := by
    unfold tensorPauliChannel
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm O (pauliWord w)]
  have hR : Matrix.trace (tensorPauliChannel qX qY qZ O * A) =
      ∑ w : Fin n → Fin 4,
        (pauliChannelEigenvalue qX qY qZ w : ℂ) *
          pauliCoefficient O w * Matrix.trace (pauliWord w * A) := by
    unfold tensorPauliChannel
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold pauliCoefficient
  ring

/-- **Supplementary Lemma 4(b) (Eq. 55)**: if every local Pauli contraction satisfies
`|qX j|, |qY j|, |qZ j| ≤ q` (`0 ≤ q`), then `|q_w| ≤ q^(pauliWeight w)`. -/
theorem abs_pauliChannelEigenvalue_le_pow_weight {n : ℕ}
    (qX qY qZ : Fin n → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hX : ∀ j, |qX j| ≤ q) (hY : ∀ j, |qY j| ≤ q) (hZ : ∀ j, |qZ j| ≤ q)
    (w : Fin n → Fin 4) :
    |pauliChannelEigenvalue qX qY qZ w| ≤ q ^ pauliWeight w := by
  unfold pauliChannelEigenvalue pauliWeight
  rw [Finset.abs_prod]
  have hsplit :
      ∏ j : Fin n, |pauliSiteRate qX qY qZ j (w j)| =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0), |pauliSiteRate qX qY qZ j (w j)| := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => w j ≠ 0)]
    have hone :
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬w j ≠ 0), |pauliSiteRate qX qY qZ j (w j)| = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hw0 : w j = 0 := by simpa [Finset.mem_filter] using hj
      simp [pauliSiteRate, hw0]
    rw [hone, mul_one]
  rw [hsplit]
  have hbound : ∀ j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0),
      |pauliSiteRate qX qY qZ j (w j)| ≤ q := by
    intro j hj
    have hne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
    unfold pauliSiteRate
    simp only [hne, ↓reduceIte]
    split_ifs
    · exact hX j
    · exact hY j
    · exact hZ j
  have haux : ∀ (s : Finset (Fin n)),
      (∀ j ∈ s, |pauliSiteRate qX qY qZ j (w j)| ≤ q) →
      ∏ j ∈ s, |pauliSiteRate qX qY qZ j (w j)| ≤ q ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have ha_le : |pauliSiteRate qX qY qZ a (w a)| ≤ q := hs a (Finset.mem_insert_self a s)
      have hs_le : ∏ j ∈ s, |pauliSiteRate qX qY qZ j (w j)| ≤ q ^ s.card :=
        ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      exact mul_le_mul ha_le hs_le (Finset.prod_nonneg fun j _ => abs_nonneg _) hq
  exact haux _ hbound

/-- For any non-identity Pauli word `w ≠ 0` and uniform local noise bound `0 ≤ q ≤ 1`,
`|q_w| ≤ q`. -/
theorem abs_pauliChannelEigenvalue_le_of_ne_zero {n : ℕ}
    (qX qY qZ : Fin n → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hX : ∀ j, |qX j| ≤ q) (hY : ∀ j, |qY j| ≤ q) (hZ : ∀ j, |qZ j| ≤ q)
    {w : Fin n → Fin 4} (hw : w ≠ 0) :
    |pauliChannelEigenvalue qX qY qZ w| ≤ q := by
  have hwt : 1 ≤ pauliWeight w := by
    unfold pauliWeight
    have hex : ∃ j : Fin n, w j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  calc |pauliChannelEigenvalue qX qY qZ w|
      ≤ q ^ pauliWeight w := abs_pauliChannelEigenvalue_le_pow_weight qX qY qZ hq0 hX hY hZ w
    _ ≤ q ^ 1 := pow_le_pow_of_le_one hq0 hq1 hwt
    _ = q := pow_one q

/-- **Supplementary Lemma 6 (`2 → 2` Pauli transfer contraction)**:
On any traceless Hermitian operator `A`, the tensor local Pauli channel contracts squared
Hilbert–Schmidt norm by at least `q²`: `‖𝒩(A)‖_HS² ≤ q² ‖A‖_HS²`. -/
theorem tensorPauliChannel_traceless_hsNormSq_le {n : ℕ}
    (qX qY qZ : Fin n → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hX : ∀ j, |qX j| ≤ q) (hY : ∀ j, |qY j| ≤ q) (hZ : ∀ j, |qZ j| ≤ q)
    {A : Matrix (Reg n) (Reg n) ℂ} (hA : A.IsHermitian) (htr : A.trace = 0) :
    hsNormSq (tensorPauliChannel qX qY qZ A) ≤ q ^ 2 * hsNormSq A := by
  have hcoeff_real (w : Fin n → Fin 4) :
      star (pauliCoefficient A w) = pauliCoefficient A w := by
    unfold pauliCoefficient
    rw [star_mul, star_pow, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
      word_adjoint, Matrix.trace_mul_comm]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hhalf, mul_comm]
  have hN_herm : (tensorPauliChannel qX qY qZ A).IsHermitian := by
    change (tensorPauliChannel qX qY qZ A)ᴴ = tensorPauliChannel qX qY qZ A
    unfold tensorPauliChannel
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.conjTranspose_smul, word_adjoint, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, hcoeff_real w, mul_comm]
  have hcoeff_N (u : Fin n → Fin 4) :
      pauliCoefficient (tensorPauliChannel qX qY qZ A) u =
        (pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u := by
    unfold pauliCoefficient tensorPauliChannel
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum, Finset.sum_eq_single u]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
      simp only [↓reduceIte]
      have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc (1 / 2 : ℂ) ^ n * ((pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u * (2 : ℂ) ^ n)
          = ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) *
              ((pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u) := by ring
        _ = (pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u := by rw [h1, one_mul]
    · intro w _ hwu
      have huw : u ≠ w := Ne.symm hwu
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
      simp only [huw, ↓reduceIte, mul_zero]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [suppLemma3_hsNormSq_eq_pauli_sum hN_herm, suppLemma3_hsNormSq_eq_pauli_sum hA]
  have hfact : q ^ 2 * ((2 : ℝ) ^ n * ∑ w : Fin n → Fin 4, (pauliCoefficient A w).re ^ 2) =
      (2 : ℝ) ^ n * ∑ w : Fin n → Fin 4, q ^ 2 * (pauliCoefficient A w).re ^ 2 := by
    rw [← Finset.mul_sum]; ring
  rw [hfact]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  rw [hcoeff_N w, Complex.re_ofReal_mul, mul_pow]
  by_cases hw : w = 0
  · subst hw
    rw [pauliCoefficient_zero, htr, mul_zero, Complex.zero_re]
    simp
  · have hqle := abs_pauliChannelEigenvalue_le_of_ne_zero qX qY qZ hq0 hq1 hX hY hZ hw
    have hsq : pauliChannelEigenvalue qX qY qZ w ^ 2 ≤ q ^ 2 := by
      have := sq_le_sq₀ (abs_nonneg _) hq0 |>.mpr hqle
      simpa [sq_abs] using this
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-! ## Supplementary Lemma 8: Hermitian involution shift commutator identity (Eq. 72) -/

/-- Exact quarter-turn Pauli rotation `exp(-i (s π / 4) P) = cos(s π / 4) I - i sin(s π / 4) P`. -/
noncomputable def pauliQuarterRot {N : Type*} [Fintype N] [DecidableEq N]
    (P : Matrix N N ℂ) (s : ℝ) : Matrix N N ℂ :=
  (Real.cos (s * Real.pi / 4) : ℂ) • (1 : Matrix N N ℂ) -
    (Complex.I * (Real.sin (s * Real.pi / 4) : ℂ)) • P

/-- **Supplementary Lemma 8 (Eq. 72)**:
For any Hermitian involution `P` (`Pᴴ = P`, `P² = I`) and any matrix `A`,
`exp(-i π P / 4) A exp(i π P / 4) - exp(i π P / 4) A exp(-i π P / 4) = -i [P, A]`. -/
theorem suppLemma8_involution_shift_commutator {N : Type*} [Fintype N] [DecidableEq N]
    {P : Matrix N N ℂ} (hH : P.IsHermitian) (A : Matrix N N ℂ) :
    pauliQuarterRot P 1 * A * (pauliQuarterRot P 1)ᴴ -
      pauliQuarterRot P (-1) * A * (pauliQuarterRot P (-1))ᴴ =
    -Complex.I • (P * A - A * P) := by
  have hcos1 : Real.cos (1 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [one_mul]; exact Real.cos_pi_div_four
  have hsin1 : Real.sin (1 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [one_mul]; exact Real.sin_pi_div_four
  have hcosM : Real.cos ((-1) * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have : (-1 : ℝ) * Real.pi / 4 = -(Real.pi / 4) := by ring
    rw [this, Real.cos_neg, Real.cos_pi_div_four]
  have hsinM : Real.sin ((-1) * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : (-1 : ℝ) * Real.pi / 4 = -(Real.pi / 4) := by ring
    rw [this, Real.sin_neg, Real.sin_pi_div_four]
  have hconj (s : ℝ) :
      (pauliQuarterRot P s)ᴴ =
        (Real.cos (s * Real.pi / 4) : ℂ) • (1 : Matrix N N ℂ) +
          (Complex.I * (Real.sin (s * Real.pi / 4) : ℂ)) • P := by
    unfold pauliQuarterRot
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH.eq, Complex.star_def, Complex.conj_ofReal,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    simp only [neg_mul, neg_smul, sub_neg_eq_add]
  rw [hconj 1, hconj (-1)]
  unfold pauliQuarterRot
  rw [hcos1, hsin1, hcosM, hsinM]
  set c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hc2 : (2 : ℂ) * (c * c) = 1 := by
    have hR : (2 : ℝ) * ((Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ)) = 1 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith [show (2 : ℝ) * ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) =
        (Real.sqrt 2 * Real.sqrt 2) / 2 by ring]
    dsimp [c]
    have hcast : (((2 : ℝ) * ((Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ)) : ℝ) : ℂ) = (1 : ℂ) := by
      rw [hR]; exact Complex.ofReal_one
    simpa [Complex.ofReal_mul] using hcast
  ext i j
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Complex.ofReal_neg, smul_eq_mul]
  change (c * (c * A i j - Complex.I * c * (P * A) i j) +
          Complex.I * c * (c * (A * P) i j - Complex.I * c * (P * A * P) i j)) -
        (c * (c * A i j - Complex.I * -c * (P * A) i j) +
          Complex.I * -c * (c * (A * P) i j - Complex.I * -c * (P * A * P) i j)) =
      -Complex.I * ((P * A) i j - (A * P) i j)
  calc (c * (c * A i j - Complex.I * c * (P * A) i j) +
          Complex.I * c * (c * (A * P) i j - Complex.I * c * (P * A * P) i j)) -
        (c * (c * A i j - Complex.I * -c * (P * A) i j) +
          Complex.I * -c * (c * (A * P) i j - Complex.I * -c * (P * A * P) i j))
      = ((2 : ℂ) * (c * c)) * (-Complex.I * ((P * A) i j - (A * P) i j)) := by ring
    _ = -Complex.I * ((P * A) i j - (A * P) i j) := by rw [hc2, one_mul]

/-! ## Supplementary Lemmas 5, 6, 7: Entropy contraction and trace-norm decay -/

/-- **Supplementary Lemma 5 (Eqs. 56–57)**:
Iterative relative-entropy contraction under `k` tensor depolarizing layers of probability `p`
with initial bound `D(0) ≤ n`: `D(k) ≤ (1 - p)^(2k) * n`. -/
theorem suppLemma5_depolarizing_entropy_decay {p : ℝ} {n : ℕ}
    (D : ℕ → ℝ) (h0 : D 0 ≤ (n : ℝ))
    (hstep : ∀ k, D (k + 1) ≤ (1 - p) ^ 2 * D k) (k : ℕ) :
    D k ≤ (1 - p) ^ (2 * k) * (n : ℝ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have h1 : D (k + 1) ≤ (1 - p) ^ 2 * ((1 - p) ^ (2 * k) * (n : ℝ)) :=
      (hstep k).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
    have hpow : (1 - p) ^ 2 * ((1 - p) ^ (2 * k) * (n : ℝ)) =
        (1 - p) ^ (2 * (k + 1)) * (n : ℝ) := by
      rw [mul_add, mul_one, pow_add]; ring
    linarith

/-- **Supplementary Lemmas 6 & 7 (Eqs. 58–71)**:
With `c = 1 / (2 ln 2)` and `0 < q ≤ 1`, if per-layer sandwiched 2-Rényi relative entropy
satisfies `D_2(l + 1) ≤ q^(2c) D_2(l)` with `D_2(0) ≤ n`, and quantum Pinsker + Rényi
monotonicity give `‖ρ_l - I/2ⁿ‖₁ ≤ √(2 ln 2 · D_2(l))`, then after `l` noisy steps
`‖ρ_l - I/2ⁿ‖₁ ≤ √(2 ln 2 · n) · q^(c l)`. -/
theorem suppLemma7_trace_norm_decay {q : ℝ} (hq0 : 0 < q) {n : ℕ}
    (D₂ : ℕ → ℝ) (traceNorm : ℕ → ℝ)
    (hD0 : D₂ 0 ≤ (n : ℝ))
    (hstep : ∀ l, D₂ (l + 1) ≤ q ^ (2 * (1 / (2 * Real.log 2))) * D₂ l)
    (hpinsker : ∀ l, traceNorm l ≤ Real.sqrt (2 * Real.log 2 * D₂ l)) (l : ℕ) :
    traceNorm l ≤ Real.sqrt (2 * Real.log 2 * (n : ℝ)) * q ^ ((1 / (2 * Real.log 2)) * (l : ℝ)) := by
  set c : ℝ := 1 / (2 * Real.log 2)
  have hD_decay : ∀ m : ℕ, D₂ m ≤ q ^ (2 * c * (m : ℝ)) * (n : ℝ) := by
    intro m
    induction m with
    | zero => simpa using hD0
    | succ m ih =>
      have hqpow0 : 0 ≤ q ^ (2 * c) := Real.rpow_nonneg (le_of_lt hq0) _
      have h1 : D₂ (m + 1) ≤ q ^ (2 * c) * (q ^ (2 * c * (m : ℝ)) * (n : ℝ)) :=
        (hstep m).trans (mul_le_mul_of_nonneg_left ih hqpow0)
      have hexp : q ^ (2 * c) * q ^ (2 * c * (m : ℝ)) = q ^ (2 * c * ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hq0]
        congr 1; push_cast; ring
      calc D₂ (m + 1) ≤ q ^ (2 * c) * (q ^ (2 * c * (m : ℝ)) * (n : ℝ)) := h1
        _ = (q ^ (2 * c) * q ^ (2 * c * (m : ℝ))) * (n : ℝ) := by ring
        _ = q ^ (2 * c * ((m + 1 : ℕ) : ℝ)) * (n : ℝ) := by rw [hexp]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 2 * Real.log 2 * D₂ l ≤
      (2 * Real.log 2 * (n : ℝ)) * (q ^ (c * (l : ℝ))) ^ 2 := by
    have hsq : (q ^ (c * (l : ℝ))) ^ 2 = q ^ (2 * c * (l : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq0)]
      congr 1; push_cast; ring
    rw [hsq]
    have hm := mul_le_mul_of_nonneg_left (hD_decay l) (by positivity : (0 : ℝ) ≤ 2 * Real.log 2)
    linarith
  calc traceNorm l
      ≤ Real.sqrt (2 * Real.log 2 * D₂ l) := hpinsker l
    _ ≤ Real.sqrt ((2 * Real.log 2 * (n : ℝ)) * (q ^ (c * (l : ℝ))) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = Real.sqrt (2 * Real.log 2 * (n : ℝ)) * Real.sqrt ((q ^ (c * (l : ℝ))) ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (2 * Real.log 2 * (n : ℝ)) * q ^ (c * (l : ℝ)) := by
        rw [Real.sqrt_sq (Real.rpow_nonneg (le_of_lt hq0) _)]

end QatlibQuantumMachineLearning.Papers.NoisePlateau20
