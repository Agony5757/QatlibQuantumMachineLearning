module

public import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.OracleAndTomography
public import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.PrefixSearch
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed Fourier reconstruction and learning quantum Boolean functions (arXiv:2310.02254v3, §4)

Formalizes Section 4 (`c006`) together with Erratum `e002`:
- **Lemma 2.3**: Relationship between Choi distance `choiDist` and phase-minimized
  normalized Hilbert–Schmidt distance.
- **Lemma 4.2**: Estimating Fourier coefficients of a quantum Boolean function
  up to a global sign in `2 |L| - 1` QSQ queries at tolerance `τ² / 2`.
- **Lemma 4.3 & Erratum `e002`**: Exact Born expectation of Eq. (125) on
  `Õ = (√3 / 2) I + (i / 2) O` equals `(√3 + Ô_P)² / 8` rather than the printed
  `/ 4` in Eq. (128) (witnessed explicitly for `n = 1, O = Z`), together with the
  corrected estimator `B̂_P = 2√2 √(max x_P 0) - √3` achieving `|B̂_P - Ô_P| ≤ τ`
  from `|L|` queries at tolerance `τ / 12`.
- **Corollary 4.1, Theorem 4.2, and Theorem 4.3**: End-to-end QSQ learning of
  sparse, low-degree (parameterized by Lemma 4.4's Bohnenblust–Hille bound), and
  low-influence (parameterized by Lemma 4.5's Quantum Friedgut approximation)
  quantum Boolean functions (both up to global sign and exact-sign Heisenberg
  observables).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

open Matrix Finset
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21
  (identityPauliLabel pauliWord_identity)
open ProcessShadow23 (pauli_word_trace_mul)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

/-- A quantum Boolean function is a Hermitian unitary matrix `Aᴴ = A`, `A * A = 1`. -/
def IsQuantumBoolean (A : Matrix (Reg n) (Reg n) ℂ) : Prop :=
  A.IsHermitian ∧ A * A = 1

/-- Bundle a quantum Boolean function as an element of the unitary group. -/
def qbfUnitary (A : Matrix (Reg n) (Reg n) ℂ) (hA : IsQuantumBoolean A) :
    Matrix.unitaryGroup (Reg n) ℂ :=
  ⟨A, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hA.1.eq]
    exact hA.2⟩

/-- Real Pauli Fourier coefficient `Re(Â_p)`. -/
noncomputable def realPauliCoeff (A : Matrix (Reg n) (Reg n) ℂ) (p : Fin n → Fin 4) : ℝ :=
  (pauliCoefficient A p).re

/-- Every Pauli coefficient of a Hermitian matrix is real. -/
theorem pauliCoefficient_eq_ofReal_of_isHermitian {A : Matrix (Reg n) (Reg n) ℂ}
    (hA : A.IsHermitian) (p : Fin n → Fin 4) :
    pauliCoefficient A p = (realPauliCoeff A p : ℂ) := by
  have hstar : star (pauliCoefficient A p) = pauliCoefficient A p := by
    simp only [pauliCoefficient, star_mul', star_pow, star_div₀, star_one]
    have h2 : star (2 : ℂ) = 2 := by simp
    have htr : star (pauliWord p * A).trace = (pauliWord p * A).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, word_adjoint,
        Matrix.trace_mul_comm]
    rw [h2, htr]
  have him := congrArg Complex.im hstar
  simp only [RCLike.star_def, Complex.conj_im] at him
  exact Complex.ext rfl (by simp; linarith)

/-- Real magnitude equals complex norm for Pauli coefficients of Hermitian matrices. -/
theorem norm_pauliCoefficient_eq_abs_of_isHermitian {A : Matrix (Reg n) (Reg n) ℂ}
    (hA : A.IsHermitian) (p : Fin n → Fin 4) :
    ‖pauliCoefficient A p‖ = |realPauliCoeff A p| := by
  rw [pauliCoefficient_eq_ofReal_of_isHermitian hA p, Complex.norm_real, Real.norm_eq_abs]

/-- Pauli coefficient of a Pauli linear combination equals its matching term. -/
theorem pauliCoefficient_sum_pauliWord (L : Finset (Fin n → Fin 4))
    (c : (Fin n → Fin 4) → ℂ) (p : Fin n → Fin 4) :
    pauliCoefficient (∑ q ∈ L, c q • pauliWord q) p = if p ∈ L then c p else 0 := by
  simp only [pauliCoefficient, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  by_cases hp : p ∈ L
  · rw [ite_eq_left hp, Finset.sum_eq_single p]
    · rw [pauli_word_trace_mul, ite_eq_left rfl]
      have hcancel : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
        rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
      linear_combination c p * hcancel
    · intro q _ hqp
      rw [pauli_word_trace_mul, ite_eq_right (Ne.symm hqp), mul_zero]
    · intro h; exact (h hp).elim
  · rw [ite_eq_right hp]
    have hz : (∑ q ∈ L, c q * (pauliWord p * pauliWord q).trace) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hne : p ≠ q := fun heq => hp (heq ▸ hq)
      rw [pauli_word_trace_mul, ite_eq_right hne, mul_zero]
    rw [hz, mul_zero]

/-- Normalized squared Hilbert–Schmidt distance equals the sum of squared Pauli
coefficient differences for arbitrary complex `n`-qubit matrices. -/
theorem norm_hsDistSq_eq_sum_pauli (A B : Matrix (Reg n) (Reg n) ℂ) :
    (1 / 2 : ℝ) ^ n * hsDistSq A B =
      ∑ p : Fin n → Fin 4, ‖pauliCoefficient A p - pauliCoefficient B p‖ ^ 2 := by
  let D : Matrix (Reg n) (Reg n) ℂ := A - B
  have hDcoeff (p : Fin n → Fin 4) :
      pauliCoefficient D p = pauliCoefficient A p - pauliCoefficient B p := by
    simp [D, pauliCoefficient, Matrix.trace_sub, mul_sub]
  have htr_D : ((Dᴴ * D).trace) = (2 : ℂ) ^ n * ∑ p : Fin n → Fin 4,
      ((‖pauliCoefficient D p‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs =>
      rw [show Dᴴ * D = (∑ p, pauliCoefficient D p • pauliWord p)ᴴ *
          (∑ q, pauliCoefficient D q • pauliWord q) by
        rw [← word_expansion D]]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, word_adjoint,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · rw [pauli_word_trace_mul, ite_eq_left rfl, ← mul_assoc, Complex.star_def,
        mul_comm (pauliCoefficient D p), ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, mul_comm]
    · intro q _ hqp
      rw [pauli_word_trace_mul, ite_eq_right hqp, mul_zero]
    · intro h; exact (h (Finset.mem_univ p)).elim
  have hre := congrArg Complex.re htr_D
  have hrhs_re : ((2 : ℂ) ^ n * ∑ p : Fin n → Fin 4, ((‖pauliCoefficient D p‖ ^ 2 : ℝ) : ℂ)).re =
      (2 : ℝ) ^ n * ∑ p : Fin n → Fin 4, ‖pauliCoefficient D p‖ ^ 2 := by
    rw [show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs_re] at hre
  unfold hsDistSq
  change (1 / 2 : ℝ) ^ n * ((Dᴴ * D).trace).re = _
  rw [hre, ← mul_assoc, ← mul_pow]
  norm_num [hDcoeff]

/-- Choi distance `D(U, V) = √(1 - |⟨v(U)|v(V)⟩|²)` between unitaries (Eqs. (17)–(18)). -/
noncomputable def choiDist (U V : Matrix.unitaryGroup (Reg n) ℂ) : ℝ :=
  Real.sqrt (1 - ‖(1 / 2 : ℂ) ^ n * (U.valᴴ * V.val).trace‖ ^ 2)

/-- Lemma 2.3 (Eq. (20)): `D(U, V)² ≤ 2⁻ⁿ ‖U - e^{iθ} V‖₂²` for every phase `θ`
(and in particular `D(U, V)² ≤ 2⁻ⁿ ‖U - ξ V‖₂²` for `ξ ∈ {-1, 1}` as in Eq. (152)). -/
theorem choiDist_sq_le_norm_hs_phase (U V : Matrix.unitaryGroup (Reg n) ℂ) (θ : ℝ) :
    choiDist U V ^ 2 ≤
      (1 / 2 : ℝ) ^ n * hsDistSq U.val (Complex.exp ((θ : ℂ) * Complex.I) • V.val) := by
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hc_mul : star c * c = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc_norm]
    simp
  have hU : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hV : V.valᴴ * V.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.property
  let z : ℂ := (1 / 2 : ℂ) ^ n * (U.valᴴ * V.val).trace
  have hz_le1 : ‖z‖ ≤ 1 := by
    have hdot : z = ∑ p : Fin n → Fin 4, star (pauliCoefficient U.val p) * pauliCoefficient V.val p := by
      have hUexp := word_expansion U.val
      have hVexp := word_expansion V.val
      calc
        z = (1 / 2 : ℂ) ^ n *
            ((∑ p, pauliCoefficient U.val p • pauliWord p)ᴴ *
              (∑ q, pauliCoefficient V.val q • pauliWord q)).trace := by
            simp only [z, ← hUexp, ← hVexp]
        _ = (1 / 2 : ℂ) ^ n * ∑ p, star (pauliCoefficient U.val p) *
              (pauliCoefficient V.val p * (2 : ℂ) ^ n) := by
            simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, word_adjoint,
              Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single p]
            · rw [pauli_word_trace_mul, ite_eq_left rfl]; ring
            · intro q _ hqp
              rw [pauli_word_trace_mul, ite_eq_right hqp, mul_zero]
            · intro h; exact (h (Finset.mem_univ p)).elim
        _ = ∑ p, star (pauliCoefficient U.val p) * pauliCoefficient V.val p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hcancel : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
              rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
            linear_combination (star (pauliCoefficient U.val p) * pauliCoefficient V.val p) * hcancel
    rw [hdot]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n → Fin 4)))
      (fun p => ‖pauliCoefficient U.val p‖) (fun p => ‖pauliCoefficient V.val p‖)
    rw [pauli_mass_one U, pauli_mass_one V, mul_one] at hcs
    have htri : ‖∑ p, star (pauliCoefficient U.val p) * pauliCoefficient V.val p‖ ≤
        ∑ p, ‖pauliCoefficient U.val p‖ * ‖pauliCoefficient V.val p‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
    nlinarith [norm_nonneg (∑ p, star (pauliCoefficient U.val p) * pauliCoefficient V.val p)]
  have hhs_eq :
      (1 / 2 : ℝ) ^ n * hsDistSq U.val (c • V.val) = 2 * (1 - (c * z).re) := by
    have hmat : (U.val - c • V.val)ᴴ * (U.val - c • V.val) =
        (2 : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) - c • (U.valᴴ * V.val) -
          star c • (V.valᴴ * U.val) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hU, hV]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (1 : Matrix (Reg n) (Reg n) ℂ) i j * hc_mul
    have hconj_tr : ((V.valᴴ * U.val).trace) = star ((U.valᴴ * V.val).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have htr : ((U.val - c • V.val)ᴴ * (U.val - c • V.val)).trace =
        (2 : ℂ) * (2 : ℂ) ^ n - (2 : ℂ) * ((c * (U.valᴴ * V.val).trace).re : ℂ) := by
      rw [hmat, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_one, hconj_tr]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, smul_eq_mul]
      have hadd : c * (U.valᴴ * V.val).trace + star c * star ((U.valᴴ * V.val).trace) =
          (2 : ℂ) * ((c * (U.valᴴ * V.val).trace).re : ℂ) := by
        rw [← star_mul', Complex.star_def, Complex.add_conj]
        push_cast; rfl
      linear_combination -hadd
    have hre := congrArg Complex.re htr
    have h2n : ((2 : ℂ) * (2 : ℂ) ^ n).re = 2 * (2 : ℝ) ^ n := by
      rw [show (2 : ℂ) * (2 : ℂ) ^ n = (((2 : ℝ) * (2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have h2r : ((2 : ℂ) * ((c * (U.valᴴ * V.val).trace).re : ℂ)).re =
        2 * (c * (U.valᴴ * V.val).trace).re := by
      rw [show (2 : ℂ) * ((c * (U.valᴴ * V.val).trace).re : ℂ) =
        (((2 : ℝ) * (c * (U.valᴴ * V.val).trace).re : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    rw [Complex.sub_re, h2n, h2r] at hre
    unfold hsDistSq
    rw [hre]
    have hcz : (c * z).re = (1 / 2 : ℝ) ^ n * (c * (U.valᴴ * V.val).trace).re := by
      have : c * z = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * (c * (U.valᴴ * V.val).trace) := by
        simp only [z]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [hcz]
    have hcancel : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
      rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    linear_combination 2 * hcancel
  have hcz_le : (c * z).re ≤ ‖z‖ := by
    calc
      (c * z).re ≤ ‖c * z‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖z‖ := norm_mul _ _
      _ = ‖z‖ := by rw [hc_norm, one_mul]
  rw [choiDist, Real.sq_sqrt (by nlinarith [norm_nonneg z]), hhs_eq]
  nlinarith [norm_nonneg z]

/-! ### Part 1: Lemma 4.2 (Estimating Fourier coefficients up to a global sign) -/

/-- Relative-sign QSQ observable `M⁺ - M⁻ = |v(P*)⟩⟨v(P)| + |v(P)⟩⟨v(P*)|` of Eqs. (110)–(111). -/
noncomputable def signDiffObs (p q : Fin n → Fin 4) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  ((1 / 2 : ℂ) ^ n) •
    (vecMulVec (entries (pauliWord p)) (star (entries (pauliWord q))) +
     vecMulVec (entries (pauliWord q)) (star (entries (pauliWord p))))

/-- For distinct Pauli words `p ≠ q`, `signDiffObs p q` is Hermitian with operator
norm at most 1, and measures `2 Â_p Â_q` on any Hermitian matrix `A`. -/
theorem signDiffObs_spec {p q : Fin n → Fin 4} (hpq : p ≠ q) :
    (signDiffObs p q).IsHermitian ∧
    ‖signDiffObs p q‖ ≤ 1 ∧
    ∀ A : Matrix (Reg n) (Reg n) ℂ, A.IsHermitian →
      (signDiffObs p q * choi A).trace.re = 2 * realPauliCoeff A p * realPauliCoeff A q := by
  have hHerm : (signDiffObs p q).IsHermitian := by
    unfold signDiffObs
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add]
    have hpow : star ((1 / 2 : ℂ) ^ n) = (1 / 2 : ℂ) ^ n := by simp
    have hv (u w : Reg n × Reg n → ℂ) :
        (vecMulVec u (star w))ᴴ = vecMulVec w (star u) := by
      ext i j
      simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
    rw [hpow, hv, hv, add_comm]
  have hNorm : ‖signDiffObs p q‖ ≤ 1 := by
    have hdot (a b : Fin n → Fin 4) :
        star (entries (pauliWord a)) ⬝ᵥ entries (pauliWord b) =
          if a = b then (2 : ℂ) ^ n else 0 := by
      rw [entries_dot, word_adjoint, pauli_word_trace_mul]
    have hsq : signDiffObs p q * signDiffObs p q = choi (pauliWord p) + choi (pauliWord q) := by
      unfold signDiffObs choi
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
        vecMulVec_mul_vecMulVec, hdot q p, hdot q q, hdot p p, hdot p q,
        ite_eq_right (Ne.symm hpq), ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hpq]
      simp only [zero_smul, vecMulVec_zero, zero_add, add_zero, vecMulVec_smul, smul_add,
        smul_smul]
      have hcancel : (1 / 2 : ℂ) ^ n * ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) = (1 / 2 : ℂ) ^ n := by
        rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
      rw [hcancel, add_comm]
    have hsum_eq : choi (pauliWord p) + choi (pauliWord q) = pauliTest {p, q} := by
      unfold pauliTest
      rw [Finset.sum_pair hpq]
    have hstar : ‖star (signDiffObs p q) * signDiffObs p q‖ =
        ‖signDiffObs p q‖ * ‖signDiffObs p q‖ := CStarRing.norm_star_mul_self
    rw [Matrix.star_eq_conjTranspose, hHerm.eq, hsq, hsum_eq] at hstar
    have hle : ‖pauliTest {p, q}‖ ≤ 1 := pauliTest_norm {p, q}
    nlinarith [norm_nonneg (signDiffObs p q)]
  refine ⟨hHerm, hNorm, fun A hA => ?_⟩
  have htr_term (a b : Fin n → Fin 4) :
      (((1 / 2 : ℂ) ^ n • vecMulVec (entries (pauliWord a)) (star (entries (pauliWord b)))) *
        choi A).trace =
      star (pauliCoefficient A a) * pauliCoefficient A b := by
    rw [choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot,
      word_adjoint, vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_vecMulVec]
    have hc : entries (pauliWord a) ⬝ᵥ star (entries A) = star ((pauliWord a * A).trace) := by
      rw [dotProduct_comm, star_dotProduct, entries_dot, word_adjoint]
    rw [hc]
    simp only [pauliCoefficient, smul_eq_mul, star_mul', star_pow, star_div₀, star_one]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2]
    ring
  have htr :
      (signDiffObs p q * choi A).trace =
        star (pauliCoefficient A p) * pauliCoefficient A q +
        star (pauliCoefficient A q) * pauliCoefficient A p := by
    unfold signDiffObs
    rw [smul_add, Matrix.add_mul, Matrix.trace_add, htr_term p q, htr_term q p]
  rw [htr, pauliCoefficient_eq_ofReal_of_isHermitian hA p,
    pauliCoefficient_eq_ofReal_of_isHermitian hA q]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re]
  ring

/-- Relative sign bit assigned to `p` in Lemma 4.2 (`+1` at `pStar` and whenever `diff p ≥ 0`). -/
noncomputable def lemma42SignBit (pStar : Fin n → Fin 4) (diff : (Fin n → Fin 4) → ℝ)
    (p : Fin n → Fin 4) : ℝ :=
  if p = pStar then 1 else if 0 ≤ diff p then 1 else -1

/-- Reconstructed signed Pauli coefficients of Lemma 4.2 relative to reference word `pStar`. -/
noncomputable def lemma42Estimate (pStar : Fin n → Fin 4)
    (magSq diff : (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4) : ℝ :=
  lemma42SignBit pStar diff p * Real.sqrt (max (magSq p) 0)

/-- Lemma 4.2 (Eq. (108)): for any quantum Boolean function `A`, list `L`, `pStar ∈ L`,
and `τ > 0` with `|Â_p| > τ / 2` for all `p ∈ L`, `|L|` magnitude queries at tolerance
`τ²` plus `|L| - 1` relative-sign queries at tolerance `τ² / 2` recover `B̂_p` satisfying:
1. `(|B̂_p| - |Â_p|)² ≤ τ²` for all `p ∈ L`,
2. exact relative sign bits `0 < s_p * s_q ↔ 0 < Â_p * Â_q` for all `p, q ∈ L`,
3. `∃ ξ ∈ {-1, 1}`, `2⁻ⁿ ‖A^{(L)} - ξ B‖₂² ≤ |L| τ²`. -/
theorem lemma42_signed_coeffs_up_to_global_sign (A : Matrix (Reg n) (Reg n) ℂ)
    (hA : IsQuantumBoolean A) (L : Finset (Fin n → Fin 4)) (pStar : Fin n → Fin 4)
    (hpStar : pStar ∈ L) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ p ∈ L, τ / 2 < |realPauliCoeff A p|)
    (magSq diff : (Fin n → Fin 4) → ℝ)
    (hmag : ∀ p ∈ L, accepts (choiState (qbfUnitary A hA)) (pauliTest {p}) (τ ^ 2) (magSq p))
    (hdiff : ∀ p ∈ L, p ≠ pStar →
      accepts (choiState (qbfUnitary A hA)) (signDiffObs pStar p) (τ ^ 2 / 2) (diff p)) :
    let sbit := lemma42SignBit pStar diff
    let Bcoeff := lemma42Estimate pStar magSq diff
    (∀ p ∈ L, (|Bcoeff p| - |realPauliCoeff A p|) ^ 2 ≤ τ ^ 2) ∧
    (∀ p ∈ L, ∀ q ∈ L, (0 < sbit p * sbit q ↔ 0 < realPauliCoeff A p * realPauliCoeff A q)) ∧
    ∃ ξ : ℝ, (ξ = 1 ∨ ξ = -1) ∧
      (1 / 2 : ℝ) ^ n *
        hsDistSq (∑ p ∈ L, pauliCoefficient A p • pauliWord p)
                 ((ξ : ℂ) • ∑ p ∈ L, (Bcoeff p : ℂ) • pauliWord p) ≤
        (L.card : ℝ) * τ ^ 2 := by
  dsimp only
  let sbit := lemma42SignBit pStar diff
  let Bcoeff := lemma42Estimate pStar magSq diff
  have hmag_err (p : Fin n → Fin 4) (hp : p ∈ L) :
      |magSq p - realPauliCoeff A p ^ 2| ≤ τ ^ 2 := by
    have h1 := (one_query_iff (qbfUnitary A hA) {p} (τ ^ 2) (magSq p) (by positivity)).mp (hmag p hp)
    rw [Finset.sum_singleton] at h1
    change |magSq p - ‖pauliCoefficient A p‖ ^ 2| ≤ τ ^ 2 at h1
    rw [norm_pauliCoefficient_eq_abs_of_isHermitian hA.1 p, sq_abs] at h1
    exact h1
  have habs_sbit (p : Fin n → Fin 4) : |sbit p| = 1 := by
    unfold sbit lemma42SignBit
    split_ifs <;> norm_num
  have habs_B (p : Fin n → Fin 4) : |Bcoeff p| = Real.sqrt (max (magSq p) 0) := by
    unfold Bcoeff lemma42Estimate
    rw [abs_mul, habs_sbit, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpart1 (p : Fin n → Fin 4) (hp : p ∈ L) :
      (|Bcoeff p| - |realPauliCoeff A p|) ^ 2 ≤ τ ^ 2 := by
    rw [habs_B]
    have h1 := hmag_err p hp
    have hmax : |max (magSq p) 0 - realPauliCoeff A p ^ 2| ≤ τ ^ 2 := by
      rcases le_total (magSq p) 0 with hle | hge
      · rw [max_eq_right hle]
        have h2 := abs_le.mp h1
        rw [abs_le]
        exact ⟨by linarith, by nlinarith⟩
      · rw [max_eq_left hge]
        exact h1
    have ha : 0 ≤ Real.sqrt (max (magSq p) 0) := Real.sqrt_nonneg _
    have hb : 0 ≤ |realPauliCoeff A p| := abs_nonneg _
    have hsq_diff :
        |Real.sqrt (max (magSq p) 0) ^ 2 - |realPauliCoeff A p| ^ 2| ≤ τ ^ 2 := by
      rw [Real.sq_sqrt (le_max_right _ _), sq_abs]
      exact hmax
    have hfactor :
        (Real.sqrt (max (magSq p) 0) - |realPauliCoeff A p|) ^ 2 ≤
          |Real.sqrt (max (magSq p) 0) ^ 2 - |realPauliCoeff A p| ^ 2| := by
      have hsq_eq : Real.sqrt (max (magSq p) 0) ^ 2 - |realPauliCoeff A p| ^ 2 =
          (Real.sqrt (max (magSq p) 0) - |realPauliCoeff A p|) *
          (Real.sqrt (max (magSq p) 0) + |realPauliCoeff A p|) := by ring
      rw [hsq_eq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
      have hsub_le : abs (Real.sqrt (max (magSq p) 0) - |realPauliCoeff A p|) ≤
          Real.sqrt (max (magSq p) 0) + |realPauliCoeff A p| := by
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      rw [← sq_abs (Real.sqrt (max (magSq p) 0) - |realPauliCoeff A p|), sq]
      exact mul_le_mul_of_nonneg_left hsub_le (abs_nonneg _)
    exact hfactor.trans hsq_diff
  have hrel (p : Fin n → Fin 4) (hp : p ∈ L) :
      0 < sbit p * (realPauliCoeff A pStar * realPauliCoeff A p) := by
    by_cases hpeq : p = pStar
    · subst hpeq
      have h1 : sbit p = 1 := by simp [sbit, lemma42SignBit]
      have h2 := hheavy p hp
      rw [h1, one_mul, ← sq]
      have hne : realPauliCoeff A p ≠ 0 := fun hz => by rw [hz, abs_zero] at h2; linarith
      positivity
    · have hspec := (signDiffObs_spec (Ne.symm hpeq)).2.2 A hA.1
      have herr := (hdiff p hp hpeq).2.2.2
      change |diff p - (signDiffObs pStar p * choi A).trace.re| ≤ τ ^ 2 / 2 at herr
      rw [hspec] at herr
      have hprod_abs : τ ^ 2 / 2 < |2 * realPauliCoeff A pStar * realPauliCoeff A p| := by
        have h1 := hheavy pStar hpStar
        have h2 := hheavy p hp
        rw [show 2 * realPauliCoeff A pStar * realPauliCoeff A p =
          2 * (realPauliCoeff A pStar * realPauliCoeff A p) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
        nlinarith
      have hbounds := abs_le.mp herr
      unfold sbit lemma42SignBit
      rw [ite_eq_right hpeq]
      by_cases hd : 0 ≤ diff p
      · rw [ite_eq_left hd, one_mul]
        by_contra hle
        push Not at hle
        have habs : |2 * realPauliCoeff A pStar * realPauliCoeff A p| =
            -(2 * realPauliCoeff A pStar * realPauliCoeff A p) :=
          abs_of_nonpos (by linarith)
        linarith
      · rw [ite_eq_right hd]
        push Not at hd
        by_contra hle
        push Not at hle
        have hpos : 0 ≤ realPauliCoeff A pStar * realPauliCoeff A p := by linarith
        have habs : |2 * realPauliCoeff A pStar * realPauliCoeff A p| =
            2 * realPauliCoeff A pStar * realPauliCoeff A p :=
          abs_of_nonneg (by linarith)
        linarith
  have hpart2 : ∀ p ∈ L, ∀ q ∈ L,
      (0 < sbit p * sbit q ↔ 0 < realPauliCoeff A p * realPauliCoeff A q) := by
    intro p hp q hq
    have h1 := hrel p hp
    have h2 := hrel q hq
    have hprod : 0 < (sbit p * sbit q) * (realPauliCoeff A pStar ^ 2) *
        (realPauliCoeff A p * realPauliCoeff A q) := by
      have hmul := mul_pos h1 h2
      linarith [show (sbit p * (realPauliCoeff A pStar * realPauliCoeff A p)) *
          (sbit q * (realPauliCoeff A pStar * realPauliCoeff A q)) =
          (sbit p * sbit q) * (realPauliCoeff A pStar ^ 2) *
          (realPauliCoeff A p * realPauliCoeff A q) by ring]
    have hpS_pos : 0 < realPauliCoeff A pStar ^ 2 := by
      have h := hheavy pStar hpStar
      have hne : realPauliCoeff A pStar ≠ 0 := fun hz => by rw [hz, abs_zero] at h; linarith
      positivity
    constructor
    · intro hs
      have h12 : 0 < (sbit p * sbit q) * (realPauliCoeff A pStar ^ 2) := mul_pos hs hpS_pos
      nlinarith
    · intro ha
      have h12 : 0 < (realPauliCoeff A pStar ^ 2) * (realPauliCoeff A p * realPauliCoeff A q) :=
        mul_pos hpS_pos ha
      nlinarith
  let ξ : ℝ := if 0 ≤ realPauliCoeff A pStar then 1 else -1
  have hξ_pm : ξ = 1 ∨ ξ = -1 := by unfold ξ; split_ifs <;> simp
  have hξ_sign (p : Fin n → Fin 4) (hp : p ∈ L) :
      0 < (ξ * sbit p) * realPauliCoeff A p := by
    have h1 := hrel p hp
    have hne : realPauliCoeff A pStar ≠ 0 := by
      have h := hheavy pStar hpStar
      intro hz; rw [hz, abs_zero] at h; linarith
    unfold ξ
    split_ifs with hge
    · have hpos : 0 < realPauliCoeff A pStar := lt_of_le_of_ne hge (Ne.symm hne)
      rw [one_mul]
      have : 0 < realPauliCoeff A pStar * (sbit p * realPauliCoeff A p) := by linarith
      nlinarith
    · push Not at hge
      have : 0 < (-realPauliCoeff A pStar) * ((-1 * sbit p) * realPauliCoeff A p) := by linarith
      nlinarith
  refine ⟨hpart1, hpart2, ξ, hξ_pm, ?_⟩
  rw [norm_hsDistSq_eq_sum_pauli]
  have hBsmul : (ξ : ℂ) • ∑ p ∈ L, (Bcoeff p : ℂ) • pauliWord p =
      ∑ p ∈ L, ((ξ * Bcoeff p : ℝ) : ℂ) • pauliWord p := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul, Complex.ofReal_mul]
  rw [hBsmul]
  have hterm (p : Fin n → Fin 4) :
      ‖pauliCoefficient (∑ q ∈ L, pauliCoefficient A q • pauliWord q) p -
        pauliCoefficient (∑ q ∈ L, ((ξ * Bcoeff q : ℝ) : ℂ) • pauliWord q) p‖ ^ 2 =
      if p ∈ L then (realPauliCoeff A p - ξ * Bcoeff p) ^ 2 else 0 := by
    rw [pauliCoefficient_sum_pauliWord, pauliCoefficient_sum_pauliWord]
    by_cases hp : p ∈ L
    · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp,
        pauliCoefficient_eq_ofReal_of_isHermitian hA.1 p, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [hp]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  calc
    ∑ p ∈ L, (realPauliCoeff A p - ξ * Bcoeff p) ^ 2
        ≤ ∑ p ∈ L, τ ^ 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hsame : (realPauliCoeff A p - ξ * Bcoeff p) ^ 2 =
          (|Bcoeff p| - |realPauliCoeff A p|) ^ 2 := by
        have hxs := hξ_sign p hp
        have hsq_ξs : (ξ * sbit p) ^ 2 = 1 := by
          rcases hξ_pm with h1 | h1 <;> unfold sbit lemma42SignBit <;> split_ifs <;> norm_num [h1]
        have habs_mul : |ξ * Bcoeff p| = |Bcoeff p| := by
          rw [abs_mul]
          rcases hξ_pm with h1 | h1 <;> simp [h1]
        have hnonneg : 0 ≤ (ξ * Bcoeff p) * realPauliCoeff A p := by
          have : (ξ * Bcoeff p) * realPauliCoeff A p =
              Real.sqrt (max (magSq p) 0) * ((ξ * sbit p) * realPauliCoeff A p) := by
            unfold Bcoeff lemma42Estimate; ring
          rw [this]
          exact mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hxs)
        have hprod_eq : (ξ * Bcoeff p) * realPauliCoeff A p =
            |Bcoeff p| * |realPauliCoeff A p| := by
          rw [← habs_mul, ← abs_mul, abs_of_nonneg hnonneg]
        have hsq_B : (ξ * Bcoeff p) ^ 2 = |Bcoeff p| ^ 2 := by
          rw [← sq_abs (ξ * Bcoeff p), habs_mul]
        nlinarith [sq_abs (realPauliCoeff A p)]
      rw [hsame]
      exact hpart1 p hp
    _ = (L.card : ℝ) * τ ^ 2 := by simp

/-! ### Part 2: Lemma 4.3 and Erratum `e002` (Signed Heisenberg Pauli coefficients) -/

/-- Phase-shifted unitary `Õ = (√3 / 2) I + (i / 2) O` of Eqs. (121)–(122). -/
noncomputable def phaseShiftMat (O : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (Reg n) (Reg n) ℂ :=
  ((Real.sqrt 3 / 2 : ℝ) : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + (Complex.I / 2) • O

/-- For any quantum Boolean function `O`, `phaseShiftMat O` is unitary. -/
noncomputable def phaseShiftUnitary (O : Matrix (Reg n) (Reg n) ℂ) (hO : IsQuantumBoolean O) :
    Matrix.unitaryGroup (Reg n) ℂ :=
  ⟨phaseShiftMat O, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    unfold phaseShiftMat
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hO.1.eq]
    have hconj1 : star ((Real.sqrt 3 / 2 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by simp
    have hconj2 : star (Complex.I / 2 : ℂ) = -(Complex.I / 2) := by
      simp [neg_div]
    rw [hconj1, hconj2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hO.2]
    have hsq3 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) +
        (-(Complex.I / 2)) * (Complex.I / 2) = 1 := by
      rw [← Complex.ofReal_mul]
      have hr : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = (3 / 4 : ℝ) := by
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [hr]
      ring_nf
      norm_num [Complex.I_sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_mul, smul_eq_mul]
    linear_combination (1 : Matrix (Reg n) (Reg n) ℂ) i j * hsq3⟩

/-- Pauli expansion coefficients of `phaseShiftMat O` when `O` is traceless (Eq. (122)). -/
theorem pauliCoefficient_phaseShift (O : Matrix (Reg n) (Reg n) ℂ)
    (htr : O.trace = 0) (p : Fin n → Fin 4) :
    pauliCoefficient (phaseShiftMat O) p =
      if p = identityPauliLabel n then ((Real.sqrt 3 / 2 : ℝ) : ℂ)
      else (Complex.I / 2) * pauliCoefficient O p := by
  unfold phaseShiftMat pauliCoefficient
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  by_cases hp : p = identityPauliLabel n
  · subst hp
    rw [ite_eq_left rfl, pauliWord_identity, Matrix.one_mul, htr, mul_zero, add_zero,
      Matrix.trace_one]
    have hcancel : (1 / 2 : ℂ) ^ n * (Fintype.card (Reg n) : ℂ) = 1 := by
      simp [one_div, inv_pow]
    linear_combination ((Real.sqrt 3 / 2 : ℝ) : ℂ) * hcancel
  · rw [ite_eq_right hp]
    have hp0 : (pauliWord p).trace = 0 := by
      simpa [pauliWord_identity, hp] using pauli_word_trace_mul p (identityPauliLabel n)
    rw [hp0, mul_zero, zero_add]
    ring

/-- Rank-1 interference observable `M̃ = (1/2) (|v(I)⟩ + i|v(P)⟩)(⟨v(I)| - i⟨v(P)|)` of Eq. (125). -/
noncomputable def heisenbergSignObs (p : Fin n → Fin 4) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  ((1 / 2 : ℂ) ^ (n + 1)) •
    vecMulVec (entries (1 : Matrix (Reg n) (Reg n) ℂ) + Complex.I • entries (pauliWord p))
      (star (entries (1 : Matrix (Reg n) (Reg n) ℂ) + Complex.I • entries (pauliWord p)))

/-- Erratum `e002` & exact Eq. (125) evaluation: for any `p ≠ I` and any traceless
Hermitian `O`, `heisenbergSignObs p` is an orthogonal projection (`‖M̃‖ ≤ 1`) whose
exact expectation on `choi (phaseShiftMat O)` is `(√3 + Ô_p)² / 8` (half of the
paper's printed `(√3 + Ô_p)² / 4` in Eq. (128)). -/
theorem lemma43_eq128_exact {p : Fin n → Fin 4} (hp : p ≠ identityPauliLabel n) :
    (heisenbergSignObs p).IsHermitian ∧
    ‖heisenbergSignObs p‖ ≤ 1 ∧
    ∀ O : Matrix (Reg n) (Reg n) ℂ, O.IsHermitian → O.trace = 0 →
      (heisenbergSignObs p * choi (phaseShiftMat O)).trace.re =
        (Real.sqrt 3 + realPauliCoeff O p) ^ 2 / 8 := by
  let u : Reg n × Reg n → ℂ :=
    entries (1 : Matrix (Reg n) (Reg n) ℂ) + Complex.I • entries (pauliWord p)
  have hPos : (heisenbergSignObs p).PosSemidef := by
    unfold heisenbergSignObs
    exact (Matrix.posSemidef_vecMulVec_self_star u).smul (by simp)
  have hHerm : (heisenbergSignObs p).IsHermitian := hPos.isHermitian
  have hu_dot : star u ⬝ᵥ u = (2 : ℂ) ^ (n + 1) := by
    have h11 : star (entries (1 : Matrix (Reg n) (Reg n) ℂ)) ⬝ᵥ
        entries (1 : Matrix (Reg n) (Reg n) ℂ) = (2 : ℂ) ^ n := by
      rw [entries_dot, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one]; simp
    have hpp : star (entries (pauliWord p)) ⬝ᵥ entries (pauliWord p) = (2 : ℂ) ^ n := by
      rw [entries_dot, word_adjoint, pauli_word_trace_mul, ite_eq_left rfl]
    have h1p : star (entries (1 : Matrix (Reg n) (Reg n) ℂ)) ⬝ᵥ entries (pauliWord p) = 0 := by
      rw [entries_dot, Matrix.conjTranspose_one, Matrix.one_mul]
      simpa [pauliWord_identity, hp] using pauli_word_trace_mul p (identityPauliLabel n)
    have hp1 : star (entries (pauliWord p)) ⬝ᵥ entries (1 : Matrix (Reg n) (Reg n) ℂ) = 0 := by
      rw [entries_dot, word_adjoint, Matrix.mul_one]
      simpa [pauliWord_identity, hp] using pauli_word_trace_mul p (identityPauliLabel n)
    simp only [u, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, h11, hpp, h1p, hp1, smul_eq_mul, mul_zero, zero_add, add_zero]
    have hI : Complex.I * star Complex.I = 1 := by simp
    rw [← mul_assoc, hI, one_mul, pow_succ]
    ring
  have hNorm : ‖heisenbergSignObs p‖ ≤ 1 := by
    have hproj : heisenbergSignObs p * heisenbergSignObs p = heisenbergSignObs p := by
      unfold heisenbergSignObs
      change (((1 / 2 : ℂ) ^ (n + 1)) • vecMulVec u (star u)) *
          (((1 / 2 : ℂ) ^ (n + 1)) • vecMulVec u (star u)) =
          ((1 / 2 : ℂ) ^ (n + 1)) • vecMulVec u (star u)
      rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hu_dot,
        vecMulVec_smul, smul_smul, smul_smul]
      have hc : (1 / 2 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) * (2 : ℂ) ^ (n + 1) =
          (1 / 2 : ℂ) ^ (n + 1) := by
        rw [mul_assoc, one_div, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
      rw [hc]
    have hstar : ‖star (heisenbergSignObs p) * heisenbergSignObs p‖ =
        ‖heisenbergSignObs p‖ * ‖heisenbergSignObs p‖ := CStarRing.norm_star_mul_self
    rw [Matrix.star_eq_conjTranspose, hHerm.eq, hproj] at hstar
    nlinarith [norm_nonneg (heisenbergSignObs p)]
  refine ⟨hHerm, hNorm, fun O hO htr => ?_⟩
  have hinner : star u ⬝ᵥ entries (phaseShiftMat O) =
      (2 : ℂ) ^ n * (((Real.sqrt 3 + realPauliCoeff O p) / 2 : ℝ) : ℂ) := by
    have h1_dot : star (entries (1 : Matrix (Reg n) (Reg n) ℂ)) ⬝ᵥ entries (phaseShiftMat O) =
        (2 : ℂ) ^ n * pauliCoefficient (phaseShiftMat O) (identityPauliLabel n) := by
      rw [entries_dot, Matrix.conjTranspose_one, Matrix.one_mul, pauliCoefficient,
        pauliWord_identity, Matrix.one_mul]
      have hcancel : (2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n = 1 := by
        rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      linear_combination (phaseShiftMat O).trace * hcancel.symm
    have hp_dot : star (entries (pauliWord p)) ⬝ᵥ entries (phaseShiftMat O) =
        (2 : ℂ) ^ n * pauliCoefficient (phaseShiftMat O) p := by
      rw [entries_dot, word_adjoint, pauliCoefficient]
      have hcancel : (2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n = 1 := by
        rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      linear_combination (pauliWord p * phaseShiftMat O).trace * hcancel.symm
    simp only [u, star_add, star_smul, add_dotProduct, smul_dotProduct, h1_dot, hp_dot,
      smul_eq_mul, pauliCoefficient_phaseShift O htr, ite_eq_right hp,
      pauliCoefficient_eq_ofReal_of_isHermitian hO p]
    have hI : star Complex.I * (Complex.I / 2) = (1 / 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_I, neg_mul, mul_div_assoc', Complex.I_mul_I]
      ring
    have h2 : star Complex.I * ((2 : ℂ) ^ n * ((Complex.I / 2) * (realPauliCoeff O p : ℂ))) =
        (2 : ℂ) ^ n * ((1 / 2 : ℂ) * (realPauliCoeff O p : ℂ)) := by
      linear_combination ((2 : ℂ) ^ n * (realPauliCoeff O p : ℂ)) * hI
    rw [h2]
    push_cast
    ring
  have htr_val :
      (heisenbergSignObs p * choi (phaseShiftMat O)).trace =
        (((Real.sqrt 3 + realPauliCoeff O p) ^ 2 / 8 : ℝ) : ℂ) := by
    unfold heisenbergSignObs choi
    change (((1 / 2 : ℂ) ^ (n + 1)) • vecMulVec u (star u) *
        ((1 / 2 : ℂ) ^ n • vecMulVec (entries (phaseShiftMat O))
          (star (entries (phaseShiftMat O))))).trace = _
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hinner,
      vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_vecMulVec]
    have hconj : u ⬝ᵥ star (entries (phaseShiftMat O)) =
        star (star u ⬝ᵥ entries (phaseShiftMat O)) := by
      rw [star_dotProduct, star_star, dotProduct_comm]
    rw [hconj, hinner, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal,
      map_ofNat]
    simp only [smul_eq_mul, pow_succ]
    have hcancel : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
      rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    push_cast
    have hpow2 : ((1 / 2 : ℂ) ^ n) ^ 2 * ((2 : ℂ) ^ n) ^ 2 = 1 := by
      rw [← mul_pow, hcancel, one_pow]
    linear_combination
      (((Real.sqrt 3 : ℂ) + (realPauliCoeff O p : ℂ)) ^ 2 / 8) * hpow2
  rw [htr_val, Complex.ofReal_re]

/-- Erratum `e002` concrete witness (`n = 1`, `O = Z`): the true Born expectation of
Eq. (125) on `Õ = (√3 / 2) I + (i / 2) Z` is `(√3 + 1)² / 8`, strictly different
from the printed `(√3 + 1)² / 4` of Eq. (128). -/
theorem lemma43_eq128_counterexample :
    let pZ : Fin 1 → Fin 4 := fun _ => 3
    let OZ : Matrix (Reg 1) (Reg 1) ℂ := pauliWord pZ
    realPauliCoeff OZ pZ = 1 ∧
    (heisenbergSignObs pZ * choi (phaseShiftMat OZ)).trace.re = (Real.sqrt 3 + 1) ^ 2 / 8 ∧
    (heisenbergSignObs pZ * choi (phaseShiftMat OZ)).trace.re ≠ (Real.sqrt 3 + 1) ^ 2 / 4 := by
  let pZ : Fin 1 → Fin 4 := fun _ => 3
  let OZ : Matrix (Reg 1) (Reg 1) ℂ := pauliWord pZ
  have hpZ : pZ ≠ identityPauliLabel 1 := fun h => by
    have := congrFun h 0
    norm_num [pZ, identityPauliLabel] at this
  have htr : OZ.trace = 0 := by
    simpa [OZ, pauliWord_identity, hpZ] using pauli_word_trace_mul pZ (identityPauliLabel 1)
  have hcoeff : realPauliCoeff OZ pZ = 1 := by
    unfold realPauliCoeff pauliCoefficient OZ
    rw [pauli_word_trace_mul, ite_eq_left rfl]
    norm_num
  have hexact := (lemma43_eq128_exact hpZ).2.2 OZ (word_adjoint pZ) htr
  rw [hcoeff] at hexact
  refine ⟨hcoeff, hexact, ?_⟩
  rw [hexact]
  have hpos : 0 < (Real.sqrt 3 + 1) ^ 2 := by positivity
  linarith

/-- Corrected signed coefficient estimator for Lemma 4.3:
`B̂_p = 2 √2 √(max x_p 0) - √3`. -/
noncomputable def lemma43CorrectedEstimate (x : (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4) : ℝ :=
  2 * Real.sqrt 2 * Real.sqrt (max (x p) 0) - Real.sqrt 3

/-- Corrected Lemma 4.3 (Eq. (123)): for any traceless quantum Boolean function `O`
(such as `U† Q U` for non-identity Pauli `Q`), querying `QStat_{Õ}` on
`heisenbergSignObs p` for each `p ∈ L` (`I ∉ L`) with tolerance `τ / 12` yields
`B̂_p = 2 √2 √(max x_p 0) - √3` satisfying `|B̂_p - Ô_p| ≤ τ` and
`2⁻ⁿ ‖O^{(L)} - B‖₂² ≤ |L| τ²`. -/
theorem lemma43_signed_heisenberg_coeffs_corrected (O : Matrix (Reg n) (Reg n) ℂ)
    (hO : IsQuantumBoolean O) (htr : O.trace = 0)
    (L : Finset (Fin n → Fin 4)) (hnoId : identityPauliLabel n ∉ L)
    (τ : ℝ) (hτ : 0 < τ) (x : (Fin n → Fin 4) → ℝ)
    (hacc : ∀ p ∈ L, accepts (choiState (phaseShiftUnitary O hO))
      (heisenbergSignObs p) (τ / 12) (x p)) :
    let Bcoeff := lemma43CorrectedEstimate x
    (∀ p ∈ L, |Bcoeff p - realPauliCoeff O p| ≤ τ) ∧
    (1 / 2 : ℝ) ^ n *
      hsDistSq (∑ p ∈ L, pauliCoefficient O p • pauliWord p)
               (∑ p ∈ L, (Bcoeff p : ℂ) • pauliWord p) ≤
      (L.card : ℝ) * τ ^ 2 := by
  dsimp only
  let Bcoeff := lemma43CorrectedEstimate x
  have hOabs (p : Fin n → Fin 4) : |realPauliCoeff O p| ≤ 1 := by
    have h1 : ‖pauliCoefficient (qbfUnitary O hO).val p‖ ^ 2 ≤ 1 := by
      rw [← pauli_mass_one (qbfUnitary O hO)]
      exact Finset.single_le_sum (f := fun q => ‖pauliCoefficient (qbfUnitary O hO).val q‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    change ‖pauliCoefficient O p‖ ^ 2 ≤ 1 at h1
    rw [norm_pauliCoefficient_eq_abs_of_isHermitian hO.1 p] at h1
    nlinarith [abs_nonneg (realPauliCoeff O p)]
  have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    have hsq : (17 / 10 : ℝ) ^ 2 < 3 := by norm_num
    have h := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hsqrt2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
    have hsq : (14 / 10 : ℝ) ^ 2 < 2 := by norm_num
    have h := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hpoint (p : Fin n → Fin 4) (hp : p ∈ L) : |Bcoeff p - realPauliCoeff O p| ≤ τ := by
    have hpne : p ≠ identityPauliLabel n := fun h => hnoId (h ▸ hp)
    have herr := (hacc p hp).2.2.2
    change |x p - (heisenbergSignObs p * choi (phaseShiftMat O)).trace.re| ≤ τ / 12 at herr
    rw [(lemma43_eq128_exact hpne).2.2 O hO.1 htr] at herr
    let μ : ℝ := (Real.sqrt 3 + realPauliCoeff O p) ^ 2 / 8
    have hμ_nonneg : 0 ≤ μ := by positivity
    have hsum_pos : (7 / 10 : ℝ) ≤ Real.sqrt 3 + realPauliCoeff O p := by
      linarith [(abs_le.mp (hOabs p)).1]
    have hsqrt_μ : 2 * Real.sqrt 2 * Real.sqrt μ = Real.sqrt 3 + realPauliCoeff O p := by
      have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hsq : (2 * Real.sqrt 2 * Real.sqrt μ) ^ 2 = (Real.sqrt 3 + realPauliCoeff O p) ^ 2 := by
        rw [mul_pow, h8, Real.sq_sqrt hμ_nonneg]
        unfold μ; ring
      have hnn1 : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt μ := by positivity
      have hnn2 : 0 ≤ Real.sqrt 3 + realPauliCoeff O p := by linarith
      nlinarith
    have hmax_err : |max (x p) 0 - μ| ≤ τ / 12 := by
      have herr' : |x p - μ| ≤ τ / 12 := herr
      rcases le_total (x p) 0 with hle | hge
      · rw [max_eq_right hle]
        have h2 := abs_le.mp herr'
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      · rw [max_eq_left hge]
        exact herr'
    have hdiff_eq :
        Bcoeff p - realPauliCoeff O p =
          2 * Real.sqrt 2 * (Real.sqrt (max (x p) 0) - Real.sqrt μ) := by
      unfold Bcoeff lemma43CorrectedEstimate
      linarith [hsqrt_μ]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
    have hprod_id :
        (Real.sqrt (max (x p) 0) - Real.sqrt μ) * (Real.sqrt (max (x p) 0) + Real.sqrt μ) =
          max (x p) 0 - μ := by
      have h1 : Real.sqrt (max (x p) 0) ^ 2 = max (x p) 0 := Real.sq_sqrt (le_max_right _ _)
      have h2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_nonneg
      nlinarith
    have hden_pos : (0 : ℝ) < Real.sqrt (max (x p) 0) + Real.sqrt μ := by
      have hμp : (0 : ℝ) < Real.sqrt μ := by
        have h2p : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
        nlinarith [hsqrt_μ, hsum_pos]
      linarith [Real.sqrt_nonneg (max (x p) 0)]
    have hdenom_lb : 2 * Real.sqrt 2 * (Real.sqrt (max (x p) 0) + Real.sqrt μ) ≥ 7 / 10 := by
      have hnn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (max (x p) 0) := by positivity
      linarith [hsqrt_μ, hsum_pos]
    have h8_eq : 8 * |max (x p) 0 - μ| =
        (2 * Real.sqrt 2 * |Real.sqrt (max (x p) 0) - Real.sqrt μ|) *
        (2 * Real.sqrt 2 * (Real.sqrt (max (x p) 0) + Real.sqrt μ)) := by
      have h8 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
        have : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        linarith [sq (2 * Real.sqrt 2)]
      rw [← hprod_id, abs_mul, abs_of_pos hden_pos]
      linear_combination |Real.sqrt (max (x p) 0) - Real.sqrt μ| *
        (Real.sqrt (max (x p) 0) + Real.sqrt μ) * h8.symm
    have h8_le : 8 * |max (x p) 0 - μ| ≤ 8 * (τ / 12) := by linarith
    nlinarith [abs_nonneg (Real.sqrt (max (x p) 0) - Real.sqrt μ)]
  refine ⟨hpoint, ?_⟩
  rw [norm_hsDistSq_eq_sum_pauli]
  have hterm (p : Fin n → Fin 4) :
      ‖pauliCoefficient (∑ q ∈ L, pauliCoefficient O q • pauliWord q) p -
        pauliCoefficient (∑ q ∈ L, (Bcoeff q : ℂ) • pauliWord q) p‖ ^ 2 =
      if p ∈ L then (realPauliCoeff O p - Bcoeff p) ^ 2 else 0 := by
    rw [pauliCoefficient_sum_pauliWord, pauliCoefficient_sum_pauliWord]
    by_cases hp : p ∈ L
    · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp,
        pauliCoefficient_eq_ofReal_of_isHermitian hO.1 p, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [hp]
  have hsum_eq :
      ∑ p : Fin n → Fin 4,
        ‖pauliCoefficient (∑ q ∈ L, pauliCoefficient O q • pauliWord q) p -
          pauliCoefficient (∑ q ∈ L, (Bcoeff q : ℂ) • pauliWord q) p‖ ^ 2 =
      ∑ p ∈ L, (realPauliCoeff O p - Bcoeff p) ^ 2 := by
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum_eq]
  calc
    ∑ p ∈ L, (realPauliCoeff O p - Bcoeff p) ^ 2
        ≤ ∑ _p ∈ L, τ ^ 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h1 := hpoint p hp
      rw [abs_sub_comm] at h1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at hsq
    _ = (L.card : ℝ) * τ ^ 2 := by simp

/-! ### Part 3: Corollary 4.1, Theorem 4.2, and Theorem 4.3 -/

/-- Helper: decomposing `2⁻ⁿ ‖A - ξ B‖₂²` into truncation tail outside `L` plus
estimation error inside `L` (Eqs. (138), (153), (169)). -/
theorem norm_hsDistSq_decomp_of_supported (A : Matrix (Reg n) (Reg n) ℂ)
    (L : Finset (Fin n → Fin 4)) (B : Matrix (Reg n) (Reg n) ℂ)
    (hBsupp : ∀ p, p ∉ L → pauliCoefficient B p = 0) :
    (1 / 2 : ℝ) ^ n * hsDistSq A B =
      (∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2) +
      (1 / 2 : ℝ) ^ n * hsDistSq (∑ p ∈ L, pauliCoefficient A p • pauliWord p) B := by
  rw [norm_hsDistSq_eq_sum_pauli, norm_hsDistSq_eq_sum_pauli]
  rw [← Finset.sum_sdiff (Finset.subset_univ L)]
  have h1 :
      (∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p - pauliCoefficient B p‖ ^ 2) =
      ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hBsupp p (Finset.mem_sdiff.mp hp).2, sub_zero]
  have h2 :
      (∑ p : Fin n → Fin 4,
        ‖pauliCoefficient (∑ q ∈ L, pauliCoefficient A q • pauliWord q) p -
          pauliCoefficient B p‖ ^ 2) =
      ∑ p ∈ L, ‖pauliCoefficient A p - pauliCoefficient B p‖ ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ L)]
    have hzero :
        (∑ p ∈ Finset.univ \ L,
          ‖pauliCoefficient (∑ q ∈ L, pauliCoefficient A q • pauliWord q) p -
            pauliCoefficient B p‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : p ∉ L := (Finset.mem_sdiff.mp hp).2
      rw [pauliCoefficient_sum_pauliWord, ite_eq_right hnot, hBsupp p hnot, sub_zero,
        norm_zero, zero_pow (by decide)]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [pauliCoefficient_sum_pauliWord, ite_eq_left hp]
  rw [h1, h2]

/-- Extract the Pauli word set from Goldreich–Levin's `search` output. -/
noncomputable def searchWords (n : ℕ) (a : List (Fin 4) → ℝ) (γ : ℝ) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter fun p => List.ofFn p ∈ (search a γ n).1

theorem mem_searchWords_iff (a : List (Fin 4) → ℝ) (γ : ℝ) (p : Fin n → Fin 4) :
    p ∈ searchWords n a γ ↔ List.ofFn p ∈ (search a γ n).1 := by
  simp [searchWords]

theorem card_searchWords_le_frontier (a : List (Fin 4) → ℝ) (γ : ℝ) :
    (searchWords n a γ).card ≤ (search a γ n).1.card := by
  have hinj : Function.Injective (List.ofFn : (Fin n → Fin 4) → List (Fin 4)) :=
    List.ofFn_injective
  have hsub : (searchWords n a γ).image List.ofFn ⊆ (search a γ n).1 := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    exact (mem_searchWords_iff a γ p).mp hp
  calc
    (searchWords n a γ).card = ((searchWords n a γ).image List.ofFn).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (search a γ n).1.card := Finset.card_le_card hsub

/-- Parseval cardinality bound for any list of heavy Pauli words of a unitary:
if every `p ∈ L` has `‖Â_p‖ ≥ γ / 2`, then `|L| ≤ 4 / γ²` (Lemma 4.1 / Eq. (146)). -/
theorem card_le_four_div_sq_of_heavy (U : Matrix.unitaryGroup (Reg n) ℂ)
    (L : Finset (Fin n → Fin 4)) {γ : ℝ} (hγ : 0 < γ)
    (hheavy : ∀ p ∈ L, γ / 2 ≤ ‖pauliCoefficient U.val p‖) :
    (L.card : ℝ) ≤ 4 / γ ^ 2 := by
  have hsum : (L.card : ℝ) * (γ / 2) ^ 2 ≤ 1 := by
    calc
      (L.card : ℝ) * (γ / 2) ^ 2 = ∑ _p ∈ L, (γ / 2) ^ 2 := by simp
      _ ≤ ∑ p ∈ L, ‖pauliCoefficient U.val p‖ ^ 2 :=
        Finset.sum_le_sum fun p hp => pow_le_pow_left₀ (by positivity) (hheavy p hp) 2
      _ ≤ ∑ p : Fin n → Fin 4, ‖pauliCoefficient U.val p‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = 1 := pauli_mass_one U
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Corollary 4.1, Part 1 (Eq. (133)): learning an `S`-sparse quantum Boolean function
`A` via Goldreich–Levin (`16 n / γ²` queries at tolerance `γ² / 4`) followed by
Lemma 4.2 (`2 |L|` queries at tolerance `τ² / 2` with `τ = γ / 2`) with
`γ = ε / (2 √|S|)` achieves `min_{ξ ∈ {-1, 1}} 2⁻ⁿ ‖A - ξ B‖₂² ≤ ε²` using at most
`64 n |S| / ε²` GL queries plus at most `2 |S|` Lemma 4.2 queries at tolerance
`≥ ε² / (32 |S|)`. -/
theorem corollary41_sparse_qbf_up_to_sign (A : Matrix (Reg n) (Reg n) ℂ)
    (hA : IsQuantumBoolean A) (S : Finset (Fin n → Fin 4)) (hS : S.Nonempty)
    (hsupp : ∀ p, p ∉ S → pauliCoefficient A p = 0)
    (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 2 * Real.sqrt (S.card : ℝ))
    (a : List (Fin 4) → ℝ) (magSq diff : (Fin n → Fin 4) → ℝ)
    (hGL : ValidReplies (qbfUnitary A hA) (ε / (2 * Real.sqrt (S.card : ℝ))) a)
    (hmag : ∀ p ∈ searchWords n a (ε / (2 * Real.sqrt (S.card : ℝ))),
      accepts (choiState (qbfUnitary A hA)) (pauliTest {p})
        ((ε / (2 * Real.sqrt (S.card : ℝ)) / 2) ^ 2) (magSq p))
    (hdiff : ∀ pStar ∈ searchWords n a (ε / (2 * Real.sqrt (S.card : ℝ))),
      ∀ p ∈ searchWords n a (ε / (2 * Real.sqrt (S.card : ℝ))), p ≠ pStar →
        accepts (choiState (qbfUnitary A hA)) (signDiffObs pStar p)
          ((ε / (2 * Real.sqrt (S.card : ℝ)) / 2) ^ 2 / 2) (diff p)) :
    let γ := ε / (2 * Real.sqrt (S.card : ℝ))
    let L := searchWords n a γ
    ((search a γ n).2 : ℝ) ≤ 64 * n * (S.card : ℝ) / ε ^ 2 ∧
    L.card ≤ S.card ∧
    ∃ B : Matrix (Reg n) (Reg n) ℂ, ∃ ξ : ℝ, (ξ = 1 ∨ ξ = -1) ∧
      (1 / 2 : ℝ) ^ n * hsDistSq A ((ξ : ℂ) • B) ≤ ε ^ 2 := by
  dsimp only
  let γ : ℝ := ε / (2 * Real.sqrt (S.card : ℝ))
  let L : Finset (Fin n → Fin 4) := searchWords n a γ
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsqrtS_pos : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr hScard_pos
  have hγ_pos : 0 < γ := div_pos hε (by positivity)
  have hγ_le1 : γ ≤ 1 := (div_le_one (by positivity)).mpr hε_le
  obtain ⟨hGLcount, hGLcomplete, hGLsound⟩ := goldreich_levin_qsq hGL hγ_pos hγ_le1
  have hLsubS : L ⊆ S := by
    intro p hp
    by_contra hnot
    have hlow := hGLsound p ((mem_searchWords_iff a γ p).mp hp)
    have hz : pauliCoefficient (qbfUnitary A hA).val p = 0 := hsupp p hnot
    rw [hz, norm_zero] at hlow
    linarith
  have hLcard : L.card ≤ S.card := Finset.card_le_card hLsubS
  have hcount_bound : ((search a γ n).2 : ℝ) ≤ 64 * n * (S.card : ℝ) / ε ^ 2 := by
    have hγsq : γ ^ 2 = ε ^ 2 / (4 * (S.card : ℝ)) := by
      unfold γ
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hScard_pos)]
      ring
    have heq : 16 * (n : ℝ) / γ ^ 2 = 64 * (n : ℝ) * (S.card : ℝ) / ε ^ 2 := by
      rw [hγsq]
      field_simp [ne_of_gt hε, ne_of_gt hScard_pos]
      ring
    linarith
  have htail : ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2 ≤ (S.card : ℝ) * γ ^ 2 := by
    calc
      ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2
          = ∑ p ∈ S \ L, ‖pauliCoefficient A p‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.sdiff_subset_sdiff (Finset.subset_univ S) Subset.rfl)
          fun p hp hnot => ?_
        have hp_notL : p ∉ L := (Finset.mem_sdiff.mp hp).2
        have hp_notS : p ∉ S := fun hSmem => hnot (Finset.mem_sdiff.mpr ⟨hSmem, hp_notL⟩)
        rw [hsupp p hp_notS, norm_zero, zero_pow (by decide)]
      _ ≤ ∑ _p ∈ S \ L, γ ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hnotL : p ∉ L := (Finset.mem_sdiff.mp hp).2
        have hlt : ‖pauliCoefficient A p‖ < γ := by
          by_contra hge
          push Not at hge
          exact hnotL ((mem_searchWords_iff a γ p).mpr (hGLcomplete p hge))
        exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hlt) 2
      _ = ((S \ L).card : ℝ) * γ ^ 2 := by simp
      _ ≤ (S.card : ℝ) * γ ^ 2 := by
        have hc : ((S \ L).card : ℝ) ≤ (S.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg γ)
  have hSγsq : (S.card : ℝ) * γ ^ 2 = ε ^ 2 / 4 := by
    unfold γ
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hScard_pos)]
    field_simp [ne_of_gt hScard_pos]
    ring
  refine ⟨hcount_bound, hLcard, ?_⟩
  by_cases hLne : L.Nonempty
  · obtain ⟨pStar, hpStar⟩ := hLne
    let τ : ℝ := γ / 2
    have hτ_pos : 0 < τ := by positivity
    have hheavy : ∀ p ∈ L, τ / 2 < |realPauliCoeff A p| := by
      intro p hp
      have h1 := hGLsound p ((mem_searchWords_iff a γ p).mp hp)
      change γ / 2 ≤ ‖pauliCoefficient A p‖ at h1
      rw [norm_pauliCoefficient_eq_abs_of_isHermitian hA.1 p] at h1
      have hτ_eq : τ = γ / 2 := rfl
      linarith
    obtain ⟨_, _, ξ, hξ, hdistL⟩ :=
      lemma42_signed_coeffs_up_to_global_sign A hA L pStar hpStar τ hτ_pos hheavy magSq diff
        hmag (hdiff pStar hpStar)
    let B : Matrix (Reg n) (Reg n) ℂ :=
      ∑ p ∈ L, (lemma42Estimate pStar magSq diff p : ℂ) • pauliWord p
    refine ⟨B, ξ, hξ, ?_⟩
    have hBsupp : ∀ p, p ∉ L → pauliCoefficient ((ξ : ℂ) • B) p = 0 := by
      intro p hp
      have hsmul : (ξ : ℂ) • B =
          ∑ q ∈ L, ((ξ : ℂ) * (lemma42Estimate pStar magSq diff q : ℂ)) • pauliWord q := by
        unfold B
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [smul_smul]
      rw [hsmul, pauliCoefficient_sum_pauliWord, ite_eq_right hp]
    rw [norm_hsDistSq_decomp_of_supported A L ((ξ : ℂ) • B) hBsupp]
    change _ + (1 / 2 : ℝ) ^ n * hsDistSq _ ((ξ : ℂ) • B) ≤ _
    have hdistL' :
        (1 / 2 : ℝ) ^ n * hsDistSq (∑ p ∈ L, pauliCoefficient A p • pauliWord p) ((ξ : ℂ) • B) ≤
          (L.card : ℝ) * τ ^ 2 := hdistL
    have hLτsq : (L.card : ℝ) * τ ^ 2 ≤ (S.card : ℝ) * γ ^ 2 / 4 := by
      have hLc : (L.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hLcard
      have hτsq : τ ^ 2 = γ ^ 2 / 4 := by unfold τ; ring
      rw [hτsq]
      nlinarith [sq_nonneg γ]
    nlinarith [sq_nonneg ε]
  · refine ⟨0, 1, Or.inl rfl, ?_⟩
    rw [smul_zero, norm_hsDistSq_decomp_of_supported A L 0 (fun _ _ => by simp [pauliCoefficient])]
    have hLempty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    simp only [hLempty, Finset.sum_empty, hsDistSq, sub_self, Matrix.conjTranspose_zero,
      Matrix.trace_zero, Complex.zero_re, mul_zero, add_zero]
    rw [← hLempty]
    nlinarith [sq_nonneg ε]

/-- Corollary 4.1, Part 2 (Eq. (134)): learning an `S`-sparse traceless quantum Boolean
function `O` (such as a Heisenberg-evolved non-identity Pauli `U† Q U`) with exact signs
using only `QStat_{Õ}` queries: Goldreich–Levin on `Õ` at threshold `γ / 2` (at most
`256 n |S| / ε²` queries at tolerance `ε² / (64 |S|)`) followed by corrected Lemma 4.3
(`|L| ≤ |S|` queries at tolerance `ε / (24 √|S|)`) yields `2⁻ⁿ ‖O - B‖₂² ≤ ε²`. -/
theorem corollary41_sparse_heisenberg (O : Matrix (Reg n) (Reg n) ℂ)
    (hO : IsQuantumBoolean O) (htr : O.trace = 0)
    (S : Finset (Fin n → Fin 4)) (hS : S.Nonempty)
    (hsupp : ∀ p, p ∉ S → pauliCoefficient O p = 0)
    (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 4 * Real.sqrt (S.card : ℝ))
    (a : List (Fin 4) → ℝ) (x : (Fin n → Fin 4) → ℝ)
    (hGL : ValidReplies (phaseShiftUnitary O hO) (ε / (4 * Real.sqrt (S.card : ℝ))) a)
    (hsign : ∀ p ∈ (searchWords n a (ε / (4 * Real.sqrt (S.card : ℝ)))).erase (identityPauliLabel n),
      accepts (choiState (phaseShiftUnitary O hO)) (heisenbergSignObs p)
        (ε / (2 * Real.sqrt (S.card : ℝ)) / 12) (x p)) :
    let γShift := ε / (4 * Real.sqrt (S.card : ℝ))
    let L := (searchWords n a γShift).erase (identityPauliLabel n)
    ((search a γShift n).2 : ℝ) ≤ 256 * n * (S.card : ℝ) / ε ^ 2 ∧
    L.card ≤ S.card ∧
    ∃ B : Matrix (Reg n) (Reg n) ℂ, (1 / 2 : ℝ) ^ n * hsDistSq O B ≤ ε ^ 2 := by
  dsimp only
  let γ : ℝ := ε / (2 * Real.sqrt (S.card : ℝ))
  let γShift : ℝ := ε / (4 * Real.sqrt (S.card : ℝ))
  let L : Finset (Fin n → Fin 4) := (searchWords n a γShift).erase (identityPauliLabel n)
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsqrtS_pos : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr hScard_pos
  have hγ_pos : 0 < γ := div_pos hε (by positivity)
  have hγShift_eq : γShift = γ / 2 := by unfold γShift γ; ring
  have hγShift_pos : 0 < γShift := by positivity
  have hγShift_le1 : γShift ≤ 1 := (div_le_one (by positivity)).mpr hε_le
  obtain ⟨hGLcount, hGLcomplete, hGLsound⟩ := goldreich_levin_qsq hGL hγShift_pos hγShift_le1
  have hnorm_shift (p : Fin n → Fin 4) (hp : p ≠ identityPauliLabel n) :
      ‖pauliCoefficient (phaseShiftUnitary O hO).val p‖ = ‖pauliCoefficient O p‖ / 2 := by
    change ‖pauliCoefficient (phaseShiftMat O) p‖ = _
    rw [pauliCoefficient_phaseShift O htr p, ite_eq_right hp, norm_mul, norm_div,
      Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
    ring
  have hLsubS : L ⊆ S := by
    intro p hp
    have hp_ne : p ≠ identityPauliLabel n := (Finset.mem_erase.mp hp).1
    have hp_in : p ∈ searchWords n a γShift := (Finset.mem_erase.mp hp).2
    by_contra hnot
    have hlow := hGLsound p ((mem_searchWords_iff a γShift p).mp hp_in)
    rw [hnorm_shift p hp_ne, hsupp p hnot, norm_zero, zero_div] at hlow
    linarith
  have hLcard : L.card ≤ S.card := Finset.card_le_card hLsubS
  have hcount_bound : ((search a γShift n).2 : ℝ) ≤ 256 * n * (S.card : ℝ) / ε ^ 2 := by
    have hsq : γShift ^ 2 = ε ^ 2 / (16 * (S.card : ℝ)) := by
      unfold γShift
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hScard_pos)]
      ring
    have heq : 16 * (n : ℝ) / γShift ^ 2 = 256 * (n : ℝ) * (S.card : ℝ) / ε ^ 2 := by
      rw [hsq]
      field_simp [ne_of_gt hε, ne_of_gt hScard_pos]
      ring
    linarith
  have hO_id_zero : pauliCoefficient O (identityPauliLabel n) = 0 := by
    rw [pauliCoefficient, pauliWord_identity, Matrix.one_mul, htr, mul_zero]
  have htail : ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient O p‖ ^ 2 ≤ (S.card : ℝ) * γ ^ 2 := by
    calc
      ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient O p‖ ^ 2
          = ∑ p ∈ S \ L, ‖pauliCoefficient O p‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.sdiff_subset_sdiff (Finset.subset_univ S) Subset.rfl)
          fun p hp hnot => ?_
        have hp_notL : p ∉ L := (Finset.mem_sdiff.mp hp).2
        have hp_notS : p ∉ S := fun hSmem => hnot (Finset.mem_sdiff.mpr ⟨hSmem, hp_notL⟩)
        rw [hsupp p hp_notS, norm_zero, zero_pow (by decide)]
      _ ≤ ∑ _p ∈ S \ L, γ ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hnotL : p ∉ L := (Finset.mem_sdiff.mp hp).2
        by_cases hpid : p = identityPauliLabel n
        · rw [hpid, hO_id_zero, norm_zero, zero_pow (by decide)]
          positivity
        · have hlt : ‖pauliCoefficient O p‖ < γ := by
            by_contra hge
            push Not at hge
            have hsh : γShift ≤ ‖pauliCoefficient (phaseShiftUnitary O hO).val p‖ := by
              rw [hnorm_shift p hpid, hγShift_eq]; linarith
            exact hnotL (Finset.mem_erase.mpr ⟨hpid, (mem_searchWords_iff a γShift p).mpr
              (hGLcomplete p hsh)⟩)
          exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hlt) 2
      _ = ((S \ L).card : ℝ) * γ ^ 2 := by simp
      _ ≤ (S.card : ℝ) * γ ^ 2 := by
        have hc : ((S \ L).card : ℝ) ≤ (S.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg γ)
  have hSγsq : (S.card : ℝ) * γ ^ 2 = ε ^ 2 / 4 := by
    unfold γ
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hScard_pos)]
    field_simp [ne_of_gt hScard_pos]
    ring
  obtain ⟨_, hdistL⟩ := lemma43_signed_heisenberg_coeffs_corrected O hO htr L
    (Finset.notMem_erase _ _) γ hγ_pos x hsign
  let B : Matrix (Reg n) (Reg n) ℂ :=
    ∑ p ∈ L, (lemma43CorrectedEstimate x p : ℂ) • pauliWord p
  refine ⟨hcount_bound, hLcard, B, ?_⟩
  have hBsupp : ∀ p, p ∉ L → pauliCoefficient B p = 0 := fun p hp => by
    unfold B
    rw [pauliCoefficient_sum_pauliWord, ite_eq_right hp]
  rw [norm_hsDistSq_decomp_of_supported O L B hBsupp]
  have hdistL' :
      (1 / 2 : ℝ) ^ n * hsDistSq (∑ p ∈ L, pauliCoefficient O p • pauliWord p) B ≤
        (L.card : ℝ) * γ ^ 2 := hdistL
  have hLγsq : (L.card : ℝ) * γ ^ 2 ≤ (S.card : ℝ) * γ ^ 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLcard) (sq_nonneg γ)
  nlinarith [sq_nonneg ε]

/-- Weight of a Pauli word: number of qubits on which it acts non-trivially. -/
def pauliWeight (p : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun j => p j ≠ 0).card

/-- Tail mass bound from the noncommutative Bohnenblust–Hille inequality (Lemma 4.4 /
Eqs. (148)–(150)): if `∑_p ‖Â_p‖^{2k/(k+1)} ≤ C_BH` and every word outside `L` has
`‖Â_p‖ < γ`, then `∑_{p ∉ L} ‖Â_p‖² ≤ C_BH · γ^{2/(k+1)}`. -/
theorem bh_tail_bound {A : Matrix (Reg n) (Reg n) ℂ} (L : Finset (Fin n → Fin 4))
    {k : ℕ} (hk : 1 ≤ k) {C_BH γ : ℝ} (hγ : 0 < γ)
    (hBH : ∑ p : Fin n → Fin 4, ‖pauliCoefficient A p‖ ^ ((2 * k : ℝ) / (k + 1 : ℝ)) ≤ C_BH)
    (hmiss : ∀ p, p ∉ L → ‖pauliCoefficient A p‖ ≤ γ) :
    ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2 ≤
      C_BH * γ ^ ((2 : ℝ) / (k + 1 : ℝ)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hexp_add : (2 : ℝ) / ((k : ℝ) + 1) + (2 * (k : ℝ)) / ((k : ℝ) + 1) = 2 := by
    field_simp [ne_of_gt hk1_pos]
    ring
  calc
    ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2
        ≤ ∑ p ∈ Finset.univ \ L,
            γ ^ ((2 : ℝ) / ((k : ℝ) + 1)) *
              ‖pauliCoefficient A p‖ ^ ((2 * (k : ℝ)) / ((k : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hx_nn : 0 ≤ ‖pauliCoefficient A p‖ := norm_nonneg _
      have hx_le : ‖pauliCoefficient A p‖ ≤ γ := hmiss p (Finset.mem_sdiff.mp hp).2
      by_cases hxz : ‖pauliCoefficient A p‖ = 0
      · rw [hxz, zero_pow (by decide)]
        positivity
      · have hx_pos : 0 < ‖pauliCoefficient A p‖ := lt_of_le_of_ne hx_nn (Ne.symm hxz)
        have hsplit : ‖pauliCoefficient A p‖ ^ 2 =
            ‖pauliCoefficient A p‖ ^ ((2 : ℝ) / ((k : ℝ) + 1)) *
              ‖pauliCoefficient A p‖ ^ ((2 * (k : ℝ)) / ((k : ℝ) + 1)) := by
          rw [← Real.rpow_add hx_pos, hexp_add, Real.rpow_two]
        rw [hsplit]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_nn _)
        exact Real.rpow_le_rpow hx_nn hx_le (by positivity)
    _ = γ ^ ((2 : ℝ) / ((k : ℝ) + 1)) *
          ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ ((2 * (k : ℝ)) / ((k : ℝ) + 1)) := by
      rw [← Finset.mul_sum]
    _ ≤ γ ^ ((2 : ℝ) / ((k : ℝ) + 1)) *
          ∑ p : Fin n → Fin 4, ‖pauliCoefficient A p‖ ^ ((2 * (k : ℝ)) / ((k : ℝ) + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hγ) _)
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    _ ≤ γ ^ ((2 : ℝ) / ((k : ℝ) + 1)) * C_BH :=
      mul_le_mul_of_nonneg_left hBH (Real.rpow_nonneg (le_of_lt hγ) _)
    _ = C_BH * γ ^ ((2 : ℝ) / (k + 1 : ℝ)) := by ring

/-- Theorem 4.2, Part 1 (Eq. (144)): learning a low-degree quantum Boolean function `A`
satisfying Lemma 4.4's noncommutative Bohnenblust–Hille bound `C_BH` via Goldreich–Levin
at threshold `γ` (`C_BH · γ^{2/(k+1)} ≤ ε² / 4`) followed by Lemma 4.2 at `τ = γ ε / 4`
achieves `min_{ξ ∈ {-1, 1}} 2⁻ⁿ ‖A - ξ B‖₂² ≤ ε²` using at most `16 n / γ²` GL queries
and `|L| ≤ 4 / γ²` heavy words (hence `≤ 8 / γ²` Lemma 4.2 queries). -/
theorem theorem42_low_degree_qbf (A : Matrix (Reg n) (Reg n) ℂ) (hA : IsQuantumBoolean A)
    {k : ℕ} (hk : 1 ≤ k) {C_BH ε γ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 2)
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1)
    (hBH : ∑ p : Fin n → Fin 4, ‖pauliCoefficient A p‖ ^ ((2 * k : ℝ) / (k + 1 : ℝ)) ≤ C_BH)
    (hγ_tail : C_BH * γ ^ ((2 : ℝ) / (k + 1 : ℝ)) ≤ ε ^ 2 / 4)
    (a : List (Fin 4) → ℝ) (magSq diff : (Fin n → Fin 4) → ℝ)
    (hGL : ValidReplies (qbfUnitary A hA) γ a)
    (hmag : ∀ p ∈ searchWords n a γ,
      accepts (choiState (qbfUnitary A hA)) (pauliTest {p}) ((γ * ε / 4) ^ 2) (magSq p))
    (hdiff : ∀ pStar ∈ searchWords n a γ, ∀ p ∈ searchWords n a γ, p ≠ pStar →
      accepts (choiState (qbfUnitary A hA)) (signDiffObs pStar p) ((γ * ε / 4) ^ 2 / 2) (diff p)) :
    let L := searchWords n a γ
    ((search a γ n).2 : ℝ) ≤ 16 * n / γ ^ 2 ∧
    (L.card : ℝ) ≤ 4 / γ ^ 2 ∧
    ∃ B : Matrix (Reg n) (Reg n) ℂ, ∃ ξ : ℝ, (ξ = 1 ∨ ξ = -1) ∧
      (1 / 2 : ℝ) ^ n * hsDistSq A ((ξ : ℂ) • B) ≤ ε ^ 2 := by
  dsimp only
  let L : Finset (Fin n → Fin 4) := searchWords n a γ
  obtain ⟨hGLcount, hGLcomplete, hGLsound⟩ := goldreich_levin_qsq hGL hγ_pos hγ_le1
  have hLcard : (L.card : ℝ) ≤ 4 / γ ^ 2 :=
    card_le_four_div_sq_of_heavy (qbfUnitary A hA) L hγ_pos
      fun p hp => hGLsound p ((mem_searchWords_iff a γ p).mp hp)
  have hmiss : ∀ p, p ∉ L → ‖pauliCoefficient A p‖ ≤ γ := by
    intro p hp
    by_contra hgt
    push Not at hgt
    exact hp ((mem_searchWords_iff a γ p).mpr (hGLcomplete p (le_of_lt hgt)))
  have htail : ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2 ≤ ε ^ 2 / 4 :=
    (bh_tail_bound L hk hγ_pos hBH hmiss).trans hγ_tail
  refine ⟨hGLcount, hLcard, ?_⟩
  by_cases hLne : L.Nonempty
  · obtain ⟨pStar, hpStar⟩ := hLne
    let τ : ℝ := γ * ε / 4
    have hτ_pos : 0 < τ := by positivity
    have hheavy : ∀ p ∈ L, τ / 2 < |realPauliCoeff A p| := by
      intro p hp
      have h1 := hGLsound p ((mem_searchWords_iff a γ p).mp hp)
      rw [qbfUnitary, norm_pauliCoefficient_eq_abs_of_isHermitian hA.1 p] at h1
      have hτ_lt : τ / 2 < γ / 2 := by unfold τ; nlinarith
      linarith
    obtain ⟨_, _, ξ, hξ, hdistL⟩ :=
      lemma42_signed_coeffs_up_to_global_sign A hA L pStar hpStar τ hτ_pos hheavy magSq diff
        hmag (hdiff pStar hpStar)
    let B : Matrix (Reg n) (Reg n) ℂ :=
      ∑ p ∈ L, (lemma42Estimate pStar magSq diff p : ℂ) • pauliWord p
    refine ⟨B, ξ, hξ, ?_⟩
    have hBsupp : ∀ p, p ∉ L → pauliCoefficient ((ξ : ℂ) • B) p = 0 := by
      intro p hp
      have hsmul : (ξ : ℂ) • B =
          ∑ q ∈ L, ((ξ : ℂ) * (lemma42Estimate pStar magSq diff q : ℂ)) • pauliWord q := by
        unfold B
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [smul_smul]
      rw [hsmul, pauliCoefficient_sum_pauliWord, ite_eq_right hp]
    rw [norm_hsDistSq_decomp_of_supported A L ((ξ : ℂ) • B) hBsupp]
    have hdistL' :
        (1 / 2 : ℝ) ^ n * hsDistSq (∑ p ∈ L, pauliCoefficient A p • pauliWord p) ((ξ : ℂ) • B) ≤
          (L.card : ℝ) * τ ^ 2 := hdistL
    have hLτ : (L.card : ℝ) * τ ^ 2 ≤ ε ^ 2 / 4 := by
      calc
        (L.card : ℝ) * τ ^ 2 ≤ (4 / γ ^ 2) * (γ * ε / 4) ^ 2 :=
          mul_le_mul_of_nonneg_right hLcard (sq_nonneg _)
        _ = ε ^ 2 / 4 := by field_simp [ne_of_gt hγ_pos]
    nlinarith [sq_nonneg ε]
  · refine ⟨0, 1, Or.inl rfl, ?_⟩
    rw [smul_zero, norm_hsDistSq_decomp_of_supported A L 0 (fun _ _ => by simp [pauliCoefficient])]
    have hLempty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    simp only [hLempty, Finset.sum_empty, hsDistSq, sub_self, Matrix.conjTranspose_zero,
      Matrix.trace_zero, Complex.zero_re, mul_zero, add_zero]
    rw [← hLempty]
    nlinarith [sq_nonneg ε]

/-- Theorem 4.2, Part 2 (Eq. (145)): exact-sign learning of a low-degree traceless
quantum Boolean function `O` (Heisenberg-evolved non-identity Pauli) using only
`QStat_{Õ}` queries via Goldreich–Levin at threshold `γ / 2` and corrected Lemma 4.3
at `τ = γ ε / 4`. -/
theorem theorem42_low_degree_heisenberg (O : Matrix (Reg n) (Reg n) ℂ)
    (hO : IsQuantumBoolean O) (htr : O.trace = 0)
    {k : ℕ} (hk : 1 ≤ k) {C_BH ε γ : ℝ} (hε : 0 < ε) (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1)
    (hBH : ∑ p : Fin n → Fin 4, ‖pauliCoefficient O p‖ ^ ((2 * k : ℝ) / (k + 1 : ℝ)) ≤ C_BH)
    (hγ_tail : C_BH * γ ^ ((2 : ℝ) / (k + 1 : ℝ)) ≤ ε ^ 2 / 4)
    (a : List (Fin 4) → ℝ) (x : (Fin n → Fin 4) → ℝ)
    (hGL : ValidReplies (phaseShiftUnitary O hO) (γ / 2) a)
    (hsign : ∀ p ∈ (searchWords n a (γ / 2)).erase (identityPauliLabel n),
      accepts (choiState (phaseShiftUnitary O hO)) (heisenbergSignObs p) (γ * ε / 4 / 12) (x p)) :
    let L := (searchWords n a (γ / 2)).erase (identityPauliLabel n)
    ((search a (γ / 2) n).2 : ℝ) ≤ 64 * n / γ ^ 2 ∧
    (L.card : ℝ) ≤ 4 / γ ^ 2 ∧
    ∃ B : Matrix (Reg n) (Reg n) ℂ, (1 / 2 : ℝ) ^ n * hsDistSq O B ≤ ε ^ 2 := by
  dsimp only
  let L : Finset (Fin n → Fin 4) := (searchWords n a (γ / 2)).erase (identityPauliLabel n)
  obtain ⟨hGLcount, hGLcomplete, hGLsound⟩ :=
    goldreich_levin_qsq hGL (by positivity) (by linarith)
  have hnorm_shift (p : Fin n → Fin 4) (hp : p ≠ identityPauliLabel n) :
      ‖pauliCoefficient (phaseShiftUnitary O hO).val p‖ = ‖pauliCoefficient O p‖ / 2 := by
    change ‖pauliCoefficient (phaseShiftMat O) p‖ = _
    rw [pauliCoefficient_phaseShift O htr p, ite_eq_right hp, norm_mul, norm_div,
      Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
    ring
  have hLcard : (L.card : ℝ) ≤ 4 / γ ^ 2 := by
    refine card_le_four_div_sq_of_heavy (qbfUnitary O hO) L hγ_pos fun p hp => ?_
    have hp_ne : p ≠ identityPauliLabel n := (Finset.mem_erase.mp hp).1
    have hp_in : p ∈ searchWords n a (γ / 2) := (Finset.mem_erase.mp hp).2
    have h1 := hGLsound p ((mem_searchWords_iff a (γ / 2) p).mp hp_in)
    rw [hnorm_shift p hp_ne] at h1
    change γ / 2 ≤ ‖pauliCoefficient O p‖
    linarith
  have hcount : ((search a (γ / 2) n).2 : ℝ) ≤ 64 * n / γ ^ 2 := by
    have heq : 16 * (n : ℝ) / (γ / 2) ^ 2 = 64 * (n : ℝ) / γ ^ 2 := by
      field_simp [ne_of_gt hγ_pos]; ring
    linarith
  have hO_id_zero : pauliCoefficient O (identityPauliLabel n) = 0 := by
    rw [pauliCoefficient, pauliWord_identity, Matrix.one_mul, htr, mul_zero]
  have hmiss : ∀ p, p ∉ L → ‖pauliCoefficient O p‖ ≤ γ := by
    intro p hp
    by_cases hpid : p = identityPauliLabel n
    · rw [hpid, hO_id_zero, norm_zero]; positivity
    · by_contra hgt
      push Not at hgt
      have hsh : γ / 2 ≤ ‖pauliCoefficient (phaseShiftUnitary O hO).val p‖ := by
        rw [hnorm_shift p hpid]; linarith
      exact hp (Finset.mem_erase.mpr ⟨hpid, (mem_searchWords_iff a (γ / 2) p).mpr
        (hGLcomplete p hsh)⟩)
  have htail : ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient O p‖ ^ 2 ≤ ε ^ 2 / 4 :=
    (bh_tail_bound L hk hγ_pos hBH hmiss).trans hγ_tail
  let τ : ℝ := γ * ε / 4
  obtain ⟨_, hdistL⟩ := lemma43_signed_heisenberg_coeffs_corrected O hO htr L
    (Finset.notMem_erase _ _) τ (by positivity) x hsign
  let B : Matrix (Reg n) (Reg n) ℂ :=
    ∑ p ∈ L, (lemma43CorrectedEstimate x p : ℂ) • pauliWord p
  refine ⟨hcount, hLcard, B, ?_⟩
  have hBsupp : ∀ p, p ∉ L → pauliCoefficient B p = 0 := fun p hp => by
    unfold B
    rw [pauliCoefficient_sum_pauliWord, ite_eq_right hp]
  rw [norm_hsDistSq_decomp_of_supported O L B hBsupp]
  have hdistL' :
      (1 / 2 : ℝ) ^ n * hsDistSq (∑ p ∈ L, pauliCoefficient O p • pauliWord p) B ≤
        (L.card : ℝ) * τ ^ 2 := hdistL
  have hLτ : (L.card : ℝ) * τ ^ 2 ≤ ε ^ 2 / 4 := by
    calc
      (L.card : ℝ) * τ ^ 2 ≤ (4 / γ ^ 2) * (γ * ε / 4) ^ 2 :=
        mul_le_mul_of_nonneg_right hLcard (sq_nonneg _)
      _ = ε ^ 2 / 4 := by field_simp [ne_of_gt hγ_pos]
  nlinarith [sq_nonneg ε]

/-- The set `L₁(T)` of Pauli words acting trivially on every qubit in `T` (Eq. (165)). -/
def pauliSupportedOutside (T : Finset (Fin n)) : Finset (Fin n → Fin 4) :=
  Fintype.piFinset fun j => if j ∈ T then {0} else Finset.univ

theorem mem_pauliSupportedOutside {T : Finset (Fin n)} {p : Fin n → Fin 4} :
    p ∈ pauliSupportedOutside T ↔ ∀ j ∈ T, p j = 0 := by
  simp only [pauliSupportedOutside, Fintype.mem_piFinset]
  constructor
  · intro h j hj
    have := h j
    simpa [hj] using this
  · intro h j
    by_cases hj : j ∈ T
    · simp [hj, h j hj]
    · simp [hj]

theorem card_pauliSupportedOutside (T : Finset (Fin n)) :
    (pauliSupportedOutside T).card = 4 ^ Tᶜ.card := by
  rw [pauliSupportedOutside, Fintype.card_piFinset]
  have hprod : ∏ j : Fin n, (if j ∈ T then ({0} : Finset (Fin 4)) else Finset.univ).card =
      ∏ j : Fin n, if j ∈ Tᶜ then 4 else 1 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T <;> simp [hj]
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Tail bound for Theorem 4.3 (Eqs. (167)–(168)): if `A` is `ε/3`-approximated by a
junta outside `T` (`|Tᶜ| ≤ k`) and every word outside `L` has `‖Â_p‖ ≤ γ`, then
`∑_{p ∉ L} ‖Â_p‖² ≤ 4^k γ² + ε² / 9`. -/
theorem friedgut_tail_bound {A : Matrix (Reg n) (Reg n) ℂ} (L : Finset (Fin n → Fin 4))
    (T : Finset (Fin n)) {k : ℕ} (hk : Tᶜ.card ≤ k) {ε γ : ℝ}
    (hFriedgut : ∑ p ∈ Finset.univ \ pauliSupportedOutside T, ‖pauliCoefficient A p‖ ^ 2 ≤
      ε ^ 2 / 9)
    (hmiss : ∀ p, p ∉ L → ‖pauliCoefficient A p‖ ≤ γ) :
    ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2 ≤ (4 : ℝ) ^ k * γ ^ 2 + ε ^ 2 / 9 := by
  let L₁ := pauliSupportedOutside T
  have hsplit : ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2 =
      (∑ p ∈ (Finset.univ \ L).filter (· ∈ L₁), ‖pauliCoefficient A p‖ ^ 2) +
      (∑ p ∈ (Finset.univ \ L).filter (· ∉ L₁), ‖pauliCoefficient A p‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have h1 : ∑ p ∈ (Finset.univ \ L).filter (· ∈ L₁), ‖pauliCoefficient A p‖ ^ 2 ≤
      (4 : ℝ) ^ k * γ ^ 2 := by
    calc
      ∑ p ∈ (Finset.univ \ L).filter (· ∈ L₁), ‖pauliCoefficient A p‖ ^ 2
          ≤ ∑ _p ∈ (Finset.univ \ L).filter (· ∈ L₁), γ ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hnotL : p ∉ L := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
        exact pow_le_pow_left₀ (norm_nonneg _) (hmiss p hnotL) 2
      _ = (((Finset.univ \ L).filter (· ∈ L₁)).card : ℝ) * γ ^ 2 := by simp
      _ ≤ (L₁.card : ℝ) * γ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg γ)
        exact Nat.cast_le.mpr (Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ (4 : ℝ) ^ k * γ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg γ)
        rw [card_pauliSupportedOutside T, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) hk
  have h2 : ∑ p ∈ (Finset.univ \ L).filter (· ∉ L₁), ‖pauliCoefficient A p‖ ^ 2 ≤ ε ^ 2 / 9 := by
    have hsub : (Finset.univ \ L).filter (· ∉ L₁) ⊆ Finset.univ \ L₁ := by
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans hFriedgut
  linarith

/-- Theorem 4.3, Part 1 (Eq. (160)): learning a quantum Boolean function `A` with low
total influence (parameterized by Lemma 4.5's Quantum Friedgut approximation on `T`
with `|Tᶜ| ≤ k`) via Goldreich–Levin at threshold `γ = ε / (3 · 2^k)` and Lemma 4.2 at
`τ = γ ε / 6` achieves `min_{ξ ∈ {-1, 1}} 2⁻ⁿ ‖A - ξ B‖₂² ≤ ε²` using at most
`144 n · 4^k / ε²` GL queries and `|L| ≤ 36 · 4^k / ε²` heavy words. -/
theorem theorem43_low_influence_qbf (A : Matrix (Reg n) (Reg n) ℂ) (hA : IsQuantumBoolean A)
    (T : Finset (Fin n)) {k : ℕ} (hk : Tᶜ.card ≤ k) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hFriedgut : ∑ p ∈ Finset.univ \ pauliSupportedOutside T, ‖pauliCoefficient A p‖ ^ 2 ≤
      ε ^ 2 / 9)
    (a : List (Fin 4) → ℝ) (magSq diff : (Fin n → Fin 4) → ℝ)
    (hGL : ValidReplies (qbfUnitary A hA) (ε / (3 * (2 : ℝ) ^ k)) a)
    (hmag : ∀ p ∈ searchWords n a (ε / (3 * (2 : ℝ) ^ k)),
      accepts (choiState (qbfUnitary A hA)) (pauliTest {p})
        ((ε / (3 * (2 : ℝ) ^ k) * ε / 6) ^ 2) (magSq p))
    (hdiff : ∀ pStar ∈ searchWords n a (ε / (3 * (2 : ℝ) ^ k)),
      ∀ p ∈ searchWords n a (ε / (3 * (2 : ℝ) ^ k)), p ≠ pStar →
        accepts (choiState (qbfUnitary A hA)) (signDiffObs pStar p)
          ((ε / (3 * (2 : ℝ) ^ k) * ε / 6) ^ 2 / 2) (diff p)) :
    let γ := ε / (3 * (2 : ℝ) ^ k)
    let L := searchWords n a γ
    ((search a γ n).2 : ℝ) ≤ 144 * n * (4 : ℝ) ^ k / ε ^ 2 ∧
    (L.card : ℝ) ≤ 36 * (4 : ℝ) ^ k / ε ^ 2 ∧
    ∃ B : Matrix (Reg n) (Reg n) ℂ, ∃ ξ : ℝ, (ξ = 1 ∨ ξ = -1) ∧
      (1 / 2 : ℝ) ^ n * hsDistSq A ((ξ : ℂ) • B) ≤ ε ^ 2 := by
  dsimp only
  let γ : ℝ := ε / (3 * (2 : ℝ) ^ k)
  let L : Finset (Fin n → Fin 4) := searchWords n a γ
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨hGLcount, hGLcomplete, hGLsound⟩ := goldreich_levin_qsq hGL hγ_pos hγ_le1
  have hLcard_raw : (L.card : ℝ) ≤ 4 / γ ^ 2 :=
    card_le_four_div_sq_of_heavy (qbfUnitary A hA) L hγ_pos
      fun p hp => hGLsound p ((mem_searchWords_iff a γ p).mp hp)
  have h4k_eq : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hγsq : γ ^ 2 = ε ^ 2 / (9 * (4 : ℝ) ^ k) := by
    unfold γ
    rw [div_pow, mul_pow, h4k_eq]
    ring
  have hcount_bound : ((search a γ n).2 : ℝ) ≤ 144 * n * (4 : ℝ) ^ k / ε ^ 2 := by
    have heq : 16 * (n : ℝ) / γ ^ 2 = 144 * (n : ℝ) * (4 : ℝ) ^ k / ε ^ 2 := by
      rw [hγsq]
      field_simp [ne_of_gt hε]
      ring
    linarith
  have hLcard : (L.card : ℝ) ≤ 36 * (4 : ℝ) ^ k / ε ^ 2 := by
    have heq : 4 / γ ^ 2 = 36 * (4 : ℝ) ^ k / ε ^ 2 := by
      rw [hγsq]
      field_simp [ne_of_gt hε]
      ring
    linarith
  have hmiss : ∀ p, p ∉ L → ‖pauliCoefficient A p‖ ≤ γ := by
    intro p hp
    by_contra hgt
    push Not at hgt
    exact hp ((mem_searchWords_iff a γ p).mpr (hGLcomplete p (le_of_lt hgt)))
  have htail : ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient A p‖ ^ 2 ≤ 2 * ε ^ 2 / 9 := by
    have h1 := friedgut_tail_bound L T hk hFriedgut hmiss
    have h4γ : (4 : ℝ) ^ k * γ ^ 2 = ε ^ 2 / 9 := by
      rw [hγsq]
      field_simp
    linarith
  refine ⟨hcount_bound, hLcard, ?_⟩
  by_cases hLne : L.Nonempty
  · obtain ⟨pStar, hpStar⟩ := hLne
    let τ : ℝ := γ * ε / 6
    have hτ_pos : 0 < τ := by positivity
    have hheavy : ∀ p ∈ L, τ / 2 < |realPauliCoeff A p| := by
      intro p hp
      have h1 := hGLsound p ((mem_searchWords_iff a γ p).mp hp)
      change γ / 2 ≤ ‖pauliCoefficient A p‖ at h1
      rw [norm_pauliCoefficient_eq_abs_of_isHermitian hA.1 p] at h1
      have hτ_lt : τ / 2 < γ / 2 := by unfold τ; nlinarith
      linarith
    obtain ⟨_, _, ξ, hξ, hdistL⟩ :=
      lemma42_signed_coeffs_up_to_global_sign A hA L pStar hpStar τ hτ_pos hheavy magSq diff
        hmag (hdiff pStar hpStar)
    let B : Matrix (Reg n) (Reg n) ℂ :=
      ∑ p ∈ L, (lemma42Estimate pStar magSq diff p : ℂ) • pauliWord p
    refine ⟨B, ξ, hξ, ?_⟩
    have hBsupp : ∀ p, p ∉ L → pauliCoefficient ((ξ : ℂ) • B) p = 0 := by
      intro p hp
      have hsmul : (ξ : ℂ) • B =
          ∑ q ∈ L, ((ξ : ℂ) * (lemma42Estimate pStar magSq diff q : ℂ)) • pauliWord q := by
        unfold B
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [smul_smul]
      rw [hsmul, pauliCoefficient_sum_pauliWord, ite_eq_right hp]
    rw [norm_hsDistSq_decomp_of_supported A L ((ξ : ℂ) • B) hBsupp]
    have hdistL' :
        (1 / 2 : ℝ) ^ n * hsDistSq (∑ p ∈ L, pauliCoefficient A p • pauliWord p) ((ξ : ℂ) • B) ≤
          (L.card : ℝ) * τ ^ 2 := hdistL
    have hLτ : (L.card : ℝ) * τ ^ 2 ≤ ε ^ 2 / 9 := by
      calc
        (L.card : ℝ) * τ ^ 2 ≤ (4 / γ ^ 2) * (γ * ε / 6) ^ 2 :=
          mul_le_mul_of_nonneg_right hLcard_raw (sq_nonneg _)
        _ = ε ^ 2 / 9 := by field_simp [ne_of_gt hγ_pos]; ring
    nlinarith [sq_nonneg ε]
  · refine ⟨0, 1, Or.inl rfl, ?_⟩
    rw [smul_zero, norm_hsDistSq_decomp_of_supported A L 0 (fun _ _ => by simp [pauliCoefficient])]
    have hLempty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    simp only [hLempty, Finset.sum_empty, hsDistSq, sub_self, Matrix.conjTranspose_zero,
      Matrix.trace_zero, Complex.zero_re, mul_zero, add_zero]
    rw [← hLempty]
    nlinarith [sq_nonneg ε]

/-- Theorem 4.3, Part 2 (Eq. (161)): exact-sign learning of a low-influence traceless
quantum Boolean function `O` (Heisenberg-evolved non-identity Pauli) using only
`QStat_{Õ}` queries via Goldreich–Levin at threshold `γ / 2 = ε / (6 · 2^k)` and
corrected Lemma 4.3 at `τ = γ ε / 6`. -/
theorem theorem43_low_influence_heisenberg (O : Matrix (Reg n) (Reg n) ℂ)
    (hO : IsQuantumBoolean O) (htr : O.trace = 0)
    (T : Finset (Fin n)) {k : ℕ} (hk : Tᶜ.card ≤ k) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hFriedgut : ∑ p ∈ Finset.univ \ pauliSupportedOutside T, ‖pauliCoefficient O p‖ ^ 2 ≤
      ε ^ 2 / 9)
    (a : List (Fin 4) → ℝ) (x : (Fin n → Fin 4) → ℝ)
    (hGL : ValidReplies (phaseShiftUnitary O hO) (ε / (6 * (2 : ℝ) ^ k)) a)
    (hsign : ∀ p ∈ (searchWords n a (ε / (6 * (2 : ℝ) ^ k))).erase (identityPauliLabel n),
      accepts (choiState (phaseShiftUnitary O hO)) (heisenbergSignObs p)
        (ε / (3 * (2 : ℝ) ^ k) * ε / 6 / 12) (x p)) :
    let γShift := ε / (6 * (2 : ℝ) ^ k)
    let L := (searchWords n a γShift).erase (identityPauliLabel n)
    ((search a γShift n).2 : ℝ) ≤ 576 * n * (4 : ℝ) ^ k / ε ^ 2 ∧
    (L.card : ℝ) ≤ 36 * (4 : ℝ) ^ k / ε ^ 2 ∧
    ∃ B : Matrix (Reg n) (Reg n) ℂ, (1 / 2 : ℝ) ^ n * hsDistSq O B ≤ ε ^ 2 := by
  dsimp only
  let γ : ℝ := ε / (3 * (2 : ℝ) ^ k)
  let γShift : ℝ := ε / (6 * (2 : ℝ) ^ k)
  let L : Finset (Fin n → Fin 4) := (searchWords n a γShift).erase (identityPauliLabel n)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hγ_pos : 0 < γ := by positivity
  have hγShift_eq : γShift = γ / 2 := by unfold γShift γ; ring
  have hγShift_pos : 0 < γShift := by positivity
  have hγShift_le1 : γShift ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨hGLcount, hGLcomplete, hGLsound⟩ := goldreich_levin_qsq hGL hγShift_pos hγShift_le1
  have hnorm_shift (p : Fin n → Fin 4) (hp : p ≠ identityPauliLabel n) :
      ‖pauliCoefficient (phaseShiftUnitary O hO).val p‖ = ‖pauliCoefficient O p‖ / 2 := by
    change ‖pauliCoefficient (phaseShiftMat O) p‖ = _
    rw [pauliCoefficient_phaseShift O htr p, ite_eq_right hp, norm_mul, norm_div,
      Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
    ring
  have hLcard_raw : (L.card : ℝ) ≤ 4 / γ ^ 2 := by
    refine card_le_four_div_sq_of_heavy (qbfUnitary O hO) L hγ_pos fun p hp => ?_
    have hp_ne : p ≠ identityPauliLabel n := (Finset.mem_erase.mp hp).1
    have hp_in : p ∈ searchWords n a γShift := (Finset.mem_erase.mp hp).2
    have h1 := hGLsound p ((mem_searchWords_iff a γShift p).mp hp_in)
    rw [hnorm_shift p hp_ne] at h1
    change γShift / 2 ≤ ‖pauliCoefficient O p‖ / 2 at h1
    rw [hγShift_eq] at h1
    change γ / 2 ≤ ‖pauliCoefficient O p‖
    linarith
  have h4k_eq : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hγsq : γ ^ 2 = ε ^ 2 / (9 * (4 : ℝ) ^ k) := by
    unfold γ
    rw [div_pow, mul_pow, h4k_eq]
    ring
  have hcount_bound : ((search a γShift n).2 : ℝ) ≤ 576 * n * (4 : ℝ) ^ k / ε ^ 2 := by
    have hsq : γShift ^ 2 = ε ^ 2 / (36 * (4 : ℝ) ^ k) := by
      rw [hγShift_eq, div_pow, hγsq]; ring
    have heq : 16 * (n : ℝ) / γShift ^ 2 = 576 * (n : ℝ) * (4 : ℝ) ^ k / ε ^ 2 := by
      rw [hsq]
      field_simp [ne_of_gt hε]
      ring
    linarith
  have hLcard : (L.card : ℝ) ≤ 36 * (4 : ℝ) ^ k / ε ^ 2 := by
    have heq : 4 / γ ^ 2 = 36 * (4 : ℝ) ^ k / ε ^ 2 := by
      rw [hγsq]
      field_simp [ne_of_gt hε]
      ring
    linarith
  have hO_id_zero : pauliCoefficient O (identityPauliLabel n) = 0 := by
    rw [pauliCoefficient, pauliWord_identity, Matrix.one_mul, htr, mul_zero]
  have hmiss : ∀ p, p ∉ L → ‖pauliCoefficient O p‖ ≤ γ := by
    intro p hp
    by_cases hpid : p = identityPauliLabel n
    · rw [hpid, hO_id_zero, norm_zero]; positivity
    · by_contra hgt
      push Not at hgt
      have hsh : γShift ≤ ‖pauliCoefficient (phaseShiftUnitary O hO).val p‖ := by
        rw [hnorm_shift p hpid, hγShift_eq]; linarith
      exact hp (Finset.mem_erase.mpr ⟨hpid, (mem_searchWords_iff a γShift p).mpr
        (hGLcomplete p hsh)⟩)
  have htail : ∑ p ∈ Finset.univ \ L, ‖pauliCoefficient O p‖ ^ 2 ≤ 2 * ε ^ 2 / 9 := by
    have h1 := friedgut_tail_bound L T hk hFriedgut hmiss
    have h4γ : (4 : ℝ) ^ k * γ ^ 2 = ε ^ 2 / 9 := by
      rw [hγsq]
      field_simp
    linarith
  let τ : ℝ := γ * ε / 6
  obtain ⟨_, hdistL⟩ := lemma43_signed_heisenberg_coeffs_corrected O hO htr L
    (Finset.notMem_erase _ _) τ (by positivity) x hsign
  let B : Matrix (Reg n) (Reg n) ℂ :=
    ∑ p ∈ L, (lemma43CorrectedEstimate x p : ℂ) • pauliWord p
  refine ⟨hcount_bound, hLcard, B, ?_⟩
  have hBsupp : ∀ p, p ∉ L → pauliCoefficient B p = 0 := fun p hp => by
    unfold B
    rw [pauliCoefficient_sum_pauliWord, ite_eq_right hp]
  rw [norm_hsDistSq_decomp_of_supported O L B hBsupp]
  have hdistL' :
      (1 / 2 : ℝ) ^ n * hsDistSq (∑ p ∈ L, pauliCoefficient O p • pauliWord p) B ≤
        (L.card : ℝ) * τ ^ 2 := hdistL
  have hLτ : (L.card : ℝ) * τ ^ 2 ≤ ε ^ 2 / 9 := by
    calc
      (L.card : ℝ) * τ ^ 2 ≤ (4 / γ ^ 2) * (γ * ε / 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hLcard_raw (sq_nonneg _)
      _ = ε ^ 2 / 9 := by field_simp [ne_of_gt hγ_pos]; ring
  nlinarith [sq_nonneg ε]

end QatlibQuantumMachineLearning.Papers.UnitaryQSQ23
