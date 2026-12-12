module

public import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.BellCircuit
public import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.SignedReconstruction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum juntas and constant-depth circuits via QSQs (arXiv:2310.02254v3, §§5–6)

Formalizes Sections 5 and 6 (`c007`):
- **Section 5 (Theorem 5.1, Algorithm 2)**: Two-stage QSQ learning of quantum `k`-juntas
  via `n` site-influence queries followed by `4^{2|T|} ≤ 4^{2k}` Bell-basis tomography
  queries and polar-unitary projection onto the compact `T`-junta unitary group (avoiding
  the paper's unproved Eq. (181) claim that the post-selected Choi vector is itself a
  unitary Choi state).
- **Section 6 (Theorem 6.2)**: Learning constant-depth circuits via `choose (2n) k * (4^k - 1)`
  QSQ queries estimating all `k = 2^{D+2}`-qubit marginals of the `(D + 2)`-depth Choi state
  (`BellCircuit.choiPrepCircuit`), parameterized by Theorem 6.1's marginal-sufficiency bound.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

open Matrix Finset
open Qatlib.Foundations.PureStateMath (Reg PauliX PauliZ permMatrix)
open Qatlib.Foundations.ChannelTheory.ChoiKraus
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open Qatlib.Concepts.PauliClifford.PauliBasis
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21
  (identityPauliLabel pauliWord_identity trace_square_eq_sum_eigenvalues_sq)
open ProcessShadow23 (pauli_word_trace_mul stateOfMatrix)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ### Part 1: Section 5 — Learning quantum `k`-juntas via QSQs (Theorem 5.1) -/

/-- The `j`-th qubit influence `Inf_j(U) = ∑_{p : p_j ≠ 0} |Û_p|²` (Eq. (80)). -/
noncomputable def qubitInfluence (U : Matrix.unitaryGroup (Reg n) ℂ) (j : Fin n) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin 4 => p j ≠ 0), ‖pauliCoefficient U.val p‖ ^ 2

/-- A unitary `U` is a quantum junta on qubit set `Q` when every Pauli word acting
nontrivially outside `Q` has zero Fourier coefficient. -/
def IsQuantumJunta (U : Matrix.unitaryGroup (Reg n) ℂ) (Q : Finset (Fin n)) : Prop :=
  ∀ p : Fin n → Fin 4, p ∉ pauliSupportedOutside Qᶜ → pauliCoefficient U.val p = 0

/-- Equivalently, a quantum junta on `Q` has zero influence on every qubit outside `Q`. -/
theorem qubitInfluence_eq_zero_of_notMem {U : Matrix.unitaryGroup (Reg n) ℂ}
    {Q : Finset (Fin n)} (hJ : IsQuantumJunta U Q) {j : Fin n} (hj : j ∉ Q) :
    qubitInfluence U j = 0 := by
  unfold qubitInfluence
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpj : p j ≠ 0 := (Finset.mem_filter.mp hp).2
  have hnot : p ∉ pauliSupportedOutside Qᶜ := by
    intro hmem
    exact hpj ((mem_pauliSupportedOutside.mp hmem) j (Finset.mem_compl.mpr hj))
  rw [hJ p hnot, norm_zero, zero_pow (by decide)]

/-- Step 1 of Algorithm 2 (Eqs. (177)–(179)): `n` influence queries at tolerance
`ε² / (160 k)` identify `T ⊆ Q` (`|T| ≤ k`) whose complement carries total Pauli
weight at most `ε² / 64`. -/
theorem junta_influence_step (U : Matrix.unitaryGroup (Reg n) ℂ)
    (Q : Finset (Fin n)) {k : ℕ} (hk : 1 ≤ k) (hQcard : Q.card ≤ k)
    (hJ : IsQuantumJunta U Q) {ε : ℝ} (hε : 0 < ε)
    (r : Fin n → ℝ)
    (hacc : ∀ j : Fin n,
      accepts (choiState U) (pauliTest (Finset.univ.filter fun p => p j = 0))
        (ε ^ 2 / (160 * k)) (r j)) :
    let T := Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j
    T ⊆ Q ∧ T.card ≤ k ∧
    ∑ p ∈ Finset.univ \ pauliSupportedOutside Tᶜ, ‖pauliCoefficient U.val p‖ ^ 2 ≤ ε ^ 2 / 64 := by
  dsimp only
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr (j : Fin n) : |1 - r j - qubitInfluence U j| ≤ ε ^ 2 / (160 * k) :=
    influence_query U j (ε ^ 2 / (160 * k)) (r j) (by positivity) (hacc j)
  have hTsubQ : T ⊆ Q := by
    intro j hj
    by_contra hjQ
    have hinf0 : qubitInfluence U j = 0 := qubitInfluence_eq_zero_of_notMem hJ hjQ
    have h1 := (abs_le.mp (herr j)).2
    rw [hinf0, sub_zero] at h1
    have hge : ε ^ 2 / (128 * k) ≤ 1 - r j := (Finset.mem_filter.mp hj).2
    have hlt : ε ^ 2 / (160 * (k : ℝ)) < ε ^ 2 / (128 * (k : ℝ)) := by
      refine div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    linarith
  have hTcard : T.card ≤ k := (Finset.card_le_card hTsubQ).trans hQcard
  have hinf_small (j : Fin n) (hj : j ∈ Tᶜ) : qubitInfluence U j ≤ ε ^ 2 / (64 * k) := by
    by_cases hjQ : j ∈ Q
    · have hjnotT : j ∉ T := Finset.mem_compl.mp hj
      have hlt : 1 - r j < ε ^ 2 / (128 * (k : ℝ)) := by
        by_contra hge
        push Not at hge
        exact hjnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
      have h1 := (abs_le.mp (herr j)).1
      have hfrac : ε ^ 2 / (128 * (k : ℝ)) + ε ^ 2 / (160 * (k : ℝ)) ≤ ε ^ 2 / (64 * (k : ℝ)) := by
        have hsum : (1 / (128 : ℝ) + 1 / (160 : ℝ)) ≤ 1 / (64 : ℝ) := by norm_num
        have hpos : 0 ≤ ε ^ 2 / (k : ℝ) := by positivity
        nlinarith [show ε ^ 2 / (128 * (k : ℝ)) = (1 / 128) * (ε ^ 2 / k) by ring,
          show ε ^ 2 / (160 * (k : ℝ)) = (1 / 160) * (ε ^ 2 / k) by ring,
          show ε ^ 2 / (64 * (k : ℝ)) = (1 / 64) * (ε ^ 2 / k) by ring]
      linarith
    · rw [qubitInfluence_eq_zero_of_notMem hJ hjQ]
      positivity
  have hsum_inf : ∑ j ∈ Tᶜ, qubitInfluence U j ≤ ε ^ 2 / 64 := by
    calc
      ∑ j ∈ Tᶜ, qubitInfluence U j
          = ∑ j ∈ Q \ T, qubitInfluence U j := by
        symm
        refine Finset.sum_subset (fun j hj => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2)
          fun j hj hnot => ?_
        have hjnotQ : j ∉ Q := fun hq => hnot (Finset.mem_sdiff.mpr ⟨hq, Finset.mem_compl.mp hj⟩)
        exact qubitInfluence_eq_zero_of_notMem hJ hjnotQ
      _ ≤ ∑ _j ∈ Q \ T, ε ^ 2 / (64 * (k : ℝ)) :=
        Finset.sum_le_sum fun j hj => hinf_small j (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2)
      _ = ((Q \ T).card : ℝ) * (ε ^ 2 / (64 * (k : ℝ))) := by simp
      _ ≤ (k : ℝ) * (ε ^ 2 / (64 * (k : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans hQcard)
      _ = ε ^ 2 / 64 := by field_simp [ne_of_gt hk_pos]
  refine ⟨hTsubQ, hTcard, ?_⟩
  calc
    ∑ p ∈ Finset.univ \ pauliSupportedOutside Tᶜ, ‖pauliCoefficient U.val p‖ ^ 2
        ≤ ∑ p ∈ Finset.univ \ pauliSupportedOutside Tᶜ,
            ∑ j ∈ Tᶜ, if p j ≠ 0 then ‖pauliCoefficient U.val p‖ ^ 2 else 0 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hnot : p ∉ pauliSupportedOutside Tᶜ := (Finset.mem_sdiff.mp hp).2
      have hex : ∃ j ∈ Tᶜ, p j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hnot (mem_pauliSupportedOutside.mpr hall)
      obtain ⟨j0, hj0, hpj0⟩ := hex
      calc
        ‖pauliCoefficient U.val p‖ ^ 2
            = if p j0 ≠ 0 then ‖pauliCoefficient U.val p‖ ^ 2 else 0 := by simp [hpj0]
        _ ≤ ∑ j ∈ Tᶜ, if p j ≠ 0 then ‖pauliCoefficient U.val p‖ ^ 2 else 0 :=
          Finset.single_le_sum (f := fun j => if p j ≠ 0 then ‖pauliCoefficient U.val p‖ ^ 2 else 0)
            (fun _ _ => by split_ifs <;> positivity) hj0
    _ ≤ ∑ p : Fin n → Fin 4,
          ∑ j ∈ Tᶜ, if p j ≠ 0 then ‖pauliCoefficient U.val p‖ ^ 2 else 0 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    _ = ∑ j ∈ Tᶜ, qubitInfluence U j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [qubitInfluence, Finset.sum_filter]
    _ ≤ ε ^ 2 / 64 := hsum_inf

/-- Imaginary-part Bell-basis interference observable `i (|v(p)⟩⟨v(q)| - |v(q)⟩⟨v(p)|)`
for tomography of complex off-diagonal Choi entries. -/
noncomputable def signDiffImagObs (p q : Fin n → Fin 4) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  ((1 / 2 : ℂ) ^ n * Complex.I) •
    (vecMulVec (entries (pauliWord p)) (star (entries (pauliWord q))) -
     vecMulVec (entries (pauliWord q)) (star (entries (pauliWord p))))

/-- For distinct Pauli words `p ≠ q`, `signDiffImagObs p q` is Hermitian with operator
norm at most `1`, and measures `2 Im(star Â_p · Â_q)` on `choi A` for any matrix `A`. -/
theorem signDiffImagObs_spec {p q : Fin n → Fin 4} (hpq : p ≠ q) :
    (signDiffImagObs p q).IsHermitian ∧
    ‖signDiffImagObs p q‖ ≤ 1 ∧
    ∀ A : Matrix (Reg n) (Reg n) ℂ,
      (signDiffImagObs p q * choi A).trace.re =
        -2 * (star (pauliCoefficient A p) * pauliCoefficient A q).im := by
  have hHerm : (signDiffImagObs p q).IsHermitian := by
    unfold signDiffImagObs
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub]
    have hpow : star ((1 / 2 : ℂ) ^ n * Complex.I) = -((1 / 2 : ℂ) ^ n * Complex.I) := by
      simp
    have hv (u w : Reg n × Reg n → ℂ) :
        (vecMulVec u (star w))ᴴ = vecMulVec w (star u) := by
      ext i j
      simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
    rw [hpow, hv, hv, neg_smul, ← smul_neg, neg_sub]
  have hNorm : ‖signDiffImagObs p q‖ ≤ 1 := by
    have hdot (a b : Fin n → Fin 4) :
        star (entries (pauliWord a)) ⬝ᵥ entries (pauliWord b) =
          if a = b then (2 : ℂ) ^ n else 0 := by
      rw [entries_dot, word_adjoint, pauli_word_trace_mul]
    have hsq : signDiffImagObs p q * signDiffImagObs p q = choi (pauliWord p) + choi (pauliWord q) := by
      unfold signDiffImagObs choi
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
        vecMulVec_mul_vecMulVec, hdot q p, hdot q q, hdot p p, hdot p q,
        ite_eq_right (Ne.symm hpq), ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hpq]
      simp only [zero_smul, vecMulVec_zero, zero_sub, sub_zero, vecMulVec_smul]
      ext i j
      simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
        smul_eq_mul]
      have hc : (1 / 2 : ℂ) ^ n * Complex.I * ((1 / 2 : ℂ) ^ n * Complex.I * (2 : ℂ) ^ n) =
          -((1 / 2 : ℂ) ^ n) := by
        have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
          rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination ((1 / 2 : ℂ) ^ n * (Complex.I * Complex.I)) * h1 + (1 / 2 : ℂ) ^ n * hI
      have hfactor (a : Fin n → Fin 4) :
          ((1 / 2 : ℂ) ^ n * Complex.I) * (((1 / 2 : ℂ) ^ n * Complex.I) *
            ((2 : ℂ) ^ n * vecMulVec (entries (pauliWord a)) (star (entries (pauliWord a))) i j)) =
          -((1 / 2 : ℂ) ^ n * vecMulVec (entries (pauliWord a)) (star (entries (pauliWord a))) i j) := by
        linear_combination vecMulVec (entries (pauliWord a)) (star (entries (pauliWord a))) i j * hc
      linear_combination -(hfactor p) - (hfactor q)
    have hsum_eq : choi (pauliWord p) + choi (pauliWord q) = pauliTest {p, q} := by
      unfold pauliTest
      rw [Finset.sum_pair hpq]
    have hstar : ‖star (signDiffImagObs p q) * signDiffImagObs p q‖ =
        ‖signDiffImagObs p q‖ * ‖signDiffImagObs p q‖ := CStarRing.norm_star_mul_self
    rw [Matrix.star_eq_conjTranspose, hHerm.eq, hsq, hsum_eq] at hstar
    have hle : ‖pauliTest {p, q}‖ ≤ 1 := pauliTest_norm {p, q}
    nlinarith [norm_nonneg (signDiffImagObs p q)]
  refine ⟨hHerm, hNorm, fun A => ?_⟩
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
      (signDiffImagObs p q * choi A).trace =
        Complex.I * (star (pauliCoefficient A p) * pauliCoefficient A q -
          star (pauliCoefficient A q) * pauliCoefficient A p) := by
    have hsplit : signDiffImagObs p q =
        Complex.I • (((1 / 2 : ℂ) ^ n •
            vecMulVec (entries (pauliWord p)) (star (entries (pauliWord q)))) -
          ((1 / 2 : ℂ) ^ n •
            vecMulVec (entries (pauliWord q)) (star (entries (pauliWord p))))) := by
      unfold signDiffImagObs
      rw [← smul_sub, smul_smul, mul_comm]
    rw [hsplit, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub,
      htr_term p q, htr_term q p, smul_eq_mul]
  rw [htr]
  let z : ℂ := star (pauliCoefficient A p) * pauliCoefficient A q
  have hconj : star (pauliCoefficient A q) * pauliCoefficient A p = star z := by
    simp only [z, star_mul', star_star, mul_comm]
  rw [hconj]
  change (Complex.I * (z - star z)).re = -2 * z.im
  simp [Complex.mul_re, Complex.sub_im]
  ring

/-- Complex-matrix version of `signDiffObs`: for any `p ≠ q` and arbitrary complex
matrix `A`, `(signDiffObs p q * choi A).trace.re = 2 Re(star Â_p · Â_q)`. -/
theorem signDiffObs_complex_eval {p q : Fin n → Fin 4} (_hpq : p ≠ q)
    (A : Matrix (Reg n) (Reg n) ℂ) :
    (signDiffObs p q * choi A).trace.re =
      2 * (star (pauliCoefficient A p) * pauliCoefficient A q).re := by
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
  rw [htr]
  let z : ℂ := star (pauliCoefficient A p) * pauliCoefficient A q
  have hconj : star (pauliCoefficient A q) * pauliCoefficient A p = star z := by
    simp only [z, star_mul', star_star, mul_comm]
  rw [hconj]
  change (z + star z).re = 2 * z.re
  simp
  ring

/-- Single-qubit Pauli twirl identity: `(1 / 4) ∑_a P_a P_b P_a = δ_{b, 0} I`. -/
private theorem single_qubit_pauli_twirl (b : Fin 4) :
    (∑ a : Fin 4, pauliBool a * pauliBool b * pauliBool a) =
      if b = 0 then (4 : ℂ) • (1 : Matrix Bool Bool ℂ) else 0 := by
  fin_cases b <;> ext x y <;> cases x <;> cases y <;>
    simp [Fin.sum_univ_four, pauliBool, pauliYBool, PauliX, PauliZ, permMatrix, Matrix.mul_apply] <;>
    ring_nf

/-- Pauli truncation of a matrix `A` onto words supported inside `T` (acting as `I` on `Tᶜ`). -/
noncomputable def juntaProjectMat (T : Finset (Fin n)) (A : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (Reg n) (Reg n) ℂ :=
  ∑ p ∈ pauliSupportedOutside Tᶜ, pauliCoefficient A p • pauliWord p

/-- Pauli twirling representation of `juntaProjectMat`: averaging `P_q A P_q` over all
Pauli strings `q` supported on `Tᶜ` projects `A` onto `pauliSupportedOutside Tᶜ`. -/
theorem juntaProjectMat_eq_twirl (T : Finset (Fin n)) (A : Matrix (Reg n) (Reg n) ℂ) :
    juntaProjectMat T A =
      ((1 / 4 : ℂ) ^ Tᶜ.card) •
        ∑ q ∈ pauliSupportedOutside T, pauliWord q * A * pauliWord q := by
  have hword (p : Fin n → Fin 4) :
      ((1 / 4 : ℂ) ^ Tᶜ.card) •
        (∑ q ∈ pauliSupportedOutside T, pauliWord q * pauliWord p * pauliWord q) =
      if p ∈ pauliSupportedOutside Tᶜ then pauliWord p else 0 := by
    ext x y
    have hmul_entry (q : Fin n → Fin 4) :
        (pauliWord q * pauliWord p * pauliWord q) x y =
          ∏ j : Fin n, (pauliBool (q j) * pauliBool (p j) * pauliBool (q j)) (x j) (y j) := by
      have h2 (u v : Fin n → Fin 4) (a b : Reg n) :
          (pauliWord u * pauliWord v) a b =
            ∏ j : Fin n, (pauliBool (u j) * pauliBool (v j)) (a j) (b j) := by
        simp only [Matrix.mul_apply, pauliWord]
        simp_rw [← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (fun j c => pauliBool (u j) (a j) c * pauliBool (v j) c (b j))]
      rw [Matrix.mul_apply]
      simp_rw [h2, pauliWord, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun j c =>
        (pauliBool (q j) * pauliBool (p j)) (x j) c * pauliBool (q j) c (y j))]
      rfl
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hmul_entry]
    rw [pauliSupportedOutside,
      ← Finset.prod_univ_sum (t := fun j => if j ∈ T then ({0} : Finset (Fin 4)) else Finset.univ)
        (f := fun j a => (pauliBool a * pauliBool (p j) * pauliBool a) (x j) (y j))]
    have hfactor (j : Fin n) :
        (∑ a ∈ (if j ∈ T then ({0} : Finset (Fin 4)) else Finset.univ),
            (pauliBool a * pauliBool (p j) * pauliBool a) (x j) (y j)) =
          if j ∈ T then pauliBool (p j) (x j) (y j)
          else if p j = 0 then (4 : ℂ) * (if x j = y j then 1 else 0) else 0 := by
      by_cases hj : j ∈ T
      · simp only [ite_eq_left hj, Finset.sum_singleton]
        have h0 : pauliBool 0 = 1 := by
          ext a b; cases a <;> cases b <;> simp [pauliBool]
        rw [h0, Matrix.one_mul, Matrix.mul_one]
      · simp only [ite_eq_right hj]
        have ht := congrFun (congrFun (single_qubit_pauli_twirl (p j)) (x j)) (y j)
        simp only [Matrix.sum_apply] at ht
        rw [ht]
        by_cases hpj : p j = 0
        · simp [hpj, Matrix.one_apply]
        · simp [hpj]
    simp_rw [hfactor]
    by_cases hp : p ∈ pauliSupportedOutside Tᶜ
    · rw [ite_eq_left hp]
      have hp0 (j : Fin n) (hj : j ∉ T) : p j = 0 :=
        mem_pauliSupportedOutside.mp hp j (Finset.mem_compl.mpr hj)
      have hterm (j : Fin n) :
          (if j ∈ T then pauliBool (p j) (x j) (y j)
           else if p j = 0 then (4 : ℂ) * (if x j = y j then 1 else 0) else 0) =
          (if j ∈ T then (1 : ℂ) else 4) * pauliBool (p j) (x j) (y j) := by
        by_cases hj : j ∈ T
        · simp [hj]
        · have h0 : p j = 0 := hp0 j hj
          have hp0m : pauliBool 0 (x j) (y j) = if x j = y j then 1 else 0 := by
            cases x j <;> cases y j <;> simp [pauliBool]
          simp [hj, h0, hp0m]
      simp_rw [hterm, Finset.prod_mul_distrib]
      have h4 : (∏ j : Fin n, if j ∈ T then (1 : ℂ) else 4) = (4 : ℂ) ^ Tᶜ.card := by
        have hrew : (∏ j : Fin n, if j ∈ T then (1 : ℂ) else 4) =
            ∏ j : Fin n, if j ∈ Tᶜ then (4 : ℂ) else 1 := by
          refine Finset.prod_congr rfl fun j _ => by by_cases hj : j ∈ T <;> simp [hj]
        rw [hrew, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h4, ← mul_assoc]
      have hc : (1 / 4 : ℂ) ^ Tᶜ.card * (4 : ℂ) ^ Tᶜ.card = 1 := by
        rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
      rw [hc, one_mul, pauliWord]
    · rw [ite_eq_right hp, Matrix.zero_apply]
      have hex : ∃ j ∈ Tᶜ, p j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hp (mem_pauliSupportedOutside.mpr hall)
      obtain ⟨j0, hj0, hpj0⟩ := hex
      have hj0T : j0 ∉ T := Finset.mem_compl.mp hj0
      have hprod0 :
          (∏ j : Fin n,
            if j ∈ T then pauliBool (p j) (x j) (y j)
            else if p j = 0 then (4 : ℂ) * (if x j = y j then 1 else 0) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0T, hpj0])
      rw [hprod0, mul_zero]
  conv_rhs =>
    rw [word_expansion A]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm, Finset.smul_sum]
  have hterm (p : Fin n → Fin 4) :
      ((1 / 4 : ℂ) ^ Tᶜ.card) •
        ∑ q ∈ pauliSupportedOutside T, pauliCoefficient A p • (pauliWord q * pauliWord p * pauliWord q) =
      if p ∈ pauliSupportedOutside Tᶜ then pauliCoefficient A p • pauliWord p else 0 := by
    rw [← Finset.smul_sum, smul_comm, hword p]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  rfl

/-- Twirling a unitary yields a contraction: `‖juntaProjectMat T U.val‖ ≤ 1`. -/
theorem juntaProjectMat_norm_le_one (T : Finset (Fin n)) (U : Matrix.unitaryGroup (Reg n) ℂ) :
    ‖juntaProjectMat T U.val‖ ≤ 1 := by
  rw [juntaProjectMat_eq_twirl]
  have hunit (q : Fin n → Fin 4) : ‖pauliWord q * U.val * pauliWord q‖ ≤ 1 := by
    refine l2_opNorm_le_of_mulVec_sq _ 1 (by norm_num) fun v => ?_
    have hV : (pauliWord q * U.val * pauliWord q)ᴴ * (pauliWord q * U.val * pauliWord q) = 1 := by
      have hP : (pauliWord q)ᴴ * pauliWord q = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (word_unitary q)
      have hU : U.valᴴ * U.val = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (pauliWord q)ᴴ (pauliWord q), hP, Matrix.one_mul,
        ← Matrix.mul_assoc U.valᴴ U.val, hU, Matrix.one_mul, hP]
    have hsq :
        (∑ i, ‖((pauliWord q * U.val * pauliWord q) *ᵥ v) i‖ ^ 2 : ℝ) = ∑ i, ‖v i‖ ^ 2 := by
      have hdot :
          star ((pauliWord q * U.val * pauliWord q) *ᵥ v) ⬝ᵥ
            ((pauliWord q * U.val * pauliWord q) *ᵥ v) = star v ⬝ᵥ v := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV,
          Matrix.one_mulVec]
      have hre := congrArg Complex.re hdot
      have hnorm (w : Reg n → ℂ) : (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [hnorm, hnorm] at hre
      exact hre
    rw [one_pow, one_mul, hsq]
  calc
    ‖((1 / 4 : ℂ) ^ Tᶜ.card) • ∑ q ∈ pauliSupportedOutside T, pauliWord q * U.val * pauliWord q‖
        = ‖(1 / 4 : ℂ) ^ Tᶜ.card‖ *
            ‖∑ q ∈ pauliSupportedOutside T, pauliWord q * U.val * pauliWord q‖ := norm_smul _ _
    _ ≤ ‖(1 / 4 : ℂ) ^ Tᶜ.card‖ *
          ∑ q ∈ pauliSupportedOutside T, ‖pauliWord q * U.val * pauliWord q‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ (1 / 4 : ℝ) ^ Tᶜ.card * ∑ _q ∈ pauliSupportedOutside T, (1 : ℝ) := by
        have hnorm_c : ‖(1 / 4 : ℂ) ^ Tᶜ.card‖ = (1 / 4 : ℝ) ^ Tᶜ.card := by
          rw [norm_pow, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
        rw [hnorm_c]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hunit q) (by positivity)
    _ = (1 / 4 : ℝ) ^ Tᶜ.card * (4 : ℝ) ^ Tᶜ.card := by
        simp [card_pauliSupportedOutside T]
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Embed a matrix on qubit subset `T` into `Reg n` by tensoring with `I` on `Tᶜ`. -/
def juntaEmbed (T : Finset (Fin n)) (M : Matrix (T → Bool) (T → Bool) ℂ) :
    Matrix (Reg n) (Reg n) ℂ :=
  fun x y =>
    if ∀ j : Fin n, j ∉ T → x j = y j then
      M (fun j => x j.1) (fun j => y j.1)
    else 0

theorem juntaEmbed_mul (T : Finset (Fin n)) (A B : Matrix (T → Bool) (T → Bool) ℂ) :
    juntaEmbed T (A * B) = juntaEmbed T A * juntaEmbed T B := by
  ext x y
  simp only [juntaEmbed, Matrix.mul_apply]
  by_cases hxy : ∀ j : Fin n, j ∉ T → x j = y j
  · rw [ite_eq_left hxy]
    let e : (T → Bool) → Reg n := fun a j => if hj : j ∈ T then a ⟨j, hj⟩ else x j
    have he_inj : Function.Injective e := by
      intro a b hab
      funext ⟨j, hj⟩
      have := congrFun hab j
      simpa [e, hj] using this
    let f : Reg n → ℂ := fun z =>
      (if ∀ j ∉ T, x j = z j then A (fun j => x j.1) (fun j => z j.1) else 0) *
      (if ∀ j ∉ T, z j = y j then B (fun j => z j.1) (fun j => y j.1) else 0)
    have hterm (a : T → Bool) :
        A (fun j => x j.1) a * B a (fun j => y j.1) = f (e a) := by
      have h1 : ∀ j ∉ T, x j = e a j := fun j hj => by simp [e, hj]
      have h2 : ∀ j ∉ T, e a j = y j := fun j hj => by simp [e, hj, hxy j hj]
      have h3 : (fun j : T => e a j.1) = a := by funext ⟨j, hj⟩; simp [e, hj]
      simp only [f, ite_eq_left h1, ite_eq_left h2, h3]
    simp_rw [hterm]
    change ∑ a : T → Bool, f (e a) = ∑ z : Reg n, f z
    rw [← Finset.sum_image (s := (Finset.univ : Finset (T → Bool)))
      (f := f) (g := e) (fun a _ b _ h => he_inj h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    by_cases hxz : ∀ j ∉ T, x j = z j
    · exfalso
      apply hz
      refine Finset.mem_image.mpr ⟨fun j => z j.1, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j ∈ T
      · simp [e, hj]
      · simp [e, hj, hxz j hj]
    · simp [f, hxz]
  · rw [ite_eq_right hxy]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ j ∉ T, x j = z j
    · have hzy : ¬ ∀ j ∉ T, z j = y j := fun h => hxy fun j hj => (hxz j hj).trans (h j hj)
      simp [hzy]
    · simp [hxz]

theorem juntaEmbed_one (T : Finset (Fin n)) :
    juntaEmbed T (1 : Matrix (T → Bool) (T → Bool) ℂ) = 1 := by
  ext x y
  simp only [juntaEmbed, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    by_cases hout : ∀ j ∉ T, x j = y j
    · rw [ite_eq_left hout]
      have hne : (fun j : T => x j.1) ≠ (fun j : T => y j.1) := by
        intro heq
        apply hxy
        funext j
        by_cases hj : j ∈ T
        · exact congrFun heq ⟨j, hj⟩
        · exact hout j hj
      simp [hne]
    · simp [hout]

theorem juntaEmbed_conjTranspose (T : Finset (Fin n)) (M : Matrix (T → Bool) (T → Bool) ℂ) :
    (juntaEmbed T M)ᴴ = juntaEmbed T Mᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, juntaEmbed]
  have hsymm : (∀ j ∉ T, y j = x j) ↔ (∀ j ∉ T, x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j ∉ T, x j = y j
  · rw [ite_eq_left (hsymm.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hsymm.mp h), ite_eq_right h, star_zero]

theorem juntaEmbed_trace (T : Finset (Fin n)) (M : Matrix (T → Bool) (T → Bool) ℂ) :
    (juntaEmbed T M).trace = (2 : ℂ) ^ Tᶜ.card * M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, juntaEmbed]
  let e : Reg n ≃ (T → Bool) × (↥(Tᶜ) → Bool) :=
    { toFun := fun x => (fun j => x j.1, fun j => x j.1)
      invFun := fun p j => if hj : j ∈ T then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_compl.mpr hj⟩
      left_inv := fun x => by
        funext j
        by_cases hj : j ∈ T <;> simp [hj]
      right_inv := fun ⟨a, b⟩ => by
        ext ⟨j, hj⟩
        · simp [hj]
        · have hnot : j ∉ T := Finset.mem_compl.mp hj
          simp [hnot] }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  have hinner (a : T → Bool) :
      (∑ b : ↥(Tᶜ) → Bool,
        if ∀ j ∉ T, True then
          M (fun j => e.symm (a, b) j.1) (fun j => e.symm (a, b) j.1)
        else 0) =
      (2 : ℂ) ^ Tᶜ.card * M a a := by
    have hsimp (b : ↥(Tᶜ) → Bool) :
        (if ∀ j ∉ T, True then
          M (fun j => e.symm (a, b) j.1) (fun j => e.symm (a, b) j.1)
        else 0) = M a a := by
      have harg : (fun j : T => e.symm (a, b) j.1) = a := by
        funext ⟨j, hj⟩
        simp [e, hj]
      simp [harg]
    rw [Finset.sum_congr rfl fun b _ => hsimp b]
    simp [Finset.sum_const, Fintype.card_coe, Finset.card_compl]
  calc
    ∑ x : T → Bool, ∑ y : ↥(Tᶜ) → Bool,
        (if ∀ j ∉ T, True then
          M (fun j => e.symm (x, y) j.1) (fun j => e.symm (x, y) j.1)
        else 0)
        = ∑ x : T → Bool, (2 : ℂ) ^ Tᶜ.card * M x x :=
      Finset.sum_congr rfl fun x _ => hinner x
    _ = (2 : ℂ) ^ Tᶜ.card * ∑ x : T → Bool, M x x := (Finset.mul_sum _ _ _).symm

/-- Canonical decomposition `Reg n ≃ (T → Bool) × (↥(Tᶜ) → Bool)` splitting coordinates in `T` vs `Tᶜ`. -/
def splitJuntaEquiv (T : Finset (Fin n)) : Reg n ≃ (T → Bool) × (↥(Tᶜ) → Bool) where
  toFun x := (fun j => x j.1, fun j => x j.1)
  invFun p j := if hj : j ∈ T then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_compl.mpr hj⟩
  left_inv x := by
    funext j
    by_cases hj : j ∈ T <;> simp [hj]
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext ⟨j, hj⟩
    · simp [hj]
    · have hnot : j ∉ T := Finset.mem_compl.mp hj
      simp [hnot]

/-- Every matrix embedded via `juntaEmbed T` vanishes on Pauli words outside
`pauliSupportedOutside Tᶜ`. -/
theorem pauliCoefficient_juntaEmbed_eq_zero (T : Finset (Fin n))
    (M : Matrix (T → Bool) (T → Bool) ℂ) {p : Fin n → Fin 4}
    (hp : p ∉ pauliSupportedOutside Tᶜ) :
    pauliCoefficient (juntaEmbed T M) p = 0 := by
  have hex : ∃ j ∈ Tᶜ, p j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp (mem_pauliSupportedOutside.mpr hall)
  obtain ⟨j0, hj0, hpj0⟩ := hex
  unfold pauliCoefficient
  suffices htr : (pauliWord p * juntaEmbed T M).trace = 0 by rw [htr, mul_zero]
  let e := splitJuntaEquiv T
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliWord, juntaEmbed]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner (a : T → Bool) (b : ↥(Tᶜ) → Bool) :
      (∑ y : Reg n,
          (∏ j, pauliBool (p j) (e.symm (a, b) j) (y j)) *
            if ∀ j ∉ T, y j = e.symm (a, b) j then
              M (fun j => y j.1) (fun j => e.symm (a, b) j.1)
            else 0) =
      (∏ j : ↥(Tᶜ), pauliBool (p j.1) (b j) (b j)) *
        ∑ a' : T → Bool, (∏ j : T, pauliBool (p j.1) (a j) (a' j)) * M a' a := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hkill (a' : T → Bool) (b' : ↥(Tᶜ) → Bool) :
        (∏ j, pauliBool (p j) (e.symm (a, b) j) (e.symm (a', b') j)) *
          (if ∀ j ∉ T, e.symm (a', b') j = e.symm (a, b) j then
            M (fun j => e.symm (a', b') j.1) (fun j => e.symm (a, b) j.1)
          else 0) =
        if b' = b then
          (∏ j : ↥(Tᶜ), pauliBool (p j.1) (b j) (b j)) *
            ((∏ j : T, pauliBool (p j.1) (a j) (a' j)) * M a' a)
        else 0 := by
      have hcond : (∀ j ∉ T, e.symm (a', b') j = e.symm (a, b) j) ↔ b' = b := by
        constructor
        · intro h
          funext ⟨j, hj⟩
          have hjT : j ∉ T := Finset.mem_compl.mp hj
          simpa [e, splitJuntaEquiv, hjT] using h j hjT
        · rintro rfl j hj
          simp [e, splitJuntaEquiv, hj]
      by_cases hb : b' = b
      · subst hb
        rw [ite_eq_left (hcond.mpr rfl), ite_eq_left rfl]
        have harg1 : (fun j : T => e.symm (a', b') j.1) = a' := by
          funext ⟨j, hj⟩; simp [e, splitJuntaEquiv, hj]
        have harg2 : (fun j : T => e.symm (a, b') j.1) = a := by
          funext ⟨j, hj⟩; simp [e, splitJuntaEquiv, hj]
        rw [harg1, harg2]
        have hprod :
            (∏ j : Fin n, pauliBool (p j) (e.symm (a, b') j) (e.symm (a', b') j)) =
            (∏ j : T, pauliBool (p j.1) (a j) (a' j)) *
              (∏ j : ↥(Tᶜ), pauliBool (p j.1) (b' j) (b' j)) := by
          rw [← Finset.prod_compl_mul_prod T (fun j => pauliBool (p j) (e.symm (a, b') j) (e.symm (a', b') j))]
          rw [mul_comm, ← Finset.prod_coe_sort T, ← Finset.prod_coe_sort Tᶜ]
          congr 1
          · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [e, splitJuntaEquiv, hj]
          · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => ?_
            have hjT : j ∉ T := Finset.mem_compl.mp hj
            simp [e, splitJuntaEquiv, hjT]
        rw [hprod]
        ring
      · rw [ite_eq_right (mt hcond.mp hb), ite_eq_right hb, mul_zero]
    simp_rw [hkill, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  simp_rw [hinner]
  have hzero_b : (∑ b : ↥(Tᶜ) → Bool, ∏ j : ↥(Tᶜ), pauliBool (p j.1) (b j) (b j)) = 0 := by
    rw [← Fintype.prod_sum (fun (j : ↥(Tᶜ)) (x : Bool) => pauliBool (p j.1) x x)]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j0, hj0⟩) ?_
    have htr0 : ∀ a : Fin 4, a ≠ 0 → ∑ x : Bool, pauliBool a x x = 0 := by
      intro a ha
      fin_cases a
      · exact (ha rfl).elim
      · simp [pauliBool, PauliX, permMatrix]
      · simp [pauliBool, pauliYBool]
      · simp [pauliBool, PauliZ]
    exact htr0 (p j0) hpj0
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_mul, hzero_b, zero_mul]

/-- The Pauli projection `juntaProjectMat T A` is `juntaEmbed T` of a `T`-register matrix
whose operator norm is bounded by `‖juntaProjectMat T A‖`. -/
noncomputable def juntaRestrictMat (T : Finset (Fin n)) (A : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (T → Bool) (T → Bool) ℂ :=
  fun a b =>
    juntaProjectMat T A (splitJuntaEquiv T |>.symm (a, fun _ => false))
                        (splitJuntaEquiv T |>.symm (b, fun _ => false))

theorem juntaProjectMat_eq_embed (T : Finset (Fin n)) (A : Matrix (Reg n) (Reg n) ℂ) :
    juntaProjectMat T A = juntaEmbed T (juntaRestrictMat T A) := by
  have hword (p : Fin n → Fin 4) (hp : p ∈ pauliSupportedOutside Tᶜ) (x y : Reg n) :
      pauliWord p x y =
        if ∀ j ∉ T, x j = y j then
          ∏ j : T, pauliBool (p j.1) (x j.1) (y j.1)
        else 0 := by
    rw [pauliWord, ← Finset.prod_compl_mul_prod T]
    have hcompl :
        (∏ j ∈ Tᶜ, pauliBool (p j) (x j) (y j)) = if ∀ j ∉ T, x j = y j then 1 else 0 := by
      have hterm (j : Fin n) (hj : j ∈ Tᶜ) :
          pauliBool (p j) (x j) (y j) = if x j = y j then 1 else 0 := by
        have hpj : p j = 0 := mem_pauliSupportedOutside.mp hp j hj
        rw [hpj]
        cases x j <;> cases y j <;> simp [pauliBool]
      rw [Finset.prod_congr rfl hterm, Finset.prod_boole]
      simp [Finset.mem_compl]
    rw [hcompl]
    split_ifs with h
    · rw [one_mul, ← Finset.prod_coe_sort T]
    · rw [zero_mul]
  ext x y
  simp only [juntaEmbed, juntaRestrictMat]
  by_cases hxy : ∀ j ∉ T, x j = y j
  · rw [ite_eq_left hxy]
    unfold juntaProjectMat
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    rw [hword p hp, ite_eq_left hxy, hword p hp]
    have hconst : ∀ j ∉ T,
        (splitJuntaEquiv T).symm (fun j : T => x j.1, fun _ => false) j =
        (splitJuntaEquiv T).symm (fun j : T => y j.1, fun _ => false) j := by
      intro j hj
      simp [splitJuntaEquiv, hj]
    rw [ite_eq_left hconst]
    refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [splitJuntaEquiv, hj]
  · rw [ite_eq_right hxy]
    unfold juntaProjectMat
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hword p hp, ite_eq_right hxy, mul_zero]

theorem juntaRestrictMat_norm_le (T : Finset (Fin n)) (A : Matrix (Reg n) (Reg n) ℂ) :
    ‖juntaRestrictMat T A‖ ≤ ‖juntaProjectMat T A‖ := by
  refine l2_opNorm_le_of_mulVec_sq _ ‖juntaProjectMat T A‖ (norm_nonneg _) fun v => ?_
  let e := splitJuntaEquiv T
  let vExt : Reg n → ℂ := fun x =>
    if (e x).2 = fun _ => false then v (e x).1 else 0
  have hvExt_sq : ∑ x : Reg n, ‖vExt x‖ ^ 2 = ∑ a : T → Bool, ‖v a‖ ^ 2 := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm (a : T → Bool) (b : ↥(Tᶜ) → Bool) :
        ‖vExt (e.symm (a, b))‖ ^ 2 = if b = fun _ => false then ‖v a‖ ^ 2 else 0 := by
      simp [vExt]
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmul_eq (a : T → Bool) :
      (juntaProjectMat T A *ᵥ vExt) (e.symm (a, fun _ => false)) =
        (juntaRestrictMat T A *ᵥ v) a := by
    rw [juntaProjectMat_eq_embed]
    simp only [Matrix.mulVec, dotProduct, juntaEmbed, vExt]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm (a' : T → Bool) (b' : ↥(Tᶜ) → Bool) :
        (if ∀ j ∉ T, e.symm (a, fun _ => false) j = e.symm (a', b') j then
          juntaRestrictMat T A (fun j => e.symm (a, fun _ => false) j.1)
            (fun j => e.symm (a', b') j.1)
        else 0) * (if (e (e.symm (a', b'))).2 = fun _ => false then v (e (e.symm (a', b'))).1 else 0) =
        if b' = fun _ => false then juntaRestrictMat T A a a' * v a' else 0 := by
      simp only [Equiv.apply_symm_apply]
      by_cases hb : b' = fun _ => false
      · subst hb
        have h1 : ∀ j ∉ T, e.symm (a, fun _ => false) j = e.symm (a', fun _ => false) j := by
          intro j hj; simp [e, splitJuntaEquiv, hj]
        have h2 : (fun j : T => e.symm (a, fun _ => false) j.1) = a := by
          funext ⟨j, hj⟩; simp [e, splitJuntaEquiv, hj]
        have h3 : (fun j : T => e.symm (a', fun _ => false) j.1) = a' := by
          funext ⟨j, hj⟩; simp [e, splitJuntaEquiv, hj]
        rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_left rfl, h2, h3]
      · rw [ite_eq_right hb, ite_eq_right hb, mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsub : ∑ a : T → Bool, ‖(juntaRestrictMat T A *ᵥ v) a‖ ^ 2 ≤
      ∑ x : Reg n, ‖(juntaProjectMat T A *ᵥ vExt) x‖ ^ 2 := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← hmul_eq a]
    exact Finset.single_le_sum (f := fun b : ↥(Tᶜ) → Bool =>
        ‖(juntaProjectMat T A *ᵥ vExt) (e.symm (a, b))‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ => false))
  calc
    ∑ a : T → Bool, ‖(juntaRestrictMat T A *ᵥ v) a‖ ^ 2
        ≤ ∑ x : Reg n, ‖(juntaProjectMat T A *ᵥ vExt) x‖ ^ 2 := hsub
    _ ≤ ‖juntaProjectMat T A‖ ^ 2 * ∑ x : Reg n, ‖vExt x‖ ^ 2 :=
        mulVec_sq_le_l2_opNorm_sq _ _
    _ = ‖juntaProjectMat T A‖ ^ 2 * ∑ a : T → Bool, ‖v a‖ ^ 2 := by rw [hvExt_sq]

/-- Polar-decomposition unitary approximation for any finite contraction `M` (`‖M‖ ≤ 1`):
there exists a unitary `W₀` with `Re Tr(W₀ᴴ M) ≥ Re Tr(Mᴴ M)`. -/
theorem exists_polar_unitary {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (hM : ‖M‖ ≤ 1) :
    ∃ W₀ : Matrix.unitaryGroup J ℂ,
      ((Mᴴ * M).trace).re ≤ ((W₀.valᴴ * M).trace).re := by
  let H : Matrix J J ℂ := Mᴴ * M
  have hPos : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH : H.IsHermitian := hPos.isHermitian
  let e : OrthonormalBasis J ℂ (EuclideanSpace ℂ J) := hH.eigenvectorBasis
  let ev : J → ℝ := hH.eigenvalues
  have hev_nn (i : J) : 0 ≤ ev i := hPos.eigenvalues_nonneg i
  have he_mul (i : J) : H *ᵥ (e i).ofLp = (ev i : ℂ) • (e i).ofLp :=
    hH.mulVec_eigenvectorBasis i
  have he_dot (i j : J) : star (e i).ofLp ⬝ᵥ (e j).ofLp = if i = j then 1 else 0 := by
    have h1 := e.orthonormal.2
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
      have hsq : (star (e i).ofLp ⬝ᵥ (e i).ofLp) = ((‖e i‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [hsq, hnorm]; simp
    · rw [ite_eq_right hij]
      have horth : @inner ℂ _ _ (e i) (e j) = 0 := h1 hij
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using horth
  have hM_dot (i j : J) :
      star (M *ᵥ (e i).ofLp) ⬝ᵥ (M *ᵥ (e j).ofLp) = if i = j then (ev i : ℂ) else 0 := by
    calc
      star (M *ᵥ (e i).ofLp) ⬝ᵥ (M *ᵥ (e j).ofLp)
          = (star (e i).ofLp ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ (e j).ofLp) := by rw [Matrix.star_mulVec]
      _ = star (e i).ofLp ⬝ᵥ (H *ᵥ (e j).ofLp) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = (ev j : ℂ) * (star (e i).ofLp ⬝ᵥ (e j).ofLp) := by
          rw [he_mul j, dotProduct_smul, smul_eq_mul]
      _ = if i = j then (ev i : ℂ) else 0 := by
          rw [he_dot i j]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
  have hev_le1 (i : J) : ev i ≤ 1 := by
    have hnorm : ∑ k, ‖(e i).ofLp k‖ ^ 2 = 1 := by
      have h1 := congrArg (fun x : ℝ => x ^ 2) (e.orthonormal.1 i)
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        one_pow] at h1
      exact h1
    have hsq_M : ∑ k, ‖(M *ᵥ (e i).ofLp) k‖ ^ 2 = ev i := by
      have h1 := congrArg Complex.re (hM_dot i i)
      rw [ite_eq_left rfl, Complex.ofReal_re] at h1
      rw [← h1]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hle := mulVec_sq_le_l2_opNorm_sq M (e i).ofLp
    rw [hsq_M, hnorm, mul_one] at hle
    nlinarith [norm_nonneg M]
  let s : Set J := { i : J | 0 < ev i }
  let v : J → EuclideanSpace ℂ J := fun i =>
    WithLp.toLp 2 ((((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ) • (M *ᵥ (e i).ofLp))
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change @inner ℂ _ _ (v i) (v j) = if (⟨i, hi⟩ : s) = ⟨j, hj⟩ then 1 else 0
    have hin : @inner ℂ _ _ (v i) (v j) =
        (((Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) *
          (star (M *ᵥ (e i).ofLp) ⬝ᵥ (M *ᵥ (e j).ofLp)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp only [v, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hin, hM_dot i j]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hpos : 0 < ev i := hi
      rw [← Complex.ofReal_mul]
      have hr : (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹ * ev i = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
      rw [hr, Complex.ofReal_one]
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      simp [hij, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ J) = Fintype.card J := finrank_euclideanSpace
  obtain ⟨f, hf⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let E : Matrix J J ℂ := fun k i => (e i).ofLp k
  let F : Matrix J J ℂ := fun k i => (f i).ofLp k
  have hE_unit : Eᴴ * E = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simpa [E, dotProduct, Pi.star_apply] using he_dot i j
  have hE_unit' : E * Eᴴ = 1 := mul_eq_one_comm.mp hE_unit
  have hF_unit : Fᴴ * F = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simp only [F]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hnorm : ‖f i‖ = 1 := f.orthonormal.1 i
      have hsq : (∑ k, star ((f i).ofLp k) * (f i).ofLp k) = ((‖f i‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [hsq, hnorm]; simp
    · rw [ite_eq_right hij]
      have horth : @inner ℂ _ _ (f i) (f j) = 0 := f.orthonormal.2 hij
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
      simpa [dotProduct, Pi.star_apply] using horth
  let W : Matrix J J ℂ := F * Eᴴ
  have hW_mem : W ∈ Matrix.unitaryGroup J ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fᴴ F, hF_unit, Matrix.one_mul, hE_unit']
  refine ⟨⟨W, hW_mem⟩, ?_⟩
  have htr_W : (Wᴴ * M).trace = ∑ i : J, (Real.sqrt (ev i) : ℂ) := by
    have htr_eq : (Wᴴ * M).trace = (Fᴴ * M * E).trace := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm E (Fᴴ * M), ← Matrix.mul_assoc]
    rw [htr_eq]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hentry : (Fᴴ * M * E) i i = star (f i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp) := by
      change ∑ l : J, (∑ k : J, star (F k i) * M k l) * E l i =
        ∑ k : J, star ((f i).ofLp k) * ∑ l : J, M k l * (e i).ofLp l
      simp only [F, E, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    rw [hentry]
    by_cases hi : 0 < ev i
    · have hfi : f i = v i := hf i hi
      rw [hfi]
      have hdot_v : star (v i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp) =
          (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ) * (star (M *ᵥ (e i).ofLp) ⬝ᵥ (M *ᵥ (e i).ofLp)) := by
        simp only [v, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdot_v, hM_dot i i, ite_eq_left rfl, ← Complex.ofReal_mul]
      have hr : (Real.sqrt (ev i))⁻¹ * ev i = Real.sqrt (ev i) := by
        have hpos := Real.sqrt_pos.mpr hi
        field_simp [ne_of_gt hpos]
        exact (Real.sq_sqrt (le_of_lt hi)).symm
      rw [hr]
    · have hev0 : ev i = 0 := le_antisymm (not_lt.mp hi) (hev_nn i)
      have hM0 : M *ᵥ (e i).ofLp = 0 := by
        have hsq : ∑ k, ‖(M *ᵥ (e i).ofLp) k‖ ^ 2 = 0 := by
          have h1 := congrArg Complex.re (hM_dot i i)
          rw [ite_eq_left rfl, hev0, Complex.ofReal_re] at h1
          rw [← h1]
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        funext k
        have hk0 : ‖(M *ᵥ (e i).ofLp) k‖ ^ 2 = 0 := by
          have hle := Finset.single_le_sum (f := fun l => ‖(M *ᵥ (e i).ofLp) l‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
          linarith [sq_nonneg ‖(M *ᵥ (e i).ofLp) k‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
      rw [hM0, dotProduct_zero, hev0, Real.sqrt_zero, Complex.ofReal_zero]
  have htr_H : ((Mᴴ * M).trace).re = ∑ i : J, ev i := by
    have h1 := congrArg Complex.re hH.sum_eigenvalues_eq_trace
    simpa [H, ev, Complex.re_sum, Complex.ofReal_re] using h1.symm
  rw [htr_W, htr_H, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.ofReal_re]
  have h1 := hev_nn i
  have h2 := hev_le1 i
  have hsq : ev i ^ 2 ≤ Real.sqrt (ev i) ^ 2 := by
    rw [Real.sq_sqrt h1]
    nlinarith
  nlinarith [Real.sqrt_nonneg (ev i)]

/-- Identity `hsDistSq (choi U) (choi V) = 2 * choiDist U V ^ 2` for any two unitaries. -/
theorem choi_hsDistSq_eq_two_mul_choiDist_sq (U V : Matrix.unitaryGroup (Reg n) ℂ) :
    hsDistSq (choi U.val) (choi V.val) = 2 * choiDist U V ^ 2 := by
  have hU_tr : (choi U.val * choi U.val).trace = 1 := by
    rw [choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot]
    have hU : U.valᴴ * U.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
    rw [hU, Matrix.trace_one, vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, trace_vecMulVec, dotProduct_comm, entries_dot, hU, Matrix.trace_one]
    simp [one_div, inv_pow]
  have hV_tr : (choi V.val * choi V.val).trace = 1 := by
    rw [choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot]
    have hV : V.valᴴ * V.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.property
    rw [hV, Matrix.trace_one, vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, trace_vecMulVec, dotProduct_comm, entries_dot, hV, Matrix.trace_one]
    simp [one_div, inv_pow]
  have hUV_tr : (choi U.val * choi V.val).trace =
      ((‖(1 / 2 : ℂ) ^ n * (U.valᴴ * V.val).trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [choi, choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot,
      vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_vecMulVec]
    have hc : entries U.val ⬝ᵥ star (entries V.val) = star ((U.valᴴ * V.val).trace) := by
      rw [dotProduct_comm, star_dotProduct, entries_dot]
    rw [hc, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [map_mul, map_pow, map_div₀, map_one, map_ofNat, Complex.star_def]
    ring
  have hVU_tr : (choi V.val * choi U.val).trace = (choi U.val * choi V.val).trace :=
    Matrix.trace_mul_comm _ _
  have hhs : hsDistSq (choi U.val) (choi V.val) =
      2 * (1 - ‖(1 / 2 : ℂ) ^ n * (U.valᴴ * V.val).trace‖ ^ 2) := by
    unfold hsDistSq
    rw [Matrix.conjTranspose_sub, (choi_psd U.val).isHermitian.eq, (choi_psd V.val).isHermitian.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, hU_tr, hV_tr, hVU_tr, hUV_tr]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    ring
  have hz_le1 : ‖(1 / 2 : ℂ) ^ n * (U.valᴴ * V.val).trace‖ ^ 2 ≤ 1 := by
    have hnn : 0 ≤ hsDistSq (choi U.val) (choi V.val) := by
      unfold hsDistSq
      have hpos := Matrix.posSemidef_conjTranspose_mul_self (choi U.val - choi V.val)
      have h := congrArg Complex.re hpos.isHermitian.sum_eigenvalues_eq_trace
      rw [← h]
      simpa [Complex.re_sum] using
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hpos.eigenvalues_nonneg i
    linarith
  rw [hhs, choiDist, Real.sq_sqrt (by linarith)]

/-- Polar-unitary existence for `T`-juntas: if `U` has Pauli mass at most `δ` outside
`pauliSupportedOutside Tᶜ`, then there exists a `T`-junta unitary `W_*` with
`hsDistSq (choi U.val) (choi W_*.val) ≤ 4 * δ`. -/
theorem exists_junta_unitary_approx (U : Matrix.unitaryGroup (Reg n) ℂ)
    (T : Finset (Fin n)) {δ : ℝ}
    (htail : ∑ p ∈ Finset.univ \ pauliSupportedOutside Tᶜ, ‖pauliCoefficient U.val p‖ ^ 2 ≤ δ) :
    ∃ Wstar : Matrix.unitaryGroup (Reg n) ℂ,
      IsQuantumJunta Wstar T ∧
      hsDistSq (choi U.val) (choi Wstar.val) ≤ 4 * δ := by
  let M : Matrix (T → Bool) (T → Bool) ℂ := juntaRestrictMat T U.val
  have hM_norm : ‖M‖ ≤ 1 :=
    (juntaRestrictMat_norm_le T U.val).trans (juntaProjectMat_norm_le_one T U)
  obtain ⟨W₀, hW₀⟩ := exists_polar_unitary M hM_norm
  have hWstar_mem : juntaEmbed T W₀.val ∈ Matrix.unitaryGroup (Reg n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, juntaEmbed_conjTranspose,
      ← juntaEmbed_mul]
    have h0 : W₀.valᴴ * W₀.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W₀.property
    rw [h0, juntaEmbed_one]
  let Wstar : Matrix.unitaryGroup (Reg n) ℂ := ⟨juntaEmbed T W₀.val, hWstar_mem⟩
  have hWstar_junta : IsQuantumJunta Wstar T := fun p hp =>
    pauliCoefficient_juntaEmbed_eq_zero T W₀.val hp
  refine ⟨Wstar, hWstar_junta, ?_⟩
  have htr_eq : (Wstar.valᴴ * U.val).trace = (Wstar.valᴴ * juntaProjectMat T U.val).trace := by
    have hsplit : U.val = juntaProjectMat T U.val +
        ∑ p ∈ Finset.univ \ pauliSupportedOutside Tᶜ, pauliCoefficient U.val p • pauliWord p := by
      unfold juntaProjectMat
      conv_lhs => rw [word_expansion U.val]
      rw [← Finset.sum_sdiff (Finset.subset_univ (pauliSupportedOutside Tᶜ)), add_comm]
    conv_lhs => rw [hsplit]
    rw [Matrix.mul_add, Matrix.trace_add]
    have hzero :
        (Wstar.valᴴ *
          ∑ p ∈ Finset.univ \ pauliSupportedOutside Tᶜ, pauliCoefficient U.val p • pauliWord p).trace = 0 := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hp_not : p ∉ pauliSupportedOutside Tᶜ := (Finset.mem_sdiff.mp hp).2
      have h0 : (Wstar.valᴴ * pauliWord p).trace = 0 := by
        have hc := hWstar_junta p hp_not
        unfold pauliCoefficient at hc
        have htr0 : (pauliWord p * Wstar.val).trace = 0 := by
          have hpow : (1 / 2 : ℂ) ^ n ≠ 0 := by positivity
          exact (mul_eq_zero.mp hc).resolve_left hpow
        have hconj := congrArg star htr0
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, word_adjoint, star_zero] at hconj
        exact hconj
      rw [h0, mul_zero]
    rw [hzero, add_zero]
  have htr_embed :
      (Wstar.valᴴ * juntaProjectMat T U.val).trace = (2 : ℂ) ^ Tᶜ.card * (W₀.valᴴ * M).trace := by
    rw [juntaProjectMat_eq_embed]
    change ((juntaEmbed T W₀.val)ᴴ * juntaEmbed T M).trace = _
    rw [juntaEmbed_conjTranspose, ← juntaEmbed_mul, juntaEmbed_trace]
  have htr_Msq :
      (2 : ℂ) ^ Tᶜ.card * (Mᴴ * M).trace =
        ((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace := by
    rw [juntaProjectMat_eq_embed, juntaEmbed_conjTranspose, ← juntaEmbed_mul, juntaEmbed_trace]
  have hpT_val :
      (1 / 2 : ℝ) ^ n * (((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace).re =
        ∑ p ∈ pauliSupportedOutside Tᶜ, ‖pauliCoefficient U.val p‖ ^ 2 := by
    have h1 := norm_hsDistSq_eq_sum_pauli (juntaProjectMat T U.val) 0
    simp only [hsDistSq, sub_zero, pauliCoefficient, Matrix.trace_zero, mul_zero] at h1
    change (1 / 2 : ℝ) ^ n * (((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace).re =
      ∑ p : Fin n → Fin 4, ‖pauliCoefficient (juntaProjectMat T U.val) p‖ ^ 2 at h1
    rw [h1]
    have hcoeff (p : Fin n → Fin 4) :
        ‖pauliCoefficient (juntaProjectMat T U.val) p‖ ^ 2 =
          if p ∈ pauliSupportedOutside Tᶜ then ‖pauliCoefficient U.val p‖ ^ 2 else 0 := by
      unfold juntaProjectMat
      rw [pauliCoefficient_sum_pauliWord]
      split_ifs <;> simp
    simp_rw [hcoeff, Finset.sum_ite_mem, Finset.univ_inter]
  have hpT_ge : 1 - δ ≤ ∑ p ∈ pauliSupportedOutside Tᶜ, ‖pauliCoefficient U.val p‖ ^ 2 := by
    have htot := pauli_mass_one U
    rw [← Finset.sum_sdiff (Finset.subset_univ (pauliSupportedOutside Tᶜ))] at htot
    linarith
  have hre_ge : 1 - δ ≤ ((1 / 2 : ℂ) ^ n * (Wstar.valᴴ * U.val).trace).re := by
    have h1 : ((1 / 2 : ℂ) ^ n * (Wstar.valᴴ * U.val).trace).re =
        (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ Tᶜ.card * ((W₀.valᴴ * M).trace).re := by
      rw [htr_eq, htr_embed,
        show (1 / 2 : ℂ) ^ n * ((2 : ℂ) ^ Tᶜ.card * (W₀.valᴴ * M).trace) =
          (((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ Tᶜ.card : ℝ) : ℂ) * (W₀.valᴴ * M).trace by
          push_cast; ring,
        Complex.re_ofReal_mul]
    have h2 : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ Tᶜ.card * ((Mᴴ * M).trace).re =
        (1 / 2 : ℝ) ^ n * (((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace).re := by
      have hre := congrArg Complex.re htr_Msq
      rw [show (2 : ℂ) ^ Tᶜ.card = (((2 : ℝ) ^ Tᶜ.card : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul] at hre
      rw [← hre, mul_assoc]
    rw [h1]
    have hle : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ Tᶜ.card * ((Mᴴ * M).trace).re ≤
        (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ Tᶜ.card * ((W₀.valᴴ * M).trace).re :=
      mul_le_mul_of_nonneg_left hW₀ (by positivity)
    linarith [hpT_val, hpT_ge]
  have hnorm_ge : 1 - δ ≤ ‖(1 / 2 : ℂ) ^ n * (U.valᴴ * Wstar.val).trace‖ := by
    have hconj : (Wstar.valᴴ * U.val).trace = star ((U.valᴴ * Wstar.val).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hnorm_eq :
        ‖(1 / 2 : ℂ) ^ n * (Wstar.valᴴ * U.val).trace‖ =
        ‖(1 / 2 : ℂ) ^ n * (U.valᴴ * Wstar.val).trace‖ := by
      rw [hconj, norm_mul, norm_mul, norm_star]
    rw [← hnorm_eq]
    exact hre_ge.trans (Complex.re_le_norm _)
  rw [choi_hsDistSq_eq_two_mul_choiDist_sq, choiDist]
  have hz_le1 : ‖(1 / 2 : ℂ) ^ n * (U.valᴴ * Wstar.val).trace‖ ^ 2 ≤ 1 := by
    have h := choiDist_sq_le_norm_hs_phase U Wstar 0
    have hnn : 0 ≤ hsDistSq (choi U.val) (choi Wstar.val) := by
      unfold hsDistSq
      have hpos := Matrix.posSemidef_conjTranspose_mul_self (choi U.val - choi Wstar.val)
      have h' := congrArg Complex.re hpos.isHermitian.sum_eigenvalues_eq_trace
      rw [← h']
      simpa [Complex.re_sum] using
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hpos.eigenvalues_nonneg i
    have h2 := choi_hsDistSq_eq_two_mul_choiDist_sq U Wstar
    -- Direct norm bound via `abs_trace_mul_state_le_opNorm` or Cauchy–Schwarz on Pauli coeffs:
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n → Fin 4)))
      (fun p => ‖pauliCoefficient U.val p‖) (fun p => ‖pauliCoefficient Wstar.val p‖)
    rw [pauli_mass_one U, pauli_mass_one Wstar, mul_one] at hcs
    have hdot : (1 / 2 : ℂ) ^ n * (U.valᴴ * Wstar.val).trace =
        ∑ p : Fin n → Fin 4, star (pauliCoefficient U.val p) * pauliCoefficient Wstar.val p := by
      calc
        (1 / 2 : ℂ) ^ n * (U.valᴴ * Wstar.val).trace
            = (1 / 2 : ℂ) ^ n *
              ((∑ p, pauliCoefficient U.val p • pauliWord p)ᴴ *
                (∑ q, pauliCoefficient Wstar.val q • pauliWord q)).trace := by
              rw [← word_expansion U.val, ← word_expansion Wstar.val]
        _ = (1 / 2 : ℂ) ^ n * ∑ p, star (pauliCoefficient U.val p) *
              (pauliCoefficient Wstar.val p * (2 : ℂ) ^ n) := by
            simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, word_adjoint,
              Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single p]
            · rw [pauli_word_trace_mul, ite_eq_left rfl]; ring
            · intro q _ hqp
              rw [pauli_word_trace_mul, ite_eq_right hqp, mul_zero]
            · intro h'; exact (h' (Finset.mem_univ p)).elim
        _ = ∑ p, star (pauliCoefficient U.val p) * pauliCoefficient Wstar.val p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hcancel : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
              rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
            linear_combination (star (pauliCoefficient U.val p) * pauliCoefficient Wstar.val p) * hcancel
    rw [hdot]
    have htri : ‖∑ p, star (pauliCoefficient U.val p) * pauliCoefficient Wstar.val p‖ ≤
        ∑ p, ‖pauliCoefficient U.val p‖ * ‖pauliCoefficient Wstar.val p‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq1.trans hcs
  rw [Real.sq_sqrt (by linarith)]
  by_cases hδ : 1 ≤ δ
  · nlinarith [sq_nonneg ‖(1 / 2 : ℂ) ^ n * (U.valᴴ * Wstar.val).trace‖]
  · push Not at hδ
    have hsq : (1 - δ) ^ 2 ≤ ‖(1 / 2 : ℂ) ^ n * (U.valᴴ * Wstar.val).trace‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hnorm_ge 2
    nlinarith [sq_nonneg δ]

/-- Existence of a `T`-junta unitary minimizing Hilbert–Schmidt distance to any target
`2n`-qubit matrix `Λ` (by compactness of the `T`-junta unitary subgroup). -/
theorem exists_closest_junta_unitary (T : Finset (Fin n))
    (Λ : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) :
    ∃ Wout : Matrix.unitaryGroup (Reg n) ℂ,
      IsQuantumJunta Wout T ∧
      ∀ W : Matrix.unitaryGroup (Reg n) ℂ, IsQuantumJunta W T →
        hsDistSq (choi Wout.val) Λ ≤ hsDistSq (choi W.val) Λ := by
  let S : Set (Matrix (Reg n) (Reg n) ℂ) :=
    { M | Mᴴ * M = 1 ∧ ∀ p : Fin n → Fin 4, p ∉ pauliSupportedOutside Tᶜ → pauliCoefficient M p = 0 }
  have hcontH : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => Mᴴ) := by
    let f : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] Matrix (Reg n) (Reg n) ℂ :=
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r A => by ext i j; simp [Matrix.conjTranspose_apply] }
    exact f.continuous_of_finiteDimensional
  have hClosed : IsClosed S := by
    have hU : IsClosed { M : Matrix (Reg n) (Reg n) ℂ | Mᴴ * M = 1 } :=
      isClosed_eq (hcontH.mul continuous_id) continuous_const
    have hJ : IsClosed { M : Matrix (Reg n) (Reg n) ℂ |
        ∀ p, p ∉ pauliSupportedOutside Tᶜ → pauliCoefficient M p = 0 } := by
      have hEq : { M : Matrix (Reg n) (Reg n) ℂ |
          ∀ p, p ∉ pauliSupportedOutside Tᶜ → pauliCoefficient M p = 0 } =
          ⋂ p : Fin n → Fin 4, ⋂ _ : p ∉ pauliSupportedOutside Tᶜ,
            { M | pauliCoefficient M p = 0 } := by
        ext M; simp
      rw [hEq]
      refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
      let g : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] ℂ :=
        { toFun := fun M => pauliCoefficient M p
          map_add' := fun A B => by simp [pauliCoefficient, Matrix.trace_add, mul_add]
          map_smul' := fun r A => by
            simp only [pauliCoefficient, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
              RingHom.id_apply]
            ring }
      exact isClosed_eq g.continuous_of_finiteDimensional continuous_const
    exact hU.inter hJ
  have hSub : S ⊆ Metric.closedBall (0 : Matrix (Reg n) (Reg n) ℂ) 1 := by
    intro M ⟨hU, _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine l2_opNorm_le_of_mulVec_sq M 1 (by norm_num) fun v => ?_
    have hdot : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    have hre := congrArg Complex.re hdot
    have hnorm (w : Reg n → ℂ) : (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hnorm, hnorm] at hre
    rw [one_pow, one_mul, hre]
  have hCompact : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hClosed hSub
  have hNonempty : S.Nonempty := by
    refine ⟨1, by simp, fun p hp => ?_⟩
    have hne : p ≠ identityPauliLabel n := by
      intro hEq
      apply hp
      rw [hEq]
      exact mem_pauliSupportedOutside.mpr fun _ _ => rfl
    unfold pauliCoefficient
    rw [Matrix.mul_one]
    have hp0 : (pauliWord p).trace = 0 := by
      simpa [pauliWord_identity, hne] using pauli_word_trace_mul p (identityPauliLabel n)
    rw [hp0, mul_zero]
  have hCont : ContinuousOn (fun M : Matrix (Reg n) (Reg n) ℂ => hsDistSq (choi M) Λ) S := by
    have hcontChoi : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => choi M) := by
      refine continuous_matrix fun ij kl => ?_
      have hentry (a b : Reg n) : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => M a b) := by
        let g : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] ℂ :=
          { toFun := fun M => M a b
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact g.continuous_of_finiteDimensional
      change Continuous (fun M : Matrix (Reg n) (Reg n) ℂ =>
        (1 / 2 : ℂ) ^ n * (M ij.2 ij.1 * star (M kl.2 kl.1)))
      exact continuous_const.mul ((hentry ij.2 ij.1).mul (continuous_star.comp (hentry kl.2 kl.1)))
    have hcontH2 : Continuous (fun X : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ => Xᴴ) := by
      let f : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ →ₗ[ℝ]
          Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
        { toFun := Matrix.conjTranspose
          map_add' := Matrix.conjTranspose_add
          map_smul' := fun r A => by ext i j; simp [Matrix.conjTranspose_apply] }
      exact f.continuous_of_finiteDimensional
    have hcontTr2 : Continuous (fun X : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ => X.trace) := by
      let g : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ →ₗ[ℝ] ℂ :=
        { toFun := Matrix.trace
          map_add' := Matrix.trace_add
          map_smul' := fun r A => by simp [Matrix.trace_smul, Complex.real_smul] }
      exact g.continuous_of_finiteDimensional
    have hsub : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => choi M - Λ) :=
      hcontChoi.sub continuous_const
    exact (Complex.continuous_re.comp (hcontTr2.comp ((hcontH2.comp hsub).mul hsub))).continuousOn
  obtain ⟨M0, ⟨hM0U, hM0J⟩, hMin⟩ := hCompact.exists_isMinOn hNonempty hCont
  let Wout : Matrix.unitaryGroup (Reg n) ℂ :=
    ⟨M0, Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using hM0U)⟩
  refine ⟨Wout, hM0J, fun W hWJ => ?_⟩
  have hWmem : W.val ∈ S := ⟨by simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp W.property, hWJ⟩
  exact hMin hWmem

/-- Helper: triangle inequality for Frobenius norm `√(hsDistSq A C) ≤ √(hsDistSq A B) + √(hsDistSq B C)`. -/
theorem sqrt_hsDistSq_triangle {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : Matrix I I ℂ) :
    Real.sqrt (hsDistSq A C) ≤ Real.sqrt (hsDistSq A B) + Real.sqrt (hsDistSq B C) := by
  have hhs_eq (X Y : Matrix I I ℂ) : hsDistSq X Y = ∑ i : I, ∑ j : I, ‖(X - Y) i j‖ ^ 2 := by
    unfold hsDistSq
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  let f : Matrix I I ℂ → EuclideanSpace ℂ (I × I) := fun X => WithLp.toLp 2 fun ij => X ij.1 ij.2
  have hnorm (X Y : Matrix I I ℂ) : ‖f X - f Y‖ = Real.sqrt (hsDistSq X Y) := by
    rw [EuclideanSpace.norm_eq, hhs_eq, Fintype.sum_prod_type]
    rfl
  rw [← hnorm A C, ← hnorm A B, ← hnorm B C]
  calc
    ‖f A - f C‖ = ‖(f A - f B) + (f B - f C)‖ := by abel_nf
    _ ≤ ‖f A - f B‖ + ‖f B - f C‖ := norm_add_le _ _

/-- Bell-basis tomography estimator matrix reconstructed from `4^{2|T|}` QSQ queries
(`diag p` for `p ∈ S_T`, `rePQ p q` and `imPQ p q` for `p ≠ q` in `S_T`). -/
noncomputable def juntaTomographyMatrix (T : Finset (Fin n))
    (diag : (Fin n → Fin 4) → ℝ)
    (rePQ imPQ : (Fin n → Fin 4) → (Fin n → Fin 4) → ℝ) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  let ST := pauliSupportedOutside Tᶜ
  ∑ p ∈ ST, ∑ q ∈ ST,
    (if p = q then (diag p : ℂ)
     else ((rePQ p q + rePQ q p) / 4 : ℝ) + Complex.I * (((imPQ p q - imPQ q p) / 4 : ℝ) : ℂ)) •
      (((1 / 2 : ℂ) ^ n) • vecMulVec (entries (pauliWord p)) (star (entries (pauliWord q))))

/-- Exact Frobenius distance bound in the Bell basis on `pauliSupportedOutside Tᶜ`. -/
theorem juntaTomographyMatrix_hsDistSq_le (U : Matrix.unitaryGroup (Reg n) ℂ)
    (T : Finset (Fin n)) {τ : ℝ} (hτ : 0 ≤ τ)
    (diag : (Fin n → Fin 4) → ℝ)
    (rePQ imPQ : (Fin n → Fin 4) → (Fin n → Fin 4) → ℝ)
    (hdiag : ∀ p ∈ pauliSupportedOutside Tᶜ,
      accepts (choiState U) (pauliTest {p}) τ (diag p))
    (hre : ∀ p ∈ pauliSupportedOutside Tᶜ, ∀ q ∈ pauliSupportedOutside Tᶜ, p ≠ q →
      accepts (choiState U) (signDiffObs p q) τ (rePQ p q))
    (him : ∀ p ∈ pauliSupportedOutside Tᶜ, ∀ q ∈ pauliSupportedOutside Tᶜ, p ≠ q →
      accepts (choiState U) (signDiffImagObs p q) τ (imPQ p q)) :
    hsDistSq (choi (juntaProjectMat T U.val)) (juntaTomographyMatrix T diag rePQ imPQ) ≤
      (4 : ℝ) ^ (2 * T.card) * τ ^ 2 := by
  let ST := pauliSupportedOutside Tᶜ
  let E : (Fin n → Fin 4) → (Fin n → Fin 4) → Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
    fun p q => ((1 / 2 : ℂ) ^ n) • vecMulVec (entries (pauliWord p)) (star (entries (pauliWord q)))
  have hE_ortho (p q r s : Fin n → Fin 4) :
      ((E p q)ᴴ * E r s).trace = if p = r ∧ q = s then 1 else 0 := by
    have hdot (a b : Fin n → Fin 4) :
        star (entries (pauliWord a)) ⬝ᵥ entries (pauliWord b) =
          if a = b then (2 : ℂ) ^ n else 0 := by
      rw [entries_dot, word_adjoint, pauli_word_trace_mul]
    have hE_adj : (E p q)ᴴ = E q p := by
      ext i j
      simp [E, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
    rw [hE_adj]
    unfold E
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hdot p r, vecMulVec_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_vecMulVec, dotProduct_comm,
      hdot s q, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases hpr : p = r
    · by_cases hqs : q = s
      · subst hpr; subst hqs
        simp only [ite_true, and_self]
        have hc : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
          rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
        linear_combination ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n + 1) * hc
      · have hsq : s ≠ q := Ne.symm hqs
        simp [hpr, hqs, hsq]
    · simp [hpr]
  have hchoi_expand :
      choi (juntaProjectMat T U.val) =
        ∑ p ∈ ST, ∑ q ∈ ST,
          (pauliCoefficient U.val p * star (pauliCoefficient U.val q)) • E p q := by
    ext ij kl
    simp only [choi, juntaProjectMat, entries, Matrix.smul_apply, Matrix.sum_apply,
      vecMulVec_apply, Pi.star_apply, smul_eq_mul, E, star_sum, star_mul']
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  let chat (p q : Fin n → Fin 4) : ℂ :=
    if p = q then (diag p : ℂ)
    else ((rePQ p q + rePQ q p) / 4 : ℝ) + Complex.I * (((imPQ p q - imPQ q p) / 4 : ℝ) : ℂ)
  let D : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
    choi (juntaProjectMat T U.val) - juntaTomographyMatrix T diag rePQ imPQ
  have hD_expand :
      D = ∑ p ∈ ST, ∑ q ∈ ST,
        (pauliCoefficient U.val p * star (pauliCoefficient U.val q) - chat p q) • E p q := by
    unfold D juntaTomographyMatrix
    rw [hchoi_expand, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    change (pauliCoefficient U.val p * star (pauliCoefficient U.val q)) • E p q - chat p q • E p q = _
    rw [← sub_smul]
  have htr_D :
      (Dᴴ * D).trace =
        ∑ p ∈ ST, ∑ q ∈ ST,
          ((‖pauliCoefficient U.val p * star (pauliCoefficient U.val q) - chat p q‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hD_expand]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · rw [hE_ortho p q p q, ite_eq_left ⟨rfl, rfl⟩, mul_one, mul_comm, Complex.star_def,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      · intro s _ hsq
        rw [hE_ortho p s p q, ite_eq_right (fun h => hsq h.2), mul_zero]
      · intro h; exact (h hq).elim
    · intro r _ hrp
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hE_ortho r s p q, ite_eq_right (fun h => hrp h.1), mul_zero]
    · intro h; exact (h hp).elim
  have hhs_eq :
      hsDistSq (choi (juntaProjectMat T U.val)) (juntaTomographyMatrix T diag rePQ imPQ) =
        ∑ p ∈ ST, ∑ q ∈ ST,
          ‖pauliCoefficient U.val p * star (pauliCoefficient U.val q) - chat p q‖ ^ 2 := by
    unfold hsDistSq
    change ((Dᴴ * D).trace).re = _
    rw [htr_D, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => Complex.ofReal_re _
  rw [hhs_eq]
  have hterm_le (p : Fin n → Fin 4) (hp : p ∈ ST) (q : Fin n → Fin 4) (hq : q ∈ ST) :
      ‖pauliCoefficient U.val p * star (pauliCoefficient U.val q) - chat p q‖ ^ 2 ≤ τ ^ 2 := by
    by_cases hpq : p = q
    · subst hpq
      have h1 := (one_query_iff U {p} τ (diag p) hτ).mp (hdiag p hp)
      rw [Finset.sum_singleton] at h1
      have hprod : pauliCoefficient U.val p * star (pauliCoefficient U.val p) =
          ((‖pauliCoefficient U.val p‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      simp only [chat, ite_true, hprod, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · let z : ℂ := pauliCoefficient U.val p * star (pauliCoefficient U.val q)
      have hz_re : (star (pauliCoefficient U.val p) * pauliCoefficient U.val q).re = z.re := by
        have h : star (pauliCoefficient U.val p) * pauliCoefficient U.val q = star z := by
          simp [z, star_mul', mul_comm]
        rw [h, Complex.star_def, Complex.conj_re]
      have hz_im : (star (pauliCoefficient U.val p) * pauliCoefficient U.val q).im = -z.im := by
        have h : star (pauliCoefficient U.val p) * pauliCoefficient U.val q = star z := by
          simp [z, star_mul', mul_comm]
        rw [h, Complex.star_def, Complex.conj_im]
      have hz_re_swap : (star (pauliCoefficient U.val q) * pauliCoefficient U.val p).re = z.re := by
        simp [z, mul_comm]
      have hz_im_swap : (star (pauliCoefficient U.val q) * pauliCoefficient U.val p).im = z.im := by
        simp [z, mul_comm]
      have hre1 : |rePQ p q - 2 * z.re| ≤ τ := by
        have h := (hre p hp q hq hpq).2.2.2
        change |rePQ p q - (signDiffObs p q * choi U.val).trace.re| ≤ τ at h
        rwa [signDiffObs_complex_eval hpq U.val, hz_re] at h
      have hre2 : |rePQ q p - 2 * z.re| ≤ τ := by
        have h := (hre q hq p hp (Ne.symm hpq)).2.2.2
        change |rePQ q p - (signDiffObs q p * choi U.val).trace.re| ≤ τ at h
        rwa [signDiffObs_complex_eval (Ne.symm hpq) U.val, hz_re_swap] at h
      have him1 : |imPQ p q - 2 * z.im| ≤ τ := by
        have h := (him p hp q hq hpq).2.2.2
        change |imPQ p q - (signDiffImagObs p q * choi U.val).trace.re| ≤ τ at h
        rw [(signDiffImagObs_spec hpq).2.2 U.val, hz_im] at h
        simpa [mul_neg, neg_neg] using h
      have him2 : |imPQ q p + 2 * z.im| ≤ τ := by
        have h := (him q hq p hp (Ne.symm hpq)).2.2.2
        change |imPQ q p - (signDiffImagObs q p * choi U.val).trace.re| ≤ τ at h
        rw [(signDiffImagObs_spec (Ne.symm hpq)).2.2 U.val, hz_im_swap] at h
        simpa [sub_neg_eq_add] using h
      have hre_err : |z.re - (rePQ p q + rePQ q p) / 4| ≤ τ / 2 := by
        have h1 := abs_le.mp hre1
        have h2 := abs_le.mp hre2
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have him_err : |z.im - (imPQ p q - imPQ q p) / 4| ≤ τ / 2 := by
        have h1 := abs_le.mp him1
        have h2 := abs_le.mp him2
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hnorm_sq : ‖z - chat p q‖ ^ 2 =
          (z.re - (rePQ p q + rePQ q p) / 4) ^ 2 + (z.im - (imPQ p q - imPQ q p) / 4) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [chat, ite_eq_right hpq, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im]
        ring
      change ‖z - chat p q‖ ^ 2 ≤ τ ^ 2
      rw [hnorm_sq]
      have hs1 : (z.re - (rePQ p q + rePQ q p) / 4) ^ 2 ≤ (τ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_err 2
      have hs2 : (z.im - (imPQ p q - imPQ q p) / 4) ^ 2 ≤ (τ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_err 2
      nlinarith [sq_nonneg τ]
  calc
    ∑ p ∈ ST, ∑ q ∈ ST,
        ‖pauliCoefficient U.val p * star (pauliCoefficient U.val q) - chat p q‖ ^ 2
        ≤ ∑ _p ∈ ST, ∑ _q ∈ ST, τ ^ 2 :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm_le p hp q hq
    _ = ((ST.card : ℝ) * (ST.card : ℝ)) * τ ^ 2 := by simp [mul_assoc]
    _ = (4 : ℝ) ^ (2 * T.card) * τ ^ 2 := by
      have hcard : ST.card = 4 ^ T.card := by
        unfold ST
        rw [card_pauliSupportedOutside Tᶜ, compl_compl]
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul]

/-- Exact Hilbert–Schmidt distance between `choi U.val` and its `T`-junta projection
`choi (juntaProjectMat T U.val)`: equals `1 - p_T² ≤ 2 (1 - p_T)`. -/
theorem choi_juntaProjectMat_hsDistSq_le (U : Matrix.unitaryGroup (Reg n) ℂ)
    (T : Finset (Fin n)) {δ : ℝ}
    (htail : ∑ p ∈ Finset.univ \ pauliSupportedOutside Tᶜ, ‖pauliCoefficient U.val p‖ ^ 2 ≤ δ) :
    hsDistSq (choi U.val) (choi (juntaProjectMat T U.val)) ≤ 2 * δ := by
  let ST := pauliSupportedOutside Tᶜ
  let pT : ℝ := ∑ p ∈ ST, ‖pauliCoefficient U.val p‖ ^ 2
  have hpT_nn : 0 ≤ pT := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpT_le1 : pT ≤ 1 := by
    rw [← pauli_mass_one U]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hpT_ge : 1 - δ ≤ pT := by
    have htot := pauli_mass_one U
    rw [← Finset.sum_sdiff (Finset.subset_univ ST)] at htot
    linarith
  have htr_dot : (1 / 2 : ℂ) ^ n * (U.valᴴ * juntaProjectMat T U.val).trace = (pT : ℂ) := by
    calc
      (1 / 2 : ℂ) ^ n * (U.valᴴ * juntaProjectMat T U.val).trace
          = (1 / 2 : ℂ) ^ n *
            ((∑ p, pauliCoefficient U.val p • pauliWord p)ᴴ *
              (∑ q ∈ ST, pauliCoefficient U.val q • pauliWord q)).trace := by
            unfold juntaProjectMat
            rw [← word_expansion U.val]
      _ = (1 / 2 : ℂ) ^ n * ∑ q ∈ ST, star (pauliCoefficient U.val q) *
            (pauliCoefficient U.val q * (2 : ℂ) ^ n) := by
          simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, word_adjoint,
            Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single q]
          · rw [pauli_word_trace_mul, ite_eq_left rfl]; ring
          · intro p _ hpq
            rw [pauli_word_trace_mul, ite_eq_right hpq, mul_zero]
          · intro h; exact (h (Finset.mem_univ q)).elim
      _ = ∑ q ∈ ST, ((‖pauliCoefficient U.val q‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hc : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
            rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
          have hnorm : star (pauliCoefficient U.val q) * pauliCoefficient U.val q =
              ((‖pauliCoefficient U.val q‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          linear_combination ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) * hnorm +
            ((‖pauliCoefficient U.val q‖ ^ 2 : ℝ) : ℂ) * hc
      _ = (pT : ℂ) := by simp [pT]
  have htr_Tsq : (1 / 2 : ℂ) ^ n * ((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace =
      (pT : ℂ) := by
    calc
      (1 / 2 : ℂ) ^ n * ((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace
          = (1 / 2 : ℂ) ^ n * ∑ q ∈ ST, star (pauliCoefficient U.val q) *
            (pauliCoefficient U.val q * (2 : ℂ) ^ n) := by
          unfold juntaProjectMat
          simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, word_adjoint,
            Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.sum_eq_single q]
          · rw [pauli_word_trace_mul, ite_eq_left rfl]; ring
          · intro r _ hrq
            rw [pauli_word_trace_mul, ite_eq_right hrq, mul_zero]
          · intro h; exact (h hq).elim
      _ = ∑ q ∈ ST, ((‖pauliCoefficient U.val q‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hc : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
            rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
          have hnorm : star (pauliCoefficient U.val q) * pauliCoefficient U.val q =
              ((‖pauliCoefficient U.val q‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          linear_combination ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) * hnorm +
            ((‖pauliCoefficient U.val q‖ ^ 2 : ℝ) : ℂ) * hc
      _ = (pT : ℂ) := by simp [pT]
  have hUU : (choi U.val * choi U.val).trace = 1 := by
    rw [choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot]
    have hU : U.valᴴ * U.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
    rw [hU, Matrix.trace_one, vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, trace_vecMulVec, dotProduct_comm, entries_dot, hU, Matrix.trace_one]
    simp [one_div, inv_pow]
  have hUT : (choi U.val * choi (juntaProjectMat T U.val)).trace = ((pT ^ 2 : ℝ) : ℂ) := by
    rw [choi, choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot,
      vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_vecMulVec]
    have hc : entries U.val ⬝ᵥ star (entries (juntaProjectMat T U.val)) =
        star ((U.valᴴ * juntaProjectMat T U.val).trace) := by
      rw [dotProduct_comm, star_dotProduct, entries_dot]
    rw [hc, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hstar : (1 / 2 : ℂ) ^ n * star ((U.valᴴ * juntaProjectMat T U.val).trace) = (pT : ℂ) := by
      have h := congrArg star htr_dot
      simp only [star_mul', star_pow, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal,
        map_ofNat] at h
      simpa [mul_comm, Complex.star_def] using h
    have hmul :
        (1 / 2 : ℂ) ^ n * ((1 / 2 : ℂ) ^ n *
          ((U.valᴴ * juntaProjectMat T U.val).trace *
            star ((U.valᴴ * juntaProjectMat T U.val).trace))) =
        ((1 / 2 : ℂ) ^ n * (U.valᴴ * juntaProjectMat T U.val).trace) *
        ((1 / 2 : ℂ) ^ n * star ((U.valᴴ * juntaProjectMat T U.val).trace)) := by ring
    rw [hmul, htr_dot, hstar]
    push_cast
    ring
  have hTT : (choi (juntaProjectMat T U.val) * choi (juntaProjectMat T U.val)).trace =
      ((pT ^ 2 : ℝ) : ℂ) := by
    rw [choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot,
      vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_vecMulVec,
      dotProduct_comm, entries_dot, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hmul :
        (1 / 2 : ℂ) ^ n * ((1 / 2 : ℂ) ^ n *
          (((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace *
            ((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace)) =
        ((1 / 2 : ℂ) ^ n * ((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace) *
        ((1 / 2 : ℂ) ^ n * ((juntaProjectMat T U.val)ᴴ * juntaProjectMat T U.val).trace) := by ring
    rw [hmul, htr_Tsq]
    push_cast
    ring
  have hhs : hsDistSq (choi U.val) (choi (juntaProjectMat T U.val)) = 1 - pT ^ 2 := by
    unfold hsDistSq
    rw [Matrix.conjTranspose_sub, (choi_psd U.val).isHermitian.eq,
      (choi_psd (juntaProjectMat T U.val)).isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hUU,
      Matrix.trace_mul_comm (choi (juntaProjectMat T U.val)) (choi U.val), hUT, hTT]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    ring
  rw [hhs]
  nlinarith

/-- Theorem 5.1 (Eq. (176), Algorithm 2): learning a quantum `k`-junta `U` on `Q`
(`|Q| ≤ k`) via `n` influence QSQ queries at tolerance `ε² / (160 k)` followed by
`4^{2|T|} ≤ 4^{2k}` Bell-basis tomography QSQ queries at tolerance `ε / (8 · 4^{|T|})`
outputs a `T`-junta unitary `W` (`T ⊆ Q`, `|T| ≤ k`) satisfying `choiDist U W ≤ ε`. -/
theorem theorem51_learn_quantum_junta (U : Matrix.unitaryGroup (Reg n) ℂ)
    (Q : Finset (Fin n)) {k : ℕ} (hk : 1 ≤ k) (hQcard : Q.card ≤ k)
    (hJ : IsQuantumJunta U Q) {ε : ℝ} (hε : 0 < ε)
    (r : Fin n → ℝ)
    (hinf : ∀ j : Fin n,
      accepts (choiState U) (pauliTest (Finset.univ.filter fun p => p j = 0))
        (ε ^ 2 / (160 * k)) (r j))
    (diag : (Fin n → Fin 4) → ℝ)
    (rePQ imPQ : (Fin n → Fin 4) → (Fin n → Fin 4) → ℝ)
    (hdiag : ∀ p ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j)ᶜ,
      accepts (choiState U) (pauliTest {p})
        (ε / (8 * (4 : ℝ) ^ (Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j).card))
        (diag p))
    (hre : ∀ p ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j)ᶜ,
      ∀ q ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j)ᶜ, p ≠ q →
      accepts (choiState U) (signDiffObs p q)
        (ε / (8 * (4 : ℝ) ^ (Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j).card))
        (rePQ p q))
    (him : ∀ p ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j)ᶜ,
      ∀ q ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j)ᶜ, p ≠ q →
      accepts (choiState U) (signDiffImagObs p q)
        (ε / (8 * (4 : ℝ) ^ (Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j).card))
        (imPQ p q)) :
    let T := Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j
    T ⊆ Q ∧ T.card ≤ k ∧
    n + 4 ^ (2 * T.card) ≤ n + 4 ^ (2 * k) ∧
    ∃ W : Matrix.unitaryGroup (Reg n) ℂ, IsQuantumJunta W T ∧ choiDist U W ≤ ε := by
  dsimp only
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n => ε ^ 2 / (128 * k) ≤ 1 - r j
  obtain ⟨hTsubQ, hTcard, htail⟩ := junta_influence_step U Q hk hQcard hJ hε r hinf
  have hqcount : n + 4 ^ (2 * T.card) ≤ n + 4 ^ (2 * k) :=
    Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2 hTcard)) n
  refine ⟨hTsubQ, hTcard, hqcount, ?_⟩
  let τ : ℝ := ε / (8 * (4 : ℝ) ^ T.card)
  have hτ_nn : 0 ≤ τ := by positivity
  let Λ : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ := juntaTomographyMatrix T diag rePQ imPQ
  obtain ⟨Wstar, hWstarJ, hWstarDist⟩ := exists_junta_unitary_approx U T htail
  obtain ⟨Wout, hWoutJ, hWoutMin⟩ := exists_closest_junta_unitary T Λ
  refine ⟨Wout, hWoutJ, ?_⟩
  have h1_sq : hsDistSq (choi U.val) (choi (juntaProjectMat T U.val)) ≤ ε ^ 2 / 32 := by
    have h := choi_juntaProjectMat_hsDistSq_le U T htail
    linarith
  have h2_sq : hsDistSq (choi (juntaProjectMat T U.val)) Λ ≤ ε ^ 2 / 64 := by
    have h := juntaTomographyMatrix_hsDistSq_le U T hτ_nn diag rePQ imPQ hdiag hre him
    have heq : (4 : ℝ) ^ (2 * T.card) * τ ^ 2 = ε ^ 2 / 64 := by
      unfold τ
      have hpow : ((4 : ℝ) ^ T.card) ^ 2 = (4 : ℝ) ^ (2 * T.card) := by
        rw [← pow_mul, mul_comm]
      rw [div_pow, mul_pow, hpow]
      have hne : (4 : ℝ) ^ (2 * T.card) ≠ 0 := by positivity
      field_simp [hne]
      norm_num
    linarith
  have h1_rt : Real.sqrt (hsDistSq (choi U.val) (choi (juntaProjectMat T U.val))) ≤ ε / 5 := by
    have hle : ε ^ 2 / 32 ≤ (ε / 5) ^ 2 := by nlinarith [sq_nonneg ε]
    exact (Real.sqrt_le_sqrt (h1_sq.trans hle)).trans_eq (Real.sqrt_sq (by positivity))
  have h2_rt : Real.sqrt (hsDistSq (choi (juntaProjectMat T U.val)) Λ) ≤ ε / 8 := by
    have hle : ε ^ 2 / 64 = (ε / 8) ^ 2 := by ring
    rw [hle] at h2_sq
    exact (Real.sqrt_le_sqrt h2_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hUΛ : Real.sqrt (hsDistSq (choi U.val) Λ) ≤ ε / 5 + ε / 8 :=
    (sqrt_hsDistSq_triangle (choi U.val) (choi (juntaProjectMat T U.val)) Λ).trans (by linarith)
  have hUWstar : Real.sqrt (hsDistSq (choi U.val) (choi Wstar.val)) ≤ ε / 4 := by
    have hle : 4 * (ε ^ 2 / 64) = (ε / 4) ^ 2 := by ring
    rw [hle] at hWstarDist
    exact (Real.sqrt_le_sqrt hWstarDist).trans_eq (Real.sqrt_sq (by positivity))
  have hsymm (A B : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) : hsDistSq A B = hsDistSq B A := by
    unfold hsDistSq
    have : (A - B)ᴴ * (A - B) = (B - A)ᴴ * (B - A) := by
      rw [show A - B = -(B - A) by abel, Matrix.conjTranspose_neg, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg]
    rw [this]
  have hWoutΛ : Real.sqrt (hsDistSq (choi Wout.val) Λ) ≤
      Real.sqrt (hsDistSq (choi Wstar.val) Λ) :=
    Real.sqrt_le_sqrt (hWoutMin Wstar hWstarJ)
  have hWstarΛ : Real.sqrt (hsDistSq (choi Wstar.val) Λ) ≤
      Real.sqrt (hsDistSq (choi U.val) (choi Wstar.val)) + Real.sqrt (hsDistSq (choi U.val) Λ) := by
    rw [hsymm (choi U.val) (choi Wstar.val)]
    exact sqrt_hsDistSq_triangle (choi Wstar.val) (choi U.val) Λ
  have hUWout : Real.sqrt (hsDistSq (choi U.val) (choi Wout.val)) ≤ ε := by
    have htri := sqrt_hsDistSq_triangle (choi U.val) Λ (choi Wout.val)
    rw [hsymm Λ (choi Wout.val)] at htri
    linarith
  have hsq_eq := choi_hsDistSq_eq_two_mul_choiDist_sq U Wout
  have hchoi_nn : 0 ≤ choiDist U Wout := Real.sqrt_nonneg _
  have hhs_le : hsDistSq (choi U.val) (choi Wout.val) ≤ ε ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hUWout 2
    have hnn : 0 ≤ hsDistSq (choi U.val) (choi Wout.val) := by
      rw [hsq_eq]; positivity
    rwa [Real.sq_sqrt hnn] at h
  nlinarith

/-! ### Part 2: Section 6 — Learning constant-depth circuits via QSQs (Theorem 6.2) -/

/-- Canonical equivalence splitting a `2n`-qubit register into `(input, output)` `n`-qubit pairs. -/
def splitRegEquiv (n : ℕ) : Reg (2 * n) ≃ Reg n × Reg n where
  toFun x := (fun i => x ⟨i.1, by omega⟩, fun i => x ⟨n + i.1, by omega⟩)
  invFun p k := if h : k.1 < n then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - n, by omega⟩
  left_inv x := by
    funext k
    by_cases h : k.1 < n
    · simp [h]
    · simp only [h, dite_false]
      congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · simp [i.isLt]
    · have hge : ¬ (n + i.1 < n) := by omega
      simp [hge]

/-- The Choi state of an `n`-qubit unitary viewed directly as a `2n`-qubit density matrix. -/
noncomputable def choiStateReg (U : Matrix.unitaryGroup (Reg n) ℂ) : MState (Reg (2 * n)) :=
  stateOfMatrix ((choi U.val).submatrix (splitRegEquiv n) (splitRegEquiv n))
    ((choi_psd U.val).submatrix (splitRegEquiv n))
    (by
      have htr : ((choi U.val).submatrix (splitRegEquiv n) (splitRegEquiv n)).trace =
          (choi U.val).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp (splitRegEquiv n) fun ij => choi U.val ij ij
      rw [htr, choi_trace])

/-- Trace distance between `choiStateReg U` and `choiStateReg V` equals `choiDist U V`. -/
theorem choiDist_eq_traceDist_choiStateReg (U V : Matrix.unitaryGroup (Reg n) ℂ) :
    choiDist U V = traceDist (choiStateReg U).M.mat (choiStateReg V).M.mat := by
  let e := splitRegEquiv n
  let P : Matrix (Reg (2 * n)) (Reg n × Reg n) ℂ := fun x ij => if e x = ij then 1 else 0
  have hP_iso : Pᴴ * P = 1 := by
    ext ij kl
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simp only [P]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply]
    by_cases h : ij = kl
    · subst h; simp
    · simp [h, Ne.symm h]
  have hP_unit : P * Pᴴ = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simp only [P]
    by_cases h : x = y
    · subst h; simp
    · have he : e x ≠ e y := fun hEq => h (e.injective hEq)
      simp [h, he]
  have hsub_eq (A : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) :
      A.submatrix e e = P * A * Pᴴ := by
    ext x y
    change A (e x) (e y) = (P * A * Pᴴ) x y
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [P]
    rw [Finset.sum_eq_single (e y)]
    · simp only [ite_true, star_one, mul_one]
      rw [Finset.sum_eq_single (e x)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htd_eq :
      traceDist (choiStateReg U).M.mat (choiStateReg V).M.mat =
        traceDist (choi U.val) (choi V.val) := by
    unfold traceDist
    congr 1
    change ((choi U.val).submatrix e e - (choi V.val).submatrix e e).traceNorm = _
    rw [hsub_eq, hsub_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hP_left : @Matrix.Isometry (Reg (2 * n)) (Reg n × Reg n) ℂ _ (Classical.decEq _) _ _ P := by
      unfold Matrix.Isometry; convert hP_iso
    rw [Matrix.traceNorm_isometry_right hP_left, Matrix.traceNorm_isometry_left hP_left]
  rw [htd_eq]
  have hpure_td :
      traceDist (choi U.val) (choi V.val) ^ 2 = choiDist U V ^ 2 := by
    let u : Reg n × Reg n → ℂ := ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) • entries U.val
    let v : Reg n × Reg n → ℂ := ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) • entries V.val
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hrt_sq : (1 / Real.sqrt ((2 : ℝ) ^ n)) ^ 2 = (1 / 2 : ℝ) ^ n := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h2pos), one_div, one_div, inv_pow]
    have hc : (((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) *
        ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) = (1 / 2 : ℂ) ^ n := by
      rw [← Complex.ofReal_mul, ← sq, hrt_sq]; push_cast; rfl
    have hu_choi : choi U.val = vecMulVec u (star u) := by
      ext i j
      simp only [choi, u, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hc]; ring
    have hv_choi : choi V.val = vecMulVec v (star v) := by
      ext i j
      simp only [choi, v, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hc]; ring
    let D : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ := choi U.val - choi V.val
    have hDH : D.IsHermitian := (choi_psd U.val).isHermitian.sub (choi_psd V.val).isHermitian
    have hDsq : (D * D).trace.re = 2 * choiDist U V ^ 2 := by
      have h := choi_hsDistSq_eq_two_mul_choiDist_sq U V
      unfold hsDistSq at h
      change ((Dᴴ * D).trace).re = _ at h
      rwa [hDH.eq] at h
    have hdot_uu : star u ⬝ᵥ u = 1 := by
      have h := congrArg Matrix.trace hu_choi
      rw [choi_trace, trace_vecMulVec, dotProduct_comm] at h
      exact h.symm
    have hdot_vv : star v ⬝ᵥ v = 1 := by
      have h := congrArg Matrix.trace hv_choi
      rw [choi_trace, trace_vecMulVec, dotProduct_comm] at h
      exact h.symm
    let α : ℂ := star u ⬝ᵥ v
    have hdot_vu : star v ⬝ᵥ u = star α := by
      have h1 : star (star v ⬝ᵥ u) = α := by
        rw [star_dotProduct, star_star]
      rw [← h1, star_star]
    have hα_sq : ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) = ((choiDist U V ^ 2 : ℝ) : ℂ) := by
      have htr : (choi U.val * choi V.val).trace = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [hu_choi, hv_choi, vecMulVec_mul_vecMulVec, vecMulVec_smul, Matrix.trace_smul,
          trace_vecMulVec, dotProduct_comm, smul_eq_mul]
        have h1 : u ⬝ᵥ star v = star α := by rw [dotProduct_comm]; exact hdot_vu
        have h2 : v ⬝ᵥ star u = α := dotProduct_comm _ _
        rw [h1, h2, Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]
      have hUU : (choi U.val * choi U.val).trace = 1 := by
        rw [hu_choi, vecMulVec_mul_vecMulVec, hdot_uu, vecMulVec_smul, one_smul, trace_vecMulVec,
          dotProduct_comm, hdot_uu]
      have hVV : (choi V.val * choi V.val).trace = 1 := by
        rw [hv_choi, vecMulVec_mul_vecMulVec, hdot_vv, vecMulVec_smul, one_smul, trace_vecMulVec,
          dotProduct_comm, hdot_vv]
      have hDsq_eq : (D * D).trace = (2 : ℂ) * ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by
        unfold D
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_sub, hUU, hVV, Matrix.trace_mul_comm (choi V.val) (choi U.val), htr]
        push_cast
        ring
      have hre := congrArg Complex.re hDsq_eq
      rw [hDsq, show ((2 : ℂ) * ((1 - ‖α‖ ^ 2 : ℝ) : ℂ)).re = 2 * (1 - ‖α‖ ^ 2) by
        rw [show (2 : ℂ) * ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) = (((2 * (1 - ‖α‖ ^ 2) : ℝ) : ℂ)) by
          push_cast; rfl, Complex.ofReal_re]] at hre
      congr 1
      linarith
    have hDcube : D * D * D = (((choiDist U V) ^ 2 : ℝ) : ℂ) • D := by
      rw [← hα_sq]
      have hD2 : D * D = vecMulVec u (star u) - α • vecMulVec u (star v) -
          star α • vecMulVec v (star u) + vecMulVec v (star v) := by
        unfold D
        rw [hu_choi, hv_choi, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
          vecMulVec_mul_vecMulVec, hdot_uu, hdot_vv, hdot_vu,
          vecMulVec_smul, vecMulVec_smul, vecMulVec_smul, vecMulVec_smul, one_smul, one_smul]
        change vecMulVec u (star u) - α • vecMulVec u (star v) -
            (star α • vecMulVec v (star u) - vecMulVec v (star v)) = _
        abel
      have hα_mul : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [hD2]
      conv_lhs => rw [show D = vecMulVec u (star u) - vecMulVec v (star v) by rw [← hu_choi, ← hv_choi]]
      rw [Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
        vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
        vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
        hdot_uu, hdot_vv, hdot_vu]
      have hα_def : star u ⬝ᵥ v = α := rfl
      simp only [vecMulVec_smul, one_smul, hα_def, smul_smul, mul_comm α (star α), hα_mul]
      rw [show D = vecMulVec u (star u) - vecMulVec v (star v) by rw [← hu_choi, ← hv_choi],
        smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, sub_smul, one_smul, one_smul]
      abel
    let c : ℝ := choiDist U V
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    let ev : Reg n × Reg n → ℝ := hDH.eigenvalues
    have hev_cube (i : Reg n × Reg n) : ev i ^ 3 = c ^ 2 * ev i := by
      have h1 := congrArg (fun M : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ =>
        star (hDH.eigenvectorBasis i).ofLp ⬝ᵥ (M *ᵥ (hDH.eigenvectorBasis i).ofLp)) hDcube
      have hmul : D *ᵥ (hDH.eigenvectorBasis i).ofLp = (ev i : ℂ) • (hDH.eigenvectorBasis i).ofLp := by
        simpa [ev, Complex.real_smul] using hDH.mulVec_eigenvectorBasis i
      have hmul3 : (D * D * D) *ᵥ (hDH.eigenvectorBasis i).ofLp =
          ((ev i ^ 3 : ℝ) : ℂ) • (hDH.eigenvectorBasis i).ofLp := by
        calc
          (D * D * D) *ᵥ (hDH.eigenvectorBasis i).ofLp
              = D *ᵥ (D *ᵥ (D *ᵥ (hDH.eigenvectorBasis i).ofLp)) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = D *ᵥ (D *ᵥ ((ev i : ℂ) • (hDH.eigenvectorBasis i).ofLp)) := by rw [hmul]
          _ = D *ᵥ ((ev i : ℂ) • ((ev i : ℂ) • (hDH.eigenvectorBasis i).ofLp)) := by
                rw [Matrix.mulVec_smul, hmul]
          _ = ((ev i ^ 3 : ℝ) : ℂ) • (hDH.eigenvectorBasis i).ofLp := by
                rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmul, smul_smul, smul_smul]
                congr 1; push_cast; ring
      have hnorm : star (hDH.eigenvectorBasis i).ofLp ⬝ᵥ (hDH.eigenvectorBasis i).ofLp = 1 := by
        have h := congrArg (fun x : ℝ => x ^ 2) (hDH.eigenvectorBasis.orthonormal.1 i)
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          one_pow] at h
        have hdot : star (hDH.eigenvectorBasis i).ofLp ⬝ᵥ (hDH.eigenvectorBasis i).ofLp =
            ((∑ k, ‖(hDH.eigenvectorBasis i).ofLp k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          simp only [dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [hdot, h, Complex.ofReal_one]
      rw [hmul3, Matrix.smul_mulVec, hmul, smul_smul, dotProduct_smul, dotProduct_smul,
        hnorm, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_mul] at h1
      exact Complex.ofReal_injective h1
    have habs_mul (i : Reg n × Reg n) : |ev i| * c = ev i ^ 2 := by
      have hfac : ev i * (ev i - c) * (ev i + c) = 0 := by
        have := hev_cube i; linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with h0 | hpos
        · rw [h0, abs_zero, zero_mul, zero_pow (by decide)]
        · have heq : ev i = c := sub_eq_zero.mp hpos
          rw [heq, abs_of_nonneg hc_nn, sq]
      · have heq : ev i = -c := eq_neg_of_add_eq_zero_left h2
        rw [heq, abs_neg, abs_of_nonneg hc_nn, neg_sq, sq]
    have hTN : D.traceNorm = ∑ i, |ev i| := Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hDH
    have hsum_sq : ∑ i, ev i ^ 2 = 2 * c ^ 2 := by
      rw [← trace_square_eq_sum_eigenvalues_sq D hDH]
      exact hDsq
    have hprod : D.traceNorm * c = 2 * c ^ 2 := by
      rw [hTN, Finset.sum_mul]
      simp_rw [habs_mul]
      exact hsum_sq
    by_cases hc0 : c = 0
    · have hzero : ∑ i, ev i ^ 2 = 0 := by rw [hsum_sq, hc0]; ring
      have hev0 (i : Reg n × Reg n) : ev i = 0 := by
        have hle := Finset.single_le_sum (f := fun j => ev j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
        have hsq0 : ev i ^ 2 = 0 := by linarith [sq_nonneg (ev i)]
        exact sq_eq_zero_iff.mp hsq0
      have hTN0 : D.traceNorm = 0 := by
        rw [hTN]
        exact Finset.sum_eq_zero fun i _ => by rw [hev0 i, abs_zero]
      unfold traceDist
      change ((1 / 2 : ℝ) * D.traceNorm) ^ 2 = c ^ 2
      rw [hTN0, hc0]; ring
    · have hTN_eq : D.traceNorm = 2 * c := by
        have hcpos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
        nlinarith
      unfold traceDist
      change ((1 / 2 : ℝ) * D.traceNorm) ^ 2 = c ^ 2
      rw [hTN_eq]; ring
  have h1 : 0 ≤ traceDist (choi U.val) (choi V.val) :=
    mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)
  have h2 : 0 ≤ choiDist U V := Real.sqrt_nonneg _
  nlinarith

/-- Equivalence splitting `Reg m` into coordinates indexed by `Fin k` (via `eS : Fin k ≃ S`)
and the complementary coordinates `↥(Sᶜ) → Bool`. -/
def subsetRegEquiv {m k : ℕ} (S : Finset (Fin m)) (eS : Fin k ≃ S) :
    Reg m ≃ Reg k × (↥(Sᶜ) → Bool) where
  toFun x := (fun t => x (eS t).1, fun j => x j.1)
  invFun p j :=
    if hj : j ∈ S then p.1 (eS.symm ⟨j, hj⟩)
    else p.2 ⟨j, Finset.mem_compl.mpr hj⟩
  left_inv x := by
    funext j
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj]
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext t
    · simp [(eS t).2]
    · have hnot : t.1 ∉ S := Finset.mem_compl.mp t.2
      simp [hnot]

/-- Reduced density matrix `ρ_S = Tr_{Sᶜ}(ρ)` on the `k`-qubit subset `S` (indexed via `eS`). -/
noncomputable def reducedMatrix {m k : ℕ} (A : Matrix (Reg m) (Reg m) ℂ)
    (S : Finset (Fin m)) (eS : Fin k ≃ S) : Matrix (Reg k) (Reg k) ℂ :=
  fun a b => ∑ c : ↥(Sᶜ) → Bool,
    A ((subsetRegEquiv S eS).symm (a, c)) ((subsetRegEquiv S eS).symm (b, c))

/-- Partial trace preserves positive semidefiniteness and unit trace. -/
noncomputable def reducedState {m k : ℕ} (ρ : MState (Reg m))
    (S : Finset (Fin m)) (eS : Fin k ≃ S) : MState (Reg k) :=
  stateOfMatrix (reducedMatrix ρ.M.mat S eS)
    (by
      have hPos : ρ.M.mat.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg
      let e := subsetRegEquiv S eS
      have hterm (c : ↥(Sᶜ) → Bool) :
          (Matrix.of fun a b : Reg k => ρ.M.mat (e.symm (a, c)) (e.symm (b, c))).PosSemidef :=
        hPos.submatrix fun a => e.symm (a, c)
      have heq : reducedMatrix ρ.M.mat S eS =
          ∑ c : ↥(Sᶜ) → Bool, (Matrix.of fun a b : Reg k => ρ.M.mat (e.symm (a, c)) (e.symm (b, c))) := by
        ext a b; simp [reducedMatrix, e, Matrix.sum_apply]
      rw [heq]
      exact Matrix.posSemidef_sum Finset.univ fun c _ => hterm c)
    (by
      let e := subsetRegEquiv S eS
      have htr : (reducedMatrix ρ.M.mat S eS).trace = ρ.M.mat.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, reducedMatrix]
        rw [← Fintype.sum_prod_type (f := fun p : Reg k × (↥(Sᶜ) → Bool) =>
          ρ.M.mat (e.symm p) (e.symm p))]
        exact Equiv.sum_comp e.symm fun x => ρ.M.mat x x
      rw [htr]
      have him : ρ.M.mat.trace.im = 0 := by
        have := congrArg Complex.im (Matrix.trace_conjTranspose ρ.M.mat)
        rw [ρ.M.H.eq] at this
        simp only [RCLike.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext ρ.tr him)

/-- Embed a `k`-qubit Pauli word `q` onto qubit subset `S` (with `I` on `Sᶜ`). -/
def embedPauli {m k : ℕ} (S : Finset (Fin m)) (eS : Fin k ≃ S)
    (q : Fin k → Fin 4) : Fin m → Fin 4 :=
  fun j => if hj : j ∈ S then q (eS.symm ⟨j, hj⟩) else 0

/-- Measuring a `k`-qubit Pauli word on the marginal `ρ_S` equals measuring the
embedded `m`-qubit Pauli word directly on `ρ`. -/
theorem reducedState_pauli_trace_eq {m k : ℕ} (ρ : MState (Reg m))
    (S : Finset (Fin m)) (eS : Fin k ≃ S) (q : Fin k → Fin 4) :
    (pauliWord q * (reducedState ρ S eS).M.mat).trace =
      (pauliWord (embedPauli S eS q) * ρ.M.mat).trace := by
  let e := subsetRegEquiv S eS
  change (pauliWord q * reducedMatrix ρ.M.mat S eS).trace = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reducedMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrhs :
      (∑ x : Reg m, ∑ y : Reg m, pauliWord (embedPauli S eS q) x y * ρ.M.mat y x) =
      ∑ a : Reg k, ∑ c : ↥(Sᶜ) → Bool, ∑ b : Reg k,
        pauliWord q a b * ρ.M.mat (e.symm (b, c)) (e.symm (a, c)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm (b : Reg k) (d : ↥(Sᶜ) → Bool) :
        pauliWord (embedPauli S eS q) (e.symm (a, c)) (e.symm (b, d)) *
          ρ.M.mat (e.symm (b, d)) (e.symm (a, c)) =
        if d = c then pauliWord q a b * ρ.M.mat (e.symm (b, c)) (e.symm (a, c)) else 0 := by
      have hp :
          pauliWord (embedPauli S eS q) (e.symm (a, c)) (e.symm (b, d)) =
            if d = c then pauliWord q a b else 0 := by
        rw [pauliWord, ← Finset.prod_compl_mul_prod S]
        have hS : (∏ j ∈ S, pauliBool (embedPauli S eS q j)
            (e.symm (a, c) j) (e.symm (b, d) j)) = pauliWord q a b := by
          rw [← Finset.prod_coe_sort S, ← Equiv.prod_comp eS]
          unfold pauliWord
          refine Finset.prod_congr rfl fun t _ => ?_
          simp [embedPauli, e, subsetRegEquiv, (eS t).2]
        have hSc : (∏ j ∈ Sᶜ, pauliBool (embedPauli S eS q j)
            (e.symm (a, c) j) (e.symm (b, d) j)) = if d = c then 1 else 0 := by
          rw [← Finset.prod_coe_sort Sᶜ]
          have hf (j : ↥(Sᶜ)) :
              pauliBool (embedPauli S eS q j.1) (e.symm (a, c) j.1) (e.symm (b, d) j.1) =
                if d j = c j then 1 else 0 := by
            have hnot : j.1 ∉ S := Finset.mem_compl.mp j.2
            have h0 : embedPauli S eS q j.1 = 0 := by simp [embedPauli, hnot]
            have h1 : e.symm (a, c) j.1 = c j := by simp [e, subsetRegEquiv, hnot]
            have h2 : e.symm (b, d) j.1 = d j := by simp [e, subsetRegEquiv, hnot]
            rw [h0, h1, h2]
            cases c j <;> cases d j <;> simp [pauliBool]
          simp_rw [hf, Fintype.prod_boole, funext_iff]
        rw [hS, hSc]
        split_ifs <;> simp
      rw [hp]
      by_cases hdc : d = c
      · subst hdc; simp
      · simp [hdc]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- Cauchy–Schwarz bound between trace distance and Hilbert–Schmidt distance on `k` qubits:
`traceDist A B ^ 2 ≤ ((2 : ℝ) ^ k / 4) * hsDistSq A B` for Hermitian `A, B`. -/
theorem traceDist_sq_le_card_div_four_hsDistSq {k : ℕ}
    {A B : Matrix (Reg k) (Reg k) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceDist A B ^ 2 ≤ ((2 : ℝ) ^ k / 4) * hsDistSq A B := by
  let D : Matrix (Reg k) (Reg k) ℂ := A - B
  have hDH : D.IsHermitian := hA.sub hB
  let ev : Reg k → ℝ := hDH.eigenvalues
  have hTN : D.traceNorm = ∑ i, |ev i| := Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hDH
  have hHS : hsDistSq A B = ∑ i, ev i ^ 2 := by
    unfold hsDistSq
    change ((Dᴴ * D).trace).re = _
    rw [hDH.eq]
    exact trace_square_eq_sum_eigenvalues_sq D hDH
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Reg k)))
    (fun _ => (1 : ℝ)) (fun i => |ev i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs, Nat.cast_pow,
    Nat.cast_ofNat] at hcs
  unfold traceDist
  change ((1 / 2 : ℝ) * D.traceNorm) ^ 2 ≤ _
  rw [hTN, hHS]
  nlinarith

/-- Learning a single `k`-qubit marginal of an `m`-qubit state `ρ` to trace distance `≤ 2^k τ`
using `4^k - 1` Pauli QSQ queries on `ρ` at tolerance `τ`. -/
theorem learn_k_marginal_qsq {m k : ℕ} (ρ : MState (Reg m))
    (S : Finset (Fin m)) (eS : Fin k ≃ S) {τ : ℝ} (hτ : 0 ≤ τ)
    (x : (Fin k → Fin 4) → ℝ)
    (hacc : ∀ q : Fin k → Fin 4, q ≠ identityPauliLabel k →
      acceptsState ρ (pauliWord (embedPauli S eS q)) τ (x q)) :
    ∃ σhat : MState (Reg k),
      traceDist (reducedState ρ S eS).M.mat σhat.M.mat ≤ (2 : ℝ) ^ k * τ := by
  have hacc_red : ∀ q : Fin k → Fin 4, q ≠ identityPauliLabel k →
      acceptsState (reducedState ρ S eS) (pauliWord q) τ (x q) := by
    intro q hq
    have h := hacc q hq
    refine ⟨word_adjoint q, ?_, h.2.2.1, ?_⟩
    · refine l2_opNorm_le_of_mulVec_sq (pauliWord q) 1 (by norm_num) fun v => ?_
      have hP : (pauliWord q)ᴴ * pauliWord q = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (word_unitary q)
      have hdot : star (pauliWord q *ᵥ v) ⬝ᵥ (pauliWord q *ᵥ v) = star v ⬝ᵥ v := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
      have hre := congrArg Complex.re hdot
      have hnorm (w : Reg k → ℂ) : (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [hnorm, hnorm] at hre
      rw [one_pow, one_mul, hre]
    · rw [reducedState_pauli_trace_eq]
      exact h.2.2.2
  obtain ⟨σhat, hhs⟩ := state_tomography_qsq (reducedState ρ S eS) x
    (4 * (2 : ℝ) ^ k * τ ^ 2) τ (by positivity) hτ le_rfl hacc_red
  refine ⟨σhat, ?_⟩
  have htd_sq : traceDist (reducedState ρ S eS).M.mat σhat.M.mat ^ 2 ≤ ((2 : ℝ) ^ k * τ) ^ 2 := by
    have h1 := traceDist_sq_le_card_div_four_hsDistSq (reducedState ρ S eS).M.H σhat.M.H
    have h2 : ((2 : ℝ) ^ k / 4) * (4 * (2 : ℝ) ^ k * τ ^ 2) = ((2 : ℝ) ^ k * τ) ^ 2 := by ring
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  have htd_nn : 0 ≤ traceDist (reducedState ρ S eS).M.mat σhat.M.mat :=
    mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)
  nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) hτ]

/-- Theorem 6.2 (Eq. (194)): given an `n`-qubit unitary `U` (`n ≥ 1`) whose `(D + 2)`-depth
Choi state `choiStateReg U` (cf. `BellCircuit.choiPrepCircuit_spec`) satisfies Theorem 6.1's
`k`-marginal sufficiency property (`k = 2^{D+2}`), querying all `choose (2n) k * (4^k - 1)`
`k`-local Pauli strings at tolerance `τ = ε² / (4 n · 2^k)` produces marginal estimates
`σhat_S` such that:
1. the number of `k`-subsets is `Nat.choose (2 * n) k` (hence `choose (2n) k * (4^k - 1)`
   QSQ queries total),
2. the feasible unitary set `{W | ∀ S, traceDist (ρ_W)_S σhat_S ≤ ε² / (4 n)}` is nonempty,
3. every feasible unitary `W` satisfies `choiDist U W ≤ ε`. -/
theorem theorem62_learn_constant_depth_circuit (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Reg n) ℂ) (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (eS : ∀ S : Finset (Fin (2 * n)), S.card = k → Fin k ≃ S)
    (hThm61 : ∀ σ : MState (Reg (2 * n)),
      (∀ (S : Finset (Fin (2 * n))) (hS : S.card = k),
        traceDist (reducedState σ S (eS S hS)).M.mat
          (reducedState (choiStateReg U) S (eS S hS)).M.mat ≤ ε ^ 2 / (2 * n)) →
      traceDist σ.M.mat (choiStateReg U).M.mat ≤ ε)
    (x : ∀ (S : Finset (Fin (2 * n))), S.card = k → (Fin k → Fin 4) → ℝ)
    (hacc : ∀ (S : Finset (Fin (2 * n))) (hS : S.card = k) (q : Fin k → Fin 4),
      q ≠ identityPauliLabel k →
      acceptsState (choiStateReg U) (pauliWord (embedPauli S (eS S hS) q))
        (ε ^ 2 / (4 * n * (2 : ℝ) ^ k)) (x S hS q)) :
    (Finset.univ.filter fun S : Finset (Fin (2 * n)) => S.card = k).card = Nat.choose (2 * n) k ∧
    ∃ σhat : ∀ (S : Finset (Fin (2 * n))), S.card = k → MState (Reg k),
      (∃ W : Matrix.unitaryGroup (Reg n) ℂ,
        ∀ (S : Finset (Fin (2 * n))) (hS : S.card = k),
          traceDist (reducedState (choiStateReg W) S (eS S hS)).M.mat (σhat S hS).M.mat ≤
            ε ^ 2 / (4 * n)) ∧
      (∀ W : Matrix.unitaryGroup (Reg n) ℂ,
        (∀ (S : Finset (Fin (2 * n))) (hS : S.card = k),
          traceDist (reducedState (choiStateReg W) S (eS S hS)).M.mat (σhat S hS).M.mat ≤
            ε ^ 2 / (4 * n)) →
        choiDist U W ≤ ε) := by
  have hcard : (Finset.univ.filter fun S : Finset (Fin (2 * n)) => S.card = k).card =
      Nat.choose (2 * n) k := by
    have heq : (Finset.univ.filter fun S : Finset (Fin (2 * n)) => S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin (2 * n))) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let τ : ℝ := ε ^ 2 / (4 * n * (2 : ℝ) ^ k)
  have hτ_nn : 0 ≤ τ := by positivity
  have h2kτ : (2 : ℝ) ^ k * τ = ε ^ 2 / (4 * n) := by
    unfold τ
    have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h2ne, hnne]
  have hex : ∀ (S : Finset (Fin (2 * n))) (hS : S.card = k),
      ∃ σ : MState (Reg k),
        traceDist (reducedState (choiStateReg U) S (eS S hS)).M.mat σ.M.mat ≤ ε ^ 2 / (4 * n) := by
    intro S hS
    obtain ⟨σ, hσ⟩ := learn_k_marginal_qsq (choiStateReg U) S (eS S hS) hτ_nn (x S hS) (hacc S hS)
    exact ⟨σ, by rwa [h2kτ] at hσ⟩
  choose σhat hσhat using hex
  refine ⟨hcard, σhat, ⟨U, hσhat⟩, fun W hW => ?_⟩
  have hmarg : ∀ (S : Finset (Fin (2 * n))) (hS : S.card = k),
      traceDist (reducedState (choiStateReg W) S (eS S hS)).M.mat
        (reducedState (choiStateReg U) S (eS S hS)).M.mat ≤ ε ^ 2 / (2 * n) := by
    intro S hS
    have htri :
        traceDist (reducedState (choiStateReg W) S (eS S hS)).M.mat
          (reducedState (choiStateReg U) S (eS S hS)).M.mat ≤
        traceDist (reducedState (choiStateReg W) S (eS S hS)).M.mat (σhat S hS).M.mat +
        traceDist (reducedState (choiStateReg U) S (eS S hS)).M.mat (σhat S hS).M.mat := by
      unfold traceDist
      have hsub :
          (reducedState (choiStateReg W) S (eS S hS)).M.mat -
            (reducedState (choiStateReg U) S (eS S hS)).M.mat =
          ((reducedState (choiStateReg W) S (eS S hS)).M.mat - (σhat S hS).M.mat) +
          ((σhat S hS).M.mat - (reducedState (choiStateReg U) S (eS S hS)).M.mat) := by abel
      have hadd := Matrix.traceNorm_add_le
        ((reducedState (choiStateReg W) S (eS S hS)).M.mat - (σhat S hS).M.mat)
        ((σhat S hS).M.mat - (reducedState (choiStateReg U) S (eS S hS)).M.mat)
      have hneg :
          ((σhat S hS).M.mat - (reducedState (choiStateReg U) S (eS S hS)).M.mat).traceNorm =
          ((reducedState (choiStateReg U) S (eS S hS)).M.mat - (σhat S hS).M.mat).traceNorm := by
        rw [← Matrix.traceNorm_neg, neg_sub]
      rw [hsub]
      linarith
    have h1 := hW S hS
    have h2 := hσhat S hS
    have hsum : ε ^ 2 / (4 * (n : ℝ)) + ε ^ 2 / (4 * (n : ℝ)) = ε ^ 2 / (2 * (n : ℝ)) := by ring
    linarith
  have htd := hThm61 (choiStateReg W) hmarg
  rw [choiDist_eq_traceDist_choiStateReg U W]
  have hsymm : traceDist (choiStateReg U).M.mat (choiStateReg W).M.mat =
      traceDist (choiStateReg W).M.mat (choiStateReg U).M.mat := by
    unfold traceDist
    rw [← Matrix.traceNorm_neg, neg_sub]
  rwa [hsymm]

end QatlibQuantumMachineLearning.Papers.UnitaryQSQ23


