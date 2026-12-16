module

public import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.ChoiMass
public import QatlibQuantumMachineLearning.Papers.ExpLearnHuang21.PauliOverlap
public import Qatlib.Foundations.Information.Channels.ChannelTheory.ChoiKraus
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle simulations, channel unitarity, and state tomography (arXiv:2310.02254v3, §3)

Formalizes the claims of Section 3 (`c005`) together with exact boundary and
erratum witnesses:
- **Lemma 3.1**: Exact simulation of `QStat_f` by `QStat_{U_f}` with an explicit
  `f`-independent contraction observable `bitFlipSimObs A` obtained by uncomputing
  the entangled input register (and explicit refutation of the paper's proof
  formula `I_n ⊗ |0⟩⟨0| ⊗ A`), an impossibility proof showing that no `f`-independent
  unit-norm observable simulates `QStat_{V_f}` from `QStat_f` without a factor of
  `2` (Erratum `e001`), and the exact factor-`1/2` simulation `phaseSimObs B`
  handling all off-diagonal entries of `B`.
- **Lemma 3.2 & Proposition 3.1**: Normalized Choi state of a `CPTPMap`, exact
  Eq. (71) swap-trace identity `Tr[F (N ⊗ N)(F)] = 4^n Tr[J(N)²]`, unitarity–purity
  bounds of Eq. (64), and near-unitary QSQ robustness for both effect observables
  (`0 ≤ O ≤ 1`, factor `1`) and general contractions (`‖O‖ ≤ 1`, factor `2`).
- **Lemma 2.1, Lemma A.2, and Lemma 3.4**: Pure-state trace-distance vs
  Hilbert–Schmidt inequality, dominant-eigenstate optimality in trace distance,
  and `4^n - 1`-query QSQ state tomography for general and pure `n`-qubit states.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

open Matrix Finset
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Foundations.ChannelTheory.ChoiKraus
open Qatlib.Concepts.PauliClifford.PauliBasis
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21
  (identityPauliLabel pauliWord_identity sum_sq_pauli_overlaps
   trace_square_eq_sum_eigenvalues_sq trace_mul_self_le_trace_sq)
open ProcessShadow23 (pauli_word_trace_mul stateOfMatrix)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

/-- General QStat acceptance predicate on an arbitrary finite register `I` (Eq. (53)). -/
def acceptsState {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : MState I) (M : Matrix I I ℂ) (τ reply : ℝ) : Prop :=
  M.IsHermitian ∧ ‖M‖ ≤ 1 ∧ 0 ≤ τ ∧ |reply - (M * ρ.M.mat).trace.re| ≤ τ

/-- Trace distance `(1 / 2) * ‖A - B‖₁` between two complex matrices (Eq. (1)). -/
noncomputable def traceDist {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) : ℝ :=
  (1 / 2 : ℝ) * (A - B).traceNorm

/-- Squared Hilbert–Schmidt (Frobenius) distance `Re(Tr((A - B)ᴴ (A - B)))`. -/
noncomputable def hsDistSq {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) : ℝ :=
  (((A - B)ᴴ * (A - B)).trace).re

/-- Normalized Choi matrix on an arbitrary finite register `I` in input-first order. -/
noncomputable def choiMat {I : Type*} [Fintype I] (A : Matrix I I ℂ) :
    Matrix (I × I) (I × I) ℂ :=
  ((Fintype.card I : ℂ)⁻¹) •
    vecMulVec (fun ij : I × I => A ij.2 ij.1) (star (fun ij : I × I => A ij.2 ij.1))

theorem choiMat_eq_choi (A : Matrix (Reg n) (Reg n) ℂ) :
    choiMat A = choi A := by
  simp only [choiMat, choi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, one_div, inv_pow]
  rfl

/-- For a unitary on any nonempty finite register `I`, `choiMat U` is a valid density matrix. -/
noncomputable def choiStateGeneral {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (U : Matrix.unitaryGroup I ℂ) : MState (I × I) where
  M := ⟨choiMat U.val, Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
    have hpos : (choiMat U.val).PosSemidef := by
      have hc : (0 : ℂ) ≤ ((Fintype.card I : ℂ)⁻¹) := by
        rw [show ((Fintype.card I : ℂ)⁻¹) = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.zero_le_real.mpr (by positivity)
      exact (Matrix.posSemidef_vecMulVec_self_star _).smul hc
    exact hpos.isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr <| by
    have hc : (0 : ℂ) ≤ ((Fintype.card I : ℂ)⁻¹) := by
      rw [show ((Fintype.card I : ℂ)⁻¹) = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul hc
  tr := by
    change (choiMat U.val).trace.re = 1
    have hu := Matrix.mem_unitaryGroup_iff'.mp U.property
    have hcard : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htr : (choiMat U.val).trace = 1 := by
      rw [choiMat, Matrix.trace_smul, trace_vecMulVec, dotProduct_comm]
      have hdot : star (fun ij : I × I => U.val ij.2 ij.1) ⬝ᵥ (fun ij : I × I => U.val ij.2 ij.1) =
          (U.valᴴ * U.val).trace := by
        simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, Matrix.trace,
          Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hdot, ← Matrix.star_eq_conjTranspose, hu, Matrix.trace_one, smul_eq_mul,
        inv_mul_cancel₀ hcard]
    rw [htr, Complex.one_re]

theorem l2_opNorm_le_of_mulVec_sq {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : I → ℂ, ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖v i‖ ^ 2) :
    ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  have hsq : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    have hv : ‖v‖ ^ 2 = ∑ i, ‖v.ofLp i‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hMv : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap v‖ ^ 2 =
        ∑ i, ‖(M *ᵥ v.ofLp) i‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rfl
    rw [hMv, mul_pow, hv]
    exact h v.ofLp
  change ‖(Matrix.toEuclideanLin M).toContinuousLinearMap v‖ ≤ c * ‖v‖
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin M).toContinuousLinearMap v),
    mul_nonneg hc (norm_nonneg v)]

theorem mulVec_sq_le_l2_opNorm_sq {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (v : I → ℂ) :
    ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  let x : EuclideanSpace ℂ I := WithLp.toLp 2 v
  have hbound : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap x‖ ≤ ‖M‖ * ‖x‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm _ x
  have hsq := mul_self_le_mul_self (norm_nonneg _) hbound
  have hx : ‖x‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hMx : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap x‖ ^ 2 =
      ∑ i, ‖(M *ᵥ v) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖(Matrix.toEuclideanLin M).toContinuousLinearMap x‖]

theorem abs_trace_mul_state_le_opNorm {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (ρ : MState I) :
    |(M * ρ.M.mat).trace.re| ≤ ‖M‖ := by
  have hPos : ρ.M.mat.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg
  have hTN : ρ.M.mat.traceNorm = 1 := by
    have h := congrArg Complex.re hPos.traceNorm_eq_trace
    change ρ.M.mat.traceNorm = ρ.M.trace at h
    rw [h, ρ.tr]
  calc
    |(M * ρ.M.mat).trace.re| ≤ ‖(M * ρ.M.mat).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (M * ρ.M.mat).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖M‖ * ρ.M.mat.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ = ‖M‖ := by rw [hTN, mul_one]

theorem abs_quad_le_opNorm_mul_sq {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (v : I → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ v)‖ ≤ ‖M‖ * ∑ i, ‖v i‖ ^ 2 := by
  have hdot : ‖star v ⬝ᵥ (M *ᵥ v)‖ ≤ ∑ i, ‖v i‖ * ‖(M *ᵥ v) i‖ := by
    calc
      ‖star v ⬝ᵥ (M *ᵥ v)‖ = ‖∑ i, star (v i) * (M *ᵥ v) i‖ := rfl
      _ ≤ ∑ i, ‖star (v i) * (M *ᵥ v) i‖ := norm_sum_le _ _
      _ = ∑ i, ‖v i‖ * ‖(M *ᵥ v) i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset I))
    (fun i => ‖v i‖) (fun i => ‖(M *ᵥ v) i‖)
  have hMv := mulVec_sq_le_l2_opNorm_sq M v
  have hsum_nonneg : 0 ≤ ∑ i, ‖v i‖ * ‖(M *ᵥ v) i‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : (∑ i, ‖v i‖ * ‖(M *ᵥ v) i‖) ^ 2 ≤ (‖M‖ * ∑ i, ‖v i‖ ^ 2) ^ 2 := by
    calc
      (∑ i, ‖v i‖ * ‖(M *ᵥ v) i‖) ^ 2
          ≤ (∑ i, ‖v i‖ ^ 2) * (∑ i, ‖(M *ᵥ v) i‖ ^ 2) := hcs
      _ ≤ (∑ i, ‖v i‖ ^ 2) * (‖M‖ ^ 2 * ∑ i, ‖v i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hMv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (‖M‖ * ∑ i, ‖v i‖ ^ 2) ^ 2 := by ring
  have hbound : ∑ i, ‖v i‖ * ‖(M *ᵥ v) i‖ ≤ ‖M‖ * ∑ i, ‖v i‖ ^ 2 := by
    nlinarith [mul_nonneg (norm_nonneg M) (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖v i‖)]
  exact hdot.trans hbound

/-! ### Part 1: Lemma 3.1 (Relations between QSQ oracles) and Erratum `e001` -/

/-- Unscaled quantum example vector `∑_x |x, f(x)⟩` on `n + 1` qubits. -/
def exampleRaw (f : Reg n → Bool) : Reg n × Bool → ℂ :=
  fun xb => if xb.2 = f xb.1 then 1 else 0

/-- Normalized quantum example state `|ψ_f⟩⟨ψ_f|` of Eqs. (53)–(56). -/
noncomputable def exampleDensity (f : Reg n → Bool) :
    Matrix (Reg n × Bool) (Reg n × Bool) ℂ :=
  ((1 / 2 : ℂ) ^ n) • vecMulVec (exampleRaw f) (star (exampleRaw f))

/-- Bundled `MState` for the uniform quantum example `|ψ_f⟩⟨ψ_f|`. -/
noncomputable def exampleState (f : Reg n → Bool) : MState (Reg n × Bool) where
  M := ⟨exampleDensity f, Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
    have hpos : (exampleDensity f).PosSemidef :=
      (Matrix.posSemidef_vecMulVec_self_star _).smul (by simp)
    exact hpos.isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr <|
    (Matrix.posSemidef_vecMulVec_self_star _).smul (by simp)
  tr := by
    change (exampleDensity f).trace.re = 1
    have htr : (exampleDensity f).trace = 1 := by
      rw [exampleDensity, Matrix.trace_smul, trace_vecMulVec, dotProduct_comm]
      have hdot : star (exampleRaw f) ⬝ᵥ exampleRaw f = (2 : ℂ) ^ n := by
        simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply, exampleRaw]
        have h1 (x : Reg n) :
            star (if true = f x then (1 : ℂ) else 0) * (if true = f x then 1 else 0) +
            star (if false = f x then (1 : ℂ) else 0) * (if false = f x then 1 else 0) = 1 := by
          cases f x <;> simp
        simp_rw [h1]
        simp
      rw [hdot, smul_eq_mul, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    rw [htr, Complex.one_re]

/-- Bit-flip oracle `U_f |x, y⟩ = |x, y ⊕ f(x)⟩` (Eq. (54)). -/
def bitFlipMat (f : Reg n → Bool) : Matrix (Reg n × Bool) (Reg n × Bool) ℂ :=
  Matrix.of fun ab xy => if ab.1 = xy.1 ∧ ab.2 = (xy.2 ^^ f xy.1) then 1 else 0

/-- `bitFlipMat f` is unitary. -/
noncomputable def bitFlipOracle (f : Reg n → Bool) :
    Matrix.unitaryGroup (Reg n × Bool) ℂ :=
  ⟨bitFlipMat f, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [bitFlipMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hac : a = c
    · subst hac
      rw [Finset.sum_eq_single a]
      · simp only [true_and, Fintype.sum_bool]
        cases b <;> cases d <;> cases f a <;> simp
      · intro x _ hxa
        simp [hxa]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp only [hac, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hxa : x = a
      · subst hxa; simp [hac]
      · simp [hxa]⟩

/-- Phase oracle `V_f |x⟩ = (-1)^{f(x)} |x⟩` (Eq. (55)). -/
def phaseOracleMat (f : Reg n → Bool) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal fun x => if f x then (-1 : ℂ) else 1

/-- `phaseOracleMat f` is unitary. -/
noncomputable def phaseOracle (f : Reg n → Bool) :
    Matrix.unitaryGroup (Reg n) ℂ :=
  ⟨phaseOracleMat f, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    unfold phaseOracleMat
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    change star (if f x = true then (-1 : ℂ) else 1) * (if f x = true then (-1 : ℂ) else 1) = 1
    cases f x <;> simp⟩

/-- Corrected `f`-independent observable `A'` simulating `QStat_f(A)` via `QStat_{U_f}(A')`:
conjugate `|0^n, 0⟩⟨0^n, 0| ⊗ A + |0^n, 1⟩⟨0^n, 1| ⊗ (I_n ⊗ X) A (I_n ⊗ X)` by the
register-uncomputing `CNOT` unitary `|x, y⟩|a, b⟩ ↦ |x ⊕ a, y⟩|a, b⟩`. -/
def bitFlipSimObs (A : Matrix (Reg n × Bool) (Reg n × Bool) ℂ) :
    Matrix ((Reg n × Bool) × (Reg n × Bool)) ((Reg n × Bool) × (Reg n × Bool)) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = p.2.1 ∧ q.1.1 = q.2.1 then
      if p.1.2 = false ∧ q.1.2 = false then A p.2 q.2
      else if p.1.2 = true ∧ q.1.2 = true then A (p.2.1, !p.2.2) (q.2.1, !q.2.2)
      else 0
    else 0

/-- Lemma 3.1, Part 1 (Eq. (56)): for every Hermitian `A`, the `f`-independent
observable `bitFlipSimObs A` is Hermitian, satisfies `‖bitFlipSimObs A‖ ≤ ‖A‖`,
and reproduces `⟨ψ_f | A | ψ_f⟩` identically on `choiStateGeneral (bitFlipOracle f)`. -/
theorem lemma31_part1_bitFlip_simulates (A : Matrix (Reg n × Bool) (Reg n × Bool) ℂ)
    (hA : A.IsHermitian) :
    (bitFlipSimObs A).IsHermitian ∧
    ‖bitFlipSimObs A‖ ≤ ‖A‖ ∧
    ∀ f : Reg n → Bool,
      (bitFlipSimObs A * (choiStateGeneral (bitFlipOracle f)).M.mat).trace =
        (A * (exampleState f).M.mat).trace := by
  have hHerm : (bitFlipSimObs A).IsHermitian := by
    ext ⟨⟨x₁, y₁⟩, ⟨a₁, b₁⟩⟩ ⟨⟨x₂, y₂⟩, ⟨a₂, b₂⟩⟩
    simp only [Matrix.conjTranspose_apply, bitFlipSimObs, Matrix.of_apply]
    by_cases h1 : x₁ = a₁ ∧ x₂ = a₂
    · have h1' : x₂ = a₂ ∧ x₁ = a₁ := ⟨h1.2, h1.1⟩
      rw [ite_eq_left h1', ite_eq_left h1]
      cases y₁ <;> cases y₂ <;> simp [← Matrix.conjTranspose_apply, hA.eq]
    · have h1' : ¬ (x₂ = a₂ ∧ x₁ = a₁) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h1']
  have hNorm : ‖bitFlipSimObs A‖ ≤ ‖A‖ := by
    refine l2_opNorm_le_of_mulVec_sq _ ‖A‖ (norm_nonneg A) fun v => ?_
    let u0 : Reg n × Bool → ℂ := fun q => v ((q.1, false), q)
    let u1 : Reg n × Bool → ℂ := fun q => v ((q.1, true), (q.1, !q.2))
    have hmul (x : Reg n) (y : Bool) (a : Reg n) (b : Bool) :
        (bitFlipSimObs A *ᵥ v) ((x, y), (a, b)) =
          if x = a then
            if y = false then (A *ᵥ u0) (a, b) else (A *ᵥ u1) (a, !b)
          else 0 := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bitFlipSimObs, Matrix.of_apply]
      by_cases hxa : x = a
      · subst hxa
        simp only [true_and, ↓reduceIte]
        cases y
        · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
            Fintype.sum_bool, ite_mul, zero_mul, ite_self, add_zero, zero_add, Finset.sum_const_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single a₂]
          · simp [u0]
          · intro z _ hza; simp [hza]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, false_and, true_and,
            Fintype.sum_bool, ite_mul, zero_mul, ite_self, add_zero,
            Finset.sum_const_zero, Bool.not_true, Bool.not_false]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single a₂]
          · simp [u1, add_comm]
          · intro z _ hza; simp [hza]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hxa]
    have hlhs :
        (∑ p : (Reg n × Bool) × (Reg n × Bool), ‖(bitFlipSimObs A *ᵥ v) p‖ ^ 2) =
          (∑ q : Reg n × Bool, ‖(A *ᵥ u0) q‖ ^ 2) + (∑ q : Reg n × Bool, ‖(A *ᵥ u1) q‖ ^ 2) := by
      simp only [Fintype.sum_prod_type, hmul, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false,
        Bool.not_true, Bool.not_false]
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp
        · intro a _ hax; simp [Ne.symm hax]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp [add_comm]
        · intro a _ hax; simp [Ne.symm hax]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs :
        (∑ q : Reg n × Bool, ‖u0 q‖ ^ 2) + (∑ q : Reg n × Bool, ‖u1 q‖ ^ 2) ≤
          ∑ p : (Reg n × Bool) × (Reg n × Bool), ‖v p‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, u0, u1, Bool.not_false, Bool.not_true]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h0 : ‖v ((x, false), (x, true))‖ ^ 2 + ‖v ((x, false), (x, false))‖ ^ 2 ≤
          ∑ a : Reg n, (‖v ((x, false), (a, true))‖ ^ 2 + ‖v ((x, false), (a, false))‖ ^ 2) :=
        Finset.single_le_sum
          (f := fun a => ‖v ((x, false), (a, true))‖ ^ 2 + ‖v ((x, false), (a, false))‖ ^ 2)
          (fun a _ => by positivity) (Finset.mem_univ x)
      have h1 : ‖v ((x, true), (x, false))‖ ^ 2 + ‖v ((x, true), (x, true))‖ ^ 2 ≤
          ∑ a : Reg n, (‖v ((x, true), (a, true))‖ ^ 2 + ‖v ((x, true), (a, false))‖ ^ 2) := by
        have := Finset.single_le_sum
          (f := fun a => ‖v ((x, true), (a, true))‖ ^ 2 + ‖v ((x, true), (a, false))‖ ^ 2)
          (fun a _ => by positivity) (Finset.mem_univ x)
        linarith
      linarith
    have hA0 := mulVec_sq_le_l2_opNorm_sq A u0
    have hA1 := mulVec_sq_le_l2_opNorm_sq A u1
    rw [hlhs]
    nlinarith [sq_nonneg ‖A‖]
  refine ⟨hHerm, hNorm, fun f => ?_⟩
  change (bitFlipSimObs A * choiMat (bitFlipOracle f).val).trace = (A * exampleDensity f).trace
  have hrhs : (A * exampleDensity f).trace =
      ((1 / 2 : ℂ) ^ n) * ∑ x₁ : Reg n, ∑ x₂ : Reg n, A (x₁, f x₁) (x₂, f x₂) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, exampleDensity,
      Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply, exampleRaw,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    cases f x₁ <;> cases f x₂ <;> simp <;> ring
  have hlhs : (bitFlipSimObs A * choiMat (bitFlipOracle f).val).trace =
      ((1 / 2 : ℂ) ^ n) * ∑ x₁ : Reg n, ∑ x₂ : Reg n, A (x₁, f x₁) (x₂, f x₂) := by
    have hcard : ((Fintype.card (Reg n × Bool) : ℂ)⁻¹) = (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n := by
      simp [one_div, mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bitFlipSimObs, choiMat,
      bitFlipOracle, bitFlipMat, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply,
      Matrix.of_apply, hcard, Fintype.sum_prod_type]
    have hinner (x₁ : Reg n) (y₁ : Bool) :
        (∑ a₁ : Reg n, ∑ b₁ : Bool, ∑ x₂ : Reg n, ∑ y₂ : Bool, ∑ a₂ : Reg n, ∑ b₂ : Bool,
          (if x₁ = a₁ ∧ x₂ = a₂ then
            if y₁ = false ∧ y₂ = false then A (a₁, b₁) (a₂, b₂)
            else if y₁ = true ∧ y₂ = true then A (a₁, !b₁) (a₂, !b₂) else 0
           else 0) *
          ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n *
            ((if a₂ = x₂ ∧ b₂ = (y₂ ^^ f x₂) then (1 : ℂ) else 0) *
             star (if a₁ = x₁ ∧ b₁ = (y₁ ^^ f x₁) then (1 : ℂ) else 0)))) =
        (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n * ∑ x₂ : Reg n, A (x₁, f x₁) (x₂, f x₂) := by
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single (y₁ ^^ f x₁)]
        · simp only [true_and, ↓reduceIte, star_one, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single y₁]
          · rw [Finset.sum_eq_single x₂]
            · rw [Finset.sum_eq_single (y₁ ^^ f x₂)]
              · cases y₁ <;> simp <;> ring
              · intro b₂ _ hb₂; simp [hb₂]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro a₂ _ ha₂
              refine Finset.sum_eq_zero fun b₂ _ => ?_; simp [ha₂]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro y₂ _ hy₂
            refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂ _ => ?_
            cases y₁ <;> cases y₂ <;> simp_all
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b₁ _ hb₁
          refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₂ _ =>
            Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂ _ => ?_
          simp [hb₁]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a₁ _ ha₁
        refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun x₂ _ =>
          Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun a₂ _ =>
          Finset.sum_eq_zero fun b₂ _ => ?_
        simp [ha₁]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    simp only [Fintype.sum_bool, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₂ _ => by ring
  rw [hlhs, hrhs]

/-- The paper's proof formula `I_n ⊗ |0⟩⟨0| ⊗ A` (line 772) fails Eq. (56) even
for `A = I` (evaluating to `1/2` instead of `1`). -/
theorem lemma31_part1_paper_witness_fails (n : ℕ) (f : Reg n → Bool) :
    let paperWitness : Matrix ((Reg n × Bool) × (Reg n × Bool))
        ((Reg n × Bool) × (Reg n × Bool)) ℂ :=
      Matrix.of fun p q =>
        if p.1.1 = q.1.1 ∧ p.1.2 = false ∧ q.1.2 = false ∧ p.2 = q.2 then 1 else 0
    (paperWitness * (choiStateGeneral (bitFlipOracle f)).M.mat).trace.re = (1 / 2 : ℝ) ∧
    ((1 : Matrix (Reg n × Bool) (Reg n × Bool) ℂ) * (exampleState f).M.mat).trace.re = 1 := by
  refine ⟨?_, by simp⟩
  change (Matrix.of (fun (p q : (Reg n × Bool) × (Reg n × Bool)) =>
    if p.1.1 = q.1.1 ∧ p.1.2 = false ∧ q.1.2 = false ∧ p.2 = q.2 then (1 : ℂ) else 0) *
    choiMat (bitFlipOracle f).val).trace.re = 1 / 2
  have htr :
      (Matrix.of (fun (p q : (Reg n × Bool) × (Reg n × Bool)) =>
        if p.1.1 = q.1.1 ∧ p.1.2 = false ∧ q.1.2 = false ∧ p.2 = q.2 then (1 : ℂ) else 0) *
        choiMat (bitFlipOracle f).val).trace = (1 / 2 : ℂ) := by
    have hcard : ((Fintype.card (Reg n × Bool) : ℂ)⁻¹) = (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n := by
      simp [one_div, mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, choiMat,
      bitFlipOracle, bitFlipMat, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply,
      hcard, Fintype.sum_prod_type, Prod.mk.injEq]
    have hterm (x : Reg n) (y : Bool) :
        (∑ a : Reg n, ∑ b : Bool, ∑ x₂ : Reg n, ∑ y₂ : Bool, ∑ a₂ : Reg n, ∑ b₂ : Bool,
          (if x = x₂ ∧ y = false ∧ y₂ = false ∧ a = a₂ ∧ b = b₂ then (1 : ℂ) else 0) *
          ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n *
            ((if a₂ = x₂ ∧ b₂ = (y₂ ^^ f x₂) then (1 : ℂ) else 0) *
             star (if a = x ∧ b = (y ^^ f x) then (1 : ℂ) else 0)))) =
        if y = false then (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n else 0 := by
      cases y
      · simp only [↓reduceIte, true_and]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single (f x)]
          · rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single false]
              · rw [Finset.sum_eq_single x]
                · rw [Finset.sum_eq_single (f x)]
                  · simp
                  · intro b₂ _ hb₂; simp [Ne.symm hb₂]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · intro a₂ _ ha₂; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm ha₂]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro y₂ _ hy₂
                refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
                simp [hy₂]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro x₂ _ hx₂
              refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => ?_
              simp [Ne.symm hx₂]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro b _ hb
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
            simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ ha
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => ?_
          simp [ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [Bool.true_eq_false]
    simp_rw [hterm]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [one_div, inv_pow, ← mul_assoc, mul_comm ((2 : ℂ) ^ n), mul_assoc,
      mul_inv_cancel₀ (by positivity), mul_one]
  rw [htr]
  norm_num

/-- Corrected `f`-independent observable `B_half(B) = (I_n ⊗ H)(T ⊗ |1⟩⟨1|)(I_n ⊗ H)`
with `T_{x,y} = B_{(x,x),(y,y)}`, handling arbitrary off-diagonal entries of `B`. -/
noncomputable def phaseSimObs (B : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) :
    Matrix (Reg n × Bool) (Reg n × Bool) ℂ :=
  Matrix.of fun p q =>
    (1 / 2 : ℂ) * (if p.2 then -1 else 1) * (if q.2 then -1 else 1) * B (p.1, p.1) (q.1, q.1)

/-- Corrected Lemma 3.1, Part 2 (Eqs. (57)–(61)): for every Hermitian `2n`-qubit
observable `B` (including off-diagonal entries), `phaseSimObs B` is `f`-independent,
Hermitian, satisfies `‖phaseSimObs B‖ ≤ ‖B‖`, and yields exact expectation
`(1 / 2) * ⟨v(V_f) | B | v(V_f)⟩` on `|ψ_f⟩`. -/
theorem lemma31_part2_corrected_half (B : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ)
    (hB : B.IsHermitian) :
    (phaseSimObs B).IsHermitian ∧
    ‖phaseSimObs B‖ ≤ ‖B‖ ∧
    ∀ f : Reg n → Bool,
      (phaseSimObs B * (exampleState f).M.mat).trace =
        (1 / 2 : ℂ) * (B * (choiState (phaseOracle f)).M.mat).trace := by
  have hHerm : (phaseSimObs B).IsHermitian := by
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, phaseSimObs, Matrix.of_apply, star_mul']
    have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have hs (b : Bool) : star (if b then (-1 : ℂ) else 1) = if b then (-1 : ℂ) else 1 := by
      cases b <;> simp
    rw [h2, hs b₁, hs b₂, ← Matrix.conjTranspose_apply, hB.eq]
    ring
  have hNorm : ‖phaseSimObs B‖ ≤ ‖B‖ := by
    refine l2_opNorm_le_of_mulVec_sq _ ‖B‖ (norm_nonneg B) fun v => ?_
    let w : Reg n × Reg n → ℂ := fun ij =>
      if ij.1 = ij.2 then (Real.sqrt 2 : ℂ)⁻¹ * (v (ij.1, false) - v (ij.1, true)) else 0
    have hmul (x : Reg n) (b : Bool) :
        (phaseSimObs B *ᵥ v) (x, b) =
          (Real.sqrt 2 : ℂ)⁻¹ * (if b then -1 else 1) * (B *ᵥ w) (x, x) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, phaseSimObs, Matrix.of_apply,
        Fintype.sum_bool, w]
      have hhalf : (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← sq, Qatlib.Foundations.PureStateMath.sqrt2_sq, one_div]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, Bool.false_eq_true, hhalf]
        ring
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hlhs :
        (∑ p : Reg n × Bool, ‖(phaseSimObs B *ᵥ v) p‖ ^ 2) ≤
          ∑ ij : Reg n × Reg n, ‖(B *ᵥ w) ij‖ ^ 2 := by
      have heq :
          (∑ p : Reg n × Bool, ‖(phaseSimObs B *ᵥ v) p‖ ^ 2) =
            ∑ x : Reg n, ‖(B *ᵥ w) (x, x)‖ ^ 2 := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, hmul]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsqrt : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (1 / 2 : ℝ) := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
            inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, norm_neg, norm_mul,
          mul_pow, hsqrt]
        ring
      rw [heq]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ =>
        Finset.single_le_sum (f := fun y => ‖(B *ᵥ w) (x, y)‖ ^ 2)
          (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    have hw :
        (∑ ij : Reg n × Reg n, ‖w ij‖ ^ 2) ≤ ∑ p : Reg n × Bool, ‖v p‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, w]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, norm_mul, mul_pow]
        have hsqrt : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (1 / 2 : ℝ) := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
            inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
        rw [hsqrt]
        have hpara : ‖v (x, false) - v (x, true)‖ ^ 2 ≤
            2 * (‖v (x, false)‖ ^ 2 + ‖v (x, true)‖ ^ 2) := by
          have htri : ‖v (x, false) - v (x, true)‖ ≤ ‖v (x, false)‖ + ‖v (x, true)‖ :=
            norm_sub_le _ _
          nlinarith [sq_nonneg (‖v (x, false)‖ - ‖v (x, true)‖),
            norm_nonneg (v (x, false) - v (x, true))]
        linarith
      · intro y _ hyx; simp [Ne.symm hyx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact hlhs.trans ((mulVec_sq_le_l2_opNorm_sq B w).trans
      (mul_le_mul_of_nonneg_left hw (sq_nonneg _)))
  refine ⟨hHerm, hNorm, fun f => ?_⟩
  change (phaseSimObs B * exampleDensity f).trace =
    (1 / 2 : ℂ) * (B * choi (phaseOracle f).val).trace
  have hlhs : (phaseSimObs B * exampleDensity f).trace =
      (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n *
        ∑ x₁ : Reg n, ∑ x₂ : Reg n,
          (if f x₁ then (-1 : ℂ) else 1) * (if f x₂ then (-1 : ℂ) else 1) *
            B (x₁, x₁) (x₂, x₂) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, phaseSimObs, exampleDensity,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply, exampleRaw,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    cases f x₁ <;> cases f x₂ <;> simp <;> ring
  have hrhs : (B * choi (phaseOracle f).val).trace =
      (1 / 2 : ℂ) ^ n *
        ∑ x₁ : Reg n, ∑ x₂ : Reg n,
          (if f x₁ then (-1 : ℂ) else 1) * (if f x₂ then (-1 : ℂ) else 1) *
            B (x₁, x₁) (x₂, x₂) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, choi, phaseOracle,
      phaseOracleMat, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply, entries,
      Matrix.diagonal_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single x₁]
    · refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_eq_single x₂]
      · cases f x₁ <;> cases f x₂ <;> simp <;> ring
      · intro y₂ _ hy₂; simp [hy₂]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y₁ _ hy₁
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      simp [hy₁]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlhs, hrhs]
  ring

/-- Corrected QSQ simulation of `QStat_{V_f}` by `QStat_f` with factor-2 tolerance scaling. -/
theorem lemma31_part2_qstat_sim (B : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ)
    (hB : B.IsHermitian) (hBnorm : ‖B‖ ≤ 1) (f : Reg n → Bool) (τ reply : ℝ)
    (hsim : acceptsState (exampleState f) (phaseSimObs B) (τ / 2) reply) :
    accepts (choiState (phaseOracle f)) B τ (2 * reply) := by
  obtain ⟨_, _, hτ2, herr⟩ := hsim
  have htr := congrArg Complex.re ((lemma31_part2_corrected_half B hB).2.2 f)
  simp only [Complex.mul_re, one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
    Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, zero_mul, sub_zero] at htr
  rw [htr] at herr
  refine ⟨hB, hBnorm, by linarith, ?_⟩
  have hrew : 2 * reply - (B * (choiState (phaseOracle f)).M.mat).trace.re =
      2 * (reply - 2 / 4 * (B * (choiState (phaseOracle f)).M.mat).trace.re) := by ring
  rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Erratum `e001` (Lemma 3.1, Part 2, Eq. (57)): for every `n ≥ 1`, there exists
a Hermitian `2n`-qubit observable `B` with `‖B‖ ≤ 1` for which **no** `f`-independent
Hermitian `(n + 1)`-qubit observable `B'` with `‖B'‖ ≤ 1` satisfies
`⟨ψ_f | B' | ψ_f⟩ = ⟨v(V_f) | B | v(V_f)⟩` for all Boolean functions `f`. -/
theorem lemma31_part2_counterexample (n : ℕ) (hn : 0 < n) :
    ∃ B : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ,
      B.IsHermitian ∧ ‖B‖ ≤ 1 ∧
      ¬ ∃ B' : Matrix (Reg n × Bool) (Reg n × Bool) ℂ,
          B'.IsHermitian ∧ ‖B'‖ ≤ 1 ∧
          ∀ f : Reg n → Bool,
            (B' * (exampleState f).M.mat).trace.re =
              (B * (choiState (phaseOracle f)).M.mat).trace.re := by
  let f1 : Reg n → Bool := fun _ => false
  let f2 : Reg n → Bool := fun x => x ⟨0, hn⟩
  let B : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
    choi (phaseOracle f1).val - choi (phaseOracle f2).val
  have h12_dot :
      star (entries (phaseOracle f1).val) ⬝ᵥ entries (phaseOracle f2).val = 0 := by
    rw [entries_dot]
    simp only [phaseOracle, phaseOracleMat, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, f1, f2, Pi.star_apply,
      Bool.false_eq_true, ↓reduceIte, star_one, one_mul]
    let flip0 : Reg n ≃ Reg n :=
      { toFun := fun x i => if i = ⟨0, hn⟩ then !x i else x i
        invFun := fun x i => if i = ⟨0, hn⟩ then !x i else x i
        left_inv := fun x => by funext i; by_cases h : i = ⟨0, hn⟩ <;> simp [h]
        right_inv := fun x => by funext i; by_cases h : i = ⟨0, hn⟩ <;> simp [h] }
    have hneg :
        (∑ x : Reg n, if x ⟨0, hn⟩ then (-1 : ℂ) else 1) =
        -(∑ x : Reg n, if x ⟨0, hn⟩ then (-1 : ℂ) else 1) := by
      conv_lhs => rw [← Equiv.sum_comp flip0]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hx : x ⟨0, hn⟩ <;> simp [flip0, hx]
    have h2 : (2 : ℂ) * (∑ x : Reg n, if x ⟨0, hn⟩ then (-1 : ℂ) else 1) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hmul12 : choi (phaseOracle f1).val * choi (phaseOracle f2).val = 0 := by
    rw [choi, choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, h12_dot]
    simp
  have hmul21 : choi (phaseOracle f2).val * choi (phaseOracle f1).val = 0 := by
    have := congrArg Matrix.conjTranspose hmul12
    rw [Matrix.conjTranspose_mul, (choi_psd _).isHermitian.eq, (choi_psd _).isHermitian.eq,
      Matrix.conjTranspose_zero] at this
    exact this
  have hproj (f : Reg n → Bool) :
      choi (phaseOracle f).val * choi (phaseOracle f).val = choi (phaseOracle f).val := by
    unfold choi
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot]
    have hu := Matrix.mem_unitaryGroup_iff'.mp (phaseOracle f).property
    rw [← Matrix.star_eq_conjTranspose, hu, Matrix.trace_one, vecMulVec_smul, smul_smul, smul_smul]
    have hcard : (1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n * (Fintype.card (Reg n) : ℂ) =
        (1 / 2 : ℂ) ^ n := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, one_div, inv_pow]
      rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    rw [hcard]
  have hBHerm : B.IsHermitian :=
    (choi_psd _).isHermitian.sub (choi_psd _).isHermitian
  have hBNorm : ‖B‖ ≤ 1 := by
    have hsq : B * B = choi (phaseOracle f1).val + choi (phaseOracle f2).val := by
      simp only [B, Matrix.sub_mul, Matrix.mul_sub, hproj, hmul12, hmul21, sub_zero, zero_sub,
        sub_neg_eq_add]
    have hcube : B * B * B = B := by
      rw [hsq, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hproj, hproj, hmul12, hmul21]
      simp [B, sub_eq_add_neg]
    have hstar : ‖star B * B‖ = ‖B‖ * ‖B‖ := CStarRing.norm_star_mul_self
    have hstar2 : ‖star (B * B) * (B * B)‖ = ‖B * B‖ * ‖B * B‖ := CStarRing.norm_star_mul_self
    have hBB_idem : (B * B) * (B * B) = B * B := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B B B, hcube]
    have hBB_herm : (B * B).IsHermitian := by
      rw [hsq]
      exact (choi_psd _).isHermitian.add (choi_psd _).isHermitian
    rw [Matrix.star_eq_conjTranspose, hBB_herm.eq, hBB_idem] at hstar2
    have hBB_le : ‖B * B‖ ≤ 1 := by nlinarith
    rw [Matrix.star_eq_conjTranspose, hBHerm.eq] at hstar
    nlinarith [norm_nonneg B]
  refine ⟨B, hBHerm, hBNorm, ?_⟩
  rintro ⟨B', hB'H, hB'N, hEq⟩
  have hval_not (f : Reg n → Bool) :
      choi (phaseOracle (fun x => !f x)).val = choi (phaseOracle f).val := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [choi, phaseOracle, phaseOracleMat, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, Pi.star_apply, entries, Matrix.diagonal_apply]
    by_cases hij : j = i <;> by_cases hkl : l = k
    · subst hij; subst hkl
      simp only [↓reduceIte]
      have hsign (a b : Bool) :
          (if (!a) = true then (-1 : ℂ) else 1) * star (if (!b) = true then (-1 : ℂ) else 1) =
          (if a = true then (-1 : ℂ) else 1) * star (if b = true then (-1 : ℂ) else 1) := by
        cases a <;> cases b <;> simp
      rw [hsign (f j) (f l)]
    · simp [hij, hkl]
    · simp [hij, hkl]
    · simp [hij, hkl]
  have hB_f1 : (B * (choiState (phaseOracle f1)).M.mat).trace.re = 1 := by
    change ((choi (phaseOracle f1).val - choi (phaseOracle f2).val) *
      choi (phaseOracle f1).val).trace.re = 1
    rw [Matrix.sub_mul, hproj, hmul21, sub_zero, choi_trace, Complex.one_re]
  have hB_f2 : (B * (choiState (phaseOracle f2)).M.mat).trace.re = -1 := by
    change ((choi (phaseOracle f1).val - choi (phaseOracle f2).val) *
      choi (phaseOracle f2).val).trace.re = -1
    rw [Matrix.sub_mul, hmul12, hproj, zero_sub, Matrix.trace_neg, choi_trace]
    norm_num
  have havg (f : Reg n → Bool) :
      ((1 / 2 : ℂ) • (exampleDensity f + exampleDensity (fun x => !f x))) =
      ((1 / 2 : ℂ) • vecMulVec (fun xb : Reg n × Bool => (Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1))
          (star (fun xb : Reg n × Bool => (Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1)))) +
      ((1 / 2 : ℂ) • vecMulVec
          (fun xb : Reg n × Bool => (Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) *
            (if xb.2 then (-1 : ℂ) else 1) * (if f xb.1 then (-1 : ℂ) else 1))
          (star (fun xb : Reg n × Bool => (Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) *
            (if xb.2 then (-1 : ℂ) else 1) * (if f xb.1 then (-1 : ℂ) else 1)))) := by
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    have hpow : (Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) * star ((Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1)) =
        (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n := by
      rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_pow, ← mul_inv,
        ← sq, Qatlib.Foundations.PureStateMath.sqrt2_sq, pow_succ, one_div]
      ring
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, exampleDensity, vecMulVec_apply,
      Pi.star_apply, exampleRaw]
    have hrew :
        (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) * star ((Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1))) +
        (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) * (if b₁ then (-1 : ℂ) else 1) *
            (if f x₁ then (-1 : ℂ) else 1) *
            star ((Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) * (if b₂ then (-1 : ℂ) else 1) *
              (if f x₂ then (-1 : ℂ) else 1))) =
        (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n) *
          (1 + (if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1) *
               (if f x₁ then (-1 : ℂ) else 1) * (if f x₂ then (-1 : ℂ) else 1)) := by
      have hs (b : Bool) : star (if b then (-1 : ℂ) else 1) = if b then (-1 : ℂ) else 1 := by
        cases b <;> simp
      simp only [star_mul', hs]
      linear_combination ((1 / 2 : ℂ) + (1 / 2 : ℂ) * (if b₁ then (-1 : ℂ) else 1) *
        (if b₂ then (-1 : ℂ) else 1) * (if f x₁ then (-1 : ℂ) else 1) *
        (if f x₂ then (-1 : ℂ) else 1)) * hpow
    rw [hrew]
    have hbool (u₁ u₂ c₁ c₂ : Bool) :
        (1 / 2 : ℂ) *
          ((1 / 2 : ℂ) ^ n * ((if u₁ = c₁ then (1 : ℂ) else 0) * star (if u₂ = c₂ then (1 : ℂ) else 0)) +
           (1 / 2 : ℂ) ^ n * ((if u₁ = !c₁ then (1 : ℂ) else 0) * star (if u₂ = !c₂ then (1 : ℂ) else 0))) =
        (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n) *
          (1 + (if u₁ = true then (-1 : ℂ) else 1) * (if u₂ = true then (-1 : ℂ) else 1) *
               (if c₁ = true then (-1 : ℂ) else 1) * (if c₂ = true then (-1 : ℂ) else 1)) := by
      cases u₁ <;> cases u₂ <;> cases c₁ <;> cases c₂ <;> simp <;> ring
    exact hbool b₁ b₂ (f x₁) (f x₂)
  let v0 : Reg n × Bool → ℂ := fun _ => (Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1)
  let vf (f : Reg n → Bool) : Reg n × Bool → ℂ := fun xb =>
    (Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) * (if xb.2 then (-1 : ℂ) else 1) * (if f xb.1 then (-1 : ℂ) else 1)
  have hnorm_v0 : ∑ xb : Reg n × Bool, ‖v0 xb‖ ^ 2 = 1 := by
    have h1 : ‖(Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1)‖ ^ 2 = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        ← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    simp only [v0, h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [pow_succ, one_div, inv_pow]
    have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hne]
  have hnorm_vf (f : Reg n → Bool) : ∑ xb : Reg n × Bool, ‖vf f xb‖ ^ 2 = 1 := by
    have heq (xb : Reg n × Bool) : ‖vf f xb‖ ^ 2 = ‖v0 xb‖ ^ 2 := by
      simp only [vf, v0, norm_mul, mul_pow]
      cases xb.2 <;> cases f xb.1 <;> simp
    simp_rw [heq]
    exact hnorm_v0
  let a : ℝ := (star v0 ⬝ᵥ (B' *ᵥ v0)).re
  let b (f : Reg n → Bool) : ℝ := (star (vf f) ⬝ᵥ (B' *ᵥ vf f)).re
  have ha_abs : |a| ≤ 1 := by
    have h1 := abs_quad_le_opNorm_mul_sq B' v0
    rw [hnorm_v0, mul_one] at h1
    exact (Complex.abs_re_le_norm _).trans (h1.trans hB'N)
  have hb_abs (f : Reg n → Bool) : |b f| ≤ 1 := by
    have h1 := abs_quad_le_opNorm_mul_sq B' (vf f)
    rw [hnorm_vf, mul_one] at h1
    exact (Complex.abs_re_le_norm _).trans (h1.trans hB'N)
  have htrace_vec (v : Reg n × Bool → ℂ) :
      (B' * vecMulVec v (star v)).trace = star v ⬝ᵥ (B' *ᵥ v) := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have havg_eq (f : Reg n → Bool) :
      (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b f =
        (B * (choiState (phaseOracle f)).M.mat).trace.re := by
    have h1 := hEq f
    have h2 := hEq (fun x => !f x)
    have h2' : (B' * (exampleState (fun x => !f x)).M.mat).trace.re =
        (B * (choiState (phaseOracle f)).M.mat).trace.re := by
      rw [h2]
      change (B * choi (phaseOracle (fun x => !f x)).val).trace.re =
        (B * choi (phaseOracle f).val).trace.re
      rw [hval_not]
    have htr := congrArg (fun M => (B' * M).trace.re) (havg f)
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
      htrace_vec, smul_eq_mul] at htr
    have hre_half (z : ℂ) : ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := by
      simp [Complex.mul_re]
    simp only [Complex.add_re, hre_half] at htr
    change (1 / 2 : ℝ) * ((B' * (exampleState f).M.mat).trace.re +
      (B' * (exampleState (fun x => !f x)).M.mat).trace.re) = (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b f
      at htr
    linarith
  have h1 := havg_eq f1
  have h2 := havg_eq f2
  rw [hB_f1] at h1
  rw [hB_f2] at h2
  have ha1 := abs_le.mp ha_abs
  have hb1 := abs_le.mp (hb_abs f1)
  have hb2 := abs_le.mp (hb_abs f2)
  linarith

/-! ### Part 2: Lemma 3.2 (Unitarity vs Choi purity) and Proposition 3.1 -/

/-- Normalized Choi state `J(N) = 2⁻ⁿ · matrix(N)` of any `n`-qubit CPTP channel `N` (Eq. (12)). -/
noncomputable def channelChoi (N : CPTPMap (Reg n) (Reg n)) : MState (Reg n × Reg n) where
  M := ⟨((1 / 2 : ℂ) ^ n) • Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map,
    Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
      have hpos : (((1 / 2 : ℂ) ^ n) • Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).PosSemidef :=
        ((Qatlib.Foundations.ChannelTheory.ChoiKraus.posSemidef_iff N.map).mpr N.cp).smul (by simp)
      exact hpos.isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr <|
    ((Qatlib.Foundations.ChannelTheory.ChoiKraus.posSemidef_iff N.map).mpr N.cp).smul (by simp)
  tr := by
    change (((1 / 2 : ℂ) ^ n) • Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).trace.re = 1
    have htr_right : (Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).traceRight = 1 :=
      (Qatlib.Foundations.ChannelTheory.ChoiKraus.traceRight_eq_one_iff N.map).mpr N.TP
    have htr_eq : (Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).trace = (2 : ℂ) ^ n := by
      have h1 : (Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).traceRight.trace =
          (Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).trace := by
        simp [Matrix.trace, Matrix.traceRight, Matrix.diag_apply, Fintype.sum_prod_type]
      rw [← h1, htr_right, Matrix.trace_one]
      simp
    rw [Matrix.trace_smul, htr_eq, smul_eq_mul, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    simp

/-- Eq. (71): the swap-channel trace `∑_{i,j} Tr[N(E_{i,j}) N(E_{j,i})] = Tr[F (N ⊗ N)(F)]`
equals `4^n * Tr[J(N)²]`. -/
theorem swap_channel_trace_eq_choi_purity (N : CPTPMap (Reg n) (Reg n)) :
    (∑ i : Reg n, ∑ j : Reg n,
      (N.map (Matrix.single i j 1) * N.map (Matrix.single j i 1)).trace).re =
      (4 : ℝ) ^ n * ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re := by
  have hraw :
      (∑ i : Reg n, ∑ j : Reg n,
        (N.map (Matrix.single i j 1) * N.map (Matrix.single j i 1)).trace) =
      (Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map *
        Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hscale :
      ((channelChoi N).M.mat * (channelChoi N).M.mat).trace =
      ((1 / 4 : ℂ) ^ n) * (Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map *
        Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).trace := by
    change ((((1 / 2 : ℂ) ^ n) • Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map) *
        (((1 / 2 : ℂ) ^ n) • Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map)).trace = _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← mul_pow]
    norm_num
  have hre := congrArg Complex.re hscale
  have hre_mul :
      (((1 / 4 : ℂ) ^ n) * (Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map *
        Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).trace).re =
      (1 / 4 : ℝ) ^ n * (Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map *
        Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).trace.re := by
    rw [show (1 / 4 : ℂ) ^ n = (((1 / 4 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [hre_mul] at hre
  rw [hraw, hre, ← mul_assoc, ← mul_pow]
  norm_num

/-- Maximally mixed `n`-qubit state `I_n / 2^n`. -/
noncomputable def maxMixedState (n : ℕ) : MState (Reg n) :=
  stateOfMatrix (((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ))
    ((Matrix.PosSemidef.one).smul (by simp))
    (by
      rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      simp [one_div, inv_pow])

/-- Channel unitarity `u(N)` expressed via Eq. (69) (the Schur–Weyl identity Eq. (65)–(69)). -/
noncomputable def channelUnitarity (N : CPTPMap (Reg n) (Reg n)) : ℝ :=
  (1 / ((4 : ℝ) ^ n - 1)) *
    ((∑ i : Reg n, ∑ j : Reg n,
        (N.map (Matrix.single i j 1) * N.map (Matrix.single j i 1)).trace).re -
      ((N (maxMixedState n)).M.mat * (N (maxMixedState n)).M.mat).trace.re)

/-- Lemma 3.2 (Eq. (64)): for every `n ≥ 1` and every `n`-qubit quantum channel `N`,
`(4^n / (4^n - 1)) Tr[J(N)²] - 1 / (4^n - 1) ≤ u(N) ≤ (4^n / (4^n - 1)) Tr[J(N)²]`. -/
theorem lemma32_unitarity_choi_purity_bounds (hn : 1 ≤ n) (N : CPTPMap (Reg n) (Reg n)) :
    ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) *
        ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re -
        1 / ((4 : ℝ) ^ n - 1) ≤ channelUnitarity N ∧
    channelUnitarity N ≤
      ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) *
        ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := by
    have h4 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith [pow_one (4 : ℝ)]
  let σ : MState (Reg n) := N (maxMixedState n)
  have hσPos : σ.M.mat.PosSemidef := HermitianMat.zero_le_iff.mp σ.nonneg
  have hσ_nonneg : 0 ≤ (σ.M.mat * σ.M.mat).trace.re := by
    rw [trace_square_eq_sum_eigenvalues_sq _ hσPos.isHermitian]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hσ_le_one : (σ.M.mat * σ.M.mat).trace.re ≤ 1 := by
    have h1 := trace_mul_self_le_trace_sq σ.M.mat hσPos
    have htr : σ.M.mat.trace.re = 1 := σ.tr
    rw [htr, one_pow] at h1
    exact h1
  unfold channelUnitarity
  rw [swap_channel_trace_eq_choi_purity N]
  have hden : (0 : ℝ) ≤ 1 / ((4 : ℝ) ^ n - 1) := by positivity
  constructor
  · have hstep :
        (4 : ℝ) ^ n * ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re - 1 ≤
        (4 : ℝ) ^ n * ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re -
          (σ.M.mat * σ.M.mat).trace.re := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hden
    linarith [show (1 / ((4 : ℝ) ^ n - 1)) *
        ((4 : ℝ) ^ n * ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re - 1) =
        ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) *
          ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re -
          1 / ((4 : ℝ) ^ n - 1) by ring]
  · have hstep :
        (4 : ℝ) ^ n * ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re -
          (σ.M.mat * σ.M.mat).trace.re ≤
        (4 : ℝ) ^ n * ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hden
    linarith [show (1 / ((4 : ℝ) ^ n - 1)) *
        ((4 : ℝ) ^ n * ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re) =
        ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) *
          ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re by ring]

/-- A pure density matrix `|v⟩⟨v|` built from a unit vector `v : I → ℂ`. -/
noncomputable def pureStateOfVec {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) : MState I where
  M := ⟨vecMulVec v (star v),
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.posSemidef_vecMulVec_self_star v).isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr (Matrix.posSemidef_vecMulVec_self_star v)
  tr := by
    change (vecMulVec v (star v)).trace.re = 1
    rw [trace_vecMulVec, dotProduct_comm]
    have hdot : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hdot, hv]

/-- Index attaining the maximum eigenvalue of a density matrix `ρ : MState I`. -/
noncomputable def dominantEigenIndex {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (ρ : MState I) : I :=
  (Finset.exists_max_image Finset.univ ρ.M.H.eigenvalues Finset.univ_nonempty).choose

theorem dominantEigenIndex_spec {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (ρ : MState I) (i : I) :
    ρ.M.H.eigenvalues i ≤ ρ.M.H.eigenvalues (dominantEigenIndex ρ) :=
  (Finset.exists_max_image Finset.univ ρ.M.H.eigenvalues Finset.univ_nonempty).choose_spec.2
    i (Finset.mem_univ i)

/-- Dominant eigenstate `|v_max⟩⟨v_max|` of any density matrix `ρ : MState I`. -/
noncomputable def dominantEigenstate {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (ρ : MState I) : MState I :=
  pureStateOfVec (fun k => (ρ.M.H.eigenvectorBasis (dominantEigenIndex ρ)).ofLp k) <| by
    have hnorm : ‖ρ.M.H.eigenvectorBasis (dominantEigenIndex ρ)‖ = 1 :=
      ρ.M.H.eigenvectorBasis.orthonormal.1 _
    have hsq := congrArg (fun x : ℝ => x ^ 2) hnorm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      one_pow] at hsq
    exact hsq

/-- Exact spectral trace distance `‖ρ - |v_max⟩⟨v_max|‖_tr = 1 - λ_max` (Eq. (74))
and purity upper bound `1 - λ_max ≤ 1 - Tr[ρ²]` (Eqs. (73)–(75)). -/
theorem dominant_eigenstate_traceDist {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (ρ : MState I) :
    traceDist ρ.M.mat (dominantEigenstate ρ).M.mat =
      1 - ρ.M.H.eigenvalues (dominantEigenIndex ρ) ∧
    (ρ.M.mat * ρ.M.mat).trace.re ≤ ρ.M.H.eigenvalues (dominantEigenIndex ρ) := by
  let hPos : ρ.M.mat.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg
  let i0 : I := dominantEigenIndex ρ
  let ev : I → ℝ := ρ.M.H.eigenvalues
  have hsum : ∑ i, ev i = 1 := by
    have h := congrArg Complex.re ρ.M.H.sum_eigenvalues_eq_trace
    simpa [ev, Complex.re_sum, Complex.ofReal_re] using h.trans ρ.tr
  have hnonneg (i : I) : 0 ≤ ev i := hPos.eigenvalues_nonneg i
  have hle1 : ev i0 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i0)
  have hpurity : (ρ.M.mat * ρ.M.mat).trace.re ≤ ev i0 := by
    rw [trace_square_eq_sum_eigenvalues_sq _ ρ.M.H]
    calc
      ∑ i, (ev i) ^ 2 ≤ ∑ i, ev i0 * ev i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := dominantEigenIndex_spec ρ i
        have h2 := hnonneg i
        nlinarith
      _ = ev i0 * ∑ i, ev i := (Finset.mul_sum _ _ _).symm
      _ = ev i0 := by rw [hsum, mul_one]
  refine ⟨?_, hpurity⟩
  let U : Matrix.unitaryGroup I ℂ := ρ.M.H.eigenvectorUnitary
  have hP_conj :
      (dominantEigenstate ρ).M.mat =
        U.val * Matrix.diagonal (fun i : I => if i = i0 then (1 : ℂ) else 0) * U.valᴴ := by
    ext a b
    change vecMulVec (fun k => (ρ.M.H.eigenvectorBasis i0).ofLp k)
      (star fun k => (ρ.M.H.eigenvectorBasis i0).ofLp k) a b = _
    simp only [vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, U]
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i0]
      · simp [Matrix.IsHermitian.eigenvectorUnitary_apply]
      · intro k _ hki; simp [hki]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hki
      have hz : (∑ j, (ρ.M.H.eigenvectorUnitary : Matrix I I ℂ) a j *
          if j = k then if j = i0 then (1 : ℂ) else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjk : j = k
        · subst hjk; simp [hki]
        · simp [hjk]
      rw [hz, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hρ_conj :
      ρ.M.mat = U.val * Matrix.diagonal (fun i : I => (ev i : ℂ)) * U.valᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using ρ.M.H.spectral_theorem
  have hdiff :
      ρ.M.mat - (dominantEigenstate ρ).M.mat =
        U.val * Matrix.diagonal (fun i : I => ((ev i - if i = i0 then (1 : ℝ) else 0 : ℝ) : ℂ)) *
          U.valᴴ := by
    rw [hρ_conj, hP_conj, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = i0 <;> simp [ha]
    · simp [hab]
  have hTN :
      (ρ.M.mat - (dominantEigenstate ρ).M.mat).traceNorm =
        ∑ i, |ev i - if i = i0 then (1 : ℝ) else 0| := by
    rw [hdiff]
    have hUiso : @Matrix.Isometry I I ℂ _ (Classical.decEq I) _ _ U.val := by
      have h1 : U.valᴴ * U.val = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
      unfold Matrix.Isometry
      convert h1
    have hconj :
        (U.val * Matrix.diagonal (fun i : I => ((ev i - if i = i0 then (1 : ℝ) else 0 : ℝ) : ℂ)) *
          U.valᴴ).traceNorm =
        (Matrix.diagonal (fun i : I => ((ev i - if i = i0 then (1 : ℝ) else 0 : ℝ) : ℂ))).traceNorm := by
      rw [Matrix.traceNorm_isometry_right hUiso, Matrix.traceNorm_isometry_left hUiso]
    rw [hconj]
    let D : Matrix I I ℂ :=
      Matrix.diagonal (fun i : I => ((ev i - if i = i0 then (1 : ℝ) else 0 : ℝ) : ℂ))
    have hD_herm : D.IsHermitian := by
      ext a b
      simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    have hD_tn : D.traceNorm = ∑ i, |ev i - if i = i0 then (1 : ℝ) else 0| := by
      have hsq : Dᴴ * D =
          Matrix.diagonal (fun i : I => (((ev i - if i = i0 then (1 : ℝ) else 0) ^ 2 : ℝ) : ℂ)) := by
        rw [hD_herm.eq]
        ext a b
        simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; simp [sq]
        · simp [hab]
      have hposD : 0 ≤ Matrix.diagonal (fun i : I =>
          ((|ev i - if i = i0 then (1 : ℝ) else 0| : ℝ) : ℂ)) :=
        Matrix.nonneg_iff_posSemidef.mpr <|
          Matrix.posSemidef_diagonal_iff.mpr fun i =>
            Complex.zero_le_real.mpr (abs_nonneg _)
      have hposDD : 0 ≤ Dᴴ * D :=
        Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self D)
      have hsqrt :
          CFC.sqrt (Dᴴ * D) =
          Matrix.diagonal (fun i : I => ((|ev i - if i = i0 then (1 : ℝ) else 0| : ℝ) : ℂ)) := by
        rw [CFC.sqrt_eq_iff (Dᴴ * D) _ hposDD hposD, hsq, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        rw [← Complex.ofReal_mul, ← sq, sq_abs]
      unfold Matrix.traceNorm
      rw [hsqrt, Matrix.trace_diagonal]
      simp
    exact hD_tn
  have hsum_abs :
      ∑ i, |ev i - if i = i0 then (1 : ℝ) else 0| = 2 * (1 - ev i0) := by
    have hterm (i : I) :
        |ev i - if i = i0 then (1 : ℝ) else 0| =
          if i = i0 then 1 - ev i0 else ev i := by
      by_cases hi : i = i0
      · subst hi
        simp only [↓reduceIte, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      · simp only [hi, ↓reduceIte, sub_zero, abs_of_nonneg (hnonneg i)]
    simp_rw [hterm]
    have hsum_rest :
        (∑ i ∈ Finset.univ.filter (· ≠ i0), ev i) = 1 - ev i0 := by
      have hs := Finset.add_sum_erase Finset.univ ev (Finset.mem_univ i0)
      have hf : Finset.univ.filter (· ≠ i0) = Finset.univ.erase i0 := by
        ext i; simp [Finset.mem_erase]
      rw [hf]
      linarith
    have hpart :
        (∑ i : I, if i = i0 then 1 - ev i0 else ev i) =
        (∑ i ∈ Finset.univ.filter (· = i0), (1 - ev i0)) +
        (∑ i ∈ Finset.univ.filter (· ≠ i0), ev i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i = i0)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      · refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [hpart, hsum_rest]
    have hsing : Finset.univ.filter (fun i : I => i = i0) = {i0} := by ext i; simp
    rw [hsing, Finset.sum_singleton]
    ring
  rw [traceDist, hTN, hsum_abs]
  ring

/-- Helper: for any Hermitian `M`, if `1 + M` and `1 - M` are PSD then `‖M‖ ≤ 1`. -/
theorem opNorm_le_one_of_posSemidef_one_add_sub {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M.IsHermitian)
    (hAdd : (1 + M).PosSemidef) (hSub : (1 - M).PosSemidef) : ‖M‖ ≤ 1 := by
  let U : Matrix.unitaryGroup I ℂ := hM.eigenvectorUnitary
  let ev : I → ℝ := hM.eigenvalues
  have hM_spec : M = U.val * Matrix.diagonal (fun i : I => (ev i : ℂ)) * U.valᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hM.spectral_theorem
  have hU_mul : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hU_mul' : U.val * U.valᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
  have hev (i : I) : |ev i| ≤ 1 := by
    let e : I → ℂ := fun k => U.val k i
    have hnorm : star e ⬝ᵥ e = 1 := by
      have h := congrFun (congrFun hU_mul i) i
      simpa [e, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have heig : M *ᵥ e = (ev i : ℂ) • e := by
      have hMU : M * U.val = U.val * Matrix.diagonal (fun j : I => (ev j : ℂ)) := by
        rw [hM_spec, Matrix.mul_assoc, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
      funext k
      have hk := congrFun (congrFun hMU k) i
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul, e] at hk ⊢
      rw [hk, Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hadd_re : 0 ≤ (star e ⬝ᵥ ((1 + M) *ᵥ e)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hAdd).2 e)).1
    have hsub_re : 0 ≤ (star e ⬝ᵥ ((1 - M) *ᵥ e)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hSub).2 e)).1
    have h1 : (star e ⬝ᵥ ((1 + M) *ᵥ e)).re = 1 + ev i := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, heig, dotProduct_add, dotProduct_smul, hnorm]
      simp
    have h2 : (star e ⬝ᵥ ((1 - M) *ᵥ e)).re = 1 - ev i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, dotProduct_sub, dotProduct_smul, hnorm]
      simp
    rw [h1] at hadd_re
    rw [h2] at hsub_re
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpos_diff : (1 - Mᴴ * M).PosSemidef := by
    have hdiag_pos : (Matrix.diagonal (fun i : I => ((1 - (ev i) ^ 2 : ℝ) : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i =>
        Complex.zero_le_real.mpr (by nlinarith [abs_le.mp (hev i)])
    have hEq : 1 - Mᴴ * M =
        U.val * Matrix.diagonal (fun i : I => ((1 - (ev i) ^ 2 : ℝ) : ℂ)) * U.valᴴ := by
      rw [hM.eq, hM_spec]
      calc
        1 - (U.val * Matrix.diagonal (fun i : I => (ev i : ℂ)) * U.valᴴ) *
            (U.val * Matrix.diagonal (fun i : I => (ev i : ℂ)) * U.valᴴ)
          = U.val * 1 * U.valᴴ -
              U.val * (Matrix.diagonal (fun i : I => (ev i : ℂ)) *
                (U.valᴴ * U.val) * Matrix.diagonal (fun i : I => (ev i : ℂ))) * U.valᴴ := by
              rw [Matrix.mul_one, hU_mul']
              simp only [Matrix.mul_assoc]
        _ = U.val * (1 - Matrix.diagonal (fun i : I => (ev i : ℂ)) *
              Matrix.diagonal (fun i : I => (ev i : ℂ))) * U.valᴴ := by
              rw [hU_mul, Matrix.mul_one, ← Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]
              rw [Matrix.mul_one]
        _ = U.val * Matrix.diagonal (fun i : I => ((1 - (ev i) ^ 2 : ℝ) : ℂ)) * U.valᴴ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              ext a b
              simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
              by_cases hab : a = b
              · subst hab; simp [sq]
              · simp [hab]
    rw [hEq]
    exact hdiag_pos.mul_mul_conjTranspose_same U.val
  refine l2_opNorm_le_of_mulVec_sq M 1 zero_le_one fun v => ?_
  have hnn : 0 ≤ (star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v)).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos_diff).2 v)).1
  have hrew : (star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v)).re =
      (∑ i, ‖v i‖ ^ 2) - ∑ i, ‖(M *ᵥ v) i‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have hv1 : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hv2 : (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re = ∑ i, ‖(M *ᵥ v) i‖ ^ 2 := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]
      have hvec : star (M *ᵥ v) = star v ᵥ* Mᴴ := by
        funext j
        simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Matrix.conjTranspose_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [← hvec]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hv1, hv2]
  rw [hrew] at hnn
  linarith

/-- For any effect `0 ≤ O ≤ 1` and traceless matrix `A`, `|Tr(O A)| ≤ (1 / 2) ‖A‖₁`. -/
theorem abs_trace_effect_mul_traceless_le_half_traceNorm {I : Type*} [Fintype I] [DecidableEq I]
    (O A : Matrix I I ℂ) (hO0 : 0 ≤ O) (hO1 : O ≤ 1) (hAtr : A.trace = 0) :
    |(O * A).trace.re| ≤ (1 / 2 : ℝ) * A.traceNorm := by
  let M : Matrix I I ℂ := (2 : ℂ) • O - 1
  have hO_pos : O.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hO0
  have h1O_pos : (1 - O).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hO1)
  have hM_herm : M.IsHermitian := by
    have h2 : ((2 : ℂ) • O).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hO_pos.isHermitian.eq]
      simp
    exact h2.sub Matrix.isHermitian_one
  have hM_norm : ‖M‖ ≤ 1 := by
    refine opNorm_le_one_of_posSemidef_one_add_sub M hM_herm ?_ ?_
    · have : 1 + M = (2 : ℂ) • O := by simp [M]
      rw [this]
      exact hO_pos.smul (by norm_num)
    · have : 1 - M = (2 : ℂ) • (1 - O) := by
        ext a b; simp [M]; ring
      rw [this]
      exact h1O_pos.smul (by norm_num)
  have htr_eq : (M * A).trace = (2 : ℂ) * (O * A).trace := by
    simp only [M, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, hAtr, sub_zero, smul_eq_mul]
  have hbound : |(M * A).trace.re| ≤ A.traceNorm :=
    (Complex.abs_re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans
      ((Matrix.traceNorm_mul_le_opNorm_traceNorm M A).trans
        (by simpa using mul_le_mul_of_nonneg_right hM_norm (Matrix.traceNorm_nonneg A))))
  rw [htr_eq] at hbound
  have h2re : ((2 : ℂ) * (O * A).trace).re = 2 * (O * A).trace.re := by simp [Complex.mul_re]
  rw [h2re, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hbound
  linarith

/-- Proposition 3.1 (effect-observable case, `0 ≤ M ≤ 1`): querying `QStat_N` at
tolerance `τ` gives a valid `QStat` answer for the dominant eigenstate of `J(N)`
at tolerance `τ + 1 - ((4^n - 1) / 4^n) u(N)`. -/
theorem proposition31_effect_robustness (hn : 1 ≤ n) (N : CPTPMap (Reg n) (Reg n))
    (M : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (τ reply : ℝ) (hacc : accepts (channelChoi N) M τ reply) :
    accepts (dominantEigenstate (channelChoi N)) M
      (τ + (1 - (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * channelUnitarity N)) reply := by
  obtain ⟨hMH, hMN, hτ, herr⟩ := hacc
  obtain ⟨htd, hpurity⟩ := dominant_eigenstate_traceDist (channelChoi N)
  have hunit := (lemma32_unitarity_choi_purity_bounds hn N).2
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have h4sub : (0 : ℝ) < (4 : ℝ) ^ n - 1 := by
    have h4 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith [pow_one (4 : ℝ)]
  have hunit_le : (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * channelUnitarity N ≤
      ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re := by
    have hmul := mul_le_mul_of_nonneg_left hunit
      (div_nonneg (le_of_lt h4sub) (le_of_lt h4pos))
    have hcancel :
        (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) *
          (((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) *
            ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re) =
        ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re := by
      field_simp
    linarith
  have htr0 : ((channelChoi N).M.mat - (dominantEigenstate (channelChoi N)).M.mat).trace = 0 := by
    have h1 : (channelChoi N).M.mat.trace = 1 := by
      have hh := (channelChoi N).M.H
      have him : (channelChoi N).M.mat.trace.im = 0 := by
        have := congrArg Complex.im (Matrix.trace_conjTranspose (channelChoi N).M.mat)
        rw [hh.eq] at this
        simp only [RCLike.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext (channelChoi N).tr him
    have h2 : (dominantEigenstate (channelChoi N)).M.mat.trace = 1 := by
      have hh := (dominantEigenstate (channelChoi N)).M.H
      have him : (dominantEigenstate (channelChoi N)).M.mat.trace.im = 0 := by
        have := congrArg Complex.im
          (Matrix.trace_conjTranspose (dominantEigenstate (channelChoi N)).M.mat)
        rw [hh.eq] at this
        simp only [RCLike.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext (dominantEigenstate (channelChoi N)).tr him
    rw [Matrix.trace_sub, h1, h2, sub_self]
  have hdiff_bound :
      |(M * ((channelChoi N).M.mat - (dominantEigenstate (channelChoi N)).M.mat)).trace.re| ≤
        1 - (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * channelUnitarity N := by
    calc
      |(M * ((channelChoi N).M.mat - (dominantEigenstate (channelChoi N)).M.mat)).trace.re|
          ≤ traceDist (channelChoi N).M.mat (dominantEigenstate (channelChoi N)).M.mat :=
        abs_trace_effect_mul_traceless_le_half_traceNorm M _ hM0 hM1 htr0
      _ = 1 - (channelChoi N).M.H.eigenvalues (dominantEigenIndex (channelChoi N)) := htd
      _ ≤ 1 - ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re := by linarith
      _ ≤ 1 - (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * channelUnitarity N := by linarith
  have hgap_nonneg : 0 ≤ 1 - (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * channelUnitarity N :=
    (abs_nonneg _).trans hdiff_bound
  refine ⟨hMH, hMN, by linarith, ?_⟩
  have hsub :
      (M * (channelChoi N).M.mat).trace.re -
        (M * (dominantEigenstate (channelChoi N)).M.mat).trace.re =
      (M * ((channelChoi N).M.mat - (dominantEigenstate (channelChoi N)).M.mat)).trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have htri :
      |reply - (M * (dominantEigenstate (channelChoi N)).M.mat).trace.re| ≤
        |reply - (M * (channelChoi N).M.mat).trace.re| +
        |(M * (channelChoi N).M.mat).trace.re -
          (M * (dominantEigenstate (channelChoi N)).M.mat).trace.re| := by
    have := abs_add_le (reply - (M * (channelChoi N).M.mat).trace.re)
      ((M * (channelChoi N).M.mat).trace.re -
        (M * (dominantEigenstate (channelChoi N)).M.mat).trace.re)
    simpa [sub_add_sub_cancel] using this
  rw [hsub] at htri
  linarith

/-- Proposition 3.1 (general contraction case, `‖M‖ ≤ 1` in Eq. (53)):
because `max_{‖M‖ ≤ 1} |Tr(M(ρ - σ))| = ‖ρ - σ‖₁ = 2 ‖ρ - σ‖_tr`, the exact
tolerance shift for arbitrary contraction observables is
`2 * (1 - ((4^n - 1) / 4^n) u(N))`. -/
theorem proposition31_contraction_robustness (hn : 1 ≤ n) (N : CPTPMap (Reg n) (Reg n))
    (M : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ)
    (τ reply : ℝ) (hacc : accepts (channelChoi N) M τ reply) :
    accepts (dominantEigenstate (channelChoi N)) M
      (τ + 2 * (1 - (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * channelUnitarity N)) reply := by
  obtain ⟨hMH, hMN, hτ, herr⟩ := hacc
  obtain ⟨htd, hpurity⟩ := dominant_eigenstate_traceDist (channelChoi N)
  have hunit := (lemma32_unitarity_choi_purity_bounds hn N).2
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have h4sub : (0 : ℝ) < (4 : ℝ) ^ n - 1 := by
    have h4 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith [pow_one (4 : ℝ)]
  have hunit_le : (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * channelUnitarity N ≤
      ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re := by
    have hmul := mul_le_mul_of_nonneg_left hunit
      (div_nonneg (le_of_lt h4sub) (le_of_lt h4pos))
    have hcancel :
        (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) *
          (((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) *
            ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re) =
        ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re := by
      field_simp
    linarith
  have hdiff_bound :
      |(M * ((channelChoi N).M.mat - (dominantEigenstate (channelChoi N)).M.mat)).trace.re| ≤
        2 * (1 - (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * channelUnitarity N) := by
    have h1 :
        |(M * ((channelChoi N).M.mat - (dominantEigenstate (channelChoi N)).M.mat)).trace.re| ≤
          ((channelChoi N).M.mat - (dominantEigenstate (channelChoi N)).M.mat).traceNorm :=
      (Complex.abs_re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans
        ((Matrix.traceNorm_mul_le_opNorm_traceNorm M _).trans
          (by simpa using mul_le_mul_of_nonneg_right hMN (Matrix.traceNorm_nonneg _))))
    have h2 : ((channelChoi N).M.mat - (dominantEigenstate (channelChoi N)).M.mat).traceNorm =
        2 * traceDist (channelChoi N).M.mat (dominantEigenstate (channelChoi N)).M.mat := by
      unfold traceDist; ring
    rw [h2, htd] at h1
    linarith
  have hgap_nonneg : 0 ≤ 2 * (1 - (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * channelUnitarity N) :=
    (abs_nonneg _).trans hdiff_bound
  refine ⟨hMH, hMN, by linarith, ?_⟩
  have hsub :
      (M * (channelChoi N).M.mat).trace.re -
        (M * (dominantEigenstate (channelChoi N)).M.mat).trace.re =
      (M * ((channelChoi N).M.mat - (dominantEigenstate (channelChoi N)).M.mat)).trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have htri :
      |reply - (M * (dominantEigenstate (channelChoi N)).M.mat).trace.re| ≤
        |reply - (M * (channelChoi N).M.mat).trace.re| +
        |(M * (channelChoi N).M.mat).trace.re -
          (M * (dominantEigenstate (channelChoi N)).M.mat).trace.re| := by
    have := abs_add_le (reply - (M * (channelChoi N).M.mat).trace.re)
      ((M * (channelChoi N).M.mat).trace.re -
        (M * (dominantEigenstate (channelChoi N)).M.mat).trace.re)
    simpa [sub_add_sub_cancel] using this
  rw [hsub] at htri
  linarith

/-! ### Part 3: Lemma 2.1, Lemma A.2, and Lemma 3.4 (State tomography via QSQs) -/

/-- Lemma 2.1 (Eq. (2), upper bound): for any pure state `|ψ⟩⟨ψ|` and any density
matrix `σ`, `‖|ψ⟩⟨ψ| - σ‖_tr² ≤ ‖|ψ⟩⟨ψ| - σ‖₂²`. -/
theorem pure_traceDist_sq_le_hs_sq {I : Type*} [Fintype I] [DecidableEq I]
    (ψ : I → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (σ : MState I) :
    traceDist (pureStateOfVec ψ hψ).M.mat σ.M.mat ^ 2 ≤
      hsDistSq (pureStateOfVec ψ hψ).M.mat σ.M.mat := by
  let P : Matrix I I ℂ := (pureStateOfVec ψ hψ).M.mat
  let A : Matrix I I ℂ := P - σ.M.mat
  have hA : A.IsHermitian := (pureStateOfVec ψ hψ).M.H.sub σ.M.H
  have hσPos : σ.M.mat.PosSemidef := HermitianMat.zero_le_iff.mp σ.nonneg
  let ev : I → ℝ := hA.eigenvalues
  have htr0 : ∑ i, ev i = 0 := by
    have h1 := congrArg Complex.re hA.sum_eigenvalues_eq_trace
    have htrA : A.trace.re = 0 := by
      simp only [A, Matrix.trace_sub, Complex.sub_re]
      have hP : P.trace.re = 1 := (pureStateOfVec ψ hψ).tr
      have hσ : σ.M.mat.trace.re = 1 := σ.tr
      linarith
    simpa [ev, Complex.re_sum, Complex.ofReal_re] using h1.trans htrA
  have hAtMostOnePos :
      ∀ i j : I, 0 < ev i → 0 < ev j → i = j := by
    intro i j hi hj
    by_contra hij
    let vi : I → ℂ := fun k => (hA.eigenvectorBasis i).ofLp k
    let vj : I → ℂ := fun k => (hA.eigenvectorBasis j).ofLp k
    let α : ℂ := star ψ ⬝ᵥ vi
    let β : ℂ := star ψ ⬝ᵥ vj
    have hquad_pos (c₁ c₂ : ℂ) (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) :
        0 < (star (c₁ • vi + c₂ • vj) ⬝ᵥ (A *ᵥ (c₁ • vi + c₂ • vj))).re := by
      have hvi_eig : A *ᵥ vi = (ev i : ℂ) • vi := by
        simpa [vi, ev] using hA.mulVec_eigenvectorBasis i
      have hvj_eig : A *ᵥ vj = (ev j : ℂ) • vj := by
        simpa [vj, ev] using hA.mulVec_eigenvectorBasis j
      have hii : star vi ⬝ᵥ vi = 1 := by
        have h := hA.eigenvectorBasis.orthonormal.1 i
        have hre : (star vi ⬝ᵥ vi) = ((∑ k, ‖vi k‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        have hnorm : ∑ k, ‖vi k‖ ^ 2 = 1 := by
          have := congrArg (fun x : ℝ => x ^ 2) h
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            one_pow] at this
          exact this
        rw [hre, hnorm]; simp
      have hjj : star vj ⬝ᵥ vj = 1 := by
        have h := hA.eigenvectorBasis.orthonormal.1 j
        have hre : (star vj ⬝ᵥ vj) = ((∑ k, ‖vj k‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        have hnorm : ∑ k, ‖vj k‖ ^ 2 = 1 := by
          have := congrArg (fun x : ℝ => x ^ 2) h
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            one_pow] at this
          exact this
        rw [hre, hnorm]; simp
      have hij_dot : star vi ⬝ᵥ vj = 0 := by
        have h := hA.eigenvectorBasis.orthonormal.2 hij
        simpa [vi, vj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
      have hji_dot : star vj ⬝ᵥ vi = 0 := by
        have h := hA.eigenvectorBasis.orthonormal.2 (Ne.symm hij)
        simpa [vi, vj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
      have hAw : A *ᵥ (c₁ • vi + c₂ • vj) = (c₁ * (ev i : ℂ)) • vi + (c₂ * (ev j : ℂ)) • vj := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hvi_eig, hvj_eig,
          smul_smul, smul_smul]
      rw [hAw, star_add, star_smul, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        hii, hjj, hij_dot, hji_dot]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Complex.add_re]
      have hc1 : (star c₁ * (c₁ * (ev i : ℂ))).re = ‖c₁‖ ^ 2 * ev i := by
        rw [← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hc2 : (star c₂ * (c₂ * (ev j : ℂ))).re = ‖c₂‖ ^ 2 * ev j := by
        rw [← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hc1, hc2]
      rcases hne with h1 | h2
      · have h1p : 0 < ‖c₁‖ ^ 2 := by positivity
        nlinarith [sq_nonneg ‖c₂‖]
      · have h2p : 0 < ‖c₂‖ ^ 2 := by positivity
        nlinarith [sq_nonneg ‖c₁‖]
    have hquad_nonpos (w : I → ℂ) (horth : star ψ ⬝ᵥ w = 0) :
        (star w ⬝ᵥ (A *ᵥ w)).re ≤ 0 := by
      have hPw : P *ᵥ w = 0 := by
        funext k
        change (vecMulVec ψ (star ψ) *ᵥ w) k = 0
        simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
        have hfac : (∑ l, ψ k * star (ψ l) * w l) = ψ k * (star ψ ⬝ᵥ w) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hfac, horth, mul_zero]
      have hσnn : 0 ≤ (star w ⬝ᵥ (σ.M.mat *ᵥ w)).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσPos).2 w)).1
      simp only [A, Matrix.sub_mulVec, hPw, zero_sub, dotProduct_neg, Complex.neg_re]
      linarith
    by_cases hα : α = 0
    · have hp := hquad_pos (1 : ℂ) (0 : ℂ) (Or.inl one_ne_zero)
      have hnp := hquad_nonpos ((1 : ℂ) • vi + (0 : ℂ) • vj) (by simp [hα, α])
      exact not_lt_of_ge hnp hp
    · have hne : β ≠ 0 ∨ -α ≠ 0 := Or.inr (neg_ne_zero.mpr hα)
      have hp := hquad_pos β (-α) hne
      have horth : star ψ ⬝ᵥ (β • vi + (-α) • vj) = 0 := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
        change β * α + (-α) * β = 0
        ring
      have hnp := hquad_nonpos (β • vi + (-α) • vj) horth
      exact not_lt_of_ge hnp hp
  have hTN : A.traceNorm = ∑ i, |ev i| :=
    Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hA
  have hHS : hsDistSq P σ.M.mat = ∑ i, (ev i) ^ 2 := by
    change ((Aᴴ * A).trace).re = ∑ i, (ev i) ^ 2
    rw [hA.eq]
    exact trace_square_eq_sum_eigenvalues_sq A hA
  have hsum_pos_eq : (1 / 2 : ℝ) * ∑ i, |ev i| = ∑ i ∈ Finset.univ.filter (fun i => 0 < ev i), ev i := by
    have hsplit_abs :
        (∑ i, |ev i|) =
        (∑ i ∈ Finset.univ.filter (fun i => 0 < ev i), ev i) +
        (∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < ev i), -ev i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < ev i)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => abs_of_pos (Finset.mem_filter.mp hi).2
      · refine Finset.sum_congr rfl fun i hi =>
          abs_of_nonpos (le_of_not_gt (Finset.mem_filter.mp hi).2)
    have hsplit_zero :
        (∑ i ∈ Finset.univ.filter (fun i => 0 < ev i), ev i) +
        (∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < ev i), ev i) = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not, htr0]
    rw [hsplit_abs, Finset.sum_neg_distrib]
    linarith
  rw [traceDist, hTN, hsum_pos_eq, hHS]
  let S : Finset I := Finset.univ.filter (fun i => 0 < ev i)
  have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    hAtMostOnePos i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hsum_le : (∑ i ∈ S, ev i) ^ 2 ≤ ∑ i ∈ S, (ev i) ^ 2 := by
    by_cases hne : S.Nonempty
    · obtain ⟨i0, hi0⟩ := hne
      have hEq : S = {i0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi0, fun j hj =>
        hAtMostOnePos j i0 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi0).2⟩
      rw [hEq]; simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  exact hsum_le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    fun _ _ _ => sq_nonneg _)

/-- Lemma A.2 (Proposition 2 in Ref. [47]): for any density matrix `σ : MState I`,
its dominant eigenstate minimizes the trace distance to `σ` over all pure states. -/
theorem dominant_eigenstate_closest_pure {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (σ : MState I) (ψ : I → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    traceDist (dominantEigenstate σ).M.mat σ.M.mat ≤
      traceDist (pureStateOfVec ψ hψ).M.mat σ.M.mat := by
  let P : Matrix I I ℂ := (pureStateOfVec ψ hψ).M.mat
  have hP0 : 0 ≤ P := Matrix.nonneg_iff_posSemidef.mpr (HermitianMat.zero_le_iff.mp
    (pureStateOfVec ψ hψ).nonneg)
  have hP_proj : P * P = P := by
    change vecMulVec ψ (star ψ) * vecMulVec ψ (star ψ) = vecMulVec ψ (star ψ)
    rw [vecMulVec_mul_vecMulVec]
    have hdot : star ψ ⬝ᵥ ψ = 1 := by
      have hre : (star ψ ⬝ᵥ ψ).re = 1 := by
        have : (star ψ ⬝ᵥ ψ).re = ∑ i, ‖ψ i‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        rw [this, hψ]
      have him : (star ψ ⬝ᵥ ψ).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
      exact Complex.ext hre him
    rw [hdot, one_smul]
  have hP1 : P ≤ 1 := by
    rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
    have h1P_eq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      have hPH : Pᴴ = P := (pureStateOfVec ψ hψ).M.H.eq
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hP_proj]
      abel
    rw [← h1P_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have htr0 : (P - σ.M.mat).trace = 0 := by
    have h1 : P.trace = 1 := by
      have him : P.trace.im = 0 := by
        have := congrArg Complex.im (Matrix.trace_conjTranspose P)
        rw [(pureStateOfVec ψ hψ).M.H.eq] at this
        simp only [RCLike.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext (pureStateOfVec ψ hψ).tr him
    have h2 : σ.M.mat.trace = 1 := by
      have him : σ.M.mat.trace.im = 0 := by
        have := congrArg Complex.im (Matrix.trace_conjTranspose σ.M.mat)
        rw [σ.M.H.eq] at this
        simp only [RCLike.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext σ.tr him
    rw [Matrix.trace_sub, h1, h2, sub_self]
  have hlow : 1 - (P * σ.M.mat).trace.re ≤ traceDist P σ.M.mat := by
    have h1 := abs_trace_effect_mul_traceless_le_half_traceNorm P (P - σ.M.mat) hP0 hP1 htr0
    have hPtr : P.trace.re = 1 := (pureStateOfVec ψ hψ).tr
    have h2 : (P * (P - σ.M.mat)).trace.re = 1 - (P * σ.M.mat).trace.re := by
      rw [Matrix.mul_sub, hP_proj, Matrix.trace_sub, Complex.sub_re, hPtr]
    rw [h2] at h1
    exact (le_abs_self _).trans h1
  have hrayleigh : (P * σ.M.mat).trace.re ≤ σ.M.H.eigenvalues (dominantEigenIndex σ) := by
    let U : Matrix.unitaryGroup I ℂ := σ.M.H.eigenvectorUnitary
    let ev : I → ℝ := σ.M.H.eigenvalues
    let evMax : ℝ := ev (dominantEigenIndex σ)
    have hσ_spec : σ.M.mat = U.val * Matrix.diagonal (fun i : I => (ev i : ℂ)) * U.valᴴ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using σ.M.H.spectral_theorem
    have hU_mul' : U.val * U.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
    have hpos : ((evMax : ℂ) • 1 - σ.M.mat).PosSemidef := by
      have hdiag : (Matrix.diagonal (fun i : I => ((evMax - ev i : ℝ) : ℂ))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun i =>
          Complex.zero_le_real.mpr (sub_nonneg.mpr (dominantEigenIndex_spec σ i))
      have hEq : (evMax : ℂ) • 1 - σ.M.mat =
          U.val * Matrix.diagonal (fun i : I => ((evMax - ev i : ℝ) : ℂ)) * U.valᴴ := by
        rw [hσ_spec]
        calc
          (evMax : ℂ) • 1 - U.val * Matrix.diagonal (fun i : I => (ev i : ℂ)) * U.valᴴ
            = U.val * ((evMax : ℂ) • 1) * U.valᴴ -
                U.val * Matrix.diagonal (fun i : I => (ev i : ℂ)) * U.valᴴ := by
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul']
          _ = U.val * ((evMax : ℂ) • 1 - Matrix.diagonal (fun i : I => (ev i : ℂ))) * U.valᴴ := by
                rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          _ = U.val * Matrix.diagonal (fun i : I => ((evMax - ev i : ℝ) : ℂ)) * U.valᴴ := by
                congr 2
                ext a b
                simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
                  Matrix.diagonal_apply, smul_eq_mul]
                by_cases hab : a = b
                · subst hab; simp
                · simp [hab]
      rw [hEq]
      exact hdiag.mul_mul_conjTranspose_same U.val
    have hnn : 0 ≤ (star ψ ⬝ᵥ (((evMax : ℂ) • 1 - σ.M.mat) *ᵥ ψ)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos).2 ψ)).1
    have hquad : (star ψ ⬝ᵥ (σ.M.mat *ᵥ ψ)).re = (P * σ.M.mat).trace.re := by
      have htr : (P * σ.M.mat).trace = (σ.M.mat * P).trace := Matrix.trace_mul_comm _ _
      rw [htr]
      symm
      change (σ.M.mat * vecMulVec ψ (star ψ)).trace.re = _
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    have hv1 : (star ψ ⬝ᵥ ψ).re = 1 := by
      have : (star ψ ⬝ᵥ ψ).re = ∑ i, ‖ψ i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [this, hψ]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hv1, mul_one, hquad] at hnn
    linarith
  have hsymm : traceDist (dominantEigenstate σ).M.mat σ.M.mat =
      traceDist σ.M.mat (dominantEigenstate σ).M.mat := by
    unfold traceDist
    rw [← Matrix.traceNorm_neg, neg_sub]
  rw [hsymm, (dominant_eigenstate_traceDist σ).1]
  linarith

/-- Compactness of the set of density matrices yields a Hilbert–Schmidt closest
physical state `ρ̂ : MState (Reg n)` to any Hermitian estimate `Λ`. -/
theorem exists_closest_density_hs (Λ : Matrix (Reg n) (Reg n) ℂ) :
    ∃ ρhat : MState (Reg n), ∀ σ : MState (Reg n),
      hsDistSq ρhat.M.mat Λ ≤ hsDistSq σ.M.mat Λ := by
  let S : Set (Matrix (Reg n) (Reg n) ℂ) := {M | M.PosSemidef ∧ M.trace = 1}
  have hClosed : IsClosed S := by
    have hPosClosed : IsClosed {M : Matrix (Reg n) (Reg n) ℂ | M.PosSemidef} := by
      have hEq : {M : Matrix (Reg n) (Reg n) ℂ | M.PosSemidef} =
          {M | Mᴴ = M} ∩ ⋂ v : Reg n → ℂ, {M | 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re} := by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
        constructor
        · rintro ⟨hH, hQ⟩
          refine ⟨hH, fun v => (Complex.nonneg_iff.mp (hQ v)).1⟩
        · rintro ⟨hH, hQ⟩
          refine ⟨hH, fun v => Complex.nonneg_iff.mpr ⟨hQ v, ?_⟩⟩
          have hself : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
            have hstar_mul : star (M *ᵥ v) = star v ᵥ* M := by
              funext j
              simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum,
                star_mul']
              refine Finset.sum_congr rfl fun i _ => ?_
              have hji : star (M j i) = M i j := by
                have := congrFun (congrFun hH i) j
                simpa [Matrix.conjTranspose_apply] using this
              rw [hji, mul_comm]
            calc
              star (star v ⬝ᵥ (M *ᵥ v)) = v ⬝ᵥ star (M *ᵥ v) := by
                rw [star_dotProduct, star_star, dotProduct_comm]
              _ = v ⬝ᵥ (star v ᵥ* M) := by rw [hstar_mul]
              _ = (star v ᵥ* M) ⬝ᵥ v := dotProduct_comm _ _
              _ = star v ⬝ᵥ (M *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
          have him := congrArg Complex.im hself
          simp only [RCLike.star_def, Complex.conj_im] at him
          linarith
      rw [hEq]
      have hcontH : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => Mᴴ) := by
        let f : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] Matrix (Reg n) (Reg n) ℂ :=
          { toFun := Matrix.conjTranspose
            map_add' := fun A B => Matrix.conjTranspose_add A B
            map_smul' := fun r A => by
              ext i j
              simp [Matrix.conjTranspose_apply] }
        exact f.continuous_of_finiteDimensional
      refine IsClosed.inter (isClosed_eq hcontH continuous_id)
        (isClosed_iInter fun v => isClosed_le continuous_const ?_)
      have hcont : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => star v ⬝ᵥ (M *ᵥ v)) := by
        let g : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] ℂ :=
          { toFun := fun M => star v ⬝ᵥ (M *ᵥ v)
            map_add' := fun A B => by simp [Matrix.add_mulVec, dotProduct_add]
            map_smul' := fun r A => by
              simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Complex.real_smul,
                RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring }
        exact g.continuous_of_finiteDimensional
      exact Complex.continuous_re.comp hcont
    have hTrClosed : IsClosed {M : Matrix (Reg n) (Reg n) ℂ | M.trace = 1} := by
      let g : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] ℂ :=
        { toFun := Matrix.trace
          map_add' := Matrix.trace_add
          map_smul' := fun r A => by simp [Matrix.trace_smul, Complex.real_smul] }
      exact isClosed_eq g.continuous_of_finiteDimensional continuous_const
    exact hPosClosed.inter hTrClosed
  have hSub : S ⊆ Metric.closedBall (0 : Matrix (Reg n) (Reg n) ℂ) 1 := by
    intro M ⟨hPos, hTr⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine opNorm_le_one_of_posSemidef_one_add_sub M hPos.isHermitian ?_ ?_
    · exact Matrix.PosSemidef.one.add hPos
    · have hle (i : Reg n) : hPos.isHermitian.eigenvalues i ≤ 1 := by
        have hsum : ∑ j, hPos.isHermitian.eigenvalues j = 1 := by
          have := congrArg Complex.re hPos.isHermitian.sum_eigenvalues_eq_trace
          rw [hTr, Complex.one_re] at this
          simpa [Complex.re_sum, Complex.ofReal_re] using this
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => hPos.eigenvalues_nonneg j) (Finset.mem_univ i)
      let U : Matrix.unitaryGroup (Reg n) ℂ := hPos.isHermitian.eigenvectorUnitary
      have hM_spec : M = U.val * Matrix.diagonal (fun i => (hPos.isHermitian.eigenvalues i : ℂ)) * U.valᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
          using hPos.isHermitian.spectral_theorem
      have hU' : U.val * U.valᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
      have hEq : 1 - M =
          U.val * Matrix.diagonal (fun i => ((1 - hPos.isHermitian.eigenvalues i : ℝ) : ℂ)) * U.valᴴ := by
        conv_lhs => rw [hM_spec]
        calc
          1 - U.val * Matrix.diagonal (fun i => (hPos.isHermitian.eigenvalues i : ℂ)) * U.valᴴ
            = U.val * 1 * U.valᴴ -
                U.val * Matrix.diagonal (fun i => (hPos.isHermitian.eigenvalues i : ℂ)) * U.valᴴ := by
                rw [Matrix.mul_one, hU']
          _ = U.val * (1 - Matrix.diagonal (fun i => (hPos.isHermitian.eigenvalues i : ℂ))) * U.valᴴ := by
                rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          _ = U.val * Matrix.diagonal (fun i => ((1 - hPos.isHermitian.eigenvalues i : ℝ) : ℂ)) * U.valᴴ := by
                congr 2
                ext a b
                simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
                by_cases hab : a = b
                · subst hab; simp
                · simp [hab]
      rw [hEq]
      exact (Matrix.posSemidef_diagonal_iff.mpr fun i =>
        Complex.zero_le_real.mpr (sub_nonneg.mpr (hle i))).mul_mul_conjTranspose_same U.val
  have hCompact : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hClosed hSub
  have hNonempty : S.Nonempty := ⟨(maxMixedState n).M.mat,
    HermitianMat.zero_le_iff.mp (maxMixedState n).nonneg, by
      have him : (maxMixedState n).M.mat.trace.im = 0 := by
        have := congrArg Complex.im (Matrix.trace_conjTranspose (maxMixedState n).M.mat)
        rw [(maxMixedState n).M.H.eq] at this
        simp only [RCLike.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext (maxMixedState n).tr him⟩
  have hCont : ContinuousOn (fun M : Matrix (Reg n) (Reg n) ℂ => hsDistSq M Λ) S := by
    have hcontH : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => Mᴴ) := by
      let f : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] Matrix (Reg n) (Reg n) ℂ :=
        { toFun := Matrix.conjTranspose
          map_add' := fun A B => Matrix.conjTranspose_add A B
          map_smul' := fun r A => by ext i j; simp [Matrix.conjTranspose_apply] }
      exact f.continuous_of_finiteDimensional
    have hcontTr : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => M.trace) := by
      let g : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] ℂ :=
        { toFun := Matrix.trace
          map_add' := Matrix.trace_add
          map_smul' := fun r A => by simp [Matrix.trace_smul, Complex.real_smul] }
      exact g.continuous_of_finiteDimensional
    have hcontSub : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => M - Λ) :=
      continuous_id.sub continuous_const
    have hcontMul : Continuous (fun M : Matrix (Reg n) (Reg n) ℂ => (M - Λ)ᴴ * (M - Λ)) :=
      (hcontH.comp hcontSub).mul hcontSub
    exact (Complex.continuous_re.comp (hcontTr.comp hcontMul)).continuousOn
  obtain ⟨M0, ⟨hM0Pos, hM0Tr⟩, hMin⟩ := hCompact.exists_isMinOn hNonempty hCont
  refine ⟨stateOfMatrix M0 hM0Pos hM0Tr, fun σ => ?_⟩
  have hσMem : σ.M.mat ∈ S := ⟨HermitianMat.zero_le_iff.mp σ.nonneg, by
    have him : σ.M.mat.trace.im = 0 := by
      have := congrArg Complex.im (Matrix.trace_conjTranspose σ.M.mat)
      rw [σ.M.H.eq] at this
      simp only [RCLike.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext σ.tr him⟩
  exact hMin hσMem

/-- Raw Pauli-tomography Hermitian estimate `Λ = 2⁻ⁿ (I + ∑_{P ≠ I} x_P P)` (Eq. (85)). -/
noncomputable def pauliTomographyMatrix (x : (Fin n → Fin 4) → ℝ) :
    Matrix (Reg n) (Reg n) ℂ :=
  ((1 / 2 : ℂ) ^ n) •
    (1 + ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin 4 => p ≠ identityPauliLabel n),
      (x p : ℂ) • pauliWord p)

/-- Eq. (87): the squared Hilbert–Schmidt error between `ρ` and `pauliTomographyMatrix x`
equals `2⁻ⁿ ∑_{P ≠ I} (Tr(P ρ) - x_P)² ≤ ((4^n - 1) / 2^n) τ² ≤ 2^n τ²`. -/
theorem pauliTomographyMatrix_hsDistSq_le (ρ : MState (Reg n)) (x : (Fin n → Fin 4) → ℝ)
    (τ : ℝ) (_hτ : 0 ≤ τ)
    (hacc : ∀ p : Fin n → Fin 4, p ≠ identityPauliLabel n →
      acceptsState ρ (pauliWord p) τ (x p)) :
    hsDistSq ρ.M.mat (pauliTomographyMatrix x) ≤ (2 : ℝ) ^ n * τ ^ 2 := by
  have hΛH : (pauliTomographyMatrix x).IsHermitian := by
    unfold pauliTomographyMatrix
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
    have hpow : star ((1 / 2 : ℂ) ^ n) = (1 / 2 : ℂ) ^ n := by simp
    rw [hpow]
    congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, word_adjoint]
  let D : Matrix (Reg n) (Reg n) ℂ := ρ.M.mat - pauliTomographyMatrix x
  have hDH : D.IsHermitian := ρ.M.H.sub hΛH
  have htr_D_id : (pauliWord (identityPauliLabel n) * D).trace.re = 0 := by
    rw [pauliWord_identity, Matrix.one_mul]
    have htr_Λ : (pauliTomographyMatrix x).trace = 1 := by
      unfold pauliTomographyMatrix
      rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_sum]
      have hzero :
          (∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin 4 => p ≠ identityPauliLabel n),
            ((x p : ℂ) • pauliWord p).trace) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Matrix.trace_smul, smul_eq_mul]
        have hne : p ≠ identityPauliLabel n := (Finset.mem_filter.mp hp).2
        have htp : (pauliWord p).trace = 0 := by
          simpa [pauliWord_identity, hne] using pauli_word_trace_mul p (identityPauliLabel n)
        rw [htp, mul_zero]
      rw [hzero, add_zero, smul_eq_mul]
      simp [one_div, inv_pow]
    have hρtr : ρ.M.mat.trace.re = 1 := ρ.tr
    simp only [D, Matrix.trace_sub, htr_Λ, Complex.sub_re, Complex.one_re, hρtr, sub_self]
  have htr_D_ne (p : Fin n → Fin 4) (hp : p ≠ identityPauliLabel n) :
      (pauliWord p * D).trace.re = (pauliWord p * ρ.M.mat).trace.re - x p := by
    have htr_pΛ : (pauliWord p * pauliTomographyMatrix x).trace = (x p : ℂ) := by
      unfold pauliTomographyMatrix
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add,
        Matrix.mul_sum, Matrix.trace_sum]
      have hp0 : (pauliWord p).trace = 0 := by
        simpa [pauliWord_identity, hp] using pauli_word_trace_mul p (identityPauliLabel n)
      rw [hp0, zero_add]
      rw [Finset.sum_eq_single p]
      · rw [Matrix.mul_smul, Matrix.trace_smul, pauli_word_trace_mul, ite_eq_left rfl,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm ((1 / 2 : ℂ) ^ n), mul_assoc]
        have hc : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
          rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
        rw [hc, mul_one]
      · intro q _ hqp
        rw [Matrix.mul_smul, Matrix.trace_smul, pauli_word_trace_mul, ite_eq_right (Ne.symm hqp),
          smul_zero]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)).elim
    simp only [D, Matrix.mul_sub, Matrix.trace_sub, htr_pΛ, Complex.sub_re, Complex.ofReal_re]
  have hparseval := sum_sq_pauli_overlaps D hDH
  have hhs : hsDistSq ρ.M.mat (pauliTomographyMatrix x) = (D * D).trace.re := by
    unfold hsDistSq
    change ((Dᴴ * D).trace).re = (D * D).trace.re
    rw [hDH.eq]
  rw [hhs]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_le :
      (∑ p : Fin n → Fin 4, (pauliWord p * D).trace.re ^ 2) ≤ (4 : ℝ) ^ n * τ ^ 2 := by
    have hterm (p : Fin n → Fin 4) : (pauliWord p * D).trace.re ^ 2 ≤ τ ^ 2 := by
      by_cases hp : p = identityPauliLabel n
      · subst hp; rw [htr_D_id, zero_pow (by decide)]; exact sq_nonneg τ
      · rw [htr_D_ne p hp]
        have herr := (hacc p hp).2.2.2
        rw [abs_sub_comm] at herr
        have hsq : |(pauliWord p * ρ.M.mat).trace.re - x p| ^ 2 ≤ τ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) herr 2
        rwa [sq_abs] at hsq
    calc
      (∑ p : Fin n → Fin 4, (pauliWord p * D).trace.re ^ 2)
          ≤ ∑ _p : Fin n → Fin 4, τ ^ 2 := Finset.sum_le_sum fun p _ => hterm p
      _ = (4 : ℝ) ^ n * τ ^ 2 := by simp
  have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  nlinarith [hparseval, hsum_le, h4eq]

/-- Lemma 3.4, Part 1 (Eq. (82)): using `4^n - 1` Pauli QSQ queries at tolerance
`τ = √ε / (2 · 2^{n/2})` (which satisfies `τ ≥ (1 / 2) √ε · 2^{-n}`), the closest
density matrix `ρ̂ : MState (Reg n)` to `pauliTomographyMatrix x` satisfies
`‖ρ - ρ̂‖₂² ≤ ε`. -/
theorem state_tomography_qsq (ρ : MState (Reg n)) (x : (Fin n → Fin 4) → ℝ)
    (ε τ : ℝ) (_hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hτ_le : 4 * (2 : ℝ) ^ n * τ ^ 2 ≤ ε)
    (hacc : ∀ p : Fin n → Fin 4, p ≠ identityPauliLabel n →
      acceptsState ρ (pauliWord p) τ (x p)) :
    ∃ ρhat : MState (Reg n), hsDistSq ρ.M.mat ρhat.M.mat ≤ ε := by
  obtain ⟨ρhat, hMin⟩ := exists_closest_density_hs (pauliTomographyMatrix x)
  refine ⟨ρhat, ?_⟩
  have hΛ := pauliTomographyMatrix_hsDistSq_le ρ x τ hτ hacc
  have hmin_ρ : hsDistSq ρhat.M.mat (pauliTomographyMatrix x) ≤
      hsDistSq ρ.M.mat (pauliTomographyMatrix x) := hMin ρ
  have htri :
      hsDistSq ρ.M.mat ρhat.M.mat ≤
        2 * hsDistSq ρ.M.mat (pauliTomographyMatrix x) +
        2 * hsDistSq ρhat.M.mat (pauliTomographyMatrix x) := by
    let A := ρ.M.mat - pauliTomographyMatrix x
    let B := ρhat.M.mat - pauliTomographyMatrix x
    have hdiff : ρ.M.mat - ρhat.M.mat = A - B := by simp [A, B]
    have hnn : 0 ≤ (((A + B)ᴴ * (A + B)).trace).re := by
      have hpos := Matrix.posSemidef_conjTranspose_mul_self (A + B)
      have h := congrArg Complex.re hpos.isHermitian.sum_eigenvalues_eq_trace
      rw [← h]
      simpa [Complex.re_sum] using
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hpos.eigenvalues_nonneg i
    have hpara :
        (((A - B)ᴴ * (A - B)).trace).re + (((A + B)ᴴ * (A + B)).trace).re =
        2 * ((Aᴴ * A).trace).re + 2 * ((Bᴴ * B).trace).re := by
      have hmat :
          (A - B)ᴴ * (A - B) + (A + B)ᴴ * (A + B) = (2 : ℂ) • (Aᴴ * A) + (2 : ℂ) • (Bᴴ * B) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have htr := congrArg (fun M => M.trace.re) hmat
      simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul] at htr
      have h2re (z : ℂ) : ((2 : ℂ) * z).re = 2 * z.re := by simp [Complex.mul_re]
      simp only [h2re] at htr
      exact htr
    change (((ρ.M.mat - ρhat.M.mat)ᴴ * (ρ.M.mat - ρhat.M.mat)).trace).re ≤ _
    rw [hdiff]
    change (((A - B)ᴴ * (A - B)).trace).re ≤ 2 * ((Aᴴ * A).trace).re + 2 * ((Bᴴ * B).trace).re
    linarith
  linarith

/-- Lemma 3.4, Part 2 (Eq. (83)): when `ρ = |ψ⟩⟨ψ|` is pure, querying all `4^n - 1`
non-identity Pauli strings at tolerance `τ` with `16 · 2^n τ² ≤ ε` (e.g.
`τ = √ε / (4 · 2^{n/2}) ≥ (1 / 4) √ε · 2^{-n}`) and taking the dominant eigenstate
of the closest density matrix recovers a pure state `|ψ̂⟩⟨ψ̂|` with
`‖|ψ̂⟩⟨ψ̂| - |ψ⟩⟨ψ|‖_tr² ≤ ε`. -/
theorem pure_state_tomography_qsq (ψ : Reg n → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (x : (Fin n → Fin 4) → ℝ) (ε τ : ℝ) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hτ_le : 16 * (2 : ℝ) ^ n * τ ^ 2 ≤ ε)
    (hacc : ∀ p : Fin n → Fin 4, p ≠ identityPauliLabel n →
      acceptsState (pureStateOfVec ψ hψ) (pauliWord p) τ (x p)) :
    ∃ ψhat : MState (Reg n),
      (∃ v : Reg n → ℂ, ∃ hv : ∑ i, ‖v i‖ ^ 2 = 1, ψhat = pureStateOfVec v hv) ∧
      traceDist (pureStateOfVec ψ hψ).M.mat ψhat.M.mat ^ 2 ≤ ε := by
  obtain ⟨ρhat, hρhat⟩ := state_tomography_qsq (pureStateOfVec ψ hψ) x (ε / 4) τ
    (by linarith) hτ (by linarith) hacc
  let ψhat : MState (Reg n) := dominantEigenstate ρhat
  have hpure : ∃ v : Reg n → ℂ, ∃ hv : ∑ i, ‖v i‖ ^ 2 = 1, ψhat = pureStateOfVec v hv :=
    ⟨fun k => (ρhat.M.H.eigenvectorBasis (dominantEigenIndex ρhat)).ofLp k, _, rfl⟩
  refine ⟨ψhat, hpure, ?_⟩
  have htri :
      traceDist (pureStateOfVec ψ hψ).M.mat ψhat.M.mat ≤
        traceDist (pureStateOfVec ψ hψ).M.mat ρhat.M.mat +
        traceDist ψhat.M.mat ρhat.M.mat := by
    unfold traceDist
    have hsub : (pureStateOfVec ψ hψ).M.mat - ψhat.M.mat =
        ((pureStateOfVec ψ hψ).M.mat - ρhat.M.mat) + (ρhat.M.mat - ψhat.M.mat) := by abel
    have hadd := Matrix.traceNorm_add_le
      ((pureStateOfVec ψ hψ).M.mat - ρhat.M.mat) (ρhat.M.mat - ψhat.M.mat)
    have hneg : (ρhat.M.mat - ψhat.M.mat).traceNorm = (ψhat.M.mat - ρhat.M.mat).traceNorm := by
      rw [← Matrix.traceNorm_neg, neg_sub]
    rw [hsub]
    linarith
  have hopt : traceDist ψhat.M.mat ρhat.M.mat ≤ traceDist (pureStateOfVec ψ hψ).M.mat ρhat.M.mat :=
    dominant_eigenstate_closest_pure ρhat ψ hψ
  have htd_nonneg : 0 ≤ traceDist (pureStateOfVec ψ hψ).M.mat ψhat.M.mat := by
    unfold traceDist
    exact mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)
  have h21 : traceDist (pureStateOfVec ψ hψ).M.mat ρhat.M.mat ^ 2 ≤
      hsDistSq (pureStateOfVec ψ hψ).M.mat ρhat.M.mat :=
    pure_traceDist_sq_le_hs_sq ψ hψ ρhat
  have hle : traceDist (pureStateOfVec ψ hψ).M.mat ψhat.M.mat ≤
      2 * traceDist (pureStateOfVec ψ hψ).M.mat ρhat.M.mat := by linarith
  have hsq : traceDist (pureStateOfVec ψ hψ).M.mat ψhat.M.mat ^ 2 ≤
      4 * traceDist (pureStateOfVec ψ hψ).M.mat ρhat.M.mat ^ 2 := by
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (Matrix.traceNorm_nonneg ((pureStateOfVec ψ hψ).M.mat - ρhat.M.mat)))]
  linarith

end QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

