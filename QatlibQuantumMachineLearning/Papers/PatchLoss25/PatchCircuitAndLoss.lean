module

public import QatlibQuantumMachineLearning.Papers.PatchLoss25.PatchHessian
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Eight-qubit patch circuit, Pauli-X/Z readout, and scaled softmax cross-entropy loss

Formalizes claim `c006` of Kawase (arXiv:2504.19239v2, §3.1, Appendix A, and Fig. A1,
pp. 7 and 16–17) and connects it directly to `PatchHessian.lean`:
- Explicit 8-qubit hardware-efficient ansatz with periodic CZ ring (`czRing8`),
  entangling blocks `V1`, final block `V2`, data-encoding blocks `W` (64 features across
  two blocks of two 6-layer rotation sequences), and full depth-`d` circuit `patchCircuit d`
  parametrized by `TrainSlot d` (`48 d + 128` angles) and `14 × 14` shared image biases.
- Unitarity (`patchCircuit_unitary`) and `C^∞` smoothness (`patchReadout_contDiff`) of
  the 10-class readout `{X_0, ..., X_4, Z_0, ..., Z_4}` (`|y_k| ≤ 1`).
- Scaled softmax cross-entropy loss `scaledCrossEntropyLoss 100 label` (`c = 100`), its
  exact gradient `c * (p - e_label)`, exact positive-semidefinite Hessian
  `c² * (diag(p) - p pᵀ)`, explicit operator-norm bounds (`‖∇ L‖ ≤ 2 c`, `‖∇² L‖ ≤ 2 c²`),
  and end-to-end instantiation of `patch_gradient`, `patch_hessian`,
  `independent_patch_hessian`, and `patch_hessian_bound` for the full distributed QNN.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.PatchLoss25

open Matrix Finset
open Qatlib.Foundations.PureStateMath

/-! ## Elementary single-qubit rotations and periodic 8-qubit CZ ring -/

/-- Single-qubit `X`-rotation `R_x(θ) = exp(-i (θ/2) X)` indexed by `Bool`. -/
def rxGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -Complex.I * (Real.sin (θ / 2) : ℂ)
    | true,  false => -Complex.I * (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

/-- Single-qubit `Y`-rotation `R_y(θ) = exp(-i (θ/2) Y)` indexed by `Bool`. -/
def ryGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

/-- `rxGate θ` is unitary for every real angle `θ`. -/
theorem rxGate_unitary (θ : ℝ) : rxGate θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext a b
  cases a <;> cases b <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rxGate, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.conj_ofReal, Complex.conj_I]
  · linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- `ryGate θ` is unitary for every real angle `θ`. -/
theorem ryGate_unitary (θ : ℝ) : ryGate θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext a b
  cases a <;> cases b <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, ryGate, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.conj_ofReal]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-- Parallel layer of single-qubit gates across 8 qubits (`Reg 8`). -/
def productLayer8 (U : Fin 8 → Matrix Bool Bool ℂ) : Matrix (Reg 8) (Reg 8) ℂ :=
  Matrix.of fun y z => ∏ k : Fin 8, U k (y k) (z k)

/-- A parallel layer of 8 single-qubit unitaries is unitary on `Reg 8`. -/
theorem productLayer8_unitary {U : Fin 8 → Matrix Bool Bool ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup Bool ℂ) :
    productLayer8 U ∈ Matrix.unitaryGroup (Reg 8) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productLayer8, Matrix.of_apply,
    Matrix.one_apply, star_prod]
  have hprod :
      ∑ z : Reg 8, (∏ k : Fin 8, U k (x k) (z k)) * (∏ k : Fin 8, star (U k (y k) (z k))) =
        ∏ k : Fin 8, ∑ b : Bool, U k (x k) b * star (U k (y k) b) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun k b => U k (x k) b * star (U k (y k) b))).symm
  rw [hprod]
  have hsite (k : Fin 8) :
      ∑ b : Bool, U k (x k) b * star (U k (y k) b) = if x k = y k then (1 : ℂ) else 0 := by
    have hk := Matrix.mem_unitaryGroup_iff.mp (hU k)
    have hxy := congrFun (congrFun hk (x k)) (y k)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hxy
  simp_rw [hsite]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    have hex : ∃ k : Fin 8, x k ≠ y k := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨k0, hk0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k0) (ite_eq_right hk0)

/-- Parallel 8-qubit `R_x` rotation layer. -/
def rxLayer8 (θ : Fin 8 → ℝ) : Matrix (Reg 8) (Reg 8) ℂ :=
  productLayer8 fun k => rxGate (θ k)

/-- Parallel 8-qubit `R_y` rotation layer. -/
def ryLayer8 (θ : Fin 8 → ℝ) : Matrix (Reg 8) (Reg 8) ℂ :=
  productLayer8 fun k => ryGate (θ k)

/-- Periodic nearest-neighbor CZ ring on 8 qubits (`CZ(k, (k + 1) mod 8)` for `k : Fin 8`,
Appendix A, Fig. A1): diagonal gate flipping phase on every adjacent `(1, 1)` pair. -/
def czRing8 : Matrix (Reg 8) (Reg 8) ℂ :=
  Matrix.diagonal fun z =>
    ∏ k : Fin 8, if z k = true ∧ z ⟨(k.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = true
                 then (-1 : ℂ) else 1

/-- The periodic 8-qubit CZ ring is unitary. -/
theorem czRing8_unitary : czRing8 ∈ Matrix.unitaryGroup (Reg 8) ℂ := by
  refine diagonal_mem_unitaryGroup _ fun z => ?_
  rw [norm_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  split_ifs <;> simp

/-! ## Appendix A / Figure A1 blocks `V1`, `V2`, `W`, and depth-`d` patch ansatz -/

/-- Appendix A entangling block `V_1(θ_x, θ_y)` = periodic CZ ring after `R_y` and `R_x` layers. -/
def v1Block (θx θy : Fin 8 → ℝ) : Matrix (Reg 8) (Reg 8) ℂ :=
  czRing8 * ryLayer8 θy * rxLayer8 θx

/-- Appendix A final block `V_2(θ_x, θ_y)` omitting the trailing CZ ring. -/
def v2Block (θx θy : Fin 8 → ℝ) : Matrix (Reg 8) (Reg 8) ℂ :=
  ryLayer8 θy * rxLayer8 θx

/-- One 6-layer rotation sequence inside a Figure A1(b) data-encoding block `W`:
`R_x(φ_3) · R_y(x_1) · R_x(φ_2) · R_y(φ_1) · R_x(x_0) · R_y(φ_0)`. -/
def wRotationSeq (φ : Fin 4 → Fin 8 → ℝ) (x : Fin 2 → Fin 8 → ℝ) :
    Matrix (Reg 8) (Reg 8) ℂ :=
  rxLayer8 (φ 3) * ryLayer8 (x 1) * rxLayer8 (φ 2) *
    ryLayer8 (φ 1) * rxLayer8 (x 0) * ryLayer8 (φ 0)

/-- Appendix A / Fig. A1(b) data-encoding block `W`: two consecutive 6-layer rotation sequences
followed by the periodic 8-qubit CZ ring (`64` trainable angles and `32` data positions). -/
def wBlock (φ : Fin 2 → Fin 4 → Fin 8 → ℝ) (x : Fin 2 → Fin 2 → Fin 8 → ℝ) :
    Matrix (Reg 8) (Reg 8) ℂ :=
  czRing8 * wRotationSeq (φ 1) (x 1) * wRotationSeq (φ 0) (x 0)

/-- Product of `m` consecutive `V_1` blocks indexed from `offset` inside `Fin (3 * d - 1)`. -/
def v1Stack {d : ℕ} (Φ : TrainSlot d → ℝ) (offset : ℕ) : (m : ℕ) → Matrix (Reg 8) (Reg 8) ℂ
  | 0 => 1
  | m + 1 =>
    if h : offset + m < 3 * d - 1 then
      v1Block (fun q => Φ (Sum.inl (Sum.inl (⟨offset + m, h⟩, 0, q))))
        (fun q => Φ (Sum.inl (Sum.inl (⟨offset + m, h⟩, 1, q)))) * v1Stack Φ offset m
    else
      v1Stack Φ offset m

/-- Full Appendix A / Figure A1 depth-`d` 8-qubit patch ansatz acting on `Reg 8`:
`d` blocks of `V_1` → `W` block 0 → `d` blocks of `V_1` → `W` block 1 →
`(d - 1)` blocks of `V_1` → final `V_2` block. -/
def patchCircuit (d : ℕ) (x : Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ)
    (Φ : TrainSlot d → ℝ) : Matrix (Reg 8) (Reg 8) ℂ :=
  let v2 := v2Block
    (fun q => Φ (Sum.inl (Sum.inr (0, q))))
    (fun q => Φ (Sum.inl (Sum.inr (1, q))))
  let w0 := wBlock (fun rep layer q => Φ (Sum.inr (0, rep, layer, q))) (x 0)
  let w1 := wBlock (fun rep layer q => Φ (Sum.inr (1, rep, layer, q))) (x 1)
  v2 * v1Stack Φ (2 * d) (d - 1) * w1 * v1Stack Φ d d * w0 * v1Stack Φ 0 d

/-- Every `v1Block` is unitary. -/
theorem v1Block_unitary (θx θy : Fin 8 → ℝ) :
    v1Block θx θy ∈ Matrix.unitaryGroup (Reg 8) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ czRing8_unitary (productLayer8_unitary fun k => ryGate_unitary (θy k)))
    (productLayer8_unitary fun k => rxGate_unitary (θx k))

/-- Every `v2Block` is unitary. -/
theorem v2Block_unitary (θx θy : Fin 8 → ℝ) :
    v2Block θx θy ∈ Matrix.unitaryGroup (Reg 8) ℂ :=
  Submonoid.mul_mem _
    (productLayer8_unitary fun k => ryGate_unitary (θy k))
    (productLayer8_unitary fun k => rxGate_unitary (θx k))

/-- Every data-encoding block `wBlock` is unitary. -/
theorem wBlock_unitary (φ : Fin 2 → Fin 4 → Fin 8 → ℝ) (x : Fin 2 → Fin 2 → Fin 8 → ℝ) :
    wBlock φ x ∈ Matrix.unitaryGroup (Reg 8) ℂ := by
  have hseq (r : Fin 2) : wRotationSeq (φ r) (x r) ∈ Matrix.unitaryGroup (Reg 8) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (Submonoid.mul_mem _
            (Submonoid.mul_mem _
              (productLayer8_unitary fun k => rxGate_unitary _)
              (productLayer8_unitary fun k => ryGate_unitary _))
            (productLayer8_unitary fun k => rxGate_unitary _))
          (productLayer8_unitary fun k => ryGate_unitary _))
        (productLayer8_unitary fun k => rxGate_unitary _))
      (productLayer8_unitary fun k => ryGate_unitary _)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ czRing8_unitary (hseq 1)) (hseq 0)

/-- The full depth-`d` Figure A1 8-qubit patch circuit is unitary for all parameters and inputs. -/
theorem patchCircuit_unitary (d : ℕ) (x : Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ)
    (Φ : TrainSlot d → ℝ) :
    patchCircuit d x Φ ∈ Matrix.unitaryGroup (Reg 8) ℂ := by
  have hstack (offset m : ℕ) : v1Stack Φ offset m ∈ Matrix.unitaryGroup (Reg 8) ℂ := by
    induction m with
    | zero => exact Submonoid.one_mem _
    | succ m ih =>
      unfold v1Stack
      split_ifs
      · exact Submonoid.mul_mem _ (v1Block_unitary _ _) ih
      · exact ih
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (Submonoid.mul_mem _ (v2Block_unitary _ _) (hstack (2 * d) (d - 1)))
          (wBlock_unitary _ _))
        (hstack d d))
      (wBlock_unitary _ _))
    (hstack 0 d)

/-! ## Section 3.1 ten-observable readout `{X_0, ..., X_4, Z_0, ..., Z_4}` -/

/-- Single-qubit Pauli-`X` operator on qubit `q : Fin 8` of `Reg 8`. -/
def pauliXSite8 (q : Fin 8) : Matrix (Reg 8) (Reg 8) ℂ :=
  permMatrix fun z => Function.update z q (!z q)

/-- Single-qubit Pauli-`Z` operator on qubit `q : Fin 8` of `Reg 8`. -/
def pauliZSite8 (q : Fin 8) : Matrix (Reg 8) (Reg 8) ℂ :=
  Matrix.diagonal fun z => if z q then (-1 : ℂ) else 1

/-- The ten §3.1 readout observables `{O_0, ..., O_9} = {X_0, ..., X_4, Z_0, ..., Z_4}`. -/
def readoutObs (k : Fin 10) : Matrix (Reg 8) (Reg 8) ℂ :=
  if hk : k.val < 5 then
    pauliXSite8 ⟨k.val, by omega⟩
  else
    pauliZSite8 ⟨k.val - 5, by omega⟩

/-- Every §3.1 readout observable `O_k` is Hermitian and involutive (`O_k² = I`). -/
theorem readoutObs_isHermitian_and_sq_one (k : Fin 10) :
    (readoutObs k).IsHermitian ∧ readoutObs k * readoutObs k = 1 := by
  unfold readoutObs
  split_ifs with hk
  · have hinv : Function.Involutive (fun z : Reg 8 => Function.update z ⟨k.val, by omega⟩ (!z ⟨k.val, by omega⟩)) := by
      intro z; funext q
      by_cases hq : q = ⟨k.val, by omega⟩
      · subst hq; simp
      · simp [Function.update_of_ne hq]
    exact ⟨permMatrix_conjTranspose hinv, permMatrix_mul_self hinv⟩
  · constructor
    · change (pauliZSite8 _ )ᴴ = pauliZSite8 _
      ext x y
      simp only [pauliZSite8, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; split_ifs <;> simp
      · simp [hxy, Ne.symm hxy]
    · ext x y
      simp only [pauliZSite8, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; split_ifs <;> simp
      · simp [hxy]

/-- Prepared 8-qubit state `|ψ_p(Φ, x)⟩ = U(Φ, x) |0^8⟩` for a single patch. -/
def patchState (d : ℕ) (x : Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ)
    (Φ : TrainSlot d → ℝ) : QState (Reg 8) :=
  ApplyGate (patchCircuit d x Φ) (Ket (ZeroStr 8))

/-- Single-patch 10-dimensional readout vector `y_p(Φ, x)_k = Re ⟨ψ_p| O_k |ψ_p⟩` (§3.1). -/
def patchReadout (d : ℕ) (x : Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ)
    (Φ : TrainSlot d → ℝ) : Fin 10 → ℝ :=
  fun k => (Inner (patchState d x Φ) (ApplyGate (readoutObs k) (patchState d x Φ))).re

/-- Every component of `patchReadout` lies in `[-1, 1]` (since `|ψ_p⟩` is normalized
and `O_k` is Hermitian involutive). -/
theorem patchReadout_abs_le_one (d : ℕ) (x : Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ)
    (Φ : TrainSlot d → ℝ) (k : Fin 10) :
    |patchReadout d x Φ k| ≤ 1 := by
  have hnorm : Normalized (patchState d x Φ) :=
    normalized_applyGate (patchCircuit_unitary d x Φ) (normalized_ket (ZeroStr 8))
  have ⟨hH, hsq⟩ := readoutObs_isHermitian_and_sq_one k
  have hU : readoutObs k ∈ Matrix.unitaryGroup (Reg 8) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hH.eq, hsq]
  have hnormO : Normalized (ApplyGate (readoutObs k) (patchState d x Φ)) :=
    normalized_applyGate hU hnorm
  -- Cauchy–Schwarz: `|Re ⟨ψ | O ψ⟩| ≤ ∑_z ‖ψ z‖ * ‖(O ψ) z‖ ≤ (∑ ‖ψ z‖² + ∑ ‖(O ψ) z‖²)/2 = 1`
  unfold patchReadout
  rw [inner_apply, Complex.re_sum]
  calc |∑ z : Reg 8, ((starRingEnd ℂ) (patchState d x Φ z) *
          ApplyGate (readoutObs k) (patchState d x Φ) z).re|
      ≤ ∑ z : Reg 8, |((starRingEnd ℂ) (patchState d x Φ z) *
          ApplyGate (readoutObs k) (patchState d x Φ) z).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : Reg 8, (‖patchState d x Φ z‖ ^ 2 +
          ‖ApplyGate (readoutObs k) (patchState d x Φ) z‖ ^ 2) / 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h1 : |((starRingEnd ℂ) (patchState d x Φ z) *
            ApplyGate (readoutObs k) (patchState d x Φ) z).re| ≤
            ‖(starRingEnd ℂ) (patchState d x Φ z) *
              ApplyGate (readoutObs k) (patchState d x Φ) z‖ := Complex.abs_re_le_norm _
        rw [norm_mul, Complex.norm_conj] at h1
        nlinarith [sq_nonneg (‖patchState d x Φ z‖ - ‖ApplyGate (readoutObs k) (patchState d x Φ) z‖)]
    _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        change (∑ z : Reg 8, ‖patchState d x Φ z‖ ^ 2 +
                ∑ z : Reg 8, ‖ApplyGate (readoutObs k) (patchState d x Φ) z‖ ^ 2) / 2 = 1
        rw [hnorm, hnormO]
        norm_num

/-! ## Smoothness (`ContDiff ℝ 2`) of the 8-qubit circuit readout -/

private theorem contDiff_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun θ => (f θ : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private theorem contDiff_matrix_mul {E I J K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype J] {A : E → Matrix I J ℂ} {B : E → Matrix J K ℂ}
    (hA : ∀ i j, ContDiff ℝ 2 fun θ => A θ i j)
    (hB : ∀ j k, ContDiff ℝ 2 fun θ => B θ j k) :
    ∀ i k, ContDiff ℝ 2 fun θ => (A θ * B θ) i k := fun i k => by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun j _ => (hA i j).mul (hB j k)

private theorem contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) :
    ContDiff ℝ 2 fun θ => ∏ i ∈ s, f i θ := by
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | insert a s ha ih =>
    have hfun : (fun θ => ∏ i ∈ insert a s, f i θ) = fun θ => f a θ * ∏ i ∈ s, f i θ := by
      funext θ; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_rxLayer8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin 8 → E → ℝ} (hf : ∀ q, ContDiff ℝ 2 (f q)) :
    ∀ y z, ContDiff ℝ 2 fun θ => rxLayer8 (fun q => f q θ) y z := fun y z => by
  simp only [rxLayer8, productLayer8, Matrix.of_apply]
  refine contDiff_finset_prod Finset.univ fun q _ => ?_
  have hcos : ContDiff ℝ 2 fun θ => (Real.cos (f q θ / 2) : ℂ) :=
    contDiff_ofReal_comp ((Real.contDiff_cos.of_le le_top).comp ((hf q).div_const 2))
  have hsin : ContDiff ℝ 2 fun θ => -Complex.I * (Real.sin (f q θ / 2) : ℂ) :=
    contDiff_const.mul (contDiff_ofReal_comp ((Real.contDiff_sin.of_le le_top).comp ((hf q).div_const 2)))
  cases y q <;> cases z q <;> simp only [rxGate, Matrix.of_apply]
  · exact hcos
  · exact hsin
  · exact hsin
  · exact hcos

private theorem contDiff_ryLayer8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin 8 → E → ℝ} (hf : ∀ q, ContDiff ℝ 2 (f q)) :
    ∀ y z, ContDiff ℝ 2 fun θ => ryLayer8 (fun q => f q θ) y z := fun y z => by
  simp only [ryLayer8, productLayer8, Matrix.of_apply]
  refine contDiff_finset_prod Finset.univ fun q _ => ?_
  have hcos : ContDiff ℝ 2 fun θ => (Real.cos (f q θ / 2) : ℂ) :=
    contDiff_ofReal_comp ((Real.contDiff_cos.of_le le_top).comp ((hf q).div_const 2))
  have hsin : ContDiff ℝ 2 fun θ => (Real.sin (f q θ / 2) : ℂ) :=
    contDiff_ofReal_comp ((Real.contDiff_sin.of_le le_top).comp ((hf q).div_const 2))
  cases y q <;> cases z q <;> simp only [ryGate, Matrix.of_apply]
  · exact hcos
  · exact hsin.neg
  · exact hsin
  · exact hcos

/-- Every entry of `patchCircuit d` is `C^2`-smooth in any smoothly parametrized angle map
`Φ : E → TrainSlot d → ℝ` and feature-plus-bias map `x : E → ... → ℝ`. -/
theorem patchCircuit_entry_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ)
    {x : E → Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ}
    {Φ : E → TrainSlot d → ℝ}
    (hx : ∀ b r l q, ContDiff ℝ 2 fun θ => x θ b r l q)
    (hΦ : ∀ s, ContDiff ℝ 2 fun θ => Φ θ s) :
    ∀ y z, ContDiff ℝ 2 fun θ => patchCircuit d (x θ) (Φ θ) y z := by
  have hv1 {fx fy : Fin 8 → E → ℝ} (hfx : ∀ q, ContDiff ℝ 2 (fx q))
      (hfy : ∀ q, ContDiff ℝ 2 (fy q)) :
      ∀ y z, ContDiff ℝ 2 fun θ => v1Block (fun q => fx q θ) (fun q => fy q θ) y z :=
    contDiff_matrix_mul
      (contDiff_matrix_mul (fun _ _ => contDiff_const) (contDiff_ryLayer8 hfy))
      (contDiff_rxLayer8 hfx)
  have hv2 {fx fy : Fin 8 → E → ℝ} (hfx : ∀ q, ContDiff ℝ 2 (fx q))
      (hfy : ∀ q, ContDiff ℝ 2 (fy q)) :
      ∀ y z, ContDiff ℝ 2 fun θ => v2Block (fun q => fx q θ) (fun q => fy q θ) y z :=
    contDiff_matrix_mul (contDiff_ryLayer8 hfy) (contDiff_rxLayer8 hfx)
  have hw {fφ : Fin 2 → Fin 4 → Fin 8 → E → ℝ} {fx : Fin 2 → Fin 2 → Fin 8 → E → ℝ}
      (hfφ : ∀ r l q, ContDiff ℝ 2 (fφ r l q)) (hfx : ∀ r l q, ContDiff ℝ 2 (fx r l q)) :
      ∀ y z, ContDiff ℝ 2 fun θ =>
        wBlock (fun r l q => fφ r l q θ) (fun r l q => fx r l q θ) y z := by
    have hseq (r : Fin 2) :
        ∀ y z, ContDiff ℝ 2 fun θ =>
          wRotationSeq (fun l q => fφ r l q θ) (fun l q => fx r l q θ) y z :=
      contDiff_matrix_mul
        (contDiff_matrix_mul
          (contDiff_matrix_mul
            (contDiff_matrix_mul
              (contDiff_matrix_mul
                (contDiff_rxLayer8 fun q => hfφ r 3 q)
                (contDiff_ryLayer8 fun q => hfx r 1 q))
              (contDiff_rxLayer8 fun q => hfφ r 2 q))
            (contDiff_ryLayer8 fun q => hfφ r 1 q))
          (contDiff_rxLayer8 fun q => hfx r 0 q))
        (contDiff_ryLayer8 fun q => hfφ r 0 q)
    exact contDiff_matrix_mul
      (contDiff_matrix_mul (fun _ _ => contDiff_const) (hseq 1)) (hseq 0)
  have hstack (offset m : ℕ) :
      ∀ y z, ContDiff ℝ 2 fun θ => v1Stack (Φ θ) offset m y z := by
    induction m with
    | zero => intro _ _; exact contDiff_const
    | succ m ih =>
      unfold v1Stack
      split_ifs with h
      · exact contDiff_matrix_mul
          (hv1 (fun q => hΦ _) (fun q => hΦ _)) ih
      · exact ih
  exact contDiff_matrix_mul
    (contDiff_matrix_mul
      (contDiff_matrix_mul
        (contDiff_matrix_mul
          (contDiff_matrix_mul
            (hv2 (fun q => hΦ _) (fun q => hΦ _))
            (hstack (2 * d) (d - 1)))
          (hw (fun r l q => hΦ _) (fun r l q => hx 1 r l q)))
        (hstack d d))
      (hw (fun r l q => hΦ _) (fun r l q => hx 0 r l q)))
    (hstack 0 d)

/-- The full 10-observable patch readout `θ ↦ patchReadout d (x θ) (Φ θ)` is `C^2`-smooth,
satisfying the exact regularity hypothesis of `patch_gradient`, `patch_hessian`, and
`independent_patch_hessian`. -/
theorem patchReadout_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ)
    {x : E → Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ}
    {Φ : E → TrainSlot d → ℝ}
    (hx : ∀ b r l q, ContDiff ℝ 2 fun θ => x θ b r l q)
    (hΦ : ∀ s, ContDiff ℝ 2 fun θ => Φ θ s) :
    ContDiff ℝ 2 fun θ => patchReadout d (x θ) (Φ θ) := by
  rw [contDiff_pi]
  intro k
  have hstate (z : Reg 8) : ContDiff ℝ 2 fun θ => patchState d (x θ) (Φ θ) z := by
    have heq (θ : E) : patchState d (x θ) (Φ θ) z = patchCircuit d (x θ) (Φ θ) z (ZeroStr 8) := by
      unfold patchState ApplyGate
      simp [Matrix.mulVec, dotProduct, Ket]
    simp_rw [heq]
    exact patchCircuit_entry_contDiff d hx hΦ z (ZeroStr 8)
  have hOstate (z : Reg 8) :
      ContDiff ℝ 2 fun θ => ApplyGate (readoutObs k) (patchState d (x θ) (Φ θ)) z := by
    simp only [ApplyGate, Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun w _ => contDiff_const.mul (hstate w)
  have hre :
      (fun θ => patchReadout d (x θ) (Φ θ) k) =
        fun θ => ∑ z : Reg 8,
          Complex.reCLM ((Complex.conjCLE (patchState d (x θ) (Φ θ) z)) *
            ApplyGate (readoutObs k) (patchState d (x θ) (Φ θ)) z) := by
    funext θ
    unfold patchReadout
    rw [inner_apply, Complex.re_sum]
    rfl
  rw [hre]
  exact ContDiff.sum fun z _ =>
    Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (hstate z)).mul (hOstate z))

/-! ## Scaled softmax cross-entropy loss (§2.2 Eq. (3) and §3.1, `c = 100`) -/

/-- Softmax probability vector `softmaxProb c y k = exp(c y_k) / ∑_j exp(c y_j)`. -/
def softmaxProb {K : Type*} [Fintype K] (c : ℝ) (y : K → ℝ) (k : K) : ℝ :=
  Real.exp (c * y k) / ∑ j : K, Real.exp (c * y j)

/-- Scaled softmax cross-entropy loss (Eq. (3) and §3.1, where `c = 100` and `K = Fin 10`):
`L(y) = - log(softmaxProb c y label) = log(∑_j exp(c y_j)) - c y_label`. -/
def scaledCrossEntropyLoss {K : Type*} [Fintype K] (c : ℝ) (label : K) (y : K → ℝ) : ℝ :=
  Real.log (∑ j : K, Real.exp (c * y j)) - c * y label

/-- Softmax probabilities are strictly positive and sum to `1`. -/
theorem softmaxProb_pos_and_sum {K : Type*} [Fintype K] [Nonempty K] (c : ℝ) (y : K → ℝ) :
    (∀ k, 0 < softmaxProb c y k) ∧ ∑ k : K, softmaxProb c y k = 1 := by
  have hden : 0 < ∑ j : K, Real.exp (c * y j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun k => div_pos (Real.exp_pos _) hden, ?_⟩
  unfold softmaxProb
  rw [← Finset.sum_div, div_self hden.ne']

/-- Scaled cross-entropy equals `- log (softmaxProb c y label)`. -/
theorem scaledCrossEntropyLoss_eq_neg_log_softmax {K : Type*} [Fintype K] [Nonempty K]
    (c : ℝ) (label : K) (y : K → ℝ) :
    scaledCrossEntropyLoss c label y = -Real.log (softmaxProb c y label) := by
  have hden : 0 < ∑ j : K, Real.exp (c * y j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  unfold scaledCrossEntropyLoss softmaxProb
  rw [Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
  ring

/-- `scaledCrossEntropyLoss c label` is `C^2`-smooth everywhere on `K → ℝ`. -/
theorem scaledCrossEntropyLoss_contDiff {K : Type*} [Fintype K] [Nonempty K]
    (c : ℝ) (label : K) :
    ContDiff ℝ 2 (scaledCrossEntropyLoss c label) := by
  have hcoord (j : K) : ContDiff ℝ 2 (fun y : K → ℝ => y j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j).contDiff
  have hsum : ContDiff ℝ 2 (fun y : K → ℝ => ∑ j : K, Real.exp (c * y j)) :=
    ContDiff.sum fun j _ =>
      (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul (hcoord j))
  have hne : ∀ y : K → ℝ, (∑ j : K, Real.exp (c * y j)) ≠ 0 := fun y =>
    (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  exact (hsum.log hne).sub (contDiff_const.mul (hcoord label))

/-- Exact Fréchet gradient of `scaledCrossEntropyLoss c label` at `y` in direction `v`:
`D L(y)[v] = c * (∑_k softmaxProb c y k * v k - v label)`. -/
theorem scaledCrossEntropyLoss_fderiv {K : Type*} [Fintype K] [Nonempty K]
    (c : ℝ) (label : K) (y v : K → ℝ) :
    fderiv ℝ (scaledCrossEntropyLoss c label) y v =
      c * ((∑ k : K, softmaxProb c y k * v k) - v label) := by
  have hden : 0 < ∑ j : K, Real.exp (c * y j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm (j : K) :
      HasFDerivAt (fun z : K → ℝ => Real.exp (c * z j))
        ((Real.exp (c * y j) * c) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j) y := by
    have hlin : HasFDerivAt (fun z : K → ℝ => c * z j)
        (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j).hasFDerivAt.const_mul c
    have hexp := (Real.hasDerivAt_exp (c * y j)).comp_hasFDerivAt y hlin
    rw [smul_smul] at hexp
    exact hexp
  have hsum :
      HasFDerivAt (fun z : K → ℝ => ∑ j : K, Real.exp (c * z j))
        (∑ j : K, (Real.exp (c * y j) * c) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j) y :=
    HasFDerivAt.fun_sum fun j _ => hterm j
  have hlog := hsum.log hden.ne'
  have hsub :
      HasFDerivAt (scaledCrossEntropyLoss c label)
        ((∑ j : K, Real.exp (c * y j))⁻¹ •
            (∑ j : K, (Real.exp (c * y j) * c) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j) -
          c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) label) y :=
    hlog.sub ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) label).hasFDerivAt.const_mul c)
  rw [hsub.fderiv]
  simp only [_root_.sub_apply, _root_.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, softmaxProb]
  rw [Finset.mul_sum, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Exact second Fréchet derivative (Hessian bilinear form) of `scaledCrossEntropyLoss c label`
at `y` applied to directions `u, v`:
`D² L(y)[u, v] = c² * (∑_k p_k u_k v_k - (∑_k p_k u_k)(∑_k p_k v_k))`,
which equals `c² * Cov_{k ~ p}(u_k, v_k)` and is positive semidefinite! -/
theorem scaledCrossEntropyLoss_hessian {K : Type*} [Fintype K] [Nonempty K]
    (c : ℝ) (label : K) (y u v : K → ℝ) :
    fderiv ℝ (fderiv ℝ (scaledCrossEntropyLoss c label)) y u v =
      c ^ 2 * ((∑ k : K, softmaxProb c y k * u k * v k) -
        (∑ k : K, softmaxProb c y k * u k) * (∑ k : K, softmaxProb c y k * v k)) := by
  have hC2 := scaledCrossEntropyLoss_contDiff (K := K) c label
  have hdiff' : DifferentiableAt ℝ (fderiv ℝ (scaledCrossEntropyLoss c label)) y :=
    ((hC2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) y
  have happly :
      fderiv ℝ (fun z => fderiv ℝ (scaledCrossEntropyLoss c label) z v) y u =
        fderiv ℝ (fderiv ℝ (scaledCrossEntropyLoss c label)) y u v := by
    have h := fderiv_clm_apply hdiff' (differentiableAt_const (c := v))
    simpa using congrArg (fun A : (K → ℝ) →L[ℝ] ℝ => A u) h
  rw [← happly]
  have hfn :
      (fun z => fderiv ℝ (scaledCrossEntropyLoss c label) z v) =
        fun z => c * ((∑ k : K, Real.exp (c * z k) * v k) / (∑ j : K, Real.exp (c * z j)) - v label) := by
    funext z
    rw [scaledCrossEntropyLoss_fderiv]
    congr 1
    simp only [softmaxProb, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hfn]
  have hden : 0 < ∑ j : K, Real.exp (c * y j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hnum_term (k : K) :
      HasFDerivAt (fun z : K → ℝ => Real.exp (c * z k) * v k)
        ((Real.exp (c * y k) * c * v k) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) k) y := by
    have hlin : HasFDerivAt (fun z : K → ℝ => c * z k)
        (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) k) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) k).hasFDerivAt.const_mul c
    have hexp := (Real.hasDerivAt_exp (c * y k)).comp_hasFDerivAt y hlin
    simpa [mul_comm, mul_left_comm, mul_assoc, smul_smul] using hexp.mul_const (v k)
  have hnum :
      HasFDerivAt (fun z : K → ℝ => ∑ k : K, Real.exp (c * z k) * v k)
        (∑ k : K, (Real.exp (c * y k) * c * v k) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) k) y :=
    HasFDerivAt.fun_sum fun k _ => hnum_term k
  have hden_term (j : K) :
      HasFDerivAt (fun z : K → ℝ => Real.exp (c * z j))
        ((Real.exp (c * y j) * c) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j) y := by
    have hlin : HasFDerivAt (fun z : K → ℝ => c * z j)
        (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j).hasFDerivAt.const_mul c
    have hexp := (Real.hasDerivAt_exp (c * y j)).comp_hasFDerivAt y hlin
    rw [smul_smul] at hexp
    exact hexp
  have hden_f :
      HasFDerivAt (fun z : K → ℝ => ∑ j : K, Real.exp (c * z j))
        (∑ j : K, (Real.exp (c * y j) * c) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j) y :=
    HasFDerivAt.fun_sum fun j _ => hden_term j
  have hinv_f :
      HasFDerivAt (fun z : K → ℝ => (∑ j : K, Real.exp (c * z j))⁻¹)
        ((-((∑ j : K, Real.exp (c * y j)) ^ 2)⁻¹) •
          ∑ j : K, (Real.exp (c * y j) * c) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j) y :=
    (hasDerivAt_inv hden.ne').comp_hasFDerivAt y hden_f
  have hmul_f := hnum.mul hinv_f
  have hdiv :
      HasFDerivAt (fun z : K → ℝ => (∑ k : K, Real.exp (c * z k) * v k) /
          (∑ j : K, Real.exp (c * z j)))
        (((∑ k : K, Real.exp (c * y k) * v k) •
            ((-((∑ j : K, Real.exp (c * y j)) ^ 2)⁻¹) •
              ∑ j : K, (Real.exp (c * y j) * c) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j)) +
          ((∑ j : K, Real.exp (c * y j))⁻¹ •
            ∑ k : K, (Real.exp (c * y k) * c * v k) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) k)) y := by
    have heq :
        (fun z : K → ℝ => (∑ k : K, Real.exp (c * z k) * v k) /
            (∑ j : K, Real.exp (c * z j))) =
          (fun z : K → ℝ => ∑ k : K, Real.exp (c * z k) * v k) *
            (fun z : K → ℝ => (∑ j : K, Real.exp (c * z j))⁻¹) := by
      funext z; exact div_eq_mul_inv _ _
    rw [heq]
    exact hmul_f
  have htot := (hdiv.sub_const (v label)).const_mul c
  rw [htot.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, softmaxProb]
  set S := ∑ j : K, Real.exp (c * y j)
  have hSne : S ≠ 0 := hden.ne'
  have hS1 : ∑ k : K, Real.exp (c * y k) / S * u k * v k =
      (∑ k : K, Real.exp (c * y k) * u k * v k) / S := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
  have hS2 : ∑ k : K, Real.exp (c * y k) / S * u k =
      (∑ k : K, Real.exp (c * y k) * u k) / S := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
  have hS3 : ∑ k : K, Real.exp (c * y k) / S * v k =
      (∑ k : K, Real.exp (c * y k) * v k) / S := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
  have hN1 : ∑ k : K, Real.exp (c * y k) * c * v k * u k =
      c * ∑ k : K, Real.exp (c * y k) * u k * v k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hN2 : ∑ j : K, Real.exp (c * y j) * c * u j =
      c * ∑ j : K, Real.exp (c * y j) * u j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hS1, hS2, hS3, hN1, hN2]
  field_simp [hSne]
  ring

/-- Global uniform operator-norm bounds on the gradient and Hessian of the scaled
softmax cross-entropy loss on `K → ℝ` (with sup-norm):
`‖D L(y)‖ ≤ 2 |c|` and `‖D² L(y)‖ ≤ 2 c²`, plus positive semidefiniteness
`0 ≤ D² L(y)[u, u]` for every `y, u`. -/
theorem scaledCrossEntropyLoss_deriv_bounds {K : Type*} [Fintype K] [Nonempty K]
    (c : ℝ) (label : K) (y : K → ℝ) :
    ‖fderiv ℝ (scaledCrossEntropyLoss c label) y‖ ≤ 2 * |c| ∧
    ‖fderiv ℝ (fderiv ℝ (scaledCrossEntropyLoss c label)) y‖ ≤ 2 * c ^ 2 ∧
    ∀ u : K → ℝ, 0 ≤ fderiv ℝ (fderiv ℝ (scaledCrossEntropyLoss c label)) y u u := by
  obtain ⟨hp_pos, hp_sum⟩ := softmaxProb_pos_and_sum c y
  have hgrad : ‖fderiv ℝ (scaledCrossEntropyLoss c label) y‖ ≤ 2 * |c| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [scaledCrossEntropyLoss_fderiv, Real.norm_eq_abs, abs_mul]
    have h1 : |(∑ k : K, softmaxProb c y k * v k) - v label| ≤ 2 * ‖v‖ := by
      have havg : |∑ k : K, softmaxProb c y k * v k| ≤ ‖v‖ := by
        calc |∑ k : K, softmaxProb c y k * v k|
            ≤ ∑ k : K, |softmaxProb c y k * v k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : K, softmaxProb c y k * |v k| := by
              refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_pos (hp_pos k)]
          _ ≤ ∑ k : K, softmaxProb c y k * ‖v‖ := by
              refine Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k)
                  (hp_pos k).le
          _ = ‖v‖ := by rw [← Finset.sum_mul, hp_sum, one_mul]
      have hlab : |v label| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v label
      have htri := abs_sub (∑ k : K, softmaxProb c y k * v k) (v label)
      linarith
    calc |c| * |(∑ k : K, softmaxProb c y k * v k) - v label|
        ≤ |c| * (2 * ‖v‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
      _ = 2 * |c| * ‖v‖ := by ring
  have hhess : ‖fderiv ℝ (fderiv ℝ (scaledCrossEntropyLoss c label)) y‖ ≤ 2 * c ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [scaledCrossEntropyLoss_hessian, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg c)]
    have h1 : |∑ k : K, softmaxProb c y k * u k * v k| ≤ ‖u‖ * ‖v‖ := by
      calc |∑ k : K, softmaxProb c y k * u k * v k|
          ≤ ∑ k : K, |softmaxProb c y k * u k * v k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : K, softmaxProb c y k * (‖u‖ * ‖v‖) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (hp_pos k), mul_assoc]
            have hu : |u k| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u k
            have hv : |v k| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hu hv (abs_nonneg _) (norm_nonneg _)) (hp_pos k).le
        _ = ‖u‖ * ‖v‖ := by rw [← Finset.sum_mul, hp_sum, one_mul]
    have havg (w : K → ℝ) : |∑ k : K, softmaxProb c y k * w k| ≤ ‖w‖ := by
      calc |∑ k : K, softmaxProb c y k * w k|
          ≤ ∑ k : K, |softmaxProb c y k * w k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : K, softmaxProb c y k * ‖w‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_pos (hp_pos k)]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w k)
              (hp_pos k).le
        _ = ‖w‖ := by rw [← Finset.sum_mul, hp_sum, one_mul]
    have h2 : |(∑ k : K, softmaxProb c y k * u k) * (∑ k : K, softmaxProb c y k * v k)| ≤
        ‖u‖ * ‖v‖ := by
      rw [abs_mul]
      exact mul_le_mul (havg u) (havg v) (abs_nonneg _) (norm_nonneg _)
    have htri := abs_sub (∑ k : K, softmaxProb c y k * u k * v k)
      ((∑ k : K, softmaxProb c y k * u k) * (∑ k : K, softmaxProb c y k * v k))
    nlinarith [sq_nonneg c]
  have hpsd (u : K → ℝ) : 0 ≤ fderiv ℝ (fderiv ℝ (scaledCrossEntropyLoss c label)) y u u := by
    rw [scaledCrossEntropyLoss_hessian]
    refine mul_nonneg (sq_nonneg c) ?_
    let μ : ℝ := ∑ k : K, softmaxProb c y k * u k
    have hvar : 0 ≤ ∑ k : K, softmaxProb c y k * (u k - μ) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hp_pos k).le (sq_nonneg _)
    have hexp :
        ∑ k : K, softmaxProb c y k * (u k - μ) ^ 2 =
          (∑ k : K, softmaxProb c y k * u k * u k) - μ * μ := by
      have hpt (k : K) :
          softmaxProb c y k * (u k - μ) ^ 2 =
            softmaxProb c y k * u k * u k - 2 * μ * (softmaxProb c y k * u k) +
              μ ^ 2 * softmaxProb c y k := by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
      change (∑ k : K, softmaxProb c y k * u k * u k) - 2 * μ * μ + μ ^ 2 * 1 = _
      ring
    linarith
  exact ⟨hgrad, hhess, hpsd⟩

/-- End-to-end §3.1 distributed QNN Hessian theorem (`c006` plugged into `PatchHessian.lean`):
for `n` patches of depth-`d` 8-qubit Figure A1 circuits with `{X_0..X_4, Z_0..Z_4}` readouts,
averaged across patches, scaled by `c = 100`, and fed into softmax cross-entropy loss, the exact
two-term Hessian formula of Eq. (5) holds with concrete global loss constants `‖∇ L‖ ≤ 200` and
`‖∇² L‖ ≤ 20000` (giving explicit `1/n²` and `1/n` bounds whenever directional derivative sums
are bounded by `A, B, D`). -/
theorem distributed_qnn_scaled_ce_hessian {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (label : Fin 10)
    (x : ι → E → Fin 2 → Fin 2 → Fin 2 → Fin 8 → ℝ)
    (Φ : ι → E → TrainSlot d → ℝ)
    (hx : ∀ p b r l q, ContDiff ℝ 2 fun θ => x p θ b r l q)
    (hΦ : ∀ p s, ContDiff ℝ 2 fun θ => Φ p θ s)
    (θ u v : E) {A B D : ℝ}
    (hu : ‖∑ p, fderiv ℝ (fun t => patchReadout d (x p t) (Φ p t)) θ u‖ ≤ A)
    (hv : ‖∑ p, fderiv ℝ (fun t => patchReadout d (x p t) (Φ p t)) θ v‖ ≤ B)
    (huv : ‖∑ p, fderiv ℝ (fderiv ℝ (fun t => patchReadout d (x p t) (Φ p t))) θ u v‖ ≤ D) :
    let y : ι → E → Fin 10 → ℝ := fun p t => patchReadout d (x p t) (Φ p t)
    let C : (Fin 10 → ℝ) → ℝ := scaledCrossEntropyLoss 100 label
    fderiv ℝ (fderiv ℝ (C ∘ patchMean y)) θ u v =
      (Fintype.card ι : ℝ)⁻¹ ^ 2 *
        fderiv ℝ (fderiv ℝ C) (patchMean y θ)
          (∑ p, fderiv ℝ (y p) θ u) (∑ p, fderiv ℝ (y p) θ v) +
      (Fintype.card ι : ℝ)⁻¹ *
        fderiv ℝ C (patchMean y θ) (∑ p, fderiv ℝ (fderiv ℝ (y p)) θ u v) ∧
    ‖fderiv ℝ (fderiv ℝ (C ∘ patchMean y)) θ u v‖ ≤
      (Fintype.card ι : ℝ)⁻¹ ^ 2 * (20000 * A * B) +
      (Fintype.card ι : ℝ)⁻¹ * (200 * D) := by
  dsimp only
  let y : ι → E → Fin 10 → ℝ := fun p t => patchReadout d (x p t) (Φ p t)
  let C : (Fin 10 → ℝ) → ℝ := scaledCrossEntropyLoss 100 label
  have hyC2 (p : ι) : ContDiff ℝ 2 (y p) := patchReadout_contDiff d (hx p) (hΦ p)
  have hCC2 : ContDiff ℝ 2 C := scaledCrossEntropyLoss_contDiff 100 label
  have hy (p : ι) : Differentiable ℝ (y p) := (hyC2 p).differentiable (by decide)
  have hy' (p : ι) : Differentiable ℝ (fderiv ℝ (y p)) :=
    ((hyC2 p).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hC : Differentiable ℝ C := hCC2.differentiable (by decide)
  have hC' : Differentiable ℝ (fderiv ℝ C) :=
    (hCC2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  refine ⟨patch_hessian hy hy' hC hC' θ u v, ?_⟩
  have hbd := patch_hessian_bound hy hy' hC hC' θ u v hu hv huv
  obtain ⟨hg, hh, _⟩ := scaledCrossEntropyLoss_deriv_bounds (K := Fin 10) 100 label (patchMean y θ)
  have hg' : ‖fderiv ℝ C (patchMean y θ)‖ ≤ 200 := by
    change ‖fderiv ℝ (scaledCrossEntropyLoss 100 label) (patchMean y θ)‖ ≤ 200
    linarith [show (2 : ℝ) * |(100 : ℝ)| = 200 by norm_num]
  have hh' : ‖fderiv ℝ (fderiv ℝ C) (patchMean y θ)‖ ≤ 20000 := by
    change ‖fderiv ℝ (fderiv ℝ (scaledCrossEntropyLoss 100 label)) (patchMean y θ)‖ ≤ 20000
    linarith [show (2 : ℝ) * (100 : ℝ) ^ 2 = 20000 by norm_num]
  have hA : 0 ≤ A := (norm_nonneg _).trans hu
  have hB : 0 ≤ B := (norm_nonneg _).trans hv
  have hD : 0 ≤ D := (norm_nonneg _).trans huv
  refine hbd.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh' hA) hB) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg' hD) (by positivity)

end QatlibQuantumMachineLearning.Papers.PatchLoss25
