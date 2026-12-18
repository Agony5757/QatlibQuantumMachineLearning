/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# QKSAN: A Quantum Kernel Self-Attention Network (`QKSAN23`)

Formalization and source-level mathematical audit of:
Ren-Xin Zhao, Jinjing Shi, and Xuelong Li,
*QKSAN: A Quantum Kernel Self-Attention Network*,
`arXiv:2308.13422v2` (12 Oct 2023).

## Contents

1. **Query/Key/Value Encodings & Exact QKSAS Measurement Probability (`c001`)**:
   - Exact derivation of `|⟨Q | K⟩|^2 = ⟨0| Sᴴ P₀ S |0⟩ = ‖P₀ (S |0⟩)‖² ∈ [0, 1]` from
     `S = U_φ(w_j)ᴴ U(θ₂)ᴴ U(θ₁) U_φ(w_i)` (Definitions 3.1–3.5, Eqs. (11)–(17), (20)–(21)),
     unitary normalization, diagonal identity `|⟨Q | K⟩|^2 = 1` when `(w_i, θ₁) = (w_j, θ₂)`,
     and amplitude-coding normalization (Eq. (14)):
     `qksas_query_key_overlap_and_probability`.

2. **Deferred Measurement Principle (DMP) Branch Equivalence & Eq. (22) / Table 1 Audit (`c002` + `e001`)**:
   - Exact equality of BOTH unnormalized post-measurement branches (`P₀ ⊗ I₂` and `P_⊥ ⊗ I₂`),
     branch probabilities, and final register-2 observable expectations between coherent ground-state
     control `C₀(U_DMP) = (P₀ ⊗ U_DMP) + (P_⊥ ⊗ I₂)` and intermediate measurement with classical
     feed-forward, valid unconditionally including zero-probability branches, plus specialization to
     the Step 2–3 product state `(S |0⟩₁) ⊗ |T⟩₂`:
     `dmp_coherent_vs_feedforward_equivalence`.
   - Confirmed counterexample `erratum_e001_eq22_control_mismatch_and_tab1_cry` refuting:
     (1) §3.2 Eq. (22)'s pairwise tensor product `⊗_c (R_X[c] CR_Y[c, c+n])` as an implementation
     of `|0⟩₁`-controlled `U_DMP` for `n ≥ 2` (fires on non-ground `|0, 1⟩₁` and unpaired `R_X(π)`
     flips `|0⟩₁` out of `P₀`); and (2) Table 1's `4 × 4` `CR_Y` matrix (places `R_Y` on
     `{|01⟩, |11⟩}`, swapping control/target qubits relative to Table 1's own `CNOT` and circuit symbol).

3. **Live-Register Accounting: Released Qubits vs. Peak Concurrent Demand (`c003` + `e002`)**:
   - Formal accounting distinguishing live qubits before M1 (`2 n`), qubits released by M1 (`n`),
     live qubits after M1 (`n`), and peak concurrent qubit demand (`2 n` for the parallel Fig. 5 /
     Fig. 6 / Eq. (26) circuit vs. `n` only for a sequential mid-circuit reset-and-reuse schedule):
     `register_accounting_parallel_vs_sequential_reuse`.
   - Confirmed counterexample `erratum_e002_parallel_peak_qubits_not_halved` refuting Abstract (p. 1)
     and §4 (p. 7)'s claim that the parallel Fig. 5 / Fig. 6 circuit halves quantum qubit demand.

4. **Projector Expectation Range, Repaired Centered Decoder & Sign-Decoder Degeneracy (`c004` + `e003`)**:
   - Exact proof that `E = ⟨Φ | P | Φ⟩ ∈ [0, 1]` for any orthogonal projector `P` and normalized
     state `|Φ⟩`, and proof that a centered threshold decoder `sgn(E - τ)` (`τ ∈ (0, 1)`, e.g.
     `τ = 1/2` / Pauli `Z = 2 P - I`) spans `{-1, +1}` and separates `|0⟩` vs `|1⟩` with zero loss:
     `repaired_projector_expectation_and_centered_decoder`.
   - Confirmed counterexample `erratum_e003_sign_decoder_nonnegative_projector_degenerate` refuting
     §4 Step 4–5 Eqs. (28)–(29) (`sgn(⟨Φ | P | Φ⟩)` can never output `-1`, and collapses to constant
     `+1` on every state with nonzero overlap `E > 0`, yielding loss `1/2` on balanced `{0, 1}` data).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QKSAN23

open scoped BigOperators Matrix

/-! ## Section 0: Auxiliary Complex Inner-Product, Unitary & Projector Primitives (`s001`) -/

/-- Complex Dirac inner product `⟨u | v⟩ = ∑ i, conj(u i) * v i`. -/
def innerC {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i : ι, star (u i) * v i

/-- Squared Euclidean norm `‖u‖² = ∑ i, |u i|²` (nonnegative real). -/
def normSqC {ι : Type*} [Fintype ι] (u : ι → ℂ) : ℝ :=
  ∑ i : ι, Complex.normSq (u i)

/-- Finite-dimensional unitary matrix predicate: `Uᴴ * U = 1 ∧ U * Uᴴ = 1`. -/
def IsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- Orthogonal projector predicate: `Pᴴ = P ∧ P * P = P`. -/
def IsOrthoProj {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

/-- Computational basis ket `|z₀⟩`. -/
def basisKet {ι : Type*} [DecidableEq ι] (z₀ : ι) : ι → ℂ :=
  fun i => if i = z₀ then 1 else 0

/-- Rank-1 projector `P₀ = |z₀⟩⟨z₀|`. -/
def ketProj {ι : Type*} [DecidableEq ι] (z₀ : ι) : Matrix ι ι ℂ :=
  Matrix.of fun a b => if a = z₀ ∧ b = z₀ then 1 else 0

/-- Complementary projector `P_⊥ = I - |z₀⟩⟨z₀|`. -/
def compProj {ι : Type*} [DecidableEq ι] (z₀ : ι) : Matrix ι ι ℂ :=
  1 - ketProj z₀

/-- Tensor product of two state vectors `|ψ⟩ ⊗ |φ⟩`. -/
def prodVec {ι₁ ι₂ : Type*} (ψ : ι₁ → ℂ) (φ : ι₂ → ℂ) : ι₁ × ι₂ → ℂ :=
  fun p => ψ p.1 * φ p.2

/-- Bipartite operator `P ⊗ I₂` acting on register 1. -/
def opReg1 {ι₁ ι₂ : Type*} [DecidableEq ι₂] (P : Matrix ι₁ ι₁ ℂ) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then P p.1 q.1 else 0

/-- Bipartite operator `I₁ ⊗ M` acting on register 2. -/
def opReg2 {ι₁ ι₂ : Type*} [DecidableEq ι₁] (M : Matrix ι₂ ι₂ ℂ) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.2 q.2 else 0

/-- Coherent ground-state-controlled unitary `C₀(U) = (|z₀⟩⟨z₀| ⊗ U) + ((I₁ - |z₀⟩⟨z₀|) ⊗ I₂)`. -/
def coherentCtrl {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (z₀ : ι₁) (U : Matrix ι₂ ι₂ ℂ) : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (if p.1 = z₀ then U p.2 q.2 else if p.2 = q.2 then 1 else 0) else 0

/-- Standard real sign function `sgn(r) = 1` if `r > 0`, `-1` if `r < 0`, `0` if `r = 0`. -/
noncomputable def realSgn (r : ℝ) : ℝ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

/-- Exact relation `⟨u | u⟩ = (‖u‖² : ℂ)` and nonnegativity `0 ≤ ‖u‖²`. -/
theorem innerC_self_eq_normSqC {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    innerC u u = (normSqC u : ℂ) ∧ 0 ≤ normSqC u := by
  refine ⟨?_, Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)⟩
  unfold innerC normSqC
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- Conjugate symmetry `⟨u | v⟩ = conj ⟨v | u⟩` and adjoint identity `⟨A u | v⟩ = ⟨u | Aᴴ v⟩`. -/
theorem innerC_conj_and_adjoint {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    innerC u v = star (innerC v u) ∧
    innerC (A.mulVec u) v = innerC u (Aᴴ.mulVec v) := by
  constructor
  · unfold innerC
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star, mul_comm]
  · unfold innerC
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']
    ring

/-- Unitary matrices preserve `innerC` and `normSqC`, and form a group under multiplication and `ᴴ`. -/
theorem unitary_preserves_innerC_and_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) (hU : IsUnitary U) (hV : IsUnitary V) (u v : ι → ℂ) :
    IsUnitary Uᴴ ∧ IsUnitary (U * V) ∧
    innerC (U.mulVec u) (U.mulVec v) = innerC u v ∧
    normSqC (U.mulVec u) = normSqC u := by
  have hUdag : IsUnitary Uᴴ := by
    refine ⟨?_, ?_⟩ <;> simpa [Matrix.conjTranspose_conjTranspose] using
      (by first | exact hU.2 | exact hU.1)
  have hUV : IsUnitary (U * V) := by
    refine ⟨?_, ?_⟩
    · calc
        (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Vᴴ * V := by rw [hU.1, Matrix.mul_one]
        _ = 1 := hV.1
    · calc
        (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U * Uᴴ := by rw [hV.2, Matrix.mul_one]
        _ = 1 := hU.2
  have hinner_all : ∀ x y : ι → ℂ, innerC (U.mulVec x) (U.mulVec y) = innerC x y := fun x y => by
    rw [(innerC_conj_and_adjoint U x (U.mulVec y)).2, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]
  have hnorm : normSqC (U.mulVec u) = normSqC u := by
    have h1 := (innerC_self_eq_normSqC (U.mulVec u)).1
    have h2 := (innerC_self_eq_normSqC u).1
    have h3 : (normSqC (U.mulVec u) : ℂ) = (normSqC u : ℂ) := by rw [← h1, ← h2, hinner_all u u]
    exact Complex.ofReal_injective h3
  exact ⟨hUdag, hUV, hinner_all u v, hnorm⟩

/-- Orthogonal projection identity: for `Pᴴ = P = P²`, `⟨Φ | P Φ⟩ = (‖P Φ‖² : ℂ)` and
`0 ≤ ‖P Φ‖² ≤ ‖Φ‖²`. -/
theorem orthoProj_expect_eq_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : IsOrthoProj P) (Φ : ι → ℂ) :
    innerC Φ (P.mulVec Φ) = (normSqC (P.mulVec Φ) : ℂ) ∧
    0 ≤ normSqC (P.mulVec Φ) ∧
    normSqC (P.mulVec Φ) ≤ normSqC Φ := by
  have hexp : innerC Φ (P.mulVec Φ) = (normSqC (P.mulVec Φ) : ℂ) := by
    rw [← (innerC_self_eq_normSqC (P.mulVec Φ)).1, (innerC_conj_and_adjoint P Φ (P.mulVec Φ)).2,
      hP.1, Matrix.mulVec_mulVec, hP.2]
  have hcomp_proj : IsOrthoProj (1 - P) := by
    refine ⟨by simp [Matrix.conjTranspose_sub, hP.1], ?_⟩
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hP.2]
    abel
  have hpyth : normSqC (P.mulVec Φ) + normSqC ((1 - P).mulVec Φ) = normSqC Φ := by
    have h1 : innerC Φ (P.mulVec Φ) + innerC Φ ((1 - P).mulVec Φ) = innerC Φ Φ := by
      unfold innerC
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      ring
    have h2 : innerC Φ ((1 - P).mulVec Φ) = (normSqC ((1 - P).mulVec Φ) : ℂ) := by
      rw [← (innerC_self_eq_normSqC ((1 - P).mulVec Φ)).1,
        (innerC_conj_and_adjoint (1 - P) Φ ((1 - P).mulVec Φ)).2,
        hcomp_proj.1, Matrix.mulVec_mulVec, hcomp_proj.2]
    rw [hexp, h2, (innerC_self_eq_normSqC Φ).1, ← Complex.ofReal_add] at h1
    exact Complex.ofReal_injective h1
  have hnn1 : 0 ≤ normSqC (P.mulVec Φ) := (innerC_self_eq_normSqC _).2
  have hnn2 : 0 ≤ normSqC ((1 - P).mulVec Φ) := (innerC_self_eq_normSqC _).2
  exact ⟨hexp, hnn1, by linarith⟩

private theorem ket_normSq {ι : Type*} [Fintype ι] [DecidableEq ι] (z₀ : ι) :
    normSqC (basisKet z₀) = 1 := by
  unfold normSqC basisKet
  rw [Finset.sum_eq_single z₀]
  · simp
  · intro i _ hiz; simp [hiz]
  · intro h; exact absurd (Finset.mem_univ z₀) h

private theorem ketProj_isOrthoProj {ι : Type*} [Fintype ι] [DecidableEq ι] (z₀ : ι) :
    IsOrthoProj (ketProj z₀) := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, ketProj, Matrix.of_apply]
    by_cases ha : a = z₀ <;> by_cases hb : b = z₀ <;> simp [ha, hb]
  · ext a b
    simp only [Matrix.mul_apply, ketProj, Matrix.of_apply]
    rw [Finset.sum_eq_single z₀]
    · by_cases ha : a = z₀ <;> by_cases hb : b = z₀ <;> simp [ha, hb]
    · intro c _ hcz; simp [hcz]
    · intro h; exact absurd (Finset.mem_univ z₀) h

private theorem ketProj_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : ι → ℂ) :
    (ketProj z₀).mulVec ψ = fun i => if i = z₀ then ψ z₀ else 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, ketProj, Matrix.of_apply]
  rw [Finset.sum_eq_single z₀]
  · by_cases hi : i = z₀ <;> simp [hi]
  · intro c _ hcz; simp [hcz]
  · intro h; exact absurd (Finset.mem_univ z₀) h

private theorem innerC_basisKet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : ι → ℂ) :
    innerC (basisKet z₀) ψ = ψ z₀ := by
  unfold innerC basisKet
  rw [Finset.sum_eq_single z₀]
  · simp
  · intro i _ hiz; simp [hiz]
  · intro h; exact absurd (Finset.mem_univ z₀) h

private theorem opReg1_ketProj_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (z₀ : ι₁) (Φ : ι₁ × ι₂ → ℂ) (p : ι₁ × ι₂) :
    (opReg1 (ι₂ := ι₂) (ketProj z₀)).mulVec Φ p = if p.1 = z₀ then Φ (z₀, p.2) else 0 := by
  rcases p with ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, opReg1, ketProj, Matrix.of_apply]
  rw [Finset.sum_eq_single (z₀, b)]
  · by_cases ha : a = z₀ <;> simp [ha]
  · intro ⟨c, d⟩ _ hne
    by_cases hbd : b = d
    · subst hbd
      have hcz : c ≠ z₀ := fun h => hne (Prod.ext h rfl)
      simp [hcz]
    · simp [hbd]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem opReg1_compProj_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (z₀ : ι₁) (Φ : ι₁ × ι₂ → ℂ) (p : ι₁ × ι₂) :
    (opReg1 (ι₂ := ι₂) (compProj z₀)).mulVec Φ p = if p.1 = z₀ then 0 else Φ p := by
  rcases p with ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, opReg1, compProj, ketProj, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (a, b)]
  · by_cases ha : a = z₀ <;> simp [ha]
  · intro ⟨c, d⟩ _ hne
    by_cases hbd : b = d
    · subst hbd
      have hac : a ≠ c := fun h => hne (Prod.ext h.symm rfl)
      by_cases hcz : c = z₀ <;> simp [hac, hcz]
    · simp [hbd]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem opReg2_mulVec_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (M : Matrix ι₂ ι₂ ℂ) (Φ : ι₁ × ι₂ → ℂ) (p : ι₁ × ι₂) :
    (opReg2 (ι₁ := ι₁) M).mulVec Φ p = ∑ d : ι₂, M p.2 d * Φ (p.1, d) := by
  rcases p with ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, opReg2, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hca; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem coherentCtrl_mulVec_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (z₀ : ι₁) (U : Matrix ι₂ ι₂ ℂ)
    (Φ : ι₁ × ι₂ → ℂ) (p : ι₁ × ι₂) :
    (coherentCtrl z₀ U).mulVec Φ p =
      if p.1 = z₀ then ∑ d : ι₂, U p.2 d * Φ (z₀, d) else Φ p := by
  rcases p with ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, coherentCtrl, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases ha : a = z₀
    · subst ha; simp
    · simp only [ha, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp
      · intro d _ hdb; simp [Ne.symm hdb]
      · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hca; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem opReg2_isUnitary {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (U : Matrix ι₂ ι₂ ℂ) (hU : IsUnitary U) :
    IsUnitary (opReg2 (ι₁ := ι₁) U) := by
  refine ⟨?_, ?_⟩
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, opReg2, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    by_cases hac : a = c
    · subst hac
      rw [Finset.sum_eq_single a]
      · have h := congr_fun (congr_fun hU.1 b) d
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      · intro x _ hxa; refine Finset.sum_eq_zero fun y _ => by simp [hxa]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hac, Ne.symm hac]
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, opReg2, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    by_cases hac : a = c
    · subst hac
      rw [Finset.sum_eq_single a]
      · have h := congr_fun (congr_fun hU.2 b) d
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      · intro x _ hxa; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hxa]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hac, Ne.symm hac]

/-! ## Section 1: Query/Key/Value Encodings & Exact QKSAS Probability (`c001`) -/

/-- **Section 3.1 Definitions 3.1–3.5 & Eqs. (11)–(17), (20)–(21) (pp. 4–5)**:
Given unitary feature-map encodings `Uφi, Uφj` and variational layers `U₁, U₂` on a register of
basis `ι` with ground state `z₀ : ι`, let `|Q⟩ = U₁ Uφi |z₀⟩`, `|K⟩ = U₂ Uφj |z₀⟩`, and
`S = Uφjᴴ U₂ᴴ U₁ Uφi`. Then:
1. `S` is unitary, and `⟨K | Q⟩ = ⟨z₀ | S | z₀⟩` with `|⟨Q | K⟩|² = |⟨K | Q⟩|² = |⟨z₀ | S | z₀⟩|²`.
2. Ground-state measurement probability identity (Eq. (21)):
   `⟨z₀ | Sᴴ P₀ S | z₀⟩ = (|⟨Q | K⟩|² : ℂ)` and `‖P₀ (S |z₀⟩)‖² = |⟨Q | K⟩|² ∈ [0, 1]`,
   and this equals the transposed expression `⟨z₀ | S P₀ Sᴴ | z₀⟩` printed in Def. 3.5's proof.
3. Diagonal self-attention identity: when `Uφi = Uφj` and `U₁ = U₂`, `|⟨Q | K⟩|² = 1`.
4. Amplitude-coding normalization (Eq. (14)): for any nonzero `w : Fin l → ℝ` with `l ≤ 2^n`,
   embedding `α_c = w_c / √(∑ d, w_d²)` (and `0` for `c ≥ l`) yields exact unit norm `∑ α_c² = 1`. -/
theorem qksas_query_key_overlap_and_probability :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (z₀ : ι)
      (Uφi Uφj U₁ U₂ : Matrix ι ι ℂ),
      IsUnitary Uφi → IsUnitary Uφj → IsUnitary U₁ → IsUnitary U₂ →
      let Q : ι → ℂ := (U₁ * Uφi).mulVec (basisKet z₀)
      let K : ι → ℂ := (U₂ * Uφj).mulVec (basisKet z₀)
      let S : Matrix ι ι ℂ := Uφjᴴ * U₂ᴴ * U₁ * Uφi
      let P₀ : Matrix ι ι ℂ := ketProj z₀
      IsUnitary S ∧
      innerC K Q = innerC (basisKet z₀) (S.mulVec (basisKet z₀)) ∧
      Complex.normSq (innerC Q K) = Complex.normSq (innerC (basisKet z₀) (S.mulVec (basisKet z₀))) ∧
      innerC (basisKet z₀) ((Sᴴ * P₀ * S).mulVec (basisKet z₀)) =
        (Complex.normSq (innerC Q K) : ℂ) ∧
      innerC (basisKet z₀) ((S * P₀ * Sᴴ).mulVec (basisKet z₀)) =
        (Complex.normSq (innerC Q K) : ℂ) ∧
      normSqC (P₀.mulVec (S.mulVec (basisKet z₀))) = Complex.normSq (innerC Q K) ∧
      0 ≤ Complex.normSq (innerC Q K) ∧
      Complex.normSq (innerC Q K) ≤ 1) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (z₀ : ι) (Uφ U₁ : Matrix ι ι ℂ),
      IsUnitary Uφ → IsUnitary U₁ →
      let Q : ι → ℂ := (U₁ * Uφ).mulVec (basisKet z₀)
      Complex.normSq (innerC Q Q) = 1) ∧
    (∀ {l n : ℕ} (w : Fin l → ℝ),
      l ≤ 2 ^ n → (∃ c : Fin l, w c ≠ 0) →
      let denom : ℝ := Real.sqrt (∑ d : Fin l, (w d) ^ 2)
      let amp : Fin (2 ^ n) → ℝ := fun c =>
        if h : c.val < l then w ⟨c.val, h⟩ / denom else 0
      0 < denom ∧ ∑ c : Fin (2 ^ n), (amp c) ^ 2 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ z₀ Uφi Uφj U₁ U₂ hUφi hUφj hU₁ hU₂ Q K S P₀
    have hUφjH : IsUnitary Uφjᴴ := (unitary_preserves_innerC_and_closed Uφj Uφj hUφj hUφj 0 0).1
    have hU₂H : IsUnitary U₂ᴴ := (unitary_preserves_innerC_and_closed U₂ U₂ hU₂ hU₂ 0 0).1
    have hS1 : IsUnitary (Uφjᴴ * U₂ᴴ) :=
      (unitary_preserves_innerC_and_closed Uφjᴴ U₂ᴴ hUφjH hU₂H 0 0).2.1
    have hS2 : IsUnitary (Uφjᴴ * U₂ᴴ * U₁) :=
      (unitary_preserves_innerC_and_closed _ U₁ hS1 hU₁ 0 0).2.1
    have hS : IsUnitary S :=
      (unitary_preserves_innerC_and_closed _ Uφi hS2 hUφi 0 0).2.1
    have hKQ : innerC K Q = innerC (basisKet z₀) (S.mulVec (basisKet z₀)) := by
      have hadj := (innerC_conj_and_adjoint (U₂ * Uφj) (basisKet z₀) Q).2
      have hmul : (U₂ * Uφj)ᴴ * (U₁ * Uφi) = S := by
        simp only [S, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      calc
        innerC K Q = innerC (basisKet z₀) ((U₂ * Uφj)ᴴ.mulVec Q) := hadj
        _ = innerC (basisKet z₀) (((U₂ * Uφj)ᴴ * (U₁ * Uφi)).mulVec (basisKet z₀)) := by
            simp only [Q, Matrix.mulVec_mulVec]
        _ = innerC (basisKet z₀) (S.mulVec (basisKet z₀)) := by rw [hmul]
    have hnsq_symm : Complex.normSq (innerC Q K) =
        Complex.normSq (innerC (basisKet z₀) (S.mulVec (basisKet z₀))) := by
      rw [(innerC_conj_and_adjoint (1 : Matrix ι ι ℂ) Q K).1, hKQ, Complex.star_def,
        Complex.normSq_conj]
    have hP0_S : normSqC (P₀.mulVec (S.mulVec (basisKet z₀))) = Complex.normSq (innerC Q K) := by
      rw [hnsq_symm, innerC_basisKet z₀ (S.mulVec (basisKet z₀))]
      unfold normSqC
      simp only [P₀]
      rw [ketProj_mulVec_apply z₀ (S.mulVec (basisKet z₀)), Finset.sum_eq_single z₀]
      · simp
      · intro i _ hiz; simp [hiz]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    have hSPS : innerC (basisKet z₀) ((Sᴴ * P₀ * S).mulVec (basisKet z₀)) =
        (Complex.normSq (innerC Q K) : ℂ) := by
      have h1 : innerC (basisKet z₀) ((Sᴴ * P₀ * S).mulVec (basisKet z₀)) =
          innerC (S.mulVec (basisKet z₀)) (P₀.mulVec (S.mulVec (basisKet z₀))) := by
        calc
          innerC (basisKet z₀) ((Sᴴ * P₀ * S).mulVec (basisKet z₀))
            = innerC (basisKet z₀) (Sᴴ.mulVec (P₀.mulVec (S.mulVec (basisKet z₀)))) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = innerC (S.mulVec (basisKet z₀)) (P₀.mulVec (S.mulVec (basisKet z₀))) :=
                ((innerC_conj_and_adjoint S (basisKet z₀) _).2).symm
      rw [h1, (orthoProj_expect_eq_normSq P₀ (ketProj_isOrthoProj z₀) _).1, hP0_S]
    have hSPSh : innerC (basisKet z₀) ((S * P₀ * Sᴴ).mulVec (basisKet z₀)) =
        (Complex.normSq (innerC Q K) : ℂ) := by
      have h1 : innerC (basisKet z₀) ((S * P₀ * Sᴴ).mulVec (basisKet z₀)) =
          innerC (Sᴴ.mulVec (basisKet z₀)) (P₀.mulVec (Sᴴ.mulVec (basisKet z₀))) := by
        calc
          innerC (basisKet z₀) ((S * P₀ * Sᴴ).mulVec (basisKet z₀))
            = innerC (basisKet z₀) (S.mulVec (P₀.mulVec (Sᴴ.mulVec (basisKet z₀)))) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = innerC (Sᴴ.mulVec (basisKet z₀)) (P₀.mulVec (Sᴴ.mulVec (basisKet z₀))) := by
                have := (innerC_conj_and_adjoint Sᴴ (basisKet z₀) (P₀.mulVec (Sᴴ.mulVec (basisKet z₀)))).2
                simpa [Matrix.conjTranspose_conjTranspose] using this.symm
      rw [h1, (orthoProj_expect_eq_normSq P₀ (ketProj_isOrthoProj z₀) _).1]
      have h2 : normSqC (P₀.mulVec (Sᴴ.mulVec (basisKet z₀))) =
          Complex.normSq (innerC (basisKet z₀) (Sᴴ.mulVec (basisKet z₀))) := by
        rw [innerC_basisKet z₀ (Sᴴ.mulVec (basisKet z₀))]
        unfold normSqC
        simp only [P₀]
        rw [ketProj_mulVec_apply z₀ (Sᴴ.mulVec (basisKet z₀)), Finset.sum_eq_single z₀]
        · simp
        · intro i _ hiz; simp [hiz]
        · intro h; exact absurd (Finset.mem_univ z₀) h
      have h3 : Complex.normSq (innerC (basisKet z₀) (Sᴴ.mulVec (basisKet z₀))) =
          Complex.normSq (innerC (basisKet z₀) (S.mulVec (basisKet z₀))) := by
        have hadj := (innerC_conj_and_adjoint S (basisKet z₀) (basisKet z₀)).2
        have hconj := (innerC_conj_and_adjoint (1 : Matrix ι ι ℂ) (S.mulVec (basisKet z₀)) (basisKet z₀)).1
        rw [← hadj, hconj, Complex.star_def, Complex.normSq_conj]
      rw [h2, h3, ← hnsq_symm]
    have hle1 : Complex.normSq (innerC Q K) ≤ 1 := by
      have h1 := (orthoProj_expect_eq_normSq P₀ (ketProj_isOrthoProj z₀) (S.mulVec (basisKet z₀))).2.2
      have h2 := (unitary_preserves_innerC_and_closed S S hS hS (basisKet z₀) (basisKet z₀)).2.2.2
      rw [hP0_S, h2, ket_normSq z₀] at h1
      exact h1
    exact ⟨hS, hKQ, hnsq_symm, hSPS, hSPSh, hP0_S, Complex.normSq_nonneg _, hle1⟩
  · -- Part 2: Diagonal self-attention `|⟨Q | Q⟩|² = 1`
    intro ι _ _ z₀ Uφ U₁ hUφ hU₁ Q
    have hU : IsUnitary (U₁ * Uφ) :=
      (unitary_preserves_innerC_and_closed U₁ Uφ hU₁ hUφ 0 0).2.1
    have hnorm := (unitary_preserves_innerC_and_closed _ _ hU hU (basisKet z₀) (basisKet z₀)).2.2.2
    rw [(innerC_self_eq_normSqC Q).1, hnorm, ket_normSq z₀]
    norm_num
  · -- Part 3: Amplitude-coding normalization (Eq. (14))
    intro l n w hl hne denom amp
    obtain ⟨c₀, hc₀⟩ := hne
    have hsum_pos : 0 < ∑ d : Fin l, (w d) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hc₀)
        (Finset.single_le_sum (f := fun d : Fin l => (w d) ^ 2) (fun d _ => sq_nonneg _)
          (Finset.mem_univ c₀))
    have hden_pos : 0 < denom := Real.sqrt_pos.mpr hsum_pos
    have hden_sq : denom ^ 2 = ∑ d : Fin l, (w d) ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
    refine ⟨hden_pos, ?_⟩
    let Low := (Finset.univ : Finset (Fin (2 ^ n))).filter fun c => c.val < l
    have hsplit : ∑ c : Fin (2 ^ n), (amp c) ^ 2 = ∑ c ∈ Low, (amp c) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ Low) fun c _ hc => ?_
      have hnot : ¬(c.val < l) := by
        simpa [Low] using hc
      simp [amp, hnot]
    have hbij : ∑ c ∈ Low, (amp c) ^ 2 = ∑ d : Fin l, (w d / denom) ^ 2 := by
      refine Finset.sum_bij (fun c hc => (⟨c.val, (Finset.mem_filter.mp hc).2⟩ : Fin l))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (congrArg (fun z : Fin l => z.val) hab))
        (fun d _ => ⟨⟨d.val, lt_of_lt_of_le d.isLt hl⟩, by simp [Low, d.isLt], rfl⟩)
        (fun c hc => by
          have hlt : c.val < l := (Finset.mem_filter.mp hc).2
          simp [amp, hlt])
    rw [hsplit, hbij]
    simp_rw [div_pow, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← hden_sq, mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hden_pos))]

/-! ## Section 2: DMP Coherent vs. Feed-Forward Equivalence & Counterexample `e001` (`c002` + `e001`) -/

/-- **Section 3.2 Definition 3.6 & Examples 3.1–3.2 (Eqs. (23)–(24), pp. 5–6)**:
For ANY bipartite state `Φ : ι₁ × ι₂ → ℂ`, distinguished ground state `z₀ : ι₁`, unitary
`U_DMP : Matrix ι₂ ι₂ ℂ`, and register-2 observable `M : Matrix ι₂ ι₂ ℂ`, let
`C₀ = coherentCtrl z₀ U_DMP = (P₀ ⊗ U_DMP) + (P_⊥ ⊗ I₂)`. Then:
1. Exact equality of BOTH unnormalized post-measurement branches (coherent control followed by
   measurement `{P₀ ⊗ I₂, P_⊥ ⊗ I₂}` vs. intermediate measurement followed by classical feed-forward
   `I₁ ⊗ U_DMP` on outcome `z₀`), valid unconditionally including zero-probability branches:
   - Ground branch: `(P₀ ⊗ I₂) (C₀ Φ) = (I₁ ⊗ U_DMP) ((P₀ ⊗ I₂) Φ)`;
   - Complementary branch: `(P_⊥ ⊗ I₂) (C₀ Φ) = (P_⊥ ⊗ I₂) Φ`.
2. Exact equality of branch probabilities (`p₀^coh = p₀^ff`, `p_⊥^coh = p_⊥^ff`, `p₀ + p_⊥ = ‖Φ‖²`).
3. Exact equality of final register-2 observable expectations:
   `⟨C₀ Φ | (I₁ ⊗ M) | C₀ Φ⟩ = ⟨ψ₀ | (I₁ ⊗ M) | ψ₀⟩ + ⟨ψ_⊥ | (I₁ ⊗ M) | ψ_⊥⟩`
   (where `ψ₀ = (I₁ ⊗ U_DMP) ((P₀ ⊗ I₂) Φ)` and `ψ_⊥ = (P_⊥ ⊗ I₂) Φ`).
4. Specialization to the Step 2–3 product state `Φ = ψ₁ ⊗ T` (Eqs. (26)–(27)) with `‖ψ₁‖² = 1`:
   `p₀ = |ψ₁(z₀)|²`, `p_⊥ = 1 - p₀`, and
   `⟨C₀ (ψ₁ ⊗ T) | (I₁ ⊗ M) | C₀ (ψ₁ ⊗ T)⟩ = p₀ ⟨U_DMP T | M | U_DMP T⟩ + (1 - p₀) ⟨T | M | T⟩`. -/
theorem dmp_coherent_vs_feedforward_equivalence :
    (∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
      (z₀ : ι₁) (U : Matrix ι₂ ι₂ ℂ) (M : Matrix ι₂ ι₂ ℂ) (Φ : ι₁ × ι₂ → ℂ),
      IsUnitary U →
      let P₀ := opReg1 (ι₂ := ι₂) (ketProj z₀)
      let Pperp := opReg1 (ι₂ := ι₂) (compProj z₀)
      let C₀ := coherentCtrl z₀ U
      let U₂ := opReg2 (ι₁ := ι₁) U
      let M₂ := opReg2 (ι₁ := ι₁) M
      let ψ₀ := U₂.mulVec (P₀.mulVec Φ)
      let ψperp := Pperp.mulVec Φ
      -- 1. Unnormalized branch equality (both `P₀` and `P_⊥`, including zero-probability branches)
      P₀.mulVec (C₀.mulVec Φ) = ψ₀ ∧
      Pperp.mulVec (C₀.mulVec Φ) = ψperp ∧
      -- 2. Branch probability equality & total probability conservation
      normSqC (P₀.mulVec (C₀.mulVec Φ)) = normSqC (P₀.mulVec Φ) ∧
      normSqC (Pperp.mulVec (C₀.mulVec Φ)) = normSqC (Pperp.mulVec Φ) ∧
      normSqC (P₀.mulVec Φ) + normSqC (Pperp.mulVec Φ) = normSqC Φ ∧
      -- 3. Final register-2 observable expectation equality
      innerC (C₀.mulVec Φ) (M₂.mulVec (C₀.mulVec Φ)) =
        innerC ψ₀ (M₂.mulVec ψ₀) + innerC ψperp (M₂.mulVec ψperp)) ∧
    (∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
      (z₀ : ι₁) (U M : Matrix ι₂ ι₂ ℂ) (ψ₁ : ι₁ → ℂ) (T : ι₂ → ℂ),
      IsUnitary U → normSqC ψ₁ = 1 →
      let C₀ := coherentCtrl z₀ U
      let M₂ := opReg2 (ι₁ := ι₁) M
      let p₀ : ℝ := Complex.normSq (ψ₁ z₀)
      normSqC ((opReg1 (ι₂ := ι₂) (ketProj z₀)).mulVec (prodVec ψ₁ T)) = p₀ * normSqC T ∧
      normSqC ((opReg1 (ι₂ := ι₂) (compProj z₀)).mulVec (prodVec ψ₁ T)) = (1 - p₀) * normSqC T ∧
      innerC (C₀.mulVec (prodVec ψ₁ T)) (M₂.mulVec (C₀.mulVec (prodVec ψ₁ T))) =
        (p₀ : ℂ) * innerC (U.mulVec T) (M.mulVec (U.mulVec T)) +
          ((1 - p₀ : ℝ) : ℂ) * innerC T (M.mulVec T)) := by
  refine ⟨?_, ?_⟩
  · intro ι₁ ι₂ _ _ _ _ z₀ U M Φ hU P₀ Pperp C₀ U₂ M₂ ψ₀ ψperp
    have hbr0 : P₀.mulVec (C₀.mulVec Φ) = ψ₀ := by
      ext ⟨a, b⟩
      simp only [P₀, C₀, ψ₀, U₂]
      rw [opReg1_ketProj_apply, coherentCtrl_mulVec_apply, opReg2_mulVec_apply]
      by_cases ha : a = z₀
      · subst ha; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun d _ => by rw [opReg1_ketProj_apply]; simp
      · simp only [ha, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun d _ => by rw [opReg1_ketProj_apply]; simp [ha]
    have hbrP : Pperp.mulVec (C₀.mulVec Φ) = ψperp := by
      ext ⟨a, b⟩
      simp only [Pperp, C₀, ψperp]
      rw [opReg1_compProj_apply, coherentCtrl_mulVec_apply, opReg1_compProj_apply]
      by_cases ha : a = z₀ <;> simp [ha]
    have hp0_eq : normSqC (P₀.mulVec (C₀.mulVec Φ)) = normSqC (P₀.mulVec Φ) := by
      rw [hbr0]
      exact (unitary_preserves_innerC_and_closed U₂ U₂ (opReg2_isUnitary U hU) (opReg2_isUnitary U hU)
        (P₀.mulVec Φ) (P₀.mulVec Φ)).2.2.2
    have hpP_eq : normSqC (Pperp.mulVec (C₀.mulVec Φ)) = normSqC (Pperp.mulVec Φ) := by
      rw [hbrP]
    have hsum_prob : normSqC (P₀.mulVec Φ) + normSqC (Pperp.mulVec Φ) = normSqC Φ := by
      unfold normSqC
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
      simp only [P₀, Pperp]
      rw [opReg1_ketProj_apply, opReg1_compProj_apply]
      by_cases ha : a = z₀ <;> simp [ha]
    have hexp_eq : innerC (C₀.mulVec Φ) (M₂.mulVec (C₀.mulVec Φ)) =
        innerC ψ₀ (M₂.mulVec ψ₀) + innerC ψperp (M₂.mulVec ψperp) := by
      unfold innerC
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
      simp only [M₂, ψ₀, ψperp, U₂, P₀, Pperp, C₀]
      simp_rw [opReg2_mulVec_apply, coherentCtrl_mulVec_apply]
      by_cases ha : a = z₀
      · rw [ha]
        simp only [↓reduceIte]
        have h1 : ∀ d : ι₂, ∑ x : ι₂, U d x * (opReg1 (ι₂ := ι₂) (ketProj z₀)).mulVec Φ (z₀, x) =
            ∑ e : ι₂, U d e * Φ (z₀, e) := fun d =>
          Finset.sum_congr rfl fun e _ => by rw [opReg1_ketProj_apply]; simp
        have h2 : ∀ d : ι₂, (opReg1 (ι₂ := ι₂) (compProj z₀)).mulVec Φ (z₀, d) = 0 := fun d => by
          rw [opReg1_compProj_apply]; simp
        simp_rw [h1, h2]
        simp
      · simp only [ha, ↓reduceIte]
        have h1 : ∀ d : ι₂, ∑ x : ι₂, U d x * (opReg1 (ι₂ := ι₂) (ketProj z₀)).mulVec Φ (a, x) = 0 := fun d =>
          Finset.sum_eq_zero fun e _ => by rw [opReg1_ketProj_apply]; simp [ha]
        have h2 : ∀ d : ι₂, (opReg1 (ι₂ := ι₂) (compProj z₀)).mulVec Φ (a, d) = Φ (a, d) := fun d => by
          rw [opReg1_compProj_apply]; simp [ha]
        simp_rw [h1, h2]
        simp
    exact ⟨hbr0, hbrP, hp0_eq, hpP_eq, hsum_prob, hexp_eq⟩
  · -- Part 2: Specialization to Step 2–3 product state `ψ₁ ⊗ T`
    intro ι₁ ι₂ _ _ _ _ z₀ U M ψ₁ T _hU hψ₁ C₀ M₂ p₀
    have hp0_norm : normSqC ((opReg1 (ι₂ := ι₂) (ketProj z₀)).mulVec (prodVec ψ₁ T)) =
        p₀ * normSqC T := by
      unfold normSqC
      rw [Fintype.sum_prod_type, Finset.sum_eq_single z₀]
      · simp only [p₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [opReg1_ketProj_apply]
        simp [prodVec, Complex.normSq_mul]
      · intro a _ haz
        refine Finset.sum_eq_zero fun b _ => by rw [opReg1_ketProj_apply]; simp [haz]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    have hsum_rest : (∑ a : ι₁, if a = z₀ then (0 : ℝ) else Complex.normSq (ψ₁ a)) = 1 - p₀ := by
      have htot : (∑ a : ι₁, if a = z₀ then (0 : ℝ) else Complex.normSq (ψ₁ a)) +
          (∑ a : ι₁, if a = z₀ then Complex.normSq (ψ₁ a) else 0) = normSqC ψ₁ := by
        unfold normSqC
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      have hsingle : (∑ a : ι₁, if a = z₀ then Complex.normSq (ψ₁ a) else 0) = p₀ := by
        rw [Finset.sum_eq_single z₀]
        · simp [p₀]
        · intro a _ haz; simp [haz]
        · intro h; exact absurd (Finset.mem_univ z₀) h
      linarith
    have hpP_norm : normSqC ((opReg1 (ι₂ := ι₂) (compProj z₀)).mulVec (prodVec ψ₁ T)) =
        (1 - p₀) * normSqC T := by
      unfold normSqC
      rw [Fintype.sum_prod_type]
      calc
        ∑ a : ι₁, ∑ b : ι₂, Complex.normSq ((opReg1 (ι₂ := ι₂) (compProj z₀)).mulVec (prodVec ψ₁ T) (a, b))
          = ∑ a : ι₁, (if a = z₀ then (0 : ℝ) else Complex.normSq (ψ₁ a)) * normSqC T := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : a = z₀
              · subst ha
                simp only [↓reduceIte, zero_mul]
                refine Finset.sum_eq_zero fun b _ => by rw [opReg1_compProj_apply]; simp
              · simp only [ha, ↓reduceIte, normSqC, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by
                  rw [opReg1_compProj_apply]; simp [ha, prodVec, Complex.normSq_mul]
        _ = (∑ a : ι₁, if a = z₀ then (0 : ℝ) else Complex.normSq (ψ₁ a)) * normSqC T := by
              rw [Finset.sum_mul]
        _ = (1 - p₀) * normSqC T := by rw [hsum_rest]
    have hexp : innerC (C₀.mulVec (prodVec ψ₁ T)) (M₂.mulVec (C₀.mulVec (prodVec ψ₁ T))) =
        (p₀ : ℂ) * innerC (U.mulVec T) (M.mulVec (U.mulVec T)) +
          ((1 - p₀ : ℝ) : ℂ) * innerC T (M.mulVec T) := by
      unfold innerC
      rw [Fintype.sum_prod_type]
      have hterm : ∀ a : ι₁,
          ∑ b : ι₂, star (C₀.mulVec (prodVec ψ₁ T) (a, b)) *
            (M₂.mulVec (C₀.mulVec (prodVec ψ₁ T)) (a, b)) =
          if a = z₀ then (p₀ : ℂ) * innerC (U.mulVec T) (M.mulVec (U.mulVec T))
          else (Complex.normSq (ψ₁ a) : ℂ) * innerC T (M.mulVec T) := fun a => by
        by_cases ha : a = z₀
        · rw [ha]
          simp only [↓reduceIte, innerC, Finset.mul_sum, C₀, M₂]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [coherentCtrl_mulVec_apply, opReg2_mulVec_apply]
          simp only [↓reduceIte, prodVec]
          have h1 : ∑ d : ι₂, U b d * (ψ₁ z₀ * T d) = ψ₁ z₀ * U.mulVec T b := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
          have h2 : ∑ d : ι₂, M b d * (coherentCtrl z₀ U).mulVec (prodVec ψ₁ T) (z₀, d) =
              ψ₁ z₀ * M.mulVec (U.mulVec T) b := by
            simp_rw [coherentCtrl_mulVec_apply]
            simp only [↓reduceIte, prodVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
          rw [h1, h2, star_mul']
          have hconj : star (ψ₁ z₀) * ψ₁ z₀ = (p₀ : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          calc
            star (ψ₁ z₀) * star (U.mulVec T b) * (ψ₁ z₀ * M.mulVec (U.mulVec T) b)
              = (star (ψ₁ z₀) * ψ₁ z₀) * (star (U.mulVec T b) * M.mulVec (U.mulVec T) b) := by ring
            _ = (p₀ : ℂ) * (star (U.mulVec T b) * M.mulVec (U.mulVec T) b) := by rw [hconj]
        · simp only [ha, ↓reduceIte, innerC, Finset.mul_sum, C₀, M₂]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [coherentCtrl_mulVec_apply, opReg2_mulVec_apply]
          simp only [ha, ↓reduceIte, prodVec]
          have h2 : ∑ d : ι₂, M b d * (coherentCtrl z₀ U).mulVec (prodVec ψ₁ T) (a, d) =
              ψ₁ a * M.mulVec T b := by
            simp_rw [coherentCtrl_mulVec_apply]
            simp only [ha, ↓reduceIte, prodVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
          rw [h2, star_mul']
          have hconj : star (ψ₁ a) * ψ₁ a = (Complex.normSq (ψ₁ a) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          calc
            star (ψ₁ a) * star (T b) * (ψ₁ a * M.mulVec T b)
              = (star (ψ₁ a) * ψ₁ a) * (star (T b) * M.mulVec T b) := by ring
            _ = (Complex.normSq (ψ₁ a) : ℂ) * (star (T b) * M.mulVec T b) := by rw [hconj]
      simp_rw [hterm]
      have hsplit :
          (∑ a : ι₁,
            if a = z₀ then (p₀ : ℂ) * innerC (U.mulVec T) (M.mulVec (U.mulVec T))
            else (Complex.normSq (ψ₁ a) : ℂ) * innerC T (M.mulVec T)) =
          (p₀ : ℂ) * innerC (U.mulVec T) (M.mulVec (U.mulVec T)) +
            (∑ a : ι₁, if a = z₀ then (0 : ℂ) else (Complex.normSq (ψ₁ a) : ℂ)) *
              innerC T (M.mulVec T) := by
        rw [Finset.sum_mul]
        have h1 : (p₀ : ℂ) * innerC (U.mulVec T) (M.mulVec (U.mulVec T)) =
            ∑ a : ι₁, if a = z₀ then (p₀ : ℂ) * innerC (U.mulVec T) (M.mulVec (U.mulVec T)) else 0 := by
          rw [Finset.sum_eq_single z₀]
          · simp
          · intro a _ haz; simp [haz]
          · intro h; exact absurd (Finset.mem_univ z₀) h
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by by_cases ha : a = z₀ <;> simp [ha]
      have hcast : (∑ a : ι₁, if a = z₀ then (0 : ℂ) else (Complex.normSq (ψ₁ a) : ℂ)) =
          ((1 - p₀ : ℝ) : ℂ) := by
        rw [← hsum_rest]
        push_cast
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [hsplit, hcast]
      rfl
    exact ⟨hp0_norm, hpP_norm, hexp⟩

/-- Single-qubit Pauli-Y rotation matrix `R_Y(θ)` from Table 1 (p. 3). -/
noncomputable def ryMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ),  (Real.cos (θ / 2) : ℂ)]

/-- Single-qubit Pauli-X rotation matrix `R_X(θ)` from Table 1 (p. 3). -/
noncomputable def rxMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -Complex.I * (Real.sin (θ / 2) : ℂ);
     -Complex.I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Printed `4 × 4` `CR_Y(θ)` matrix from Table 1 (p. 3): acts with `R_Y(θ)` on rows/columns
`{1, 3}` (`|01⟩, |11⟩`, i.e., qubit 1 controlling qubit 0!). -/
noncomputable def tab1CRY (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, (Real.cos (θ / 2) : ℂ), 0, -(Real.sin (θ / 2) : ℂ);
     0, 0, 1, 0;
     0, (Real.sin (θ / 2) : ℂ), 0,  (Real.cos (θ / 2) : ℂ)]

/-- Standard `4 × 4` `CNOT` matrix from Table 1 (p. 3): acts with `X` on rows/columns `{2, 3}`
(`|10⟩, |11⟩`, qubit 0 controlling qubit 1). -/
def tab1CNOT : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

/-- Standard `|1⟩`-controlled `R_Y(θ)` with qubit 0 controlling qubit 1 (matching `tab1CNOT` and
Table 1's circuit symbol for `CR_Y`). -/
noncomputable def stdCRY (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, (Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     0, 0, (Real.sin (θ / 2) : ℂ),  (Real.cos (θ / 2) : ℂ)]

/-- **Confirmed Erratum `e001`** (Table 1, p. 3; Section 3.2 Definition 3.6 Eq. (22), p. 5):
1. **Eq. (22) multi-qubit control mismatch (`n = 2` qubits per register, 4 qubits total)**:
   Eq. (22) defines `CU_DMP(θ₄) = ⊗_{c=0}^{n-1} (R_X[c] CR_Y[c, c+n])`, applying pairwise single-qubit
   controls instead of a multi-qubit `|0⟩^{⊗ n}` control. On the non-ground register-1 basis state
   `|0, 1⟩₁ ⊗ |0, 0⟩₂` (which lies in `P_⊥` since `(0, 1) ≠ (0, 0)`), the pairwise `|0⟩`-controlled
   product `C₀ R_Y(π)[0, 2] ⊗ C₀ R_Y(π)[1, 3]` STILL flips register-2 qubit 0 (`|0, 0⟩₂ ↦ |1, 0⟩₂`),
   violating Example 3.1's action `C₀(U_DMP) |1̃⟩₁ |Φ⁻⟩₂ = |1̃⟩₁ |Φ⁻⟩₂`.
2. **Eq. (22) unpaired `R_X[c]` mismatch**: applying `R_X(π)` on register 1 without matching
   `R_X(π)ᴴ` maps `|0⟩₁ ↦ -i |1⟩₁`, annihilating the ground-state projection `P₀ (R_X(π) |0⟩₁) = 0`.
3. **Table 1 `CR_Y` matrix error (p. 3)**: Table 1's `tab1CRY` places `R_Y(θ)` on `{|01⟩, |11⟩}`
   instead of `{|10⟩, |11⟩}` (contradicting both Table 1's `tab1CNOT` immediately below and Table 1's
   own circuit diagram with control on the top wire). At `θ = π`:
   `tab1CRY π |01⟩ = |11⟩ ≠ |01⟩ = stdCRY π |01⟩`, while `tab1CRY π |10⟩ = |10⟩ ≠ |11⟩ = stdCRY π |10⟩`! -/
theorem erratum_e001_eq22_control_mismatch_and_tab1_cry :
    -- 1. Pairwise `|0⟩`-controlled `R_Y(π)` on `n = 2` qubits/register acts non-trivially on non-ground `|0, 1⟩₁ |0, 0⟩₂`
    (let pairwiseCtrl : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
        Matrix.of fun p q =>
          if p.1 = q.1 then
            (if p.1.1 = 0 then ryMat Real.pi p.2.1 q.2.1 else if p.2.1 = q.2.1 then 1 else 0) *
            (if p.1.2 = 0 then ryMat Real.pi p.2.2 q.2.2 else if p.2.2 = q.2.2 then 1 else 0)
          else 0
     let nonGround : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ := basisKet ((0, 1), (0, 0))
     ((0 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (0 : Fin 2)) ∧
     pairwiseCtrl.mulVec nonGround ((0, 1), (1, 0)) = 1 ∧
     pairwiseCtrl.mulVec nonGround ((0, 1), (0, 0)) = 0 ∧
     pairwiseCtrl.mulVec nonGround ≠ nonGround) ∧
    -- 2. Unpaired `R_X(π)` maps `|0⟩` into `|1⟩`, annihilated by `P₀ = |0⟩⟨0|`
    (rxMat Real.pi *ᵥ basisKet (0 : Fin 2) = fun i => if i = 1 then -Complex.I else 0) ∧
    ((ketProj (0 : Fin 2)).mulVec (rxMat Real.pi *ᵥ basisKet (0 : Fin 2)) = 0) ∧
    -- 3. Table 1 `CR_Y(π)` swaps control and target relative to `CNOT` and `stdCRY(π)`
    (tab1CNOT.mulVec (basisKet (1 : Fin 4)) = basisKet (1 : Fin 4) ∧
     tab1CNOT.mulVec (basisKet (2 : Fin 4)) = basisKet (3 : Fin 4) ∧
     stdCRY Real.pi *ᵥ basisKet (1 : Fin 4) = basisKet (1 : Fin 4) ∧
     stdCRY Real.pi *ᵥ basisKet (2 : Fin 4) = basisKet (3 : Fin 4) ∧
     tab1CRY Real.pi *ᵥ basisKet (1 : Fin 4) = basisKet (3 : Fin 4) ∧
     tab1CRY Real.pi *ᵥ basisKet (2 : Fin 4) = basisKet (2 : Fin 4) ∧
     tab1CRY Real.pi ≠ stdCRY Real.pi) := by
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Pairwise `|0⟩`-controlled `R_Y(π)` on `n = 2`
    intro pairwiseCtrl nonGround
    have hne_g : ((0 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (0 : Fin 2)) := by decide
    have h10 : pairwiseCtrl.mulVec nonGround ((0, 1), (1, 0)) = 1 := by
      simp only [Matrix.mulVec, dotProduct, nonGround, basisKet]
      rw [Finset.sum_eq_single ((0, 1), (0, 0))]
      · simp [pairwiseCtrl, ryMat, hcos, hsin]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h00 : pairwiseCtrl.mulVec nonGround ((0, 1), (0, 0)) = 0 := by
      simp only [Matrix.mulVec, dotProduct, nonGround, basisKet]
      rw [Finset.sum_eq_single ((0, 1), (0, 0))]
      · simp [pairwiseCtrl, ryMat, hcos, hsin]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hne : pairwiseCtrl.mulVec nonGround ≠ nonGround := by
      intro h
      have h0 := congr_fun h ((0, 1), (0, 0))
      simp only [nonGround, basisKet, ↓reduceIte] at h0
      rw [h00] at h0
      exact zero_ne_one h0
    exact ⟨hne_g, h10, h00, hne⟩
  · -- Part 2a: `R_X(π) |0⟩ = -i |1⟩`
    ext i
    fin_cases i <;>
      simp [rxMat, basisKet, Matrix.mulVec, dotProduct, hcos, hsin]
  · -- Part 2b: `P₀ (R_X(π) |0⟩) = 0`
    ext i
    fin_cases i <;>
      simp [ketProj, rxMat, basisKet, Matrix.mulVec, dotProduct, hcos, hsin]
  · -- Part 3: Table 1 `CR_Y` vs `CNOT` & `stdCRY`
    have hc1 : tab1CNOT.mulVec (basisKet (1 : Fin 4)) = basisKet (1 : Fin 4) := by
      ext i; fin_cases i <;> simp [tab1CNOT, basisKet, Matrix.mulVec, dotProduct]
    have hc2 : tab1CNOT.mulVec (basisKet (2 : Fin 4)) = basisKet (3 : Fin 4) := by
      ext i; fin_cases i <;> simp [tab1CNOT, basisKet, Matrix.mulVec, dotProduct]
    have hs1 : stdCRY Real.pi *ᵥ basisKet (1 : Fin 4) = basisKet (1 : Fin 4) := by
      ext i; fin_cases i <;>
        simp [stdCRY, basisKet, Matrix.mulVec, dotProduct, hcos, hsin]
    have hs2 : stdCRY Real.pi *ᵥ basisKet (2 : Fin 4) = basisKet (3 : Fin 4) := by
      ext i; fin_cases i <;>
        simp [stdCRY, basisKet, Matrix.mulVec, dotProduct, hcos, hsin]
    have ht1 : tab1CRY Real.pi *ᵥ basisKet (1 : Fin 4) = basisKet (3 : Fin 4) := by
      ext i; fin_cases i <;>
        simp [tab1CRY, basisKet, Matrix.mulVec, dotProduct, hcos, hsin]
    have ht2 : tab1CRY Real.pi *ᵥ basisKet (2 : Fin 4) = basisKet (2 : Fin 4) := by
      ext i; fin_cases i <;>
        simp [tab1CRY, basisKet, Matrix.mulVec, dotProduct, hcos, hsin]
    have hne : tab1CRY Real.pi ≠ stdCRY Real.pi := by
      intro h
      have h1 : tab1CRY Real.pi *ᵥ basisKet (1 : Fin 4) = stdCRY Real.pi *ᵥ basisKet (1 : Fin 4) :=
        congrArg (fun M => M *ᵥ basisKet (1 : Fin 4)) h
      rw [ht1, hs1] at h1
      have h0 := congr_fun h1 (3 : Fin 4)
      simp [basisKet] at h0
    exact ⟨hc1, hc2, hs1, hs2, ht1, ht2, hne⟩

/-! ## Section 3: Live-Register Accounting & Counterexample `e002` (`c003` + `e002`) -/

/-- Register-width schedule record tracking live qubits before M1, qubits released by M1,
live qubits after M1, and peak concurrent qubit demand `max liveBeforeM1 liveAfterM1`. -/
structure RegisterSchedule where
  liveBeforeM1 : ℕ
  releasedByM1 : ℕ
  liveAfterM1 : ℕ

/-- Peak concurrent qubit demand of a two-stage circuit schedule. -/
def RegisterSchedule.peakQubits (s : RegisterSchedule) : ℕ :=
  max s.liveBeforeM1 s.liveAfterM1

/-- Parallel two-register QKSAN circuit of Fig. 5, Fig. 6 & Eqs. (25)–(26) (each register width `n`). -/
def parallelQKSANSchedule (n : ℕ) : RegisterSchedule where
  liveBeforeM1 := n + n
  releasedByM1 := n
  liveAfterM1 := n

/-- Repaired sequential mid-circuit reset-and-reuse schedule (exploiting separability before M1):
execute Register 1 (`n` qubits), measure M1, reset the same `n` qubits, then execute Register 2. -/
def sequentialReuseQKSANSchedule (n : ℕ) : RegisterSchedule where
  liveBeforeM1 := n
  releasedByM1 := n
  liveAfterM1 := n

/-- **Section 4 Fig. 5, Fig. 6 & Eqs. (25)–(27) (pp. 6–7): Live-Register Accounting**:
For any register width `n ≥ 1`:
1. In the parallel two-register circuit of Fig. 5 / Fig. 6 / Eq. (26):
   `liveBeforeM1 = 2 n`, `releasedByM1 = n`, `liveAfterM1 = n` (`liveBeforeM1 - releasedByM1 = liveAfterM1`),
   and `peakQubits = 2 n` (`4` qubits in Fig. 6 for `n = 2`).
2. In the repaired sequential mid-circuit reset-and-reuse schedule (valid because Register 1 and
   Register 2 are unentangled before M1 in Eq. (26)):
   `liveBeforeM1 = n`, `liveAfterM1 = n`, and `peakQubits = n`, achieving the 2× peak-width reduction
   `2 * (sequentialReuseQKSANSchedule n).peakQubits = (parallelQKSANSchedule n).peakQubits`. -/
theorem register_accounting_parallel_vs_sequential_reuse (n : ℕ) :
    (parallelQKSANSchedule n).liveBeforeM1 = 2 * n ∧
    (parallelQKSANSchedule n).releasedByM1 = n ∧
    (parallelQKSANSchedule n).liveAfterM1 = n ∧
    (parallelQKSANSchedule n).liveBeforeM1 - (parallelQKSANSchedule n).releasedByM1 =
      (parallelQKSANSchedule n).liveAfterM1 ∧
    (parallelQKSANSchedule n).peakQubits = 2 * n ∧
    (parallelQKSANSchedule 2).peakQubits = 4 ∧
    (sequentialReuseQKSANSchedule n).peakQubits = n ∧
    2 * (sequentialReuseQKSANSchedule n).peakQubits = (parallelQKSANSchedule n).peakQubits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [parallelQKSANSchedule, sequentialReuseQKSANSchedule, RegisterSchedule.peakQubits] <;>
    omega

/-- **Confirmed Erratum `e002`** (Abstract, p. 1; Section 4 Step 3, p. 7; Fig. 5–6):
Refutes the claim that the parallel Fig. 5 / Fig. 6 / Eq. (26) DMP circuit "slashes the quantum
resource demand for QKSAN in computation by half":
For EVERY `n ≥ 1`, because Step 2 (Eq. (26)) prepares `|Ψ⟩₁ ⊗ |Φ⟩₂` concurrently on two `n`-qubit
registers prior to M1, the peak concurrent qubit demand is `2 n > n = liveAfterM1` (concretely
`4 > 2` in the 4-qubit IBM Qiskit Fig. 6 circuit). Mid-circuit measurement M1 only releases `n`
qubits *after* peak allocation; halving peak width requires sequential mid-circuit reset-and-reuse. -/
theorem erratum_e002_parallel_peak_qubits_not_halved :
    (∀ n : ℕ, 1 ≤ n →
      (parallelQKSANSchedule n).liveAfterM1 < (parallelQKSANSchedule n).peakQubits ∧
      (parallelQKSANSchedule n).peakQubits = 2 * (parallelQKSANSchedule n).liveAfterM1) ∧
    (parallelQKSANSchedule 2).liveAfterM1 = 2 ∧
    (parallelQKSANSchedule 2).peakQubits = 4 ∧
    (parallelQKSANSchedule 2).liveAfterM1 < (parallelQKSANSchedule 2).peakQubits := by
  refine ⟨fun n hn => ?_, ?_, ?_, ?_⟩ <;>
    simp only [parallelQKSANSchedule, RegisterSchedule.peakQubits] <;> omega

/-! ## Section 4: Projector Expectation, Centered Decoder & Counterexample `e003` (`c004` + `e003`) -/

/-- **Repaired Section 4 Step 4–5 Eqs. (28)–(29) (p. 7): Projector Expectation Range & Centered
Threshold Decoder**:
1. For ANY orthogonal projector `P` (`Pᴴ = P, P² = P`) and ANY normalized state `Φ` (`‖Φ‖² = 1`),
   the expectation `E = (⟨Φ | P | Φ⟩).re` satisfies `⟨Φ | P | Φ⟩ = (E : ℂ)` and `0 ≤ E ≤ 1`.
2. Replacing the degenerate decoder `sgn(E)` with a centered threshold decoder `sgn(E - τ)` for
   `τ ∈ (0, 1)` (e.g., `τ = 1/2`, equivalently `sgn(⟨Φ | Z | Φ⟩)` for Pauli `Z = 2 P - I`):
   - Takes `+1` when `E > τ` and `-1` when `E < τ`;
   - On single-qubit eigenstates `|0⟩` (`E = 1`) and `|1⟩` (`E = 0`) under `P₀ = |0⟩⟨0|` and
     `τ = 1/2`, yields exact bipolar predictions `+1` and `-1` with zero squared-error loss on
     labels `y ∈ {+1, -1}` (and `2 E - 1 = ⟨Φ | (2 P₀ - I) | Φ⟩` recovers Pauli-Z expectation). -/
theorem repaired_projector_expectation_and_centered_decoder :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (Φ : ι → ℂ),
      IsOrthoProj P → normSqC Φ = 1 →
      let E : ℝ := (innerC Φ (P.mulVec Φ)).re
      innerC Φ (P.mulVec Φ) = (E : ℂ) ∧ 0 ≤ E ∧ E ≤ 1) ∧
    (∀ {τ E : ℝ}, 0 < τ → τ < 1 →
      (τ < E → realSgn (E - τ) = 1) ∧
      (E < τ → realSgn (E - τ) = -1)) ∧
    (let P₀ : Matrix (Fin 2) (Fin 2) ℂ := ketProj (0 : Fin 2)
     let E0 : ℝ := (innerC (basisKet (0 : Fin 2)) (P₀.mulVec (basisKet (0 : Fin 2)))).re
     let E1 : ℝ := (innerC (basisKet (1 : Fin 2)) (P₀.mulVec (basisKet (1 : Fin 2)))).re
     E0 = 1 ∧ E1 = 0 ∧
     realSgn (E0 - 1 / 2) = 1 ∧ realSgn (E1 - 1 / 2) = -1 ∧
     ((1 : ℝ) - realSgn (E0 - 1 / 2)) ^ 2 + ((-1 : ℝ) - realSgn (E1 - 1 / 2)) ^ 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ P Φ hP hΦ E
    have ⟨hexp, hnn, hle⟩ := orthoProj_expect_eq_normSq P hP Φ
    have hE : E = normSqC (P.mulVec Φ) := by simp [E, hexp]
    rw [hE]
    exact ⟨hexp, hnn, by linarith⟩
  · intro τ E _ _
    constructor
    · intro hlt; unfold realSgn; simp [sub_pos.mpr hlt]
    · intro hlt
      have hneg : E - τ < 0 := sub_neg.mpr hlt
      have hnot : ¬(0 < E - τ) := not_lt_of_gt hneg
      unfold realSgn; simp [hnot, hneg]
  · intro P₀ E0 E1
    have hE0 : E0 = 1 := by
      simp [E0, P₀, innerC, ketProj, basisKet, Matrix.mulVec, dotProduct]
    have hE1 : E1 = 0 := by
      simp [E1, P₀, innerC, ketProj, basisKet, Matrix.mulVec, dotProduct]
    have hs0 : realSgn (E0 - 1 / 2) = 1 := by rw [hE0]; unfold realSgn; norm_num
    have hs1 : realSgn (E1 - 1 / 2) = -1 := by rw [hE1]; unfold realSgn; norm_num
    exact ⟨hE0, hE1, hs0, hs1, by rw [hs0, hs1]; norm_num⟩

/-- **Confirmed Erratum `e003`** (Section 4 Step 4–5 Eqs. (28)–(29), p. 7):
Eq. (28) defines `E = ⟨Φ|₂ P |Φ⟩₂` for a projection operator `P`, and Eq. (29) computes the MSE
cost `f = (1/m) ∑ [y_i - sgn(E)]²`. Because every orthogonal projector satisfies `E ≥ 0`:
1. `realSgn E` NEVER outputs `-1` (`realSgn E = 0 ∨ realSgn E = 1`), so for any bipolar label
   `y = -1`, `(-1 - realSgn E)² ≥ 1` (and `= 4` whenever `E > 0`).
2. For EVERY state with strictly positive overlap `E > 0` — including the explicit normalized
   single-qubit state `|Φ_ε⟩ = (1/10)|0⟩ + (√99/10)|1⟩` whose `|0⟩⟨0|` expectation is `E = 1/100`
   (99% in `|1⟩`!) — `realSgn E = 1` identically!
3. Consequently, on any balanced binary `{0, 1}` dataset (`m = 2 k` examples, `k` with `y = 0` and
   `k` with `y = 1`) where all outputs have nonzero projector overlap `E_i > 0`, Eq. (29)'s decoder
   outputs constant `+1`, misclassifying 100% of class-0 examples and giving exact loss `1/2`! -/
theorem erratum_e003_sign_decoder_nonnegative_projector_degenerate :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (Φ : ι → ℂ),
      IsOrthoProj P →
      let E : ℝ := (innerC Φ (P.mulVec Φ)).re
      0 ≤ E ∧ (realSgn E = 0 ∨ realSgn E = 1) ∧ realSgn E ≠ -1 ∧
      1 ≤ ((-1 : ℝ) - realSgn E) ^ 2 ∧
      (0 < E → realSgn E = 1 ∧ ((-1 : ℝ) - realSgn E) ^ 2 = 4)) ∧
    -- Concrete normalized state `|Φ⟩ = (1/10)|0⟩ + (√99/10)|1⟩` (`E = 1/100 > 0`, yet `sgn(E) = 1`)
    (let Φ : Fin 2 → ℂ := ![(1 / 10 : ℂ), ((Real.sqrt 99 / 10 : ℝ) : ℂ)]
     let P₀ : Matrix (Fin 2) (Fin 2) ℂ := ketProj (0 : Fin 2)
     let E : ℝ := (innerC Φ (P₀.mulVec Φ)).re
     normSqC Φ = 1 ∧ E = 1 / 100 ∧ realSgn E = 1) ∧
    -- Balanced `{0, 1}` dataset (`2 k` samples) with all `E_i > 0`: Eq. (29) loss equals `1/2` identically
    (∀ {k : ℕ} (E : Fin (2 * k) → ℝ),
      1 ≤ k → (∀ i, 0 < E i) →
      let y : Fin (2 * k) → ℝ := fun i => if i.val < k then 0 else 1
      (∑ i : Fin (2 * k), (y i - realSgn (E i)) ^ 2) / ((2 * k : ℕ) : ℝ) = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ P Φ hP E
    have ⟨hexp, hnn, _⟩ := orthoProj_expect_eq_normSq P hP Φ
    have hE0 : 0 ≤ E := by simpa [E, hexp] using hnn
    have hnotneg : ¬(E < 0) := not_lt_of_ge hE0
    have hcases : realSgn E = 0 ∨ realSgn E = 1 := by
      unfold realSgn
      by_cases hpos : 0 < E
      · right; simp [hpos]
      · left; simp [hpos, hnotneg]
    refine ⟨hE0, hcases, ?_, ?_, fun hpos => ?_⟩
    · rcases hcases with h | h <;> linarith
    · rcases hcases with h | h <;> rw [h] <;> norm_num
    · have hs : realSgn E = 1 := by unfold realSgn; simp [hpos]
      exact ⟨hs, by rw [hs]; norm_num⟩
  · intro Φ P₀ E
    have hrt99 : Real.sqrt 99 ^ 2 = 99 := Real.sq_sqrt (by norm_num)
    have hnorm : normSqC Φ = 1 := by
      unfold normSqC
      simp only [Φ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.normSq_ofReal, Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofNat]
      have h1 : (Real.sqrt 99 / 10) * (Real.sqrt 99 / 10) = Real.sqrt 99 ^ 2 / 100 := by ring
      rw [h1, hrt99]
      norm_num
    have hE : E = 1 / 100 := by
      simp [E, P₀, Φ, innerC, ketProj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hs : realSgn E = 1 := by rw [hE]; unfold realSgn; norm_num
    exact ⟨hnorm, hE, hs⟩
  · intro k E hk hEpos y
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    have hs1 : ∀ i : Fin (2 * k), realSgn (E i) = 1 := fun i => by
      unfold realSgn; simp [hEpos i]
    have hterm : ∀ i : Fin (2 * k), (y i - realSgn (E i)) ^ 2 = if i.val < k then 1 else 0 := fun i => by
      rw [hs1 i]; simp only [y]; split_ifs <;> norm_num
    simp_rw [hterm]
    have hsum : (∑ i : Fin (2 * k), if i.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
      rw [← Finset.sum_filter]
      have hcard : ((Finset.univ : Finset (Fin (2 * k))).filter fun i => i.val < k).card = k := by
        have hbij : ((Finset.univ : Finset (Fin (2 * k))).filter fun i => i.val < k).card =
            (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ hab => Fin.ext (congrArg (fun z : Fin k => z.val) hab))
            (fun j _ => ⟨⟨j.val, by omega⟩, by simp [j.isLt], rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    rw [hsum]
    push_cast
    field_simp [ne_of_gt hkpos]

end QatlibQuantumMachineLearning.Papers.QKSAN23
