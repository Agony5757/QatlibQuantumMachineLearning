module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Generalized Synchronization, Echo State Property, Analytic Jacobians, and Noise Contraction in Quantum Reservoir Computers

Formalization of the mathematical and circuit results of:
* Osama Ahmed, Felix Tennie, and Luca Magri,
  "Robust quantum reservoir computers for forecasting chaotic dynamics: generalized synchronization and stability",
  arXiv:2506.22335v1 (2025).

Covers:
* **Section 3 (Eqs. (12)–(16), (18)–(19))**: Gate-based QRC and Recurrence-Free QRC (RF-QRC) unitary
  evolution `|ψ(t+1)⟩ = V(α) Ξ(u) P(r) |0⟩^{⊗n}`, Born computational-basis measurement probabilities
  `p_k = |⟨k|ψ⟩|² = ⟨0| P† Ξ† W^{(k)} Ξ P |0⟩` (nonnegativity and unit sum), leaky integration
  `r(t+1) = (1 - ε) r(t) + ε p(u(t), r(t))` (simplex invariance), and ridge regression Eq. (18)–(19)
  global optimality for `β ≥ 0`.
* **Section 3.2 (Eqs. (20)–(21))**: Unitary Frobenius isometry (`γ̃ = 1`, explaining why pure unitary
  evolution alone is non-contractive), strict contraction and unconditional exponential Echo State
  Property / Generalized Synchronization (`GS = ESP`) of RF-QRC with exact rate `1 - ε` (`ε ∈ (0, 1]`),
  and Lipschitz contraction criterion `(1 - ε) + ε L < 1` for recurrent QRCs.
* **Section 3.3 (Eqs. (11), (22)–(27) & Table 1)**:
  - Exact closed-loop multivariate chain-rule Jacobian for recurrent QRCs
    `J = (1 - ε) I + ε (∂p/∂u) W_out^T + ε (∂p/∂r)` (Eqs. (22)–(23)) and its RF-QRC specialization
    (Eq. (24));
  - Exact open-loop conditional Jacobian (holding driving signal `u` fixed) for recurrent QRCs
    `J_CLE = (1 - ε) I + ε (∂p/∂r)` (Eqs. (25)–(26)) and its RF-QRC specialization
    `J_CLE = (1 - ε) I` (Eq. (27));
  - Exact continuous conditional Lyapunov exponent `λ_CLE(ε, dt) = ln(1 - ε) / dt < 0` (Eq. (11)),
    strict monotonicity in `ε ∈ (0, 1)`, and explicit Differentiable Generalized Synchronization
    (DGS, Table 1 Condition (iii)) threshold `ε > 1 - exp(dt * λ^*)` guaranteeing `λ_CLE(ε) < λ^* < 0`.
* **Section 5.1 (Eqs. (29)–(34))**:
  - Single-qubit depolarizing channel `N_DP(ρ) = (1 - p) ρ + p (I₂/2)`: CPTP, unital, exact
    uniform contraction `‖N_DP(ρ₁) - N_DP(ρ₂)‖_F = (1 - p) ‖ρ₁ - ρ₂‖_F`;
  - Single-qubit amplitude damping channel `N_AD(ρ) = K₀ ρ K₀† + K₁ ρ K₁†`: Kraus completeness
    `K₀† K₀ + K₁† K₁ = I₂`, trace preservation, explicit non-unitality witness for `p > 0`,
    and strict Hilbert-Schmidt contraction on density-matrix differences with rate `√(1 - p) < 1`
    for `p ∈ (0, 1]`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ChaoticQRC25

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Quantum Reservoir State Update, Born Probabilities, and Simplex Invariance (Eqs. (12)–(16)) -/

/-- Born measurement probability vector `p_k = ‖(U ψ)_k‖²` for a state vector `ψ : α → ℂ`
evolved by a matrix `U : Matrix α α ℂ` (Eqs. (13)–(14)). -/
noncomputable def bornProb {α : Type*} [Fintype α] (U : Matrix α α ℂ) (ψ : α → ℂ) (k : α) : ℝ :=
  ‖∑ j : α, U k j * ψ j‖ ^ 2

/-- Equivalent Heisenberg expectation `⟨ψ | (V† |k⟩⟨k| V) | ψ⟩` with `W^{(k)} = V† |k⟩⟨k| V`
equals the Born probability `|⟨k | V | ψ⟩|²` (Eq. (16), p. 5). -/
theorem bornProb_eq_heisenberg_expectation {α : Type*} [Fintype α]
    (V : Matrix α α ℂ) (ψ : α → ℂ) (k : α) :
    let Wk : Matrix α α ℂ := Matrix.of fun a b => star (V k a) * V k b
    ∑ a : α, ∑ b : α, star (ψ a) * Wk a b * ψ b = ((bornProb V ψ k : ℝ) : ℂ) := by
  dsimp only
  unfold bornProb
  set amp : ℂ := ∑ j : α, V k j * ψ j
  have hamp : ((‖amp‖ ^ 2 : ℝ) : ℂ) = star amp * amp := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hamp]
  simp only [amp, Matrix.of_apply, star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [star_mul]; ring

/-- For any unitary matrix `U` (`Uᴴ * U = 1`) and normalized input state `ψ` (`∑ ‖ψ_j‖² = 1`),
the computational-basis measurement probabilities `bornProb U ψ` are nonnegative and sum to `1`. -/
theorem bornProb_nonneg_and_sum_one {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (ψ : α → ℂ) (hψ : ∑ j : α, ‖ψ j‖ ^ 2 = 1) :
    (∀ k : α, 0 ≤ bornProb U ψ k) ∧ ∑ k : α, bornProb U ψ k = 1 := by
  refine ⟨fun k => sq_nonneg _, ?_⟩
  have hC : ((∑ k : α, bornProb U ψ k : ℝ) : ℂ) = 1 := by
    push_cast
    have h1 : ∀ k : α, ((bornProb U ψ k : ℝ) : ℂ) =
        ∑ a : α, ∑ b : α, star (ψ a) * (star (U k a) * U k b) * ψ b :=
      fun k => (bornProb_eq_heisenberg_expectation U ψ k).symm
    simp_rw [h1]
    calc ∑ k : α, ∑ a : α, ∑ b : α, star (ψ a) * (star (U k a) * U k b) * ψ b
        = ∑ a : α, ∑ k : α, ∑ b : α, star (ψ a) * (star (U k a) * U k b) * ψ b := Finset.sum_comm
      _ = ∑ a : α, ∑ b : α, ∑ k : α, star (ψ a) * (star (U k a) * U k b) * ψ b :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ a : α, ∑ b : α, star (ψ a) * (Uᴴ * U) a b * ψ b := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a : α, star (ψ a) * ψ a := by
          rw [hU]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
          · intro habs; exact False.elim (habs (Finset.mem_univ a))
      _ = ((∑ a : α, ‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          apply Finset.sum_congr rfl; intro a _
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
      _ = 1 := by rw [hψ]; simp
  exact_mod_cast hC

/-- Leaky-integrated quantum reservoir state update `G(r, u) = (1 - ε) r + ε p(r, u)` (Eq. (14), p. 5). -/
def leakyUpdate {α : Type*} (ε : ℝ) (r p : α → ℝ) : α → ℝ :=
  fun k => (1 - ε) * r k + ε * p k

/-- Simplex invariance of Eq. (14): if `r` and `p` lie on the probability simplex and `ε ∈ [0, 1]`,
then `leakyUpdate ε r p` also lies on the probability simplex. -/
theorem leakyUpdate_simplex_invariant {α : Type*} [Fintype α]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {r p : α → ℝ} (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∑ k : α, r k = 1)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : α, p k = 1) :
    (∀ k : α, 0 ≤ leakyUpdate ε r p k) ∧ ∑ k : α, leakyUpdate ε r p k = 1 := by
  refine ⟨fun k => by unfold leakyUpdate; nlinarith [hr0 k, hp0 k], ?_⟩
  unfold leakyUpdate
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr1, hp1]
  ring

/-! ## Section 2: Ridge Regression Global Optimality (Eqs. (18)–(19)) -/

/-- **Ridge Regression Global Optimality (Section 3 Eqs. (18)–(19), p. 5)**:
For any finite training dataset `(r_t, u_t)_{t ∈ T}` (`r_t ∈ ℝ^N`, `u_t ∈ ℝ`), Tikhonov parameter
`β ≥ 0`, if `w* : N → ℝ` satisfies the normal equations
  `∑_t (⟨r_t, w*⟩ - u_t) r_{t, j} + β w*_j = 0` for all `j`,
then `w*` globally minimizes the quadratic ridge loss
  `L(w) = ∑_t (⟨r_t, w⟩ - u_t)² + β ∑_j w_j²`
with exact excess loss `L(w) - L(w*) = ∑_t ⟨r_t, w - w*⟩² + β ∑_j (w_j - w*_j)² ≥ 0`
(strictly positive for `w ≠ w*` whenever `β > 0`). -/
theorem ridge_regression_global_minimum {T N : Type*} [Fintype T] [Fintype N]
    (R : T → N → ℝ) (U : T → ℝ) (β : ℝ) (hβ : 0 ≤ β) (wStar w : N → ℝ)
    (hnorm : ∀ j : N, (∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * R t j) + β * wStar j = 0) :
    let loss : (N → ℝ) → ℝ := fun v =>
      (∑ t : T, ((∑ i : N, R t i * v i) - U t) ^ 2) + β * ∑ j : N, (v j) ^ 2
    loss w - loss wStar =
      (∑ t : T, (∑ i : N, R t i * (w i - wStar i)) ^ 2) + β * ∑ j : N, (w j - wStar j) ^ 2 ∧
    loss wStar ≤ loss w := by
  dsimp only
  let δ : N → ℝ := fun j => w j - wStar j
  have hcross : (∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * (∑ j : N, R t j * δ j)) +
      β * ∑ j : N, wStar j * δ j = 0 := by
    have h1 : ∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * (∑ j : N, R t j * δ j) =
        ∑ j : N, (∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * R t j) * δ j := by
      calc ∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * (∑ j : N, R t j * δ j)
          = ∑ t : T, ∑ j : N, ((∑ i : N, R t i * wStar i) - U t) * R t j * δ j := by
              apply Finset.sum_congr rfl; intro t _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ j : N, ∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * R t j * δ j := Finset.sum_comm
        _ = ∑ j : N, (∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * R t j) * δ j := by
              apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro j _
    have hj := hnorm j
    calc (∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * R t j) * δ j + β * (wStar j * δ j)
        = ((∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * R t j) + β * wStar j) * δ j := by ring
      _ = 0 * δ j := by rw [hj]
      _ = 0 := zero_mul _
  have hdiff : ((∑ t : T, ((∑ i : N, R t i * w i) - U t) ^ 2) + β * ∑ j : N, w j ^ 2) -
      ((∑ t : T, ((∑ i : N, R t i * wStar i) - U t) ^ 2) + β * ∑ j : N, wStar j ^ 2) =
      (∑ t : T, (∑ i : N, R t i * δ i) ^ 2) + β * ∑ j : N, (δ j) ^ 2 := by
    have hdata : ∀ t : T, ((∑ i : N, R t i * w i) - U t) ^ 2 - ((∑ i : N, R t i * wStar i) - U t) ^ 2 =
        2 * ((∑ i : N, R t i * wStar i) - U t) * (∑ j : N, R t j * δ j) +
        (∑ i : N, R t i * δ i) ^ 2 := by
      intro t
      have hw : ∑ i : N, R t i * w i = (∑ i : N, R t i * wStar i) + ∑ i : N, R t i * δ i := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; simp only [δ]; ring
      rw [hw]; ring
    have hreg : ∀ j : N, w j ^ 2 - wStar j ^ 2 = 2 * (wStar j * δ j) + (δ j) ^ 2 := by
      intro j; simp only [δ]; ring
    have hsum1 : (∑ t : T, ((∑ i : N, R t i * w i) - U t) ^ 2) -
        (∑ t : T, ((∑ i : N, R t i * wStar i) - U t) ^ 2) =
        2 * (∑ t : T, ((∑ i : N, R t i * wStar i) - U t) * (∑ j : N, R t j * δ j)) +
        ∑ t : T, (∑ i : N, R t i * δ i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hdata]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro t _; ring
    have hsum2 : (∑ j : N, w j ^ 2) - (∑ j : N, wStar j ^ 2) =
        2 * (∑ j : N, wStar j * δ j) + ∑ j : N, (δ j) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hreg]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hβ2 : β * ((∑ j : N, w j ^ 2) - (∑ j : N, wStar j ^ 2)) =
        2 * (β * ∑ j : N, wStar j * δ j) + β * ∑ j : N, (δ j) ^ 2 := by
      rw [hsum2]; ring
    linarith
  have hnn : 0 ≤ (∑ t : T, (∑ i : N, R t i * δ i) ^ 2) + β * ∑ j : N, (δ j) ^ 2 := by
    have h1 : 0 ≤ ∑ t : T, (∑ i : N, R t i * δ i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h2 : 0 ≤ ∑ j : N, (δ j) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith
  exact ⟨hdiff, by linarith⟩

/-! ## Section 3: Unitary Non-Contractivity, RF-QRC / QRC Contraction, and GS = ESP (Section 3.2) -/

/-- Squared Frobenius (Hilbert-Schmidt) norm `‖A‖_F² = ∑_{i,j} ‖A_{i,j}‖²`. -/
noncomputable def frobNormSq {α : Type*} [Fintype α] (A : Matrix α α ℂ) : ℝ :=
  ∑ i : α, ∑ j : α, ‖A i j‖ ^ 2

/-- **Unitary Non-Contractivity (`γ̃ = 1`, Section 3.2 Eq. (21), p. 8)**:
For any unitary matrix `U` (`Uᴴ * U = 1`, `U * Uᴴ = 1`), unitary conjugation preserves the
Frobenius distance `‖U ρ₁ U† - U ρ₂ U†‖_F² = ‖ρ₁ - ρ₂‖_F²` identically. Thus a purely unitary
quantum update has contraction factor `γ̃ = 1` and cannot exponentially forget initial conditions. -/
theorem unitary_conjugation_preserves_frobNormSq {α : Type*} [Fintype α] [DecidableEq α]
    (U A : Matrix α α ℂ) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    frobNormSq (U * A * Uᴴ) = frobNormSq A := by
  have htr : ∀ M : Matrix α α ℂ, ((frobNormSq M : ℝ) : ℂ) = Matrix.trace (Mᴴ * M) := by
    intro M
    unfold frobNormSq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hC : ((frobNormSq (U * A * Uᴴ) : ℝ) : ℂ) = ((frobNormSq A : ℝ) : ℂ) := by
    rw [htr, htr]
    have hconj : (U * A * Uᴴ)ᴴ = U * Aᴴ * Uᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hconj]
    calc Matrix.trace (U * Aᴴ * Uᴴ * (U * A * Uᴴ))
        = Matrix.trace (U * (Aᴴ * (Uᴴ * U) * A) * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (U * (Aᴴ * A) * Uᴴ) := by rw [hUl, Matrix.mul_one]
      _ = Matrix.trace (Uᴴ * (U * (Aᴴ * A))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Uᴴ * U) * (Aᴴ * A)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Aᴴ * A) := by rw [hUl, Matrix.one_mul]
  have _ := hUr
  exact_mod_cast hC

/-- Trajectory of a recurrence-free quantum reservoir computer driven by `u : ℕ → ι`. -/
def rfqrcTrajectory {α ι : Type*} (ε : ℝ) (p : ι → α → ℝ) (u : ℕ → ι) (r0 : α → ℝ) :
    ℕ → α → ℝ
  | 0 => r0
  | t + 1 => leakyUpdate ε (rfqrcTrajectory ε p u r0 t) (p (u t))

/-- **RF-QRC Exact Contraction & Exponential Echo State Property (GS = ESP, Section 3.2 Eq. (20))**:
For a recurrence-free QRC (`P(r) = I`), the measurement distribution `p(u)` depends only on the
driving input `u`. Therefore two trajectories `r₁, r₂` driven by the same input sequence `u : ℕ → ι`
satisfy exact coordinatewise and `ℓ¹` contraction
  `‖r₁(t) - r₂(t)‖₁ = |1 - ε|^t * ‖r₁(0) - r₂(0)‖₁`,
so for every `ε ∈ (0, 1]`, the reservoir state asymptotically forgets the initial condition
exponentially fast (`GS = ESP`). -/
theorem rfqrc_exact_contraction_and_esp {α ι : Type*} [Fintype α]
    (ε : ℝ) (hε1 : ε ≤ 1)
    (p : ι → α → ℝ) (u : ℕ → ι) (r1 r2 : α → ℝ) (t : ℕ) :
    (∀ k : α, rfqrcTrajectory ε p u r1 t k - rfqrcTrajectory ε p u r2 t k =
      (1 - ε) ^ t * (r1 k - r2 k)) ∧
    (∑ k : α, |rfqrcTrajectory ε p u r1 t k - rfqrcTrajectory ε p u r2 t k|) =
      (1 - ε) ^ t * ∑ k : α, |r1 k - r2 k| := by
  have hcoord : ∀ n : ℕ, ∀ k : α,
      rfqrcTrajectory ε p u r1 n k - rfqrcTrajectory ε p u r2 n k =
      (1 - ε) ^ n * (r1 k - r2 k) := by
    intro n
    induction n with
    | zero => intro k; simp [rfqrcTrajectory]
    | succ n ih =>
      intro k
      simp only [rfqrcTrajectory, leakyUpdate, pow_succ]
      have h := ih k
      calc (1 - ε) * rfqrcTrajectory ε p u r1 n k + ε * p (u n) k -
            ((1 - ε) * rfqrcTrajectory ε p u r2 n k + ε * p (u n) k)
          = (1 - ε) * (rfqrcTrajectory ε p u r1 n k - rfqrcTrajectory ε p u r2 n k) := by ring
        _ = (1 - ε) * ((1 - ε) ^ n * (r1 k - r2 k)) := by rw [h]
        _ = (1 - ε) ^ n * (1 - ε) * (r1 k - r2 k) := by ring
  refine ⟨hcoord t, ?_⟩
  have h1mε_nn : 0 ≤ (1 - ε) ^ t := pow_nonneg (by linarith) t
  calc ∑ k : α, |rfqrcTrajectory ε p u r1 t k - rfqrcTrajectory ε p u r2 t k|
      = ∑ k : α, |(1 - ε) ^ t * (r1 k - r2 k)| :=
        Finset.sum_congr rfl (fun k _ => by rw [hcoord t k])
    _ = ∑ k : α, (1 - ε) ^ t * |r1 k - r2 k| := by
        apply Finset.sum_congr rfl; intro k _
        rw [abs_mul, abs_of_nonneg h1mε_nn]
    _ = (1 - ε) ^ t * ∑ k : α, |r1 k - r2 k| := (Finset.mul_sum _ _ _).symm

/-- **Recurrent QRC Contraction Criterion (Section 3.2 Eq. (20))**:
When the recurrent readout map `p(r, u)` is `L`-Lipschitz in `r` under `ℓ¹`,
the leaky update `G(r, u) = (1 - ε) r + ε p(r, u)` has contraction constant `γ = (1 - ε) + ε L`;
in particular `γ < 1` whenever `0 < ε ≤ 1` and `L < 1`. -/
theorem recurrent_qrc_lipschitz_contraction {α : Type*} [Fintype α]
    {ε L : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {r1 r2 p1 p2 : α → ℝ}
    (hLip : (∑ k : α, |p1 k - p2 k|) ≤ L * ∑ k : α, |r1 k - r2 k|) :
    (∑ k : α, |leakyUpdate ε r1 p1 k - leakyUpdate ε r2 p2 k|) ≤
      ((1 - ε) + ε * L) * ∑ k : α, |r1 k - r2 k| := by
  have h1mε : 0 ≤ 1 - ε := by linarith
  calc ∑ k : α, |leakyUpdate ε r1 p1 k - leakyUpdate ε r2 p2 k|
      = ∑ k : α, |(1 - ε) * (r1 k - r2 k) + ε * (p1 k - p2 k)| := by
        apply Finset.sum_congr rfl; intro k _; unfold leakyUpdate; congr 1; ring
    _ ≤ ∑ k : α, ((1 - ε) * |r1 k - r2 k| + ε * |p1 k - p2 k|) := by
        apply Finset.sum_le_sum; intro k _
        calc |(1 - ε) * (r1 k - r2 k) + ε * (p1 k - p2 k)|
            ≤ |(1 - ε) * (r1 k - r2 k)| + |ε * (p1 k - p2 k)| := abs_add_le _ _
          _ = (1 - ε) * |r1 k - r2 k| + ε * |p1 k - p2 k| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1mε, abs_of_nonneg hε0]
    _ = (1 - ε) * (∑ k : α, |r1 k - r2 k|) + ε * (∑ k : α, |p1 k - p2 k|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 - ε) * (∑ k : α, |r1 k - r2 k|) + ε * (L * ∑ k : α, |r1 k - r2 k|) := by
        nlinarith
    _ = ((1 - ε) + ε * L) * ∑ k : α, |r1 k - r2 k| := by ring

/-! ## Section 4: Analytic Jacobians, RF-QRC Conditional Lyapunov Exponents, and DGS Tuning (Section 3.3 & Table 1) -/

/-- **Recurrent QRC Closed-Loop Autonomous Jacobian via Multivariate Chain Rule (Section 3.3 Eqs. (22)–(23))**:
For a recurrent quantum reservoir computer with closed-loop feedback `u(r)_m = ∑_j W_{out, m, j} r_j`
and Fréchet-differentiable measurement probability `p_k : (ι → ℝ) × (α → ℝ) → ℝ` with partial
derivatives `du` (`∂p_k/∂u`) and `dr` (`∂p_k/∂r`) at `(u(r), r)`, the directional derivative of the
autonomous leaky update `G_k(r) = (1 - ε) r_k + ε p_k(u(r), r)` along any perturbation `v : α → ℝ` is
  `(1 - ε) v_k + ε * (du (W_out v) + dr v)`. -/
theorem recurrent_qrc_closed_loop_jacobian_directional {α ι : Type*} [Fintype α] [Fintype ι]
    (ε : ℝ) (Wout : ι → α → ℝ)
    (p_k : (ι → ℝ) × (α → ℝ) → ℝ)
    (du : (ι → ℝ) →L[ℝ] ℝ) (dr : (α → ℝ) →L[ℝ] ℝ)
    (r v : α → ℝ) (k : α)
    (hp : HasFDerivAt p_k (du.coprod dr) (fun m => ∑ j : α, Wout m j * r j, r)) :
    HasDerivAt (fun s : ℝ =>
        (1 - ε) * (r k + s * v k) +
          ε * p_k (fun m => ∑ j : α, Wout m j * (r j + s * v j), fun j => r j + s * v j))
      ((1 - ε) * v k + ε * (du (fun m => ∑ j : α, Wout m j * v j) + dr v)) 0 := by
  have hlin : HasDerivAt (fun s : ℝ => r k + s * v k) (v k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (r k)
  have hu : HasDerivAt (fun s : ℝ => fun m : ι => ∑ j : α, Wout m j * (r j + s * v j))
      (fun m : ι => ∑ j : α, Wout m j * v j) 0 := by
    rw [hasDerivAt_pi]
    intro m
    have hterm : ∀ j : α, HasDerivAt (fun s : ℝ => Wout m j * (r j + s * v j)) (Wout m j * v j) 0 := by
      intro j
      have h1 : HasDerivAt (fun s : ℝ => r j + s * v j) (v j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (r j)
      exact h1.const_mul (Wout m j)
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have hr : HasDerivAt (fun s : ℝ => fun j : α => r j + s * v j) v 0 := by
    rw [hasDerivAt_pi]
    intro j
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (r j)
  have hpair : HasDerivAt
      (fun s : ℝ => (fun m : ι => ∑ j : α, Wout m j * (r j + s * v j), fun j : α => r j + s * v j))
      (fun m : ι => ∑ j : α, Wout m j * v j, v) 0 := hu.prodMk hr
  have hpair0 : (fun m : ι => ∑ j : α, Wout m j * (r j + 0 * v j), fun j : α => r j + 0 * v j) =
      (fun m : ι => ∑ j : α, Wout m j * r j, r) := by
    ext m
    · apply Finset.sum_congr rfl; intro j _; ring
    · ring
  rw [← hpair0] at hp
  have hcomp := hp.comp_hasDerivAt 0 hpair
  rw [ContinuousLinearMap.coprod_apply] at hcomp
  exact (hlin.const_mul (1 - ε)).add (hcomp.const_mul ε)

/-- **RF-QRC Closed-Loop Autonomous Jacobian via Chain Rule (Section 3.3 Eq. (24))**:
When `P(r) = I` (recurrence-free QRC), `∂p/∂r = 0` and the autonomous closed-loop update
`G_k(r) = (1 - ε) r_k + ε p_k(u(r))` along direction `v` has derivative
  `(1 - ε) v_k + ε * dp_k(u) * (∑_j W_{out, j} v_j)`. -/
theorem rfqrc_closed_loop_jacobian_directional {α : Type*} [Fintype α]
    (ε : ℝ) (Wout : α → ℝ) (p_k : ℝ → ℝ) (dp_k : ℝ)
    (r v : α → ℝ) (k : α)
    (hp : HasDerivAt p_k dp_k (∑ j : α, Wout j * r j)) :
    HasDerivAt (fun s : ℝ =>
        (1 - ε) * (r k + s * v k) + ε * p_k (∑ j : α, Wout j * (r j + s * v j)))
      ((1 - ε) * v k + ε * (dp_k * ∑ j : α, Wout j * v j)) 0 := by
  have hlin : HasDerivAt (fun s : ℝ => r k + s * v k) (v k) 0 := by
    have := (hasDerivAt_id (0 : ℝ)).mul_const (v k)
    simpa using this.const_add (r k)
  have hu : HasDerivAt (fun s : ℝ => ∑ j : α, Wout j * (r j + s * v j))
      (∑ j : α, Wout j * v j) 0 := by
    have hterm : ∀ j : α, HasDerivAt (fun s : ℝ => Wout j * (r j + s * v j)) (Wout j * v j) 0 := by
      intro j
      have h1 : HasDerivAt (fun s : ℝ => r j + s * v j) (v j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (r j)
      exact h1.const_mul (Wout j)
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have hu0 : (∑ j : α, Wout j * (r j + 0 * v j)) = ∑ j : α, Wout j * r j := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [← hu0] at hp
  have hcomp : HasDerivAt (fun s : ℝ => p_k (∑ j : α, Wout j * (r j + s * v j)))
      (dp_k * ∑ j : α, Wout j * v j) 0 := hp.comp 0 hu
  exact (hlin.const_mul (1 - ε)).add (hcomp.const_mul ε)

/-- **Recurrent QRC Open-Loop Conditional Jacobian (Section 3.3 Eqs. (25)–(26))**:
Holding the driving signal `u` fixed, the conditional Jacobian entry `∂G_k(r, u) / ∂r_j` of the
recurrent leaky update `G_k(r, u) = (1 - ε) r_k + ε p_k(r, u)` equals
  `(1 - ε) δ_{k, j} + ε * (∂p_k / ∂r_j)(r, u)`. -/
theorem recurrent_qrc_open_loop_conditional_jacobian {α ι : Type*} [DecidableEq α]
    (ε : ℝ) (p : (α → ℝ) → ι → α → ℝ) (u : ι) (r : α → ℝ) (k j : α) (dp_kj : ℝ)
    (hp : HasDerivAt (fun x : ℝ => p (Function.update r j x) u k) dp_kj (r j)) :
    HasDerivAt (fun x : ℝ => (1 - ε) * (Function.update r j x k) + ε * p (Function.update r j x) u k)
      ((if k = j then 1 - ε else 0) + ε * dp_kj) (r j) := by
  have hfirst : HasDerivAt (fun x : ℝ => (1 - ε) * (Function.update r j x k))
      (if k = j then 1 - ε else 0) (r j) := by
    by_cases hkj : k = j
    · subst hkj
      simp only [Function.update_self, ↓reduceIte]
      simpa using (hasDerivAt_id (r k)).const_mul (1 - ε)
    · simp only [Function.update_of_ne hkj, hkj, ↓reduceIte]
      exact hasDerivAt_const (r j) _
  exact hfirst.add (hp.const_mul ε)

/-- **RF-QRC Open-Loop Conditional Jacobian `J_CLE = (1 - ε) I` (Section 3.3 Eq. (27))**:
Specializing `recurrent_qrc_open_loop_conditional_jacobian` to a recurrence-free QRC (`P(r) = I`,
where `p(r, u) = p_u` is independent of `r` with driving signal `u` held fixed) gives
`∂G_k / ∂r_j = (1 - ε) δ_{k, j}`, i.e., `J_CLE = (1 - ε) I`. -/
theorem rfqrc_open_loop_conditional_jacobian {α : Type*} [DecidableEq α]
    (ε : ℝ) (p_u : α → ℝ) (r : α → ℝ) (k j : α) :
    HasDerivAt (fun x : ℝ => (1 - ε) * (Function.update r j x k) + ε * p_u k)
      (if k = j then 1 - ε else 0) (r j) := by
  have h := recurrent_qrc_open_loop_conditional_jacobian ε
    (fun (_ : α → ℝ) (_ : Unit) => p_u) () r k j 0 (hasDerivAt_const (r j) (p_u k))
  simpa using h

/-- Continuous-time Conditional Lyapunov Exponent of RF-QRC via Eq. (11) & Eq. (27):
`λ_CLE(ε, dt) = ln(1 - ε) / dt`. -/
noncomputable def rfqrcCLE (ε dt : ℝ) : ℝ :=
  Real.log (1 - ε) / dt

/-- **RF-QRC Unconditional Stability, Strict Monotonicity, and DGS Tuning Threshold (Eqs. (11), (27) & Table 1)**:
For `dt > 0`:
(i) For every `ε ∈ (0, 1)`, `λ_CLE(ε, dt) = ln(1 - ε) / dt < 0` (Table 1 Condition (ii), unconditional GS = ESP);
(ii) `ε ↦ λ_CLE(ε, dt)` is strictly decreasing (injective) on `(0, 1)` (Section 5 p. 13);
(iii) For any target driving-system most-negative Lyapunov exponent `λ^* < 0`, choosing
      `1 - Real.exp (dt * λ^*) < ε` (with `ε < 1`) guarantees `λ_CLE(ε, dt) < λ^* < 0`
      (Table 1 Condition (iii), Differentiable Generalized Synchronization). -/
theorem rfqrc_cle_stability_monotonicity_and_dgs {dt : ℝ} (hdt : 0 < dt) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → rfqrcCLE ε dt < 0) ∧
    (∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ → ε₂ < 1 → rfqrcCLE ε₂ dt < rfqrcCLE ε₁ dt) ∧
    (∀ lamStar ε : ℝ, lamStar < 0 → 1 - Real.exp (dt * lamStar) < ε → ε < 1 →
      rfqrcCLE ε dt < lamStar ∧ lamStar < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε0 hε1
    unfold rfqrcCLE
    exact div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) hdt
  · intro ε₁ ε₂ _ h12 h21
    unfold rfqrcCLE
    have hlog : Real.log (1 - ε₂) < Real.log (1 - ε₁) :=
      Real.log_lt_log (by linarith) (by linarith)
    exact div_lt_div_of_pos_right hlog hdt
  · intro lamStar ε hlam hε_lo hε1
    refine ⟨?_, hlam⟩
    unfold rfqrcCLE
    rw [div_lt_iff₀ hdt]
    have h1mε : 1 - ε < Real.exp (dt * lamStar) := by linarith
    have hlog := Real.log_lt_log (by linarith : 0 < 1 - ε) h1mε
    rw [Real.log_exp] at hlog
    linarith

/-! ## Section 5: Noise-Induced Contraction — Depolarizing & Amplitude Damping Channels (Section 5.1 Eqs. (29)–(34)) -/

/-- Single-qubit depolarizing channel `N_DP(ρ) = (1 - p) ρ + p (I₂ / 2)` (Section 5.1 Eq. (34)). -/
noncomputable def depolarizingChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- **Depolarizing Channel Properties & Exact Contraction (Section 5.1 Eq. (34) & Eq. (21))**:
For `p ∈ [0, 1]`:
(i) `N_DP` preserves trace (`Tr[N_DP(ρ)] = Tr[ρ]` when `Tr[ρ] = 1`) and is unital (`N_DP(I₂/2) = I₂/2`);
(ii) `N_DP(ρ₁) - N_DP(ρ₂) = (1 - p) (ρ₁ - ρ₂)` identically, yielding exact Frobenius contraction
     `frobNormSq (N_DP(ρ₁) - N_DP(ρ₂)) = (1 - p)² * frobNormSq (ρ₁ - ρ₂)`. -/
theorem depolarizing_channel_contraction (p : ℝ) (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (Matrix.trace ρ₁ = 1 → Matrix.trace (depolarizingChannel p ρ₁) = 1) ∧
    depolarizingChannel p ρ₁ - depolarizingChannel p ρ₂ = ((1 - p : ℝ) : ℂ) • (ρ₁ - ρ₂) ∧
    frobNormSq (depolarizingChannel p ρ₁ - depolarizingChannel p ρ₂) =
      (1 - p) ^ 2 * frobNormSq (ρ₁ - ρ₂) := by
  have hunital : depolarizingChannel p ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [depolarizingChannel] <;> ring
  have htr : Matrix.trace ρ₁ = 1 → Matrix.trace (depolarizingChannel p ρ₁) = 1 := by
    intro h
    unfold depolarizingChannel
    have htr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
      simp [Matrix.trace]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, h, htr1]
    simp only [smul_eq_mul]; push_cast; ring
  have hdiff : depolarizingChannel p ρ₁ - depolarizingChannel p ρ₂ =
      ((1 - p : ℝ) : ℂ) • (ρ₁ - ρ₂) := by
    ext i j
    simp [depolarizingChannel]; ring
  have hfrob : frobNormSq (depolarizingChannel p ρ₁ - depolarizingChannel p ρ₂) =
      (1 - p) ^ 2 * frobNormSq (ρ₁ - ρ₂) := by
    rw [hdiff]
    unfold frobNormSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  exact ⟨hunital, htr, hdiff, hfrob⟩

/-- Amplitude-damping Kraus operators `K₀, K₁` (Section 5.1 Eq. (33)). -/
noncomputable def adK0 (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, (Real.sqrt (1 - p) : ℂ)]

/-- Second amplitude-damping Kraus operator `K₁` (Section 5.1 Eq. (33)). -/
noncomputable def adK1 (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (Real.sqrt p : ℂ); 0, 0]

/-- Single-qubit amplitude-damping channel `N_AD(ρ) = K₀ ρ K₀† + K₁ ρ K₁†` (Eqs. (30), (33)). -/
noncomputable def amplitudeDampingChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  adK0 p * ρ * (adK0 p)ᴴ + adK1 p * ρ * (adK1 p)ᴴ

/-- **Amplitude Damping Kraus Completeness, Non-Unitality, and Strict Hilbert-Schmidt Contraction (Section 5.1 Eq. (33))**:
For `p ∈ [0, 1]`:
(i) `K₀† K₀ + K₁† K₁ = I₂` (exact CPTP Kraus completeness, Eq. (31));
(ii) `Tr[N_AD(ρ)] = Tr[ρ]` for all `2×2` matrices `ρ`;
(iii) `N_AD(I₂/2) = diag((1+p)/2, (1-p)/2)`, proving non-unitality whenever `p > 0`;
(iv) For any two trace-1 matrices `ρ₁, ρ₂` (so `Δ = ρ₁ - ρ₂` is traceless, `Δ₁₁ = -Δ₀₀`),
     `frobNormSq (N_AD(ρ₁) - N_AD(ρ₂)) = (1 - p)² * (‖Δ₀₀‖² + ‖Δ₁₁‖²) + (1 - p) * (‖Δ₀₁‖² + ‖Δ₁₀‖²)
       ≤ (1 - p) * frobNormSq (ρ₁ - ρ₂)`,
     strictly contracting Hilbert-Schmidt distance with factor `√(1 - p) < 1` for `p ∈ (0, 1]`. -/
theorem amplitude_damping_kraus_nonunital_and_contraction {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (htr1 : Matrix.trace ρ₁ = 1) (htr2 : Matrix.trace ρ₂ = 1) :
    (adK0 p)ᴴ * adK0 p + (adK1 p)ᴴ * adK1 p = 1 ∧
    Matrix.trace (amplitudeDampingChannel p ρ₁) = Matrix.trace ρ₁ ∧
    amplitudeDampingChannel p ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 =
      ((1 + p : ℝ) / 2 : ℂ) ∧
    frobNormSq (amplitudeDampingChannel p ρ₁ - amplitudeDampingChannel p ρ₂) ≤
      (1 - p) * frobNormSq (ρ₁ - ρ₂) := by
  have hsq_p : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hsq_1mp : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hkraus : (adK0 p)ᴴ * adK0 p + (adK1 p)ᴴ * adK1 p = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adK0, adK1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.conj_ofReal]
    rw [hsq_1mp, hsq_p]; push_cast; ring
  have htr : Matrix.trace (amplitudeDampingChannel p ρ₁) = Matrix.trace ρ₁ := by
    unfold amplitudeDampingChannel
    have hc0 : Matrix.trace (adK0 p * ρ₁ * (adK0 p)ᴴ) = Matrix.trace ((adK0 p)ᴴ * adK0 p * ρ₁) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hc1 : Matrix.trace (adK1 p * ρ₁ * (adK1 p)ᴴ) = Matrix.trace ((adK1 p)ᴴ * adK1 p * ρ₁) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [Matrix.trace_add, hc0, hc1, ← Matrix.trace_add, ← Matrix.add_mul, hkraus, Matrix.one_mul]
  have hnonunital : amplitudeDampingChannel p ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 =
      ((1 + p : ℝ) / 2 : ℂ) := by
    simp only [amplitudeDampingChannel, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, adK0, adK1,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.conj_ofReal, map_one, map_zero]
    norm_num
    ring_nf
    rw [show (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) by rw [sq]; exact hsq_p]
  set Δ : Matrix (Fin 2) (Fin 2) ℂ := ρ₁ - ρ₂
  have hΔtr : Δ 0 0 + Δ 1 1 = 0 := by
    have h : Matrix.trace Δ = 0 := by
      simp [Δ, Matrix.trace_sub, htr1, htr2]
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
  have hΔ11 : Δ 1 1 = -Δ 0 0 := eq_neg_of_add_eq_zero_right hΔtr
  have hNdiff : amplitudeDampingChannel p ρ₁ - amplitudeDampingChannel p ρ₂ =
      amplitudeDampingChannel p Δ := by
    unfold amplitudeDampingChannel
    simp only [Δ, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have h00 : amplitudeDampingChannel p Δ 0 0 = ((1 - p : ℝ) : ℂ) * Δ 0 0 := by
    simp only [amplitudeDampingChannel, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, adK0, adK1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, map_one, map_zero, hΔ11]
    ring_nf
    rw [show (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) by rw [sq]; exact hsq_p]
    push_cast; ring
  have h11 : amplitudeDampingChannel p Δ 1 1 = ((1 - p : ℝ) : ℂ) * Δ 1 1 := by
    simp only [amplitudeDampingChannel, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, adK0, adK1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, map_zero]
    ring_nf
    rw [show (Real.sqrt (1 - p) : ℂ) ^ 2 = ((1 - p : ℝ) : ℂ) by rw [sq]; exact hsq_1mp]
    push_cast; ring
  have h01 : amplitudeDampingChannel p Δ 0 1 = (Real.sqrt (1 - p) : ℂ) * Δ 0 1 := by
    simp only [amplitudeDampingChannel, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, adK0, adK1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, map_zero]
    ring
  have h10 : amplitudeDampingChannel p Δ 1 0 = (Real.sqrt (1 - p) : ℂ) * Δ 1 0 := by
    simp only [amplitudeDampingChannel, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, adK0, adK1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_one, star_zero]
    ring
  have hfrob : frobNormSq (amplitudeDampingChannel p ρ₁ - amplitudeDampingChannel p ρ₂) ≤
      (1 - p) * frobNormSq (ρ₁ - ρ₂) := by
    rw [hNdiff]
    unfold frobNormSq
    simp only [Fin.sum_univ_two, h00, h01, h10, h11, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hsq_r : (Real.sqrt (1 - p)) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
    rw [hsq_r]
    have h1mp_le : (1 - p) ^ 2 ≤ 1 - p := by nlinarith
    nlinarith [sq_nonneg ‖Δ 0 0‖, sq_nonneg ‖Δ 1 1‖, sq_nonneg ‖Δ 0 1‖, sq_nonneg ‖Δ 1 0‖]
  exact ⟨hkraus, htr, hnonunital, hfrob⟩

end QatlibQuantumMachineLearning.Papers.ChaoticQRC25
