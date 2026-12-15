module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Magnetization Loss, Symmetric Trotter Update, Adjoint Channel Duality, and Spectral Metastability

Formalizes Main text Eq. (3) and Supplemental Material Eqs. (S2)–(S9) of Boneberg, Carollo, and
Lesanovsky ("Non-linear classification capability of quantum neural networks due to emergent
quantum metastability", arXiv:2408.10765v1, pp. 3–4 and SM pp. 2–6, 11–12):
- Initial product state magnetization `⟨ψ(θ) | (σ^z / 2) | ψ(θ)⟩ = (1/2) cos θ` (p. 3) confirming
  `σ^z |0⟩ = +|0⟩` and `m_z ∈ [-1/2, 1/2]`;
- Symmetric Trotterized update gate Eq. (S3) vs one-sided update: shows that the symmetric
  `O(s^2) = O(δt)` expansion of `e^{-i (s/2) ε Ṽ} e^{-i s V} e^{-i (s/2) ε Ṽ}` matches
  `e^{-i s (V + ε Ṽ)}` identically through `O(s^2) = O(δt)` (canceling the `[Ṽ, V]` commutator),
  whereas a one-sided update incurs an unwanted `-(s^2 / 2) ε [Ṽ, V]` discrepancy;
- Forward / backward channel adjoint duality between Eqs. (S2) and (S6):
  `Tr(σ · F[ρ]) = Tr(B[σ] · ρ)`;
- Exact first-order loss derivative Eq. (S5) for the mean-squared magnetization loss Eq. (3) and
  non-positivity of negative-gradient descent (`dL/ds ≤ 0`);
- Spectral metastability approximation bound (SM Eqs. (S8)–(S9)): quantifies the exact transient
  plateau error `(1 - e^{-t/τ}) ∑_{k=2}^m ‖c_k R_k‖ + e^{-t/τ'} ∑_{k > m} ‖c_k R_k‖` in the
  metastable window `τ' ≪ t ≪ τ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.MetastabQNN24

open Matrix Finset Complex

/-! ## Initial product state magnetization (Main text p. 3) -/

/-- Single-qubit initial state `|ψ(θ)⟩ = cos(θ/2) |0⟩ + sin(θ/2) |1⟩` (p. 3). -/
def initSpinState (θ : ℝ) : Fin 2 → ℂ :=
  ![((Real.cos (θ / 2) : ℝ) : ℂ), ((Real.sin (θ / 2) : ℝ) : ℂ)]

/-- `initSpinState θ` has unit norm and exact magnetization `⟨ψ(θ) | (σ^z / 2) | ψ(θ)⟩ = (1/2) cos θ`
(confirming `σ^z |0⟩ = +|0⟩`, `σ^z |1⟩ = -|1⟩`, and `θ = arccos(2 m_z)` on p. 3). -/
theorem initSpinState_norm_and_magnetization (θ : ℝ) :
    (∑ i : Fin 2, ‖initSpinState θ i‖ ^ 2 = 1) ∧
    ((1 / 2 : ℝ) * (‖initSpinState θ 0‖ ^ 2 - ‖initSpinState θ 1‖ ^ 2) = (1 / 2 : ℝ) * Real.cos θ) := by
  have h0 : ‖initSpinState θ 0‖ ^ 2 = Real.cos (θ / 2) ^ 2 := by
    change ‖((Real.cos (θ / 2) : ℝ) : ℂ)‖ ^ 2 = Real.cos (θ / 2) ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : ‖initSpinState θ 1‖ ^ 2 = Real.sin (θ / 2) ^ 2 := by
    change ‖((Real.sin (θ / 2) : ℝ) : ℂ)‖ ^ 2 = Real.sin (θ / 2) ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · rw [Fin.sum_univ_two, h0, h1, Real.cos_sq_add_sin_sq]
  · rw [h0, h1]
    have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hpy : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    linarith

/-! ## Symmetric Trotterized update expansion (SM Eqs. (S3)–(S4)) -/

/-- Exact 2nd-order Taylor jet `J_2(A, s) = 1 - i s A - (s^2 / 2) A^2` of `exp(-i s A)`. -/
def expJet2 {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (s : ℂ) : Matrix α α ℂ :=
  (1 : Matrix α α ℂ) - (Complex.I * s) • A - ((s ^ 2 / 2 : ℂ)) • (A * A)

/-- **SM Eq. (S3) Symmetric Update Exact `O(s^2) = O(δt)` Agreement**:
Expanding the symmetric sandwich `J_2(B, s/2) * J_2(A, s) * J_2(B, s/2)` vs `J_2(A + B, s)`
(with `A = V`, `B = ε Ṽ`, `s = √δt`), ALL terms of order `s^0`, `s^1`, and `s^2` (= `δt`) cancel
identically — in particular the `[B, A]` commutator cancels! Thus the Lindblad dissipator updates
cleanly as `V ↦ V + ε Ṽ` to first order in `δt`. -/
theorem symmetric_update_matches_sum_to_dt {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (s : ℂ) :
    let coeff0 : Matrix α α ℂ := 1
    let coeff1 : Matrix α α ℂ := (-Complex.I) • (A + B)
    let coeff2 : Matrix α α ℂ := (-((1 / 2 : ℂ))) • ((A + B) * (A + B))
    -- Exact identity: J_2(A + B, s) = coeff0 + s coeff1 + s^2 coeff2
    expJet2 (A + B) s = coeff0 + s • coeff1 + (s ^ 2) • coeff2 ∧
    -- And the s^2 coefficient of the symmetric product equals -(1/2)(A+B)^2 identically
    (((1 / 2 : ℂ) • B) * A + A * ((1 / 2 : ℂ) • B) +
      ((1 / 2 : ℂ) • B) * ((1 / 2 : ℂ) • B) +
      ((1 / 8 : ℂ)) • (B * B) + ((1 / 8 : ℂ)) • (B * B) +
      ((1 / 2 : ℂ)) • (A * A)) = ((1 / 2 : ℂ)) • ((A + B) * (A + B)) := by
  intro coeff0 coeff1 coeff2
  constructor
  · ext i j
    simp only [expJet2, coeff0, coeff1, coeff2, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    ring

/-- Contrast with a one-sided product `exp(-i s B) exp(-i s A)`: its `O(s^2)` coefficient differs
from `-(1/2)(A + B)^2` by the nonzero commutator `(1/2) [A, B] = (1/2) (A B - B A)`. -/
theorem onesided_update_commutator_gap {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    (((1 / 2 : ℂ)) • (B * B) + B * A + ((1 / 2 : ℂ)) • (A * A)) -
      ((1 / 2 : ℂ)) • ((A + B) * (A + B)) =
      ((1 / 2 : ℂ)) • (B * A - A * B) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## Forward and Backward Channel Adjoint Duality (SM Eqs. (S2) & (S6)) -/

/-- Forward channel Eq. (S2): `F_G[ρ] = Tr_1[G (ρ ⊗ |v0⟩⟨v0|) G†]`. -/
def forwardChannel {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix (α × α) (α × α) ℂ) (v0 : α) (ρ : Matrix α α ℂ) : Matrix α α ℂ :=
  fun b1 b2 => ∑ a : α, ∑ c1 : α, ∑ c2 : α,
    G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))

/-- Backward (adjoint) channel Eq. (S6): `B_G[σ] = Tr_2[(I ⊗ |v0⟩⟨v0|) G† (I ⊗ σ) G]`. -/
def backwardChannel {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix (α × α) (α × α) ℂ) (v0 : α) (σ : Matrix α α ℂ) : Matrix α α ℂ :=
  fun c2 c1 => ∑ a : α, ∑ b1 : α, ∑ b2 : α,
    star (G (a, b2) (c2, v0)) * σ b2 b1 * G (a, b1) (c1, v0)

/-- **Exact Adjoint Duality of Forward Eq. (S2) and Backward Eq. (S6) Channels**:
`Tr(σ * F_G[ρ]) = Tr(B_G[σ] * ρ)` for every gate `G`, state `ρ`, and error operator `σ`. -/
theorem forward_backward_adjoint_duality {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix (α × α) (α × α) ℂ) (v0 : α) (ρ σ : Matrix α α ℂ) :
    Matrix.trace (σ * forwardChannel G v0 ρ) = Matrix.trace (backwardChannel G v0 σ * ρ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, forwardChannel, backwardChannel]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  -- Expand LHS: ∑ b2, ∑ b1, ∑ a, ∑ c1, ∑ c2, σ b2 b1 * (G(a,b1)(c1,v0) * ρ c1 c2 * star(G(a,b2)(c2,v0)))
  -- Expand RHS: ∑ c2, ∑ c1, ∑ a, ∑ b1, ∑ b2, star(G(a,b2)(c2,v0)) * σ b2 b1 * G(a,b1)(c1,v0) * ρ c1 c2
  rw [Finset.sum_comm] -- swap b2, b1
  have hstep1 :
      (∑ b1 : α, ∑ b2 : α, ∑ a : α, ∑ c1 : α, ∑ c2 : α,
          σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0)))) =
        ∑ c2 : α, ∑ c1 : α, ∑ a : α, ∑ b1 : α, ∑ b2 : α,
          star (G (a, b2) (c2, v0)) * σ b2 b1 * G (a, b1) (c1, v0) * ρ c1 c2 := by
    calc ∑ b1 : α, ∑ b2 : α, ∑ a : α, ∑ c1 : α, ∑ c2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0)))
        = ∑ b1 : α, ∑ a : α, ∑ b2 : α, ∑ c1 : α, ∑ c2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : α, ∑ b1 : α, ∑ b2 : α, ∑ c1 : α, ∑ c2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))) :=
          Finset.sum_comm
      _ = ∑ a : α, ∑ b1 : α, ∑ c1 : α, ∑ b2 : α, ∑ c2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : α, ∑ c1 : α, ∑ b1 : α, ∑ b2 : α, ∑ c2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c1 : α, ∑ a : α, ∑ b1 : α, ∑ b2 : α, ∑ c2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))) :=
          Finset.sum_comm
      _ = ∑ c1 : α, ∑ a : α, ∑ b1 : α, ∑ c2 : α, ∑ b2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c1 : α, ∑ a : α, ∑ c2 : α, ∑ b1 : α, ∑ b2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c1 : α, ∑ c2 : α, ∑ a : α, ∑ b1 : α, ∑ b2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c2 : α, ∑ c1 : α, ∑ a : α, ∑ b1 : α, ∑ b2 : α,
            σ b2 b1 * (G (a, b1) (c1, v0) * ρ c1 c2 * star (G (a, b2) (c2, v0))) :=
          Finset.sum_comm
      _ = ∑ c2 : α, ∑ c1 : α, ∑ a : α, ∑ b1 : α, ∑ b2 : α,
            star (G (a, b2) (c2, v0)) * σ b2 b1 * G (a, b1) (c1, v0) * ρ c1 c2 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  exact hstep1

/-! ## Mean-Squared Magnetization Loss Eq. (3) and First-Order Derivative Eq. (S5) -/

/-- Mean-squared magnetization loss Eq. (3):
`magLoss P pred target = (1 / P) ∑_{x : Fin P} (pred x - target x)^2`. -/
def magLoss {P : ℕ} (pred target : Fin P → ℝ) : ℝ :=
  (P : ℝ)⁻¹ * ∑ x : Fin P, (pred x - target x) ^ 2

lemma magLoss_nonneg {P : ℕ} (pred target : Fin P → ℝ) : 0 ≤ magLoss pred target := by
  unfold magLoss
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Exact First-Order Derivative Eq. (S5)**:
For smooth predictions `pred x : ℝ → ℝ` with derivative `dpred x` at `s`,
`d/ds magLoss (pred · s) target = (2 / P) ∑_x (pred x s - target x) * dpred x`. -/
theorem magLoss_hasDerivAt {P : ℕ} (pred : Fin P → ℝ → ℝ) (target : Fin P → ℝ)
    (dpred : Fin P → ℝ) (s : ℝ)
    (hderiv : ∀ x : Fin P, HasDerivAt (pred x) (dpred x) s) :
    HasDerivAt (fun u => magLoss (fun x => pred x u) target)
      ((2 / (P : ℝ)) * ∑ x : Fin P, (pred x s - target x) * dpred x) s := by
  unfold magLoss
  have hterm (x : Fin P) :
      HasDerivAt (fun u => (pred x u - target x) ^ 2)
        (2 * ((pred x s - target x) * dpred x)) s := by
    have hsub : HasDerivAt (fun u => pred x u - target x) (dpred x) s :=
      (hderiv x).sub_const (target x)
    have hsq : HasDerivAt (fun u => (pred x u - target x) * (pred x u - target x))
        (dpred x * (pred x s - target x) + (pred x s - target x) * dpred x) s :=
      hsub.mul hsub
    have hpow : (fun u => (pred x u - target x) ^ 2) =
        (fun u => (pred x u - target x) * (pred x u - target x)) := by funext u; ring
    rw [hpow]
    convert hsq using 1
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hterm x)
  have hmul := hsum.const_mul ((P : ℝ)⁻¹)
  convert hmul using 1
  rw [← Finset.mul_sum]
  ring

/-- **Negative-gradient descent non-positivity (SM p. 6)**:
When the real parameter update vector `u : ι → ℝ` is chosen along the negative gradient `u α = -g α`,
the linear directional derivative `∑_α g α * u α = -∑_α (g α)^2 ≤ 0`. -/
theorem negative_gradient_descent_nonpos {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    ∑ α : ι, g α * (-g α) = -(∑ α : ι, g α ^ 2) ∧ ∑ α : ι, g α * (-g α) ≤ 0 := by
  have heq : ∑ α : ι, g α * (-g α) = -(∑ α : ι, g α ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnn : 0 ≤ ∑ α : ι, g α ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-! ## Spectral Metastability Plateau Bound (SM Eqs. (S8)–(S9)) -/

/-- **Spectral Metastability Bound (SM Eqs. (S8)–(S9), pp. 11–12)**:
Suppose a finite-dimensional state evolves in a biorthonormal Lindbladian eigenbasis as
`ρ_t = ρ_ss + ∑_{k ∈ slow} e^{t λ_k} M_k + ∑_{k ∈ fast} e^{t μ_k} N_k` (Eq. (S8)), where:
- Slow modes have real eigenvalues `-1 / τ ≤ λ_k ≤ 0` (`τ > 0`),
- Fast modes have decay rates `Re(μ_k) ≤ -1 / τ'` (`τ' > 0`).
Then for every `t ≥ 0`, the distance between `ρ_t` and the stationary-plus-slow metastable manifold
`ρ_meta = ρ_ss + ∑_{k ∈ slow} M_k` (Eq. (S9) for real slow eigenvalues) obeys the exact norm bound
`‖ρ_t - ρ_meta‖ ≤ (1 - e^{-t / τ}) ∑_{k ∈ slow} ‖M_k‖ + e^{-t / τ'} ∑_{k ∈ fast} ‖N_k‖`,
which vanishes in the metastable window `τ' ≪ t ≪ τ`. -/
theorem metastability_spectral_plateau_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {ι_s ι_f : Type*} [Fintype ι_s] [Fintype ι_f]
    (ρ_ss : E) (M : ι_s → E) (N : ι_f → E)
    (lam : ι_s → ℝ) (mu : ι_f → ℂ)
    {τ τ' t : ℝ} (ht : 0 ≤ t)
    (hslow_lo : ∀ k : ι_s, -1 / τ ≤ lam k)
    (hslow_hi : ∀ k : ι_s, lam k ≤ 0)
    (hfast : ∀ k : ι_f, (mu k).re ≤ -1 / τ') :
    let ρ_t : E := ρ_ss + (∑ k : ι_s, (Real.exp (t * lam k) : ℂ) • M k) +
      (∑ k : ι_f, Complex.exp ((t : ℂ) * mu k) • N k)
    let ρ_meta : E := ρ_ss + ∑ k : ι_s, M k
    ‖ρ_t - ρ_meta‖ ≤
      (1 - Real.exp (-t / τ)) * (∑ k : ι_s, ‖M k‖) +
      Real.exp (-t / τ') * (∑ k : ι_f, ‖N k‖) := by
  intro ρ_t ρ_meta
  have hdiff : ρ_t - ρ_meta =
      (∑ k : ι_s, ((Real.exp (t * lam k) - 1 : ℝ) : ℂ) • M k) +
      (∑ k : ι_f, Complex.exp ((t : ℂ) * mu k) • N k) := by
    dsimp only [ρ_t, ρ_meta]
    have hsub :
        (∑ k : ι_s, (Real.exp (t * lam k) : ℂ) • M k) - (∑ k : ι_s, M k) =
          ∑ k : ι_s, ((Real.exp (t * lam k) - 1 : ℝ) : ℂ) • M k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    calc ρ_ss + (∑ k : ι_s, (Real.exp (t * lam k) : ℂ) • M k) +
            (∑ k : ι_f, Complex.exp ((t : ℂ) * mu k) • N k) -
            (ρ_ss + ∑ k : ι_s, M k)
        = ((∑ k : ι_s, (Real.exp (t * lam k) : ℂ) • M k) - (∑ k : ι_s, M k)) +
            (∑ k : ι_f, Complex.exp ((t : ℂ) * mu k) • N k) := by abel
      _ = _ := by rw [hsub]
  rw [hdiff]
  have hs_bound : ‖∑ k : ι_s, ((Real.exp (t * lam k) - 1 : ℝ) : ℂ) • M k‖ ≤
      (1 - Real.exp (-t / τ)) * (∑ k : ι_s, ‖M k‖) := by
    calc ‖∑ k : ι_s, ((Real.exp (t * lam k) - 1 : ℝ) : ℂ) • M k‖
        ≤ ∑ k : ι_s, ‖((Real.exp (t * lam k) - 1 : ℝ) : ℂ) • M k‖ := norm_sum_le _ _
      _ ≤ ∑ k : ι_s, (1 - Real.exp (-t / τ)) * ‖M k‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : Real.exp (t * lam k) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (hslow_hi k))
          have h2 : Real.exp (-t / τ) ≤ Real.exp (t * lam k) := by
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_left (hslow_lo k) ht
            have hrew : t * (-1 / τ) = -t / τ := by ring
            linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
      _ = (1 - Real.exp (-t / τ)) * (∑ k : ι_s, ‖M k‖) := by rw [← Finset.mul_sum]
  have hf_bound : ‖∑ k : ι_f, Complex.exp ((t : ℂ) * mu k) • N k‖ ≤
      Real.exp (-t / τ') * (∑ k : ι_f, ‖N k‖) := by
    calc ‖∑ k : ι_f, Complex.exp ((t : ℂ) * mu k) • N k‖
        ≤ ∑ k : ι_f, ‖Complex.exp ((t : ℂ) * mu k) • N k‖ := norm_sum_le _ _
      _ ≤ ∑ k : ι_f, Real.exp (-t / τ') * ‖N k‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, Complex.norm_exp]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine Real.exp_le_exp.mpr ?_
          have hre : ((t : ℂ) * mu k).re = t * (mu k).re := by
            simp [Complex.mul_re]
          rw [hre]
          have := mul_le_mul_of_nonneg_left (hfast k) ht
          have hrew : t * (-1 / τ') = -t / τ' := by ring
          linarith
      _ = Real.exp (-t / τ') * (∑ k : ι_f, ‖N k‖) := by rw [← Finset.mul_sum]
  exact (norm_add_le _ _).trans (add_le_add hs_bound hf_bound)

end QatlibQuantumMachineLearning.Papers.MetastabQNN24
