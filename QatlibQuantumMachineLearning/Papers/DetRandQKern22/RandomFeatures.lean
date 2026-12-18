module

public import QatlibQuantumMachineLearning.Papers.DetRandQKern22.DeterministicFeatures
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random quantum features (RQF), Hilbert–Schmidt scaling, and erratum `e002`

This module formalizes Section IV.B (Theorem 2, Eqs. (32)–(35)) and Appendix F.1 (Eqs. (F1)–(F4))
of arXiv:2209.01958v1, together with three Lean-verified witnesses for erratum `e002`:

1. **Exact Hilbert–Schmidt coordinate scaling (Eq. (F1))**:
   `(1/4) Tr((ρ^(q)(x) - ρ^(q)(x'))²) = (N_q / 4) ‖c(x) - c(x')‖₂²`,
   with exact range `0 ≤ d_HS_sq ≤ 1/2`, exact vector norm bound `‖c(x)‖₂² ≤ 1 / N_q ≤ 1`,
   and estimated-vector norm bound `‖c̃(x)‖₂ ≤ 1` (`diam(X_c) ≤ 2`).
2. **Repaired Theorem 2 & explicit Gaussian spectral law (Eqs. (32)–(35), (F3))**:
   for any probability measure `μ` on `ℝ^{N_q²}` whose real cosine transform equals
   `F(b) = f((N_q / 4) ‖b‖₂²)`, `f(d_HS_sq) = E_{ω~μ}[cos(ωᵀ c(x)) cos(ωᵀ c(x')) + sin(ωᵀ c(x)) sin(ωᵀ c(x'))]`,
   and the `D = 2K`-dimensional RQF inner product is unbiased with PSD Gram matrix.
   For the Gaussian distance kernel `f(u) = exp(-γ u)` (`γ ≥ 0`), this identity is instantiated
   explicitly with the product Gaussian distribution `N(0, γ N_q / 2)^{⊗ N_q²}` via Mathlib's
   `charFun_gaussianReal`.
3. **Confirmed erratum `e002`**:
   - Eq. (13) prints the unsquared Hilbert–Schmidt norm `‖(ρ - ρ')/2‖_HS` (`= 1/√2` on
     `|0⟩⟨0|, |1⟩⟨1|`), contradicting Eq. (F1)'s squared trace `(1/4) Tr((ρ - ρ')²)` (`= 1/2`);
   - Theorem 2 Eq. (32) omits the Bochner positive-definiteness condition on `F(b) = f(N_q ‖b‖₂²/4)`:
     `f(u) = 1 + u` satisfies Definition 2 (`f(0) = 1`) yet yields `3/2 > 1`, impossible for any
     probability distribution `P(ω)`;
   - Eqs. (A2) and (F4) omit the Fourier phase `e^{-i ωᵀ Δ}` in `p(ω)`, yielding a constant
     function on `ℝ^{N_q²}` whose integral is `0` or `∞`, never a probability density.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.DetRandQKern22

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
  (traceFeature pauliObs subsystemReducedState subsystemWordExtension
   subsystemTraceFeature_eq_global frobeniusDistance_eq_pauli traceFeature_eq_pauli)

noncomputable section

/-- The `1 / N_q`-normalized Pauli coordinate vector `c(x)_a = Tr((P_a^(q) ⊗ I^(≠q)) Φ(ρ(x))) / N_q`
from Theorem 2 and Eq. (F1). -/
def pauliCoord {n : ℕ} (q : Finset (Fin n)) (Φ : MState (Reg n) → MState (Reg n))
    (ρ : MState (Reg n)) (a : Fin q.card → Fin 4) : ℝ :=
  liftedPauliExpectation q Φ ρ a / (subsystemDim q : ℝ)

/-- The squared Hilbert–Schmidt distance `d_HS²(ρ^(q), σ^(q)) = (1/4) Tr((ρ^(q) - σ^(q))²)`
used throughout Appendix F.1, Eq. (F1). -/
def rdmDistanceSq {n : ℕ} (q : Finset (Fin n)) (Φ : MState (Reg n) → MState (Reg n))
    (ρ σ : MState (Reg n)) : ℝ :=
  (1 / 4 : ℝ) * ‖(reducedState q Φ ρ).M - (reducedState q Φ σ).M‖ ^ 2

/-- The unsquared Hilbert–Schmidt distance `‖(ρ^(q) - σ^(q)) / 2‖_HS` literally printed in
Definition 2, Eq. (13). -/
def rdmDistancePrinted {n : ℕ} (q : Finset (Fin n)) (Φ : MState (Reg n) → MState (Reg n))
    (ρ σ : MState (Reg n)) : ℝ :=
  (1 / 2 : ℝ) * ‖(reducedState q Φ ρ).M - (reducedState q Φ σ).M‖

/-- **Eq. (F1)**: exact Hilbert–Schmidt coordinate scaling
`(1/4) Tr((ρ^(q)(x) - ρ^(q)(x'))²) = (N_q / 4) ‖c(x) - c(x')‖₂²`. -/
theorem rdmDistanceSq_eq_pauliCoord {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ σ : MState (Reg n)) :
    rdmDistanceSq q Φ ρ σ =
      ((subsystemDim q : ℝ) / 4) *
        ∑ a : Fin q.card → Fin 4, (pauliCoord q Φ ρ a - pauliCoord q Φ σ a) ^ 2 := by
  unfold rdmDistanceSq reducedState
  rw [frobeniusDistance_eq_pauli]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [subsystemTraceFeature_eq_global q, subsystemTraceFeature_eq_global q]
  change (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ q.card *
      (liftedPauliExpectation q Φ ρ a - liftedPauliExpectation q Φ σ a) ^ 2) =
    ((subsystemDim q : ℝ) / 4) * (pauliCoord q Φ ρ a - pauliCoord q Φ σ a) ^ 2
  unfold pauliCoord
  have hpos : (subsystemDim q : ℝ) ≠ 0 := (subsystemDim_real_pos q).ne'
  have hpow : (1 / 2 : ℝ) ^ q.card = 1 / (subsystemDim q : ℝ) := by
    simp [subsystemDim, one_div, inv_pow]
  rw [hpow]
  field_simp [hpos]

/-- `rdmDistanceSq` is symmetric and lies in `[0, 1/2] ⊆ [0, 1]`. -/
theorem rdmDistanceSq_bounds {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ σ : MState (Reg n)) :
    0 ≤ rdmDistanceSq q Φ ρ σ ∧ rdmDistanceSq q Φ ρ σ ≤ 1 / 2 := by
  constructor
  · unfold rdmDistanceSq
    positivity
  · unfold rdmDistanceSq
    have hnorm : ‖(reducedState q Φ ρ).M - (reducedState q Φ σ).M‖ ^ 2 =
        traceFeature (reducedState q Φ ρ).M (reducedState q Φ ρ).M -
        2 * traceFeature (reducedState q Φ ρ).M (reducedState q Φ σ).M +
        traceFeature (reducedState q Φ σ).M (reducedState q Φ σ).M := by
      rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
      rfl
    rw [hnorm]
    have h1 := traceFeature_mstate_bounds (reducedState q Φ ρ) (reducedState q Φ ρ)
    have h2 := traceFeature_mstate_bounds (reducedState q Φ ρ) (reducedState q Φ σ)
    have h3 := traceFeature_mstate_bounds (reducedState q Φ σ) (reducedState q Φ σ)
    linarith

/-- The exact Pauli coordinate vector `c(x)` has squared Euclidean norm
`‖c(x)‖₂² = Tr((ρ^(q)(x))²) / N_q ≤ 1 / N_q ≤ 1`. -/
theorem pauliCoord_norm_sq_le {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ : MState (Reg n)) :
    ∑ a : Fin q.card → Fin 4, (pauliCoord q Φ ρ a) ^ 2 ≤ 1 / (subsystemDim q : ℝ) ∧
      ∑ a : Fin q.card → Fin 4, (pauliCoord q Φ ρ a) ^ 2 ≤ 1 := by
  have hpos : (0 : ℝ) < (subsystemDim q : ℝ) := subsystemDim_real_pos q
  have hrel : ∑ a : Fin q.card → Fin 4, (pauliCoord q Φ ρ a) ^ 2 =
      (1 / (subsystemDim q : ℝ)) * ∑ a : Fin q.card → Fin 4, (dqfFeature q Φ ρ a) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold pauliCoord dqfFeature
    rw [div_pow, div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
  have hle1 : ∑ a : Fin q.card → Fin 4, (dqfFeature q Φ ρ a) ^ 2 ≤ 1 :=
    (dqfFeature_norm_sq_bounds q Φ ρ).2
  have hbound : ∑ a : Fin q.card → Fin 4, (pauliCoord q Φ ρ a) ^ 2 ≤ 1 / (subsystemDim q : ℝ) := by
    rw [hrel]
    simpa [mul_one] using mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ 1 / (subsystemDim q : ℝ))
  have hge1 : (1 : ℝ) ≤ (subsystemDim q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (subsystemDim_pos q)
  refine ⟨hbound, hbound.trans ?_⟩
  exact div_le_one_of_le₀ hge1 hpos.le

/-- Any shot-estimated Pauli coordinate vector `c̃_a = P̃_a / N_q` with `|P̃_a| ≤ 1` lies in the
closed Euclidean unit ball `‖c̃‖₂² ≤ 1`, rigorously establishing `diam(X_c) ≤ 2` (Eq. (F15))
for both exact and shot-estimated coordinates. -/
theorem estPauliCoord_norm_sq_le_one {k : ℕ} (Ptilde : (Fin k → Fin 4) → ℝ)
    (hP : ∀ a, |Ptilde a| ≤ 1) :
    ∑ a : Fin k → Fin 4, (Ptilde a / (2 ^ k : ℝ)) ^ 2 ≤ 1 := by
  have hpos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hcard : (Fintype.card (Fin k → Fin 4) : ℝ) = ((2 ^ k : ℝ) ^ 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h4 : (4 : ℕ) ^ k = (2 ^ k) ^ 2 := by
      calc (4 : ℕ) ^ k = (2 ^ 2) ^ k := by norm_num
        _ = 2 ^ (2 * k) := by rw [← pow_mul]
        _ = 2 ^ (k * 2) := by rw [mul_comm]
        _ = (2 ^ k) ^ 2 := by rw [pow_mul]
    exact_mod_cast h4
  calc
    ∑ a : Fin k → Fin 4, (Ptilde a / (2 ^ k : ℝ)) ^ 2
        ≤ ∑ _a : Fin k → Fin 4, (1 / (2 ^ k : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          rw [div_pow, div_pow]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hsq : (Ptilde a) ^ 2 ≤ 1 ^ 2 := by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (Ptilde a)]) (hP a)
          simpa using hsq
    _ = (Fintype.card (Fin k → Fin 4) : ℝ) * (1 / (2 ^ k : ℝ)) ^ 2 := by
          simp
    _ = 1 := by
          rw [hcard, div_pow, one_pow]
          field_simp [hpos.ne']

/-- The diameter bound `‖u - v‖₂² ≤ 4` (i.e., `‖u - v‖₂ ≤ 2`) for any two vectors in the
closed Euclidean unit ball (Eq. (F15)). -/
theorem unitBall_dist_sq_le_four {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (hu : ∑ a, (u a) ^ 2 ≤ 1) (hv : ∑ a, (v a) ^ 2 ≤ 1) :
    ∑ a, (u a - v a) ^ 2 ≤ 4 := by
  have h2 : ∑ a, (u a - v a) ^ 2 ≤ 2 * (∑ a, (u a) ^ 2 + ∑ a, (v a) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    nlinarith [sq_nonneg (u a + v a)]
  linarith

/-! ### Repaired Theorem 2 (Eq. (32) / Eq. (F3)) and RQF inner product (Eqs. (33)–(35)) -/

/-- Dot product `ωᵀ c` on Pauli coordinate vectors. -/
def pauliDot {k : ℕ} (ω c : (Fin k → Fin 4) → ℝ) : ℝ :=
  ∑ a : Fin k → Fin 4, ω a * c a

/-- The `D = 2K`-dimensional random quantum feature (RQF) sine/cosine blocks of Eqs. (33)–(35)
and their inner product `z(x)ᵀ z(x')`. -/
def rqfSinFeature {k K : ℕ} (ωs : Fin K → (Fin k → Fin 4) → ℝ)
    (c : (Fin k → Fin 4) → ℝ) (r : Fin K) : ℝ :=
  Real.sqrt (1 / (K : ℝ)) * Real.sin (pauliDot (ωs r) c)

def rqfCosFeature {k K : ℕ} (ωs : Fin K → (Fin k → Fin 4) → ℝ)
    (c : (Fin k → Fin 4) → ℝ) (r : Fin K) : ℝ :=
  Real.sqrt (1 / (K : ℝ)) * Real.cos (pauliDot (ωs r) c)

def rqfKernel {k K : ℕ} (ωs : Fin K → (Fin k → Fin 4) → ℝ)
    (c c' : (Fin k → Fin 4) → ℝ) : ℝ :=
  (∑ r : Fin K, rqfSinFeature ωs c r * rqfSinFeature ωs c' r) +
    (∑ r : Fin K, rqfCosFeature ωs c r * rqfCosFeature ωs c' r)

/-- Exact trigonometric reduction of the RQF inner product (Eqs. (33)–(35)):
`z(x)ᵀ z(x') = (1/K) ∑_{r=1}^K cos(ω_rᵀ (c(x) - c(x')))`. -/
theorem rqfKernel_eq_avg_cos_diff {k K : ℕ} (ωs : Fin K → (Fin k → Fin 4) → ℝ)
    (c c' : (Fin k → Fin 4) → ℝ) :
    rqfKernel ωs c c' =
      (1 / (K : ℝ)) * ∑ r : Fin K, Real.cos (pauliDot (ωs r) (fun a => c a - c' a)) := by
  unfold rqfKernel rqfSinFeature rqfCosFeature
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hsq : Real.sqrt (1 / (K : ℝ)) * Real.sqrt (1 / (K : ℝ)) = 1 / (K : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hsub : pauliDot (ωs r) (fun a => c a - c' a) = pauliDot (ωs r) c - pauliDot (ωs r) c' := by
    simp only [pauliDot, mul_sub, Finset.sum_sub_distrib]
  rw [hsub, Real.cos_sub]
  calc
    Real.sqrt (1 / (K : ℝ)) * Real.sin (pauliDot (ωs r) c) *
        (Real.sqrt (1 / (K : ℝ)) * Real.sin (pauliDot (ωs r) c')) +
      Real.sqrt (1 / (K : ℝ)) * Real.cos (pauliDot (ωs r) c) *
        (Real.sqrt (1 / (K : ℝ)) * Real.cos (pauliDot (ωs r) c'))
        = (Real.sqrt (1 / (K : ℝ)) * Real.sqrt (1 / (K : ℝ))) *
            (Real.cos (pauliDot (ωs r) c) * Real.cos (pauliDot (ωs r) c') +
              Real.sin (pauliDot (ωs r) c) * Real.sin (pauliDot (ωs r) c')) := by ring
    _ = _ := by rw [hsq]

/-- On identical inputs `c = c'`, `rqfKernel` evaluates to `1` for every `K ≥ 1`. -/
theorem rqfKernel_self {k K : ℕ} (hK : 0 < K) (ωs : Fin K → (Fin k → Fin 4) → ℝ)
    (c : (Fin k → Fin 4) → ℝ) :
    rqfKernel ωs c c = 1 := by
  rw [rqfKernel_eq_avg_cos_diff]
  have hzero : ∀ r : Fin K, pauliDot (ωs r) (fun a => c a - c a) = 0 := by
    intro r
    simp [pauliDot]
  simp_rw [hzero, Real.cos_zero]
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp [hK']

/-- Every RQF kernel evaluation satisfies `|z(x)ᵀ z(x')| ≤ 1`. -/
theorem rqfKernel_abs_le_one {k K : ℕ} (ωs : Fin K → (Fin k → Fin 4) → ℝ)
    (c c' : (Fin k → Fin 4) → ℝ) :
    |rqfKernel ωs c c'| ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [rqfKernel]
  · rw [rqfKernel_eq_avg_cos_diff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))]
    have hsum : |∑ r : Fin K, Real.cos (pauliDot (ωs r) (fun a => c a - c' a))| ≤ (K : ℝ) := by
      calc |∑ r : Fin K, Real.cos (pauliDot (ωs r) (fun a => c a - c' a))|
          ≤ ∑ r : Fin K, |Real.cos (pauliDot (ωs r) (fun a => c a - c' a))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin K, (1 : ℝ) := Finset.sum_le_sum fun r _ => Real.abs_cos_le_one _
        _ = (K : ℝ) := by simp
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    calc (1 / (K : ℝ)) * |∑ r : Fin K, Real.cos (pauliDot (ωs r) (fun a => c a - c' a))|
        ≤ (1 / (K : ℝ)) * (K : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp [hK']

/-- The finite Gram matrix of the RQF kernel is always positive semidefinite. -/
theorem rqfKernel_gram_posSemidef {k K : ℕ} {S : Type*} [Finite S]
    (ωs : Fin K → (Fin k → Fin 4) → ℝ) (cs : S → (Fin k → Fin 4) → ℝ) :
    (Matrix.of fun i j => rqfKernel ωs (cs i) (cs j)).PosSemidef := by
  let F : Matrix (Fin K ⊕ Fin K) S ℝ := Matrix.of fun idx i =>
    match idx with
    | Sum.inl r => rqfSinFeature ωs (cs i) r
    | Sum.inr r => rqfCosFeature ωs (cs i) r
  have hG : (Matrix.of fun i j => rqfKernel ωs (cs i) (cs j)) = Fᴴ * F := by
    ext i j
    simp [Matrix.of_apply, Matrix.mul_apply, F, rqfKernel]
  rw [hG]
  exact Matrix.posSemidef_conjTranspose_mul_self F

/-- **Repaired Theorem 2 (arXiv:2209.01958v1, Eq. (32) & Eq. (F3))**: if `P` is a probability
measure on `ℝ^{N_q²}` whose real cosine transform represents `F(b) = f((N_q / 4) ‖b‖₂²)`, then
`f(d_HS²(ρ^(q)(x), ρ^(q)(x')))` equals the sine/cosine inner-product expectation over `ω ∼ P`. -/
theorem bochner_distance_kernel_eq_expectation {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (f : ℝ → ℝ)
    (P : Measure ((Fin q.card → Fin 4) → ℝ))
    (hBochner : ∀ b : (Fin q.card → Fin 4) → ℝ,
      f (((subsystemDim q : ℝ) / 4) * ∑ a, (b a) ^ 2) =
        ∫ ω, Real.cos (pauliDot ω b) ∂P)
    (ρ σ : MState (Reg n)) :
    f (rdmDistanceSq q Φ ρ σ) =
      ∫ ω, (Real.cos (pauliDot ω (pauliCoord q Φ ρ)) *
              Real.cos (pauliDot ω (pauliCoord q Φ σ)) +
            Real.sin (pauliDot ω (pauliCoord q Φ ρ)) *
              Real.sin (pauliDot ω (pauliCoord q Φ σ))) ∂P := by
  rw [rdmDistanceSq_eq_pauliCoord, hBochner (fun a => pauliCoord q Φ ρ a - pauliCoord q Φ σ a)]
  congr 1
  ext ω
  have hsub : pauliDot ω (fun a => pauliCoord q Φ ρ a - pauliCoord q Φ σ a) =
      pauliDot ω (pauliCoord q Φ ρ) - pauliDot ω (pauliCoord q Φ σ) := by
    simp only [pauliDot, mul_sub, Finset.sum_sub_distrib]
  rw [hsub, Real.cos_sub]

/-- Explicit product Gaussian spectral measure `P_γ = N(0, γ N_q / 2)^{⊗ N_q²}` for the
Gaussian distance kernel `f(u) = exp(-γ u)` (`γ ≥ 0`). -/
def gaussianSpectralMeasure {k : ℕ} (γ : ℝ≥0) : Measure ((Fin k → Fin 4) → ℝ) :=
  Measure.pi (fun _ : Fin k → Fin 4 => gaussianReal 0 (γ * ((2 ^ k : ℕ) : ℝ≥0) / 2))

instance gaussianSpectralMeasure_isProbability {k : ℕ} (γ : ℝ≥0) :
    IsProbabilityMeasure (gaussianSpectralMeasure (k := k) γ) := by
  unfold gaussianSpectralMeasure
  infer_instance

private theorem integral_exp_I_dot_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ≥0) (b : ι → ℝ) :
    ∫ ω : ι → ℝ, Complex.exp ((∑ a : ι, ω a * b a : ℝ) * Complex.I)
        ∂(Measure.pi (fun _ : ι => gaussianReal 0 v)) =
      ∏ a : ι, Complex.exp ((-(v : ℝ) * (b a) ^ 2 / 2 : ℝ) : ℂ) := by
  have hprod : ∀ ω : ι → ℝ,
      Complex.exp ((∑ a : ι, ω a * b a : ℝ) * Complex.I) =
        ∏ a : ι, Complex.exp (((b a) * ω a : ℝ) * Complex.I) := by
    intro ω
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [hprod]
  have hpi := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : ι => gaussianReal 0 v)
    (f := fun (a : ι) (x : ℝ) => Complex.exp (((b a) * x : ℝ) * Complex.I))
  rw [hpi]
  apply Finset.prod_congr rfl
  intro a _
  have hcf := charFun_gaussianReal (μ := 0) (v := v) (b a)
  rw [charFun_apply_real] at hcf
  have harg : (b a : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (v : ℂ) * (b a : ℂ) ^ 2 / 2 =
      ((-(v : ℝ) * (b a) ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hfun : (fun x : ℝ => Complex.exp (((b a) * x : ℝ) * Complex.I)) =
      (fun x : ℝ => Complex.exp ((b a : ℂ) * (x : ℂ) * Complex.I)) := by
    ext x; push_cast; rfl
  rw [hfun, hcf, harg]

/-- **Explicit Gaussian instantiation of Theorem 2**: for any `γ ≥ 0`, the projected Gaussian
RDM distance kernel `exp(-γ · d_HS²(ρ^(q)(x), ρ^(q)(x')))` equals the exact sine/cosine RQF
expectation under the explicit product Gaussian law `gaussianSpectralMeasure γ`. -/
theorem gaussian_rdm_kernel_eq_rqf_expectation {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (γ : ℝ≥0) (ρ σ : MState (Reg n)) :
    Real.exp (-(γ : ℝ) * rdmDistanceSq q Φ ρ σ) =
      ∫ ω, (Real.cos (pauliDot ω (pauliCoord q Φ ρ)) *
              Real.cos (pauliDot ω (pauliCoord q Φ σ)) +
            Real.sin (pauliDot ω (pauliCoord q Φ ρ)) *
              Real.sin (pauliDot ω (pauliCoord q Φ σ)))
        ∂(gaussianSpectralMeasure (k := q.card) γ) := by
  apply bochner_distance_kernel_eq_expectation q Φ (fun u => Real.exp (-(γ : ℝ) * u))
    (gaussianSpectralMeasure (k := q.card) γ)
  intro b
  let v : ℝ≥0 := γ * ((2 ^ q.card : ℕ) : ℝ≥0) / 2
  have hint_c := integral_exp_I_dot_pi (ι := Fin q.card → Fin 4) v b
  have hre := congrArg Complex.re hint_c
  have hlhs :
      (∫ ω : (Fin q.card → Fin 4) → ℝ,
          Complex.exp ((pauliDot ω b : ℝ) * Complex.I)
        ∂(gaussianSpectralMeasure (k := q.card) γ)).re =
      ∫ ω : (Fin q.card → Fin 4) → ℝ, Real.cos (pauliDot ω b)
        ∂(gaussianSpectralMeasure (k := q.card) γ) := by
    have hint : Integrable (fun ω : (Fin q.card → Fin 4) → ℝ =>
        Complex.exp ((pauliDot ω b : ℝ) * Complex.I))
        (gaussianSpectralMeasure (k := q.card) γ) := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 ?_
      · have hdot : Measurable (fun ω : (Fin q.card → Fin 4) → ℝ => pauliDot ω b) := by
          unfold pauliDot
          exact Finset.measurable_sum _ fun a _ =>
            (measurable_pi_apply (X := fun _ : Fin q.card → Fin 4 => ℝ) a).mul_const (b a)
        exact ((Complex.continuous_ofReal.measurable.comp hdot).mul_const Complex.I).cexp
      · filter_upwards with ω
        rw [Complex.norm_exp_ofReal_mul_I]
    have hcomp := Complex.reCLM.integral_comp_comm hint
    change Complex.reCLM (∫ ω : (Fin q.card → Fin 4) → ℝ,
        Complex.exp ((pauliDot ω b : ℝ) * Complex.I)
        ∂(gaussianSpectralMeasure (k := q.card) γ)) = _
    rw [← hcomp]
    congr 1
    ext ω
    change (Complex.exp ((pauliDot ω b : ℝ) * Complex.I)).re = _
    rw [Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hrhs :
      (∏ a : Fin q.card → Fin 4, Complex.exp ((-(v : ℝ) * (b a) ^ 2 / 2 : ℝ) : ℂ)).re =
      Real.exp (-(γ : ℝ) * (((subsystemDim q : ℝ) / 4) * ∑ a, (b a) ^ 2)) := by
    rw [← Complex.exp_sum]
    have hsum : (∑ a : Fin q.card → Fin 4, ((-(v : ℝ) * (b a) ^ 2 / 2 : ℝ) : ℂ)) =
        ((-(γ : ℝ) * (((subsystemDim q : ℝ) / 4) * ∑ a : Fin q.card → Fin 4, (b a) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      simp only [v, subsystemDim, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      push_cast
      ring
    rw [hsum, ← Complex.ofReal_exp, Complex.ofReal_re]
  calc
    Real.exp (-(γ : ℝ) * (((subsystemDim q : ℝ) / 4) * ∑ a, (b a) ^ 2))
        = (∏ a : Fin q.card → Fin 4, Complex.exp ((-(v : ℝ) * (b a) ^ 2 / 2 : ℝ) : ℂ)).re :=
          hrhs.symm
    _ = (∫ ω : (Fin q.card → Fin 4) → ℝ,
          Complex.exp ((pauliDot ω b : ℝ) * Complex.I)
          ∂(gaussianSpectralMeasure (k := q.card) γ)).re := hre.symm
    _ = ∫ ω : (Fin q.card → Fin 4) → ℝ, Real.cos (pauliDot ω b)
          ∂(gaussianSpectralMeasure (k := q.card) γ) := hlhs

/-! ### Confirmed Erratum `e002`: Three Lean-verified defects in Def. 2, Thm. 2, and Eq. (F4) -/

/-- Computational basis state `|0⟩` on 1 qubit (used in finite counterexamples). -/
def basisKet0 : Ket (Reg 1) where
  vec := fun x => if x 0 = false then 1 else 0
  normalized' := by
    have hcard : (∑ x : Reg 1, ‖(if x 0 = false then (1 : ℂ) else 0)‖ ^ 2) = 1 := by
      have heq : (Finset.univ : Finset (Reg 1)) = {fun _ => false, fun _ => true} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hx : x 0
        · left; funext i; fin_cases i; exact hx
        · right; funext i; fin_cases i; exact hx
      rw [heq, Finset.sum_pair]
      · simp
      · intro h
        have := congrFun h 0
        simp at this
    simpa [Ket.vec, EuclideanSpace.norm_eq, Real.sqrt_eq_one] using congrArg Real.sqrt hcard

/-- Computational basis state `|1⟩` on 1 qubit (used in finite counterexamples). -/
def basisKet1 : Ket (Reg 1) where
  vec := fun x => if x 0 = true then 1 else 0
  normalized' := by
    have hcard : (∑ x : Reg 1, ‖(if x 0 = true then (1 : ℂ) else 0)‖ ^ 2) = 1 := by
      have heq : (Finset.univ : Finset (Reg 1)) = {fun _ => false, fun _ => true} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hx : x 0
        · left; funext i; fin_cases i; exact hx
        · right; funext i; fin_cases i; exact hx
      rw [heq, Finset.sum_pair]
      · simp
      · intro h
        have := congrFun h 0
        simp at this
    simpa [Ket.vec, EuclideanSpace.norm_eq, Real.sqrt_eq_one] using congrArg Real.sqrt hcard

private theorem basisState_diff_norm_sq :
    ‖(reducedState (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0)).M -
      (reducedState (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1)).M‖ ^ 2 = 2 := by
  have hnorm :
      ‖(reducedState (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0)).M -
        (reducedState (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1)).M‖ ^ 2 =
      traceFeature (MState.pure basisKet0).M (MState.pure basisKet0).M -
      2 * traceFeature (MState.pure basisKet0).M (MState.pure basisKet1).M +
      traceFeature (MState.pure basisKet1).M (MState.pure basisKet1).M := by
    rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
    have htr : ∀ ρ σ : MState (Reg 1),
        traceFeature (subsystemReducedState (Finset.univ : Finset (Fin 1)) ρ).M
          (subsystemReducedState (Finset.univ : Finset (Fin 1)) σ).M =
        traceFeature ρ.M σ.M := by
      intro ρ σ
      rw [TraceQKernel23.subsystemTraceKernel_eq_pauli, traceFeature_eq_pauli]
      unfold TraceQKernel23.weightedTraceKernel
      simp only [Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, mul_assoc,
        Finset.subset_univ, Finset.filter_true]
    simp only [reducedState, id_eq]
    change traceFeature _ _ - 2 * traceFeature _ _ + traceFeature _ _ = _
    rw [htr, htr, htr]
  rw [hnorm]
  have htr_pure : ∀ (ψ φ : Ket (Reg 1)),
      traceFeature (MState.pure ψ).M (MState.pure φ).M =
        ‖∑ x : Reg 1, star (ψ x) * φ x‖ ^ 2 := by
    intro ψ φ
    have hmat : ∀ (η : Ket (Reg 1)) (i j : Reg 1), (MState.pure η).M.mat i j = η i * star (η j) :=
      fun _ _ _ => rfl
    have h1 : ((MState.pure ψ).M.mat * (MState.pure φ).M.mat).trace =
        (∑ x : Reg 1, star (ψ x) * φ x) * (starRingEnd ℂ) (∑ x : Reg 1, star (ψ x) * φ x) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hmat, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      change ψ i * star (ψ j) * (φ j * star (φ i)) =
        star (ψ j) * φ j * (star (star (ψ i)) * star (φ i))
      rw [star_star]
      ring
    unfold traceFeature
    rw [h1, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [htr_pure, htr_pure, htr_pure]
  have heq : (Finset.univ : Finset (Reg 1)) = {fun _ => false, fun _ => true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · left; funext i; fin_cases i; exact hx
    · right; funext i; fin_cases i; exact hx
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
    have := congrFun h 0; simp at this
  have h0f : basisKet0 (fun _ => false) = 1 := by change (if false = false then 1 else 0) = 1; rfl
  have h0t : basisKet0 (fun _ => true) = 0 := by change (if true = false then 1 else 0) = 0; rfl
  have h1f : basisKet1 (fun _ => false) = 0 := by change (if false = true then 1 else 0) = 0; rfl
  have h1t : basisKet1 (fun _ => true) = 1 := by change (if true = true then 1 else 0) = 1; rfl
  simp only [heq, Finset.sum_pair hne, h0f, h0t, h1f, h1t]
  norm_num

/-- **Erratum `e002` (part 1 — Eq. (13) vs Eq. (F1))**: on single-qubit orthogonal pure states
`|0⟩⟨0|` and `|1⟩⟨1|`, the unsquared norm printed in Definition 2 Eq. (13) equals `1/√2`, whereas
the squared Hilbert–Schmidt trace used in Appendix F.1 Eq. (F1) equals `1/2 ≠ 1/√2`. -/
theorem erratum_eq13_vs_eqF1_disagreement :
    rdmDistancePrinted (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0) (MState.pure basisKet1) =
      1 / Real.sqrt 2 ∧
    rdmDistanceSq (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0) (MState.pure basisKet1) =
      1 / 2 ∧
    rdmDistancePrinted (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0) (MState.pure basisKet1) ≠
      rdmDistanceSq (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0) (MState.pure basisKet1) := by
  have hsq := basisState_diff_norm_sq
  have hnorm : ‖(reducedState (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0)).M -
      (reducedState (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1)).M‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have h1 : rdmDistancePrinted (Finset.univ : Finset (Fin 1)) id
      (MState.pure basisKet0) (MState.pure basisKet1) = 1 / Real.sqrt 2 := by
    unfold rdmDistancePrinted
    rw [hnorm]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : rdmDistanceSq (Finset.univ : Finset (Fin 1)) id
      (MState.pure basisKet0) (MState.pure basisKet1) = 1 / 2 := by
    unfold rdmDistanceSq
    rw [hsq]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have h2eq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [heq]
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2eq
  norm_num at h2eq

/-- **Erratum `e002` (part 2 — Theorem 2 Eq. (32) omits Bochner positive-definiteness)**:
the function `f(u) = 1 + u` satisfies Definition 2's sole stated condition `f(0) = 1`, yet on
`|0⟩⟨0|` and `|1⟩⟨1|` it evaluates to `3/2 > 1`, so NO probability measure `P` can satisfy
Theorem 2 Eq. (32). -/
theorem erratum_thm2_missing_bochner_positivity :
    let f : ℝ → ℝ := fun u => 1 + u
    f 0 = 1 ∧
      ∀ (P : Measure ((Fin (Finset.univ : Finset (Fin 1)).card → Fin 4) → ℝ))
        [IsProbabilityMeasure P],
        f (rdmDistanceSq (Finset.univ : Finset (Fin 1)) id
            (MState.pure basisKet0) (MState.pure basisKet1)) ≠
          ∫ ω, (Real.cos (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0))) *
                  Real.cos (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1))) +
                Real.sin (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0))) *
                  Real.sin (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1)))) ∂P := by
  intro f
  refine ⟨by simp [f], ?_⟩
  intro P _ heq
  have hd : rdmDistanceSq (Finset.univ : Finset (Fin 1)) id
      (MState.pure basisKet0) (MState.pure basisKet1) = 1 / 2 :=
    erratum_eq13_vs_eqF1_disagreement.2.1
  have hlhs : f (rdmDistanceSq (Finset.univ : Finset (Fin 1)) id
      (MState.pure basisKet0) (MState.pure basisKet1)) = 3 / 2 := by
    rw [hd]; norm_num [f]
  have hrhs_le :
      ∫ ω, (Real.cos (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0))) *
              Real.cos (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1))) +
            Real.sin (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0))) *
              Real.sin (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1)))) ∂P ≤ 1 := by
    have hpt : ∀ ω,
        Real.cos (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0))) *
          Real.cos (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1))) +
        Real.sin (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0))) *
          Real.sin (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1))) ≤ 1 := by
      intro ω
      rw [← Real.cos_sub]
      exact Real.cos_le_one _
    by_cases hint : Integrable (fun ω =>
        Real.cos (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0))) *
          Real.cos (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1))) +
        Real.sin (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet0))) *
          Real.sin (pauliDot ω (pauliCoord (Finset.univ : Finset (Fin 1)) id (MState.pure basisKet1)))) P
    · calc
        _ ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono hint (integrable_const 1) hpt
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    · rw [integral_undef hint]
      norm_num
  linarith

/-- **Erratum `e002` (part 3 — Eqs. (A2) and (F4) omit the Fourier phase `e^{-i ωᵀ Δ}`)**:
any constant nonnegative function `ω ↦ c` on `ℝ^d` (`d ≥ 1`) has Lebesgue integral `0` (if `c = 0`)
or `∞` (if `c > 0`), never `1`; thus the printed phase-free formula in Eqs. (A2)/(F4) cannot
define a probability density. -/
theorem erratum_eqF4_missing_fourier_phase {d : ℕ} (hd : 0 < d) (c : ℝ≥0∞) :
    (∫⁻ _ω : Fin d → ℝ, c ∂(volume : Measure (Fin d → ℝ))) ≠ 1 := by
  rw [lintegral_const]
  have hvol : (volume : Measure (Fin d → ℝ)) Set.univ = ⊤ := by
    change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) Set.univ = ⊤
    rw [Measure.pi_univ]
    have hreal : (volume : Measure ℝ) Set.univ = ⊤ := Real.volume_univ
    simp only [hreal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.top_pow hd.ne'
  rw [hvol]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [ENNReal.mul_top hc]
    exact ENNReal.top_ne_one

end

end QatlibQuantumMachineLearning.Papers.DetRandQKern22
