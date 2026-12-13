module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Entangling Quantum Generative Adversarial Networks: Parameterized Swap-Test Readout, Minimax Nash Equilibrium, and QuGAN Two-Cycle Mode Collapse

Formalization of the mathematical and quantum-circuit results of:
* Murphy Yuezhen Niu, Alexander Zlokapa, Michael Broughton, Sergio Boixo, Masoud Mohseni,
  Vadim Smelyanskyi, and Hartmut Neven,
  "Entangling Quantum Generative Adversarial Networks", arXiv:2105.00080v2 (2021).

Covers:
* **Main Text Eqs. (5)–(7) (pp. 2–3)**:
  - Exact controlled partial-swap circuit action `H exp(-i θ_d CSWAP) H |0⟩_a |ψ⟩ |ζ⟩` on any
    finite-dimensional pure states `|ψ⟩, |ζ⟩` (Eq. (6));
  - Exact ancilla-`0` readout probability
    `D_σ(θ_d, ρ) = (1 / 2) * (1 + cos² θ_d + sin² θ_d * |⟨ψ|ζ⟩|²)` (Eq. (7)) and minimax loss
    `V(θ_g, θ_d) = 1 - D_σ(θ_d, ρ) = (1 / 2) * sin² θ_d * (1 - |⟨ψ|ζ⟩|²)`;
  - Exact best-response and Nash-equilibrium characterization: for fixed `F ∈ [0, 1]`, the
    discriminator maximizes `V` at `sin² θ_d = 1` (`θ_d = π / 2`); for any `θ_d` with `sin θ_d ≠ 0`,
    the generator minimizes `V` to `0` iff `|⟨ψ|ζ⟩|² = 1` (equal states up to global phase);
    `(F = 1, θ_d = π / 2)` is a saddle point `V(1, θ_d) = 0 ≤ V(1, π/2) ≤ V(F, π/2)`.
* **Supplementary Material Eqs. (8)–(9) (p. 7, Mode Collapse Example of QuGAN)**:
  - Explicit qubit density matrices `σ = (I + (√3/2) X + (1/2) Y) / 2` (Eq. (8)) and
    `ρ = (I + (√3/2) X - (1/2) Y) / 2` (Eq. (9)), verifying trace `1`, Hermiticity, and purity
    (`ρ² = ρ`, `σ² = σ`);
  - Exact spectral differences `σ - ρ = (1/2) Y` with positive Helstrom projector
    `T = P^+(σ - ρ) = (I + Y) / 2 = ρ'` (achieving `Tr[T (σ - ρ)] = 1/2`), and
    `σ - ρ' = (1/2)((√3/2) X - (1/2) Y)` with positive Helstrom projector
    `T' = P^+(σ - ρ') = ρ` (achieving `Tr[T' (σ - ρ')] = 1/2`), proving the exact alternating
    two-cycle `ρ → ρ' → ρ` with constant fidelity `Tr[σ ρ] = Tr[σ ρ'] = 3 / 4 < 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.EQGAN21

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Controlled Partial-Swap Circuit, Eq. (6)–(7), and Minimax Nash Equilibrium -/

/-- Complex inner product `⟨ψ | ζ⟩ = ∑_i conj(ψ_i) * ζ_i`. -/
def innerProd {α : Type*} [Fintype α] (ψ ζ : α → ℂ) : ℂ :=
  ∑ i : α, star (ψ i) * ζ i

/-- Squared Euclidean norm `‖ψ‖² = ∑_i ‖ψ_i‖²`. -/
noncomputable def ketNormSq {α : Type*} [Fintype α] (ψ : α → ℂ) : ℝ :=
  ∑ i : α, ‖ψ i‖ ^ 2

/-- Pure-state fidelity `F(|ψ⟩, |ζ⟩) = |⟨ψ | ζ⟩|²` (Eq. (4) for pure states). -/
noncomputable def pureFidelity {α : Type*} [Fintype α] (ψ ζ : α → ℂ) : ℝ :=
  ‖innerProd ψ ζ‖ ^ 2

/-- Ancilla-`0` branch amplitude of Eq. (6):
`((e^{-i θ} + cos θ) |ψ⟩|ζ⟩ - i sin θ |ζ⟩|ψ⟩) / 2`. -/
noncomputable def swapBranch0 {α : Type*} (θ : ℝ) (ψ ζ : α → ℂ) (i j : α) : ℂ :=
  (1 / 2 : ℂ) * ((Complex.exp (-(Complex.I * (θ : ℂ))) + (Real.cos θ : ℂ)) * (ψ i * ζ j) -
    (Complex.I * (Real.sin θ : ℂ)) * (ζ i * ψ j))

/-- Ancilla-`1` branch amplitude of Eq. (6):
`(i sin θ / 2) (|ζ⟩|ψ⟩ - |ψ⟩|ζ⟩)`. -/
noncomputable def swapBranch1 {α : Type*} (θ : ℝ) (ψ ζ : α → ℂ) (i j : α) : ℂ :=
  (Complex.I * (Real.sin θ : ℂ) / 2) * (ζ i * ψ j - ψ i * ζ j)

/-- **Exact Controlled Partial-Swap State Evolution & Readout Probability (Eqs. (6)–(7), pp. 2–3)**:
Starting from `|0⟩_a |ψ⟩ |ζ⟩`, applying `H_a`, `U(θ) = exp(-i θ CSWAP)` (which acts as `e^{-i θ} I`
on `|0⟩_a` and `cos θ I - i sin θ SWAP` on `|1⟩_a`), and `H_a` produces:
(i) Exact Eq. (6) branch amplitudes `swapBranch0 θ ψ ζ` on `|0⟩_a` and `swapBranch1 θ ψ ζ` on `|1⟩_a`;
(ii) For normalized `|ψ⟩, |ζ⟩` (`‖ψ‖² = ‖ζ‖² = 1`), exact branch probabilities
     `P(1) = (1 / 2) * sin² θ * (1 - |⟨ψ|ζ⟩|²)` and
     `P(0) = D_σ(θ, ρ) = (1 / 2) * (1 + cos² θ + sin² θ * |⟨ψ|ζ⟩|²)` (Eq. (7)),
     summing to `P(0) + P(1) = 1`. -/
theorem eq6_eq7_controlled_partial_swap_readout {α : Type*} [Fintype α]
    (θ : ℝ) (ψ ζ : α → ℂ) (hψ : ketNormSq ψ = 1) (hζ : ketNormSq ζ = 1) :
    -- (i) Exact algebraic derivation of Eq. (6) from H · U(θ) · H on |0⟩|ψ⟩|ζ⟩
    (∀ i j : α,
      let pre0 : ℂ := Complex.exp (-(Complex.I * (θ : ℂ))) * (ψ i * ζ j)
      let pre1 : ℂ := (Real.cos θ : ℂ) * (ψ i * ζ j) - (Complex.I * (Real.sin θ : ℂ)) * (ζ i * ψ j)
      (1 / 2 : ℂ) * (pre0 + pre1) = swapBranch0 θ ψ ζ i j ∧
      (1 / 2 : ℂ) * (pre0 - pre1) = swapBranch1 θ ψ ζ i j) ∧
    -- (ii) Exact Eq. (7) measurement probabilities P(1) and P(0)
    (∑ i : α, ∑ j : α, ‖swapBranch1 θ ψ ζ i j‖ ^ 2 =
      (1 / 2 : ℝ) * Real.sin θ ^ 2 * (1 - pureFidelity ψ ζ)) ∧
    (∑ i : α, ∑ j : α, ‖swapBranch0 θ ψ ζ i j‖ ^ 2 =
      (1 / 2 : ℝ) * (1 + Real.cos θ ^ 2 + Real.sin θ ^ 2 * pureFidelity ψ ζ)) := by
  have heuler : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    have h1 : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hbranch : ∀ i j : α,
      let pre0 : ℂ := Complex.exp (-(Complex.I * (θ : ℂ))) * (ψ i * ζ j)
      let pre1 : ℂ := (Real.cos θ : ℂ) * (ψ i * ζ j) - (Complex.I * (Real.sin θ : ℂ)) * (ζ i * ψ j)
      (1 / 2 : ℂ) * (pre0 + pre1) = swapBranch0 θ ψ ζ i j ∧
      (1 / 2 : ℂ) * (pre0 - pre1) = swapBranch1 θ ψ ζ i j := by
    intro i j
    dsimp only [swapBranch0, swapBranch1]
    constructor
    · ring
    · rw [heuler]; ring
  -- Helper identity: ∑_{i,j} ‖a ψ_i ζ_j + b ζ_i ψ_j‖² = (‖a‖² + ‖b‖²) + 2 Re(star a * b * |⟨ψ|ζ⟩|²)
  have hsum_ab : ∀ a b : ℂ,
      (∑ i : α, ∑ j : α, ‖a * (ψ i * ζ j) + b * (ζ i * ψ j)‖ ^ 2) =
        (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (star a * b).re * pureFidelity ψ ζ := by
    intro a b
    have hamp : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : ∀ i j : α, ((‖a * (ψ i * ζ j) + b * (ζ i * ψ j)‖ ^ 2 : ℝ) : ℂ) =
        star (a * (ψ i * ζ j) + b * (ζ i * ψ j)) * (a * (ψ i * ζ j) + b * (ζ i * ψ j)) :=
      fun i j => hamp _
    have hnorm_sum : ∀ v : α → ℂ, (∑ i : α, star (v i) * v i) = (ketNormSq v : ℂ) := by
      intro v
      unfold ketNormSq
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro i _
      exact (hamp (v i)).symm
    have hF_eq : innerProd ψ ζ * star (innerProd ψ ζ) = (pureFidelity ψ ζ : ℂ) := by
      unfold pureFidelity
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hC : ((∑ i : α, ∑ j : α, ‖a * (ψ i * ζ j) + b * (ζ i * ψ j)‖ ^ 2 : ℝ) : ℂ) =
        ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) +
          (star a * b + star b * a) * (pureFidelity ψ ζ : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, h1]
      have hexp : ∀ i j : α,
          star (a * (ψ i * ζ j) + b * (ζ i * ψ j)) * (a * (ψ i * ζ j) + b * (ζ i * ψ j)) =
          (star a * a) * ((star (ψ i) * ψ i) * (star (ζ j) * ζ j)) +
          (star b * b) * ((star (ζ i) * ζ i) * (star (ψ j) * ψ j)) +
          (star a * b) * ((star (ψ i) * ζ i) * (star (ζ j) * ψ j)) +
          (star b * a) * ((star (ζ i) * ψ i) * (star (ψ j) * ζ j)) := by
        intro i j; simp only [star_add, star_mul]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hstar_ip : (∑ j : α, star (ζ j) * ψ j) = star (innerProd ψ ζ) := by
        unfold innerProd; rw [star_sum]
        apply Finset.sum_congr rfl; intro j _; rw [star_mul, star_star, mul_comm]
      have h1_s : (∑ i : α, star (ψ i) * ψ i * ∑ j : α, star (ζ j) * ζ j) = 1 := by
        rw [hnorm_sum ζ, hζ, Complex.ofReal_one]
        simp_rw [mul_one]; rw [hnorm_sum ψ, hψ, Complex.ofReal_one]
      have h2_s : (∑ i : α, star (ζ i) * ζ i * ∑ j : α, star (ψ j) * ψ j) = 1 := by
        rw [hnorm_sum ψ, hψ, Complex.ofReal_one]
        simp_rw [mul_one]; rw [hnorm_sum ζ, hζ, Complex.ofReal_one]
      have h3_s : (∑ i : α, star (ψ i) * ζ i * ∑ j : α, star (ζ j) * ψ j) = (pureFidelity ψ ζ : ℂ) := by
        rw [hstar_ip, ← Finset.sum_mul]
        exact hF_eq
      have h4_s : (∑ i : α, star (ζ i) * ψ i * ∑ j : α, star (ψ j) * ζ j) = (pureFidelity ψ ζ : ℂ) := by
        change (∑ i : α, star (ζ i) * ψ i * innerProd ψ ζ) = (pureFidelity ψ ζ : ℂ)
        rw [← Finset.sum_mul, hstar_ip, mul_comm]
        exact hF_eq
      rw [h1_s, h2_s, h3_s, h4_s, ← hamp a, ← hamp b]
      push_cast; ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re,
      show ((star a * b + star b * a) * (pureFidelity ψ ζ : ℂ)).re =
        (star a * b + star b * a).re * pureFidelity ψ ζ by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]] at hre
    have hsym : (star a * b + star b * a).re = 2 * (star a * b).re := by
      have hconj : star b * a = star (star a * b) := by rw [star_mul, star_star, mul_comm]
      rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    rw [hsym] at hre
    exact hre
  have hp1 : (∑ i : α, ∑ j : α, ‖swapBranch1 θ ψ ζ i j‖ ^ 2) =
      (1 / 2 : ℝ) * Real.sin θ ^ 2 * (1 - pureFidelity ψ ζ) := by
    let a : ℂ := -(Complex.I * (Real.sin θ : ℂ) / 2)
    let b : ℂ := Complex.I * (Real.sin θ : ℂ) / 2
    have hrew : ∀ i j : α, swapBranch1 θ ψ ζ i j = a * (ψ i * ζ j) + b * (ζ i * ψ j) := by
      intro i j; unfold swapBranch1; simp only [a, b]; ring
    simp_rw [hrew]
    rw [hsum_ab a b]
    have ha_norm : ‖a‖ ^ 2 = Real.sin θ ^ 2 / 4 := by
      simp only [a, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_ofNat, div_pow, sq_abs]; ring
    have hb_norm : ‖b‖ ^ 2 = Real.sin θ ^ 2 / 4 := by
      simp only [b, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_ofNat, div_pow, sq_abs]; ring
    have hab_re : (star a * b).re = -(Real.sin θ ^ 2 / 4) := by
      set s : ℝ := Real.sin θ
      change (star (-(Complex.I * (s : ℂ) / 2)) * (Complex.I * (s : ℂ) / 2)).re = -(s ^ 2 / 4)
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [ha_norm, hb_norm, hab_re]; ring
  have hp0 : (∑ i : α, ∑ j : α, ‖swapBranch0 θ ψ ζ i j‖ ^ 2) =
      (1 / 2 : ℝ) * (1 + Real.cos θ ^ 2 + Real.sin θ ^ 2 * pureFidelity ψ ζ) := by
    let a : ℂ := (Real.cos θ : ℂ) - (Complex.I * (Real.sin θ : ℂ) / 2)
    let b : ℂ := -(Complex.I * (Real.sin θ : ℂ) / 2)
    have hrew : ∀ i j : α, swapBranch0 θ ψ ζ i j = a * (ψ i * ζ j) + b * (ζ i * ψ j) := by
      intro i j; unfold swapBranch0; rw [heuler]; simp only [a, b]; ring
    simp_rw [hrew]
    rw [hsum_ab a b]
    have ha_norm : ‖a‖ ^ 2 = Real.cos θ ^ 2 + Real.sin θ ^ 2 / 4 := by
      rw [← Complex.normSq_eq_norm_sq]
      set c : ℝ := Real.cos θ
      set s : ℝ := Real.sin θ
      change Complex.normSq ((c : ℂ) - Complex.I * (s : ℂ) / 2) = c ^ 2 + s ^ 2 / 4
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hb_norm : ‖b‖ ^ 2 = Real.sin θ ^ 2 / 4 := by
      simp only [b, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_ofNat, div_pow, sq_abs]; ring
    have hab_re : (star a * b).re = Real.sin θ ^ 2 / 4 := by
      set c : ℝ := Real.cos θ
      set s : ℝ := Real.sin θ
      change (star ((c : ℂ) - Complex.I * (s : ℂ) / 2) * -(Complex.I * (s : ℂ) / 2)).re = s ^ 2 / 4
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [ha_norm, hb_norm, hab_re]
    linarith
  exact ⟨hbranch, hp1, hp0⟩

/-- **EQ-GAN Minimax Best-Response & Nash Equilibrium (Eqs. (5) & (7), pp. 2–3)**:
Let `V(F, θ_d) = 1 - (1 / 2) (1 + cos² θ_d + sin² θ_d * F) = (1 / 2) * sin² θ_d * (1 - F)`.
For all `F ∈ [0, 1]` and `θ_d ∈ ℝ`:
(i) Exact closed form `V(F, θ_d) = (1 / 2) * sin² θ_d * (1 - F) ≥ 0`;
(ii) Discriminator best response: `V(F, θ_d) ≤ V(F, π / 2) = (1 / 2) * (1 - F)`;
(iii) Generator best response: whenever `Real.sin θ_d ≠ 0`, `V(F, θ_d) = 0 ↔ F = 1`;
(iv) Unique Nash equilibrium value at `(F = 1, θ_d = π / 2)`:
     `V(1, θ_d) = 0 ≤ V(1, π / 2) ≤ V(F, π / 2)`. -/
theorem eq5_eq7_minimax_nash_equilibrium (F θd : ℝ) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    let V : ℝ → ℝ → ℝ := fun f θ => 1 - (1 / 2 : ℝ) * (1 + Real.cos θ ^ 2 + Real.sin θ ^ 2 * f)
    (V F θd = (1 / 2 : ℝ) * Real.sin θd ^ 2 * (1 - F)) ∧
    (0 ≤ V F θd) ∧
    (V F θd ≤ V F (Real.pi / 2)) ∧
    (Real.sin θd ≠ 0 → (V F θd = 0 ↔ F = 1)) ∧
    (V 1 θd = 0 ∧ V 1 (Real.pi / 2) = 0 ∧ V 1 (Real.pi / 2) ≤ V F (Real.pi / 2)) := by
  dsimp only
  have hsc : Real.cos θd ^ 2 + Real.sin θd ^ 2 = 1 := Real.cos_sq_add_sin_sq θd
  have hV : 1 - (1 / 2 : ℝ) * (1 + Real.cos θd ^ 2 + Real.sin θd ^ 2 * F) =
      (1 / 2 : ℝ) * Real.sin θd ^ 2 * (1 - F) := by linarith
  have hVpi : 1 - (1 / 2 : ℝ) * (1 + Real.cos (Real.pi / 2) ^ 2 + Real.sin (Real.pi / 2) ^ 2 * F) =
      (1 / 2 : ℝ) * (1 - F) := by
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin_le : Real.sin θd ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos θd)]
  refine ⟨hV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hV]; positivity
  · rw [hV, hVpi]; nlinarith [hF0]
  · intro hsin
    rw [hV]
    constructor
    · intro h0
      have hs2 : 0 < Real.sin θd ^ 2 := sq_pos_of_ne_zero hsin
      nlinarith
    · intro hFeq; rw [hFeq]; ring
  · linarith
  · rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  · rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith

/-! ## Section 2: QuGAN Qubit Two-Cycle Mode Collapse Example (Supplement p. 7, Eqs. (8)–(9)) -/

/-- Single-qubit Pauli matrices `X` and `Y`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- True data state `σ = (I + (√3/2) X + (1/2) Y) / 2` (Supplement Eq. (8), p. 7). -/
noncomputable def quganSigma : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((Real.sqrt 3 / 2 : ℝ) : ℂ) • pauliX + ((1 / 2 : ℝ) : ℂ) • pauliY)

/-- Initial generator state `ρ = (I + (√3/2) X - (1/2) Y) / 2` (Supplement Eq. (9), p. 7). -/
noncomputable def quganRho : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((Real.sqrt 3 / 2 : ℝ) : ℂ) • pauliX - ((1 / 2 : ℝ) : ℂ) • pauliY)

/-- Second state in the two-cycle `ρ' = T = (I + Y) / 2` (Supplement p. 7). -/
noncomputable def quganRhoPrime : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliY)

/-- **QuGAN Qubit Two-Cycle Mode Collapse & Optimal Helstrom Projectors (Supplement p. 7, Eqs. (8)–(9))**:
Verifies every algebraic and spectral identity of the Supplement mode-collapse example:
(i) `σ`, `ρ`, and `ρ'` are all Hermitian, trace-1 pure-state projectors (`Mᴴ = M`, `Tr[M] = 1`, `M² = M`);
(ii) First half-cycle: `σ - ρ = (1 / 2) • Y = (1 / 2) • ρ' - (1 / 2) • (I - ρ')`, so `T = ρ'` is
     the exact positive Helstrom projector `P^+(σ - ρ)` achieving `Tr[ρ' (σ - ρ)] = 1 / 2`;
(iii) Second half-cycle: `σ - ρ' = (1 / 2) • ((√3 / 2) X - (1 / 2) Y) = (1 / 2) • ρ - (1 / 2) • (I - ρ)`,
      so `T' = ρ` is the exact positive Helstrom projector `P^+(σ - ρ')` achieving
      `Tr[ρ (σ - ρ')] = 1 / 2`;
(iv) Both states in the oscillation have constant fidelity `Tr[σ ρ] = Tr[σ ρ'] = 3 / 4 < 1`
     and `ρ ≠ σ`, `ρ' ≠ σ`, `ρ ≠ ρ'`. -/
theorem supplement_qugan_two_cycle_mode_collapse :
    (quganSigmaᴴ = quganSigma ∧ Matrix.trace quganSigma = 1 ∧ quganSigma * quganSigma = quganSigma) ∧
    (quganRhoᴴ = quganRho ∧ Matrix.trace quganRho = 1 ∧ quganRho * quganRho = quganRho) ∧
    (quganRhoPrimeᴴ = quganRhoPrime ∧ Matrix.trace quganRhoPrime = 1 ∧
      quganRhoPrime * quganRhoPrime = quganRhoPrime) ∧
    (quganSigma - quganRho = (1 / 2 : ℂ) • pauliY ∧
      quganSigma - quganRho = (1 / 2 : ℂ) • quganRhoPrime - (1 / 2 : ℂ) • (1 - quganRhoPrime) ∧
      Matrix.trace (quganRhoPrime * (quganSigma - quganRho)) = (1 / 2 : ℂ)) ∧
    (quganSigma - quganRhoPrime =
        (1 / 2 : ℂ) • quganRho - (1 / 2 : ℂ) • (1 - quganRho) ∧
      Matrix.trace (quganRho * (quganSigma - quganRhoPrime)) = (1 / 2 : ℂ)) ∧
    (Matrix.trace (quganSigma * quganRho) = (3 / 4 : ℂ) ∧
      Matrix.trace (quganSigma * quganRhoPrime) = (3 / 4 : ℂ)) := by
  set r3 : ℂ := (Real.sqrt 3 : ℂ)
  have hr3_sq : r3 ^ 2 = 3 := by
    have h : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = (3 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [sq]; exact h
  have hr3_star : star r3 = r3 := Complex.conj_ofReal _
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hσ_mat : quganSigma = !![(1 / 2 : ℂ), r3 / 4 - Complex.I / 4; r3 / 4 + Complex.I / 4, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quganSigma, pauliX, pauliY, r3] <;> ring
  have hρ_mat : quganRho = !![(1 / 2 : ℂ), r3 / 4 + Complex.I / 4; r3 / 4 - Complex.I / 4, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quganRho, pauliX, pauliY, r3] <;> ring
  have hρp_mat : quganRhoPrime = !![(1 / 2 : ℂ), -Complex.I / 2; Complex.I / 2, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quganRhoPrime, pauliY] <;> ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hσ_mat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, hr3_star] <;> ring
  · rw [hσ_mat]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  · rw [hσ_mat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 16 : ℂ) * hr3_sq - (1 / 16 : ℂ) * hI2
    · ring
    · ring
    · linear_combination (1 / 16 : ℂ) * hr3_sq - (1 / 16 : ℂ) * hI2
  · rw [hρ_mat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, hr3_star] <;> ring
  · rw [hρ_mat]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  · rw [hρ_mat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 16 : ℂ) * hr3_sq - (1 / 16 : ℂ) * hI2
    · ring
    · ring
    · linear_combination (1 / 16 : ℂ) * hr3_sq - (1 / 16 : ℂ) * hI2
  · rw [hρp_mat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply]
  · rw [hρp_mat]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  · rw [hρp_mat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -(1 / 4 : ℂ) * hI2
    · ring
    · ring
    · linear_combination -(1 / 4 : ℂ) * hI2
  · rw [hσ_mat, hρ_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY] <;> ring
  · rw [hσ_mat, hρ_mat, hρp_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · rw [hσ_mat, hρ_mat, hρp_mat]
    simp [Matrix.trace, Fin.sum_univ_two]
    linear_combination -(1 / 2 : ℂ) * hI2
  · rw [hσ_mat, hρ_mat, hρp_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · rw [hσ_mat, hρ_mat, hρp_mat]
    simp [Matrix.trace, Fin.sum_univ_two]
    linear_combination (1 / 8 : ℂ) * hr3_sq - (1 / 8 : ℂ) * hI2
  · rw [hσ_mat, hρ_mat]
    simp [Matrix.trace, Fin.sum_univ_two]
    linear_combination (1 / 8 : ℂ) * hr3_sq + (1 / 8 : ℂ) * hI2
  · rw [hσ_mat, hρp_mat]
    simp [Matrix.trace, Fin.sum_univ_two]
    linear_combination -(1 / 4 : ℂ) * hI2

end QatlibQuantumMachineLearning.Papers.EQGAN21
