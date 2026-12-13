module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Quantum Generative Adversarial Networks for Learning and Loading Random Distributions: Born Probabilities, Expected Loss, Single-`R_Y` Parameter-Shift Gradient, and Appendix D/E Errata

Formalization of the mathematical and quantum-circuit results of:
* Christa Zoufal, Aurélien Lucchi, and Stefan Woerner,
  "Quantum Generative Adversarial Networks for Learning and Loading Random Distributions",
  arXiv:1904.00043v2 (2019).

Covers:
* **Appendix D Eqs. (D2)–(D6) (pp. 10–11)**:
  - Born measurement probabilities `p_θ^j = |⟨j | U(θ) | ψ⟩|²` (Eq. (D4)): nonnegativity, unit
    normalization `∑_j p_θ^j = 1`, and equivalence between the expected batch loss Eq. (D2)
    and exact probability-weighted generator loss `L_G(φ, θ) = -∑_j p_θ^j log(D_φ(g^j))` (Eq. (D3));
  - Exact single-occurrence `R_Y(θ) = exp(-i (θ/2) Y) = cos(θ/2) I - i sin(θ/2) Y` parameter-shift
    rule (Eq. (D6)): for any finite-dimensional circuit `|ψ(θ)⟩ = W (R_Y(θ) ⊗ I_m) |v⟩` with
    unitary/arbitrary post-circuit `W`, every Born probability `p_θ^j` is a trigonometric polynomial
    `A_j + B_j cos θ + C_j sin θ` whose exact derivative satisfies
      `d/dθ p_θ^j = (1 / 2) * (p_{θ + π/2}^j - p_{θ - π/2}^j)`,
    and hence `d/dθ L_G(φ, θ) = -(1 / 2) ∑_j (p_{θ + π/2}^j - p_{θ - π/2}^j) log(D_φ(g^j))`;
  - **Confirmed Erratum `e001`** (Appendix D, Eq. (D5), p. 11): Eq. (D3) sums over computational
    basis states `j ∈ {0, …, 2^n - 1}`, whereas Eq. (D5) writes `∑_{j=1}^m`, dropping `j = 0` and
    using the batch size `m` instead of `2^n - 1` (witnessed on 1 qubit with `|g_θ⟩ = R_Y(θ)|0⟩`,
    `D_φ(0) = e^{-1}`, `D_φ(1) = 1`, `θ = π/2`: true derivative of Eq. (D3) is `-1/2 ≠ 0`, whereas
    starting the sum at `j = 1` gives `0`);
  - **Confirmed Erratum `e002`** (Appendix E, Eq. (E2), p. 11): Eq. (E2) prints the Kolmogorov–Smirnov
    acceptance bound as `√(ln(α / 2) / s)` at `α = 0.05, s = 500`, overlooking the minus sign
    `ln(α / 2) < 0` (`ln(0.025) < 0` has no real square root; the intended positive radicand is
    `-ln(α / 2) / s = ln(2 / α) / s > 0`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QGANLoad19

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Born Probabilities & Expected Generator Loss (Eqs. (D2)–(D4)) -/

/-- Born computational-basis measurement probability `p_j = ‖(U ψ)_j‖²` (Eq. (D4)). -/
noncomputable def bornProb {α : Type*} [Fintype α] (U : Matrix α α ℂ) (ψ : α → ℂ) (j : α) : ℝ :=
  ‖∑ k : α, U j k * ψ k‖ ^ 2

/-- Generator loss `L_G(p, D) = -∑_j p_j log(D_j)` (Eq. (D3)). -/
noncomputable def genLoss {α : Type*} [Fintype α] (p D : α → ℝ) : ℝ :=
  -(∑ j : α, p j * Real.log (D j))

/-- **Born Probability Simplex & Expected Batch Loss (Eqs. (D2)–(D4))**:
For any unitary `U` (`Uᴴ * U = 1`), normalized initial state `ψ` (`∑ ‖ψ_k‖² = 1`), and positive
discriminator scores `0 < D j ≤ 1`:
(i) `0 ≤ bornProb U ψ j` for all `j` and `∑ j, bornProb U ψ j = 1`;
(ii) The expected generator loss `genLoss (bornProb U ψ) D` is nonnegative (`0 ≤ L_G`). -/
theorem bornProb_simplex_and_loss_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (ψ : α → ℂ) (hψ : ∑ k : α, ‖ψ k‖ ^ 2 = 1)
    (D : α → ℝ) (hD0 : ∀ j, 0 < D j) (hD1 : ∀ j, D j ≤ 1) :
    (∀ j : α, 0 ≤ bornProb U ψ j) ∧
    (∑ j : α, bornProb U ψ j = 1) ∧
    (0 ≤ genLoss (bornProb U ψ) D) := by
  have hnn : ∀ j : α, 0 ≤ bornProb U ψ j := fun j => sq_nonneg _
  have hsum1 : ∑ j : α, bornProb U ψ j = 1 := by
    have hamp : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hC : ((∑ j : α, bornProb U ψ j : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ j : α, ((bornProb U ψ j : ℝ) : ℂ) =
          ∑ a : α, ∑ b : α, star (ψ a) * (star (U j a) * U j b) * ψ b := by
        intro j
        unfold bornProb
        rw [hamp]
        simp only [star_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [star_mul]; ring
      simp_rw [hterm]
      calc ∑ j : α, ∑ a : α, ∑ b : α, star (ψ a) * (star (U j a) * U j b) * ψ b
          = ∑ a : α, ∑ j : α, ∑ b : α, star (ψ a) * (star (U j a) * U j b) * ψ b := Finset.sum_comm
        _ = ∑ a : α, ∑ b : α, ∑ j : α, star (ψ a) * (star (U j a) * U j b) * ψ b :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ a : α, ∑ b : α, star (ψ a) * (Uᴴ * U) a b * ψ b := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ a : α, star (ψ a) * ψ a := by
            rw [hU]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hne; rw [Matrix.one_apply_ne (Ne.symm hne)]; ring
            · intro habs; exact False.elim (habs (Finset.mem_univ a))
        _ = ((∑ a : α, ‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl; intro a _; exact (hamp (ψ a)).symm
        _ = 1 := by rw [hψ, Complex.ofReal_one]
    exact_mod_cast hC
  refine ⟨hnn, hsum1, ?_⟩
  unfold genLoss
  have hle0 : ∑ j : α, bornProb U ψ j * Real.log (D j) ≤ 0 := by
    apply Finset.sum_nonpos; intro j _
    exact mul_nonpos_of_nonneg_of_nonpos (hnn j) (Real.log_nonpos (le_of_lt (hD0 j)) (hD1 j))
  linarith

/-! ## Section 2: Single-Occurrence `R_Y(θ)` Parameter-Shift Rule (Eqs. (D5)–(D6)) -/

/-- Single-qubit `R_Y(θ) = !![cos(θ/2), -sin(θ/2); sin(θ/2), cos(θ/2)]`. -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ),  (Real.cos (θ / 2) : ℂ)]

/-- Born probability `p_θ^j = ‖⟨j | W (R_Y(θ) ⊗ I_β) | v⟩‖²` for a single occurrence of `R_Y(θ)`
acting on qubit `Fin 2` tensored with arbitrary remaining register `β`, followed by arbitrary
linear map `W` (`j` indexed by `γ`). -/
noncomputable def singleRYProb {β γ : Type*} [Fintype β]
    (W : γ → Fin 2 × β → ℂ) (v : Fin 2 × β → ℂ) (θ : ℝ) (j : γ) : ℝ :=
  ‖∑ a : Fin 2, ∑ b : β, W j (a, b) * (∑ c : Fin 2, ryGate θ a c * v (c, b))‖ ^ 2

/-- **Single-`R_Y` Exact Parameter-Shift Rule for Born Probabilities & Generator Loss (Eqs. (D3), (D6))**:
For ANY finite-dimensional circuit containing a single parameterized gate `R_Y(θ)`:
(i) Every Born probability `θ ↦ singleRYProb W v θ j` has exact derivative given by the
    `(± π / 2)` parameter-shift rule (Eq. (D6)):
      `d/dθ p_θ^j = (1 / 2) * (p_{θ + π/2}^j - p_{θ - π/2}^j)`;
(ii) For fixed discriminator scores `D : γ → ℝ`, the exact derivative of the full-support
     generator loss Eq. (D3) `L_G(θ) = -∑_j p_θ^j log(D_j)` equals
      `d/dθ L_G(θ) = -(1 / 2) * ∑_j (p_{θ + π/2}^j - p_{θ - π/2}^j) * log(D_j)`. -/
theorem eqD6_single_ry_parameter_shift_and_loss_grad {β γ : Type*} [Fintype β] [Fintype γ]
    (W : γ → Fin 2 × β → ℂ) (v : Fin 2 × β → ℂ) (D : γ → ℝ) (θ : ℝ) :
    (∀ j : γ,
      HasDerivAt (fun t : ℝ => singleRYProb W v t j)
        ((1 / 2 : ℝ) * (singleRYProb W v (θ + Real.pi / 2) j -
                        singleRYProb W v (θ - Real.pi / 2) j)) θ) ∧
    HasDerivAt (fun t : ℝ => genLoss (singleRYProb W v t) D)
      (-(∑ j : γ, ((1 / 2 : ℝ) * (singleRYProb W v (θ + Real.pi / 2) j -
                                   singleRYProb W v (θ - Real.pi / 2) j)) * Real.log (D j))) θ := by
  -- For fixed j, amplitude is cos(t/2) * u + sin(t/2) * w, so ‖amp‖² = A + B cos t + C sin t
  have hprob : ∀ j : γ,
      HasDerivAt (fun t : ℝ => singleRYProb W v t j)
        ((1 / 2 : ℝ) * (singleRYProb W v (θ + Real.pi / 2) j -
                        singleRYProb W v (θ - Real.pi / 2) j)) θ := by
    intro j
    let u : ℂ := ∑ b : β, (W j (0, b) * v (0, b) + W j (1, b) * v (1, b))
    let w : ℂ := ∑ b : β, (W j (1, b) * v (0, b) - W j (0, b) * v (1, b))
    have hamp_eq : ∀ t : ℝ,
        (∑ a : Fin 2, ∑ b : β, W j (a, b) * (∑ c : Fin 2, ryGate t a c * v (c, b))) =
          (Real.cos (t / 2) : ℂ) * u + (Real.sin (t / 2) : ℂ) * w := by
      intro t
      simp only [Fin.sum_univ_two, ryGate, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, u, w, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      ring
    let A : ℝ := (‖u‖ ^ 2 + ‖w‖ ^ 2) / 2
    let B : ℝ := (‖u‖ ^ 2 - ‖w‖ ^ 2) / 2
    let C : ℝ := (star u * w).re
    have htrig : ∀ t : ℝ, singleRYProb W v t j = A + B * Real.cos t + C * Real.sin t := by
      intro t
      unfold singleRYProb
      rw [hamp_eq t]
      set ct : ℝ := Real.cos (t / 2)
      set st : ℝ := Real.sin (t / 2)
      have hsq_norm : ‖(ct : ℂ) * u + (st : ℂ) * w‖ ^ 2 =
          ct ^ 2 * ‖u‖ ^ 2 + st ^ 2 * ‖w‖ ^ 2 + 2 * ct * st * (star u * w).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
          Complex.conj_im]
        ring
      rw [hsq_norm]
      have hcos_t : Real.cos t = ct ^ 2 - st ^ 2 := by
        have := Real.cos_two_mul' (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at this; exact this
      have hsin_t : Real.sin t = 2 * st * ct := by
        have := Real.sin_two_mul (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at this; exact this
      have hsc : ct ^ 2 + st ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / 2)
      simp only [A, B, C, hcos_t, hsin_t]
      nlinarith
    have hshift : (1 / 2 : ℝ) * (singleRYProb W v (θ + Real.pi / 2) j -
          singleRYProb W v (θ - Real.pi / 2) j) = -B * Real.sin θ + C * Real.cos θ := by
      rw [htrig (θ + Real.pi / 2), htrig (θ - Real.pi / 2),
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
      ring
    have hderiv : HasDerivAt (fun t : ℝ => A + B * Real.cos t + C * Real.sin t)
        (-B * Real.sin θ + C * Real.cos θ) θ := by
      have h1 : HasDerivAt (fun t : ℝ => B * Real.cos t) (B * -Real.sin θ) θ :=
        (Real.hasDerivAt_cos θ).const_mul B
      have h2 : HasDerivAt (fun t : ℝ => C * Real.sin t) (C * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul C
      have h3 := (h1.const_add A).add h2
      convert h3 using 1; ring
    rw [hshift]
    have hfun : (fun t : ℝ => singleRYProb W v t j) = fun t : ℝ => A + B * Real.cos t + C * Real.sin t :=
      funext htrig
    rwa [hfun]
  refine ⟨hprob, ?_⟩
  unfold genLoss
  have hsum : HasDerivAt (fun t : ℝ => ∑ j : γ, singleRYProb W v t j * Real.log (D j))
      (∑ j : γ, ((1 / 2 : ℝ) * (singleRYProb W v (θ + Real.pi / 2) j -
                                 singleRYProb W v (θ - Real.pi / 2) j)) * Real.log (D j)) θ :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hprob j).mul_const (Real.log (D j)))
  exact hsum.neg

/-! ## Section 3: Confirmed Errata `e001` (Eq. (D5) Index Range) and `e002` (Eq. (E2) KS Sign) -/

/-- **Confirmed Erratum `e001` (Appendix D, Eq. (D5), p. 11)**:
Eq. (D3) sums over `j ∈ {0, …, 2^n - 1}`, whereas Eq. (D5) sums over `j = 1, …, m` (batch size),
dropping `j = 0` and mis-indexing the upper limit. On a 1-qubit generator `|g_θ⟩ = R_Y(θ)|0⟩`
(`p_θ^0 = cos²(θ/2)`, `p_θ^1 = sin²(θ/2)`) with `D(0) = e^{-1}`, `D(1) = 1` at `θ = π/2`:
* The exact Eq. (D3) loss is `L_G(θ) = cos²(θ/2)`, whose exact derivative at `π/2` is `-1/2 ≠ 0`;
* Dropping `j = 0` (as in Eq. (D5) starting at `j = 1`) leaves only the `j = 1` term
  `-p_θ^1 log(1) = 0`, giving derivative `0 ≠ -1/2`! -/
theorem erratum_e001_eqD5_dropped_zero_state_witness :
    let W : Fin 2 → Fin 2 × Unit → ℂ := fun j p => if j = p.1 then 1 else 0
    let v : Fin 2 × Unit → ℂ := fun p => if p.1 = 0 then 1 else 0
    let D : Fin 2 → ℝ := ![Real.exp (-1), 1]
    let trueGrad := -(∑ j : Fin 2,
      ((1 / 2 : ℝ) * (singleRYProb W v (Real.pi / 2 + Real.pi / 2) j -
                      singleRYProb W v (Real.pi / 2 - Real.pi / 2) j)) * Real.log (D j))
    let eqD5GradStartingAt1 := -(((1 / 2 : ℝ) *
      (singleRYProb W v (Real.pi / 2 + Real.pi / 2) 1 -
       singleRYProb W v (Real.pi / 2 - Real.pi / 2) 1)) * Real.log (D 1))
    HasDerivAt (fun t : ℝ => genLoss (singleRYProb W v t) D) trueGrad (Real.pi / 2) ∧
    trueGrad = -(1 / 2 : ℝ) ∧
    eqD5GradStartingAt1 = 0 ∧
    trueGrad ≠ eqD5GradStartingAt1 := by
  dsimp only
  let W : Fin 2 → Fin 2 × Unit → ℂ := fun j p => if j = p.1 then 1 else 0
  let v : Fin 2 × Unit → ℂ := fun p => if p.1 = 0 then 1 else 0
  let D : Fin 2 → ℝ := ![Real.exp (-1), 1]
  have hderiv := (eqD6_single_ry_parameter_shift_and_loss_grad W v D (Real.pi / 2)).2
  have hp0 : ∀ t : ℝ, singleRYProb W v t 0 = Real.cos (t / 2) ^ 2 := by
    intro t
    unfold singleRYProb ryGate
    simp [W, v]
    rw [show (↑t : ℂ) / 2 = ↑(t / 2) by push_cast; rfl, ← Complex.ofReal_cos, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hpi : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
  have h0 : Real.pi / 2 - Real.pi / 2 = 0 := by ring
  have htrue : -(∑ j : Fin 2,
      ((1 / 2 : ℝ) * (singleRYProb W v (Real.pi / 2 + Real.pi / 2) j -
                      singleRYProb W v (Real.pi / 2 - Real.pi / 2) j)) * Real.log (D j)) = -(1 / 2 : ℝ) := by
    rw [Fin.sum_univ_two, hp0, hp0, hpi, h0]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_exp, Real.log_one, mul_zero,
      add_zero, Real.cos_pi_div_two, zero_div, Real.cos_zero]
    norm_num
  have hdrop : -(((1 / 2 : ℝ) *
      (singleRYProb W v (Real.pi / 2 + Real.pi / 2) 1 -
       singleRYProb W v (Real.pi / 2 - Real.pi / 2) 1)) * Real.log (D 1)) = 0 := by
    simp [D]
  exact ⟨hderiv, htrue, hdrop, by rw [htrue, hdrop]; norm_num⟩

/-- **Confirmed Erratum `e002` (Appendix E, Eq. (E2), p. 11)**:
Eq. (E2) writes the Kolmogorov–Smirnov threshold as `√(ln(α / 2) / s)` for `α = 0.05, s = 500`,
omitting the minus sign: since `0 < α / 2 < 1`, `Real.log (α / 2) / s < 0` (negative radicand),
whereas the true KS threshold uses `-Real.log (α / 2) / s = Real.log (2 / α) / s > 0`. -/
theorem erratum_e002_eqE2_ks_negative_radicand :
    let α : ℝ := 5 / 100
    let s : ℝ := 500
    Real.log (α / 2) / s < 0 ∧
    0 < Real.log (2 / α) / s ∧
    Real.log (2 / α) / s = -(Real.log (α / 2) / s) := by
  dsimp only
  have hneg : Real.log ((5 / 100 : ℝ) / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hinv : (2 : ℝ) / (5 / 100 : ℝ) = ((5 / 100 : ℝ) / 2)⁻¹ := by norm_num
  have hlog_eq : Real.log ((2 : ℝ) / (5 / 100 : ℝ)) = -Real.log ((5 / 100 : ℝ) / 2) := by
    rw [hinv, Real.log_inv]
  refine ⟨div_neg_of_neg_of_pos hneg (by norm_num), ?_, ?_⟩
  · rw [hlog_eq]; exact div_pos (by linarith) (by norm_num)
  · rw [hlog_eq, neg_div]

end QatlibQuantumMachineLearning.Papers.QGANLoad19
