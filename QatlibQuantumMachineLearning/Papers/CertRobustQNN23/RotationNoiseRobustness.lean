module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Certified Robustness of Quantum Classifiers against Adversarial Examples through Quantum Noise:
# Rotation-Noise Score Audit, X-Basis Differential Privacy Counterexample, Positive Score Floor, and K-Class Robustness Certificates

Formalization of the mathematical results and source-audit findings of:
* Jhih-Cing Huang, Yu-Lin Tsai, Chao-Han Huck Yang, Cheng-Fang Su, Chia-Mu Yu, Pin-Yu Chen, and
  Sy-Yen Kuo,
  "Certified Robustness of Quantum Classifiers against Adversarial Examples through Quantum Noise",
  arXiv:2211.00887v2 (2023).

Covers:
* **Appendix A, Eqs. (2)–(6) & Lemma 1 (`appendixA_eq2_surrogate_audit_and_lemma1`)**:
  - Exact single-qubit Pauli-`X` rotation unitary `R_x(θ) = cos(θ/2) I - i sin(θ/2) X`, unitarity
    `R_x(θ)ᴴ R_x(θ) = 1`, and true Born probability `Tr(|0⟩⟨0| R_x(θ) |0⟩⟨0| R_x(θ)ᴴ) = cos²(θ/2) ∈ [0, 1]`;
  - Formal erratum (`e001`): Appendix A Eq. (2) expands the noisy score linearly as
    `g y_k(σ) + g ∑_{ℓ=1}^n ∏_{i=1}^ℓ tan θ_{x_i} y_k(σ_{x_i})` with `g = ∏ cos θ_i`. For `n = 1`,
    `θ = π/4`, `y_k(σ) = y_k(σ_1) = 1`, this evaluates to `√2 > 1`, refuting its interpretation as a
    Born probability; moreover, Eq. (5)–(6) replaces `tan θ_i` with the lower bound `h_1` rather
    than the upper bound `h_2`;
  - Corrected algebraic Lemma 1 under the surrogate Eq. (2) model with `0 < tan θ_i ≤ h_2`: if
    `y_1(σ) + y_2(σ) = 1` and `y_1(σ) > (1 + h_2)^n / 2`, then `ỹ_1(σ) > ỹ_2(σ)`.
* **Lemma 3 X-Basis Counterexample & Positive-Floor Repair (`lemma3_xbasis_counterexample_and_floor_repair`)**:
  - Formal erratum (`e002`): for any finite mixture `ℳ_X(ρ) = ∑_j w_j R_x(θ_j) ρ R_x(θ_j)ᴴ` of
    Pauli-`X` rotations and `X`-basis measurement `{|+⟩⟨+|, |-⟩⟨-|}`, every `R_x(θ)` commutes with
    `X` and leaves `|+⟩⟨+|` and `|-⟩⟨-|` invariant. Taking `σ = |+⟩⟨+|` and
    `ρ_δ = (1 - δ)|+⟩⟨+| + δ|-⟩⟨-|` (`0 < δ ≤ τ_D ≤ 1`), the two states have trace distance `δ ≤ τ_D`
    (eigenvalues `±δ` of `ρ_δ - σ`), yet `ỹ_-(σ) = 0` while `ỹ_-(ρ_δ) = δ > 0`, so NO finite `ε : ℝ`
    satisfies `ỹ_-(ρ_δ) ≤ exp(ε) * ỹ_-(σ)`;
  - Repaired Lemma 3 under an explicit positive score floor `c_0 > 0`: whenever `|ỹ_k(ρ) - ỹ_k(σ)| ≤ τ_D`
    and `ỹ_k(σ) ≥ c_0`, `ỹ_k(ρ) ≥ c_0`, the ratio satisfies exact `ε`-quantum differential privacy
    `exp(-ε) ỹ_k(σ) ≤ ỹ_k(ρ) ≤ exp(ε) ỹ_k(σ)` with `ε = Real.log (1 + τ_D / c_0)`.
* **Theorems 4 & 6 (`theorem4_theorem6_dp_certified_robustness`)**:
  - Exact `K`-multiclass infinite-sampling label invariance (Theorem 4): under simultaneous
    `ε`-DP (`ε ≥ 0`), `ỹ_C(σ) > exp(2ε) ỹ_k(σ)` for all `k ≠ C` implies `ỹ_C(ρ) > ỹ_k(ρ)` for all
    `k ≠ C`;
  - Exact binary certified robustness radius (Theorem 6): for `B = ỹ_0(σ) / ỹ_1(σ)` (`ỹ_1(σ) > 0`)
    and `ε = log(1 + τ_D / c_0)` (`c_0 > 0`, `τ_D ≥ 0`), `B > exp(2ε) ↔ τ_D < (√B - 1) * c_0`,
    which certifies `ỹ_0(ρ) > ỹ_1(ρ)`.
* **Theorem 5, Proposition 2, & `K`-Class Union-Bound Audit (`theorem5_prop2_finite_shot_certificate`)**:
  - Exact deterministic transfer on the simultaneous `K`-class confidence event
    `∀ k, |ŷ_k(σ) - ỹ_k(σ)| ≤ ζ`: empirical margin `ŷ_C(σ) - ζ > exp(2ε) (ŷ_k(σ) + ζ)` for all `k ≠ C`
    certifies `ỹ_C(ρ) > ỹ_k(ρ)` for all `k ≠ C`;
  - Exact `K`-class union-bound probability `1 - 2 K exp(-2 N ζ²)` and sample-complexity inversion
    `N ≥ (1 / (2 ζ²)) log(2 K / (1 - β)) → 1 - 2 K exp(-2 N ζ²) ≥ β` (for `K ≥ 1`, `ζ > 0`, `β < 1`);
  - Formal erratum (`e003`): Theorem 5 (p. 4) omits the class-count factor `K` from its simultaneous
    `K`-class failure probability `2 exp(-2 N ζ²)`; for `K ≥ 2` disjoint class-failure events each of
    probability `p = 2 exp(-2 N ζ²) > 0`, the true failure probability is `K p > p`, strictly
    exceeding the paper's stated bound.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CertRobustQNN23

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Pauli-X Rotation Unitary, True Born Probabilities, & Appendix A Audit (e001) -/

/-- Single-qubit Pauli-`X` matrix and computational-basis projector `|0⟩⟨0|`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def proj0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Single-qubit `X`-basis projectors `|+⟩⟨+|` and `|-⟩⟨-|`. -/
noncomputable def projPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]

noncomputable def projMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]

/-- Pauli-`X` rotation gate `R_x(θ) = cos(θ/2) I - i sin(θ/2) X`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.cos (θ / 2) : ℝ) : ℂ), -Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ);
     -Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ), ((Real.cos (θ / 2) : ℝ) : ℂ)]

/-- Appendix A Eq. (2) surrogate noisy score formula:
`g * (y_0 + ∑_{ℓ=1}^n ∏_{i=1}^ℓ tan(θ_i) y_i)` with `g = ∏_{i=1}^n cos(θ_i)`. -/
noncomputable def eq2Surrogate (n : ℕ) (θ : Fin n → ℝ) (y0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, Real.cos (θ i)) *
    (y0 + ∑ ℓ : Fin n, ∏ i ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ ℓ.1),
      Real.tan (θ i) * y i)

/-- **Appendix A Eq. (2) Audit (`e001`) & Corrected Surrogate Lemma 1**:
(i) `R_x(θ)` is unitary (`R_x(θ)ᴴ * R_x(θ) = 1`) and the true Born probability of measuring `|0⟩`
    after rotating `|0⟩` by `R_x(θ)` equals `cos²(θ/2) ∈ [0, 1]`;
(ii) **Erratum (`e001`)**: For `n = 1`, `θ_0 = π/4`, `y_0 = y_1 = 1`, Appendix A Eq. (2) evaluates
     to `√2 > 1`, which cannot be a valid Born probability;
(iii) **Corrected algebraic Lemma 1 under Eq. (2)**: For any `n : ℕ`, angles `θ : Fin n → ℝ` with
      `Real.cos (θ i) > 0` and `0 ≤ Real.tan (θ i) ≤ h₂`, and binary scores satisfying
      `y1_0 + y2_0 = 1`, `0 ≤ y1 i`, `0 ≤ y2 i ≤ 1`, if `y1_0 > (1 + h₂) ^ n / 2` (using the
      UPPER bound `h₂`, not the paper's lower bound `h₁` in Eq. (6)), then
      `eq2Surrogate n θ y1_0 y1 > eq2Surrogate n θ y2_0 y2`. -/
theorem appendixA_eq2_surrogate_audit_and_lemma1 :
    (∀ θ : ℝ,
      (rotX θ)ᴴ * rotX θ = 1 ∧
      (Matrix.trace (proj0 * (rotX θ * proj0 * (rotX θ)ᴴ))).re = (Real.cos (θ / 2)) ^ 2 ∧
      0 ≤ (Real.cos (θ / 2)) ^ 2 ∧ (Real.cos (θ / 2)) ^ 2 ≤ 1) ∧
    (eq2Surrogate 1 (fun _ => Real.pi / 4) 1 (fun _ => 1) = Real.sqrt 2 ∧
      1 < eq2Surrogate 1 (fun _ => Real.pi / 4) 1 (fun _ => 1)) ∧
    (∀ (n : ℕ) (θ : Fin n → ℝ) (h₂ : ℝ) (y1_0 y2_0 : ℝ) (y1 y2 : Fin n → ℝ),
      (∀ i, 0 < Real.cos (θ i)) →
      (∀ i, 0 ≤ Real.tan (θ i) ∧ Real.tan (θ i) ≤ h₂) →
      y1_0 + y2_0 = 1 →
      (∀ i, 0 ≤ y1 i) →
      (∀ i, 0 ≤ y2 i ∧ y2 i ≤ 1) →
      (1 + h₂) ^ n / 2 < y1_0 →
      eq2Surrogate n θ y2_0 y2 < eq2Surrogate n θ y1_0 y1) := by
  have hrot : ∀ θ : ℝ,
      (rotX θ)ᴴ * rotX θ = 1 ∧
      (Matrix.trace (proj0 * (rotX θ * proj0 * (rotX θ)ᴴ))).re = (Real.cos (θ / 2)) ^ 2 ∧
      0 ≤ (Real.cos (θ / 2)) ^ 2 ∧ (Real.cos (θ / 2)) ^ 2 ≤ 1 := by
    intro θ
    have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have hunit : (rotX θ)ᴴ * rotX θ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          -Complex.ofReal_cos, -Complex.ofReal_sin]
      · linear_combination hcs - (((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq
      · ring
      · ring
      · linear_combination hcs - (((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq
    have hborn : (Matrix.trace (proj0 * (rotX θ * proj0 * (rotX θ)ᴴ))).re =
        (Real.cos (θ / 2)) ^ 2 := by
      simp [proj0, rotX, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
    exact ⟨hunit, hborn, sq_nonneg _, Real.cos_sq_le_one (θ / 2)⟩
  have he001 : eq2Surrogate 1 (fun _ => Real.pi / 4) 1 (fun _ => 1) = Real.sqrt 2 ∧
      1 < eq2Surrogate 1 (fun _ => Real.pi / 4) 1 (fun _ => 1) := by
    have hval : eq2Surrogate 1 (fun _ => Real.pi / 4) 1 (fun _ => 1) = Real.sqrt 2 := by
      unfold eq2Surrogate
      simp [Real.cos_pi_div_four, Real.tan_pi_div_four]
      linarith [show Real.sqrt 2 / 2 * 2 = Real.sqrt 2 by ring]
    refine ⟨hval, ?_⟩
    rw [hval]
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact this
  have hlem1 : ∀ (n : ℕ) (θ : Fin n → ℝ) (h₂ : ℝ) (y1_0 y2_0 : ℝ) (y1 y2 : Fin n → ℝ),
      (∀ i, 0 < Real.cos (θ i)) →
      (∀ i, 0 ≤ Real.tan (θ i) ∧ Real.tan (θ i) ≤ h₂) →
      y1_0 + y2_0 = 1 →
      (∀ i, 0 ≤ y1 i) →
      (∀ i, 0 ≤ y2 i ∧ y2 i ≤ 1) →
      (1 + h₂) ^ n / 2 < y1_0 →
      eq2Surrogate n θ y2_0 y2 < eq2Surrogate n θ y1_0 y1 := by
    intro n θ h₂ y1_0 y2_0 y1 y2 hcos htan hsum hy1 hy2 hmargin
    unfold eq2Surrogate
    have hgpos : 0 < ∏ i : Fin n, Real.cos (θ i) :=
      Finset.prod_pos fun i _ => hcos i
    refine mul_lt_mul_of_pos_left ?_ hgpos
    have hsum1_nonneg : 0 ≤ ∑ ℓ : Fin n,
        ∏ i ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ ℓ.1), Real.tan (θ i) * y1 i := by
      refine Finset.sum_nonneg fun ℓ _ => Finset.prod_nonneg fun i _ => ?_
      exact mul_nonneg (htan i).1 (hy1 i)
    -- Upper bound ∑_{ℓ=0}^{n-1} ∏_{i ≤ ℓ} tan(θ_i) y2_i ≤ ∑_{ℓ=0}^{n-1} h₂^{ℓ+1} ≤ (1 + h₂)^n - 1
    have hsum2_le : ∑ ℓ : Fin n,
        ∏ i ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ ℓ.1), Real.tan (θ i) * y2 i ≤
        (1 + h₂) ^ n - 1 := by
      have hterm_le : ∀ ℓ : Fin n,
          ∏ i ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ ℓ.1), Real.tan (θ i) * y2 i ≤
          h₂ ^ (ℓ.1 + 1) := by
        intro ℓ
        have hcard : (Finset.univ.filter (fun j : Fin n => j.1 ≤ ℓ.1)).card = ℓ.1 + 1 := by
          have hbij : Finset.univ.filter (fun j : Fin n => j.1 ≤ ℓ.1) =
              Finset.image (fun k : Fin (ℓ.1 + 1) => (⟨k.1, Nat.lt_of_lt_of_le k.2 ℓ.2⟩ : Fin n)) Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj
              exact ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, rfl⟩
            · rintro ⟨k, rfl⟩
              exact Nat.lt_succ_iff.mp k.2
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab
            exact Fin.ext (Fin.mk.inj hab)
        have hprod_le : ∀ (s : Finset (Fin n)),
            ∏ i ∈ s, Real.tan (θ i) * y2 i ≤ ∏ _i ∈ s, h₂ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have ha_nn : 0 ≤ Real.tan (θ a) * y2 a := mul_nonneg (htan a).1 (hy2 a).1
            have ha_le : Real.tan (θ a) * y2 a ≤ h₂ := by
              calc Real.tan (θ a) * y2 a ≤ Real.tan (θ a) * 1 :=
                    mul_le_mul_of_nonneg_left (hy2 a).2 (htan a).1
                _ = Real.tan (θ a) := mul_one _
                _ ≤ h₂ := (htan a).2
            have hs_nn : 0 ≤ ∏ i ∈ s, Real.tan (θ i) * y2 i :=
              Finset.prod_nonneg fun i _ => mul_nonneg (htan i).1 (hy2 i).1
            have hh2_nn : 0 ≤ h₂ := le_trans ha_nn ha_le
            exact mul_le_mul ha_le ih hs_nn hh2_nn
        calc ∏ i ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ ℓ.1), Real.tan (θ i) * y2 i
            ≤ ∏ _i ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ ℓ.1), h₂ := hprod_le _
          _ = h₂ ^ (Finset.univ.filter (fun j : Fin n => j.1 ≤ ℓ.1)).card := by
              rw [Finset.prod_const]
          _ = h₂ ^ (ℓ.1 + 1) := by rw [hcard]
      cases n with
      | zero => simp
      | succ m =>
        have hh2_nonneg : 0 ≤ h₂ :=
          le_trans (htan ⟨0, Nat.zero_lt_succ m⟩).1 (htan ⟨0, Nat.zero_lt_succ m⟩).2
        have hgeom : ∑ ℓ : Fin (m + 1), h₂ ^ (ℓ.1 + 1) ≤ (1 + h₂) ^ (m + 1) - 1 := by
          clear θ y1_0 y2_0 y1 y2 hcos htan hsum hy1 hy2 hmargin hgpos hsum1_nonneg hterm_le
          induction m with
          | zero => simp
          | succ k ih =>
            rw [Fin.sum_univ_castSucc]
            have hpow_le : h₂ ^ (k + 1 + 1) ≤ h₂ * (1 + h₂) ^ (k + 1) := by
              have hle : h₂ ^ (k + 1) ≤ (1 + h₂) ^ (k + 1) :=
                pow_le_pow_left₀ hh2_nonneg (by linarith) (k + 1)
              calc h₂ ^ (k + 1 + 1) = h₂ * h₂ ^ (k + 1) := by ring
                _ ≤ h₂ * (1 + h₂) ^ (k + 1) := mul_le_mul_of_nonneg_left hle hh2_nonneg
            have hstep : (1 + h₂) ^ (k + 1) - 1 + h₂ * (1 + h₂) ^ (k + 1) =
                (1 + h₂) ^ (k + 1 + 1) - 1 := by ring
            have hcast : ∀ i : Fin (k + 1), (i.castSucc : Fin (k + 2)).1 = i.1 := fun _ => rfl
            simp_rw [hcast]
            have hlast : (Fin.last (k + 1)).1 = k + 1 := rfl
            rw [hlast]
            linarith
        calc ∑ ℓ : Fin (m + 1),
              ∏ i ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 ≤ ℓ.1), Real.tan (θ i) * y2 i
            ≤ ∑ ℓ : Fin (m + 1), h₂ ^ (ℓ.1 + 1) := Finset.sum_le_sum fun ℓ _ => hterm_le ℓ
          _ ≤ (1 + h₂) ^ (m + 1) - 1 := hgeom
    linarith
  exact ⟨hrot, he001, hlem1⟩

/-! ## Section 2: Lemma 3 X-Basis Counterexample (`e002`) & Positive-Floor Repair -/

/-- Finite mixture of Pauli-`X` rotations `ℳ(ρ) = ∑_{j : Fin m} w_j R_x(θ_j) ρ R_x(θ_j)ᴴ`. -/
noncomputable def rotXMixture {m : ℕ} (w : Fin m → ℝ) (θ : Fin m → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j : Fin m, ((w j : ℝ) : ℂ) • (rotX (θ j) * ρ * (rotX (θ j))ᴴ)

/-- Perturbed state `ρ_δ = (1 - δ)|+⟩⟨+| + δ|-⟩⟨-|` at exact trace distance `δ` from `|+⟩⟨+|`. -/
noncomputable def xPerturbedState (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - δ : ℝ) : ℂ) • projPlus + ((δ : ℝ) : ℂ) • projMinus

/-- **Lemma 3 X-Basis Counterexample (`e002`) & Repaired Positive-Floor Differential Privacy**:
(i) **Rotation invariance of `X` eigenstates**: for EVERY angle `θ : ℝ`,
    `R_x(θ) |+⟩⟨+| R_x(θ)ᴴ = |+⟩⟨+|` and `R_x(θ) |-⟩⟨-| R_x(θ)ᴴ = |-⟩⟨-|`.
(ii) **Refutation of unguarded Lemma 3 (`e002`)**: for EVERY probability mixture `∑ w_j = 1` of
     Pauli-`X` rotations and EVERY `δ > 0`, `ρ_δ - |+⟩⟨+| = δ (|-⟩⟨-| - |+⟩⟨+|)` (trace norm `2δ`,
     hence trace distance `δ`), yet under `X`-basis measurement `{|+⟩⟨+|, |-⟩⟨-|}`,
     `ỹ_-(|+⟩⟨+|) = 0` whereas `ỹ_-(ρ_δ) = δ > 0`, so NO finite `ε : ℝ` satisfies
     `ỹ_-(ρ_δ) ≤ exp(ε) * ỹ_-(|+⟩⟨+|)`.
(iii) **Repaired Lemma 3 under a positive score floor `c_0 > 0`**: for any `τ_D ≥ 0`, `c_0 > 0`,
      and scores `y_σ, y_ρ : ℝ` satisfying `|y_ρ - y_σ| ≤ τ_D`, `c_0 ≤ y_σ`, and `c_0 ≤ y_ρ`,
      setting `ε = Real.log (1 + τ_D / c_0)` yields `ε ≥ 0` and the exact two-sided
      `ε`-differential privacy inequality `exp(-ε) * y_σ ≤ y_ρ ≤ exp(ε) * y_σ`. -/
theorem lemma3_xbasis_counterexample_and_floor_repair :
    (∀ θ : ℝ,
      rotX θ * projPlus * (rotX θ)ᴴ = projPlus ∧
      rotX θ * projMinus * (rotX θ)ᴴ = projMinus) ∧
    (∀ {m : ℕ} (w θ : Fin m → ℝ), ∑ j : Fin m, w j = 1 →
      ∀ δ : ℝ, 0 < δ →
        (xPerturbedState δ - projPlus = ((δ : ℝ) : ℂ) • (projMinus - projPlus)) ∧
        (Matrix.trace (projMinus * rotXMixture w θ projPlus)).re = 0 ∧
        (Matrix.trace (projMinus * rotXMixture w θ (xPerturbedState δ))).re = δ ∧
        ∀ ε : ℝ, ¬ ((Matrix.trace (projMinus * rotXMixture w θ (xPerturbedState δ))).re ≤
          Real.exp ε * (Matrix.trace (projMinus * rotXMixture w θ projPlus)).re)) ∧
    (∀ (τ_D c_0 y_σ y_ρ : ℝ), 0 ≤ τ_D → 0 < c_0 →
      |y_ρ - y_σ| ≤ τ_D → c_0 ≤ y_σ → c_0 ≤ y_ρ →
      let ε := Real.log (1 + τ_D / c_0)
      0 ≤ ε ∧ Real.exp (-ε) * y_σ ≤ y_ρ ∧ y_ρ ≤ Real.exp ε * y_σ) := by
  have hinv : ∀ θ : ℝ,
      rotX θ * projPlus * (rotX θ)ᴴ = projPlus ∧
      rotX θ * projMinus * (rotX θ)ᴴ = projMinus := by
    intro θ
    have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotX, projPlus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
        linear_combination (1 / 2 : ℂ) * hcs -
          ((1 / 2 : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotX, projMinus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
        first
        | linear_combination (1 / 2 : ℂ) * hcs -
            ((1 / 2 : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq
        | linear_combination -(1 / 2 : ℂ) * hcs +
            ((1 / 2 : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq
  have hce : ∀ {m : ℕ} (w θ : Fin m → ℝ), ∑ j : Fin m, w j = 1 →
      ∀ δ : ℝ, 0 < δ →
        (xPerturbedState δ - projPlus = ((δ : ℝ) : ℂ) • (projMinus - projPlus)) ∧
        (Matrix.trace (projMinus * rotXMixture w θ projPlus)).re = 0 ∧
        (Matrix.trace (projMinus * rotXMixture w θ (xPerturbedState δ))).re = δ ∧
        ∀ ε : ℝ, ¬ ((Matrix.trace (projMinus * rotXMixture w θ (xPerturbedState δ))).re ≤
          Real.exp ε * (Matrix.trace (projMinus * rotXMixture w θ projPlus)).re) := by
    intro m w θ hw δ hδ
    have hsumC : ∑ j : Fin m, ((w j : ℝ) : ℂ) = 1 := by exact_mod_cast hw
    have hdiff : xPerturbedState δ - projPlus = ((δ : ℝ) : ℂ) • (projMinus - projPlus) := by
      unfold xPerturbedState
      ext i j; simp; ring
    have hmixP : rotXMixture w θ projPlus = projPlus := by
      unfold rotXMixture
      simp_rw [(hinv _).1]
      rw [← Finset.sum_smul, hsumC, one_smul]
    have hmixM : rotXMixture w θ projMinus = projMinus := by
      unfold rotXMixture
      simp_rw [(hinv _).2]
      rw [← Finset.sum_smul, hsumC, one_smul]
    have hmixPert : rotXMixture w θ (xPerturbedState δ) = xPerturbedState δ := by
      unfold rotXMixture xPerturbedState
      have hterm : ∀ j : Fin m,
          ((w j : ℝ) : ℂ) • (rotX (θ j) * (((1 - δ : ℝ) : ℂ) • projPlus + ((δ : ℝ) : ℂ) • projMinus) * (rotX (θ j))ᴴ) =
          ((w j : ℝ) : ℂ) • (((1 - δ : ℝ) : ℂ) • projPlus + ((δ : ℝ) : ℂ) • projMinus) := by
        intro j
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, (hinv (θ j)).1, (hinv (θ j)).2]
      simp_rw [hterm, ← Finset.sum_smul, hsumC, one_smul]
    have htrMP : Matrix.trace (projMinus * projPlus) = 0 := by
      simp [projMinus, projPlus, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    have htrMM : Matrix.trace (projMinus * projMinus) = 1 := by
      simp [projMinus, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hy0 : (Matrix.trace (projMinus * rotXMixture w θ projPlus)).re = 0 := by
      rw [hmixP, htrMP]; simp
    have hyδ : (Matrix.trace (projMinus * rotXMixture w θ (xPerturbedState δ))).re = δ := by
      rw [hmixPert]
      unfold xPerturbedState
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, htrMP, htrMM]
      simp
    refine ⟨hdiff, hy0, hyδ, ?_⟩
    intro ε hle
    rw [hy0, hyδ, mul_zero] at hle
    linarith
  have hrep : ∀ (τ_D c_0 y_σ y_ρ : ℝ), 0 ≤ τ_D → 0 < c_0 →
      |y_ρ - y_σ| ≤ τ_D → c_0 ≤ y_σ → c_0 ≤ y_ρ →
      let ε := Real.log (1 + τ_D / c_0)
      0 ≤ ε ∧ Real.exp (-ε) * y_σ ≤ y_ρ ∧ y_ρ ≤ Real.exp ε * y_σ := by
    intro τ_D c_0 y_σ y_ρ hτ hc habs hσ hρ
    dsimp only
    have h1pos : 1 ≤ 1 + τ_D / c_0 := by
      have : 0 ≤ τ_D / c_0 := div_nonneg hτ (le_of_lt hc)
      linarith
    have h1gt0 : 0 < 1 + τ_D / c_0 := by linarith
    have hε0 : 0 ≤ Real.log (1 + τ_D / c_0) := Real.log_nonneg h1pos
    have hexp : Real.exp (Real.log (1 + τ_D / c_0)) = 1 + τ_D / c_0 := Real.exp_log h1gt0
    have hbounds := abs_le.mp habs
    have hupper : y_ρ ≤ Real.exp (Real.log (1 + τ_D / c_0)) * y_σ := by
      rw [hexp]
      have hratio : τ_D / c_0 * y_σ ≥ τ_D := by
        have : τ_D / c_0 * c_0 = τ_D := div_mul_cancel₀ τ_D (ne_of_gt hc)
        nlinarith [div_nonneg hτ (le_of_lt hc)]
      linarith
    have hlower : Real.exp (-Real.log (1 + τ_D / c_0)) * y_σ ≤ y_ρ := by
      rw [Real.exp_neg, hexp]
      have hsym : y_σ ≤ (1 + τ_D / c_0) * y_ρ := by
        have hratio : τ_D / c_0 * y_ρ ≥ τ_D := by
          have : τ_D / c_0 * c_0 = τ_D := div_mul_cancel₀ τ_D (ne_of_gt hc)
          nlinarith [div_nonneg hτ (le_of_lt hc)]
        linarith
      calc (1 + τ_D / c_0)⁻¹ * y_σ ≤ (1 + τ_D / c_0)⁻¹ * ((1 + τ_D / c_0) * y_ρ) :=
            mul_le_mul_of_nonneg_left hsym (inv_nonneg.mpr (le_of_lt h1gt0))
        _ = y_ρ := by field_simp [ne_of_gt h1gt0]
    exact ⟨hε0, hlower, hupper⟩
  exact ⟨hinv, hce, hrep⟩

/-! ## Section 3: Theorems 4 & 6 — Certified Label Robustness & Binary Radius -/

/-- **Theorems 4 & 6 (Infinite-Sampling Multiclass Certificate & Binary Certified Radius)**:
(i) **Theorem 4**: For any `K : ℕ`, target class `C : Fin K`, `ε ≥ 0`, and score vectors
    `y_σ, y_ρ : Fin K → ℝ` obeying simultaneous `ε`-DP
    `∀ k, exp(-ε) * y_σ k ≤ y_ρ k ∧ y_ρ k ≤ exp(ε) * y_σ k`, if
    `∀ k ≠ C, exp(2 * ε) * y_σ k < y_σ C`, then `∀ k ≠ C, y_ρ k < y_ρ C`
    (so `C` remains the unique strict argmax for `ρ`);
(ii) **Theorem 6 (Binary certified radius)**: For `c_0 > 0`, `τ_D ≥ 0`, `y_σ0 > 0`, `y_σ1 > 0`,
     `B = y_σ0 / y_σ1`, and `ε = log(1 + τ_D / c_0)`:
     `B > exp(2 * ε) ↔ τ_D < (Real.sqrt B - 1) * c_0`, and whenever `τ_D < (Real.sqrt B - 1) * c_0`
     and `y_ρ` obeys `ε`-DP relative to `y_σ`, we obtain `y_ρ 1 < y_ρ 0`. -/
theorem theorem4_theorem6_dp_certified_robustness :
    (∀ (K : ℕ) (C : Fin K) (ε : ℝ) (y_σ y_ρ : Fin K → ℝ),
      (∀ k, Real.exp (-ε) * y_σ k ≤ y_ρ k ∧ y_ρ k ≤ Real.exp ε * y_σ k) →
      (∀ k, k ≠ C → Real.exp (2 * ε) * y_σ k < y_σ C) →
      ∀ k, k ≠ C → y_ρ k < y_ρ C) ∧
    (∀ (c_0 τ_D y_σ0 y_σ1 y_ρ0 y_ρ1 : ℝ),
      0 < c_0 → 0 ≤ τ_D → 0 < y_σ0 → 0 < y_σ1 →
      let B := y_σ0 / y_σ1
      let ε := Real.log (1 + τ_D / c_0)
      (Real.exp (2 * ε) < B ↔ τ_D < (Real.sqrt B - 1) * c_0) ∧
      ((Real.exp (-ε) * y_σ0 ≤ y_ρ0 ∧ y_ρ1 ≤ Real.exp ε * y_σ1) →
        τ_D < (Real.sqrt B - 1) * c_0 → y_ρ1 < y_ρ0)) := by
  have hthm4 : ∀ (K : ℕ) (C : Fin K) (ε : ℝ) (y_σ y_ρ : Fin K → ℝ),
      (∀ k, Real.exp (-ε) * y_σ k ≤ y_ρ k ∧ y_ρ k ≤ Real.exp ε * y_σ k) →
      (∀ k, k ≠ C → Real.exp (2 * ε) * y_σ k < y_σ C) →
      ∀ k, k ≠ C → y_ρ k < y_ρ C := by
    intro K C ε y_σ y_ρ hdp hgap k hk
    have hpos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    have hmul : Real.exp (-ε) * (Real.exp (2 * ε) * y_σ k) < Real.exp (-ε) * y_σ C :=
      mul_lt_mul_of_pos_left (hgap k hk) hpos
    have hexp_simp : Real.exp (-ε) * Real.exp (2 * ε) = Real.exp ε := by
      rw [← Real.exp_add]; congr 1; ring
    have hmid : Real.exp ε * y_σ k < Real.exp (-ε) * y_σ C := by
      calc Real.exp ε * y_σ k = Real.exp (-ε) * (Real.exp (2 * ε) * y_σ k) := by
            rw [← mul_assoc, hexp_simp]
        _ < Real.exp (-ε) * y_σ C := hmul
    exact lt_of_le_of_lt (hdp k).2 (lt_of_lt_of_le hmid (hdp C).1)
  have hthm6 : ∀ (c_0 τ_D y_σ0 y_σ1 y_ρ0 y_ρ1 : ℝ),
      0 < c_0 → 0 ≤ τ_D → 0 < y_σ0 → 0 < y_σ1 →
      let B := y_σ0 / y_σ1
      let ε := Real.log (1 + τ_D / c_0)
      (Real.exp (2 * ε) < B ↔ τ_D < (Real.sqrt B - 1) * c_0) ∧
      ((Real.exp (-ε) * y_σ0 ≤ y_ρ0 ∧ y_ρ1 ≤ Real.exp ε * y_σ1) →
        τ_D < (Real.sqrt B - 1) * c_0 → y_ρ1 < y_ρ0) := by
    intro c_0 τ_D y_σ0 y_σ1 y_ρ0 y_ρ1 hc hτ h0 h1
    dsimp only
    have hBpos : 0 < y_σ0 / y_σ1 := div_pos h0 h1
    have h1pos : 0 < 1 + τ_D / c_0 := by
      have : 0 ≤ τ_D / c_0 := div_nonneg hτ (le_of_lt hc)
      linarith
    have hexp2 : Real.exp (2 * Real.log (1 + τ_D / c_0)) = (1 + τ_D / c_0) ^ 2 := by
      rw [show (2 : ℝ) * Real.log (1 + τ_D / c_0) =
          Real.log (1 + τ_D / c_0) + Real.log (1 + τ_D / c_0) by ring,
          Real.exp_add, Real.exp_log h1pos, sq]
    have hiff : Real.exp (2 * Real.log (1 + τ_D / c_0)) < y_σ0 / y_σ1 ↔
        τ_D < (Real.sqrt (y_σ0 / y_σ1) - 1) * c_0 := by
      rw [hexp2]
      have hsqB : (Real.sqrt (y_σ0 / y_σ1)) ^ 2 = y_σ0 / y_σ1 :=
        Real.sq_sqrt (le_of_lt hBpos)
      have hsq_iff : (1 + τ_D / c_0) ^ 2 < y_σ0 / y_σ1 ↔ 1 + τ_D / c_0 < Real.sqrt (y_σ0 / y_σ1) := by
        constructor
        · intro hlt
          rw [← Real.sqrt_sq (le_of_lt h1pos)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
        · intro hlt
          rw [← hsqB]
          exact pow_lt_pow_left₀ hlt (le_of_lt h1pos) (by norm_num)
      rw [hsq_iff]
      constructor
      · intro hlt
        have hlt' : τ_D / c_0 < Real.sqrt (y_σ0 / y_σ1) - 1 := by linarith
        exact (div_lt_iff₀ hc).mp hlt'
      · intro hlt
        have hlt' : τ_D / c_0 < Real.sqrt (y_σ0 / y_σ1) - 1 := (div_lt_iff₀ hc).mpr hlt
        linarith
    refine ⟨hiff, ?_⟩
    intro hdp hrad
    have hltB : Real.exp (2 * Real.log (1 + τ_D / c_0)) < y_σ0 / y_σ1 := hiff.mpr hrad
    have hgap : Real.exp (2 * Real.log (1 + τ_D / c_0)) * y_σ1 < y_σ0 :=
      (lt_div_iff₀ h1).mp hltB
    have hpos : 0 < Real.exp (-Real.log (1 + τ_D / c_0)) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_left hgap hpos
    have hexp_simp : Real.exp (-Real.log (1 + τ_D / c_0)) *
        Real.exp (2 * Real.log (1 + τ_D / c_0)) = Real.exp (Real.log (1 + τ_D / c_0)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmid : Real.exp (Real.log (1 + τ_D / c_0)) * y_σ1 <
        Real.exp (-Real.log (1 + τ_D / c_0)) * y_σ0 := by
      calc Real.exp (Real.log (1 + τ_D / c_0)) * y_σ1
          = Real.exp (-Real.log (1 + τ_D / c_0)) *
              (Real.exp (2 * Real.log (1 + τ_D / c_0)) * y_σ1) := by
              rw [← mul_assoc, hexp_simp]
        _ < Real.exp (-Real.log (1 + τ_D / c_0)) * y_σ0 := hmul
    exact lt_of_le_of_lt hdp.2 (lt_of_lt_of_le hmid hdp.1)
  exact ⟨hthm4, hthm6⟩

/-! ## Section 4: Theorem 5 & Proposition 2 — Finite-Shot Event & K-Class Union-Bound Audit (`e003`) -/

/-- **Theorem 5, Proposition 2, & `K`-Class Union-Bound Audit (`e003`)**:
(i) **Exact deterministic transfer on the simultaneous `K`-class confidence event**:
    if `∀ k, |ŷ_σ k - y_σ k| ≤ ζ` and `y_ρ` obeys `ε`-DP relative to `y_σ`, then the empirical
    margin `∀ k ≠ C, exp(2 * ε) * (ŷ_σ k + ζ) < ŷ_σ C - ζ` certifies `∀ k ≠ C, y_ρ k < y_ρ C`;
(ii) **Explicit `K`-class Hoeffding union-bound & sample complexity**:
     for `K ≥ 1`, `ζ > 0`, `0 ≤ β < 1`, if each class `k : Fin K` has bad-event probability
     `p_bad k ≤ 2 * exp(-2 * N * ζ²)` and `N ≥ (1 / (2 * ζ²)) * Real.log (2 * K / (1 - β))`,
     then `1 - ∑ k : Fin K, p_bad k ≥ 1 - 2 * K * exp(-2 * N * ζ²) ≥ β`;
(iii) **Erratum (`e003`, Theorem 5, p. 4)**: for `K ≥ 2` and any `N : ℝ`, `ζ : ℝ`, letting
      `p = 2 * exp(-2 * N * ζ²) > 0`, the simultaneous `K`-class union bound gives failure
      probability `K * p`, which strictly exceeds the paper's stated `p = 2 * exp(-2 * N * ζ²)`
      (so `1 - K * p < 1 - p`), confirming that Theorem 5 omits the class-count factor `K`. -/
theorem theorem5_prop2_finite_shot_certificate :
    (∀ (K : ℕ) (C : Fin K) (ε ζ : ℝ) (ŷ_σ y_σ y_ρ : Fin K → ℝ),
      (∀ k, |ŷ_σ k - y_σ k| ≤ ζ) →
      (∀ k, Real.exp (-ε) * y_σ k ≤ y_ρ k ∧ y_ρ k ≤ Real.exp ε * y_σ k) →
      (∀ k, k ≠ C → Real.exp (2 * ε) * (ŷ_σ k + ζ) < ŷ_σ C - ζ) →
      ∀ k, k ≠ C → y_ρ k < y_ρ C) ∧
    (∀ (K : ℕ) (N ζ β : ℝ) (p_bad : Fin K → ℝ),
      0 < K → 0 < ζ → β < 1 →
      (∀ k, p_bad k ≤ 2 * Real.exp (-2 * N * ζ ^ 2)) →
      (1 / (2 * ζ ^ 2)) * Real.log (2 * (K : ℝ) / (1 - β)) ≤ N →
      β ≤ 1 - 2 * (K : ℝ) * Real.exp (-2 * N * ζ ^ 2) ∧
      1 - 2 * (K : ℝ) * Real.exp (-2 * N * ζ ^ 2) ≤ 1 - ∑ k : Fin K, p_bad k) ∧
    (∀ (K : ℕ) (N ζ : ℝ), 2 ≤ K →
      1 - 2 * (K : ℝ) * Real.exp (-2 * N * ζ ^ 2) < 1 - 2 * Real.exp (-2 * N * ζ ^ 2)) := by
  have hdet : ∀ (K : ℕ) (C : Fin K) (ε ζ : ℝ) (ŷ_σ y_σ y_ρ : Fin K → ℝ),
      (∀ k, |ŷ_σ k - y_σ k| ≤ ζ) →
      (∀ k, Real.exp (-ε) * y_σ k ≤ y_ρ k ∧ y_ρ k ≤ Real.exp ε * y_σ k) →
      (∀ k, k ≠ C → Real.exp (2 * ε) * (ŷ_σ k + ζ) < ŷ_σ C - ζ) →
      ∀ k, k ≠ C → y_ρ k < y_ρ C := by
    intro K C ε ζ ŷ_σ y_σ y_ρ hconf hdp hgap
    refine theorem4_theorem6_dp_certified_robustness.1 K C ε y_σ y_ρ hdp ?_
    intro k hk
    have hC := (abs_le.mp (hconf C)).2
    have hk_le := (abs_le.mp (hconf k)).1
    have hexp_pos : 0 < Real.exp (2 * ε) := Real.exp_pos _
    have h1 : Real.exp (2 * ε) * y_σ k ≤ Real.exp (2 * ε) * (ŷ_σ k + ζ) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hexp_pos)
    have h2 : ŷ_σ C - ζ ≤ y_σ C := by linarith
    linarith [hgap k hk]
  have hunion : ∀ (K : ℕ) (N ζ β : ℝ) (p_bad : Fin K → ℝ),
      0 < K → 0 < ζ → β < 1 →
      (∀ k, p_bad k ≤ 2 * Real.exp (-2 * N * ζ ^ 2)) →
      (1 / (2 * ζ ^ 2)) * Real.log (2 * (K : ℝ) / (1 - β)) ≤ N →
      β ≤ 1 - 2 * (K : ℝ) * Real.exp (-2 * N * ζ ^ 2) ∧
      1 - 2 * (K : ℝ) * Real.exp (-2 * N * ζ ^ 2) ≤ 1 - ∑ k : Fin K, p_bad k := by
    intro K N ζ β p_bad hK hζ hβ hp hN
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have h1mβ : 0 < 1 - β := by linarith
    have h2ζ2 : 0 < 2 * ζ ^ 2 := by positivity
    have harg_pos : 0 < 2 * (K : ℝ) / (1 - β) := by positivity
    have hmul : Real.log (2 * (K : ℝ) / (1 - β)) ≤ 2 * N * ζ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hN (le_of_lt h2ζ2)
      have h2 : 2 * ζ ^ 2 * ((1 / (2 * ζ ^ 2)) * Real.log (2 * (K : ℝ) / (1 - β))) =
          Real.log (2 * (K : ℝ) / (1 - β)) := by field_simp [ne_of_gt h2ζ2]
      linarith
    have hneg : -2 * N * ζ ^ 2 ≤ -Real.log (2 * (K : ℝ) / (1 - β)) := by linarith
    have hexp_le : Real.exp (-2 * N * ζ ^ 2) ≤ (1 - β) / (2 * (K : ℝ)) := by
      calc Real.exp (-2 * N * ζ ^ 2)
          ≤ Real.exp (-Real.log (2 * (K : ℝ) / (1 - β))) := Real.exp_le_exp.mpr hneg
        _ = (2 * (K : ℝ) / (1 - β))⁻¹ := by rw [Real.exp_neg, Real.exp_log harg_pos]
        _ = (1 - β) / (2 * (K : ℝ)) := by field_simp [ne_of_gt hKpos, ne_of_gt h1mβ]
    have h2K_le : 2 * (K : ℝ) * Real.exp (-2 * N * ζ ^ 2) ≤ 1 - β := by
      have := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
      have hsimp : 2 * (K : ℝ) * ((1 - β) / (2 * (K : ℝ))) = 1 - β := by
        field_simp [ne_of_gt hKpos]
      linarith
    have hsum_le : ∑ k : Fin K, p_bad k ≤ 2 * (K : ℝ) * Real.exp (-2 * N * ζ ^ 2) := by
      calc ∑ k : Fin K, p_bad k
          ≤ ∑ _k : Fin K, (2 * Real.exp (-2 * N * ζ ^ 2)) := Finset.sum_le_sum fun k _ => hp k
        _ = (K : ℝ) * (2 * Real.exp (-2 * N * ζ ^ 2)) := by simp
        _ = 2 * (K : ℝ) * Real.exp (-2 * N * ζ ^ 2) := by ring
    exact ⟨by linarith, by linarith⟩
  have he003 : ∀ (K : ℕ) (N ζ : ℝ), 2 ≤ K →
      1 - 2 * (K : ℝ) * Real.exp (-2 * N * ζ ^ 2) < 1 - 2 * Real.exp (-2 * N * ζ ^ 2) := by
    intro K N ζ hK
    have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hexp_pos : 0 < Real.exp (-2 * N * ζ ^ 2) := Real.exp_pos _
    nlinarith
  exact ⟨hdet, hunion, he003⟩

end QatlibQuantumMachineLearning.Papers.CertRobustQNN23
