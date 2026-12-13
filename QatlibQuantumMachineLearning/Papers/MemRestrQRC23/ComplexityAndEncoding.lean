module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Linear-Complexity Artificial Memory Restriction in Quantum Reservoir Computing

Formalization of the mathematical, algorithmic, and circuit results of:
* Saud Čindrak, Brecht Donvil, Kathy Lüdge, and Lina Jaurigue,
  "Solving the time-complexity problem and tuning the performance of quantum reservoir computing
  by artificial memory restriction", arXiv:2306.12876v1 (2023).

Covers:
* **Equations (1)–(2) (p. 2)**: Exact unitary operation count of the Quadratic Complexity Quantum
  Algorithm `T₁(M) = ∑_{i=1}^M i = M(M + 1)/2` (`2 T₁(M) = M(M + 1)`), the Linear Complexity
  Quantum Algorithm `T₂(M) = n M` (and non-padded effective count `∑_{i=1}^M min(i, n) ≤ n M`),
  exact strict-savings threshold `2 n ≤ M → T₂(M) < T₁(M)`, exact speedup ratio `(M + 1) / (2 n)`,
  and **confirmed erratum `e001`** on the off-by-one `n + 1` remark on p. 2.
* **Equations (3)–(4) (p. 2)**: Exact normalization and Pauli `Z`/`X` expectation values
  (`⟨Z⟩ = -u`, `⟨X⟩ = √(1 - u²)`) of the input encoding state
  `|Ψ_E(u)⟩ = √((1-u)/2)|0⟩ + √((1+u)/2)|1⟩` for `u ∈ [-1, 1]`, plus exponential truncation error
  bound `d(ρ_LCQA, ρ_QCQA) ≤ γ^n D` under `γ`-contractive fading-memory channels.
* **Equations (5)–(11) (pp. 3–4)**: Exact Hermitian, involutory, and mutual commutation identities
  `[X⊗X, Y⊗Y] = [Y⊗Y, Z⊗Z] = [Z⊗Z, X⊗X] = 0` for the two-qubit entangling generator
  `a X_k X_l + b Y_k Y_l + c Z_k Z_l` of `U_{k,l}(a, b, c)` (Eq. (8)), plus time-multiplexed
  readout counts `N_S * N_V` (Ising, `4 * 30 = 120`) and `2 * N_S * N_W` (circuit, `2 * 4 * 10 = 80`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.MemRestrQRC23

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: QCQA vs LCQA Operation Counts, Speedup Ratio, and Erratum `e001` (Eqs. (1)–(2)) -/

/-- Quadratic Complexity Quantum Algorithm (QCQA) total unitary count `T₁(M) = ∑_{i=1}^M i` (Eq. (1)). -/
def qcqaOps (M : ℕ) : ℕ :=
  ∑ i ∈ Finset.range M, (i + 1)

/-- Linear Complexity Quantum Algorithm (LCQA) padded unitary count `T₂(M) = n * M` (Eq. (2)). -/
def lcqaOps (n M : ℕ) : ℕ :=
  n * M

/-- Non-padded effective LCQA unitary count `∑_{i=1}^M min(i, n)` when step `i` uses only the
available `min(i, n)` most recent inputs. -/
def lcqaEffectiveOps (n M : ℕ) : ℕ :=
  ∑ i ∈ Finset.range M, min (i + 1) n

/-- **Eq. (1) Exact Closed Form**: `2 * T₁(M) = M * (M + 1)` and `T₁(M) = M * (M + 1) / 2`. -/
theorem eq1_qcqa_closed_form (M : ℕ) :
    2 * qcqaOps M = M * (M + 1) ∧ qcqaOps M = M * (M + 1) / 2 := by
  have h2 : 2 * qcqaOps M = M * (M + 1) := by
    induction M with
    | zero => simp [qcqaOps]
    | succ k ih =>
      unfold qcqaOps at ih ⊢
      rw [Finset.sum_range_succ]
      nlinarith
  exact ⟨h2, by omega⟩

/-- **Eq. (2) Effective vs Padded LCQA Bound & Exact Closed Form for `n ≤ M`**:
`lcqaEffectiveOps n M ≤ n * M`, and for `n ≤ M`, `2 * lcqaEffectiveOps n M + n * (n - 1) = 2 * n * M`. -/
theorem eq2_lcqa_effective_and_padded_bounds (n M : ℕ) :
    lcqaEffectiveOps n M ≤ lcqaOps n M ∧
    (n ≤ M → 2 * lcqaEffectiveOps n M + n * (n - 1) = 2 * n * M) := by
  constructor
  · unfold lcqaEffectiveOps lcqaOps
    calc ∑ i ∈ Finset.range M, min (i + 1) n
        ≤ ∑ _i ∈ Finset.range M, n := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = M * n := by simp [Finset.sum_const]
      _ = n * M := Nat.mul_comm _ _
  · intro hnM
    induction M with
    | zero =>
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnM
      subst hn0; simp [lcqaEffectiveOps]
    | succ k ih =>
      by_cases hnk : n ≤ k
      · unfold lcqaEffectiveOps at ih ⊢
        rw [Finset.sum_range_succ]
        have hmin : min (k + 1) n = n := min_eq_right (by omega)
        rw [hmin]
        have hprev := ih hnk
        nlinarith
      · have hne : n = k + 1 := by omega
        subst hne
        have heq : lcqaEffectiveOps (k + 1) (k + 1) = qcqaOps (k + 1) := by
          unfold lcqaEffectiveOps qcqaOps
          apply Finset.sum_congr rfl
          intro i hi
          have hilt : i < k + 1 := Finset.mem_range.mp hi
          exact min_eq_left (by omega)
        rw [heq, (eq1_qcqa_closed_form (k + 1)).1]
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub]
        ring

/-- **Strict Complexity Reduction & Exact Speedup Ratio (Eqs. (1)–(2))**:
Whenever `1 ≤ n` and `2 * n ≤ M`, LCQA strictly reduces unitary operations `T₂(M) < T₁(M)`,
and for real-valued `M, n > 0`, the exact speedup ratio is `T₁(M) / T₂(M) = (M + 1) / (2 * n)`. -/
theorem lcqa_strict_savings_and_speedup (n M : ℕ) (hn : 1 ≤ n) :
    (2 * n ≤ M → lcqaOps n M < qcqaOps M) ∧
    (1 ≤ M → ((qcqaOps M : ℝ) / (lcqaOps n M : ℝ)) = ((M : ℝ) + 1) / (2 * (n : ℝ))) := by
  constructor
  · intro h2n
    have h1 := (eq1_qcqa_closed_form M).1
    unfold lcqaOps
    have hstrict : 2 * (n * M) < M * (M + 1) := by nlinarith
    omega
  · intro hM
    have h1 : (2 : ℝ) * (qcqaOps M : ℝ) = (M : ℝ) * ((M : ℝ) + 1) := by
      exact_mod_cast (eq1_qcqa_closed_form M).1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
    unfold lcqaOps
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    nlinarith

/-- **Confirmed Erratum `e001` (Section "Quantum Measurement for Time Series Predictions", p. 2)**:
With `m = n - 1` previous inputs plus the current input `u_i`, each step executes `n` unitaries
giving Eq. (2) `T₂(M) = n · M`; the sentence immediately following Eq. (2) ("at any given input
`u_i` only `n + 1` unitary operation are required") is off by `+1` and yields `(n + 1) * M > n * M`
for every `M ≥ 1`. -/
theorem erratum_e001_lcqa_per_step_off_by_one (n M : ℕ) (hM : 1 ≤ M) :
    lcqaOps n M < (n + 1) * M ∧ (n + 1) * M - lcqaOps n M = M := by
  unfold lcqaOps
  constructor
  · nlinarith
  · have : (n + 1) * M = n * M + M := by ring
    omega

/-! ## Section 2: Input Encoding State Eq. (4) & Contractive Truncation Error Bound -/

/-- Single-qubit input encoding state `|Ψ_E(u)⟩ = √((1 - u)/2)|0⟩ + √((1 + u)/2)|1⟩` (Eq. (4)). -/
noncomputable def encodeKet (u : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt ((1 - u) / 2) : ℂ), (Real.sqrt ((1 + u) / 2) : ℂ)]

/-- Explicit 2×2 Pauli Z and X matrices. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- **Eq. (4) Normalization and Exact Pauli Expectations**:
For every `u ∈ [-1, 1]`, the input encoding state `|Ψ_E(u)⟩` is normalized (`‖|Ψ_E(u)⟩‖² = 1`),
has exact Pauli-`Z` expectation `⟨Ψ_E(u)| Z |Ψ_E(u)⟩ = -u`, and exact Pauli-`X` expectation
`⟨Ψ_E(u)| X |Ψ_E(u)⟩ = √(1 - u²)`. -/
theorem eq4_encodeKet_norm_and_expectations {u : ℝ} (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    (∑ i : Fin 2, ‖encodeKet u i‖ ^ 2 = 1) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, star (encodeKet u i) * pauliZ i j * encodeKet u j = (-u : ℂ)) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, star (encodeKet u i) * pauliX i j * encodeKet u j =
      (Real.sqrt (1 - u ^ 2) : ℂ)) := by
  have h1mu : 0 ≤ (1 - u) / 2 := by linarith
  have h1pu : 0 ≤ (1 + u) / 2 := by linarith
  have hsq1 : (Real.sqrt ((1 - u) / 2)) ^ 2 = (1 - u) / 2 := Real.sq_sqrt h1mu
  have hsq2 : (Real.sqrt ((1 + u) / 2)) ^ 2 = (1 + u) / 2 := Real.sq_sqrt h1pu
  have hsq1C : (Real.sqrt ((1 - u) / 2) : ℂ) * (Real.sqrt ((1 - u) / 2) : ℂ) = (((1 - u) / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1mu
  have hsq2C : (Real.sqrt ((1 + u) / 2) : ℂ) * (Real.sqrt ((1 + u) / 2) : ℂ) = (((1 + u) / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1pu
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, encodeKet, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsq1, hsq2]
    ring
  · simp only [Fin.sum_univ_two, encodeKet, pauliZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    calc (Real.sqrt ((1 - u) / 2) : ℂ) * 1 * (Real.sqrt ((1 - u) / 2) : ℂ) +
          (Real.sqrt ((1 - u) / 2) : ℂ) * 0 * (Real.sqrt ((1 + u) / 2) : ℂ) +
          ((Real.sqrt ((1 + u) / 2) : ℂ) * 0 * (Real.sqrt ((1 - u) / 2) : ℂ) +
          (Real.sqrt ((1 + u) / 2) : ℂ) * (-1) * (Real.sqrt ((1 + u) / 2) : ℂ))
        = (Real.sqrt ((1 - u) / 2) : ℂ) * (Real.sqrt ((1 - u) / 2) : ℂ) -
          (Real.sqrt ((1 + u) / 2) : ℂ) * (Real.sqrt ((1 + u) / 2) : ℂ) := by ring
      _ = (((1 - u) / 2 : ℝ) : ℂ) - (((1 + u) / 2 : ℝ) : ℂ) := by rw [hsq1C, hsq2C]
      _ = (-u : ℂ) := by push_cast; ring
  · simp only [Fin.sum_univ_two, encodeKet, pauliX, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    have hprod : 2 * (Real.sqrt ((1 - u) / 2) * Real.sqrt ((1 + u) / 2)) = Real.sqrt (1 - u ^ 2) := by
      rw [← Real.sqrt_mul h1mu]
      have halg : (1 - u) / 2 * ((1 + u) / 2) = (1 - u ^ 2) / 4 := by ring
      rw [halg, Real.sqrt_div (by nlinarith : 0 ≤ 1 - u ^ 2),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    have hprodC : (2 : ℂ) * ((Real.sqrt ((1 - u) / 2) : ℂ) * (Real.sqrt ((1 + u) / 2) : ℂ)) =
        (Real.sqrt (1 - u ^ 2) : ℂ) := by exact_mod_cast hprod
    calc (Real.sqrt ((1 - u) / 2) : ℂ) * 0 * (Real.sqrt ((1 - u) / 2) : ℂ) +
          (Real.sqrt ((1 - u) / 2) : ℂ) * 1 * (Real.sqrt ((1 + u) / 2) : ℂ) +
          ((Real.sqrt ((1 + u) / 2) : ℂ) * 1 * (Real.sqrt ((1 - u) / 2) : ℂ) +
          (Real.sqrt ((1 + u) / 2) : ℂ) * 0 * (Real.sqrt ((1 + u) / 2) : ℂ))
        = (2 : ℂ) * ((Real.sqrt ((1 - u) / 2) : ℂ) * (Real.sqrt ((1 + u) / 2) : ℂ)) := by ring
      _ = (Real.sqrt (1 - u ^ 2) : ℂ) := hprodC

/-- Iterated input-driven reservoir state evolution over a finite list of inputs. -/
def runSteps {S U : Type*} (step : U → S → S) : List U → S → S
  | [], s => s
  | u :: us, s => runSteps step us (step u s)

/-- **Fading-Memory Truncation Error Bound (Section "Quantum Measurement for Time Series Predictions", p. 2)**:
Suppose every input step `step u : S → S` is `γ`-contractive (`0 ≤ γ`) under a distance `dist : S → S → ℝ`
and all reachable states lie within diameter `D` of the reset state `s₀`. Then truncating an
arbitrary prefix `past` and reinitializing from `s₀` on the last `recent` inputs (`|recent| = n`)
produces a state within distance `γ^n * D` of the full-history (QCQA) state! -/
theorem fading_memory_truncation_error {S U : Type*}
    (step : U → S → S) (dist : S → S → ℝ) (γ D : ℝ) (hγ : 0 ≤ γ)
    (hcontract : ∀ (u : U) (s₁ s₂ : S), dist (step u s₁) (step u s₂) ≤ γ * dist s₁ s₂)
    (s₀ : S) (past recent : List U)
    (hdiam : dist (runSteps step past s₀) s₀ ≤ D) :
    dist (runSteps step (past ++ recent) s₀) (runSteps step recent s₀) ≤ γ ^ recent.length * D := by
  have happ : ∀ (l₁ l₂ : List U) (s : S), runSteps step (l₁ ++ l₂) s = runSteps step l₂ (runSteps step l₁ s) := by
    intro l₁; induction l₁ with
    | nil => intro l₂ s; rfl
    | cons a as ih => intro l₂ s; exact ih l₂ (step a s)
  rw [happ past recent s₀]
  have hgen : ∀ (l : List U) (s₁ s₂ : S),
      dist (runSteps step l s₁) (runSteps step l s₂) ≤ γ ^ l.length * dist s₁ s₂ := by
    intro l; induction l with
    | nil => intro s₁ s₂; simp [runSteps]
    | cons u us ih =>
      intro s₁ s₂
      simp only [runSteps, List.length_cons, pow_succ']
      calc dist (runSteps step us (step u s₁)) (runSteps step us (step u s₂))
          ≤ γ ^ us.length * dist (step u s₁) (step u s₂) := ih (step u s₁) (step u s₂)
        _ ≤ γ ^ us.length * (γ * dist s₁ s₂) :=
            mul_le_mul_of_nonneg_left (hcontract u s₁ s₂) (pow_nonneg hγ _)
        _ = γ * γ ^ us.length * dist s₁ s₂ := by ring
  calc dist (runSteps step recent (runSteps step past s₀)) (runSteps step recent s₀)
      ≤ γ ^ recent.length * dist (runSteps step past s₀) s₀ := hgen recent _ _
    _ ≤ γ ^ recent.length * D := mul_le_mul_of_nonneg_left hdiam (pow_nonneg hγ _)

/-! ## Section 3: Two-Qubit Entangling Gate Commutation Eq. (8) & Multiplexed Readout Counts -/

/-- Explicit 4×4 two-qubit Pauli operators `X⊗X`, `Y⊗Y`, and `Z⊗Z` entering Eq. (8)
`U_{k,l}(a, b, c) = exp(i (a X_k X_l + b Y_k Y_l + c Z_k Z_l))`. -/
def pauliXX : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

def pauliYY : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0]

def pauliZZ : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

/-- **Eq. (8) Mutual Commutation & Involutory Hermitian Structure of `X⊗X`, `Y⊗Y`, `Z⊗Z`**:
All three two-qubit Pauli generators are Hermitian, involutory (`M² = I₄`), and mutually commute
pairwise (`[XX, YY] = [YY, ZZ] = [ZZ, XX] = 0`), justifying exact product factorization of
`U_{k,l}(a, b, c) = exp(i a X_k X_l) exp(i b Y_k Y_l) exp(i c Z_k Z_l)`. -/
theorem eq8_two_qubit_pauli_generators_commute :
    (pauliXXᴴ = pauliXX ∧ pauliYYᴴ = pauliYY ∧ pauliZZᴴ = pauliZZ) ∧
    (pauliXX * pauliXX = 1 ∧ pauliYY * pauliYY = 1 ∧ pauliZZ * pauliZZ = 1) ∧
    (pauliXX * pauliYY = pauliYY * pauliXX ∧
     pauliYY * pauliZZ = pauliZZ * pauliYY ∧
     pauliZZ * pauliXX = pauliXX * pauliZZ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliXX, pauliYY, pauliZZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

/-- **Time-Multiplexed Readout Counts (Ising Model p. 3 & Quantum Circuit p. 4)**:
Ising reservoir with `N_S = 4` qubits and `N_V = 30` multiplexing steps yields `120` readout nodes;
alternating `(W, V)` circuit with `N_S = 4` qubits and `N_W = 10` layers yields `80` readout nodes. -/
theorem readout_multiplexing_counts :
    4 * 30 = 120 ∧ 2 * 4 * 10 = 80 := by
  decide

end QatlibQuantumMachineLearning.Papers.MemRestrQRC23
