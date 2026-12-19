/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic

/-!
# A Triple-Hybrid Quantum Support Vector Machine: the dual, Algorithm 1's QUBO and a corrected binary encoding

Formalization and theoretical audit of *A Triple-Hybrid Quantum Support Vector Machine Using
Classical, Quantum Gate-based and Quantum Annealing-based Computing* (`arXiv:2511.05237v1`).

- **The dual (`c001`, §2.1–2.2, Eqs. (4)–(8))**: for the soft-margin primal
  `min ½‖w‖² + C Σ ξ_i` under `y_i (⟨w, x_i⟩ + b) ≥ 1 − ξ_i`, `ξ_i ≥ 0`, the Lagrangian
  `L = ½‖w‖² + C Σ ξ_i − Σ α_i (y_i (⟨w, x_i⟩ + b) − 1 + ξ_i) − Σ μ_i ξ_i` with multipliers
  `α_i, μ_i ≥ 0` satisfies: at `w = Σ α_i y_i x_i` and `Σ α_i y_i = 0` it equals the dual
  objective `Σ α_i − ½ Σ_{i,j} α_i α_j y_i y_j K_{ij}` plus `Σ (C − α_i − μ_i) ξ_i`, so
  stationarity in `ξ` (`α_i + μ_i = C`) gives the box `0 ≤ α_i ≤ C`, and the dual problem is to
  maximize the objective under the box and the balance constraint. The paper prints the
  Lagrangian of Eq. (6) with the wrong sign on `Σ μ_i ξ_i` and without the coupling `− α_i ξ_i`,
  and states Eqs. (4), (6) and (8) as minimizations over the multipliers without the box and
  balance constraints (erratum `e001`); on two antipodal points with opposite labels the printed
  minimization of Eq. (8) is unbounded below, while the corrected dual attains `1/2` at
  `α = (1/2, 1/2)` for `C = 1`.
- **Algorithm 1's QUBO (`c002`, §3.2, lines 3–12; erratum `e002`)**: the loop forms
  `kerneltot = y_l y_m + K_{ml}` (the label product added to the kernel value) and assigns
  `Q[m,l] = −½ kerneltot · y_m y_l = −½ (1 + y_m y_l K_{ml})` for `m ≠ l`, never assigning the
  diagonal. With the full-sum energy `E_Q(α) = Σ_{m,l} Q[m,l] α_m α_l` on binary `α` and a
  kernel with unit diagonal, `E_Q(α) = −E*(α) − ½ (Σ α_i)²`, where `E*(α) = ½ α_yᵀ K α_y − Σ α_i`
  is the QUBO of the discretized dual: the annealer minimizes the negative of the dual objective,
  rewarded by the size of `α`, with no linear term and no balance constraint. On two training
  points with identical embeddings and opposite labels `Q` vanishes identically, every bit string
  is optimal, whereas the discretized dual has the unique binary optimum `α = (1, 1)`.
- **Corrected binary encoding (`c003`)**: `E_P(α) = E*(α) + P (Σ α_i y_i)²` over binary `α`. For a
  positive semidefinite kernel with entries in `[0, 1]` and `P > N + N²/2`, the minimizers of
  `E_P` over all binary vectors are exactly the minimizers of `E*` over the balanced binary
  vectors, i.e. the maximizers of the dual objective over the binary grid inside the box; such
  minimizers exist. The continuous relaxation, the recovery of the bias `β` in line 16 and the
  heuristic solution of the QUBO are outside this module.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.TriHybQSVM25

open scoped RealInnerProductSpace

/-! ## Section 1: The Lagrangian of the soft-margin SVM and its dual -/

section Dual

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Lagrangian of the soft-margin primal `min ½‖w‖² + C Σ ξ_i` under
`y_i (⟨w, x_i⟩ + b) ≥ 1 − ξ_i`, `ξ_i ≥ 0`, with multipliers `α_i, μ_i ≥ 0` (§2.1, Eq. (6) with
the signs corrected). -/
noncomputable def lagrangian (x : Fin n → V) (y : Fin n → ℝ) (C : ℝ) (w : V) (b : ℝ) (ξ α μ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i, ξ i
    - ∑ i, α i * (y i * (⟪w, x i⟫ + b) - 1 + ξ i) - ∑ i, μ i * ξ i

/-- The Lagrangian exactly as printed in Eq. (6): the slack term of the multipliers `μ` carries
the wrong sign and the coupling `− α_i ξ_i` of the constraints is missing. -/
noncomputable def printedLagrangian (x : Fin n → V) (y : Fin n → ℝ) (C : ℝ) (w : V) (b : ℝ) (ξ α μ : Fin n → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i, ξ i + ∑ i, μ i * ξ i
    - ∑ i, α i * (y i * (⟪w, x i⟫ + b)) + ∑ i, α i

/-- The objective of Eq. (8): `Σ α_i − ½ Σ_{i,j} α_i α_j y_i y_j K_{ij}` with `K_{ij} = ⟨x_i, x_j⟩`. -/
noncomputable def dualObjective (x : Fin n → V) (y : Fin n → ℝ) (α : Fin n → ℝ) : ℝ :=
  ∑ i, α i - (1 / 2 : ℝ) * ∑ i, ∑ j, α i * α j * y i * y j * ⟪x i, x j⟫

lemma quadForm_sum_smul (x : Fin n → V) (a : Fin n → ℝ) :
    ‖∑ i, a i • x i‖ ^ 2 = ∑ i, ∑ j, a i * a j * ⟪x i, x j⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [real_inner_smul_left, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right]
  ring

lemma quadForm_pairing (x : Fin n → V) (a : Fin n → ℝ) :
    ∑ i, a i * ⟪∑ j, a j • x j, x i⟫ = ∑ i, ∑ j, a i * a j * ⟪x i, x j⟫ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [real_inner_comm (x i) (∑ j, a j • x j), inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right]
  ring

/-- **Substituting the stationarity conditions (`c001`)**: at `w = Σ α_i y_i x_i` and
`Σ α_i y_i = 0` the Lagrangian equals the dual objective of Eq. (8) plus `Σ (C − α_i − μ_i) ξ_i`;
the bias `b` drops out and the slacks decouple as soon as `α_i + μ_i = C`. -/
theorem lagrangian_eq_dual (x : Fin n → V) (y : Fin n → ℝ) (C b : ℝ) (ξ α μ : Fin n → ℝ)
    (hb : ∑ i, α i * y i = 0) :
    lagrangian x y C (∑ i, (α i * y i) • x i) b ξ α μ =
      dualObjective x y α + ∑ i, (C - α i - μ i) * ξ i := by
  have h1 := quadForm_sum_smul x (fun i => α i * y i)
  have h2 := quadForm_pairing x (fun i => α i * y i)
  have h3 : ∀ i, α i * (y i * (⟪∑ j, (α j * y j) • x j, x i⟫ + b) - 1 + ξ i)
      = α i * y i * ⟪∑ j, (α j * y j) • x j, x i⟫ + b * (α i * y i) - α i + α i * ξ i :=
    fun i => by ring
  have hS2 : ∑ i, b * (α i * y i) = 0 := by rw [← Finset.mul_sum, hb, mul_zero]
  have hS7 : ∑ i, (C - α i - μ i) * ξ i = C * ∑ i, ξ i - ∑ i, α i * ξ i - ∑ i, μ i * ξ i := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hQ : ∀ i j, α i * y i * (α j * y j) * ⟪x i, x j⟫ = α i * α j * y i * y j * ⟪x i, x j⟫ :=
    fun i j => by ring
  simp only [lagrangian, h1, h3]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hS2]
  rw [h2, hS7]
  simp only [dualObjective, hQ]
  ring

/-- Stationarity in `ξ` gives the box constraint: `α_i + μ_i = C` with `μ_i ≥ 0` forces `α_i ≤ C`. -/
theorem box_of_stationary {a m C : ℝ} (hm : 0 ≤ m) (h : a + m = C) : a ≤ C := by linarith

private lemma sum_update_eq {n : ℕ} (f : Fin n → ℝ) (ξ : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    ∑ i, f i * Function.update ξ j t i = (∑ i, f i * ξ i) - f j * ξ j + f j * t := by
  rw [← Finset.sum_erase_add Finset.univ (fun i => f i * Function.update ξ j t i)
      (Finset.mem_univ j), ← Finset.sum_erase_add Finset.univ (fun i => f i * ξ i) (Finset.mem_univ j)]
  rw [show (∑ i ∈ Finset.univ.erase j, f i * Function.update ξ j t i)
      = ∑ i ∈ Finset.univ.erase j, f i * ξ i from
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi) t ξ]]
  rw [Function.update_self j t ξ]
  ring

/-- **The printed Lagrangian has no stationary point in the slacks (`e001`)**: Eq. (6) is affine in
each slack `ξ_j` with slope `C + μ_j > 0`, so its infimum over `ξ_j ≥ 0` sits at `ξ_j = 0` for every
`α`, independently of the constraints, and the box constraint `α_j ≤ C` cannot be derived from it. -/
theorem printedLagrangian_affine (x : Fin n → V) (y : Fin n → ℝ) (C : ℝ) (w : V) (b : ℝ)
    (ξ α μ : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    printedLagrangian x y C w b (Function.update ξ j t) α μ
      = (C + μ j) * t + (printedLagrangian x y C w b (Function.update ξ j 0) α μ) := by
  simp only [printedLagrangian, Finset.mul_sum]
  have hC := sum_update_eq (fun i => C) ξ j t
  have hC0 := sum_update_eq (fun i => C) ξ j 0
  have hμ := sum_update_eq (fun i => μ i) ξ j t
  have hμ0 := sum_update_eq (fun i => μ i) ξ j 0
  simp only [mul_zero] at hC0 hμ0
  rw [hC, hμ, hC0, hμ0]
  ring

/-! ### Counterexample to the printed minimization of Eq. (8) -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The two antipodal training points `x_1 = u, x_2 = −u`. -/
def antipodalX (u : V) : Fin 2 → V := ![u, -u]

/-- The labels `y = (1, −1)`. -/
def oppositeY : Fin 2 → ℝ := ![1, -1]

/-- The coefficient vector `(a, b)`. -/
def pairA (a b : ℝ) : Fin 2 → ℝ := ![a, b]

lemma antipodalX_apply (u : V) (i : Fin 2) : antipodalX u i = oppositeY i • u := by
  fin_cases i <;> simp [antipodalX, oppositeY]

lemma oppositeY_labels (i : Fin 2) : oppositeY i = 1 ∨ oppositeY i = -1 := by
  fin_cases i <;> simp [oppositeY]

lemma antipodalX_inner (u : V) (hu : ‖u‖ = 1) (i j : Fin 2) :
    ⟪antipodalX u i, antipodalX u j⟫ = oppositeY i * oppositeY j := by
  rw [antipodalX_apply, antipodalX_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu]
  ring

/-- On two antipodal points `x_1 = u, x_2 = −u` (a unit vector `u`) with labels `y = (1, −1)`, the
objective of Eq. (8) at `α = (a, b)` is `s − s²/2` with `s = a + b`. -/
lemma dualObjective_antipodal (u : V) (hu : ‖u‖ = 1) (a b : ℝ) :
    dualObjective (antipodalX u) oppositeY (pairA a b) = (a + b) - (1 / 2 : ℝ) * (a + b) ^ 2 := by
  simp only [dualObjective, Fin.sum_univ_two, pairA, oppositeY, antipodalX_inner _ hu,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Printed as a minimization over the multipliers, the objective of Eq. (8) is unbounded below
along `α = (t, t)`, where it equals `2t − 2t²` (`e001`). -/
theorem eq8_printed_minimization_unbounded (u : V) (hu : ‖u‖ = 1) (B : ℝ) :
    ∃ α : Fin 2 → ℝ, (∀ i, 0 ≤ α i) ∧ dualObjective (antipodalX u) oppositeY α < B := by
  have ht : (0 : ℝ) ≤ max 1 (1 - B / 2) + 1 := by positivity
  refine ⟨pairA (max 1 (1 - B / 2) + 1) (max 1 (1 - B / 2) + 1),
    fun i => by fin_cases i <;> simp [pairA, ht], ?_⟩
  rw [dualObjective_antipodal _ hu]
  have h1 : (1 : ℝ) ≤ max 1 (1 - B / 2) + 1 := by
    have := le_max_left (1 : ℝ) (1 - B / 2)
    linarith
  have h2 : 1 - B / 2 ≤ max 1 (1 - B / 2) + 1 - 1 := by
    have := le_max_right (1 : ℝ) (1 - B / 2)
    linarith
  nlinarith [sq_nonneg (max 1 (1 - B / 2) + 1 - 1)]

/-- The corrected dual of the same example: under the balance constraint `α_1 = α_2` the objective
is `½ − 2 (α_1 − ½)²`, bounded by `½`, a bound attained at `α = (1/2, 1/2)` inside the box
`0 ≤ α_i ≤ 1` (`C = 1`). -/
theorem eq8_corrected_dual_le (u : V) (hu : ‖u‖ = 1) (α : Fin 2 → ℝ)
    (hbal : ∑ i, α i * oppositeY i = 0) :
    dualObjective (antipodalX u) oppositeY α ≤ 1 / 2 := by
  have h0 : α 0 = α 1 := by
    rw [Fin.sum_univ_two] at hbal
    simp only [oppositeY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_neg] at hbal
    linarith
  have hα0 : α = pairA (α 0) (α 0) := by funext i; fin_cases i <;> simp [pairA, h0]
  rw [hα0, dualObjective_antipodal _ hu]
  nlinarith [sq_nonneg (α 0 - 1 / 2)]

/-- The bound is attained at `α = (1/2, 1/2)`. -/
theorem eq8_corrected_dual_attained (u : V) (hu : ‖u‖ = 1) :
    dualObjective (antipodalX u) oppositeY (pairA (1 / 2) (1 / 2)) = 1 / 2 := by
  rw [dualObjective_antipodal _ hu]
  ring

end Dual

/-! ## Section 2: The QUBO produced by Algorithm 1 -/

section Algorithm

variable {n : ℕ}

/-- The QUBO matrix produced by Algorithm 1 (lines 3-12): for `m ≠ l` the running value
`kerneltot = y_l y_m + K m l` (the label product added to the kernel value) is multiplied by
`−½ y_m y_l`, and the diagonal `Q[m, m]` is never assigned. -/
noncomputable def alg1Q (y : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun m l => if m = l then 0 else -(1 / 2 : ℝ) * (y l * y m + K m l) * y m * y l

/-- The QUBO energy of a symmetric full matrix, `E_Q(α) = Σ_{m,l} Q[m,l] α_m α_l`. -/
def quboEnergy (Q : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) : ℝ :=
  ∑ m, ∑ l, Q m l * α m * α l

/-- The QUBO of the discretized dual of Eq. (8): `E*(α) = ½ Σ α_i α_j y_i y_j K_{ij} − Σ α_i`,
whose binary minimizers are the binary maximizers of the dual objective. -/
noncomputable def dualQubo (y : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, α i * α j * y i * y j * K i j - ∑ i, α i

/-- Binary vectors of coefficients. -/
def IsBinary (α : Fin n → ℝ) : Prop := ∀ i, α i = 0 ∨ α i = 1

/-- Vectors satisfying the label-balance constraint `Σ α_i y_i = 0`. -/
def Balanced (y : Fin n → ℝ) (α : Fin n → ℝ) : Prop := ∑ i, α i * y i = 0

lemma alg1Q_apply (y : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (m l : Fin n) :
    alg1Q y K m l = if m = l then 0 else -(1 / 2 : ℝ) * (y l * y m + K m l) * y m * y l := rfl

lemma label_sq {a : ℝ} (h : a = 1 ∨ a = -1) : a ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> norm_num

lemma binary_sq {a : ℝ} (h : a = 0 ∨ a = 1) : a ^ 2 = a := by rcases h with h | h <;> rw [h] <;> norm_num

/-- For labels in `{−1, 1}` the entries of Algorithm 1's matrix are `−½ (1 + y_m y_l K_{ml})`
off the diagonal and zero on it: the label product survives as the additive constant `1`. -/
theorem alg1Q_eq (y : Fin n → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) (K : Matrix (Fin n) (Fin n) ℝ)
    (m l : Fin n) :
    alg1Q y K m l = if m = l then 0 else -(1 / 2 : ℝ) * (1 + y m * y l * K m l) := by
  rw [alg1Q_apply]
  by_cases h : m = l
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have h1 : y l * y m * y m * y l = 1 := by
      have := label_sq (hy m)
      have := label_sq (hy l)
      nlinarith
    have h3 : -(1 / 2 : ℝ) * (y l * y m + K m l) * y m * y l
        = -(1 / 2 : ℝ) * (y l * y m * y m * y l) - (1 / 2 : ℝ) * (K m l * y m * y l) := by
      ring
    rw [h3, h1]
    ring

/-- **Algorithm 1's QUBO versus the dual (`c002`, erratum `e002`)**: for a kernel with unit
diagonal and binary `α`, the energy of Algorithm 1's matrix is `−E*(α) − ½ (Σ α_i)²`: the
annealer minimizes the negative of the discretized dual QUBO, rewarded by the number of selected
support vectors, with no linear term and no balance constraint. -/
theorem alg1_energy_eq (y : Fin n → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) (K : Matrix (Fin n) (Fin n) ℝ)
    (hKd : ∀ i, K i i = 1) (α : Fin n → ℝ) (hα : IsBinary α) :
    quboEnergy (alg1Q y K) α = -dualQubo y K α - (1 / 2 : ℝ) * (∑ i, α i) ^ 2 := by
  have hy2 : ∀ i, y i ^ 2 = 1 := fun i => label_sq (hy i)
  have hsquare : ∀ i, α i ^ 2 = α i := fun i => binary_sq (hα i)
  have hdiag0 : ∀ m, alg1Q y K m m * α m * α m = 0 := by
    intro m; rw [alg1Q_eq y hy K]; simp
  have hoff : ∀ m l, m ≠ l → alg1Q y K m l * α m * α l
      = -(1 / 2 : ℝ) * (α m * α l) - (1 / 2 : ℝ) * (α m * α l * y m * y l * K m l) := by
    intro m l hml
    rw [alg1Q_eq y hy K]
    simp only [hml, ↓reduceIte]
    ring
  have hstep1 : quboEnergy (alg1Q y K) α = ∑ m, ∑ l ∈ Finset.univ.erase m, alg1Q y K m l * α m * α l := by
    simp only [quboEnergy]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_erase_add _ (fun l => alg1Q y K m l * α m * α l) (Finset.mem_univ m), hdiag0,
      add_zero]
  have hstep2 : (∑ m, ∑ l ∈ Finset.univ.erase m, alg1Q y K m l * α m * α l)
      = -(1 / 2 : ℝ) * (∑ m, ∑ l ∈ Finset.univ.erase m, α m * α l)
        - (1 / 2 : ℝ) * (∑ m, ∑ l ∈ Finset.univ.erase m, α m * α l * y m * y l * K m l) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hoff m l (Finset.ne_of_mem_erase hl).symm]
  have hA : (∑ m, ∑ l ∈ Finset.univ.erase m, α m * α l) = (∑ i, α i) ^ 2 - ∑ i, α i := by
    have hE : ∀ m, ∑ l ∈ Finset.univ.erase m, α m * α l = (∑ l, α m * α l) - α m * α m := by
      intro m
      rw [← Finset.sum_erase_add _ (fun l => α m * α l) (Finset.mem_univ m)]
      ring
    have h1 : ∀ m, ∑ l, α m * α l = α m * ∑ l, α l := fun m => (Finset.mul_sum _ _ _).symm
    have h2 : ∀ m, α m * α m = α m := by
      intro m; rw [← pow_two, hsquare m]
    simp only [hE, h1, h2, Finset.sum_sub_distrib, ← Finset.sum_mul, ← pow_two]
  have hB : (∑ m, ∑ l ∈ Finset.univ.erase m, α m * α l * y m * y l * K m l)
      = (∑ i, ∑ j, α i * α j * y i * y j * K i j) - ∑ i, α i := by
    have hE : ∀ m, ∑ l ∈ Finset.univ.erase m, α m * α l * y m * y l * K m l
        = (∑ l, α m * α l * y m * y l * K m l) - α m * α m * y m * y m * K m m := by
      intro m
      rw [← Finset.sum_erase_add _ (fun l => α m * α l * y m * y l * K m l) (Finset.mem_univ m)]
      ring
    have hd : ∀ m, α m * α m * y m * y m * K m m = α m := by
      intro m
      have hrew : α m * α m * y m * y m * K m m = α m ^ 2 * y m ^ 2 * K m m := by
        rw [pow_two, pow_two]
        ring
      rw [hrew, hy2 m, hsquare m, hKd m]
      ring
    simp only [hE, hd, Finset.sum_sub_distrib]
  rw [hstep1, hstep2, hA, hB]
  simp only [dualQubo]
  ring

end Algorithm

/-! ## Section 3: Counterexample - identical embeddings with opposite labels -/

section Counterexample

/-- Two training points with identical embeddings have kernel `K ≡ 1` (since
`|⟨Φ(x_1)|Φ(x_2)⟩|² = 1`); with opposite labels `y = (1, −1)`. -/
theorem alg1Q_identical_embeddings_opposite_labels :
    alg1Q (![1, -1]) (Matrix.of fun _ _ => (1 : ℝ)) = 0 := by
  ext m l
  fin_cases m <;> fin_cases l <;> simp [alg1Q]

/-- Every bit string is optimal for Algorithm 1's QUBO: the energy is identically zero. -/
theorem quboEnergy_identical_embeddings_opposite_labels (α : Fin 2 → ℝ) :
    quboEnergy (alg1Q (![1, -1]) (Matrix.of fun _ _ => (1 : ℝ))) α = 0 := by
  rw [alg1Q_identical_embeddings_opposite_labels]
  simp [quboEnergy]

/-- The discretized dual on the same data: `E*(α) = ½ (α_1 − α_2)² − (α_1 + α_2)`. -/
lemma dualQubo_identical_embeddings (α : Fin 2 → ℝ) :
    dualQubo (![1, -1]) (Matrix.of fun _ _ => (1 : ℝ)) α
      = (1 / 2 : ℝ) * (α 0 - α 1) ^ 2 - (α 0 + α 1) := by
  simp only [dualQubo, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, mul_neg]
  ring

/-- The discretized dual has the unique binary optimum `α = (1, 1)` of energy `−2` (`e002`). -/
theorem dualQubo_binary_optimum (α : Fin 2 → ℝ) (hα : IsBinary α) :
    dualQubo (![1, -1]) (Matrix.of fun _ _ => (1 : ℝ)) α = -2 ↔ α = ![1, 1] := by
  rw [dualQubo_identical_embeddings]
  have hα' : α = ![α 0, α 1] := by funext i; fin_cases i <;> simp
  rw [hα']
  rcases hα 0 with h0 | h0 <;> rcases hα 1 with h1 | h1 <;> simp [h0, h1] <;> norm_num

/-- The discretized dual is bounded below by `−2` on binary vectors. -/
theorem dualQubo_binary_min (α : Fin 2 → ℝ) (hα : IsBinary α) :
    -2 ≤ dualQubo (![1, -1]) (Matrix.of fun _ _ => (1 : ℝ)) α := by
  rw [dualQubo_identical_embeddings]
  rcases hα 0 with h0 | h0 <;> rcases hα 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num

end Counterexample

/-! ## Section 4: A corrected binary encoding with an equality penalty -/

section Corrected

variable {n : ℕ}

/-- The corrected binary encoding of the dual: the discretized dual QUBO with a penalty `P` for
the label-balance constraint `Σ α_i y_i = 0`. -/
noncomputable def penalizedQubo (y : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (P : ℝ) (α : Fin n → ℝ) : ℝ :=
  dualQubo y K α + P * (∑ i, α i * y i) ^ 2

/-- A binary vector encodes as a Boolean vector. -/
def encode (b : Fin n → Bool) : Fin n → ℝ := fun i => if b i then 1 else 0

lemma encode_IsBinary (b : Fin n → Bool) : IsBinary (encode b) := by
  intro i; by_cases h : b i <;> simp [encode, h]

lemma IsBinary_eq_encode {α : Fin n → ℝ} (hα : IsBinary α) : encode (fun i => decide (α i = 1)) = α := by
  funext i
  by_cases h : α i = 1
  · simp [encode, h]
  · have h0 : α i = 0 := by rcases hα i with h' | h' <;> [exact h'; exact absurd h' h]
    simp [encode, h0]

lemma binary_nonneg {α : Fin n → ℝ} (hα : IsBinary α) (i : Fin n) : 0 ≤ α i := by
  rcases hα i with h | h
  · simp [h]
  · simp [h]

lemma binary_le_one {α : Fin n → ℝ} (hα : IsBinary α) (i : Fin n) : α i ≤ 1 := by
  rcases hα i with h | h
  · simp [h]
  · simp [h]

lemma sum_binary_le (α : Fin n → ℝ) (hα : IsBinary α) : ∑ i, α i ≤ n := by
  have h1 : (∑ i, α i) ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => binary_le_one hα i
  simpa using h1

/-- The quadratic form of a positive semidefinite kernel is nonnegative. -/
lemma quadForm_nonneg {K : Matrix (Fin n) (Fin n) ℝ}
    (hKpsd : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * K i j * v j) (y α : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, α i * α j * y i * y j * K i j := by
  have h := hKpsd (fun i => α i * y i)
  have hQ : ∑ i, ∑ j, α i * α j * y i * y j * K i j = ∑ i, ∑ j, (α i * y i) * K i j * (α j * y j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hQ]
  exact h

/-- Lower bound `E* ≥ −Σ α_i ≥ −N` for binary `α`. -/
lemma dualQubo_ge {K : Matrix (Fin n) (Fin n) ℝ}
    (hKpsd : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * K i j * v j) (y α : Fin n → ℝ)
    (hα : IsBinary α) : -(n : ℝ) ≤ dualQubo y K α := by
  have h := quadForm_nonneg hKpsd y α
  have hn := sum_binary_le α hα
  have h0 : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => binary_nonneg hα i
  simp only [dualQubo]
  linarith

/-- Upper bound `E* ≤ N²/2` for binary `α` and kernel entries in `[0, 1]`. -/
lemma dualQubo_le (y α : Fin n → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : ∀ i j, 0 ≤ K i j ∧ K i j ≤ 1) (hα : IsBinary α) :
    dualQubo y K α ≤ (n : ℝ) ^ 2 / 2 := by
  have hay : ∀ i, |y i| = 1 := fun i => by rcases hy i with h | h <;> rw [h] <;> norm_num
  have hα0 : ∀ i, 0 ≤ α i := binary_nonneg hα
  have hQ : ∑ i, ∑ j, α i * α j * y i * y j * K i j ≤ ∑ i, ∑ j, α i * α j := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hk : y i * y j * K i j ≤ 1 :=
      calc y i * y j * K i j ≤ |y i * y j * K i j| := le_abs_self _
        _ = |y i| * |y j| * |K i j| := by rw [abs_mul, abs_mul]
        _ = K i j := by rw [hay i, hay j, abs_of_nonneg (hK i j).1]; ring
        _ ≤ 1 := (hK i j).2
    have hrew : α i * α j * y i * y j * K i j = (α i * α j) * (y i * y j * K i j) := by ring
    rw [hrew]
    simpa using mul_le_mul_of_nonneg_left hk (mul_nonneg (hα0 i) (hα0 j))
  have hsum : (∑ i, α i) ^ 2 ≤ (n : ℝ) ^ 2 :=
    (sq_le_sq₀ (Finset.sum_nonneg fun i _ => hα0 i) (by positivity)).2 (sum_binary_le α hα)
  have hprod : (∑ i : Fin n, α i) * (∑ j : Fin n, α j) ≤ (n : ℝ) ^ 2 := by
    rw [← pow_two]
    exact hsum
  have hsum0 : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => hα0 i
  simp only [dualQubo]
  have hcard : (∑ i : Fin n, α i) * (∑ j : Fin n, α j) = ∑ i, ∑ j, α i * α j :=
    Fintype.sum_mul_sum _ _
  linarith

/-- The label-balance value of a binary vector is an integer. -/
lemma balanced_mem_int (y : Fin n → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) {α : Fin n → ℝ}
    (hα : IsBinary α) : ∑ i, α i * y i ∈ Set.range (fun k : ℤ => (k : ℝ)) := by
  refine Finset.sum_induction (fun i => α i * y i) (fun s => s ∈ Set.range (fun k : ℤ => (k : ℝ)))
    (fun a b ha hb => ?_) ⟨0, by simp⟩ (fun i _ => ?_)
  · obtain ⟨ka, rfl⟩ := ha
    obtain ⟨kb, rfl⟩ := hb
    exact ⟨ka + kb, by simp⟩
  · rcases hα i with h | h <;> rcases hy i with hy1 | hy1
    · exact ⟨0, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h, hy1]⟩
    · exact ⟨-1, by simp [h, hy1]⟩

/-- A nonzero label-balance value of a binary vector is at least one in absolute value. -/
lemma violation_sq_ge_one (y : Fin n → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) {α : Fin n → ℝ}
    (hα : IsBinary α) (hν : (∑ i, α i * y i) ≠ 0) : 1 ≤ (∑ i, α i * y i) ^ 2 := by
  obtain ⟨k, hk⟩ := balanced_mem_int y hy hα
  have hk' : (k : ℝ) = ∑ i, α i * y i := hk
  have hk0 : k ≠ 0 := by
    intro h
    apply hν
    rw [← hk', h]
    simp
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  rw [← hk', ← sq_abs]
  simpa using (sq_le_sq₀ (by norm_num) (abs_nonneg _)).2 h1

/-- **An infeasible binary vector is beaten by every feasible one (`c003`)**: for a positive
semidefinite kernel with entries in `[0, 1]` and `P > N + N²/2`, `E_P(β) < E_P(α)` whenever `α`
violates the balance constraint and `β` satisfies it. -/
theorem penalizedQubo_infeasible_gt (y : Fin n → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    {K : Matrix (Fin n) (Fin n) ℝ} (hKpsd : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * K i j * v j)
    (hK : ∀ i j, 0 ≤ K i j ∧ K i j ≤ 1) {P : ℝ} {α β : Fin n → ℝ} (hα : IsBinary α)
    (hβ : IsBinary β) (hbal : Balanced y β) (hP : (n : ℝ) + (n : ℝ) ^ 2 / 2 < P)
    (hν : ¬ Balanced y α) : penalizedQubo y K P β < penalizedQubo y K P α := by
  have hβle : dualQubo y K β ≤ (n : ℝ) ^ 2 / 2 := dualQubo_le y β hy hK hβ
  have hαge : -(n : ℝ) ≤ dualQubo y K α := dualQubo_ge hKpsd y α hα
  have hv : 1 ≤ (∑ i, α i * y i) ^ 2 := violation_sq_ge_one y hy hα hν
  have hP0 : 0 < P := by
    have : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by positivity
    linarith
  have hbal' : ∑ i, β i * y i = 0 := hbal
  rw [penalizedQubo, penalizedQubo, hbal']
  simp only [zero_pow two_ne_zero, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left hv hP0.le]

/-- The discretized dual has a minimizer over the balanced binary vectors. -/
theorem exists_balanced_binary_minimizer (y : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    ∃ β : Fin n → ℝ, IsBinary β ∧ Balanced y β ∧
      ∀ α : Fin n → ℝ, IsBinary α → Balanced y α → dualQubo y K α ≥ dualQubo y K β := by
  classical
  have hne : (Finset.univ.filter (fun b : Fin n → Bool => Balanced y (encode b))).Nonempty := by
    refine ⟨fun _ => false, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    simp [Balanced, encode]
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image _ (fun b => dualQubo y K (encode b)) hne
  refine ⟨encode b₀, encode_IsBinary b₀, (Finset.mem_filter.1 hb₀).2, fun α hα hbal => ?_⟩
  have hmem : (fun i => decide (α i = 1)) ∈ Finset.univ.filter (fun b : Fin n → Bool => Balanced y (encode b)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [IsBinary_eq_encode hα]; exact hbal⟩
  have := hmin _ hmem
  rw [IsBinary_eq_encode hα] at this
  exact this

/-- **Minimizers of the corrected encoding = minimizers of the discretized dual (`c003`)**: with
`P > N + N²/2`, a binary `β` minimizes `E_P` over all binary vectors exactly when it is balanced
and minimizes `E*` over the balanced binary vectors, i.e. maximizes the dual objective over the
binary grid inside the box. -/
theorem penalizedQubo_min_iff (y : Fin n → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    {K : Matrix (Fin n) (Fin n) ℝ} (hKpsd : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * K i j * v j)
    (hK : ∀ i j, 0 ≤ K i j ∧ K i j ≤ 1) {P : ℝ} {β : Fin n → ℝ} (hβ : IsBinary β)
    (hP : (n : ℝ) + (n : ℝ) ^ 2 / 2 < P) :
    (∀ α : Fin n → ℝ, IsBinary α → penalizedQubo y K P β ≤ penalizedQubo y K P α) ↔
      Balanced y β ∧
        ∀ α : Fin n → ℝ, IsBinary α → Balanced y α → dualQubo y K α ≥ dualQubo y K β := by
  have hzero : IsBinary (fun _ : Fin n => (0 : ℝ)) := fun _ => Or.inl rfl
  have hbzero : Balanced y (fun _ : Fin n => (0 : ℝ)) := by simp [Balanced]
  constructor
  · intro hmin
    have hbal : Balanced y β := by
      by_contra hν
      have := penalizedQubo_infeasible_gt y hy hKpsd hK hβ hzero hbzero hP hν
      exact absurd (hmin _ hzero) (not_le.2 this)
    refine ⟨hbal, fun α hα hbalα => ?_⟩
    have h := hmin α hα
    rw [penalizedQubo, penalizedQubo, show ∑ i, β i * y i = 0 from hbal,
      show ∑ i, α i * y i = 0 from hbalα] at h
    simp only [zero_pow two_ne_zero, mul_zero, add_zero] at h
    exact h
  · rintro ⟨hbal, hopt⟩ α hα
    by_cases hbalα : Balanced y α
    · have h := hopt α hα hbalα
      rw [penalizedQubo, penalizedQubo, show ∑ i, β i * y i = 0 from hbal,
        show ∑ i, α i * y i = 0 from hbalα]
      simp only [zero_pow two_ne_zero, mul_zero, add_zero]
      linarith
    · have := penalizedQubo_infeasible_gt y hy hKpsd hK hα hβ hbal hP hbalα
      linarith

end Corrected

end QatlibQuantumMachineLearning.Papers.TriHybQSVM25
