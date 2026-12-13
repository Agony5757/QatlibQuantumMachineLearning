module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# The Impact of Architecture and Cost Function on Dissipative Quantum Neural Networks:
# Isometry Product, Composite Parametrization & Singular-Angle Audit, and Minimal Extended Perceptron Channel Universality

Formalization of the mathematical and circuit results of:
* Tobias C. Sutter, Christopher Popp, and Beatrix C. Hiesmayr,
  "The Impact of Architecture and Cost Function on Dissipative Quantum Neural Networks",
  arXiv:2502.09526v1 (2025).

Covers:
* **Unitary-to-Isometry Reduction & Layered Product (Eqs. (1)–(5), pp. 2–4)**
  (`eq1_eq5_unitary_to_isometry_and_product`):
  - For any unitary `U : Matrix (α × β) (α × β) ℂ` (`Uᴴ U = 1`) and unit fiducial ket
    `φ₀ : α → ℂ` (`∑ a, star (φ₀ a) * φ₀ a = 1`), the restricted map
    `V (a, b) b' := ∑ b'', U (a, b) (a', b'') ...` i.e. `V = U (|φ₀⟩ ⊗ 1_β)` is an exact isometry
    (`Vᴴ V = 1_β`) and satisfies `V ρ Vᴴ = U (|φ₀⟩⟨φ₀| ⊗ ρ) Uᴴ`;
  - Composition of isometries `V₂ * V₁` is an isometry, and tracing out any environment subsystem
    yields a trace-preserving Kraus channel `ℰ(ρ) = ∑_e K_e ρ K_eᴴ` with `∑_e K_eᴴ K_e = 1`.
* **Composite Parametrization, `2 d₁ d₂ - d₁²` Parameter Count, Reachability, & Singular-Angle Erratum (`e001`, Eqs. (6)–(10), (35)–(42))**
  (`eq6_eq42_composite_isometry_count_reachability_and_erratum`):
  - Elementary two-level gate `Λ_{m, n}(θ, φ)` (Eqs. (10), (38)–(39)) is unitary for all
    `m < n < d₂` and `θ, φ : ℝ`, and acts trivially on the first `d₁` columns whenever `d₁ ≤ m`
    (Eqs. (40)–(41)), while diagonal phases `λ_{ℓ, ℓ}` for `ℓ ≥ d₁` vanish against `1_{d₂ × d₁}`
    (Eqs. (35)–(37));
  - Exact parameter count (Eqs. (41)–(42)): `d₁ + ∑_{m < d₁} 2 (d₂ - m - 1) = 2 d₁ d₂ - d₁²` for
    all `d₁ ≤ d₂`, yielding `d² (2 d - 1)` for `d₁ = d, d₂ = d²` (strictly `< d⁴ / 2` for `d ≥ 4`)
    and `d₁² (2 d₂² - 1)` for `d₂' = d₁ d₂²` (Eq. (45));
  - Exact reachability (surjectivity) for `Iso(ℂ¹, ℂ²)` (`d₁ = 1, d₂ = 2`): every unit column
    vector `v : Fin 2 → ℂ` (`‖v 0‖² + ‖v 1‖² = 1`) is realized by `V_CP(λ₀₀, λ₀₁, λ₁₀)` with
    `λ₀₁ ∈ [0, π/2]`;
  - **Confirmed erratum (`e001`)**: contrary to the paper's "one-to-one parametrization of isometries"
    claim (Abstract, pp. 2, 4), at singular boundary angles `λ₀₁ = 0` and `λ₀₁ = π/2` the map
    `V_CP` is NOT injective: `(0, 0, 0)` and `(0, 0, π)` yield the exact same isometry `|0⟩`, and
    `(0, π/2, π)` and `(π, π/2, 0)` yield the exact same isometry `|1⟩`.
* **Minimal Extended Perceptron Channel Universality vs Ordinary Bottleneck (§2.2, Fig. 2, Eqs. (15)–(16), (43)–(49))**
  (`eq15_eq49_extended_universality_vs_bottleneck`):
  - **Extended perceptron universality (`d_A = d₂`)**: ANY CPTP channel `ℰ : M_{d₁}(ℂ) → M_{d₂}(ℂ)`
    given by `d₁ d₂` Kraus operators `{K_{k, l}}` (`k : Fin d₂, l : Fin d₁`, `∑ K_{k, l}ᴴ K_{k, l} = 1`)
    is realized EXACTLY by a single extended perceptron isometry
    `V : Matrix (Fin d₂ × (Fin d₂ × Fin d₁)) (Fin d₁) ℂ` (`Vᴴ V = 1`) via
    `Tr_{A, 1}[V ρ Vᴴ] = ∑_{k, l} K_{k, l} ρ K_{k, l}ᴴ` (Eqs. (43)–(49));
  - **Ordinary single-perceptron Kraus-rank bottleneck**: any single ordinary perceptron
    `V : Matrix (Fin d₂ × Fin d₁) (Fin d₁) ℂ` tracing out only the `d₁`-dimensional input layer has
    Choi matrix `J(ℰ)` of rank `≤ d₁`, whereas the completely depolarizing channel
    `ℰ_dep(ρ) = (Tr(ρ) / d₂) I_{d₂}` has Choi matrix `(1 / (d₁ d₂)) I_{d₁ d₂}` of full rank
    `d₁ d₂ > d₁` whenever `d₁ ≥ 1, d₂ ≥ 2` — proving no single ordinary perceptron can realize
    `ℰ_dep`;
  - **Eq. (15) 1-1-1 Stinespring non-factorizability**: the 3-qubit dephasing Stinespring isometry
    with Kraus blocks `K_{0,0} = (1/√2) I₂`, `K_{0,1} = K_{1,0} = 0`, `K_{1,1} = (1/√2) Z`
    cannot be written in the factorized form `K_{j, i} = B_j * A_i` of Eq. (15)
    (`V = (V₂ ⊗ I₁) V₁`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExtDQNN25

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Unitary-to-Isometry Reduction & Layered Product (Eqs. (1)–(5)) -/

/-- Fiducial isometry `V = U (|φ₀⟩ ⊗ I_β)` mapping `β → α × β` from a unitary `U` on `α × β`
and a unit ket `φ₀ : α → ℂ`. -/
def fiducialIso {α β : Type*} [Fintype α]
    (U : Matrix (α × β) (α × β) ℂ) (φ₀ : α → ℂ) : Matrix (α × β) β ℂ :=
  Matrix.of fun p b => ∑ a : α, U p (a, b) * φ₀ a

/-- Tensor product `|φ₀⟩⟨φ₀| ⊗ ρ` on `α × β`. -/
def ketBraKron {α β : Type*} (φ₀ : α → ℂ) (ρ : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => φ₀ p.1 * star (φ₀ q.1) * ρ p.2 q.2

/-- Partial trace over the second (environment) factor `ε` of an operator on `out × ε`. -/
def trRight {out ε : Type*} [Fintype ε] (M : Matrix (out × ε) (out × ε) ℂ) :
    Matrix out out ℂ :=
  Matrix.of fun y₁ y₂ => ∑ e : ε, M (y₁, e) (y₂, e)

/-- Kraus operator `K_e : out × in` extracted from an isometry `V : (out × ε) × in` by projecting
the environment onto basis vector `|e⟩`. -/
def isoKraus {out ε inp : Type*} (V : Matrix (out × ε) inp ℂ) (e : ε) :
    Matrix out inp ℂ :=
  Matrix.of fun y x => V (y, e) x

/-- **Unitary-to-Isometry Reduction, Composition, & Stinespring Kraus Channel (Eqs. (1)–(5))**:
(i) For any unitary `U` on `α × β` (`Uᴴ U = 1`) and unit ket `φ₀` (`∑ a, star (φ₀ a) * φ₀ a = 1`),
    `V = fiducialIso U φ₀` is an exact isometry (`Vᴴ V = 1`) and satisfies
    `V * ρ * Vᴴ = U * ketBraKron φ₀ ρ * Uᴴ` for every `ρ : Matrix β β ℂ`;
(ii) Product of two isometries `V₁ : Matrix β α ℂ` (`V₁ᴴ V₁ = 1`) and `V₂ : Matrix γ β ℂ`
     (`V₂ᴴ V₂ = 1`) is an isometry: `(V₂ * V₁)ᴴ * (V₂ * V₁) = 1`;
(iii) For any isometry `V : Matrix (out × ε) inp ℂ` (`Vᴴ V = 1`), the extracted Kraus operators
      `K_e = isoKraus V e` satisfy `∑ e, (K_e)ᴴ * K_e = 1`, `trRight (V * ρ * Vᴴ) = ∑ e, K_e * ρ * (K_e)ᴴ`,
      and `Tr(trRight (V * ρ * Vᴴ)) = Tr(ρ)`. -/
theorem eq1_eq5_unitary_to_isometry_and_product :
    (∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (U : Matrix (α × β) (α × β) ℂ) (φ₀ : α → ℂ) (ρ : Matrix β β ℂ),
      Uᴴ * U = 1 → (∑ a : α, star (φ₀ a) * φ₀ a = 1) →
      (fiducialIso U φ₀)ᴴ * fiducialIso U φ₀ = 1 ∧
      fiducialIso U φ₀ * ρ * (fiducialIso U φ₀)ᴴ = U * ketBraKron φ₀ ρ * Uᴴ) ∧
    (∀ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
      (V₁ : Matrix β α ℂ) (V₂ : Matrix γ β ℂ),
      V₁ᴴ * V₁ = 1 → V₂ᴴ * V₂ = 1 → (V₂ * V₁)ᴴ * (V₂ * V₁) = 1) ∧
    (∀ {out ε inp : Type*} [Fintype out] [Fintype ε] [Fintype inp] [DecidableEq inp]
      (V : Matrix (out × ε) inp ℂ) (ρ : Matrix inp inp ℂ),
      Vᴴ * V = 1 →
      (∑ e : ε, (isoKraus V e)ᴴ * isoKraus V e = 1) ∧
      trRight (V * ρ * Vᴴ) = ∑ e : ε, isoKraus V e * ρ * (isoKraus V e)ᴴ ∧
      Matrix.trace (trRight (V * ρ * Vᴴ)) = Matrix.trace ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β _ _ _ _ U φ₀ ρ hU hφ
    have hiso : (fiducialIso U φ₀)ᴴ * fiducialIso U φ₀ = 1 := by
      ext b₁ b₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fiducialIso, Matrix.of_apply,
        Matrix.one_apply, star_sum, star_mul]
      have hswap : ∑ p : α × β, (∑ a₁ : α, star (φ₀ a₁) * star (U p (a₁, b₁))) *
            (∑ a₂ : α, U p (a₂, b₂) * φ₀ a₂) =
          ∑ a₁ : α, ∑ a₂ : α, star (φ₀ a₁) * φ₀ a₂ *
            (∑ p : α × β, star (U p (a₁, b₁)) * U p (a₂, b₂)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hswap]
      have hU_entry : ∀ a₁ a₂ : α,
          ∑ p : α × β, star (U p (a₁, b₁)) * U p (a₂, b₂) =
          if (a₁, b₁) = (a₂, b₂) then 1 else 0 := by
        intro a₁ a₂
        have h := congrFun (congrFun hU (a₁, b₁)) (a₂, b₂)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      simp_rw [hU_entry]
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [Prod.mk.injEq, and_true, ↓reduceIte]
        have hdiag : ∀ a₁ : α,
            (∑ a₂ : α, star (φ₀ a₁) * φ₀ a₂ * if a₁ = a₂ then 1 else 0) =
            star (φ₀ a₁) * φ₀ a₁ := by
          intro a₁
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro a₂ _ hne; simp [Ne.symm hne]
          · intro ha; exact absurd (Finset.mem_univ a₁) ha
        simp_rw [hdiag]
        exact hφ
      · simp only [Prod.mk.injEq, hb, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hconj : fiducialIso U φ₀ * ρ * (fiducialIso U φ₀)ᴴ = U * ketBraKron φ₀ ρ * Uᴴ := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fiducialIso, ketBraKron,
        Matrix.of_apply, star_sum, star_mul, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ b₂ : β, ∑ b₁ : β, ∑ a₁ : α, ∑ a₂ : α,
            U p (a₁, b₁) * φ₀ a₁ * ρ b₁ b₂ * (star (φ₀ a₂) * star (U q (a₂, b₂)))
          = ∑ b₂ : β, ∑ b₁ : β, ∑ a₂ : α, ∑ a₁ : α,
              U p (a₁, b₁) * φ₀ a₁ * ρ b₁ b₂ * (star (φ₀ a₂) * star (U q (a₂, b₂))) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₂ : β, ∑ a₂ : α, ∑ b₁ : β, ∑ a₁ : α,
              U p (a₁, b₁) * φ₀ a₁ * ρ b₁ b₂ * (star (φ₀ a₂) * star (U q (a₂, b₂))) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₂ : α, ∑ b₂ : β, ∑ b₁ : β, ∑ a₁ : α,
              U p (a₁, b₁) * φ₀ a₁ * ρ b₁ b₂ * (star (φ₀ a₂) * star (U q (a₂, b₂))) :=
              Finset.sum_comm
        _ = ∑ a₂ : α, ∑ b₂ : β, ∑ a₁ : α, ∑ b₁ : β,
              U p (a₁, b₁) * (φ₀ a₁ * star (φ₀ a₂) * ρ b₁ b₂) * star (U q (a₂, b₂)) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    exact ⟨hiso, hconj⟩
  · intro α β γ _ _ _ _ _ V₁ V₂ hV₁ hV₂
    rw [Matrix.conjTranspose_mul]
    calc V₁ᴴ * V₂ᴴ * (V₂ * V₁) = V₁ᴴ * (V₂ᴴ * V₂) * V₁ := by simp only [Matrix.mul_assoc]
      _ = V₁ᴴ * V₁ := by rw [hV₂, Matrix.mul_one]
      _ = 1 := hV₁
  · intro out ε inp _ _ _ _ V ρ hV
    have hcompl : ∑ e : ε, (isoKraus V e)ᴴ * isoKraus V e = 1 := by
      ext x₁ x₂
      have h := congrFun (congrFun hV x₁) x₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, isoKraus,
        Matrix.of_apply, Matrix.one_apply] at h ⊢
      rw [Fintype.sum_prod_type] at h
      rw [Finset.sum_comm]
      exact h
    have hchan : trRight (V * ρ * Vᴴ) = ∑ e : ε, isoKraus V e * ρ * (isoKraus V e)ᴴ := by
      ext y₁ y₂
      simp [trRight, isoKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
    have htr : Matrix.trace (trRight (V * ρ * Vᴴ)) = Matrix.trace ρ := by
      rw [hchan, Matrix.trace_sum]
      have hstep : ∀ e : ε, Matrix.trace (isoKraus V e * ρ * (isoKraus V e)ᴴ) =
          Matrix.trace ((isoKraus V e)ᴴ * isoKraus V e * ρ) := fun e => by
        rw [Matrix.trace_mul_comm (isoKraus V e * ρ) (isoKraus V e)ᴴ, Matrix.mul_assoc]
      simp_rw [hstep, ← Matrix.trace_sum, ← Finset.sum_mul, hcompl, Matrix.one_mul]
    exact ⟨hcompl, hchan, htr⟩

/-! ## Section 2: Composite Parametrization, `2 d₁ d₂ - d₁²` Count, & Singular-Angle Audit (`e001`) -/

/-- Elementary two-level composite gate `Λ_{m, n}(θ, φ)` (Eqs. (10), (38)–(39)) acting on
`Span{|m⟩, |n⟩}` of `ℂ^{d₂}` (`m ≠ n`). -/
noncomputable def lambdaGate {d₂ : ℕ} (m n : Fin d₂) (θ φ : ℝ) : Matrix (Fin d₂) (Fin d₂) ℂ :=
  Matrix.of fun i j =>
    if i = m ∧ j = m then ((Real.cos θ : ℝ) : ℂ)
    else if i = m ∧ j = n then ((Real.sin θ : ℝ) : ℂ)
    else if i = n ∧ j = m then -Complex.exp (Complex.I * (φ : ℂ)) * ((Real.sin θ : ℝ) : ℂ)
    else if i = n ∧ j = n then Complex.exp (Complex.I * (φ : ℂ)) * ((Real.cos θ : ℝ) : ℂ)
    else if i = j then 1
    else 0

/-- Diagonal phase-embedding matrix `D(λ) 1_{d₂ × d₁}` (Eqs. (35)–(37)) for `d₁ ≤ d₂`. -/
noncomputable def diagEmbed {d₁ d₂ : ℕ} (_h : d₁ ≤ d₂) (diagPhase : Fin d₂ → ℝ) :
    Matrix (Fin d₂) (Fin d₁) ℂ :=
  Matrix.of fun i k =>
    if i.1 = k.1 then Complex.exp (Complex.I * (diagPhase i : ℂ)) else 0

/-- Explicit `d₁ = 1, d₂ = 2` composite-parametrized isometry `V_CP(l00, l01, l10) ∈ Iso(ℂ¹, ℂ²)`
(Eq. (6)/(41)). -/
noncomputable def isoCP21 (l00 l01 l10 : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  lambdaGate (0 : Fin 2) (1 : Fin 2) l01 l10 *
    Matrix.of fun (i : Fin 2) (_ : Fin 1) =>
      if i = 0 then Complex.exp (Complex.I * (l00 : ℂ)) else 0

/-- **Composite Parametrization Properties, `2 d₁ d₂ - d₁²` Count, Reachability, & Singular-Angle Erratum (`e001`)**:
(i) For any `d₂` and `m ≠ n : Fin d₂`, `lambdaGate m n θ φ` is unitary (`Λᴴ Λ = 1`);
(ii) **Right-triviality (Eqs. (36), (40)–(41))**: for `d₁ ≤ d₂`, `diagEmbed` depends ONLY on the
     first `d₁` diagonal phases (`i.1 < d₁`), and every `lambdaGate m n θ φ` with `d₁ ≤ m.1` and
     `d₁ ≤ n.1` (`m ≠ n`) fixes `diagEmbed` from the left (`lambdaGate m n θ φ * diagEmbed = diagEmbed`);
(iii) **Exact parameter count (Eqs. (41)–(42))**: for all `d₁ ≤ d₂`,
      `d₁ + ∑ m : Fin d₁, 2 * (d₂ - m.1 - 1) = 2 * d₁ * d₂ - d₁ ^ 2`;
      for a single qudit perceptron (`d₁ = d, d₂ = d²`), this equals `d² * (2 * d - 1)`, which is
      strictly `< d⁴ / 2` for every `d ≥ 4` (p. 4);
(iv) **Exact reachability for `Iso(ℂ¹, ℂ²)` (`d₁ = 1, d₂ = 2`)**: every unit vector `v : Fin 2 → ℂ`
     with `‖v 0‖² + ‖v 1‖² = 1` is equal to the column of `isoCP21 l00 l01 l10` for some
     `l00, l10 : ℝ` and `l01 ∈ [0, π/2]`;
(v) **Singular-angle non-injectivity erratum (`e001`, Abstract / pp. 2, 4)**:
    at the boundary angles `l01 = 0` and `l01 = π/2`, distinct parameter triples in
    `[0, 2π) × [0, π/2] × [0, 2π)` map to the exact same isometry:
    `isoCP21 0 0 0 = isoCP21 0 0 π` and `isoCP21 0 (π/2) π = isoCP21 π (π/2) 0`. -/
theorem eq6_eq42_composite_isometry_count_reachability_and_erratum :
    (∀ {d₂ : ℕ} (m n : Fin d₂) (θ φ : ℝ), m ≠ n →
      (lambdaGate m n θ φ)ᴴ * lambdaGate m n θ φ = 1) ∧
    (∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (p₁ p₂ : Fin d₂ → ℝ),
      (∀ i : Fin d₂, i.1 < d₁ → p₁ i = p₂ i) →
      diagEmbed h p₁ = diagEmbed h p₂) ∧
    (∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (p : Fin d₂ → ℝ) (m n : Fin d₂) (θ φ : ℝ),
      m ≠ n → d₁ ≤ m.1 → d₁ ≤ n.1 →
      lambdaGate m n θ φ * diagEmbed h p = diagEmbed h p) ∧
    (∀ d₁ d₂ : ℕ, d₁ ≤ d₂ →
      d₁ + ∑ m : Fin d₁, 2 * (d₂ - m.1 - 1) = 2 * d₁ * d₂ - d₁ ^ 2) ∧
    (∀ d : ℕ, 2 * d * (d ^ 2) - d ^ 2 = d ^ 2 * (2 * d - 1) ∧
      (4 ≤ d → 2 * (d ^ 2 * (2 * d - 1)) < d ^ 4)) ∧
    (∀ v : Fin 2 → ℂ, ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 →
      ∃ l00 l01 l10 : ℝ, 0 ≤ l01 ∧ l01 ≤ Real.pi / 2 ∧
        ∀ i : Fin 2, isoCP21 l00 l01 l10 i 0 = v i) ∧
    (isoCP21 0 0 0 = isoCP21 0 0 Real.pi ∧
     isoCP21 0 (Real.pi / 2) Real.pi = isoCP21 Real.pi (Real.pi / 2) 0) := by
  have hunit : ∀ {d₂ : ℕ} (m n : Fin d₂) (θ φ : ℝ), m ≠ n →
      (lambdaGate m n θ φ)ᴴ * lambdaGate m n θ φ = 1 := by
    intro d₂ m n θ φ hmn
    have hcs : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hexp : (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lambdaGate, Matrix.of_apply,
      Matrix.one_apply, Complex.star_def]
    by_cases hi_m : i = m
    · subst hi_m
      have hsum : ∑ k : Fin d₂, (starRingEnd ℂ)
            (if k = i ∧ i = i then ↑(Real.cos θ)
             else if k = i ∧ i = n then ↑(Real.sin θ)
             else if k = n ∧ i = i then -Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)
             else if k = n ∧ i = n then Complex.exp (Complex.I * ↑φ) * ↑(Real.cos θ)
             else if k = i then 1 else 0) *
            (if k = i ∧ j = i then ↑(Real.cos θ)
             else if k = i ∧ j = n then ↑(Real.sin θ)
             else if k = n ∧ j = i then -Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)
             else if k = n ∧ j = n then Complex.exp (Complex.I * ↑φ) * ↑(Real.cos θ)
             else if k = j then 1 else 0) =
          (starRingEnd ℂ) (↑(Real.cos θ)) *
            (if j = i then ↑(Real.cos θ) else if j = n then ↑(Real.sin θ) else if i = j then 1 else 0) +
          (starRingEnd ℂ) (-Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)) *
            (if j = i then -Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)
             else if j = n then Complex.exp (Complex.I * ↑φ) * ↑(Real.cos θ)
             else if n = j then 1 else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, n} : Finset (Fin d₂)))]
        · rw [Finset.sum_pair hmn]
          simp [hmn, Ne.symm hmn]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hk.1, hk.2]
      rw [hsum]
      by_cases hj_i : j = i
      · subst hj_i
        simp only [↓reduceIte, map_neg, map_mul, Complex.conj_ofReal]
        linear_combination hcs + (((Real.sin θ : ℝ) : ℂ) ^ 2) * hexp
      · by_cases hj_n : j = n
        · subst hj_n
          simp only [hj_i, Ne.symm hj_i, ↓reduceIte, map_neg, map_mul, Complex.conj_ofReal]
          linear_combination -(((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) * hexp
        · simp [hj_i, Ne.symm hj_i, hj_n, Ne.symm hj_n]
    · by_cases hi_n : i = n
      · subst hi_n
        have hsum : ∑ k : Fin d₂, (starRingEnd ℂ)
              (if k = m ∧ i = m then ↑(Real.cos θ)
               else if k = m ∧ i = i then ↑(Real.sin θ)
               else if k = i ∧ i = m then -Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)
               else if k = i ∧ i = i then Complex.exp (Complex.I * ↑φ) * ↑(Real.cos θ)
               else if k = i then 1 else 0) *
              (if k = m ∧ j = m then ↑(Real.cos θ)
               else if k = m ∧ j = i then ↑(Real.sin θ)
               else if k = i ∧ j = m then -Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)
               else if k = i ∧ j = i then Complex.exp (Complex.I * ↑φ) * ↑(Real.cos θ)
               else if k = j then 1 else 0) =
            (starRingEnd ℂ) (↑(Real.sin θ)) *
              (if j = m then ↑(Real.cos θ) else if j = i then ↑(Real.sin θ) else if m = j then 1 else 0) +
            (starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ) * ↑(Real.cos θ)) *
              (if j = m then -Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)
               else if j = i then Complex.exp (Complex.I * ↑φ) * ↑(Real.cos θ)
               else if i = j then 1 else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({m, i} : Finset (Fin d₂)))]
          · rw [Finset.sum_pair hmn]
            simp [hmn, Ne.symm hmn]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [hk.1, hk.2]
        rw [hsum]
        by_cases hj_m : j = m
        · subst hj_m
          simp only [↓reduceIte, hi_m, map_mul, Complex.conj_ofReal]
          linear_combination -(((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) * hexp
        · by_cases hj_i : j = i
          · subst hj_i
            simp only [hj_m, ↓reduceIte, map_mul, Complex.conj_ofReal]
            linear_combination hcs + (((Real.cos θ : ℝ) : ℂ) ^ 2) * hexp
          · simp [hj_m, Ne.symm hj_m, hj_i, Ne.symm hj_i]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp [hi_m, hi_n]
          · simp [hij, hi_m, hi_n]
        · intro k _ hki
          simp [hi_m, hi_n, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdiag_dep : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (p₁ p₂ : Fin d₂ → ℝ),
      (∀ i : Fin d₂, i.1 < d₁ → p₁ i = p₂ i) → diagEmbed h p₁ = diagEmbed h p₂ := by
    intro d₁ d₂ h p₁ p₂ hp
    ext i k
    unfold diagEmbed
    simp only [Matrix.of_apply]
    split_ifs with hik
    · rw [hp i (hik ▸ k.2)]
    · rfl
  have htriv : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (p : Fin d₂ → ℝ) (m n : Fin d₂) (θ φ : ℝ),
      m ≠ n → d₁ ≤ m.1 → d₁ ≤ n.1 →
      lambdaGate m n θ φ * diagEmbed h p = diagEmbed h p := by
    intro d₁ d₂ h p m n θ φ hmn hm hn
    ext i k
    simp only [Matrix.mul_apply, lambdaGate, diagEmbed, Matrix.of_apply]
    have hk_ne_m : (⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ : Fin d₂) ≠ m := fun heq => by
      have : k.1 = m.1 := congrArg Fin.val heq; omega
    have hk_ne_n : (⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ : Fin d₂) ≠ n := fun heq => by
      have : k.1 = n.1 := congrArg Fin.val heq; omega
    rw [Finset.sum_eq_single (⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ : Fin d₂)]
    · simp only [↓reduceIte, hk_ne_m, hk_ne_n, and_false]
      by_cases hik : i.1 = k.1
      · have hieq : i = ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ := Fin.ext hik
        rw [hieq]; simp
      · have hine : i ≠ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ := fun heq => hik (congrArg Fin.val heq)
        simp [hik, hine]
    · intro r _ hr
      have hrk : r.1 ≠ k.1 := fun heq => hr (Fin.ext heq)
      simp [hrk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcount : ∀ d₁ d₂ : ℕ, d₁ ≤ d₂ →
      d₁ + ∑ m : Fin d₁, 2 * (d₂ - m.1 - 1) = 2 * d₁ * d₂ - d₁ ^ 2 := by
    intro d₁ d₂ hle
    induction d₁ with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih (Nat.le_of_succ_le hle)
      have hcast : ∀ m : Fin k, (m.castSucc : Fin (k + 1)).1 = m.1 := fun _ => rfl
      simp_rw [hcast]
      have hlast : (Fin.last k).1 = k := rfl
      rw [hlast]
      have hk0 : k ≤ d₂ := by omega
      have hk1 : 1 ≤ d₂ - k := by omega
      have hsq_le : k ^ 2 ≤ 2 * k * d₂ := by nlinarith
      have hsq_le' : (k + 1) ^ 2 ≤ 2 * (k + 1) * d₂ := by nlinarith
      zify [hk0, hk1, hle, hsq_le, hsq_le'] at hih ⊢
      linarith
  have hperc : ∀ d : ℕ, 2 * d * (d ^ 2) - d ^ 2 = d ^ 2 * (2 * d - 1) ∧
      (4 ≤ d → 2 * (d ^ 2 * (2 * d - 1)) < d ^ 4) := by
    intro d
    constructor
    · cases d with
      | zero => simp
      | succ k =>
        zify [(show 1 ≤ 2 * (k + 1) by omega),
              (show (k + 1) ^ 2 ≤ 2 * (k + 1) * (k + 1) ^ 2 by nlinarith)]
        ring
    · intro hd
      have h1 : 1 ≤ 2 * d := by omega
      zify [h1] at hd ⊢
      have hdiff : (0 : ℤ) < (d : ℤ) ^ 2 * ((d : ℤ) * ((d : ℤ) - 4) + 2) := by
        have hpos1 : (0 : ℤ) < (d : ℤ) ^ 2 := by nlinarith
        have hpos2 : (0 : ℤ) < (d : ℤ) * ((d : ℤ) - 4) + 2 := by nlinarith
        exact mul_pos hpos1 hpos2
      linarith
  have hreach : ∀ v : Fin 2 → ℂ, ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 →
      ∃ l00 l01 l10 : ℝ, 0 ≤ l01 ∧ l01 ≤ Real.pi / 2 ∧
        ∀ i : Fin 2, isoCP21 l00 l01 l10 i 0 = v i := by
    intro v hv
    set r0 := ‖v 0‖
    set r1 := ‖v 1‖
    have hr0_nn : 0 ≤ r0 := norm_nonneg _
    have hr1_nn : 0 ≤ r1 := norm_nonneg _
    have hr0_le1 : r0 ≤ 1 := by nlinarith
    set l01 := Real.arccos r0
    have hl01_lo : 0 ≤ l01 := Real.arccos_nonneg r0
    have hl01_hi : l01 ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr0_nn
    have hcos : Real.cos l01 = r0 := Real.cos_arccos (by linarith) hr0_le1
    have hsin : Real.sin l01 = r1 := by
      have hsin_nn : 0 ≤ Real.sin l01 :=
        Real.sin_nonneg_of_nonneg_of_le_pi hl01_lo (by linarith [Real.pi_pos])
      have hsq : Real.sin l01 ^ 2 = r1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq l01
        nlinarith [hcos, hv]
      nlinarith
    set l00 := Complex.arg (v 0)
    set l10 := Complex.arg (-v 1) - l00
    refine ⟨l00, l01, l10, hl01_lo, hl01_hi, ?_⟩
    intro i
    have hv0 : Complex.exp (Complex.I * (l00 : ℂ)) * (r0 : ℂ) = v 0 := by
      rw [mul_comm, mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I (v 0)
    have hv1 : -Complex.exp (Complex.I * ((l00 + l10 : ℝ) : ℂ)) * (r1 : ℂ) = v 1 := by
      have hsum : l00 + l10 = Complex.arg (-v 1) := by ring
      rw [hsum]
      have hnorm : ‖-v 1‖ = r1 := norm_neg (v 1)
      have hpolar := Complex.norm_mul_exp_arg_mul_I (-v 1)
      rw [hnorm] at hpolar
      calc -Complex.exp (Complex.I * (Complex.arg (-v 1) : ℂ)) * (r1 : ℂ)
          = -((r1 : ℂ) * Complex.exp ((Complex.arg (-v 1) : ℂ) * Complex.I)) := by
              rw [mul_comm Complex.I]; ring
        _ = -(-v 1) := by rw [hpolar]
        _ = v 1 := neg_neg _
    fin_cases i
    · simp only [isoCP21, lambdaGate, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Fin.zero_eta, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        mul_zero, add_zero, hcos]
      rw [mul_comm]; exact hv0
    · simp only [isoCP21, lambdaGate, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Fin.mk_one, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        mul_zero, add_zero, hsin]
      calc -Complex.exp (Complex.I * (l10 : ℂ)) * (r1 : ℂ) * Complex.exp (Complex.I * (l00 : ℂ))
          = -(Complex.exp (Complex.I * (l00 : ℂ)) * Complex.exp (Complex.I * (l10 : ℂ))) * (r1 : ℂ) := by ring
        _ = -Complex.exp (Complex.I * ((l00 + l10 : ℝ) : ℂ)) * (r1 : ℂ) := by
            rw [← Complex.exp_add]; push_cast; congr 3; ring
        _ = v 1 := hv1
  have he001 : isoCP21 0 0 0 = isoCP21 0 0 Real.pi ∧
      isoCP21 0 (Real.pi / 2) Real.pi = isoCP21 Real.pi (Real.pi / 2) 0 := by
    constructor
    · ext i k
      fin_cases i; fin_cases k
      · simp [isoCP21, lambdaGate, Matrix.mul_apply]
      · fin_cases k; simp [isoCP21, lambdaGate, Matrix.mul_apply]
    · ext i k
      fin_cases i; fin_cases k
      · simp [isoCP21, lambdaGate, Matrix.mul_apply, Real.cos_pi_div_two]
      · fin_cases k
        simp [isoCP21, lambdaGate, Matrix.mul_apply, Real.sin_pi_div_two]
  exact ⟨hunit, hdiag_dep, htriv, hcount, hperc, hreach, he001⟩

/-! ## Section 3: Minimal Extended Perceptron Universality vs Ordinary Bottleneck (§2.2, Eqs. (15), (43)–(49)) -/

/-- Stinespring isometry `V : (Fin d₂ × (Fin d₂ × Fin d₁)) × Fin d₁` realizing an arbitrary
channel with `d₁ d₂` Kraus operators `K : Fin d₂ × Fin d₁ → Matrix (Fin d₂) (Fin d₁) ℂ`
(minimal extended perceptron with `d_A = d₂`, Eqs. (43)–(49)). -/
def extPerceptronIso {d₁ d₂ : ℕ}
    (K : Fin d₂ × Fin d₁ → Matrix (Fin d₂) (Fin d₁) ℂ) :
    Matrix (Fin d₂ × (Fin d₂ × Fin d₁)) (Fin d₁) ℂ :=
  Matrix.of fun p x => K p.2 p.1 x

/-- Unnormalized Choi matrix `C(K) = ∑_{e : ε} |vec(K_e)⟩⟨vec(K_e)|` of a Kraus family
`K : ε → Matrix (Fin d₂) (Fin d₁) ℂ` on `Fin d₂ × Fin d₁`. -/
def choiMat {d₁ d₂ : ℕ} {ε : Type*} [Fintype ε]
    (K : ε → Matrix (Fin d₂) (Fin d₁) ℂ) :
    Matrix (Fin d₂ × Fin d₁) (Fin d₂ × Fin d₁) ℂ :=
  ∑ e : ε, Matrix.of fun p q => K e p.1 p.2 * star (K e q.1 q.2)

/-- **Minimal Extended Perceptron Channel Universality vs Ordinary Bottleneck (§2.2, Eqs. (15), (43)–(49))**:
(i) **Extended perceptron universality (`d_A = d₂`, Eqs. (43)–(49))**: for ANY CPTP channel
    `ℰ(ρ) = ∑_{e : Fin d₂ × Fin d₁} K e * ρ * (K e)ᴴ` with `∑ e, (K e)ᴴ * K e = 1` (covering
    every CPTP map `M_{d₁}(ℂ) → M_{d₂}(ℂ)` since maximal Kraus rank is `d₁ d₂`), the single
    extended-perceptron matrix `V = extPerceptronIso K` is an exact isometry (`Vᴴ V = 1`) and
    realizes `ℰ` exactly: `trRight (V * ρ * Vᴴ) = ∑ e, K e * ρ * (K e)ᴴ`;
(ii) **Ordinary single-perceptron Kraus-rank bottleneck**: for any `d₁ ≥ 1, d₂ ≥ 2` and any
     single ordinary perceptron `V : Matrix (Fin d₂ × Fin d₁) (Fin d₁) ℂ` (environment dimension
     `d₁`, hence `d₁` Kraus operators `K_e = isoKraus V e`), its Choi matrix `choiMat (isoKraus V)`
     has matrix rank `≤ d₁`, whereas the completely depolarizing channel has full-rank Choi matrix
     `(1 / (d₂ : ℂ)) • 1` of rank `d₂ * d₁ > d₁` — proving NO single ordinary perceptron can
     realize the completely depolarizing channel (whereas the minimal extended perceptron can);
(iii) **Eq. (15) 1-1-1 Stinespring non-factorizability**: the 3-qubit dephasing Stinespring
      isometry with Kraus blocks `K (0, 0) = (1/√2) I₂`, `K (0, 1) = K (1, 0) = 0`,
      `K (1, 1) = (1/√2) Z` satisfies `∑ Kᴴ K = 1`, yet there exist NO matrices
      `A, B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ` with `∀ i j, B j * A i = K (j, i)`. -/
theorem eq15_eq49_extended_universality_vs_bottleneck :
    (∀ {d₁ d₂ : ℕ} (K : Fin d₂ × Fin d₁ → Matrix (Fin d₂) (Fin d₁) ℂ),
      (∑ e, (K e)ᴴ * K e = 1) →
      (extPerceptronIso K)ᴴ * extPerceptronIso K = 1 ∧
      ∀ ρ : Matrix (Fin d₁) (Fin d₁) ℂ,
        trRight (extPerceptronIso K * ρ * (extPerceptronIso K)ᴴ) =
          ∑ e, K e * ρ * (K e)ᴴ) ∧
    (∀ (d₁ d₂ : ℕ) (_hd₁ : 1 ≤ d₁) (_hd₂ : 2 ≤ d₂)
      (V : Matrix (Fin d₂ × Fin d₁) (Fin d₁) ℂ),
      (choiMat (isoKraus V)).rank ≤ d₁ ∧
      choiMat (isoKraus V) ≠ ((1 / (d₂ : ℂ)) • (1 : Matrix (Fin d₂ × Fin d₁) (Fin d₂ × Fin d₁) ℂ))) ∧
    (let K : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun p =>
      if p = (0, 0) then ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      else if p = (1, 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 0; 0, -1]
      else 0
     (∑ p : Fin 2 × Fin 2, (K p)ᴴ * K p = 1) ∧
     ¬ ∃ (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ), ∀ i j : Fin 2, B j * A i = K (j, i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d₂ K hK
    have hiso : (extPerceptronIso K)ᴴ * extPerceptronIso K = 1 := by
      ext x₁ x₂
      have h := congrFun (congrFun hK x₁) x₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        extPerceptronIso, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type] at h ⊢
      calc ∑ y : Fin d₂, ∑ a : Fin d₂, ∑ b : Fin d₁, star (K (a, b) y x₁) * K (a, b) y x₂
          = ∑ a : Fin d₂, ∑ y : Fin d₂, ∑ b : Fin d₁, star (K (a, b) y x₁) * K (a, b) y x₂ :=
              Finset.sum_comm
        _ = ∑ a : Fin d₂, ∑ b : Fin d₁, ∑ y : Fin d₂, star (K (a, b) y x₁) * K (a, b) y x₂ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = if x₁ = x₂ then 1 else 0 := h
    have hchan : ∀ ρ : Matrix (Fin d₁) (Fin d₁) ℂ,
        trRight (extPerceptronIso K * ρ * (extPerceptronIso K)ᴴ) = ∑ e, K e * ρ * (K e)ᴴ := by
      intro ρ
      ext y₁ y₂
      simp [trRight, extPerceptronIso, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.sum_apply]
    exact ⟨hiso, hchan⟩
  · intro d₁ d₂ _ _ V
    -- Factor choiMat (isoKraus V) = W * Wᴴ where W : Matrix (Fin d₂ × Fin d₁) (Fin d₁) ℂ
    let W : Matrix (Fin d₂ × Fin d₁) (Fin d₁) ℂ := Matrix.of fun p e => isoKraus V e p.1 p.2
    have hfac : choiMat (isoKraus V) = W * Wᴴ := by
      ext p q
      simp [choiMat, W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
    have hrank_width : ∀ (M : Matrix (Fin d₂ × Fin d₁) (Fin d₁) ℂ), M.rank ≤ d₁ := fun M => by
      calc M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := rfl
        _ ≤ Module.finrank ℂ (Fin d₁ → ℂ) := LinearMap.finrank_range_le M.mulVecLin
        _ = d₁ := by simp
    have hrank_le : (choiMat (isoKraus V)).rank ≤ d₁ := by
      rw [hfac]
      exact le_trans (Matrix.rank_mul_le_left W Wᴴ) (hrank_width W)
    refine ⟨hrank_le, ?_⟩
    intro heq
    have hd2_ne : (d₂ : ℂ) ≠ 0 := by exact_mod_cast (by omega : d₂ ≠ 0)
    have h1eq : ((d₂ : ℂ) • W) * Wᴴ = (1 : Matrix (Fin d₂ × Fin d₁) (Fin d₂ × Fin d₁) ℂ) := by
      rw [Matrix.smul_mul, ← hfac, heq, smul_smul, mul_one_div_cancel hd2_ne, one_smul]
    have hrank_one : (1 : Matrix (Fin d₂ × Fin d₁) (Fin d₂ × Fin d₁) ℂ).rank = d₂ * d₁ := by
      rw [Matrix.rank_one]
      simp [Fintype.card_prod]
    have hbound : d₂ * d₁ ≤ d₁ := by
      rw [← hrank_one, ← h1eq]
      exact le_trans (Matrix.rank_mul_le_left _ _) (hrank_width _)
    nlinarith
  · dsimp only
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsq2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    have hcompl : ∑ p : Fin 2 × Fin 2,
        (if p = (0, 0) then ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
         else if p = (1, 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 0; 0, -1]
         else 0)ᴴ *
        (if p = (0, 0) then ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
         else if p = (1, 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 0; 0, -1]
         else 0) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
        (field_simp [hsq2_ne]; linear_combination -hsq2)
    refine ⟨hcompl, ?_⟩
    rintro ⟨A, B, hAB⟩
    have h00 := hAB 0 0
    have h01 := hAB 1 0
    have h11 := hAB 1 1
    simp only [Fin.isValue, ↓reduceIte, Prod.mk.injEq, Fin.reduceEq, and_false, and_true] at h00 h01 h11
    -- From B 0 * A 0 = (1/√2) • 1, B 0 has right inverse √2 • A 0, hence left inverse too (finite square matrix)
    have hBA_inv : B 0 * (((Real.sqrt 2 : ℝ) : ℂ) • A 0) = 1 := by
      rw [Matrix.mul_smul, h00, smul_smul]
      have hcoef : ((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [hsq2_ne]
      rw [hcoef, one_smul]
    have hAB_inv : (((Real.sqrt 2 : ℝ) : ℂ) • A 0) * B 0 = 1 :=
      mul_eq_one_comm.mp hBA_inv
    have hA1_zero : A 1 = 0 := by
      calc A 1 = 1 * A 1 := (Matrix.one_mul _).symm
        _ = ((((Real.sqrt 2 : ℝ) : ℂ) • A 0) * B 0) * A 1 := by rw [hAB_inv]
        _ = (((Real.sqrt 2 : ℝ) : ℂ) • A 0) * (B 0 * A 1) := by rw [Matrix.mul_assoc]
        _ = (((Real.sqrt 2 : ℝ) : ℂ) • A 0) * 0 := by rw [h01]
        _ = 0 := Matrix.mul_zero _
    rw [hA1_zero, Matrix.mul_zero] at h11
    have h00_entry := congrFun (congrFun h11 0) 0
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_one] at h00_entry
    exact one_div_ne_zero hsq2_ne h00_entry.symm

end QatlibQuantumMachineLearning.Papers.ExtDQNN25
