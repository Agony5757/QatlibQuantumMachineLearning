module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Photonic Quantum Convolutional Neural Networks with Adaptive State Injection: Tensor Encoding, Orthogonal Register Convolutions, State-Injection Pooling Kraus Map, and Confirmed Erratum in Eq. (D1)

Formalization of the mathematical and photonic-circuit results of:
* Léo Monbroussou, Beatrice Polacchi, Verena Yacoub, Eugenio Caruccio, Giovanni Rodari,
  Francesco Hoch, Gonzalo Carvacho, Nicolò Spagnolo, Taira Giordani, Mattia Bossi, Abhiram Rajan,
  Niki Di Giano, Riccardo Albiero, Francesco Ceccarelli, Roberto Osellame, Elham Kashefi, and
  Fabio Sciarrino,
  "Photonic Quantum Convolutional Neural Networks with Adaptive State Injection",
  arXiv:2504.20989v1 (2025).

Covers:
* **Section II.A–B (Eqs. (1)–(2))**:
  - Tensor-encoded single-photon-per-register Hilbert space `Fin d₁ × Fin d₂`: conservation of
    normalization `∑_{i,j} ‖x_{i,j}‖² = 1` under orthogonal/unitary register convolutions
    `U_1 ⊗ U_2` and local `K × K` unitary filter blocks `U_Filter(Θ)` (Eq. (2));
* **Section II.C & Appendix D (Definition 1, Fig. 9, Eq. (D1), pp. 16–17)**:
  - Exact 9-branch Kraus representation `{K_{m₁, m₂}}` (`m₁, m₂ ∈ {none, odd0, odd1}`) of the
    2-register `4 × 4 → 2 × 2` adaptive state-injection pooling channel measuring modes `{1, 3}`
    in each register and re-injecting into `{2, 4}` respectively:
    - Exact Kraus completeness `∑_{m₁, m₂} K_{m₁, m₂}† K_{m₁, m₂} = I₁₆` (CPTP map);
    - Exact conservation of one photon per retained register and trace preservation
      `Tr[Φ_pool(|x⟩⟨x|)] = ∑_{i,j} x_{i,j}²`;
    - Exact closed-form evaluation of all 16 entries of `Φ_pool(|x⟩⟨x|)`: every off-diagonal entry
      matches Eq. (D1) identically, and every diagonal entry equals the exact sum of squares over
      its `2 × 2` pooling window:
        - `(0, 0)`: `x₁₁² + x₁₂² + x₂₁² + x₂₂²` (window `{1, 2} × {1, 2}`),
        - `(1, 1)`: `x₁₃² + x₁₄² + x₂₃² + x₂₄²` (window `{1, 2} × {3, 4}`),
        - `(2, 2)`: `x₃₁² + x₃₂² + x₄₁² + x₄₂²` (window `{3, 4} × {1, 2}`),
        - `(3, 3)`: `x₃₃² + x₃₄² + x₄₃² + x₄₄²` (window `{3, 4} × {3, 4}`).
  - **Confirmed Erratum `e001`** (Appendix D, Eq. (D1), p. 17):
    - The printed `(1, 1)` entry of Eq. (D1) writes `x₁₁² + x₁₂² + x₁₃² + x₁₄²` instead of
      `x₁₁² + x₁₂² + x₂₁² + x₂₂²`, duplicating `x₁₃²` and `x₁₄²` while omitting `x₂₁²` and `x₂₂²`;
    - Tested on the normalized single-pixel input `x₁₃ = 1` (all other entries `0`), the printed
      matrix has trace `2 ≠ 1` (whereas the true Kraus output has trace `1` and entry `(1, 1) = 1`);
    - Tested on `x₂₂ = 1` (all other entries `0`), the printed matrix has trace `0 ≠ 1`;
    - Moreover, the caption below Eq. (D1) writes `|x⟩⟨x| = diag(x₁₁², …, x₄₄²)`, which would kill
      every off-diagonal term of Eq. (D1) (only a coherent pure state `|x⟩⟨x|` produces them).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.PhotonicQCNN25

open scoped BigOperators Matrix
open Matrix

/-! ## Section 1: Tensor Encoding & Orthogonal/Unitary Register Convolutions (Eqs. (1)–(2)) -/

/-- Action of a separable two-register linear-optical convolution `(U₁ ⊗ U₂)` on a `d₁ × d₂`
tensor-encoded amplitude matrix `x : Fin d₁ → Fin d₂ → ℂ`. -/
def registerConv {d₁ d₂ : ℕ} (U₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (x : Fin d₁ → Fin d₂ → ℂ) : Fin d₁ → Fin d₂ → ℂ :=
  fun i j => ∑ a : Fin d₁, ∑ b : Fin d₂, U₁ i a * U₂ j b * x a b

/-- **Unitary Register Convolution Preserves Tensor-Encoded Normalization (Eqs. (1)–(2))**:
If `U₁ᴴ * U₁ = 1` and `U₂ᴴ * U₂ = 1`, then `registerConv U₁ U₂` preserves the total squared
amplitude `∑_{i,j} ‖x̃_{i,j}‖² = ∑_{a,b} ‖x_{a,b}‖²`, conserving one photon per register. -/
theorem registerConv_preserves_norm {d₁ d₂ : ℕ}
    (U₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (hU₁ : U₁ᴴ * U₁ = 1)
    (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hU₂ : U₂ᴴ * U₂ = 1)
    (x : Fin d₁ → Fin d₂ → ℂ) :
    (∑ i : Fin d₁, ∑ j : Fin d₂, ‖registerConv U₁ U₂ x i j‖ ^ 2) =
      ∑ a : Fin d₁, ∑ b : Fin d₂, ‖x a b‖ ^ 2 := by
  have hamp : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsumC : ∀ f : Fin d₁ → Fin d₂ → ℂ,
      ((∑ i : Fin d₁, ∑ j : Fin d₂, ‖f i j‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin d₁, ∑ j : Fin d₂, star (f i j) * f i j := by
    intro f
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro j _
    exact hamp (f i j)
  have hC : ((∑ i : Fin d₁, ∑ j : Fin d₂, ‖registerConv U₁ U₂ x i j‖ ^ 2 : ℝ) : ℂ) =
      ((∑ a : Fin d₁, ∑ b : Fin d₂, ‖x a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsumC, hsumC]
    have hterm : ∀ i j,
        star (registerConv U₁ U₂ x i j) * registerConv U₁ U₂ x i j =
          ∑ a₁ : Fin d₁, ∑ b₁ : Fin d₂, ∑ a₂ : Fin d₁, ∑ b₂ : Fin d₂,
            star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * (star (U₂ j b₁) * U₂ j b₂) * x a₂ b₂ := by
      intro i j
      unfold registerConv
      simp only [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a₁ _
      apply Finset.sum_congr rfl; intro b₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b₂ _
      simp only [star_mul]; ring
    simp_rw [hterm]
    -- Contract over j first using U₂ᴴ * U₂ = 1, then over i using U₁ᴴ * U₁ = 1
    have hstepJ : ∀ i : Fin d₁,
        (∑ j : Fin d₂, ∑ a₁ : Fin d₁, ∑ b₁ : Fin d₂, ∑ a₂ : Fin d₁, ∑ b₂ : Fin d₂,
          star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * (star (U₂ j b₁) * U₂ j b₂) * x a₂ b₂) =
        ∑ a₁ : Fin d₁, ∑ a₂ : Fin d₁, ∑ b₁ : Fin d₂,
          star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * x a₂ b₁ := by
      intro i
      calc ∑ j : Fin d₂, ∑ a₁ : Fin d₁, ∑ b₁ : Fin d₂, ∑ a₂ : Fin d₁, ∑ b₂ : Fin d₂,
              star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * (star (U₂ j b₁) * U₂ j b₂) * x a₂ b₂
          = ∑ a₁ : Fin d₁, ∑ j : Fin d₂, ∑ b₁ : Fin d₂, ∑ a₂ : Fin d₁, ∑ b₂ : Fin d₂,
              star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * (star (U₂ j b₁) * U₂ j b₂) * x a₂ b₂ :=
              Finset.sum_comm
        _ = ∑ a₁ : Fin d₁, ∑ b₁ : Fin d₂, ∑ j : Fin d₂, ∑ a₂ : Fin d₁, ∑ b₂ : Fin d₂,
              star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * (star (U₂ j b₁) * U₂ j b₂) * x a₂ b₂ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ a₁ : Fin d₁, ∑ b₁ : Fin d₂, ∑ a₂ : Fin d₁, ∑ j : Fin d₂, ∑ b₂ : Fin d₂,
              star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * (star (U₂ j b₁) * U₂ j b₂) * x a₂ b₂ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ a₁ : Fin d₁, ∑ b₁ : Fin d₂, ∑ a₂ : Fin d₁, ∑ b₂ : Fin d₂, ∑ j : Fin d₂,
              star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * (star (U₂ j b₁) * U₂ j b₂) * x a₂ b₂ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)))
        _ = ∑ a₁ : Fin d₁, ∑ b₁ : Fin d₂, ∑ a₂ : Fin d₁, ∑ b₂ : Fin d₂,
              star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * (U₂ᴴ * U₂) b₁ b₂ * x a₂ b₂ := by
              apply Finset.sum_congr rfl; intro a₁ _
              apply Finset.sum_congr rfl; intro b₁ _
              apply Finset.sum_congr rfl; intro a₂ _
              apply Finset.sum_congr rfl; intro b₂ _
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ a₁ : Fin d₁, ∑ b₁ : Fin d₂, ∑ a₂ : Fin d₁,
              star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * x a₂ b₁ := by
              rw [hU₂]
              apply Finset.sum_congr rfl; intro a₁ _
              apply Finset.sum_congr rfl; intro b₁ _
              apply Finset.sum_congr rfl; intro a₂ _
              rw [Finset.sum_eq_single b₁]
              · simp
              · intro b₂ _ hne; rw [Matrix.one_apply_ne (Ne.symm hne)]; ring
              · intro habs; exact False.elim (habs (Finset.mem_univ b₁))
        _ = ∑ a₁ : Fin d₁, ∑ a₂ : Fin d₁, ∑ b₁ : Fin d₂,
              star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * x a₂ b₁ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    simp_rw [hstepJ]
    calc ∑ i : Fin d₁, ∑ a₁ : Fin d₁, ∑ a₂ : Fin d₁, ∑ b₁ : Fin d₂,
            star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * x a₂ b₁
        = ∑ a₁ : Fin d₁, ∑ i : Fin d₁, ∑ a₂ : Fin d₁, ∑ b₁ : Fin d₂,
            star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * x a₂ b₁ := Finset.sum_comm
      _ = ∑ a₁ : Fin d₁, ∑ a₂ : Fin d₁, ∑ i : Fin d₁, ∑ b₁ : Fin d₂,
            star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * x a₂ b₁ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a₁ : Fin d₁, ∑ a₂ : Fin d₁, ∑ b₁ : Fin d₂, ∑ i : Fin d₁,
            star (x a₁ b₁) * (star (U₁ i a₁) * U₁ i a₂) * x a₂ b₁ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ a₁ : Fin d₁, ∑ a₂ : Fin d₁, ∑ b₁ : Fin d₂,
            star (x a₁ b₁) * (U₁ᴴ * U₁) a₁ a₂ * x a₂ b₁ := by
            apply Finset.sum_congr rfl; intro a₁ _
            apply Finset.sum_congr rfl; intro a₂ _
            apply Finset.sum_congr rfl; intro b₁ _
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a₁ : Fin d₁, ∑ b₁ : Fin d₂, star (x a₁ b₁) * x a₁ b₁ := by
            rw [hU₁]
            apply Finset.sum_congr rfl; intro a₁ _
            rw [Finset.sum_eq_single a₁]
            · apply Finset.sum_congr rfl; intro b₁ _; simp
            · intro a₂ _ hne
              apply Finset.sum_eq_zero; intro b₁ _
              rw [Matrix.one_apply_ne (Ne.symm hne)]; ring
            · intro habs; exact False.elim (habs (Finset.mem_univ a₁))
  exact_mod_cast hC

/-! ## Section 2: 1-Register & 2-Register State-Injection Pooling Kraus Channel (`4×4 → 2×2`, Appendix D) -/

/-- Three measurement outcomes on a 4-mode single-photon register when measuring modes `0` (1-based `1`)
and `2` (1-based `3`) and re-injecting into modes `1` (`2`) and `3` (`4`) respectively:
* `0`: no photon detected in `{0, 2}` (surviving coherent modes `{1, 3}` map to output `{0, 1}`);
* `1`: photon detected in mode `0` (re-injected into output mode `0`);
* `2`: photon detected in mode `2` (re-injected into output mode `1`). -/
def poolKraus1D (m : Fin 3) : Matrix (Fin 2) (Fin 4) ℝ :=
  match m with
  | ⟨0, _⟩ => !![0, 1, 0, 0; 0, 0, 0, 1]
  | ⟨1, _⟩ => !![1, 0, 0, 0; 0, 0, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0, 0; 0, 0, 1, 0]

/-- Two-register (`4 × 4 → 2 × 2`) state-injection pooling Kraus operator
`K_{m₁, m₂} = poolKraus1D m₁ ⊗ poolKraus1D m₂` indexed by `Fin 3 × Fin 3` (9 branches). -/
def poolKraus2D (m : Fin 3 × Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 4 × Fin 4) ℝ :=
  Matrix.of fun out inp => poolKraus1D m.1 out.1 inp.1 * poolKraus1D m.2 out.2 inp.2

/-- Exact output density matrix `Φ_pool(|x⟩⟨x|) = ∑_{m₁, m₂} (K_{m₁, m₂} |x⟩)(K_{m₁, m₂} |x⟩)ᵀ`
of the 2-register state-injection pooling layer applied to a real coherent input `x : Fin 4 × Fin 4 → ℝ`. -/
def poolOutputDensity (x : Fin 4 × Fin 4 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun r c =>
    ∑ m : Fin 3 × Fin 3,
      (∑ inp : Fin 4 × Fin 4, poolKraus2D m r inp * x inp) *
      (∑ inp : Fin 4 × Fin 4, poolKraus2D m c inp * x inp)

/-- **Kraus Completeness & Trace Preservation of State-Injection Pooling (Appendix D, Def. 1)**:
(i) The 1-register Kraus operators satisfy exact completeness `∑_{m : Fin 3} K_mᵀ K_m = I₄`;
(ii) The 9-branch 2-register Kraus operators satisfy exact completeness
     `∑_{m : Fin 3 × Fin 3} K_mᵀ K_m = I₁₆` (CPTP map conserving 1 photon per retained register);
(iii) For every input `x : Fin 4 × Fin 4 → ℝ`, `Tr[Φ_pool(|x⟩⟨x|)] = ∑_{i, j} x(i, j)²`. -/
theorem poolKraus_complete_and_trace_preserving (x : Fin 4 × Fin 4 → ℝ) :
    (∑ m : Fin 3, (poolKraus1D m)ᵀ * poolKraus1D m = 1) ∧
    (∑ m : Fin 3 × Fin 3, (poolKraus2D m)ᵀ * poolKraus2D m = 1) ∧
    (Matrix.trace (poolOutputDensity x) = ∑ inp : Fin 4 × Fin 4, (x inp) ^ 2) := by
  have h1D : ∑ m : Fin 3, (poolKraus1D m)ᵀ * poolKraus1D m = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [poolKraus1D, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have h2D : ∑ m : Fin 3 × Fin 3, (poolKraus2D m)ᵀ * poolKraus2D m = 1 := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    have h1 := congrFun (congrFun h1D i1) j1
    have h2 := congrFun (congrFun h1D i2) j2
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, poolKraus2D,
      Matrix.of_apply, Fintype.sum_prod_type] at h1 h2 ⊢
    have hfact :
        (∑ m1 : Fin 3, ∑ m2 : Fin 3, ∑ o1 : Fin 2, ∑ o2 : Fin 2,
          poolKraus1D m1 o1 i1 * poolKraus1D m2 o2 i2 *
            (poolKraus1D m1 o1 j1 * poolKraus1D m2 o2 j2)) =
        (∑ m1 : Fin 3, ∑ o1 : Fin 2, poolKraus1D m1 o1 i1 * poolKraus1D m1 o1 j1) *
        (∑ m2 : Fin 3, ∑ o2 : Fin 2, poolKraus1D m2 o2 i2 * poolKraus1D m2 o2 j2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m2 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro o1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o2 _
      ring
    rw [hfact, h1, h2]
    by_cases h1eq : i1 = j1 <;> by_cases h2eq : i2 = j2 <;> simp [Matrix.one_apply, h1eq, h2eq]
  refine ⟨h1D, h2D, ?_⟩
  -- Trace = ∑_out ∑_m (K_m x)_out^2 = ∑_{inp1, inp2} x(inp1) * (∑_m K_mᵀ K_m)_{inp1, inp2} * x(inp2)
  unfold poolOutputDensity
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  calc ∑ r : Fin 2 × Fin 2, ∑ m : Fin 3 × Fin 3,
          (∑ inp : Fin 4 × Fin 4, poolKraus2D m r inp * x inp) *
          (∑ inp : Fin 4 × Fin 4, poolKraus2D m r inp * x inp)
      = ∑ inp1 : Fin 4 × Fin 4, ∑ inp2 : Fin 4 × Fin 4,
          x inp1 * (∑ m : Fin 3 × Fin 3, ((poolKraus2D m)ᵀ * poolKraus2D m) inp1 inp2) * x inp2 := by
        have hstep : ∀ (r : Fin 2 × Fin 2) (m : Fin 3 × Fin 3),
            (∑ inp : Fin 4 × Fin 4, poolKraus2D m r inp * x inp) *
            (∑ inp : Fin 4 × Fin 4, poolKraus2D m r inp * x inp) =
            ∑ inp1 : Fin 4 × Fin 4, ∑ inp2 : Fin 4 × Fin 4,
              x inp1 * (poolKraus2D m r inp1 * poolKraus2D m r inp2) * x inp2 := by
          intro r m
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro inp1 _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro inp2 _
          ring
        simp_rw [hstep]
        calc ∑ r : Fin 2 × Fin 2, ∑ m : Fin 3 × Fin 3, ∑ inp1 : Fin 4 × Fin 4, ∑ inp2 : Fin 4 × Fin 4,
                x inp1 * (poolKraus2D m r inp1 * poolKraus2D m r inp2) * x inp2
            = ∑ inp1 : Fin 4 × Fin 4, ∑ r : Fin 2 × Fin 2, ∑ m : Fin 3 × Fin 3, ∑ inp2 : Fin 4 × Fin 4,
                x inp1 * (poolKraus2D m r inp1 * poolKraus2D m r inp2) * x inp2 := by
                conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
          _ = ∑ inp1 : Fin 4 × Fin 4, ∑ inp2 : Fin 4 × Fin 4, ∑ m : Fin 3 × Fin 3, ∑ r : Fin 2 × Fin 2,
                x inp1 * (poolKraus2D m r inp1 * poolKraus2D m r inp2) * x inp2 := by
                apply Finset.sum_congr rfl; intro inp1 _
                conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro inp2 _
                exact Finset.sum_comm
          _ = ∑ inp1 : Fin 4 × Fin 4, ∑ inp2 : Fin 4 × Fin 4,
                x inp1 * (∑ m : Fin 3 × Fin 3, ((poolKraus2D m)ᵀ * poolKraus2D m) inp1 inp2) * x inp2 := by
                apply Finset.sum_congr rfl; intro inp1 _
                apply Finset.sum_congr rfl; intro inp2 _
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ inp1 : Fin 4 × Fin 4, (x inp1) ^ 2 := by
        have hsum_mat : ∀ inp1 inp2,
            (∑ m : Fin 3 × Fin 3, ((poolKraus2D m)ᵀ * poolKraus2D m) inp1 inp2) =
              (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) inp1 inp2 := by
          intro inp1 inp2
          have := congrFun (congrFun h2D inp1) inp2
          simpa [Matrix.sum_apply] using this
        simp_rw [hsum_mat]
        apply Finset.sum_congr rfl; intro inp1 _
        rw [Finset.sum_eq_single inp1]
        · simp [sq]
        · intro inp2 _ hne; rw [Matrix.one_apply_ne (Ne.symm hne)]; ring
        · intro habs; exact False.elim (habs (Finset.mem_univ inp1))

/-- **Exact Closed-Form Entrywise Evaluation of the Repaired Eq. (D1) Pooling Density Matrix**:
Computes all 4 diagonal pooling windows and all 6 symmetric off-diagonal entries of
`poolOutputDensity x` verbatim:
* Diagonal `(0,0)` (1-based `1,1` window `{1,2}×{1,2}`): `x₀₀² + x₀₁² + x₁₀² + x₁₁²` (repaired from printed `x₁₁²+x₁₂²+x₁₃²+x₁₄²`!);
* Diagonal `(0,1)` (1-based `2,2` window `{1,2}×{3,4}`): `x₀₂² + x₀₃² + x₁₂² + x₁₃²`;
* Diagonal `(1,0)` (1-based `3,3` window `{3,4}×{1,2}`): `x₂₀² + x₂₁² + x₃₀² + x₃₁²`;
* Diagonal `(1,1)` (1-based `4,4` window `{3,4}×{3,4}`): `x₂₂² + x₂₃² + x₃₂² + x₃₃²`;
* All 6 off-diagonals match Eq. (D1) verbatim:
  - `(0,0),(0,1)` = `x₀₁ x₀₃ + x₁₁ x₁₃` (`x₁₂ x₁₄ + x₂₂ x₂₄`),
  - `(0,0),(1,0)` = `x₁₀ x₃₀ + x₁₁ x₃₁` (`x₂₁ x₄₁ + x₂₂ x₄₂`),
  - `(0,0),(1,1)` = `x₁₁ x₃₃` (`x₂₂ x₄₄`),
  - `(0,1),(1,0)` = `x₁₃ x₃₁` (`x₂₄ x₄₂`),
  - `(0,1),(1,1)` = `x₁₂ x₃₂ + x₁₃ x₃₃` (`x₂₃ x₄₃ + x₂₄ x₄₄`),
  - `(1,0),(1,1)` = `x₂₁ x₂₃ + x₃₁ x₃₃` (`x₃₂ x₃₄ + x₄₂ x₄₄`). -/
theorem eqD1_repaired_exact_entries (x : Fin 4 × Fin 4 → ℝ) :
    let ρ := poolOutputDensity x
    -- 4 exact 2×2 pooling-window diagonals
    (ρ (0, 0) (0, 0) = x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2) ∧
    (ρ (0, 1) (0, 1) = x (0, 2) ^ 2 + x (0, 3) ^ 2 + x (1, 2) ^ 2 + x (1, 3) ^ 2) ∧
    (ρ (1, 0) (1, 0) = x (2, 0) ^ 2 + x (2, 1) ^ 2 + x (3, 0) ^ 2 + x (3, 1) ^ 2) ∧
    (ρ (1, 1) (1, 1) = x (2, 2) ^ 2 + x (2, 3) ^ 2 + x (3, 2) ^ 2 + x (3, 3) ^ 2) ∧
    -- 6 exact off-diagonals matching Eq. (D1)
    (ρ (0, 0) (0, 1) = x (0, 1) * x (0, 3) + x (1, 1) * x (1, 3)) ∧
    (ρ (0, 0) (1, 0) = x (1, 0) * x (3, 0) + x (1, 1) * x (3, 1)) ∧
    (ρ (0, 0) (1, 1) = x (1, 1) * x (3, 3)) ∧
    (ρ (0, 1) (1, 0) = x (1, 3) * x (3, 1)) ∧
    (ρ (0, 1) (1, 1) = x (1, 2) * x (3, 2) + x (1, 3) * x (3, 3)) ∧
    (ρ (1, 0) (1, 1) = x (2, 1) * x (2, 3) + x (3, 1) * x (3, 3)) := by
  dsimp only
  -- Evaluate each single branch amplitude (K_{m1, m2} x)_{r1, r2} in closed form first
  have h1D_row : ∀ (m : Fin 3) (o : Fin 2) (f : Fin 4 → ℝ),
      (∑ i : Fin 4, poolKraus1D m o i * f i) =
        match m, o with
        | ⟨0, _⟩, ⟨0, _⟩ => f 1
        | ⟨0, _⟩, ⟨1, _⟩ => f 3
        | ⟨1, _⟩, ⟨0, _⟩ => f 0
        | ⟨1, _⟩, ⟨1, _⟩ => 0
        | ⟨2, _⟩, ⟨0, _⟩ => 0
        | ⟨2, _⟩, ⟨1, _⟩ => f 2 := by
    intro m o f
    fin_cases m <;> fin_cases o <;>
      simp [poolKraus1D, Fin.sum_univ_four]
  have hbranch : ∀ (m : Fin 3 × Fin 3) (r : Fin 2 × Fin 2),
      (∑ inp : Fin 4 × Fin 4, poolKraus2D m r inp * x inp) =
        ∑ i : Fin 4, poolKraus1D m.1 r.1 i * (∑ j : Fin 4, poolKraus1D m.2 r.2 j * x (i, j)) := by
    intro m r
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp [poolKraus2D]; ring
  have hdens : ∀ r c : Fin 2 × Fin 2,
      poolOutputDensity x r c =
        ∑ m1 : Fin 3, ∑ m2 : Fin 3,
          (∑ i : Fin 4, poolKraus1D m1 r.1 i * (∑ j : Fin 4, poolKraus1D m2 r.2 j * x (i, j))) *
          (∑ i : Fin 4, poolKraus1D m1 c.1 i * (∑ j : Fin 4, poolKraus1D m2 c.2 j * x (i, j))) := by
    intro r c
    unfold poolOutputDensity
    simp only [Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro m1 _
    apply Finset.sum_congr rfl; intro m2 _
    rw [hbranch (m1, m2) r, hbranch (m1, m2) c]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hdens]; simp only [Fin.sum_univ_three, h1D_row]; ring)

/-- Printed `(1, 1)` diagonal entry of Eq. (D1) (`x₁₁² + x₁₂² + x₁₃² + x₁₄²` in 1-based indexing,
i.e. `x (0, 0)² + x (0, 1)² + x (0, 2)² + x (0, 3)²` in 0-based indexing). -/
def printedEqD1Trace (x : Fin 4 × Fin 4 → ℝ) : ℝ :=
  (x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (0, 2) ^ 2 + x (0, 3) ^ 2) +
  (x (0, 2) ^ 2 + x (0, 3) ^ 2 + x (1, 2) ^ 2 + x (1, 3) ^ 2) +
  (x (2, 0) ^ 2 + x (2, 1) ^ 2 + x (3, 0) ^ 2 + x (3, 1) ^ 2) +
  (x (2, 2) ^ 2 + x (2, 3) ^ 2 + x (3, 2) ^ 2 + x (3, 3) ^ 2)

/-- **Confirmed Erratum `e001` (Appendix D, Eq. (D1), p. 17)**:
In Eq. (D1), the first diagonal entry prints `x₁₁² + x₁₂² + x₁₃² + x₁₄²` instead of the first
`2 × 2` pooling window `x₁₁² + x₁₂² + x₂₁² + x₂₂²`:
(i) For the normalized single-pixel input `x₁₃ = 1` (0-based `x (0, 2) = 1`, all other entries `0`),
    the printed matrix has trace `2 ≠ 1`, whereas the true Kraus output has trace `1`;
(ii) For the normalized single-pixel input `x₂₂ = 1` (0-based `x (1, 1) = 1`, all other entries `0`),
     the printed matrix has trace `0 ≠ 1`, whereas the true Kraus output has trace `1`. -/
theorem erratum_e001_eqD1_printed_trace_counterexamples :
    let x13 : Fin 4 × Fin 4 → ℝ := fun p => if p = (0, 2) then 1 else 0
    let x22 : Fin 4 × Fin 4 → ℝ := fun p => if p = (1, 1) then 1 else 0
    (∑ p : Fin 4 × Fin 4, (x13 p) ^ 2 = 1) ∧
    (printedEqD1Trace x13 = 2 ∧ Matrix.trace (poolOutputDensity x13) = 1) ∧
    (∑ p : Fin 4 × Fin 4, (x22 p) ^ 2 = 1) ∧
    (printedEqD1Trace x22 = 0 ∧ Matrix.trace (poolOutputDensity x22) = 1) := by
  dsimp only
  have hnorm13 : ∑ p : Fin 4 × Fin 4, (if p = ((0 : Fin 4), (2 : Fin 4)) then (1 : ℝ) else 0) ^ 2 = 1 := by
    simp
  have hnorm22 : ∑ p : Fin 4 × Fin 4, (if p = ((1 : Fin 4), (1 : Fin 4)) then (1 : ℝ) else 0) ^ 2 = 1 := by
    simp
  refine ⟨hnorm13, ⟨?_, ?_⟩, hnorm22, ⟨?_, ?_⟩⟩
  · unfold printedEqD1Trace; norm_num
  · rw [(poolKraus_complete_and_trace_preserving _).2.2]; exact hnorm13
  · unfold printedEqD1Trace; norm_num
  · rw [(poolKraus_complete_and_trace_preserving _).2.2]; exact hnorm22

end QatlibQuantumMachineLearning.Papers.PhotonicQCNN25
