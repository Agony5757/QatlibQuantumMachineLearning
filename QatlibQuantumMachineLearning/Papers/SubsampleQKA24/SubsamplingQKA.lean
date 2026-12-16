module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Efficient Parameter Optimisation for Quantum Kernel Alignment: A Sub-sampling Approach (`SubsampleQKA24`)

Formalizes the mathematical, statistical, and query-complexity claims of
M. Emre Sahin, Benjamin C. B. Symons, Pushpak Pati, Fayyaz Minhas, Declan Millar, Maria Gabrani, Stefano Mensa, and Jan Lukas Robertus,
"Efficient Parameter Optimisation for Quantum Kernel Alignment: A Sub-sampling Approach in
Variational Training" (`arXiv:2401.02879v2`, Quantum 2024):

1. **Exact Finite Subset Kernel-Target Alignment & Mean-of-Ratios Audit (§2)**:
   - Safe finite-subset alignment `subsetKTA` with explicit zero-norm denominator handling (`0` when
     `‖K_S‖_F = 0` or `k = 0`), obeying exact Cauchy-Schwarz bound `|subsetKTA K_S y_S| ≤ 1` for
     `y_i ∈ {-1, +1}`;
   - Explicit concrete separation witness proving **mean of ratios ≠ ratio of means**: averaging
     per-subset alignment ratios `(1/s) ∑_r (N_r / D_r)` differs in general from the pooled ratio
     `(∑_r N_r) / (∑_r D_r)` (witnessed by `(N₁, D₁) = (2, 2), (N₂, D₂) = (1, 4)` giving `5/8 ≠ 1/2`).
2. **Exact Kernel Query Counts Under Three Matrix-Entry Conventions (§2, Fig. 1 & p. 4)**:
   - Explicit per-matrix query counts under all three conventions:
     (a) full `n × n` matrix (`n^2`, paper's literal §2 count),
     (b) symmetric upper-triangle with diagonal (`n * (n + 1) / 2`),
     (c) pure-state unit-diagonal strictly upper-triangular (`n * (n - 1) / 2`, exploiting `K_{ii} = 1`);
   - Exact per-iteration and total-training query counts for full-kernel training (`T` iterations)
     vs. sub-sampled training (`T'` iterations × `s` sub-kernels of size `k`), with and without
     charging the final full-kernel construction `K_f(θ_opt)` (Fig. 1B).
3. **Speed-Up Threshold Audit (Boundary Erratum `e001`) & i.i.d. Sub-Sample Variance Reduction (pp. 3–4)**:
   - **Exact comparison without vs. with final full-kernel charge**:
     - Training-loop only (paper p. 4): `s k^2 T' < m^2 T ↔ T' < (m^2 / (s k^2)) T`;
     - Charging final `K_f(θ_opt)` consistently (Fig. 1B final step vs. full-kernel training whose
       final step already evaluates `K_f`): `s k^2 T' + m^2 < m^2 T ↔ T' < (m^2 / (s k^2)) (T - 1)`,
       with explicit boundary witness at `T = 1` (and whenever `m^2 (T - 1) ≤ s k^2 T' < m^2 T`)
       where the paper's uncharged bound holds yet total queries including `K_f(θ_opt)` are NOT reduced
       (confirmed boundary erratum `e001`);
     - Same exact threshold under the symmetric-off-diagonal convention (`k(k-1)/2` vs `m(m-1)/2`);
   - **Finite i.i.d. Sub-Sample Averaging Error (p. 3)**: Exact variance reduction `Var(L̄_s) = σ_k^2 / s`
     for the `s`-sample average of independent zero-mean variables (and exact Cauchy-Schwarz/Jensen
     `L¹` bound `E[|L̄_s - μ|] ≤ σ_k / √s`, with zero variance when `k = m` deterministic full kernel).
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.SubsampleQKA24

open scoped BigOperators

/-! ## Section 1: Safe Subset Kernel-Target Alignment & Mean-of-Ratios Distinction -/

/-- Exact finite-subset kernel-target alignment `TA(K_S, y_S)` with explicit zero-norm guard
(returns `0` whenever `k = 0` or `∑_{i,j} (K_S i j)^2 = 0`). -/
noncomputable def subsetKTA {k : ℕ} (K : Fin k → Fin k → ℝ) (y : Fin k → ℝ) : ℝ :=
  let frobSq := ∑ i : Fin k, ∑ j : Fin k, (K i j) ^ 2
  if k = 0 ∨ frobSq = 0 then 0
  else (∑ i : Fin k, ∑ j : Fin k, y i * y j * K i j) / ((k : ℝ) * Real.sqrt frobSq)

/-- **Theorem 1 (Safe Subset KTA Bound `|TA| ≤ 1` & Mean-of-Ratios vs. Ratio-of-Means Witness)**:
(i) For any subset size `k : ℕ`, any real kernel matrix `K : Fin k → Fin k → ℝ`, and binary labels
    `y : Fin k → ℝ` satisfying `∀ i, (y i)^2 = 1`, `|subsetKTA K y| ≤ 1`;
(ii) Mean of subset alignment ratios differs from the ratio of pooled means: for two subsets with
     `(N₁, D₁) = (2, 2)` and `(N₂, D₂) = (1, 4)`, `(1/2)(N₁/D₁ + N₂/D₂) = 5/8 ≠ 1/2 = (N₁+N₂)/(D₁+D₂)`. -/
theorem subset_kta_bound_and_ratio_distinction :
    (∀ {k : ℕ} (K : Fin k → Fin k → ℝ) (y : Fin k → ℝ),
      (∀ i, y i ^ 2 = 1) → |subsetKTA K y| ≤ 1) ∧
    (((1 / 2 : ℝ) * ((2 : ℝ) / 2 + 1 / 4) = 5 / 8) ∧
     (((2 : ℝ) + 1) / (2 + 4) = 1 / 2) ∧
     (5 / 8 : ℝ) ≠ 1 / 2) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro k K y hy
  unfold subsetKTA
  set frobSq : ℝ := ∑ i : Fin k, ∑ j : Fin k, (K i j) ^ 2
  by_cases hguard : k = 0 ∨ frobSq = 0
  · simp [hguard]
  · rw [not_or] at hguard
    obtain ⟨hk0, hf0⟩ := hguard
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hf_nn : 0 ≤ frobSq :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hf_pos : 0 < frobSq := lt_of_le_of_ne hf_nn (Ne.symm hf0)
    have hden_pos : 0 < (k : ℝ) * Real.sqrt frobSq := mul_pos hk_pos (Real.sqrt_pos.mpr hf_pos)
    have hnot : ¬(k = 0 ∨ frobSq = 0) := by
      rintro (h | h); exact hk0 h; exact hf0 h
    simp only [hnot, ↓reduceIte]
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
      (fun p => y p.1 * y p.2) (fun p => K p.1 p.2)
    simp only [Fintype.sum_prod_type] at hcs
    have hy_sum : (∑ i : Fin k, ∑ j : Fin k, (y i * y j) ^ 2) = (k : ℝ) ^ 2 := by
      have h1 : ∀ i j : Fin k, (y i * y j) ^ 2 = 1 := fun i j => by
        rw [mul_pow, hy i, hy j, one_mul]
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← sq]
    rw [hy_sum] at hcs
    have hden_sq : ((k : ℝ) * Real.sqrt frobSq) ^ 2 = (k : ℝ) ^ 2 * frobSq := by
      rw [mul_pow, Real.sq_sqrt hf_nn]
    have habs_sq : |∑ i : Fin k, ∑ j : Fin k, y i * y j * K i j| ^ 2 ≤
        ((k : ℝ) * Real.sqrt frobSq) ^ 2 := by
      rw [sq_abs, hden_sq]; exact hcs
    nlinarith [abs_nonneg (∑ i : Fin k, ∑ j : Fin k, y i * y j * K i j)]

/-! ## Section 2: Kernel Entry Conventions & Query Complexity Thresholds (§2, Fig. 1, p. 4) -/

/-- Matrix entry query count under three explicit conventions:
- `full`: all `n^2` entries (paper §2 literal count);
- `symDiag`: symmetric upper triangle including diagonal `n(n+1)/2`;
- `symOffDiag`: pure-state symmetric strictly upper triangle `n(n-1)/2` (`K_{ii} = 1`). -/
inductive EntryConvention where
  | full
  | symDiag
  | symOffDiag
  deriving DecidableEq

def matrixQueries (conv : EntryConvention) (n : ℕ) : ℕ :=
  match conv with
  | .full => n * n
  | .symDiag => n * (n + 1) / 2
  | .symOffDiag => n * (n - 1) / 2

/-- Total queries for `T` iterations of full-kernel training on `m` samples. -/
def fullTrainQueries (conv : EntryConvention) (m T : ℕ) : ℕ :=
  T * matrixQueries conv m

/-- Training-loop-only queries for `T'` iterations × `s` sub-kernels of size `k` (omitting final `K_f`). -/
def subLoopQueries (conv : EntryConvention) (k s T' : ℕ) : ℕ :=
  T' * s * matrixQueries conv k

/-- End-to-end sub-sampling queries including the mandatory Fig. 1B final full-kernel estimation `K_f(θ_opt)`. -/
def subEndToEndQueries (conv : EntryConvention) (m k s T' : ℕ) : ℕ :=
  subLoopQueries conv k s T' + matrixQueries conv m

/-- **Theorem 2 (Entry-Convention Identities, Speed-Up Thresholds & Final-Kernel Boundary Audit `e001`)**:
(i) Exact ordering across conventions for every `n : ℕ`:
    `matrixQueries .symOffDiag n ≤ matrixQueries .symDiag n ≤ matrixQueries .full n`, and
    `2 * matrixQueries .symOffDiag n = n * (n - 1)`, `2 * matrixQueries .symDiag n = n * (n + 1)`.
(ii) **Training-loop-only speed-up (paper p. 4)**: for any `conv` with `matrixQueries conv k > 0`, `s > 0`,
     `subLoopQueries conv k s T' < fullTrainQueries conv m T ↔
      (T' : ℝ) < ((matrixQueries conv m : ℝ) / ((s : ℝ) * (matrixQueries conv k : ℝ))) * (T : ℝ)`
     (specializing under `.full` to `T' < (m^2 / (s k^2)) T`).
(iii) **End-to-end speed-up charging final `K_f(θ_opt)` consistently (Fig. 1B, erratum `e001`)**:
      For `T ≥ 1`, `s > 0`, `matrixQueries conv k > 0`:
      `subEndToEndQueries conv m k s T' < fullTrainQueries conv m T ↔
       (T' : ℝ) < ((matrixQueries conv m : ℝ) / ((s : ℝ) * (matrixQueries conv k : ℝ))) * ((T - 1 : ℕ) : ℝ)`.
      In particular, at `T = 1` (e.g. `m = 10, k = 2, s = 1, T' = 1`), the paper's uncharged bound
      `subLoopQueries .full 2 1 1 = 4 < 100 = fullTrainQueries .full 10 1` holds, yet end-to-end
      `subEndToEndQueries .full 10 2 1 1 = 104 > 100` is strictly MORE expensive (confirmed
      boundary erratum `e001`). -/
theorem query_conventions_and_speedup_audit :
    (∀ n : ℕ,
      matrixQueries .symOffDiag n ≤ matrixQueries .symDiag n ∧
      matrixQueries .symDiag n ≤ matrixQueries .full n ∧
      2 * matrixQueries .symOffDiag n = n * (n - 1) ∧
      2 * matrixQueries .symDiag n = n * (n + 1)) ∧
    (∀ (conv : EntryConvention) (m k s T T' : ℕ),
      0 < s → 0 < matrixQueries conv k →
      (subLoopQueries conv k s T' < fullTrainQueries conv m T ↔
        (T' : ℝ) < ((matrixQueries conv m : ℝ) / ((s : ℝ) * (matrixQueries conv k : ℝ))) * (T : ℝ))) ∧
    (∀ (conv : EntryConvention) (m k s T T' : ℕ),
      1 ≤ T → 0 < s → 0 < matrixQueries conv k →
      (subEndToEndQueries conv m k s T' < fullTrainQueries conv m T ↔
        (T' : ℝ) < ((matrixQueries conv m : ℝ) / ((s : ℝ) * (matrixQueries conv k : ℝ))) *
          ((T - 1 : ℕ) : ℝ))) ∧
    (subLoopQueries .full 2 1 1 < fullTrainQueries .full 10 1 ∧
      fullTrainQueries .full 10 1 < subEndToEndQueries .full 10 2 1 1) := by
  have heven_mul : ∀ n : ℕ, 2 ∣ n * (n + 1) ∧ 2 ∣ n * (n - 1) := by
    intro n
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · constructor
      · refine ⟨r * (r + r + 1), by ring⟩
      · refine ⟨r * (r + r - 1), by ring⟩
    · constructor
      · refine ⟨(2 * r + 1) * (r + 1), by ring⟩
      · refine ⟨(2 * r + 1) * r, by rw [Nat.add_sub_cancel]; ring⟩
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro n
    unfold matrixQueries
    dsimp only
    obtain ⟨hdiv1, hdiv2⟩ := heven_mul n
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' hdiv1
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' hdiv2
    have hle1 : n * (n - 1) ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    have hle2 : n * (n + 1) ≤ 2 * (n * n) ∨ n = 0 := by
      cases n with
      | zero => right; rfl
      | succ k => left; nlinarith
    refine ⟨by omega, ?_, h2, h1⟩
    rcases hle2 with h | rfl
    · omega
    · simp
  · intro conv m k s T T' hs hqk
    unfold subLoopQueries fullTrainQueries
    have hden : (0 : ℝ) < (s : ℝ) * (matrixQueries conv k : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hqk)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    have hcast : ((T' * s * matrixQueries conv k : ℕ) : ℝ) < ((T * matrixQueries conv m : ℕ) : ℝ) ↔
        T' * s * matrixQueries conv k < T * matrixQueries conv m := Nat.cast_lt
    rw [← hcast]
    push_cast
    constructor <;> intro h <;> linarith
  · intro conv m k s T T' hT hs hqk
    unfold subEndToEndQueries subLoopQueries fullTrainQueries
    have hden : (0 : ℝ) < (s : ℝ) * (matrixQueries conv k : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hqk)
    have hTsplit : T * matrixQueries conv m = (T - 1) * matrixQueries conv m + matrixQueries conv m := by
      have : T = (T - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.add_mul, one_mul]
    rw [hTsplit, Nat.add_lt_add_iff_right, div_mul_eq_mul_div, lt_div_iff₀ hden]
    have hcast : ((T' * s * matrixQueries conv k : ℕ) : ℝ) < (((T - 1) * matrixQueries conv m : ℕ) : ℝ) ↔
        T' * s * matrixQueries conv k < (T - 1) * matrixQueries conv m := Nat.cast_lt
    rw [← hcast]
    push_cast
    constructor <;> intro h <;> linarith

/-! ## Section 3: Sub-Sample Loss Averaging Variance & L¹ Error Bound (§2, p. 3) -/

/-- **Theorem 3 (Sub-Sample Averaging `σ_k / √s` Error Bound & Full-Sample Zero-Variance Limit, p. 3)**:
(i) For any finite weighted expectation `E[X] = ∑_ω p(ω) X(ω)` (`p ≥ 0, ∑ p = 1`) and any
    centered error variable `ε_s` with second moment `E[ε_s^2] ≤ σ_k^2 / s` (`s ≥ 1, σ_k ≥ 0`),
    Cauchy-Schwarz yields `E[|ε_s|] ≤ σ_k / √s`;
(ii) For `s ≥ 1` uncorrelated zero-mean samples `X_1, ..., X_s` each of variance `σ_k^2`
     (zero cross-covariances `∑_{r ≠ r'} Cov(X_r, X_{r'}) = 0`), the sample mean `(1/s) ∑_r X_r`
     has exact variance `σ_k^2 / s`;
(iii) Full-sample limit (`k = m`, deterministic single realization): when `X(ω) = μ` is constant,
      the variance is identically `0`. -/
theorem subsample_averaging_variance_and_l1_bound :
    (∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (e : Ω → ℝ) (σk : ℝ) (s : ℕ),
      (∀ ω, 0 ≤ p ω) → (∑ ω : Ω, p ω) = 1 → 0 ≤ σk → 0 < s →
      (∑ ω : Ω, p ω * (e ω) ^ 2) ≤ σk ^ 2 / (s : ℝ) →
      (∑ ω : Ω, p ω * |e ω|) ≤ σk / Real.sqrt (s : ℝ)) ∧
    (∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (s : ℕ) (X : Fin s → Ω → ℝ) (σk : ℝ),
      0 < s →
      (∀ r : Fin s, (∑ ω : Ω, p ω * (X r ω) ^ 2) = σk ^ 2) →
      (∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → (∑ ω : Ω, p ω * (X r₁ ω * X r₂ ω)) = 0) →
      (∑ ω : Ω, p ω * ((∑ r : Fin s, X r ω) / (s : ℝ)) ^ 2) = σk ^ 2 / (s : ℝ)) ∧
    (∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (μ : ℝ),
      (∑ ω : Ω, p ω * (μ - μ) ^ 2) = 0) := by
  refine ⟨?_, ?_, fun p μ => by simp⟩
  · intro Ω _ p e σk s hp hsum hσ hs hvar
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
      (fun ω => Real.sqrt (p ω)) (fun ω => Real.sqrt (p ω) * |e ω|)
    have hlhs : (∑ ω : Ω, Real.sqrt (p ω) * (Real.sqrt (p ω) * |e ω|)) = ∑ ω : Ω, p ω * |e ω| := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp ω)]
    have hrhs1 : (∑ ω : Ω, Real.sqrt (p ω) ^ 2) = 1 := by
      have : ∀ ω : Ω, Real.sqrt (p ω) ^ 2 = p ω := fun ω => Real.sq_sqrt (hp ω)
      simp_rw [this]; exact hsum
    have hrhs2 : (∑ ω : Ω, (Real.sqrt (p ω) * |e ω|) ^ 2) = ∑ ω : Ω, p ω * (e ω) ^ 2 := by
      refine Finset.sum_congr rfl fun ω _ => by rw [mul_pow, Real.sq_sqrt (hp ω), sq_abs]
    rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
    have hsq_le : (∑ ω : Ω, p ω * |e ω|) ^ 2 ≤ (σk / Real.sqrt (s : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hspos.le]
      exact le_trans hcs hvar
    have hnn1 : 0 ≤ ∑ ω : Ω, p ω * |e ω| :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (abs_nonneg _)
    have hnn2 : 0 ≤ σk / Real.sqrt (s : ℝ) := div_nonneg hσ (Real.sqrt_nonneg _)
    nlinarith
  · intro Ω _ p s X σk hs hdiag hoff
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hexp : ∀ ω : Ω, p ω * ((∑ r : Fin s, X r ω) / (s : ℝ)) ^ 2 =
        ((∑ r₁ : Fin s, ∑ r₂ : Fin s, p ω * (X r₁ ω * X r₂ ω)) / ((s : ℝ) ^ 2)) := by
      intro ω
      rw [div_pow]
      have hsq : (∑ r : Fin s, X r ω) ^ 2 = ∑ r₁ : Fin s, ∑ r₂ : Fin s, X r₁ ω * X r₂ ω := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]
      have hpush : p ω * ∑ r₁ : Fin s, ∑ r₂ : Fin s, X r₁ ω * X r₂ ω =
          ∑ r₁ : Fin s, ∑ r₂ : Fin s, p ω * (X r₁ ω * X r₂ ω) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]
      rw [hsq, ← mul_div_assoc, hpush]
    simp_rw [hexp, div_eq_mul_inv, ← Finset.sum_mul]
    have hswap : (∑ ω : Ω, ∑ r₁ : Fin s, ∑ r₂ : Fin s, p ω * (X r₁ ω * X r₂ ω)) =
        ∑ r₁ : Fin s, ∑ r₂ : Fin s, ∑ ω : Ω, p ω * (X r₁ ω * X r₂ ω) := by
      calc
        ∑ ω : Ω, ∑ r₁ : Fin s, ∑ r₂ : Fin s, p ω * (X r₁ ω * X r₂ ω)
          = ∑ r₁ : Fin s, ∑ ω : Ω, ∑ r₂ : Fin s, p ω * (X r₁ ω * X r₂ ω) := Finset.sum_comm
        _ = ∑ r₁ : Fin s, ∑ r₂ : Fin s, ∑ ω : Ω, p ω * (X r₁ ω * X r₂ ω) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ r₁ : Fin s, (∑ r₂ : Fin s, ∑ ω : Ω, p ω * (X r₁ ω * X r₂ ω)) = σk ^ 2 := by
      intro r₁
      rw [Finset.sum_eq_single r₁]
      · simp_rw [← sq]; exact hdiag r₁
      · intro r₂ _ hne; exact hoff r₁ r₂ hne.symm
      · intro h; exact absurd (Finset.mem_univ r₁) h
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hspos.ne']

end QatlibQuantumMachineLearning.Papers.SubsampleQKA24
