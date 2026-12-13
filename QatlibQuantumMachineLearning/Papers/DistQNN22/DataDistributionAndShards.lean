module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Distributed Quantum Neural Networks: Basis-Encoding Multiplicity Norm, Shard Normalization, Resource Tradeoffs, and Eq. (7d) Index Erratum

Formalization of the mathematical and circuit-resource results of:
* Lirandë Pira and Chris Ferrie,
  "An Invitation to Distributed Quantum Neural Networks", arXiv:2211.07056v1 (2022).

Covers:
* **Section V.A (Eqs. (6)–(10), pp. 16–18)**:
  - Exact squared Euclidean norm of the unnormalized basis-encoding state
    `|D⟩ = (1 / √M) ∑_{m=1}^M |x^{(m)}⟩` (Eq. (8)) in terms of per-bitstring sample multiplicities
    `c(b) = #{m | x^{(m)} = b}`:
      `‖|D⟩‖² = (1 / M) ∑_b c(b)²`;
  - Exact normalization criterion: `‖|D⟩‖² ≥ 1` always (for `M ≥ 1`), and `‖|D⟩‖² = 1` if and only if
    all `M` data points are pairwise distinct (`Function.Injective x`);
  - Explicit repeated-sample witness (`M = 2`, `x^{(1)} = x^{(2)}`) giving `‖|D⟩‖² = 2 ≠ 1`,
    confirming that Eq. (8) requires distinct data points to be a valid unit quantum state;
  - Exact distinct-data shard normalization for `M = K * L` partitioned into `L` equal shards
    `D_j = {x^{(j * K + r)} | r < K}`: each shard state `|D_j⟩ = (1 / √K) ∑_{r < K} |x^{(jK + r)}⟩`
    has unit norm `‖|D_j⟩‖² = 1`, and `|D⟩ = (1 / √L) ∑_j |D_j⟩` with pairwise orthogonal shards;
  - Exact resource reconciliation under the per-shard preparation model (Section V.A, pp. 17–18):
    for `M = K * L`, single-node uses `N` qubits and `N * M` gates, while `L`-node data distribution
    uses `L * N` total qubits, `N * K` gates per node (exact `L`-fold depth reduction per node), and
    identical total gate work `L * (N * K) = N * M`;
  - **Confirmed Erratum `e001`** (Eq. (7d), p. 16): Eq. (7c) indexes shard `j` starting at
    `(j - 1) K + 1`, so shard `L` starts at `(L - 1) K + 1`, whereas Eq. (7d) prints
    `D_L = {x^{(L - 1)}, …, x^{(M)}}`, missing the factor `K` and `+ 1` (witnessed at `K = 3, L = 2`:
    printed start `1` overlaps `D_1 = {1, 2, 3}` instead of starting at `4`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.DistQNN22

open scoped BigOperators
open Complex

/-! ## Section 1: Basis-Encoding Multiplicity Norm, Distinctness Criterion, and Repeated-Sample Witness (Eq. (8)) -/

/-- Sample multiplicity `c(b) = #{m : Fin M | x m = b}` of a bitstring `b` in dataset `x`. -/
def multiplicity {α : Type*} [DecidableEq α] {M : ℕ} (x : Fin M → α) (b : α) : ℕ :=
  (Finset.univ.filter (fun m : Fin M => x m = b)).card

/-- Basis-encoding state amplitude `⟨b | D⟩ = c(b) / √M` for Eq. (8) `|D⟩ = (1 / √M) ∑_m |x^{(m)}⟩`. -/
noncomputable def basisEncAmp {α : Type*} [DecidableEq α] {M : ℕ} (x : Fin M → α) (b : α) : ℂ :=
  ((multiplicity x b : ℝ) / Real.sqrt (M : ℝ) : ℂ)

/-- **Exact Multiplicity-Norm Formula & Distinctness Criterion for Eq. (8) (p. 17)**:
For any finite alphabet `α`, nonempty dataset `x : Fin M → α` (`1 ≤ M`):
(i) `∑_{b : α} multiplicity x b = M`;
(ii) Exact squared norm `∑_{b : α} ‖basisEncAmp x b‖² = (∑_{b : α} (multiplicity x b : ℝ)²) / M`;
(iii) `1 ≤ ∑_{b : α} ‖basisEncAmp x b‖²` always, and `∑_{b : α} ‖basisEncAmp x b‖² = 1`
      if and only if `Function.Injective x` (all `M` samples are distinct)! -/
theorem eq8_basis_encoding_norm_iff_distinct {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} (hM : 1 ≤ M) (x : Fin M → α) :
    (∑ b : α, multiplicity x b = M) ∧
    (∑ b : α, ‖basisEncAmp x b‖ ^ 2 = (∑ b : α, ((multiplicity x b : ℝ) ^ 2)) / (M : ℝ)) ∧
    (1 ≤ ∑ b : α, ‖basisEncAmp x b‖ ^ 2) ∧
    ((∑ b : α, ‖basisEncAmp x b‖ ^ 2 = 1) ↔ Function.Injective x) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM)
  have hMsq : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt (le_of_lt hMpos)
  have hsum_mult : ∑ b : α, multiplicity x b = M := by
    unfold multiplicity
    have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := Finset.univ)
      (fun m _ => Finset.mem_univ (x m))
    simpa [Finset.card_univ, Fintype.card_fin] using h.symm
  have hnorm : ∑ b : α, ‖basisEncAmp x b‖ ^ 2 =
      (∑ b : α, ((multiplicity x b : ℝ) ^ 2)) / (M : ℝ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    unfold basisEncAmp
    rw [norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, hMsq, div_eq_mul_inv]
  have hsq_ge : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
  have hsum_ge : (M : ℝ) ≤ ∑ b : α, (multiplicity x b : ℝ) ^ 2 := by
    have h1 : (∑ b : α, (multiplicity x b : ℝ)) ≤ ∑ b : α, (multiplicity x b : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun b _ => hsq_ge (multiplicity x b))
    have hcast : (∑ b : α, (multiplicity x b : ℝ)) = (M : ℝ) := by exact_mod_cast hsum_mult
    linarith
  have hge1 : 1 ≤ ∑ b : α, ‖basisEncAmp x b‖ ^ 2 := by
    rw [hnorm, one_le_div hMpos]
    exact hsum_ge
  have hiff : (∑ b : α, ‖basisEncAmp x b‖ ^ 2 = 1) ↔ Function.Injective x := by
    rw [hnorm, div_eq_one_iff_eq (ne_of_gt hMpos)]
    have hcast : (∑ b : α, (multiplicity x b : ℝ)) = (M : ℝ) := by exact_mod_cast hsum_mult
    constructor
    · intro heq
      have hdiff0 : ∑ b : α, ((multiplicity x b : ℝ) ^ 2 - (multiplicity x b : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, heq, hcast, sub_self]
      have hle1 : ∀ b : α, multiplicity x b ≤ 1 := by
        intro b
        have hterm0 : (multiplicity x b : ℝ) ^ 2 - (multiplicity x b : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by linarith [hsq_ge (multiplicity x c)])).mp
            hdiff0 b (Finset.mem_univ b)
        have hfac : (multiplicity x b : ℝ) * ((multiplicity x b : ℝ) - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1
        · have : multiplicity x b = 0 := by exact_mod_cast h0
          omega
        · have : multiplicity x b = 1 := by
            have : (multiplicity x b : ℝ) = 1 := by linarith
            exact_mod_cast this
          omega
      intro m₁ m₂ hxm
      have hcard : (Finset.univ.filter (fun m : Fin M => x m = x m₁)).card ≤ 1 := hle1 (x m₁)
      have hm1 : m₁ ∈ Finset.univ.filter (fun m : Fin M => x m = x m₁) := by simp
      have hm2 : m₂ ∈ Finset.univ.filter (fun m : Fin M => x m = x m₁) := by simp [hxm]
      exact Finset.card_le_one.mp hcard m₁ hm1 m₂ hm2
    · intro hinj
      have hle1 : ∀ b : α, multiplicity x b ≤ 1 := by
        intro b
        apply Finset.card_le_one.mpr
        intro m₁ hm₁ m₂ hm₂
        have h1 : x m₁ = b := (Finset.mem_filter.mp hm₁).2
        have h2 : x m₂ = b := (Finset.mem_filter.mp hm₂).2
        exact hinj (h1.trans h2.symm)
      have hsq_eq : ∀ b : α, (multiplicity x b : ℝ) ^ 2 = (multiplicity x b : ℝ) := by
        intro b
        have hb := hle1 b
        have h01 : multiplicity x b = 0 ∨ multiplicity x b = 1 := by omega
        rcases h01 with h | h <;> simp [h]
      simp_rw [hsq_eq]
      exact hcast
  exact ⟨hsum_mult, hnorm, hge1, hiff⟩

/-- **Explicit Repeated-Sample Witness for Eq. (8) (p. 17)**:
For `M = 2` identical samples `x^{(0)} = x^{(1)} = false` on 1 qubit (`α = Bool`), Eq. (8) yields
squared norm `2 ≠ 1` (strictly unnormalized). -/
theorem eq8_repeated_sample_unnormalized_witness :
    let x : Fin 2 → Bool := fun _ => false
    (∑ b : Bool, ‖basisEncAmp x b‖ ^ 2 = 2) ∧ (∑ b : Bool, ‖basisEncAmp x b‖ ^ 2 ≠ 1) := by
  dsimp only
  have h := (eq8_basis_encoding_norm_iff_distinct (M := 2) (by omega) (fun _ : Fin 2 => false)).2.1
  have hm_false : multiplicity (fun _ : Fin 2 => false) false = 2 := by decide
  have hm_true : multiplicity (fun _ : Fin 2 => false) true = 0 := by decide
  have hval : ∑ b : Bool, ‖basisEncAmp (fun _ : Fin 2 => false) b‖ ^ 2 = 2 := by
    rw [h]
    simp [hm_false, hm_true]
    norm_num
  exact ⟨hval, by linarith⟩

/-! ## Section 2: Distinct-Data Shard Normalization, Superposition Reconstruction, Resource Reconciliation, and Erratum `e001` -/

/-- Shard `j` (`0 ≤ j < L`) of a `K * L`-element dataset `x : Fin (K * L) → α`:
`shard x j r = x (j * K + r)` (repaired indexing of Eqs. (7a)–(7d)). -/
def shardData {α : Type*} {K L : ℕ} (x : Fin (K * L) → α) (j : Fin L) : Fin K → α :=
  fun r => x ⟨j.val * K + r.val, by
    have hj : j.val + 1 ≤ L := j.isLt
    have hr : r.val < K := r.isLt
    nlinarith⟩

/-- **Distinct-Data Shard Normalization & Global Superposition Identity (Eqs. (7)–(10))**:
If `x : Fin (K * L) → α` has pairwise distinct samples (`Function.Injective x`) with `1 ≤ K, 1 ≤ L`:
(i) Every shard `j : Fin L` has pairwise distinct samples and exact unit norm `‖|D_j⟩‖² = 1`;
(ii) Different shards `j₁ ≠ j₂` have orthogonal states `∑_b star(⟨b|D_{j₁}⟩) * ⟨b|D_{j₂}⟩ = 0`;
(iii) The global dataset state reconstructs identically as `|D⟩ = (1 / √L) ∑_{j : Fin L} |D_j⟩`. -/
theorem distinct_data_shard_normalization_and_orthogonality {α : Type*} [Fintype α] [DecidableEq α]
    {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (x : Fin (K * L) → α) (hinj : Function.Injective x) :
    (∀ j : Fin L, ∑ b : α, ‖basisEncAmp (shardData x j) b‖ ^ 2 = 1) ∧
    (∀ j₁ j₂ : Fin L, j₁ ≠ j₂ →
      ∑ b : α, star (basisEncAmp (shardData x j₁) b) * basisEncAmp (shardData x j₂) b = 0) ∧
    (∀ b : α, basisEncAmp x b =
      (1 / Real.sqrt (L : ℝ) : ℂ) * ∑ j : Fin L, basisEncAmp (shardData x j) b) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hK)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hKL_ge : 1 ≤ K * L := by nlinarith
  have hshard_inj : ∀ j : Fin L, Function.Injective (shardData x j) := by
    intro j r₁ r₂ heq
    have hidx := hinj heq
    have hval : j.val * K + r₁.val = j.val * K + r₂.val := congrArg Fin.val hidx
    ext; omega
  have hdisj : ∀ (j₁ j₂ : Fin L), j₁ ≠ j₂ → ∀ (r₁ r₂ : Fin K),
      shardData x j₁ r₁ ≠ shardData x j₂ r₂ := by
    intro j₁ j₂ hne r₁ r₂ heq
    have hidx := hinj heq
    have hval : j₁.val * K + r₁.val = j₂.val * K + r₂.val := congrArg Fin.val hidx
    have hr1 : r₁.val < K := r₁.isLt
    have hr2 : r₂.val < K := r₂.isLt
    have hj_eq : j₁.val = j₂.val := by
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have : j₁.val + 1 ≤ j₂.val := hlt
        nlinarith
      · have : j₂.val + 1 ≤ j₁.val := hgt
        nlinarith
    exact hne (Fin.ext hj_eq)
  have hmult_split : ∀ b : α, multiplicity x b = ∑ j : Fin L, multiplicity (shardData x j) b := by
    intro b
    unfold multiplicity
    -- Bijection between Fin (K * L) and Fin L × Fin K via (j, r) ↦ j * K + r
    let e : Fin L × Fin K ≃ Fin (K * L) :=
      { toFun := fun p => ⟨p.1.val * K + p.2.val, by
          have h1 : p.1.val + 1 ≤ L := p.1.isLt
          have h2 : p.2.val < K := p.2.isLt
          nlinarith⟩
        invFun := fun m => (⟨m.val / K, Nat.div_lt_of_lt_mul m.isLt⟩,
          ⟨m.val % K, Nat.mod_lt _ (Nat.succ_le_iff.mp hK)⟩)
        left_inv := fun ⟨j, r⟩ => by
          ext
          · simp only [Nat.mul_comm j.val K]
            rw [Nat.mul_add_div (Nat.succ_le_iff.mp hK), Nat.div_eq_of_lt r.isLt, add_zero]
          · simp only [Nat.mul_comm j.val K, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        right_inv := fun m => by
          ext; dsimp only
          rw [mul_comm (m.val / K) K, Nat.div_add_mod] }
    have hcard_eq : (Finset.univ.filter (fun m : Fin (K * L) => x m = b)).card =
        (Finset.univ.filter (fun p : Fin L × Fin K => shardData x p.1 p.2 = b)).card := by
      refine Finset.card_bij (fun m _ => e.symm m) ?_ ?_ ?_
      · intro m hm
        have hxm : x m = b := (Finset.mem_filter.mp hm).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcomp : shardData x (e.symm m).1 (e.symm m).2 = x (e (e.symm m)) := rfl
        rw [hcomp, e.apply_symm_apply, hxm]
      · intro m₁ _ m₂ _ heq; exact e.symm.injective heq
      · intro p hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        have hxp : shardData x p.1 p.2 = b := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hxp
    rw [hcard_eq]
    have hsum_prod : (Finset.univ.filter (fun p : Fin L × Fin K => shardData x p.1 p.2 = b)).card =
        ∑ j : Fin L, (Finset.univ.filter (fun r : Fin K => shardData x j r = b)).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type]
    exact hsum_prod
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact ((eq8_basis_encoding_norm_iff_distinct hK (shardData x j)).2.2.2).mpr (hshard_inj j)
  · intro j₁ j₂ hne
    apply Finset.sum_eq_zero; intro b _
    by_cases h1 : multiplicity (shardData x j₁) b = 0
    · simp [basisEncAmp, h1]
    · have h2 : multiplicity (shardData x j₂) b = 0 := by
        have hne1 : (Finset.univ.filter (fun r : Fin K => shardData x j₁ r = b)).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
        rcases hne1 with ⟨r₁, hr₁⟩
        have hr1_eq : shardData x j₁ r₁ = b := (Finset.mem_filter.mp hr₁).2
        unfold multiplicity
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r₂ _ heq
        exact hdisj j₁ j₂ hne r₁ r₂ (hr1_eq.trans heq.symm)
      simp [basisEncAmp, h2]
  · intro b
    unfold basisEncAmp
    have hcast : ((multiplicity x b : ℝ) : ℂ) = ∑ j : Fin L, ((multiplicity (shardData x j) b : ℝ) : ℂ) := by
      exact_mod_cast hmult_split b
    have hsqrt_mul : (Real.sqrt ((K * L : ℕ) : ℝ) : ℂ) =
        (Real.sqrt (L : ℝ) : ℂ) * (Real.sqrt (K : ℝ) : ℂ) := by
      have h1 : Real.sqrt ((K * L : ℕ) : ℝ) = Real.sqrt (L : ℝ) * Real.sqrt (K : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul (le_of_lt hKpos), mul_comm]
      exact_mod_cast h1
    have hLne : (Real.sqrt (L : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hLpos)
    have hKne : (Real.sqrt (K : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hKpos)
    rw [hcast, hsqrt_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    field_simp [hLne, hKne]

/-- **Data-Distribution Resource Reconciliation (Section V.A, pp. 17–18)**:
Under the per-shard basis-encoding preparation model with `M = K * L` data points, `N` features per
point, and `L` distributed nodes (`K` points per node):
(i) Total gate work across all `L` nodes equals the single-node gate work: `L * (N * K) = N * M`;
(ii) Per-node gate depth decreases by exact factor `L`: `(N * M) = L * (N * K)`;
(iii) Total qubits increase by exact factor `L`: `L * N` vs `N`. -/
theorem data_distribution_resource_reconciliation (N K L : ℕ) :
    let M := K * L
    L * (N * K) = N * M ∧ (1 ≤ L → N * K ≤ N * M) ∧ (1 ≤ L → N ≤ L * N) := by
  dsimp only
  refine ⟨by ring, fun hL => ?_, fun hL => ?_⟩
  · have : N * K * 1 ≤ N * K * L := Nat.mul_le_mul_left (N * K) hL
    linarith
  · have : 1 * N ≤ L * N := Nat.mul_le_mul_right N hL
    linarith

/-- **Confirmed Erratum `e001` (Section V, Eq. (7d), p. 16)**:
Eqs. (7a)–(7c) assign shard `j ∈ {1, …, L}` the 1-based range `((j - 1) K + 1) … (j K)`, so the
final shard `D_L` starts at index `(L - 1) * K + 1`. Eq. (7d) omits `* K` and `+ 1`, printing
`D_L = {x^{(L - 1)}, …, x^{(M)}}`. At `K = 3, L = 2` (`M = 6`), the printed start index is `L - 1 = 1`,
overlapping `D_1 = {1, 2, 3}` instead of the true start `(L - 1) * K + 1 = 4`. -/
theorem erratum_e001_eq7d_last_shard_start_index :
    let K : ℕ := 3
    let L : ℕ := 2
    let printedStart : ℕ := L - 1
    let repairedStart : ℕ := (L - 1) * K + 1
    printedStart = 1 ∧ repairedStart = 4 ∧ printedStart ≤ K ∧ K < repairedStart := by
  decide

end QatlibQuantumMachineLearning.Papers.DistQNN22
