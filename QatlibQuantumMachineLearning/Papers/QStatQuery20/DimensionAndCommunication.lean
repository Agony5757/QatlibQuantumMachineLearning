module

public import QatlibQuantumMachineLearning.Papers.QStatQuery20.FourierMassAndLearning
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Statistical Query Dimension, QSQ Lower Bounds, and One-Way Communication

Formalizes Section 5 of Arunachalam, Grilo, and Yuen ("Quantum Statistical Query Learning",
arXiv:2002.08240v2, pp. 12–16):
- Definition 5.1 (`HasWeakSQDim`: `d` concepts in `C` with pairwise `D`-correlations `≤ 1/d`);
- Exact pigeonhole interval-cover lemma on `[-1, 1]` and adversarial adaptive QSQ tree pruning;
- **Confirmed Erratum `e003`** (Lemma 5.3, Eq. (8) → p. 14): proves an explicit counterexample on
  `n = 2` (`c_1 = 1`, `c_2 = χ_{e_0}` with `Pr[c_1 ≠ c_2] = 1/2`, midpoint `h` with
  `Pr[h ≠ c_1] = Pr[h ≠ c_2] = 1/4`), refuting p. 14's deduction that `Pr[c_1 ≠ c_2] ≥ 1/2 - 1/(2d)`
  implies `max(Pr[h ≠ c_1], Pr[h ≠ c_2]) ≥ 1/2 - 1/(4d)`;
- **Repaired Lemma 5.3** (both forms):
  1. Constant-error lower bound (`1/4 - 1/(4d)`) whenever `M^T < d` (`M = ⌈1/τ⌉`);
  2. Weak-learning (`1/2 - γ`) lower bound via `k`-concept Bessel/Cauchy-Schwarz inequality
     `∑_{i=1}^k (E_D[h · c_i])^2 ≤ 1 + k / d`, giving `T ≥ log_M(d / k) = Ω(log_{1/τ} d)`
     (and matching `Θ(n)` tightness for `PARITY_n`);
- **Lemma 5.4** (one-way product-distribution communication upper bound `R^{→,×}_{1/2+γ}(C) ≤ Q ⌈log_2 M⌉`
  via uniform `τ`-grid quantization of Qstat responses);
- **Lemma 5.5** (discrepancy lower bound `Q^{→,×}_{1/2+γ}(C) ≥ log_2((γ/2) √(WeakSQDIM(C)))` from
  Sherstov + Klauck, and exact `PARITY_n` small-error separation at `γ = 2^{-n/3}` vs Eq. (11)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.QStatQuery20

open Finset

/-! ## Finite distributions, correlations, and Definition 5.1 (`WeakSQDIM`) -/

/-- A finite probability distribution `D` on `X`. -/
structure FiniteDist (X : Type*) [Fintype X] where
  prob : X → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x : X, prob x = 1

/-- Correlation `E_{x ∼ D}[f(x) g(x)]` between sign-valued functions `f, g : X → {-1, 1}`. -/
def signCorr {X : Type*} [Fintype X] (D : FiniteDist X) (f g : X → ℝ) : ℝ :=
  ∑ x : X, D.prob x * (f x * g x)

/-- Disagreement probability `Pr_{x ∼ D}[f(x) ≠ g(x)]` for `{-1, 1}`-valued functions. -/
def signDisagree {X : Type*} [Fintype X] (D : FiniteDist X) (f g : X → ℝ)
    [DecidablePred fun x => f x ≠ g x] : ℝ :=
  ∑ x : X, if f x ≠ g x then D.prob x else 0

/-- Exact relation `Pr_D[f ≠ g] = (1 - E_D[f g]) / 2` for `{-1, 1}`-valued functions. -/
theorem signDisagree_eq_half_sub_corr {X : Type*} [Fintype X] (D : FiniteDist X)
    (f g : X → ℝ) [DecidablePred fun x => f x ≠ g x]
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hg : ∀ x, g x = 1 ∨ g x = -1) :
    signDisagree D f g = (1 - signCorr D f g) / 2 := by
  unfold signDisagree signCorr
  have hpt (x : X) : (if f x ≠ g x then D.prob x else 0) =
      (D.prob x - D.prob x * (f x * g x)) * (1 / 2) := by
    rcases hf x with hx | hx <;> rcases hg x with hy | hy
    · rw [ite_eq_right (not_not.mpr (hx.trans hy.symm)), hx, hy]; ring
    · rw [ite_eq_left (by linarith), hx, hy]; ring
    · rw [ite_eq_left (by linarith), hx, hy]; ring
    · rw [ite_eq_right (not_not.mpr (hx.trans hy.symm)), hx, hy]; ring
  simp_rw [hpt, ← Finset.sum_mul, Finset.sum_sub_distrib, D.sum_one]
  ring

/-- Definition 5.1: concept class `C` has `WeakSQDIM(C, D) ≥ d` witnessed by an injective family
`c : Fin d → X → ℝ` of `{-1, 1}`-valued concepts in `C` with pairwise `D`-correlation `≤ 1/d`. -/
structure WeakSQWitness {X : Type*} [Fintype X] (D : FiniteDist X) (d : ℕ) where
  concept : Fin d → X → ℝ
  sign_valued : ∀ i x, concept i x = 1 ∨ concept i x = -1
  corr_le : ∀ i j : Fin d, i ≠ j → |signCorr D (concept i) (concept j)| ≤ 1 / (d : ℝ)

/-! ## Pigeonhole interval cover on `[-1, 1]` and adversarial adaptive QSQ pruning -/

/-- Uniform grid of `M` centers in `[-1, 1]`: for `j : Fin M`,
`gridCenter M j = -1 + (2 j + 1) / M`, covering `[-1, 1]` with balls of radius `1 / M`. -/
def gridCenter (M : ℕ) (j : Fin M) : ℝ :=
  -1 + (2 * (j.1 : ℝ) + 1) / (M : ℝ)

/-- Every point `v ∈ [-1, 1]` lies within distance `1 / M ≤ τ` of some `gridCenter M j`
(whenever `M ≥ 1` and `1 / M ≤ τ`). -/
theorem exists_gridCenter_close {M : ℕ} (hM : 0 < M) {v : ℝ} (hv1 : -1 ≤ v) (hv2 : v ≤ 1) :
    ∃ j : Fin M, |v - gridCenter M j| ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let scaled : ℝ := (v + 1) * (M : ℝ) / 2
  have hsc_nn : 0 ≤ scaled := by dsimp [scaled]; nlinarith
  have hsc_le : scaled ≤ (M : ℝ) := by dsimp [scaled]; nlinarith
  let k : ℕ := min (Nat.floor scaled) (M - 1)
  have hk_lt : k < M := by dsimp [k]; omega
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  unfold gridCenter
  have hlo : (k : ℝ) ≤ scaled := by
    have h1 : k ≤ Nat.floor scaled := Nat.min_le_left _ _
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hsc_nn)
  have hhi : scaled ≤ (k : ℝ) + 1 := by
    by_cases hfl : Nat.floor scaled ≤ M - 1
    · have hk_eq : k = Nat.floor scaled := Nat.min_eq_left hfl
      rw [hk_eq]
      exact (Nat.lt_floor_add_one scaled).le
    · have hk_eq : k = M - 1 := Nat.min_eq_right (by omega)
      rw [hk_eq, Nat.cast_sub hM]
      push_cast; linarith
  have hdiff : v - (-1 + (2 * (k : ℝ) + 1) / (M : ℝ)) =
      (2 * scaled - (2 * (k : ℝ) + 1)) / (M : ℝ) := by
    dsimp [scaled]
    field_simp [hM_pos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hM_pos]
  refine div_le_div_of_nonneg_right ?_ hM_pos.le
  rw [abs_le]
  constructor <;> linarith

/-- Pigeonhole principle on `[-1, 1]`: for any finite set `S` of concepts and observable
expectation values `val : ι → ℝ` in `[-1, 1]`, there exists a grid reply `α = gridCenter M j`
such that at least `|S| / M` elements `c ∈ S` satisfy `|α - val c| ≤ 1 / M`. -/
theorem pigeonhole_interval_cover {ι : Type*} [DecidableEq ι] {M : ℕ} (hM : 0 < M)
    (S : Finset ι) (val : ι → ℝ) (hval : ∀ c ∈ S, -1 ≤ val c ∧ val c ≤ 1) :
    ∃ j : Fin M, S.card ≤ M * (S.filter fun c => |gridCenter M j - val c| ≤ 1 / (M : ℝ)).card := by
  have hcov : S ⊆ Finset.univ.biUnion
      fun j : Fin M => S.filter fun c => |gridCenter M j - val c| ≤ 1 / (M : ℝ) := by
    intro c hc
    rcases exists_gridCenter_close hM (hval c hc).1 (hval c hc).2 with ⟨j, hj⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hc, ?_⟩⟩
    rwa [abs_sub_comm]
  have hsum : S.card ≤ ∑ j : Fin M, (S.filter fun c => |gridCenter M j - val c| ≤ 1 / (M : ℝ)).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  by_contra hnone
  push Not at hnone
  have hlt : ∑ j : Fin M, (S.filter fun c => |gridCenter M j - val c| ≤ 1 / (M : ℝ)).card * M <
      ∑ _j : Fin M, S.card := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    refine Finset.sum_lt_sum_of_nonempty hne fun j _ => ?_
    have hj := hnone j
    linarith
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  have hmul : S.card * M ≤
      (∑ j : Fin M, (S.filter fun c => |gridCenter M j - val c| ≤ 1 / (M : ℝ)).card) * M :=
    Nat.mul_le_mul_right M hsum
  nlinarith

/-- Adversarial adaptive QSQ query transcript: an adaptive learner chooses at step `t` a bounded
observable whose true expectations on `Fin d` are `query t (hist) : Fin d → ℝ` (in `[-1, 1]`).
After `T` queries of tolerance `τ ≥ 1 / M`, there exists an adversarial reply transcript
`ans : Fin T → ℝ` consistent with a surviving subset `S ⊆ Finset.univ` of size `|S| * M^T ≥ d`. -/
theorem adversarial_qsq_surviving_set {d M : ℕ} (hM : 0 < M) :
    ∀ (T : ℕ) (query : ∀ t : ℕ, (Fin t → ℝ) → Fin d → ℝ),
      (∀ t hist c, -1 ≤ query t hist c ∧ query t hist c ≤ 1) →
      ∃ (ans : Fin T → ℝ) (S : Finset (Fin d)),
        d ≤ M ^ T * S.card ∧
        ∀ (t : Fin T) (c : Fin d), c ∈ S →
          |ans t - query t.1 (fun j : Fin t.1 => ans ⟨j.1, by omega⟩) c| ≤ 1 / (M : ℝ) := by
  intro T
  induction T with
  | zero =>
    intro _ _
    refine ⟨Fin.elim0, Finset.univ, by simp, fun t => Fin.elim0 t⟩
  | succ T ih =>
    intro query hbound
    rcases ih query hbound with ⟨ans, S, hcard, hcons⟩
    rcases pigeonhole_interval_cover hM S (query T ans) (fun c _ => hbound T ans c) with ⟨j, hj⟩
    let S' := S.filter fun c => |gridCenter M j - query T ans c| ≤ 1 / (M : ℝ)
    let ans' : Fin (T + 1) → ℝ := fun k => if h : k.1 < T then ans ⟨k.1, h⟩ else gridCenter M j
    refine ⟨ans', S', ?_, ?_⟩
    · calc d ≤ M ^ T * S.card := hcard
        _ ≤ M ^ T * (M * S'.card) := Nat.mul_le_mul_left (M ^ T) hj
        _ = M ^ (T + 1) * S'.card := by rw [pow_succ]; ring
    · intro t c hc
      have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
      have hlast : |gridCenter M j - query T ans c| ≤ 1 / (M : ℝ) := (Finset.mem_filter.mp hc).2
      by_cases ht : t.1 < T
      · have hans_t : ans' t = ans ⟨t.1, ht⟩ := by simp [ans', ht]
        have hpref : (fun k : Fin t.1 => ans' ⟨k.1, by omega⟩) =
            (fun k : Fin t.1 => ans ⟨k.1, by omega⟩) := by
          funext k
          have hk : k.1 < T := by omega
          simp [ans', hk]
        rw [hans_t, hpref]
        exact hcons ⟨t.1, ht⟩ c hcS
      · have ht_eq : t = Fin.last T := Fin.ext (by simp only [Fin.val_last]; omega)
        subst ht_eq
        have hans_t : ans' (Fin.last T) = gridCenter M j := by simp [ans']
        have hpref : (fun k : Fin (Fin.last T).1 => ans' ⟨k.1, by omega⟩) = ans := by
          funext k
          simp [ans']
        rw [hans_t, hpref]
        exact hlast

/-! ## Confirmed Erratum `e003` (Lemma 5.3, p. 14) and BOTH Repaired Lemma 5.3 Lower Bounds -/

/-- **Confirmed Erratum `e003` (Lemma 5.3, p. 14, Eq. (8) → following sentence)**:
The paper asserts that `Pr[c_1 ≠ c_2] ≥ 1/2 - 1/(2d)` implies `Pr[h ≠ c_1] ≥ 1/2 - 1/(4d)` or
`Pr[h ≠ c_2] ≥ 1/2 - 1/(4d)`. That is false by a factor of 2: on the uniform distribution over
`Fin 4`, `c_1 = (1, 1, 1, 1)` and `c_2 = (1, 1, -1, -1)` satisfy `Pr[c_1 ≠ c_2] = 1/2`, yet the
midpoint hypothesis `h = (1, 1, 1, -1)` has `Pr[h ≠ c_1] = 1/4` AND `Pr[h ≠ c_2] = 1/4`. -/
theorem erratum_e003_lemma5_3_two_concept_midpoint :
    let D : FiniteDist (Fin 4) :=
      ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩
    let c1 : Fin 4 → ℝ := fun _ => 1
    let c2 : Fin 4 → ℝ := fun x => if x.1 < 2 then 1 else -1
    let h : Fin 4 → ℝ := fun x => if x.1 < 3 then 1 else -1
    signDisagree D c1 c2 = 1 / 2 ∧
    signDisagree D h c1 = 1 / 4 ∧
    signDisagree D h c2 = 1 / 4 := by
  dsimp only [signDisagree]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_four] <;> norm_num

/-- **Repaired Lemma 5.3, Form 1 (Constant-error two-concept lower bound)**:
For any two distinct concepts `c_1, c_2` in a `WeakSQWitness D d` (`d ≥ 1`), every hypothesis `h`
incurs disagreement at least `1/4 - 1/(4d)` on at least one of `{c_1, c_2}`. -/
theorem lemma5_3_two_concept_error_lower_bound {X : Type*} [Fintype X] {D : FiniteDist X}
    {d : ℕ} (W : WeakSQWitness D d) {i j : Fin d} (hij : i ≠ j)
    (h : X → ℝ)
    [DecidablePred fun x => h x ≠ W.concept i x]
    [DecidablePred fun x => h x ≠ W.concept j x] :
    1 / 4 - 1 / (4 * (d : ℝ)) ≤ max (signDisagree D h (W.concept i)) (signDisagree D h (W.concept j)) := by
  classical
  have htri : signDisagree D (W.concept i) (W.concept j) ≤
      signDisagree D h (W.concept i) + signDisagree D h (W.concept j) := by
    unfold signDisagree
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn := D.nonneg x
    by_cases h1 : h x ≠ W.concept i x <;> by_cases h2 : h x ≠ W.concept j x <;>
      by_cases h3 : W.concept i x ≠ W.concept j x
    · rw [ite_eq_left h3, ite_eq_left h1, ite_eq_left h2]; linarith
    · rw [ite_eq_right h3, ite_eq_left h1, ite_eq_left h2]; linarith
    · rw [ite_eq_left h3, ite_eq_left h1, ite_eq_right h2, add_zero]
    · rw [ite_eq_right h3, ite_eq_left h1, ite_eq_right h2, add_zero]; exact hnn
    · rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right h3, ite_eq_right h1, ite_eq_left h2, zero_add]; exact hnn
    · exfalso; push Not at h1 h2; exact h3 (h1.symm.trans h2)
    · rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2, add_zero]
  have hcij := W.corr_le i j hij
  have hdisj := signDisagree_eq_half_sub_corr D (W.concept i) (W.concept j)
    (W.sign_valued i) (W.sign_valued j)
  have hcorr_le : signCorr D (W.concept i) (W.concept j) ≤ 1 / (d : ℝ) := (abs_le.mp hcij).2
  have hsum_ge : 1 / 2 - 1 / (2 * (d : ℝ)) ≤
      signDisagree D h (W.concept i) + signDisagree D h (W.concept j) := by
    have h1 : 1 / 2 - 1 / (2 * (d : ℝ)) ≤ (1 - signCorr D (W.concept i) (W.concept j)) / 2 := by
      have : (1 - 1 / (d : ℝ)) / 2 = 1 / 2 - 1 / (2 * (d : ℝ)) := by ring
      linarith
    linarith
  have hhalf : 2 * (1 / 4 - 1 / (4 * (d : ℝ))) = 1 / 2 - 1 / (2 * (d : ℝ)) := by ring
  have hmax := le_max_left (signDisagree D h (W.concept i)) (signDisagree D h (W.concept j))
  have hmax2 := le_max_right (signDisagree D h (W.concept i)) (signDisagree D h (W.concept j))
  linarith

/-- **Bessel / Cauchy-Schwarz correlation bound for `WeakSQDIM`**:
For ANY subset `S ⊆ Fin d` of a `WeakSQWitness D d` and ANY `{-1, 1}`-valued hypothesis `h`,
`∑_{i ∈ S} (E_D[h · c_i])^2 ≤ 1 + |S| / d`.
Hence if `S` is nonempty, some `i ∈ S` has `|E_D[h · c_i]| ≤ √(1 / |S| + 1 / d)`, and thus
`Pr_D[h ≠ c_i] ≥ 1/2 - (1/2) √(1 / |S| + 1 / d)`. -/
theorem lemma5_3_bessel_correlation_bound {X : Type*} [Fintype X] {D : FiniteDist X}
    {d : ℕ} (hd : 0 < d) (W : WeakSQWitness D d) (S : Finset (Fin d))
    (h : X → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    ∑ i ∈ S, signCorr D h (W.concept i) ^ 2 ≤ 1 + (S.card : ℝ) / (d : ℝ) := by
  let α : Fin d → ℝ := fun i => signCorr D h (W.concept i)
  let A : ℝ := ∑ i ∈ S, α i ^ 2
  by_cases hA0 : A = 0
  · rw [show ∑ i ∈ S, signCorr D h (W.concept i) ^ 2 = A from rfl, hA0]
    positivity
  have hA_pos : 0 < A := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hA0)
  -- Step 1: A = E_D[h(x) * ∑_{i ∈ S} α_i c_i(x)]
  let g : X → ℝ := fun x => ∑ i ∈ S, α i * W.concept i x
  have hA_eq : A = ∑ x : X, D.prob x * (h x * g x) := by
    dsimp only [A, g, α, signCorr]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  -- Step 2: Cauchy-Schwarz A^2 ≤ (∑_x D(x) h(x)^2) * (∑_x D(x) g(x)^2) = ∑_x D(x) g(x)^2
  have hCS : A ^ 2 ≤ ∑ x : X, D.prob x * g x ^ 2 := by
    have h1 : (∑ x : X, (Real.sqrt (D.prob x) * h x) * (Real.sqrt (D.prob x) * g x)) ^ 2 ≤
        (∑ x : X, (Real.sqrt (D.prob x) * h x) ^ 2) *
          (∑ x : X, (Real.sqrt (D.prob x) * g x) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x => Real.sqrt (D.prob x) * h x) (fun x => Real.sqrt (D.prob x) * g x)
    have hlhs : ∑ x : X, (Real.sqrt (D.prob x) * h x) * (Real.sqrt (D.prob x) * g x) = A := by
      rw [hA_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsq : Real.sqrt (D.prob x) * Real.sqrt (D.prob x) = D.prob x :=
        Real.mul_self_sqrt (D.nonneg x)
      calc (Real.sqrt (D.prob x) * h x) * (Real.sqrt (D.prob x) * g x)
          = (Real.sqrt (D.prob x) * Real.sqrt (D.prob x)) * (h x * g x) := by ring
        _ = D.prob x * (h x * g x) := by rw [hsq]
    have hnorm_h : ∑ x : X, (Real.sqrt (D.prob x) * h x) ^ 2 = 1 := by
      have hpt (x : X) : (Real.sqrt (D.prob x) * h x) ^ 2 = D.prob x := by
        rw [mul_pow, Real.sq_sqrt (D.nonneg x)]
        rcases hh x with hx | hx <;> simp [hx]
      simp_rw [hpt, D.sum_one]
    have hnorm_g : ∑ x : X, (Real.sqrt (D.prob x) * g x) ^ 2 = ∑ x : X, D.prob x * g x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (D.nonneg x)]
    rw [hlhs, hnorm_h, one_mul, hnorm_g] at h1
    exact h1
  -- Step 3: Expand ∑_x D(x) g(x)^2 = ∑_{i, j ∈ S} α_i α_j E_D[c_i c_j] ≤ A + (1/d)(∑ |α_i|)^2 ≤ (1 + |S|/d) A
  have hexpand : ∑ x : X, D.prob x * g x ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, α i * α j * signCorr D (W.concept i) (W.concept j) := by
    dsimp only [g, signCorr]
    have hsq (x : X) : D.prob x * (∑ i ∈ S, α i * W.concept i x) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, α i * α j * (D.prob x * (W.concept i x * W.concept j x)) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  have hdiag (i : Fin d) : signCorr D (W.concept i) (W.concept i) = 1 := by
    unfold signCorr
    have hpt (x : X) : D.prob x * (W.concept i x * W.concept i x) = D.prob x := by
      rcases W.sign_valued i x with hx | hx <;> simp [hx]
    simp_rw [hpt, D.sum_one]
  have hbound : ∑ i ∈ S, ∑ j ∈ S, α i * α j * signCorr D (W.concept i) (W.concept j) ≤
      A + (1 / (d : ℝ)) * (∑ i ∈ S, |α i|) ^ 2 := by
    have hpt (i j : Fin d) :
        α i * α j * signCorr D (W.concept i) (W.concept j) ≤
          (if i = j then α i ^ 2 else 0) + (1 / (d : ℝ)) * (|α i| * |α j|) := by
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, hdiag, mul_one, ← sq]
        have : 0 ≤ (1 / (d : ℝ)) * (|α i| * |α i|) := by positivity
        linarith
      · rw [ite_eq_right hij, zero_add]
        have h1 : α i * α j * signCorr D (W.concept i) (W.concept j) ≤
            |α i * α j * signCorr D (W.concept i) (W.concept j)| := le_abs_self _
        rw [abs_mul, abs_mul] at h1
        have h2 := W.corr_le i j hij
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg (α i)) (abs_nonneg (α j)))
        linarith
    calc ∑ i ∈ S, ∑ j ∈ S, α i * α j * signCorr D (W.concept i) (W.concept j)
        ≤ ∑ i ∈ S, ∑ j ∈ S, ((if i = j then α i ^ 2 else 0) + (1 / (d : ℝ)) * (|α i| * |α j|)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = (∑ i ∈ S, ∑ j ∈ S, if i = j then α i ^ 2 else 0) +
            ∑ i ∈ S, ∑ j ∈ S, (1 / (d : ℝ)) * (|α i| * |α j|) := by
          simp_rw [Finset.sum_add_distrib]
      _ = A + (1 / (d : ℝ)) * (∑ i ∈ S, |α i|) ^ 2 := by
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_ite_eq, ite_eq_left hi]
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  have hl1_sq : (∑ i ∈ S, |α i|) ^ 2 ≤ (S.card : ℝ) * A := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |α i|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
    exact h
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hA_sq : A ^ 2 ≤ (1 + (S.card : ℝ) / (d : ℝ)) * A := by
    have h1 : A ^ 2 ≤ A + (1 / (d : ℝ)) * ((S.card : ℝ) * A) := by
      have hmul := mul_le_mul_of_nonneg_left hl1_sq (show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity)
      linarith [hCS, hexpand, hbound]
    have h2 : A + (1 / (d : ℝ)) * ((S.card : ℝ) * A) = (1 + (S.card : ℝ) / (d : ℝ)) * A := by ring
    linarith
  nlinarith

/-- **Repaired Lemma 5.3, Form 2 (Weak-learning `1/2 - γ` QSQ lower bound)**:
For ANY `T`-query adaptive QSQ learner with tolerance `τ ≥ 1/M`, if `S` is the adversarial
surviving set (`d ≤ M^T * |S|`), then for ANY output hypothesis `h` there exists a surviving
concept `c_i` (`i ∈ S`, consistent with all `T` queries) whose disagreement satisfies
`Pr_D[h ≠ c_i] ≥ 1/2 - (1/2) √(1 / |S| + 1 / d)`.
In particular, achieving worst-case error `< 1/2 - γ` requires `M^T ≥ d * (4 γ^2 - 1/d)`
(i.e. `T ≥ log_M(d / k) = Ω(log_{1/τ} d)` whenever `1/k + 1/d ≤ 4 γ^2`). -/
theorem lemma5_3_weak_learning_error_lower_bound {X : Type*} [Fintype X] {D : FiniteDist X}
    {d : ℕ} (hd : 0 < d) (W : WeakSQWitness D d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (h : X → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1)
    [∀ i, DecidablePred fun x => h x ≠ W.concept i x] :
    ∃ i ∈ S,
      1 / 2 - (1 / 2) * Real.sqrt (1 / (S.card : ℝ) + 1 / (d : ℝ)) ≤
        signDisagree D h (W.concept i) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hb := lemma5_3_bessel_correlation_bound hd W S h hh
  have hex : ∃ i ∈ S, signCorr D h (W.concept i) ^ 2 ≤ 1 / (S.card : ℝ) + 1 / (d : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ _i ∈ S, (1 / (S.card : ℝ) + 1 / (d : ℝ)) <
        ∑ i ∈ S, signCorr D h (W.concept i) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hS hnone
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have heq : (S.card : ℝ) * (1 / (S.card : ℝ) + 1 / (d : ℝ)) = 1 + (S.card : ℝ) / (d : ℝ) := by
      field_simp [hS_pos.ne']
    linarith
  rcases hex with ⟨i, hiS, hsq⟩
  refine ⟨i, hiS, ?_⟩
  have hcorr_le : signCorr D h (W.concept i) ≤ Real.sqrt (1 / (S.card : ℝ) + 1 / (d : ℝ)) := by
    calc signCorr D h (W.concept i)
        ≤ |signCorr D h (W.concept i)| := le_abs_self _
      _ = Real.sqrt (signCorr D h (W.concept i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (1 / (S.card : ℝ) + 1 / (d : ℝ)) := Real.sqrt_le_sqrt hsq
  have hdis := signDisagree_eq_half_sub_corr D h (W.concept i) hh (W.sign_valued i)
  linarith

/-! ## Section 5.1: One-Way Communication Complexity (Lemmas 5.4 & 5.5) -/

/-- **Lemma 5.4 (One-way product-distribution communication protocol from a QSQ learner)**:
Suppose a `Q`-query QSQ learner with tolerance `τ ≥ 1 / M` outputs, for every concept `c ∈ C`
and valid `τ`-accurate responses `α : Fin Q → ℝ` to expectations `val c : Fin Q → [-1, 1]`, a
hypothesis `h(α)` achieving `Pr_{x ∼ µ_2}[h(α)(x) = c(x)] ≥ 1/2 + γ`.
Then Alice sends the quantized grid indices `msg c : Fin Q → Fin M` (total message alphabet size
`M^Q`, i.e., `Q ⌈log_2 M⌉` bits), Bob reconstructs `α_q = gridCenter M (msg c q)`, and under ANY
product distribution `µ_1 × µ_2`, the protocol succeeds with probability at least `1/2 + γ`. -/
theorem lemma5_4_one_way_comm_from_qsq {C X : Type*} [Fintype C] [Fintype X]
    (mu1 : FiniteDist C) (mu2 : FiniteDist X) {Q M : ℕ} (hM : 0 < M) {γ τ : ℝ}
    (hτ : 1 / (M : ℝ) ≤ τ)
    (val : C → Fin Q → ℝ) (hval : ∀ c q, -1 ≤ val c q ∧ val c q ≤ 1)
    (learner : (Fin Q → ℝ) → X → Bool) (concept : C → X → Bool)
    (hQSQ : ∀ (c : C) (α : Fin Q → ℝ),
      (∀ q : Fin Q, |α q - val c q| ≤ τ) →
      1 / 2 + γ ≤ ∑ x : X, if learner α x = concept c x then mu2.prob x else 0) :
    ∃ (aliceMsg : C → Fin Q → Fin M) (bobOut : (Fin Q → Fin M) → X → Bool),
      1 / 2 + γ ≤ ∑ c : C, ∑ x : X,
        if bobOut (aliceMsg c) x = concept c x then mu1.prob c * mu2.prob x else 0 := by
  have hex (c : C) (q : Fin Q) : ∃ j : Fin M, |gridCenter M j - val c q| ≤ 1 / (M : ℝ) := by
    rcases exists_gridCenter_close hM (hval c q).1 (hval c q).2 with ⟨j, hj⟩
    exact ⟨j, by rwa [abs_sub_comm]⟩
  choose aliceMsg hclose using hex
  let bobOut : (Fin Q → Fin M) → X → Bool := fun m => learner (fun q => gridCenter M (m q))
  refine ⟨aliceMsg, bobOut, ?_⟩
  have hper_c (c : C) :
      1 / 2 + γ ≤ ∑ x : X, if bobOut (aliceMsg c) x = concept c x then mu2.prob x else 0 :=
    hQSQ c (fun q => gridCenter M (aliceMsg c q)) fun q => (hclose c q).trans hτ
  calc 1 / 2 + γ
      = (∑ c : C, mu1.prob c) * (1 / 2 + γ) := by rw [mu1.sum_one, one_mul]
    _ = ∑ c : C, mu1.prob c * (1 / 2 + γ) := Finset.sum_mul _ _ _
    _ ≤ ∑ c : C, mu1.prob c *
          (∑ x : X, if bobOut (aliceMsg c) x = concept c x then mu2.prob x else 0) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hper_c c) (mu1.nonneg c)
    _ = ∑ c : C, ∑ x : X,
          if bobOut (aliceMsg c) x = concept c x then mu1.prob c * mu2.prob x else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

/-- **Lemma 5.5 (Discrepancy lower bound via Sherstov [She08] + Klauck [Kla07])**:
If `1 / disc ≥ (1/2) √d` (Sherstov's discrepancy upper bound from `WeakSQDIM(C) = d`) and
`Qcomm ≥ log_2(γ / disc)` (Klauck's quantum one-way lower bound), then
`Qcomm ≥ log_2((γ / 2) √d)`. -/
theorem lemma5_5_discrepancy_lower_bound {d γ disc Qcomm : ℝ}
    (hd : 0 < d) (hγ : 0 < γ)
    (hSherstov : (1 / 2 : ℝ) * Real.sqrt d ≤ 1 / disc)
    (hKlauck : Real.log (γ / disc) / Real.log 2 ≤ Qcomm) :
    Real.log ((γ / 2) * Real.sqrt d) / Real.log 2 ≤ Qcomm := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg_pos : 0 < (γ / 2) * Real.sqrt d := by positivity
  have harg_le : (γ / 2) * Real.sqrt d ≤ γ / disc := by
    have hmul := mul_le_mul_of_nonneg_left hSherstov hγ.le
    calc (γ / 2) * Real.sqrt d = γ * ((1 / 2 : ℝ) * Real.sqrt d) := by ring
      _ ≤ γ * (1 / disc) := hmul
      _ = γ / disc := by ring
  have hlog_le : Real.log ((γ / 2) * Real.sqrt d) ≤ Real.log (γ / disc) :=
    Real.log_le_log harg_pos harg_le
  exact (div_le_div_of_nonneg_right hlog_le hlog2.le).trans hKlauck

/-- **Section 5.1 Parity small-error separation (pp. 15–16)**:
For `PARITY_n` (`WeakSQDIM = 2^n`, `VC = n`) at `γ = 2^{-n/3}`, Lemma 5.5 gives
`log_2((γ / 2) √(2^n)) = n / 6 - 1` (linear in `n`), whereas Eq. (11)'s VC-dimension bound
scales as `γ^2 · n = n / 2^{2n/3}` (exponentially small in `n`). -/
theorem lemma5_5_parity_small_error_separation (n : ℕ) :
    let d : ℝ := (2 : ℝ) ^ n
    let γ : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 3)
    Real.log ((γ / 2) * Real.sqrt d) / Real.log 2 = (n : ℝ) / 6 - 1 := by
  dsimp only
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsqrt : Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
    congr 1; ring
  have hpow : (2 : ℝ) ^ (-(n : ℝ) / 3) / 2 * (2 : ℝ) ^ ((n : ℝ) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 6 - 1) := by
    rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
    congr 1; ring
  rw [hsqrt, hpow, Real.log_rpow h2pos]
  field_simp [hlog2]

/-- Uniform distribution on `{0, 1}^n` (`BitStr n`). -/
def uniformBitStrDist (n : ℕ) : FiniteDist (BitStr n) where
  prob := fun _ => ((2 : ℝ) ^ n)⁻¹
  nonneg := fun _ => by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)

/-- **Lemma 5.3 tightness for `PARITY_n` (p. 14)**:
The `2^n` parity functions `{χ_S : S ∈ {0, 1}^n}` are pairwise orthogonal under the uniform
distribution on `{0, 1}^n` (`E_U[χ_S χ_T] = 0` for `S ≠ T`), witnessing `WeakSQDIM(PARITY_n, U_n) ≥ 2^n`. -/
theorem parity_weakSQWitness (n : ℕ) :
    Nonempty (WeakSQWitness (uniformBitStrDist n) (2 ^ n)) := by
  have hcard : Fintype.card (BitStr n) = 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  let e : Fin (2 ^ n) ≃ BitStr n := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨fun i => chi (e i), ?_, ?_⟩⟩
  · intro i x
    have hsq : chi (e i) x ^ 2 = 1 := chi_sq (e i) x
    have hmul : (chi (e i) x - 1) * (chi (e i) x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro i j hij
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    have hcorr : signCorr (uniformBitStrDist n) (chi (e i)) (chi (e j)) = 0 := by
      unfold signCorr uniformBitStrDist
      dsimp only
      rw [← Finset.mul_sum, sum_chi_mul, ite_eq_right hne, mul_zero]
    rw [hcorr, abs_zero]
    positivity

end QatlibQuantumMachineLearning.Papers.QStatQuery20
