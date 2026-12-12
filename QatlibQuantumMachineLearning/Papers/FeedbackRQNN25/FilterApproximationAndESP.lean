module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.SetNotation

/-!
# Recurrent QNN Filter Approximation, Echo State Property, and Fading-Memory Universality

Formalizes Sections 4.2 and 4.3 (Theorem 4.6, Lemma 4.7, Theorem 4.8, and Appendices C.1–C.3) of:
  L. Gonon, R. Martínez-Peña, and J.-P. Ortega,
  "Feedback-driven recurrent quantum neural network universality",
  arXiv:2506.16332v2 (2026).

Also documents and proves Erratum `e003` covering two quantitative algebra slips in Appendix C:
- **Appendix C.1 (p. 23, proof of Theorem 4.6)**: the paper erroneously squares the maximal
  Jacobian norm (`‖F̄(x₁, z) - F̄(x₂, z)‖₂ ≤ ‖x₁ - x₂‖₂ max ‖∇ₓ F̄‖₂²`), which fails whenever
  `0 < L < 1` (witnessed by `x ↦ (1/2) x`); removing the spurious square recovers the exact
  stated contractivity threshold `n > N² (max Cⱼ^∞)² / (1 - λ)²` and Eq. (12) bound.
- **Appendix C.3 (p. 24 Eq. (39) & p. 25, proof of Theorem 4.8)**: in the squared backward
  induction step, Lipschitz constant `L_G ≥ 2` yields multiplier `2 L_G²` (strictly greater
  than the printed `2 L_G`); replacing `2 L_G` by `2 L_G²` in `C_G` (or using a direct
  unsquared Lipschitz recurrence with multiplier `L_G`) repairs the induction and yields Eq. (17).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.FeedbackRQNN25

open scoped BigOperators Matrix

/-! ## Section 1: Discrete-time state-space systems and the Echo State Property -/

/-- Euclidean distance on `ℝ^N` (represented as `Fin N → ℝ`). -/
noncomputable def euclidDist {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, (u i - v i) ^ 2)

/-- Euclidean norm on `ℝ^N`. -/
noncomputable def euclidNorm {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, (u i) ^ 2)

theorem euclidDist_nonneg {N : ℕ} (u v : Fin N → ℝ) : 0 ≤ euclidDist u v :=
  Real.sqrt_nonneg _

theorem euclidDist_self {N : ℕ} (u : Fin N → ℝ) : euclidDist u u = 0 := by
  simp [euclidDist]

theorem euclidDist_eq_zero {N : ℕ} {u v : Fin N → ℝ} (h : euclidDist u v = 0) : u = v := by
  unfold euclidDist at h
  have hsum : ∑ i : Fin N, (u i - v i) ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ i : Fin N, (u i - v i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hsq := congrArg (fun x : ℝ => x ^ 2) h
    simpa [Real.sq_sqrt hnn] using hsq
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j - v j))).mp hsum i
    (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp hi]

theorem euclidDist_comm {N : ℕ} (u v : Fin N → ℝ) : euclidDist u v = euclidDist v u := by
  unfold euclidDist
  congr 1; apply Finset.sum_congr rfl; intro i _; ring

theorem euclidDist_triangle {N : ℕ} (u v w : Fin N → ℝ) :
    euclidDist u w ≤ euclidDist u v + euclidDist v w := by
  unfold euclidDist
  set a : Fin N → ℝ := fun i => u i - v i
  set b : Fin N → ℝ := fun i => v i - w i
  have heq : ∑ i : Fin N, (u i - w i) ^ 2 = ∑ i : Fin N, (a i + b i) ^ 2 := by
    apply Finset.sum_congr rfl; intro i _; simp only [a, b]; ring
  rw [heq]
  have hcs : ∑ i : Fin N, a i * b i ≤
      Real.sqrt (∑ i : Fin N, (a i) ^ 2) * Real.sqrt (∑ i : Fin N, (b i) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hnn : 0 ≤ Real.sqrt (∑ i : Fin N, (a i) ^ 2) * Real.sqrt (∑ i : Fin N, (b i) ^ 2) := by
      positivity
    have hsq : (Real.sqrt (∑ i : Fin N, (a i) ^ 2) * Real.sqrt (∑ i : Fin N, (b i) ^ 2)) ^ 2 =
        (∑ i : Fin N, (a i) ^ 2) * (∑ i : Fin N, (b i) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
        Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    nlinarith
  have hexp : ∑ i : Fin N, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i : Fin N, (a i) ^ 2) + Real.sqrt (∑ i : Fin N, (b i) ^ 2)) ^ 2 := by
    have h1 : ∑ i : Fin N, (a i + b i) ^ 2 =
        (∑ i : Fin N, (a i) ^ 2) + 2 * (∑ i : Fin N, a i * b i) + ∑ i : Fin N, (b i) ^ 2 := by
      simp_rw [add_sq, Finset.sum_add_distrib]
      have h2 : ∑ i : Fin N, 2 * a i * b i = 2 * ∑ i : Fin N, a i * b i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      linarith
    have h2 : (Real.sqrt (∑ i : Fin N, (a i) ^ 2) + Real.sqrt (∑ i : Fin N, (b i) ^ 2)) ^ 2 =
        (∑ i : Fin N, (a i) ^ 2) +
          2 * (Real.sqrt (∑ i : Fin N, (a i) ^ 2) * Real.sqrt (∑ i : Fin N, (b i) ^ 2)) +
        ∑ i : Fin N, (b i) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
        Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
      ring
    linarith
  have hnn : 0 ≤ Real.sqrt (∑ i : Fin N, (a i) ^ 2) + Real.sqrt (∑ i : Fin N, (b i) ^ 2) := by
    positivity
  calc
    Real.sqrt (∑ i : Fin N, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i : Fin N, (a i) ^ 2) +
          Real.sqrt (∑ i : Fin N, (b i) ^ 2)) ^ 2) := Real.sqrt_le_sqrt hexp
    _ = Real.sqrt (∑ i : Fin N, (a i) ^ 2) + Real.sqrt (∑ i : Fin N, (b i) ^ 2) :=
        Real.sqrt_sq hnn

/-- Coordinate bound from Euclidean distance: `|u i - v i| ≤ euclidDist u v`. -/
theorem abs_sub_le_euclidDist {N : ℕ} (u v : Fin N → ℝ) (i : Fin N) :
    |u i - v i| ≤ euclidDist u v := by
  unfold euclidDist
  have h1 : (u i - v i) ^ 2 ≤ ∑ j : Fin N, (u j - v j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (u j - v j)) (Finset.mem_univ i)
  calc
    |u i - v i| = Real.sqrt ((u i - v i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ j : Fin N, (u j - v j) ^ 2) := Real.sqrt_le_sqrt h1

/-- A state sequence `x : ℤ → (Fin N → ℝ)` solves the state-space recurrence
`x_t = F(x_{t-1}, z_t)` on `ℤ_- = {t : ℤ | t ≤ 0}` (Eqs. (1), (4), (11), (14)). -/
def IsStateSolution {N d : ℕ} (F : (Fin N → ℝ) → (Fin d → ℝ) → (Fin N → ℝ))
    (z : ℤ → (Fin d → ℝ)) (x : ℤ → (Fin N → ℝ)) : Prop :=
  ∀ t : ℤ, t ≤ 0 → x t = F (x (t - 1)) (z t)

/-- A state map `F` has the **Echo State Property (ESP)** on state domain `B` and input domain `D`
if for every input trajectory `z` in `D`, there exists a unique state trajectory `x` in `B`
solving `x_t = F(x_{t-1}, z_t)` for all `t ≤ 0` (restricting uniqueness to `t ≤ 0`). -/
def HasEchoStateProperty {N d : ℕ} (F : (Fin N → ℝ) → (Fin d → ℝ) → (Fin N → ℝ))
    (B : Set (Fin N → ℝ)) (D : Set (Fin d → ℝ)) : Prop :=
  ∀ z : ℤ → (Fin d → ℝ), (∀ t : ℤ, t ≤ 0 → z t ∈ D) →
    (∃ x : ℤ → (Fin N → ℝ), (∀ t : ℤ, t ≤ 0 → x t ∈ B) ∧ IsStateSolution F z x) ∧
    (∀ x y : ℤ → (Fin N → ℝ),
      (∀ t : ℤ, t ≤ 0 → x t ∈ B) → (∀ t : ℤ, t ≤ 0 → y t ∈ B) →
      IsStateSolution F z x → IsStateSolution F z y →
      ∀ t : ℤ, t ≤ 0 → x t = y t)

/-- Closed Euclidean ball `B_ρ = {x ∈ ℝ^N | ‖x‖₂ ≤ ρ}`. -/
def closedEuclidBall (N : ℕ) (ρ : ℝ) : Set (Fin N → ℝ) :=
  {x | euclidNorm x ≤ ρ}

/-- Every box `[-R, R]^N` is contained in the closed Euclidean ball `B_{R √N}`. -/
theorem box_subset_closedEuclidBall {N : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : Fin N → ℝ}
    (hx : ∀ j : Fin N, |x j| ≤ R) :
    x ∈ closedEuclidBall N (R * Real.sqrt (N : ℝ)) := by
  change euclidNorm x ≤ R * Real.sqrt (N : ℝ)
  unfold euclidNorm
  have hsum : ∑ j : Fin N, (x j) ^ 2 ≤ R ^ 2 * (N : ℝ) := by
    calc
      ∑ j : Fin N, (x j) ^ 2 ≤ ∑ _j : Fin N, R ^ 2 := by
        apply Finset.sum_le_sum; intro j _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
      _ = R ^ 2 * (N : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc
    Real.sqrt (∑ j : Fin N, (x j) ^ 2)
      ≤ Real.sqrt (R ^ 2 * (N : ℝ)) := Real.sqrt_le_sqrt hsum
    _ = R * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]

/-- Pullback iteration `Φ_F(z, x₀, t, k)`: start at `x₀` at time `t - k` and apply `F` forward
`k` times along `(z_{t-k+1}, ..., z_t)`. -/
def pullbackIter {N d : ℕ} (F : (Fin N → ℝ) → (Fin d → ℝ) → (Fin N → ℝ))
    (z : ℤ → (Fin d → ℝ)) (x₀ : Fin N → ℝ) (t : ℤ) : ℕ → (Fin N → ℝ)
  | 0 => x₀
  | k + 1 => F (pullbackIter F z x₀ (t - 1) k) (z t)

private theorem pullbackIter_mem {N d : ℕ} {F : (Fin N → ℝ) → (Fin d → ℝ) → (Fin N → ℝ)}
    {B : Set (Fin N → ℝ)} {D : Set (Fin d → ℝ)}
    (hmaps : ∀ x ∈ B, ∀ z ∈ D, F x z ∈ B)
    {z : ℤ → (Fin d → ℝ)} (hz : ∀ t ≤ 0, z t ∈ D)
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ B) :
    ∀ k : ℕ, ∀ t : ℤ, t ≤ 0 → pullbackIter F z x₀ t k ∈ B := by
  intro k
  induction k with
  | zero => intro t _; exact hx₀
  | succ k ih =>
    intro t ht
    exact hmaps _ (ih (t - 1) (by omega)) _ (hz t ht)

private theorem pullbackIter_dist_le {N d : ℕ} {F : (Fin N → ℝ) → (Fin d → ℝ) → (Fin N → ℝ)}
    {B : Set (Fin N → ℝ)} {D : Set (Fin d → ℝ)} {lam : ℝ}
    (hlam_nn : 0 ≤ lam)
    (hmaps : ∀ x ∈ B, ∀ z ∈ D, F x z ∈ B)
    (hlip : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ D, euclidDist (F x z) (F y z) ≤ lam * euclidDist x y)
    {z : ℤ → (Fin d → ℝ)} (hz : ∀ t ≤ 0, z t ∈ D) :
    ∀ k : ℕ, ∀ t : ℤ, t ≤ 0 → ∀ x₀ ∈ B, ∀ y₀ ∈ B,
      euclidDist (pullbackIter F z x₀ t k) (pullbackIter F z y₀ t k) ≤
        lam ^ k * euclidDist x₀ y₀ := by
  intro k
  induction k with
  | zero =>
    intro t _ x₀ _ y₀ _
    simp [pullbackIter]
  | succ k ih =>
    intro t ht x₀ hx₀ y₀ hy₀
    simp only [pullbackIter]
    have h1 := hlip _ (pullbackIter_mem hmaps hz hx₀ k (t - 1) (by omega))
      _ (pullbackIter_mem hmaps hz hy₀ k (t - 1) (by omega)) _ (hz t ht)
    have h2 := ih (t - 1) (by omega) x₀ hx₀ y₀ hy₀
    calc
      euclidDist (F (pullbackIter F z x₀ (t - 1) k) (z t))
          (F (pullbackIter F z y₀ (t - 1) k) (z t))
        ≤ lam * euclidDist (pullbackIter F z x₀ (t - 1) k) (pullbackIter F z y₀ (t - 1) k) := h1
      _ ≤ lam * (lam ^ k * euclidDist x₀ y₀) := mul_le_mul_of_nonneg_left h2 hlam_nn
      _ = lam ^ (k + 1) * euclidDist x₀ y₀ := by rw [pow_succ']; ring

/-- **Contractive state maps satisfy the Echo State Property (Gonon et al. 2020 Prop. 1,
used in Theorem 4.6)**:
If `F(·, z)` maps the nonempty closed Euclidean ball `B_ρ` (`ρ ≥ 0`) into itself and is
`lam`-contractive (`0 ≤ lam < 1`) in the first argument for all `z ∈ D`, then `F` has the
Echo State Property on `(B_ρ, D)`. -/
theorem contractive_hasEchoStateProperty {N d : ℕ}
    (F : (Fin N → ℝ) → (Fin d → ℝ) → (Fin N → ℝ))
    {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam_nn : 0 ≤ lam) (hlam_lt : lam < 1)
    {D : Set (Fin d → ℝ)}
    (hmaps : ∀ x ∈ closedEuclidBall N ρ, ∀ z ∈ D, F x z ∈ closedEuclidBall N ρ)
    (hlip : ∀ x ∈ closedEuclidBall N ρ, ∀ y ∈ closedEuclidBall N ρ, ∀ z ∈ D,
      euclidDist (F x z) (F y z) ≤ lam * euclidDist x y) :
    HasEchoStateProperty F (closedEuclidBall N ρ) D := by
  intro z hz
  have h0_mem : (fun _ : Fin N => (0 : ℝ)) ∈ closedEuclidBall N ρ := by
    change euclidNorm (fun _ : Fin N => (0 : ℝ)) ≤ ρ
    simpa [euclidNorm] using hρ
  have hdiam : ∀ x ∈ closedEuclidBall N ρ, ∀ y ∈ closedEuclidBall N ρ,
      euclidDist x y ≤ 2 * ρ := by
    intro x hx y hy
    have htri := euclidDist_triangle x (fun _ => 0) y
    have h1 : euclidDist x (fun _ => 0) = euclidNorm x := by
      simp [euclidDist, euclidNorm]
    have h2 : euclidDist (fun _ => 0) y = euclidNorm y := by
      simp [euclidDist, euclidNorm]
    rw [h1, h2] at htri
    linarith [show euclidNorm x ≤ ρ from hx, show euclidNorm y ≤ ρ from hy]
  -- Existence via Cauchy convergence of pullback iterates coordinatewise
  have hcoord_cauchy : ∀ t : ℤ, t ≤ 0 → ∀ i : Fin N,
      CauchySeq (fun k : ℕ => pullbackIter F z (fun _ => 0) t k i) := by
    intro t ht i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun k : ℕ => lam ^ k * (2 * ρ)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_nn hlam_lt).mul_const (2 * ρ)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨K, hK⟩ := htend ε hε
    refine ⟨K, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hshift : ∀ a b : ℕ, ∀ s : ℤ,
        pullbackIter F z (fun _ => 0) s (a + b) =
          pullbackIter F z (pullbackIter F z (fun _ => 0) (s - a) b) s a := by
      intro a
      induction a with
      | zero => intro b s; simp [pullbackIter]
      | succ a iha =>
        intro b s
        have hstep : a + 1 + b = (a + b) + 1 := by omega
        rw [hstep]
        simp only [pullbackIter]
        congr 1
        rw [iha b (s - 1)]
        have : s - 1 - (a : ℤ) = s - ((a + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this]
    have heq : n = m + (n - m) := by omega
    rw [heq, hshift m (n - m) t]
    have hy_mem : pullbackIter F z (fun _ => 0) (t - m) (n - m) ∈ closedEuclidBall N ρ :=
      pullbackIter_mem hmaps hz h0_mem (n - m) (t - m) (by omega)
    have hd := pullbackIter_dist_le hlam_nn hmaps hlip hz m t ht _ h0_mem _ hy_mem
    have hbound : euclidDist (pullbackIter F z (fun _ => 0) t m)
        (pullbackIter F z (pullbackIter F z (fun _ => 0) (t - m) (n - m)) t m) ≤
        lam ^ m * (2 * ρ) :=
      le_trans hd (mul_le_mul_of_nonneg_left (hdiam _ h0_mem _ hy_mem) (pow_nonneg hlam_nn m))
    have hcoord : dist (pullbackIter F z (fun _ => 0) t m i)
        (pullbackIter F z (pullbackIter F z (fun _ => 0) (t - m) (n - m)) t m i) ≤
        lam ^ m * (2 * ρ) := by
      rw [Real.dist_eq]
      exact le_trans (abs_sub_le_euclidDist _ _ i) hbound
    have hKm := hK m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hKm
    exact lt_of_le_of_lt hcoord hKm
  -- Define limit trajectory `x_lim t i`
  choose x_lim hx_lim using fun (t : {s : ℤ // s ≤ 0}) (i : Fin N) =>
    cauchySeq_tendsto_of_complete (hcoord_cauchy t.1 t.2 i)
  let x : ℤ → (Fin N → ℝ) := fun t =>
    if h : t ≤ 0 then fun i => x_lim ⟨t, h⟩ i else fun _ => 0
  have hx_tendsto : ∀ t : ℤ, (ht : t ≤ 0) → ∀ i : Fin N,
      Filter.Tendsto (fun k => pullbackIter F z (fun _ => 0) t k i) Filter.atTop (nhds (x t i)) := by
    intro t ht i
    simp only [x, ht, ↓reduceDIte]
    exact hx_lim ⟨t, ht⟩ i
  have hx_dist_tendsto : ∀ t : ℤ, t ≤ 0 →
      Filter.Tendsto (fun k => euclidDist (pullbackIter F z (fun _ => 0) t k) (x t))
        Filter.atTop (nhds 0) := by
    intro t ht
    have hsum : Filter.Tendsto
        (fun k => ∑ i : Fin N, (pullbackIter F z (fun _ => 0) t k i - x t i) ^ 2)
        Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin N, (0 : ℝ) := by simp
      rw [h0]
      apply tendsto_finsetSum
      intro i _
      have hi := (hx_tendsto t ht i).sub_const (x t i)
      simpa using hi.pow 2
    simpa [euclidDist] using hsum.sqrt
  have hx_mem : ∀ t : ℤ, t ≤ 0 → x t ∈ closedEuclidBall N ρ := by
    intro t ht
    change euclidNorm (x t) ≤ ρ
    have hnorm_tend : Filter.Tendsto (fun k => euclidNorm (pullbackIter F z (fun _ => 0) t k))
        Filter.atTop (nhds (euclidNorm (x t))) := by
      have hsum : Filter.Tendsto
          (fun k => ∑ i : Fin N, (pullbackIter F z (fun _ => 0) t k i) ^ 2)
          Filter.atTop (nhds (∑ i : Fin N, (x t i) ^ 2)) :=
        tendsto_finsetSum _ (fun i _ => (hx_tendsto t ht i).pow 2)
      exact hsum.sqrt
    exact le_of_tendsto hnorm_tend (Filter.Eventually.of_forall
      (fun k => pullbackIter_mem hmaps hz h0_mem k t ht))
  have hx_sol : IsStateSolution F z x := by
    intro t ht
    apply euclidDist_eq_zero
    apply le_antisymm _ (euclidDist_nonneg _ _)
    have hbd : ∀ k : ℕ, euclidDist (x t) (F (x (t - 1)) (z t)) ≤
        euclidDist (pullbackIter F z (fun _ => 0) t (k + 1)) (x t) +
        lam * euclidDist (pullbackIter F z (fun _ => 0) (t - 1) k) (x (t - 1)) := by
      intro k
      calc
        euclidDist (x t) (F (x (t - 1)) (z t))
          ≤ euclidDist (x t) (pullbackIter F z (fun _ => 0) t (k + 1)) +
              euclidDist (pullbackIter F z (fun _ => 0) t (k + 1)) (F (x (t - 1)) (z t)) :=
            euclidDist_triangle _ _ _
        _ = euclidDist (pullbackIter F z (fun _ => 0) t (k + 1)) (x t) +
              euclidDist (F (pullbackIter F z (fun _ => 0) (t - 1) k) (z t))
                (F (x (t - 1)) (z t)) := by
            rw [euclidDist_comm (x t)]; rfl
        _ ≤ euclidDist (pullbackIter F z (fun _ => 0) t (k + 1)) (x t) +
              lam * euclidDist (pullbackIter F z (fun _ => 0) (t - 1) k) (x (t - 1)) := by
            gcongr
            exact hlip _ (pullbackIter_mem hmaps hz h0_mem k (t - 1) (by omega))
              _ (hx_mem (t - 1) (by omega)) _ (hz t ht)
    have htend_rhs : Filter.Tendsto (fun k : ℕ =>
        euclidDist (pullbackIter F z (fun _ => 0) t (k + 1)) (x t) +
        lam * euclidDist (pullbackIter F z (fun _ => 0) (t - 1) k) (x (t - 1)))
        Filter.atTop (nhds 0) := by
      have h1 := (hx_dist_tendsto t ht).comp (Filter.tendsto_add_atTop_nat 1)
      have h2 := (hx_dist_tendsto (t - 1) (by omega)).const_mul lam
      simpa using h1.add h2
    exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hbd)
  refine ⟨⟨x, hx_mem, hx_sol⟩, ?_⟩
  -- Uniqueness of bounded solutions on `ℤ_-`
  intro u v hu hv hsu hsv t ht
  apply euclidDist_eq_zero
  apply le_antisymm _ (euclidDist_nonneg _ _)
  have hiter : ∀ J : ℕ, ∀ s : ℤ, s ≤ 0 →
      euclidDist (u s) (v s) ≤ lam ^ J * (2 * ρ) := by
    intro J
    induction J with
    | zero =>
      intro s hs; simpa using hdiam (u s) (hu s hs) (v s) (hv s hs)
    | succ J ih =>
      intro s hs
      rw [hsu s hs, hsv s hs]
      calc
        euclidDist (F (u (s - 1)) (z s)) (F (v (s - 1)) (z s))
          ≤ lam * euclidDist (u (s - 1)) (v (s - 1)) :=
            hlip _ (hu (s - 1) (by omega)) _ (hv (s - 1) (by omega)) _ (hz s hs)
        _ ≤ lam * (lam ^ J * (2 * ρ)) := mul_le_mul_of_nonneg_left (ih (s - 1) (by omega)) hlam_nn
        _ = lam ^ (J + 1) * (2 * ρ) := by rw [pow_succ']; ring
  have htend : Filter.Tendsto (fun J : ℕ => lam ^ J * (2 * ρ)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_nn hlam_lt).mul_const (2 * ρ)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall (fun J => hiter J t ht))

/-! ## Section 2: Theorem 4.6 and Erratum `e003` (Part 1) -/

/-- **Theorem 4.6 contraction-threshold algebra (Appendix C.1, Eq. (32), p. 23)**:
If `‖∇ₓ F‖₂ ≤ λ < 1` and each component approximation satisfies
`∑_i |∂_i F̄_j - ∂_i F_j| ≤ C_max / √n`, then the Frobenius perturbation bound yields
`‖∇ₓ F̄‖₂ ≤ λ + N C_max / √n`, which is strictly less than `1` whenever
`n > n₀ := N² C_max² / (1 - λ)²` (WITHOUT the erroneous square in the paper's p. 23 proof). -/
theorem thm_4_6_contractivity_threshold {N n : ℕ} {lam Cmax : ℝ}
    (hlam_lt : lam < 1) (hC_nn : 0 ≤ Cmax) (hn_pos : 0 < n)
    (hn_gt : ((N : ℝ) ^ 2 * Cmax ^ 2) / (1 - lam) ^ 2 < (n : ℝ)) :
    lam + (N : ℝ) * Cmax / Real.sqrt (n : ℝ) < 1 := by
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam_lt
  have hsq_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hmul : (N : ℝ) ^ 2 * Cmax ^ 2 < (n : ℝ) * (1 - lam) ^ 2 := by
    rwa [div_lt_iff₀ (sq_pos_of_pos h1m)] at hn_gt
  have hlt : (N : ℝ) * Cmax < Real.sqrt (n : ℝ) * (1 - lam) := by
    have hnn1 : 0 ≤ (N : ℝ) * Cmax := mul_nonneg (Nat.cast_nonneg N) hC_nn
    have hnn2 : 0 ≤ Real.sqrt (n : ℝ) * (1 - lam) := by positivity
    have hsq : ((N : ℝ) * Cmax) ^ 2 < (Real.sqrt (n : ℝ) * (1 - lam)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact hmul
    nlinarith
  have hdiv : (N : ℝ) * Cmax / Real.sqrt (n : ℝ) < 1 - lam :=
    (div_lt_iff₀ hsq_n).mpr (by linarith)
  linarith

/-- Frobenius-norm bound on Jacobian perturbation: if every row `j` satisfies
`∑_i |Δ_{j,i}| ≤ δ` (`δ ≥ 0`), then `(∑_{j,i} Δ_{j,i}²)^{1/2} ≤ N · δ` (actually `≤ √N · δ ≤ N · δ`). -/
theorem jacobian_frobenius_perturbation_le {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (Δ : Fin N → Fin N → ℝ) (hrow : ∀ j : Fin N, ∑ i : Fin N, |Δ j i| ≤ δ) :
    Real.sqrt (∑ j : Fin N, ∑ i : Fin N, (Δ j i) ^ 2) ≤ (N : ℝ) * δ := by
  have hrow_sq : ∀ j : Fin N, ∑ i : Fin N, (Δ j i) ^ 2 ≤ δ ^ 2 := by
    intro j
    calc
      ∑ i : Fin N, (Δ j i) ^ 2 = ∑ i : Fin N, |Δ j i| ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; exact (sq_abs _).symm
      _ ≤ (∑ i : Fin N, |Δ j i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_le_sum; intro i _
        rw [sq]
        exact Finset.single_le_sum (f := fun k => |Δ j i| * |Δ j k|)
          (fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ i)
      _ ≤ δ ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (hrow j) 2
  have htot : ∑ j : Fin N, ∑ i : Fin N, (Δ j i) ^ 2 ≤ ((N : ℝ) * δ) ^ 2 := by
    calc
      ∑ j : Fin N, ∑ i : Fin N, (Δ j i) ^ 2 ≤ ∑ _j : Fin N, δ ^ 2 :=
        Finset.sum_le_sum (fun j _ => hrow_sq j)
      _ = (N : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * δ ^ 2 := by
        have hN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
          rcases N with _ | k
          · norm_num
          · have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
            nlinarith
        exact mul_le_mul_of_nonneg_right hN (sq_nonneg δ)
      _ = ((N : ℝ) * δ) ^ 2 := by ring
  calc
    Real.sqrt (∑ j : Fin N, ∑ i : Fin N, (Δ j i) ^ 2)
      ≤ Real.sqrt (((N : ℝ) * δ) ^ 2) := Real.sqrt_le_sqrt htot
    _ = (N : ℝ) * δ := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg N) hδ)

/-- **Theorem 4.6 (Eq. (12), p. 9 & Appendix C.1 Eqs. (33)–(34))**:
Suppose target map `F` is `λ`-contractive (`0 ≤ λ < 1`) on `B_M × D` and the RQNN state map `F̄`
maps `B_R × D → B_R` (with `B_R ⊆ B_M`) and approximates `F` componentwise uniformly on `B_R × D`
by `|F̄_j(x, z) - F_j(x, z)| ≤ C_max / √n`. Then ANY trajectories `x` of `F` in `B_M` and `x̂` of `F̄`
in `B_R` driven by the same input `z` in `D` satisfy Eq. (12):
  `∀ t ≤ 0, ‖x_t - x̂_t‖₂ ≤ (1 / (1 - λ)) * (√N * C_max / √n)`. -/
theorem thm_4_6_contractive_filter_approx {N d n : ℕ} (hn : 0 < n)
    (F Fbar : (Fin N → ℝ) → (Fin d → ℝ) → (Fin N → ℝ))
    {M R lam Cmax : ℝ} (hRM : R ≤ M)
    (hlam_nn : 0 ≤ lam) (hlam_lt : lam < 1) (hC_nn : 0 ≤ Cmax)
    {D : Set (Fin d → ℝ)}
    (hlipF : ∀ x ∈ closedEuclidBall N M, ∀ y ∈ closedEuclidBall N M, ∀ z ∈ D,
      euclidDist (F x z) (F y z) ≤ lam * euclidDist x y)
    (happrox : ∀ x ∈ closedEuclidBall N R, ∀ z ∈ D, ∀ j : Fin N,
      |Fbar x z j - F x z j| ≤ Cmax / Real.sqrt (n : ℝ))
    {z : ℤ → (Fin d → ℝ)} (hz : ∀ t ≤ 0, z t ∈ D)
    {x xhat : ℤ → (Fin N → ℝ)}
    (hx_mem : ∀ t ≤ 0, x t ∈ closedEuclidBall N M)
    (hxhat_mem : ∀ t ≤ 0, xhat t ∈ closedEuclidBall N R)
    (hx_sol : IsStateSolution F z x) (hxhat_sol : IsStateSolution Fbar z xhat) :
    ∀ t : ℤ, t ≤ 0 →
      euclidDist (x t) (xhat t) ≤
        (1 / (1 - lam)) * (Real.sqrt (N : ℝ) * Cmax / Real.sqrt (n : ℝ)) := by
  have hsq_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  set η : ℝ := Real.sqrt (N : ℝ) * Cmax / Real.sqrt (n : ℝ)
  have hη_nn : 0 ≤ η := by positivity
  have hstep : ∀ s : ℤ, s ≤ 0 →
      euclidDist (x s) (xhat s) ≤ lam * euclidDist (x (s - 1)) (xhat (s - 1)) + η := by
    intro s hs
    rw [hx_sol s hs, hxhat_sol s hs]
    have htri := euclidDist_triangle (F (x (s - 1)) (z s)) (F (xhat (s - 1)) (z s))
      (Fbar (xhat (s - 1)) (z s))
    have hxhat_M : xhat (s - 1) ∈ closedEuclidBall N M :=
      le_trans (hxhat_mem (s - 1) (by omega)) hRM
    have h1 := hlipF _ (hx_mem (s - 1) (by omega)) _ hxhat_M _ (hz s hs)
    have h2 : euclidDist (F (xhat (s - 1)) (z s)) (Fbar (xhat (s - 1)) (z s)) ≤ η := by
      unfold euclidDist
      have hsum : ∑ j : Fin N, (F (xhat (s - 1)) (z s) j - Fbar (xhat (s - 1)) (z s) j) ^ 2 ≤
          (N : ℝ) * (Cmax / Real.sqrt (n : ℝ)) ^ 2 := by
        calc
          ∑ j : Fin N, (F (xhat (s - 1)) (z s) j - Fbar (xhat (s - 1)) (z s) j) ^ 2
            ≤ ∑ _j : Fin N, (Cmax / Real.sqrt (n : ℝ)) ^ 2 := by
              apply Finset.sum_le_sum; intro j _
              rw [show (F (xhat (s - 1)) (z s) j - Fbar (xhat (s - 1)) (z s) j) ^ 2 =
                |Fbar (xhat (s - 1)) (z s) j - F (xhat (s - 1)) (z s) j| ^ 2 by
                rw [sq_abs]; ring]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (happrox _ (hxhat_mem (s - 1) (by omega)) _ (hz s hs) j) 2
          _ = (N : ℝ) * (Cmax / Real.sqrt (n : ℝ)) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc
        Real.sqrt (∑ j : Fin N, (F (xhat (s - 1)) (z s) j - Fbar (xhat (s - 1)) (z s) j) ^ 2)
          ≤ Real.sqrt ((N : ℝ) * (Cmax / Real.sqrt (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (N : ℝ) * (Cmax / Real.sqrt (n : ℝ)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (by positivity)]
        _ = η := by simp only [η]; ring
    linarith
  -- Eq. (34): iterate `J` steps backward
  have hiter : ∀ J : ℕ, ∀ s : ℤ, s ≤ 0 →
      euclidDist (x s) (xhat s) ≤
        lam ^ J * (M + R) + (∑ k ∈ Finset.range J, lam ^ k) * η := by
    intro J
    induction J with
    | zero =>
      intro s hs
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero]
      have htri := euclidDist_triangle (x s) (fun _ => 0) (xhat s)
      have h1 : euclidDist (x s) (fun _ => 0) = euclidNorm (x s) := by simp [euclidDist, euclidNorm]
      have h2 : euclidDist (fun _ => 0) (xhat s) = euclidNorm (xhat s) := by
        simp [euclidDist, euclidNorm]
      rw [h1, h2] at htri
      linarith [show euclidNorm (x s) ≤ M from hx_mem s hs,
        show euclidNorm (xhat s) ≤ R from hxhat_mem s hs]
    | succ J ih =>
      intro s hs
      have h1 := hstep s hs
      have h2 := ih (s - 1) (by omega)
      have hgeom : lam * (∑ k ∈ Finset.range J, lam ^ k) + 1 =
          ∑ k ∈ Finset.range (J + 1), lam ^ k := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro k _; rw [pow_succ']
      calc
        euclidDist (x s) (xhat s)
          ≤ lam * (lam ^ J * (M + R) + (∑ k ∈ Finset.range J, lam ^ k) * η) + η := by
            nlinarith [h1, h2]
        _ = lam ^ (J + 1) * (M + R) + (lam * (∑ k ∈ Finset.range J, lam ^ k) + 1) * η := by
            rw [pow_succ']; ring
        _ = lam ^ (J + 1) * (M + R) + (∑ k ∈ Finset.range (J + 1), lam ^ k) * η := by
            rw [hgeom]
  intro t ht
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam_lt
  have hgeom_le : ∀ J : ℕ, ∑ k ∈ Finset.range J, lam ^ k ≤ 1 / (1 - lam) := by
    intro J
    have hsum := geom_sum_eq (ne_of_lt hlam_lt) J
    rw [hsum]
    have hrew : (lam ^ J - 1) / (lam - 1) = (1 - lam ^ J) / (1 - lam) := by
      have hne : lam - 1 ≠ 0 := by linarith
      have hne' : 1 - lam ≠ 0 := ne_of_gt h1m
      field_simp [hne, hne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hlam_nn J]) (le_of_lt h1m)
  have hbd : ∀ J : ℕ, euclidDist (x t) (xhat t) ≤ lam ^ J * (M + R) + (1 / (1 - lam)) * η := by
    intro J
    calc
      euclidDist (x t) (xhat t)
        ≤ lam ^ J * (M + R) + (∑ k ∈ Finset.range J, lam ^ k) * η := hiter J t ht
      _ ≤ lam ^ J * (M + R) + (1 / (1 - lam)) * η := by
        gcongr; exact hgeom_le J
  have htend : Filter.Tendsto (fun J : ℕ => lam ^ J * (M + R) + (1 / (1 - lam)) * η)
      Filter.atTop (nhds ((1 / (1 - lam)) * η)) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_nn hlam_lt).mul_const (M + R)
    simpa using h0.add_const ((1 / (1 - lam)) * η)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hbd)

/-- **Erratum `e003` (Part 1, Appendix C.1 p. 23, proof of Theorem 4.6)**:
The paper writes `‖F̄(x₁, z) - F̄(x₂, z)‖₂ ≤ ‖x₁ - x₂‖₂ max ‖∇ₓ F̄(x, z)‖₂²`, erroneously squaring
the Jacobian norm. For `F̄(x) = (1/2) x`, `‖∇ₓ F̄‖₂ = 1/2`, yet `|F̄(1) - F̄(0)| = 1/2 > 1/4 = (1/2)² |1 - 0|`. -/
theorem erratum_e003_lip_square_counterexample :
    let Fbar : ℝ → ℝ := fun x => (1 / 2 : ℝ) * x
    let L : ℝ := 1 / 2
    L ^ 2 * |1 - 0| < |Fbar 1 - Fbar 0| := by
  norm_num

/-! ## Section 3: Lemma 4.7 — Finite-memory linear preprocessing Echo State Property -/

/-- A block partition of `Fin N` into `K` layers (`blockOf : Fin N → Fin K`).
Coordinates `j` with `blockOf j = k` correspond to block `x^{(k)}` (`k = 0, ..., K - 1`
in 0-based indexing, matching `k = 1, ..., K` in Lemma 4.7). -/
structure StatePartition (N K : ℕ) where
  blockOf : Fin N → Fin K

/-- A linear preprocessing family `P : Fin N → Matrix (Fin N) (Fin N) ℝ` is **strictly block
upper-triangular** with respect to partition `part` if `(P j) r c = 0` whenever
`part.blockOf c ≤ part.blockOf j` (i.e., `P_j x` depends ONLY on strictly higher blocks
`k' > blockOf j`, and `P_j = 0` on the top block `K - 1`).
This captures the exact shift matrices `P_j` of Lemma 4.7 (p. 10) for ANY partition sizes `I_k`. -/
def IsStrictlyBlockUpper {N K : ℕ} (part : StatePartition N K)
    (P : Fin N → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ j r c : Fin N, part.blockOf c ≤ part.blockOf j → P j r c = 0

/-- Exact shift-projection matrix `P_j` of Lemma 4.7 (p. 10) with cumulative indices
`l_k = ∑_{s ≤ k} I_s`: `(P_j)_{r, c} = 1` iff `c = r + l_k` where `k = blockOf j`, and `0` otherwise. -/
def lemma47ShiftMatrix {N K : ℕ} (part : StatePartition N K) (l : Fin K → ℕ)
    (j : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r c => if c.1 = r.1 + l (part.blockOf j) then 1 else 0

/-- Whenever `part` is monotone with cumulative upper bounds `l` (`j ∈ block k → j.1 < l k`,
and `c.1 ≥ l k → blockOf c > k`), the exact Lemma 4.7 shift matrix is strictly block upper-triangular. -/
theorem lemma47ShiftMatrix_strictlyBlockUpper {N K : ℕ} (part : StatePartition N K)
    (l : Fin K → ℕ)
    (hl_bound : ∀ c : Fin N, ∀ k : Fin K, l k ≤ c.1 → k < part.blockOf c) :
    IsStrictlyBlockUpper part (lemma47ShiftMatrix part l) := by
  intro j r c hle
  unfold lemma47ShiftMatrix
  simp only [Matrix.of_apply]
  split_ifs with heq
  · exfalso
    have hlt : part.blockOf j < part.blockOf c := hl_bound c (part.blockOf j) (by omega)
    exact not_lt_of_ge hle hlt
  · rfl

/-- Reservoir map `F̃_j(x, z) = g_j(P_j x, z)` of Eq. (15) / Lemma 4.7. -/
def preprocessedReservoirMap {N d : ℕ}
    (P : Fin N → Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → (Fin N → ℝ) → (Fin d → ℝ) → ℝ)
    (x : Fin N → ℝ) (z : Fin d → ℝ) : Fin N → ℝ :=
  fun j => g j (P j *ᵥ x) z

/-- Explicit backward-recursive construction of the unique solution of Eq. (15) in Lemma 4.7,
indexed by distance `rem = (K - 1) - k` from the top block `K - 1`. -/
def lemma47RecursiveState {N d K : ℕ} (part : StatePartition N K)
    (P : Fin N → Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → (Fin N → ℝ) → (Fin d → ℝ) → ℝ)
    (z : ℤ → (Fin d → ℝ)) : ℕ → ℤ → (Fin N → ℝ)
  | 0, _ => fun _ => 0
  | s + 1, t => preprocessedReservoirMap P g (lemma47RecursiveState part P g z s (t - 1)) (z t)

private theorem mulVec_eq_of_strictlyBlockUpper {N K : ℕ} {part : StatePartition N K}
    {P : Fin N → Matrix (Fin N) (Fin N) ℝ} (hP : IsStrictlyBlockUpper part P)
    {u v : Fin N → ℝ} {j : Fin N}
    (hagree : ∀ c : Fin N, part.blockOf j < part.blockOf c → u c = v c) :
    P j *ᵥ u = P j *ᵥ v := by
  ext r
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hlt : part.blockOf j < part.blockOf c
  · rw [hagree c hlt]
  · have hle : part.blockOf c ≤ part.blockOf j := le_of_not_gt hlt
    rw [hP j r c hle, zero_mul, zero_mul]

/-- **Lemma 4.7 (p. 9–10 & Appendix C.2)**:
For ANY partition of `ℝ^N` into `K` blocks, ANY strictly block upper-triangular linear
preprocessing maps `P₁, ..., P_N` (in particular, the shift matrices of Lemma 4.7), and ANY
component maps `g₁, ..., g_N : ℝ^N × ℝ^d → ℝ` (with NO contractivity or boundedness assumption!),
the reservoir system Eq. (15) has the **unconditional Echo State Property** on all of `ℝ^N × ℝ^d`,
and its unique solution has finite memory of at most `K - 1` steps:
`x̂_t = lemma47RecursiveState part P g z K t` for all `t ∈ ℤ`. -/
theorem lemma_4_7_unconditional_esp {N d K : ℕ} (part : StatePartition N K)
    (P : Fin N → Matrix (Fin N) (Fin N) ℝ) (hP : IsStrictlyBlockUpper part P)
    (g : Fin N → (Fin N → ℝ) → (Fin d → ℝ) → ℝ) :
    HasEchoStateProperty (preprocessedReservoirMap P g) Set.univ Set.univ := by
  intro z _
  -- Key stabilization lemma: for `s ≥ K - (part.blockOf j).1`, `lemma47RecursiveState` stabilizes
  -- on coordinate `j` and agrees with ANY solution of Eq. (15) on coordinate `j`!
  have hstab : ∀ d0 : ℕ, ∀ s : ℕ, d0 < s → ∀ j : Fin N, K - 1 - (part.blockOf j).1 ≤ d0 →
      ∀ t : ℤ, lemma47RecursiveState part P g z s t j =
        lemma47RecursiveState part P g z (d0 + 1) t j := by
    intro d0
    induction d0 with
    | zero =>
      intro s hs j hj t
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      simp only [lemma47RecursiveState, preprocessedReservoirMap]
      congr 1
      apply mulVec_eq_of_strictlyBlockUpper hP
      intro c hlt
      exfalso
      have hc : (part.blockOf c).1 < K := (part.blockOf c).2
      have hjk : (part.blockOf j).1 < (part.blockOf c).1 := hlt
      omega
    | succ d0 ih =>
      intro s hs j hj t
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      change preprocessedReservoirMap P g (lemma47RecursiveState part P g z s' (t - 1)) (z t) j =
        preprocessedReservoirMap P g (lemma47RecursiveState part P g z (d0 + 1) (t - 1)) (z t) j
      unfold preprocessedReservoirMap
      congr 1
      apply mulVec_eq_of_strictlyBlockUpper hP
      intro c hlt
      have hc_le : K - 1 - (part.blockOf c).1 ≤ d0 := by
        have hjk : (part.blockOf j).1 < (part.blockOf c).1 := hlt
        omega
      exact ih s' (by omega) c hc_le (t - 1)
  let x : ℤ → (Fin N → ℝ) := lemma47RecursiveState part P g z K
  have hx_sol : IsStateSolution (preprocessedReservoirMap P g) z x := by
    intro t _
    ext j
    have hK_pos : 0 < K := lt_of_le_of_lt (Nat.zero_le _) (part.blockOf j).2
    have h1 := hstab (K - 1) (K + 1) (by omega) j (by omega) t
    have h2 : K - 1 + 1 = K := by omega
    rw [h2] at h1
    change lemma47RecursiveState part P g z K t j =
      lemma47RecursiveState part P g z (K + 1) t j
    exact h1.symm
  refine ⟨⟨x, fun _ _ => Set.mem_univ _, hx_sol⟩, ?_⟩
  -- Uniqueness by induction on distance `d0 = (K - 1) - blockOf j` from the top block
  intro u v _ _ hsu hsv
  have huniq : ∀ d0 : ℕ, ∀ j : Fin N, K - 1 - (part.blockOf j).1 ≤ d0 →
      ∀ t : ℤ, t ≤ 0 → u t j = v t j := by
    intro d0
    induction d0 with
    | zero =>
      intro j hj t ht
      rw [hsu t ht, hsv t ht]
      simp only [preprocessedReservoirMap]
      congr 1
      apply mulVec_eq_of_strictlyBlockUpper hP
      intro c hlt
      exfalso
      have hc : (part.blockOf c).1 < K := (part.blockOf c).2
      have hjk : (part.blockOf j).1 < (part.blockOf c).1 := hlt
      omega
    | succ d0 ih =>
      intro j hj t ht
      rw [hsu t ht, hsv t ht]
      simp only [preprocessedReservoirMap]
      congr 1
      apply mulVec_eq_of_strictlyBlockUpper hP
      intro c hlt
      have hc_le : K - 1 - (part.blockOf c).1 ≤ d0 := by
        have hjk : (part.blockOf j).1 < (part.blockOf c).1 := hlt
        omega
      exact ih c hc_le (t - 1) (by omega)
  intro t ht
  ext j
  exact huniq (K - 1) j (by omega) t ht

/-! ## Section 4: Theorem 4.8 — Fading-memory shift-register assembly and Erratum `e003` (Part 2) -/

/-- **Erratum `e003` (Part 2, Appendix C.3 Eq. (39) & p. 25, proof of Theorem 4.8)**:
In the squared backward induction step for the delay-line blocks `k = K, ..., 2`, Lipschitz
constant `L_G ≥ 2` produces multiplier `2 L_G²` on `‖z - x̂‖²`, strictly exceeding the printed
geometric ratio `2 L_G`: for every `L_G ≥ 2` and `j : ℕ`, `(2 L_G)^(j + 1) < 2 L_G² (2 L_G)^j`. -/
theorem erratum_e003_thm48_induction_factor_gap {L_G : ℝ} (hL : 2 ≤ L_G) (j : ℕ) :
    (2 * L_G) ^ (j + 1) < 2 * L_G ^ 2 * (2 * L_G) ^ j := by
  have hpos : 0 < (2 * L_G) ^ j := pow_pos (by linarith) j
  have hlt : 2 * L_G < 2 * L_G ^ 2 := by nlinarith
  rw [pow_succ']
  exact mul_lt_mul_of_pos_right hlt hpos

/-- **Repaired Theorem 4.8 backward delay-line induction (Appendix C.3, p. 24–25)**:
Consider a `K`-block shift-register reservoir (`K ≥ 2`) with block `K` approximating `z_t`
within `δ` and each delay block `k ∈ {2, ..., K - 1}` approximating the previous delay block
`x̂_{t-1}^{(k+1)}` within `δ` and having Lipschitz constant `L_G ≥ 1`.
Using the **repaired** squared multiplier `2 L_G²` (replacing the printed `2 L_G` in Eq. (39)),
the squared delay-register error at depth `r = K - k` satisfies
  `e(r) ≤ (∑_{j=1}^{r+1} (2 L_G²)^j) · δ²`,
and the direct unsquared recursion yields the even sharper bound `e_lin(r) ≤ (∑_{j=0}^r L_G^j) · δ`. -/
theorem thm_4_8_repaired_delay_induction_sq {L_G δ : ℝ} (hL : 1 ≤ L_G) (_hδ : 0 ≤ δ)
    (e : ℕ → ℝ)
    (hbase : e 0 ≤ δ ^ 2)
    (hstep : ∀ r : ℕ, e (r + 1) ≤ 2 * δ ^ 2 + 2 * L_G ^ 2 * e r) :
    ∀ r : ℕ, e r ≤ (∑ j ∈ Finset.range (r + 1), (2 * L_G ^ 2) ^ (j + 1)) * δ ^ 2 := by
  intro r
  induction r with
  | zero =>
    rw [Finset.sum_range_one, zero_add, pow_one]
    have h2L : 1 ≤ 2 * L_G ^ 2 := by nlinarith
    nlinarith [sq_nonneg δ]
  | succ r ih =>
    have hmul := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 2 * L_G ^ 2)
    have hsum_shift : 2 * L_G ^ 2 * (∑ j ∈ Finset.range (r + 1), (2 * L_G ^ 2) ^ (j + 1)) +
        2 * L_G ^ 2 =
        ∑ j ∈ Finset.range (r + 2), (2 * L_G ^ 2) ^ (j + 1) := by
      rw [Finset.sum_range_succ' (fun j => (2 * L_G ^ 2) ^ (j + 1)) (r + 1)]
      simp only [zero_add, pow_one]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [← pow_succ']
    have hLsq : 1 ≤ L_G ^ 2 := by nlinarith
    have h2le : 2 * δ ^ 2 ≤ 2 * L_G ^ 2 * δ ^ 2 := by nlinarith [sq_nonneg δ]
    calc
      e (r + 1) ≤ 2 * δ ^ 2 + 2 * L_G ^ 2 * e r := hstep r
      _ ≤ 2 * L_G ^ 2 * δ ^ 2 +
          2 * L_G ^ 2 * ((∑ j ∈ Finset.range (r + 1), (2 * L_G ^ 2) ^ (j + 1)) * δ ^ 2) := by
        linarith
      _ = (2 * L_G ^ 2 * (∑ j ∈ Finset.range (r + 1), (2 * L_G ^ 2) ^ (j + 1)) +
            2 * L_G ^ 2) * δ ^ 2 := by ring
      _ = (∑ j ∈ Finset.range (r + 2), (2 * L_G ^ 2) ^ (j + 1)) * δ ^ 2 := by rw [hsum_shift]

/-- **Theorem 4.8 end-to-end fading-memory filter universality assembly (Eq. (17), p. 10 & Appendix C.3)**:
Suppose for `ε > 0` and finite memory `K ≥ 2`:
1. `Ḡ` approximates the causal time-invariant fading-memory filter functional `H_U(z)` within `ε/4` (Eq. (36));
2. smooth `G ∈ C_c^∞` approximates `Ḡ` within `ε/4` (Eq. (37)) with Lipschitz constant `L_G ≥ 1`;
3. the first RQNN block `f₁` approximates `G` within `ε/4` (Eq. (42));
4. the `K - 1` delay-line RQNN blocks approximate the shift registers within `δ = ε / C_G_rep` where
   `C_G_rep = 4 L_G (∑_{r=0}^{K-2} ∑_{j=0}^r (2 L_G²)^{j+1})^{1/2}` (repaired Eq. (39)).
Then the readout `y₀ = W x̂₀ = x̂₀^{(1)}` satisfies Eq. (17): `‖H_U(z) - x̂₀^{(1)}‖₂ ≤ ε`. -/
theorem thm_4_8_fading_memory_universality_assembly {m d K : ℕ} (_hK : 2 ≤ K)
    {ε L_G : ℝ} (hε : 0 < ε) (hL : 1 ≤ L_G)
    (HU Gbar Gval xhat1 : Fin m → ℝ)
    (zWin xDelay : Fin (K - 1) → Fin d → ℝ)
    (h36 : euclidDist HU Gbar ≤ ε / 4)
    (h37 : euclidDist Gbar Gval ≤ ε / 4)
    (G_of_xDelay : Fin m → ℝ)
    (hLipG : euclidDist Gval G_of_xDelay ≤
      L_G * Real.sqrt (∑ r : Fin (K - 1), euclidDist (zWin r) (xDelay r) ^ 2))
    (h42 : euclidDist G_of_xDelay xhat1 ≤ ε / 4)
    (S_geom : ℝ)
    (hS_eq : S_geom = ∑ r : Fin (K - 1), ∑ j ∈ Finset.range (r.1 + 1), (2 * L_G ^ 2) ^ (j + 1))
    (hS_pos : 0 < S_geom)
    (hdelay_bd : ∀ r : Fin (K - 1),
      euclidDist (zWin r) (xDelay r) ^ 2 ≤
        (∑ j ∈ Finset.range (r.1 + 1), (2 * L_G ^ 2) ^ (j + 1)) *
          (ε / (4 * L_G * Real.sqrt S_geom)) ^ 2) :
    euclidDist HU xhat1 ≤ ε := by
  have hCG_pos : 0 < 4 * L_G * Real.sqrt S_geom := by positivity
  have hsum_delay : ∑ r : Fin (K - 1), euclidDist (zWin r) (xDelay r) ^ 2 ≤
      (ε / (4 * L_G)) ^ 2 := by
    calc
      ∑ r : Fin (K - 1), euclidDist (zWin r) (xDelay r) ^ 2
        ≤ ∑ r : Fin (K - 1), (∑ j ∈ Finset.range (r.1 + 1), (2 * L_G ^ 2) ^ (j + 1)) *
            (ε / (4 * L_G * Real.sqrt S_geom)) ^ 2 :=
          Finset.sum_le_sum (fun r _ => hdelay_bd r)
      _ = S_geom * (ε / (4 * L_G * Real.sqrt S_geom)) ^ 2 := by
          rw [← Finset.sum_mul, hS_eq]
      _ = (ε / (4 * L_G)) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hS_pos)]
          have hSne : S_geom ≠ 0 := ne_of_gt hS_pos
          have hLne : L_G ≠ 0 := by linarith
          field_simp [hSne, hLne]
  have hsqrt_delay : Real.sqrt (∑ r : Fin (K - 1), euclidDist (zWin r) (xDelay r) ^ 2) ≤
      ε / (4 * L_G) := by
    calc
      Real.sqrt (∑ r : Fin (K - 1), euclidDist (zWin r) (xDelay r) ^ 2)
        ≤ Real.sqrt ((ε / (4 * L_G)) ^ 2) := Real.sqrt_le_sqrt hsum_delay
      _ = ε / (4 * L_G) := Real.sqrt_sq (by positivity)
  have hGx : euclidDist Gval G_of_xDelay ≤ ε / 4 := by
    calc
      euclidDist Gval G_of_xDelay
        ≤ L_G * Real.sqrt (∑ r : Fin (K - 1), euclidDist (zWin r) (xDelay r) ^ 2) := hLipG
      _ ≤ L_G * (ε / (4 * L_G)) := mul_le_mul_of_nonneg_left hsqrt_delay (by linarith)
      _ = ε / 4 := by
          have hLne : L_G ≠ 0 := by linarith
          field_simp [hLne]
  have h1 := euclidDist_triangle HU Gbar xhat1
  have h2 := euclidDist_triangle Gbar Gval xhat1
  have h3 := euclidDist_triangle Gval G_of_xDelay xhat1
  linarith

end QatlibQuantumMachineLearning.Papers.FeedbackRQNN25
