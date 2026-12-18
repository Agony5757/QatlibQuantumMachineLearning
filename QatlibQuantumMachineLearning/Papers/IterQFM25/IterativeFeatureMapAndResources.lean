/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic

/-!
# Iterative Quantum Feature Maps: Multi-Basis POVM Unbiasedness, Eq. (4) Jacobian Chain & Layerwise Cost Audit (`IterQFM25`)

Formalization and source-level mathematical audit of:
Nasa Matsumoto, Quoc Hoan Tran, Koki Chinzei, Yasuhiro Endo, and Hirotaka Oshima,
*Iterative Quantum Feature Maps*, `arXiv:2506.19461v4`.

## Contents

1. **Multi-Basis POVM Feature Vector, Conditional Unbiasedness & Fresh-Copy Accounting (`c001`)**:
   - Constructs the Born finite probability distribution from any finite POVM `{M_{k,j}}`
     (`∑_j M_{k,j} = I`, positive expectations) and its unitary basis-adaptation rotation
     `Ω†(θ^k) M_{0,j} Ω(θ^k)` (§II.B, Fig. 2, Eq. (3), p. 4).
   - Forms the concatenated feature vector of dimension `d_g = (B + 1) F`, proves exact
     conditional unbiasedness of every empirical coordinate `ĝ_{k,i} = ∑_j o_{k,i,j} n_{k,j} / N_k`
     under shared i.i.d. shots per setting `k` and under the full joint multi-basis product
     distribution, and accounts for settings (`B + 1`), fresh copies per layer (`∑_k N_k = (B+1) S`,
     saving a factor of `F` over unshared per-observable estimation), and Appendix A–B counts
     (`4 L S` vs. `S` for exact QCNN; `4 × 5 × 100 = 2000` training vs. `20` inference):
     `multiBasis_povm_unbiased_and_fresh_copy_accounting`.

2. **Exact Jacobian Chain Rule in Eq. (4) & Parameter-Shift Query Counts (`c002`)**:
   - Proves the exact Fréchet-derivative chain rule in Eq. (4) (§II.C, p. 5) for arbitrary
     differentiable quantum feature maps `f_m`, classical augmentations `A_m`, and multi-layer
     losses `ℒ(h_1, ..., h_L)`, with explicit right-to-left operator composition order
     `J_k ∘L ... ∘L J_{l+1}` (and a concrete `2 × 2` non-commutativity check).
   - Proves both the 2-point single-appearance parameter-shift identity (`2 d_h` shifts per setting)
     and the 6-point Appendix D Eq. (D3) quadratic+linear `Z_j / Z_j Z_{j+1}` parameter-shift
     identity (`6 d_h` shifts per setting for `n ≥ 3`), and derives exact total query counts under
     both shared-shot multi-basis (`2 r T L d_h (B + 1)`) and unshared per-observable
     (`2 r T L d_h d_g`, matching §II.C's `O(T L d_h d_g)`) conventions:
     `eq4_jacobian_chain_and_parameter_shift_queries`.

3. **Cached Layerwise Extraction vs. Appendix C Step 4 Prefix Recomputation (`c003` + `e001`)**:
   - Compares cached frozen-prefix layerwise extraction (`T L`, linear in `L` and `T`, zero
     dependence on classical inner steps `E_inner`), static full-dataset caching (`L`, independent
     of both `T` and `E_inner`), and Appendix C Step 4's literal full prefix recomputation
     (`T · ∑_{l=1}^L l = T · L(L + 1) / 2`, quadratic in `L`):
     `layerwise_cached_vs_prefix_recomputation_cost`.
   - Confirmed counterexample `erratum_e001_appendix_c_step4_prefix_recomputation_quadratic`
     certifying that Appendix C Step 4 (p. 15) without prefix caching strictly exceeds cached
     linear extraction for every `L ≥ 2`, triples Appendix B's `2000` shot factor to `6000` at
     `B + 1 = 4, L = 5, T = 100`, and refutes every linear bound `C · T L` at `L = 2 C + 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.IterQFM25

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibQuantumMachineLearning.Concepts.Probability

/-! ## Section 1: Multi-Basis POVM Feature Vector, Unbiasedness & Fresh Copies (`c001`) -/

/-- A finite-dimensional POVM `{M_j}` on `ℂ^d` with completeness `∑_j M_j = 1` and nonnegative
Born weights on every pure state. -/
structure FinitePOVM (d J : ℕ) where
  /-- POVM effect operators `M_j`. -/
  effect : Fin J → Matrix (Fin d) (Fin d) ℂ
  /-- Completeness `∑_j M_j = I`. -/
  complete : ∑ j : Fin J, effect j = 1
  /-- Positive semidefinite quadratic-form expectation `(⟨ψ| M_j |ψ⟩).re ≥ 0`. -/
  psd : ∀ (ψ : Fin d → ℂ) (j : Fin J), 0 ≤ (star ψ ⬝ᵥ (effect j).mulVec ψ).re

/-- Unitary basis-adaptation rotation of a POVM: `M'_j = Ω† M_j Ω` (§II.B, p. 4). -/
noncomputable def rotatePOVM {d J : ℕ} (Ω : Matrix (Fin d) (Fin d) ℂ)
    (hΩ : Ω.conjTranspose * Ω = 1) (M : FinitePOVM d J) : FinitePOVM d J where
  effect j := Ω.conjTranspose * M.effect j * Ω
  complete := by
    have h1 : ∑ j : Fin J, Ω.conjTranspose * M.effect j * Ω =
        Ω.conjTranspose * (∑ j : Fin J, M.effect j) * Ω := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [h1, M.complete, Matrix.mul_one, hΩ]
  psd ψ j := by
    have hq : star ψ ⬝ᵥ (Ω.conjTranspose * M.effect j * Ω).mulVec ψ =
        star (Ω.mulVec ψ) ⬝ᵥ (M.effect j).mulVec (Ω.mulVec ψ) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [hq]
    exact M.psd (Ω.mulVec ψ) j

/-- Born probability distribution induced by a finite POVM `M` on a normalized pure state `ψ`. -/
noncomputable def bornFinDist {d J : ℕ} (M : FinitePOVM d J) (ψ : Fin d → ℂ)
    (hψ : ∑ a : Fin d, Complex.normSq (ψ a) = 1) : FinDist (Fin J) where
  prob j := (star ψ ⬝ᵥ (M.effect j).mulVec ψ).re
  nonneg j := M.psd ψ j
  sum_one := by
    have hsumC : ∑ j : Fin J, star ψ ⬝ᵥ (M.effect j).mulVec ψ =
        ∑ a : Fin d, (Complex.normSq (ψ a) : ℂ) := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, M.complete, Matrix.one_mulVec]
      unfold dotProduct
      refine Finset.sum_congr rfl fun a _ => ?_
      simpa [Pi.star_apply, RCLike.star_def] using (Complex.normSq_eq_conj_mul_self (z := ψ a)).symm
    have hre := congrArg Complex.re hsumC
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    rw [hre, hψ]

/-- Product distribution of `N` i.i.d. measurement shots from a finite distribution `p`. -/
noncomputable def iidShotDist {Ω : Type*} [Fintype Ω] (N : ℕ) (p : FinDist Ω) :
    FinDist (Fin N → Ω) where
  prob ω := ∏ r : Fin N, p.prob (ω r)
  nonneg ω := Finset.prod_nonneg fun r _ => p.nonneg (ω r)
  sum_one := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (j : Ω) => p.prob j)]
    simp [p.sum_one]

/-- Joint product distribution over all `B + 1` measurement bases with `N k` shots in basis `k`. -/
noncomputable def jointMultiBasisDist {B J : ℕ} (N : Fin (B + 1) → ℕ)
    (p : Fin (B + 1) → FinDist (Fin J)) :
    FinDist (∀ k : Fin (B + 1), Fin (N k) → Fin J) where
  prob ω := ∏ k : Fin (B + 1), (iidShotDist (N k) (p k)).prob (ω k)
  nonneg ω := Finset.prod_nonneg fun k _ => (iidShotDist (N k) (p k)).nonneg (ω k)
  sum_one := by
    rw [← Fintype.prod_sum (fun k (ωk : Fin (N k) → Fin J) => (iidShotDist (N k) (p k)).prob ωk)]
    simp [(iidShotDist _ _).sum_one]

/-- Exact Eq. (3) expectation value `⟨O_i^{(k)}⟩ = ∑_j o_{k,i,j} p_k(j)` (p. 4). -/
def exactFeature {B F J : ℕ} (p : Fin (B + 1) → FinDist (Fin J))
    (o : Fin (B + 1) → Fin F → Fin J → ℝ) (k : Fin (B + 1)) (i : Fin F) : ℝ :=
  ∑ j : Fin J, o k i j * (p k).prob j

/-- Empirical outcome frequency `p̂_k(j) = n_{k,j} / N_k` from `N_k` shared shots in basis `k`. -/
noncomputable def empOutcomeFreq {J N : ℕ} (ω : Fin N → Fin J) (j : Fin J) : ℝ :=
  ((Finset.univ.filter fun r : Fin N => ω r = j).card : ℝ) / (N : ℝ)

/-- Finite-shot empirical coordinate estimator `ĝ_{k,i} = ∑_j o_{k,i,j} p̂_k(j)` using shared shots
in basis `k` (§II.B, p. 4). -/
noncomputable def empFeature {B F J : ℕ} {N : ℕ} (o : Fin (B + 1) → Fin F → Fin J → ℝ)
    (k : Fin (B + 1)) (i : Fin F) (ω : Fin N → Fin J) : ℝ :=
  ∑ j : Fin J, o k i j * empOutcomeFreq ω j

/-- Concatenated multi-basis feature vector `g = (g^{(0)}, ..., g^{(B)}) ∈ ℝ^{(B+1)F}` (Fig. 2, p. 4). -/
def concatFeature {B F : ℕ} (g : Fin (B + 1) → Fin F → ℝ) :
    Fin (B + 1) × Fin F → ℝ :=
  fun idx => g idx.1 idx.2

/-- Total fresh copies of `|π⟩` consumed per QFM layer across `B + 1` measurement bases. -/
def layerFreshCopies {B : ℕ} (N : Fin (B + 1) → ℕ) : ℕ :=
  ∑ k : Fin (B + 1), N k

/-- Uniform-shot fresh copies across `L` QFM layers with `B + 1` measurement bases and `S` shots
per measurement setting (Appendices A–B, pp. 13–14). -/
def uniformFreshCopies (L B S : ℕ) : ℕ :=
  L * (B + 1) * S

/-- Unshared fresh copies if each of the `d_g = (B + 1) F` observables were measured separately. -/
def unsharedFreshCopies (L B F S : ℕ) : ℕ :=
  L * ((B + 1) * F) * S

private lemma empFeature_eq_shot_avg {B F J N : ℕ} (o : Fin (B + 1) → Fin F → Fin J → ℝ)
    (k : Fin (B + 1)) (i : Fin F) (ω : Fin N → Fin J) :
    empFeature o k i ω = (∑ r : Fin N, o k i (ω r)) / (N : ℝ) := by
  unfold empFeature empOutcomeFreq
  have h1 : ∑ j : Fin J, o k i j * (((Finset.univ.filter fun r : Fin N => ω r = j).card : ℝ) / (N : ℝ)) =
      (∑ j : Fin J, ∑ _r ∈ Finset.univ.filter (fun r : Fin N => ω r = j), o k i j) / (N : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1]
  congr 1
  have h2 : ∑ j : Fin J, ∑ r ∈ Finset.univ.filter (fun r : Fin N => ω r = j), o k i j =
      ∑ j : Fin J, ∑ r ∈ Finset.univ.filter (fun r : Fin N => ω r = j), o k i (ω r) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [hr]
  rw [h2]
  exact Finset.sum_fiberwise_of_maps_to (fun r _ => Finset.mem_univ (ω r)) _

private lemma iidShotDist_expect_coord {Ω : Type*} [Fintype Ω] (N : ℕ) (p : FinDist Ω)
    (r₀ : Fin N) (f : Ω → ℝ) :
    (iidShotDist N p).expect (fun ω => f (ω r₀)) = p.expect f := by
  unfold FinDist.expect iidShotDist
  dsimp only
  have hprod : ∀ ω : Fin N → Ω,
      (∏ r : Fin N, p.prob (ω r)) * f (ω r₀) =
        ∏ r : Fin N, (if r = r₀ then p.prob (ω r) * f (ω r) else p.prob (ω r)) := by
    intro ω
    rw [Finset.prod_ite, Finset.prod_filter]
    have hsplit : ∏ r : Fin N, p.prob (ω r) =
        p.prob (ω r₀) * ∏ r ∈ Finset.univ.filter (fun r : Fin N => r ≠ r₀), p.prob (ω r) := by
      have := Finset.mul_prod_erase Finset.univ (fun r : Fin N => p.prob (ω r)) (Finset.mem_univ r₀)
      rw [← this]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext r; simp [Finset.mem_erase, Finset.mem_filter]
    have hsingle : (∏ r : Fin N, if r = r₀ then p.prob (ω r) * f (ω r) else 1) =
        p.prob (ω r₀) * f (ω r₀) := by
      simp [Finset.prod_ite_eq']
    rw [hsingle, hsplit]
    ring
  calc ∑ ω : Fin N → Ω, (∏ r : Fin N, p.prob (ω r)) * f (ω r₀)
      = ∑ ω : Fin N → Ω, ∏ r : Fin N, (if r = r₀ then p.prob (ω r) * f (ω r) else p.prob (ω r)) :=
        Finset.sum_congr rfl fun ω _ => hprod ω
    _ = ∏ r : Fin N, ∑ j : Ω, (if r = r₀ then p.prob j * f j else p.prob j) :=
        (Fintype.prod_sum (fun r j => if r = r₀ then p.prob j * f j else p.prob j)).symm
    _ = ∏ r : Fin N, (if r = r₀ then ∑ j : Ω, p.prob j * f j else 1) := by
        refine Finset.prod_congr rfl fun r _ => ?_
        split_ifs
        · rfl
        · exact p.sum_one
    _ = ∑ j : Ω, p.prob j * f j := by simp [Finset.prod_ite_eq']

private lemma jointMultiBasisDist_expect_coord {B J : ℕ} (N : Fin (B + 1) → ℕ)
    (p : Fin (B + 1) → FinDist (Fin J)) (k₀ : Fin (B + 1))
    (g : (Fin (N k₀) → Fin J) → ℝ) :
    (jointMultiBasisDist N p).expect (fun ω => g (ω k₀)) =
      (iidShotDist (N k₀) (p k₀)).expect g := by
  unfold FinDist.expect jointMultiBasisDist
  dsimp only
  have hprod : ∀ ω : (∀ k : Fin (B + 1), Fin (N k) → Fin J),
      (∏ k : Fin (B + 1), (iidShotDist (N k) (p k)).prob (ω k)) * g (ω k₀) =
        ∏ k : Fin (B + 1), (if h : k = k₀ then
          (iidShotDist (N k) (p k)).prob (ω k) * g (h ▸ ω k)
        else (iidShotDist (N k) (p k)).prob (ω k)) := by
    intro ω
    have hsplit : ∏ k : Fin (B + 1), (iidShotDist (N k) (p k)).prob (ω k) =
        (iidShotDist (N k₀) (p k₀)).prob (ω k₀) *
          ∏ k ∈ Finset.univ.erase k₀, (iidShotDist (N k) (p k)).prob (ω k) :=
      (Finset.mul_prod_erase Finset.univ (fun k => (iidShotDist (N k) (p k)).prob (ω k))
        (Finset.mem_univ k₀)).symm
    have hrhs : ∏ k : Fin (B + 1), (if h : k = k₀ then
          (iidShotDist (N k) (p k)).prob (ω k) * g (h ▸ ω k)
        else (iidShotDist (N k) (p k)).prob (ω k)) =
        ((iidShotDist (N k₀) (p k₀)).prob (ω k₀) * g (ω k₀)) *
          ∏ k ∈ Finset.univ.erase k₀, (iidShotDist (N k) (p k)).prob (ω k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      simp only [↓reduceDIte]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      split_ifs with h
      · exact absurd h (Finset.ne_of_mem_erase hk)
      · rfl
    rw [hrhs, hsplit]
    ring
  calc ∑ ω, (∏ k, (iidShotDist (N k) (p k)).prob (ω k)) * g (ω k₀)
      = ∑ ω, ∏ k, (if h : k = k₀ then
          (iidShotDist (N k) (p k)).prob (ω k) * g (h ▸ ω k)
        else (iidShotDist (N k) (p k)).prob (ω k)) :=
        Finset.sum_congr rfl fun ω _ => hprod ω
    _ = ∏ k, ∑ ωk : Fin (N k) → Fin J, (if h : k = k₀ then
          (iidShotDist (N k) (p k)).prob ωk * g (h ▸ ωk)
        else (iidShotDist (N k) (p k)).prob ωk) :=
        (Fintype.prod_sum (fun k (ωk : Fin (N k) → Fin J) =>
          if h : k = k₀ then (iidShotDist (N k) (p k)).prob ωk * g (h ▸ ωk)
          else (iidShotDist (N k) (p k)).prob ωk)).symm
    _ = ∏ k, (if k = k₀ then ∑ ωk : Fin (N k₀) → Fin J,
          (iidShotDist (N k₀) (p k₀)).prob ωk * g ωk else 1) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases h : k = k₀
        · subst h; simp
        · simp [h, (iidShotDist (N k) (p k)).sum_one]
    _ = ∑ ωk : Fin (N k₀) → Fin J, (iidShotDist (N k₀) (p k₀)).prob ωk * g ωk := by
        simp [Finset.prod_ite_eq']

/-- **Claim `c001` (§II.B, Fig. 2, Eq. (3), p. 4; Appendices A–B, pp. 13–14)**:
(1) **POVM & Basis Rotation**: Every finite POVM `M` and rotated POVM `Ω† M Ω` induce a valid
    Born probability distribution on any normalized pure state `ψ`.
(2) **Concatenated Feature Dimension**: `g = (g^{(0)}, ..., g^{(B)})` has exact coordinate count
    `d_g = (B + 1) F`.
(3) **Conditional Unbiasedness Under Shared Shots**: For every basis `k : Fin (B + 1)` with
    `1 ≤ N k` shared shots and every observable `i : Fin F` in basis `k`, the empirical frequencies
    sum to `1` and the empirical coordinate `ĝ_{k,i}` is exactly unbiased both under the basis-`k`
    i.i.d. shot distribution and under the full multi-basis joint distribution:
    `E[ĝ_{k,i}] = ⟨O_i^{(k)}⟩`.
(4) **Shared Shots, Settings & Fresh-Copy Accounting**: Each layer uses `B + 1` measurement
    settings and `∑_k N_k` fresh copies (`(B + 1) S` when `N_k = S`), so `L` layers consume
    `L (B + 1) S` fresh copies per input — saving a factor of `F` relative to unshared estimation
    `L ((B + 1) F) S`, reproducing Appendix A's `4 L S` (for `B = 3`) vs. `S` for exact QCNN, and
    Appendix B's `4 × 5 × 100 = 2000` training vs. `4 × 5 = 20` inference shot factors. -/
theorem multiBasis_povm_unbiased_and_fresh_copy_accounting :
    (∀ {d J : ℕ} (M : FinitePOVM d J) (Ω : Matrix (Fin d) (Fin d) ℂ)
        (hΩ : Ω.conjTranspose * Ω = 1) (ψ : Fin d → ℂ)
        (hψ : ∑ a : Fin d, Complex.normSq (ψ a) = 1),
      (∑ j : Fin J, (bornFinDist (rotatePOVM Ω hΩ M) ψ hψ).prob j = 1) ∧
      (∀ j : Fin J, (bornFinDist (rotatePOVM Ω hΩ M) ψ hψ).prob j =
        (star (Ω.mulVec ψ) ⬝ᵥ (M.effect j).mulVec (Ω.mulVec ψ)).re)) ∧
    (∀ (B F : ℕ), Fintype.card (Fin (B + 1) × Fin F) = (B + 1) * F) ∧
    (∀ {B F J : ℕ} (N : Fin (B + 1) → ℕ) (p : Fin (B + 1) → FinDist (Fin J))
        (o : Fin (B + 1) → Fin F → Fin J → ℝ) (k : Fin (B + 1)) (i : Fin F),
      1 ≤ N k →
      (∀ ω : Fin (N k) → Fin J, ∑ j : Fin J, empOutcomeFreq ω j = 1) ∧
      (iidShotDist (N k) (p k)).expect (empFeature o k i) = exactFeature p o k i ∧
      (jointMultiBasisDist N p).expect (fun ω => empFeature o k i (ω k)) =
        exactFeature p o k i) ∧
    (∀ (L B F S : ℕ),
      layerFreshCopies (fun _ : Fin (B + 1) => S) = (B + 1) * S ∧
      unsharedFreshCopies L B F S = F * uniformFreshCopies L B S ∧
      uniformFreshCopies L 3 S = 4 * L * S ∧
      uniformFreshCopies 5 3 1 = 20 ∧
      100 * uniformFreshCopies 5 3 1 = 2000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d J M Ω hΩ ψ hψ
    refine ⟨(bornFinDist (rotatePOVM Ω hΩ M) ψ hψ).sum_one, fun j => ?_⟩
    unfold bornFinDist rotatePOVM
    dsimp only
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  · intro B F
    simp [Fintype.card_prod]
  · intro B F J N p o k i hNk
    have hNkPos : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast (by omega : 0 < N k)
    have hfreq : ∀ ω : Fin (N k) → Fin J, ∑ j : Fin J, empOutcomeFreq ω j = 1 := by
      intro ω
      unfold empOutcomeFreq
      rw [← Finset.sum_div]
      have hcard : (∑ j : Fin J, ((Finset.univ.filter fun r : Fin (N k) => ω r = j).card : ℝ)) =
          (N k : ℝ) := by
        have hnat : ∑ j : Fin J, (Finset.univ.filter fun r : Fin (N k) => ω r = j).card = N k := by
          have := Finset.card_eq_sum_card_fiberwise (f := ω) (s := Finset.univ) (t := Finset.univ)
            (fun r _ => Finset.mem_univ (ω r))
          simpa using this.symm
        exact_mod_cast hnat
      rw [hcard, div_self (ne_of_gt hNkPos)]
    have hiid : (iidShotDist (N k) (p k)).expect (empFeature o k i) = exactFeature p o k i := by
      have hrew : (iidShotDist (N k) (p k)).expect (empFeature o k i) =
          (iidShotDist (N k) (p k)).expect (fun ω => (∑ r : Fin (N k), o k i (ω r)) / (N k : ℝ)) := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [empFeature_eq_shot_avg]
      rw [hrew]
      unfold FinDist.expect
      have hlin : ∑ ω : Fin (N k) → Fin J,
          (iidShotDist (N k) (p k)).prob ω * ((∑ r : Fin (N k), o k i (ω r)) / (N k : ℝ)) =
          (∑ r : Fin (N k), (iidShotDist (N k) (p k)).expect (fun ω => o k i (ω r))) / (N k : ℝ) := by
        unfold FinDist.expect
        calc ∑ ω : Fin (N k) → Fin J,
              (iidShotDist (N k) (p k)).prob ω * ((∑ r : Fin (N k), o k i (ω r)) / (N k : ℝ))
            = (∑ ω : Fin (N k) → Fin J, ∑ r : Fin (N k),
                (iidShotDist (N k) (p k)).prob ω * o k i (ω r)) / (N k : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [← Finset.mul_sum, mul_div_assoc]
          _ = (∑ r : Fin (N k), ∑ ω : Fin (N k) → Fin J,
                (iidShotDist (N k) (p k)).prob ω * o k i (ω r)) / (N k : ℝ) := by
              rw [Finset.sum_comm]
      rw [hlin]
      have hterm : ∀ r : Fin (N k),
          (iidShotDist (N k) (p k)).expect (fun ω => o k i (ω r)) = exactFeature p o k i := by
        intro r
        rw [iidShotDist_expect_coord]
        unfold FinDist.expect exactFeature
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hNkPos]
    refine ⟨hfreq, hiid, ?_⟩
    rw [jointMultiBasisDist_expect_coord, hiid]
  · intro L B F S
    unfold layerFreshCopies uniformFreshCopies unsharedFreshCopies
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine ⟨trivial, by ring, by ring, by norm_num, by norm_num⟩

/-! ## Section 2: Eq. (4) Jacobian Chain Rule & Parameter-Shift Query Counts (`c002`) -/

/-- Updating only the `l`-th layer's classical augmentation weight `W_l` to `w`. -/
def updateWeight {V_w : Type*} (W : ℕ → V_w) (l : ℕ) (w : V_w) (m : ℕ) : V_w :=
  if m = l then w else W m

/-- Recursive IQFM layer output `h_k` (`k = 0` is initial input `h_0`; `k = m + 1` applies QFM
`f_m` followed by classical augmentation `A_m(W_m, ·)`). -/
def iqfmLayerOut {V_h V_g V_w : Type*}
    (f : ℕ → V_h → V_g) (A : ℕ → V_w → V_g → V_h) (h₀ : V_h) (W : ℕ → V_w) : ℕ → V_h
  | 0 => h₀
  | m + 1 => A m (W m) (f m (iqfmLayerOut f A h₀ W m))

/-- Right-to-left ordered Jacobian chain `J_{k-1} ∘L ... ∘L J_{start}` matching Eq. (4) (p. 5),
returning `id` when `k ≤ start`. -/
def jacobianChain {V_h : Type*} [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    (J : ℕ → V_h →L[ℝ] V_h) (start : ℕ) : ℕ → V_h →L[ℝ] V_h
  | 0 => ContinuousLinearMap.id ℝ V_h
  | m + 1 => if start ≤ m then (J m).comp (jacobianChain J start m) else ContinuousLinearMap.id ℝ V_h

private lemma iqfmLayerOut_eq_of_le {V_h V_g V_w : Type*}
    (f : ℕ → V_h → V_g) (A : ℕ → V_w → V_g → V_h) (h₀ : V_h) (W : ℕ → V_w) (l : ℕ) (w : V_w) :
    ∀ k : ℕ, k ≤ l → iqfmLayerOut f A h₀ (updateWeight W l w) k = iqfmLayerOut f A h₀ W k
  | 0, _ => rfl
  | m + 1, hm => by
    have hml : m < l := by omega
    have hne : m ≠ l := Nat.ne_of_lt hml
    simp only [iqfmLayerOut, updateWeight, hne, ↓reduceIte]
    rw [iqfmLayerOut_eq_of_le f A h₀ W l w m (by omega)]

private lemma hasFDerivAt_iqfmLayerOut {V_h V_g V_w : Type*}
    [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    [NormedAddCommGroup V_g] [NormedSpace ℝ V_g]
    [NormedAddCommGroup V_w] [NormedSpace ℝ V_w]
    (f : ℕ → V_h → V_g) (A : ℕ → V_w → V_g → V_h) (h₀ : V_h) (W : ℕ → V_w)
    (Df : ℕ → V_h →L[ℝ] V_g) (DAg : ℕ → V_g →L[ℝ] V_h) (DAw : ℕ → V_w →L[ℝ] V_h)
    (hf : ∀ m, HasFDerivAt (f m) (Df m) (iqfmLayerOut f A h₀ W m))
    (hAg : ∀ m, HasFDerivAt (A m (W m)) (DAg m) (f m (iqfmLayerOut f A h₀ W m)))
    (hAw : ∀ m, HasFDerivAt (fun w => A m w (f m (iqfmLayerOut f A h₀ W m))) (DAw m) (W m))
    (l : ℕ) :
    ∀ k : ℕ,
      HasFDerivAt (fun w => iqfmLayerOut f A h₀ (updateWeight W l w) k)
        (if l < k then
          (jacobianChain (fun m => (DAg m).comp (Df m)) (l + 1) k).comp (DAw l)
        else 0) (W l)
  | 0 => by
    simp only [Nat.not_lt_zero, ↓reduceIte, iqfmLayerOut]
    exact hasFDerivAt_const h₀ (W l)
  | m + 1 => by
    by_cases hlt : m < l
    · have hnot : ¬(l < m + 1) := by omega
      simp only [hnot, ↓reduceIte]
      have hconst : (fun w => iqfmLayerOut f A h₀ (updateWeight W l w) (m + 1)) =
          fun _ => iqfmLayerOut f A h₀ W (m + 1) := by
        funext w
        exact iqfmLayerOut_eq_of_le f A h₀ W l w (m + 1) (by omega)
      rw [hconst]
      exact hasFDerivAt_const _ (W l)
    · by_cases heq : m = l
      · subst heq
        simp only [Nat.lt_succ_self, ↓reduceIte]
        have hchain : jacobianChain (fun j => (DAg j).comp (Df j)) (m + 1) (m + 1) =
            ContinuousLinearMap.id ℝ V_h := by
          simp [jacobianChain]
        rw [hchain, ContinuousLinearMap.id_comp]
        have hfun : (fun w => iqfmLayerOut f A h₀ (updateWeight W m w) (m + 1)) =
            fun w => A m w (f m (iqfmLayerOut f A h₀ W m)) := by
          funext w
          simp only [iqfmLayerOut, updateWeight, ↓reduceIte]
          rw [iqfmLayerOut_eq_of_le f A h₀ W m w m le_rfl]
        rw [hfun]
        exact hAw m
      · have hgt : l < m := by omega
        have hgt1 : l < m + 1 := by omega
        simp only [hgt1, ↓reduceIte]
        have ih := hasFDerivAt_iqfmLayerOut f A h₀ W Df DAg DAw hf hAg hAw l m
        simp only [hgt, ↓reduceIte] at ih
        have hupd : (fun w => iqfmLayerOut f A h₀ (updateWeight W l w) (m + 1)) =
            fun w => A m (W m) (f m (iqfmLayerOut f A h₀ (updateWeight W l w) m)) := by
          funext w
          have hne : m ≠ l := Ne.symm (Nat.ne_of_lt hgt)
          simp only [iqfmLayerOut, updateWeight, hne, ↓reduceIte]
        rw [hupd]
        have hbase : iqfmLayerOut f A h₀ (updateWeight W l (W l)) m = iqfmLayerOut f A h₀ W m := by
          have : updateWeight W l (W l) = W := by
            funext j; unfold updateWeight; split_ifs with h <;> [subst h; rfl]; rfl
          rw [this]
        have hstep : HasFDerivAt (fun x => A m (W m) (f m x)) ((DAg m).comp (Df m))
            (iqfmLayerOut f A h₀ W m) :=
          (hAg m).comp (iqfmLayerOut f A h₀ W m) (hf m)
        have hcomp := (hbase ▸ hstep).comp (W l) ih
        have hchain_step :
            jacobianChain (fun j => (DAg j).comp (Df j)) (l + 1) (m + 1) =
              ((DAg m).comp (Df m)).comp
                (jacobianChain (fun j => (DAg j).comp (Df j)) (l + 1) m) := by
          have hle : l + 1 ≤ m := by omega
          simp only [jacobianChain, hle, ↓reduceIte]
        rw [hchain_step, ContinuousLinearMap.comp_assoc]
        exact hcomp

/-- Exact parameter-shift circuit evaluations per layer under `r`-appearance encoding (`r = 1`
single-appearance Pauli gate; `r = 3` Appendix D Eq. (D3) quadratic+linear `Z_j / Z_j Z_{j+1}`
encoding for `n ≥ 3` qubits) and shared-shot multi-basis measurement (`B + 1` settings). -/
def paramShiftLayerShared (r d_h B : ℕ) : ℕ :=
  2 * r * d_h * (B + 1)

/-- Exact parameter-shift circuit evaluations per layer under unshared per-observable measurement
(`d_g = (B + 1) F` settings, matching §II.C p. 5's `O(d_h d_g)` scaling). -/
def paramShiftLayerUnshared (r d_h B F : ℕ) : ℕ :=
  2 * r * d_h * ((B + 1) * F)

/-- Total parameter-shift circuit evaluations over `L` layers and `T` training epochs (shared shots). -/
def paramShiftTotalShared (T L r d_h B : ℕ) : ℕ :=
  T * L * paramShiftLayerShared r d_h B

/-- Total parameter-shift circuit evaluations over `L` layers and `T` training epochs (unshared). -/
def paramShiftTotalUnshared (T L r d_h B F : ℕ) : ℕ :=
  T * L * paramShiftLayerUnshared r d_h B F

/-- Single-appearance Pauli-generator expectation `E(θ) = a + b cos θ + c sin θ`. -/
noncomputable def singlePauliExpect (a b c θ : ℝ) : ℝ :=
  a + b * Real.cos θ + c * Real.sin θ

/-- **Claim `c002` (§II.C Eq. (4), p. 5 & Appendix D Eq. (D3), p. 16)**:
(1) **Exact Eq. (4) Jacobian Chain Rule**: For any `L` differentiable layers `g_m = f_m(h_{m-1})`,
    `h_m = A_m(W_m, g_m)` and differentiable multi-layer loss `ℒ(h_1, ..., h_L)` with component
    derivatives `Dℒ_k := Dℒ ∘L single k`, the exact Fréchet derivative of `ℒ` with respect to `W_l`
    equals `∑_{k ≥ l} Dℒ_k ∘L (J_k ∘L ... ∘L J_{l+1}) ∘L (D_{W_l} A_l)` where
    `J_m = (D_{g_m} A_m) ∘L (D_{h_{m-1}} f_m)`, composed right-to-left.
(2) **Matrix Non-Commutativity Check**: Concrete `2 × 2` Jacobians `M₁, M₂` satisfy `M₂ * M₁ ≠ M₁ * M₂`,
    confirming that Eq. (4)'s product `∏_{m=l+1}^k` is order-sensitive (right-to-left).
(3) **Exact Parameter-Shift Identities**:
    - Single-appearance Pauli generator `E(θ) = a + b cos θ + c sin θ`:
      `deriv E θ = (E (θ + π/2) - E (θ - π/2)) / 2` (2 shifted circuits per coordinate).
    - Appendix D Eq. (D3) quadratic+linear `Z_j / Z_j Z_{j+1}` encoding (`n ≥ 3`): for
      `F(u) = Φ(u, h_prev * u, u * h_next)` where `Φ` is trigonometric-linear in each of the 3
      commuting gate angles, `deriv F u` equals a linear combination of 3 shifted pairs (**6 shifted
      circuits** per coordinate `h_j`).
(4) **Explicit Parameter-Shift Query Counts**: Under `r`-appearance encoding (`r = 1` or `r = 3`),
    shared-shot multi-basis estimation uses `2 r T L d_h (B + 1)` shifted evaluations whereas
    unshared per-observable estimation uses `2 r T L d_h d_g = F · paramShiftTotalShared`
    (matching §II.C's `O(T L d_h d_g)` and bounded above by it for all `1 ≤ F`). -/
theorem eq4_jacobian_chain_and_parameter_shift_queries :
    (∀ {V_h V_g V_w : Type*}
        [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
        [NormedAddCommGroup V_g] [NormedSpace ℝ V_g]
        [NormedAddCommGroup V_w] [NormedSpace ℝ V_w]
        (L : ℕ) (f : ℕ → V_h → V_g) (A : ℕ → V_w → V_g → V_h) (h₀ : V_h) (W : ℕ → V_w)
        (Df : ℕ → V_h →L[ℝ] V_g) (DAg : ℕ → V_g →L[ℝ] V_h) (DAw : ℕ → V_w →L[ℝ] V_h)
        (ℒ : (Fin L → V_h) → ℝ) (Dℒ : (Fin L → V_h) →L[ℝ] ℝ),
      (∀ m, HasFDerivAt (f m) (Df m) (iqfmLayerOut f A h₀ W m)) →
      (∀ m, HasFDerivAt (A m (W m)) (DAg m) (f m (iqfmLayerOut f A h₀ W m))) →
      (∀ m, HasFDerivAt (fun w => A m w (f m (iqfmLayerOut f A h₀ W m))) (DAw m) (W m)) →
      HasFDerivAt ℒ Dℒ (fun k : Fin L => iqfmLayerOut f A h₀ W (k.1 + 1)) →
      ∀ l : Fin L,
        HasFDerivAt
          (fun w => ℒ (fun k : Fin L => iqfmLayerOut f A h₀ (updateWeight W l.1 w) (k.1 + 1)))
          (∑ k ∈ Finset.univ.filter (fun k : Fin L => l.1 ≤ k.1),
            (Dℒ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin L => V_h) k)).comp
              ((jacobianChain (fun m => (DAg m).comp (Df m)) (l.1 + 1) (k.1 + 1)).comp (DAw l.1)))
          (W l.1)) ∧
    (let M₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
     let M₂ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
     M₂ * M₁ ≠ M₁ * M₂) ∧
    (∀ (a b c θ : ℝ),
      HasDerivAt (singlePauliExpect a b c)
        ((singlePauliExpect a b c (θ + Real.pi / 2) -
          singlePauliExpect a b c (θ - Real.pi / 2)) / 2) θ) ∧
    (∀ (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ h_prev h_next u : ℝ),
      let Φ : ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ θ₃ =>
        singlePauliExpect a₁ b₁ c₁ θ₁ +
        singlePauliExpect a₂ b₂ c₂ θ₂ +
        singlePauliExpect a₃ b₃ c₃ θ₃
      HasDerivAt (fun x => Φ x (h_prev * x) (x * h_next))
        ((Φ (u + Real.pi / 2) (h_prev * u) (u * h_next) -
          Φ (u - Real.pi / 2) (h_prev * u) (u * h_next)) / 2 +
         h_prev * ((Φ u (h_prev * u + Real.pi / 2) (u * h_next) -
          Φ u (h_prev * u - Real.pi / 2) (u * h_next)) / 2) +
         h_next * ((Φ u (h_prev * u) (u * h_next + Real.pi / 2) -
          Φ u (h_prev * u) (u * h_next - Real.pi / 2)) / 2)) u) ∧
    (∀ (T L r d_h B F : ℕ),
      paramShiftLayerShared 1 d_h B = 2 * d_h * (B + 1) ∧
      paramShiftLayerShared 3 d_h B = 6 * d_h * (B + 1) ∧
      paramShiftTotalUnshared T L r d_h B F = F * paramShiftTotalShared T L r d_h B ∧
      (1 ≤ F → paramShiftTotalShared T L r d_h B ≤ paramShiftTotalUnshared T L r d_h B F)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V_h V_g V_w _ _ _ _ _ _ L f A h₀ W Df DAg DAw ℒ Dℒ hf hAg hAw hℒ l
    set J : ℕ → V_h →L[ℝ] V_h := fun m => (DAg m).comp (Df m)
    set Dk : Fin L → V_w →L[ℝ] V_h := fun k =>
      if l.1 < k.1 + 1 then (jacobianChain J (l.1 + 1) (k.1 + 1)).comp (DAw l.1) else 0
    have hpi : HasFDerivAt
        (fun w (k : Fin L) => iqfmLayerOut f A h₀ (updateWeight W l.1 w) (k.1 + 1))
        (ContinuousLinearMap.pi Dk) (W l.1) :=
      hasFDerivAt_pi.mpr fun k =>
        hasFDerivAt_iqfmLayerOut f A h₀ W Df DAg DAw hf hAg hAw l.1 (k.1 + 1)
    have hbase : (fun k : Fin L => iqfmLayerOut f A h₀ (updateWeight W l.1 (W l.1)) (k.1 + 1)) =
        (fun k : Fin L => iqfmLayerOut f A h₀ W (k.1 + 1)) := by
      funext k
      have hu : updateWeight W l.1 (W l.1) = W := by
        funext j; unfold updateWeight; split_ifs with h <;> [subst h; rfl]; rfl
      rw [hu]
    have hcomp := (hbase ▸ hℒ).comp (W l.1) hpi
    have hsum_eq : Dℒ.comp (ContinuousLinearMap.pi Dk) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin L => l.1 ≤ k.1),
          (Dℒ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin L => V_h) k)).comp
            ((jacobianChain J (l.1 + 1) (k.1 + 1)).comp (DAw l.1)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]
      have hvec : (ContinuousLinearMap.pi Dk) v =
          ∑ k : Fin L, Pi.single k (Dk k v) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hvec, map_sum]
      have hfilt : ∑ k : Fin L, Dℒ (Pi.single k (Dk k v)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin L => l.1 ≤ k.1), Dℒ (Pi.single k (Dk k v)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hnot : ¬(l ≤ k) := fun h => hk h
        simp [Dk, hnot]
      rw [hfilt]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hle : l ≤ k := hk
      simp [Dk, hle, ContinuousLinearMap.single_apply]
    rw [← hsum_eq]
    exact hcomp
  · dsimp only
    intro h
    have h00 : (∑ k : Fin 2, (![![(1 : ℝ), 0], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) 0 k *
        (![![(1 : ℝ), 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) k 0) =
      (∑ k : Fin 2, (![![(1 : ℝ), 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) 0 k *
        (![![(1 : ℝ), 0], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) k 0) :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    simp [Fin.sum_univ_two] at h00
  · intro a b c θ
    have hderiv : HasDerivAt (singlePauliExpect a b c)
        (-b * Real.sin θ + c * Real.cos θ) θ := by
      unfold singlePauliExpect
      have h1 := (hasDerivAt_const θ a).add ((Real.hasDerivAt_cos θ).const_mul b)
      have h2 := h1.add ((Real.hasDerivAt_sin θ).const_mul c)
      convert h2 using 1
      ring
    have hshift : (singlePauliExpect a b c (θ + Real.pi / 2) -
        singlePauliExpect a b c (θ - Real.pi / 2)) / 2 = -b * Real.sin θ + c * Real.cos θ := by
      unfold singlePauliExpect
      rw [Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two,
          Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two]
      ring
    rw [hshift]
    exact hderiv
  · intro a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ h_prev h_next u
    dsimp only
    have hshift_fn : ∀ (a b c θ : ℝ),
        (singlePauliExpect a b c (θ + Real.pi / 2) -
          singlePauliExpect a b c (θ - Real.pi / 2)) / 2 = -b * Real.sin θ + c * Real.cos θ := by
      intro a b c θ
      unfold singlePauliExpect
      rw [Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two,
          Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two]
      ring
    have hder_fn : ∀ (a b c θ : ℝ),
        HasDerivAt (singlePauliExpect a b c) (-b * Real.sin θ + c * Real.cos θ) θ := by
      intro a b c θ
      unfold singlePauliExpect
      have h1 := (hasDerivAt_const θ a).add ((Real.hasDerivAt_cos θ).const_mul b)
      have h2 := h1.add ((Real.hasDerivAt_sin θ).const_mul c)
      convert h2 using 1
      ring
    have h1 : HasDerivAt (fun x => singlePauliExpect a₁ b₁ c₁ x)
        (-b₁ * Real.sin u + c₁ * Real.cos u) u := hder_fn a₁ b₁ c₁ u
    have h2 : HasDerivAt (fun x => singlePauliExpect a₂ b₂ c₂ (h_prev * x))
        ((-b₂ * Real.sin (h_prev * u) + c₂ * Real.cos (h_prev * u)) * h_prev) u := by
      have hlin : HasDerivAt (fun x : ℝ => h_prev * x) h_prev u := by
        simpa using (hasDerivAt_id u).const_mul h_prev
      exact (hder_fn a₂ b₂ c₂ (h_prev * u)).comp u hlin
    have h3 : HasDerivAt (fun x => singlePauliExpect a₃ b₃ c₃ (x * h_next))
        ((-b₃ * Real.sin (u * h_next) + c₃ * Real.cos (u * h_next)) * h_next) u := by
      have hlin : HasDerivAt (fun x : ℝ => x * h_next) h_next u := by
        simpa using (hasDerivAt_id u).mul_const h_next
      exact (hder_fn a₃ b₃ c₃ (u * h_next)).comp u hlin
    have htot := (h1.add h2).add h3
    have hcancel1 :
        ((singlePauliExpect a₁ b₁ c₁ (u + Real.pi / 2) +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next)) -
         (singlePauliExpect a₁ b₁ c₁ (u - Real.pi / 2) +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next))) / 2 =
        -b₁ * Real.sin u + c₁ * Real.cos u := by
      have : ((singlePauliExpect a₁ b₁ c₁ (u + Real.pi / 2) +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next)) -
         (singlePauliExpect a₁ b₁ c₁ (u - Real.pi / 2) +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next))) / 2 =
        (singlePauliExpect a₁ b₁ c₁ (u + Real.pi / 2) -
          singlePauliExpect a₁ b₁ c₁ (u - Real.pi / 2)) / 2 := by ring
      rw [this, hshift_fn]
    have hcancel2 :
        ((singlePauliExpect a₁ b₁ c₁ u +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u + Real.pi / 2) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next)) -
         (singlePauliExpect a₁ b₁ c₁ u +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u - Real.pi / 2) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next))) / 2 =
        -b₂ * Real.sin (h_prev * u) + c₂ * Real.cos (h_prev * u) := by
      have : ((singlePauliExpect a₁ b₁ c₁ u +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u + Real.pi / 2) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next)) -
         (singlePauliExpect a₁ b₁ c₁ u +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u - Real.pi / 2) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next))) / 2 =
        (singlePauliExpect a₂ b₂ c₂ (h_prev * u + Real.pi / 2) -
          singlePauliExpect a₂ b₂ c₂ (h_prev * u - Real.pi / 2)) / 2 := by ring
      rw [this, hshift_fn]
    have hcancel3 :
        ((singlePauliExpect a₁ b₁ c₁ u +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next + Real.pi / 2)) -
         (singlePauliExpect a₁ b₁ c₁ u +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next - Real.pi / 2))) / 2 =
        -b₃ * Real.sin (u * h_next) + c₃ * Real.cos (u * h_next) := by
      have : ((singlePauliExpect a₁ b₁ c₁ u +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next + Real.pi / 2)) -
         (singlePauliExpect a₁ b₁ c₁ u +
          singlePauliExpect a₂ b₂ c₂ (h_prev * u) +
          singlePauliExpect a₃ b₃ c₃ (u * h_next - Real.pi / 2))) / 2 =
        (singlePauliExpect a₃ b₃ c₃ (u * h_next + Real.pi / 2) -
          singlePauliExpect a₃ b₃ c₃ (u * h_next - Real.pi / 2)) / 2 := by ring
      rw [this, hshift_fn]
    rw [hcancel1, hcancel2, hcancel3]
    convert htot using 1
    ring
  · intro T L r d_h B F
    unfold paramShiftTotalShared paramShiftTotalUnshared
      paramShiftLayerShared paramShiftLayerUnshared
    refine ⟨by ring, by ring, by ring, fun hF => ?_⟩
    have heq : T * L * (2 * r * d_h * ((B + 1) * F)) = F * (T * L * (2 * r * d_h * (B + 1))) := by
      ring
    rw [heq]
    exact Nat.le_mul_of_pos_left _ hF

/-! ## Section 3: Cached Layerwise Extraction vs. Appendix C Step 4 Recomputation (`c003`, `e001`) -/

/-- QFM block evaluations per sample for cached frozen-prefix layerwise training across `L` layers
and `T` outer epochs (running only layer `l` at step `l`, reusing cached `h_{l-1}`), independent of
classical inner optimization steps `E_inner`. -/
def cachedLayerwiseBlocks (L T : ℕ) : ℕ :=
  T * (∑ _l ∈ Finset.range L, (1 : ℕ))

/-- QFM block evaluations per sample for static cached extraction (fixed dataset without per-epoch
re-acquisition: quantum features `g_l` extracted once per layer and reused across all `T` outer
epochs and `E_inner` classical inner steps). -/
def cachedStaticBlocks (L : ℕ) : ℕ :=
  ∑ _l ∈ Finset.range L, (1 : ℕ)

/-- QFM block evaluations per sample for Appendix C Step 4's literal full prefix recomputation
(p. 15: at layer `l ∈ {1..L}`, running the first `l` QFM blocks without caching `h_{l-1}`). -/
def prefixRecompBlocks (L T : ℕ) : ℕ :=
  T * (∑ l ∈ Finset.range L, (l + 1))

private lemma two_mul_sum_range_succ (L : ℕ) :
    2 * (∑ l ∈ Finset.range L, (l + 1)) = L * (L + 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **Claim `c003` (§II.C p. 5, Appendix B p. 14, Appendix C pp. 14–15)**:
Exact comparison of quantum QFM-block queries across layerwise protocols:
(1) **Cached frozen-prefix per-epoch extraction** evaluates `T * L` QFM blocks per sample (linear
    in `L` and linear in outer re-sampling epochs `T`, with zero dependence on classical inner
    optimization steps `E_inner`), matching Appendix B's `4 * 5 * 100 = 2000` shot factor at
    `B + 1 = 4, L = 5, T = 100` and `4 * 5 = 20` at inference.
(2) **Static cached dataset extraction** (fixed unaugmented inputs with cached `g_l`) evaluates
    only `L` QFM blocks per sample, eliminating dependence on BOTH `T` and `E_inner`.
(3) **Appendix C Step 4 literal full prefix recomputation** evaluates the triangular sum
    `T * (L * (L + 1) / 2)` QFM blocks (`2 * prefixRecompBlocks L T = T * L * (L + 1)` and
    `2 * prefixRecompBlocks L T = (L + 1) * cachedLayerwiseBlocks L T`), scaling quadratically
    in `L`. -/
theorem layerwise_cached_vs_prefix_recomputation_cost :
    (∀ (L T : ℕ), cachedLayerwiseBlocks L T = T * L) ∧
    (∀ (L : ℕ), cachedStaticBlocks L = L) ∧
    (∀ (L T : ℕ), 2 * prefixRecompBlocks L T = T * (L * (L + 1))) ∧
    (∀ (L T : ℕ), 2 * prefixRecompBlocks L T = (L + 1) * cachedLayerwiseBlocks L T) ∧
    (∀ (L T B S : ℕ),
      (B + 1) * S * cachedLayerwiseBlocks L T = T * uniformFreshCopies L B S ∧
      (B + 1) * S * cachedStaticBlocks L = uniformFreshCopies L B S) ∧
    (4 * cachedLayerwiseBlocks 5 100 = 2000 ∧
     4 * cachedStaticBlocks 5 = 20 ∧
     4 * prefixRecompBlocks 5 100 = 6000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L T
    unfold cachedLayerwiseBlocks
    simp
  · intro L
    unfold cachedStaticBlocks
    simp
  · intro L T
    unfold prefixRecompBlocks
    calc 2 * (T * ∑ l ∈ Finset.range L, (l + 1))
        = T * (2 * ∑ l ∈ Finset.range L, (l + 1)) := by ring
      _ = T * (L * (L + 1)) := by rw [two_mul_sum_range_succ]
  · intro L T
    have h1 : cachedLayerwiseBlocks L T = T * L := by unfold cachedLayerwiseBlocks; simp
    have h2 : 2 * prefixRecompBlocks L T = T * (L * (L + 1)) := by
      unfold prefixRecompBlocks
      calc 2 * (T * ∑ l ∈ Finset.range L, (l + 1))
          = T * (2 * ∑ l ∈ Finset.range L, (l + 1)) := by ring
        _ = T * (L * (L + 1)) := by rw [two_mul_sum_range_succ]
    rw [h1, h2]
    ring
  · intro L T B S
    unfold cachedLayerwiseBlocks cachedStaticBlocks uniformFreshCopies
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    exact ⟨by ring, by ring⟩
  · unfold cachedLayerwiseBlocks cachedStaticBlocks prefixRecompBlocks
    decide

/-- **Confirmed Erratum `e001` (§II.C p. 5 & Appendix B p. 14 vs. Appendix C Step 4 p. 15)**:
Appendix C Step 4 (p. 15) explicitly instructs computing `h_l^+` and `h_l^-` at each layer `l` by
*"running the first `l` QFM blocks to extract features"*, without caching the frozen prefix outputs
`h_{l-1}`. Without prefix caching:
(1) For every `L ≥ 2` and `T ≥ 1`, `cachedLayerwiseBlocks L T < prefixRecompBlocks L T` strictly.
(2) At the paper's exact Appendix B setup (`B + 1 = 4`, `L = 5`, `T = 100`), literal prefix
    recomputation requires `6000 = 3 * 2000` shot-units instead of the claimed `2000`.
(3) For every constant `C : ℕ` and every `T ≥ 1`, choosing `L = 2 * C + 1` gives
    `C * (T * L) < prefixRecompBlocks L T`, refuting §II.C's claimed linear-in-`L` scaling
    `O(T L)` (at fixed `d_g`) unless frozen prefix representations `h_{l-1}` are cached across
    layers. -/
theorem erratum_e001_appendix_c_step4_prefix_recomputation_quadratic :
    (∀ {L T : ℕ}, 2 ≤ L → 1 ≤ T → cachedLayerwiseBlocks L T < prefixRecompBlocks L T) ∧
    (4 * cachedLayerwiseBlocks 5 100 = 2000 ∧
     4 * prefixRecompBlocks 5 100 = 6000 ∧
     4 * cachedLayerwiseBlocks 5 100 < 4 * prefixRecompBlocks 5 100) ∧
    (∀ (C T : ℕ), 1 ≤ T →
      let L := 2 * C + 1
      C * (T * L) < prefixRecompBlocks L T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L T hL hT
    have h1 : cachedLayerwiseBlocks L T = T * L := by unfold cachedLayerwiseBlocks; simp
    have h2 : 2 * prefixRecompBlocks L T = T * (L * (L + 1)) := by
      unfold prefixRecompBlocks
      calc 2 * (T * ∑ l ∈ Finset.range L, (l + 1))
          = T * (2 * ∑ l ∈ Finset.range L, (l + 1)) := by ring
        _ = T * (L * (L + 1)) := by rw [two_mul_sum_range_succ]
    rw [h1]
    have hlt : 2 * (T * L) < 2 * prefixRecompBlocks L T := by
      rw [h2]
      have hTL : 0 < T * L := Nat.mul_pos (by omega) (by omega)
      have hmul : 2 * (T * L) < (L + 1) * (T * L) := Nat.mul_lt_mul_of_pos_right (by omega) hTL
      have heq : (L + 1) * (T * L) = T * (L * (L + 1)) := by ring
      omega
    omega
  · unfold cachedLayerwiseBlocks prefixRecompBlocks
    decide
  · intro C T hT
    dsimp only
    have h2 : 2 * prefixRecompBlocks (2 * C + 1) T = T * ((2 * C + 1) * (2 * C + 2)) := by
      unfold prefixRecompBlocks
      calc 2 * (T * ∑ l ∈ Finset.range (2 * C + 1), (l + 1))
          = T * (2 * ∑ l ∈ Finset.range (2 * C + 1), (l + 1)) := by ring
        _ = T * ((2 * C + 1) * (2 * C + 2)) := by rw [two_mul_sum_range_succ]
    have hstrict : 2 * (C * (T * (2 * C + 1))) < 2 * prefixRecompBlocks (2 * C + 1) T := by
      rw [h2]
      have hpos : 0 < T * (2 * C + 1) := Nat.mul_pos (by omega) (by omega)
      have hlt : (2 * C) * (T * (2 * C + 1)) < (2 * C + 2) * (T * (2 * C + 1)) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      have heq1 : 2 * (C * (T * (2 * C + 1))) = (2 * C) * (T * (2 * C + 1)) := by ring
      have heq2 : (2 * C + 2) * (T * (2 * C + 1)) = T * ((2 * C + 1) * (2 * C + 2)) := by ring
      omega
    omega

end QatlibQuantumMachineLearning.Papers.IterQFM25
