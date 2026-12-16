/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.GenerativeAdv25.MainResults.SewingError
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.FiniteReferenceTraceError
public import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.FiniteDiamondNorm

@[expose] public section

/-!
# Stability of Pauli sewing

For [HuangEtAl2025Generative], Theorems 6 and 7, a Pauli expansion turns the
errors of learned observables or local inversions into spectral-norm errors of
two-register factors. Ordered multiplication accumulates these errors, and
unitary conjugation at the dilation level costs at most a factor of two in
diamond norm.

The word bounds compare with the ideal Pauli word and take the spectral
nearest-unitary inequality as an input for direct sewing. Identifying the
ideal word with the target tensor unitary, verifying the SVD projection rule,
and deriving the reduced channel and learning sample cost require separate
arguments.

[arXiv:2509.09033v1](https://arxiv.org/abs/2509.09033v1)
-/

namespace Qatlib.Papers.GenerativeAdv25.MainResults.SewingStability

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Papers.GenerativeAdv25.MainResults.SewingError (direct_sewing_bound)
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_unitary_le_one l2_norm_sandwich_le)
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.AdaptiveCP.BranchTrace (conjBranch)
open Qatlib.Foundations.PureStateMath (Operator)

variable {I J P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype P]

/-- The half-weighted identity and tensor expansion of a sewing factor, with the
learned observables on the first register. -/
noncomputable def pauliSewingFactor (A : P → Matrix I I ℂ) (B : P → Matrix J J ℂ) :
    Matrix (I × J) (I × J) ℂ :=
  (1 / 2 : ℂ) • (1 + ∑ p, A p ⊗ₖ B p)

/-- Perturbing the observables in a sewing factor costs at most half the sum of their
spectral-norm errors when the other register's operators have norm at most one. -/
theorem pauli_sewing_factor_error (A C : P → Matrix I I ℂ) (B : P → Matrix J J ℂ)
    (hB : ∀ p, ‖B p‖ ≤ 1) :
    ‖pauliSewingFactor A B - pauliSewingFactor C B‖ ≤
      (∑ p, ‖A p - C p‖) / 2 := by
  have hsub : ∀ p, (A p - C p) ⊗ₖ B p = A p ⊗ₖ B p - C p ⊗ₖ B p := by
    intro p
    ext ⟨i, j⟩ ⟨k, l⟩
    exact sub_mul _ _ _
  have hsplit : pauliSewingFactor A B - pauliSewingFactor C B =
      (1 / 2 : ℂ) • ∑ p, (A p - C p) ⊗ₖ B p := by
    simp only [pauliSewingFactor, hsub, Finset.sum_sub_distrib, ← smul_sub]
    congr 1
    abel
  rw [hsplit, norm_smul, norm_div, norm_one, Complex.norm_two, one_div,
    div_eq_inv_mul (∑ p, ‖A p - C p‖)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [l2_norm_kronecker]
  exact mul_le_of_le_one_right (norm_nonneg _) (hB p)

/-- Transporting the local-inversion discrepancy through the learned unitary yields the
half-sum spectral bound of [HuangEtAl2025Generative], Theorem 7, at one site. -/
theorem local_inversion_sewing_factor_error (A C : P → Matrix I I ℂ)
    (B : P → Matrix J J ℂ) (V : Matrix I I ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (hB : ∀ p, ‖B p‖ ≤ 1) :
    ‖pauliSewingFactor (fun p => V * A p * Vᴴ) B - pauliSewingFactor C B‖ ≤
      (∑ p, ‖Vᴴ * C p * V - A p‖) / 2 := by
  have hleft : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  refine (pauli_sewing_factor_error _ _ _ hB).trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun p _ => ?_) (by norm_num))
  have hcancel : V * (Vᴴ * C p * V) * Vᴴ = C p := by
    calc
      _ = (V * Vᴴ) * C p * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hleft]
  have hsplit : V * A p * Vᴴ - C p = V * (A p - Vᴴ * C p * V) * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hcancel]
  rw [hsplit, norm_sub_rev (Vᴴ * C p * V)]
  exact l2_norm_sandwich_le V (A p - Vᴴ * C p * V) Vᴴ (l2_norm_unitary_le_one hV)
    (by rw [Matrix.l2_opNorm_conjTranspose]; exact l2_norm_unitary_le_one hV)

/-- Direct sewing accumulates the local observable errors linearly. The learned unitary
factor at each site must be at least as close to its raw Pauli expansion as the ideal
factor, which accounts for the factor of two in the projection step of Theorem 6. -/
theorem heisenberg_sewing_spectral_bound {S : Type} (sites : List S)
    (A C : S → P → Matrix I I ℂ) (B : S → P → Matrix J J ℂ)
    (G : Matrix (I × J) (I × J) ℂ)
    (W : S → Matrix (I × J) (I × J) ℂ) (ε : S → ℝ)
    (hG : ‖G‖ ≤ 1)
    (hB : ∀ i ∈ sites, ∀ p, ‖B i p‖ ≤ 1)
    (hC : ∀ i ∈ sites, pauliSewingFactor (C i) (B i) ∈ Matrix.unitaryGroup (I × J) ℂ)
    (hW : ∀ i ∈ sites, W i ∈ Matrix.unitaryGroup (I × J) ℂ)
    (hproj : ∀ i ∈ sites, ‖W i - pauliSewingFactor (A i) (B i)‖ ≤
      ‖pauliSewingFactor (A i) (B i) - pauliSewingFactor (C i) (B i)‖)
    (hε : ∀ i ∈ sites, ∑ p, ‖A i p - C i p‖ ≤ ε i) :
    ‖G * (sites.map W).prod - G * (sites.map fun i => pauliSewingFactor (C i) (B i)).prod‖
      ≤ (sites.map ε).sum := by
  rw [← Matrix.mul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hG).trans ?_)
  refine direct_sewing_bound sites (fun i => pauliSewingFactor (C i) (B i)) W
    (fun i hi => l2_norm_unitary_le_one (hC i hi))
    (fun i hi => l2_norm_unitary_le_one (hW i hi)) ε (fun i hi => ?_)
  change ‖W i - pauliSewingFactor (C i) (B i)‖ ≤ ε i
  have hraw := (pauli_sewing_factor_error (A i) (C i) (B i) (hB i hi)).trans
    (div_le_div_of_nonneg_right (hε i hi) (by norm_num))
  let raw := pauliSewingFactor (A i) (B i)
  let ideal := pauliSewingFactor (C i) (B i)
  calc
    ‖W i - ideal‖ = ‖(W i - raw) + (raw - ideal)‖ := by
      congr 1
      abel
    _ ≤ ‖W i - raw‖ + ‖raw - ideal‖ := norm_add_le _ _
    _ ≤ ε i := by linarith [hproj i hi, hraw]

/-- Local-inversion sewing accumulates at most half the sum of the site inversion errors
in spectral norm, when the Pauli expansions produce unitary sewing factors. -/
theorem local_inversion_sewing_spectral_bound {S : Type} (sites : List S)
    (A C : S → P → Matrix I I ℂ) (B : S → P → Matrix J J ℂ)
    (G : Matrix (I × J) (I × J) ℂ) (V : S → Matrix I I ℂ) (ε : S → ℝ)
    (hG : ‖G‖ ≤ 1)
    (hB : ∀ i ∈ sites, ∀ p, ‖B i p‖ ≤ 1)
    (hV : ∀ i ∈ sites, V i ∈ Matrix.unitaryGroup I ℂ)
    (hC : ∀ i ∈ sites, pauliSewingFactor (C i) (B i) ∈ Matrix.unitaryGroup (I × J) ℂ)
    (hW : ∀ i ∈ sites, pauliSewingFactor (fun p => V i * A i p * (V i)ᴴ) (B i)
      ∈ Matrix.unitaryGroup (I × J) ℂ)
    (hε : ∀ i ∈ sites, ∑ p, ‖(V i)ᴴ * C i p * V i - A i p‖ ≤ ε i) :
    ‖G * (sites.map fun i => pauliSewingFactor (fun p => V i * A i p * (V i)ᴴ) (B i)).prod -
        G * (sites.map fun i => pauliSewingFactor (C i) (B i)).prod‖
      ≤ (sites.map ε).sum / 2 := by
  rw [← Matrix.mul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hG).trans ?_)
  rw [show (sites.map ε).sum / 2 = (sites.map fun i => ε i / 2).sum by
    simp [div_eq_mul_inv, List.sum_map_mul_right]]
  refine direct_sewing_bound sites (fun i => pauliSewingFactor (C i) (B i))
    (fun i => pauliSewingFactor (fun p => V i * A i p * (V i)ᴴ) (B i))
    (fun i hi => l2_norm_unitary_le_one (hC i hi))
    (fun i hi => l2_norm_unitary_le_one (hW i hi)) (fun i => ε i / 2) (fun i hi => ?_)
  exact (local_inversion_sewing_factor_error (A i) (C i) (B i) (V i) (hV i hi) (hB i hi)).trans
    (div_le_div_of_nonneg_right (hε i hi) (by norm_num))

/-- The unnormalized diamond-norm error of unitary conjugation on the full dilation
space is at most twice the spectral-norm error, uniformly over finite references. -/
theorem sewing_dilation_diamond_bound {D : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    finiteDiamondNorm (conjBranch U - conjBranch V) ≤ ENNReal.ofReal (2 * ‖U - V‖) := by
  apply (finiteDiamondNorm_le_iff_uniform D D _ _
    (mul_nonneg (by norm_num) (norm_nonneg _))).2
  intro r X
  rw [diamond_tensorLeft_map_sub, tensorLeft_conjBranch, tensorLeft_conjBranch]
  exact finite_reference_conjugation_error U V r X hU hV

end Qatlib.Papers.GenerativeAdv25.MainResults.SewingStability
