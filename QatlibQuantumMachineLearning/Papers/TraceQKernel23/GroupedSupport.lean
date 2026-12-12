module

public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.GroupedWeights
public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.SubsystemPauli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Grouping the subsystem kernels of a common global state

Appendix C, Eqs. (C7)–(C10) of arXiv:2311.13552v1. All subsystem density matrices
in the sum are partial traces of the same two input states. Local Pauli words become
global words by extension with identity, so the number of repeated occurrences is
determined by the support of the global word.
-/

@[expose] public section
namespace QatlibQuantumMachineLearning.Papers.TraceQKernel23

open Finset
open Qatlib.Foundations.PureStateMath (Reg)
noncomputable section

/-- The equal-weight sum of local linear kernels over every size-`S` subsystem (C7). -/
def subsystemKernelSum {n : ℕ} (S : ℕ) (ρ σ : MState (Reg n)) : ℝ :=
  (Real.sqrt (n.choose S))⁻¹ * ∑ s ∈ localSupportChoices n S,
    traceFeature (subsystemReducedState s ρ).M (subsystemReducedState s σ).M

/-- The H-body linear projected kernel, normalized by the square root of the shell size. -/
def bodyPauliKernel {n : ℕ} (H : ℕ) (ρ σ : MState (Reg n)) : ℝ :=
  (Real.sqrt ((n.choose H * 3^H : ℕ) : ℝ))⁻¹ *
    ∑ a ∈ univ.filter (fun a : Fin n → Fin 4 => (pauliSupport a).card = H),
      traceFeature (pauliObs a) ρ.M * traceFeature (pauliObs a) σ.M

/-- The single-shell coefficient in the first case of Eq. (C9). -/
def bodyPauliWeight {n : ℕ} (H : ℕ) (a : Fin n → Fin 4) : ℝ :=
  if (pauliSupport a).card = H then (Real.sqrt ((n.choose H * 3^H : ℕ) : ℝ))⁻¹ else 0

/-- The H-body kernel has uniform coefficient on the weight-H Pauli shell. -/
theorem bodyPauliKernel_eq_weighted {n : ℕ} (H : ℕ) (ρ σ : MState (Reg n)) :
    bodyPauliKernel H ρ σ = weightedTraceKernel pauliObs (bodyPauliWeight H) ρ.M σ.M := by
  classical
  simp only [bodyPauliKernel, weightedTraceKernel, mul_sum, sum_filter, bodyPauliWeight,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_assoc]

/-- The H-body coefficients have unit squared norm whenever the shell exists. -/
theorem bodyPauliWeight_normalized {n H : ℕ} (h : H ≤ n) :
    (∑ a : Fin n → Fin 4, bodyPauliWeight H a ^ 2) = 1 := by
  classical
  have hpos := Nat.choose_pos h
  have hn : ((n.choose H * 3^H : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [bodyPauliWeight, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), ← sum_filter,
    sum_const, nsmul_eq_mul, card_pauliWords_weight, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    mul_inv_cancel₀ hn]

private theorem sum_supported_features {n : ℕ} (S : ℕ) (f : (Fin n → Fin 4) → ℝ) :
    (∑ s ∈ localSupportChoices n S, ∑ a ∈ pauliWordsSupported s, f a) =
      ∑ a, (pauliSupportMultiplicity S a : ℝ) * f a := by
  classical
  simp_rw [pauliWordsSupported, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [← sum_filter, sum_const, nsmul_eq_mul, pauliSupportMultiplicity]

/-- The kernel of reductions of two global states equals the weighted trace kernel
with the grouped coefficients of Eq. (C9). -/
theorem subsystemKernelSum_eq_grouped {n : ℕ} (S : ℕ) (ρ σ : MState (Reg n)) :
    subsystemKernelSum S ρ σ = weightedTraceKernel pauliObs (groupedPauliWeight S) ρ.M σ.M := by
  let f := fun a : Fin n → Fin 4 => traceFeature (pauliObs a) ρ.M * traceFeature (pauliObs a) σ.M
  have hterm (s : Finset (Fin n)) (hs : s ∈ localSupportChoices n S) :
      traceFeature (subsystemReducedState s ρ).M (subsystemReducedState s σ).M =
        (1 / 2 : ℝ)^S * ∑ a ∈ pauliWordsSupported s, f a := by
    rw [subsystemTraceKernel_eq_pauli, (mem_localSupportChoices s).mp hs]
    rfl
  unfold subsystemKernelSum weightedTraceKernel
  rw [sum_congr rfl hterm, ← mul_sum, sum_supported_features, mul_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [groupedPauliWeight, f, div_eq_mul_inv, one_mul, mul_inv_rev, inv_pow]
  ring

/-- Eq. (C8) resolved by the exact body weight of each Pauli word. -/
theorem subsystemKernelSum_eq_body {n S : ℕ} (hS : S ≤ n) (ρ σ : MState (Reg n)) :
    subsystemKernelSum S ρ σ =
      (2 ^ S * Real.sqrt (n.choose S))⁻¹ * ∑ H ∈ range (S+1),
        Real.sqrt ((n.choose H * 3^H : ℕ) : ℝ) * ((n-H).choose (S-H) : ℝ) *
          bodyPauliKernel H ρ σ := by
  classical
  let f := fun a : Fin n → Fin 4 => traceFeature (pauliObs a) ρ.M * traceFeature (pauliObs a) σ.M
  let g := fun a : Fin n → Fin 4 => (pauliSupportMultiplicity S a : ℝ) * f a
  have hshell (H : ℕ) (hH : H ∈ range (S+1)) :
      Real.sqrt ((n.choose H * 3^H : ℕ) : ℝ) * ((n-H).choose (S-H) : ℝ) * bodyPauliKernel H ρ σ =
        ∑ a ∈ univ.filter (fun a : Fin n → Fin 4 => (pauliSupport a).card = H), g a := by
    have hHS : H ≤ S := by simpa [Nat.lt_succ_iff] using hH
    have hpos := Nat.choose_pos (hHS.trans hS)
    have hne : Real.sqrt ((n.choose H * 3^H : ℕ) : ℝ) ≠ 0 := by positivity
    calc
      _ = ((n-H).choose (S-H) : ℝ) *
            ∑ a ∈ univ.filter (fun a : Fin n → Fin 4 => (pauliSupport a).card = H), f a := by
        unfold bodyPauliKernel
        dsimp only [f]
        field_simp [hne]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a ha
        have hw := (mem_filter.mp ha).2
        simp only [g, pauliSupportMultiplicity_eq_choose a (hw.trans_le hHS), hw]
  rw [sum_congr rfl hshell, sum_fiberwise_eq_sum_filter]
  have hall : (∑ a ∈ univ.filter (fun a : Fin n → Fin 4 => (pauliSupport a).card ∈ range (S+1)), g a)
        = ∑ a, g a := by
    apply sum_subset (filter_subset _ _)
    intro a ha hout
    have hlt : S < (pauliSupport a).card := by
      simpa [Nat.lt_succ_iff] using hout
    simp [g, pauliSupportMultiplicity_eq_zero a hlt]
  rw [hall, subsystemKernelSum_eq_grouped, weightedTraceKernel, mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [groupedPauliWeight, g, f, div_eq_mul_inv]
  ring

/-- For the full register the only subsystem contains every word once, and the
projected kernel is exactly the global trace overlap (C10). -/
theorem subsystemKernelSum_full {n : ℕ} (ρ σ : MState (Reg n)) :
    subsystemKernelSum n ρ σ = traceFeature ρ.M σ.M := by
  rw [subsystemKernelSum_eq_grouped, traceFeature_eq_pauli ρ.M σ.M]
  congr 1
  funext a
  have hc : (pauliSupport a).card ≤ n := by
    simpa using (card_le_univ (pauliSupport a))
  simp [groupedPauliWeight, pauliSupportMultiplicity_eq_choose a hc, one_div]

end
end QatlibQuantumMachineLearning.Papers.TraceQKernel23
