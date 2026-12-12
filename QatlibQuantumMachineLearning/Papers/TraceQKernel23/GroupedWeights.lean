module

public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.SupportMultiplicity
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Squared norm of the grouped projected-kernel coefficients

Appendix C of arXiv:2311.13552v1 groups local Pauli occurrences into one coefficient
for each global word. The squared norm in Eq. (26) therefore depends on squared
multiplicities, whereas the total number of local occurrences counts each multiplicity once.
-/

@[expose] public section
namespace QatlibQuantumMachineLearning.Papers.TraceQKernel23

open Finset
noncomputable section

/-- The grouped coefficient for a global Pauli word in Eq. (C9). -/
def groupedPauliWeight {n : ℕ} (S : ℕ) (a : Fin n → Fin 4) : ℝ :=
  (pauliSupportMultiplicity S a : ℝ) / (2 ^ S * Real.sqrt (n.choose S))

/-- Squaring the grouped coefficients counts ordered pairs of occurrences of each word. -/
theorem groupedPauliWeight_sum_sq (n S : ℕ) :
    (∑ a : Fin n → Fin 4, groupedPauliWeight S a ^ 2) =
      ((∑ a : Fin n → Fin 4, pauliSupportMultiplicity S a ^ 2 : ℕ) : ℝ) /
        (4 ^ S * (n.choose S : ℝ)) := by
  have hp : ((2 : ℝ) ^ S) ^ 2 = 4 ^ S := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp only [groupedPauliWeight, div_pow, mul_pow, hp, Real.sq_sqrt (Nat.cast_nonneg _),
    Nat.cast_sum, Nat.cast_pow]
  simp only [div_eq_mul_inv, sum_mul]

/-- For any nonempty proper subsystem size the squared norm in Eq. (C9) strictly
exceeds one. The identity word occurs in every subsystem. -/
theorem one_lt_groupedPauliWeight_sum_sq {n S : ℕ} (hS : 0 < S) (hn : S < n) :
    1 < ∑ a : Fin n → Fin 4, groupedPauliWeight S a ^ 2 := by
  have hN : 0 < n.choose S := Nat.choose_pos hn.le
  have hNe : n.choose S ≠ 1 := fun h => by
    rcases Nat.choose_eq_one_iff.mp h with h | h <;> omega
  have hz : pauliSupport (0 : Fin n → Fin 4) = ∅ := by simp [pauliSupport]
  have hrep : 1 < pauliSupportMultiplicity S (0 : Fin n → Fin 4) := by
    simpa [pauliSupportMultiplicity, hz] using (by omega : 1 < n.choose S)
  have hsum : ∑ a : Fin n → Fin 4, pauliSupportMultiplicity S a <
      ∑ a : Fin n → Fin 4, pauliSupportMultiplicity S a ^ 2 := by
    apply sum_lt_sum
    · intro a _
      exact Nat.le_self_pow (by decide) _
    · refine ⟨0, mem_univ _, ?_⟩
      simpa [sq] using Nat.mul_lt_mul_of_pos_left hrep (zero_lt_one.trans hrep)
  rw [sum_pauliSupportMultiplicity, Nat.mul_comm] at hsum
  rw [groupedPauliWeight_sum_sq, lt_div_iff₀ (by positivity), one_mul]
  exact_mod_cast hsum

/-- For sizes between zero and the full register, Eq. (26)'s unit squared norm holds
exactly at the two endpoints. -/
theorem groupedPauliWeight_normalized_iff {n S : ℕ} (hn : S ≤ n) :
    (∑ a : Fin n → Fin 4, groupedPauliWeight S a ^ 2) = 1 ↔ S = 0 ∨ S = n := by
  constructor
  · intro heq
    by_contra! h
    exact (one_lt_groupedPauliWeight_sum_sq (Nat.pos_of_ne_zero h.1) (lt_of_le_of_ne hn h.2)).ne' heq
  · intro h
    have hN : n.choose S = 1 := Nat.choose_eq_one_iff.mpr (h.imp_right Eq.symm)
    have hsq (a : Fin n → Fin 4) : pauliSupportMultiplicity S a ^ 2 = pauliSupportMultiplicity S a := by
      have hcard := card_filter_le (localSupportChoices n S) (fun s => pauliSupport a ⊆ s)
      change pauliSupportMultiplicity S a ≤ (localSupportChoices n S).card at hcard
      rw [card_localSupportChoices, hN] at hcard
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with ha | ha <;> simp [ha]
    rw [groupedPauliWeight_sum_sq]
    simp_rw [hsq]
    simp [sum_pauliSupportMultiplicity, hN]

/-- For two qubits, the single-site coefficients in Eq. (C9) have squared norm 5/4. -/
theorem groupedPauliWeight_two_one :
    (∑ a : Fin 2 → Fin 4, groupedPauliWeight 1 a ^ 2) = 5 / 4 := by
  have h : (∑ a : Fin 2 → Fin 4, pauliSupportMultiplicity 1 a ^ 2) = 10 := by decide
  rw [groupedPauliWeight_sum_sq, h]
  norm_num

end
end QatlibQuantumMachineLearning.Papers.TraceQKernel23
