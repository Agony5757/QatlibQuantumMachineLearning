/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliRecords
import Mathlib.Tactic

/-!
# Storage of actual local Pauli measurement records

[ManyBodyLearn21], §II p. 3 and Appendix A. Each shot records a choice of
X, Y or Z and an outcome sign at every site. The three-bit coding below
round-trips the measured records and their probabilities.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ManyBodyLearn21

open Qatlib Qatlib.Concepts.ShadowModels.ShadowChannel Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Foundations.InstrumentCore.Measurement
open scoped Classical ComplexOrder BigOperators

/-- Store a Pauli axis and its observed sign in three bits. -/
def writeSite (r : Fin 3 × Bool) : Fin 3 → Bool :=
  ![decide (r.1 = 1), decide (r.1 = 2), r.2]

/-- Decode the two axis bits and the sign of a local Pauli measurement. -/
def readSite (b : Fin 3 → Bool) : Fin 3 × Bool :=
  (if b 0 then 1 else if b 1 then 2 else 0, b 2)

/-- The storage map recovers every Pauli axis and eigenvalue sign. -/
theorem read_write (r : Fin 3 × Bool) : readSite (writeSite r) = r := by
  obtain ⟨a,b⟩ := r
  fin_cases a <;> cases b <;> decide

/-- The physical record of T shots on n sites fits in 3nT addressable bits.
The decoder reconstructs the entire input array. -/
theorem record_storage (n T : ℕ) (outcome : Fin T → Fin n → Fin 3 × Bool) :
    (fun t i => readSite (writeSite (outcome t i))) = outcome ∧
      Fintype.card (Fin T × Fin n × Fin 3) = 3*n*T := by
  constructor
  · funext t i
    exact read_write _
  · simp [Nat.mul_comm, Nat.mul_left_comm]

/-- The decoded record has the Born probability of the physical Pauli
instrument. Averaging the signs gives the exact uniform axis law. -/
theorem measured_record (n : ℕ) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ)
    (o : Fin n → Fin 3 × Bool) :
    (tensorPauliLaw n ρ hρ).prob (fun i => readSite (writeSite (o i))) =
      instrumentProb (tensorPauliInstrument n) ρ o ∧
    (∀ a : Fin n → Fin 3, ∑ b : Reg n, (tensorPauliLaw n ρ hρ).prob
      (fun i => readSite (writeSite (a i,b i))) = 1/(3^n : ℝ)) := by
  simpa only [read_write] using
    And.intro (tensor_pauli_born_record_law n ρ hρ o).1 (tensor_pauli_born_record_law n ρ hρ o).2.2

/-- Across T actual program branches the local-rotation implementation has
2nT unitary gates and nT single-site measurements, irrespective of outcomes. -/
theorem measurement_work (n T : ℕ) (axis : Fin T → Fin n → Fin 3) (outcome : Fin T → Reg n) :
    let leaf := fun t => observedLeaf 1 (tensorPauliProgram n (axis t)) (tensorPauliLeaf n (axis t) (outcome t))
    (∑ t, (leaf t).gates) = 2*n*T ∧ (∑ t, (leaf t).measurements) = n*T := by
  dsimp only
  have hw t := (tensor_pauli_actual_local_program n (axis t)).2.2.2 (outcome t)
  constructor
  · simp only [fun t => (hw t).2.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ac_rfl
  · simp only [fun t => (hw t).2.2.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ac_rfl

end Qatlib.Papers.ManyBodyLearn21
