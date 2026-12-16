/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.CircCompLiu24.MainResults.ParameterCompressionModel
import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# Chunk addresses for quantum parameter adaptation

In [the source](https://arxiv.org/abs/2410.09846v2), equations (5)–(8),
each measured basis label supplies one row of mapper outputs. Quotient
and remainder assign the requested target coordinates to those rows.
-/

set_option autoImplicit false

namespace Qatlib.Papers.CircCompLiu24.MainResults

open Qatlib.Papers.CircCompLiu24.MainResults (qubitCount)
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv QState BornProb)

/-- The ceiling of the target count divided by the positive output width. -/
def chunkCount (target width : ℕ) : ℕ :=
  target / width + if target % width = 0 then 0 else 1

/-- Enough mapper coordinates are available for every requested target parameter. -/
theorem chunk_count_covers (target width : ℕ) (hwidth : 0 < width) :
    target ≤ width * chunkCount target width := by
  have hsplit := Nat.div_add_mod target width
  have hrem := Nat.mod_lt target hwidth
  by_cases hzero : target % width = 0
  · simpa [chunkCount, hzero] using hsplit.symm.le
  · rw [chunkCount, ite_eq_right hzero, Nat.mul_add, Nat.mul_one]
    omega

/-- Any number of complete output rows covering the target is at least the ceiling. -/
theorem chunk_count_minimal (target width rows : ℕ) (hwidth : 0 < width)
    (hcover : target ≤ width * rows) : chunkCount target width ≤ rows := by
  have hsplit := Nat.div_add_mod target width
  by_cases hzero : target % width = 0
  · simp [chunkCount, hzero]
    exact (Nat.div_le_iff_le_mul_add_pred hwidth).2 (by omega)
  · rw [chunkCount, ite_eq_right hzero]
    by_contra! h
    have hmul : width * rows ≤ width * (target / width) :=
      Nat.mul_le_mul_left width (by omega)
    omega

/-- Zero-based row and column addresses, with the final unused outputs excluded. -/
def chunkAddress (target width : ℕ) (hwidth : 0 < width) :
    Fin target ↪ Fin (chunkCount target width) × Fin width where
  toFun i :=
    (⟨i.val / width, (Nat.div_lt_iff_lt_mul hwidth).2
      (by simpa [Nat.mul_comm] using i.isLt.trans_le (chunk_count_covers target width hwidth))⟩,
     ⟨i.val % width, Nat.mod_lt i.val hwidth⟩)
  inj' := by
    intro i j hij
    have hrow := congrArg (fun p : Fin (chunkCount target width) × Fin width => p.1.val) hij
    have hcol := congrArg (fun p : Fin (chunkCount target width) × Fin width => p.2.val) hij
    change i.val / width = j.val / width at hrow
    change i.val % width = j.val % width at hcol
    apply Fin.ext
    rw [← Nat.div_add_mod i.val width, hrow, hcol, Nat.div_add_mod]

/-- The first source computational basis registers address the available mapper rows. -/
def chunkBasis (target width : ℕ) :
    Fin (chunkCount target width) → Reg (qubitCount (chunkCount target width)) :=
  fun row => (bitVecEquiv _).symm ⟨row.val,
    row.isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩

/-- Select the target vector at its exact quotient-and-remainder addresses. -/
def batchedValues {α : Type} {target width : ℕ} (hwidth : 0 < width)
    (mapper : Reg (qubitCount (chunkCount target width)) → Fin width → α) :
    Fin target → α :=
  fun i => mapper (chunkBasis target width (chunkAddress target width hwidth i).1)
    (chunkAddress target width hwidth i).2

/-- Every valid chunk has a distinct computational-basis address. -/
theorem chunk_basis_injective (target width : ℕ) :
    Function.Injective (chunkBasis target width) := by
  intro i j heq
  have hc := (bitVecEquiv (qubitCount (chunkCount target width))).symm.injective heq
  exact Fin.ext (congrArg (fun k : Fin (2 ^ qubitCount (chunkCount target width)) => k.val) hc)

/-- Equations (6)–(7) pass the actual state’s Born weight at each row
to the coordinate chosen by quotient and remainder. -/
theorem born_batch_coordinate {α : Type} {target width : ℕ} (hwidth : 0 < width)
    (ψ : QState (Reg (qubitCount (chunkCount target width))))
    (mapper : Reg (qubitCount (chunkCount target width)) → ℝ → Fin width → α)
    (i : Fin target) (r : Fin (chunkCount target width)) (c : Fin width)
    (hr : r.val = i.val / width) (hc : c.val = i.val % width) :
    batchedValues hwidth (fun b => mapper b (BornProb ψ b)) i =
      mapper (chunkBasis target width r) (BornProb ψ (chunkBasis target width r)) c := by
  have hrow : (chunkAddress target width hwidth i).1 = r := Fin.ext hr.symm
  have hcol : (chunkAddress target width hwidth i).2 = c := Fin.ext hc.symm
  simp only [batchedValues, hrow, hcol]

/-- The paper's one-billion-parameter example has 30 and 20 qubits respectively. -/
theorem quantum_batch_example :
    qubitCount 1000000000 = 30 ∧ qubitCount (chunkCount 1000000000 1024) = 20 := by
  decide

/-- The state-vector dimension in the printed example is reduced by exactly 1024. -/
theorem quantum_batch_example_size :
    (2 : ℕ) ^ qubitCount 1000000000 =
      1024 * 2 ^ qubitCount (chunkCount 1000000000 1024) := by
  rw [quantum_batch_example.1, quantum_batch_example.2]
  decide

/-- A width that is not a power of two can give a different exact dimension ratio. -/
theorem rounded_batch_size_example :
    (2 : ℕ) ^ qubitCount (chunkCount 3 3) * 3 ≠ 2 ^ qubitCount 3 := by
  decide

/-- Both state vectors have positive qubit width in this exact memory-ratio counterexample. -/
theorem positive_width_ratio_example :
    qubitCount 7 = 3 ∧ qubitCount (chunkCount 7 3) = 2 ∧
      (2 : ℕ) ^ qubitCount (chunkCount 7 3) * 3 ≠ 2 ^ qubitCount 7 := by
  decide

/-- The entries of the two low-rank factors in the source LoRA update. -/
abbrev LoRaCell (rows cols rank : ℕ) :=
  (Fin rows × Fin rank) ⊕ (Fin rank × Fin cols)

/-- DoRA adds one magnitude coordinate for each target column. -/
abbrev DoRaCell (rows cols rank : ℕ) :=
  LoRaCell rows cols rank ⊕ Fin cols

/-- The factor entries have the parameter count used by equation (9). -/
theorem lora_cell_card (rows cols rank : ℕ) :
    Fintype.card (LoRaCell rows cols rank) = rank * (rows + cols) := by
  simp [LoRaCell, Nat.mul_add, Nat.mul_comm rows rank]

/-- The DoRA magnitude entries add exactly the term in equation (10). -/
theorem dora_cell_card (rows cols rank : ℕ) :
    Fintype.card (DoRaCell rows cols rank) = rank * (rows + cols) + cols := by
  change Fintype.card (LoRaCell rows cols rank ⊕ Fin cols) = _
  rw [Fintype.card_sum, lora_cell_card, Fintype.card_fin]

/-- Every LoRA factor entry fits in the chunk register of equation (9). -/
noncomputable def loraCellAddress (rows cols rank width : ℕ) (hwidth : 0 < width) :
    LoRaCell rows cols rank ↪
      Fin (chunkCount (rank * (rows + cols)) width) × Fin width :=
  ((Fintype.equivFin _).trans (finCongr (lora_cell_card rows cols rank))).toEmbedding.trans
    (chunkAddress (rank * (rows + cols)) width hwidth)

/-- Every DoRA factor or magnitude entry fits in the chunk register of equation (10). -/
noncomputable def doraCellAddress (rows cols rank width : ℕ) (hwidth : 0 < width) :
    DoRaCell rows cols rank ↪
      Fin (chunkCount (rank * (rows + cols) + cols) width) × Fin width :=
  ((Fintype.equivFin _).trans (finCongr (dora_cell_card rows cols rank))).toEmbedding.trans
    (chunkAddress (rank * (rows + cols) + cols) width hwidth)

end Qatlib.Papers.CircCompLiu24.MainResults
