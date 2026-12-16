/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.QTrainLiu24.MainResults.ParameterCompression.SourceParameterCompression

import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Trainable coordinates of the QT block and mapping model

Each block in Figure 1 of [the source](https://arxiv.org/abs/2405.11304v2)
runs the addressed rotations and the adjacent CNOT chain. The parameter
account includes the dense weights and biases from Tables I–III.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QTrainLiu24.MainResults

open Qatlib.Papers.QTrainLiu24.MainResults.ParameterCompression
  (qubitCount qnnParams totalParams)

/-- An indexed rotation occurrence in the repeated QNN ansatz. -/
abbrev AngleSlot (blocks qubits : ℕ) := Fin blocks × Fin qubits

/-- Each block has one trainable angle per wire. -/
theorem angle_slot_count (blocks qubits : ℕ) :
    Fintype.card (AngleSlot blocks qubits) = qnnParams blocks qubits := by
  simp [AngleSlot, qnnParams]

/-- One affine layer with its weight matrix and bias vector. -/
def affineParams (input output : ℕ) : ℕ := input * output + output

/-- The trainable coordinate count of the dense layers listed in Tables I–III. -/
def mapParams (layers : List (ℕ × ℕ)) : ℕ :=
  (layers.map fun layer => affineParams layer.1 layer.2).sum

/-- The mapping topology shared by MNIST and FashionMNIST. -/
def digitsLayers : List (ℕ × ℕ) := [(14, 4), (4, 20), (20, 4), (4, 1)]

/-- The CIFAR-10 mapping topology from Table III. -/
def cifarLayers : List (ℕ × ℕ) := [(20, 40), (40, 200), (200, 40), (40, 1)]

/-- The trainable counts of the two printed mapping architectures. -/
theorem mapping_count : mapParams digitsLayers = 249 ∧ mapParams cifarLayers = 17121 := by
  decide

/-- Count angles and mapping coefficients at each printed block count. -/
def countRows (blocks : List ℕ) (qubits : ℕ) (layers : List (ℕ × ℕ)) : List ℕ :=
  blocks.map fun b => totalParams b qubits (mapParams layers)

/-- All QT parameter sizes in Tables I and II follow from the shared topology. -/
theorem digits_parameter_rows :
    countRows [16, 31, 46, 61, 76, 91, 106, 121] (qubitCount 6690) digitsLayers =
      [457, 652, 847, 1042, 1237, 1432, 1627, 1822] := by
  decide

/-- All QT parameter sizes in Table III follow from its topology. -/
theorem cifar_parameter_rows :
    countRows [19, 95, 171, 247, 323] (qubitCount 285226) cifarLayers =
      [17482, 18926, 20370, 21814, 23258] := by
  decide

/-- Indexed gates of the source ansatz. Only the rotations carry trainable angles. -/
inductive AnsGate (qubits : ℕ)
  | rotation (block : ℕ) (wire : Fin qubits)
  | cnot (control target : Fin qubits)

/-- Read the trainable angle address when a scheduled gate has one. -/
def angleOf {qubits : ℕ} : AnsGate qubits → Option (ℕ × Fin qubits)
  | .rotation b i => some (b, i)
  | .cnot _ _ => none

/-- One source block, beginning with one rotation on every wire. -/
def ansBlock (qubits block : ℕ) : List (AnsGate qubits) :=
  (List.finRange qubits).map (AnsGate.rotation block) ++
    (List.finRange (qubits - 1)).map fun i : Fin (qubits - 1) =>
      have hi := i.isLt
      AnsGate.cnot ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- The complete source schedule repeats the indexed blocks without sharing angles. -/
def ansWord (qubits : ℕ) : ℕ → List (AnsGate qubits)
  | 0 => []
  | b + 1 => ansWord qubits b ++ ansBlock qubits b

/-- Exactly one angle per wire per block is used by the source schedule. -/
theorem ansatz_angle_count (qubits blocks : ℕ) :
    ((ansWord qubits blocks).filterMap angleOf).length = qnnParams blocks qubits := by
  have hblock (b : ℕ) :
      ((ansBlock qubits b).filterMap angleOf).length = qubits := by
    simp [ansBlock, List.filterMap_map, Function.comp_def, angleOf, List.filterMap_none]
  induction blocks with
  | zero => simp [ansWord, qnnParams]
  | succ b ih =>
      simp [ansWord, ih, hblock, qnnParams, Nat.add_mul]

/-- The three-part comparison model uses the same 13-by-13 quantum block count. -/
theorem qcml_parameter_totals :
    4693 + qnnParams 13 13 + 140 = 5002 ∧
      145977 + qnnParams 13 13 + 140 = 146286 := by
  decide

end Qatlib.Papers.QTrainLiu24.MainResults
