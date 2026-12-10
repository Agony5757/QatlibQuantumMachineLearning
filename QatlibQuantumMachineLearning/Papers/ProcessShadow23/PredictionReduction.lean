module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliPreparation

/-! Turning an accurate averaged predictor into a test for the Pauli preparation
alternative, following Eqs. (37)–(41). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21 (NonidentityPauli)
open scoped RealInnerProductSpace

/-- The physical output state of one of the preparation channels in the
null-versus-Pauli family of Section 4.1. -/
noncomputable def preparedOutput {n : ℕ} (chosen : Option (NonidentityPauli n)) (ε : ℝ)
    (hε : 3*ε ∈ Set.Icc (-1 : ℝ) 1) : MState (Reg n) :=
  match chosen with
  | none => depolarizingOutput n
  | some a => pauliPreparation a ε hε

/-- With source-level mean square error ε² on the observable list, the mean
predictor separates the maximally mixed output from every planted Pauli
direction in the list. This is the finite-input reduction in Eqs. (37)–(41). -/
theorem average_predictor_detects_pauli_preparation
    {n : ℕ} {S : Type*} [Fintype S] (C : Finset (NonidentityPauli n))
    (chosen : Option (NonidentityPauli n)) (hChosen : ∀ a, chosen = some a → a ∈ C)
    (ε : ℝ) (hε : 0 < ε) (hPhysical : 3*ε ∈ Set.Icc (-1 : ℝ) 1)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hMass : ∑ s, p s = 1)
    (input : S → MState (Reg n)) (guess : S → NonidentityPauli n → ℝ)
    (hError : ∀ a ∈ C, (∑ s, p s * (guess s a -
      inner ℝ (pauliObservable a.val)
        ((CPTPMap.replacement (preparedOutput chosen ε hPhysical)) (input s)).M)^2) ≤ ε^2) :
    (∃ a ∈ C, 3*ε/2 < ∑ s, p s * guess s a) ↔ chosen.isSome = true := by
  cases chosen with
  | none =>
    constructor
    · rintro ⟨a, ha, hBig⟩
      have hData := hError a ha
      simp only [preparedOutput, depolarizing_pauli_expectation] at hData
      have hClose := mean_error_le_of_mean_square p (fun s => guess s a) hp hMass 0 hε.le hData
      have hBound := (le_abs_self _).trans hClose
      exfalso
      linarith only [hBig, hBound, hε]
    · intro h
      cases h
  | some a =>
    have ha := hChosen a rfl
    have hData := hError a ha
    simp only [preparedOutput, pauli_preparation_expectation] at hData
    have hClose := mean_error_le_of_mean_square p (fun s => guess s a) hp hMass (3*ε) hε.le hData
    have hBound := (abs_le.mp hClose).1
    exact ⟨fun _ => rfl, fun _ => ⟨a, ha, by linarith only [hBound, hε]⟩⟩

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
