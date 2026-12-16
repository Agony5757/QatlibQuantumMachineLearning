/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ProductPOVM.TensorPauliTwirl

/-!
# Opposite phases cannot be separated by one linear observable

[ManyBodyLearn21], Proposition 2 and Appendix I, Lemma 9. Local Pauli
rotations suffice in the proof: their finite average has the same readout
on any two trace-one inputs. The argument also applies to mixed states.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ManyBodyLearn21

open Qatlib.Foundations.PureStateMath Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.ShadowModels.ProductPOVM
open scoped Classical BigOperators

/-- Expectation of a fixed one-copy observable after local Pauli conjugation. -/
noncomputable def orbitReadout (n : ℕ) (O ρ : Matrix (Reg n) (Reg n) ℂ) (w : PauliWord n) : ℝ :=
  (O * (pauliWordOp n w * ρ * (pauliWordOp n w).conjTranspose)).trace.re

/-- Every trace-one input gives precisely the same sum of measured expectations
over the finite set of product Pauli rotations. -/
theorem orbit_readout_sum (n : ℕ) (O ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.trace = 1) :
    ∑ w : PauliWord n, orbitReadout n O ρ w = (2 : ℝ)^n * O.trace.re := by
  unfold orbitReadout
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, tensor_pauli_twirl, hρ, mul_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
  rw [show (2:ℂ)^n = ((2:ℝ)^n : ℝ) by norm_cast]
  simp only [smul_eq_mul, Complex.re_ofReal_mul]

/-- No observable can have strictly positive expectation on every local Pauli
rotation of one state and nonpositive expectation on every rotation of another. -/
theorem no_orbit_separator (n : ℕ) (O ρ σ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1) :
    ¬ ((∀ w, 0 < orbitReadout n O ρ w) ∧ (∀ w, orbitReadout n O σ w ≤ 0)) := by
  rintro ⟨hp, hn⟩
  let _ : Nonempty (PauliWord n) := ⟨fun _ => Pauli1.I⟩
  have hpos := Finset.sum_pos (s := Finset.univ) (fun w _ => hp w) Finset.univ_nonempty
  have hneg := Finset.sum_nonpos (s := Finset.univ) (fun w _ => hn w)
  rw [orbit_readout_sum n O ρ hρ] at hpos
  rw [orbit_readout_sum n O σ hσ] at hneg
  linarith

end Qatlib.Papers.ManyBodyLearn21
