/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PurityReadout
import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.TensorRegisters

@[expose] public section

/-!
# The purification-assisted cooling observable

[PurifyLearn24], Observation 2 and Appendix B.2 express a large-register
moment as the single-copy expectation of a product observable whose second
factor acts on the small register.
-/

set_option autoImplicit false

open Matrix Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The expectation of a bipartite product operator can be computed by
inserting the small-register operator, tracing that register, and using
the retained operator against the large-register observable. -/
theorem bipartite_obs (X : Matrix (A × B) (A × B) ℂ) (O : Matrix A A ℂ) (T : Matrix B B ℂ) :
    (X * (O ⊗ₖ T)).trace =
      (traceSecond (X * ((1 : Matrix A A ℂ) ⊗ₖ T)) * O).trace := by
  have hprod : (((1 : Matrix A A ℂ) ⊗ₖ T) * (O ⊗ₖ (1 : Matrix B B ℂ))) = O ⊗ₖ T := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← hprod, ← Matrix.mul_assoc, ← Matrix.traceRight_trace]
  exact congrArg Matrix.trace (traceRight_local_mul O (X * ((1 : Matrix A A ℂ) ⊗ₖ T)))

/-- The one-copy measurement `O ⊗ ρ_B^t` has expectation
`Tr(O ρ_A^(t+1))` on the purification, as stated in [PurifyLearn24],
Theorem 4 and Appendix B.2. -/
theorem cooling_readout (ψ : Matrix A B ℂ) (O : Matrix A A ℂ) (t : ℕ) :
    (pureState ψ * (O ⊗ₖ (traceFirst (pureState ψ) ^ t))).trace =
      (O * traceSecond (pureState ψ) ^ (t + 1)).trace := by
  rw [bipartite_obs, virtual_cooling, Matrix.trace_mul_comm]

end Qatlib.Papers.PurifyLearn24.MainResults
