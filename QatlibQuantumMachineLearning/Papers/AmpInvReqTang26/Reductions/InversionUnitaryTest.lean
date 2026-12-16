/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# A unitary trace test at the saturated inversion bound

In the saturated case of the [inversion lower bound](https://arxiv.org/abs/2405.07625v1),
every first-query Kraus trace must vanish after an arbitrary known
unitary is inserted. Complex linearity and the span of the unitary
group force every such Kraus matrix to vanish.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

/-- A matrix whose trace pairing with every unitary vanishes is zero. -/
theorem inversion_unitary_trace_test {I : Type} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (hB : ∀ U ∈ Matrix.unitaryGroup I ℂ, (B * U).trace = 0) :
    B = 0 := by
  let f : Matrix I I ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => (B * M).trace
      map_add' M N := by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' c M := by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  have hs : Submodule.span ℂ (unitary (Matrix I I ℂ) : Set (Matrix I I ℂ)) ≤ f.ker :=
    Submodule.span_le.mpr fun U hU => hB U hU
  rw [CStarAlgebra.span_unitary] at hs
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  have hx : X ∈ f.ker := hs (Submodule.mem_top : X ∈ (⊤ : Submodule ℂ (Matrix I I ℂ)))
  change (B * X).trace = 0 at hx
  rwa [Matrix.zero_mul, Matrix.trace_zero]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
