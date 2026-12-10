module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.QueryModel

open QatlibQuantumMachineLearning.Papers.ProcessShadow23
open scoped RealInnerProductSpace

set_option autoImplicit false

/-- Every tolerated reply for a qubit replacement channel depends on
the prepared qubit state through its observable expectation. -/
example (query : ProcessQuery (Fin 2)) (out : MState (Fin 2)) (reply : ℝ) :
    query.accepts (CPTPMap.replacement out) reply ↔
      |reply - inner ℝ query.observable out.M| ≤ query.tolerance :=
  replacement_query_iff query out reply
