import QatlibQuantumMachineLearning.Papers.ScramblerGrad.ChannelOrderCounterexample
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.CrossTermCounterexample
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.GeneralizedCost

open QatlibQuantumMachineLearning.Papers.ScramblerGrad

/-- The witness exposes a derivative of one to an ordinary importer
when the inverse target precedes the replacing qubit ansatz. -/
example (V : Matrix.unitaryGroup Bool ℂ) :
    deriv (fun t => targetThenAnsatzExpectation (qubitSign.kronecker (1 : HermitianMat Unit ℂ))
      (MState.pure (Ket.basis false ⊗ᵠ Ket.basis ())) (CPTPMap.replacement (phaseState t)) V) 0 = 1 :=
  (target_then_ansatz_replacement_deriv V).deriv

#check mean_reference_cost_deriv_zero
#check haar_mean_reference_cost_deriv_zero
#check haar_reference_differentiation_commutes
#check haar_target_then_ansatz_mean_deriv_eq_one
#check haar_traceless_cross_moment
#check haar_cross_term_differs_from_printed_C15
