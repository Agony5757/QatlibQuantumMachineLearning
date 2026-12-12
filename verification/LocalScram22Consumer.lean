module

import QatlibQuantumMachineLearning.Concepts.UnitaryDesign.TracelessNorm
import QatlibQuantumMachineLearning.Papers.LocalScram22.LinearXEB
import QatlibQuantumMachineLearning.Papers.LocalScram22.CircuitProposition
import QatlibQuantumMachineLearning.Papers.LocalScram22.MPSBounds

open MeasureTheory
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
open QatlibQuantumMachineLearning.Papers.LocalScram22
open QatlibQuantumMachineLearning.Papers.ScramblerGrad
open scoped Matrix Kronecker

/-- Consumer check: `Concepts.UnitaryDesign` traceless HS norm scales linearly with
the ancilla dimension under `O ⊗ I_B`. -/
example {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    {O : Matrix A A ℂ} (hO : O.IsHermitian) :
    tracelessHSNormSq (O ⊗ₖ (1 : Matrix B B ℂ)) =
      (Fintype.card B : ℝ) * tracelessHSNormSq O :=
  tracelessHSNormSq_kronecker_one hO

/-- Consumer check: exact Haar average of `Δ(O_χ(V))` on `n ≥ 1` qubits (Eq. C.2). -/
example (n : ℕ) (hn : 1 ≤ n)
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    (ψ₀ : Fin 2 × (Fin (n - 1) → Fin 2) → ℂ) (hψ₀ : star ψ₀ ⬝ᵥ ψ₀ = 1) :
    (∫ V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ,
      tracelessHSNormSq (linearXEBObservable V ψ₀) ∂normalizedUnitaryHaar) =
      2 / ((2 : ℝ) ^ n + 1) :=
  haar_avg_tracelessHSNormSq_linearXEB_qubits n hn ψ₀ hψ₀

/-- Consumer check: Proposition 1 + Theorem 2 local-circuit linear-XEB barren plateau
variance is bounded by `2 F / 2^n`. -/
example (n : ℕ) (hn : 1 ≤ n) {R E : Type*}
    [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype E] [DecidableEq E]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × R) ℂ)]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin 2 × R) ℂ))
    (hMoment₁ : MatchesFirstMomentMeasure μ) (hMoment₂ : MatchesSecondMomentMeasure μ)
    (ψ₀ : Fin 2 × (Fin (n - 1) → Fin 2) → ℂ) (hψ₀ : star ψ₀ ⬝ᵥ ψ₀ = 1)
    (ρ₀ G : Matrix ((Fin 2 × R) × E) ((Fin 2 × R) × E) ℂ)
    (hρ : ρ₀.IsHermitian) (hG : G.IsHermitian)
    (Uminus' : Matrix.unitaryGroup ((Fin 2 × R) × E) ℂ)
    (Uplus : ℝ → Matrix.unitaryGroup ((Fin 2 × R) × E) ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix ((Fin 2 × R) × E) ((Fin 2 × R) × E) ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix ((Fin 2 × R) × E) ((Fin 2 × R) × E) ℂ)) i j) θ) :
    (∫ V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ,
      ((∫ W, (deriv (fun t => localCircuitCost (linearXEBObservable V ψ₀) ρ₀ W Uminus' (Uplus t)) θ) ^ 2 ∂μ) -
       (∫ W, deriv (fun t => localCircuitCost (linearXEBObservable V ψ₀) ρ₀ W Uminus' (Uplus t)) θ ∂μ) ^ 2)
      ∂normalizedUnitaryHaar) ≤
      2 * circuitVarianceFactor ρ₀ G Uminus' (Uplus θ) / (2 : ℝ) ^ n := by
  rw [linear_xeb_circuit_barren_plateau n hn μ hMoment₁ hMoment₂ ψ₀ hψ₀ ρ₀ G hρ hG Uminus' Uplus θ hU]
  have hDim : 1 < Fintype.card (Fin 2 × R) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hR : 1 ≤ Fintype.card R := Fintype.card_pos
    omega
  exact linear_xeb_variance_exp_le n
    (circuitVarianceFactor_nonneg hDim hρ hG Uminus' (Uplus θ))

/-- Consumer check: Theorem 1 finite-`n` sandwich bound and Theorem 2 Haar bound for
unitarily embedded MPS. -/
example (n : ℕ) (hn : 1 ≤ n)
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    (ψ₀ : Fin 2 × (Fin (n - 1) → Fin 2) → ℂ) (hψ₀ : star ψ₀ ⬝ᵥ ψ₀ = 1)
    {D C4 : ℝ} (hD : 1 ≤ D) (hC4 : 0 ≤ C4) :
    (∫ V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ,
      mpsOnSiteBothDesignVar D 2 n C4 (tracelessHSNormSq (linearXEBObservable V ψ₀)) 0
      ∂normalizedUnitaryHaar) ≤
      (2 / ((2 : ℝ) ^ n + 1)) * (C4 * (D ^ 2 - 1 / 2) / mpsWeingartenQ D 2 ^ 2) :=
  mps_theorem2_linear_xeb_haar_bound n hn hD hC4 ψ₀ hψ₀
