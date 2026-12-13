module

import QatlibQuantumMachineLearning.Papers.CertRobustQNN23.RotationNoiseRobustness

/-! Ordinary consumer for `CertRobustQNN23` (`arXiv:2211.00887v3`). -/

set_option autoImplicit false

namespace CertRobustQNN23Consumer

open QatlibQuantumMachineLearning.Papers.CertRobustQNN23
open scoped BigOperators Matrix

example (θ : ℝ) :
    (rotX θ)ᴴ * rotX θ = 1 ∧ 1 < eq2Surrogate 1 (fun _ => Real.pi / 4) 1 (fun _ => 1) :=
  ⟨(appendixA_eq2_surrogate_audit_and_lemma1.1 θ).1,
   appendixA_eq2_surrogate_audit_and_lemma1.2.1.2⟩

example (θ : ℝ) :
    rotX θ * projPlus * (rotX θ)ᴴ = projPlus ∧ rotX θ * projMinus * (rotX θ)ᴴ = projMinus :=
  lemma3_xbasis_counterexample_and_floor_repair.1 θ

example (K : ℕ) (C : Fin K) (ε : ℝ) (y_σ y_ρ : Fin K → ℝ)
    (hdp : ∀ k, Real.exp (-ε) * y_σ k ≤ y_ρ k ∧ y_ρ k ≤ Real.exp ε * y_σ k)
    (hgap : ∀ k, k ≠ C → Real.exp (2 * ε) * y_σ k < y_σ C) :
    ∀ k, k ≠ C → y_ρ k < y_ρ C :=
  theorem4_theorem6_dp_certified_robustness.1 K C ε y_σ y_ρ hdp hgap

example (K : ℕ) (C : Fin K) (ε ζ : ℝ) (ŷ_σ y_σ y_ρ : Fin K → ℝ)
    (hest : ∀ k, |ŷ_σ k - y_σ k| ≤ ζ)
    (hdp : ∀ k, Real.exp (-ε) * y_σ k ≤ y_ρ k ∧ y_ρ k ≤ Real.exp ε * y_σ k)
    (hgap : ∀ k, k ≠ C → Real.exp (2 * ε) * (ŷ_σ k + ζ) < ŷ_σ C - ζ) :
    ∀ k, k ≠ C → y_ρ k < y_ρ C :=
  theorem5_prop2_finite_shot_certificate.1 K C ε ζ ŷ_σ y_σ y_ρ hest hdp hgap

end CertRobustQNN23Consumer
