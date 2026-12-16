module

public import Qatlib.Concepts.ManyBody.Fields.SpinorSampling.Adaptive.PartialAddressBoxPoincare

set_option autoImplicit false

/-!
# Thin domain wrapper for KernelPlateau25 (arXiv:2501.07433v4)

Public domain re-export of the pinned upstream `Qatlib` finite-product variance
splitting and upper-bound theorems bound to Kairon, Jäger, and Krems,
*Equivalence between exponential concentration in quantum machine learning
kernels and barren plateaus in variational algorithms* (Phys. Rev. A 114,
022417, 2026; arXiv:2501.07433v4).
-/

namespace QatlibQuantumMachineLearning.Papers.KernelPlateau25

/-- Lemma 1, Eq. (11) (independent finite product law): the product-law variance is bounded
by the sum of the two coordinate variances averaged over the other coordinate. Delegated
directly to
`Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.BoxTensor.product_variance_bound`. -/
public theorem product_variance_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X)
    (q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Y) (f : X → Y → ℝ) :
    (p.expect fun x => q.expect fun y => f x y ^ 2) - (p.expect fun x => q.expect (f x)) ^ 2 ≤
      (p.expect fun x => q.variance (f x)) + q.expect fun y => p.variance fun x => f x y :=
  Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.BoxTensor.product_variance_bound p q f

/-- Lemma 2, Eq. (13) (independent finite product law): total variance splits into the average
conditional variance in the second coordinate plus the variance of the conditional mean.
Delegated directly to
`Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.BoxTensor.total_variance_split`. -/
public theorem total_variance_split {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X)
    (q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Y) (f : X → Y → ℝ) :
    ((p.expect fun x => q.variance (f x)) + p.variance fun x => q.expect (f x)) =
      (p.expect fun x => q.expect fun y => f x y ^ 2) - (p.expect fun x => q.expect (f x)) ^ 2 :=
  Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.BoxTensor.total_variance_split p q f

end QatlibQuantumMachineLearning.Papers.KernelPlateau25
