module

import QatlibQuantumMachineLearning.Papers.KernelPlateau25.Upstream

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

-- Ordinary consumer check: product variance upper bound and total variance decomposition via the QML wrapper.
example {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) (f : X → Y → ℝ) :
    (p.expect fun x => q.expect fun y => f x y ^ 2) - (p.expect fun x => q.expect (f x)) ^ 2 ≤
      (p.expect fun x => q.variance (f x)) + q.expect fun y => p.variance fun x => f x y :=
  QatlibQuantumMachineLearning.Papers.KernelPlateau25.product_variance_bound p q f

example {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) (f : X → Y → ℝ) :
    (p.expect fun x => q.variance (f x)) + (p.variance fun x => q.expect (f x)) =
      (p.expect fun x => q.expect fun y => f x y ^ 2) - (p.expect fun x => q.expect (f x)) ^ 2 :=
  QatlibQuantumMachineLearning.Papers.KernelPlateau25.total_variance_split p q f
