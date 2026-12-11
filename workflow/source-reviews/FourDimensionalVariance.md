# Two-qubit counterexamples to the variance comparison in Appendix F

This calculation uses the two-copy twirl `(F1)` and the complete-positivity order `(F2)` in the fixed arXiv edition. It treats the two-sided variance interpretation of the final paragraph. The selected learning cost is the elementary unitary-ansatz cost from Eq. (4). [arXiv:2009.14808v3](https://arxiv.org/abs/2009.14808v3)

## Ensemble and actual gradient

Take two qubits and let `W = H₂ ⊗ H₂` be the real Walsh matrix with entries in `{−1/2, 1/2}`. Here `H₂` is the normalized single-qubit Hadamard. Sample independent uniform permutations `P,Q` of the four rows and four columns, and independent diagonal matrices `D,E` with each diagonal entry uniform in `{1, i, −1, −i}`. The target is `V = D P W Q E`. Every target is unitary and every entry has modulus `1/2`.

Choose the readout `H = |0⟩⟨0|`, the normalized input `ψ = (|0⟩ + |1⟩)/√2`, and the generator `G = −Y` on the span of indices 0 and 1, extended by zero. The ansatz is `U(θ) = exp(−iθG)`. At zero its density tangent is `K = −i[G, |ψ⟩⟨ψ|] = diag(1,−1,0,0)`. Thus the actual parameter gradient at zero is

$$
g(V)=\operatorname{Tr}(VHV^\dagger K)=|V_{00}|^2-|V_{10}|^2 .
$$

It is zero for every target in the finite ensemble.

## Exact complete-positivity comparison

Use the Choi convention with index pairs (output, input). The Choi matrix of the two-copy channel is the ensemble mean of `vec(V⊗V) vec(V⊗V)†`. For Haar, the symmetric and alternating representations of `U(4)` on two copies have dimensions 10 and 6. Schur orthogonality gives Choi eigenvalues `1/10` on the symmetric–symmetric subspace and `1/6` on the alternating–alternating subspace. Both the Haar and finite-ensemble Choi matrices vanish on the mixed subspaces because `V⊗V` commutes with swap.

For the finite ensemble, the independent phases remove cross terms between distinct multisets of row indices or column indices. The exponent of each phase in a cross term is between −2 and 2, so the fourth-root average vanishes whenever that exponent is nonzero. In each surviving block use the normalized symmetric and alternating tensor basis of each unordered pair.

| Row pair | Column pair | Symmetric moment | Alternating moment |
|---|---|---:|---:|
| repeated | repeated | 1/16 | 0 |
| repeated | distinct | 1/8 | 0 |
| distinct | repeated | 1/8 | 0 |
| distinct | distinct | 1/12 | 1/6 |

For two distinct pairs the entries are `s = x+y` and `a = x−y`, where `x = Wᵢⱼ Wₖₗ` and `y = Wᵢₗ Wₖⱼ` after permuting rows and columns. They share the same random phase, and `sa* = x²−y² = 0`. For fixed distinct real Hadamard rows, coordinatewise sign products have two plus signs and two minus signs by orthogonality. Random distinct columns therefore have equal sign products with probability `1/3`. In that event `|s|² = 1/4`; the other `2/3` of the time `|a|² = 1/4`. The remaining rows of the table follow from each entry having modulus `1/2` and the `√2` factor of the normalized symmetric pair with distinct indices.

Consequently the relative Choi eigenvalues are `5/8`, `5/4`, `5/6` and `1`. The finite ensemble satisfies (F2) with `ε = 3/8`. The Choi test uses the same normalized channel as the appendix.

## Lower comparison

Haar symmetry gives zero mean. The two repeated entry moments are `1/10` each and the mixed squared-entry moment in the same column is `1/20`, as follows from its symmetric Choi block. Hence Haar variance is `1/10`. The finite-ensemble variance is zero, while the asserted lower comparison would give at least `(5/8)(1/10) = 1/16`. Mixing a fraction `t` of the finite ensemble with Haar also gives a violation for any `0 < t ≤ 1` using `ε = 3t/8`. Both mixture components have mean zero, so their variances average directly.

The Lean theorem `two_qubit_walsh_variance_counterexample` certifies both complete-positivity inequalities and the two centered variances for the normalized finite ensemble at `ε = 3/8`. Its companion results identify both linear maps with the actual two-copy conjugation integrals. The adjacent Python certificate also checks the finite permutation blocks with exact rational arithmetic. [Lean proof](../../QatlibQuantumMachineLearning/Papers/ScramblerGrad/WalshChoiOrder.lean)

## Upper comparison

Let \(H\) be normalized Haar and \(T_\mu\) the two-copy twirl for a law \(\mu\). By continuity and the finite support of the Walsh law, choose an open neighborhood \(O\) of the identity such that \(g(XU)^2 \le 1/40\) for all \(X \in O\) and all Walsh targets \(U\). Let \(m=H(O)>0\) and \(S\) be the law of \(XU\) formed by independent draws from \(H|_O/m\) and the Walsh law. Right invariance gives \(S \le H/m\). Left invariance and averaging of completely positive maps give the original Walsh sandwich with \(\epsilon_0=3/8\) for \(T_S\).

For any \(0<t\le m/2\), the measure \(R=(1+t)H-tS\) is a probability measure and \(T_R=(1+t)T_H-tT_S\). Its twirl differences satisfy

$$
T_R-(1-t\epsilon_0)T_H=t((1+\epsilon_0)T_H-T_S),\qquad
(1+t\epsilon_0)T_H-T_R=t(T_S-(1-\epsilon_0)T_H).
$$

Write \(a=\mathbb E_S g\) and \(b=\mathbb E_S g^2\), so \(a^2\le b\le 1/40\). The excess variance over the proposed upper bound is

$$
\operatorname{Var}_R(g)-(1+t\epsilon_0)\operatorname{Var}_H(g)
=t(1/16-b-ta^2)\ge t/40>0 .
$$

The Lean theorem `two_qubit_walsh_upper_variance_counterexample` gives a positive approximation parameter \(t\epsilon_0\) below any prescribed positive tolerance. Both counterexamples use the same physical two-qubit cost. The one-qubit variance bound remains valid in its stated scope. [Lean proof](../../QatlibQuantumMachineLearning/Papers/ScramblerGrad/WalshUpperVariance.lean)

## A sufficient condition in every finite dimension

For \(0\le \epsilon\le 1\), suppose the target probability law \(\nu\) satisfies

$$
(1-\epsilon)H(A)\ \le\ \nu(A)\ \le\ (1+\epsilon)H(A)
$$

for every measurable set \(A\), with \(H\) the normalized Haar law. This compares the expectation of every nonnegative squared deviation \((g-a)^2\) between the two laws. Choosing each law's own mean as the center yields the same factors for the centered variances. The Lean theorem `measure_order_gradient_variance` applies this measure hypothesis to the original learning cost in any finite dimension. Appendix F assumes the order on two-copy channels in (F2). [Lean result](../../QatlibQuantumMachineLearning/Papers/ScramblerGrad/ApproximateVariance.lean)
