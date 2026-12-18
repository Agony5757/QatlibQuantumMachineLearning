module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Quantum kernels through the lens of entangled tensor kernels (`EntTensorKern26`)

Formalizes the finite-dimensional complex analogue of the entangled tensor kernel (ETK)
construction of S. Shin, R. Sweke, and H. Jeong (`arXiv:2503.20683v3`):

* Section III.B, Eqs. (25)–(32): tensor-product features, conjugate symmetry and
  positive-semidefinite Gram matrices for a positive-semidefinite core;
* the identity-core case: recovery of the product of local inner products;
* the fixed-core overlap kernel: its squared-modulus form, doubled-core ETK representation,
  and positive-semidefinite Gram matrices;
* Section III.C: the explicit `D² + D` dense multiplication count and its `2 d^(2N)` bound.

The general alternating-layer circuit standard form and its Choi/vectorization proof,
MPO contraction complexity, Mercer decomposition, and generalization analysis remain open.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.EntTensorKern26

open scoped BigOperators Matrix ComplexConjugate Kronecker ComplexOrder

/-- The tuple index set of an `N`-site tensor-product feature space with local dimensions `d k`. -/
abbrev TensorIdx {N : ℕ} (d : Fin N → ℕ) := ∀ k : Fin N, Fin (d k)

/-- Kernel value of a core matrix on two vectors: `⟨v|C|w⟩ = ∑_{i,j} conj(v i) * C i j * w j`. -/
def ipCore {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ) (v w : ι → ℂ) : ℂ :=
  ∑ i : ι, ∑ j : ι, (starRingEnd ℂ) (v i) * C i j * w j

/-- The tensor-product feature vector `F(x) = ⊗_k F⁽ᵏ⁾(x)`: entry at tuple `i` is `∏_k F k x (i k)`. -/
def etkFeature {N : ℕ} {d : Fin N → ℕ} {X : Type*} (F : ∀ k : Fin N, X → Fin (d k) → ℂ)
    (x : X) : TensorIdx d → ℂ :=
  fun i => ∏ k : Fin N, F k x (i k)

/-- The entangled tensor kernel value `K_C(x,x') = ⟨F(x)|C|F(x')⟩`. -/
def etkValue {N : ℕ} {d : Fin N → ℕ} {X : Type*} (C : Matrix (TensorIdx d) (TensorIdx d) ℂ)
    (F : ∀ k : Fin N, X → Fin (d k) → ℂ) (x x' : X) : ℂ :=
  ipCore C (etkFeature F x) (etkFeature F x')

/-- The local (per-site) inner product of two local feature vectors. -/
def localInner {N : ℕ} {d : Fin N → ℕ} {X : Type*} (F G : ∀ k : Fin N, X → Fin (d k) → ℂ)
    (k : Fin N) (x x' : X) : ℂ :=
  ∑ i : Fin (d k), (starRingEnd ℂ) (F k x i) * G k x' i

/-- `C = I` recovers the product kernel: `K_I(x,x') = ∏_k ⟨F⁽ᵏ⁾(x)|F⁽ᵏ⁾(x')⟩`. -/
theorem etkValue_one {N : ℕ} {d : Fin N → ℕ} {X : Type*} (F : ∀ k : Fin N, X → Fin (d k) → ℂ)
    (x x' : X) :
    etkValue 1 F x x' = ∏ k : Fin N, localInner F F k x x' := by
  have h1 : etkValue 1 F x x' =
      ∑ i : TensorIdx d, (starRingEnd ℂ) (etkFeature F x i) * etkFeature F x' i := by
    unfold etkValue ipCore
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.one_apply]
  rw [h1]
  have h2 : ∀ i : TensorIdx d,
      (starRingEnd ℂ) (etkFeature F x i) * etkFeature F x' i =
        ∏ k : Fin N, (starRingEnd ℂ) (F k x (i k)) * F k x' (i k) := by
    intro i
    simp only [etkFeature, map_prod, starRingEnd_apply, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  exact (Fintype.prod_sum (fun k j => (starRingEnd ℂ) (F k x j) * F k x' j)).symm

/-- The core-value is conjugate-symmetric for a Hermitian core. -/
theorem ipCore_hermitian {ι : Type*} [Fintype ι] {C : Matrix ι ι ℂ} (hC : C.IsHermitian)
    (v w : ι → ℂ) :
    ipCore C v w = (starRingEnd ℂ) (ipCore C w v) := by
  unfold ipCore
  have h : (starRingEnd ℂ) (∑ i : ι, ∑ j : ι, (starRingEnd ℂ) (w i) * C i j * v j) =
      ∑ i : ι, ∑ j : ι, w i * (starRingEnd ℂ) (C i j) * (starRingEnd ℂ) (v j) := by
    simp only [map_sum, map_mul, star_star, starRingEnd_apply]
  rw [h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hC.apply j i]
  simp only [starRingEnd_apply]
  ring

/-- The Gram matrix of an ETK with a positive semidefinite core is positive semidefinite:
it equals `Aᴴ C A` with the feature vectors as columns of `A`. -/
theorem ipCore_gram_posSemidef {ι : Type*} [Fintype ι] {m : ℕ} {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (v : Fin m → ι → ℂ) :
    Matrix.PosSemidef (fun a b : Fin m => ipCore C (v a) (v b)) := by
  let A : Matrix ι (Fin m) ℂ := fun i a => v a i
  have hG : (fun a b : Fin m => ipCore C (v a) (v b)) = Aᴴ * C * A := by
    ext a b
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ipCore, Finset.mul_sum]
    simp only [A, starRingEnd_apply, mul_assoc]
  rw [hG]
  exact hC.conjTranspose_mul_mul_same A

/-- The doubled core `C ⊗ C̄` used for the squared-modulus embedding quantum kernel. -/
def doubledCore {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  C ⊗ₖ C.map star

/-- The doubled feature vector `v ⊗ conj(v)`. -/
def doubledFeature {ι : Type*} [Fintype ι] (v : ι → ℂ) : ι × ι → ℂ :=
  fun p => v p.1 * (starRingEnd ℂ) (v p.2)

/-- The doubled core is positive semidefinite whenever the core is. -/
theorem doubledCore_posSemidef {ι : Type*} [Fintype ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    (doubledCore C).PosSemidef := by
  have hstar : (C.map star).PosSemidef := by
    have h : C.map star = (Cᴴ)ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [h]
    exact hC.conjTranspose.transpose
  exact hC.kronecker hstar

private lemma sum4_factor {ι : Type*} [Fintype ι] (A B : ι → ι → ℂ) :
    (∑ p : ι × ι, ∑ q : ι × ι, A p.1 q.1 * B p.2 q.2) =
      (∑ i : ι, ∑ i' : ι, A i i') * (∑ j : ι, ∑ j' : ι, B j j') := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]

/-- The squared-modulus identity: `⟨v ⊗ conj(v) | C ⊗ C̄ | w ⊗ conj(w)⟩ = |⟨v|C|w⟩|²`. -/
theorem ipCore_doubled {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ) (v w : ι → ℂ) :
    ipCore (doubledCore C) (doubledFeature v) (doubledFeature w) =
      ipCore C v w * (starRingEnd ℂ) (ipCore C v w) := by
  unfold ipCore doubledCore doubledFeature
  simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, map_sum, map_mul, star_star,
    starRingEnd_apply]
  have hterm : ∀ p q : ι × ι,
      star (v p.1) * v p.2 * (C p.1 q.1 * star (C p.2 q.2)) *
          (w q.1 * star (w q.2)) =
        (star (v p.1) * C p.1 q.1 * w q.1) *
          (v p.2 * star (C p.2 q.2) * star (w q.2)) := by
    intro p q
    ring
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => hterm p q))]
  rw [sum4_factor (fun i i' => star (v i) * C i i' * w i')
                  (fun j j' => v j * star (C j j') * star (w j'))]

/-- An ETK with a Hermitian core is conjugate-symmetric. -/
theorem etkValue_hermitian {N : ℕ} {d : Fin N → ℕ} {X : Type*}
    {C : Matrix (TensorIdx d) (TensorIdx d) ℂ} (hC : C.IsHermitian)
    (F : ∀ k : Fin N, X → Fin (d k) → ℂ) (x x' : X) :
    etkValue C F x x' = (starRingEnd ℂ) (etkValue C F x' x) := by
  exact ipCore_hermitian hC _ _

/-- Every finite Gram matrix of an ETK with a PSD core is positive semidefinite. -/
theorem etkValue_gram_posSemidef {N : ℕ} {d : Fin N → ℕ} {X : Type*} {m : ℕ}
    {C : Matrix (TensorIdx d) (TensorIdx d) ℂ} (hC : C.PosSemidef)
    (F : ∀ k : Fin N, X → Fin (d k) → ℂ) (x : Fin m → X) :
    Matrix.PosSemidef (fun a b : Fin m => etkValue C F (x a) (x b)) := by
  exact ipCore_gram_posSemidef hC (fun a => etkFeature F (x a))

/-- The squared-modulus kernel associated with an overlap induced by a fixed core. -/
def unitaryKernel {N : ℕ} {d : Fin N → ℕ} {X : Type*}
    (C : Matrix (TensorIdx d) (TensorIdx d) ℂ)
    (F : ∀ k : Fin N, X → Fin (d k) → ℂ) (x x' : X) : ℂ :=
  etkValue C F x x' * (starRingEnd ℂ) (etkValue C F x x')

/-- The squared-modulus kernel is the real state-overlap fidelity, embedded in `ℂ`. -/
theorem unitaryKernel_eq_normSq {N : ℕ} {d : Fin N → ℕ} {X : Type*}
    (C : Matrix (TensorIdx d) (TensorIdx d) ℂ)
    (F : ∀ k : Fin N, X → Fin (d k) → ℂ) (x x' : X) :
    unitaryKernel C F x x' = (Complex.normSq (etkValue C F x x') : ℂ) := by
  unfold unitaryKernel
  exact Complex.mul_conj _

/-- The squared-modulus kernel is the ETK obtained by doubling the core and feature vectors. -/
theorem unitaryKernel_eq_doubled {N : ℕ} {d : Fin N → ℕ} {X : Type*}
    (C : Matrix (TensorIdx d) (TensorIdx d) ℂ)
    (F : ∀ k : Fin N, X → Fin (d k) → ℂ) (x x' : X) :
    unitaryKernel C F x x' =
      ipCore (doubledCore C) (doubledFeature (etkFeature F x))
        (doubledFeature (etkFeature F x')) := by
  exact (ipCore_doubled C _ _).symm

/-- The squared-modulus kernel has positive-semidefinite finite Gram matrices. -/
theorem unitaryKernel_gram_posSemidef {N : ℕ} {d : Fin N → ℕ} {X : Type*} {m : ℕ}
    {C : Matrix (TensorIdx d) (TensorIdx d) ℂ} (hC : C.PosSemidef)
    (F : ∀ k : Fin N, X → Fin (d k) → ℂ) (x : Fin m → X) :
    Matrix.PosSemidef (fun a b : Fin m => unitaryKernel C F (x a) (x b)) := by
  simpa only [unitaryKernel, etkValue, ← ipCore_doubled] using
    (ipCore_gram_posSemidef (doubledCore_posSemidef hC)
      (fun a => doubledFeature (etkFeature F (x a))))

/-- Multiplications used by dense matrix-vector evaluation followed by a dot product. -/
def denseMultiplications (D : ℕ) : ℕ := D ^ 2 + D

/-- Dense evaluation uses at most `2 D²` multiplications, including the zero-dimensional case. -/
theorem denseMultiplications_le (D : ℕ) : denseMultiplications D ≤ 2 * D ^ 2 := by
  unfold denseMultiplications
  have hD : D ≤ D ^ 2 := by
    cases D with
    | zero => simp
    | succ D => exact le_self_pow (Nat.succ_le_succ (Nat.zero_le _)) (by norm_num)
  nlinarith

/-- For uniform local dimension `d`, dense ETK evaluation is bounded by `2 d^(2N)`. -/
theorem uniform_denseMultiplications_le (d N : ℕ) :
    denseMultiplications (d ^ N) ≤ 2 * d ^ (2 * N) := by
  calc
    denseMultiplications (d ^ N) ≤ 2 * (d ^ N) ^ 2 := denseMultiplications_le _
    _ = 2 * d ^ (2 * N) := by rw [← pow_mul, Nat.mul_comm N 2]

end QatlibQuantumMachineLearning.Papers.EntTensorKern26
