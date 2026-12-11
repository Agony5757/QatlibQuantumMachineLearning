module

public import QatlibQuantumMachineLearning.Papers.LocalScram22.LinearXEB
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Local cost barren plateaus for variational quantum circuits (Proposition 1, Theorem 2)

Formalizes Section 2.3 and Appendix E of Garcia et al. (arXiv:2205.06679v3):
for a local cost `C_c = Tr(U ρ₀ U† (O ⊗ I_{A'}))` whose final local block `W` on
`S_O = A × R` forms a unitary 2-design, proves the exact derivative formula (Eq. E.2),
zero mean gradient (Eq. E.3), the exact variance factorization
`Var_W[∂_k C_c] = Δ(O) * (d_{S_O} / (d_A (d_{S_O}² - 1))) * Tr_{S_O}(Q_{S_O}²)`
(Eq. 2.12, Proposition 1), and combines it with Theorem 2 (Eq. C.2) to obtain the
exact `2 / (2^n + 1)` linear-XEB joint variance, Chebyshev concentration, and
exponential barren-plateau no-go theorem for learning Haar-random scramblers.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.LocalScram22

open MeasureTheory Filter
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
open QatlibQuantumMachineLearning.Papers.ScramblerGrad
open scoped Matrix Kronecker

variable {A R E : Type*} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
variable [Fintype E] [DecidableEq E]

/-- Embed a local observable `O` on subsystem `A` into `(A × R) × E` as
`(O ⊗ I_R) ⊗ I_E`. -/
def localCircuitObs (O : Matrix A A ℂ) : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
  (O ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ (1 : Matrix E E ℂ)

/-- Local cost function `C_c = Re Tr(U ρ₀ U† ((O ⊗ I_R) ⊗ I_E))` for a circuit split
`U = (W ⊗ I_E) U_-' U_+` where `W` acts on `S_O = A × R` (Eq. E.1). -/
noncomputable def localCircuitCost (O : Matrix A A ℂ)
    (ρ₀ : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (W : Matrix.unitaryGroup (A × R) ℂ)
    (Uminus' Uplus : Matrix.unitaryGroup ((A × R) × E) ℂ) : ℝ :=
  let Wfull : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
    (W : Matrix (A × R) (A × R) ℂ) ⊗ₖ (1 : Matrix E E ℂ)
  let U : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
    Wfull * (Uminus' : Matrix _ _ ℂ) * (Uplus : Matrix _ _ ℂ)
  (U * ρ₀ * Uᴴ * localCircuitObs (R := R) (E := E) O).trace.re

/-- The commutator-conjugated tangent operator
`Q = U_-' [U_+ ρ₀ U_+†, i G] U_-'† = U_-' (-i (G ρ_+ - ρ_+ G)) U_-'†` (Eq. E.2). -/
noncomputable def circuitGradientTangent
    (ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (Uminus' Uplus : Matrix.unitaryGroup ((A × R) × E) ℂ) :
    Matrix ((A × R) × E) ((A × R) × E) ℂ :=
  let ρp := (Uplus : Matrix _ _ ℂ) * ρ₀ * (Uplus : Matrix _ _ ℂ)ᴴ
  (Uminus' : Matrix _ _ ℂ) * ((-Complex.I) • (G * ρp - ρp * G)) * (Uminus' : Matrix _ _ ℂ)ᴴ

/-- The reduced tangent operator `Q_{S_O} = Tr_E(Q)` on `S_O = A × R` (Appendix E). -/
noncomputable def reducedCircuitTangent
    (ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (Uminus' Uplus : Matrix.unitaryGroup ((A × R) × E) ℂ) :
    Matrix (A × R) (A × R) ℂ :=
  partialTraceRight (circuitGradientTangent ρ₀ G Uminus' Uplus)

/-- The tangent operator `Q` is traceless because it is a unitary conjugate of a commutator. -/
theorem circuitGradientTangent_trace
    (ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (Uminus' Uplus : Matrix.unitaryGroup ((A × R) × E) ℂ) :
    (circuitGradientTangent ρ₀ G Uminus' Uplus).trace = 0 := by
  unfold circuitGradientTangent
  rw [Matrix.trace_mul_cycle]
  have hU : (Uminus' : Matrix ((A × R) × E) ((A × R) × E) ℂ)ᴴ *
      (Uminus' : Matrix ((A × R) × E) ((A × R) × E) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp Uminus'.property
  rw [hU, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm,
    sub_self, smul_zero]

/-- The reduced tangent `Q_{S_O} = Tr_E(Q)` is traceless. -/
theorem reducedCircuitTangent_trace
    (ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (Uminus' Uplus : Matrix.unitaryGroup ((A × R) × E) ℂ) :
    (reducedCircuitTangent ρ₀ G Uminus' Uplus).trace = 0 := by
  unfold reducedCircuitTangent
  rw [trace_partialTraceRight, circuitGradientTangent_trace]

/-- The tangent operator `Q` is Hermitian whenever `ρ₀` and `G` are Hermitian. -/
theorem circuitGradientTangent_isHermitian
    {ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ}
    (hρ : ρ₀.IsHermitian) (hG : G.IsHermitian)
    (Uminus' Uplus : Matrix.unitaryGroup ((A × R) × E) ℂ) :
    (circuitGradientTangent ρ₀ G Uminus' Uplus).IsHermitian := by
  have hconj : ∀ (U : Matrix.unitaryGroup ((A × R) × E) ℂ)
      (X : Matrix ((A × R) × E) ((A × R) × E) ℂ),
      X.IsHermitian → ((U : Matrix _ _ ℂ) * X * (U : Matrix _ _ ℂ)ᴴ).IsHermitian := by
    intro U X hX
    change ((U : Matrix _ _ ℂ) * X * (U : Matrix _ _ ℂ)ᴴ)ᴴ =
      (U : Matrix _ _ ℂ) * X * (U : Matrix _ _ ℂ)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.eq, ← Matrix.mul_assoc]
  have hcomm : ∀ (X : Matrix ((A × R) × E) ((A × R) × E) ℂ),
      X.IsHermitian → ((-Complex.I) • (G * X - X * G)).IsHermitian := by
    intro X hX
    change ((-Complex.I) • (G * X - X * G))ᴴ = (-Complex.I) • (G * X - X * G)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hG.eq, hX.eq]
    have hI : star (-Complex.I) = Complex.I := by
      rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    rw [hI, ← neg_sub (G * X) (X * G), smul_neg, ← neg_smul]
  unfold circuitGradientTangent
  exact hconj Uminus' _ (hcomm _ (hconj Uplus ρ₀ hρ))

/-- The reduced tangent `Q_{S_O}` is Hermitian whenever `ρ₀` and `G` are Hermitian. -/
theorem reducedCircuitTangent_isHermitian
    {ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ}
    (hρ : ρ₀.IsHermitian) (hG : G.IsHermitian)
    (Uminus' Uplus : Matrix.unitaryGroup ((A × R) × E) ℂ) :
    (reducedCircuitTangent ρ₀ G Uminus' Uplus).IsHermitian :=
  partialTraceRight_isHermitian (circuitGradientTangent_isHermitian hρ hG Uminus' Uplus)

/-- The architecture variance factor `F = (d_{S_O} / (d_A (d_{S_O}² - 1))) * Re Tr(Q_{S_O}²)`
for a fixed outer circuit configuration `(U_-', U_+)` (Appendix E). -/
noncomputable def circuitVarianceFactor
    (ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (Uminus' Uplus : Matrix.unitaryGroup ((A × R) × E) ℂ) : ℝ :=
  let Q := reducedCircuitTangent ρ₀ G Uminus' Uplus
  ((Fintype.card (A × R) : ℝ) /
    ((Fintype.card A : ℝ) * ((Fintype.card (A × R) : ℝ) ^ 2 - 1))) * (Q * Q).trace.re

/-- The architecture factor `F` is nonnegative whenever `ρ₀` and `G` are Hermitian
and `d_{S_O} ≥ 2`. -/
theorem circuitVarianceFactor_nonneg (hDim : 1 < Fintype.card (A × R)) [Nonempty A]
    {ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ}
    (hρ : ρ₀.IsHermitian) (hG : G.IsHermitian)
    (Uminus' Uplus : Matrix.unitaryGroup ((A × R) × E) ℂ) :
    0 ≤ circuitVarianceFactor ρ₀ G Uminus' Uplus := by
  unfold circuitVarianceFactor
  have hQ : (reducedCircuitTangent ρ₀ G Uminus' Uplus).IsHermitian :=
    reducedCircuitTangent_isHermitian hρ hG Uminus' Uplus
  have htr_nonneg : 0 ≤ (reducedCircuitTangent ρ₀ G Uminus' Uplus *
      reducedCircuitTangent ρ₀ G Uminus' Uplus).trace.re := by
    have h := hsNormSq_nonneg (reducedCircuitTangent ρ₀ G Uminus' Uplus)
    unfold hsNormSq at h
    rwa [hQ.eq] at h
  have hd_gt : (1 : ℝ) < (Fintype.card (A × R) : ℝ) := by exact_mod_cast hDim
  have hden : 0 < (Fintype.card (A × R) : ℝ) ^ 2 - 1 := by nlinarith
  have hA : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_nonneg (by positivity) htr_nonneg

/-- Equation (E.2): actual derivative of `localCircuitCost` with respect to an upstream
variational parameter `θ` equals `Re Tr_{S_O}(W Q_{S_O} W† (O ⊗ I_R))`. -/
theorem local_circuit_cost_deriv_eq
    (O : Matrix A A ℂ) (ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (hG : G.IsHermitian)
    (W : Matrix.unitaryGroup (A × R) ℂ)
    (Uminus' : Matrix.unitaryGroup ((A × R) × E) ℂ)
    (Uplus : ℝ → Matrix.unitaryGroup ((A × R) × E) ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix ((A × R) × E) ((A × R) × E) ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix ((A × R) × E) ((A × R) × E) ℂ)) i j) θ) :
    deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ =
      ((W : Matrix (A × R) (A × R) ℂ) * reducedCircuitTangent ρ₀ G Uminus' (Uplus θ) *
        (W : Matrix (A × R) (A × R) ℂ)ᴴ * (O ⊗ₖ (1 : Matrix R R ℂ))).trace.re := by
  let Uval (t : ℝ) : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
    (Uplus t : Matrix ((A × R) × E) ((A × R) × E) ℂ)
  let Wfull : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
    (W : Matrix (A × R) (A × R) ℂ) ⊗ₖ (1 : Matrix E E ℂ)
  let V : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
    Wfull * (Uminus' : Matrix ((A × R) × E) ((A × R) × E) ℂ)
  let M : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
    Vᴴ * localCircuitObs (R := R) (E := E) O * V
  have hcost (t : ℝ) :
      localCircuitCost O ρ₀ W Uminus' (Uplus t) =
        (Uval t * ρ₀ * (Uval t)ᴴ * M).trace.re := by
    unfold localCircuitCost
    change (V * Uval t * ρ₀ * (V * Uval t)ᴴ *
        localCircuitObs (R := R) (E := E) O).trace.re = _
    congr 1
    rw [Matrix.conjTranspose_mul]
    calc
      (V * Uval t * ρ₀ * ((Uval t)ᴴ * Vᴴ) * localCircuitObs (R := R) (E := E) O).trace
          = (V * (Uval t * ρ₀ * (Uval t)ᴴ * (Vᴴ * localCircuitObs (R := R) (E := E) O))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Uval t * ρ₀ * (Uval t)ᴴ * (Vᴴ * localCircuitObs (R := R) (E := E) O) * V).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Uval t * ρ₀ * (Uval t)ᴴ * M).trace := by
            simp only [M, Matrix.mul_assoc]
  have hUstar (i j : (A × R) × E) :
      HasDerivAt (fun t => ((Uval t)ᴴ) i j)
        (((Uval θ)ᴴ * (Complex.I • G)) i j) θ := by
    have h1 : HasDerivAt (fun t => ((Uval t)ᴴ) i j)
        (Complex.conjCLE (((-Complex.I) • G * Uval θ) j i)) θ := by
      simpa [Uval, Function.comp_def, Matrix.conjTranspose_apply, Complex.conjCLE_apply,
        Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ (hU j i)
    have heq :
        Complex.conjCLE (((-Complex.I) • G * Uval θ) j i) =
          (((Uval θ)ᴴ * (Complex.I • G)) i j) := by
      have hct := congrFun (congrFun (show ((-Complex.I) • G * Uval θ)ᴴ =
          (Uval θ)ᴴ * (Complex.I • G) by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hG.eq]
        have hI : star (-Complex.I) = Complex.I := by
          rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
        rw [hI]) i) j
      simpa [Matrix.conjTranspose_apply, Complex.conjCLE_apply, Complex.star_def] using hct
    rw [heq] at h1
    exact h1
  let Afun (t : ℝ) : Matrix ((A × R) × E) ((A × R) × E) ℂ := Uval t * ρ₀
  let dA : Matrix ((A × R) × E) ((A × R) × E) ℂ := ((-Complex.I) • G * Uval θ) * ρ₀
  have hA (i j : (A × R) × E) : HasDerivAt (fun t => Afun t i j) (dA i j) θ := by
    change HasDerivAt (fun t => ∑ k, Uval t i k * ρ₀ k j)
      (∑ k, ((-Complex.I) • G * Uval θ) i k * ρ₀ k j) θ
    exact HasDerivAt.fun_sum fun k _ => (hU i k).mul_const (ρ₀ k j)
  let Bfun (t : ℝ) : Matrix ((A × R) × E) ((A × R) × E) ℂ := Afun t * (Uval t)ᴴ
  let dB : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
    dA * (Uval θ)ᴴ + Afun θ * ((Uval θ)ᴴ * (Complex.I • G))
  have hB (i j : (A × R) × E) : HasDerivAt (fun t => Bfun t i j) (dB i j) θ := by
    change HasDerivAt (fun t => ∑ k, Afun t i k * ((Uval t)ᴴ) k j)
      (∑ k, dA i k * ((Uval θ)ᴴ) k j +
        ∑ k, Afun θ i k * (((Uval θ)ᴴ * (Complex.I • G)) k j)) θ
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => (hA i k).mul (hUstar k j))
    simpa [Finset.sum_add_distrib] using hsum
  have hTr : HasDerivAt (fun t => (Bfun t * M).trace) ((dB * M).trace) θ := by
    change HasDerivAt (fun t => ∑ i, ∑ j, Bfun t i j * M j i)
      (∑ i, ∑ j, dB i j * M j i) θ
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hB i j).mul_const (M j i)
  have hRe : HasDerivAt (fun t => (Bfun t * M).trace.re) ((dB * M).trace.re) θ := by
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hTr
    simpa [Function.comp_def] using hcomp
  have hdB_eq :
      dB = (-Complex.I) • (G * (Uval θ * ρ₀ * (Uval θ)ᴴ) - (Uval θ * ρ₀ * (Uval θ)ᴴ) * G) := by
    dsimp only [dB, dA, Afun]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_sub, sub_eq_add_neg, ← neg_smul, neg_neg]
    simp only [Matrix.mul_assoc]
  have hDerivEq : deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ = (dB * M).trace.re := by
    have hfun : (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) =
        fun t => (Bfun t * M).trace.re := funext hcost
    rw [hfun]
    exact hRe.deriv
  rw [hDerivEq, hdB_eq]
  congr 1
  have hQ :
      (((-Complex.I) • (G * (Uval θ * ρ₀ * (Uval θ)ᴴ) - (Uval θ * ρ₀ * (Uval θ)ᴴ) * G)) * M).trace =
      (circuitGradientTangent ρ₀ G Uminus' (Uplus θ) *
        (Wfullᴴ * localCircuitObs (R := R) (E := E) O * Wfull)).trace := by
    unfold circuitGradientTangent
    dsimp only [M, V, Uval]
    rw [Matrix.conjTranspose_mul]
    set X : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
      (-Complex.I) • (G * ((Uplus θ : Matrix _ _ ℂ) * ρ₀ * (Uplus θ : Matrix _ _ ℂ)ᴴ) -
        ((Uplus θ : Matrix _ _ ℂ) * ρ₀ * (Uplus θ : Matrix _ _ ℂ)ᴴ) * G)
    set Um : Matrix ((A × R) × E) ((A × R) × E) ℂ :=
      (Uminus' : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    calc
      (X * (Umᴴ * Wfullᴴ * localCircuitObs (R := R) (E := E) O * (Wfull * Um))).trace
          = ((X * (Umᴴ * (Wfullᴴ * localCircuitObs (R := R) (E := E) O * Wfull))) * Um).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Um * (X * (Umᴴ * (Wfullᴴ * localCircuitObs (R := R) (E := E) O * Wfull)))).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Um * X * Umᴴ * (Wfullᴴ * localCircuitObs (R := R) (E := E) O * Wfull)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hQ]
  have hWconj :
      Wfullᴴ * localCircuitObs (R := R) (E := E) O * Wfull =
        ((W : Matrix (A × R) (A × R) ℂ)ᴴ * (O ⊗ₖ (1 : Matrix R R ℂ)) *
          (W : Matrix (A × R) (A × R) ℂ)) ⊗ₖ (1 : Matrix E E ℂ) := by
    dsimp only [Wfull, localCircuitObs]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [hWconj, trace_mul_kronecker_one]
  set Qr : Matrix (A × R) (A × R) ℂ := reducedCircuitTangent ρ₀ G Uminus' (Uplus θ)
  set Wm : Matrix (A × R) (A × R) ℂ := (W : Matrix (A × R) (A × R) ℂ)
  set OA : Matrix (A × R) (A × R) ℂ := O ⊗ₖ (1 : Matrix R R ℂ)
  calc
    (Qr * (Wmᴴ * OA * Wm)).trace
        = ((Qr * (Wmᴴ * OA)) * Wm).trace := by simp only [Matrix.mul_assoc]
    _ = (Wm * (Qr * (Wmᴴ * OA))).trace := by rw [Matrix.trace_mul_comm]
    _ = (Wm * Qr * Wmᴴ * OA).trace := by simp only [Matrix.mul_assoc]

/-- Proposition 1 (mean, Eq. E.3): when the local block `W` on `S_O = A × R` matches the
first Haar moment, the expected derivative of `localCircuitCost` vanishes identically. -/
theorem circuit_local_gradient_mean_zero
    [MeasurableSpace (Matrix.unitaryGroup (A × R) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (A × R) ℂ))
    (hMoment₁ : MatchesFirstMomentMeasure μ)
    (O : Matrix A A ℂ) (ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (hG : G.IsHermitian)
    (Uminus' : Matrix.unitaryGroup ((A × R) × E) ℂ)
    (Uplus : ℝ → Matrix.unitaryGroup ((A × R) × E) ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix ((A × R) × E) ((A × R) × E) ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix ((A × R) × E) ((A × R) × E) ℂ)) i j) θ) :
    (∫ W, deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ ∂μ) = 0 := by
  have hfun :
      (fun W : Matrix.unitaryGroup (A × R) ℂ =>
        deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ) =
      fun W : Matrix.unitaryGroup (A × R) ℂ =>
        ((W : Matrix (A × R) (A × R) ℂ) * reducedCircuitTangent ρ₀ G Uminus' (Uplus θ) *
          (W : Matrix (A × R) (A × R) ℂ)ᴴ * (O ⊗ₖ (1 : Matrix R R ℂ))).trace.re :=
    funext fun W => local_circuit_cost_deriv_eq O ρ₀ G hG W Uminus' Uplus θ hU
  rw [hfun]
  have htr0 : (reducedCircuitTangent ρ₀ G Uminus' (Uplus θ)).trace = 0 :=
    reducedCircuitTangent_trace ρ₀ G Uminus' (Uplus θ)
  have hInt (i j : A × R) :
      Integrable (fun W : Matrix.unitaryGroup (A × R) ℂ =>
        ((W : Matrix (A × R) (A × R) ℂ) * reducedCircuitTangent ρ₀ G Uminus' (Uplus θ) *
          (W : Matrix (A × R) (A × R) ℂ)ᴴ) i j) μ :=
    (hMoment₁ (reducedCircuitTangent ρ₀ G Uminus' (Uplus θ)) i j).1
  have htr_expand (W : Matrix.unitaryGroup (A × R) ℂ) :
      ((W : Matrix (A × R) (A × R) ℂ) * reducedCircuitTangent ρ₀ G Uminus' (Uplus θ) *
        (W : Matrix (A × R) (A × R) ℂ)ᴴ * (O ⊗ₖ (1 : Matrix R R ℂ))).trace =
      ∑ i : A × R, ∑ j : A × R,
        ((W : Matrix (A × R) (A × R) ℂ) * reducedCircuitTangent ρ₀ G Uminus' (Uplus θ) *
          (W : Matrix (A × R) (A × R) ℂ)ᴴ) i j * (O ⊗ₖ (1 : Matrix R R ℂ)) j i := rfl
  have hIntTr : Integrable (fun W : Matrix.unitaryGroup (A × R) ℂ =>
      ((W : Matrix (A × R) (A × R) ℂ) * reducedCircuitTangent ρ₀ G Uminus' (Uplus θ) *
        (W : Matrix (A × R) (A × R) ℂ)ᴴ * (O ⊗ₖ (1 : Matrix R R ℂ))).trace) μ := by
    simp_rw [htr_expand]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hInt i j).mul_const _
  change (∫ W, Complex.reCLM (((W : Matrix (A × R) (A × R) ℂ) *
      reducedCircuitTangent ρ₀ G Uminus' (Uplus θ) *
      (W : Matrix (A × R) (A × R) ℂ)ᴴ * (O ⊗ₖ (1 : Matrix R R ℂ))).trace) ∂μ) = 0
  rw [Complex.reCLM.integral_comp_comm hIntTr]
  have hzero : (∫ W : Matrix.unitaryGroup (A × R) ℂ,
      ((W : Matrix (A × R) (A × R) ℂ) * reducedCircuitTangent ρ₀ G Uminus' (Uplus θ) *
        (W : Matrix (A × R) (A × R) ℂ)ᴴ * (O ⊗ₖ (1 : Matrix R R ℂ))).trace ∂μ) = 0 := by
    simp_rw [htr_expand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hInt i j).mul_const _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hInt i j).mul_const _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_mul_const, (hMoment₁ _ i j).2, htr0, zero_div, zero_mul, zero_mul]
  rw [hzero, map_zero]

/-- Proposition 1 (variance, Eq. 2.12 and Appendix E): for any unitary 2-design measure `μ`
on `S_O = A × R` with `d_{S_O} ≥ 2`, the gradient second moment (and variance) factors
exactly as `Δ(O) * circuitVarianceFactor ρ₀ G Uminus' (Uplus θ)`. -/
theorem circuit_local_gradient_second_moment_eq [Nonempty A] [Nonempty R]
    [MeasurableSpace (Matrix.unitaryGroup (A × R) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (A × R) ℂ))
    (hMoment₂ : MatchesSecondMomentMeasure μ)
    (O : Matrix A A ℂ) (hO : O.IsHermitian)
    (ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (hρ : ρ₀.IsHermitian) (hG : G.IsHermitian)
    (Uminus' : Matrix.unitaryGroup ((A × R) × E) ℂ)
    (Uplus : ℝ → Matrix.unitaryGroup ((A × R) × E) ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix ((A × R) × E) ((A × R) × E) ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix ((A × R) × E) ((A × R) × E) ℂ)) i j) θ) :
    (∫ W, (deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ) ^ 2 ∂μ) =
      tracelessHSNormSq O * circuitVarianceFactor ρ₀ G Uminus' (Uplus θ) := by
  let Q : Matrix (A × R) (A × R) ℂ := reducedCircuitTangent ρ₀ G Uminus' (Uplus θ)
  let OA : Matrix (A × R) (A × R) ℂ := O ⊗ₖ (1 : Matrix R R ℂ)
  let OB : Matrix (A × R) (A × R) ℂ := tracelessPart OA
  have hQ_tr : Q.trace = 0 := reducedCircuitTangent_trace ρ₀ G Uminus' (Uplus θ)
  have hQ_herm : Q.IsHermitian := reducedCircuitTangent_isHermitian hρ hG Uminus' (Uplus θ)
  have hOA_herm : OA.IsHermitian := by
    change (O ⊗ₖ (1 : Matrix R R ℂ))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, hO.eq, Matrix.conjTranspose_one]
  have hOB_tr : OB.trace = 0 := tracelessPart_trace OA
  have hOB_herm : OB.IsHermitian := tracelessPart_isHermitian hOA_herm
  have hDeriv (W : Matrix.unitaryGroup (A × R) ℂ) :
      ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OB).trace =
        ((deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ : ℝ) : ℂ) := by
    rw [local_circuit_cost_deriv_eq O ρ₀ G hG W Uminus' Uplus θ hU]
    have hshift :
        ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OB).trace =
          ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OA).trace := by
      dsimp only [OB, tracelessPart]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul]
      have hconj_tr : ((W : Matrix (A × R) (A × R) ℂ) * Q *
          (W : Matrix (A × R) (A × R) ℂ)ᴴ).trace = 0 := by
        rw [Matrix.trace_mul_cycle]
        have hW : (W : Matrix (A × R) (A × R) ℂ)ᴴ * (W : Matrix (A × R) (A × R) ℂ) = 1 := by
          rw [← Matrix.star_eq_conjTranspose]
          exact Matrix.mem_unitaryGroup_iff'.mp W.property
        rw [hW, Matrix.one_mul, hQ_tr]
      rw [hconj_tr, smul_zero, sub_zero]
    rw [hshift]
    have hconj_herm : ((W : Matrix (A × R) (A × R) ℂ) * Q *
        (W : Matrix (A × R) (A × R) ℂ)ᴴ).IsHermitian := by
      change ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hQ_herm.eq, Matrix.mul_assoc]
    have hstar : star (((W : Matrix (A × R) (A × R) ℂ) * Q *
        (W : Matrix (A × R) (A × R) ℂ)ᴴ * OA).trace) =
        ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OA).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hconj_herm.eq, hOA_herm.eq,
        Matrix.trace_mul_comm]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
    exact hstar.symm
  have hCross := integral_traceless_cross_moment hMoment₂ Q Q OB OB hOB_tr
  have hIntC : Integrable (fun W : Matrix.unitaryGroup (A × R) ℂ =>
      ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OB).trace *
      ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OB).trace) μ := by
    have hTwo (W : Matrix.unitaryGroup (A × R) ℂ) :
        ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OB).trace *
        ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OB).trace =
        ∑ i : (A × R) × (A × R), ∑ j : (A × R) × (A × R),
          ∑ a : (A × R) × (A × R), ∑ b : (A × R) × (A × R),
            ((Q ⊗ₖ Q) a b * (OB ⊗ₖ OB) j i) *
            (((W : Matrix (A × R) (A × R) ℂ) ⊗ₖ (W : Matrix (A × R) (A × R) ℂ)) i a *
            star (((W : Matrix (A × R) (A × R) ℂ) ⊗ₖ (W : Matrix (A × R) (A × R) ℂ)) j b)) := by
      set U : Matrix (A × R) (A × R) ℂ := (W : Matrix (A × R) (A × R) ℂ)
      set W2 : Matrix ((A × R) × (A × R)) ((A × R) × (A × R)) ℂ := U ⊗ₖ U
      set K2 : Matrix ((A × R) × (A × R)) ((A × R) × (A × R)) ℂ := Q ⊗ₖ Q
      set D2 : Matrix ((A × R) × (A × R)) ((A × R) × (A × R)) ℂ := OB ⊗ₖ OB
      have hfact :
          (U * Q * Uᴴ * OB).trace * (U * Q * Uᴴ * OB).trace = (W2 * K2 * W2ᴴ * D2).trace := by
        rw [← Matrix.trace_kronecker]
        congr 1
        dsimp only [W2, K2, D2]
        rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
          Matrix.mul_kronecker_mul]
      rw [hfact]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [hTwo]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun a _ =>
          integrable_finsetSum _ fun b _ => (hMoment₂.2 i j a b).1.const_mul _
  have hFunEq :
      (fun W : Matrix.unitaryGroup (A × R) ℂ =>
        ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OB).trace *
        ((W : Matrix (A × R) (A × R) ℂ) * Q * (W : Matrix (A × R) (A × R) ℂ)ᴴ * OB).trace) =
      fun W => (((deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ) ^ 2 : ℝ) : ℂ) := by
    funext W
    rw [hDeriv W]
    push_cast
    ring
  rw [hFunEq] at hIntC hCross
  have hRe := congrArg Complex.re hCross
  have hLHS :
      (∫ W : Matrix.unitaryGroup (A × R) ℂ,
        (((deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ) ^ 2 : ℝ) : ℂ) ∂μ).re =
      ∫ W : Matrix.unitaryGroup (A × R) ℂ,
        (deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ) ^ 2 ∂μ := by
    change Complex.reCLM (∫ W, (((deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ) ^ 2 : ℝ) : ℂ) ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm hIntC]
    rfl
  rw [hLHS] at hRe
  rw [hRe, hQ_tr, zero_mul, zero_div, sub_zero]
  have hQ2_real : (Q * Q).trace = ((Q * Q).trace.re : ℂ) := by
    have hstar : star (Q * Q).trace = (Q * Q).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hQ_herm.eq]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
    exact hstar.symm
  have hOB2_real : (OB * OB).trace = ((tracelessHSNormSq OA : ℝ) : ℂ) := by
    have hstar : star (OB * OB).trace = (OB * OB).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hOB_herm.eq]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
    have heq : (OB * OB).trace.re = tracelessHSNormSq OA := by
      unfold tracelessHSNormSq hsNormSq
      change (OB * OB).trace.re = (OBᴴ * OB).trace.re
      rw [hOB_herm.eq]
    rw [← heq]
    exact hstar.symm
  rw [hQ2_real, hOB2_real]
  have hDelta : tracelessHSNormSq OA = (Fintype.card R : ℝ) * tracelessHSNormSq O :=
    tracelessHSNormSq_kronecker_one hO
  rw [hDelta]
  have hRHS :
      (((Q * Q).trace.re : ℂ) / ((Fintype.card (A × R) : ℂ) ^ 2 - 1) *
          (((Fintype.card R : ℝ) * tracelessHSNormSq O : ℝ) : ℂ)).re =
        ((Q * Q).trace.re / ((Fintype.card (A × R) : ℝ) ^ 2 - 1)) *
          ((Fintype.card R : ℝ) * tracelessHSNormSq O) := by
    have hcast :
        (((Q * Q).trace.re : ℂ) / ((Fintype.card (A × R) : ℂ) ^ 2 - 1) *
            (((Fintype.card R : ℝ) * tracelessHSNormSq O : ℝ) : ℂ)) =
        ((((Q * Q).trace.re / ((Fintype.card (A × R) : ℝ) ^ 2 - 1)) *
            ((Fintype.card R : ℝ) * tracelessHSNormSq O) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [hRHS]
  unfold circuitVarianceFactor
  rw [Fintype.card_prod]
  push_cast
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  dsimp only [Q]
  field_simp [hA]

/-- Proposition 1 (centered variance): combining zero mean and the exact second moment yields
`Var_W[∂_k C_c] = Δ(O) * F` for any unitary 2-design measure `μ` on `S_O = A × R`. -/
theorem circuit_local_gradient_variance_eq [Nonempty A] [Nonempty R]
    [MeasurableSpace (Matrix.unitaryGroup (A × R) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (A × R) ℂ))
    (hMoment₁ : MatchesFirstMomentMeasure μ) (hMoment₂ : MatchesSecondMomentMeasure μ)
    (O : Matrix A A ℂ) (hO : O.IsHermitian)
    (ρ₀ G : Matrix ((A × R) × E) ((A × R) × E) ℂ)
    (hρ : ρ₀.IsHermitian) (hG : G.IsHermitian)
    (Uminus' : Matrix.unitaryGroup ((A × R) × E) ℂ)
    (Uplus : ℝ → Matrix.unitaryGroup ((A × R) × E) ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix ((A × R) × E) ((A × R) × E) ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix ((A × R) × E) ((A × R) × E) ℂ)) i j) θ) :
    (∫ W, (deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ) ^ 2 ∂μ) -
      (∫ W, deriv (fun t => localCircuitCost O ρ₀ W Uminus' (Uplus t)) θ ∂μ) ^ 2 =
      tracelessHSNormSq O * circuitVarianceFactor ρ₀ G Uminus' (Uplus θ) := by
  rw [circuit_local_gradient_mean_zero μ hMoment₁ O ρ₀ G hG Uminus' Uplus θ hU,
    circuit_local_gradient_second_moment_eq μ hMoment₂ O hO ρ₀ G hρ hG Uminus' Uplus θ hU]
  ring

/-- Theorem 2 + Proposition 1 (no-go barren plateau for learning Haar-random scramblers with
the local linear XEB cost function on `n ≥ 1` qubits): averaging the local-circuit gradient
variance over an independent `n`-qubit Haar random unitary `V` equals
`(2 / (2^n + 1)) * circuitVarianceFactor`. -/
theorem linear_xeb_circuit_barren_plateau (n : ℕ) (hn : 1 ≤ n) [Nonempty R]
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
      ∂normalizedUnitaryHaar) =
      (2 / ((2 : ℝ) ^ n + 1)) * circuitVarianceFactor ρ₀ G Uminus' (Uplus θ) := by
  have hpoint (V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ) :
      ((∫ W, (deriv (fun t => localCircuitCost (linearXEBObservable V ψ₀) ρ₀ W Uminus' (Uplus t)) θ) ^ 2 ∂μ) -
       (∫ W, deriv (fun t => localCircuitCost (linearXEBObservable V ψ₀) ρ₀ W Uminus' (Uplus t)) θ ∂μ) ^ 2) =
        tracelessHSNormSq (linearXEBObservable V ψ₀) *
          circuitVarianceFactor ρ₀ G Uminus' (Uplus θ) :=
    circuit_local_gradient_variance_eq μ hMoment₁ hMoment₂ (linearXEBObservable V ψ₀)
      (linearXEBObservable_isHermitian V ψ₀) ρ₀ G hρ hG Uminus' Uplus θ hU
  simp_rw [hpoint, integral_mul_const,
    haar_avg_tracelessHSNormSq_linearXEB_qubits n hn ψ₀ hψ₀]

/-- Chebyshev gradient concentration (Eq. 2.4) for any probability measure `μ` and real
threshold `δ > 0`: `μ.real {W | δ ≤ |g W|} ≤ (∫ W, (g W)² ∂μ) / δ²`. -/
theorem gradient_chebyshev_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hg : Integrable (fun ω => (g ω) ^ 2) μ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |g ω|} ≤ (∫ ω, (g ω) ^ 2 ∂μ) / δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hsub : {ω | δ ≤ |g ω|} ⊆ {ω | δ ^ 2 ≤ (g ω) ^ 2} := by
    intro ω hω
    change δ ^ 2 ≤ (g ω) ^ 2
    have hsq := (sq_le_sq₀ hδ.le (abs_nonneg (g ω))).mpr hω
    simpa only [sq_abs] using hsq
  have hmono : μ.real {ω | δ ≤ |g ω|} ≤ μ.real {ω | δ ^ 2 ≤ (g ω) ^ 2} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hmarkov : δ ^ 2 * μ.real {ω | δ ^ 2 ≤ (g ω) ^ 2} ≤ ∫ ω, (g ω) ^ 2 ∂μ := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => sq_nonneg (g ω)) hg (δ ^ 2)
    simpa [Measure.real] using h
  have hdiv : μ.real {ω | δ ^ 2 ≤ (g ω) ^ 2} ≤ (∫ ω, (g ω) ^ 2 ∂μ) / δ ^ 2 := by
    rw [le_div_iff₀ hδ2, mul_comm]
    exact hmarkov
  exact hmono.trans hdiv

/-- Exponential decay bound: for any polynomial-or-bounded architecture factor `F(n) ≤ C * (n+1)^k`,
`(2 / (2^n + 1)) * F(n) ≤ 2 * F(n) * 2^(-n)`, giving explicit `O(F(n) * 2^(-n))` scaling. -/
theorem linear_xeb_variance_exp_le (n : ℕ) {F : ℝ} (hF : 0 ≤ F) :
    (2 / ((2 : ℝ) ^ n + 1)) * F ≤ 2 * F / (2 : ℝ) ^ n := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hle : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n + 1 := by linarith
  have hfrac : 2 / ((2 : ℝ) ^ n + 1) ≤ 2 / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_left (by norm_num) hpos hle
  calc
    (2 / ((2 : ℝ) ^ n + 1)) * F ≤ (2 / (2 : ℝ) ^ n) * F :=
      mul_le_mul_of_nonneg_right hfrac hF
    _ = 2 * F / (2 : ℝ) ^ n := by ring

end QatlibQuantumMachineLearning.Papers.LocalScram22
