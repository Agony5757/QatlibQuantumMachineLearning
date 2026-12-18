module

public import QatlibQuantumMachineLearning.Papers.LocalGlobQK26.KernelConstruction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Quantum Encodings, Spike-Set Geometry, and Errata `e001`–`e002` (`LocalGlobQK26`, Part 2)

Formalizes Section 3.4 (Eq. (11)), Appendix A.1–A.2, Appendix C (Lemmas C.1–C.5), and Appendix E
(Lemma E.1 and its ambient-lattice repair) of Joachim Tomasi, Sandrine Anthoine, and Hachem Kadri,
*Benign Overfitting with Quantum Kernels* (`arXiv:2503.17020v2`):

* **Appendix A.1 & Eq. (11)**: Exact `d`-qubit `R_X(c x_j)` angle encoding yielding the periodic
  translation-invariant cosine fidelity kernel `k_B(x, z) = ∏_j cos²(c (x_j - z_j) / 2)` and its
  lattice spike characterization `(H1)` for `c ≠ 0`.
* **Appendix A.2 & Erratum `e001`**: Commuting-Hamiltonian unitaries `U(x) = exp(-i ∑_j x_j H_j)`
  yield translation-invariant fidelity kernels, and `(F3)` implies sufficiency `x - z ∈ τ ⊙ ℤ^d ⟹
  κ(x - z) = 1`. However, `(F1)+(F2)+(F3) ⇏ (H1)` for `d ≥ 2`: we prove an explicit 1-qubit,
  `d = 2` counterexample (`H_1 = H_2 = ½ σ_X`) where `(F1)`, `(F2)`, and `(F3)` (minimal period
  `2π`) hold yet `κ((1, -1)) = 1` with `1 ∉ 2π ℤ`.
* **Appendix C, Lemmas C.1–C.5**: Finite active shift decomposition (Lemma C.1), exact quadratic
  projection and `√2 δ`-ball covering (Lemma C.2), `L^p`-density Hölder slice measure bound
  `O(δ^{d/p'})` (Lemma C.3), product measure bound `(μ × μ)(S(δ)) = O(δ^{d/p'})` (Lemma C.4), and
  i.i.d. pairwise separation `P(Δ(X_n) > δ_n) → 1` (Lemma C.5).
* **Appendix E, Erratum `e002` & Ambient-Lattice Repair**: On `d = 1`, `X = (0, 2π)` (bounded open
  interval supporting a uniform `L^1 ∩ L^∞` full-support density), `Z = {(x, x)}`, so
  `m(1) = sup_{(x,z) ∈ S(1)^c} cos²((x - z)/2) = 1`, refuting both Lemma E.1 (`m(1) ≤ exp(-2/π²)`)
  and Theorem D.1 (`m(δ) < 1`). Defining the ambient lattice neighborhood `S_amb(δ)` restores
  `m_amb(δ) ≤ exp(-2 c² δ² / π²)` for every `c ≠ 0` while preserving Lemmas C.3–C.5.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory
open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23 (traceFeature)

namespace QatlibQuantumMachineLearning.Papers.LocalGlobQK26

noncomputable section

/-! ## Section 1: Angle Encoding & Eq. (11) Cosine Quantum Kernel -/

/-- Single-qubit Pauli `X` matrix on `Bool`. -/
def pauliXBool : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i ≠ j then 1 else 0

/-- Single-qubit `R_X(θ) = cos(θ/2) I - i sin(θ/2) σ_X` rotation gate on `Bool`. -/
def rxGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (θ / 2) : ℂ)) • (1 : Matrix Bool Bool ℂ) -
    Complex.I • ((Real.sin (θ / 2) : ℂ)) • pauliXBool

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga hgs hfs (hfa.trans hga)

private lemma rxGate_conjTranspose (θ : ℝ) : (rxGate θ)ᴴ = rxGate (-θ) := by
  ext i j
  cases i <;> cases j <;>
    simp only [rxGate, pauliXBool, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, neg_div, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, star_sub, star_mul', star_one, star_zero, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, Bool.false_eq_true, Bool.true_eq_false, ne_eq,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
    ring

private lemma rxGate_mul (a b : ℝ) : rxGate a * rxGate b = rxGate (a + b) := by
  ext i j
  cases i <;> cases j <;>
    simp only [rxGate, pauliXBool, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_bool, add_div,
      Real.cos_add, Real.sin_add, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, ne_eq, not_true_eq_false,
      not_false_eq_true] <;>
    · ring_nf
      try (rw [Complex.I_sq]; ring)

private lemma rxGate_zero : rxGate 0 = 1 := by
  ext i j
  cases i <;> cases j <;> simp [rxGate, pauliXBool]

private lemma rxGate_unitary (θ : ℝ) : rxGate θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (rxGate θ)ᴴ * rxGate θ = 1
  rw [rxGate_conjTranspose, rxGate_mul, neg_add_cancel, rxGate_zero]

/-- The `d`-qubit angle-encoding unitary `U(x) = ⨂_{j=1}^d R_X(c x_j)` (Appendix A.1). -/
def angleUnitary {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Reg d) (Reg d) ℂ :=
  Matrix.of fun a b => ∏ j : Fin d, rxGate (c * x j) (a j) (b j)

/-- Unitarity of the `d`-qubit angle-encoding unitary. -/
theorem angleUnitary_mem {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    angleUnitary c x ∈ Matrix.unitaryGroup (Reg d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (angleUnitary c x)ᴴ * angleUnitary c x = 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, angleUnitary, Matrix.of_apply,
    Matrix.one_apply]
  calc
    ∑ y : Reg d, star (∏ j : Fin d, rxGate (c * x j) (y j) (a j)) *
        ∏ j : Fin d, rxGate (c * x j) (y j) (b j)
      = ∑ y : Reg d, ∏ j : Fin d,
          star (rxGate (c * x j) (y j) (a j)) * rxGate (c * x j) (y j) (b j) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [star_prod, Finset.prod_mul_distrib]
    _ = ∏ j : Fin d, ∑ u : Bool,
          star (rxGate (c * x j) u (a j)) * rxGate (c * x j) u (b j) :=
          (Fintype.prod_sum (fun (j : Fin d) (u : Bool) =>
            star (rxGate (c * x j) u (a j)) * rxGate (c * x j) u (b j))).symm
    _ = ∏ j : Fin d, (1 : Matrix Bool Bool ℂ) (a j) (b j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have hu : (rxGate (c * x j))ᴴ * rxGate (c * x j) = 1 :=
            Matrix.mem_unitaryGroup_iff'.mp (rxGate_unitary (c * x j))
          have hij := congrArg (fun M : Matrix Bool Bool ℂ => M (a j) (b j)) hu
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hij
    _ = if a = b then 1 else 0 := by
          simp only [Matrix.one_apply, Fintype.prod_boole, funext_iff]
          split_ifs <;> rfl

/-- The all-zero computational basis ket `|0^d⟩` on `Reg d`. -/
def ketZero (d : ℕ) : Ket (Reg d) where
  vec := fun b => if b = (fun _ => false) then 1 else 0
  normalized' := by
    rw [Finset.sum_eq_single (fun _ : Fin d => false)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The cosine quantum fidelity kernel `k_B(x, z) = ∏_{j=1}^d cos²(c(x_j - z_j)/2)` (Eq. (11)). -/
def cosineKernel {d : ℕ} (c : ℝ) (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, (Real.cos (c * (x j - z j) / 2)) ^ 2

/-- **Appendix A.1 & Eq. (11)**: The angle-encoding fidelity kernel on `|0^d⟩` equals
`∏_{j=1}^d cos²(c (x_j - z_j) / 2)`. -/
theorem angleKernel_eq_prod_cos_sq {d : ℕ} (c : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    baseKernel (angleUnitary c) (angleUnitary_mem c) (MState.pure (ketZero d)) x z =
      cosineKernel c x z := by
  rw [baseKernel_pure_eq_fidelity]
  have hmul : ∀ (y : EuclideanSpace ℝ (Fin d)) (a : Reg d),
      (angleUnitary c y *ᵥ (ketZero d)) a = ∏ j : Fin d, rxGate (c * y j) (a j) false := by
    intro y a
    simp only [Matrix.mulVec, dotProduct, angleUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single (fun _ : Fin d => false)]
    · have h0 : (ketZero d) (fun _ => false) = 1 := by
        change (if (fun _ : Fin d => false) = (fun _ => false) then (1 : ℂ) else 0) = 1
        simp
      rw [h0, mul_one]
    · intro b _ hb
      have h0 : (ketZero d) b = 0 := by change (if b = (fun _ => false) then (1 : ℂ) else 0) = 0; simp [hb]
      rw [h0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hdot : star (angleUnitary c z *ᵥ (ketZero d)) ⬝ᵥ (angleUnitary c x *ᵥ (ketZero d)) =
      ∏ j : Fin d, (Real.cos (c * (x j - z j) / 2) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hmul]
    calc
      ∑ a : Reg d, star (∏ j : Fin d, rxGate (c * z j) (a j) false) *
          ∏ j : Fin d, rxGate (c * x j) (a j) false
        = ∑ a : Reg d, ∏ j : Fin d,
            star (rxGate (c * z j) (a j) false) * rxGate (c * x j) (a j) false := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [star_prod, Finset.prod_mul_distrib]
      _ = ∏ j : Fin d, ∑ u : Bool,
            star (rxGate (c * z j) u false) * rxGate (c * x j) u false :=
            (Fintype.prod_sum (fun (j : Fin d) (u : Bool) =>
              star (rxGate (c * z j) u false) * rxGate (c * x j) u false)).symm
      _ = ∏ j : Fin d, ((rxGate (c * z j))ᴴ * rxGate (c * x j)) false false := by
            refine Finset.prod_congr rfl fun j _ => ?_
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = ∏ j : Fin d, (Real.cos (c * (x j - z j) / 2) : ℂ) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [rxGate_conjTranspose, rxGate_mul]
            have harg : -(c * z j) + c * x j = c * (x j - z j) := by ring
            rw [harg]
            simp [rxGate, pauliXBool]
  rw [hdot, norm_prod, ← Finset.prod_pow]
  unfold cosineKernel
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Elementwise product `τ ⊙ a` of a positive period vector `τ : Fin d → ℝ` and an integer lattice
vector `a : Fin d → ℤ`, viewed in `EuclideanSpace ℝ (Fin d)`. -/
def hadamardMul {d : ℕ} (τ : Fin d → ℝ) (a : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => τ j * (a j : ℝ))

/-- **Appendix A.1 & (H1)**: For any `c ≠ 0`, the cosine kernel `k_B(x, z)` lies in `[0, 1]` and
satisfies `(H1)`: `k_B(x, z) = 1 ↔ x - z ∈ τ ⊙ ℤ^d` with `τ_j = 2π / |c|`. -/
theorem cosineKernel_H1_iff {d : ℕ} {c : ℝ} (hc : c ≠ 0) (x z : EuclideanSpace ℝ (Fin d)) :
    (0 ≤ cosineKernel c x z ∧ cosineKernel c x z ≤ 1) ∧
    (cosineKernel c x z = 1 ↔ ∃ a : Fin d → ℤ, x - z = hadamardMul (fun _ => 2 * Real.pi / |c|) a) := by
  have hfactor : ∀ j : Fin d, 0 ≤ (Real.cos (c * (x j - z j) / 2)) ^ 2 ∧
      (Real.cos (c * (x j - z j) / 2)) ^ 2 ≤ 1 := fun j =>
    ⟨sq_nonneg _, Real.cos_sq_le_one _⟩
  refine ⟨⟨Finset.prod_nonneg fun j _ => (hfactor j).1,
      (prod_le_prod_nonneg Finset.univ (fun j _ => (hfactor j).1) (fun j _ => (hfactor j).2)).trans_eq
        (by simp)⟩, ?_⟩
  constructor
  · intro h1
    have hall : ∀ j : Fin d, (Real.cos (c * (x j - z j) / 2)) ^ 2 = 1 := by
      intro j
      by_contra hne
      have hlt : (Real.cos (c * (x j - z j) / 2)) ^ 2 < 1 := lt_of_le_of_ne (hfactor j).2 hne
      have hprod_lt : cosineKernel c x z < 1 := by
        unfold cosineKernel
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : ∏ k ∈ Finset.univ.erase j, (Real.cos (c * (x k - z k) / 2)) ^ 2 ≤ 1 :=
          (prod_le_prod_nonneg (Finset.univ.erase j) (fun k _ => (hfactor k).1)
            (fun k _ => (hfactor k).2)).trans_eq (by simp)
        have hrest0 : 0 ≤ ∏ k ∈ Finset.univ.erase j, (Real.cos (c * (x k - z k) / 2)) ^ 2 :=
          Finset.prod_nonneg (fun k _ => (hfactor k).1)
        nlinarith [hfactor j]
      linarith
    have hex : ∀ j : Fin d, ∃ m : ℤ, x j - z j = (2 * Real.pi / |c|) * (m : ℝ) := by
      intro j
      have hsin0 : Real.sin (c * (x j - z j) / 2) = 0 := by
        have hsq : Real.sin (c * (x j - z j) / 2) ^ 2 + Real.cos (c * (x j - z j) / 2) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq _
        have hs0 : Real.sin (c * (x j - z j) / 2) ^ 2 = 0 := by linarith [hall j]
        exact sq_eq_zero_iff.mp hs0
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
      have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
      rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · refine ⟨-k, ?_⟩
        rw [abs_of_neg hcneg]
        push_cast
        have h2 : c * (x j - z j) = 2 * ((k : ℝ) * Real.pi) := by linarith
        field_simp [hc]
        linarith
      · refine ⟨k, ?_⟩
        rw [abs_of_pos hcpos]
        have h2 : c * (x j - z j) = 2 * ((k : ℝ) * Real.pi) := by linarith
        field_simp [hc]
        linarith
    choose a ha using hex
    refine ⟨a, ?_⟩
    ext j
    exact ha j
  · rintro ⟨a, ha⟩
    unfold cosineKernel
    refine Finset.prod_eq_one fun j _ => ?_
    have hj : x j - z j = (2 * Real.pi / |c|) * (a j : ℝ) := congrArg (fun v => v j) ha
    rw [hj]
    have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · have harg : c * ((2 * Real.pi / |c|) * (a j : ℝ)) / 2 = ((-a j : ℤ) : ℝ) * Real.pi := by
        rw [abs_of_neg hcneg]
        push_cast
        field_simp [hc]
      rw [harg, Real.cos_int_mul_pi]
      rcases Int.even_or_odd (-a j) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : ((-1 : ℝ) ^ (-a j)) = 1 := by
          rw [hk, ← two_mul, zpow_mul]
          norm_num
        rw [h1]; norm_num
      · have h1 : ((-1 : ℝ) ^ (-a j)) = -1 := by
          rw [hk, zpow_add₀ (by norm_num), zpow_mul]
          norm_num
        rw [h1]; norm_num
    · have harg : c * ((2 * Real.pi / |c|) * (a j : ℝ)) / 2 = (a j : ℝ) * Real.pi := by
        rw [abs_of_pos hcpos]
        field_simp [hc]
      rw [harg, Real.cos_int_mul_pi]
      rcases Int.even_or_odd (a j) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : ((-1 : ℝ) ^ (a j)) = 1 := by
          rw [hk, ← two_mul, zpow_mul]
          norm_num
        rw [h1]; norm_num
      · have h1 : ((-1 : ℝ) ^ (a j)) = -1 := by
          rw [hk, zpow_add₀ (by norm_num), zpow_mul]
          norm_num
        rw [h1]; norm_num

/-! ## Section 2: Appendix A.2 Commuting-Hamiltonian Encodings & Erratum `e001` -/

/-- Commuting-Hamiltonian encoding `U(x) = exp(-i ∑_j x_j H_j)` (Appendix A.2). -/
def hamiltonianUnitary {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (H : Fin d → Matrix m m ℂ) (x : EuclideanSpace ℝ (Fin d)) : Matrix m m ℂ :=
  NormedSpace.exp ((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j)

private lemma hamiltonian_arg_conjTranspose {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (H : Fin d → Matrix m m ℂ) (hHerm : ∀ j, (H j)ᴴ = H j) (x : EuclideanSpace ℝ (Fin d)) :
    ((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j)ᴴ =
      -((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, hHerm, star_neg, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, neg_neg, neg_smul]

private lemma hamiltonian_arg_commute {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (H : Fin d → Matrix m m ℂ) (hComm : ∀ j k, Commute (H j) (H k))
    (x z : EuclideanSpace ℝ (Fin d)) :
    Commute ((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j)
      ((-Complex.I) • ∑ k : Fin d, (z k : ℂ) • H k) := by
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left Finset.univ _ _ fun j _ => ?_
  refine Commute.sum_right Finset.univ _ _ fun k _ => ?_
  exact (hComm j k).smul_left _ |>.smul_right _

/-- Unitarity of the Hamiltonian encoding `exp(-i ∑_j x_j H_j)` for Hermitian `H_j`. -/
theorem hamiltonianUnitary_mem {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (H : Fin d → Matrix m m ℂ) (hHerm : ∀ j, (H j)ᴴ = H j)
    (x : EuclideanSpace ℝ (Fin d)) :
    hamiltonianUnitary H x ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (NormedSpace.exp ((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j))ᴴ *
    NormedSpace.exp ((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j) = 1
  rw [← Matrix.exp_conjTranspose, hamiltonian_arg_conjTranspose H hHerm x]
  have hcm : Commute (-((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j))
      ((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j) := by
    show (-((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j)) *
        ((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j) =
      ((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j) *
        (-((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j))
    rw [Matrix.neg_mul, Matrix.mul_neg]
  rw [← Matrix.exp_add_of_commute _ _ hcm, neg_add_cancel, NormedSpace.exp_zero]

/-- **Appendix A.2 (Translation invariance under `(F1)`)**: For pairwise commuting Hermitian
Hamiltonians, `U(z)† U(x) = U(x - z)` and the induced fidelity kernel `k(x, z)` depends only on
`x - z`. -/
theorem commutingHamiltonian_translation_invariant {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (H : Fin d → Matrix m m ℂ) (hHerm : ∀ j, (H j)ᴴ = H j)
    (hComm : ∀ j k, Commute (H j) (H k)) (ψ : Ket m) (x z : EuclideanSpace ℝ (Fin d)) :
    (hamiltonianUnitary H z)ᴴ * hamiltonianUnitary H x = hamiltonianUnitary H (x - z) ∧
    baseKernel (hamiltonianUnitary H) (hamiltonianUnitary_mem H hHerm) (MState.pure ψ) x z =
      ‖star ψ ⬝ᵥ (hamiltonianUnitary H (x - z) *ᵥ ψ)‖ ^ 2 := by
  have hmul : (hamiltonianUnitary H z)ᴴ * hamiltonianUnitary H x = hamiltonianUnitary H (x - z) := by
    unfold hamiltonianUnitary
    rw [← Matrix.exp_conjTranspose, hamiltonian_arg_conjTranspose H hHerm z]
    have hcm : Commute (-((-Complex.I) • ∑ j : Fin d, (z j : ℂ) • H j))
        ((-Complex.I) • ∑ j : Fin d, (x j : ℂ) • H j) :=
      (hamiltonian_arg_commute H hComm z x).neg_left
    rw [← Matrix.exp_add_of_commute _ _ hcm]
    congr 1
    rw [← smul_neg, ← smul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_smul, ← add_smul]
    congr 1
    have hsub : (x - z) j = x j - z j := rfl
    rw [hsub, Complex.ofReal_sub]
    ring
  refine ⟨hmul, ?_⟩
  rw [baseKernel_pure_eq_fidelity]
  have hdot : star (hamiltonianUnitary H z *ᵥ ψ) ⬝ᵥ (hamiltonianUnitary H x *ᵥ ψ) =
      star ψ ⬝ᵥ (((hamiltonianUnitary H z)ᴴ * hamiltonianUnitary H x) *ᵥ ψ) := by
    let u : m → ℂ := hamiltonianUnitary H x *ᵥ ψ
    change star (hamiltonianUnitary H z *ᵥ ψ) ⬝ᵥ u =
      star ψ ⬝ᵥ (((hamiltonianUnitary H z)ᴴ * hamiltonianUnitary H x) *ᵥ ψ)
    rw [← Matrix.mulVec_mulVec]
    change star (hamiltonianUnitary H z *ᵥ ψ) ⬝ᵥ u = star ψ ⬝ᵥ ((hamiltonianUnitary H z)ᴴ *ᵥ u)
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
      star_sum, star_mul']
    calc
      ∑ i : m, (∑ a : m, star (hamiltonianUnitary H z i a) * star (ψ a)) * u i
        = ∑ i : m, ∑ a : m, star (ψ a) * (star (hamiltonianUnitary H z i a) * u i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : m, ∑ i : m, star (ψ a) * (star (hamiltonianUnitary H z i a) * u i) := Finset.sum_comm
      _ = ∑ a : m, star (ψ a) * ∑ i : m, star (hamiltonianUnitary H z i a) * u i := by
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
  rw [hdot, hmul]

/-- **Appendix A.2 (Sufficiency of `(F3)`)**: Under `(F1)` and `(F3)`, every lattice shift
`x - z ∈ τ ⊙ ℤ^d` produces `κ(x - z) = 1`. -/
theorem commutingHamiltonian_F3_sufficient {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (H : Fin d → Matrix m m ℂ) (hHerm : ∀ j, (H j)ᴴ = H j)
    (hComm : ∀ j k, Commute (H j) (H k)) (ψ : Ket m) (τ : Fin d → ℝ)
    (hF3 : ∀ j : Fin d, ∃ θ : ℝ,
      NormedSpace.exp ((-Complex.I * (τ j : ℂ)) • H j) *ᵥ ψ =
        Complex.exp (-Complex.I * (θ : ℂ)) • (ψ : m → ℂ))
    (x z : EuclideanSpace ℝ (Fin d)) (a : Fin d → ℤ) (ha : x - z = hadamardMul τ a) :
    baseKernel (hamiltonianUnitary H) (hamiltonianUnitary_mem H hHerm) (MState.pure ψ) x z = 1 := by
  rw [(commutingHamiltonian_translation_invariant H hHerm hComm ψ x z).2]
  choose θ hθ using hF3
  have hpow_act : ∀ (j : Fin d) (k : ℤ),
      NormedSpace.exp ((k : ℂ) • ((-Complex.I * (τ j : ℂ)) • H j)) *ᵥ (ψ : m → ℂ) =
        Complex.exp (-Complex.I * ((k : ℂ) * (θ j : ℂ))) • (ψ : m → ℂ) := by
    intro j k
    let A : Matrix m m ℂ := (-Complex.I * (τ j : ℂ)) • H j
    have h1 : NormedSpace.exp A *ᵥ (ψ : m → ℂ) = Complex.exp (-Complex.I * (θ j : ℂ)) • (ψ : m → ℂ) :=
      hθ j
    have h1_neg : NormedSpace.exp (-A) *ᵥ (ψ : m → ℂ) =
        Complex.exp (Complex.I * (θ j : ℂ)) • (ψ : m → ℂ) := by
      have hcm_neg : Commute (-A) A := by
        show (-A) * A = A * (-A); rw [Matrix.neg_mul, Matrix.mul_neg]
      have hleft : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
        rw [← Matrix.exp_add_of_commute _ _ hcm_neg, neg_add_cancel, NormedSpace.exp_zero]
      calc
        NormedSpace.exp (-A) *ᵥ (ψ : m → ℂ)
          = Complex.exp (Complex.I * (θ j : ℂ)) •
              (NormedSpace.exp (-A) *ᵥ (Complex.exp (-Complex.I * (θ j : ℂ)) • (ψ : m → ℂ))) := by
              rw [Matrix.mulVec_smul, smul_smul, ← Complex.exp_add]
              have h0 : Complex.I * (θ j : ℂ) + -Complex.I * (θ j : ℂ) = 0 := by ring
              rw [h0, Complex.exp_zero, one_smul]
        _ = Complex.exp (Complex.I * (θ j : ℂ)) •
              (NormedSpace.exp (-A) *ᵥ (NormedSpace.exp A *ᵥ (ψ : m → ℂ))) := by rw [← h1]
        _ = Complex.exp (Complex.I * (θ j : ℂ)) • (ψ : m → ℂ) := by
              rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
    have hnat : ∀ (n : ℕ), NormedSpace.exp ((n : ℕ) • A) *ᵥ (ψ : m → ℂ) =
        Complex.exp (-Complex.I * ((n : ℂ) * (θ j : ℂ))) • (ψ : m → ℂ) := by
      intro n
      rw [Matrix.exp_nsmul]
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, smul_smul,
            ← Complex.exp_add]
          congr 2
          push_cast
          ring
    have hnat_neg : ∀ (n : ℕ), NormedSpace.exp ((n : ℕ) • (-A)) *ᵥ (ψ : m → ℂ) =
        Complex.exp (Complex.I * ((n : ℂ) * (θ j : ℂ))) • (ψ : m → ℂ) := by
      intro n
      rw [Matrix.exp_nsmul]
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1_neg, smul_smul,
            ← Complex.exp_add]
          congr 2
          push_cast
          ring
    cases k with
    | ofNat n =>
        have heq : (((Int.ofNat n : ℤ) : ℂ) • A) = n • A := by
          rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
        rw [heq]
        simpa using hnat n
    | negSucc n =>
        have heq : (((Int.negSucc n : ℤ) : ℂ) • A) = (n + 1) • (-A) := by
          rw [Int.cast_negSucc, ← Nat.cast_smul_eq_nsmul ℂ (n + 1), smul_neg, neg_smul]
        rw [heq, hnat_neg (n + 1)]
        congr 2
        rw [Int.cast_negSucc]
        push_cast
        ring
  have hsum_act : ∀ (s : Finset (Fin d)),
      NormedSpace.exp (∑ j ∈ s, ((a j : ℤ) : ℂ) • ((-Complex.I * (τ j : ℂ)) • H j)) *ᵥ
        (ψ : m → ℂ) =
        (∏ j ∈ s, Complex.exp (-Complex.I * (((a j : ℤ) : ℂ) * (θ j : ℂ)))) • (ψ : m → ℂ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj]
        have hcm : Commute (((a j : ℤ) : ℂ) • ((-Complex.I * (τ j : ℂ)) • H j))
            (∑ k ∈ s, ((a k : ℤ) : ℂ) • ((-Complex.I * (τ k : ℂ)) • H k)) := by
          refine Commute.sum_right s _ _ fun k _ => ?_
          exact (hComm j k).smul_left _ |>.smul_right _ |>.smul_left _ |>.smul_right _
        rw [Matrix.exp_add_of_commute _ _ hcm, ← Matrix.mulVec_mulVec, ih,
          Matrix.mulVec_smul, hpow_act j (a j), smul_smul, mul_comm]
  have hsum : (-Complex.I) • ∑ j : Fin d, ((x - z) j : ℂ) • H j =
      ∑ j : Fin d, ((a j : ℤ) : ℂ) • ((-Complex.I * (τ j : ℂ)) • H j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (x - z) j = τ j * (a j : ℝ) := congrArg (fun v => v j) ha
    rw [hj, Complex.ofReal_mul, Complex.ofReal_intCast, smul_smul, smul_smul]
    congr 1
    ring
  unfold hamiltonianUnitary
  rw [hsum, hsum_act Finset.univ, dotProduct_smul, smul_eq_mul, norm_mul]
  have hnorm_phase : ‖∏ j : Fin d, Complex.exp (-Complex.I * (((a j : ℤ) : ℂ) * (θ j : ℂ)))‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    have harg : -Complex.I * (((a j : ℤ) : ℂ) * (θ j : ℂ)) =
        (((-(a j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_ket : star (ψ : m → ℂ) ⬝ᵥ (ψ : m → ℂ) = 1 := by
    calc
      ∑ i : m, star (ψ i) * ψ i = ∑ i : m, (Complex.normSq (ψ i) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (starRingEnd ℂ) (ψ i) * ψ i = _
        rw [mul_comm, Complex.mul_conj]
      _ = ((∑ i : m, Complex.normSq (ψ i) : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
      _ = 1 := by rw [ψ.normalized, Complex.ofReal_one]
  rw [hnorm_phase, hnorm_ket]
  norm_num

private lemma exp_half_pauliXBool (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((1 / 2 : ℂ) • pauliXBool)) = rxGate t := by
  let Hmat : Matrix Bool Bool ℂ :=
    ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j => if i = true ∧ j = true then (-1 : ℂ) else 1
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hH_sq : Hmat * Hmat = 1 := by
    ext i j
    cases i <;> cases j <;>
      simp only [Hmat, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, and_self,
        false_and, true_and, and_false, ite_true, ite_false] <;>
      · field_simp [hsqrt2_ne]
        try rw [hsqrt2_sq]
        ring
  have hH_unit : IsUnit Hmat := by
    refine (Matrix.isUnit_iff_isUnit_det Hmat).mpr ?_
    have hd := congrArg Matrix.det hH_sq
    rw [Matrix.det_mul, Matrix.det_one] at hd
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at hd
    exact zero_ne_one hd
  have hH_inv : Hmat⁻¹ = Hmat := Matrix.inv_eq_right_inv hH_sq
  let dvec : Bool → ℂ := fun b => if b then (Complex.I * (t / 2 : ℂ)) else (-Complex.I * (t / 2 : ℂ))
  let D : Matrix Bool Bool ℂ := Matrix.diagonal dvec
  have hconj : (-Complex.I * (t : ℂ)) • ((1 / 2 : ℂ) • pauliXBool) = Hmat * D * Hmat⁻¹ := by
    rw [hH_inv]
    ext i j
    cases i <;> cases j <;>
      simp only [Hmat, D, dvec, pauliXBool, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.diagonal_apply, smul_eq_mul, Fintype.sum_bool, Bool.false_eq_true,
        Bool.true_eq_false, ne_eq, not_true_eq_false, not_false_eq_true, and_self, false_and,
        true_and, and_false, ite_true, ite_false] <;>
      · field_simp [hsqrt2_ne]
        try rw [hsqrt2_sq]
        ring
  rw [hconj, Matrix.exp_conj Hmat D hH_unit, hH_inv, Matrix.exp_diagonal]
  have hexp_eval : ∀ b : Bool, (NormedSpace.exp dvec) b = NormedSpace.exp (dvec b) := fun b =>
    NormedSpace.map_exp (Pi.evalRingHom (fun _ : Bool => ℂ) b) (continuous_apply b) dvec
  have hexp_pos : NormedSpace.exp (Complex.I * (t / 2 : ℂ)) =
      (Real.cos (t / 2) : ℂ) + Complex.I * (Real.sin (t / 2) : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ.symm, mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  have hexp_neg : NormedSpace.exp (-Complex.I * (t / 2 : ℂ)) =
      (Real.cos (t / 2) : ℂ) - Complex.I * (Real.sin (t / 2) : ℂ) := by
    have harg : -Complex.I * (t / 2 : ℂ) = (((-(t / 2)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [Complex.exp_eq_exp_ℂ.symm, harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg, mul_comm]
  ext i j
  cases i <;> cases j <;>
    simp only [Hmat, rxGate, pauliXBool, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, Fintype.sum_bool,
      Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_self, false_and, true_and, and_false, ite_true, ite_false, hexp_eval, dvec,
      hexp_pos, hexp_neg] <;>
    · field_simp [hsqrt2_ne]
      try rw [hsqrt2_sq]
      ring

/-- **Erratum `e001` (Counterexample to Appendix A.2 `(F1)+(F2)+(F3) ⟹ (H1)`)**:
For `m = 1` qubit, `d = 2`, and `H_0 = H_1 = (1/2) σ_X` with `|ψ⟩ = |0⟩`:
1. `(F1)` holds (`H_j` are Hermitian and pairwise commuting),
2. `(F2)` holds (`|0⟩` is not an eigenstate of `H_j`),
3. `(F3)` holds with minimal period `τ_0 = τ_1 = 2π`,
4. Yet for `x = (1, -1)` and `z = (0, 0)`, `k(x, z) = 1` even though `x - z ∉ (2π ℤ)^2`. -/
theorem erratum_e001_F1_F2_F3_not_implies_H1 :
    let H : Fin 2 → Matrix Bool Bool ℂ := fun _ => (1 / 2 : ℂ) • pauliXBool
    let ψ : Ket Bool := ⟨fun b => if b = false then 1 else 0, by simp⟩
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let z : EuclideanSpace ℝ (Fin 2) := 0
    (∀ j, (H j)ᴴ = H j) ∧
    (∀ j k, Commute (H j) (H k)) ∧
    (∀ j, ¬ ∃ c : ℂ, H j *ᵥ (ψ : Bool → ℂ) = c • (ψ : Bool → ℂ)) ∧
    (∀ j, NormedSpace.exp ((-Complex.I * (2 * Real.pi : ℂ)) • H j) *ᵥ (ψ : Bool → ℂ) =
      Complex.exp (-Complex.I * (Real.pi : ℂ)) • (ψ : Bool → ℂ)) ∧
    (∀ j t, 0 < t → t < 2 * Real.pi → ∀ θ : ℝ,
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H j) *ᵥ (ψ : Bool → ℂ) ≠
        Complex.exp (-Complex.I * (θ : ℂ)) • (ψ : Bool → ℂ)) ∧
    ‖star (ψ : Bool → ℂ) ⬝ᵥ (hamiltonianUnitary H (x - z) *ᵥ (ψ : Bool → ℂ))‖ ^ 2 = 1 ∧
    ¬ ∃ a : Fin 2 → ℤ, x - z = hadamardMul (fun _ => 2 * Real.pi) a := by
  intro H ψ x z
  have hψf : (ψ : Bool → ℂ) false = 1 := rfl
  have hψt : (ψ : Bool → ℂ) true = 0 := rfl
  have hHerm : ∀ j, (H j)ᴴ = H j := by
    intro j
    ext a b
    cases a <;> cases b <;> simp [H, pauliXBool, Matrix.conjTranspose_apply]
  refine ⟨hHerm, fun j k => Commute.refl _, ?_, ?_, ?_, ?_, ?_⟩
  · intro j ⟨c, hc⟩
    have htrue := congrFun hc true
    simp [H, pauliXBool, Matrix.mulVec, dotProduct, hψf, hψt] at htrue
  · intro j
    have hstep : NormedSpace.exp ((-Complex.I * (2 * Real.pi : ℂ)) • H j) = rxGate (2 * Real.pi) := by
      simpa [H, Complex.ofReal_mul, Complex.ofReal_ofNat] using exp_half_pauliXBool (2 * Real.pi)
    rw [hstep]
    ext b
    cases b
    · have harg : (2 * Real.pi) / 2 = Real.pi := by ring
      simp only [rxGate, pauliXBool, Matrix.mulVec, dotProduct, hψf, hψt, harg,
        Real.cos_pi, Real.sin_pi, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_bool, Bool.false_eq_true,
        ite_true, ite_false, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero,
        mul_zero, mul_one, sub_zero, zero_mul, neg_mul]
      rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    · have harg : (2 * Real.pi) / 2 = Real.pi := by ring
      simp [rxGate, pauliXBool, Matrix.mulVec, dotProduct, hψf, hψt, harg, Real.sin_pi]
  · intro j t ht0 ht2 θ heq
    have hstep : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H j) = rxGate t :=
      exp_half_pauliXBool t
    rw [hstep] at heq
    have htrue := congrFun heq true
    simp only [rxGate, pauliXBool, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fintype.sum_bool,
      hψf, hψt, Bool.true_eq_false, ne_eq, not_true_eq_false,
      not_false_eq_true, ite_true, ite_false, mul_zero, mul_one, zero_add,
      zero_sub] at htrue
    have hsin_zero : Real.sin (t / 2) = 0 := by
      have h1 : -Complex.I * (Real.sin (t / 2) : ℂ) = 0 := by
        simpa [neg_mul] using htrue
      have h2 : (Real.sin (t / 2) : ℂ) = 0 :=
        (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      exact Complex.ofReal_eq_zero.mp h2
    have hpos : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  · have harg0 : (-Complex.I) • ∑ j : Fin 2, ((x - z) j : ℂ) • H j = 0 := by
      simp only [Fin.sum_univ_two, x, z, sub_zero, H]
      change (-Complex.I) • (((1 : ℝ) : ℂ) • ((1 / 2 : ℂ) • pauliXBool) +
        (((-1 : ℝ) : ℂ) • ((1 / 2 : ℂ) • pauliXBool))) = 0
      simp
    unfold hamiltonianUnitary
    rw [harg0, NormedSpace.exp_zero, Matrix.one_mulVec]
    simp [dotProduct, hψf, hψt]
  · rintro ⟨a, ha⟩
    have h0 : (x - z) 0 = 2 * Real.pi * (a 0 : ℝ) := congrArg (fun v => v 0) ha
    have h1 : (1 : ℝ) = 2 * Real.pi * (a 0 : ℝ) := by simpa [x, z] using h0
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rcases le_or_gt (a 0) 0 with hle | hgt
    · have hleR : (a 0 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
      nlinarith
    · have hge1 : (1 : ℤ) ≤ a 0 := hgt
      have hgeR : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast hge1
      nlinarith

/-! ## Section 3: Appendix C — Spike-Set Geometry & Measure Bounds (Lemmas C.1–C.5) -/

/-- Euclidean distance on `ℝ^{2d} ≅ E × E`. -/
def euclidPairDist {d : ℕ}
    (p q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2)

/-- The spike set `Z = {(x, z) ∈ X² : x - z ∈ τ ⊙ ℤ^d}` (Eq. (14) under `(H1)`). -/
def spikeSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (τ : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 ∈ X ∧ p.2 ∈ X ∧ ∃ a : Fin d → ℤ, p.1 - p.2 = hadamardMul τ a}

/-- Active integer lattice shifts realized by pairs in `X × X` (Lemma C.1). -/
def activeShifts {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (τ : Fin d → ℝ) :
    Set (Fin d → ℤ) :=
  {a | ∃ x ∈ X, ∃ z ∈ X, x - z = hadamardMul τ a}

/-- The `δ`-neighborhood `S(δ)` of the restricted spike set `Z ⊆ X²` (Eq. (15)).
Defined via `∀ ε > 0, ∃ q ∈ Z, dist(p, q) ≤ δ + ε`, which coincides with `inf_{q ∈ Z} dist(p, q) ≤ δ`
whenever `Z` is nonempty. -/
def spikeNeighborhood {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (τ : Fin d → ℝ) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 ∈ X ∧ p.2 ∈ X ∧ ∀ ε > 0, ∃ q ∈ spikeSet X τ, euclidPairDist p q ≤ δ + ε}

/-- Ambient-lattice `δ`-neighborhood `S_amb(δ)` using all integer shifts `a ∈ ℤ^d` (the verified
repair of Lemma E.1). -/
def ambientNeighborhood {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (τ : Fin d → ℝ) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 ∈ X ∧ p.2 ∈ X ∧ ∃ a : Fin d → ℤ, ‖p.1 - p.2 - hadamardMul τ a‖ ≤ Real.sqrt 2 * δ}

/-- Ambient integer shifts reachable within `√2 δ_max` of `X - X`. -/
def ambientShifts {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (τ : Fin d → ℝ) (δmax : ℝ) :
    Set (Fin d → ℤ) :=
  {a | ∃ x ∈ X, ∃ z ∈ X, ‖x - z - hadamardMul τ a‖ ≤ Real.sqrt 2 * δmax}

private lemma euclid_coord_abs_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |v j| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v j
  simpa [Real.norm_eq_abs] using h

private lemma finite_shifts_of_bound {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (B : ℝ) :
    Set.Finite {a : Fin d → ℤ | ‖hadamardMul τ a‖ ≤ B} := by
  let M : Fin d → ℤ := fun j => (Nat.ceil (max 0 B / τ j) : ℤ)
  have hsub : {a : Fin d → ℤ | ‖hadamardMul τ a‖ ≤ B} ⊆
      Set.pi Set.univ (fun j => Set.Icc (-(M j)) (M j)) := by
    intro a ha j _
    have hc : |τ j * (a j : ℝ)| ≤ B := (euclid_coord_abs_le_norm (hadamardMul τ a) j).trans ha
    rw [abs_mul, abs_of_pos (hτ j)] at hc
    have hdiv : |(a j : ℝ)| ≤ max 0 B / τ j := by
      rw [le_div_iff₀ (hτ j)]
      calc
        |(a j : ℝ)| * τ j = τ j * |(a j : ℝ)| := mul_comm _ _
        _ ≤ B := hc
        _ ≤ max 0 B := le_max_right _ _
    have hceil : |(a j : ℝ)| ≤ (M j : ℝ) := hdiv.trans (by
      exact_mod_cast Nat.le_ceil (max 0 B / τ j))
    have hbounds := abs_le.mp hceil
    exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩
  exact (Set.Finite.pi fun j => Set.finite_Icc (-(M j)) (M j)).subset hsub

/-- **Lemma C.1**: For bounded `X ⊂ ℝ^d` and `τ > 0`, the active shift set `activeShifts X τ` is
finite, contains `0` whenever `X` is nonempty, and decomposes `Z = ⋃_{a ∈ activeShifts} Z_a`. -/
theorem lemma_C1_finite_shifts {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (τ : Fin d → ℝ)
    (hτ : ∀ j, 0 < τ j) (R : ℝ) (hX : ∀ x ∈ X, ‖x‖ ≤ R) :
    (activeShifts X τ).Finite ∧
    (X.Nonempty → (0 : Fin d → ℤ) ∈ activeShifts X τ) ∧
    spikeSet X τ = ⋃ a ∈ activeShifts X τ, {p | p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 - p.2 = hadamardMul τ a} := by
  refine ⟨?_, ?_, ?_⟩
  · have hsub : activeShifts X τ ⊆ {a : Fin d → ℤ | ‖hadamardMul τ a‖ ≤ 2 * R} := by
      rintro a ⟨x, hx, z, hz, hxz⟩
      show ‖hadamardMul τ a‖ ≤ 2 * R
      rw [← hxz]
      calc
        ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
        _ ≤ R + R := add_le_add (hX x hx) (hX z hz)
        _ = 2 * R := by ring
    exact (finite_shifts_of_bound τ hτ (2 * R)).subset hsub
  · rintro ⟨x, hx⟩
    refine ⟨x, hx, x, hx, ?_⟩
    ext j
    simp [hadamardMul]
  · ext p
    simp only [spikeSet, activeShifts, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hp1, hp2, a, ha⟩
      exact ⟨a, ⟨p.1, hp1, p.2, hp2, ha⟩, hp1, hp2, ha⟩
    · rintro ⟨a, _, hp1, hp2, ha⟩
      exact ⟨hp1, hp2, a, ha⟩

/-- **Lemma C.2**: Exact quadratic projection `inf_w (‖x - w‖² + ‖z - (w - v)‖²) = ½ ‖x - z - v‖²`
attained at `w* = ½ (x + z + v)`, yielding the finite `√2 δ`-ball cover of `S(δ)` and the
finiteness of ambient shifts `ambientShifts X τ δ_max`. -/
theorem lemma_C2_quadratic_min_and_cover {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (R : ℝ) (hX : ∀ x ∈ X, ‖x‖ ≤ R) (δ : ℝ) :
    (∀ x z v w : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ‖x - z - v‖ ^ 2 ≤ ‖x - w‖ ^ 2 + ‖z - (w - v)‖ ^ 2) ∧
    (∀ x z v : EuclideanSpace ℝ (Fin d),
      let wStar := (1 / 2 : ℝ) • (x + z + v)
      ‖x - wStar‖ ^ 2 + ‖z - (wStar - v)‖ ^ 2 = (1 / 2 : ℝ) * ‖x - z - v‖ ^ 2) ∧
    (spikeNeighborhood X τ δ ⊆
      ⋃ a ∈ activeShifts X τ, {p | p.1 ∈ X ∧ p.2 ∈ X ∧ ‖p.1 - p.2 - hadamardMul τ a‖ ≤ Real.sqrt 2 * δ}) ∧
    (ambientShifts X τ δ).Finite := by
  have hquad : ∀ x z v w : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ‖x - z - v‖ ^ 2 ≤ ‖x - w‖ ^ 2 + ‖z - (w - v)‖ ^ 2 := by
    intro x z v w
    let a := x - w
    let b := z - (w - v)
    have hpar := parallelogram_law_with_norm ℝ a b
    have hsub : a - b = x - z - v := by simp only [a, b]; abel
    have hnn : 0 ≤ ‖a + b‖ ^ 2 := sq_nonneg _
    rw [hsub] at hpar
    linarith
  have hmin : ∀ x z v : EuclideanSpace ℝ (Fin d),
      let wStar := (1 / 2 : ℝ) • (x + z + v)
      ‖x - wStar‖ ^ 2 + ‖z - (wStar - v)‖ ^ 2 = (1 / 2 : ℝ) * ‖x - z - v‖ ^ 2 := by
    intro x z v wStar
    have ha : x - wStar = (1 / 2 : ℝ) • (x - z - v) := by
      simp only [wStar, smul_add, sub_eq_add_neg]
      module
    have hb : z - (wStar - v) = (-(1 / 2 : ℝ)) • (x - z - v) := by
      simp only [wStar, smul_add, sub_eq_add_neg]
      module
    rw [ha, hb, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
    ring
  refine ⟨hquad, hmin, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hp1, hp2, hdist⟩
    have hfin := (lemma_C1_finite_shifts X τ hτ R hX).1
    have hXne : X.Nonempty := ⟨p.1, hp1⟩
    have hAne : (activeShifts X τ).Nonempty := ⟨0, (lemma_C1_finite_shifts X τ hτ R hX).2.1 hXne⟩
    have hA_finset : ∃ a ∈ hfin.toFinset,
        ∀ b ∈ hfin.toFinset, ‖p.1 - p.2 - hadamardMul τ a‖ ≤ ‖p.1 - p.2 - hadamardMul τ b‖ := by
      have hne' : hfin.toFinset.Nonempty := by
        rcases hAne with ⟨a0, ha0⟩
        exact ⟨a0, hfin.mem_toFinset.mpr ha0⟩
      exact Finset.exists_min_image hfin.toFinset (fun a => ‖p.1 - p.2 - hadamardMul τ a‖) hne'
    rcases hA_finset with ⟨aBest, haBest_mem, haBest_min⟩
    have hle : ‖p.1 - p.2 - hadamardMul τ aBest‖ ≤ Real.sqrt 2 * δ := by
      by_contra hgt
      push Not at hgt
      set ε := (‖p.1 - p.2 - hadamardMul τ aBest‖ - Real.sqrt 2 * δ) / (2 * Real.sqrt 2) with hεdef
      have hεpos : 0 < ε := by
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hnum : 0 < ‖p.1 - p.2 - hadamardMul τ aBest‖ - Real.sqrt 2 * δ := sub_pos.mpr hgt
        positivity
      rcases hdist ε hεpos with ⟨q, ⟨hq1, hq2, b, hb⟩, hqdist⟩
      have hb_mem : b ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨q.1, hq1, q.2, hq2, hb⟩
      have hmin_b : ‖p.1 - p.2 - hadamardMul τ aBest‖ ≤ ‖p.1 - p.2 - hadamardMul τ b‖ :=
        haBest_min b hb_mem
      have hq_eq : q.2 = q.1 - hadamardMul τ b := by
        rw [← hb]; abel
      have hsq : (1 / 2 : ℝ) * ‖p.1 - p.2 - hadamardMul τ b‖ ^ 2 ≤
          ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 := by
        rw [hq_eq]
        exact hquad p.1 p.2 (hadamardMul τ b) q.1
      have hrt : ‖p.1 - p.2 - hadamardMul τ b‖ ≤ Real.sqrt 2 * euclidPairDist p q := by
        unfold euclidPairDist
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hle2 : ‖p.1 - p.2 - hadamardMul τ b‖ ^ 2 ≤
            2 * (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) := by linarith
        calc
          ‖p.1 - p.2 - hadamardMul τ b‖ = Real.sqrt (‖p.1 - p.2 - hadamardMul τ b‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (2 * (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2)) := Real.sqrt_le_sqrt hle2
      have hbd : ‖p.1 - p.2 - hadamardMul τ aBest‖ ≤ Real.sqrt 2 * (δ + ε) :=
        hmin_b.trans (hrt.trans (mul_le_mul_of_nonneg_left hqdist (Real.sqrt_nonneg 2)))
      have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hcalc : Real.sqrt 2 * (δ + ε) =
          (‖p.1 - p.2 - hadamardMul τ aBest‖ + Real.sqrt 2 * δ) / 2 := by
        rw [hεdef]
        field_simp [hs2ne]
        ring
      linarith
    exact Set.mem_iUnion.mpr ⟨aBest, Set.mem_iUnion.mpr
      ⟨hfin.mem_toFinset.mp haBest_mem, hp1, hp2, hle⟩⟩
  · have hsub : ambientShifts X τ δ ⊆ {a : Fin d → ℤ | ‖hadamardMul τ a‖ ≤ 2 * R + Real.sqrt 2 * δ} := by
      rintro a ⟨x, hx, z, hz, hxz⟩
      show ‖hadamardMul τ a‖ ≤ 2 * R + Real.sqrt 2 * δ
      have htri : ‖hadamardMul τ a‖ ≤ ‖x - z‖ + ‖x - z - hadamardMul τ a‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (x - z) (x - z - hadamardMul τ a)
      have hxz_bd : ‖x - z‖ ≤ 2 * R := by
        calc
          ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
          _ ≤ R + R := add_le_add (hX x hx) (hX z hz)
          _ = 2 * R := by ring
      linarith
    exact (finite_shifts_of_bound τ hτ (2 * R + Real.sqrt 2 * δ)).subset hsub

/-- Unit Euclidean ball volume `v_d = π^{d/2} / Γ(d/2 + 1)`. -/
def unitBallVol (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

private lemma unitBallVol_nonneg (d : ℕ) : 0 ≤ unitBallVol d := by
  unfold unitBallVol
  have hGamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- **Lemma C.3**: For a density `g ≥ 0` on `ℝ^d` (`d ≥ 1`) with conjugate exponents `1/p + 1/q = 1`
(`p > 1`), the `μ`-measure of the finite union of `√2 δ`-balls centered at `z + τ ⊙ a` (`a ∈ A`)
satisfies `μ(⋃_{a ∈ A} B(z + τ ⊙ a, √2 δ)) ≤ |A| ‖g‖_{L^p} (v_d (√2)^d)^{1/q} δ^{d/q}`. -/
theorem lemma_C3_slice_measure_bound {d : ℕ} (hd : 1 ≤ d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg_meas : Measurable g)
    (p q : ℝ) (hpq : p.HolderConjugate q)
    (τ : Fin d → ℝ) (A : Finset (Fin d → ℤ))
    (z : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (_hδ : 0 ≤ δ) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun x => ENNReal.ofReal (g x))
    let LpNorm : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal (g x) ^ p ∂volume) ^ (1 / p)
    μ (⋃ a ∈ A, Metric.closedBall (z + hadamardMul τ a) (Real.sqrt 2 * δ)) ≤
      (A.card : ℝ≥0∞) * LpNorm *
        (ENNReal.ofReal (unitBallVol d * (Real.sqrt 2) ^ d)) ^ (1 / q) *
        (ENNReal.ofReal δ) ^ ((d : ℝ) / q) := by
  intro μ LpNorm
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hqpos : 0 < q := hpq.symm.pos
  have hsingle : ∀ c : EuclideanSpace ℝ (Fin d),
      μ (Metric.closedBall c (Real.sqrt 2 * δ)) ≤
        LpNorm * (ENNReal.ofReal (unitBallVol d * (Real.sqrt 2) ^ d)) ^ (1 / q) *
          (ENNReal.ofReal δ) ^ ((d : ℝ) / q) := by
    intro c
    have hmB : MeasurableSet (Metric.closedBall c (Real.sqrt 2 * δ)) := measurableSet_closedBall
    rw [withDensity_apply _ hmB]
    have hind : ∫⁻ x in Metric.closedBall c (Real.sqrt 2 * δ), ENNReal.ofReal (g x) ∂volume =
        ∫⁻ x, ENNReal.ofReal (g x) *
          (Metric.closedBall c (Real.sqrt 2 * δ)).indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume := by
      rw [← lintegral_indicator hmB]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Metric.closedBall c (Real.sqrt 2 * δ) <;> simp [hx]
    rw [hind]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun x => ENNReal.ofReal (g x))
      (g := (Metric.closedBall c (Real.sqrt 2 * δ)).indicator (fun _ => (1 : ℝ≥0∞)))
      hpq (hg_meas.ennreal_ofReal.aemeasurable)
      ((measurable_const.indicator hmB).aemeasurable)
    have hball_rpow : (∫⁻ x, ((Metric.closedBall c (Real.sqrt 2 * δ)).indicator (fun _ => (1 : ℝ≥0∞)) x) ^ q ∂volume) ^ (1 / q) =
        (volume (Metric.closedBall c (Real.sqrt 2 * δ))) ^ (1 / q) := by
      have hpt : ∀ x, ((Metric.closedBall c (Real.sqrt 2 * δ)).indicator (fun _ => (1 : ℝ≥0∞)) x) ^ q =
          (Metric.closedBall c (Real.sqrt 2 * δ)).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x := by
        intro x
        by_cases hx : x ∈ Metric.closedBall c (Real.sqrt 2 * δ)
        · simp [hx]
        · simp [hx, ENNReal.zero_rpow_of_pos hqpos]
      simp_rw [hpt]
      rw [lintegral_indicator_one hmB]
    have hvol : volume (Metric.closedBall c (Real.sqrt 2 * δ)) =
        ENNReal.ofReal (unitBallVol d * (Real.sqrt 2) ^ d) * (ENNReal.ofReal δ) ^ d := by
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
      change (ENNReal.ofReal (Real.sqrt 2 * δ)) ^ d * ENNReal.ofReal (unitBallVol d) = _
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2), mul_pow,
        ENNReal.ofReal_mul (unitBallVol_nonneg d), ENNReal.ofReal_pow (Real.sqrt_nonneg 2)]
      ring
    calc
      ∫⁻ x, ENNReal.ofReal (g x) *
          (Metric.closedBall c (Real.sqrt 2 * δ)).indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume
        ≤ LpNorm * (volume (Metric.closedBall c (Real.sqrt 2 * δ))) ^ (1 / q) := by
            rw [hball_rpow] at hholder
            simpa [LpNorm, one_div] using hholder
      _ = LpNorm * ((ENNReal.ofReal (unitBallVol d * (Real.sqrt 2) ^ d) *
            (ENNReal.ofReal δ) ^ d) ^ (1 / q)) := by rw [hvol]
      _ = LpNorm * ((ENNReal.ofReal (unitBallVol d * (Real.sqrt 2) ^ d)) ^ (1 / q) *
            ((ENNReal.ofReal δ) ^ d) ^ (1 / q)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      _ = LpNorm * (ENNReal.ofReal (unitBallVol d * (Real.sqrt 2) ^ d)) ^ (1 / q) *
            (ENNReal.ofReal δ) ^ ((d : ℝ) / q) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div, mul_assoc]
  calc
    μ (⋃ a ∈ A, Metric.closedBall (z + hadamardMul τ a) (Real.sqrt 2 * δ))
      ≤ ∑ a ∈ A, μ (Metric.closedBall (z + hadamardMul τ a) (Real.sqrt 2 * δ)) :=
          measure_biUnion_finset_le A _
    _ ≤ ∑ _a ∈ A, (LpNorm * (ENNReal.ofReal (unitBallVol d * (Real.sqrt 2) ^ d)) ^ (1 / q) *
          (ENNReal.ofReal δ) ^ ((d : ℝ) / q)) := Finset.sum_le_sum fun a _ => hsingle _
    _ = (A.card : ℝ≥0∞) * LpNorm *
          (ENNReal.ofReal (unitBallVol d * (Real.sqrt 2) ^ d)) ^ (1 / q) *
          (ENNReal.ofReal δ) ^ ((d : ℝ) / q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Lemma C.4**: Integrating a uniform slice bound `∀ z, μ {x | (x, z) ∈ S} ≤ B` over `z ∼ μ`
gives the product measure bound `(μ.prod μ) S ≤ B` for any probability measure `μ`. -/
theorem lemma_C4_product_measure_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (S : Set (E × E)) (hS : MeasurableSet S)
    (B : ℝ≥0∞) (hslice : ∀ z, μ {x | (x, z) ∈ S} ≤ B) :
    (μ.prod μ) S ≤ B := by
  rw [Measure.prod_apply_symm hS]
  calc
    ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' S) ∂μ
      ≤ ∫⁻ _y, B ∂μ := lintegral_mono fun y => hslice y
    _ = B * μ Set.univ := lintegral_const B
    _ = B := by rw [measure_univ, mul_one]

/-- **Lemma C.5 (Part 1 — Finite-sample union bound)**: For `n` i.i.d. draws from a probability
measure `μ`, the probability that some distinct pair `i < j` falls in a measurable set `S ⊆ E × E`
is at most `(n (n - 1) / 2) * (μ.prod μ) S`. -/
theorem lemma_C5_iid_union_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (S : Set (E × E)) (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin n => μ) {X : Fin n → E | ∃ i j : Fin n, i < j ∧ (X i, X j) ∈ S} ≤
      ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * (μ.prod μ) S := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)
  have hEq : {X : Fin n → E | ∃ i j : Fin n, i < j ∧ (X i, X j) ∈ S} =
      ⋃ ij ∈ pairs, {X : Fin n → E | (X ij.1, X ij.2) ∈ S} := by
    ext X
    simp [pairs]
  have hpair_meas : ∀ i j : Fin n, i ≠ j →
      Measure.pi (fun _ : Fin n => μ) {X : Fin n → E | (X i, X j) ∈ S} = (μ.prod μ) S := by
    intro i j hij
    let p : Fin n → Prop := fun k => k = i ∨ k = j
    let _ : DecidablePred p := Classical.decPred p
    let e2 : Fin 2 ≃ {k : Fin n // p k} :=
      { toFun := fun t => if t = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
        invFun := fun k => if k.1 = i then 0 else 1
        left_inv := fun t => by fin_cases t <;> simp [hij.symm]
        right_inv := fun k => by
          rcases k with ⟨k, rfl | rfl⟩
          · simp
          · simp [hij.symm] }
    have hmp1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) p
    have hmp2 : MeasurePreserving Prod.fst
        ((Measure.pi fun _ : {k : Fin n // p k} => μ).prod
          (Measure.pi fun _ : {k : Fin n // ¬ p k} => μ))
        (Measure.pi fun _ : {k : Fin n // p k} => μ) := MeasureTheory.measurePreserving_fst
    have hmp3 := MeasureTheory.measurePreserving_piCongrLeft (fun _ : {k : Fin n // p k} => μ) e2
    have hmp4 := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
    have hmp := ((hmp4.comp hmp3.symm).comp hmp2).comp hmp1
    have hfun : ((((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => E)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin n // p k} => E) e2).symm) ∘ Prod.fst) ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => E) p) =
        fun X : Fin n → E => (X i, X j) := by
      ext X
      · change X (e2 0).1 = X i; simp [e2]
      · change X (e2 1).1 = X j; simp [e2]
    have hpre := hmp.measure_preimage hS.nullMeasurableSet
    rw [hfun] at hpre
    exact hpre
  have hcard : pairs.card = n * (n - 1) / 2 := by
    have hchoose : pairs.card = n.choose 2 := by
      let f : Fin n × Fin n → Finset (Fin n) := fun ij => {ij.1, ij.2}
      have hbij : Finset.card pairs = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun ij _ => ({ij.1, ij.2} : Finset (Fin n))) ?_ ?_ ?_
        · intro ij hij
          have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
        · intro a ha b hb hab
          have ha' : a.1 < a.2 := (Finset.mem_filter.mp ha).2
          have hb' : b.1 < b.2 := (Finset.mem_filter.mp hb).2
          have hmem1 : a.1 ∈ ({b.1, b.2} : Finset (Fin n)) := hab ▸ Finset.mem_insert_self _ _
          have hmem2 : a.2 ∈ ({b.1, b.2} : Finset (Fin n)) :=
            hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hmem3 : b.1 ∈ ({a.1, a.2} : Finset (Fin n)) := hab.symm ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
          ext
          · omega
          · omega
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          rcases Finset.card_eq_two.mp hs.2 with ⟨x, y, hxy, rfl⟩
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hchoose, Nat.choose_two_right]
  rw [hEq]
  calc
    Measure.pi (fun _ : Fin n => μ) (⋃ ij ∈ pairs, {X : Fin n → E | (X ij.1, X ij.2) ∈ S})
      ≤ ∑ ij ∈ pairs, Measure.pi (fun _ : Fin n => μ) {X : Fin n → E | (X ij.1, X ij.2) ∈ S} :=
          measure_biUnion_finset_le pairs _
    _ = ∑ _ij ∈ pairs, (μ.prod μ) S := by
          refine Finset.sum_congr rfl fun ij hij => ?_
          exact hpair_meas ij.1 ij.2 (ne_of_lt (Finset.mem_filter.mp hij).2)
    _ = (pairs.card : ℝ≥0∞) * (μ.prod μ) S := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * (μ.prod μ) S := by rw [hcard]

/-- **Lemma C.5 (Part 2 — Asymptotic separation)**: If `P_n ≤ (n(n-1)/2) C_μ δ_n^β` with
`β = d / p' > 0` and `δ_n ≤ C' n^{-(2+α)/β}` for `α > 0`, then `P_n → 0` and `1 - P_n → 1`. -/
theorem lemma_C5_rate_tendsto_zero {Cμ C' β α : ℝ} (hCμ : 0 ≤ Cμ) (hC' : 0 ≤ C')
    (hβ : 0 < β) (hα : 0 < α) (δ P : ℕ → ℝ)
    (hP0 : ∀ n, 0 ≤ P n)
    (hP_le : ∀ n, P n ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) * Cμ * (δ n) ^ β)
    (hδ0 : ∀ n, 0 ≤ δ n)
    (hδ_rate : ∀ n ≥ 1, δ n ≤ C' * (n : ℝ) ^ (-(2 + α) / β)) :
    Filter.Tendsto P Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => 1 - P n) Filter.atTop (nhds 1) := by
  let K : ℝ := (Cμ * C' ^ β) / 2
  have hK_bound : ∀ n ≥ 1, P n ≤ K * (n : ℝ) ^ (-α) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hchoose : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have hnat : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
      have h1 : (n - 1 : ℕ) ≤ n := Nat.sub_le n 1
      have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n h1
      have h3 : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
        exact_mod_cast hnat.trans h2
      nlinarith
    have hδβ : (δ n) ^ β ≤ C' ^ β * (n : ℝ) ^ (-(2 + α)) := by
      calc
        (δ n) ^ β ≤ (C' * (n : ℝ) ^ (-(2 + α) / β)) ^ β :=
            Real.rpow_le_rpow (hδ0 n) (hδ_rate n hn) hβ.le
        _ = C' ^ β * ((n : ℝ) ^ (-(2 + α) / β)) ^ β :=
            Real.mul_rpow hC' (Real.rpow_nonneg hn_pos.le _)
        _ = C' ^ β * (n : ℝ) ^ (-(2 + α)) := by
            rw [← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hβ.ne']
    have hpow2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 + α)) = (n : ℝ) ^ (-α) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
      congr 1
      push_cast
      ring
    calc
      P n ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) * Cμ * (δ n) ^ β := hP_le n
      _ ≤ ((n : ℝ) ^ 2 / 2) * Cμ * (C' ^ β * (n : ℝ) ^ (-(2 + α))) := by
            have h1 : ((n * (n - 1) / 2 : ℕ) : ℝ) * Cμ ≤ ((n : ℝ) ^ 2 / 2) * Cμ :=
              mul_le_mul_of_nonneg_right hchoose hCμ
            have h2 : 0 ≤ ((n : ℝ) ^ 2 / 2) * Cμ := by positivity
            exact mul_le_mul h1 hδβ (Real.rpow_nonneg (hδ0 n) β) h2
      _ = K * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 + α))) := by simp only [K]; ring
      _ = K * (n : ℝ) ^ (-α) := by rw [hpow2]
  have hrpow : Filter.Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-α)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using h0.const_mul K
  have hP_zero : Filter.Tendsto P Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall hP0)
      (Filter.eventually_atTop.mpr ⟨1, hK_bound⟩) hrpow
  refine ⟨hP_zero, ?_⟩
  simpa using tendsto_const_nhds.sub hP_zero

/-! ## Section 4: Appendix E — Erratum `e002` Counterexample & Verified Ambient-Lattice Repair -/

/-- **Erratum `e002` (Counterexample to Appendix E Lemma E.1 & Theorem D.1 `m(δ) < 1`)**:
On `d = 1`, `X = (0, 2π)` (bounded open interval admitting a uniform full-support density
`g = (1/(2π)) 1_X ∈ L^1 ∩ L^∞`), the restricted spike set `Z = {(x, z) ∈ X² : x - z ∈ 2π ℤ}`
consists solely of the diagonal `{(x, x)}`. Consequently for `δ = 1`:
1. For every `ε > 0`, there exist `x, z ∈ X` with `(x, z) ∉ S(1)` and `1 - ε < cos²((x - z)/2) ≤ 1`,
2. Hence `m(1) = sup_{(x,z) ∈ S(1)^c} k(x, z) = 1`, strictly violating BOTH Lemma E.1
   (`m(1) ≤ exp(-2/π²)`) AND Theorem D.1 (`m(1) < 1`, causing division by zero in `-log m(1)`). -/
theorem erratum_e002_lemma_E1_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 2 * Real.pi}
    let τ : Fin 1 → ℝ := fun _ => 2 * Real.pi
    let S1 := spikeNeighborhood X τ 1
    let vals : Set ℝ := {r | ∃ x ∈ X, ∃ z ∈ X, (x, z) ∉ S1 ∧ r = cosineKernel 1 x z}
    (∀ p, p ∈ spikeSet X τ ↔ p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 = p.2) ∧
    (∀ ε > 0, ∃ x ∈ X, ∃ z ∈ X, (x, z) ∉ S1 ∧ 1 - ε < cosineKernel 1 x z ∧ cosineKernel 1 x z ≤ 1) ∧
    sSup vals = 1 ∧ Real.exp (-2 / Real.pi ^ 2) < sSup vals := by
  intro X τ S1 vals
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hZ : ∀ p, p ∈ spikeSet X τ ↔ p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 = p.2 := by
    intro p
    constructor
    · rintro ⟨hp1, hp2, a, ha⟩
      refine ⟨hp1, hp2, ?_⟩
      have h0 : p.1 0 - p.2 0 = 2 * Real.pi * (a 0 : ℝ) := congrArg (fun v => v 0) ha
      have ha0 : a 0 = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (a 0 : ℤ) ≤ -1 := Int.le_sub_one_of_lt hlt
          have hleR : (a 0 : ℝ) ≤ -1 := by exact_mod_cast hle
          nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
        · have hge : (1 : ℤ) ≤ a 0 := hgt
          have hgeR : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast hge
          nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
      ext i
      fin_cases i
      rw [ha0] at h0
      simp only [Int.cast_zero, mul_zero, sub_eq_zero] at h0
      exact h0
    · rintro ⟨hp1, hp2, heq⟩
      refine ⟨hp1, hp2, 0, ?_⟩
      ext i
      simp [heq, hadamardMul]
  have happrox : ∀ ε > 0, ∃ x ∈ X, ∃ z ∈ X, (x, z) ∉ S1 ∧
      1 - ε < cosineKernel 1 x z ∧ cosineKernel 1 x z ≤ 1 := by
    intro ε hε
    let t : ℝ := min (1 / 2) (Real.sqrt (min (1 / 4) ε) / 2)
    have ht_pos : 0 < t := by
      have h1 : 0 < min (1 / 4 : ℝ) ε := lt_min (by norm_num) hε
      have h2 : 0 < Real.sqrt (min (1 / 4 : ℝ) ε) / 2 := by positivity
      exact lt_min (by norm_num) h2
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_sq : t ^ 2 ≤ ε / 4 := by
      have h1 : t ≤ Real.sqrt (min (1 / 4 : ℝ) ε) / 2 := min_le_right _ _
      have h2 : t ^ 2 ≤ (Real.sqrt (min (1 / 4 : ℝ) ε) / 2) ^ 2 :=
        pow_le_pow_left₀ ht_pos.le h1 2
      have h3 : (Real.sqrt (min (1 / 4 : ℝ) ε) / 2) ^ 2 = min (1 / 4 : ℝ) ε / 4 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt (lt_min (by norm_num) hε))]
        norm_num
      have h4 : min (1 / 4 : ℝ) ε / 4 ≤ ε / 4 := by
        linarith [min_le_right (1 / 4 : ℝ) ε]
      linarith
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 2 * Real.pi - t)
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => t)
    have hx : x ∈ X := ⟨by change 0 < 2 * Real.pi - t; linarith,
      by change 2 * Real.pi - t < 2 * Real.pi; linarith⟩
    have hz : z ∈ X := ⟨by change 0 < t; exact ht_pos,
      by change t < 2 * Real.pi; linarith⟩
    have hnotS1 : (x, z) ∉ S1 := by
      intro hmem
      rcases hmem.2.2 (1 / 2) (by norm_num) with ⟨q, hqZ, hqdist⟩
      have hqeq : q.1 = q.2 := ((hZ q).mp hqZ).2.2
      have hnorm_xz : ‖x - z‖ = 2 * Real.pi - 2 * t := by
        have h1 : ‖x - z‖ = |(x - z) 0| := by
          rw [EuclideanSpace.norm_eq]
          simp [Real.sqrt_sq_eq_abs]
        have hval : (x - z) 0 = 2 * Real.pi - 2 * t := by
          change (2 * Real.pi - t) - t = 2 * Real.pi - 2 * t; ring
        rw [h1, hval, abs_of_pos (by linarith)]
      have hquad_q : (1 / 2 : ℝ) * ‖x - z‖ ^ 2 ≤ ‖x - q.1‖ ^ 2 + ‖z - q.2‖ ^ 2 := by
        have h := (lemma_C2_quadratic_min_and_cover X τ (fun _ => by positivity) (2 * Real.pi)
          (fun y hy => by
            rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs, abs_of_pos hy.1, le_of_lt hy.2]) 1).1
          x z 0 q.1
        simpa [hqeq] using h
      have hdist_sq : ‖x - q.1‖ ^ 2 + ‖z - q.2‖ ^ 2 ≤ (1 + 1 / 2 : ℝ) ^ 2 := by
        have hnn : 0 ≤ ‖x - q.1‖ ^ 2 + ‖z - q.2‖ ^ 2 := by positivity
        calc
          ‖x - q.1‖ ^ 2 + ‖z - q.2‖ ^ 2
            = (Real.sqrt (‖x - q.1‖ ^ 2 + ‖z - q.2‖ ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ (1 + 1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hqdist 2
      rw [hnorm_xz] at hquad_q
      nlinarith
    have hk_eq : cosineKernel 1 x z = (Real.cos t) ^ 2 := by
      unfold cosineKernel
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, one_mul]
      have harg : (x 0 - z 0) / 2 = Real.pi - t := by
        change ((2 * Real.pi - t) - t) / 2 = Real.pi - t; ring
      rw [harg, Real.cos_pi_sub, neg_sq]
    have hk_gt : 1 - ε < cosineKernel 1 x z := by
      rw [hk_eq]
      have hsin_le : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
      have hsin_sq : (Real.sin t) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs (Real.sin t), ← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      have hcos_sq : (Real.cos t) ^ 2 = 1 - (Real.sin t) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq t]
      linarith
    have hk_le : cosineKernel 1 x z ≤ 1 := by
      rw [hk_eq]; exact Real.cos_sq_le_one t
    exact ⟨x, hx, z, hz, hnotS1, hk_gt, hk_le⟩
  have hsup : sSup vals = 1 := by
    apply le_antisymm
    · refine csSup_le ?_ ?_
      · rcases happrox 1 (by norm_num) with ⟨x, hx, z, hz, hnot, _, _⟩
        exact ⟨cosineKernel 1 x z, x, hx, z, hz, hnot, rfl⟩
      · rintro r ⟨x, _, z, _, _, rfl⟩
        exact (cosineKernel_H1_iff (c := 1) (by norm_num) x z).1.2
    · by_contra hlt
      push Not at hlt
      set ε := 1 - sSup vals
      have hε : 0 < ε := sub_pos.mpr hlt
      rcases happrox ε hε with ⟨x, hx, z, hz, hnot, hgt, _⟩
      have hbdd : BddAbove vals := ⟨1, by
        rintro r ⟨x', _, z', _, _, rfl⟩
        exact (cosineKernel_H1_iff (c := 1) (by norm_num) x' z').1.2⟩
      have hmem : cosineKernel 1 x z ∈ vals := ⟨x, hx, z, hz, hnot, rfl⟩
      have hle : cosineKernel 1 x z ≤ sSup vals := le_csSup hbdd hmem
      linarith
  refine ⟨hZ, happrox, hsup, ?_⟩
  rw [hsup]
  have hneg : -2 / Real.pi ^ 2 < 0 := by
    have hp2 : 0 < Real.pi ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by norm_num) hp2
  simpa using Real.exp_lt_exp.mpr hneg

/-- **Verified Repair of Lemma E.1 (Ambient Lattice Neighborhood, general `c ≠ 0`)**:
For any `c ≠ 0` and period vector `τ_j = 2π / |c|`, every pair `(x, z)` outside the ambient
lattice neighborhood (`∀ a ∈ ℤ^d, √2 δ ≤ ‖x - z - τ ⊙ a‖`) satisfies
`cosineKernel c x z ≤ exp(-2 c² δ² / π²)` (recovering `exp(-2 δ² / π²)` at `c = 1`). -/
theorem lemma_E1_ambient_repaired {d : ℕ} {c : ℝ} (hc : c ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (x z : EuclideanSpace ℝ (Fin d))
    (hout : ∀ a : Fin d → ℤ, Real.sqrt 2 * δ ≤ ‖x - z - hadamardMul (fun _ => 2 * Real.pi / |c|) a‖) :
    cosineKernel c x z ≤ Real.exp (-2 * c ^ 2 * δ ^ 2 / Real.pi ^ 2) := by
  let τ : Fin d → ℝ := fun _ => 2 * Real.pi / |c|
  have hτ_pos : 0 < 2 * Real.pi / |c| := div_pos (by positivity) (abs_pos.mpr hc)
  let a : Fin d → ℤ := fun j => round ((x j - z j) / (2 * Real.pi / |c|))
  let h : EuclideanSpace ℝ (Fin d) := x - z - hadamardMul τ a
  have hcoord_le : ∀ j : Fin d, |c * h j / 2| ≤ Real.pi / 2 := by
    intro j
    have hround : |(x j - z j) / (2 * Real.pi / |c|) - (a j : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hhj : h j = (x j - z j) - (2 * Real.pi / |c|) * (a j : ℝ) := rfl
    have habs_h : |h j| ≤ Real.pi / |c| := by
      have hfact : h j = (2 * Real.pi / |c|) * ((x j - z j) / (2 * Real.pi / |c|) - (a j : ℝ)) := by
        rw [hhj]
        field_simp [hτ_pos.ne']
      rw [hfact, abs_mul, abs_of_pos hτ_pos]
      calc
        2 * Real.pi / |c| * |(x j - z j) / (2 * Real.pi / |c|) - (a j : ℝ)|
          ≤ 2 * Real.pi / |c| * (1 / 2) := mul_le_mul_of_nonneg_left hround hτ_pos.le
        _ = Real.pi / |c| := by ring
    have hc_ne : |c| ≠ 0 := abs_ne_zero.mpr hc
    calc
      |c * h j / 2| = |c| * |h j| / 2 := by rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |c| * (Real.pi / |c|) / 2 := by
            gcongr
      _ = Real.pi / 2 := by field_simp [hc_ne]
  have hfactor : ∀ j : Fin d,
      (Real.cos (c * (x j - z j) / 2)) ^ 2 ≤ Real.exp (-(c ^ 2 * (h j) ^ 2 / Real.pi ^ 2)) := by
    intro j
    have hshift : (Real.cos (c * (x j - z j) / 2)) ^ 2 = (Real.cos (c * h j / 2)) ^ 2 := by
      have hhj : x j - z j = h j + (2 * Real.pi / |c|) * (a j : ℝ) := by
        change x j - z j = (x j - z j - (2 * Real.pi / |c|) * (a j : ℝ)) + (2 * Real.pi / |c|) * (a j : ℝ)
        ring
      rw [hhj]
      have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
      rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · have harg : c * (h j + 2 * Real.pi / |c| * (a j : ℝ)) / 2 =
            c * h j / 2 + ((-a j : ℤ) : ℝ) * Real.pi := by
          rw [abs_of_neg hcneg]; push_cast; field_simp [hc]
        rw [harg, Real.cos_add_int_mul_pi]
        rcases Int.even_or_odd (-a j) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h1 : ((-1 : ℝ) ^ (-a j)) = 1 := by rw [hk, ← two_mul, zpow_mul]; norm_num
          rw [h1, one_mul]
        · have h1 : ((-1 : ℝ) ^ (-a j)) = -1 := by
            rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num
          rw [h1, neg_one_mul, neg_sq]
      · have harg : c * (h j + 2 * Real.pi / |c| * (a j : ℝ)) / 2 =
            c * h j / 2 + (a j : ℝ) * Real.pi := by
          rw [abs_of_pos hcpos]; field_simp [hc]
        rw [harg, Real.cos_add_int_mul_pi]
        rcases Int.even_or_odd (a j) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h1 : ((-1 : ℝ) ^ (a j)) = 1 := by rw [hk, ← two_mul, zpow_mul]; norm_num
          rw [h1, one_mul]
        · have h1 : ((-1 : ℝ) ^ (a j)) = -1 := by
            rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num
          rw [h1, neg_one_mul, neg_sq]
    rw [hshift]
    let v : ℝ := |c * h j / 2|
    have hv0 : 0 ≤ v := abs_nonneg _
    have hvpi : v ≤ Real.pi / 2 := hcoord_le j
    have hjordan : 2 / Real.pi * v ≤ Real.sin v := Real.mul_le_sin hv0 hvpi
    have hsin_sq : (2 / Real.pi * v) ^ 2 ≤ (Real.sin (c * h j / 2)) ^ 2 := by
      have habs_sin : (Real.sin v) ^ 2 = (Real.sin (c * h j / 2)) ^ 2 := by
        rcases le_or_gt 0 (c * h j / 2) with hnn | hneg
        · simp [v, abs_of_nonneg hnn]
        · simp [v, abs_of_neg hneg, Real.sin_neg]
      rw [← habs_sin]
      exact pow_le_pow_left₀ (by positivity) hjordan 2
    have hlin : (2 / Real.pi * v) ^ 2 = c ^ 2 * (h j) ^ 2 / Real.pi ^ 2 := by
      have hv2 : v ^ 2 = (c * h j / 2) ^ 2 := sq_abs _
      calc
        (2 / Real.pi * v) ^ 2 = (4 / Real.pi ^ 2) * v ^ 2 := by ring
        _ = (4 / Real.pi ^ 2) * (c * h j / 2) ^ 2 := by rw [hv2]
        _ = c ^ 2 * (h j) ^ 2 / Real.pi ^ 2 := by ring
    have hcos_le : (Real.cos (c * h j / 2)) ^ 2 ≤ 1 - c ^ 2 * (h j) ^ 2 / Real.pi ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (c * h j / 2)]
    have hexp_le : 1 - c ^ 2 * (h j) ^ 2 / Real.pi ^ 2 ≤ Real.exp (-(c ^ 2 * (h j) ^ 2 / Real.pi ^ 2)) := by
      linarith [Real.add_one_le_exp (-(c ^ 2 * (h j) ^ 2 / Real.pi ^ 2))]
    exact hcos_le.trans hexp_le
  have hnorm_sq : 2 * δ ^ 2 ≤ ∑ j : Fin d, (h j) ^ 2 := by
    have h1 : Real.sqrt 2 * δ ≤ ‖h‖ := hout a
    have h2 : (Real.sqrt 2 * δ) ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (Real.sqrt 2 * δ) ^ 2 = 2 * δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have h4 : ‖h‖ ^ 2 = ∑ j : Fin d, (h j) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs]
    linarith
  calc
    cosineKernel c x z
      ≤ ∏ j : Fin d, Real.exp (-(c ^ 2 * (h j) ^ 2 / Real.pi ^ 2)) :=
          prod_le_prod_nonneg Finset.univ (fun j _ => sq_nonneg _) (fun j _ => hfactor j)
    _ = Real.exp (∑ j : Fin d, -(c ^ 2 * (h j) ^ 2 / Real.pi ^ 2)) :=
          (Real.exp_sum Finset.univ _).symm
    _ = Real.exp (-(c ^ 2 / Real.pi ^ 2) * ∑ j : Fin d, (h j) ^ 2) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ Real.exp (-2 * c ^ 2 * δ ^ 2 / Real.pi ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hcoeff : 0 ≤ c ^ 2 / Real.pi ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hnorm_sq hcoeff
          have hlhs : -(c ^ 2 / Real.pi ^ 2 * (2 * δ ^ 2)) = -2 * c ^ 2 * δ ^ 2 / Real.pi ^ 2 := by ring
          linarith

end

end QatlibQuantumMachineLearning.Papers.LocalGlobQK26
