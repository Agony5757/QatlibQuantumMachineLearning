module

import QatlibQuantumMachineLearning.Papers.CVQNN18.SymplecticLayersAndEmbedding

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.CVQNN18
open scoped Matrix

#check @blockMat_mul
#check @blockMat_transpose
#check @blockMat_one
#check @isSymplectic_mul
#check @elementary_gaussian_gates_symplectic
#check @euler_bloch_messiah_symplectic
#check @orth_symplectic_iff_unitary
#check @classical_layer_svd_embedding
#check @finite_energy_gaussian_affine_and_ideal_limit
#check @erratum_e001_squeezing_log_sign_witness
#check @residual_cx_symplectic_and_action
#check @appendixB_translation_invariance_iff_block_toeplitz

example (φ θ : ℝ) {N : ℕ} (r : Fin N → ℝ) :
    IsSymplectic (singleRotMat φ) ∧
    IsSymplectic (multiSqueezeMat r) ∧
    IsSymplectic (beamsplitterMat θ) :=
  elementary_gaussian_gates_symplectic φ θ r

example {N : ℕ} (O₁ O₂ : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) (hc : ∀ i, 0 < c i)
    (d : Fin N → ℝ) (ϕ : ℝ → ℝ) (x : Fin N → ℝ) :
    let r : Fin N → ℝ := fun i => -Real.log (c i)
    let Smat : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal c
    let W : Matrix (Fin N) (Fin N) ℝ := O₂ * Smat * O₁
    let M : Matrix (Bool × Fin N) (Bool × Fin N) ℝ :=
      blockMat O₂ 0 0 O₂ * multiSqueezeMat r * blockMat O₁ 0 0 O₁
    (∀ i : Fin N,
      ϕ ((∑ j : Fin N, M (false, i) (false, j) * x j) + d i) =
      ϕ ((W.mulVec x + d) i)) ∧
    (∀ i j : Fin N, M (false, i) (true, j) = 0 ∧ M (true, i) (false, j) = 0) :=
  classical_layer_svd_embedding O₁ O₂ c hc d ϕ x

example :
    Real.exp (-(-Real.log (2 : ℝ))) = 2 ∧
    Real.exp (-(Real.log (2 : ℝ))) = (2 : ℝ)⁻¹ ∧
    Real.exp (-(Real.log (2 : ℝ))) ≠ 2 :=
  erratum_e001_squeezing_log_sign_witness (by norm_num) (by norm_num)

example (x : ℝ) (ϕ : ℝ → ℝ) :
    IsSymplectic cxSymplecticMat ∧
    (let v : Bool × Fin 2 → ℝ := fun
        | (false, 0) => x
        | (false, 1) => ϕ x
        | (true, _)  => 0
     (cxSymplecticMat.mulVec v) (false, 0) = x ∧
     (cxSymplecticMat.mulVec v) (false, 1) = x + ϕ x) :=
  residual_cx_symplectic_and_action x ϕ
