import QatlibQuantumMachineLearning.Papers.QuGAN18.QuantumGradientsAndHessian

set_option autoImplicit false

open scoped BigOperators Matrix
open QatlibQuantumMachineLearning.Papers.QuGAN18

example {α : Type*} [Fintype α] (Λ : ℕ) (ρDR ρDG : Fin Λ → Matrix α α ℂ) (Z : Matrix α α ℂ) :=
  eq11_eq12_qugan_cost_and_equilibrium Λ ρDR ρDG Z

example
    {α : Type*}
    [Fintype α]
    [DecidableEq α]
    (ρ₀ P h_j U_post U_pre : Matrix α α ℂ)
    (hP_herm : Pᴴ = P)
    (hh_herm : h_jᴴ = h_j)
    (Uj : ℝ → Matrix α α ℂ)
    (θ : ℝ)
    (hUj : HasMatDerivAt Uj ((-(Complex.I / 2)) • (h_j * Uj θ)) θ)
    (hUj_dag : HasMatDerivAt (fun t => (Uj t)ᴴ) ((Complex.I / 2) • ((Uj θ)ᴴ * h_j)) θ)
  := eq25_eq27_circuit_gradient_and_ancilla ρ₀ P h_j U_post U_pre hP_herm hh_herm Uj θ hUj hUj_dag

example
    {α : Type*}
    [Fintype α]
    [DecidableEq α]
    (Λ : ℕ)
    (Z : Matrix α α ℂ)
    (ρR ρG : Fin Λ → Matrix α α ℂ)
    (hD_j U_D_post U_D_pre : Matrix α α ℂ)
    (UDj : ℝ → Matrix α α ℂ)
    (θD : ℝ)
    (hUDj : HasMatDerivAt UDj ((-(Complex.I / 2)) • (hD_j * UDj θD)) θD)
    (hUDj_dag : HasMatDerivAt (fun t => (UDj t)ᴴ) ((Complex.I / 2) • ((UDj θD)ᴴ * hD_j)) θD)
    (ρ0 : Fin Λ → Matrix α α ℂ)
    (U_D : Matrix α α ℂ)
    (hG_j U_G_post U_G_pre : Matrix α α ℂ)
    (UGj : ℝ → Matrix α α ℂ)
    (θG : ℝ)
    (hUGj : HasMatDerivAt UGj ((-(Complex.I / 2)) • (hG_j * UGj θG)) θG)
    (hUGj_dag : HasMatDerivAt (fun t => (UGj t)ᴴ) ((Complex.I / 2) • ((UGj θG)ᴴ * hG_j)) θG)
  := eq30_eq31_qugan_discriminator_and_generator_gradients Λ Z ρR ρG hD_j U_D_post U_D_pre UDj θD hUDj hUDj_dag ρ0 U_D hG_j U_G_post U_G_pre UGj θG hUGj hUGj_dag

example
    {α : Type*}
    [Fintype α]
    [DecidableEq α]
    (ρ₀ P h_k h_j U_1 U_2 U_3 : Matrix α α ℂ)
    (Uk Uj : ℝ → Matrix α α ℂ)
    (θk θj : ℝ)
    (hUk : HasMatDerivAt Uk ((-(Complex.I / 2)) • (h_k * Uk θk)) θk)
    (hUk_dag : HasMatDerivAt (fun s => (Uk s)ᴴ) ((Complex.I / 2) • ((Uk θk)ᴴ * h_k)) θk)
    (hUj : HasMatDerivAt Uj ((-(Complex.I / 2)) • (h_j * Uj θj)) θj)
    (hUj_dag : HasMatDerivAt (fun t => (Uj t)ᴴ) ((Complex.I / 2) • ((Uj θj)ᴴ * h_j)) θj)
  := eq28_hessian_ordered_commutators ρ₀ P h_k h_j U_1 U_2 U_3 Uk Uj θk θj hUk hUk_dag hUj hUj_dag

example :=
  erratum_e001_eq16_helstrom_vs_purity_witness

example :=
  erratum_e002_eq17_purity_upper_bound_witness
