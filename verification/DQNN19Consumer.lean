import QatlibQuantumMachineLearning.Papers.DQNN19.LayerChannelsAndTraining

set_option autoImplicit false

open scoped BigOperators Matrix
open QatlibQuantumMachineLearning.Papers.DQNN19

example
    {α β γ : Type*}
    [Fintype α]
    [Fintype β]
    [Fintype γ]
    [DecidableEq α]
    [DecidableEq β]
    [DecidableEq γ]
    (U₁ : Matrix (α × β) (α × β) ℂ)
    (U₂ : Matrix (β × γ) (β × γ) ℂ)
    (b₀ : β)
    (c₀ : γ)
    (ρ : Matrix α α ℂ)
  := eq1_eq2_sequential_channel_composition U₁ U₂ b₀ c₀ ρ

example
    {α β : Type*}
    [Fintype α]
    [Fintype β]
    [DecidableEq α]
    [DecidableEq β]
    (V_ctrl : α → Matrix β β ℂ)
    (b₀ : β)
    (ρ : Matrix α α ℂ)
    (V : Matrix α α ℂ)
    (a₀ : α)
  := controlled_unitary_cq_and_swap_universality V_ctrl b₀ ρ V a₀

example
    {α β : Type*}
    [Fintype α]
    [Fintype β]
    [DecidableEq α]
    [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ)
    (b₀ : β)
    (X : Matrix α α ℂ)
    (Y : Matrix β β ℂ)
  := eqD4_adjoint_channel_duality U b₀ X Y

example
    {α β γ : Type*}
    [Fintype α]
    [Fintype β]
    [Fintype γ]
    [DecidableEq β]
    (Φ Sobs U_post U_pre K : Matrix γ γ ℂ)
    (Uj : ℝ → Matrix γ γ ℂ)
    (hUj : HasMatDeriv0 Uj (Complex.I • (K * Uj 0)))
    (hUj_dag : HasMatDeriv0 (fun s => (Uj s)ᴴ) ((-Complex.I) • ((Uj 0)ᴴ * K)))
    (M_ab : Matrix (α × β) (α × β) ℂ)
    (K_loc : Matrix α α ℂ)
    (m : ℕ)
    (lam N : ℂ)
    (hlam : lam ≠ 0)
    (hN : N ≠ 0)
  := eqD2_unitary_perturbation_commutator_and_erratum_e001 Φ Sobs U_post U_pre K Uj hUj hUj_dag M_ab K_loc m lam N hlam hN

example
    {α : Type*}
    [Fintype α]
    [DecidableEq α]
    (φ : α → ℂ)
    (ρ : Matrix α α ℂ)
    (W m₁ m₂ m_out : ℕ)
    (hm₁ : m₁ ≤ W)
    (hm₂ : m₂ ≤ W)
    (N D : ℝ)
    (hN : 0 < N)
    (hD : 0 < D)
    (hD1 : 1 ≤ D)
    (p : ℝ)
    (hp0 : 0 < p)
    (hp1 : p < 1)
  := eqE1_and_appG_swap_workspace_and_erratum_e002 φ ρ W m₁ m₂ m_out hm₁ hm₂ N D hN hD hD1 p hp0 hp1
