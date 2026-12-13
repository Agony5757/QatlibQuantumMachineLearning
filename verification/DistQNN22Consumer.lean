import QatlibQuantumMachineLearning.Papers.DistQNN22.DataDistributionAndShards

set_option autoImplicit false

open scoped BigOperators
open QatlibQuantumMachineLearning.Papers.DistQNN22

example {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (hM : 1 ≤ M) (x : Fin M → α) :=
  eq8_basis_encoding_norm_iff_distinct hM x

example := eq8_repeated_sample_unnormalized_witness

example {α : Type*} [Fintype α] [DecidableEq α] {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (x : Fin (K * L) → α) (hinj : Function.Injective x) :=
  distinct_data_shard_normalization_and_orthogonality hK hL x hinj

example (N K L : ℕ) := data_distribution_resource_reconciliation N K L

example := erratum_e001_eq7d_last_shard_start_index
