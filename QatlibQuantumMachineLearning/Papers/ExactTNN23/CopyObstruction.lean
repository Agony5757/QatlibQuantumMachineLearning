module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.CoherentSweep
public import QatlibQuantumMachineLearning.Papers.ExactTNN23.HalfWindow
public import Mathlib.Tactic.LinearCombination

/-!
# An obstruction to supplying Eq. (7) from copies

A target-independent isometry supplied any fixed finite number of the examples
in Definition 2.2 cannot implement the reflection of Eq. (7) exactly for all
one-bit targets. Even on a single fixed work input, two nonorthogonal programs
would have to produce orthogonal outputs. Arbitrary target-dependent garbage,
including an output phase, is allowed.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

/-- The copy program consists of t tensor factors of the oracle's labeled state. -/
noncomputable def graphCopies (c : I → Bool) (t : ℕ) : QState (Fin t → I × Bool) :=
  fun r => ∏ j, uniformExample c (r j)

/-- The overlap of the programs is the t-th power of the single-example overlap. -/
theorem inner_graphCopies (c d : I → Bool) (t : ℕ) :
    Inner (graphCopies c t) (graphCopies d t) = Inner (uniformExample c) (uniformExample d) ^ t := by
  rw [inner_apply, inner_apply, Fintype.sum_pow]
  refine sum_congr rfl fun r _ => ?_
  rw [graphCopies, graphCopies, map_prod, ← prod_mul_distrib]

/-- The program register itself is a normalized input for all copy counts, including zero. -/
theorem normalized_graphCopies [Nonempty I] (c : I → Bool) (t : ℕ) :
    Normalized (graphCopies c t) := by
  rw [normalized_iff_inner_self, inner_graphCopies, inner_self_eq_one (uniformExample_normalized c),
    one_pow]

omit [DecidableEq I] [DecidableEq E] in
/-- Inner products of product states factor across the program and work registers. -/
private theorem inner_product_input (a b : QState E) (u v : QState I) :
    Inner (TensorState a u) (TensorState b v) = Inner a b * Inner u v := by
  rw [inner_apply, inner_apply, inner_apply, Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [tensorState_apply, tensorState_apply, map_mul]
  ring

/-- The graph states for the constant zero function and the identity overlap on input false. -/
theorem tnn_one_bit_overlap :
    Inner (uniformExample (fun _ : Bool => false)) (uniformExample id) = (2 : ℂ)⁻¹ := by
  rw [inner_apply, Fintype.sum_prod_type]
  simp [uniformExample, MarkedVector]
  exact inv_sqrt2_mul_self

/-- Applying the two required reflections to the very same input gives orthogonal outputs. -/
theorem tnn_one_bit_flip_orthogonal :
    Inner (ApplyGate (exampleFlip (fun _ : Bool => false)) (Ket (true, false)))
      (ApplyGate (exampleFlip id) (Ket (true, false))) = 0 := by
  have hz : ApplyGate (exampleFlip id) (Ket (true, false)) = Ket (true, false) := by
    rw [exampleFlip, ApplyGate, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      outerProduct_mulVec]
    have hi : Inner (uniformExample id) (Ket (true, false)) = 0 := by
      simp [inner_apply, Ket, uniformExample, MarkedVector]
    rw [hi, zero_smul, smul_zero, sub_zero]
  rw [hz, inner_apply]
  simp only [Ket, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [map_eq_zero, exampleFlip, ApplyGate, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    outerProduct_mulVec]
  simp [inner_apply, uniformExample, MarkedVector, Ket]
  linear_combination -2 * inv_sqrt2_mul_self

/-- A copy-only isometry cannot supply the exact target-dependent reflection even on
the single test ket `|true,false⟩`. The environment may depend on the target. -/
theorem tnn_no_exact_copy_flip (t : ℕ)
    (V : Matrix (E × (Bool × Bool)) ((Fin t → Bool × Bool) × (Bool × Bool)) ℂ)
    (hV : Vᴴ * V = 1) :
    ¬ ∀ c : Bool → Bool, ∃ junk : QState E,
      V *ᵥ TensorState (graphCopies c t) (Ket (true, false)) =
        TensorState junk (ApplyGate (exampleFlip c) (Ket (true, false))) := by
  intro hall
  obtain ⟨a, ha⟩ := hall (fun _ => false)
  obtain ⟨b, hb⟩ := hall id
  have heq := inner_mulVec_left_rect V
    (TensorState (graphCopies (fun _ => false) t) (Ket (true, false)))
    (V *ᵥ TensorState (graphCopies id t) (Ket (true, false)))
  rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, ha, hb, inner_product_input,
    tnn_one_bit_flip_orthogonal, mul_zero, inner_product_input, inner_graphCopies,
    tnn_one_bit_overlap, inner_ket_ket, ite_eq_left rfl, mul_one] at heq
  exact (pow_ne_zero t (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))) heq.symm

/-- Two-bit concepts depending only on their first bit, with zero constant term.
This is a subclass of the positive one-juntas in Definition 4.1. -/
def isFirstJunta (c : Bool × Bool → Bool) : Prop :=
  c (false, false) = false ∧ ∀ x y : Bool × Bool, x.1 = y.1 → c x = c y

/-- The two-bit work state is uniform on first-bit-one inputs with zero label. -/
noncomputable def juntaProbe : QState ((Bool × Bool) × Bool) :=
  fun z => if z.1.1 = true ∧ z.2 = false then (Real.sqrt 2 : ℂ)⁻¹ else 0

/-- The test input for the positive-junta obstruction has norm one. -/
theorem juntaProbe_normalized : Normalized juntaProbe := by
  rw [normalized_iff_inner_self, inner_apply]
  simp [Fintype.sum_prod_type, juntaProbe, inv_sqrt2_mul_self]
  norm_num

/-- Three of the four inputs have weight at most one. Eq. (95) therefore
chooses zero iterations, so Eq. (97) uses the original example unchanged. -/
theorem junta_cap_zero :
    let low := (univ : Finset (Bool × Bool)).filter (fun z => ¬ (z.1 ∧ z.2))
    let θ := Real.arcsin (Real.sqrt (low.card / (2 : ℝ) ^ 2))
    low.card = 3 ∧ IsAngleCap θ 0 := by
  intro low θ
  have hcard : low.card = 3 := by decide
  have ht : θ = Real.pi / 3 := by
    unfold θ
    rw [hcard, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    rw [← Real.sin_pi_div_three]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine ⟨hcard, ?_⟩
  rw [ht]
  have hzero : angleCap (Real.pi / 3) = 0 := by
    rw [angleCap, Nat.floor_eq_zero]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [Real.pi_pos])
  rw [← hzero]
  exact angleCap_minimizes (by positivity)

/-- The two relevant positive-junta example programs have nonzero inner product,
while the requested reflections on the normalized probe have disjoint support. -/
theorem junta_flip_separation :
    let c := fun _ : Bool × Bool => false
    let d : Bool × Bool → Bool := Prod.fst
    Inner (uniformExample c) (uniformExample d) = (2 : ℂ)⁻¹ ∧
      Inner (ApplyGate (exampleFlip c) juntaProbe) (ApplyGate (exampleFlip d) juntaProbe) = 0 := by
  intro c d
  have hcard : Real.sqrt (Fintype.card (Bool × Bool)) = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  have aux (a : Bool × Bool → Bool) (x : Bool × Bool) (b : Bool) :
      uniformExample a (x,b) = if a x = b then (2 : ℂ)⁻¹ else 0 := by
    simp only [uniformExample, MarkedVector, mem_labelGraph, hcard]
    push_cast
    rfl
  constructor
  · rw [inner_apply]
    norm_num [Fintype.sum_prod_type, aux, c, d, htwo]
  · have hd : ApplyGate (exampleFlip d) juntaProbe = juntaProbe := by
      have hi : Inner (uniformExample d) juntaProbe = 0 := by
        simp [inner_apply, Fintype.sum_prod_type, aux, d, juntaProbe]
      rw [exampleFlip, ApplyGate, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        outerProduct_mulVec, hi, zero_smul, smul_zero, sub_zero]
    rw [hd, exampleFlip, ApplyGate, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      outerProduct_mulVec]
    simp [inner_apply, Fintype.sum_prod_type, aux, c, juntaProbe, htwo]
    ring

/-- Even restricting the oracle to positive one-juntas on two bits cannot supply
the exact graph reflection in Eq. (98) from any finite number of example copies.
The unused identity factor there can be absorbed into the output environment. -/
theorem junta_no_exact_copy_flip (t : ℕ)
    (V : Matrix (E × ((Bool × Bool) × Bool))
      ((Fin t → (Bool × Bool) × Bool) × ((Bool × Bool) × Bool)) ℂ)
    (hV : Vᴴ * V = 1) :
    ¬ ∀ c : Bool × Bool → Bool, isFirstJunta c → ∃ junk : QState E,
      V *ᵥ TensorState (graphCopies c t) juntaProbe =
        TensorState junk (ApplyGate (exampleFlip c) juntaProbe) := by
  intro hall
  let c := fun _ : Bool × Bool => false
  let d : Bool × Bool → Bool := Prod.fst
  obtain ⟨a, ha⟩ := hall c ⟨rfl, fun _ _ _ => rfl⟩
  obtain ⟨b, hb⟩ := hall d ⟨rfl, fun _ _ h => h⟩
  have heq := inner_mulVec_left_rect V
    (TensorState (graphCopies c t) juntaProbe) (V *ᵥ TensorState (graphCopies d t) juntaProbe)
  rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, ha, hb, inner_product_input,
    junta_flip_separation.2, mul_zero, inner_product_input, inner_graphCopies,
    junta_flip_separation.1, inner_self_eq_one juntaProbe_normalized, mul_one] at heq
  exact (pow_ne_zero t (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))) heq.symm

end QatlibQuantumMachineLearning.Papers.ExactTNN23
