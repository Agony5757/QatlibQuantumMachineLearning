module

public import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.LocalTest
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Depth-2 Bell-basis circuit for Remark 3.1 and EPR preparation (Eqs. (13)–(15), (81))

Explicit gate-level realization of the local Bell-basis measurement circuit in
Remark 3.1 of arXiv:2310.02254v3: a layer of parallel `CNOT` gates on the
specified input-output pairs followed by a layer of parallel single-qubit
`Hadamard` gates on the input qubits conjugates any prefix observable
`pauliTest (cylinder n s)` to a computational-basis projector in exact depth 2
and `2 * s.length` gates. The adjoint depth-2 circuit prepares the canonical
maximally entangled Choi state `|v(I_n)⟩` of Eq. (13) from `|0^n, 0^n⟩`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

open Matrix Finset
open Qatlib.Foundations.PureStateMath (Reg Hadamard CNOT cnotFlip sqrt2_sq
  PauliX PauliZ permMatrix)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)

variable {n : ℕ}

/-- Computational-basis bit-pair associated to each single-qubit Pauli Bell state
under `(H ⊗ I) · CNOT`: `I ↦ 00`, `X ↦ 01`, `Y ↦ 11`, `Z ↦ 10`. -/
def bellBits (a : Fin 4) : Bool × Bool :=
  match a with
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | ⟨2, _⟩ => (true, true)
  | ⟨3, _⟩ => (true, false)

/-- Single-site Bell projector matrix formed from `bellEntry`. -/
noncomputable def bellMatrix (a : Fin 4) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun ij kl => bellEntry a ij.1 ij.2 kl.1 kl.2

/-- Single-site depth-2 Bell-basis decoding unitary `(H ⊗ I) · CNOT`. -/
noncomputable def bellDecodeSingle : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of (fun ab ij => Hadamard ab.1 ij.1 * if ab.2 = ij.2 then 1 else 0) * CNOT

private theorem bellDecodeSingle_apply (a b i j : Bool) :
    bellDecodeSingle (a, b) (i, j) =
      Hadamard a i * (if b = (j ^^ i) then 1 else 0) := by
  simp only [bellDecodeSingle, Matrix.mul_apply, Matrix.of_apply, CNOT, permMatrix, cnotFlip,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> cases i <;> cases j <;> simp

/-- The single-site Bell decoding circuit `(H ⊗ I) · CNOT` is unitary. -/
theorem bellDecodeSingle_unitary :
    bellDecodeSingle ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bellDecodeSingle_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Hadamard, Complex.conj_ofReal] <;> ring_nf <;> norm_num [sqrt2_sq]

/-- Single-site Bell decoding conjugates every Pauli Bell projector to the
computational-basis projector `|bellBits p⟩⟨bellBits p|`. -/
theorem bellDecodeSingle_conj_bellMatrix (p : Fin 4) :
    bellDecodeSingle * bellMatrix p * bellDecodeSingleᴴ =
      Matrix.of (fun ab cd =>
        if ab = bellBits p ∧ cd = bellBits p then (1 : ℂ) else 0) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    bellDecodeSingle_apply, bellMatrix, bellEntry, Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases p <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [bellBits, Hadamard, pauliBool, pauliYBool, PauliX, PauliZ, permMatrix,
      Complex.conj_ofReal] <;> ring_nf <;> norm_num [sqrt2_sq, Complex.I_sq]

/-- Layer 1 of the prefix Bell circuit: parallel `CNOT` gates on the first `k`
input-output qubit pairs, with identity on the remaining pairs. -/
noncomputable def prefixCnotLayer (k : ℕ) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  Matrix.of fun ij uv =>
    ∏ t : Fin n,
      if t.val < k then CNOT (ij.1 t, ij.2 t) (uv.1 t, uv.2 t)
      else (if ij.1 t = uv.1 t then 1 else 0) * (if ij.2 t = uv.2 t then 1 else 0)

/-- Layer 2 of the prefix Bell circuit: parallel `Hadamard` gates on the first `k`
input qubits, with identity on all remaining qubits. -/
noncomputable def prefixHadamardLayer (k : ℕ) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  Matrix.of fun ab ij =>
    ∏ t : Fin n,
      if t.val < k then Hadamard (ab.1 t) (ij.1 t) * (if ab.2 t = ij.2 t then 1 else 0)
      else (if ab.1 t = ij.1 t then 1 else 0) * (if ab.2 t = ij.2 t then 1 else 0)

/-- Explicit two-layer Bell-basis decoding circuit acting on the first `k`
input-output qubit pairs (`k` parallel CNOTs followed by `k` parallel Hadamards). -/
noncomputable def prefixBellCircuit (k : ℕ) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  prefixHadamardLayer k * prefixCnotLayer k

/-- Elementary two-qubit plus single-qubit gate count of `prefixBellCircuit k`. -/
def prefixBellGateCount (k : ℕ) : ℕ := 2 * k

/-- Parallel circuit depth of `prefixBellCircuit k`: 0 for `k = 0`, and 2 for `k > 0`. -/
def prefixBellDepth (k : ℕ) : ℕ := if k = 0 then 0 else 2

/-- Entrywise factorization of `prefixBellCircuit k` across the `n` input-output pairs. -/
theorem prefixBellCircuit_apply (k : ℕ) (ab ij : Reg n × Reg n) :
    prefixBellCircuit k ab ij =
      ∏ t : Fin n,
        if t.val < k then bellDecodeSingle (ab.1 t, ab.2 t) (ij.1 t, ij.2 t)
        else (if ab.1 t = ij.1 t then 1 else 0) * (if ab.2 t = ij.2 t then 1 else 0) := by
  let f (t : Fin n) (x y : Bool) : ℂ :=
    (if t.val < k then Hadamard (ab.1 t) x * (if ab.2 t = y then 1 else 0)
      else (if ab.1 t = x then 1 else 0) * (if ab.2 t = y then 1 else 0)) *
    (if t.val < k then CNOT (x, y) (ij.1 t, ij.2 t)
      else (if x = ij.1 t then 1 else 0) * (if y = ij.2 t then 1 else 0))
  have hmul : prefixBellCircuit k ab ij =
      ∑ xy : Fin n → Bool × Bool, ∏ t : Fin n, f t (xy t).1 (xy t).2 := by
    simp only [prefixBellCircuit, Matrix.mul_apply, prefixHadamardLayer, prefixCnotLayer,
      Matrix.of_apply]
    let e : (Reg n × Reg n) ≃ (Fin n → Bool × Bool) :=
      { toFun := fun pq t => (pq.1 t, pq.2 t)
        invFun := fun r => (fun t => (r t).1, fun t => (r t).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hmul, ← Fintype.prod_sum (fun t (p : Bool × Bool) => f t p.1 p.2)]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : t.val < k
  · simp only [f, ht, ↓reduceIte]
    rw [bellDecodeSingle, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Matrix.of_apply]
  · simp only [f, ht, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool]
    cases ab.1 t <;> cases ab.2 t <;> cases ij.1 t <;> cases ij.2 t <;> simp

/-- `prefixBellCircuit k` is a unitary operator on `Reg n × Reg n`. -/
theorem prefixBellCircuit_unitary (k : ℕ) :
    prefixBellCircuit (n := n) k ∈ Matrix.unitaryGroup (Reg n × Reg n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prefixBellCircuit_apply,
    Matrix.one_apply, Prod.mk.injEq]
  let e : (Reg n × Reg n) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun pq t => (pq.1 t, pq.2 t)
      invFun := fun r => (fun t => (r t).1, fun t => (r t).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  have hprod :
      (∑ xy : Fin n → Bool × Bool,
        star (∏ t : Fin n,
          if t.val < k then bellDecodeSingle ((xy t).1, (xy t).2) (a t, b t)
          else (if (xy t).1 = a t then 1 else 0) * (if (xy t).2 = b t then 1 else 0)) *
        (∏ t : Fin n,
          if t.val < k then bellDecodeSingle ((xy t).1, (xy t).2) (c t, d t)
          else (if (xy t).1 = c t then 1 else 0) * (if (xy t).2 = d t then 1 else 0))) =
      ∏ t : Fin n, ∑ p : Bool × Bool,
        star (if t.val < k then bellDecodeSingle p (a t, b t)
          else (if p.1 = a t then 1 else 0) * (if p.2 = b t then 1 else 0)) *
        (if t.val < k then bellDecodeSingle p (c t, d t)
          else (if p.1 = c t then 1 else 0) * (if p.2 = d t then 1 else 0)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  change (∑ xy : Fin n → Bool × Bool,
    star (∏ t : Fin n,
      if t.val < k then bellDecodeSingle ((xy t).1, (xy t).2) (a t, b t)
      else (if (xy t).1 = a t then 1 else 0) * (if (xy t).2 = b t then 1 else 0)) *
    (∏ t : Fin n,
      if t.val < k then bellDecodeSingle ((xy t).1, (xy t).2) (c t, d t)
      else (if (xy t).1 = c t then 1 else 0) * (if (xy t).2 = d t then 1 else 0))) = _
  rw [hprod]
  have hsite (t : Fin n) :
      (∑ p : Bool × Bool,
        star (if t.val < k then bellDecodeSingle p (a t, b t)
          else (if p.1 = a t then 1 else 0) * (if p.2 = b t then 1 else 0)) *
        (if t.val < k then bellDecodeSingle p (c t, d t)
          else (if p.1 = c t then 1 else 0) * (if p.2 = d t then 1 else 0))) =
      if a t = c t ∧ b t = d t then (1 : ℂ) else 0 := by
    by_cases ht : t.val < k
    · simp only [ht, ↓reduceIte]
      have hu := congrFun (congrFun
        (Matrix.mem_unitaryGroup_iff'.mp bellDecodeSingle_unitary) (a t, b t)) (c t, d t)
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply, Prod.mk.injEq] using hu
    · simp only [ht, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool]
      cases a t <;> cases b t <;> cases c t <;> cases d t <;> simp
  simp_rw [hsite]
  by_cases h : a = c ∧ b = d
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun t _ => ?_
    rw [ite_eq_left ⟨congrFun h.1 t, congrFun h.2 t⟩]
  · rw [ite_eq_right h]
    have hex : ∃ t : Fin n, ¬ (a t = c t ∧ b t = d t) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun t => (hall t).1, funext fun t => (hall t).2⟩
    obtain ⟨t, ht⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

/-- Computational-basis projector on the first `s.length` input-output qubit pairs
corresponding to the decoded Pauli prefix `s`, with identity on all remaining pairs. -/
noncomputable def prefixCompProj (s : List (Fin 4)) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  Matrix.of fun ab cd =>
    ∏ t : Fin n,
      if ht : t.val < s.length then
        if (ab.1 t, ab.2 t) = bellBits s[t.val] ∧ (cd.1 t, cd.2 t) = bellBits s[t.val] then 1 else 0
      else
        (if ab.1 t = cd.1 t then 1 else 0) * (if ab.2 t = cd.2 t then 1 else 0)

/-- Remark 3.1 gate-level realization: conjugating the prefix observable
`pauliTest (cylinder n s)` by the depth-2 circuit `prefixBellCircuit s.length`
(`2 * s.length` elementary gates) yields the diagonal computational-basis projector
`prefixCompProj s`. -/
theorem prefixBellCircuit_conj_pauliTest (s : List (Fin 4)) (hs : s.length ≤ n) :
    prefixBellCircuit s.length * pauliTest (cylinder n s) * (prefixBellCircuit s.length)ᴴ =
      prefixCompProj s := by
  ext ab cd
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prefixCompProj, Matrix.of_apply]
  let e : (Reg n × Reg n) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun pq t => (pq.1 t, pq.2 t)
      invFun := fun r => (fun t => (r t).1, fun t => (r t).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have h1 :
      (∑ kl : Reg n × Reg n,
        (∑ ij : Reg n × Reg n, prefixBellCircuit s.length ab ij *
          pauliTest (cylinder n s) ij kl) *
        star (prefixBellCircuit s.length cd kl)) =
      ∑ kl : Fin n → Bool × Bool, ∑ ij : Fin n → Bool × Bool,
        ∏ t : Fin n,
          (if t.val < s.length then bellDecodeSingle (ab.1 t, ab.2 t) (ij t)
            else (if ab.1 t = (ij t).1 then 1 else 0) * (if ab.2 t = (ij t).2 then 1 else 0)) *
          (if ht : t.val < s.length then bellEntry s[t.val] (ij t).1 (ij t).2 (kl t).1 (kl t).2
            else (if (kl t).1 = (ij t).1 then 1 else 0) * (if (kl t).2 = (ij t).2 then 1 else 0)) *
          star (if t.val < s.length then bellDecodeSingle (cd.1 t, cd.2 t) (kl t)
            else (if cd.1 t = (kl t).1 then 1 else 0) * (if cd.2 t = (kl t).2 then 1 else 0)) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun kl _ => ?_
    rw [Finset.sum_mul, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hp := prefix_test_entry (n := n) s hs (e.symm ij).1 (e.symm ij).2 (e.symm kl).1 (e.symm kl).2
    rw [prefixBellCircuit_apply, prefixBellCircuit_apply, hp, star_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  rw [h1]
  have hswap :
      (∑ kl : Fin n → Bool × Bool, ∑ ij : Fin n → Bool × Bool,
        ∏ t : Fin n,
          (if t.val < s.length then bellDecodeSingle (ab.1 t, ab.2 t) (ij t)
            else (if ab.1 t = (ij t).1 then 1 else 0) * (if ab.2 t = (ij t).2 then 1 else 0)) *
          (if ht : t.val < s.length then bellEntry s[t.val] (ij t).1 (ij t).2 (kl t).1 (kl t).2
            else (if (kl t).1 = (ij t).1 then 1 else 0) * (if (kl t).2 = (ij t).2 then 1 else 0)) *
          star (if t.val < s.length then bellDecodeSingle (cd.1 t, cd.2 t) (kl t)
            else (if cd.1 t = (kl t).1 then 1 else 0) * (if cd.2 t = (kl t).2 then 1 else 0))) =
      ∏ t : Fin n, ∑ kl : Bool × Bool, ∑ ij : Bool × Bool,
        (if t.val < s.length then bellDecodeSingle (ab.1 t, ab.2 t) ij
          else (if ab.1 t = ij.1 then 1 else 0) * (if ab.2 t = ij.2 then 1 else 0)) *
        (if ht : t.val < s.length then bellEntry s[t.val] ij.1 ij.2 kl.1 kl.2
          else (if kl.1 = ij.1 then 1 else 0) * (if kl.2 = ij.2 then 1 else 0)) *
        star (if t.val < s.length then bellDecodeSingle (cd.1 t, cd.2 t) kl
          else (if cd.1 t = kl.1 then 1 else 0) * (if cd.2 t = kl.2 then 1 else 0)) := by
    let g (t : Fin n) (p : (Bool × Bool) × (Bool × Bool)) : ℂ :=
      (if t.val < s.length then bellDecodeSingle (ab.1 t, ab.2 t) p.2
        else (if ab.1 t = p.2.1 then 1 else 0) * (if ab.2 t = p.2.2 then 1 else 0)) *
      (if ht : t.val < s.length then bellEntry s[t.val] p.2.1 p.2.2 p.1.1 p.1.2
        else (if p.1.1 = p.2.1 then 1 else 0) * (if p.1.2 = p.2.2 then 1 else 0)) *
      star (if t.val < s.length then bellDecodeSingle (cd.1 t, cd.2 t) p.1
        else (if cd.1 t = p.1.1 then 1 else 0) * (if cd.2 t = p.1.2 then 1 else 0))
    have heq1 :
        (∑ kl : Fin n → Bool × Bool, ∑ ij : Fin n → Bool × Bool,
          ∏ t : Fin n, g t (kl t, ij t)) =
        ∑ p : Fin n → (Bool × Bool) × (Bool × Bool), ∏ t : Fin n, g t (p t) := by
      rw [← Fintype.sum_prod_type']
      let ep : ((Fin n → Bool × Bool) × (Fin n → Bool × Bool)) ≃
          (Fin n → (Bool × Bool) × (Bool × Bool)) :=
        { toFun := fun pq t => (pq.1 t, pq.2 t)
          invFun := fun r => (fun t => (r t).1, fun t => (r t).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv ep _ _ fun _ => rfl
    calc
      _ = ∑ p : Fin n → (Bool × Bool) × (Bool × Bool), ∏ t : Fin n, g t (p t) := heq1
      _ = ∏ t : Fin n, ∑ p : (Bool × Bool) × (Bool × Bool), g t p := (Fintype.prod_sum g).symm
      _ = _ := by
        refine Finset.prod_congr rfl fun t _ => ?_
        exact Fintype.sum_prod_type _
  rw [hswap]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : t.val < s.length
  · simp only [ht, ↓reduceIte, ↓reduceDIte]
    have hc := congrFun (congrFun (bellDecodeSingle_conj_bellMatrix s[t.val])
      (ab.1 t, ab.2 t)) (cd.1 t, cd.2 t)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, bellMatrix,
      Finset.sum_mul] at hc
    exact hc
  · simp only [ht, ↓reduceIte, ↓reduceDIte, Fintype.sum_prod_type, Fintype.sum_bool]
    cases ab.1 t <;> cases ab.2 t <;> cases cd.1 t <;> cases cd.2 t <;> simp

/-- Depth-2 EPR preparation circuit `(prefixBellCircuit n)ᴴ` (Eq. (13)):
parallel `H` on input qubits followed by parallel `CNOT` from input to output. -/
noncomputable def eprPrepCircuit (n : ℕ) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  (prefixBellCircuit n)ᴴ

/-- Eq. (13): `eprPrepCircuit n` is unitary and prepares the canonical maximally
entangled Choi state `|v(I_n)⟩⟨v(I_n)|` from `|0^n, 0^n⟩⟨0^n, 0^n|` in depth 2
and `2 * n` gates. -/
theorem eprPrepCircuit_prepares_identity_choi (n : ℕ) :
    eprPrepCircuit n ∈ Matrix.unitaryGroup (Reg n × Reg n) ℂ ∧
    eprPrepCircuit n *
      Matrix.of (fun (ab cd : Reg n × Reg n) =>
        if ab = (fun _ => false, fun _ => false) ∧ cd = (fun _ => false, fun _ => false)
        then (1 : ℂ) else 0) *
      (eprPrepCircuit n)ᴴ =
      choi (1 : Matrix (Reg n) (Reg n) ℂ) := by
  have hu : eprPrepCircuit n ∈ Matrix.unitaryGroup (Reg n × Reg n) ℂ := by
    simpa [eprPrepCircuit, Matrix.star_eq_conjTranspose] using
      Unitary.star_mem (prefixBellCircuit_unitary (n := n) n)
  refine ⟨hu, ?_⟩
  have hzero : prefixCompProj (n := n) (List.replicate n (0 : Fin 4)) =
      Matrix.of (fun (ab cd : Reg n × Reg n) =>
        if ab = (fun _ => false, fun _ => false) ∧ cd = (fun _ => false, fun _ => false)
        then (1 : ℂ) else 0) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [prefixCompProj, Matrix.of_apply, List.length_replicate, Fin.is_lt, ↓reduceDIte,
      List.getElem_replicate, bellBits, Prod.mk.injEq]
    by_cases h : (a = (fun _ => false) ∧ b = (fun _ => false)) ∧
        (c = (fun _ => false) ∧ d = (fun _ => false))
    · rw [ite_eq_left h]
      refine Finset.prod_eq_one fun t _ => ?_
      rw [ite_eq_left ⟨⟨congrFun h.1.1 t, congrFun h.1.2 t⟩, ⟨congrFun h.2.1 t, congrFun h.2.2 t⟩⟩]
    · rw [ite_eq_right h]
      have hex : ∃ t : Fin n, ¬ ((a t = false ∧ b t = false) ∧ (c t = false ∧ d t = false)) := by
        by_contra hall
        push Not at hall
        exact h ⟨⟨funext fun t => (hall t).1.1, funext fun t => (hall t).1.2⟩,
          ⟨funext fun t => (hall t).2.1, funext fun t => (hall t).2.2⟩⟩
      obtain ⟨t, ht⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
  have hcyl : cylinder n (List.replicate n (0 : Fin 4)) = {fun _ => 0} := by
    have hrep : List.replicate n (0 : Fin 4) = List.ofFn (fun _ : Fin n => (0 : Fin 4)) := by
      apply List.ext_getElem <;> simp
    rw [hrep, cylinder_full]
  have hpauli : pauliTest (n := n) (cylinder n (List.replicate n (0 : Fin 4))) =
      choi (1 : Matrix (Reg n) (Reg n) ℂ) := by
    rw [hcyl, pauliTest, Finset.sum_singleton]
    congr 1
    ext x y
    simp only [Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord, pauliBool, Fin.val_zero,
      ↓reduceIte, Matrix.one_apply, Fintype.prod_boole, funext_iff]
    split_ifs <;> rfl
  have hconj := prefixBellCircuit_conj_pauliTest (n := n) (List.replicate n 0) (by simp)
  rw [List.length_replicate, hzero, hpauli] at hconj
  have hU1 : (prefixBellCircuit (n := n) n)ᴴ * prefixBellCircuit n = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (prefixBellCircuit_unitary (n := n) n)
  have hU2 : prefixBellCircuit (n := n) n * (prefixBellCircuit n)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (prefixBellCircuit_unitary (n := n) n)
  calc
    eprPrepCircuit n *
        Matrix.of (fun (ab cd : Reg n × Reg n) =>
          if ab = (fun _ => false, fun _ => false) ∧ cd = (fun _ => false, fun _ => false)
          then (1 : ℂ) else 0) *
        (eprPrepCircuit n)ᴴ
      = (prefixBellCircuit n)ᴴ *
          (prefixBellCircuit n * choi (1 : Matrix (Reg n) (Reg n) ℂ) * (prefixBellCircuit n)ᴴ) *
          prefixBellCircuit n := by
        rw [← hconj, eprPrepCircuit, Matrix.conjTranspose_conjTranspose]
    _ = ((prefixBellCircuit n)ᴴ * prefixBellCircuit n) * choi (1 : Matrix (Reg n) (Reg n) ℂ) *
          ((prefixBellCircuit n)ᴴ * prefixBellCircuit n) := by
        simp only [Matrix.mul_assoc]
    _ = choi (1 : Matrix (Reg n) (Reg n) ℂ) := by
        rw [hU1, Matrix.one_mul, Matrix.mul_one]

/-- Applying `I_n ⊗ U` on the output register after `eprPrepCircuit n` prepares the
Choi state `choi U.val` from `|0^n, 0^n⟩` (used in Theorem 6.2 to obtain a depth-`D + 2`
circuit for `|v(U)⟩`). -/
noncomputable def choiPrepCircuit (U : Matrix.unitaryGroup (Reg n) ℂ) :
    Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  Matrix.of (fun ab ij => (if ab.1 = ij.1 then (1 : ℂ) else 0) * U.val ab.2 ij.2) *
    eprPrepCircuit n

/-- `choiPrepCircuit U` is unitary and prepares `choi U.val` from `|0^n, 0^n⟩⟨0^n, 0^n|`. -/
theorem choiPrepCircuit_spec (U : Matrix.unitaryGroup (Reg n) ℂ) :
    choiPrepCircuit U ∈ Matrix.unitaryGroup (Reg n × Reg n) ℂ ∧
    choiPrepCircuit U *
      Matrix.of (fun (ab cd : Reg n × Reg n) =>
        if ab = (fun _ => false, fun _ => false) ∧ cd = (fun _ => false, fun _ => false)
        then (1 : ℂ) else 0) *
      (choiPrepCircuit U)ᴴ =
      choi U.val := by
  let IU : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
    Matrix.of fun ab ij => (if ab.1 = ij.1 then (1 : ℂ) else 0) * U.val ab.2 ij.2
  have hIU : IU ∈ Matrix.unitaryGroup (Reg n × Reg n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [IU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hac : a = c
    · subst hac
      have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.property) b) d
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hu
      simp only [true_and, star_mul', ← hu]
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        simp [hxa]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp only [hac, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hxa : x = a
      · subst hxa
        simp [hac]
      · simp [hxa]
  obtain ⟨heprU, heprPrep⟩ := eprPrepCircuit_prepares_identity_choi n
  refine ⟨Submonoid.mul_mem _ hIU heprU, ?_⟩
  have hconj : IU * choi (1 : Matrix (Reg n) (Reg n) ℂ) * IUᴴ = choi U.val := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [IU, choi, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, Pi.star_apply, entries, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, one_mul]
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte, one_div, inv_pow, star_one, mul_one]
            ring
          · intro y _ hya; simp [hya]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        · intro x _ hxa
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [Ne.symm hxa]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · intro y _ hyc
        simp [hyc]
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    · intro x _ hxc
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Ne.symm hxc]
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  let zeroProj : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
    Matrix.of fun ab cd =>
      if ab = (fun _ => false, fun _ => false) ∧ cd = (fun _ => false, fun _ => false)
      then (1 : ℂ) else 0
  calc
    choiPrepCircuit U * zeroProj * (choiPrepCircuit U)ᴴ
      = IU * (eprPrepCircuit n * zeroProj * (eprPrepCircuit n)ᴴ) * IUᴴ := by
        simp only [choiPrepCircuit, IU, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = IU * choi (1 : Matrix (Reg n) (Reg n) ℂ) * IUᴴ := by rw [heprPrep]
    _ = choi U.val := hconj

end QatlibQuantumMachineLearning.Papers.UnitaryQSQ23
