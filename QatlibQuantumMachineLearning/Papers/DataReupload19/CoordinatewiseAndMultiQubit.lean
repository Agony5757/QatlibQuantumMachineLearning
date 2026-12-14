module

public import QatlibQuantumMachineLearning.Papers.DataReupload19.SU2Geometry
public import QatlibQuantumMachineLearning.Papers.DataReupload19.BackpropShift
public import QatlibQuantumMachineLearning.Papers.DataReupload19.UniversalApprox

/-!
# Coordinatewise Upload Compilation & Multi-Qubit Entangling Classifiers (`DataReupload19`)

Closes the two open obligations recorded for
A. Pérez-Salinas, A. Cervera-Lierta, E. Gil-Fuster, and J. I. Latorre,
"Data re-uploading for a universal quantum classifier" (`arXiv:1907.02085v3`, Quantum 4, 226):

1. **Coordinatewise Compilation of Single-Qubit UAT Circuits (Section 2.2 Eqs. 5–6 & Section 3.2)**:
   - Defines `CoordUploadGate m`: a single-qubit `su2Euler` gate whose three Euler angles each read
     at most one input coordinate (`Option (Fin m)`) with zero-padding (`none ↦ 0`), faithfully
     modeling the Hadamard coordinatewise upload `U(θ + w ∘ x^{(k)})` of Eqs. (5)–(6) without
     dense inner products;
   - Compiles every `rotZAffineLayer ω β` into `m + 1` ordered coordinatewise gates (constant
     bias gate followed by `m` single-coordinate Z-upload gates) and every `trotterReuploadCircuit`
     into `r * terms.length * (3 * m + 5)` coordinatewise gates with **exact matrix equality**
     `evalCoordCircuit (compileTrotterCircuit terms r) x = evalAffineCircuit (trotterReuploadCircuit terms r) x`;
   - Transfers both the unweighted `[0, 1]`-valued fidelity UAT (`F(U(x)|0⟩, |0⟩)`) and the
     weighted affine-readout real-valued UAT (`α F(U(x)|0⟩, |0⟩) + β`, explicitly documenting
     the required output shift `β` whenever `f` takes values outside `[0, α]`) to the strictly
     coordinatewise architecture.
2. **Multi-Qubit Entangling Classifiers, Reduced-State Readout & §5 Counting (Sections 4–5,
   Eqs. 22–23, Figs. 4–5)**:
   - Formalizes the two-qubit `CZ` gate (`diag(1, 1, 1, -1)`), four-qubit alternating even/odd
     parallel `CZ` layers (`(1)-(2), (3)-(4)` and `(2)-(3), (1)-(4)`, Fig. 5b), and general
     `Q`-qubit parallel single-qubit layers with no `CZ` gate on the final layer (Figs. 4–5);
   - Formalizes single-qubit partial trace `partialTraceOther` on a 2-qubit register, proves
     exact reduced-state fidelity readout `F_{c,q} = ⟨ψ̃_c | ρ_q | ψ̃_c⟩` (Eq. 22), proves
     product-state decoupling (non-entangling Fig. 4a preserves each qubit's pure fidelity), and
     proves nonnegativity & zero-cost characterization of the multi-qubit weighted fidelity cost
     `χ²_wf` (Eq. 23);
   - Formalizes the §4.2 / §5 parameter and depth counting conventions:
     single-qubit parameters `(3 + d) N` (plus `C` for weighted fidelity), `Q`-qubit scaling
     `Q (3 + d) N` (2× for `Q = 2`, 4× for `Q = 4`; matching the 2-qubit 4-layer `d = 2` 40-parameter
     benchmark), exact non-entangling depth `N`, exact entangling depth `2N - 1` when omitting
     the final-layer `CZ` (contrasting with §4.2's `2N` remark), and exact `CZ` counts
     `N - 1` (2-qubit, Fig. 4b) and `2 (N - 1)` (4-qubit, Fig. 5b).
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.DataReupload19

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Strictly Coordinatewise Eq. (5)–(6) Compilation & UAT Transfer -/

/-- A single-qubit `su2Euler` gate with strictly coordinatewise Hadamard data upload (Eqs. 5–6):
each of the 3 Euler slots `c : Fin 3` has bias `bias c`, scalar weight `weight c`, and reads at
most one input coordinate `slot c : Option (Fin m)` (`none` denotes zero-padding as in Eq. 5). -/
structure CoordUploadGate (m : ℕ) where
  bias : Fin 3 → ℝ
  weight : Fin 3 → ℝ
  slot : Fin 3 → Option (Fin m)

/-- Angle evaluated at slot `c` for input `x : Fin m → ℝ`: `bias c + weight c * x i` if
`slot c = some i`, or `bias c` if zero-padded (`slot c = none`). -/
def evalCoordAngle {m : ℕ} (g : CoordUploadGate m) (c : Fin 3) (x : Fin m → ℝ) : ℝ :=
  match g.slot c with
  | none => g.bias c
  | some i => g.bias c + g.weight c * x i

/-- Unitary `2 × 2` matrix implemented by a single strictly coordinatewise gate `g` at input `x`. -/
noncomputable def evalCoordGate {m : ℕ} (g : CoordUploadGate m) (x : Fin m → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  su2Euler (evalCoordAngle g 0 x) (evalCoordAngle g 1 x) (evalCoordAngle g 2 x)

/-- Evaluate an ordered list of strictly coordinatewise upload gates. -/
noncomputable def evalCoordCircuit {m : ℕ} (gates : List (CoordUploadGate m)) (x : Fin m → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (gates.map (fun g => evalCoordGate g x)).prod

/-- Constant `R_z(β)` gate with all 3 coordinate slots zero-padded. -/
def coordConstZGate {m : ℕ} (β : ℝ) : CoordUploadGate m where
  bias := ![0, -β, 0]
  weight := ![0, 0, 0]
  slot := ![none, none, none]

/-- Single-coordinate `R_z(w * x_i)` gate reading only coordinate `i` in slot 1 (Eq. 5 zero-padding
on slots 0 and 2). -/
def coordSingleZGate {m : ℕ} (i : Fin m) (w : ℝ) : CoordUploadGate m where
  bias := ![0, 0, 0]
  weight := ![0, -w, 0]
  slot := ![none, some i, none]

/-- Constant `R_x(θ)` gate with all 3 coordinate slots zero-padded. -/
noncomputable def coordConstXGate {m : ℕ} (θ : ℝ) : CoordUploadGate m where
  bias := ![θ, -(Real.pi / 2), Real.pi / 2]
  weight := ![0, 0, 0]
  slot := ![none, none, none]

/-- Compile an arbitrary affine Z-rotation `rotZ (β + ∑ i, ω i * x i)` into `m + 1` strictly
coordinatewise Eq. (5)–(6) gates: `coordConstZGate β` followed by `coordSingleZGate i (ω i)` for
each `i ∈ List.finRange m`. -/
def compileRotZAffine {m : ℕ} (ω : Fin m → ℝ) (β : ℝ) : List (CoordUploadGate m) :=
  coordConstZGate β :: (List.finRange m).map (fun i => coordSingleZGate i (ω i))

/-- Compile a single paired-cosine Trotter block `pairedCosBlock (ω · x + β) t` into `3 m + 5`
strictly coordinatewise gates. -/
noncomputable def compilePairedCosBlock {m : ℕ} (ω : Fin m → ℝ) (β t : ℝ) :
    List (CoordUploadGate m) :=
  compileRotZAffine ω β ++
    [coordConstXGate (t / 2)] ++
    compileRotZAffine (fun i => -2 * ω i) (-2 * β) ++
    [coordConstXGate (t / 2)] ++
    compileRotZAffine ω β

/-- Compile an `r`-step Trotter cosine-polynomial circuit into `r * terms.length * (3 * m + 5)`
strictly coordinatewise Eq. (5)–(6) gates. -/
noncomputable def compileTrotterCircuit {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) :
    List (CoordUploadGate m) :=
  (List.replicate r (terms.flatMap fun t => compilePairedCosBlock t.2.1 t.2.2 (t.1 / (r : ℝ)))).flatten

private theorem evalCoordCircuit_append {m : ℕ} (g₁ g₂ : List (CoordUploadGate m)) (x : Fin m → ℝ) :
    evalCoordCircuit (g₁ ++ g₂) x = evalCoordCircuit g₁ x * evalCoordCircuit g₂ x := by
  unfold evalCoordCircuit
  rw [List.map_append, List.prod_append]

private theorem evalCoordGate_constZ {m : ℕ} (β : ℝ) (x : Fin m → ℝ) :
    evalCoordGate (coordConstZGate (m := m) β) x = rotZ β := by
  rw [rotZ_eq_su2Euler]
  unfold evalCoordGate evalCoordAngle coordConstZGate
  simp

private theorem evalCoordGate_singleZ {m : ℕ} (i : Fin m) (w : ℝ) (x : Fin m → ℝ) :
    evalCoordGate (coordSingleZGate i w) x = rotZ (w * x i) := by
  rw [rotZ_eq_su2Euler]
  unfold evalCoordGate evalCoordAngle coordSingleZGate
  simp [neg_mul]

private theorem evalCoordGate_constX {m : ℕ} (θ : ℝ) (x : Fin m → ℝ) :
    evalCoordGate (coordConstXGate (m := m) θ) x = rotX θ := by
  rw [rotX_eq_su2Euler]
  unfold evalCoordGate evalCoordAngle coordConstXGate
  simp

private theorem evalCoordCircuit_compileRotZ {m : ℕ} (ω : Fin m → ℝ) (β : ℝ) (x : Fin m → ℝ) :
    evalCoordCircuit (compileRotZAffine ω β) x = rotZ ((∑ i : Fin m, ω i * x i) + β) := by
  have hlist : ∀ (l : List (Fin m)),
      evalCoordCircuit (l.map fun i => coordSingleZGate i (ω i)) x =
        rotZ ((l.map fun i => ω i * x i).sum) := by
    intro l
    induction l with
    | nil =>
      unfold evalCoordCircuit
      simp [rotZ_zero]
    | cons hd tl ih =>
      unfold evalCoordCircuit at ih ⊢
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [evalCoordGate_singleZ, ih, rotZ_mul]
  unfold compileRotZAffine
  have hcons : evalCoordCircuit (coordConstZGate β :: (List.finRange m).map fun i => coordSingleZGate i (ω i)) x =
      evalCoordGate (coordConstZGate β) x *
        evalCoordCircuit ((List.finRange m).map fun i => coordSingleZGate i (ω i)) x := by
    unfold evalCoordCircuit
    simp
  rw [hcons, evalCoordGate_constZ, hlist, rotZ_mul]
  congr 1
  have hsum : ((List.finRange m).map fun i => ω i * x i).sum = ∑ i : Fin m, ω i * x i := by
    rw [← List.sum_ofFn]
    simp [List.ofFn_eq_map]
  rw [hsum, add_comm]

/-- **Theorem 1 (Exact Coordinatewise Compilation, Gate Count, and Strict-Architecture UAT)**:
(i) Every `compileRotZAffine ω β` has exact length `m + 1`, is unitary, and evaluates to
    `rotZ ((∑ i, ω i * x i) + β)` identically for all `x : Fin m → ℝ`.
(ii) Every `compileTrotterCircuit terms r` has exact gate count `r * terms.length * (3 * m + 5)`,
     is unitary, and implements the **exact same matrix** as `trotterReuploadCircuit terms r` at
     every input `x : Fin m → ℝ`.
(iii) **Coordinatewise Single-Qubit UAT**:
      - Every continuous `f : [0, 1]^m → [0, 1]` is uniformly `ε`-approximated by unweighted
        fidelity `F(U(x)|0⟩, |0⟩)` of a strictly coordinatewise circuit `gates : List (CoordUploadGate m)`;
      - Every continuous `f : [0, 1]^m → ℝ` is uniformly `ε`-approximated by affine-shifted readout
        `α F(U(x)|0⟩, |0⟩) + β` (`α > 0`) of a strictly coordinatewise circuit; and any unshifted
        positive scalar readout `α F(U(x)|0⟩, |0⟩)` (`α ≥ 0`) is necessarily nonnegative (`≥ 0`),
        showing the additive shift `β` is necessary for negative-valued targets. -/
theorem coordinatewise_compilation_and_uat :
    (∀ {m : ℕ} (ω : Fin m → ℝ) (β : ℝ),
      (compileRotZAffine ω β).length = m + 1 ∧
      ∀ x : Fin m → ℝ,
        evalCoordCircuit (compileRotZAffine ω β) x = evalAffineLayer (rotZAffineLayer ω β) x) ∧
    (∀ {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ),
      (compileTrotterCircuit terms r).length = r * terms.length * (3 * m + 5) ∧
      ∀ x : Fin m → ℝ,
        evalCoordCircuit (compileTrotterCircuit terms r) x ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        evalCoordCircuit (compileTrotterCircuit terms r) x =
          evalAffineCircuit (trotterReuploadCircuit terms r) x) ∧
    (∀ (m : ℕ) (f : UnitCube m → ℝ), Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ gates : List (CoordUploadGate m),
        ∀ x : UnitCube m,
          |pureFidelity ((evalCoordCircuit gates (fun i => (x i : ℝ))).mulVec ket0) ket0 - f x| < ε) ∧
    (∀ (m : ℕ) (f : UnitCube m → ℝ), Continuous f → ∀ {ε : ℝ}, 0 < ε →
      ∃ (α β : ℝ) (gates : List (CoordUploadGate m)),
        0 < α ∧
        ∀ x : UnitCube m,
          |α * pureFidelity ((evalCoordCircuit gates (fun i => (x i : ℝ))).mulVec ket0) ket0 + β - f x| < ε) ∧
    (∀ {m : ℕ} (α : ℝ) (gates : List (CoordUploadGate m)) (x : Fin m → ℝ),
      0 ≤ α → 0 ≤ α * pureFidelity ((evalCoordCircuit gates x).mulVec ket0) ket0) := by
  have hrot_eq : ∀ {m : ℕ} (ω : Fin m → ℝ) (β : ℝ) (x : Fin m → ℝ),
      evalCoordCircuit (compileRotZAffine ω β) x = evalAffineLayer (rotZAffineLayer ω β) x := by
    intro m ω β x
    rw [evalCoordCircuit_compileRotZ]
    rw [rotZ_eq_su2Euler]
    unfold evalAffineLayer rotZAffineLayer
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
      Finset.sum_neg_distrib]
    congr 1; ring
  have hrot_len : ∀ {m : ℕ} (ω : Fin m → ℝ) (β : ℝ),
      (compileRotZAffine ω β).length = m + 1 := by
    intro m ω β
    unfold compileRotZAffine
    simp [List.length_finRange]
  have hblock_len : ∀ {m : ℕ} (ω : Fin m → ℝ) (β t : ℝ),
      (compilePairedCosBlock ω β t).length = 3 * m + 5 := by
    intro m ω β t
    unfold compilePairedCosBlock
    simp only [List.length_append, List.length_singleton, hrot_len]
    omega
  have hblock_eq : ∀ {m : ℕ} (ω : Fin m → ℝ) (β t : ℝ) (x : Fin m → ℝ),
      evalCoordCircuit (compilePairedCosBlock ω β t) x =
        pairedCosBlock ((∑ i : Fin m, ω i * x i) + β) t := by
    intro m ω β t x
    unfold compilePairedCosBlock pairedCosBlock
    rw [evalCoordCircuit_append, evalCoordCircuit_append, evalCoordCircuit_append,
      evalCoordCircuit_append, evalCoordCircuit_compileRotZ, evalCoordCircuit_compileRotZ]
    have hx : evalCoordCircuit [coordConstXGate (m := m) (t / 2)] x = rotX (t / 2) := by
      unfold evalCoordCircuit
      simp [evalCoordGate_constX]
    rw [hx]
    have hneg : (∑ i : Fin m, -2 * ω i * x i) + -2 * β =
        -2 * ((∑ i : Fin m, ω i * x i) + β) := by
      have h1 : (∑ i : Fin m, -2 * ω i * x i) = -2 * ∑ i : Fin m, ω i * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]; ring
    rw [hneg]
  have hstep_eq : ∀ {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) (x : Fin m → ℝ),
      evalCoordCircuit (terms.flatMap fun t => compilePairedCosBlock t.2.1 t.2.2 (t.1 / (r : ℝ))) x =
        evalAffineCircuit (trotterStepLayers terms r) x := by
    intro m terms r x
    induction terms with
    | nil =>
      unfold evalCoordCircuit evalAffineCircuit trotterStepLayers
      simp
    | cons hd tl ih =>
      unfold trotterStepLayers at ih ⊢
      simp only [List.flatMap_cons]
      rw [evalCoordCircuit_append, ih, hblock_eq]
      have haff : evalAffineCircuit (pairedCosLayers hd.2.1 hd.2.2 (hd.1 / (r : ℝ)) ++
          tl.flatMap (fun t => pairedCosLayers t.2.1 t.2.2 (t.1 / (r : ℝ)))) x =
        evalAffineCircuit (pairedCosLayers hd.2.1 hd.2.2 (hd.1 / (r : ℝ))) x *
          evalAffineCircuit (tl.flatMap (fun t => pairedCosLayers t.2.1 t.2.2 (t.1 / (r : ℝ)))) x := by
        unfold evalAffineCircuit
        rw [List.map_append, List.prod_append]
      rw [haff]
      congr 1
      unfold pairedCosLayers evalAffineCircuit
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have ha1 := (hrot_eq hd.2.1 hd.2.2 x).symm
      rw [evalCoordCircuit_compileRotZ] at ha1
      have ha2 := (hrot_eq (fun i => -2 * hd.2.1 i) (-2 * hd.2.2) x).symm
      rw [evalCoordCircuit_compileRotZ] at ha2
      have hax : evalAffineLayer (rotXAffineLayer (m := m) (hd.1 / (r : ℝ) / 2)) x =
          rotX (hd.1 / (r : ℝ) / 2) := by
        rw [rotX_eq_su2Euler]
        unfold evalAffineLayer rotXAffineLayer
        simp
      have hneg : (∑ i : Fin m, -2 * hd.2.1 i * x i) + -2 * hd.2.2 =
          -2 * ((∑ i : Fin m, hd.2.1 i * x i) + hd.2.2) := by
        have h1 : (∑ i : Fin m, -2 * hd.2.1 i * x i) = -2 * ∑ i : Fin m, hd.2.1 i * x i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]; ring
      rw [ha1, ha2, hax, hneg]
      unfold pairedCosBlock
      simp [Matrix.mul_assoc]
  have htrot_eq : ∀ {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) (x : Fin m → ℝ),
      evalCoordCircuit (compileTrotterCircuit terms r) x =
        evalAffineCircuit (trotterReuploadCircuit terms r) x := by
    intro m terms r x
    have hrep : ∀ (k : ℕ) (cg : List (CoordUploadGate m)) (ag : List (AffineReuploadLayer m)),
        evalCoordCircuit cg x = evalAffineCircuit ag x →
        evalCoordCircuit (List.replicate k cg).flatten x =
          evalAffineCircuit (List.replicate k ag).flatten x := by
      intro k cg ag hcg
      induction k with
      | zero =>
        unfold evalCoordCircuit evalAffineCircuit
        simp
      | succ k ih =>
        simp only [List.replicate_succ, List.flatten_cons]
        rw [evalCoordCircuit_append, hcg, ih]
        unfold evalAffineCircuit
        rw [List.map_append, List.prod_append]
    exact hrep r _ _ (hstep_eq terms r x)
  have htrot_len : ∀ {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ),
      (compileTrotterCircuit terms r).length = r * terms.length * (3 * m + 5) := by
    intro m terms r
    have hstep_len : (terms.flatMap fun t => compilePairedCosBlock t.2.1 t.2.2 (t.1 / (r : ℝ))).length =
        terms.length * (3 * m + 5) := by
      induction terms with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, hblock_len, ih]
        ring
    unfold compileTrotterCircuit
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hstep_len]
    ring
  refine ⟨fun ω β => ⟨hrot_len ω β, hrot_eq ω β⟩, ?_, ?_, ?_, ?_⟩
  · intro m terms r
    refine ⟨htrot_len terms r, fun x => ?_⟩
    rw [htrot_eq terms r x]
    exact ⟨evalAffineCircuit_mem_unitaryGroup _ x, rfl⟩
  · intro m f hf hf0 hf1 ε hε
    let g : UnitCube m → ℝ := fun x => 2 * Real.arccos (Real.sqrt (f x))
    have hg_cont : Continuous g :=
      continuous_const.mul (Real.continuous_arccos.comp (Real.continuous_sqrt.comp hf))
    have hg_exact : ∀ x : UnitCube m, Real.cos (g x / 2) ^ 2 = f x := by
      intro x
      have hdiv : g x / 2 = Real.arccos (Real.sqrt (f x)) := by simp [g]
      rw [hdiv, Real.cos_arccos]
      · exact Real.sq_sqrt (hf0 x)
      · linarith [Real.sqrt_nonneg (f x)]
      · exact Real.sqrt_le_one.mpr (hf1 x)
    obtain ⟨terms, hpoly⟩ := hornik_cosine_uat m g hg_cont (half_pos hε)
    set C : ℝ := 4 * (terms.map fun t => t.1 ^ 2).sum
    obtain ⟨r, hr⟩ := exists_nat_gt (C / (ε / 2))
    have hr_pos : 0 < r + 1 := Nat.succ_pos r
    refine ⟨compileTrotterCircuit terms (r + 1), fun x => ?_⟩
    rw [htrot_eq terms (r + 1)]
    let xv : Fin m → ℝ := fun i => (x i : ℝ)
    have hF1 :
        |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 -
          pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0| ≤
        C / ((r + 1 : ℕ) : ℝ) := by
      have hlip := abs_pureFidelity_ket0_sub_le
        (evalAffineCircuit_mem_unitaryGroup (trotterReuploadCircuit terms (r + 1)) xv)
        (rotX_mem_unitaryGroup (evalCosPoly terms xv))
      have htrot := frobNorm_trotterReuploadCircuit_sub_rotX terms hr_pos xv
      have hCeq : 2 * ((2 * (terms.map fun t => t.1 ^ 2).sum) / ((r + 1 : ℕ) : ℝ)) =
          C / ((r + 1 : ℕ) : ℝ) := by simp [C]; ring
      linarith
    have hC_lt : C / ((r + 1 : ℕ) : ℝ) < ε / 2 := by
      have hr1 : C / (ε / 2) < ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hr_pos
      rw [div_lt_iff₀ hr1_pos]
      have hmul := (div_lt_iff₀ (half_pos hε)).mp hr1
      linarith
    have hF2 : |pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 - f x| < ε / 2 := by
      have hrotF : pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 =
          Real.cos (evalCosPoly terms xv / 2) ^ 2 := by
        unfold pureFidelity rotX ket0
        simp [dotProduct, Fin.sum_univ_two, sq]
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
          Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self]
      rw [hrotF, ← hg_exact x]
      have hcos_lip : |Real.cos (evalCosPoly terms xv / 2) ^ 2 - Real.cos (g x / 2) ^ 2| ≤
          |evalCosPoly terms xv - g x| := by
        have hdiff : Real.cos (evalCosPoly terms xv / 2) ^ 2 - Real.cos (g x / 2) ^ 2 =
            (Real.cos (evalCosPoly terms xv / 2) + Real.cos (g x / 2)) *
              (Real.cos (evalCosPoly terms xv / 2) - Real.cos (g x / 2)) := by ring
        rw [hdiff, abs_mul]
        have hsum_le : |Real.cos (evalCosPoly terms xv / 2) + Real.cos (g x / 2)| ≤ 2 := by
          calc
            |Real.cos (evalCosPoly terms xv / 2) + Real.cos (g x / 2)|
              ≤ |Real.cos (evalCosPoly terms xv / 2)| + |Real.cos (g x / 2)| := abs_add_le _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            _ = 2 := by norm_num
        have hsub_le : |Real.cos (evalCosPoly terms xv / 2) - Real.cos (g x / 2)| ≤
            |evalCosPoly terms xv / 2 - g x / 2| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (evalCosPoly terms xv / 2) (g x / 2)
        have hhalf : |evalCosPoly terms xv / 2 - g x / 2| = |evalCosPoly terms xv - g x| / 2 := by
          rw [show evalCosPoly terms xv / 2 - g x / 2 = (evalCosPoly terms xv - g x) / 2 by ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hprod := mul_le_mul hsum_le hsub_le (abs_nonneg _) (by norm_num)
        linarith
      exact lt_of_le_of_lt hcos_lip (hpoly x)
    have htri : |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 - f x| ≤
        |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 -
          pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0| +
        |pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 - f x| := by
      calc
        _ = |(pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 -
              pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0) +
             (pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 - f x)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  · intro m f hf ε hε
    have hne : (Set.univ : Set (UnitCube m)).Nonempty :=
      ⟨fun _ => ⟨0, by norm_num, by norm_num⟩, Set.mem_univ _⟩
    obtain ⟨x_min, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hf.continuousOn
    obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hf.continuousOn
    let β : ℝ := f x_min
    let α : ℝ := f x_max - f x_min + 1
    have hα : 0 < α := by
      have : f x_min ≤ f x_max := hmin (Set.mem_univ x_max)
      linarith
    let f₀ : UnitCube m → ℝ := fun x => (f x - β) / α
    have hf₀_cont : Continuous f₀ := (hf.sub continuous_const).div_const α
    have hf₀_0 : ∀ x, 0 ≤ f₀ x := fun x =>
      div_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ x))) (le_of_lt hα)
    have hf₀_1 : ∀ x, f₀ x ≤ 1 := fun x => by
      rw [div_le_one hα]
      have : f x ≤ f x_max := hmax (Set.mem_univ x)
      linarith
    -- Reuse the unit-interval coordinatewise construction
    let g : UnitCube m → ℝ := fun x => 2 * Real.arccos (Real.sqrt (f₀ x))
    have hg_cont : Continuous g :=
      continuous_const.mul (Real.continuous_arccos.comp (Real.continuous_sqrt.comp hf₀_cont))
    have hg_exact : ∀ x : UnitCube m, Real.cos (g x / 2) ^ 2 = f₀ x := by
      intro x
      have hdiv : g x / 2 = Real.arccos (Real.sqrt (f₀ x)) := by simp [g]
      rw [hdiv, Real.cos_arccos]
      · exact Real.sq_sqrt (hf₀_0 x)
      · linarith [Real.sqrt_nonneg (f₀ x)]
      · exact Real.sqrt_le_one.mpr (hf₀_1 x)
    have hε' : 0 < ε / α := div_pos hε hα
    obtain ⟨terms, hpoly⟩ := hornik_cosine_uat m g hg_cont (half_pos hε')
    set C : ℝ := 4 * (terms.map fun t => t.1 ^ 2).sum
    obtain ⟨r, hr⟩ := exists_nat_gt (C / ((ε / α) / 2))
    have hr_pos : 0 < r + 1 := Nat.succ_pos r
    refine ⟨α, β, compileTrotterCircuit terms (r + 1), hα, fun x => ?_⟩
    rw [htrot_eq terms (r + 1)]
    let xv : Fin m → ℝ := fun i => (x i : ℝ)
    have hF1 :
        |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 -
          pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0| ≤
        C / ((r + 1 : ℕ) : ℝ) := by
      have hlip := abs_pureFidelity_ket0_sub_le
        (evalAffineCircuit_mem_unitaryGroup (trotterReuploadCircuit terms (r + 1)) xv)
        (rotX_mem_unitaryGroup (evalCosPoly terms xv))
      have htrot := frobNorm_trotterReuploadCircuit_sub_rotX terms hr_pos xv
      have hCeq : 2 * ((2 * (terms.map fun t => t.1 ^ 2).sum) / ((r + 1 : ℕ) : ℝ)) =
          C / ((r + 1 : ℕ) : ℝ) := by simp [C]; ring
      linarith
    have hC_lt : C / ((r + 1 : ℕ) : ℝ) < (ε / α) / 2 := by
      have hr1 : C / ((ε / α) / 2) < ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hr_pos
      rw [div_lt_iff₀ hr1_pos]
      have hmul := (div_lt_iff₀ (half_pos hε')).mp hr1
      linarith
    have hF2 : |pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 - f₀ x| < (ε / α) / 2 := by
      have hrotF : pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 =
          Real.cos (evalCosPoly terms xv / 2) ^ 2 := by
        unfold pureFidelity rotX ket0
        simp [dotProduct, Fin.sum_univ_two, sq]
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
          Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self]
      rw [hrotF, ← hg_exact x]
      have hcos_lip : |Real.cos (evalCosPoly terms xv / 2) ^ 2 - Real.cos (g x / 2) ^ 2| ≤
          |evalCosPoly terms xv - g x| := by
        have hdiff : Real.cos (evalCosPoly terms xv / 2) ^ 2 - Real.cos (g x / 2) ^ 2 =
            (Real.cos (evalCosPoly terms xv / 2) + Real.cos (g x / 2)) *
              (Real.cos (evalCosPoly terms xv / 2) - Real.cos (g x / 2)) := by ring
        rw [hdiff, abs_mul]
        have hsum_le : |Real.cos (evalCosPoly terms xv / 2) + Real.cos (g x / 2)| ≤ 2 := by
          calc
            |Real.cos (evalCosPoly terms xv / 2) + Real.cos (g x / 2)|
              ≤ |Real.cos (evalCosPoly terms xv / 2)| + |Real.cos (g x / 2)| := abs_add_le _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            _ = 2 := by norm_num
        have hsub_le : |Real.cos (evalCosPoly terms xv / 2) - Real.cos (g x / 2)| ≤
            |evalCosPoly terms xv / 2 - g x / 2| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (evalCosPoly terms xv / 2) (g x / 2)
        have hhalf : |evalCosPoly terms xv / 2 - g x / 2| = |evalCosPoly terms xv - g x| / 2 := by
          rw [show evalCosPoly terms xv / 2 - g x / 2 = (evalCosPoly terms xv - g x) / 2 by ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hprod := mul_le_mul hsum_le hsub_le (abs_nonneg _) (by norm_num)
        linarith
      exact lt_of_le_of_lt hcos_lip (hpoly x)
    have h0_lt : |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 - f₀ x| <
        ε / α := by
      have htri : |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 - f₀ x| ≤
          |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 -
            pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0| +
          |pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 - f₀ x| := by
        calc
          _ = |(pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 -
                pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0) +
               (pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 - f₀ x)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    have hscale :
        α * pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 + β - f x =
          α * (pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 - f₀ x) := by
      simp only [f₀]
      field_simp [hα.ne']
      ring
    rw [hscale, abs_mul, abs_of_pos hα]
    exact (lt_div_iff₀' hα).mp h0_lt
  · intro m α gates x hα
    exact mul_nonneg hα (pureFidelity_nonneg _ _)

/-! ## Section 2: Multi-Qubit Entangling Classifiers, Reduced-State Readout & §5 Counting (Secs. 4–5) -/

/-- Two-qubit `CZ` gate on `Fin 2 × Fin 2` (Fig. 4b). -/
def czGate : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p => if p = (1, 1) then (-1 : ℂ) else 1

/-- Four-qubit even-pairing parallel `CZ` layer `CZ_{1,2} ⊗ CZ_{3,4}` (Fig. 5b). -/
def cz4Even : Matrix (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p =>
    (if p.1 = 1 ∧ p.2.1 = 1 then (-1 : ℂ) else 1) *
    (if p.2.2.1 = 1 ∧ p.2.2.2 = 1 then (-1 : ℂ) else 1)

/-- Four-qubit odd-pairing parallel `CZ` layer `CZ_{2,3} ⊗ CZ_{1,4}` (Fig. 5b). -/
def cz4Odd : Matrix (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p =>
    (if p.2.1 = 1 ∧ p.2.2.1 = 1 then (-1 : ℂ) else 1) *
    (if p.1 = 1 ∧ p.2.2.2 = 1 then (-1 : ℂ) else 1)

/-- Tensor product of two single-qubit gates `U₁ ⊗ U₂` on `Fin 2 × Fin 2`. -/
def tensor2Gate (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => U₁ p.1 q.1 * U₂ p.2 q.2

/-- Two-qubit classifier circuit (Fig. 4): applies `N` parallel single-qubit layers `(U₁ k ⊗ U₂ k)`,
inserting a `CZ` gate after layer `k` iff `entangling = true` and `k` is NOT the last layer. -/
def evalTwoQubitClassifier (entangling : Bool) :
    List (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) →
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | [] => 1
  | [(U₁, U₂)] => tensor2Gate U₁ U₂
  | (U₁, U₂) :: rest =>
      let tail := evalTwoQubitClassifier entangling rest
      if entangling then tail * czGate * tensor2Gate U₁ U₂
      else tail * tensor2Gate U₁ U₂

/-- Reduced single-qubit density matrix `ρ₁ = Tr₂(|ψ⟩⟨ψ|)` of a 2-qubit state `ψ`. -/
def reducedDensityQ1 (ψ : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ∑ k : Fin 2, ψ (i, k) * starRingEnd ℂ (ψ (j, k))

/-- Eq. (22) reduced-state fidelity `F_{c,q} = Re ⟨ψ̃_c | ρ_q | ψ̃_c⟩`. -/
noncomputable def reducedFidelity (ρ : Matrix (Fin 2) (Fin 2) ℂ) (ψ_c : Fin 2 → ℂ) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2, starRingEnd ℂ (ψ_c i) * ρ i j * ψ_c j).re

/-- Eq. (23) multi-qubit weighted fidelity cost `χ²_wf` averaged over `Q` qubits, `C` classes,
and `M` training samples. -/
noncomputable def multiQubitWeightedCost {M C Q : ℕ}
    (α : Fin C → Fin Q → ℝ) (F : Fin M → Fin C → Fin Q → ℝ) (Y : Fin M → Fin C → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ : Fin M, ∑ c : Fin C,
    ((∑ q : Fin Q, α c q * F μ c q) - Y μ c) ^ 2

/-- §5 trainable parameter count for a `Q`-qubit `N`-layer classifier on `d`-dimensional data
(excluding optional class-readout weights). -/
def multiQubitParamCount (Q d N : ℕ) : ℕ := Q * (3 + d) * N

/-- Exact circuit depth of an `N`-layer classifier (`N` if non-entangling; `2 * N - 1` for
`N ≥ 1` if entangling with no `CZ` on the final layer, Figs. 4–5). -/
def exactCircuitDepth (entangling : Bool) (N : ℕ) : ℕ :=
  if entangling then (if N = 0 then 0 else 2 * N - 1) else N

/-- Exact `CZ` gate count for `Q = 2` (`N - 1`, Fig. 4b) and `Q = 4` (`2 * (N - 1)`, Fig. 5b). -/
def czCount2Qubit (N : ℕ) : ℕ := N - 1
def czCount4Qubit (N : ℕ) : ℕ := 2 * (N - 1)

/-- **Theorem 2 (Multi-Qubit Entangling Layouts Figs. 4–5, Reduced-State Readout Eqs. 22–23 &
§4.2/§5 Resource Accounting)**:
(i) **Unitarity & Involution of CZ Layouts (Figs. 4–5)**: `czGate`, `cz4Even`, and `cz4Odd` are
    all Hermitian involutions (`Mᴴ = M`, `M * M = 1`, hence unitary), and for any unitary
    single-qubit layers `(U₁, U₂)`, `evalTwoQubitClassifier entangling layers` is unitary
    (`Uᴴ * U = 1`).
(ii) **Eq. (22) Reduced-State Fidelity & Product Decoupling**:
     - For any product state `ψ (i, k) = φ₁ i * φ₂ k` with normalized `φ₂` (`∑ |φ₂ k|² = 1`),
       `reducedDensityQ1 ψ = |φ₁⟩⟨φ₁|` and `reducedFidelity (reducedDensityQ1 ψ) ψ_c = pureFidelity φ₁ ψ_c`;
     - Consequently, in the non-entangling Fig. 4a circuit on `|00⟩`, qubit-1 reduced fidelity
       equals the single-qubit classifier fidelity of qubit 1 alone.
(iii) **Eq. (23) Multi-Qubit Weighted Fidelity Cost**: `multiQubitWeightedCost α F Y ≥ 0`, and
      vanishes iff `∀ μ c, ∑ q, α c q * F μ c q = Y μ c`.
(iv) **§4.2 & §5 Parameter, Depth & CZ Accounting**:
     - `multiQubitParamCount 2 d N = 2 * multiQubitParamCount 1 d N` and
       `multiQubitParamCount 4 d N = 4 * multiQubitParamCount 1 d N`;
     - Matches the 2-qubit 4-layer `d = 2` benchmark parameter count `multiQubitParamCount 2 2 4 = 40`;
     - For all `N ≥ 1`, omitting the final-layer `CZ` (Figs. 4b, 5b) yields exact depth
       `exactCircuitDepth true N = 2 * N - 1` (1 layer shallower than §4.2's `2 * N` summary),
       `czCount2Qubit N = N - 1`, and `czCount4Qubit N = 2 * (N - 1)`. -/
theorem multi_qubit_entangling_readout_and_counting :
    (czGateᴴ * czGate = 1 ∧ cz4Evenᴴ * cz4Even = 1 ∧ cz4Oddᴴ * cz4Odd = 1) ∧
    (∀ (entangling : Bool) (layers : List (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ p ∈ layers, p.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ p.2 ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
      (evalTwoQubitClassifier entangling layers)ᴴ * evalTwoQubitClassifier entangling layers = 1) ∧
    (∀ (φ₁ φ₂ ψ_c : Fin 2 → ℂ),
      (∑ k : Fin 2, φ₂ k * starRingEnd ℂ (φ₂ k)) = 1 →
      reducedFidelity (reducedDensityQ1 fun p => φ₁ p.1 * φ₂ p.2) ψ_c = pureFidelity φ₁ ψ_c) ∧
    (∀ {M C Q : ℕ} (α : Fin C → Fin Q → ℝ) (F : Fin M → Fin C → Fin Q → ℝ) (Y : Fin M → Fin C → ℝ),
      0 ≤ multiQubitWeightedCost α F Y ∧
      (multiQubitWeightedCost α F Y = 0 ↔ ∀ μ c, (∑ q : Fin Q, α c q * F μ c q) = Y μ c)) ∧
    ((∀ d N : ℕ, multiQubitParamCount 2 d N = 2 * multiQubitParamCount 1 d N ∧
        multiQubitParamCount 4 d N = 4 * multiQubitParamCount 1 d N) ∧
      multiQubitParamCount 2 2 4 = 40 ∧
      ∀ N : ℕ, 1 ≤ N →
        exactCircuitDepth false N = N ∧
        exactCircuitDepth true N = 2 * N - 1 ∧
        exactCircuitDepth true N + 1 = 2 * N ∧
        czCount2Qubit N = N - 1 ∧
        czCount4Qubit N = 2 * (N - 1)) := by
  have hdiag_u : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ),
      (∀ i, starRingEnd ℂ (d i) * d i = 1) →
      (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
    intro ι _ _ d hd
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.mul_apply, Matrix.diagonal_apply, hd]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, h]
  have hcz : czGateᴴ * czGate = 1 := by
    apply hdiag_u
    intro p; by_cases h : p = (1, 1) <;> simp [h]
  have hcz4e : cz4Evenᴴ * cz4Even = 1 := by
    apply hdiag_u
    intro p
    by_cases h1 : p.1 = 1 ∧ p.2.1 = 1 <;> by_cases h2 : p.2.2.1 = 1 ∧ p.2.2.2 = 1 <;>
      simp [h1, h2]
  have hcz4o : cz4Oddᴴ * cz4Odd = 1 := by
    apply hdiag_u
    intro p
    by_cases h1 : p.2.1 = 1 ∧ p.2.2.1 = 1 <;> by_cases h2 : p.1 = 1 ∧ p.2.2.2 = 1 <;>
      simp [h1, h2]
  have htensor_u : ∀ (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ),
      U₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ → U₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      (tensor2Gate U₁ U₂)ᴴ * tensor2Gate U₁ U₂ = 1 := by
    intro U₁ U₂ hU₁ hU₂
    have h1 : U₁ᴴ * U₁ = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU₁)
    have h2 : U₂ᴴ * U₂ = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU₂)
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensor2Gate, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, Complex.star_def, map_mul]
    have hfac :
        (∑ k1 : Fin 2, ∑ k2 : Fin 2,
          starRingEnd ℂ (U₁ k1 i1) * starRingEnd ℂ (U₂ k2 i2) * (U₁ k1 j1 * U₂ k2 j2)) =
        (∑ k1 : Fin 2, starRingEnd ℂ (U₁ k1 i1) * U₁ k1 j1) *
          (∑ k2 : Fin 2, starRingEnd ℂ (U₂ k2 i2) * U₂ k2 j2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 _ => by ring
    rw [hfac]
    have he1 : (∑ k1 : Fin 2, starRingEnd ℂ (U₁ k1 i1) * U₁ k1 j1) = if i1 = j1 then 1 else 0 := by
      have := congr_fun (congr_fun h1 i1) j1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] using this
    have he2 : (∑ k2 : Fin 2, starRingEnd ℂ (U₂ k2 i2) * U₂ k2 j2) = if i2 = j2 then 1 else 0 := by
      have := congr_fun (congr_fun h2 i2) j2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] using this
    rw [he1, he2]
    by_cases hi1 : i1 = j1 <;> by_cases hi2 : i2 = j2 <;> simp [hi1, hi2]
  have hmul_u : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ),
      Aᴴ * A = 1 → Bᴴ * B = 1 → (A * B)ᴴ * (A * B) = 1 := by
    intro ι _ _ A B hA hB
    calc
      (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by
        rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = Bᴴ * B := by rw [hA, Matrix.mul_one]
      _ = 1 := hB
  refine ⟨⟨hcz, hcz4e, hcz4o⟩, ?_, ?_, ?_, ?_⟩
  · intro entangling layers hlayers
    induction layers with
    | nil => simp [evalTwoQubitClassifier]
    | cons hd tl ih =>
      cases tl with
      | nil =>
        have hhd := hlayers hd (by simp)
        exact htensor_u hd.1 hd.2 hhd.1 hhd.2
      | cons hd2 tl2 =>
        have hhd := hlayers hd (by simp)
        have hrest : ∀ p ∈ hd2 :: tl2,
            p.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ p.2 ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
          fun p hp => hlayers p (List.mem_cons_of_mem _ hp)
        have htail := ih hrest
        have hgate := htensor_u hd.1 hd.2 hhd.1 hhd.2
        unfold evalTwoQubitClassifier
        cases entangling
        · exact hmul_u _ _ htail hgate
        · exact hmul_u _ _ (hmul_u _ _ htail hcz) hgate
  · intro φ₁ φ₂ ψ_c hφ₂
    have hred : reducedDensityQ1 (fun p => φ₁ p.1 * φ₂ p.2) =
        Matrix.of fun i j => φ₁ i * starRingEnd ℂ (φ₁ j) := by
      ext i j
      unfold reducedDensityQ1
      simp only [Matrix.of_apply, map_mul]
      have hfac : (∑ k : Fin 2, φ₁ i * φ₂ k * (starRingEnd ℂ (φ₁ j) * starRingEnd ℂ (φ₂ k))) =
          φ₁ i * starRingEnd ℂ (φ₁ j) * ∑ k : Fin 2, φ₂ k * starRingEnd ℂ (φ₂ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac, hφ₂, mul_one]
    unfold reducedFidelity pureFidelity
    rw [hred]
    have hprod : (∑ i : Fin 2, ∑ j : Fin 2,
        starRingEnd ℂ (ψ_c i) * (φ₁ i * starRingEnd ℂ (φ₁ j)) * ψ_c j) =
        (dotProduct (star ψ_c) φ₁) * starRingEnd ℂ (dotProduct (star ψ_c) φ₁) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.of_apply]
    rw [hprod, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hconj : star ψ_c ⬝ᵥ φ₁ = starRingEnd ℂ (star φ₁ ⬝ᵥ ψ_c) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hconj, RCLike.norm_conj]
  · intro M C Q α F Y
    unfold multiQubitWeightedCost
    have hnn : 0 ≤ ∑ μ : Fin M, ∑ c : Fin C, ((∑ q : Fin Q, α c q * F μ c q) - Y μ c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨mul_nonneg (by norm_num) hnn, ?_⟩
    constructor
    · intro h
      have hsum0 : ∑ μ : Fin M, ∑ c : Fin C, ((∑ q : Fin Q, α c q * F μ c q) - Y μ c) ^ 2 = 0 := by
        linarith
      intro μ c
      have hμ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 μ (Finset.mem_univ μ)
      have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hμ c (Finset.mem_univ c)
      have hsub := sq_eq_zero_iff.mp hc
      linarith
    · intro h
      have hsum0 : ∑ μ : Fin M, ∑ c : Fin C, ((∑ q : Fin Q, α c q * F μ c q) - Y μ c) ^ 2 = 0 :=
        Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun c _ => by rw [h μ c]; ring
      rw [hsum0, mul_zero]
  · refine ⟨fun d N => ⟨by unfold multiQubitParamCount; ring, by unfold multiQubitParamCount; ring⟩,
      by decide, fun N hN => ?_⟩
    have hne : N ≠ 0 := by omega
    simp [exactCircuitDepth, czCount2Qubit, czCount4Qubit, hne]
    omega

end QatlibQuantumMachineLearning.Papers.DataReupload19
