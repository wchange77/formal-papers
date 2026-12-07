module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Becker, Holger Hermanns, "Stability
   Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)",
   arXiv:2606.24880, https://arxiv.org/abs/2606.24880. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Papers.arxiv_2606_24880.CesaroJordan
public import Papers.arxiv_2606_24880.Defs
public import Papers.arxiv_2606_24880.PCTL
public import Papers.arxiv_2606_24880.Stability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended PCTL with First- and Second-Moment Operators and Algorithm 1

This module formalizes Section 4 of `arXiv:2606.24880` (`main.tex` lines 636–900):
* Extended PCTL atomic propositions `E^k_Π`, `E_Π`, `V^k_Ξ`, `V_Ξ` over convex polytopes
  (`Cslib.Polyhedra.IsPolytope`) and their labeling semantics (`main.tex` lines 642–663).
* Immediate connection to mean stability and mean-square stability (`main.tex` lines 665–676).
* Theorem 4 (`thm:correctness-mc-boundedexp`, repaired lower index `i = 0`) and literal variant
  (`i = 1`, `main.tex` line 722) for step-bounded expected values.
* Symbolic vector algebra (`SymVec`), repaired Algorithm 1 (`satE`) with complex diagonalizable
  coefficients and eigenvalue-grouped Jordan divergence symbols, plus literal Algorithm 1 fragments
  (`literalDiagSatE`, `literalJordanSatE`) for counterexample verification.
* Theorem 5 (`thm:correctness-mc-exp`, repaired): `satSet (.longTermExp P) = satE P`.
* Mode-slice convexity of `satSet (.boundedExp k P)` and `satSet (.longTermExp P)`
  (`main.tex` lines 847–852).
* Section 4.1 second-moment analogs: `sat_boundedVar_eq` and `sat_longTermVar_eq_satV`
  (`main.tex` lines 882–900).

## Main definitions

* `Papers.arxiv_2606_24880.ExtendedAP`: extended atomic propositions (`APx`, `APθ`, `E^k_Π`,
  `E_Π`, `V^k_Ξ`, `V_Ξ`).
* `Papers.arxiv_2606_24880.extendedLabeling`: labeling function on `MJLSState m n`.
* `Papers.arxiv_2606_24880.SymVec`: formal symbolic vector `const + ∑_κ sym κ · ∞_κ`.
* `Papers.arxiv_2606_24880.MJLS.satE`, `Papers.arxiv_2606_24880.MJLS.satV`: repaired
  Algorithm 1 procedures for long-run first and second moments.

## Main results

* `Papers.arxiv_2606_24880.sat_longTermExp_eq_univ_of_isMeanStable`,
  `Papers.arxiv_2606_24880.sat_longTermVar_eq_univ_of_isMeanSquareStable`: MS/MSS implications.
* `Papers.arxiv_2606_24880.sat_boundedExp_eq`: Theorem 4 (repaired with `i = 0`).
* `Papers.arxiv_2606_24880.sat_longTermExp_eq_satE`: Theorem 5 (repaired Algorithm 1).
* `Papers.arxiv_2606_24880.convex_modeSlice_boundedExp`,
  `Papers.arxiv_2606_24880.convex_modeSlice_longTermExp`: mode-slice convexity.
* `Papers.arxiv_2606_24880.sat_boundedVar_eq`,
  `Papers.arxiv_2606_24880.sat_longTermVar_eq_satV`: Section 4.1 second-moment theorems.
-/

public section

namespace Papers.arxiv_2606_24880

open Filter Topology
open scoped Matrix

universe u

private theorem tendsto_matrix_nhds_iff {α β : Type*} {f : ℕ → Matrix α β ℝ}
    {M : Matrix α β ℝ} :
    Tendsto f atTop (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) atTop (𝓝 (M i j)) := by
  have h1 : Tendsto (fun k (i : α) ↦ (f k i : β → ℝ)) atTop (𝓝 fun i ↦ (M i : β → ℝ)) ↔
      ∀ i : α, Tendsto (fun k ↦ (f k i : β → ℝ)) atTop (𝓝 (M i : β → ℝ)) :=
    tendsto_pi_nhds
  exact h1.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

/-! ### 1. Extended PCTL Atomic Propositions and Moment Cesàro Semantics -/

/-- Extended atomic propositions `AP_x ⊔ AP_θ ⊔ {E^k_Π, E_Π, V^k_Ξ, V_Ξ}` where `P ⊆ ℝ^n` and
`Ξ ⊆ ℝ^{n(n+1)/2}` are convex polytopes (`main.tex` lines 642–646). -/
inductive ExtendedAP (n : ℕ) (APx APθ : Type u) : Type u
  | cont (a : APx)
  | disc (a : APθ)
  | boundedExp (k : ℕ) (P : Set (Fin n → ℝ)) (hP : Cslib.Polyhedra.IsPolytope P)
  | longTermExp (P : Set (Fin n → ℝ)) (hP : Cslib.Polyhedra.IsPolytope P)
  | boundedVar (k : ℕ) (Ξ : Set (LowerTriIdx n → ℝ)) (hΞ : Cslib.Polyhedra.IsPolytope Ξ)
  | longTermVar (Ξ : Set (LowerTriIdx n → ℝ)) (hΞ : Cslib.Polyhedra.IsPolytope Ξ)

namespace MJLS

variable {m n : ℕ} (J : MJLS m n)

/-- Step-`k` Cesàro-averaged first moment `(k + 1)⁻¹ ∑_{i=0}^k E_{(x,θ)}[x(i)]`
(`main.tex` line 656). -/
noncomputable def cesaroFirstMoment (s : MJLSState m n) (k : ℕ) : Fin n → ℝ :=
  ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), J.firstMoment s i

/-- Expanded formula for `cesaroFirstMoment`. -/
theorem cesaroFirstMoment_eq (s : MJLSState m n) (k : ℕ) :
    J.cesaroFirstMoment s k = ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), J.firstMoment s i := by
  unfold cesaroFirstMoment; rfl

/-- Step-`k` Cesàro-averaged second moment `(k + 1)⁻¹ ∑_{i=0}^k V_{(x,θ)}[x(i)]`
(`main.tex` line 660). -/
noncomputable def cesaroSecondMoment (s : MJLSState m n) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), J.secondMoment s i

/-- Long-run first-moment membership predicate: the Cesàro limit exists and lies in `P`
(`main.tex` line 658). -/
def HasLongTermExpIn (s : MJLSState m n) (P : Set (Fin n → ℝ)) : Prop :=
  ∃ y ∈ P, Tendsto (J.cesaroFirstMoment s) atTop (𝓝 y)

/-- Characterization of `HasLongTermExpIn`. -/
theorem hasLongTermExpIn_iff (s : MJLSState m n) (P : Set (Fin n → ℝ)) :
    J.HasLongTermExpIn s P ↔ ∃ y ∈ P, Tendsto (J.cesaroFirstMoment s) atTop (𝓝 y) := by
  unfold HasLongTermExpIn; rfl

/-- Long-run second-moment membership predicate: the Cesàro limit of the second-moment matrix exists
and its half-vectorization lies in `Ξ` (`main.tex` line 662). -/
def HasLongTermVarIn (s : MJLSState m n) (Ξ : Set (LowerTriIdx n → ℝ)) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℝ, Tendsto (J.cesaroSecondMoment s) atTop (𝓝 M) ∧ matVech M ∈ Ξ

/-- Every Cesàro-averaged second-moment matrix is symmetric. -/
theorem cesaroSecondMoment_transpose (s : MJLSState m n) (k : ℕ) :
    (J.cesaroSecondMoment s k)ᵀ = J.cesaroSecondMoment s k := by
  unfold cesaroSecondMoment
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ J.secondMoment_transpose s i

/-- Equivalence between matrix Cesàro convergence with `vech(lim) ∈ Ξ` and half-vectorized Cesàro
convergence to a vector in `Ξ`, justified by symmetry of second-moment matrices. -/
theorem hasLongTermVarIn_iff_tendsto_matVech (s : MJLSState m n) (Ξ : Set (LowerTriIdx n → ℝ)) :
    J.HasLongTermVarIn s Ξ ↔
      ∃ z ∈ Ξ, Tendsto (fun k ↦ matVech (J.cesaroSecondMoment s k)) atTop (𝓝 z) := by
  constructor
  · rintro ⟨M, hM, hMΞ⟩
    refine ⟨matVech M, hMΞ, ?_⟩
    rw [tendsto_pi_nhds]
    intro p
    have h1 := tendsto_matrix_nhds_iff.mp hM p.1.1 p.1.2
    simpa only [matVech_apply] using h1
  · rintro ⟨z, hzΞ, hz⟩
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      if h : j.1 ≤ i.1 then z ⟨(i, j), h⟩ else z ⟨(j, i), Nat.le_of_not_le h⟩
    have hvechM : matVech M = z := by
      ext ⟨⟨i, j⟩, hij⟩
      rw [matVech_apply]
      change (if h : j.1 ≤ i.1 then z ⟨(i, j), h⟩ else z ⟨(j, i), Nat.le_of_not_le h⟩) =
        z ⟨(i, j), hij⟩
      split_ifs with h
      · rfl
      · exact absurd hij h
    refine ⟨M, ?_, hvechM ▸ hzΞ⟩
    rw [tendsto_matrix_nhds_iff]
    intro i j
    change Tendsto (fun k ↦ J.cesaroSecondMoment s k i j) atTop
      (𝓝 (if h : j.1 ≤ i.1 then z ⟨(i, j), h⟩ else z ⟨(j, i), Nat.le_of_not_le h⟩))
    split_ifs with hij
    · have hp := tendsto_pi_nhds.mp hz ⟨(i, j), hij⟩
      simpa only [matVech_apply] using hp
    · have hji : i.1 ≤ j.1 := Nat.le_of_not_le hij
      have hp := tendsto_pi_nhds.mp hz ⟨(j, i), hji⟩
      refine hp.congr fun k ↦ ?_
      rw [matVech_apply]
      exact congrFun (congrFun (J.cesaroSecondMoment_transpose s k) i) j

end MJLS

/-- Extended PCTL state labeling combining base continuous/discrete atomic propositions with
`E^k_Π`, `E_Π`, `V^k_Ξ`, `V_Ξ` (`main.tex` lines 654–663). -/
def extendedLabeling {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) : MJLSState m n → Set (ExtendedAP n APx APθ) :=
  fun s ↦ {a | match a with
    | .cont a => s.1 ∈ BL.polytope a
    | .disc a => a ∈ BL.modeLabel s.2
    | .boundedExp k P _ => J.cesaroFirstMoment s k ∈ P
    | .longTermExp P _ => J.HasLongTermExpIn s P
    | .boundedVar k Ξ _ => matVech (J.cesaroSecondMoment s k) ∈ Ξ
    | .longTermVar Ξ _ => J.HasLongTermVarIn s Ξ}

/-- Characterization of `satSet` for `E^k_Π`. -/
theorem mem_satSet_boundedExp_iff {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (k : ℕ) (P : Set (Fin n → ℝ))
    (hP : Cslib.Polyhedra.IsPolytope P) (s : MJLSState m n) :
    s ∈ satSet J (extendedLabeling J BL) (.atom (.boundedExp k P hP)) ↔
      J.cesaroFirstMoment s k ∈ P := by
  rw [mem_satSet_atom_iff]
  unfold extendedLabeling
  rfl

/-- Characterization of `satSet` for `E_Π`. -/
theorem mem_satSet_longTermExp_iff {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (P : Set (Fin n → ℝ))
    (hP : Cslib.Polyhedra.IsPolytope P) (s : MJLSState m n) :
    s ∈ satSet J (extendedLabeling J BL) (.atom (.longTermExp P hP)) ↔
      J.HasLongTermExpIn s P := by
  rw [mem_satSet_atom_iff]
  unfold extendedLabeling
  rfl

/-- Characterization of `satSet` for `V^k_Ξ`. -/
theorem mem_satSet_boundedVar_iff {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (k : ℕ) (Ξ : Set (LowerTriIdx n → ℝ))
    (hΞ : Cslib.Polyhedra.IsPolytope Ξ) (s : MJLSState m n) :
    s ∈ satSet J (extendedLabeling J BL) (.atom (.boundedVar k Ξ hΞ)) ↔
      matVech (J.cesaroSecondMoment s k) ∈ Ξ := by
  rw [mem_satSet_atom_iff]
  unfold extendedLabeling
  rfl

/-- Characterization of `satSet` for `V_Ξ`. -/
theorem mem_satSet_longTermVar_iff {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (Ξ : Set (LowerTriIdx n → ℝ))
    (hΞ : Cslib.Polyhedra.IsPolytope Ξ) (s : MJLSState m n) :
    s ∈ satSet J (extendedLabeling J BL) (.atom (.longTermVar Ξ hΞ)) ↔
      J.HasLongTermVarIn s Ξ := by
  rw [mem_satSet_atom_iff]
  unfold extendedLabeling
  rfl

/-! ### 2. Connection to Mean Stability and Mean-Square Stability (`main.tex` lines 665–676) -/

private theorem tendsto_cesaro_pi_zero {ι : Type*} {f : ℕ → ι → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), f i) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds] at hf ⊢
  intro r
  have hc := (Filter.Tendsto.cesaro_smul (hf r)).comp (tendsto_add_atTop_nat 1)
  refine hc.congr fun k ↦ ?_
  simp only [Function.comp_apply, Pi.smul_apply, Finset.sum_apply, Nat.cast_add, Nat.cast_one]

/-- In a mean-stable MJLS, every state satisfies `E_Π` whenever `0 ∈ P`
(`main.tex` lines 665–666). -/
theorem sat_longTermExp_eq_univ_of_isMeanStable {m n : ℕ} {APx APθ : Type u} {J : MJLS m n}
    (BL : BaseLabeling m n APx APθ) (hMS : J.IsMeanStable) {P : Set (Fin n → ℝ)}
    (hP : Cslib.Polyhedra.IsPolytope P) (h0 : (0 : Fin n → ℝ) ∈ P) :
    satSet J (extendedLabeling J BL) (.atom (.longTermExp P hP)) = Set.univ := by
  ext s
  rw [mem_satSet_longTermExp_iff]
  simp only [Set.mem_univ, iff_true]
  exact ⟨0, h0, tendsto_cesaro_pi_zero (hMS.tendsto_zero s)⟩

/-- In a mean-square-stable MJLS, every state satisfies `V_Ξ` whenever `0 ∈ Ξ`
(`main.tex` lines 665–666). -/
theorem sat_longTermVar_eq_univ_of_isMeanSquareStable {m n : ℕ} {APx APθ : Type u} {J : MJLS m n}
    (BL : BaseLabeling m n APx APθ) (hMSS : J.IsMeanSquareStable) {Ξ : Set (LowerTriIdx n → ℝ)}
    (hΞ : Cslib.Polyhedra.IsPolytope Ξ) (h0 : (0 : LowerTriIdx n → ℝ) ∈ Ξ) :
    satSet J (extendedLabeling J BL) (.atom (.longTermVar Ξ hΞ)) = Set.univ := by
  ext s
  rw [mem_satSet_longTermVar_iff]
  simp only [Set.mem_univ, iff_true]
  refine ⟨0, ?_, ?_⟩
  · rw [tendsto_matrix_nhds_iff]
    intro i j
    have hij : Tendsto (fun k ↦ J.secondMoment s k i j) atTop (𝓝 0) :=
      tendsto_matrix_nhds_iff.mp (hMSS.tendsto_zero s) i j
    have hc := (Filter.Tendsto.cesaro_smul hij).comp (tendsto_add_atTop_nat 1)
    refine hc.congr fun k ↦ ?_
    simp [MJLS.cesaroSecondMoment, Matrix.smul_apply, Matrix.sum_apply]
  · have hzero : matVech (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
      ext p; rw [matVech_apply]; rfl
    rwa [hzero]

/-! ### 3. Theorem 4 (`thm:correctness-mc-boundedexp`, Repaired and Literal Variants) -/

/-- **Theorem 4 (`thm:correctness-mc-boundedexp`, repaired lower index `i = 0`)**:
the satisfaction set of `E^k_Π` is computed by averaging `B_J^i` for `i = 0, …, k` and applying
`blockSum` to `e_θ ⊗ x`. -/
theorem sat_boundedExp_eq {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (k : ℕ) (P : Set (Fin n → ℝ))
    (hP : Cslib.Polyhedra.IsPolytope P) :
    satSet J (extendedLabeling J BL) (.atom (.boundedExp k P hP)) =
      {s : MJLSState m n |
        blockSum ((((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), J.meanOp ^ i) *ᵥ
          modeKronVec s.2 s.1) ∈ P} := by
  ext s
  rw [mem_satSet_boundedExp_iff]
  have hEq : J.cesaroFirstMoment s k =
      blockSum ((((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), J.meanOp ^ i) *ᵥ
        modeKronVec s.2 s.1) := by
    unfold MJLS.cesaroFirstMoment
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec, blockSum_smul, blockSum_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ J.firstMoment_eq_blockSum_meanOp_pow s i
  rw [hEq]
  rfl

/-- The literal formula printed in Theorem 4 (`main.tex` line 722), summing from `i = 1` to `k`
rather than `i = 0` to `k` (disproved against `satSet (.boundedExp k P)` in
`Counterexamples.lean`). -/
noncomputable def literalBoundedExpSatSet {m n : ℕ} (J : MJLS m n) (k : ℕ)
    (P : Set (Fin n → ℝ)) : Set (MJLSState m n) :=
  {s : MJLSState m n |
    blockSum ((((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.Icc 1 k, J.meanOp ^ i) *ᵥ
      modeKronVec s.2 s.1) ∈ P}

/-- Membership characterization for `literalBoundedExpSatSet`. -/
theorem mem_literalBoundedExpSatSet_iff {m n : ℕ} (J : MJLS m n) (k : ℕ)
    (P : Set (Fin n → ℝ)) (s : MJLSState m n) :
    s ∈ literalBoundedExpSatSet J k P ↔
      blockSum ((((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.Icc 1 k, J.meanOp ^ i) *ᵥ
        modeKronVec s.2 s.1) ∈ P := by
  unfold literalBoundedExpSatSet; rfl

/-! ### 4. Symbolic Vector Algebra and Complexified Operators -/

/-- Formal symbolic vector `const + ∑_{κ : Key} sym κ · ∞_κ` representing the output of the
symbolic Jordan multiplication in Algorithm 1 (`main.tex` lines 773–778, 804–816). -/
@[ext]
structure SymVec (Key : Type*) (n : ℕ) where
  /-- Finite (non-symbolic) part of the vector. -/
  const : Fin n → ℂ
  /-- Coefficient vector attached to each symbolic divergence indeterminate `∞_κ`. -/
  sym : Key → Fin n → ℂ

/-- A symbolic vector lies in a real set `P ⊆ ℝ^n` iff every symbolic divergence coefficient
vanishes and its finite part is real and belongs to `P` (`main.tex` line 816). -/
def SymVec.memRealSet {Key : Type*} {n : ℕ} (v : SymVec Key n) (P : Set (Fin n → ℝ)) : Prop :=
  (∀ κ : Key, v.sym κ = 0) ∧ ∃ y ∈ P, v.const = fun r ↦ Complex.ofReal (y r)

/-- Single-block superdiagonal matrix placing `1` on the `d`-th superdiagonal of Jordan block `b`
only, and `0` elsewhere (used to faithfully model the literal block-indexed `∞_{j, d}` variables
in Algorithm 1 lines 804–816). -/
noncomputable def jordanSingleBlockDiagMatrix {k N : ℕ} (sizes : Fin k → ℕ)
    (hsum : ∑ b, sizes b = N) (b : Fin k) (d : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  let e := Matrix.jordanBlockIndexEquiv sizes hsum
  Matrix.of fun i j ↦
    if (e.symm i).1 = b ∧ (e.symm j).1 = b ∧ (e.symm j).2.1 = (e.symm i).2.1 + d then 1 else 0

/-- Entry formula for `jordanSingleBlockDiagMatrix` in Jordan block coordinates. -/
theorem jordanSingleBlockDiagMatrix_apply_index {k N : ℕ} (sizes : Fin k → ℕ)
    (hsum : ∑ b, sizes b = N) (b : Fin k) (d : ℕ) (b₁ b₂ : Fin k)
    (r₁ : Fin (sizes b₁)) (r₂ : Fin (sizes b₂)) :
    jordanSingleBlockDiagMatrix sizes hsum b d
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩) =
      if b₁ = b ∧ b₂ = b ∧ r₂.1 = r₁.1 + d then 1 else 0 := by
  unfold jordanSingleBlockDiagMatrix
  dsimp only [Matrix.of_apply]
  generalize hx₁ : (Matrix.jordanBlockIndexEquiv sizes hsum).symm
      (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩) = x₁
  generalize hx₂ : (Matrix.jordanBlockIndexEquiv sizes hsum).symm
      (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩) = x₂
  rw [Equiv.symm_apply_apply] at hx₁ hx₂
  subst hx₁ hx₂
  rfl

/-- Repaired symbolic Jordan evaluation (`Key = ℂ × ℕ`), grouping identical eigenvalues across
all Jordan blocks (`(λ, d)`-indexed divergence symbols). -/
noncomputable def repairedJordanSymEval {k N dOut : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = N) (S : Matrix (Fin N) (Fin N) ℂ)
    (L : (Fin N → ℂ) →ₗ[ℂ] (Fin dOut → ℂ)) (v : Fin N → ℂ) : SymVec (ℂ × ℕ) dOut where
  const := L ((S * jordanDiagMatrix sizes eigs hsum 1 0 * S⁻¹) *ᵥ v)
  sym := fun p ↦
    let _ := Classical.dec (IsDivergingJordanPair p.1 p.2)
    if IsDivergingJordanPair p.1 p.2 then
      L ((S * jordanDiagMatrix sizes eigs hsum p.1 p.2 * S⁻¹) *ᵥ v)
    else 0

/-- Literal symbolic Jordan evaluation (`Key = Fin k × ℕ`), assigning a distinct symbolic
indeterminate `∞_{j, d}` per Jordan block index `j` (`main.tex` lines 775–778, 804–816). -/
noncomputable def literalJordanSymEval {k N dOut : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = N) (S : Matrix (Fin N) (Fin N) ℂ)
    (L : (Fin N → ℂ) →ₗ[ℂ] (Fin dOut → ℂ)) (v : Fin N → ℂ) : SymVec (Fin k × ℕ) dOut where
  const :=
    let _ := Classical.decEq ℂ
    ∑ b : Fin k with eigs b = 1,
      L ((S * jordanSingleBlockDiagMatrix sizes hsum b 0 * S⁻¹) *ᵥ v)
  sym := fun p ↦
    let _ := Classical.dec (IsDivergingJordanPair (eigs p.1) p.2)
    if IsDivergingJordanPair (eigs p.1) p.2 then
      L ((S * jordanSingleBlockDiagMatrix sizes hsum p.1 p.2 * S⁻¹) *ᵥ v)
    else 0

/-- Equivalence `(Fin m × (Fin n × Fin n)) ≃ Fin (m * (n * n))` for second-moment operators. -/
def secondMomentIdxEquiv (m n : ℕ) : Fin m × (Fin n × Fin n) ≃ Fin (m * (n * n)) :=
  (Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv

/-- Enumeration `LowerTriIdx n ≃ Fin (card (LowerTriIdx n))` for half-vectorized targets. -/
noncomputable def lowerTriEquiv (n : ℕ) : LowerTriIdx n ≃ Fin (Fintype.card (LowerTriIdx n)) :=
  Fintype.equivFin (LowerTriIdx n)

/-- Complexified first-moment operator `B_J` indexed on `Fin (m * n)`. -/
noncomputable def MJLS.complexMeanOp {m n : ℕ} (J : MJLS m n) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  (J.meanOp.map Complex.ofReal).reindex finProdFinEquiv finProdFinEquiv

/-- Entry formula for `MJLS.complexMeanOp`. -/
theorem MJLS.complexMeanOp_apply {m n : ℕ} (J : MJLS m n) (i j : Fin (m * n)) :
    J.complexMeanOp i j =
      Complex.ofReal (J.meanOp (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)) := by
  unfold MJLS.complexMeanOp
  rfl

/-- Complexified block-sum projection `sum^{mn}_n : ℂ^{mn} →ₗ[ℂ] ℂ^n`. -/
noncomputable def complexBlockSumLin (m n : ℕ) : (Fin (m * n) → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v := blockSum (v ∘ finProdFinEquiv)
  map_add' _ _ := by
    ext r
    simp [blockSum_apply, Finset.sum_add_distrib]
  map_smul' c _ := by
    ext r
    simp [blockSum_apply, Finset.mul_sum]

/-- Coordinate formula for `complexBlockSumLin`. -/
theorem complexBlockSumLin_apply {m n : ℕ} (v : Fin (m * n) → ℂ) (r : Fin n) :
    complexBlockSumLin m n v r = ∑ j : Fin m, v (finProdFinEquiv (j, r)) := by
  unfold complexBlockSumLin
  simp [blockSum_apply]

/-- Complexified initial conditional-moment vector `e_θ ⊗ x ∈ ℂ^{mn}`. -/
def complexModeKronVec {m n : ℕ} (s : MJLSState m n) : Fin (m * n) → ℂ :=
  fun idx ↦ Complex.ofReal (modeKronVec s.2 s.1 (finProdFinEquiv.symm idx))

/-- Coordinate formula for `complexModeKronVec`. -/
theorem complexModeKronVec_apply {m n : ℕ} (s : MJLSState m n) (idx : Fin (m * n)) :
    complexModeKronVec s idx =
      Complex.ofReal (modeKronVec s.2 s.1 (finProdFinEquiv.symm idx)) := by
  unfold complexModeKronVec; rfl

/-- Complexified second-moment operator `T_J` indexed on `Fin (m * (n * n))`. -/
noncomputable def MJLS.complexSecondMomentOp {m n : ℕ} (J : MJLS m n) :
    Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ :=
  (J.secondMomentOp.map Complex.ofReal).reindex
    (secondMomentIdxEquiv m n) (secondMomentIdxEquiv m n)

/-- Complexified second-moment projection `vech ∘ unvec ∘ sum^{mn²}_{n²}` into
`ℂ^{n(n+1)/2}`. -/
noncomputable def complexSecondMomentProj (m n : ℕ) :
    (Fin (m * (n * n)) → ℂ) →ₗ[ℂ] (Fin (Fintype.card (LowerTriIdx n)) → ℂ) where
  toFun v idx :=
    matVech (matUnvec (blockSum (v ∘ secondMomentIdxEquiv m n))) ((lowerTriEquiv n).symm idx)
  map_add' _ _ := by
    ext idx
    simp [matVech_apply, matUnvec_apply, blockSum_apply, Finset.sum_add_distrib]
  map_smul' c _ := by
    ext idx
    simp [matVech_apply, matUnvec_apply, blockSum_apply, Finset.mul_sum]

/-- Complexified initial vectorized second-moment vector `e_θ ⊗ vec(x xᵀ) ∈ ℂ^{mn²}`. -/
def complexModeKronSecondVec {m n : ℕ} (s : MJLSState m n) : Fin (m * (n * n)) → ℂ :=
  fun idx ↦ Complex.ofReal
    (modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1)) ((secondMomentIdxEquiv m n).symm idx))

private theorem tendsto_ofReal_pi_iff {ι : Type*} {f : ℕ → ι → ℝ} {y : ι → ℝ} :
    Tendsto (fun t r ↦ Complex.ofReal (f t r)) atTop (𝓝 (fun r ↦ Complex.ofReal (y r))) ↔
      Tendsto f atTop (𝓝 y) := by
  rw [tendsto_pi_nhds, tendsto_pi_nhds]
  refine forall_congr' fun r ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre := (Complex.continuous_re.tendsto (Complex.ofReal (y r))).comp h
    simpa [Function.comp_def] using hre
  · exact (Complex.continuous_ofReal.tendsto (y r)).comp h

private theorem reindex_map_ofReal_pow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℝ) (i : ℕ) :
    ((A.map Complex.ofReal).reindex e e) ^ i = ((A ^ i).map Complex.ofReal).reindex e e := by
  induction i with
  | zero =>
    ext r c
    rw [pow_zero, pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
    by_cases h : r = c
    · subst h; simp
    · have hs : e.symm r ≠ e.symm c := fun heq ↦ h (e.symm.injective heq)
      simp [Matrix.one_apply_ne h, Matrix.one_apply_ne hs]
  | succ i ih =>
    rw [pow_succ, ih, pow_succ]
    ext r c
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp

private theorem reindex_map_ofReal_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℝ) (v : α → ℝ) (idx : β) :
    (((A.map Complex.ofReal).reindex e e) *ᵥ (fun j ↦ Complex.ofReal (v (e.symm j)))) idx =
      Complex.ofReal ((A *ᵥ v) (e.symm idx)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

private theorem complexBlockSumLin_complexMeanOp_pow {m n : ℕ} (J : MJLS m n)
    (s : MJLSState m n) (i : ℕ) :
    complexBlockSumLin m n ((J.complexMeanOp ^ i) *ᵥ complexModeKronVec s) =
      fun r ↦ Complex.ofReal (J.firstMoment s i r) := by
  ext r
  rw [J.firstMoment_eq_blockSum_meanOp_pow s i]
  unfold complexBlockSumLin MJLS.complexMeanOp complexModeKronVec
  simp only [LinearMap.coe_mk, AddHom.coe_mk, blockSum_apply, Function.comp_apply,
    Complex.ofReal_sum]
  rw [reindex_map_ofReal_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reindex_map_ofReal_mulVec]
  simp

private theorem complexSecondMomentProj_pow {m n : ℕ} (J : MJLS m n) (s : MJLSState m n) (i : ℕ) :
    complexSecondMomentProj m n
        ((J.complexSecondMomentOp ^ i) *ᵥ complexModeKronSecondVec s) =
      fun idx ↦ Complex.ofReal (matVech (J.secondMoment s i) ((lowerTriEquiv n).symm idx)) := by
  ext idx
  unfold complexSecondMomentProj MJLS.complexSecondMomentOp complexModeKronSecondVec
  simp only [LinearMap.coe_mk, AddHom.coe_mk, matVech_apply, matUnvec_apply, blockSum_apply,
    Function.comp_apply]
  rw [reindex_map_ofReal_pow]
  have hsm := congrFun (J.matVec_secondMoment_eq_blockSum_secondMomentOp_pow s i)
    ((lowerTriEquiv n).symm idx).1
  rw [matVec_apply, blockSum_apply] at hsm
  rw [hsm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reindex_map_ofReal_mulVec]
  simp

private theorem tendsto_cesaroFirstMoment_iff_complex {m n : ℕ} (J : MJLS m n)
    (s : MJLSState m n) (y : Fin n → ℝ) :
    Tendsto (J.cesaroFirstMoment s) atTop (𝓝 y) ↔
      Tendsto (fun t : ℕ ↦ ((t + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (t + 1),
        complexBlockSumLin m n ((J.complexMeanOp ^ i) *ᵥ complexModeKronVec s))
        atTop (𝓝 (fun r ↦ Complex.ofReal (y r))) := by
  rw [← tendsto_ofReal_pi_iff]
  have hEq : (fun (t : ℕ) (r : Fin n) ↦ Complex.ofReal (J.cesaroFirstMoment s t r)) =
      fun (t : ℕ) ↦ ((t + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (t + 1),
        complexBlockSumLin m n ((J.complexMeanOp ^ i) *ᵥ complexModeKronVec s) := by
    funext t
    ext r
    unfold MJLS.cesaroFirstMoment
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_sum,
      complexBlockSumLin_complexMeanOp_pow]
  rw [hEq]

private theorem tendsto_matVech_cesaroSecondMoment_iff_complex {m n : ℕ} (J : MJLS m n)
    (s : MJLSState m n) (z : LowerTriIdx n → ℝ) :
    Tendsto (fun t ↦ matVech (J.cesaroSecondMoment s t)) atTop (𝓝 z) ↔
      Tendsto (fun t : ℕ ↦ ((t + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (t + 1),
        complexSecondMomentProj m n
          ((J.complexSecondMomentOp ^ i) *ᵥ complexModeKronSecondVec s))
        atTop (𝓝 (fun idx ↦ Complex.ofReal (z ((lowerTriEquiv n).symm idx)))) := by
  have h1 : Tendsto (fun t ↦ matVech (J.cesaroSecondMoment s t)) atTop (𝓝 z) ↔
      Tendsto (fun t idx ↦ matVech (J.cesaroSecondMoment s t) ((lowerTriEquiv n).symm idx))
        atTop (𝓝 (fun idx ↦ z ((lowerTriEquiv n).symm idx))) := by
    rw [tendsto_pi_nhds, tendsto_pi_nhds]
    constructor
    · intro h idx; exact h ((lowerTriEquiv n).symm idx)
    · intro h p
      simpa using h (lowerTriEquiv n p)
  rw [h1, ← tendsto_ofReal_pi_iff]
  have hEq : (fun (t : ℕ) idx ↦
        Complex.ofReal (matVech (J.cesaroSecondMoment s t) ((lowerTriEquiv n).symm idx))) =
      fun (t : ℕ) ↦ ((t + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (t + 1),
        complexSecondMomentProj m n
          ((J.complexSecondMomentOp ^ i) *ᵥ complexModeKronSecondVec s) := by
    funext t
    ext idx
    unfold MJLS.cesaroSecondMoment
    simp only [matVech_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Pi.smul_apply,
      Finset.sum_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_sum,
      complexSecondMomentProj_pow]
  rw [hEq]

private theorem mulVec_col_of_diag {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ}
    {u : GL (Fin N) ℂ} {d : Fin N → ℂ}
    (hu : ((u⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * B *
      (u : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal d) (j : Fin N) :
    B *ᵥ (u : Matrix (Fin N) (Fin N) ℂ).col j = d j • (u : Matrix (Fin N) (Fin N) ℂ).col j := by
  have hBu : B * (u : Matrix (Fin N) (Fin N) ℂ) =
      (u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d := by
    calc B * (u : Matrix (Fin N) (Fin N) ℂ)
        = (u : Matrix (Fin N) (Fin N) ℂ) *
            (((u⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * B *
              (u : Matrix (Fin N) (Fin N) ℂ)) := by
            simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin N) (Fin N) ℂ)]
      _ = (u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d := by rw [hu]
  ext i
  change (B * (u : Matrix (Fin N) (Fin N) ℂ)) i j = d j * (u : Matrix (Fin N) (Fin N) ℂ) i j
  rw [hBu, Matrix.mul_diagonal, mul_comm]

/-! ### 5. Algorithm 1 (`satE`) and Theorem 5 (`thm:correctness-mc-exp`, Repaired) -/

/-- Repaired Algorithm 1 (`alg:sat-long-term-exp`, `main.tex` lines 782–820):
1. If `ρ(B_J) < 1`, return `S_J` if `0 ∈ P` else `∅`.
2. Else if `B_J` is complex-diagonalizable, use complex eigenvector coordinates `a ∈ ℂ^{mn}` and
   check cancellation for `‖λ‖ > 1` and membership of the `λ = 1` component in `P`.
3. Else compute a complex Jordan decomposition of `B_J` and evaluate `repairedJordanSymEval`
   (grouping identical eigenvalues across blocks) over `(x, θ) ∈ S_J`. -/
noncomputable def MJLS.satE {m n : ℕ} (J : MJLS m n) (P : Set (Fin n → ℝ)) :
    Set (MJLSState m n) :=
  let _ := Classical.dec (realSpectralRadius J.meanOp < 1)
  let _ := Classical.dec J.complexMeanOp.IsDiagonalizable
  let _ := Classical.dec ((0 : Fin n → ℝ) ∈ P)
  if realSpectralRadius J.meanOp < 1 then
    if (0 : Fin n → ℝ) ∈ P then Set.univ else ∅
  else if hdiag : J.complexMeanOp.IsDiagonalizable then
    let u : GL (Fin (m * n)) ℂ := Classical.choose (Matrix.isDiagonalizable_iff.mp hdiag)
    let lam : Fin (m * n) → ℂ :=
      Classical.choose (Classical.choose_spec (Matrix.isDiagonalizable_iff.mp hdiag))
    let M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ := u
    let U : Set (Fin (m * n) → ℂ) := {a | ∃ s : MJLSState m n, complexModeKronVec s = M *ᵥ a}
    let V : Set (Fin (m * n) → ℂ) := U ∩ {a | ∀ lam₀ : ℂ, 1 < ‖lam₀‖ →
      let _ := Classical.decEq ℂ
      ∑ j : Fin (m * n) with lam j = lam₀, a j • complexBlockSumLin m n (M.col j) = 0}
    let W : Set (Fin (m * n) → ℂ) := V ∩ {a | ∃ y ∈ P,
      let _ := Classical.decEq ℂ
      ∑ j : Fin (m * n) with lam j = 1, a j • complexBlockSumLin m n (M.col j) =
        fun r ↦ Complex.ofReal (y r)}
    {s : MJLSState m n | ∃ a ∈ W, complexModeKronVec s = M *ᵥ a}
  else
    let hex := Matrix.exists_jordanBlockMatrix_complex J.complexMeanOp
    let sizes := Classical.choose (Classical.choose_spec hex)
    let hsum := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    let eigs :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
    let S := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))))
    {s : MJLSState m n |
      (repairedJordanSymEval sizes eigs hsum S
        (complexBlockSumLin m n) (complexModeKronVec s)).memRealSet P}

/-- Literal diagonalizable branch of Algorithm 1 (`main.tex` lines 795–801), restricting
eigenvector coordinates to `a ∈ ℝ^{mn}` instead of `ℂ^{mn}` (disproved in
`Counterexamples.lean`). -/
noncomputable def literalDiagSatE {m n : ℕ} (M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ)
    (lam : Fin (m * n) → ℂ) (P : Set (Fin n → ℝ)) : Set (MJLSState m n) :=
  let _ := Classical.decEq ℂ
  let U : Set (Fin (m * n) → ℝ) :=
    {a | ∃ s : MJLSState m n, complexModeKronVec s = M *ᵥ (fun j ↦ Complex.ofReal (a j))}
  let V : Set (Fin (m * n) → ℝ) := U ∩ {a | ∀ lam₀ : ℂ, 1 < ‖lam₀‖ →
    ∑ j : Fin (m * n) with lam j = lam₀,
      Complex.ofReal (a j) • complexBlockSumLin m n (M.col j) = 0}
  let W : Set (Fin (m * n) → ℝ) := V ∩ {a | ∃ y ∈ P,
    ∑ j : Fin (m * n) with lam j = 1,
      Complex.ofReal (a j) • complexBlockSumLin m n (M.col j) = fun r ↦ Complex.ofReal (y r)}
  {s : MJLSState m n | ∃ a ∈ W, complexModeKronVec s = M *ᵥ (fun j ↦ Complex.ofReal (a j))}

/-- Membership in `literalDiagSatE` implies a real coordinate representation `M *ᵥ (ofReal ∘ a)`. -/
theorem exists_real_coord_of_mem_literalDiagSatE {m n : ℕ}
    {M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ} {lam : Fin (m * n) → ℂ} {P : Set (Fin n → ℝ)}
    {s : MJLSState m n} (hs : s ∈ literalDiagSatE M lam P) :
    ∃ a : Fin (m * n) → ℝ, complexModeKronVec s = M *ᵥ (fun j ↦ Complex.ofReal (a j)) := by
  unfold literalDiagSatE at hs
  rcases hs with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- Literal Jordan branch of Algorithm 1 (`main.tex` lines 804–816), using block-indexed
divergence indeterminates `∞_{j, d}` rather than eigenvalue-grouped symbols (disproved for every
Jordan decomposition in `Counterexamples.lean`). -/
def literalJordanSatE {m n k : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = m * n) (S : Matrix (Fin (m * n)) (Fin (m * n)) ℂ)
    (P : Set (Fin n → ℝ)) : Set (MJLSState m n) :=
  {s : MJLSState m n |
    (literalJordanSymEval sizes eigs hsum S
      (complexBlockSumLin m n) (complexModeKronVec s)).memRealSet P}

/-- Membership in `literalJordanSatE` forces every individual diverging Jordan block `(b, d)` to
project to `0` under `complexBlockSumLin`. -/
theorem block_proj_eq_zero_of_mem_literalJordanSatE {m n k : ℕ} {sizes : Fin k → ℕ}
    {eigs : Fin k → ℂ} {hsum : ∑ b, sizes b = m * n} {S : Matrix (Fin (m * n)) (Fin (m * n)) ℂ}
    {P : Set (Fin n → ℝ)} {s : MJLSState m n} (hs : s ∈ literalJordanSatE sizes eigs hsum S P)
    (b : Fin k) (d : ℕ) (hdiv : IsDivergingJordanPair (eigs b) d) :
    complexBlockSumLin m n
      ((S * jordanSingleBlockDiagMatrix sizes hsum b d * S⁻¹) *ᵥ complexModeKronVec s) = 0 := by
  unfold literalJordanSatE SymVec.memRealSet literalJordanSymEval at hs
  have h := hs.1 (b, d)
  simpa [hdiv] using h

/-- **Theorem 5 (`thm:correctness-mc-exp`, repaired Algorithm 1)**:
for every MJLS `J` and convex polytope `P ⊆ ℝ^n`, the satisfaction set of `E_Π` coincides with
the repaired Algorithm 1 output `J.satE P`. -/
theorem sat_longTermExp_eq_satE {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (P : Set (Fin n → ℝ))
    (hP : Cslib.Polyhedra.IsPolytope P) :
    satSet J (extendedLabeling J BL) (.atom (.longTermExp P hP)) = J.satE P := by
  classical
  unfold MJLS.satE
  split_ifs with hρ h0 hdiag
  · exact sat_longTermExp_eq_univ_of_isMeanStable BL
      (J.isMeanStable_of_realSpectralRadius_lt_one hρ) hP h0
  · ext s
    rw [mem_satSet_longTermExp_iff]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, hyP, hyLim⟩
    have h0Lim : Tendsto (J.cesaroFirstMoment s) atTop (𝓝 0) :=
      tendsto_cesaro_pi_zero ((J.isMeanStable_of_realSpectralRadius_lt_one hρ).tendsto_zero s)
    have hy0 : y = 0 := tendsto_nhds_unique hyLim h0Lim
    exact h0 (hy0 ▸ hyP)
  · ext s
    rw [mem_satSet_longTermExp_iff]
    set u : GL (Fin (m * n)) ℂ := Classical.choose (Matrix.isDiagonalizable_iff.mp hdiag)
    set lam : Fin (m * n) → ℂ :=
      Classical.choose (Classical.choose_spec (Matrix.isDiagonalizable_iff.mp hdiag))
    have hu : ((u⁻¹ : GL (Fin (m * n)) ℂ) : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) *
        J.complexMeanOp * (u : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) = Matrix.diagonal lam :=
      Classical.choose_spec (Classical.choose_spec (Matrix.isDiagonalizable_iff.mp hdiag))
    have heig : ∀ j, J.complexMeanOp *ᵥ (u : Matrix (Fin (m * n)) (Fin (m * n)) ℂ).col j =
        lam j • (u : Matrix (Fin (m * n)) (Fin (m * n)) ℂ).col j := mulVec_col_of_diag hu
    change J.HasLongTermExpIn s P ↔ ∃ a,
      (((∃ s', complexModeKronVec s' = (u : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) *ᵥ a) ∧
        (∀ lam₀ : ℂ, 1 < ‖lam₀‖ →
          ∑ j : Fin (m * n) with lam j = lam₀,
            a j • complexBlockSumLin m n ((u : Matrix (Fin (m * n)) (Fin (m * n)) ℂ).col j) = 0)) ∧
        (∃ y ∈ P, ∑ j : Fin (m * n) with lam j = 1,
          a j • complexBlockSumLin m n ((u : Matrix (Fin (m * n)) (Fin (m * n)) ℂ).col j) =
            fun r ↦ Complex.ofReal (y r))) ∧
      complexModeKronVec s = (u : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) *ᵥ a
    constructor
    · rintro ⟨y, hyP, hyLim⟩
      let a : Fin (m * n) → ℂ :=
        ((u⁻¹ : GL (Fin (m * n)) ℂ) : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) *ᵥ
          complexModeKronVec s
      have ha : complexModeKronVec s = (u : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) *ᵥ a := by
        dsimp [a]
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      have hC := (tendsto_cesaroFirstMoment_iff_complex J s y).mp hyLim
      have hiff := (tendsto_cesaro_linMap_pow_of_eigenbasis_iff heig (complexBlockSumLin m n) ha
        (fun r ↦ Complex.ofReal (y r))).mp hC
      exact ⟨a, ⟨⟨⟨s, ha⟩, hiff.1⟩, ⟨y, hyP, hiff.2⟩⟩, ha⟩
    · rintro ⟨a, ⟨⟨_, hvanish⟩, ⟨y, hyP, hlim1⟩⟩, ha⟩
      refine ⟨y, hyP, (tendsto_cesaroFirstMoment_iff_complex J s y).mpr ?_⟩
      exact (tendsto_cesaro_linMap_pow_of_eigenbasis_iff heig (complexBlockSumLin m n) ha
        (fun r ↦ Complex.ofReal (y r))).mpr ⟨hvanish, hlim1⟩
  · ext s
    rw [mem_satSet_longTermExp_iff]
    set hex := Matrix.exists_jordanBlockMatrix_complex J.complexMeanOp
    set k := Classical.choose hex
    set sizes := Classical.choose (Classical.choose_spec hex)
    set hsum := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    set eigs :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
    set S := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))))
    have hspec := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))))
    have hS : IsUnit S := hspec.2.1
    have hJ : J.complexMeanOp = S * Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹ := hspec.2.2
    change J.HasLongTermExpIn s P ↔
      (repairedJordanSymEval sizes eigs hsum S
        (complexBlockSumLin m n) (complexModeKronVec s)).memRealSet P
    unfold SymVec.memRealSet repairedJordanSymEval
    dsimp only
    constructor
    · rintro ⟨y, hyP, hyLim⟩
      have hC := (tendsto_cesaroFirstMoment_iff_complex J s y).mp hyLim
      have hiff := (tendsto_cesaro_linMap_pow_iff hS hJ (complexBlockSumLin m n)
        (complexModeKronVec s) (fun r ↦ Complex.ofReal (y r))).mp hC
      refine ⟨fun p ↦ ?_, ⟨y, hyP, hiff.2⟩⟩
      split_ifs with hdiv
      · exact hiff.1 p.1 p.2 hdiv
      · rfl
    · rintro ⟨hvanish, ⟨y, hyP, hlim10⟩⟩
      refine ⟨y, hyP, (tendsto_cesaroFirstMoment_iff_complex J s y).mpr ?_⟩
      refine (tendsto_cesaro_linMap_pow_iff hS hJ (complexBlockSumLin m n)
        (complexModeKronVec s) (fun r ↦ Complex.ofReal (y r))).mpr ⟨fun lam d hdiv ↦ ?_, hlim10⟩
      have h := hvanish (lam, d)
      simpa [hdiv] using h

/-! ### 6. Mode-Slice Convexity (`main.tex` lines 847–852) -/

private theorem modeKronVec_add {m n : ℕ} (θ : Fin m) (x y : Fin n → ℝ) :
    modeKronVec θ (x + y) = modeKronVec θ x + modeKronVec θ y := by
  ext ⟨j, r⟩
  simp only [modeKronVec_apply, Pi.add_apply]
  split_ifs <;> simp

private theorem modeKronVec_smul {m n : ℕ} (θ : Fin m) (c : ℝ) (x : Fin n → ℝ) :
    modeKronVec θ (c • x) = c • modeKronVec θ x := by
  ext ⟨j, r⟩
  simp only [modeKronVec_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem cesaroFirstMoment_linear {m n : ℕ} (J : MJLS m n) (θ : Fin m) (k : ℕ)
    (a b : ℝ) (x y : Fin n → ℝ) :
    J.cesaroFirstMoment (a • x + b • y, θ) k =
      a • J.cesaroFirstMoment (x, θ) k + b • J.cesaroFirstMoment (y, θ) k := by
  unfold MJLS.cesaroFirstMoment
  have hterm : ∀ i, J.firstMoment (a • x + b • y, θ) i =
      a • J.firstMoment (x, θ) i + b • J.firstMoment (y, θ) i := fun i ↦ by
    rw [J.firstMoment_eq_blockSum_meanOp_pow, J.firstMoment_eq_blockSum_meanOp_pow,
      J.firstMoment_eq_blockSum_meanOp_pow]
    dsimp only
    rw [modeKronVec_add, modeKronVec_smul, modeKronVec_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, blockSum_add, blockSum_smul, blockSum_smul]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, smul_add, smul_comm,
    smul_comm ((k + 1 : ℝ)⁻¹)]

/-- For every fixed mode `θ`, the continuous slice `{x | (x, θ) ∈ Sat(E^k_Π)}` is convex. -/
theorem convex_modeSlice_boundedExp {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (k : ℕ) (P : Set (Fin n → ℝ))
    (hP : Cslib.Polyhedra.IsPolytope P) (θ : Fin m) :
    Convex ℝ {x : Fin n → ℝ |
      (x, θ) ∈ satSet J (extendedLabeling J BL) (.atom (.boundedExp k P hP))} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, mem_satSet_boundedExp_iff] at hx hy ⊢
  rw [cesaroFirstMoment_linear]
  exact hP.convex hx hy ha hb hab

/-- For every fixed mode `θ`, the continuous slice `{x | (x, θ) ∈ Sat(E_Π)}` is convex
(`main.tex` lines 847–852). -/
theorem convex_modeSlice_longTermExp {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (P : Set (Fin n → ℝ))
    (hP : Cslib.Polyhedra.IsPolytope P) (θ : Fin m) :
    Convex ℝ {x : Fin n → ℝ |
      (x, θ) ∈ satSet J (extendedLabeling J BL) (.atom (.longTermExp P hP))} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, mem_satSet_longTermExp_iff] at hx hy ⊢
  rcases hx with ⟨yx, hyxP, hyxLim⟩
  rcases hy with ⟨yy, hyyP, hyyLim⟩
  refine ⟨a • yx + b • yy, hP.convex hyxP hyyP ha hb hab, ?_⟩
  have hcomb := (hyxLim.const_smul a).add (hyyLim.const_smul b)
  refine hcomb.congr fun k ↦ ?_
  exact (cesaroFirstMoment_linear J θ k a b x y).symm

/-! ### 7. Section 4.1 Second-Moment Model Checking (`V^k_Ξ` and `V_Ξ`, `main.tex` lines 882–900) -/

/-- **Section 4.1 bounded second-moment theorem (`main.tex` lines 896–899)**:
the satisfaction set of `V^k_Ξ` is computed by averaging `T_J^i` for `i = 0, …, k`, applying
`vech ∘ unvec ∘ blockSum` to `e_θ ⊗ vec(x xᵀ)`, and testing membership in `Ξ`. -/
theorem sat_boundedVar_eq {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (k : ℕ) (Ξ : Set (LowerTriIdx n → ℝ))
    (hΞ : Cslib.Polyhedra.IsPolytope Ξ) :
    satSet J (extendedLabeling J BL) (.atom (.boundedVar k Ξ hΞ)) =
      {s : MJLSState m n |
        matVech (matUnvec (blockSum ((((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1),
          J.secondMomentOp ^ i) *ᵥ modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1))))) ∈
            Ξ} := by
  ext s
  rw [mem_satSet_boundedVar_iff]
  have hEq : J.cesaroSecondMoment s k =
      matUnvec (blockSum ((((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), J.secondMomentOp ^ i) *ᵥ
        modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1)))) := by
    unfold MJLS.cesaroSecondMoment
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec, blockSum_smul, blockSum_sum]
    ext i j
    simp only [matUnvec_apply, Matrix.smul_apply, Matrix.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h := congrFun (J.matVec_secondMoment_eq_blockSum_secondMomentOp_pow s t) (i, j)
    rwa [matVec_apply] at h
  rw [hEq]
  rfl

/-- Adapted Algorithm 1 for long-run second moments (`main.tex` Section 4.1, lines 889–895):
replaces `B_J` with `T_J`, `e_θ ⊗ x` with `e_θ ⊗ vec(x xᵀ)`, and `sum^{mn}_n` with
`vech ∘ unvec ∘ sum^{mn²}_{n²}`. -/
noncomputable def MJLS.satV {m n : ℕ} (J : MJLS m n) (Ξ : Set (LowerTriIdx n → ℝ)) :
    Set (MJLSState m n) :=
  let _ := Classical.dec (realSpectralRadius J.secondMomentOp < 1)
  let _ := Classical.dec J.complexSecondMomentOp.IsDiagonalizable
  let _ := Classical.dec ((0 : LowerTriIdx n → ℝ) ∈ Ξ)
  let Ξ' : Set (Fin (Fintype.card (LowerTriIdx n)) → ℝ) :=
    {z | (fun p ↦ z (lowerTriEquiv n p)) ∈ Ξ}
  if realSpectralRadius J.secondMomentOp < 1 then
    if (0 : LowerTriIdx n → ℝ) ∈ Ξ then Set.univ else ∅
  else if hdiag : J.complexSecondMomentOp.IsDiagonalizable then
    let u : GL (Fin (m * (n * n))) ℂ := Classical.choose (Matrix.isDiagonalizable_iff.mp hdiag)
    let lam : Fin (m * (n * n)) → ℂ :=
      Classical.choose (Classical.choose_spec (Matrix.isDiagonalizable_iff.mp hdiag))
    let M : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ := u
    let U : Set (Fin (m * (n * n)) → ℂ) :=
      {a | ∃ s : MJLSState m n, complexModeKronSecondVec s = M *ᵥ a}
    let V : Set (Fin (m * (n * n)) → ℂ) := U ∩ {a | ∀ lam₀ : ℂ, 1 < ‖lam₀‖ →
      let _ := Classical.decEq ℂ
      ∑ j : Fin (m * (n * n)) with lam j = lam₀,
        a j • complexSecondMomentProj m n (M.col j) = 0}
    let W : Set (Fin (m * (n * n)) → ℂ) := V ∩ {a | ∃ z ∈ Ξ',
      let _ := Classical.decEq ℂ
      ∑ j : Fin (m * (n * n)) with lam j = 1,
        a j • complexSecondMomentProj m n (M.col j) = fun idx ↦ Complex.ofReal (z idx)}
    {s : MJLSState m n | ∃ a ∈ W, complexModeKronSecondVec s = M *ᵥ a}
  else
    let hex := Matrix.exists_jordanBlockMatrix_complex J.complexSecondMomentOp
    let sizes := Classical.choose (Classical.choose_spec hex)
    let hsum := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    let eigs :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
    let S := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))))
    {s : MJLSState m n |
      (repairedJordanSymEval sizes eigs hsum S
        (complexSecondMomentProj m n) (complexModeKronSecondVec s)).memRealSet Ξ'}

/-- **Section 4.1 long-run second-moment correctness theorem**:
the satisfaction set of `V_Ξ` coincides with the adapted Algorithm 1 procedure `J.satV Ξ`. -/
theorem sat_longTermVar_eq_satV {m n : ℕ} {APx APθ : Type u} (J : MJLS m n)
    (BL : BaseLabeling m n APx APθ) (Ξ : Set (LowerTriIdx n → ℝ))
    (hΞ : Cslib.Polyhedra.IsPolytope Ξ) :
    satSet J (extendedLabeling J BL) (.atom (.longTermVar Ξ hΞ)) = J.satV Ξ := by
  classical
  unfold MJLS.satV
  split_ifs with hρ h0 hdiag
  · exact sat_longTermVar_eq_univ_of_isMeanSquareStable BL
      (J.isMeanSquareStable_iff_realSpectralRadius_lt_one.mpr hρ) hΞ h0
  · ext s
    rw [mem_satSet_longTermVar_iff, J.hasLongTermVarIn_iff_tendsto_matVech]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨z, hzΞ, hzLim⟩
    have hMSS := J.isMeanSquareStable_iff_realSpectralRadius_lt_one.mpr hρ
    have h0Lim : Tendsto (fun k ↦ matVech (J.cesaroSecondMoment s k)) atTop (𝓝 0) := by
      have hM0 : Tendsto (J.cesaroSecondMoment s) atTop (𝓝 0) := by
        rw [tendsto_matrix_nhds_iff]
        intro i j
        have hij := tendsto_matrix_nhds_iff.mp (hMSS.tendsto_zero s) i j
        have hc := (Filter.Tendsto.cesaro_smul hij).comp (tendsto_add_atTop_nat 1)
        refine hc.congr fun k ↦ ?_
        simp [MJLS.cesaroSecondMoment, Matrix.smul_apply, Matrix.sum_apply]
      rw [tendsto_pi_nhds]
      intro p
      have h1 := tendsto_matrix_nhds_iff.mp hM0 p.1.1 p.1.2
      simpa only [matVech_apply, Matrix.zero_apply, Pi.zero_apply] using h1
    have hz0 : z = 0 := tendsto_nhds_unique hzLim h0Lim
    exact h0 (hz0 ▸ hzΞ)
  · ext s
    rw [mem_satSet_longTermVar_iff, J.hasLongTermVarIn_iff_tendsto_matVech]
    set u : GL (Fin (m * (n * n))) ℂ := Classical.choose (Matrix.isDiagonalizable_iff.mp hdiag)
    set lam : Fin (m * (n * n)) → ℂ :=
      Classical.choose (Classical.choose_spec (Matrix.isDiagonalizable_iff.mp hdiag))
    have hu :
        ((u⁻¹ : GL (Fin (m * (n * n))) ℂ) : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ) *
        J.complexSecondMomentOp * (u : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ) =
        Matrix.diagonal lam :=
      Classical.choose_spec (Classical.choose_spec (Matrix.isDiagonalizable_iff.mp hdiag))
    have heig : ∀ j, J.complexSecondMomentOp *ᵥ
        (u : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ).col j =
        lam j • (u : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ).col j :=
      mulVec_col_of_diag hu
    change (∃ z ∈ Ξ, Tendsto (fun k ↦ matVech (J.cesaroSecondMoment s k)) atTop (𝓝 z)) ↔
      ∃ a, (((∃ s', complexModeKronSecondVec s' =
        (u : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ) *ᵥ a) ∧
        (∀ lam₀ : ℂ, 1 < ‖lam₀‖ →
          ∑ j : Fin (m * (n * n)) with lam j = lam₀,
            a j • complexSecondMomentProj m n
              ((u : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ).col j) = 0)) ∧
        (∃ z : Fin (Fintype.card (LowerTriIdx n)) → ℝ,
          (fun p ↦ z (lowerTriEquiv n p)) ∈ Ξ ∧
          ∑ j : Fin (m * (n * n)) with lam j = 1,
            a j • complexSecondMomentProj m n
              ((u : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ).col j) =
              fun idx ↦ Complex.ofReal (z idx))) ∧
      complexModeKronSecondVec s = (u : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ) *ᵥ a
    constructor
    · rintro ⟨z, hzΞ, hzLim⟩
      let a : Fin (m * (n * n)) → ℂ :=
        ((u⁻¹ : GL (Fin (m * (n * n))) ℂ) : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ) *ᵥ
          complexModeKronSecondVec s
      have ha : complexModeKronSecondVec s =
          (u : Matrix (Fin (m * (n * n))) (Fin (m * (n * n))) ℂ) *ᵥ a := by
        dsimp [a]
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      have hC := (tendsto_matVech_cesaroSecondMoment_iff_complex J s z).mp hzLim
      have hiff := (tendsto_cesaro_linMap_pow_of_eigenbasis_iff heig (complexSecondMomentProj m n)
        ha (fun idx ↦ Complex.ofReal (z ((lowerTriEquiv n).symm idx)))).mp hC
      refine ⟨a, ⟨⟨⟨s, ha⟩, hiff.1⟩, ⟨fun idx ↦ z ((lowerTriEquiv n).symm idx), ?_, hiff.2⟩⟩, ha⟩
      simpa using hzΞ
    · rintro ⟨a, ⟨⟨_, hvanish⟩, ⟨z', hz'Ξ, hlim1⟩⟩, ha⟩
      let z : LowerTriIdx n → ℝ := fun p ↦ z' (lowerTriEquiv n p)
      refine ⟨z, hz'Ξ, (tendsto_matVech_cesaroSecondMoment_iff_complex J s z).mpr ?_⟩
      have hzeq : (fun idx ↦ Complex.ofReal (z ((lowerTriEquiv n).symm idx))) =
          fun idx ↦ Complex.ofReal (z' idx) := by
        ext idx; simp [z]
      rw [hzeq]
      exact (tendsto_cesaro_linMap_pow_of_eigenbasis_iff heig (complexSecondMomentProj m n) ha
        (fun idx ↦ Complex.ofReal (z' idx))).mpr ⟨hvanish, hlim1⟩
  · ext s
    rw [mem_satSet_longTermVar_iff, J.hasLongTermVarIn_iff_tendsto_matVech]
    set hex := Matrix.exists_jordanBlockMatrix_complex J.complexSecondMomentOp
    set k := Classical.choose hex
    set sizes := Classical.choose (Classical.choose_spec hex)
    set hsum := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    set eigs :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
    set S := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))))
    have hspec := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))))
    have hS : IsUnit S := hspec.2.1
    have hJ : J.complexSecondMomentOp = S * Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹ :=
      hspec.2.2
    let Ξ' : Set (Fin (Fintype.card (LowerTriIdx n)) → ℝ) :=
      {z | (fun p ↦ z (lowerTriEquiv n p)) ∈ Ξ}
    change (∃ z ∈ Ξ, Tendsto (fun k ↦ matVech (J.cesaroSecondMoment s k)) atTop (𝓝 z)) ↔
      (repairedJordanSymEval sizes eigs hsum S
        (complexSecondMomentProj m n) (complexModeKronSecondVec s)).memRealSet Ξ'
    unfold SymVec.memRealSet repairedJordanSymEval
    dsimp only
    constructor
    · rintro ⟨z, hzΞ, hzLim⟩
      have hC := (tendsto_matVech_cesaroSecondMoment_iff_complex J s z).mp hzLim
      have hiff := (tendsto_cesaro_linMap_pow_iff hS hJ (complexSecondMomentProj m n)
        (complexModeKronSecondVec s)
        (fun idx ↦ Complex.ofReal (z ((lowerTriEquiv n).symm idx)))).mp hC
      refine ⟨fun p ↦ ?_, ⟨fun idx ↦ z ((lowerTriEquiv n).symm idx), by simpa [Ξ'] using hzΞ,
        hiff.2⟩⟩
      split_ifs with hdiv
      · exact hiff.1 p.1 p.2 hdiv
      · rfl
    · rintro ⟨hvanish, ⟨z', hz'Ξ, hlim10⟩⟩
      let z : LowerTriIdx n → ℝ := fun p ↦ z' (lowerTriEquiv n p)
      refine ⟨z, hz'Ξ, (tendsto_matVech_cesaroSecondMoment_iff_complex J s z).mpr ?_⟩
      have hzeq : (fun idx ↦ Complex.ofReal (z ((lowerTriEquiv n).symm idx))) =
          fun idx ↦ Complex.ofReal (z' idx) := by
        ext idx; simp [z]
      rw [hzeq]
      refine (tendsto_cesaro_linMap_pow_iff hS hJ (complexSecondMomentProj m n)
        (complexModeKronSecondVec s) (fun idx ↦ Complex.ofReal (z' idx))).mpr
        ⟨fun lam d hdiv ↦ ?_, hlim10⟩
      have h := hvanish (lam, d)
      simpa [hdiv] using h

end Papers.arxiv_2606_24880
