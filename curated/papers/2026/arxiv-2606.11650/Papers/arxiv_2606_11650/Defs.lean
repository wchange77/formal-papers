module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Handi Zhang, Adrienne M. Propp, Brooks
   Kinch, Houman Owhadi, Nathaniel Trask, "Structure-Preserving Neural Surrogates with Tractable
   Uncertainty Quantification", arXiv:2606.11650 (v1), https://arxiv.org/abs/2606.11650.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.HDiv
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Partition-of-Unity Whitney Forms and Coarse $H(\mathrm{div})$--$L^2$ Spaces

This module formalizes the mixed $H(\mathrm{div})$--$L^2$ variational and lowest-order
Raviart--Thomas preliminaries together with the data-driven partition-of-unity (PoU) Whitney
coarse 0-forms, interior and boundary coarse 1-forms, and reduced finite element subspaces from
`arXiv:2606.11650v1`.

All vector flux fields live in the canonical Sobolev space `SobolevDiv.HDiv volume Ω` and all
scalar fields live in `MeasureTheory.Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))`.

## Main declarations

* `Papers.arxiv_2606_11650.IsMixedWeakEllipticSolution`,
  `Papers.arxiv_2606_11650.IsMixedWeakEllipticSolution.div_eq`,
  `Papers.arxiv_2606_11650.mem_localRTSpace_zero_iff`: mixed $H(\mathrm{div})$--$L^2$ weak
  formulation and affine characterization $\mathbf{v}(x) = \mathbf{a} + p\,\mathbf{x}$ of
  `FiniteElement.localRTSpace d 0`.
* `Papers.arxiv_2606_11650.IsPoUWeightMatrix`, `Papers.arxiv_2606_11650.fineScalarSpace`,
  `Papers.arxiv_2606_11650.fineFluxSpace`: fine $dgP_0$ and $\mathrm{RT}_0$ spans and PoU weight
  matrices.
* `Papers.arxiv_2606_11650.coarseZeroForm`, `Papers.arxiv_2606_11650.coarseScalarSpace`,
  `Papers.arxiv_2606_11650.sum_coarseZeroForm_eq`,
  `Papers.arxiv_2606_11650.coarseScalarSpace_le_fineScalarSpace`: coarse 0-forms, partition of
  unity, and coarse $P_0$ subspace inclusion.
* `Papers.arxiv_2606_11650.CoarseIntIdx`, `Papers.arxiv_2606_11650.CoarseBdryIdx`,
  `Papers.arxiv_2606_11650.CoarseEdgeIdx`, `Papers.arxiv_2606_11650.coarseInteriorPairForm`,
  `Papers.arxiv_2606_11650.coarseInteriorOneForm`,
  `Papers.arxiv_2606_11650.coarseBoundaryOneForm`, `Papers.arxiv_2606_11650.coarseOneForm`,
  `Papers.arxiv_2606_11650.coarseFluxSpace`, `Papers.arxiv_2606_11650.card_coarseEdgeIdx`,
  `Papers.arxiv_2606_11650.coarseFluxSpace_le_fineFluxSpace`,
  `Papers.arxiv_2606_11650.coarseInteriorPairForm_eq_double_sum`: interior and boundary coarse
  1-forms, degree-of-freedom count $\binom{N_0}{2} + r N_0$, subspace inclusion, and equivalence
  with the antisymmetric double-sum Whitney form.

## Source correspondence

* `main.tex` (`arXiv:2606.11650v1`):
  * `\label{eq:mixed_weak_integral}` (`main.tex:213-223`) and `main.tex:240-247`:
    `IsMixedWeakEllipticSolution`, `IsMixedWeakEllipticSolution.div_eq`,
    `mem_localRTSpace_zero_iff`.
  * `\label{eq:fine_space}` (`main.tex:325-330`) and `\label{eq:W}` (`main.tex:335-337`):
    `fineScalarSpace`, `fineFluxSpace`, `IsPoUWeightMatrix`.
  * `\label{prop:coarse_0forms}`, `\label{eq:coarse_0form}` (`main.tex:339-357`):
    `coarseZeroForm`, `coarseScalarSpace`, `sum_coarseZeroForm_eq`,
    `sum_coarseZeroForm_eq_unit`, `coarseScalarSpace_le_fineScalarSpace`.
  * `\label{prop:coarse_1forms}`, `\label{eq:psi1_bc}`
    (`main.tex:359-391`): `CoarseIntIdx`, `CoarseBdryIdx`, `CoarseEdgeIdx`, `bdryEdgeGroup`,
    `pairwiseDisjoint_bdryEdgeGroup`, `biUnion_bdryEdgeGroup_eq_univ`,
    `coarseInteriorOneForm`, `coarseBoundaryOneForm`, `coarseOneForm`, `coarseFluxSpace`,
    `card_coarseEdgeIdx`, `coarseFluxSpace_le_fineFluxSpace`.
  * `\label{remark:coarse_1forms}` (`main.tex:392-408`) and `main.tex:505`:
    `coarseInteriorPairForm_swap`, `div_coarseInteriorPairForm_swap`, `fineEdgePairBasis`,
    `coarseInteriorPairForm_eq_double_sum`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for later sections).
-/

public section

namespace Papers.arxiv_2606_11650

open MeasureTheory TopologicalSpace SobolevDiv FiniteElement Matrix
open scoped InnerProductSpace

/-! ### 1. Mixed $H(\mathrm{div})$--$L^2$ Weak System and Local $\mathrm{RT}_0$ Polynomials -/

section MixedPreliminaries

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Domain-restricted scalar `L^2(Ω)` space on `Ω : Opens (EuclideanSpace ℝ (Fin d))`. -/
abbrev DomainL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Domain-restricted vector `[L^2(Ω)]^d` space on `Ω : Opens (EuclideanSpace ℝ (Fin d))`. -/
abbrev DomainVecL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Weak mixed elliptic variational formulation on `HDiv volume Ω × DomainL2 Ω` with inverse
diffusion operator `Kinv`, weak Dirichlet boundary functional `gD`, and source `f`. -/
def IsMixedWeakEllipticSolution
    (Kinv : DomainVecL2 Ω →L[ℝ] DomainVecL2 Ω) (gD : HDiv volume Ω →L[ℝ] ℝ)
    (f : DomainL2 Ω) (F : HDiv volume Ω) (u : DomainL2 Ω) : Prop :=
  (∀ v : HDiv volume Ω, ⟪Kinv (HDiv.field F), HDiv.field v⟫_ℝ - ⟪u, HDiv.div v⟫_ℝ = -gD v) ∧
    ∀ q : DomainL2 Ω, ⟪HDiv.div F, q⟫_ℝ = ⟪f, q⟫_ℝ

theorem isMixedWeakEllipticSolution_def
    (Kinv : DomainVecL2 Ω →L[ℝ] DomainVecL2 Ω) (gD : HDiv volume Ω →L[ℝ] ℝ)
    (f : DomainL2 Ω) (F : HDiv volume Ω) (u : DomainL2 Ω) :
    IsMixedWeakEllipticSolution Kinv gD f F u =
      ((∀ v : HDiv volume Ω, ⟪Kinv (HDiv.field F), HDiv.field v⟫_ℝ - ⟪u, HDiv.div v⟫_ℝ = -gD v) ∧
        ∀ q : DomainL2 Ω, ⟪HDiv.div F, q⟫_ℝ = ⟪f, q⟫_ℝ) := by rfl

@[simp, grind =]
theorem isMixedWeakEllipticSolution_iff
    {Kinv : DomainVecL2 Ω →L[ℝ] DomainVecL2 Ω} {gD : HDiv volume Ω →L[ℝ] ℝ}
    {f : DomainL2 Ω} {F : HDiv volume Ω} {u : DomainL2 Ω} :
    IsMixedWeakEllipticSolution Kinv gD f F u ↔
      (∀ v : HDiv volume Ω, ⟪Kinv (HDiv.field F), HDiv.field v⟫_ℝ - ⟪u, HDiv.div v⟫_ℝ = -gD v) ∧
        ∀ q : DomainL2 Ω, ⟪HDiv.div F, q⟫_ℝ = ⟪f, q⟫_ℝ := by rfl

/-- Testing the weak conservation law against all `q ∈ L^2(Ω)` enforces strong `L^2(Ω)` flux
conservation `HDiv.div F = f`. -/
theorem IsMixedWeakEllipticSolution.div_eq
    {Kinv : DomainVecL2 Ω →L[ℝ] DomainVecL2 Ω} {gD : HDiv volume Ω →L[ℝ] ℝ}
    {f : DomainL2 Ω} {F : HDiv volume Ω} {u : DomainL2 Ω}
    (h : IsMixedWeakEllipticSolution Kinv gD f F u) :
    HDiv.div F = f :=
  ext_inner_right ℝ h.2

private lemma eq_C_coeff_zero_of_totalDegree_eq_zero {d : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.totalDegree ≤ 0) : q = MvPolynomial.C (q.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm]
    by_contra hne
    have hdeg : m.sum (fun _ e ↦ e) ≤ 0 :=
      (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e)
        (MvPolynomial.mem_support_iff.mpr hne)).trans hq
    exact hm (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun i hi ↦ by
      have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : m i ≤ m.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega))

/-- Lowest-order polynomial Raviart--Thomas characterization: a polynomial vector field belongs to
`FiniteElement.localRTSpace d 0` if and only if it has the affine form `v_i(x) = a_i + p x_i` for a
constant vector `a : Fin d → ℝ` and a constant scalar `p : ℝ`. -/
theorem mem_localRTSpace_zero_iff {d : ℕ} {v : Fin d → MvPolynomial (Fin d) ℝ} :
    v ∈ localRTSpace d 0 ↔
      ∃ (a : Fin d → ℝ) (p : ℝ),
        ∀ i : Fin d, v i = MvPolynomial.C (a i) + MvPolynomial.C p * MvPolynomial.X i := by
  rw [mem_localRTSpace_iff]
  constructor
  · rintro ⟨w, hw, q, hq, rfl⟩
    have hqC : q = MvPolynomial.C (q.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm]
        refine hq.coeff_eq_zero fun hdeg ↦ hm ?_
        exact Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun i hi ↦ by
          have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          have hle : m i ≤ m.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
          omega)
    refine ⟨fun i ↦ (w i).coeff 0, q.coeff 0, fun i ↦ ?_⟩
    have hwi := eq_C_coeff_zero_of_totalDegree_eq_zero (mem_localBDMSpace_iff.mp hw i)
    simp [Pi.add_apply, polyMulX_apply, ← hwi, ← hqC]
  · rintro ⟨a, p, hv⟩
    refine ⟨fun i ↦ MvPolynomial.C (a i), ?_, MvPolynomial.C p, MvPolynomial.isHomogeneous_C _ _,
      ?_⟩
    · rw [mem_localBDMSpace_iff]
      intro i
      simp [MvPolynomial.totalDegree_C]
    · ext i m
      simp [hv i, polyMulX_apply]

end MixedPreliminaries

/-! ### 2. Fine Spaces, PoU Weights, and Coarse 0-Forms -/

section CoarseZeroForms

variable {d N₀ : ℕ} {Cell IntEdge BdryEdge : Type*}
variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Fine-scale piecewise-constant scalar space `Q_h^f = span {φ_a^{P_0} : a ∈ Cell}` inside
`L^2(Ω)`. -/
noncomputable def fineScalarSpace (φ0 : Cell → DomainL2 Ω) : Submodule ℝ (DomainL2 Ω) :=
  Submodule.span ℝ (Set.range φ0)

theorem fineScalarSpace_def (φ0 : Cell → DomainL2 Ω) :
    fineScalarSpace φ0 = Submodule.span ℝ (Set.range φ0) := by rfl

/-- Fine-scale lowest-order Raviart--Thomas flux space `V_h^f = span {φ_e^{RT} : e ∈ E_h}` inside
`HDiv volume Ω`, spanned by interior and boundary fine-edge basis functions. -/
noncomputable def fineFluxSpace
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    Submodule ℝ (HDiv volume Ω) :=
  Submodule.span ℝ (Set.range (Sum.elim φInt φBdry))

theorem fineFluxSpace_def
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    fineFluxSpace φInt φBdry = Submodule.span ℝ (Set.range (Sum.elim φInt φBdry)) := by rfl

/-- Partition-of-unity (PoU) weight matrix condition: `W_{i,a} ≥ 0` for all `(i, a)` and
`∑_{i=1}^{N_0} W_{i,a} = 1` on every fine cell `a`. -/
def IsPoUWeightMatrix (W : Matrix (Fin N₀) Cell ℝ) : Prop :=
  (∀ i : Fin N₀, ∀ a : Cell, 0 ≤ W i a) ∧ ∀ a : Cell, ∑ i : Fin N₀, W i a = 1

theorem isPoUWeightMatrix_def (W : Matrix (Fin N₀) Cell ℝ) :
    IsPoUWeightMatrix W =
      ((∀ i : Fin N₀, ∀ a : Cell, 0 ≤ W i a) ∧ ∀ a : Cell, ∑ i : Fin N₀, W i a = 1) := by rfl

@[simp, grind =]
theorem isPoUWeightMatrix_iff {W : Matrix (Fin N₀) Cell ℝ} :
    IsPoUWeightMatrix W ↔
      (∀ i : Fin N₀, ∀ a : Cell, 0 ≤ W i a) ∧ ∀ a : Cell, ∑ i : Fin N₀, W i a = 1 := by rfl

theorem IsPoUWeightMatrix.nonneg {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W)
    (i : Fin N₀) (a : Cell) : 0 ≤ W i a := hW.1 i a

theorem IsPoUWeightMatrix.col_sum_eq_one {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W)
    (a : Cell) : ∑ i : Fin N₀, W i a = 1 := hW.2 a

theorem IsPoUWeightMatrix.entry_le_one {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W)
    (i : Fin N₀) (a : Cell) : W i a ≤ 1 := by
  rw [← hW.col_sum_eq_one a]
  exact Finset.single_le_sum (fun j _ ↦ hW.nonneg j a) (Finset.mem_univ i)

/-- Coarse 0-form basis element `ψ_i^0 = ∑_{a ∈ Cell} W_{i,a} φ_a^{P_0}` in `L^2(Ω)`. -/
noncomputable def coarseZeroForm [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (i : Fin N₀) : DomainL2 Ω :=
  ∑ a : Cell, W i a • φ0 a

theorem coarseZeroForm_def [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) :
    coarseZeroForm W φ0 = fun i ↦ ∑ a : Cell, W i a • φ0 a := by rfl

@[simp, grind =]
theorem coarseZeroForm_apply [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (i : Fin N₀) :
    coarseZeroForm W φ0 i = ∑ a : Cell, W i a • φ0 a := by rfl

/-- Coarse scalar `P_0` space `Q_h^c = W^0 = span {ψ_i^0}_{i=1}^{N_0}` inside `L^2(Ω)`. -/
noncomputable def coarseScalarSpace [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) : Submodule ℝ (DomainL2 Ω) :=
  Submodule.span ℝ (Set.range (coarseZeroForm W φ0))

theorem coarseScalarSpace_def [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) :
    coarseScalarSpace W φ0 = Submodule.span ℝ (Set.range (coarseZeroForm W φ0)) := by rfl

theorem coarseZeroForm_mem_coarseScalarSpace [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (i : Fin N₀) :
    coarseZeroForm W φ0 i ∈ coarseScalarSpace W φ0 :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Partition-of-unity summation identity for coarse 0-forms: if the columns of `W` sum to `1`,
then `∑_i ψ_i^0 = ∑_a φ_a^{P_0}`. -/
theorem sum_coarseZeroForm_eq [Fintype Cell]
    {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W) (φ0 : Cell → DomainL2 Ω) :
    ∑ i : Fin N₀, coarseZeroForm W φ0 i = ∑ a : Cell, φ0 a := by
  simp_rw [coarseZeroForm_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_smul, hW.col_sum_eq_one a, one_smul]

/-- Coarse 0-form partition-of-unity property: when the fine scalar basis sums to `oneΩ` and `W`
is a PoU weight matrix, the coarse 0-forms sum to `oneΩ`. -/
theorem sum_coarseZeroForm_eq_unit [Fintype Cell]
    {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W)
    {φ0 : Cell → DomainL2 Ω} {oneΩ : DomainL2 Ω} (hφ : ∑ a : Cell, φ0 a = oneΩ) :
    ∑ i : Fin N₀, coarseZeroForm W φ0 i = oneΩ :=
  (sum_coarseZeroForm_eq hW φ0).trans hφ

/-- Coarse scalar subspace inclusion `Q_h^c = W^0 ≤ Q_h^f`. -/
theorem coarseScalarSpace_le_fineScalarSpace [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) :
    coarseScalarSpace W φ0 ≤ fineScalarSpace φ0 := by
  rw [coarseScalarSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [coarseZeroForm_apply]
  exact Submodule.sum_mem _ fun a _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end CoarseZeroForms

/-! ### 3. Interior and Boundary Coarse 1-Forms and Whitney Double-Sum Equivalence -/

section CoarseOneForms

/-- Index type `{p : Fin N₀ × Fin N₀ // p.1 < p.2}` of oriented coarse interior 1-forms `(i, j)`
with `1 ≤ i < j ≤ N_0`. -/
abbrev CoarseIntIdx (N₀ : ℕ) : Type := {p : Fin N₀ × Fin N₀ // p.1 < p.2}

/-- Index type `Fin N₀ × Fin r` of coarse boundary 1-forms `(i, γ)` across `N_0` PoU components and
`r` disjoint boundary groups. -/
abbrev CoarseBdryIdx (N₀ r : ℕ) : Type := Fin N₀ × Fin r

/-- Combined index type of all interior and boundary coarse 1-form degrees of freedom. -/
abbrev CoarseEdgeIdx (N₀ r : ℕ) : Type := CoarseIntIdx N₀ ⊕ CoarseBdryIdx N₀ r

/-- The number of interior coarse 1-form indices `{p : Fin N₀ × Fin N₀ // p.1 < p.2}` equals
`N₀.choose 2`. -/
theorem card_coarseIntIdx (N₀ : ℕ) : Fintype.card (CoarseIntIdx N₀) = N₀.choose 2 := by
  induction N₀ with
  | zero =>
    have : IsEmpty (CoarseIntIdx 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | succ m ih =>
    suffices h : CoarseIntIdx (m + 1) ≃ CoarseIntIdx m ⊕ Fin m by
      rw [Fintype.card_congr h, Fintype.card_sum, Fintype.card_fin, ih]
      simpa [Nat.choose_one_right, add_comm] using (Nat.choose_succ_succ m 1).symm
    refine
      { toFun := fun p ↦
          if hlast : p.1.2 = Fin.last m then
            Sum.inr ⟨p.1.1.1, by
              have hlt : p.1.1.1 < p.1.2.1 := p.2
              have heq : p.1.2.1 = m := congrArg Fin.val hlast
              omega⟩
          else
            Sum.inl ⟨(⟨p.1.1.1, by
                have hlt1 : p.1.1.1 < p.1.2.1 := p.2
                have hlt2 : p.1.2.1 < m + 1 := p.1.2.2
                have hne : p.1.2.1 ≠ m := fun heq ↦ hlast (Fin.ext heq)
                omega⟩,
              ⟨p.1.2.1, by
                have hlt2 : p.1.2.1 < m + 1 := p.1.2.2
                have hne : p.1.2.1 ≠ m := fun heq ↦ hlast (Fin.ext heq)
                omega⟩), p.2⟩
        invFun := Sum.elim
          (fun q ↦ ⟨(Fin.castSucc q.1.1, Fin.castSucc q.1.2), q.2⟩)
          (fun i ↦ ⟨(Fin.castSucc i, Fin.last m), Fin.castSucc_lt_last i⟩)
        left_inv := fun p ↦ by
          dsimp only
          split_ifs with hlast
          · ext <;> simp [hlast]
          · ext <;> rfl
        right_inv := fun x ↦ by
          cases x with
          | inl q =>
            have hne : Fin.castSucc q.1.2 ≠ Fin.last m := (Fin.castSucc_lt_last q.1.2).ne
            dsimp only [Sum.elim_inl]
            split_ifs with hlast
            · exact absurd hlast hne
            · rfl
          | inr i =>
            dsimp only [Sum.elim_inr]
            split_ifs with hlast
            · rfl
            · exact absurd rfl hlast }

/-- The number of boundary coarse 1-form indices `Fin N₀ × Fin r` equals `r * N₀`. -/
theorem card_coarseBdryIdx (N₀ r : ℕ) : Fintype.card (CoarseBdryIdx N₀ r) = r * N₀ := by
  simp [CoarseBdryIdx, Nat.mul_comm]

/-- Total coarse 1-form degree-of-freedom count `N_1 = N_0.choose 2 + r * N_0`. -/
theorem card_coarseEdgeIdx (N₀ r : ℕ) :
    Fintype.card (CoarseEdgeIdx N₀ r) = N₀.choose 2 + r * N₀ := by
  rw [Fintype.card_sum, card_coarseIntIdx, card_coarseBdryIdx]

variable {d N₀ r : ℕ} {Cell IntEdge BdryEdge : Type*}
variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The `γ`-th boundary fine-edge group `E_γ = {e ∈ BdryEdge | bdryGroup e = γ}`. -/
def bdryEdgeGroup [Fintype BdryEdge] (bdryGroup : BdryEdge → Fin r) (γ : Fin r) :
    Finset BdryEdge :=
  Finset.univ.filter fun e ↦ bdryGroup e = γ

theorem bdryEdgeGroup_def [Fintype BdryEdge] (bdryGroup : BdryEdge → Fin r) (γ : Fin r) :
    bdryEdgeGroup bdryGroup γ = Finset.univ.filter (fun e ↦ bdryGroup e = γ) := by rfl

@[simp, grind =]
theorem mem_bdryEdgeGroup_iff [Fintype BdryEdge] {bdryGroup : BdryEdge → Fin r} {γ : Fin r}
    {e : BdryEdge} :
    e ∈ bdryEdgeGroup bdryGroup γ ↔ bdryGroup e = γ := by
  simp [bdryEdgeGroup_def]

/-- Distinct boundary edge groups `E_γ` and `E_{γ'}` are disjoint. -/
theorem pairwiseDisjoint_bdryEdgeGroup [Fintype BdryEdge] (bdryGroup : BdryEdge → Fin r) :
    (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (bdryEdgeGroup bdryGroup) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The disjoint union of boundary fine-edge groups `E_1, …, E_r` exhausts `BdryEdge`. -/
theorem biUnion_bdryEdgeGroup_eq_univ [Fintype BdryEdge] [DecidableEq BdryEdge]
    (bdryGroup : BdryEdge → Fin r) :
    (Finset.univ : Finset (Fin r)).biUnion (bdryEdgeGroup bdryGroup) = Finset.univ := by
  ext e
  simp

/-- Antisymmetric PoU Whitney interior 1-form for an arbitrary ordered pair `(i, j)` of coarse
partitions, summing `(W_{i,K_L} W_{j,K_R} - W_{j,K_L} W_{i,K_R}) φ_e^1` over interior edges. -/
noncomputable def coarseInteriorPairForm [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (i j : Fin N₀) : HDiv volume Ω :=
  ∑ e : IntEdge,
    (W i (cellL e) * W j (cellR e) - W j (cellL e) * W i (cellR e)) • φInt e

theorem coarseInteriorPairForm_def [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (i j : Fin N₀) :
    coarseInteriorPairForm W cellL cellR φInt i j =
      ∑ e : IntEdge,
        (W i (cellL e) * W j (cellR e) - W j (cellL e) * W i (cellR e)) • φInt e := by rfl

@[simp]
theorem coarseInteriorPairForm_self [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (i : Fin N₀) :
    coarseInteriorPairForm W cellL cellR φInt i i = 0 := by
  simp [coarseInteriorPairForm_def]

/-- Antisymmetry of the coarse interior 1-form under index exchange `ψ_{ji}^1 = -ψ_{ij}^1`. -/
theorem coarseInteriorPairForm_swap [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (i j : Fin N₀) :
    coarseInteriorPairForm W cellL cellR φInt j i =
      -coarseInteriorPairForm W cellL cellR φInt i j := by
  rw [coarseInteriorPairForm_def, coarseInteriorPairForm_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← neg_smul]
  congr 1
  ring

/-- Antisymmetry of the divergence of coarse interior 1-forms under index exchange
`div ψ_{ji}^1 = -div ψ_{ij}^1`. -/
theorem div_coarseInteriorPairForm_swap [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (i j : Fin N₀) :
    HDiv.div (coarseInteriorPairForm W cellL cellR φInt j i) =
      -HDiv.div (coarseInteriorPairForm W cellL cellR φInt i j) := by
  rw [coarseInteriorPairForm_swap]
  exact (HDiv.divL (mu := volume) (Ω := Ω)).map_neg _

/-- Coarse interior 1-form basis indexed by `p : CoarseIntIdx N₀` (`1 ≤ i < j ≤ N_0`). -/
noncomputable def coarseInteriorOneForm [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (p : CoarseIntIdx N₀) : HDiv volume Ω :=
  coarseInteriorPairForm W cellL cellR φInt p.1.1 p.1.2

theorem coarseInteriorOneForm_def [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (p : CoarseIntIdx N₀) :
    coarseInteriorOneForm W cellL cellR φInt p =
      coarseInteriorPairForm W cellL cellR φInt p.1.1 p.1.2 := by rfl

@[simp, grind =]
theorem coarseInteriorOneForm_apply [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (p : CoarseIntIdx N₀) :
    coarseInteriorOneForm W cellL cellR φInt p =
      ∑ e : IntEdge,
        (W p.1.1 (cellL e) * W p.1.2 (cellR e) - W p.1.2 (cellL e) * W p.1.1 (cellR e)) •
          φInt e := by rfl

/-- Coarse boundary 1-form `ψ_{i,γ}^{1,bc} = ∑_{e ∈ E_γ} W_{i, K(e)} φ_e^1` for PoU index `i` and
boundary group `γ`. -/
noncomputable def coarseBoundaryOneForm [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (bdryGroup : BdryEdge → Fin r)
    (bdryCell : BdryEdge → Cell) (φBdry : BdryEdge → HDiv volume Ω)
    (i : Fin N₀) (γ : Fin r) : HDiv volume Ω :=
  ∑ e ∈ bdryEdgeGroup bdryGroup γ, W i (bdryCell e) • φBdry e

theorem coarseBoundaryOneForm_def [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (bdryGroup : BdryEdge → Fin r)
    (bdryCell : BdryEdge → Cell) (φBdry : BdryEdge → HDiv volume Ω)
    (i : Fin N₀) (γ : Fin r) :
    coarseBoundaryOneForm W bdryGroup bdryCell φBdry i γ =
      ∑ e ∈ bdryEdgeGroup bdryGroup γ, W i (bdryCell e) • φBdry e := by rfl

@[simp, grind =]
theorem coarseBoundaryOneForm_apply [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (bdryGroup : BdryEdge → Fin r)
    (bdryCell : BdryEdge → Cell) (φBdry : BdryEdge → HDiv volume Ω)
    (i : Fin N₀) (γ : Fin r) :
    coarseBoundaryOneForm W bdryGroup bdryCell φBdry i γ =
      ∑ e ∈ bdryEdgeGroup bdryGroup γ, W i (bdryCell e) • φBdry e := by rfl

/-- Concatenated coarse 1-form basis `ψ^1 = [ψ^{1,int}, ψ^{1,bc}]` indexed by
`CoarseEdgeIdx N₀ r`. -/
noncomputable def coarseOneForm [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    CoarseEdgeIdx N₀ r → HDiv volume Ω :=
  Sum.elim (coarseInteriorOneForm W cellL cellR φInt)
    (fun p ↦ coarseBoundaryOneForm W bdryGroup bdryCell φBdry p.1 p.2)

theorem coarseOneForm_def [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry =
      Sum.elim (coarseInteriorOneForm W cellL cellR φInt)
        (fun p ↦ coarseBoundaryOneForm W bdryGroup bdryCell φBdry p.1 p.2) := by rfl

@[simp, grind =]
theorem coarseOneForm_inl [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (p : CoarseIntIdx N₀) :
    coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry (Sum.inl p) =
      coarseInteriorOneForm W cellL cellR φInt p := by rfl

@[simp, grind =]
theorem coarseOneForm_inr [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (i : Fin N₀) (γ : Fin r) :
    coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry (Sum.inr (i, γ)) =
      coarseBoundaryOneForm W bdryGroup bdryCell φBdry i γ := by rfl

/-- Coarse `RT_0` flux subspace `V_h^c = W^1 = span {ψ_α^1}_{α=1}^{N_1}` inside `HDiv volume Ω`. -/
noncomputable def coarseFluxSpace [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    Submodule ℝ (HDiv volume Ω) :=
  Submodule.span ℝ (Set.range (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry))

theorem coarseFluxSpace_def [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry =
      Submodule.span ℝ
        (Set.range (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry)) := by rfl

theorem coarseOneForm_mem_coarseFluxSpace [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (α : CoarseEdgeIdx N₀ r) :
    coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α ∈
      coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry :=
  Submodule.subset_span ⟨α, rfl⟩

/-- Coarse flux subspace inclusion `V_h^c = W^1 ≤ V_h^f`. -/
theorem coarseFluxSpace_le_fineFluxSpace [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry ≤ fineFluxSpace φInt φBdry := by
  rw [coarseFluxSpace_def, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  cases α with
  | inl p =>
    rw [coarseOneForm_inl, coarseInteriorOneForm_apply]
    exact Submodule.sum_mem _ fun e _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl e, rfl⟩)
  | inr q =>
    rcases q with ⟨i, γ⟩
    rw [coarseOneForm_inr, coarseBoundaryOneForm_apply]
    exact Submodule.sum_mem _ fun e _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr e, rfl⟩)

/-- Edge-induced antisymmetric cell-pair flux basis `φ_{a,b}^{RT_0}` assigning `+φ_e^1` to
`(K_L(e), K_R(e))`, `-φ_e^1` to `(K_R(e), K_L(e))`, and `0` to non-adjacent cell pairs. -/
noncomputable def fineEdgePairBasis [Fintype IntEdge] [DecidableEq Cell]
    (cellL cellR : IntEdge → Cell) (φInt : IntEdge → HDiv volume Ω) (a b : Cell) :
    HDiv volume Ω :=
  (∑ e ∈ Finset.univ.filter (fun e ↦ cellL e = a ∧ cellR e = b), φInt e) -
    ∑ e ∈ Finset.univ.filter (fun e ↦ cellR e = a ∧ cellL e = b), φInt e

theorem fineEdgePairBasis_def [Fintype IntEdge] [DecidableEq Cell]
    (cellL cellR : IntEdge → Cell) (φInt : IntEdge → HDiv volume Ω) (a b : Cell) :
    fineEdgePairBasis cellL cellR φInt a b =
      (∑ e ∈ Finset.univ.filter (fun e ↦ cellL e = a ∧ cellR e = b), φInt e) -
        ∑ e ∈ Finset.univ.filter (fun e ↦ cellR e = a ∧ cellL e = b), φInt e := by rfl

theorem fineEdgePairBasis_swap [Fintype IntEdge] [DecidableEq Cell]
    (cellL cellR : IntEdge → Cell) (φInt : IntEdge → HDiv volume Ω) (a b : Cell) :
    fineEdgePairBasis cellL cellR φInt b a = -fineEdgePairBasis cellL cellR φInt a b := by
  simp only [fineEdgePairBasis_def, neg_sub]
  congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;> ext e <;> simp [and_comm]

/-- Equivalence between the mesh-edge interior coarse 1-form formula and the antisymmetric
double sum `∑_{a,b ∈ Cell} W_{i,a} W_{j,b} φ_{a,b}^{RT_0}`. -/
theorem coarseInteriorPairForm_eq_double_sum [Fintype Cell] [DecidableEq Cell] [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (i j : Fin N₀) :
    coarseInteriorPairForm W cellL cellR φInt i j =
      ∑ a : Cell, ∑ b : Cell, (W i a * W j b) • fineEdgePairBasis cellL cellR φInt a b := by
  simp_rw [fineEdgePairBasis_def, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  have hL :
      (∑ a : Cell, ∑ b : Cell,
        ∑ e ∈ Finset.univ.filter (fun e ↦ cellL e = a ∧ cellR e = b),
          (W i a * W j b) • φInt e) =
        ∑ e : IntEdge, (W i (cellL e) * W j (cellR e)) • φInt e := by
    simp_rw [Finset.sum_filter, ite_and]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hinner : ∀ a : Cell,
        (∑ b : Cell, if cellR e = b then (W i a * W j b) • φInt e else 0) =
          (W i a * W j (cellR e)) • φInt e := fun a ↦ by
      rw [Finset.sum_ite_eq Finset.univ (cellR e) fun b ↦ (W i a * W j b) • φInt e]
      simp
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, hinner]
    rw [Finset.sum_ite_eq Finset.univ (cellL e) fun a ↦ (W i a * W j (cellR e)) • φInt e]
    simp
  have hR :
      (∑ a : Cell, ∑ b : Cell,
        ∑ e ∈ Finset.univ.filter (fun e ↦ cellR e = a ∧ cellL e = b),
          (W i a * W j b) • φInt e) =
        ∑ e : IntEdge, (W j (cellL e) * W i (cellR e)) • φInt e := by
    simp_rw [Finset.sum_filter, ite_and]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hinner : ∀ a : Cell,
        (∑ b : Cell, if cellL e = b then (W i a * W j b) • φInt e else 0) =
          (W i a * W j (cellL e)) • φInt e := fun a ↦ by
      rw [Finset.sum_ite_eq Finset.univ (cellL e) fun b ↦ (W i a * W j b) • φInt e]
      simp
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, hinner]
    rw [Finset.sum_ite_eq Finset.univ (cellR e) fun a ↦ (W i a * W j (cellL e)) • φInt e]
    simp [mul_comm]
  rw [hL, hR, ← Finset.sum_sub_distrib, coarseInteriorPairForm_def]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [sub_smul]

end CoarseOneForms

end Papers.arxiv_2606_11650
