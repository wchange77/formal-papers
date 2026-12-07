module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Robust Target
   Localization in 2D: A Value-at-Risk Approach", arXiv:2307.00548 (v1),
   https://arxiv.org/abs/2307.00548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00548.RiskPercentile

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Selector Majorization Theorem and Continuous Percentiles

Section 3.1 (`subsection:selection_problems`) of Domingos and Xavier (`arXiv:2307.00548v1`):
partitions and `M`-th selectors (`def:selection_function`), the Selector Majorization Theorem
(`thm:majorization_theorem`), necessity of boundary-agreement along selection boundaries
(`remark:necessity_of_assumption`), the canonical selection partition for `p_L` and proof that
continuous atoms satisfy boundary agreement (`lemma:percentiles_composed_continuous`), and the
1D median-like scalar localization example (`example:application_majorization`).

## Main declarations

* `Papers.arxiv_2307_00548.IsSelectionPartition`: partition of `EuclideanSpace ℝ (Fin D)` into
  `M` pairwise disjoint covering sets.
* `Papers.arxiv_2307_00548.IsMSelector`: predicate asserting `f` selects atom `f_m` on `S_m` for
  a selection partition `{S_m}`.
* `Papers.arxiv_2307_00548.selectorMajorizer`: majorizer set `Φ` consisting of stationary points
  of atoms, non-differentiable points of atoms, and pairwise coincidence sets `{x | f_{m₁} x =
  f_{m₂} x}`.
* `Papers.arxiv_2307_00548.selector_majorization`: Theorem `thm:majorization_theorem` showing
  `arg min_x f(x) ⊆ Φ` under boundary agreement `x ∈ frontier (S m₁) ∩ frontier (S m₂) →
  f_m₁ x = f_m₂ x`.
* `Papers.arxiv_2307_00548.not_selector_majorization_without_boundary_cond`: sharp counterexample
  for Remark `remark:necessity_of_assumption`.
* `Papers.arxiv_2307_00548.percentileSelectionRule`: canonical tie-breaking selection partition
  `\eqref{eqn:selection_rules}` for `p_L {f_m}`.
* `Papers.arxiv_2307_00548.percentile_boundary_agreement`: Lemma
  `lemma:percentiles_composed_continuous` showing continuous atoms satisfy boundary agreement.
* `Papers.arxiv_2307_00548.scalarLocalizationMajorizer`,
  `Papers.arxiv_2307_00548.scalar_localization_minimizer_mem`, and
  `Papers.arxiv_2307_00548.scalar_localization_min_eq`: Example
  `example:application_majorization`.

## Source correspondence

* `main_new.tex` (`arXiv:2307.00548v1`):
  - Definition `\label{def:selection_function}` / `\eqref{eqn:selection_function_2}`:
    `IsSelectionPartition`, `IsMSelector`.
  - Theorem `\label{thm:majorization_theorem}` / `\eqref{eqn:majorizer}`:
    `selectorMajorizer`, `selector_majorization`.
  - Remark `\label{remark:necessity_of_assumption}`:
    `not_selector_majorization_without_boundary_cond`.
  - Equations `\eqref{eqn:selection_rules}` and Lemma
    `\label{lemma:percentiles_composed_continuous}`: `percentileSelectionRule`,
    `isSelectionPartition_percentileSelectionRule`, `isMSelector_percentile`,
    `percentile_boundary_agreement`.
  - Example `\label{example:application_majorization}`:
    `scalarLocalizationMajorizer`, `scalar_localization_minimizer_mem`,
    `scalar_localization_min_eq`.

## Formalization Notes

* Note on `main_new.tex` line 337 (`\nexists \nabla f(x) = 0`) and line 491
  (`S_m = \{x : \nexists \nabla f_m(x) = 0\}`): typographical `= 0` / `\nexists` artifacts in the
  displayed formulas; the text immediately preceding (`\nabla f_m(x) = 0` vs `\nexists \nabla
  f_m(x)`) is unambiguous and formalized accordingly (`fderiv ℝ (f m) x = 0` vs `¬ DifferentiableAt
  ℝ (f m) x`).
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2307_00548

/-! ### Selection Functions and Majorizer Set -/

/-- A collection `{S_m}_{m : Fin M}` forms a selection partition of `EuclideanSpace ℝ (Fin D)` if
its members are pairwise disjoint and cover the ambient space. -/
def IsSelectionPartition {D M : ℕ} (S : Fin M → Set (EuclideanSpace ℝ (Fin D))) : Prop :=
  Pairwise (Function.onFun Disjoint S) ∧ ⋃ m, S m = Set.univ

/-- Definitional unfolding of `IsSelectionPartition`. -/
theorem isSelectionPartition_def {D M : ℕ} (S : Fin M → Set (EuclideanSpace ℝ (Fin D))) :
    IsSelectionPartition S = (Pairwise (Function.onFun Disjoint S) ∧ ⋃ m, S m = Set.univ) := rfl

@[simp, grind =]
theorem isSelectionPartition_iff {D M : ℕ} (S : Fin M → Set (EuclideanSpace ℝ (Fin D))) :
    IsSelectionPartition S ↔ Pairwise (Function.onFun Disjoint S) ∧ ⋃ m, S m = Set.univ :=
  Iff.rfl

/-- A function `f : ℝ^D → ℝ` is an `M`-th selector with atoms `atoms` and selection partition `S`
if `f x = atoms m x` whenever `x ∈ S m` (matching `∑ m, 1_{S_m}(x) * atoms m x`). -/
def IsMSelector {D M : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ)
    (S : Fin M → Set (EuclideanSpace ℝ (Fin D))) : Prop :=
  IsSelectionPartition S ∧ ∀ x m, x ∈ S m → f x = atoms m x

/-- Definitional unfolding of `IsMSelector`. -/
theorem isMSelector_def {D M : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ)
    (S : Fin M → Set (EuclideanSpace ℝ (Fin D))) :
    IsMSelector f atoms S = (IsSelectionPartition S ∧ ∀ x m, x ∈ S m → f x = atoms m x) := rfl

@[simp, grind =]
theorem isMSelector_iff {D M : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ)
    (S : Fin M → Set (EuclideanSpace ℝ (Fin D))) :
    IsMSelector f atoms S ↔ IsSelectionPartition S ∧ ∀ x m, x ∈ S m → f x = atoms m x := Iff.rfl

/-- Indicator-sum representation `\eqref{eqn:selection_function_2}` of an `M`-th selector. -/
theorem isMSelector_iff_indicator_sum {D M : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ)
    {S : Fin M → Set (EuclideanSpace ℝ (Fin D))} (hS : IsSelectionPartition S) :
    (∀ x m, x ∈ S m → f x = atoms m x) ↔
      ∀ x, f x = ∑ m : Fin M, (S m).indicator (fun y ↦ atoms m y) x := by
  classical
  constructor
  · intro h x
    have hx : x ∈ ⋃ m, S m := by rw [hS.2]; trivial
    rcases Set.mem_iUnion.mp hx with ⟨m₀, hm₀⟩
    rw [h x m₀ hm₀]
    symm
    rw [Finset.sum_eq_single m₀]
    · simp [hm₀]
    · intro m _ hm_ne
      have hdisj : Disjoint (S m) (S m₀) := hS.1 hm_ne
      have hm_not : x ∉ S m := fun hm ↦ Set.disjoint_left.mp hdisj hm hm₀
      simp [hm_not]
    · intro hm₀_mem; exact absurd (Finset.mem_univ m₀) hm₀_mem
  · intro h x m hm
    rw [h x, Finset.sum_eq_single m]
    · simp [hm]
    · intro m' _ hm'_ne
      have hdisj : Disjoint (S m') (S m) := hS.1 hm'_ne
      have hm'_not : x ∉ S m' := fun hm' ↦ Set.disjoint_left.mp hdisj hm' hm
      simp [hm'_not]
    · intro hm_mem; exact absurd (Finset.mem_univ m) hm_mem

/-- Boundary-agreement condition `\eqref{eqn:atoms_constant_along_boundaries}` for atoms and
selection rules `{S_m}`: whenever `m₁ ≠ m₂` and `x ∈ frontier (S m₁) ∩ frontier (S m₂)`,
`atoms m₁ x = atoms m₂ x`. -/
def BoundaryAgreement {D M : ℕ} (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ)
    (S : Fin M → Set (EuclideanSpace ℝ (Fin D))) : Prop :=
  ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ x, x ∈ frontier (S m₁) ∩ frontier (S m₂) →
    atoms m₁ x = atoms m₂ x

/-- Definitional unfolding of `BoundaryAgreement`. -/
theorem boundaryAgreement_def {D M : ℕ} (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ)
    (S : Fin M → Set (EuclideanSpace ℝ (Fin D))) :
    BoundaryAgreement atoms S =
      (∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ x, x ∈ frontier (S m₁) ∩ frontier (S m₂) →
        atoms m₁ x = atoms m₂ x) := rfl

/-- Majorizer set `\Phi` in Theorem `thm:majorization_theorem`: union of stationary points of
atoms, non-differentiable points of atoms, and pairwise coincidence loci `{x | atoms m₁ x =
atoms m₂ x}` for `m₁ < m₂`. -/
def selectorMajorizer {D M : ℕ} (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  (⋃ m : Fin M, {x | DifferentiableAt ℝ (atoms m) x ∧ fderiv ℝ (atoms m) x = 0}) ∪
    (⋃ m : Fin M, {x | ¬ DifferentiableAt ℝ (atoms m) x}) ∪
    (⋃ m₁ : Fin M, ⋃ m₂ : Fin M, ⋃ (_ : m₁ < m₂), {x | atoms m₁ x = atoms m₂ x})

/-- Definitional unfolding of `selectorMajorizer`. -/
theorem selectorMajorizer_def {D M : ℕ} (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) :
    selectorMajorizer atoms =
      (⋃ m : Fin M, {x | DifferentiableAt ℝ (atoms m) x ∧ fderiv ℝ (atoms m) x = 0}) ∪
        (⋃ m : Fin M, {x | ¬ DifferentiableAt ℝ (atoms m) x}) ∪
        (⋃ m₁ : Fin M, ⋃ m₂ : Fin M, ⋃ (_ : m₁ < m₂), {x | atoms m₁ x = atoms m₂ x}) := rfl

@[simp, grind =]
theorem mem_selectorMajorizer_iff {D M : ℕ} (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    x ∈ selectorMajorizer atoms ↔
      (∃ m, DifferentiableAt ℝ (atoms m) x ∧ fderiv ℝ (atoms m) x = 0) ∨
      (∃ m, ¬ DifferentiableAt ℝ (atoms m) x) ∨
      (∃ m₁ m₂, m₁ < m₂ ∧ atoms m₁ x = atoms m₂ x) := by
  simp only [selectorMajorizer, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop, or_assoc]

/-! ### Theorem: Selector Majorization -/

private lemma frontier_subset_iUnion_of_partition {D M : ℕ}
    {S : Fin M → Set (EuclideanSpace ℝ (Fin D))} (hS : IsSelectionPartition S)
    (m₁ : Fin M) :
    frontier (S m₁) ⊆ ⋃ (m₂ : Fin M) (_ : m₂ ≠ m₁), frontier (S m₁) ∩ frontier (S m₂) := by
  intro x hx
  have hcompl_eq : (S m₁)ᶜ = ⋃ m₂ ∈ Finset.univ.filter (fun m₂ : Fin M ↦ m₂ ≠ m₁), S m₂ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    constructor
    · intro hy
      have hyu : y ∈ ⋃ m, S m := by rw [hS.2]; trivial
      rcases Set.mem_iUnion.mp hyu with ⟨m₂, hm₂⟩
      refine ⟨m₂, ?_, hm₂⟩
      rintro rfl
      exact hy hm₂
    · rintro ⟨m₂, hne, hm₂⟩ hm₁
      exact Set.disjoint_left.mp (hS.1 hne) hm₂ hm₁
  have hx_compl : x ∈ frontier ((S m₁)ᶜ) := by
    rwa [frontier_compl]
  rw [hcompl_eq] at hx_compl
  have hx_mem := Finset.frontier_biUnion_subset (Finset.univ.filter fun m₂ : Fin M ↦ m₂ ≠ m₁) S
    hx_compl
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop] at hx_mem
  rcases hx_mem with ⟨m₂, hm₂_ne, hm₂_fr⟩
  exact Set.mem_iUnion.mpr ⟨m₂, Set.mem_iUnion.mpr ⟨hm₂_ne, hx, hm₂_fr⟩⟩

/-- **Selector Majorization Theorem** (`thm:majorization_theorem`): Let `f` be an `M`-th selector
with atoms `atoms` and selection partition `S` satisfying `BoundaryAgreement atoms S`. Then every
global minimizer `x*` of `f` lies in `selectorMajorizer atoms`. -/
theorem selector_majorization {D M : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    {S : Fin M → Set (EuclideanSpace ℝ (Fin D))}
    (hf : IsMSelector f atoms S) (hbd : BoundaryAgreement atoms S) :
    {x | IsMinOn f Set.univ x} ⊆ selectorMajorizer atoms := by
  intro x hx_min
  rw [mem_selectorMajorizer_iff]
  have hfirst : (DifferentiableAt ℝ f x ∧ fderiv ℝ f x = 0) ∨ ¬ DifferentiableAt ℝ f x := by
    by_cases hdiff : DifferentiableAt ℝ f x
    · exact Or.inl ⟨hdiff, (hx_min.isLocalMin Filter.univ_mem).fderiv_eq_zero⟩
    · exact Or.inr hdiff
  have hx_part : x ∈ ⋃ m : Fin M, S m := by
    rw [hf.1.2]; trivial
  rcases Set.mem_iUnion.mp hx_part with ⟨m, hm⟩
  have hm_cl : x ∈ closure (S m) := subset_closure hm
  have hx_cases : x ∈ interior (S m) ∨ x ∈ frontier (S m) := by
    by_cases hx_int : x ∈ interior (S m)
    · exact Or.inl hx_int
    · exact Or.inr ⟨hm_cl, hx_int⟩
  rcases hx_cases with hm_int | hm_fr
  · have hnhds : S m ∈ nhds x := mem_interior_iff_mem_nhds.mp hm_int
    have heq_loc : f =ᶠ[nhds x] atoms m := by
      filter_upwards [hnhds] with y hy
      exact hf.2 y m hy
    rcases hfirst with ⟨hdiff_f, hfderiv_f⟩ | hnotdiff_f
    · left
      refine ⟨m, heq_loc.differentiableAt_iff.mp hdiff_f, ?_⟩
      rw [← heq_loc.fderiv_eq]
      exact hfderiv_f
    · right; left
      exact ⟨m, fun hdiff_m ↦ hnotdiff_f (heq_loc.differentiableAt_iff.mpr hdiff_m)⟩
  · right; right
    have hfr := frontier_subset_iUnion_of_partition hf.1 m hm_fr
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop] at hfr
    rcases hfr with ⟨m₂, hm₂_ne, hm₁_fr, hm₂_fr⟩
    have heq_atoms := hbd m m₂ hm₂_ne.symm x ⟨hm₁_fr, hm₂_fr⟩
    rcases lt_or_gt_of_ne hm₂_ne.symm with hlt | hgt
    · exact ⟨m, m₂, hlt, heq_atoms⟩
    · exact ⟨m₂, m, hgt, heq_atoms.symm⟩

/-! ### Remark: Necessity of Boundary Agreement -/

/-- Counterexample witnessing Remark `remark:necessity_of_assumption`: for `D = 1`, `M = 2` with
`S₁ = (-∞, -3/2)`, `S₂ = [-3/2, +∞)`, `f₁(x) = |x + 2|` if `x < -1` else `0`, and
`f₂(x) = x + 1` if `x < -1/2` else `1/2`, the boundary-agreement hypothesis fails at `-3/2` and
the unique minimizer `x* = -3/2` does not belong to `selectorMajorizer atoms`. -/
theorem not_selector_majorization_without_boundary_cond :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (atoms : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (xStar : EuclideanSpace ℝ (Fin 1)),
      IsMSelector f atoms S ∧
      ¬ BoundaryAgreement atoms S ∧
      IsMinOn f Set.univ xStar ∧
      xStar ∉ selectorMajorizer atoms := by
  let f1 : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < -1 then |x 0 + 2| else 0
  let f2 : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < -(1 / 2) then x 0 + 1 else 1 / 2
  let atoms : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![f1, f2]
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
    ![{x | x 0 < -(3 / 2)}, {x | -(3 / 2) ≤ x 0}]
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < -(3 / 2) then f1 x else f2 x
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(3 / 2 : ℝ)]
  refine ⟨f, atoms, S, xStar, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · rw [Function.onFun, Set.disjoint_left]
          intro x hx1 hx2
          change x 0 < -(3 / 2) at hx1
          change -(3 / 2) ≤ x 0 at hx2
          linarith
        · rw [Function.onFun, Set.disjoint_left]
          intro x hx2 hx1
          change -(3 / 2) ≤ x 0 at hx2
          change x 0 < -(3 / 2) at hx1
          linarith
        · exact absurd rfl hij
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases lt_or_ge (x 0) (-(3 / 2)) with hlt | hge
        · exact ⟨0, hlt⟩
        · exact ⟨1, hge⟩
    · intro x m hm
      fin_cases m
      · change f x = f1 x
        simp only [f]
        split_ifs with h
        · rfl
        · exact False.elim (h hm)
      · change f x = f2 x
        simp only [f]
        split_ifs with h
        · exact False.elim (not_lt_of_ge hm h)
        · rfl
  · intro hbd
    have hx_fr0 : xStar ∈ frontier (S 0) := by
      rw [frontier_eq_closure_inter_closure]
      constructor
      · rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨WithLp.toLp 2 ![-(3 / 2) - ε / 2], ?_, ?_⟩
        · change -(3 / 2) - ε / 2 < -(3 / 2); linarith
        · have hdist : dist xStar (WithLp.toLp 2 ![-(3 / 2) - ε / 2] : EuclideanSpace ℝ (Fin 1)) <
              ε := by
            rw [EuclideanSpace.dist_eq]
            simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
              xStar, Matrix.cons_val_zero, Real.dist_eq]
            rw [show (-(3 / 2 : ℝ) - (-(3 / 2) - ε / 2)) = ε / 2 by ring, sq_abs,
              Real.sqrt_sq (half_pos hε).le]
            linarith
          exact hdist
      · exact subset_closure (by change ¬ (-(3 / 2 : ℝ) < -(3 / 2)); linarith)
    have hx_fr1 : xStar ∈ frontier (S 1) := by
      have hS1 : S 1 = (S 0)ᶜ := by
        ext y; simp [S]
      rw [hS1, frontier_compl]
      exact hx_fr0
    have heq := hbd 0 1 (by decide) xStar ⟨hx_fr0, hx_fr1⟩
    simp only [atoms, Matrix.cons_val_zero, Matrix.cons_val_one, f1, f2, xStar] at heq
    norm_num at heq
  · intro x _
    change f xStar ≤ f x
    have hxStar_val : f xStar = -(1 / 2 : ℝ) := by
      simp [f, f2, xStar]
      norm_num
    rw [hxStar_val]
    by_cases hx : x 0 < -(3 / 2)
    · have hfx : f x = f1 x := by
        simp only [f]
        split_ifs with h
        · rfl
        · exact False.elim (h hx)
      have hx1 : x 0 < -1 := by linarith
      have hf1x : f1 x = |x 0 + 2| := by
        simp only [f1]
        split_ifs with h
        · rfl
        · exact False.elim (h hx1)
      rw [hfx, hf1x]
      linarith [abs_nonneg (x 0 + 2)]
    · have hfx : f x = f2 x := by
        simp only [f]
        split_ifs with h
        · exact False.elim (hx h)
        · rfl
      rw [hfx]
      simp only [f2]
      have hx_ge : -(3 / 2 : ℝ) ≤ x 0 := not_lt.mp hx
      split_ifs <;> linarith
  · rw [mem_selectorMajorizer_iff]
    push Not
    refine ⟨?_, ?_, ?_⟩
    · intro m _ hfderiv
      fin_cases m
      · have heq : atoms 0 =ᶠ[nhds xStar] fun x ↦ x 0 + 2 := by
          have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | -2 < x 0 ∧ x 0 < -1} :=
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
              (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const)
          filter_upwards [hopen.mem_nhds (by simp [xStar]; norm_num)] with y hy
          change f1 y = y 0 + 2
          simp only [f1]
          split_ifs with h
          · exact abs_of_pos (by linarith [hy.1])
          · exact False.elim (h hy.2)
        have hderiv : fderiv ℝ (atoms 0) xStar =
            fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + 2) xStar := heq.fderiv_eq
        have hf0_eq : atoms ((fun i ↦ i) ⟨0, by decide⟩) = atoms 0 := rfl
        rw [hf0_eq] at hfderiv
        rw [hfderiv] at hderiv
        let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
        let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
        have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ p0 x + 2) p0 xStar :=
          p0.hasFDerivAt.add_const (2 : ℝ)
        have hp0_eq : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) = p0 := by
          calc
            (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) =
                fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + 2) xStar := hderiv
            _ = p0 := hf0.fderiv
        have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ L e0) hp0_eq
        simp only [zero_apply, p0, PiLp.proj_apply, e0, PiLp.single_apply] at hval
        norm_num at hval
      · have heq : atoms 1 =ᶠ[nhds xStar] fun x ↦ x 0 + 1 := by
          have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | x 0 < -(1 / 2 : ℝ)} :=
            isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const
          filter_upwards [hopen.mem_nhds (by simp [xStar]; norm_num)] with y hy
          change f2 y = y 0 + 1
          simp only [f2]
          split_ifs with h
          · rfl
          · exact False.elim (h hy)
        have hderiv : fderiv ℝ (atoms 1) xStar =
            fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + 1) xStar := heq.fderiv_eq
        have hf1_eq : atoms ((fun i ↦ i) ⟨1, by decide⟩) = atoms 1 := rfl
        rw [hf1_eq] at hfderiv
        rw [hfderiv] at hderiv
        let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
        let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
        have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ p0 x + 1) p0 xStar :=
          p0.hasFDerivAt.add_const (1 : ℝ)
        have hp0_eq : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) = p0 := by
          calc
            (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) =
                fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + 1) xStar := hderiv
            _ = p0 := hf1.fderiv
        have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ L e0) hp0_eq
        simp only [zero_apply, p0, PiLp.proj_apply, e0, PiLp.single_apply] at hval
        norm_num at hval
    · intro m
      fin_cases m
      · have heq : atoms 0 =ᶠ[nhds xStar] fun x ↦ x 0 + 2 := by
          have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | -2 < x 0 ∧ x 0 < -1} :=
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
              (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const)
          filter_upwards [hopen.mem_nhds (by simp [xStar]; norm_num)] with y hy
          change f1 y = y 0 + 2
          simp only [f1]
          split_ifs with h
          · exact abs_of_pos (by linarith [hy.1])
          · exact False.elim (h hy.2)
        let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
        exact heq.differentiableAt_iff.mpr (p0.hasFDerivAt.add_const (2 : ℝ)).differentiableAt
      · have heq : atoms 1 =ᶠ[nhds xStar] fun x ↦ x 0 + 1 := by
          have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | x 0 < -(1 / 2 : ℝ)} :=
            isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const
          filter_upwards [hopen.mem_nhds (by simp [xStar]; norm_num)] with y hy
          change f2 y = y 0 + 1
          simp only [f2]
          split_ifs with h
          · rfl
          · exact False.elim (h hy)
        let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
        exact heq.differentiableAt_iff.mpr (p0.hasFDerivAt.add_const (1 : ℝ)).differentiableAt
    · intro m₁ m₂ hlt heq
      fin_cases m₁ <;> fin_cases m₂
      · exact absurd hlt (lt_irrefl _)
      · simp only [atoms, f1, f2, xStar] at heq
        norm_num at heq
      · exact absurd hlt (by decide)
      · exact absurd hlt (lt_irrefl _)

/-! ### Lemma: Continuous Percentiles Satisfy Boundary Agreement -/

/-- Canonical tie-breaking selection partition `\eqref{eqn:selection_rules}` for the percentile
function `p_L {atoms m}`: `x ∈ S m` iff `p_L(x) = atoms m x` and `p_L(x) ≠ atoms m' x` for all
`m' < m`. -/
def percentileSelectionRule {D M : ℕ} (L : ℕ) (hL : L < M)
    (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) (m : Fin M) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {x | percentile L hL (fun j ↦ atoms j x) = atoms m x ∧
    ∀ m' : Fin M, m' < m → percentile L hL (fun j ↦ atoms j x) ≠ atoms m' x}

/-- Definitional unfolding of `percentileSelectionRule`. -/
theorem percentileSelectionRule_def {D M : ℕ} (L : ℕ) (hL : L < M)
    (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) (m : Fin M) :
    percentileSelectionRule L hL atoms m =
      {x | percentile L hL (fun j ↦ atoms j x) = atoms m x ∧
        ∀ m' : Fin M, m' < m → percentile L hL (fun j ↦ atoms j x) ≠ atoms m' x} := rfl

@[simp, grind =]
theorem mem_percentileSelectionRule_iff {D M : ℕ} (L : ℕ) (hL : L < M)
    (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin D)) :
    x ∈ percentileSelectionRule L hL atoms m ↔
      percentile L hL (fun j ↦ atoms j x) = atoms m x ∧
        ∀ m' : Fin M, m' < m → percentile L hL (fun j ↦ atoms j x) ≠ atoms m' x :=
  Iff.rfl

/-- `percentileSelectionRule L hL atoms` forms a selection partition of `EuclideanSpace ℝ (Fin D)`.
-/
theorem isSelectionPartition_percentileSelectionRule {D M : ℕ} (L : ℕ) (hL : L < M)
    (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) :
    IsSelectionPartition (percentileSelectionRule L hL atoms) := by
  constructor
  · intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx2.2 m₁ hlt hx1.1
    · exact hx1.2 m₂ hgt hx2.1
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    classical
    have hne : (Finset.univ.filter fun m : Fin M ↦
        percentile L hL (fun j ↦ atoms j x) = atoms m x).Nonempty := by
      rcases percentile_mem_range L hL (fun j ↦ atoms j x) with ⟨m, hm⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm.symm⟩⟩
    let m₀ := (Finset.univ.filter fun m : Fin M ↦
        percentile L hL (fun j ↦ atoms j x) = atoms m x).min' hne
    refine ⟨m₀, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun m' hm' hEq ↦ ?_⟩
    have hm'_mem : m' ∈ Finset.univ.filter fun m : Fin M ↦
        percentile L hL (fun j ↦ atoms j x) = atoms m x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m', hEq⟩
    exact absurd hm' (not_lt_of_ge (Finset.min'_le _ _ hm'_mem))

/-- The percentile objective `x ↦ percentile L hL (fun m ↦ atoms m x)` is an `M`-th selector
with atoms `atoms` and canonical partition `percentileSelectionRule L hL atoms`. -/
theorem isMSelector_percentile {D M : ℕ} (L : ℕ) (hL : L < M)
    (atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) :
    IsMSelector (fun x ↦ percentile L hL (fun m ↦ atoms m x)) atoms
      (percentileSelectionRule L hL atoms) :=
  ⟨isSelectionPartition_percentileSelectionRule L hL atoms, fun _ _ hm ↦ hm.1⟩

/-- **Continuous Percentile Boundary Agreement** (`lemma:percentiles_composed_continuous`):
if all atoms `atoms m` are continuous, then `atoms` satisfies `BoundaryAgreement` with respect to
`percentileSelectionRule L hL atoms`. -/
theorem percentile_boundary_agreement {D M : ℕ} (L : ℕ) (hL : L < M)
    {atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    (hcont : ∀ m, Continuous (atoms m)) :
    BoundaryAgreement atoms (percentileSelectionRule L hL atoms) := by
  intro m₁ m₂ _ x ⟨hx1, hx2⟩
  have hclosed_eq : ∀ m, IsClosed {y : EuclideanSpace ℝ (Fin D) |
      percentile L hL (fun j ↦ atoms j y) = atoms m y} := by
    intro m
    let F : Finset (Fin M) → Set (EuclideanSpace ℝ (Fin D)) := fun O ↦
      {y | (∀ j ∈ O, atoms m y ≤ atoms j y) ∧ (∀ j ∈ Oᶜ, atoms j y ≤ atoms m y)}
    have hset_eq : {y : EuclideanSpace ℝ (Fin D) |
        percentile L hL (fun j ↦ atoms j y) = atoms m y} =
        ⋃ O ∈ Finset.univ.filter (fun O : Finset (Fin M) ↦ O.card = L ∧ m ∉ O), F O := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_prop, F]
      exact (percentile_eq_iff_exists_outlierSet L hL (fun j ↦ atoms j y) m).trans (by
        simp only [and_assoc])
    rw [hset_eq]
    refine (Finset.univ.filter (fun O : Finset (Fin M) ↦ O.card = L ∧ m ∉ O) :
      Set (Finset (Fin M))).toFinite.isClosed_biUnion fun O _ ↦ ?_
    have h1 : IsClosed {y : EuclideanSpace ℝ (Fin D) | ∀ j ∈ O, atoms m y ≤ atoms j y} := by
      have heq : {y : EuclideanSpace ℝ (Fin D) | ∀ j ∈ O, atoms m y ≤ atoms j y} =
          ⋂ j ∈ (O : Set (Fin M)), {y | atoms m y ≤ atoms j y} := by
        ext y; simp
      rw [heq]
      exact isClosed_biInter fun j _ ↦ isClosed_le (hcont m) (hcont j)
    have h2 : IsClosed {y : EuclideanSpace ℝ (Fin D) | ∀ j ∈ Oᶜ, atoms j y ≤ atoms m y} := by
      have heq : {y : EuclideanSpace ℝ (Fin D) | ∀ j ∈ Oᶜ, atoms j y ≤ atoms m y} =
          ⋂ j ∈ (Oᶜ : Set (Fin M)), {y | atoms j y ≤ atoms m y} := by
        ext y; simp
      rw [heq]
      exact isClosed_biInter fun j _ ↦ isClosed_le (hcont j) (hcont m)
    exact h1.and h2
  have hsub_eq : ∀ m, frontier (percentileSelectionRule L hL atoms m) ⊆
      {y | percentile L hL (fun j ↦ atoms j y) = atoms m y} := by
    intro m
    calc
      frontier (percentileSelectionRule L hL atoms m) ⊆
          closure (percentileSelectionRule L hL atoms m) := frontier_subset_closure
      _ ⊆ closure {y | percentile L hL (fun j ↦ atoms j y) = atoms m y} :=
          closure_mono fun y hy ↦ hy.1
      _ = {y | percentile L hL (fun j ↦ atoms j y) = atoms m y} := (hclosed_eq m).closure_eq
  have h1 := hsub_eq m₁ hx1
  have h2 := hsub_eq m₂ hx2
  exact h1.symm.trans h2

/-- Corollary: for any collection of continuous atoms `atoms : Fin M → ℝ^D → ℝ`, every global
minimizer of `x ↦ percentile L hL (fun m ↦ atoms m x)` belongs to `selectorMajorizer atoms`. -/
theorem percentile_minimizer_mem_selectorMajorizer {D M : ℕ} (L : ℕ) (hL : L < M)
    {atoms : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    (hcont : ∀ m, Continuous (atoms m)) :
    {x | IsMinOn (fun y ↦ percentile L hL (fun m ↦ atoms m y)) Set.univ x} ⊆
      selectorMajorizer atoms :=
  selector_majorization (isMSelector_percentile L hL atoms)
    (percentile_boundary_agreement L hL hcont)

/-! ### Example: Scalar Robust Estimation (`example:application_majorization`) -/

/-- Majorizer set `\Phi = \{d_m\} \cup \{(d_{m_1} + d_{m_2}) / 2\}` for 1D scalar robust
percentile localization (`example:application_majorization`). -/
noncomputable def scalarLocalizationMajorizer {M : ℕ} (d : Fin M → EuclideanSpace ℝ (Fin 1)) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  Set.range d ∪
    ⋃ m₁ : Fin M, ⋃ m₂ : Fin M, ⋃ (_ : m₁ < m₂), {((1 / 2 : ℝ) • (d m₁ + d m₂))}

/-- Definitional unfolding of `scalarLocalizationMajorizer`. -/
theorem scalarLocalizationMajorizer_def {M : ℕ} (d : Fin M → EuclideanSpace ℝ (Fin 1)) :
    scalarLocalizationMajorizer d =
      Set.range d ∪
        ⋃ m₁ : Fin M, ⋃ m₂ : Fin M, ⋃ (_ : m₁ < m₂), {((1 / 2 : ℝ) • (d m₁ + d m₂))} := rfl

@[simp, grind =]
theorem mem_scalarLocalizationMajorizer_iff {M : ℕ} (d : Fin M → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ scalarLocalizationMajorizer d ↔
      (∃ m, d m = x) ∨ (∃ m₁ m₂, m₁ < m₂ ∧ (1 / 2 : ℝ) • (d m₁ + d m₂) = x) := by
  simp [scalarLocalizationMajorizer, eq_comm]

/-- For distinct 1D data points `d : Fin M → ℝ^1`, every minimizer of
`x ↦ percentile L hL (fun m ↦ ‖x - d m‖)` lies in `scalarLocalizationMajorizer d`. -/
theorem scalar_localization_minimizer_mem {M : ℕ} (L : ℕ) (hL : L < M)
    {d : Fin M → EuclideanSpace ℝ (Fin 1)} (hd : Function.Injective d) :
    {x | IsMinOn (fun y ↦ percentile L hL (fun m ↦ ‖y - d m‖)) Set.univ x} ⊆
      scalarLocalizationMajorizer d := by
  intro x hx
  have hcont : ∀ m : Fin M, Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - d m‖) :=
    fun m ↦ continuous_norm.comp (continuous_id.sub continuous_const)
  have hmem := percentile_minimizer_mem_selectorMajorizer L hL hcont hx
  rw [mem_selectorMajorizer_iff] at hmem
  rw [mem_scalarLocalizationMajorizer_iff]
  rcases hmem with ⟨m, hdiff, hfderiv⟩ | ⟨m, hnotdiff⟩ | ⟨m₁, m₂, hlt, heq⟩
  · exfalso
    have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - d m‖) = fun y ↦ |y 0 - d m 0| := by
      ext y
      have hsq : ‖y - d m‖ ^ 2 = (y 0 - d m 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    rw [hnorm_eq] at hdiff hfderiv
    by_cases hxm : x 0 = d m 0
    · let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
      let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ x + t • e0
      have hg0 : g 0 = x := by simp [g]
      have hg : DifferentiableAt ℝ g 0 :=
        (differentiableAt_const x).add (differentiableAt_id.smul_const e0)
      have hdiff' : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0 - d m 0|) (g 0) :=
        hg0 ▸ hdiff
      have hcomp := DifferentiableAt.comp (0 : ℝ) hdiff' hg
      have hline : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) (0 : ℝ) := by
        convert hcomp using 1
        ext t
        simp [g, e0, hxm]
      exact not_differentiableAt_abs_zero hline
    · rcases lt_or_gt_of_ne hxm with hlt0 | hgt0
      · have heq_loc : (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0 - d m 0|) =ᶠ[nhds x]
            fun y ↦ -(y 0 - d m 0) := by
          have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < d m 0} :=
            isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const
          filter_upwards [hopen.mem_nhds hlt0] with y hy
          exact abs_of_neg (sub_neg.mpr hy)
        let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
        have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(p0 y - d m 0)) (-p0) x :=
          (p0.hasFDerivAt.sub_const (d m 0)).neg
        have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦
            L (EuclideanSpace.single 0 (1 : ℝ)))
          (hfderiv.symm.trans (heq_loc.fderiv_eq.trans hf.fderiv))
        simp only [zero_apply, neg_apply, p0, PiLp.proj_apply, PiLp.single_apply] at hval
        norm_num at hval
      · have heq_loc : (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0 - d m 0|) =ᶠ[nhds x]
            fun y ↦ y 0 - d m 0 := by
          have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | d m 0 < y 0} :=
            isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          filter_upwards [hopen.mem_nhds hgt0] with y hy
          exact abs_of_pos (sub_pos.mpr hy)
        let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
        have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ p0 y - d m 0) p0 x :=
          p0.hasFDerivAt.sub_const (d m 0)
        have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦
            L (EuclideanSpace.single 0 (1 : ℝ)))
          (hfderiv.symm.trans (heq_loc.fderiv_eq.trans hf.fderiv))
        simp only [zero_apply, p0, PiLp.proj_apply, PiLp.single_apply] at hval
        norm_num at hval
  · left
    refine ⟨m, ?_⟩
    by_contra hne
    have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - d m‖) x := by
      have hsub : x - d m ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      exact (differentiableAt_id.sub (differentiableAt_const (d m))).norm ℝ hsub
    exact hnotdiff hdiff
  · right
    refine ⟨m₁, m₂, hlt, ?_⟩
    have hne : d m₁ ≠ d m₂ := fun h ↦ hlt.ne (hd h)
    have hnorm : ‖x - d m₁‖ = ‖x - d m₂‖ := heq
    have hc1 : x 0 - d m₁ 0 = -(x 0 - d m₂ 0) ∨ x 0 - d m₁ 0 = x 0 - d m₂ 0 := by
      have hsq : (x 0 - d m₁ 0) ^ 2 = (x 0 - d m₂ 0) ^ 2 := by
        have hsq' : ‖x - d m₁‖ ^ 2 = ‖x - d m₂‖ ^ 2 := by rw [hnorm]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq'
        simpa using hsq'
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).symm
    rcases hc1 with h1 | h2
    · ext i; fin_cases i
      change (1 / 2 : ℝ) * (d m₁ 0 + d m₂ 0) = x 0
      linarith
    · exfalso
      apply hne
      ext i; fin_cases i
      change d m₁ 0 = d m₂ 0
      linarith

/-- Finite minimization reformulation `\eqref{eqn:problem_specific_2}` for 1D scalar robust
percentile localization (`example:application_majorization`). -/
theorem scalar_localization_min_eq {M : ℕ} (L : ℕ) (hL : L < M)
    {d : Fin M → EuclideanSpace ℝ (Fin 1)} (hd : Function.Injective d)
    {xStar : EuclideanSpace ℝ (Fin 1)}
    (hxStar : IsMinOn (fun y ↦ percentile L hL (fun m ↦ ‖y - d m‖)) Set.univ xStar) :
    ∃ x ∈ scalarLocalizationMajorizer d,
      (fun y ↦ percentile L hL (fun m ↦ ‖y - d m‖)) xStar =
        (fun y ↦ percentile L hL (fun m ↦ ‖y - d m‖)) x :=
  ⟨xStar, scalar_localization_minimizer_mem L hL hd hxStar, rfl⟩

end Papers.arxiv_2307_00548
