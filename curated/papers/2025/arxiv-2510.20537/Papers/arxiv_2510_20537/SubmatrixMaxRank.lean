module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with Full
   Measurements", arXiv:2510.20537, https://arxiv.org/abs/2510.20537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2510_20537.Foundations

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Maximal-Rank Submatrices (Proposition 1, `arXiv:2510.20537`)

This module establishes the fixed-order `Matrix.rank` forms of Proposition 1 from Section 3 of
`arXiv:2510.20537`, proved under standard
Lean axioms:

1. Finite-dimensional real matrix rank extraction (`exists_cols_linearIndependent_of_rank_eq` and
   `exists_submatrix_det_ne_zero_of_rank_eq`).
2. Fixed-order maximal-rank forms (`submatrixMaxRank`, `rank_submatrix_le_submatrixMaxRank`,
   `exists_attaining_submatrixMaxRank`, `generic_rank_submatrix_eq_maxRank`, and
   `generic_rank_submatrix_maxRank_isGenericProperty`): for any submatrix `J_{H(G)}^{A, B}(u)`
   (possibly rank-deficient), its `Matrix.rank` attains `submatrixMaxRank` for Lebesgue-almost all
   excitation vectors `u`, `$K$-generically` in `α` (and hence generically in the sense of
   Definitions 4–5).

## Main declarations

- `Papers.arxiv_2510_20537.exists_cols_linearIndependent_of_rank_eq`
- `Papers.arxiv_2510_20537.exists_submatrix_det_ne_zero_of_rank_eq`
- `Papers.arxiv_2510_20537.submatrixMaxRank`
- `Papers.arxiv_2510_20537.submatrixMaxRank_def`
- `Papers.arxiv_2510_20537.rank_submatrix_le_submatrixMaxRank`
- `Papers.arxiv_2510_20537.exists_attaining_submatrixMaxRank`
- `Papers.arxiv_2510_20537.submatrix_det_reindex_eq`
- `Papers.arxiv_2510_20537.generic_rank_submatrix_eq_maxRank`
- `Papers.arxiv_2510_20537.generic_rank_submatrix_maxRank_isGenericProperty`
-/

public section

open Finset Function MeasureTheory Set

namespace Papers.arxiv_2510_20537

section Proposition1MaxRank

variable {V : Type*}

/-- Any real matrix `P` of rank `r` admits an injective column-selection map `c : Fin r → n`
whose columns are linearly independent over `ℝ`. -/
theorem exists_cols_linearIndependent_of_rank_eq {m n : Type*} [Fintype n]
    (P : Matrix m n ℝ) :
    ∃ c : Fin P.rank → n,
      Function.Injective c ∧ LinearIndependent ℝ (fun j ↦ P.col (c j)) := by
  classical
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ P.col
  have _ : Finite κ := Finite.of_injective a ha_inj
  have _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = P.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let e : Fin P.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ha_inj.comp e.injective, ?_⟩
  exact hli.comp e e.injective

/-- Any real matrix `P` of rank `r` contains an `r × r` submatrix (indexed by `R : Finset m` and
`C : Finset n` with `eRC : R ≃ C` and `R.card = r`) whose determinant is nonzero. -/
theorem exists_submatrix_det_ne_zero_of_rank_eq {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq m] (P : Matrix m n ℝ) :
    ∃ (R : Finset m) (C : Finset n) (eRC : R ≃ C),
      R.card = P.rank ∧ (P.submatrix Subtype.val (Subtype.val ∘ eRC)).det ≠ 0 := by
  classical
  have _ := Fintype.ofFinite m
  obtain ⟨c, hc_inj, hc_li⟩ := exists_cols_linearIndependent_of_rank_eq P
  let Q : Matrix m (Fin P.rank) ℝ := P.submatrix id c
  have hQ_rank : Q.rank = P.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hcol : Q.col = fun j ↦ P.col (c j) := by
      ext j i
      rfl
    rw [hcol, finrank_span_eq_card hc_li, Fintype.card_fin]
  have hQt_rank : Q.transpose.rank = P.rank := by
    rw [Matrix.rank_transpose, hQ_rank]
  obtain ⟨r, hr_inj, hr_li⟩ := exists_cols_linearIndependent_of_rank_eq Q.transpose
  let e_idx : Fin P.rank ≃ Fin Q.transpose.rank := (Fin.castOrderIso hQt_rank.symm).toEquiv
  let r' : Fin P.rank → m := r ∘ e_idx
  have hr'_inj : Function.Injective r' := hr_inj.comp e_idx.injective
  have hr'_li : LinearIndependent ℝ (fun i ↦ Q.transpose.col (r' i)) :=
    hr_li.comp e_idx e_idx.injective
  let S : Matrix (Fin P.rank) (Fin P.rank) ℝ := P.submatrix r' c
  have hS_det : S.det ≠ 0 := by
    have hS_t_li : LinearIndependent ℝ S.transpose.col := by
      have hcol : S.transpose.col = fun i ↦ Q.transpose.col (r' i) := by ext i j; rfl
      simpa only [hcol] using hr'_li
    intro hdet
    obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := S)).mpr hdet
    apply hv_ne
    rw [Fintype.linearIndependent_iff] at hS_t_li
    ext k
    exact hS_t_li v (by
      funext j
      simpa [Matrix.vecMul, dotProduct] using congrFun hv_eq j) k
  let R : Finset m := Finset.univ.image r'
  let C : Finset n := Finset.univ.image c
  let fR : Fin P.rank → R := fun i ↦ ⟨r' i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let fC : Fin P.rank → C := fun j ↦ ⟨c j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hfR_bij : Function.Bijective fR :=
    ⟨fun i j h ↦ hr'_inj (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  have hfC_bij : Function.Bijective fC :=
    ⟨fun i j h ↦ hc_inj (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩
  let eR : Fin P.rank ≃ R := Equiv.ofBijective fR hfR_bij
  let eC : Fin P.rank ≃ C := Equiv.ofBijective fC hfC_bij
  let eRC : R ≃ C := eR.symm.trans eC
  have hR_card : R.card = P.rank := by
    rw [Finset.card_image_of_injective Finset.univ hr'_inj, Finset.card_fin]
  have hsub_eq : ((P.submatrix Subtype.val (Subtype.val ∘ eRC)).reindex eR.symm eR.symm) = S := by
    ext i j
    simp [S, eRC, eR, eC, fR, fC]
  refine ⟨R, C, eRC, hR_card, ?_⟩
  rw [← hsub_eq, Matrix.det_reindex_self] at hS_det
  exact hS_det

/-- Maximal possible `Matrix.rank` of `(unfoldedJacobianMatrix hG Ne α β u)^{A, B}` over all
parameter vectors `α : ParamIdx G d K → ℝ` and excitation vectors `u : UnfoldedVertex G d → ℝ`. -/
noncomputable def submatrixMaxRank [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) (K : ℕ)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d)) (β : EdgeDelayIdx G d → AnalyticTail K) : ℕ :=
  sSup {r : ℕ | ∃ (α : ParamIdx G d K → ℝ) (u : UnfoldedVertex G d → ℝ),
    ((unfoldedJacobianMatrix hG Ne α β u).submatrix
      (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)).rank = r}

/-- Definitional unfolding of `submatrixMaxRank`. -/
theorem submatrixMaxRank_def [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) (K : ℕ)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d)) (β : EdgeDelayIdx G d → AnalyticTail K) :
    submatrixMaxRank hG d K Ne A B β =
      sSup {r : ℕ | ∃ (α : ParamIdx G d K → ℝ) (u : UnfoldedVertex G d → ℝ),
        ((unfoldedJacobianMatrix hG Ne α β u).submatrix
          (Subtype.val : A → UnfoldedVertex G d)
          (Subtype.val : B → UnfoldedVertex G d)).rank = r} := by
  unfold submatrixMaxRank; rfl

theorem rank_submatrix_le_submatrixMaxRank [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) (K : ℕ)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d)) (β : EdgeDelayIdx G d → AnalyticTail K)
    (α : ParamIdx G d K → ℝ) (u : UnfoldedVertex G d → ℝ) :
    ((unfoldedJacobianMatrix hG Ne α β u).submatrix
      (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)).rank ≤
      submatrixMaxRank hG d K Ne A B β := by
  rw [submatrixMaxRank_def]
  refine le_csSup ?_ ⟨α, u, rfl⟩
  refine ⟨A.card, ?_⟩
  rintro r ⟨_, _, rfl⟩
  exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe A)

theorem exists_attaining_submatrixMaxRank [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) (K : ℕ)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d)) (β : EdgeDelayIdx G d → AnalyticTail K) :
    ∃ (α₀ : ParamIdx G d K → ℝ) (u₀ : UnfoldedVertex G d → ℝ),
      ((unfoldedJacobianMatrix hG Ne α₀ β u₀).submatrix
        (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)).rank =
        submatrixMaxRank hG d K Ne A B β := by
  let S : Set ℕ := {r : ℕ | ∃ (α : ParamIdx G d K → ℝ) (u : UnfoldedVertex G d → ℝ),
    ((unfoldedJacobianMatrix hG Ne α β u).submatrix
      (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)).rank = r}
  have hne : S.Nonempty := ⟨_, 0, 0, rfl⟩
  have hbdd : BddAbove S := ⟨A.card, by
    rintro r ⟨_, _, rfl⟩
    exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe A)⟩
  rw [submatrixMaxRank_def]
  exact Nat.sSup_mem hne hbdd

/-- Reindexing an `R × C` submatrix of `M.submatrix Subtype.val Subtype.val` to the image
finsets `R.image Subtype.val` and `C.image Subtype.val` preserves the determinant. -/
theorem submatrix_det_reindex_eq [DecidableEq V] [Fintype V] {G : Digraph V}
    {d : DelayConfig G} {A B : Finset (UnfoldedVertex G d)}
    (R : Finset A) (C : Finset B) (eRC : R ≃ C) :
    let R_full : Finset (UnfoldedVertex G d) := R.image Subtype.val
    let C_full : Finset (UnfoldedVertex G d) := C.image Subtype.val
    ∃ eRC_full : R_full ≃ C_full,
      ∀ M : Matrix (UnfoldedVertex G d) (UnfoldedVertex G d) ℝ,
        (M.submatrix Subtype.val (Subtype.val ∘ eRC_full)).det =
          ((M.submatrix (Subtype.val : A → UnfoldedVertex G d)
            (Subtype.val : B → UnfoldedVertex G d)).submatrix
            Subtype.val (Subtype.val ∘ eRC)).det := by
  intro R_full C_full
  let fR : R → R_full := fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩
  let fC : C → C_full := fun y ↦ ⟨y.1.1, Finset.mem_image_of_mem _ y.2⟩
  have hfR_bij : Function.Bijective fR :=
    ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : R_full ↦ z.1) h)),
     fun ⟨_, hz⟩ ↦ by rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hfC_bij : Function.Bijective fC :=
    ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : C_full ↦ z.1) h)),
     fun ⟨_, hz⟩ ↦ by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩⟩
  let eR : R ≃ R_full := Equiv.ofBijective fR hfR_bij
  let eC : C ≃ C_full := Equiv.ofBijective fC hfC_bij
  let eRC_full : R_full ≃ C_full := eR.symm.trans (eRC.trans eC)
  refine ⟨eRC_full, fun M ↦ ?_⟩
  have hre : ((M.submatrix (Subtype.val : A → UnfoldedVertex G d)
      (Subtype.val : B → UnfoldedVertex G d)).submatrix
      Subtype.val (Subtype.val ∘ eRC)).reindex eR eR =
      M.submatrix Subtype.val (Subtype.val ∘ eRC_full) := by
    ext x y
    have hRx : (eR.symm x).1.1 = x.1 := congrArg Subtype.val (eR.apply_symm_apply x)
    have hCy : (eC (eRC (eR.symm y))).1 = (eRC (eR.symm y)).1.1 := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply, eRC_full,
      Equiv.trans_apply]
    rw [hRx, hCy]
  rw [← hre, Matrix.det_reindex_self]

/-- **Proposition 1 (`\label{prop:generic_rank_submatrix}`, general `Matrix.rank` form):**
For any submatrix `M^{A, B}(u)` of `unfoldedJacobianMatrix`, for every tail `β` and Lebesgue-almost
all parameter vectors `α`, the rank of `M^{A, B}(u)` equals its maximal rank
`submatrixMaxRank hG d K Ne A B β` for Lebesgue-almost all excitation vectors `u`. -/
theorem generic_rank_submatrix_eq_maxRank [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) (K : ℕ)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d)) (β : EdgeDelayIdx G d → AnalyticTail K) :
    (volume : Measure (ParamIdx G d K → ℝ))
      {α | ¬ ((volume : Measure (UnfoldedVertex G d → ℝ))
        {u | ((unfoldedJacobianMatrix hG Ne α β u).submatrix
          (Subtype.val : A → UnfoldedVertex G d)
          (Subtype.val : B → UnfoldedVertex G d)).rank ≠
            submatrixMaxRank hG d K Ne A B β} = 0)} = 0 := by
  classical
  obtain ⟨α₀, u₀, hr_eq⟩ := exists_attaining_submatrixMaxRank hG d K Ne A B β
  let P₀ : Matrix A B ℝ := (unfoldedJacobianMatrix hG Ne α₀ β u₀).submatrix
    (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)
  obtain ⟨R, C, eRC, hR_card, hdet⟩ := exists_submatrix_det_ne_zero_of_rank_eq P₀
  let R_full : Finset (UnfoldedVertex G d) := R.image Subtype.val
  let C_full : Finset (UnfoldedVertex G d) := C.image Subtype.val
  obtain ⟨eRC_full, hdet_full⟩ := submatrix_det_reindex_eq R C eRC
  have hne_full : ∃ (α₁ : ParamIdx G d K → ℝ) (u₁ : UnfoldedVertex G d → ℝ),
      ((unfoldedJacobianMatrix hG Ne α₁ β u₁).submatrix Subtype.val
        (Subtype.val ∘ eRC_full)).det ≠ 0 := ⟨α₀, u₀, (hdet_full _).symm ▸ hdet⟩
  have hnull := generic_rank_submatrix hG d K Ne R_full C_full eRC_full β hne_full
  refine measure_mono_null (fun α hα ↦ ?_) hnull
  intro hzero_det
  apply hα
  refine measure_mono_null (fun u hu ↦ ?_) hzero_det
  change ((unfoldedJacobianMatrix hG Ne α β u).submatrix
    (Subtype.val : A → UnfoldedVertex G d)
    (Subtype.val : B → UnfoldedVertex G d)).rank ≠ submatrixMaxRank hG d K Ne A B β at hu
  by_contra hdet_z
  change ((unfoldedJacobianMatrix hG Ne α β u).submatrix Subtype.val
    (Subtype.val ∘ eRC_full)).det ≠ 0 at hdet_z
  apply hu
  let P : Matrix A B ℝ := (unfoldedJacobianMatrix hG Ne α β u).submatrix
    (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)
  have hrank_le := rank_submatrix_le_submatrixMaxRank hG d K Ne A B β α u
  have hdet_sub : (P.submatrix Subtype.val (Subtype.val ∘ eRC)).det ≠ 0 := by
    rw [← hdet_full]; exact hdet_z
  have hrank_sub : (P.submatrix (Subtype.val : R → A) (Subtype.val ∘ eRC)).rank = R.card := by
    rw [Matrix.rank_of_det_ne_zero hdet_sub, Fintype.card_coe]
  have hrank_ge : submatrixMaxRank hG d K Ne A B β ≤ P.rank := by
    calc
      submatrixMaxRank hG d K Ne A B β = P₀.rank := hr_eq.symm
      _ = R.card := hR_card.symm
      _ = (P.submatrix (Subtype.val : R → A) (Subtype.val ∘ eRC)).rank := hrank_sub.symm
      _ ≤ P.rank := Matrix.rank_submatrix_le _ _ _
  exact le_antisymm hrank_le hrank_ge

/-- **Proposition 1 (`\label{prop:generic_rank_submatrix}`, `IsGenericProperty` maximal-rank):**
For any DAG `G`, excited set `Ne`, and family of submatrix index sets `(A d, B d)`, the property
"the `Matrix.rank` of `(unfoldedJacobianMatrix hG Ne α β u)^{A d, B d}` equals its maximal rank
`submatrixMaxRank hG d K Ne (A d) (B d) β` for Lebesgue-almost all `u`" holds generically
(`IsGenericProperty G`, in fact `$K$-generically` for every `K ≥ 1`). -/
theorem generic_rank_submatrix_maxRank_isGenericProperty [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : ∀ d : DelayConfig G, Finset (UnfoldedVertex G d)) :
    IsGenericProperty G fun d K α β ↦
      (volume : Measure (UnfoldedVertex G d → ℝ))
        {u | ((unfoldedJacobianMatrix hG Ne α β u).submatrix
          (Subtype.val : A d → UnfoldedVertex G d)
          (Subtype.val : B d → UnfoldedVertex G d)).rank ≠
            submatrixMaxRank hG d K Ne (A d) (B d) β} = 0 :=
  ⟨1, zero_lt_one, fun d β ↦ generic_rank_submatrix_eq_maxRank hG d 1 Ne (A d) (B d) β⟩

end Proposition1MaxRank

end Papers.arxiv_2510_20537
