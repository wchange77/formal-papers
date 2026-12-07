module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Luca Carlone, "Certifiably
   Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global
   Optimization", arXiv:2109.03349 (v1), https://arxiv.org/abs/2109.03349. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03349.Defs

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Sparse Semidefinite Relaxation for Binary Truncated Least Squares

This module formalizes the sparse semidefinite relaxation (`SSR`), its monomial basis and size
reduction relative to the dense Lasserre hierarchy on `Optimization.SumOfSquares.SemialgebraicPOP`
via `PolyTLSProblem.toSemialgebraicPOP`, exactness and rank-one optimality certification, the
hierarchy sandwich comparison, and eigenvector rounding primitives from Heng Yang and Luca
Carlone, *Certifiably Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and
Scalable Global Optimization* (`arXiv:2109.03349v1`), verified under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2109.03349v1`:
- `\label{sec:sdprelax}`, `\label{item:tlsmono1}`–`\label{item:tlsmono3}`,
  `\eqref{eq:sparsebasis}`, `\eqref{eq:sparsemomentmat}`, `\label{table:LASvsSSR}`
  (`sections/sdprelax.tex`, `sections/table-LASvsSSR.tex`): `SparseBasisIdx`,
  `card_sparseBasisIdx`, `sparseBasisVec`, `sparseMomentMatrix`, `sparseMomentSymm`,
  `sparseBasisMonomial`, `sparseMomentMonomials`, `mem_sparseMomentMonomials_iff`,
  `card_sparseMomentMonomials`, `sparseMomentConstraintCount`, `sparse_vs_dense_size_comparison`,
  `sparse_vs_dense_basis_d12_N10`, `PolyTLSProblem.support_obj_subset_sparseMomentMonomials`,
  `PolyTLSProblem.support_eqConstraint_subset_sparseMomentMonomials`,
  `PolyTLSProblem.support_ineqConstraint_subset_sparseMomentMonomials`,
  `PolyTLSProblem.minOrder_toSemialgebraicPOP_le_two`.
- `\eqref{eq:momentConstraintssparse}`–`\eqref{eq:sparserelax}`, `\eqref{eq:lifting}`
  (`sections/sdprelax.tex`, `sections/scalableopt.tex`): `ssrEqMultipliers`,
  `coe_ssrEqMultipliers_of_ne_zero`, `zero_mem_ssrEqMultipliers`, `OrderOneIdx`, `ssrLocIdxSet`,
  `ssrLocIdxSet_argmax`, `IsSparseMomentConsistent`, `sparsePolyMatrix`, `PolyTLSProblem.ssrSDP`,
  `PolyTLSProblem.ssrLift`, `PolyTLSProblem.ssrLift_mem_spectrahedron`,
  `PolyTLSProblem.primalObj_ssrLift`.
- `\label{thm:sparserelaxtls}`, `\label{sec:app-proof-theorem-sparserelax}`
  (`sections/sdprelax.tex`, `sections/supp-proof-sparserelax.tex`):
  `PolyTLSProblem.ssrSDP_primalOptVal_le_optVal`, `PolyTLSProblem.ssrSDP_rank_one_solutions`,
  `PolyTLSProblem.ssrSDP_optimality_certificate`.
- `\label{remark:sparsity}`, `\eqref{eq:rounding}`, `\eqref{eq:subopt}` (`sections/sdprelax.tex`):
  `PolyTLSProblem.ssrSDP_primalOptVal_le_lasserreOptVal_two`,
  `PolyTLSProblem.lasserreOptVal_two_eq_optVal_of_ssrSDP_exact`, `binarySign`, `roundSparseVec`,
  `PolyTLSProblem.roundSparseVec_mem_binaryFeasibleSet`,
  `PolyTLSProblem.roundSparseVec_smul_sparseBasisVec`,
  `PolyTLSProblem.relSuboptimality_eq_zero_iff_exact_and_minimizer`.
-/

public section

namespace Papers.arxiv_2109_03349

open Optimization.SumOfSquares

/-! ### Sparse Monomial Basis, Moment Matrix, and Combinatorial Counts -/

/-- Index type `Option (Fin d) × Option (Fin N)` of the sparse basis `[1 ; x ; θ ; θ ⊗ x]`. -/
abbrev SparseBasisIdx (d N : ℕ) : Type := Option (Fin d) × Option (Fin N)
/-- Cardinality `(1 + d) * (1 + N)` of `SparseBasisIdx d N`. -/
theorem card_sparseBasisIdx (d N : ℕ) : Fintype.card (SparseBasisIdx d N) = (1 + d) * (1 + N) := by
  simp only [SparseBasisIdx, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; ring

section SparseBasis
variable {d N : ℕ}

/-- Sparse basis evaluation vector `v(x, θ) : SparseBasisIdx d N → ℝ`. -/
def sparseBasisVec (x : Fin d → ℝ) (θ : Fin N → ℝ) : SparseBasisIdx d N → ℝ :=
  fun u ↦ Option.elim u.1 1 x * Option.elim u.2 1 θ
/-- Unapplied definitional formula for `sparseBasisVec`. -/
theorem sparseBasisVec_def (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    sparseBasisVec x θ = fun u ↦ Option.elim u.1 1 x * Option.elim u.2 1 θ := by rfl
/-- Pointwise formula for `sparseBasisVec`. -/
theorem sparseBasisVec_apply (x : Fin d → ℝ) (θ : Fin N → ℝ) (u : SparseBasisIdx d N) :
    sparseBasisVec x θ u = Option.elim u.1 1 x * Option.elim u.2 1 θ := by rfl
/-- Evaluation of `sparseBasisVec` at `(none, none)`. -/
@[simp, grind =] theorem sparseBasisVec_none_none (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    sparseBasisVec x θ (none, none) = 1 := by simp [sparseBasisVec_apply]
/-- Evaluation of `sparseBasisVec` at `(some a, none)`. -/
@[simp, grind =] theorem sparseBasisVec_some_none (x : Fin d → ℝ) (θ : Fin N → ℝ) (a : Fin d) :
    sparseBasisVec x θ (some a, none) = x a := by simp [sparseBasisVec_apply]
/-- Evaluation of `sparseBasisVec` at `(none, some i)`. -/
@[simp, grind =] theorem sparseBasisVec_none_some (x : Fin d → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    sparseBasisVec x θ (none, some i) = θ i := by simp [sparseBasisVec_apply]
/-- Evaluation of `sparseBasisVec` at `(some a, some i)`. -/
@[simp, grind =] theorem sparseBasisVec_some_some (x : Fin d → ℝ) (θ : Fin N → ℝ) (a : Fin d)
    (i : Fin N) : sparseBasisVec x θ (some a, some i) = x a * θ i := by simp [sparseBasisVec_apply]

/-- Rank-one sparse moment matrix `v(x, θ) v(x, θ)ᵀ` on `SparseBasisIdx d N`. -/
def sparseMomentMatrix (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    Matrix (SparseBasisIdx d N) (SparseBasisIdx d N) ℝ :=
  Matrix.vecMulVec (sparseBasisVec x θ) (sparseBasisVec x θ)
/-- Definitional outer-product formula for `sparseMomentMatrix`. -/
theorem sparseMomentMatrix_def (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    sparseMomentMatrix x θ = Matrix.vecMulVec (sparseBasisVec x θ) (sparseBasisVec x θ) := by rfl
/-- Entrywise evaluation of `sparseMomentMatrix`. -/
@[simp, grind =] theorem sparseMomentMatrix_apply (x : Fin d → ℝ) (θ : Fin N → ℝ)
    (u w : SparseBasisIdx d N) :
    sparseMomentMatrix x θ u w = sparseBasisVec x θ u * sparseBasisVec x θ w := by rfl
/-- Symmetric Frobenius element representing `sparseMomentMatrix x θ`. -/
noncomputable def sparseMomentSymm (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    Matrix.SymmFrobenius (SparseBasisIdx d N) :=
  Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (sparseBasisVec x θ))
/-- Definitional formula for `sparseMomentSymm`. -/
theorem sparseMomentSymm_def (x : Fin d → ℝ) (θ : Fin N → ℝ) : sparseMomentSymm x θ =
    Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (sparseBasisVec x θ)) := by rfl
/-- Underlying matrix of `sparseMomentSymm x θ` is `sparseMomentMatrix x θ`. -/
@[simp, grind =] theorem toMatrix_sparseMomentSymm (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    (sparseMomentSymm x θ).toMatrix = sparseMomentMatrix x θ := by
  rw [sparseMomentSymm_def, Matrix.SymmFrobenius.toMatrix_outerSelf, sparseMomentMatrix_def]
/-- Leading `((none, none), (none, none))` entry of `sparseMomentMatrix x θ` equals `1`. -/
theorem sparseMomentMatrix_none_none (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    sparseMomentMatrix x θ (none, none) (none, none) = 1 := by simp
/-- Every `sparseMomentMatrix x θ` is positive semidefinite. -/
theorem posSemidef_sparseMomentMatrix (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    (sparseMomentMatrix x θ).PosSemidef := by
  rw [← toMatrix_sparseMomentSymm, sparseMomentSymm_def]
  exact Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _
/-- Every `sparseMomentMatrix x θ` has rank `1`. -/
theorem rank_sparseMomentMatrix (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    (sparseMomentMatrix x θ).rank = 1 := by
  rw [sparseMomentMatrix_def]; refine le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_; by_contra hlt
  have hrange0 :
      LinearMap.range (Matrix.vecMulVec (sparseBasisVec x θ) (sparseBasisVec x θ)).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by change (Matrix.vecMulVec _ _).rank = 0; omega)
  have hcol : (Matrix.vecMulVec (sparseBasisVec x θ) (sparseBasisVec x θ)).mulVec
      (Pi.single (none, none) 1) = 0 :=
    (Submodule.mem_bot ℝ).mp (hrange0 ▸ ⟨Pi.single (none, none) 1, rfl⟩)
  have h01 : (1 : ℝ) = 0 := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.vecMulVec_apply] using
      congrFun hcol (none, none)
  exact one_ne_zero h01
/-- Injectivity of `(x, θ) ↦ sparseMomentMatrix x θ`. -/
theorem sparseMomentMatrix_injective {x₁ x₂ : Fin d → ℝ} {θ₁ θ₂ : Fin N → ℝ}
    (h : sparseMomentMatrix x₁ θ₁ = sparseMomentMatrix x₂ θ₂) : x₁ = x₂ ∧ θ₁ = θ₂ :=
  ⟨funext fun a ↦ by simpa using congrFun (congrFun h (some a, none)) (none, none),
    funext fun i ↦ by simpa using congrFun (congrFun h (none, some i)) (none, none)⟩

/-- Exponent multi-index `sparseBasisMonomial u` of sparse basis index `u`. -/
noncomputable def sparseBasisMonomial (u : SparseBasisIdx d N) : (Fin d ⊕ Fin N) →₀ ℕ :=
  Option.elim u.1 0 (fun a ↦ Finsupp.single (Sum.inl a) 1) +
    Option.elim u.2 0 (fun i ↦ Finsupp.single (Sum.inr i) 1)
/-- Definitional formula for `sparseBasisMonomial`. -/
theorem sparseBasisMonomial_def (u : SparseBasisIdx d N) :
    sparseBasisMonomial u = Option.elim u.1 0 (fun a ↦ Finsupp.single (Sum.inl a) 1) +
      Option.elim u.2 0 (fun i ↦ Finsupp.single (Sum.inr i) 1) := by rfl
/-- `sparseBasisMonomial` at `(none, none)` is `0`. -/
@[simp, grind =] theorem sparseBasisMonomial_none_none :
    sparseBasisMonomial (d := d) (N := N) (none, none) = 0 := by simp [sparseBasisMonomial_def]
/-- `sparseBasisMonomial` at `(some a, none)` is `Finsupp.single (Sum.inl a) 1`. -/
@[simp, grind =] theorem sparseBasisMonomial_some_none (a : Fin d) :
    sparseBasisMonomial (N := N) (some a, none) = Finsupp.single (Sum.inl a) 1 := by
  simp [sparseBasisMonomial_def]
/-- `sparseBasisMonomial` at `(none, some i)` is `Finsupp.single (Sum.inr i) 1`. -/
@[simp, grind =] theorem sparseBasisMonomial_none_some (i : Fin N) :
    sparseBasisMonomial (d := d) (none, some i) = Finsupp.single (Sum.inr i) 1 := by
  simp [sparseBasisMonomial_def]
/-- `sparseBasisMonomial` at `(some a, some i)`. -/
@[simp, grind =] theorem sparseBasisMonomial_some_some (a : Fin d) (i : Fin N) :
    sparseBasisMonomial (some a, some i) =
      Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr i) 1 := by
  simp [sparseBasisMonomial_def]
/-- Total degree of `sparseBasisMonomial u` is at most `2`. -/
theorem sparseBasisMonomial_degree_le_two (u : SparseBasisIdx d N) :
    (sparseBasisMonomial u).degree ≤ 2 := by rcases u with ⟨_ | a, _ | i⟩ <;> simp [map_add]
/-- Evaluating the monomial `sparseBasisMonomial u` at `Sum.elim x θ` gives `sparseBasisVec`. -/
theorem eval_monomial_sparseBasisMonomial (x : Fin d → ℝ) (θ : Fin N → ℝ) (u : SparseBasisIdx d N) :
    MvPolynomial.eval (Sum.elim x θ) (MvPolynomial.monomial (sparseBasisMonomial u) 1) =
      sparseBasisVec x θ u := by
  rcases u with ⟨_ | a, _ | i⟩
  · simp
  · simp [MvPolynomial.eval_monomial]
  · simp [MvPolynomial.eval_monomial]
  · rw [sparseBasisMonomial_some_some, ← mul_one (1 : ℝ), ← MvPolynomial.monomial_mul_monomial,
      map_mul]; simp [MvPolynomial.eval_monomial]
/-- Evaluating `sparseBasisMonomial u + sparseBasisMonomial w` gives `sparseMomentMatrix`. -/
theorem eval_monomial_add_sparseBasisMonomial (x : Fin d → ℝ) (θ : Fin N → ℝ)
    (u w : SparseBasisIdx d N) :
    MvPolynomial.eval (Sum.elim x θ)
        (MvPolynomial.monomial (sparseBasisMonomial u + sparseBasisMonomial w) 1) =
      sparseMomentMatrix x θ u w := by
  rw [← mul_one (1 : ℝ), ← MvPolynomial.monomial_mul_monomial, map_mul,
    eval_monomial_sparseBasisMonomial, eval_monomial_sparseBasisMonomial, sparseMomentMatrix_apply]

end SparseBasis

/-- Finite set `mono(X_v)` of unique monomial exponents appearing in `sparseMomentMatrix`. -/
noncomputable def sparseMomentMonomials (d N : ℕ) : Finset ((Fin d ⊕ Fin N) →₀ ℕ) :=
  Finset.univ.image fun p : SparseBasisIdx d N × SparseBasisIdx d N ↦
    sparseBasisMonomial p.1 + sparseBasisMonomial p.2
/-- Definitional image formula for `sparseMomentMonomials`. -/
theorem sparseMomentMonomials_def (d N : ℕ) :
    sparseMomentMonomials d N = Finset.univ.image fun p : SparseBasisIdx d N × SparseBasisIdx d N ↦
      sparseBasisMonomial p.1 + sparseBasisMonomial p.2 := by rfl

private lemma add_sparseBasisMonomial_mem {d N : ℕ} (u w : SparseBasisIdx d N) :
    sparseBasisMonomial u + sparseBasisMonomial w ∈ sparseMomentMonomials d N := by
  rw [sparseMomentMonomials_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (u, w))
private lemma degree_eq_sum_univ {σ : Type*} [Fintype σ] (β : σ →₀ ℕ) : β.degree = ∑ s : σ, β s :=
  Finset.sum_subset (Finset.subset_univ _) fun _ _ hs ↦ Finsupp.notMem_support_iff.mp hs
private lemma sum_inl_sparseBasisMonomial_le_one {d N : ℕ} (u : SparseBasisIdx d N) :
    (∑ a : Fin d, sparseBasisMonomial u (Sum.inl a)) ≤ 1 := by
  rcases u with ⟨_ | a, _ | i⟩ <;> simp [Finsupp.single_apply]
private lemma sum_inr_sparseBasisMonomial_le_one {d N : ℕ} (u : SparseBasisIdx d N) :
    (∑ i : Fin N, sparseBasisMonomial u (Sum.inr i)) ≤ 1 := by
  rcases u with ⟨_ | a, _ | i⟩ <;> simp [Finsupp.single_apply]

private lemma exists_option_pair_of_sum_le_two {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hf : (∑ a : ι, f a) ≤ 2) : ∃ o₁ o₂ : Option ι, ∀ a : ι,
      f a = Option.elim o₁ 0 (fun b ↦ Finsupp.single b 1 a) +
        Option.elim o₂ 0 (fun b ↦ Finsupp.single b 1 a) := by
  classical
  by_cases h0 : ∀ a : ι, f a = 0
  · exact ⟨none, none, fun a ↦ by simp [h0 a]⟩
  · push Not at h0; obtain ⟨a₁, ha₁⟩ := h0
    let g : ι → ℕ := fun a ↦ f a - if a = a₁ then 1 else 0
    have hfg : ∀ a : ι, f a = g a + (if a = a₁ then 1 else 0) := fun a ↦ by
      dsimp [g]; split_ifs with h <;> [subst h; skip] <;> omega
    have hg_sum : (∑ a : ι, g a) ≤ 1 := by
      have hsum : (∑ a : ι, f a) = (∑ a : ι, g a) + 1 := by
        rw [Finset.sum_congr rfl fun a _ ↦ hfg a, Finset.sum_add_distrib]; simp
      omega
    by_cases hg0 : ∀ a : ι, g a = 0
    · refine ⟨some a₁, none, fun a ↦ ?_⟩; rw [hfg a, hg0 a]; simp [Finsupp.single_apply, eq_comm]
    · push Not at hg0; obtain ⟨a₂, ha₂⟩ := hg0
      have ha₂_eq : ∀ a : ι, g a = if a = a₂ then 1 else 0 := fun a ↦ by
        by_cases ha : a = a₂
        · subst ha
          have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a) (f := g)
          simp only [↓reduceIte]; omega
        · simp only [ha, ↓reduceIte]
          have hle : g a + g a₂ ≤ ∑ b : ι, g b :=
            Finset.sum_pair ha (f := g) ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          omega
      refine ⟨some a₁, some a₂, fun a ↦ ?_⟩
      rw [hfg a, ha₂_eq a]; simp only [Option.elim_some, Finsupp.single_apply, eq_comm]; omega

/-- Exact `(2, 2)` bidegree characterization of `sparseMomentMonomials d N`. -/
@[simp, grind =] theorem mem_sparseMomentMonomials_iff {d N : ℕ} {α : (Fin d ⊕ Fin N) →₀ ℕ} :
    α ∈ sparseMomentMonomials d N ↔
      (∑ a : Fin d, α (Sum.inl a)) ≤ 2 ∧ (∑ i : Fin N, α (Sum.inr i)) ≤ 2 := by
  rw [sparseMomentMonomials_def, Finset.mem_image]
  refine ⟨fun ⟨⟨u, w⟩, _, hα⟩ ↦ ?_, fun ⟨hx, hθ⟩ ↦ ?_⟩
  · subst hα; simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    exact ⟨Nat.add_le_add (sum_inl_sparseBasisMonomial_le_one u)
        (sum_inl_sparseBasisMonomial_le_one w),
      Nat.add_le_add (sum_inr_sparseBasisMonomial_le_one u)
        (sum_inr_sparseBasisMonomial_le_one w)⟩
  · obtain ⟨ox₁, ox₂, hox⟩ := exists_option_pair_of_sum_le_two (fun a ↦ α (Sum.inl a)) hx
    obtain ⟨oθ₁, oθ₂, hoθ⟩ := exists_option_pair_of_sum_le_two (fun i ↦ α (Sum.inr i)) hθ
    refine ⟨((ox₁, oθ₁), (ox₂, oθ₂)), Finset.mem_univ _, Finsupp.ext fun s ↦ ?_⟩
    rcases s with a | i
    · rw [Finsupp.add_apply, hox a]; rcases ox₁ with _ | b₁ <;> rcases ox₂ with _ | b₂ <;>
        rcases oθ₁ with _ | j₁ <;> rcases oθ₂ with _ | j₂ <;>
        simp [sparseBasisMonomial_def, Finsupp.single_apply]
    · rw [Finsupp.add_apply, hoθ i]; rcases ox₁ with _ | b₁ <;> rcases ox₂ with _ | b₂ <;>
        rcases oθ₁ with _ | j₁ <;> rcases oθ₂ with _ | j₂ <;>
        simp [sparseBasisMonomial_def, Finsupp.single_apply]
/-- The zero multi-index `0` belongs to `sparseMomentMonomials d N`. -/
theorem zero_mem_sparseMomentMonomials (d N : ℕ) :
    (0 : (Fin d ⊕ Fin N) →₀ ℕ) ∈ sparseMomentMonomials d N := by simp
/-- Every multi-index in `sparseMomentMonomials d N` has total degree at most `4`. -/
theorem degree_le_four_of_mem_sparseMomentMonomials {d N : ℕ} {α : (Fin d ⊕ Fin N) →₀ ℕ}
    (hα : α ∈ sparseMomentMonomials d N) : α.degree ≤ 4 := by
  obtain ⟨hx, hθ⟩ := mem_sparseMomentMonomials_iff.mp hα
  rw [degree_eq_sum_univ, Fintype.sum_sum_type]; omega

/-- Explicit equivalence between `sparseMomentMonomials d N` and
`BoundedDegreeIndex (Fin d) 2 × BoundedDegreeIndex (Fin N) 2`. -/
noncomputable def sparseMomentMonomialsEquiv (d N : ℕ) :
    {α : (Fin d ⊕ Fin N) →₀ ℕ // α ∈ sparseMomentMonomials d N} ≃
      BoundedDegreeIndex (Fin d) 2 × BoundedDegreeIndex (Fin N) 2 where
  toFun α :=
    let p := Finsupp.sumFinsuppAddEquivProdFinsupp α.1
    (⟨p.1, by rw [degree_eq_sum_univ]; simpa [p, Finsupp.sumFinsuppAddEquivProdFinsupp_apply]
        using (mem_sparseMomentMonomials_iff.mp α.2).1⟩,
      ⟨p.2, by rw [degree_eq_sum_univ]; simpa [p, Finsupp.sumFinsuppAddEquivProdFinsupp_apply]
        using (mem_sparseMomentMonomials_iff.mp α.2).2⟩)
  invFun q := ⟨Finsupp.sumFinsuppAddEquivProdFinsupp.symm (q.1.1, q.2.1), by
    rw [mem_sparseMomentMonomials_iff]
    have h1 := q.1.2; have h2 := q.2.2; rw [degree_eq_sum_univ] at h1 h2
    have hp1 : ∀ a : Fin d,
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (q.1.1, q.2.1)) (Sum.inl a) = q.1.1 a :=
      fun _ ↦ by simp
    have hp2 : ∀ i : Fin N,
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (q.1.1, q.2.1)) (Sum.inr i) = q.2.1 i :=
      fun _ ↦ by simp
    simp only [hp1, hp2]; exact ⟨h1, h2⟩⟩
  left_inv α := Subtype.ext (Finsupp.sumFinsuppAddEquivProdFinsupp.symm_apply_apply α.1)
  right_inv q := by
    ext : 1 <;> apply Subtype.ext
    · exact congrArg Prod.fst
        (Finsupp.sumFinsuppAddEquivProdFinsupp.apply_symm_apply (q.1.1, q.2.1))
    · exact congrArg Prod.snd
        (Finsupp.sumFinsuppAddEquivProdFinsupp.apply_symm_apply (q.1.1, q.2.1))

private lemma denseMonomialCount_two_eq_triNum (k : ℕ) :
    denseMonomialCount k 2 = triNum (1 + k) := by
  rw [denseMonomialCount_apply, triNum_apply, Nat.choose_two_right]
  have hsub : k + 2 - 1 = k + 1 := by omega
  have hk : (k + 2) * (k + 2 - 1) = (1 + k) * (1 + k + 1) := by rw [hsub]; ring
  rw [hk]
/-- Cardinality of `sparseMomentMonomials d N` equals `triNum (1 + d) * triNum (1 + N)`. -/
theorem card_sparseMomentMonomials (d N : ℕ) :
    (sparseMomentMonomials d N).card = triNum (1 + d) * triNum (1 + N) := by
  rw [← Fintype.card_coe, Fintype.card_congr (sparseMomentMonomialsEquiv d N), Fintype.card_prod,
    card_boundedDegreeIndex_fin_eq_denseMonomialCount,
    card_boundedDegreeIndex_fin_eq_denseMonomialCount, denseMonomialCount_two_eq_triNum,
    denseMonomialCount_two_eq_triNum]

/-- Number `triNum ((1 + d) * (1 + N)) - triNum (1 + d) * triNum (1 + N) + 1` of linearly
independent affine moment constraints in `(SSR)`. -/
def sparseMomentConstraintCount (d N : ℕ) : ℕ :=
  triNum ((1 + d) * (1 + N)) - triNum (1 + d) * triNum (1 + N) + 1
/-- Unapplied definitional equality for `sparseMomentConstraintCount`. -/
theorem sparseMomentConstraintCount_def : sparseMomentConstraintCount =
    fun d N ↦ triNum ((1 + d) * (1 + N)) - triNum (1 + d) * triNum (1 + N) + 1 := by rfl
/-- Pointwise evaluation of `sparseMomentConstraintCount`. -/
@[simp, grind =] theorem sparseMomentConstraintCount_apply (d N : ℕ) :
    sparseMomentConstraintCount d N =
      triNum ((1 + d) * (1 + N)) - triNum (1 + d) * triNum (1 + N) + 1 := by rfl
/-- Concrete problem-size comparison between order-`2` dense Lasserre and `(SSR)` at
`(d, N) = (10, 100)`, `(9, 200)`, and `(400, 20)`. -/
theorem sparse_vs_dense_size_comparison :
    denseMonomialCount 110 2 = 6216 ∧ denseMomentConstraintCount 110 2 = 12649561 ∧
      (1 + 10) * (1 + 100) = 1111 ∧ sparseMomentConstraintCount 10 100 = 277751 ∧
      20000 < denseMonomialCount 209 2 ∧ 100000000 < denseMomentConstraintCount 209 2 ∧
      sparseMomentConstraintCount 400 20 = 16842001 := by
  simp only [denseMomentConstraintCount_apply, sparseMomentConstraintCount_apply,
    denseMonomialCount_apply, triNum_apply]; decide
/-- Concrete basis dimension comparison at `d = 12, N = 10`. -/
theorem sparse_vs_dense_basis_d12_N10 :
    denseMonomialCount 22 2 = 276 ∧ (1 + 12) * (1 + 10) = 143 := by
  simp only [denseMonomialCount_apply]; decide

private lemma mapDomain_inl_apply_inl {d N : ℕ} (γ : Fin d →₀ ℕ) (a : Fin d) :
    (Finsupp.mapDomain Sum.inl γ : (Fin d ⊕ Fin N) →₀ ℕ) (Sum.inl a) = γ a :=
  Finsupp.mapDomain_apply' Set.univ γ (Set.subset_univ _) Sum.inl_injective.injOn (Set.mem_univ a)
private lemma mapDomain_inl_apply_inr {d N : ℕ} (γ : Fin d →₀ ℕ) (i : Fin N) :
    (Finsupp.mapDomain Sum.inl γ : (Fin d ⊕ Fin N) →₀ ℕ) (Sum.inr i) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)
private lemma support_C_mul_subset {σ : Type*} (c : ℝ) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.C c * p).support ⊆ p.support := by
  rw [MvPolynomial.C_mul']; exact MvPolynomial.support_smul
private lemma support_sub_subset {d N : ℕ} (p q : MvPolynomial (Fin d ⊕ Fin N) ℝ) :
    (p - q).support ⊆ p.support ∪ q.support := by
  have hsub : p - q = p + (-1 : ℝ) • q := by rw [neg_one_smul, sub_eq_add_neg]
  exact hsub ▸ Finset.Subset.trans MvPolynomial.support_add
    (Finset.union_subset_union_right MvPolynomial.support_smul)
private lemma support_rename_inl_bideg {d N : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ 2) {α : (Fin d ⊕ Fin N) →₀ ℕ}
    (hα : α ∈ (MvPolynomial.rename Sum.inl p : MvPolynomial (Fin d ⊕ Fin N) ℝ).support) :
    (∑ a : Fin d, α (Sum.inl a)) ≤ 2 ∧ (∑ j : Fin N, α (Sum.inr j)) = 0 := by
  rw [MvPolynomial.support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hα
  obtain ⟨γ, hγ, rfl⟩ := hα
  have hdeg : ∑ a : Fin d, γ a ≤ 2 :=
    degree_eq_sum_univ γ ▸ (MvPolynomial.le_totalDegree hγ).trans hp
  simp [mapDomain_inl_apply_inl, mapDomain_inl_apply_inr, hdeg]
private lemma support_rename_inl_subset {d N : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ 2) :
    (MvPolynomial.rename Sum.inl p : MvPolynomial (Fin d ⊕ Fin N) ℝ).support ⊆
      sparseMomentMonomials d N := fun _ hα ↦ by
  obtain ⟨hx, hθ⟩ := support_rename_inl_bideg hp hα; simp [hx, hθ]
private lemma support_mul_X_inr_subset {d N : ℕ} (i : Fin N) {q : MvPolynomial (Fin d ⊕ Fin N) ℝ}
    (hq : ∀ α ∈ q.support, (∑ a : Fin d, α (Sum.inl a)) ≤ 2 ∧ (∑ j : Fin N, α (Sum.inr j)) = 0) :
    (MvPolynomial.X (Sum.inr i) * q).support ⊆ sparseMomentMonomials d N := by
  intro β hβ; rw [mul_comm, MvPolynomial.X] at hβ
  have hne := MvPolynomial.mem_support_iff.mp hβ; rw [MvPolynomial.coeff_mul_monomial'] at hne
  split_ifs at hne with hle
  · rw [mul_one] at hne; obtain ⟨hx, hθ⟩ := hq _ (MvPolynomial.mem_support_iff.mpr hne)
    rw [← tsub_add_cancel_of_le hle, mem_sparseMomentMonomials_iff]
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
    exact ⟨by simpa using hx, by rw [hθ]; simp⟩
  · exact absurd rfl hne

namespace PolyTLSProblem

/-- Under `T.IsQuadraticConstrained`, every monomial in `T.toSemialgebraicPOP.obj` belongs to
`sparseMomentMonomials d N`. -/
theorem support_obj_subset_sparseMomentMonomials {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hQ : T.IsQuadraticConstrained) :
    T.toSemialgebraicPOP.obj.support ⊆ sparseMomentMonomials d N := by
  rw [T.isQuadraticConstrained_iff] at hQ; rw [T.toSemialgebraicPOP_def]
  refine Finset.Subset.trans MvPolynomial.support_add
    (Finset.union_subset ?_ (support_rename_inl_subset hQ.2.1))
  refine Finset.Subset.trans MvPolynomial.support_sum (Finset.biUnion_subset.mpr fun i _ ↦ ?_)
  refine Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset ?_ ?_)
  · let r : MvPolynomial (Fin d ⊕ Fin N) ℝ :=
      MvPolynomial.C (((T.beta i) ^ 2)⁻¹) * MvPolynomial.rename Sum.inl (T.resSq i)
    have hr_sub : r.support ⊆ (MvPolynomial.rename Sum.inl (T.resSq i)).support :=
      support_C_mul_subset _ _
    have hrew : MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X (Sum.inr i)) * r =
        MvPolynomial.C (1 / 2 : ℝ) * (r + MvPolynomial.X (Sum.inr i) * r) := by ring
    rw [hrew]; exact Finset.Subset.trans (support_C_mul_subset _ _)
      (Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset
        (Finset.Subset.trans hr_sub (support_rename_inl_subset (hQ.1 i)))
        (support_mul_X_inr_subset i fun _ hα ↦ support_rename_inl_bideg (hQ.1 i) (hr_sub hα))))
  · refine Finset.Subset.trans (support_C_mul_subset _ _)
      (Finset.Subset.trans (support_sub_subset _ _) (Finset.union_subset ?_ ?_))
    · intro α hα; rw [MvPolynomial.support_one, Finset.mem_singleton] at hα
      subst hα; exact zero_mem_sparseMomentMonomials d N
    · intro α hα; rw [MvPolynomial.support_X, Finset.mem_singleton] at hα
      subst hα; simp [Finsupp.single_apply]
/-- Under `T.IsQuadraticConstrained`, every monomial in `T.toSemialgebraicPOP.eqCon k`
belongs to `sparseMomentMonomials d N`. -/
theorem support_eqConstraint_subset_sparseMomentMonomials {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (hQ : T.IsQuadraticConstrained) (k : Fin lh ⊕ Fin N) :
    (T.toSemialgebraicPOP.eqCon k).support ⊆ sparseMomentMonomials d N := by
  rw [T.isQuadraticConstrained_iff] at hQ; rcases k with i | i
  · rw [T.toSemialgebraicPOP_eqCon_inl]; exact support_rename_inl_subset (hQ.2.2.1 i)
  · rw [T.toSemialgebraicPOP_eqCon_inr]
    refine Finset.Subset.trans (support_sub_subset _ _) (Finset.union_subset ?_ ?_)
    · intro α hα; rw [MvPolynomial.X_pow_eq_monomial] at hα
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)]
      simp [Finsupp.single_apply]
    · intro α hα; rw [MvPolynomial.support_one, Finset.mem_singleton] at hα
      subst hα; exact zero_mem_sparseMomentMonomials d N
/-- Under `T.IsQuadraticConstrained`, every monomial in `T.toSemialgebraicPOP.ineqCon j`
belongs to `sparseMomentMonomials d N`. -/
theorem support_ineqConstraint_subset_sparseMomentMonomials {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (hQ : T.IsQuadraticConstrained) (j : Fin lg) :
    (T.toSemialgebraicPOP.ineqCon j).support ⊆ sparseMomentMonomials d N := by
  rw [T.isQuadraticConstrained_iff] at hQ
  rw [T.toSemialgebraicPOP_ineqCon]; exact support_rename_inl_subset (hQ.2.2.2 j)
/-- Under `T.IsQuadraticConstrained`, `T.toSemialgebraicPOP.minOrder ≤ 2`. -/
theorem minOrder_toSemialgebraicPOP_le_two {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hQ : T.IsQuadraticConstrained) : T.toSemialgebraicPOP.minOrder ≤ 2 := by
  have hdeg4 : ∀ p : MvPolynomial (Fin d ⊕ Fin N) ℝ,
      p.support ⊆ sparseMomentMonomials d N → polyHalfDegree p ≤ 2 := fun p hp ↦ by
    rw [polyHalfDegree_le_iff, MvPolynomial.totalDegree]
    exact Finset.sup_le fun α hα ↦ degree_le_four_of_mem_sparseMomentMonomials (hp hα)
  rw [SemialgebraicPOP.minOrder_def]
  exact max_le (max_le (by omega) (hdeg4 _ (T.support_obj_subset_sparseMomentMonomials hQ)))
    (max_le (Finset.sup_le fun k _ ↦ hdeg4 _
        (T.support_eqConstraint_subset_sparseMomentMonomials hQ k))
      (Finset.sup_le fun j _ ↦ hdeg4 _
        (T.support_ineqConstraint_subset_sparseMomentMonomials hQ j)))

end PolyTLSProblem

/-! ### Redundant Constraints, Maximum Localizing Subblocks, and `(SSR)` Multi-Block SDP -/

/-- Redundant equality multiplier multi-indices `α ∈ sparseMomentMonomials d N` such that
`(h * monomial α 1).support ⊆ sparseMomentMonomials d N`. -/
noncomputable def ssrEqMultipliers (d N : ℕ) (h : MvPolynomial (Fin d ⊕ Fin N) ℝ) :
    Finset ((Fin d ⊕ Fin N) →₀ ℕ) :=
  (sparseMomentMonomials d N).filter fun α ↦
    (h * MvPolynomial.monomial α 1).support ⊆ sparseMomentMonomials d N
/-- Definitional filter formula for `ssrEqMultipliers`. -/
theorem ssrEqMultipliers_def (d N : ℕ) (h : MvPolynomial (Fin d ⊕ Fin N) ℝ) :
    ssrEqMultipliers d N h = (sparseMomentMonomials d N).filter fun α ↦
      (h * MvPolynomial.monomial α 1).support ⊆ sparseMomentMonomials d N := by rfl
/-- Membership characterization for `ssrEqMultipliers`. -/
@[simp, grind =] theorem mem_ssrEqMultipliers_iff {d N : ℕ}
    {h : MvPolynomial (Fin d ⊕ Fin N) ℝ} {α : (Fin d ⊕ Fin N) →₀ ℕ} :
    α ∈ ssrEqMultipliers d N h ↔ α ∈ sparseMomentMonomials d N ∧
      (h * MvPolynomial.monomial α 1).support ⊆ sparseMomentMonomials d N := by
  rw [ssrEqMultipliers_def]; exact Finset.mem_filter

private lemma add_mem_support_mul_monomial_one {σ : Type*} {p : MvPolynomial σ ℝ} {γ : σ →₀ ℕ}
    (hγ : γ ∈ p.support) (α : σ →₀ ℕ) : γ + α ∈ (p * MvPolynomial.monomial α 1).support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial',
    ite_eq_left_iff.mpr fun hle ↦ absurd le_add_self hle, add_tsub_cancel_right, mul_one]
  exact MvPolynomial.mem_support_iff.mp hγ
/-- For any nonzero `h`, `ssrEqMultipliers d N h` is the unrestricted set of all `α` satisfying
`(h * monomial α 1).support ⊆ sparseMomentMonomials d N`. -/
theorem coe_ssrEqMultipliers_of_ne_zero {d N : ℕ} {h : MvPolynomial (Fin d ⊕ Fin N) ℝ}
    (hh : h ≠ 0) :
    (ssrEqMultipliers d N h : Set ((Fin d ⊕ Fin N) →₀ ℕ)) =
      {α | (h * MvPolynomial.monomial α 1).support ⊆ sparseMomentMonomials d N} := by
  ext α; simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_ssrEqMultipliers_iff,
    and_iff_right_iff_imp]; intro hsub
  obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hh
  have hmem := mem_sparseMomentMonomials_iff.mp (hsub (add_mem_support_mul_monomial_one hγ α))
  exact mem_sparseMomentMonomials_iff.mpr
    ⟨(Finset.sum_le_sum fun _ _ ↦ Nat.le_add_left _ _).trans hmem.1,
      (Finset.sum_le_sum fun _ _ ↦ Nat.le_add_left _ _).trans hmem.2⟩
/-- Whenever `h.support ⊆ sparseMomentMonomials d N`, `0` lies in `ssrEqMultipliers d N h`. -/
theorem zero_mem_ssrEqMultipliers {d N : ℕ} {h : MvPolynomial (Fin d ⊕ Fin N) ℝ}
    (hh : h.support ⊆ sparseMomentMonomials d N) : 0 ∈ ssrEqMultipliers d N h :=
  mem_ssrEqMultipliers_iff.mpr ⟨zero_mem_sparseMomentMonomials d N, by simpa using hh⟩
private lemma degree_le_four_sub_totalDegree_of_mem_ssrEqMultipliers {d N : ℕ}
    {h : MvPolynomial (Fin d ⊕ Fin N) ℝ} (hh : h ≠ 0) {α : (Fin d ⊕ Fin N) →₀ ℕ}
    (hα : α ∈ ssrEqMultipliers d N h) : α.degree ≤ 4 - h.totalDegree := by
  obtain ⟨γ, hγ, hsup⟩ :=
    Finset.exists_mem_eq_sup h.support (MvPolynomial.support_nonempty.mpr hh) Finsupp.degree
  have hle := degree_le_four_of_mem_sparseMomentMonomials
    ((mem_ssrEqMultipliers_iff.mp hα).2 (add_mem_support_mul_monomial_one hγ α))
  rw [map_add, ← hsup] at hle; change h.totalDegree + α.degree ≤ 4 at hle; omega

/-- Index type `Option (Fin d ⊕ Fin N)` of the order-`1` monomial basis `[1 ; x ; θ]`. -/
abbrev OrderOneIdx (d N : ℕ) : Type := Option (Fin d ⊕ Fin N)
/-- Canonical embedding of `OrderOneIdx d N` into `SparseBasisIdx d N`. -/
def orderOneToSparseIdx {d N : ℕ} : OrderOneIdx d N → SparseBasisIdx d N
  | none => (none, none) | some (Sum.inl a) => (some a, none) | some (Sum.inr i) => (none, some i)
/-- `orderOneToSparseIdx` at `none`. -/
@[simp, grind =] theorem orderOneToSparseIdx_none {d N : ℕ} :
    orderOneToSparseIdx (d := d) (N := N) none = (none, none) := by rfl
/-- `orderOneToSparseIdx` at `some (Sum.inl a)`. -/
@[simp, grind =] theorem orderOneToSparseIdx_some_inl {d N : ℕ} (a : Fin d) :
    orderOneToSparseIdx (N := N) (some (Sum.inl a)) = (some a, none) := by rfl
/-- `orderOneToSparseIdx` at `some (Sum.inr i)`. -/
@[simp, grind =] theorem orderOneToSparseIdx_some_inr {d N : ℕ} (i : Fin N) :
    orderOneToSparseIdx (d := d) (some (Sum.inr i)) = (none, some i) := by rfl
/-- Exponent multi-index `orderOneMonomial u` of an order-`1` basis element `u`. -/
noncomputable def orderOneMonomial {d N : ℕ} (u : OrderOneIdx d N) : (Fin d ⊕ Fin N) →₀ ℕ :=
  Option.elim u 0 fun s ↦ Finsupp.single s 1
/-- Definitional formula for `orderOneMonomial`. -/
theorem orderOneMonomial_def {d N : ℕ} (u : OrderOneIdx d N) :
    orderOneMonomial u = Option.elim u 0 fun s ↦ Finsupp.single s 1 := by rfl
/-- `orderOneMonomial u` agrees with `sparseBasisMonomial (orderOneToSparseIdx u)`. -/
@[simp, grind =] theorem orderOneMonomial_eq_sparseBasisMonomial {d N : ℕ} (u : OrderOneIdx d N) :
    orderOneMonomial u = sparseBasisMonomial (orderOneToSparseIdx u) := by
  rcases u with _ | (_ | _) <;> simp [orderOneMonomial_def]
/-- Total degree of `orderOneMonomial u` is at most `1`. -/
theorem orderOneMonomial_degree_le_one {d N : ℕ} (u : OrderOneIdx d N) :
    (orderOneMonomial u).degree ≤ 1 := by rcases u with _ | (_ | _) <;> simp
/-- Evaluation `orderOneBasisVec x θ u` of an order-`1` basis element at `(x, θ)`. -/
def orderOneBasisVec {d N : ℕ} (x : Fin d → ℝ) (θ : Fin N → ℝ) (u : OrderOneIdx d N) : ℝ :=
  Option.elim u 1 (Sum.elim x θ)
/-- Definitional formula for `orderOneBasisVec`. -/
theorem orderOneBasisVec_def {d N : ℕ} (x : Fin d → ℝ) (θ : Fin N → ℝ) (u : OrderOneIdx d N) :
    orderOneBasisVec x θ u = Option.elim u 1 (Sum.elim x θ) := by rfl
/-- `orderOneBasisVec x θ u` agrees with `sparseBasisVec x θ (orderOneToSparseIdx u)`. -/
@[simp, grind =] theorem orderOneBasisVec_eq_sparseBasisVec {d N : ℕ} (x : Fin d → ℝ)
    (θ : Fin N → ℝ) (u : OrderOneIdx d N) :
    orderOneBasisVec x θ u = sparseBasisVec x θ (orderOneToSparseIdx u) := by
  rcases u with _ | (_ | _) <;> simp [orderOneBasisVec_def]

/-- Validity of an order-`1` principal submatrix index set `J` for localizing `g(x) ≥ 0`. -/
def IsValidSsrLocSet {d N : ℕ} (g : MvPolynomial (Fin d) ℝ) (J : Finset (OrderOneIdx d N)) : Prop :=
  ∀ u ∈ J, ∀ w ∈ J, (MvPolynomial.rename Sum.inl g *
    MvPolynomial.monomial (orderOneMonomial u + orderOneMonomial w) 1).support ⊆
    sparseMomentMonomials d N
/-- Characterization of `IsValidSsrLocSet`. -/
@[simp, grind =] theorem isValidSsrLocSet_iff {d N : ℕ} {g : MvPolynomial (Fin d) ℝ}
    {J : Finset (OrderOneIdx d N)} : IsValidSsrLocSet g J ↔ ∀ u ∈ J, ∀ w ∈ J,
      (MvPolynomial.rename Sum.inl g *
        MvPolynomial.monomial (orderOneMonomial u + orderOneMonomial w) 1).support ⊆
        sparseMomentMonomials d N := by rfl

/-- Maximum localizing principal submatrix index set for an inequality polynomial `g(x)`. -/
noncomputable def ssrLocIdxSet (d N : ℕ) (g : MvPolynomial (Fin d) ℝ) : Finset (OrderOneIdx d N) :=
  if g.totalDegree = 0 then Finset.univ
  else Finset.univ.filter fun u ↦ ∀ a : Fin d, u ≠ some (Sum.inl a)
/-- Definitional formula for `ssrLocIdxSet`. -/
theorem ssrLocIdxSet_def (d N : ℕ) (g : MvPolynomial (Fin d) ℝ) : ssrLocIdxSet d N g =
    if g.totalDegree = 0 then Finset.univ
    else Finset.univ.filter fun u ↦ ∀ a : Fin d, u ≠ some (Sum.inl a) := by rfl
/-- Membership characterization for `ssrLocIdxSet`. -/
theorem mem_ssrLocIdxSet_iff {d N : ℕ} {g : MvPolynomial (Fin d) ℝ} {u : OrderOneIdx d N} :
    u ∈ ssrLocIdxSet d N g ↔ g.totalDegree = 0 ∨ ∀ a : Fin d, u ≠ some (Sum.inl a) := by
  rw [ssrLocIdxSet_def]; split_ifs with h <;> simp [h]
/-- The constant-`1` index `none` always belongs to `ssrLocIdxSet d N g`. -/
@[simp] theorem none_mem_ssrLocIdxSet (d N : ℕ) (g : MvPolynomial (Fin d) ℝ) :
    none ∈ ssrLocIdxSet d N g := mem_ssrLocIdxSet_iff.mpr (Or.inr fun _ ↦ by simp)

/-- Exact `argmax` characterization of `ssrLocIdxSet d N g` for `g.totalDegree ≤ 2`. -/
theorem ssrLocIdxSet_argmax {d N : ℕ} {g : MvPolynomial (Fin d) ℝ} (hg : g.totalDegree ≤ 2) :
    IsValidSsrLocSet (N := N) g (ssrLocIdxSet d N g) ∧
      (∀ J : Finset (OrderOneIdx d N), IsValidSsrLocSet g J → J ⊆ ssrLocIdxSet d N g) ∧
      (∀ J : Finset (OrderOneIdx d N), IsValidSsrLocSet g J →
        J.card ≤ (ssrLocIdxSet d N g).card ∧
          (J.card = (ssrLocIdxSet d N g).card ↔ J = ssrLocIdxSet d N g)) := by
  have hvalid : IsValidSsrLocSet (N := N) g (ssrLocIdxSet d N g) := by
    intro u hu w hw β hβ
    have hne := MvPolynomial.mem_support_iff.mp hβ; rw [MvPolynomial.coeff_mul_monomial'] at hne
    split_ifs at hne with hle
    · rw [mul_one] at hne; have hδ := MvPolynomial.mem_support_iff.mpr hne
      rw [MvPolynomial.support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hδ
      obtain ⟨γ, hγ, hγ_eq⟩ := hδ
      have hβ_eq : β = Finsupp.mapDomain Sum.inl γ + (orderOneMonomial u + orderOneMonomial w) := by
        rw [hγ_eq, tsub_add_cancel_of_le hle]
      have hγ_deg : ∑ a : Fin d, γ a ≤ g.totalDegree :=
        degree_eq_sum_univ γ ▸ MvPolynomial.le_totalDegree hγ
      rw [hβ_eq, mem_sparseMomentMonomials_iff]
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, mapDomain_inl_apply_inl,
        mapDomain_inl_apply_inr, zero_add]
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne g.totalDegree 0 with hg0 | hg0
        · rw [orderOneMonomial_eq_sparseBasisMonomial, orderOneMonomial_eq_sparseBasisMonomial]
          have hu1 := sum_inl_sparseBasisMonomial_le_one (orderOneToSparseIdx u)
          have hw1 := sum_inl_sparseBasisMonomial_le_one (orderOneToSparseIdx w); omega
        · have hu' := (mem_ssrLocIdxSet_iff.mp hu).resolve_left hg0
          have hw' := (mem_ssrLocIdxSet_iff.mp hw).resolve_left hg0
          have h0_inl : ∀ z : OrderOneIdx d N, (∀ a : Fin d, z ≠ some (Sum.inl a)) →
              ∑ a : Fin d, orderOneMonomial z (Sum.inl a) = 0 := fun z hz ↦ by
            rcases z with _ | (a | i)
            · simp [orderOneToSparseIdx]
            · exact absurd rfl (hz a)
            · simp [orderOneToSparseIdx]
          rw [h0_inl u hu', h0_inl w hw']; omega
      · rw [orderOneMonomial_eq_sparseBasisMonomial, orderOneMonomial_eq_sparseBasisMonomial]
        exact Nat.add_le_add (sum_inr_sparseBasisMonomial_le_one _)
          (sum_inr_sparseBasisMonomial_le_one _)
    · exact absurd rfl hne
  have hsub : ∀ J : Finset (OrderOneIdx d N), IsValidSsrLocSet g J → J ⊆ ssrLocIdxSet d N g := by
    intro J hJ u hu; rw [mem_ssrLocIdxSet_iff]
    by_cases hg0 : g.totalDegree = 0
    · exact Or.inl hg0
    · refine Or.inr fun a hua ↦ ?_
      have hg_ne : g ≠ 0 := fun h0 ↦ hg0 (by simp [h0])
      obtain ⟨γ, hγ, hsup⟩ :=
        Finset.exists_mem_eq_sup g.support (MvPolynomial.support_nonempty.mpr hg_ne) Finsupp.degree
      have hδ : (Finsupp.mapDomain Sum.inl γ : (Fin d ⊕ Fin N) →₀ ℕ) ∈
          (MvPolynomial.rename Sum.inl g).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
        exact MvPolynomial.mem_support_iff.mp hγ
      have hx := (mem_sparseMomentMonomials_iff.mp
        (hJ u hu u hu (add_mem_support_mul_monomial_one hδ _))).1
      subst hua
      have hγ_pos : 1 ≤ ∑ b : Fin d, γ b := by
        rw [← degree_eq_sum_univ, ← hsup]; change 1 ≤ g.totalDegree; omega
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, mapDomain_inl_apply_inl]
        at hx
      have hone : (∑ b : Fin d, orderOneMonomial (N := N) (some (Sum.inl a)) (Sum.inl b)) = 1 := by
        simp [orderOneToSparseIdx, Finsupp.single_apply]
      rw [hone] at hx; omega
  exact ⟨hvalid, hsub, fun J hJ ↦ ⟨Finset.card_le_card (hsub J hJ),
    ⟨fun hcard ↦ Finset.eq_of_subset_of_card_le (hsub J hJ) hcard.ge, fun hEq ↦ by rw [hEq]⟩⟩⟩

/-- Canonical representative pair `(u, w)` whose `sparseBasisMonomial` sum equals `α.1`. -/
noncomputable def sparseMonomialRep {d N : ℕ} (α : sparseMomentMonomials d N) :
    SparseBasisIdx d N × SparseBasisIdx d N := (Finset.mem_image.mp α.2).choose
/-- Sum of `sparseBasisMonomial` on `sparseMonomialRep α` recovers `α.1`. -/
@[simp, grind =] theorem sparseBasisMonomial_sparseMonomialRep {d N : ℕ}
    (α : sparseMomentMonomials d N) :
    sparseBasisMonomial (sparseMonomialRep α).1 + sparseBasisMonomial (sparseMonomialRep α).2 =
      α.1 := (Finset.mem_image.mp α.2).choose_spec.2

/-- Sparse moment consistency on `SparseBasisIdx d N`: leading `1` normalization and equality of
entries sharing the same product monomial exponent. -/
def IsSparseMomentConsistent {d N : ℕ}
    (M : Matrix (SparseBasisIdx d N) (SparseBasisIdx d N) ℝ) : Prop :=
  M (none, none) (none, none) = 1 ∧ ∀ u₁ w₁ u₂ w₂ : SparseBasisIdx d N,
    sparseBasisMonomial u₁ + sparseBasisMonomial w₁ =
      sparseBasisMonomial u₂ + sparseBasisMonomial w₂ → M u₁ w₁ = M u₂ w₂
/-- Characterization of `IsSparseMomentConsistent`. -/
@[simp, grind =] theorem isSparseMomentConsistent_iff {d N : ℕ}
    {M : Matrix (SparseBasisIdx d N) (SparseBasisIdx d N) ℝ} :
    IsSparseMomentConsistent M ↔ M (none, none) (none, none) = 1 ∧
      ∀ u₁ w₁ u₂ w₂ : SparseBasisIdx d N,
        sparseBasisMonomial u₁ + sparseBasisMonomial w₁ =
          sparseBasisMonomial u₂ + sparseBasisMonomial w₂ → M u₁ w₁ = M u₂ w₂ := by rfl
/-- Every `sparseMomentMatrix x θ` satisfies `IsSparseMomentConsistent`. -/
theorem isSparseMomentConsistent_sparseMomentMatrix {d N : ℕ} (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    IsSparseMomentConsistent (sparseMomentMatrix x θ) :=
  ⟨sparseMomentMatrix_none_none x θ, fun u₁ w₁ u₂ w₂ hsum ↦ by
    rw [← eval_monomial_add_sparseBasisMonomial, ← eval_monomial_add_sparseBasisMonomial, hsum]⟩

private noncomputable def symmEntry {n : Type*} [DecidableEq n] (i j : n) :
    Matrix.SymmFrobenius n :=
  if i = j then Matrix.SymmFrobenius.symmSingle i i
  else (2 : ℝ)⁻¹ • Matrix.SymmFrobenius.symmSingle i j
private lemma inner_symmEntry_left {n : Type*} [Fintype n] [DecidableEq n] (i j : n)
    (X : Matrix.SymmFrobenius n) : inner ℝ (symmEntry i j) X = X.toMatrix i j := by
  dsimp [symmEntry]; split_ifs with h
  · subst h; exact Matrix.SymmFrobenius.inner_symmSingle_self_left i X
  · rw [real_inner_smul_left, Matrix.SymmFrobenius.inner_symmSingle_left_of_ne h X]; ring

/-- Canonical symmetric matrix representing a polynomial `q` via `sparseMonomialRep`. -/
noncomputable def sparsePolyMatrix (d N : ℕ) (q : MvPolynomial (Fin d ⊕ Fin N) ℝ) :
    Matrix.SymmFrobenius (SparseBasisIdx d N) :=
  ∑ α : sparseMomentMonomials d N,
    q.coeff α.1 • symmEntry (sparseMonomialRep α).1 (sparseMonomialRep α).2
/-- Inner-product expansion of `sparsePolyMatrix d N q` against any `Xv`. -/
theorem inner_sparsePolyMatrix_apply {d N : ℕ} (q : MvPolynomial (Fin d ⊕ Fin N) ℝ)
    (Xv : Matrix.SymmFrobenius (SparseBasisIdx d N)) :
    inner ℝ (sparsePolyMatrix d N q) Xv = ∑ α : sparseMomentMonomials d N,
      q.coeff α.1 * Xv.toMatrix (sparseMonomialRep α).1 (sparseMonomialRep α).2 := by
  rw [sparsePolyMatrix, sum_inner]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [real_inner_smul_left, inner_symmEntry_left]
/-- Pairing `sparsePolyMatrix d N q` with `sparseMomentSymm x θ` evaluates `q` at `Sum.elim x θ`
whenever `q.support ⊆ sparseMomentMonomials d N`. -/
theorem inner_sparsePolyMatrix_sparseMomentSymm {d N : ℕ} {q : MvPolynomial (Fin d ⊕ Fin N) ℝ}
    (hq : q.support ⊆ sparseMomentMonomials d N) (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    inner ℝ (sparsePolyMatrix d N q) (sparseMomentSymm x θ) =
      MvPolynomial.eval (Sum.elim x θ) q := by
  rw [inner_sparsePolyMatrix_apply]
  have hsum_coe : (∑ α : sparseMomentMonomials d N, q.coeff α.1 *
      (sparseMomentSymm x θ).toMatrix (sparseMonomialRep α).1 (sparseMonomialRep α).2) =
      ∑ β ∈ sparseMomentMonomials d N,
        q.coeff β * MvPolynomial.eval (Sum.elim x θ) (MvPolynomial.monomial β 1) := by
    rw [← Finset.sum_coe_sort (sparseMomentMonomials d N)]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [toMatrix_sparseMomentSymm, ← eval_monomial_add_sparseBasisMonomial,
      sparseBasisMonomial_sparseMonomialRep]
  rw [hsum_coe]
  conv_rhs => rw [q.as_sum]
  rw [map_sum]; symm
  refine (Finset.sum_subset hq fun β _ hβ ↦ ?_).trans (Finset.sum_congr rfl fun β _ ↦ ?_)
  · rw [MvPolynomial.notMem_support_iff.mp hβ]; simp
  · have hm : MvPolynomial.monomial β (q.coeff β) =
        MvPolynomial.C (q.coeff β) * MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, map_mul, MvPolynomial.eval_C]

namespace PolyTLSProblem

/-- Per-block index type of `T.ssrSDP`: `none` indexes `SparseBasisIdx d N` and `some j` indexes
`ssrLocIdxSet d N (T.ineqConstraint j)`. -/
noncomputable abbrev SsrBlockIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    Option (Fin lg) → Type
  | none => SparseBasisIdx d N
  | some j => {u : OrderOneIdx d N // u ∈ ssrLocIdxSet d N (T.ineqConstraint j)}
noncomputable instance instFintypeSsrBlockIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    ∀ b : Option (Fin lg), Fintype (T.SsrBlockIdx b)
  | none => inferInstanceAs (Fintype (SparseBasisIdx d N))
  | some j => Finset.Subtype.fintype (ssrLocIdxSet d N (T.ineqConstraint j))
noncomputable instance instDecidableEqSsrBlockIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    ∀ b : Option (Fin lg), DecidableEq (T.SsrBlockIdx b)
  | none => inferInstanceAs (DecidableEq (SparseBasisIdx d N)) | some _ => Subtype.instDecidableEq

private noncomputable def ssrSingle {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (b : Option (Fin lg)) (A : Matrix.SymmFrobenius (T.SsrBlockIdx b)) :
    PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b) := WithLp.toLp 2 (Pi.single b A)
private lemma inner_ssrSingle {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (b₀ : Option (Fin lg)) (A : Matrix.SymmFrobenius (T.SsrBlockIdx b₀))
    (X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)) :
    inner ℝ (T.ssrSingle b₀ A) X = inner ℝ A (X.ofLp b₀) := by
  dsimp [ssrSingle]; rw [PiLp.inner_apply, Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · exact fun h ↦ absurd (Finset.mem_univ b₀) h

private def SsrRawConstraintIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) : Type :=
  Unit ⊕ (SparseBasisIdx d N × SparseBasisIdx d N) ⊕
    ((k : Fin lh ⊕ Fin N) ×
      {α : (Fin d ⊕ Fin N) →₀ ℕ //
        α ∈ ssrEqMultipliers d N (T.toSemialgebraicPOP.eqCon k)}) ⊕
    ((j : Fin lg) × T.SsrBlockIdx (some j) × T.SsrBlockIdx (some j))
private noncomputable instance instFintypeSsrRawConstraintIdx {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) : Fintype (SsrRawConstraintIdx T) := by
  dsimp [SsrRawConstraintIdx]; exact instFintypeSum _ _
/-- Total scalar linear constraint count of `T.ssrSDP`. -/
noncomputable def ssrConstraintCount {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) : ℕ :=
  Fintype.card (SsrRawConstraintIdx T)

private noncomputable def ssrRawConstraint {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    SsrRawConstraintIdx T → PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)
  | Sum.inl () => T.ssrSingle none (symmEntry (none, none) (none, none))
  | Sum.inr (Sum.inl (u, w)) =>
      let α : sparseMomentMonomials d N := ⟨_, add_sparseBasisMonomial_mem u w⟩
      T.ssrSingle none (symmEntry u w - symmEntry (sparseMonomialRep α).1 (sparseMonomialRep α).2)
  | Sum.inr (Sum.inr (Sum.inl ⟨k, α⟩)) => T.ssrSingle none
      (sparsePolyMatrix d N (T.toSemialgebraicPOP.eqCon k * MvPolynomial.monomial α.1 1))
  | Sum.inr (Sum.inr (Sum.inr ⟨j, a, b⟩)) =>
      T.ssrSingle none (sparsePolyMatrix d N (MvPolynomial.rename Sum.inl (T.ineqConstraint j) *
        MvPolynomial.monomial (orderOneMonomial a.1 + orderOneMonomial b.1) 1)) -
        T.ssrSingle (some j) (symmEntry a b)
private def ssrRawRhs {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) : SsrRawConstraintIdx T → ℝ
  | Sum.inl () => 1 | Sum.inr _ => 0
private noncomputable def ssrConstraintEquiv {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    SsrRawConstraintIdx T ≃ Fin T.ssrConstraintCount := Fintype.equivFin (SsrRawConstraintIdx T)

/-- Multi-block sparse semidefinite relaxation `(SSR)` of a binary TLS problem `T`. -/
noncomputable def ssrSDP {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    MultiBlockSDP (Option (Fin lg)) T.SsrBlockIdx T.ssrConstraintCount where
  cost := T.ssrSingle none (sparsePolyMatrix d N T.toSemialgebraicPOP.obj)
  constraint idx := ssrRawConstraint T ((ssrConstraintEquiv T).symm idx)
  rhs := WithLp.toLp 2 fun idx ↦ ssrRawRhs T ((ssrConstraintEquiv T).symm idx)
private lemma ssrSDP_cost {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    T.ssrSDP.cost = T.ssrSingle none (sparsePolyMatrix d N T.toSemialgebraicPOP.obj) := rfl
private lemma ssrSDP_constraint {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (idx : Fin T.ssrConstraintCount) :
    T.ssrSDP.constraint idx = ssrRawConstraint T ((ssrConstraintEquiv T).symm idx) := rfl
private lemma ssrSDP_rhs_ofLp {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (idx : Fin T.ssrConstraintCount) :
    T.ssrSDP.rhs.ofLp idx = ssrRawRhs T ((ssrConstraintEquiv T).symm idx) := rfl

/-- Primal objective evaluation of `T.ssrSDP`. -/
theorem ssrSDP_primalObj_apply {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)) :
    T.ssrSDP.primalObj X =
      inner ℝ (sparsePolyMatrix d N T.toSemialgebraicPOP.obj) (X.ofLp none) := by
  rw [MultiBlockSDP.primalObj_apply, ssrSDP_cost, inner_ssrSingle]

/-- Explicit characterization of membership in `T.ssrSDP.spectrahedron`. -/
theorem mem_spectrahedron_ssrSDP_iff {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    {X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)} :
    X ∈ T.ssrSDP.spectrahedron ↔ (∀ b, (X.ofLp b).toMatrix.PosSemidef) ∧
      IsSparseMomentConsistent (X.ofLp none).toMatrix ∧
      (∀ (k : Fin lh ⊕ Fin N) (α : ssrEqMultipliers d N (T.toSemialgebraicPOP.eqCon k)),
        inner ℝ (sparsePolyMatrix d N
          (T.toSemialgebraicPOP.eqCon k * MvPolynomial.monomial α.1 1)) (X.ofLp none) = 0) ∧
      (∀ (j : Fin lg) (a b : T.SsrBlockIdx (some j)), (X.ofLp (some j)).toMatrix a b =
        inner ℝ (sparsePolyMatrix d N (MvPolynomial.rename Sum.inl (T.ineqConstraint j) *
          MvPolynomial.monomial (orderOneMonomial a.1 + orderOneMonomial b.1) 1))
          (X.ofLp none)) := by
  rw [MultiBlockSDP.mem_spectrahedron_iff, ProperCone.mem_multiBlockPsdCone_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmap : T.ssrSDP.primalMap X = T.ssrSDP.rhs ↔
      ∀ r : SsrRawConstraintIdx T, inner ℝ (ssrRawConstraint T r) X = ssrRawRhs T r :=
    ⟨fun h r ↦ by
      have hi := congrFun (congrArg WithLp.ofLp h) (ssrConstraintEquiv T r)
      rwa [MultiBlockSDP.ofLp_primalMap_apply, ssrSDP_constraint, ssrSDP_rhs_ofLp,
        Equiv.symm_apply_apply] at hi,
      fun h ↦ PiLp.ext fun idx ↦ by
        rw [MultiBlockSDP.ofLp_primalMap_apply, ssrSDP_constraint, ssrSDP_rhs_ofLp]
        exact h ((ssrConstraintEquiv T).symm idx)⟩
  rw [hmap]
  refine ⟨fun h ↦ ⟨⟨?_, fun u₁ w₁ u₂ w₂ hsum ↦ ?_⟩, fun k α ↦ ?_, fun j a b ↦ ?_⟩,
    fun ⟨⟨h00, hcons⟩, heq, hloc⟩ r ↦ ?_⟩
  · have h1 := h (Sum.inl ())
    rwa [ssrRawConstraint, ssrRawRhs, inner_ssrSingle, inner_symmEntry_left] at h1
  · have hm₁ := h (Sum.inr (Sum.inl (u₁, w₁))); have hm₂ := h (Sum.inr (Sum.inl (u₂, w₂)))
    rw [ssrRawConstraint, ssrRawRhs, inner_ssrSingle, inner_sub_left, inner_symmEntry_left,
      inner_symmEntry_left, sub_eq_zero] at hm₁ hm₂
    have hα : (⟨_, add_sparseBasisMonomial_mem u₁ w₁⟩ : sparseMomentMonomials d N) =
        ⟨_, add_sparseBasisMonomial_mem u₂ w₂⟩ := Subtype.ext hsum
    exact hm₁.trans ((congrArg (fun α ↦
      (X.ofLp none).toMatrix (sparseMonomialRep α).1 (sparseMonomialRep α).2) hα).trans hm₂.symm)
  · have hk := h (Sum.inr (Sum.inr (Sum.inl ⟨k, α⟩)))
    rwa [ssrRawConstraint, ssrRawRhs, inner_ssrSingle] at hk
  · have hl := h (Sum.inr (Sum.inr (Sum.inr ⟨j, a, b⟩)))
    rw [ssrRawConstraint, ssrRawRhs, inner_sub_left, inner_ssrSingle, inner_ssrSingle,
      inner_symmEntry_left, sub_eq_zero] at hl; exact hl.symm
  · rcases r with ⟨⟩ | ⟨u, w⟩ | ⟨k, α⟩ | ⟨j, a, b⟩
    · rw [ssrRawConstraint, ssrRawRhs, inner_ssrSingle, inner_symmEntry_left]; exact h00
    · rw [ssrRawConstraint, ssrRawRhs, inner_ssrSingle, inner_sub_left, inner_symmEntry_left,
        inner_symmEntry_left, sub_eq_zero]
      exact hcons u w _ _
        (sparseBasisMonomial_sparseMonomialRep ⟨_, add_sparseBasisMonomial_mem u w⟩).symm
    · rw [ssrRawConstraint, ssrRawRhs, inner_ssrSingle]; exact heq k α
    · rw [ssrRawConstraint, ssrRawRhs, inner_sub_left, inner_ssrSingle, inner_ssrSingle,
        inner_symmEntry_left, sub_eq_zero]; exact (hloc j a b).symm

/-- Primal rank-one lifting `(x, θ) ↦ (X_v(x, θ), X_{g_1}(x, θ), ..., X_{g_{lg}}(x, θ))`. -/
noncomputable def ssrLift {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b) :=
  WithLp.toLp 2 fun
    | none => sparseMomentSymm x θ
    | some j => MvPolynomial.eval x (T.ineqConstraint j) • Matrix.SymmFrobenius.outerSelf
        (WithLp.toLp 2 fun a : T.SsrBlockIdx (some j) ↦ orderOneBasisVec x θ a.1)
/-- Moment block `none` of `T.ssrLift x θ`. -/
@[simp, grind =] theorem ofLp_ssrLift_none {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) : (T.ssrLift x θ).ofLp none = sparseMomentSymm x θ := by rfl
/-- Localizing block `some j` of `T.ssrLift x θ`. -/
@[simp, grind =] theorem ofLp_ssrLift_some {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) (j : Fin lg) :
    (T.ssrLift x θ).ofLp (some j) = MvPolynomial.eval x (T.ineqConstraint j) •
      Matrix.SymmFrobenius.outerSelf
        (WithLp.toLp 2 fun a : T.SsrBlockIdx (some j) ↦ orderOneBasisVec x θ a.1) := by rfl
/-- Under `T.IsQuadraticConstrained`, every `(x, θ) ∈ T.binaryFeasibleSet` lifts into
`T.ssrSDP.spectrahedron`. -/
theorem ssrLift_mem_spectrahedron {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    (hQ : T.IsQuadraticConstrained) {x : Fin d → ℝ} {θ : Fin N → ℝ}
    (hfeas : (x, θ) ∈ T.binaryFeasibleSet) : T.ssrLift x θ ∈ T.ssrSDP.spectrahedron := by
  have hQ' := T.isQuadraticConstrained_iff.mp hQ
  have hpop := SemialgebraicPOP.mem_popFeasibleSet_iff.mp
    (T.mem_popFeasibleSet_toSemialgebraicPOP_iff.mpr hfeas)
  have hdom := T.mem_domain_iff.mp (T.mem_binaryFeasibleSet_iff.mp hfeas).1
  rw [mem_spectrahedron_ssrSDP_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | j)
    · rw [ofLp_ssrLift_none, toMatrix_sparseMomentSymm]; exact posSemidef_sparseMomentMatrix x θ
    · rw [ofLp_ssrLift_some, map_smul]
      exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul (hdom.2 j)
  · rw [ofLp_ssrLift_none, toMatrix_sparseMomentSymm]
    exact isSparseMomentConsistent_sparseMomentMatrix x θ
  · intro k α; rw [ofLp_ssrLift_none,
      inner_sparsePolyMatrix_sparseMomentSymm (mem_ssrEqMultipliers_iff.mp α.2).2,
      map_mul, hpop.1 k, zero_mul]
  · intro j a b
    have hvalid := (ssrLocIdxSet_argmax (N := N) (hQ'.2.2.2 j)).1 a.1 a.2 b.1 b.2
    rw [ofLp_ssrLift_none, ofLp_ssrLift_some, inner_sparsePolyMatrix_sparseMomentSymm hvalid,
      map_smul, Matrix.SymmFrobenius.toMatrix_outerSelf, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, WithLp.ofLp_toLp, map_mul, MvPolynomial.eval_rename,
      ← mul_one (1 : ℝ), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have hexpr : Sum.elim x θ ∘ Sum.inl = x := funext fun _ ↦ rfl
    rw [hexpr, orderOneMonomial_eq_sparseBasisMonomial, orderOneMonomial_eq_sparseBasisMonomial,
      eval_monomial_sparseBasisMonomial, eval_monomial_sparseBasisMonomial,
      orderOneBasisVec_eq_sparseBasisVec, orderOneBasisVec_eq_sparseBasisVec]
/-- Under `T.IsQuadraticConstrained`, `T.ssrSDP.primalObj (T.ssrLift x θ)` equals
`T.binaryObjective x θ`. -/
theorem primalObj_ssrLift {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    (hQ : T.IsQuadraticConstrained) (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    T.ssrSDP.primalObj (T.ssrLift x θ) = T.binaryObjective x θ := by
  rw [ssrSDP_primalObj_apply, ofLp_ssrLift_none,
    inner_sparsePolyMatrix_sparseMomentSymm (T.support_obj_subset_sparseMomentMonomials hQ),
    T.eval_toSemialgebraicPOP_obj]

/-! ### Lower Bound, Rank-One Solutions, and Optimality Certificate -/

private lemma exists_vecMulVec_of_posSemidef_rank_le_one {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hr : M.rank ≤ 1) :
    ∃ u : ι → ℝ, M = Matrix.vecMulVec u u := by
  obtain ⟨A, hA⟩ := hM.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin 1) (by simpa using hr)
  exact ⟨fun j ↦ A 0 j, hA.trans (Matrix.ext fun i j ↦ by
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply])⟩

private lemma eq_ssrLift_of_mem_spectrahedron_of_rank_le_one {d N lh lg : ℕ}
    {T : PolyTLSProblem d N lh lg} (hQ : T.IsQuadraticConstrained)
    {X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)} (hX : X ∈ T.ssrSDP.spectrahedron)
    (hr : (X.ofLp none).toMatrix.rank ≤ 1) : ∃ (xStar : Fin d → ℝ) (θStar : Fin N → ℝ),
      (xStar, θStar) ∈ T.binaryFeasibleSet ∧ X = T.ssrLift xStar θStar := by
  obtain ⟨hpsd, ⟨h00, hcons⟩, heq, hloc⟩ := mem_spectrahedron_ssrSDP_iff.mp hX
  obtain ⟨u, hu⟩ := exists_vecMulVec_of_posSemidef_rank_le_one (hpsd none) hr
  have hu0_sq : u (none, none) * u (none, none) = 1 :=
    (Matrix.vecMulVec_apply u u (none, none) (none, none) ▸
      congrFun (congrFun hu (none, none)) (none, none)).symm.trans h00
  let w : SparseBasisIdx d N → ℝ := fun idx ↦ u (none, none) * u idx
  have hw0 : w (none, none) = 1 := hu0_sq
  have hMw : (X.ofLp none).toMatrix = Matrix.vecMulVec w w := by
    rw [hu]; ext idx₁ idx₂; simp only [Matrix.vecMulVec_apply, w]
    calc u idx₁ * u idx₂ = (u (none, none) * u (none, none)) * (u idx₁ * u idx₂) := by
          rw [hu0_sq, one_mul]
      _ = u (none, none) * u idx₁ * (u (none, none) * u idx₂) := by ring
  let xStar : Fin d → ℝ := fun a ↦ w (some a, none)
  let θStar : Fin N → ℝ := fun i ↦ w (none, some i)
  have hw_eq : w = sparseBasisVec xStar θStar := funext fun idx ↦ by
    rcases idx with ⟨_ | a, _ | i⟩
    · simpa using hw0
    · simp [θStar]
    · simp [xStar]
    · have hc := hcons (some a, some i) (none, none) (some a, none) (none, some i) (by simp)
      rw [hMw] at hc; simp only [Matrix.vecMulVec_apply, hw0, mul_one] at hc
      simpa [xStar, θStar] using hc
  have hX_none : X.ofLp none = sparseMomentSymm xStar θStar :=
    Matrix.SymmFrobenius.toMatrix_injective
      (by rw [hMw, hw_eq, toMatrix_sparseMomentSymm, sparseMomentMatrix_def])
  have hfeas : (xStar, θStar) ∈ T.binaryFeasibleSet := by
    rw [← T.mem_popFeasibleSet_toSemialgebraicPOP_iff, SemialgebraicPOP.mem_popFeasibleSet_iff]
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · have hk := heq k ⟨0, zero_mem_ssrEqMultipliers
        (T.support_eqConstraint_subset_sparseMomentMonomials hQ k)⟩
      rwa [hX_none, MvPolynomial.monomial_zero', map_one, mul_one,
        inner_sparsePolyMatrix_sparseMomentSymm
          (T.support_eqConstraint_subset_sparseMomentMonomials hQ k)] at hk
    · let u₀ : T.SsrBlockIdx (some j) := ⟨none, none_mem_ssrLocIdxSet d N (T.ineqConstraint j)⟩
      have hdiag : 0 ≤ (X.ofLp (some j)).toMatrix u₀ u₀ := (hpsd (some j)).diag_nonneg
      have hp0 : orderOneMonomial (none : OrderOneIdx d N) + orderOneMonomial none = 0 := by
        simp [orderOneToSparseIdx]
      rwa [hloc j u₀ u₀, hX_none, hp0, MvPolynomial.monomial_zero', map_one, mul_one,
        ← T.toSemialgebraicPOP_ineqCon j, inner_sparsePolyMatrix_sparseMomentSymm
          (T.support_ineqConstraint_subset_sparseMomentMonomials hQ j)] at hdiag
  refine ⟨xStar, θStar, hfeas, PiLp.ext fun b ↦ ?_⟩
  rcases b with _ | j
  · rw [hX_none, ofLp_ssrLift_none]
  · apply Matrix.SymmFrobenius.ext; intro a b; rw [hloc j a b, hX_none]
    have hl := mem_spectrahedron_ssrSDP_iff.mp (T.ssrLift_mem_spectrahedron hQ hfeas)
    rw [ofLp_ssrLift_none] at hl; exact (hl.2.2.2 j a b).symm

/-- **(SSR) Lower Bound**: under `T.IsQuadraticConstrained`, the primal optimal value of `T.ssrSDP`
lower-bounds `T.toSemialgebraicPOP.popInf`. -/
theorem ssrSDP_primalOptVal_le_optVal {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hQ : T.IsQuadraticConstrained) : T.ssrSDP.primalOptVal ≤ T.toSemialgebraicPOP.popInf := by
  rw [T.popInf_toSemialgebraicPOP_eq.1]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun ⟨x, θ⟩ hp ↦ ?_
  rw [← T.primalObj_ssrLift hQ x θ]
  exact MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron (T.ssrLift_mem_spectrahedron hQ hp)

/-- **(SSR) Rank-One Optimality Certificate**: if an optimal primal solution `XStar` of `T.ssrSDP`
has a rank-one moment block, then `(SSR)` is exact and `XStar` lifts a global minimizer. -/
theorem ssrSDP_optimality_certificate {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hQ : T.IsQuadraticConstrained) {XStar : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)}
    (hOpt : T.ssrSDP.IsPrimalOptimal XStar) (hr : (XStar.ofLp none).toMatrix.rank = 1) :
    T.ssrSDP.primalOptVal = T.toSemialgebraicPOP.popInf ∧ ∃ p : (Fin d → ℝ) × (Fin N → ℝ),
      T.toSemialgebraicPOP.IsGlobalMinimizer (Sum.elim p.1 p.2) ∧ XStar = T.ssrLift p.1 p.2 := by
  rw [MultiBlockSDP.isPrimalOptimal_iff_primalOptVal_eq] at hOpt
  obtain ⟨xStar, θStar, hfeas, rfl⟩ :=
    eq_ssrLift_of_mem_spectrahedron_of_rank_le_one hQ hOpt.1 hr.le
  have hpop := T.mem_popFeasibleSet_toSemialgebraicPOP_iff.mpr hfeas
  have hub : T.toSemialgebraicPOP.popInf ≤ T.ssrSDP.primalOptVal := by
    rw [hOpt.2, T.primalObj_ssrLift hQ, ← T.eval_toSemialgebraicPOP_obj]
    exact SemialgebraicPOP.popInf_le_of_mem hpop
  have hexact : T.ssrSDP.primalOptVal = T.toSemialgebraicPOP.popInf :=
    le_antisymm (T.ssrSDP_primalOptVal_le_optVal hQ) hub
  refine ⟨hexact, (xStar, θStar), SemialgebraicPOP.isGlobalMinimizer_iff_popInf_eq.mpr ⟨hpop, ?_⟩,
    rfl⟩
  rw [← hexact, hOpt.2, T.primalObj_ssrLift hQ, T.eval_toSemialgebraicPOP_obj]

/-- **(SSR) Rank-One Solutions Correspondence**: when `(SSR)` is exact, global minimizers lift to
primal-optimal solutions and rank-one primal-optimal solutions arise uniquely from global
minimizers. -/
theorem ssrSDP_rank_one_solutions {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hQ : T.IsQuadraticConstrained) (hexact : T.ssrSDP.primalOptVal = T.toSemialgebraicPOP.popInf) :
    (∀ (xStar : Fin d → ℝ) (θStar : Fin N → ℝ),
      T.toSemialgebraicPOP.IsGlobalMinimizer (Sum.elim xStar θStar) →
      T.ssrSDP.IsPrimalOptimal (T.ssrLift xStar θStar) ∧
        ((T.ssrLift xStar θStar).ofLp none).toMatrix = sparseMomentMatrix xStar θStar) ∧
      (∀ XStar : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b),
        T.ssrSDP.IsPrimalOptimal XStar → (XStar.ofLp none).toMatrix.rank = 1 →
        ∃! p : (Fin d → ℝ) × (Fin N → ℝ),
          T.toSemialgebraicPOP.IsGlobalMinimizer (Sum.elim p.1 p.2) ∧
            XStar = T.ssrLift p.1 p.2 ∧
            (XStar.ofLp none).toMatrix = sparseMomentMatrix p.1 p.2) := by
  refine ⟨fun xStar θStar hmin ↦ ?_, fun XStar hOpt hr ↦ ?_⟩
  · rw [SemialgebraicPOP.isGlobalMinimizer_iff_popInf_eq] at hmin
    have hfeas := T.mem_popFeasibleSet_toSemialgebraicPOP_iff.mp hmin.1
    refine ⟨MultiBlockSDP.isPrimalOptimal_iff_primalOptVal_eq.mpr
      ⟨T.ssrLift_mem_spectrahedron hQ hfeas, ?_⟩, ?_⟩
    · rw [hexact, hmin.2, T.eval_toSemialgebraicPOP_obj, T.primalObj_ssrLift hQ]
    · rw [ofLp_ssrLift_none, toMatrix_sparseMomentSymm]
  · obtain ⟨-, ⟨xStar, θStar⟩, hmin, hX_eq⟩ := T.ssrSDP_optimality_certificate hQ hOpt hr
    have hM : (XStar.ofLp none).toMatrix = sparseMomentMatrix xStar θStar := by
      rw [hX_eq, ofLp_ssrLift_none, toMatrix_sparseMomentSymm]
    refine ⟨(xStar, θStar), ⟨hmin, hX_eq, hM⟩, fun ⟨x', θ'⟩ ⟨_, _, hM'⟩ ↦ ?_⟩
    obtain ⟨hx, hθ⟩ := sparseMomentMatrix_injective (hM'.symm.trans hM); exact Prod.ext hx hθ

/-! ### Sparsity-vs-Lasserre Hierarchy Sandwich and Rounding Primitives -/

/-- **Hierarchy Sandwich**: under `T.IsQuadraticConstrained`, the `(SSR)` optimal value is bounded
above by the order-`2` dense Lasserre optimal value `T.toSemialgebraicPOP.lasserreOptVal 2`. -/
theorem ssrSDP_primalOptVal_le_lasserreOptVal_two {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hQ : T.IsQuadraticConstrained) :
    T.ssrSDP.primalOptVal ≤ T.toSemialgebraicPOP.lasserreOptVal 2 := by
  have hQ' := T.isQuadraticConstrained_iff.mp hQ; rw [SemialgebraicPOP.lasserreOptVal_def]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq, SemialgebraicPOP.isLasserreMomentFeasible_iff] at hy
  obtain ⟨hy0, hM_psd, hy_eq, hy_loc⟩ := hy
  let ψ : SparseBasisIdx d N → BoundedDegreeIndex (Fin d ⊕ Fin N) 2 :=
    fun u ↦ ⟨sparseBasisMonomial u, sparseBasisMonomial_degree_le_two u⟩
  let Mv := (momentMatrix 2 (truncatedRieszMap 2 y)).submatrix ψ ψ
  let Xv : Matrix.SymmFrobenius (SparseBasisIdx d N) :=
    Matrix.SymmFrobenius.ofIsSymm Mv ((momentMatrix_isSymm 2 (truncatedRieszMap 2 y)).submatrix ψ)
  have hXv_riesz : ∀ q : MvPolynomial (Fin d ⊕ Fin N) ℝ,
      q.support ⊆ sparseMomentMonomials d N →
      inner ℝ (sparsePolyMatrix d N q) Xv = truncatedRieszMap 2 y q := fun q hq ↦ by
    rw [inner_sparsePolyMatrix_apply, truncatedRieszMap_def]
    have hXv_rep : ∀ α : sparseMomentMonomials d N,
        Xv.toMatrix (sparseMonomialRep α).1 (sparseMonomialRep α).2 =
          y ⟨α.1, degree_le_four_of_mem_sparseMomentMonomials α.2⟩ := fun α ↦ by
      change momentMatrix 2 (truncatedRieszMap 2 y) (ψ (sparseMonomialRep α).1)
        (ψ (sparseMonomialRep α).2) = _
      rw [momentMatrix_truncatedRieszMap_apply]
      congr 1; exact Subtype.ext (sparseBasisMonomial_sparseMonomialRep α)
    simp_rw [hXv_rep]
    let emb : sparseMomentMonomials d N ↪ BoundedDegreeIndex (Fin d ⊕ Fin N) (2 * 2) :=
      ⟨fun α ↦ ⟨α.1, degree_le_four_of_mem_sparseMomentMonomials α.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    change (∑ α : sparseMomentMonomials d N, q.coeff (emb α).1 * y (emb α)) = _
    rw [← Finset.sum_map (Finset.univ : Finset (sparseMomentMonomials d N)) emb
      (fun γ ↦ q.coeff γ.1 * y γ)]
    refine Finset.sum_subset (Finset.subset_univ _) fun γ _ hγ ↦ ?_
    have hnot : γ.1 ∉ q.support := fun hm ↦ hγ <| Finset.mem_map.mpr
      ⟨⟨γ.1, hq hm⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  let Xloc : ∀ j : Fin lg, Matrix.SymmFrobenius (T.SsrBlockIdx (some j)) := fun j ↦
    let dj := 2 - polyHalfDegree (T.toSemialgebraicPOP.ineqCon j)
    have hdj : 1 ≤ dj := by
      have h1 : polyHalfDegree (T.toSemialgebraicPOP.ineqCon j) ≤ 1 := by
        rw [polyHalfDegree_le_iff, T.toSemialgebraicPOP_ineqCon]
        exact (MvPolynomial.totalDegree_rename_le Sum.inl (T.ineqConstraint j)).trans (hQ'.2.2.2 j)
      omega
    let φ : T.SsrBlockIdx (some j) → BoundedDegreeIndex (Fin d ⊕ Fin N) dj :=
      fun a ↦ ⟨orderOneMonomial a.1, (orderOneMonomial_degree_le_one a.1).trans hdj⟩
    Matrix.SymmFrobenius.ofIsSymm
      ((localizingMatrix dj (T.toSemialgebraicPOP.ineqCon j)
        (truncatedRieszMap 2 y)).submatrix φ φ)
      ((localizingMatrix_isSymm dj (T.toSemialgebraicPOP.ineqCon j)
        (truncatedRieszMap 2 y)).submatrix φ)
  let X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b) :=
    WithLp.toLp 2 fun | none => Xv | some j => Xloc j
  have hX_mem : X ∈ T.ssrSDP.spectrahedron := by
    rw [mem_spectrahedron_ssrSDP_iff]; refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro (_ | j)
      · exact hM_psd.submatrix ψ
      · dsimp [X, Xloc]; exact (hy_loc j).submatrix _
    · change momentMatrix 2 (truncatedRieszMap 2 y) (ψ (none, none)) (ψ (none, none)) = 1
      rw [momentMatrix_truncatedRieszMap_apply]; convert hy0 using 2; simp [ψ]
    · intro u₁ w₁ u₂ w₂ hsum
      change momentMatrix 2 (truncatedRieszMap 2 y) (ψ u₁) (ψ w₁) =
        momentMatrix 2 (truncatedRieszMap 2 y) (ψ u₂) (ψ w₂)
      rw [momentMatrix_truncatedRieszMap_apply, momentMatrix_truncatedRieszMap_apply]
      congr 1; exact Subtype.ext hsum
    · intro k α; change inner ℝ _ Xv = 0
      rw [hXv_riesz _ (mem_ssrEqMultipliers_iff.mp α.2).2]
      by_cases hk0 : T.toSemialgebraicPOP.eqCon k = 0
      · let αv : (Fin d ⊕ Fin N) →₀ ℕ := α.1
        change truncatedRieszMap 2 y
          (T.toSemialgebraicPOP.eqCon k * MvPolynomial.monomial αv 1) = 0
        rw [hk0, zero_mul, map_zero]
      · exact hy_eq k ⟨α.1, degree_le_four_sub_totalDegree_of_mem_ssrEqMultipliers hk0 α.2⟩
    · intro j a b
      have hvalid := (ssrLocIdxSet_argmax (N := N) (hQ'.2.2.2 j)).1 a.1 a.2 b.1 b.2
      change (Xloc j).toMatrix a b = inner ℝ _ Xv
      rw [hXv_riesz _ hvalid]; dsimp [Xloc]; rw [T.toSemialgebraicPOP_ineqCon]
  have hobj : T.ssrSDP.primalObj X = T.toSemialgebraicPOP.lasserreObjective 2 y := by
    rw [ssrSDP_primalObj_apply, SemialgebraicPOP.lasserreObjective_apply]
    exact hXv_riesz _ (T.support_obj_subset_sparseMomentMonomials hQ)
  rw [← hobj]; exact MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron hX_mem
/-- **Sparsity Exactness Implies Dense Lasserre Exactness**: under `T.IsQuadraticConstrained`, if
`(SSR)` is exact, then the order-`2` dense Lasserre relaxation is also exact. -/
theorem lasserreOptVal_two_eq_optVal_of_ssrSDP_exact {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (hQ : T.IsQuadraticConstrained)
    (hexact : T.ssrSDP.primalOptVal = T.toSemialgebraicPOP.popInf) :
    T.toSemialgebraicPOP.lasserreOptVal 2 = T.toSemialgebraicPOP.popInf :=
  le_antisymm
    (T.toSemialgebraicPOP.lasserreOptVal_le_popInf (T.minOrder_toSemialgebraicPOP_le_two hQ))
    (hexact ▸ T.ssrSDP_primalOptVal_le_lasserreOptVal_two hQ)

end PolyTLSProblem

/-- Binary sign rounding `binarySign a ∈ {1, -1}` sending `[0, ∞)` to `1` and `(-∞, 0)` to `-1`. -/
noncomputable def binarySign (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1
/-- Unapplied definitional equality for `binarySign`. -/
theorem binarySign_def : binarySign = fun a : ℝ ↦ if 0 ≤ a then 1 else -1 := by rfl
/-- Pointwise formula for `binarySign`. -/
theorem binarySign_apply (a : ℝ) : binarySign a = if 0 ≤ a then 1 else -1 := by rfl
/-- `binarySign a` always takes values in `{1, -1}`. -/
theorem binarySign_eq_one_or_neg_one (a : ℝ) : binarySign a = 1 ∨ binarySign a = -1 := by
  rw [binarySign_apply]; split_ifs <;> simp
/-- `binarySign 1 = 1`. -/
@[simp, grind =] theorem binarySign_one : binarySign 1 = 1 := by rw [binarySign_apply]; norm_num
/-- `binarySign (-1) = -1`. -/
@[simp, grind =] theorem binarySign_neg_one : binarySign (-1) = -1 := by
  rw [binarySign_apply]; norm_num

/-- Rounding procedure `roundSparseVec projX v` normalizing `v` by `v (none, none)`, projecting the
`x`-coordinates via `projX`, and applying `binarySign` to the `θ`-coordinates. -/
noncomputable def roundSparseVec {d N : ℕ} (projX : (Fin d → ℝ) → (Fin d → ℝ))
    (v : SparseBasisIdx d N → ℝ) : (Fin d → ℝ) × (Fin N → ℝ) :=
  let v' := (v (none, none))⁻¹ • v
  (projX (fun a ↦ v' (some a, none)), fun i ↦ binarySign (v' (none, some i)))
/-- Unapplied definitional equality for `roundSparseVec`. -/
theorem roundSparseVec_def {d N : ℕ} (projX : (Fin d → ℝ) → (Fin d → ℝ)) :
    roundSparseVec (N := N) projX = fun v ↦
      let v' := (v (none, none))⁻¹ • v
      (projX (fun a ↦ v' (some a, none)), fun i ↦ binarySign (v' (none, some i))) := by rfl
/-- Pointwise formula for `roundSparseVec`. -/
theorem roundSparseVec_apply {d N : ℕ} (projX : (Fin d → ℝ) → (Fin d → ℝ))
    (v : SparseBasisIdx d N → ℝ) : roundSparseVec projX v =
      (projX (fun a ↦ (v (none, none))⁻¹ * v (some a, none)),
        fun i ↦ binarySign ((v (none, none))⁻¹ * v (none, some i))) := by rfl

namespace PolyTLSProblem

/-- Whenever `projX` maps into `T.domain`, `roundSparseVec projX v` returns a binary-feasible pair
in `T.binaryFeasibleSet`. -/
theorem roundSparseVec_mem_binaryFeasibleSet {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {projX : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : ∀ z, projX z ∈ T.domain)
    (v : SparseBasisIdx d N → ℝ) : roundSparseVec projX v ∈ T.binaryFeasibleSet :=
  T.mem_binaryFeasibleSet_iff.mpr ⟨hproj _, fun _ ↦ binarySign_eq_one_or_neg_one _⟩
/-- Exact recovery of `(x, θ) ∈ T.binaryFeasibleSet` by `roundSparseVec` from any nonzero scalar
multiple `c • sparseBasisVec x θ` (`c ≠ 0`) when `projX x = x`. -/
theorem roundSparseVec_smul_sparseBasisVec {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {projX : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ} {θ : Fin N → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hfeas : (x, θ) ∈ T.binaryFeasibleSet) (hproj : projX x = x) :
    roundSparseVec projX (c • sparseBasisVec x θ) = (x, θ) := by
  have hθ := (T.mem_binaryFeasibleSet_iff.mp hfeas).2; rw [roundSparseVec_apply]
  simp only [Pi.smul_apply, smul_eq_mul, sparseBasisVec_none_none, mul_one,
    sparseBasisVec_some_none, sparseBasisVec_none_some, inv_mul_cancel_left₀ hc]
  refine Prod.ext hproj (funext fun i ↦ ?_)
  have hθi : θ i = 1 ∨ θ i = -1 := hθ i; rcases hθi with hi | hi <;> simp [hi]
/-- Zero relative suboptimality `relSuboptimality T.ssrSDP.primalOptVal.toReal
(T.binaryObjective xHat θHat) = 0` at a feasible candidate `(xHat, θHat) ∈ T.binaryFeasibleSet`
(with `T.ssrSDP.primalOptVal ≠ ⊥`) certifies both exactness of `(SSR)` and global optimality. -/
theorem relSuboptimality_eq_zero_iff_exact_and_minimizer {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (hQ : T.IsQuadraticConstrained)
    (hbot : T.ssrSDP.primalOptVal ≠ ⊥) {xHat : Fin d → ℝ} {θHat : Fin N → ℝ}
    (hfeas : (xHat, θHat) ∈ T.binaryFeasibleSet) :
    relSuboptimality T.ssrSDP.primalOptVal.toReal (T.binaryObjective xHat θHat) = 0 ↔
      T.ssrSDP.primalOptVal = T.toSemialgebraicPOP.popInf ∧
        T.toSemialgebraicPOP.IsGlobalMinimizer (Sum.elim xHat θHat) := by
  have hpop := T.mem_popFeasibleSet_toSemialgebraicPOP_iff.mpr hfeas
  have hlb := T.ssrSDP_primalOptVal_le_optVal hQ
  have hub : T.toSemialgebraicPOP.popInf ≤ (T.binaryObjective xHat θHat : EReal) :=
    T.eval_toSemialgebraicPOP_obj xHat θHat ▸ SemialgebraicPOP.popInf_le_of_mem hpop
  have hcoe : (T.ssrSDP.primalOptVal.toReal : EReal) = T.ssrSDP.primalOptVal :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hlb.trans hub)) hbot
  rw [relSuboptimality_eq_zero_iff, SemialgebraicPOP.isGlobalMinimizer_iff_popInf_eq,
    T.eval_toSemialgebraicPOP_obj]
  refine ⟨fun heq ↦ ?_, fun ⟨hexact, _, hmin⟩ ↦
    EReal.coe_eq_coe_iff.mp (hcoe.trans (hexact.trans hmin))⟩
  have heqE : T.ssrSDP.primalOptVal = (T.binaryObjective xHat θHat : EReal) := by rw [← hcoe, heq]
  exact ⟨le_antisymm hlb (heqE ▸ hub), hpop, le_antisymm hub (heqE ▸ hlb)⟩

end PolyTLSProblem

end Papers.arxiv_2109_03349
