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

public import Papers.arxiv_2109_03349.SparseRelaxation

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum

/-!
# Dual Warmstart via Correlative Sparsity and Semi-Proximal ADMM

This module formalizes the dual warmstart construction combining the correlative-sparse
semidefinite relaxation (`CSSR`), positive semidefinite dual slack assembly, and the
semi-proximal alternating direction method of multipliers (`ADMM+`) from Heng Yang and Luca
Carlone, *Certifiably Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and
Scalable Global Optimization* (`arXiv:2109.03349v1`), verified under standard Lean axioms:

1. **Correlative objective decomposition and per-measurement basis**: per-measurement TLS cost
   terms `PolyTLSProblem.cssrTermObj`, per-measurement basis indices `CssrBasisIdx` of constant
   dimension `2 * d + 2`, embeddings `cssrBasisEmbed`, moment matrices `cssrMomentMatrix`, and
   monomial and affine moment constraint counts (`card_cssrMomentMonomials`,
   `cssrMomentConstraintCount`).
2. **Correlative-sparse multi-block SDP (`CSSR`)**: single-measurement subproblems
   `PolyTLSProblem.cssrSubproblem`, the coupled multi-block relaxation `PolyTLSProblem.cssrSDP`
   enforcing overlapping `[1; x][1; x]ᵀ` blocks across measurements, correlative primal lifting
   `PolyTLSProblem.cssrLift`, and lower-bound relaxation inequalities.
3. **Dual PSD slack assembly**: zero-padded symmetric Frobenius principal extensions
   `embedSymmFrobenius`, preservation of positive semidefiniteness and inner-product pullback
   identities, per-measurement moment and localizing slack lifts, and full blockwise PSD dual
   slack assembly `PolyTLSProblem.cssrAssembleDual`.
4. **Semi-proximal ADMM (`ADMM+`)**: Schur-complement operator `MultiBlockSDP.schurMap` and
   linear equivalence `MultiBlockSDP.schurEquiv` under surjective primal constraints, the single
   iteration operator `MultiBlockSDP.admmPlusStep`, dual-cone membership of updated slacks,
   fixed-point KKT equivalence, and exact stationarity at KKT triples.

## Source correspondence

Corresponds to `arXiv:2109.03349v1`:
- `\label{sec:app-dual-warmstart}`, `\eqref{eq:csliftingmonomial}`,
  `\eqref{eq:csmomentmat}`, `\eqref{eq:objectivesparsecs}`–`\eqref{eq:correlativerelax}`
  (`sections/app-dual-warmstart.tex`): `PolyTLSProblem.cssrTermObj`,
  `PolyTLSProblem.sum_cssrTermObj_eq_binaryObjective`, `CssrBasisIdx`, `card_cssrBasisIdx`,
  `cssrBasisEmbed`, `cssrBasisVec`, `cssrMomentMatrix`, `cssrMomentSymm`, `cssrMomentMonomials`,
  `card_cssrMomentMonomials`, `cssrMomentConstraintCount`, `PolyTLSProblem.cssrSubproblem`,
  `PolyTLSProblem.cssrSDP`, `PolyTLSProblem.cssrLift`,
  `PolyTLSProblem.cssrSDP_primalOptVal_le_optVal`.
- `\eqref{eq:definebarS}`–`\eqref{eq:assembleSj}` (`sections/app-dual-warmstart.tex`):
  `embedSymmFrobenius`, `posSemidef_toMatrix_embedSymmFrobenius`, `inner_embedSymmFrobenius_left`,
  `cssrLiftDualMoment`, `inner_cssrLiftDualMoment_sparseMomentSymm`, `cssrAssembleDualMoment`,
  `cssrLiftDualLoc`, `cssrAssembleDualLoc`, `PolyTLSProblem.cssrAssembleDual`,
  `PolyTLSProblem.cssrAssembleDual_mem_cone`.
- `\label{sec:app-admmplus}`, `\eqref{eq:admmpluslinsolve1}`,
  `\eqref{eq:admmplusprojpsd}`, `\eqref{eq:admmpluslinsolve2}`
  (`sections/app-dual-warmstart.tex`, `sections/app-alg-admmplus.tex`):
  `MultiBlockSDP.schurMap`, `MultiBlockSDP.bijective_schurMap_of_surjective`,
  `MultiBlockSDP.schurEquiv`, `MultiBlockSDP.admmPlusYHat`, `MultiBlockSDP.admmPlusM`,
  `MultiBlockSDP.admmPlusSNext`, `MultiBlockSDP.admmPlusYNext`, `MultiBlockSDP.admmPlusXNext`,
  `MultiBlockSDP.admmPlusStep`, `MultiBlockSDP.admmPlusSNext_mem_cone`,
  `MultiBlockSDP.admmPlusStep_fixedPoint_iff_isKKT`, `MultiBlockSDP.admmPlusStep_of_isKKT`.
-/

public section

namespace Papers.arxiv_2109_03349

open Optimization.SumOfSquares

/-! ### Correlative Objective Decomposition and Per-Measurement Monomial Basis -/

namespace PolyTLSProblem
variable {d N lh lg : ℕ}

/-- Per-measurement correlative TLS objective term `p_i(x, θ_i)` splitting the regularizer evenly
across the `N` measurements. -/
noncomputable def cssrTermObj (T : PolyTLSProblem d N lh lg) (i : Fin N) (x : Fin d → ℝ)
    (θi : ℝ) : ℝ :=
  ((1 + θi) / 2 * (MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2) + (1 - θi) / 2) +
    (1 / (N : ℝ)) * MvPolynomial.eval x T.reg

/-- Unapplied definitional equality for `PolyTLSProblem.cssrTermObj`. -/
theorem cssrTermObj_def (T : PolyTLSProblem d N lh lg) (i : Fin N) :
    T.cssrTermObj i = fun x θi ↦
      ((1 + θi) / 2 * (MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2) + (1 - θi) / 2) +
        (1 / (N : ℝ)) * MvPolynomial.eval x T.reg := by rfl

/-- Pointwise evaluation of `PolyTLSProblem.cssrTermObj`. -/
@[simp, grind =] theorem cssrTermObj_apply (T : PolyTLSProblem d N lh lg) (i : Fin N)
    (x : Fin d → ℝ) (θi : ℝ) :
    T.cssrTermObj i x θi =
      ((1 + θi) / 2 * (MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2) + (1 - θi) / 2) +
        (1 / (N : ℝ)) * MvPolynomial.eval x T.reg := by rfl

/-- For `0 < N`, summing `T.cssrTermObj i x (θ i)` over `i : Fin N` recovers
`T.binaryObjective x θ`. -/
theorem sum_cssrTermObj_eq_binaryObjective (T : PolyTLSProblem d N lh lg) (hN : 0 < N)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    (∑ i : Fin N, T.cssrTermObj i x (θ i)) = T.binaryObjective x θ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [cssrTermObj_apply, binaryObjective_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  field_simp [hN0]

end PolyTLSProblem

/-- Per-measurement basis index type `Option (Fin d) × Bool` of `[1 ; x ; θ_i ; θ_i x]` with
`(u, false) ↔ [1 ; x]` and `(u, true) ↔ θ_i [1 ; x]`. -/
abbrev CssrBasisIdx (d : ℕ) : Type := Option (Fin d) × Bool

/-- Constant cardinality `2 * d + 2` of `CssrBasisIdx d`. -/
theorem card_cssrBasisIdx (d : ℕ) : Fintype.card (CssrBasisIdx d) = 2 * d + 2 := by
  simp only [CssrBasisIdx, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- Injective embedding of `CssrBasisIdx d` into `SparseBasisIdx d N` at measurement `i : Fin N`,
sending `(u, false) ↦ (u, none)` and `(u, true) ↦ (u, some i)`. -/
def cssrBasisEmbed {d N : ℕ} (i : Fin N) : CssrBasisIdx d ↪ SparseBasisIdx d N where
  toFun p := (p.1, cond p.2 (some i) none)
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨u₁, _ | _⟩ <;> rcases p₂ with ⟨u₂, _ | _⟩ <;>
      simp only [Prod.mk.injEq, Bool.cond_false, Bool.cond_true, reduceCtorEq, and_false] at h
    · exact Prod.ext h.1 rfl
    · exact Prod.ext h.1 rfl

/-- Evaluation of `cssrBasisEmbed i` at `(u, false)`. -/
@[simp, grind =] theorem cssrBasisEmbed_false {d N : ℕ} (i : Fin N) (u : Option (Fin d)) :
    cssrBasisEmbed i (u, false) = (u, none) := by rfl

/-- Evaluation of `cssrBasisEmbed i` at `(u, true)`. -/
@[simp, grind =] theorem cssrBasisEmbed_true {d N : ℕ} (i : Fin N) (u : Option (Fin d)) :
    cssrBasisEmbed i (u, true) = (u, some i) := by rfl

section CssrBasis
variable {d : ℕ}

/-- Per-measurement correlative basis vector `v_i(x, θ_i) : CssrBasisIdx d → ℝ`. -/
def cssrBasisVec (x : Fin d → ℝ) (θi : ℝ) : CssrBasisIdx d → ℝ :=
  fun u ↦ Option.elim u.1 1 x * cond u.2 θi 1

/-- Unapplied definitional equality for `cssrBasisVec`. -/
theorem cssrBasisVec_def (x : Fin d → ℝ) (θi : ℝ) :
    cssrBasisVec x θi = fun u ↦ Option.elim u.1 1 x * cond u.2 θi 1 := by rfl

/-- Pointwise evaluation of `cssrBasisVec`. -/
theorem cssrBasisVec_apply (x : Fin d → ℝ) (θi : ℝ) (u : CssrBasisIdx d) :
    cssrBasisVec x θi u = Option.elim u.1 1 x * cond u.2 θi 1 := by rfl

/-- Evaluation of `cssrBasisVec` at `(none, false)`. -/
@[simp, grind =] theorem cssrBasisVec_none_false (x : Fin d → ℝ) (θi : ℝ) :
    cssrBasisVec x θi (none, false) = 1 := by simp [cssrBasisVec_apply]

/-- Evaluation of `cssrBasisVec` at `(some a, false)`. -/
@[simp, grind =] theorem cssrBasisVec_some_false (x : Fin d → ℝ) (θi : ℝ) (a : Fin d) :
    cssrBasisVec x θi (some a, false) = x a := by simp [cssrBasisVec_apply]

/-- Evaluation of `cssrBasisVec` at `(none, true)`. -/
@[simp, grind =] theorem cssrBasisVec_none_true (x : Fin d → ℝ) (θi : ℝ) :
    cssrBasisVec x θi (none, true) = θi := by simp [cssrBasisVec_apply]

/-- Evaluation of `cssrBasisVec` at `(some a, true)`. -/
@[simp, grind =] theorem cssrBasisVec_some_true (x : Fin d → ℝ) (θi : ℝ) (a : Fin d) :
    cssrBasisVec x θi (some a, true) = x a * θi := by simp [cssrBasisVec_apply]

/-- Compatibility between `cssrBasisVec` and `sparseBasisVec` along `cssrBasisEmbed i`. -/
@[simp] theorem sparseBasisVec_cssrBasisEmbed {N : ℕ} (i : Fin N)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) (u : CssrBasisIdx d) :
    sparseBasisVec x θ (cssrBasisEmbed i u) = cssrBasisVec x (θ i) u := by
  rcases u with ⟨_ | a, _ | _⟩ <;> simp

/-- Rank-one per-measurement correlative moment matrix `v_i(x, θ_i) v_i(x, θ_i)ᵀ`. -/
def cssrMomentMatrix (x : Fin d → ℝ) (θi : ℝ) : Matrix (CssrBasisIdx d) (CssrBasisIdx d) ℝ :=
  Matrix.vecMulVec (cssrBasisVec x θi) (cssrBasisVec x θi)

/-- Definitional outer-product formula for `cssrMomentMatrix`. -/
theorem cssrMomentMatrix_def (x : Fin d → ℝ) (θi : ℝ) :
    cssrMomentMatrix x θi = Matrix.vecMulVec (cssrBasisVec x θi) (cssrBasisVec x θi) := by rfl

/-- Entrywise evaluation of `cssrMomentMatrix`. -/
@[simp, grind =] theorem cssrMomentMatrix_apply (x : Fin d → ℝ) (θi : ℝ) (u w : CssrBasisIdx d) :
    cssrMomentMatrix x θi u w = cssrBasisVec x θi u * cssrBasisVec x θi w := by rfl

/-- `cssrMomentMatrix x (θ i)` is the principal submatrix of `sparseMomentMatrix x θ` indexed by
`cssrBasisEmbed i`. -/
theorem cssrMomentMatrix_eq_submatrix_sparseMomentMatrix {N : ℕ} (i : Fin N) (x : Fin d → ℝ)
    (θ : Fin N → ℝ) :
    cssrMomentMatrix x (θ i) =
      (sparseMomentMatrix x θ).submatrix (cssrBasisEmbed i) (cssrBasisEmbed i) := by
  ext u w; simp

/-- Symmetric Frobenius element representing `cssrMomentMatrix x θi`. -/
noncomputable def cssrMomentSymm (x : Fin d → ℝ) (θi : ℝ) :
    Matrix.SymmFrobenius (CssrBasisIdx d) :=
  Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (cssrBasisVec x θi))

/-- Definitional formula for `cssrMomentSymm`. -/
theorem cssrMomentSymm_def (x : Fin d → ℝ) (θi : ℝ) :
    cssrMomentSymm x θi = Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (cssrBasisVec x θi)) := by
  rfl

/-- Underlying matrix of `cssrMomentSymm x θi` is `cssrMomentMatrix x θi`. -/
@[simp, grind =] theorem toMatrix_cssrMomentSymm (x : Fin d → ℝ) (θi : ℝ) :
    (cssrMomentSymm x θi).toMatrix = cssrMomentMatrix x θi := by
  rw [cssrMomentSymm_def, Matrix.SymmFrobenius.toMatrix_outerSelf, cssrMomentMatrix_def]

/-- Positive semidefiniteness of `cssrMomentMatrix x θi`. -/
theorem posSemidef_cssrMomentMatrix (x : Fin d → ℝ) (θi : ℝ) :
    (cssrMomentMatrix x θi).PosSemidef := by
  rw [← toMatrix_cssrMomentSymm, cssrMomentSymm_def]
  exact Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _

/-- Every `cssrMomentMatrix x θi` has rank `1`. -/
theorem rank_cssrMomentMatrix (x : Fin d → ℝ) (θi : ℝ) : (cssrMomentMatrix x θi).rank = 1 := by
  rw [cssrMomentMatrix_def]; refine le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_; by_contra hlt
  have hrange0 :
      LinearMap.range (Matrix.vecMulVec (cssrBasisVec x θi) (cssrBasisVec x θi)).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by change (Matrix.vecMulVec _ _).rank = 0; omega)
  have hcol : (Matrix.vecMulVec (cssrBasisVec x θi) (cssrBasisVec x θi)).mulVec
      (Pi.single (none, false) 1) = 0 :=
    (Submodule.mem_bot ℝ).mp (hrange0 ▸ ⟨Pi.single (none, false) 1, rfl⟩)
  have h01 : (1 : ℝ) = 0 := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.vecMulVec_apply] using
      congrFun hcol (none, false)
  exact one_ne_zero h01

end CssrBasis

/-- Unique monomial exponent set `mono(X_{v_i})` of a single-measurement correlative moment
matrix, represented on `Fin d ⊕ Fin 1` via `sparseMomentMonomials d 1`. -/
noncomputable abbrev cssrMomentMonomials (d : ℕ) : Finset ((Fin d ⊕ Fin 1) →₀ ℕ) :=
  sparseMomentMonomials d 1

/-- The number of unique monomials in each correlative moment matrix `X_{v_i}` equals
`3 * triNum (1 + d)`. -/
theorem card_cssrMomentMonomials (d : ℕ) :
    (sparseMomentMonomials d 1).card = 3 * triNum (1 + d) := by
  rw [card_sparseMomentMonomials]
  have h2 : triNum (1 + 1) = 3 := by simp [triNum_apply]
  rw [h2, mul_comm]

/-- Number `triNum (2 * d + 2) - 3 * triNum (1 + d) + 1` of affine moment constraints per
correlative moment block `X_{v_i}`. -/
def cssrMomentConstraintCount (d : ℕ) : ℕ :=
  triNum (2 * d + 2) - 3 * triNum (1 + d) + 1

/-- Unapplied definitional equality for `cssrMomentConstraintCount`. -/
theorem cssrMomentConstraintCount_def :
    cssrMomentConstraintCount = fun d ↦ triNum (2 * d + 2) - 3 * triNum (1 + d) + 1 := by rfl

/-- Pointwise evaluation of `cssrMomentConstraintCount`. -/
@[simp, grind =] theorem cssrMomentConstraintCount_apply (d : ℕ) :
    cssrMomentConstraintCount d = triNum (2 * d + 2) - 3 * triNum (1 + d) + 1 := by rfl

/-- `cssrMomentConstraintCount d` coincides with `sparseMomentConstraintCount d 1`. -/
theorem cssrMomentConstraintCount_eq_sparseMomentConstraintCount_one (d : ℕ) :
    cssrMomentConstraintCount d = sparseMomentConstraintCount d 1 := by
  rw [cssrMomentConstraintCount_apply, sparseMomentConstraintCount_apply]
  have h1 : (1 + d) * (1 + 1) = 2 * d + 2 := by ring
  have h2 : triNum (1 + 1) = 3 := by simp [triNum_apply]
  rw [h1, h2, mul_comm (triNum (1 + d)) 3]

/-! ### Zero-Padded Symmetric Matrix Embedding and Dual PSD Slack Assembly -/

section EmbedSymmFrobenius
variable {α β : Type*} [Fintype α] [DecidableEq β]

private def embedMatrix (f : α ↪ β) (M : Matrix α α ℝ) : Matrix β β ℝ :=
  fun b₁ b₂ ↦ ∑ a₁ : α, ∑ a₂ : α, if f a₁ = b₁ ∧ f a₂ = b₂ then M a₁ a₂ else 0

private lemma isSymm_embedMatrix (f : α ↪ β) {M : Matrix α α ℝ} (hM : M.IsSymm) :
    (embedMatrix f M).IsSymm := by
  ext b₁ b₂
  simp only [Matrix.transpose_apply, embedMatrix]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact hM.apply a₁ a₂
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

/-- Zero-padded symmetric Frobenius principal extension along an embedding `f : α ↪ β`, whose
`(b₁, b₂)` entry equals `S.toMatrix a₁ a₂` whenever `f a₁ = b₁ ∧ f a₂ = b₂` and `0` otherwise. -/
noncomputable def embedSymmFrobenius (f : α ↪ β) (S : Matrix.SymmFrobenius α) :
    Matrix.SymmFrobenius β :=
  Matrix.SymmFrobenius.ofIsSymm (embedMatrix f S.toMatrix)
    (isSymm_embedMatrix f S.isSymm_toMatrix)

/-- Entrywise sum formula for `(embedSymmFrobenius f S).toMatrix`. -/
theorem toMatrix_embedSymmFrobenius_apply (f : α ↪ β) (S : Matrix.SymmFrobenius α) (b₁ b₂ : β) :
    (embedSymmFrobenius f S).toMatrix b₁ b₂ =
      ∑ a₁ : α, ∑ a₂ : α, if f a₁ = b₁ ∧ f a₂ = b₂ then S.toMatrix a₁ a₂ else 0 := by
  rw [embedSymmFrobenius, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; rfl

/-- On embedded indices `(f a₁, f a₂)`, `embedSymmFrobenius f S` recovers `S.toMatrix a₁ a₂`. -/
@[simp, grind =] theorem toMatrix_embedSymmFrobenius_embed (f : α ↪ β)
    (S : Matrix.SymmFrobenius α) (a₁ a₂ : α) :
    (embedSymmFrobenius f S).toMatrix (f a₁) (f a₂) = S.toMatrix a₁ a₂ := by
  rw [toMatrix_embedSymmFrobenius_apply, Finset.sum_eq_single a₁, Finset.sum_eq_single a₂]
  · simp
  · intro a₂' _ hne; simp [f.injective.ne hne]
  · exact fun h ↦ absurd (Finset.mem_univ a₂) h
  · intro a₁' _ hne; exact Finset.sum_eq_zero fun a₂' _ ↦ by simp [f.injective.ne hne]
  · exact fun h ↦ absurd (Finset.mem_univ a₁) h

/-- Outside the range of `f × f`, `(embedSymmFrobenius f S).toMatrix b₁ b₂` vanishes. -/
theorem toMatrix_embedSymmFrobenius_of_not_exists (f : α ↪ β) (S : Matrix.SymmFrobenius α)
    {b₁ b₂ : β} (h : ¬∃ a₁ a₂ : α, f a₁ = b₁ ∧ f a₂ = b₂) :
    (embedSymmFrobenius f S).toMatrix b₁ b₂ = 0 := by
  rw [toMatrix_embedSymmFrobenius_apply]
  refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ ?_
  exact ite_eq_right_iff.mpr fun hab ↦ absurd ⟨a₁, a₂, hab⟩ h

section Inner

/-- Inner product of `embedSymmFrobenius f S` with any `X : Matrix.SymmFrobenius β` pulls back to
the principal submatrix of `X` along `f`. -/
theorem inner_embedSymmFrobenius_left [Fintype β] (f : α ↪ β) (S : Matrix.SymmFrobenius α)
    (X : Matrix.SymmFrobenius β) :
    inner ℝ (embedSymmFrobenius f S) X =
      ∑ a₁ : α, ∑ a₂ : α, S.toMatrix a₁ a₂ * X.toMatrix (f a₁) (f a₂) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  calc ∑ b₁ : β, ∑ b₂ : β, (embedSymmFrobenius f S).toMatrix b₁ b₂ * X.toMatrix b₁ b₂
      = ∑ b₁ : β, ∑ b₂ : β, ∑ a₁ : α, ∑ a₂ : α,
          if f a₁ = b₁ ∧ f a₂ = b₂ then S.toMatrix a₁ a₂ * X.toMatrix b₁ b₂ else 0 := by
        refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
        rw [toMatrix_embedSymmFrobenius_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ b₁ : β, ∑ a₁ : α, ∑ a₂ : α, ∑ b₂ : β,
          if f a₁ = b₁ ∧ f a₂ = b₂ then S.toMatrix a₁ a₂ * X.toMatrix b₁ b₂ else 0 := by
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
    _ = ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
          if f a₁ = b₁ ∧ f a₂ = b₂ then S.toMatrix a₁ a₂ * X.toMatrix b₁ b₂ else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
    _ = ∑ a₁ : α, ∑ a₂ : α, S.toMatrix a₁ a₂ * X.toMatrix (f a₁) (f a₂) := by
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
        rw [Finset.sum_eq_single (f a₁)]
        · rw [Finset.sum_eq_single (f a₂)]
          · simp
          · intro b₂ _ hb₂; simp [Ne.symm hb₂]
          · exact fun h ↦ absurd (Finset.mem_univ (f a₂)) h
        · intro b₁ _ hb₁
          exact Finset.sum_eq_zero fun b₂ _ ↦ by simp [Ne.symm hb₁]
        · exact fun h ↦ absurd (Finset.mem_univ (f a₁)) h

/-- Zero-padded symmetric embedding preserves positive semidefiniteness. -/
theorem posSemidef_toMatrix_embedSymmFrobenius [Finite β] (f : α ↪ β)
    {S : Matrix.SymmFrobenius α} (hS : S.toMatrix.PosSemidef) :
    (embedSymmFrobenius f S).toMatrix.PosSemidef := by
  let : Fintype β := Fintype.ofFinite β
  rw [Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
  intro v
  rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp, real_inner_comm]
  let w : EuclideanSpace ℝ α := WithLp.toLp 2 (fun a ↦ v.ofLp (f a))
  have hv : inner ℝ (embedSymmFrobenius f S) (Matrix.SymmFrobenius.outerSelf v) =
      ∑ a₁ : α, ∑ a₂ : α, S.toMatrix a₁ a₂ * (v.ofLp (f a₁) * v.ofLp (f a₂)) := by
    rw [inner_embedSymmFrobenius_left]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  have hrew : inner ℝ (embedSymmFrobenius f S) (Matrix.SymmFrobenius.outerSelf v) =
      inner ℝ S (Matrix.SymmFrobenius.outerSelf w) := by
    rw [hv, Matrix.SymmFrobenius.inner_eq_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, WithLp.ofLp_toLp]
  rw [hrew, real_inner_comm, Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp]
  exact Matrix.SymmFrobenius.posSemidef_toMatrix_iff.mp hS w

end Inner

end EmbedSymmFrobenius

/-- Canonical embedding `SparseBasisIdx d 1 ↪ SparseBasisIdx d N` selecting measurement `i`. -/
def sparseOneEmbed {d N : ℕ} (i : Fin N) : SparseBasisIdx d 1 ↪ SparseBasisIdx d N where
  toFun p := (p.1, p.2.map fun _ ↦ i)
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨u₁, _ | k₁⟩ <;> rcases p₂ with ⟨u₂, _ | k₂⟩ <;>
      simp only [Prod.mk.injEq, Option.map_none, Option.map_some, reduceCtorEq, and_false] at h
    · exact Prod.ext h.1 rfl
    · exact Prod.ext h.1 (congrArg some (Subsingleton.elim k₁ k₂))

/-- Evaluation of `sparseOneEmbed i` at `(u, none)`. -/
@[simp, grind =] theorem sparseOneEmbed_none {d N : ℕ} (i : Fin N) (u : Option (Fin d)) :
    sparseOneEmbed i (u, none) = (u, none) := by rfl

/-- Evaluation of `sparseOneEmbed i` at `(u, some k)`. -/
@[simp, grind =] theorem sparseOneEmbed_some {d N : ℕ} (i : Fin N) (u : Option (Fin d))
    (k : Fin 1) : sparseOneEmbed i (u, some k) = (u, some i) := by rfl

/-- Canonical embedding `OrderOneIdx d 1 ↪ OrderOneIdx d N` selecting measurement `i`. -/
def orderOneEmbed {d N : ℕ} (i : Fin N) : OrderOneIdx d 1 ↪ OrderOneIdx d N where
  toFun u := u.map (Sum.map id fun _ ↦ i)
  inj' u₁ u₂ h := by
    rcases u₁ with _ | (a₁ | k₁) <;> rcases u₂ with _ | (a₂ | k₂) <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq, Sum.map_inl, Sum.map_inr,
        id_eq, Sum.inl.injEq, reduceCtorEq] at h
    · rfl
    · exact congrArg (some ∘ Sum.inl) h
    · exact congrArg (some ∘ Sum.inr) (Subsingleton.elim k₁ k₂)

@[simp] private theorem orderOneEmbed_none (d : ℕ) {N : ℕ} (i : Fin N) :
    orderOneEmbed (d := d) i none = none := rfl

@[simp] private theorem orderOneEmbed_some_inl (d : ℕ) {N : ℕ} (i : Fin N) (a : Fin d) :
    orderOneEmbed i (some (Sum.inl a)) = some (Sum.inl a) := rfl

@[simp] private theorem orderOneEmbed_some_inr (d : ℕ) {N : ℕ} (i : Fin N) (k : Fin 1) :
    orderOneEmbed (d := d) i (some (Sum.inr k)) = some (Sum.inr i) := rfl

/-- `orderOneEmbed i` restricts to an embedding on `ssrLocIdxSet` for any inequality `g`. -/
noncomputable def ssrLocEmbed {d N : ℕ} (i : Fin N) (g : MvPolynomial (Fin d) ℝ) :
    {u : OrderOneIdx d 1 // u ∈ ssrLocIdxSet d 1 g} ↪
      {u : OrderOneIdx d N // u ∈ ssrLocIdxSet d N g} where
  toFun u := ⟨orderOneEmbed i u.1, by
    rcases mem_ssrLocIdxSet_iff.mp u.2 with hg0 | hne
    · exact mem_ssrLocIdxSet_iff.mpr (Or.inl hg0)
    · refine mem_ssrLocIdxSet_iff.mpr (Or.inr fun a ha ↦ ?_)
      rcases hu : u.1 with _ | (b | k)
      · rw [hu, orderOneEmbed_none] at ha; exact absurd ha (by simp)
      · exact hne b hu
      · rw [hu, orderOneEmbed_some_inr] at ha; exact absurd ha (by simp)⟩
  inj' u₁ u₂ h := Subtype.ext ((orderOneEmbed i).injective (congrArg Subtype.val h))

/-- Zero-padded lift `\bar{S}_{v_i}` of a per-measurement moment dual slack `Si` into
`Matrix.SymmFrobenius (SparseBasisIdx d N)`. -/
noncomputable def cssrLiftDualMoment {d N : ℕ} (i : Fin N)
    (Si : Matrix.SymmFrobenius (SparseBasisIdx d 1)) :
    Matrix.SymmFrobenius (SparseBasisIdx d N) :=
  embedSymmFrobenius (sparseOneEmbed i) Si

/-- Definitional formula for `cssrLiftDualMoment`. -/
theorem cssrLiftDualMoment_def {d N : ℕ} (i : Fin N)
    (Si : Matrix.SymmFrobenius (SparseBasisIdx d 1)) :
    cssrLiftDualMoment i Si = embedSymmFrobenius (sparseOneEmbed i) Si := by rfl

/-- Polynomial moment-pairing identity `⟨\bar{S}_{v_i}, X_v(x, θ)⟩ = ⟨S_{v_i}, X_{v_i}(x, θ_i)⟩`
on proper rank-one moment matrices. -/
theorem inner_cssrLiftDualMoment_sparseMomentSymm {d N : ℕ} (i : Fin N)
    (Si : Matrix.SymmFrobenius (SparseBasisIdx d 1)) (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    inner ℝ (cssrLiftDualMoment i Si) (sparseMomentSymm x θ) =
      inner ℝ Si (sparseMomentSymm x (fun _ : Fin 1 ↦ θ i)) := by
  rw [cssrLiftDualMoment_def, inner_embedSymmFrobenius_left, Matrix.SymmFrobenius.inner_eq_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [toMatrix_sparseMomentSymm, toMatrix_sparseMomentSymm, sparseMomentMatrix_apply,
    sparseMomentMatrix_apply]
  have hv : ∀ a : SparseBasisIdx d 1,
      sparseBasisVec x θ (sparseOneEmbed i a) = sparseBasisVec x (fun _ : Fin 1 ↦ θ i) a := by
    rintro ⟨_ | c, _ | k⟩ <;> simp
  rw [hv a₁, hv a₂]

/-- Assembled moment dual slack `S_v = ∑ i, \bar{S}_{v_i}` on `SparseBasisIdx d N`. -/
noncomputable def cssrAssembleDualMoment {d N : ℕ}
    (S_c : Fin N → Matrix.SymmFrobenius (SparseBasisIdx d 1)) :
    Matrix.SymmFrobenius (SparseBasisIdx d N) :=
  ∑ i : Fin N, cssrLiftDualMoment i (S_c i)

/-- Definitional sum formula for `cssrAssembleDualMoment`. -/
theorem cssrAssembleDualMoment_def {d N : ℕ}
    (S_c : Fin N → Matrix.SymmFrobenius (SparseBasisIdx d 1)) :
    cssrAssembleDualMoment S_c = ∑ i : Fin N, cssrLiftDualMoment i (S_c i) := by rfl

/-- Zero-padded lift `\bar{S}_{i, j}` of a per-measurement localizing dual slack `Sij`. -/
noncomputable def cssrLiftDualLoc {d N : ℕ} (g : MvPolynomial (Fin d) ℝ) (i : Fin N)
    (Sij : Matrix.SymmFrobenius {u : OrderOneIdx d 1 // u ∈ ssrLocIdxSet d 1 g}) :
    Matrix.SymmFrobenius {u : OrderOneIdx d N // u ∈ ssrLocIdxSet d N g} :=
  embedSymmFrobenius (ssrLocEmbed i g) Sij

/-- Definitional formula for `cssrLiftDualLoc`. -/
theorem cssrLiftDualLoc_def {d N : ℕ} (g : MvPolynomial (Fin d) ℝ) (i : Fin N)
    (Sij : Matrix.SymmFrobenius {u : OrderOneIdx d 1 // u ∈ ssrLocIdxSet d 1 g}) :
    cssrLiftDualLoc g i Sij = embedSymmFrobenius (ssrLocEmbed i g) Sij := by rfl

/-- Assembled localizing dual slack `S_j = ∑ i, \bar{S}_{i, j}` on `ssrLocIdxSet d N g`. -/
noncomputable def cssrAssembleDualLoc {d N : ℕ} (g : MvPolynomial (Fin d) ℝ)
    (S_loc : Fin N → Matrix.SymmFrobenius {u : OrderOneIdx d 1 // u ∈ ssrLocIdxSet d 1 g}) :
    Matrix.SymmFrobenius {u : OrderOneIdx d N // u ∈ ssrLocIdxSet d N g} :=
  ∑ i : Fin N, cssrLiftDualLoc g i (S_loc i)

/-- Definitional sum formula for `cssrAssembleDualLoc`. -/
theorem cssrAssembleDualLoc_def {d N : ℕ} (g : MvPolynomial (Fin d) ℝ)
    (S_loc : Fin N → Matrix.SymmFrobenius {u : OrderOneIdx d 1 // u ∈ ssrLocIdxSet d 1 g}) :
    cssrAssembleDualLoc g S_loc = ∑ i : Fin N, cssrLiftDualLoc g i (S_loc i) := by rfl

private lemma posSemidef_sum_symmFrobenius {ι n : Type*} (s : Finset ι)
    (F : ι → Matrix.SymmFrobenius n) (hF : ∀ i ∈ s, (F i).toMatrix.PosSemidef) :
    (∑ i ∈ s, F i).toMatrix.PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-! ### Correlative-Sparse Multi-Block SDP (`CSSR`) and Relaxation Bounds -/

namespace PolyTLSProblem

/-- Single-measurement `PolyTLSProblem d 1 lh lg` subproblem at measurement `i : Fin N` in the
correlative sparsity decomposition. -/
noncomputable def cssrSubproblem {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) (i : Fin N) :
    PolyTLSProblem d 1 lh lg where
  resSq _ := T.resSq i
  beta _ := T.beta i
  reg := MvPolynomial.C (1 / (N : ℝ)) * T.reg
  eqConstraint := T.eqConstraint
  ineqConstraint := T.ineqConstraint

/-- Definitional equality for `PolyTLSProblem.cssrSubproblem`. -/
theorem cssrSubproblem_def {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) (i : Fin N) :
    T.cssrSubproblem i =
      { resSq := fun _ ↦ T.resSq i
        beta := fun _ ↦ T.beta i
        reg := MvPolynomial.C (1 / (N : ℝ)) * T.reg
        eqConstraint := T.eqConstraint
        ineqConstraint := T.ineqConstraint } := by rfl

/-- Inequality constraints of `T.cssrSubproblem i` agree with those of `T`. -/
@[simp] theorem cssrSubproblem_ineqConstraint {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (i : Fin N) : (T.cssrSubproblem i).ineqConstraint = T.ineqConstraint := by
  rw [cssrSubproblem_def]

/-- Binary objective of `T.cssrSubproblem i` equals `T.cssrTermObj i x (θ₁ 0)`. -/
theorem binaryObjective_cssrSubproblem {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (i : Fin N) (x : Fin d → ℝ) (θ₁ : Fin 1 → ℝ) :
    (T.cssrSubproblem i).binaryObjective x θ₁ = T.cssrTermObj i x (θ₁ 0) := by
  simp [cssrSubproblem_def, binaryObjective_apply, cssrTermObj_apply]

/-- `T.IsQuadraticConstrained` implies `(T.cssrSubproblem i).IsQuadraticConstrained`. -/
theorem isQuadraticConstrained_cssrSubproblem {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    (hQ : T.IsQuadraticConstrained) (i : Fin N) :
    (T.cssrSubproblem i).IsQuadraticConstrained := by
  obtain ⟨hres, hreg, heq, hineq⟩ := T.isQuadraticConstrained_iff.mp hQ
  refine (T.cssrSubproblem i).isQuadraticConstrained_iff.mpr
    ⟨fun _ ↦ hres i, ?_, heq, hineq⟩
  rw [cssrSubproblem_def, MvPolynomial.C_mul']
  exact (MvPolynomial.totalDegree_smul_le _ _).trans hreg

/-- Every `(x, θ) ∈ T.binaryFeasibleSet` induces `(x, fun _ ↦ θ i) ∈
(T.cssrSubproblem i).binaryFeasibleSet`. -/
theorem mem_binaryFeasibleSet_cssrSubproblem {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    {x : Fin d → ℝ} {θ : Fin N → ℝ} (hfeas : (x, θ) ∈ T.binaryFeasibleSet) (i : Fin N) :
    (x, fun _ : Fin 1 ↦ θ i) ∈ (T.cssrSubproblem i).binaryFeasibleSet := by
  obtain ⟨hx, hθ⟩ := T.mem_binaryFeasibleSet_iff.mp hfeas
  have hxdom : x ∈ (T.cssrSubproblem i).domain := by
    rw [mem_domain_iff] at hx ⊢
    simpa [cssrSubproblem_def] using hx
  exact (T.cssrSubproblem i).mem_binaryFeasibleSet_iff.mpr ⟨hxdom, fun _ ↦ hθ i⟩

/-- Per-block matrix index type of `T.cssrSDP` over `Fin N × Option (Fin lg)`. -/
noncomputable abbrev CssrBlockIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    Fin N × Option (Fin lg) → Type :=
  fun p ↦ (T.cssrSubproblem p.1).SsrBlockIdx p.2

noncomputable instance instFintypeCssrBlockIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    ∀ p : Fin N × Option (Fin lg), Fintype (T.CssrBlockIdx p) :=
  fun p ↦ instFintypeSsrBlockIdx (T.cssrSubproblem p.1) p.2

noncomputable instance instDecidableEqCssrBlockIdx {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) :
    ∀ p : Fin N × Option (Fin lg), DecidableEq (T.CssrBlockIdx p) :=
  fun p ↦ instDecidableEqSsrBlockIdx (T.cssrSubproblem p.1) p.2

private def cssrBlockCast {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) {i₁ i₂ : Fin N}
    (h : i₁ = i₂) (b : Option (Fin lg)) :
    Matrix.SymmFrobenius ((T.cssrSubproblem i₂).SsrBlockIdx b) →
      Matrix.SymmFrobenius ((T.cssrSubproblem i₁).SsrBlockIdx b) :=
  fun M ↦ h ▸ M

private noncomputable def cssrEmbedSlice {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (i : Fin N) (A : PiLp 2 fun b : Option (Fin lg) ↦
      Matrix.SymmFrobenius ((T.cssrSubproblem i).SsrBlockIdx b)) :
    PiLp 2 fun p : Fin N × Option (Fin lg) ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p) :=
  WithLp.toLp 2 fun p ↦ if h : p.1 = i then cssrBlockCast T h p.2 (A.ofLp p.2) else 0

private lemma inner_cssrEmbedSlice {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) (i : Fin N)
    (A : PiLp 2 fun b : Option (Fin lg) ↦
      Matrix.SymmFrobenius ((T.cssrSubproblem i).SsrBlockIdx b))
    (X : PiLp 2 fun p : Fin N × Option (Fin lg) ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p)) :
    inner ℝ (cssrEmbedSlice T i A) X =
      inner ℝ A (WithLp.toLp 2 fun b ↦ X.ofLp (i, b)) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [cssrEmbedSlice, cssrBlockCast]
  · intro i' _ hi'; exact Finset.sum_eq_zero fun b _ ↦ by simp [cssrEmbedSlice, hi']
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private noncomputable def cssrSingle {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (p₀ : Fin N × Option (Fin lg)) (A : Matrix.SymmFrobenius (T.CssrBlockIdx p₀)) :
    PiLp 2 fun p ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p) :=
  WithLp.toLp 2 (Pi.single p₀ A)

private lemma inner_cssrSingle {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (p₀ : Fin N × Option (Fin lg)) (A : Matrix.SymmFrobenius (T.CssrBlockIdx p₀))
    (X : PiLp 2 fun p ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p)) :
    inner ℝ (cssrSingle T p₀ A) X = inner ℝ A (X.ofLp p₀) := by
  dsimp [cssrSingle]; rw [PiLp.inner_apply, Finset.sum_eq_single p₀]
  · simp
  · intro p _ hp; simp [Pi.single_eq_of_ne hp]
  · exact fun h ↦ absurd (Finset.mem_univ p₀) h

private noncomputable def cssrSymmEntry {n : Type*} [DecidableEq n] (a b : n) :
    Matrix.SymmFrobenius n :=
  if a = b then Matrix.SymmFrobenius.symmSingle a a
  else (2 : ℝ)⁻¹ • Matrix.SymmFrobenius.symmSingle a b

private lemma inner_cssrSymmEntry_left {n : Type*} [Fintype n] [DecidableEq n] (a b : n)
    (X : Matrix.SymmFrobenius n) : inner ℝ (cssrSymmEntry a b) X = X.toMatrix a b := by
  dsimp [cssrSymmEntry]; split_ifs with h
  · subst h; exact Matrix.SymmFrobenius.inner_symmSingle_self_left a X
  · rw [real_inner_smul_left, Matrix.SymmFrobenius.inner_symmSingle_left_of_ne h X]; ring

private def CssrRawConstraintIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) : Type :=
  ((i : Fin N) × Fin (T.cssrSubproblem i).ssrConstraintCount) ⊕
    ({i : Fin N // 0 < i.1} × Option (Fin d) × Option (Fin d))

private noncomputable instance instFintypeCssrRawConstraintIdx {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) : Fintype (CssrRawConstraintIdx T) := by
  dsimp [CssrRawConstraintIdx]; exact instFintypeSum _ _

/-- Total scalar linear equality constraint count of `T.cssrSDP`. -/
noncomputable def cssrConstraintCount {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) : ℕ :=
  Fintype.card (CssrRawConstraintIdx T)

private noncomputable def cssrRawConstraint {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    CssrRawConstraintIdx T → PiLp 2 fun p ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p)
  | Sum.inl ⟨i, idx⟩ => cssrEmbedSlice T i ((T.cssrSubproblem i).ssrSDP.constraint idx)
  | Sum.inr ⟨i, u, w⟩ =>
      let i₀ : Fin N := ⟨0, Nat.lt_trans i.2 i.1.isLt⟩
      cssrSingle T (i.1, none) (cssrSymmEntry (u, none) (w, none)) -
        cssrSingle T (i₀, none) (cssrSymmEntry (u, none) (w, none))

private noncomputable def cssrRawRhs {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    CssrRawConstraintIdx T → ℝ
  | Sum.inl ⟨i, idx⟩ => (T.cssrSubproblem i).ssrSDP.rhs.ofLp idx
  | Sum.inr _ => 0

private noncomputable def cssrConstraintEquiv {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    CssrRawConstraintIdx T ≃ Fin T.cssrConstraintCount :=
  Fintype.equivFin (CssrRawConstraintIdx T)

/-- Multi-block correlative-sparse semidefinite relaxation `(CSSR)` coupling the `N`
per-measurement subproblems `T.cssrSubproblem i` via overlapping `[1 ; x][1 ; x]ᵀ` blocks. -/
noncomputable def cssrSDP {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) :
    MultiBlockSDP (Fin N × Option (Fin lg)) T.CssrBlockIdx T.cssrConstraintCount where
  cost := WithLp.toLp 2 fun p ↦ (T.cssrSubproblem p.1).ssrSDP.cost.ofLp p.2
  constraint idx := cssrRawConstraint T ((cssrConstraintEquiv T).symm idx)
  rhs := WithLp.toLp 2 fun idx ↦ cssrRawRhs T ((cssrConstraintEquiv T).symm idx)

private lemma cssrSDP_cost {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (p : Fin N × Option (Fin lg)) :
    T.cssrSDP.cost.ofLp p = (T.cssrSubproblem p.1).ssrSDP.cost.ofLp p.2 := rfl

private lemma cssrSDP_constraint {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (idx : Fin T.cssrConstraintCount) :
    T.cssrSDP.constraint idx = cssrRawConstraint T ((cssrConstraintEquiv T).symm idx) := rfl

private lemma cssrSDP_rhs_ofLp {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (idx : Fin T.cssrConstraintCount) :
    T.cssrSDP.rhs.ofLp idx = cssrRawRhs T ((cssrConstraintEquiv T).symm idx) := rfl

/-- Primal objective of `T.cssrSDP` decomposes as `∑ i, ⟨C_i, X_{v_i}⟩`. -/
theorem cssrSDP_primalObj_apply {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (X : PiLp 2 fun p ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p)) :
    T.cssrSDP.primalObj X =
      ∑ i : Fin N,
        inner ℝ (sparsePolyMatrix d 1 (T.cssrSubproblem i).toSemialgebraicPOP.obj)
          (X.ofLp (i, none)) := by
  rw [MultiBlockSDP.primalObj_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (∑ b : Option (Fin lg),
      inner ℝ (T.cssrSDP.cost.ofLp (i, b)) (X.ofLp (i, b))) =
      (T.cssrSubproblem i).ssrSDP.primalObj (WithLp.toLp 2 fun b ↦ X.ofLp (i, b)) := by
    rw [MultiBlockSDP.primalObj_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [cssrSDP_cost]
  rw [hi, ssrSDP_primalObj_apply]

/-- Membership in `T.cssrSDP.spectrahedron` holds iff every measurement slice belongs to
`(T.cssrSubproblem i).ssrSDP.spectrahedron` and all `[1 ; x][1 ; x]ᵀ` top-left blocks agree. -/
theorem mem_spectrahedron_cssrSDP_iff {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    {X : PiLp 2 fun p ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p)} :
    X ∈ T.cssrSDP.spectrahedron ↔
      (∀ i : Fin N,
        (WithLp.toLp 2 fun b ↦ X.ofLp (i, b)) ∈ (T.cssrSubproblem i).ssrSDP.spectrahedron) ∧
        ∀ (i₁ i₂ : Fin N) (u w : Option (Fin d)),
          (X.ofLp (i₁, none)).toMatrix (u, none) (w, none) =
            (X.ofLp (i₂, none)).toMatrix (u, none) (w, none) := by
  rw [MultiBlockSDP.mem_spectrahedron_iff, ProperCone.mem_multiBlockPsdCone_iff]
  have hmap : T.cssrSDP.primalMap X = T.cssrSDP.rhs ↔
      ∀ r : CssrRawConstraintIdx T, inner ℝ (cssrRawConstraint T r) X = cssrRawRhs T r :=
    ⟨fun h r ↦ by
      have hi := congrFun (congrArg WithLp.ofLp h) (cssrConstraintEquiv T r)
      rwa [MultiBlockSDP.ofLp_primalMap_apply, cssrSDP_constraint, cssrSDP_rhs_ofLp,
        Equiv.symm_apply_apply] at hi,
      fun h ↦ PiLp.ext fun idx ↦ by
        rw [MultiBlockSDP.ofLp_primalMap_apply, cssrSDP_constraint, cssrSDP_rhs_ofLp]
        exact h ((cssrConstraintEquiv T).symm idx)⟩
  rw [hmap]
  refine ⟨fun ⟨hpsd, hr⟩ ↦ ⟨fun i ↦ ?_, fun i₁ i₂ u w ↦ ?_⟩,
    fun ⟨hslice, hovlp⟩ ↦ ⟨fun p ↦ ?_, fun r ↦ ?_⟩⟩
  · rw [MultiBlockSDP.mem_spectrahedron_iff, ProperCone.mem_multiBlockPsdCone_iff]
    refine ⟨fun b ↦ hpsd (i, b), PiLp.ext fun idx ↦ ?_⟩
    have h1 := hr (Sum.inl ⟨i, idx⟩)
    rwa [cssrRawConstraint, cssrRawRhs, inner_cssrEmbedSlice,
      ← MultiBlockSDP.ofLp_primalMap_apply] at h1
  · let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt i₁.isLt⟩
    have hzero : ∀ k : Fin N,
        (X.ofLp (k, none)).toMatrix (u, none) (w, none) =
          (X.ofLp (i₀, none)).toMatrix (u, none) (w, none) := fun k ↦ by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hkeq : k = i₀ := Fin.ext hk0
        rw [hkeq]
      · have h2 := hr (Sum.inr ⟨⟨k, hkpos⟩, u, w⟩)
        rw [cssrRawConstraint, cssrRawRhs, inner_sub_left, inner_cssrSingle, inner_cssrSingle,
          inner_cssrSymmEntry_left, inner_cssrSymmEntry_left, sub_eq_zero] at h2
        exact h2
    exact (hzero i₁).trans (hzero i₂).symm
  · exact (ProperCone.mem_multiBlockPsdCone_iff.mp
      (MultiBlockSDP.mem_spectrahedron_iff.mp (hslice p.1)).1) p.2
  · rcases r with ⟨i, idx⟩ | ⟨i, u, w⟩
    · rw [cssrRawConstraint, cssrRawRhs, inner_cssrEmbedSlice,
        ← MultiBlockSDP.ofLp_primalMap_apply,
        (MultiBlockSDP.mem_spectrahedron_iff.mp (hslice i)).2]
    · rw [cssrRawConstraint, cssrRawRhs, inner_sub_left, inner_cssrSingle, inner_cssrSingle,
        inner_cssrSymmEntry_left, inner_cssrSymmEntry_left, sub_eq_zero]
      exact hovlp i.1 ⟨0, Nat.lt_trans i.2 i.1.isLt⟩ u w

/-- Primal correlative rank-one lifting of `(x, θ)` into the `T.cssrSDP` block space. -/
noncomputable def cssrLift {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    PiLp 2 fun p ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p) :=
  WithLp.toLp 2 fun p ↦ ((T.cssrSubproblem p.1).ssrLift x (fun _ : Fin 1 ↦ θ p.1)).ofLp p.2

/-- Under `T.IsQuadraticConstrained`, every `(x, θ) ∈ T.binaryFeasibleSet` lifts into
`T.cssrSDP.spectrahedron`. -/
theorem cssrLift_mem_spectrahedron {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    (hQ : T.IsQuadraticConstrained) {x : Fin d → ℝ} {θ : Fin N → ℝ}
    (hfeas : (x, θ) ∈ T.binaryFeasibleSet) : T.cssrLift x θ ∈ T.cssrSDP.spectrahedron := by
  rw [mem_spectrahedron_cssrSDP_iff]
  refine ⟨fun i ↦ ?_, fun i₁ i₂ u w ↦ ?_⟩
  · have hslice : (WithLp.toLp 2 fun b ↦ (T.cssrLift x θ).ofLp (i, b)) =
        (T.cssrSubproblem i).ssrLift x (fun _ : Fin 1 ↦ θ i) :=
      PiLp.ext fun _ ↦ rfl
    rw [hslice]
    exact (T.cssrSubproblem i).ssrLift_mem_spectrahedron
      (T.isQuadraticConstrained_cssrSubproblem hQ i)
      (T.mem_binaryFeasibleSet_cssrSubproblem hfeas i)
  · have hsub (k : Fin N) :
        ((T.cssrLift x θ).ofLp (k, none)).toMatrix (u, none) (w, none) =
          sparseBasisVec x (fun _ : Fin 1 ↦ θ k) (u, none) *
            sparseBasisVec x (fun _ : Fin 1 ↦ θ k) (w, none) := by
      change (((T.cssrSubproblem k).ssrLift x (fun _ : Fin 1 ↦ θ k)).ofLp none).toMatrix
        (u, none) (w, none) = _
      rw [ofLp_ssrLift_none, toMatrix_sparseMomentSymm, sparseMomentMatrix_apply]
    rw [hsub i₁, hsub i₂]
    rcases u with _ | a <;> rcases w with _ | b <;> simp

/-- Under `0 < N` and `T.IsQuadraticConstrained`, `T.cssrSDP.primalObj (T.cssrLift x θ)` equals
`T.binaryObjective x θ`. -/
theorem primalObj_cssrLift {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg} (hN : 0 < N)
    (hQ : T.IsQuadraticConstrained) (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    T.cssrSDP.primalObj (T.cssrLift x θ) = T.binaryObjective x θ := by
  rw [cssrSDP_primalObj_apply, ← T.sum_cssrTermObj_eq_binaryObjective hN x θ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (T.cssrSubproblem i).primalObj_ssrLift (T.isQuadraticConstrained_cssrSubproblem hQ i)
    x (fun _ : Fin 1 ↦ θ i)
  rw [ssrSDP_primalObj_apply, binaryObjective_cssrSubproblem] at hi
  exact hi

/-- **(CSSR) Lower Bound**: for `0 < N` and `T.IsQuadraticConstrained`, `T.cssrSDP.primalOptVal`
lower-bounds `T.toSemialgebraicPOP.popInf`. -/
theorem cssrSDP_primalOptVal_le_optVal {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hN : 0 < N) (hQ : T.IsQuadraticConstrained) :
    T.cssrSDP.primalOptVal ≤ T.toSemialgebraicPOP.popInf := by
  rw [T.popInf_toSemialgebraicPOP_eq.1]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun ⟨x, θ⟩ hp ↦ ?_
  rw [← T.primalObj_cssrLift hN hQ x θ]
  exact MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron (T.cssrLift_mem_spectrahedron hQ hp)

private lemma sparseBasisMonomial_sparseOneEmbed {d N : ℕ} (i : Fin N)
    (u : SparseBasisIdx d 1) :
    sparseBasisMonomial (sparseOneEmbed i u) =
      Finsupp.mapDomain (Sum.map id fun _ ↦ i) (sparseBasisMonomial u) := by
  rcases u with ⟨_ | a, _ | k⟩
  · simp [Finsupp.mapDomain_zero]
  · simp [Finsupp.mapDomain_single]
  · simp [Finsupp.mapDomain_single]
  · simp only [sparseOneEmbed_some, sparseBasisMonomial_some_some, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, Sum.map_inl, id_eq, Sum.map_inr]

private lemma orderOneMonomial_orderOneEmbed {d N : ℕ} (i : Fin N) (u : OrderOneIdx d 1) :
    orderOneMonomial (orderOneEmbed i u) =
      Finsupp.mapDomain (Sum.map id fun _ ↦ i) (orderOneMonomial u) := by
  rcases u with _ | (a | k) <;> simp [Finsupp.mapDomain_zero, Finsupp.mapDomain_single]

private lemma submatrix_sparseMoment_inner_eq {d N : ℕ}
    {Xv : Matrix.SymmFrobenius (SparseBasisIdx d N)}
    (hcons : IsSparseMomentConsistent Xv.toMatrix) (i : Fin N)
    (q : MvPolynomial (Fin d ⊕ Fin 1) ℝ) (hq : q.support ⊆ sparseMomentMonomials d 1) :
    inner ℝ (sparsePolyMatrix d 1 q)
        (Matrix.SymmFrobenius.ofIsSymm
          (Xv.toMatrix.submatrix (sparseOneEmbed i) (sparseOneEmbed i))
          (Xv.isSymm_toMatrix.submatrix _)) =
      inner ℝ (sparsePolyMatrix d N (MvPolynomial.rename (Sum.map id fun _ ↦ i) q)) Xv := by
  have hinj : Function.Injective (Sum.map (id : Fin d → Fin d) fun _ : Fin 1 ↦ i) :=
    Sum.map_injective.mpr ⟨Function.injective_id, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hmap_mem : ∀ α ∈ sparseMomentMonomials d 1,
      Finsupp.mapDomain (Sum.map id fun _ ↦ i) α ∈ sparseMomentMonomials d N := by
    intro α hα
    rw [sparseMomentMonomials_def, Finset.mem_image] at hα
    obtain ⟨⟨u, w⟩, _, hαeq⟩ := hα
    rw [← hαeq, Finsupp.mapDomain_add, ← sparseBasisMonomial_sparseOneEmbed i u,
      ← sparseBasisMonomial_sparseOneEmbed i w, sparseMomentMonomials_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (sparseOneEmbed i u, sparseOneEmbed i w))
  rw [inner_sparsePolyMatrix_apply, inner_sparsePolyMatrix_apply]
  have hL : ∀ α : sparseMomentMonomials d 1,
      (Matrix.SymmFrobenius.ofIsSymm
        (Xv.toMatrix.submatrix (sparseOneEmbed i) (sparseOneEmbed i))
        (Xv.isSymm_toMatrix.submatrix _)).toMatrix
        (sparseMonomialRep α).1 (sparseMonomialRep α).2 =
      Xv.toMatrix (sparseOneEmbed i (sparseMonomialRep α).1)
        (sparseOneEmbed i (sparseMonomialRep α).2) := fun α ↦ by
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]; rfl
  simp_rw [hL]
  let φ : sparseMomentMonomials d 1 ↪ sparseMomentMonomials d N :=
    ⟨fun α ↦ ⟨Finsupp.mapDomain (Sum.map id fun _ ↦ i) α.1, hmap_mem α.1 α.2⟩,
      fun α₁ α₂ h ↦ Subtype.ext (Finsupp.mapDomain_injective hinj (congrArg Subtype.val h))⟩
  have hterm : ∀ α : sparseMomentMonomials d 1,
      q.coeff α.1 * Xv.toMatrix (sparseOneEmbed i (sparseMonomialRep α).1)
        (sparseOneEmbed i (sparseMonomialRep α).2) =
      (MvPolynomial.rename (Sum.map id fun _ ↦ i) q).coeff (φ α).1 *
        Xv.toMatrix (sparseMonomialRep (φ α)).1 (sparseMonomialRep (φ α)).2 := fun α ↦ by
    change q.coeff α.1 * _ =
      (MvPolynomial.rename (Sum.map id fun _ ↦ i) q).coeff
        (Finsupp.mapDomain (Sum.map id fun _ ↦ i) α.1) * _
    rw [MvPolynomial.coeff_rename_mapDomain _ hinj]
    congr 1
    apply (isSparseMomentConsistent_iff.mp hcons).2
    rw [sparseBasisMonomial_sparseMonomialRep (φ α), sparseBasisMonomial_sparseOneEmbed,
      sparseBasisMonomial_sparseOneEmbed, ← Finsupp.mapDomain_add,
      sparseBasisMonomial_sparseMonomialRep α]
    rfl
  simp_rw [hterm]
  rw [← Finset.sum_map (Finset.univ : Finset (sparseMomentMonomials d 1)) φ
    (fun β ↦ (MvPolynomial.rename (Sum.map id fun _ ↦ i) q).coeff β.1 *
      Xv.toMatrix (sparseMonomialRep β).1 (sparseMonomialRep β).2)]
  refine Finset.sum_subset (Finset.subset_univ _) fun β _ hβ ↦ ?_
  have hnot : β.1 ∉ (MvPolynomial.rename (Sum.map id fun _ ↦ i) q).support := by
    intro hm
    rw [MvPolynomial.support_rename_of_injective hinj, Finset.mem_image] at hm
    obtain ⟨α, hα, hαeq⟩ := hm
    exact hβ (Finset.mem_map.mpr ⟨⟨α, hq hα⟩, Finset.mem_univ _, Subtype.ext hαeq⟩)
  rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

private lemma cssrSubproblem_eqCon_eq_rename {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (i : Fin N) (k : Fin lh ⊕ Fin 1) :
    MvPolynomial.rename (Sum.map id fun _ ↦ i)
        ((T.cssrSubproblem i).toSemialgebraicPOP.eqCon k) =
      T.toSemialgebraicPOP.eqCon (Sum.map id (fun _ ↦ i) k) := by
  rcases k with k | k
  · simp only [toSemialgebraicPOP_eqCon_inl, cssrSubproblem_def, Sum.map_inl, id_eq,
      MvPolynomial.rename_rename]
    congr 1
  · simp only [toSemialgebraicPOP_eqCon_inr, Sum.map_inr, map_sub, map_pow, map_one,
      MvPolynomial.rename_X]

/-- **(CSSR vs SSR) Relaxation Hierarchy**: for `0 < N` and `T.IsQuadraticConstrained`,
`T.cssrSDP.primalOptVal ≤ T.ssrSDP.primalOptVal`. -/
theorem cssrSDP_primalOptVal_le_ssrSDP_primalOptVal {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (hN : 0 < N) (hQ : T.IsQuadraticConstrained) :
    T.cssrSDP.primalOptVal ≤ T.ssrSDP.primalOptVal := by
  have hQ' := T.isQuadraticConstrained_iff.mp hQ
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [MultiBlockSDP.primalOptVal_def (P := T.ssrSDP), ProperCone.primalOptVal_def]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun X hX ↦ ?_
  have hX' : X ∈ T.ssrSDP.spectrahedron := by rwa [MultiBlockSDP.spectrahedron_def]
  rw [mem_spectrahedron_ssrSDP_iff] at hX'
  obtain ⟨hpsd, hcons_mem, heq, hloc⟩ := hX'
  obtain ⟨h00, hcons⟩ := isSparseMomentConsistent_iff.mp hcons_mem
  let Xv : Matrix.SymmFrobenius (SparseBasisIdx d N) := X.ofLp none
  have hinj (i : Fin N) : Function.Injective (Sum.map (id : Fin d → Fin d) fun _ : Fin 1 ↦ i) :=
    Sum.map_injective.mpr ⟨Function.injective_id, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let Y : PiLp 2 fun p : Fin N × Option (Fin lg) ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p) :=
    WithLp.toLp 2 fun
      | (i, none) => Matrix.SymmFrobenius.ofIsSymm
          (Xv.toMatrix.submatrix (sparseOneEmbed i) (sparseOneEmbed i))
          (Xv.isSymm_toMatrix.submatrix _)
      | (i, some j) => Matrix.SymmFrobenius.ofIsSymm
          ((X.ofLp (some j)).toMatrix.submatrix (ssrLocEmbed i (T.ineqConstraint j))
            (ssrLocEmbed i (T.ineqConstraint j)))
          ((X.ofLp (some j)).isSymm_toMatrix.submatrix _)
  have hY_mem : Y ∈ T.cssrSDP.spectrahedron := by
    rw [mem_spectrahedron_cssrSDP_iff]
    refine ⟨fun i ↦ ?_, fun i₁ i₂ u w ↦ ?_⟩
    · rw [mem_spectrahedron_ssrSDP_iff]
      refine ⟨?_, isSparseMomentConsistent_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · rintro (_ | j)
        · exact (hpsd none).submatrix _
        · exact (hpsd (some j)).submatrix _
      · exact h00
      · intro u₁ w₁ u₂ w₂ hsum
        apply hcons
        rw [sparseBasisMonomial_sparseOneEmbed i u₁, sparseBasisMonomial_sparseOneEmbed i w₁,
          sparseBasisMonomial_sparseOneEmbed i u₂, sparseBasisMonomial_sparseOneEmbed i w₂,
          ← Finsupp.mapDomain_add, ← Finsupp.mapDomain_add, hsum]
      · intro k α
        have hα := (mem_ssrEqMultipliers_iff.mp α.2).2
        rw [show (WithLp.toLp 2 fun b ↦ Y.ofLp (i, b)).ofLp none = Y.ofLp (i, none) by rfl]
        rw [submatrix_sparseMoment_inner_eq hcons_mem i _ hα, map_mul,
          cssrSubproblem_eqCon_eq_rename, MvPolynomial.rename_monomial]
        have hk_mem : Finsupp.mapDomain (Sum.map id fun _ ↦ i) α.1 ∈
            ssrEqMultipliers d N
              (T.toSemialgebraicPOP.eqCon (Sum.map id (fun _ ↦ i) k)) := by
          rw [mem_ssrEqMultipliers_iff]
          have hsub_α : Finsupp.mapDomain (Sum.map id fun _ ↦ i) α.1 ∈
              sparseMomentMonomials d N := by
            have hαm := (mem_ssrEqMultipliers_iff.mp α.2).1
            rw [sparseMomentMonomials_def, Finset.mem_image] at hαm
            obtain ⟨⟨u, w⟩, _, huw⟩ := hαm
            rw [← huw, Finsupp.mapDomain_add, ← sparseBasisMonomial_sparseOneEmbed i u,
              ← sparseBasisMonomial_sparseOneEmbed i w, sparseMomentMonomials_def]
            exact Finset.mem_image.mpr
              ⟨(sparseOneEmbed i u, sparseOneEmbed i w), Finset.mem_univ _, rfl⟩
          refine ⟨hsub_α, fun β hβ ↦ ?_⟩
          rw [← cssrSubproblem_eqCon_eq_rename T i k, ← MvPolynomial.rename_monomial,
            ← map_mul, MvPolynomial.support_rename_of_injective (hinj i), Finset.mem_image] at hβ
          obtain ⟨γ, hγ, rfl⟩ := hβ
          have hγm := hα hγ
          rw [sparseMomentMonomials_def, Finset.mem_image] at hγm
          obtain ⟨⟨u, w⟩, _, huw⟩ := hγm
          rw [← huw, Finsupp.mapDomain_add, ← sparseBasisMonomial_sparseOneEmbed i u,
            ← sparseBasisMonomial_sparseOneEmbed i w, sparseMomentMonomials_def]
          exact Finset.mem_image.mpr
            ⟨(sparseOneEmbed i u, sparseOneEmbed i w), Finset.mem_univ _, rfl⟩
        exact heq (Sum.map id (fun _ ↦ i) k) ⟨_, hk_mem⟩
      · intro j a b
        have hvalid := (isValidSsrLocSet_iff.mp
          (ssrLocIdxSet_argmax (N := 1) (hQ'.2.2.2 j)).1) a.1
          (by simpa [cssrSubproblem_ineqConstraint] using a.2) b.1
          (by simpa [cssrSubproblem_ineqConstraint] using b.2)
        let a' : {u : OrderOneIdx d 1 // u ∈ ssrLocIdxSet d 1 (T.ineqConstraint j)} :=
          ⟨a.1, by simpa [cssrSubproblem_ineqConstraint] using a.2⟩
        let b' : {u : OrderOneIdx d 1 // u ∈ ssrLocIdxSet d 1 (T.ineqConstraint j)} :=
          ⟨b.1, by simpa [cssrSubproblem_ineqConstraint] using b.2⟩
        have hloc_ab := hloc j (ssrLocEmbed i (T.ineqConstraint j) a')
          (ssrLocEmbed i (T.ineqConstraint j) b')
        change (X.ofLp (some j)).toMatrix (ssrLocEmbed i (T.ineqConstraint j) a')
          (ssrLocEmbed i (T.ineqConstraint j) b') = _
        rw [hloc_ab]
        symm
        rw [show (WithLp.toLp 2 fun b ↦ Y.ofLp (i, b)).ofLp none = Y.ofLp (i, none) by rfl]
        simp only [cssrSubproblem_ineqConstraint]
        rw [submatrix_sparseMoment_inner_eq hcons_mem i _ hvalid, map_mul,
          MvPolynomial.rename_rename, MvPolynomial.rename_monomial, Finsupp.mapDomain_add,
          ← orderOneMonomial_orderOneEmbed i a.1, ← orderOneMonomial_orderOneEmbed i b.1]
        have hcomp : ((Sum.map (id : Fin d → Fin d) fun _ : Fin 1 ↦ i) ∘ Sum.inl) = Sum.inl := by
          ext _; rfl
        rw [hcomp]; rfl
    · simp [Y, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  have hobj_eq : T.cssrSDP.primalObj Y = T.ssrSDP.primalObj X := by
    rw [cssrSDP_primalObj_apply, ssrSDP_primalObj_apply]
    have hterm : ∀ i : Fin N,
        inner ℝ (sparsePolyMatrix d 1 (T.cssrSubproblem i).toSemialgebraicPOP.obj)
          (Y.ofLp (i, none)) =
        inner ℝ (sparsePolyMatrix d N
          (MvPolynomial.rename (Sum.map id fun _ ↦ i)
            (T.cssrSubproblem i).toSemialgebraicPOP.obj)) Xv := fun i ↦
      submatrix_sparseMoment_inner_eq hcons_mem i _
        ((T.cssrSubproblem i).support_obj_subset_sparseMomentMonomials
          (T.isQuadraticConstrained_cssrSubproblem hQ i))
    simp_rw [hterm]
    have hpoly : (∑ i : Fin N,
        MvPolynomial.rename (Sum.map id fun _ ↦ i)
          (T.cssrSubproblem i).toSemialgebraicPOP.obj) = T.toSemialgebraicPOP.obj := by
      rw [toSemialgebraicPOP_def]
      simp only [toSemialgebraicPOP_def, cssrSubproblem_def, map_add, map_sum, map_mul, map_sub,
        map_one, MvPolynomial.rename_C, MvPolynomial.rename_X, MvPolynomial.rename_rename,
        Finset.sum_add_distrib]
      simp_rw [Function.comp_def, Sum.map_inl, id_eq, Sum.map_inr]
      have hcomp_inl : ∀ i : Fin N,
          (Sum.map (id : Fin d → Fin d) (fun _ : Fin 1 ↦ i) ∘ Sum.inl) = Sum.inl :=
        fun _ ↦ by ext _; rfl
      have hcomp_inl' : (fun x : Fin d ↦ (Sum.inl x : Fin d ⊕ Fin N)) = Sum.inl := rfl
      simp_rw [hcomp_inl', Fintype.sum_unique]
      congr 1
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← map_natCast MvPolynomial.C N, ← map_mul, mul_one_div_cancel hN0, map_one, one_mul]
    rw [← hpoly]
    simp_rw [inner_sparsePolyMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.coeff_sum, Finset.sum_mul]
  rw [← MultiBlockSDP.primalObj_apply, ← hobj_eq]
  exact MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron hY_mem

/-- Canonical transport of a localizing dual slack from `T.CssrBlockIdx (i, some j)` to
`ssrLocIdxSet d 1 (T.ineqConstraint j)`. -/
noncomputable def castCssrLocSlack {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg) (i : Fin N)
    (j : Fin lg) (S : Matrix.SymmFrobenius (T.CssrBlockIdx (i, some j))) :
    Matrix.SymmFrobenius {u : OrderOneIdx d 1 // u ∈ ssrLocIdxSet d 1 (T.ineqConstraint j)} :=
  S

private lemma posSemidef_castCssrLocSlack {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (i : Fin N) (j : Fin lg) {S : Matrix.SymmFrobenius (T.CssrBlockIdx (i, some j))}
    (hS : S.toMatrix.PosSemidef) : (T.castCssrLocSlack i j S).toMatrix.PosSemidef :=
  hS

/-- Full dual PSD slack assembly mapping a correlative dual slack tuple `S_c` into the `(SSR)`
dual block space by summing zero-padded per-measurement lifts across `i : Fin N`. -/
noncomputable def cssrAssembleDual {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (S_c : PiLp 2 fun p : Fin N × Option (Fin lg) ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p)) :
    PiLp 2 fun b : Option (Fin lg) ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b) :=
  WithLp.toLp 2 fun
    | none => cssrAssembleDualMoment fun i ↦ S_c.ofLp (i, none)
    | some j =>
        cssrAssembleDualLoc (T.ineqConstraint j) fun i ↦
          T.castCssrLocSlack i j (S_c.ofLp (i, some j))

/-- Moment block `none` of `T.cssrAssembleDual S_c`. -/
@[simp, grind =] theorem ofLp_cssrAssembleDual_none {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (S_c : PiLp 2 fun p : Fin N × Option (Fin lg) ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p)) :
    (T.cssrAssembleDual S_c).ofLp none = cssrAssembleDualMoment fun i ↦ S_c.ofLp (i, none) := by
  rfl

/-- Localizing block `some j` of `T.cssrAssembleDual S_c`. -/
@[simp] theorem ofLp_cssrAssembleDual_some {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (S_c : PiLp 2 fun p : Fin N × Option (Fin lg) ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p))
    (j : Fin lg) :
    (T.cssrAssembleDual S_c).ofLp (some j) =
      cssrAssembleDualLoc (T.ineqConstraint j) fun i ↦
        T.castCssrLocSlack i j (S_c.ofLp (i, some j)) := by rfl

/-- Assembling blockwise PSD correlative dual slacks `S_c` produces a blockwise PSD dual slack in
`ProperCone.multiBlockPsdCone T.SsrBlockIdx`. -/
theorem cssrAssembleDual_mem_cone {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {S_c : PiLp 2 fun p : Fin N × Option (Fin lg) ↦ Matrix.SymmFrobenius (T.CssrBlockIdx p)}
    (hS : S_c ∈ ProperCone.multiBlockPsdCone T.CssrBlockIdx) :
    T.cssrAssembleDual S_c ∈ ProperCone.multiBlockPsdCone T.SsrBlockIdx := by
  rw [ProperCone.mem_multiBlockPsdCone_iff] at hS ⊢
  rintro (_ | j)
  · rw [ofLp_cssrAssembleDual_none, cssrAssembleDualMoment_def]
    exact posSemidef_sum_symmFrobenius Finset.univ _ fun i _ ↦
      posSemidef_toMatrix_embedSymmFrobenius (sparseOneEmbed i) (hS (i, none))
  · rw [ofLp_cssrAssembleDual_some, cssrAssembleDualLoc_def]
    refine posSemidef_sum_symmFrobenius Finset.univ _ fun i _ ↦
      posSemidef_toMatrix_embedSymmFrobenius (ssrLocEmbed i (T.ineqConstraint j)) ?_
    exact T.posSemidef_castCssrLocSlack i j (hS (i, some j))

end PolyTLSProblem

/-! ### Semi-Proximal ADMM (`ADMM+`) for Multi-Block Semidefinite Programming -/

namespace MultiBlockSDP
variable {B : Type*} {Idx : B → Type*} [Fintype B] [∀ b, Fintype (Idx b)] {m : ℕ}

/-- Schur-complement continuous linear operator `𝒜 𝒜* : ℝ^m →L[ℝ] ℝ^m` of `P`. -/
noncomputable def schurMap (P : MultiBlockSDP B Idx m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  P.primalMap.comp P.primalMap.adjoint

/-- Unapplied definitional equality for `MultiBlockSDP.schurMap`. -/
theorem schurMap_def (P : MultiBlockSDP B Idx m) :
    P.schurMap = P.primalMap.comp P.primalMap.adjoint := by rfl

/-- Pointwise evaluation of `MultiBlockSDP.schurMap`. -/
@[simp, grind =] theorem schurMap_apply (P : MultiBlockSDP B Idx m)
    (y : EuclideanSpace ℝ (Fin m)) :
    P.schurMap y = P.primalMap (P.primalMap.adjoint y) := by rfl

/-- Surjectivity of `P.primalMap` implies bijectivity of `P.schurMap`. -/
theorem bijective_schurMap_of_surjective {P : MultiBlockSDP B Idx m}
    (hSurj : Function.Surjective P.primalMap) : Function.Bijective P.schurMap := by
  have hinj : Function.Injective P.schurMap.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    change P.primalMap (P.primalMap.adjoint y) = 0 at hy
    have hadj0 : P.primalMap.adjoint y = 0 := by
      refine inner_self_eq_zero (𝕜 := ℝ).mp ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hy, inner_zero_left]
    refine inner_self_eq_zero (𝕜 := ℝ).mp ?_
    obtain ⟨X, rfl⟩ := hSurj y
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj0, inner_zero_right]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Continuous linear equivalence `ℝ^m ≃L[ℝ] ℝ^m` induced by `P.schurMap` when `P.primalMap` is
surjective. -/
noncomputable def schurEquiv (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) :
    EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (LinearEquiv.ofBijective P.schurMap.toLinearMap
    (P.bijective_schurMap_of_surjective hSurj)).toContinuousLinearEquiv

/-- Forward evaluation of `P.schurEquiv hSurj` agrees with `P.schurMap`. -/
@[simp, grind =] theorem schurEquiv_apply (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (y : EuclideanSpace ℝ (Fin m)) :
    P.schurEquiv hSurj y = P.schurMap y := by rfl

/-- Applying `P.schurMap` to `(P.schurEquiv hSurj).symm z` recovers `z`. -/
theorem schurMap_schurEquiv_symm (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (z : EuclideanSpace ℝ (Fin m)) :
    P.schurMap ((P.schurEquiv hSurj).symm z) = z :=
  (P.schurEquiv hSurj).apply_symm_apply z

/-- Applying `P.primalMap ∘ P.primalMap.adjoint` to `(P.schurEquiv hSurj).symm z` recovers `z`. -/
@[simp] theorem primalMap_adjoint_schurEquiv_symm (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (z : EuclideanSpace ℝ (Fin m)) :
    P.primalMap (P.primalMap.adjoint ((P.schurEquiv hSurj).symm z)) = z :=
  P.schurMap_schurEquiv_symm hSurj z

/-- Applying `(P.schurEquiv hSurj).symm` to `P.schurMap y` recovers `y`. -/
theorem schurEquiv_symm_schurMap (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (y : EuclideanSpace ℝ (Fin m)) :
    (P.schurEquiv hSurj).symm (P.schurMap y) = y :=
  (P.schurEquiv hSurj).symm_apply_apply y

/-- Applying `(P.schurEquiv hSurj).symm` to `P.primalMap (P.primalMap.adjoint y)` recovers `y`. -/
@[simp] theorem schurEquiv_symm_primalMap_adjoint (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (y : EuclideanSpace ℝ (Fin m)) :
    (P.schurEquiv hSurj).symm (P.primalMap (P.primalMap.adjoint y)) = y :=
  P.schurEquiv_symm_schurMap hSurj y

/-- First linear-system solve `\hat{y}^{k+1}` of semi-proximal ADMM (`ADMM+`). -/
noncomputable def admmPlusYHat (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (σ : ℝ)
    (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : EuclideanSpace ℝ (Fin m) :=
  (P.schurEquiv hSurj).symm (σ⁻¹ • P.rhs - P.primalMap (σ⁻¹ • X + S - P.cost))

/-- Definitional formula for `MultiBlockSDP.admmPlusYHat`. -/
theorem admmPlusYHat_def (P : MultiBlockSDP B Idx m) (hSurj : Function.Surjective P.primalMap)
    (σ : ℝ) (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.admmPlusYHat hSurj σ X S =
      (P.schurEquiv hSurj).symm (σ⁻¹ • P.rhs - P.primalMap (σ⁻¹ • X + S - P.cost)) := by rfl

/-- Intermediate dual-augmented matrix `M^{k+1} = X^k + σ (𝒜*(\hat{y}^{k+1}) - C)` of `ADMM+`. -/
noncomputable def admmPlusM (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (σ : ℝ)
    (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b) :=
  X + σ • (P.primalMap.adjoint (P.admmPlusYHat hSurj σ X S) - P.cost)

/-- Definitional formula for `MultiBlockSDP.admmPlusM`. -/
theorem admmPlusM_def (P : MultiBlockSDP B Idx m) (hSurj : Function.Surjective P.primalMap)
    (σ : ℝ) (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.admmPlusM hSurj σ X S =
      X + σ • (P.primalMap.adjoint (P.admmPlusYHat hSurj σ X S) - P.cost) := by rfl

/-- Conic-projection dual slack update `S^{k+1} = σ⁻¹ (Π_𝒦(M^{k+1}) - M^{k+1})` of `ADMM+`. -/
noncomputable def admmPlusSNext (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (σ : ℝ)
    (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b) :=
  σ⁻¹ • ((ProperCone.multiBlockPsdCone Idx).proj (P.admmPlusM hSurj σ X S) -
    P.admmPlusM hSurj σ X S)

/-- Definitional formula for `MultiBlockSDP.admmPlusSNext`. -/
theorem admmPlusSNext_def (P : MultiBlockSDP B Idx m) (hSurj : Function.Surjective P.primalMap)
    (σ : ℝ) (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.admmPlusSNext hSurj σ X S =
      σ⁻¹ • ((ProperCone.multiBlockPsdCone Idx).proj (P.admmPlusM hSurj σ X S) -
        P.admmPlusM hSurj σ X S) := by rfl

/-- Second linear-system solve `y^{k+1}` of `ADMM+`. -/
noncomputable def admmPlusYNext (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (σ : ℝ)
    (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : EuclideanSpace ℝ (Fin m) :=
  (P.schurEquiv hSurj).symm
    (σ⁻¹ • P.rhs - P.primalMap (σ⁻¹ • X + P.admmPlusSNext hSurj σ X S - P.cost))

/-- Definitional formula for `MultiBlockSDP.admmPlusYNext`. -/
theorem admmPlusYNext_def (P : MultiBlockSDP B Idx m) (hSurj : Function.Surjective P.primalMap)
    (σ : ℝ) (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.admmPlusYNext hSurj σ X S =
      (P.schurEquiv hSurj).symm
        (σ⁻¹ • P.rhs - P.primalMap (σ⁻¹ • X + P.admmPlusSNext hSurj σ X S - P.cost)) := by rfl

/-- Primal multiplier update `X^{k+1} = X^k + (γ σ) (S^{k+1} + 𝒜*(y^{k+1}) - C)` of `ADMM+`. -/
noncomputable def admmPlusXNext (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (σ γ : ℝ)
    (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b) :=
  X + (γ * σ) • (P.admmPlusSNext hSurj σ X S +
    P.primalMap.adjoint (P.admmPlusYNext hSurj σ X S) - P.cost)

/-- Definitional formula for `MultiBlockSDP.admmPlusXNext`. -/
theorem admmPlusXNext_def (P : MultiBlockSDP B Idx m) (hSurj : Function.Surjective P.primalMap)
    (σ γ : ℝ) (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.admmPlusXNext hSurj σ γ X S =
      X + (γ * σ) • (P.admmPlusSNext hSurj σ X S +
        P.primalMap.adjoint (P.admmPlusYNext hSurj σ X S) - P.cost) := by rfl

/-- Combined single-iteration operator `(X^k, S^k) ↦ (X^{k+1}, y^{k+1}, S^{k+1})` of `ADMM+`. -/
noncomputable def admmPlusStep (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (σ γ : ℝ)
    (XS : (PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) ×
      (PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b))) :
    (PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) × EuclideanSpace ℝ (Fin m) ×
      (PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :=
  (P.admmPlusXNext hSurj σ γ XS.1 XS.2, P.admmPlusYNext hSurj σ XS.1 XS.2,
    P.admmPlusSNext hSurj σ XS.1 XS.2)

/-- Pointwise evaluation of `MultiBlockSDP.admmPlusStep`. -/
@[simp, grind =] theorem admmPlusStep_apply (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) (σ γ : ℝ)
    (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.admmPlusStep hSurj σ γ (X, S) =
      (P.admmPlusXNext hSurj σ γ X S, P.admmPlusYNext hSurj σ X S,
        P.admmPlusSNext hSurj σ X S) := by rfl

private lemma proj_sub_self_multiBlockPsdCone
    (M : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    (ProperCone.multiBlockPsdCone Idx).proj M - M =
      (ProperCone.multiBlockPsdCone Idx).proj (-M) :=
  sub_eq_of_eq_add (ProperCone.proj_add_proj_neg_of_isSelfDual
    ProperCone.isSelfDual_multiBlockPsdCone M).symm

/-- For `0 < σ`, the updated slack `P.admmPlusSNext hSurj σ X S` always belongs to
`ProperCone.multiBlockPsdCone Idx`. -/
theorem admmPlusSNext_mem_cone (P : MultiBlockSDP B Idx m)
    (hSurj : Function.Surjective P.primalMap) {σ : ℝ} (hσ : 0 < σ)
    (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.admmPlusSNext hSurj σ X S ∈ ProperCone.multiBlockPsdCone Idx := by
  rw [admmPlusSNext_def, proj_sub_self_multiBlockPsdCone,
    ← ProperCone.proj_smul_of_nonneg (inv_nonneg.mpr hσ.le)]
  exact (ProperCone.multiBlockPsdCone Idx).proj_mem _

/-- Every KKT triple `(X, y, S)` of `P` is a stationary point of `P.admmPlusStep` for any `0 < σ`
and `γ : ℝ`. -/
theorem admmPlusStep_of_isKKT {P : MultiBlockSDP B Idx m}
    (hSurj : Function.Surjective P.primalMap) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ)
    {X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y : EuclideanSpace ℝ (Fin m)}
    (hkkt : P.IsKKT X y S) : P.admmPlusStep hSurj σ γ (X, S) = (X, y, S) := by
  rw [isKKT_iff, mem_spectrahedron_iff, isDualPairFeasible_iff] at hkkt
  rcases hkkt with ⟨⟨hX_cone, hX_eq⟩, ⟨hdual, hS_cone⟩, hcompl⟩
  have hS_sub : S - P.cost = -P.primalMap.adjoint y := by
    have h1 : S = P.cost - P.primalMap.adjoint y := eq_sub_of_add_eq' hdual
    rw [h1]; abel
  have hyHat : P.admmPlusYHat hSurj σ X S = y := by
    rw [admmPlusYHat_def, ← hX_eq]
    have harg : σ⁻¹ • P.primalMap X - P.primalMap (σ⁻¹ • X + S - P.cost) = P.schurMap y := by
      have hlin : σ⁻¹ • X + S - P.cost = σ⁻¹ • X - P.primalMap.adjoint y := by
        rw [add_sub_assoc, hS_sub, sub_eq_add_neg]
      rw [hlin, map_sub, map_smul, schurMap_apply]; abel
    rw [harg, schurEquiv_symm_schurMap]
  have hM : P.admmPlusM hSurj σ X S = X - σ • S := by
    rw [admmPlusM_def, hyHat]
    have hadj : P.primalMap.adjoint y - P.cost = -S := by
      have h1 : P.primalMap.adjoint y = P.cost - S := eq_sub_of_add_eq hdual
      rw [h1]; abel
    rw [hadj, smul_neg, sub_eq_add_neg]
  have hprojM : (ProperCone.multiBlockPsdCone Idx).proj (X - σ • S) = X := by
    symm; rw [ProperCone.eq_proj_iff]
    have hdiff : X - σ • S - X = -(σ • S) := by abel
    rw [hdiff]
    refine ⟨hX_cone, ?_, ?_⟩
    · rw [inner_neg_left, real_inner_smul_left, real_inner_comm, hcompl, mul_zero, neg_zero]
    · rw [ProperCone.neg_mem_polar_iff_mem_innerDual, ProperCone.innerDual_multiBlockPsdCone]
      exact (ProperCone.multiBlockPsdCone Idx).smul_mem hS_cone hσ.le
  have hSNext : P.admmPlusSNext hSurj σ X S = S := by
    rw [admmPlusSNext_def, hM, hprojM]
    have hsub : X - (X - σ • S) = σ • S := by abel
    rw [hsub, inv_smul_smul₀ hσ.ne']
  have hyNext : P.admmPlusYNext hSurj σ X S = y := by
    rw [admmPlusYNext_def, hSNext, ← admmPlusYHat_def, hyHat]
  have hXNext : P.admmPlusXNext hSurj σ γ X S = X := by
    rw [admmPlusXNext_def, hSNext, hyNext]
    have hzero : S + P.primalMap.adjoint y - P.cost = 0 := by
      rw [add_comm S, hdual, sub_self]
    rw [hzero, smul_zero, add_zero]
  rw [admmPlusStep_apply, hXNext, hyNext, hSNext]

/-- Fixed-point KKT equivalence for `ADMM+`: for surjective `P.primalMap`, `0 < σ`, and
`γ ∈ Set.Ioo 0 2`, `(X, S)` is a fixed point of `(admmPlusXNext, admmPlusSNext)` if and only if
`(X, P.admmPlusYNext hSurj σ X S, S)` satisfies `P.IsKKT`. -/
theorem admmPlusStep_fixedPoint_iff_isKKT {P : MultiBlockSDP B Idx m}
    (hSurj : Function.Surjective P.primalMap) {σ γ : ℝ} (hσ : 0 < σ) (hγ : γ ∈ Set.Ioo 0 2)
    (X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    (P.admmPlusXNext hSurj σ γ X S = X ∧ P.admmPlusSNext hSurj σ X S = S) ↔
      P.IsKKT X (P.admmPlusYNext hSurj σ X S) S := by
  refine ⟨fun ⟨hX_fix, hS_fix⟩ ↦ ?_, fun hkkt ↦ ?_⟩
  · set y := P.admmPlusYNext hSurj σ X S
    have hy_eq_yHat : y = P.admmPlusYHat hSurj σ X S := by
      dsimp [y]; rw [admmPlusYNext_def, hS_fix, ← admmPlusYHat_def]
    have hdual : P.primalMap.adjoint y + S = P.cost := by
      rw [admmPlusXNext_def, hS_fix] at hX_fix
      have hsmul0 : (γ * σ) • (S + P.primalMap.adjoint y - P.cost) = 0 := by
        simpa [add_eq_left] using hX_fix
      have hsub0 : S + P.primalMap.adjoint y - P.cost = 0 :=
        (smul_eq_zero.mp hsmul0).resolve_left (mul_pos hγ.1 hσ).ne'
      rw [add_comm]; exact sub_eq_zero.mp hsub0
    have hS_cone : S ∈ ProperCone.multiBlockPsdCone Idx :=
      hS_fix ▸ P.admmPlusSNext_mem_cone hSurj hσ X S
    set M := P.admmPlusM hSurj σ X S
    have hM_eq : M = X - σ • S := by
      dsimp [M]; rw [admmPlusM_def, ← hy_eq_yHat]
      have hadj : P.primalMap.adjoint y - P.cost = -S := by
        have h1 : P.primalMap.adjoint y = P.cost - S := eq_sub_of_add_eq hdual
        rw [h1]; abel
      rw [hadj, smul_neg, sub_eq_add_neg]
    have hσS : (ProperCone.multiBlockPsdCone Idx).proj M - M = σ • S := by
      have h1 : σ • P.admmPlusSNext hSurj σ X S = σ • S := congrArg (σ • ·) hS_fix
      rwa [admmPlusSNext_def, smul_inv_smul₀ hσ.ne'] at h1
    have hX_proj : (ProperCone.multiBlockPsdCone Idx).proj M = X := by
      have h1 : (ProperCone.multiBlockPsdCone Idx).proj M = σ • S + M :=
        eq_add_of_sub_eq hσS
      rw [h1, hM_eq]; abel
    have hX_cone : X ∈ ProperCone.multiBlockPsdCone Idx :=
      hX_proj ▸ (ProperCone.multiBlockPsdCone Idx).proj_mem M
    have hcompl : inner ℝ X S = 0 := by
      have hS_proj : S = σ⁻¹ • (ProperCone.multiBlockPsdCone Idx).proj (-M) := by
        rw [← hS_fix, admmPlusSNext_def, proj_sub_self_multiBlockPsdCone]
      rw [← hX_proj, hS_proj, inner_smul_right,
        ProperCone.inner_proj_proj_neg_of_isSelfDual ProperCone.isSelfDual_multiBlockPsdCone M,
        mul_zero]
    have hX_primal : P.primalMap X = P.rhs := by
      have hschur : P.schurMap y = σ⁻¹ • P.rhs - P.primalMap (σ⁻¹ • X + S - P.cost) := by
        dsimp [y]; rw [admmPlusYNext_def, hS_fix, schurMap_schurEquiv_symm]
      rw [schurMap_apply] at hschur
      have hsum : σ⁻¹ • P.rhs =
          P.primalMap (P.primalMap.adjoint y + (σ⁻¹ • X + S - P.cost)) := by
        rw [map_add]
        exact (eq_sub_iff_add_eq.mp hschur).symm
      have harg : P.primalMap.adjoint y + (σ⁻¹ • X + S - P.cost) = σ⁻¹ • X := by
        have h0 : P.primalMap.adjoint y + S - P.cost = 0 := sub_eq_zero.mpr hdual
        calc P.primalMap.adjoint y + (σ⁻¹ • X + S - P.cost)
            = σ⁻¹ • X + (P.primalMap.adjoint y + S - P.cost) := by abel
          _ = σ⁻¹ • X := by rw [h0, add_zero]
      rw [harg, map_smul] at hsum
      exact (smul_right_inj (inv_ne_zero hσ.ne')).mp hsum.symm
    exact isKKT_iff.mpr ⟨mem_spectrahedron_iff.mpr ⟨hX_cone, hX_primal⟩,
      isDualPairFeasible_iff.mpr ⟨hdual, hS_cone⟩, hcompl⟩
  · have hstep := P.admmPlusStep_of_isKKT hSurj hσ γ hkkt
    rw [admmPlusStep_apply, Prod.mk.injEq, Prod.mk.injEq] at hstep
    exact ⟨hstep.1, hstep.2.2⟩

end MultiBlockSDP

end Papers.arxiv_2109_03349
