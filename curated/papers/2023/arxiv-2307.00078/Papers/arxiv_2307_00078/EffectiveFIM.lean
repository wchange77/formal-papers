module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don-Roberts Emenonye, Harpreet S. Dhillon,
   R. Michael Buehrer, "On the Limits of Single Anchor Localization: Near-Field vs Far-Field",
   arXiv:2307.00078 (v1), https://arxiv.org/abs/2307.00078. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2307_00078.FisherInformation

/-!
# Equivalent Fisher Information Matrix, Error Bounds, and Rank Collapse

Formalizes the Equivalent Fisher Information Matrix (EFIM via Schur complement), estimability
transfer from positive-definite joint FIMs via `Matrix.PosDef.fromBlocks_iff_pinv₂₂`, the
CRLB-based Position and Orientation Error Bounds (`pebOfEFIM`, `oebOfEFIM`, `peb3x3OfEFIM`,
`oeb3x3OfEFIM`), variational Schur-complement bounds, nullspace transfer across nuisance
extensions, and the rank-2 collinearity vanishing theorem (`arXiv:2307.00078v1`, Sections
III–IV and Appendix A).

## Main declarations

- `Papers.arxiv_2307_00078.efim`, `Papers.arxiv_2307_00078.efim_eq_sub_mul_inv_mul`:
  Equivalent Fisher Information Matrix $\mathbf{J}_{\boldsymbol{\eta}_1}^{\mathrm{e}}$ via
  `Matrix.schurComplement₂₂`.
- `Papers.arxiv_2307_00078.isEstimable`,
  `Papers.arxiv_2307_00078.isEstimable_efim_of_posDef`,
  `Papers.arxiv_2307_00078.isEstimable_submatrix_efim_of_posDef`: positive-definiteness
  estimability and full-rank inheritance for EFIMs and parameter submatrices.
- `Papers.arxiv_2307_00078.inv_toBlocks₁₁_eq_efim_inv`,
  `Papers.arxiv_2307_00078.cramerRaoBoundHolds_efim`: principal inverse identity and
  marginalized Cramér–Rao bound for the EFIM.
- `Papers.arxiv_2307_00078.pebOfEFIM`, `Papers.arxiv_2307_00078.oebOfEFIM`,
  `Papers.arxiv_2307_00078.peb3x3OfEFIM`, `Papers.arxiv_2307_00078.oeb3x3OfEFIM`,
  `Papers.arxiv_2307_00078.pebOfEFIM_oebOfEFIM_le_trace_cov`,
  `Papers.arxiv_2307_00078.peb3x3OfEFIM_le_trace_cov`,
  `Papers.arxiv_2307_00078.oeb3x3OfEFIM_le_trace_cov`,
  `Papers.arxiv_2307_00078.exists_pebOfEFIM_oebOfEFIM_le_trace_cov`:
  CRLB MSE-trace PEB/OEB metrics, strict positivity, MSE trace lower bounds, and
  non-vacuity witness.
- `Papers.arxiv_2307_00078.dotProduct_efim_mulVec_le_quad`,
  `Papers.arxiv_2307_00078.efim_gaussianFIM_mulVec_eq_zero_of_collinear`,
  `Papers.arxiv_2307_00078.efim_gaussianFIM_assoc_nullVec`,
  `Papers.arxiv_2307_00078.efim_eq_zero_of_complex_collinear`: variational EFIM
  inequalities, nullspace propagation across nuisance blocks, and complex-collinearity collapse.

## Source correspondence

- `main.tex` Section III Definition 2 (Eqs. `(9)`–`(10)`,
  lines 646–669), Definition 1 (`line 539`), and Section IV (`lines 670–710`):
  `efim`, `efim_eq_sub_mul_inv_mul`, `cramerRaoBoundHolds_efim`, `pebOfEFIM`, `oebOfEFIM`,
  `peb3x3OfEFIM`, `oeb3x3OfEFIM`, `pebOfEFIM_oebOfEFIM_le_trace_cov`,
  `peb3x3OfEFIM_le_trace_cov`, `oeb3x3OfEFIM_le_trace_cov`, `isEstimable`. Note that the
  uninverted $\mathrm{PEB}$/$\mathrm{OEB}$ trace formulas at `main.tex` line 669 appear only in
  a `%`-commented draft line rather than in the compiled paper; `pebOfEFIM`, `oebOfEFIM`,
  `peb3x3OfEFIM`, and `oeb3x3OfEFIM` take the trace of $(\mathbf{J}^{\mathrm{e}})^{-1}$ per
  Definition 1 (`line 539`).
- `main.tex` Appendix A (Eq. `(11)`, lines 714–737): `efim_eq_zero_of_complex_collinear`.
  In `main.tex` Eq. `(11)`
  (line 732), parentheses are omitted around the sum of the two rank-1 nuisance terms in the EFIM
  expansion, and line 737 omits the transpose on the final
  $\mathbf{J}_{[\mathbf{\Phi}_B,\beta_{\mathrm{I}}]}$ factor; `efim_eq_zero_of_complex_collinear`
  proves the exact parenthesized and transposed identity.
  See `Papers/arxiv_2307_00078/README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Matrix

/-! ### 1. Equivalent Fisher Information Matrix (EFIM) and Estimability -/

/-- Equivalent Fisher Information Matrix (EFIM)
$\mathbf{J}_{\boldsymbol{\eta}_1}^{\mathrm{e}} =
\mathbf{J}_{\boldsymbol{\eta}_1 \boldsymbol{\eta}_1} -
\mathbf{J}_{\boldsymbol{\eta}_1 \boldsymbol{\eta}_2}
\mathbf{J}_{\boldsymbol{\eta}_2 \boldsymbol{\eta}_2}^{\dagger}
\mathbf{J}_{\boldsymbol{\eta}_2 \boldsymbol{\eta}_1}$
via the generalized $(2,2)$ Schur complement `Matrix.schurComplement₂₂`. -/
@[expose] def efim {m n : Type*} [Fintype n] (J : Matrix (m ⊕ n) (m ⊕ n) ℝ) : Matrix m m ℝ :=
  J.schurComplement₂₂

/-- Definitional unfolding lemma for `efim`. -/
theorem efim_def {m n : Type*} [Fintype n] (J : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    efim J = J.schurComplement₂₂ := rfl

/-- Definitional expansion of `efim` on a $2 \times 2$ block matrix. -/
theorem efim_fromBlocks {m n : Type*} [Fintype n]
    (J₁₁ : Matrix m m ℝ) (J₁₂ : Matrix m n ℝ) (J₂₁ : Matrix n m ℝ) (J₂₂ : Matrix n n ℝ) :
    efim (Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂) = J₁₁ - J₁₂ * J₂₂.pinv * J₂₁ :=
  Matrix.schurComplement₂₂_fromBlocks J₁₁ J₁₂ J₂₁ J₂₂

/-- When the nuisance submatrix $\mathbf{J}_{22}$ is invertible (`IsUnit J₂₂`), `efim` equals the
classical Schur complement $\mathbf{J}_{11} - \mathbf{J}_{12} \mathbf{J}_{22}^{-1}
\mathbf{J}_{21}$. -/
theorem efim_eq_sub_mul_inv_mul {m n : Type*} [Fintype n] [DecidableEq n]
    (J₁₁ : Matrix m m ℝ) (J₁₂ : Matrix m n ℝ) (J₂₁ : Matrix n m ℝ) (J₂₂ : Matrix n n ℝ)
    (hu : IsUnit J₂₂) :
    efim (Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂) = J₁₁ - J₁₂ * J₂₂⁻¹ * J₂₁ := by
  rw [efim_fromBlocks, hu.pinv_eq_inv]

/-- The EFIM of a symmetric FIM is symmetric. -/
theorem efim_isSymm {m n : Type*} [Fintype n] {J : Matrix (m ⊕ n) (m ⊕ n) ℝ}
    (hJ : J.IsSymm) : (efim J).IsSymm :=
  Matrix.IsHermitian.schurComplement₂₂ hJ

private lemma fromBlocks_toBlocks_transpose {m n : Type*} {J : Matrix (m ⊕ n) (m ⊕ n) ℝ}
    (hJ : J.IsSymm) :
    Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₁₂ᵀ J.toBlocks₂₂ = J := by
  have h21 : J.toBlocks₂₁ = J.toBlocks₁₂ᵀ := by
    ext a i
    simp only [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.transpose_apply, Matrix.of_apply]
    exact congr_fun (congr_fun hJ (Sum.inl i)) (Sum.inr a)
  rw [← h21]
  exact Matrix.fromBlocks_toBlocks J

/-- The EFIM of a positive semidefinite symmetric block matrix is positive semidefinite. -/
theorem efim_posSemidef {m n : Type*} [Fintype n]
    {J₁₁ : Matrix m m ℝ} {J₁₂ : Matrix m n ℝ} {J₂₂ : Matrix n n ℝ}
    (hJ : (Matrix.fromBlocks J₁₁ J₁₂ J₁₂ᵀ J₂₂).PosSemidef) :
    (efim (Matrix.fromBlocks J₁₁ J₁₂ J₁₂ᵀ J₂₂)).PosSemidef := by
  classical
  rw [efim_fromBlocks]
  exact ((Matrix.posSemidef_fromBlocks_transpose_iff_pinv₂₂ J₁₁ J₁₂ J₂₂).mp hJ).2.2

/-- The EFIM of any positive-semidefinite matrix `J : Matrix (m ⊕ n) (m ⊕ n) ℝ` is positive
semidefinite. -/
theorem efim_posSemidef_of_posSemidef {m n : Type*} [Fintype n]
    {J : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hJ : J.PosSemidef) :
    (efim J).PosSemidef := by
  have hblocks := fromBlocks_toBlocks_transpose hJ.1.isSymm
  have hpsd :
      (Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₁₂ᵀ J.toBlocks₂₂).PosSemidef := by
    rwa [hblocks]
  have hef := efim_posSemidef hpsd
  rwa [hblocks] at hef

/-- A parameter vector $\boldsymbol{\zeta}$ is estimable if its EFIM
$\mathbf{J}_{\boldsymbol{\zeta}}^{\mathrm{e}}$ is strictly positive definite. -/
@[expose] def isEstimable {m : Type*} (Je : Matrix m m ℝ) : Prop :=
  Je.PosDef

/-- Definitional equivalence for `isEstimable`. -/
@[simp]
theorem isEstimable_iff {m : Type*} (Je : Matrix m m ℝ) :
    isEstimable Je ↔ Je.PosDef := Iff.rfl

/-- If the full joint FIM `J : Matrix (α ⊕ β) (α ⊕ β) ℝ` is positive definite, then its EFIM is
strictly positive definite (`isEstimable`) and has full rank `Fintype.card α`. Proved via
Albert's Schur-complement criterion (`Matrix.PosDef.fromBlocks_iff_pinv₂₂`). -/
theorem isEstimable_efim_of_posDef {α β : Type*} [Fintype α] [Fintype β]
    (J : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hJ : J.PosDef) :
    isEstimable (efim J) ∧ (efim J).rank = Fintype.card α := by
  classical
  have h21 : J.toBlocks₂₁ = J.toBlocks₁₂ᴴ := by
    ext a i
    simp only [Matrix.toBlocks₂₁, Matrix.conjTranspose_apply, Matrix.toBlocks₁₂,
      Matrix.of_apply, star_trivial]
    exact congr_fun (congr_fun hJ.1.isSymm (Sum.inl i)) (Sum.inr a)
  have hblocks :
      Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₁₂ᴴ J.toBlocks₂₂ = J := by
    rw [← h21]; exact Matrix.fromBlocks_toBlocks J
  have hJ_blocks :
      (Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₁₂ᴴ J.toBlocks₂₂).PosDef := by
    rwa [hblocks]
  have hschur := (Matrix.PosDef.fromBlocks_iff_pinv₂₂
    J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₂₂).mp hJ_blocks
  have hefim_eq : efim J = J.toBlocks₁₁ - J.toBlocks₁₂ * J.toBlocks₂₂.pinv * J.toBlocks₁₂ᴴ := by
    rw [efim_def, Matrix.schurComplement₂₂_def, h21]
  have hef_pd : (efim J).PosDef := by
    rw [hefim_eq]; exact hschur.2
  refine ⟨hef_pd, ?_⟩
  have hunit : IsUnit (efim J) := hef_pd.isUnit
  have hinj : Function.Injective (efim J).mulVecLin :=
    Matrix.mulVec_injective_of_isUnit hunit
  have hker : LinearMap.ker (efim J).mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hrn := LinearMap.finrank_range_add_finrank_ker (efim J).mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hrn
  exact hrn

/-- Extracting a sub-block EFIM by an injective parameter selection `f : α' ⊕ β' → ι` from a
positive-definite joint FIM preserves positive definiteness (`isEstimable`) and full rank. -/
theorem isEstimable_submatrix_efim_of_posDef {α' β' ι : Type*} [Fintype α'] [Fintype β']
    {J : Matrix ι ι ℝ} (hJ : J.PosDef) (f : α' ⊕ β' → ι) (hf : Function.Injective f) :
    isEstimable (efim (J.submatrix f f)) ∧ (efim (J.submatrix f f)).rank = Fintype.card α' :=
  isEstimable_efim_of_posDef _ (hJ.submatrix hf)

/-- The $(1,1)$ principal block of the inverse of a positive-definite block matrix equals the
inverse of its EFIM: `(J⁻¹).toBlocks₁₁ = (efim J)⁻¹`. -/
theorem inv_toBlocks₁₁_eq_efim_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (J : Matrix (m ⊕ n) (m ⊕ n) ℝ) (hJ : J.PosDef) :
    J⁻¹.toBlocks₁₁ = (efim J)⁻¹ := by
  have h22_pd : J.toBlocks₂₂.PosDef := hJ.submatrix Sum.inr_injective
  have hef_pd : (efim J).PosDef := (isEstimable_efim_of_posDef J hJ).1
  have hu22 : IsUnit J.toBlocks₂₂ := h22_pd.isUnit
  have huef : IsUnit (efim J) := hef_pd.isUnit
  have hpinv22 : J.toBlocks₂₂.pinv = J.toBlocks₂₂⁻¹ := hu22.pinv_eq_inv
  have hE : efim J = J.toBlocks₁₁ - J.toBlocks₁₂ * J.toBlocks₂₂⁻¹ * J.toBlocks₂₁ := by
    rw [efim_def, Matrix.schurComplement₂₂_def, hpinv22]
  have h22mul : J.toBlocks₂₂ * J.toBlocks₂₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu22)
  have hEmul : efim J * (efim J)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huef)
  let Einv := (efim J)⁻¹
  let Dinv := J.toBlocks₂₂⁻¹
  let K : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks
    Einv
    (-(Einv * J.toBlocks₁₂ * Dinv))
    (-(Dinv * J.toBlocks₂₁ * Einv))
    (Dinv + Dinv * J.toBlocks₂₁ * Einv * J.toBlocks₁₂ * Dinv)
  have hJK : J * K = 1 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · calc
        J.toBlocks₁₁ * Einv + J.toBlocks₁₂ * -(Dinv * J.toBlocks₂₁ * Einv)
            = J.toBlocks₁₁ * Einv - (J.toBlocks₁₂ * Dinv * J.toBlocks₂₁) * Einv := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
        _ = (J.toBlocks₁₁ - J.toBlocks₁₂ * Dinv * J.toBlocks₂₁) * Einv := by
              rw [← Matrix.sub_mul]
        _ = efim J * Einv := by rw [hE]
        _ = 1 := hEmul
    · calc
        J.toBlocks₁₁ * -(Einv * J.toBlocks₁₂ * Dinv) +
            J.toBlocks₁₂ * (Dinv + Dinv * J.toBlocks₂₁ * Einv * J.toBlocks₁₂ * Dinv)
            = (1 - (J.toBlocks₁₁ - J.toBlocks₁₂ * Dinv * J.toBlocks₂₁) * Einv) *
                (J.toBlocks₁₂ * Dinv) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
                Matrix.one_mul, Matrix.mul_assoc, sub_eq_add_neg, neg_add, neg_neg]
              abel
        _ = (1 - efim J * Einv) * (J.toBlocks₁₂ * Dinv) := by rw [← hE]
        _ = 0 := by rw [hEmul, sub_self, Matrix.zero_mul]
    · calc
        J.toBlocks₂₁ * Einv + J.toBlocks₂₂ * -(Dinv * J.toBlocks₂₁ * Einv)
            = J.toBlocks₂₁ * Einv - (J.toBlocks₂₂ * Dinv) * (J.toBlocks₂₁ * Einv) := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
        _ = 0 := by rw [h22mul, Matrix.one_mul, sub_self]
    · calc
        J.toBlocks₂₁ * -(Einv * J.toBlocks₁₂ * Dinv) +
            J.toBlocks₂₂ * (Dinv + Dinv * J.toBlocks₂₁ * Einv * J.toBlocks₁₂ * Dinv)
            = -(J.toBlocks₂₁ * Einv * J.toBlocks₁₂ * Dinv) +
                (J.toBlocks₂₂ * Dinv +
                  (J.toBlocks₂₂ * Dinv) * (J.toBlocks₂₁ * Einv * J.toBlocks₁₂ * Dinv)) := by
              simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_assoc]
        _ = 1 := by rw [h22mul, Matrix.one_mul]; abel
  have hinv_eq : J⁻¹ = K := Matrix.inv_eq_right_inv hJK
  rw [hinv_eq]
  rfl

/-- **EFIM Cramér–Rao Inequality (`main.tex` Def. 2)**:
If a joint covariance matrix `Cov` satisfies `cramerRaoBoundHolds Cov J` for a positive-definite
joint FIM `J`, then the marginal parameter-of-interest covariance block satisfies
`cramerRaoBoundHolds Cov.toBlocks₁₁ (efim J)`. -/
theorem cramerRaoBoundHolds_efim {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {Cov J : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hJ : J.PosDef) (hcr : cramerRaoBoundHolds Cov J) :
    cramerRaoBoundHolds Cov.toBlocks₁₁ (efim J) := by
  have hsub := hcr.posSemidef_sub_inv.submatrix Sum.inl
  rw [cramerRaoBoundHolds_iff]
  refine ⟨(isEstimable_efim_of_posDef J hJ).1, ?_⟩
  have heq : Cov.toBlocks₁₁ - (efim J)⁻¹ = (Cov - J⁻¹).submatrix Sum.inl Sum.inl := by
    ext i j
    rw [← inv_toBlocks₁₁_eq_efim_inv J hJ]
    rfl
  rwa [heq]

/-! ### 2. Position and Orientation Error Bounds (PEB / OEB) -/

/-- Position Error Bound $\mathrm{PEB}_{\boldsymbol{\zeta}} =
\mathrm{Tr}([(\mathbf{J}_{\boldsymbol{\zeta}}^{\mathrm{e}})^{-1}]_{1:3, 1:3})$ from the
Cramér–Rao lower bound (`main.tex` Section III line 539 and Section IV line 671). -/
@[irreducible] def pebOfEFIM (Je : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) : ℝ :=
  Matrix.trace Je⁻¹.toBlocks₁₁

/-- Definitional expansion of `pebOfEFIM`. -/
theorem pebOfEFIM_def (Je : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) :
    pebOfEFIM Je = Matrix.trace Je⁻¹.toBlocks₁₁ := by
  unfold pebOfEFIM; rfl

/-- Orientation Error Bound $\mathrm{OEB}_{\boldsymbol{\zeta}} =
\mathrm{Tr}([(\mathbf{J}_{\boldsymbol{\zeta}}^{\mathrm{e}})^{-1}]_{4:6, 4:6})$ from the
Cramér–Rao lower bound (`main.tex` Section III line 539 and Section IV line 671). -/
@[irreducible] def oebOfEFIM (Je : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) : ℝ :=
  Matrix.trace Je⁻¹.toBlocks₂₂

/-- Definitional expansion of `oebOfEFIM`. -/
theorem oebOfEFIM_def (Je : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) :
    oebOfEFIM Je = Matrix.trace Je⁻¹.toBlocks₂₂ := by
  unfold oebOfEFIM; rfl

/-- $3 \times 3$ single-parameter Position Error Bound $\mathrm{PEB}_{\mathbf{p}} =
\mathrm{Tr}((\mathbf{J}_{\mathbf{p}}^{\mathrm{e}})^{-1})$ from the Cramér–Rao lower bound
(`main.tex` Section III line 539 and Section IV line 671). -/
@[irreducible] def peb3x3OfEFIM (Je : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Matrix.trace Je⁻¹

/-- Definitional expansion of `peb3x3OfEFIM`. -/
theorem peb3x3OfEFIM_def (Je : Matrix (Fin 3) (Fin 3) ℝ) :
    peb3x3OfEFIM Je = Matrix.trace Je⁻¹ := by
  unfold peb3x3OfEFIM; rfl

/-- $3 \times 3$ single-parameter Orientation Error Bound $\mathrm{OEB}_{\mathbf{\Phi}} =
\mathrm{Tr}((\mathbf{J}_{\mathbf{\Phi}}^{\mathrm{e}})^{-1})$ from the Cramér–Rao lower bound
(`main.tex` Section III line 539 and Section IV line 671). -/
@[irreducible] def oeb3x3OfEFIM (Je : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Matrix.trace Je⁻¹

/-- Definitional expansion of `oeb3x3OfEFIM`. -/
theorem oeb3x3OfEFIM_def (Je : Matrix (Fin 3) (Fin 3) ℝ) :
    oeb3x3OfEFIM Je = Matrix.trace Je⁻¹ := by
  unfold oeb3x3OfEFIM; rfl

/-- Whenever the joint $6 \times 6$ EFIM is estimable (`Je.PosDef`), `pebOfEFIM Je` is
strictly positive. -/
theorem pebOfEFIM_pos {Je : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ} (hJe : isEstimable Je) :
    0 < pebOfEFIM Je := by
  rw [pebOfEFIM_def]
  exact (hJe.inv.submatrix Sum.inl_injective).trace_pos

/-- Whenever the joint $6 \times 6$ EFIM is estimable (`Je.PosDef`), `oebOfEFIM Je` is
strictly positive. -/
theorem oebOfEFIM_pos {Je : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ} (hJe : isEstimable Je) :
    0 < oebOfEFIM Je := by
  rw [oebOfEFIM_def]
  exact (hJe.inv.submatrix Sum.inr_injective).trace_pos

/-- Whenever the $3 \times 3$ position EFIM is estimable (`Je.PosDef`), `peb3x3OfEFIM Je` is
strictly positive. -/
theorem peb3x3OfEFIM_pos {Je : Matrix (Fin 3) (Fin 3) ℝ} (hJe : isEstimable Je) :
    0 < peb3x3OfEFIM Je := by
  rw [peb3x3OfEFIM_def]
  exact hJe.inv.trace_pos

/-- Whenever the $3 \times 3$ orientation EFIM is estimable (`Je.PosDef`), `oeb3x3OfEFIM Je` is
strictly positive. -/
theorem oeb3x3OfEFIM_pos {Je : Matrix (Fin 3) (Fin 3) ℝ} (hJe : isEstimable Je) :
    0 < oeb3x3OfEFIM Je := by
  rw [oeb3x3OfEFIM_def]
  exact hJe.inv.trace_pos

/-- Under `isEstimable Je` and `cramerRaoBoundHolds Cov Je`, `pebOfEFIM Je` and `oebOfEFIM Je`
are strictly positive and lower-bound the position and orientation MSE traces
`Cov.toBlocks₁₁.trace` and `Cov.toBlocks₂₂.trace`. -/
theorem pebOfEFIM_oebOfEFIM_le_trace_cov
    {Cov Je : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hJe : isEstimable Je) (hcr : cramerRaoBoundHolds Cov Je) :
    0 < pebOfEFIM Je ∧ 0 < oebOfEFIM Je ∧
      pebOfEFIM Je ≤ Matrix.trace Cov.toBlocks₁₁ ∧
      oebOfEFIM Je ≤ Matrix.trace Cov.toBlocks₂₂ := by
  have h1 : 0 ≤ ((Cov - Je⁻¹).submatrix Sum.inl Sum.inl).trace :=
    (hcr.posSemidef_sub_inv.submatrix Sum.inl).trace_nonneg
  have h2 : 0 ≤ ((Cov - Je⁻¹).submatrix Sum.inr Sum.inr).trace :=
    (hcr.posSemidef_sub_inv.submatrix Sum.inr).trace_nonneg
  have ht1 : ((Cov - Je⁻¹).submatrix Sum.inl Sum.inl).trace =
      Cov.toBlocks₁₁.trace - pebOfEFIM Je := by
    simp only [pebOfEFIM_def, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
      Matrix.sub_apply, Matrix.toBlocks₁₁, Matrix.of_apply, Finset.sum_sub_distrib]
  have ht2 : ((Cov - Je⁻¹).submatrix Sum.inr Sum.inr).trace =
      Cov.toBlocks₂₂.trace - oebOfEFIM Je := by
    simp only [oebOfEFIM_def, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
      Matrix.sub_apply, Matrix.toBlocks₂₂, Matrix.of_apply, Finset.sum_sub_distrib]
  exact ⟨pebOfEFIM_pos hJe, oebOfEFIM_pos hJe, by linarith, by linarith⟩

/-- Under `isEstimable Je` and `cramerRaoBoundHolds Cov Je`, `peb3x3OfEFIM Je` is strictly
positive and lower-bounds the position MSE trace `Matrix.trace Cov`. -/
theorem peb3x3OfEFIM_le_trace_cov {Cov Je : Matrix (Fin 3) (Fin 3) ℝ}
    (hJe : isEstimable Je) (hcr : cramerRaoBoundHolds Cov Je) :
    0 < peb3x3OfEFIM Je ∧ peb3x3OfEFIM Je ≤ Matrix.trace Cov := by
  have h1 : 0 ≤ (Cov - Je⁻¹).trace := hcr.posSemidef_sub_inv.trace_nonneg
  have ht : (Cov - Je⁻¹).trace = Cov.trace - peb3x3OfEFIM Je := by
    simp only [peb3x3OfEFIM_def, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply,
      Finset.sum_sub_distrib]
  exact ⟨peb3x3OfEFIM_pos hJe, by linarith⟩

/-- Under `isEstimable Je` and `cramerRaoBoundHolds Cov Je`, `oeb3x3OfEFIM Je` is strictly
positive and lower-bounds the orientation MSE trace `Matrix.trace Cov`. -/
theorem oeb3x3OfEFIM_le_trace_cov {Cov Je : Matrix (Fin 3) (Fin 3) ℝ}
    (hJe : isEstimable Je) (hcr : cramerRaoBoundHolds Cov Je) :
    0 < oeb3x3OfEFIM Je ∧ oeb3x3OfEFIM Je ≤ Matrix.trace Cov := by
  have h1 : 0 ≤ (Cov - Je⁻¹).trace := hcr.posSemidef_sub_inv.trace_nonneg
  have ht : (Cov - Je⁻¹).trace = Cov.trace - oeb3x3OfEFIM Je := by
    simp only [oeb3x3OfEFIM_def, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply,
      Finset.sum_sub_distrib]
  exact ⟨oeb3x3OfEFIM_pos hJe, by linarith⟩

/-- Unconditional non-vacuity witness for `pebOfEFIM_oebOfEFIM_le_trace_cov`: taking
`Cov = (2 : ℝ) • 1` and `Je = 1` exhibits an estimable $6 \times 6$ EFIM satisfying
`cramerRaoBoundHolds Cov Je`, `pebOfEFIM Je = 3`, `oebOfEFIM Je = 3`, strict positivity, and the
MSE trace lower bounds. -/
theorem exists_pebOfEFIM_oebOfEFIM_le_trace_cov :
    ∃ Cov Je : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ,
      isEstimable Je ∧ cramerRaoBoundHolds Cov Je ∧
      pebOfEFIM Je = 3 ∧ oebOfEFIM Je = 3 ∧
      0 < pebOfEFIM Je ∧ 0 < oebOfEFIM Je ∧
      pebOfEFIM Je ≤ Matrix.trace Cov.toBlocks₁₁ ∧
      oebOfEFIM Je ≤ Matrix.trace Cov.toBlocks₂₂ := by
  let Je : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := 1
  let Cov : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := (2 : ℝ) • 1
  have hJe : isEstimable Je := Matrix.PosDef.one
  have hsub : (Cov - Je⁻¹).PosSemidef := by
    have hdiff : Cov - Je⁻¹ = 1 := by
      simp only [Cov, Je, inv_one, two_smul, add_sub_cancel_right]
    rw [hdiff]
    exact Matrix.PosSemidef.one
  have hcr : cramerRaoBoundHolds Cov Je := ⟨hJe, hsub⟩
  have hpeb : pebOfEFIM Je = 3 := by
    simp only [pebOfEFIM_def, Je, inv_one, Matrix.trace, Matrix.diag_apply, Matrix.toBlocks₁₁,
      Matrix.of_apply, Matrix.one_apply, Sum.inl.injEq, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have hoeb : oebOfEFIM Je = 3 := by
    simp only [oebOfEFIM_def, Je, inv_one, Matrix.trace, Matrix.diag_apply, Matrix.toBlocks₂₂,
      Matrix.of_apply, Matrix.one_apply, Sum.inr.injEq, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rcases pebOfEFIM_oebOfEFIM_le_trace_cov hJe hcr with ⟨hpos1, hpos2, htr1, htr2⟩
  exact ⟨Cov, Je, hJe, hcr, hpeb, hoeb, hpos1, hpos2, htr1, htr2⟩

/-! ### 3. Variational EFIM Inequality, Nullspace Transfer, and Collinearity Collapse -/

/-- Variational minimizer of the joint quadratic form: setting $w_0 = -\mathbf{J}_{22}^\dagger
\mathbf{J}_{21} \mathbf{u}$ yields $\mathbf{J} [\mathbf{u}^T, \mathbf{w}_0^T]^T =
[(\mathbf{J}^{\mathrm{e}} \mathbf{u})^T, \mathbf{0}^T]^T$. -/
theorem efim_min_extension {m n : Type*} [Fintype m] [Fintype n]
    {J : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hJ : J.PosSemidef) (u : m → ℝ) :
    let w₀ : n → ℝ := -(J.toBlocks₂₂.pinv *ᵥ (J.toBlocks₂₁ *ᵥ u))
    J *ᵥ Sum.elim u w₀ = Sum.elim (efim J *ᵥ u) 0 := by
  dsimp only
  set w₀ : n → ℝ := -(J.toBlocks₂₂.pinv *ᵥ (J.toBlocks₂₁ *ᵥ u))
  have h21 : J.toBlocks₂₁ = J.toBlocks₁₂ᵀ := by
    ext a i
    simp only [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.transpose_apply, Matrix.of_apply]
    exact congr_fun (congr_fun hJ.1.isSymm (Sum.inl i)) (Sum.inr a)
  have hblocks : Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₁₂ᵀ J.toBlocks₂₂ = J := by
    rw [← h21]; exact Matrix.fromBlocks_toBlocks J
  have hJ_blocks :
      (Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₁₂ᵀ J.toBlocks₂₂).PosSemidef := by
    rwa [hblocks]
  have habs := hJ_blocks.mul_pinv_mul_eq_of_fromBlocks_transpose
  have hrange : J.toBlocks₂₂ * (J.toBlocks₂₂.pinv * J.toBlocks₂₁) = J.toBlocks₂₁ := by
    have ht := congrArg Matrix.transpose habs
    have hDsym : J.toBlocks₂₂ᵀ = J.toBlocks₂₂ :=
      (Matrix.isSymm_fromBlocks_iff.mp hJ_blocks.1.isSymm).2.2.2
    have hPsym : J.toBlocks₂₂.pinvᵀ = J.toBlocks₂₂.pinv := by
      have h1 : J.toBlocks₂₂ᴴ.pinv = J.toBlocks₂₂.pinvᴴ :=
        Matrix.pinv_conjTranspose J.toBlocks₂₂
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, hDsym] at h1
      exact h1.symm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hDsym, hPsym] at ht
    simpa only [← h21, Matrix.mul_assoc] using ht
  have hw₀_eq : J.toBlocks₂₁ *ᵥ u + J.toBlocks₂₂ *ᵥ w₀ = 0 := by
    have hmul : J.toBlocks₂₂ *ᵥ w₀ = -(J.toBlocks₂₁ *ᵥ u) := by
      simp only [w₀, Matrix.mulVec_neg]
      congr 1
      simpa only [Matrix.mulVec_mulVec] using congrArg (· *ᵥ u) hrange
    rw [hmul, add_neg_cancel]
  conv_lhs => rw [← hblocks]
  simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · simp only [w₀, efim_def, Matrix.schurComplement₂₂_def, sub_eq_add_neg, Matrix.add_mulVec,
      Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · simpa only [← h21] using hw₀_eq

/-- Variational characterization of the EFIM: for any positive-semidefinite block matrix `J`,
the EFIM quadratic form `u ⬝ᵥ (efim J *ᵥ u)` lower-bounds the joint quadratic form
`(Sum.elim u w) ⬝ᵥ (J *ᵥ Sum.elim u w)` over all choices of nuisance perturbations `w`, with
equality at `w₀ = -(J.toBlocks₂₂.pinv *ᵥ (J.toBlocks₂₁ *ᵥ u))`. -/
theorem dotProduct_efim_mulVec_le_quad {m n : Type*} [Fintype m] [Fintype n]
    {J : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hJ : J.PosSemidef) (u : m → ℝ) (w : n → ℝ) :
    u ⬝ᵥ (efim J *ᵥ u) ≤ (Sum.elim u w) ⬝ᵥ (J *ᵥ Sum.elim u w) := by
  let w₀ : n → ℝ := -(J.toBlocks₂₂.pinv *ᵥ (J.toBlocks₂₁ *ᵥ u))
  let z₀ : m ⊕ n → ℝ := Sum.elim u w₀
  let z : m ⊕ n → ℝ := Sum.elim u w
  have hJz₀ : J *ᵥ z₀ = Sum.elim (efim J *ᵥ u) 0 := efim_min_extension hJ u
  have hz₀_quad : z₀ ⬝ᵥ (J *ᵥ z₀) = u ⬝ᵥ (efim J *ᵥ u) := by
    simp [z₀, hJz₀, dotProduct, Fintype.sum_sum_type]
  have hδ_orth : (z - z₀) ⬝ᵥ (J *ᵥ z₀) = 0 := by
    simp only [z, z₀, hJz₀, dotProduct, Fintype.sum_sum_type, Pi.sub_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, sub_self, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have hsym : (z - z₀) ⬝ᵥ (J *ᵥ z₀) = z₀ ⬝ᵥ (J *ᵥ (z - z₀)) := by
    calc
      (z - z₀) ⬝ᵥ (J *ᵥ z₀) = ((z - z₀) ᵥ* J) ⬝ᵥ z₀ := Matrix.dotProduct_mulVec _ _ _
      _ = (Jᵀ *ᵥ (z - z₀)) ⬝ᵥ z₀ := by rw [← Matrix.mulVec_transpose]
      _ = (J *ᵥ (z - z₀)) ⬝ᵥ z₀ := by rw [hJ.1.isSymm.eq]
      _ = z₀ ⬝ᵥ (J *ᵥ (z - z₀)) := dotProduct_comm _ _
  have hdecomp : z ⬝ᵥ (J *ᵥ z) =
      z₀ ⬝ᵥ (J *ᵥ z₀) + 2 * ((z - z₀) ⬝ᵥ (J *ᵥ z₀)) + (z - z₀) ⬝ᵥ (J *ᵥ (z - z₀)) := by
    have hz_split : z = z₀ + (z - z₀) := (add_sub_cancel z₀ z).symm
    conv_lhs => rw [hz_split]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, ← hsym]
    ring
  have hnonneg : 0 ≤ (z - z₀) ⬝ᵥ (J *ᵥ (z - z₀)) := posSemidef_quad_nonneg hJ (z - z₀)
  linarith

/-- If a real linear combination $\sum_k c_k \frac{\partial \boldsymbol{\mu}}{\partial \eta_k}
= \mathbf{0}$ vanishes uniformly in $(t, u)$, then $c$ lies in the nullspace of the EFIM
$\mathbf{J}_{\boldsymbol{\eta}_1}^{\mathrm{e}}$ for any nuisance block $\boldsymbol{\eta}_2$. -/
theorem efim_mulVec_eq_zero_of_linDep {m n : Type*} [Fintype m] [Fintype n] {T NU : ℕ}
    (σSq : ℝ) (dμ₁ : m → Fin T → Fin NU → ℂ) (dμ₂ : n → Fin T → Fin NU → ℂ) (c : m → ℝ)
    (hlin : ∀ (t : Fin T) (u : Fin NU), ∑ k : m, (c k : ℂ) * dμ₁ k t u = 0) :
    efim (gaussianFIM σSq (Sum.elim dμ₁ dμ₂)) *ᵥ c = 0 := by
  set J := gaussianFIM σSq (Sum.elim dμ₁ dμ₂)
  have hJ11 : J.toBlocks₁₁ *ᵥ c = 0 := by
    ext l
    simp only [J, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₁, Matrix.of_apply, gaussianFIM_apply,
      Sum.elim_inl, Pi.zero_apply]
    have hsum : ∑ k : m, c k *
        ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμ₁ l t u) * dμ₁ k t u) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hre : (∑ k : m, c k * Complex.re (star (dμ₁ l t u) * dμ₁ k t u)) =
          Complex.re (star (dμ₁ l t u) * ∑ k : m, (c k : ℂ) * dμ₁ k t u) := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre, hlin t u, mul_zero, Complex.zero_re]
    calc
      (∑ k : m, ((2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
          Complex.re (star (dμ₁ l t u) * dμ₁ k t u)) * c k)
          = (2 / σSq) * ∑ k : m, c k *
              ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμ₁ l t u) * dμ₁ k t u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hsum, mul_zero]
  have hJ21 : J.toBlocks₂₁ *ᵥ c = 0 := by
    ext j
    simp only [J, Matrix.mulVec, dotProduct, Matrix.toBlocks₂₁, Matrix.of_apply, gaussianFIM_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    have hsum : ∑ k : m, c k *
        ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμ₂ j t u) * dμ₁ k t u) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hre : (∑ k : m, c k * Complex.re (star (dμ₂ j t u) * dμ₁ k t u)) =
          Complex.re (star (dμ₂ j t u) * ∑ k : m, (c k : ℂ) * dμ₁ k t u) := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre, hlin t u, mul_zero, Complex.zero_re]
    calc
      (∑ k : m, ((2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
          Complex.re (star (dμ₂ j t u) * dμ₁ k t u)) * c k)
          = (2 / σSq) * ∑ k : m, c k *
              ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμ₂ j t u) * dμ₁ k t u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hsum, mul_zero]
  rw [efim_def, Matrix.schurComplement₂₂_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hJ11, hJ21, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self]

/-- If a real combination $\sum_k c_k \frac{\partial \boldsymbol{\mu}}{\partial \theta_k} =
\alpha \frac{\partial \boldsymbol{\mu}}{\partial \beta_{\mathrm{R}}}$ is complex-collinear
with the unknown complex path-gain derivatives ($\frac{\partial \boldsymbol{\mu}}{\partial
\beta_{\mathrm{I}}} = j \frac{\partial \boldsymbol{\mu}}{\partial \beta_{\mathrm{R}}}$),
then $c$ lies in the nullspace of the EFIM for any extended nuisance block
`Sum.elim dμExtra dμBeta`. -/
theorem efim_gaussianFIM_mulVec_eq_zero_of_collinear {m mExtra : Type*} [Fintype m]
    [Fintype mExtra] {T NU : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (dμ₁ : m → Fin T → Fin NU → ℂ) (dμExtra : mExtra → Fin T → Fin NU → ℂ)
    (dμR dμI : Fin T → Fin NU → ℂ) (hI : ∀ t u, dμI t u = Complex.I * dμR t u)
    (c : m → ℝ) (α : ℂ) (hlin : ∀ t u, ∑ k : m, (c k : ℂ) * dμ₁ k t u = α * dμR t u) :
    let dμNuis := Sum.elim dμExtra (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    efim (gaussianFIM σSq (Sum.elim dμ₁ dμNuis)) *ᵥ c = 0 := by
  dsimp only
  set dμNuis := Sum.elim dμExtra (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
  set dμAll := Sum.elim dμ₁ dμNuis
  set J := gaussianFIM σSq dμAll
  have hJ_psd : J.PosSemidef := gaussianFIM_posSemidef hσ dμAll
  have hJe_psd : (efim J).PosSemidef := efim_posSemidef_of_posSemidef hJ_psd
  let w : mExtra ⊕ Fin 2 → ℝ := Sum.elim 0 (fun b : Fin 2 ↦ if b = 0 then -α.re else -α.im)
  have hsum0 : ∀ t u,
      ∑ i : m ⊕ (mExtra ⊕ Fin 2), ((Sum.elim c w i : ℝ) : ℂ) * dμAll i t u = 0 := by
    intro t u
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Sum.elim_inl, Sum.elim_inr,
      w, dμAll, dμNuis, Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
      zero_add, ↓reduceIte, one_ne_zero, hlin t u, hI t u]
    have hα : ((α.re : ℂ) + (α.im : ℂ) * Complex.I) = α := Complex.re_add_im α
    calc
      α * dμR t u + (((-α.re : ℝ) : ℂ) * dμR t u + ((-α.im : ℝ) : ℂ) * (Complex.I * dμR t u))
          = (α - ((α.re : ℂ) + (α.im : ℂ) * Complex.I)) * dμR t u := by push_cast; ring
      _ = 0 := by rw [hα, sub_self, zero_mul]
  have hquad_full : (Sum.elim c w) ⬝ᵥ (J *ᵥ Sum.elim c w) = 0 := by
    rw [gaussianFIM_quadForm_eq]
    simp [hsum0]
  have hle := dotProduct_efim_mulVec_le_quad hJ_psd c w
  have hnonneg : 0 ≤ c ⬝ᵥ (efim J *ᵥ c) := posSemidef_quad_nonneg hJe_psd c
  have hquad0 : c ⬝ᵥ (efim J *ᵥ c) = 0 := by linarith
  exact mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hJe_psd hquad0

/-- If `u` lies in the nullspace of the EFIM when `dμ₂` is treated as part of the nuisance block,
then `u` extends to a null vector `Sum.elim u wL` of the joint `(m₁ ⊕ m₂)` EFIM. -/
theorem efim_gaussianFIM_assoc_nullVec {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    {T NU : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (dμ₁ : m₁ → Fin T → Fin NU → ℂ) (dμ₂ : m₂ → Fin T → Fin NU → ℂ)
    (dμNuis : n → Fin T → Fin NU → ℂ) (u : m₁ → ℝ)
    (h1 : efim (gaussianFIM σSq (Sum.elim dμ₁ (Sum.elim dμ₂ dμNuis))) *ᵥ u = 0) :
    ∃ wL : m₂ → ℝ,
      efim (gaussianFIM σSq (Sum.elim (Sum.elim dμ₁ dμ₂) dμNuis)) *ᵥ Sum.elim u wL = 0 := by
  set dμSub := Sum.elim dμ₁ (Sum.elim dμ₂ dμNuis)
  set J₁ := gaussianFIM σSq dμSub
  set dμAll := Sum.elim (Sum.elim dμ₁ dμ₂) dμNuis
  set J := gaussianFIM σSq dμAll
  have hJ₁_psd : J₁.PosSemidef := gaussianFIM_posSemidef hσ dμSub
  have hJ_psd : J.PosSemidef := gaussianFIM_posSemidef hσ dμAll
  have hJe_psd : (efim J).PosSemidef := efim_posSemidef_of_posSemidef hJ_psd
  let w₁ : m₂ ⊕ n → ℝ := -(J₁.toBlocks₂₂.pinv *ᵥ (J₁.toBlocks₂₁ *ᵥ u))
  have hJ₁z : J₁ *ᵥ Sum.elim u w₁ = Sum.elim (efim J₁ *ᵥ u) 0 := efim_min_extension hJ₁_psd u
  have hJ₁_quad0 : (Sum.elim u w₁) ⬝ᵥ (J₁ *ᵥ Sum.elim u w₁) = 0 := by
    rw [hJ₁z, h1]
    simp [dotProduct]
  let wL : m₂ → ℝ := fun a ↦ w₁ (Sum.inl a)
  let wR : n → ℝ := fun b ↦ w₁ (Sum.inr b)
  refine ⟨wL, ?_⟩
  have hlin_eq : ∀ t u',
      (∑ i : (m₁ ⊕ m₂) ⊕ n, ((Sum.elim (Sum.elim u wL) wR i : ℝ) : ℂ) * dμAll i t u') =
      (∑ j : m₁ ⊕ (m₂ ⊕ n), ((Sum.elim u w₁ j : ℝ) : ℂ) * dμSub j t u') := by
    intro t u'
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dμAll, dμSub, wL, wR]
    ring
  have hJ_quad0 : (Sum.elim (Sum.elim u wL) wR) ⬝ᵥ (J *ᵥ Sum.elim (Sum.elim u wL) wR) = 0 := by
    calc
      (Sum.elim (Sum.elim u wL) wR) ⬝ᵥ (J *ᵥ Sum.elim (Sum.elim u wL) wR)
          = (2 / σSq) * ∑ t : Fin T, ∑ u' : Fin NU,
              Complex.normSq
                (∑ i, ((Sum.elim (Sum.elim u wL) wR i : ℝ) : ℂ) * dμAll i t u') :=
            gaussianFIM_quadForm_eq σSq dμAll _
      _ = (2 / σSq) * ∑ t : Fin T, ∑ u' : Fin NU,
            Complex.normSq (∑ j, ((Sum.elim u w₁ j : ℝ) : ℂ) * dμSub j t u') := by
          simp_rw [hlin_eq]
      _ = (Sum.elim u w₁) ⬝ᵥ (J₁ *ᵥ Sum.elim u w₁) := (gaussianFIM_quadForm_eq σSq dμSub _).symm
      _ = 0 := hJ₁_quad0
  have hle := dotProduct_efim_mulVec_le_quad hJ_psd (Sum.elim u wL) wR
  have hnonneg : 0 ≤ (Sum.elim u wL) ⬝ᵥ (efim J *ᵥ Sum.elim u wL) :=
    posSemidef_quad_nonneg hJe_psd (Sum.elim u wL)
  have hquad0 : (Sum.elim u wL) ⬝ᵥ (efim J *ᵥ Sum.elim u wL) = 0 := by linarith
  exact mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hJe_psd hquad0

/-- A $3 \times 3$ matrix with a nonzero null vector has rank at most $2$ and is not estimable. -/
theorem rank_le_two_of_mulVec_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    {c : Fin 3 → ℝ} (hc : c ≠ 0) (hAc : A *ᵥ c = 0) :
    A.rank ≤ 2 ∧ ¬ isEstimable A := by
  have hspan : Submodule.span ℝ {c} ≤ LinearMap.ker A.mulVecLin :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hAc)
  have hpos : 1 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    have h1 := Submodule.finrank_mono hspan
    rwa [finrank_span_singleton hc] at h1
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simp only [Module.finrank_fin_fun] at hrn
  refine ⟨by dsimp only [Matrix.rank]; omega, fun hpd ↦ ?_⟩
  have hcF : Finsupp.equivFunOnFinite.symm c ≠ 0 := fun h0 ↦
    hc (by simpa using congrArg DFunLike.coe h0)
  have hpos2 := hpd.2 (x := Finsupp.equivFunOnFinite.symm c) hcF
  rw [finsupp_sum_eq_dotProduct_mulVec, hAc, dotProduct_zero] at hpos2
  exact lt_irrefl 0 hpos2

/-- If every parameter derivative $\frac{\partial \boldsymbol{\mu}_t}{\partial \theta_k}$ is a
complex scalar multiple $\alpha_k \frac{\partial \boldsymbol{\mu}_t}{\partial \beta_{\mathrm{R}}}$
with $\alpha_k \in \mathbb{C}$ independent of $(t, u)$, and $\frac{\partial \boldsymbol{\mu}_t}
{\partial \beta_{\mathrm{I}}} = j \frac{\partial \boldsymbol{\mu}_t}{\partial
\beta_{\mathrm{R}}}$, then:
1. $J_{\beta_{\mathrm{R}}} \mathbf{J}_{\boldsymbol{\theta}\boldsymbol{\theta}} =
   \mathbf{J}_{[\boldsymbol{\theta}, \beta_{\mathrm{R}}]}
   \mathbf{J}_{[\boldsymbol{\theta}, \beta_{\mathrm{R}}]}^T +
   \mathbf{J}_{[\boldsymbol{\theta}, \beta_{\mathrm{I}}]}
   \mathbf{J}_{[\boldsymbol{\theta}, \beta_{\mathrm{I}}]}^T$, and
2. the EFIM $\mathbf{J}_{\boldsymbol{\theta}}^{\mathrm{e}}$ of $\boldsymbol{\theta}$ with
   nuisance parameters $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$ vanishes identically. -/
theorem efim_eq_zero_of_complex_collinear {m : Type*} {T NU : ℕ}
    (σSq : ℝ) (dμθ : m → Fin T → Fin NU → ℂ)
    (dμR dμI : Fin T → Fin NU → ℂ) (α : m → ℂ)
    (hθ : ∀ k t u, dμθ k t u = α k * dμR t u)
    (hI : ∀ t u, dμI t u = Complex.I * dμR t u) :
    let dμAll : m ⊕ Fin 2 → Fin T → Fin NU → ℂ :=
      Sum.elim dμθ (fun b ↦ if b = 0 then dμR else dμI)
    let J := gaussianFIM σSq dμAll
    let JR : ℝ := J (Sum.inr 0) (Sum.inr 0)
    (JR • J.toBlocks₁₁ =
      (Matrix.of fun k (_ : Fin 1) ↦ J (Sum.inl k) (Sum.inr 0)) *
        (Matrix.of fun k (_ : Fin 1) ↦ J (Sum.inl k) (Sum.inr 0))ᵀ +
      (Matrix.of fun k (_ : Fin 1) ↦ J (Sum.inl k) (Sum.inr 1)) *
        (Matrix.of fun k (_ : Fin 1) ↦ J (Sum.inl k) (Sum.inr 1))ᵀ) ∧
    efim J = 0 := by
  dsimp only
  set S : ℝ := (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU, Complex.normSq (dμR t u)
  set J := gaussianFIM σSq (Sum.elim dμθ (fun b : Fin 2 ↦ if b = 0 then dμR else dμI))
  have hJR : J (Sum.inr 0) (Sum.inr 0) = S := by
    simp only [J, gaussianFIM_apply, Sum.elim_inr, ↓reduceIte, S]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  have hJI : J (Sum.inr 1) (Sum.inr 1) = S := by
    simp only [J, gaussianFIM_apply, Sum.elim_inr, one_ne_zero, ↓reduceIte, S]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [hI t u, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hJRI : J (Sum.inr 0) (Sum.inr 1) = 0 := by
    have h := (gaussianFIM_complexGain_orth σSq dμR dμI hI).2.1
    simpa [J, gaussianFIM_apply] using h
  have hJIR : J (Sum.inr 1) (Sum.inr 0) = 0 := by
    have h := (gaussianFIM_complexGain_orth σSq dμR dμI hI).2.2
    simpa [J, gaussianFIM_apply] using h
  have hJkR : ∀ k : m, J (Sum.inl k) (Sum.inr 0) = (α k).re * S := by
    intro k
    simp only [J, gaussianFIM_apply, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, S]
    have hsum : ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμθ k t u) * dμR t u) =
        (α k).re * ∑ t : Fin T, ∑ u : Fin NU, Complex.normSq (dμR t u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hθ k t u]
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply]
      ring
    rw [hsum]
    ring
  have hJkI : ∀ k : m, J (Sum.inl k) (Sum.inr 1) = (α k).im * S := by
    intro k
    simp only [J, gaussianFIM_apply, Sum.elim_inl, Sum.elim_inr, one_ne_zero, ↓reduceIte, S]
    have hsum : ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμθ k t u) * dμI t u) =
        (α k).im * ∑ t : Fin T, ∑ u : Fin NU, Complex.normSq (dμR t u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hθ k t u, hI t u]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    rw [hsum]
    ring
  have hJkl : ∀ k l : m,
      J (Sum.inl k) (Sum.inl l) = ((α k).re * (α l).re + (α k).im * (α l).im) * S := by
    intro k l
    simp only [J, gaussianFIM_apply, Sum.elim_inl, S]
    have hsum : ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμθ k t u) * dμθ l t u) =
        ((α k).re * (α l).re + (α k).im * (α l).im) *
          ∑ t : Fin T, ∑ u : Fin NU, Complex.normSq (dμR t u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hθ k t u, hθ l t u]
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply]
      ring
    rw [hsum]
    ring
  refine ⟨?_, ?_⟩
  · ext k l
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.toBlocks₁₁, Matrix.of_apply, Fin.sum_univ_one, Fin.isValue, smul_eq_mul]
    rw [hJR, hJkl, hJkR, hJkR, hJkI, hJkI]
    ring
  · have hJ22 : J.toBlocks₂₂ = S • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext a b
      fin_cases a <;> fin_cases b
      · simp [toBlocks₂₂, hJR]
      · simp [toBlocks₂₂, hJRI]
      · simp [toBlocks₂₂, hJIR]
      · simp [toBlocks₂₂, hJI]
    have hJ21 : ∀ a : Fin 2, ∀ j : m, J.toBlocks₂₁ a j = J.toBlocks₁₂ j a := by
      intro a j
      have hsymm : J.IsSymm := gaussianFIM_isSymm σSq _
      exact congr_fun (congr_fun hsymm (Sum.inl j)) (Sum.inr a)
    have hpinv22 : J.toBlocks₂₂.pinv = S⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hJ22, Matrix.pinv_real_smul,
        (isUnit_one : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ)).pinv_eq_inv, inv_one]
    ext k l
    rw [efim, Matrix.schurComplement₂₂_def, hpinv22, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, hJ21, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply]
    rw [hJkl, hJkR, hJkR, hJkI, hJkI]
    by_cases hS : S = 0
    · rw [hS]; ring
    · field_simp [hS]
      ring

end Papers.arxiv_2307_00078
