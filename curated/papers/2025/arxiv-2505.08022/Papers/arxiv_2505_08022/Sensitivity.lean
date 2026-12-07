module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, H. Lexie Yang, Stefan
   Schnake, "Dynamical Low-Rank Compression of Neural Networks with Robustness under Adversarial
   Attacks", arXiv:2505.08022 (v1), https://arxiv.org/abs/2505.08022. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2505_08022.ConditionNumber

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Adversarial Relative Sensitivity and Multi-Layer Product Bounds

This module formalizes the relative adversarial sensitivity metric and multi-layer conditioning
product bounds in Section 2 (`\label{sensitivity}`, `output.tex:154-195`) of Schotthöfer, Yang,
and Schnake (`arXiv:2505.08022v1`):

1. **Relative sensitivity and map condition numbers**: we define the finite-perturbation relative
   sensitivity
   $$\mathcal{S}(f, X, \delta) = \frac{\|f(X + \delta) - f(X)\|}{\|f(X)\|}
     \frac{\|X\|}{\|\delta\|}$$
   and its global upper envelope `mapCondNumber`, prove that `mapCondNumber` bounds the canonical
   infinitesimal relative condition number `NumericalAnalysis.relCondNumber` (`output.tex:187`),
   and prove exact agreement `mapCondNumber S.toEuclideanLin = S.l2CondNumber` for nonsingular
   square matrices.
2. **Pseudoinverse and multi-layer product bounds (`\label{sensitivity}`)**: on canonical
   `Matrix.pinvL2CondNumber` ($\kappa(W) = \|W\|_2 \|W^\dag\|_2$) and `NeuralNetwork.ANN`
   (`NeuralNetwork.ANN.realizeEuclidVec`), we prove the single-layer bound on $(\ker W)^\perp$,
   the multi-layer product bound along `ValidLayerPath` and for invertible weight layers, and the
   specialization to uniform-width `NeuralNetwork.ANN` networks with bi-Lipschitz scalar
   activations.

## Main declarations

- `Papers.«arxiv-2505.08022».relativeSensitivity`
- `Papers.«arxiv-2505.08022».sensitivitySet`,
  `Papers.«arxiv-2505.08022».mapCondNumber`,
  `Papers.«arxiv-2505.08022».relCondNumber_le_mapCondNumber`
- `Papers.«arxiv-2505.08022».relativeSensitivity_linear_le_pinvL2CondNumber`,
  `Papers.«arxiv-2505.08022».mapCondNumber_toEuclideanLin_eq_l2CondNumber`
- `Papers.«arxiv-2505.08022».multidimActEuclid`,
  `Papers.«arxiv-2505.08022».mapCondNumber_multidimActEuclid_le`
- `Papers.«arxiv-2505.08022».evalLayers`,
  `Papers.«arxiv-2505.08022».ValidLayerPath`,
  `Papers.«arxiv-2505.08022».relativeSensitivity_evalLayers_pinv_le`,
  `Papers.«arxiv-2505.08022».relativeSensitivity_network_bound`
- `Papers.«arxiv-2505.08022».squareANNChain`,
  `Papers.«arxiv-2505.08022».squareANN`,
  `Papers.«arxiv-2505.08022».relativeSensitivity_ann_bound`

## Source correspondence

- `output.tex` (`arXiv:2505.08022v1`):
  - Section 2, Feedforward layers and relative sensitivity (lines 154–170):
    `relativeSensitivity`, `evalLayers`, `squareANNChain`, `squareANN`.
  - Section 2, Equation (1) (`\label{sensitivity}`, lines 171–195):
    `mapCondNumber`, `relCondNumber_le_mapCondNumber`,
    `relativeSensitivity_linear_le_pinvL2CondNumber`,
    `mapCondNumber_toEuclideanLin_eq_l2CondNumber`,
    `mapCondNumber_multidimActEuclid_le`, `ValidLayerPath`,
    `relativeSensitivity_evalLayers_pinv_le`, `relativeSensitivity_network_bound`,
    `relativeSensitivity_ann_bound`.
-/

public section

namespace Papers.arxiv_2505_08022

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology

/-! ### 1. Relative Sensitivity and Map Condition Numbers -/

section RelativeSensitivity

/-- Relative sensitivity of a map `f : E → F` at input `x` under perturbation `δ`:
`S(f, x, δ) := (‖f (x + δ) - f x‖ / ‖f x‖) * (‖x‖ / ‖δ‖)`. -/
noncomputable def relativeSensitivity {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f : E → F) (x δ : E) : ℝ :=
  (‖f (x + δ) - f x‖ / ‖f x‖) * (‖x‖ / ‖δ‖)

theorem relativeSensitivity_def {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f : E → F) (x δ : E) :
    relativeSensitivity f x δ = (‖f (x + δ) - f x‖ / ‖f x‖) * (‖x‖ / ‖δ‖) := by rfl

/-- Nonnegativity of `relativeSensitivity f x δ`. -/
theorem relativeSensitivity_nonneg {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f : E → F) (x δ : E) :
    0 ≤ relativeSensitivity f x δ := by
  rw [relativeSensitivity_def]
  exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
    (div_nonneg (norm_nonneg _) (norm_nonneg _))

@[simp]
theorem relativeSensitivity_zero_delta {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f : E → F) (x : E) :
    relativeSensitivity f x 0 = 0 := by
  simp [relativeSensitivity_def]

/-- The identity map has relative sensitivity at most `1` everywhere. -/
theorem relativeSensitivity_id {E : Type*} [NormedAddCommGroup E] (x δ : E) :
    relativeSensitivity id x δ ≤ 1 := by
  rw [relativeSensitivity_def]
  simp only [id_eq, add_sub_cancel_left]
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · simp [hx]
  rcases eq_or_ne ‖δ‖ 0 with hδ | hδ
  · simp [hδ]
  rw [div_mul_div_comm, mul_comm ‖δ‖ ‖x‖, div_self (mul_ne_zero hx hδ)]

/-- Set of nontrivial relative-sensitivity values `{S(g, x, δ) | g x ≠ 0 ∧ δ ≠ 0}`
associated to a map `g : E → F`. -/
def sensitivitySet {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F) : Set ℝ :=
  {c : ℝ | ∃ x δ : E, g x ≠ 0 ∧ δ ≠ 0 ∧ c = relativeSensitivity g x δ}

theorem sensitivitySet_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F) :
    sensitivitySet g = {c : ℝ | ∃ x δ : E, g x ≠ 0 ∧ δ ≠ 0 ∧ c = relativeSensitivity g x δ} :=
  by rfl

/-- Global relative condition number of a map `g : E → F`, defined as the supremum of
`relativeSensitivity g x δ` over all `x, δ` with `g x ≠ 0` and `δ ≠ 0`. -/
noncomputable def mapCondNumber {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F) : ℝ :=
  sSup (sensitivitySet g)

theorem mapCondNumber_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F) : mapCondNumber g = sSup (sensitivitySet g) := by rfl

/-- Nonnegativity of `mapCondNumber g`. -/
theorem mapCondNumber_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F) : 0 ≤ mapCondNumber g := by
  rw [mapCondNumber_def]
  exact Real.sSup_nonneg fun c ⟨_, _, _, _, hc⟩ ↦ hc ▸ relativeSensitivity_nonneg g _ _

/-- Pointwise bound `relativeSensitivity g x δ ≤ mapCondNumber g` when `sensitivitySet g` is
bounded above and `g x ≠ 0`, `δ ≠ 0`. -/
theorem relativeSensitivity_le_mapCondNumber {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {g : E → F} (hbdd : BddAbove (sensitivitySet g))
    {x δ : E} (hgx : g x ≠ 0) (hδ : δ ≠ 0) :
    relativeSensitivity g x δ ≤ mapCondNumber g :=
  le_csSup hbdd ⟨x, δ, hgx, hδ, rfl⟩

/-- The global finite-perturbation condition number `mapCondNumber g` dominates the asymptotic
pointwise relative condition number `NumericalAnalysis.relCondNumber g x` at every `x` with
`g x ≠ 0`. -/
theorem relCondNumber_le_mapCondNumber {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} (hbdd : BddAbove (sensitivitySet g)) {x : E} (hgx : g x ≠ 0) :
    NumericalAnalysis.relCondNumber g x ≤ ENNReal.ofReal (mapCondNumber g) := by
  classical
  rw [NumericalAnalysis.relCondNumber_def, ite_eq_right hgx]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hδ : y - x ≠ 0 := sub_ne_zero.mpr hy
  have heq : (‖g y - g x‖ / ‖y - x‖) * (‖x‖ / ‖g x‖) = relativeSensitivity g x (y - x) := by
    rw [relativeSensitivity_def, show x + (y - x) = y by abel]
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm ‖y - x‖ ‖g x‖]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (relativeSensitivity_le_mapCondNumber hbdd hgx hδ)

/-- On any vector `x ∈ (LinearMap.ker W.toEuclideanLin)ᗮ` orthogonal to the nullspace of `W` with
`W.toEuclideanLin x ≠ 0`, `relativeSensitivity W.toEuclideanLin x δ ≤ W.pinvL2CondNumber`. -/
theorem relativeSensitivity_linear_le_pinvL2CondNumber {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) {x δ : EuclideanSpace ℝ n}
    (hx_orth : x ∈ (LinearMap.ker W.toEuclideanLin)ᗮ) (hWx : W.toEuclideanLin x ≠ 0) :
    relativeSensitivity W.toEuclideanLin x δ ≤ W.pinvL2CondNumber := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simpa using W.pinvL2CondNumber_nonneg
  have hWx_pos : 0 < ‖W.toEuclideanLin x‖ := norm_pos_iff.mpr hWx
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
  have hnum : ‖W.toEuclideanLin (x + δ) - W.toEuclideanLin x‖ ≤ ‖W‖ * ‖δ‖ := by
    rw [← map_sub, add_sub_cancel_left]
    exact W.l2_opNorm_mulVec δ
  have hx_le : ‖x‖ ≤ ‖W.pinv‖ * ‖W.toEuclideanLin x‖ :=
    W.norm_le_l2_opNorm_pinv_mul_of_mem_orthogonal_ker hx_orth
  rw [relativeSensitivity_def, Matrix.pinvL2CondNumber_def]
  calc
    (‖W.toEuclideanLin (x + δ) - W.toEuclideanLin x‖ / ‖W.toEuclideanLin x‖) * (‖x‖ / ‖δ‖)
      ≤ ((‖W‖ * ‖δ‖) / ‖W.toEuclideanLin x‖) *
          ((‖W.pinv‖ * ‖W.toEuclideanLin x‖) / ‖δ‖) := by gcongr
    _ = ‖W‖ * ‖W.pinv‖ := by
        have hWx0 : ‖W.toEuclideanLin x‖ ≠ 0 := hWx_pos.ne'
        have hδ0 : ‖δ‖ ≠ 0 := hδ_pos.ne'
        field_simp

private lemma mem_orthogonal_ker_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : IsUnit W) (x : EuclideanSpace ℝ n) :
    x ∈ (LinearMap.ker W.toEuclideanLin)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hy0 : y = 0 := by
    calc
      y = (W⁻¹ * W).toEuclideanLin y := by
            rw [Matrix.nonsing_inv_mul W hdet, Matrix.toEuclideanLin,
              Matrix.toLpLin_one, LinearMap.id_apply]
      _ = W⁻¹.toEuclideanLin (W.toEuclideanLin y) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = 0 := by rw [hy, map_zero]
  rw [hy0, inner_zero_left]

/-- For an invertible square matrix `W : Matrix n n ℝ`, every `(x, δ)` satisfies
`relativeSensitivity W.toEuclideanLin x δ ≤ W.l2CondNumber`. -/
theorem relativeSensitivity_linear_le_l2CondNumber {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : IsUnit W) (x δ : EuclideanSpace ℝ n) :
    relativeSensitivity W.toEuclideanLin x δ ≤ W.l2CondNumber := by
  by_cases hWx : W.toEuclideanLin x = 0
  · simp [relativeSensitivity_def, hWx, W.l2CondNumber_nonneg]
  · rw [← Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit hW]
    exact relativeSensitivity_linear_le_pinvL2CondNumber W
      (mem_orthogonal_ker_of_isUnit hW x) hWx

/-- Boundedness of the sensitivity set for any invertible matrix `W : Matrix n n ℝ`. -/
theorem bddAbove_sensitivitySet_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : IsUnit W) :
    BddAbove (sensitivitySet W.toEuclideanLin) :=
  ⟨W.l2CondNumber, fun _ ⟨x, δ, _, _, hc⟩ ↦
    hc ▸ relativeSensitivity_linear_le_l2CondNumber hW x δ⟩

/-- Exact identification of `mapCondNumber` with `Matrix.l2CondNumber` for any nonsingular square
matrix `S : Matrix (Fin r) (Fin r) ℝ` with `[NeZero r]`. -/
theorem mapCondNumber_toEuclideanLin_eq_l2CondNumber {r : ℕ} [NeZero r]
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : IsUnit S) :
    mapCondNumber S.toEuclideanLin = S.l2CondNumber := by
  refine le_antisymm ?_ ?_
  · rw [mapCondNumber_def]
    rcases (sensitivitySet S.toEuclideanLin).eq_empty_or_nonempty with hempty | hne
    · rw [hempty, Real.sSup_empty]
      exact S.l2CondNumber_nonneg
    · exact csSup_le hne fun c ⟨x, δ, _, _, hc⟩ ↦
        hc ▸ relativeSensitivity_linear_le_l2CondNumber hS x δ
  · have hr_pos : 0 < r := NeZero.pos r
    let v₀ : EuclideanSpace ℝ (Fin r) := S.toEuclideanLin.rightSingularBasis ⟨0, by simp [hr_pos]⟩
    let i_last : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) :=
      ⟨r - 1, by simpa [finrank_euclideanSpace_fin] using Nat.sub_lt hr_pos Nat.one_pos⟩
    let v_last : EuclideanSpace ℝ (Fin r) := S.toEuclideanLin.rightSingularBasis i_last
    have hv₀_norm : ‖v₀‖ = 1 := S.toEuclideanLin.rightSingularBasis.orthonormal.1 _
    have hv_last_norm : ‖v_last‖ = 1 := S.toEuclideanLin.rightSingularBasis.orthonormal.1 _
    have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₀_norm]; norm_num)
    have hSv₀ : ‖S.toEuclideanLin v₀‖ = ‖S‖ := by
      have h1 := LinearMap.norm_apply_rightSingularBasis S.toEuclideanLin ⟨0, by simp [hr_pos]⟩
      rwa [Matrix.l2_opNorm_eq_singularValues_zero]
    have hSv_last : ‖S.toEuclideanLin v_last‖ =
        (Matrix.toEuclideanLin S).singularValues (r - 1) := by
      have h1 := LinearMap.norm_apply_rightSingularBasis S.toEuclideanLin i_last
      simpa only [i_last, v_last] using h1
    have hσr_pos : 0 < (Matrix.toEuclideanLin S).singularValues (r - 1) :=
      Matrix.singularValues_pred_pos_of_isUnit hS
    have hSv_last_ne : S.toEuclideanLin v_last ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hSv_last]; exact hσr_pos.ne')
    have hmem : relativeSensitivity S.toEuclideanLin v_last v₀ ∈
        sensitivitySet S.toEuclideanLin :=
      ⟨v_last, v₀, hSv_last_ne, hv₀_ne, rfl⟩
    have hval : relativeSensitivity S.toEuclideanLin v_last v₀ = S.l2CondNumber := by
      rw [relativeSensitivity_def, map_add, add_sub_cancel_left, hSv₀, hSv_last,
        hv₀_norm, hv_last_norm, div_one, mul_one,
        Matrix.l2CondNumber_eq_div_singularValues hS, Matrix.l2_opNorm_eq_singularValues_zero]
    rw [← hval, mapCondNumber_def]
    exact le_csSup (bddAbove_sensitivitySet_toEuclideanLin hS) hmem

/-- Any map `σ : E → F` that is `c_u`-Lipschitz (`0 ≤ c_u`) and satisfies the lower bound
`c_l * ‖x‖ ≤ ‖σ x‖` (`0 < c_l`) has bounded relative sensitivity with upper bound `c_u / c_l`. -/
theorem sensitivitySet_le_of_biLipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (σ : E → F) {c_l c_u : ℝ}
    (hcl : 0 < c_l) (hcu : 0 ≤ c_u)
    (hlow : ∀ x : E, c_l * ‖x‖ ≤ ‖σ x‖)
    (hup : ∀ x y : E, ‖σ x - σ y‖ ≤ c_u * ‖x - y‖) :
    ∀ c ∈ sensitivitySet σ, c ≤ c_u / c_l := by
  rintro c ⟨x, δ, hσx, hδ, rfl⟩
  rw [relativeSensitivity_def]
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
  have h1 : ‖σ (x + δ) - σ x‖ ≤ c_u * ‖δ‖ := by
    simpa only [add_sub_cancel_left] using hup (x + δ) x
  have h2 := hlow x
  rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
  · simp [hx0, div_nonneg hcu hcl.le]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hcl_x : 0 < c_l * ‖x‖ := mul_pos hcl hx_pos
    calc
      (‖σ (x + δ) - σ x‖ / ‖σ x‖) * (‖x‖ / ‖δ‖)
        ≤ ((c_u * ‖δ‖) / (c_l * ‖x‖)) * (‖x‖ / ‖δ‖) := by gcongr
      _ = c_u / c_l := by
          have hcl0 : c_l ≠ 0 := hcl.ne'
          have hδ0 : ‖δ‖ ≠ 0 := hδ_pos.ne'
          field_simp [hcl0, hx0, hδ0]

/-- `BddAbove (sensitivitySet σ)` for any `c_u`-Lipschitz map satisfying `c_l * ‖x‖ ≤ ‖σ x‖`. -/
theorem bddAbove_sensitivitySet_of_biLipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (σ : E → F) {c_l c_u : ℝ}
    (hcl : 0 < c_l) (hcu : 0 ≤ c_u)
    (hlow : ∀ x : E, c_l * ‖x‖ ≤ ‖σ x‖)
    (hup : ∀ x y : E, ‖σ x - σ y‖ ≤ c_u * ‖x - y‖) :
    BddAbove (sensitivitySet σ) :=
  ⟨c_u / c_l, sensitivitySet_le_of_biLipschitz σ hcl hcu hlow hup⟩

/-- Condition number upper bound `mapCondNumber σ ≤ c_u / c_l` under lower sector bound
`c_l * ‖x‖ ≤ ‖σ x‖` and `c_u`-Lipschitz continuity. -/
theorem mapCondNumber_le_of_biLipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (σ : E → F) {c_l c_u : ℝ}
    (hcl : 0 < c_l) (hcu : 0 ≤ c_u)
    (hlow : ∀ x : E, c_l * ‖x‖ ≤ ‖σ x‖)
    (hup : ∀ x y : E, ‖σ x - σ y‖ ≤ c_u * ‖x - y‖) :
    mapCondNumber σ ≤ c_u / c_l := by
  rw [mapCondNumber_def]
  rcases (sensitivitySet σ).eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Real.sSup_empty]
    exact div_nonneg hcu hcl.le
  · exact csSup_le hne (sensitivitySet_le_of_biLipschitz σ hcl hcu hlow hup)

/-- Elementwise scalar activation `a : ℝ → ℝ` lifted to `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def multidimActEuclid (a : ℝ → ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (NeuralNetwork.multidimAct a x.ofLp)

theorem multidimActEuclid_def (a : ℝ → ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    multidimActEuclid a x = WithLp.toLp 2 (NeuralNetwork.multidimAct a x.ofLp) := by rfl

@[simp]
theorem ofLp_multidimActEuclid (a : ℝ → ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (multidimActEuclid a x).ofLp = NeuralNetwork.multidimAct a x.ofLp := by rfl

/-- If `a : ℝ → ℝ` satisfies `c_l * |t| ≤ |a t|` (`0 < c_l`) and `|a s - a t| ≤ c_u * |s - t|`
(`0 ≤ c_u`), then its Euclidean elementwise activation `multidimActEuclid a` satisfies the same
bi-Lipschitz bounds in the `ℓ²` norm, hence has `mapCondNumber ≤ c_u / c_l`. -/
theorem mapCondNumber_multidimActEuclid_le {n : ℕ} (a : ℝ → ℝ) {c_l c_u : ℝ}
    (hcl : 0 < c_l) (hcu : 0 ≤ c_u)
    (hlow : ∀ t : ℝ, c_l * |t| ≤ |a t|)
    (hup : ∀ s t : ℝ, |a s - a t| ≤ c_u * |s - t|) :
    BddAbove (sensitivitySet (multidimActEuclid a (n := n))) ∧
      mapCondNumber (multidimActEuclid a (n := n)) ≤ c_u / c_l := by
  have hlow_euclid : ∀ x : EuclideanSpace ℝ (Fin n),
      c_l * ‖x‖ ≤ ‖multidimActEuclid a x‖ := fun x ↦ by
    refine (sq_le_sq₀ (mul_nonneg hcl.le (norm_nonneg x)) (norm_nonneg _)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, ofLp_multidimActEuclid, NeuralNetwork.multidimAct_apply, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hcl.le (abs_nonneg _)) (hlow (x.ofLp i)) 2
  have hup_euclid : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖multidimActEuclid a x - multidimActEuclid a y‖ ≤ c_u * ‖x - y‖ := fun x y ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcu (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, ofLp_multidimActEuclid,
      NeuralNetwork.multidimAct_apply, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hup (x.ofLp i) (y.ofLp i)) 2
  exact ⟨bddAbove_sensitivitySet_of_biLipschitz _ hcl hcu hlow_euclid hup_euclid,
    mapCondNumber_le_of_biLipschitz _ hcl hcu hlow_euclid hup_euclid⟩

/-- **Chaining inequality for relative sensitivity**: for any `g : F → G`, `h : E → F`,
if `h x ≠ 0` and `g (h x) ≠ 0`, and `g` has bounded relative sensitivity, then
`relativeSensitivity (g ∘ h) x δ ≤ mapCondNumber g * relativeSensitivity h x δ`. -/
theorem relativeSensitivity_comp_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {g : F → G} {h : E → F} (hg_bdd : BddAbove (sensitivitySet g))
    {x δ : E} (hhx : h x ≠ 0) (hgx : g (h x) ≠ 0) :
    relativeSensitivity (g ∘ h) x δ ≤ mapCondNumber g * relativeSensitivity h x δ := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  let y : F := h x
  let η : F := h (x + δ) - h x
  rcases eq_or_ne η 0 with hη | hη
  · have heq : h (x + δ) = h x := sub_eq_zero.mp hη
    rw [relativeSensitivity_def, Function.comp_apply, Function.comp_apply, heq, sub_self,
      norm_zero, zero_div, zero_mul]
    exact mul_nonneg (mapCondNumber_nonneg g) (relativeSensitivity_nonneg h x δ)
  · have hprod : relativeSensitivity (g ∘ h) x δ =
        relativeSensitivity g y η * relativeSensitivity h x δ := by
      have hy_pos : (‖y‖ : ℝ) ≠ 0 := (norm_pos_iff.mpr hhx).ne'
      have hη_pos : (‖η‖ : ℝ) ≠ 0 := (norm_pos_iff.mpr hη).ne'
      rw [relativeSensitivity_def, relativeSensitivity_def, relativeSensitivity_def]
      simp only [Function.comp_apply]
      have hyη : y + η = h (x + δ) := by simp [y, η]
      have hy_eq : h x = y := rfl
      have hη_eq : h (x + δ) - h x = η := rfl
      rw [hyη, hy_eq, hη_eq]
      field_simp [hy_pos, hη_pos]
    rw [hprod]
    exact mul_le_mul_of_nonneg_right
      (relativeSensitivity_le_mapCondNumber hg_bdd hgx hη)
      (relativeSensitivity_nonneg h x δ)

end RelativeSensitivity

/-! ### 2. Multi-Layer Feedforward Sensitivity Product Bounds -/

section MultiLayerNetwork

/-- Evaluation of an `L`-layer feedforward network with matrix weights and layer activations,
from first layer (`head`) to last layer (`tail`). -/
noncomputable def evalLayers {n : ℕ} :
    List (Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  | [], x => x
  | (W, σ) :: rest, x => evalLayers rest (σ (W.toEuclideanLin x))

@[simp]
theorem evalLayers_nil {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    evalLayers [] x = x := by rfl

@[simp]
theorem evalLayers_cons {n : ℕ}
    (l : Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (rest : List (Matrix (Fin n) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    evalLayers (l :: rest) x = evalLayers rest (l.2 (l.1.toEuclideanLin x)) := by rfl

/-- Inductive layerwise nondegeneracy invariant ensuring every intermediate linear input `z` is
orthogonal to `ker(W)` (`z ∈ (LinearMap.ker W.toEuclideanLin)ᗮ`) and produces nonzero outputs. -/
def ValidLayerPath {n : ℕ} :
    List (Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) →
      EuclideanSpace ℝ (Fin n) → Prop
  | [], _ => True
  | (W, σ) :: rest, z =>
      z ∈ (LinearMap.ker W.toEuclideanLin)ᗮ ∧ W.toEuclideanLin z ≠ 0 ∧
        σ (W.toEuclideanLin z) ≠ 0 ∧ ValidLayerPath rest (σ (W.toEuclideanLin z))

theorem validLayerPath_nil {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ValidLayerPath ([] : List _) z ↔ True := Iff.rfl

@[simp]
theorem validLayerPath_cons {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (rest : List (Matrix (Fin n) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))))
    (z : EuclideanSpace ℝ (Fin n)) :
    ValidLayerPath ((W, σ) :: rest) z ↔
      z ∈ (LinearMap.ker W.toEuclideanLin)ᗮ ∧ W.toEuclideanLin z ≠ 0 ∧
        σ (W.toEuclideanLin z) ≠ 0 ∧ ValidLayerPath rest (σ (W.toEuclideanLin z)) := Iff.rfl

/-- On invertible layers (`IsUnit W`) with zero-preserving nondegenerate activations
(`∀ z ≠ 0, σ z ≠ 0`), `ValidLayerPath` holds automatically for every `x ≠ 0`. -/
theorem validLayerPath_of_isUnit {n : ℕ}
    (layers : List (Matrix (Fin n) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))))
    (hunit : ∀ l ∈ layers, IsUnit l.1)
    (hnz : ∀ l ∈ layers, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → l.2 z ≠ 0) :
    ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ValidLayerPath layers x := by
  induction layers with
  | nil => intro _ _; trivial
  | cons hd rest ih =>
    intro x hx
    rcases hd with ⟨W, σ⟩
    have hW : IsUnit W := hunit (W, σ) (by simp)
    have hσ : ∀ z, z ≠ 0 → σ z ≠ 0 := hnz (W, σ) (by simp)
    have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
    have hx_orth : x ∈ (LinearMap.ker W.toEuclideanLin)ᗮ := mem_orthogonal_ker_of_isUnit hW x
    have hWx : W.toEuclideanLin x ≠ 0 := by
      intro h0
      have hx0 : x = 0 := by
        calc
          x = (W⁻¹ * W).toEuclideanLin x := by
                rw [Matrix.nonsing_inv_mul W hdet, Matrix.toEuclideanLin,
                  Matrix.toLpLin_one, LinearMap.id_apply]
          _ = W⁻¹.toEuclideanLin (W.toEuclideanLin x) := by
                simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
          _ = 0 := by rw [h0, map_zero]
      exact hx hx0
    have hσWx : σ (W.toEuclideanLin x) ≠ 0 := hσ (W.toEuclideanLin x) hWx
    refine ⟨hx_orth, hWx, hσWx, ih (fun l hl ↦ hunit l (by simp [hl]))
      (fun l hl ↦ hnz l (by simp [hl])) _ hσWx⟩

/-- **Adversarial sensitivity product bound** using canonical Moore–Penrose condition numbers
`Matrix.pinvL2CondNumber` along a valid layer path:
`relativeSensitivity (evalLayers layers) x δ ≤
  (layers.map (fun l ↦ l.1.pinvL2CondNumber)).prod *
  (layers.map (fun l ↦ mapCondNumber l.2)).prod`. -/
theorem relativeSensitivity_evalLayers_pinv_le {n : ℕ}
    (layers : List (Matrix (Fin n) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))))
    (hbdd : ∀ l ∈ layers, BddAbove (sensitivitySet l.2))
    {x δ : EuclideanSpace ℝ (Fin n)} (hpath : ValidLayerPath layers x) :
    relativeSensitivity (evalLayers layers) x δ ≤
      (layers.map (fun l ↦ l.1.pinvL2CondNumber)).prod *
        (layers.map (fun l ↦ mapCondNumber l.2)).prod := by
  induction layers generalizing x δ with
  | nil =>
    have hev : (evalLayers (n := n) []) = id := funext (evalLayers_nil (n := n))
    simp only [hev, List.map_nil, List.prod_nil, mul_one]
    exact relativeSensitivity_id x δ
  | cons hd rest ih =>
    rcases hd with ⟨W, σ⟩
    rcases hpath with ⟨hx_orth, hWx, hσWx, hrest⟩
    have hbdd_σ : BddAbove (sensitivitySet σ) := hbdd (W, σ) (by simp)
    have hbdd_rest : ∀ l ∈ rest, BddAbove (sensitivitySet l.2) :=
      fun l hl ↦ hbdd l (by simp [hl])
    have hstep1 : relativeSensitivity (fun z ↦ σ (W.toEuclideanLin z)) x δ ≤
        mapCondNumber σ * W.pinvL2CondNumber := by
      have h1 := relativeSensitivity_comp_le (g := σ) (h := W.toEuclideanLin)
        hbdd_σ (δ := δ) hWx hσWx
      have h2 := relativeSensitivity_linear_le_pinvL2CondNumber W (δ := δ) hx_orth hWx
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (mapCondNumber_nonneg σ))
    have hrest_fun : evalLayers ((W, σ) :: rest) =
        evalLayers rest ∘ (fun z ↦ σ (W.toEuclideanLin z)) := by
      ext z; simp [evalLayers_cons]
    have hprod_rest_w : 0 ≤ (rest.map (fun l ↦ l.1.pinvL2CondNumber)).prod :=
      List.prod_nonneg (fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨l, _, rfl⟩
        exact l.1.pinvL2CondNumber_nonneg)
    have hprod_rest_s : 0 ≤ (rest.map (fun l ↦ mapCondNumber l.2)).prod :=
      List.prod_nonneg (fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨l, _, rfl⟩
        exact mapCondNumber_nonneg l.2)
    have hprod_rest : 0 ≤ (rest.map (fun l ↦ l.1.pinvL2CondNumber)).prod *
        (rest.map (fun l ↦ mapCondNumber l.2)).prod :=
      mul_nonneg hprod_rest_w hprod_rest_s
    have ih_bound : ∀ η : EuclideanSpace ℝ (Fin n),
        relativeSensitivity (evalLayers rest) (σ (W.toEuclideanLin x)) η ≤
          (rest.map (fun l ↦ l.1.pinvL2CondNumber)).prod *
            (rest.map (fun l ↦ mapCondNumber l.2)).prod :=
      fun η ↦ ih hbdd_rest hrest
    rcases eq_or_ne δ 0 with rfl | hδ
    · simp only [relativeSensitivity_zero_delta, List.map_cons, List.prod_cons]
      exact mul_nonneg
        (mul_nonneg W.pinvL2CondNumber_nonneg hprod_rest_w)
        (mul_nonneg (mapCondNumber_nonneg σ) hprod_rest_s)
    let η : EuclideanSpace ℝ (Fin n) :=
      σ (W.toEuclideanLin (x + δ)) - σ (W.toEuclideanLin x)
    rcases eq_or_ne η 0 with hη | hη
    · have heq : σ (W.toEuclideanLin (x + δ)) = σ (W.toEuclideanLin x) := sub_eq_zero.mp hη
      rw [hrest_fun, relativeSensitivity_def, Function.comp_apply, Function.comp_apply, heq,
        sub_self, norm_zero, zero_div, zero_mul]
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg
        (mul_nonneg W.pinvL2CondNumber_nonneg hprod_rest_w)
        (mul_nonneg (mapCondNumber_nonneg σ) hprod_rest_s)
    · have hchain : relativeSensitivity (evalLayers ((W, σ) :: rest)) x δ =
          relativeSensitivity (evalLayers rest) (σ (W.toEuclideanLin x)) η *
            relativeSensitivity (fun z ↦ σ (W.toEuclideanLin z)) x δ := by
        have hy_pos : (‖σ (W.toEuclideanLin x)‖ : ℝ) ≠ 0 := (norm_pos_iff.mpr hσWx).ne'
        have hη_pos : (‖η‖ : ℝ) ≠ 0 := (norm_pos_iff.mpr hη).ne'
        rw [hrest_fun, relativeSensitivity_def, relativeSensitivity_def, relativeSensitivity_def]
        simp only [Function.comp_apply]
        have hsum_eq : σ (W.toEuclideanLin x) + η = σ (W.toEuclideanLin (x + δ)) := by
          simp [η]
        have hsub_eq : σ (W.toEuclideanLin (x + δ)) - σ (W.toEuclideanLin x) = η := rfl
        rw [hsum_eq, hsub_eq]
        field_simp [hy_pos, hη_pos]
      rw [hchain]
      have hmul := mul_le_mul (ih_bound η) hstep1
        (relativeSensitivity_nonneg _ x δ) hprod_rest
      refine hmul.trans_eq ?_
      simp only [List.map_cons, List.prod_cons]
      ring

/-- **Multi-layer product sensitivity bound**: for any feedforward network `layers` with
invertible weight matrices (`IsUnit l.1`), bounded-sensitivity activations
(`BddAbove (sensitivitySet l.2)`), and nondegenerate activations (`z ≠ 0 → l.2 z ≠ 0`), for every
`x ≠ 0` and `δ`,
`relativeSensitivity (evalLayers layers) x δ ≤
  (layers.map (fun l ↦ l.1.l2CondNumber)).prod * (layers.map (fun l ↦ mapCondNumber l.2)).prod`. -/
theorem relativeSensitivity_network_bound {n : ℕ}
    (layers : List (Matrix (Fin n) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))))
    (hunit : ∀ l ∈ layers, IsUnit l.1)
    (hbdd : ∀ l ∈ layers, BddAbove (sensitivitySet l.2))
    (hnz : ∀ l ∈ layers, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → l.2 z ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (δ : EuclideanSpace ℝ (Fin n)) :
    relativeSensitivity (evalLayers layers) x δ ≤
      (layers.map (fun l ↦ l.1.l2CondNumber)).prod *
        (layers.map (fun l ↦ mapCondNumber l.2)).prod := by
  have hpath := validLayerPath_of_isUnit layers hunit hnz x hx
  have hbound := relativeSensitivity_evalLayers_pinv_le layers hbdd (δ := δ) hpath
  have hcond_eq : layers.map (fun l ↦ l.1.pinvL2CondNumber) =
      layers.map (fun l ↦ l.1.l2CondNumber) :=
    List.map_congr_left fun l hl ↦ Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit (hunit l hl)
  rwa [hcond_eq] at hbound

/-- Inductive construction of a uniform-width zero-bias `NeuralNetwork.ANNChain n n` from a
nonempty list of square weight matrices `W_list`. -/
def squareANNChain (n : ℕ) :
    (W_list : List (Matrix (Fin n) (Fin n) ℝ)) → W_list ≠ [] → NeuralNetwork.ANNChain n n
  | [], h => absurd rfl h
  | [W], _ => NeuralNetwork.ANNChain.single ⟨W, 0⟩
  | W :: W' :: rest, _ =>
      NeuralNetwork.ANNChain.cons ⟨W, 0⟩
        (squareANNChain n (W' :: rest) (List.cons_ne_nil W' rest))

/-- Length of `squareANNChain n W_list hne` equals `W_list.length`. -/
theorem length_squareANNChain {n : ℕ} (W_list : List (Matrix (Fin n) (Fin n) ℝ))
    (hne : W_list ≠ []) :
    (squareANNChain n W_list hne).length = W_list.length := by
  induction W_list with
  | nil => exact absurd rfl hne
  | cons W rest ih =>
    cases rest with
    | nil => simp [squareANNChain]
    | cons W' rest' =>
      simp [squareANNChain, ih (List.cons_ne_nil W' rest')]

/-- Bundled uniform-width zero-bias `NeuralNetwork.ANN` built from a nonempty list of square
weight matrices `W_list`. -/
def squareANN {n : ℕ} (W_list : List (Matrix (Fin n) (Fin n) ℝ)) (hne : W_list ≠ []) :
    NeuralNetwork.ANN where
  inDim := n
  outDim := n
  chain := squareANNChain n W_list hne

@[simp]
theorem inDim_squareANN {n : ℕ} (W_list : List (Matrix (Fin n) (Fin n) ℝ)) (hne : W_list ≠ []) :
    (squareANN W_list hne).inDim = n := by rfl

@[simp]
theorem outDim_squareANN {n : ℕ} (W_list : List (Matrix (Fin n) (Fin n) ℝ)) (hne : W_list ≠ []) :
    (squareANN W_list hne).outDim = n := by rfl

/-- Exact identification between `(squareANN W_list hne).realizeEuclidVec` and `evalLayers`
applied to the layers `(W, multidimActEuclid a)` followed by `(W_last, id)`. -/
theorem realizeEuclidVec_squareANN_eq_evalLayers {n : ℕ}
    (W_list : List (Matrix (Fin n) (Fin n) ℝ)) (hne : W_list ≠ []) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (squareANN W_list hne).realizeEuclidVec a
        (inDim_squareANN W_list hne) (outDim_squareANN W_list hne) x =
      evalLayers (W_list.dropLast.map (fun W ↦ (W, multidimActEuclid a (n := n))) ++
        [(W_list.getLast hne, id)]) x := by
  have hcast :
      (squareANN W_list hne).realizeEuclidVec a
          (inDim_squareANN W_list hne) (outDim_squareANN W_list hne) x =
        WithLp.toLp 2 ((squareANNChain n W_list hne).realize a x.ofLp) := by
    ext i
    simp [NeuralNetwork.ANN.realizeEuclidVec_apply, squareANN]
  rw [hcast]
  clear hcast
  induction W_list generalizing x with
  | nil => exact absurd rfl hne
  | cons W rest ih =>
    cases rest with
    | nil =>
      simp only [squareANNChain, List.dropLast_singleton, List.map_nil,
        List.nil_append, List.getLast_singleton, evalLayers_cons, evalLayers_nil, id_eq,
        NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_def, add_zero]
      rfl
    | cons W' rest' =>
      have hne' : W' :: rest' ≠ [] := List.cons_ne_nil W' rest'
      have ih_step := ih hne' (multidimActEuclid a (W.toEuclideanLin x))
      have hdrop : (W :: W' :: rest').dropLast = W :: (W' :: rest').dropLast := by rfl
      have hlast : (W :: W' :: rest').getLast hne = (W' :: rest').getLast hne' := rfl
      rw [hdrop, List.map_cons, List.cons_append, hlast, evalLayers_cons, ← ih_step]
      simp only [squareANNChain, NeuralNetwork.ANNChain.realize_cons,
        NeuralNetwork.AffineLayer.eval_def, add_zero, ofLp_multidimActEuclid]
      rfl

/-- **Connection to `NeuralNetwork.ANN.realizeEuclidVec`**: for a zero-bias uniform-width network
`squareANN W_list hne` with invertible weights `W ∈ W_list` and scalar activation `a` satisfying
`c_l |t| ≤ |a t|` (`0 < c_l`) and `|a s - a t| ≤ c_u |s - t|` (`0 ≤ c_u`), the relative
sensitivity satisfies the product bound
`≤ (W_list.map l2CondNumber).prod * (c_u / c_l) ^ (squareANN W_list hne).hiddenLength`. -/
theorem relativeSensitivity_ann_bound {n : ℕ}
    (W_list : List (Matrix (Fin n) (Fin n) ℝ)) (hne : W_list ≠ [])
    (hunit : ∀ W ∈ W_list, IsUnit W)
    (a : ℝ → ℝ) {c_l c_u : ℝ} (hcl : 0 < c_l) (hcu : 0 ≤ c_u)
    (hlow : ∀ t : ℝ, c_l * |t| ≤ |a t|)
    (hup : ∀ s t : ℝ, |a s - a t| ≤ c_u * |s - t|)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (δ : EuclideanSpace ℝ (Fin n)) :
    relativeSensitivity ((squareANN W_list hne).realizeEuclidVec a
        (inDim_squareANN W_list hne) (outDim_squareANN W_list hne)) x δ ≤
      (W_list.map Matrix.l2CondNumber).prod *
        (c_u / c_l) ^ (squareANN W_list hne).hiddenLength := by
  let layers := W_list.dropLast.map (fun W ↦ (W, multidimActEuclid a (n := n))) ++
    [(W_list.getLast hne, id)]
  have hfun : (squareANN W_list hne).realizeEuclidVec a
      (inDim_squareANN W_list hne) (outDim_squareANN W_list hne) = evalLayers layers := by
    ext z i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      (realizeEuclidVec_squareANN_eq_evalLayers W_list hne a z)
  have hlen : (squareANN W_list hne).hiddenLength = W_list.dropLast.length := by
    change (squareANNChain n W_list hne).hiddenLength = W_list.dropLast.length
    rw [NeuralNetwork.ANNChain.hiddenLength_def, length_squareANNChain W_list hne,
      List.length_dropLast]
  rw [hfun, hlen]
  have hact := mapCondNumber_multidimActEuclid_le (n := n) a hcl hcu hlow hup
  have hact_nz : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → multidimActEuclid a z ≠ 0 := by
    intro z hz h0
    have hlow_e : c_l * ‖z‖ ≤ ‖multidimActEuclid a z‖ := by
      refine (sq_le_sq₀ (mul_nonneg hcl.le (norm_nonneg z)) (norm_nonneg _)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, ofLp_multidimActEuclid, NeuralNetwork.multidimAct_apply,
        ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hcl.le (abs_nonneg _)) (hlow (z.ofLp i)) 2
    rw [h0, norm_zero] at hlow_e
    have hz_pos : 0 < c_l * ‖z‖ := mul_pos hcl (norm_pos_iff.mpr hz)
    linarith
  have hid_bdd : BddAbove (sensitivitySet (id : EuclideanSpace ℝ (Fin n) → _)) :=
    ⟨1, fun _ ⟨_, _, _, _, hc⟩ ↦ hc ▸ relativeSensitivity_id _ _⟩
  have hid_cond : mapCondNumber (id : EuclideanSpace ℝ (Fin n) → _) ≤ 1 := by
    rw [mapCondNumber_def]
    rcases (sensitivitySet (id : EuclideanSpace ℝ (Fin n) → _)).eq_empty_or_nonempty
      with hempty | hne_s
    · simp [hempty]
    · exact csSup_le hne_s fun _ ⟨_, _, _, _, hc⟩ ↦ hc ▸ relativeSensitivity_id _ _
  have hunit_l : ∀ l ∈ layers, IsUnit l.1 := by
    intro l hl
    rcases List.mem_append.mp hl with hl1 | hl2
    · rcases List.mem_map.mp hl1 with ⟨W, hW, rfl⟩
      exact hunit W (List.dropLast_subset W_list hW)
    · simp only [List.mem_singleton] at hl2
      subst hl2
      exact hunit _ (List.getLast_mem hne)
  have hbdd_l : ∀ l ∈ layers, BddAbove (sensitivitySet l.2) := by
    intro l hl
    rcases List.mem_append.mp hl with hl1 | hl2
    · rcases List.mem_map.mp hl1 with ⟨W, _, rfl⟩
      exact hact.1
    · simp only [List.mem_singleton] at hl2
      subst hl2
      exact hid_bdd
  have hnz_l : ∀ l ∈ layers, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → l.2 z ≠ 0 := by
    intro l hl z hz
    rcases List.mem_append.mp hl with hl1 | hl2
    · rcases List.mem_map.mp hl1 with ⟨W, _, rfl⟩
      exact hact_nz z hz
    · simp only [List.mem_singleton] at hl2
      subst hl2
      exact hz
  have hbound := relativeSensitivity_network_bound layers hunit_l hbdd_l hnz_l hx δ
  have hw_eq : (layers.map (fun l ↦ l.1.l2CondNumber)).prod =
      (W_list.map Matrix.l2CondNumber).prod := by
    have hmap : layers.map (fun l ↦ l.1) = W_list := by
      simp [layers, List.map_append, List.map_map, Function.comp_def,
        List.dropLast_append_getLast hne]
    rw [← congrArg (List.map Matrix.l2CondNumber) hmap, List.map_map]
    rfl
  have hσ_le : (layers.map (fun l ↦ mapCondNumber l.2)).prod ≤
      (c_u / c_l) ^ W_list.dropLast.length := by
    have hmap2 : layers.map (fun l ↦ mapCondNumber l.2) =
        List.replicate W_list.dropLast.length
          (mapCondNumber (multidimActEuclid a (n := n))) ++
            [mapCondNumber (id : EuclideanSpace ℝ (Fin n) → _)] := by
      simp [layers, List.map_append, List.map_map, Function.comp_def, List.map_const']
    rw [hmap2, List.prod_append, List.prod_replicate, List.prod_singleton]
    have hpow_le : (mapCondNumber (multidimActEuclid a (n := n))) ^ W_list.dropLast.length ≤
        (c_u / c_l) ^ W_list.dropLast.length :=
      pow_le_pow_left₀ (mapCondNumber_nonneg _) hact.2 _
    have hmul := mul_le_mul hpow_le hid_cond (mapCondNumber_nonneg _)
      (pow_nonneg (div_nonneg hcu hcl.le) _)
    simpa only [mul_one] using hmul
  have hw_nonneg : 0 ≤ (W_list.map Matrix.l2CondNumber).prod :=
    List.prod_nonneg fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨W, _, rfl⟩
      exact Matrix.l2CondNumber_nonneg W
  exact hbound.trans (by rw [hw_eq]; exact mul_le_mul_of_nonneg_left hσ_le hw_nonneg)

end MultiLayerNetwork

end Papers.arxiv_2505_08022
