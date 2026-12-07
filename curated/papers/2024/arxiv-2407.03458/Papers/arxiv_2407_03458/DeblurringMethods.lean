module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinethemba Neliswa Mamba, Pawel
   Danielewicz, "Analysis of Iterative Deblurring: No Explicit Noise", arXiv:2407.03458,
   https://arxiv.org/abs/2407.03458. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Landweber
public import PaperLib.NumericalAnalysis.LinearAlgebra.RichardsonLucy
public import Papers.arxiv_2407_03458.NormalEqAndSVD

/-!
# Iterative and Spectral Deblurring Methods (Section 3)

Formalization of the classical Richardson–Lucy (RL), 1D total-variation regularized RL (TV-RL),
Landweber (LW), Tikhonov-damped Landweber, truncated singular-value decomposition (SVD), and
amplification sensitivity equations from Section 3 (`Deblurring Methods`) of Sinethemba Neliswa
Mamba and Pawel Danielewicz, *Analysis of Iterative Deblurring: No Explicit Noise*
(`a_draft.tex`, arXiv:2407.03458, revision dated 2025-11-04):

1. **Classical Richardson–Lucy iteration** (Subsection 3.1, Eqs. `\eqref{eq:RLiteration}`,
   `\eqref{eq:RLamplification}`): `rlAmp_eq_sum_of_isProbConserving`,
   `rlIter_nonneg_and_sum_eq`, `rlIter_zero_pinning`, and
   `rlIter_grayscale_mem_Icc_of_unique_consistent`.
2. **1D TV-regularized Richardson–Lucy** (Subsection 3.1, Eqs. `\eqref{tt}`, `\eqref{eq:I=}`):
   `tvRegFactor`, `regRLStep`, `regRLIter`, `tvRegFactor_zero`, `regRLIter_zero_param`,
   `tvRegFactor_pos`, `regRLIter_nonneg`, `regRLIter_pos`, and
   `tvRegFactor_altVec_seesaw_suppression`.
3. **Landweber and Tikhonov-damped Landweber** (Subsection 3.2, Eqs. `\eqref{func:min}`–
   `a_draft.tex:408`): `lwStep_eq_self_iff_normalEq`, `lwIter_nullspace_persistence`,
   `lwIter_tendsto_pinv_of_orthogonal`, `dampedLWIter_nullspace_suppression`, and
   `dampedLWIter_tendsto_tikhonov`.
4. **Truncated SVD deblurring** (Subsection 3.3, Eqs. `\eqref{func:minm}`–`\eqref{eq:SVD0}`):
   `svdTruncatedMatrix`, `svdTruncatedVector`, `svdDeblurVec`,
   `dotProduct_col_V_svdDeblurVec`, `isLeastSquaresSol_svdTruncatedMatrix`,
   `svdDeblurVec_eq_svdDeblurVec_truncated`, and `svdDeblurVec_eq_pinv_of_rank`.
5. **Amplification-factor sensitivity to singular modes** (Subsection 3.5, `a_draft.tex:496–498`):
   `rlAmp_mode_deriv_proportional_to_sigma` and `rlAmp_mode_deriv_eq_zero_of_ker`.

## Main declarations

- **Classical & TV-regularized RL**: `Papers.arxiv_2407_03458.rlAmp_eq_sum_of_isProbConserving`,
  `Papers.arxiv_2407_03458.rlIter_nonneg_and_sum_eq`,
  `Papers.arxiv_2407_03458.rlIter_zero_pinning`,
  `Papers.arxiv_2407_03458.rlIter_grayscale_mem_Icc_of_unique_consistent`,
  `Papers.arxiv_2407_03458.tvRegFactor`, `Papers.arxiv_2407_03458.regRLStep`,
  `Papers.arxiv_2407_03458.regRLIter`, `Papers.arxiv_2407_03458.regRLIter_zero_param`,
  `Papers.arxiv_2407_03458.regRLIter_nonneg`, `Papers.arxiv_2407_03458.regRLIter_pos`,
  `Papers.arxiv_2407_03458.tvRegFactor_altVec_seesaw_suppression`.
- **Landweber & Tikhonov Landweber**:
  `Papers.arxiv_2407_03458.lwStep_eq_self_iff_normalEq`,
  `Papers.arxiv_2407_03458.lwIter_nullspace_persistence`,
  `Papers.arxiv_2407_03458.lwIter_tendsto_pinv_of_orthogonal`,
  `Papers.arxiv_2407_03458.dampedLWIter_nullspace_suppression`,
  `Papers.arxiv_2407_03458.dampedLWIter_tendsto_tikhonov`.
- **Truncated SVD & sensitivity**: `Papers.arxiv_2407_03458.svdTruncatedMatrix`,
  `Papers.arxiv_2407_03458.svdTruncatedVector`, `Papers.arxiv_2407_03458.svdDeblurVec`,
  `Papers.arxiv_2407_03458.dotProduct_col_V_svdDeblurVec`,
  `Papers.arxiv_2407_03458.isLeastSquaresSol_svdTruncatedMatrix`,
  `Papers.arxiv_2407_03458.svdDeblurVec_eq_svdDeblurVec_truncated`,
  `Papers.arxiv_2407_03458.svdDeblurVec_eq_pinv_of_rank`,
  `Papers.arxiv_2407_03458.rlAmp_mode_deriv_proportional_to_sigma`,
  `Papers.arxiv_2407_03458.rlAmp_mode_deriv_eq_zero_of_ker`.

## Source correspondence

- `a_draft.tex`, Section 3:
  - Eqs. `\eqref{eq:RLiteration}`–`\eqref{eq:RLamplification}` (`:324–332`):
    `rlAmp_eq_sum_of_isProbConserving`, `rlIter_nonneg_and_sum_eq`, `rlIter_zero_pinning`,
    `rlIter_grayscale_mem_Icc_of_unique_consistent`.
  - Eqs. `\eqref{tt}`–`\eqref{eq:I=}` (`:336–353`): `tvRegFactor`, `regRLStep`, `regRLIter`,
    `regRLIter_zero_param`, `regRLIter_nonneg`, `regRLIter_pos`,
    `tvRegFactor_altVec_seesaw_suppression`.
  - Eqs. `\eqref{func:min}`–`a_draft.tex:408` (`:393–408`): `lwStep_eq_self_iff_normalEq`,
    `lwIter_nullspace_persistence`, `lwIter_tendsto_pinv_of_orthogonal`,
    `dampedLWIter_nullspace_suppression`, `dampedLWIter_tendsto_tikhonov`.
  - Eqs. `\eqref{func:minm}`–`\eqref{eq:SVD0}` (`:432–457`): `svdTruncatedMatrix`,
    `svdTruncatedVector`, `svdDeblurVec`, `dotProduct_col_V_svdDeblurVec`,
    `isLeastSquaresSol_svdTruncatedMatrix`, `svdDeblurVec_eq_svdDeblurVec_truncated`,
    `svdDeblurVec_eq_pinv_of_rank`.
  - Eq. `a_draft.tex:496–498`: `rlAmp_mode_deriv_proportional_to_sigma`,
    `rlAmp_mode_deriv_eq_zero_of_ker`.

## Formalization Notes

- `a_draft.tex:343–348`: Eq. `\eqref{eq:I=}` writes `1 / (1 - Λ div(∇f/|∇f|))` with piecewise RHS
  `1 / (1 ∓ Λ)` (absorbing the 1D discrete divergence factor of `2` into `Λ`) and shorthand
  `f_{[(i-1) \mathrm{mod} n], [(i+1) \mathrm{mod} n]}` for simultaneous strict local extremum,
  formalized in `tvRegFactor` and `tvRegFactor_ne_unscaled_curvature_at_min` (see
  `README.md#formalization-notes`).
- `a_draft.tex:459`: the operational space dimension of `fiveBinMatrix 12` is `rank = 9` rather than
  `8` (see `NormalEqAndSVD.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2407_03458

/-! ### 1. Classical Richardson–Lucy Iteration -/

section ClassicalRL

/-- For any probability-conserving blurring matrix (`q_i = 1`), the Richardson–Lucy amplification
factor `\eqref{eq:RLamplification}` reduces to `A_i = ∑ j, T j i * (g j / (T *ᵥ f) j)`. -/
theorem rlAmp_eq_sum_of_isProbConserving {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hprob : isProbConserving T) (g f : Fin n → ℝ) (i : Fin n) :
    T.richardsonLucyAmp g f i = ∑ j : Fin n, T j i * (g j / (T *ᵥ f) j) := by
  rw [Matrix.richardsonLucyAmp_apply, hprob i, inv_one, one_mul]

/-- Nonnegativity preservation and total-intensity conservation along classical Richardson–Lucy
iterations `\eqref{eq:RLiteration}` for a probability-conserving matrix `T`. -/
theorem rlIter_nonneg_and_sum_eq {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ j i, 0 ≤ T j i) (hprob : isProbConserving T)
    {g f₀ : Fin n → ℝ} (hg : ∀ j, 0 ≤ g j) (hf₀ : ∀ i, 0 ≤ f₀ i)
    (hobs : ∀ k : ℕ, ∀ j, g j ≠ 0 → (T *ᵥ T.richardsonLucyIter g f₀ k) j ≠ 0) (k : ℕ) :
    (∀ i, 0 ≤ T.richardsonLucyIter g f₀ k i) ∧
      ∑ i : Fin n, T.richardsonLucyIter g f₀ (k + 1) i = ∑ j : Fin n, g j := by
  refine ⟨fun i ↦ Matrix.richardsonLucyIter_nonneg hnn hg hf₀ k i, ?_⟩
  rw [Matrix.richardsonLucyIter_succ]
  have hsum := Matrix.sum_colMass_mul_richardsonLucyStep
    (T := T) (g := g) (f := T.richardsonLucyIter g f₀ k)
    (fun i ↦ by rw [hprob i]; exact one_ne_zero) (hobs k)
  have hprob' : ∀ i, T.colMass i = 1 := hprob
  simp only [hprob', one_mul] at hsum
  exact hsum

/-- Boundary zero-pinning of classical Richardson–Lucy: any pixel with `f₀ i = 0` stays `0` at every
step `k`. -/
theorem rlIter_zero_pinning {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℝ) (g : m → ℝ) {f₀ : n → ℝ} {i : n} (hf₀ : f₀ i = 0) (k : ℕ) :
    T.richardsonLucyIter g f₀ k i = 0 :=
  Matrix.richardsonLucyIter_eq_zero_of_eq_zero hf₀ k

/-- Global restoration and `[0, 1]` grayscale invariance of classical Richardson–Lucy for a
probability-conserving kernel `T` when `F` is the unique nonnegative preimage of `g = T *ᵥ F` with
total intensity `∑ i, F i ≤ 1`. -/
theorem rlIter_grayscale_mem_Icc_of_unique_consistent {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ j i, 0 ≤ T j i) (hprob : isProbConserving T)
    {F f₀ : Fin n → ℝ} (hF_nn : ∀ i, 0 ≤ F i) (hF_sum : ∑ i : Fin n, F i ≤ 1)
    (hf₀ : ∀ i, 0 < f₀ i)
    (huniq : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) → T *ᵥ f = T *ᵥ F → f = F) :
    Tendsto (T.richardsonLucyIter (T *ᵥ F) f₀) atTop (𝓝 F) ∧
      ∀ k : ℕ, ∀ i : Fin n, T.richardsonLucyIter (T *ᵥ F) f₀ (k + 1) i ∈ Set.Icc (0 : ℝ) 1 := by
  have hcol : ∀ i : Fin n, 0 < T.colMass i := fun i ↦ by rw [hprob i]; exact zero_lt_one
  refine ⟨Matrix.tendsto_richardsonLucyIter_of_unique_nonneg_mulVec_of_pos
    hnn hcol hF_nn hf₀ huniq, fun k i ↦ ?_⟩
  have hg_nn : ∀ j, 0 ≤ (T *ᵥ F) j :=
    fun j ↦ Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ mul_nonneg (hnn j l) (hF_nn l)
  have hfk_nn := Matrix.richardsonLucyIter_nonneg hnn hg_nn (fun l ↦ (hf₀ l).le) (k + 1)
  refine ⟨hfk_nn i, ?_⟩
  have hmass : ∑ l : Fin n, T.richardsonLucyIter (T *ᵥ F) f₀ (k + 1) l = ∑ l : Fin n, F l := by
    have hc := Matrix.sum_colMass_mul_richardsonLucyIter_succ_of_consistent
      hnn hcol hF_nn (fun l ↦ (hf₀ l).le) (fun l _ ↦ hf₀ l) k
    have hprob' : ∀ l, T.colMass l = 1 := hprob
    simp only [hprob', one_mul, sum_mulVec_of_isProbConserving hprob] at hc
    exact hc
  calc T.richardsonLucyIter (T *ᵥ F) f₀ (k + 1) i
      ≤ ∑ l : Fin n, T.richardsonLucyIter (T *ᵥ F) f₀ (k + 1) l :=
        Finset.single_le_sum (fun l _ ↦ hfk_nn l) (Finset.mem_univ i)
    _ = ∑ l : Fin n, F l := hmass
    _ ≤ 1 := hF_sum

end ClassicalRL

/-! ### 2. 1D Total-Variation Regularized Richardson–Lucy -/

section RegularizedRL

/-- One-dimensional cyclic total-variation regularization factor `I_i^{(k)}` of Eq. `\eqref{eq:I=}`:
`1 / (1 - Λ)` at strict local minima (`f_i < f_{i-1}` and `f_i < f_{i+1}`), `1 / (1 + Λ)` at
strict local maxima (`f_i > f_{i-1}` and `f_i > f_{i+1}`), and `1` otherwise. -/
noncomputable def tvRegFactor {n : ℕ} [NeZero n] (lam : ℝ) (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  if f i < f (i - 1) ∧ f i < f (i + 1) then 1 / (1 - lam)
  else if f (i - 1) < f i ∧ f (i + 1) < f i then 1 / (1 + lam)
  else 1

@[simp, grind =]
theorem tvRegFactor_apply {n : ℕ} [NeZero n] (lam : ℝ) (f : Fin n → ℝ) (i : Fin n) :
    tvRegFactor lam f i =
      if f i < f (i - 1) ∧ f i < f (i + 1) then 1 / (1 - lam)
      else if f (i - 1) < f i ∧ f (i + 1) < f i then 1 / (1 + lam)
      else 1 :=
  rfl

/-- Single step of 1D TV-regularized Richardson–Lucy iteration `\eqref{tt}`:
`f_i^{(k+1)} = A_i^{(k)} I_i^{(k)} f_i^{(k)}`. -/
noncomputable def regRLStep {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (lam : ℝ) (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  T.richardsonLucyAmp g f i * tvRegFactor lam f i * f i

@[simp, grind =]
theorem regRLStep_apply {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (lam : ℝ) (f : Fin n → ℝ) (i : Fin n) :
    regRLStep T g lam f i = T.richardsonLucyAmp g f i * tvRegFactor lam f i * f i :=
  rfl

/-- Iterated 1D TV-regularized Richardson–Lucy sequence initialized at `f₀`. -/
noncomputable def regRLIter {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (lam : ℝ) (f₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => f₀
  | k + 1 => regRLStep T g lam (regRLIter T g lam f₀ k)

@[simp, grind =]
theorem regRLIter_zero {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (lam : ℝ) (f₀ : Fin n → ℝ) :
    regRLIter T g lam f₀ 0 = f₀ :=
  rfl

@[simp, grind =]
theorem regRLIter_succ {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (lam : ℝ) (f₀ : Fin n → ℝ) (k : ℕ) :
    regRLIter T g lam f₀ (k + 1) = regRLStep T g lam (regRLIter T g lam f₀ k) :=
  rfl

/-- At `Λ = 0`, the TV regularization factor is identically `1`. -/
theorem tvRegFactor_zero {n : ℕ} [NeZero n] (f : Fin n → ℝ) (i : Fin n) :
    tvRegFactor 0 f i = 1 := by
  simp [tvRegFactor]

/-- At `Λ = 0`, `regRLStep` reduces identically to classical `Matrix.richardsonLucyStep`. -/
theorem regRLStep_zero {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (f : Fin n → ℝ) :
    regRLStep T g 0 f = T.richardsonLucyStep g f := by
  ext i
  simp [regRLStep, Matrix.richardsonLucyStep_apply]

/-- At `Λ = 0`, `regRLIter` coincides at every step `k` with classical
`Matrix.richardsonLucyIter`. -/
theorem regRLIter_zero_param {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (f₀ : Fin n → ℝ) (k : ℕ) :
    regRLIter T g 0 f₀ k = T.richardsonLucyIter g f₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [regRLIter_succ, Matrix.richardsonLucyIter_succ, ih, regRLStep_zero]

/-- For `0 ≤ Λ < 1`, `tvRegFactor lam f i` is strictly positive and bracketed by
`[1 / (1 + Λ), 1 / (1 - Λ)]`. -/
theorem tvRegFactor_pos_and_bounds {n : ℕ} [NeZero n] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam < 1) (f : Fin n → ℝ) (i : Fin n) :
    0 < tvRegFactor lam f i ∧
      1 / (1 + lam) ≤ tvRegFactor lam f i ∧
      tvRegFactor lam f i ≤ 1 / (1 - lam) := by
  have hp1 : 0 < 1 + lam := by linarith
  have hm1 : 0 < 1 - lam := by linarith
  rw [tvRegFactor_apply]
  split_ifs
  · refine ⟨div_pos zero_lt_one hm1, ?_, le_rfl⟩
    rw [div_le_div_iff₀ hp1 hm1]; linarith
  · refine ⟨div_pos zero_lt_one hp1, le_rfl, ?_⟩
    rw [div_le_div_iff₀ hp1 hm1]; linarith
  · refine ⟨zero_lt_one, ?_, ?_⟩
    · rw [div_le_one hp1]; linarith
    · rw [one_le_div hm1]; linarith

/-- Nonnegativity preservation of `regRLIter` for `0 ≤ Λ < 1`. -/
theorem regRLIter_nonneg {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ j i, 0 ≤ T j i) {g f₀ : Fin n → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hf₀ : ∀ i, 0 ≤ f₀ i) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (k : ℕ) (i : Fin n) :
    0 ≤ regRLIter T g lam f₀ k i := by
  induction k generalizing i with
  | zero => exact hf₀ i
  | succ k ih =>
    rw [regRLIter_succ, regRLStep]
    exact mul_nonneg
      (mul_nonneg (Matrix.richardsonLucyAmp_nonneg hnn hg ih i)
        (tvRegFactor_pos_and_bounds h0 h1 _ i).1.le)
      (ih i)

/-- Strict positivity preservation of `regRLIter` for `0 ≤ Λ < 1`. -/
theorem regRLIter_pos {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ j i, 0 ≤ T j i) {g f₀ : Fin n → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hsupp : ∀ i, ∃ j, 0 < T j i ∧ 0 < g j) (hf₀ : ∀ i, 0 < f₀ i)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (k : ℕ) (i : Fin n) :
    0 < regRLIter T g lam f₀ k i := by
  induction k generalizing i with
  | zero => exact hf₀ i
  | succ k ih =>
    rw [regRLIter_succ, regRLStep]
    exact mul_pos
      (mul_pos (Matrix.richardsonLucyAmp_pos hnn hg ih (hsupp i))
        (tvRegFactor_pos_and_bounds h0 h1 _ i).1)
      (ih i)

/-- Seesaw suppression mechanism (`a_draft.tex:352`): on an even ring `n ≥ 4`, for a constant
background perturbed by `δ • altVec n` (`δ > 0`) and `0 < Λ < 1`, `tvRegFactor` equals
`1 / (1 + Λ) < 1` at even crests and `1 / (1 - Λ) > 1` at odd troughs. -/
theorem tvRegFactor_altVec_seesaw_suppression {n : ℕ} [NeZero n] (hn : Even n) (hn4 : 4 ≤ n)
    (c : ℝ) {δ lam : ℝ} (hδ : 0 < δ) (h0 : 0 < lam) (h1 : lam < 1) (i : Fin n) :
    let f : Fin n → ℝ := constVec n c + δ • altVec n
    (Even (i : ℕ) → tvRegFactor lam f i = 1 / (1 + lam) ∧ tvRegFactor lam f i < 1) ∧
      (Odd (i : ℕ) → tvRegFactor lam f i = 1 / (1 - lam) ∧ 1 < tvRegFactor lam f i) := by
  intro f
  obtain ⟨m, rfl⟩ := hn
  have hi := i.isLt
  have hone : ((1 : Fin (m + m)).val) = 1 :=
    Nat.mod_eq_of_lt (show 1 < m + m by omega)
  have hval_p1 : (i + 1 : Fin (m + m)).val = if i.val + 1 < m + m then i.val + 1 else 0 := by
    rw [Fin.val_add, hone]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : i.val + 1 = m + m := by omega
      rw [this, Nat.mod_self]
  have hval_m1 : (i - 1 : Fin (m + m)).val = if 1 ≤ i.val then i.val - 1 else m + m - 1 := by
    rw [Fin.sub_def, hone]
    dsimp only
    split_ifs with h
    · rw [show m + m - 1 + i.val = (i.val - 1) + (m + m) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [show m + m - 1 + i.val = m + m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hpar_flip : (i + 1 : Fin (m + m)).val % 2 ≠ i.val % 2 ∧
      (i - 1 : Fin (m + m)).val % 2 ≠ i.val % 2 := by
    rw [hval_p1, hval_m1]; split_ifs <;> omega
  refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · have hfi : f i = c + δ := by
      simp [f, constVec_apply, altVec_apply, heven.neg_one_pow]
    have hp_odd : Odd (i + 1 : Fin (m + m)).val :=
      Nat.odd_iff.mpr (by have := Nat.even_iff.mp heven; omega)
    have hm_odd : Odd (i - 1 : Fin (m + m)).val :=
      Nat.odd_iff.mpr (by have := Nat.even_iff.mp heven; omega)
    have hfp : f (i + 1) = c - δ := by
      simp [f, constVec_apply, altVec_apply, hp_odd.neg_one_pow]; ring
    have hfm : f (i - 1) = c - δ := by
      simp [f, constVec_apply, altVec_apply, hm_odd.neg_one_pow]; ring
    have hnotmin : ¬ (f i < f (i - 1) ∧ f i < f (i + 1)) := by rintro ⟨hlt, _⟩; linarith
    have hmax : f (i - 1) < f i ∧ f (i + 1) < f i := ⟨by linarith, by linarith⟩
    simp only [tvRegFactor_apply, hnotmin, hmax, and_self, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  · have hfi : f i = c - δ := by
      simp [f, constVec_apply, altVec_apply, hodd.neg_one_pow]; ring
    have hp_even : Even (i + 1 : Fin (m + m)).val :=
      Nat.even_iff.mpr (by have := Nat.odd_iff.mp hodd; omega)
    have hm_even : Even (i - 1 : Fin (m + m)).val :=
      Nat.even_iff.mpr (by have := Nat.odd_iff.mp hodd; omega)
    have hfp : f (i + 1) = c + δ := by
      simp [f, constVec_apply, altVec_apply, hp_even.neg_one_pow]
    have hfm : f (i - 1) = c + δ := by
      simp [f, constVec_apply, altVec_apply, hm_even.neg_one_pow]
    have hmin : f i < f (i - 1) ∧ f i < f (i + 1) := ⟨by linarith, by linarith⟩
    simp only [tvRegFactor_apply, hmin, and_self, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [one_lt_div (by linarith)]; linarith

/-- Counterexample witness to unscaled 1D discrete divergence normalization in Eq. `\eqref{eq:I=}`
(`a_draft.tex:343–348`): at a strict local minimum `i` (`Odd i`) of `constVec n c + δ • altVec n`
(`δ > 0`, `n ≥ 4` even), the unscaled divergence `+2` gives `1 / (1 - 2 * Λ)`, whereas the
piecewise RHS `tvRegFactor lam f i` evaluates to `1 / (1 - Λ) ≠ 1 / (1 - 2 * Λ)` for
`0 < Λ < 1 / 2`. -/
theorem tvRegFactor_ne_unscaled_curvature_at_min {n : ℕ} [NeZero n] (hn : Even n) (hn4 : 4 ≤ n)
    (c : ℝ) {δ lam : ℝ} (hδ : 0 < δ) (h0 : 0 < lam) (h2 : lam < 1 / 2)
    {i : Fin n} (hi : Odd (i : ℕ)) :
    1 / (1 - 2 * lam) ≠ tvRegFactor lam (constVec n c + δ • altVec n) i := by
  have h1 : lam < 1 := by linarith
  have htv := ((tvRegFactor_altVec_seesaw_suppression hn hn4 c hδ h0 h1 i).2 hi).1
  rw [htv]
  intro heq
  have hden : 1 - 2 * lam = 1 - lam := by
    have hinv := congrArg Inv.inv heq
    simpa only [one_div, inv_inv] using hinv
  linarith

end RegularizedRL

/-! ### 3. Landweber and Tikhonov-Damped Landweber Iteration -/

section LandweberMethods

/-- Fixed-point characterization of undamped Landweber iteration `\eqref{eq:LW_k1}`: for `β ≠ 0`,
`f` is fixed if and only if it solves the normal equations `(Tᵀ * T) *ᵥ f = Tᵀ *ᵥ g`. -/
theorem lwStep_eq_self_iff_normalEq {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℝ) (g : m → ℝ) {β : ℝ} (hβ : β ≠ 0) (f : n → ℝ) :
    T.landweberStep g β f = f ↔ (Tᵀ * T) *ᵥ f = Tᵀ *ᵥ g := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    T.landweberStep_eq_self_iff g hβ f

/-- Undamped Landweber iteration `\eqref{eq:LW_k1}` preserves arbitrary kernel components `w`
(`T *ᵥ w = 0`) in the initialization `f₀ + w` across all iterations `k` (`a_draft.tex:401`). -/
theorem lwIter_nullspace_persistence {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℝ) (g : m → ℝ) (β : ℝ) (f₀ : n → ℝ)
    {w : n → ℝ} (hw : T *ᵥ w = 0) (k : ℕ) :
    T.landweberIter g β (f₀ + w) k = T.landweberIter g β f₀ k + w :=
  T.landweberIter_add_of_mulVec_eq_zero g β f₀ hw k

open scoped Matrix.Norms.L2Operator in
/-- When `0 < β`, `β * ‖Tᵀ * T‖ < 2`, and the initial guess `f₀` is orthogonal to `ker T`
(in particular `f₀ = 0` or uniform `constVec`), undamped Landweber iteration converges to the
minimum-norm pseudoinverse solution `T.pinv *ᵥ g`. -/
theorem lwIter_tendsto_pinv_of_orthogonal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (T : Matrix m n ℝ) (g : m → ℝ) {β : ℝ} (hβ : 0 < β) (hstep : β * ‖Tᵀ * T‖ < 2)
    {f₀ : n → ℝ} (hf₀ : WithLp.toLp 2 f₀ ∈ (LinearMap.ker T.toEuclideanLin)ᗮ) :
    Tendsto (T.landweberIter g β f₀) atTop (𝓝 (T.pinv *ᵥ g)) := by
  have hstep' : β * ‖Tᴴ * T‖ < 2 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hstep
  exact T.tendsto_landweberIter_eq_pinv_of_mem_orthogonal g hβ hstep' hf₀

open scoped Matrix.Norms.L2Operator in
/-- Tikhonov-damped Landweber iteration (`a_draft.tex:408`) damps kernel perturbations
exponentially as `(1 - β * ε)^k`, converges to `T.tikhonovMatrix ε *ᵥ g` for
`0 < β < 2 / (‖Tᵀ * T‖ + ε)`, and uniquely minimizes the Tikhonov objective `\eqref{func:min_mod}`
`‖T *ᵥ f - g‖₂² + ε ‖f‖₂²`. -/
theorem dampedLWIter_nullspace_suppression_and_min {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (T : Matrix m n ℝ) (g : m → ℝ) {β ε : ℝ} (hβ : 0 < β)
    (hε : 0 < ε) (hstep : β < 2 / (‖Tᵀ * T‖ + ε)) (f₀ : n → ℝ) :
    (∀ {w : n → ℝ}, T *ᵥ w = 0 → ∀ k : ℕ,
      T.landweberDampedIter g β ε (f₀ + w) k =
        T.landweberDampedIter g β ε f₀ k + ((1 - β * ε) ^ k) • w) ∧
      Tendsto (T.landweberDampedIter g β ε f₀) atTop (𝓝 (T.tikhonovMatrix ε *ᵥ g)) ∧
      ∀ y : EuclideanSpace ℝ n,
        T.tikhonovObjective (WithLp.toLp 2 g) ε (WithLp.toLp 2 (T.tikhonovMatrix ε *ᵥ g)) ≤
          T.tikhonovObjective (WithLp.toLp 2 g) ε y := by
  classical
  have hstep' : β < 2 / (‖Tᴴ * T‖ + ε) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hstep
  refine ⟨fun hw k ↦ ?_, T.tendsto_landweberDampedIter_of_lt_div g hβ hε hstep' f₀, fun y ↦ ?_⟩
  · simpa using T.landweberDampedIter_add_of_mulVec_eq_zero g β ε f₀ hw k
  · have hlin : (T.tikhonovMatrix ε).toEuclideanLin (WithLp.toLp 2 g) =
        WithLp.toLp 2 (T.tikhonovMatrix ε *ᵥ g) := by
      simp [Matrix.toLpLin_apply]
    rw [← hlin]
    exact (T.isLeast_tikhonovObjective (WithLp.toLp 2 g) hε).2 ⟨y, rfl⟩

end LandweberMethods

/-! ### 4. Truncated SVD Deblurring and Amplification Mode Sensitivity -/

section TruncatedSVDAndSensitivity

/-- Rank-`m` truncated forward operator `T_m = ∑_{α < m} σ_α u_α v_αᵀ` of Eq. `a_draft.tex:438`. -/
noncomputable def svdTruncatedMatrix {n : ℕ} (S : Matrix.FullSVD n n) (m : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ α : Fin n,
    if (α : ℕ) < m then
      S.s (Fin.cast (min_self n).symm α) •
        Matrix.vecMulVec (fun i ↦ S.U i α) (fun j ↦ S.V j α)
    else 0

/-- Projected data vector `g_m = ∑_{α < m} g_α u_α` of Eq. `a_draft.tex:446`, where
`g_α = u_α ⬝ᵥ g`. -/
noncomputable def svdTruncatedVector {n : ℕ} (S : Matrix.FullSVD n n) (m : ℕ) (g : Fin n → ℝ) :
    Fin n → ℝ :=
  ∑ α : Fin n,
    if (α : ℕ) < m then dotProduct (fun i ↦ S.U i α) g • (fun i ↦ S.U i α) else 0

/-- Truncated SVD deblurred image `f^{SVD} = ∑_{α < m} (g_α / σ_α) v_α` of Eqs.
`\eqref{eq:SVDinverse}` and `\eqref{eq:SVD0}`. -/
noncomputable def svdDeblurVec {n : ℕ} (S : Matrix.FullSVD n n) (m : ℕ) (g : Fin n → ℝ) :
    Fin n → ℝ :=
  ∑ α : Fin n,
    if (α : ℕ) < m then
      (dotProduct (fun i ↦ S.U i α) g / S.s (Fin.cast (min_self n).symm α)) •
        (fun j ↦ S.V j α)
    else 0

theorem svdDeblurVec_def {n : ℕ} (S : Matrix.FullSVD n n) (m : ℕ) (g : Fin n → ℝ) :
    svdDeblurVec S m g =
      ∑ α : Fin n,
        if (α : ℕ) < m then
          (dotProduct (fun i ↦ S.U i α) g / S.s (Fin.cast (min_self n).symm α)) •
            (fun j ↦ S.V j α)
        else 0 :=
  rfl

/-- Right singular-vector expansion coefficients of `svdDeblurVec S m g` satisfy
`f_α = g_α / σ_α` for `α < m` (`\eqref{eq:SVDinverse}`) and `f_α = 0` for `m ≤ α < n`
(`\eqref{eq:SVD0}`). -/
theorem dotProduct_col_V_svdDeblurVec {n : ℕ} {S : Matrix.FullSVD n n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsFullSVD T) (m : ℕ) (g : Fin n → ℝ) (α : Fin n) :
    dotProduct (fun j ↦ S.V j α) (svdDeblurVec S m g) =
      if (α : ℕ) < m then
        dotProduct (fun i ↦ S.U i α) g / S.s (Fin.cast (min_self n).symm α)
      else 0 := by
  have hVgram : S.Vᵀ * S.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hS.2.1
  rw [svdDeblurVec, dotProduct_sum, Finset.sum_eq_single α]
  · split_ifs with hlt
    · rw [dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct (fun j ↦ S.V j α) (fun j ↦ S.V j α) = 1 := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
          dotProduct] using congrFun (congrFun hVgram α) α
      rw [hdot, mul_one]
    · exact dotProduct_zero _
  · intro β _ hβα
    split_ifs with hlt
    · rw [dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct (fun j ↦ S.V j α) (fun j ↦ S.V j β) = 0 := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hβα.symm,
          ↓reduceIte, dotProduct] using congrFun (congrFun hVgram α) β
      rw [hdot, mul_zero]
    · exact dotProduct_zero _
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Forward action of the rank-`m` truncated matrix `T_m` on `svdDeblurVec S m g` reproduces
`g_m = svdTruncatedVector S m g` whenever all retained singular values `α < m` are nonzero. -/
theorem svdTruncatedMatrix_mulVec_svdDeblurVec {n : ℕ} {S : Matrix.FullSVD n n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsFullSVD T) {m : ℕ}
    (hs_pos : ∀ α : Fin n, (α : ℕ) < m → 0 < S.s (Fin.cast (min_self n).symm α))
    (g : Fin n → ℝ) :
    svdTruncatedMatrix S m *ᵥ svdDeblurVec S m g = svdTruncatedVector S m g := by
  ext i
  simp only [svdTruncatedMatrix, svdTruncatedVector, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with hlt
  · have hσ := (hs_pos α hlt).ne'
    have hcoeff : dotProduct (fun j ↦ S.V j α) (svdDeblurVec S m g) =
        dotProduct (fun k ↦ S.U k α) g / S.s (Fin.cast (min_self n).symm α) := by
      simp only [dotProduct_col_V_svdDeblurVec hS m g α, hlt, ↓reduceIte]
    have hvec :
        ((S.s (Fin.cast (min_self n).symm α) •
          Matrix.vecMulVec (fun k ↦ S.U k α) (fun j ↦ S.V j α)) *ᵥ svdDeblurVec S m g) i =
        (S.s (Fin.cast (min_self n).symm α) *
          dotProduct (fun j ↦ S.V j α) (svdDeblurVec S m g)) * S.U i α := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvec, hcoeff]
    field_simp [hσ]
    rfl
  · simp

/-- `svdDeblurVec S m g` solves the normal equations for the truncated operator `T_m` and hence
is a Euclidean least-squares minimizer of `\eqref{func:minm}` `‖g - T_m *ᵥ f‖₂`. -/
theorem isLeastSquaresSol_svdTruncatedMatrix {n : ℕ} {S : Matrix.FullSVD n n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsFullSVD T) {m : ℕ}
    (hs_pos : ∀ α : Fin n, (α : ℕ) < m → 0 < S.s (Fin.cast (min_self n).symm α))
    (g : Fin n → ℝ) :
    (svdTruncatedMatrix S m).IsLeastSquaresSol (WithLp.toLp 2 g)
      (WithLp.toLp 2 (svdDeblurVec S m g)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← Matrix.mulVec_mulVec, svdTruncatedMatrix_mulVec_svdDeblurVec hS hs_pos g]
  ext j
  simp only [svdTruncatedMatrix, Matrix.transpose_sum, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with hlt
  · have hUgram : S.Uᵀ * S.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hS.1
    have hUdot : dotProduct (fun i ↦ S.U i α) (fun i ↦ S.U i α) = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        dotProduct] using congrFun (congrFun hUgram α) α
    have hL :
        (((S.s (Fin.cast (min_self n).symm α) •
          Matrix.vecMulVec (fun i ↦ S.U i α) (fun j ↦ S.V j α))ᵀ) *ᵥ
            (dotProduct (fun i ↦ S.U i α) g • (fun i ↦ S.U i α))) j =
        S.s (Fin.cast (min_self n).symm α) * dotProduct (fun i ↦ S.U i α) g *
          dotProduct (fun i ↦ S.U i α) (fun i ↦ S.U i α) * S.V j α := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hR :
        (((S.s (Fin.cast (min_self n).symm α) •
          Matrix.vecMulVec (fun i ↦ S.U i α) (fun j ↦ S.V j α))ᵀ) *ᵥ g) j =
        S.s (Fin.cast (min_self n).symm α) * dotProduct (fun i ↦ S.U i α) g * S.V j α := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [svdTruncatedVector, Matrix.mulVec_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single α]
    · simp only [hlt, ↓reduceIte]
      rw [hL, hR, hUdot, mul_one]
    · intro β _ hβα
      split_ifs with hltβ
      · have hUorth : ∑ i : Fin n, S.U i α * S.U i β = 0 := by
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hβα.symm,
            ↓reduceIte] using congrFun (congrFun hUgram α) β
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        have hfact :
            ∑ i : Fin n, S.s (Fin.cast (min_self n).symm α) * (S.U i α * S.V j α) *
                ((∑ x : Fin n, S.U x β * g x) * S.U i β) =
              S.s (Fin.cast (min_self n).symm α) * (∑ x : Fin n, S.U x β * g x) * S.V j α *
                ∑ i : Fin n, S.U i α * S.U i β := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfact, hUorth, mul_zero]
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp

/-- Equivalence of Eqs. `\eqref{func:minm}` and `\eqref{funcm:minmm}`: truncated SVD deblurring of
`g` coincides identically with truncated SVD deblurring of the projected data `g_m`. -/
theorem svdDeblurVec_eq_svdDeblurVec_truncated {n : ℕ} {S : Matrix.FullSVD n n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsFullSVD T) (m : ℕ) (g : Fin n → ℝ) :
    svdDeblurVec S m (svdTruncatedVector S m g) = svdDeblurVec S m g := by
  have hUgram : S.Uᵀ * S.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hS.1
  rw [svdDeblurVec, svdDeblurVec]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with hlt
  · congr 2
    rw [svdTruncatedVector, dotProduct_sum, Finset.sum_eq_single α]
    · simp only [hlt, ↓reduceIte, dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct (fun i ↦ S.U i α) (fun i ↦ S.U i α) = 1 := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
          dotProduct] using congrFun (congrFun hUgram α) α
      rw [hdot, mul_one]
    · intro β _ hβα
      split_ifs with hltβ
      · rw [dotProduct_smul, smul_eq_mul]
        have hdot : dotProduct (fun i ↦ S.U i α) (fun i ↦ S.U i β) = 0 := by
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hβα.symm,
            ↓reduceIte, dotProduct] using congrFun (congrFun hUgram α) β
        rw [hdot, mul_zero]
      · exact dotProduct_zero _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rfl

/-- When the operational space is maximal (`m = rank T`, so all `α < m` have `σ_α > 0` and all
`α ≥ m` have `σ_α = 0`), truncated SVD deblurring `svdDeblurVec S m g` coincides identically with
the Moore–Penrose pseudoinverse solution `T.pinv *ᵥ g` (`a_draft.tex:459`). -/
theorem svdDeblurVec_eq_pinv_of_rank {n : ℕ} {S : Matrix.FullSVD n n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsFullSVD T) {m : ℕ}
    (hs_pos : ∀ α : Fin n, (α : ℕ) < m → 0 < S.s (Fin.cast (min_self n).symm α))
    (hs_zero : ∀ α : Fin n, m ≤ (α : ℕ) → S.s (Fin.cast (min_self n).symm α) = 0)
    (g : Fin n → ℝ) :
    svdDeblurVec S m g = T.pinv *ᵥ g := by
  have hnorm_eq : (Tᵀ * T) *ᵥ svdDeblurVec S m g = Tᵀ *ᵥ g := by
    have hTm : svdTruncatedMatrix S m = T := by
      have hT_modes : ∀ v : Fin n → ℝ, svdTruncatedMatrix S m *ᵥ v = T *ᵥ v := fun v ↦ by
        rw [mulVec_eq_sum_singular_modes hS v]
        ext i
        simp only [svdTruncatedMatrix, Matrix.sum_mulVec, Finset.sum_apply]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        split_ifs with hlt
        · simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · simp [hs_zero α (Nat.not_lt.mp hlt)]
      ext i j
      simpa using congrFun (hT_modes (Pi.single j 1)) i
    have hls := isLeastSquaresSol_svdTruncatedMatrix hS hs_pos g
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, hTm] at hls
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hls
  have horth : WithLp.toLp 2 (svdDeblurVec S m g) ∈ (LinearMap.ker T.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw_zero : T *ᵥ w.ofLp = 0 := (WithLp.ofLp_injective 2).eq_iff.mpr hw
    have hinner : inner ℝ w (WithLp.toLp 2 (svdDeblurVec S m g)) =
        dotProduct w.ofLp (svdDeblurVec S m g) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, svdDeblurVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    split_ifs with hlt
    · rw [dotProduct_smul, smul_eq_mul]
      have hVdot : dotProduct w.ofLp (fun j ↦ S.V j α) = 0 := by
        have hcol := hS.toOrderedThinSVD.1.mulVec_col_V (Fin.cast (min_self n).symm α)
        simp only [Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s, Matrix.FullSVD.toThin_U,
          Matrix.submatrix_apply, id_eq] at hcol
        have hcastR :
            Fin.castLE (min_le_right n n) (Fin.cast (min_self n).symm α) = α := Fin.ext rfl
        simp only [hcastR] at hcol
        have h1 : dotProduct (T *ᵥ w.ofLp) (fun i ↦ S.U i α) =
            S.s (Fin.cast (min_self n).symm α) * dotProduct w.ofLp (fun j ↦ S.V j α) := by
          calc dotProduct (T *ᵥ w.ofLp) (fun i ↦ S.U i α)
              = dotProduct w.ofLp (Tᵀ *ᵥ (fun i ↦ S.U i α)) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                  dotProduct_comm]
            _ = dotProduct w.ofLp
                  (S.s (Fin.cast (min_self n).symm α) • (fun j ↦ S.V j α)) := by
                have hUcol := hS.toOrderedThinSVD.1.transpose_mulVec_col_U
                  (Fin.cast (min_self n).symm α)
                simp only [Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_s,
                  Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, id_eq, hcastR] at hUcol
                rw [hUcol]
            _ = S.s (Fin.cast (min_self n).symm α) * dotProduct w.ofLp (fun j ↦ S.V j α) := by
                rw [dotProduct_smul, smul_eq_mul]
        rw [hw_zero, zero_dotProduct] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (hs_pos α hlt).ne'
      rw [hVdot, mul_zero]
    · exact dotProduct_zero _
  let x := WithLp.toLp 2 (svdDeblurVec S m g)
  let x₀ := T.pinv.toEuclideanLin (WithLp.toLp 2 g)
  have horth_x : x ∈ (LinearMap.ker T.toEuclideanLin)ᗮ := horth
  have hsol1 : T.IsLeastSquaresSol (WithLp.toLp 2 g) x := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hnorm_eq
  have hker : x - x₀ ∈ LinearMap.ker T.toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub,
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hsol1,
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp (T.isLeastSquaresSol_pinv _),
      sub_self]
  have hinner0 : inner ℝ x (x - x₀) = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp horth_x (x - x₀) hker)
  have hpyth1 : ‖x‖ ^ 2 = ‖x₀‖ ^ 2 + ‖x - x₀‖ ^ 2 :=
    Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hsol1
  have hpyth2 : ‖x₀‖ ^ 2 = ‖x‖ ^ 2 + ‖x - x₀‖ ^ 2 := by
    have hsub : x₀ = x + -(x - x₀) := by abel
    have horth' : inner ℝ x (-(x - x₀)) = 0 := by rw [inner_neg_right, hinner0, neg_zero]
    calc ‖x₀‖ ^ 2 = ‖x + -(x - x₀)‖ ^ 2 := by rw [← hsub]
      _ = ‖x‖ ^ 2 + ‖-(x - x₀)‖ ^ 2 := by
          rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth']
      _ = ‖x‖ ^ 2 + ‖x - x₀‖ ^ 2 := by rw [norm_neg]
  have hdiff0 : x - x₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hx_eq : x = x₀ := sub_eq_zero.mp hdiff0
  have hx₀_vec : WithLp.ofLp x₀ = T.pinv *ᵥ g := by
    simp [x₀, Matrix.toLpLin_apply]
  calc svdDeblurVec S m g = WithLp.ofLp x := rfl
    _ = WithLp.ofLp x₀ := congrArg WithLp.ofLp hx_eq
    _ = T.pinv *ᵥ g := hx₀_vec

/-- Amplification-factor sensitivity to singular-mode perturbations (`a_draft.tex:496–498`):
along the `α`-th right singular vector `v_α`, the directional derivative `dA_i / df_α` is
proportional to the singular value `σ_α`. -/
theorem rlAmp_mode_deriv_proportional_to_sigma {n : ℕ} {S : Matrix.FullSVD n n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsFullSVD T)
    (g : Fin n → ℝ) {f₀ : Fin n → ℝ} (hf₀ : ∀ j, (T *ᵥ f₀) j ≠ 0) (α i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ S.V l α)) i)
      (-(S.s (Fin.cast (min_self n).symm α) / T.colMass i) *
        ∑ j, T j i * (g j / ((T *ᵥ f₀) j) ^ 2) * S.U j α) 0 :=
  hS.hasDerivAt_richardsonLucyAmp_col_V_sq g hf₀ α i

/-- Vanishing first-order amplification sensitivity along any null-space singular mode
(`σ_α = 0`). -/
theorem rlAmp_mode_deriv_eq_zero_of_ker {n : ℕ} {S : Matrix.FullSVD n n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsFullSVD T)
    (g : Fin n → ℝ) {f₀ : Fin n → ℝ} (hf₀ : ∀ j, (T *ᵥ f₀) j ≠ 0) {α : Fin n}
    (hs : S.s (Fin.cast (min_self n).symm α) = 0) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ S.V l α)) i) 0 0 :=
  hS.hasDerivAt_richardsonLucyAmp_col_V_sq_of_eq_zero g hf₀ hs i

end TruncatedSVDAndSensitivity

end Papers.arxiv_2407_03458
