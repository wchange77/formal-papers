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

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2407_03458.BlurringModels

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt

/-!
# Normal Equations, SVD Spectral Decomposition, and 12-Bin Spectrum (Section 2)

Formalization of the normal equations, singular-value spectral decomposition, positive-definiteness
criterion, and closed-form `12`-bin five-bin SVD from Section 2 (`Blurring Matrices and Their
Singular Value Decomposition`) of Sinethemba Neliswa Mamba and Pawel Danielewicz,
*Analysis of Iterative Deblurring: No Explicit Noise* (`a_draft.tex`,
arXiv:2407.03458, revision dated 2025-11-04):

1. **Normal equations and SVD outer-product decomposition**: `normalEqMatrix`,
   `normalEqMatrix_eq_sum_vecMulVec` (`\eqref{3}`), singular-vector expansions
   `eq_sum_dotProduct_col_V` and `mulVec_eq_sum_singular_modes` (`\eqref{al}` and `g_α = σ_α F_α`),
   `posDef_normalEqMatrix_iff_ker_eq_bot`, `posDef_normalEqMatrix_threeBinMatrix`, and
   counterexample `not_posDef_normalEqMatrix_fiveBinMatrix_twelve` for the singular five-bin matrix
   (`a_draft.tex:195`, Erratum 1).
2. **Fourier modes and explicit `12`-bin five-bin SVD**: `fiveBinQuadCosVec`,
   `fiveBinQuadSinVec`, `fiveBinTwelveKernel_basis_mem`, `centeredCosMode`, `centeredSinMode`,
   `fiveBinFourierEigenvalue`, `fiveBinMatrix_mulVec_centeredModes`,
   `fiveBinTwelveSingularValues`, `fiveBinTwelveV`, `fiveBinTwelveU`, `fiveBinTwelveFullSVD`,
   `isFullSVD_fiveBinTwelveFullSVD`, `fiveBinMatrix_twelve_rank` (`rank = 9`),
   `finrank_ker_fiveBinMatrix_twelve` (`dim ker = 3`), and `singularValues_fiveBinMatrix_twelve`.

## Main declarations

- **Normal equations & SVD**: `Papers.arxiv_2407_03458.normalEqMatrix`,
  `Papers.arxiv_2407_03458.normalEqMatrix_eq_sum_vecMulVec`,
  `Papers.arxiv_2407_03458.eq_sum_dotProduct_col_V`,
  `Papers.arxiv_2407_03458.mulVec_eq_sum_singular_modes`,
  `Papers.arxiv_2407_03458.dotProduct_col_U_mulVec_eq_mul_dotProduct_col_V`,
  `Papers.arxiv_2407_03458.posDef_normalEqMatrix_iff_ker_eq_bot`,
  `Papers.arxiv_2407_03458.posDef_normalEqMatrix_threeBinMatrix`,
  `Papers.arxiv_2407_03458.not_posDef_normalEqMatrix_fiveBinMatrix_twelve`.
- **Kernel basis & explicit `n = 12` SVD**:
  `Papers.arxiv_2407_03458.fiveBinQuadCosVec`, `Papers.arxiv_2407_03458.fiveBinQuadSinVec`,
  `Papers.arxiv_2407_03458.fiveBinTwelveKernel_basis_mem`,
  `Papers.arxiv_2407_03458.centeredCosMode`, `Papers.arxiv_2407_03458.centeredSinMode`,
  `Papers.arxiv_2407_03458.fiveBinFourierEigenvalue`,
  `Papers.arxiv_2407_03458.fiveBinMatrix_mulVec_centeredModes`,
  `Papers.arxiv_2407_03458.fiveBinTwelveSingularValues`,
  `Papers.arxiv_2407_03458.fiveBinTwelveV`, `Papers.arxiv_2407_03458.fiveBinTwelveU`,
  `Papers.arxiv_2407_03458.fiveBinTwelveFullSVD`,
  `Papers.arxiv_2407_03458.isFullSVD_fiveBinTwelveFullSVD`,
  `Papers.arxiv_2407_03458.fiveBinMatrix_twelve_rank`,
  `Papers.arxiv_2407_03458.finrank_ker_fiveBinMatrix_twelve`,
  `Papers.arxiv_2407_03458.singularValues_fiveBinMatrix_twelve`.

## Source correspondence

- `a_draft.tex`, Section 2:
  - Eqs. `\eqref{g}`–`\eqref{al}` (`:187–212`): `normalEqMatrix`,
    `normalEqMatrix_eq_sum_vecMulVec`, `eq_sum_dotProduct_col_V`, `mulVec_eq_sum_singular_modes`,
    `dotProduct_col_U_mulVec_eq_mul_dotProduct_col_V`.
  - Positive definiteness (`:195`): `posDef_normalEqMatrix_iff_ker_eq_bot`,
    `posDef_normalEqMatrix_threeBinMatrix`, `not_posDef_normalEqMatrix_fiveBinMatrix_twelve`.
  - Explicit `n = 12` kernel and SVD (`:216`, Figs. 2(b), 3): `fiveBinQuadCosVec`,
    `fiveBinQuadSinVec`, `fiveBinTwelveKernel_basis_mem`, `fiveBinMatrix_mulVec_centeredModes`,
    `fiveBinTwelveFullSVD`, `isFullSVD_fiveBinTwelveFullSVD`, `fiveBinMatrix_twelve_rank`,
    `finrank_ker_fiveBinMatrix_twelve`, `singularValues_fiveBinMatrix_twelve`.

## Formalization Notes

- `a_draft.tex:195` (`M = Tᵀ T` described as positive definite): formalized in
  `posDef_normalEqMatrix_iff_ker_eq_bot`, `posDef_normalEqMatrix_threeBinMatrix`, and
  `not_posDef_normalEqMatrix_fiveBinMatrix_twelve` (see `README.md#formalization-notes`).
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2407_03458

private lemma sum_fin_twelve_ns (f : Fin 12 → ℝ) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  ring

/-! ### 1. Normal Equations, SVD Spectral Form, and Positive-Definiteness Criterion -/

section NormalEqAndSVD

/-- Normal-equation Gram matrix `M = Tᵀ * T`. -/
def normalEqMatrix {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Tᵀ * T

theorem normalEqMatrix_def {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) :
    normalEqMatrix T = Tᵀ * T :=
  rfl

/-- Spectral outer-product decomposition of `M = Tᵀ * T` along a compact SVD `D.IsCompactSVD T`. -/
theorem normalEqMatrix_eq_sum_vecMulVec {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {T : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD T) :
    normalEqMatrix T =
      ∑ α : Fin r, (D.s α ^ 2) • Matrix.vecMulVec (fun j ↦ D.V j α) (fun j ↦ D.V j α) := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  rw [normalEqMatrix_def, hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  have hgram :
      D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ) =
        D.V * Matrix.diagonal (fun α ↦ D.s α ^ 2) * D.Vᵀ := by
    calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun α ↦ D.s α ^ 2) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3; funext α; exact (sq (D.s α)).symm
  rw [hgram]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- Right singular-vector basis expansion for any full SVD `S.IsFullSVD T`. -/
theorem eq_sum_dotProduct_col_V {m n : ℕ} {S : Matrix.FullSVD m n}
    {T : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsFullSVD T) (F : Fin n → ℝ) :
    F = ∑ α : Fin n, dotProduct (fun j ↦ S.V j α) F • (fun j ↦ S.V j α) := by
  have hVVt : S.V * S.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hS.2.1
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  have hcoord : ((S.V * S.Vᵀ) *ᵥ F) i = F i := by rw [hVVt, Matrix.one_mulVec]
  rw [← hcoord]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ j : Fin n, (∑ α : Fin n, S.V i α * S.V j α) * F j
      = ∑ j : Fin n, ∑ α : Fin n, (S.V j α * F j) * S.V i α := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ by ring
    _ = ∑ α : Fin n, (∑ j : Fin n, S.V j α * F j) * S.V i α := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [Finset.sum_mul]

/-- Forward action in singular-vector coordinates (`g_α = σ_α F_α`) for a square full SVD
`S.IsFullSVD T`. -/
theorem mulVec_eq_sum_singular_modes {n : ℕ} {S : Matrix.FullSVD n n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsFullSVD T) (F : Fin n → ℝ) :
    T *ᵥ F =
      ∑ α : Fin n,
        (S.s (Fin.cast (min_self n).symm α) * dotProduct (fun j ↦ S.V j α) F) •
          (fun i ↦ S.U i α) := by
  have hthin := hS.toOrderedThinSVD.1
  conv_lhs => rw [eq_sum_dotProduct_col_V hS F, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.mulVec_smul]
  have hcol := hthin.mulVec_col_V (Fin.cast (min_self n).symm α)
  simp only [Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s, Matrix.FullSVD.toThin_U,
    Matrix.submatrix_apply, id_eq] at hcol
  have hcast : ∀ k : Fin n, Fin.castLE (min_le_right n n) (Fin.cast (min_self n).symm α) = α :=
    fun _ ↦ Fin.ext rfl
  simp only [hcast α] at hcol
  rw [hcol, smul_smul, mul_comm]

/-- Left singular-vector coordinate identity `u_α ⬝ᵥ (T *ᵥ F) = σ_α * (v_α ⬝ᵥ F)`. -/
theorem dotProduct_col_U_mulVec_eq_mul_dotProduct_col_V {n : ℕ} {S : Matrix.FullSVD n n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsFullSVD T) (F : Fin n → ℝ) (α : Fin n) :
    dotProduct (fun i ↦ S.U i α) (T *ᵥ F) =
      S.s (Fin.cast (min_self n).symm α) * dotProduct (fun j ↦ S.V j α) F := by
  have hUgram : S.Uᵀ * S.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hS.1
  rw [mulVec_eq_sum_singular_modes hS F, dotProduct_sum]
  rw [Finset.sum_eq_single α]
  · rw [dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (fun i ↦ S.U i α) (fun i ↦ S.U i α) = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        dotProduct] using congrFun (congrFun hUgram α) α
    rw [hdot, mul_one]
  · intro β _ hβα
    rw [dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (fun i ↦ S.U i α) (fun i ↦ S.U i β) = 0 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hβα.symm,
        ↓reduceIte, dotProduct] using congrFun (congrFun hUgram α) β
    rw [hdot, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `normalEqMatrix T = Tᵀ * T` is always positive semidefinite. -/
theorem posSemidef_normalEqMatrix {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) :
    (normalEqMatrix T).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [normalEqMatrix_def, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose], fun x ↦ ?_⟩
  rw [normalEqMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [star_trivial, dotProduct, ← sq]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Exact criterion for positive definiteness of `M = Tᵀ * T`: `(Tᵀ * T).PosDef ↔ ker T = ⊥`. -/
theorem posDef_normalEqMatrix_iff_ker_eq_bot {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) :
    (normalEqMatrix T).PosDef ↔ LinearMap.ker T.mulVecLin = ⊥ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsym := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posSemidef_normalEqMatrix T)).1
  have hquad : ∀ x : Fin n → ℝ,
      dotProduct (star x) ((normalEqMatrix T) *ᵥ x) = ∑ j : Fin m, (T *ᵥ x) j ^ 2 := fun x ↦ by
    rw [normalEqMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp only [star_trivial, dotProduct, ← sq]
  constructor
  · intro hpd
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have hpos := hpd.2 hx0
    rw [hquad] at hpos
    have hzero : ∑ j : Fin m, (T *ᵥ x) j ^ 2 = 0 := by
      have hx' : T *ᵥ x = 0 := hx
      simp [hx']
    linarith
  · intro hker
    refine ⟨hsym, fun x hx0 ↦ ?_⟩
    rw [hquad]
    have hTx0 : T *ᵥ x ≠ 0 := fun h ↦
      hx0 ((LinearMap.ker_eq_bot'.mp hker) x h)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hTx0
    exact lt_of_lt_of_le (sq_pos_iff.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀))

/-- Strict diagonal dominance of `threeBinMatrix n` for `n ≥ 3`: `threeBinMatrix n` has trivial
kernel and a positive definite normal-equation matrix. -/
theorem ker_threeBinMatrix_eq_bot {n : ℕ} (hn : 3 ≤ n) :
    LinearMap.ker (threeBinMatrix n).mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i ↦ |v i|)
    hnonempty
  have hrow : ((threeBinMatrix n) *ᵥ v) i₀ = 0 := congrFun hv i₀
  let e1 : Fin n := ⟨1, by omega⟩
  have hsplit : ((threeBinMatrix n) *ᵥ v) i₀ =
      (11 / 20 : ℝ) * v i₀ + (9 / 40 : ℝ) * (v (i₀ + e1) + v (i₀ - e1)) := by
    have hne_fn : ∀ (a b : Fin n), Matrix.cyclicDist a i₀ ≠ Matrix.cyclicDist b i₀ → a ≠ b :=
      fun _ _ h hEq ↦ h (by rw [hEq])
    have hp1 : Matrix.cyclicDist (i₀ + e1) i₀ = 1 := (cyclicDist_add_nat 1 (by omega) i₀).1
    have hm1 : Matrix.cyclicDist (i₀ - e1) i₀ = 1 := (cyclicDist_add_nat 1 (by omega) i₀).2
    have hne1 : i₀ ≠ i₀ + e1 :=
      hne_fn i₀ (i₀ + e1) (by rw [ne_eq, Matrix.cyclicDist_self, hp1]; omega)
    have hne2 : i₀ ≠ i₀ - e1 :=
      hne_fn i₀ (i₀ - e1) (by rw [ne_eq, Matrix.cyclicDist_self, hm1]; omega)
    have hne12 : i₀ + e1 ≠ i₀ - e1 :=
      add_k_ne_sub_k_of_two_mul_lt (by omega) (by omega : 2 * 1 < n) i₀
    let s : Finset (Fin n) := {i₀, i₀ + e1, i₀ - e1}
    have hzero : ∀ j ∉ s, threeBinMatrix n i₀ j * v j = 0 := fun j hj ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hd0 : Matrix.cyclicDist i₀ j ≠ 0 := by rw [Matrix.cyclicDist_comm]; simp [hj.1]
      have hd1 : Matrix.cyclicDist i₀ j ≠ 1 := by
        rw [ne_eq, Matrix.cyclicDist_comm, cyclicDist_eq_val_iff_of_two_mul_lt 1 (by omega)]
        exact fun h ↦ h.elim hj.2.1 hj.2.2
      simp [threeBinMatrix_apply, hd0, hd1]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ hzero j hj]
    rw [Finset.sum_insert (by simp [hne1, hne2]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
    have hd_p1 : Matrix.cyclicDist i₀ (i₀ + e1) = 1 := (Matrix.cyclicDist_comm _ _).trans hp1
    have hd_m1 : Matrix.cyclicDist i₀ (i₀ - e1) = 1 := (Matrix.cyclicDist_comm _ _).trans hm1
    have hT0 : threeBinMatrix n i₀ i₀ = 11 / 20 := by simp [threeBinMatrix_apply]
    have hTp : threeBinMatrix n i₀ (i₀ + e1) = 9 / 40 := by
      simp [threeBinMatrix_apply, hd_p1]
    have hTm : threeBinMatrix n i₀ (i₀ - e1) = 9 / 40 := by
      simp [threeBinMatrix_apply, hd_m1]
    rw [hT0, hTp, hTm]
    ring
  rw [hrow] at hsplit
  have hpos : 0 < |v i₀| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hmax j (Finset.mem_univ j))
  have heq : (11 / 20 : ℝ) * v i₀ = -(9 / 40 : ℝ) * (v (i₀ + e1) + v (i₀ - e1)) := by linarith
  have habs := congrArg abs heq
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 20), abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 9 / 40)] at habs
  have htri : |v (i₀ + e1) + v (i₀ - e1)| ≤ 2 * |v i₀| := by
    calc |v (i₀ + e1) + v (i₀ - e1)|
        ≤ |v (i₀ + e1)| + |v (i₀ - e1)| := abs_add_le _ _
      _ ≤ |v i₀| + |v i₀| :=
          add_le_add (hmax (i₀ + e1) (Finset.mem_univ _)) (hmax (i₀ - e1) (Finset.mem_univ _))
      _ = 2 * |v i₀| := by ring
  nlinarith

/-- For every `n ≥ 3`, `normalEqMatrix (threeBinMatrix n)` is positive definite. -/
theorem posDef_normalEqMatrix_threeBinMatrix {n : ℕ} (hn : 3 ≤ n) :
    (normalEqMatrix (threeBinMatrix n)).PosDef :=
  (posDef_normalEqMatrix_iff_ker_eq_bot (threeBinMatrix n)).mpr (ker_threeBinMatrix_eq_bot hn)

/-- Counterexample showing `normalEqMatrix (fiveBinMatrix 12)` is not positive definite, since
`altVec 12 ≠ 0` lies in `ker (fiveBinMatrix 12)`. -/
theorem not_posDef_normalEqMatrix_fiveBinMatrix_twelve :
    ¬ (normalEqMatrix (fiveBinMatrix 12)).PosDef := by
  rw [posDef_normalEqMatrix_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro hinj
  have halt : altVec 12 = 0 := hinj (altVec 12) threeBinMatrix_twelve_mulVec_altVec.2
  have h0 := congrFun halt 0
  norm_num [altVec_apply] at h0

end NormalEqAndSVD

/-! ### 2. Explicit Kernel Basis, Rank `9`, and Full SVD of `fiveBinMatrix 12` -/

section TwelveBinSVD

/-- Period-4 cosine kernel vector on `Fin 12` centered at index `5`. -/
def fiveBinQuadCosVec : Fin 12 → ℝ :=
  fun i ↦ ![0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1] i

@[simp, grind =]
theorem fiveBinQuadCosVec_apply (i : Fin 12) :
    fiveBinQuadCosVec i = ![0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1] i :=
  rfl

/-- Period-4 sine kernel vector on `Fin 12` centered at index `5`. -/
def fiveBinQuadSinVec : Fin 12 → ℝ :=
  fun i ↦ ![-1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0] i

@[simp, grind =]
theorem fiveBinQuadSinVec_apply (i : Fin 12) :
    fiveBinQuadSinVec i = ![-1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0] i :=
  rfl

/-- Verification that `altVec 12`, `fiveBinQuadCosVec`, and `fiveBinQuadSinVec` span an
orthogonal 3-dimensional subspace of `ker (fiveBinMatrix 12)`. -/
theorem fiveBinTwelveKernel_basis_mem :
    fiveBinMatrix 12 *ᵥ altVec 12 = 0 ∧
      fiveBinMatrix 12 *ᵥ fiveBinQuadCosVec = 0 ∧
      fiveBinMatrix 12 *ᵥ fiveBinQuadSinVec = 0 ∧
      dotProduct (altVec 12) fiveBinQuadCosVec = 0 ∧
      dotProduct (altVec 12) fiveBinQuadSinVec = 0 ∧
      dotProduct fiveBinQuadCosVec fiveBinQuadSinVec = 0 := by
  refine ⟨threeBinMatrix_twelve_mulVec_altVec.2, ?_, ?_, ?_, ?_, ?_⟩
  · ext j
    simp only [Matrix.mulVec, dotProduct, sum_fin_twelve_ns, Pi.zero_apply]
    fin_cases j <;>
      simp [fiveBinQuadCosVec, fiveBinMatrix_apply, Matrix.cyclicDist_def] <;> norm_num
  · ext j
    simp only [Matrix.mulVec, dotProduct, sum_fin_twelve_ns, Pi.zero_apply]
    fin_cases j <;>
      simp [fiveBinQuadSinVec, fiveBinMatrix_apply, Matrix.cyclicDist_def] <;> norm_num
  · simp [dotProduct, sum_fin_twelve_ns, altVec_apply, fiveBinQuadCosVec]; norm_num
  · simp [dotProduct, sum_fin_twelve_ns, altVec_apply, fiveBinQuadSinVec]; norm_num
  · simp [dotProduct, sum_fin_twelve_ns, fiveBinQuadCosVec, fiveBinQuadSinVec]

/-- Explicit real Fourier cosine mode on `Fin n` centered at pixel `c : Fin n` at harmonic `k`. -/
noncomputable def centeredCosMode (n k : ℕ) (c : Fin n) (i : Fin n) : ℝ :=
  Real.cos (2 * Real.pi * k * (((i : ℤ) - c : ℤ) : ℝ) / n)

@[simp, grind =]
theorem centeredCosMode_apply (n k : ℕ) (c i : Fin n) :
    centeredCosMode n k c i = Real.cos (2 * Real.pi * k * (((i : ℤ) - c : ℤ) : ℝ) / n) :=
  rfl

/-- Explicit real Fourier sine mode on `Fin n` centered at pixel `c : Fin n` at harmonic `k`. -/
noncomputable def centeredSinMode (n k : ℕ) (c : Fin n) (i : Fin n) : ℝ :=
  Real.sin (2 * Real.pi * k * (((i : ℤ) - c : ℤ) : ℝ) / n)

@[simp, grind =]
theorem centeredSinMode_apply (n k : ℕ) (c i : Fin n) :
    centeredSinMode n k c i = Real.sin (2 * Real.pi * k * (((i : ℤ) - c : ℤ) : ℝ) / n) :=
  rfl

/-- Real Fourier eigenvalue of `fiveBinMatrix n` at harmonic `k`:
`1 / 4 + 1 / 2 * cos (2π k / n) + 1 / 4 * cos (4π k / n)`. -/
noncomputable def fiveBinFourierEigenvalue (n k : ℕ) : ℝ :=
  (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * k / n) +
    (1 / 4 : ℝ) * Real.cos (2 * (2 * Real.pi * k / n))

/-- Every harmonic mode `centeredCosMode n k c` and `centeredSinMode n k c` is an eigenvector of
`fiveBinMatrix n` (`n ≥ 5`) with eigenvalue `fiveBinFourierEigenvalue n k`. -/
theorem fiveBinMatrix_mulVec_centeredModes {n : ℕ} (hn : 5 ≤ n) (k : ℕ) (c : Fin n) :
    fiveBinMatrix n *ᵥ centeredCosMode n k c =
        fiveBinFourierEigenvalue n k • centeredCosMode n k c ∧
      fiveBinMatrix n *ᵥ centeredSinMode n k c =
        fiveBinFourierEigenvalue n k • centeredSinMode n k c := by
  have : NeZero n := ⟨by omega⟩
  let θ : ℝ := 2 * Real.pi * k / n
  have hcos_per : ∀ a : Fin n, Real.cos (θ * (((a : ℤ) - c : ℤ) : ℝ)) =
      centeredCosMode n k c a := fun a ↦ by
    simp only [centeredCosMode, θ]; congr 1; ring
  have hsin_per : ∀ a : Fin n, Real.sin (θ * (((a : ℤ) - c : ℤ) : ℝ)) =
      centeredSinMode n k c a := fun a ↦ by
    simp only [centeredSinMode, θ]; congr 1; ring
  have hwrap : ∀ (m : ℕ) (hm : m < n) (j : Fin n),
      ∃ q : ℤ, (((((j + ⟨m, hm⟩ : Fin n) : ℕ) : ℤ) - c : ℤ) : ℝ) =
        (((j : ℤ) - c : ℤ) : ℝ) + m + q * n := by
    intro m hm j
    have hmod_nat : (j.val + m) % n + n * ((j.val + m) / n) = j.val + m := by
      linarith [Nat.div_add_mod (j.val + m) n]
    have hmod_int : (((j.val + m) % n : ℕ) : ℤ) + (n : ℤ) * ((j.val + m) / n : ℤ) =
        (j.val : ℤ) + m := by
      exact_mod_cast hmod_nat
    refine ⟨-((j.val + m) / n : ℤ), ?_⟩
    have hval : ((j + ⟨m, hm⟩ : Fin n) : ℕ) = (j.val + m) % n := by
      simp [Fin.val_add]
    rw [hval]
    have heq : (((((j.val + m) % n : ℕ) : ℤ) : ℝ)) =
        (j.val : ℝ) + m - ((j.val + m) / n : ℤ) * n := by
      have : ((j.val + m) % n : ℤ) = (j.val : ℤ) + m - ((j.val + m) / n : ℤ) * n := by linarith
      exact_mod_cast this
    rw [Int.cast_sub, heq]
    push_cast; ring
  have hcos_shift : ∀ (m : ℕ) (hm : m < n) (j : Fin n),
      centeredCosMode n k c (j + ⟨m, hm⟩) =
        Real.cos (θ * (((j : ℤ) - c : ℤ) : ℝ) + m * θ) ∧
      centeredCosMode n k c (j - ⟨m, hm⟩) =
        Real.cos (θ * (((j : ℤ) - c : ℤ) : ℝ) - m * θ) := fun m hm j ↦ by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    obtain ⟨q, hq⟩ := hwrap m hm j
    have hp1 : centeredCosMode n k c (j + ⟨m, hm⟩) =
        Real.cos (θ * (((j : ℤ) - c : ℤ) : ℝ) + m * θ) := by
      rw [← hcos_per, hq]
      have harg : θ * ((((j : ℤ) - c : ℤ) : ℝ) + m + q * n) =
          (θ * (((j : ℤ) - c : ℤ) : ℝ) + m * θ) + (q * k : ℤ) * (2 * Real.pi) := by
        dsimp [θ]; push_cast; field_simp [hn0]
      rw [harg, Real.cos_add_int_mul_two_pi]
    have hm1 : centeredCosMode n k c (j - ⟨m, hm⟩) =
        Real.cos (θ * (((j : ℤ) - c : ℤ) : ℝ) - m * θ) := by
      obtain ⟨q', hq'⟩ := hwrap m hm (j - ⟨m, hm⟩)
      rw [sub_add_cancel] at hq'
      rw [← hcos_per]
      have harg : θ * ((((j : ℤ) - c : ℤ) : ℝ) - m - q' * n) =
          θ * ((((j - ⟨m, hm⟩ : Fin n) : ℤ) - c : ℤ) : ℝ) := by
        rw [hq']; push_cast; ring
      have harg2 : θ * ((((j : ℤ) - c : ℤ) : ℝ) - m) =
          θ * ((((j - ⟨m, hm⟩ : Fin n) : ℤ) - c : ℤ) : ℝ) +
            (q' * k : ℤ) * (2 * Real.pi) := by
        rw [← harg]; dsimp [θ]; push_cast; field_simp [hn0]; ring
      conv_rhs =>
        rw [show θ * (((j : ℤ) - c : ℤ) : ℝ) - m * θ = θ * ((((j : ℤ) - c : ℤ) : ℝ) - m) by ring,
          harg2, Real.cos_add_int_mul_two_pi]
    exact ⟨hp1, hm1⟩
  have hsin_shift : ∀ (m : ℕ) (hm : m < n) (j : Fin n),
      centeredSinMode n k c (j + ⟨m, hm⟩) =
        Real.sin (θ * (((j : ℤ) - c : ℤ) : ℝ) + m * θ) ∧
      centeredSinMode n k c (j - ⟨m, hm⟩) =
        Real.sin (θ * (((j : ℤ) - c : ℤ) : ℝ) - m * θ) := fun m hm j ↦ by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    obtain ⟨q, hq⟩ := hwrap m hm j
    have hp1 : centeredSinMode n k c (j + ⟨m, hm⟩) =
        Real.sin (θ * (((j : ℤ) - c : ℤ) : ℝ) + m * θ) := by
      rw [← hsin_per, hq]
      have harg : θ * ((((j : ℤ) - c : ℤ) : ℝ) + m + q * n) =
          (θ * (((j : ℤ) - c : ℤ) : ℝ) + m * θ) + (q * k : ℤ) * (2 * Real.pi) := by
        dsimp [θ]; push_cast; field_simp [hn0]
      rw [harg, Real.sin_add_int_mul_two_pi]
    have hm1 : centeredSinMode n k c (j - ⟨m, hm⟩) =
        Real.sin (θ * (((j : ℤ) - c : ℤ) : ℝ) - m * θ) := by
      obtain ⟨q', hq'⟩ := hwrap m hm (j - ⟨m, hm⟩)
      rw [sub_add_cancel] at hq'
      rw [← hsin_per]
      have harg : θ * ((((j : ℤ) - c : ℤ) : ℝ) - m - q' * n) =
          θ * ((((j - ⟨m, hm⟩ : Fin n) : ℤ) - c : ℤ) : ℝ) := by
        rw [hq']; push_cast; ring
      have harg2 : θ * ((((j : ℤ) - c : ℤ) : ℝ) - m) =
          θ * ((((j - ⟨m, hm⟩ : Fin n) : ℤ) - c : ℤ) : ℝ) +
            (q' * k : ℤ) * (2 * Real.pi) := by
        rw [← harg]; dsimp [θ]; push_cast; field_simp [hn0]; ring
      conv_rhs =>
        rw [show θ * (((j : ℤ) - c : ℤ) : ℝ) - m * θ = θ * ((((j : ℤ) - c : ℤ) : ℝ) - m) by ring,
          harg2, Real.sin_add_int_mul_two_pi]
    exact ⟨hp1, hm1⟩
  have hdecomp : ∀ (v : Fin n → ℝ) (j : Fin n),
      (fiveBinMatrix n *ᵥ v) j =
        (1 / 4 : ℝ) * v j + (1 / 4 : ℝ) * (v (j + ⟨1, by omega⟩) + v (j - ⟨1, by omega⟩)) +
          (1 / 8 : ℝ) * (v (j + ⟨2, by omega⟩) + v (j - ⟨2, by omega⟩)) := by
    intro v j
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    have hne : ∀ (a b : Fin n), Matrix.cyclicDist a j ≠ Matrix.cyclicDist b j → a ≠ b :=
      fun _ _ h hEq ↦ h (by rw [hEq])
    have hp1 : Matrix.cyclicDist (j + e1) j = 1 := (cyclicDist_add_nat 1 (by omega) j).1
    have hm1 : Matrix.cyclicDist (j - e1) j = 1 := (cyclicDist_add_nat 1 (by omega) j).2
    have hp2 : Matrix.cyclicDist (j + e2) j = 2 := (cyclicDist_add_nat 2 (by omega) j).1
    have hm2 : Matrix.cyclicDist (j - e2) j = 2 := (cyclicDist_add_nat 2 (by omega) j).2
    have h12 : j + e1 ≠ j - e1 := add_k_ne_sub_k_of_two_mul_lt (by omega) (by omega : 2 * 1 < n) j
    have h34 : j + e2 ≠ j - e2 := add_k_ne_sub_k_of_two_mul_lt (by omega) (by omega : 2 * 2 < n) j
    let s : Finset (Fin n) := {j, j + e1, j - e1, j + e2, j - e2}
    have hzero : ∀ i ∉ s, fiveBinMatrix n j i * v i = 0 := fun i hi ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hd0 : Matrix.cyclicDist j i ≠ 0 := by rw [Matrix.cyclicDist_comm]; simp [hi.1]
      have hd1 : Matrix.cyclicDist j i ≠ 1 := by
        rw [ne_eq, Matrix.cyclicDist_comm, cyclicDist_eq_val_iff_of_two_mul_lt 1 (by omega)]
        exact fun h ↦ h.elim hi.2.1 hi.2.2.1
      have hd2 : Matrix.cyclicDist j i ≠ 2 := by
        rw [ne_eq, Matrix.cyclicDist_comm, cyclicDist_eq_val_iff_of_two_mul_lt 2 (by omega)]
        exact fun h ↦ h.elim hi.2.2.2.1 hi.2.2.2.2
      simp [fiveBinMatrix_apply, hd0, hd1, hd2]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hzero i hi]
    rw [Finset.sum_insert (by simp [
        hne j (j + e1) (by rw [ne_eq, hp1, Matrix.cyclicDist_self]; omega),
        hne j (j - e1) (by rw [ne_eq, hm1, Matrix.cyclicDist_self]; omega),
        hne j (j + e2) (by rw [ne_eq, hp2, Matrix.cyclicDist_self]; omega),
        hne j (j - e2) (by rw [ne_eq, hm2, Matrix.cyclicDist_self]; omega)]),
      Finset.sum_insert (by simp [h12,
        hne (j + e1) (j + e2) (by rw [ne_eq, hp1, hp2]; omega),
        hne (j + e1) (j - e2) (by rw [ne_eq, hp1, hm2]; omega)]),
      Finset.sum_insert (by simp [
        hne (j - e1) (j + e2) (by rw [ne_eq, hm1, hp2]; omega),
        hne (j - e1) (j - e2) (by rw [ne_eq, hm1, hm2]; omega)]),
      Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
    have hd_p1 : Matrix.cyclicDist j (j + e1) = 1 := (Matrix.cyclicDist_comm _ _).trans hp1
    have hd_m1 : Matrix.cyclicDist j (j - e1) = 1 := (Matrix.cyclicDist_comm _ _).trans hm1
    have hd_p2 : Matrix.cyclicDist j (j + e2) = 2 := (Matrix.cyclicDist_comm _ _).trans hp2
    have hd_m2 : Matrix.cyclicDist j (j - e2) = 2 := (Matrix.cyclicDist_comm _ _).trans hm2
    have ht0 : fiveBinMatrix n j j = 1 / 4 := by simp [fiveBinMatrix_apply]
    have htp1 : fiveBinMatrix n j (j + e1) = 1 / 4 := by simp [fiveBinMatrix_apply, hd_p1]
    have htm1 : fiveBinMatrix n j (j - e1) = 1 / 4 := by simp [fiveBinMatrix_apply, hd_m1]
    have htp2 : fiveBinMatrix n j (j + e2) = 1 / 8 := by simp [fiveBinMatrix_apply, hd_p2]
    have htm2 : fiveBinMatrix n j (j - e2) = 1 / 8 := by simp [fiveBinMatrix_apply, hd_m2]
    rw [ht0, htp1, htm1, htp2, htm2]
    ring
  constructor
  · ext j
    rw [hdecomp _ j, Pi.smul_apply, smul_eq_mul, (hcos_shift 1 (by omega) j).1,
      (hcos_shift 1 (by omega) j).2, (hcos_shift 2 (by omega) j).1,
      (hcos_shift 2 (by omega) j).2, ← hcos_per j]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, Real.cos_add, Real.cos_sub,
      fiveBinFourierEigenvalue]
    dsimp [θ]
    ring
  · ext j
    rw [hdecomp _ j, Pi.smul_apply, smul_eq_mul, (hsin_shift 1 (by omega) j).1,
      (hsin_shift 1 (by omega) j).2, (hsin_shift 2 (by omega) j).1,
      (hsin_shift 2 (by omega) j).2, ← hsin_per j]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, Real.sin_add, Real.sin_sub,
      fiveBinFourierEigenvalue]
    dsimp [θ]
    ring

/-- Explicit ordered singular values of `fiveBinMatrix 12`. -/
noncomputable def fiveBinTwelveSingularValues : Fin 12 → ℝ :=
  ![1, (2 * Real.sqrt 3 + 3) / 8, (2 * Real.sqrt 3 + 3) / 8, 3 / 8, 3 / 8,
    1 / 8, 1 / 8, (2 * Real.sqrt 3 - 3) / 8, (2 * Real.sqrt 3 - 3) / 8, 0, 0, 0]

@[simp, grind =]
theorem fiveBinTwelveSingularValues_apply (α : Fin 12) :
    fiveBinTwelveSingularValues α =
      (![1, (2 * Real.sqrt 3 + 3) / 8, (2 * Real.sqrt 3 + 3) / 8, 3 / 8, 3 / 8,
        1 / 8, 1 / 8, (2 * Real.sqrt 3 - 3) / 8, (2 * Real.sqrt 3 - 3) / 8, 0, 0, 0] :
        Fin 12 → ℝ) α :=
  rfl

/-- Explicit orthonormal right singular-vector columns of `fiveBinMatrix 12` centered at pixel
`5`, ordered by decreasing singular value (`0`, `cos₁`, `sin₁`, `cos₂`, `sin₂`, `cos₄`, `sin₄`,
`cos₅`, `sin₅`, `cos₃`, `sin₃`, `alt`). -/
noncomputable def fiveBinTwelveV : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i α ↦ match α with
    | 0 => 1 / Real.sqrt 12
    | 1 => Real.sqrt (1 / 6) * centeredCosMode 12 1 5 i
    | 2 => Real.sqrt (1 / 6) * centeredSinMode 12 1 5 i
    | 3 => Real.sqrt (1 / 6) * centeredCosMode 12 2 5 i
    | 4 => Real.sqrt (1 / 6) * centeredSinMode 12 2 5 i
    | 5 => Real.sqrt (1 / 6) * centeredCosMode 12 4 5 i
    | 6 => Real.sqrt (1 / 6) * centeredSinMode 12 4 5 i
    | 7 => Real.sqrt (1 / 6) * centeredCosMode 12 5 5 i
    | 8 => Real.sqrt (1 / 6) * centeredSinMode 12 5 5 i
    | 9 => Real.sqrt (1 / 6) * fiveBinQuadCosVec i
    | 10 => Real.sqrt (1 / 6) * fiveBinQuadSinVec i
    | 11 => (1 / Real.sqrt 12) * altVec 12 i

@[simp, grind =]
theorem fiveBinTwelveV_apply (i α : Fin 12) :
    fiveBinTwelveV i α = match α with
      | 0 => 1 / Real.sqrt 12
      | 1 => Real.sqrt (1 / 6) * centeredCosMode 12 1 5 i
      | 2 => Real.sqrt (1 / 6) * centeredSinMode 12 1 5 i
      | 3 => Real.sqrt (1 / 6) * centeredCosMode 12 2 5 i
      | 4 => Real.sqrt (1 / 6) * centeredSinMode 12 2 5 i
      | 5 => Real.sqrt (1 / 6) * centeredCosMode 12 4 5 i
      | 6 => Real.sqrt (1 / 6) * centeredSinMode 12 4 5 i
      | 7 => Real.sqrt (1 / 6) * centeredCosMode 12 5 5 i
      | 8 => Real.sqrt (1 / 6) * centeredSinMode 12 5 5 i
      | 9 => Real.sqrt (1 / 6) * fiveBinQuadCosVec i
      | 10 => Real.sqrt (1 / 6) * fiveBinQuadSinVec i
      | 11 => (1 / Real.sqrt 12) * altVec 12 i :=
  rfl

/-- Explicit orthonormal left singular-vector columns of `fiveBinMatrix 12`, incorporating `-1`
signs on negative-eigenvalue modes `α ∈ {5, 6, 7, 8}` (`k = 4, 5`) so singular values stay
nonnegative. -/
noncomputable def fiveBinTwelveU : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i α ↦
    if α = 5 ∨ α = 6 ∨ α = 7 ∨ α = 8 then -fiveBinTwelveV i α else fiveBinTwelveV i α

/-- Canonical full ordered orthogonal SVD of `fiveBinMatrix 12` (`FullSVD 12 12`). -/
noncomputable def fiveBinTwelveFullSVD : Matrix.FullSVD 12 12 :=
  ⟨fiveBinTwelveU, fiveBinTwelveSingularValues, fiveBinTwelveV⟩

@[simp]
theorem fiveBinTwelveFullSVD_U : fiveBinTwelveFullSVD.U = fiveBinTwelveU :=
  rfl

@[simp]
theorem fiveBinTwelveFullSVD_s : fiveBinTwelveFullSVD.s = fiveBinTwelveSingularValues :=
  rfl

@[simp]
theorem fiveBinTwelveFullSVD_V : fiveBinTwelveFullSVD.V = fiveBinTwelveV :=
  rfl

private lemma fiveBinFourierEigenvalue_twelve_values :
    fiveBinFourierEigenvalue 12 0 = 1 ∧
      fiveBinFourierEigenvalue 12 1 = (2 * Real.sqrt 3 + 3) / 8 ∧
      fiveBinFourierEigenvalue 12 2 = 3 / 8 ∧
      fiveBinFourierEigenvalue 12 4 = -(1 / 8) ∧
      fiveBinFourierEigenvalue 12 5 = -((2 * Real.sqrt 3 - 3) / 8) := by
  have hc1 : Real.cos (2 * Real.pi * 1 / 12) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi * 1 / 12 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have hc2 : Real.cos (2 * Real.pi * 2 / 12) = 1 / 2 := by
    rw [show 2 * Real.pi * 2 / 12 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hc4 : Real.cos (2 * Real.pi * 4 / 12) = -(1 / 2) := by
    rw [show 2 * Real.pi * 4 / 12 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hc5 : Real.cos (2 * Real.pi * 5 / 12) = -(Real.sqrt 3 / 2) := by
    rw [show 2 * Real.pi * 5 / 12 = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  have hc8 : Real.cos (2 * (2 * Real.pi * 4 / 12)) = -(1 / 2) := by
    rw [show 2 * (2 * Real.pi * 4 / 12) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
  have hc10 : Real.cos (2 * (2 * Real.pi * 5 / 12)) = 1 / 2 := by
    rw [show 2 * (2 * Real.pi * 5 / 12) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [fiveBinFourierEigenvalue, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    norm_num
  · simp only [fiveBinFourierEigenvalue, Nat.cast_one, Nat.cast_ofNat]
    rw [hc1, show 2 * (2 * Real.pi * 1 / 12) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    ring
  · simp only [fiveBinFourierEigenvalue, Nat.cast_ofNat]
    rw [hc2, show 2 * (2 * Real.pi * 2 / 12) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  · simp only [fiveBinFourierEigenvalue, Nat.cast_ofNat]
    rw [hc4, hc8]
    norm_num
  · simp only [fiveBinFourierEigenvalue, Nat.cast_ofNat]
    rw [hc5, hc10]
    ring

private lemma sum_centeredCos_sin_of_unitaryDFT1D {n : ℕ} [NeZero n] (a b c : Fin n) :
    (∑ j : Fin n, Real.cos (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n) =
        if a = b then (n : ℝ) else 0) ∧
      (∑ j : Fin n, Real.sin (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n) =
        0) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hunit := congrFun (congrFun (Matrix.unitaryDFT1D_mul_conjTranspose n) b) a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.unitaryDFT1D_apply,
    Matrix.one_apply] at hunit
  have hmul : ∀ j : Fin n,
      ((Real.sqrt n : ℂ)⁻¹ *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (b.val : ℂ) * (j.val : ℂ) / (n : ℂ)))) *
        star ((Real.sqrt n : ℂ)⁻¹ *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (a.val : ℂ) * (j.val : ℂ) / (n : ℂ)))) =
      (n : ℂ)⁻¹ *
        Complex.exp (((2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (j.val : ℝ) / n : ℝ) : ℂ) *
          Complex.I) := by
    intro j
    rw [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
      ← Complex.exp_conj, mul_mul_mul_comm, ← inv_mul_eq_div, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast,
      ← Complex.exp_add]
    congr 2
    simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast, Int.cast_sub, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  simp_rw [hmul, ← Finset.mul_sum] at hunit
  have hunit' := congrArg ((n : ℂ) * ·) hunit
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← mul_assoc, mul_inv_cancel₀ hnc, one_mul] at hunit'
  have hsum_c :
      (∑ j : Fin n, Complex.exp (((2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (j.val : ℝ) / n : ℝ) :
        ℂ) * Complex.I)) = if a = b then (n : ℂ) else 0 := by
    by_cases hab : a = b
    · subst hab
      simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero,
        Complex.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, ↓reduceIte]
    · have hba : b ≠ a := Ne.symm hab
      simp only [hba, ↓reduceIte, mul_zero] at hunit'
      simp only [hab, ↓reduceIte]
      exact hunit'
  have hshift : ∀ f : ℤ → ℝ, (∀ z, f (z + n) = f z) →
      ∑ j : Fin n, f ((j : ℤ) - c) = ∑ j : Fin n, f (j : ℤ) := by
    intro f hfper
    refine Fintype.sum_equiv (Equiv.subRight c) _ _ fun j ↦ ?_
    simp only [Equiv.subRight_apply]
    have hj := j.isLt; have hc := c.isLt
    by_cases hjc : c.val ≤ j.val
    · have hval : ((j - c : Fin n) : ℤ) = (j : ℤ) - c := by
        rw [Fin.sub_def]
        have : (n - c.val + j.val) % n = j.val - c.val := by
          rw [show n - c.val + j.val = (j.val - c.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        exact_mod_cast this
      rw [hval]
    · have hval : ((j - c : Fin n) : ℤ) = (j : ℤ) - c + n := by
        rw [Fin.sub_def]
        have hmod : (n - c.val + j.val) % n = n - c.val + j.val :=
          Nat.mod_eq_of_lt (by omega)
        have h' : ((n - c.val + j.val : ℕ) : ℤ) = (j : ℤ) - c + n := by omega
        change (((n - c.val + j.val) % n : ℕ) : ℤ) = (j : ℤ) - c + n
        rw [hmod]
        exact h'
      rw [hval, hfper]
  have hper_cos : ∀ z : ℤ,
      Real.cos (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * ((z + n : ℤ) : ℝ) / n) =
        Real.cos (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (z : ℝ) / n) := fun z ↦ by
    have harg : 2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * ((z + n : ℤ) : ℝ) / n =
        2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (z : ℝ) / n +
          ((a : ℤ) - b : ℤ) * (2 * Real.pi) := by
      push_cast; field_simp [hn0]
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hper_sin : ∀ z : ℤ,
      Real.sin (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * ((z + n : ℤ) : ℝ) / n) =
        Real.sin (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (z : ℝ) / n) := fun z ↦ by
    have harg : 2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * ((z + n : ℤ) : ℝ) / n =
        2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (z : ℝ) / n +
          ((a : ℤ) - b : ℤ) * (2 * Real.pi) := by
      push_cast; field_simp [hn0]
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hre := congrArg Complex.re hsum_c
  have him := congrArg Complex.im hsum_c
  rw [Complex.re_sum] at hre
  rw [Complex.im_sum] at him
  simp_rw [Complex.exp_ofReal_mul_I_re] at hre
  simp_rw [Complex.exp_ofReal_mul_I_im] at him
  constructor
  · rw [hshift (fun z : ℤ ↦
        Real.cos (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (z : ℝ) / n)) hper_cos]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, Complex.natCast_re] at hre
      simp only [hab, ↓reduceIte]
      exact hre
    · simp only [hab, ↓reduceIte, Complex.zero_re] at hre
      simp only [hab, ↓reduceIte]
      exact hre
  · rw [hshift (fun z : ℤ ↦
        Real.sin (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (z : ℝ) / n)) hper_sin]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Complex.natCast_im] at him
      exact him
    · simp only [hab, ↓reduceIte, Complex.zero_im] at him
      exact him

private lemma centeredMode_dot_aux {n : ℕ} [NeZero n] {k l : ℕ} (hk : k < n) (hl : l < n)
    (c : Fin n) :
    (∑ j : Fin n, Real.cos (2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n) =
        if k + l = 0 ∨ k + l = n then (n : ℝ) else 0) ∧
      (∑ j : Fin n, Real.sin (2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n) =
        0) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let a : Fin n := ⟨k, hk⟩
  let b : Fin n := -⟨l, hl⟩
  have hab_diff : ∃ q : ℤ, ((a : ℤ) - b : ℤ) = (k : ℤ) + l + q * n := by
    by_cases hl0 : l = 0
    · refine ⟨0, ?_⟩
      have hb0 : b = 0 := Fin.ext (by simp [b, hl0])
      simp [a, hb0, hl0]
    · refine ⟨-1, ?_⟩
      have hb : (b : ℕ) = n - l := by
        simp only [b, Fin.val_neg']; exact Nat.mod_eq_of_lt (by omega)
      have ha : (a : ℕ) = k := rfl
      omega
  obtain ⟨q, hq⟩ := hab_diff
  have hcos_eq : ∀ j : Fin n,
      Real.cos (2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n) =
        Real.cos (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n) := fun j ↦ by
    have harg : 2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n =
        2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n +
          (q * ((j : ℤ) - c) : ℤ) * (2 * Real.pi) := by
      rw [hq]; push_cast; field_simp [hn0]
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hsin_eq : ∀ j : Fin n,
      Real.sin (2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n) =
        Real.sin (2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n) := fun j ↦ by
    have harg : 2 * Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n =
        2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n +
          (q * ((j : ℤ) - c) : ℤ) * (2 * Real.pi) := by
      rw [hq]; push_cast; field_simp [hn0]
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hcond : a = b ↔ k + l = 0 ∨ k + l = n := by
    rw [Fin.ext_iff]
    by_cases hl0 : l = 0
    · have hb0 : b = 0 := Fin.ext (by simp [b, hl0])
      simp only [a, hb0, hl0, Fin.val_zero, add_zero]
      omega
    · have hb : (b : ℕ) = n - l := by
        simp only [b, Fin.val_neg']; exact Nat.mod_eq_of_lt (by omega)
      simp only [a, hb]
      omega
  obtain ⟨hc, hs⟩ := sum_centeredCos_sin_of_unitaryDFT1D a b c
  simp_rw [hcos_eq, hsin_eq]
  rw [if_congr hcond rfl rfl] at hc
  exact ⟨hc, hs⟩

/-- Orthogonality and squared norms of `centeredCosMode` and `centeredSinMode` for harmonics
`2 * k < n` and `2 * l < n`. -/
theorem dotProduct_centeredModes {n : ℕ} [NeZero n] {k l : ℕ} (hk : 2 * k < n) (hl : 2 * l < n)
    (c : Fin n) :
    (dotProduct (centeredCosMode n k c) (centeredCosMode n l c) =
        if k = l then (if k = 0 then (n : ℝ) else (n : ℝ) / 2) else 0) ∧
      (dotProduct (centeredCosMode n k c) (centeredSinMode n l c) = 0) ∧
      (dotProduct (centeredSinMode n k c) (centeredSinMode n l c) =
        if k = l then (if k = 0 then 0 else (n : ℝ) / 2) else 0) := by
  have hk_lt : k < n := by omega
  have hl_lt : l < n := by omega
  obtain ⟨hc_sub, hs_sub⟩ := sum_centeredCos_sin_of_unitaryDFT1D ⟨k, hk_lt⟩ ⟨l, hl_lt⟩ c
  obtain ⟨hc_add, hs_add⟩ := centeredMode_dot_aux hk_lt hl_lt c
  have hsub_iff : (⟨k, hk_lt⟩ : Fin n) = ⟨l, hl_lt⟩ ↔ k = l := Fin.ext_iff
  rw [if_congr hsub_iff rfl rfl] at hc_sub
  have hadd_iff : k + l = 0 ∨ k + l = n ↔ k = 0 ∧ l = 0 := by omega
  rw [if_congr hadd_iff rfl rfl] at hc_add
  have hcos_cos : ∀ j : Fin n,
      centeredCosMode n k c j * centeredCosMode n l c j =
        (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (((⟨k, hk_lt⟩ : Fin n) : ℤ) -
            (⟨l, hl_lt⟩ : Fin n) : ℤ) * (((j : ℤ) - c : ℤ) : ℝ) / n) +
          Real.cos (2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n)) := by
    intro j
    simp only [centeredCosMode]
    have ha : 2 * Real.pi * (((⟨k, hk_lt⟩ : Fin n) : ℤ) - (⟨l, hl_lt⟩ : Fin n) : ℤ) *
        (((j : ℤ) - c : ℤ) : ℝ) / n =
        2 * Real.pi * k * (((j : ℤ) - c : ℤ) : ℝ) / n -
          2 * Real.pi * l * (((j : ℤ) - c : ℤ) : ℝ) / n := by
      simp only; push_cast; ring
    have hb : 2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n =
        2 * Real.pi * k * (((j : ℤ) - c : ℤ) : ℝ) / n +
          2 * Real.pi * l * (((j : ℤ) - c : ℤ) : ℝ) / n := by
      push_cast; ring
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    ring
  have hcos_sin : ∀ j : Fin n,
      centeredCosMode n k c j * centeredSinMode n l c j =
        (1 / 2 : ℝ) * (Real.sin (2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) *
            (((j : ℤ) - c : ℤ) : ℝ) / n) -
          Real.sin (2 * Real.pi * (((⟨k, hk_lt⟩ : Fin n) : ℤ) - (⟨l, hl_lt⟩ : Fin n) : ℤ) *
            (((j : ℤ) - c : ℤ) : ℝ) / n)) := by
    intro j
    simp only [centeredCosMode, centeredSinMode]
    have ha : 2 * Real.pi * (((⟨k, hk_lt⟩ : Fin n) : ℤ) - (⟨l, hl_lt⟩ : Fin n) : ℤ) *
        (((j : ℤ) - c : ℤ) : ℝ) / n =
        2 * Real.pi * k * (((j : ℤ) - c : ℤ) : ℝ) / n -
          2 * Real.pi * l * (((j : ℤ) - c : ℤ) : ℝ) / n := by
      simp only; push_cast; ring
    have hb : 2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n =
        2 * Real.pi * k * (((j : ℤ) - c : ℤ) : ℝ) / n +
          2 * Real.pi * l * (((j : ℤ) - c : ℤ) : ℝ) / n := by
      push_cast; ring
    rw [ha, hb, Real.sin_sub, Real.sin_add]
    ring
  have hsin_sin : ∀ j : Fin n,
      centeredSinMode n k c j * centeredSinMode n l c j =
        (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (((⟨k, hk_lt⟩ : Fin n) : ℤ) -
            (⟨l, hl_lt⟩ : Fin n) : ℤ) * (((j : ℤ) - c : ℤ) : ℝ) / n) -
          Real.cos (2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n)) := by
    intro j
    simp only [centeredSinMode]
    have ha : 2 * Real.pi * (((⟨k, hk_lt⟩ : Fin n) : ℤ) - (⟨l, hl_lt⟩ : Fin n) : ℤ) *
        (((j : ℤ) - c : ℤ) : ℝ) / n =
        2 * Real.pi * k * (((j : ℤ) - c : ℤ) : ℝ) / n -
          2 * Real.pi * l * (((j : ℤ) - c : ℤ) : ℝ) / n := by
      simp only; push_cast; ring
    have hb : 2 * Real.pi * (((k : ℤ) + l : ℤ) : ℝ) * (((j : ℤ) - c : ℤ) : ℝ) / n =
        2 * Real.pi * k * (((j : ℤ) - c : ℤ) : ℝ) / n +
          2 * Real.pi * l * (((j : ℤ) - c : ℤ) : ℝ) / n := by
      push_cast; ring
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [dotProduct, hcos_cos, ← Finset.mul_sum, Finset.sum_add_distrib, hc_sub, hc_add]
    by_cases hkl : k = l
    · subst hkl; by_cases hk0 : k = 0 <;> simp [hk0] <;> ring
    · have hk0 : ¬ (k = 0 ∧ l = 0) := fun h ↦ hkl (h.1.trans h.2.symm)
      simp [hkl, hk0]
  · simp only [dotProduct, hcos_sin, ← Finset.mul_sum, Finset.sum_sub_distrib, hs_add, hs_sub]
    ring
  · simp only [dotProduct, hsin_sin, ← Finset.mul_sum, Finset.sum_sub_distrib, hc_sub, hc_add]
    by_cases hkl : k = l
    · subst hkl
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp [hk0]; ring
    · have hk0 : ¬ (k = 0 ∧ l = 0) := fun h ↦ hkl (h.1.trans h.2.symm)
      simp [hkl, hk0]

private lemma cos_sin_half_pi_mul (d : ℤ) :
    Real.cos (2 * Real.pi * 3 * (d : ℝ) / 12) =
      (![0, 1, 0, -1] : Fin 4 → ℝ) ⟨((d + 1) % 4).toNat, by
        have h1 := Int.emod_nonneg (d + 1) (by omega : (4 : ℤ) ≠ 0)
        have _ := Int.emod_lt_of_pos (d + 1) (by omega : (0 : ℤ) < 4)
        omega⟩ ∧
    Real.sin (2 * Real.pi * 3 * (d : ℝ) / 12) =
      (![-1, 0, 1, 0] : Fin 4 → ℝ) ⟨((d + 1) % 4).toNat, by
        have h1 := Int.emod_nonneg (d + 1) (by omega : (4 : ℤ) ≠ 0)
        have _ := Int.emod_lt_of_pos (d + 1) (by omega : (0 : ℤ) < 4)
        omega⟩ := by
  have harg : 2 * Real.pi * 3 * (d : ℝ) / 12 = (d : ℝ) * (Real.pi / 2) := by ring
  rw [harg]
  have hbase : ∀ r : Fin 4,
      Real.cos (((r.val : ℤ) - 1 : ℤ) * (Real.pi / 2)) =
        (![0, 1, 0, -1] : Fin 4 → ℝ) r ∧
      Real.sin (((r.val : ℤ) - 1 : ℤ) * (Real.pi / 2)) =
        (![-1, 0, 1, 0] : Fin 4 → ℝ) r := by
    intro r
    fin_cases r
    · norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]
    · norm_num
    · norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]
    · have hpi : (((3 : ℕ) : ℤ) - 1 : ℤ) * (Real.pi / 2) = Real.pi := by norm_num; ring
      rw [hpi]; simp
  have hmod : d = ((d + 1) % 4 - 1) + 4 * ((d + 1) / 4) := by
    have := Int.emod_add_mul_ediv (d + 1) 4
    omega
  have hind : ∀ (n : ℤ) (r : ℤ),
      Real.cos (((r + 4 * n : ℤ) : ℝ) * (Real.pi / 2)) = Real.cos ((r : ℝ) * (Real.pi / 2)) ∧
      Real.sin (((r + 4 * n : ℤ) : ℝ) * (Real.pi / 2)) = Real.sin ((r : ℝ) * (Real.pi / 2)) := by
    intro n r
    have h2pi : ((r + 4 * n : ℤ) : ℝ) * (Real.pi / 2) =
        (r : ℝ) * (Real.pi / 2) + n * (2 * Real.pi) := by
      push_cast; ring
    rw [h2pi]
    exact ⟨Real.cos_add_int_mul_two_pi _ n, Real.sin_add_int_mul_two_pi _ n⟩
  have hr0 : 0 ≤ (d + 1) % 4 := Int.emod_nonneg (d + 1) (by omega)
  have hr4 : (d + 1) % 4 < 4 := Int.emod_lt_of_pos (d + 1) (by omega)
  let rFin : Fin 4 := ⟨((d + 1) % 4).toNat, by
    have : ((d + 1) % 4).toNat < 4 := (Int.toNat_lt hr0).mpr hr4
    exact this⟩
  have hr_eq : (rFin.val : ℤ) = (d + 1) % 4 := Int.toNat_of_nonneg hr0
  have hc_lhs : Real.cos ((d : ℝ) * (Real.pi / 2)) =
      Real.cos (((rFin.val : ℤ) - 1 : ℤ) * (Real.pi / 2)) := by
    conv_lhs => rw [hmod, (hind ((d + 1) / 4) ((d + 1) % 4 - 1)).1]
    rw [hr_eq]
  have hs_lhs : Real.sin ((d : ℝ) * (Real.pi / 2)) =
      Real.sin (((rFin.val : ℤ) - 1 : ℤ) * (Real.pi / 2)) := by
    conv_lhs => rw [hmod, (hind ((d + 1) / 4) ((d + 1) % 4 - 1)).2]
    rw [hr_eq]
  rw [hc_lhs, hs_lhs]
  exact hbase rFin

private lemma centeredModes_eq_special_twelve :
    centeredCosMode 12 0 5 = constVec 12 1 ∧
      centeredCosMode 12 3 5 = -fiveBinQuadCosVec ∧
      centeredSinMode 12 3 5 = fiveBinQuadSinVec := by
  refine ⟨funext fun i ↦ by simp [centeredCosMode], ?_, ?_⟩
  · ext i
    simp only [centeredCosMode_apply, Nat.cast_ofNat, Pi.neg_apply, fiveBinQuadCosVec]
    have h := (cos_sin_half_pi_mul ((i : ℤ) - 5)).1
    have hid : ((i : ℤ) - (5 : Fin 12) : ℤ) = (i : ℤ) - 5 := rfl
    rw [hid, h]
    fin_cases i <;> norm_num
  · ext i
    simp only [centeredSinMode_apply, Nat.cast_ofNat, fiveBinQuadSinVec]
    have h := (cos_sin_half_pi_mul ((i : ℤ) - 5)).2
    have hid : ((i : ℤ) - (5 : Fin 12) : ℤ) = (i : ℤ) - 5 := rfl
    rw [hid, h]
    fin_cases i <;> norm_num

private lemma dotProduct_altVec_centeredModes (k : ℕ) (hk : 2 * k < 12) :
    dotProduct (altVec 12) (centeredCosMode 12 k 5) = 0 ∧
      dotProduct (altVec 12) (centeredSinMode 12 k 5) = 0 := by
  have hc6 : ∀ i : Fin 12, Real.cos (2 * Real.pi * 6 * (((i : ℤ) - 5 : ℤ) : ℝ) / 12) =
      -(altVec 12 i) := by
    intro i
    have harg : 2 * Real.pi * 6 * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 =
        (((i : ℤ) - 5 : ℤ) : ℝ) * Real.pi := by ring
    rw [harg, Real.cos_int_mul_pi]
    fin_cases i <;> norm_num [altVec_apply]
  have hcos_neg : ∀ i : Fin 12,
      altVec 12 i * centeredCosMode 12 k 5 i =
        -(1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (((6 : ℤ) - k : ℤ) : ℝ) * (((i : ℤ) - 5 : ℤ) : ℝ) /
            12) +
          Real.cos (2 * Real.pi * (((6 : ℤ) + k : ℤ) : ℝ) * (((i : ℤ) - 5 : ℤ) : ℝ) / 12)) := by
    intro i
    rw [show altVec 12 i = -Real.cos (2 * Real.pi * 6 * (((i : ℤ) - 5 : ℤ) : ℝ) / 12) by
      rw [hc6 i, neg_neg]]
    simp only [centeredCosMode]
    have hid : (((i : ℤ) - (5 : Fin 12) : ℤ) : ℝ) = (((i : ℤ) - 5 : ℤ) : ℝ) := rfl
    rw [hid]
    have ha : 2 * Real.pi * (((6 : ℤ) - k : ℤ) : ℝ) * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 =
        2 * Real.pi * 6 * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 -
          2 * Real.pi * k * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 := by
      push_cast; ring
    have hb : 2 * Real.pi * (((6 : ℤ) + k : ℤ) : ℝ) * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 =
        2 * Real.pi * 6 * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 +
          2 * Real.pi * k * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 := by
      push_cast; ring
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    ring
  have hsin_neg : ∀ i : Fin 12,
      altVec 12 i * centeredSinMode 12 k 5 i =
        -(1 / 2 : ℝ) * (Real.sin (2 * Real.pi * (((6 : ℤ) + k : ℤ) : ℝ) * (((i : ℤ) - 5 : ℤ) : ℝ) /
            12) -
          Real.sin (2 * Real.pi * (((6 : ℤ) - k : ℤ) : ℝ) * (((i : ℤ) - 5 : ℤ) : ℝ) / 12)) := by
    intro i
    rw [show altVec 12 i = -Real.cos (2 * Real.pi * 6 * (((i : ℤ) - 5 : ℤ) : ℝ) / 12) by
      rw [hc6 i, neg_neg]]
    simp only [centeredSinMode]
    have hid : (((i : ℤ) - (5 : Fin 12) : ℤ) : ℝ) = (((i : ℤ) - 5 : ℤ) : ℝ) := rfl
    rw [hid]
    have ha : 2 * Real.pi * (((6 : ℤ) - k : ℤ) : ℝ) * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 =
        2 * Real.pi * 6 * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 -
          2 * Real.pi * k * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 := by
      push_cast; ring
    have hb : 2 * Real.pi * (((6 : ℤ) + k : ℤ) : ℝ) * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 =
        2 * Real.pi * 6 * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 +
          2 * Real.pi * k * (((i : ℤ) - 5 : ℤ) : ℝ) / 12 := by
      push_cast; ring
    rw [ha, hb, Real.sin_sub, Real.sin_add]
    ring
  obtain ⟨hc1, hs1⟩ := sum_centeredCos_sin_of_unitaryDFT1D ⟨6, by omega⟩ ⟨k, by omega⟩ (5 : Fin 12)
  obtain ⟨hc2, hs2⟩ := centeredMode_dot_aux (n := 12) (k := 6) (l := k) (by omega) (by omega) 5
  have hne1 : (⟨6, by omega⟩ : Fin 12) ≠ ⟨k, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hne2 : ¬ (6 + k = 0 ∨ 6 + k = 12) := by omega
  simp only [hne1, ↓reduceIte] at hc1
  simp only [hne2, ↓reduceIte] at hc2
  constructor
  · simp only [dotProduct, hcos_neg, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ x : Fin 12, Real.cos (2 * Real.pi * (((6 : ℤ) - k : ℤ) : ℝ) *
        (((x : ℤ) - 5 : ℤ) : ℝ) / 12)) = 0 := hc1
    have h2 : (∑ j : Fin 12, Real.cos (2 * Real.pi * (((6 : ℤ) + k : ℤ) : ℝ) *
        (((j : ℤ) - 5 : ℤ) : ℝ) / 12)) = 0 := hc2
    rw [h1, h2]; ring
  · simp only [dotProduct, hsin_neg, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin 12, Real.sin (2 * Real.pi * (((6 : ℤ) + k : ℤ) : ℝ) *
        (((j : ℤ) - 5 : ℤ) : ℝ) / 12)) = 0 := hs2
    have h2 : (∑ j : Fin 12, Real.sin (2 * Real.pi * (((6 : ℤ) - k : ℤ) : ℝ) *
        (((j : ℤ) - 5 : ℤ) : ℝ) / 12)) = 0 := hs1
    rw [h1, h2]; ring

private lemma fiveBinTwelveV_col (α : Fin 12) :
    (fun i ↦ fiveBinTwelveV i α) = match α with
      | 0 => (1 / Real.sqrt 12) • centeredCosMode 12 0 5
      | 1 => Real.sqrt (1 / 6) • centeredCosMode 12 1 5
      | 2 => Real.sqrt (1 / 6) • centeredSinMode 12 1 5
      | 3 => Real.sqrt (1 / 6) • centeredCosMode 12 2 5
      | 4 => Real.sqrt (1 / 6) • centeredSinMode 12 2 5
      | 5 => Real.sqrt (1 / 6) • centeredCosMode 12 4 5
      | 6 => Real.sqrt (1 / 6) • centeredSinMode 12 4 5
      | 7 => Real.sqrt (1 / 6) • centeredCosMode 12 5 5
      | 8 => Real.sqrt (1 / 6) • centeredSinMode 12 5 5
      | 9 => (-Real.sqrt (1 / 6)) • centeredCosMode 12 3 5
      | 10 => Real.sqrt (1 / 6) • centeredSinMode 12 3 5
      | 11 => (1 / Real.sqrt 12) • altVec 12 := by
  fin_cases α <;> ext i <;>
    simp [fiveBinTwelveV, centeredModes_eq_special_twelve.1,
      centeredModes_eq_special_twelve.2.1, centeredModes_eq_special_twelve.2.2]

private lemma fiveBinTwelveV_gram : fiveBinTwelveVᵀ * fiveBinTwelveV = 1 := by
  ext α β
  rw [Matrix.mul_apply, Matrix.one_apply]
  change dotProduct (fun i ↦ fiveBinTwelveV i α) (fun i ↦ fiveBinTwelveV i β) =
    if α = β then 1 else 0
  have h12 : (1 / Real.sqrt 12) * (1 / Real.sqrt 12) * 12 = 1 := by
    rw [one_div, ← mul_inv, ← Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by norm_num)]
    norm_num
  have h6 : Real.sqrt (1 / 6) * Real.sqrt (1 / 6) * 6 = 1 := by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  norm_num at h12 h6
  rw [mul_assoc] at h12 h6
  have hcc : ∀ {k l : ℕ}, 2 * k < 12 → 2 * l < 12 →
      dotProduct (centeredCosMode 12 k 5) (centeredCosMode 12 l 5) =
        if k = l then (if k = 0 then 12 else 6) else 0 := fun hk hl ↦ by
    have h := (dotProduct_centeredModes hk hl (5 : Fin 12)).1
    norm_num at h
    exact h
  have hcs : ∀ {k l : ℕ}, 2 * k < 12 → 2 * l < 12 →
      dotProduct (centeredCosMode 12 k 5) (centeredSinMode 12 l 5) = 0 := fun hk hl ↦
    (dotProduct_centeredModes hk hl (5 : Fin 12)).2.1
  have hsc : ∀ {k l : ℕ}, 2 * k < 12 → 2 * l < 12 →
      dotProduct (centeredSinMode 12 k 5) (centeredCosMode 12 l 5) = 0 := fun hk hl ↦ by
    rw [dotProduct_comm]; exact hcs hl hk
  have hss : ∀ {k l : ℕ}, 2 * k < 12 → 2 * l < 12 →
      dotProduct (centeredSinMode 12 k 5) (centeredSinMode 12 l 5) =
        if k = l then (if k = 0 then 0 else 6) else 0 := fun hk hl ↦ by
    have h := (dotProduct_centeredModes hk hl (5 : Fin 12)).2.2
    norm_num at h
    exact h
  have hac : ∀ {k : ℕ}, 2 * k < 12 →
      dotProduct (altVec 12) (centeredCosMode 12 k 5) = 0 := fun hk ↦
    (dotProduct_altVec_centeredModes _ hk).1
  have hca : ∀ {k : ℕ}, 2 * k < 12 →
      dotProduct (centeredCosMode 12 k 5) (altVec 12) = 0 := fun hk ↦ by
    rw [dotProduct_comm]; exact hac hk
  have has : ∀ {k : ℕ}, 2 * k < 12 →
      dotProduct (altVec 12) (centeredSinMode 12 k 5) = 0 := fun hk ↦
    (dotProduct_altVec_centeredModes _ hk).2
  have hsa : ∀ {k : ℕ}, 2 * k < 12 →
      dotProduct (centeredSinMode 12 k 5) (altVec 12) = 0 := fun hk ↦ by
    rw [dotProduct_comm]; exact has hk
  have haa : dotProduct (altVec 12) (altVec 12) = 12 := by
    simp [dotProduct, sum_fin_twelve_ns, altVec_apply]; norm_num
  rw [fiveBinTwelveV_col α, fiveBinTwelveV_col β]
  fin_cases α <;> fin_cases β <;>
    dsimp only <;>
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] <;>
    first
    | (rw [hcc (by omega) (by omega)]; norm_num [h12, h6])
    | (rw [hcs (by omega) (by omega)]; norm_num)
    | (rw [hsc (by omega) (by omega)]; norm_num)
    | (rw [hss (by omega) (by omega)]; norm_num [h6])
    | (rw [hac (by omega)]; norm_num)
    | (rw [hca (by omega)]; norm_num)
    | (rw [has (by omega)]; norm_num)
    | (rw [hsa (by omega)]; norm_num)
    | (rw [haa]; norm_num [h12])

private lemma fiveBinTwelveSingularValues_anti : Antitone fiveBinTwelveSingularValues := by
  have hsqrt_lo : 1.7 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_hi : Real.sqrt 3 < 1.8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  intro α β hab
  fin_cases α <;> fin_cases β <;>
    first | (exfalso; exact absurd hab (by decide)) |
      (dsimp [fiveBinTwelveSingularValues]; linarith)

private lemma fiveBinTwelve_mul_V :
    fiveBinMatrix 12 * fiveBinTwelveV =
      fiveBinTwelveU * Matrix.diagonal fiveBinTwelveSingularValues := by
  ext i α
  have hcol : (fiveBinMatrix 12 * fiveBinTwelveV) i α =
      (fiveBinMatrix 12 *ᵥ (fun j ↦ fiveBinTwelveV j α)) i := rfl
  have hU_entry : fiveBinTwelveU i α =
      (if α = 5 ∨ α = 6 ∨ α = 7 ∨ α = 8 then (-1 : ℝ) else 1) *
        (fun j ↦ fiveBinTwelveV j α) i := by
    simp only [fiveBinTwelveU, Matrix.of_apply]
    split_ifs <;> ring
  rw [hcol, Matrix.mul_diagonal, hU_entry, fiveBinTwelveV_col]
  have heig := fiveBinMatrix_mulVec_centeredModes (n := 12) (by omega)
  have hvals := fiveBinFourierEigenvalue_twelve_values
  have hker := fiveBinTwelveKernel_basis_mem
  fin_cases α <;> dsimp only
  · simp only [Matrix.mulVec_smul, (heig 0 5).1, hvals.1, one_smul, Pi.smul_apply, smul_eq_mul,
      fiveBinTwelveSingularValues]
    norm_num
  · simp only [Matrix.mulVec_smul, (heig 1 5).1, hvals.2.1, Pi.smul_apply, smul_eq_mul,
      fiveBinTwelveSingularValues]
    split_ifs with h <;> first | (exfalso; revert h; decide) | norm_num; ring
  · simp only [Matrix.mulVec_smul, (heig 1 5).2, hvals.2.1, Pi.smul_apply, smul_eq_mul,
      fiveBinTwelveSingularValues]
    split_ifs with h <;> first | (exfalso; revert h; decide) | norm_num; ring
  · simp only [Matrix.mulVec_smul, (heig 2 5).1, hvals.2.2.1, Pi.smul_apply,
      smul_eq_mul, fiveBinTwelveSingularValues]
    split_ifs with h <;> first | (exfalso; revert h; decide) | norm_num; ring
  · simp only [Matrix.mulVec_smul, (heig 2 5).2, hvals.2.2.1, Pi.smul_apply,
      smul_eq_mul, fiveBinTwelveSingularValues]
    split_ifs with h <;> first | (exfalso; revert h; decide) | norm_num; ring
  · simp only [Matrix.mulVec_smul, (heig 4 5).1, hvals.2.2.2.1, Pi.smul_apply,
      smul_eq_mul, fiveBinTwelveSingularValues]
    split_ifs with h <;> first | (exfalso; revert h; decide) | norm_num; ring
  · simp only [Matrix.mulVec_smul, (heig 4 5).2, hvals.2.2.2.1, Pi.smul_apply,
      smul_eq_mul, fiveBinTwelveSingularValues]
    split_ifs with h <;> first | (exfalso; revert h; decide) | norm_num; ring
  · simp only [Matrix.mulVec_smul, (heig 5 5).1, hvals.2.2.2.2, Pi.smul_apply,
      smul_eq_mul, fiveBinTwelveSingularValues]
    split_ifs with h <;> first | (exfalso; revert h; decide) | norm_num; ring
  · simp only [Matrix.mulVec_smul, (heig 5 5).2, hvals.2.2.2.2, Pi.smul_apply,
      smul_eq_mul, fiveBinTwelveSingularValues]
    split_ifs with h <;> first | (exfalso; revert h; decide) | norm_num; ring
  · rw [centeredModes_eq_special_twelve.2.1, Matrix.mulVec_smul, Matrix.mulVec_neg, hker.2.1]
    simp [fiveBinTwelveSingularValues]
  · rw [centeredModes_eq_special_twelve.2.2, Matrix.mulVec_smul, hker.2.2.1]
    simp [fiveBinTwelveSingularValues]
  · rw [Matrix.mulVec_smul, hker.1]
    simp [fiveBinTwelveSingularValues]

/-- `fiveBinTwelveFullSVD` is a genuine full ordered orthogonal SVD of `fiveBinMatrix 12`. -/
theorem isFullSVD_fiveBinTwelveFullSVD :
    fiveBinTwelveFullSVD.IsFullSVD (fiveBinMatrix 12) := by
  have hV_mem : fiveBinTwelveV ∈ Matrix.orthogonalGroup (Fin 12) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 12) ℝ).mpr fiveBinTwelveV_gram
  have hU_mem : fiveBinTwelveU ∈ Matrix.orthogonalGroup (Fin 12) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext α β
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsign : ∀ x : Fin 12,
        (fun i ↦ fiveBinTwelveU i x) =
          (if x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 then (-1 : ℝ) else 1) •
            (fun i ↦ fiveBinTwelveV i x) := fun x ↦ by
      ext i; simp only [fiveBinTwelveU, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    change dotProduct (fun i ↦ fiveBinTwelveU i α) (fun i ↦ fiveBinTwelveU i β) =
      if α = β then 1 else 0
    rw [hsign α, hsign β, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hdot := congrFun (congrFun fiveBinTwelveV_gram α) β
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hdot
    change dotProduct (fun i ↦ fiveBinTwelveV i α) (fun i ↦ fiveBinTwelveV i β) =
      if α = β then 1 else 0 at hdot
    rw [hdot]
    by_cases hab : α = β
    · subst hab; simp only [↓reduceIte]; split_ifs <;> norm_num
    · simp [hab]
  have hs_nonneg : ∀ α : Fin 12, 0 ≤ fiveBinTwelveSingularValues α := fun α ↦ by
    have hsqrt : 1.5 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    fin_cases α <;> dsimp [fiveBinTwelveSingularValues] <;> linarith
  have hT_eq : fiveBinMatrix 12 = fiveBinTwelveFullSVD.eval := by
    have hVVt : fiveBinTwelveV * fiveBinTwelveVᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin 12) ℝ).mp hV_mem
    have hsig : fiveBinTwelveFullSVD.sigmaMatrix = Matrix.diagonal fiveBinTwelveSingularValues := by
      ext i j
      simp only [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [fiveBinTwelveFullSVD]
      · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
        simp [hij, hval]
    rw [Matrix.FullSVD.eval_def, hsig, show fiveBinTwelveFullSVD.U = fiveBinTwelveU from rfl,
      show fiveBinTwelveFullSVD.V = fiveBinTwelveV from rfl, ← fiveBinTwelve_mul_V,
      Matrix.mul_assoc, hVVt, Matrix.mul_one]
  exact ⟨hU_mem, hV_mem, hs_nonneg, fiveBinTwelveSingularValues_anti, hT_eq⟩

/-- Exact matrix rank of `fiveBinMatrix 12`: `rank = 9`. -/
theorem fiveBinMatrix_twelve_rank : (fiveBinMatrix 12).rank = 9 := by
  have hthin := isFullSVD_fiveBinTwelveFullSVD.toOrderedThinSVD
  have hcard := hthin.card_pos_eq_rank
  have h9 :
      (Finset.univ.filter fun i : Fin (min 12 12) ↦ 0 < fiveBinTwelveFullSVD.toThin.s i).card =
        9 := by
    have hsqrt : 1.5 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hfilt : (Finset.univ.filter fun i : Fin (min 12 12) ↦
        0 < fiveBinTwelveFullSVD.toThin.s i) =
        Finset.univ.filter fun i : Fin (min 12 12) ↦ (i : ℕ) < 9 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.FullSVD.toThin_s,
        fiveBinTwelveFullSVD, fiveBinTwelveSingularValues]
      fin_cases i <;> simp <;> linarith
    rw [hfilt, Fin.card_filter_val_lt]
    norm_num
  exact hcard.symm.trans h9

/-- Exact nullity of `fiveBinMatrix 12`: `dim (ker (fiveBinMatrix 12)) = 3`. -/
theorem finrank_ker_fiveBinMatrix_twelve :
    Module.finrank ℝ (LinearMap.ker (fiveBinMatrix 12).mulVecLin) = 3 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (fiveBinMatrix 12).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hrank : Module.finrank ℝ (LinearMap.range (fiveBinMatrix 12).mulVecLin) = 9 :=
    fiveBinMatrix_twelve_rank
  omega

/-- Exact singular values of `fiveBinMatrix 12` agree with `TauCeti`'s ordered singular value
spectrum `(toEuclideanLin (fiveBinMatrix 12)).singularValues`. -/
theorem singularValues_fiveBinMatrix_twelve (α : Fin 12) :
    (Matrix.toEuclideanLin (fiveBinMatrix 12)).singularValues α =
      fiveBinTwelveSingularValues α := by
  have h := isFullSVD_fiveBinTwelveFullSVD.singularValues_eq α
  simpa only [fiveBinTwelveFullSVD] using h.symm

end TwelveBinSVD

end Papers.arxiv_2407_03458
