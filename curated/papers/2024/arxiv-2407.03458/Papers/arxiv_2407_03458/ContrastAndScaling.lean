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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_03458.BenchmarkTests

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Contrast Regimes, Initialization Persistence, Scaling, and Azimuthal Fourier SVD (Sections 4–5)

Formalization of the contrast, initialization, regularization tradeoff, higher-resolution scaling,
and continuous azimuthal Fourier SVD results from Sections 4 (`Exploring the limits of deblurring`,
Table 3 and Figs. 7–10) and 5 (`From Experimentation to Data Analysis`, Eq. `\eqref{eq:Fourier}`)
of Sinethemba Neliswa Mamba and Pawel Danielewicz, *Analysis of Iterative Deblurring: No Explicit
Noise* (`a_draft.tex`, arXiv:2407.03458, revision dated 2025-11-04):

1. **Root Mean Squared Error (RMSE) functional (`a_draft.tex:512`, Table 3)**:
   `imageRMSE`, `imageRMSE_nonneg`, `imageRMSE_eq_zero_iff`, and exact blurred RMSE
   `imageRMSE_fiveBin_blurred_lowContrastSpike` (`√(23 / 6144) ≈ 0.061184`, matching Table 3 Fig. 7
   row `g`).
2. **Low-contrast interior non-uniqueness and reflection symmetry (Subsection 4.1, Fig. 7)**:
   `lowContrastSpike12` (`0.25` peak above uniform `0.75` background),
   `lowContrastSpike12_interior_nonuniqueness` (existence of strictly positive distinct consistent
   preimages fixed by classical RL), and `rlIter_cyclicReflectVec_eq_self` (preservation of cyclic
   reflection symmetry under difference-kernel RL iterations, explaining why odd kernel mode `v₁₀`
   vanishes in Fig. 7(b)).
3. **Initialization null-space persistence (Subsection 4.2, Fig. 9, `a_draft.tex:609`)**:
   `rlIter_init_nullspace_persistence` and `lowContrastSpike12_init_altVec_persistence`
   (`f^{(0)} = F + w` with `T *ᵥ w = 0` and `F + w ≥ 0` stays fixed at `F + w` for all `k`).
4. **Regularization tradeoff (Subsection 4.3, `a_draft.tex:648–654`)**:
   `regRLStep_breaks_alt_fixed_point` (`Λ > 0` breaks spurious alternating fixed points on a
   uniform background) and `regRLStep_biases_peak_target` (`Λ > 0` strictly attenuates sharp peaks
   of the true target).
5. **48-pixel 13-bin cubed blurring operator `(fiveBinMatrix 48) ^ 3` (Subsection 4.4, Fig. 10)**:
   `fiveBinMatrix_cube_isCyclicBanded_six` (cyclic bandwidth `6`, symmetry, nonnegativity,
   column-stochasticity) and `fiveBinMatrix_cube_mulVec_centeredModes` (identical Fourier
   eigenvectors with cubed eigenvalues `(fiveBinFourierEigenvalue 48 k) ^ 3`).
6. **Continuous azimuthal Fourier SVD and mirror-reflection equivariance (Section 5,
   Eq. `\eqref{eq:Fourier}`)**:
   `azimuthalFourierKernel`, `azimuthalTransferOp`, `azimuthalTransferOp_cos`,
   `azimuthalTransferOp_sin`, and `azimuthalTransferOp_mirror_equivariant`.

## Main declarations

- **RMSE & low-contrast regimes (Subsections 4.1–4.3)**:
  `Papers.arxiv_2407_03458.imageRMSE`, `Papers.arxiv_2407_03458.imageRMSE_nonneg`,
  `Papers.arxiv_2407_03458.imageRMSE_eq_zero_iff`,
  `Papers.arxiv_2407_03458.lowContrastSpike12`,
  `Papers.arxiv_2407_03458.imageRMSE_fiveBin_blurred_lowContrastSpike`,
  `Papers.arxiv_2407_03458.lowContrastSpike12_interior_nonuniqueness`,
  `Papers.arxiv_2407_03458.rlIter_cyclicReflectVec_eq_self`,
  `Papers.arxiv_2407_03458.rlIter_init_nullspace_persistence`,
  `Papers.arxiv_2407_03458.lowContrastSpike12_init_altVec_persistence`,
  `Papers.arxiv_2407_03458.regRLStep_breaks_alt_fixed_point`,
  `Papers.arxiv_2407_03458.regRLStep_biases_peak_target`.
- **48-pixel cubed kernel & continuous azimuthal Fourier SVD (Subsection 4.4 & Section 5)**:
  `Papers.arxiv_2407_03458.fiveBinMatrix_cube_isCyclicBanded_six`,
  `Papers.arxiv_2407_03458.fiveBinMatrix_cube_mulVec_centeredModes`,
  `Papers.arxiv_2407_03458.azimuthalFourierKernel`,
  `Papers.arxiv_2407_03458.azimuthalTransferOp`,
  `Papers.arxiv_2407_03458.azimuthalTransferOp_cos`,
  `Papers.arxiv_2407_03458.azimuthalTransferOp_sin`,
  `Papers.arxiv_2407_03458.azimuthalTransferOp_mirror_equivariant`.

## Source correspondence

- `a_draft.tex`, Sections 4–5:
  - Subsection 4.1 (`:509–565`, Table 3 & Fig. 7): `imageRMSE`,
    `imageRMSE_fiveBin_blurred_lowContrastSpike`, `lowContrastSpike12`,
    `lowContrastSpike12_interior_nonuniqueness`, `rlIter_cyclicReflectVec_eq_self`.
  - Subsection 4.2 (`:607–645`, Fig. 9): `rlIter_init_nullspace_persistence`,
    `lowContrastSpike12_init_altVec_persistence`.
  - Subsection 4.3 (`:648–654`): `regRLStep_breaks_alt_fixed_point`,
    `regRLStep_biases_peak_target`.
  - Subsection 4.4 (`:655–678`, Fig. 10): `fiveBinMatrix_cube_isCyclicBanded_six`,
    `fiveBinMatrix_cube_mulVec_centeredModes`.
  - Section 5, Eq. `\eqref{eq:Fourier}` (`:684–698`): `azimuthalFourierKernel`,
    `azimuthalTransferOp`, `azimuthalTransferOp_cos`, `azimuthalTransferOp_sin`,
    `azimuthalTransferOp_mirror_equivariant`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators Matrix

namespace Papers.arxiv_2407_03458

private lemma sum_fin_twelve_cs (f : Fin 12 → ℝ) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  ring

/-! ### 1. RMSE Functional and Low-Contrast Interior Non-Uniqueness (Subsection 4.1) -/

section LowContrastAndRMSE

/-- Root Mean Squared Error (RMSE) between a restored image `f` and ground-truth image `F` on
`Fin n` (`a_draft.tex:512`, Table 3): `√((∑ i, (f i - F i) ^ 2) / n)`. -/
noncomputable def imageRMSE {n : ℕ} (f F : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin n, (f i - F i) ^ 2) / n)

/-- `imageRMSE f F` is always nonnegative. -/
theorem imageRMSE_nonneg {n : ℕ} (f F : Fin n → ℝ) : 0 ≤ imageRMSE f F :=
  Real.sqrt_nonneg _

/-- For `0 < n`, `imageRMSE f F = 0` if and only if `f = F`. -/
theorem imageRMSE_eq_zero_iff {n : ℕ} (hn : 0 < n) (f F : Fin n → ℝ) :
    imageRMSE f F = 0 ↔ f = F := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ (∑ i : Fin n, (f i - F i) ^ 2) / n :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
  rw [imageRMSE, Real.sqrt_eq_zero hnonneg, div_eq_zero_iff, or_iff_left hn_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-- Low-contrast single-pixel spike on `Fin 12` (Fig. 7): intensity `1.0` at pixel `5` above a
uniform background of `0.75` (`3 / 4`). -/
noncomputable def lowContrastSpike12 : Fin 12 → ℝ :=
  constVec 12 (3 / 4) + (1 / 4 : ℝ) • pixelSpike 12 5

/-- Exact RMSE of the five-bin blurred image `fiveBinMatrix 12 *ᵥ lowContrastSpike12` relative to
`lowContrastSpike12`: `√(23 / 6144) ≈ 0.061184` (Table 3, Fig. 7 row `g`). -/
theorem imageRMSE_fiveBin_blurred_lowContrastSpike :
    imageRMSE (fiveBinMatrix 12 *ᵥ lowContrastSpike12) lowContrastSpike12 =
      Real.sqrt (23 / 6144) := by
  have hconst : fiveBinMatrix 12 *ᵥ constVec 12 (3 / 4) = constVec 12 (3 / 4) := by
    have h1 := (mulVec_constVec_one_of_isProbConserving
      (isProbConserving_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega)))
      (isSymm_fiveBinMatrix 12)).1
    have hsmul : constVec 12 (3 / 4) = (3 / 4 : ℝ) • constVec 12 1 := by
      ext i; simp [constVec_apply]
    rw [hsmul, Matrix.mulVec_smul, h1]
  have hdiff : fiveBinMatrix 12 *ᵥ lowContrastSpike12 - lowContrastSpike12 =
      (1 / 4 : ℝ) • (fiveBinMatrix 12 *ᵥ pixelSpike 12 5 - pixelSpike 12 5) := by
    dsimp [lowContrastSpike12]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hconst]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [imageRMSE]
  simp_rw [← Pi.sub_apply, hdiff]
  congr 1
  simp only [sum_fin_twelve_cs, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    fiveBinMatrix_twelve_mulVec_pixelSpike_five, pixelSpike_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Low-contrast interior non-uniqueness (Subsection 4.1, Fig. 7): on an elevated uniform
background (`0.75`), `lowContrastSpike12` admits distinct strictly positive consistent preimages
`F_alt = lowContrastSpike12 - w_ker` (`fiveBinMatrix 12 *ᵥ F_alt = fiveBinMatrix 12 *ᵥ F`) that
are exact fixed points of classical Richardson–Lucy (`Λ = 0`). -/
theorem lowContrastSpike12_interior_nonuniqueness :
    let w_ker : Fin 12 → ℝ := (1 / 48 : ℝ) • altVec 12 - (1 / 24 : ℝ) • fiveBinQuadCosVec
    let F_alt : Fin 12 → ℝ := lowContrastSpike12 - w_ker
    (∀ i : Fin 12, 0 < F_alt i) ∧
      F_alt ≠ lowContrastSpike12 ∧
      fiveBinMatrix 12 *ᵥ F_alt = fiveBinMatrix 12 *ᵥ lowContrastSpike12 ∧
      ∀ k : ℕ,
        (fiveBinMatrix 12).richardsonLucyIter
          (fiveBinMatrix 12 *ᵥ lowContrastSpike12) F_alt k = F_alt := by
  intro w_ker F_alt
  have hpos : ∀ i : Fin 12, 0 < F_alt i := fun i ↦ by
    fin_cases i <;>
      simp [F_alt, w_ker, lowContrastSpike12, constVec_apply, pixelSpike_apply,
        altVec_apply, fiveBinQuadCosVec_apply] <;> norm_num
  have hne : F_alt ≠ lowContrastSpike12 := fun h ↦ by
    have h0 := congrFun h 0
    simp [F_alt, w_ker, lowContrastSpike12, constVec_apply, pixelSpike_apply,
      altVec_apply, fiveBinQuadCosVec_apply] at h0
  have hw0 : fiveBinMatrix 12 *ᵥ w_ker = 0 := by
    dsimp [w_ker]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      fiveBinTwelveKernel_basis_mem.1, fiveBinTwelveKernel_basis_mem.2.1,
      smul_zero, smul_zero, sub_self]
  have hTF : fiveBinMatrix 12 *ᵥ F_alt = fiveBinMatrix 12 *ᵥ lowContrastSpike12 := by
    dsimp [F_alt]; rw [Matrix.mulVec_sub, hw0, sub_zero]
  have hcol : ∀ i : Fin 12, (fiveBinMatrix 12).colMass i ≠ 0 := fun i ↦ by
    rw [Matrix.colMass_eq_one_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega)) i]
    exact one_ne_zero
  have hg : ∀ j : Fin 12, (fiveBinMatrix 12 *ᵥ lowContrastSpike12) j ≠ 0 := fun j ↦ by
    have hpos_g : 0 < (fiveBinMatrix 12 *ᵥ lowContrastSpike12) j := by
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (fiveBinMatrix_nonneg 12 j i) ?_)
        ⟨j, Finset.mem_univ j, mul_pos ?_ ?_⟩
      · fin_cases i <;> simp [lowContrastSpike12, constVec_apply, pixelSpike_apply] <;> norm_num
      · simp [fiveBinMatrix_apply]
      · fin_cases j <;> norm_num [lowContrastSpike12, constVec_apply, pixelSpike_apply]
    exact hpos_g.ne'
  refine ⟨hpos, hne, hTF, fun k ↦
    Matrix.richardsonLucyIter_eq_self_of_mulVec_eq hTF hcol (fun j _ _ ↦ hg j) k⟩

private lemma colMass_cyclicReflectVec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsDifferenceKernelMatrix T) (c i : Fin n) :
    T.colMass (c + c - i) = T.colMass i := by
  have hsym := hT.isSymm
  have hconst : T *ᵥ constVec n 1 = cyclicReflectVec c (T *ᵥ constVec n 1) := by
    rw [← hT.mulVec_cyclicReflectVec c (constVec n 1)]
    congr 1
  have hcoord := congrFun hconst i
  simp only [Matrix.mulVec, dotProduct, constVec_apply, mul_one, cyclicReflectVec_apply] at hcoord
  have hrow : ∀ x : Fin n, ∑ j : Fin n, T x j = T.colMass x := fun x ↦ by
    rw [Matrix.colMass_apply]; exact Finset.sum_congr rfl fun j _ ↦ hsym.apply j x
  rw [hrow i, hrow (c + c - i)] at hcoord
  exact hcoord.symm

/-- Reflection-symmetry invariance of classical Richardson–Lucy for any difference-kernel matrix
`T`: if both `g` and `f₀` are reflection-symmetric around `c`, then every iterate `f^{(k)}` is
reflection-symmetric around `c` (explaining why odd-parity kernel modes vanish in Fig. 7(b)). -/
theorem rlIter_cyclicReflectVec_eq_self {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsDifferenceKernelMatrix T) (c : Fin n) {g f₀ : Fin n → ℝ}
    (hg : cyclicReflectVec c g = g) (hf₀ : cyclicReflectVec c f₀ = f₀) (k : ℕ) :
    cyclicReflectVec c (T.richardsonLucyIter g f₀ k) = T.richardsonLucyIter g f₀ k := by
  have : NeZero n := ⟨(Fin.pos c).ne'⟩
  induction k with
  | zero => exact hf₀
  | succ k ih =>
    ext i
    rw [Matrix.richardsonLucyIter_succ, cyclicReflectVec_apply,
      Matrix.richardsonLucyStep_apply, Matrix.richardsonLucyStep_apply,
      Matrix.richardsonLucyAmp_apply, Matrix.richardsonLucyAmp_apply]
    have hcol := colMass_cyclicReflectVec hT c i
    have hTf : T *ᵥ (T.richardsonLucyIter g f₀ k) =
        cyclicReflectVec c (T *ᵥ (T.richardsonLucyIter g f₀ k)) := by
      conv_lhs => rw [← ih]
      exact hT.mulVec_cyclicReflectVec c _
    have hsum :
        ∑ j : Fin n, T j (c + c - i) *
          (g j / (T *ᵥ T.richardsonLucyIter g f₀ k) j) =
        ∑ j : Fin n, T j i *
          (g j / (T *ᵥ T.richardsonLucyIter g f₀ k) j) := by
      let refl : Fin n ≃ Fin n :=
        { toFun := fun j ↦ c + c - j
          invFun := fun j ↦ c + c - j
          left_inv := fun j ↦ sub_sub_cancel (c + c) j
          right_inv := fun j ↦ sub_sub_cancel (c + c) j }
      refine Fintype.sum_equiv refl _ _ fun j ↦ ?_
      simp only [refl, Equiv.coe_fn_mk]
      have hTentry : T j (c + c - i) = T (c + c - j) i := by
        have h1 := congrFun (hT.mulVec_cyclicReflectVec c (Pi.single (c + c - i) 1)) (c + c - j)
        have hrefl_single : cyclicReflectVec c (Pi.single (M := fun _ ↦ ℝ) (c + c - i) 1) =
            Pi.single i 1 := by
          ext x
          simp only [cyclicReflectVec_apply, Pi.single_apply]
          by_cases hx : c + c - x = c + c - i
          · have : x = i := by
              have hxx := congrArg (fun y ↦ c + c - y) hx
              simpa only [sub_sub_cancel] using hxx
            simp [this]
          · have : x ≠ i := fun h ↦ hx (by rw [h])
            simp [hx, this]
        rw [hrefl_single] at h1
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cyclicReflectVec_apply] at h1
        rw [sub_sub_cancel (c + c) j] at h1
        exact h1.symm
      have hgj : g j = g (c + c - j) := (congrFun hg j).symm
      have hTfj : (T *ᵥ T.richardsonLucyIter g f₀ k) j =
          (T *ᵥ T.richardsonLucyIter g f₀ k) (c + c - j) :=
        congrFun hTf j
      rw [hTentry, hgj, hTfj]
    have hfi : T.richardsonLucyIter g f₀ k (c + c - i) = T.richardsonLucyIter g f₀ k i :=
      congrFun ih i
    rw [hcol, hsum, hfi]

end LowContrastAndRMSE

/-! ### 2. Initialization Persistence and Regularization Tradeoff (Subsections 4.2–4.3) -/

section InitializationAndRegularization

/-- Null-space initialization persistence (Subsection 4.2, Fig. 9, `a_draft.tex:609`): when
`g = T *ᵥ F` has strictly positive entries and `w ∈ ker T` satisfies `0 ≤ F i + w i` for all `i`,
starting classical Richardson–Lucy at `f^{(0)} = F + w` leaves `F + w` completely unchanged at
every iteration `k`. -/
theorem rlIter_init_nullspace_persistence {m n : Type*} [Fintype m] [Fintype n]
    {T : Matrix m n ℝ} (hcol : ∀ i, T.colMass i ≠ 0)
    {F w : n → ℝ} (hg : ∀ j, (T *ᵥ F) j ≠ 0) (hw : T *ᵥ w = 0) (k : ℕ) :
    T.richardsonLucyIter (T *ᵥ F) (F + w) k = F + w :=
  Matrix.richardsonLucyIter_add_of_mulVec_eq_zero rfl hcol (fun j ↦ hg j) hw k

/-- Explicit low-contrast initialization persistence on `Fin 12` (Fig. 9): starting classical RL
on `fiveBinMatrix 12 *ᵥ lowContrastSpike12` from `lowContrastSpike12 + c • altVec 12` (`|c| ≤ 3/4`)
preserves the spurious alternating mode `c • altVec 12` at every step `k`. -/
theorem lowContrastSpike12_init_altVec_persistence (c : ℝ) (k : ℕ) :
    (fiveBinMatrix 12).richardsonLucyIter (fiveBinMatrix 12 *ᵥ lowContrastSpike12)
      (lowContrastSpike12 + c • altVec 12) k = lowContrastSpike12 + c • altVec 12 := by
  have hcol : ∀ i : Fin 12, (fiveBinMatrix 12).colMass i ≠ 0 := fun i ↦ by
    rw [Matrix.colMass_eq_one_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega)) i]
    exact one_ne_zero
  have hg : ∀ j : Fin 12, (fiveBinMatrix 12 *ᵥ lowContrastSpike12) j ≠ 0 := fun j ↦ by
    have hpos_g : 0 < (fiveBinMatrix 12 *ᵥ lowContrastSpike12) j := by
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (fiveBinMatrix_nonneg 12 j i) ?_)
        ⟨j, Finset.mem_univ j, mul_pos ?_ ?_⟩
      · fin_cases i <;> norm_num [lowContrastSpike12, constVec_apply, pixelSpike_apply]
      · simp [fiveBinMatrix_apply]
      · fin_cases j <;> norm_num [lowContrastSpike12, constVec_apply, pixelSpike_apply]
    exact hpos_g.ne'
  have hw : fiveBinMatrix 12 *ᵥ (c • altVec 12) = 0 := by
    rw [Matrix.mulVec_smul, threeBinMatrix_twelve_mulVec_altVec.2, smul_zero]
  exact rlIter_init_nullspace_persistence hcol hg hw k

/-- Regularization breaks spurious alternating fixed points (Subsection 4.3, `a_draft.tex:650`):
for uniform data `g = constVec 12 (3 / 4)`, the alternating state
`f_osc = constVec 12 (3 / 4) + (1 / 8) • altVec 12` is fixed by classical RL (`Λ = 0`), whereas
for any `0 < Λ < 1`, `regRLStep` strictly damps even crests and boosts odd troughs. -/
theorem regRLStep_breaks_alt_fixed_point {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    let g : Fin 12 → ℝ := constVec 12 (3 / 4)
    let f_osc : Fin 12 → ℝ := constVec 12 (3 / 4) + (1 / 8 : ℝ) • altVec 12
    regRLStep (fiveBinMatrix 12) g 0 f_osc = f_osc ∧
      regRLStep (fiveBinMatrix 12) g lam f_osc ≠ f_osc ∧
      regRLStep (fiveBinMatrix 12) g lam f_osc 0 < f_osc 0 ∧
      f_osc 1 < regRLStep (fiveBinMatrix 12) g lam f_osc 1 := by
  intro g f_osc
  have hT_const : fiveBinMatrix 12 *ᵥ constVec 12 (3 / 4) = constVec 12 (3 / 4) := by
    have h1' := (mulVec_constVec_one_of_isProbConserving
      (isProbConserving_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega)))
      (isSymm_fiveBinMatrix 12)).1
    have hsmul : constVec 12 (3 / 4) = (3 / 4 : ℝ) • constVec 12 1 := by
      ext i; simp [constVec_apply]
    rw [hsmul, Matrix.mulVec_smul, h1']
  have hTf : fiveBinMatrix 12 *ᵥ f_osc = g := by
    dsimp [f_osc, g]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hT_const,
      threeBinMatrix_twelve_mulVec_altVec.2, smul_zero, add_zero]
  have hamp_one : ∀ i : Fin 12, (fiveBinMatrix 12).richardsonLucyAmp g f_osc i = 1 := fun i ↦ by
    rw [rlAmp_eq_sum_of_isProbConserving
      (isProbConserving_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega))), hTf]
    have hdiv : ∀ j : Fin 12, g j / g j = 1 := fun j ↦ div_self (by norm_num [g, constVec_apply])
    simp_rw [hdiv, mul_one]
    exact Matrix.colMass_eq_one_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega)) i
  have hfixed0 : regRLStep (fiveBinMatrix 12) g 0 f_osc = f_osc := by
    ext i
    rw [regRLStep_apply, hamp_one i]
    simp [tvRegFactor_apply]
  have hsee := tvRegFactor_altVec_seesaw_suppression (n := 12) (by decide) (by decide)
    (3 / 4) (by norm_num : (0 : ℝ) < 1 / 8) h0 h1
  have h0_eq : regRLStep (fiveBinMatrix 12) g lam f_osc 0 = (1 / (1 + lam)) * f_osc 0 := by
    rw [regRLStep_apply, hamp_one 0, one_mul, ((hsee 0).1 (by decide)).1]
  have h1_eq : regRLStep (fiveBinMatrix 12) g lam f_osc 1 = (1 / (1 - lam)) * f_osc 1 := by
    rw [regRLStep_apply, hamp_one 1, one_mul, ((hsee 1).2 (by decide)).1]
  have hf0_pos : 0 < f_osc 0 := by simp [f_osc, constVec_apply, altVec_apply]; norm_num
  have hf1_pos : 0 < f_osc 1 := by simp [f_osc, constVec_apply, altVec_apply]; norm_num
  have hlt0 : regRLStep (fiveBinMatrix 12) g lam f_osc 0 < f_osc 0 := by
    rw [h0_eq, ← ((hsee 0).1 (by decide)).1]
    have hmul := mul_lt_mul_of_pos_right ((hsee 0).1 (by decide)).2 hf0_pos
    rwa [one_mul] at hmul
  have hgt1 : f_osc 1 < regRLStep (fiveBinMatrix 12) g lam f_osc 1 := by
    rw [h1_eq, ← ((hsee 1).2 (by decide)).1]
    have hmul := mul_lt_mul_of_pos_right ((hsee 1).2 (by decide)).2 hf1_pos
    rwa [one_mul] at hmul
  refine ⟨hfixed0, fun h ↦ hlt0.ne (congrFun h 0), hlt0, hgt1⟩

/-- Over-regularization bias on sharp peaks (Subsection 4.3, `a_draft.tex:653`): evaluated at the
true sharp target `lowContrastSpike12` (`F 5 = 1`, neighbors `3 / 4`), any `0 < Λ < 1` strictly
depresses the peak intensity to `1 / (1 + Λ) < 1`. -/
theorem regRLStep_biases_peak_target {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    regRLStep (fiveBinMatrix 12) (fiveBinMatrix 12 *ᵥ lowContrastSpike12) lam
      lowContrastSpike12 5 = 1 / (1 + lam) ∧
      regRLStep (fiveBinMatrix 12) (fiveBinMatrix 12 *ᵥ lowContrastSpike12) lam
        lowContrastSpike12 5 < lowContrastSpike12 5 := by
  have hamp : (fiveBinMatrix 12).richardsonLucyAmp
      (fiveBinMatrix 12 *ᵥ lowContrastSpike12) lowContrastSpike12 5 = 1 := by
    rw [rlAmp_eq_sum_of_isProbConserving
      (isProbConserving_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega)))]
    have hdiv : ∀ j : Fin 12,
        (fiveBinMatrix 12 *ᵥ lowContrastSpike12) j /
          (fiveBinMatrix 12 *ᵥ lowContrastSpike12) j = 1 := fun j ↦ by
      refine div_self (ne_of_gt ?_)
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (fiveBinMatrix_nonneg 12 j i) ?_)
        ⟨j, Finset.mem_univ j, mul_pos ?_ ?_⟩
      · fin_cases i <;> norm_num [lowContrastSpike12, constVec_apply, pixelSpike_apply]
      · simp [fiveBinMatrix_apply]
      · fin_cases j <;> norm_num [lowContrastSpike12, constVec_apply, pixelSpike_apply]
    simp_rw [hdiv, mul_one]
    exact Matrix.colMass_eq_one_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega)) 5
  have hF5 : lowContrastSpike12 5 = 1 := by
    simp [lowContrastSpike12, constVec_apply, pixelSpike_apply]; norm_num
  have hF4 : lowContrastSpike12 (5 - 1) = 3 / 4 := by
    rw [show (5 - 1 : Fin 12) = 4 from rfl]
    simp [lowContrastSpike12, constVec_apply, pixelSpike_apply]
  have hF6 : lowContrastSpike12 (5 + 1) = 3 / 4 := by
    rw [show (5 + 1 : Fin 12) = 6 from rfl]
    simp [lowContrastSpike12, constVec_apply, pixelSpike_apply]
  have hnotmin :
      ¬ (lowContrastSpike12 5 < lowContrastSpike12 (5 - 1) ∧
        lowContrastSpike12 5 < lowContrastSpike12 (5 + 1)) := by
    rintro ⟨hlt, _⟩; linarith
  have hmax :
      lowContrastSpike12 (5 - 1) < lowContrastSpike12 5 ∧
        lowContrastSpike12 (5 + 1) < lowContrastSpike12 5 := ⟨by linarith, by linarith⟩
  have htv : tvRegFactor lam lowContrastSpike12 5 = 1 / (1 + lam) := by
    simp only [tvRegFactor_apply, hnotmin, hmax, and_self, ↓reduceIte]
  rw [regRLStep_apply, hamp, htv, hF5, one_mul, mul_one]
  refine ⟨rfl, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

end InitializationAndRegularization

/-! ### 3. 48-Pixel 13-Bin Cubed Kernel and Continuous Azimuthal Fourier SVD (Sections 4.4–5) -/

section ScalingAndAzimuthalFourier

/-- Properties of the `48`-pixel `13`-bin trifold blurring matrix `(fiveBinMatrix 48) ^ 3`
(`a_draft.tex:659`, Fig. 10): cyclic bandwidth `6` (`13` active bins), symmetry, entrywise
nonnegativity, and column-stochasticity. -/
theorem fiveBinMatrix_cube_isCyclicBanded_six :
    Matrix.IsCyclicBanded 6 ((fiveBinMatrix 48) ^ 3) ∧
      ((fiveBinMatrix 48) ^ 3).IsSymm ∧
      (∀ j i : Fin 48, 0 ≤ ((fiveBinMatrix 48) ^ 3) j i) ∧
      (fiveBinMatrix 48) ^ 3 ∈ Matrix.colStochastic ℝ (Fin 48) := by
  have hcube : ∀ A : Matrix (Fin 48) (Fin 48) ℝ,
      Matrix.IsCyclicBanded 2 A → A.IsSymm → (∀ j i, 0 ≤ A j i) →
      A ∈ Matrix.colStochastic ℝ (Fin 48) →
      Matrix.IsCyclicBanded 6 (A ^ 3) ∧ (A ^ 3).IsSymm ∧
        (∀ j i, 0 ≤ (A ^ 3) j i) ∧ A ^ 3 ∈ Matrix.colStochastic ℝ (Fin 48) := by
    intro A hb1 hsym1 hnn1 hstoch1
    have hb2 : Matrix.IsCyclicBanded 4 (A * A) := by
      simpa using hb1.mul hb1
    have hb3 : Matrix.IsCyclicBanded 6 (A ^ 3) := by
      rw [pow_succ, pow_two]
      simpa using hb2.mul hb1
    have hsym3 : (A ^ 3).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_pow, hsym1.eq]
    have hnn2 : ∀ j i : Fin 48, 0 ≤ (A * A) j i := fun j i ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hnn1 j k) (hnn1 k i)
    have hnn3 : ∀ j i : Fin 48, 0 ≤ (A ^ 3) j i := fun j i ↦ by
      rw [pow_succ, pow_two, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hnn2 j k) (hnn1 k i)
    have hstoch3 : A ^ 3 ∈ Matrix.colStochastic ℝ (Fin 48) := by
      rw [Matrix.mem_colStochastic_iff_sum]
      refine ⟨hnn3, fun i ↦ ?_⟩
      have hmul_col : ∀ B C : Matrix (Fin 48) (Fin 48) ℝ,
          (∀ x, ∑ y, B y x = 1) → (∀ x, ∑ y, C y x = 1) → ∀ x, ∑ y, (B * C) y x = 1 :=
        fun B C hB hC x ↦ by
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, hB, one_mul]
          exact hC x
      have hcol1 : ∀ x : Fin 48, ∑ y, A y x = 1 :=
        (Matrix.mem_colStochastic_iff_sum.mp hstoch1).2
      rw [pow_succ, pow_two]
      exact hmul_col _ _ (hmul_col _ _ hcol1 hcol1) hcol1 i
    exact ⟨hb3, hsym3, hnn3, hstoch3⟩
  exact hcube (fiveBinMatrix 48) (isCyclicBanded_fiveBinMatrix 48) (isSymm_fiveBinMatrix 48)
    (fiveBinMatrix_nonneg 48) (fiveBinMatrix_mem_colStochastic (by omega))

/-- Spectral invariance of singular vectors and cubing of singular values for
`(fiveBinMatrix 48) ^ 3` (`a_draft.tex:659`): every Fourier mode `centeredCosMode 48 k c` and
`centeredSinMode 48 k c` remains an eigenvector with eigenvalue
`(fiveBinFourierEigenvalue 48 k) ^ 3`. -/
theorem fiveBinMatrix_cube_mulVec_centeredModes (k : ℕ) (c : Fin 48) :
    ((fiveBinMatrix 48) ^ 3) *ᵥ centeredCosMode 48 k c =
        (fiveBinFourierEigenvalue 48 k ^ 3) • centeredCosMode 48 k c ∧
      ((fiveBinMatrix 48) ^ 3) *ᵥ centeredSinMode 48 k c =
        (fiveBinFourierEigenvalue 48 k ^ 3) • centeredSinMode 48 k c := by
  obtain ⟨hcos, hsin⟩ := fiveBinMatrix_mulVec_centeredModes (n := 48) (by omega) k c
  have hpow3 : ∀ (A : Matrix (Fin 48) (Fin 48) ℝ) (v : Fin 48 → ℝ) (μ : ℝ),
      A *ᵥ v = μ • v → (A ^ 3) *ᵥ v = (μ ^ 3) • v := fun A v μ hv ↦ by
    calc (A ^ 3) *ᵥ v = A *ᵥ (A *ᵥ (A *ᵥ v)) := by
          rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = A *ᵥ (A *ᵥ (μ • v)) := by rw [hv]
      _ = A *ᵥ (μ • (A *ᵥ v)) := by rw [Matrix.mulVec_smul]
      _ = A *ᵥ (μ • (μ • v)) := by rw [hv]
      _ = μ • (μ • (A *ᵥ v)) := by rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = μ • (μ • (μ • v)) := by rw [hv]
      _ = (μ ^ 3) • v := by rw [smul_smul, smul_smul]; congr 1; ring
  exact ⟨hpow3 _ _ _ hcos, hpow3 _ _ _ hsin⟩

/-- Continuous symmetric azimuthal reaction-plane resolution kernel of order `N` with Fourier
singular values `σ : ℕ → ℝ` (`\eqref{eq:Fourier}`, `a_draft.tex:693`):
`K(Δφ) = (1 / (2π)) * (1 + 2 ∑_{m=1}^N σ_m cos(m Δφ))`. -/
noncomputable def azimuthalFourierKernel (N : ℕ) (σ : ℕ → ℝ) (Δφ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + 2 * ∑ m ∈ Finset.Icc 1 N, σ m * Real.cos ((m : ℝ) * Δφ))

/-- Continuous azimuthal reaction-plane transfer operator (`\eqref{eq:Fourier}`):
`(𝒯 f)(φ') = ∫_{-π}^{π} K(φ' - φ) f(φ) dφ`. -/
noncomputable def azimuthalTransferOp (N : ℕ) (σ : ℕ → ℝ) (f : ℝ → ℝ) (φ' : ℝ) : ℝ :=
  ∫ φ in (-Real.pi)..Real.pi, azimuthalFourierKernel N σ (φ' - φ) * f φ

private lemma intervalIntegral_finset_sum_of_continuous {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have main : ∀ s' : Finset ι, (∀ i ∈ s', Continuous (f i)) →
      (∫ x in a..b, ∑ i ∈ s', f i x) = (∑ i ∈ s', ∫ x in a..b, f i x) ∧
        Continuous (fun x ↦ ∑ i ∈ s', f i x) := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simpa using continuous_const⟩
    | insert i s'' hi ih =>
      intro hfs
      obtain ⟨hint, hcont⟩ := ih fun j hj ↦ hfs j (Finset.mem_insert_of_mem hj)
      have hi_cont := hfs i (Finset.mem_insert_self i s'')
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_insert hi]
        rw [intervalIntegral.integral_add (hi_cont.intervalIntegrable a b)
            (hcont.intervalIntegrable a b), hint]
      · simp_rw [Finset.sum_insert hi]
        exact hi_cont.add hcont
  exact (main s hf).1

private lemma integral_cos_mul_cos_two_pi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ φ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * φ) * Real.cos ((n : ℝ) * φ)) =
      if m = n then Real.pi else 0 := by
  have hprod : ∀ φ : ℝ, Real.cos ((m : ℝ) * φ) * Real.cos ((n : ℝ) * φ) =
      (1 / 2 : ℝ) * (Real.cos (((m : ℝ) - n) * φ) + Real.cos (((m : ℝ) + n) * φ)) := fun φ ↦ by
    have h1 := Real.cos_sub ((m : ℝ) * φ) ((n : ℝ) * φ)
    have h2 := Real.cos_add ((m : ℝ) * φ) ((n : ℝ) * φ)
    rw [show ((m : ℝ) - n) * φ = (m : ℝ) * φ - (n : ℝ) * φ by ring,
      show ((m : ℝ) + n) * φ = (m : ℝ) * φ + (n : ℝ) * φ by ring]
    linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hplus_ne : (m : ℝ) + n ≠ 0 := by positivity
  have hplus : (∫ φ in (-Real.pi)..Real.pi, Real.cos (((m : ℝ) + n) * φ)) = 0 := by
    rw [integral_comp_mul_left (fun x ↦ Real.cos x) hplus_ne, integral_cos,
      mul_neg, Real.sin_neg, sub_neg_eq_add,
      show ((m : ℝ) + n) * Real.pi = ((m + n : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
    simp
  rw [hplus, add_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const, ↓reduceIte,
      smul_eq_mul]
    ring
  · have hsub_ne : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
    have hsub : (∫ φ in (-Real.pi)..Real.pi, Real.cos (((m : ℝ) - n) * φ)) = 0 := by
      rw [integral_comp_mul_left (fun x ↦ Real.cos x) hsub_ne, integral_cos,
        mul_neg, Real.sin_neg, sub_neg_eq_add,
        show ((m : ℝ) - n) * Real.pi = ((m - n : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
      simp
    simp [hmn, hsub]

private lemma integral_sin_mul_sin_two_pi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ φ in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * φ) * Real.sin ((n : ℝ) * φ)) =
      if m = n then Real.pi else 0 := by
  have hprod : ∀ φ : ℝ, Real.sin ((m : ℝ) * φ) * Real.sin ((n : ℝ) * φ) =
      (1 / 2 : ℝ) * (Real.cos (((m : ℝ) - n) * φ) - Real.cos (((m : ℝ) + n) * φ)) := fun φ ↦ by
    have h1 := Real.cos_sub ((m : ℝ) * φ) ((n : ℝ) * φ)
    have h2 := Real.cos_add ((m : ℝ) * φ) ((n : ℝ) * φ)
    rw [show ((m : ℝ) - n) * φ = (m : ℝ) * φ - (n : ℝ) * φ by ring,
      show ((m : ℝ) + n) * φ = (m : ℝ) * φ + (n : ℝ) * φ by ring]
    linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hplus_ne : (m : ℝ) + n ≠ 0 := by positivity
  have hplus : (∫ φ in (-Real.pi)..Real.pi, Real.cos (((m : ℝ) + n) * φ)) = 0 := by
    rw [integral_comp_mul_left (fun x ↦ Real.cos x) hplus_ne, integral_cos,
      mul_neg, Real.sin_neg, sub_neg_eq_add,
      show ((m : ℝ) + n) * Real.pi = ((m + n : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
    simp
  rw [hplus, sub_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const, ↓reduceIte,
      smul_eq_mul]
    ring
  · have hsub_ne : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
    have hsub : (∫ φ in (-Real.pi)..Real.pi, Real.cos (((m : ℝ) - n) * φ)) = 0 := by
      rw [integral_comp_mul_left (fun x ↦ Real.cos x) hsub_ne, integral_cos,
        mul_neg, Real.sin_neg, sub_neg_eq_add,
        show ((m : ℝ) - n) * Real.pi = ((m - n : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
      simp
    simp [hmn, hsub]

private lemma integral_sin_mul_cos_two_pi (m n : ℕ) :
    (∫ φ in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * φ) * Real.cos ((n : ℝ) * φ)) = 0 := by
  have hprod : ∀ φ : ℝ, Real.sin ((m : ℝ) * φ) * Real.cos ((n : ℝ) * φ) =
      (1 / 2 : ℝ) * (Real.sin (((m : ℝ) + n) * φ) + Real.sin (((m : ℝ) - n) * φ)) := fun φ ↦ by
    have h1 := Real.sin_add ((m : ℝ) * φ) ((n : ℝ) * φ)
    have h2 := Real.sin_sub ((m : ℝ) * φ) ((n : ℝ) * φ)
    rw [show ((m : ℝ) + n) * φ = (m : ℝ) * φ + (n : ℝ) * φ by ring,
      show ((m : ℝ) - n) * φ = (m : ℝ) * φ - (n : ℝ) * φ by ring]
    linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : (∫ φ in (-Real.pi)..Real.pi, Real.sin (((m : ℝ) + n) * φ)) = 0 := by
    by_cases h0 : (m : ℝ) + n = 0
    · simp [h0]
    · rw [integral_comp_mul_left (fun x ↦ Real.sin x) h0, integral_sin]
      simp [Real.cos_neg]
  have h2 : (∫ φ in (-Real.pi)..Real.pi, Real.sin (((m : ℝ) - n) * φ)) = 0 := by
    by_cases h0 : (m : ℝ) - n = 0
    · simp [h0]
    · rw [integral_comp_mul_left (fun x ↦ Real.sin x) h0, integral_sin]
      simp [Real.cos_neg]
  rw [h1, h2, add_zero, mul_zero]

/-- Continuous azimuthal Fourier SVD cosine eigenfunction identity (`\eqref{eq:Fourier}`,
`a_draft.tex:693`): for every harmonic `1 ≤ n ≤ N`,
`∫_{-π}^π K(φ' - φ) cos(n φ) dφ = σ_n cos(n φ')`. -/
theorem azimuthalTransferOp_cos {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (σ : ℕ → ℝ) (φ' : ℝ) :
    azimuthalTransferOp N σ (fun φ ↦ Real.cos ((n : ℝ) * φ)) φ' =
      σ n * Real.cos ((n : ℝ) * φ') := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexpand : ∀ φ : ℝ,
      azimuthalFourierKernel N σ (φ' - φ) * Real.cos ((n : ℝ) * φ) =
        (1 / (2 * Real.pi)) * (Real.cos ((n : ℝ) * φ) +
          2 * ∑ m ∈ Finset.Icc 1 N,
            (σ m * Real.cos ((m : ℝ) * φ') * (Real.cos ((m : ℝ) * φ) * Real.cos ((n : ℝ) * φ)) +
             σ m * Real.sin ((m : ℝ) * φ') * (Real.sin ((m : ℝ) * φ) * Real.cos ((n : ℝ) * φ)))) :=
    fun φ ↦ by
      dsimp [azimuthalFourierKernel]
      have hsub : ∀ m : ℕ, Real.cos ((m : ℝ) * (φ' - φ)) =
          Real.cos ((m : ℝ) * φ') * Real.cos ((m : ℝ) * φ) +
            Real.sin ((m : ℝ) * φ') * Real.sin ((m : ℝ) * φ) := fun m ↦ by
        rw [show (m : ℝ) * (φ' - φ) = (m : ℝ) * φ' - (m : ℝ) * φ by ring, Real.cos_sub]
      simp_rw [hsub]
      rw [mul_assoc, add_mul, one_mul, mul_assoc (2 : ℝ), Finset.sum_mul]
      congr 3
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
  rw [azimuthalTransferOp]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_const_mul,
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcos0 : (∫ φ in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * φ)) = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [integral_comp_mul_left (fun x ↦ Real.cos x) hn0, integral_cos,
      mul_neg, Real.sin_neg, sub_neg_eq_add, Real.sin_nat_mul_pi, add_zero, smul_zero]
  rw [hcos0, zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum_of_continuous _ _ _ _ fun m _ ↦ by fun_prop]
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      (∫ φ in (-Real.pi)..Real.pi,
        (σ m * Real.cos ((m : ℝ) * φ') * (Real.cos ((m : ℝ) * φ) * Real.cos ((n : ℝ) * φ)) +
         σ m * Real.sin ((m : ℝ) * φ') * (Real.sin ((m : ℝ) * φ) * Real.cos ((n : ℝ) * φ)))) =
      if m = n then σ n * Real.cos ((n : ℝ) * φ') * Real.pi else 0 := fun m hm ↦ by
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_two_pi (Finset.mem_Icc.mp hm).1 hn1,
      integral_sin_mul_cos_two_pi m n]
    split_ifs with hmn
    · subst hmn; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 N) n]
  simp only [Finset.mem_Icc.mpr ⟨hn1, hnN⟩, ↓reduceIte]
  field_simp [hpi]

/-- Continuous azimuthal Fourier SVD sine eigenfunction identity: for every harmonic `1 ≤ n ≤ N`,
`∫_{-π}^π K(φ' - φ) sin(n φ) dφ = σ_n sin(n φ')`. -/
theorem azimuthalTransferOp_sin {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (σ : ℕ → ℝ) (φ' : ℝ) :
    azimuthalTransferOp N σ (fun φ ↦ Real.sin ((n : ℝ) * φ)) φ' =
      σ n * Real.sin ((n : ℝ) * φ') := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexpand : ∀ φ : ℝ,
      azimuthalFourierKernel N σ (φ' - φ) * Real.sin ((n : ℝ) * φ) =
        (1 / (2 * Real.pi)) * (Real.sin ((n : ℝ) * φ) +
          2 * ∑ m ∈ Finset.Icc 1 N,
            (σ m * Real.cos ((m : ℝ) * φ') * (Real.sin ((n : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) +
             σ m * Real.sin ((m : ℝ) * φ') * (Real.sin ((m : ℝ) * φ) * Real.sin ((n : ℝ) * φ)))) :=
    fun φ ↦ by
      dsimp [azimuthalFourierKernel]
      have hsub : ∀ m : ℕ, Real.cos ((m : ℝ) * (φ' - φ)) =
          Real.cos ((m : ℝ) * φ') * Real.cos ((m : ℝ) * φ) +
            Real.sin ((m : ℝ) * φ') * Real.sin ((m : ℝ) * φ) := fun m ↦ by
        rw [show (m : ℝ) * (φ' - φ) = (m : ℝ) * φ' - (m : ℝ) * φ by ring, Real.cos_sub]
      simp_rw [hsub]
      rw [mul_assoc, add_mul, one_mul, mul_assoc (2 : ℝ), Finset.sum_mul]
      congr 3
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
  rw [azimuthalTransferOp]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_const_mul,
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin0 : (∫ φ in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * φ)) = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [integral_comp_mul_left (fun x ↦ Real.sin x) hn0, integral_sin,
      mul_neg, Real.cos_neg, sub_self, smul_zero]
  rw [hsin0, zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum_of_continuous _ _ _ _ fun m _ ↦ by fun_prop]
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      (∫ φ in (-Real.pi)..Real.pi,
        (σ m * Real.cos ((m : ℝ) * φ') * (Real.sin ((n : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) +
         σ m * Real.sin ((m : ℝ) * φ') * (Real.sin ((m : ℝ) * φ) * Real.sin ((n : ℝ) * φ)))) =
      if m = n then σ n * Real.sin ((n : ℝ) * φ') * Real.pi else 0 := fun m hm ↦ by
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_mul_cos_two_pi n m,
      integral_sin_mul_sin_two_pi (Finset.mem_Icc.mp hm).1 hn1]
    split_ifs with hmn
    · subst hmn; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 N) n]
  simp only [Finset.mem_Icc.mpr ⟨hn1, hnN⟩, ↓reduceIte]
  field_simp [hpi]

/-- Mirror-reflection equivariance of the symmetric azimuthal transfer operator (`a_draft.tex:695`):
reflecting the input azimuthal distribution `f(φ) ↦ f(-φ)` reflects the blurred output
`(𝒯 f)(φ') ↦ (𝒯 f)(-φ')`. -/
theorem azimuthalTransferOp_mirror_equivariant (N : ℕ) (σ : ℕ → ℝ) (f : ℝ → ℝ) (φ' : ℝ) :
    azimuthalTransferOp N σ (fun φ ↦ f (-φ)) φ' = azimuthalTransferOp N σ f (-φ') := by
  have heven : ∀ x : ℝ, azimuthalFourierKernel N σ (-x) = azimuthalFourierKernel N σ x := fun x ↦ by
    dsimp [azimuthalFourierKernel]
    simp only [mul_neg, Real.cos_neg]
  have hcomp :
      (∫ φ in (-Real.pi)..Real.pi, azimuthalFourierKernel N σ (-φ' - -φ) * f (-φ)) =
        ∫ φ in (-Real.pi)..Real.pi, azimuthalFourierKernel N σ (-φ' - φ) * f φ := by
    have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (fun φ ↦ azimuthalFourierKernel N σ (-φ' - φ) * f φ)
    simpa only [neg_neg] using hneg
  rw [azimuthalTransferOp, azimuthalTransferOp, ← hcomp]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  have harg : -φ' - -φ = -(φ' - φ) := by ring
  rw [harg, heven]

end ScalingAndAzimuthalFourier

end Papers.arxiv_2407_03458
