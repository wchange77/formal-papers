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

public import Papers.arxiv_2407_03458.DeblurringMethods

/-!
# Benchmark Deblurring Tests: 12-Bin Delta Distribution and Pixel Ramps (Section 3)

Formalization of the concrete 12-pixel numerical and analytical benchmark tests from Section 3
(`Deblurring Methods`, Tables 1–2 and Figs. 4–5) of Sinethemba Neliswa Mamba and Pawel
Danielewicz, *Analysis of Iterative Deblurring: No Explicit Noise*
(`a_draft.tex`, arXiv:2407.03458, revision dated 2025-11-04):

1. **Kernel characterization and nonnegative-fiber uniqueness on `Fin 12`**:
   `ker_fiveBinMatrix_twelve_eq_span` (every kernel vector of `fiveBinMatrix 12` is a linear
   combination of `altVec 12`, `fiveBinQuadCosVec`, and `fiveBinQuadSinVec`) and
   `unique_nonneg_of_fiveBinMatrix_twelve_mulVec_eq` (any nonnegative vector on `Fin 12` with
   four consecutive zero entries is uniquely determined among nonnegative vectors by its
   five-bin blurred image).
2. **12-bin $\delta$-distribution test (Table 1 and Fig. 4)**:
   - Global Richardson–Lucy restoration `rlIter_tendsto_pixelSpike_five` to `pixelSpike 12 5`
     from any strictly positive initialization (including uniform `constVec 12 (1 / 12)`).
   - Closed-form Moore–Penrose pseudoinverse / Landweber limit `deltaLW12` (`f_i^{LW}` in Table 1)
     via `pinv_mulVec_fiveBin_pixelSpike_five`, proving exact negative intensities `-1 / 4` at
     bins `1` and `9`.
   - Closed-form `m = 6` truncated SVD restoration `deltaSVD6` (`f_i^{SVD}` in Table 1) via
     `svdDeblurVec_six_fiveBin_pixelSpike_five`, proving exact negative intensities
     `(1 - √3) / 12` at bins `0, 10` and `-1 / 6` at bins `1, 9`.
3. **4-pixel ramp test (Table 2 and Fig. 5) and odd 3-pixel ramp contrast (`a_draft.tex:472`)**:
   - `fourPixelRamp12` (pixels 5–8 at `1`), its five-bin blurred profile
     `fiveBinMatrix_twelve_mulVec_fourPixelRamp12`, orthogonality to `ker (fiveBinMatrix 12)`
     (`fourPixelRamp12_mem_orthogonal_ker`), and exact restoration by RL, LW, pseudoinverse, and
     `m = 9` SVD (`rlIter_tendsto_fourPixelRamp12`, `fourPixelRamp12_exact_LW_and_SVD`).
   - Contrast with the odd `3`-pixel ramp `threePixelRamp12` (`threePixelRamp12_negative_pinv`),
     which has nonzero `altVec 12` overlap (`-1`) and develops a negative pseudoinverse entry
     `-1 / 12` at bin `1`.

## Main declarations

- **Kernel & fiber uniqueness**: `Papers.arxiv_2407_03458.ker_fiveBinMatrix_twelve_eq_span`,
  `Papers.arxiv_2407_03458.unique_nonneg_of_fiveBinMatrix_twelve_mulVec_eq`.
- **12-bin $\delta$-distribution (Table 1 & Fig. 4)**:
  `Papers.arxiv_2407_03458.rlIter_tendsto_pixelSpike_five`,
  `Papers.arxiv_2407_03458.deltaLW12`,
  `Papers.arxiv_2407_03458.pinv_mulVec_fiveBin_pixelSpike_five`,
  `Papers.arxiv_2407_03458.deltaSVD6`,
  `Papers.arxiv_2407_03458.svdDeblurVec_six_fiveBin_pixelSpike_five`.
- **4-pixel & 3-pixel ramps (Table 2, Fig. 5 & `a_draft.tex:472`)**:
  `Papers.arxiv_2407_03458.fourPixelRamp12`,
  `Papers.arxiv_2407_03458.fiveBinMatrix_twelve_mulVec_fourPixelRamp12`,
  `Papers.arxiv_2407_03458.fourPixelRamp12_mem_orthogonal_ker`,
  `Papers.arxiv_2407_03458.rlIter_tendsto_fourPixelRamp12`,
  `Papers.arxiv_2407_03458.fourPixelRamp12_exact_LW_and_SVD`,
  `Papers.arxiv_2407_03458.threePixelRamp12`,
  `Papers.arxiv_2407_03458.threePixelRamp12_negative_pinv`.

## Source correspondence

- `a_draft.tex`, Section 3:
  - Table 1 & Fig. 4 (`:266–309`, `:411`, `:459`, `:470`): `rlIter_tendsto_pixelSpike_five`,
    `deltaLW12`, `pinv_mulVec_fiveBin_pixelSpike_five`, `deltaSVD6`,
    `svdDeblurVec_six_fiveBin_pixelSpike_five`.
  - Table 2, Fig. 5 & Subsection 3.5 (`:354–390`, `:411`, `:459`, `:472`): `fourPixelRamp12`,
    `fiveBinMatrix_twelve_mulVec_fourPixelRamp12`, `fourPixelRamp12_mem_orthogonal_ker`,
    `rlIter_tendsto_fourPixelRamp12`, `fourPixelRamp12_exact_LW_and_SVD`, `threePixelRamp12`,
    `threePixelRamp12_negative_pinv`.

## Formalization Notes

None in this module (see `NormalEqAndSVD.lean` and `README.md#formalization-notes` for
the `m = 8` vs `rank = 9` operational-space remark at `a_draft.tex:459`).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2407_03458

private lemma sum_fin_twelve_bench (f : Fin 12 → ℝ) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  ring

/-! ### 1. Kernel Decomposition and Nonnegative Fiber Uniqueness on `Fin 12` -/

section KernelAndFiberUniqueness

/-- Every vector `w` in `ker (fiveBinMatrix 12)` is a linear combination
`a • altVec 12 + b • fiveBinQuadCosVec + c • fiveBinQuadSinVec`. -/
theorem ker_fiveBinMatrix_twelve_eq_span {w : Fin 12 → ℝ} (hw : fiveBinMatrix 12 *ᵥ w = 0) :
    ∃ a b c : ℝ, w = a • altVec 12 + b • fiveBinQuadCosVec + c • fiveBinQuadSinVec := by
  let K := LinearMap.ker (fiveBinMatrix 12).mulVecLin
  let B : Fin 3 → K := ![
    ⟨altVec 12, fiveBinTwelveKernel_basis_mem.1⟩,
    ⟨fiveBinQuadCosVec, fiveBinTwelveKernel_basis_mem.2.1⟩,
    ⟨fiveBinQuadSinVec, fiveBinTwelveKernel_basis_mem.2.2.1⟩]
  have hli : LinearIndependent ℝ B := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 • altVec 12 + g 1 • fiveBinQuadCosVec + g 2 • fiveBinQuadSinVec = 0 := by
      have hval := congrArg Subtype.val hg
      simpa [B, Fin.sum_univ_three, add_assoc] using hval
    have hbasis := fiveBinTwelveKernel_basis_mem
    have hdot0 := congrArg (dotProduct (altVec 12)) hg0
    have hdot1 := congrArg (dotProduct fiveBinQuadCosVec) hg0
    have hdot2 := congrArg (dotProduct fiveBinQuadSinVec) hg0
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      hbasis.2.2.2.1, hbasis.2.2.2.2.1, hbasis.2.2.2.2.2] at hdot0 hdot1 hdot2
    have hsym10 : dotProduct fiveBinQuadCosVec (altVec 12) = 0 := by
      rw [dotProduct_comm]; exact hbasis.2.2.2.1
    have hsym20 : dotProduct fiveBinQuadSinVec (altVec 12) = 0 := by
      rw [dotProduct_comm]; exact hbasis.2.2.2.2.1
    have hsym21 : dotProduct fiveBinQuadSinVec fiveBinQuadCosVec = 0 := by
      rw [dotProduct_comm]; exact hbasis.2.2.2.2.2
    rw [hsym10] at hdot1
    rw [hsym20, hsym21] at hdot2
    have hn0 : dotProduct (altVec 12) (altVec 12) = 12 := by
      simp [dotProduct, sum_fin_twelve_bench, altVec_apply]; norm_num
    have hn1 : dotProduct fiveBinQuadCosVec fiveBinQuadCosVec = 6 := by
      simp [dotProduct, sum_fin_twelve_bench, fiveBinQuadCosVec_apply]; norm_num
    have hn2 : dotProduct fiveBinQuadSinVec fiveBinQuadSinVec = 6 := by
      simp [dotProduct, sum_fin_twelve_bench, fiveBinQuadSinVec_apply]; norm_num
    rw [hn0] at hdot0; rw [hn1] at hdot1; rw [hn2] at hdot2
    intro i
    fin_cases i <;> dsimp at * <;> linarith
  have hspan : Submodule.span ℝ (Set.range B) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact finrank_ker_fiveBinMatrix_twelve.symm
  have hw_mem : (⟨w, hw⟩ : K) ∈ Submodule.span ℝ (Set.range B) := by
    rw [hspan]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
  obtain ⟨g, hg⟩ := hw_mem
  refine ⟨g 0, g 1, g 2, ?_⟩
  have hval := congrArg Subtype.val hg
  simpa [B, Fin.sum_univ_three, add_assoc] using hval.symm

/-- Nonnegative-fiber uniqueness on `Fin 12`: if a nonnegative image `F` vanishes at four
consecutive cyclic indices `i₀, i₀ + 1, i₀ + 2, i₀ + 3`, then `F` is the unique nonnegative
vector satisfying `fiveBinMatrix 12 *ᵥ x = fiveBinMatrix 12 *ᵥ F`. -/
theorem unique_nonneg_of_fiveBinMatrix_twelve_mulVec_eq {F : Fin 12 → ℝ}
    (hzero4 : ∃ i₀ : Fin 12,
      F i₀ = 0 ∧ F (i₀ + 1) = 0 ∧ F (i₀ + 2) = 0 ∧ F (i₀ + 3) = 0)
    (x : Fin 12 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hTx : fiveBinMatrix 12 *ᵥ x = fiveBinMatrix 12 *ᵥ F) :
    x = F := by
  have hker : fiveBinMatrix 12 *ᵥ (x - F) = 0 := by
    rw [Matrix.mulVec_sub, hTx, sub_self]
  obtain ⟨a, b, c, hw⟩ := ker_fiveBinMatrix_twelve_eq_span hker
  obtain ⟨i₀, hz0, hz1, hz2, hz3⟩ := hzero4
  have hnonneg : ∀ r : Fin 12, F r = 0 → 0 ≤ (x - F) r := fun r hr ↦ by
    simp [hr, hx r]
  have h0 : 0 ≤ (x - F) i₀ := hnonneg i₀ hz0
  have h1 : 0 ≤ (x - F) (i₀ + 1) := hnonneg (i₀ + 1) hz1
  have h2 : 0 ≤ (x - F) (i₀ + 2) := hnonneg (i₀ + 2) hz2
  have h3 : 0 ≤ (x - F) (i₀ + 3) := hnonneg (i₀ + 3) hz3
  have ha_bc : a = 0 ∧ b = 0 ∧ c = 0 := by
    fin_cases i₀ <;>
      simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, altVec_apply,
        fiveBinQuadCosVec_apply, fiveBinQuadSinVec_apply] at h0 h1 h2 h3 <;>
      norm_num at h0 h1 h2 h3 <;>
      refine ⟨by linarith, by linarith, by linarith⟩
  rcases ha_bc with ⟨rfl, rfl, rfl⟩
  have hsub0 : x - F = 0 := by
    rw [hw]; ext i; simp
  exact sub_eq_zero.mp hsub0

/-- A vector `v : Fin 12 → ℝ` is orthogonal to `ker (fiveBinMatrix 12)` in
`EuclideanSpace ℝ (Fin 12)` whenever its dot products with `altVec 12`, `fiveBinQuadCosVec`,
and `fiveBinQuadSinVec` vanish. -/
theorem mem_orthogonal_ker_fiveBinMatrix_twelve {v : Fin 12 → ℝ}
    (h1 : dotProduct (altVec 12) v = 0)
    (h2 : dotProduct fiveBinQuadCosVec v = 0)
    (h3 : dotProduct fiveBinQuadSinVec v = 0) :
    WithLp.toLp 2 v ∈ (LinearMap.ker (fiveBinMatrix 12).toEuclideanLin)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hw0 : fiveBinMatrix 12 *ᵥ w.ofLp = 0 := (WithLp.ofLp_injective 2).eq_iff.mpr hw
  obtain ⟨a, b, c, hcomb⟩ := ker_fiveBinMatrix_twelve_eq_span hw0
  have hinner : inner ℝ w (WithLp.toLp 2 v) = dotProduct w.ofLp v := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hinner, hcomb, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  ring

private lemma eq_pinv_mulVec_of_isLeastSquaresSol_of_mem_orthogonal
    {g x : Fin 12 → ℝ}
    (hsol : (fiveBinMatrix 12).IsLeastSquaresSol (WithLp.toLp 2 g) (WithLp.toLp 2 x))
    (horth : WithLp.toLp 2 x ∈ (LinearMap.ker (fiveBinMatrix 12).toEuclideanLin)ᗮ) :
    (fiveBinMatrix 12).pinv *ᵥ g = x := by
  let xlp := WithLp.toLp 2 x
  let x₀ := (fiveBinMatrix 12).pinv.toEuclideanLin (WithLp.toLp 2 g)
  have horth_xlp : xlp ∈ (LinearMap.ker (fiveBinMatrix 12).toEuclideanLin)ᗮ := horth
  have hker : xlp - x₀ ∈ LinearMap.ker (fiveBinMatrix 12).toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub,
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hsol,
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
        ((fiveBinMatrix 12).isLeastSquaresSol_pinv _),
      sub_self]
  have hinner0 : inner ℝ xlp (xlp - x₀) = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp horth_xlp (xlp - x₀) hker)
  have hpyth1 : ‖xlp‖ ^ 2 = ‖x₀‖ ^ 2 + ‖xlp - x₀‖ ^ 2 :=
    Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hsol
  have hpyth2 : ‖x₀‖ ^ 2 = ‖xlp‖ ^ 2 + ‖xlp - x₀‖ ^ 2 := by
    have hsub : x₀ = xlp + -(xlp - x₀) := by abel
    have horth' : inner ℝ xlp (-(xlp - x₀)) = 0 := by rw [inner_neg_right, hinner0, neg_zero]
    calc ‖x₀‖ ^ 2 = ‖xlp + -(xlp - x₀)‖ ^ 2 := by rw [← hsub]
      _ = ‖xlp‖ ^ 2 + ‖-(xlp - x₀)‖ ^ 2 := by
          rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth']
      _ = ‖xlp‖ ^ 2 + ‖xlp - x₀‖ ^ 2 := by rw [norm_neg]
  have hdiff0 : xlp - x₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hx_eq : xlp = x₀ := sub_eq_zero.mp hdiff0
  have hx₀_vec : WithLp.ofLp x₀ = (fiveBinMatrix 12).pinv *ᵥ g := by
    simp [x₀, Matrix.toLpLin_apply]
  calc (fiveBinMatrix 12).pinv *ᵥ g = WithLp.ofLp x₀ := hx₀_vec.symm
    _ = WithLp.ofLp xlp := congrArg WithLp.ofLp hx_eq.symm
    _ = x := rfl

end KernelAndFiberUniqueness

/-! ### 2. 12-Bin Delta-Distribution Benchmark (Table 1 and Fig. 4) -/

section DeltaBenchmark

/-- Global Richardson–Lucy restoration of the `12`-bin $\delta$-distribution `pixelSpike 12 5`
(Table 1 column `f_i^{RL}` and Fig. 4(a)) from any strictly positive initial guess `f₀` (in
particular, the uniform initial guess `constVec 12 (1 / 12)`). -/
theorem rlIter_tendsto_pixelSpike_five {f₀ : Fin 12 → ℝ} (hf₀ : ∀ i, 0 < f₀ i) :
    Tendsto ((fiveBinMatrix 12).richardsonLucyIter
      (fiveBinMatrix 12 *ᵥ pixelSpike 12 5) f₀) atTop (𝓝 (pixelSpike 12 5)) := by
  have hcol : ∀ i : Fin 12, 0 < (fiveBinMatrix 12).colMass i := fun i ↦ by
    rw [Matrix.colMass_eq_one_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega)) i]
    exact zero_lt_one
  have hF_nn : ∀ i : Fin 12, 0 ≤ pixelSpike 12 5 i := fun i ↦ by
    simp only [pixelSpike_apply]; split_ifs <;> norm_num
  have huniq : ∀ f : Fin 12 → ℝ, (∀ i, 0 ≤ f i) →
      fiveBinMatrix 12 *ᵥ f = fiveBinMatrix 12 *ᵥ pixelSpike 12 5 → f = pixelSpike 12 5 :=
    unique_nonneg_of_fiveBinMatrix_twelve_mulVec_eq
      ⟨0, by simp [pixelSpike_apply]⟩
  exact Matrix.tendsto_richardsonLucyIter_of_unique_nonneg_mulVec_of_pos
    (fiveBinMatrix_nonneg 12) hcol hF_nn hf₀ huniq

/-- Exact Landweber / Moore–Penrose pseudoinverse restoration `f^{LW}` of the `12`-bin blurred
$\delta$-distribution (`Table 1` column `f_i^{LW}`):
`![1/12, -1/4, 1/12, 1/12, 1/12, 3/4, 1/12, 1/12, 1/12, -1/4, 1/12, 1/12]`. -/
noncomputable def deltaLW12 : Fin 12 → ℝ :=
  ![1 / 12, -1 / 4, 1 / 12, 1 / 12, 1 / 12, 3 / 4, 1 / 12, 1 / 12, 1 / 12, -1 / 4, 1 / 12, 1 / 12]

/-- Closed-form verification that `(fiveBinMatrix 12).pinv *ᵥ (fiveBinMatrix 12 *ᵥ pixelSpike 12 5)`
equals `deltaLW12`, with strictly negative intensities `-1 / 4` at pixels `1` and `9` (Table 1). -/
theorem pinv_mulVec_fiveBin_pixelSpike_five :
    (fiveBinMatrix 12).pinv *ᵥ (fiveBinMatrix 12 *ᵥ pixelSpike 12 5) = deltaLW12 ∧
      deltaLW12 1 = -(1 / 4 : ℝ) ∧ deltaLW12 1 < 0 ∧
      deltaLW12 9 = -(1 / 4 : ℝ) ∧ deltaLW12 9 < 0 := by
  let g := fiveBinMatrix 12 *ᵥ pixelSpike 12 5
  have hdiff_ker : pixelSpike 12 5 - deltaLW12 =
      -(1 / 12 : ℝ) • altVec 12 - (1 / 6 : ℝ) • fiveBinQuadCosVec := by
    ext i; fin_cases i <;>
      simp [pixelSpike_apply, deltaLW12, altVec_apply, fiveBinQuadCosVec_apply] <;> norm_num
  have hTg : fiveBinMatrix 12 *ᵥ deltaLW12 = g := by
    have h0 : fiveBinMatrix 12 *ᵥ (pixelSpike 12 5 - deltaLW12) = 0 := by
      simp [hdiff_ker, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul,
        fiveBinTwelveKernel_basis_mem.1, fiveBinTwelveKernel_basis_mem.2.1]
    rw [Matrix.mulVec_sub, sub_eq_zero] at h0
    exact h0.symm
  have horth : WithLp.toLp 2 deltaLW12 ∈ (LinearMap.ker (fiveBinMatrix 12).toEuclideanLin)ᗮ := by
    refine mem_orthogonal_ker_fiveBinMatrix_twelve ?_ ?_ ?_
    · simp [dotProduct, sum_fin_twelve_bench, altVec_apply, deltaLW12]; norm_num
    · simp [dotProduct, sum_fin_twelve_bench, fiveBinQuadCosVec_apply, deltaLW12]; norm_num
    · simp [dotProduct, sum_fin_twelve_bench, fiveBinQuadSinVec_apply, deltaLW12]
  have hls : (fiveBinMatrix 12).IsLeastSquaresSol (WithLp.toLp 2 g) (WithLp.toLp 2 deltaLW12) := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← Matrix.mulVec_mulVec, hTg]
  refine ⟨eq_pinv_mulVec_of_isLeastSquaresSol_of_mem_orthogonal hls horth, ?_, ?_, ?_, ?_⟩
  · simp [deltaLW12]; norm_num
  · simp [deltaLW12]; norm_num
  · simp [deltaLW12]; norm_num
  · simp [deltaLW12]; norm_num

/-- Exact `m = 6` truncated SVD restoration `f^{SVD}` of the `12`-bin blurred
$\delta$-distribution (`Table 1` column `f_i^{SVD}` and Fig. 4(a)). -/
noncomputable def deltaSVD6 : Fin 12 → ℝ :=
  ![(1 - Real.sqrt 3) / 12, -(1 / 6), 1 / 12, 0, (1 + Real.sqrt 3) / 12, 7 / 12,
    (1 + Real.sqrt 3) / 12, 0, 1 / 12, -(1 / 6), (1 - Real.sqrt 3) / 12, 1 / 4]

/-- Closed-form verification that
`svdDeblurVec fiveBinTwelveFullSVD 6 (fiveBinMatrix 12 *ᵥ pixelSpike 12 5)` equals `deltaSVD6`, with
negative entries at pixels `0, 1, 9, 10` (Table 1). -/
theorem svdDeblurVec_six_fiveBin_pixelSpike_five :
    svdDeblurVec fiveBinTwelveFullSVD 6 (fiveBinMatrix 12 *ᵥ pixelSpike 12 5) = deltaSVD6 ∧
      deltaSVD6 0 < 0 ∧ deltaSVD6 1 < 0 ∧ deltaSVD6 9 < 0 ∧ deltaSVD6 10 < 0 := by
  let g := fiveBinMatrix 12 *ᵥ pixelSpike 12 5
  have hcoeff : ∀ α : Fin 12, (α : ℕ) < 6 →
      dotProduct (fun i ↦ fiveBinTwelveU i α) g /
        fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm α) =
      match α with
      | 0 => 1 / Real.sqrt 12
      | 1 => Real.sqrt (1 / 6)
      | 2 => 0
      | 3 => Real.sqrt (1 / 6)
      | 4 => 0
      | 5 => Real.sqrt (1 / 6)
      | _ => 0 := by
    intro α hα
    have hdot := dotProduct_col_U_mulVec_eq_mul_dotProduct_col_V
      isFullSVD_fiveBinTwelveFullSVD (pixelSpike 12 5) α
    change dotProduct (fun i ↦ fiveBinTwelveU i α) g =
      fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm α) *
        dotProduct (fun j ↦ fiveBinTwelveV j α) (pixelSpike 12 5) at hdot
    rw [hdot]
    have hVdot : dotProduct (fun j ↦ fiveBinTwelveV j α) (pixelSpike 12 5) =
        fiveBinTwelveV 5 α := by
      simp [dotProduct, pixelSpike_apply]
    rw [hVdot]
    have hsqrt : 1.5 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    fin_cases α <;>
      first | (exfalso; revert hα; decide) |
        (norm_num [fiveBinTwelveFullSVD_s, fiveBinTwelveSingularValues_apply,
          fiveBinTwelveV_apply, centeredCosMode_apply, centeredSinMode_apply];
         first | done | exact mul_div_cancel_left₀ _ (by linarith))
  have c0 : Real.cos 0 = 1 := Real.cos_zero
  have c16 : Real.cos (Real.pi * (1 / 6)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (1 / 6) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have c13 : Real.cos (Real.pi * (1 / 3)) = 1 / 2 := by
    rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have c12 : Real.cos (Real.pi * (1 / 2)) = 0 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have c23 : Real.cos (Real.pi * (2 / 3)) = -(1 / 2) := by
    rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have c56 : Real.cos (Real.pi * (5 / 6)) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * (5 / 6) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]
  have c1 : Real.cos Real.pi = -1 := Real.cos_pi
  have c43 : Real.cos (Real.pi * (4 / 3)) = -(1 / 2) := by
    rw [show Real.pi * (4 / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have c53 : Real.cos (Real.pi * (5 / 3)) = 1 / 2 := by
    rw [show Real.pi * (5 / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  have c2 : Real.cos (Real.pi * 2) = 1 := by rw [mul_comm, Real.cos_two_pi]
  have c83 : Real.cos (Real.pi * (8 / 3)) = -(1 / 2) := by
    rw [show Real.pi * (8 / 3) = (Real.pi - Real.pi / 3) + (1 : ℤ) * (2 * Real.pi) by
        push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
  have c103 : Real.cos (Real.pi * (10 / 3)) = -(1 / 2) := by
    rw [show Real.pi * (10 / 3) = (Real.pi / 3 + Real.pi) + (1 : ℤ) * (2 * Real.pi) by
        push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_three]
  have c4 : Real.cos (Real.pi * 4) = 1 := by
    rw [show Real.pi * 4 = 0 + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have cm16 : Real.cos (Real.pi * (-1 / 6)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (-1 / 6) = -(Real.pi * (1 / 6)) by ring, Real.cos_neg, c16]
  have cm13 : Real.cos (Real.pi * (-1 / 3)) = 1 / 2 := by
    rw [show Real.pi * (-1 / 3) = -(Real.pi * (1 / 3)) by ring, Real.cos_neg, c13]
  have cm12 : Real.cos (Real.pi * (-1 / 2)) = 0 := by
    rw [show Real.pi * (-1 / 2) = -(Real.pi * (1 / 2)) by ring, Real.cos_neg, c12]
  have cm23 : Real.cos (Real.pi * (-2 / 3)) = -(1 / 2) := by
    rw [show Real.pi * (-2 / 3) = -(Real.pi * (2 / 3)) by ring, Real.cos_neg, c23]
  have cm56 : Real.cos (Real.pi * (-5 / 6)) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * (-5 / 6) = -(Real.pi * (5 / 6)) by ring, Real.cos_neg, c56]
  have cm1 : Real.cos (-Real.pi) = -1 := by rw [Real.cos_neg, c1]
  have cm43 : Real.cos (Real.pi * (-4 / 3)) = -(1 / 2) := by
    rw [show Real.pi * (-4 / 3) = -(Real.pi * (4 / 3)) by ring, Real.cos_neg, c43]
  have cm53 : Real.cos (Real.pi * (-5 / 3)) = 1 / 2 := by
    rw [show Real.pi * (-5 / 3) = -(Real.pi * (5 / 3)) by ring, Real.cos_neg, c53]
  have cm2 : Real.cos (-(Real.pi * 2)) = 1 := by rw [Real.cos_neg, c2]
  have cm83 : Real.cos (Real.pi * (-8 / 3)) = -(1 / 2) := by
    rw [show Real.pi * (-8 / 3) = -(Real.pi * (8 / 3)) by ring, Real.cos_neg, c83]
  have cm103 : Real.cos (Real.pi * (-10 / 3)) = -(1 / 2) := by
    rw [show Real.pi * (-10 / 3) = -(Real.pi * (10 / 3)) by ring, Real.cos_neg, c103]
  have h12 : (Real.sqrt 12)⁻¹ ^ 2 = 1 / 12 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have h6 : Real.sqrt (1 / 6) ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hite_lt : ∀ {c : Prop} [Decidable c] {x y : Fin 12 → ℝ}, c → (if c then x else y) = x :=
    fun hc ↦ by simp [hc]
  have hite_nlt : ∀ {c : Prop} [Decidable c] {x y : Fin 12 → ℝ}, ¬ c → (if c then x else y) = y :=
    fun hnc ↦ by simp [hnc]
  have hdelta : ∀ k : Fin 12, deltaSVD6 k =
      match k.1 with
      | 0 => (1 - Real.sqrt 3) / 12
      | 1 => -(1 / 6)
      | 2 => 1 / 12
      | 3 => 0
      | 4 => (1 + Real.sqrt 3) / 12
      | 5 => 7 / 12
      | 6 => (1 + Real.sqrt 3) / 12
      | 7 => 0
      | 8 => 1 / 12
      | 9 => -(1 / 6)
      | 10 => (1 - Real.sqrt 3) / 12
      | _ => 1 / 4 := fun k ↦ by fin_cases k <;> simp [deltaSVD6]
  have heq : svdDeblurVec fiveBinTwelveFullSVD 6 g = deltaSVD6 := by
    ext i
    simp only [svdDeblurVec_def, sum_fin_twelve_bench, Finset.sum_apply, hdelta]
    rw [hite_lt (by decide), hite_lt (by decide), hite_lt (by decide), hite_lt (by decide),
      hite_lt (by decide), hite_lt (by decide), hite_nlt (by decide), hite_nlt (by decide),
      hite_nlt (by decide), hite_nlt (by decide), hite_nlt (by decide), hite_nlt (by decide)]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change (fun i ↦ fiveBinTwelveU i 0) ⬝ᵥ g /
        fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm 0) * fiveBinTwelveV i 0 +
      (fun i ↦ fiveBinTwelveU i 1) ⬝ᵥ g /
        fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm 1) * fiveBinTwelveV i 1 +
      (fun i ↦ fiveBinTwelveU i 2) ⬝ᵥ g /
        fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm 2) * fiveBinTwelveV i 2 +
      (fun i ↦ fiveBinTwelveU i 3) ⬝ᵥ g /
        fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm 3) * fiveBinTwelveV i 3 +
      (fun i ↦ fiveBinTwelveU i 4) ⬝ᵥ g /
        fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm 4) * fiveBinTwelveV i 4 +
      (fun i ↦ fiveBinTwelveU i 5) ⬝ᵥ g /
        fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm 5) * fiveBinTwelveV i 5 +
      0 + 0 + 0 + 0 + 0 + 0 =
      match i.1 with
      | 0 => (1 - Real.sqrt 3) / 12
      | 1 => -(1 / 6)
      | 2 => 1 / 12
      | 3 => 0
      | 4 => (1 + Real.sqrt 3) / 12
      | 5 => 7 / 12
      | 6 => (1 + Real.sqrt 3) / 12
      | 7 => 0
      | 8 => 1 / 12
      | 9 => -(1 / 6)
      | 10 => (1 - Real.sqrt 3) / 12
      | _ => 1 / 4
    rw [hcoeff 0 (by decide), hcoeff 1 (by decide), hcoeff 2 (by decide), hcoeff 3 (by decide),
      hcoeff 4 (by decide), hcoeff 5 (by decide)]
    simp only [fiveBinTwelveV_apply, centeredCosMode_apply, zero_mul, add_zero]
    fin_cases i <;>
      (simp only [Nat.cast_one, Int.cast_sub, Int.cast_natCast,
         show ((5 : Fin 12) : ℤ) = 5 from rfl];
       ring_nf)
    · rw [cm56, cm53, cm103, h12, h6]; ring
    · rw [cm23, cm43, cm83, h12, h6]; ring
    · rw [cm12, cm1, cm2, h12, h6]; ring
    · rw [cm13, cm23, cm43, h12, h6]; ring
    · rw [cm16, cm13, cm23, h12, h6]; ring
    · rw [c0, h12, h6]; ring
    · rw [c16, c13, c23, h12, h6]; ring
    · rw [c13, c23, c43, h12, h6]; ring
    · rw [c12, c1, c2, h12, h6]; ring
    · rw [c23, c43, c83, h12, h6]; ring
    · rw [c56, c53, c103, h12, h6]; ring
    · rw [c1, c2, c4, h12, h6]; ring
  have hsqrt_gt : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · dsimp [deltaSVD6]; linarith
  · dsimp [deltaSVD6]; norm_num
  · dsimp [deltaSVD6]; norm_num
  · dsimp [deltaSVD6]; linarith

end DeltaBenchmark

/-! ### 3. 4-Pixel Ramp (Table 2, Fig. 5) and Odd 3-Pixel Ramp Contrast (`a_draft.tex:472`) -/

section RampBenchmarks

/-- Even `4`-pixel ramp on `Fin 12` with pixels `5..8` at intensity `1` and all other pixels `0`
(Table 2 and Fig. 5). -/
def fourPixelRamp12 : Fin 12 → ℝ :=
  ![0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0]

/-- Exact five-bin blurred image of `fourPixelRamp12` (`Table 2` column `g_i`). -/
theorem fiveBinMatrix_twelve_mulVec_fourPixelRamp12 :
    fiveBinMatrix 12 *ᵥ fourPixelRamp12 =
      ![0, 0, 0, 1 / 8, 3 / 8, 5 / 8, 7 / 8, 7 / 8, 5 / 8, 3 / 8, 1 / 8, 0] := by
  ext j
  simp only [Matrix.mulVec, dotProduct, sum_fin_twelve_bench]
  fin_cases j <;>
    simp [fourPixelRamp12, fiveBinMatrix_apply, Matrix.cyclicDist_def] <;> norm_num

/-- `fourPixelRamp12` is orthogonal to every vector in `ker (fiveBinMatrix 12)`
(`a_draft.tex:472`). -/
theorem fourPixelRamp12_mem_orthogonal_ker :
    WithLp.toLp 2 fourPixelRamp12 ∈ (LinearMap.ker (fiveBinMatrix 12).toEuclideanLin)ᗮ := by
  refine mem_orthogonal_ker_fiveBinMatrix_twelve ?_ ?_ ?_
  · simp [dotProduct, sum_fin_twelve_bench, altVec_apply, fourPixelRamp12]; norm_num
  · simp [dotProduct, sum_fin_twelve_bench, fiveBinQuadCosVec_apply, fourPixelRamp12]
  · simp [dotProduct, sum_fin_twelve_bench, fiveBinQuadSinVec_apply, fourPixelRamp12]

/-- Global Richardson–Lucy restoration of `fourPixelRamp12` (`Table 2` column `f_i^{RL}`) from any
strictly positive initial guess `f₀`. -/
theorem rlIter_tendsto_fourPixelRamp12 {f₀ : Fin 12 → ℝ} (hf₀ : ∀ i, 0 < f₀ i) :
    Tendsto ((fiveBinMatrix 12).richardsonLucyIter
      (fiveBinMatrix 12 *ᵥ fourPixelRamp12) f₀) atTop (𝓝 fourPixelRamp12) := by
  have hcol : ∀ i : Fin 12, 0 < (fiveBinMatrix 12).colMass i := fun i ↦ by
    rw [Matrix.colMass_eq_one_of_mem_colStochastic (fiveBinMatrix_mem_colStochastic (by omega)) i]
    exact zero_lt_one
  have hF_nn : ∀ i : Fin 12, 0 ≤ fourPixelRamp12 i := fun i ↦ by
    fin_cases i <;> simp [fourPixelRamp12]
  have huniq : ∀ f : Fin 12 → ℝ, (∀ i, 0 ≤ f i) →
      fiveBinMatrix 12 *ᵥ f = fiveBinMatrix 12 *ᵥ fourPixelRamp12 → f = fourPixelRamp12 :=
    unique_nonneg_of_fiveBinMatrix_twelve_mulVec_eq
      ⟨0, by simp [fourPixelRamp12]⟩
  exact Matrix.tendsto_richardsonLucyIter_of_unique_nonneg_mulVec_of_pos
    (fiveBinMatrix_nonneg 12) hcol hF_nn hf₀ huniq

open scoped Matrix.Norms.L2Operator in
/-- Exact restoration of `fourPixelRamp12` by the Moore–Penrose pseudoinverse, `m = 9` full-rank
truncated SVD, and undamped Landweber iteration from any initialization orthogonal to
`ker (fiveBinMatrix 12)` (`Table 2` columns `f_i^{LW}` and `f_i^{SVD}`). -/
theorem fourPixelRamp12_exact_LW_and_SVD :
    let g := fiveBinMatrix 12 *ᵥ fourPixelRamp12
    (fiveBinMatrix 12).pinv *ᵥ g = fourPixelRamp12 ∧
      svdDeblurVec fiveBinTwelveFullSVD 9 g = fourPixelRamp12 ∧
      ∀ {β : ℝ}, 0 < β → β * ‖(fiveBinMatrix 12)ᵀ * fiveBinMatrix 12‖ < 2 →
        ∀ {f₀ : Fin 12 → ℝ},
          WithLp.toLp 2 f₀ ∈ (LinearMap.ker (fiveBinMatrix 12).toEuclideanLin)ᗮ →
          Tendsto ((fiveBinMatrix 12).landweberIter g β f₀) atTop (𝓝 fourPixelRamp12) := by
  intro g
  have hpinv : (fiveBinMatrix 12).pinv *ᵥ g = fourPixelRamp12 := by
    have hls : (fiveBinMatrix 12).IsLeastSquaresSol (WithLp.toLp 2 g)
        (WithLp.toLp 2 fourPixelRamp12) := by
      rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [← Matrix.mulVec_mulVec]
    exact eq_pinv_mulVec_of_isLeastSquaresSol_of_mem_orthogonal
      hls fourPixelRamp12_mem_orthogonal_ker
  have hsv9 : svdDeblurVec fiveBinTwelveFullSVD 9 g = fourPixelRamp12 := by
    have hpos9 : ∀ α : Fin 12, (α : ℕ) < 9 →
        0 < fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm α) := fun α hα ↦ by
      have hsqrt : 1.5 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      fin_cases α <;>
        first
        | (exfalso; revert hα; decide)
        | (norm_num [fiveBinTwelveFullSVD_s, fiveBinTwelveSingularValues_apply]; done)
        | (norm_num [fiveBinTwelveFullSVD_s, fiveBinTwelveSingularValues_apply]; linarith)
    have hzero9 : ∀ α : Fin 12, 9 ≤ (α : ℕ) →
        fiveBinTwelveFullSVD.s (Fin.cast (min_self 12).symm α) = 0 := fun α hα ↦ by
      fin_cases α <;>
        simp [fiveBinTwelveFullSVD_s, fiveBinTwelveSingularValues_apply] at hα ⊢
    rw [svdDeblurVec_eq_pinv_of_rank isFullSVD_fiveBinTwelveFullSVD hpos9 hzero9 g, hpinv]
  refine ⟨hpinv, hsv9, fun {β} hβ hstep {f₀} hf₀ ↦ ?_⟩
  have hlim := lwIter_tendsto_pinv_of_orthogonal (fiveBinMatrix 12) g hβ hstep hf₀
  rwa [hpinv] at hlim

/-- Odd `3`-pixel ramp on `Fin 12` with pixels `5..7` at intensity `1` (`a_draft.tex:472`). -/
def threePixelRamp12 : Fin 12 → ℝ :=
  ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0]

/-- Contrast for an odd `3`-pixel ramp (`a_draft.tex:472`): `threePixelRamp12` has nonzero
null-space overlap (`dotProduct (altVec 12) threePixelRamp12 = -1`) and its pseudoinverse
restoration develops a strictly negative intensity `-1 / 12` at pixel `1`. -/
theorem threePixelRamp12_negative_pinv :
    dotProduct (altVec 12) threePixelRamp12 = -1 ∧
      ((fiveBinMatrix 12).pinv *ᵥ (fiveBinMatrix 12 *ᵥ threePixelRamp12)) 1 = -(1 / 12 : ℝ) ∧
      ((fiveBinMatrix 12).pinv *ᵥ (fiveBinMatrix 12 *ᵥ threePixelRamp12)) 1 < 0 := by
  let g := fiveBinMatrix 12 *ᵥ threePixelRamp12
  let fLW : Fin 12 → ℝ :=
    ![1 / 4, -(1 / 12), -(1 / 12), -(1 / 12), 1 / 4, 11 / 12, 11 / 12, 11 / 12, 1 / 4, -(1 / 12),
      -(1 / 12), -(1 / 12)]
  have hdiff_ker : threePixelRamp12 - fLW =
      -(1 / 12 : ℝ) • altVec 12 + (1 / 6 : ℝ) • fiveBinQuadSinVec := by
    ext i; fin_cases i <;>
      simp [threePixelRamp12, fLW, altVec_apply, fiveBinQuadSinVec_apply] <;> norm_num
  have hTg : fiveBinMatrix 12 *ᵥ fLW = g := by
    have h0 : fiveBinMatrix 12 *ᵥ (threePixelRamp12 - fLW) = 0 := by
      simp [hdiff_ker, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
        fiveBinTwelveKernel_basis_mem.1, fiveBinTwelveKernel_basis_mem.2.2.1]
    rw [Matrix.mulVec_sub, sub_eq_zero] at h0
    exact h0.symm
  have horth : WithLp.toLp 2 fLW ∈ (LinearMap.ker (fiveBinMatrix 12).toEuclideanLin)ᗮ := by
    refine mem_orthogonal_ker_fiveBinMatrix_twelve ?_ ?_ ?_
    · simp [dotProduct, sum_fin_twelve_bench, altVec_apply, fLW]; norm_num
    · simp [dotProduct, sum_fin_twelve_bench, fiveBinQuadCosVec_apply, fLW]
    · simp [dotProduct, sum_fin_twelve_bench, fiveBinQuadSinVec_apply, fLW]; norm_num
  have hls : (fiveBinMatrix 12).IsLeastSquaresSol (WithLp.toLp 2 g) (WithLp.toLp 2 fLW) := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← Matrix.mulVec_mulVec, hTg]
  have hpinv : (fiveBinMatrix 12).pinv *ᵥ g = fLW :=
    eq_pinv_mulVec_of_isLeastSquaresSol_of_mem_orthogonal hls horth
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, sum_fin_twelve_bench, altVec_apply, threePixelRamp12]; norm_num
  · rw [hpinv]; simp [fLW]
  · rw [hpinv]; simp [fLW]

end RampBenchmarks

end Papers.arxiv_2407_03458
