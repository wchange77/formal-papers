module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20108.ObservationModels.SpatialLinear
public import Papers.arxiv_2512_20108.QuantizedInference.Bounds

/-!
# Quantized Posterior Mean Formulas and Mask Specializations

This module formalizes the vectorized quantized score correction vectors (`quantPixelDelta`,
`quantCorrectionVec`), the closed-form quantized MMSE posterior mean operator
`quantizedPosteriorMean`, diagonal mask and rectangular row-selection specializations, positive/
negative bin shifts, and reflection antisymmetry (Sections III and Appendix B of *Generative
Spectrum Cartography: Unified Reconstruction and Active Sensing via Diffusion Models*,
`arXiv:2512.20108v2`), under standard Lean axioms.

## Main declarations

* `quantPixelDelta`, `quantCorrectionVec`, `quantizedPosteriorMean`: vectorized score correction
  and closed-form quantized posterior mean update.
* `quantizedPosteriorMean_maskMatrix`, `quantizedPosteriorMean_rowSelectionMatrix_apply`,
  `quantizedPosteriorMean_rowSelectionMatrix_eq_maskMatrix`: diagonal mask and rectangular
  row-selection reductions.
* `quantizedPosteriorMean_maskMatrix_pos_bin_gt`, `quantizedPosteriorMean_maskMatrix_neg_bin_lt`,
  `quantizedPosteriorMean_maskMatrix_neg_symm`: directional shifts and sign antisymmetry.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-- Pixel-wise correction vector $\boldsymbol{\Delta} \in \mathbb{R}^\iota$ computed from the prior
mean $\hat{\mathbf{x}}_{0|t}$ and extended-real bin bounds $(l_i, u_i]$. -/
def quantPixelDelta {ι : Type*} (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) (s : ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    quantCorrectionTerm (quantLowerBound (l i) (x0Hat i) s) (quantUpperBound (u i) (x0Hat i) s)

lemma quantPixelDelta_def {ι : Type*} (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) (s : ℝ) :
    quantPixelDelta l u x0Hat s = WithLp.toLp 2 fun i ↦
      quantCorrectionTerm (quantLowerBound (l i) (x0Hat i) s)
        (quantUpperBound (u i) (x0Hat i) s) := by rfl

@[simp, grind =]
lemma quantPixelDelta_apply {ι : Type*} (l u : ι → EReal)
    (x0Hat : EuclideanSpace ℝ ι) (s : ℝ) (i : ι) :
    quantPixelDelta l u x0Hat s i = quantCorrectionTerm (quantLowerBound (l i) (x0Hat i) s)
      (quantUpperBound (u i) (x0Hat i) s) := by rfl

/-- Observation-space correction vector $\boldsymbol{\Delta} \in \mathbb{R}^\kappa$ computed from
the projected prior mean `yPrior k` and extended-real bin bounds `(l k, u k]`. -/
def quantCorrectionVec {κ : Type*} (l u : κ → EReal) (yPrior : κ → ℝ) (s : ℝ) :
    EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun k ↦
    quantCorrectionTerm (quantLowerBound (l k) (yPrior k) s) (quantUpperBound (u k) (yPrior k) s)

lemma quantCorrectionVec_def {κ : Type*} (l u : κ → EReal) (yPrior : κ → ℝ) (s : ℝ) :
    quantCorrectionVec l u yPrior s = WithLp.toLp 2 fun k ↦
      quantCorrectionTerm (quantLowerBound (l k) (yPrior k) s)
        (quantUpperBound (u k) (yPrior k) s) := by rfl

@[simp, grind =]
lemma quantCorrectionVec_apply {κ : Type*} (l u : κ → EReal) (yPrior : κ → ℝ) (s : ℝ) (k : κ) :
    quantCorrectionVec l u yPrior s k = quantCorrectionTerm (quantLowerBound (l k) (yPrior k) s)
      (quantUpperBound (u k) (yPrior k) s) := by rfl

/-- Closed-form quantized MMSE posterior mean
$\hat{\mathbf{x}}_0^{\mathrm{post}} = \hat{\mathbf{x}}_{0|t} + (\gamma_t^2 / s) \mathbf{H}^T
\boldsymbol{\Delta}$. -/
def quantizedPosteriorMean {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (γ_t σ_e : ℝ) (l u : κ → EReal)
    (x0Hat : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let s := aggregateNoiseStd γ_t σ_e
  x0Hat + (γ_t ^ 2 / s) •
    Hᵀ.toEuclideanLin (quantCorrectionVec l u (fun k ↦ H.toEuclideanLin x0Hat k) s)

lemma quantizedPosteriorMean_def {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (H : Matrix κ ι ℝ) (γ_t σ_e : ℝ) (l u : κ → EReal)
    (x0Hat : EuclideanSpace ℝ ι) :
    quantizedPosteriorMean H γ_t σ_e l u x0Hat =
      let s := aggregateNoiseStd γ_t σ_e
      x0Hat + (γ_t ^ 2 / s) •
        Hᵀ.toEuclideanLin (quantCorrectionVec l u (fun k ↦ H.toEuclideanLin x0Hat k) s) := by rfl

@[simp, grind =]
lemma quantizedPosteriorMean_apply {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (H : Matrix κ ι ℝ) (γ_t σ_e : ℝ) (l u : κ → EReal)
    (x0Hat : EuclideanSpace ℝ ι) (i : ι) :
    quantizedPosteriorMean H γ_t σ_e l u x0Hat i =
      let s := aggregateNoiseStd γ_t σ_e
      x0Hat i + (γ_t ^ 2 / s) *
        Hᵀ.toEuclideanLin (quantCorrectionVec l u (fun k ↦ H.toEuclideanLin x0Hat k) s) i := by rfl

/-- For any diagonal binary spatial mask `H = maskMatrix S`, `quantizedPosteriorMean` equals the
masked pixel-wise formula $\hat{\mathbf{x}}_{0|t} + (\gamma_t^2 / s) (\mathbf{H}_S)^T
\boldsymbol{\Delta}$ with pixel-wise `quantPixelDelta`. -/
theorem quantizedPosteriorMean_maskMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t σ_e : ℝ) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) :
    quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat =
      x0Hat + (γ_t ^ 2 / aggregateNoiseStd γ_t σ_e) •
        (maskMatrix S)ᵀ.toEuclideanLin
          (quantPixelDelta l u x0Hat (aggregateNoiseStd γ_t σ_e)) := by
  ext i
  simp only [quantizedPosteriorMean_apply, transpose_maskMatrix, toEuclideanLin_maskMatrix_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ S <;> simp [hi]

theorem quantizedPosteriorMean_maskMatrix_apply_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} (γ_t σ_e : ℝ) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) {i : ι}
    (hi : i ∈ S) :
    quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat i =
      x0Hat i + (γ_t ^ 2 / aggregateNoiseStd γ_t σ_e) *
        quantPixelDelta l u x0Hat (aggregateNoiseStd γ_t σ_e) i := by
  rw [quantizedPosteriorMean_maskMatrix]; simp [hi]

theorem quantizedPosteriorMean_maskMatrix_apply_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} (γ_t σ_e : ℝ) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) {i : ι}
    (hi : i ∉ S) :
    quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat i = x0Hat i := by
  rw [quantizedPosteriorMean_maskMatrix]; simp [hi]

private lemma toEuclideanLin_transpose_rowSelectionMatrix_apply
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (e : κ ↪ ι)
    (v : EuclideanSpace ℝ κ) (i : ι) :
    (rowSelectionMatrix e)ᵀ.toEuclideanLin v i =
      ∑ k : κ, (if e k = i then (1 : ℝ) else 0) * v k := by
  change ((rowSelectionMatrix e)ᵀ.mulVec v.ofLp) i = _; simp [Matrix.mulVec, dotProduct]

/-- For an injective rectangular row-selection mask `rowSelectionMatrix e`, each observed pixel
`e k` receives its exact quantized score update and unobserved pixels revert to the prior mean. -/
theorem quantizedPosteriorMean_rowSelectionMatrix_apply
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (γ_t σ_e : ℝ) (l u : κ → EReal) (x0Hat : EuclideanSpace ℝ ι) :
    (∀ k : κ, quantizedPosteriorMean (rowSelectionMatrix e) γ_t σ_e l u x0Hat (e k) =
      x0Hat (e k) + (γ_t ^ 2 / aggregateNoiseStd γ_t σ_e) *
        quantCorrectionTerm (quantLowerBound (l k) (x0Hat (e k)) (aggregateNoiseStd γ_t σ_e))
          (quantUpperBound (u k) (x0Hat (e k)) (aggregateNoiseStd γ_t σ_e))) ∧
    (∀ i : ι, i ∉ Set.range e →
      quantizedPosteriorMean (rowSelectionMatrix e) γ_t σ_e l u x0Hat i = x0Hat i) := by
  refine ⟨fun k ↦ ?_, fun i hi ↦ ?_⟩
  · rw [quantizedPosteriorMean_apply]; dsimp only
    rw [toEuclideanLin_transpose_rowSelectionMatrix_apply, Fintype.sum_eq_single k]
    · simp [quantCorrectionVec_apply, toEuclideanLin_rowSelectionMatrix_apply]
    · intro k' hk'; simp [show e k' ≠ e k from fun h ↦ hk' (e.injective h)]
  · rw [quantizedPosteriorMean_apply]; dsimp only
    rw [toEuclideanLin_transpose_rowSelectionMatrix_apply]
    simp [show ∀ k, e k ≠ i from fun k h ↦ hi ⟨k, h⟩]

/-- A rectangular row-selection mask `rowSelectionMatrix e` agrees identically with the square
diagonal mask over `Finset.univ.image e` whenever `l', u'` extend `l, u` along `e`. -/
theorem quantizedPosteriorMean_rowSelectionMatrix_eq_maskMatrix
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (γ_t σ_e : ℝ) (l u : κ → EReal) (l' u' : ι → EReal)
    (hl : ∀ k : κ, l' (e k) = l k) (hu : ∀ k : κ, u' (e k) = u k)
    (x0Hat : EuclideanSpace ℝ ι) :
    quantizedPosteriorMean (rowSelectionMatrix e) γ_t σ_e l u x0Hat =
      quantizedPosteriorMean (maskMatrix (Finset.univ.image e)) γ_t σ_e l' u' x0Hat := by
  ext i
  have hrow := quantizedPosteriorMean_rowSelectionMatrix_apply e γ_t σ_e l u x0Hat
  by_cases hi : i ∈ Finset.univ.image e
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    rw [hrow.1 k, quantizedPosteriorMean_maskMatrix_apply_of_mem γ_t σ_e l' u' x0Hat hi,
      quantPixelDelta_apply, hl k, hu k]
  · rw [hrow.2 i fun ⟨k, hk⟩ ↦ hi (hk ▸ Finset.mem_image_of_mem e (Finset.mem_univ k)),
      quantizedPosteriorMean_maskMatrix_apply_of_notMem γ_t σ_e l' u' x0Hat hi]

@[simp, grind =]
theorem quantizedPosteriorMean_zero_prior_var
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) {σ_e : ℝ} (_hσ : 0 < σ_e) (l u : κ → EReal) (x0Hat : EuclideanSpace ℝ ι) :
    quantizedPosteriorMean H 0 σ_e l u x0Hat = x0Hat := by
  ext i; simp [quantizedPosteriorMean_apply]

private lemma quantLowerBound_nonneg_of_le {e : EReal} {μ s : ℝ}
    (hs : 0 < s) (hμ : (μ : EReal) ≤ e) : 0 ≤ quantLowerBound e μ s := by
  induction e with
  | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe μ) hμ)
  | coe r =>
    rw [quantLowerBound_coe, EReal.coe_nonneg]
    exact div_nonneg (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hμ)) hs.le
  | top => rw [quantLowerBound_top]; exact le_top

private lemma quantUpperBound_nonpos_of_le {e : EReal} {μ s : ℝ}
    (hs : 0 < s) (hμ : e ≤ (μ : EReal)) : quantUpperBound e μ s ≤ 0 := by
  induction e with
  | bot => rw [quantUpperBound_bot]; exact bot_le
  | coe r =>
    rw [quantUpperBound_coe, EReal.coe_nonpos]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (EReal.coe_le_coe_iff.mp hμ)) hs.le
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top μ) hμ)

/-- **One-bit positive-bin upward shift**: for $0 \le l_i < u_i$ in $[-\infty, +\infty]$,
$(\hat{\mathbf{x}}_{0|t})_i \le 0$, $\gamma_t \ne 0$, and $\sigma_e > 0$, the quantized posterior
mean strictly increases pixel $i$. -/
theorem quantizedPosteriorMean_maskMatrix_pos_bin_gt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ι} {γ_t σ_e : ℝ} (hγ : γ_t ≠ 0)
    (hσ : 0 < σ_e) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) {i : ι} (hi : i ∈ S)
    (hl0 : 0 ≤ l i) (hlu : l i < u i) (hx0 : x0Hat i ≤ 0) :
    x0Hat i < quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat i := by
  let s := aggregateNoiseStd γ_t σ_e
  have hs : 0 < s := aggregateNoiseStd_pos hσ
  have ha0 := quantLowerBound_nonneg_of_le hs ((EReal.coe_nonpos.mpr hx0).trans hl0)
  have hΔ := quantCorrectionTerm_pos_of_nonneg ha0 (quantLowerBound_lt_quantUpperBound hlu hs)
  rw [quantizedPosteriorMean_maskMatrix_apply_of_mem γ_t σ_e l u x0Hat hi, quantPixelDelta_apply]
  exact lt_add_of_pos_right _ (mul_pos (div_pos (sq_pos_of_ne_zero hγ) hs) hΔ)

/-- **One-bit negative-bin downward shift**: for $l_i < u_i \le 0$ in $[-\infty, +\infty]$,
$(\hat{\mathbf{x}}_{0|t})_i \ge 0$, $\gamma_t \ne 0$, and $\sigma_e > 0$, the quantized posterior
mean strictly decreases pixel $i$. -/
theorem quantizedPosteriorMean_maskMatrix_neg_bin_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ι} {γ_t σ_e : ℝ} (hγ : γ_t ≠ 0)
    (hσ : 0 < σ_e) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) {i : ι} (hi : i ∈ S)
    (hu0 : u i ≤ 0) (hlu : l i < u i) (hx0 : 0 ≤ x0Hat i) :
    quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat i < x0Hat i := by
  let s := aggregateNoiseStd γ_t σ_e
  have hs : 0 < s := aggregateNoiseStd_pos hσ
  have hb0 := quantUpperBound_nonpos_of_le hs (hu0.trans (EReal.coe_nonneg.mpr hx0))
  have hΔ := quantCorrectionTerm_neg_of_nonpos hb0 (quantLowerBound_lt_quantUpperBound hlu hs)
  have hneg := mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero hγ) hs) hΔ
  rw [quantizedPosteriorMean_maskMatrix_apply_of_mem γ_t σ_e l u x0Hat hi, quantPixelDelta_apply]
  linarith

/-- Sign-reflection antisymmetry of the quantized posterior mean under $(l_i, u_i] \mapsto (-u_i,
-l_i]$ and $\hat{\mathbf{x}}_{0|t} \mapsto -\hat{\mathbf{x}}_{0|t}$. -/
theorem quantizedPosteriorMean_maskMatrix_neg_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) {l u : ι → EReal}
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat : EuclideanSpace ℝ ι) :
    quantizedPosteriorMean (maskMatrix S) γ_t σ_e (fun i ↦ -u i) (fun i ↦ -l i) (-x0Hat) =
      -quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat := by
  ext i
  by_cases hi : i ∈ S
  · rw [PiLp.neg_apply, quantizedPosteriorMean_maskMatrix_apply_of_mem γ_t σ_e _ _ (-x0Hat) hi,
      quantizedPosteriorMean_maskMatrix_apply_of_mem γ_t σ_e l u x0Hat hi,
      quantPixelDelta_apply, quantPixelDelta_apply]
    simp only [PiLp.neg_apply, quantLowerBound_def, quantUpperBound_def, quantStdBound_neg]
    rw [quantCorrectionTerm_neg_symm
      (quantStdBound_lt_of_lt (aggregateNoiseStd_pos hσ) (hlu i hi))]
    ring
  · rw [PiLp.neg_apply, quantizedPosteriorMean_maskMatrix_apply_of_notMem γ_t σ_e _ _ (-x0Hat) hi,
      quantizedPosteriorMean_maskMatrix_apply_of_notMem γ_t σ_e l u x0Hat hi, PiLp.neg_apply]

end Papers.arxiv_2512_20108
