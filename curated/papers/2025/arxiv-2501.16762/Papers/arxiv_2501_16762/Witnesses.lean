module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, Sangeeth Geetha
   Jayaprakash, Rodrigo Ordoñez, "Rate-Distortion under Neural Tracking of Speech: A Directed
   Redundancy Approach", arXiv:2501.16762 (v1), https://arxiv.org/abs/2501.16762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16762.TransferEntropy
public import Papers.arxiv_2501_16762.StimulusReconstruction
public import PaperLib.InformationTheory.KullbackLeibler.BlockGaussian
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Continuous Gaussian 6-Electrode Neural Speech Tracking Model (Sections 4–6)

Constructs and verifies a continuous `ℝ`-valued 6-electrode Gaussian neural speech tracking model
for `arXiv:2501.16762v1` (Sections 4–6) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- Standard 14-dimensional Gaussian law `multivariateGaussian 0 1` encoding $S_0$, $\eta_S$, and
  electrode noises $\varepsilon_0(j), \varepsilon_1(j)$ across `LTElectrode`.
- Pairwise distinct electrode channels `E j`, normalized stimulus `S`, backward reconstruction
  `S_hat` (`\label{eq:recon}`, delay `{-1}`, weight `1 / 30`), Eq. (7) half MSE `22 / 25`,
  `rvCorrelationDistortion = 22 / 25`, and
  `rvCorrelationDistortionDB < 0` (Fig. 3).
- Joint (`⊤`) vs. single-electrode (`< ⊤`) mutual information dichotomy (Section 5, line 319).
- Exact transfer-entropy rates and strict ordering (Eqs. (9)–(12)):
  $0 < R = R_{S \to E} = \frac{1}{2}\log\frac{146}{145} < R_{S \to \hat{S}} =
  \frac{1}{2}\log\frac{25}{24} < R_{E \to \hat{S}} = \frac{1}{2}\log\frac{29}{24} < \infty$, and
  `directedRedundancy S S_hat (E j₁) (E j₂) P ≤ eegDirectedRedundancyBound S E S_hat P`.

## Main declarations
- `Papers.arxiv_2501_16762.mutualInfoRV_linearMap_multivariateGaussian`
- `Papers.arxiv_2501_16762.exists_ltElectrode_real_gaussian_tracking_model`

## Source correspondence & errata
`arXiv:2501.16762v1`, Sections 4–6 (`LTElectrode`, Eq. (7), Figure 3, Section 5 line 319,
Equations (9)–(12)). Source discrepancies: None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix ProbabilityTheory InnerProductSpace
open MeasureTheory ProbabilityTheory InformationTheory Set Matrix TauCeti.Probability

namespace Papers.arxiv_2501_16762

/-! ### 1. Multivariate Gaussian linear-map mutual information bridge -/

section GaussianMutualInfoBridge

/-- Exact mutual information between complementary coordinate blocks of a linear image
`L.toEuclideanLin` of `multivariateGaussian 0 1` when `L * Lᵀ` is positive definite. -/
theorem mutualInfoRV_linearMap_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (L : Matrix κ ι ℝ) (p : κ → Prop) [DecidablePred p]
    (hPos : (L * Lᵀ).PosDef) :
    mutualInfoRV
        (fun x : EuclideanSpace ℝ ι ↦
          (EuclideanSpace.sumComplEquivProd ℝ p (L.toEuclideanLin x)).1)
        (fun x : EuclideanSpace ℝ ι ↦
          (EuclideanSpace.sumComplEquivProd ℝ p (L.toEuclideanLin x)).2)
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)) =
      ENNReal.ofReal (2⁻¹ * Real.log
        ((Matrix.blockDiagOfPartition (fun i ↦ decide (p i)) (L * Lᵀ)).det / (L * Lᵀ).det)) := by
  let P0 : Measure (EuclideanSpace ℝ ι) :=
    multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)
  let e := EuclideanSpace.sumComplEquivProd ℝ p
  let mapL : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ := fun x ↦ L.toEuclideanLin x
  have hmapL : P0.map mapL = multivariateGaussian 0 (L * Lᵀ) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (Matrix.PosSemidef.one (R := ℝ) (n := ι)) L (0 : EuclideanSpace ℝ κ)
    simpa [P0, mapL] using h
  have hjoint : P0.map (fun x ↦ ((e (L.toEuclideanLin x)).1, (e (L.toEuclideanLin x)).2)) =
      (P0.map mapL).map (fun y ↦ ((e y).1, (e y).2)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [mutualInfoRV_def, hjoint, hmapL, ← mutualInfoRV_def,
    mutualInfoRV_sumCompl_multivariateGaussian 0 hPos.posSemidef p,
    klDiv_multivariateGaussian_blockDiagOfPartition 0 hPos]

private lemma mutualInfoRV_eq_of_retract {Ω α β α' β' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    {X' : Ω → α'} {Y' : Ω → β'} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX' : AEMeasurable X' P) (hY' : AEMeasurable Y' P)
    {f₁ : α' → α} {g₁ : α → α'} {f₂ : β' → β} {g₂ : β → β'}
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁) (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (hXY : X = f₁ ∘ X' ∧ Y = f₂ ∘ Y') (hX'Y' : X' = g₁ ∘ X ∧ Y' = g₂ ∘ Y) :
    mutualInfoRV X Y P = mutualInfoRV X' Y' P := by
  refine le_antisymm ?_ ?_
  · rw [hXY.1, hXY.2]; exact mutualInfoRV_comp_le hX' hY' hf₁ hf₂
  · rw [hX'Y'.1, hX'Y'.2]; exact mutualInfoRV_comp_le hX hY hg₁ hg₂

end GaussianMutualInfoBridge

/-! ### 2. Continuous 14-dimensional Gaussian neural tracking construction -/

section ContinuousTrackingModel

private abbrev Ω14 := EuclideanSpace ℝ (Fin 14)
private abbrev P14 : Measure Ω14 :=
  multivariateGaussian (0 : Ω14) (1 : Matrix (Fin 14) (Fin 14) ℝ)

private def ltIdx : LTElectrode → Fin 6
  | .FT7 => 0 | .T7 => 1 | .TP7 => 2 | .CP5 => 3 | .FC5 => 4 | .C5 => 5

private def e0Idx (j : LTElectrode) : Fin 14 := ⟨2 + (ltIdx j).1, by omega⟩
private def e1Idx (j : LTElectrode) : Fin 14 := ⟨8 + (ltIdx j).1, by omega⟩

private lemma e0Idx_ne_zero (j : LTElectrode) : e0Idx j ≠ 0 := by cases j <;> decide
private lemma e1Idx_ne_zero (j : LTElectrode) : e1Idx j ≠ 0 := by cases j <;> decide
private lemma e0Idx_ne_e1Idx (j₁ j₂ : LTElectrode) : e0Idx j₁ ≠ e1Idx j₂ := by
  cases j₁ <;> cases j₂ <;> decide
private lemma e0Idx_injective : Function.Injective e0Idx := by
  intro j₁ j₂ h; cases j₁ <;> cases j₂ <;> simp_all [e0Idx, ltIdx]

private def stimProc (k : Fin 2) (x : Ω14) : ℝ :=
  if k = 0 then x 0 else (3 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1

private def elecExt (t : ℤ) (j : LTElectrode) (x : Ω14) : ℝ :=
  if t = 0 then x 0 + 12 * x (e0Idx j)
  else if t = 1 then x 0 + 12 * x (e1Idx j) else 0

private def elecProc (j : LTElectrode) (k : Fin 2) (x : Ω14) : ℝ := elecExt k.1 j x
private def decWeight : ℤ → LTElectrode → ℝ := fun _ _ ↦ (1 / 30 : ℝ)
private def reconProc (k : Fin 2) (x : Ω14) : ℝ :=
  reconstructStimulusShift (fun t j ↦ elecExt t j x) {-1} decWeight k.1

private lemma measurable_stimProc (k : Fin 2) : Measurable (stimProc k) := by
  change Measurable fun x ↦ stimProc k x
  fin_cases k <;> simp only [stimProc] <;> fun_prop

private lemma measurable_elecExt (t : ℤ) (j : LTElectrode) : Measurable (elecExt t j) := by
  change Measurable fun x ↦ elecExt t j x
  by_cases h0 : t = 0
  · simp only [elecExt, h0, ite_true]; fun_prop
  · by_cases h1 : t = 1
    · subst h1; simp only [elecExt, one_ne_zero, ite_false, ite_true]; fun_prop
    · simp [elecExt, h0, h1]

private lemma measurable_elecProc (j : LTElectrode) (k : Fin 2) : Measurable (elecProc j k) :=
  measurable_elecExt k.1 j

private lemma measurable_reconProc (k : Fin 2) : Measurable (reconProc k) := by
  change Measurable fun x ↦ reconProc k x
  simp only [reconProc, reconstructStimulusShift_apply]
  exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun τ _ ↦
    (measurable_elecExt (k.1 + τ) j).mul measurable_const

private lemma stimProc_zero (x : Ω14) : stimProc 0 x = x 0 := by simp [stimProc]
private lemma stimProc_one (x : Ω14) :
    stimProc 1 x = (3 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1 := by simp [stimProc]
private lemma elecProc_zero (j : LTElectrode) (x : Ω14) :
    elecProc j 0 x = x 0 + 12 * x (e0Idx j) := by simp [elecProc, elecExt]
private lemma elecProc_one (j : LTElectrode) (x : Ω14) :
    elecProc j 1 x = x 0 + 12 * x (e1Idx j) := by simp [elecProc, elecExt]
private lemma reconProc_zero (x : Ω14) : reconProc 0 x = 0 := by
  simp [reconProc, elecExt, decWeight]

private lemma reconProc_one (x : Ω14) :
    reconProc 1 x = (1 / 5 : ℝ) * x 0 + (2 / 5 : ℝ) * ∑ j : LTElectrode, x (e0Idx j) := by
  simp only [reconProc, reconstructStimulusShift_apply, decWeight, Finset.sum_singleton]
  have h1 : ((1 : Fin 2).1 : ℤ) + (-1 : ℤ) = 0 := by norm_num
  simp_rw [h1, elecExt, ite_true, add_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, card_ltElectrode, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

private lemma elecProc_pairwise_ne :
    ∀ j₁ j₂ : LTElectrode, j₁ ≠ j₂ → elecProc j₁ ≠ elecProc j₂ := by
  intro j₁ j₂ hne heq
  let x : Ω14 := WithLp.toLp 2 fun i ↦ if i = e0Idx j₁ then (1 : ℝ) else 0
  have hx := congrFun (congrFun heq 0) x
  rw [elecProc_zero, elecProc_zero] at hx
  have h0 : x 0 = 0 := by dsimp [x]; simp [(e0Idx_ne_zero j₁).symm]
  have h1 : x (e0Idx j₁) = 1 := by dsimp [x]; simp
  have h2 : x (e0Idx j₂) = 0 := by dsimp [x]; simp [(e0Idx_injective.ne hne).symm]
  rw [h0, h1, h2] at hx; norm_num at hx

/-! ### 3. Step-1 Gaussian laws, moments, Eq. (7), and distortion (Section 4.1) -/

private def rowS0 (i : Fin 14) : ℝ := if i = 0 then 1 else 0
private def rowS1 (i : Fin 14) : ℝ :=
  (if i = 0 then (3 / 5 : ℝ) else 0) + (if i = 1 then (4 / 5 : ℝ) else 0)
private def rowE0 (j : LTElectrode) (i : Fin 14) : ℝ :=
  (if i = 0 then (1 : ℝ) else 0) + (if i = e0Idx j then 12 else 0)
private def rowE1 (j : LTElectrode) (i : Fin 14) : ℝ :=
  (if i = 0 then (1 : ℝ) else 0) + (if i = e1Idx j then 12 else 0)
private def rowSHat1 (i : Fin 14) : ℝ :=
  (if i = 0 then (1 / 5 : ℝ) else 0) + ∑ j : LTElectrode, if i = e0Idx j then (2 / 5 : ℝ) else 0

private def qS : Ω14 := WithLp.toLp 2 rowS1
private def qHat : Ω14 := WithLp.toLp 2 rowSHat1

private lemma sum_rowS0 (f : Fin 14 → ℝ) : ∑ i : Fin 14, rowS0 i * f i = f 0 := by
  simp [rowS0, ite_mul]
private lemma sum_rowS1 (f : Fin 14 → ℝ) :
    ∑ i : Fin 14, rowS1 i * f i = (3 / 5 : ℝ) * f 0 + (4 / 5 : ℝ) * f 1 := by
  simp [rowS1, add_mul, ite_mul, Finset.sum_add_distrib]
private lemma sum_rowE0 (j : LTElectrode) (f : Fin 14 → ℝ) :
    ∑ i : Fin 14, rowE0 j i * f i = f 0 + 12 * f (e0Idx j) := by
  simp [rowE0, add_mul, ite_mul, Finset.sum_add_distrib]
private lemma sum_rowE1 (j : LTElectrode) (f : Fin 14 → ℝ) :
    ∑ i : Fin 14, rowE1 j i * f i = f 0 + 12 * f (e1Idx j) := by
  simp [rowE1, add_mul, ite_mul, Finset.sum_add_distrib]
private lemma sum_rowSHat1 (f : Fin 14 → ℝ) :
    ∑ i : Fin 14, rowSHat1 i * f i =
      (1 / 5 : ℝ) * f 0 + (2 / 5 : ℝ) * ∑ j : LTElectrode, f (e0Idx j) := by
  simp only [rowSHat1, add_mul, Finset.sum_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]; simp [Finset.mul_sum]

private lemma rowSHat1_zero : rowSHat1 0 = 1 / 5 := by
  simp [rowSHat1, fun j ↦ (e0Idx_ne_zero j).symm]
private lemma rowSHat1_e0 (j : LTElectrode) : rowSHat1 (e0Idx j) = 2 / 5 := by
  simp [rowSHat1, e0Idx_ne_zero j, e0Idx_injective.eq_iff]
private lemma rowSHat1_e1 (j : LTElectrode) : rowSHat1 (e1Idx j) = 0 := by
  simp [rowSHat1, e1Idx_ne_zero j, (e0Idx_ne_e1Idx _ j).symm]

private lemma inner_qS_eq (x : Ω14) : ⟪qS, x⟫_ℝ = stimProc 1 x := by
  change ∑ i : Fin 14, x.ofLp i * rowS1 i = stimProc 1 x
  simp_rw [mul_comm (x.ofLp _), sum_rowS1, stimProc_one]
private lemma inner_qHat_eq (x : Ω14) : ⟪qHat, x⟫_ℝ = reconProc 1 x := by
  change ∑ i : Fin 14, x.ofLp i * rowSHat1 i = reconProc 1 x
  simp_rw [mul_comm (x.ofLp _), sum_rowSHat1, reconProc_one]

private lemma norm_sq_qS : ‖qS‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]; change ∑ i : Fin 14, rowS1 i * rowS1 i = 1
  rw [sum_rowS1]; simp [rowS1]; norm_num
private lemma norm_sq_qHat : ‖qHat‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]; change ∑ i : Fin 14, rowSHat1 i * rowSHat1 i = 1
  rw [sum_rowSHat1, rowSHat1_zero]
  simp_rw [rowSHat1_e0, Finset.sum_const, Finset.card_univ, card_ltElectrode, nsmul_eq_mul]
  norm_num

private lemma map_stimProc_one : P14.map (stimProc 1) = gaussianReal 0 1 := by
  have hfun : stimProc 1 = fun x : Ω14 ↦ ⟪qS, x⟫_ℝ := funext fun x ↦ (inner_qS_eq x).symm
  rw [hfun, TauCeti.Probability.map_inner_multivariateGaussian (0 : Ω14) qS
    (Matrix.PosSemidef.one (R := ℝ) (n := Fin 14))]
  simp [Matrix.toLpLin_one, norm_sq_qS]
private lemma map_reconProc_one : P14.map (reconProc 1) = gaussianReal 0 1 := by
  have hfun : reconProc 1 = fun x : Ω14 ↦ ⟪qHat, x⟫_ℝ := funext fun x ↦ (inner_qHat_eq x).symm
  rw [hfun, TauCeti.Probability.map_inner_multivariateGaussian (0 : Ω14) qHat
    (Matrix.PosSemidef.one (R := ℝ) (n := Fin 14))]
  simp [Matrix.toLpLin_one, norm_sq_qHat]

private lemma memLp_of_map_gaussianReal {X : Ω14 → ℝ} (hX : Measurable X)
    (hmap : P14.map X = gaussianReal 0 1) : MemLp X 2 P14 :=
  (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp (by
    rw [hmap]; exact memLp_id_gaussianReal 2)
private lemma integral_of_map_gaussianReal {X : Ω14 → ℝ} (hX : Measurable X)
    (hmap : P14.map X = gaussianReal 0 1) : ∫ x, X x ∂P14 = 0 := by
  have h := integral_map hX.aemeasurable (aestronglyMeasurable_id (μ := P14.map X))
  simp only [id_eq] at h; rw [hmap, integral_id_gaussianReal] at h; exact h.symm
private lemma variance_of_map_gaussianReal {X : Ω14 → ℝ} (hX : Measurable X)
    (hmap : P14.map X = gaussianReal 0 1) : Var[X; P14] = 1 := by
  have h := variance_map (μ := P14) aemeasurable_id hX.aemeasurable
  rw [hmap, variance_id_gaussianReal] at h; simpa using h.symm

private lemma cov_recon_stim : cov[reconProc 1, stimProc 1; P14] = 3 / 25 := by
  have hL : (fun z : Ω14 ↦ ⟪qHat, (1 : Matrix (Fin 14) (Fin 14) ℝ).toEuclideanLin z⟫_ℝ) =
      reconProc 1 := funext fun z ↦ by simp [Matrix.toLpLin_one, inner_qHat_eq]
  have hK : (fun z : Ω14 ↦ ⟪qS, (1 : Matrix (Fin 14) (Fin 14) ℝ).toEuclideanLin z⟫_ℝ) =
      stimProc 1 := funext fun z ↦ by simp [Matrix.toLpLin_one, inner_qS_eq]
  have hcov := TauCeti.Probability.covariance_inner_matrix_multivariateGaussian (0 : Ω14)
    (Matrix.PosSemidef.one (R := ℝ) (n := Fin 14))
    (1 : Matrix (Fin 14) (Fin 14) ℝ) (1 : Matrix (Fin 14) (Fin 14) ℝ) qHat qS
  rw [hL, hK] at hcov; rw [hcov]
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.one_mulVec]
  change (∑ i : Fin 14, rowSHat1 i * rowS1 i) = 3 / 25
  rw [sum_rowSHat1]
  have hS1_e0 : ∀ j : LTElectrode, rowS1 (e0Idx j) = 0 := fun j ↦ by
    have hne1 : e0Idx j ≠ 1 := by cases j <;> decide
    simp [rowS1, e0Idx_ne_zero j, hne1]
  simp [show rowS1 0 = 3 / 5 by simp [rowS1], hS1_e0]; norm_num

private lemma pearsonCorr_recon_stim : pearsonCorr (reconProc 1) (stimProc 1) P14 = 3 / 25 := by
  rw [pearsonCorr_def,
    variance_of_map_gaussianReal (measurable_reconProc 1) map_reconProc_one,
    variance_of_map_gaussianReal (measurable_stimProc 1) map_stimProc_one,
    Real.sqrt_one, mul_one, div_one, cov_recon_stim]

/-! ### 4. Positive definiteness and exact Gaussian transfer entropies (Eqs. (9)–(12)) -/

private lemma posDef_fin_two {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v hv ↦ ?_⟩
  have hid : star v ⬝ᵥ (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v =
      a * (v 0 + (b / a) * v 1) ^ 2 + ((a * c - b ^ 2) / a) * v 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; field_simp [ha.ne']; ring
  rw [hid]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    have hsimp : a * (v 0 + (b / a) * v 1) ^ 2 + ((a * c - b ^ 2) / a) * v 1 ^ 2 =
        a * v 0 ^ 2 := by rw [hv1]; simp
    rw [hsimp]; positivity
  · have h1 : 0 ≤ a * (v 0 + (b / a) * v 1) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have h2 : 0 < ((a * c - b ^ 2) / a) * v 1 ^ 2 :=
      mul_pos (div_pos hdet ha) (sq_pos_of_ne_zero hv1)
    linarith

private lemma posDef_covESE : (!![(145 : ℝ), 1, 1; 1, 1, 1; 1, 1, 145]).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v hv ↦ ?_⟩
  have hid : star v ⬝ᵥ (!![(145 : ℝ), 1, 1; 1, 1, 1; 1, 1, 145]) *ᵥ v =
      144 * v 0 ^ 2 + (v 0 + v 1 + v 2) ^ 2 + 144 * v 2 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three]; ring
  rw [hid]; by_contra hle; rw [not_lt] at hle
  have h0 : v 0 = 0 := by_contra fun h ↦ by
    linarith [sq_pos_of_ne_zero h, sq_nonneg (v 0 + v 1 + v 2), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by_contra fun h ↦ by
    linarith [sq_pos_of_ne_zero h, sq_nonneg (v 0 + v 1 + v 2), sq_nonneg (v 0)]
  have h1 : v 1 = 0 := by_contra fun h ↦ by
    have := sq_pos_of_ne_zero (show v 0 + v 1 + v 2 ≠ 0 by intro hsum; apply h; linarith)
    linarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  exact hv (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2])

private lemma posDef_covFull : (!![(145 : ℝ), 1, 5; 1, 145, 1 / 5; 5, 1 / 5, 1]).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v hv ↦ ?_⟩
  have hid : star v ⬝ᵥ (!![(145 : ℝ), 1, 5; 1, 145, 1 / 5; 5, 1 / 5, 1]) *ᵥ v =
      144 * (v 0 + (1 / 30 : ℝ) * v 2) ^ 2 + 144 * v 1 ^ 2 +
        (v 0 + v 1 + (1 / 5 : ℝ) * v 2) ^ 2 + (4 / 5 : ℝ) * v 2 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three]; ring
  rw [hid]; by_contra hle; rw [not_lt] at hle
  have s1 := sq_nonneg (v 0 + (1 / 30 : ℝ) * v 2)
  have s2 := sq_nonneg (v 1)
  have s3 := sq_nonneg (v 0 + v 1 + (1 / 5 : ℝ) * v 2)
  have s4 := sq_nonneg (v 2)
  have h2 : v 2 = 0 := by_contra fun h ↦ by linarith [sq_pos_of_ne_zero h]
  have h1 : v 1 = 0 := by_contra fun h ↦ by linarith [sq_pos_of_ne_zero h]
  have h0 : v 0 = 0 := by_contra fun h ↦ by
    have : 0 < (v 0 + (1 / 30 : ℝ) * v 2) ^ 2 := sq_pos_of_ne_zero (by simp [h2, h])
    linarith
  exact hv (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2])

private lemma sum_rowE0_rowE0 (j : LTElectrode) : ∑ i : Fin 14, rowE0 j i * rowE0 j i = 145 := by
  rw [sum_rowE0]; simp [rowE0, e0Idx_ne_zero j, (e0Idx_ne_zero j).symm]; norm_num
private lemma sum_rowE1_rowE1 (j : LTElectrode) : ∑ i : Fin 14, rowE1 j i * rowE1 j i = 145 := by
  rw [sum_rowE1]; simp [rowE1, e1Idx_ne_zero j, (e1Idx_ne_zero j).symm]; norm_num
private lemma sum_rowE0_rowE1 (j : LTElectrode) : ∑ i : Fin 14, rowE0 j i * rowE1 j i = 1 := by
  rw [sum_rowE0]; simp [rowE1, (e1Idx_ne_zero j).symm, e0Idx_ne_zero j, e0Idx_ne_e1Idx j j]
private lemma sum_rowE0_rowSHat1 (j : LTElectrode) : ∑ i : Fin 14, rowE0 j i * rowSHat1 i = 5 := by
  rw [sum_rowE0, rowSHat1_zero, rowSHat1_e0]; norm_num
private lemma sum_rowE1_rowSHat1 (j : LTElectrode) :
    ∑ i : Fin 14, rowE1 j i * rowSHat1 i = 1 / 5 := by
  rw [sum_rowE1, rowSHat1_zero, rowSHat1_e1]; norm_num
private lemma sum_rowSHat1_self : ∑ i : Fin 14, rowSHat1 i * rowSHat1 i = 1 := by
  have h := norm_sq_qHat; rw [← real_inner_self_eq_norm_sq] at h; exact h

private lemma mutualInfo_fin2_bridge (a b c : ℝ) (r₀ r₁ : Fin 14 → ℝ)
    (h00 : ∑ i, r₀ i * r₀ i = a) (h01 : ∑ i, r₀ i * r₁ i = b) (h11 : ∑ i, r₁ i * r₁ i = c)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) {X Y : Ω14 → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_eq : ∀ x, ∑ i, r₀ i * x.ofLp i = X x) (hY_eq : ∀ x, ∑ i, r₁ i * x.ofLp i = Y x) :
    mutualInfoRV X Y P14 = ENNReal.ofReal (2⁻¹ * Real.log (a * c / (a * c - b ^ 2))) := by
  let L : Matrix (Fin 2) (Fin 14) ℝ := Matrix.of fun k i ↦ if k.1 = 0 then r₀ i else r₁ i
  have hcov : L * Lᵀ = !![a, b; b, c] := by
    ext u v; rw [Matrix.mul_apply]; fin_cases u <;> fin_cases v
    · simp only [L, Matrix.of_apply, Matrix.transpose_apply, ite_true]; exact h00
    · simp only [L, Matrix.of_apply, Matrix.transpose_apply, ite_true]; exact h01
    · simp only [L, Matrix.of_apply, Matrix.transpose_apply, ite_true]
      rw [← h01]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · simp only [L, Matrix.of_apply, Matrix.transpose_apply]; exact h11
  have hL0 (x : Ω14) : L.toEuclideanLin x 0 = X x := by
    simpa [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hX_eq x
  have hL1 (x : Ω14) : L.toEuclideanLin x 1 = Y x := by
    simpa [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hY_eq x
  let p : Fin 2 → Prop := fun i ↦ i = 0
  let X' : Ω14 → EuclideanSpace ℝ {i : Fin 2 // p i} :=
    fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p (L.toEuclideanLin x)).1
  let Y' : Ω14 → EuclideanSpace ℝ {i : Fin 2 // ¬p i} :=
    fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p (L.toEuclideanLin x)).2
  let f₁ : EuclideanSpace ℝ {i : Fin 2 // p i} → ℝ := fun u ↦ u ⟨0, rfl⟩
  let g₁ : ℝ → EuclideanSpace ℝ {i : Fin 2 // p i} := fun r ↦ WithLp.toLp 2 fun _ ↦ r
  let f₂ : EuclideanSpace ℝ {i : Fin 2 // ¬p i} → ℝ := fun u ↦ u ⟨1, by decide⟩
  let g₂ : ℝ → EuclideanSpace ℝ {i : Fin 2 // ¬p i} := fun r ↦ WithLp.toLp 2 fun _ ↦ r
  have heq : mutualInfoRV X Y P14 = mutualInfoRV X' Y' P14 := by
    refine mutualInfoRV_eq_of_retract hX.aemeasurable hY.aemeasurable
      (by fun_prop) (by fun_prop) (by fun_prop : Measurable f₁) (by fun_prop : Measurable g₁)
      (by fun_prop : Measurable f₂) (by fun_prop : Measurable g₂) ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · funext x; change X x = f₁ (X' x)
      simp only [f₁, X', EuclideanSpace.sumComplEquivProd_apply_fst]; exact (hL0 x).symm
    · funext x; change Y x = f₂ (Y' x)
      simp only [f₂, Y', EuclideanSpace.sumComplEquivProd_apply_snd]; exact (hL1 x).symm
    · funext x; ext k; obtain rfl : k = ⟨0, rfl⟩ := Subtype.ext k.2
      simp only [X', Function.comp_apply, g₁, EuclideanSpace.sumComplEquivProd_apply_fst,
        PiLp.toLp_apply]; exact hL0 x
    · funext x; ext k
      obtain rfl : k = ⟨1, by decide⟩ := Subtype.ext (by
        rcases k with ⟨k, hk⟩; fin_cases k <;> [exact absurd rfl hk; rfl])
      simp only [Y', Function.comp_apply, g₂, EuclideanSpace.sumComplEquivProd_apply_snd,
        PiLp.toLp_apply]; exact hL1 x
  have hB : Matrix.blockDiagOfPartition (fun i : Fin 2 ↦ decide (p i)) !![a, b; b, c] =
      !![a, 0; 0, c] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.blockDiagOfPartition_apply, p]
  rw [heq, mutualInfoRV_linearMap_multivariateGaussian L p (hcov ▸ posDef_fin_two ha hdet),
    hcov, hB, Matrix.det_fin_two, Matrix.det_fin_two]
  simp [sq]

private lemma mutualInfo_fin3_bridge (a b c d e f : ℝ) (r₀ r₁ r₂ : Fin 14 → ℝ)
    (h00 : ∑ i, r₀ i * r₀ i = a) (h01 : ∑ i, r₀ i * r₁ i = b) (h02 : ∑ i, r₀ i * r₂ i = c)
    (h11 : ∑ i, r₁ i * r₁ i = d) (h12 : ∑ i, r₁ i * r₂ i = e) (h22 : ∑ i, r₂ i * r₂ i = f)
    (hPos : (!![a, b, c; b, d, e; c, e, f] : Matrix (Fin 3) (Fin 3) ℝ).PosDef)
    {X₁ X₂ Y : Ω14 → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY : Measurable Y)
    (hX₁_eq : ∀ x, ∑ i, r₀ i * x.ofLp i = X₁ x) (hX₂_eq : ∀ x, ∑ i, r₁ i * x.ofLp i = X₂ x)
    (hY_eq : ∀ x, ∑ i, r₂ i * x.ofLp i = Y x) :
    mutualInfoRV (fun x ↦ (X₁ x, X₂ x)) Y P14 =
      ENNReal.ofReal (2⁻¹ * Real.log
        ((!![a, b, 0; b, d, 0; 0, 0, f] : Matrix (Fin 3) (Fin 3) ℝ).det /
          (!![a, b, c; b, d, e; c, e, f] : Matrix (Fin 3) (Fin 3) ℝ).det)) := by
  let L : Matrix (Fin 3) (Fin 14) ℝ :=
    Matrix.of fun k i ↦ if k.1 = 0 then r₀ i else if k.1 = 1 then r₁ i else r₂ i
  have hcov : L * Lᵀ = !![a, b, c; b, d, e; c, e, f] := by
    ext u v; rw [Matrix.mul_apply]; fin_cases u <;> fin_cases v <;>
      simp only [L, Matrix.of_apply, Matrix.transpose_apply]
    · exact h00
    · exact h01
    · exact h02
    · rw [← h01]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · exact h11
    · exact h12
    · rw [← h02]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · rw [← h12]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · exact h22
  have hL0 (x : Ω14) : L.toEuclideanLin x 0 = X₁ x := by
    simpa [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hX₁_eq x
  have hL1 (x : Ω14) : L.toEuclideanLin x 1 = X₂ x := by
    simpa [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hX₂_eq x
  have hL2 (x : Ω14) : L.toEuclideanLin x 2 = Y x := by
    simpa [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hY_eq x
  let p : Fin 3 → Prop := fun i ↦ i ≠ 2
  let X' : Ω14 → EuclideanSpace ℝ {i : Fin 3 // p i} :=
    fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p (L.toEuclideanLin x)).1
  let Y' : Ω14 → EuclideanSpace ℝ {i : Fin 3 // ¬p i} :=
    fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p (L.toEuclideanLin x)).2
  let f₁ : EuclideanSpace ℝ {i : Fin 3 // p i} → ℝ × ℝ :=
    fun u ↦ (u ⟨0, by decide⟩, u ⟨1, by decide⟩)
  let g₁ : ℝ × ℝ → EuclideanSpace ℝ {i : Fin 3 // p i} :=
    fun v ↦ WithLp.toLp 2 fun k ↦ if k.1 = 0 then v.1 else v.2
  let f₂ : EuclideanSpace ℝ {i : Fin 3 // ¬p i} → ℝ := fun u ↦ u ⟨2, by decide⟩
  let g₂ : ℝ → EuclideanSpace ℝ {i : Fin 3 // ¬p i} := fun r ↦ WithLp.toLp 2 fun _ ↦ r
  have heq : mutualInfoRV (fun x ↦ (X₁ x, X₂ x)) Y P14 = mutualInfoRV X' Y' P14 := by
    refine mutualInfoRV_eq_of_retract (hX₁.prodMk hX₂).aemeasurable hY.aemeasurable
      (by fun_prop) (by fun_prop) (by fun_prop : Measurable f₁) (by fun_prop : Measurable g₁)
      (by fun_prop : Measurable f₂) (by fun_prop : Measurable g₂) ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · funext x; change (X₁ x, X₂ x) = f₁ (X' x)
      simp only [f₁, X', EuclideanSpace.sumComplEquivProd_apply_fst]
      exact Prod.ext (hL0 x).symm (hL1 x).symm
    · funext x; change Y x = f₂ (Y' x)
      simp only [f₂, Y', EuclideanSpace.sumComplEquivProd_apply_snd]; exact (hL2 x).symm
    · funext x; ext k; rcases k with ⟨k, hk⟩
      simp only [X', Function.comp_apply, g₁, EuclideanSpace.sumComplEquivProd_apply_fst,
        PiLp.toLp_apply]
      fin_cases k
      · exact hL0 x
      · exact hL1 x
      · simp [p] at hk
    · funext x; ext k
      have hkeq : k = ⟨2, by decide⟩ :=
        Subtype.ext (by rcases k with ⟨k, hk⟩; dsimp [p] at hk; exact not_not.mp hk)
      rw [hkeq]
      simp only [Y', Function.comp_apply, g₂, EuclideanSpace.sumComplEquivProd_apply_snd,
        PiLp.toLp_apply]; exact hL2 x
  have hB : Matrix.blockDiagOfPartition (fun i : Fin 3 ↦ decide (p i))
      !![a, b, c; b, d, e; c, e, f] = !![a, b, 0; b, d, 0; 0, 0, f] := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.blockDiagOfPartition_apply, p]
  rw [heq, mutualInfoRV_linearMap_multivariateGaussian L p (hcov ▸ hPos), hcov, hB]

private lemma transferEntropy_S_SHat :
    transferEntropy stimProc reconProc P14 = ENNReal.ofReal (2⁻¹ * Real.log (25 / 24)) := by
  rw [transferEntropy_fin_two (fun k ↦ (measurable_stimProc k).aemeasurable)
    (fun k ↦ (measurable_reconProc k).aemeasurable)]
  have hz : reconProc 0 = fun _ ↦ (0 : ℝ) := funext reconProc_zero
  rw [hz, condMutualInfoRV_const_cond 0 (measurable_stimProc 0).aemeasurable
    (measurable_reconProc 1).aemeasurable,
    mutualInfo_fin2_bridge 1 (1 / 5) 1 rowS0 rowSHat1 (by rw [sum_rowS0]; simp [rowS0])
      (by rw [sum_rowS0, rowSHat1_zero]) sum_rowSHat1_self (by norm_num) (by norm_num)
      (measurable_stimProc 0) (measurable_reconProc 1)
      (fun x ↦ by rw [sum_rowS0, stimProc_zero]) (fun x ↦ by rw [sum_rowSHat1, reconProc_one])]
  norm_num

private lemma transferEntropy_E_SHat (j : LTElectrode) :
    transferEntropy (elecProc j) reconProc P14 = ENNReal.ofReal (2⁻¹ * Real.log (29 / 24)) := by
  rw [transferEntropy_fin_two (fun k ↦ (measurable_elecProc j k).aemeasurable)
    (fun k ↦ (measurable_reconProc k).aemeasurable)]
  have hz : reconProc 0 = fun _ ↦ (0 : ℝ) := funext reconProc_zero
  rw [hz, condMutualInfoRV_const_cond 0 (measurable_elecProc j 0).aemeasurable
    (measurable_reconProc 1).aemeasurable,
    mutualInfo_fin2_bridge 145 5 1 (rowE0 j) rowSHat1 (sum_rowE0_rowE0 j) (sum_rowE0_rowSHat1 j)
      sum_rowSHat1_self (by norm_num) (by norm_num) (measurable_elecProc j 0)
      (measurable_reconProc 1) (fun x ↦ by rw [sum_rowE0, elecProc_zero])
      (fun x ↦ by rw [sum_rowSHat1, reconProc_one])]
  norm_num

private lemma mutualInfo_E0_E1 (j : LTElectrode) :
    mutualInfoRV (elecProc j 0) (elecProc j 1) P14 =
      ENNReal.ofReal (2⁻¹ * Real.log (145 ^ 2 / (144 * 146))) := by
  rw [mutualInfo_fin2_bridge 145 1 145 (rowE0 j) (rowE1 j) (sum_rowE0_rowE0 j)
    (sum_rowE0_rowE1 j) (sum_rowE1_rowE1 j) (by norm_num) (by norm_num) (measurable_elecProc j 0)
    (measurable_elecProc j 1) (fun x ↦ by rw [sum_rowE0, elecProc_zero])
    (fun x ↦ by rw [sum_rowE1, elecProc_one])]
  norm_num

private lemma mutualInfo_E0_S0_E1 (j : LTElectrode) :
    mutualInfoRV (fun x ↦ (elecProc j 0 x, stimProc 0 x)) (elecProc j 1) P14 =
      ENNReal.ofReal (2⁻¹ * Real.log (145 / 144)) := by
  rw [mutualInfo_fin3_bridge 145 1 1 1 1 145 (rowE0 j) rowS0 (rowE1 j)
    (sum_rowE0_rowE0 j) (by rw [sum_rowE0]; simp [rowS0, e0Idx_ne_zero j])
    (sum_rowE0_rowE1 j) (by rw [sum_rowS0]; simp [rowS0])
    (by rw [sum_rowS0]; simp [rowE1, (e1Idx_ne_zero j).symm]) (sum_rowE1_rowE1 j) posDef_covESE
    (measurable_elecProc j 0) (measurable_stimProc 0) (measurable_elecProc j 1)
    (fun x ↦ by rw [sum_rowE0, elecProc_zero]) (fun x ↦ by rw [sum_rowS0, stimProc_zero])
    (fun x ↦ by rw [sum_rowE1, elecProc_one]), Matrix.det_fin_three, Matrix.det_fin_three]
  norm_num

private lemma transferEntropy_S_E (j : LTElectrode) :
    transferEntropy stimProc (elecProc j) P14 = ENNReal.ofReal (2⁻¹ * Real.log (146 / 145)) := by
  rw [transferEntropy_fin_two (fun k ↦ (measurable_stimProc k).aemeasurable)
    (fun k ↦ (measurable_elecProc j k).aemeasurable)]
  have hchain := mutualInfoRV_prod_left_eq_add_condMutualInfoRV (P := P14)
    (measurable_stimProc 0).aemeasurable (measurable_elecProc j 1).aemeasurable
    (measurable_elecProc j 0).aemeasurable
  rw [mutualInfo_E0_S0_E1 j, mutualInfo_E0_E1 j] at hchain
  have hsum : 2⁻¹ * Real.log (145 ^ 2 / (144 * 146)) + 2⁻¹ * Real.log (146 / 145) =
      2⁻¹ * Real.log (145 / 144) := by
    rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hadd : ENNReal.ofReal (2⁻¹ * Real.log (145 / 144)) =
      ENNReal.ofReal (2⁻¹ * Real.log (145 ^ 2 / (144 * 146))) +
        ENNReal.ofReal (2⁻¹ * Real.log (146 / 145)) := by
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))), hsum]
  rw [hadd] at hchain
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hchain).symm

/-! ### 5. Joint vs. single-electrode mutual information dichotomy (Section 5, line 319) -/

private lemma mutualInfo_joint_eq_top :
    (∃ f : (LTElectrode → Fin 2 → ℝ) → (Fin 2 → ℝ),
      Measurable f ∧ processTuple reconProc = f ∘ (fun x j ↦ processTuple (elecProc j) x)) ∧
    mutualInfoRV (fun x j ↦ processTuple (elecProc j) x) (processTuple reconProc) P14 = ⊤ := by
  let f : (LTElectrode → Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y k ↦
    if k.1 = 0 then 0 else ∑ j : LTElectrode, y j 0 * (1 / 30 : ℝ)
  have hf : Measurable f := Measurable.of_eval fun k ↦ by fin_cases k <;> dsimp [f] <;> fun_prop
  have hcomp : processTuple reconProc = f ∘ (fun x j ↦ processTuple (elecProc j) x) := by
    funext x k; fin_cases k
    · simp [f, reconProc_zero]
    · simp only [Function.comp_apply, f, processTuple_apply, reconProc,
        reconstructStimulusShift_apply, decWeight, elecProc, Finset.sum_singleton]
      simp
  have hnull : NullSingletonClass (P14.map (processTuple reconProc)) := ⟨fun u ↦ by
    have hmap1 : (P14.map (processTuple reconProc)).map (Function.eval 1) = gaussianReal 0 1 := by
      rw [Measure.map_map (measurable_pi_apply 1) (measurable_processTuple measurable_reconProc),
        show Function.eval 1 ∘ processTuple reconProc = reconProc 1 from
          funext fun x ↦ processTuple_apply reconProc x 1, map_reconProc_one]
    have hle : (P14.map (processTuple reconProc)) {u} ≤
        (P14.map (processTuple reconProc)) ((Function.eval 1) ⁻¹' {u 1}) :=
      measure_mono fun v hv ↦ by simp_all
    refine le_antisymm (hle.trans_eq ?_) bot_le
    rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _), hmap1]
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
    exact measure_singleton (u 1)⟩
  have hE_all : AEMeasurable (fun x j ↦ processTuple (elecProc j) x) P14 :=
    AEMeasurable.of_eval fun j ↦ (measurable_processTuple (measurable_elecProc j)).aemeasurable
  exact ⟨⟨f, hf, hcomp⟩, mutualInfoRV_comp_eq_top hE_all hf (Filter.EventuallyEq.of_eq hcomp)⟩

private lemma mutualInfo_single_lt_top (j : LTElectrode) :
    mutualInfoRV (processTuple (elecProc j)) (processTuple reconProc) P14 < ⊤ := by
  let f₁ : ℝ × ℝ → (Fin 2 → ℝ) := fun p k ↦ if k.1 = 0 then p.1 else p.2
  let g₁ : (Fin 2 → ℝ) → ℝ × ℝ := fun v ↦ (v 0, v 1)
  let f₂ : ℝ → (Fin 2 → ℝ) := fun r k ↦ if k.1 = 0 then 0 else r
  let g₂ : (Fin 2 → ℝ) → ℝ := fun v ↦ v 1
  have hf₁ : Measurable f₁ := Measurable.of_eval fun k ↦ by fin_cases k <;> dsimp [f₁] <;> fun_prop
  have hf₂ : Measurable f₂ := Measurable.of_eval fun k ↦ by fin_cases k <;> dsimp [f₂] <;> fun_prop
  have hret : mutualInfoRV (processTuple (elecProc j)) (processTuple reconProc) P14 =
      mutualInfoRV (fun x ↦ (elecProc j 0 x, elecProc j 1 x)) (reconProc 1) P14 := by
    refine mutualInfoRV_eq_of_retract
      (measurable_processTuple (measurable_elecProc j)).aemeasurable
      (measurable_processTuple measurable_reconProc).aemeasurable
      ((measurable_elecProc j 0).prodMk (measurable_elecProc j 1)).aemeasurable
      (measurable_reconProc 1).aemeasurable hf₁ (by fun_prop : Measurable g₁)
      hf₂ (by fun_prop : Measurable g₂) ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · funext x k; fin_cases k <;> simp [f₁]
    · funext x k; fin_cases k <;> simp [processTuple_apply, reconProc_zero, f₂]
    · funext x; simp [g₁]
    · funext x; simp [g₂]
  rw [hret, mutualInfo_fin3_bridge 145 1 5 145 (1 / 5) 1 (rowE0 j) (rowE1 j) rowSHat1
    (sum_rowE0_rowE0 j) (sum_rowE0_rowE1 j) (sum_rowE0_rowSHat1 j) (sum_rowE1_rowE1 j)
    (sum_rowE1_rowSHat1 j) sum_rowSHat1_self posDef_covFull (measurable_elecProc j 0)
    (measurable_elecProc j 1) (measurable_reconProc 1) (fun x ↦ by rw [sum_rowE0, elecProc_zero])
    (fun x ↦ by rw [sum_rowE1, elecProc_one]) (fun x ↦ by rw [sum_rowSHat1, reconProc_one])]
  exact ENNReal.ofReal_lt_top

/-! ### 6. Main existence theorem for the continuous Gaussian tracking model -/

/-- **Continuous 6-electrode Gaussian neural speech tracking model** (`arXiv:2501.16762v1`,
Sections 4–6): constructs `(P, S, E, E_ext, S_hat, g)` on `EuclideanSpace ℝ (Fin 14)` realizing
Eq. (7), Fig. 3, the Section 5 line 319 joint-vs-single MI dichotomy,
and the exact transfer-entropy rates and strict ordering of Eqs. (9)–(12). -/
theorem exists_ltElectrode_real_gaussian_tracking_model :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 14))) (_hP : IsProbabilityMeasure P)
      (S : Fin 2 → EuclideanSpace ℝ (Fin 14) → ℝ)
      (E : LTElectrode → Fin 2 → EuclideanSpace ℝ (Fin 14) → ℝ)
      (E_ext : ℤ → LTElectrode → EuclideanSpace ℝ (Fin 14) → ℝ)
      (S_hat : Fin 2 → EuclideanSpace ℝ (Fin 14) → ℝ) (g : ℤ → LTElectrode → ℝ),
      (∀ k, Measurable (S k)) ∧ (∀ j k, Measurable (E j k)) ∧
      (∀ t j, Measurable (E_ext t j)) ∧ (∀ k, Measurable (S_hat k)) ∧
      (∀ j k x, E j k x = E_ext k.1 j x) ∧
      (∀ k x, S_hat k x = reconstructStimulusShift (fun t j ↦ E_ext t j x) {-1} g k.1) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → E j₁ ≠ E j₂) ∧
      P.map (S 1) = gaussianReal 0 1 ∧ P.map (S_hat 1) = gaussianReal 0 1 ∧
      MemLp (S_hat 1) 2 P ∧ MemLp (S 1) 2 P ∧
      (∫ x, S_hat 1 x ∂P = 0) ∧ (∫ x, S 1 x ∂P = 0) ∧
      Var[S_hat 1; P] = 1 ∧ Var[S 1; P] = 1 ∧ pearsonCorr (S_hat 1) (S 1) P = 3 / 25 ∧
      (1 / 2 : ℝ) * (∫ x, (S_hat 1 x - S 1 x) ^ 2 ∂P) = 1 - pearsonCorr (S_hat 1) (S 1) P ∧
      (1 / 2 : ℝ) * (∫ x, (S_hat 1 x - S 1 x) ^ 2 ∂P) = 22 / 25 ∧
      rvCorrelationDistortion (S_hat 1) (S 1) P = 22 / 25 ∧
      rvCorrelationDistortionDB (S_hat 1) (S 1) P < 0 ∧
      (∃ f : (LTElectrode → Fin 2 → ℝ) → (Fin 2 → ℝ),
        Measurable f ∧ processTuple S_hat = f ∘ (fun x j ↦ processTuple (E j) x)) ∧
      mutualInfoRV (fun x j ↦ processTuple (E j) x) (processTuple S_hat) P = ⊤ ∧
      (∀ j : LTElectrode, mutualInfoRV (processTuple (E j)) (processTuple S_hat) P < ⊤) ∧
      transferEntropy S S_hat P = ENNReal.ofReal (2⁻¹ * Real.log (25 / 24)) ∧
      (∀ j : LTElectrode,
        transferEntropy (E j) S_hat P = ENNReal.ofReal (2⁻¹ * Real.log (29 / 24))) ∧
      (∀ j : LTElectrode,
        transferEntropy S (E j) P = ENNReal.ofReal (2⁻¹ * Real.log (146 / 145))) ∧
      rateStimulusToRecon S S_hat P = ENNReal.ofReal (2⁻¹ * Real.log (25 / 24)) ∧
      rateElectrodeToRecon E S_hat P = ENNReal.ofReal (2⁻¹ * Real.log (29 / 24)) ∧
      rateStimulusToElectrode S E P = ENNReal.ofReal (2⁻¹ * Real.log (146 / 145)) ∧
      eegDirectedRedundancyBound S E S_hat P = ENNReal.ofReal (2⁻¹ * Real.log (146 / 145)) ∧
      0 < eegDirectedRedundancyBound S E S_hat P ∧
      eegDirectedRedundancyBound S E S_hat P < rateStimulusToRecon S S_hat P ∧
      rateStimulusToRecon S S_hat P < rateElectrodeToRecon E S_hat P ∧
      rateElectrodeToRecon E S_hat P < ⊤ ∧
      eegDirectedRedundancyBound S E S_hat P ≤ rateStimulusToElectrode S E P ∧
      (∀ j₁ j₂ : LTElectrode,
        directedRedundancy S S_hat (E j₁) (E j₂) P ≤ eegDirectedRedundancyBound S E S_hat P) := by
  have hmem_hat := memLp_of_map_gaussianReal (measurable_reconProc 1) map_reconProc_one
  have hmem_S := memLp_of_map_gaussianReal (measurable_stimProc 1) map_stimProc_one
  have hmean_hat := integral_of_map_gaussianReal (measurable_reconProc 1) map_reconProc_one
  have hmean_S := integral_of_map_gaussianReal (measurable_stimProc 1) map_stimProc_one
  have hvar_hat := variance_of_map_gaussianReal (measurable_reconProc 1) map_reconProc_one
  have hvar_S := variance_of_map_gaussianReal (measurable_stimProc 1) map_stimProc_one
  have hmse := half_mse_eq_one_sub_pearsonCorr hmem_hat hmem_S hmean_hat hmean_S hvar_hat hvar_S
  have hRss : rateStimulusToRecon stimProc reconProc P14 =
      ENNReal.ofReal (2⁻¹ * Real.log (25 / 24)) := by
    rw [rateStimulusToRecon_def, transferEntropy_S_SHat]
  have hRetohs : rateElectrodeToRecon elecProc reconProc P14 =
      ENNReal.ofReal (2⁻¹ * Real.log (29 / 24)) := by
    rw [rateElectrodeToRecon_def]; simp only [transferEntropy_E_SHat]; exact Finset.inf'_const _ _
  have hRse : rateStimulusToElectrode stimProc elecProc P14 =
      ENNReal.ofReal (2⁻¹ * Real.log (146 / 145)) := by
    rw [rateStimulusToElectrode_def]; simp only [transferEntropy_S_E]; exact Finset.inf'_const _ _
  have hR : eegDirectedRedundancyBound stimProc elecProc reconProc P14 =
      ENNReal.ofReal (2⁻¹ * Real.log (146 / 145)) := by
    rw [eegDirectedRedundancyBound_def, hRss, hRetohs, hRse,
      min_eq_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num))),
      min_eq_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num)))]
  exact ⟨P14, inferInstance, stimProc, elecProc, elecExt, reconProc, decWeight,
    measurable_stimProc, measurable_elecProc, measurable_elecExt, measurable_reconProc,
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, elecProc_pairwise_ne, map_stimProc_one, map_reconProc_one,
    hmem_hat, hmem_S, hmean_hat, hmean_S, hvar_hat, hvar_S, pearsonCorr_recon_stim, hmse,
    by rw [hmse, pearsonCorr_recon_stim]; norm_num,
    by rw [rvCorrelationDistortion_def, pearsonCorr_recon_stim]; norm_num,
    rvCorrelationDistortionDB_lt_zero_of_pos_abs (by rw [pearsonCorr_recon_stim]; norm_num)
      (by rw [pearsonCorr_recon_stim]; norm_num),
    mutualInfo_joint_eq_top.1, mutualInfo_joint_eq_top.2, mutualInfo_single_lt_top,
    transferEntropy_S_SHat, transferEntropy_E_SHat, transferEntropy_S_E, hRss, hRetohs, hRse, hR,
    by rw [hR, ENNReal.ofReal_pos]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    by rw [hR, hRss]; exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num)
      (Real.log_pos (by norm_num)))).mpr (mul_lt_mul_of_pos_left
        (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)),
    by rw [hRss, hRetohs]; exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num)
      (Real.log_pos (by norm_num)))).mpr (mul_lt_mul_of_pos_left
        (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)),
    by rw [hRetohs]; exact ENNReal.ofReal_lt_top, by rw [hR, hRse],
    fun j₁ j₂ ↦ by rw [hR, ← transferEntropy_S_E j₁, directedRedundancy_def]; exact
      (min_le_right _ _).trans (min_le_left _ _)⟩

end ContinuousTrackingModel

end Papers.arxiv_2501_16762

end
