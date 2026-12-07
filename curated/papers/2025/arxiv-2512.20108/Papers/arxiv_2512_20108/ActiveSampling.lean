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

public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Uncertainty-Guided Active Sampling, Collaborative Electromagnetic Map Model, and Metrics

Formalization of Section IV (*Uncertainty-Aware Active Sensing*) and the models and metrics of
Section V (*Experiments*) from `arXiv:2512.20108v2` (`IEEE_TAES_regular_template_latex.tex`)
under standard Lean axioms:

1. **Posterior Uncertainty Estimation (Subsection IV-A)**:
   For an ensemble of $N$ Monte Carlo posterior maps $\{s_1, \dots, s_N\}$ over $\alpha$, the
   empirical posterior mean $\bar{s}(p) = \frac{1}{N} \sum_{k=1}^N s_k(p)$ ($N \ge 1$) and
   Bessel-corrected uncertainty map $V(p) = \frac{1}{N - 1} \sum_{k=1}^N (s_k(p) - \bar{s}(p))^2$
   ($N \ge 2$) satisfy nonnegativity, zero-sum centering, consensus characterization, empirical MSE
   decomposition, Bessel König--Huygens identity, translation invariance, quadratic scaling, and
   $V(p) = \frac{N}{N - 1}\,\mathrm{sampleMSE}$.
2. **Diversity-Aware Sensing-Location Selection (Subsection IV-B, Algorithm 2)**:
   Over unobserved pixels $D = \Omega \setminus S_{\mathrm{obs}}$, $\tilde{v}_p = V(p) /
   \max_{q \in D} V(q)$ and normalized 3D features $\phi(i, j) = [(i-1)/(I-1), (j-1)/(J-1),
   \tilde{v}_{ij}] \in \mathbb{R}^3$ connect to `ProbabilityTheory.partitionWCSS_lloydStep_le` for
   monotone Lloyd WCSS descent. Selecting $\arg\max_{p \in \mathcal{C}_k} V(p)$ across $Q$ nonempty
   clusters gives an injective batch $|\mathcal{Q}| = Q$ disjoint from $S_{\mathrm{obs}}$, expands
   $|S_{\mathrm{obs}}|$ by $Q$, dominates cluster averages, and avoids top-$Q$ hotspot clumping.
3. **Collaborative EM Map Model, PSNR, and IDW Baseline (Section V)**:
   Collaborative field $E = \sum_{r=1}^R S_r \odot \mathcal{F}(C_r) + N$, PSNR
   $10 \log_{10}(\mathrm{MAX}^2 / \mathrm{MSE})$ with strict antitonicity in MSE, and IDW
   interpolation bounded in $[\min_{q \in S_{\mathrm{obs}}} y(q), \max_{q \in S_{\mathrm{obs}}}
   y(q)]$.

## Main declarations

- `Papers.arxiv_2512_20108.ensemblePosteriorMean`, `Papers.arxiv_2512_20108.uncertaintyMap`,
  `Papers.arxiv_2512_20108.uncertaintyMap_eq_zero_iff`,
  `Papers.arxiv_2512_20108.mean_sq_sub_const_eq_uncertaintyMap_add_sq`,
  `Papers.arxiv_2512_20108.uncertaintyMap_eq_bessel_mean_sq_sub_sq_mean`.
- `Papers.arxiv_2512_20108.maxUncertaintyOn`, `Papers.arxiv_2512_20108.normalizedUncertaintyOn`,
  `Papers.arxiv_2512_20108.uncertaintyFeatureVec`,
  `Papers.arxiv_2512_20108.uncertaintyFeature_lloydStep_wcss_le`.
- `Papers.arxiv_2512_20108.IsClusterMaxUncertainty`, `Papers.arxiv_2512_20108.selectClusterMax`,
  `Papers.arxiv_2512_20108.unobsPixels`, `Papers.arxiv_2512_20108.activeSelectedBatch`,
  `Papers.arxiv_2512_20108.updateObservedSet`,
  `Papers.arxiv_2512_20108.selectClusterMax_injective_of_isClusterPartition`,
  `Papers.arxiv_2512_20108.card_activeSelectedBatch_eq`,
  `Papers.arxiv_2512_20108.disjoint_activeSelectedBatch_of_isClusterPartition`,
  `Papers.arxiv_2512_20108.card_updateObservedSet_eq`,
  `Papers.arxiv_2512_20108.cluster_average_uncertainty_le_selectClusterMax`.
- `Papers.arxiv_2512_20108.emFieldMap`, `Papers.arxiv_2512_20108.psnr`,
  `Papers.arxiv_2512_20108.psnr_strictAntiOn_mse`, `Papers.arxiv_2512_20108.idwInterpolate`,
  `Papers.arxiv_2512_20108.idwInterpolate_mem_Icc_of_pos`.

## Source correspondence (`IEEE_TAES_regular_template_latex.tex`)

- Subsection IV-A (`lines 1040–1069`), `\label{eq:posterior_mean_empirical}` (`line 1057`),
  `\label{eq:uncertainty_map}` (`lines 1060–1067`): `ensemblePosteriorMean`, `uncertaintyMap`,
  `uncertaintyMap_nonneg`, `uncertaintyMap_eq_mul_sampleMSE`,
  `sum_sub_ensemblePosteriorMean_eq_zero`, `uncertaintyMap_eq_zero_iff`, `uncertaintyMap_const`,
  `mean_sq_sub_const_eq_uncertaintyMap_add_sq`, `uncertaintyMap_le_bessel_sq_sub_const`,
  `bessel_sq_sub_const_eq_uncertaintyMap_iff`, `uncertaintyMap_eq_bessel_mean_sq_sub_sq_mean`,
  `ensemblePosteriorMean_add_const`, `uncertaintyMap_add_const`, `ensemblePosteriorMean_smul`,
  `uncertaintyMap_smul`.
- Subsection IV-B (`lines 1096–1135`), `\label{eq:active_feature}` (`lines 1106–1115`), &
  Subsection IV-C `\label{alg:uncertainty_guided}` (Algorithm 2, `lines 1139–1153`):
  `maxUncertaintyOn`, `normalizedUncertaintyOn`, `normalizedUncertaintyOn_nonneg`,
  `normalizedUncertaintyOn_le_one`, `normalizedUncertaintyOn_mem_Icc`,
  `exists_normalizedUncertaintyOn_eq_one`, `uncertaintyFeatureVec`,
  `uncertaintyFeatureVec_coord_zero_mem_Icc`, `uncertaintyFeatureVec_coord_one_mem_Icc`,
  `uncertaintyFeatureVec_injective`, `uncertaintyFeature_lloydStep_wcss_le_of_normDomain`,
  `uncertaintyFeature_lloydStep_wcss_le`, `IsClusterMaxUncertainty`,
  `exists_isClusterMaxUncertainty`, `selectClusterMax`, `unobsPixels`, `activeSelectedBatch`,
  `updateObservedSet`, `selectClusterMax_injective_of_isClusterPartition`,
  `card_activeSelectedBatch_eq`, `disjoint_activeSelectedBatch_of_isClusterPartition`,
  `card_updateObservedSet_eq`, `cluster_average_uncertainty_le_selectClusterMax`.
- Section V (`lines 1155–1422`), `\label{eq:em_map_model}` (`lines 1184–1188`), PSNR (`line 1177`),
  IDW (`lines 1165, 1224, 1246, 1279, 1396, 1418`): `emFieldMap`, `emFieldMap_apply`,
  `emFieldMap_zero_noise`, `emFieldMap_nonneg`, `psnr`, `psnr_strictAntiOn_mse`, `idwInterpolate`,
  `idwInterpolate_mem_Icc_of_pos`.
-/

public section

namespace Papers.arxiv_2512_20108

open ProbabilityTheory PaperLib

/-! ### Subsection IV-A: Epistemic Uncertainty Estimation -/

section EpistemicUncertainty
variable {α : Type*}

/-- Empirical posterior mean $\bar{\mathbf{s}}(p) = \frac{1}{N} \sum_{k=1}^{N} \mathbf{s}_k(p)$
of $N$ posterior sample maps $s : \mathrm{Fin}\, N \to \alpha \to \mathbb{R}$ at pixel $p$. -/
noncomputable def ensemblePosteriorMean (N : ℕ) (s : Fin N → α → ℝ) (p : α) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, s k p
/-- Definitional unfolding of `ensemblePosteriorMean`. -/
lemma ensemblePosteriorMean_def (N : ℕ) (s : Fin N → α → ℝ) (p : α) :
    ensemblePosteriorMean N s p = (N : ℝ)⁻¹ * ∑ k : Fin N, s k p := by rfl
/-- Pointwise evaluation of `ensemblePosteriorMean`. -/
@[simp, grind =]
lemma ensemblePosteriorMean_apply (N : ℕ) (s : Fin N → α → ℝ) (p : α) :
    ensemblePosteriorMean N s p = (N : ℝ)⁻¹ * ∑ k : Fin N, s k p := by rfl

/-- When all $N > 0$ ensemble members equal $s_0$, the empirical posterior mean equals $s_0$. -/
theorem ensemblePosteriorMean_const {N : ℕ} (hN : 0 < N) (s₀ : α → ℝ) (p : α) :
    ensemblePosteriorMean N (fun _ ↦ s₀) p = s₀ p := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [ensemblePosteriorMean_apply, hNR]

/-- Nonnegativity of `ensemblePosteriorMean` for $N > 0$ when all realizations are nonnegative. -/
theorem ensemblePosteriorMean_nonneg {N : ℕ} (hN : 0 < N) (s : Fin N → α → ℝ) (p : α)
    (hs : ∀ k : Fin N, 0 ≤ s k p) :
    0 ≤ ensemblePosteriorMean N s p :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_pos.mpr hN).le) (Finset.sum_nonneg fun k _ ↦ hs k)

/-- Pixel-wise Bessel-corrected epistemic uncertainty map
$\mathbf{V}(p) = \frac{1}{N - 1} \sum_{k=1}^{N} (\mathbf{s}_k(p) - \bar{\mathbf{s}}(p))^2$
across $N \ge 2$ posterior sample maps $s : \mathrm{Fin}\, N \to \alpha \to \mathbb{R}$. -/
noncomputable def uncertaintyMap (N : ℕ) (s : Fin N → α → ℝ) (p : α) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ k : Fin N, (s k p - ensemblePosteriorMean N s p) ^ 2
/-- Definitional unfolding of `uncertaintyMap`. -/
lemma uncertaintyMap_def (N : ℕ) (s : Fin N → α → ℝ) (p : α) :
    uncertaintyMap N s p =
      ((N : ℝ) - 1)⁻¹ * ∑ k : Fin N, (s k p - ensemblePosteriorMean N s p) ^ 2 := by rfl
/-- Pointwise evaluation of `uncertaintyMap`. -/
@[simp, grind =]
lemma uncertaintyMap_apply (N : ℕ) (s : Fin N → α → ℝ) (p : α) :
    uncertaintyMap N s p =
      ((N : ℝ) - 1)⁻¹ * ∑ k : Fin N, (s k p - ensemblePosteriorMean N s p) ^ 2 := by rfl

private lemma sub_one_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Nonnegativity of the epistemic uncertainty map for $N \ge 2$: $0 \le \mathbf{V}(p)$. -/
theorem uncertaintyMap_nonneg {N : ℕ} (hN : 2 ≤ N) (s : Fin N → α → ℝ) (p : α) :
    0 ≤ uncertaintyMap N s p :=
  mul_nonneg (inv_nonneg.mpr (sub_one_pos_of_two_le hN).le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact bridge to `Statistics.sampleMSE`: for $N \ge 2$, $\mathbf{V}(p) = \frac{N}{N - 1}\,
\mathrm{sampleMSE}$. -/
theorem uncertaintyMap_eq_mul_sampleMSE {N : ℕ} (hN : 2 ≤ N) (s : Fin N → α → ℝ) (p : α) :
    uncertaintyMap N s p =
      ((N : ℝ) / ((N : ℝ) - 1)) *
        Statistics.sampleMSE Finset.univ (fun k : Fin N ↦ s k p)
          (fun _ ↦ ensemblePosteriorMean N s p) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hN).ne'
  rw [uncertaintyMap_apply, Statistics.sampleMSE_apply, Finset.card_univ, Fintype.card_fin]
  field_simp [hNR, hN1]

/-- For $N > 0$, deviations from the empirical posterior mean sum to zero. -/
theorem sum_sub_ensemblePosteriorMean_eq_zero {N : ℕ} (hN : 0 < N)
    (s : Fin N → α → ℝ) (p : α) :
    ∑ k : Fin N, (s k p - ensemblePosteriorMean N s p) = 0 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ensemblePosteriorMean_apply, mul_inv_cancel_left₀ hNR, sub_self]

/-- For $N \ge 2$, $\mathbf{V}(p) = 0$ iff all realizations agree with $\bar{\mathbf{s}}(p)$. -/
theorem uncertaintyMap_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) (s : Fin N → α → ℝ) (p : α) :
    uncertaintyMap N s p = 0 ↔ ∀ k : Fin N, s k p = ensemblePosteriorMean N s p := by
  have hinv : ((N : ℝ) - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_one_pos_of_two_le hN).ne'
  rw [uncertaintyMap_apply, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, sq_eq_zero_iff, sub_eq_zero, true_implies]

/-- For $N \ge 2$, a constant ensemble has zero epistemic uncertainty. -/
theorem uncertaintyMap_const {N : ℕ} (hN : 2 ≤ N) (s₀ : α → ℝ) (p : α) :
    uncertaintyMap N (fun _ ↦ s₀) p = 0 := by
  rw [uncertaintyMap_eq_zero_iff hN]
  intro _
  rw [ensemblePosteriorMean_const (by omega)]

private lemma sum_sq_sub_const_eq {N : ℕ} (hN : 0 < N)
    (s : Fin N → α → ℝ) (p : α) (c : ℝ) :
    ∑ k : Fin N, (s k p - c) ^ 2 =
      (∑ k : Fin N, (s k p - ensemblePosteriorMean N s p) ^ 2) +
        (N : ℝ) * (ensemblePosteriorMean N s p - c) ^ 2 := by
  let μ := ensemblePosteriorMean N s p
  have hexp : ∀ k : Fin N, (s k p - c) ^ 2 =
      (s k p - μ) ^ 2 + 2 * (μ - c) * (s k p - μ) + (μ - c) ^ 2 := fun k ↦ by ring
  calc ∑ k : Fin N, (s k p - c) ^ 2
      = ∑ k : Fin N, ((s k p - μ) ^ 2 + 2 * (μ - c) * (s k p - μ) + (μ - c) ^ 2) :=
        Finset.sum_congr rfl fun k _ ↦ hexp k
    _ = (∑ k : Fin N, (s k p - μ) ^ 2) + 2 * (μ - c) * (∑ k : Fin N, (s k p - μ)) +
          (N : ℝ) * (μ - c) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ k : Fin N, (s k p - μ) ^ 2) + (N : ℝ) * (μ - c) ^ 2 := by
        rw [sum_sub_ensemblePosteriorMean_eq_zero hN, mul_zero, add_zero]

/-- Empirical bias-variance decomposition for $N \ge 2$:
$\frac{1}{N}\sum_{k=1}^N (\mathbf{s}_k(p)-c)^2 = \frac{N-1}{N}\mathbf{V}(p) +
(\bar{\mathbf{s}}(p)-c)^2$. -/
theorem mean_sq_sub_const_eq_uncertaintyMap_add_sq {N : ℕ} (hN : 2 ≤ N)
    (s : Fin N → α → ℝ) (p : α) (c : ℝ) :
    (N : ℝ)⁻¹ * (∑ k : Fin N, (s k p - c) ^ 2) =
      (((N : ℝ) - 1) / (N : ℝ)) * uncertaintyMap N s p +
        (ensemblePosteriorMean N s p - c) ^ 2 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hN).ne'
  rw [sum_sq_sub_const_eq (by omega) s p c, mul_add, inv_mul_cancel_left₀ hNR,
    uncertaintyMap_apply]
  field_simp [hNR, hN1]

private lemma bessel_sq_sub_const_eq_add {N : ℕ} (hN : 2 ≤ N)
    (s : Fin N → α → ℝ) (p : α) (c : ℝ) :
    ((N : ℝ) - 1)⁻¹ * (∑ k : Fin N, (s k p - c) ^ 2) =
      uncertaintyMap N s p +
        ((N : ℝ) / ((N : ℝ) - 1)) * (ensemblePosteriorMean N s p - c) ^ 2 := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hN).ne'
  rw [sum_sq_sub_const_eq (by omega) s p c, mul_add, uncertaintyMap_apply]
  field_simp [hN1]

/-- Minimum Bessel-normalized deviation optimality of the posterior mean for $N \ge 2$. -/
theorem uncertaintyMap_le_bessel_sq_sub_const {N : ℕ} (hN : 2 ≤ N)
    (s : Fin N → α → ℝ) (p : α) (c : ℝ) :
    uncertaintyMap N s p ≤ ((N : ℝ) - 1)⁻¹ * ∑ k : Fin N, (s k p - c) ^ 2 := by
  have hN1 := sub_one_pos_of_two_le hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [bessel_sq_sub_const_eq_add hN s p c]
  linarith [mul_nonneg (div_nonneg hNpos.le hN1.le)
    (sq_nonneg (ensemblePosteriorMean N s p - c))]

/-- Unique optimality of the posterior mean for $N \ge 2$:
$\frac{1}{N-1}\sum_k (\mathbf{s}_k(p)-c)^2 = \mathbf{V}(p) \iff c = \bar{\mathbf{s}}(p)$. -/
theorem bessel_sq_sub_const_eq_uncertaintyMap_iff {N : ℕ} (hN : 2 ≤ N)
    (s : Fin N → α → ℝ) (p : α) (c : ℝ) :
    ((N : ℝ) - 1)⁻¹ * (∑ k : Fin N, (s k p - c) ^ 2) = uncertaintyMap N s p ↔
      c = ensemblePosteriorMean N s p := by
  have hN1 := sub_one_pos_of_two_le hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoeff : (N : ℝ) / ((N : ℝ) - 1) ≠ 0 := div_ne_zero hNpos.ne' hN1.ne'
  rw [bessel_sq_sub_const_eq_add hN s p c, add_eq_left, mul_eq_zero, or_iff_right hcoeff,
    sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- Bessel-corrected König--Huygens identity for $N \ge 2$:
$\mathbf{V}(p) = \frac{1}{N-1}\sum_{k=1}^N \mathbf{s}_k(p)^2 -
\frac{N}{N-1}\bar{\mathbf{s}}(p)^2$. -/
theorem uncertaintyMap_eq_bessel_mean_sq_sub_sq_mean {N : ℕ} (hN : 2 ≤ N)
    (s : Fin N → α → ℝ) (p : α) :
    uncertaintyMap N s p =
      ((N : ℝ) - 1)⁻¹ * (∑ k : Fin N, s k p ^ 2) -
        ((N : ℝ) / ((N : ℝ) - 1)) * ensemblePosteriorMean N s p ^ 2 := by
  have h := bessel_sq_sub_const_eq_add hN s p 0
  simp only [sub_zero] at h
  linarith

/-- Translation equivariance of `ensemblePosteriorMean` for $N > 0$. -/
theorem ensemblePosteriorMean_add_const {N : ℕ} (hN : 0 < N)
    (s : Fin N → α → ℝ) (c : ℝ) (p : α) :
    ensemblePosteriorMean N (fun k q ↦ s k q + c) p =
      ensemblePosteriorMean N s p + c := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [ensemblePosteriorMean_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hNR]

/-- Translation invariance of `uncertaintyMap` for $N \ge 2$. -/
theorem uncertaintyMap_add_const {N : ℕ} (hN : 2 ≤ N)
    (s : Fin N → α → ℝ) (c : ℝ) (p : α) :
    uncertaintyMap N (fun k q ↦ s k q + c) p = uncertaintyMap N s p := by
  simp only [uncertaintyMap_apply, ensemblePosteriorMean_add_const (by omega : 0 < N)]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Homogeneous scaling of `ensemblePosteriorMean` for $N > 0$. -/
theorem ensemblePosteriorMean_smul {N : ℕ} (hN : 0 < N) (c : ℝ)
    (s : Fin N → α → ℝ) (p : α) :
    ensemblePosteriorMean N (fun k q ↦ c * s k q) p = c * ensemblePosteriorMean N s p := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← mul_right_inj' hNR, ensemblePosteriorMean_apply, ensemblePosteriorMean_apply,
    mul_inv_cancel_left₀ hNR, mul_left_comm, mul_inv_cancel_left₀ hNR, ← Finset.mul_sum]

/-- Quadratic scaling equivariance of `uncertaintyMap` for $N \ge 2$. -/
theorem uncertaintyMap_smul {N : ℕ} (hN : 2 ≤ N) (c : ℝ)
    (s : Fin N → α → ℝ) (p : α) :
    uncertaintyMap N (fun k q ↦ c * s k q) p = c ^ 2 * uncertaintyMap N s p := by
  simp only [uncertaintyMap_apply, ensemblePosteriorMean_smul (by omega : 0 < N)]
  have hsum : ∑ k : Fin N, (c * s k p - c * ensemblePosteriorMean N s p) ^ 2 =
      c ^ 2 * ∑ k : Fin N, (s k p - ensemblePosteriorMean N s p) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring
end EpistemicUncertainty

/-! ### Subsection IV-B: Diversity-Aware K-Means Active Sampling Strategy (Algorithm 2) -/

section ActiveSampling
variable {α : Type*}

/-- Maximum epistemic uncertainty $\max_{q \in D} \mathbf{V}(q)$ over a nonempty finite set of
candidate pixels $D \subseteq \alpha$. -/
def maxUncertaintyOn (D : Finset α) (hD : D.Nonempty) (V : α → ℝ) : ℝ :=
  D.sup' hD V
/-- Definitional unfolding of `maxUncertaintyOn`. -/
lemma maxUncertaintyOn_def (D : Finset α) (hD : D.Nonempty) (V : α → ℝ) :
    maxUncertaintyOn D hD V = D.sup' hD V := by rfl
/-- Evaluation of `maxUncertaintyOn`. -/
@[simp, grind =]
lemma maxUncertaintyOn_apply (D : Finset α) (hD : D.Nonempty) (V : α → ℝ) :
    maxUncertaintyOn D hD V = D.sup' hD V := by rfl
/-- Every candidate pixel $p \in D$ has uncertainty bounded above by `maxUncertaintyOn D hD V`. -/
theorem le_maxUncertaintyOn {D : Finset α} (hD : D.Nonempty) (V : α → ℝ) {p : α} (hp : p ∈ D) :
    V p ≤ maxUncertaintyOn D hD V :=
  Finset.le_sup' V hp
/-- `maxUncertaintyOn D hD V ≤ c` holds if and only if `V p ≤ c` for all `p ∈ D`. -/
@[grind =]
theorem maxUncertaintyOn_le_iff {D : Finset α} (hD : D.Nonempty) (V : α → ℝ) (c : ℝ) :
    maxUncertaintyOn D hD V ≤ c ↔ ∀ p ∈ D, V p ≤ c :=
  Finset.sup'_le_iff hD V

/-- The maximum uncertainty `maxUncertaintyOn D hD V` is attained at some pixel in `D`. -/
theorem exists_mem_eq_maxUncertaintyOn (D : Finset α) (hD : D.Nonempty) (V : α → ℝ) :
    ∃ p ∈ D, V p = maxUncertaintyOn D hD V := by
  obtain ⟨p, hp, hVp⟩ := Finset.exists_mem_eq_sup' hD V
  exact ⟨p, hp, hVp.symm⟩

/-- Nonnegativity of `maxUncertaintyOn` when `V` is nonnegative on `D`. -/
theorem maxUncertaintyOn_nonneg {D : Finset α} (hD : D.Nonempty) {V : α → ℝ}
    (hV : ∀ p ∈ D, 0 ≤ V p) :
    0 ≤ maxUncertaintyOn D hD V := by
  rcases hD with ⟨p, hp⟩
  exact (hV p hp).trans (le_maxUncertaintyOn ⟨p, hp⟩ V hp)

/-- Normalized epistemic uncertainty $\tilde{v}_p = \mathbf{V}(p) / \max_{q \in D} \mathbf{V}(q)$
with respect to a nonempty candidate pixel set $D \subseteq \alpha$. -/
noncomputable def normalizedUncertaintyOn (D : Finset α) (hD : D.Nonempty) (V : α → ℝ)
    (p : α) : ℝ :=
  V p / maxUncertaintyOn D hD V
/-- Definitional unfolding of `normalizedUncertaintyOn`. -/
lemma normalizedUncertaintyOn_def (D : Finset α) (hD : D.Nonempty) (V : α → ℝ) (p : α) :
    normalizedUncertaintyOn D hD V p = V p / maxUncertaintyOn D hD V := by rfl
/-- Pointwise evaluation of `normalizedUncertaintyOn`. -/
@[simp, grind =]
lemma normalizedUncertaintyOn_apply (D : Finset α) (hD : D.Nonempty) (V : α → ℝ) (p : α) :
    normalizedUncertaintyOn D hD V p = V p / maxUncertaintyOn D hD V := by rfl

/-- Nonnegativity of $\tilde{v}_p$ for $p \in D$ when $V(p) \ge 0$ and
$\max_{q \in D} \mathbf{V}(q) > 0$. -/
theorem normalizedUncertaintyOn_nonneg {D : Finset α} (hD : D.Nonempty) {V : α → ℝ}
    (hmax : 0 < maxUncertaintyOn D hD V) {p : α} (hp : p ∈ D) (hVp : 0 ≤ V p) :
    0 ≤ normalizedUncertaintyOn D hD V p := by
  have hM_nonneg : 0 ≤ maxUncertaintyOn D hD V := hVp.trans (le_maxUncertaintyOn hD V hp)
  have hmul : 0 ≤ normalizedUncertaintyOn D hD V p * maxUncertaintyOn D hD V := by
    rw [normalizedUncertaintyOn_apply, div_mul_cancel₀ _ hmax.ne']
    exact hVp
  have hres := mul_nonneg hmul (inv_nonneg.mpr hM_nonneg)
  rwa [mul_assoc, mul_inv_cancel₀ hmax.ne', mul_one] at hres

/-- For every pixel $p \in D$, when $\max_{q \in D} \mathbf{V}(q) > 0$, the normalized uncertainty
satisfies $\tilde{v}_p \le 1$. -/
theorem normalizedUncertaintyOn_le_one {D : Finset α} (hD : D.Nonempty) {V : α → ℝ}
    (hmax : 0 < maxUncertaintyOn D hD V) {p : α} (hp : p ∈ D) :
    normalizedUncertaintyOn D hD V p ≤ 1 :=
  (div_le_one hmax).mpr (le_maxUncertaintyOn hD V hp)

/-- For every pixel $p \in D$ with $V(p) \ge 0$ and $\max_{q \in D} \mathbf{V}(q) > 0$, the
normalized uncertainty lies in the unit interval $[0, 1]$. -/
theorem normalizedUncertaintyOn_mem_Icc {D : Finset α} (hD : D.Nonempty) {V : α → ℝ}
    (hmax : 0 < maxUncertaintyOn D hD V) {p : α} (hp : p ∈ D) (hVp : 0 ≤ V p) :
    normalizedUncertaintyOn D hD V p ∈ Set.Icc 0 1 :=
  ⟨normalizedUncertaintyOn_nonneg hD hmax hp hVp, normalizedUncertaintyOn_le_one hD hmax hp⟩

/-- Whenever $\max_{q \in D} \mathbf{V}(q) > 0$, there exists a pixel $p \in D$ attaining unit
normalized uncertainty $\tilde{v}_p = 1$. -/
theorem exists_normalizedUncertaintyOn_eq_one {D : Finset α} (hD : D.Nonempty) {V : α → ℝ}
    (hmax : 0 < maxUncertaintyOn D hD V) :
    ∃ p ∈ D, normalizedUncertaintyOn D hD V p = 1 := by
  obtain ⟨p, hp, hVp⟩ := exists_mem_eq_maxUncertaintyOn D hD V
  refine ⟨p, hp, ?_⟩
  rw [normalizedUncertaintyOn_apply, hVp, div_self hmax.ne']

/-- Three-dimensional normalized spatial-uncertainty feature vector
$\phi(i, j) = [(i - 1) / (I - 1),\, (j - 1) / (J - 1),\, \tilde{v}_{ij}] \in \mathbb{R}^3$
for $0$-indexed grid pixels $p = (i, j) \in \mathrm{Fin}\, I \times \mathrm{Fin}\, J$. -/
noncomputable def uncertaintyFeatureVec {I J : ℕ} (D : Finset (Fin I × Fin J))
    (hD : D.Nonempty) (V : Fin I × Fin J → ℝ) (p : Fin I × Fin J) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![((p.1 : ℕ) : ℝ) / ((I - 1 : ℕ) : ℝ),
      ((p.2 : ℕ) : ℝ) / ((J - 1 : ℕ) : ℝ),
      normalizedUncertaintyOn D hD V p]
/-- Definitional unfolding of `uncertaintyFeatureVec`. -/
lemma uncertaintyFeatureVec_def {I J : ℕ} (D : Finset (Fin I × Fin J))
    (hD : D.Nonempty) (V : Fin I × Fin J → ℝ) (p : Fin I × Fin J) :
    uncertaintyFeatureVec D hD V p = WithLp.toLp 2
      ![((p.1 : ℕ) : ℝ) / ((I - 1 : ℕ) : ℝ), ((p.2 : ℕ) : ℝ) / ((J - 1 : ℕ) : ℝ),
        normalizedUncertaintyOn D hD V p] := by rfl
/-- Pointwise evaluation of `uncertaintyFeatureVec`. -/
@[grind =]
lemma uncertaintyFeatureVec_apply {I J : ℕ} (D : Finset (Fin I × Fin J))
    (hD : D.Nonempty) (V : Fin I × Fin J → ℝ) (p : Fin I × Fin J) :
    uncertaintyFeatureVec D hD V p = WithLp.toLp 2
      ![((p.1 : ℕ) : ℝ) / ((I - 1 : ℕ) : ℝ), ((p.2 : ℕ) : ℝ) / ((J - 1 : ℕ) : ℝ),
        normalizedUncertaintyOn D hD V p] := by rfl
/-- First coordinate of `uncertaintyFeatureVec` is $i / (I - 1)$. -/
@[simp]
lemma uncertaintyFeatureVec_coord_zero {I J : ℕ} (D : Finset (Fin I × Fin J))
    (hD : D.Nonempty) (V : Fin I × Fin J → ℝ) (p : Fin I × Fin J) :
    (uncertaintyFeatureVec D hD V p).ofLp 0 = ((p.1 : ℕ) : ℝ) / ((I - 1 : ℕ) : ℝ) := by rfl
/-- Second coordinate of `uncertaintyFeatureVec` is $j / (J - 1)$. -/
@[simp]
lemma uncertaintyFeatureVec_coord_one {I J : ℕ} (D : Finset (Fin I × Fin J))
    (hD : D.Nonempty) (V : Fin I × Fin J → ℝ) (p : Fin I × Fin J) :
    (uncertaintyFeatureVec D hD V p).ofLp 1 = ((p.2 : ℕ) : ℝ) / ((J - 1 : ℕ) : ℝ) := by rfl
/-- Third coordinate of `uncertaintyFeatureVec` is $\tilde{v}_{ij}$. -/
@[simp]
lemma uncertaintyFeatureVec_coord_two {I J : ℕ} (D : Finset (Fin I × Fin J))
    (hD : D.Nonempty) (V : Fin I × Fin J → ℝ) (p : Fin I × Fin J) :
    (uncertaintyFeatureVec D hD V p).ofLp 2 = normalizedUncertaintyOn D hD V p := by rfl

/-- For $I \ge 2$, coordinate $0$ of `uncertaintyFeatureVec` lies in $[0, 1]$. -/
theorem uncertaintyFeatureVec_coord_zero_mem_Icc {I J : ℕ} (hI : 2 ≤ I)
    (D : Finset (Fin I × Fin J)) (hD : D.Nonempty) (V : Fin I × Fin J → ℝ)
    (p : Fin I × Fin J) :
    (uncertaintyFeatureVec D hD V p).ofLp 0 ∈ Set.Icc 0 1 := by
  rw [uncertaintyFeatureVec_coord_zero]
  have hIpos : (0 : ℝ) < ((I - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ((p.1 : ℕ) : ℝ) ≤ ((I - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt p.1.isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hIpos.le, (div_le_one hIpos).mpr hle⟩

/-- For $J \ge 2$, coordinate $1$ of `uncertaintyFeatureVec` lies in $[0, 1]$. -/
theorem uncertaintyFeatureVec_coord_one_mem_Icc {I J : ℕ} (hJ : 2 ≤ J)
    (D : Finset (Fin I × Fin J)) (hD : D.Nonempty) (V : Fin I × Fin J → ℝ)
    (p : Fin I × Fin J) :
    (uncertaintyFeatureVec D hD V p).ofLp 1 ∈ Set.Icc 0 1 := by
  rw [uncertaintyFeatureVec_coord_one]
  have hJpos : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ((p.2 : ℕ) : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt p.2.isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hJpos.le, (div_le_one hJpos).mpr hle⟩

/-- For $I, J \ge 2$, the 3D normalized spatial-uncertainty feature embedding $\phi :
\mathrm{Fin}\, I \times \mathrm{Fin}\, J \to \mathbb{R}^3$ is injective because its first two
coordinates recover the spatial grid indices $(i, j)$. -/
theorem uncertaintyFeatureVec_injective {I J : ℕ} (hI : 2 ≤ I) (hJ : 2 ≤ J)
    (D : Finset (Fin I × Fin J)) (hD : D.Nonempty) (V : Fin I × Fin J → ℝ) :
    Function.Injective (uncertaintyFeatureVec D hD V) := by
  intro p₁ p₂ h
  have hI_ne : ((I - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hJ_ne : ((J - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  simp only [uncertaintyFeatureVec_coord_zero, uncertaintyFeatureVec_coord_one] at h0 h1
  have h0' : (p₁.1 : ℕ) = (p₂.1 : ℕ) := Nat.cast_injective ((div_left_inj₀ hI_ne).mp h0)
  have h1' : (p₁.2 : ℕ) = (p₂.2 : ℕ) := Nat.cast_injective ((div_left_inj₀ hJ_ne).mp h1)
  exact Prod.ext (Fin.ext h0') (Fin.ext h1')

/-- **Lloyd one-step WCSS descent with arbitrary normalization domain**: for $I, J \ge 2$,
partitioning the unobserved candidate pixels $D \subseteq \mathrm{Fin}\, I \times \mathrm{Fin}\, J$
into $Q$ clusters via nearest-center Voronoi assignment followed by empirical centroid updates
monotonically decreases `ProbabilityTheory.partitionWCSS` when normalizing $\tilde{v}_{ij}$ over
any nonempty reference pixel set $D_{\mathrm{norm}}$. -/
theorem uncertaintyFeature_lloydStep_wcss_le_of_normDomain {I J Q : ℕ}
    (hI : 2 ≤ I) (hJ : 2 ≤ J)
    (D_norm D : Finset (Fin I × Fin J)) (hDnorm : D_norm.Nonempty) (V : Fin I × Fin J → ℝ)
    {K : Fin Q → Finset (Fin I × Fin J)}
    (hK : IsClusterPartition D (Finset.univ : Finset (Fin Q)) K)
    (assign : Fin I × Fin J → Fin Q)
    (μ : Fin Q → EuclideanSpace ℝ (Fin 3))
    (hvor : ∀ p ∈ D, ∀ k : Fin Q,
      ‖uncertaintyFeatureVec D_norm hDnorm V p - μ (assign p)‖ ≤
        ‖uncertaintyFeatureVec D_norm hDnorm V p - μ k‖) :
    partitionWCSS (Finset.univ : Finset (Fin Q)) (voronoiCluster D assign)
        (uncertaintyFeatureVec D_norm hDnorm V)
        (fun k ↦ (voronoiCluster D assign k).centroid ℝ
          (uncertaintyFeatureVec D_norm hDnorm V)) ≤
      partitionWCSS (Finset.univ : Finset (Fin Q)) K
        (uncertaintyFeatureVec D_norm hDnorm V) μ := by
  classical
  let e : (Fin I × Fin J) ↪ EuclideanSpace ℝ (Fin 3) :=
    ⟨uncertaintyFeatureVec D_norm hDnorm V, uncertaintyFeatureVec_injective hI hJ D_norm hDnorm V⟩
  let K_feat : Fin Q → Finset (EuclideanSpace ℝ (Fin 3)) := fun k ↦ (K k).map e
  have hK_feat : IsClusterPartition (D.map e) Finset.univ K_feat := by
    rw [isClusterPartition_iff]
    refine ⟨?_, fun k₁ _ k₂ _ hne ↦ ?_⟩
    · ext v
      simp only [K_feat, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun ⟨k, p, hp, hv⟩ ↦ ⟨p, hK.subset (Finset.mem_univ k) hp, hv⟩,
        fun ⟨p, hp, hv⟩ ↦ let ⟨k, _, hpk⟩ := hK.exists_mem_of_mem hp; ⟨k, p, hpk, hv⟩⟩
    · dsimp only [Function.onFun, K_feat]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_map.mp hv₁
      obtain ⟨p₂, hp₂, hp_eq⟩ := Finset.mem_map.mp hv₂
      obtain rfl : p₂ = p₁ := e.injective hp_eq
      exact Finset.disjoint_left.mp
        (hK.disjoint (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne) hp₁ hp₂
  let p₀ : Fin I × Fin J := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let assign_feat : EuclideanSpace ℝ (Fin 3) → Fin Q :=
    fun v ↦ if hv : ∃ p, e p = v then assign hv.choose else assign p₀
  have hassign_eq : ∀ p, assign_feat (e p) = assign p := fun p ↦ by
    dsimp only [assign_feat]
    split_ifs with hv
    · rw [e.injective hv.choose_spec]
    · exact absurd ⟨p, rfl⟩ hv
  have hvor_feat : ∀ v ∈ D.map e, ∀ k ∈ (Finset.univ : Finset (Fin Q)),
      ‖id v - μ (assign_feat v)‖ ≤ ‖id v - μ k‖ := by
    intro v hv k _
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hv
    rw [id_eq, hassign_eq]
    exact hvor p hp k
  have hdescent := partitionWCSS_lloydStep_le hK_feat (fun _ _ ↦ Finset.mem_univ _) id μ hvor_feat
  have hvor_eq : ∀ k, voronoiCluster (D.map e) assign_feat k =
    (voronoiCluster D assign k).map e := by
    intro k
    ext v
    simp only [mem_voronoiCluster_iff, Finset.mem_map]
    exact ⟨fun ⟨⟨p, hp, hv⟩, ha⟩ ↦ ⟨p, ⟨hp, (hassign_eq p).symm.trans (hv ▸ ha)⟩, hv⟩,
      fun ⟨p, ⟨hp, ha⟩, hv⟩ ↦ ⟨⟨p, hp, hv⟩, hv ▸ (hassign_eq p).trans ha⟩⟩
  have hWCSS_map : ∀ S : Finset (Fin I × Fin J), ∀ c,
      clusterWCSS (S.map e) id c = clusterWCSS S e c := fun S c ↦ by
    simp only [clusterWCSS_apply, Finset.sum_map, id_eq]
  have hLHS : partitionWCSS Finset.univ (voronoiCluster (D.map e) assign_feat) id
      (fun k ↦ (voronoiCluster (D.map e) assign_feat k).centroid ℝ id) =
      partitionWCSS Finset.univ (voronoiCluster D assign) (uncertaintyFeatureVec D_norm hDnorm V)
        (fun k ↦ (voronoiCluster D assign k).centroid ℝ
          (uncertaintyFeatureVec D_norm hDnorm V)) := by
    simp only [partitionWCSS_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hvor_eq k, Finset.centroid_map ℝ (voronoiCluster D assign k) e id, hWCSS_map]
    rfl
  have hRHS : partitionWCSS Finset.univ K_feat id μ =
      partitionWCSS Finset.univ K (uncertaintyFeatureVec D_norm hDnorm V) μ := by
    simp only [partitionWCSS_apply, K_feat]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hWCSS_map]
    rfl
  simpa only [hLHS, hRHS] using hdescent

/-- **Lloyd one-step WCSS descent on the 3D spatial-uncertainty feature set $\mathcal{D}$**: for
$I, J \ge 2$, partitioning the unobserved candidate pixels $D \subseteq \mathrm{Fin}\, I \times
\mathrm{Fin}\, J$ into $Q$ clusters via nearest-center Voronoi assignment followed by empirical
centroid updates in feature space monotonically decreases `ProbabilityTheory.partitionWCSS`. -/
theorem uncertaintyFeature_lloydStep_wcss_le {I J Q : ℕ}
    (hI : 2 ≤ I) (hJ : 2 ≤ J)
    (D : Finset (Fin I × Fin J)) (hD : D.Nonempty) (V : Fin I × Fin J → ℝ)
    {K : Fin Q → Finset (Fin I × Fin J)}
    (hK : IsClusterPartition D (Finset.univ : Finset (Fin Q)) K)
    (assign : Fin I × Fin J → Fin Q)
    (μ : Fin Q → EuclideanSpace ℝ (Fin 3))
    (hvor : ∀ p ∈ D, ∀ k : Fin Q,
      ‖uncertaintyFeatureVec D hD V p - μ (assign p)‖ ≤
        ‖uncertaintyFeatureVec D hD V p - μ k‖) :
    partitionWCSS (Finset.univ : Finset (Fin Q)) (voronoiCluster D assign)
        (uncertaintyFeatureVec D hD V)
        (fun k ↦ (voronoiCluster D assign k).centroid ℝ (uncertaintyFeatureVec D hD V)) ≤
      partitionWCSS (Finset.univ : Finset (Fin Q)) K (uncertaintyFeatureVec D hD V) μ :=
  uncertaintyFeature_lloydStep_wcss_le_of_normDomain hI hJ D D hD V hK assign μ hvor

/-- Predicate asserting that $q \in \mathcal{C}_k$ maximizes $\mathbf{V}$ on $\mathcal{C}_k$. -/
def IsClusterMaxUncertainty (V : α → ℝ) (Ck : Finset α) (q : α) : Prop :=
  q ∈ Ck ∧ ∀ p ∈ Ck, V p ≤ V q
/-- Definitional unfolding of `IsClusterMaxUncertainty`. -/
lemma isClusterMaxUncertainty_def (V : α → ℝ) (Ck : Finset α) (q : α) :
    IsClusterMaxUncertainty V Ck q = (q ∈ Ck ∧ ∀ p ∈ Ck, V p ≤ V q) := by rfl
/-- Characterization of `IsClusterMaxUncertainty`. -/
@[simp, grind =]
lemma isClusterMaxUncertainty_iff (V : α → ℝ) (Ck : Finset α) (q : α) :
    IsClusterMaxUncertainty V Ck q ↔ q ∈ Ck ∧ ∀ p ∈ Ck, V p ≤ V q := by rfl
/-- Every cluster maximum representative belongs to the cluster. -/
lemma IsClusterMaxUncertainty.mem {V : α → ℝ} {Ck : Finset α} {q : α}
    (h : IsClusterMaxUncertainty V Ck q) : q ∈ Ck := h.1
/-- Every cluster maximum representative dominates the uncertainty of all cluster pixels. -/
lemma IsClusterMaxUncertainty.le {V : α → ℝ} {Ck : Finset α} {q : α}
    (h : IsClusterMaxUncertainty V Ck q) {p : α} (hp : p ∈ Ck) : V p ≤ V q := h.2 p hp

/-- The uncertainty at any `IsClusterMaxUncertainty` representative equals `Ck.sup' hCk V`. -/
theorem IsClusterMaxUncertainty.eq_sup' {V : α → ℝ} {Ck : Finset α} {q : α}
    (h : IsClusterMaxUncertainty V Ck q) (hCk : Ck.Nonempty) : V q = Ck.sup' hCk V :=
  le_antisymm (Finset.le_sup' V h.mem) ((Finset.sup'_le_iff hCk V).mpr h.2)

/-- Every nonempty cluster $\mathcal{C}_k$ admits a maximum-uncertainty representative. -/
theorem exists_isClusterMaxUncertainty (V : α → ℝ) (Ck : Finset α) (hCk : Ck.Nonempty) :
    ∃ q, IsClusterMaxUncertainty V Ck q := by
  obtain ⟨q, hq, hmax⟩ := Ck.exists_max_image V hCk; exact ⟨q, hq, hmax⟩

/-- Canonical selector $\mathbf{q}_k = \arg\max_{p \in \mathcal{C}_k} \mathbf{V}(p)$. -/
noncomputable def selectClusterMax (V : α → ℝ) (Ck : Finset α) (hCk : Ck.Nonempty) : α :=
  (exists_isClusterMaxUncertainty V Ck hCk).choose
/-- Definitional unfolding of `selectClusterMax`. -/
lemma selectClusterMax_def (V : α → ℝ) (Ck : Finset α) (hCk : Ck.Nonempty) :
    selectClusterMax V Ck hCk = (exists_isClusterMaxUncertainty V Ck hCk).choose := by rfl
/-- `selectClusterMax V Ck hCk` satisfies `IsClusterMaxUncertainty V Ck`. -/
theorem isClusterMaxUncertainty_selectClusterMax (V : α → ℝ) (Ck : Finset α) (hCk : Ck.Nonempty) :
    IsClusterMaxUncertainty V Ck (selectClusterMax V Ck hCk) :=
  (exists_isClusterMaxUncertainty V Ck hCk).choose_spec
/-- The selected representative $\mathbf{q}_k$ belongs to cluster $\mathcal{C}_k$. -/
@[simp]
theorem selectClusterMax_mem (V : α → ℝ) (Ck : Finset α) (hCk : Ck.Nonempty) :
    selectClusterMax V Ck hCk ∈ Ck :=
  (isClusterMaxUncertainty_selectClusterMax V Ck hCk).1
/-- For every pixel $p \in \mathcal{C}_k$, $\mathbf{V}(p) \le \mathbf{V}(\mathbf{q}_k)$. -/
theorem le_uncertainty_selectClusterMax (V : α → ℝ) (Ck : Finset α) (hCk : Ck.Nonempty)
    {p : α} (hp : p ∈ Ck) : V p ≤ V (selectClusterMax V Ck hCk) :=
  (isClusterMaxUncertainty_selectClusterMax V Ck hCk).2 p hp
/-- The uncertainty at $\mathbf{q}_k$ equals $\max_{p \in \mathcal{C}_k} \mathbf{V}(p)$. -/
theorem uncertainty_selectClusterMax_eq_sup' (V : α → ℝ) (Ck : Finset α) (hCk : Ck.Nonempty) :
    V (selectClusterMax V Ck hCk) = Ck.sup' hCk V :=
  (isClusterMaxUncertainty_selectClusterMax V Ck hCk).eq_sup' hCk

/-- The cluster-average uncertainty is bounded above by $\mathbf{V}(\mathbf{q}_k)$. -/
theorem cluster_average_uncertainty_le_selectClusterMax (V : α → ℝ) (Ck : Finset α)
    (hCk : Ck.Nonempty) :
    (∑ p ∈ Ck, V p) / (Ck.card : ℝ) ≤ V (selectClusterMax V Ck hCk) := by
  have hpos : (0 : ℝ) < (Ck.card : ℝ) := Nat.cast_pos.mpr hCk.card_pos
  rw [div_le_iff₀ hpos]
  calc ∑ p ∈ Ck, V p
      ≤ ∑ _p ∈ Ck, V (selectClusterMax V Ck hCk) :=
        Finset.sum_le_sum fun p hp ↦ le_uncertainty_selectClusterMax V Ck hCk hp
    _ = V (selectClusterMax V Ck hCk) * (Ck.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Set of currently unobserved pixels $\mathcal{U} = \Omega \setminus S_{\mathrm{obs}}$. -/
def unobsPixels [Fintype α] [DecidableEq α] (S_obs : Finset α) : Finset α :=
  Finset.univ \ S_obs
/-- Definitional unfolding of `unobsPixels`. -/
lemma unobsPixels_def [Fintype α] [DecidableEq α] (S_obs : Finset α) :
    unobsPixels S_obs = Finset.univ \ S_obs := by rfl
/-- Evaluation of `unobsPixels`. -/
@[simp, grind =]
lemma unobsPixels_apply [Fintype α] [DecidableEq α] (S_obs : Finset α) :
    unobsPixels S_obs = Finset.univ \ S_obs := by rfl
/-- Membership characterization for `unobsPixels`. -/
@[grind =]
lemma mem_unobsPixels_iff [Fintype α] [DecidableEq α] (S_obs : Finset α) (p : α) :
    p ∈ unobsPixels S_obs ↔ p ∉ S_obs := by simp [unobsPixels_apply]
/-- `S_obs` and `unobsPixels S_obs` are disjoint. -/
theorem disjoint_unobsPixels [Fintype α] [DecidableEq α] (S_obs : Finset α) :
    Disjoint S_obs (unobsPixels S_obs) := Finset.disjoint_sdiff
/-- Cardinality of `unobsPixels S_obs`. -/
theorem card_unobsPixels [Fintype α] [DecidableEq α] (S_obs : Finset α) :
    (unobsPixels S_obs).card = Fintype.card α - S_obs.card := by
  rw [unobsPixels_apply, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- Active sampling batch $\mathcal{Q} = \{\mathbf{q}_1, \dots, \mathbf{q}_Q\}$ from $Q$ clusters.
-/
noncomputable def activeSelectedBatch [DecidableEq α] {Q : ℕ} (V : α → ℝ)
    (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) : Finset α :=
  Finset.univ.image fun k : Fin Q ↦ selectClusterMax V (C k) (hC k)
/-- Definitional unfolding of `activeSelectedBatch`. -/
lemma activeSelectedBatch_def [DecidableEq α] {Q : ℕ} (V : α → ℝ)
    (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    activeSelectedBatch V C hC =
      Finset.univ.image (fun k : Fin Q ↦ selectClusterMax V (C k) (hC k)) := by rfl
/-- Evaluation of `activeSelectedBatch`. -/
@[simp, grind =]
lemma activeSelectedBatch_apply [DecidableEq α] {Q : ℕ} (V : α → ℝ)
    (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    activeSelectedBatch V C hC =
      Finset.univ.image (fun k : Fin Q ↦ selectClusterMax V (C k) (hC k)) := by rfl
/-- Membership characterization for `activeSelectedBatch`. -/
@[grind =]
lemma mem_activeSelectedBatch_iff [DecidableEq α] {Q : ℕ} (V : α → ℝ)
    (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) (p : α) :
    p ∈ activeSelectedBatch V C hC ↔ ∃ k : Fin Q, selectClusterMax V (C k) (hC k) = p := by
  simp [activeSelectedBatch_apply]
/-- Every cluster representative $\mathbf{q}_k$ belongs to `activeSelectedBatch V C hC`. -/
theorem selectClusterMax_mem_activeSelectedBatch [DecidableEq α] {Q : ℕ} (V : α → ℝ)
    (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) (k : Fin Q) :
    selectClusterMax V (C k) (hC k) ∈ activeSelectedBatch V C hC :=
  Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-- Updated observed pixel set $S_{\mathrm{obs}}' = S_{\mathrm{obs}} \cup \mathcal{Q}$. -/
noncomputable def updateObservedSet [DecidableEq α] {Q : ℕ} (S_obs : Finset α)
    (V : α → ℝ) (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) : Finset α :=
  S_obs ∪ activeSelectedBatch V C hC
/-- Definitional unfolding of `updateObservedSet`. -/
lemma updateObservedSet_def [DecidableEq α] {Q : ℕ} (S_obs : Finset α)
    (V : α → ℝ) (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    updateObservedSet S_obs V C hC = S_obs ∪ activeSelectedBatch V C hC := by rfl
/-- Evaluation of `updateObservedSet`. -/
@[simp, grind =]
lemma updateObservedSet_apply [DecidableEq α] {Q : ℕ} (S_obs : Finset α)
    (V : α → ℝ) (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    updateObservedSet S_obs V C hC = S_obs ∪ activeSelectedBatch V C hC := by rfl
/-- Monotonicity of `updateObservedSet`: $S_{\mathrm{obs}} \subseteq S_{\mathrm{obs}} \cup
\mathcal{Q}$. -/
theorem subset_updateObservedSet [DecidableEq α] {Q : ℕ} (S_obs : Finset α)
    (V : α → ℝ) (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    S_obs ⊆ updateObservedSet S_obs V C hC := Finset.subset_union_left
/-- The active batch $\mathcal{Q}$ is contained in `updateObservedSet`. -/
theorem activeSelectedBatch_subset_updateObservedSet [DecidableEq α] {Q : ℕ} (S_obs : Finset α)
    (V : α → ℝ) (C : Fin Q → Finset α) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    activeSelectedBatch V C hC ⊆ updateObservedSet S_obs V C hC := Finset.subset_union_right

/-- **Spatial diversity guarantee**: representatives $k \mapsto \mathbf{q}_k$ of a cluster
partition are pairwise distinct (injective). -/
theorem selectClusterMax_injective_of_isClusterPartition [DecidableEq α] {Q : ℕ}
    {D : Finset α} {C : Fin Q → Finset α}
    (hPart : IsClusterPartition D (Finset.univ : Finset (Fin Q)) C)
    (V : α → ℝ) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    Function.Injective (fun k : Fin Q ↦ selectClusterMax V (C k) (hC k)) := by
  intro k₁ k₂ hq; dsimp only at hq; by_contra hne
  have hdisj := hPart.disjoint (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne
  have hmem₁ := selectClusterMax_mem V (C k₁) (hC k₁)
  have hmem₂ : selectClusterMax V (C k₁) (hC k₁) ∈ C k₂ :=
    hq ▸ selectClusterMax_mem V (C k₂) (hC k₂)
  exact Finset.disjoint_left.mp hdisj hmem₁ hmem₂

/-- Distinct clusters $k_1 \ne k_2$ yield distinct selected points $\mathbf{q}_{k_1} \ne
\mathbf{q}_{k_2}$. -/
theorem selectClusterMax_ne_of_isClusterPartition [DecidableEq α] {Q : ℕ}
    {D : Finset α} {C : Fin Q → Finset α}
    (hPart : IsClusterPartition D (Finset.univ : Finset (Fin Q)) C)
    (V : α → ℝ) (hC : ∀ k : Fin Q, (C k).Nonempty) {k₁ k₂ : Fin Q} (hne : k₁ ≠ k₂) :
    selectClusterMax V (C k₁) (hC k₁) ≠ selectClusterMax V (C k₂) (hC k₂) :=
  (selectClusterMax_injective_of_isClusterPartition hPart V hC).ne hne

/-- **Exact batch cardinality guarantee**: any partition into $Q$ nonempty clusters yields
$|\mathcal{Q}| = Q$ distinct measurement locations. -/
theorem card_activeSelectedBatch_eq [DecidableEq α] {Q : ℕ}
    {D : Finset α} {C : Fin Q → Finset α}
    (hPart : IsClusterPartition D (Finset.univ : Finset (Fin Q)) C)
    (V : α → ℝ) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    (activeSelectedBatch V C hC).card = Q := by
  rw [activeSelectedBatch_apply, Finset.card_image_of_injective _
    (selectClusterMax_injective_of_isClusterPartition hPart V hC), Finset.card_univ,
      Fintype.card_fin]

/-- Every point in `activeSelectedBatch V C hC` belongs to $D$. -/
theorem activeSelectedBatch_subset_of_isClusterPartition [DecidableEq α] {Q : ℕ}
    {D : Finset α} {C : Fin Q → Finset α}
    (hPart : IsClusterPartition D (Finset.univ : Finset (Fin Q)) C)
    (V : α → ℝ) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    activeSelectedBatch V C hC ⊆ D := by
  intro p hp; rw [mem_activeSelectedBatch_iff] at hp; rcases hp with ⟨k, rfl⟩
  exact hPart.subset (Finset.mem_univ k) (selectClusterMax_mem V (C k) (hC k))

/-- **Per-cluster coverage vs. naive top-$Q$ clumping**: `activeSelectedBatch` hits each cluster
$\mathcal{C}_k$ at the singleton $\{\mathbf{q}_k\}$, whereas if $\mathcal{C}_{k_0}$ holds $Q$
pixels strictly exceeding $D \setminus \mathcal{C}_{k_0}$, any naive top-$Q$ set $B \subseteq D$
collapses into $\mathcal{C}_{k_0}$ and leaves every $k \ne k_0$ unsampled. -/
theorem activeSelectedBatch_inter_cluster_and_naiveTop_clumping [DecidableEq α] {Q : ℕ}
    {D : Finset α} {C : Fin Q → Finset α}
    (hPart : IsClusterPartition D (Finset.univ : Finset (Fin Q)) C)
    (V : α → ℝ) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    (∀ k : Fin Q, activeSelectedBatch V C hC ∩ C k = {selectClusterMax V (C k) (hC k)}) ∧
    (∀ (k₀ : Fin Q) (H₀ B : Finset α),
      H₀ ⊆ C k₀ → H₀.card = Q → (∀ h ∈ H₀, ∀ q ∈ D \ C k₀, V q < V h) →
      B ⊆ D → B.card = Q → (∀ b ∈ B, ∀ r ∈ D \ B, V r ≤ V b) →
      B ⊆ C k₀ ∧ ∀ k : Fin Q, k ≠ k₀ → Disjoint B (C k)) := by
  refine ⟨fun k ↦ ?_, fun k₀ H₀ B hH₀_sub hH₀_card hH₀_gt hB_sub hB_card hB_top ↦ ?_⟩
  · ext p; simp only [Finset.mem_inter, mem_activeSelectedBatch_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k', rfl⟩, hp⟩; by_contra hne
      have hk_ne : k' ≠ k := fun hk ↦ hne (by subst hk; rfl)
      exact Finset.disjoint_left.mp (hPart.disjoint (Finset.mem_univ k') (Finset.mem_univ k) hk_ne)
        (selectClusterMax_mem V (C k') (hC k')) hp
    · rintro rfl; exact ⟨⟨k, rfl⟩, selectClusterMax_mem V (C k) (hC k)⟩
  · have hB_in_Ck₀ : B ⊆ C k₀ := by
      intro b hb; by_contra hb_not
      have hb_diff : b ∈ D \ C k₀ := Finset.mem_sdiff.mpr ⟨hB_sub hb, hb_not⟩
      have hH₀_D : H₀ ⊆ D := hH₀_sub.trans (hPart.subset (Finset.mem_univ k₀))
      have hnot_sub : ¬ H₀ ⊆ B := fun hsub ↦
        hb_not (hH₀_sub ((Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ hb))
      obtain ⟨h, hhH₀, hh_notB⟩ := Finset.not_subset.mp hnot_sub
      exact not_lt_of_ge (hB_top b hb h (Finset.mem_sdiff.mpr ⟨hH₀_D hhH₀, hh_notB⟩))
        (hH₀_gt h hhH₀ b hb_diff)
    exact ⟨hB_in_Ck₀, fun k hk ↦
      (hPart.disjoint (Finset.mem_univ k₀) (Finset.mem_univ k) hk.symm).mono_left hB_in_Ck₀⟩

/-- **Zero observation-redundancy guarantee**: when `unobsPixels S_obs` is partitioned into $Q$
nonempty clusters, `activeSelectedBatch` is disjoint from $S_{\mathrm{obs}}$. -/
theorem disjoint_activeSelectedBatch_of_isClusterPartition [Fintype α] [DecidableEq α] {Q : ℕ}
    {S_obs : Finset α} {C : Fin Q → Finset α}
    (hPart : IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin Q)) C)
    (V : α → ℝ) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    Disjoint S_obs (activeSelectedBatch V C hC) :=
  (disjoint_unobsPixels S_obs).mono_right
    (activeSelectedBatch_subset_of_isClusterPartition hPart V hC)

/-- **Exact sensing budget expansion**: $|S_{\mathrm{obs}} \cup \mathcal{Q}| = |S_{\mathrm{obs}}|
+ Q$. -/
theorem card_updateObservedSet_eq [Fintype α] [DecidableEq α] {Q : ℕ}
    {S_obs : Finset α} {C : Fin Q → Finset α}
    (hPart : IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin Q)) C)
    (V : α → ℝ) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    (updateObservedSet S_obs V C hC).card = S_obs.card + Q := by
  rw [updateObservedSet_apply, Finset.card_union_of_disjoint
    (disjoint_activeSelectedBatch_of_isClusterPartition hPart V hC),
    card_activeSelectedBatch_eq hPart V hC]
/-- Adding the active sampling batch reduces the unobserved pixel count by exactly $Q$. -/
theorem card_unobsPixels_updateObservedSet_eq [Fintype α] [DecidableEq α] {Q : ℕ}
    {S_obs : Finset α} {C : Fin Q → Finset α}
    (hPart : IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin Q)) C)
    (V : α → ℝ) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    (unobsPixels (updateObservedSet S_obs V C hC)).card = (unobsPixels S_obs).card - Q := by
  rw [card_unobsPixels, card_unobsPixels, card_updateObservedSet_eq hPart V hC, Nat.sub_sub]
end ActiveSampling

/-! ### Section V: Collaborative Electromagnetic Field Model, PSNR, and IDW Baseline -/

section CollaborativeEMAndMetrics
variable {ι₁ ι₂ α : Type*}

/-- Collaborative electromagnetic field map $E = \sum_{r=1}^{R} S_r \odot \mathcal{F}(C_r) + N$
over a 2D spatial grid $\iota_1 \times \iota_2$. -/
def emFieldMap (R : ℕ) (S : Fin R → Matrix ι₁ ι₂ ℝ) (F_C : Fin R → Matrix ι₁ ι₂ ℝ)
    (N : Matrix ι₁ ι₂ ℝ) : Matrix ι₁ ι₂ ℝ :=
  (∑ r : Fin R, Matrix.hadamard (S r) (F_C r)) + N
/-- Definitional unfolding of `emFieldMap`. -/
lemma emFieldMap_def (R : ℕ) (S : Fin R → Matrix ι₁ ι₂ ℝ) (F_C : Fin R → Matrix ι₁ ι₂ ℝ)
    (N : Matrix ι₁ ι₂ ℝ) :
    emFieldMap R S F_C N = (∑ r : Fin R, Matrix.hadamard (S r) (F_C r)) + N := by rfl
/-- Entrywise evaluation of `emFieldMap`:
$E(i, j) = \sum_{r=1}^{R} S_r(i, j)\, \mathcal{F}(C_r)(i, j) + N(i, j)$. -/
@[simp, grind =]
lemma emFieldMap_apply (R : ℕ) (S : Fin R → Matrix ι₁ ι₂ ℝ) (F_C : Fin R → Matrix ι₁ ι₂ ℝ)
    (N : Matrix ι₁ ι₂ ℝ) (i : ι₁) (j : ι₂) :
    emFieldMap R S F_C N i j = (∑ r : Fin R, S r i j * F_C r i j) + N i j := by
  simp [emFieldMap_def, Matrix.sum_apply, Matrix.hadamard_apply]
/-- Noise-free specialization ($N = 0$) of `emFieldMap`. -/
@[simp]
theorem emFieldMap_zero_noise (R : ℕ) (S : Fin R → Matrix ι₁ ι₂ ℝ)
    (F_C : Fin R → Matrix ι₁ ι₂ ℝ) :
    emFieldMap R S F_C 0 = ∑ r : Fin R, Matrix.hadamard (S r) (F_C r) := add_zero _
/-- Zero-transmitter baseline ($R = 0$) of `emFieldMap`. -/
@[simp]
theorem emFieldMap_zero_sources (S : Fin 0 → Matrix ι₁ ι₂ ℝ) (F_C : Fin 0 → Matrix ι₁ ι₂ ℝ)
    (N : Matrix ι₁ ι₂ ℝ) : emFieldMap 0 S F_C N = N := by simp [emFieldMap_def]
/-- Entrywise nonnegativity of `emFieldMap` when $S_r, \mathcal{F}(C_r), N \ge 0$. -/
theorem emFieldMap_nonneg (R : ℕ) (S : Fin R → Matrix ι₁ ι₂ ℝ) (F_C : Fin R → Matrix ι₁ ι₂ ℝ)
    (N : Matrix ι₁ ι₂ ℝ) (i : ι₁) (j : ι₂)
    (hS : ∀ r : Fin R, 0 ≤ S r i j) (hFC : ∀ r : Fin R, 0 ≤ F_C r i j) (hN : 0 ≤ N i j) :
    0 ≤ emFieldMap R S F_C N i j := by
  rw [emFieldMap_apply]; exact add_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hS r) (hFC r)) hN
/-- Source-superposition recursion for `emFieldMap`. -/
theorem emFieldMap_succ (R : ℕ) (S : Fin (R + 1) → Matrix ι₁ ι₂ ℝ)
    (F_C : Fin (R + 1) → Matrix ι₁ ι₂ ℝ) (N : Matrix ι₁ ι₂ ℝ) :
    emFieldMap (R + 1) S F_C N =
      emFieldMap R (fun r ↦ S r.castSucc) (fun r ↦ F_C r.castSucc) N +
        Matrix.hadamard (S (Fin.last R)) (F_C (Fin.last R)) := by
  simp only [emFieldMap_def, Fin.sum_univ_castSucc]; abel

/-- Peak Signal-to-Noise Ratio $\mathrm{PSNR}(\mathrm{maxVal}, \mathrm{mse}) =
10 \log_{10}(\mathrm{maxVal}^2 / \mathrm{mse})$. -/
noncomputable def psnr (maxVal mse : ℝ) : ℝ := 10 * Real.logb 10 (maxVal ^ 2 / mse)
/-- Definitional unfolding of `psnr`. -/
lemma psnr_def (maxVal mse : ℝ) :
    psnr maxVal mse = 10 * Real.logb 10 (maxVal ^ 2 / mse) := by rfl
/-- Evaluation of `psnr`. -/
@[simp, grind =]
lemma psnr_apply (maxVal mse : ℝ) :
    psnr maxVal mse = 10 * Real.logb 10 (maxVal ^ 2 / mse) := by rfl
/-- Logarithmic decomposition $\mathrm{PSNR}(\mathrm{maxVal}, \mathrm{mse}) =
20 \log_{10}(\mathrm{maxVal}) - 10 \log_{10}(\mathrm{mse})$. -/
theorem psnr_eq_sub_logb {maxVal mse : ℝ} (hmax : 0 < maxVal) (hmse : 0 < mse) :
    psnr maxVal mse = 20 * Real.logb 10 maxVal - 10 * Real.logb 10 mse := by
  have hsq : maxVal ^ 2 ≠ 0 := pow_ne_zero 2 hmax.ne'
  rw [psnr_apply, Real.logb_div hsq hmse.ne', sq, Real.logb_mul hmax.ne' hmax.ne']; ring

/-- **Strict antitonicity of PSNR in MSE** for $\mathrm{maxVal} > 0$ and
$0 < \mathrm{mse}_1 < \mathrm{mse}_2$. -/
theorem psnr_strictAntiOn_mse {maxVal mse₁ mse₂ : ℝ} (hmax : 0 < maxVal)
    (hmse₁ : 0 < mse₁) (hlt : mse₁ < mse₂) : psnr maxVal mse₂ < psnr maxVal mse₁ := by
  have hmse₂ : 0 < mse₂ := hmse₁.trans hlt
  have hdiv_pos : 0 < maxVal ^ 2 / mse₂ := div_pos (sq_pos_of_pos hmax) hmse₂
  have hdiv_lt : maxVal ^ 2 / mse₂ < maxVal ^ 2 / mse₁ :=
    div_lt_div_of_pos_left (sq_pos_of_pos hmax) hmse₁ hlt
  have hlog : Real.logb 10 (maxVal ^ 2 / mse₂) < Real.logb 10 (maxVal ^ 2 / mse₁) :=
    (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)) hdiv_pos
      (hdiv_pos.trans hdiv_lt) hdiv_lt
  rw [psnr_apply, psnr_apply]; linarith
/-- Non-strict antitonicity of `psnr` in `mse` on $(0, \infty)$. -/
theorem psnr_antiOn_mse {maxVal mse₁ mse₂ : ℝ} (hmax : 0 < maxVal)
    (hmse₁ : 0 < mse₁) (hle : mse₁ ≤ mse₂) : psnr maxVal mse₂ ≤ psnr maxVal mse₁ := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (psnr_strictAntiOn_mse hmax hmse₁ hlt).le
/-- Scale invariance of `psnr`: scaling `maxVal` by $c > 0$ and `mse` by $c^2$ preserves `psnr`. -/
theorem psnr_scale_invariance {c : ℝ} (hc : 0 < c) (maxVal mse : ℝ) :
    psnr (c * maxVal) (c ^ 2 * mse) = psnr maxVal mse := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  rw [psnr_apply, psnr_apply, mul_pow, mul_div_mul_left _ _ hc2]

/-- Inverse Distance Weighting (IDW) interpolation baseline
$\hat{y}_{\mathrm{IDW}}(p) = \frac{\sum_{q \in S_{\mathrm{obs}}} w(p, q)\, y(q)}
{\sum_{q \in S_{\mathrm{obs}}} w(p, q)}$. -/
noncomputable def idwInterpolate (S_obs : Finset α) (w : α → α → ℝ) (y : α → ℝ) (p : α) : ℝ :=
  (∑ q ∈ S_obs, w p q * y q) / ∑ q ∈ S_obs, w p q
/-- Definitional unfolding of `idwInterpolate`. -/
lemma idwInterpolate_def (S_obs : Finset α) (w : α → α → ℝ) (y : α → ℝ) (p : α) :
    idwInterpolate S_obs w y p = (∑ q ∈ S_obs, w p q * y q) / ∑ q ∈ S_obs, w p q := by rfl
/-- Pointwise evaluation of `idwInterpolate`. -/
@[simp, grind =]
lemma idwInterpolate_apply (S_obs : Finset α) (w : α → α → ℝ) (y : α → ℝ) (p : α) :
    idwInterpolate S_obs w y p = (∑ q ∈ S_obs, w p q * y q) / ∑ q ∈ S_obs, w p q := by rfl
/-- Constant-field reproduction of IDW interpolation when total weight is nonzero. -/
theorem idwInterpolate_const {S_obs : Finset α} {w : α → α → ℝ} {p : α}
    (hsum : ∑ q ∈ S_obs, w p q ≠ 0) (c : ℝ) :
    idwInterpolate S_obs w (fun _ ↦ c) p = c := by
  rw [idwInterpolate_apply, ← Finset.sum_mul, mul_div_cancel_left₀ c hsum]
/-- Upper smoothing bound for IDW interpolation under nonnegative weights and positive sum. -/
theorem idwInterpolate_le_sup'_of_pos {S_obs : Finset α} (hS : S_obs.Nonempty)
    {w : α → α → ℝ} {y : α → ℝ} {p : α}
    (hw : ∀ q ∈ S_obs, 0 ≤ w p q) (hsum : 0 < ∑ q ∈ S_obs, w p q) :
    idwInterpolate S_obs w y p ≤ S_obs.sup' hS y := by
  rw [idwInterpolate_apply, div_le_iff₀ hsum, mul_comm (S_obs.sup' hS y), Finset.sum_mul]
  exact Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' y hq) (hw q hq)
/-- Lower smoothing bound for IDW interpolation under nonnegative weights and positive sum. -/
theorem inf'_le_idwInterpolate_of_pos {S_obs : Finset α} (hS : S_obs.Nonempty)
    {w : α → α → ℝ} {y : α → ℝ} {p : α}
    (hw : ∀ q ∈ S_obs, 0 ≤ w p q) (hsum : 0 < ∑ q ∈ S_obs, w p q) :
    S_obs.inf' hS y ≤ idwInterpolate S_obs w y p := by
  rw [idwInterpolate_apply, le_div_iff₀ hsum, mul_comm (S_obs.inf' hS y), Finset.sum_mul]
  exact Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le y hq) (hw q hq)
/-- **Convex-hull smoothing bound for IDW interpolation**: the IDW estimate lies in
$[\min_{q \in S_{\mathrm{obs}}} y(q),\, \max_{q \in S_{\mathrm{obs}}} y(q)]$. -/
theorem idwInterpolate_mem_Icc_of_pos {S_obs : Finset α} (hS : S_obs.Nonempty)
    {w : α → α → ℝ} {y : α → ℝ} {p : α}
    (hw : ∀ q ∈ S_obs, 0 ≤ w p q) (hsum : 0 < ∑ q ∈ S_obs, w p q) :
    idwInterpolate S_obs w y p ∈ Set.Icc (S_obs.inf' hS y) (S_obs.sup' hS y) :=
  ⟨inf'_le_idwInterpolate_of_pos hS hw hsum, idwInterpolate_le_sup'_of_pos hS hw hsum⟩
end CollaborativeEMAndMetrics

/-! ### Non-Vacuity and Domain Witnesses on a 2D Spatial Grid -/

section Witnesses

/-- Concrete non-vacuity witness on a $2 \times 2$ grid ($\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$)
with $N = 2$ posterior ensemble realizations, $1$ initially observed pixel, and budget $Q = 2$:
1. The Bessel-corrected uncertainty map satisfies $\mathbf{V}(0, 1) = 8 > 0$, and normalized 3D
   features over unobserved pixels lie in $[0, 1]^3$ with positive third coordinate at $(0, 1)$;
2. The $K$-means partition into $Q = 2$ nonempty clusters selects $|\mathcal{Q}| = 2$ distinct new
   locations disjoint from $S_{\mathrm{obs}}$, increasing $|S_{\mathrm{obs}}|$ to $3$. -/
theorem exists_grid_activeSampling_batch_witness :
    ∃ (S_obs : Finset (Fin 2 × Fin 2)) (s : Fin 2 → Fin 2 × Fin 2 → ℝ)
      (C : Fin 2 → Finset (Fin 2 × Fin 2)) (hC : ∀ k : Fin 2, (C k).Nonempty)
      (hUnobs : (unobsPixels S_obs).Nonempty),
      IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin 2)) C ∧
      uncertaintyMap 2 s (0, 1) = 8 ∧
      0 < (uncertaintyFeatureVec (unobsPixels S_obs) hUnobs (uncertaintyMap 2 s) (0, 1)).ofLp 2 ∧
      (∀ p ∈ unobsPixels S_obs, ∀ k : Fin 3,
        (uncertaintyFeatureVec (unobsPixels S_obs) hUnobs (uncertaintyMap 2 s) p).ofLp k ∈
          Set.Icc 0 1) ∧
      (activeSelectedBatch (uncertaintyMap 2 s) C hC).card = 2 ∧
      Disjoint S_obs (activeSelectedBatch (uncertaintyMap 2 s) C hC) ∧
      (updateObservedSet S_obs (uncertaintyMap 2 s) C hC).card = 3 := by
  let S_obs : Finset (Fin 2 × Fin 2) := {(0, 0)}
  let s : Fin 2 → Fin 2 × Fin 2 → ℝ :=
    fun k p ↦ if k = 0 then 0 else if p = (0, 1) then 4 else 2
  let C : Fin 2 → Finset (Fin 2 × Fin 2) := ![{(0, 1), (1, 0)}, {(1, 1)}]
  have hC : ∀ k : Fin 2, (C k).Nonempty := fun k ↦ by fin_cases k <;> simp [C]
  have hUnobs : (unobsPixels S_obs).Nonempty := ⟨(0, 1), by rw [unobsPixels_apply]; decide⟩
  have hPart : IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin 2)) C := by
    rw [isClusterPartition_iff]
    refine ⟨by decide, fun k₁ _ k₂ _ hne ↦ ?_⟩
    fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide
  have hV_eq : uncertaintyMap 2 s (0, 1) = 8 := by
    rw [uncertaintyMap_apply, ensemblePosteriorMean_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [s]
  have hV_pos : 0 < uncertaintyMap 2 s (0, 1) := by linarith
  have hmax_pos : 0 < maxUncertaintyOn (unobsPixels S_obs) hUnobs (uncertaintyMap 2 s) :=
    hV_pos.trans_le (le_maxUncertaintyOn hUnobs _ (by rw [unobsPixels_apply]; decide))
  let feat := uncertaintyFeatureVec (unobsPixels S_obs) hUnobs (uncertaintyMap 2 s)
  have hfeat_pos : 0 < (feat (0, 1)).ofLp 2 := by
    rw [uncertaintyFeatureVec_coord_two, normalizedUncertaintyOn_apply]
    exact div_pos hV_pos hmax_pos
  have hfeat_Icc : ∀ p ∈ unobsPixels S_obs, ∀ k : Fin 3, (feat p).ofLp k ∈ Set.Icc 0 1 := by
    intro p hp k
    fin_cases k
    · exact uncertaintyFeatureVec_coord_zero_mem_Icc le_rfl _ hUnobs _ p
    · exact uncertaintyFeatureVec_coord_one_mem_Icc le_rfl _ hUnobs _ p
    · change normalizedUncertaintyOn (unobsPixels S_obs) hUnobs (uncertaintyMap 2 s) p ∈
        Set.Icc 0 1
      exact normalizedUncertaintyOn_mem_Icc hUnobs hmax_pos hp (uncertaintyMap_nonneg le_rfl s p)
  exact ⟨S_obs, s, C, hC, hUnobs, hPart, hV_eq, hfeat_pos, hfeat_Icc,
    card_activeSelectedBatch_eq hPart (uncertaintyMap 2 s) hC,
    disjoint_activeSelectedBatch_of_isClusterPartition hPart (uncertaintyMap 2 s) hC,
    by rw [card_updateObservedSet_eq hPart (uncertaintyMap 2 s) hC]; decide⟩
end Witnesses

end Papers.arxiv_2512_20108
