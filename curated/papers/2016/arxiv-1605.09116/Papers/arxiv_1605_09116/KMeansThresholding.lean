module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Contrast Stretching, 1D K-Means Midpoint Thresholding, and Segmentation Metric

Formalization under standard Lean axioms of Stage 2 linear contrast stretching, 1D $K$-means Lloyd
step descent, sorted cluster centroids, midpoint phase thresholding, 1D Voronoi optimality
equivalence, and the pixel-misclassification metric `SA` from Baoli Shi, Zhi-Feng Pang, and Jing Xu,
*Image segmentation based on the hybrid total variation model and the K-means clustering strategy*
(`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.argmaxFin`, `Papers.arxiv_1605_09116.argminFin`: canonical
  smallest-index tie-broken finite extremum selectors.
- `Papers.arxiv_1605_09116.imageMin`, `Papers.arxiv_1605_09116.imageMax`,
  `Papers.arxiv_1605_09116.contrastStretch`, `Papers.arxiv_1605_09116.contrastStretch_mem_Icc`,
  `Papers.arxiv_1605_09116.contrastStretch_affine`: Stage 2 linear contrast stretching to `[0, 1]`.
- `Papers.arxiv_1605_09116.nearestCenterAssign`, `Papers.arxiv_1605_09116.lloydStep_1d_wcss_le`,
  `Papers.arxiv_1605_09116.sortedCentroids`, `Papers.arxiv_1605_09116.kmeansThreshold`,
  `Papers.arxiv_1605_09116.monotone_kmeansThreshold`, `Papers.arxiv_1605_09116.phaseSet`,
  `Papers.arxiv_1605_09116.iUnion_phaseSet_eq`, `Papers.arxiv_1605_09116.thresholdSegment`,
  `Papers.arxiv_1605_09116.abs_sub_le_forall_iff_mem_threshold_interval`,
  `Papers.arxiv_1605_09116.thresholdSegment_eq_nearestCenterAssign`,
  `Papers.arxiv_1605_09116.exists_contrastStretch_uncovered_by_literal_rho_zero`: 1D $K$-means
  clustering and midpoint thresholding.
- `Papers.arxiv_1605_09116.segmentationSA`,
  `Papers.arxiv_1605_09116.segmentationSA_eq_one_sub_accuracy`,
  `Papers.arxiv_1605_09116.segmentationSA_eq_sum_of_isClusterPartition`: segmentation evaluation
  metric `SA`.

## Source correspondence

Anchored to `arXiv:1605.09116v1`:

- Section 3.3 (lines 508–516) and Algorithm 4.1 Step 3 (line 526): `contrastStretch`,
  `lloydStep_1d_wcss_le`, `sortedCentroids`, `kmeansThreshold`, `monotone_kmeansThreshold`,
  `phaseSet`, `iUnion_phaseSet_eq`, `thresholdSegment`,
  `abs_sub_le_forall_iff_mem_threshold_interval`, `thresholdSegment_eq_nearestCenterAssign`,
  `exists_contrastStretch_uncovered_by_literal_rho_zero`.
- Section 4.1 (lines 557–562): `segmentationSA`, `segmentationSA_eq_one_sub_accuracy`,
  `segmentationSA_eq_sum_of_isClusterPartition`.

## Formalization notes

- Section 3.3 (line 515 of `arXiv:1605.09116v1`): defines ordered $K$-cluster centers
  $\rho_1 \le \dots \le \rho_K$ and interior midpoints $\bar{\rho}_i = (\rho_i + \rho_{i+1})/2$,
  then writes "Denote $\rho_0 = 0$ and $\rho_K = 1$, then the $i$-th phase of $\bar{g}$ is given
  by $\{x : \bar{\rho}_{i-1} \le \bar{g} \le \bar{\rho}_i\}$." Setting $\rho_0 = 0$ gives
  $\bar{\rho}_0 = \rho_1 / 2 > 0$ when $\rho_1 > 0$, leaving $\bar{g}(x) = 0$ uncovered (and
  overwriting $\rho_K$ with $1$ conflicts with $\rho_K < 1$); the intended boundary thresholds are
  $\bar{\rho}_0 = 0$ and $\bar{\rho}_K = 1$ (`kmeansThreshold`, witnessed by
  `exists_contrastStretch_uncovered_by_literal_rho_zero`).
-/

public section

namespace Papers.arxiv_1605_09116

open Set ProbabilityTheory
open scoped BigOperators

section FiniteExtrema

/-- Smallest index in `Fin M` attaining the maximum of `v : Fin M → ℝ`. -/
noncomputable def argmaxFin {M : ℕ} [NeZero M] (v : Fin M → ℝ) : Fin M :=
  have hP : ∃ k : ℕ, ∃ hk : k < M, ∀ j : Fin M, v j ≤ v ⟨k, hk⟩ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    exact ⟨i.val, i.isLt, fun j ↦ hi j (Finset.mem_univ j)⟩
  ⟨@Nat.find (fun k ↦ ∃ hk : k < M, ∀ j : Fin M, v j ≤ v ⟨k, hk⟩) (Classical.decPred _) hP,
    (@Nat.find_spec (fun k ↦ ∃ hk : k < M, ∀ j : Fin M, v j ≤ v ⟨k, hk⟩)
      (Classical.decPred _) hP).1⟩

/-- Every component of `v` is at most `v (argmaxFin v)`. -/
theorem le_apply_argmaxFin {M : ℕ} [NeZero M] (v : Fin M → ℝ) (j : Fin M) :
    v j ≤ v (argmaxFin v) := by
  classical
  have hP : ∃ k : ℕ, ∃ hk : k < M, ∀ j : Fin M, v j ≤ v ⟨k, hk⟩ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    exact ⟨i.val, i.isLt, fun j ↦ hi j (Finset.mem_univ j)⟩
  exact (@Nat.find_spec (fun k ↦ ∃ hk : k < M, ∀ j : Fin M, v j ≤ v ⟨k, hk⟩)
    (Classical.decPred _) hP).2 j

/-- Strict tie-breaking for `argmaxFin`: any index strictly smaller than `argmaxFin v` has a
strictly smaller value. -/
theorem apply_lt_apply_argmaxFin_of_lt {M : ℕ} [NeZero M] (v : Fin M → ℝ) {j : Fin M}
    (hj : j < argmaxFin v) : v j < v (argmaxFin v) := by
  classical
  have hP : ∃ k : ℕ, ∃ hk : k < M, ∀ j : Fin M, v j ≤ v ⟨k, hk⟩ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    exact ⟨i.val, i.isLt, fun j ↦ hi j (Finset.mem_univ j)⟩
  have hmin := @Nat.find_min (fun k ↦ ∃ hk : k < M, ∀ j : Fin M, v j ≤ v ⟨k, hk⟩)
    (Classical.decPred _) hP j.val hj
  have hnot : ¬ ∀ k : Fin M, v k ≤ v j := fun h ↦ hmin ⟨j.isLt, h⟩
  push Not at hnot; obtain ⟨k, hk⟩ := hnot; exact hk.trans_le (le_apply_argmaxFin v k)

/-- Characterization of `argmaxFin v = i` via maximality and smallest-index tie-breaking. -/
theorem argmaxFin_eq_iff {M : ℕ} [NeZero M] (v : Fin M → ℝ) (i : Fin M) :
    argmaxFin v = i ↔ (∀ j : Fin M, v j ≤ v i) ∧ (∀ j : Fin M, j < i → v j < v i) := by
  refine ⟨by rintro rfl; exact ⟨le_apply_argmaxFin v, fun _ ↦ apply_lt_apply_argmaxFin_of_lt v⟩,
    fun ⟨hmax, htie⟩ ↦ ?_⟩
  rcases lt_trichotomy (argmaxFin v) i with hlt | heq | hgt
  · exact absurd (htie _ hlt) (not_lt.mpr (le_apply_argmaxFin v i))
  · exact heq
  · exact absurd (apply_lt_apply_argmaxFin_of_lt v hgt) (not_lt.mpr (hmax _))

/-- On any vector in `Fin M → ℝ` summing to `1`, `v (argmaxFin v) ≥ 1 / M`. -/
theorem inv_natCast_le_apply_argmaxFin {M : ℕ} [NeZero M] {v : Fin M → ℝ}
    (hsum : ∑ i : Fin M, v i = 1) : (1 : ℝ) / M ≤ v (argmaxFin v) := by
  have hle : ∑ i : Fin M, v i ≤ ∑ _i : Fin M, v (argmaxFin v) :=
    Finset.sum_le_sum fun i _ ↦ le_apply_argmaxFin v i
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
  rwa [div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos M))]

/-- Smallest index in `Fin M` attaining the minimum of `v : Fin M → ℝ`. -/
noncomputable def argminFin {M : ℕ} [NeZero M] (v : Fin M → ℝ) : Fin M :=
  argmaxFin (fun j ↦ - v j)

/-- `v (argminFin v)` is at most `v j` for every `j : Fin M`. -/
theorem apply_argminFin_le {M : ℕ} [NeZero M] (v : Fin M → ℝ) (j : Fin M) :
    v (argminFin v) ≤ v j :=
  neg_le_neg_iff.mp (le_apply_argmaxFin (fun k ↦ - v k) j)

/-- Strict tie-breaking for `argminFin`: any index strictly smaller than `argminFin v` has
strictly larger value. -/
theorem apply_argminFin_lt_of_lt {M : ℕ} [NeZero M] (v : Fin M → ℝ) {j : Fin M}
    (hj : j < argminFin v) : v (argminFin v) < v j :=
  neg_lt_neg_iff.mp (apply_lt_apply_argmaxFin_of_lt (fun k ↦ - v k) hj)

end FiniteExtrema

section ContrastStretching

/-- Minimum intensity `S.inf' hS g` of an image `g` over a nonempty finite pixel set `S`. -/
noncomputable def imageMin {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ) : ℝ :=
  S.inf' hS g

lemma imageMin_def {κ : Type*} (S : Finset κ) (hS : S.Nonempty) :
    imageMin S hS = fun g ↦ S.inf' hS g := by rfl

@[simp, grind =] lemma imageMin_apply {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ) :
    imageMin S hS g = S.inf' hS g := by rfl

/-- Maximum intensity `S.sup' hS g` of an image `g` over a nonempty finite pixel set `S`. -/
noncomputable def imageMax {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ) : ℝ :=
  S.sup' hS g

lemma imageMax_def {κ : Type*} (S : Finset κ) (hS : S.Nonempty) :
    imageMax S hS = fun g ↦ S.sup' hS g := by rfl

@[simp, grind =] lemma imageMax_apply {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ) :
    imageMax S hS g = S.sup' hS g := by rfl

/-- Stage 2 linear contrast stretching
`\bar{g}(x) = (g(x) - g_{\min}) / (g_{\max} - g_{\min})`. -/
noncomputable def contrastStretch {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ)
    (x : κ) : ℝ :=
  (g x - imageMin S hS g) / (imageMax S hS g - imageMin S hS g)

lemma contrastStretch_def {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ) :
    contrastStretch S hS g =
      fun x ↦ (g x - imageMin S hS g) / (imageMax S hS g - imageMin S hS g) := by rfl

@[simp, grind =] lemma contrastStretch_apply {κ : Type*} (S : Finset κ) (hS : S.Nonempty)
    (g : κ → ℝ) (x : κ) : contrastStretch S hS g x =
      (g x - imageMin S hS g) / (imageMax S hS g - imageMin S hS g) := by rfl

/-- Pointwise lower bound `imageMin S hS g ≤ g x` on `S`. -/
theorem imageMin_le {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ) {x : κ}
    (hx : x ∈ S) : imageMin S hS g ≤ g x := Finset.inf'_le g hx

/-- Pointwise upper bound `g x ≤ imageMax S hS g` on `S`. -/
theorem le_imageMax {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ) {x : κ}
    (hx : x ∈ S) : g x ≤ imageMax S hS g := Finset.le_sup' g hx

/-- Ordering `imageMin S hS g ≤ imageMax S hS g` on any nonempty `S`. -/
theorem imageMin_le_imageMax {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ) :
    imageMin S hS g ≤ imageMax S hS g :=
  let ⟨_, hx⟩ := hS; (imageMin_le S hS g hx).trans (le_imageMax S hS g hx)

/-- Strict non-constancy `imageMin < imageMax` iff `g` takes two distinct values on `S`. -/
theorem imageMin_lt_imageMax_iff {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ) :
    imageMin S hS g < imageMax S hS g ↔ ∃ x ∈ S, ∃ y ∈ S, g x ≠ g y := by
  constructor
  · intro hlt
    obtain ⟨x, hx, hxmin⟩ := Finset.exists_mem_eq_inf' hS g
    obtain ⟨y, hy, hymax⟩ := Finset.exists_mem_eq_sup' hS g
    exact ⟨x, hx, y, hy, by rw [← hxmin, ← hymax]; exact hlt.ne⟩
  · rintro ⟨x, hx, y, hy, hne⟩
    refine lt_of_le_of_ne (imageMin_le_imageMax S hS g) fun heq ↦ hne ?_
    linarith [imageMin_le S hS g hx, le_imageMax S hS g hx,
      imageMin_le S hS g hy, le_imageMax S hS g hy]

/-- For any non-constant image on `S`, `contrastStretch S hS g` maps `S` into `[0, 1]`. -/
theorem contrastStretch_mem_Icc {κ : Type*} {S : Finset κ} {hS : S.Nonempty} {g : κ → ℝ}
    (h_nonconst : imageMin S hS g < imageMax S hS g) {x : κ} (hx : x ∈ S) :
    contrastStretch S hS g x ∈ Icc 0 1 := by
  have hden : 0 < imageMax S hS g - imageMin S hS g := sub_pos.mpr h_nonconst
  rw [mem_Icc, contrastStretch_apply]
  exact ⟨div_nonneg (sub_nonneg.mpr (imageMin_le S hS g hx)) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right (le_imageMax S hS g hx) _)⟩

/-- Any image achieves `contrastStretch = 0` at a minimum pixel in `S`. -/
theorem exists_contrastStretch_eq_zero {κ : Type*} {S : Finset κ} {hS : S.Nonempty} {g : κ → ℝ} :
    ∃ x ∈ S, contrastStretch S hS g x = 0 := by
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_mem_eq_inf' hS g
  exact ⟨x, hx, by simp [contrastStretch_apply, ← hxmin]⟩

/-- A non-constant image achieves `contrastStretch = 1` at a maximum pixel in `S`. -/
theorem exists_contrastStretch_eq_one {κ : Type*} {S : Finset κ} {hS : S.Nonempty} {g : κ → ℝ}
    (h_nonconst : imageMin S hS g < imageMax S hS g) : ∃ x ∈ S, contrastStretch S hS g x = 1 := by
  obtain ⟨x, hx, hymax⟩ := Finset.exists_mem_eq_sup' hS g
  have hne : g x - imageMin S hS g ≠ 0 := by rw [← hymax]; exact (sub_pos.mpr h_nonconst).ne'
  exact ⟨x, hx, by rw [contrastStretch_apply, imageMax_apply, hymax, div_self hne]⟩

/-- After contrast stretching a non-constant image, `imageMin = 0`. -/
theorem imageMin_contrastStretch {κ : Type*} {S : Finset κ} {hS : S.Nonempty} {g : κ → ℝ}
    (h_nonconst : imageMin S hS g < imageMax S hS g) :
    imageMin S hS (contrastStretch S hS g) = 0 := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun x hx ↦ (contrastStretch_mem_Icc h_nonconst hx).1)
  obtain ⟨x, hx, hx0⟩ := exists_contrastStretch_eq_zero (S := S) (hS := hS) (g := g)
  exact hx0 ▸ imageMin_le S hS (contrastStretch S hS g) hx

/-- After contrast stretching a non-constant image, `imageMax = 1`. -/
theorem imageMax_contrastStretch {κ : Type*} {S : Finset κ} {hS : S.Nonempty} {g : κ → ℝ}
    (h_nonconst : imageMin S hS g < imageMax S hS g) :
    imageMax S hS (contrastStretch S hS g) = 1 := by
  refine le_antisymm (Finset.sup'_le _ _ fun x hx ↦ (contrastStretch_mem_Icc h_nonconst hx).2) ?_
  obtain ⟨x, hx, hx1⟩ := exists_contrastStretch_eq_one h_nonconst
  exact hx1 ▸ le_imageMax S hS (contrastStretch S hS g) hx

/-- Linear contrast stretching preserves pixel intensity order. -/
theorem contrastStretch_mono {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ)
    {x y : κ} (hxy : g x ≤ g y) : contrastStretch S hS g x ≤ contrastStretch S hS g y :=
  div_le_div_of_nonneg_right (sub_le_sub_right hxy _)
    (sub_nonneg.mpr (imageMin_le_imageMax S hS g))

/-- Linear contrast stretching is strictly order-preserving on non-constant images. -/
theorem contrastStretch_strictMono_iff {κ : Type*} {S : Finset κ} {hS : S.Nonempty} {g : κ → ℝ}
    (h_nonconst : imageMin S hS g < imageMax S hS g) (x y : κ) :
    contrastStretch S hS g x < contrastStretch S hS g y ↔ g x < g y := by
  simp only [contrastStretch_apply, div_lt_div_iff_of_pos_right (sub_pos.mpr h_nonconst),
    sub_lt_sub_iff_right]

/-- Positive affine-scale and shift invariance of `contrastStretch`. -/
theorem contrastStretch_affine {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (g : κ → ℝ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    contrastStretch S hS (fun x ↦ a * g x + b) = contrastStretch S hS g := by
  have hmin : imageMin S hS (fun x ↦ a * g x + b) = a * imageMin S hS g + b := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun x hx ↦
      by linarith [mul_le_mul_of_nonneg_left (imageMin_le S hS g hx) ha.le])
    obtain ⟨x, hx, hxm⟩ := Finset.exists_mem_eq_inf' hS g
    exact (imageMin_le S hS _ hx).trans_eq (by rw [← hxm, imageMin_apply])
  have hmax : imageMax S hS (fun x ↦ a * g x + b) = a * imageMax S hS g + b := by
    refine le_antisymm (Finset.sup'_le _ _ fun x hx ↦
      by linarith [mul_le_mul_of_nonneg_left (le_imageMax S hS g hx) ha.le]) ?_
    obtain ⟨x, hx, hxm⟩ := Finset.exists_mem_eq_sup' hS g
    exact (by rw [← hxm, imageMax_apply] : a * imageMax S hS g + b = a * g x + b).trans_le
      (le_imageMax S hS (fun y ↦ a * g y + b) hx)
  ext x; simp only [contrastStretch_apply, hmin, hmax]
  rw [show a * g x + b - (a * imageMin S hS g + b) = a * (g x - imageMin S hS g) by ring,
    show a * imageMax S hS g + b - (a * imageMin S hS g + b) =
      a * (imageMax S hS g - imageMin S hS g) by ring, mul_div_mul_left _ _ ha.ne']

/-- Specialization of contrast stretching to a periodic discrete 2D pixel grid
`Fin m × Fin n` (`[NeZero m] [NeZero n]`). -/
theorem contrastStretch_finGrid_mem_Icc (m n : ℕ) [NeZero m] [NeZero n] (g : Fin m × Fin n → ℝ)
    (h_nonconst : imageMin (Finset.univ : Finset (Fin m × Fin n)) Finset.univ_nonempty g <
      imageMax (Finset.univ : Finset (Fin m × Fin n)) Finset.univ_nonempty g)
    (x : Fin m × Fin n) : contrastStretch Finset.univ Finset.univ_nonempty g x ∈ Icc 0 1 :=
  contrastStretch_mem_Icc h_nonconst (Finset.mem_univ x)

end ContrastStretching

section MidpointThresholds

/-- Nearest cluster center assignment in `Fin K` for a scalar intensity `y : ℝ`, breaking ties
by smallest index. -/
noncomputable def nearestCenterAssign {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (y : ℝ) : Fin K :=
  argminFin (fun j ↦ |y - μ j|)

lemma nearestCenterAssign_def {K : ℕ} [NeZero K] (μ : Fin K → ℝ) :
    nearestCenterAssign μ = fun y ↦ argminFin (fun j ↦ |y - μ j|) := by rfl

@[simp, grind =] lemma nearestCenterAssign_apply {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (y : ℝ) :
    nearestCenterAssign μ y = argminFin (fun j ↦ |y - μ j|) := by rfl

/-- One Lloyd $K$-means step (nearest-center Voronoi assignment followed by empirical centroid
update) monotonically decreases `partitionWCSS` on scalar pixel intensities. -/
theorem lloydStep_1d_wcss_le {κ : Type*} [DecidableEq κ] {S : Finset κ} {K : ℕ} [NeZero K]
    {cluster : Fin K → Finset κ} (hK : IsClusterPartition S Finset.univ cluster)
    (gBar : κ → ℝ) (μ : Fin K → ℝ) :
    let assign := fun k ↦ nearestCenterAssign μ (gBar k)
    let V := voronoiCluster S assign
    partitionWCSS Finset.univ V gBar (fun c ↦ (V c).centroid ℝ gBar) ≤
      partitionWCSS Finset.univ cluster gBar μ := by
  refine partitionWCSS_lloydStep_le hK (fun _ _ ↦ Finset.mem_univ _) gBar μ fun k _ c _ ↦ ?_
  simpa only [Real.norm_eq_abs, nearestCenterAssign_apply] using
    apply_argminFin_le (fun j ↦ |gBar k - μ j|) c

/-- Any nonempty finite set whose values lie in `[a, b]` has centroid in `[a, b]`. -/
theorem centroid_mem_Icc_of_mem_Icc {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    {gBar : κ → ℝ} {a b : ℝ} (hg : ∀ k ∈ s, gBar k ∈ Icc a b) :
    s.centroid ℝ gBar ∈ Icc a b := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hc := s.centroid_vsub_eq_smul_sum_vsub ℝ (p := gBar) hs (0 : ℝ)
  simp only [vsub_eq_sub, sub_zero, smul_eq_mul, inv_mul_eq_div] at hc
  have hsum_le : ∑ k ∈ s, gBar k ≤ ∑ _k ∈ s, b := Finset.sum_le_sum fun k hk ↦ (hg k hk).2
  have hle_sum : ∑ _k ∈ s, a ≤ ∑ k ∈ s, gBar k := Finset.sum_le_sum fun k hk ↦ (hg k hk).1
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum_le hle_sum
  rw [hc]; exact ⟨(le_div_iff₀ hcard).mpr (by linarith), (div_le_iff₀ hcard).mpr (by linarith)⟩

/-- Every nonempty cluster of contrast-stretched pixel intensities in `[0, 1]` has its empirical
centroid in `[0, 1]`. -/
theorem centroid_mem_Icc_unit {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {gBar : κ → ℝ}
    (hg : ∀ k ∈ s, gBar k ∈ Icc 0 1) : s.centroid ℝ gBar ∈ Icc 0 1 :=
  centroid_mem_Icc_of_mem_Icc hs hg

/-- Cluster centroids sorted into nondecreasing order `\rho_1 \le \dots \le \rho_K`. -/
noncomputable def sortedCentroids {K : ℕ} (μ : Fin K → ℝ) : Fin K → ℝ := μ ∘ Tuple.sort μ

lemma sortedCentroids_def {K : ℕ} (μ : Fin K → ℝ) : sortedCentroids μ = μ ∘ Tuple.sort μ := by rfl

@[simp, grind =] lemma sortedCentroids_apply {K : ℕ} (μ : Fin K → ℝ) (i : Fin K) :
    sortedCentroids μ i = μ (Tuple.sort μ i) := by rfl

/-- Sorted cluster centers are monotone (`\rho_1 \le \dots \le \rho_K`). -/
theorem monotone_sortedCentroids {K : ℕ} (μ : Fin K → ℝ) : Monotone (sortedCentroids μ) :=
  Tuple.monotone_sort μ

/-- Sorting preserves `[a, b]` range bounds on centroids. -/
theorem sortedCentroids_mem_Icc {K : ℕ} {μ : Fin K → ℝ} {a b : ℝ}
    (hμ : ∀ i, μ i ∈ Icc a b) (i : Fin K) : sortedCentroids μ i ∈ Icc a b := hμ (Tuple.sort μ i)

/-- Reindexing clusters by `Tuple.sort μ` preserves `partitionWCSS`. -/
theorem partitionWCSS_sortedCentroids {κ : Type*} {K : ℕ} (cluster : Fin K → Finset κ)
    (gBar : κ → ℝ) (μ : Fin K → ℝ) :
    partitionWCSS Finset.univ (cluster ∘ Tuple.sort μ) gBar (sortedCentroids μ) =
      partitionWCSS Finset.univ cluster gBar μ := by
  simp only [partitionWCSS_apply, Function.comp_apply, sortedCentroids_apply]
  exact Equiv.sum_comp (Tuple.sort μ) fun i ↦ clusterWCSS (cluster i) gBar (μ i)

/-- Midpoint threshold array `\bar{\rho} : \mathrm{Fin}(K + 1) \to \mathbb{R}` associated to
cluster centers `\rho : \mathrm{Fin}\, K \to \mathbb{R}`, with boundary endpoints
`\bar{\rho}_0 = 0`, `\bar{\rho}_K = 1` (for `K ≥ 1`), and interior midpoints
`\bar{\rho}_j = (\rho_{j-1} + \rho_j) / 2`. -/
noncomputable def kmeansThreshold {K : ℕ} (ρ : Fin K → ℝ) (j : Fin (K + 1)) : ℝ :=
  if hj0 : j.val = 0 then 0
  else if hjK : j.val = K then 1
  else (ρ ⟨j.val - 1, by omega⟩ + ρ ⟨j.val, by omega⟩) / 2

lemma kmeansThreshold_def {K : ℕ} (ρ : Fin K → ℝ) :
    kmeansThreshold ρ = fun j : Fin (K + 1) ↦
      if hj0 : j.val = 0 then 0 else if hjK : j.val = K then 1
      else (ρ ⟨j.val - 1, by omega⟩ + ρ ⟨j.val, by omega⟩) / 2 := by rfl

@[grind =] lemma kmeansThreshold_apply {K : ℕ} (ρ : Fin K → ℝ) (j : Fin (K + 1)) :
    kmeansThreshold ρ j =
      if hj0 : j.val = 0 then 0 else if hjK : j.val = K then 1
      else (ρ ⟨j.val - 1, by omega⟩ + ρ ⟨j.val, by omega⟩) / 2 := by rfl

@[simp] lemma kmeansThreshold_zero {K : ℕ} (ρ : Fin K → ℝ) : kmeansThreshold ρ 0 = 0 := by
  simp [kmeansThreshold_apply]

@[simp] lemma kmeansThreshold_last {K : ℕ} [NeZero K] (ρ : Fin K → ℝ) :
    kmeansThreshold ρ (Fin.last K) = 1 := by
  have hK : K ≠ 0 := NeZero.ne K; simp [kmeansThreshold_apply, hK]

/-- Formula for interior midpoint thresholds (`0 < j < K`). -/
theorem kmeansThreshold_interior {K : ℕ} (ρ : Fin K → ℝ) {j : Fin (K + 1)}
    (hj0 : j.val ≠ 0) (hjK : j.val ≠ K) :
    kmeansThreshold ρ j = (ρ ⟨j.val - 1, by omega⟩ + ρ ⟨j.val, by omega⟩) / 2 := by
  simp [kmeansThreshold_apply, hj0, hjK]

private lemma kmeansThreshold_castSucc_eq {K : ℕ} (ρ : Fin K → ℝ) {i : Fin K} (hi0 : i.val ≠ 0) :
    kmeansThreshold ρ i.castSucc = (ρ ⟨i.val - 1, by omega⟩ + ρ i) / 2 := by
  have hc0 : i.castSucc.val ≠ 0 := by rw [Fin.val_castSucc]; exact hi0
  have hcK : i.castSucc.val ≠ K := by rw [Fin.val_castSucc]; omega
  rw [kmeansThreshold_interior ρ hc0 hcK]; simp only [Fin.val_castSucc]

private lemma kmeansThreshold_succ_eq {K : ℕ} (ρ : Fin K → ℝ) {i : Fin K} (hiK : i.val + 1 ≠ K) :
    kmeansThreshold ρ i.succ = (ρ i + ρ ⟨i.val + 1, by omega⟩) / 2 := by
  have hs0 : i.succ.val ≠ 0 := by rw [Fin.val_succ]; omega
  have hsK : i.succ.val ≠ K := by rw [Fin.val_succ]; exact hiK
  rw [kmeansThreshold_interior ρ hs0 hsK]; simp only [Fin.val_succ, Nat.add_sub_cancel]

/-- Monotonicity of the midpoint threshold array for monotone cluster centers in `[0, 1]`. -/
theorem monotone_kmeansThreshold {K : ℕ} [NeZero K] {ρ : Fin K → ℝ}
    (hρ : Monotone ρ) (hρ_mem : ∀ i, ρ i ∈ Icc 0 1) : Monotone (kmeansThreshold ρ) := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    rw [hi_eq, Fin.castSucc_zero, kmeansThreshold_zero]
    by_cases hK1 : K = 1
    · rw [show (0 : Fin K).succ = Fin.last K from Fin.ext (by simp [hK1]), kmeansThreshold_last]
      norm_num
    · have hKpos : 0 < K := NeZero.pos K
      rw [kmeansThreshold_succ_eq ρ (by rw [Fin.val_zero]; omega)]
      exact div_nonneg (add_nonneg (hρ_mem _).1 (hρ_mem _).1) (by norm_num)
  · rw [kmeansThreshold_castSucc_eq ρ hi0]
    by_cases hiK : i.val + 1 = K
    · rw [show i.succ = Fin.last K from Fin.ext (by simp [Fin.val_succ, hiK]),
        kmeansThreshold_last]
      have h1 : ρ ⟨i.val - 1, by omega⟩ ≤ 1 := (hρ_mem _).2
      have h2 : ρ i ≤ 1 := (hρ_mem _).2; linarith
    · rw [kmeansThreshold_succ_eq ρ hiK]
      have h1 : ρ ⟨i.val - 1, by omega⟩ ≤ ρ i := hρ (Fin.mk_le_mk.mpr (by omega))
      have h2 : ρ i ≤ ρ ⟨i.val + 1, by omega⟩ := hρ (Fin.mk_le_mk.mpr (by omega))
      linarith

/-- Every cluster center `\rho_i \in [0, 1]` lies inside its own threshold interval
`[\bar{\rho}_i, \bar{\rho}_{i+1}]`. -/
theorem center_mem_threshold_Icc {K : ℕ} [NeZero K] {ρ : Fin K → ℝ}
    (hρ : Monotone ρ) (hρ_mem : ∀ i, ρ i ∈ Icc 0 1) (i : Fin K) :
    ρ i ∈ Icc (kmeansThreshold ρ i.castSucc) (kmeansThreshold ρ i.succ) := by
  constructor
  · by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, Fin.castSucc_zero, kmeansThreshold_zero]; exact (hρ_mem 0).1
    · rw [kmeansThreshold_castSucc_eq ρ hi0]
      have hle : ρ ⟨i.val - 1, by omega⟩ ≤ ρ i := hρ (Fin.mk_le_mk.mpr (by omega))
      linarith
  · by_cases hiK : i.val + 1 = K
    · rw [show i.succ = Fin.last K from Fin.ext (by simp [Fin.val_succ, hiK]),
        kmeansThreshold_last]; exact (hρ_mem i).2
    · rw [kmeansThreshold_succ_eq ρ hiK]
      have hle : ρ i ≤ ρ ⟨i.val + 1, by omega⟩ := hρ (Fin.mk_le_mk.mpr (by omega))
      linarith

/-- The `i`-th thresholded phase `{x ∈ S | \bar{\rho}_i ≤ gBar(x) ≤ \bar{\rho}_{i+1}}`. -/
def phaseSet {κ : Type*} (S : Set κ) (gBar : κ → ℝ) {K : ℕ} (ρ : Fin K → ℝ) (i : Fin K) :
    Set κ :=
  {x ∈ S | gBar x ∈ Icc (kmeansThreshold ρ i.castSucc) (kmeansThreshold ρ i.succ)}

lemma phaseSet_def {κ : Type*} (S : Set κ) (gBar : κ → ℝ) {K : ℕ} (ρ : Fin K → ℝ) :
    phaseSet S gBar ρ = fun i ↦
      {x ∈ S | gBar x ∈ Icc (kmeansThreshold ρ i.castSucc) (kmeansThreshold ρ i.succ)} := by rfl

@[simp, grind =] lemma mem_phaseSet_iff {κ : Type*} (S : Set κ) (gBar : κ → ℝ) {K : ℕ}
    (ρ : Fin K → ℝ) (i : Fin K) (x : κ) :
    x ∈ phaseSet S gBar ρ i ↔
      x ∈ S ∧ gBar x ∈ Icc (kmeansThreshold ρ i.castSucc) (kmeansThreshold ρ i.succ) := by rfl

/-- Every pixel whose intensity equals center `\rho_i` belongs to the `i`-th phase. -/
theorem subset_phaseSet_eq_center {κ : Type*} (S : Set κ) (gBar : κ → ℝ) {K : ℕ} [NeZero K]
    {ρ : Fin K → ℝ} (hρ : Monotone ρ) (hρ_mem : ∀ j, ρ j ∈ Icc 0 1) (i : Fin K) :
    {x ∈ S | gBar x = ρ i} ⊆ phaseSet S gBar ρ i := fun _ ⟨hxS, hxg⟩ ↦
  ⟨hxS, hxg ▸ center_mem_threshold_Icc hρ hρ_mem i⟩

/-- Canonical tie-broken threshold segmentation map assigning each scalar intensity to the first
phase whose right midpoint threshold is at least `y`. -/
noncomputable def thresholdSegment {K : ℕ} [NeZero K] (ρ : Fin K → ℝ) (y : ℝ) : Fin K :=
  have hP : ∃ k : ℕ, ∃ hk : k < K, k + 1 = K ∨ y ≤ kmeansThreshold ρ ⟨k + 1, by omega⟩ :=
    ⟨K - 1, Nat.sub_lt (NeZero.pos K) Nat.one_pos, Or.inl (Nat.sub_add_cancel (NeZero.pos K))⟩
  ⟨@Nat.find (fun k ↦ ∃ hk : k < K, k + 1 = K ∨ y ≤ kmeansThreshold ρ ⟨k + 1, by omega⟩)
      (Classical.decPred _) hP,
    (@Nat.find_spec (fun k ↦ ∃ hk : k < K, k + 1 = K ∨ y ≤ kmeansThreshold ρ ⟨k + 1, by omega⟩)
      (Classical.decPred _) hP).1⟩

/-- For any `y ∈ [0, 1]`, `thresholdSegment ρ y` selects a phase interval containing `y` with
strict left boundary when `i > 0`. -/
theorem mem_threshold_Icc_thresholdSegment {K : ℕ} [NeZero K] (ρ : Fin K → ℝ)
    {y : ℝ} (hy : y ∈ Icc 0 1) :
    let i := thresholdSegment ρ y
    y ∈ Icc (kmeansThreshold ρ i.castSucc) (kmeansThreshold ρ i.succ) ∧
      (i = 0 ∨ kmeansThreshold ρ i.castSucc < y) := by
  classical
  have hP : ∃ k : ℕ, ∃ hk : k < K, k + 1 = K ∨ y ≤ kmeansThreshold ρ ⟨k + 1, by omega⟩ :=
    ⟨K - 1, Nat.sub_lt (NeZero.pos K) Nat.one_pos, Or.inl (Nat.sub_add_cancel (NeZero.pos K))⟩
  set i := thresholdSegment ρ y
  have hspec := (@Nat.find_spec
    (fun k ↦ ∃ hk : k < K, k + 1 = K ∨ y ≤ kmeansThreshold ρ ⟨k + 1, by omega⟩)
    (Classical.decPred _) hP).2
  have hival : i.val = @Nat.find
      (fun k ↦ ∃ hk : k < K, k + 1 = K ∨ y ≤ kmeansThreshold ρ ⟨k + 1, by omega⟩)
      (Classical.decPred _) hP := by rfl
  have hright : y ≤ kmeansThreshold ρ i.succ := by
    rcases hspec with hK | hle
    · rw [show i.succ = Fin.last K from Fin.ext (by rw [Fin.val_succ, Fin.val_last, hival, hK]),
        kmeansThreshold_last]; exact hy.2
    · exact hle
  by_cases hi0 : i = 0
  · exact ⟨⟨by rw [hi0, Fin.castSucc_zero, kmeansThreshold_zero]; exact hy.1, hright⟩, Or.inl hi0⟩
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
    have hmin := @Nat.find_min
      (fun k ↦ ∃ hk : k < K, k + 1 = K ∨ y ≤ kmeansThreshold ρ ⟨k + 1, by omega⟩)
      (Classical.decPred _) hP (i.val - 1) (Nat.sub_lt hi_pos Nat.one_pos)
    have hnot : ¬ (i.val - 1 + 1 = K ∨ y ≤ kmeansThreshold ρ ⟨i.val - 1 + 1, by omega⟩) :=
      fun h ↦ hmin ⟨by omega, h⟩
    push Not at hnot
    have hlt : kmeansThreshold ρ i.castSucc < y :=
      (Fin.ext (by simp [Nat.sub_add_cancel hi_pos]) :
        (⟨i.val - 1 + 1, by omega⟩ : Fin (K + 1)) = i.castSucc) ▸ hnot.2
    exact ⟨⟨hlt.le, hright⟩, Or.inr hlt⟩

/-- The `K` threshold phases cover `S` whenever `gBar` takes values in `[0, 1]`. -/
theorem iUnion_phaseSet_eq {κ : Type*} (S : Set κ) {gBar : κ → ℝ} {K : ℕ} [NeZero K]
    (ρ : Fin K → ℝ) (hg : ∀ x ∈ S, gBar x ∈ Icc 0 1) :
    (⋃ i : Fin K, phaseSet S gBar ρ i) = S := by
  ext x; simp only [mem_iUnion, mem_phaseSet_iff]
  exact ⟨fun ⟨_, hxS, _⟩ ↦ hxS, fun hxS ↦
    ⟨thresholdSegment ρ (gBar x), hxS, (mem_threshold_Icc_thresholdSegment ρ (hg x hxS)).1⟩⟩

/-- Disjointness of threshold-segment clusters: `voronoiCluster` along `thresholdSegment`
forms an `IsClusterPartition` refining `phaseSet`. -/
theorem isClusterPartition_thresholdSegment {κ : Type*} [DecidableEq κ] (S : Finset κ)
    (gBar : κ → ℝ) {K : ℕ} [NeZero K] (ρ : Fin K → ℝ) :
    IsClusterPartition S Finset.univ (voronoiCluster S (fun k ↦ thresholdSegment ρ (gBar k))) :=
  isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _

private lemma abs_sub_le_abs_sub_iff_of_lt {a b y : ℝ} (hab : a < b) :
    |y - a| ≤ |y - b| ↔ y ≤ (a + b) / 2 := by
  have h1 : |y - a| ≤ |y - b| ↔ (y - a) ^ 2 ≤ (y - b) ^ 2 := by
    rw [← sq_abs (y - a), ← sq_abs (y - b)]; exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).symm
  rw [h1, ← sub_nonneg, show (y - b) ^ 2 - (y - a) ^ 2 = 2 * (b - a) * ((a + b) / 2 - y) by ring]
  exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_right h (by linarith : 0 < 2 * (b - a))],
    fun h ↦ mul_nonneg (by linarith) (sub_nonneg.mpr h)⟩

private lemma abs_sub_le_abs_sub_right_iff_of_lt {a b y : ℝ} (hab : a < b) :
    |y - b| ≤ |y - a| ↔ (a + b) / 2 ≤ y := by
  have h1 : |y - b| ≤ |y - a| ↔ (y - b) ^ 2 ≤ (y - a) ^ 2 := by
    rw [← sq_abs (y - b), ← sq_abs (y - a)]; exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).symm
  rw [h1, ← sub_nonneg, show (y - a) ^ 2 - (y - b) ^ 2 = 2 * (b - a) * (y - (a + b) / 2) by ring]
  exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_right h (by linarith : 0 < 2 * (b - a))],
    fun h ↦ mul_nonneg (by linarith) (sub_nonneg.mpr h)⟩

/-- **Exact 1D Voronoi optimality equivalence**: for strictly ordered centers
`\rho_0 < \rho_1 < \dots < \rho_{K-1}` and `y ∈ [0, 1]`, center `\rho_i` minimizes `|y - \rho_j|`
over all `j` if and only if `y` lies in `[\bar{\rho}_i, \bar{\rho}_{i+1}]`. -/
theorem abs_sub_le_forall_iff_mem_threshold_interval {K : ℕ} [NeZero K] {ρ : Fin K → ℝ}
    (hρ : StrictMono ρ) {y : ℝ} (hy : y ∈ Icc 0 1) (i : Fin K) :
    (∀ j : Fin K, |y - ρ i| ≤ |y - ρ j|) ↔
      y ∈ Icc (kmeansThreshold ρ i.castSucc) (kmeansThreshold ρ i.succ) := by
  constructor
  · intro hmin; constructor
    · by_cases hi0 : i.val = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq, Fin.castSucc_zero, kmeansThreshold_zero]; exact hy.1
      · rw [kmeansThreshold_castSucc_eq ρ hi0]
        exact (abs_sub_le_abs_sub_right_iff_of_lt
          (hρ (Fin.mk_lt_mk.mpr (by omega : i.val - 1 < i.val)))).mp (hmin ⟨i.val - 1, by omega⟩)
    · by_cases hiK : i.val + 1 = K
      · rw [show i.succ = Fin.last K from Fin.ext (by simp [Fin.val_succ, hiK]),
          kmeansThreshold_last]; exact hy.2
      · rw [kmeansThreshold_succ_eq ρ hiK]
        exact (abs_sub_le_abs_sub_iff_of_lt
          (hρ (Fin.mk_lt_mk.mpr (by omega : i.val < i.val + 1)))).mp (hmin ⟨i.val + 1, by omega⟩)
  · rintro ⟨hL, hR⟩ j
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hi0 : i.val ≠ 0 := by have hlt : j.val < i.val := hji; omega
      rw [kmeansThreshold_castSucc_eq ρ hi0] at hL
      have hj_le : ρ j ≤ ρ ⟨i.val - 1, by omega⟩ := hρ.monotone (Fin.mk_le_mk.mpr (by omega))
      exact (abs_sub_le_abs_sub_right_iff_of_lt (hρ hji)).mpr (le_trans (by linarith) hL)
    · exact le_rfl
    · have hiK : i.val + 1 ≠ K := by have hlt : i.val < j.val := hij; omega
      rw [kmeansThreshold_succ_eq ρ hiK] at hR
      have hle_j : ρ ⟨i.val + 1, by omega⟩ ≤ ρ j := hρ.monotone (Fin.mk_le_mk.mpr (by omega))
      exact (abs_sub_le_abs_sub_iff_of_lt (hρ hij)).mpr (le_trans hR (by linarith))

/-- Squared-distance version of 1D Voronoi optimality equivalence. -/
theorem sq_sub_le_forall_iff_mem_threshold_interval {K : ℕ} [NeZero K] {ρ : Fin K → ℝ}
    (hρ : StrictMono ρ) {y : ℝ} (hy : y ∈ Icc 0 1) (i : Fin K) :
    (∀ j : Fin K, (y - ρ i) ^ 2 ≤ (y - ρ j) ^ 2) ↔
      y ∈ Icc (kmeansThreshold ρ i.castSucc) (kmeansThreshold ρ i.succ) := by
  have hsq (a b : ℝ) : (y - a) ^ 2 ≤ (y - b) ^ 2 ↔ |y - a| ≤ |y - b| := by
    rw [← sq_abs (y - a), ← sq_abs (y - b)]; exact sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)
  simp_rw [hsq]; exact abs_sub_le_forall_iff_mem_threshold_interval hρ hy i

/-- For strictly ordered centers and `y ∈ [0, 1]`, `thresholdSegment ρ y` coincides with
nearest-center Voronoi assignment `nearestCenterAssign ρ y`. -/
theorem thresholdSegment_eq_nearestCenterAssign {K : ℕ} [NeZero K] {ρ : Fin K → ℝ}
    (hρ : StrictMono ρ) {y : ℝ} (hy : y ∈ Icc 0 1) :
    thresholdSegment ρ y = nearestCenterAssign ρ y := by
  obtain ⟨hmem, hleft⟩ := mem_threshold_Icc_thresholdSegment ρ hy
  set i := thresholdSegment ρ y
  have hmin : ∀ j : Fin K, |y - ρ i| ≤ |y - ρ j| :=
    (abs_sub_le_forall_iff_mem_threshold_interval hρ hy i).mpr hmem
  have hlt : ∀ j : Fin K, j < i → |y - ρ i| < |y - ρ j| := by
    intro j hj
    rcases hleft with hi0 | hgt
    · rw [hi0] at hj; exact absurd hj (Fin.not_lt_zero j)
    · have hi0 : i.val ≠ 0 := by have hlt : j.val < i.val := hj; omega
      rw [kmeansThreshold_castSucc_eq ρ hi0] at hgt
      have hj_le : ρ j ≤ ρ ⟨i.val - 1, by omega⟩ := hρ.monotone (Fin.mk_le_mk.mpr (by omega))
      by_contra hle; push Not at hle
      linarith [(abs_sub_le_abs_sub_iff_of_lt (hρ hj)).mp hle]
  rcases lt_trichotomy (nearestCenterAssign ρ y) i with hn_lt | hn_eq | hn_gt
  · exact absurd (hlt _ hn_lt) (not_lt.mpr (apply_argminFin_le (fun j ↦ |y - ρ j|) i))
  · exact hn_eq.symm
  · exact absurd (apply_argminFin_lt_of_lt (fun j ↦ |y - ρ j|) hn_gt) (not_lt.mpr (hmin _))

/-- Counterexample for the Section 3.3 endpoint discrepancy: on the contrast-stretched 4-pixel
image `gBar = ![0, 1/4, 3/4, 1]` with ordered centers `ρ = ![1/8, 7/8]`, literally setting
`ρ_0 = 0` with `\bar{ρ}_0 = (0 + ρ_1)/2` leaves the minimum pixel (`gBar 0 = 0`) outside both
thresholded phases, whereas `kmeansThreshold ρ` covers all pixels. -/
theorem exists_contrastStretch_uncovered_by_literal_rho_zero :
    let S : Finset (Fin 4) := Finset.univ
    let g : Fin 4 → ℝ := ![0, 1, 3, 4]
    let gBar := contrastStretch S Finset.univ_nonempty g
    let ρ : Fin 2 → ℝ := ![1 / 8, 7 / 8]
    let rhoBar0 := (0 + ρ 0) / 2
    let rhoBar1 := (ρ 0 + ρ 1) / 2
    let rhoBar2 := (ρ 1 + 1) / 2
    gBar 0 ∉ Icc rhoBar0 rhoBar1 ∪ Icc rhoBar1 rhoBar2 ∧
      gBar 3 ∉ Icc rhoBar0 rhoBar1 ∪ Icc rhoBar1 rhoBar2 ∧
      (⋃ i : Fin 2, phaseSet (S : Set (Fin 4)) gBar ρ i) = (S : Set (Fin 4)) := by
  dsimp only
  set S : Finset (Fin 4) := Finset.univ
  let g : Fin 4 → ℝ := ![0, 1, 3, 4]
  let gBar := contrastStretch S Finset.univ_nonempty g
  have hmin : imageMin S Finset.univ_nonempty g = 0 := le_antisymm
    (imageMin_le S Finset.univ_nonempty g (Finset.mem_univ 0))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [g])
  have hmax : imageMax S Finset.univ_nonempty g = 4 := le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [g])
    (le_imageMax S Finset.univ_nonempty g (Finset.mem_univ 3))
  have hg0 : gBar 0 = 0 := by
    change contrastStretch S Finset.univ_nonempty g 0 = 0
    rw [contrastStretch_apply, hmin, hmax]; norm_num [g]
  have hg3 : gBar 3 = 1 := by
    change contrastStretch S Finset.univ_nonempty g 3 = 1
    rw [contrastStretch_apply, hmin, hmax]; norm_num [g]
  have hnc : imageMin S Finset.univ_nonempty g < imageMax S Finset.univ_nonempty g := by
    rw [hmin, hmax]; norm_num
  exact ⟨by change gBar 0 ∉ _; rw [hg0]; norm_num, by change gBar 3 ∉ _; rw [hg3]; norm_num,
    iUnion_phaseSet_eq (S : Set (Fin 4)) ![1 / 8, 7 / 8]
      fun _ hx ↦ contrastStretch_mem_Icc hnc (Finset.mem_coe.mp hx)⟩

end MidpointThresholds

section SegmentationMetric

/-- The paper's segmentation evaluation metric `SA` (percentage of misclassified pixels), equal
to `100 * classificationErrorRate S pred truth`. Smaller `SA` values indicate better
segmentation. -/
noncomputable def segmentationSA {κ β : Type*} (S : Finset κ) (pred truth : κ → β)
    [DecidableEq β] : ℝ := 100 * classificationErrorRate S pred truth

lemma segmentationSA_def {κ β : Type*} (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    segmentationSA S pred truth = 100 * classificationErrorRate S pred truth := by rfl

@[simp, grind =] lemma segmentationSA_apply {κ β : Type*} (S : Finset κ) (pred truth : κ → β)
    [DecidableEq β] : segmentationSA S pred truth = 100 * classificationErrorRate S pred truth := by
  rfl

/-- Nonnegativity `0 ≤ segmentationSA S pred truth`. -/
theorem segmentationSA_nonneg {κ β : Type*} (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    0 ≤ segmentationSA S pred truth :=
  mul_nonneg (by norm_num) (classificationErrorRate_nonneg S pred truth)

/-- Upper bound `segmentationSA S pred truth ≤ 100`. -/
theorem segmentationSA_le_hundred {κ β : Type*} (S : Finset κ) (pred truth : κ → β)
    [DecidableEq β] : segmentationSA S pred truth ≤ 100 := by
  rw [segmentationSA_apply]; linarith [classificationErrorRate_le_one S pred truth]

/-- On any nonempty finite pixel set `S`, `segmentationSA = 100 * (1 - classificationAccuracy)`. -/
theorem segmentationSA_eq_one_sub_accuracy {κ β : Type*} {S : Finset κ} (hS : S.Nonempty)
    (pred truth : κ → β) [DecidableEq β] :
    segmentationSA S pred truth = 100 * (1 - classificationAccuracy S pred truth) := by
  rw [segmentationSA_apply]
  linarith [classificationAccuracy_add_classificationErrorRate hS pred truth]

/-- On any nonempty finite pixel set `S`, `segmentationSA = 0` iff `pred` and `truth` agree on
all pixels of `S`. -/
theorem segmentationSA_eq_zero_iff {κ β : Type*} {S : Finset κ} (hS : S.Nonempty)
    (pred truth : κ → β) [DecidableEq β] :
    segmentationSA S pred truth = 0 ↔ ∀ k ∈ S, pred k = truth k := by
  rw [segmentationSA_apply, mul_eq_zero, classificationErrorRate_eq_zero_iff hS pred truth]
  exact ⟨fun h ↦ h.resolve_left (by norm_num), Or.inr⟩

/-- Over any cluster partition `IsClusterPartition S C K`, `segmentationSA` decomposes as the
cluster-size weighted average of per-cluster `segmentationSA` values. -/
theorem segmentationSA_eq_sum_of_isClusterPartition {κ α β : Type*} [DecidableEq κ]
    {S : Finset κ} {C : Finset α} {K : α → Finset κ} (hK : IsClusterPartition S C K)
    (pred truth : κ → β) [DecidableEq β] :
    segmentationSA S pred truth =
      ∑ c ∈ C, ((K c).card : ℝ) / (S.card : ℝ) * segmentationSA (K c) pred truth := by
  simp only [segmentationSA_apply]
  rw [classificationErrorRate_eq_sum_of_isClusterPartition hK pred truth, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Witness comparing an exact two-phase segmentation (`SA = 0`) and a 1-pixel misclassified
segmentation (`SA = 25`) on `Fin 2 × Fin 2`, confirming that smaller `SA` corresponds to higher
classification accuracy. -/
theorem exists_nontrivial_segmentationSA_comparison :
    let S : Finset (Fin 2 × Fin 2) := Finset.univ
    let truth : Fin 2 × Fin 2 → Fin 2 := fun p ↦ if p.1 = 0 then 0 else 1
    let pred₁ : Fin 2 × Fin 2 → Fin 2 := fun p ↦ if p = (0, 0) then 1 else truth p
    segmentationSA S truth truth = 0 ∧ segmentationSA S pred₁ truth = 25 ∧
      classificationAccuracy S pred₁ truth = 3 / 4 ∧
      segmentationSA S truth truth < segmentationSA S pred₁ truth := by
  dsimp only
  set S : Finset (Fin 2 × Fin 2) := Finset.univ
  let truth : Fin 2 × Fin 2 → Fin 2 := fun p ↦ if p.1 = 0 then 0 else 1
  let pred₁ : Fin 2 × Fin 2 → Fin 2 := fun p ↦ if p = (0, 0) then 1 else truth p
  have hsa0 : segmentationSA S truth truth = 0 :=
    (segmentationSA_eq_zero_iff Finset.univ_nonempty truth truth).mpr fun _ _ ↦ rfl
  have hfilt : (S.filter fun k ↦ pred₁ k ≠ truth k) = {(0, 0)} := by decide
  have hcard : S.card = 4 := by decide
  have hsa1 : segmentationSA S pred₁ truth = 25 := by
    rw [segmentationSA_apply, classificationErrorRate_apply, hfilt, Finset.card_singleton, hcard]
    norm_num
  have hacc : classificationAccuracy S pred₁ truth = 3 / 4 := by
    linarith [segmentationSA_eq_one_sub_accuracy Finset.univ_nonempty pred₁ truth, hsa1]
  exact ⟨hsa0, hsa1, hacc, by linarith⟩

end SegmentationMetric

end Papers.arxiv_1605_09116
