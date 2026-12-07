module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Variational multichannel multiclass segmentation
   using unsupervised lifting with CNNs", arXiv:2302.02214 (v1),
   https://arxiv.org/abs/2302.02214. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-!
# Unsupervised CNN Lifting Loss and Feature-Map Normalization

Formalization of the unsupervised convolutional neural network (CNN) lifting loss functional and
unit-interval feature-map normalization from Gruber, Schwab, Court, Gizewski, and Haltmeier
("Variational multichannel multiclass segmentation using unsupervised lifting with CNNs",
`arXiv:2302.02214v1`).

## Main declarations

- **Image carrier and loss components**:
  `DiscreteImageSpace`, `DiscreteImageSpace.inner_eq`, `normBalanceLoss`, `pairIncoherenceTerm`,
  `incoherenceLoss`, `reconstructionLoss`, `cnnLoss`, `cnnLossEReal`.
- **Nonnegativity, bounds, and zero-loss characterization**:
  `normBalanceLoss_nonneg`, `normBalanceLoss_eq_zero_iff`, `nonzero_of_normBalanceLoss_lt`,
  `one_sub_inner_div_norm_pos_iff`, `pairIncoherenceTerm_nonneg_of_inner_nonneg`,
  `pairIncoherenceTerm_eq_zero_iff_of_inner_nonneg`, `neg_log_two_le_pairIncoherenceTerm`,
  `tendsto_pairIncoherenceTerm_atTop`, `incoherenceLoss_nonneg_of_inner_nonneg`,
  `inner_div_norm_le_of_incoherenceLoss_le`, `cnnLoss_nonneg_of_inner_nonneg`,
  `cnnLoss_lower_bound`, `cnnLoss_eq_zero_iff`, `cnnLossEReal_eq_coe_iff`,
  `cnnLossEReal_eq_top_iff`.
- **Orthogonal channel scaling and non-vacuity witness**:
  `norm_sum_orthogonal_channels`, `cnnLoss_orthogonal_scaled_recon_eq_zero`,
  `cnnLoss_orthogonal_scaled_recon_eq_zero_of_equinorm`,
  `exists_orthogonal_cnnLoss_eq_zero_discreteImageSpace`.
- **Unit-interval feature-map normalization**:
  `normalizeUnitInterval`, `normalizeGridFeatureMap`, `normalizeUnitInterval_mem_Icc`,
  `normalizeUnitInterval_left`, `normalizeUnitInterval_right`,
  `normalizeGridFeatureMap_mem_Icc`, `normalizeGridFeatureMap_eq_indicator_of_two_values`,
  `normalizeGridFeatureMap_eq_ite_of_two_values`.
-/

@[expose] public section

namespace Papers.arxiv_2302_02214

open scoped InnerProductSpace RealInnerProductSpace
open Filter Topology

/-! ### Image Space Carrier and Unsupervised CNN Loss Components -/

/-- Discrete two-dimensional single-channel image space of height `H` and width `W` endowed with
the standard Euclidean inner product. -/
abbrev DiscreteImageSpace (H W : ℕ) : Type :=
  EuclideanSpace ℝ (Fin H × Fin W)

/-- Inner product on `DiscreteImageSpace H W` expressed as a double sum over pixel
coordinates. -/
theorem DiscreteImageSpace.inner_eq {H W : ℕ} (f g : DiscreteImageSpace H W) :
    ⟪f, g⟫_ℝ = ∑ i : Fin H, ∑ j : Fin W, f (i, j) * g (i, j) := by
  rw [PiLp.inner_apply, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [mul_comm]

/-- Norm-balance loss term preventing vanishing feature maps by penalizing deviations of each
channel norm `‖ψ k‖` from `(1 / K) * ‖f‖`. -/
noncomputable def normBalanceLoss {H : Type*} [NormedAddCommGroup H]
    {K : ℕ} (α₁ : ℝ) (f : H) (ψ : Fin K → H) : ℝ :=
  α₁ * ∑ k : Fin K, (‖ψ k‖ - (1 / (K : ℝ)) * ‖f‖) ^ 2

/-- Unfolding lemma for `normBalanceLoss`. -/
@[simp, grind =]
theorem normBalanceLoss_def {H : Type*} [NormedAddCommGroup H] {K : ℕ}
    (α₁ : ℝ) (f : H) (ψ : Fin K → H) :
    normBalanceLoss α₁ f ψ = α₁ * ∑ k : Fin K, (‖ψ k‖ - (1 / (K : ℝ)) * ‖f‖) ^ 2 :=
  rfl

/-- Pairwise logarithmic incoherence penalty `-log (1 - ⟪u, v⟫ / (‖u‖ * ‖v‖))` between two
feature maps `u` and `v`. -/
noncomputable def pairIncoherenceTerm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ℝ :=
  -Real.log (1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖))

/-- Unfolding lemma for `pairIncoherenceTerm`. -/
@[simp, grind =]
theorem pairIncoherenceTerm_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) :
    pairIncoherenceTerm u v = -Real.log (1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) :=
  rfl

/-- Pairwise channel incoherence loss summed over all ordered pairs of distinct channels `k ≠ j`. -/
noncomputable def incoherenceLoss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : ℕ} (α₂ : ℝ) (ψ : Fin K → H) : ℝ :=
  α₂ * ∑ k : Fin K, ∑ j : Fin K, if k = j then 0 else pairIncoherenceTerm (ψ k) (ψ j)

/-- Unfolding lemma for `incoherenceLoss`. -/
@[simp, grind =]
theorem incoherenceLoss_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ}
    (α₂ : ℝ) (ψ : Fin K → H) :
    incoherenceLoss α₂ ψ =
      α₂ * ∑ k : Fin K, ∑ j : Fin K, if k = j then 0 else pairIncoherenceTerm (ψ k) (ψ j) :=
  rfl

/-- Squared reconstruction error loss weighted by `1 - α₁ - α₂`. -/
def reconstructionLoss {H : Type*} [NormedAddCommGroup H]
    (α₁ α₂ : ℝ) (f recon : H) : ℝ :=
  (1 - α₁ - α₂) * ‖recon - f‖ ^ 2

/-- Unfolding lemma for `reconstructionLoss`. -/
@[simp, grind =]
theorem reconstructionLoss_def {H : Type*} [NormedAddCommGroup H]
    (α₁ α₂ : ℝ) (f recon : H) :
    reconstructionLoss α₁ α₂ f recon = (1 - α₁ - α₂) * ‖recon - f‖ ^ 2 :=
  rfl

/-- Combined unsupervised CNN lifting loss functional summing norm balance, pairwise channel
incoherence, and reconstruction error. -/
noncomputable def cnnLoss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ}
    (α₁ α₂ : ℝ) (f : H) (ψ : Fin K → H) (recon : H) : ℝ :=
  normBalanceLoss α₁ f ψ + incoherenceLoss α₂ ψ + reconstructionLoss α₁ α₂ f recon

/-- Unfolding lemma for `cnnLoss`. -/
@[simp, grind =]
theorem cnnLoss_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ}
    (α₁ α₂ : ℝ) (f : H) (ψ : Fin K → H) (recon : H) :
    cnnLoss α₁ α₂ f ψ recon =
      normBalanceLoss α₁ f ψ + incoherenceLoss α₂ ψ + reconstructionLoss α₁ α₂ f recon :=
  rfl

/-- Extended-real guarded unsupervised CNN loss that takes value `⊤` whenever any channel
vanishes (`ψ k = 0`) or any distinct pair of channels is positively collinear
(`⟪ψ k, ψ j⟫ = ‖ψ k‖ * ‖ψ j‖`), and `(cnnLoss α₁ α₂ f ψ recon : EReal)` otherwise. -/
noncomputable def cnnLossEReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ}
    (α₁ α₂ : ℝ) (f : H) (ψ : Fin K → H) (recon : H) : EReal := by
  classical
  exact if (∃ k : Fin K, ψ k = 0) ∨
      (∃ k j : Fin K, k ≠ j ∧ ⟪ψ k, ψ j⟫_ℝ = ‖ψ k‖ * ‖ψ j‖)
    then ⊤
    else (cnnLoss α₁ α₂ f ψ recon : EReal)

/-! ### Norm-Balance and Pairwise Incoherence Properties -/

/-- The norm-balance term is nonnegative whenever `0 ≤ α₁`. -/
theorem normBalanceLoss_nonneg {H : Type*} [NormedAddCommGroup H]
    {K : ℕ} {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (f : H) (ψ : Fin K → H) :
    0 ≤ normBalanceLoss α₁ f ψ :=
  mul_nonneg hα₁ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- For `0 < α₁`, the norm-balance loss vanishes if and only if every channel norm equals
`(1 / K) * ‖f‖`. -/
theorem normBalanceLoss_eq_zero_iff {H : Type*} [NormedAddCommGroup H]
    {K : ℕ} {α₁ : ℝ} (hα₁ : 0 < α₁) (f : H) (ψ : Fin K → H) :
    normBalanceLoss α₁ f ψ = 0 ↔ ∀ k : Fin K, ‖ψ k‖ = (1 / (K : ℝ)) * ‖f‖ := by
  rw [normBalanceLoss_def, mul_eq_zero, or_iff_right hα₁.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

/-- Bounding the norm-balance loss strictly below `α₁ * ((1 / K) * ‖f‖) ^ 2` guarantees that no
channel feature map vanishes. -/
theorem nonzero_of_normBalanceLoss_lt {H : Type*} [NormedAddCommGroup H]
    {K : ℕ} {α₁ : ℝ} (hα₁ : 0 < α₁) (f : H) (ψ : Fin K → H)
    (hlt : normBalanceLoss α₁ f ψ < α₁ * ((1 / (K : ℝ)) * ‖f‖) ^ 2) :
    ∀ k : Fin K, ψ k ≠ 0 := by
  intro k hk
  have hsingle :
      ((1 / (K : ℝ)) * ‖f‖) ^ 2 ≤ ∑ j : Fin K, (‖ψ j‖ - (1 / (K : ℝ)) * ‖f‖) ^ 2 := by
    have hmem := Finset.single_le_sum
      (fun j _ => sq_nonneg (‖ψ j‖ - (1 / (K : ℝ)) * ‖f‖)) (Finset.mem_univ k)
    simpa [hk] using hmem
  have hmul : α₁ * ((1 / (K : ℝ)) * ‖f‖) ^ 2 ≤ normBalanceLoss α₁ f ψ :=
    mul_le_mul_of_nonneg_left hsingle hα₁.le
  linarith

/-- For nonzero vectors `u` and `v`, `0 < 1 - ⟪u, v⟫ / (‖u‖ * ‖v‖)` holds if and only if
`⟪u, v⟫ < ‖u‖ * ‖v‖`. -/
theorem one_sub_inner_div_norm_pos_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < 1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) ↔ ⟪u, v⟫_ℝ < ‖u‖ * ‖v‖ := by
  have huv : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  rw [sub_pos, div_lt_one huv]

/-- When `u` and `v` are nonzero with `0 ≤ ⟪u, v⟫`, the pairwise incoherence term is
nonnegative. -/
theorem pairIncoherenceTerm_nonneg_of_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) (huv : 0 ≤ ⟪u, v⟫_ℝ) :
    0 ≤ pairIncoherenceTerm u v := by
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hle1 : ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) ≤ 1 := (div_le_one hpos).mpr (real_inner_le_norm u v)
  have hnonneg : 0 ≤ ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := div_nonneg huv hpos.le
  have hlog : Real.log (1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  rw [pairIncoherenceTerm_def]
  linarith

/-- For nonzero vectors `u` and `v` with `0 ≤ ⟪u, v⟫ < ‖u‖ * ‖v‖`, the pairwise incoherence term
vanishes if and only if `u` and `v` are orthogonal (`⟪u, v⟫ = 0`). -/
theorem pairIncoherenceTerm_eq_zero_iff_of_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) (huv : 0 ≤ ⟪u, v⟫_ℝ)
    (hcol : ⟪u, v⟫_ℝ < ‖u‖ * ‖v‖) :
    pairIncoherenceTerm u v = 0 ↔ ⟪u, v⟫_ℝ = 0 := by
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hxpos : 0 < 1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) :=
    (one_sub_inner_div_norm_pos_iff hu hv).mpr hcol
  constructor
  · intro hzero
    have hlog : 0 ≤ Real.log (1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) := by
      rw [pairIncoherenceTerm_def] at hzero
      linarith
    have hge1 : 1 ≤ 1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := (Real.log_nonneg_iff hxpos).mp hlog
    have hdiv_le : ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) ≤ 0 := by linarith
    have hle : ⟪u, v⟫_ℝ ≤ 0 := by
      by_contra! hgt
      exact absurd (div_pos hgt hpos) hdiv_le.not_gt
    exact le_antisymm hle huv
  · intro h0
    simp [pairIncoherenceTerm_def, h0]

/-- By Cauchy–Schwarz, the cosine similarity is at least `-1`, giving the universal lower bound
`-log 2 ≤ pairIncoherenceTerm u v` for all nonzero vectors `u` and `v`. -/
theorem neg_log_two_le_pairIncoherenceTerm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) :
    -Real.log 2 ≤ pairIncoherenceTerm u v := by
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have habs : -(‖u‖ * ‖v‖) ≤ ⟪u, v⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm u v)).1
  rw [pairIncoherenceTerm_def]
  by_cases hcol : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖
  · have hdiv : ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) = 1 := by rw [hcol, div_self hpos.ne']
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hdiv, sub_self, Real.log_zero, neg_zero]
    linarith
  · have hlt : ⟪u, v⟫_ℝ < ‖u‖ * ‖v‖ := lt_of_le_of_ne (real_inner_le_norm u v) hcol
    have hxpos : 0 < 1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) :=
      (one_sub_inner_div_norm_pos_iff hu hv).mpr hlt
    have hge_neg1 : -1 ≤ ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := (le_div_iff₀ hpos).mpr (by linarith)
    have hlog : Real.log (1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ≤ Real.log 2 :=
      Real.log_le_log hxpos (by linarith)
    linarith

/-- As the cosine similarity `⟪u, v a⟫ / (‖u‖ * ‖v a‖)` approaches `1` from below, the pairwise
incoherence term diverges to `+∞`. -/
theorem tendsto_pairIncoherenceTerm_atTop {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : Type*} {l : Filter α} (u : H) (v : α → H)
    (hcol : ∀ᶠ a in l, ⟪u, v a⟫_ℝ < ‖u‖ * ‖v a‖)
    (htend : Tendsto (fun a => ⟪u, v a⟫_ℝ / (‖u‖ * ‖v a‖)) l (𝓝 1)) :
    Tendsto (fun a => pairIncoherenceTerm u (v a)) l atTop := by
  have hsub : Tendsto (fun a => 1 - ⟪u, v a⟫_ℝ / (‖u‖ * ‖v a‖)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend
  have hev : ∀ᶠ a in l, 1 - ⟪u, v a⟫_ℝ / (‖u‖ * ‖v a‖) ∈ Set.Ioi (0 : ℝ) := by
    refine hcol.mono fun a ha => ?_
    have hpos : 0 < ‖u‖ * ‖v a‖ := by
      refine lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
      intro hzero
      rcases mul_eq_zero.mp hzero.symm with hu0 | hv0
      · rw [norm_eq_zero.mp hu0, inner_zero_left, norm_zero, zero_mul] at ha
        exact lt_irrefl _ ha
      · rw [norm_eq_zero.mp hv0, inner_zero_right, norm_zero, mul_zero] at ha
        exact lt_irrefl _ ha
    rw [Set.mem_Ioi, sub_pos, div_lt_one hpos]
    exact ha
  have hgt : Tendsto (fun a => 1 - ⟪u, v a⟫_ℝ / (‖u‖ * ‖v a‖)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub hev
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hgt)

/-! ### Total Loss Bounds, Zero-Loss Characterization, and Extended-Real Guard -/

/-- The pairwise incoherence loss is nonnegative whenever `0 ≤ α₂` and distinct channels have
nonnegative inner product. -/
theorem incoherenceLoss_nonneg_of_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : ℕ} {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (ψ : Fin K → H)
    (hψ : ∀ k : Fin K, ψ k ≠ 0) (hinner : ∀ k j : Fin K, k ≠ j → 0 ≤ ⟪ψ k, ψ j⟫_ℝ) :
    0 ≤ incoherenceLoss α₂ ψ := by
  refine mul_nonneg hα₂ (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs with hkj
  · exact le_rfl
  · exact pairIncoherenceTerm_nonneg_of_inner_nonneg (hψ k) (hψ j) (hinner k j hkj)

/-- An upper bound `incoherenceLoss α₂ ψ ≤ M` yields an explicit cosine similarity upper bound
`1 - exp (-M / α₂) < 1` for every distinct pair of channels. -/
theorem inner_div_norm_le_of_incoherenceLoss_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : ℕ} {α₂ M : ℝ} (hα₂ : 0 < α₂) (ψ : Fin K → H)
    (hψ : ∀ k : Fin K, ψ k ≠ 0) (hinner : ∀ k j : Fin K, k ≠ j → 0 ≤ ⟪ψ k, ψ j⟫_ℝ)
    (hcol : ∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ < ‖ψ k‖ * ‖ψ j‖)
    (hle : incoherenceLoss α₂ ψ ≤ M) {k j : Fin K} (hkj : k ≠ j) :
    ⟪ψ k, ψ j⟫_ℝ / (‖ψ k‖ * ‖ψ j‖) ≤ 1 - Real.exp (-M / α₂) ∧ 1 - Real.exp (-M / α₂) < 1 := by
  refine ⟨?_, sub_lt_self 1 (Real.exp_pos _)⟩
  let g : Fin K → Fin K → ℝ := fun a b => if a = b then 0 else pairIncoherenceTerm (ψ a) (ψ b)
  have hg_nonneg : ∀ a b : Fin K, 0 ≤ g a b := by
    intro a b
    dsimp [g]
    split_ifs with hab
    · exact le_rfl
    · exact pairIncoherenceTerm_nonneg_of_inner_nonneg (hψ a) (hψ b) (hinner a b hab)
  have hsingle_j : pairIncoherenceTerm (ψ k) (ψ j) ≤ ∑ b : Fin K, g k b := by
    have hmem := Finset.single_le_sum (fun b _ => hg_nonneg k b) (Finset.mem_univ j)
    simpa [g, hkj] using hmem
  have hsingle_k : (∑ b : Fin K, g k b) ≤ ∑ a : Fin K, ∑ b : Fin K, g a b :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hg_nonneg a b)
      (Finset.mem_univ k)
  have hsum_le : (∑ a : Fin K, ∑ b : Fin K, g a b) ≤ M / α₂ :=
    (le_div_iff₀' hα₂).mpr hle
  have hterm_le : pairIncoherenceTerm (ψ k) (ψ j) ≤ M / α₂ :=
    le_trans (le_trans hsingle_j hsingle_k) hsum_le
  have hxpos : 0 < 1 - ⟪ψ k, ψ j⟫_ℝ / (‖ψ k‖ * ‖ψ j‖) :=
    (one_sub_inner_div_norm_pos_iff (hψ k) (hψ j)).mpr (hcol k j hkj)
  have hlog : -M / α₂ ≤ Real.log (1 - ⟪ψ k, ψ j⟫_ℝ / (‖ψ k‖ * ‖ψ j‖)) := by
    rw [pairIncoherenceTerm_def] at hterm_le
    rw [neg_div]
    linarith
  have hexp : Real.exp (-M / α₂) ≤ 1 - ⟪ψ k, ψ j⟫_ℝ / (‖ψ k‖ * ‖ψ j‖) := by
    simpa [Real.exp_log hxpos] using Real.exp_le_exp.mpr hlog
  linarith

/-- Nonnegativity of the combined unsupervised CNN loss when channel inner products are
nonnegative and `0 ≤ α₁`, `0 ≤ α₂`, `α₁ + α₂ ≤ 1`. -/
theorem cnnLoss_nonneg_of_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) (f : H) (ψ : Fin K → H) (hψ : ∀ k : Fin K, ψ k ≠ 0)
    (hinner : ∀ k j : Fin K, k ≠ j → 0 ≤ ⟪ψ k, ψ j⟫_ℝ) (recon : H) :
    0 ≤ cnnLoss α₁ α₂ f ψ recon := by
  rw [cnnLoss_def]
  have h1 := normBalanceLoss_nonneg hα₁ f ψ
  have h2 := incoherenceLoss_nonneg_of_inner_nonneg hα₂ ψ hψ hinner
  have h3 : 0 ≤ reconstructionLoss α₁ α₂ f recon :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Global lower bound `-(α₂ * (K * (K - 1)) * log 2) ≤ cnnLoss α₁ α₂ f ψ recon` for any
nonzero feature maps when `0 ≤ α₁`, `0 ≤ α₂`, and `α₁ + α₂ ≤ 1`. -/
theorem cnnLoss_lower_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ}
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (f : H) (ψ : Fin K → H)
    (hψ : ∀ k : Fin K, ψ k ≠ 0) (recon : H) :
    -(α₂ * (K * (K - 1)) * Real.log 2) ≤ cnnLoss α₁ α₂ f ψ recon := by
  have h1 := normBalanceLoss_nonneg hα₁ f ψ
  have h3 : 0 ≤ reconstructionLoss α₁ α₂ f recon :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hinner_sum :
      ∀ k : Fin K, ((K : ℝ) - 1) * (-Real.log 2) ≤
        ∑ j : Fin K, if k = j then (0 : ℝ) else pairIncoherenceTerm (ψ k) (ψ j) := by
    intro k
    have hterm :
        ∀ j : Fin K, (if k = j then (0 : ℝ) else -Real.log 2) ≤
          if k = j then (0 : ℝ) else pairIncoherenceTerm (ψ k) (ψ j) := by
      intro j
      split_ifs with hkj
      · exact le_rfl
      · exact neg_log_two_le_pairIncoherenceTerm (hψ k) (hψ j)
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    have hconst_sum :
        (∑ j : Fin K, if k = j then (0 : ℝ) else -Real.log 2) =
          ((K : ℝ) - 1) * (-Real.log 2) := by
      have hrewrite :
          ∀ j : Fin K, (if k = j then (0 : ℝ) else -Real.log 2) =
            (-Real.log 2) - (if k = j then -Real.log 2 else 0) := by
        intro j
        split_ifs <;> ring
      simp_rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    linarith
  have hdouble_sum :
      (K : ℝ) * (((K : ℝ) - 1) * (-Real.log 2)) ≤
        ∑ k : Fin K, ∑ j : Fin K,
          if k = j then (0 : ℝ) else pairIncoherenceTerm (ψ k) (ψ j) := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hinner_sum k
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hsum
  have h2 : -(α₂ * ((K : ℝ) * ((K : ℝ) - 1)) * Real.log 2) ≤ incoherenceLoss α₂ ψ := by
    have hmul := mul_le_mul_of_nonneg_left hdouble_sum hα₂
    rw [incoherenceLoss_def]
    linarith
  rw [cnnLoss_def]
  linarith

/-- Characterization of zero unsupervised CNN loss under positive weights (`0 < α₁`, `0 < α₂`,
`α₁ + α₂ < 1`) and non-collinear nonnegative-inner-product nonzero channels: `cnnLoss = 0` holds
if and only if all channels have equal norm `(1 / K) * ‖f‖`, distinct channels are pairwise
orthogonal, and reconstruction is exact (`recon = f`). -/
theorem cnnLoss_eq_zero_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ}
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ < 1) (f : H) (ψ : Fin K → H)
    (hψ : ∀ k : Fin K, ψ k ≠ 0) (hinner : ∀ k j : Fin K, k ≠ j → 0 ≤ ⟪ψ k, ψ j⟫_ℝ)
    (hcol : ∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ < ‖ψ k‖ * ‖ψ j‖) (recon : H) :
    cnnLoss α₁ α₂ f ψ recon = 0 ↔
      (∀ k : Fin K, ‖ψ k‖ = (1 / (K : ℝ)) * ‖f‖) ∧
        (∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ = 0) ∧ recon = f := by
  have h1 : 0 ≤ normBalanceLoss α₁ f ψ := normBalanceLoss_nonneg hα₁.le f ψ
  have h2 : 0 ≤ incoherenceLoss α₂ ψ :=
    incoherenceLoss_nonneg_of_inner_nonneg hα₂.le ψ hψ hinner
  have h3 : 0 ≤ reconstructionLoss α₁ α₂ f recon :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [cnnLoss_def, add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3,
    add_eq_zero_iff_of_nonneg h1 h2]
  have hnb : normBalanceLoss α₁ f ψ = 0 ↔ ∀ k : Fin K, ‖ψ k‖ = (1 / (K : ℝ)) * ‖f‖ :=
    normBalanceLoss_eq_zero_iff hα₁ f ψ
  have hinc : incoherenceLoss α₂ ψ = 0 ↔ ∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ = 0 := by
    rw [incoherenceLoss_def, mul_eq_zero, or_iff_right hα₂.ne']
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · constructor
      · intro h k j hkj
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => ?_)).mp
          (h k (Finset.mem_univ k)) j (Finset.mem_univ j)
        · simp only [hkj, ↓reduceIte] at hj
          exact (pairIncoherenceTerm_eq_zero_iff_of_inner_nonneg
            (hψ k) (hψ j) (hinner k j hkj) (hcol k j hkj)).mp hj
        · split_ifs with hkb
          · exact le_rfl
          · exact pairIncoherenceTerm_nonneg_of_inner_nonneg (hψ k) (hψ b) (hinner k b hkb)
      · intro h k _
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hkj
        · rfl
        · exact (pairIncoherenceTerm_eq_zero_iff_of_inner_nonneg
            (hψ k) (hψ j) (hinner k j hkj) (hcol k j hkj)).mpr (h k j hkj)
    · intro k _
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs with hkj
      · exact le_rfl
      · exact pairIncoherenceTerm_nonneg_of_inner_nonneg (hψ k) (hψ j) (hinner k j hkj)
  have hrec : reconstructionLoss α₁ α₂ f recon = 0 ↔ recon = f := by
    have hw : 1 - α₁ - α₂ ≠ 0 := by linarith
    rw [reconstructionLoss_def, mul_eq_zero, or_iff_right hw, sq_eq_zero_iff, norm_eq_zero,
      sub_eq_zero]
  rw [hnb, hinc, hrec, and_assoc]

/-- The guarded extended-real loss `cnnLossEReal` equals the finite real loss
`(cnnLoss α₁ α₂ f ψ recon : EReal)` if and only if no channel vanishes and no distinct pair of
channels is positively collinear. -/
theorem cnnLossEReal_eq_coe_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : ℕ} (α₁ α₂ : ℝ) (f : H) (ψ : Fin K → H) (recon : H) :
    cnnLossEReal α₁ α₂ f ψ recon = (cnnLoss α₁ α₂ f ψ recon : EReal) ↔
      (∀ k : Fin K, ψ k ≠ 0) ∧ (∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ ≠ ‖ψ k‖ * ‖ψ j‖) := by
  unfold cnnLossEReal
  split_ifs with h
  · constructor
    · intro htop
      exact absurd htop (EReal.top_ne_coe _)
    · intro hrhs
      rcases h with ⟨k, hk⟩ | ⟨k, j, hkj, hcol⟩
      · exact absurd hk (hrhs.1 k)
      · exact absurd hcol (hrhs.2 k j hkj)
  · push Not at h
    exact iff_of_true rfl h

/-- The guarded extended-real loss `cnnLossEReal` equals `⊤` if and only if some channel
vanishes or some distinct pair of channels is positively collinear. -/
theorem cnnLossEReal_eq_top_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : ℕ} (α₁ α₂ : ℝ) (f : H) (ψ : Fin K → H) (recon : H) :
    cnnLossEReal α₁ α₂ f ψ recon = ⊤ ↔
      (∃ k : Fin K, ψ k = 0) ∨ (∃ k j : Fin K, k ≠ j ∧ ⟪ψ k, ψ j⟫_ℝ = ‖ψ k‖ * ‖ψ j‖) := by
  unfold cnnLossEReal
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (EReal.coe_ne_top _) h

/-! ### Orthogonal Channel Scaling and Concrete Non-Vacuity Witness -/

private lemma norm_sum_sq_of_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : ℕ} (ψ : Fin K → H) (horth : ∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ = 0) :
    ‖∑ k : Fin K, ψ k‖ ^ 2 = ∑ k : Fin K, ‖ψ k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum]
  have hsingle : (∑ j : Fin K, ⟪ψ k, ψ j⟫_ℝ) = ⟪ψ k, ψ k⟫_ℝ :=
    Finset.sum_eq_single k (fun j _ hjk => horth k j hjk.symm)
      (fun hk => absurd (Finset.mem_univ k) hk)
  rw [hsingle, real_inner_self_eq_norm_sq]

/-- For `0 < K`, if `K` pairwise orthogonal feature maps each have norm `(1 / K) * ‖f‖`, then
their sum has norm `(1 / Real.sqrt K) * ‖f‖`. -/
theorem norm_sum_orthogonal_channels {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : ℕ} (hK : 0 < K) (f : H) (ψ : Fin K → H)
    (hnorm : ∀ k : Fin K, ‖ψ k‖ = (1 / (K : ℝ)) * ‖f‖)
    (horth : ∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ = 0) :
    ‖∑ k : Fin K, ψ k‖ = (1 / Real.sqrt K) * ‖f‖ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsq : ‖∑ k : Fin K, ψ k‖ ^ 2 = ((1 / Real.sqrt K) * ‖f‖) ^ 2 := by
    rw [norm_sum_sq_of_orthogonal ψ horth]
    simp_rw [hnorm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsqrt : Real.sqrt K ^ 2 = K := Real.sq_sqrt hKpos.le
    field_simp
    rw [hsqrt]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Scaled reconstruction `recon = Real.sqrt K • ∑ k, ψ k` achieves zero unsupervised CNN loss
whenever the channels `ψ` are pairwise orthogonal with equal norms `(1 / K) * ‖f‖` and aligned
with `f` (`Real.sqrt K • ∑ k, ψ k = f`). -/
theorem cnnLoss_orthogonal_scaled_recon_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : ℕ} (α₁ α₂ : ℝ) (f : H) (ψ : Fin K → H)
    (hnorm : ∀ k : Fin K, ‖ψ k‖ = (1 / (K : ℝ)) * ‖f‖)
    (horth : ∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ = 0)
    (hrecon : Real.sqrt K • ∑ k : Fin K, ψ k = f) :
    cnnLoss α₁ α₂ f ψ (Real.sqrt K • ∑ k : Fin K, ψ k) = 0 := by
  have h1 : normBalanceLoss α₁ f ψ = 0 := by
    rw [normBalanceLoss_def]
    simp [hnorm]
  have h2 : incoherenceLoss α₂ ψ = 0 := by
    rw [incoherenceLoss_def]
    have hzero : ∀ k j : Fin K,
        (if k = j then (0 : ℝ) else pairIncoherenceTerm (ψ k) (ψ j)) = 0 := by
      intro k j
      split_ifs with hkj
      · rfl
      · simp [pairIncoherenceTerm_def, horth k j hkj]
    simp_rw [hzero]
    simp
  have h3 : reconstructionLoss α₁ α₂ f (Real.sqrt K • ∑ k : Fin K, ψ k) = 0 := by
    simp [reconstructionLoss_def, hrecon]
  rw [cnnLoss_def, h1, h2, h3]
  ring

/-- When `0 < K` and `K` pairwise orthogonal feature maps have equal norms and satisfy
`Real.sqrt K • ∑ k, ψ k = f`, each channel automatically has norm `(1 / K) * ‖f‖` and the
scaled reconstruction `Real.sqrt K • ∑ k, ψ k` achieves zero unsupervised CNN loss. -/
theorem cnnLoss_orthogonal_scaled_recon_eq_zero_of_equinorm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ} (hK : 0 < K) (α₁ α₂ : ℝ)
    (f : H) (ψ : Fin K → H) (heq : ∀ k j : Fin K, ‖ψ k‖ = ‖ψ j‖)
    (horth : ∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ = 0)
    (hrecon : Real.sqrt K • ∑ k : Fin K, ψ k = f) :
    cnnLoss α₁ α₂ f ψ (Real.sqrt K • ∑ k : Fin K, ψ k) = 0 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnorm : ∀ k : Fin K, ‖ψ k‖ = (1 / (K : ℝ)) * ‖f‖ := by
    intro k
    have hsum_sq : ‖∑ j : Fin K, ψ j‖ ^ 2 = (K : ℝ) * ‖ψ k‖ ^ 2 := by
      rw [norm_sum_sq_of_orthogonal ψ horth]
      simp_rw [heq _ k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum_norm : ‖∑ j : Fin K, ψ j‖ = Real.sqrt K * ‖ψ k‖ := by
      have hsq : ‖∑ j : Fin K, ψ j‖ ^ 2 = (Real.sqrt K * ‖ψ k‖) ^ 2 := by
        rw [hsum_sq, mul_pow, Real.sq_sqrt hKpos.le]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hfnorm : ‖f‖ = (K : ℝ) * ‖ψ k‖ := by
      rw [← hrecon, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsum_norm,
        ← mul_assoc, Real.mul_self_sqrt hKpos.le]
    rw [hfnorm]
    field_simp
  exact cnnLoss_orthogonal_scaled_recon_eq_zero α₁ α₂ f ψ hnorm horth hrecon

/-- Concrete non-vacuity witness in `DiscreteImageSpace 3 1` for `K = 3`: there exist a nonzero
image `f` and three nonzero pairwise orthogonal feature maps `ψ` achieving `cnnLoss = 0` and
finite `cnnLossEReal = 0` under positive loss weights. -/
theorem exists_orthogonal_cnnLoss_eq_zero_discreteImageSpace :
    ∃ (f : DiscreteImageSpace 3 1) (ψ : Fin 3 → DiscreteImageSpace 3 1),
      f ≠ 0 ∧ (∀ k : Fin 3, ψ k ≠ 0) ∧
        (∀ k j : Fin 3, k ≠ j → ⟪ψ k, ψ j⟫_ℝ = 0) ∧
        (∀ k : Fin 3, ‖ψ k‖ = (1 / ((3 : ℕ) : ℝ)) * ‖f‖) ∧
        cnnLoss (1 / 3) (1 / 3) f ψ (Real.sqrt 3 • ∑ k : Fin 3, ψ k) = 0 ∧
        cnnLossEReal (1 / 3) (1 / 3) f ψ (Real.sqrt 3 • ∑ k : Fin 3, ψ k) = 0 := by
  let ψ : Fin 3 → DiscreteImageSpace 3 1 :=
    fun k => EuclideanSpace.single (k, (0 : Fin 1)) (1 : ℝ)
  let f : DiscreteImageSpace 3 1 := Real.sqrt 3 • ∑ k : Fin 3, ψ k
  have horthon : Orthonormal ℝ ψ :=
    (EuclideanSpace.orthonormal_single (ι := Fin 3 × Fin 1) (𝕜 := ℝ)).comp
      (fun k : Fin 3 => (k, (0 : Fin 1))) (fun a b h => (Prod.ext_iff.mp h).1)
  have hψnorm : ∀ k : Fin 3, ‖ψ k‖ = 1 := horthon.norm_eq_one
  have hψne : ∀ k : Fin 3, ψ k ≠ 0 := fun k hk => by
    have h1 := hψnorm k
    rw [hk, norm_zero] at h1
    exact one_ne_zero h1.symm
  have horth : ∀ k j : Fin 3, k ≠ j → ⟪ψ k, ψ j⟫_ℝ = 0 :=
    fun k j hkj => horthon.inner_eq_zero hkj
  have hsum_sq : ‖∑ k : Fin 3, ψ k‖ ^ 2 = 3 := by
    rw [norm_sum_sq_of_orthogonal ψ horth]
    simp [hψnorm]
  have hsum_norm : ‖∑ k : Fin 3, ψ k‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
  have hfnorm : ‖f‖ = 3 := by
    dsimp [f]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsum_norm,
      Real.mul_self_sqrt (by norm_num)]
  have hfne : f ≠ 0 := fun hf => by
    rw [hf, norm_zero] at hfnorm
    norm_num at hfnorm
  have hnorm_eq : ∀ k : Fin 3, ‖ψ k‖ = (1 / ((3 : ℕ) : ℝ)) * ‖f‖ := by
    intro k
    rw [hψnorm k, hfnorm]
    norm_num
  have hloss : cnnLoss (1 / 3) (1 / 3) f ψ (Real.sqrt 3 • ∑ k : Fin 3, ψ k) = 0 :=
    cnnLoss_orthogonal_scaled_recon_eq_zero (1 / 3) (1 / 3) f ψ hnorm_eq horth rfl
  have hereal : cnnLossEReal (1 / 3) (1 / 3) f ψ (Real.sqrt 3 • ∑ k : Fin 3, ψ k) = 0 := by
    have hcoe : cnnLossEReal (1 / 3) (1 / 3) f ψ (Real.sqrt 3 • ∑ k : Fin 3, ψ k) =
        (cnnLoss (1 / 3) (1 / 3) f ψ (Real.sqrt 3 • ∑ k : Fin 3, ψ k) : EReal) := by
      refine (cnnLossEReal_eq_coe_iff (1 / 3) (1 / 3) f ψ _).mpr ⟨hψne, fun k j hkj => ?_⟩
      rw [horth k j hkj, hψnorm k, hψnorm j, mul_one]
      exact zero_ne_one
    rw [hcoe, hloss, EReal.coe_zero]
  exact ⟨f, ψ, hfne, hψne, horth, hnorm_eq, hloss, hereal⟩

/-! ### Unit-Interval Feature-Map Normalization -/

/-- Rescale a scalar value `x` from `[m, M]` into `[0, 1]`, defaulting to `0` when `m ≥ M`. -/
noncomputable def normalizeUnitInterval (m M x : ℝ) : ℝ :=
  if m < M then (x - m) / (M - m) else 0

/-- Unfolding lemma for `normalizeUnitInterval`. -/
@[simp, grind =]
theorem normalizeUnitInterval_def (m M x : ℝ) :
    normalizeUnitInterval m M x = if m < M then (x - m) / (M - m) else 0 :=
  rfl

/-- Min-max normalize a 2D feature map `ψ : Fin H → Fin W → ℝ` over its global minimum and
maximum on `Fin H × Fin W` so that all entries lie in `[0, 1]`. -/
noncomputable def normalizeGridFeatureMap {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (ψ : Fin H → Fin W → ℝ) : Fin H → Fin W → ℝ :=
  let vals : Finset ℝ := Finset.univ.image (fun p : Fin H × Fin W => ψ p.1 p.2)
  let hvals : vals.Nonempty :=
    ⟨ψ ⟨0, hH⟩ ⟨0, hW⟩, Finset.mem_image.mpr ⟨(⟨0, hH⟩, ⟨0, hW⟩), Finset.mem_univ _, rfl⟩⟩
  let m := vals.min' hvals
  let M := vals.max' hvals
  fun i j => normalizeUnitInterval m M (ψ i j)

/-- Whenever `m ≤ x ≤ M`, `normalizeUnitInterval m M x` lies in `[0, 1]`. -/
theorem normalizeUnitInterval_mem_Icc {m M x : ℝ} (hm : m ≤ x) (hx : x ≤ M) :
    normalizeUnitInterval m M x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [normalizeUnitInterval_def, Set.mem_Icc]
  split_ifs with hlt
  · have hpos : 0 < M - m := sub_pos.mpr hlt
    exact ⟨div_nonneg (sub_nonneg.mpr hm) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right hx m)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- When `m < M`, `normalizeUnitInterval m M` maps the left endpoint `m` to `0`. -/
theorem normalizeUnitInterval_left {m M : ℝ} (h : m < M) :
    normalizeUnitInterval m M m = 0 := by
  simp [normalizeUnitInterval_def, h]

/-- When `m < M`, `normalizeUnitInterval m M` maps the right endpoint `M` to `1`. -/
theorem normalizeUnitInterval_right {m M : ℝ} (h : m < M) :
    normalizeUnitInterval m M M = 1 := by
  simp [normalizeUnitInterval_def, h, div_self (sub_pos.mpr h).ne']

/-- Every entry of `normalizeGridFeatureMap hH hW ψ` lies in `[0, 1]`. -/
theorem normalizeGridFeatureMap_mem_Icc {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (ψ : Fin H → Fin W → ℝ) (i : Fin H) (j : Fin W) :
    normalizeGridFeatureMap hH hW ψ i j ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [normalizeGridFeatureMap]
  have hmem :
      ψ i j ∈ Finset.univ.image (fun p : Fin H × Fin W => ψ p.1 p.2) :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  exact normalizeUnitInterval_mem_Icc (Finset.min'_le _ _ hmem) (Finset.le_max' _ _ hmem)

/-- Min-max normalization maps any two-valued feature map taking both values `a < b` onto the
binary `{0, 1}` indicator of the foreground level `b`. -/
theorem normalizeGridFeatureMap_eq_indicator_of_two_values {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (ψ : Fin H → Fin W → ℝ) {a b : ℝ} (hab : a < b)
    (hvals : ∀ i j, ψ i j = a ∨ ψ i j = b) (ha : ∃ i j, ψ i j = a)
    (hb : ∃ i j, ψ i j = b) (i : Fin H) (j : Fin W) :
    normalizeGridFeatureMap hH hW ψ i j =
      Set.indicator {p : Fin H × Fin W | ψ p.1 p.2 = b} (fun _ => (1 : ℝ)) (i, j) := by
  unfold normalizeGridFeatureMap
  set vals : Finset ℝ := Finset.univ.image (fun p : Fin H × Fin W => ψ p.1 p.2)
  have hne : vals.Nonempty :=
    ⟨ψ ⟨0, hH⟩ ⟨0, hW⟩, Finset.mem_image.mpr ⟨(⟨0, hH⟩, ⟨0, hW⟩), Finset.mem_univ _, rfl⟩⟩
  have hmin : vals.min' hne = a := by
    refine le_antisymm ?_ ?_
    · rcases ha with ⟨i₀, j₀, ha₀⟩
      rw [← ha₀]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i₀, j₀), Finset.mem_univ _, rfl⟩)
    · refine Finset.le_min' _ _ _ fun y hy => ?_
      rw [Finset.mem_image] at hy
      rcases hy with ⟨⟨r, c⟩, _, rfl⟩
      rcases hvals r c with h | h <;> linarith
  have hmax : vals.max' hne = b := by
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rw [Finset.mem_image] at hy
      rcases hy with ⟨⟨r, c⟩, _, rfl⟩
      rcases hvals r c with h | h <;> linarith
    · rcases hb with ⟨i₁, j₁, hb₁⟩
      have hmem : ψ i₁ j₁ ∈ vals :=
        Finset.mem_image_of_mem (fun p : Fin H × Fin W => ψ p.1 p.2) (Finset.mem_univ (i₁, j₁))
      rw [hb₁] at hmem
      exact Finset.le_max' _ _ hmem
  rw [hmin, hmax]
  rcases hvals i j with hij | hij
  · have hnot : (i, j) ∉ {p : Fin H × Fin W | ψ p.1 p.2 = b} := by
      simp [hij, hab.ne]
    rw [Set.indicator_of_notMem hnot, hij, normalizeUnitInterval_left hab]
  · have hmem : (i, j) ∈ {p : Fin H × Fin W | ψ p.1 p.2 = b} := by
      simp [hij]
    rw [Set.indicator_of_mem hmem, hij, normalizeUnitInterval_right hab]

/-- Conditional `{0, 1}` form of `normalizeGridFeatureMap_eq_indicator_of_two_values`. -/
theorem normalizeGridFeatureMap_eq_ite_of_two_values {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (ψ : Fin H → Fin W → ℝ) {a b : ℝ} (hab : a < b)
    (hvals : ∀ i j, ψ i j = a ∨ ψ i j = b) (ha : ∃ i j, ψ i j = a)
    (hb : ∃ i j, ψ i j = b) (i : Fin H) (j : Fin W) :
    normalizeGridFeatureMap hH hW ψ i j = if ψ i j = b then 1 else 0 := by
  rw [normalizeGridFeatureMap_eq_indicator_of_two_values hH hW ψ hab hvals ha hb i j]
  classical
  simp [Set.indicator_apply]

end Papers.arxiv_2302_02214


