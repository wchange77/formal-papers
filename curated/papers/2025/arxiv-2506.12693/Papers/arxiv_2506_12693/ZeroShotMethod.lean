module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Xi Chen, Shirin Jalali,
   "Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework",
   arXiv:2506.12693 (v1), https://arxiv.org/abs/2506.12693v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12693.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Zero-Shot Neural Compression Denoiser (ZS-NCD) and Lagrangian Multiplier Search

This module formalizes the Zero-Shot Neural Compression Denoiser (ZS-NCD) architecture, overlapping
patch aggregation, and iterative Lagrangian hyperparameter search from Section 4 (`sec:method`,
`main.tex` lines 352–437) of Ali Zafari, Xi Chen, and Shirin Jalali,
*Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
(`arXiv:2506.12693v1`), proved under standard Lean axioms:

1. **Patch extraction, valid patch coordinates, and overlapping patch aggregation** (`Image2D`,
   `validPatchCoords`, `card_validPatchCoords`, `extractPatch`, `patchToVec`,
   `zsncdPatchObjective`, `zsncdPatchObjective_awgn`, `zsncdPatchObjective_nonneg`,
   `coveringPatches`, `coveringPatches_nonempty`, `card_coveringPatches_le`,
   `card_coveringPatches_interior`, `zsncdEstimate`, `zsncdEstimate_id`, `zsncdEstimate_const`,
   `zsncdEstimate_sub_sq_le`, `zsncdEstimate_sub_sq_le_of_patch_bound`).
2. **Iterative search for the Lagrangian rate-distortion coefficient $\lambda$**
   (`lambdaScaleFactor`, `lambdaStep`, `lambdaSearch`, `lambdaSearchOfEstimator`,
   `lambdaStep_eq_self_of_abs_le_tol`, `lambdaSearch_eq_self_of_abs_le_tol`,
   `lambdaSearchOfEstimator_eq_self_of_abs_le_tol`, `lambdaStep_pos`, `lambdaSearch_pos`,
   `lambdaSearchOfEstimator_pos`, `lambdaStep_lt_of_gt_target`, `lambdaStep_gt_of_lt_target`).

## Main declarations

* `Papers.arxiv_2506_12693.Image2D`: 2D single-channel image carrier `Fin h → Fin w → ℝ`.
* `Papers.arxiv_2506_12693.validPatchCoords`,
  `Papers.arxiv_2506_12693.mem_validPatchCoords_iff`,
  `Papers.arxiv_2506_12693.card_validPatchCoords`: valid top-left coordinates $\mathcal{I}$ of
  $k \times k$ patches in an $h \times w$ image and exact count $(h - k + 1)(w - k + 1)$.
* `Papers.arxiv_2506_12693.extractPatch`, `Papers.arxiv_2506_12693.extractPatch_apply_of_mem`:
  patch extraction operator $\mathcal{P}_{(i,j)} : \mathbb{R}^{h \times w} \to
  \mathbb{R}^{k \times k}$.
* `Papers.arxiv_2506_12693.patchToVec`, `Papers.arxiv_2506_12693.awgnLoss_patchToVec`,
  `Papers.arxiv_2506_12693.zsncdPatchObjective`,
  `Papers.arxiv_2506_12693.zsncdPatchObjective_awgn`,
  `Papers.arxiv_2506_12693.zsncdPatchObjective_nonneg`: patchwise rate-distortion training
  objective, its squared-$\ell_2$ AWGN specialization, and non-negativity under discrete latent
  likelihoods.
* `Papers.arxiv_2506_12693.coveringPatches`, `Papers.arxiv_2506_12693.mem_coveringPatches_iff`,
  `Papers.arxiv_2506_12693.coveringPatches_nonempty`,
  `Papers.arxiv_2506_12693.card_coveringPatches_le`,
  `Papers.arxiv_2506_12693.card_coveringPatches_interior`: covering patch set
  $\mathcal{I}_{(i,j)}$ and interior covering cardinality $|\mathcal{I}_{(i,j)}| = k^2$.
* `Papers.arxiv_2506_12693.zsncdEstimate`, `Papers.arxiv_2506_12693.zsncdEstimate_id`,
  `Papers.arxiv_2506_12693.zsncdEstimate_const`,
  `Papers.arxiv_2506_12693.zsncdEstimate_sub_sq_le`,
  `Papers.arxiv_2506_12693.zsncdEstimate_sub_sq_le_of_patch_bound`: overlapping patch aggregation
  estimator, identity/constant preservation, and pixelwise squared-error convexity contraction.
* `Papers.arxiv_2506_12693.lambdaScaleFactor`, `Papers.arxiv_2506_12693.lambdaStep`,
  `Papers.arxiv_2506_12693.lambdaSearch`, `Papers.arxiv_2506_12693.lambdaSearchOfEstimator`,
  `Papers.arxiv_2506_12693.lambdaStep_eq_self_of_abs_le_tol`,
  `Papers.arxiv_2506_12693.lambdaSearch_eq_self_of_abs_le_tol`,
  `Papers.arxiv_2506_12693.lambdaStep_pos`, `Papers.arxiv_2506_12693.lambdaSearch_pos`,
  `Papers.arxiv_2506_12693.lambdaStep_lt_of_gt_target`,
  `Papers.arxiv_2506_12693.lambdaStep_gt_of_lt_target`: iterative Lagrangian multiplier search
  and its fixed-point, positivity, and directional update properties.

## Source correspondence

* Section 4 (`sec:method`, `main.tex` lines 360–377, equation (8) `eq:ZS0NCD-loss` and
  equation (9) `eq:ZS0NCD-estimate`):
  `Image2D`, `validPatchCoords`, `card_validPatchCoords`, `extractPatch`, `patchToVec`,
  `awgnLoss_patchToVec`, `zsncdPatchObjective`, `zsncdPatchObjective_awgn`,
  `zsncdPatchObjective_nonneg`, `coveringPatches`, `coveringPatches_nonempty`,
  `card_coveringPatches_le`, `card_coveringPatches_interior`, `zsncdEstimate`, `zsncdEstimate_id`,
  `zsncdEstimate_const`, `zsncdEstimate_sub_sq_le`, `zsncdEstimate_sub_sq_le_of_patch_bound`.
* Section 4, Algorithm 1 (`alg:lmbda-selection`, `main.tex` lines 405–427):
  `lambdaScaleFactor`, `lambdaStep`, `lambdaSearch`, `lambdaStep_eq_self_of_abs_le_tol`,
  `lambdaSearch_eq_self_of_abs_le_tol`, `lambdaSearch_one`, `lambdaStep_pos`, `lambdaSearch_pos`,
  `lambdaStep_lt_of_gt_target`, `lambdaStep_gt_of_lt_target`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12693

open scoped InnerProductSpace Nat

noncomputable section

/-! ### 1. Patch extraction, valid patch coordinates, and overlapping patch aggregation -/

/-- A 2D single-channel image of height $h$ and width $w$, represented as a function
`Fin h → Fin w → ℝ`. -/
abbrev Image2D (h w : ℕ) : Type :=
  Fin h → Fin w → ℝ

/-- The finite set $\mathcal{I}$ of valid top-left pixel coordinates
$(i, j) \in \mathrm{Fin}\,h \times \mathrm{Fin}\,w$ from which a full $k \times k$ patch fits
within an $h \times w$ image. -/
def validPatchCoords (h w k : ℕ) : Finset (Fin h × Fin w) :=
  Finset.univ.filter fun p : Fin h × Fin w ↦ p.1.1 + k ≤ h ∧ p.2.1 + k ≤ w

/-- Definitional expansion of `validPatchCoords`. -/
theorem validPatchCoords_def (h w k : ℕ) :
    validPatchCoords h w k =
      Finset.univ.filter fun p : Fin h × Fin w ↦ p.1.1 + k ≤ h ∧ p.2.1 + k ≤ w :=
  rfl

/-- Membership in `validPatchCoords h w k` holds if and only if the $k \times k$ patch starting at
$p$ fits within the $h \times w$ image bounds. -/
@[simp, grind =]
theorem mem_validPatchCoords_iff (h w k : ℕ) (p : Fin h × Fin w) :
    p ∈ validPatchCoords h w k ↔ p.1.1 + k ≤ h ∧ p.2.1 + k ≤ w := by
  simp [validPatchCoords]

/-- When $0 < k \le h$ and $k \le w$, the number of valid $k \times k$ top-left patch coordinates
in an $h \times w$ image is $(h - k + 1)(w - k + 1)$. -/
theorem card_validPatchCoords {h w k : ℕ} (hk : 0 < k) (hkh : k ≤ h) (hkw : k ≤ w) :
    (validPatchCoords h w k).card = (h - k + 1) * (w - k + 1) := by
  have hbij :
      (validPatchCoords h w k).card =
        (Finset.univ : Finset (Fin (h - k + 1) × Fin (w - k + 1))).card := by
    refine Finset.card_bij
      (fun p hp ↦
        (⟨p.1.1, by rw [mem_validPatchCoords_iff] at hp; omega⟩,
         ⟨p.2.1, by rw [mem_validPatchCoords_iff] at hp; omega⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h_eq ↦ ?_)
      (fun q _ ↦ ?_)
    · have h1 : p₁.1.1 = p₂.1.1 :=
        congrArg (fun x : Fin (h - k + 1) × Fin (w - k + 1) ↦ x.1.1) h_eq
      have h2 : p₁.2.1 = p₂.2.1 :=
        congrArg (fun x : Fin (h - k + 1) × Fin (w - k + 1) ↦ x.2.1) h_eq
      ext <;> assumption
    · refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, ?_⟩
      · rw [mem_validPatchCoords_iff]
        dsimp only
        omega
      · ext <;> rfl
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- If $p \in \mathcal{I}$ is a valid patch coordinate and $a < k$, then $p_1 + a < h$. -/
theorem add_lt_height_of_mem_validPatchCoords {h w k : ℕ} {p : Fin h × Fin w}
    (hp : p ∈ validPatchCoords h w k) (a : Fin k) :
    p.1.1 + a.1 < h := by
  rw [mem_validPatchCoords_iff] at hp
  omega

/-- If $p \in \mathcal{I}$ is a valid patch coordinate and $b < k$, then $p_2 + b < w$. -/
theorem add_lt_width_of_mem_validPatchCoords {h w k : ℕ} {p : Fin h × Fin w}
    (hp : p ∈ validPatchCoords h w k) (b : Fin k) :
    p.2.1 + b.1 < w := by
  rw [mem_validPatchCoords_iff] at hp
  omega

/-- Patch extraction operator $\mathcal{P}_p : \mathbb{R}^{h \times w} \to \mathbb{R}^{k \times k}$
returning the $k \times k$ sub-image of $y$ whose top-left corner is at pixel $p$, totalized by
zero outside image bounds. -/
def extractPatch {h w k : ℕ} (y : Fin h → Fin w → ℝ) (p : Fin h × Fin w) :
    Fin k → Fin k → ℝ :=
  fun a b ↦
    if ha : p.1.1 + a.1 < h then
      if hb : p.2.1 + b.1 < w then
        y ⟨p.1.1 + a.1, ha⟩ ⟨p.2.1 + b.1, hb⟩
      else 0
    else 0

/-- Definitional expansion of `extractPatch`. -/
theorem extractPatch_def {h w k : ℕ} (y : Fin h → Fin w → ℝ) (p : Fin h × Fin w) :
    (extractPatch y p : Fin k → Fin k → ℝ) =
      fun a b ↦
        if ha : p.1.1 + a.1 < h then
          if hb : p.2.1 + b.1 < w then
            y ⟨p.1.1 + a.1, ha⟩ ⟨p.2.1 + b.1, hb⟩
          else 0
        else 0 :=
  rfl

/-- For any valid patch coordinate $p \in \mathcal{I}$, the extracted $k \times k$ patch at offset
$(a, b)$ evaluates directly to the pixel $y(p_1 + a, p_2 + b)$. -/
@[simp]
theorem extractPatch_apply_of_mem {h w k : ℕ} (y : Fin h → Fin w → ℝ)
    {p : Fin h × Fin w} (hp : p ∈ validPatchCoords h w k) (a b : Fin k) :
    extractPatch y p a b =
      y ⟨p.1.1 + a.1, add_lt_height_of_mem_validPatchCoords hp a⟩
        ⟨p.2.1 + b.1, add_lt_width_of_mem_validPatchCoords hp b⟩ := by
  have ha : p.1.1 + a.1 < h := add_lt_height_of_mem_validPatchCoords hp a
  have hb : p.2.1 + b.1 < w := add_lt_width_of_mem_validPatchCoords hp b
  simp [extractPatch, ha, hb]

/-- Vectorization map flattening a $k \times k$ patch into `EuclideanSpace ℝ (Fin (k * k))` via
`finProdFinEquiv`. -/
def patchToVec {k : ℕ} (P : Fin k → Fin k → ℝ) : EuclideanSpace ℝ (Fin (k * k)) :=
  WithLp.toLp 2 fun idx ↦ P (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Definitional expansion of `patchToVec`. -/
theorem patchToVec_def {k : ℕ} (P : Fin k → Fin k → ℝ) :
    patchToVec P =
      WithLp.toLp 2 fun idx ↦ P (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 :=
  rfl

/-- Evaluating `awgnLoss` on vectorized $k \times k$ patches equals the pixelwise sum of squared
differences across the $k \times k$ patch. -/
theorem awgnLoss_patchToVec {k : ℕ} (Phat P : Fin k → Fin k → ℝ) :
    awgnLoss (patchToVec Phat) (patchToVec P) =
      ∑ a : Fin k, ∑ b : Fin k, (P a b - Phat a b) ^ 2 := by
  rw [awgnLoss_def, norm_sub_sq_eq_sum]
  simp only [patchToVec_def]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun ab : Fin k × Fin k ↦ (P ab.1 ab.2 - Phat ab.1 ab.2) ^ 2)]
  exact Fintype.sum_prod_type _

/-- Patchwise rate-distortion training objective
$\sum_{p \in \mathcal{I}} \left(\mathcal{L}_K(g(f(\mathcal{P}_p(y))), \mathcal{P}_p(y)) -
\lambda \log \mathbb{P}(f(\mathcal{P}_p(y)))\right)$ of an encoder $f$, decoder $g$, patch
distortion loss $\mathcal{L}_K$, latent likelihood model $\mathbb{P}$, and rate-tradeoff multiplier
$\lambda$. -/
def zsncdPatchObjective {Z : Type*} (h w k : ℕ)
    (L_K : (Fin k → Fin k → ℝ) → (Fin k → Fin k → ℝ) → ℝ)
    (P_lat : Z → ℝ) (lam : ℝ)
    (f : (Fin k → Fin k → ℝ) → Z)
    (g : Z → (Fin k → Fin k → ℝ))
    (y : Fin h → Fin w → ℝ) : ℝ :=
  ∑ p ∈ validPatchCoords h w k,
    (L_K (g (f (extractPatch y p))) (extractPatch y p) -
      lam * Real.log (P_lat (f (extractPatch y p))))

/-- Definitional expansion of `zsncdPatchObjective`. -/
theorem zsncdPatchObjective_def {Z : Type*} (h w k : ℕ)
    (L_K : (Fin k → Fin k → ℝ) → (Fin k → Fin k → ℝ) → ℝ)
    (P_lat : Z → ℝ) (lam : ℝ)
    (f : (Fin k → Fin k → ℝ) → Z)
    (g : Z → (Fin k → Fin k → ℝ))
    (y : Fin h → Fin w → ℝ) :
    zsncdPatchObjective h w k L_K P_lat lam f g y =
      ∑ p ∈ validPatchCoords h w k,
        (L_K (g (f (extractPatch y p))) (extractPatch y p) -
          lam * Real.log (P_lat (f (extractPatch y p)))) :=
  rfl

/-- Under the vectorized AWGN patch distortion
`fun Phat P ↦ awgnLoss (patchToVec Phat) (patchToVec P)`, the patchwise objective expands into the
sum of pixelwise squared patch reconstruction errors plus the $\lambda$-weighted negative
log-likelihood of the latent codes. -/
theorem zsncdPatchObjective_awgn {Z : Type*} (h w k : ℕ)
    (P_lat : Z → ℝ) (lam : ℝ)
    (f : (Fin k → Fin k → ℝ) → Z)
    (g : Z → (Fin k → Fin k → ℝ))
    (y : Fin h → Fin w → ℝ) :
    zsncdPatchObjective h w k (fun Phat P ↦ awgnLoss (patchToVec Phat) (patchToVec P))
        P_lat lam f g y =
      ∑ p ∈ validPatchCoords h w k,
        ((∑ a : Fin k, ∑ b : Fin k,
            (extractPatch y p a b - g (f (extractPatch y p)) a b) ^ 2) -
          lam * Real.log (P_lat (f (extractPatch y p)))) := by
  rw [zsncdPatchObjective_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [awgnLoss_patchToVec]

/-- When $\lambda \ge 0$, the patch distortion loss $\mathcal{L}_K$ is non-negative, and the
discrete latent probability model satisfies $0 < \mathbb{P}(z) \le 1$, the patchwise rate-distortion
objective is non-negative. -/
theorem zsncdPatchObjective_nonneg {Z : Type*} {h w k : ℕ}
    {L_K : (Fin k → Fin k → ℝ) → (Fin k → Fin k → ℝ) → ℝ}
    {P_lat : Z → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hL : ∀ Phat P, 0 ≤ L_K Phat P)
    (hP : ∀ z, 0 < P_lat z ∧ P_lat z ≤ 1)
    (f : (Fin k → Fin k → ℝ) → Z)
    (g : Z → (Fin k → Fin k → ℝ))
    (y : Fin h → Fin w → ℝ) :
    0 ≤ zsncdPatchObjective h w k L_K P_lat lam f g y := by
  rw [zsncdPatchObjective_def]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  have hz := hP (f (extractPatch y p))
  have hlog : Real.log (P_lat (f (extractPatch y p))) ≤ 0 :=
    Real.log_nonpos hz.1.le hz.2
  have hmul : lam * Real.log (P_lat (f (extractPatch y p))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam hlog
  linarith [hL (g (f (extractPatch y p))) (extractPatch y p)]

/-- The subset $\mathcal{I}_q \subseteq \mathcal{I}$ of valid patch top-left coordinates $p$ whose
$k \times k$ patch covers pixel $q = (i, j)$. -/
def coveringPatches (h w k : ℕ) (q : Fin h × Fin w) : Finset (Fin h × Fin w) :=
  (validPatchCoords h w k).filter fun p ↦
    p.1.1 ≤ q.1.1 ∧ q.1.1 < p.1.1 + k ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 < p.2.1 + k

/-- Definitional expansion of `coveringPatches`. -/
theorem coveringPatches_def (h w k : ℕ) (q : Fin h × Fin w) :
    coveringPatches h w k q =
      (validPatchCoords h w k).filter fun p ↦
        p.1.1 ≤ q.1.1 ∧ q.1.1 < p.1.1 + k ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 < p.2.1 + k :=
  rfl

/-- Characterization of membership in `coveringPatches h w k q`. -/
@[simp, grind =]
theorem mem_coveringPatches_iff (h w k : ℕ) (q p : Fin h × Fin w) :
    p ∈ coveringPatches h w k q ↔
      (p.1.1 + k ≤ h ∧ p.2.1 + k ≤ w) ∧
        p.1.1 ≤ q.1.1 ∧ q.1.1 < p.1.1 + k ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 < p.2.1 + k := by
  simp [coveringPatches]

/-- Every covering patch coordinate $p \in \mathcal{I}_q$ is a valid patch coordinate in
$\mathcal{I}$. -/
theorem mem_validPatchCoords_of_mem_coveringPatches {h w k : ℕ} {q p : Fin h × Fin w}
    (hp : p ∈ coveringPatches h w k q) :
    p ∈ validPatchCoords h w k :=
  (Finset.mem_filter.mp hp).1

/-- Whenever $0 < k \le h$ and $k \le w$, every pixel $q$ in an $h \times w$ image is covered by at
least one valid $k \times k$ patch. -/
theorem coveringPatches_nonempty {h w k : ℕ} (hk : 0 < k) (hkh : k ≤ h) (hkw : k ≤ w)
    (q : Fin h × Fin w) :
    (coveringPatches h w k q).Nonempty := by
  have hi_lt : min q.1.1 (h - k) < h := by omega
  have hj_lt : min q.2.1 (w - k) < w := by omega
  refine ⟨(⟨min q.1.1 (h - k), hi_lt⟩, ⟨min q.2.1 (w - k), hj_lt⟩), ?_⟩
  rw [mem_coveringPatches_iff]
  dsimp only
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩

/-- Every pixel $q$ in an $h \times w$ image is covered by at most $k^2$ valid $k \times k$
patches. -/
theorem card_coveringPatches_le (h w k : ℕ) (q : Fin h × Fin w) :
    (coveringPatches h w k q).card ≤ k ^ 2 := by
  rcases k with _ | k
  · have hemp : coveringPatches h w 0 q = ∅ := by
      ext p
      simp only [mem_coveringPatches_iff, Finset.notMem_empty, iff_false]
      omega
    simp [hemp]
  · have hinj :
        (coveringPatches h w (k + 1) q).card ≤
          (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).card := by
      refine Finset.card_le_card_of_injOn
        (fun p ↦
          if hp : p ∈ coveringPatches h w (k + 1) q then
            (⟨q.1.1 - p.1.1, by rw [mem_coveringPatches_iff] at hp; omega⟩,
             ⟨q.2.1 - p.2.1, by rw [mem_coveringPatches_iff] at hp; omega⟩)
          else
            (0, 0))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h_eq ↦ ?_)
      simp only [Finset.mem_coe] at hp₁ hp₂
      simp only [hp₁, hp₂, ↓reduceDIte] at h_eq
      rw [mem_coveringPatches_iff] at hp₁ hp₂
      have h1 : q.1.1 - p₁.1.1 = q.1.1 - p₂.1.1 :=
        congrArg (fun x : Fin (k + 1) × Fin (k + 1) ↦ x.1.1) h_eq
      have h2 : q.2.1 - p₁.2.1 = q.2.1 - p₂.2.1 :=
        congrArg (fun x : Fin (k + 1) × Fin (k + 1) ↦ x.2.1) h_eq
      ext <;> omega
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using hinj

/-- For interior pixels $q = (i, j)$ away from the image boundary ($k - 1 \le i$, $i + k \le h$,
$k - 1 \le j$, $j + k \le w$, with $0 < k$), the exact number of covering patches is
$|\mathcal{I}_{(i,j)}| = k^2$. -/
theorem card_coveringPatches_interior {h w k : ℕ} {q : Fin h × Fin w}
    (hk : 0 < k) (hi₁ : k - 1 ≤ q.1.1) (hi₂ : q.1.1 + k ≤ h)
    (hj₁ : k - 1 ≤ q.2.1) (hj₂ : q.2.1 + k ≤ w) :
    (coveringPatches h w k q).card = k ^ 2 := by
  have hbij :
      (coveringPatches h w k q).card = (Finset.univ : Finset (Fin k × Fin k)).card := by
    refine Finset.card_bij
      (fun p hp ↦
        (⟨q.1.1 - p.1.1, by rw [mem_coveringPatches_iff] at hp; omega⟩,
         ⟨q.2.1 - p.2.1, by rw [mem_coveringPatches_iff] at hp; omega⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h_eq ↦ ?_)
      (fun ab _ ↦ ?_)
    · rw [mem_coveringPatches_iff] at hp₁ hp₂
      have h1 : q.1.1 - p₁.1.1 = q.1.1 - p₂.1.1 :=
        congrArg (fun x : Fin k × Fin k ↦ x.1.1) h_eq
      have h2 : q.2.1 - p₁.2.1 = q.2.1 - p₂.2.1 :=
        congrArg (fun x : Fin k × Fin k ↦ x.2.1) h_eq
      ext <;> omega
    · refine ⟨(⟨q.1.1 - ab.1.1, by omega⟩, ⟨q.2.1 - ab.2.1, by omega⟩), ?_, ?_⟩
      · rw [mem_coveringPatches_iff]
        dsimp only
        refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
      · ext <;> dsimp <;> omega
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- Overlapping patch aggregation estimator
$\hat{x}_{(i,j)} = \frac{1}{|\mathcal{I}_{(i,j)}|} \sum_{(i',j') \in \mathcal{I}_{(i,j)}}
\left.\mathrm{recon}(\mathcal{P}_{(i',j')}(y))\right|_{(i - i', j - j')}$
averaging all covering $k \times k$ patch reconstructions at pixel $(i, j)$. -/
def zsncdEstimate {h w : ℕ} (k : ℕ)
    (recon : (Fin k → Fin k → ℝ) → (Fin k → Fin k → ℝ))
    (y : Fin h → Fin w → ℝ) (i : Fin h) (j : Fin w) : ℝ :=
  (1 / ((coveringPatches h w k (i, j)).card : ℝ)) *
    ∑ p ∈ coveringPatches h w k (i, j),
      if ha : i.1 - p.1.1 < k then
        if hb : j.1 - p.2.1 < k then
          recon (extractPatch y p) ⟨i.1 - p.1.1, ha⟩ ⟨j.1 - p.2.1, hb⟩
        else 0
      else 0

/-- Definitional expansion of `zsncdEstimate`. -/
theorem zsncdEstimate_def {h w : ℕ} (k : ℕ)
    (recon : (Fin k → Fin k → ℝ) → (Fin k → Fin k → ℝ))
    (y : Fin h → Fin w → ℝ) (i : Fin h) (j : Fin w) :
    zsncdEstimate k recon y i j =
      (1 / ((coveringPatches h w k (i, j)).card : ℝ)) *
        ∑ p ∈ coveringPatches h w k (i, j),
          if ha : i.1 - p.1.1 < k then
            if hb : j.1 - p.2.1 < k then
              recon (extractPatch y p) ⟨i.1 - p.1.1, ha⟩ ⟨j.1 - p.2.1, hb⟩
            else 0
          else 0 :=
  rfl

/-- Exact patch reconstruction implies exact image aggregation: when $0 < k \le h$, $k \le w$, and
`recon = id`, overlapping patch aggregation recovers the input image identically. -/
@[simp]
theorem zsncdEstimate_id {h w k : ℕ} (hk : 0 < k) (hkh : k ≤ h) (hkw : k ≤ w)
    (y : Fin h → Fin w → ℝ) :
    zsncdEstimate k id y = y := by
  ext i j
  rw [zsncdEstimate_def]
  have hne : (coveringPatches h w k (i, j)).Nonempty :=
    coveringPatches_nonempty hk hkh hkw (i, j)
  have hcard : ((coveringPatches h w k (i, j)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hsum :
      (∑ p ∈ coveringPatches h w k (i, j),
        if ha : i.1 - p.1.1 < k then
          if hb : j.1 - p.2.1 < k then
            id (extractPatch y p) ⟨i.1 - p.1.1, ha⟩ ⟨j.1 - p.2.1, hb⟩
          else 0
        else 0) =
      ∑ _p ∈ coveringPatches h w k (i, j), y i j := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_valid : p ∈ validPatchCoords h w k :=
      mem_validPatchCoords_of_mem_coveringPatches hp
    rw [mem_coveringPatches_iff] at hp
    dsimp only at hp
    have ha : i.1 - p.1.1 < k := by omega
    have hb : j.1 - p.2.1 < k := by omega
    simp only [ha, hb, ↓reduceDIte, id_eq, extractPatch_apply_of_mem y hp_valid]
    congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  rw [hsum, Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hcard]

/-- Aggregating a constant patch reconstruction returns the same constant at every pixel whenever
$0 < k \le h$ and $k \le w$. -/
@[simp]
theorem zsncdEstimate_const {h w k : ℕ} (hk : 0 < k) (hkh : k ≤ h) (hkw : k ≤ w)
    (c : ℝ) (y : Fin h → Fin w → ℝ) (i : Fin h) (j : Fin w) :
    zsncdEstimate k (fun _ _ _ ↦ c) y i j = c := by
  rw [zsncdEstimate_def]
  have hne : (coveringPatches h w k (i, j)).Nonempty :=
    coveringPatches_nonempty hk hkh hkw (i, j)
  have hcard : ((coveringPatches h w k (i, j)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hsum :
      (∑ p ∈ coveringPatches h w k (i, j),
        if ha : i.1 - p.1.1 < k then
          if hb : j.1 - p.2.1 < k then
            c
          else 0
        else 0) =
      ∑ _p ∈ coveringPatches h w k (i, j), c := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_coveringPatches_iff] at hp
    dsimp only at hp
    have ha : i.1 - p.1.1 < k := by omega
    have hb : j.1 - p.2.1 < k := by omega
    simp only [ha, hb, ↓reduceDIte]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hcard]

/-- Pixelwise squared-error convexity contraction of overlapping patch averaging: for any clean
image $x$, observed image $y$, patch reconstructor `recon`, and pixel $(i, j)$ with
$0 < k \le h$ and $k \le w$, the squared error of the aggregated estimate `zsncdEstimate` is at
most the average of the individual covering-patch squared errors at pixel $(i, j)$. -/
theorem zsncdEstimate_sub_sq_le {h w k : ℕ} (hk : 0 < k) (hkh : k ≤ h) (hkw : k ≤ w)
    (recon : (Fin k → Fin k → ℝ) → (Fin k → Fin k → ℝ))
    (x y : Fin h → Fin w → ℝ) (i : Fin h) (j : Fin w) :
    (zsncdEstimate k recon y i j - x i j) ^ 2 ≤
      (1 / ((coveringPatches h w k (i, j)).card : ℝ)) *
        ∑ p ∈ coveringPatches h w k (i, j),
          ((if ha : i.1 - p.1.1 < k then
              if hb : j.1 - p.2.1 < k then
                recon (extractPatch y p) ⟨i.1 - p.1.1, ha⟩ ⟨j.1 - p.2.1, hb⟩
              else 0
            else 0) - x i j) ^ 2 := by
  let S := coveringPatches h w k (i, j)
  let f : Fin h × Fin w → ℝ := fun p ↦
    if ha : i.1 - p.1.1 < k then
      if hb : j.1 - p.2.1 < k then
        recon (extractPatch y p) ⟨i.1 - p.1.1, ha⟩ ⟨j.1 - p.2.1, hb⟩
      else 0
    else 0
  have hne : S.Nonempty := coveringPatches_nonempty hk hkh hkw (i, j)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hdiff : zsncdEstimate k recon y i j - x i j =
      (1 / (S.card : ℝ)) * ∑ p ∈ S, (f p - x i j) := by
    rw [zsncdEstimate_def]
    change (1 / (S.card : ℝ)) * (∑ p ∈ S, f p) - x i j =
      (1 / (S.card : ℝ)) * ∑ p ∈ S, (f p - x i j)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hcs : (∑ p ∈ S, (f p - x i j)) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, (f p - x i j) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hdiff, mul_pow]
  calc
    (1 / (S.card : ℝ)) ^ 2 * (∑ p ∈ S, (f p - x i j)) ^ 2
      ≤ (1 / (S.card : ℝ)) ^ 2 * ((S.card : ℝ) * ∑ p ∈ S, (f p - x i j) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (1 / (S.card : ℝ)) * ∑ p ∈ S, (f p - x i j) ^ 2 := by
        field_simp [hcard_ne]

/-- If every valid $k \times k$ patch reconstruction has pixelwise squared error at most $B$
relative to the corresponding clean patch of $x$, then `zsncdEstimate` has pixelwise squared error
at most $B$ across the entire image whenever $0 < k \le h$ and $k \le w$. -/
theorem zsncdEstimate_sub_sq_le_of_patch_bound {h w k : ℕ}
    (hk : 0 < k) (hkh : k ≤ h) (hkw : k ≤ w)
    (recon : (Fin k → Fin k → ℝ) → (Fin k → Fin k → ℝ))
    (x y : Fin h → Fin w → ℝ) {B : ℝ}
    (hbound : ∀ p ∈ validPatchCoords h w k, ∀ a b : Fin k,
      (recon (extractPatch y p) a b - extractPatch x p a b) ^ 2 ≤ B)
    (i : Fin h) (j : Fin w) :
    (zsncdEstimate k recon y i j - x i j) ^ 2 ≤ B := by
  have hne : (coveringPatches h w k (i, j)).Nonempty :=
    coveringPatches_nonempty hk hkh hkw (i, j)
  have hcard_pos : (0 : ℝ) < ((coveringPatches h w k (i, j)).card : ℝ) :=
    Nat.cast_pos.mpr hne.card_pos
  refine (zsncdEstimate_sub_sq_le hk hkh hkw recon x y i j).trans ?_
  have hsum_le :
      (∑ p ∈ coveringPatches h w k (i, j),
        ((if ha : i.1 - p.1.1 < k then
            if hb : j.1 - p.2.1 < k then
              recon (extractPatch y p) ⟨i.1 - p.1.1, ha⟩ ⟨j.1 - p.2.1, hb⟩
            else 0
          else 0) - x i j) ^ 2) ≤
      ∑ _p ∈ coveringPatches h w k (i, j), B := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_valid : p ∈ validPatchCoords h w k :=
      mem_validPatchCoords_of_mem_coveringPatches hp
    rw [mem_coveringPatches_iff] at hp
    dsimp only at hp
    have ha : i.1 - p.1.1 < k := by omega
    have hb : j.1 - p.2.1 < k := by omega
    simp only [ha, hb, ↓reduceDIte]
    have hx_eq : extractPatch x p ⟨i.1 - p.1.1, ha⟩ ⟨j.1 - p.2.1, hb⟩ = x i j := by
      rw [extractPatch_apply_of_mem x hp_valid]
      congr 1 <;> apply Fin.ext <;> dsimp <;> omega
    rw [← hx_eq]
    exact hbound p hp_valid ⟨i.1 - p.1.1, ha⟩ ⟨j.1 - p.2.1, hb⟩
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hcard_pos.ne'])

/-! ### 2. Iterative search for the Lagrangian coefficient $\lambda$ -/

/-- Relative residual discrepancy $\beta = (r - \mathrm{target}) / \mathrm{target}$ comparing an
empirical residual $r$ against a noise-level target threshold. -/
def lambdaScaleFactor (r target : ℝ) : ℝ :=
  (r - target) / target

/-- Definitional expansion of `lambdaScaleFactor`. -/
theorem lambdaScaleFactor_def (r target : ℝ) :
    lambdaScaleFactor r target = (r - target) / target :=
  rfl

/-- At `r = target`, the relative residual discrepancy vanishes. -/
@[simp]
theorem lambdaScaleFactor_self (target : ℝ) :
    lambdaScaleFactor target target = 0 := by
  simp [lambdaScaleFactor]

/-- Single-iteration multiplicative update of the Lagrangian coefficient $\lambda$: if
$|\beta| \le \mathrm{tol}$, $\lambda$ is unchanged; if $\beta > 0$, $\lambda$ is divided by
$1 + \zeta |\beta|$; otherwise $\lambda$ is multiplied by $1 + \zeta |\beta|$. -/
def lambdaStep (tol ζ : ℝ) (lam r target : ℝ) : ℝ :=
  let β := lambdaScaleFactor r target
  if |β| ≤ tol then lam
  else if 0 < β then lam / (1 + ζ * |β|)
  else lam * (1 + ζ * |β|)

/-- Definitional expansion of `lambdaStep`. -/
theorem lambdaStep_def (tol ζ : ℝ) (lam r target : ℝ) :
    lambdaStep tol ζ lam r target =
      let β := lambdaScaleFactor r target
      if |β| ≤ tol then lam
      else if 0 < β then lam / (1 + ζ * |β|)
      else lam * (1 + ζ * |β|) :=
  rfl

/-- Bounded-horizon iterative search for $\lambda^*$ over at most $K_{\max}$ steps, halting early
as soon as $|\beta| \le \mathrm{tol}$. -/
def lambdaSearch : ℕ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _, _, _, lam => lam
  | K + 1, tol, ζ, target, r, lam =>
      if |lambdaScaleFactor (r 0) target| ≤ tol then
        lam
      else
        lambdaSearch K tol ζ target (fun k ↦ r (k + 1)) (lambdaStep tol ζ lam (r 0) target)

/-- Zero-iteration base case for `lambdaSearch`. -/
@[simp]
theorem lambdaSearch_zero (tol ζ target : ℝ) (r : ℕ → ℝ) (lam₀ : ℝ) :
    lambdaSearch 0 tol ζ target r lam₀ = lam₀ :=
  rfl

/-- Successor unfolding lemma for `lambdaSearch`. -/
theorem lambdaSearch_succ (K : ℕ) (tol ζ target : ℝ) (r : ℕ → ℝ) (lam₀ : ℝ) :
    lambdaSearch (K + 1) tol ζ target r lam₀ =
      if |lambdaScaleFactor (r 0) target| ≤ tol then
        lam₀
      else
        lambdaSearch K tol ζ target (fun k ↦ r (k + 1)) (lambdaStep tol ζ lam₀ (r 0) target) :=
  rfl

/-- When the relative residual discrepancy lies within tolerance ($|\beta| \le \mathrm{tol}$),
`lambdaStep` leaves $\lambda$ unchanged. -/
@[simp]
theorem lambdaStep_eq_self_of_abs_le_tol {tol ζ lam r target : ℝ}
    (h : |lambdaScaleFactor r target| ≤ tol) :
    lambdaStep tol ζ lam r target = lam := by
  simp [lambdaStep, h]

/-- When the initial relative residual discrepancy lies within tolerance
($|\beta_0| \le \mathrm{tol}$), `lambdaSearch` halts immediately and returns $\lambda^{(0)}$. -/
@[simp]
theorem lambdaSearch_eq_self_of_abs_le_tol (K_max : ℕ) {tol ζ target : ℝ} {r : ℕ → ℝ} {lam₀ : ℝ}
    (h : |lambdaScaleFactor (r 0) target| ≤ tol) :
    lambdaSearch K_max tol ζ target r lam₀ = lam₀ := by
  cases K_max with
  | zero => rfl
  | succ K => simp [lambdaSearch, h]

/-- Single-iteration specialization of `lambdaSearch`. -/
@[simp]
theorem lambdaSearch_one (tol ζ target : ℝ) (r : ℕ → ℝ) (lam₀ : ℝ) :
    lambdaSearch 1 tol ζ target r lam₀ = lambdaStep tol ζ lam₀ (r 0) target := by
  by_cases h : |lambdaScaleFactor (r 0) target| ≤ tol
  · simp [lambdaSearch, lambdaStep, h]
  · simp [lambdaSearch, h]

/-- Positivity invariant of `lambdaStep`: if $\lambda > 0$ and $\zeta > 0$, the updated Lagrangian
coefficient remains strictly positive. -/
theorem lambdaStep_pos {tol ζ lam r target : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) :
    0 < lambdaStep tol ζ lam r target := by
  rw [lambdaStep_def]
  dsimp only
  have hfac : 0 < 1 + ζ * |lambdaScaleFactor r target| := by
    have : 0 ≤ ζ * |lambdaScaleFactor r target| := mul_nonneg hζ.le (abs_nonneg _)
    linarith
  split_ifs
  · exact hlam
  · exact div_pos hlam hfac
  · exact mul_pos hlam hfac

/-- Positivity invariant of `lambdaSearch`: if $\lambda^{(0)} > 0$ and $\zeta > 0$, then the
returned coefficient $\lambda^*$ is strictly positive for any iteration bound $K_{\max}$. -/
theorem lambdaSearch_pos (K_max : ℕ) {tol ζ target : ℝ} (r : ℕ → ℝ) {lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hζ : 0 < ζ) :
    0 < lambdaSearch K_max tol ζ target r lam₀ := by
  induction K_max generalizing r lam₀ with
  | zero => exact hlam₀
  | succ K ih =>
      rw [lambdaSearch_succ]
      split_ifs
      · exact hlam₀
      · exact ih (fun k ↦ r (k + 1)) (lambdaStep_pos hlam₀ hζ)

/-- When the empirical residual exceeds the target noise threshold beyond tolerance
($(1 + \mathrm{tol}) \cdot \mathrm{target} < r$), `lambdaStep` strictly decreases $\lambda$ so as
to allow higher rate and lower distortion. -/
theorem lambdaStep_lt_of_gt_target {tol ζ lam r target : ℝ}
    (hlam : 0 < lam) (htol : 0 ≤ tol) (hζ : 0 < ζ) (htarget : 0 < target)
    (hr : (1 + tol) * target < r) :
    lambdaStep tol ζ lam r target < lam := by
  have hβ_gt : tol < lambdaScaleFactor r target := by
    rw [lambdaScaleFactor_def, lt_div_iff₀ htarget]
    linarith
  have hβ_pos : 0 < lambdaScaleFactor r target := lt_of_le_of_lt htol hβ_gt
  have habs_gt : tol < |lambdaScaleFactor r target| := by
    rwa [abs_of_pos hβ_pos]
  have hnot_le : ¬ |lambdaScaleFactor r target| ≤ tol := not_le.mpr habs_gt
  rw [lambdaStep_def]
  dsimp only
  simp only [hnot_le, hβ_pos, ↓reduceIte]
  have hfac_gt : 1 < 1 + ζ * |lambdaScaleFactor r target| := by
    have : 0 < ζ * |lambdaScaleFactor r target| :=
      mul_pos hζ (lt_of_le_of_lt htol habs_gt)
    linarith
  exact div_lt_self hlam hfac_gt

/-- When the empirical residual lies below the target noise threshold beyond tolerance
($r < (1 - \mathrm{tol}) \cdot \mathrm{target}$), `lambdaStep` strictly increases $\lambda$ so as
to enforce stronger compression. -/
theorem lambdaStep_gt_of_lt_target {tol ζ lam r target : ℝ}
    (hlam : 0 < lam) (htol : 0 ≤ tol) (hζ : 0 < ζ) (htarget : 0 < target)
    (hr : r < (1 - tol) * target) :
    lam < lambdaStep tol ζ lam r target := by
  have hβ_lt : lambdaScaleFactor r target < -tol := by
    rw [lambdaScaleFactor_def, div_lt_iff₀ htarget]
    linarith
  have hβ_neg : lambdaScaleFactor r target < 0 := by linarith
  have hnot_pos : ¬ 0 < lambdaScaleFactor r target := not_lt.mpr hβ_neg.le
  have habs_gt : tol < |lambdaScaleFactor r target| := by
    rw [abs_of_neg hβ_neg]
    linarith
  have hnot_le : ¬ |lambdaScaleFactor r target| ≤ tol := not_le.mpr habs_gt
  rw [lambdaStep_def]
  dsimp only
  simp only [hnot_le, hnot_pos, ↓reduceIte]
  have hfac_gt : 1 < 1 + ζ * |lambdaScaleFactor r target| := by
    have : 0 < ζ * |lambdaScaleFactor r target| :=
      mul_pos hζ (lt_of_le_of_lt htol habs_gt)
    linarith
  exact lt_mul_of_one_lt_right hlam hfac_gt

/-- Feedback-coupled Algorithm 1 (`alg:lmbda-selection`, Section 4): given a $\lambda$-indexed
estimator `est : ℝ → EuclideanSpace ℝ (Fin n)`, noisy observation `y`, and noise standard
deviation `σ_z`, executes at most $K_{\max}$ updates with residual
$r^{(k)} = \|\hat{x}(\lambda^{(k)}) - y\|_2^2$ and target $n \sigma_z^2$, halting early as soon as
$|(r^{(k)} - n\sigma_z^2) / (n\sigma_z^2)| \le \mathrm{tol}$. -/
def lambdaSearchOfEstimator {n : ℕ} (est : ℝ → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (σ_z : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, lam => lam
  | K + 1, tol, ζ, lam =>
      let r := ‖est lam - y‖ ^ 2
      let target := (n : ℝ) * σ_z ^ 2
      if |lambdaScaleFactor r target| ≤ tol then
        lam
      else
        lambdaSearchOfEstimator est y σ_z K tol ζ (lambdaStep tol ζ lam r target)

/-- Zero-iteration base case for `lambdaSearchOfEstimator`. -/
@[simp]
theorem lambdaSearchOfEstimator_zero {n : ℕ} (est : ℝ → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (σ_z tol ζ lam₀ : ℝ) :
    lambdaSearchOfEstimator est y σ_z 0 tol ζ lam₀ = lam₀ :=
  rfl

/-- Successor unfolding lemma for `lambdaSearchOfEstimator`. -/
theorem lambdaSearchOfEstimator_succ {n : ℕ} (est : ℝ → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (σ_z : ℝ) (K : ℕ) (tol ζ lam₀ : ℝ) :
    lambdaSearchOfEstimator est y σ_z (K + 1) tol ζ lam₀ =
      let r := ‖est lam₀ - y‖ ^ 2
      let target := (n : ℝ) * σ_z ^ 2
      if |lambdaScaleFactor r target| ≤ tol then
        lam₀
      else
        lambdaSearchOfEstimator est y σ_z K tol ζ (lambdaStep tol ζ lam₀ r target) :=
  rfl

/-- Early-stopping lemma for `lambdaSearchOfEstimator`: if the initial relative residual
discrepancy lies within tolerance, Algorithm 1 halts immediately and returns $\lambda^{(0)}$. -/
@[simp]
theorem lambdaSearchOfEstimator_eq_self_of_abs_le_tol {n : ℕ} (est : ℝ → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (σ_z : ℝ) (K_max : ℕ) {tol ζ lam₀ : ℝ}
    (h : |lambdaScaleFactor (‖est lam₀ - y‖ ^ 2) ((n : ℝ) * σ_z ^ 2)| ≤ tol) :
    lambdaSearchOfEstimator est y σ_z K_max tol ζ lam₀ = lam₀ := by
  cases K_max with
  | zero => rfl
  | succ K => simp [lambdaSearchOfEstimator, h]

/-- Positivity invariant of `lambdaSearchOfEstimator`: if $\lambda^{(0)} > 0$ and $\zeta > 0$,
then the returned coefficient $\lambda^*$ is strictly positive for any iteration bound $K_{\max}$.
-/
theorem lambdaSearchOfEstimator_pos {n : ℕ} (est : ℝ → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (σ_z : ℝ) (K_max : ℕ) {tol ζ lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hζ : 0 < ζ) :
    0 < lambdaSearchOfEstimator est y σ_z K_max tol ζ lam₀ := by
  induction K_max generalizing lam₀ with
  | zero => exact hlam₀
  | succ K ih =>
      rw [lambdaSearchOfEstimator_succ]
      dsimp only
      split_ifs
      · exact hlam₀
      · exact ih (lambdaStep_pos hlam₀ hζ)

end

end Papers.arxiv_2506_12693

end
