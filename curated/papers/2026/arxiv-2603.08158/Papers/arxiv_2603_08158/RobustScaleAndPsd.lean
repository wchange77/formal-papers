module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahong Li, Fang Deng, "Outlier-robust
   Autocovariance Least Square Estimation via Iteratively Reweighted Least Square",
   arXiv:2603.08158, https://arxiv.org/abs/2603.08158. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Robust MAD Scale Estimation, 50% Breakdown Point, and Spectral PSD Cone Projection

Formalization under standard Lean axioms of the distribution-free sample median, median
absolute deviation (MAD) scale estimator, adaptive Huber and innovation outlier thresholds,
exact 50% finite-sample breakdown point, and Frobenius-optimal spectral projection onto the
positive semidefinite cone for `arXiv:2603.08158`.

## Main declarations

- Order-statistic median and MAD scale estimators: `sampleMedian`, `mad`, `madScale`,
  `huberMadThreshold`, `innovOutlierThreshold`, `sampleMedian_nonneg`, `mad_nonneg`,
  `madScale_nonneg`, `huberMadThreshold_nonneg`, `innovOutlierThreshold_nonneg`.
- Monotonicity, bounds, and equivariance: `sampleMedian_comp_perm`, `sampleMedian_mono`,
  `le_sampleMedian_of_forall_le`, `sampleMedian_le_of_forall_le`, `inf'_le_sampleMedian`,
  `sampleMedian_le_sup'`, `sampleMedian_neg`, `sampleMedian_affine`, `mad_affine`.
- Exact 50% finite-sample breakdown point: `sampleMedian_mem_Icc_of_half_lt_card`,
  `abs_sampleMedian_sub_le_of_half_lt_card`, `mad_le_of_half_lt_card`,
  `madScale_le_of_half_lt_card`, `exists_half_agree_median_breakdown`,
  `exists_half_agree_breakdown`.
- Spectral PSD cone projection and Frobenius optimality: `symmPart`, `psdProject`,
  `frobeniusNormSq`, `isSymm_psdProject`, `posSemidef_psdProject`, `psdProject_eq_self_iff`,
  `psdProject_psdProject`, `frobeniusNormSq_sub_psdProject_le`.

## Source correspondence

From `ALS_IRLS.tex` (Sections III–IV):
- `\label{rem:delta}` (Remark 1, lines 431–439) and Section IV.A (line 524): `sampleMedian`,
  `mad`, `madScale` ($\hat{\sigma} = 1.4826\,\mathrm{MAD}$), `huberMadThreshold`
  ($\delta = 1.345\,\hat{\sigma}$), `innovOutlierThreshold`
  ($\gamma_{\mathrm{thr}} = 3.5\,\hat{\sigma}_e$), `mad_affine`,
  `abs_sampleMedian_sub_le_of_half_lt_card`, `madScale_le_of_half_lt_card`,
  `exists_half_agree_median_breakdown`, and `exists_half_agree_breakdown`.
- `\label{rem:psd_irls}` (Remark 2, lines 441–450): `symmPart`, `psdProject`, `frobeniusNormSq`,
  `isSymm_psdProject`, `posSemidef_psdProject`, `psdProject_eq_self_iff`,
  `psdProject_psdProject`, and `frobeniusNormSq_sub_psdProject_le`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2603_08158

/-! ### Sample Median, MAD Scale Estimator, and Adaptive Thresholds -/

section MedianAndMad

/-- Sample median of a real vector `x : Fin n → ℝ`: `0` when `n = 0`, the middle order statistic
for odd `n = 2 * k + 1`, and the midpoint of the two central order statistics for even
`n = 2 * (k + 1)`. -/
noncomputable def sampleMedian {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h0 : n = 0 then 0
  else if he : Even n then
    (x (Tuple.sort x ⟨n / 2 - 1, by omega⟩) + x (Tuple.sort x ⟨n / 2, by omega⟩)) / 2
  else
    x (Tuple.sort x ⟨n / 2, by omega⟩)

theorem sampleMedian_def {n : ℕ} (x : Fin n → ℝ) :
    sampleMedian x =
      if h0 : n = 0 then 0
      else if he : Even n then
        (x (Tuple.sort x ⟨n / 2 - 1, by omega⟩) + x (Tuple.sort x ⟨n / 2, by omega⟩)) / 2
      else
        x (Tuple.sort x ⟨n / 2, by omega⟩) := by rfl

@[simp, grind =]
theorem sampleMedian_zero (x : Fin 0 → ℝ) : sampleMedian x = 0 := by
  simp [sampleMedian_def]

@[simp, grind =]
theorem sampleMedian_odd {k : ℕ} (x : Fin (2 * k + 1) → ℝ) :
    sampleMedian x = x (Tuple.sort x ⟨k, by omega⟩) := by
  have he : ¬ Even (2 * k + 1) := by
    intro ⟨m, hm⟩
    omega
  have hk : (2 * k + 1) / 2 = k := by omega
  simp [sampleMedian_def, he, hk]

@[simp, grind =]
theorem sampleMedian_even {k : ℕ} (x : Fin (2 * (k + 1)) → ℝ) :
    sampleMedian x =
      (x (Tuple.sort x ⟨k, by omega⟩) + x (Tuple.sort x ⟨k + 1, by omega⟩)) / 2 := by
  have h0 : 2 * (k + 1) ≠ 0 := by omega
  have he : Even (2 * (k + 1)) := ⟨k + 1, by ring⟩
  have hk2 : 2 * (k + 1) / 2 = k + 1 := by omega
  simp [sampleMedian_def, h0, he, hk2]

/-- Median absolute deviation `MAD(x) = median_i |x_i - median(x)|`. -/
noncomputable def mad {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sampleMedian (fun i ↦ |x i - sampleMedian x|)

theorem mad_def {n : ℕ} (x : Fin n → ℝ) :
    mad x = sampleMedian (fun i ↦ |x i - sampleMedian x|) := by rfl

@[simp, grind =]
theorem mad_apply {n : ℕ} (x : Fin n → ℝ) :
    mad x = sampleMedian (fun i ↦ |x i - sampleMedian x|) := by rfl

/-- Gaussian-consistent MAD scale estimator `σ̂ = 1.4826 * MAD(x)`. -/
noncomputable def madScale {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (14826 / 10000 : ℝ) * mad x

theorem madScale_def {n : ℕ} (x : Fin n → ℝ) :
    madScale x = (14826 / 10000 : ℝ) * mad x := by rfl

@[simp, grind =]
theorem madScale_apply {n : ℕ} (x : Fin n → ℝ) :
    madScale x = (14826 / 10000 : ℝ) * mad x := by rfl

/-- Adaptive Huber threshold `δ = 1.345 * σ̂` achieving 95% asymptotic Gaussian efficiency. -/
noncomputable def huberMadThreshold {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1345 / 1000 : ℝ) * madScale x

theorem huberMadThreshold_def {n : ℕ} (x : Fin n → ℝ) :
    huberMadThreshold x = (1345 / 1000 : ℝ) * madScale x := by rfl

@[simp, grind =]
theorem huberMadThreshold_apply {n : ℕ} (x : Fin n → ℝ) :
    huberMadThreshold x = (1345 / 1000 : ℝ) * madScale x := by rfl

/-- Innovation-level outlier detection threshold `γ_thr = 3.5 * σ̂_e`. -/
noncomputable def innovOutlierThreshold {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (35 / 10 : ℝ) * madScale x

theorem innovOutlierThreshold_def {n : ℕ} (x : Fin n → ℝ) :
    innovOutlierThreshold x = (35 / 10 : ℝ) * madScale x := by rfl

@[simp, grind =]
theorem innovOutlierThreshold_apply {n : ℕ} (x : Fin n → ℝ) :
    innovOutlierThreshold x = (35 / 10 : ℝ) * madScale x := by rfl

private lemma sorted_entry_le_of_mono {n : ℕ} {x y : Fin n → ℝ} (hxy : ∀ i, x i ≤ y i)
    (k : Fin n) : x (Tuple.sort x k) ≤ y (Tuple.sort y k) := by
  by_contra! hlt
  set v := y (Tuple.sort y k)
  let S : Finset (Fin n) :=
    Finset.univ.image (fun j : {j : Fin n // k ≤ j} ↦ Tuple.sort x j.1)
  let T : Finset (Fin n) :=
    Finset.univ.image (fun j : {j : Fin n // j ≤ k} ↦ Tuple.sort y j.1)
  have hS_inj : Function.Injective (fun j : {j : Fin n // k ≤ j} ↦ Tuple.sort x j.1) :=
    fun _ _ h ↦ Subtype.ext ((Tuple.sort x).injective h)
  have hT_inj : Function.Injective (fun j : {j : Fin n // j ≤ k} ↦ Tuple.sort y j.1) :=
    fun _ _ h ↦ Subtype.ext ((Tuple.sort y).injective h)
  have hS_card : S.card = n - k.val := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_subtype]
    have hset : (Finset.univ.filter fun j : Fin n ↦ k ≤ j) = Finset.Ici k := by
      ext j; simp
    rw [hset, Fin.card_Ici]
  have hT_card : T.card = k.val + 1 := by
    rw [Finset.card_image_of_injective _ hT_inj, Finset.card_univ, Fintype.card_subtype]
    have hset : (Finset.univ.filter fun j : Fin n ↦ j ≤ k) = Finset.Iic k := by
      ext j; simp
    rw [hset, Fin.card_Iic]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    rcases Finset.mem_image.mp hiS with ⟨⟨j₁, hj₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hiT with ⟨⟨j₂, hj₂⟩, _, h_eq⟩
    have hv1 : v < y (Tuple.sort x j₁) :=
      lt_of_lt_of_le hlt ((Tuple.monotone_sort x hj₁).trans (hxy _))
    have hv2 : y (Tuple.sort x j₁) ≤ v := by
      rw [← h_eq]
      exact Tuple.monotone_sort y hj₂
    linarith
  have hunion : (S ∪ T).card ≤ n := by
    simpa using Finset.card_le_univ (S ∪ T)
  rw [Finset.card_union_of_disjoint hdisj, hS_card, hT_card] at hunion
  omega

/-- The sample median is invariant under permutation of coordinates. -/
theorem sampleMedian_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sampleMedian (x ∘ σ) = sampleMedian x := by
  have hsort : (x ∘ σ) ∘ Tuple.sort (x ∘ σ) = x ∘ Tuple.sort x :=
    Tuple.comp_perm_comp_sort_eq_comp_sort
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases he : Even n
    · have h1 : (x ∘ σ) (Tuple.sort (x ∘ σ) ⟨n / 2 - 1, by omega⟩) =
          x (Tuple.sort x ⟨n / 2 - 1, by omega⟩) := congr_fun hsort _
      have h2 : (x ∘ σ) (Tuple.sort (x ∘ σ) ⟨n / 2, by omega⟩) =
          x (Tuple.sort x ⟨n / 2, by omega⟩) := congr_fun hsort _
      simp only [Function.comp_apply] at h1 h2
      simp [sampleMedian_def, h0, he, h1, h2]
    · have h1 : (x ∘ σ) (Tuple.sort (x ∘ σ) ⟨n / 2, by omega⟩) =
          x (Tuple.sort x ⟨n / 2, by omega⟩) := congr_fun hsort _
      simp only [Function.comp_apply] at h1
      simp [sampleMedian_def, h0, he, h1]

/-- Pointwise monotonicity of the sample median. -/
theorem sampleMedian_mono {n : ℕ} {x y : Fin n → ℝ} (hxy : ∀ i, x i ≤ y i) :
    sampleMedian x ≤ sampleMedian y := by
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases he : Even n
    · simp only [sampleMedian_def, h0, ↓reduceDIte, he]
      have h1 := sorted_entry_le_of_mono hxy ⟨n / 2 - 1, by omega⟩
      have h2 := sorted_entry_le_of_mono hxy ⟨n / 2, by omega⟩
      linarith
    · simp only [sampleMedian_def, h0, ↓reduceDIte, he]
      exact sorted_entry_le_of_mono hxy ⟨n / 2, by omega⟩

/-- The sample median of a constant vector equals that constant when `0 < n`. -/
@[simp]
theorem sampleMedian_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    sampleMedian (fun _ : Fin n ↦ c) = c := by
  have h0 : n ≠ 0 := by omega
  by_cases he : Even n <;> simp [sampleMedian_def, h0]

/-- If every entry of `x` is at least `a` and `0 < n`, then `a ≤ sampleMedian x`. -/
theorem le_sampleMedian_of_forall_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {a : ℝ}
    (ha : ∀ i, a ≤ x i) : a ≤ sampleMedian x := by
  simpa [sampleMedian_const hn a] using sampleMedian_mono ha

/-- If every entry of `x` is at most `b` and `0 < n`, then `sampleMedian x ≤ b`. -/
theorem sampleMedian_le_of_forall_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {b : ℝ}
    (hb : ∀ i, x i ≤ b) : sampleMedian x ≤ b := by
  simpa [sampleMedian_const hn b] using sampleMedian_mono hb

/-- The sample median is bounded below by the sample minimum for `0 < n`. -/
theorem inf'_le_sampleMedian {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    Finset.univ.inf' Finset.univ_nonempty x ≤ sampleMedian x := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact le_sampleMedian_of_forall_le hn fun i ↦ Finset.inf'_le x (Finset.mem_univ i)

/-- The sample median is bounded above by the sample maximum for `0 < n`. -/
theorem sampleMedian_le_sup' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    sampleMedian x ≤ Finset.univ.sup' Finset.univ_nonempty x := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact sampleMedian_le_of_forall_le hn fun i ↦ Finset.le_sup' x (Finset.mem_univ i)

/-- Nonnegativity of `sampleMedian` when all entries are nonnegative. -/
theorem sampleMedian_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ sampleMedian x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact le_sampleMedian_of_forall_le hn hx

/-- Nonnegativity of `mad`. -/
theorem mad_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ mad x :=
  sampleMedian_nonneg fun _ ↦ abs_nonneg _

/-- Nonnegativity of `madScale`. -/
theorem madScale_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ madScale x := by
  rw [madScale_def]
  exact mul_nonneg (by norm_num) (mad_nonneg x)

/-- Nonnegativity of `huberMadThreshold`. -/
theorem huberMadThreshold_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ huberMadThreshold x := by
  rw [huberMadThreshold_def]
  exact mul_nonneg (by norm_num) (madScale_nonneg x)

/-- Nonnegativity of `innovOutlierThreshold`. -/
theorem innovOutlierThreshold_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ innovOutlierThreshold x := by
  rw [innovOutlierThreshold_def]
  exact mul_nonneg (by norm_num) (madScale_nonneg x)

/-- Odd equivariance of `sampleMedian` under negation. -/
theorem sampleMedian_neg {n : ℕ} (x : Fin n → ℝ) :
    sampleMedian (fun i ↦ -x i) = -sampleMedian x := by
  have hanti : Antitone ((fun i ↦ -x i) ∘ Tuple.sort x) :=
    fun _ _ hij ↦ neg_le_neg (Tuple.monotone_sort x hij)
  have hmono : Monotone ((fun i ↦ -x i) ∘ (Tuple.sort x * (Fin.revPerm : Equiv.Perm (Fin n)))) := by
    intro i j hij
    exact hanti (Fin.rev_anti hij)
  have hsort : (fun i ↦ -x i) ∘ Tuple.sort (fun i ↦ -x i) =
      (fun i ↦ -x i) ∘ (Tuple.sort x * (Fin.revPerm : Equiv.Perm (Fin n))) :=
    Tuple.unique_monotone (Tuple.monotone_sort _) hmono
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases he : Even n
    · obtain ⟨k, rfl⟩ := he
      have he' : Even (k + k) := ⟨k, rfl⟩
      have h1 := congr_fun hsort ⟨(k + k) / 2 - 1, by omega⟩
      have h2 := congr_fun hsort ⟨(k + k) / 2, by omega⟩
      have hr1 : (Fin.revPerm ⟨(k + k) / 2 - 1, by omega⟩ : Fin (k + k)) =
          ⟨(k + k) / 2, by omega⟩ := by
        ext; dsimp [Fin.revPerm, Fin.rev]; omega
      have hr2 : (Fin.revPerm ⟨(k + k) / 2, by omega⟩ : Fin (k + k)) =
          ⟨(k + k) / 2 - 1, by omega⟩ := by
        ext; dsimp [Fin.revPerm, Fin.rev]; omega
      simp only [Function.comp_apply, Equiv.Perm.coe_mul, hr1, hr2] at h1 h2
      simp only [sampleMedian_def, h0, ↓reduceDIte, he']
      rw [h1, h2]
      ring
    · rcases Nat.even_or_odd n with he' | ⟨k, rfl⟩
      · exact absurd he' he
      · have he'' : ¬ Even (2 * k + 1) := by
          intro ⟨m, hm⟩
          omega
        have h1 := congr_fun hsort ⟨(2 * k + 1) / 2, by omega⟩
        have hr1 : (Fin.revPerm ⟨(2 * k + 1) / 2, by omega⟩ : Fin (2 * k + 1)) =
            ⟨(2 * k + 1) / 2, by omega⟩ := by
          ext; dsimp [Fin.revPerm, Fin.rev]; omega
        simp only [Function.comp_apply, Equiv.Perm.coe_mul, hr1] at h1
        simp only [sampleMedian_def, h0, ↓reduceDIte, he'']
        rw [h1]

/-- Full affine equivariance of `sampleMedian` for `0 < n` and all `a b : ℝ`. -/
theorem sampleMedian_affine {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (a b : ℝ) :
    sampleMedian (fun i ↦ a * x i + b) = a * sampleMedian x + b := by
  have hnonneg : ∀ {c : ℝ} (hc : 0 ≤ c) (d : ℝ),
      sampleMedian (fun i ↦ c * x i + d) = c * sampleMedian x + d := by
    intro c hc d
    have hmono : Monotone ((fun i ↦ c * x i + d) ∘ Tuple.sort x) := by
      intro i j hij
      have h1 : (x ∘ Tuple.sort x) i ≤ (x ∘ Tuple.sort x) j := Tuple.monotone_sort x hij
      dsimp only [Function.comp_apply] at h1 ⊢
      linarith [mul_le_mul_of_nonneg_left h1 hc]
    have hsort : (fun i ↦ c * x i + d) ∘ Tuple.sort (fun i ↦ c * x i + d) =
        (fun i ↦ c * x i + d) ∘ Tuple.sort x :=
      Tuple.unique_monotone (Tuple.monotone_sort _) hmono
    have h0 : n ≠ 0 := by omega
    by_cases he : Even n
    · have h1 := congr_fun hsort ⟨n / 2 - 1, by omega⟩
      have h2 := congr_fun hsort ⟨n / 2, by omega⟩
      simp only [Function.comp_apply] at h1 h2
      simp only [sampleMedian_def, h0, ↓reduceDIte, he]
      rw [h1, h2]
      ring
    · have h1 := congr_fun hsort ⟨n / 2, by omega⟩
      simp only [Function.comp_apply] at h1
      simp only [sampleMedian_def, h0, ↓reduceDIte, he]
      rw [h1]
  rcases le_total 0 a with ha | ha
  · exact hnonneg ha b
  · have hrewrite : (fun i ↦ a * x i + b) = fun i ↦ -((-a) * x i + (-b)) := by
      ext i; ring
    rw [hrewrite, sampleMedian_neg, hnonneg (neg_nonneg.mpr ha) (-b)]
    ring

/-- Scale equivariance and translation invariance of `mad` for all `a b : ℝ`. -/
theorem mad_affine {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    mad (fun i ↦ a * x i + b) = |a| * mad x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hdev : (fun i ↦ |(a * x i + b) - sampleMedian (fun j ↦ a * x j + b)|) =
        fun i ↦ |a| * |x i - sampleMedian x| + 0 := by
      ext i
      rw [sampleMedian_affine hn, add_zero]
      have hsub : (a * x i + b) - (a * sampleMedian x + b) = a * (x i - sampleMedian x) := by ring
      rw [hsub, abs_mul]
    rw [mad_def, hdev, sampleMedian_affine hn, add_zero, mad_def]

/-! ### Exact 50% Finite-Sample Breakdown Point -/

private lemma le_sorted_of_card_Icc_gt {n : ℕ} (x : Fin n → ℝ) {lo hi : ℝ}
    {G : Finset (Fin n)} (hG : ∀ i ∈ G, x i ∈ Set.Icc lo hi) (k : Fin n)
    (hk : n - G.card ≤ k.val) : lo ≤ x (Tuple.sort x k) := by
  let T : Finset (Fin n) :=
    Finset.univ.image (fun j : {j : Fin n // j ≤ k} ↦ Tuple.sort x j.1)
  have hT_inj : Function.Injective (fun j : {j : Fin n // j ≤ k} ↦ Tuple.sort x j.1) :=
    fun _ _ h ↦ Subtype.ext ((Tuple.sort x).injective h)
  have hT_card : T.card = k.val + 1 := by
    rw [Finset.card_image_of_injective _ hT_inj, Finset.card_univ, Fintype.card_subtype]
    have hset : (Finset.univ.filter fun j : Fin n ↦ j ≤ k) = Finset.Iic k := by
      ext j; simp
    rw [hset, Fin.card_Iic]
  have hnot_disj : ¬ Disjoint G T := by
    intro hdisj
    have hle : (G ∪ T).card ≤ n := by simpa using Finset.card_le_univ (G ∪ T)
    rw [Finset.card_union_of_disjoint hdisj, hT_card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨i, hiG, hiT⟩
  rcases Finset.mem_image.mp hiT with ⟨⟨j, hj⟩, _, rfl⟩
  exact (hG _ hiG).1.trans (Tuple.monotone_sort x hj)

private lemma sorted_le_of_card_Icc_gt {n : ℕ} (x : Fin n → ℝ) {lo hi : ℝ}
    {G : Finset (Fin n)} (hG : ∀ i ∈ G, x i ∈ Set.Icc lo hi) (k : Fin n)
    (hk : k.val < G.card) : x (Tuple.sort x k) ≤ hi := by
  let S : Finset (Fin n) :=
    Finset.univ.image (fun j : {j : Fin n // k ≤ j} ↦ Tuple.sort x j.1)
  have hS_inj : Function.Injective (fun j : {j : Fin n // k ≤ j} ↦ Tuple.sort x j.1) :=
    fun _ _ h ↦ Subtype.ext ((Tuple.sort x).injective h)
  have hS_card : S.card = n - k.val := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_subtype]
    have hset : (Finset.univ.filter fun j : Fin n ↦ k ≤ j) = Finset.Ici k := by
      ext j; simp
    rw [hset, Fin.card_Ici]
  have hnot_disj : ¬ Disjoint G S := by
    intro hdisj
    have hle : (G ∪ S).card ≤ n := by simpa using Finset.card_le_univ (G ∪ S)
    rw [Finset.card_union_of_disjoint hdisj, hS_card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨i, hiG, hiS⟩
  rcases Finset.mem_image.mp hiS with ⟨⟨j, hj⟩, _, rfl⟩
  exact (Tuple.monotone_sort x hj).trans (hG _ hiG).2

/-- Resistance below 50% contamination: if strictly more than `n / 2` entries of `x` lie in
`[lo, hi]`, then `sampleMedian x ∈ [lo, hi]` regardless of the remaining entries. -/
theorem sampleMedian_mem_Icc_of_half_lt_card {n : ℕ} (x : Fin n → ℝ) {lo hi : ℝ}
    (hcard : n / 2 < (Finset.univ.filter fun i ↦ x i ∈ Set.Icc lo hi).card) :
    sampleMedian x ∈ Set.Icc lo hi := by
  set G := Finset.univ.filter fun i ↦ x i ∈ Set.Icc lo hi
  have hG : ∀ i ∈ G, x i ∈ Set.Icc lo hi := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hG_ub : G.card ≤ n := by simpa using Finset.card_le_univ G
  have hG_lb : n / 2 + 1 ≤ G.card := hcard
  have hn : 0 < n := by omega
  have h0 : n ≠ 0 := by omega
  by_cases he : Even n
  · have he_eq : n = 2 * (n / 2) := (Nat.two_mul_div_two_of_even he).symm
    simp only [sampleMedian_def, h0, ↓reduceDIte, he, Set.mem_Icc]
    have hlo1 :=
      le_sorted_of_card_Icc_gt x hG ⟨n / 2 - 1, by omega⟩ (show n - G.card ≤ n / 2 - 1 by omega)
    have hlo2 :=
      le_sorted_of_card_Icc_gt x hG ⟨n / 2, by omega⟩ (show n - G.card ≤ n / 2 by omega)
    have hhi1 :=
      sorted_le_of_card_Icc_gt x hG ⟨n / 2 - 1, by omega⟩ (show n / 2 - 1 < G.card by omega)
    have hhi2 :=
      sorted_le_of_card_Icc_gt x hG ⟨n / 2, by omega⟩ (show n / 2 < G.card by omega)
    exact ⟨by linarith, by linarith⟩
  · simp only [sampleMedian_def, h0, ↓reduceDIte, he, Set.mem_Icc]
    exact ⟨le_sorted_of_card_Icc_gt x hG ⟨n / 2, by omega⟩ (show n - G.card ≤ n / 2 by omega),
      sorted_le_of_card_Icc_gt x hG ⟨n / 2, by omega⟩ (show n / 2 < G.card by omega)⟩

/-- If strictly more than `n / 2` coordinates lie within radius `r` of `m₀`, then
`|sampleMedian x - m₀| ≤ r`. -/
theorem abs_sampleMedian_sub_le_of_half_lt_card {n : ℕ} (x : Fin n → ℝ) {m₀ r : ℝ}
    (hcard : n / 2 < (Finset.univ.filter fun i ↦ |x i - m₀| ≤ r).card) :
    |sampleMedian x - m₀| ≤ r := by
  have hset : (Finset.univ.filter fun i ↦ x i ∈ Set.Icc (m₀ - r) (m₀ + r)) =
      Finset.univ.filter fun i ↦ |x i - m₀| ≤ r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc, abs_le]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmem := sampleMedian_mem_Icc_of_half_lt_card x (hset ▸ hcard)
  rw [Set.mem_Icc] at hmem
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform MAD bound below 50% contamination: if strictly more than `n / 2` coordinates satisfy
`|x i - m₀| ≤ r`, then `mad x ≤ 2 * r` independently of the remaining outliers. -/
theorem mad_le_of_half_lt_card {n : ℕ} (x : Fin n → ℝ) {m₀ r : ℝ}
    (hcard : n / 2 < (Finset.univ.filter fun i ↦ |x i - m₀| ≤ r).card) :
    mad x ≤ 2 * r := by
  have hmed := abs_sampleMedian_sub_le_of_half_lt_card x hcard
  have hsub : (Finset.univ.filter fun i ↦ |x i - m₀| ≤ r) ⊆
      Finset.univ.filter fun i ↦ |x i - sampleMedian x| ∈ Set.Icc 0 (2 * r) := by
    intro i hi
    have hxi : |x i - m₀| ≤ r := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]
    refine ⟨abs_nonneg _, ?_⟩
    calc |x i - sampleMedian x|
        = |(x i - m₀) - (sampleMedian x - m₀)| := by ring_nf
      _ ≤ |x i - m₀| + |sampleMedian x - m₀| := abs_sub _ _
      _ ≤ r + r := add_le_add hxi hmed
      _ = 2 * r := by ring
  have hcard' : n / 2 <
      (Finset.univ.filter fun i ↦ |x i - sampleMedian x| ∈ Set.Icc 0 (2 * r)).card :=
    lt_of_lt_of_le hcard (Finset.card_le_card hsub)
  exact (sampleMedian_mem_Icc_of_half_lt_card (fun i ↦ |x i - sampleMedian x|) hcard').2

/-- Uniform `madScale` bound below 50% contamination: `madScale x ≤ 2 * (14826 / 10000) * r`. -/
theorem madScale_le_of_half_lt_card {n : ℕ} (x : Fin n → ℝ) {m₀ r : ℝ}
    (hcard : n / 2 < (Finset.univ.filter fun i ↦ |x i - m₀| ≤ r).card) :
    madScale x ≤ 2 * (14826 / 10000 : ℝ) * r := by
  rw [madScale_def]
  have hmad := mad_le_of_half_lt_card x hcard
  linarith

private lemma card_filter_val_lt_half (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < n / 2).card = n / 2 := by
  let emb : Fin (n / 2) → Fin n := fun k ↦ ⟨k.val, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    ext
    simpa [emb] using congr_arg Fin.val h
  have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < n / 2) =
      Finset.univ.image emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    refine ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, ?_⟩
    rintro ⟨k, rfl⟩
    exact k.isLt
  rw [himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]

/-- Exact 50% location breakdown point of `sampleMedian`: for every `n ≥ 1` and `M : ℝ`, two
samples agreeing on `n / 2` coordinates (differing on `⌈n / 2⌉ = (n + 1) / 2` coordinates) can
have medians separated by at least `M`. -/
theorem exists_half_agree_median_breakdown {n : ℕ} (hn : 1 ≤ n) (M : ℝ) :
    ∃ x y : Fin n → ℝ,
      (Finset.univ.filter fun i ↦ x i = y i).card = n / 2 ∧
      M ≤ |sampleMedian x - sampleMedian y| := by
  set C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max M 0 := le_max_right M 0
    linarith
  have hMC : M ≤ C := by
    have : M ≤ max M 0 := le_max_left M 0
    linarith
  let x : Fin n → ℝ := fun _ ↦ 0
  let y : Fin n → ℝ := fun i ↦
    if i.val < n / 2 then 0
    else if ¬ Even n ∧ i.val = n / 2 then C
    else 2 * C
  have hy_mono : Monotone y := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    dsimp only [y]
    by_cases hi1 : i.val < n / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi1 h]
      split_ifs <;> first
        | exact le_rfl
        | exact hC_pos.le
        | exact mul_nonneg (by norm_num) hC_pos.le
    · have hj1 : ¬ (j.val < n / 2) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1, ite_eq_right_iff.mpr fun h ↦ absurd h hj1]
      by_cases hi2 : ¬ Even n ∧ i.val = n / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi2 h]
        split_ifs <;> first
          | exact le_rfl
          | exact le_mul_of_one_le_left hC_pos.le one_le_two
      · have hj2 : ¬ (¬ Even n ∧ j.val = n / 2) := fun ⟨he, hj_eq⟩ ↦ hi2 ⟨he, by omega⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2, ite_eq_right_iff.mpr fun h ↦ absurd h hj2]
  have hy_sort : y ∘ Tuple.sort y = y := by
    rw [Tuple.sort_eq_refl_iff_monotone.mpr hy_mono, Equiv.coe_refl, Function.comp_id]
  have hx_med : sampleMedian x = 0 := sampleMedian_const (by omega) 0
  have hy_med : sampleMedian y = C := by
    have h0 : n ≠ 0 := by omega
    by_cases he : Even n
    · have he_eq : n = 2 * (n / 2) := (Nat.two_mul_div_two_of_even he).symm
      have hk1 : y (Tuple.sort y ⟨n / 2 - 1, by omega⟩) = 0 := by
        have := congr_fun hy_sort ⟨n / 2 - 1, by omega⟩
        simp only [Function.comp_apply] at this
        rw [this]
        dsimp only [y]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      have hk2 : y (Tuple.sort y ⟨n / 2, by omega⟩) = 2 * C := by
        have := congr_fun hy_sort ⟨n / 2, by omega⟩
        simp only [Function.comp_apply] at this
        rw [this]
        dsimp only [y]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by simp [he])
      simp only [sampleMedian_def, h0, ↓reduceDIte, he, hk1, hk2]
      ring
    · have hk1 : y (Tuple.sort y ⟨n / 2, by omega⟩) = C := by
        have := congr_fun hy_sort ⟨n / 2, by omega⟩
        simp only [Function.comp_apply] at this
        rw [this]
        dsimp only [y]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨he, rfl⟩ h
      simp [sampleMedian_def, h0, he, hk1]
  refine ⟨x, y, ?_, ?_⟩
  · have hfilter : (Finset.univ.filter fun i : Fin n ↦ x i = y i) =
        Finset.univ.filter fun i : Fin n ↦ i.val < n / 2 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [x, y]
      split_ifs <;> constructor <;> intro h <;> first | assumption | linarith
    rw [hfilter, card_filter_val_lt_half]
  · rw [hx_med, hy_med, zero_sub, abs_neg, abs_of_pos hC_pos]
    exact hMC

/-- Exact 50% joint location and scale breakdown point: for every `n ≥ 2` and every `M : ℝ`,
there exist two samples `x y : Fin n → ℝ` agreeing on `n / 2` coordinates (differing on
`⌈n / 2⌉ = (n + 1) / 2` coordinates) such that `M ≤ |sampleMedian x - sampleMedian y|` and
`M ≤ madScale y`. -/
theorem exists_half_agree_breakdown {n : ℕ} (hn : 2 ≤ n) (M : ℝ) :
    ∃ x y : Fin n → ℝ,
      (Finset.univ.filter fun i ↦ x i = y i).card = n / 2 ∧
      M ≤ |sampleMedian x - sampleMedian y| ∧
      M ≤ madScale y := by
  set C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max M 0 := le_max_right M 0
    linarith
  have hMC : M ≤ C := by
    have : M ≤ max M 0 := le_max_left M 0
    linarith
  let x : Fin n → ℝ := fun _ ↦ 0
  let y : Fin n → ℝ := fun i ↦
    if i.val < n / 2 then 0
    else if ¬ Even n ∧ i.val = n / 2 then C
    else 2 * C
  have hy_mono : Monotone y := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    dsimp only [y]
    by_cases hi1 : i.val < n / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi1 h]
      split_ifs <;> first
        | exact le_rfl
        | exact hC_pos.le
        | exact mul_nonneg (by norm_num) hC_pos.le
    · have hj1 : ¬ (j.val < n / 2) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1, ite_eq_right_iff.mpr fun h ↦ absurd h hj1]
      by_cases hi2 : ¬ Even n ∧ i.val = n / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi2 h]
        split_ifs <;> first
          | exact le_rfl
          | exact le_mul_of_one_le_left hC_pos.le one_le_two
      · have hj2 : ¬ (¬ Even n ∧ j.val = n / 2) := fun ⟨he, hj_eq⟩ ↦ hi2 ⟨he, by omega⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2, ite_eq_right_iff.mpr fun h ↦ absurd h hj2]
  have hy_sort : y ∘ Tuple.sort y = y := by
    rw [Tuple.sort_eq_refl_iff_monotone.mpr hy_mono, Equiv.coe_refl, Function.comp_id]
  have hx_med : sampleMedian x = 0 := sampleMedian_const (by omega) 0
  have hy_med : sampleMedian y = C := by
    have h0 : n ≠ 0 := by omega
    by_cases he : Even n
    · have he_eq : n = 2 * (n / 2) := (Nat.two_mul_div_two_of_even he).symm
      have hk1 : y (Tuple.sort y ⟨n / 2 - 1, by omega⟩) = 0 := by
        have := congr_fun hy_sort ⟨n / 2 - 1, by omega⟩
        simp only [Function.comp_apply] at this
        rw [this]
        dsimp only [y]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      have hk2 : y (Tuple.sort y ⟨n / 2, by omega⟩) = 2 * C := by
        have := congr_fun hy_sort ⟨n / 2, by omega⟩
        simp only [Function.comp_apply] at this
        rw [this]
        dsimp only [y]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by simp [he])
      simp only [sampleMedian_def, h0, ↓reduceDIte, he, hk1, hk2]
      ring
    · have hk1 : y (Tuple.sort y ⟨n / 2, by omega⟩) = C := by
        have := congr_fun hy_sort ⟨n / 2, by omega⟩
        simp only [Function.comp_apply] at this
        rw [this]
        dsimp only [y]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨he, rfl⟩ h
      simp [sampleMedian_def, h0, he, hk1]
  have hdev : (fun i ↦ |y i - sampleMedian y|) = fun i ↦
      if ¬ Even n ∧ i.val = n / 2 then 0 else C := by
    ext i
    rw [hy_med]
    dsimp only [y]
    by_cases h1 : i.val < n / 2
    · have hnot : ¬ (¬ Even n ∧ i.val = n / 2) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        zero_sub, abs_neg, abs_of_pos hC_pos]
    · by_cases h2 : ¬ Even n ∧ i.val = n / 2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h, sub_self, abs_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        have hsub : 2 * C - C = C := by ring
        rw [hsub, abs_of_pos hC_pos]
  have hmad_y : mad y = C := by
    rw [mad_def, hdev]
    set d : Fin n → ℝ := fun i ↦ if ¬ Even n ∧ i.val = n / 2 then 0 else C
    by_cases he : Even n
    · have hd_const : d = fun _ ↦ C := by
        ext i
        dsimp only [d]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by simp [he])
      rw [hd_const]
      exact sampleMedian_const (by omega) C
    · let idx : Fin n := ⟨n / 2, by omega⟩
      let zeroIdx : Fin n := ⟨0, by omega⟩
      let σ : Equiv.Perm (Fin n) := Equiv.swap zeroIdx idx
      have hd_swap : d ∘ σ = fun i : Fin n ↦ if i.val = 0 then 0 else C := by
        ext i
        simp only [Function.comp_apply, d, σ]
        by_cases hi0 : i = zeroIdx
        · subst hi0
          simp [zeroIdx, idx, he]
        · have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have hswap : Equiv.swap zeroIdx idx i ≠ idx := by
            intro h
            have hi_eq : i = zeroIdx :=
              (Equiv.swap_apply_eq_iff.mp h).trans (Equiv.swap_apply_right zeroIdx idx)
            exact hi0 hi_eq
          have hswap' : (Equiv.swap zeroIdx idx i).val ≠ n / 2 :=
            fun h ↦ hswap (Fin.ext h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hswap',
            ite_eq_right_iff.mpr fun h ↦ absurd h hi0']
      have hd_swap_mono : Monotone (d ∘ σ) := by
        rw [hd_swap]
        intro i j hij
        have hij' : i.val ≤ j.val := hij
        dsimp only
        split_ifs <;> first | linarith [hC_pos] | (exfalso; push Not at *; omega)
      have hd_swap_sort : (d ∘ σ) ∘ Tuple.sort (d ∘ σ) = d ∘ σ := by
        rw [Tuple.sort_eq_refl_iff_monotone.mpr hd_swap_mono, Equiv.coe_refl, Function.comp_id]
      rw [← sampleMedian_comp_perm d σ]
      have h0 : n ≠ 0 := by omega
      have hk1 : d (σ (Tuple.sort (d ∘ σ) ⟨n / 2, by omega⟩)) = C := by
        have h1 := congr_fun hd_swap_sort ⟨n / 2, by omega⟩
        simp only [Function.comp_apply] at h1
        rw [h1, ← Function.comp_apply (f := d) (g := σ), hd_swap]
        exact ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega
      simp [sampleMedian_def, h0, he, hk1]
  refine ⟨x, y, ?_, ?_, ?_⟩
  · have hfilter : (Finset.univ.filter fun i : Fin n ↦ x i = y i) =
        Finset.univ.filter fun i : Fin n ↦ i.val < n / 2 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [x, y]
      split_ifs <;> constructor <;> intro h <;> first | assumption | linarith
    rw [hfilter, card_filter_val_lt_half]
  · rw [hx_med, hy_med, zero_sub, abs_neg, abs_of_pos hC_pos]
    exact hMC
  · rw [madScale_def, hmad_y]
    nlinarith

end MedianAndMad

/-! ### Spectral Projection onto the Positive Semidefinite Cone -/

section PsdProjection

/-- Symmetric part `(1 / 2) • (M + Mᵀ)` of a real square matrix. -/
noncomputable def symmPart {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

theorem symmPart_def {n : Type*} (M : Matrix n n ℝ) :
    symmPart M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

@[simp, grind =]
theorem symmPart_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    symmPart M i j = (M i j + M j i) / 2 := by
  simp [symmPart_def, div_eq_inv_mul]

/-- `symmPart M` is symmetric. -/
@[simp]
theorem isSymm_symmPart {n : Type*} (M : Matrix n n ℝ) : (symmPart M).IsSymm := by
  ext i j
  simp [add_comm]

/-- `symmPart M` is Hermitian over `ℝ`. -/
theorem isHermitian_symmPart {n : Type*} (M : Matrix n n ℝ) : (symmPart M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmPart M)

/-- A symmetric matrix equals its own symmetric part. -/
theorem symmPart_eq_self_of_isSymm {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    symmPart M = M := by
  ext i j
  simp [hM.apply i j]

/-- `symmPart M = M` if and only if `M` is symmetric. -/
@[simp]
theorem symmPart_eq_self_iff {n : Type*} {M : Matrix n n ℝ} :
    symmPart M = M ↔ M.IsSymm :=
  ⟨fun h ↦ h ▸ isSymm_symmPart M, symmPart_eq_self_of_isSymm⟩

/-- Squared Frobenius norm `‖M‖_F² = ∑_{i, j} M_{i,j}²`. -/
def frobeniusNormSq {n : Type*} [Fintype n] (M : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, M i j ^ 2

theorem frobeniusNormSq_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    frobeniusNormSq M = ∑ i : n, ∑ j : n, M i j ^ 2 := by rfl

theorem frobeniusNormSq_apply {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    frobeniusNormSq M = ∑ i : n, ∑ j : n, M i j ^ 2 := by rfl

/-- Squared Frobenius norm equals `tr(Mᵀ M)`. -/
theorem frobeniusNormSq_eq_trace_transpose_mul_self {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    frobeniusNormSq M = Matrix.trace (Mᵀ * M) := by
  rw [frobeniusNormSq_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag, Matrix.mul_apply, sq]

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobeniusNormSq M = 0` if and only if `M = 0`. -/
@[simp]
theorem frobeniusNormSq_eq_zero_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    frobeniusNormSq M = 0 ↔ M = 0 := by
  rw [frobeniusNormSq_def]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 : ∀ a ∈ (Finset.univ : Finset n), ∑ b : n, M a b ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (M a b)).mp h
  have h2 : ∀ b ∈ (Finset.univ : Finset n), M i b ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (M i b)).mp (h1 i (Finset.mem_univ i))
  exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))

private lemma frobeniusNormSq_sub_eq_add_symmPart {n : Type*} [Fintype n]
    {M S : Matrix n n ℝ} (hS : S.IsSymm) :
    frobeniusNormSq (M - S) =
      frobeniusNormSq (M - symmPart M) + frobeniusNormSq (symmPart M - S) := by
  have horth : ∑ i : n, ∑ j : n, (M - symmPart M) i j * (symmPart M - S) i j = 0 := by
    have hswap : (∑ i : n, ∑ j : n, (M - symmPart M) i j * (symmPart M - S) i j) =
        -(∑ i : n, ∑ j : n, (M - symmPart M) i j * (symmPart M - S) i j) := by
      conv_lhs => rw [Finset.sum_comm]
      refine eq_neg_iff_add_eq_zero.mpr ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Matrix.sub_apply, symmPart_apply]
      rw [hS.apply i j]
      ring
    linarith
  simp only [frobeniusNormSq_def]
  have hexp : ∀ i j : n, (M - S) i j ^ 2 =
      (M - symmPart M) i j ^ 2 + (symmPart M - S) i j ^ 2 +
        2 * ((M - symmPart M) i j * (symmPart M - S) i j) := by
    intro i j
    simp only [Matrix.sub_apply]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral projection of a real square matrix onto the positive semidefinite cone: symmetrize
`S = (M + Mᵀ) / 2 = U Λ Uᵀ` and clip negative eigenvalues to `0`, returning `U max(Λ, 0) Uᵀ`. -/
noncomputable def psdProject (M : Matrix n n ℝ) : Matrix n n ℝ :=
  let hS := isHermitian_symmPart M
  let U : Matrix n n ℝ := (hS.eigenvectorUnitary : Matrix n n ℝ)
  let D : Matrix n n ℝ := Matrix.diagonal fun i ↦ max (hS.eigenvalues i) 0
  U * D * Uᵀ

theorem psdProject_def (M : Matrix n n ℝ) :
    psdProject M =
      (isHermitian_symmPart M).eigenvectorUnitary.1 *
        Matrix.diagonal (fun i ↦ max ((isHermitian_symmPart M).eigenvalues i) 0) *
        ((isHermitian_symmPart M).eigenvectorUnitary : Matrix n n ℝ)ᵀ := by rfl

@[simp, grind =]
theorem psdProject_apply (M : Matrix n n ℝ) (i j : n) :
    psdProject M i j =
      ∑ k : n, ((isHermitian_symmPart M).eigenvectorUnitary : Matrix n n ℝ) i k *
        max ((isHermitian_symmPart M).eigenvalues k) 0 *
        ((isHermitian_symmPart M).eigenvectorUnitary : Matrix n n ℝ) j k := by
  simp [psdProject_def, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

private lemma unitary_coe_transpose_mul_self (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self U

private lemma unitary_coe_mul_transpose_self (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self U

private lemma frobeniusNormSq_conj_unitary (U : Matrix.unitaryGroup n ℝ) (A : Matrix n n ℝ) :
    frobeniusNormSq ((U : Matrix n n ℝ)ᵀ * A * (U : Matrix n n ℝ)) = frobeniusNormSq A := by
  set Um : Matrix n n ℝ := (U : Matrix n n ℝ)
  have hUUt : Um * Umᵀ = 1 := unitary_coe_mul_transpose_self U
  rw [frobeniusNormSq_eq_trace_transpose_mul_self, frobeniusNormSq_eq_trace_transpose_mul_self]
  have hprod : (Umᵀ * A * Um)ᵀ * (Umᵀ * A * Um) = Umᵀ * (Aᵀ * A) * Um := by
    calc (Umᵀ * A * Um)ᵀ * (Umᵀ * A * Um)
        = (Umᵀ * Aᵀ * Um) * (Umᵀ * A * Um) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Umᵀ * Aᵀ * (Um * Umᵀ) * A * Um := by simp [Matrix.mul_assoc]
      _ = Umᵀ * (Aᵀ * A) * Um := by simp [hUUt, Matrix.mul_assoc]
  rw [hprod, Matrix.mul_assoc (Umᵀ), Matrix.trace_mul_comm,
    Matrix.mul_assoc (Aᵀ * A), hUUt, Matrix.mul_one]

/-- The spectral PSD projection `psdProject M` is positive semidefinite. -/
theorem posSemidef_psdProject (M : Matrix n n ℝ) : (psdProject M).PosSemidef := by
  set hS := isHermitian_symmPart M
  set U : Matrix n n ℝ := (hS.eigenvectorUnitary : Matrix n n ℝ)
  set D : Matrix n n ℝ := Matrix.diagonal fun i ↦ max (hS.eigenvalues i) 0
  have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ le_max_right _ _
  have hproj : psdProject M = U * D * Uᴴ := by
    rw [psdProject_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hproj]
  exact hD.mul_mul_conjTranspose_same U

/-- The spectral PSD projection `psdProject M` is symmetric. -/
theorem isSymm_psdProject (M : Matrix n n ℝ) : (psdProject M).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_psdProject M).isHermitian

/-- Fixed-point characterization: `psdProject M = M` if and only if `M` is positive
semidefinite. -/
@[simp]
theorem psdProject_eq_self_iff {M : Matrix n n ℝ} :
    psdProject M = M ↔ M.PosSemidef := by
  refine ⟨fun h ↦ h ▸ posSemidef_psdProject M, fun hM ↦ ?_⟩
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hS_eq : symmPart M = M := symmPart_eq_self_of_isSymm hsymm
  set hS := isHermitian_symmPart M
  set U := hS.eigenvectorUnitary
  set Um : Matrix n n ℝ := (U : Matrix n n ℝ)
  have hdiag : Umᵀ * symmPart M * Um = Matrix.diagonal hS.eigenvalues := by
    have h := hS.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa [Um, Function.comp_def] using h
  have hS_psd : (symmPart M).PosSemidef := by rwa [hS_eq]
  have hdiag_psd : (Matrix.diagonal hS.eigenvalues).PosSemidef := by
    rw [← hdiag]
    simpa [Um] using hS_psd.conjTranspose_mul_mul_same Um
  have heig_nonneg : ∀ i, 0 ≤ hS.eigenvalues i :=
    Matrix.posSemidef_diagonal_iff.mp hdiag_psd
  have hmax : (fun i ↦ max (hS.eigenvalues i) 0) = hS.eigenvalues := by
    ext i
    exact max_eq_left (heig_nonneg i)
  have hspec : symmPart M = Um * Matrix.diagonal hS.eigenvalues * Umᵀ := by
    have h := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa [Um, Function.comp_def] using h
  rw [psdProject_def]
  change Um * Matrix.diagonal (fun i ↦ max (hS.eigenvalues i) 0) * Umᵀ = M
  rw [hmax, ← hspec, hS_eq]

/-- Idempotence of the spectral PSD projection: `psdProject (psdProject M) = psdProject M`. -/
@[simp]
theorem psdProject_psdProject (M : Matrix n n ℝ) :
    psdProject (psdProject M) = psdProject M :=
  psdProject_eq_self_iff.mpr (posSemidef_psdProject M)

/-- Frobenius-norm optimality of `psdProject` onto the positive semidefinite cone (Higham 1988):
for every real matrix `M` and every positive semidefinite matrix `S`,
`‖M - psdProject M‖_F² ≤ ‖M - S‖_F²`. -/
theorem frobeniusNormSq_sub_psdProject_le (M : Matrix n n ℝ) {S : Matrix n n ℝ}
    (hS : S.PosSemidef) :
    frobeniusNormSq (M - psdProject M) ≤ frobeniusNormSq (M - S) := by
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  rw [frobeniusNormSq_sub_eq_add_symmPart (isSymm_psdProject M),
    frobeniusNormSq_sub_eq_add_symmPart hS_symm]
  gcongr
  set hA := isHermitian_symmPart M
  set U := hA.eigenvectorUnitary
  set Um : Matrix n n ℝ := (U : Matrix n n ℝ)
  set D : Matrix n n ℝ := Matrix.diagonal fun i ↦ max (hA.eigenvalues i) 0
  set B : Matrix n n ℝ := Umᵀ * S * Um
  have hUtU : Umᵀ * Um = 1 := unitary_coe_transpose_mul_self U
  have hdiag : Umᵀ * symmPart M * Um = Matrix.diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa [Um, Function.comp_def] using h
  have hproj_conj : Umᵀ * psdProject M * Um = D := by
    have hp : psdProject M = Um * D * Umᵀ := by rw [psdProject_def]
    calc Umᵀ * psdProject M * Um
        = (Umᵀ * Um) * D * (Umᵀ * Um) := by simp [hp, Matrix.mul_assoc]
      _ = D := by simp [hUtU]
  have hB_psd : B.PosSemidef := by
    simpa [B, Um] using hS.conjTranspose_mul_mul_same Um
  rw [← frobeniusNormSq_conj_unitary U (symmPart M - psdProject M),
    ← frobeniusNormSq_conj_unitary U (symmPart M - S)]
  have hsub1 : Umᵀ * (symmPart M - psdProject M) * Um = Matrix.diagonal hA.eigenvalues - D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiag, hproj_conj]
  have hsub2 : Umᵀ * (symmPart M - S) * Um = Matrix.diagonal hA.eigenvalues - B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiag]
  rw [hsub1, hsub2]
  simp only [frobeniusNormSq_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hBii : 0 ≤ B i i := hB_psd.diag_nonneg
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, D]
    rcases le_total 0 (hA.eigenvalues i) with hpos | hneg
    · rw [max_eq_left hpos, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [max_eq_right hneg, sub_zero]
      nlinarith
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, D, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _

end PsdProjection

end Papers.arxiv_2603_08158
