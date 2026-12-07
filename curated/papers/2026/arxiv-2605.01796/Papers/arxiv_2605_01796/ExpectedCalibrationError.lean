module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Martin-Maroto, Nabil Abderrahaman,
   Gonzalo G. de Polavieja, "Beyond ECE: Calibrated Size Ratio, Risk Assessment, and
   Confidence-Weighted Metrics", arXiv:2605.01796 (v1), https://arxiv.org/abs/2605.01796v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01796.CalibratedSizeRatio

/-!
# Expected Calibration Error, Fine-Binning Limit, and Independence from Calibrated Size Ratio

Bin-based calibration definitions, equivalent indicator-sum representation, fine-binning limit, and
orthogonality between Expected Calibration Error (`ece`) and Calibrated Size Ratio
(`calibratedSizeRatio`) (`arXiv:2605.01796v1`):

- Bin sample sets (`binSamples`), within-bin empirical accuracy (`binAcc`), within-bin mean
  confidence (`binConf`), interval bin partitions (`IsIntervalBinPartition`), equal-width bins
  (`equalWidthBin`), and Expected Calibration Error (`ece`).
- Equivalent unnormalized indicator-sum identity
  $\mathrm{ECE} = \frac{1}{N} \sum_{m=1}^M \left|\sum_{i \in B_m} (\mathbf{1}[\hat{y}_i = y_i] -
  \mathrm{conf}_i)\right|$.
- Finite-support stabilization of equal-width `ece` as $M \to \infty$: for sufficiently large $M$,
  equal-width `ece` coincides with the pointwise fiber discrepancy, so
  $\lim_{M \to \infty} \mathrm{ECE}_M = 0$ is equivalent to `IsPerfectlyPointwiseCalibrated`, and
  implies $\mathrm{CSR} = 1$ under strict confidence assignments ($\mathrm{conf}_i < 1$).
- Orthogonality of `ece` and `calibratedSizeRatio`: on any finite dataset with at least one
  misclassified sample and any partition of $[0, 1]$, for every $\Lambda > 0$ there exists a strict
  confidence assignment with $\mathrm{ECE} < \frac{1}{N}$ and $\mathrm{CSR} > \Lambda$.
- Zero-`ece` profiles at opposite informativeness extremes: both the flat empirical-accuracy
  profile $\mathrm{conf}_i = \bar{p}$ (which is also perfectly pointwise calibrated) and the oracle
  profile $\mathrm{conf}_i = \mathbf{1}[\hat{y}_i = y_i]$ achieve $\mathrm{ECE} = 0$.

## Main declarations

- `Papers.arxiv_2605_01796.binSamples`, `Papers.arxiv_2605_01796.binAcc`,
  `Papers.arxiv_2605_01796.binConf`
- `Papers.arxiv_2605_01796.IsIntervalBinPartition`, `Papers.arxiv_2605_01796.equalWidthBin`,
  `Papers.arxiv_2605_01796.isIntervalBinPartition_equalWidthBin`,
  `Papers.arxiv_2605_01796.abs_sub_le_of_mem_equalWidthBin`
- `Papers.arxiv_2605_01796.ece`, `Papers.arxiv_2605_01796.ece_eq_sum_abs_indicator_sub`
- `Papers.arxiv_2605_01796.eventually_ece_equalWidthBin_eq_pointwise`,
  `Papers.arxiv_2605_01796.tendsto_ece_equalWidthBin_zero_iff_perfectPointwiseCalibration`,
  `Papers.arxiv_2605_01796.calibratedSizeRatio_eq_one_of_tendsto_ece_equalWidthBin_zero`,
  `Papers.arxiv_2605_01796.calibratedSizeRatio_eq_one_of_eventually_ece_equalWidthBin_eq_zero`
- `Papers.arxiv_2605_01796.ece_le_sum_abs_sub_of_partition`,
  `Papers.arxiv_2605_01796.exists_strictConf_ece_lt_inv_card_and_csr_gt`,
  `Papers.arxiv_2605_01796.exists_strictConf_ece_equalWidthBin_lt_inv_card_and_csr_gt`
- `Papers.arxiv_2605_01796.flat_ece_eq_zero`,
  `Papers.arxiv_2605_01796.flat_isPerfectlyPointwiseCalibrated`,
  `Papers.arxiv_2605_01796.oracle_ece_eq_zero`,
  `Papers.arxiv_2605_01796.oracle_ece_equalWidthBin_eq_zero`

## Source correspondence

- `BeyondECE.tex`, Independence of ECE from CSR and cwA (lines 317--326)
- `BeyondECE.tex`, Empirical accuracy and confidence in a bin (lines 513--531) and Definition
  `\label{def:ece_bins}` (lines 536--540)
- `BeyondECE.tex`, Proposition `\label{theorem:ECE_from_indicator}` (lines 546--556)
- `BeyondECE.tex`, Proposition `\label{theorem:bin_size_zero_and_ECE_zero_is_CSR_one}`
  (lines 619--624)
- `BeyondECE.tex`, Proposition `\label{theorem:csr_and_ece_ortogonality}` (lines 631--652)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01796

/-! ### Bin statistics, equal-width partitions, and Expected Calibration Error -/

section BinDefinitions

/-- Finite set of sample indices $\{i \in \mathcal{D} : \mathrm{conf}_i \in B\}$ whose assigned
confidence lies in the bin `B`. -/
noncomputable def binSamples {ι : Type*} [Fintype ι] (conf : ι → ℝ) (B : Set ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ conf i ∈ B

@[simp]
lemma mem_binSamples {ι : Type*} [Fintype ι] {conf : ι → ℝ} {B : Set ℝ} {i : ι} :
    i ∈ binSamples conf B ↔ conf i ∈ B := by
  classical simp [binSamples]

/-- Empirical accuracy $\mathrm{acc}(B) = \frac{1}{|B|} \sum_{i \in B} \mathbf{1}[\hat{y}_i = y_i]$
among samples whose confidence falls in `B`. -/
noncomputable def binAcc {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ)
    (B : Set ℝ) : ℝ :=
  (∑ i ∈ binSamples conf B, correctInd y yHat i) / ((binSamples conf B).card : ℝ)

lemma binAcc_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (B : Set ℝ) :
    binAcc y yHat conf B =
      (∑ i ∈ binSamples conf B, correctInd y yHat i) / ((binSamples conf B).card : ℝ) := by rfl

/-- Empirical mean confidence $\mathrm{conf}(B) = \frac{1}{|B|} \sum_{i \in B} \mathrm{conf}_i$
among samples whose confidence falls in `B`. -/
noncomputable def binConf {ι : Type*} [Fintype ι] (conf : ι → ℝ) (B : Set ℝ) : ℝ :=
  (∑ i ∈ binSamples conf B, conf i) / ((binSamples conf B).card : ℝ)

lemma binConf_def {ι : Type*} [Fintype ι] (conf : ι → ℝ) (B : Set ℝ) :
    binConf conf B = (∑ i ∈ binSamples conf B, conf i) / ((binSamples conf B).card : ℝ) := by rfl

/-- Partition of the confidence interval $[0, 1]$ into $M$ pairwise disjoint bins
$B_0, \ldots, B_{M-1} \subseteq [0, 1]$ whose union equals $[0, 1]$. -/
def IsIntervalBinPartition {M : ℕ} (B : Fin M → Set ℝ) : Prop :=
  (∀ m, B m ⊆ Set.Icc 0 1) ∧ (Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂)) ∧
    (⋃ m, B m) = Set.Icc 0 1

@[simp]
lemma isIntervalBinPartition_iff {M : ℕ} (B : Fin M → Set ℝ) :
    IsIntervalBinPartition B ↔
      (∀ m, B m ⊆ Set.Icc 0 1) ∧ (Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂)) ∧
        (⋃ m, B m) = Set.Icc 0 1 := by rfl

/-- The $m$-th equal-width bin of $[0, 1]$ in an $M$-bin partition:
$[\frac{m}{M}, \frac{m+1}{M})$ when $m + 1 < M$, and $[\frac{M-1}{M}, 1]$ for the top bin
$m + 1 = M$. -/
noncomputable def equalWidthBin (M : ℕ) (m : Fin M) : Set ℝ :=
  if (m : ℕ) + 1 < M then Set.Ico ((m : ℝ) / (M : ℝ)) (((m : ℝ) + 1) / (M : ℝ))
  else Set.Icc ((m : ℝ) / (M : ℝ)) 1

lemma equalWidthBin_def (M : ℕ) (m : Fin M) :
    equalWidthBin M m =
      if (m : ℕ) + 1 < M then Set.Ico ((m : ℝ) / (M : ℝ)) (((m : ℝ) + 1) / (M : ℝ))
      else Set.Icc ((m : ℝ) / (M : ℝ)) 1 := by rfl

private lemma mem_equalWidthBin_bounds {M : ℕ} (hM : 0 < M) {m : Fin M} {x : ℝ}
    (hx : x ∈ equalWidthBin M m) :
    (m : ℝ) / (M : ℝ) ≤ x ∧ x ≤ ((m : ℝ) + 1) / (M : ℝ) := by
  rw [equalWidthBin_def] at hx
  by_cases hlt : (m : ℕ) + 1 < M
  · simp only [hlt, ↓reduceIte, Set.mem_Ico] at hx; exact ⟨hx.1, hx.2.le⟩
  · simp only [hlt, ↓reduceIte, Set.mem_Icc] at hx
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hcast : (m : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (by omega : (m : ℕ) + 1 = M)
    have htop : ((m : ℝ) + 1) / (M : ℝ) = 1 := by rw [hcast, div_self hM_ne]
    exact ⟨hx.1, htop.symm ▸ hx.2⟩

private lemma disjoint_equalWidthBin_of_lt {M : ℕ} (hM : 0 < M) {m₁ m₂ : Fin M}
    (hlt_idx : (m₁ : ℕ) < (m₂ : ℕ)) :
    Disjoint (equalWidthBin M m₁) (equalWidthBin M m₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlt_M : (m₁ : ℕ) + 1 < M := by omega
  rw [equalWidthBin_def] at hx₁; simp only [hlt_M, ↓reduceIte, Set.mem_Ico] at hx₁
  have hle_idx : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (by omega : (m₁ : ℕ) + 1 ≤ (m₂ : ℕ))
  linarith [hx₁.2, (mem_equalWidthBin_bounds hM hx₂).1,
    div_le_div_of_nonneg_right hle_idx hM_pos.le]

/-- For every positive bin count $M > 0$, `equalWidthBin M` forms a pairwise disjoint partition of
$[0, 1]$. -/
theorem isIntervalBinPartition_equalWidthBin {M : ℕ} (hM : 0 < M) :
    IsIntervalBinPartition (equalWidthBin M) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsub : ∀ m : Fin M, equalWidthBin M m ⊆ Set.Icc 0 1 := fun m x hx ↦ by
    obtain ⟨hx1, hx2⟩ := mem_equalWidthBin_bounds hM hx
    have hlow : (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) := by positivity
    have hhigh : ((m : ℝ) + 1) / (M : ℝ) ≤ 1 :=
      (div_le_one hM_pos).mpr (by exact_mod_cast (m.isLt : (m : ℕ) + 1 ≤ M))
    exact ⟨hlow.trans hx1, hx2.trans hhigh⟩
  refine ⟨hsub, fun m₁ m₂ hm ↦ ?_, Set.Subset.antisymm (Set.iUnion_subset hsub) fun x hx ↦ ?_⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm) with hlt | hgt
    · exact disjoint_equalWidthBin_of_lt hM hlt
    · exact (disjoint_equalWidthBin_of_lt hM hgt).symm
  · rw [Set.mem_iUnion]
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · let mTop : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      have hnlt : ¬ ((mTop : ℕ) + 1 < M) := by dsimp only [mTop]; omega
      refine ⟨mTop, ?_⟩; rw [equalWidthBin_def]; simp only [hnlt, ↓reduceIte, Set.mem_Icc]
      exact ⟨(div_le_one hM_pos).mpr (by exact_mod_cast mTop.isLt.le), le_rfl⟩
    · have hxM_nonneg : 0 ≤ x * (M : ℝ) := mul_nonneg hx.1 hM_pos.le
      have hxM_lt : x * (M : ℝ) < (M : ℝ) := by nlinarith
      let k : ℕ := ⌊x * (M : ℝ)⌋₊
      have hk_le : (k : ℝ) ≤ x * (M : ℝ) := Nat.floor_le hxM_nonneg
      have hk_gt : x * (M : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (x * (M : ℝ))
      let m : Fin M := ⟨k, Nat.cast_lt.mp (hk_le.trans_lt hxM_lt)⟩
      refine ⟨m, ?_⟩; rw [equalWidthBin_def]
      by_cases hlt : (m : ℕ) + 1 < M
      · simp only [hlt, ↓reduceIte, Set.mem_Ico]
        exact ⟨(div_le_iff₀ hM_pos).mpr hk_le, (lt_div_iff₀ hM_pos).mpr hk_gt⟩
      · simp only [hlt, ↓reduceIte, Set.mem_Icc]
        exact ⟨(div_le_iff₀ hM_pos).mpr hk_le, hx_lt.le⟩

/-- Any two points lying in the same equal-width bin of an $M$-bin partition ($M > 0$) are at
distance at most $1 / M$. -/
theorem abs_sub_le_of_mem_equalWidthBin {M : ℕ} (hM : 0 < M) {m : Fin M} {x y : ℝ}
    (hx : x ∈ equalWidthBin M m) (hy : y ∈ equalWidthBin M m) :
    |x - y| ≤ 1 / (M : ℝ) := by
  obtain ⟨hx1, hx2⟩ := mem_equalWidthBin_bounds hM hx
  obtain ⟨hy1, hy2⟩ := mem_equalWidthBin_bounds hM hy
  have hwidth : ((m : ℝ) + 1) / (M : ℝ) - (m : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
  rw [abs_le]; constructor <;> linarith

/-- Expected Calibration Error
$\mathrm{ECE} = \sum_{m=1}^M \frac{|B_m|}{N} |\mathrm{acc}(B_m) - \mathrm{conf}(B_m)|$ with
respect to an $M$-bin family `B`. -/
noncomputable def ece {ι κ : Type*} [Fintype ι] {M : ℕ} (B : Fin M → Set ℝ)
    (y yHat : ι → κ) (conf : ι → ℝ) : ℝ :=
  ∑ m : Fin M, (((binSamples conf (B m)).card : ℝ) / (Fintype.card ι : ℝ)) *
    |binAcc y yHat conf (B m) - binConf conf (B m)|

lemma ece_def {ι κ : Type*} [Fintype ι] {M : ℕ} (B : Fin M → Set ℝ)
    (y yHat : ι → κ) (conf : ι → ℝ) :
    ece B y yHat conf =
      ∑ m : Fin M, (((binSamples conf (B m)).card : ℝ) / (Fintype.card ι : ℝ)) *
        |binAcc y yHat conf (B m) - binConf conf (B m)| := by rfl

/-- Expected Calibration Error is always nonnegative. -/
theorem ece_nonneg {ι κ : Type*} [Fintype ι] {M : ℕ} (B : Fin M → Set ℝ)
    (y yHat : ι → κ) (conf : ι → ℝ) :
    0 ≤ ece B y yHat conf := by
  rw [ece_def]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)

/-- Equivalent unnormalized indicator-sum representation of Expected Calibration Error:
$\mathrm{ECE} = \frac{1}{N} \sum_{m=1}^M \left|\sum_{i \in B_m} (\mathbf{1}[\hat{y}_i = y_i] -
\mathrm{conf}_i)\right|$. -/
theorem ece_eq_sum_abs_indicator_sub {ι κ : Type*} [Fintype ι] {M : ℕ}
    (B : Fin M → Set ℝ) (y yHat : ι → κ) (conf : ι → ℝ) :
    ece B y yHat conf =
      (1 / (Fintype.card ι : ℝ)) *
        ∑ m : Fin M, |∑ i ∈ binSamples conf (B m), (correctInd y yHat i - conf i)| := by
  rw [ece_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hS : (binSamples conf (B m)).Nonempty
  · have hk_pos : (0 : ℝ) < ((binSamples conf (B m)).card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    rw [binAcc_def, binConf_def, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hk_pos]
    field_simp [hk_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

end BinDefinitions

/-! ### Fine-binning limit of equal-width Expected Calibration Error -/

section FineBinningLimit

/-- On any finite dataset with $\mathrm{conf}_i \in [0, 1]$, for all sufficiently large bin counts
$M$, distinct attained confidence values lie in distinct equal-width bins, so
`ece (equalWidthBin M)` equals the pointwise fiber calibration error. -/
theorem eventually_ece_equalWidthBin_eq_pointwise {ι κ : Type*} [Fintype ι]
    {y yHat : ι → κ} {conf : ι → ℝ} (hconf : IsConfidenceAssignment conf) :
    ∀ᶠ M : ℕ in Filter.atTop,
      ece (equalWidthBin M) y yHat conf =
        (1 / (Fintype.card ι : ℝ)) * ∑ c ∈ Finset.univ.image conf,
          |∑ i ∈ confFiber conf c, (correctInd y yHat i - c)| := by
  let C : Finset ℝ := Finset.univ.image conf
  let P : Finset (ℝ × ℝ) := (C ×ˢ C).filter fun p ↦ p.1 ≠ p.2
  let sepBound : ℝ := 1 + ∑ p ∈ P, (1 : ℝ) / |p.1 - p.2|
  let M₀ : ℕ := ⌊sepBound⌋₊ + 1
  rw [Filter.eventually_atTop]
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := by omega
  have hsep_lt_M : sepBound < (M : ℝ) := by
    have h1 : sepBound < (M₀ : ℝ) := by dsimp only [M₀]; push_cast; exact Nat.lt_floor_add_one _
    exact h1.trans_le (Nat.cast_le.mpr hM)
  have hbin_const : ∀ {m : Fin M} {i₁ i₂ : ι},
      i₁ ∈ binSamples conf (equalWidthBin M m) →
      i₂ ∈ binSamples conf (equalWidthBin M m) → conf i₁ = conf i₂ := by
    intro m i₁ i₂ hi₁ hi₂; by_contra hne
    have hdist_le : |conf i₁ - conf i₂| ≤ 1 / (M : ℝ) :=
      abs_sub_le_of_mem_equalWidthBin hM_pos (mem_binSamples.mp hi₁) (mem_binSamples.mp hi₂)
    have hp_mem : (conf i₁, conf i₂) ∈ P := by
      simp only [P, C, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨⟨⟨i₁, rfl⟩, ⟨i₂, rfl⟩⟩, hne⟩
    have hinv_le : (1 : ℝ) / |conf i₁ - conf i₂| ≤ ∑ p ∈ P, (1 : ℝ) / |p.1 - p.2| :=
      Finset.single_le_sum (f := fun p : ℝ × ℝ ↦ (1 : ℝ) / |p.1 - p.2|)
        (fun _ _ ↦ div_nonneg zero_le_one (abs_nonneg _)) hp_mem
    have hlt_sep : (1 : ℝ) / |conf i₁ - conf i₂| < sepBound := by dsimp only [sepBound]; linarith
    have habs_pos : 0 < |conf i₁ - conf i₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    linarith [(div_lt_iff₀ habs_pos).mp (hlt_sep.trans hsep_lt_M),
      (le_div_iff₀ hM_real_pos).mp hdist_le]
  have hpart := isIntervalBinPartition_equalWidthBin hM_pos
  rw [ece_eq_sum_abs_indicator_sub]; congr 1; classical
  let activeBins : Finset (Fin M) :=
    Finset.univ.filter fun m ↦ (binSamples conf (equalWidthBin M m)).Nonempty
  rw [← Finset.sum_subset (Finset.subset_univ activeBins) fun m _ hm ↦ by
    simp only [activeBins, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rw [Finset.not_nonempty_iff_eq_empty.mp hm, Finset.sum_empty, abs_zero]]
  refine Finset.sum_bij (fun m hm ↦ conf (Finset.mem_filter.mp hm).2.choose)
    (fun _ _ ↦ Finset.mem_image_of_mem conf (Finset.mem_univ _)) ?_ ?_ ?_
  · intro m₁ hm₁ m₂ hm₂ heq; by_contra hm_ne
    have hc₁ : conf (Finset.mem_filter.mp hm₁).2.choose ∈ equalWidthBin M m₁ :=
      mem_binSamples.mp (Finset.mem_filter.mp hm₁).2.choose_spec
    have hc₂ : conf (Finset.mem_filter.mp hm₁).2.choose ∈ equalWidthBin M m₂ :=
      heq.symm ▸ mem_binSamples.mp (Finset.mem_filter.mp hm₂).2.choose_spec
    exact Set.disjoint_left.mp (hpart.2.1 hm_ne) hc₁ hc₂
  · intro c hc
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hc
    have hc_Icc : conf i₀ ∈ Set.Icc (0 : ℝ) 1 := (isConfidenceAssignment_iff conf).mp hconf i₀
    rw [← hpart.2.2, Set.mem_iUnion] at hc_Icc; obtain ⟨m, hm_mem⟩ := hc_Icc
    have hi₀_bin : i₀ ∈ binSamples conf (equalWidthBin M m) := mem_binSamples.mpr hm_mem
    have hm_active : m ∈ activeBins := Finset.mem_filter.mpr ⟨Finset.mem_univ m, ⟨i₀, hi₀_bin⟩⟩
    exact ⟨m, hm_active, hbin_const (Finset.mem_filter.mp hm_active).2.choose_spec hi₀_bin⟩
  · intro m hm
    let i_m := (Finset.mem_filter.mp hm).2.choose
    have hi_m : i_m ∈ binSamples conf (equalWidthBin M m) := (Finset.mem_filter.mp hm).2.choose_spec
    have hset_eq : binSamples conf (equalWidthBin M m) = confFiber conf (conf i_m) := by
      ext i; simp only [mem_binSamples, mem_confFiber]
      exact ⟨fun hi ↦ hbin_const (mem_binSamples.mpr hi) hi_m,
        fun hi ↦ hi.symm ▸ mem_binSamples.mp hi_m⟩
    congr 1; exact Finset.sum_congr hset_eq fun i hi ↦ by rw [mem_confFiber.mp hi]

/-- On a nonempty finite dataset with $\mathrm{conf}_i \in [0, 1]$, convergence of the $M$-bin
equal-width Expected Calibration Error to $0$ as $M \to \infty$ is equivalent to perfect pointwise
calibration. -/
theorem tendsto_ece_equalWidthBin_zero_iff_perfectPointwiseCalibration {ι κ : Type*} [Fintype ι]
    [Nonempty ι] {y yHat : ι → κ} {conf : ι → ℝ} (hconf : IsConfidenceAssignment conf) :
    Filter.Tendsto (fun M : ℕ ↦ ece (equalWidthBin M) y yHat conf) Filter.atTop (nhds 0) ↔
      IsPerfectlyPointwiseCalibrated y yHat conf := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hev := eventually_ece_equalWidthBin_eq_pointwise (y := y) (yHat := yHat) hconf
  rw [Filter.tendsto_congr' hev, tendsto_const_nhds_iff,
    isPerfectlyPointwiseCalibrated_iff_fiber_sum]
  refine ⟨fun hzero ↦ ⟨hconf, fun c ↦ ?_⟩, fun ⟨_, hfib⟩ ↦ ?_⟩
  · have hsum_zero :
        ∑ d ∈ Finset.univ.image conf, |∑ i ∈ confFiber conf d, (correctInd y yHat i - d)| = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (one_div_ne_zero hN_pos.ne')
    by_cases hc : c ∈ Finset.univ.image conf
    · have hsub_zero := abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum_zero c hc)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_eq_zero] at hsub_zero
      linarith
    · have hemp : confFiber conf c = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        hc (mem_confFiber.mp hi ▸ Finset.mem_image_of_mem conf (Finset.mem_univ i))
      simp [hemp]
  · rw [Finset.sum_eq_zero fun c _ ↦ ?_, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hfib c, mul_comm c]; simp

/-- As equal-width bin size $1 / M$ tends to $0$ ($M \to \infty$), vanishing Expected Calibration
Error under a strict confidence assignment ($\mathrm{conf}_i \in [0, 1)$) implies
$\mathrm{CSR} = 1$. -/
theorem calibratedSizeRatio_eq_one_of_tendsto_ece_equalWidthBin_zero {ι κ : Type*} [Fintype ι]
    [Nonempty ι] {y yHat : ι → κ} {conf : ι → ℝ} (hconf : IsStrictConfidenceAssignment conf)
    (hece : Filter.Tendsto (fun M : ℕ ↦ ece (equalWidthBin M) y yHat conf) Filter.atTop (nhds 0)) :
    calibratedSizeRatio y yHat conf = 1 :=
  calibratedSizeRatio_eq_one_of_strictConfidence hconf
    ((tendsto_ece_equalWidthBin_zero_iff_perfectPointwiseCalibration
      hconf.isConfidenceAssignment).mp hece)

/-- If `ece (equalWidthBin M) y yHat conf = 0` holds for all sufficiently large bin counts $M$ under
a strict confidence assignment ($\mathrm{conf}_i \in [0, 1)$), then $\mathrm{CSR} = 1$. -/
theorem calibratedSizeRatio_eq_one_of_eventually_ece_equalWidthBin_eq_zero {ι κ : Type*}
    [Fintype ι] [Nonempty ι] {y yHat : ι → κ} {conf : ι → ℝ}
    (hconf : IsStrictConfidenceAssignment conf)
    (hece : ∀ᶠ M : ℕ in Filter.atTop, ece (equalWidthBin M) y yHat conf = 0) :
    calibratedSizeRatio y yHat conf = 1 :=
  calibratedSizeRatio_eq_one_of_tendsto_ece_equalWidthBin_zero hconf
    (tendsto_const_nhds.congr' (hece.mono fun _ h ↦ h.symm))

end FineBinningLimit

/-! ### Independence of Expected Calibration Error from CSR and Informativeness -/

section Orthogonality

private lemma pairwiseDisjoint_binSamples {ι : Type*} [Fintype ι] {M : ℕ} {B : Fin M → Set ℝ}
    (hB : IsIntervalBinPartition B) (conf : ι → ℝ) {m₁ m₂ : Fin M} (hm : m₁ ≠ m₂) :
    Disjoint (binSamples conf (B m₁)) (binSamples conf (B m₂)) :=
  Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    Set.disjoint_left.mp (hB.2.1 hm) (mem_binSamples.mp hi₁) (mem_binSamples.mp hi₂)

private lemma biUnion_binSamples_eq_univ {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {B : Fin M → Set ℝ} (hB : IsIntervalBinPartition B) {conf : ι → ℝ}
    (hconf : IsConfidenceAssignment conf) :
    Finset.univ.biUnion (fun m : Fin M ↦ binSamples conf (B m)) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_binSamples, true_and, iff_true]
  have hi_Icc : conf i ∈ Set.Icc (0 : ℝ) 1 := (isConfidenceAssignment_iff conf).mp hconf i
  rwa [← hB.2.2, Set.mem_iUnion] at hi_Icc

/-- Triangle-inequality upper bound on Expected Calibration Error over any partition of $[0, 1]$:
$\mathrm{ECE} \le \frac{1}{N} \sum_{i=1}^N |\mathbf{1}[\hat{y}_i = y_i] - \mathrm{conf}_i|$. -/
theorem ece_le_sum_abs_sub_of_partition {ι κ : Type*} [Fintype ι] {M : ℕ} {B : Fin M → Set ℝ}
    (hB : IsIntervalBinPartition B) (y yHat : ι → κ) {conf : ι → ℝ}
    (hconf : IsConfidenceAssignment conf) :
    ece B y yHat conf ≤
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |correctInd y yHat i - conf i| := by
  classical
  rw [ece_eq_sum_abs_indicator_sub]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Nat.cast_nonneg _))
  calc
    ∑ m : Fin M, |∑ i ∈ binSamples conf (B m), (correctInd y yHat i - conf i)| ≤
        ∑ m : Fin M, ∑ i ∈ binSamples conf (B m), |correctInd y yHat i - conf i| :=
      Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.univ.biUnion (fun m : Fin M ↦ binSamples conf (B m)),
          |correctInd y yHat i - conf i| :=
      (Finset.sum_biUnion fun _ _ _ _ hm ↦ pairwiseDisjoint_binSamples hB conf hm).symm
    _ = ∑ i : ι, |correctInd y yHat i - conf i| := by
      rw [biUnion_binSamples_eq_univ hB hconf]

/-- Orthogonality of `ece` and `calibratedSizeRatio`: on any finite dataset with at least one
incorrect prediction and any partition `B` of $[0, 1]$, for every threshold $\Lambda > 0$ there
exists a strict confidence assignment ($\mathrm{conf}_i \in [0, 1)$) satisfying simultaneously
$\mathrm{ECE} < \frac{1}{N}$ and $\mathrm{CSR} > \Lambda$. -/
theorem exists_strictConf_ece_lt_inv_card_and_csr_gt {ι κ : Type*} [Fintype ι] {M : ℕ}
    {B : Fin M → Set ℝ} (hB : IsIntervalBinPartition B) {y yHat : ι → κ}
    (hinc : ∃ i : ι, yHat i ≠ y i) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ conf : ι → ℝ, IsStrictConfidenceAssignment conf ∧
      ece B y yHat conf < 1 / (Fintype.card ι : ℝ) ∧
      Λ < calibratedSizeRatio y yHat conf := by
  classical
  obtain ⟨i₀, hi₀⟩ := hinc
  have _ : Nonempty ι := ⟨i₀⟩
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ge_one : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  let δ : ℝ := min (1 / 2) (1 / (2 * N * Λ))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_bound : δ ≤ 1 / (2 * N * Λ) := min_le_right _ _
  let ε : ℝ := δ / (2 * N)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  have hε_lt_one : ε < 1 := by
    have hle : δ / (2 * N) ≤ (1 / 2) / 2 :=
      div_le_div₀ (by norm_num) hδ_le_half (by norm_num) (by linarith)
    dsimp only [ε]; linarith
  let conf : ι → ℝ := fun i ↦
    if i = i₀ then 1 - δ else if yHat i = y i then 1 - ε else 0
  have hstrict : IsStrictConfidenceAssignment conf := by
    rw [isStrictConfidenceAssignment_iff]
    intro i; dsimp only [conf]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte, Set.mem_Ico]; constructor <;> linarith
    · simp only [hi, ↓reduceIte]
      by_cases hcorr : yHat i = y i
      · simp only [hcorr, ↓reduceIte, Set.mem_Ico]; constructor <;> linarith
      · simp only [hcorr, ↓reduceIte, Set.mem_Ico, le_refl, zero_lt_one, and_self]
  refine ⟨conf, hstrict, ?_, ?_⟩
  · have hle := ece_le_sum_abs_sub_of_partition hB y yHat hstrict.isConfidenceAssignment
    have hsum_split := (Finset.add_sum_erase Finset.univ
      (fun i ↦ |correctInd y yHat i - conf i|) (Finset.mem_univ i₀)).symm
    have hterm_i₀ : |correctInd y yHat i₀ - conf i₀| = 1 - δ := by
      have hc₀ : conf i₀ = 1 - δ := by simp [conf]
      rw [correctInd_of_ne hi₀, hc₀, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    have herase_le : ∑ i ∈ Finset.univ.erase i₀, |correctInd y yHat i - conf i| ≤ N * ε := by
      have h1 : ∑ i ∈ Finset.univ.erase i₀, |correctInd y yHat i - conf i| ≤
          ∑ _ ∈ Finset.univ.erase i₀, ε := Finset.sum_le_sum fun i hi ↦ by
        have hne_i₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        by_cases hcorr : yHat i = y i
        · have hci : conf i = 1 - ε := by simp [conf, hne_i₀, hcorr]
          have hsub : (1 : ℝ) - (1 - ε) = ε := by ring
          rw [correctInd_of_eq hcorr, hci, hsub, abs_of_pos hε_pos]
        · have hci : conf i = 0 := by simp [conf, hne_i₀, hcorr]
          rw [correctInd_of_ne hcorr, hci, sub_zero, abs_zero]; exact hε_pos.le
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.card_le_card (Finset.erase_subset i₀ Finset.univ)).trans_eq Finset.card_univ))
        hε_pos.le)
    have hNε : N * ε = δ / 2 := by dsimp only [ε]; field_simp [hN_pos.ne']
    have htot_lt_one : ∑ i : ι, |correctInd y yHat i - conf i| < 1 := by
      linarith [hsum_split, hterm_i₀, herase_le, hNε]
    exact hle.trans_lt ((mul_lt_mul_of_pos_left htot_lt_one
      (div_pos zero_lt_one hN_pos)).trans_eq (mul_one _))
  · rw [calibratedSizeRatio_eq_sum_incorrect]
    have hc₀ : conf i₀ = 1 - δ := by simp [conf]
    have hsingle : (1 : ℝ) / δ ≤ ∑ j ∈ incorrectSamples y yHat, (1 : ℝ) / (1 - conf j) := by
      have h1 : (1 : ℝ) / δ = (1 : ℝ) / (1 - conf i₀) := by rw [hc₀]; ring
      rw [h1]
      exact Finset.single_le_sum (f := fun j ↦ (1 : ℝ) / (1 - conf j)) (fun j _ ↦
        div_nonneg zero_le_one (sub_nonneg.mpr
          ((isStrictConfidenceAssignment_iff conf).mp hstrict j).2.le))
        (mem_incorrectSamples.mpr hi₀)
    have hgt_Λ : Λ < (1 / δ) / N := by
      rw [div_div, lt_div_iff₀ (mul_pos hδ_pos hN_pos)]
      have hmul_le : Λ * (δ * N) ≤ Λ * ((1 / (2 * N * Λ)) * N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_le_bound hN_pos.le) hΛ.le
      have hsimp : Λ * ((1 / (2 * N * Λ)) * N) = 1 / 2 := by field_simp [hN_pos.ne', hΛ.ne']
      linarith
    exact hgt_Λ.trans_le (div_le_div_of_nonneg_right hsingle hN_pos.le)

/-- Specialization of `exists_strictConf_ece_lt_inv_card_and_csr_gt` to `equalWidthBin M` for any
positive number of bins $M > 0$. -/
theorem exists_strictConf_ece_equalWidthBin_lt_inv_card_and_csr_gt {ι κ : Type*} [Fintype ι]
    {M : ℕ} (hM : 0 < M) {y yHat : ι → κ} (hinc : ∃ i : ι, yHat i ≠ y i) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ conf : ι → ℝ, IsStrictConfidenceAssignment conf ∧
      ece (equalWidthBin M) y yHat conf < 1 / (Fintype.card ι : ℝ) ∧
      Λ < calibratedSizeRatio y yHat conf :=
  exists_strictConf_ece_lt_inv_card_and_csr_gt (isIntervalBinPartition_equalWidthBin hM) hinc hΛ

/-- The constant uninformative confidence profile $\mathrm{conf}_i = \bar{p}$ attains
$\mathrm{ECE} = 0$ for every family of confidence bins `B` on a nonempty finite dataset. -/
theorem flat_ece_eq_zero {ι κ : Type*} [Fintype ι] [Nonempty ι] {M : ℕ} (B : Fin M → Set ℝ)
    (y yHat : ι → κ) :
    ece B y yHat (fun _ ↦ empiricalAccuracy y yHat) = 0 := by
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ece_eq_sum_abs_indicator_sub, Finset.sum_eq_zero fun m _ ↦ ?_, mul_zero]
  by_cases hm : empiricalAccuracy y yHat ∈ B m
  · have huniv : binSamples (fun _ : ι ↦ empiricalAccuracy y yHat) (B m) = Finset.univ := by
      ext i; simp [hm]
    rw [huniv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      empiricalAccuracy_def, mul_div_cancel₀ _ hN_ne, sub_self, abs_zero]
  · have hemp : binSamples (fun _ : ι ↦ empiricalAccuracy y yHat) (B m) = ∅ := by
      ext i; simp [hm]
    simp [hemp]

/-- On any nonempty finite dataset, the constant confidence profile $\mathrm{conf}_i = \bar{p}$ is
perfectly pointwise calibrated. -/
theorem flat_isPerfectlyPointwiseCalibrated {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (y yHat : ι → κ) :
    IsPerfectlyPointwiseCalibrated y yHat (fun _ ↦ empiricalAccuracy y yHat) := by
  rw [isPerfectlyPointwiseCalibrated_iff_fiber_sum]
  refine ⟨(isConfidenceAssignment_iff _).mpr fun _ ↦
    ⟨empiricalAccuracy_nonneg y yHat, empiricalAccuracy_le_one y yHat⟩, fun c ↦ ?_⟩
  by_cases hc : empiricalAccuracy y yHat = c
  · have huniv : confFiber (fun _ : ι ↦ empiricalAccuracy y yHat) c = Finset.univ := by
      ext i; simp [hc]
    have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [huniv, Finset.card_univ, ← hc, empiricalAccuracy_def, div_mul_cancel₀ _ hN_ne]
  · have hemp : confFiber (fun _ : ι ↦ empiricalAccuracy y yHat) c = ∅ := by ext i; simp [hc]
    simp [hemp]

/-- The maximally informative oracle confidence profile $\mathrm{conf}_i = \mathbf{1}[\hat{y}_i =
y_i]$ attains $\mathrm{ECE} = 0$ for any family of confidence bins `B`. -/
theorem oracle_ece_eq_zero {ι κ : Type*} [Fintype ι] {M : ℕ} (B : Fin M → Set ℝ)
    (y yHat : ι → κ) :
    ece B y yHat (correctInd y yHat) = 0 := by
  rw [ece_eq_sum_abs_indicator_sub]; simp

/-- For every bin count $M$, the oracle confidence profile
$\mathrm{conf}_i = \mathbf{1}[\hat{y}_i = y_i]$ attains `ece (equalWidthBin M) = 0`. -/
theorem oracle_ece_equalWidthBin_eq_zero {ι κ : Type*} [Fintype ι] (M : ℕ) (y yHat : ι → κ) :
    ece (equalWidthBin M) y yHat (correctInd y yHat) = 0 :=
  oracle_ece_eq_zero (equalWidthBin M) y yHat

end Orthogonality

end Papers.arxiv_2605_01796
