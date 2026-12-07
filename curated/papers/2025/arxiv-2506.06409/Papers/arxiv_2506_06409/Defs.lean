module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Extractor.Basic
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

/-!
# Core Definitions for Distortion-Free LLM Watermarking

This module defines the foundational objects of the optimal-transport watermarking framework of
Tsur, Long, Mayrink Verdun, Hsu, Chen, Permuter, Vithana, and Calmon,
*"HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
Predictions"*, `arXiv:2506.06409v1`, using canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`PMF`, `PMF.uniformFintype`, `TauCeti.TransportMatrix`,
`InformationTheory.pmfMinEntropy`, `InformationTheory.IsKSource`, and `hammingDist`).

## Main declarations

- `maxProb`, `minEntropyBits`, `IsLowEntropy`, `lowEntropySet`, `spikeDist`, `spikeSet`:
  maximum token probability, min-entropy $H_{\min}(P_X) = -\log_2 \max_x P_X(x)$, low-entropy
  constraint set $\mathcal{P}_\lambda = \{P \in \Delta_m \mid \max_x P(x) \le \lambda\}$, and
  two-token spike distributions $\mathcal{P}_{\mathsf{spike},\lambda}$.
- `scoreExp`, `indepScoreExp`, `couplingGap`, `detectionGapAt`, `worstCaseDetectionGap`:
  expected scores under couplings and independent products, the inner optimal-transport detection
  gap $\Psi_f(P_X)$, and the worst-case detection gap $D_{\mathrm{gap}}^{[f]}(m, k, \lambda)$.
- `boolScore`, `IsBinaryScore`, `maxBinaryDetectionGap`: binary score functions
  $\mathcal{F}_{\mathsf{bin}}$ and the minimax detection gap
  $D_{\mathrm{gap}}(m, k, \lambda, \mathcal{F}_{\mathsf{bin}})$.
- `binaryTilt`, `heavyWaterTilt`, `avgScore`: tilting transformations and threshold detector
  statistic.

## Source correspondence

- `neurips_2025.tex` Section 2 (`framework`): Definition 1 (`def:low-entropy distributions`),
  Equations (`D_gap`), (`eq:OT_problem`), Algorithm 1 (`alg:watermark`), Equation
  (`eq:tilt_binary`), and Section 4 tilting (`neurips_2025.tex:1307`).
- `appendix.tex` Section B.1 (`app:prop_HD`): constraint set $\mathcal{P}_\lambda$
  (`appendix.tex:256`) and spike distributions $\mathcal{P}_{\mathsf{spike},\lambda}$
  (`pspike`, `two-token`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for errata in downstream sections).
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open scoped BigOperators ENNReal NNReal
open MeasureTheory TauCeti

/-! ### Min-entropy, low-entropy distributions, and two-token spike distributions -/

section MinEntropy

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum token probability $\max_{x \in \mathcal{X}} P_X(x)$ of a finite distribution `p`. -/
noncomputable def maxProb (p : PMF ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ (p x).toReal)

lemma maxProb_def (p : PMF ι) :
    maxProb p = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ (p x).toReal) := rfl

lemma toReal_le_maxProb (p : PMF ι) (x : ι) : (p x).toReal ≤ maxProb p :=
  Finset.le_sup' (f := fun y ↦ (p y).toReal) (Finset.mem_univ x)

lemma maxProb_le_iff (p : PMF ι) {r : ℝ} :
    maxProb p ≤ r ↔ ∀ x : ι, (p x).toReal ≤ r := by
  simp [maxProb]

lemma maxProb_pos (p : PMF ι) : 0 < maxProb p := by
  by_contra h
  push Not at h
  have hzero : ∀ x : ι, (p x).toReal = 0 := fun x ↦
    le_antisymm ((toReal_le_maxProb p x).trans h) ENNReal.toReal_nonneg
  have hsum := p.sum_toReal_eq_one
  simp [hzero] at hsum

lemma maxProb_le_one (p : PMF ι) : maxProb p ≤ 1 := by
  rw [maxProb_le_iff]
  intro x
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one x)

lemma exists_toReal_eq_maxProb (p : PMF ι) : ∃ x : ι, (p x).toReal = maxProb p := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y ↦ (p y).toReal)
  exact ⟨x, hx.symm⟩

/-- Min-entropy in bits, $H_{\min}(P_X) = -\log_2 \max_{x \in \mathcal{X}} P_X(x)$,
corresponding to Definition 1 (`def:low-entropy distributions`). -/
noncomputable def minEntropyBits (p : PMF ι) : ℝ :=
  -Real.logb 2 (maxProb p)

lemma minEntropyBits_def (p : PMF ι) : minEntropyBits p = -Real.logb 2 (maxProb p) := rfl

lemma minEntropyBits_nonneg (p : PMF ι) : 0 ≤ minEntropyBits p := by
  rw [minEntropyBits_def, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (maxProb_pos p).le (maxProb_le_one p)

/-- Equivalence between `minEntropyBits p` and canonical `InformationTheory.pmfMinEntropy p`
(up to the $\ln 2$ change of base from nats to bits). -/
theorem minEntropyBits_eq_pmfMinEntropy_div_log_two (p : PMF ι) :
    minEntropyBits p = (InformationTheory.pmfMinEntropy p).toReal / Real.log 2 := by
  have hmax_pos : 0 < maxProb p := maxProb_pos p
  have hmax_le : maxProb p ≤ 1 := maxProb_le_one p
  have hiSup_eq : (⨆ x : ι, p x) = ENNReal.ofReal (maxProb p) := by
    apply le_antisymm
    · refine iSup_le fun x ↦ ?_
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top x)]
      exact ENNReal.ofReal_le_ofReal (toReal_le_maxProb p x)
    · obtain ⟨x, hx⟩ := exists_toReal_eq_maxProb p
      rw [← hx, ENNReal.ofReal_toReal (p.apply_ne_top x)]
      exact le_iSup (fun y ↦ p y) x
  have hmin_eq :
      InformationTheory.pmfMinEntropy p = ENNReal.ofReal (-Real.log (maxProb p)) := by
    rw [InformationTheory.pmfMinEntropy_def, hiSup_eq, ENNReal.log_ofReal_of_pos hmax_pos,
      ← EReal.coe_neg]
    rfl
  rw [hmin_eq, ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hmax_pos.le hmax_le))]
  rw [minEntropyBits_def, Real.logb, ← neg_div]

/-- A finite next-token distribution `p` is *low-entropy* if $H_{\min}(p) \le 1$ bit/token
(Definition 1, `def:low-entropy distributions`). -/
def IsLowEntropy (p : PMF ι) : Prop :=
  minEntropyBits p ≤ 1

lemma isLowEntropy_def (p : PMF ι) : IsLowEntropy p = (minEntropyBits p ≤ 1) := rfl

/-- A distribution is low-entropy iff at least one token has probability at least $1/2$. -/
theorem isLowEntropy_iff_exists_half_le (p : PMF ι) :
    IsLowEntropy p ↔ ∃ x : ι, (1 / 2 : ℝ) ≤ (p x).toReal := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmax_pos : 0 < maxProb p := maxProb_pos p
  rw [isLowEntropy_def, minEntropyBits_def, Real.logb, ← neg_div, div_le_iff₀ hlog2]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_toReal_eq_maxProb p
    refine ⟨x, ?_⟩
    rw [hx]
    have hlog : Real.log (1 / 2 : ℝ) ≤ Real.log (maxProb p) := by
      rw [one_div, Real.log_inv]
      linarith
    exact (Real.log_le_log_iff (by norm_num) hmax_pos).mp hlog
  · rintro ⟨x, hx⟩
    have hle : (1 / 2 : ℝ) ≤ maxProb p := hx.trans (toReal_le_maxProb p x)
    have hlog := (Real.log_le_log_iff (by norm_num) hmax_pos).mpr hle
    rw [one_div, Real.log_inv] at hlog
    linarith

end MinEntropy

section LowEntropySetBasic

variable {ι : Type*}

/-- The set $\mathcal{P}_\lambda = \{P \in \Delta_m \mid \|P\|_\infty \le \lambda\}$ of token
distributions with maximum token probability at most $\lambda$ (`appendix.tex:256`). -/
def lowEntropySet (ι : Type*) (lam : ℝ) : Set (PMF ι) :=
  {p : PMF ι | ∀ x : ι, (p x).toReal ≤ lam}

lemma mem_lowEntropySet_iff {lam : ℝ} {p : PMF ι} :
    p ∈ lowEntropySet ι lam ↔ ∀ x : ι, (p x).toReal ≤ lam := Iff.rfl

/-- For `0 < lam`, `lowEntropySet ι lam` coincides with
`InformationTheory.IsKSource (-log₂ lam)`. -/
theorem mem_lowEntropySet_iff_isKSource {lam : ℝ} (hlam : 0 < lam) {p : PMF ι} :
    p ∈ lowEntropySet ι lam ↔ InformationTheory.IsKSource (-Real.logb 2 lam) p := by
  rw [mem_lowEntropySet_iff, InformationTheory.isKSource_iff]
  have hpow : (2 : ℝ) ^ (-(-Real.logb 2 lam)) = lam := by
    rw [neg_neg]
    exact Real.rpow_logb (by norm_num) (by norm_num) hlam
  simp only [hpow]

end LowEntropySetBasic

section LowEntropySet

variable {ι : Type*} [Fintype ι]

/-- Two-token spike distribution $p^{\lambda}_{i,j}$ placing mass $\lambda$ on token `i`,
mass $1 - \lambda$ on token `j` (`i ≠ j`), and $0$ elsewhere (`appendix.tex:207, 252`). -/
noncomputable def spikeDist (i j : ι) (hij : i ≠ j) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : PMF ι := by
  classical
  refine PMF.ofFintype
    (fun x ↦ if x = i then ENNReal.ofReal lam
             else if x = j then ENNReal.ofReal (1 - lam) else 0) ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hsum :
      ∑ x ∈ Finset.univ.erase i,
        (if x = i then ENNReal.ofReal lam
         else if x = j then ENNReal.ofReal (1 - lam) else 0) =
      ENNReal.ofReal (1 - lam) := by
    trans ∑ x ∈ Finset.univ.erase i, if x = j then ENNReal.ofReal (1 - lam) else 0
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [(Finset.mem_erase.mp hx).1]
    · rw [Finset.sum_ite_eq' (Finset.univ.erase i) j]
      simp [hij.symm]
  rw [hsum, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
  simp

lemma spikeDist_apply_left (i j : ι) (hij : i ≠ j) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    spikeDist i j hij lam h0 h1 i = ENNReal.ofReal lam := by
  classical
  simp [spikeDist]

lemma spikeDist_apply_right (i j : ι) (hij : i ≠ j) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    spikeDist i j hij lam h0 h1 j = ENNReal.ofReal (1 - lam) := by
  classical
  simp [spikeDist, hij.symm]

lemma spikeDist_apply_of_ne (i j : ι) (hij : i ≠ j) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {x : ι} (hxi : x ≠ i) (hxj : x ≠ j) :
    spikeDist i j hij lam h0 h1 x = 0 := by
  classical
  simp [spikeDist, hxi, hxj]

lemma spikeDist_toReal_left (i j : ι) (hij : i ≠ j) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (spikeDist i j hij lam h0 h1 i).toReal = lam := by
  rw [spikeDist_apply_left, ENNReal.toReal_ofReal h0]

lemma spikeDist_toReal_right (i j : ι) (hij : i ≠ j) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (spikeDist i j hij lam h0 h1 j).toReal = 1 - lam := by
  rw [spikeDist_apply_right, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]

lemma spikeDist_toReal_of_ne (i j : ι) (hij : i ≠ j) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {x : ι} (hxi : x ≠ i) (hxj : x ≠ j) :
    (spikeDist i j hij lam h0 h1 x).toReal = 0 := by
  rw [spikeDist_apply_of_ne i j hij lam h0 h1 hxi hxj, ENNReal.toReal_zero]

/-- For $\lambda \in [1/2, 1]$, every two-token spike distribution $p^{\lambda}_{i,j}$ belongs
to $\mathcal{P}_\lambda$. -/
lemma spikeDist_mem_lowEntropySet (i j : ι) (hij : i ≠ j) {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    spikeDist i j hij lam (by linarith) hhi ∈ lowEntropySet ι lam := by
  intro x
  by_cases hxi : x = i
  · subst hxi
    rw [spikeDist_toReal_left]
  · by_cases hxj : x = j
    · subst hxj
      rw [spikeDist_toReal_right]
      linarith
    · rw [spikeDist_toReal_of_ne i j hij lam (by linarith) hhi hxi hxj]
      linarith

/-- For $\lambda \in [1/2, 1]$, every two-token spike distribution is low-entropy
($H_{\min} \le 1$). -/
lemma isLowEntropy_spikeDist [Nonempty ι] (i j : ι) (hij : i ≠ j) {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    IsLowEntropy (spikeDist i j hij lam (by linarith) hhi) := by
  rw [isLowEntropy_iff_exists_half_le]
  exact ⟨i, by rw [spikeDist_toReal_left]; exact hlo⟩

end LowEntropySet

/-- The set $\mathcal{P}_{\mathsf{spike},\lambda}$ of two-token spike distributions
(`appendix.tex:207, 252`). -/
def spikeSet (ι : Type*) [Fintype ι] (lam : ℝ) : Set (PMF ι) :=
  {p : PMF ι | ∃ (i j : ι) (hij : i ≠ j) (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
    p = spikeDist i j hij lam h0 h1}

lemma spikeSet_subset_lowEntropySet {ι : Type*} [Fintype ι] {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    spikeSet ι lam ⊆ lowEntropySet ι lam := by
  rintro p ⟨i, j, hij, h0, h1, rfl⟩
  exact spikeDist_mem_lowEntropySet i j hij hlo hhi

lemma spikeSet_nonempty {ι : Type*} [Fintype ι] [Nontrivial ι] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (spikeSet ι lam).Nonempty := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact ⟨spikeDist i j hij lam h0 h1, i, j, hij, h0, h1, rfl⟩

lemma lowEntropySet_nonempty {ι : Type*} [Nontrivial ι] {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    (lowEntropySet ι lam).Nonempty := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let a : ℝ≥0 := ⟨lam, by linarith⟩
  let b : ℝ≥0 := ⟨1 - lam, by linarith⟩
  have hab : a + b = 1 := by apply NNReal.eq; change lam + (1 - lam) = 1; ring
  refine ⟨(PMF.pure i).mix hab (PMF.pure j), fun x ↦ ?_⟩
  rw [PMF.mix_apply]
  by_cases hxi : x = i
  · subst hxi
    simp only [PMF.pure_apply, ↓reduceIte, mul_one, hij, mul_zero, add_zero, ENNReal.coe_toReal]
    exact le_rfl
  · by_cases hxj : x = j
    · subst hxj
      simp only [PMF.pure_apply, hxi, ↓reduceIte, mul_zero, zero_add, mul_one, ENNReal.coe_toReal]
      change 1 - lam ≤ lam
      linarith
    · simp only [PMF.pure_apply, hxi, ↓reduceIte, mul_zero, hxj, add_zero, ENNReal.toReal_zero]
      linarith

/-! ### Binary score encodings, tilting transformations, and threshold detector -/

section ScoresAndTilt

variable {ι κ : Type*}

/-- Real-valued encoding of a `Bool`-valued binary score function into
$\{0, 1\} \subset \mathbb{R}$. -/
def boolScore (f : ι → κ → Bool) (x : ι) (s : κ) : ℝ :=
  if f x s then 1 else 0

lemma boolScore_def (f : ι → κ → Bool) :
    boolScore f = fun x s ↦ if f x s then (1 : ℝ) else 0 := rfl

@[simp]
lemma boolScore_apply (f : ι → κ → Bool) (x : ι) (s : κ) :
    boolScore f x s = if f x s then 1 else 0 := rfl

/-- Predicate characterizing real-valued binary score functions
$\mathcal{F}_{\mathsf{bin}} = \{f : \mathcal{X} \times \mathcal{S} \to \{0, 1\}\}$
(`neurips_2025.tex:941`). -/
def IsBinaryScore (f : ι → κ → ℝ) : Prop :=
  ∀ x s, f x s = 0 ∨ f x s = 1

lemma isBinaryScore_def (f : ι → κ → ℝ) :
    IsBinaryScore f = ∀ x s, f x s = 0 ∨ f x s = 1 := rfl

lemma isBinaryScore_boolScore (f : ι → κ → Bool) : IsBinaryScore (boolScore f) := by
  intro x s
  cases h : f x s <;> simp [boolScore, h]

lemma exists_boolScore_eq {f : ι → κ → ℝ} (hf : IsBinaryScore f) :
    ∃ g : ι → κ → Bool, boolScore g = f := by
  classical
  refine ⟨fun x s ↦ decide (f x s = 1), ?_⟩
  funext x s
  rcases hf x s with h0 | h1
  · simp [boolScore, h0]
  · simp [boolScore, h1]

/-- Unnormalized binary tilting operation (`eq:tilt_binary`, `neurips_2025.tex:1027`):
$p(x) (1 + \delta (\mathbf{1}_{f(x,s)=1} - \mathbf{1}_{f(x,s)=0}))$. -/
def binaryTilt (p : ι → ℝ) (f : ι → κ → Bool) (s : κ) (δ : ℝ) (x : ι) : ℝ :=
  p x * (1 + δ * if f x s then 1 else -1)

lemma binaryTilt_def (p : ι → ℝ) (f : ι → κ → Bool) (s : κ) (δ : ℝ) :
    binaryTilt p f s δ = fun x ↦ p x * (1 + δ * if f x s then 1 else -1) := rfl

@[simp]
lemma binaryTilt_apply (p : ι → ℝ) (f : ι → κ → Bool) (s : κ) (δ : ℝ) (x : ι) :
    binaryTilt p f s δ x = p x * (1 + δ * if f x s then 1 else -1) := rfl

/-- Unnormalized HeavyWater tilting operation (`neurips_2025.tex:1307`):
$p(x) (1 + \delta \cdot \mathrm{sign}(f(x,s)))$. -/
noncomputable def heavyWaterTilt (p : ι → ℝ) (f : ι → κ → ℝ) (s : κ) (δ : ℝ) (x : ι) : ℝ :=
  p x * (1 + δ * SignType.sign (f x s))

lemma heavyWaterTilt_def (p : ι → ℝ) (f : ι → κ → ℝ) (s : κ) (δ : ℝ) :
    heavyWaterTilt p f s δ = fun x ↦ p x * (1 + δ * SignType.sign (f x s)) := rfl

@[simp]
lemma heavyWaterTilt_apply (p : ι → ℝ) (f : ι → κ → ℝ) (s : κ) (δ : ℝ) (x : ι) :
    heavyWaterTilt p f s δ x = p x * (1 + δ * SignType.sign (f x s)) := rfl

/-- Average score test statistic $\frac{1}{n}\sum_{t=1}^n f(x_t, s_t)$ used by the threshold
detector (`neurips_2025.tex:596, 773`, Algorithm 2 `fig:detection_algo`). -/
noncomputable def avgScore {n : ℕ} (f : ι → κ → ℝ) (xs : Fin n → ι × κ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, f (xs t).1 (xs t).2

lemma avgScore_def {n : ℕ} (f : ι → κ → ℝ) (xs : Fin n → ι × κ) :
    avgScore f xs = (n : ℝ)⁻¹ * ∑ t : Fin n, f (xs t).1 (xs t).2 := rfl

end ScoresAndTilt

/-! ### Optimal-transport couplings, detection gap, and minimax gap -/

section DetectionGap

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Expected score $\mathbb{E}_{P_{XS}}[f(X,S)]$ under a finite coupling `A`. -/
noncomputable def scoreExp (f : ι → κ → ℝ) {p : PMF ι} {q : PMF κ}
    (A : TransportMatrix p q) : ℝ :=
  A.cost (fun z ↦ f z.1 z.2)

lemma scoreExp_def (f : ι → κ → ℝ) {p : PMF ι} {q : PMF κ} (A : TransportMatrix p q) :
    scoreExp f A = A.cost (fun z ↦ f z.1 z.2) := rfl

lemma scoreExp_eq_sum (f : ι → κ → ℝ) {p : PMF ι} {q : PMF κ} (A : TransportMatrix p q) :
    scoreExp f A = ∑ x : ι, ∑ s : κ, f x s * A.toRealFun (x, s) := by
  rw [scoreExp_def, TransportMatrix.cost_def, Fintype.sum_prod_type]

/-- Expected score under the independent product $P_X \otimes P_S$. -/
noncomputable def indepScoreExp (f : ι → κ → ℝ) (p : PMF ι) (q : PMF κ) : ℝ :=
  scoreExp f (TransportMatrix.independent p q)

lemma indepScoreExp_def (f : ι → κ → ℝ) (p : PMF ι) (q : PMF κ) :
    indepScoreExp f p q = scoreExp f (TransportMatrix.independent p q) := rfl

lemma indepScoreExp_eq_sum (f : ι → κ → ℝ) (p : PMF ι) (q : PMF κ) :
    indepScoreExp f p q = ∑ x : ι, ∑ s : κ, f x s * ((p x).toReal * (q s).toReal) := by
  rw [indepScoreExp_def, scoreExp_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [TransportMatrix.toRealFun_apply, TransportMatrix.independent_apply, ENNReal.toReal_mul]

lemma indepScoreExp_uniform [Nonempty κ] (f : ι → κ → ℝ) (p : PMF ι) :
    indepScoreExp f p (PMF.uniformFintype κ) =
      ((Fintype.card κ : ℝ)⁻¹) * ∑ x : ι, (p x).toReal * ∑ s : κ, f x s := by
  rw [indepScoreExp_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

/-- Detection gap $\mathbb{E}_{P_{XS}}[f(X,S)] - \mathbb{E}_{P_X P_S}[f(X,S)]$ of a coupling `A`. -/
noncomputable def couplingGap (f : ι → κ → ℝ) {p : PMF ι} {q : PMF κ}
    (A : TransportMatrix p q) : ℝ :=
  scoreExp f A - indepScoreExp f p q

lemma couplingGap_def (f : ι → κ → ℝ) {p : PMF ι} {q : PMF κ} (A : TransportMatrix p q) :
    couplingGap f A = scoreExp f A - indepScoreExp f p q := rfl

lemma couplingGap_independent (f : ι → κ → ℝ) (p : PMF ι) (q : PMF κ) :
    couplingGap f (TransportMatrix.independent p q) = 0 :=
  sub_self _

/-- Existence of a coupling maximizing the expected score `scoreExp f` (hence `couplingGap f`),
directly from compactness of finite transport plans
(`TauCeti.TransportMatrix.exists_forall_cost_le`). -/
theorem exists_optimal_coupling (f : ι → κ → ℝ) (p : PMF ι) (q : PMF κ) :
    ∃ A : TransportMatrix p q, ∀ B : TransportMatrix p q, scoreExp f B ≤ scoreExp f A := by
  obtain ⟨A, hA⟩ := TransportMatrix.exists_forall_cost_le (fun z : ι × κ ↦ -f z.1 z.2) p q
  refine ⟨A, fun B ↦ ?_⟩
  have h := hA B
  rw [scoreExp_def, scoreExp_def, TransportMatrix.cost_def, TransportMatrix.cost_def]
  simp only [TransportMatrix.cost_def, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

variable [Nonempty κ]

/-- Inner optimal-transport detection gap
$\Psi_f(P_X) = \max_{P_{XS} \in \Pi(P_X, \mathrm{Unif}(\mathcal{S}))}
(\mathbb{E}_{P_{XS}}[f] - \mathbb{E}_{P_X P_S}[f])$ (`appendix.tex:202, 219`). -/
noncomputable def detectionGapAt (f : ι → κ → ℝ) (p : PMF ι) : ℝ :=
  sSup (Set.range fun A : TransportMatrix p (PMF.uniformFintype κ) ↦ couplingGap f A)

lemma detectionGapAt_def (f : ι → κ → ℝ) (p : PMF ι) :
    detectionGapAt f p =
      sSup (Set.range fun A : TransportMatrix p (PMF.uniformFintype κ) ↦ couplingGap f A) := rfl

/-- Attainment of the supremum in `detectionGapAt`. -/
theorem exists_couplingGap_eq_detectionGapAt (f : ι → κ → ℝ) (p : PMF ι) :
    ∃ A : TransportMatrix p (PMF.uniformFintype κ),
      couplingGap f A = detectionGapAt f p ∧
      ∀ B : TransportMatrix p (PMF.uniformFintype κ), couplingGap f B ≤ couplingGap f A := by
  obtain ⟨A, hA⟩ := exists_optimal_coupling f p (PMF.uniformFintype κ)
  have hmax : ∀ B : TransportMatrix p (PMF.uniformFintype κ),
      couplingGap f B ≤ couplingGap f A := fun B ↦ sub_le_sub_right (hA B) _
  refine ⟨A, ?_, hmax⟩
  rw [detectionGapAt_def]
  symm
  refine IsGreatest.csSup_eq ⟨⟨A, rfl⟩, ?_⟩
  rintro _ ⟨B, rfl⟩
  exact hmax B

lemma couplingGap_le_detectionGapAt (f : ι → κ → ℝ) (p : PMF ι)
    (A : TransportMatrix p (PMF.uniformFintype κ)) :
    couplingGap f A ≤ detectionGapAt f p := by
  obtain ⟨A₀, hA₀, hmax⟩ := exists_couplingGap_eq_detectionGapAt f p
  rw [← hA₀]
  exact hmax A

lemma detectionGapAt_le_iff (f : ι → κ → ℝ) (p : PMF ι) {r : ℝ} :
    detectionGapAt f p ≤ r ↔
      ∀ A : TransportMatrix p (PMF.uniformFintype κ), couplingGap f A ≤ r := by
  constructor
  · intro h A
    exact (couplingGap_le_detectionGapAt f p A).trans h
  · intro h
    obtain ⟨A₀, hA₀, _⟩ := exists_couplingGap_eq_detectionGapAt f p
    rw [← hA₀]
    exact h A₀

lemma detectionGapAt_nonneg (f : ι → κ → ℝ) (p : PMF ι) : 0 ≤ detectionGapAt f p := by
  rw [← couplingGap_independent f p (PMF.uniformFintype κ)]
  exact couplingGap_le_detectionGapAt f p (TransportMatrix.independent p (PMF.uniformFintype κ))

/-- Worst-case detection gap over $\mathcal{P}_\lambda$ for a fixed score function `f`,
$D_{\mathrm{gap}}^{[f]}(m, k, \lambda) = \inf_{P_X \in \mathcal{P}_\lambda} \Psi_f(P_X)$
(`neurips_2025.tex:1267`, `appendix.tex:718`). -/
noncomputable def worstCaseDetectionGap (f : ι → κ → ℝ) (lam : ℝ) : ℝ :=
  sInf (detectionGapAt f '' lowEntropySet ι lam)

lemma worstCaseDetectionGap_def (f : ι → κ → ℝ) (lam : ℝ) :
    worstCaseDetectionGap f lam = sInf (detectionGapAt f '' lowEntropySet ι lam) := rfl

lemma worstCaseDetectionGap_nonneg [Nontrivial ι] (f : ι → κ → ℝ) {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    0 ≤ worstCaseDetectionGap f lam := by
  rw [worstCaseDetectionGap_def]
  refine le_csInf ((lowEntropySet_nonempty hlo hhi).image _) ?_
  rintro _ ⟨p, -, rfl⟩
  exact detectionGapAt_nonneg f p

lemma worstCaseDetectionGap_le (f : ι → κ → ℝ) {lam : ℝ} {p : PMF ι}
    (hp : p ∈ lowEntropySet ι lam) :
    worstCaseDetectionGap f lam ≤ detectionGapAt f p := by
  rw [worstCaseDetectionGap_def]
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
  rintro _ ⟨q, -, rfl⟩
  exact detectionGapAt_nonneg f q

end DetectionGap

/-- Maximum detection gap over the class $\mathcal{F}_{\mathsf{bin}}$ of binary score functions,
$D_{\mathrm{gap}}(m, k, \lambda, \mathcal{F}_{\mathsf{bin}}) =
\max_{f \in \mathcal{F}_{\mathsf{bin}}} \inf_{P_X \in \mathcal{P}_\lambda} \Psi_f(P_X)$
(`neurips_2025.tex:698, 954`). -/
noncomputable def maxBinaryDetectionGap (ι κ : Type*) [Fintype ι] [Fintype κ] [Nonempty κ]
    (lam : ℝ) : ℝ :=
  sSup (Set.range fun f : ι → κ → Bool ↦ worstCaseDetectionGap (boolScore f) lam)

lemma maxBinaryDetectionGap_def (ι κ : Type*) [Fintype ι] [Fintype κ] [Nonempty κ] (lam : ℝ) :
    maxBinaryDetectionGap ι κ lam =
      sSup (Set.range fun f : ι → κ → Bool ↦ worstCaseDetectionGap (boolScore f) lam) := rfl

/-- Attainment of `maxBinaryDetectionGap` by a binary score function (since `ι → κ → Bool` is
finite and nonempty). -/
theorem exists_maxBinaryDetectionGap_attained (ι κ : Type*) [Fintype ι] [Fintype κ] [Nonempty κ]
    (lam : ℝ) :
    ∃ f : ι → κ → Bool,
      worstCaseDetectionGap (boolScore f) lam = maxBinaryDetectionGap ι κ lam ∧
      ∀ g : ι → κ → Bool,
        worstCaseDetectionGap (boolScore g) lam ≤ worstCaseDetectionGap (boolScore f) lam := by
  classical
  have hne : (Finset.univ : Finset (ι → κ → Bool)).Nonempty := Finset.univ_nonempty
  obtain ⟨f, -, hf⟩ := Finset.exists_max_image Finset.univ
    (fun g : ι → κ → Bool ↦ worstCaseDetectionGap (boolScore g) lam) hne
  refine ⟨f, ?_, fun g ↦ hf g (Finset.mem_univ g)⟩
  rw [maxBinaryDetectionGap_def]
  symm
  refine IsGreatest.csSup_eq ⟨⟨f, rfl⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact hf g (Finset.mem_univ g)

section MaxBinaryDetectionGap

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

lemma worstCaseDetectionGap_le_maxBinaryDetectionGap (f : ι → κ → Bool) (lam : ℝ) :
    worstCaseDetectionGap (boolScore f) lam ≤ maxBinaryDetectionGap ι κ lam := by
  obtain ⟨f₀, hf₀, hmax⟩ := exists_maxBinaryDetectionGap_attained ι κ lam
  rw [← hf₀]
  exact hmax f

lemma maxBinaryDetectionGap_le_iff (lam r : ℝ) :
    maxBinaryDetectionGap ι κ lam ≤ r ↔
      ∀ f : ι → κ → Bool, worstCaseDetectionGap (boolScore f) lam ≤ r := by
  constructor
  · intro h f
    exact (worstCaseDetectionGap_le_maxBinaryDetectionGap f lam).trans h
  · intro h
    obtain ⟨f₀, hf₀, _⟩ := exists_maxBinaryDetectionGap_attained ι κ lam
    rw [← hf₀]
    exact h f₀

lemma maxBinaryDetectionGap_eq_sSup_isBinaryScore (lam : ℝ) :
    maxBinaryDetectionGap ι κ lam =
      sSup {r : ℝ | ∃ f : ι → κ → ℝ, IsBinaryScore f ∧ worstCaseDetectionGap f lam = r} := by
  rw [maxBinaryDetectionGap_def]
  congr 1
  ext r
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨boolScore g, isBinaryScore_boolScore g, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨g, rfl⟩ := exists_boolScore_eq hf
    exact ⟨g, rfl⟩

end MaxBinaryDetectionGap

end Papers.arxiv_2506_06409
