module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier de Juan, Santiago Mazuelas, "On the
   Optimality of the Median-of-Means Estimator under Adversarial Contamination",
   arXiv:2510.07867 (v1), https://arxiv.org/abs/2510.07867, DOI:
   https://doi.org/10.52202/085713-1138. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Definitions and Distribution Classes for Adversarial Median-of-Means Estimation

This module formalizes the core statistical objects, contamination model, estimator definitions,
centered block-average laws and quantiles, normal-approximation discrepancy, and probability
distribution classes studied in Xabier de Juan and Santiago Mazuelas, *"On the Optimality of the
Median-of-Means Estimator under Adversarial Contamination"* (`arXiv:2510.07867v1`, NeurIPS 2025).

## Main declarations

- `Papers.«arxiv-2510.07867».IsAlphaContaminated`: adversarial $\alpha$-contamination model
  relating observed samples $X_1, \ldots, X_n$ to clean i.i.d. samples $X_1^*, \ldots, X_n^*$ via
  at least $(1 - \alpha) n$ unchanged inlier coordinates.
- `Papers.«arxiv-2510.07867».IsDisjointBlockFamily`,
  `Papers.«arxiv-2510.07867».blockSampleMean`,
  `Papers.«arxiv-2510.07867».medianOfMeans`: disjoint equal-size block partitions of `Fin n`,
  per-block empirical means, and the $\lceil k / 2 \rceil$-th order-statistic Median-of-Means
  estimator $\widehat{\mu}_{\mathrm{MoM}}$.
- `Papers.«arxiv-2510.07867».distMean`, `Papers.«arxiv-2510.07867».distStdDev`,
  `Papers.«arxiv-2510.07867».absCentralMoment`: mean $\mu_{\mathrm{p}}$, standard deviation
  $\sigma_{\mathrm{p}}$, and absolute central $s$-th moment of a real distribution $\mathrm{p}$.
- `Papers.«arxiv-2510.07867».centeredMeanLaw`, `Papers.«arxiv-2510.07867».centeredMeanCdf`,
  `Papers.«arxiv-2510.07867».centeredMeanQuantile`: law, cumulative distribution function $F_m$,
  and quantile function $Q_m$ of $B_m = \frac{1}{m} \sum_{j=1}^m X_j^* - \mu_{\mathrm{p}}$.
- `Papers.«arxiv-2510.07867».stdNormalCdf`, `Papers.«arxiv-2510.07867».normalApproxGap`: standard
  normal cumulative distribution function $\Phi$ and uniform normal-approximation discrepancy
  $g(m) = \sup_{t \in \mathbb{R}} |F_m(\sigma_{\mathrm{p}} t / \sqrt{m}) - \Phi(t)|$.
- `Papers.«arxiv-2510.07867».MemFiniteMomentClass`,
  `Papers.«arxiv-2510.07867».MemSubExponentialClass`,
  `Papers.«arxiv-2510.07867».MemSubGaussianClass`,
  `Papers.«arxiv-2510.07867».MemMomentMatchedSubGaussianClass`,
  `Papers.«arxiv-2510.07867».IsMeanSymmetric`,
  `Papers.«arxiv-2510.07867».MemLinearQuantileSymmetricClass`: distribution classes
  $\mathcal{P}_s$, $\mathcal{P}_{\mathrm{SE}}$, $\mathcal{P}_{\mathrm{SG}}$,
  $\mathcal{P}_{\mathrm{SG}}^s$, $\mathcal{P}_{\mathrm{sym}}$, and
  $\mathcal{P}_{\mathrm{sym}}^{\varepsilon_0, c}$, together with Gaussian non-vacuity instances.

## Source correspondence

- Notation $\mathcal{P}_s$ (`paper.tex:80`) -> `MemFiniteMomentClass`
- Definition 2.1 (`\label{eq:contaminacion}`, `paper.tex:94-99`) -> `IsAlphaContaminated`
- Section 2.3 Median-of-Means (`paper.tex:143-154`) -> `IsDisjointBlockFamily`,
  `blockSampleMean`, `medianOfMeans`
- Definition 3.1 (`\label{def:Q_m}`, `paper.tex:161-169`) -> `centeredMeanLaw`,
  `centeredMeanCdf`, `centeredMeanQuantile`
- Section 4.1 $\mathcal{P}_{\mathrm{SE}}$ (`paper.tex:382-385`) -> `MemSubExponentialClass`
- Section 4.2 $\mathcal{P}_{\mathrm{SG}}$ (`paper.tex:430-432`) -> `MemSubGaussianClass`
- Definition 4.1 $\mathcal{P}_{\mathrm{SG}}^s$ (`paper.tex:437-443`) ->
  `MemMomentMatchedSubGaussianClass`
- Section 5 $\mathcal{P}_{\mathrm{sym}}$ (`paper.tex:467`) -> `IsMeanSymmetric`
- Definition 5.1 (`\label{def:psym}`, `paper.tex:469-477`) ->
  `MemLinearQuantileSymmetricClass`
- Definition A.1 (`\label{def:gm}`, `apendice.tex:230-237`) -> `normalApproxGap`

## Formalization notes

- Definition 2.1 (`paper.tex:95-98`) writes $r \le (1 - \alpha) n$ and set inclusion
  $\{X_{i_1}, \ldots, X_{i_r}\} \subseteq \{X_1^*, \ldots, X_n^*\}$, whereas the accompanying
  prose (`paper.tex:92`, `paper.tex:194-195`) specifies that the adversary modifies at most
  $\alpha n$ sample coordinates (so at least $(1 - \alpha) n$ indices satisfy $X_j = X_j^*$).
- Definition 4.1 (`paper.tex:437-443`) cites Johnston (`arXiv:2305.18138`, Theorem 1.1) for a
  class-uniform bound on $g(m)$ over $\mathcal{P}_{\mathrm{SG}}^s$; Johnston's bound depends on
  the standardized density norm $\|f\|_{\infty} \le M$, which is recorded explicitly in
  `MemMomentMatchedSubGaussianClass`. See `README.md#formalization-notes` and
  `Counterexamples.lean` for formal counterexamples to the unguarded formulations.
-/

public section

namespace Papers.arxiv_2510_07867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Moments, Mean, and Standard Deviation of a Distribution -/

/-- Population mean $\mu_{\mathrm{p}} = \int x \, \mathrm{d}\mathrm{p}(x)$ of a real measure. -/
noncomputable def distMean (p : Measure ℝ) : ℝ :=
  ∫ x : ℝ, x ∂p

lemma distMean_def (p : Measure ℝ) : distMean p = ∫ x : ℝ, x ∂p := by
  rfl

/-- Population standard deviation $\sigma_{\mathrm{p}} = \sqrt{\mathrm{Var}_{X \sim \mathrm{p}}(X)}$
of a real measure. -/
noncomputable def distStdDev (p : Measure ℝ) : ℝ :=
  Real.sqrt (variance id p)

lemma distStdDev_def (p : Measure ℝ) : distStdDev p = Real.sqrt (variance id p) := by
  rfl

@[simp]
lemma distStdDev_nonneg (p : Measure ℝ) : 0 ≤ distStdDev p :=
  Real.sqrt_nonneg _

@[simp]
lemma sq_distStdDev (p : Measure ℝ) : distStdDev p ^ 2 = variance id p :=
  Real.sq_sqrt (variance_nonneg id p)

/-- Absolute central $s$-th moment $\mathbb{E}_{X \sim \mathrm{p}}[|X - \mu_{\mathrm{p}}|^s]$ of a
distribution $\mathrm{p}$. In particular, `absCentralMoment p (1 + r)` is $v_r$ from `paper.tex:132`
and `absCentralMoment p 3` is $\rho_{\mathrm{p}}$ from `apendice.tex:281`. -/
noncomputable def absCentralMoment (p : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x : ℝ, |x - distMean p| ^ s ∂p

lemma absCentralMoment_def (p : Measure ℝ) (s : ℝ) :
    absCentralMoment p s = ∫ x : ℝ, |x - distMean p| ^ s ∂p := by
  rfl

lemma absCentralMoment_nonneg (p : Measure ℝ) (s : ℝ) : 0 ≤ absCentralMoment p s :=
  integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (x - distMean p)) s

/-! ### Adversarial Contamination Model (Definition 2.1) -/

/-- Pointwise $\alpha$-contamination relation between a clean sample tuple `xstar : Fin n → ℝ` and
a contaminated sample tuple `x : Fin n → ℝ`: there exists an inlier index set `I ⊆ Fin n` of
cardinality at least $(1 - \alpha) n$ on which `x` and `xstar` agree coordinatewise. -/
def IsSampleAlphaContaminated {n : ℕ} (α : ℝ) (xstar x : Fin n → ℝ) : Prop :=
  ∃ I : Finset (Fin n), (1 - α) * (n : ℝ) ≤ (I.card : ℝ) ∧ ∀ j ∈ I, x j = xstar j

lemma isSampleAlphaContaminated_def {n : ℕ} (α : ℝ) (xstar x : Fin n → ℝ) :
    IsSampleAlphaContaminated α xstar x =
      ∃ I : Finset (Fin n), (1 - α) * (n : ℝ) ≤ (I.card : ℝ) ∧ ∀ j ∈ I, x j = xstar j := by
  rfl

@[simp]
lemma isSampleAlphaContaminated_iff_card_ne_le {n : ℕ} {α : ℝ} {xstar x : Fin n → ℝ} :
    IsSampleAlphaContaminated α xstar x ↔
      ((Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j).card : ℝ) ≤ α * (n : ℝ) := by
  classical
  constructor
  · rintro ⟨I, hIcard, hIeq⟩
    have hsub :
        (Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j) ⊆ Finset.univ \ I := by
      intro j hj
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ j, fun hjI ↦ ?_⟩
      exact (Finset.mem_filter.mp hj).2 (hIeq j hjI)
    have hcard :
        (Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j).card ≤ n - I.card := by
      calc
        (Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j).card
            ≤ (Finset.univ \ I).card := Finset.card_le_card hsub
        _ = n - I.card := by simp [Finset.card_sdiff]
    have hleI : I.card ≤ n := by
      simpa using Finset.card_le_univ I
    have hcast1 :
        ((Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j).card : ℝ) ≤ ((n - I.card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hcast2 : ((n - I.card : ℕ) : ℝ) = (n : ℝ) - (I.card : ℝ) := Nat.cast_sub hleI
    linarith
  · intro hbad
    refine ⟨Finset.univ.filter fun j : Fin n ↦ x j = xstar j, ?_, ?_⟩
    · have hsum :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun j : Fin n ↦ x j = xstar j)
      have hsum' :
          (Finset.univ.filter fun j : Fin n ↦ x j = xstar j).card +
            (Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j).card = n := by
        simpa using hsum
      have hsumR :
          ((Finset.univ.filter fun j : Fin n ↦ x j = xstar j).card : ℝ) +
            ((Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum'
      linarith
    · intro j hj
      exact (Finset.mem_filter.mp hj).2

lemma isSampleAlphaContaminated_zero_iff {n : ℕ} {xstar x : Fin n → ℝ} :
    IsSampleAlphaContaminated 0 xstar x ↔ x = xstar := by
  classical
  rw [isSampleAlphaContaminated_iff_card_ne_le]
  constructor
  · intro hle
    have hzero : (Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j).card = 0 := by
      have h0 : ((Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j).card : ℝ) ≤ 0 := by
        linarith
      exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    have hemp : (Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j) = ∅ :=
      Finset.card_eq_zero.mp hzero
    ext j
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ xstar j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty j hmem
  · rintro rfl
    simp

/-- Adversarial $\alpha$-contamination model (`Definition 2.1`, `paper.tex:94-99`): on a
probability space `(Ω, P)`, the random sample `X : Fin n → Ω → ℝ` is an $\alpha$-contaminated
version of i.i.d. clean samples `Xstar : Fin n → Ω → ℝ` drawn from `p` if `Xstar` is independent
with common marginal `p`, `X` is measurable, and every realization `ω` retains at least
$(1 - \alpha) n$ clean coordinates. -/
structure IsAlphaContaminated {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (p : Measure ℝ) (α : ℝ) (Xstar X : Fin n → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Clean samples are mutually independent under `P`. -/
  indep_clean : iIndepFun Xstar P
  /-- Each clean coordinate has marginal distribution `p`. -/
  hasLaw_clean : ∀ j : Fin n, HasLaw (Xstar j) p P
  /-- Each contaminated coordinate is measurable. -/
  measurable_contaminated : ∀ j : Fin n, Measurable (X j)
  /-- Every realization modifies at most $\alpha n$ clean coordinates. -/
  contaminated_bound : ∀ ω : Ω, IsSampleAlphaContaminated α (Xstar · ω) (X · ω)

/-! ### Disjoint Equal-Size Blocks and the Median-of-Means Estimator (Section 2.3) -/

/-- A family `blocks : Fin k → Finset (Fin n)` of $k$ pairwise-disjoint index blocks of `Fin n`,
each of equal size $m = \lfloor n / k \rfloor$. -/
structure IsDisjointBlockFamily {n k : ℕ} (blocks : Fin k → Finset (Fin n)) : Prop where
  /-- Distinct blocks are disjoint subsets of `Fin n`. -/
  pairwise_disjoint : Pairwise (Disjoint on blocks)
  /-- Every block has cardinality $\lfloor n / k \rfloor$. -/
  card_eq : ∀ i : Fin k, (blocks i).card = n / k

/-- Empirical mean $\widehat{\mu}_i = \frac{1}{|B|} \sum_{j \in B} x_j$ of a sample tuple `x`
over an index block `B`. -/
noncomputable def blockSampleMean {n : ℕ} (B : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ((B.card : ℕ) : ℝ)⁻¹ * ∑ j ∈ B, x j

lemma blockSampleMean_def {n : ℕ} (B : Finset (Fin n)) (x : Fin n → ℝ) :
    blockSampleMean B x = ((B.card : ℕ) : ℝ)⁻¹ * ∑ j ∈ B, x j := by
  rfl

@[simp]
lemma blockSampleMean_empty {n : ℕ} (x : Fin n → ℝ) :
    blockSampleMean (∅ : Finset (Fin n)) x = 0 := by
  simp [blockSampleMean]

lemma blockSampleMean_sub_const {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty)
    (x : Fin n → ℝ) (μ : ℝ) :
    blockSampleMean B (fun j ↦ x j - μ) = blockSampleMean B x - μ := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_ne_zero
  simp only [blockSampleMean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]

lemma measurable_blockSampleMean {n : ℕ} (B : Finset (Fin n)) :
    Measurable (blockSampleMean B : (Fin n → ℝ) → ℝ) := by
  unfold blockSampleMean
  fun_prop

/-- Zero-indexed rank $\lceil k / 2 \rceil - 1 = (k - 1) / 2 \in \mathrm{Fin}\,k$ corresponding to
the 1-indexed $\lceil k / 2 \rceil$-th order statistic of $k \ge 1$ block means (`paper.tex:147`).
For $k = 2 r + 1$, $(k - 1) / 2 = r$ (1-indexed $r + 1 = \lceil k / 2 \rceil$); for $k = 2 r$,
$(k - 1) / 2 = r - 1$ (1-indexed $r = \lceil k / 2 \rceil$). -/
def momMedianIndex (k : ℕ) [NeZero k] : Fin k :=
  ⟨(k - 1) / 2, by have := NeZero.pos k; omega⟩

@[simp]
lemma val_momMedianIndex (k : ℕ) [NeZero k] :
    (momMedianIndex k : ℕ) = (k - 1) / 2 := by
  rfl

/-- The Median-of-Means (MoM) estimator (`Section 2.3`, `paper.tex:147-153`): given $k \ge 1$
blocks `blocks : Fin k → Finset (Fin n)` and sample values `x : Fin n → ℝ`, returns the
$\lceil k / 2 \rceil$-th order statistic of the $k$ block sample means. -/
noncomputable def medianOfMeans {n k : ℕ} [NeZero k]
    (blocks : Fin k → Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  TauCeti.orderStatistic (momMedianIndex k) (fun i : Fin k ↦ blockSampleMean (blocks i) x)

lemma medianOfMeans_def {n k : ℕ} [NeZero k]
    (blocks : Fin k → Finset (Fin n)) (x : Fin n → ℝ) :
    medianOfMeans blocks x =
      TauCeti.orderStatistic (momMedianIndex k) (fun i : Fin k ↦ blockSampleMean (blocks i) x) := by
  rfl

lemma measurable_medianOfMeans {n k : ℕ} [NeZero k] (blocks : Fin k → Finset (Fin n)) :
    Measurable (medianOfMeans blocks : (Fin n → ℝ) → ℝ) := by
  unfold medianOfMeans
  exact (TauCeti.measurable_orderStatistic (momMedianIndex k)).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_blockSampleMean (blocks i))

lemma medianOfMeans_mono {n k : ℕ} [NeZero k] (blocks : Fin k → Finset (Fin n))
    {x y : Fin n → ℝ} (hxy : ∀ j : Fin n, x j ≤ y j) :
    medianOfMeans blocks x ≤ medianOfMeans blocks y := by
  classical
  have hblk : ∀ i : Fin k, blockSampleMean (blocks i) x ≤ blockSampleMean (blocks i) y := by
    intro i
    unfold blockSampleMean
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hxy j) ?_
    positivity
  unfold medianOfMeans
  rw [TauCeti.orderStatistic_le_iff]
  have hlt :
      (momMedianIndex k : ℕ) <
        (Finset.univ.filter fun i : Fin k ↦
          blockSampleMean (blocks i) y ≤
            TauCeti.orderStatistic (momMedianIndex k)
              (fun i : Fin k ↦ blockSampleMean (blocks i) y)).card := by
    rw [← TauCeti.orderStatistic_le_iff]
  refine hlt.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hblk i).trans hi

/-! ### Centered Block-Average Law, CDF $F_m$, Quantile $Q_m$, and Normal Discrepancy $g(m)$ -/

/-- Centered average $\frac{1}{m} \sum_{j=1}^m y_j - \mu$ of $m$ coordinates shifted by $\mu$. -/
noncomputable def centeredBlockAvg (m : ℕ) (μ : ℝ) (y : Fin m → ℝ) : ℝ :=
  ((m : ℝ)⁻¹ * ∑ j : Fin m, y j) - μ

lemma centeredBlockAvg_def (m : ℕ) (μ : ℝ) (y : Fin m → ℝ) :
    centeredBlockAvg m μ y = ((m : ℝ)⁻¹ * ∑ j : Fin m, y j) - μ := by
  rfl

lemma measurable_centeredBlockAvg (m : ℕ) (μ : ℝ) :
    Measurable (centeredBlockAvg m μ) := by
  unfold centeredBlockAvg
  fun_prop

/-- Distribution of the centered i.i.d. block average
$B_m = \frac{1}{m} \sum_{j=1}^m X_j^* - \mu_{\mathrm{p}}$ for i.i.d. draws from $\mathrm{p}$
(`Definition 3.1`, `paper.tex:161-169`). -/
noncomputable def centeredMeanLaw (p : Measure ℝ) (m : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin m ↦ p).map (centeredBlockAvg m (distMean p))

lemma centeredMeanLaw_def (p : Measure ℝ) (m : ℕ) :
    centeredMeanLaw p m =
      (Measure.pi fun _ : Fin m ↦ p).map (centeredBlockAvg m (distMean p)) := by
  rfl

instance instIsProbabilityMeasureCenteredMeanLaw (p : Measure ℝ) [IsProbabilityMeasure p] (m : ℕ) :
    IsProbabilityMeasure (centeredMeanLaw p m) := by
  rw [centeredMeanLaw_def,
    Measure.isProbabilityMeasure_map_iff (measurable_centeredBlockAvg m (distMean p)).aemeasurable]
  infer_instance

/-- Cumulative distribution function $F_m(x) = \mathbb{P}[B_m \le x]$ of $B_m$
(`Definition 3.1`, `paper.tex:164-169`, `apendice.tex:236`). -/
noncomputable def centeredMeanCdf (p : Measure ℝ) (m : ℕ) : StieltjesFunction ℝ :=
  cdf (centeredMeanLaw p m)

lemma centeredMeanCdf_def (p : Measure ℝ) (m : ℕ) :
    centeredMeanCdf p m = cdf (centeredMeanLaw p m) := by
  rfl

/-- Quantile function $Q_m(q) = \inf \{ x \in \mathbb{R} : q \le \mathbb{P}[B_m \le x] \}$ of $B_m$
(`Definition 3.1`, `\label{def:Q_m}`, `paper.tex:161-169`), defined via the canonical
`MeasureTheory.Measure.quantile` carrier on `centeredMeanLaw p m`. -/
noncomputable def centeredMeanQuantile (p : Measure ℝ) (m : ℕ) (q : ℝ) : ℝ :=
  (centeredMeanLaw p m).quantile q

lemma centeredMeanQuantile_def (p : Measure ℝ) (m : ℕ) (q : ℝ) :
    centeredMeanQuantile p m q = (centeredMeanLaw p m).quantile q := by
  rfl

lemma centeredMeanQuantile_eq_sInf (p : Measure ℝ) (m : ℕ) (q : ℝ) :
    centeredMeanQuantile p m q = sInf {x : ℝ | q ≤ centeredMeanCdf p m x} := by
  rw [centeredMeanQuantile_def, centeredMeanCdf_def]
  exact Measure.quantile_def (centeredMeanLaw p m) q

/-- Standard normal cumulative distribution function $\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$. -/
noncomputable def stdNormalCdf : StieltjesFunction ℝ :=
  cdf (gaussianReal 0 1)

lemma stdNormalCdf_def : stdNormalCdf = cdf (gaussianReal 0 1) := by
  rfl

@[simp]
lemma stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

lemma stdNormalCdf_neg (t : ℝ) : stdNormalCdf (-t) = 1 - stdNormalCdf t :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg t

/-- Uniform normal-approximation discrepancy
$g(m) = \sup_{t \in \mathbb{R}} |F_m(\sigma_{\mathrm{p}} t / \sqrt{m}) - \Phi(t)|$
(`Definition A.1`, `\label{def:gm}`, `apendice.tex:230-237`). -/
noncomputable def normalApproxGap (p : Measure ℝ) (m : ℕ) : ℝ :=
  sSup (range fun t : ℝ ↦ |centeredMeanCdf p m (distStdDev p * t / Real.sqrt m) - stdNormalCdf t|)

lemma normalApproxGap_def (p : Measure ℝ) (m : ℕ) :
    normalApproxGap p m =
      sSup (range fun t : ℝ ↦
        |centeredMeanCdf p m (distStdDev p * t / Real.sqrt m) - stdNormalCdf t|) := by
  rfl

private lemma bddAbove_normalApproxGap_range (p : Measure ℝ) (m : ℕ) :
    BddAbove (range fun t : ℝ ↦
      |centeredMeanCdf p m (distStdDev p * t / Real.sqrt m) - stdNormalCdf t|) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 := cdf_nonneg (centeredMeanLaw p m) (distStdDev p * t / Real.sqrt m)
  have h2 := cdf_le_one (centeredMeanLaw p m) (distStdDev p * t / Real.sqrt m)
  have h3 := cdf_nonneg (gaussianReal 0 1) t
  have h4 := cdf_le_one (gaussianReal 0 1) t
  change |cdf (centeredMeanLaw p m) (distStdDev p * t / Real.sqrt m) -
    cdf (gaussianReal 0 1) t| ≤ 2
  rw [abs_le]
  constructor <;> linarith

lemma abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap (p : Measure ℝ) (m : ℕ) (t : ℝ) :
    |centeredMeanCdf p m (distStdDev p * t / Real.sqrt m) - stdNormalCdf t| ≤
      normalApproxGap p m :=
  le_csSup (bddAbove_normalApproxGap_range p m) (mem_range_self t)

lemma normalApproxGap_nonneg (p : Measure ℝ) (m : ℕ) : 0 ≤ normalApproxGap p m :=
  (abs_nonneg _).trans (abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap p m 0)

lemma normalApproxGap_le_iff {p : Measure ℝ} {m : ℕ} {B : ℝ} :
    normalApproxGap p m ≤ B ↔
      ∀ t : ℝ, |centeredMeanCdf p m (distStdDev p * t / Real.sqrt m) - stdNormalCdf t| ≤ B := by
  rw [normalApproxGap_def]
  exact ⟨fun h t ↦ (le_csSup (bddAbove_normalApproxGap_range p m) (mem_range_self t)).trans h,
    fun h ↦ csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t)⟩

/-! ### Classes of Probability Distributions -/

/-- Class $\mathcal{P}_s$ (`paper.tex:80`): probability distributions on $\mathbb{R}$ with finite
absolute $s$-th moment ($s \ge 1$). -/
structure MemFiniteMomentClass (s : ℝ) (p : Measure ℝ) : Prop where
  /-- `p` is a probability measure on `ℝ`. -/
  isProb : IsProbabilityMeasure p
  /-- The exponent satisfies $1 \le s$. -/
  one_le_exp : 1 ≤ s
  /-- $|x|^s$ is integrable under `p`. -/
  integrable_abs_rpow : Integrable (fun x : ℝ ↦ |x| ^ s) p

lemma MemFiniteMomentClass.integrable_id {s : ℝ} {p : Measure ℝ}
    (hp : MemFiniteMomentClass s p) : Integrable (id : ℝ → ℝ) p := by
  have := hp.isProb
  have hbound : ∀ x : ℝ, ‖x‖ ≤ 1 + |x| ^ s := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : |x| ≤ 1
    · have := Real.rpow_nonneg (abs_nonneg x) s
      linarith
    · push Not at hx
      have h1 : |x| ^ (1 : ℝ) ≤ |x| ^ s :=
        Real.rpow_le_rpow_of_exponent_le hx.le hp.one_le_exp
      rw [Real.rpow_one] at h1
      linarith
  exact Integrable.mono' ((integrable_const (1 : ℝ)).add hp.integrable_abs_rpow)
    aestronglyMeasurable_id (Eventually.of_forall hbound)

lemma MemFiniteMomentClass.memLp_two_of_two_le {s : ℝ} {p : Measure ℝ}
    (hp : MemFiniteMomentClass s p) (hs : 2 ≤ s) : MemLp (id : ℝ → ℝ) 2 p := by
  have := hp.isProb
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  have hbound : ∀ x : ℝ, ‖x ^ 2‖ ≤ 1 + |x| ^ s := by
    intro x
    rw [Real.norm_eq_abs, abs_sq]
    by_cases hx : |x| ≤ 1
    · have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
      have := Real.rpow_nonneg (abs_nonneg x) s
      linarith
    · push Not at hx
      have h2 : |x| ^ (2 : ℝ) ≤ |x| ^ s :=
        Real.rpow_le_rpow_of_exponent_le hx.le hs
      have hsq : |x| ^ (2 : ℝ) = x ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      linarith
  exact Integrable.mono' ((integrable_const (1 : ℝ)).add hp.integrable_abs_rpow)
    (aestronglyMeasurable_id.pow 2) (Eventually.of_forall hbound)

/-- Sub-exponential distribution class $\mathcal{P}_{\mathrm{SE}}$ with moment-growth constant
$c > 0$ (`Section 4.1`, `paper.tex:382-385`, citing Vershynin 2018, Prop. 2.7.1): probability
measures in $\mathcal{P}_2$ satisfying
$(\mathbb{E}|X - \mu_{\mathrm{p}}|^s)^{1/s} \le c \sigma_{\mathrm{p}} s$ for all $s \ge 2$. -/
structure MemSubExponentialClass (c : ℝ) (p : Measure ℝ) : Prop where
  /-- `p` has finite second moment. -/
  memFiniteTwo : MemFiniteMomentClass 2 p
  /-- Sub-exponential constant is positive. -/
  const_pos : 0 < c
  /-- $|x - \mu_{\mathrm{p}}|^s$ is integrable for all $s \ge 2$. -/
  integrable_central_rpow : ∀ s : ℝ, 2 ≤ s → Integrable (fun x : ℝ ↦ |x - distMean p| ^ s) p
  /-- Moment bound $(\mathbb{E}|X - \mu_{\mathrm{p}}|^s)^{1/s} \le c \sigma_{\mathrm{p}} s$
  for all $s \ge 2$. -/
  moment_growth : ∀ s : ℝ, 2 ≤ s → (absCentralMoment p s) ^ (1 / s) ≤ c * distStdDev p * s

/-- Sub-Gaussian distribution class $\mathcal{P}_{\mathrm{SG}}$ with moment-growth constant
$c > 0$ (`Section 4.2`, `paper.tex:430-432`, citing Vershynin 2018, Prop. 2.5.2): probability
measures in $\mathcal{P}_2$ satisfying
$(\mathbb{E}|X - \mu_{\mathrm{p}}|^s)^{1/s} \le c \sigma_{\mathrm{p}} \sqrt{s}$ for all
$s \ge 2$. -/
structure MemSubGaussianClass (c : ℝ) (p : Measure ℝ) : Prop where
  /-- `p` has finite second moment. -/
  memFiniteTwo : MemFiniteMomentClass 2 p
  /-- Sub-Gaussian constant is positive. -/
  const_pos : 0 < c
  /-- $|x - \mu_{\mathrm{p}}|^s$ is integrable for all $s \ge 2$. -/
  integrable_central_rpow : ∀ s : ℝ, 2 ≤ s → Integrable (fun x : ℝ ↦ |x - distMean p| ^ s) p
  /-- Moment bound $(\mathbb{E}|X - \mu_{\mathrm{p}}|^s)^{1/s} \le c \sigma_{\mathrm{p}} \sqrt{s}$
  for all $s \ge 2$. -/
  moment_growth :
    ∀ s : ℝ, 2 ≤ s → (absCentralMoment p s) ^ (1 / s) ≤ c * distStdDev p * Real.sqrt s

/-- Inclusion $\mathcal{P}_{\mathrm{SG}} \subseteq \mathcal{P}_{\mathrm{SE}}$ (`paper.tex:433`). -/
lemma MemSubGaussianClass.toSubExponential {c : ℝ} {p : Measure ℝ}
    (hp : MemSubGaussianClass c p) : MemSubExponentialClass c p where
  memFiniteTwo := hp.memFiniteTwo
  const_pos := hp.const_pos
  integrable_central_rpow := hp.integrable_central_rpow
  moment_growth s hs := by
    refine (hp.moment_growth s hs).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp.const_pos.le (distStdDev_nonneg p))
    have hs0 : 0 ≤ s := by linarith
    have hsq : Real.sqrt s ≤ s := by
      nlinarith [Real.sq_sqrt hs0, Real.sqrt_nonneg s]
    exact hsq

/-- Moment-matched sub-Gaussian class $\mathcal{P}_{\mathrm{SG}}^s$ for integer $s \ge 3$
(`Definition 4.1`, `paper.tex:437-443`, together with the standardized density bound $M > 0$ from
the cited fast Berry–Esseen theorem of Johnston `arXiv:2305.18138`, Theorem 1.1; see
`README.md#formalization-notes`):
non-degenerate distributions $\mathrm{p} \in \mathcal{P}_{\mathrm{SG}}$ whose standardized law
$(X - \mu_{\mathrm{p}}) / \sigma_{\mathrm{p}}$ has Lebesgue density bounded by $M$ and matches all
moments of order $1 \le j \le s$ of $\mathcal{N}(0, 1)$. -/
structure MemMomentMatchedSubGaussianClass (s : ℕ) (c M : ℝ) (p : Measure ℝ) : Prop where
  /-- Order parameter satisfies $3 \le s$. -/
  three_le_order : 3 ≤ s
  /-- `p` belongs to $\mathcal{P}_{\mathrm{SG}}(c)$. -/
  memSubGaussian : MemSubGaussianClass c p
  /-- Standardized density bound is positive. -/
  density_bound_pos : 0 < M
  /-- Non-degenerate positive standard deviation $\sigma_{\mathrm{p}} > 0$. -/
  stdDev_pos : 0 < distStdDev p
  /-- Standardized distribution $(X - \mu_{\mathrm{p}}) / \sigma_{\mathrm{p}}$ is dominated by
  $M$ times Lebesgue measure (hence absolutely continuous with density bounded a.e. by $M$). -/
  standardized_le_smul_volume :
    p.map (fun x : ℝ ↦ (x - distMean p) / distStdDev p) ≤ ENNReal.ofReal M • volume
  /-- First $s$ standardized moments match those of $\mathcal{N}(0, 1)$. -/
  moment_match :
    ∀ j : ℕ, 1 ≤ j → j ≤ s →
      (∫ x : ℝ, ((x - distMean p) / distStdDev p) ^ j ∂p) =
        ∫ z : ℝ, z ^ j ∂gaussianReal 0 1

/-- Symmetry around the mean $\mathcal{P}_{\mathrm{sym}}$ (`Section 5`, `paper.tex:467`):
$X - \mu_{\mathrm{p}}$ and $-(X - \mu_{\mathrm{p}})$ have the same distribution when
$X \sim \mathrm{p}$. -/
def IsMeanSymmetric (p : Measure ℝ) : Prop :=
  p.map (fun x : ℝ ↦ x - distMean p) = p.map (fun x : ℝ ↦ -(x - distMean p))

lemma isMeanSymmetric_def (p : Measure ℝ) :
    IsMeanSymmetric p =
      (p.map (fun x : ℝ ↦ x - distMean p) = p.map (fun x : ℝ ↦ -(x - distMean p))) := by
  rfl

/-- Symmetric linear-quantile class $\mathcal{P}_{\mathrm{sym}}^{\varepsilon_0, c}$
(`Definition 5.1`, `\label{def:psym}`, `paper.tex:469-477`): distributions
$\mathrm{p} \in \mathcal{P}_{\mathrm{sym}} \cap \mathcal{P}_2$ satisfying
$Q_m(1 / 2 + \varepsilon) \le c (\sigma_{\mathrm{p}} / \sqrt{m}) \varepsilon$ for all
$\varepsilon \in [0, \varepsilon_0]$ and $m \ge 1$. -/
structure MemLinearQuantileSymmetricClass (ε₀ c : ℝ) (p : Measure ℝ) : Prop where
  /-- Neighborhood radius is positive. -/
  eps_pos : 0 < ε₀
  /-- Neighborhood radius satisfies $\varepsilon_0 < 1 / 3$. -/
  eps_lt_one_third : ε₀ < 1 / 3
  /-- Slope constant satisfies $c > 5$. -/
  five_lt_const : 5 < c
  /-- `p` belongs to $\mathcal{P}_2$. -/
  memFiniteTwo : MemFiniteMomentClass 2 p
  /-- `p` is symmetric around $\mu_{\mathrm{p}}$. -/
  isSymmetric : IsMeanSymmetric p
  /-- Linear bound on $Q_m(1 / 2 + \varepsilon)$ near the median for every block size $m \ge 1$. -/
  quantile_linear_bound :
    ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      centeredMeanQuantile p m (1 / 2 + ε) ≤ c * (distStdDev p / Real.sqrt m) * ε

/-! ### Non-Vacuity: Gaussian Distributions Inhabit the Moment Class -/

/-- Every Gaussian distribution $\mathcal{N}(\mu, v)$ belongs to $\mathcal{P}_2$ with mean $\mu$
and standard deviation $\sqrt{v}$. -/
theorem memFiniteMomentClass_two_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    MemFiniteMomentClass 2 (gaussianReal μ v) ∧
      distMean (gaussianReal μ v) = μ ∧
      distStdDev (gaussianReal μ v) = Real.sqrt v := by
  refine ⟨⟨inferInstance, by norm_num, ?_⟩, ?_, ?_⟩
  · have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp (memLp_id_gaussianReal 2)
    refine hint.congr (Eventually.of_forall fun x ↦ ?_)
    change x ^ 2 = |x| ^ (2 : ℝ)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  · simp [distMean]
  · simp [distStdDev]

end Papers.arxiv_2510_07867
