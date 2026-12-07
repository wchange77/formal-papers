module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_09127.Converse
public import Papers.arxiv_2602_09127.Defs
public import Papers.arxiv_2602_09127.OrderQuantiles
public import Papers.arxiv_2602_09127.ScoreGain
public import Papers.arxiv_2602_09127.WeakScreening

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2602_09127.BenchmarkModel
import Papers.arxiv_2602_09127.InformationTools
import Papers.arxiv_2602_09127.SigmoidKLBounds
import Papers.arxiv_2602_09127.TopScoreAsymptotics

/-!
# Score-Based Verification Achievability in Weak-Screening Regimes

Joint $(\varepsilon \to 0^+, K \to \infty)$ achievability family `WeakScreeningFamily`, mutual
independence and monotone score-ranking invariance of top-$B$ verification under decoupled
weak-screening channels, Theorem 8 (`thm:score-achievability`, `eq:score-achievability`), and
Corollary 9 (`cor:tight-sqrt`, `eq:inner-sqrt` and `eq:outer-sqrt`) for `arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.WeakScreeningFamily`, `WeakScreeningFamily.hp`,
  `WeakScreeningFamily.Iver_nonneg`, `WeakScreeningFamily.indep_scores`,
  `WeakScreeningFamily.topBScorePolicy_ae_eq`: family of decoupled weak-screening windows indexed
  by `(ε, K)` with common standardized atomless score law, derived independence of recovered
  scores, and almost-everywhere equivalence between top-$B$ Bayes scores and top-$B$ latent scores.
- `Papers.arxiv_2602_09127.score_achievability`: Theorem 8 (`thm:score-achievability`,
  `eq:score-achievability`), establishing the joint $\varepsilon \to 0^+$, $K \to \infty$
  square-root information-gain lower bound for `topBScorePolicy` with remainder
  $o(\sqrt{J K B})$.
- `Papers.arxiv_2602_09127.minBayesRisk_score_achievability`,
  `Papers.arxiv_2602_09127.tight_sqrt_scaling`: Corollary 9 (`cor:tight-sqrt`,
  `eq:inner-sqrt` and `eq:outer-sqrt`), pairing the score-based inner bound with the universal
  converse outer bound for minimum Bayes log-loss $D^\star(K, B)$.

## Source correspondence

- `sections/theory.tex`: decoupled claims `\label{asmp:decoupled-claims}`, score-based
  achievability `\label{thm:score-achievability}`, and tight square-root scaling
  `\label{cor:tight-sqrt}`.
- `sections/appendices.tex`: proof of `\label{thm:score-achievability}` (lines 304–484) and proof
  of `\label{cor:tight-sqrt}` (lines 486–491).

## Formalization Notes

- Unshifted log-odds intercept repair for `\label{asmp:weak-screening}`
  (`sections/theory.tex:121-128`): `WeakScreeningFamily` uses the
  repaired `IsWeakScreeningRecord` with `bayesConsistentIntercept`, enabling general prevalences
  $p \in (0, 1)$ including $p \neq 1 / 2$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_09127

open Filter MeasureTheory ProbabilityTheory InformationTheory Asymptotics
open scoped ENNReal NNReal Topology

section WeakScreeningFamilySection

/-- Joint $(\varepsilon, K)$-indexed family of decoupled weak-screening verification windows sharing
a fixed standardized atomless score law `scoreLaw`, informative prevalence `p`, and verification
information `Iver` (`thm:score-achievability`, `cor:tight-sqrt`). -/
structure WeakScreeningFamily (𝓣₀ 𝓩 𝓥 : Type*) [MeasurableSpace 𝓣₀] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] where
  /-- Common informative-record prevalence $p \in (0, 1)$. -/
  p : ℝ
  /-- Common verification information
  $I_{\mathrm{ver}} = \mathrm{I}(\Theta_i; V_i \mid T_i = 1)$. -/
  Iver : ℝ
  /-- Common marginal distribution $\mu_G$ of the standardized weak-screening score $G$. -/
  scoreLaw : Measure ℝ
  /-- `scoreLaw` is a probability measure. -/
  scoreLaw_prob : IsProbabilityMeasure scoreLaw
  /-- `scoreLaw` has a continuous cumulative distribution function (atomless score). -/
  scoreLaw_cont : Continuous (cdf scoreLaw)
  /-- Zero mean $\mathbb{E}[G] = 0$. -/
  scoreLaw_mean : ∫ g, g ∂scoreLaw = 0
  /-- Unit second moment $\mathbb{E}[G^2] = 1$. -/
  scoreLaw_sq : ∫ g, g ^ 2 ∂scoreLaw = 1
  /-- Finite absolute third moment $\mathbb{E}[|G|^3] < \infty$. -/
  scoreLaw_cube : Integrable (fun g ↦ |g| ^ 3) scoreLaw
  /-- Window sample space at screening strength $\varepsilon$ and inspection count $K$. -/
  Ω : ℝ → ℕ → Type*
  /-- Measurable space structure on `Ω ε K`. -/
  instMeas : ∀ ε K, MeasurableSpace (Ω ε K)
  /-- Ambient probability measure on `Ω ε K`. -/
  P : ∀ ε K, Measure (Ω ε K)
  /-- Each window measure `P ε K` is a probability measure. -/
  prob : ∀ ε K, IsProbabilityMeasure (P ε K)
  /-- Decoupled per-record latent claims $\Theta_1, \dots, \Theta_K$. -/
  Θ : ∀ ε K, Fin K → Ω ε K → 𝓣₀
  /-- Per-record informative indicators $T_1, \dots, T_K$. -/
  T : ∀ ε K, Fin K → Ω ε K → Bool
  /-- Per-record screening statistics $Z_1, \dots, Z_K$. -/
  Z : ∀ ε K, Fin K → Ω ε K → 𝓩
  /-- Per-record standardized weak-screening scores $G_1, \dots, G_K$. -/
  G : ∀ ε K, Fin K → Ω ε K → ℝ
  /-- Per-record verification outputs $V_1, \dots, V_K$. -/
  V : ∀ ε K, Fin K → Ω ε K → 𝓥
  /-- Decoupled claim channel assumption (`asmp:decoupled-claims`) at every $(\varepsilon, K)$ with
  $\varepsilon \ge 0$. -/
  channel : ∀ ε K, 0 ≤ ε →
    let _ := instMeas ε K
    IsDecoupledClaimChannel (P ε K) (Θ ε K) (T ε K) (Z ε K) (V ε K)
      p (weakScreeningQuality scoreLaw p ε) Iver
  /-- Repaired Bayes-consistent weak-screening assumption (`asmp:weak-screening`) on every record
  at $\varepsilon \ge 0$. -/
  weak_screening : ∀ ε K, 0 ≤ ε → ∀ i : Fin K,
    let _ := instMeas ε K
    IsWeakScreeningRecord (P ε K) (T ε K i) (Z ε K i) (G ε K i) p ε
  /-- Every record score $G_i$ has common marginal law `scoreLaw`. -/
  map_score : ∀ ε K, 0 ≤ ε → ∀ i : Fin K,
    let _ := instMeas ε K
    (P ε K).map (G ε K i) = scoreLaw

/-- Scoped measurable-space instance for windows of a `WeakScreeningFamily`. -/
scoped instance instMeasWeakScreeningFamily {𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] (fam : WeakScreeningFamily 𝓣₀ 𝓩 𝓥)
    (ε : ℝ) (K : ℕ) : MeasurableSpace (fam.Ω ε K) :=
  fam.instMeas ε K

/-- Scoped probability-measure instance for windows of a `WeakScreeningFamily`. -/
scoped instance instProbWeakScreeningFamily {𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] (fam : WeakScreeningFamily 𝓣₀ 𝓩 𝓥)
    (ε : ℝ) (K : ℕ) : IsProbabilityMeasure (fam.P ε K) :=
  fam.prob ε K

private lemma integrable_id_of_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hcube : Integrable (fun g : ℝ ↦ |g| ^ 3) μ) : Integrable id μ :=
  ((integrable_const (1 : ℝ)).add hcube).mono' aestronglyMeasurable_id
    (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply, id_eq]
      by_cases hg : |g| ≤ 1
      · linarith [pow_nonneg (abs_nonneg g) 3]
      · push Not at hg; linarith [pow_le_pow_right₀ hg.le (by norm_num : 1 ≤ 3)])

private lemma integrable_sq_of_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hcube : Integrable (fun g : ℝ ↦ |g| ^ 3) μ) : Integrable (fun g : ℝ ↦ g ^ 2) μ :=
  ((integrable_const (1 : ℝ)).add hcube).mono' (continuous_pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g), Pi.add_apply, ← sq_abs]
      by_cases hg : |g| ≤ 1
      · have hle : |g| ^ 2 ≤ 1 := by nlinarith [abs_nonneg g]
        linarith [pow_nonneg (abs_nonneg g) 3]
      · push Not at hg; linarith [pow_le_pow_right₀ hg.le (by norm_num : 2 ≤ 3)])

/-- Every `WeakScreeningFamily` has prevalence `fam.p ∈ Set.Ioo 0 1`. -/
theorem WeakScreeningFamily.hp {𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace 𝓣₀] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] (fam : WeakScreeningFamily 𝓣₀ 𝓩 𝓥) : fam.p ∈ Set.Ioo 0 1 :=
  (fam.channel 0 1 le_rfl).hp

/-- Every `WeakScreeningFamily` has nonnegative verification information `0 ≤ fam.Iver`. -/
theorem WeakScreeningFamily.Iver_nonneg {𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace 𝓣₀] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] (fam : WeakScreeningFamily 𝓣₀ 𝓩 𝓥) : 0 ≤ fam.Iver := by
  have h := (fam.channel 0 1 le_rfl).record_verif_channel 0
  rw [← h.2, verifInfo_def]
  exact mutualInfoBits_nonneg _ _ _

/-- For every $\varepsilon > 0$, the latent screening scores $(G_1, \dots, G_K)$ are mutually
independent across $i \in \mathrm{Fin}\,K$, derived from `channel.indep_screen` and the
log-odds representation `(logit (bayesScore ...) - s_ε) / ε`. -/
theorem WeakScreeningFamily.indep_scores {𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace 𝓣₀] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] (fam : WeakScreeningFamily 𝓣₀ 𝓩 𝓥) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    iIndepFun (fam.G ε K) (fam.P ε K) := by
  let s_ε : ℝ := bayesConsistentIntercept fam.scoreLaw fam.p ε
  let φ : Fin K → 𝓩 → ℝ := fun i z ↦
    (logit (bayesScore (fam.P ε K) (fam.T ε K i) (fam.Z ε K i) z) - s_ε) / ε
  have hφ : ∀ i : Fin K, Measurable (φ i) := fun i ↦ by
    dsimp only [φ]
    simp_rw [logit_def]
    have hm_log : Measurable (fun u : ℝ ↦ Real.log (u / (1 - u))) :=
      Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))
    exact ((hm_log.comp (measurable_bayesScore (fam.P ε K) (fam.T ε K i) (fam.Z ε K i))).sub
      measurable_const).div_const ε
  have hind_φ : iIndepFun (fun i ω ↦ φ i (fam.Z ε K i ω)) (fam.P ε K) :=
    (fam.channel ε K hε.le).indep_screen.comp (fun i tz ↦ φ i tz.2)
      fun i ↦ (hφ i).comp measurable_snd
  refine hind_φ.congr fun i ↦ ?_
  have hw := (isWeakScreeningRecord_iff.1 (fam.weak_screening ε K hε.le i)).2.2.2.2.2.2.1
  rw [fam.map_score ε K hε.le i] at hw
  filter_upwards [hw] with ω ⟨_, hlog⟩
  have hε0 : ε ≠ 0 := hε.ne'
  dsimp [φ, s_ε]
  rw [hlog]
  field_simp
  ring

/-- For every $\varepsilon > 0$ and budget $B \in \mathbb{N}$, the top-$B$ Bayes-score mask
`topBScorePolicy B` agrees almost surely with `topBMask B` applied directly to the latent
scores $(G_1, \dots, G_K)$ (`appendices.tex:317-320`). -/
theorem WeakScreeningFamily.topBScorePolicy_ae_eq {𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] (fam : WeakScreeningFamily 𝓣₀ 𝓩 𝓥) {ε : ℝ}
    (hε : 0 < ε) (K B : ℕ) :
    topBScorePolicy B (fam.P ε K) (fam.T ε K) (fam.Z ε K) =ᵐ[fam.P ε K]
      fun ω ↦ topBMask B (fun i : Fin K ↦ fam.G ε K i ω) := by
  let s_ε : ℝ := bayesConsistentIntercept fam.scoreLaw fam.p ε
  have hae_all : ∀ᵐ ω ∂(fam.P ε K), ∀ i : Fin K,
      bayesScore (fam.P ε K) (fam.T ε K i) (fam.Z ε K i) (fam.Z ε K i ω) =
        Real.sigmoid (s_ε + ε * fam.G ε K i ω) := by
    rw [ae_all_iff]
    intro i
    have hw := (isWeakScreeningRecord_iff.1 (fam.weak_screening ε K hε.le i)).2.2.2.2.2.2.1
    rw [fam.map_score ε K hε.le i] at hw
    exact hw.mono fun ω hω ↦ mem_Ioo_and_logit_eq_iff_eq_sigmoid.1 hω
  have hstrict : StrictMono (fun g : ℝ ↦ Real.sigmoid (s_ε + ε * g)) :=
    Real.sigmoid_strictMono.comp ((strictMono_id.const_mul hε).const_add s_ε)
  filter_upwards [hae_all] with ω hω
  rw [topBScorePolicy_def]
  dsimp only
  have hcomp : (fun i : Fin K ↦ Real.sigmoid (s_ε + ε * fam.G ε K i ω)) =
      (fun g : ℝ ↦ Real.sigmoid (s_ε + ε * g)) ∘ (fun i ↦ fam.G ε K i ω) := rfl
  rw [show (fun i ↦ bayesScore (fam.P ε K) (fam.T ε K i) (fam.Z ε K i) (fam.Z ε K i ω)) =
      (fun i ↦ Real.sigmoid (s_ε + ε * fam.G ε K i ω)) from funext hω,
    hcomp, topBMask_comp_strictMono B hstrict]

end WeakScreeningFamilySection

section AchievabilityTheorems

private lemma eventually_one_le_floor_and_le_of_Ioo {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ᶠ K : ℕ in atTop, 1 ≤ ⌊α * (K : ℝ)⌋₊ ∧ ⌊α * (K : ℝ)⌋₊ ≤ K := by
  filter_upwards [(tendsto_nat_floor_mul_atTop α hα.1).eventually (eventually_ge_atTop 1)]
    with K hK1
  exact ⟨hK1, Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg K) hα.2.le)⟩

private lemma sqrt_fac_eq {p J ε : ℝ} {K B : ℕ} (hp : p ∈ Set.Ioo 0 1) (hJ : 0 < J)
    (hK : (0 : ℝ) < K) (hB : (0 : ℝ) < B) :
    (p * (1 - p) * ε * (B : ℝ)) / √(J * (K : ℝ) * (B : ℝ)) =
      √(2 * Real.log 2 * p * (1 - p)) *
        (ε * p * (1 - p) / √(2 * Real.log 2 * p * (1 - p) * J)) *
        √((B : ℝ) / (K : ℝ)) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcp : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.2 hp.2)
  have hden1 : 0 < √(2 * Real.log 2 * p * (1 - p) * J) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos (mul_pos (mul_pos two_pos hln2) hp.1) (sub_pos.2 hp.2)) hJ)
  have hden2 : 0 < √(J * (K : ℝ) * (B : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos hJ hK) hB)
  have hsq_id : √(2 * Real.log 2 * p * (1 - p) * J) * (B : ℝ) =
      √(2 * Real.log 2 * p * (1 - p)) * √((B : ℝ) / (K : ℝ)) * √(J * (K : ℝ) * (B : ℝ)) := by
    have hnn1 : 0 ≤ 2 * Real.log 2 * p * (1 - p) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hln2.le) hp.1.le) (sub_nonneg.2 hp.2.le)
    have hnn2 : 0 ≤ (B : ℝ) / (K : ℝ) := div_nonneg hB.le hK.le
    rw [Real.sqrt_mul hnn1 J, mul_assoc (√(2 * Real.log 2 * p * (1 - p))) (√J) (B : ℝ),
      mul_assoc (√(2 * Real.log 2 * p * (1 - p))) (√((B : ℝ) / (K : ℝ))) _]
    congr 1
    rw [← Real.sqrt_mul hnn2 (J * K * B)]
    rw [show √J * (B : ℝ) = √(J * (B : ℝ) ^ 2) by rw [Real.sqrt_mul hJ.le, Real.sqrt_sq hB.le]]
    congr 1
    field_simp [hK.ne']
  calc (p * (1 - p) * ε * (B : ℝ)) / √(J * (K : ℝ) * (B : ℝ))
      = ((ε * p * (1 - p)) * (B : ℝ)) / √(J * (K : ℝ) * (B : ℝ)) := by ring
    _ = ((ε * p * (1 - p) / √(2 * Real.log 2 * p * (1 - p) * J)) *
          (√(2 * Real.log 2 * p * (1 - p) * J) * (B : ℝ))) / √(J * (K : ℝ) * (B : ℝ)) := by
        rw [← mul_assoc (ε * p * (1 - p) / √(2 * Real.log 2 * p * (1 - p) * J)),
          div_mul_cancel₀ _ hden1.ne']
    _ = ((ε * p * (1 - p) / √(2 * Real.log 2 * p * (1 - p) * J)) *
          (√(2 * Real.log 2 * p * (1 - p)) * √((B : ℝ) / (K : ℝ)) *
            √(J * (K : ℝ) * (B : ℝ)))) / √(J * (K : ℝ) * (B : ℝ)) := by rw [hsq_id]
    _ = √(2 * Real.log 2 * p * (1 - p)) *
          (ε * p * (1 - p) / √(2 * Real.log 2 * p * (1 - p) * J)) *
          √((B : ℝ) / (K : ℝ)) := by field_simp [hden2.ne']

/-- **Theorem 8 (`thm:score-achievability`, `eq:score-achievability`)**: in the joint limit
$\varepsilon \to 0^+$ and $K \to \infty$ with fixed $\alpha \in (0, 1)$ and $B = \lfloor \alpha K
\rfloor$, the top-$B$ score-based verification policy achieves information gain
$\mathrm{H}(\Theta) - D(K, B) \ge \min\{\mathrm{H}(\Theta),\, I_{\mathrm{ver}}(B p +
c_G(p, \alpha)\sqrt{J K B})\} + o(\sqrt{J K B})$. -/
theorem score_achievability {𝓣₀ 𝓩 𝓥 : Type*} [Fintype 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSingletonClass 𝓣₀] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    (fam : WeakScreeningFamily 𝓣₀ 𝓩 𝓥) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let B : ℕ → ℕ := fun K ↦ ⌊α * (K : ℝ)⌋₊
    let J : ℝ → ℝ := fun ε ↦ weakScreeningQuality fam.scoreLaw fam.p ε
    let gain : ℝ × ℕ → ℝ := fun x ↦
      entropyBits (fun ω i ↦ fam.Θ x.1 x.2 i ω) (fam.P x.1 x.2) -
        policyBayesRisk (fam.P x.1 x.2) (fun ω i ↦ fam.Θ x.1 x.2 i ω)
          (fam.T x.1 x.2) (fam.Z x.1 x.2) (fam.V x.1 x.2)
          (topBScorePolicy (B x.2) (fam.P x.1 x.2) (fam.T x.1 x.2) (fam.Z x.1 x.2))
    let rhs : ℝ × ℕ → ℝ := fun x ↦
      fam.Iver * ((B x.2 : ℝ) * fam.p +
        leverageConst fam.scoreLaw fam.p α * √(J x.1 * (x.2 : ℝ) * (B x.2 : ℝ)))
    let rem : ℝ × ℕ → ℝ := fun x ↦ gain x - rhs x
    rem =o[(𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℕ)]
        (fun x ↦ √(J x.1 * (x.2 : ℝ) * (B x.2 : ℝ))) ∧
      ∀ (ε : ℝ) (K : ℕ),
        min (entropyBits (fun ω i ↦ fam.Θ ε K i ω) (fam.P ε K)) (rhs (ε, K)) + rem (ε, K) ≤
          gain (ε, K) := by
  intro B J gain rhs rem
  refine ⟨?_, fun ε K ↦ by
    dsimp only [rem]; linarith [min_le_right (entropyBits (fun ω i ↦ fam.Θ ε K i ω) (fam.P ε K))
      (rhs (ε, K))]⟩
  have _ : IsProbabilityMeasure fam.scoreLaw := fam.scoreLaw_prob
  have _ : NullSingletonClass fam.scoreLaw :=
    (continuous_cdf_iff_nullSingletonClass fam.scoreLaw).1 fam.scoreLaw_cont
  have hp := fam.hp
  have hIver := fam.Iver_nonneg
  have hcp_pos : 0 < fam.p * (1 - fam.p) := mul_pos hp.1 (sub_pos.2 hp.2)
  have hcp_le : fam.p * (1 - fam.p) ≤ 1 := by nlinarith [hp.1, hp.2]
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hint1 : Integrable id fam.scoreLaw := integrable_id_of_abs_cube fam.scoreLaw_cube
  have hint2 : Integrable (fun g : ℝ ↦ g ^ 2) fam.scoreLaw :=
    integrable_sq_of_abs_cube fam.scoreLaw_cube
  have hL2 : MemLp id 2 fam.scoreLaw :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hint2
  obtain ⟨C_s, hCs_pos, ε₁, hε₁_pos, hCs_bd⟩ :=
    abs_bayesConsistentIntercept_sub_logit_le hp fam.scoreLaw_mean hL2
  let ε₀ : ℝ := min ε₁ 1
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos zero_lt_one
  let C_2 : ℝ := C_s + (1 / 4) * C_s ^ 2
  have hC2_nn : 0 ≤ C_2 := by dsimp [C_2]; positivity
  let κ_p : ℝ := √(2 * Real.log 2 * fam.p * (1 - fam.p))
  have hκ_pos : 0 < κ_p := Real.sqrt_pos.2 (by nlinarith [hln2_pos, hcp_pos])
  let r_J : ℝ → ℝ := fun ε ↦
    ε * fam.p * (1 - fam.p) / √(2 * Real.log 2 * fam.p * (1 - fam.p) * J ε)
  let r_B : ℕ → ℝ := fun K ↦ √((B K : ℝ) / (K : ℝ))
  let M_B : ℕ → ℝ := fun K ↦
    (B K : ℝ)⁻¹ * ∫ y : Fin K → ℝ, topBSum (B K) y ∂Measure.pi (fun _ : Fin K ↦ fam.scoreLaw)
  let L : Filter (ℝ × ℕ) := (𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℕ)
  have hε_ev : ∀ᶠ x in L, x.1 ∈ Set.Ioo 0 ε₀ :=
    tendsto_fst.eventually (Ioo_mem_nhdsGT hε₀_pos)
  have hK_ev : ∀ᶠ x in L, 1 ≤ B x.2 ∧ B x.2 ≤ x.2 :=
    tendsto_snd.eventually (eventually_one_le_floor_and_le_of_Ioo hα)
  have hden_nz : ∀ᶠ x in L, √(J x.1 * (x.2 : ℝ) * (B x.2 : ℝ)) = 0 → rem x = 0 := by
    filter_upwards [hε_ev, hK_ev] with x hxε hxK h0
    exfalso
    have hJpos : 0 < J x.1 :=
      weakScreeningQuality_pos hp hxε.1.ne' fam.scoreLaw_mean fam.scoreLaw_sq
    have hKpos : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hxK.1.trans hxK.2
    have hBpos : (0 : ℝ) < (B x.2 : ℝ) := by exact_mod_cast hxK.1
    exact (Real.sqrt_pos.2 (mul_pos (mul_pos hJpos hKpos) hBpos)).ne' h0
  rw [Asymptotics.isLittleO_iff_tendsto' hden_nz]
  let tailErr : ℝ × ℕ → ℝ := fun x ↦
    ((∫ ω, (∑ i : Fin x.2, if topBScorePolicy (B x.2) (fam.P x.1 x.2) (fam.T x.1 x.2)
          (fam.Z x.1 x.2) ω i then bayesScore (fam.P x.1 x.2) (fam.T x.1 x.2 i)
          (fam.Z x.1 x.2 i) (fam.Z x.1 x.2 i ω) else 0) ∂(fam.P x.1 x.2)) -
        ((B x.2 : ℝ) * fam.p +
          fam.p * (1 - fam.p) * x.1 * (B x.2 : ℝ) * M_B x.2)) /
      √(J x.1 * (x.2 : ℝ) * (B x.2 : ℝ))
  let leadErr : ℝ × ℕ → ℝ := fun x ↦
    κ_p * r_J x.1 * r_B x.2 * M_B x.2 - leverageConst fam.scoreLaw fam.p α
  have hr_J_lim : Tendsto (fun x : ℝ × ℕ ↦ r_J x.1) L (𝓝 1) :=
    (screeningQuality_asymptotic hp fam.scoreLaw_mean fam.scoreLaw_sq fam.scoreLaw_cube).2.comp
      tendsto_fst
  have hr_B_div_lim : Tendsto (fun x : ℝ × ℕ ↦ (B x.2 : ℝ) / (x.2 : ℝ)) L (𝓝 α) :=
    ((tendsto_nat_floor_mul_div_atTop hα.1.le).comp tendsto_natCast_atTop_atTop).comp tendsto_snd
  have hr_B_lim : Tendsto (fun x : ℝ × ℕ ↦ r_B x.2) L (𝓝 √α) :=
    (Real.continuous_sqrt.tendsto α).comp hr_B_div_lim
  have hK_div_B_lim : Tendsto (fun x : ℝ × ℕ ↦ (x.2 : ℝ) / (B x.2 : ℝ)) L (𝓝 α⁻¹) := by
    simpa [inv_div] using hr_B_div_lim.inv₀ hα.1.ne'
  have hM_B_lim : Tendsto (fun x : ℝ × ℕ ↦ M_B x.2) L (𝓝 (tailMean fam.scoreLaw α)) :=
    (tendsto_integral_pi_topBSum_div_floor hint1 hα).comp tendsto_snd
  have heps_lim : Tendsto (fun x : ℝ × ℕ ↦ x.1) L (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).comp tendsto_fst
  have hlead_lim : Tendsto leadErr L (𝓝 0) := by
    have hlim := (((tendsto_const_nhds (x := κ_p)).mul hr_J_lim).mul hr_B_lim).mul hM_B_lim
    have hlev : κ_p * 1 * √α * tailMean fam.scoreLaw α =
        leverageConst fam.scoreLaw fam.p α := by
      have hnn : 0 ≤ 2 * Real.log 2 * fam.p * (1 - fam.p) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hln2_pos.le) hp.1.le) (sub_nonneg.2 hp.2.le)
      dsimp only [κ_p]
      rw [mul_one, leverageConst_def, ← Real.sqrt_mul hnn α]
    have hlim2 := hlim.sub_const (leverageConst fam.scoreLaw fam.p α)
    rw [hlev, sub_self] at hlim2
    simpa only [leadErr] using hlim2
  have htail_bound_lim : Tendsto (fun x : ℝ × ℕ ↦
      ((C_2 + (1 / 4) * ((x.2 : ℝ) / (B x.2 : ℝ))) / (fam.p * (1 - fam.p))) *
        κ_p * x.1 * r_J x.1 * r_B x.2) L (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ × ℕ ↦
        (C_2 + (1 / 4) * ((x.2 : ℝ) / (B x.2 : ℝ))) / (fam.p * (1 - fam.p)))
        L (𝓝 ((C_2 + (1 / 4) * α⁻¹) / (fam.p * (1 - fam.p)))) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hK_div_B_lim)).div_const _)
    simpa using (((((hc.mul_const κ_p).mul heps_lim).mul hr_J_lim).mul hr_B_lim))
  have htail_lim : Tendsto tailErr L (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htail_bound_lim
    filter_upwards [hε_ev, hK_ev] with x hxε hxK
    rcases x with ⟨ε, K⟩
    dsimp only at hxε hxK ⊢
    have hε_pos : 0 < ε := hxε.1
    have hε_le1 : ε ≤ 1 := hxε.2.le.trans (min_le_right _ _)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hxK.1.trans hxK.2
    have hB_pos : (0 : ℝ) < (B K : ℝ) := by exact_mod_cast hxK.1
    have hJ_pos : 0 < J ε :=
      weakScreeningQuality_pos hp hε_pos.ne' fam.scoreLaw_mean fam.scoreLaw_sq
    have hden_pos : 0 < √(J ε * (K : ℝ) * (B K : ℝ)) := by positivity
    let P := fam.P ε K
    let T := fam.T ε K
    let Z := fam.Z ε K
    let G := fam.G ε K
    let s_ε : ℝ := bayesConsistentIntercept fam.scoreLaw fam.p ε
    let s_0 : ℝ := logit fam.p
    let Δ : ℝ := s_ε - s_0
    have hΔ_bd : |Δ| ≤ C_s * ε ^ 2 :=
      hCs_bd ε ⟨hε_pos.le, hxε.2.le.trans (min_le_left _ _)⟩
    have hch := fam.channel ε K hε_pos.le
    have hS_meas : Measurable (topBScorePolicy (B K) P T Z) :=
      (isBudgetPolicy_topBScorePolicy (B K) P (fun ω i ↦ fam.Θ ε K i ω) T Z
        (fam.V ε K)).measurable_select hch.measurable_screen
    have hG_meas : ∀ i : Fin K, Measurable (G i) := fun i ↦
      (isWeakScreeningRecord_iff.1 (fam.weak_screening ε K hε_pos.le i)).2.2.2.2.1
    have hF_meas : Measurable (fun ω ↦ ∑ i ∈ topBSet (B K) (fun j ↦ G j ω),
        Real.sigmoid (s_ε + ε * G i ω)) := by
      have heq : (fun ω ↦ ∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) =
          fun ω ↦ ∑ i : Fin K,
            if topBMask (B K) (fun j ↦ G j ω) i then Real.sigmoid (s_ε + ε * G i ω) else 0 := by
        ext ω; rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact (continuous_sigmoid.measurable.comp (measurable_const.add
        (measurable_const.mul (hG_meas i)))).ite
        (((measurable_pi_apply i).comp ((measurable_topBMask (B K) K).comp
          (measurable_pi_iff.2 hG_meas))) (measurableSet_singleton true)) measurable_const
    have hF_int : Integrable (fun ω ↦ ∑ i ∈ topBSet (B K) (fun j ↦ G j ω),
        Real.sigmoid (s_ε + ε * G i ω)) P :=
      Integrable.of_bound hF_meas.aestronglyMeasurable K (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sigmoid_nonneg _)]
        have hcard_le : ((topBSet (B K) (fun j ↦ G j ω)).card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (topBSet (B K) (fun j ↦ G j ω)).card_le_univ.trans_eq
            (Fintype.card_fin K)
        exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ ↦ Real.sigmoid_le_one _).trans
          (by simpa using hcard_le))
    have hG_int : ∀ i : Fin K, Integrable (G i) P := fun i ↦
      (integrable_map_measure aestronglyMeasurable_id (hG_meas i).aemeasurable).1
        (by rw [fam.map_score ε K hε_pos.le i]; exact hint1)
    have hG2_int : ∀ i : Fin K, Integrable (fun ω ↦ G i ω ^ 2) P := fun i ↦
      (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (hG_meas i).aemeasurable).1
        (by rw [fam.map_score ε K hε_pos.le i]; exact hint2)
    have hG2_val : ∀ i : Fin K, ∫ ω, G i ω ^ 2 ∂P = 1 := fun i ↦ by
      rw [← integral_map (hG_meas i).aemeasurable (continuous_pow 2).aestronglyMeasurable,
        fam.map_score ε K hε_pos.le i, fam.scoreLaw_sq]
    have hgSum_int : Integrable (fun ω ↦ topBSum (B K) (fun j ↦ G j ω)) P := by
      refine (integrable_finsetSum Finset.univ fun i _ ↦ (hG_int i).abs).mono'
        (((measurable_topBSum (B K) K).comp
          (measurable_pi_iff.2 hG_meas)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; exact abs_topBSum_le_sum_abs _ _
    have hsqSum_int : Integrable (fun ω ↦ ∑ i : Fin K, G i ω ^ 2) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ hG2_int i
    have htopSum_eq_pi : (∫ ω, topBSum (B K) (fun j ↦ G j ω) ∂P) = (B K : ℝ) * M_B K := by
      have hid := integral_topBSum_eq_pi (B K) hG_meas (fam.indep_scores hε_pos K)
        (fam.map_score ε K hε_pos.le)
      dsimp [M_B]
      rw [hid, mul_inv_cancel_left₀ hB_pos.ne']
    have hae_sum : (fun ω ↦ ∑ i : Fin K, if topBScorePolicy (B K) P T Z ω i
          then bayesScore P (T i) (Z i) (Z i ω) else 0) =ᵐ[P]
        fun ω ↦ ∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω) := by
      have hae_scr : ∀ᵐ ω ∂P, ∀ i : Fin K,
          bayesScore P (T i) (Z i) (Z i ω) = Real.sigmoid (s_ε + ε * G i ω) := by
        rw [ae_all_iff]; intro i
        have hw := (isWeakScreeningRecord_iff.1 (fam.weak_screening ε K hε_pos.le i)).2.2.2.2.2.2.1
        rw [fam.map_score ε K hε_pos.le i] at hw
        exact hw.mono fun ω hω ↦ mem_Ioo_and_logit_eq_iff_eq_sigmoid.1 hω
      filter_upwards [fam.topBScorePolicy_ae_eq hε_pos K (B K), hae_scr] with ω hpol hscr
      rw [← Finset.sum_filter]
      have hset : Finset.univ.filter (fun i : Fin K ↦ topBScorePolicy (B K) P T Z ω i = true) =
          topBSet (B K) (fun j ↦ G j ω) := by
        have hpol' : topBScorePolicy (B K) P T Z ω = topBMask (B K) (fun j ↦ G j ω) := hpol
        ext i; rw [Finset.mem_filter, hpol', topBMask_apply]
        simp
      rw [hset]
      exact Finset.sum_congr rfl fun i _ ↦ hscr i
    have hpt_bd : ∀ ω, |((∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) -
        ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * topBSum (B K) (fun j ↦ G j ω)))| ≤
        (B K : ℝ) * C_2 * ε ^ 2 + (1 / 4) * ε ^ 2 * ∑ i : Fin K, G i ω ^ 2 := fun ω ↦ by
      set S_B := topBSet (B K) (fun j ↦ G j ω)
      have hcard : (S_B.card : ℝ) = (B K : ℝ) := by rw [card_topBSet hxK.2]
      have hg_sum : ∑ i ∈ S_B, G i ω = topBSum (B K) (fun j ↦ G j ω) :=
        sum_topBSet_eq_topBSum (B K) _
      have hdiff_eq : (∑ i ∈ S_B, Real.sigmoid (s_ε + ε * G i ω)) -
          ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * topBSum (B K) (fun j ↦ G j ω)) =
          ∑ i ∈ S_B, (Real.sigmoid (s_ε + ε * G i ω) - fam.p -
            fam.p * (1 - fam.p) * ε * G i ω) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          hcard, ← Finset.mul_sum, hg_sum]; ring
      rw [hdiff_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_bd : ∀ i ∈ S_B,
          |Real.sigmoid (s_ε + ε * G i ω) - fam.p - fam.p * (1 - fam.p) * ε * G i ω| ≤
            C_2 * ε ^ 2 + (1 / 4) * ε ^ 2 * G i ω ^ 2 := fun i _ ↦ by
        have ht := sigmoid_taylor_bound s_0 (Δ + ε * G i ω)
        rw [sigmoid_logit hp, show s_0 + (Δ + ε * G i ω) = s_ε + ε * G i ω by
          dsimp [Δ, s_0]; ring] at ht
        have hΔ2 : Δ ^ 2 ≤ C_s ^ 2 * ε ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg Δ) hΔ_bd 2
          rwa [sq_abs, mul_pow, ← pow_mul] at this
        have hε4_le2 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε_pos.le hε_le1 (by norm_num)
        have hcpΔ : |fam.p * (1 - fam.p) * Δ| ≤ C_s * ε ^ 2 := by
          rw [abs_mul, abs_of_pos hcp_pos]; nlinarith [abs_nonneg Δ]
        have htri : |Real.sigmoid (s_ε + ε * G i ω) - fam.p - fam.p * (1 - fam.p) * ε * G i ω| ≤
            |Real.sigmoid (s_ε + ε * G i ω) - fam.p -
              fam.p * (1 - fam.p) * (Δ + ε * G i ω)| + |fam.p * (1 - fam.p) * Δ| := by
          rw [show Real.sigmoid (s_ε + ε * G i ω) - fam.p - fam.p * (1 - fam.p) * ε * G i ω =
              (Real.sigmoid (s_ε + ε * G i ω) - fam.p - fam.p * (1 - fam.p) * (Δ + ε * G i ω)) +
              fam.p * (1 - fam.p) * Δ by ring]
          exact abs_add_le _ _
        dsimp [C_2]; nlinarith [ht, sq_nonneg (Δ - ε * G i ω), hΔ2, hε4_le2, hcpΔ, sq_nonneg C_s]
      calc ∑ i ∈ S_B,
            |Real.sigmoid (s_ε + ε * G i ω) - fam.p - fam.p * (1 - fam.p) * ε * G i ω|
          ≤ ∑ i ∈ S_B, (C_2 * ε ^ 2 + (1 / 4) * ε ^ 2 * G i ω ^ 2) :=
            Finset.sum_le_sum hterm_bd
        _ = (B K : ℝ) * C_2 * ε ^ 2 + (1 / 4) * ε ^ 2 * ∑ i ∈ S_B, G i ω ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
            ring
        _ ≤ (B K : ℝ) * C_2 * ε ^ 2 + (1 / 4) * ε ^ 2 * ∑ i : Fin K, G i ω ^ 2 := by
            have hε2 : (0 : ℝ) ≤ (1 / 4) * ε ^ 2 := by positivity
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (sum_topBSet_sq_le (B K) (fun j ↦ G j ω)) hε2)
    have hint_diff : (∫ ω, (∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω))
          ∂P) - ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * (B K : ℝ) * M_B K) =
        ∫ ω, ((∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) -
          ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * topBSum (B K) (fun j ↦ G j ω))) ∂P := by
      have hsub : ∫ ω, ((∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) -
          ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * topBSum (B K) (fun j ↦ G j ω))) ∂P =
          (∫ ω, (∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) ∂P) -
            ∫ ω, ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * topBSum (B K) (fun j ↦ G j ω))
              ∂P :=
        integral_sub hF_int
          ((integrable_const ((B K : ℝ) * fam.p)).add
            (hgSum_int.const_mul (fam.p * (1 - fam.p) * ε)))
      have hadd : (∫ ω, ((B K : ℝ) * fam.p +
            fam.p * (1 - fam.p) * ε * topBSum (B K) (fun j ↦ G j ω)) ∂P) =
          (B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * (B K : ℝ) * M_B K := by
        rw [integral_add (integrable_const _) (hgSum_int.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul, htopSum_eq_pi]
        ring
      rw [hsub, hadd]
    have hbound_num : |(∫ ω, (∑ i : Fin K, if topBScorePolicy (B K) P T Z ω i
          then bayesScore P (T i) (Z i) (Z i ω) else 0) ∂P) -
        ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * (B K : ℝ) * M_B K)| ≤
        ((B K : ℝ) * C_2 + (1 / 4) * (K : ℝ)) * ε ^ 2 := by
      rw [integral_congr_ae hae_sum, hint_diff]
      have hnorm : |∫ ω, ((∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) -
            ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * topBSum (B K) (fun j ↦ G j ω))) ∂P| ≤
          ∫ ω, |((∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) -
            ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε *
              topBSum (B K) (fun j ↦ G j ω)))| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦
          (∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) -
            ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * topBSum (B K) (fun j ↦ G j ω)))
      calc |∫ ω, ((∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) -
            ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * topBSum (B K) (fun j ↦ G j ω))) ∂P|
          ≤ ∫ ω, |((∑ i ∈ topBSet (B K) (fun j ↦ G j ω), Real.sigmoid (s_ε + ε * G i ω)) -
            ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε *
              topBSum (B K) (fun j ↦ G j ω)))| ∂P := hnorm
        _ ≤ ∫ ω, ((B K : ℝ) * C_2 * ε ^ 2 + (1 / 4) * ε ^ 2 * ∑ i : Fin K, G i ω ^ 2) ∂P :=
              integral_mono (hF_int.sub ((integrable_const _).add
                (hgSum_int.const_mul _))).abs
                ((integrable_const _).add (hsqSum_int.const_mul _)) hpt_bd
        _ = ((B K : ℝ) * C_2 + (1 / 4) * (K : ℝ)) * ε ^ 2 := by
              rw [integral_add (integrable_const _) (hsqSum_int.const_mul _), integral_const,
                probReal_univ, one_smul, integral_const_mul,
                integral_finsetSum Finset.univ fun i _ ↦ hG2_int i]
              simp_rw [hG2_val]
              simp; ring
    have hfac : (fam.p * (1 - fam.p) * ε * (B K : ℝ)) / √(J ε * (K : ℝ) * (B K : ℝ)) =
        κ_p * r_J ε * r_B K :=
      sqrt_fac_eq hp hJ_pos hK_pos hB_pos
    have h1mp : 1 - fam.p ≠ 0 := (sub_pos.2 hp.2).ne'
    have hp0 : fam.p ≠ 0 := hp.1.ne'
    rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc |(∫ ω, (∑ i : Fin K, if topBScorePolicy (B K) P T Z ω i
            then bayesScore P (T i) (Z i) (Z i ω) else 0) ∂P) -
            ((B K : ℝ) * fam.p + fam.p * (1 - fam.p) * ε * (B K : ℝ) * M_B K)| /
          √(J ε * (K : ℝ) * (B K : ℝ))
        ≤ (((B K : ℝ) * C_2 + (1 / 4) * (K : ℝ)) * ε ^ 2) / √(J ε * (K : ℝ) * (B K : ℝ)) :=
          div_le_div_of_nonneg_right hbound_num hden_pos.le
      _ = ((C_2 + (1 / 4) * ((K : ℝ) / (B K : ℝ))) / (fam.p * (1 - fam.p))) * ε *
          ((fam.p * (1 - fam.p) * ε * (B K : ℝ)) / √(J ε * (K : ℝ) * (B K : ℝ))) := by
          field_simp [hp0, h1mp, hB_pos.ne', hden_pos.ne']
      _ = ((C_2 + (1 / 4) * ((K : ℝ) / (B K : ℝ))) / (fam.p * (1 - fam.p))) *
          κ_p * ε * r_J ε * r_B K := by rw [hfac]; ring
  have hsum_lim : Tendsto (fun x : ℝ × ℕ ↦ fam.Iver * (tailErr x + leadErr x)) L (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := fam.Iver)).mul (htail_lim.add hlead_lim)
  refine hsum_lim.congr' ?_
  filter_upwards [hε_ev, hK_ev] with x hxε hxK
  rcases x with ⟨ε, K⟩
  dsimp only at hxε hxK ⊢
  have hε_pos : 0 < ε := hxε.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hxK.1.trans hxK.2
  have hB_pos : (0 : ℝ) < (B K : ℝ) := by exact_mod_cast hxK.1
  have hJ_pos : 0 < J ε :=
    weakScreeningQuality_pos hp hxε.1.ne' fam.scoreLaw_mean fam.scoreLaw_sq
  have hden_pos : 0 < √(J ε * (K : ℝ) * (B K : ℝ)) := by positivity
  have hch := fam.channel ε K hε_pos.le
  have hgain_eq := entropyBits_sub_policyBayesRisk_topBScorePolicy (B := B K) hch
  have hS_meas : Measurable (topBScorePolicy (B K) (fam.P ε K) (fam.T ε K) (fam.Z ε K)) :=
    (isBudgetPolicy_topBScorePolicy (B K) (fam.P ε K) (fun ω i ↦ fam.Θ ε K i ω) (fam.T ε K)
      (fam.Z ε K) (fam.V ε K)).measurable_select hch.measurable_screen
  have hm_ind : ∀ i : Fin K, MeasurableSet
      {ω | topBScorePolicy (B K) (fam.P ε K) (fam.T ε K) (fam.Z ε K) ω i = true ∧
        fam.T ε K i ω = true} := fun i ↦
    (((measurable_pi_apply i).comp hS_meas) (measurableSet_singleton true)).inter
      (hch.measurable_type i (measurableSet_singleton true))
  have hhits_int : (∑ i : Fin K, (fam.P ε K).real
        {ω | topBScorePolicy (B K) (fam.P ε K) (fam.T ε K) (fam.Z ε K) ω i = true ∧
          fam.T ε K i ω = true}) =
      ∫ ω, (∑ i : Fin K, if topBScorePolicy (B K) (fam.P ε K) (fam.T ε K) (fam.Z ε K) ω i ∧
        fam.T ε K i ω then (1 : ℝ) else 0) ∂(fam.P ε K) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_ite_unit (hm_ind i) measurable_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hind_fun : (fun ω ↦ if topBScorePolicy (B K) (fam.P ε K) (fam.T ε K) (fam.Z ε K) ω i ∧
          fam.T ε K i ω then (1 : ℝ) else 0) =
        Set.indicator {ω | topBScorePolicy (B K) (fam.P ε K) (fam.T ε K) (fam.Z ε K) ω i = true ∧
          fam.T ε K i ω = true} (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h : topBScorePolicy (B K) (fam.P ε K) (fam.T ε K) (fam.Z ε K) ω i = true ∧
          fam.T ε K i ω = true <;> simp [Set.indicator, h]
    rw [hind_fun, integral_indicator (hm_ind i), setIntegral_one_eq_measureReal]
  have hhits_score := integral_select_and_type_eq_bayesScore hch.measurable_type
    hch.measurable_screen hch.indep_screen
    (isBudgetPolicy_topBScorePolicy (B K) (fam.P ε K) (fun ω i ↦ fam.Θ ε K i ω) (fam.T ε K)
      (fam.Z ε K) (fam.V ε K))
  have hgain_score : gain (ε, K) = fam.Iver * ∫ ω, (∑ i : Fin K,
      if topBScorePolicy (B K) (fam.P ε K) (fam.T ε K) (fam.Z ε K) ω i
      then bayesScore (fam.P ε K) (fam.T ε K i) (fam.Z ε K i) (fam.Z ε K i ω) else 0)
      ∂(fam.P ε K) := by
    dsimp only [gain]; rw [hgain_eq, hhits_int, hhits_score]
  have hfac : (fam.p * (1 - fam.p) * ε * (B K : ℝ)) / √(J ε * (K : ℝ) * (B K : ℝ)) =
      κ_p * r_J ε * r_B K :=
    sqrt_fac_eq hp hJ_pos hK_pos hB_pos
  dsimp only [rem, rhs, tailErr, leadErr]
  rw [hgain_score]
  have hrw : fam.p * (1 - fam.p) * ε * (B K : ℝ) * M_B K =
      (κ_p * r_J ε * r_B K * M_B K) * √(J ε * (K : ℝ) * (B K : ℝ)) := by
    rw [← hfac]; field_simp [hden_pos.ne']
  rw [hrw]
  field_simp [hden_pos.ne']
  ring

/-- **Corollary 9 (inner bound, `cor:tight-sqrt`, `eq:inner-sqrt`)**: the minimum Bayes log-loss
$D^\star(K, B)$ over all randomized $(K, B)$-budget policies satisfies
$\mathrm{H}(\Theta) - D^\star(K, B) \ge I_{\mathrm{ver}}(Bp + c_G(p, \alpha)\sqrt{J K B}) +
o(\sqrt{J K B})$ in the joint weak-screening limit $\varepsilon \to 0^+$, $K \to \infty$. -/
theorem minBayesRisk_score_achievability {𝓣₀ 𝓩 𝓥 : Type*} [Fintype 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSingletonClass 𝓣₀] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    (fam : WeakScreeningFamily 𝓣₀ 𝓩 𝓥) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let B : ℕ → ℕ := fun K ↦ ⌊α * (K : ℝ)⌋₊
    let J : ℝ → ℝ := fun ε ↦ weakScreeningQuality fam.scoreLaw fam.p ε
    let rhs : ℝ × ℕ → ℝ := fun x ↦
      fam.Iver * ((B x.2 : ℝ) * fam.p +
        leverageConst fam.scoreLaw fam.p α * √(J x.1 * (x.2 : ℝ) * (B x.2 : ℝ)))
    let rem : ℝ × ℕ → ℝ := fun x ↦
      (entropyBits (fun ω i ↦ fam.Θ x.1 x.2 i ω) (fam.P x.1 x.2) -
        policyBayesRisk (fam.P x.1 x.2) (fun ω i ↦ fam.Θ x.1 x.2 i ω)
          (fam.T x.1 x.2) (fam.Z x.1 x.2) (fam.V x.1 x.2)
          (topBScorePolicy (B x.2) (fam.P x.1 x.2) (fam.T x.1 x.2) (fam.Z x.1 x.2))) - rhs x
    rem =o[(𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℕ)]
        (fun x ↦ √(J x.1 * (x.2 : ℝ) * (B x.2 : ℝ))) ∧
      ∀ (ε : ℝ) (K : ℕ) (hε : 0 ≤ ε),
        rhs (ε, K) + rem (ε, K) ≤
          entropyBits (fun ω i ↦ fam.Θ ε K i ω) (fam.P ε K) -
            minBayesRisk (B K) (fam.P ε K) (fun ω i ↦ fam.Θ ε K i ω)
              (fam.T ε K) (fam.Z ε K) (fam.channel ε K hε).measurable_screen (fam.V ε K) := by
  intro B J rhs rem
  refine ⟨(score_achievability fam hα).1, fun ε K hε ↦ ?_⟩
  have hch := fam.channel ε K hε
  have hΘ_meas : Measurable (fun ω (i : Fin K) ↦ fam.Θ ε K i ω) :=
    measurable_pi_iff.2 hch.measurable_claim
  have hmin := minBayesRisk_le_topBScorePolicy (B K) (fam.P ε K) hΘ_meas hch.measurable_type
    hch.measurable_screen hch.measurable_verif
  dsimp only [rem, rhs] at *
  linarith

/-- **Corollary 9 (`cor:tight-sqrt`, `eq:inner-sqrt` and `eq:outer-sqrt`)**: tight square-root
scaling pairing the score-based inner bound and the universal converse outer bound for
$D^\star(K, B)$ in a weak-screening regime. -/
theorem tight_sqrt_scaling {𝓣₀ 𝓩 𝓥 : Type*} [Fintype 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSingletonClass 𝓣₀] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    (fam : WeakScreeningFamily 𝓣₀ 𝓩 𝓥) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let B : ℕ → ℕ := fun K ↦ ⌊α * (K : ℝ)⌋₊
    let J : ℝ → ℝ := fun ε ↦ weakScreeningQuality fam.scoreLaw fam.p ε
    let rhs : ℝ × ℕ → ℝ := fun x ↦
      fam.Iver * ((B x.2 : ℝ) * fam.p +
        leverageConst fam.scoreLaw fam.p α * √(J x.1 * (x.2 : ℝ) * (B x.2 : ℝ)))
    let rem : ℝ × ℕ → ℝ := fun x ↦
      (entropyBits (fun ω i ↦ fam.Θ x.1 x.2 i ω) (fam.P x.1 x.2) -
        policyBayesRisk (fam.P x.1 x.2) (fun ω i ↦ fam.Θ x.1 x.2 i ω)
          (fam.T x.1 x.2) (fam.Z x.1 x.2) (fam.V x.1 x.2)
          (topBScorePolicy (B x.2) (fam.P x.1 x.2) (fam.T x.1 x.2) (fam.Z x.1 x.2))) - rhs x
    rem =o[(𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℕ)]
        (fun x ↦ √(J x.1 * (x.2 : ℝ) * (B x.2 : ℝ))) ∧
      (∀ (ε : ℝ) (K : ℕ) (hε : 0 ≤ ε),
        rhs (ε, K) + rem (ε, K) ≤
          entropyBits (fun ω i ↦ fam.Θ ε K i ω) (fam.P ε K) -
            minBayesRisk (B K) (fam.P ε K) (fun ω i ↦ fam.Θ ε K i ω)
              (fam.T ε K) (fam.Z ε K) (fam.channel ε K hε).measurable_screen (fam.V ε K)) ∧
      (∀ (ε : ℝ) (K : ℕ), 0 < K → ∀ (hε : 0 ≤ ε),
        entropyBits (fun ω i ↦ fam.Θ ε K i ω) (fam.P ε K) -
            minBayesRisk (B K) (fam.P ε K) (fun ω i ↦ fam.Θ ε K i ω)
              (fam.T ε K) (fam.Z ε K) (fam.channel ε K hε).measurable_screen (fam.V ε K) ≤
          fam.Iver * ((B K : ℝ) * fam.p +
            √((Real.log 2 / 2) * J ε * (K : ℝ) * (B K : ℝ)))) := by
  intro B J rhs rem
  have hinner := minBayesRisk_score_achievability fam hα
  refine ⟨hinner.1, hinner.2, fun ε K hK hε ↦ ?_⟩
  have hch := fam.channel ε K hε
  have hconv := minBayesRisk_ver_tradeoff (B := B K) hK hch.toIsHaystackChannel
  have hln2_nn : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_pos (by norm_num)).le zero_le_two
  have hrw : (B K : ℝ) * fam.Iver *
        (fam.p + √(Real.log 2 / 2) * √(J ε * (K : ℝ) / (B K : ℝ))) =
      fam.Iver * ((B K : ℝ) * fam.p + √((Real.log 2 / 2) * J ε * (K : ℝ) * (B K : ℝ))) := by
    by_cases hB0 : B K = 0
    · simp [hB0]
    · have hBpos : (0 : ℝ) < (B K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hB0)
      have hsq_eq : (B K : ℝ) * (√(Real.log 2 / 2) * √(J ε * (K : ℝ) / (B K : ℝ))) =
          √((Real.log 2 / 2) * J ε * (K : ℝ) * (B K : ℝ)) := by
        calc (B K : ℝ) * (√(Real.log 2 / 2) * √(J ε * (K : ℝ) / (B K : ℝ)))
            = √((B K : ℝ) ^ 2) * (√(Real.log 2 / 2) * √(J ε * (K : ℝ) / (B K : ℝ))) := by
              rw [Real.sqrt_sq hBpos.le]
          _ = √((B K : ℝ) ^ 2 * (Real.log 2 / 2) * (J ε * (K : ℝ) / (B K : ℝ))) := by
              rw [← Real.sqrt_mul hln2_nn _, ← Real.sqrt_mul (sq_nonneg (B K : ℝ)) _]
              congr 1; ring
          _ = √((Real.log 2 / 2) * J ε * (K : ℝ) * (B K : ℝ)) := by
              congr 1; field_simp
      calc (B K : ℝ) * fam.Iver * (fam.p + √(Real.log 2 / 2) * √(J ε * (K : ℝ) / (B K : ℝ)))
          = fam.Iver * ((B K : ℝ) * fam.p +
              (B K : ℝ) * (√(Real.log 2 / 2) * √(J ε * (K : ℝ) / (B K : ℝ)))) := by ring
        _ = fam.Iver * ((B K : ℝ) * fam.p + √((Real.log 2 / 2) * J ε * (K : ℝ) * (B K : ℝ))) := by
              rw [hsq_eq]
  exact hconv.trans_eq hrw

end AchievabilityTheorems

end Papers.arxiv_2602_09127
