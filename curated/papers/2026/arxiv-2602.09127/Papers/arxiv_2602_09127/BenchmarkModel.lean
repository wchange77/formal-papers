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

public import Papers.arxiv_2602_09127.Defs
public import Papers.arxiv_2602_09127.InformationTools
public import Papers.arxiv_2602_09127.OrderQuantiles

/-!
# Benchmark Side-Channel Model, Exact-Budget Policies, and Optimal Hit Rate

Verification side-channel specialization, exact-budget policies, canonical top-$B$ score selection,
benchmark verified risk $\bar{D}(K, B)$, optimal benchmark risk $\bar{D}^\star(K, B)$, canonical
benchmark side-channel posterior predictors, and Theorem 15 (`thm:optimal-hitrate`) for Lei You,
*Epistemic Throughput: Fundamental Limits of Attention-Constrained Inference*
(`arXiv:2602.09127v1`).

## Main declarations

- `Papers.arxiv_2602_09127.IsSideChannel`, `bmVerifInfo`, `IsBenchmarkChannel`,
  `IsExactBudgetPolicy`, `topBScorePolicy`: verification side-channel model, benchmark verification
  information $I_{\mathrm{ver}}^{\mathrm{bm}}$, exact-budget policies, and canonical top-$B$ score
  selection.
- `Papers.arxiv_2602_09127.benchmarkObs`, `benchmarkVerifiedRiskENNReal`,
  `benchmarkVerifiedRisk`, `benchmarkOptRisk`, `IsAchievableBenchmarkTriple`,
  `benchmarkBayesPredictor`: benchmark decoder observations, verified risk $\bar{D}(K, B)$, optimal
  benchmark risk $\bar{D}^\star(K, B)$, achievable triples $(K, B, D)$, and benchmark Bayesian
  predictors.
- `Papers.arxiv_2602_09127.optimal_hitrate_le`, `optimal_hitrate_achieved`: optimal expected
  informative verification count under score-based top-$B$ selection.

## Source correspondence

- `sections/tight_region.tex`: verification side-channel `\label{asmp:verification-sidechannel}`,
  benchmark verification information `\label{eq:Iver-bm}`, verified risk
  `\label{eq:risk-verified-bar}`, optimal hit rate `\label{thm:optimal-hitrate}` and
  `\label{eq:hit-rate-opt}`, and finite-block risk `\label{eq:Dstar-finite}`.
- `sections/appendices.tex` (lines 596–619, 624–628): proof of `\label{thm:optimal-hitrate}` and
  canonical side-channel Bayes predictor.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Benchmark side-channel, exact-budget policies, and verified risk -/

section BenchmarkDefinitions

variable {Ω 𝓣 𝓣₀ 𝓩 𝓥 𝓦 : Type*}

/-- Single-record verification side-channel assumption (`asmp:verification-sidechannel`): $(Θ, T,
Z, V)$ forms a verification channel in which uninformative records ($T = \mathrm{false}$) emit a
fixed null symbol $v_0$ almost surely. -/
def IsSideChannel [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (Z : Ω → 𝓩)
    (V : Ω → 𝓥) (v₀ : 𝓥) : Prop :=
  IsVerificationChannel P Θ T Z V ∧
    ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | T ω = false}), V ω = v₀

lemma isSideChannel_def [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (Z : Ω → 𝓩)
    (V : Ω → 𝓥) (v₀ : 𝓥) :
    IsSideChannel P Θ T Z V v₀ = (IsVerificationChannel P Θ T Z V ∧
      ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | T ω = false}), V ω = v₀) := by rfl

@[simp]
theorem isSideChannel_iff [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] {P : Measure Ω} {Θ : Ω → 𝓣} {T : Ω → Bool} {Z : Ω → 𝓩}
    {V : Ω → 𝓥} {v₀ : 𝓥} :
    IsSideChannel P Θ T Z V v₀ ↔ IsVerificationChannel P Θ T Z V ∧
      ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | T ω = false}), V ω = v₀ := by rfl

/-- When $V = v_0$ almost surely given $T = \mathrm{false}$, conditional independence of $V$ from
$\Theta$ and $Z$ under $T = \mathrm{false}$ holds automatically. -/
theorem IsSideChannel.of_ae_eq_const [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {P : Measure Ω} [IsFiniteMeasure P] {Θ : Ω → 𝓣} {T : Ω → Bool} {Z : Ω → 𝓩}
    {V : Ω → 𝓥} {v₀ : 𝓥} (hΘ : Measurable Θ) (hT : Measurable T) (hV : Measurable V)
    (hV_true : ∀ θ : 𝓣, IndepFun V Z (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T ω = true}))
    (hV_false : ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | T ω = false}), V ω = v₀) :
    IsSideChannel P Θ T Z V v₀ := by
  refine ⟨isVerificationChannel_iff.2 ⟨hV, fun θ t ↦ ?_,
    (indepFun_const_left v₀ Θ).congr (hV_false.mono fun _ h ↦ h.symm) EventuallyEq.rfl⟩, hV_false⟩
  cases t
  · have hcond := ProbabilityTheory.cond_cond_eq_cond_inter
      (hT (measurableSet_singleton false)) (hΘ (measurableSet_singleton θ)) P
    rw [show T ⁻¹' {false} ∩ Θ ⁻¹' {θ} = {ω | Θ ω = θ ∧ T ω = false} by ext; simp [and_comm]]
      at hcond
    exact (indepFun_const_left v₀ Z).congr ((hcond ▸ hV_false.filter_mono
      ProbabilityTheory.cond_absolutelyContinuous.ae_le).mono fun _ h ↦ h.symm) EventuallyEq.rfl
  · exact hV_true θ

/-- Benchmark verification information $I_{\mathrm{ver}}^{\mathrm{bm}} := \mathrm{I}(\Theta; V \mid
T = \mathrm{true})$ in bits (`eq:Iver-bm`). -/
noncomputable def bmVerifInfo [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓥]
    (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (V : Ω → 𝓥) : ℝ :=
  mutualInfoBits Θ V (ProbabilityTheory.cond P {ω | T ω = true})

lemma bmVerifInfo_def [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓥]
    (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (V : Ω → 𝓥) :
    bmVerifInfo P Θ T V = mutualInfoBits Θ V (ProbabilityTheory.cond P {ω | T ω = true}) := by rfl

/-- $I_{\mathrm{ver}}^{\mathrm{bm}}$ coincides with $I_{\mathrm{ver}}$ from `eq:iver`. -/
theorem bmVerifInfo_eq_verifInfo [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓥]
    (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (V : Ω → 𝓥) :
    bmVerifInfo P Θ T V = verifInfo P Θ T V := by rw [bmVerifInfo_def, verifInfo_def]

/-- Benchmark verification information is nonnegative. -/
theorem bmVerifInfo_nonneg [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓥]
    (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (V : Ω → 𝓥) : 0 ≤ bmVerifInfo P Θ T V :=
  bmVerifInfo_def P Θ T V ▸ mutualInfoBits_nonneg Θ V _

/-- $K$-record decoupled benchmark channel combining `IsDecoupledClaimChannel` with the side-channel
property $V_i = v_0$ almost surely under $T_i = \mathrm{false}$ (`asmp:verification-sidechannel`).
-/
structure IsBenchmarkChannel [MeasurableSpace Ω] [MeasurableSpace 𝓣₀] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] {K : ℕ} (P : Measure Ω) (Θ : Fin K → Ω → 𝓣₀)
    (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥)
    (v₀ : 𝓥) (p J Iver : ℝ) : Prop extends
    IsDecoupledClaimChannel P Θ T Z V p J Iver where
  /-- Uninformative records emit the fixed null symbol $v_0$ almost surely. -/
  side_channel : ∀ i : Fin K, ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | T i ω = false}), V i ω = v₀

/-- Each record of a benchmark channel satisfies `IsSideChannel`. -/
theorem IsBenchmarkChannel.isSideChannel [MeasurableSpace Ω] [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K : ℕ} {P : Measure Ω} {Θ : Fin K → Ω → 𝓣₀}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {v₀ : 𝓥} {p J Iver : ℝ}
    (h : IsBenchmarkChannel P Θ T Z V v₀ p J Iver) (i : Fin K) :
    IsSideChannel P (Θ i) (T i) (Z i) (V i) v₀ := ⟨(h.record_verif_channel i).1, h.side_channel i⟩

/-- Each record of a benchmark channel has benchmark verification information `Iver`. -/
theorem IsBenchmarkChannel.bmVerifInfo_eq [MeasurableSpace Ω] [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K : ℕ} {P : Measure Ω} {Θ : Fin K → Ω → 𝓣₀}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {v₀ : 𝓥} {p J Iver : ℝ}
    (h : IsBenchmarkChannel P Θ T Z V v₀ p J Iver) (i : Fin K) :
    bmVerifInfo P (Θ i) (T i) (V i) = Iver := by
  rw [bmVerifInfo_eq_verifInfo, (h.record_verif_channel i).2]

/-- Randomized $(K, B)$-budget verification policy selecting an exact budget $\sum_{i=1}^K S_i = B$
almost surely (`sections/tight_region.tex:49-53`). -/
structure IsExactBudgetPolicy [MeasurableSpace Ω] [MeasurableSpace 𝓣₀] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K : ℕ} (B : ℕ) (P : Measure Ω)
    (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (V : Fin K → Ω → 𝓥) (Wpriv : Ω → 𝓦) (S : Ω → Fin K → Bool) : Prop extends
    IsBudgetPolicy B P (fun ω i ↦ Θ i ω) T Z V Wpriv S where
  /-- Exact verification count $\sum_{i=1}^K S_i = B$ almost surely. -/
  budget_exact_ae : ∀ᵐ ω ∂P, (∑ i : Fin K, if S ω i then (1 : ℕ) else 0) = B

/-- Any `IsBudgetPolicy` induces a measurable selection process $S : \Omega \to \mathrm{Fin}\,K \to
\mathrm{Bool}$ once the screening statistics $Z_i$ are measurable. -/
theorem IsBudgetPolicy.measurable_select [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K B : ℕ} {P : Measure Ω}
    {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool}
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) (hZ : ∀ i : Fin K, Measurable (Z i)) :
    Measurable S := by
  obtain ⟨g, hg, hS⟩ := hpol.exists_rule
  rw [show S = fun ω ↦ g (fun i ↦ Z i ω, Wpriv ω) from funext hS]
  exact hg.comp ((measurable_pi_iff.2 hZ).prodMk hpol.measurable_priv)

/-- Identically distributed screening pairs $(T_1, Z_1)$ and $(T_2, Z_2)$ induce identical Bayesian
screening score functions `bayesScore` everywhere on $\mathcal{Z}$. -/
theorem bayesScore_eq_of_identDistrib {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace 𝓩] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {T₁ : Ω₁ → Bool} {T₂ : Ω₂ → Bool}
    {Z₁ : Ω₁ → 𝓩} {Z₂ : Ω₂ → 𝓩} (hT₁ : Measurable T₁) (hZ₁ : Measurable Z₁)
    (hT₂ : Measurable T₂) (hZ₂ : Measurable Z₂)
    (hid : IdentDistrib (fun ω ↦ (T₁ ω, Z₁ ω)) (fun ω ↦ (T₂ ω, Z₂ ω)) P₁ P₂) :
    bayesScore P₁ T₁ Z₁ = bayesScore P₂ T₂ Z₂ := by
  have hmapR : (P₁.restrict {ω | T₁ ω = true}).map Z₁ =
      (P₂.restrict {ω | T₂ ω = true}).map Z₂ := by
    ext A hA; have hmSet := (measurableSet_singleton true).prod hA
    rw [Measure.map_apply hZ₁ hA, Measure.restrict_apply (hZ₁ hA), Measure.map_apply hZ₂ hA,
      Measure.restrict_apply (hZ₂ hA),
      show Z₁ ⁻¹' A ∩ {ω | T₁ ω = true} = (fun ω ↦ (T₁ ω, Z₁ ω)) ⁻¹' (({true} : Set Bool) ×ˢ A)
        by ext; simp [and_comm],
      show Z₂ ⁻¹' A ∩ {ω | T₂ ω = true} = (fun ω ↦ (T₂ ω, Z₂ ω)) ⁻¹' (({true} : Set Bool) ×ˢ A)
        by ext; simp [and_comm],
      ← Measure.map_apply (hT₁.prodMk hZ₁) hmSet, ← Measure.map_apply (hT₂.prodMk hZ₂) hmSet,
      hid.map_eq]
  have hmapZ : P₁.map Z₁ = P₂.map Z₂ := by
    rw [show Z₁ = Prod.snd ∘ (fun ω ↦ (T₁ ω, Z₁ ω)) from rfl,
      show Z₂ = Prod.snd ∘ (fun ω ↦ (T₂ ω, Z₂ ω)) from rfl,
      ← Measure.map_map measurable_snd (hT₁.prodMk hZ₁),
      ← Measure.map_map measurable_snd (hT₂.prodMk hZ₂), hid.map_eq]
  ext z; simp only [bayesScore_def, hmapZ, hmapR]

/-- Canonical deterministic policy selecting the top $\min(B, K)$ Bayesian screening scores
$\eta_i(Z_i(\omega))$. -/
noncomputable def topBScorePolicy [MeasurableSpace Ω] [MeasurableSpace 𝓩] {K : ℕ}
    (B : ℕ) (P : Measure Ω) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (ω : Ω) : Fin K → Bool :=
  topBMask B (fun i : Fin K ↦ bayesScore P (T i) (Z i) (Z i ω))

lemma topBScorePolicy_def [MeasurableSpace Ω] [MeasurableSpace 𝓩] {K : ℕ}
    (B : ℕ) (P : Measure Ω) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) :
    topBScorePolicy B P T Z =
      fun ω ↦ topBMask B (fun i : Fin K ↦ bayesScore P (T i) (Z i) (Z i ω)) := by rfl

@[simp]
theorem topBScorePolicy_apply [MeasurableSpace Ω] [MeasurableSpace 𝓩] {K : ℕ}
    (B : ℕ) (P : Measure Ω) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) (ω : Ω) (i : Fin K) :
    topBScorePolicy B P T Z ω i =
      decide (i ∈ topBSet B (fun j : Fin K ↦ bayesScore P (T j) (Z j) (Z j ω))) := by
  simp [topBScorePolicy_def]

/-- `topBScorePolicy` is a valid $(K, B)$-budget policy for every $B$ and $K$ and constant
private randomness `w₀ : 𝓦`. -/
theorem isBudgetPolicy_topBScorePolicy_const [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K : ℕ} (B : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (V : Fin K → Ω → 𝓥) (w₀ : 𝓦) :
    IsBudgetPolicy B P Θ T Z V (fun _ : Ω ↦ w₀) (topBScorePolicy B P T Z) where
  measurable_priv := measurable_const; priv_indep := indepFun_const_left w₀ _
  exists_rule := ⟨fun p ↦ topBMask B (fun i : Fin K ↦ bayesScore P (T i) (Z i) (p.1 i)),
    (measurable_topBMask B K).comp (measurable_pi_iff.2 fun i ↦
      (measurable_bayesScore P (T i) (Z i)).comp ((measurable_pi_apply i).comp measurable_fst)),
    fun _ ↦ rfl⟩
  budget_ae := Filter.Eventually.of_forall fun _ ↦ sum_topBMask_le B _

/-- `topBScorePolicy` is a valid $(K, B)$-budget policy for every $B$ and $K$. -/
theorem isBudgetPolicy_topBScorePolicy [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K : ℕ} (B : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (V : Fin K → Ω → 𝓥) :
    IsBudgetPolicy B P Θ T Z V (fun _ : Ω ↦ ()) (topBScorePolicy B P T Z) :=
  isBudgetPolicy_topBScorePolicy_const B P Θ T Z V ()

/-- Whenever $B \le K$, `topBScorePolicy` verifies an exact budget of $B$ records everywhere. -/
theorem isExactBudgetPolicy_topBScorePolicy [MeasurableSpace Ω] [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K B : ℕ} (hBK : B ≤ K) (P : Measure Ω)
    [IsProbabilityMeasure P] (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool)
    (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) :
    IsExactBudgetPolicy B P Θ T Z V (fun _ : Ω ↦ ()) (topBScorePolicy B P T Z) where
  toIsBudgetPolicy := isBudgetPolicy_topBScorePolicy B P (fun ω i ↦ Θ i ω) T Z V
  budget_exact_ae := Filter.Eventually.of_forall fun ω ↦ by
    set x : Fin K → ℝ := fun i ↦ bayesScore P (T i) (Z i) (Z i ω)
    rw [show (∑ i : Fin K, if topBScorePolicy B P T Z ω i then (1 : ℕ) else 0) =
        (topBSet B x).card by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; congr 1; ext; simp [x], card_topBSet hBK x]

/-- Full benchmark decoder observation $W(\omega) = (Z^K(\omega), S(\omega), Y^K(\omega))$. -/
def benchmarkObs {K : ℕ} (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool) (ω : Ω) :
    (Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥)) :=
  (fun i ↦ Z i ω, S ω, policyTranscript (S ω) (T · ω) (V · ω))

lemma benchmarkObs_def {K : ℕ} (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool) :
    benchmarkObs T Z V S =
      fun ω ↦ (fun i ↦ Z i ω, S ω, policyTranscript (S ω) (T · ω) (V · ω)) := by rfl

@[simp]
theorem benchmarkObs_apply {K : ℕ} (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool) (ω : Ω) :
    benchmarkObs T Z V S ω =
      (fun i ↦ Z i ω, S ω, policyTranscript (S ω) (T · ω) (V · ω)) := by rfl

/-- `benchmarkObs` is measurable whenever $T_i$, $Z_i$, $V_i$, and $S$ are measurable. -/
theorem measurable_benchmarkObs [MeasurableSpace Ω] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K : ℕ} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {S : Ω → Fin K → Bool} (hT : ∀ i, Measurable (T i)) (hZ : ∀ i, Measurable (Z i))
    (hV : ∀ i, Measurable (V i)) (hS : Measurable S) :
    Measurable (benchmarkObs T Z V S) := by
  refine (measurable_pi_iff.2 hZ).prodMk (hS.prodMk (measurable_pi_iff.2 fun i ↦ ?_))
  rw [show (fun ω ↦ policyTranscript (S ω) (T · ω) (V · ω) i) =
      Set.piecewise {ω | S ω i = true} (fun ω ↦ some (T i ω, V i ω)) (fun _ ↦ none) by
    ext ω; by_cases hs : S ω i = true <;> simp [Set.piecewise, verifTranscript_def, hs]]
  exact Measurable.piecewise (((measurable_pi_apply i).comp hS) (measurableSet_singleton true))
    (Option.measurable_some.comp ((hT i).prodMk (hV i))) measurable_const

/-- Extended expected base-$2$ log-loss risk $\bar{D}(K, B) \in [0, \infty]$ averaged over the $B$
verified records (`eq:risk-verified-bar`). -/
noncomputable def benchmarkVerifiedRiskENNReal [MeasurableSpace Ω] {K : ℕ}
    (B : ℕ) (P : Measure Ω) (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool)
    (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool)
    (q : Fin K → ((Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) → PMF 𝓣₀) :
    ℝ≥0∞ :=
  (∑ i : Fin K, expectedLogLossENNReal (P.restrict {ω | S ω i = true}) (Θ i)
    (benchmarkObs T Z V S) (q i)) / (B : ℝ≥0∞)

lemma benchmarkVerifiedRiskENNReal_def [MeasurableSpace Ω] {K : ℕ}
    (B : ℕ) (P : Measure Ω) (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool)
    (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool)
    (q : Fin K → ((Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) → PMF 𝓣₀) :
    benchmarkVerifiedRiskENNReal B P Θ T Z V S q = (∑ i : Fin K, expectedLogLossENNReal
      (P.restrict {ω | S ω i = true}) (Θ i) (benchmarkObs T Z V S) (q i)) / (B : ℝ≥0∞) := by rfl

/-- Real-valued benchmark verified risk $\bar{D}(K, B)$ (`eq:risk-verified-bar`). -/
noncomputable def benchmarkVerifiedRisk [MeasurableSpace Ω] {K : ℕ}
    (B : ℕ) (P : Measure Ω) (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool)
    (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool)
    (q : Fin K → ((Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) → PMF 𝓣₀) : ℝ :=
  (benchmarkVerifiedRiskENNReal B P Θ T Z V S q).toReal

lemma benchmarkVerifiedRisk_def [MeasurableSpace Ω] {K : ℕ}
    (B : ℕ) (P : Measure Ω) (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool)
    (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool)
    (q : Fin K → ((Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) → PMF 𝓣₀) :
    benchmarkVerifiedRisk B P Θ T Z V S q =
      (benchmarkVerifiedRiskENNReal B P Θ T Z V S q).toReal := by rfl

/-- `benchmarkVerifiedRisk` is nonnegative everywhere. -/
theorem benchmarkVerifiedRisk_nonneg [MeasurableSpace Ω] {K : ℕ}
    (B : ℕ) (P : Measure Ω) (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool)
    (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool)
    (q : Fin K → ((Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) → PMF 𝓣₀) :
    0 ≤ benchmarkVerifiedRisk B P Θ T Z V S q := ENNReal.toReal_nonneg

/-- Minimum achievable benchmark risk
$\bar{D}^\star(K, B) = \mathrm{H}(\Theta) - \frac{I_{\mathrm{ver}}^{\mathrm{bm}}}{B}
\mathbb{E}[\sum_{\ell=1}^B \eta_{(\ell)}]$ (`eq:Dstar-finite`). -/
noncomputable def benchmarkOptRisk [MeasurableSpace Ω] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] (K B : ℕ) (P : Measure Ω)
    (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) : ℝ :=
  if hK : 0 < K then
    let i₀ : Fin K := ⟨0, hK⟩
    entropyBits (Θ i₀) P - (bmVerifInfo P (Θ i₀) (T i₀) (V i₀) / (B : ℝ)) *
      ∫ ω, topBSum B (fun i : Fin K ↦ bayesScore P (T i) (Z i) (Z i ω)) ∂P
  else 0

lemma benchmarkOptRisk_def [MeasurableSpace Ω] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] (K B : ℕ) (P : Measure Ω)
    (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) :
    benchmarkOptRisk K B P Θ T Z V =
      if hK : 0 < K then
        let i₀ : Fin K := ⟨0, hK⟩
        entropyBits (Θ i₀) P - (bmVerifInfo P (Θ i₀) (T i₀) (V i₀) / (B : ℝ)) *
          ∫ ω, topBSum B (fun i : Fin K ↦ bayesScore P (T i) (Z i) (Z i ω)) ∂P
      else 0 := by rfl

/-- Under a decoupled claim channel, `benchmarkOptRisk` evaluates at any record index $i \in
\mathrm{Fin}\,K$ to $\mathrm{H}(\Theta_i) - \frac{I_{\mathrm{ver}}}{B} \mathbb{E}[\sum_{\ell=1}^B
\eta_{(\ell)}]$. -/
theorem benchmarkOptRisk_eq [MeasurableSpace Ω] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K B : ℕ} {P : Measure Ω}
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {p J Iver : ℝ} (hch : IsDecoupledClaimChannel P Θ T Z V p J Iver) (i : Fin K) :
    benchmarkOptRisk K B P Θ T Z V = entropyBits (Θ i) P - (Iver / (B : ℝ)) *
      ∫ ω, topBSum B (fun j : Fin K ↦ bayesScore P (T j) (Z j) (Z j ω)) ∂P := by
  have hK : 0 < K := i.pos; rw [benchmarkOptRisk_def, dite_eq_left hK]; dsimp only
  have hent : entropyBits (Θ ⟨0, hK⟩) P = entropyBits (Θ i) P := by
    rw [entropyBits_def, entropyBits_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      (hch.ident_claims ⟨0, hK⟩ i).map_eq]
  rw [hent, bmVerifInfo_eq_verifInfo, (hch.record_verif_channel ⟨0, hK⟩).2]

/-- Achievability of a benchmark risk-resource triple $(K, B, D)$
(`sections/tight_region.tex:65-66`): existence of a randomized exact-$B$ policy and measurable
predictors achieving finite verified risk at most $D$. -/
def IsAchievableBenchmarkTriple.{u} {Ω : Type u} [MeasurableSpace Ω] [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] (K B : ℕ) (D : ℝ) (P : Measure Ω)
    (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) :
    Prop :=
  ∃ (𝓦 : Type u) (_ : MeasurableSpace 𝓦) (Wpriv : Ω → 𝓦) (S : Ω → Fin K → Bool)
    (q : Fin K → ((Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) → PMF 𝓣₀),
    IsExactBudgetPolicy B P Θ T Z V Wpriv S ∧ (∀ i : Fin K, IsMeasurablePredictor (q i)) ∧
    benchmarkVerifiedRiskENNReal B P Θ T Z V S q ≠ ⊤ ∧ benchmarkVerifiedRisk B P Θ T Z V S q ≤ D

lemma isAchievableBenchmarkTriple_def.{u} {Ω : Type u} [MeasurableSpace Ω] [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] (K B : ℕ) (D : ℝ) (P : Measure Ω)
    (Θ : Fin K → Ω → 𝓣₀) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) :
    IsAchievableBenchmarkTriple K B D P Θ T Z V =
      ∃ (𝓦 : Type u) (_ : MeasurableSpace 𝓦) (Wpriv : Ω → 𝓦) (S : Ω → Fin K → Bool)
        (q : Fin K → ((Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) → PMF 𝓣₀),
        IsExactBudgetPolicy B P Θ T Z V Wpriv S ∧ (∀ i : Fin K, IsMeasurablePredictor (q i)) ∧
        benchmarkVerifiedRiskENNReal B P Θ T Z V S q ≠ ⊤ ∧
        benchmarkVerifiedRisk B P Θ T Z V S q ≤ D := by rfl

end BenchmarkDefinitions

/-! ### 2. Optimal hit rate under score-based selection -/

section OptimalHitRate

/-- If `X` is independent of `Y` and `(X, Y)` is independent of `W`, then `X` is independent of
`(Y, W)`. -/
lemma indepFun_prodMk_right_of_indepFun_pair {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {W : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hXY : IndepFun X Y P) (hXY_W : IndepFun (fun ω ↦ (X ω, Y ω)) W P) :
    IndepFun X (fun ω ↦ (Y ω, W ω)) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hW).aemeasurable]
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map
    (hX.prodMk hY).aemeasurable hW.aemeasurable).1 hXY_W
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hW.aemeasurable).1
    (hXY_W.comp measurable_snd measurable_id)
  calc P.map (fun ω ↦ (X ω, (Y ω, W ω)))
      = (P.map (fun ω ↦ ((X ω, Y ω), W ω))).map
          (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ _) := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hX.prodMk hY).prodMk hW)]; rfl
    _ = (((P.map X).prod (P.map Y)).prod (P.map W)).map MeasurableEquiv.prodAssoc := by rw [h2, h1]
    _ = (P.map X).prod (P.map (fun ω ↦ (Y ω, W ω))) := by
        rw [(measurePreserving_prodAssoc (P.map X) (P.map Y) (P.map W)).map_eq, ← h3]

/-- Under mutual independence `iIndepFun f P`, coordinate `i` is independent of all remaining
coordinates `{j : Fin K // j ≠ i}`. -/
lemma indepFun_coord_compl {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {K : ℕ} {P : Measure Ω} {f : Fin K → Ω → α} (hf : ∀ j : Fin K, Measurable (f j))
    (hind : iIndepFun f P) (i : Fin K) :
    IndepFun (f i) (fun ω (j : {j : Fin K // j ≠ i}) ↦ f j.1 ω) P :=
  (hind.indepFun_finset ({i} : Finset (Fin K)) ({i}ᶜ : Finset (Fin K))
    (Finset.disjoint_left.2 fun _ h1 h2 ↦ (Finset.mem_compl.1 h2) h1) hf).comp
    (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset (Fin K))))
    (measurable_pi_iff.2 fun j : {j : Fin K // j ≠ i} ↦
      measurable_pi_apply (⟨j.1, Finset.mem_compl.2 (Finset.notMem_singleton.2 j.2)⟩ :
        ({i}ᶜ : Finset (Fin K))))

/-- Any bounded `[0, 1]` measurable function masked by a measurable predicate is integrable on a
finite measure space. -/
lemma integrable_ite_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {g : Ω → ℝ} (hg : Measurable g) (hb : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) :
    Integrable (fun ω ↦ if p ω then g ω else 0) P :=
  Integrable.of_bound (hg.ite hp measurable_const).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      split_ifs <;> [exact (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2; norm_num])

private lemma integrable_ite_bayesScore {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    {K : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩}
    {S : Ω → Fin K → Bool} (hS : Measurable S) (hZ : ∀ j, Measurable (Z j)) (i : Fin K) :
    Integrable (fun ω ↦ if S ω i then bayesScore P (T i) (Z i) (Z i ω) else 0) P :=
  integrable_ite_unit (((measurable_pi_apply i).comp hS) (measurableSet_singleton true))
    ((measurable_bayesScore P (T i) (Z i)).comp (hZ i))
    fun _ ↦ ⟨bayesScore_nonneg P (T i) (Z i) _, bayesScore_le_one P (T i) (Z i) _⟩

/-- On a finite measure space, the sum of the top `B` Bayesian screening scores is integrable. -/
lemma integrable_topBSum_bayesScore {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    {K B : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩}
    (hZ : ∀ j, Measurable (Z j)) :
    Integrable (fun ω ↦ topBSum B (fun j : Fin K ↦ bayesScore P (T j) (Z j) (Z j ω))) P :=
  Integrable.of_bound ((measurable_topBSum B K).comp (measurable_pi_iff.2 fun j ↦
    (measurable_bayesScore P (T j) (Z j)).comp (hZ j))).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_topBSum_le_sum_abs B _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
        fun j _ ↦ (abs_of_nonneg (bayesScore_nonneg P (T j) (Z j) _)).trans_le
          (bayesScore_le_one P (T j) (Z j) _)).trans_eq (by simp)))

private lemma integral_coord_select_and_type_eq_bayesScore {Ω 𝓣 𝓩 𝓥 𝓦 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    [MeasurableSpace 𝓦] {K B : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool} (hT : ∀ j, Measurable (T j))
    (hZ : ∀ j, Measurable (Z j)) (hind_screen : iIndepFun (fun j ω ↦ (T j ω, Z j ω)) P)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) (i : Fin K) :
    (∫ ω, (if S ω i ∧ T i ω then (1 : ℝ) else 0) ∂P) =
      ∫ ω, (if S ω i then bayesScore P (T i) (Z i) (Z i ω) else 0) ∂P := by
  obtain ⟨g, hg, hS⟩ := hpol.exists_rule
  let U : Ω → ({j : Fin K // j ≠ i} → 𝓩) × 𝓦 := fun ω ↦ (fun j ↦ Z j.1 ω, Wpriv ω)
  have hZc : Measurable fun ω (j : {j : Fin K // j ≠ i}) ↦ Z j.1 ω :=
    measurable_pi_iff.2 fun j ↦ hZ j.1
  have hU_meas := hZc.prodMk hpol.measurable_priv
  have hind_U := indepFun_prodMk_right_of_indepFun_pair ((hT i).prodMk (hZ i)) hZc
    hpol.measurable_priv
    ((indepFun_coord_compl (fun j ↦ (hT j).prodMk (hZ j)) hind_screen i).comp measurable_id
      (measurable_pi_iff.2 fun j ↦ measurable_snd.comp (measurable_pi_apply j)))
    (hpol.priv_indep.symm.comp ((((measurable_fst.comp ((measurable_pi_apply i).comp
      measurable_snd)).prodMk (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply i
      ).comp measurable_snd)))).prodMk (measurable_pi_iff.2 fun (j : {j : Fin K // j ≠ i}) ↦
        measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply j.1).comp
          measurable_snd))))) measurable_id)
  let h_i : 𝓩 × (({j : Fin K // j ≠ i} → 𝓩) × 𝓦) → Bool :=
    fun p ↦ g (fun j ↦ if hj : j = i then p.1 else p.2.1 ⟨j, hj⟩, p.2.2) i
  have hh_meas : Measurable h_i := ((measurable_pi_apply i).comp hg).comp
    ((measurable_pi_iff.2 fun j ↦ by
      by_cases hj : j = i <;> simp only [hj, ↓reduceDIte]
      · exact measurable_fst
      · exact (measurable_pi_apply (⟨j, hj⟩ : {k : Fin K // k ≠ i})).comp
          measurable_snd.fst).prodMk measurable_snd.snd)
  have hSi_eq : ∀ ω, S ω i = h_i (Z i ω, U ω) := fun ω ↦ by
    rw [hS ω]; dsimp [h_i, U]; congr 2; ext j; by_cases hj : j = i <;> simp [hj]
  let φ₁ : (Bool × 𝓩) × (({j : Fin K // j ≠ i} → 𝓩) × 𝓦) → ℝ :=
    fun q ↦ if h_i (q.1.2, q.2) ∧ q.1.1 then 1 else 0
  let φ₂ : (Bool × 𝓩) × (({j : Fin K // j ≠ i} → 𝓩) × 𝓦) → ℝ :=
    fun q ↦ if h_i (q.1.2, q.2) then bayesScore P (T i) (Z i) q.1.2 else 0
  have hφ₁ : Measurable φ₁ := measurable_const.ite (((hh_meas.comp
    (measurable_fst.snd.prodMk measurable_snd)) (measurableSet_singleton true)).inter
    (measurable_fst.fst (measurableSet_singleton true))) measurable_const
  have hφ₂ : Measurable φ₂ := ((measurable_bayesScore P (T i) (Z i)).comp measurable_fst.snd).ite
    ((hh_meas.comp (measurable_fst.snd.prodMk measurable_snd)) (measurableSet_singleton true))
    measurable_const
  have hint₁ : Integrable φ₁ ((P.map (fun ω ↦ (T i ω, Z i ω))).prod (P.map U)) :=
    Integrable.of_bound hφ₁.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
      dsimp [φ₁]; split_ifs <;> norm_num)
  have hint₂ : Integrable φ₂ ((P.map (fun ω ↦ (T i ω, Z i ω))).prod (P.map U)) :=
    Integrable.of_bound hφ₂.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
      dsimp [φ₂]; split_ifs
      · exact (Real.norm_of_nonneg (bayesScore_nonneg P (T i) (Z i) _)).trans_le
          (bayesScore_le_one P (T i) (Z i) _)
      · norm_num)
  simp_rw [hSi_eq]
  change (∫ ω, φ₁ ((T i ω, Z i ω), U ω) ∂P) = ∫ ω, φ₂ ((T i ω, Z i ω), U ω) ∂P
  rw [← integral_map (((hT i).prodMk (hZ i)).prodMk hU_meas).aemeasurable hφ₁.aestronglyMeasurable,
    ← integral_map (((hT i).prodMk (hZ i)).prodMk hU_meas).aemeasurable hφ₂.aestronglyMeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map ((hT i).prodMk (hZ i)).aemeasurable
      hU_meas.aemeasurable).1 hind_U, integral_prod_symm φ₁ hint₁, integral_prod_symm φ₂ hint₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
  rw [integral_map (f := fun p ↦ φ₁ (p, u)) ((hT i).prodMk (hZ i)).aemeasurable
      (hφ₁.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
    integral_map (f := fun p ↦ φ₂ (p, u)) ((hT i).prodMk (hZ i)).aemeasurable
      (hφ₂.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]
  let gu : 𝓩 → ℝ := fun z ↦ if h_i (z, u) then 1 else 0
  have hgu : Measurable gu := measurable_const.ite
    ((hh_meas.comp (measurable_id.prodMk measurable_const)) (measurableSet_singleton true))
    measurable_const
  rw [show (fun ω ↦ φ₁ ((T i ω, Z i ω), u)) = fun ω ↦ if T i ω then gu (Z i ω) else 0 by
      ext ω; dsimp [φ₁, gu]; cases h_i (Z i ω, u) <;> cases T i ω <;> simp,
    show (fun ω ↦ φ₂ ((T i ω, Z i ω), u)) = fun ω ↦ bayesScore P (T i) (Z i) (Z i ω) * gu (Z i ω)
      by ext ω; dsimp [φ₂, gu]; cases h_i (Z i ω, u) <;> simp]
  exact integral_indicator_true_mul_eq_bayesScore P (hT i) (hZ i) hgu

/-- Tower identity for the expected informative verification count of any budget policy:
$\mathbb{E}[\sum_{i=1}^K \mathbf{1}_{S_i \wedge T_i}] = \mathbb{E}[\sum_{i=1}^K \mathbf{1}_{S_i}
\eta_i(Z_i)]$. -/
theorem integral_select_and_type_eq_bayesScore {Ω 𝓣 𝓩 𝓥 𝓦 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    [MeasurableSpace 𝓦] {K B : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool}
    (hT : ∀ i, Measurable (T i)) (hZ : ∀ i, Measurable (Z i))
    (hind_screen : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) P)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) :
    (∫ ω, (∑ i : Fin K, if S ω i ∧ T i ω then (1 : ℝ) else 0) ∂P) =
      ∫ ω, (∑ i : Fin K, if S ω i then bayesScore P (T i) (Z i) (Z i ω) else 0) ∂P := by
  have hS := hpol.measurable_select hZ
  have hmSTi : ∀ i, MeasurableSet {ω | S ω i = true ∧ T i ω = true} := fun i ↦
    (((measurable_pi_apply i).comp hS) (measurableSet_singleton true)).inter
      (hT i (measurableSet_singleton true))
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_ite_unit (hmSTi i) measurable_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩),
    integral_finsetSum Finset.univ fun i _ ↦ integrable_ite_bayesScore hS hZ i]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_coord_select_and_type_eq_bayesScore hT hZ hind_screen hpol i

/-- Optimal hit-rate upper bound (`thm:optimal-hitrate`, `eq:hit-rate-opt`): for any $(K, B)$-budget
verification policy $S$, the expected number of informative verifications is at most the expected
sum of the $B$ largest Bayesian screening scores. -/
theorem optimal_hitrate_le {Ω 𝓩 𝓣 𝓥 𝓦 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K B : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩}
    {V : Fin K → Ω → 𝓥} {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool}
    (hT : ∀ i, Measurable (T i)) (hZ : ∀ i, Measurable (Z i))
    (hind_screen : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) P)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) :
    (∫ ω, (∑ i : Fin K, if S ω i ∧ T i ω then (1 : ℝ) else 0) ∂P) ≤
      ∫ ω, topBSum B (fun i : Fin K ↦ bayesScore P (T i) (Z i) (Z i ω)) ∂P := by
  rw [integral_select_and_type_eq_bayesScore hT hZ hind_screen hpol]
  refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_ite_bayesScore (hpol.measurable_select hZ) hZ i)
    (integrable_topBSum_bayesScore hZ) ?_
  filter_upwards [hpol.budget_ae] with ω hω
  rw [← Finset.sum_filter]
  exact sum_le_topBSum_of_card_le_of_nonneg (by rwa [Finset.card_filter])
    fun i ↦ bayesScore_nonneg P (T i) (Z i) _

/-- Optimal hit-rate achievability (`thm:optimal-hitrate`, `eq:hit-rate-opt`): verifying the top-$B$
Bayesian screening scores `topBScorePolicy B P T Z` achieves equality in `optimal_hitrate_le`. -/
theorem optimal_hitrate_achieved {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    {K : ℕ} (B : ℕ) {P : Measure Ω} [IsProbabilityMeasure P] {T : Fin K → Ω → Bool}
    {Z : Fin K → Ω → 𝓩} (hT : ∀ i, Measurable (T i)) (hZ : ∀ i, Measurable (Z i))
    (hind_screen : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) P) :
    (∫ ω, (∑ i : Fin K, if topBScorePolicy B P T Z ω i ∧ T i ω then (1 : ℝ) else 0) ∂P) =
      ∫ ω, topBSum B (fun i : Fin K ↦ bayesScore P (T i) (Z i) (Z i ω)) ∂P := by
  rw [integral_select_and_type_eq_bayesScore hT hZ hind_screen
    (isBudgetPolicy_topBScorePolicy B P (fun _ : Ω ↦ ()) T Z (fun _ _ ↦ ()))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; set x : Fin K → ℝ := fun i ↦ bayesScore P (T i) (Z i) (Z i ω)
  rw [show (∑ i : Fin K, if topBScorePolicy B P T Z ω i then x i else 0) =
      ∑ i ∈ topBSet B x, x i by rw [← Finset.sum_filter]; congr 1; ext i; simp [x],
    sum_topBSet_eq_topBSum]

end OptimalHitRate

section BenchmarkPredictor

/-- Canonical benchmark side-channel predictor (`sections/appendices.tex:624-628`): predicts the
informative verification posterior $\mathbb{P}(\Theta_i = \cdot \mid V_i = v, T_i = \mathrm{true})$
when record $i$ is verified and informative, and predicts the prior $P_{\Theta_i}$ otherwise. -/
noncomputable def benchmarkBayesPredictor {Ω 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [Nonempty 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓥] {K : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Fin K → Ω → 𝓣₀) (hΘ : ∀ i, Measurable (Θ i)) (T : Fin K → Ω → Bool)
    (V : Fin K → Ω → 𝓥) (i : Fin K)
    (w : (Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) : PMF 𝓣₀ :=
  Option.elim (w.2.2 i) (priorPMF P (Θ i) (hΘ i)) fun tv ↦
    if tv.1 then bayesPosterior (ProbabilityTheory.cond P {ω | T i ω = true}) (Θ i) (V i) tv.2
    else priorPMF P (Θ i) (hΘ i)

lemma benchmarkBayesPredictor_def {Ω 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [Nonempty 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓥] {K : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Fin K → Ω → 𝓣₀) (hΘ : ∀ i, Measurable (Θ i)) (T : Fin K → Ω → Bool)
    (V : Fin K → Ω → 𝓥) (i : Fin K)
    (w : (Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) :
    benchmarkBayesPredictor P Θ hΘ T V i w =
      Option.elim (w.2.2 i) (priorPMF P (Θ i) (hΘ i)) fun tv ↦
        if tv.1 then bayesPosterior (ProbabilityTheory.cond P {ω | T i ω = true}) (Θ i) (V i) tv.2
        else priorPMF P (Θ i) (hΘ i) := by rfl

/-- `benchmarkBayesPredictor` is coordinatewise measurable for every record $i$. -/
theorem isMeasurablePredictor_benchmarkBayesPredictor {Ω 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [Nonempty 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Fin K → Ω → 𝓣₀) (hΘ : ∀ i, Measurable (Θ i)) (T : Fin K → Ω → Bool)
    (V : Fin K → Ω → 𝓥) (i : Fin K) :
    IsMeasurablePredictor (benchmarkBayesPredictor (𝓩 := 𝓩) P Θ hΘ T V i) := by
  refine isMeasurablePredictor_iff.2 fun θ ↦ ?_
  have hf : Measurable fun opt : Option (Bool × 𝓥) ↦
      (Option.elim opt (priorPMF P (Θ i) (hΘ i)) fun tv ↦
        if tv.1 then bayesPosterior (ProbabilityTheory.cond P {ω | T i ω = true}) (Θ i) (V i) tv.2
        else priorPMF P (Θ i) (hΘ i)) θ := by
    rw [Option.measurable_iff,
      show (fun x : Bool × 𝓥 ↦ ((some x).elim (priorPMF P (Θ i) (hΘ i)) fun tv ↦
          if tv.1 = true then bayesPosterior (ProbabilityTheory.cond P {ω | T i ω = true})
            (Θ i) (V i) tv.2 else priorPMF P (Θ i) (hΘ i)) θ) = fun tv ↦ if tv.1 = true
          then bayesPosterior (ProbabilityTheory.cond P {ω | T i ω = true}) (Θ i) (V i) tv.2 θ
          else priorPMF P (Θ i) (hΘ i) θ by ext ⟨b, _⟩; cases b <;> rfl]
    exact ((isMeasurablePredictor_iff.1
      (isMeasurablePredictor_bayesPosterior _ (Θ i) (V i)) θ).comp measurable_snd).ite
      (measurable_fst (measurableSet_singleton true)) measurable_const
  exact hf.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

end BenchmarkPredictor

end Papers.arxiv_2602_09127
