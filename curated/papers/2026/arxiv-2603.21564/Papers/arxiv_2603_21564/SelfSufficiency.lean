module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashar Talebirad, Ali Parsaee, Csongor Y.
   Szepesvari, Amirhossein Nadiri, Osmar Zaiane, "Toward a Theory of Hierarchical Memory for
   Language Agents", arXiv:2603.21564 (v1), https://arxiv.org/abs/2603.21564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Self-Sufficiency Spectrum and Query-Information Bounds

Formalizes the representative self-sufficiency spectrum $\mathrm{SS}(\rho, G_j)$, its computable
LLM likelihood proxy $\mathrm{SS}_\theta(\rho, G_j)$, and its query-dependent refinement
$\mathrm{SS}_Q(\rho, G_j, Q)$:

1. **Construction-time self-sufficiency $\mathrm{SS}(\rho, G_j)$**: Defined as
   $I_P(G_j; \rho(G_j)) / H_P(G_j) = 1 - H_P(G_j \mid \rho(G_j)) / H_P(G_j)$ when
   $H_P(G_j) > 0$, and $1$ when $H_P(G_j) = 0$. Lies in $[0, 1]$, equals $1$ iff $\rho$ is
   lossless on $G_j$, equals $0$ iff $\rho(G_j)$ is independent of $G_j$, and bounds the query
   information loss $I_P(Q; G_j) - I_P(Q; \rho(G_j)) \le H_P(G_j \mid \rho(G_j)) =
   (1 - \mathrm{SS}(\rho, G_j)) H_P(G_j)$.
2. **Computable model proxy $\mathrm{SS}_\theta$**: $1 - (-\log P_\theta(G_j \mid \rho(G_j))) /
   (-\log P_\theta(G_j))$ for a parameterized language-model likelihood pair
   $(P_\theta(\cdot), P_\theta(\cdot \mid y))$, lying in $[0, 1]$ when conditioning improves
   likelihood and turning strictly negative when hallucination degrades conditional likelihood below
   marginal likelihood.
3. **Query-dependent self-sufficiency $\mathrm{SS}_Q$**: $I_P(Q; \rho(G_j)) / I_P(Q; G_j) \in
   [0, 1]$, satisfying $\mathrm{SS}_Q \ge 1 - (1 - \mathrm{SS}) / r_Q$ where $r_Q =
   I_P(Q; G_j) / H_P(G_j)$ is query relevance.

## Main declarations

- `selfSufficiency`: construction-time self-sufficiency $\mathrm{SS}(\rho, G_j)$.
- `selfSufficiency_eq_one_sub`: identity $\mathrm{SS}(\rho, G_j) = 1 - H_P(G_j \mid \rho(G_j)) /
  H_P(G_j)$.
- `selfSufficiency_mem_Icc`: bounds $0 \le \mathrm{SS}(\rho, G_j) \le 1$.
- `query_mutualInfo_sub_le_condEntropy` and `query_mutualInfo_sub_le_selfSufficiency`: query
  information-loss bounds via conditional entropy and self-sufficiency.
- `modelSelfSufficiencyProxy`: LLM likelihood proxy $\mathrm{SS}_\theta$ for parameterized
  marginal/conditional `PMF` models and its valid vs. hallucination regimes.
- `querySelfSufficiency` and `queryRelevance`: $\mathrm{SS}_Q$ and $r_Q$.
- `querySelfSufficiency_mem_Icc` and `querySelfSufficiency_ge_one_sub_div`: Data Processing
  Inequality range $[0, 1]$ and relevance lower bound $\mathrm{SS}_Q \ge 1 - (1 - \mathrm{SS}) /
  r_Q$.

## Source correspondence

- `workshop_paper.tex` Section 2.3 (Self-Sufficiency and the C--T Coupling, lines 87–98, eq. 1)
- `workshop_paper.tex` Appendix A (Alternate Self-Sufficiency Measures, lines 146–175, eqs. 2–4)

## Formalization Notes

- `modelSelfSufficiencyProxy` guards the degenerate $-\log P_\theta(G_j) = 0$ case
  ($P_\theta(G_j) = 1$) to `1`, matching the zero-entropy convention of `selfSufficiency`.
-/

public section

namespace Papers.arxiv_2603_21564

open MeasureTheory InformationTheory

section ConstructionSelfSufficiency

variable {Ω X Y Q : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSpace Y]

/-- Construction-time self-sufficiency $\mathrm{SS}(\rho, G_j)$ of representative function
$\rho : X \to Y$ on group variable $G_j : \Omega \to X$, defined as
$I_P(G_j; \rho(G_j)) / H_P(G_j)$ when $H_P(G_j) \neq 0$ and $1$ when $H_P(G_j) = 0$. -/
@[expose] noncomputable def selfSufficiency (ρ : X → Y) (G : Ω → X) (P : Measure Ω) : ℝ :=
  if shannonEntropyRVReal G P = 0 then 1
  else (mutualInfoRV G (ρ ∘ G) P).toReal / shannonEntropyRVReal G P

/-- Definitional unfolding of `selfSufficiency`. -/
lemma selfSufficiency_def (ρ : X → Y) (G : Ω → X) (P : Measure Ω) :
    selfSufficiency ρ G P =
      if shannonEntropyRVReal G P = 0 then 1
      else (mutualInfoRV G (ρ ∘ G) P).toReal / shannonEntropyRVReal G P := rfl

/-- When $H_P(G_j) = 0$, self-sufficiency is $1$. -/
@[simp]
theorem selfSufficiency_of_entropy_eq_zero (ρ : X → Y) {G : Ω → X} {P : Measure Ω}
    (h0 : shannonEntropyRVReal G P = 0) :
    selfSufficiency ρ G P = 1 := by
  simp [selfSufficiency_def, h0]

/-- Mutual information between a random variable $G$ and its deterministic representative
$\rho \circ G$ equals $H_P(G) - H_P(G \mid \rho \circ G)$. -/
theorem toReal_mutualInfoRV_comp_eq_sub [MeasurableSingletonClass X] [Fintype Y]
    [MeasurableSingletonClass Y] {G : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : AEMeasurable G P) {ρ : X → Y} (hρ : Measurable ρ) :
    (mutualInfoRV G (ρ ∘ G) P).toReal =
      shannonEntropyRVReal G P - condEntropyRVReal G (ρ ∘ G) P :=
  toReal_mutualInfoRV_eq_sub_condEntropyRVReal hG (hρ.comp_aemeasurable hG)

/-- **Conditional-entropy formula for self-sufficiency** (Eq. 1): when $H_P(G_j) > 0$,
$\mathrm{SS}(\rho, G_j) = 1 - H_P(G_j \mid \rho(G_j)) / H_P(G_j)$. -/
theorem selfSufficiency_eq_one_sub [MeasurableSingletonClass X] [Fintype Y]
    [MeasurableSingletonClass Y] {G : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : AEMeasurable G P) {ρ : X → Y} (hρ : Measurable ρ)
    (hpos : 0 < shannonEntropyRVReal G P) :
    selfSufficiency ρ G P =
      1 - condEntropyRVReal G (ρ ∘ G) P / shannonEntropyRVReal G P := by
  rw [selfSufficiency_def, ite_eq_right (fun h0 ↦ absurd h0 hpos.ne'),
    toReal_mutualInfoRV_comp_eq_sub hG hρ, sub_div, div_self hpos.ne']

/-- **Self-sufficiency lies in $[0, 1]$** for every deterministic representative map. -/
theorem selfSufficiency_mem_Icc [MeasurableSingletonClass X] [Finite Y]
    [MeasurableSingletonClass Y] {G : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : AEMeasurable G P) {ρ : X → Y} (hρ : Measurable ρ) :
    selfSufficiency ρ G P ∈ Set.Icc (0 : ℝ) 1 := by
  cases nonempty_fintype Y
  by_cases h0 : shannonEntropyRVReal G P = 0
  · simp [h0]
  · have hpos : 0 < shannonEntropyRVReal G P :=
      lt_of_le_of_ne (shannonEntropyReal_nonneg (P.map G)) (Ne.symm h0)
    rw [selfSufficiency_eq_one_sub hG hρ hpos]
    have hcond_nn : 0 ≤ condEntropyRVReal G (ρ ∘ G) P := condEntropyRVReal_nonneg G (ρ ∘ G) P
    have hcond_le : condEntropyRVReal G (ρ ∘ G) P ≤ shannonEntropyRVReal G P :=
      condEntropyRVReal_le_shannonEntropyRVReal hG (hρ.comp_aemeasurable hG)
    refine ⟨?_, ?_⟩
    · have : condEntropyRVReal G (ρ ∘ G) P / shannonEntropyRVReal G P ≤ 1 :=
        (div_le_one hpos).2 hcond_le
      linarith
    · have : 0 ≤ condEntropyRVReal G (ρ ∘ G) P / shannonEntropyRVReal G P :=
        div_nonneg hcond_nn hpos.le
      linarith

/-- When $H_P(G_j) > 0$, $\mathrm{SS}(\rho, G_j) = 1$ iff $H_P(G_j \mid \rho(G_j)) = 0$. -/
theorem selfSufficiency_eq_one_iff [MeasurableSingletonClass X] [Fintype Y]
    [MeasurableSingletonClass Y] {G : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : AEMeasurable G P) {ρ : X → Y} (hρ : Measurable ρ)
    (hpos : 0 < shannonEntropyRVReal G P) :
    selfSufficiency ρ G P = 1 ↔ condEntropyRVReal G (ρ ∘ G) P = 0 := by
  rw [selfSufficiency_eq_one_sub hG hρ hpos, sub_eq_self, div_eq_zero_iff, or_iff_left hpos.ne']

/-- When $H_P(G_j) > 0$, $\mathrm{SS}(\rho, G_j) = 0$ iff $G_j$ and $\rho(G_j)$ are
independent. -/
theorem selfSufficiency_eq_zero_iff [MeasurableSingletonClass X] [Finite Y]
    [MeasurableSingletonClass Y] {G : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : AEMeasurable G P) {ρ : X → Y} (hρ : Measurable ρ)
    (hpos : 0 < shannonEntropyRVReal G P) :
    selfSufficiency ρ G P = 0 ↔ ProbabilityTheory.IndepFun G (ρ ∘ G) P := by
  cases nonempty_fintype Y
  rw [selfSufficiency_def, ite_eq_right (fun h0 ↦ absurd h0 hpos.ne'),
    div_eq_zero_iff, or_iff_left hpos.ne', ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfoRV_ne_top_of_fintype G (ρ ∘ G) P),
    mutualInfoRV_eq_zero_iff_indepFun hG (hρ.comp_aemeasurable hG)]

/-- **Exact query mutual-information drop identity**: for any deterministic representative
$\rho \circ G$, $(I_P(Q; G))_{\mathbb{R}} - (I_P(Q; \rho \circ G))_{\mathbb{R}} =
I_{P,\mathbb{R}}(Q; G \mid \rho \circ G)$. -/
theorem query_mutualInfo_sub_eq_condMutualInfo [MeasurableSingletonClass X] [Fintype Y]
    [MeasurableSingletonClass Y] [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {Qrv : Ω → Q} {G : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Qrv P) (hG : AEMeasurable G P) {ρ : X → Y} (hρ : Measurable ρ) :
    (mutualInfoRV Qrv G P).toReal - (mutualInfoRV Qrv (ρ ∘ G) P).toReal =
      condMutualInfoRVReal Qrv G (ρ ∘ G) P := by
  have hρG : AEMeasurable (ρ ∘ G) P := hρ.comp_aemeasurable hG
  have hGρG : shannonEntropyRVReal (fun ω ↦ (G ω, (ρ ∘ G) ω)) P = shannonEntropyRVReal G P := by
    rw [shannonEntropyRVReal_prod_eq_left hG hρG, condEntropyRVReal_comp_self hρ hG, add_zero]
  have hQGρG : shannonEntropyRVReal (fun ω ↦ ((Qrv ω, G ω), (ρ ∘ G) ω)) P =
      shannonEntropyRVReal (fun ω ↦ (Qrv ω, G ω)) P := by
    have hdet : condEntropyRVReal (ρ ∘ G) (fun ω ↦ (Qrv ω, G ω)) P = 0 := by
      change condEntropyRVReal ((ρ ∘ Prod.snd) ∘ fun ω ↦ (Qrv ω, G ω))
        (fun ω ↦ (Qrv ω, G ω)) P = 0
      exact condEntropyRVReal_comp_self (hρ.comp measurable_snd) (hQ.prodMk hG)
    rw [shannonEntropyRVReal_prod_eq_left (hQ.prodMk hG) hρG, hdet, add_zero]
  rw [toReal_mutualInfoRV_eq_add_sub_joint hQ hG,
    toReal_mutualInfoRV_eq_add_sub_joint hQ hρG,
    condMutualInfoRVReal_eq_joint hQ hG hρG, hGρG, hQGρG]
  ring

/-- **Conditional-entropy bound on query information loss** (Section 2.3): reading $\rho(G_j)$
instead of $G_j$ loses at most $H_P(G_j \mid \rho(G_j))$ in query mutual information. -/
theorem query_mutualInfo_sub_le_condEntropy [MeasurableSingletonClass X] [Fintype Y]
    [MeasurableSingletonClass Y] [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {Qrv : Ω → Q} {G : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Qrv P) (hG : AEMeasurable G P) {ρ : X → Y} (hρ : Measurable ρ) :
    (mutualInfoRV Qrv G P).toReal - (mutualInfoRV Qrv (ρ ∘ G) P).toReal ≤
      condEntropyRVReal G (ρ ∘ G) P := by
  cases nonempty_fintype Q
  have hρG : AEMeasurable (ρ ∘ G) P := hρ.comp_aemeasurable hG
  rw [query_mutualInfo_sub_eq_condMutualInfo hQ hG hρ,
    condMutualInfoRVReal_comm hQ hG hρG, condMutualInfoRVReal_eq_cond_sub hG hQ hρG]
  linarith [condEntropyRVReal_nonneg G (fun ω ↦ (Qrv ω, (ρ ∘ G) ω)) P]

/-- **Self-sufficiency bound on query information loss**:
$(I_P(Q; G_j))_{\mathbb{R}} - (I_P(Q; \rho(G_j)))_{\mathbb{R}} \le
(1 - \mathrm{SS}(\rho, G_j)) H_P(G_j)$. -/
theorem query_mutualInfo_sub_le_selfSufficiency [MeasurableSingletonClass X] [Finite Y]
    [MeasurableSingletonClass Y] [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {Qrv : Ω → Q} {G : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Qrv P) (hG : AEMeasurable G P) {ρ : X → Y} (hρ : Measurable ρ) :
    (mutualInfoRV Qrv G P).toReal - (mutualInfoRV Qrv (ρ ∘ G) P).toReal ≤
      (1 - selfSufficiency ρ G P) * shannonEntropyRVReal G P := by
  cases nonempty_fintype Y
  cases nonempty_fintype Q
  by_cases h0 : shannonEntropyRVReal G P = 0
  · have hcond0 : condEntropyRVReal G (ρ ∘ G) P = 0 :=
      le_antisymm
        ((condEntropyRVReal_le_shannonEntropyRVReal hG (hρ.comp_aemeasurable hG)).trans_eq h0)
        (condEntropyRVReal_nonneg G (ρ ∘ G) P)
    simpa [h0, hcond0] using query_mutualInfo_sub_le_condEntropy hQ hG hρ
  · have hpos : 0 < shannonEntropyRVReal G P :=
      lt_of_le_of_ne (shannonEntropyReal_nonneg (P.map G)) (Ne.symm h0)
    rw [selfSufficiency_eq_one_sub hG hρ hpos]
    have halg :
        (1 - (1 - condEntropyRVReal G (ρ ∘ G) P / shannonEntropyRVReal G P)) *
          shannonEntropyRVReal G P = condEntropyRVReal G (ρ ∘ G) P := by
      field_simp [hpos.ne']
      ring
    rw [halg]
    exact query_mutualInfo_sub_le_condEntropy hQ hG hρ

end ConstructionSelfSufficiency

section ModelProxyAndQueryRefinement

/-- Computable LLM likelihood proxy $\mathrm{SS}_\theta(\rho, G_j) =
1 - (-\log P_\theta(G_j \mid \rho(G_j))) / (-\log P_\theta(G_j))$ (Eq. 2) for a parameterized
model family with marginal distribution `pMarg θ : PMF X` and prompt-conditioned distribution
`pCond θ (ρ g) : PMF X`, guarded to $1$ when $-\log P_\theta(G_j) = 0$. -/
@[expose] noncomputable def modelSelfSufficiencyProxy {Θ X Y : Type*}
    (pMarg : Θ → PMF X) (pCond : Θ → Y → PMF X)
    (θ : Θ) (ρ : X → Y) (g : X) : ℝ :=
  if -Real.log (pMarg θ g).toReal = 0 then 1
  else 1 - (-Real.log (pCond θ (ρ g) g).toReal) / (-Real.log (pMarg θ g).toReal)

/-- Definitional unfolding of `modelSelfSufficiencyProxy`. -/
lemma modelSelfSufficiencyProxy_def {Θ X Y : Type*}
    (pMarg : Θ → PMF X) (pCond : Θ → Y → PMF X)
    (θ : Θ) (ρ : X → Y) (g : X) :
    modelSelfSufficiencyProxy pMarg pCond θ ρ g =
      if -Real.log (pMarg θ g).toReal = 0 then 1
      else 1 - (-Real.log (pCond θ (ρ g) g).toReal) / (-Real.log (pMarg θ g).toReal) := rfl

/-- When conditioning on $\rho(G_j)$ increases or preserves model likelihood
($0 < P_\theta(G_j) \le P_\theta(G_j \mid \rho(G_j))$ and $P_\theta(G_j) < 1$),
$\mathrm{SS}_\theta(\rho, G_j) \in [0, 1]$ (with $P_\theta(G_j \mid \rho(G_j)) \le 1$ guaranteed
by `PMF`). -/
theorem modelSelfSufficiencyProxy_mem_Icc {Θ X Y : Type*}
    (pMarg : Θ → PMF X) (pCond : Θ → Y → PMF X)
    {θ : Θ} {ρ : X → Y} {g : X}
    (hm0 : 0 < (pMarg θ g).toReal) (hm1 : (pMarg θ g).toReal < 1)
    (hle : (pMarg θ g).toReal ≤ (pCond θ (ρ g) g).toReal) :
    modelSelfSufficiencyProxy pMarg pCond θ ρ g ∈ Set.Icc (0 : ℝ) 1 := by
  have hc1 : (pCond θ (ρ g) g).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (pCond θ (ρ g)) g)).trans_eq
      ENNReal.toReal_one
  have hden_pos : 0 < -Real.log (pMarg θ g).toReal := neg_pos.2 (Real.log_neg hm0 hm1)
  have hnum_nn : 0 ≤ -Real.log (pCond θ (ρ g) g).toReal :=
    neg_nonneg.2 (Real.log_nonpos (hm0.trans_le hle).le hc1)
  have hnum_le : -Real.log (pCond θ (ρ g) g).toReal ≤ -Real.log (pMarg θ g).toReal :=
    neg_le_neg (Real.log_le_log hm0 hle)
  rw [modelSelfSufficiencyProxy_def, ite_eq_right (fun h0 ↦ absurd h0 hden_pos.ne')]
  refine ⟨?_, ?_⟩
  · have : -Real.log (pCond θ (ρ g) g).toReal / -Real.log (pMarg θ g).toReal ≤ 1 :=
      (div_le_one hden_pos).2 hnum_le
    linarith
  · have : 0 ≤ -Real.log (pCond θ (ρ g) g).toReal / -Real.log (pMarg θ g).toReal :=
      div_nonneg hnum_nn hden_pos.le
    linarith

/-- **Hallucination / degradation regime** (Appendix A): when $\rho(G_j)$ misleads the model so
that $0 < P_\theta(G_j \mid \rho(G_j)) < P_\theta(G_j) < 1$,
$\mathrm{SS}_\theta(\rho, G_j) < 0$. -/
theorem modelSelfSufficiencyProxy_neg_of_hallucination {Θ X Y : Type*}
    (pMarg : Θ → PMF X) (pCond : Θ → Y → PMF X)
    {θ : Θ} {ρ : X → Y} {g : X}
    (hc0 : 0 < (pCond θ (ρ g) g).toReal)
    (hlt : (pCond θ (ρ g) g).toReal < (pMarg θ g).toReal)
    (hm1 : (pMarg θ g).toReal < 1) :
    modelSelfSufficiencyProxy pMarg pCond θ ρ g < 0 := by
  have hden_pos : 0 < -Real.log (pMarg θ g).toReal :=
    neg_pos.2 (Real.log_neg (hc0.trans hlt) hm1)
  have hnum_gt : -Real.log (pMarg θ g).toReal < -Real.log (pCond θ (ρ g) g).toReal :=
    neg_lt_neg (Real.log_lt_log hc0 hlt)
  rw [modelSelfSufficiencyProxy_def, ite_eq_right (fun h0 ↦ absurd h0 hden_pos.ne')]
  have : 1 < -Real.log (pCond θ (ρ g) g).toReal / -Real.log (pMarg θ g).toReal :=
    (one_lt_div hden_pos).2 hnum_gt
  linarith

variable {Ω X Y Q : Type*} [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]

/-- **Query-dependent self-sufficiency** $\mathrm{SS}_Q(\rho, G_j, Q) =
I_P(Q; \rho(G_j)) / I_P(Q; G_j)$ when $I_P(Q; G_j) > 0$, and $1$ when $I_P(Q; G_j) = 0$
(Eq. 3). -/
@[expose] noncomputable def querySelfSufficiency (ρ : X → Y) (G : Ω → X) (Qrv : Ω → Q)
    (P : Measure Ω) : ℝ :=
  if (mutualInfoRV Qrv G P).toReal = 0 then 1
  else (mutualInfoRV Qrv (ρ ∘ G) P).toReal / (mutualInfoRV Qrv G P).toReal

/-- Definitional unfolding of `querySelfSufficiency`. -/
lemma querySelfSufficiency_def (ρ : X → Y) (G : Ω → X) (Qrv : Ω → Q) (P : Measure Ω) :
    querySelfSufficiency ρ G Qrv P =
      if (mutualInfoRV Qrv G P).toReal = 0 then 1
      else (mutualInfoRV Qrv (ρ ∘ G) P).toReal / (mutualInfoRV Qrv G P).toReal := rfl

/-- Query relevance $r_Q = I_P(Q; G_j) / H_P(G_j)$, guarded to $0$ when $H_P(G_j) = 0$. -/
@[expose] noncomputable def queryRelevance [Fintype X] (G : Ω → X) (Qrv : Ω → Q)
    (P : Measure Ω) : ℝ :=
  if shannonEntropyRVReal G P = 0 then 0
  else (mutualInfoRV Qrv G P).toReal / shannonEntropyRVReal G P

/-- Definitional unfolding of `queryRelevance`. -/
lemma queryRelevance_def [Fintype X] (G : Ω → X) (Qrv : Ω → Q) (P : Measure Ω) :
    queryRelevance G Qrv P =
      if shannonEntropyRVReal G P = 0 then 0
      else (mutualInfoRV Qrv G P).toReal / shannonEntropyRVReal G P := rfl

/-- **Range of $\mathrm{SS}_Q$ via Data Processing Inequality**: $\mathrm{SS}_Q(\rho, G_j, Q) \in
[0, 1]$. -/
theorem querySelfSufficiency_mem_Icc [Finite X] [MeasurableSingletonClass X]
    [Finite Q] [MeasurableSingletonClass Q]
    {Qrv : Ω → Q} {G : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hQ : AEMeasurable Qrv P) (hG : AEMeasurable G P)
    {ρ : X → Y} (hρ : Measurable ρ) :
    querySelfSufficiency ρ G Qrv P ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h0 : (mutualInfoRV Qrv G P).toReal = 0
  · simp [querySelfSufficiency_def, h0]
  · have hpos : 0 < (mutualInfoRV Qrv G P).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    have hdpi : (mutualInfoRV Qrv (ρ ∘ G) P).toReal ≤ (mutualInfoRV Qrv G P).toReal :=
      ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype Qrv G P)
        (by simpa [Function.id_comp] using mutualInfoRV_comp_le hQ hG measurable_id hρ)
    rw [querySelfSufficiency_def, ite_eq_right (fun h ↦ absurd h h0)]
    exact ⟨div_nonneg ENNReal.toReal_nonneg hpos.le, (div_le_one hpos).2 hdpi⟩

/-- Conditional mutual information identity for $\mathrm{SS}_Q$: when $(I_P(Q; G_j))_{\mathbb{R}} >
0$, $\mathrm{SS}_Q = 1 - I_{P,\mathbb{R}}(Q; G_j \mid \rho(G_j)) / (I_P(Q; G_j))_{\mathbb{R}}$. -/
theorem querySelfSufficiency_eq_one_sub [Fintype X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSingletonClass Y] [Fintype Q] [MeasurableSingletonClass Q]
    {Qrv : Ω → Q} {G : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hQ : AEMeasurable Qrv P) (hG : AEMeasurable G P)
    {ρ : X → Y} (hρ : Measurable ρ)
    (hpos : 0 < (mutualInfoRV Qrv G P).toReal) :
    querySelfSufficiency ρ G Qrv P =
      1 - condMutualInfoRVReal Qrv G (ρ ∘ G) P / (mutualInfoRV Qrv G P).toReal := by
  rw [querySelfSufficiency_def, ite_eq_right (fun h0 ↦ absurd h0 hpos.ne'),
    ← query_mutualInfo_sub_eq_condMutualInfo hQ hG hρ, sub_div, div_self hpos.ne']
  ring

/-- **Relevance lower bound on $\mathrm{SS}_Q$** (Eq. 4): when $H_P(G_j) > 0$ and
$(I_P(Q; G_j))_{\mathbb{R}} > 0$, $\mathrm{SS}_Q \ge 1 - (1 - \mathrm{SS}) / r_Q$. -/
theorem querySelfSufficiency_ge_one_sub_div [Fintype X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSingletonClass Y] [Finite Q] [MeasurableSingletonClass Q]
    {Qrv : Ω → Q} {G : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hQ : AEMeasurable Qrv P) (hG : AEMeasurable G P)
    {ρ : X → Y} (hρ : Measurable ρ)
    (hHpos : 0 < shannonEntropyRVReal G P)
    (hIpos : 0 < (mutualInfoRV Qrv G P).toReal) :
    1 - (1 - selfSufficiency ρ G P) / queryRelevance G Qrv P ≤
      querySelfSufficiency ρ G Qrv P := by
  cases nonempty_fintype Y
  cases nonempty_fintype Q
  rw [selfSufficiency_eq_one_sub hG hρ hHpos, queryRelevance_def,
    ite_eq_right (fun h0 ↦ absurd h0 hHpos.ne'),
    querySelfSufficiency_eq_one_sub hQ hG hρ hIpos]
  have halg :
      (1 - (1 - condEntropyRVReal G (ρ ∘ G) P / shannonEntropyRVReal G P)) /
        ((mutualInfoRV Qrv G P).toReal / shannonEntropyRVReal G P) =
      condEntropyRVReal G (ρ ∘ G) P / (mutualInfoRV Qrv G P).toReal := by
    field_simp [hHpos.ne', hIpos.ne']
    ring
  rw [halg]
  have hle : condMutualInfoRVReal Qrv G (ρ ∘ G) P ≤ condEntropyRVReal G (ρ ∘ G) P := by
    rw [← query_mutualInfo_sub_eq_condMutualInfo hQ hG hρ]
    exact query_mutualInfo_sub_le_condEntropy hQ hG hρ
  have hdiv : condMutualInfoRVReal Qrv G (ρ ∘ G) P / (mutualInfoRV Qrv G P).toReal ≤
      condEntropyRVReal G (ρ ∘ G) P / (mutualInfoRV Qrv G P).toReal :=
    div_le_div_of_nonneg_right hle hIpos.le
  linarith

end ModelProxyAndQueryRefinement

section ConcreteSelfSufficiencyWitnesses

open scoped ENNReal

/-- Non-degenerate realization of both extremes of the self-sufficiency spectrum on a uniform
distribution over 4 outcomes (`Fin 4`): the identity summary achieves $\mathrm{SS} = 1$, while
a constant category label achieves $\mathrm{SS} = 0$. -/
theorem exists_selfSufficiency_one_and_zero :
    ∃ (P : Measure (Fin 4)), IsProbabilityMeasure P ∧
      selfSufficiency (id : Fin 4 → Fin 4) id P = 1 ∧
      selfSufficiency (fun _ : Fin 4 ↦ ()) id P = 0 := by
  let p : PMF (Fin 4) := PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹) (by
    simp [Finset.sum_const, ENNReal.mul_inv_cancel])
  have hH : shannonEntropyRVReal (id : Fin 4 → Fin 4) p.toMeasure =
      Real.log (Fintype.card (Fin 4)) := by
    rw [shannonEntropyRVReal_def, Measure.map_id]
    exact (shannonEntropyReal_eq_log_card_iff p.toMeasure).2 fun x ↦ by
      rw [p.toMeasure_apply_singleton x (measurableSet_singleton x)]
      simp [p]
  have hHpos : 0 < shannonEntropyRVReal (id : Fin 4 → Fin 4) p.toMeasure := by
    rw [hH, Fintype.card_fin]
    exact Real.log_pos (by norm_num)
  refine ⟨p.toMeasure, PMF.toMeasure.isProbabilityMeasure p, ?_, ?_⟩
  · rw [selfSufficiency_eq_one_iff aemeasurable_id measurable_id hHpos]
    exact condEntropyRVReal_comp_self measurable_id aemeasurable_id
  · rw [selfSufficiency_eq_zero_iff aemeasurable_id measurable_const hHpos,
      ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    by_cases ht : () ∈ t
    · have hpre : ((fun _ : Fin 4 ↦ ()) ∘ id) ⁻¹' t = Set.univ := by ext; simp [ht]
      simp [hpre]
    · have hpre : ((fun _ : Fin 4 ↦ ()) ∘ id) ⁻¹' t = ∅ := by ext; simp [ht]
      simp [hpre]

/-- Non-degenerate realization of low construction-time self-sufficiency ($\mathrm{SS} = 1/3$)
coexisting with full query-dependent self-sufficiency ($\mathrm{SS}_Q = 1$) on a product
space `Bool × Fin 4` when the routing label `Prod.fst` captures the query variable cleanly. -/
theorem exists_low_selfSufficiency_high_querySelfSufficiency :
    ∃ (P : Measure (Bool × Fin 4)), IsProbabilityMeasure P ∧
      0 < shannonEntropyRVReal id P ∧
      0 < (mutualInfoRV Prod.fst id P).toReal ∧
      selfSufficiency Prod.fst id P = (3 : ℝ)⁻¹ ∧
      queryRelevance id Prod.fst P = (3 : ℝ)⁻¹ ∧
      querySelfSufficiency Prod.fst id Prod.fst P = 1 := by
  let P₁ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let P₂ : Measure (Fin 4) := (PMF.uniformFintype (Fin 4)).toMeasure
  let P : Measure (Bool × Fin 4) := P₁.prod P₂
  have hP1 : IsProbabilityMeasure P₁ := PMF.toMeasure.isProbabilityMeasure _
  have hP2 : IsProbabilityMeasure P₂ := PMF.toMeasure.isProbabilityMeasure _
  have hP : IsProbabilityMeasure P := inferInstance
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP_sing : ∀ z : Bool × Fin 4, P {z} = (Fintype.card (Bool × Fin 4) : ℝ≥0∞)⁻¹ := by
    rintro ⟨b, k⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    have hb : P₁ {b} = (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_bool]
      norm_num
    have hk : P₂ {k} = (4 : ℝ≥0∞)⁻¹ := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_fin]
      norm_num
    rw [hb, hk, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hHG : shannonEntropyRVReal id P = 3 * Real.log 2 := by
    rw [shannonEntropyRVReal_def, Measure.map_id,
      (shannonEntropyReal_eq_log_card_iff P).2 hP_sing,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [show ((2 * 4 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hHG_pos : 0 < shannonEntropyRVReal id P := by
    rw [hHG]
    positivity
  have hmap_fst : P.map (Prod.fst : Bool × Fin 4 → Bool) = P₁ := by
    simp [P, Measure.map_fst_prod]
  have hHfst : shannonEntropyRVReal (Prod.fst : Bool × Fin 4 → Bool) P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, hmap_fst,
      (shannonEntropyReal_eq_log_card_iff P₁).2 fun b ↦ ?_, Fintype.card_bool]
    · norm_num
    · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply]
  have hMI_fst_id : (mutualInfoRV (Prod.fst : Bool × Fin 4 → Bool) id P).toReal = Real.log 2 := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_fst.aemeasurable aemeasurable_id]
    have h0 : condEntropyRVReal (Prod.fst : Bool × Fin 4 → Bool) id P = 0 := by
      change condEntropyRVReal (Prod.fst ∘ id) id P = 0
      exact condEntropyRVReal_comp_self measurable_fst aemeasurable_id
    rw [h0, sub_zero, hHfst]
  have hMI_id_fst : (mutualInfoRV id (Prod.fst : Bool × Fin 4 → Bool) P).toReal = Real.log 2 := by
    rw [mutualInfoRV_comm aemeasurable_id measurable_fst.aemeasurable]
    exact hMI_fst_id
  have hMI_fst_fst :
      (mutualInfoRV (Prod.fst : Bool × Fin 4 → Bool) (Prod.fst ∘ id) P).toReal = Real.log 2 := by
    rw [Function.comp_id,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_fst.aemeasurable
        measurable_fst.aemeasurable]
    have h0 : condEntropyRVReal (Prod.fst : Bool × Fin 4 → Bool) Prod.fst P = 0 := by
      change condEntropyRVReal (id ∘ Prod.fst) Prod.fst P = 0
      exact condEntropyRVReal_comp_self measurable_id measurable_fst.aemeasurable
    rw [h0, sub_zero, hHfst]
  refine ⟨P, hP, hHG_pos, by rw [hMI_fst_id]; exact hlog2, ?_, ?_, ?_⟩
  · rw [selfSufficiency_def, ite_eq_right (fun h0 ↦ absurd h0 hHG_pos.ne')]
    change (mutualInfoRV id (Prod.fst : Bool × Fin 4 → Bool) P).toReal /
      shannonEntropyRVReal id P = (3 : ℝ)⁻¹
    rw [hMI_id_fst, hHG]
    field_simp [hlog2.ne']
  · rw [queryRelevance_def, ite_eq_right (fun h0 ↦ absurd h0 hHG_pos.ne'), hMI_fst_id, hHG]
    field_simp [hlog2.ne']
  · rw [querySelfSufficiency_def,
      ite_eq_right (fun h0 ↦ absurd h0 (by rw [hMI_fst_id]; exact hlog2.ne')),
      hMI_fst_fst, hMI_fst_id, div_self hlog2.ne']

/-- Non-degenerate parameterized `PMF` witness for `modelSelfSufficiencyProxy`: on `Fin 4` with
uniform prior $P_\theta(G_j) = 1/4$, an informative summary ($\theta = \mathrm{true}$,
$P_\theta(G_j \mid \rho(G_j)) = 1/2$) gives $\mathrm{SS}_\theta \in [0, 1]$, while a hallucinating
summary ($\theta = \mathrm{false}$, $P_\theta(G_j \mid \rho(G_j)) = 1/8$) gives
$\mathrm{SS}_\theta < 0$. -/
theorem exists_modelSelfSufficiencyProxy_valid_and_hallucination :
    ∃ (pMarg : Bool → PMF (Fin 4)) (pCond : Bool → Fin 2 → PMF (Fin 4))
      (ρ : Fin 4 → Fin 2) (g : Fin 4),
      modelSelfSufficiencyProxy pMarg pCond true ρ g ∈ Set.Icc (0 : ℝ) 1 ∧
      modelSelfSufficiencyProxy pMarg pCond false ρ g < 0 := by
  let pMarg : Bool → PMF (Fin 4) := fun _ ↦ PMF.uniformFintype (Fin 4)
  let pGood : PMF (Fin 4) := PMF.ofFintype (fun i : Fin 4 ↦ if i.val < 2 then (2 : ℝ≥0∞)⁻¹ else 0)
    (by simp [Fin.sum_univ_four, ENNReal.inv_two_add_inv_two])
  let pBad : PMF (Fin 4) := PMF.ofFintype
    (fun i : Fin 4 ↦ if i.val = 0 then (8 : ℝ≥0∞)⁻¹ else if i.val = 1 then 7 * (8 : ℝ≥0∞)⁻¹ else 0)
    (by
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl]
      norm_num
      rw [← one_add_mul (7 : ℝ≥0∞), show (1 : ℝ≥0∞) + 7 = 8 by norm_num]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let pCond : Bool → Fin 2 → PMF (Fin 4) := fun θ _ ↦ if θ then pGood else pBad
  let ρ : Fin 4 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  have hm : (pMarg true 0).toReal = (4 : ℝ)⁻¹ := by
    simp [pMarg, PMF.uniformFintype_apply, Fintype.card_fin]
  have hm_false : (pMarg false 0).toReal = (4 : ℝ)⁻¹ := hm
  have hc_good : (pCond true (ρ 0) 0).toReal = (2 : ℝ)⁻¹ := by
    simp [pCond, pGood]
  have hc_bad : (pCond false (ρ 0) 0).toReal = (8 : ℝ)⁻¹ := by
    simp [pCond, pBad]
  refine ⟨pMarg, pCond, ρ, 0, ?_, ?_⟩
  · exact modelSelfSufficiencyProxy_mem_Icc pMarg pCond
      (by rw [hm]; norm_num) (by rw [hm]; norm_num) (by rw [hm, hc_good]; norm_num)
  · exact modelSelfSufficiencyProxy_neg_of_hallucination pMarg pCond
      (by rw [hc_bad]; norm_num) (by rw [hc_bad, hm_false]; norm_num) (by rw [hm_false]; norm_num)

end ConcreteSelfSufficiencyWitnesses

end Papers.arxiv_2603_21564
