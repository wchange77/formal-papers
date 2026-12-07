module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.Defs
public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Population Oracle for Risk-Controlled Post-Processing

This module formalizes the population threshold lemma and the population-level optimal
post-processing policy theorem from Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban,
*"Risk-Controlled Post-Processing of Decision Policies"* (`arXiv:2605.06479v1`), proved under
standard Lean axioms:

- **Threshold lemma for the population oracle** (Appendix C.8):
  `Papers.«arxiv-2605.06479».oracleRiskCumul_eq_integral_le`,
  `Papers.«arxiv-2605.06479».oracleRiskCumul_eq_setIntegral_map`,
  `Papers.«arxiv-2605.06479».oracleRiskCumul_zero`, `Papers.«arxiv-2605.06479».oracleRiskCumul_one`,
  `Papers.«arxiv-2605.06479».oracleRiskCumul_mono`,
  `Papers.«arxiv-2605.06479».tendsto_oracleRiskCumul_nhdsWithin_Ici`,
  `Papers.«arxiv-2605.06479».tendsto_oracleRiskCumul_nhdsWithin_Iio`,
  `Papers.«arxiv-2605.06479».oracleThreshold_spec`,
  `Papers.«arxiv-2605.06479».oracleThreshold_spec_oracleScore`.
- **Two-action reduction and Lagrangian bound** (Appendix D.1):
  `Papers.«arxiv-2605.06479».twoActionPolicy`,
  `Papers.«arxiv-2605.06479».agreementProb_twoActionPolicy`,
  `Papers.«arxiv-2605.06479».violationRisk_twoActionPolicy`,
  `Papers.«arxiv-2605.06479».exists_measurableSet_of_isFeasiblePolicy`,
  `Papers.«arxiv-2605.06479».set_lagrangian_bound`.
- **Population-level solution** (Section 3.2):
  `Papers.«arxiv-2605.06479».infeasible_of_lt_minCondRisk_integral`,
  `Papers.«arxiv-2605.06479».baseline_optimal_of_risk_le`,
  `Papers.«arxiv-2605.06479».zeroBudget_optimal`, `Papers.«arxiv-2605.06479».posBudget_optimal`,
  `Papers.«arxiv-2605.06479».populationOracle_solution`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06479v1`): Appendix C.8
and D.14 (`lem:tau-pop`) and Section 3.2 and Appendix D.1 (`thm:zero-one-pop`).
-/

@[expose] public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology

section PopulationThreshold

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

private theorem integrable_score_map (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳)
    {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ) (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable Δ (P.map X) := by
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  refine Integrable.of_bound hΔ.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (hΔ_bdd x).1]; exact (hΔ_bdd x).2

private theorem integrable_ite_pred (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {r | p r}) :
    Integrable (fun ω ↦ if p (Δ (X ω)) then Δ (X ω) else 0) P := by
  refine Integrable.of_bound
    (Measurable.ite ((hΔ.comp hX) hp) (hΔ.comp hX) measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (hΔ_bdd (X ω)).1]; exact (hΔ_bdd (X ω)).2
  · simp

/-- Integral representation of `oracleRiskCumul`:
$F(t) = \mathbb{E}[\Delta(X)\mathbf{1}\{\Delta(X) \le t\}]$. -/
theorem oracleRiskCumul_eq_integral_le (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    oracleRiskCumul P X Δ t = ∫ ω, (if Δ (X ω) ≤ t then Δ (X ω) else 0) ∂P := by
  have hlt_int := integrable_ite_pred P hX hΔ hΔ_bdd measurableSet_Iio (p := (· < t))
  have heq_set : MeasurableSet {ω | Δ (X ω) = t} := (hΔ.comp hX) (measurableSet_singleton t)
  have heq_fn : (fun ω ↦ if Δ (X ω) = t then t else 0) =
      {ω | Δ (X ω) = t}.indicator (fun _ ↦ t) := by ext ω; simp [Set.indicator]
  have hterm2 : t * P.real {ω | Δ (X ω) = t} = ∫ ω, (if Δ (X ω) = t then t else 0) ∂P := by
    rw [heq_fn, integral_indicator heq_set, setIntegral_const, smul_eq_mul, mul_comm]
  have hsum : (fun ω ↦ (if Δ (X ω) < t then Δ (X ω) else 0) + (if Δ (X ω) = t then t else 0)) =
      fun ω ↦ if Δ (X ω) ≤ t then Δ (X ω) else 0 := by
    ext ω; rcases lt_trichotomy (Δ (X ω)) t with hlt | heq | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · subst heq; simp
    · simp [not_lt.mpr hgt.le, not_le.mpr hgt, hgt.ne']
  rw [oracleRiskCumul_def, hterm2, ← integral_add hlt_int
    (by rw [heq_fn]; exact (integrable_const t).indicator heq_set), hsum]

/-- Pushforward set-integral form: $F(t) = \int_{\{\Delta \le t\}} \Delta \, d(P_X)$. -/
theorem oracleRiskCumul_eq_setIntegral_map (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    oracleRiskCumul P X Δ t = ∫ x in {x | Δ x ≤ t}, Δ x ∂(P.map X) := by
  have hS : MeasurableSet {x | Δ x ≤ t} := hΔ measurableSet_Iic
  rw [oracleRiskCumul_eq_integral_le P hX hΔ hΔ_bdd t,
    ← integral_map hX.aemeasurable (Measurable.ite hS hΔ measurable_const).aestronglyMeasurable,
    ← integral_indicator hS]
  congr 1

/-- At $t = 0$, the cumulative oracle excess risk vanishes: $F(0) = 0$. -/
theorem oracleRiskCumul_zero (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ) (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) :
    oracleRiskCumul P X Δ 0 = 0 := by
  rw [oracleRiskCumul_eq_integral_le P hX hΔ hΔ_bdd 0,
    (by ext ω; exact ite_eq_right_iff.mpr fun hle ↦ le_antisymm hle (hΔ_bdd (X ω)).1 :
      (fun ω ↦ if Δ (X ω) ≤ 0 then Δ (X ω) else 0) = fun _ ↦ (0 : ℝ)), integral_zero]

/-- At $t = 1$, the cumulative oracle excess risk equals $\mathbb{E}[\Delta(X)]$. -/
theorem oracleRiskCumul_one (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ) (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) :
    oracleRiskCumul P X Δ 1 = ∫ ω, Δ (X ω) ∂P := by
  rw [oracleRiskCumul_eq_integral_le P hX hΔ hΔ_bdd 1,
    (by ext ω; exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hΔ_bdd (X ω)).2 hnot :
      (fun ω ↦ if Δ (X ω) ≤ 1 then Δ (X ω) else 0) = fun ω ↦ Δ (X ω))]

/-- Monotonicity of `oracleRiskCumul`: $t_1 \le t_2 \implies F(t_1) \le F(t_2)$. -/
theorem oracleRiskCumul_mono (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ) (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (oracleRiskCumul P X Δ) := by
  intro t₁ t₂ ht
  rw [oracleRiskCumul_eq_integral_le P hX hΔ hΔ_bdd t₁,
    oracleRiskCumul_eq_integral_le P hX hΔ hΔ_bdd t₂]
  refine integral_mono (integrable_ite_pred P hX hΔ hΔ_bdd measurableSet_Iic)
    (integrable_ite_pred P hX hΔ hΔ_bdd measurableSet_Iic) fun ω ↦ ?_
  split_ifs with h1 h2 h2 <;>
    first | exact le_rfl | exact absurd (h1.trans ht) h2 | exact (hΔ_bdd (X ω)).1

private theorem tendsto_oracleRiskCumul_of_pw (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) {l : Filter ℝ} [l.IsCountablyGenerated] {f : Ω → ℝ}
    (hpw : ∀ ω, Tendsto (fun s ↦ if Δ (X ω) ≤ s then Δ (X ω) else 0) l (𝓝 (f ω))) :
    Tendsto (oracleRiskCumul P X Δ) l (𝓝 (∫ ω, f ω ∂P)) := by
  rw [show oracleRiskCumul P X Δ = fun s ↦ ∫ ω, (if Δ (X ω) ≤ s then Δ (X ω) else 0) ∂P from
    funext (oracleRiskCumul_eq_integral_le P hX hΔ hΔ_bdd)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦
      (integrable_ite_pred P hX hΔ hΔ_bdd measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun ω ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (hΔ_bdd (X ω)).1]; exact (hΔ_bdd (X ω)).2
      · simp)
    (integrable_const 1) (Eventually.of_forall hpw)

/-- Right-continuity of `oracleRiskCumul` on $\mathbb{R}$. -/
theorem tendsto_oracleRiskCumul_nhdsWithin_Ici (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Tendsto (oracleRiskCumul P X Δ) (𝓝[≥] t) (𝓝 (oracleRiskCumul P X Δ t)) := by
  rw [oracleRiskCumul_eq_integral_le P hX hΔ hΔ_bdd t]
  refine tendsto_oracleRiskCumul_of_pw P hX hΔ hΔ_bdd fun ω ↦ tendsto_const_nhds.congr' ?_
  by_cases hle : Δ (X ω) ≤ t
  · filter_upwards [self_mem_nhdsWithin] with s hs; simp [hle, hle.trans hs]
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hle))] with s hs
    simp [hle, not_le.mpr hs]

/-- Left-limit of `oracleRiskCumul` at $t \in \mathbb{R}$:
$\lim_{s \uparrow t} F(s) = \mathbb{E}[\Delta(X)\mathbf{1}\{\Delta(X) < t\}]$. -/
theorem tendsto_oracleRiskCumul_nhdsWithin_Iio (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Tendsto (oracleRiskCumul P X Δ) (𝓝[<] t)
      (𝓝 (∫ ω, (if Δ (X ω) < t then Δ (X ω) else 0) ∂P)) := by
  refine tendsto_oracleRiskCumul_of_pw P hX hΔ hΔ_bdd fun ω ↦ tendsto_const_nhds.congr' ?_
  by_cases hlt : Δ (X ω) < t
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with s hs; simp [hlt, hs.le]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp [hlt, not_le.mpr (lt_of_lt_of_le hs (not_lt.mp hlt))]

/-- Nonemptiness of $\{t \in [0, 1] : F(t) \ge B\}$ when $B < \mathbb{E}[\Delta(X)]$. -/
theorem oracleThreshold_nonempty (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) {B : ℝ} (hBlt : B < ∫ ω, Δ (X ω) ∂P) :
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ B ≤ oracleRiskCumul P X Δ t}.Nonempty :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, (oracleRiskCumul_one P hX hΔ hΔ_bdd).symm ▸ hBlt.le⟩

/-- Well-definedness: $\tau \in [0, 1]$ whenever $B < \mathbb{E}[\Delta(X)]$. -/
theorem oracleThreshold_mem_Icc (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) {B : ℝ} (hBlt : B < ∫ ω, Δ (X ω) ∂P) :
    oracleThreshold P X Δ B ∈ Set.Icc (0 : ℝ) 1 := by
  have hne := oracleThreshold_nonempty P hX hΔ hΔ_bdd hBlt
  rw [oracleThreshold_def]
  exact ⟨le_csInf hne fun _ ht ↦ ht.1.1, csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩
    ⟨⟨zero_le_one, le_rfl⟩, (oracleRiskCumul_one P hX hΔ hΔ_bdd).symm ▸ hBlt.le⟩⟩

/-- Right-continuity yields $B \le F(\tau)$ at $\tau = \inf\{t \in [0, 1] : F(t) \ge B\}$. -/
theorem le_oracleRiskCumul_oracleThreshold (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) {B : ℝ} (hBlt : B < ∫ ω, Δ (X ω) ∂P) :
    B ≤ oracleRiskCumul P X Δ (oracleThreshold P X Δ B) := by
  refine ge_of_tendsto ((tendsto_oracleRiskCumul_nhdsWithin_Ici P hX hΔ hΔ_bdd
    (oracleThreshold P X Δ B)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hlt : sInf {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ B ≤ oracleRiskCumul P X Δ t} < u := by
    rwa [← oracleThreshold_def]
  obtain ⟨t, htS, htu⟩ := exists_lt_of_csInf_lt (oracleThreshold_nonempty P hX hΔ hΔ_bdd hBlt) hlt
  exact htS.2.trans (oracleRiskCumul_mono P hX hΔ hΔ_bdd htu.le)

/-- Characterization of $\tau = 0$: $B = 0 \iff \tau = 0$. -/
theorem oracleThreshold_eq_zero_iff (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ)
    (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hBlt : B < ∫ ω, Δ (X ω) ∂P) :
    B = 0 ↔ oracleThreshold P X Δ B = 0 := by
  have hτ_mem := oracleThreshold_mem_Icc P hX hΔ hΔ_bdd hBlt
  constructor
  · intro rfl
    rw [oracleThreshold_def] at hτ_mem ⊢
    exact le_antisymm (csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩
      ⟨⟨le_rfl, zero_le_one⟩, (oracleRiskCumul_zero P hX hΔ hΔ_bdd).ge⟩) hτ_mem.1
  · intro hτ0
    have hBle := le_oracleRiskCumul_oracleThreshold P hX hΔ hΔ_bdd hBlt
    rw [hτ0, oracleRiskCumul_zero P hX hΔ hΔ_bdd] at hBle
    exact le_antisymm hBle hB0

/-- Threshold lemma (`lem:tau-pop`): for $0 \le B < \mathbb{E}[\Delta(X)]$, $\tau \in [0, 1]$
is well-defined, $B = 0 \iff \tau = 0$, and for $B > 0$ we have $\tau \in (0, 1]$ with
$\mathbb{E}[\Delta(X)\mathbf{1}\{\Delta(X) < \tau\}] \le B \le F(\tau)$. -/
theorem oracleThreshold_spec (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ) (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hBlt : B < ∫ ω, Δ (X ω) ∂P) :
    let τ := oracleThreshold P X Δ B
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ B ≤ oracleRiskCumul P X Δ t}.Nonempty ∧
    τ ∈ Set.Icc (0 : ℝ) 1 ∧ (B = 0 ↔ τ = 0) ∧
    (0 < B → τ ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∫ ω, (if Δ (X ω) < τ then Δ (X ω) else 0) ∂P) ≤ B ∧
      B ≤ oracleRiskCumul P X Δ τ) := by
  intro τ
  have hIcc := oracleThreshold_mem_Icc P hX hΔ hΔ_bdd hBlt
  have hiff := oracleThreshold_eq_zero_iff P hX hΔ hΔ_bdd hB0 hBlt
  have hBle := le_oracleRiskCumul_oracleThreshold P hX hΔ hΔ_bdd hBlt
  refine ⟨oracleThreshold_nonempty P hX hΔ hΔ_bdd hBlt, hIcc, hiff, fun hBpos ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_of_le_of_ne hIcc.1 (Ne.symm (mt hiff.mpr hBpos.ne'))
  have hlt_B : ∀ᶠ s in 𝓝[<] τ, oracleRiskCumul P X Δ s < B := by
    filter_upwards [Ioo_mem_nhdsLT hτ_pos] with s hs
    refine lt_of_not_ge fun hge ↦ not_le.mpr hs.2 ?_
    change oracleThreshold P X Δ B ≤ s; rw [oracleThreshold_def]
    exact csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩ ⟨⟨hs.1.le, hs.2.le.trans hIcc.2⟩, hge⟩
  exact ⟨⟨hτ_pos, hIcc.2⟩,
    le_of_tendsto (tendsto_oracleRiskCumul_nhdsWithin_Iio P hX hΔ hΔ_bdd τ)
      (hlt_B.mono fun _ h ↦ h.le), hBle⟩

/-- Specialization of `oracleThreshold_spec` to the oracle score $\Delta = \mathrm{oracleScore}$. -/
theorem oracleThreshold_spec_oracleScore {𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) (Y : Ω → 𝒴) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) {B : ℝ} (hB0 : 0 ≤ B)
    (hBlt : B < ∫ ω, oracleScore P X Y ℓ c π₀ (X ω) ∂P) :
    let Δ := oracleScore P X Y ℓ c π₀
    let τ := oracleThreshold P X Δ B
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ B ≤ oracleRiskCumul P X Δ t}.Nonempty ∧
    τ ∈ Set.Icc (0 : ℝ) 1 ∧ (B = 0 ↔ τ = 0) ∧
    (0 < B → τ ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∫ ω, (if Δ (X ω) < τ then Δ (X ω) else 0) ∂P) ≤ B ∧
      B ≤ oracleRiskCumul P X Δ τ) :=
  oracleThreshold_spec P hX (measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀)
    (fun x ↦ ⟨oracleScore_nonneg P X Y ℓ c π₀ x, oracleScore_le_one P X Y ℓ c π₀ x⟩)
    hB0 hBlt

end PopulationThreshold

section TwoActionReduction

/-- Two-action policy $\pi_S(x)$ choosing the baseline action $\pi_0(x)$ for $x \in S$
and the tie-broken oracle fallback $\pi_*(x)$ for $x \notin S$. -/
def twoActionPolicy {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (S : Set 𝒳) (x : 𝒳) : 𝒜 :=
  @ite 𝒜 (x ∈ S) (Classical.propDecidable _) (π₀ x) (oracleFallback P X Y ℓ c π₀ x)

theorem twoActionPolicy_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (S : Set 𝒳) (x : 𝒳) :
    twoActionPolicy P X Y ℓ c π₀ S x =
      @ite 𝒜 (x ∈ S) (Classical.propDecidable _) (π₀ x) (oracleFallback P X Y ℓ c π₀ x) := rfl

theorem twoActionPolicy_of_mem {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c : ℝ) (π₀ : 𝒳 → 𝒜) {S : Set 𝒳} {x : 𝒳} (hx : x ∈ S) :
    twoActionPolicy P X Y ℓ c π₀ S x = π₀ x := by
  classical
  rw [twoActionPolicy_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

theorem twoActionPolicy_of_notMem {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c : ℝ) (π₀ : 𝒳 → 𝒜) {S : Set 𝒳} {x : 𝒳} (hx : x ∉ S) :
    twoActionPolicy P X Y ℓ c π₀ S x = oracleFallback P X Y ℓ c π₀ x := by
  classical
  rw [twoActionPolicy_def]; exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hx

@[simp]
theorem twoActionPolicy_eq_baseline_iff {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (S : Set 𝒳) (x : 𝒳) :
    twoActionPolicy P X Y ℓ c π₀ S x = π₀ x ↔ x ∈ S ∨ oracleScore P X Y ℓ c π₀ x = 0 := by
  by_cases hx : x ∈ S
  · simp [twoActionPolicy_of_mem P X Y ℓ c π₀ hx, hx]
  · simp [twoActionPolicy_of_notMem P X Y ℓ c π₀ hx, hx]

theorem measurable_twoActionPolicy {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) {S : Set 𝒳} (hS : MeasurableSet S) :
    Measurable (twoActionPolicy P X Y ℓ c π₀ S) :=
  Measurable.ite hS hπ₀ (measurable_oracleFallback P X Y ℓ hℓ c π₀ hπ₀)

private theorem integrable_minCondRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳)
    (Y : Ω → 𝒴) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) :
    Integrable (minCondRisk P X Y ℓ c) (P.map X) := by
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  refine Integrable.of_bound
    (measurable_minCondRisk P X Y ℓ hℓ c).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (minCondRisk_nonneg P X Y ℓ c x)]
  exact (minCondRisk_le P X Y ℓ c (Classical.arbitrary 𝒜) x).trans
    (condViolationRisk_le_one P X Y ℓ c _ x)

private theorem integrable_baselineRisk_policy {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) {π : 𝒳 → 𝒜} (hπ : Measurable π) :
    Integrable (baselineRisk P X Y ℓ c π) (P.map X) := by
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  refine Integrable.of_bound (measurable_baselineRisk P X Y ℓ hℓ c π hπ).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (baselineRisk_nonneg P X Y ℓ c π x)]
  exact baselineRisk_le_one P X Y ℓ c π x

/-- Agreement probability of a two-action policy $\pi_S$:
$\mathbb{P}(\pi_S(X) = \pi_0(X)) = P_X(S \cup \{\Delta = 0\})$. -/
theorem agreementProb_twoActionPolicy {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) {S : Set 𝒳} (hS : MeasurableSet S) :
    agreementProb P X π₀ (twoActionPolicy P X Y ℓ c π₀ S) =
      (P.map X).real (S ∪ {x | oracleScore P X Y ℓ c π₀ x = 0}) := by
  have hΔ0 : MeasurableSet {x | oracleScore P X Y ℓ c π₀ x = 0} :=
    (measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀) (measurableSet_singleton 0)
  have hset : {ω | twoActionPolicy P X Y ℓ c π₀ S (X ω) = π₀ (X ω)} =
      X ⁻¹' (S ∪ {x | oracleScore P X Y ℓ c π₀ x = 0}) := by
    ext ω; simp [Set.mem_preimage, Set.mem_union]
  rw [agreementProb_def, hset, Measure.real_def, ← Measure.map_apply hX (hS.union hΔ0),
    Measure.real_def]

/-- Violation risk of a two-action policy $\pi_S$:
$\mathbb{P}(\ell(\pi_S(X), Y) \ge c) = G_* + \int_S \Delta \, d(P_X)$. -/
theorem violationRisk_twoActionPolicy {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴}
    (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) {S : Set 𝒳} (hS : MeasurableSet S) :
    violationRisk P X Y ℓ c (twoActionPolicy P X Y ℓ c π₀ S) =
      (∫ x, minCondRisk P X Y ℓ c x ∂(P.map X)) +
        ∫ x in S, oracleScore P X Y ℓ c π₀ x ∂(P.map X) := by
  rw [violationRisk_eq_integral P hX hY ℓ hℓ c
    (measurable_twoActionPolicy P X Y ℓ hℓ c hπ₀ hS)]
  have hpt : (fun x ↦ condViolationRisk P X Y ℓ c (twoActionPolicy P X Y ℓ c π₀ S x) x) =
      fun x ↦ minCondRisk P X Y ℓ c x + S.indicator (oracleScore P X Y ℓ c π₀) x := by
    ext x; by_cases hx : x ∈ S
    · rw [twoActionPolicy_of_mem P X Y ℓ c π₀ hx, Set.indicator_of_mem hx,
        oracleScore_def, baselineRisk_def]; ring
    · rw [twoActionPolicy_of_notMem P X Y ℓ c π₀ hx, Set.indicator_of_notMem hx,
        condViolationRisk_oracleFallback, add_zero]
  have hΔ_int := integrable_score_map P X (measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀)
    fun x ↦ ⟨oracleScore_nonneg P X Y ℓ c π₀ x, oracleScore_le_one P X Y ℓ c π₀ x⟩
  rw [hpt, integral_add (integrable_minCondRisk P X Y ℓ hℓ c) (hΔ_int.indicator hS),
    integral_indicator hS]

private theorem measurableSet_policy_eq {𝒳 𝒜 : Type*} [MeasurableSpace 𝒳] [Finite 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] {π₁ π₂ : 𝒳 → 𝒜}
    (hπ₁ : Measurable π₁) (hπ₂ : Measurable π₂) : MeasurableSet {x | π₁ x = π₂ x} := by
  have heq : {x | π₁ x = π₂ x} = ⋃ a : 𝒜, (π₁ ⁻¹' {a} ∩ π₂ ⁻¹' {a}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨π₁ x, rfl, h.symm⟩, fun ⟨_, ha1, ha2⟩ ↦ ha1.trans ha2.symm⟩
  exact heq ▸ MeasurableSet.iUnion fun a ↦
    (hπ₁ (measurableSet_singleton a)).inter (hπ₂ (measurableSet_singleton a))

/-- Reduction of any measurable feasible policy $\pi$ to a measurable set
$S \supseteq \{\Delta = 0\}$ satisfying $\mathbb{P}(\pi(X) = \pi_0(X)) \le P_X(S)$ and
$\int_S \Delta \, dP_X \le \varepsilon - G_*$. -/
theorem exists_measurableSet_of_isFeasiblePolicy {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴}
    (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ)
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) {π : 𝒳 → 𝒜}
    (hfeas : IsFeasiblePolicy P X Y ℓ c ε π) :
    ∃ S : Set 𝒳, MeasurableSet S ∧ {x | oracleScore P X Y ℓ c π₀ x = 0} ⊆ S ∧
      agreementProb P X π₀ π ≤ (P.map X).real S ∧
      ∫ x in S, oracleScore P X Y ℓ c π₀ x ∂(P.map X) ≤
        ε - ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X) := by
  obtain ⟨hπ, hrisk⟩ := hfeas
  let S₀ : Set 𝒳 := {x | π x = π₀ x}
  have hS₀ := measurableSet_policy_eq hπ hπ₀
  have hΔ0 : MeasurableSet {x | oracleScore P X Y ℓ c π₀ x = 0} :=
    (measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀) (measurableSet_singleton 0)
  let S : Set 𝒳 := S₀ ∪ {x | oracleScore P X Y ℓ c π₀ x = 0}
  let πTilde := twoActionPolicy P X Y ℓ c π₀ S₀
  have hagree : agreementProb P X π₀ π ≤ (P.map X).real S := by
    have hsub : {ω | π (X ω) = π₀ (X ω)} ⊆ {ω | πTilde (X ω) = π₀ (X ω)} := fun ω hω ↦
      twoActionPolicy_of_mem P X Y ℓ c π₀ (show X ω ∈ S₀ from hω)
    calc agreementProb P X π₀ π = P.real {ω | π (X ω) = π₀ (X ω)} := agreementProb_def P X π₀ π
      _ ≤ P.real {ω | πTilde (X ω) = π₀ (X ω)} := measureReal_mono hsub
      _ = (P.map X).real S := by
        rw [← agreementProb_def, agreementProb_twoActionPolicy P hX Y ℓ hℓ c hπ₀ hS₀]
  have hrisk_tilde : violationRisk P X Y ℓ c πTilde ≤ violationRisk P X Y ℓ c π := by
    have hpi_tilde := measurable_twoActionPolicy P X Y ℓ hℓ c hπ₀ hS₀
    rw [violationRisk_eq_integral P hX hY ℓ hℓ c hpi_tilde,
      violationRisk_eq_integral P hX hY ℓ hℓ c hπ]
    refine integral_mono (integrable_baselineRisk_policy P X Y ℓ hℓ c hpi_tilde)
      (integrable_baselineRisk_policy P X Y ℓ hℓ c hπ) fun x ↦ ?_
    change condViolationRisk P X Y ℓ c (twoActionPolicy P X Y ℓ c π₀ S₀ x) x ≤
      condViolationRisk P X Y ℓ c (π x) x
    by_cases hx : x ∈ S₀
    · rw [twoActionPolicy_of_mem P X Y ℓ c π₀ hx, show π x = π₀ x from hx]
    · rw [twoActionPolicy_of_notMem P X Y ℓ c π₀ hx]
      exact condViolationRisk_oracleFallback_le P X Y ℓ c π₀ (π x) x
  have hind_eq : S₀.indicator (oracleScore P X Y ℓ c π₀) =
      S.indicator (oracleScore P X Y ℓ c π₀) := by
    ext x; by_cases hx : x ∈ S₀
    · simp [S, hx]
    · by_cases hΔ : oracleScore P X Y ℓ c π₀ x = 0 <;> simp [S, hx, hΔ]
  refine ⟨S, hS₀.union hΔ0, subset_union_right, hagree, ?_⟩
  rw [← integral_indicator (hS₀.union hΔ0), ← hind_eq, integral_indicator hS₀]
  have hvr := violationRisk_twoActionPolicy P hX hY ℓ hℓ c hπ₀ hS₀
  change violationRisk P X Y ℓ c πTilde = _ at hvr
  linarith [hrisk, hrisk_tilde, hvr]

/-- Universal Lagrangian upper bound: if $S$ is measurable with $\int_S \Delta \, d\mu \le B$,
then for every $\lambda \ge 0$, $\mu(S) \le \int (1 - \lambda \Delta)_+ \, d\mu + \lambda B$. -/
theorem set_lagrangian_bound {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ) (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1)
    {S : Set 𝒳} (hS : MeasurableSet S) {B : ℝ} (hB : ∫ x in S, Δ x ∂μ ≤ B)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real S ≤ (∫ x, posPart (1 - lam * Δ x) ∂μ) + lam * B := by
  have hΔ_int : Integrable Δ μ := by
    refine Integrable.of_bound hΔ.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hΔ_bdd x).1]; exact (hΔ_bdd x).2
  have hpos_int : Integrable (fun x ↦ posPart (1 - lam * Δ x)) μ := by
    refine Integrable.of_bound (measurable_const.max
      (measurable_const.sub (measurable_const.mul hΔ))).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    have h1 : posPart (1 - lam * Δ x) ≤ 1 := by
      rw [posPart_def, max_le_iff]; exact ⟨zero_le_one, by linarith [mul_nonneg hlam (hΔ_bdd x).1]⟩
    rw [Real.norm_of_nonneg (posPart_nonneg _)]; exact h1
  have hlin_int : Integrable (fun x ↦ 1 - lam * Δ x) μ :=
    (integrable_const 1).sub (hΔ_int.const_mul lam)
  have hdecomp : μ.real S = (∫ x in S, (1 - lam * Δ x) ∂μ) + lam * ∫ x in S, Δ x ∂μ := by
    rw [← mul_one (μ.real S), ← smul_eq_mul, ← setIntegral_const, ← integral_const_mul,
      ← integral_add hlin_int.integrableOn (hΔ_int.const_mul lam).integrableOn]
    exact setIntegral_congr_fun hS fun _ _ ↦ by ring
  have hstep1 := setIntegral_mono_on hlin_int.integrableOn hpos_int.integrableOn hS
    fun x _ ↦ le_posPart (1 - lam * Δ x)
  have hstep2 := setIntegral_le_integral (s := S) hpos_int
    (Eventually.of_forall fun _ ↦ posPart_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hB hlam]

end TwoActionReduction

section PopulationOracleCases

private theorem populationOptimalValue_eq_of_max {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → 𝒴) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) (π₀ πStar : 𝒳 → 𝒜)
    (hfeas : IsFeasiblePolicy P X Y ℓ c ε πStar) (hmax : ∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
      agreementProb P X π₀ π ≤ agreementProb P X π₀ πStar) :
    populationOptimalValue P X Y ℓ c ε π₀ = agreementProb P X π₀ πStar := by
  rw [populationOptimalValue_def]
  exact le_antisymm
    (csSup_le ⟨agreementProb P X π₀ πStar, ⟨πStar, hfeas, rfl⟩⟩ fun _ ⟨π, hπ, heq⟩ ↦
      heq ▸ hmax π hπ)
    (le_csSup ⟨agreementProb P X π₀ πStar, by rintro _ ⟨π, hπ, rfl⟩; exact hmax π hπ⟩
      ⟨πStar, hfeas, rfl⟩)

private theorem score_integral_eq_sub {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒴) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) :
    (∫ ω, oracleScore P X Y ℓ c π₀ (X ω) ∂P) =
      (∫ x, baselineRisk P X Y ℓ c π₀ x ∂(P.map X)) -
        ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X) := by
  rw [← integral_map hX.aemeasurable
    (measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀).aestronglyMeasurable]
  have hsub : oracleScore P X Y ℓ c π₀ =
      fun x ↦ baselineRisk P X Y ℓ c π₀ x - minCondRisk P X Y ℓ c x := by
    ext x; exact oracleScore_def P X Y ℓ c π₀ x
  rw [hsub, integral_sub (integrable_baselineRisk_policy P X Y ℓ hℓ c hπ₀)
    (integrable_minCondRisk P X Y ℓ hℓ c)]

private theorem posBudget_dual_eval {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Δ : 𝒳 → ℝ}
    (hΔ : Measurable Δ) (hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1) {τ B : ℝ} (hτ_pos : 0 < τ) :
    let Ilt := ∫ ω, (if Δ (X ω) < τ then Δ (X ω) else 0) ∂P
    (∫ x, posPart (1 - (1 / τ) * Δ x) ∂(P.map X)) + (1 / τ) * B =
      P.real {ω | Δ (X ω) < τ} + (B - Ilt) / τ := by
  intro Ilt
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have hΔ_int := integrable_score_map P X hΔ hΔ_bdd
  let Slt : Set 𝒳 := {x | Δ x < τ}
  have hSlt : MeasurableSet Slt := hΔ measurableSet_Iio
  have hpt : (fun x ↦ posPart (1 - (1 / τ) * Δ x)) =
      fun x ↦ Slt.indicator (fun _ ↦ (1 : ℝ)) x - (1 / τ) * Slt.indicator Δ x := by
    ext x; by_cases hx : x ∈ Slt
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, posPart_def, max_eq_right
        (by rw [sub_nonneg, one_div, inv_mul_le_one₀ hτ_pos]; exact (hx : Δ x < τ).le)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, sub_zero,
        posPart_eq_zero_iff]
      rw [sub_nonpos, one_div, le_inv_mul_iff₀ hτ_pos, mul_one]; exact not_lt.mp hx
  have h1_eq : (∫ x, Slt.indicator (fun _ ↦ (1 : ℝ)) x ∂(P.map X)) =
      P.real {ω | Δ (X ω) < τ} := by
    rw [integral_indicator hSlt, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Measure.map_apply hX hSlt, Measure.real_def]; rfl
  have h2_eq : (∫ x, Slt.indicator Δ x ∂(P.map X)) = Ilt :=
    integral_map hX.aemeasurable (hΔ.indicator hSlt).aestronglyMeasurable
  rw [hpt, integral_sub ((integrable_const (1 : ℝ)).indicator hSlt)
    ((hΔ_int.indicator hSlt).const_mul (1 / τ)), integral_const_mul, h1_eq, h2_eq]
  ring

/-- **Infeasible case** of `thm:zero-one-pop`: if $\varepsilon < G_*$, no measurable policy
is feasible. -/
theorem infeasible_of_lt_minCondRisk_integral {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴}
    (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ)
    (hinf : ε < ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X)) :
    ∀ π : 𝒳 → 𝒜, ¬ IsFeasiblePolicy P X Y ℓ c ε π := by
  intro π ⟨hπ, hrisk⟩
  have hge : ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X) ≤ violationRisk P X Y ℓ c π := by
    rw [violationRisk_eq_integral P hX hY ℓ hℓ c hπ]
    exact integral_mono (integrable_minCondRisk P X Y ℓ hℓ c)
      (integrable_baselineRisk_policy P X Y ℓ hℓ c hπ) fun x ↦ minCondRisk_le P X Y ℓ c (π x) x
  linarith

/-- **Baseline-optimal case** of `thm:zero-one-pop`: if $G_0 \le \varepsilon$, the baseline
policy $\pi_0$ is feasible and achieves agreement $1$. -/
theorem baseline_optimal_of_risk_le {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴}
    (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ)
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀)
    (hG0 : ∫ x, baselineRisk P X Y ℓ c π₀ x ∂(P.map X) ≤ ε) :
    IsFeasiblePolicy P X Y ℓ c ε π₀ ∧ agreementProb P X π₀ π₀ = 1 ∧
      (∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
        agreementProb P X π₀ π ≤ agreementProb P X π₀ π₀) ∧
      populationOptimalValue P X Y ℓ c ε π₀ = 1 := by
  have hfeas : IsFeasiblePolicy P X Y ℓ c ε π₀ :=
    ⟨hπ₀, (violationRisk_eq_integral P hX hY ℓ hℓ c hπ₀).symm ▸ hG0⟩
  have hagree : agreementProb P X π₀ π₀ = 1 := by
    rw [agreementProb_def]; simp [Measure.real_def, measure_univ]
  have hmax : ∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
      agreementProb P X π₀ π ≤ agreementProb P X π₀ π₀ := fun _ _ ↦ by
    rw [hagree, agreementProb_def]; exact measureReal_le_one
  exact ⟨hfeas, hagree, hmax,
    (populationOptimalValue_eq_of_max P X Y ℓ c ε π₀ π₀ hfeas hmax).trans hagree⟩

/-- **Zero-budget non-trivial case** of `thm:zero-one-pop`: when $\varepsilon = G_* < G_0$,
switching off $\{\Delta = 0\}$ is optimal with tight risk $\varepsilon$ and agreement
$\mathbb{P}(\Delta(X) = 0)$. -/
theorem zeroBudget_optimal {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ)
    (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀)
    (hε_eq : ε = ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X)) :
    let Δ := oracleScore P X Y ℓ c π₀
    let πStar := fun x ↦ if Δ x = 0 then π₀ x else oracleFallback P X Y ℓ c π₀ x
    IsFeasiblePolicy P X Y ℓ c ε πStar ∧ violationRisk P X Y ℓ c πStar = ε ∧
      agreementProb P X π₀ πStar = P.real {ω | Δ (X ω) = 0} ∧
      (∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
        agreementProb P X π₀ π ≤ agreementProb P X π₀ πStar) ∧
      populationOptimalValue P X Y ℓ c ε π₀ = agreementProb P X π₀ πStar := by
  intro Δ πStar
  let S₀ : Set 𝒳 := {x | Δ x = 0}
  have hΔ := measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀
  have hS₀ : MeasurableSet S₀ := hΔ (measurableSet_singleton 0)
  have hπ_eq : πStar = twoActionPolicy P X Y ℓ c π₀ S₀ := by
    ext x; by_cases hx : Δ x = 0
    · simp [πStar, hx, twoActionPolicy_of_mem P X Y ℓ c π₀ (show x ∈ S₀ from hx)]
    · simp [πStar, hx, twoActionPolicy_of_notMem P X Y ℓ c π₀ (show x ∉ S₀ from hx)]
  have hrisk_eq : violationRisk P X Y ℓ c πStar = ε := by
    rw [hπ_eq, violationRisk_twoActionPolicy P hX hY ℓ hℓ c hπ₀ hS₀]
    have hz : (∫ x in S₀, Δ x ∂(P.map X)) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun _ h ↦ h
    change (∫ x, minCondRisk P X Y ℓ c x ∂(P.map X)) + (∫ x in S₀, Δ x ∂(P.map X)) = ε
    rw [hz, add_zero, hε_eq]
  have hfeas : IsFeasiblePolicy P X Y ℓ c ε πStar :=
    ⟨hπ_eq ▸ measurable_twoActionPolicy P X Y ℓ hℓ c hπ₀ hS₀, hrisk_eq.le⟩
  have hagree : agreementProb P X π₀ πStar = P.real {ω | Δ (X ω) = 0} := by
    rw [hπ_eq, agreementProb_twoActionPolicy P hX Y ℓ hℓ c hπ₀ hS₀, union_self,
      Measure.real_def, Measure.map_apply hX hS₀, Measure.real_def]; rfl
  have hmax : ∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
      agreementProb P X π₀ π ≤ agreementProb P X π₀ πStar := by
    intro π hπ
    obtain ⟨S, hS, _, hSagree, hSrisk⟩ :=
      exists_measurableSet_of_isFeasiblePolicy P hX hY ℓ hℓ c ε hπ₀ hπ
    have hS_le : ∫ x in S, Δ x ∂(P.map X) ≤ 0 := by
      change ∫ x in S, Δ x ∂(P.map X) ≤ ε - ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X) at hSrisk
      linarith [hε_eq]
    have hΔ_int := integrable_score_map P X hΔ
      fun x ↦ ⟨oracleScore_nonneg P X Y ℓ c π₀ x, oracleScore_le_one P X Y ℓ c π₀ x⟩
    have hS_zero : (∫ x in S, Δ x ∂(P.map X)) = 0 :=
      le_antisymm hS_le (setIntegral_nonneg hS fun x _ ↦ oracleScore_nonneg P X Y ℓ c π₀ x)
    have hind_zero : S.indicator Δ =ᵐ[P.map X] 0 := by
      rw [← integral_indicator hS] at hS_zero
      refine (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦
        Set.indicator_nonneg (fun _ _ ↦ oracleScore_nonneg P X Y ℓ c π₀ _) x)
        (hΔ_int.indicator hS)).mp hS_zero
    have hae_sub : ∀ᵐ x ∂(P.map X), x ∈ S → x ∈ S₀ := by
      filter_upwards [hind_zero] with x hx hmem
      have hx0 : S.indicator Δ x = 0 := hx; rwa [Set.indicator_of_mem hmem] at hx0
    have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
    have hμ_le : (P.map X).real S ≤ (P.map X).real S₀ := by
      rw [Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
    have hS₀_eq : (P.map X).real S₀ = P.real {ω | Δ (X ω) = 0} := by
      rw [Measure.real_def, Measure.map_apply hX hS₀, Measure.real_def]; rfl
    linarith [hSagree, hμ_le, hS₀_eq, hagree]
  exact ⟨hfeas, hrisk_eq, hagree, hmax,
    populationOptimalValue_eq_of_max P X Y ℓ c ε π₀ πStar hfeas hmax⟩

/-- **Positive-budget non-trivial case** of `thm:zero-one-pop`: when $G_* < \varepsilon < G_0$
and $P_X$ is atomless, Sierpiński's theorem yields a measurable boundary subset
$E \subseteq \{\Delta = \tau\}$ of mass $s$ such that switching off $\{\Delta < \tau\} \cup E$ is
optimal with tight risk $\varepsilon$ and agreement $\mathbb{P}(\Delta(X) < \tau) + s$. -/
theorem posBudget_optimal {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ)
    (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀)
    (hatom : IsAtomless (P.map X)) (hGstar : ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X) < ε)
    (hG0 : ε < ∫ x, baselineRisk P X Y ℓ c π₀ x ∂(P.map X)) :
    let Gstar := ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X)
    let B := ε - Gstar
    let Δ := oracleScore P X Y ℓ c π₀
    let τ := oracleThreshold P X Δ B
    let s := (B - ∫ ω, (if Δ (X ω) < τ then Δ (X ω) else 0) ∂P) / τ
    τ ∈ Set.Ioc (0 : ℝ) 1 ∧ s ∈ Set.Icc (0 : ℝ) (P.real {ω | Δ (X ω) = τ}) ∧
      ∃ E : Set 𝒳, MeasurableSet E ∧ E ⊆ {x | Δ x = τ} ∧ (P.map X).real E = s ∧
        let πStar := twoActionPolicy P X Y ℓ c π₀ ({x | Δ x < τ} ∪ E)
        IsFeasiblePolicy P X Y ℓ c ε πStar ∧ violationRisk P X Y ℓ c πStar = ε ∧
          agreementProb P X π₀ πStar = P.real {ω | Δ (X ω) < τ} + s ∧
          (∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
            agreementProb P X π₀ π ≤ agreementProb P X π₀ πStar) ∧
          populationOptimalValue P X Y ℓ c ε π₀ = agreementProb P X π₀ πStar := by
  intro Gstar B Δ τ s
  have hΔ := measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀
  have hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨oracleScore_nonneg P X Y ℓ c π₀ x, oracleScore_le_one P X Y ℓ c π₀ x⟩
  have hΔ_int := integrable_score_map P X hΔ hΔ_bdd
  have hB0 : 0 < B := sub_pos.mpr hGstar
  have hBlt : B < ∫ ω, Δ (X ω) ∂P := by
    rw [score_integral_eq_sub P hX Y ℓ hℓ c hπ₀]; exact sub_lt_sub_right hG0 Gstar
  obtain ⟨_, _, _, hτ_pos_bounds⟩ := oracleThreshold_spec P hX hΔ hΔ_bdd hB0.le hBlt
  obtain ⟨hτ_Ioc, hIlt_le, hBle_F⟩ := hτ_pos_bounds hB0
  have hτ_pos : 0 < τ := hτ_Ioc.1
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hIlt_le) hτ_pos.le
  have hs_le : s ≤ P.real {ω | Δ (X ω) = τ} := by
    rw [div_le_iff₀ hτ_pos, mul_comm, sub_le_iff_le_add']
    change B ≤ oracleRiskCumul P X Δ τ; exact hBle_F
  let A : Set 𝒳 := {x | Δ x = τ}
  have hA : MeasurableSet A := hΔ (measurableSet_singleton τ)
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have : IsAtomless (P.map X) := hatom
  have hA_eq : (P.map X).real A = P.real {ω | Δ (X ω) = τ} := by
    rw [Measure.real_def, Measure.map_apply hX hA, Measure.real_def]; rfl
  obtain ⟨E, hEm, hEsub, hEmeas_enn⟩ := IsAtomless.exists_subset_measure_eq (μ := P.map X) hA
    (calc ENNReal.ofReal s ≤ ENNReal.ofReal ((P.map X).real A) :=
          ENNReal.ofReal_le_ofReal (hA_eq.symm ▸ hs_le)
      _ = (P.map X) A := ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hEmeas : (P.map X).real E = s := by
    rw [Measure.real_def, hEmeas_enn, ENNReal.toReal_ofReal hs0]
  refine ⟨hτ_Ioc, ⟨hs0, hs_le⟩, E, hEm, hEsub, hEmeas, ?_⟩
  intro πStar
  let Slt : Set 𝒳 := {x | Δ x < τ}
  have hSlt : MeasurableSet Slt := hΔ measurableSet_Iio
  have hDisj : Disjoint Slt E := Set.disjoint_left.mpr fun x hxlt hxE ↦
    (hxlt : Δ x < τ).ne (hEsub hxE)
  have hSstar : MeasurableSet (Slt ∪ E) := hSlt.union hEm
  let Ilt := ∫ ω, (if Δ (X ω) < τ then Δ (X ω) else 0) ∂P
  have hIlt_map : (∫ x in Slt, Δ x ∂(P.map X)) = Ilt := by
    rw [← integral_indicator hSlt, integral_map hX.aemeasurable
      (hΔ.indicator hSlt).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [Slt, Set.indicator]; rfl)
  have hE_int : (∫ x in E, Δ x ∂(P.map X)) = τ * s := by
    rw [setIntegral_congr_fun hEm fun x hx ↦ hEsub hx, setIntegral_const, smul_eq_mul, hEmeas,
      mul_comm]
  have hτs : τ * s = B - Ilt := by
    change τ * ((B - Ilt) / τ) = B - Ilt; field_simp [hτ_pos.ne']
  have hrisk_eq : violationRisk P X Y ℓ c πStar = ε := by
    rw [violationRisk_twoActionPolicy P hX hY ℓ hℓ c hπ₀ hSstar,
      setIntegral_union hDisj hEm hΔ_int.integrableOn hΔ_int.integrableOn,
      hIlt_map, hE_int, hτs]
    change Gstar + (Ilt + (B - Ilt)) = ε; linarith [show B = ε - Gstar from rfl]
  have hfeas : IsFeasiblePolicy P X Y ℓ c ε πStar :=
    ⟨measurable_twoActionPolicy P X Y ℓ hℓ c hπ₀ hSstar, hrisk_eq.le⟩
  have hagree : agreementProb P X π₀ πStar = P.real {ω | Δ (X ω) < τ} + s := by
    rw [agreementProb_twoActionPolicy P hX Y ℓ hℓ c hπ₀ hSstar, Set.union_eq_left.mpr
      fun x hx ↦ Or.inl (by change Δ x < τ; rw [show Δ x = 0 from hx]; exact hτ_pos),
      measureReal_union hDisj hEm, hEmeas, Measure.real_def, Measure.map_apply hX hSlt,
      Measure.real_def]; rfl
  have hdual_eval := posBudget_dual_eval P hX hΔ hΔ_bdd hτ_pos (B := B)
  have hmax : ∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
      agreementProb P X π₀ π ≤ agreementProb P X π₀ πStar := by
    intro π hπ
    obtain ⟨S, hS, _, hSagree, hSrisk⟩ :=
      exists_measurableSet_of_isFeasiblePolicy P hX hY ℓ hℓ c ε hπ₀ hπ
    have hbound := set_lagrangian_bound (P.map X) hΔ hΔ_bdd hS hSrisk
      (one_div_nonneg.mpr hτ_pos.le)
    linarith [hSagree, hbound, hdual_eval, hagree]
  exact ⟨hfeas, hrisk_eq, hagree, hmax,
    populationOptimalValue_eq_of_max P X Y ℓ c ε π₀ πStar hfeas hmax⟩

/-- **Population-level solution** (`thm:zero-one-pop`): complete four-regime characterization
of the population chance-constrained post-processing problem when $P_X$ is atomless. -/
theorem populationOracle_solution {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ)
    (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀)
    (hatom : IsAtomless (P.map X)) :
    let Gstar := ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X)
    let G0 := ∫ x, baselineRisk P X Y ℓ c π₀ x ∂(P.map X)
    let B := ε - Gstar
    let Δ := oracleScore P X Y ℓ c π₀
    let τ := oracleThreshold P X Δ B
    let s := (B - ∫ ω, (if Δ (X ω) < τ then Δ (X ω) else 0) ∂P) / τ
    (ε < Gstar → ∀ π : 𝒳 → 𝒜, ¬ IsFeasiblePolicy P X Y ℓ c ε π) ∧
      (G0 ≤ ε →
        IsFeasiblePolicy P X Y ℓ c ε π₀ ∧ agreementProb P X π₀ π₀ = 1 ∧
          (∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
            agreementProb P X π₀ π ≤ agreementProb P X π₀ π₀) ∧
          populationOptimalValue P X Y ℓ c ε π₀ = 1) ∧
      (ε = Gstar → ε < G0 →
        let πStar := fun x ↦ if Δ x = 0 then π₀ x else oracleFallback P X Y ℓ c π₀ x
        IsFeasiblePolicy P X Y ℓ c ε πStar ∧ violationRisk P X Y ℓ c πStar = ε ∧
          agreementProb P X π₀ πStar = P.real {ω | Δ (X ω) = 0} ∧
          (∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
            agreementProb P X π₀ π ≤ agreementProb P X π₀ πStar) ∧
          populationOptimalValue P X Y ℓ c ε π₀ = agreementProb P X π₀ πStar) ∧
      (Gstar < ε → ε < G0 →
        τ ∈ Set.Ioc (0 : ℝ) 1 ∧ s ∈ Set.Icc (0 : ℝ) (P.real {ω | Δ (X ω) = τ}) ∧
          ∃ E : Set 𝒳, MeasurableSet E ∧ E ⊆ {x | Δ x = τ} ∧ (P.map X).real E = s ∧
            let πStar := twoActionPolicy P X Y ℓ c π₀ ({x | Δ x < τ} ∪ E)
            IsFeasiblePolicy P X Y ℓ c ε πStar ∧ violationRisk P X Y ℓ c πStar = ε ∧
              agreementProb P X π₀ πStar = P.real {ω | Δ (X ω) < τ} + s ∧
              (∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
                agreementProb P X π₀ π ≤ agreementProb P X π₀ πStar) ∧
              populationOptimalValue P X Y ℓ c ε π₀ = agreementProb P X π₀ πStar) :=
  ⟨fun hinf ↦ infeasible_of_lt_minCondRisk_integral P hX hY ℓ hℓ c ε hinf,
    fun hG0 ↦ baseline_optimal_of_risk_le P hX hY ℓ hℓ c ε hπ₀ hG0,
    fun heq _ ↦ zeroBudget_optimal P hX hY ℓ hℓ c ε hπ₀ heq,
    fun hGstar hG0 ↦ posBudget_optimal P hX hY ℓ hℓ c ε hπ₀ hatom hGstar hG0⟩

end PopulationOracleCases

end

end Papers.arxiv_2605_06479
