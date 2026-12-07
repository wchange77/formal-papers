module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.SafePolicyCRC
public import Papers.arxiv_2605_06479.RankStability
public import Papers.arxiv_2605_06479.LowSumBlocks
public import Papers.arxiv_2605_06479.Concomitants
public import PaperLib.MeasureTheory.Measure.Atomless

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Non-Monotone Rank Expectation Bound and Expected Risk Control

This module formalizes the logarithmic bound on the expected rank instability $\mathbb{E}[K]$
(Proposition `thm:EK-log`) and the resulting expected violation risk control guarantee
$\mathbb{E}[L(Z_{n+1}; \hat{\tau})] \le \varepsilon + C_3 \log(n+1)/(n+1)$
(Theorem `cor:beta-logn-over-n`) for Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban,
*"Risk-Controlled Post-Processing of Decision Policies"* (`arXiv:2605.06479v1`), under standard
Lean axioms.

## Main declarations

- **Constants (`app:constants`)**: `Papers.«arxiv-2605.06479».constC0`,
  `Papers.«arxiv-2605.06479».constLambdaW`, `Papers.«arxiv-2605.06479».constC1`,
  `Papers.«arxiv-2605.06479».constC2`, `Papers.«arxiv-2605.06479».constC3`.
- **Helpers & concentration events**: `Papers.«arxiv-2605.06479».exists_zeta_prob_lt`,
  `Papers.«arxiv-2605.06479».gridRank_eq_card_filter_add`,
  `Papers.«arxiv-2605.06479».rankInstability_le_add_two`,
  `Papers.«arxiv-2605.06479».integrable_rankInstability`,
  `Papers.«arxiv-2605.06479».exchangeableAt_of_iIndepFun`,
  `Papers.«arxiv-2605.06479».startSum`, `Papers.«arxiv-2605.06479».startEvent`,
  `Papers.«arxiv-2605.06479».prob_compl_startEvent_le`,
  `Papers.«arxiv-2605.06479».quantEvent`, `Papers.«arxiv-2605.06479».prob_compl_quantEvent_le`.
- **Main theorems**: `Papers.«arxiv-2605.06479».expected_rankInstability_le_eventually`,
  `Papers.«arxiv-2605.06479».expected_rankInstability_le` (Proposition `thm:EK-log`),
  `Papers.«arxiv-2605.06479».expected_violationLoss_le_eventually`,
  `Papers.«arxiv-2605.06479».expected_violationLoss_le` (Theorem `cor:beta-logn-over-n`).

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06479v1`):

- Section 4.1 (`thm:EK-log`, `cor:beta-logn-over-n`), Appendix C.1 (`app:constants`), and
  Appendix D.6–D.7 (`sec:proof-thm-ek-log`, `sec:proof-cor-beta-logn-over-n`).
-/

@[expose] public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open TauCeti.Probability
open scoped ENNReal NNReal Topology

section Constants

/-- Quantile proportion constant $c_0 := \kappa / 4$. -/
def constC0 (κ : ℝ) : ℝ := κ / 4

theorem constC0_def (κ : ℝ) : constC0 κ = κ / 4 := rfl
theorem constC0_pos {κ : ℝ} (hκ : 0 < κ) : 0 < constC0 κ := by rw [constC0_def]; linarith

/-- Conditional drift lower bound $\lambda_W := c_W \zeta^\beta$. -/
def constLambdaW (c_W ζ β : ℝ) : ℝ := c_W * ζ ^ β

theorem constLambdaW_def (c_W ζ β : ℝ) : constLambdaW c_W ζ β = c_W * ζ ^ β := rfl
theorem constLambdaW_pos {c_W ζ β : ℝ} (hcW : 0 < c_W) (hζ : 0 < ζ) :
    0 < constLambdaW c_W ζ β := by rw [constLambdaW_def]; positivity

/-- Leading rank-expectation constant $C_1 := 16 / \lambda_W^2$. -/
def constC1 (lam : ℝ) : ℝ := 16 / lam ^ 2

theorem constC1_def (lam : ℝ) : constC1 lam = 16 / lam ^ 2 := rfl
theorem constC1_pos {lam : ℝ} (hlam : 0 < lam) : 0 < constC1 lam := by rw [constC1_def]; positivity

/-- Additive rank-expectation constant $C_2 := 2 / \lambda_W + 3$. -/
def constC2 (lam : ℝ) : ℝ := 2 / lam + 3

theorem constC2_def (lam : ℝ) : constC2 lam = 2 / lam + 3 := rfl
theorem constC2_pos {lam : ℝ} (hlam : 0 < lam) : 0 < constC2 lam := by rw [constC2_def]; positivity

/-- Risk-control rate constant $C_3 := 3 C_1$. -/
def constC3 (lam : ℝ) : ℝ := 3 * constC1 lam

theorem constC3_def (lam : ℝ) : constC3 lam = 3 * constC1 lam := rfl
theorem constC3_pos {lam : ℝ} (hlam : 0 < lam) : 0 < constC3 lam := by
  rw [constC3_def]; exact mul_pos (by norm_num) (constC1_pos hlam)

end Constants

section PreliminaryHelpers

private theorem measurable_policy_loss {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {π : 𝒳 → 𝒜} (hπ : Measurable π) {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a))
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) :
    Measurable (fun ω ↦ ℓ (π (X ω)) (Y ω)) := by
  classical
  have _ : Fintype 𝒜 := Fintype.ofFinite 𝒜
  rw [show (fun ω ↦ ℓ (π (X ω)) (Y ω)) =
      fun ω ↦ ∑ a : 𝒜, if π (X ω) = a then ℓ a (Y ω) else 0 by ext ω; simp]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite ((hπ.comp hX) (measurableSet_singleton a)) ((hℓ a).comp hY) measurable_const

private theorem measurable_violInd {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {π : 𝒳 → 𝒜} (hπ : Measurable π) {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) :
    Measurable (fun ω ↦ if c ≤ ℓ (π (X ω)) (Y ω) then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_policy_loss hπ hℓ hX hY))
    measurable_const measurable_const

private theorem measurable_driftVar {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) :
    Measurable (fun ω ↦ driftVar π₀ πHat ℓ c (X ω) (Y ω)) := by
  simp_rw [driftVar_def, baselineViolInd_def, fallbackViolInd_def]
  exact (measurable_violInd hπ₀ hℓ c hX hY).sub (measurable_violInd hπHat hℓ c hX hY)

private theorem fallbackViolInd_mem_Icc {𝒳 𝒴 𝒜 : Type*} (πHat : 𝒳 → 𝒜)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) :
    fallbackViolInd πHat ℓ c x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fallbackViolInd_def]; split_ifs <;> norm_num

private theorem integral_const_indicator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {S : Set Ω} (hS : MeasurableSet S) (a : ℝ) :
    ∫ ω, S.indicator (fun _ ↦ a) ω ∂P = a * P.real S := by
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

private theorem integral_violInd_eq {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (π : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {X : Ω → 𝒳} {Y : Ω → 𝒴} (hmeas : Measurable (fun ω ↦ ℓ (π (X ω)) (Y ω))) :
    ∫ ω, (if c ≤ ℓ (π (X ω)) (Y ω) then (1 : ℝ) else 0) ∂P =
      P.real {ω | c ≤ ℓ (π (X ω)) (Y ω)} := by
  rw [show (fun ω ↦ if c ≤ ℓ (π (X ω)) (Y ω) then (1 : ℝ) else 0) =
      {ω | c ≤ ℓ (π (X ω)) (Y ω)}.indicator (fun _ ↦ (1 : ℝ)) by ext ω; simp [Set.indicator],
    integral_const_indicator P (measurableSet_le measurable_const hmeas) 1, one_mul]

private theorem map_delta_eq_zero {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (P : Measure Ω) (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat) (i : ℕ) :
    P.map (fun ω ↦ ΔHat (X i ω)) = P.map (fun ω ↦ ΔHat (X 0 ω)) := by
  rw [show (fun ω ↦ ΔHat (X i ω)) = (ΔHat ∘ Prod.fst) ∘ (fun ω ↦ (X i ω, Y i ω)) from rfl,
    ← Measure.map_map (hΔ.comp measurable_fst) ((hX i).prodMk (hY i)), hident i,
    Measure.map_map (hΔ.comp measurable_fst) ((hX 0).prodMk (hY 0))]; rfl

private theorem prob_policy_loss_eq_zero {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π : 𝒳 → 𝒜) (hπ : Measurable π) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) (i : ℕ) :
    P.real {ω | c ≤ ℓ (π (X i ω)) (Y i ω)} = P.real {ω | c ≤ ℓ (π (X 0 ω)) (Y 0 ω)} := by
  have hmset : MeasurableSet {p : 𝒳 × 𝒴 | c ≤ ℓ (π p.1) p.2} :=
    measurableSet_le measurable_const (measurable_policy_loss hπ hℓ measurable_fst measurable_snd)
  rw [show {ω | c ≤ ℓ (π (X i ω)) (Y i ω)} =
      (fun ω ↦ (X i ω, Y i ω)) ⁻¹' {p : 𝒳 × 𝒴 | c ≤ ℓ (π p.1) p.2} from rfl,
    show {ω | c ≤ ℓ (π (X 0 ω)) (Y 0 ω)} =
      (fun ω ↦ (X 0 ω, Y 0 ω)) ⁻¹' {p : 𝒳 × 𝒴 | c ≤ ℓ (π p.1) p.2} from rfl,
    Measure.real_def, Measure.real_def,
    ← Measure.map_apply ((hX i).prodMk (hY i)) hmset, hident i,
    Measure.map_apply ((hX 0).prodMk (hY 0)) hmset]

private theorem nullSingletonClass_delta_fin {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (P : Measure Ω)
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i)) (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (hatomless : IsAtomless (P.map (fun ω ↦ ΔHat (X 0 ω)))) (n : ℕ) (k : Fin (n + 1)) :
    NullSingletonClass (P.map (fun ω ↦ ΔHat (X k.val ω))) :=
  (map_delta_eq_zero P X hX Y hY hident ΔHat hΔ k.val).symm ▸
    nullSingletonClass_of_isAtomless hatomless

/-- Existence of a positive quantile cutoff $\zeta > 0$ satisfying
$\mathbb{P}(\hat{\Delta}(X_0) < \zeta) \le c_0 / 2$ when the law of $\hat{\Delta}(X_0)$ is
atomless on $[0, 1]$. -/
theorem exists_zeta_prob_lt {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X₀ : Ω → 𝒳) (ΔHat : 𝒳 → ℝ) (hΔX₀ : Measurable (fun ω ↦ ΔHat (X₀ ω)))
    (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1)
    (hatomless : IsAtomless (P.map (fun ω ↦ ΔHat (X₀ ω)))) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ζ : ℝ, 0 < ζ ∧ P.real {ω | ΔHat (X₀ ω) < ζ} ≤ c₀ / 2 := by
  let μΔ : Measure ℝ := P.map (fun ω ↦ ΔHat (X₀ ω))
  have _ : IsFiniteMeasure μΔ := Measure.isFiniteMeasure_map P _
  let S : ℕ → Set ℝ := fun k ↦ Set.Iio (1 / ((k : ℝ) + 1)) ∩ Set.Ici (0 : ℝ)
  have hInter : (⋂ k : ℕ, S k) = {0} := by
    ext x; simp only [S, Set.mem_iInter, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici,
      Set.mem_singleton_iff]
    refine ⟨fun hx ↦ le_antisymm ?_ (hx 0).2, fun h k ↦ by subst h; exact ⟨by positivity, le_rfl⟩⟩
    by_contra hpos; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (not_le.mp hpos)
    exact absurd (hx k).1 (not_lt.mpr (by simpa using hk.le))
  have htend := tendsto_measure_iInter_atTop
    (fun k ↦ show NullMeasurableSet (S k) μΔ from
      (measurableSet_Iio.inter measurableSet_Ici).nullMeasurableSet)
    (fun _ _ hmn _ ⟨hx1, hx2⟩ ↦ ⟨lt_of_lt_of_le hx1 (by gcongr), hx2⟩) ⟨0, measure_ne_top μΔ _⟩
  rw [hInter, @measure_singleton _ _ _ (nullSingletonClass_of_isAtomless hatomless) 0] at htend
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hc₀)))).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
  have hpre : {ω | ΔHat (X₀ ω) < 1 / ((k : ℝ) + 1)} = (fun ω ↦ ΔHat (X₀ ω)) ⁻¹' S k :=
    Set.ext fun ω ↦ ⟨fun h ↦ ⟨h, (hΔ01 (X₀ ω)).1⟩, fun h ↦ h.1⟩
  rw [hpre, Measure.real_def, ← Measure.map_apply hΔX₀ (measurableSet_Iio.inter measurableSet_Ici)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hk.le).trans_eq
    (ENNReal.toReal_ofReal (half_pos hc₀).le)

/-- Indicator-sum formula for `gridRank` on grid thresholds when scores are injective in $(0, 1]$.
-/
theorem gridRank_eq_card_filter_add {N : ℕ} (s : Fin N → ℝ)
    (hs : Function.Injective s) (hspos : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1) {τ : ExtThreshold}
    (hτ : τ = ExtThreshold.zero ∨ τ = ⊤ ∨ ∃ i : Fin N, τ = ExtThreshold.ofReal (s i)) :
    gridRank s τ =
      (Finset.univ.filter (fun k : Fin N ↦ ExtThreshold.ofReal (s k) < τ)).card +
        if ExtThreshold.zero < τ then 1 else 0 := by
  rcases hτ with rfl | rfl | ⟨i, rfl⟩
  · rw [gridRank_zero s hspos hs1,
      Finset.filter_eq_empty_iff.mpr fun k _ ↦ ExtThreshold.not_ofReal_lt_zero (s k),
      Finset.card_empty, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
  · rw [gridRank_top s, Finset.filter_eq_self.mpr fun k _ ↦ ExtThreshold.ofReal_lt_top (s k),
      Finset.card_univ, Fintype.card_fin,
      ite_eq_left_iff.mpr fun h ↦ absurd (ExtThreshold.zero_def ▸ ExtThreshold.ofReal_lt_top 0) h]
  · rw [gridRank_ofReal s hs (fun k ↦ (hspos k).le) hs1 i, ite_eq_left_iff.mpr fun hn ↦ absurd
      (ExtThreshold.zero_def ▸ (ExtThreshold.ofReal_lt_ofReal_iff le_rfl zero_le_one
        (hspos i).le (hs1 i)).mpr (hspos i)) hn]
    let e := (scoreSortPerm s).symm
    have hcard : (Finset.univ.filter (fun k : Fin N ↦
        ExtThreshold.ofReal (s k) < ExtThreshold.ofReal (s i))).card = (e i : ℕ) := by
      rw [← Finset.card_range (e i : ℕ)]
      refine Finset.card_bij (fun k _ ↦ (e k : ℕ)) ?_ (fun _ _ _ _ heq ↦ e.injective (Fin.ext heq))
        fun m hm ↦ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [ExtThreshold.ofReal_lt_ofReal_iff (hspos k).le (hs1 k) (hspos i).le (hs1 i),
          lt_iff_obsRank_lt s hs k i, obsRank_def, obsRank_def, Nat.add_lt_add_iff_right] at hk
        exact Finset.mem_range.mpr hk
      · rw [Finset.mem_range] at hm
        refine ⟨e.symm ⟨m, hm.trans (e i).isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [ExtThreshold.ofReal_lt_ofReal_iff (hspos _).le (hs1 _) (hspos i).le (hs1 i),
            lt_iff_obsRank_lt s hs _ i, obsRank_def, obsRank_def, Nat.add_lt_add_iff_right]
          simpa [e] using hm
        · simp [e]
    rw [hcard, obsRank_def]

private theorem mem_thresholdGrid_cases {𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {N : ℕ} (X : Fin N → 𝒳)
    {τ : ExtThreshold} (hτ : τ ∈ thresholdGrid ΔHat X) :
    τ = ExtThreshold.zero ∨ τ = ⊤ ∨ ∃ i : Fin N, τ = ExtThreshold.ofReal (ΔHat (X i)) := by
  rw [thresholdGrid_def] at hτ
  rcases Finset.mem_insert.mp hτ with rfl | hτ'
  · exact Or.inl rfl
  · rcases Finset.mem_insert.mp hτ' with rfl | hτ''
    · exact Or.inr (Or.inl rfl)
    · rcases Finset.mem_image.mp hτ'' with ⟨i, _, rfl⟩; exact Or.inr (Or.inr ⟨i, rfl⟩)

/-- Uniform upper bound $K \le n + 2$ on `rankInstability`. -/
theorem rankInstability_le_add_two {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ) :
    rankInstability π₀ πHat ΔHat ℓ c X Y ε ≤ n + 2 := by
  rw [rankInstability_def]; refine Finset.sup_le fun i _ ↦ ?_
  have h1 := augRank_le_add_one π₀ πHat ΔHat ℓ c X Y ε
  have h2 := looRank_le_add_one π₀ πHat ΔHat ℓ c X Y ε i; omega

private def gridRankMeas {N : ℕ} (s : Fin N → ℝ) (τ : ExtThreshold) : ℕ :=
  (Finset.univ.filter (fun k : Fin N ↦ ExtThreshold.ofReal (s k) < τ)).card +
    if ExtThreshold.zero < τ then 1 else 0

private theorem measurable_gridRankMeas {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat) {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a))
    (c ε : ℝ) {N m : ℕ} (X : Fin N → Ω → 𝒳) (hX : ∀ k, Measurable (X k))
    (U : Fin m → Ω → 𝒳) (hU : ∀ k, Measurable (U k))
    (V : Fin m → Ω → 𝒴) (hV : ∀ k, Measurable (V k)) :
    Measurable (fun ω ↦ gridRankMeas (fun k ↦ ΔHat (X k ω))
      (selectThreshold π₀ πHat ΔHat ℓ c (fun j ↦ U j ω) (fun j ↦ V j ω) ε)) := by
  simp only [gridRankMeas, Finset.card_filter, ExtThreshold.zero_def]
  exact (Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
    (measurableSet_ofReal_lt_selectThreshold hπ₀ hπHat hΔ hℓ c ε hU hV (hΔ.comp (hX k)))
    measurable_const measurable_const).add
    (Measurable.ite (measurableSet_ofReal_lt_selectThreshold hπ₀ hπHat hΔ hℓ c ε hU hV
      measurable_const) measurable_const measurable_const)

private theorem measurable_finset_sup_nat {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (f : ι → Ω → ℕ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup (fun i ↦ f i ω)) := by
  classical
  have hmax : Measurable (fun p : ℕ × ℕ ↦ max p.1 p.2) := Measurable.of_discrete
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a t _ ih =>
    rw [show (fun ω ↦ (insert a t).sup (fun i ↦ f i ω)) =
        fun ω ↦ max (f a ω) (t.sup (fun i ↦ f i ω)) by ext ω; exact Finset.sup_insert]
    exact hmax.comp ((hf a).prodMk ih)

private theorem measurable_sup_natAbs {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (g : Fin (n + 1) → Ω → ℕ) (hg : ∀ i, Measurable (g i)) (h : Ω → ℕ) (hh : Measurable h) :
    Measurable (fun ω ↦ Finset.univ.sup fun i : Fin (n + 1) ↦
      Int.natAbs ((g i ω : ℤ) - (h ω : ℤ))) :=
  measurable_finset_sup_nat Finset.univ _ fun i ↦
    (Measurable.of_discrete : Measurable (fun p : ℕ × ℕ ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)))).comp
      ((hg i).prodMk hh)

/-- Almost-sure measurability and integrability of `rankInstability` for independent atomless
scores in $[0, 1]$. -/
theorem integrable_rankInstability {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (π₀ πHat : 𝒳 → 𝒜) (hπ₀ : Measurable π₀)
    (hπHat : Measurable πHat) (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c ε : ℝ) (n : ℕ) (X : Fin (n + 1) → Ω → 𝒳) (hX : ∀ k, Measurable (X k))
    (Y : Fin (n + 1) → Ω → 𝒴) (hY : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hatomless : ∀ k, NullSingletonClass (P.map (fun ω ↦ ΔHat (X k ω)))) :
    Integrable (fun ω ↦ (rankInstability π₀ πHat ΔHat ℓ c
      (fun k ↦ X k ω) (fun k ↦ Y k ω) ε : ℝ)) P := by
  have hae := ae_injective_and_mem_Ioc_of_iIndepFun P ΔHat X (fun k ↦ hΔ.comp (hX k)) hΔ01
    (hindep.comp (fun _ p ↦ ΔHat p.1) (fun _ ↦ hΔ.comp measurable_fst)) hatomless
  let g : Fin (n + 1) → Ω → ℕ := fun i ω ↦ gridRankMeas (fun k ↦ ΔHat (X k ω))
    (selectThreshold π₀ πHat ΔHat ℓ c
      (fun m ↦ X (i.succAbove m) ω) (fun m ↦ Y (i.succAbove m) ω) ε)
  let h : Ω → ℕ := fun ω ↦ gridRankMeas (fun k ↦ ΔHat (X k ω))
    (selectThreshold π₀ πHat ΔHat ℓ c (fun j ↦ X j ω) (fun j ↦ Y j ω) ε)
  have hKM_meas := measurable_sup_natAbs g
    (fun i ↦ measurable_gridRankMeas hπ₀ hπHat hΔ hℓ c ε X hX
      (fun m ↦ X (i.succAbove m)) (fun m ↦ hX (i.succAbove m))
      (fun m ↦ Y (i.succAbove m)) (fun m ↦ hY (i.succAbove m)))
    h (measurable_gridRankMeas hπ₀ hπHat hΔ hℓ c ε X hX X hX Y hY)
  have hae_eq : (fun ω ↦ (rankInstability π₀ πHat ΔHat ℓ c
      (fun k ↦ X k ω) (fun k ↦ Y k ω) ε : ℝ)) =ᵐ[P]
      fun ω ↦ ((Finset.univ.sup (fun i : Fin (n + 1) ↦
        Int.natAbs ((g i ω : ℤ) - (h ω : ℤ))) : ℕ) : ℝ) := by
    filter_upwards [hae] with ω ⟨hinj, hIoc⟩
    congr 1; rw [rankInstability_def]; refine Finset.sup_congr rfl fun i _ ↦ ?_
    have hgrid : ∀ {m : ℕ} {U : Fin m → 𝒳} {V : Fin m → 𝒴},
        selectThreshold π₀ πHat ΔHat ℓ c U V ε ∈ thresholdGrid ΔHat (fun k ↦ X k ω) →
        gridRank (fun k ↦ ΔHat (X k ω)) (selectThreshold π₀ πHat ΔHat ℓ c U V ε) =
          gridRankMeas (fun k ↦ ΔHat (X k ω)) (selectThreshold π₀ πHat ΔHat ℓ c U V ε) :=
      fun hmem ↦ gridRank_eq_card_filter_add (fun k ↦ ΔHat (X k ω)) hinj (fun k ↦ (hIoc k).1)
        (fun k ↦ (hIoc k).2) (mem_thresholdGrid_cases ΔHat (fun k ↦ X k ω) hmem)
    rw [augRank_def, looRank_def,
      hgrid (selectThreshold_mem_thresholdGrid π₀ πHat ΔHat ℓ c _ _ ε),
      hgrid (thresholdGrid_loo_subset ΔHat _ i
        (selectThreshold_mem_thresholdGrid π₀ πHat ΔHat ℓ c _ _ ε))]; rfl
  refine Integrable.of_bound ((measurable_from_top.comp hKM_meas).aestronglyMeasurable.congr
    hae_eq.symm) (n + 2 : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast rankInstability_le_add_two π₀ πHat ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) ε

/-- Bridge from independent identically distributed observations to finite exchangeability
(`TauCeti.Probability.ExchangeableAt`). -/
theorem exchangeableAt_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (Z : ℕ → Ω → α) (hZ : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hident : ∀ i, P.map (Z i) = P.map (Z 0)) (N : ℕ) :
    TauCeti.Probability.ExchangeableAt P Z N := by
  intro σ; rw [blockLaw_def, prefixLaw_def, blockLaw_def]
  have h1 : P.map (fun ω (i : Fin N) ↦ Z (σ i).val ω) = Measure.pi fun _ : Fin N ↦ P.map (Z 0) :=
    by rw [(hindep.precomp (Fin.val_injective.comp σ.injective)).map_fun_eq_pi_map
      fun i : Fin N ↦ (hZ (σ i).val).aemeasurable]; simp_rw [hident]
  have h2 : P.map (fun ω (i : Fin N) ↦ Z i.val ω) = Measure.pi fun _ : Fin N ↦ P.map (Z 0) := by
    have hfin := hindep.precomp (Fin.val_injective : Function.Injective (fun i : Fin N ↦ i.val))
    rw [hfin.map_fun_eq_pi_map fun i : Fin N ↦ (hZ i.val).aemeasurable]; simp_rw [hident]
  exact h1.trans h2.symm

/-- Centered fallback violation sum $S_0 := \sum_{k=1}^N (I_k^s - \varepsilon)$. -/
def startSum {𝒳 𝒴 𝒜 : Type*} (πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) : ℝ :=
  ∑ k : Fin N, (fallbackViolInd πHat ℓ c (X k) (Y k) - ε)

theorem startSum_def {𝒳 𝒴 𝒜 : Type*} (πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) :
    startSum πHat ℓ c ε X Y = ∑ k : Fin N, (fallbackViolInd πHat ℓ c (X k) (Y k) - ε) := rfl

private theorem augPartialSum_zero_eq_startSum_add {𝒳 𝒴 𝒜 : Type*}
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 = startSum πHat ℓ c ε X Y + (1 - ε) := by
  rw [augPartialSum_zero_eq, startSum_def]

/-- Starting feasibility event $E_{\mathrm{start}} := \{S_0 \le -\kappa N / 2\}$. -/
def startEvent {Ω 𝒳 𝒴 𝒜 : Type*} (πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε κ : ℝ)
    {N : ℕ} (X : Fin N → Ω → 𝒳) (Y : Fin N → Ω → 𝒴) : Set Ω :=
  {ω | startSum πHat ℓ c ε (fun k ↦ X k ω) (fun k ↦ Y k ω) ≤ -κ * (N : ℝ) / 2}

theorem startEvent_def {Ω 𝒳 𝒴 𝒜 : Type*} (πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε κ : ℝ)
    {N : ℕ} (X : Fin N → Ω → 𝒳) (Y : Fin N → Ω → 𝒴) :
    startEvent πHat ℓ c ε κ X Y =
      {ω | startSum πHat ℓ c ε (fun k ↦ X k ω) (fun k ↦ Y k ω) ≤ -κ * (N : ℝ) / 2} := rfl

@[simp]
theorem mem_startEvent_iff {Ω 𝒳 𝒴 𝒜 : Type*} (πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε κ : ℝ)
    {N : ℕ} (X : Fin N → Ω → 𝒳) (Y : Fin N → Ω → 𝒴) (ω : Ω) :
    ω ∈ startEvent πHat ℓ c ε κ X Y ↔
      startSum πHat ℓ c ε (fun k ↦ X k ω) (fun k ↦ Y k ω) ≤ -κ * (N : ℝ) / 2 := Iff.rfl

theorem measurableSet_startEvent {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] (πHat : 𝒳 → 𝒜)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c ε κ : ℝ) {N : ℕ} (X : Fin N → Ω → 𝒳) (Y : Fin N → Ω → 𝒴)
    (hmeas : ∀ k, Measurable (fun ω ↦ fallbackViolInd πHat ℓ c (X k ω) (Y k ω))) :
    MeasurableSet (startEvent πHat ℓ c ε κ X Y) :=
  measurableSet_le (Finset.measurable_sum Finset.univ fun k _ ↦ (hmeas k).sub_const ε)
    measurable_const

/-- Hoeffding tail bound for `startEvent`:
$\mathbb{P}(E_{\mathrm{start}}^c) \le \exp(-\kappa^2 N / 2)$. -/
theorem prob_compl_startEvent_le {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) {N : ℕ} (X : Fin N → Ω → 𝒳) (Y : Fin N → Ω → 𝒴)
    (hmeas : ∀ k, Measurable (fun ω ↦ fallbackViolInd πHat ℓ c (X k ω) (Y k ω)))
    (hindep : iIndepFun (fun k ω ↦ fallbackViolInd πHat ℓ c (X k ω) (Y k ω)) P)
    (hmean : ∀ k, ∫ ω, fallbackViolInd πHat ℓ c (X k ω) (Y k ω) ∂P ≤ ε - κ) :
    P.real (startEvent πHat ℓ c ε κ X Y)ᶜ ≤ Real.exp (-κ ^ 2 * (N : ℝ) / 2) := by
  let Is : Fin N → Ω → ℝ := fun k ω ↦ fallbackViolInd πHat ℓ c (X k ω) (Y k ω)
  let Z : Fin N → Ω → ℝ := fun k ω ↦ Is k ω - ∫ ω', Is k ω' ∂P
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun k x ↦ x - ∫ ω', Is k ω' ∂P) (fun _ ↦ measurable_id.sub_const _)
  have hZ_subG : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (Z k) ((1 / 2 : ℝ≥0) ^ 2) P := fun k _ ↦ by
    have hsg := hasSubgaussianMGF_of_mem_Icc (μ := P) (hmeas k).aemeasurable
      (Eventually.of_forall fun ω ↦ fallbackViolInd_mem_Icc πHat ℓ c (X k ω) (Y k ω))
    rwa [show (‖(1 : ℝ) - (0 : ℝ)‖₊ / 2) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 by ext; norm_num] at hsg
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG
    (ε := κ * (N : ℝ) / 2) (by positivity)
  have hsub : (startEvent πHat ℓ c ε κ X Y)ᶜ ⊆
      {ω | κ * (N : ℝ) / 2 ≤ ∑ k : Fin N, Z k ω} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, mem_startEvent_iff, startSum_def, not_le,
      Set.mem_ofPred_eq] at hω ⊢
    have hsum_mean : ∑ k : Fin N, ∫ ω', Is k ω' ∂P ≤ (N : ℝ) * ε - (N : ℝ) * κ :=
      (Finset.sum_le_sum fun k _ ↦ hmean k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hω ⊢
    linarith
  have hexp_eq :
      Real.exp (-(κ * (N : ℝ) / 2) ^ 2 / (2 * ↑(∑ _k : Fin N, (1 / 2 : ℝ≥0) ^ 2))) =
        Real.exp (-κ ^ 2 * (N : ℝ) / 2) := by
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      congr 1; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
  rw [hexp_eq] at hhoeff; exact (measureReal_mono hsub (measure_ne_top P _)).trans hhoeff

/-- Quantile order-statistic event $E_{\mathrm{quant}} := \{\hat{\Delta}_{(i_0)} \ge \zeta\}$. -/
def quantEvent {Ω 𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {N : ℕ} (X : Fin N → Ω → 𝒳) (i₀ : ℕ) (ζ : ℝ) :
    Set Ω :=
  if h : 1 ≤ i₀ ∧ i₀ ≤ N then
    {ω | ζ ≤ orderedScoreVec (fun k ↦ ΔHat (X k ω)) ⟨i₀ - 1, by omega⟩}
  else Set.univ

theorem quantEvent_def {Ω 𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {N : ℕ} (X : Fin N → Ω → 𝒳)
    (i₀ : ℕ) (ζ : ℝ) :
    quantEvent ΔHat X i₀ ζ = if h : 1 ≤ i₀ ∧ i₀ ≤ N then
      {ω | ζ ≤ orderedScoreVec (fun k ↦ ΔHat (X k ω)) ⟨i₀ - 1, by omega⟩} else Set.univ := rfl

theorem mem_quantEvent_iff {Ω 𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {N : ℕ} (X : Fin N → Ω → 𝒳)
    {i₀ : ℕ} (hi1 : 1 ≤ i₀) (hiN : i₀ ≤ N) (ζ : ℝ) (ω : Ω) :
    ω ∈ quantEvent ΔHat X i₀ ζ ↔
      ζ ≤ orderedScoreVec (fun k ↦ ΔHat (X k ω)) ⟨i₀ - 1, by omega⟩ := by
  rw [quantEvent_def, dite_eq_left ⟨hi1, hiN⟩]; rfl

theorem measurableSet_quantEvent {Ω 𝒳 : Type*} [MeasurableSpace Ω] (ΔHat : 𝒳 → ℝ) {N : ℕ}
    (X : Fin N → Ω → 𝒳) (hΔX : ∀ k, Measurable (fun ω ↦ ΔHat (X k ω))) (i₀ : ℕ) (ζ : ℝ) :
    MeasurableSet (quantEvent ΔHat X i₀ ζ) := by
  rw [quantEvent_def]; split_ifs with h
  · exact measurableSet_le measurable_const ((measurable_pi_apply (⟨i₀ - 1, by omega⟩ : Fin N)).comp
      (measurable_orderedScoreVec.comp (measurable_pi_iff.mpr hΔX)))
  · exact MeasurableSet.univ

/-- Multiplicative Chernoff tail bound for `quantEvent`:
$\mathbb{P}(E_{\mathrm{quant}}^c) \le \exp(-c_0 N / 6)$. -/
theorem prob_compl_quantEvent_le {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ΔHat : 𝒳 → ℝ) {N : ℕ} (X : Fin N → Ω → 𝒳)
    (hΔX : ∀ k, Measurable (fun ω ↦ ΔHat (X k ω)))
    (hindep : iIndepFun (fun k ω ↦ ΔHat (X k ω)) P)
    {i₀ : ℕ} (hi1 : 1 ≤ i₀) (hiN : i₀ ≤ N) {c₀ ζ : ℝ} (hc₀ : 0 ≤ c₀)
    (hi₀_ge : c₀ * (N : ℝ) ≤ (i₀ : ℝ))
    (hζ_prob : ∀ k, P.real {ω | ΔHat (X k ω) < ζ} ≤ c₀ / 2) :
    P.real (quantEvent ΔHat X i₀ ζ)ᶜ ≤ Real.exp (-c₀ * (N : ℝ) / 6) := by
  let B : Fin N → Ω → ℝ := fun k ω ↦ if ΔHat (X k ω) < ζ then 1 else 0
  have hB_meas : ∀ k, Measurable (B k) := fun k ↦
    Measurable.ite (measurableSet_lt (hΔX k) measurable_const) measurable_const measurable_const
  have hB_indep : iIndepFun B P := hindep.comp (fun _ r ↦ if r < ζ then (1 : ℝ) else 0)
    (fun _ ↦ Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hB_Icc : ∀ k ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂P, B k ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun k _ ↦ Eventually.of_forall fun ω ↦ by dsimp [B]; split_ifs <;> norm_num
  have hB_mean : ∀ k, ∫ ω, B k ω ∂P ≤ c₀ / 2 := fun k ↦ by
    rw [show B k = {ω | ΔHat (X k ω) < ζ}.indicator (fun _ ↦ (1 : ℝ)) by
        ext ω; simp [B, Set.indicator],
      integral_const_indicator P (measurableSet_lt (hΔX k) measurable_const) 1, one_mul]
    exact hζ_prob k
  have hsub : (quantEvent ΔHat X i₀ ζ)ᶜ ⊆ {ω | c₀ * (N : ℝ) ≤ ∑ k : Fin N, B k ω} :=
    fun ω hω ↦ by
      rw [Set.mem_compl_iff, mem_quantEvent_iff ΔHat X hi1 hiN ζ ω, not_le,
        orderedScoreVec_apply, TauCeti.orderStatistic_lt_iff] at hω
      have hsum_eq : ∑ k : Fin N, B k ω =
          ((Finset.univ.filter (fun k : Fin N ↦ ΔHat (X k ω) < ζ)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [B]; split_ifs <;> simp
      simp only [Set.mem_ofPred_eq, hsum_eq]
      exact hi₀_ge.trans (Nat.cast_le.mpr (by dsimp only at hω; omega))
  let t : ℝ := Real.log 2
  have hmgf_markov := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω ↦ ∑ k : Fin N, B k ω)
    (c₀ * (N : ℝ)) (Real.log_nonneg (by norm_num))
    (hB_indep.integrable_exp_mul_sum_of_ae_mem_Icc (fun k _ ↦ (hB_meas k).aemeasurable) hB_Icc t)
  have hmgf_bound := hB_indep.mgf_sum_le_exp_mul_exp_sub_one
    (fun k _ ↦ (hB_meas k).aemeasurable) hB_Icc t
  have hexp_t : Real.exp t - 1 = 1 := by dsimp [t]; rw [Real.exp_log (by norm_num)]; norm_num
  have hsum_int : ∑ k : Fin N, ∫ ω, B k ω ∂P ≤ (N : ℝ) * (c₀ / 2) :=
    (Finset.sum_le_sum fun k _ ↦ hB_mean k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  calc P.real (quantEvent ΔHat X i₀ ζ)ᶜ ≤ P.real {ω | c₀ * (N : ℝ) ≤ ∑ k : Fin N, B k ω} :=
      measureReal_mono hsub (measure_ne_top P _)
    _ ≤ Real.exp (-t * (c₀ * (N : ℝ))) * mgf (fun ω ↦ ∑ k : Fin N, B k ω) P t := hmgf_markov
    _ ≤ Real.exp (-t * (c₀ * (N : ℝ))) * Real.exp ((N : ℝ) * (c₀ / 2) * 1) := by
        refine mul_le_mul_of_nonneg_left (hmgf_bound.trans ?_) (Real.exp_pos _).le
        rw [hexp_t]; exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (-c₀ * (N : ℝ) / 6) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hrate : 1 / 6 ≤ Real.log 2 - 1 / 2 := by linarith [Real.log_two_gt_d9]
        have hcn : 0 ≤ c₀ * (N : ℝ) := by positivity
        dsimp [t]; nlinarith

end PreliminaryHelpers

section DeterministicAndDisintegration

private theorem rankInstability_le_lowSumBlockLength_on_events {𝒳 𝒴 𝒜 : Type*}
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε κ ξ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hξ : 0 < ξ) {n i₀ : ℕ} (hi₀ : 1 ≤ i₀) (hn_int : interiorRankThresh ε ξ ≤ n + 1)
    (hn_low : (i₀ : ℝ) < κ * (n + 1 : ℝ) / 2 - 2 + ε) (x : Fin (n + 1) → 𝒳) (y : Fin (n + 1) → 𝒴)
    (hinj : Function.Injective (fun k ↦ ΔHat (x k))) (hIoc : ∀ k, ΔHat (x k) ∈ Set.Ioc (0 : ℝ) 1)
    (hstart : startSum πHat ℓ c ε x y ≤ -κ * (n + 1 : ℝ) / 2)
    (hint : ∀ i : Fin (n + 1), ε + ξ / 2 < looBaselineRate π₀ ℓ c x y i) :
    rankInstability π₀ πHat ΔHat ℓ c x y ε ≤
      lowSumBlockLength (liftFinSeq (concomitantVec (fun k ↦ ΔHat (x k))
        (fun k ↦ driftVar π₀ πHat ℓ c (x k) (y k)))) i₀ (n + 1) 1 := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (x k)
  let jHat := augRank π₀ πHat ΔHat ℓ c x y ε
  let Wcon : Fin (n + 1) → ℝ := concomitantVec s (fun k ↦ driftVar π₀ πHat ℓ c (x k) (y k))
  have hspos : ∀ k, 0 < s k := fun k ↦ (hIoc k).1
  have hs1 : ∀ k, s k ≤ 1 := fun k ↦ (hIoc k).2
  have hT0 : augPartialSum π₀ πHat ΔHat ℓ c ε x y 0 ≤ 0 := by
    rw [augPartialSum_zero_eq_startSum_add]; linarith
  have hT0_loo : ∀ i : Fin (n + 1), looPartialSum π₀ πHat ΔHat ℓ c ε x y i 0 ≤ 0 := fun i ↦ by
    rw [looPartialSum_zero_eq, augPartialSum_zero_eq_startSum_add]
    linarith [(fallbackViolInd_mem_Icc πHat ℓ c (x i) (y i)).1]
  obtain ⟨haug_lt_n1, hloo_lt_n1⟩ :=
    ranks_lt_of_interior_thresh π₀ πHat ΔHat ℓ c ε ξ hξ hn_int x y hinj hspos hs1 hint
  have haug_lt : jHat < n + 2 := Nat.lt_succ_of_lt haug_lt_n1
  have haug_le := augPartialSum_augRank_le_zero_of_zero_le π₀ πHat ΔHat ℓ c ε x y hinj hspos hs1 hT0
  have haug_gt := zero_lt_augPartialSum_augRank_succ π₀ πHat ΔHat ℓ c ε x y hinj hspos hs1 haug_lt
  have hi₀_aug : i₀ ≤ jHat := by
    have hT := neg_one_lt_augPartialSum_augRank π₀ πHat ΔHat ℓ c ε x y haug_lt haug_gt
    have hub := augPartialSum_le_augPartialSum_zero_add π₀ πHat ΔHat ℓ c ε x y
      (one_le_augRank_of_augPartialSum_zero_le π₀ πHat ΔHat ℓ c ε x y hinj hspos hs1 hT0)
      haug_lt.le
    rw [augPartialSum_zero_eq_startSum_add] at hub
    exact_mod_cast (by linarith : (i₀ : ℝ) < (jHat : ℝ)).le
  rw [rankInstability_def]; refine Finset.sup_le fun i _ ↦ ?_
  let jLoo := looRank π₀ πHat ΔHat ℓ c x y ε i
  have hloo_lt : jLoo < n + 2 := Nat.lt_succ_of_lt (hloo_lt_n1 i)
  have hloo_le :=
    looPartialSum_looRank_le_zero_of_zero_le π₀ πHat ΔHat ℓ c ε x y i hinj hspos hs1 (hT0_loo i)
  have hloo_gt := zero_lt_looPartialSum_looNextRank π₀ πHat ΔHat ℓ c ε x y i hinj hspos hs1 hloo_lt
  have hi₀_loo : i₀ ≤ jLoo := by
    have hT := neg_two_lt_augPartialSum_looRank π₀ πHat ΔHat ℓ c hε0.le hε1.le x y i
      hloo_lt hloo_le hloo_gt
    have hub := augPartialSum_le_augPartialSum_zero_add π₀ πHat ΔHat ℓ c ε x y
      (one_le_looRank_of_looPartialSum_zero_le π₀ πHat ΔHat ℓ c ε
        (interiorRankThresh_spec hξ hn_int).1 x y i hinj hspos hs1 (hT0_loo i)) hloo_lt.le
    rw [augPartialSum_zero_eq_startSum_add] at hub
    exact_mod_cast (by linarith : (i₀ : ℝ) < (jLoo : ℝ)).le
  let rᵢ := min jHat jLoo; let hᵢ := Int.natAbs ((jLoo : ℤ) - (jHat : ℤ))
  change hᵢ ≤ lowSumBlockLength (liftFinSeq Wcon) i₀ (n + 1) 1
  by_cases hh0 : hᵢ = 0
  · rw [hh0]; exact Nat.zero_le _
  · have hri_ge : i₀ ≤ rᵢ := le_min hi₀_aug hi₀_loo
    have hr1 : 1 ≤ rᵢ := hi₀.trans hri_ge
    have hmax_lt : max jHat jLoo < n + 1 := max_lt haug_lt_n1 (hloo_lt_n1 i)
    have hrn : rᵢ + hᵢ - 1 ≤ n + 1 := by omega
    have hblk := lem_block_3 π₀ πHat ΔHat ℓ c hε0.le hε1.le x y haug_lt haug_le haug_gt i
      hloo_lt hloo_le hloo_gt
    rw [max_eq_right hr1, show max jHat jLoo - 1 = rᵢ + hᵢ - 1 by omega] at hblk
    refine le_lowSumBlockLength_of_block (liftFinSeq Wcon) (Nat.pos_of_ne_zero hh0)
      (by omega) hri_ge hrn (le_of_eq_of_le (Finset.sum_congr rfl fun t ht ↦ ?_) hblk)
    rcases Finset.mem_Icc.mp ht with ⟨htr, htrn⟩
    dsimp only [Wcon]
    rw [liftFinSeq_def, dite_eq_left ⟨hr1.trans htr, htrn.trans hrn⟩,
      concomitantVec_sub_one_eq_apply_rankObs s _ (hr1.trans htr) (htrn.trans hrn)]

private theorem integral_quantEvent_lowSumBlockLength_le {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] (π₀ πHat : 𝒳 → 𝒜)
    (hπ₀ : Measurable π₀) (hπHat : Measurable πHat) (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) (X₀ : Ω → 𝒳) (hX₀ : Measurable X₀) (Y₀ : Ω → 𝒴) (hY₀ : Measurable Y₀)
    (hatomless : IsAtomless (P.map (fun ω ↦ ΔHat (X₀ ω)))) (n : ℕ) (X : Fin (n + 1) → Ω → 𝒳)
    (hX : ∀ k, Measurable (X k)) (Y : Fin (n + 1) → Ω → 𝒴) (hY : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hident0 : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X₀ ω, Y₀ ω)))
    (μW : ℝ → ℝ) (hμW : AEMeasurable μW (P.map (fun ω ↦ ΔHat (X₀ ω))))
    (hce : P[fun ω ↦ driftVar π₀ πHat ℓ c (X₀ ω) (Y₀ ω) |
      MeasurableSpace.comap (fun ω ↦ ΔHat (X₀ ω)) inferInstance] =ᵐ[P]
        fun ω ↦ μW (ΔHat (X₀ ω))) (c_W β : ℝ) (hcW : 0 < c_W) (hβ : 0 ≤ β)
    (hdrift : ∀ᵐ z ∂(P.map (fun ω ↦ ΔHat (X₀ ω))), z ∈ Set.Ioc (0 : ℝ) 1 → c_W * z ^ β ≤ μW z)
    {i₀ : ℕ} (hi1 : 1 ≤ i₀) (hiN : i₀ ≤ n + 1) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : lowSumThresh (constLambdaW c_W ζ β) ≤ n + 1) :
    ∫ ω, (quantEvent ΔHat X i₀ ζ).indicator (fun ω ↦
        (lowSumBlockLength (liftFinSeq (concomitantVec (fun k ↦ ΔHat (X k ω))
          (fun k ↦ driftVar π₀ πHat ℓ c (X k ω) (Y k ω)))) i₀ (n + 1) 1 : ℝ)) ω ∂P ≤
      16 / (constLambdaW c_W ζ β) ^ 2 * Real.log (n + 1 : ℝ) + 2 / constLambdaW c_W ζ β + 2 := by
  let Z₀ : Ω → ℝ := fun ω ↦ ΔHat (X₀ ω)
  let U₀ : Ω → ℝ := fun ω ↦ driftVar π₀ πHat ℓ c (X₀ ω) (Y₀ ω)
  have hZ₀ : Measurable Z₀ := hΔ.comp hX₀
  have hU₀ : Measurable U₀ := measurable_driftVar hπ₀ hπHat hℓ c hX₀ hY₀
  let Z : Fin (n + 1) → Ω → ℝ := fun k ω ↦ ΔHat (X k ω)
  let U : Fin (n + 1) → Ω → ℝ := fun k ω ↦ driftVar π₀ πHat ℓ c (X k ω) (Y k ω)
  have hZ : ∀ k, Measurable (Z k) := fun k ↦ hΔ.comp (hX k)
  have hU : ∀ k, Measurable (U k) := fun k ↦ measurable_driftVar hπ₀ hπHat hℓ c (hX k) (hY k)
  let ν : Measure (ℝ × ℝ) := P.map (fun ω ↦ (Z₀ ω, U₀ ω))
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hZ₀.prodMk hU₀).aemeasurable).mpr inferInstance
  have hν_fst : ν.map Prod.fst = P.map Z₀ := by
    rw [show Z₀ = Prod.fst ∘ (fun ω ↦ (Z₀ ω, U₀ ω)) from rfl,
      ← Measure.map_map measurable_fst (hZ₀.prodMk hU₀)]
  have hnoatom_fst : NullSingletonClass (ν.map Prod.fst) := by
    rw [hν_fst]; exact nullSingletonClass_of_isAtomless hatomless
  have hm_pair : Measurable (fun p : 𝒳 × 𝒴 ↦ (ΔHat p.1, driftVar π₀ πHat ℓ c p.1 p.2)) :=
    (hΔ.comp measurable_fst).prodMk
      (measurable_driftVar hπ₀ hπHat hℓ c measurable_fst measurable_snd)
  have hind_ZU : iIndepFun (fun k ω ↦ (Z k ω, U k ω)) P :=
    hindep.comp (fun _ p ↦ (ΔHat p.1, driftVar π₀ πHat ℓ c p.1 p.2)) (fun _ ↦ hm_pair)
  have hident_ZU : ∀ k, P.map (fun ω ↦ (Z k ω, U k ω)) = ν := fun k ↦ by
    rw [show (fun ω ↦ (Z k ω, U k ω)) =
        (fun p : 𝒳 × 𝒴 ↦ (ΔHat p.1, driftVar π₀ πHat ℓ c p.1 p.2)) ∘
          (fun ω ↦ (X k ω, Y k ω)) from rfl,
      ← Measure.map_map hm_pair ((hX k).prodMk (hY k)), hident0 k,
      Measure.map_map hm_pair (hX₀.prodMk hY₀)]; rfl
  have hZ_ident : ∀ k, P.map (Z k) = ν.map Prod.fst := fun k ↦ by
    rw [show Z k = Prod.fst ∘ (fun ω ↦ (Z k ω, U k ω)) from rfl,
      ← Measure.map_map measurable_fst ((hZ k).prodMk (hU k)), hident_ZU k]
  let κ := condDistrib Prod.snd Prod.fst ν
  let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun z u ↦
    if ζ ≤ z ⟨i₀ - 1, by omega⟩ then (lowSumBlockLength (liftFinSeq u) i₀ (n + 1) 1 : ℝ) else 0
  have hlow := measurable_lowSumBlockLength_fin (N := n + 1)
    (fun k (u : Fin (n + 1) → ℝ) ↦ u k) measurable_pi_apply i₀ 1
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_le measurable_const
      ((measurable_pi_apply (⟨i₀ - 1, by omega⟩ : Fin (n + 1))).comp measurable_fst))
      (measurable_from_top.comp (hlow.comp measurable_snd)) measurable_const
  have hF_bdd : ∀ z u, |F z u| ≤ (n + 1 : ℝ) := fun z u ↦ by
    dsimp only [F]; split_ifs
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast lowSumBlockLength_le (liftFinSeq u) i₀ (n + 1) 1
    · rw [abs_zero]; positivity
  have hLHS_eq :
      (quantEvent ΔHat X i₀ ζ).indicator (fun ω ↦ (lowSumBlockLength (liftFinSeq
        (concomitantVec (fun k ↦ ΔHat (X k ω)) (fun k ↦ driftVar π₀ πHat ℓ c (X k ω) (Y k ω))))
        i₀ (n + 1) 1 : ℝ)) =
        fun ω ↦ F (orderedScoreVec (fun k ↦ Z k ω))
          (concomitantVec (fun k ↦ Z k ω) (fun k ↦ U k ω)) := by
    ext ω; dsimp only [F]; by_cases hω : ω ∈ quantEvent ΔHat X i₀ ζ
    · rw [Set.indicator_of_mem hω, ite_eq_left_iff.mpr fun hn ↦
        absurd ((mem_quantEvent_iff ΔHat X hi1 hiN ζ ω).mp hω) hn]
    · rw [Set.indicator_of_notMem hω, ite_eq_right_iff.mpr fun h ↦
        absurd ((mem_quantEvent_iff ΔHat X hi1 hiN ζ ω).mpr h) hω]
  rw [hLHS_eq, integral_concomitants_eq_of_bound P Z hZ U hU hind_ZU ν hident_ZU F hF_meas hF_bdd]
  let μZ := P.map (fun ω ↦ orderedScoreVec (fun k ↦ Z k ω))
  have _ : IsProbabilityMeasure μZ := (Measure.isProbabilityMeasure_map_iff
    (measurable_orderedScoreVec.comp (measurable_pi_iff.mpr hZ)).aemeasurable).mpr inferInstance
  have hU₀_int : Integrable U₀ P := Integrable.of_bound hU₀.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_driftVar_le_one π₀ πHat ℓ c (X₀ ω) (Y₀ ω))
  have hce_coords := ae_forall_integral_piEvalKernel_eq_of_condExp P Z hZ hZ₀ hU₀ rfl hZ_ident
    measurable_id hU₀_int (by rw [hν_fst]; exact hμW) hce
  have hae_drift := ae_forall_of_ae_map_orderedScoreVec P Z hZ (ν.map Prod.fst) hZ_ident
    (by rw [hν_fst]; exact hdrift)
  have hae_Ioc_fst : ∀ᵐ z₀ ∂(ν.map Prod.fst), z₀ ∈ Set.Ioc (0 : ℝ) 1 := by
    have _ : NullSingletonClass (P.map Z₀) := nullSingletonClass_of_isAtomless hatomless
    rw [hν_fst]
    filter_upwards [show ∀ᵐ z₀ ∂(P.map Z₀), z₀ ≠ 0 by simp [ae_iff],
      (ae_map_iff hZ₀.aemeasurable (measurableSet_Icc (a := (0 : ℝ)) (b := 1))).mpr
        (Eventually.of_forall fun ω ↦ hΔ01 (X₀ ω))] with z₀ hz0 ⟨h1, h2⟩
    exact ⟨lt_of_le_of_ne h1 hz0.symm, h2⟩
  have hae_bdd_fst : ∀ᵐ z₀ ∂(ν.map Prod.fst), ∀ᵐ u ∂κ z₀, u ∈ Set.Icc (-1 : ℝ) 1 := by
    have hdisint : (ν.map Prod.fst) ⊗ₘ κ = ν := by
      have h := compProd_map_condDistrib (μ := ν)
        measurable_fst.aemeasurable measurable_snd.aemeasurable
      rwa [show (fun a : ℝ × ℝ ↦ (a.1, a.2)) = id from rfl, Measure.map_id] at h
    have hae_ν : ∀ᵐ p ∂ν, p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_map_iff (hZ₀.prodMk hU₀).aemeasurable (measurableSet_Icc.preimage measurable_snd)]
      exact Eventually.of_forall fun ω ↦ abs_le.mp (abs_driftVar_le_one π₀ πHat ℓ c (X₀ ω) (Y₀ ω))
    rw [← hdisint] at hae_ν; exact Measure.ae_ae_of_ae_compProd hae_ν
  let B : ℝ := 16 / (constLambdaW c_W ζ β) ^ 2 * Real.log (n + 1 : ℝ) +
    2 / constLambdaW c_W ζ β + 2
  have hae_bound : ∀ᵐ z ∂μZ, (∫ u, F z u ∂(Measure.pi fun j ↦ κ (z j))) ≤ B := by
    filter_upwards [hce_coords, hae_drift,
      ae_forall_of_ae_map_orderedScoreVec P Z hZ (ν.map Prod.fst) hZ_ident hae_Ioc_fst,
      ae_forall_of_ae_map_orderedScoreVec P Z hZ (ν.map Prod.fst) hZ_ident hae_bdd_fst,
      ae_strictMono_map_orderedScoreVec P Z hZ (hind_ZU.comp (fun _ p ↦ p.1)
        (fun _ ↦ measurable_fst)) (ν.map Prod.fst) hZ_ident]
      with z hce_z hdrift_z hIoc_z hbdd_z hmono_z
    by_cases hq : ζ ≤ z ⟨i₀ - 1, by omega⟩
    · rw [show (fun u : Fin (n + 1) → ℝ ↦ F z u) =
          fun u ↦ (lowSumBlockLength (liftFinSeq u) i₀ (n + 1) 1 : ℝ) by ext u; simp [F, hq]]
      let πz : Measure (Fin (n + 1) → ℝ) := Measure.pi fun j ↦ κ (z j)
      have hlam : 0 < constLambdaW c_W ζ β := constLambdaW_pos hcW hζ
      have hbdd_pi : ∀ k : Fin (n + 1), ∀ᵐ u ∂πz, u k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
        have hmap : πz.map (fun u : Fin (n + 1) → ℝ ↦ u k) = κ (z k) := by
          dsimp only [πz]; rw [← piEvalKernel_apply κ (Fin (n + 1)) z, piEvalKernel_map_eval]
        exact ae_of_ae_map (measurable_pi_apply k).aemeasurable (hmap ▸ hbdd_z k)
      have hmean_pi : ∀ k : Fin (n + 1), i₀ ≤ (k : ℕ) + 1 →
          constLambdaW c_W ζ β ≤ ∫ u, u k ∂πz := fun k hk ↦ by
        have hzk_ge : ζ ≤ z k := hq.trans (hmono_z.monotone
          (show (⟨i₀ - 1, by omega⟩ : Fin (n + 1)) ≤ k by change i₀ - 1 ≤ (k : ℕ); omega))
        have hmul : constLambdaW c_W ζ β ≤ c_W * (z k) ^ β := by
          rw [constLambdaW_def]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hζ.le hzk_ge hβ) hcW.le
        have hce_k := hce_z k; rw [piEvalKernel_apply] at hce_k
        exact (hmul.trans (hdrift_z k (hIoc_z k))).trans_eq hce_k.symm
      simpa [B, Nat.cast_add, Nat.cast_one] using integral_lowSumBlockLength_le_fin πz
        (fun k u ↦ u k) (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
        measurable_pi_apply hbdd_pi hi1 hlam hmean_pi zero_le_one hN
    · rw [show (fun u : Fin (n + 1) → ℝ ↦ F z u) = fun _ ↦ 0 by ext u; simp [F, hq], integral_zero]
      have hlam : 0 < constLambdaW c_W ζ β := constLambdaW_pos hcW hζ
      have hlog : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg (by linarith)
      dsimp only [B]; positivity
  have hint_prod : Integrable (Function.uncurry F) (μZ ⊗ₘ piEvalKernel κ (Fin (n + 1))) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (n + 1 : ℝ)
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hF_bdd p.1 p.2)
  have hint_outer : Integrable (fun z ↦ ∫ u, F z u ∂(Measure.pi fun j ↦ κ (z j))) μZ := by
    simpa only [piEvalKernel_apply] using
      ((Measure.integrable_compProd_iff hint_prod.aestronglyMeasurable).mp hint_prod).2.congr
        (Eventually.of_forall fun z ↦ integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg]; dsimp only [F]
          split_ifs <;> positivity))
  exact (integral_mono_ae hint_outer (integrable_const B) hae_bound).trans_eq (by simp [B])

end DeterministicAndDisintegration

section MainTheorems

private theorem tendsto_pow_mul_exp_neg_mul_zero (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-a * (n : ℝ))) Filter.atTop (𝓝 0) := by
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).const_mul (a⁻¹ ^ k)
  rw [mul_zero] at h2; refine h2.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
  rw [← mul_assoc, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul,
    neg_mul]

private theorem tendsto_succ_mul_exp_neg_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * Real.exp (-a * (n + 1 : ℝ))) Filter.atTop (𝓝 0) :=
  ((tendsto_pow_mul_exp_neg_mul_zero 1 ha).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [pow_one, Nat.cast_add, Nat.cast_one]

private theorem eventually_neg_half_mul_add_one_le_zero {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in Filter.atTop, -(κ / 2) * (n + 1 : ℝ) + 1 ≤ 0 := by
  refine (((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
    (by linarith : 0 < κ / 2)).eventually_ge_atTop 1).mono fun n hn ↦ ?_
  dsimp only [Function.comp_apply] at hn; rw [Nat.cast_add, Nat.cast_one] at hn; linarith

private theorem tendsto_rem_sum_zero {c₀ κ ξ : ℝ} (hc₀ : 0 < c₀) (hκ : 0 < κ) (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * Real.exp (-c₀ * (n + 1 : ℝ) / 6) +
        (n + 2 : ℝ) * Real.exp (-κ ^ 2 * (n + 1 : ℝ) / 2) +
        (n + 2 : ℝ) * ((n + 1 : ℝ) * Real.exp (-(n : ℝ) * ξ ^ 2 / 2))) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * Real.exp (-c₀ * (n + 1 : ℝ) / 6)) atTop (𝓝 0) :=
    (tendsto_succ_mul_exp_neg_zero (by positivity : 0 < c₀ / 6)).congr fun n ↦ by ring_nf
  have ht2 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) * Real.exp (-κ ^ 2 * (n + 1 : ℝ) / 2))
      atTop (𝓝 0) := by
    have hdom := (tendsto_succ_mul_exp_neg_zero (by positivity : 0 < κ ^ 2 / 2)).const_mul 2
    rw [mul_zero] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
      (fun _ ↦ by positivity) fun n ↦ ?_
    rw [show -κ ^ 2 * (n + 1 : ℝ) / 2 = -(κ ^ 2 / 2) * (n + 1 : ℝ) by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have ht3 : Tendsto (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 1 : ℝ) * Real.exp (-(n : ℝ) * ξ ^ 2 / 2))) atTop (𝓝 0) := by
    have hdom := (tendsto_pow_mul_exp_neg_mul_zero 2 (by positivity : 0 < ξ ^ 2 / 2)).const_mul 6
    rw [mul_zero] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ by positivity) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [show -(n : ℝ) * ξ ^ 2 / 2 = -(ξ ^ 2 / 2) * (n : ℝ) by ring, ← mul_assoc]
    calc ((n : ℝ) + 2) * ((n : ℝ) + 1) * Real.exp (-(ξ ^ 2 / 2) * (n : ℝ))
        ≤ (3 * (n : ℝ)) * (2 * (n : ℝ)) * Real.exp (-(ξ ^ 2 / 2) * (n : ℝ)) := by
          gcongr <;> linarith
      _ = 6 * ((n : ℝ) ^ 2 * Real.exp (-(ξ ^ 2 / 2) * (n : ℝ))) := by ring
  simpa using (ht1.add ht2).add ht3

private theorem prob_compl_startEvent_fin_le {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → 𝒳)
    (hX : ∀ i, Measurable (X i)) (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (πHat : 𝒳 → 𝒜) (hπHat : Measurable πHat) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c ε : ℝ) (hps : P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} < ε) (n : ℕ) :
    P.real (startEvent πHat ℓ c ε (ε - P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)})
      (fun k : Fin (n + 1) ↦ X k.val) (fun k : Fin (n + 1) ↦ Y k.val))ᶜ ≤
      Real.exp (-(ε - P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)}) ^ 2 * (n + 1 : ℝ) / 2) := by
  let κ := ε - P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)}
  have hmean_s : ∀ k : Fin (n + 1),
      ∫ ω, fallbackViolInd πHat ℓ c (X k.val ω) (Y k.val ω) ∂P ≤ ε - κ := fun k ↦ by
    simp_rw [fallbackViolInd_def]
    rw [integral_violInd_eq P πHat ℓ c (measurable_policy_loss hπHat hℓ (hX k.val) (hY k.val)),
      prob_policy_loss_eq_zero P X hX Y hY hident πHat hπHat ℓ hℓ c k.val]; dsimp [κ]; linarith
  have hm_fb : Measurable (fun p : 𝒳 × 𝒴 ↦ fallbackViolInd πHat ℓ c p.1 p.2) := by
    simp_rw [fallbackViolInd_def]
    exact measurable_violInd hπHat hℓ c measurable_fst measurable_snd
  have hind_s : iIndepFun
      (fun (k : Fin (n + 1)) ω ↦ fallbackViolInd πHat ℓ c (X k.val ω) (Y k.val ω)) P :=
    (hindep.precomp Fin.val_injective).comp (fun _ p ↦ fallbackViolInd πHat ℓ c p.1 p.2)
      (fun _ ↦ hm_fb)
  simpa [Nat.cast_add, Nat.cast_one] using prob_compl_startEvent_le P πHat ℓ c ε
    (sub_pos.mpr hps).le (fun k ↦ X k.val) (fun k ↦ Y k.val)
    (fun k ↦ hm_fb.comp ((hX k.val).prodMk (hY k.val))) hind_s hmean_s

/-- Explicit asymptotic bound for $\mathbb{E}[K]$ (`thm:EK-log`) with the constants
$C_1(\lambda_W)$ and $C_2(\lambda_W)$ from Appendix C.1 (`app:constants`). -/
theorem expected_rankInstability_le_eventually {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → 𝒳)
    (hX : ∀ i, Measurable (X i)) (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π₀ πHat : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπHat : Measurable πHat) (ΔHat : 𝒳 → ℝ)
    (hΔ : Measurable ΔHat) (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1) (ℓ : 𝒜 → 𝒴 → ℝ)
    (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) (hatomless : IsAtomless (P.map (fun ω ↦ ΔHat (X 0 ω))))
    (hps : P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} < ε)
    (hp0 : ε < P.real {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)}) (μW : ℝ → ℝ)
    (hμW : AEMeasurable μW (P.map (fun ω ↦ ΔHat (X 0 ω))))
    (hce : P[fun ω ↦ driftVar π₀ πHat ℓ c (X 0 ω) (Y 0 ω) |
      MeasurableSpace.comap (fun ω ↦ ΔHat (X 0 ω)) inferInstance] =ᵐ[P]
        fun ω ↦ μW (ΔHat (X 0 ω))) (c_W β : ℝ) (hcW : 0 < c_W) (hβ : 0 ≤ β)
    (hdrift : ∀ᵐ z ∂(P.map (fun ω ↦ ΔHat (X 0 ω))), z ∈ Set.Ioc (0 : ℝ) 1 → c_W * z ^ β ≤ μW z)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hζ_prob : P.real {ω | ΔHat (X 0 ω) < ζ} ≤
      constC0 (ε - P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)}) / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∫ ω, (rankInstability π₀ πHat ΔHat ℓ c
        (fun k : Fin (n + 1) ↦ X k.val ω) (fun k : Fin (n + 1) ↦ Y k.val ω) ε : ℝ) ∂P ≤
        constC1 (constLambdaW c_W ζ β) * Real.log (n + 1 : ℝ) +
          constC2 (constLambdaW c_W ζ β) := by
  let ps := P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)}
  let p0 := P.real {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)}
  let κ := ε - ps; let ξ := p0 - ε; let c₀ := constC0 κ; let lamW := constLambdaW c_W ζ β
  have hε0 : 0 < ε := lt_of_le_of_lt measureReal_nonneg hps
  have hε1 : ε < 1 := lt_of_lt_of_le hp0 measureReal_le_one
  have hκ : 0 < κ := sub_pos.mpr hps; have hξ : 0 < ξ := sub_pos.mpr hp0
  have hc₀ : 0 < c₀ := constC0_pos hκ
  have hc₀_le : c₀ ≤ 1 / 4 := by
    have : 0 ≤ ps := measureReal_nonneg; rw [show c₀ = κ / 4 from rfl]; linarith
  have hev_rem := (tendsto_rem_sum_zero hc₀ hκ hξ).eventually (ge_mem_nhds one_pos)
  have h1 := eventually_atTop.mpr ⟨interiorRankThresh ε ξ, fun _ hm ↦ hm.trans (Nat.le_succ _)⟩
  have h2 := eventually_atTop.mpr ⟨lowSumThresh lamW, fun _ hm ↦ hm.trans (Nat.le_succ _)⟩
  have h4 : ∀ᶠ n : ℕ in atTop, c₀ * (n + 1 : ℝ) + 1 < κ * (n + 1 : ℝ) / 2 - 2 + ε := by
    refine (((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      hc₀).eventually_gt_atTop (3 - ε)).mono fun n hn ↦ ?_
    dsimp only [Function.comp_apply] at hn; rw [Nat.cast_add, Nat.cast_one] at hn
    have : c₀ * (n + 1 : ℝ) = κ * (n + 1 : ℝ) / 4 := by rw [show c₀ = κ / 4 from rfl]; ring
    linarith
  filter_upwards [hev_rem, h1, h2, h4] with n hrem hn_int hn_lowSum hn_c₀
  let Xn : Fin (n + 1) → Ω → 𝒳 := fun k ↦ X k.val; let Yn : Fin (n + 1) → Ω → 𝒴 := fun k ↦ Y k.val
  have hXn : ∀ k, Measurable (Xn k) := fun k ↦ hX k.val
  have hYn : ∀ k, Measurable (Yn k) := fun k ↦ hY k.val
  have hind_fin : iIndepFun (fun k ω ↦ (Xn k ω, Yn k ω)) P := hindep.precomp Fin.val_injective
  have hnoatom_fin := nullSingletonClass_delta_fin P X hX Y hY hident ΔHat hΔ hatomless n
  let i₀ := Nat.ceil (c₀ * (n + 1 : ℝ))
  have hi1 : 1 ≤ i₀ := Nat.ceil_pos.mpr (by positivity)
  have hiN : i₀ ≤ n + 1 := Nat.ceil_le.mpr (by rw [Nat.cast_add, Nat.cast_one]; nlinarith)
  have hi₀_lt : (i₀ : ℝ) < κ * (n + 1 : ℝ) / 2 - 2 + ε :=
    (Nat.ceil_lt_add_one (by positivity)).trans hn_c₀
  let E_start := startEvent πHat ℓ c ε κ Xn Yn; let E_int := allInteriorEvent π₀ ℓ c ε ξ Xn Yn
  let E_quant := quantEvent ΔHat Xn i₀ ζ
  let K : Ω → ℕ := fun ω ↦ rankInstability π₀ πHat ΔHat ℓ c (fun k ↦ Xn k ω) (fun k ↦ Yn k ω) ε
  let M : Ω → ℕ := fun ω ↦ lowSumBlockLength (liftFinSeq (concomitantVec (fun k ↦ ΔHat (Xn k ω))
    (fun k ↦ driftVar π₀ πHat ℓ c (Xn k ω) (Yn k ω)))) i₀ (n + 1) 1
  have hind_Δ : iIndepFun (fun k ω ↦ ΔHat (Xn k ω)) P :=
    hind_fin.comp (fun _ p ↦ ΔHat p.1) (fun _ ↦ hΔ.comp measurable_fst)
  have hae_le : ∀ᵐ ω ∂P, (K ω : ℝ) ≤ E_quant.indicator (fun ω ↦ (M ω : ℝ)) ω +
      E_quantᶜ.indicator (fun _ ↦ (n + 1 : ℝ)) ω + E_startᶜ.indicator (fun _ ↦ (n + 2 : ℝ)) ω +
      E_intᶜ.indicator (fun _ ↦ (n + 2 : ℝ)) ω := by
    filter_upwards [ae_injective_and_mem_Ioc_of_iIndepFun P ΔHat Xn
      (fun k ↦ hΔ.comp (hXn k)) hΔ01 hind_Δ hnoatom_fin] with ω ⟨hinj, hIoc⟩
    have hq_nn : 0 ≤ E_quant.indicator (fun ω ↦ (M ω : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) ω
    have hqc_nn : 0 ≤ E_quantᶜ.indicator (fun _ ↦ (n + 1 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    have hs_nn : 0 ≤ E_startᶜ.indicator (fun _ ↦ (n + 2 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    have hi_nn : 0 ≤ E_intᶜ.indicator (fun _ ↦ (n + 2 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    by_cases hsi : ω ∈ E_start ∧ ω ∈ E_int
    · have hKM : (K ω : ℝ) ≤ (M ω : ℝ) := by
        dsimp only [K, M]; exact_mod_cast rankInstability_le_lowSumBlockLength_on_events π₀ πHat
          ΔHat ℓ c ε κ ξ hε0 hε1 hξ hi1 hn_int hi₀_lt (fun k ↦ Xn k ω) (fun k ↦ Yn k ω) hinj hIoc
          (by simpa [Nat.cast_add, Nat.cast_one] using
            (mem_startEvent_iff πHat ℓ c ε κ Xn Yn ω).mp hsi.1)
          ((mem_allInteriorEvent_iff π₀ ℓ c ε ξ Xn Yn ω).mp hsi.2)
      have hM_real : (M ω : ℝ) ≤ (n + 1 : ℝ) := by
        dsimp only [M]; exact_mod_cast lowSumBlockLength_le _ i₀ (n + 1) 1
      by_cases hq : ω ∈ E_quant
      · rw [Set.indicator_of_mem (s := E_quant) hq]; linarith
      · rw [Set.indicator_of_mem (s := E_quantᶜ) hq]; linarith
    · have hK_le : (K ω : ℝ) ≤ (n + 2 : ℝ) := by
        dsimp only [K]; exact_mod_cast rankInstability_le_add_two π₀ πHat ΔHat ℓ c _ _ ε
      by_cases hs : ω ∈ E_start
      · rw [Set.indicator_of_mem (s := E_intᶜ) (fun h ↦ hsi ⟨hs, h⟩)]; linarith
      · rw [Set.indicator_of_mem (s := E_startᶜ) hs]; linarith
  have hK_int := integrable_rankInstability P π₀ πHat hπ₀ hπHat ΔHat hΔ hΔ01 ℓ hℓ c ε n
    Xn hXn Yn hYn hind_fin hnoatom_fin
  have hE_start_m := measurableSet_startEvent πHat ℓ c ε κ Xn Yn fun k ↦ by
    simp_rw [fallbackViolInd_def]; exact measurable_violInd hπHat hℓ c (hXn k) (hYn k)
  have hE_int_m := measurableSet_allInteriorEvent π₀ ℓ c ε ξ Xn Yn fun k ↦ by
    simp_rw [baselineViolInd_def]; exact measurable_violInd hπ₀ hℓ c (hXn k) (hYn k)
  have hE_quant_m := measurableSet_quantEvent ΔHat Xn (fun k ↦ hΔ.comp (hXn k)) i₀ ζ
  have hM_meas : Measurable (fun ω ↦ (M ω : ℝ)) := measurable_from_top.comp
    (measurable_lowSumBlockLength_fin (fun k ω ↦ concomitantVec (fun j ↦ ΔHat (Xn j ω))
        (fun j ↦ driftVar π₀ πHat ℓ c (Xn j ω) (Yn j ω)) k)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_concomitantVec_comp
        (fun j ↦ hΔ.comp (hXn j)) (fun j ↦ measurable_driftVar hπ₀ hπHat hℓ c (hXn j) (hYn j))))
      i₀ 1)
  have hqM_int : Integrable (E_quant.indicator (fun ω ↦ (M ω : ℝ))) P :=
    Integrable.of_bound (hM_meas.indicator hE_quant_m).aestronglyMeasurable (n + 1 : ℝ)
      (Eventually.of_forall fun ω ↦ by
        by_cases hq : ω ∈ E_quant
        · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) ω),
            Set.indicator_of_mem hq]; exact_mod_cast lowSumBlockLength_le _ i₀ (n + 1) 1
        · rw [Set.indicator_of_notMem hq, norm_zero]; positivity)
  have hqc_int := (integrable_const (μ := P) (n + 1 : ℝ)).indicator hE_quant_m.compl
  have hs_int := (integrable_const (μ := P) (n + 2 : ℝ)).indicator hE_start_m.compl
  have hi_int := (integrable_const (μ := P) (n + 2 : ℝ)).indicator hE_int_m.compl
  have h12 : Integrable (fun ω ↦ E_quant.indicator (fun ω ↦ (M ω : ℝ)) ω +
      E_quantᶜ.indicator (fun _ ↦ (n + 1 : ℝ)) ω) P := hqM_int.add hqc_int
  have h123 : Integrable (fun ω ↦ E_quant.indicator (fun ω ↦ (M ω : ℝ)) ω +
      E_quantᶜ.indicator (fun _ ↦ (n + 1 : ℝ)) ω +
      E_startᶜ.indicator (fun _ ↦ (n + 2 : ℝ)) ω) P := h12.add hs_int
  have hmono_int : ∫ ω, (K ω : ℝ) ∂P ≤ (∫ ω, E_quant.indicator (fun ω ↦ (M ω : ℝ)) ω ∂P) +
      (n + 1 : ℝ) * P.real E_quantᶜ + (n + 2 : ℝ) * P.real E_startᶜ +
      (n + 2 : ℝ) * P.real E_intᶜ := by
    refine (integral_mono_ae hK_int (h123.add hi_int) hae_le).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add h123 hi_int, integral_add h12 hs_int, integral_add hqM_int hqc_int,
      integral_const_indicator P hE_quant_m.compl, integral_const_indicator P hE_start_m.compl,
      integral_const_indicator P hE_int_m.compl]
  have hq_exp := integral_quantEvent_lowSumBlockLength_le P π₀ πHat hπ₀ hπHat ΔHat hΔ hΔ01
    ℓ hℓ c (X 0) (hX 0) (Y 0) (hY 0) hatomless n Xn hXn Yn hYn hind_fin
    (fun k ↦ hident k.val) μW hμW hce c_W β hcW hβ hdrift hi1 hiN hζ hn_lowSum
  have hstart_prob := prob_compl_startEvent_fin_le P X hX Y hY hindep hident πHat hπHat ℓ hℓ c ε
    hps n
  have hm_bl : Measurable (fun p : 𝒳 × 𝒴 ↦ baselineViolInd π₀ ℓ c p.1 p.2) := by
    simp_rw [baselineViolInd_def]; exact measurable_violInd hπ₀ hℓ c measurable_fst measurable_snd
  have hint_prob : P.real E_intᶜ ≤ (n + 1 : ℝ) * Real.exp (-(n : ℝ) * ξ ^ 2 / 2) :=
    prob_compl_allInteriorEvent_le P π₀ ℓ c ε hξ.le (interiorRankThresh_spec hξ hn_int).1 Xn Yn
      (fun k ↦ hm_bl.comp ((hXn k).prodMk (hYn k)))
      ((hind_fin.comp (fun _ p ↦ baselineViolInd π₀ ℓ c p.1 p.2) fun _ ↦ hm_bl)) fun k ↦ by
        simp_rw [baselineViolInd_def]
        rw [integral_violInd_eq P π₀ ℓ c (measurable_policy_loss hπ₀ hℓ (hXn k) (hYn k)),
          prob_policy_loss_eq_zero P X hX Y hY hident π₀ hπ₀ ℓ hℓ c k.val]
        dsimp only [ξ, p0]; linarith
  have hquant_prob : P.real E_quantᶜ ≤ Real.exp (-c₀ * (n + 1 : ℝ) / 6) := by
    have hζ_all : ∀ k : Fin (n + 1), P.real {ω | ΔHat (Xn k ω) < ζ} ≤ c₀ / 2 := fun k ↦ by
      have hmk : Measurable (fun ω ↦ ΔHat (Xn k ω)) := hΔ.comp (hXn k)
      have hm0 : Measurable (fun ω ↦ ΔHat (X 0 ω)) := hΔ.comp (hX 0)
      rw [Measure.real_def,
        show {ω | ΔHat (Xn k ω) < ζ} = (fun ω ↦ ΔHat (Xn k ω)) ⁻¹' Set.Iio ζ from rfl,
        ← Measure.map_apply hmk measurableSet_Iio,
        show (fun ω ↦ ΔHat (Xn k ω)) = fun ω ↦ ΔHat (X k.val ω) from rfl,
        map_delta_eq_zero P X hX Y hY hident ΔHat hΔ k.val,
        Measure.map_apply hm0 measurableSet_Iio, ← Measure.real_def]
      exact hζ_prob
    simpa [E_quant, Nat.cast_add, Nat.cast_one] using prob_compl_quantEvent_le P ΔHat Xn
      (fun k ↦ hΔ.comp (hXn k)) hind_Δ hi1 hiN hc₀.le
      (by simpa [Nat.cast_add, Nat.cast_one] using Nat.le_ceil (c₀ * ((n : ℝ) + 1))) hζ_all
  calc ∫ ω, (K ω : ℝ) ∂P
        ≤ (∫ ω, E_quant.indicator (fun ω ↦ (M ω : ℝ)) ω ∂P) + (n + 1 : ℝ) * P.real E_quantᶜ +
            (n + 2 : ℝ) * P.real E_startᶜ + (n + 2 : ℝ) * P.real E_intᶜ := hmono_int
    _ ≤ (16 / lamW ^ 2 * Real.log (n + 1 : ℝ) + 2 / lamW + 2) +
          (n + 1 : ℝ) * Real.exp (-c₀ * (n + 1 : ℝ) / 6) +
          (n + 2 : ℝ) * Real.exp (-κ ^ 2 * (n + 1 : ℝ) / 2) +
          (n + 2 : ℝ) * ((n + 1 : ℝ) * Real.exp (-(n : ℝ) * ξ ^ 2 / 2)) := by gcongr
    _ ≤ (constC1 lamW * Real.log (n + 1 : ℝ) + constC2 lamW - 1) + 1 := by
        rw [constC1_def, constC2_def]; linarith
    _ = constC1 lamW * Real.log (n + 1 : ℝ) + constC2 lamW := by ring

/-- **Bound on $\mathbb{E}[K]$** (`thm:EK-log`): under i.i.d.\ observations, atomless scores in
$[0, 1]$, strict endpoint gaps, and the polynomial conditional drift condition
$\mu_W(z) \ge c_W z^\beta$, there exist $C_1, C_2 > 0$ independent of $n$ such that
$\mathbb{E}[K] \le C_1 \log(n + 1) + C_2$ for every $n \in \mathbb{N}$. -/
theorem expected_rankInstability_le {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π₀ πHat : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπHat : Measurable πHat) (ΔHat : 𝒳 → ℝ)
    (hΔ : Measurable ΔHat) (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1) (ℓ : 𝒜 → 𝒴 → ℝ)
    (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) (hatomless : IsAtomless (P.map (fun ω ↦ ΔHat (X 0 ω))))
    (hps : P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} < ε)
    (hp0 : ε < P.real {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)}) (μW : ℝ → ℝ)
    (hμW : AEMeasurable μW (P.map (fun ω ↦ ΔHat (X 0 ω))))
    (hce : P[fun ω ↦ driftVar π₀ πHat ℓ c (X 0 ω) (Y 0 ω) |
      MeasurableSpace.comap (fun ω ↦ ΔHat (X 0 ω)) inferInstance] =ᵐ[P]
        fun ω ↦ μW (ΔHat (X 0 ω))) (c_W β : ℝ) (hcW : 0 < c_W) (hβ : 0 ≤ β)
    (hdrift : ∀ᵐ z ∂(P.map (fun ω ↦ ΔHat (X 0 ω))), z ∈ Set.Ioc (0 : ℝ) 1 → c_W * z ^ β ≤ μW z) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, ∫ ω, (rankInstability π₀ πHat ΔHat ℓ c
        (fun k : Fin (n + 1) ↦ X k.val ω) (fun k : Fin (n + 1) ↦ Y k.val ω) ε : ℝ) ∂P ≤
        C₁ * Real.log (n + 1 : ℝ) + C₂ := by
  obtain ⟨ζ, hζ, hζ_prob⟩ := exists_zeta_prob_lt P (X 0) ΔHat (hΔ.comp (hX 0)) hΔ01
    hatomless (constC0_pos (sub_pos.mpr hps))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (expected_rankInstability_le_eventually P X hX Y hY hindep
    hident π₀ πHat hπ₀ hπHat ΔHat hΔ hΔ01 ℓ hℓ c ε hatomless hps hp0 μW hμW hce c_W β hcW hβ
    hdrift hζ hζ_prob)
  let lamW := constLambdaW c_W ζ β; have hlamW : 0 < lamW := constLambdaW_pos hcW hζ
  refine ⟨constC1 lamW, max (constC2 lamW) (N₀ + 2 : ℝ), constC1_pos hlamW,
    lt_of_lt_of_le (constC2_pos hlamW) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hN₀ n hn).trans (add_le_add_right (le_max_left _ _) _)
  · have hnN : n ≤ N₀ := (not_le.mp hn).le
    have hint_le : ∫ ω, (rankInstability π₀ πHat ΔHat ℓ c (fun k : Fin (n + 1) ↦ X k.val ω)
        (fun k : Fin (n + 1) ↦ Y k.val ω) ε : ℝ) ∂P ≤ (N₀ + 2 : ℝ) :=
      (integral_mono (integrable_rankInstability P π₀ πHat hπ₀ hπHat ΔHat hΔ hΔ01 ℓ hℓ c ε n
          (fun k ↦ X k.val) (fun k ↦ hX k.val) (fun k ↦ Y k.val) (fun k ↦ hY k.val)
          (hindep.precomp Fin.val_injective)
          (nullSingletonClass_delta_fin P X hX Y hY hident ΔHat hΔ hatomless n))
        (integrable_const (N₀ + 2 : ℝ)) fun ω ↦ by
          exact_mod_cast
            (rankInstability_le_add_two π₀ πHat ΔHat ℓ c _ _ ε).trans (by omega)).trans_eq
        (by simp)
    linarith [le_max_right (constC2 lamW) (N₀ + 2 : ℝ),
      mul_nonneg (constC1_pos hlamW).le
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ (n + 1 : ℝ)))]

/-- Explicit asymptotic risk control bound (`cor:beta-logn-over-n`) with constant
$C_3(\lambda_W) = 3 C_1(\lambda_W)$ from Appendix C.1 (`app:constants`). -/
theorem expected_violationLoss_le_eventually {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → 𝒳)
    (hX : ∀ i, Measurable (X i)) (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π₀ πHat : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπHat : Measurable πHat) (ΔHat : 𝒳 → ℝ)
    (hΔ : Measurable ΔHat) (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1) (ℓ : 𝒜 → 𝒴 → ℝ)
    (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) (hatomless : IsAtomless (P.map (fun ω ↦ ΔHat (X 0 ω))))
    (hps : P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} < ε)
    (hp0 : ε < P.real {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)}) (μW : ℝ → ℝ)
    (hμW : AEMeasurable μW (P.map (fun ω ↦ ΔHat (X 0 ω))))
    (hce : P[fun ω ↦ driftVar π₀ πHat ℓ c (X 0 ω) (Y 0 ω) |
      MeasurableSpace.comap (fun ω ↦ ΔHat (X 0 ω)) inferInstance] =ᵐ[P]
        fun ω ↦ μW (ΔHat (X 0 ω))) (c_W β : ℝ) (hcW : 0 < c_W) (hβ : 0 ≤ β)
    (hdrift : ∀ᵐ z ∂(P.map (fun ω ↦ ΔHat (X 0 ω))), z ∈ Set.Ioc (0 : ℝ) 1 → c_W * z ^ β ≤ μW z)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hζ_prob : P.real {ω | ΔHat (X 0 ω) < ζ} ≤
      constC0 (ε - P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)}) / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∫ ω, violationLoss π₀ πHat ΔHat ℓ c (selectThreshold π₀ πHat ΔHat ℓ c
        (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε) (X n ω) (Y n ω) ∂P ≤
        ε + constC3 (constLambdaW c_W ζ β) * Real.log (n + 1 : ℝ) / (n + 1 : ℝ) := by
  let κ := ε - P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)}; let lamW := constLambdaW c_W ζ β
  have hε0 : 0 < ε := lt_of_le_of_lt measureReal_nonneg hps
  have hε1 : ε < 1 := lt_of_lt_of_le hp0 measureReal_le_one
  have hκ : 0 < κ := sub_pos.mpr hps; have hlamW : 0 < lamW := constLambdaW_pos hcW hζ
  have hev_K := expected_rankInstability_le_eventually P X hX Y hY hindep hident π₀ πHat hπ₀ hπHat
    ΔHat hΔ hΔ01 ℓ hℓ c ε hatomless hps hp0 μW hμW hce c_W β hcW hβ hdrift hζ hζ_prob
  have hev_exp : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ) * Real.exp (-κ ^ 2 * (n + 1 : ℝ) / 2) ≤ 1 :=
    ((tendsto_succ_mul_exp_neg_zero (by positivity : 0 < κ ^ 2 / 2)).congr
      fun n ↦ by ring_nf).eventually (ge_mem_nhds one_pos)
  have hev_log : ∀ᶠ n : ℕ in atTop, 1 + 2 * constC2 lamW ≤ constC1 lamW * Real.log (n + 1 : ℝ) :=
    (((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1))).const_mul_atTop (constC1_pos hlamW)).congr
      fun n ↦ by simp).eventually_ge_atTop (1 + 2 * constC2 lamW)
  filter_upwards [hev_K, eventually_neg_half_mul_add_one_le_zero hκ, hev_exp, hev_log]
    with n hEK hn_start hexp_le hlog_le
  rw [integral_violationLoss_selectThreshold_eq_avg P n X hX Y hY
    (exchangeableAt_of_iIndepFun P (fun i ω ↦ (X i ω, Y i ω))
      (fun i ↦ (hX i).prodMk (hY i)) hindep hident (n + 1)) π₀ πHat hπ₀ hπHat ΔHat hΔ ℓ hℓ c ε]
  let Xn : Fin (n + 1) → Ω → 𝒳 := fun k ↦ X k.val; let Yn : Fin (n + 1) → Ω → 𝒴 := fun k ↦ Y k.val
  have hXn : ∀ k, Measurable (Xn k) := fun k ↦ hX k.val
  have hYn : ∀ k, Measurable (Yn k) := fun k ↦ hY k.val
  have hind_fin : iIndepFun (fun k ω ↦ (Xn k ω, Yn k ω)) P := hindep.precomp Fin.val_injective
  have hnoatom_fin := nullSingletonClass_delta_fin P X hX Y hY hident ΔHat hΔ hatomless n
  have hstab := prop_stab_K_ae_of_iIndepFun P π₀ πHat ΔHat ℓ c Xn Yn ε
    (fun k ↦ hΔ.comp (hXn k)) hΔ01
    (hind_fin.comp (fun _ p ↦ ΔHat p.1) (fun _ ↦ hΔ.comp measurable_fst)) hnoatom_fin
  let E_start := startEvent πHat ℓ c ε κ Xn Yn
  let K : Ω → ℕ := fun ω ↦ rankInstability π₀ πHat ΔHat ℓ c (fun k ↦ Xn k ω) (fun k ↦ Yn k ω) ε
  let avgLoo : Ω → ℝ := fun ω ↦ (∑ i : Fin (n + 1), violationLoss π₀ πHat ΔHat ℓ c
    (selectThreshold π₀ πHat ΔHat ℓ c (fun k : Fin n ↦ X (i.succAbove k).val ω)
      (fun k : Fin n ↦ Y (i.succAbove k).val ω) ε) (X i.val ω) (Y i.val ω)) / ((n + 1 : ℕ) : ℝ)
  have hE_start_m := measurableSet_startEvent πHat ℓ c ε κ Xn Yn fun k ↦ by
    simp_rw [fallbackViolInd_def]; exact measurable_violInd hπHat hℓ c (hXn k) (hYn k)
  have hae_avg : avgLoo ≤ᵐ[P]
      fun ω ↦ ε + E_startᶜ.indicator (fun _ ↦ (1 : ℝ)) ω + 2 * (K ω : ℝ) / (n + 1 : ℝ) := by
    filter_upwards [hstab] with ω hω_stab
    let x := fun k : Fin (n + 1) ↦ Xn k ω; let y := fun k : Fin (n + 1) ↦ Yn k ω
    let τAug := selectThreshold π₀ πHat ΔHat ℓ c x y ε
    have haug_le : (∑ i : Fin (n + 1), violationLoss π₀ πHat ΔHat ℓ c τAug (x i) (y i)) /
        (n + 1 : ℝ) ≤ ε + E_startᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
      by_cases hs : ω ∈ E_start
      · rw [Set.indicator_of_notMem (not_not.mpr hs), add_zero]
        have hstart := (mem_startEvent_iff πHat ℓ c ε κ Xn Yn ω).mp hs
        rw [Nat.cast_add, Nat.cast_one] at hstart
        have hbump := bumpedEmpRisk_selectThreshold_le π₀ πHat ΔHat ℓ c x y ε
          (feasibleGrid_nonempty_of_augPartialSum_zero_le π₀ πHat ΔHat ℓ c ε x y
            (by rw [augPartialSum_zero_eq_startSum_add]; linarith))
        rw [bumpedEmpRisk_def, Nat.cast_add, Nat.cast_one] at hbump
        have hsum_bump := (div_le_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℝ) + 1)).mp hbump
        have hε1' : ε ≤ 1 := hε1.le; rw [mul_add, mul_one] at hsum_bump
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℝ))).mpr (by linarith)
      · rw [Set.indicator_of_mem (hs : ω ∈ E_startᶜ)]
        have hdiv : (∑ i : Fin (n + 1), violationLoss π₀ πHat ΔHat ℓ c τAug (x i) (y i)) /
            (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < (n + 1 : ℝ))).mpr <|
          (Finset.sum_le_sum fun i _ ↦ violationLoss_le_one _ _ _ _ _ _ _ _).trans_eq (by simp)
        linarith
    have hdiff_le : avgLoo ω - (∑ i : Fin (n + 1), violationLoss π₀ πHat ΔHat ℓ c τAug (x i) (y i))
        / (n + 1 : ℝ) ≤ 2 * (K ω : ℝ) / (n + 1 : ℝ) := by
      dsimp only [avgLoo]
      rw [Nat.cast_add, Nat.cast_one, ← sub_div, ← Finset.sum_sub_distrib, div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_abs_self _)
        (by positivity)).trans hω_stab
    linarith
  have hint_LHS : Integrable avgLoo P :=
    Integrable.div_const (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_violationLoss_selectThreshold P hπ₀ hπHat hΔ hℓ c ε
        (fun k ↦ hX (i.succAbove k).val) (fun k ↦ hY (i.succAbove k).val) (hX i.val) (hY i.val)) _
  have hint_sc := (integrable_const (μ := P) (1 : ℝ)).indicator hE_start_m.compl
  have hint_K : Integrable (fun ω ↦ 2 * (K ω : ℝ) / (n + 1 : ℝ)) P :=
    ((integrable_rankInstability P π₀ πHat hπ₀ hπHat ΔHat hΔ hΔ01 ℓ hℓ c ε n
      Xn hXn Yn hYn hind_fin hnoatom_fin).const_mul 2).div_const _
  have hint_12 : Integrable (fun ω ↦ ε + E_startᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const ε).add hint_sc
  have hmono_int : ∫ ω, avgLoo ω ∂P ≤
      ε + P.real E_startᶜ + 2 * (∫ ω, (K ω : ℝ) ∂P) / (n + 1 : ℝ) :=
    (integral_mono_ae hint_LHS (hint_12.add hint_K) hae_avg).trans_eq <| by
      dsimp only [Pi.add_apply]
      rw [integral_add hint_12 hint_K, integral_add (integrable_const ε) hint_sc,
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_indicator P hE_start_m.compl, one_mul, integral_div, integral_const_mul]
  have hN_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  calc ∫ ω, avgLoo ω ∂P
        ≤ ε + P.real E_startᶜ + 2 * (∫ ω, (K ω : ℝ) ∂P) / (n + 1 : ℝ) := hmono_int
    _ ≤ ε + 1 / (n + 1 : ℝ) +
          2 * (constC1 lamW * Real.log (n + 1 : ℝ) + constC2 lamW) / (n + 1 : ℝ) := by
        gcongr
        exact (prob_compl_startEvent_fin_le P X hX Y hY hindep hident πHat hπHat ℓ hℓ c ε
          hps n).trans ((le_div_iff₀ hN_pos).mpr (by simpa [mul_comm] using hexp_le))
    _ = ε + 2 * constC1 lamW * Real.log (n + 1 : ℝ) / (n + 1 : ℝ) +
          (1 + 2 * constC2 lamW) / (n + 1 : ℝ) := by ring
    _ ≤ ε + 2 * constC1 lamW * Real.log (n + 1 : ℝ) / (n + 1 : ℝ) +
          constC1 lamW * Real.log (n + 1 : ℝ) / (n + 1 : ℝ) := by gcongr
    _ = ε + constC3 lamW * Real.log (n + 1 : ℝ) / (n + 1 : ℝ) := by rw [constC3_def]; ring

/-- **Risk control from rank stability** (`cor:beta-logn-over-n`): under the assumptions of
Proposition `thm:EK-log`, there exists $C_3 > 0$ independent of $n$ such that for all sufficiently
large $n$, $\mathbb{E}[L(Z_{n+1}; \hat{\tau})] \le \varepsilon + C_3 \log(n+1) / (n+1)$. -/
theorem expected_violationLoss_le {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π₀ πHat : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπHat : Measurable πHat) (ΔHat : 𝒳 → ℝ)
    (hΔ : Measurable ΔHat) (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1) (ℓ : 𝒜 → 𝒴 → ℝ)
    (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) (hatomless : IsAtomless (P.map (fun ω ↦ ΔHat (X 0 ω))))
    (hps : P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} < ε)
    (hp0 : ε < P.real {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)}) (μW : ℝ → ℝ)
    (hμW : AEMeasurable μW (P.map (fun ω ↦ ΔHat (X 0 ω))))
    (hce : P[fun ω ↦ driftVar π₀ πHat ℓ c (X 0 ω) (Y 0 ω) |
      MeasurableSpace.comap (fun ω ↦ ΔHat (X 0 ω)) inferInstance] =ᵐ[P]
        fun ω ↦ μW (ΔHat (X 0 ω))) (c_W β : ℝ) (hcW : 0 < c_W) (hβ : 0 ≤ β)
    (hdrift : ∀ᵐ z ∂(P.map (fun ω ↦ ΔHat (X 0 ω))), z ∈ Set.Ioc (0 : ℝ) 1 → c_W * z ^ β ≤ μW z) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∫ ω, violationLoss π₀ πHat ΔHat ℓ c (selectThreshold π₀ πHat ΔHat ℓ c
        (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε) (X n ω) (Y n ω) ∂P ≤
        ε + C₃ * Real.log (n + 1 : ℝ) / (n + 1 : ℝ) := by
  obtain ⟨ζ, hζ, hζ_prob⟩ := exists_zeta_prob_lt P (X 0) ΔHat (hΔ.comp (hX 0)) hΔ01
    hatomless (constC0_pos (sub_pos.mpr hps))
  exact ⟨constC3 (constLambdaW c_W ζ β), constC3_pos (constLambdaW_pos hcW hζ),
    expected_violationLoss_le_eventually P X hX Y hY hindep hident π₀ πHat hπ₀ hπHat ΔHat hΔ
      hΔ01 ℓ hℓ c ε hatomless hps hp0 μW hμW hce c_W β hcW hβ hdrift hζ hζ_prob⟩

end MainTheorems

end

end Papers.arxiv_2605_06479
