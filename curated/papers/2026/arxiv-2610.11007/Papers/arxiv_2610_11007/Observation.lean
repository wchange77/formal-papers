module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2610_11007.Observation.Channel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transcript Identification under Censored Feedback

Formalizes parameter identification and non-identification from censored session transcripts under
a deterministic file design $(S_t)_{t \ge 0}$, from Section 4.1 ("What transcripts identify") and
Appendix C.2 of Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded Context for
LLM Agents: A Capacitated Assortment Model with Censored Feedback* (`arXiv:2610.11007v1`), proved
under standard Lean axioms.

## Main declarations

- `IsIdentifiedOn`, `isIdentifiedOn_iff`: parameter identification predicate under a fixed design.
- `relevanceProb_eq_of_obsLaw_eq`, `compliance_eq_of_obsLaw_eq`,
  `isIdentifiedOn_played_compliance`, `obsLaw_eq_of_played_compliance_eq`,
  `exists_compliance_ne_of_unplayed`: played-pair compliance identification and unplayed-pair
  non-identification.
- `posGainChannel`, `negGainChannel`, `complianceLaw_event_eq_of_posGain`,
  `complianceTest_alt_eq_null_image`, `complianceTest_power_eq_and_le_size_on`,
  `complianceTest_power_le_size_hasSharedDilution`, `complianceTest_power_le_size`: opposite-sign
  typed channels with identical compliance laws and the bound that no randomized compliance-only
  test of $r_i > 0$ against $r_i < 0$ has power exceeding its size.
- `singleton_product_eq_of_obsLaw_eq`, `exists_load_ne_of_singleton_design`,
  `exists_intrinsic_ne_of_singleton_design`, `exists_intrinsic_ne_of_singleton_design_nonconst`,
  `exists_intrinsic_and_curve_ne_of_singleton_design`, `constantCurveSharedDilutionModel`,
  `constantCurveChannel`, `constantCurveChannel_intrinsic_identified`,
  `within_file_ratio_eq_of_obsLaw_eq`: singleton product $\theta_i g(a_i)$, singleton-design
  non-identification, constant-curve boundary counterexample, and within-file $\theta_i/\theta_j$.
- `dilution_ratio_eq_of_obsLaw_eq`, `load_eq_of_obsLaw_eq`,
  `fileLoad_eq_of_tiedLoads_obsLaw_eq`: dilution ratio $g(A(S) + a_i) / g(A(S))$, stepwise $a_i$
  identification, and tied-loads $A(S)$ identification.
- `harmRate_eq_of_obsLaw_eq`, `harmProb_pos_iff_of_obsLaw_eq`,
  `typed_harmProb_and_sign_eq_of_obsLaw_eq`, `isIdentifiedOn_typed_sign`,
  `exists_opposite_expectedGain_of_harmProb_mem_Ioo`, `exists_sign_expectedGain_ne`,
  `exists_abs_expectedGain_ne`: harm-rate $\eta h_i$, typed $\mathrm{sign}(r_i)$ identification,
  untyped sign non-identification, and universal $|r_i|$ non-identification.
- `isGapSighting`, `sightingRateUnit`, `obsLaw_marginal_of_never_played`,
  `obsLaw_sighting_map_eq_bernoulliMeasure`, `obsLaw_eq_of_never_played_gap_prod_eq`,
  `exists_gapRate_and_relevanceProb_ne_of_never_played`,
  `gapRate_and_relevanceProb_eq_one_of_never_played`, `relevanceProb_eq_zero_of_never_played`,
  `exists_gapRate_ne_of_relevanceProb_eq_zero_never_played`, `unitSightingChannel`,
  `zeroRelevanceChannel`, `neverPlayOneDesign_boundary_counterexamples`,
  `common_gapRate_and_relevanceProb_eq_of_obsLaw_eq`: never-played $\mathrm{Bern}(\delta_i p_i)$
  sighting law, interior non-identification, boundary counterexamples, and common-$\delta$ bridge
  identification.

## Source correspondence

- Narrative summary of transcript identification: Section 4.1 (`\label{sec:setup}`,
  `\label{ass:feedback}`, "What transcripts identify").
- Identification definition and main theorem: Appendix C.2 (`\label{app:ident}`, Theorem C.5
  `\label{thm:ident}` parts (a)–(e)).

## Formalization notes

Two boundary cases in Theorem C.5 (`\label{thm:ident}`) require explicit domain qualifications
reflected in the formal statements below:

1. In Theorem C.5(b), under a singleton design $(|S_t| \le 1)$, $a_i$ is never identified for any
   shared-dilution curve $g$ (`exists_load_ne_of_singleton_design`), and $\theta_i$ is unidentified
   when $g$ varies over valid dilution curves (`exists_intrinsic_and_curve_ne_of_singleton_design`)
   or when a fixed known curve $g$ takes a value distinct from $g(a_i)$ on $(0, \infty)$
   (`exists_intrinsic_ne_of_singleton_design`). For the fixed constant curve $g \equiv 1$ on
   $[0, \infty)$, however, $\theta_i g(a_i) = \theta_i$ uniquely identifies $\theta_i$ whenever
   $\{i\}$ is played with $p_i > 0$ (`constantCurveChannel_intrinsic_identified`).
2. In Theorem C.5(e), for an instruction $i$ never played, the scaling argument separating neither
   $\delta_i$ nor $p_i$ from $\delta_i p_i$ holds on the interior $0 < \delta_i p_i < 1$
   (`exists_gapRate_and_relevanceProb_ne_of_never_played`). At $\delta_i p_i = 1$, the bounds
   $\delta_i \in (0, 1]$ and $p_i \in [0, 1]$ force $\delta_i = 1$ and $p_i = 1$ uniquely
   (`gapRate_and_relevanceProb_eq_one_of_never_played`, `unitSightingChannel`), while at $p_i = 0$
   ($\delta_i p_i = 0$), $\delta_i > 0$ forces $p_i = 0$ uniquely
   (`relevanceProb_eq_zero_of_never_played`, `zeroRelevanceChannel`) while leaving $\delta_i$
   unidentified (`exists_gapRate_ne_of_relevanceProb_eq_zero_never_played`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2610_11007

/-! ### Identification Predicate -/

/-- A parameter `f : FeedbackChannel → α` is identified on a channel class `C` under `design` if
any two channels in `C` with the same observation law agree on `f`. -/
def IsIdentifiedOn {α : Type*} (C : Set FeedbackChannel) (design : ℕ → Finset ℕ)
    (f : FeedbackChannel → α) : Prop :=
  ∀ ϖ ∈ C, ∀ ϖ' ∈ C, obsLaw ϖ design = obsLaw ϖ' design → f ϖ = f ϖ'

/-- Definitional characterization of `IsIdentifiedOn`. -/
@[simp]
theorem isIdentifiedOn_iff {α : Type*} (C : Set FeedbackChannel) (design : ℕ → Finset ℕ)
    (f : FeedbackChannel → α) :
    IsIdentifiedOn C design f ↔
      ∀ ϖ ∈ C, ∀ ϖ' ∈ C, obsLaw ϖ design = obsLaw ϖ' design → f ϖ = f ϖ' := by
  unfold IsIdentifiedOn; rfl

/-! ### Part (a): Played Compliance Identification and Value-Blind Compliance Testing -/

/-- Relevance probability $p_i$ is identified whenever instruction $i$ is loaded in session $t$. -/
theorem relevanceProb_eq_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel} {design : ℕ → Finset ℕ}
    {t i : ℕ} (hi : i ∈ design t) (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    ϖ.relevanceProb i = ϖ'.relevanceProb i :=
  (((obsLaw_eq_iff ϖ ϖ' design).mp heq t i).1 hi).1

/-- For a played instruction $i \in S_t$ with $p_i > 0$, equal observation laws imply equal
relevance probabilities $p_i$ and equal compliances $q_i(S_t)$. -/
theorem compliance_eq_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel} {design : ℕ → Finset ℕ}
    {t i : ℕ} (hi : i ∈ design t) (hp : 0 < ϖ.relevanceProb i)
    (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    ϖ.relevanceProb i = ϖ'.relevanceProb i ∧
      ϖ.compliance (design t) i = ϖ'.compliance (design t) i := by
  obtain ⟨hpEq, hpqEq, _⟩ := (((obsLaw_eq_iff ϖ ϖ' design).mp heq) t i).1 hi
  exact ⟨hpEq, mul_left_cancel₀ hp.ne' (by simpa [← hpEq] using hpqEq)⟩

/-- On the class of channels with $p_i > 0$, the compliance $q_i(S_t)$ of any played instruction
$i \in S_t$ is identified under `design`. -/
theorem isIdentifiedOn_played_compliance {design : ℕ → Finset ℕ} {t i : ℕ} (hi : i ∈ design t) :
    IsIdentifiedOn {ϖ | 0 < ϖ.relevanceProb i} design (fun ϖ ↦ ϖ.compliance (design t) i) := by
  rw [isIdentifiedOn_iff]; exact fun _ hϖ _ _ heq ↦ (compliance_eq_of_obsLaw_eq hi hϖ heq).2

/-- Two channels that share $(p, h, \eta, \delta)$ and agree on compliance on all played pairs
$(S_t, i)$ with $i \in S_t$ induce the same observation law. -/
theorem obsLaw_eq_of_played_compliance_eq {ϖ ϖ' : FeedbackChannel} {design : ℕ → Finset ℕ}
    (hp : ϖ.relevanceProb = ϖ'.relevanceProb) (hh : ϖ.harmProb = ϖ'.harmProb)
    (hη : ϖ.harmFlagRate = ϖ'.harmFlagRate) (hδ : ϖ.gapRate = ϖ'.gapRate)
    (hq : ∀ t, ∀ i ∈ design t, ϖ.compliance (design t) i = ϖ'.compliance (design t) i) :
    obsLaw ϖ design = obsLaw ϖ' design := by
  rw [obsLaw_eq_iff, sameObservableRates_def]; intro t i
  refine ⟨fun hi ↦ ?_, fun _ ↦ by simp [hp, hδ]⟩
  have hqi := hq t i hi; simp [hp, hh, hη, hqi]

/-- If $(S, i)$ is never played as a loaded instruction ($i \in S_t \implies S_t \ne S$), then for
every channel `ϖ` there exists `ϖ'` with the same observation law and $q_i'(S) \ne q_i(S)$. -/
theorem exists_compliance_ne_of_unplayed (ϖ : FeedbackChannel) {design : ℕ → Finset ℕ}
    {S : Finset ℕ} {i : ℕ} (hUnplayed : ∀ t, i ∈ design t → design t ≠ S) :
    ∃ ϖ' : FeedbackChannel,
      obsLaw ϖ design = obsLaw ϖ' design ∧ ϖ'.compliance S i ≠ ϖ.compliance S i := by
  classical
  let alt : ℝ := if ϖ.compliance S i = 0 then 1 else 0
  have halt0 : 0 ≤ alt := by dsimp [alt]; split_ifs <;> norm_num
  have halt1 : alt ≤ 1 := by dsimp [alt]; split_ifs <;> norm_num
  have haltNe : alt ≠ ϖ.compliance S i := by
    dsimp [alt]; split_ifs with h0; exacts [by linarith, Ne.symm h0]
  let ϖ' : FeedbackChannel :=
    { ϖ with
      compliance := fun T j ↦ if T = S ∧ j = i then alt else ϖ.compliance T j
      compliance_nonneg := fun T j ↦ by split_ifs; exacts [halt0, ϖ.compliance_nonneg T j]
      compliance_le_one := fun T j ↦ by split_ifs; exacts [halt1, ϖ.compliance_le_one T j] }
  refine ⟨ϖ', obsLaw_eq_of_played_compliance_eq rfl rfl rfl rfl ?_, by simpa [ϖ'] using haltNe⟩
  intro t j hj
  have hNot : ¬(design t = S ∧ j = i) := by rintro ⟨rfl, rfl⟩; exact hUnplayed t hj rfl
  exact (ite_eq_right_iff.mpr fun h ↦ (hNot h).elim).symm

/-- Typed modification of `ϖ` keeping $(p, q, \eta, \delta)$ fixed while setting $r_i = 1 > 0$ and
$r_j = -1 < 0$ for all $j \ne i$. -/
def posGainChannel (ϖ : FeedbackChannel) (i : ℕ) : FeedbackChannel :=
  { ϖ with
    harmProb := fun j ↦ if j = i then 0 else 1, gainPos := fun _ ↦ 1, lossNeg := fun _ ↦ 1
    harmProb_nonneg := fun _ ↦ by split_ifs <;> norm_num
    harmProb_le_one := fun _ ↦ by split_ifs <;> norm_num
    gainPos_nonneg := fun _ ↦ zero_le_one, lossNeg_nonneg := fun _ ↦ zero_le_one }

/-- Typed modification of `ϖ` keeping $(p, q, \eta, \delta)$ fixed while setting $r_i = -1 < 0$ and
$r_j = 1 > 0$ for all $j \ne i$. -/
def negGainChannel (ϖ : FeedbackChannel) (i : ℕ) : FeedbackChannel :=
  { ϖ with
    harmProb := fun j ↦ if j = i then 1 else 0, gainPos := fun _ ↦ 1, lossNeg := fun _ ↦ 1
    harmProb_nonneg := fun _ ↦ by split_ifs <;> norm_num
    harmProb_le_one := fun _ ↦ by split_ifs <;> norm_num
    gainPos_nonneg := fun _ ↦ zero_le_one, lossNeg_nonneg := fun _ ↦ zero_le_one }

/-- Expected gain of `posGainChannel ϖ i` at `i` equals `1`. -/
@[simp]
theorem posGainChannel_expectedGain_self (ϖ : FeedbackChannel) (i : ℕ) :
    (posGainChannel ϖ i).expectedGain i = 1 := by
  rw [FeedbackChannel.expectedGain_def]; simp [posGainChannel]

/-- Expected gain of `posGainChannel ϖ i` at any `j ≠ i` equals `-1`. -/
theorem posGainChannel_expectedGain_ne (ϖ : FeedbackChannel) {i j : ℕ} (hji : j ≠ i) :
    (posGainChannel ϖ i).expectedGain j = -1 := by
  rw [FeedbackChannel.expectedGain_def]; simp [posGainChannel, hji]

/-- Expected gain of `negGainChannel ϖ i` at `i` equals `-1`. -/
@[simp]
theorem negGainChannel_expectedGain_self (ϖ : FeedbackChannel) (i : ℕ) :
    (negGainChannel ϖ i).expectedGain i = -1 := by
  rw [FeedbackChannel.expectedGain_def]; simp [negGainChannel]

/-- Expected gain of `negGainChannel ϖ i` at any `j ≠ i` equals `1`. -/
theorem negGainChannel_expectedGain_ne (ϖ : FeedbackChannel) {i j : ℕ} (hji : j ≠ i) :
    (negGainChannel ϖ i).expectedGain j = 1 := by
  rw [FeedbackChannel.expectedGain_def]; simp [negGainChannel, hji]

/-- `posGainChannel ϖ i` satisfies the typed-instruction condition. -/
theorem posGainChannel_isTyped (ϖ : FeedbackChannel) (i : ℕ) : (posGainChannel ϖ i).IsTyped := by
  rw [FeedbackChannel.isTyped_def]; intro j; by_cases hji : j = i <;> simp [posGainChannel, hji]

/-- `negGainChannel ϖ i` satisfies the typed-instruction condition. -/
theorem negGainChannel_isTyped (ϖ : FeedbackChannel) (i : ℕ) : (negGainChannel ϖ i).IsTyped := by
  rw [FeedbackChannel.isTyped_def]; intro j; by_cases hji : j = i <;> simp [negGainChannel, hji]

/-- `posGainChannel ϖ i` preserves any shared-dilution structure of `ϖ`. -/
theorem posGainChannel_hasSharedDilution {ϖ : FeedbackChannel} {θ a : ℕ → ℝ} {g : ℝ → ℝ}
    (hSD : ϖ.HasSharedDilution θ a g) (i : ℕ) :
    (posGainChannel ϖ i).HasSharedDilution θ a g := by
  rw [FeedbackChannel.hasSharedDilution_def] at hSD ⊢; exact hSD

/-- `negGainChannel ϖ i` preserves any shared-dilution structure of `ϖ`. -/
theorem negGainChannel_hasSharedDilution {ϖ : FeedbackChannel} {θ a : ℕ → ℝ} {g : ℝ → ℝ}
    (hSD : ϖ.HasSharedDilution θ a g) (i : ℕ) :
    (negGainChannel ϖ i).HasSharedDilution θ a g := by
  rw [FeedbackChannel.hasSharedDilution_def] at hSD ⊢; exact hSD

/-- `posGainChannel ϖ i` induces the same compliance-only law as `ϖ` under every design. -/
@[simp]
theorem complianceLaw_posGainChannel (ϖ : FeedbackChannel) (i : ℕ) (design : ℕ → Finset ℕ) :
    complianceLaw (posGainChannel ϖ i) design = complianceLaw ϖ design :=
  complianceLaw_eq_of_eq (posGainChannel ϖ i) ϖ design (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- `negGainChannel ϖ i` induces the same compliance-only law as `ϖ` under every design. -/
@[simp]
theorem complianceLaw_negGainChannel (ϖ : FeedbackChannel) (i : ℕ) (design : ℕ → Finset ℕ) :
    complianceLaw (negGainChannel ϖ i) design = complianceLaw ϖ design :=
  complianceLaw_eq_of_eq (negGainChannel ϖ i) ϖ design (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Every measurable `[0, 1]`-valued test is integrable under `complianceLaw ϖ design`. -/
theorem integrable_of_measurable_unitInterval_complianceLaw (ϖ : FeedbackChannel)
    (design : ℕ → Finset ℕ) {ϕ : (ℕ × ℕ → Bool × Bool) → ℝ} (hϕMeas : Measurable ϕ)
    (hϕ0 : ∀ ω, 0 ≤ ϕ ω) (hϕ1 : ∀ ω, ϕ ω ≤ 1) :
    Integrable ϕ (complianceLaw ϖ design) := by
  refine Integrable.of_bound hϕMeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hϕ0 ω)]; exact hϕ1 ω

/-- For any compliance event `E` and class `C` closed under `negGainChannel · i`, every
positive-gain `ϖ₁ ∈ C` matches the event probability of an opposite-sign `ϖ₀ ∈ C`. -/
theorem complianceLaw_event_eq_of_posGain {C : Set FeedbackChannel} {i : ℕ}
    (hClosed : ∀ ϖ ∈ C, negGainChannel ϖ i ∈ C) (design : ℕ → Finset ℕ)
    (E : Set (ℕ × ℕ → Bool × Bool)) {ϖ₁ : FeedbackChannel} (hϖ₁ : ϖ₁ ∈ C)
    (hPos : 0 < ϖ₁.expectedGain i) :
    ∃ ϖ₀ ∈ C, ϖ₀.expectedGain i < 0 ∧ ϖ₁.expectedGain i * ϖ₀.expectedGain i < 0 ∧
      complianceLaw ϖ₁ design E = complianceLaw ϖ₀ design E := by
  refine ⟨negGainChannel ϖ₁ i, hClosed ϖ₁ hϖ₁, by simp, by simpa using hPos, ?_⟩
  rw [complianceLaw_negGainChannel]

/-- When `C` is closed under both `posGainChannel · i` and `negGainChannel · i`, the set of
compliance-test rejection probabilities over $\{r_i > 0\}$ equals that over $\{r_i < 0\}$. -/
theorem complianceTest_alt_eq_null_image {C : Set FeedbackChannel} {i : ℕ}
    (hClosedPos : ∀ ϖ ∈ C, posGainChannel ϖ i ∈ C)
    (hClosedNeg : ∀ ϖ ∈ C, negGainChannel ϖ i ∈ C)
    (design : ℕ → Finset ℕ) (ϕ : (ℕ × ℕ → Bool × Bool) → ℝ) :
    (fun ϖ ↦ ∫ ω, ϕ ω ∂complianceLaw ϖ design) '' {ϖ ∈ C | 0 < ϖ.expectedGain i} =
      (fun ϖ ↦ ∫ ω, ϕ ω ∂complianceLaw ϖ design) '' {ϖ ∈ C | ϖ.expectedGain i < 0} := by
  ext y; constructor
  · rintro ⟨ϖ₁, ⟨hϖ₁, _⟩, rfl⟩
    refine ⟨negGainChannel ϖ₁ i, ⟨hClosedNeg ϖ₁ hϖ₁, by simp⟩, ?_⟩
    dsimp only; rw [complianceLaw_negGainChannel]
  · rintro ⟨ϖ₀, ⟨hϖ₀, _⟩, rfl⟩
    refine ⟨posGainChannel ϖ₀ i, ⟨hClosedPos ϖ₀ hϖ₀, by simp⟩, ?_⟩
    dsimp only; rw [complianceLaw_posGainChannel]

/-- On any class `C` closed under `negGainChannel · i`, any randomized compliance-only test `ϕ` of
$r_i > 0$ against $r_i < 0$ has rejection probability at `ϖ₁ ∈ C` equal to that at an
opposite-sign `ϖ₀ ∈ C`, hence power at most its size `α`. -/
theorem complianceTest_power_eq_and_le_size_on {C : Set FeedbackChannel} {i : ℕ}
    (hClosed : ∀ ϖ ∈ C, negGainChannel ϖ i ∈ C) {design : ℕ → Finset ℕ}
    {ϕ : (ℕ × ℕ → Bool × Bool) → ℝ} (hϕMeas : Measurable ϕ)
    (hϕ0 : ∀ ω, 0 ≤ ϕ ω) (hϕ1 : ∀ ω, ϕ ω ≤ 1) {α : ℝ}
    (hSize : ∀ ϖ₀ ∈ C, ϖ₀.expectedGain i < 0 → ∫ ω, ϕ ω ∂complianceLaw ϖ₀ design ≤ α)
    {ϖ₁ : FeedbackChannel} (hϖ₁ : ϖ₁ ∈ C) (hPos : 0 < ϖ₁.expectedGain i) :
    (∃ ϖ₀ ∈ C, ϖ₀.expectedGain i < 0 ∧ ϖ₁.expectedGain i * ϖ₀.expectedGain i < 0 ∧
      Integrable ϕ (complianceLaw ϖ₁ design) ∧ Integrable ϕ (complianceLaw ϖ₀ design) ∧
      ∫ ω, ϕ ω ∂complianceLaw ϖ₁ design = ∫ ω, ϕ ω ∂complianceLaw ϖ₀ design) ∧
    ∫ ω, ϕ ω ∂complianceLaw ϖ₁ design ≤ α := by
  have hInt₁ := integrable_of_measurable_unitInterval_complianceLaw ϖ₁ design hϕMeas hϕ0 hϕ1
  let ϖ₀ := negGainChannel ϖ₁ i
  have hϖ₀Mem : ϖ₀ ∈ C := hClosed ϖ₁ hϖ₁
  have hϖ₀Neg : ϖ₀.expectedGain i < 0 := by simp [ϖ₀]
  have hOpp : ϖ₁.expectedGain i * ϖ₀.expectedGain i < 0 := mul_neg_of_pos_of_neg hPos hϖ₀Neg
  have hInt₀ := integrable_of_measurable_unitInterval_complianceLaw ϖ₀ design hϕMeas hϕ0 hϕ1
  have hEq : ∫ ω, ϕ ω ∂complianceLaw ϖ₁ design = ∫ ω, ϕ ω ∂complianceLaw ϖ₀ design := by
    rw [show complianceLaw ϖ₀ design = complianceLaw ϖ₁ design from
      complianceLaw_negGainChannel ϖ₁ i design]
  exact ⟨⟨ϖ₀, hϖ₀Mem, hϖ₀Neg, hOpp, hInt₁, hInt₀, hEq⟩,
    hEq.trans_le (hSize ϖ₀ hϖ₀Mem hϖ₀Neg)⟩

/-- Under shared dilution, no randomized compliance-only test of $r_i > 0$ against $r_i < 0$ has
power exceeding its size on $\{r_i > 0\}$. -/
theorem complianceTest_power_le_size_hasSharedDilution {θ a : ℕ → ℝ} {g : ℝ → ℝ} {i : ℕ}
    {design : ℕ → Finset ℕ} {ϕ : (ℕ × ℕ → Bool × Bool) → ℝ} (hϕMeas : Measurable ϕ)
    (hϕ0 : ∀ ω, 0 ≤ ϕ ω) (hϕ1 : ∀ ω, ϕ ω ≤ 1) {α : ℝ}
    (hSize : ∀ ϖ₀ : FeedbackChannel, ϖ₀.HasSharedDilution θ a g → ϖ₀.expectedGain i < 0 →
      ∫ ω, ϕ ω ∂complianceLaw ϖ₀ design ≤ α)
    {ϖ₁ : FeedbackChannel} (hSD : ϖ₁.HasSharedDilution θ a g) (hPos : 0 < ϖ₁.expectedGain i) :
    (∃ ϖ₀ : FeedbackChannel, ϖ₀.HasSharedDilution θ a g ∧ ϖ₀.expectedGain i < 0 ∧
      ϖ₁.expectedGain i * ϖ₀.expectedGain i < 0 ∧
      ∫ ω, ϕ ω ∂complianceLaw ϖ₁ design = ∫ ω, ϕ ω ∂complianceLaw ϖ₀ design) ∧
    ∫ ω, ϕ ω ∂complianceLaw ϖ₁ design ≤ α := by
  obtain ⟨⟨ϖ₀, h0SD, h0Neg, hOpp, _, _, hEq⟩, hLe⟩ :=
    complianceTest_power_eq_and_le_size_on (C := {ϖ | ϖ.HasSharedDilution θ a g})
      (fun _ h ↦ negGainChannel_hasSharedDilution h i)
      hϕMeas hϕ0 hϕ1 (fun ϖ₀ h0 hNeg ↦ hSize ϖ₀ h0 hNeg) hSD hPos
  exact ⟨⟨ϖ₀, h0SD, h0Neg, hOpp, hEq⟩, hLe⟩

/-- Across all feedback channels, no randomized compliance-only test of $r_i > 0$ against
$r_i < 0$ has power exceeding its size on $\{r_i > 0\}$. -/
theorem complianceTest_power_le_size {i : ℕ} {design : ℕ → Finset ℕ}
    {ϕ : (ℕ × ℕ → Bool × Bool) → ℝ} (hϕMeas : Measurable ϕ)
    (hϕ0 : ∀ ω, 0 ≤ ϕ ω) (hϕ1 : ∀ ω, ϕ ω ≤ 1) {α : ℝ}
    (hSize : ∀ ϖ₀ : FeedbackChannel, ϖ₀.expectedGain i < 0 →
      ∫ ω, ϕ ω ∂complianceLaw ϖ₀ design ≤ α)
    {ϖ₁ : FeedbackChannel} (hPos : 0 < ϖ₁.expectedGain i) :
    (∃ ϖ₀ : FeedbackChannel, ϖ₀.expectedGain i < 0 ∧
      ϖ₁.expectedGain i * ϖ₀.expectedGain i < 0 ∧
      ∫ ω, ϕ ω ∂complianceLaw ϖ₁ design = ∫ ω, ϕ ω ∂complianceLaw ϖ₀ design) ∧
    ∫ ω, ϕ ω ∂complianceLaw ϖ₁ design ≤ α := by
  obtain ⟨⟨ϖ₀, _, h0Neg, hOpp, _, _, hEq⟩, hLe⟩ :=
    complianceTest_power_eq_and_le_size_on (C := Set.univ) (fun _ _ ↦ trivial)
      hϕMeas hϕ0 hϕ1 (fun ϖ₀ _ hNeg ↦ hSize ϖ₀ hNeg) trivial hPos
  exact ⟨⟨ϖ₀, h0Neg, hOpp, hEq⟩, hLe⟩

/-! ### Part (b): Singleton Product, Singleton Non-Identification, and Within-File Ratio -/

/-- Playing the singleton file $\{i\}$ when $p_i > 0$ identifies $\theta_i g(a_i)$. -/
theorem singleton_product_eq_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel} {θ a θ' a' : ℕ → ℝ}
    {g g' : ℝ → ℝ} {design : ℕ → Finset ℕ} {t i : ℕ} (ht : design t = {i})
    (hp : 0 < ϖ.relevanceProb i) (hSD : ϖ.HasSharedDilution θ a g)
    (hSD' : ϖ'.HasSharedDilution θ' a' g') (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    θ i * g (a i) = θ' i * g' (a' i) := by
  have hi : i ∈ design t := ht ▸ Finset.mem_singleton_self i
  have hq := (compliance_eq_of_obsLaw_eq hi hp heq).2
  rwa [ht, FeedbackChannel.compliance_singleton_of_hasSharedDilution hSD i,
    FeedbackChannel.compliance_singleton_of_hasSharedDilution hSD' i] at hq

private lemma rescaleSingletonChannel_spec (ϖ : FeedbackChannel) (θ a : ℕ → ℝ)
    (g g' : ℝ → ℝ) (i : ℕ) (x : ℝ) (hx : 0 < x)
    (hSD : ϖ.HasSharedDilution θ a g)
    (hg'Pos : ∀ y, 0 ≤ y → 0 < g' y) (hg'Le : ∀ y, 0 ≤ y → g' y ≤ 1)
    (hg'Anti : AntitoneOn g' (Set.Ici 0)) (hg'0 : g' 0 = 1)
    {design : ℕ → Finset ℕ} (hSing : ∀ t, (design t).card ≤ 1) :
    let a' : ℕ → ℝ := fun j ↦ if j = i then x else a j
    let θ' : ℕ → ℝ := fun j ↦ if j = i then θ i * g (a i) / g' x else θ j * g (a j) / g' (a j)
    ∃ ϖ' : FeedbackChannel,
      ϖ'.HasSharedDilution θ' a' g' ∧ obsLaw ϖ design = obsLaw ϖ' design := by
  intro a' θ'
  have ha'Pos : ∀ j, 0 < a' j := fun j ↦ by dsimp [a']; split_ifs; exacts [hx, hSD.2.1 j]
  have hθ'Pos : ∀ j, 0 < θ' j := fun j ↦ by
    dsimp [θ']; split_ifs
    · exact div_pos (mul_pos (hSD.1 i) (hSD.2.2.1 (a i) (hSD.2.1 i).le)) (hg'Pos x hx.le)
    · exact div_pos (mul_pos (hSD.1 j) (hSD.2.2.1 (a j) (hSD.2.1 j).le))
        (hg'Pos (a j) (hSD.2.1 j).le)
  have hSingEq : ∀ j, θ' j * g' (a' j) = θ j * g (a j) := fun j ↦ by
    dsimp [θ', a']; by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; exact div_mul_cancel₀ _ (hg'Pos x hx.le).ne'
    · simp only [hji, ↓reduceIte]; exact div_mul_cancel₀ _ (hg'Pos (a j) (hSD.2.1 j).le).ne'
  let ϖ' : FeedbackChannel :=
    { ϖ with
      compliance := fun S j ↦ if j ∈ S then θ' j * g' (∑ k ∈ S, a' k) else 0
      compliance_nonneg := fun S j ↦ by
        split_ifs with hj
        · exact mul_nonneg (hθ'Pos j).le
            (hg'Pos _ (Finset.sum_nonneg fun k _ ↦ (ha'Pos k).le)).le
        · exact le_rfl
      compliance_le_one := fun S j ↦ by
        split_ifs with hj
        · have hleSum : a' j ≤ ∑ k ∈ S, a' k :=
            Finset.single_le_sum (fun k _ ↦ (ha'Pos k).le) hj
          have hCurve : g' (∑ k ∈ S, a' k) ≤ g' (a' j) :=
            hg'Anti (ha'Pos j).le (Finset.sum_nonneg fun k _ ↦ (ha'Pos k).le) hleSum
          exact (mul_le_mul_of_nonneg_left hCurve (hθ'Pos j).le).trans
            ((hSingEq j).trans_le (hSD.2.2.2.2.2.2.1 j).le)
        · exact zero_le_one }
  have hSD' : ϖ'.HasSharedDilution θ' a' g' := by
    rw [FeedbackChannel.hasSharedDilution_def]
    refine ⟨hθ'Pos, ha'Pos, hg'Pos, hg'Le, hg'Anti, hg'0, fun j ↦ ?_, fun S j hj ↦ ?_⟩
    · rw [hSingEq j]; exact hSD.2.2.2.2.2.2.1 j
    · simp [ϖ', θ', a', hj]
  refine ⟨ϖ', hSD', obsLaw_eq_of_played_compliance_eq rfl rfl rfl rfl fun t j hj ↦ ?_⟩
  have htEq : design t = {j} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun k hk ↦
      Finset.card_le_one.mp (hSing t) k hk j hj⟩
  rw [htEq, FeedbackChannel.compliance_singleton_of_hasSharedDilution hSD j,
    FeedbackChannel.compliance_singleton_of_hasSharedDilution hSD' j, hSingEq j]

/-- Under any singleton design ($|S_t| \le 1$ for all $t$) and any shared-dilution curve $g$,
the attention load $a_i$ is never identified, even when $g$ is known. -/
theorem exists_load_ne_of_singleton_design {ϖ : FeedbackChannel} {θ a : ℕ → ℝ} {g : ℝ → ℝ}
    {design : ℕ → Finset ℕ} (hSing : ∀ t, (design t).card ≤ 1)
    (hSD : ϖ.HasSharedDilution θ a g) (i : ℕ) :
    ∃ (ϖ' : FeedbackChannel) (θ' a' : ℕ → ℝ),
      ϖ'.HasSharedDilution θ' a' g ∧ obsLaw ϖ design = obsLaw ϖ' design ∧ a' i ≠ a i := by
  have hx : 0 < a i + 1 := by linarith [hSD.2.1 i]
  obtain ⟨ϖ', hSD', hLaw⟩ := rescaleSingletonChannel_spec ϖ θ a g g i (a i + 1) hx hSD
    hSD.2.2.1 hSD.2.2.2.1 hSD.2.2.2.2.1 hSD.2.2.2.2.2.1 hSing
  exact ⟨ϖ', _, _, hSD', hLaw, by simp⟩

/-- Under any singleton design ($|S_t| \le 1$ for all $t$) and known shared-dilution curve $g$,
$\theta_i$ is not identified whenever $g(x) \ne g(a_i)$ for some $x > 0$. -/
theorem exists_intrinsic_ne_of_singleton_design {ϖ : FeedbackChannel} {θ a : ℕ → ℝ} {g : ℝ → ℝ}
    {design : ℕ → Finset ℕ} (hSing : ∀ t, (design t).card ≤ 1)
    (hSD : ϖ.HasSharedDilution θ a g) (i : ℕ) {x : ℝ} (hx : 0 < x) (hgx : g x ≠ g (a i)) :
    ∃ (ϖ' : FeedbackChannel) (θ' a' : ℕ → ℝ),
      ϖ'.HasSharedDilution θ' a' g ∧ obsLaw ϖ design = obsLaw ϖ' design ∧ θ' i ≠ θ i := by
  obtain ⟨ϖ', hSD', hLaw⟩ := rescaleSingletonChannel_spec ϖ θ a g g i x hx hSD
    hSD.2.2.1 hSD.2.2.2.1 hSD.2.2.2.2.1 hSD.2.2.2.2.2.1 hSing
  refine ⟨ϖ', _, _, hSD', hLaw, ?_⟩
  simp only [↓reduceIte]; intro hEq
  have hMul : θ i * g (a i) = θ i * g x := (div_eq_iff (hSD.2.2.1 x hx.le).ne').mp hEq
  exact hgx (mul_left_cancel₀ (hSD.1 i).ne' hMul).symm

/-- Under any singleton design ($|S_t| \le 1$) and known curve $g$ nonconstant on $(0, \infty)$,
$\theta_i$ is not identified. -/
theorem exists_intrinsic_ne_of_singleton_design_nonconst {ϖ : FeedbackChannel} {θ a : ℕ → ℝ}
    {g : ℝ → ℝ} {design : ℕ → Finset ℕ} (hSing : ∀ t, (design t).card ≤ 1)
    (hSD : ϖ.HasSharedDilution θ a g) (i : ℕ) (hNonconst : ∃ x > 0, ∃ y > 0, g x ≠ g y) :
    ∃ (ϖ' : FeedbackChannel) (θ' a' : ℕ → ℝ),
      ϖ'.HasSharedDilution θ' a' g ∧ obsLaw ϖ design = obsLaw ϖ' design ∧ θ' i ≠ θ i := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hNonconst
  by_cases hxa : g x = g (a i)
  · exact exists_intrinsic_ne_of_singleton_design hSing hSD i hy fun hya ↦ hxy (hxa.trans hya.symm)
  · exact exists_intrinsic_ne_of_singleton_design hSing hSD i hx hxa

/-- Under any singleton design ($|S_t| \le 1$), when $g$ varies over valid shared-dilution curves,
$\theta_i$ is never identified (even if $g \equiv 1$). -/
theorem exists_intrinsic_and_curve_ne_of_singleton_design {ϖ : FeedbackChannel} {θ a : ℕ → ℝ}
    {g : ℝ → ℝ} {design : ℕ → Finset ℕ} (hSing : ∀ t, (design t).card ≤ 1)
    (hSD : ϖ.HasSharedDilution θ a g) (i : ℕ) :
    ∃ (ϖ' : FeedbackChannel) (θ' a' : ℕ → ℝ) (g' : ℝ → ℝ),
      ϖ'.HasSharedDilution θ' a' g' ∧ obsLaw ϖ design = obsLaw ϖ' design ∧ θ' i ≠ θ i := by
  have hai : 0 < a i := hSD.2.1 i
  by_cases hg1 : g (a i) = 1
  · let g₂ : ℝ → ℝ := fun y ↦ 1 / (1 + max y 0)
    have hg₂Pos : ∀ y, 0 ≤ y → 0 < g₂ y := fun y hy ↦ by dsimp [g₂]; rw [max_eq_left hy]; positivity
    have hg₂Le : ∀ y, 0 ≤ y → g₂ y ≤ 1 := fun y hy ↦ by
      dsimp [g₂]; rw [max_eq_left hy]; exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hg₂Anti : AntitoneOn g₂ (Set.Ici 0) := fun u hu v hv huv ↦ by
      dsimp [g₂]; rw [max_eq_left (Set.mem_Ici.mp hu), max_eq_left (Set.mem_Ici.mp hv)]
      exact one_div_le_one_div_of_le (by linarith [Set.mem_Ici.mp hu]) (by linarith)
    obtain ⟨ϖ', hSD', hLaw⟩ := rescaleSingletonChannel_spec ϖ θ a g g₂ i (a i) hai hSD
      hg₂Pos hg₂Le hg₂Anti (by simp [g₂]) hSing
    refine ⟨ϖ', _, _, g₂, hSD', hLaw, ?_⟩
    simp only [↓reduceIte, hg1, mul_one, g₂, max_eq_left hai.le]
    have hSimp : θ i / (1 / (1 + a i)) = θ i * (1 + a i) := by field_simp
    rw [hSimp]; nlinarith [hSD.1 i]
  · obtain ⟨ϖ', hSD', hLaw⟩ := rescaleSingletonChannel_spec ϖ θ a g (fun _ ↦ 1) i (a i) hai hSD
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ le_rfl) antitoneOn_const rfl hSing
    refine ⟨ϖ', _, _, fun _ ↦ 1, hSD', hLaw, ?_⟩
    simp only [↓reduceIte, div_one]
    exact fun hEq ↦ hg1 (mul_left_cancel₀ (hSD.1 i).ne' (by linarith))

/-- Concrete `SharedDilutionModel` with constant dilution curve $g \equiv 1$, $\theta_i = 1/2$,
$a_i = 1$, and $p_i = 1/2$, witnessing the constant-curve boundary case in singleton designs. -/
noncomputable def constantCurveSharedDilutionModel : SharedDilutionModel :=
  { tokenCost := fun _ ↦ 1, cMin := 1, relevanceProb := fun _ ↦ 1 / 2
    conditionalGain := fun _ ↦ 1, tokenPrice := 1, intrinsicCompliance := fun _ ↦ 1 / 2
    attentionLoad := fun _ ↦ 1, dilutionCurve := fun _ ↦ 1, cMin_pos := zero_lt_one
    cMin_le := fun _ ↦ le_rfl, tokenPrice_pos := zero_lt_one
    relevanceProb_nonneg := fun _ ↦ by norm_num, relevanceProb_le_one := fun _ ↦ by norm_num
    bddAbove_itemValue := ⟨1 / 2, by rintro _ ⟨_, rfl⟩; norm_num⟩
    intrinsicCompliance_pos := fun _ ↦ by norm_num, attentionLoad_pos := fun _ ↦ zero_lt_one
    dilutionCurve_pos := fun _ _ ↦ zero_lt_one, dilutionCurve_le_one := fun _ _ ↦ le_rfl
    dilutionCurve_antitone := antitoneOn_const, dilutionCurve_zero := rfl
    singleton_compliance_lt_one := fun _ ↦ by norm_num }

/-- Feedback channel induced by `constantCurveSharedDilutionModel` with typed helpful parameters. -/
noncomputable def constantCurveChannel : FeedbackChannel :=
  FeedbackChannel.ofSharedDilutionModel constantCurveSharedDilutionModel
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) 1 zero_lt_one le_rfl
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)

/-- Deterministic singleton design playing file $\{1\}$ in every session. -/
def singletonDesignOne : ℕ → Finset ℕ := fun _ ↦ {1}

/-- `constantCurveChannel` satisfies `HasSharedDilution` with $g \equiv 1$, while under
`singletonDesignOne` ($|S_t| \le 1$) the intrinsic compliance $\theta_1 = 1/2$ is uniquely
identified among all channels with fixed curve $g \equiv 1$. -/
theorem constantCurveChannel_intrinsic_identified :
    constantCurveChannel.HasSharedDilution (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) ∧
      (∀ t, (singletonDesignOne t).card ≤ 1) ∧
      ∀ (ϖ' : FeedbackChannel) (θ' a' : ℕ → ℝ),
        ϖ'.HasSharedDilution θ' a' (fun _ ↦ 1) →
        obsLaw constantCurveChannel singletonDesignOne = obsLaw ϖ' singletonDesignOne →
        θ' 1 = 1 / 2 := by
  have hSD : constantCurveChannel.HasSharedDilution (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) :=
    FeedbackChannel.hasSharedDilution_ofSharedDilutionModel constantCurveSharedDilutionModel
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) 1 zero_lt_one le_rfl
      (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
  refine ⟨hSD, fun _ ↦ by simp [singletonDesignOne], fun ϖ' θ' a' hSD' heq ↦ ?_⟩
  have hp : 0 < constantCurveChannel.relevanceProb 1 := by change 0 < (1 / 2 : ℝ); norm_num
  linarith [singleton_product_eq_of_obsLaw_eq (t := 0) (i := 1) rfl hp hSD hSD' heq]

/-- Within a played file $S_t$ containing $i$ and $j$ with $p_i, p_j > 0$, the ratio
$\theta_i / \theta_j$ is identified. -/
theorem within_file_ratio_eq_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel} {θ a θ' a' : ℕ → ℝ}
    {g g' : ℝ → ℝ} {design : ℕ → Finset ℕ} {t i j : ℕ} (hi : i ∈ design t) (hj : j ∈ design t)
    (hpi : 0 < ϖ.relevanceProb i) (hpj : 0 < ϖ.relevanceProb j)
    (hSD : ϖ.HasSharedDilution θ a g) (hSD' : ϖ'.HasSharedDilution θ' a' g')
    (heq : obsLaw ϖ design = obsLaw ϖ' design) : θ i / θ j = θ' i / θ' j := by
  have hqi := (compliance_eq_of_obsLaw_eq hi hpi heq).2
  have hqj := (compliance_eq_of_obsLaw_eq hj hpj heq).2
  have hgPos := hSD.2.2.1 _ (Finset.sum_nonneg (s := design t) fun k _ ↦ (hSD.2.1 k).le)
  have hg'Pos := hSD'.2.2.1 _ (Finset.sum_nonneg (s := design t) fun k _ ↦ (hSD'.2.1 k).le)
  rw [hSD.2.2.2.2.2.2.2 (design t) i hi, hSD'.2.2.2.2.2.2.2 (design t) i hi] at hqi
  rw [hSD.2.2.2.2.2.2.2 (design t) j hj, hSD'.2.2.2.2.2.2.2 (design t) j hj] at hqj
  calc
    θ i / θ j = (θ i * g (∑ k ∈ design t, a k)) / (θ j * g (∑ k ∈ design t, a k)) :=
      (mul_div_mul_right (θ i) (θ j) hgPos.ne').symm
    _ = (θ' i * g' (∑ k ∈ design t, a' k)) / (θ' j * g' (∑ k ∈ design t, a' k)) := by rw [hqi, hqj]
    _ = θ' i / θ' j := mul_div_mul_right (θ' i) (θ' j) hg'Pos.ne'

/-! ### Part (c): Dilution Ratio, Stepwise Load, and Tied-Loads File Load -/

/-- If files $S$ and $S \cup \{i\}$ ($i \notin S$) are both played and some $k \in S$ has
$p_k > 0$, then $g(A(S) + a_i) / g(A(S))$ is identified. -/
theorem dilution_ratio_eq_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel} {θ a θ' a' : ℕ → ℝ}
    {g : ℝ → ℝ} {design : ℕ → Finset ℕ} {t₁ t₂ : ℕ} {S : Finset ℕ} {i k : ℕ}
    (ht₁ : design t₁ = S) (ht₂ : design t₂ = insert i S) (hiS : i ∉ S) (hkS : k ∈ S)
    (hpk : 0 < ϖ.relevanceProb k) (hSD : ϖ.HasSharedDilution θ a g)
    (hSD' : ϖ'.HasSharedDilution θ' a' g) (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    g ((∑ l ∈ S, a l) + a i) / g (∑ l ∈ S, a l) =
      g ((∑ l ∈ S, a' l) + a' i) / g (∑ l ∈ S, a' l) := by
  have hq₁ := (compliance_eq_of_obsLaw_eq (ht₁ ▸ hkS) hpk heq).2
  have hq₂ := (compliance_eq_of_obsLaw_eq (ht₂ ▸ Finset.mem_insert_of_mem hkS) hpk heq).2
  rw [ht₁, hSD.2.2.2.2.2.2.2 S k hkS, hSD'.2.2.2.2.2.2.2 S k hkS] at hq₁
  rw [ht₂, hSD.2.2.2.2.2.2.2 (insert i S) k (Finset.mem_insert_of_mem hkS),
    hSD'.2.2.2.2.2.2.2 (insert i S) k (Finset.mem_insert_of_mem hkS),
    Finset.sum_insert hiS, Finset.sum_insert hiS, add_comm (a i), add_comm (a' i)] at hq₂
  calc
    g ((∑ l ∈ S, a l) + a i) / g (∑ l ∈ S, a l)
        = (θ k * g ((∑ l ∈ S, a l) + a i)) / (θ k * g (∑ l ∈ S, a l)) :=
          (mul_div_mul_left _ _ (hSD.1 k).ne').symm
    _ = (θ' k * g ((∑ l ∈ S, a' l) + a' i)) / (θ' k * g (∑ l ∈ S, a' l)) := by rw [hq₁, hq₂]
    _ = g ((∑ l ∈ S, a' l) + a' i) / g (∑ l ∈ S, a' l) := mul_div_mul_left _ _ (hSD'.1 k).ne'

/-- Once $A(S)$ is identified and $x \mapsto g(A(S) + x)$ is injective on `U` containing $a_i$ and
$a_i'$, playing $S$ and $S \cup \{i\}$ identifies $a_i$. -/
theorem load_eq_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel} {θ a θ' a' : ℕ → ℝ}
    {g : ℝ → ℝ} {design : ℕ → Finset ℕ} {t₁ t₂ : ℕ} {S : Finset ℕ} {i k : ℕ} {U : Set ℝ}
    (ht₁ : design t₁ = S) (ht₂ : design t₂ = insert i S) (hiS : i ∉ S) (hkS : k ∈ S)
    (hpk : 0 < ϖ.relevanceProb k) (hSD : ϖ.HasSharedDilution θ a g)
    (hSD' : ϖ'.HasSharedDilution θ' a' g) (hAS : ∑ l ∈ S, a l = ∑ l ∈ S, a' l)
    (hai : a i ∈ U) (hai' : a' i ∈ U) (hInj : Set.InjOn (fun x ↦ g ((∑ l ∈ S, a l) + x)) U)
    (heq : obsLaw ϖ design = obsLaw ϖ' design) : a i = a' i := by
  have hRatio := dilution_ratio_eq_of_obsLaw_eq ht₁ ht₂ hiS hkS hpk hSD hSD' heq
  rw [← hAS] at hRatio
  have hgPos := hSD.2.2.1 _ (Finset.sum_nonneg (s := S) fun l _ ↦ (hSD.2.1 l).le)
  exact hInj hai hai' ((div_left_inj₀ hgPos.ne').mp hRatio)

/-- Under tied loads $\theta_j = \lambda a_j$ on a played file $S$ with known $\lambda > 0$,
$p_j > 0$ on $S$, and injectivity of $x \mapsto x g(x)$ on `J` containing both loads, $A(S)$ is
identified. -/
theorem fileLoad_eq_of_tiedLoads_obsLaw_eq {ϖ ϖ' : FeedbackChannel} {θ a θ' a' : ℕ → ℝ}
    {g : ℝ → ℝ} {design : ℕ → Finset ℕ} {t : ℕ} {S : Finset ℕ} {lam : ℝ} {J : Set ℝ}
    (ht : design t = S) (hpS : ∀ j ∈ S, 0 < ϖ.relevanceProb j) (hlam : 0 < lam)
    (hTied : ∀ j ∈ S, θ j = lam * a j) (hTied' : ∀ j ∈ S, θ' j = lam * a' j)
    (hSD : ϖ.HasSharedDilution θ a g) (hSD' : ϖ'.HasSharedDilution θ' a' g)
    (hAJ : (∑ j ∈ S, a j) ∈ J) (hA'J : (∑ j ∈ S, a' j) ∈ J)
    (hInj : Set.InjOn (fun x ↦ x * g x) J) (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    ∑ j ∈ S, a j = ∑ j ∈ S, a' j := by
  have hTiedSum : ∀ (ϖ₀ : FeedbackChannel) (θ₀ a₀ : ℕ → ℝ),
      ϖ₀.HasSharedDilution θ₀ a₀ g → (∀ j ∈ S, θ₀ j = lam * a₀ j) →
      ∑ j ∈ S, ϖ₀.compliance S j = lam * ((∑ j ∈ S, a₀ j) * g (∑ j ∈ S, a₀ j)) :=
    fun ϖ₀ θ₀ a₀ hSD₀ hT₀ ↦ by
      rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [hSD₀.2.2.2.2.2.2.2 S j hj, hT₀ j hj, mul_assoc]]
      rw [← Finset.mul_sum, Finset.sum_mul]
  have hSumEq : ∑ j ∈ S, ϖ.compliance S j = ∑ j ∈ S, ϖ'.compliance S j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjPlay : j ∈ design t := ht ▸ hj
    have hqj := (compliance_eq_of_obsLaw_eq hjPlay (hpS j hj) heq).2
    rwa [ht] at hqj
  rw [hTiedSum ϖ θ a hSD hTied, hTiedSum ϖ' θ' a' hSD' hTied'] at hSumEq
  exact hInj hAJ hA'J (mul_left_cancel₀ hlam.ne' hSumEq)

/-! ### Part (d): Harm Rate, Typed Sign Identification, and Gain Non-Identification -/

/-- For $i \in S_t$ with $p_i q_i(S_t) > 0$, both $\eta h_i$ and the ever-harm condition $h_i > 0$
are identified. -/
theorem harmRate_eq_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel} {design : ℕ → Finset ℕ}
    {t i : ℕ} (hi : i ∈ design t) (hpq : 0 < ϖ.relevanceProb i * ϖ.compliance (design t) i)
    (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    ϖ.harmFlagRate * ϖ.harmProb i = ϖ'.harmFlagRate * ϖ'.harmProb i ∧
      (0 < ϖ.harmProb i ↔ 0 < ϖ'.harmProb i) := by
  obtain ⟨_, hpqEq, hpqnhEq⟩ := (((obsLaw_eq_iff ϖ ϖ' design).mp heq) t i).1 hi
  have hηh : ϖ.harmFlagRate * ϖ.harmProb i = ϖ'.harmFlagRate * ϖ'.harmProb i :=
    mul_left_cancel₀ hpq.ne' (by simpa [← hpqEq] using hpqnhEq)
  exact ⟨hηh, by rw [← mul_pos_iff_of_pos_left ϖ.harmFlagRate_pos, hηh,
    mul_pos_iff_of_pos_left ϖ'.harmFlagRate_pos]⟩

/-- Ever-harm indicator identification for $i \in S_t$ when $p_i q_i(S_t) > 0$. -/
theorem harmProb_pos_iff_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel} {design : ℕ → Finset ℕ}
    {t i : ℕ} (hi : i ∈ design t) (hpq : 0 < ϖ.relevanceProb i * ϖ.compliance (design t) i)
    (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    0 < ϖ.harmProb i ↔ 0 < ϖ'.harmProb i := (harmRate_eq_of_obsLaw_eq hi hpq heq).2

/-- In the typed case ($h_k \in \{0, 1\}$ and $r_k^\pm > 0$), playing $i \in S_t$ with
$p_i q_i(S_t) > 0$ identifies $h_i$, the strict sign conditions, and $\mathrm{sign}(r_i)$. -/
theorem typed_harmProb_and_sign_eq_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel}
    {design : ℕ → Finset ℕ} {t i : ℕ} (hi : i ∈ design t)
    (hpq : 0 < ϖ.relevanceProb i * ϖ.compliance (design t) i)
    (hTyped : ϖ.IsTyped) (hTyped' : ϖ'.IsTyped) (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    ϖ.harmProb i = ϖ'.harmProb i ∧
      (0 < ϖ.expectedGain i ↔ 0 < ϖ'.expectedGain i) ∧
      (ϖ.expectedGain i < 0 ↔ ϖ'.expectedGain i < 0) ∧
      Real.sign (ϖ.expectedGain i) = Real.sign (ϖ'.expectedGain i) := by
  have hPosIff := harmProb_pos_iff_of_obsLaw_eq hi hpq heq
  obtain ⟨hhOr, hrPos, hlPos⟩ := (FeedbackChannel.isTyped_def ϖ).mp hTyped i
  obtain ⟨hhOr', hrPos', hlPos'⟩ := (FeedbackChannel.isTyped_def ϖ').mp hTyped' i
  rcases hhOr with hh0 | hh1
  · have hh0' := hhOr'.resolve_right fun _ ↦ by linarith [hPosIff.mpr (by linarith)]
    have hGain : 0 < ϖ.expectedGain i := by rw [FeedbackChannel.expectedGain_def, hh0]; linarith
    have hGain' : 0 < ϖ'.expectedGain i := by rw [FeedbackChannel.expectedGain_def, hh0']; linarith
    exact ⟨hh0.trans hh0'.symm, iff_of_true hGain hGain',
      iff_of_false hGain.not_gt hGain'.not_gt,
      by rw [Real.sign_of_pos hGain, Real.sign_of_pos hGain']⟩
  · have hh1' := hhOr'.resolve_left fun _ ↦ by linarith [hPosIff.mp (by linarith)]
    have hGain : ϖ.expectedGain i < 0 := by rw [FeedbackChannel.expectedGain_def, hh1]; linarith
    have hGain' : ϖ'.expectedGain i < 0 := by rw [FeedbackChannel.expectedGain_def, hh1']; linarith
    exact ⟨hh1.trans hh1'.symm, iff_of_false hGain.not_gt hGain'.not_gt,
      iff_of_true hGain hGain', by rw [Real.sign_of_neg hGain, Real.sign_of_neg hGain']⟩

/-- On typed channels with $p_i q_i(S_t) > 0$, $\mathrm{sign}(r_i)$ is identified ($i \in S_t$). -/
theorem isIdentifiedOn_typed_sign {design : ℕ → Finset ℕ} {t i : ℕ} (hi : i ∈ design t) :
    IsIdentifiedOn {ϖ | ϖ.IsTyped ∧ 0 < ϖ.relevanceProb i * ϖ.compliance (design t) i}
      design (fun ϖ ↦ Real.sign (ϖ.expectedGain i)) := by
  rw [isIdentifiedOn_iff]
  exact fun _ hϖ _ hϖ' heq ↦ (typed_harmProb_and_sign_eq_of_obsLaw_eq hi hϖ.2 hϖ.1 hϖ'.1 heq).2.2.2

/-- When $h_i \in (0, 1)$, choosing loss-to-gain ratios on either side of $(1 - h_i) / h_i$ yields
two channels with positive conditional gains/losses, the same observation law as `ϖ`, and strictly
opposite signs for $r_i$. -/
theorem exists_opposite_expectedGain_of_harmProb_mem_Ioo (ϖ : FeedbackChannel)
    (design : ℕ → Finset ℕ) {i : ℕ} (hh0 : 0 < ϖ.harmProb i) (hh1 : ϖ.harmProb i < 1) :
    ∃ ϖPos ϖNeg : FeedbackChannel,
      obsLaw ϖPos design = obsLaw ϖ design ∧ obsLaw ϖNeg design = obsLaw ϖ design ∧
      (∀ k, 0 < ϖPos.gainPos k ∧ 0 < ϖPos.lossNeg k) ∧
      (∀ k, 0 < ϖNeg.gainPos k ∧ 0 < ϖNeg.lossNeg k) ∧
      0 < ϖPos.expectedGain i ∧ ϖNeg.expectedGain i < 0 := by
  have hSubPos : 0 < 1 - ϖ.harmProb i := sub_pos.mpr hh1
  let lPos : ℝ := (1 - ϖ.harmProb i) / (2 * ϖ.harmProb i)
  let lNeg : ℝ := (1 - ϖ.harmProb i) / ϖ.harmProb i + 1
  have hlPos : 0 < lPos := div_pos hSubPos (by positivity)
  have hlNeg : 0 < lNeg := add_pos (div_pos hSubPos hh0) zero_lt_one
  let ϖPos : FeedbackChannel :=
    { ϖ with gainPos := fun _ ↦ 1, lossNeg := fun k ↦ if k = i then lPos else 1
             gainPos_nonneg := fun _ ↦ zero_le_one
             lossNeg_nonneg := fun _ ↦ by split_ifs; exacts [hlPos.le, zero_le_one] }
  let ϖNeg : FeedbackChannel :=
    { ϖ with gainPos := fun _ ↦ 1, lossNeg := fun k ↦ if k = i then lNeg else 1
             gainPos_nonneg := fun _ ↦ zero_le_one
             lossNeg_nonneg := fun _ ↦ by split_ifs; exacts [hlNeg.le, zero_le_one] }
  refine ⟨ϖPos, ϖNeg,
    obsLaw_eq_of_played_compliance_eq rfl rfl rfl rfl (fun _ _ _ ↦ rfl),
    obsLaw_eq_of_played_compliance_eq rfl rfl rfl rfl (fun _ _ _ ↦ rfl),
    fun k ↦ ⟨zero_lt_one, by dsimp [ϖPos]; split_ifs; exacts [hlPos, zero_lt_one]⟩,
    fun k ↦ ⟨zero_lt_one, by dsimp [ϖNeg]; split_ifs; exacts [hlNeg, zero_lt_one]⟩, ?_, ?_⟩
  · rw [FeedbackChannel.expectedGain_def]; simp only [ϖPos, lPos, ↓reduceIte]
    have hEq : (1 - ϖ.harmProb i) * 1 - ϖ.harmProb i * ((1 - ϖ.harmProb i) / (2 * ϖ.harmProb i)) =
        (1 - ϖ.harmProb i) / 2 := by field_simp [hh0.ne']; ring
    linarith
  · rw [FeedbackChannel.expectedGain_def]; simp only [ϖNeg, lNeg, ↓reduceIte]
    have hEq : (1 - ϖ.harmProb i) * 1 - ϖ.harmProb i * ((1 - ϖ.harmProb i) / ϖ.harmProb i + 1) =
        -ϖ.harmProb i := by field_simp [hh0.ne']; ring
    linarith

/-- Across general untyped feedback channels, $\mathrm{sign}(r_i)$ is never identified. -/
theorem exists_sign_expectedGain_ne (ϖ : FeedbackChannel) (design : ℕ → Finset ℕ) (i : ℕ) :
    ∃ ϖ' : FeedbackChannel,
      obsLaw ϖ' design = obsLaw ϖ design ∧
      (∀ θ a g, ϖ.HasSharedDilution θ a g → ϖ'.HasSharedDilution θ a g) ∧
      Real.sign (ϖ'.expectedGain i) ≠ Real.sign (ϖ.expectedGain i) := by
  let mkChan (rP rM : ℕ → ℝ) (hrP : ∀ k, 0 ≤ rP k) (hrM : ∀ k, 0 ≤ rM k) : FeedbackChannel :=
    { ϖ with gainPos := rP, lossNeg := rM, gainPos_nonneg := hrP, lossNeg_nonneg := hrM }
  by_cases hr0 : ϖ.expectedGain i = 0
  · by_cases hh1 : ϖ.harmProb i < 1
    · let ϖ' := mkChan (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
      refine ⟨ϖ', obsLaw_eq_of_played_compliance_eq rfl rfl rfl rfl (fun _ _ _ ↦ rfl),
        fun _ _ _ h ↦ h, ?_⟩
      have hPos : 0 < ϖ'.expectedGain i := by
        rw [FeedbackChannel.expectedGain_def]; dsimp [ϖ', mkChan]; linarith
      rw [hr0, Real.sign_zero, Real.sign_of_pos hPos]; norm_num
    · have hhEq : ϖ.harmProb i = 1 := le_antisymm (ϖ.harmProb_le_one i) (not_lt.mp hh1)
      let ϖ' := mkChan (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      refine ⟨ϖ', obsLaw_eq_of_played_compliance_eq rfl rfl rfl rfl (fun _ _ _ ↦ rfl),
        fun _ _ _ h ↦ h, ?_⟩
      have hNeg : ϖ'.expectedGain i < 0 := by
        rw [FeedbackChannel.expectedGain_def]; dsimp [ϖ', mkChan]; rw [hhEq]; norm_num
      rw [hr0, Real.sign_zero, Real.sign_of_neg hNeg]; norm_num
  · let ϖ' := mkChan (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    refine ⟨ϖ', obsLaw_eq_of_played_compliance_eq rfl rfl rfl rfl (fun _ _ _ ↦ rfl),
      fun _ _ _ h ↦ h, ?_⟩
    have hZero : ϖ'.expectedGain i = 0 := by
      rw [FeedbackChannel.expectedGain_def]; simp [ϖ', mkChan]
    rw [hZero, Real.sign_zero]; exact fun hSymm ↦ hr0 (Real.sign_eq_zero_iff.mp hSymm.symm)

/-- Gain magnitude $|r_i|$ is never identified, preserving `IsTyped` and `HasSharedDilution`. -/
theorem exists_abs_expectedGain_ne (ϖ : FeedbackChannel) (design : ℕ → Finset ℕ) (i : ℕ) :
    ∃ ϖ' : FeedbackChannel,
      obsLaw ϖ' design = obsLaw ϖ design ∧ (ϖ.IsTyped → ϖ'.IsTyped) ∧
      (∀ θ a g, ϖ.HasSharedDilution θ a g → ϖ'.HasSharedDilution θ a g) ∧
      |ϖ'.expectedGain i| ≠ |ϖ.expectedGain i| := by
  by_cases hCase : 0 ≤ ϖ.expectedGain i ∧ ϖ.harmProb i < 1
  · let ϖ' : FeedbackChannel :=
      { ϖ with gainPos := fun k ↦ ϖ.gainPos k + 1
               gainPos_nonneg := fun k ↦ by linarith [ϖ.gainPos_nonneg k] }
    refine ⟨ϖ', obsLaw_eq_of_played_compliance_eq rfl rfl rfl rfl (fun _ _ _ ↦ rfl),
      fun hT ↦ ?_, fun _ _ _ hSD ↦ hSD, ?_⟩
    · rw [FeedbackChannel.isTyped_def] at hT ⊢
      exact fun k ↦ ⟨(hT k).1, by dsimp [ϖ']; linarith [(hT k).2.1], (hT k).2.2⟩
    · have hGt : ϖ.expectedGain i < ϖ'.expectedGain i := by
        rw [FeedbackChannel.expectedGain_def, FeedbackChannel.expectedGain_def]
        dsimp [ϖ']; linarith [hCase.2]
      rw [abs_of_pos (lt_of_le_of_lt hCase.1 hGt), abs_of_nonneg hCase.1]; exact hGt.ne'
  · have hLeZero : ϖ.expectedGain i ≤ 0 := by
      by_cases hh1 : ϖ.harmProb i < 1
      · exact le_of_not_ge fun hge ↦ hCase ⟨hge, hh1⟩
      · rw [FeedbackChannel.expectedGain_def, le_antisymm (ϖ.harmProb_le_one i) (not_lt.mp hh1)]
        linarith [ϖ.lossNeg_nonneg i]
    have hhPos : 0 < ϖ.harmProb i := by
      by_cases hh1 : ϖ.harmProb i < 1
      · have hLtZero : ϖ.expectedGain i < 0 := lt_of_not_ge fun hge ↦ hCase ⟨hge, hh1⟩
        refine lt_of_le_of_ne (ϖ.harmProb_nonneg i) fun h0 ↦ ?_
        rw [FeedbackChannel.expectedGain_def, ← h0] at hLtZero; linarith [ϖ.gainPos_nonneg i]
      · linarith [ϖ.harmProb_le_one i, not_lt.mp hh1]
    let ϖ' : FeedbackChannel :=
      { ϖ with lossNeg := fun k ↦ ϖ.lossNeg k + 1
               lossNeg_nonneg := fun k ↦ by linarith [ϖ.lossNeg_nonneg k] }
    refine ⟨ϖ', obsLaw_eq_of_played_compliance_eq rfl rfl rfl rfl (fun _ _ _ ↦ rfl),
      fun hT ↦ ?_, fun _ _ _ hSD ↦ hSD, ?_⟩
    · rw [FeedbackChannel.isTyped_def] at hT ⊢
      exact fun k ↦ ⟨(hT k).1, (hT k).2.1, by dsimp [ϖ']; linarith [(hT k).2.2]⟩
    · have hLt : ϖ'.expectedGain i < ϖ.expectedGain i := by
        rw [FeedbackChannel.expectedGain_def, FeedbackChannel.expectedGain_def]
        dsimp [ϖ']; linarith
      rw [abs_of_neg (lt_of_lt_of_le hLt hLeZero), abs_of_nonpos hLeZero]; linarith

/-! ### Part (e): Never-Played Sightings, Boundary Analysis, and Common-`δ` Calibration -/

/-- Boolean indicator of a gap-sighting transcript symbol (`.absentGap`). -/
def isGapSighting : ObsSymbol → Bool
  | .absentGap => true
  | _ => false

/-- Evaluating `isGapSighting` at `.absentGap` returns `true`. -/
@[simp]
theorem isGapSighting_absentGap : isGapSighting .absentGap = true := by unfold isGapSighting; rfl

/-- Bundled unit-interval sighting rate $\delta_i p_i \in [0, 1]$ of instruction $i$. -/
def sightingRateUnit (ϖ : FeedbackChannel) (i : ℕ) : unitInterval :=
  ⟨ϖ.gapRate i * ϖ.relevanceProb i,
    mul_nonneg (ϖ.gapRate_pos i).le (ϖ.relevanceProb_nonneg i),
    by nlinarith [ϖ.gapRate_pos i, ϖ.gapRate_le_one i,
      ϖ.relevanceProb_nonneg i, ϖ.relevanceProb_le_one i]⟩

/-- Coercion of `sightingRateUnit ϖ i` to `ℝ` equals $\delta_i p_i$. -/
@[simp]
theorem coe_sightingRateUnit (ϖ : FeedbackChannel) (i : ℕ) :
    (sightingRateUnit ϖ i : ℝ) = ϖ.gapRate i * ϖ.relevanceProb i := by
  unfold sightingRateUnit; rfl

/-- For an instruction $i$ never played under `design`, the marginal of cell $(t, i)$ under
`obsLaw ϖ design` is `obsCellMeasure ϖ false (design t) i`. -/
theorem obsLaw_marginal_of_never_played (ϖ : FeedbackChannel) {design : ℕ → Finset ℕ} {i : ℕ}
    (hNever : ∀ t, i ∉ design t) (t : ℕ) :
    (obsLaw ϖ design).map (fun ω ↦ ω (t, i)) = obsCellMeasure ϖ false (design t) i := by
  rw [obsLaw_def, Measure.infinitePi_map_eval, decide_eq_false (hNever t)]

/-- For an instruction $i$ never played under `design`, the gap-sighting indicator in each session
$t$ has marginal distribution $\mathrm{Bern}(\delta_i p_i)$. -/
theorem obsLaw_sighting_map_eq_bernoulliMeasure (ϖ : FeedbackChannel) {design : ℕ → Finset ℕ}
    {i : ℕ} (hNever : ∀ t, i ∉ design t) (t : ℕ) :
    (obsLaw ϖ design).map (fun ω ↦ isGapSighting (ω (t, i))) =
      bernoulliMeasure true false (sightingRateUnit ϖ i) := by
  have hmEval : Measurable (fun ω : (ℕ × ℕ → ObsSymbol) ↦ ω (t, i)) := measurable_pi_apply (t, i)
  have hmGap : Measurable isGapSighting := measurable_of_countable isGapSighting
  rw [show (fun ω : (ℕ × ℕ → ObsSymbol) ↦ isGapSighting (ω (t, i))) =
      isGapSighting ∘ (fun ω ↦ ω (t, i)) from rfl,
    ← Measure.map_map hmGap hmEval, obsLaw_marginal_of_never_played ϖ hNever t,
    Measure.ext_iff_singleton]
  intro b; rw [Measure.map_apply hmGap (measurableSet_singleton b)]
  have h0 : 0 ≤ ϖ.gapRate i * ϖ.relevanceProb i := (sightingRateUnit ϖ i).2.1
  have h1 : 0 ≤ 1 - ϖ.gapRate i * ϖ.relevanceProb i :=
    sub_nonneg.mpr (sightingRateUnit ϖ i).2.2
  cases b
  · have hPre : isGapSighting ⁻¹' {false} =
        {.notRelevant, .ignored, .followedNoHarm, .followedHarm, .absentQuiet} := by
      ext sym; cases sym <;> simp [isGapSighting]
    have hMeas : obsCellMeasure ϖ false (design t) i (isGapSighting ⁻¹' {false}) =
        ENNReal.ofReal (1 - ϖ.gapRate i * ϖ.relevanceProb i) := by
      rw [hPre, obsCellMeasure_def]; simp
    rw [hMeas, bernoulliMeasure_apply_of_notMem_of_mem (sightingRateUnit ϖ i)
        MeasurableSet.of_discrete (by simp) rfl, ENNReal.ofReal_eq_coe_nnreal h1]
    rfl
  · have hPre : isGapSighting ⁻¹' {true} = {.absentGap} := by
      ext sym; cases sym <;> simp [isGapSighting]
    rw [hPre, obsCellMeasure_singleton_false,
      bernoulliMeasure_apply_of_mem_of_notMem (sightingRateUnit ϖ i)
        MeasurableSet.of_discrete rfl (by simp), ENNReal.ofReal_eq_coe_nnreal h0]
    rfl

/-- For an instruction $i$ never played under `design`, the observation law depends on
$(\delta_i, p_i)$ solely through the product $\delta_i p_i$. -/
theorem obsLaw_eq_of_never_played_gap_prod_eq {ϖ ϖ' : FeedbackChannel} {design : ℕ → Finset ℕ}
    {i : ℕ} (hNever : ∀ t, i ∉ design t)
    (hp : ∀ j ≠ i, ϖ.relevanceProb j = ϖ'.relevanceProb j)
    (hq : ∀ t, ∀ j ∈ design t, ϖ.compliance (design t) j = ϖ'.compliance (design t) j)
    (hηh : ∀ j ≠ i, ϖ.harmFlagRate * ϖ.harmProb j = ϖ'.harmFlagRate * ϖ'.harmProb j)
    (hδ : ∀ j ≠ i, ϖ.gapRate j = ϖ'.gapRate j)
    (hProd : ϖ.gapRate i * ϖ.relevanceProb i = ϖ'.gapRate i * ϖ'.relevanceProb i) :
    obsLaw ϖ design = obsLaw ϖ' design := by
  rw [obsLaw_eq_iff, sameObservableRates_def]; intro t j
  refine ⟨fun hj ↦ ?_, fun _ ↦ ?_⟩
  · have hji : j ≠ i := fun hEq ↦ hNever t (hEq ▸ hj)
    rw [hp j hji, hq t j hj, hηh j hji]; exact ⟨rfl, rfl, rfl⟩
  · by_cases hji : j = i; · subst hji; exact hProd
    · rw [hδ j hji, hp j hji]

/-- On the interior $0 < \delta_i p_i < 1$, for an instruction $i$ never played under `design`,
there exists a channel `ϖ'` with the same observation law (preserving `HasSharedDilution`) that
disagrees with `ϖ` on both $\delta_i$ and $p_i$. -/
theorem exists_gapRate_and_relevanceProb_ne_of_never_played (ϖ : FeedbackChannel)
    {design : ℕ → Finset ℕ} {i : ℕ} (hNever : ∀ t, i ∉ design t)
    (hPos : 0 < ϖ.gapRate i * ϖ.relevanceProb i)
    (hLtOne : ϖ.gapRate i * ϖ.relevanceProb i < 1) :
    ∃ ϖ' : FeedbackChannel,
      obsLaw ϖ' design = obsLaw ϖ design ∧
      (∀ θ a g, ϖ.HasSharedDilution θ a g → ϖ'.HasSharedDilution θ a g) ∧
      ϖ'.gapRate i ≠ ϖ.gapRate i ∧ ϖ'.relevanceProb i ≠ ϖ.relevanceProb i := by
  classical
  have hdPos := ϖ.gapRate_pos i; have hdLe := ϖ.gapRate_le_one i
  have hpLe := ϖ.relevanceProb_le_one i; have hpPos := pos_of_mul_pos_right hPos hdPos.le
  obtain ⟨dNew, pNew, hdNew0, hdNew1, hpNew0, hpNew1, hProdEq, hdNe, hpNe⟩ :
      ∃ dNew pNew : ℝ, 0 < dNew ∧ dNew ≤ 1 ∧ 0 ≤ pNew ∧ pNew ≤ 1 ∧
        dNew * pNew = ϖ.gapRate i * ϖ.relevanceProb i ∧
        dNew ≠ ϖ.gapRate i ∧ pNew ≠ ϖ.relevanceProb i := by
    by_cases hd1 : ϖ.gapRate i < 1
    · let dNew := (ϖ.gapRate i + 1) / 2
      let pNew := (ϖ.gapRate i * ϖ.relevanceProb i) / dNew
      have hdNewPos : 0 < dNew := by dsimp [dNew]; linarith
      have hdLt : ϖ.gapRate i < dNew := by dsimp [dNew]; linarith
      have hMul : dNew * pNew = ϖ.gapRate i * ϖ.relevanceProb i := mul_div_cancel₀ _ hdNewPos.ne'
      refine ⟨dNew, pNew, hdNewPos, by dsimp [dNew]; linarith, (div_pos hPos hdNewPos).le,
        div_le_one_of_le₀ (by nlinarith) hdNewPos.le, hMul, hdLt.ne', fun hpEq ↦ ?_⟩
      rw [hpEq] at hMul; exact hdLt.ne' (mul_right_cancel₀ hpPos.ne' hMul)
    · have hpLt1 : ϖ.relevanceProb i < 1 := by nlinarith
      let pNew := (ϖ.relevanceProb i + 1) / 2
      let dNew := (ϖ.gapRate i * ϖ.relevanceProb i) / pNew
      have hpNewPos : 0 < pNew := by dsimp [pNew]; linarith
      have hpLt : ϖ.relevanceProb i < pNew := by dsimp [pNew]; linarith
      have hMul : dNew * pNew = ϖ.gapRate i * ϖ.relevanceProb i := div_mul_cancel₀ _ hpNewPos.ne'
      refine ⟨dNew, pNew, div_pos hPos hpNewPos, div_le_one_of_le₀ (by nlinarith) hpNewPos.le,
        hpNewPos.le, by dsimp [pNew]; linarith, hMul, fun hdEq ↦ ?_, hpLt.ne'⟩
      rw [hdEq] at hMul; exact hpLt.ne' (mul_left_cancel₀ hdPos.ne' hMul)
  let ϖ' : FeedbackChannel :=
    { ϖ with
      relevanceProb := fun k ↦ if k = i then pNew else ϖ.relevanceProb k
      gapRate := fun k ↦ if k = i then dNew else ϖ.gapRate k
      relevanceProb_nonneg := fun k ↦ by split_ifs; exacts [hpNew0, ϖ.relevanceProb_nonneg k]
      relevanceProb_le_one := fun k ↦ by split_ifs; exacts [hpNew1, ϖ.relevanceProb_le_one k]
      gapRate_pos := fun k ↦ by split_ifs; exacts [hdNew0, ϖ.gapRate_pos k]
      gapRate_le_one := fun k ↦ by split_ifs; exacts [hdNew1, ϖ.gapRate_le_one k] }
  refine ⟨ϖ', ?_, fun _ _ _ hSD ↦ hSD, by simpa [ϖ'] using hdNe, by simpa [ϖ'] using hpNe⟩
  exact obsLaw_eq_of_never_played_gap_prod_eq hNever (fun j hji ↦ by simp [ϖ', hji])
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun j hji ↦ by simp [ϖ', hji]) (by simpa [ϖ'] using hProdEq)

/-- Upper-boundary uniqueness for a never-played instruction: if $\delta_i = 1$ and $p_i = 1$
($\delta_i p_i = 1$), then any channel `ϖ'` with the same observation law satisfies
$\delta_i' = 1$ and $p_i' = 1$. -/
theorem gapRate_and_relevanceProb_eq_one_of_never_played {ϖ ϖ' : FeedbackChannel}
    {design : ℕ → Finset ℕ} {i : ℕ} (hNever : ∀ t, i ∉ design t)
    (hd1 : ϖ.gapRate i = 1) (hp1 : ϖ.relevanceProb i = 1)
    (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    ϖ'.gapRate i = 1 ∧ ϖ'.relevanceProb i = 1 := by
  have hProd := (((obsLaw_eq_iff ϖ ϖ' design).mp heq) 0 i).2 (hNever 0)
  rw [hd1, hp1, mul_one] at hProd
  constructor <;>
    nlinarith [ϖ'.gapRate_pos i, ϖ'.gapRate_le_one i,
      ϖ'.relevanceProb_nonneg i, ϖ'.relevanceProb_le_one i]

/-- Lower-boundary relevance uniqueness for a never-played instruction: if $p_i = 0$
($\delta_i p_i = 0$), then any channel `ϖ'` with the same observation law satisfies $p_i' = 0$. -/
theorem relevanceProb_eq_zero_of_never_played {ϖ ϖ' : FeedbackChannel}
    {design : ℕ → Finset ℕ} {i : ℕ} (hNever : ∀ t, i ∉ design t)
    (hp0 : ϖ.relevanceProb i = 0) (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    ϖ'.relevanceProb i = 0 := by
  have hProd := (((obsLaw_eq_iff ϖ ϖ' design).mp heq) 0 i).2 (hNever 0)
  rw [hp0, mul_zero] at hProd
  exact (mul_eq_zero.mp hProd.symm).resolve_left (ϖ'.gapRate_pos i).ne'

/-- At the lower boundary $p_i = 0$ for a never-played instruction, $\delta_i \in (0, 1]$ remains
unidentified. -/
theorem exists_gapRate_ne_of_relevanceProb_eq_zero_never_played (ϖ : FeedbackChannel)
    {design : ℕ → Finset ℕ} {i : ℕ} (hNever : ∀ t, i ∉ design t)
    (hp0 : ϖ.relevanceProb i = 0) :
    ∃ ϖ' : FeedbackChannel,
      obsLaw ϖ' design = obsLaw ϖ design ∧
      (∀ θ a g, ϖ.HasSharedDilution θ a g → ϖ'.HasSharedDilution θ a g) ∧
      ϖ'.gapRate i ≠ ϖ.gapRate i := by
  classical
  let dAlt : ℝ := if ϖ.gapRate i = 1 then 1 / 2 else 1
  have hdAlt0 : 0 < dAlt := by dsimp [dAlt]; split_ifs <;> norm_num
  have hdAlt1 : dAlt ≤ 1 := by dsimp [dAlt]; split_ifs <;> norm_num
  have hdAltNe : dAlt ≠ ϖ.gapRate i := by
    dsimp [dAlt]; split_ifs with h1; exacts [by linarith, Ne.symm h1]
  let ϖ' : FeedbackChannel :=
    { ϖ with gapRate := fun k ↦ if k = i then dAlt else ϖ.gapRate k
             gapRate_pos := fun k ↦ by split_ifs; exacts [hdAlt0, ϖ.gapRate_pos k]
             gapRate_le_one := fun k ↦ by split_ifs; exacts [hdAlt1, ϖ.gapRate_le_one k] }
  refine ⟨ϖ', ?_, fun _ _ _ hSD ↦ hSD, by simpa [ϖ'] using hdAltNe⟩
  exact obsLaw_eq_of_never_played_gap_prod_eq hNever (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun j hji ↦ by simp [ϖ', hji]) (by simp [ϖ', hp0])

/-- Deterministic design playing `{2}` in every session, leaving instruction `1` never played. -/
def neverPlayOneDesign : ℕ → Finset ℕ := fun _ ↦ {2}

/-- Concrete channel with $\delta_1 = 1$ and $p_1 = 1$, witnessing upper-boundary identification
when instruction `1` is never played under `neverPlayOneDesign`. -/
noncomputable def unitSightingChannel : FeedbackChannel :=
  { constantCurveChannel with
    relevanceProb := fun _ ↦ 1, gapRate := fun _ ↦ 1
    relevanceProb_nonneg := fun _ ↦ zero_le_one, relevanceProb_le_one := fun _ ↦ le_rfl
    gapRate_pos := fun _ ↦ zero_lt_one, gapRate_le_one := fun _ ↦ le_rfl }

/-- Concrete channel with $p_1 = 0$ and $\delta_1 = 1/2$, witnessing lower-boundary $p_1$
identification when instruction `1` is never played under `neverPlayOneDesign`. -/
noncomputable def zeroRelevanceChannel : FeedbackChannel :=
  { constantCurveChannel with
    relevanceProb := fun _ ↦ 0, gapRate := fun _ ↦ 1 / 2
    relevanceProb_nonneg := fun _ ↦ le_rfl, relevanceProb_le_one := fun _ ↦ zero_le_one
    gapRate_pos := fun _ ↦ by norm_num, gapRate_le_one := fun _ ↦ by norm_num }

/-- Under `neverPlayOneDesign`, `unitSightingChannel` uniquely identifies both $\delta_1 = 1$ and
$p_1 = 1$, while `zeroRelevanceChannel` uniquely identifies $p_1 = 0$. -/
theorem neverPlayOneDesign_boundary_counterexamples :
    (∀ t, 1 ∉ neverPlayOneDesign t) ∧
      (∀ ϖ' : FeedbackChannel,
        obsLaw unitSightingChannel neverPlayOneDesign = obsLaw ϖ' neverPlayOneDesign →
        ϖ'.gapRate 1 = 1 ∧ ϖ'.relevanceProb 1 = 1) ∧
      (∀ ϖ' : FeedbackChannel,
        obsLaw zeroRelevanceChannel neverPlayOneDesign = obsLaw ϖ' neverPlayOneDesign →
        ϖ'.relevanceProb 1 = 0) := by
  have hNever : ∀ t, 1 ∉ neverPlayOneDesign t := fun _ ↦ by simp [neverPlayOneDesign]
  exact ⟨hNever,
    fun _ heq ↦ gapRate_and_relevanceProb_eq_one_of_never_played hNever rfl rfl heq,
    fun _ heq ↦ relevanceProb_eq_zero_of_never_played hNever rfl heq⟩

/-- If the gap-detection rate $\delta$ is common across instructions and a bridge instruction
$j_0$ with $p_{j_0} > 0$ is loaded in session `t_in` and omitted in session `t_out`, then $\delta$
and every relevance probability $p_k$ ($k \in \mathbb{N}$) are identified. -/
theorem common_gapRate_and_relevanceProb_eq_of_obsLaw_eq {ϖ ϖ' : FeedbackChannel}
    {design : ℕ → Finset ℕ} {δ δ' : ℝ} {j₀ t_in t_out : ℕ}
    (hδ : ∀ k, ϖ.gapRate k = δ) (hδ' : ∀ k, ϖ'.gapRate k = δ')
    (hpj₀ : 0 < ϖ.relevanceProb j₀) (hIn : j₀ ∈ design t_in) (hOut : j₀ ∉ design t_out)
    (heq : obsLaw ϖ design = obsLaw ϖ' design) :
    δ = δ' ∧ ∀ k, ϖ.relevanceProb k = ϖ'.relevanceProb k := by
  have hRates := (obsLaw_eq_iff ϖ ϖ' design).mp heq
  have hpj₀Eq : ϖ.relevanceProb j₀ = ϖ'.relevanceProb j₀ := ((hRates t_in j₀).1 hIn).1
  have hOutEq := (hRates t_out j₀).2 hOut
  rw [hδ j₀, hδ' j₀, ← hpj₀Eq] at hOutEq
  have hδEq : δ = δ' := mul_right_cancel₀ hpj₀.ne' hOutEq
  have hδPos : 0 < δ := hδ 0 ▸ ϖ.gapRate_pos 0
  refine ⟨hδEq, fun k ↦ ?_⟩
  by_cases hk : k ∈ design 0
  · exact ((hRates 0 k).1 hk).1
  · have hProd := (hRates 0 k).2 hk
    rw [hδ k, hδ' k, ← hδEq] at hProd
    exact mul_left_cancel₀ hδPos.ne' hProd

end Papers.arxiv_2610_11007
