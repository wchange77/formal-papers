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

public import Papers.arxiv_2610_11007.Policy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edit-Cap Regret Lower Bound

Formalizes the information-theoretic edit-cap regret lower bound of Section 4.4 and Appendix C.5
of Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded Context for LLM Agents: A
Capacitated Assortment Model with Censored Feedback* (`arXiv:2610.11007v1`), in Lean with standard
axioms.

## Main declarations

- `LowerBoundParams`, `exists_lowerBoundParams`: valid parameter tuples for the lower-bound
  shared-dilution instance family, and non-vacuous existence for any positive budget `B`, positive
  token price `κ`, and valid dilution curve `g`.
- `lowerBoundModel`, `lowerBoundChannel`, `lowerBoundGainLaws`,
  `lowerBound_magnitudeCondition`: the family of $N$ shared-dilution magnitude-feedback instances
  indexed by $j \in [N]$ alongside the zero-gain reference instance $j = 0$.
- `lowerBound_netValue_eq`, `lowerBound_isOptimalFile_singleton`,
  `lowerBound_isOptimalFile_eq_singleton`, `lowerBound_optValue_eq`,
  `lowerBound_optValue_sub_netValue_nonneg`, `lowerBound_optValue_sub_netValue_ge_delta`,
  `lowerBound_maxSessionLoss_le`: exact net value, unique singleton optimality of $\{j\}$, gap
  $\Delta$ on files omitting $j$, and bound $\Delta_{\max} \le \Delta + \kappa B$.
- `lowerBound_magSessionKernel_eq_of_notMem`: kernel indistinguishability between instance $j$ and
  reference instance $0$ whenever $j \notin S$.
- `sum_missProb_ge`, `policyRegret_ge_delta_sum_missProb`, `sum_policyRegret_ge`,
  `exists_policyRegret_ge`, `sup'_policyRegret_ge`, `exists_policyRegret_ge_of_four_mul_le`,
  `sup'_policyRegret_ge_of_four_mul_le`: general kernel-indistinguishability counting lower bound
  and average/maximum regret bounds across $j \in [N]$.
- `lowerBound_regret_of_params`, `lowerBound_regret_of_params_sup'`,
  `lowerBound_regret_of_params_editCapped`, `lowerBound_regret_thm`,
  `lowerBound_regret_thm_sup'`, `lowerBound_benchmark_witness`: complete shared-dilution
  magnitude-feedback lower bound and concrete parameter check.

## Source correspondence

- Edit-cap regret lower bound: Section 4.4 (`\label{thm:lower}`) and Appendix C.5
  (`\label{app:regret}`).
- Concrete benchmark parameters: Appendix D.3 (`\label{app:l3}`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_11007

/-! ### Lower-Bound Shared-Dilution Parameters and Instance Family -/

/-- Parameter tuple `(c, B, p, θ, a, κ, η, δ, g)` generating the $N$-instance lower-bound family
with shared dilution, noiseless gains, and no harm. -/
structure LowerBoundParams where
  /-- Common instruction token cost $c \in (0, B]$. -/
  c : ℝ
  /-- Token budget $B > 0$. -/
  B : ℝ
  /-- Common relevance probability $p \in (0, 1]$. -/
  p : ℝ
  /-- Common intrinsic compliance $\theta > 0$. -/
  theta : ℝ
  /-- Common attention load $a > 0$. -/
  a : ℝ
  /-- Token price $\kappa > 0$. -/
  kappa : ℝ
  /-- Harm-flag detection rate $\eta \in (0, 1]$. -/
  eta : ℝ
  /-- Gap detection rate $\delta \in (0, 1]$. -/
  delta : ℝ
  /-- Shared dilution curve $g : [0, \infty) \to (0, 1]$. -/
  g : ℝ → ℝ
  /-- Token cost $c$ is strictly positive. -/
  c_pos : 0 < c
  /-- Token cost $c$ fits within budget $B$. -/
  c_le_B : c ≤ B
  /-- Relevance probability $p$ is strictly positive. -/
  p_pos : 0 < p
  /-- Relevance probability $p$ is at most $1$. -/
  p_le_one : p ≤ 1
  /-- Intrinsic compliance $\theta$ is strictly positive. -/
  theta_pos : 0 < theta
  /-- Attention load $a$ is strictly positive. -/
  a_pos : 0 < a
  /-- Token price $\kappa$ is strictly positive. -/
  kappa_pos : 0 < kappa
  /-- Harm-flag detection rate $\eta$ is strictly positive. -/
  eta_pos : 0 < eta
  /-- Harm-flag detection rate $\eta$ is at most $1$. -/
  eta_le_one : eta ≤ 1
  /-- Gap detection rate $\delta$ is strictly positive. -/
  delta_pos : 0 < delta
  /-- Gap detection rate $\delta$ is at most $1$. -/
  delta_le_one : delta ≤ 1
  /-- Dilution curve $g$ is strictly positive on $[0, \infty)$. -/
  g_pos : ∀ x, 0 ≤ x → 0 < g x
  /-- Dilution curve $g$ is at most $1$ on $[0, \infty)$. -/
  g_le_one : ∀ x, 0 ≤ x → g x ≤ 1
  /-- Dilution curve $g$ is nonincreasing on $[0, \infty)$. -/
  g_antitone : AntitoneOn g (Set.Ici 0)
  /-- Dilution curve satisfies $g(0) = 1$. -/
  g_zero : g 0 = 1
  /-- Singleton compliance $\theta g(a)$ is strictly less than $1$. -/
  theta_g_lt_one : theta * g a < 1
  /-- Setup cost $\kappa c$ is strictly smaller than singleton gross value $p \theta g(a)$. -/
  kappa_c_lt : kappa * c < p * theta * g a

namespace LowerBoundParams

/-- Standalone value gap $\Delta = p \theta g(a) - \kappa c > 0$ of missing the active
instruction. -/
def deltaGap (P : LowerBoundParams) : ℝ :=
  P.p * P.theta * P.g P.a - P.kappa * P.c

/-- Definitional unfolding lemma for `LowerBoundParams.deltaGap`. -/
theorem deltaGap_def (P : LowerBoundParams) :
    P.deltaGap = P.p * P.theta * P.g P.a - P.kappa * P.c := by
  unfold deltaGap; rfl

/-- The value gap $\Delta$ is strictly positive. -/
theorem deltaGap_pos (P : LowerBoundParams) : 0 < P.deltaGap := by
  rw [P.deltaGap_def]
  linarith [P.kappa_c_lt]

/-- Budget $B$ is strictly positive. -/
theorem B_pos (P : LowerBoundParams) : 0 < P.B :=
  lt_of_lt_of_le P.c_pos P.c_le_B

/-- Budget $B$ is nonnegative. -/
theorem B_nonneg (P : LowerBoundParams) : 0 ≤ P.B :=
  P.B_pos.le

end LowerBoundParams

/-- For any budget $B > 0$, token price $\kappa > 0$, and valid dilution curve $g$, there exist
parameters `LowerBoundParams` realizing the lower-bound instance family. -/
theorem exists_lowerBoundParams {B kappa : ℝ} (hB : 0 < B) (hKappa : 0 < kappa)
    (g : ℝ → ℝ) (hgPos : ∀ x, 0 ≤ x → 0 < g x) (hgLe : ∀ x, 0 ≤ x → g x ≤ 1)
    (hgAnti : AntitoneOn g (Set.Ici 0)) (hgZero : g 0 = 1) :
    ∃ P : LowerBoundParams, P.B = B ∧ P.kappa = kappa ∧ P.g = g := by
  have hg1Pos : 0 < g 1 := hgPos 1 zero_le_one
  let theta : ℝ := 1 / (2 * g 1)
  let c : ℝ := min B (1 / (4 * kappa))
  have hThetaPos : 0 < theta := by positivity
  have hcPos : 0 < c := lt_min hB (by positivity)
  have hcLeB : c ≤ B := min_le_left _ _
  have hcLeQuarter : c ≤ 1 / (4 * kappa) := min_le_right _ _
  have hThetaG : theta * g 1 = 1 / 2 := by
    dsimp [theta]
    field_simp [hg1Pos.ne']
  have hKappaC : kappa * c ≤ 1 / 4 := by
    calc
      kappa * c ≤ kappa * (1 / (4 * kappa)) := mul_le_mul_of_nonneg_left hcLeQuarter hKappa.le
      _ = 1 / 4 := by field_simp [hKappa.ne']
  refine ⟨{
    c := c
    B := B
    p := 1
    theta := theta
    a := 1
    kappa := kappa
    eta := 1
    delta := 1
    g := g
    c_pos := hcPos
    c_le_B := hcLeB
    p_pos := zero_lt_one
    p_le_one := le_rfl
    theta_pos := hThetaPos
    a_pos := zero_lt_one
    kappa_pos := hKappa
    eta_pos := zero_lt_one
    eta_le_one := le_rfl
    delta_pos := zero_lt_one
    delta_le_one := le_rfl
    g_pos := hgPos
    g_le_one := hgLe
    g_antitone := hgAnti
    g_zero := hgZero
    theta_g_lt_one := by linarith
    kappa_c_lt := by linarith
  }, rfl, rfl, rfl⟩

/-- Lower-bound shared-dilution assortment model for instance `j : ℕ` (`j = 0` is the reference
zero-gain instance; `j ≥ 1` gives gain `1` to instruction `j` and `0` to all others). -/
noncomputable def lowerBoundModel (P : LowerBoundParams) (j : ℕ) : SharedDilutionModel where
  tokenCost := fun _ ↦ P.c
  cMin := P.c
  relevanceProb := fun _ ↦ P.p
  conditionalGain := fun i ↦ if j ≠ 0 ∧ i = j then 1 else 0
  tokenPrice := P.kappa
  intrinsicCompliance := fun _ ↦ P.theta
  attentionLoad := fun _ ↦ P.a
  dilutionCurve := P.g
  cMin_pos := P.c_pos
  cMin_le := fun _ ↦ le_rfl
  relevanceProb_nonneg := fun _ ↦ P.p_pos.le
  relevanceProb_le_one := fun _ ↦ P.p_le_one
  tokenPrice_pos := P.kappa_pos
  bddAbove_itemValue := by
    refine ⟨P.p, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hij : j ≠ 0 ∧ i = j
    · simp [hij]
    · simp [hij, P.p_pos.le]
  intrinsicCompliance_pos := fun _ ↦ P.theta_pos
  attentionLoad_pos := fun _ ↦ P.a_pos
  dilutionCurve_pos := P.g_pos
  dilutionCurve_le_one := P.g_le_one
  dilutionCurve_antitone := P.g_antitone
  dilutionCurve_zero := P.g_zero
  singleton_compliance_lt_one := fun _ ↦ P.theta_g_lt_one

/-- Lower-bound censored feedback channel for instance `j : ℕ` with no harm ($h_i = 0$) and
constant flag rates `η`, `δ`. -/
noncomputable def lowerBoundChannel (P : LowerBoundParams) (j : ℕ) : FeedbackChannel :=
  FeedbackChannel.ofSharedDilutionModel (lowerBoundModel P j)
    (fun _ ↦ 0) (fun i ↦ if j ≠ 0 ∧ i = j then 1 else 0) (fun _ ↦ 0)
    (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    (fun i ↦ by split_ifs <;> norm_num) (fun _ ↦ le_rfl)
    P.eta P.eta_pos P.eta_le_one
    (fun _ ↦ P.delta) (fun _ ↦ P.delta_pos) (fun _ ↦ P.delta_le_one)

/-- Noiseless conditional gain laws (`diracGainLaws`) for `lowerBoundChannel P j`. -/
noncomputable def lowerBoundGainLaws (P : LowerBoundParams) (j : ℕ) :
    GainLaws (lowerBoundChannel P j) :=
  diracGainLaws (lowerBoundChannel P j)

/-- Magnitude-feedback assumption holds for `lowerBoundChannel P j` with `pMin := P.p`. -/
noncomputable def lowerBound_magnitudeCondition (P : LowerBoundParams) (j : ℕ) :
    MagnitudeCondition (lowerBoundChannel P j) (lowerBoundGainLaws P j) where
  pMin := P.p
  pMin_pos := P.p_pos
  pMin_le := fun _ ↦ le_rfl
  posLaw_mem_Icc := fun i ↦ by
    dsimp [lowerBoundGainLaws]
    rw [diracGainLaws_posLaw]
    refine (ae_dirac_iff (p := fun x : ℝ ↦ x ∈ Set.Icc (-1 : ℝ) 1) measurableSet_Icc).mpr ?_
    simp only [lowerBoundChannel, FeedbackChannel.ofSharedDilutionModel_gainPos, Set.mem_Icc]
    split_ifs <;> norm_num
  negLaw_mem_Icc := fun i ↦ by
    dsimp [lowerBoundGainLaws]
    rw [diracGainLaws_negLaw]
    refine (ae_dirac_iff (p := fun x : ℝ ↦ x ∈ Set.Icc (-1 : ℝ) 1) measurableSet_Icc).mpr ?_
    simp only [lowerBoundChannel, FeedbackChannel.ofSharedDilutionModel_lossNeg, Set.mem_Icc]
    norm_num

/-! ### Projection Simplifications, Net Value, and Singleton Optimality -/

/-- Projection simp lemma for `lowerBoundModel` token cost. -/
@[simp]
theorem lowerBoundModel_tokenCost (P : LowerBoundParams) (j i : ℕ) :
    (lowerBoundModel P j).tokenCost i = P.c := by
  unfold lowerBoundModel; rfl

/-- Projection simp lemma for `lowerBoundModel` minimum token cost. -/
@[simp]
theorem lowerBoundModel_cMin (P : LowerBoundParams) (j : ℕ) :
    (lowerBoundModel P j).cMin = P.c := by
  unfold lowerBoundModel; rfl

/-- Projection simp lemma for `lowerBoundModel` relevance probability. -/
@[simp]
theorem lowerBoundModel_relevanceProb (P : LowerBoundParams) (j i : ℕ) :
    (lowerBoundModel P j).relevanceProb i = P.p := by
  unfold lowerBoundModel; rfl

/-- Projection simp lemma for `lowerBoundModel` conditional gain. -/
@[simp]
theorem lowerBoundModel_conditionalGain (P : LowerBoundParams) (j i : ℕ) :
    (lowerBoundModel P j).conditionalGain i = if j ≠ 0 ∧ i = j then 1 else 0 := by
  unfold lowerBoundModel; rfl

/-- Projection simp lemma for `lowerBoundModel` token price. -/
@[simp]
theorem lowerBoundModel_tokenPrice (P : LowerBoundParams) (j : ℕ) :
    (lowerBoundModel P j).tokenPrice = P.kappa := by
  unfold lowerBoundModel; rfl

/-- Projection simp lemma for `lowerBoundModel` intrinsic compliance. -/
@[simp]
theorem lowerBoundModel_intrinsicCompliance (P : LowerBoundParams) (j i : ℕ) :
    (lowerBoundModel P j).intrinsicCompliance i = P.theta := by
  unfold lowerBoundModel; rfl

/-- Projection simp lemma for `lowerBoundModel` attention load. -/
@[simp]
theorem lowerBoundModel_attentionLoad (P : LowerBoundParams) (j i : ℕ) :
    (lowerBoundModel P j).attentionLoad i = P.a := by
  unfold lowerBoundModel; rfl

/-- Projection simp lemma for `lowerBoundModel` dilution curve. -/
@[simp]
theorem lowerBoundModel_dilutionCurve (P : LowerBoundParams) (j : ℕ) :
    (lowerBoundModel P j).dilutionCurve = P.g := by
  unfold lowerBoundModel; rfl

/-- File token cost under `lowerBoundModel P j` equals `P.c * S.card`. -/
theorem lowerBoundModel_fileCost (P : LowerBoundParams) (j : ℕ) (S : Finset ℕ) :
    (lowerBoundModel P j).toAssortmentModel.fileCost S = P.c * (S.card : ℝ) := by
  simp [AssortmentModel.fileCost_def, fileCost_def, mul_comm]

/-- File attention load under `lowerBoundModel P j` equals `S.card * P.a`. -/
@[simp]
theorem lowerBoundModel_fileLoad (P : LowerBoundParams) (j : ℕ) (S : Finset ℕ) :
    (lowerBoundModel P j).fileLoad S = (S.card : ℝ) * P.a := by
  simp [SharedDilutionModel.fileLoad_def]

/-- Exact formula for net per-session value $R_j(S)$ in the lower-bound family when `j ≥ 1`. -/
theorem lowerBound_netValue_eq (P : LowerBoundParams) {j : ℕ} (hj : j ≠ 0) (S : Finset ℕ) :
    (lowerBoundModel P j).toAssortmentModel.netValue S =
      (if j ∈ S then P.p * P.theta * P.g ((S.card : ℝ) * P.a) else 0) -
        P.kappa * P.c * (S.card : ℝ) := by
  rw [AssortmentModel.netValue_def, netValue_def, ← AssortmentModel.grossValue_def,
    SharedDilutionModel.grossValue_eq]
  simp only [AssortmentModel.itemValue_def, SharedDilutionModel.toAssortmentModel_relevanceProb,
    SharedDilutionModel.toAssortmentModel_conditionalGain,
    SharedDilutionModel.toAssortmentModel_tokenPrice,
    SharedDilutionModel.toAssortmentModel_tokenCost,
    lowerBoundModel_relevanceProb, lowerBoundModel_conditionalGain,
    lowerBoundModel_intrinsicCompliance, lowerBoundModel_dilutionCurve,
    lowerBoundModel_fileLoad, lowerBoundModel_tokenPrice, lowerBoundModel_tokenCost,
    fileCost_def]
  have hSum :
      (∑ i ∈ S, (P.p * (if j ≠ 0 ∧ i = j then (1 : ℝ) else 0)) * P.theta) =
        if j ∈ S then P.p * P.theta else 0 := by
    have hCon :
        (∑ i ∈ S, (P.p * (if j ≠ 0 ∧ i = j then (1 : ℝ) else 0)) * P.theta) =
          ∑ i ∈ S, if i = j then P.p * P.theta else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = j <;> simp [hj, hi]
    rw [hCon, Finset.sum_ite_eq']
  have hCost : ∑ _i ∈ S, P.c = (S.card : ℝ) * P.c := by simp
  rw [hSum, hCost]
  by_cases hjS : j ∈ S <;> simp [hjS] <;> ring

/-- Singleton value $R_j(\{j\})$ equals $\Delta = p \theta g(a) - \kappa c$ for $j \ge 1$. -/
theorem lowerBound_netValue_singleton (P : LowerBoundParams) {j : ℕ} (hj : j ≠ 0) :
    (lowerBoundModel P j).toAssortmentModel.netValue {j} = P.deltaGap := by
  rw [lowerBound_netValue_eq P hj {j}, P.deltaGap_def]
  simp

/-- For every file `S` (feasible or not), $R_j(S) \le \Delta = R_j(\{j\})$. -/
theorem lowerBound_netValue_le_deltaGap (P : LowerBoundParams) {j : ℕ} (hj : j ≠ 0)
    (S : Finset ℕ) :
    (lowerBoundModel P j).toAssortmentModel.netValue S ≤ P.deltaGap := by
  rw [lowerBound_netValue_eq P hj S, P.deltaGap_def]
  by_cases hjS : j ∈ S
  · have hCardOne : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨j, hjS⟩
    have haLe : P.a ≤ (S.card : ℝ) * P.a := by nlinarith [P.a_pos]
    have hgLe : P.g ((S.card : ℝ) * P.a) ≤ P.g P.a :=
      P.g_antitone P.a_pos.le (mul_nonneg (Nat.cast_nonneg _) P.a_pos.le) haLe
    have hGainLe : P.p * P.theta * P.g ((S.card : ℝ) * P.a) ≤ P.p * P.theta * P.g P.a :=
      mul_le_mul_of_nonneg_left hgLe (mul_nonneg P.p_pos.le P.theta_pos.le)
    have hCostLe : P.kappa * P.c ≤ P.kappa * P.c * (S.card : ℝ) := by
      nlinarith [mul_pos P.kappa_pos P.c_pos]
    simp only [hjS, ↓reduceIte]
    linarith
  · have hCostNonneg : 0 ≤ P.kappa * P.c * (S.card : ℝ) :=
      mul_nonneg (mul_nonneg P.kappa_pos.le P.c_pos.le) (Nat.cast_nonneg _)
    simp only [hjS, ↓reduceIte, zero_sub]
    linarith [P.kappa_c_lt]

/-- For every file $S$ omitting $j$, $R_j(S) \le 0$. -/
theorem lowerBound_netValue_le_zero_of_notMem (P : LowerBoundParams) {j : ℕ} (hj : j ≠ 0)
    {S : Finset ℕ} (hjS : j ∉ S) :
    (lowerBoundModel P j).toAssortmentModel.netValue S ≤ 0 := by
  rw [lowerBound_netValue_eq P hj S]
  simp only [hjS, ↓reduceIte, zero_sub]
  have hNonneg : 0 ≤ P.kappa * P.c * (S.card : ℝ) :=
    mul_nonneg (mul_nonneg P.kappa_pos.le P.c_pos.le) (Nat.cast_nonneg _)
  linarith

/-- Every file $S \ne \{j\}$ has strictly smaller net value than $\{j\}$ under instance
$j \ge 1$. -/
theorem lowerBound_netValue_lt_deltaGap_of_ne (P : LowerBoundParams) {j : ℕ} (hj : j ≠ 0)
    {S : Finset ℕ} (hNe : S ≠ {j}) :
    (lowerBoundModel P j).toAssortmentModel.netValue S < P.deltaGap := by
  by_cases hjS : j ∈ S
  · have hSub : ({j} : Finset ℕ) ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hjS, hNe.symm⟩
    have hCardTwo : (2 : ℝ) ≤ (S.card : ℝ) := by
      have hGt : 1 < S.card := by simpa using Finset.card_lt_card hSub
      exact_mod_cast hGt
    rw [lowerBound_netValue_eq P hj S, P.deltaGap_def]
    have haLe : P.a ≤ (S.card : ℝ) * P.a := by nlinarith [P.a_pos]
    have hgLe : P.g ((S.card : ℝ) * P.a) ≤ P.g P.a :=
      P.g_antitone P.a_pos.le (mul_nonneg (Nat.cast_nonneg _) P.a_pos.le) haLe
    have hGainLe : P.p * P.theta * P.g ((S.card : ℝ) * P.a) ≤ P.p * P.theta * P.g P.a :=
      mul_le_mul_of_nonneg_left hgLe (mul_nonneg P.p_pos.le P.theta_pos.le)
    have hCostLt : P.kappa * P.c < P.kappa * P.c * (S.card : ℝ) := by
      nlinarith [mul_pos P.kappa_pos P.c_pos]
    simp only [hjS, ↓reduceIte]
    linarith
  · exact lt_of_le_of_lt (lowerBound_netValue_le_zero_of_notMem P hj hjS) P.deltaGap_pos

/-- Under instance $j \in [N]$, the singleton file $\{j\}$ is optimal. -/
theorem lowerBound_isOptimalFile_singleton (P : LowerBoundParams) {N j : ℕ}
    (hjPool : j ∈ pool N) :
    (lowerBoundModel P j).toAssortmentModel.IsOptimalFile P.B N {j} := by
  have hj : j ≠ 0 := (pos_of_mem_pool hjPool).ne'
  rw [AssortmentModel.isOptimalFile_def, isOptimalFile_def, isFeasibleFile_def]
  refine ⟨⟨Finset.singleton_subset_iff.mpr hjPool, ?_⟩, fun S' _ ↦ ?_⟩
  · simp [fileCost_def, P.c_le_B]
  · change (lowerBoundModel P j).toAssortmentModel.netValue S' ≤
        (lowerBoundModel P j).toAssortmentModel.netValue {j}
    rw [lowerBound_netValue_singleton P hj]
    exact lowerBound_netValue_le_deltaGap P hj S'

/-- Under instance $j \in [N]$, the optimal value is $R_j(\{j\}) = \Delta$. -/
theorem lowerBound_optValue_eq (P : LowerBoundParams) {N j : ℕ} (hjPool : j ∈ pool N) :
    optValue (lowerBoundModel P j).toAssortmentModel.tokenCost
      (lowerBoundModel P j).toAssortmentModel.itemValue
      (lowerBoundModel P j).toAssortmentModel.compliance
      (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N = P.deltaGap := by
  have hj : j ≠ 0 := (pos_of_mem_pool hjPool).ne'
  rw [optValue_eq_of_isOptimalFile P.B_nonneg (lowerBound_isOptimalFile_singleton P hjPool)]
  exact lowerBound_netValue_singleton P hj

/-- Under instance $j \in [N]$, $\{j\}$ is the unique optimal file in `[N]`. -/
theorem lowerBound_isOptimalFile_eq_singleton (P : LowerBoundParams) {N j : ℕ}
    (hjPool : j ∈ pool N) {S : Finset ℕ}
    (hOpt : (lowerBoundModel P j).toAssortmentModel.IsOptimalFile P.B N S) :
    S = {j} := by
  have hj : j ≠ 0 := (pos_of_mem_pool hjPool).ne'
  by_contra hNe
  have hValEq : (lowerBoundModel P j).toAssortmentModel.netValue S = P.deltaGap := by
    rw [← lowerBound_optValue_eq P hjPool]
    exact (optValue_eq_of_isOptimalFile P.B_nonneg hOpt).symm
  have hLt := lowerBound_netValue_lt_deltaGap_of_ne P hj hNe
  linarith

/-- Per-session regret $\Delta - R_j(S)$ is nonnegative for every file `S : Finset ℕ`. -/
theorem lowerBound_optValue_sub_netValue_nonneg (P : LowerBoundParams) {N j : ℕ}
    (hjPool : j ∈ pool N) (S : Finset ℕ) :
    0 ≤ optValue (lowerBoundModel P j).toAssortmentModel.tokenCost
        (lowerBoundModel P j).toAssortmentModel.itemValue
        (lowerBoundModel P j).toAssortmentModel.compliance
        (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N -
      (lowerBoundModel P j).toAssortmentModel.netValue S := by
  have hj : j ≠ 0 := (pos_of_mem_pool hjPool).ne'
  rw [lowerBound_optValue_eq P hjPool]
  linarith [lowerBound_netValue_le_deltaGap P hj S]

/-- Missing $j$ ($j \notin S$) incurs per-session regret at least $\Delta$. -/
theorem lowerBound_optValue_sub_netValue_ge_delta (P : LowerBoundParams) {N j : ℕ}
    (hjPool : j ∈ pool N) {S : Finset ℕ} (hjS : j ∉ S) :
    P.deltaGap ≤ optValue (lowerBoundModel P j).toAssortmentModel.tokenCost
        (lowerBoundModel P j).toAssortmentModel.itemValue
        (lowerBoundModel P j).toAssortmentModel.compliance
        (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N -
      (lowerBoundModel P j).toAssortmentModel.netValue S := by
  have hj : j ≠ 0 := (pos_of_mem_pool hjPool).ne'
  rw [lowerBound_optValue_eq P hjPool]
  linarith [lowerBound_netValue_le_zero_of_notMem P hj hjS]

/-- Maximum per-session loss under instance $j \in [N]$ satisfies
$\Delta_{\max} \le \Delta + \kappa B$. -/
theorem lowerBound_maxSessionLoss_le (P : LowerBoundParams) {N j : ℕ} (hjPool : j ∈ pool N) :
    maxSessionLoss (lowerBoundModel P j).toAssortmentModel.tokenCost
      (lowerBoundModel P j).toAssortmentModel.itemValue
      (lowerBoundModel P j).toAssortmentModel.compliance
      (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N ≤
        P.deltaGap + P.kappa * P.B := by
  refine maxSessionLoss_le_of_forall P.B_nonneg fun S hFeas ↦ ?_
  rw [lowerBound_optValue_eq P hjPool]
  have hCostLe : (lowerBoundModel P j).toAssortmentModel.fileCost S ≤ P.B := hFeas.2
  have hNetGe : -(P.kappa * P.B) ≤ (lowerBoundModel P j).toAssortmentModel.netValue S := by
    rw [AssortmentModel.netValue_def, netValue_def]
    have hGrossNonneg : 0 ≤ grossValue (lowerBoundModel P j).toAssortmentModel.itemValue
        (lowerBoundModel P j).toAssortmentModel.compliance S := by
      rw [grossValue_def]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hw : 0 ≤ (lowerBoundModel P j).toAssortmentModel.itemValue i := by
        rw [AssortmentModel.itemValue_def]
        refine mul_nonneg P.p_pos.le ?_
        simp only [SharedDilutionModel.toAssortmentModel_conditionalGain,
          lowerBoundModel_conditionalGain]
        split_ifs <;> norm_num
      exact mul_nonneg hw ((lowerBoundModel P j).toAssortmentModel.compliance_nonneg S i)
    have hSetupLe : P.kappa * fileCost (lowerBoundModel P j).toAssortmentModel.tokenCost S ≤
        P.kappa * P.B :=
      mul_le_mul_of_nonneg_left hCostLe P.kappa_pos.le
    simp only [SharedDilutionModel.toAssortmentModel_tokenPrice, lowerBoundModel_tokenPrice]
    linarith
  change P.deltaGap - (lowerBoundModel P j).toAssortmentModel.netValue S ≤
    P.deltaGap + P.kappa * P.B
  linarith

/-! ### Kernel Indistinguishability When $j \notin S$ -/

private theorem lowerBound_cellMeasure_map_magObserve_eq (P : LowerBoundParams) (j : ℕ)
    {S : Finset ℕ} (hjS : j ∉ S) (i : ℕ) :
    (cellMeasure (lowerBoundChannel P j) (lowerBoundGainLaws P j) S i).map
        (magObserveCell (decide (i ∈ S))) =
      (cellMeasure (lowerBoundChannel P 0) (lowerBoundGainLaws P 0) S i).map
        (magObserveCell (decide (i ∈ S))) := by
  rcases eq_or_ne i j with rfl | hij
  · have hDec : decide (i ∈ S) = false := decide_eq_false hjS
    rw [hDec]
    have hMapEq : ∀ (ϖ : FeedbackChannel) (laws : GainLaws ϖ),
        (cellMeasure ϖ laws S i).map (magObserveCell false) =
          (obsCellMeasure ϖ false S i).map (fun sym ↦ (sym, Sum.inl ())) := by
      intro ϖ laws
      have hFun : magObserveCell false =
          (fun sym : ObsSymbol ↦ (sym, Sum.inl ())) ∘ observeCell false := by
        funext x; rw [magObserveCell_false]; rfl
      have hmPair : Measurable (fun sym : ObsSymbol ↦ (sym, (Sum.inl () : Unit ⊕ ℝ))) :=
        measurable_of_countable _
      rw [hFun, ← Measure.map_map hmPair (measurable_observeCell false),
        cellMeasure_map_observeCell]
    rw [hMapEq (lowerBoundChannel P i) (lowerBoundGainLaws P i),
      hMapEq (lowerBoundChannel P 0) (lowerBoundGainLaws P 0)]
    congr 1
    simp [obsCellMeasure_def, lowerBoundChannel]
  · have hCell :
        cellMeasure (lowerBoundChannel P j) (lowerBoundGainLaws P j) S i =
          cellMeasure (lowerBoundChannel P 0) (lowerBoundGainLaws P 0) S i := by
      dsimp [lowerBoundGainLaws]
      have hComp : (lowerBoundModel P j).compliance S i = (lowerBoundModel P 0).compliance S i := by
        by_cases hiS : i ∈ S
        · simp [(lowerBoundModel P j).compliance_of_mem hiS,
            (lowerBoundModel P 0).compliance_of_mem hiS]
        · simp [(lowerBoundModel P j).compliance_of_notMem hiS,
            (lowerBoundModel P 0).compliance_of_notMem hiS]
      simp [cellMeasure_def, lowerBoundChannel, hij, hComp]
    rw [hCell]

/-- Whenever $j \notin S$, the magnitude-feedback single-session observation kernel under instance
`j` agrees identically with the zero-gain reference instance `0`. -/
theorem lowerBound_magSessionKernel_eq_of_notMem (P : LowerBoundParams) (j : ℕ)
    {S : Finset ℕ} (hjS : j ∉ S) :
    magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j) S =
      magSessionKernel (lowerBoundChannel P 0) (lowerBoundGainLaws P 0) S := by
  simp only [magSessionKernel_apply, magSessionMeasure_def]
  congr 1
  funext i
  exact lowerBound_cellMeasure_map_magObserve_eq P j hjS i

/-! ### General Counting and Epoch-Summation Lower Bounds -/

/-- Per-session sum of miss probabilities: for any Markov kernels `K j` matching `K 0` off `j`, any
policy `π` that a.s. adds at most `m` instructions per epoch under `K 0` satisfies
$\sum_{j=1}^N \Pr_j(j \notin S_u) \ge N - m e(u+1)$ for every `u < T`. -/
theorem sum_missProb_ge {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : ℕ → Kernel (Finset ℕ) Obs) [∀ j, IsMarkovKernel (K j)]
    {N L T m u : ℕ} (hAgree : ∀ j ∈ pool N, ∀ S, j ∉ S → K j S = K 0 S)
    (hCap : ∀ᵐ ω ∂trajMeasure π (K 0) T,
      IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω))
    (hu : u < T) :
    (N : ℝ) - ((m * epochOfSession L u : ℕ) : ℝ) ≤
      ∑ j ∈ pool N, (trajMeasure π (K j) T).real {ω | j ∉ playedFile T u ω} := by
  let μ0 := trajMeasure π (K 0) T
  let U : Trajectory Obs T → Finset ℕ := fun ω ↦
    (Finset.Iic u).biUnion fun s ↦ playedFile T s ω
  have hMeasNoHit : ∀ j : ℕ,
      MeasurableSet {ω : Trajectory Obs T | ∀ s ≤ u, j ∉ playedFile T s ω} := by
    intro j
    have : {ω : Trajectory Obs T | ∀ s ≤ u, j ∉ playedFile T s ω} =
        ⋂ s ∈ Finset.Iic u, {ω | j ∉ playedFile T s ω} := by
      ext ω; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun s _ ↦ ?_
    exact (MeasurableSet.of_discrete (s := {S : Finset ℕ | j ∉ S})).preimage
      (measurable_playedFile T s)
  have hMeasHit : ∀ j : ℕ, MeasurableSet {ω : Trajectory Obs T | j ∈ U ω} := by
    intro j
    have hCompl : {ω : Trajectory Obs T | j ∈ U ω} =
        {ω : Trajectory Obs T | ∀ s ≤ u, j ∉ playedFile T s ω}ᶜ := by
      ext ω; simp [U]
    rw [hCompl]
    exact (hMeasNoHit j).compl
  have hTermLe : ∀ j ∈ pool N,
      1 - μ0.real {ω | j ∈ U ω} ≤
        (trajMeasure π (K j) T).real {ω | j ∉ playedFile T u ω} := by
    intro j hj
    have hSub : {ω : Trajectory Obs T | ∀ s ≤ u, j ∉ playedFile T s ω} ⊆
        {ω : Trajectory Obs T | j ∉ playedFile T u ω} :=
      fun ω hω ↦ hω u le_rfl
    have hMono : (trajMeasure π (K j) T).real
          {ω : Trajectory Obs T | ∀ s ≤ u, j ∉ playedFile T s ω} ≤
        (trajMeasure π (K j) T).real {ω | j ∉ playedFile T u ω} :=
      measureReal_mono hSub
    have hNoHitEq :
        (trajMeasure π (K j) T).real
            {ω : Trajectory Obs T | ∀ s ≤ u, j ∉ playedFile T s ω} =
          μ0.real {ω | ∀ s ≤ u, j ∉ playedFile T s ω} := by
      rw [measureReal_def, measureReal_def, trajMeasure_noHit_eq π (hAgree j hj) hu]
    have hComplEq :
        μ0.real {ω | ∀ s ≤ u, j ∉ playedFile T s ω} = 1 - μ0.real {ω | j ∈ U ω} := by
      have hSetEq : {ω : Trajectory Obs T | ∀ s ≤ u, j ∉ playedFile T s ω} =
          {ω : Trajectory Obs T | j ∈ U ω}ᶜ := by
        ext ω; simp [U]
      rw [hSetEq, measureReal_compl (hMeasHit j), probReal_univ]
    linarith
  have hInd : ∀ j : ℕ,
      μ0.real {ω | j ∈ U ω} =
        ∫ ω, ({ω' : Trajectory Obs T | j ∈ U ω'}.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ0 :=
    fun j ↦ (integral_indicator_one (hMeasHit j)).symm
  have hIntTerm : ∀ j : ℕ,
      Integrable
        (fun ω ↦ ({ω' : Trajectory Obs T | j ∈ U ω'}.indicator (fun _ ↦ (1 : ℝ))) ω) μ0 :=
    fun j ↦ (integrable_const (1 : ℝ)).indicator (hMeasHit j)
  have hSumEqInt :
      ∑ j ∈ pool N, μ0.real {ω | j ∈ U ω} =
        ∫ ω, ∑ j ∈ pool N,
          ({ω' : Trajectory Obs T | j ∈ U ω'}.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ0 := by
    simp_rw [hInd]
    rw [integral_finsetSum (pool N) fun j _ ↦ hIntTerm j]
  have hAEBound :
      (fun ω ↦ ∑ j ∈ pool N,
          ({ω' : Trajectory Obs T | j ∈ U ω'}.indicator (fun _ ↦ (1 : ℝ))) ω) ≤ᵐ[μ0]
        fun _ ↦ ((m * epochOfSession L u : ℕ) : ℝ) := by
    filter_upwards [hCap] with ω hω
    have hBool :
        ∑ j ∈ pool N,
            ({ω' : Trajectory Obs T | j ∈ U ω'}.indicator (fun _ ↦ (1 : ℝ))) ω =
          (((pool N).filter fun j ↦ j ∈ U ω).card : ℝ) := by
      have hItem : ∀ j,
          ({ω' : Trajectory Obs T | j ∈ U ω'}.indicator (fun _ ↦ (1 : ℝ))) ω =
            if j ∈ U ω then (1 : ℝ) else 0 := by
        intro j
        by_cases hj : j ∈ U ω <;> simp [Set.indicator, hj]
      simp_rw [hItem]
      convert Finset.sum_boole (fun j ↦ j ∈ U ω) (pool N)
    have hCardLe : ((pool N).filter fun j ↦ j ∈ U ω).card ≤ m * epochOfSession L u :=
      (Finset.card_le_card fun j hj ↦ (Finset.mem_filter.mp hj).2).trans
        (hω.card_biUnion_le hu)
    rw [hBool]
    exact_mod_cast hCardLe
  have hIntSumBound :
      ∑ j ∈ pool N, μ0.real {ω | j ∈ U ω} ≤ ((m * epochOfSession L u : ℕ) : ℝ) := by
    rw [hSumEqInt]
    have hMonoInt := integral_mono_ae
      (integrable_finsetSum (pool N) fun j _ ↦ hIntTerm j)
      (integrable_const ((m * epochOfSession L u : ℕ) : ℝ))
      hAEBound
    have hConst :
        ∫ _ω : Trajectory Obs T, ((m * epochOfSession L u : ℕ) : ℝ) ∂μ0 =
          ((m * epochOfSession L u : ℕ) : ℝ) := by
      simp [integral_const, probReal_univ]
    exact hMonoInt.trans_eq hConst
  have hSumLower :
      ∑ j ∈ pool N, (1 - μ0.real {ω | j ∈ U ω}) ≤
        ∑ j ∈ pool N, (trajMeasure π (K j) T).real {ω | j ∉ playedFile T u ω} :=
    Finset.sum_le_sum hTermLe
  have hSumSplit :
      ∑ j ∈ pool N, (1 - μ0.real {ω | j ∈ U ω}) =
        (N : ℝ) - ∑ j ∈ pool N, μ0.real {ω | j ∈ U ω} := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_pool, nsmul_eq_mul, mul_one]
  linarith

/-- Per-instance regret lower bound from miss probabilities: if per-session suboptimality is
always nonnegative and at least `Δ` whenever `j ∉ S`, then
$\mathrm{Reg}_T \ge \Delta \sum_{u < T} \Pr(j \notin S_u)$. -/
theorem policyRegret_ge_delta_sum_missProb {Obs : Type*} [MeasurableSpace Obs]
    (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N T : ℕ)
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K]
    {j : ℕ} {Δ : ℝ}
    (hNonneg : ∀ S, 0 ≤ optValue c w q κ B N - netValue c w q κ S)
    (hMiss : ∀ S, j ∉ S → Δ ≤ optValue c w q κ B N - netValue c w q κ S)
    (hPool : ∀ u < T, ∀ᵐ ω ∂trajMeasure π K T, playedFile T u ω ⊆ pool N) :
    Δ * ∑ u ∈ Finset.range T, (trajMeasure π K T).real {ω | j ∉ playedFile T u ω} ≤
      policyRegret c w q κ B N T π K := by
  rw [policyRegret_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have huLt : u < T := Finset.mem_range.mp hu
  let μ := trajMeasure π K T
  have hInt : Integrable (fun ω ↦ netValue c w q κ (playedFile T u ω)) μ :=
    integrable_netValue_playedFile c w q κ N T u (hPool u huLt)
  have hMeasMiss : MeasurableSet {ω : Trajectory Obs T | j ∉ playedFile T u ω} :=
    (MeasurableSet.of_discrete (s := {S : Finset ℕ | j ∉ S})).preimage
      (measurable_playedFile T u)
  have hConstOpt :
      ∫ _ω : Trajectory Obs T, optValue c w q κ B N ∂μ = optValue c w q κ B N := by
    simp [integral_const, probReal_univ]
  have hGapInt :
      optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ =
        ∫ ω, (optValue c w q κ B N - netValue c w q κ (playedFile T u ω)) ∂μ := by
    conv_lhs => rw [← hConstOpt]
    exact (integral_sub (integrable_const _) hInt).symm
  have hIndEq :
      Δ * μ.real {ω | j ∉ playedFile T u ω} =
        ∫ ω, ({ω' : Trajectory Obs T | j ∉ playedFile T u ω'}.indicator
          (fun _ ↦ Δ)) ω ∂μ := by
    rw [integral_indicator_const Δ hMeasMiss, smul_eq_mul, mul_comm]
  have hPointLe :
      ∀ ω : Trajectory Obs T,
        ({ω' : Trajectory Obs T | j ∉ playedFile T u ω'}.indicator (fun _ ↦ Δ)) ω ≤
          optValue c w q κ B N - netValue c w q κ (playedFile T u ω) := by
    intro ω
    by_cases hω : j ∉ playedFile T u ω
    · rw [Set.indicator_of_mem hω]
      exact hMiss _ hω
    · rw [Set.indicator_of_notMem hω]
      exact hNonneg _
  rw [hGapInt, hIndEq]
  exact integral_mono ((integrable_const Δ).indicator hMeasMiss)
    ((integrable_const (optValue c w q κ B N)).sub hInt) hPointLe

/-- Epoch-block decomposition and summation over `T ≥ L * ⌊N / m⌋` sessions: summing
`policyRegret` over $j \in [N]$ for any instance family `(c j, w j, q j)` and kernels `K j`
satisfying `K j S = K 0 S` when `j ∉ S` yields at least
$\Delta L \cdot N (\lfloor N/m \rfloor - 1)/2$. -/
theorem sum_policyRegret_ge {Obs : Type*} [MeasurableSpace Obs]
    (c w : ℕ → ℕ → ℝ) (q : ℕ → Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N L T m : ℕ)
    (π : AdaptivePolicy Obs) (K : ℕ → Kernel (Finset ℕ) Obs) [∀ j, IsMarkovKernel (K j)]
    (hL : 1 ≤ L) (_hm : 1 ≤ m) (hT : L * (N / m) ≤ T)
    (hAgree : ∀ j ∈ pool N, ∀ S, j ∉ S → K j S = K 0 S)
    (hCap : ∀ᵐ ω ∂trajMeasure π (K 0) T,
      IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω))
    (hPool : ∀ j ∈ pool N, ∀ u < T, ∀ᵐ ω ∂trajMeasure π (K j) T, playedFile T u ω ⊆ pool N)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hNonneg : ∀ j ∈ pool N, ∀ S,
      0 ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S)
    (hMiss : ∀ j ∈ pool N, ∀ S, j ∉ S →
      Δ ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S) :
    Δ * (L : ℝ) * ((N : ℝ) * (((N / m : ℕ) : ℝ) - 1) / 2) ≤
      ∑ j ∈ pool N, policyRegret (c j) (w j) (q j) κ B N T π (K j) := by
  let nm : ℕ := N / m
  have hRegSum :
      Δ * ∑ u ∈ Finset.range T,
          ∑ j ∈ pool N, (trajMeasure π (K j) T).real {ω | j ∉ playedFile T u ω} ≤
        ∑ j ∈ pool N, policyRegret (c j) (w j) (q j) κ B N T π (K j) := by
    have hPerJ : ∀ j ∈ pool N,
        Δ * ∑ u ∈ Finset.range T, (trajMeasure π (K j) T).real {ω | j ∉ playedFile T u ω} ≤
          policyRegret (c j) (w j) (q j) κ B N T π (K j) :=
      fun j hj ↦ policyRegret_ge_delta_sum_missProb (c j) (w j) (q j) κ B N T π (K j)
        (hNonneg j hj) (hMiss j hj) (hPool j hj)
    calc
      Δ * ∑ u ∈ Finset.range T,
            ∑ j ∈ pool N, (trajMeasure π (K j) T).real {ω | j ∉ playedFile T u ω}
          = ∑ j ∈ pool N, Δ * ∑ u ∈ Finset.range T,
              (trajMeasure π (K j) T).real {ω | j ∉ playedFile T u ω} := by
            rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ j ∈ pool N, policyRegret (c j) (w j) (q j) κ B N T π (K j) :=
            Finset.sum_le_sum hPerJ
  let f : ℕ → ℝ := fun u ↦ ∑ j ∈ pool N, (trajMeasure π (K j) T).real {ω | j ∉ playedFile T u ω}
  have hfNonneg : ∀ u : ℕ, 0 ≤ f u := fun u ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hSubRange : Finset.range (nm * L) ⊆ Finset.range T := by
    intro u hu
    rw [Finset.mem_range] at hu ⊢
    exact lt_of_lt_of_le hu (by simpa [mul_comm] using hT)
  have hRangeDecomp :
      ∑ u ∈ Finset.range (nm * L), f u =
        ∑ e ∈ Finset.Icc 1 nm, ∑ u ∈ Finset.Ico ((e - 1) * L) (e * L), f u := by
    have hPart : Finset.range (nm * L) =
        (Finset.Icc 1 nm).biUnion fun e ↦ Finset.Ico ((e - 1) * L) (e * L) := by
      ext u
      simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · intro hu
        refine ⟨u / L + 1, ⟨Nat.succ_pos _, ?_⟩, ?_, ?_⟩
        · have hDiv : u / L < nm := (Nat.div_lt_iff_lt_mul hL).mpr hu
          omega
        · have hDivSub : u / L + 1 - 1 = u / L := Nat.add_sub_cancel _ 1
          rw [hDivSub, mul_comm]
          exact Nat.mul_div_le u L
        · have hMod : u % L < L := Nat.mod_lt u hL
          have hDecomp : L * (u / L) + u % L = u := Nat.div_add_mod u L
          have hMul : (u / L + 1) * L = L * (u / L) + L := by ring
          omega
      · rintro ⟨e, ⟨_, heNm⟩, _, hUpper⟩
        exact lt_of_lt_of_le hUpper (Nat.mul_le_mul_right L heNm)
    have hDisj : Set.PairwiseDisjoint (Finset.Icc 1 nm : Set ℕ)
        fun e ↦ Finset.Ico ((e - 1) * L) (e * L) := by
      intro e₁ _ e₂ _ hne
      change Disjoint (Finset.Ico ((e₁ - 1) * L) (e₁ * L))
        (Finset.Ico ((e₂ - 1) * L) (e₂ * L))
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_Ico] at hu1 hu2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h12 : e₁ ≤ e₂ - 1 := by omega
        have : e₁ * L ≤ (e₂ - 1) * L := Nat.mul_le_mul_right L h12
        omega
      · have h21 : e₂ ≤ e₁ - 1 := by omega
        have : e₂ * L ≤ (e₁ - 1) * L := Nat.mul_le_mul_right L h21
        omega
    rw [hPart, Finset.sum_biUnion hDisj]
  have hBlockBound : ∀ e ∈ Finset.Icc 1 nm,
      (L : ℝ) * ((N : ℝ) - ((m * e : ℕ) : ℝ)) ≤
        ∑ u ∈ Finset.Ico ((e - 1) * L) (e * L), f u := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have heNm : e ≤ nm := (Finset.mem_Icc.mp he).2
    have hTerm : ∀ u ∈ Finset.Ico ((e - 1) * L) (e * L),
        (N : ℝ) - ((m * e : ℕ) : ℝ) ≤ f u := by
      intro u hu
      have huBounds := Finset.mem_Ico.mp hu
      have huLtT : u < T :=
        lt_of_lt_of_le (lt_of_lt_of_le huBounds.2 (Nat.mul_le_mul_right L heNm))
          (by simpa [mul_comm] using hT)
      have hEpochEq : epochOfSession L u = e := by
        rw [epochOfSession_def]
        have hLo : (e - 1) * L ≤ u := huBounds.1
        have hHi : u < ((e - 1) + 1) * L := by
          have : e = (e - 1) + 1 := by omega
          simpa [← this] using huBounds.2
        have hDiv : u / L = e - 1 := by
          refine Nat.div_eq_of_lt_le hLo ?_
          simpa [Nat.succ_eq_add_one] using hHi
        omega
      simpa [hEpochEq] using sum_missProb_ge π K hAgree hCap huLtT
    have hCardIco : (Finset.Ico ((e - 1) * L) (e * L)).card = L := by
      rw [Nat.card_Ico]
      have hMul : e * L = (e - 1) * L + L := by
        calc
          e * L = (e - 1 + 1) * L := by rw [Nat.sub_add_cancel he1]
          _ = (e - 1) * L + L := by ring
      rw [hMul, Nat.add_sub_cancel_left]
    calc
      (L : ℝ) * ((N : ℝ) - ((m * e : ℕ) : ℝ))
          = ∑ _u ∈ Finset.Ico ((e - 1) * L) (e * L), ((N : ℝ) - ((m * e : ℕ) : ℝ)) := by
            rw [Finset.sum_const, hCardIco, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Finset.Ico ((e - 1) * L) (e * L), f u := Finset.sum_le_sum hTerm
  have hEpochSumEval :
      ∑ e ∈ Finset.Icc 1 nm, (L : ℝ) * ((N : ℝ) - ((m * e : ℕ) : ℝ)) =
        (L : ℝ) * ((N : ℝ) * (nm : ℝ) - (m : ℝ) * (nm : ℝ) * ((nm : ℝ) + 1) / 2) := by
    rw [← Finset.mul_sum]
    congr 1
    have hSumE :
        ∑ e ∈ Finset.Icc 1 nm, (e : ℝ) = (nm : ℝ) * ((nm : ℝ) + 1) / 2 := by
      induction nm with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          push_cast
          ring
    calc
      ∑ e ∈ Finset.Icc 1 nm, ((N : ℝ) - ((m * e : ℕ) : ℝ))
          = ∑ e ∈ Finset.Icc 1 nm, ((N : ℝ) - (m : ℝ) * (e : ℝ)) := by
            refine Finset.sum_congr rfl fun e _ ↦ by push_cast; ring
      _ = (∑ _e ∈ Finset.Icc 1 nm, (N : ℝ)) -
            (m : ℝ) * ∑ e ∈ Finset.Icc 1 nm, (e : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (N : ℝ) * (nm : ℝ) - (m : ℝ) * ((nm : ℝ) * ((nm : ℝ) + 1) / 2) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hSumE]
            have : nm + 1 - 1 = nm := Nat.add_sub_cancel nm 1
            rw [this, mul_comm (nm : ℝ) (N : ℝ)]
      _ = (N : ℝ) * (nm : ℝ) - (m : ℝ) * (nm : ℝ) * ((nm : ℝ) + 1) / 2 := by ring
  have hmNmLe : (m : ℝ) * (nm : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.mul_div_le N m
  have hAlg :
      (N : ℝ) * (((nm : ℕ) : ℝ) - 1) / 2 ≤
        (N : ℝ) * (nm : ℝ) - (m : ℝ) * (nm : ℝ) * ((nm : ℝ) + 1) / 2 := by
    nlinarith [show (0 : ℝ) ≤ (nm : ℝ) + 1 by positivity]
  have hTimeSum :
      (L : ℝ) * ((N : ℝ) * (((nm : ℕ) : ℝ) - 1) / 2) ≤ ∑ u ∈ Finset.range T, f u := by
    calc
      (L : ℝ) * ((N : ℝ) * (((nm : ℕ) : ℝ) - 1) / 2)
          ≤ (L : ℝ) * ((N : ℝ) * (nm : ℝ) - (m : ℝ) * (nm : ℝ) * ((nm : ℝ) + 1) / 2) :=
            mul_le_mul_of_nonneg_left hAlg (Nat.cast_nonneg _)
      _ = ∑ e ∈ Finset.Icc 1 nm, (L : ℝ) * ((N : ℝ) - ((m * e : ℕ) : ℝ)) := hEpochSumEval.symm
      _ ≤ ∑ e ∈ Finset.Icc 1 nm, ∑ u ∈ Finset.Ico ((e - 1) * L) (e * L), f u :=
            Finset.sum_le_sum hBlockBound
      _ = ∑ u ∈ Finset.range (nm * L), f u := hRangeDecomp.symm
      _ ≤ ∑ u ∈ Finset.range T, f u :=
            Finset.sum_le_sum_of_subset_of_nonneg hSubRange fun u _ _ ↦ hfNonneg u
  calc
    Δ * (L : ℝ) * ((N : ℝ) * (((N / m : ℕ) : ℝ) - 1) / 2)
        = Δ * ((L : ℝ) * ((N : ℝ) * (((nm : ℕ) : ℝ) - 1) / 2)) := by ring
    _ ≤ Δ * ∑ u ∈ Finset.range T, f u := mul_le_mul_of_nonneg_left hTimeSum hΔ
    _ ≤ ∑ j ∈ pool N, policyRegret (c j) (w j) (q j) κ B N T π (K j) := hRegSum

/-- Existential worst-case regret bound over `j ∈ pool N`. -/
theorem exists_policyRegret_ge {Obs : Type*} [MeasurableSpace Obs]
    (c w : ℕ → ℕ → ℝ) (q : ℕ → Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N L T m : ℕ)
    (π : AdaptivePolicy Obs) (K : ℕ → Kernel (Finset ℕ) Obs) [∀ j, IsMarkovKernel (K j)]
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hm : 1 ≤ m) (hT : L * (N / m) ≤ T)
    (hAgree : ∀ j ∈ pool N, ∀ S, j ∉ S → K j S = K 0 S)
    (hCap : ∀ᵐ ω ∂trajMeasure π (K 0) T,
      IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω))
    (hPool : ∀ j ∈ pool N, ∀ u < T, ∀ᵐ ω ∂trajMeasure π (K j) T, playedFile T u ω ⊆ pool N)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hNonneg : ∀ j ∈ pool N, ∀ S,
      0 ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S)
    (hMiss : ∀ j ∈ pool N, ∀ S, j ∉ S →
      Δ ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S) :
    ∃ j ∈ pool N,
      Δ * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1) ≤
        policyRegret (c j) (w j) (q j) κ B N T π (K j) := by
  have hPoolNe : (pool N).Nonempty := ⟨1, mem_pool_iff.mpr ⟨le_rfl, hN⟩⟩
  have hSum := sum_policyRegret_ge c w q κ B N L T m π K hL hm hT hAgree hCap hPool hΔ
    hNonneg hMiss
  by_contra hAllLt
  push Not at hAllLt
  have hStrict :
      ∑ j ∈ pool N, policyRegret (c j) (w j) (q j) κ B N T π (K j) <
        ∑ _j ∈ pool N, (Δ * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1)) :=
    Finset.sum_lt_sum_of_nonempty hPoolNe hAllLt
  have hSumEq :
      ∑ _j ∈ pool N, (Δ * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1)) =
        Δ * (L : ℝ) * ((N : ℝ) * (((N / m : ℕ) : ℝ) - 1) / 2) := by
    rw [Finset.sum_const, card_pool, nsmul_eq_mul]
    ring
  linarith

/-- Explicit `Finset.sup'` maximum regret bound over `j ∈ pool N`. -/
theorem sup'_policyRegret_ge {Obs : Type*} [MeasurableSpace Obs]
    (c w : ℕ → ℕ → ℝ) (q : ℕ → Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N L T m : ℕ)
    (π : AdaptivePolicy Obs) (K : ℕ → Kernel (Finset ℕ) Obs) [∀ j, IsMarkovKernel (K j)]
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hm : 1 ≤ m) (hT : L * (N / m) ≤ T)
    (hAgree : ∀ j ∈ pool N, ∀ S, j ∉ S → K j S = K 0 S)
    (hCap : ∀ᵐ ω ∂trajMeasure π (K 0) T,
      IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω))
    (hPool : ∀ j ∈ pool N, ∀ u < T, ∀ᵐ ω ∂trajMeasure π (K j) T, playedFile T u ω ⊆ pool N)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hNonneg : ∀ j ∈ pool N, ∀ S,
      0 ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S)
    (hMiss : ∀ j ∈ pool N, ∀ S, j ∉ S →
      Δ ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S) :
    Δ * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1) ≤
      (pool N).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, hN⟩⟩
        (fun j ↦ policyRegret (c j) (w j) (q j) κ B N T π (K j)) := by
  obtain ⟨j, hjMem, hjLe⟩ := exists_policyRegret_ge c w q κ B N L T m π K hN hL hm hT hAgree
    hCap hPool hΔ hNonneg hMiss
  exact hjLe.trans (Finset.le_sup' (fun j ↦ policyRegret (c j) (w j) (q j) κ B N T π (K j)) hjMem)

/-- Arithmetic inequality: when `1 ≤ m` and `4 * m ≤ N`, `N / (2 * m) ≤ (N / m : ℕ) - 1`. -/
theorem div_two_mul_le_floor_div_sub_one {N m : ℕ} (hm : 1 ≤ m) (h4m : 4 * m ≤ N) :
    (N : ℝ) / (2 * (m : ℝ)) ≤ ((N / m : ℕ) : ℝ) - 1 := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hModLt : N % m < m := Nat.mod_lt N hm
  have hDivAddMod : (m : ℝ) * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N m
  have hModLtR : ((N % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hModLt
  have h4mR : 4 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4m
  have hNmGt : (N : ℝ) / (m : ℝ) - 1 < ((N / m : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hmPos]
    linarith
  have hNmMinusOneGe : (N : ℝ) / (2 * (m : ℝ)) ≤ (N : ℝ) / (m : ℝ) - 2 := by
    have hDiff : (N : ℝ) / (m : ℝ) - 2 - (N : ℝ) / (2 * (m : ℝ)) =
        ((N : ℝ) - 4 * (m : ℝ)) / (2 * (m : ℝ)) := by
      field_simp [hmPos.ne']
      ring
    have hDiffNonneg : 0 ≤ (N : ℝ) / (m : ℝ) - 2 - (N : ℝ) / (2 * (m : ℝ)) := by
      rw [hDiff]
      exact div_nonneg (by linarith) (by positivity)
    linarith
  linarith

/-- Explicit `N ≥ 4m` existential regret lower bound:
$\max_j \mathrm{Reg}_T(j) \ge \Delta L N / (4m)$. -/
theorem exists_policyRegret_ge_of_four_mul_le {Obs : Type*} [MeasurableSpace Obs]
    (c w : ℕ → ℕ → ℝ) (q : ℕ → Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N L T m : ℕ)
    (π : AdaptivePolicy Obs) (K : ℕ → Kernel (Finset ℕ) Obs) [∀ j, IsMarkovKernel (K j)]
    (h4m : 4 * m ≤ N) (hL : 1 ≤ L) (hm : 1 ≤ m) (hT : L * (N / m) ≤ T)
    (hAgree : ∀ j ∈ pool N, ∀ S, j ∉ S → K j S = K 0 S)
    (hCap : ∀ᵐ ω ∂trajMeasure π (K 0) T,
      IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω))
    (hPool : ∀ j ∈ pool N, ∀ u < T, ∀ᵐ ω ∂trajMeasure π (K j) T, playedFile T u ω ⊆ pool N)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hNonneg : ∀ j ∈ pool N, ∀ S,
      0 ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S)
    (hMiss : ∀ j ∈ pool N, ∀ S, j ∉ S →
      Δ ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S) :
    ∃ j ∈ pool N,
      Δ * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) ≤
        policyRegret (c j) (w j) (q j) κ B N T π (K j) := by
  have hN : 1 ≤ N := by omega
  obtain ⟨j, hjMem, hjLe⟩ := exists_policyRegret_ge c w q κ B N L T m π K hN hL hm hT hAgree
    hCap hPool hΔ hNonneg hMiss
  have hStep : Δ * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) ≤
      Δ * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1) := by
    have hEq : Δ * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) =
        (Δ * (L : ℝ) / 2) * ((N : ℝ) / (2 * (m : ℝ))) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (div_two_mul_le_floor_div_sub_one hm h4m) (by positivity)
  exact ⟨j, hjMem, hStep.trans hjLe⟩

/-- Explicit `N ≥ 4m` `Finset.sup'` regret lower bound:
$\max_j \mathrm{Reg}_T(j) \ge \Delta L N / (4m)$. -/
theorem sup'_policyRegret_ge_of_four_mul_le {Obs : Type*} [MeasurableSpace Obs]
    (c w : ℕ → ℕ → ℝ) (q : ℕ → Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N L T m : ℕ)
    (π : AdaptivePolicy Obs) (K : ℕ → Kernel (Finset ℕ) Obs) [∀ j, IsMarkovKernel (K j)]
    (h4m : 4 * m ≤ N) (hL : 1 ≤ L) (hm : 1 ≤ m) (hT : L * (N / m) ≤ T)
    (hAgree : ∀ j ∈ pool N, ∀ S, j ∉ S → K j S = K 0 S)
    (hCap : ∀ᵐ ω ∂trajMeasure π (K 0) T,
      IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω))
    (hPool : ∀ j ∈ pool N, ∀ u < T, ∀ᵐ ω ∂trajMeasure π (K j) T, playedFile T u ω ⊆ pool N)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hNonneg : ∀ j ∈ pool N, ∀ S,
      0 ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S)
    (hMiss : ∀ j ∈ pool N, ∀ S, j ∉ S →
      Δ ≤ optValue (c j) (w j) (q j) κ B N - netValue (c j) (w j) (q j) κ S) :
    Δ * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) ≤
      (pool N).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ policyRegret (c j) (w j) (q j) κ B N T π (K j)) := by
  have hN : 1 ≤ N := by omega
  have hSup := sup'_policyRegret_ge c w q κ B N L T m π K hN hL hm hT hAgree hCap hPool hΔ
    hNonneg hMiss
  have hStep : Δ * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) ≤
      Δ * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1) := by
    have hEq : Δ * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) =
        (Δ * (L : ℝ) / 2) * ((N : ℝ) / (2 * (m : ℝ))) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (div_two_mul_le_floor_div_sub_one hm h4m) (by positivity)
  exact hStep.trans hSup

/-! ### Complete Shared-Dilution Magnitude-Feedback Lower Bound -/

/-- Regret lower bound on any concrete `LowerBoundParams` family `P`, for both the
`⌊N / m⌋ - 1` form and the `N ≥ 4m` form (`∃ j ∈ [N]`). -/
theorem lowerBound_regret_of_params (P : LowerBoundParams)
    {N L T m : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hm : 1 ≤ m) (hT : L * (N / m) ≤ T)
    (π : AdaptivePolicy (ℕ → ObsSymbol × (Unit ⊕ ℝ)))
    (hCap : ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P 0)
        (lowerBoundGainLaws P 0)) T,
      IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω))
    (hPool : ∀ j ∈ pool N, ∀ u < T,
      ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P j)
        (lowerBoundGainLaws P j)) T,
      playedFile T u ω ⊆ pool N) :
    (∃ j ∈ pool N,
      P.deltaGap * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1) ≤
        policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
          (lowerBoundModel P j).toAssortmentModel.itemValue
          (lowerBoundModel P j).toAssortmentModel.compliance
          (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N T π
          (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j))) ∧
    (4 * m ≤ N → ∃ j ∈ pool N,
      P.deltaGap * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) ≤
        policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
          (lowerBoundModel P j).toAssortmentModel.itemValue
          (lowerBoundModel P j).toAssortmentModel.compliance
          (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N T π
          (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j))) := by
  let c : ℕ → ℕ → ℝ := fun j ↦ (lowerBoundModel P j).toAssortmentModel.tokenCost
  let w : ℕ → ℕ → ℝ := fun j ↦ (lowerBoundModel P j).toAssortmentModel.itemValue
  let q : ℕ → Finset ℕ → ℕ → ℝ := fun j ↦ (lowerBoundModel P j).toAssortmentModel.compliance
  let K : ℕ → Kernel (Finset ℕ) (ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
    fun j ↦ magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j)
  have hAgree : ∀ j ∈ pool N, ∀ S, j ∉ S → K j S = K 0 S :=
    fun j _ S hjS ↦ lowerBound_magSessionKernel_eq_of_notMem P j hjS
  have hNonneg : ∀ j ∈ pool N, ∀ S,
      0 ≤ optValue (c j) (w j) (q j) P.kappa P.B N - netValue (c j) (w j) (q j) P.kappa S :=
    fun j hj S ↦ lowerBound_optValue_sub_netValue_nonneg P hj S
  have hMiss : ∀ j ∈ pool N, ∀ S, j ∉ S →
      P.deltaGap ≤ optValue (c j) (w j) (q j) P.kappa P.B N -
        netValue (c j) (w j) (q j) P.kappa S :=
    fun j hj S hjS ↦ lowerBound_optValue_sub_netValue_ge_delta P hj hjS
  refine ⟨?_, fun h4m ↦ ?_⟩
  · exact exists_policyRegret_ge c w q P.kappa P.B N L T m π K hN hL hm hT hAgree hCap hPool
      P.deltaGap_pos.le hNonneg hMiss
  · exact exists_policyRegret_ge_of_four_mul_le c w q P.kappa P.B N L T m π K h4m hL hm hT
      hAgree hCap hPool P.deltaGap_pos.le hNonneg hMiss

/-- Explicit `Finset.sup'` form of the regret lower bound on any concrete `LowerBoundParams`
family `P`. -/
theorem lowerBound_regret_of_params_sup' (P : LowerBoundParams)
    {N L T m : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hm : 1 ≤ m) (hT : L * (N / m) ≤ T)
    (π : AdaptivePolicy (ℕ → ObsSymbol × (Unit ⊕ ℝ)))
    (hCap : ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P 0)
        (lowerBoundGainLaws P 0)) T,
      IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω))
    (hPool : ∀ j ∈ pool N, ∀ u < T,
      ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P j)
        (lowerBoundGainLaws P j)) T,
      playedFile T u ω ⊆ pool N) :
    P.deltaGap * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1) ≤
      (pool N).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, hN⟩⟩
        (fun j ↦ policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
          (lowerBoundModel P j).toAssortmentModel.itemValue
          (lowerBoundModel P j).toAssortmentModel.compliance
          (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N T π
          (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j))) ∧
    (4 * m ≤ N →
      P.deltaGap * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) ≤
        (pool N).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, hN⟩⟩
          (fun j ↦ policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
            (lowerBoundModel P j).toAssortmentModel.itemValue
            (lowerBoundModel P j).toAssortmentModel.compliance
            (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N T π
            (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j)))) := by
  let c : ℕ → ℕ → ℝ := fun j ↦ (lowerBoundModel P j).toAssortmentModel.tokenCost
  let w : ℕ → ℕ → ℝ := fun j ↦ (lowerBoundModel P j).toAssortmentModel.itemValue
  let q : ℕ → Finset ℕ → ℕ → ℝ := fun j ↦ (lowerBoundModel P j).toAssortmentModel.compliance
  let K : ℕ → Kernel (Finset ℕ) (ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
    fun j ↦ magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j)
  have hAgree : ∀ j ∈ pool N, ∀ S, j ∉ S → K j S = K 0 S :=
    fun j _ S hjS ↦ lowerBound_magSessionKernel_eq_of_notMem P j hjS
  have hNonneg : ∀ j ∈ pool N, ∀ S,
      0 ≤ optValue (c j) (w j) (q j) P.kappa P.B N - netValue (c j) (w j) (q j) P.kappa S :=
    fun j hj S ↦ lowerBound_optValue_sub_netValue_nonneg P hj S
  have hMiss : ∀ j ∈ pool N, ∀ S, j ∉ S →
      P.deltaGap ≤ optValue (c j) (w j) (q j) P.kappa P.B N -
        netValue (c j) (w j) (q j) P.kappa S :=
    fun j hj S hjS ↦ lowerBound_optValue_sub_netValue_ge_delta P hj hjS
  refine ⟨?_, fun h4m ↦ ?_⟩
  · exact sup'_policyRegret_ge c w q P.kappa P.B N L T m π K hN hL hm hT hAgree hCap hPool
      P.deltaGap_pos.le hNonneg hMiss
  · exact sup'_policyRegret_ge_of_four_mul_le c w q P.kappa P.B N L T m π K h4m hL hm hT
      hAgree hCap hPool P.deltaGap_pos.le hNonneg hMiss

/-- Specialization of `lowerBound_regret_of_params_sup'` to policies satisfying the per-epoch
symmetric-difference edit cap `IsEpochEditCapped`. -/
theorem lowerBound_regret_of_params_editCapped (P : LowerBoundParams)
    {N L T m : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hm : 1 ≤ m) (hT : L * (N / m) ≤ T)
    (π : AdaptivePolicy (ℕ → ObsSymbol × (Unit ⊕ ℝ)))
    (hEditCap : ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P 0)
        (lowerBoundGainLaws P 0)) T,
      IsEpochEditCapped L T m (fun s ↦ playedFile T s ω))
    (hPool : ∀ j ∈ pool N, ∀ u < T,
      ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P j)
        (lowerBoundGainLaws P j)) T,
      playedFile T u ω ⊆ pool N) :
    P.deltaGap * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1) ≤
      (pool N).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, hN⟩⟩
        (fun j ↦ policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
          (lowerBoundModel P j).toAssortmentModel.itemValue
          (lowerBoundModel P j).toAssortmentModel.compliance
          (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N T π
          (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j))) ∧
    (4 * m ≤ N →
      P.deltaGap * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) ≤
        (pool N).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, hN⟩⟩
          (fun j ↦ policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
            (lowerBoundModel P j).toAssortmentModel.itemValue
            (lowerBoundModel P j).toAssortmentModel.compliance
            (lowerBoundModel P j).toAssortmentModel.tokenPrice P.B N T π
            (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j)))) :=
  lowerBound_regret_of_params_sup' P hN hL hm hT π
    (hEditCap.mono fun _ hω ↦ hω.isEpochAdditionCapped) hPool

/-- Complete edit-cap regret lower bound (existential over `j ∈ [N]`): for any `B > 0`, `κ > 0`,
valid dilution curve `g`, and `N, m, L ≥ 1` with `T ≥ L * ⌊N / m⌋`, there exists a family of `N`
shared-dilution magnitude-feedback instances sharing `(c, p, θ, a)` with `c ≤ B`, `c > 0`,
noiseless gains, no harm, singleton optimum `{j}` with missing cost `Δ > 0`, and
`Δ_max ≤ Δ + κ * B`, such that every policy adding at most `m` instructions per epoch from the
empty file suffers worst-case regret at least `(Δ * L / 2) * (⌊N / m⌋ - 1)` (and at least
`Δ * L * N / (4 * m)` whenever `N ≥ 4 * m`). -/
theorem lowerBound_regret_thm {B kappa : ℝ} (hB : 0 < B) (hKappa : 0 < kappa)
    (g : ℝ → ℝ) (hgPos : ∀ x, 0 ≤ x → 0 < g x) (hgLe : ∀ x, 0 ≤ x → g x ≤ 1)
    (hgAnti : AntitoneOn g (Set.Ici 0)) (hgZero : g 0 = 1)
    {N L T m : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hm : 1 ≤ m) (hT : L * (N / m) ≤ T) :
    ∃ P : LowerBoundParams,
      P.B = B ∧ P.kappa = kappa ∧ P.g = g ∧
      0 < P.deltaGap ∧
      (∀ j ∈ pool N,
        Nonempty (MagnitudeCondition (lowerBoundChannel P j) (lowerBoundGainLaws P j)) ∧
        (lowerBoundModel P j).toAssortmentModel.IsOptimalFile B N {j} ∧
        (∀ S, j ∉ S →
          P.deltaGap ≤ optValue (lowerBoundModel P j).toAssortmentModel.tokenCost
            (lowerBoundModel P j).toAssortmentModel.itemValue
            (lowerBoundModel P j).toAssortmentModel.compliance
            (lowerBoundModel P j).toAssortmentModel.tokenPrice B N -
            (lowerBoundModel P j).toAssortmentModel.netValue S) ∧
        maxSessionLoss (lowerBoundModel P j).toAssortmentModel.tokenCost
          (lowerBoundModel P j).toAssortmentModel.itemValue
          (lowerBoundModel P j).toAssortmentModel.compliance
          (lowerBoundModel P j).toAssortmentModel.tokenPrice B N ≤ P.deltaGap + kappa * B) ∧
      ∀ (π : AdaptivePolicy (ℕ → ObsSymbol × (Unit ⊕ ℝ))),
        (∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P 0)
            (lowerBoundGainLaws P 0)) T,
          IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω)) →
        (∀ j ∈ pool N, ∀ u < T,
          ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P j)
            (lowerBoundGainLaws P j)) T,
          playedFile T u ω ⊆ pool N) →
        (∃ j ∈ pool N,
          P.deltaGap * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1) ≤
            policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
              (lowerBoundModel P j).toAssortmentModel.itemValue
              (lowerBoundModel P j).toAssortmentModel.compliance
              (lowerBoundModel P j).toAssortmentModel.tokenPrice B N T π
              (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j))) ∧
        (4 * m ≤ N → ∃ j ∈ pool N,
          P.deltaGap * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) ≤
            policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
              (lowerBoundModel P j).toAssortmentModel.itemValue
              (lowerBoundModel P j).toAssortmentModel.compliance
              (lowerBoundModel P j).toAssortmentModel.tokenPrice B N T π
              (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j))) := by
  obtain ⟨P, rfl, rfl, rfl⟩ := exists_lowerBoundParams hB hKappa g hgPos hgLe hgAnti hgZero
  refine ⟨P, rfl, rfl, rfl, P.deltaGap_pos, ?_, ?_⟩
  · intro j hjPool
    exact ⟨⟨lowerBound_magnitudeCondition P j⟩,
      lowerBound_isOptimalFile_singleton P hjPool,
      fun S hjS ↦ lowerBound_optValue_sub_netValue_ge_delta P hjPool hjS,
      lowerBound_maxSessionLoss_le P hjPool⟩
  · intro π hCap hPool
    exact lowerBound_regret_of_params P hN hL hm hT π hCap hPool

/-- Complete edit-cap regret lower bound in explicit `Finset.sup'` form over `j ∈ [N]`. -/
theorem lowerBound_regret_thm_sup' {B kappa : ℝ} (hB : 0 < B) (hKappa : 0 < kappa)
    (g : ℝ → ℝ) (hgPos : ∀ x, 0 ≤ x → 0 < g x) (hgLe : ∀ x, 0 ≤ x → g x ≤ 1)
    (hgAnti : AntitoneOn g (Set.Ici 0)) (hgZero : g 0 = 1)
    {N L T m : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hm : 1 ≤ m) (hT : L * (N / m) ≤ T) :
    ∃ P : LowerBoundParams,
      P.B = B ∧ P.kappa = kappa ∧ P.g = g ∧
      0 < P.deltaGap ∧
      (∀ j ∈ pool N,
        Nonempty (MagnitudeCondition (lowerBoundChannel P j) (lowerBoundGainLaws P j)) ∧
        (lowerBoundModel P j).toAssortmentModel.IsOptimalFile B N {j} ∧
        (∀ S, j ∉ S →
          P.deltaGap ≤ optValue (lowerBoundModel P j).toAssortmentModel.tokenCost
            (lowerBoundModel P j).toAssortmentModel.itemValue
            (lowerBoundModel P j).toAssortmentModel.compliance
            (lowerBoundModel P j).toAssortmentModel.tokenPrice B N -
            (lowerBoundModel P j).toAssortmentModel.netValue S) ∧
        maxSessionLoss (lowerBoundModel P j).toAssortmentModel.tokenCost
          (lowerBoundModel P j).toAssortmentModel.itemValue
          (lowerBoundModel P j).toAssortmentModel.compliance
          (lowerBoundModel P j).toAssortmentModel.tokenPrice B N ≤ P.deltaGap + kappa * B) ∧
      ∀ (π : AdaptivePolicy (ℕ → ObsSymbol × (Unit ⊕ ℝ))),
        (∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P 0)
            (lowerBoundGainLaws P 0)) T,
          IsEpochAdditionCapped L T m (fun s ↦ playedFile T s ω)) →
        (∀ j ∈ pool N, ∀ u < T,
          ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel P j)
            (lowerBoundGainLaws P j)) T,
          playedFile T u ω ⊆ pool N) →
        P.deltaGap * (L : ℝ) / 2 * (((N / m : ℕ) : ℝ) - 1) ≤
          (pool N).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, hN⟩⟩
            (fun j ↦ policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
              (lowerBoundModel P j).toAssortmentModel.itemValue
              (lowerBoundModel P j).toAssortmentModel.compliance
              (lowerBoundModel P j).toAssortmentModel.tokenPrice B N T π
              (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j))) ∧
        (4 * m ≤ N →
          P.deltaGap * (L : ℝ) * (N : ℝ) / (4 * (m : ℝ)) ≤
            (pool N).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, hN⟩⟩
              (fun j ↦ policyRegret (lowerBoundModel P j).toAssortmentModel.tokenCost
                (lowerBoundModel P j).toAssortmentModel.itemValue
                (lowerBoundModel P j).toAssortmentModel.compliance
                (lowerBoundModel P j).toAssortmentModel.tokenPrice B N T π
                (magSessionKernel (lowerBoundChannel P j) (lowerBoundGainLaws P j)))) := by
  obtain ⟨P, rfl, rfl, rfl⟩ := exists_lowerBoundParams hB hKappa g hgPos hgLe hgAnti hgZero
  refine ⟨P, rfl, rfl, rfl, P.deltaGap_pos, ?_, ?_⟩
  · intro j hjPool
    exact ⟨⟨lowerBound_magnitudeCondition P j⟩,
      lowerBound_isOptimalFile_singleton P hjPool,
      fun S hjS ↦ lowerBound_optValue_sub_netValue_ge_delta P hjPool hjS,
      lowerBound_maxSessionLoss_le P hjPool⟩
  · intro π hCap hPool
    exact lowerBound_regret_of_params_sup' P hN hL hm hT π hCap hPool

/-! ### Non-Vacuity Benchmark Witness -/

/-- Concrete benchmark parameter tuple matching the regret simulation regime (`c = 1`, `B = 10`,
`p = 0.3`, `a = 0.02`, `θ = 0.918`, `κ = 0.004`, `g(x) = 1 / (1 + x)`), yielding
`Δ = 0.266 > 0`. -/
noncomputable def benchmarkLowerBoundParams : LowerBoundParams where
  c := 1
  B := 10
  p := 3 / 10
  theta := 459 / 500
  a := 1 / 50
  kappa := 1 / 250
  eta := 1
  delta := 1
  g := fun x ↦ 1 / (1 + x)
  c_pos := by norm_num
  c_le_B := by norm_num
  p_pos := by norm_num
  p_le_one := by norm_num
  theta_pos := by norm_num
  a_pos := by norm_num
  kappa_pos := by norm_num
  eta_pos := by norm_num
  eta_le_one := by norm_num
  delta_pos := by norm_num
  delta_le_one := by norm_num
  g_pos := fun x hx ↦ by positivity
  g_le_one := fun x hx ↦ by
    rw [div_le_one (by linarith)]
    linarith
  g_antitone := fun x hx y hy hxy ↦ by
    have hxPos : (0 : ℝ) < 1 + x := by
      have hx0 : 0 ≤ x := hx
      linarith
    exact one_div_le_one_div_of_le hxPos (by linarith)
  g_zero := by norm_num
  theta_g_lt_one := by norm_num
  kappa_c_lt := by norm_num

private lemma benchmark_deltaGap_eq : benchmarkLowerBoundParams.deltaGap = 133 / 500 := by
  rw [LowerBoundParams.deltaGap_def]
  unfold benchmarkLowerBoundParams
  norm_num

private lemma benchmark_B_eq : benchmarkLowerBoundParams.B = 10 := by
  unfold benchmarkLowerBoundParams
  rfl

/-- Non-vacuity witness at `N = 8, m = 2, L = 10, T = 40, B = 10` on the concrete benchmark
parameters (`Δ = 133 / 500`) and the empty-file policy, confirming joint satisfiability of all
hypotheses and a positive explicit worst-case regret lower bound. -/
theorem lowerBound_benchmark_witness :
    let π : AdaptivePolicy (ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
      AdaptivePolicy.ofDeterministic (fun _ _ ↦ ∅) (fun _ ↦ measurable_const)
    benchmarkLowerBoundParams.deltaGap = 133 / 500 ∧
    (399 : ℝ) / 100 ≤
      (pool 8).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, by norm_num⟩⟩
        (fun j ↦ policyRegret
          (lowerBoundModel benchmarkLowerBoundParams j).toAssortmentModel.tokenCost
          (lowerBoundModel benchmarkLowerBoundParams j).toAssortmentModel.itemValue
          (lowerBoundModel benchmarkLowerBoundParams j).toAssortmentModel.compliance
          (lowerBoundModel benchmarkLowerBoundParams j).toAssortmentModel.tokenPrice 10 8 40 π
          (magSessionKernel (lowerBoundChannel benchmarkLowerBoundParams j)
            (lowerBoundGainLaws benchmarkLowerBoundParams j))) ∧
    (266 : ℝ) / 100 ≤
      (pool 8).sup' ⟨1, mem_pool_iff.mpr ⟨le_rfl, by norm_num⟩⟩
        (fun j ↦ policyRegret
          (lowerBoundModel benchmarkLowerBoundParams j).toAssortmentModel.tokenCost
          (lowerBoundModel benchmarkLowerBoundParams j).toAssortmentModel.itemValue
          (lowerBoundModel benchmarkLowerBoundParams j).toAssortmentModel.compliance
          (lowerBoundModel benchmarkLowerBoundParams j).toAssortmentModel.tokenPrice 10 8 40 π
          (magSessionKernel (lowerBoundChannel benchmarkLowerBoundParams j)
            (lowerBoundGainLaws benchmarkLowerBoundParams j))) := by
  let π : AdaptivePolicy (ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
    AdaptivePolicy.ofDeterministic (fun _ _ ↦ ∅) (fun _ ↦ measurable_const)
  have hEmptyFile : ∀ (K : Kernel (Finset ℕ) (ℕ → ObsSymbol × (Unit ⊕ ℝ))) [IsMarkovKernel K]
      (t u : ℕ),
      ∀ᵐ ω ∂trajMeasure π K t, playedFile t u ω = ∅ := by
    intro K _ t u
    induction t generalizing u with
    | zero =>
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        exact playedFile_of_le (Nat.zero_le u) ω
    | succ t ih =>
        by_cases hut : u = t
        · subst hut
          have hPre : ∀ᵐ p ∂preObsMeasure π K u, p.2 ∈ ({∅} : Set (Finset ℕ)) := by
            rw [preObsMeasure_def, Measure.ae_compProd_iff
              ((measurableSet_singleton (∅ : Finset ℕ)).preimage measurable_snd)]
            refine Filter.Eventually.of_forall fun h ↦ ?_
            rw [AdaptivePolicy.ofDeterministic_step, Kernel.deterministic_apply]
            exact (ae_dirac_iff
              (p := fun S : Finset ℕ ↦ S ∈ ({∅} : Set (Finset ℕ)))
              (measurableSet_singleton (∅ : Finset ℕ))).mpr rfl
          have hMap : (trajMeasure π K (u + 1)).fst = preObsMeasure π K u :=
            fst_trajMeasure_succ π K u
          have hFst : ∀ᵐ ω ∂trajMeasure π K (u + 1), ω.1.2 = ∅ := by
            refine (ae_map_iff measurable_fst.aemeasurable
              ((measurableSet_singleton (∅ : Finset ℕ)).preimage measurable_snd)).mp ?_
            change ∀ᵐ y ∂(trajMeasure π K (u + 1)).fst,
              y ∈ Prod.snd ⁻¹' ({∅} : Set (Finset ℕ))
            rw [hMap]
            exact hPre
          exact hFst.mono fun ω hω ↦ by simpa [playedFile_succ_self] using hω
        · have huLe : u < t ∨ t + 1 ≤ u := by omega
          rcases huLe with hlt | hge
          · have hMap : (trajMeasure π K (t + 1)).map
                (fun ω : Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) (t + 1) ↦ ω.1.1) =
                trajMeasure π K t := by
              rw [trajMeasure_succ]
              change (preObsMeasure π K t ⊗ₘ K.comap Prod.snd measurable_snd).map
                (Prod.fst ∘ Prod.fst) = trajMeasure π K t
              rw [← Measure.map_map measurable_fst measurable_fst]
              exact (congrArg Measure.fst
                (Measure.fst_compProd (preObsMeasure π K t) _)).trans
                (fst_preObsMeasure π K t)
            have hPrev : ∀ᵐ ω ∂trajMeasure π K (t + 1), playedFile t u ω.1.1 = ∅ := by
              have hMeasPred : MeasurableSet
                  {ω : Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) t | playedFile t u ω = ∅} :=
                (measurableSet_singleton (∅ : Finset ℕ)).preimage (measurable_playedFile t u)
              refine (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable
                hMeasPred).mp ?_
              change ∀ᵐ ω ∂(trajMeasure π K (t + 1)).map
                  (fun ω : Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) (t + 1) ↦ ω.1.1),
                playedFile t u ω = ∅
              rw [hMap]
              exact ih u
            exact hPrev.mono fun ω hω ↦ by simpa [playedFile_succ_of_lt hlt] using hω
          · refine Filter.Eventually.of_forall fun ω ↦ ?_
            exact playedFile_of_le hge ω
  have hAllZero : ∀ (K : Kernel (Finset ℕ) (ℕ → ObsSymbol × (Unit ⊕ ℝ))) [IsMarkovKernel K],
      ∀ᵐ ω ∂trajMeasure π K 40, ∀ s < 40, playedFile 40 s ω = ∅ := by
    intro K _
    have hFin : ∀ᵐ ω ∂trajMeasure π K 40, ∀ s ∈ Finset.range 40, playedFile 40 s ω = ∅ :=
      (Filter.eventually_all_finset (Finset.range 40)).mpr fun s _ ↦ hEmptyFile K 40 s
    exact hFin.mono fun ω hω s hs ↦ hω s (Finset.mem_range.mpr hs)
  have hCap :
      ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel benchmarkLowerBoundParams 0)
          (lowerBoundGainLaws benchmarkLowerBoundParams 0)) 40,
        IsEpochAdditionCapped 10 40 2 (fun s ↦ playedFile 40 s ω) := by
    refine (hAllZero _).mono fun ω hω ↦ ?_
    rw [isEpochAdditionCapped_def]
    intro e _
    have hZeroSum :
        ∑ u ∈ epochSessions 10 40 e, stepAdditions (fun s ↦ playedFile 40 s ω) u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu40 : u < 40 := by
        rw [epochSessions_def] at hu
        exact Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      cases u with
      | zero => simp [hω 0 hu40]
      | succ u' => simp [hω (u' + 1) hu40]
    omega
  have hPool : ∀ j ∈ pool 8, ∀ u < 40,
      ∀ᵐ ω ∂trajMeasure π (magSessionKernel (lowerBoundChannel benchmarkLowerBoundParams j)
        (lowerBoundGainLaws benchmarkLowerBoundParams j)) 40,
      playedFile 40 u ω ⊆ pool 8 := by
    intro j _ u _
    exact (hEmptyFile _ 40 u).mono fun ω hω ↦ by simp [hω]
  obtain ⟨hBnd1, hBnd2⟩ := lowerBound_regret_of_params_sup' benchmarkLowerBoundParams
    (N := 8) (L := 10) (T := 40) (m := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) π hCap hPool
  rw [benchmark_B_eq] at hBnd1 hBnd2
  have hEq1 : (399 : ℝ) / 100 ≤
      benchmarkLowerBoundParams.deltaGap * (10 : ℝ) / 2 * (((8 / 2 : ℕ) : ℝ) - 1) := by
    rw [benchmark_deltaGap_eq]; norm_num
  have hEq2 : (266 : ℝ) / 100 ≤
      benchmarkLowerBoundParams.deltaGap * (10 : ℝ) * (8 : ℝ) / (4 * (2 : ℝ)) := by
    rw [benchmark_deltaGap_eq]; norm_num
  exact ⟨benchmark_deltaGap_eq, le_trans hEq1 hBnd1, le_trans hEq2 (hBnd2 (by norm_num))⟩

end Papers.arxiv_2610_11007
