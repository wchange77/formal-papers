module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurui Zheng, Ying Jin, "Prediction Sets for
   Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction", arXiv:2607.02206
   (v1), https://arxiv.org/abs/2607.02206. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02206.OptimalPredictionSets
public import PaperLib.Statistics.Nonparametric.ActiveSubsetConformal

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Two-Step `PC-RACP` Construction, Policy Learning, and Set-Induced Optimality (Section 4)

This module formalizes the deterministic and sample-level building blocks of Algorithm 1
(`PC-RACP`) and Appendix B.9 (Steps 1, 3, and 4) in Zheng and Jin (2026), *"Prediction Sets for
Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction"* (`arXiv:2607.02206v1`):

* **Step 1 (Outcome-model lifting & joint measurability)**: Lifting a family of action-conditional
  Markov outcome kernels $\widehat{P}(\cdot \mid X = x, A = a)$ to a joint Markov kernel
  `liftActionOutcomeKernel`, specializing a training-fold outcome model `κ_hat` via
  `condTrainKernel`, and proving joint Borel measurability of `mBeta`, `gOpt`, `gOptUI`, and
  `theta(x, gOpt(x, β))` on `𝒳 × ℝ`.
* **Step 2 (Policy learning on $\mathcal{I}_{\mathrm{learn}}$)**: Empirical average coverage
  `empiricalMeanCoverage`, finite learned multiplier `learnedBeta`, attainment of `1 - α`, Borel
  measurability, and learned coverage/policy rules `learnedCoverage` and `learnedPolicy`.
* **Step 3 & Exact Finite-Label Calibration**: Active calibration selection `pcRacpSel`, conformity
  score `calibScore`, monotone right-closed extended-real relation `pcRacpRel`, inverse propensity
  weights `propensityWeight`, calibrated extended-real multipliers `pcRacpBetaStar`,
  `pcRacpBetaFull`, and `pcRacpBetaFullMax` in `ℝ≥0∞`, and the split and full prediction sets
  `pcRacpSet` and `pcRacpFullSet` with fallback `Set.univ` at `⊤`.
* **Set-induced optimality & tie-breaking**: Preferred-action max--min policy `piRAPref` (always
  attaining `nuRA` and selecting `aHat` on finite calibrated thresholds) and agreement with
  canonical `piRA` under strict dominance of non-selected actions.

## Main declarations

* `Papers.arxiv_2607_02206.liftActionOutcomeKernel`,
  `Papers.arxiv_2607_02206.gamma_liftActionOutcomeKernel`,
  `Papers.arxiv_2607_02206.condTrainKernel`: lifts action-conditional Markov outcome models into
  a joint Markov kernel on `𝒜 → 𝒴` and specializes training-dependent models.
* `Papers.arxiv_2607_02206.empiricalMeanCoverage`, `Papers.arxiv_2607_02206.learnedBeta`,
  `Papers.arxiv_2607_02206.learnedBeta_attains`, `Papers.arxiv_2607_02206.learnedPolicy`:
  Step 2 policy-learning quantities and empirical coverage attainment.
* `Papers.arxiv_2607_02206.pcRacpBetaStar`, `Papers.arxiv_2607_02206.pcRacpBetaFull`,
  `Papers.arxiv_2607_02206.pcRacpBetaFullMax`, `Papers.arxiv_2607_02206.pcRacpSet`,
  `Papers.arxiv_2607_02206.pcRacpFullSet`,
  `Papers.arxiv_2607_02206.mem_pcRacpFullSet_aHat_iff_of_ne_top`,
  `Papers.arxiv_2607_02206.pcRacpFullSet_subset_pcRacpSet`: Step 3 calibrated parameters and
  prediction sets.
* `Papers.arxiv_2607_02206.piRAPref`, `Papers.arxiv_2607_02206.infUtility_piRAPref_eq_nuRA`,
  `Papers.arxiv_2607_02206.piRAPref_pcRacpSet_eq_aHat`,
  `Papers.arxiv_2607_02206.piRAPref_pcRacpFullSet_eq_aHat`,
  `Papers.arxiv_2607_02206.piRA_pcRacpSet_eq_aHat_of_strict`,
  `Papers.arxiv_2607_02206.piRA_pcRacpFullSet_eq_aHat_of_strict`: max--min action optimality and
  tie-breaking characterizations.

## Source correspondence

* `04_cpset.tex` & `06_appendix.tex`:
  - Step 1 (`04_cpset.tex:30-56`): `liftActionOutcomeKernel`,
    `condUtilDist_liftActionOutcomeKernel`, `gamma_liftActionOutcomeKernel`, `condTrainKernel`.
  - Step 2 & Eq. (4.1) (`04_cpset.tex:59-70`): `empiricalMeanCoverage`,
    `learnedBeta`, `learnedBeta_nonneg`, `learnedBeta_le`, `learnedBeta_attains`,
    `learnedBeta_le_iff`, `measurable_learnedBeta`, `learnedCoverage`, `learnedPolicy`.
  - Step 3 & Eqs. (4.2)–(4.3) (`04_cpset.tex:74-105`):
    `pcRacpSel`, `calibScore`, `pcRacpRel`, `propensityWeight`, `pcRacpBetaStar`, `pcRacpSet`.
  - Remark 4.1 & Eqs. (4.4)–(4.5)
    (`04_cpset.tex:111-126`): `pcRacpBetaFull`, `pcRacpBetaFullMax`, `pcRacpFullSet`,
    `mem_pcRacpFullSet_aHat_iff_of_ne_top`.
  - Appendix B.9 Steps 1, 3 & 4 (`06_appendix.tex:1012-1059, 1103-1140`):
    `infUtility_le_at_aHat_pcRacpFullSet`, `infUtility_le_at_aHat_pcRacpSet`,
    `pcRacpFullSet_subset_pcRacpSet`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2607_02206/Counterexamples.lean`.
-/

public section

open MeasureTheory Set Finset Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology unitInterval ProbabilityTheory

namespace Papers.arxiv_2607_02206

section OutcomeModelLifting

variable {𝒳 𝒜 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private lemma measurable_snoc_prod {n : ℕ} :
    Measurable fun p : (Fin n → 𝒴) × 𝒴 ↦ Fin.snoc (α := fun _ ↦ 𝒴) p.1 p.2 := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => simp_rw [Fin.snoc_last]; exact measurable_snd
  | cast k => simp_rw [Fin.snoc_castSucc]; exact (measurable_pi_apply k).comp measurable_fst

private noncomputable def finPiKernel : ∀ {n : ℕ}, (Fin n → Kernel 𝒳 𝒴) → Kernel 𝒳 (Fin n → 𝒴)
  | 0, _ => Kernel.const 𝒳 (Measure.dirac Fin.elim0)
  | n + 1, κs =>
      ((finPiKernel (Fin.init κs)) ×ₖ (κs (Fin.last n))).map
        (fun p : (Fin n → 𝒴) × 𝒴 ↦ Fin.snoc (α := fun _ ↦ 𝒴) p.1 p.2)

private instance isMarkovKernel_finPiKernel :
    ∀ {n : ℕ} (κs : Fin n → Kernel 𝒳 𝒴) [∀ i, IsMarkovKernel (κs i)],
      IsMarkovKernel (finPiKernel κs)
  | 0, _, _ => by
      dsimp [finPiKernel]
      infer_instance
  | n + 1, κs, h => by
      have _ : ∀ i : Fin n, IsMarkovKernel (Fin.init κs i) := fun i ↦ h i.castSucc
      have _ : IsMarkovKernel (finPiKernel (Fin.init κs)) := isMarkovKernel_finPiKernel _
      have _ : IsMarkovKernel (κs (Fin.last n)) := h (Fin.last n)
      dsimp [finPiKernel]
      exact Kernel.IsMarkovKernel.map _ measurable_snoc_prod

private lemma finPiKernel_map_eval :
    ∀ {n : ℕ} (κs : Fin n → Kernel 𝒳 𝒴) [∀ i, IsMarkovKernel (κs i)] (x : 𝒳) (j : Fin n),
      (finPiKernel κs x).map (fun f ↦ f j) = κs j x
  | 0, _, _, _, j => Fin.elim0 j
  | n + 1, κs, h, x, j => by
      have _ : ∀ i : Fin n, IsMarkovKernel (Fin.init κs i) := fun i ↦ h i.castSucc
      have _ : IsMarkovKernel (finPiKernel (Fin.init κs)) := isMarkovKernel_finPiKernel _
      have _ : IsMarkovKernel (κs (Fin.last n)) := h (Fin.last n)
      dsimp [finPiKernel]
      rw [Kernel.map_apply _ measurable_snoc_prod x, Kernel.prod_apply,
        Measure.map_map (measurable_pi_apply j) measurable_snoc_prod]
      induction j using Fin.lastCases with
      | last =>
          have hcomp : ((fun f : Fin (n + 1) → 𝒴 ↦ f (Fin.last n)) ∘
              fun p : (Fin n → 𝒴) × 𝒴 ↦ Fin.snoc (α := fun _ ↦ 𝒴) p.1 p.2) = Prod.snd := by
            ext p; simp
          rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]
      | cast k =>
          have hcomp : ((fun f : Fin (n + 1) → 𝒴 ↦ f k.castSucc) ∘
              fun p : (Fin n → 𝒴) × 𝒴 ↦ Fin.snoc (α := fun _ ↦ 𝒴) p.1 p.2) =
              (fun g : Fin n → 𝒴 ↦ g k) ∘ Prod.fst := by
            ext p; simp
          rw [hcomp, ← Measure.map_map (measurable_pi_apply k) measurable_fst,
            Measure.map_fst_prod, measure_univ, one_smul]
          exact finPiKernel_map_eval (Fin.init κs) x k

/-- Lifts a family of action-conditional Markov outcome models `P_hat : 𝒜 → Kernel 𝒳 𝒴` to a joint
Markov kernel on `𝒜 → 𝒴` whose `a`-th coordinate marginal at `x` equals `P_hat a x`. -/
@[nolint defsWithUnderscore]
noncomputable def liftActionOutcomeKernel [Fintype 𝒜] (P_hat : 𝒜 → Kernel 𝒳 𝒴) :
    Kernel 𝒳 (𝒜 → 𝒴) :=
  let e := Fintype.equivFin 𝒜
  (finPiKernel fun k ↦ P_hat (e.symm k)).map fun f a ↦ f (e a)

/-- `liftActionOutcomeKernel P_hat` is a Markov kernel whenever every `P_hat a` is a Markov
kernel. -/
instance isMarkovKernel_liftActionOutcomeKernel [Fintype 𝒜] (P_hat : 𝒜 → Kernel 𝒳 𝒴)
    [∀ a, IsMarkovKernel (P_hat a)] :
    IsMarkovKernel (liftActionOutcomeKernel P_hat) := by
  dsimp [liftActionOutcomeKernel]
  exact Kernel.IsMarkovKernel.map _
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Fintype.equivFin 𝒜 a))

/-- Coordinate marginal identity for `liftActionOutcomeKernel`: projecting onto action `a`
recovers `P_hat a x`. -/
theorem liftActionOutcomeKernel_map_eval [Fintype 𝒜] (P_hat : 𝒜 → Kernel 𝒳 𝒴)
    [∀ a, IsMarkovKernel (P_hat a)] (x : 𝒳) (a : 𝒜) :
    (liftActionOutcomeKernel P_hat x).map (fun y ↦ y a) = P_hat a x := by
  let e := Fintype.equivFin 𝒜
  have hmeas : Measurable fun f : Fin (Fintype.card 𝒜) → 𝒴 ↦ fun a' : 𝒜 ↦ f (e a') :=
    measurable_pi_iff.mpr fun a' ↦ measurable_pi_apply (e a')
  dsimp [liftActionOutcomeKernel]
  rw [Kernel.map_apply _ hmeas x, Measure.map_map (measurable_pi_apply a) hmeas]
  have hcomp : ((fun y : 𝒜 → 𝒴 ↦ y a) ∘ fun f : Fin (Fintype.card 𝒜) → 𝒴 ↦
      fun a' : 𝒜 ↦ f (e a')) = fun f ↦ f (e a) := rfl
  rw [hcomp, finPiKernel_map_eval (fun k ↦ P_hat (e.symm k)) x (e a), e.symm_apply_apply]

/-- Conditional utility distribution under `liftActionOutcomeKernel P_hat` equals
`(P_hat a x).map (u a)`. -/
theorem condUtilDist_liftActionOutcomeKernel [Fintype 𝒜] (P_hat : 𝒜 → Kernel 𝒳 𝒴)
    [∀ a, IsMarkovKernel (P_hat a)] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    (x : 𝒳) (a : 𝒜) :
    condUtilDist (liftActionOutcomeKernel P_hat) u x a = (P_hat a x).map (u a) := by
  rw [condUtilDist_def, ← liftActionOutcomeKernel_map_eval P_hat x a,
    Measure.map_map (hu a) (measurable_pi_apply a)]
  rfl

/-- Step 1 quantile estimator identity: under `liftActionOutcomeKernel P_hat`, `gamma` equals the
`(1 - t)`-upper quantile of `u a` under `P_hat a x`. -/
theorem gamma_liftActionOutcomeKernel [Fintype 𝒜] (P_hat : 𝒜 → Kernel 𝒳 𝒴)
    [∀ a, IsMarkovKernel (P_hat a)] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    (u_max : ℝ) (x : 𝒳) (t : ℝ) (a : 𝒜) :
    gamma (liftActionOutcomeKernel P_hat) u u_max x t a =
      upperQuantileVal ((P_hat a x).map (u a)) u_max (1 - t) := by
  rw [gamma_def, condUtilDist_liftActionOutcomeKernel P_hat hu x a]

/-- Specializes a training-dependent outcome model `κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)` at a
realized training fold `z_train : 𝒯`, yielding a Markov kernel `Kernel 𝒳 (𝒜 → 𝒴)`. -/
@[nolint defsWithUnderscore]
noncomputable def condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) : Kernel 𝒳 (𝒜 → 𝒴) :=
  κ_hat.comap (fun x ↦ (z_train, x)) (measurable_const.prodMk measurable_id)

/-- `condTrainKernel κ_hat z_train` is a Markov kernel whenever `κ_hat` is a Markov kernel. -/
instance isMarkovKernel_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) [IsMarkovKernel κ_hat] (z_train : 𝒯) :
    IsMarkovKernel (condTrainKernel κ_hat z_train) := by
  dsimp [condTrainKernel]
  infer_instance

/-- Pointwise evaluation of `condTrainKernel κ_hat z_train` at `x`. -/
@[simp]
theorem condTrainKernel_apply {𝒯 : Type*} [MeasurableSpace 𝒯]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (x : 𝒳) :
    condTrainKernel κ_hat z_train x = κ_hat (z_train, x) := by
  rw [condTrainKernel, Kernel.comap_apply]

/-- `condUtilDist` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, x)`. -/
@[simp]
theorem condUtilDist_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ) (x : 𝒳) (a : 𝒜) :
    condUtilDist (condTrainKernel κ_hat z_train) u x a = condUtilDist κ_hat u (z_train, x) a := by
  simp [condUtilDist_def]

/-- `gamma` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, x)`. -/
@[simp]
theorem gamma_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (x : 𝒳) (t : ℝ) (a : 𝒜) :
    gamma (condTrainKernel κ_hat z_train) u u_max x t a =
      gamma κ_hat u u_max (z_train, x) t a := by
  simp [gamma_def]

/-- `theta` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, x)`. -/
@[simp]
theorem theta_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯] [Fintype 𝒜] [Nonempty 𝒜]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (x : 𝒳) (t : ℝ) :
    theta (condTrainKernel κ_hat z_train) u u_max x t =
      theta κ_hat u u_max (z_train, x) t := by
  simp [theta_def]

/-- `optAction` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, x)`. -/
@[simp]
theorem optAction_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯] [Fintype 𝒜] [Nonempty 𝒜]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (x : 𝒳) (t : ℝ) :
    optAction (condTrainKernel κ_hat z_train) u u_max x t =
      optAction κ_hat u u_max (z_train, x) t := by
  simp [optAction_def]

/-- `mBeta` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, x)`. -/
@[simp]
theorem mBeta_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯] [Fintype 𝒜] [Nonempty 𝒜]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max β : ℝ) (x : 𝒳) :
    mBeta (condTrainKernel κ_hat z_train) u u_max β x =
      mBeta κ_hat u u_max β (z_train, x) := by
  simp [mBeta_def]

/-- `maximizerSet` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, x)`. -/
@[simp]
theorem maximizerSet_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯] [Fintype 𝒜] [Nonempty 𝒜]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (x : 𝒳) (β : ℝ) :
    maximizerSet (condTrainKernel κ_hat z_train) u u_max x β =
      maximizerSet κ_hat u u_max (z_train, x) β := by
  simp [maximizerSet_def]

/-- `tHigh` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, x)`. -/
@[simp]
theorem tHigh_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯] [Fintype 𝒜] [Nonempty 𝒜]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (x : 𝒳) (β : ℝ) :
    tHigh (condTrainKernel κ_hat z_train) u u_max x β =
      tHigh κ_hat u u_max (z_train, x) β := by
  simp [tHigh_def]

/-- `gOpt` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, x)`. -/
@[simp]
theorem gOpt_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯] [Fintype 𝒜] [Nonempty 𝒜]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (x : 𝒳) (β : ℝ) :
    gOpt (condTrainKernel κ_hat z_train) u u_max x β =
      gOpt κ_hat u u_max (z_train, x) β := by
  simp [gOpt_def]

/-- `gOptUI` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, x)`. -/
@[simp]
theorem gOptUI_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯] [Fintype 𝒜] [Nonempty 𝒜]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (x : 𝒳) (β : ℝ) :
    gOptUI (condTrainKernel κ_hat z_train) u u_max x β =
      gOptUI κ_hat u u_max (z_train, x) β :=
  Subtype.ext (by simp [gOptUI_def, tHighUI_def])

end OutcomeModelLifting

section JointMeasurability

variable {𝒳 𝒜 𝒴 : Type*} [MeasurableSpace 𝒳] [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Joint Borel measurability of `(x, β) ↦ mBeta κ u u_max β x` on `𝒳 × ℝ`. -/
theorem measurable_mBeta_prod (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Measurable fun p : 𝒳 × ℝ ↦ mBeta κ u u_max p.2 p.1 := by
  refine measurable_of_Ioi fun y ↦ ?_
  let Q := {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1}
  let q₀ : Q := ⟨0, by simp⟩
  have hpre : (fun p : 𝒳 × ℝ ↦ mBeta κ u u_max p.2 p.1) ⁻¹' Set.Ioi y =
      ⋃ q : Q, {p : 𝒳 × ℝ | y < theta κ u u_max p.1 (q.1 : ℝ) + p.2 * (q.1 : ℝ)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [mBeta_eq_iSup_rat κ (x := p.1) (β := p.2) hu hmin hmax]
    have hne : (Set.range fun q : Q ↦ theta κ u u_max p.1 (q.1 : ℝ) + p.2 * (q.1 : ℝ)).Nonempty :=
      ⟨_, q₀, rfl⟩
    have hbdd : BddAbove (Set.range fun q : Q ↦
        theta κ u u_max p.1 (q.1 : ℝ) + p.2 * (q.1 : ℝ)) :=
      ⟨mBeta κ u u_max p.2 p.1, by rintro _ ⟨q, rfl⟩; exact theta_add_le_mBeta κ hu hmin hmax q.2⟩
    exact ⟨fun hy ↦ let ⟨_, ⟨q, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hy; ⟨q, hlt⟩,
      fun ⟨q, hq⟩ ↦ lt_of_lt_of_le hq (le_csSup hbdd ⟨q, rfl⟩)⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun q ↦
    (((measurable_theta κ hu u_max (q.1 : ℝ)).comp measurable_fst).add
      (measurable_snd.mul measurable_const)) measurableSet_Ioi

/-- Joint Borel measurability of `(x, β) ↦ gOpt κ u u_max x β` on `𝒳 × ℝ`. -/
theorem measurable_gOpt_prod (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Measurable fun p : 𝒳 × ℝ ↦ gOpt κ u u_max p.1 p.2 := by
  let f : ℕ → 𝒳 × ℝ → ℝ := fun n p ↦
    ((n : ℝ) + 1) * (mBeta κ u u_max (p.2 + 1 / ((n : ℝ) + 1)) p.1 - mBeta κ u u_max p.2 p.1)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    measurable_const.mul
      (((measurable_mBeta_prod κ hu hmin hmax).comp
        (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub
        (measurable_mBeta_prod κ hu hmin hmax))
  have htend_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun n : ℕ ↦ Set.mem_Ioi.mpr (by positivity)⟩
  have hf_lim : Tendsto f atTop (𝓝 fun p : 𝒳 × ℝ ↦ gOpt κ u u_max p.1 p.2) := by
    rw [tendsto_pi_nhds]; intro p
    rw [gOpt_def]
    refine ((tendsto_rightQuot_mBeta_nhdsGT κ p.1 hu hmin hmax p.2).comp htend_inv).congr
      fun n ↦ ?_
    simp only [Function.comp_apply, f, one_div, div_inv_eq_mul, mul_comm]
  exact measurable_of_tendsto_metrizable hf_meas hf_lim

/-- Joint measurability of `(x, β) ↦ gOptUI κ u u_max x β` into `unitInterval`. -/
theorem measurable_gOptUI_prod (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Measurable fun p : 𝒳 × ℝ ↦ gOptUI κ u u_max p.1 p.2 := by
  have heq : (fun p : 𝒳 × ℝ ↦ gOptUI κ u u_max p.1 p.2) =
      fun p ↦ (⟨max 0 (min 1 (gOpt κ u u_max p.1 p.2)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : unitInterval) := by
    ext p
    rw [gOptUI_def, tHighUI_def, gOpt_def]
  rw [heq]
  exact Measurable.subtype_mk
    (measurable_const.max (measurable_const.min (measurable_gOpt_prod κ hu hmin hmax)))

/-- Joint Borel measurability of `(x, β) ↦ theta κ u u_max x (gOpt κ u u_max x β)`. -/
theorem measurable_theta_gOpt_prod (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Measurable fun p : 𝒳 × ℝ ↦ theta κ u u_max p.1 (gOpt κ u u_max p.1 p.2) := by
  have heq : (fun p : 𝒳 × ℝ ↦ theta κ u u_max p.1 (gOpt κ u u_max p.1 p.2)) =
      fun p ↦ mBeta κ u u_max p.2 p.1 - p.2 * gOpt κ u u_max p.1 p.2 := by
    ext p
    rw [gOpt_def]
    exact eq_sub_of_add_eq
      ((mem_maximizerSet_iff κ u u_max p.1 p.2 _).mp
        (tHigh_mem_maximizerSet κ hu hmin hmax (x := p.1) (β := p.2))).2
  rw [heq]
  exact (measurable_mBeta_prod κ hu hmin hmax).sub
    (measurable_snd.mul (measurable_gOpt_prod κ hu hmin hmax))

end JointMeasurability

section Step2PolicyLearningDefs

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Empirical mean coverage $\frac{1}{|\mathcal{I}_{\mathrm{learn}}|} \sum_{i} \hat{g}(X_i, \beta)$
on a learning fold `X_learn : Fin n_learn → 𝒳`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalMeanCoverage (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) {n_learn : ℕ} (X_learn : Fin n_learn → 𝒳) (β : ℝ) : ℝ :=
  (∑ i : Fin n_learn, gOpt κ_hat u u_max (X_learn i) β) / (n_learn : ℝ)

/-- Definitional equality for `Papers.arxiv_2607_02206.empiricalMeanCoverage`. -/
theorem empiricalMeanCoverage_def (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) {n_learn : ℕ} (X_learn : Fin n_learn → 𝒳) (β : ℝ) :
    empiricalMeanCoverage κ_hat u u_max X_learn β =
      (∑ i : Fin n_learn, gOpt κ_hat u u_max (X_learn i) β) / (n_learn : ℝ) := by
  rfl

/-- Step 2 learned Lagrange parameter $\hat{\beta}$ minimizing $\beta \ge 0$ subject to empirical
average coverage at least $1 - \alpha$ on `X_learn`. -/
@[nolint defsWithUnderscore]
noncomputable def learnedBeta (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max α : ℝ) {n_learn : ℕ} (X_learn : Fin n_learn → 𝒳) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ 1 - α ≤ empiricalMeanCoverage κ_hat u u_max X_learn β}

/-- Definitional equality for `Papers.arxiv_2607_02206.learnedBeta`. -/
theorem learnedBeta_def (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max α : ℝ) {n_learn : ℕ} (X_learn : Fin n_learn → 𝒳) :
    learnedBeta κ_hat u u_max α X_learn =
      sInf {β : ℝ | 0 ≤ β ∧ 1 - α ≤ empiricalMeanCoverage κ_hat u u_max X_learn β} := by
  rfl

/-- Learned conditional coverage allocation $\hat{t}(x) := \hat{g}(x, \hat{\beta})$. -/
@[nolint defsWithUnderscore]
noncomputable def learnedCoverage (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max β_hat : ℝ) (x : 𝒳) : ℝ :=
  gOpt κ_hat u u_max x β_hat

/-- Definitional equality for `Papers.arxiv_2607_02206.learnedCoverage`. -/
theorem learnedCoverage_def (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max β_hat : ℝ) (x : 𝒳) :
    learnedCoverage κ_hat u u_max β_hat x = gOpt κ_hat u u_max x β_hat := by
  rfl

/-- Learned max--min action rule $\hat{a}(x) := \hat{a}(x, \hat{g}(x, \hat{\beta}))$. -/
@[nolint defsWithUnderscore]
noncomputable def learnedPolicy (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max β_hat : ℝ) (x : 𝒳) : 𝒜 :=
  optAction κ_hat u u_max x (learnedCoverage κ_hat u u_max β_hat x)

/-- Definitional equality for `Papers.arxiv_2607_02206.learnedPolicy`. -/
theorem learnedPolicy_def (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max β_hat : ℝ) (x : 𝒳) :
    learnedPolicy κ_hat u u_max β_hat x =
      optAction κ_hat u u_max x (learnedCoverage κ_hat u u_max β_hat x) := by
  rfl

/-- `learnedBeta` is always nonnegative. -/
theorem learnedBeta_nonneg (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max α : ℝ) {n_learn : ℕ} (X_learn : Fin n_learn → 𝒳) :
    0 ≤ learnedBeta κ_hat u u_max α X_learn := by
  rw [learnedBeta_def]
  by_cases hne : {β : ℝ | 0 ≤ β ∧ 1 - α ≤ empiricalMeanCoverage κ_hat u u_max X_learn β}.Nonempty
  · exact le_csInf hne fun _ hβ ↦ hβ.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma gOpt_coercive_pointwise (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ_hat x)]
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) {α : ℝ} (hα : 0 < α) :
    1 - α ≤ gOpt κ_hat u u_max x (max 0 ((u_max - u_min) / α)) := by
  set B : ℝ := max 0 ((u_max - u_min) / α)
  rcases le_or_gt u_max u_min with h_eq | h_lt
  · have h1_mem : (1 : ℝ) ∈ maximizerSet κ_hat u u_max x 0 := by
      have hθ1_ge := u_min_le_theta κ_hat hu hmin hmax (x := x) ⟨zero_le_one, le_rfl⟩
      have hθ1_le := theta_le_u_max κ_hat hu hmin hmax (x := x) ⟨zero_le_one, le_rfl⟩
      have hθ1 : theta κ_hat u u_max x 1 = u_max := le_antisymm hθ1_le (h_eq.trans hθ1_ge)
      rw [mem_maximizerSet_iff, hθ1, zero_mul, add_zero, mBeta_zero κ_hat hu hmin hmax]
      exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
    have hg0 : gOpt κ_hat u u_max x 0 = 1 := by
      rw [gOpt_def]
      exact le_antisymm (tHigh_mem_Icc κ_hat hu hmin hmax).2
        (le_tHigh_of_mem_maximizerSet κ_hat hu hmin hmax h1_mem)
    have hB0 : 0 ≤ B := le_max_left 0 _
    have hmono : gOpt κ_hat u u_max x 0 ≤ gOpt κ_hat u u_max x B := by
      simp only [gOpt_def]
      exact tHigh_monotone κ_hat x hu hmin hmax hB0
    linarith
  · have hB_pos : 0 < B := lt_of_lt_of_le (div_pos (sub_pos.mpr h_lt) hα) (le_max_right 0 _)
    have hB_eq : B = (u_max - u_min) / α :=
      max_eq_right (div_nonneg (sub_nonneg.mpr h_lt.le) hα.le)
    have hmem := (mem_maximizerSet_iff κ_hat u u_max x B _).mp
      (tHigh_mem_maximizerSet κ_hat hu hmin hmax (x := x) (β := B))
    have h1_le : theta κ_hat u u_max x 1 + B * 1 ≤ mBeta κ_hat u u_max B x :=
      theta_add_le_mBeta κ_hat hu hmin hmax ⟨zero_le_one, le_rfl⟩
    have hθ_lo := u_min_le_theta κ_hat hu hmin hmax (x := x) ⟨zero_le_one, le_rfl⟩
    have hθ_hi := theta_le_u_max κ_hat hu hmin hmax (x := x) hmem.1
    have hmul : B * (1 - tHigh κ_hat u u_max x B) ≤ B * α := by
      have hprod : B * α = u_max - u_min := by
        rw [hB_eq, div_mul_cancel₀ _ hα.ne']
      linarith [hmem.2]
    have hle : 1 - tHigh κ_hat u u_max x B ≤ α := le_of_mul_le_mul_left hmul hB_pos
    rw [gOpt_def]
    linarith

/-- Finite upper bound on `learnedBeta` whenever `0 < n_learn` and `0 < α`. -/
theorem learnedBeta_le (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} (hα : 0 < α) {n_learn : ℕ} (hn : 0 < n_learn) (X_learn : Fin n_learn → 𝒳)
    [∀ i, IsProbabilityMeasure (κ_hat (X_learn i))] :
    learnedBeta κ_hat u u_max α X_learn ≤ max 0 ((u_max - u_min) / α) := by
  let B : ℝ := max 0 ((u_max - u_min) / α)
  have hB_mem : B ∈ {β : ℝ | 0 ≤ β ∧ 1 - α ≤ empiricalMeanCoverage κ_hat u u_max X_learn β} := by
    refine ⟨le_max_left 0 _, ?_⟩
    rw [empiricalMeanCoverage_def, le_div_iff₀ (Nat.cast_pos.mpr hn)]
    have hsum : (1 - α) * (n_learn : ℝ) = ∑ _i : Fin n_learn, (1 - α) := by
      simp; ring
    rw [hsum]
    exact Finset.sum_le_sum fun i _ ↦ gOpt_coercive_pointwise κ_hat (X_learn i) hu hmin hmax hα
  rw [learnedBeta_def]
  exact csInf_le ⟨0, fun _ hβ ↦ hβ.1⟩ hB_mem

/-- Monotonicity of `β ↦ empiricalMeanCoverage κ_hat u u_max X_learn β`. -/
theorem empiricalMeanCoverage_monotone (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) {n_learn : ℕ} (X_learn : Fin n_learn → 𝒳)
    [∀ i, IsProbabilityMeasure (κ_hat (X_learn i))] :
    Monotone (empiricalMeanCoverage κ_hat u u_max X_learn) := by
  intro β₁ β₂ hβ
  rw [empiricalMeanCoverage_def, empiricalMeanCoverage_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n_learn)
  simp only [gOpt_def]
  exact tHigh_monotone κ_hat (X_learn i) hu hmin hmax hβ

/-- Right-continuity of `β ↦ empiricalMeanCoverage κ_hat u u_max X_learn β`. -/
theorem continuousWithinAt_Ioi_empiricalMeanCoverage (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {n_learn : ℕ} (X_learn : Fin n_learn → 𝒳)
    [∀ i, IsProbabilityMeasure (κ_hat (X_learn i))] (β : ℝ) :
    ContinuousWithinAt (empiricalMeanCoverage κ_hat u u_max X_learn) (Set.Ioi β) β := by
  have hsum : ∀ s : Finset (Fin n_learn),
      Tendsto (fun b ↦ ∑ i ∈ s, gOpt κ_hat u u_max (X_learn i) b) (𝓝[>] β)
        (𝓝 (∑ i ∈ s, gOpt κ_hat u u_max (X_learn i) β)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have ha_cont : Tendsto (fun b ↦ gOpt κ_hat u u_max (X_learn a) b) (𝓝[>] β)
            (𝓝 (gOpt κ_hat u u_max (X_learn a) β)) := by
          simp_rw [gOpt_def]
          exact (continuousWithinAt_Ioi_tHigh κ_hat (X_learn a) hu hmin hmax β).tendsto
        simpa only [Finset.sum_insert ha] using ha_cont.add ih
  rw [ContinuousWithinAt]
  have heq : empiricalMeanCoverage κ_hat u u_max X_learn =
      fun b ↦ (∑ i : Fin n_learn, gOpt κ_hat u u_max (X_learn i) b) * (n_learn : ℝ)⁻¹ := by
    ext b; rw [empiricalMeanCoverage_def, div_eq_mul_inv]
  rw [heq]
  exact (hsum Finset.univ).mul tendsto_const_nhds

/-- `learnedBeta` attains the empirical coverage constraint `1 - α ≤ empiricalMeanCoverage`
whenever `0 < n_learn` and `0 < α`. -/
theorem learnedBeta_attains (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) {α : ℝ} (hα : 0 < α) {n_learn : ℕ} (hn : 0 < n_learn)
    (X_learn : Fin n_learn → 𝒳) [∀ i, IsProbabilityMeasure (κ_hat (X_learn i))] :
    1 - α ≤ empiricalMeanCoverage κ_hat u u_max X_learn
      (learnedBeta κ_hat u u_max α X_learn) := by
  let S := {β : ℝ | 0 ≤ β ∧ 1 - α ≤ empiricalMeanCoverage κ_hat u u_max X_learn β}
  let β_hat := learnedBeta κ_hat u u_max α X_learn
  have hB : max 0 ((u_max - u_min) / α) ∈ S := by
    refine ⟨le_max_left 0 _, ?_⟩
    rw [empiricalMeanCoverage_def, le_div_iff₀ (Nat.cast_pos.mpr hn)]
    have hsum : (1 - α) * (n_learn : ℝ) = ∑ _i : Fin n_learn, (1 - α) := by
      simp; ring
    rw [hsum]
    exact Finset.sum_le_sum fun i _ ↦ gOpt_coercive_pointwise κ_hat (X_learn i) hu hmin hmax hα
  have hne : S.Nonempty := ⟨_, hB⟩
  have hrc := continuousWithinAt_Ioi_empiricalMeanCoverage κ_hat hu hmin hmax X_learn β_hat
  refine ge_of_tendsto hrc.tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨b, hbS, hbr⟩ := exists_lt_of_csInf_lt hne hr
  exact hbS.2.trans (empiricalMeanCoverage_monotone κ_hat hu hmin hmax X_learn hbr.le)

/-- Galois characterization of `learnedBeta`: for `0 ≤ b`, `learnedBeta ≤ b` iff
`1 - α ≤ empiricalMeanCoverage ... b`. -/
theorem learnedBeta_le_iff (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) {α : ℝ} (hα : 0 < α) {n_learn : ℕ} (hn : 0 < n_learn)
    (X_learn : Fin n_learn → 𝒳) [∀ i, IsProbabilityMeasure (κ_hat (X_learn i))]
    {b : ℝ} (hb : 0 ≤ b) :
    learnedBeta κ_hat u u_max α X_learn ≤ b ↔
      1 - α ≤ empiricalMeanCoverage κ_hat u u_max X_learn b := by
  refine ⟨fun hle ↦ (learnedBeta_attains κ_hat hu hmin hmax hα hn X_learn).trans
    (empiricalMeanCoverage_monotone κ_hat hu hmin hmax X_learn hle), fun hcov ↦ ?_⟩
  rw [learnedBeta_def]
  exact csInf_le ⟨0, fun _ hβ ↦ hβ.1⟩ ⟨hb, hcov⟩

end Step2PolicyLearningDefs

section Step2Measurability

variable {𝒳 𝒜 𝒴 : Type*} [MeasurableSpace 𝒳] [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Borel measurability of `X_learn ↦ learnedBeta κ_hat u u_max α X_learn`. -/
theorem measurable_learnedBeta (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} (hα : 0 < α) {n_learn : ℕ} (hn : 0 < n_learn) :
    Measurable fun X_learn : Fin n_learn → 𝒳 ↦ learnedBeta κ_hat u u_max α X_learn := by
  refine measurable_of_Iic fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · have hpre : (fun X_learn : Fin n_learn → 𝒳 ↦ learnedBeta κ_hat u u_max α X_learn) ⁻¹'
        Set.Iic r =
        {X_learn | 1 - α ≤ empiricalMeanCoverage κ_hat u u_max X_learn r} := by
      ext X_learn
      exact learnedBeta_le_iff κ_hat hu hmin hmax hα hn X_learn hr
    rw [hpre]
    have hmeas_emp : Measurable fun X_learn : Fin n_learn → 𝒳 ↦
        empiricalMeanCoverage κ_hat u u_max X_learn r := by
      simp_rw [empiricalMeanCoverage_def, gOpt_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_tHigh κ_hat hu hmin hmax r).comp (measurable_pi_apply i)).div_const _
    exact measurableSet_le measurable_const hmeas_emp
  · have hpre : (fun X_learn : Fin n_learn → 𝒳 ↦ learnedBeta κ_hat u u_max α X_learn) ⁻¹'
        Set.Iic r = ∅ := by
      ext X_learn
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hr) (learnedBeta_nonneg κ_hat u u_max α X_learn)
    rw [hpre]
    exact MeasurableSet.empty

/-- Joint measurability of `(β_hat, x) ↦ learnedPolicy κ_hat u u_max β_hat x`. -/
theorem measurable_learnedPolicy_prod [MeasurableSpace 𝒜]
    (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Measurable fun p : ℝ × 𝒳 ↦ learnedPolicy κ_hat u u_max p.1 p.2 := by
  have heq : (fun p : ℝ × 𝒳 ↦ learnedPolicy κ_hat u u_max p.1 p.2) =
      fun p ↦ optAction κ_hat u u_max p.2 ((gOptUI κ_hat u u_max p.2 p.1 : unitInterval) : ℝ) := by
    ext p
    rw [learnedPolicy_def, learnedCoverage_def, gOptUI_coe κ_hat hu hmin hmax]
  rw [heq]
  exact (measurable_optAction_prod κ_hat hu u_max).comp
    (measurable_snd.prodMk
      ((measurable_gOptUI_prod κ_hat hu hmin hmax).comp (measurable_snd.prodMk measurable_fst)))

/-- Measurability of `x ↦ learnedPolicy κ_hat u u_max β_hat x` for fixed `β_hat`. -/
theorem measurable_learnedPolicy [MeasurableSpace 𝒜]
    (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β_hat : ℝ) :
    Measurable fun x : 𝒳 ↦ learnedPolicy κ_hat u u_max β_hat x :=
  (measurable_learnedPolicy_prod κ_hat hu hmin hmax).comp (measurable_const.prodMk measurable_id)

end Step2Measurability

section BasicSelectionAndWeights

variable {𝒳 𝒜 𝒴 : Type*}

/-- Active calibration subset membership predicate $A_i = \hat{a}(X_i)$. -/
@[nolint defsWithUnderscore]
def pcRacpSel (aHat : 𝒳 → 𝒜) (z : 𝒳 × 𝒜 × 𝒴) : Prop :=
  z.2.1 = aHat z.1

/-- Definitional equality for `Papers.arxiv_2607_02206.pcRacpSel`. -/
theorem pcRacpSel_def (aHat : 𝒳 → 𝒜) (z : 𝒳 × 𝒜 × 𝒴) :
    pcRacpSel aHat z ↔ z.2.1 = aHat z.1 := Iff.rfl

/-- Inverse propensity weight $w(x, a, y) := \pi_b(\hat{a}(x) \mid x)^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def propensityWeight (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (z : 𝒳 × 𝒜 × 𝒴) : ℝ≥0 :=
  (π_b z.1 (aHat z.1))⁻¹

/-- Definitional equality for `Papers.arxiv_2607_02206.propensityWeight`. -/
theorem propensityWeight_def (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (z : 𝒳 × 𝒜 × 𝒴) :
    propensityWeight π_b aHat z = (π_b z.1 (aHat z.1))⁻¹ := by
  rfl

end BasicSelectionAndWeights

section PreferredActionTieBreaking

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Risk-averse max--min policy with preferred-action tie-breaking: returns `a_pref x` whenever
`a_pref x` attains `nuRA u u_max C x`, and otherwise falls back to canonical `piRA u u_max C x`. -/
@[nolint defsWithUnderscore]
noncomputable def piRAPref (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (a_pref : 𝒳 → 𝒜)
    (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) : 𝒜 := by
  classical
  exact if infUtility u u_max (C x (a_pref x)) (a_pref x) = nuRA u u_max C x then a_pref x
    else piRA u u_max C x

/-- `piRAPref` always attains the worst-case utility maximum `nuRA u u_max C x`. -/
@[simp]
theorem infUtility_piRAPref_eq_nuRA (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (a_pref : 𝒳 → 𝒜)
    (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) :
    infUtility u u_max (C x (piRAPref u u_max a_pref C x))
      (piRAPref u u_max a_pref C x) = nuRA u u_max C x := by
  classical
  dsimp [piRAPref]
  split_ifs with h
  · exact h
  · exact infUtility_piRA_eq_nuRA u u_max C x

end PreferredActionTieBreaking

section Step3ConformalDefs

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Calibration score $S(z, \beta) := u(a, y) - \hat{\theta}(x, \hat{g}(x, \beta))$ for
`z = (x, a, y)`. -/
@[nolint defsWithUnderscore]
noncomputable def calibScore (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (z : 𝒳 × 𝒜 × 𝒴) (β : ℝ) : ℝ :=
  u z.2.1 z.2.2 - theta κ_hat u u_max z.1 (gOpt κ_hat u u_max z.1 β)

/-- Definitional equality for `Papers.arxiv_2607_02206.calibScore`. -/
theorem calibScore_def (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (z : 𝒳 × 𝒜 × 𝒴) (β : ℝ) :
    calibScore κ_hat u u_max z β =
      u z.2.1 z.2.2 - theta κ_hat u u_max z.1 (gOpt κ_hat u u_max z.1 β) := by
  rfl

/-- Extended-real monotone conformal inclusion relation: holds at `b = ⊤` (giving the fallback
prediction set `Set.univ`), and for finite `b < ⊤` holds iff `0 ≤ calibScore ... b.toReal`. -/
@[nolint defsWithUnderscore]
def pcRacpRel (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (z : 𝒳 × 𝒜 × 𝒴) (b : ℝ≥0∞) : Prop :=
  b = ⊤ ∨ 0 ≤ calibScore κ_hat u u_max z b.toReal

/-- Definitional equality for `Papers.arxiv_2607_02206.pcRacpRel`. -/
theorem pcRacpRel_def (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (z : 𝒳 × 𝒜 × 𝒴) (b : ℝ≥0∞) :
    pcRacpRel κ_hat u u_max z b ↔ b = ⊤ ∨ 0 ≤ calibScore κ_hat u u_max z b.toReal :=
  Iff.rfl

/-- `calibScore` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, z.1)`. -/
@[simp]
theorem calibScore_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯] [MeasurableSpace 𝒳]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (z : 𝒳 × 𝒜 × 𝒴) (β : ℝ) :
    calibScore (condTrainKernel κ_hat z_train) u u_max z β =
      calibScore κ_hat u u_max ((z_train, z.1), z.2.1, z.2.2) β := by
  simp [calibScore_def]

/-- `pcRacpRel` along `condTrainKernel κ_hat z_train` evaluates `κ_hat` at `(z_train, z.1)`. -/
@[simp]
theorem pcRacpRel_condTrainKernel {𝒯 : Type*} [MeasurableSpace 𝒯] [MeasurableSpace 𝒳]
    (κ_hat : Kernel (𝒯 × 𝒳) (𝒜 → 𝒴)) (z_train : 𝒯) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (z : 𝒳 × 𝒜 × 𝒴) (b : ℝ≥0∞) :
    pcRacpRel (condTrainKernel κ_hat z_train) u u_max z b ↔
      pcRacpRel κ_hat u u_max ((z_train, z.1), z.2.1, z.2.2) b := by
  simp [pcRacpRel_def]

/-- `pcRacpRel` always holds at `⊤`. -/
theorem pcRacpRel_top (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (z : 𝒳 × 𝒜 × 𝒴) :
    pcRacpRel κ_hat u u_max z ⊤ :=
  Or.inl rfl

/-- `pcRacpRel` is monotone nondecreasing in `b : ℝ≥0∞`. -/
theorem pcRacpRel_mono (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) (z : 𝒳 × 𝒜 × 𝒴) [IsProbabilityMeasure (κ_hat z.1)]
    {b₁ b₂ : ℝ≥0∞} (hle : b₁ ≤ b₂) (h₁ : pcRacpRel κ_hat u u_max z b₁) :
    pcRacpRel κ_hat u u_max z b₂ := by
  by_cases hb₂ : b₂ = ⊤
  · exact Or.inl hb₂
  · have hb₁ : b₁ ≠ ⊤ := ne_top_of_le_ne_top hb₂ hle
    rcases h₁ with rfl | hscore
    · exact absurd rfl hb₁
    · refine Or.inr ?_
      rw [calibScore_def, gOpt_def] at hscore ⊢
      have hθ := theta_tHigh_antitone κ_hat z.1 hu hmin hmax (ENNReal.toReal_mono hb₂ hle)
      linarith

/-- `pcRacpRel` is right-closed in `b : ℝ≥0∞`. -/
theorem pcRacpRel_rightClosed (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) (z : 𝒳 × 𝒜 × 𝒴) [IsProbabilityMeasure (κ_hat z.1)]
    {b : ℝ≥0∞} (hall : ∀ r > b, pcRacpRel κ_hat u u_max z r) :
    pcRacpRel κ_hat u u_max z b := by
  by_cases hb : b = ⊤
  · exact Or.inl hb
  · refine Or.inr ?_
    have hcont : ContinuousWithinAt
        (fun β : ℝ ↦ calibScore κ_hat u u_max z β) (Set.Ioi b.toReal) b.toReal := by
      simp_rw [calibScore_def, gOpt_def]
      exact continuousWithinAt_const.sub
        (continuousWithinAt_Ioi_theta_tHigh κ_hat z.1 hu hmin hmax b.toReal)
    refine ge_of_tendsto hcont.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβ_pos : 0 < β := lt_of_le_of_lt ENNReal.toReal_nonneg hβ
    have hlt : b < ENNReal.ofReal β := by
      rw [← ENNReal.ofReal_toReal hb]
      exact ENNReal.ofReal_lt_ofReal_iff hβ_pos |>.mpr hβ
    rcases hall (ENNReal.ofReal β) hlt with htop | hscore
    · exact absurd htop ENNReal.ofReal_ne_top
    · rwa [ENNReal.toReal_ofReal hβ_pos.le] at hscore

/-- Split calibrated threshold $\beta^* \in [0, \infty]$ (`ℝ≥0∞`), omitting the test score from
the numerator while retaining $w_{\mathrm{test}}$ in the denominator. -/
@[nolint defsWithUnderscore]
noncomputable def pcRacpBetaStar {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) : ℝ≥0∞ := by
  classical
  let denom : ℝ≥0∞ :=
    (∑ i : Fin m, if pcRacpSel aHat (Z_cal i)
      then (propensityWeight π_b aHat (Z_cal i) : ℝ≥0∞) else 0) +
      (((π_b x_test (aHat x_test))⁻¹ : ℝ≥0) : ℝ≥0∞)
  exact sInf {b : ℝ≥0∞ | ENNReal.ofReal (1 - α) * denom ≤
    ∑ i : Fin m, if pcRacpSel aHat (Z_cal i) ∧ pcRacpRel κ_hat u u_max (Z_cal i) b
      then (propensityWeight π_b aHat (Z_cal i) : ℝ≥0∞) else 0}

/-- `pcRacpBetaStar` coincides with `ProbabilityTheory.activeSubsetSplitThreshold` evaluated at
any test triple `(x_test, a, y)`. -/
theorem pcRacpBetaStar_eq_activeSubsetSplitThreshold {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) (a : 𝒜) (y : 𝒴) :
    pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x_test =
      activeSubsetSplitThreshold (pcRacpSel aHat) (propensityWeight π_b aHat)
        (pcRacpRel κ_hat u u_max) α Z_cal (x_test, a, y) := by
  classical
  simp only [pcRacpBetaStar, activeSubsetSplitThreshold_def, propensityWeight_def]

/-- Exact/full calibrated threshold $\beta^{\mathrm{full}}(y) \in [0, \infty]$ (`ℝ≥0∞`) at
candidate test label `y : 𝒴`. -/
@[nolint defsWithUnderscore]
noncomputable def pcRacpBetaFull {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) (y : 𝒴) : ℝ≥0∞ :=
  activeSubsetFullThreshold (pcRacpSel aHat) (propensityWeight π_b aHat)
    (pcRacpRel κ_hat u u_max) α Z_cal (x_test, aHat x_test, y)

/-- Definitional equality for `Papers.arxiv_2607_02206.pcRacpBetaFull`. -/
theorem pcRacpBetaFull_def {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) (y : 𝒴) :
    pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x_test y =
      activeSubsetFullThreshold (pcRacpSel aHat) (propensityWeight π_b aHat)
        (pcRacpRel κ_hat u u_max) α Z_cal (x_test, aHat x_test, y) := by
  rfl

/-- Supremum $\beta_0^{\mathrm{full}} := \sup_{y \in \mathcal{Y}} \beta^{\mathrm{full}}(y)$ in
`ℝ≥0∞` (equal to $\max_{y \in \mathcal{Y}} \beta^{\mathrm{full}}(y)$ when `𝒴` is finite and
nonempty). -/
@[nolint defsWithUnderscore]
noncomputable def pcRacpBetaFullMax {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) : ℝ≥0∞ :=
  ⨆ y : 𝒴, pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x_test y

/-- Definitional equality for `Papers.arxiv_2607_02206.pcRacpBetaFullMax`. -/
theorem pcRacpBetaFullMax_def {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) :
    pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x_test =
      ⨆ y : 𝒴, pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x_test y := by
  rfl

/-- On a finite nonempty outcome space `𝒴`, `pcRacpBetaFullMax` equals the finite maximum
`Finset.univ.sup' Finset.univ_nonempty (pcRacpBetaFull ... x_test)`. -/
theorem pcRacpBetaFullMax_eq_sup' [Fintype 𝒴] [Nonempty 𝒴] {m : ℕ}
    (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) (α : ℝ)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) :
    pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x_test =
      Finset.univ.sup' Finset.univ_nonempty
        (pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x_test) := by
  rw [pcRacpBetaFullMax_def]
  exact le_antisymm
    (iSup_le fun y ↦ Finset.le_sup'
      (pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x_test) (Finset.mem_univ y))
    (Finset.sup'_le _ _ fun y _ ↦ le_iSup _ y)

/-- `pcRacpBetaFull ... y ≤ pcRacpBetaFullMax ...` for every `y : 𝒴`. -/
theorem pcRacpBetaFull_le_pcRacpBetaFullMax {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) (y : 𝒴) :
    pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x_test y ≤
      pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x_test :=
  le_iSup (pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x_test) y

/-- `pcRacpBetaFull ... y ≤ pcRacpBetaStar ...` for every `y : 𝒴` (`06_appendix.tex:1116-1124`). -/
theorem pcRacpBetaFull_le_pcRacpBetaStar {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) (y : 𝒴) :
    pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x_test y ≤
      pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x_test := by
  rw [pcRacpBetaFull_def,
    pcRacpBetaStar_eq_activeSubsetSplitThreshold κ_hat u u_max π_b aHat α Z_cal x_test
      (aHat x_test) y]
  exact activeSubsetFullThreshold_le_split _ _ _ _ _ _

/-- `pcRacpBetaFullMax ... ≤ pcRacpBetaStar ...`. -/
theorem pcRacpBetaFullMax_le_pcRacpBetaStar {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) :
    pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x_test ≤
      pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x_test :=
  iSup_le fun y ↦ pcRacpBetaFull_le_pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x_test y

/-- Split `PC-RACP` prediction set $\hat{C}(x, a)$ at calibrated threshold `pcRacpBetaStar`:
uses $\hat{\theta}(x, \hat{g}(x, \beta^*))$ on $a = \hat{a}(x)$, uses
$\hat{\gamma}(x, \hat{g}(x, \beta^*), a)$ on $a \ne \hat{a}(x)$, and falls back to `Set.univ`
when $\beta^* = \top$. -/
@[nolint defsWithUnderscore]
noncomputable def pcRacpSet {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) (a : 𝒜) : Set 𝒴 := by
  classical
  let bStar := pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x
  exact if bStar = ⊤ then Set.univ
    else if a = aHat x then
      {y : 𝒴 | theta κ_hat u u_max x (gOpt κ_hat u u_max x bStar.toReal) ≤ u a y}
    else
      {y : 𝒴 | gamma κ_hat u u_max x (gOpt κ_hat u u_max x bStar.toReal) a ≤ u a y}

/-- When `pcRacpBetaStar ... x = ⊤`, `pcRacpSet ... x a` equals `Set.univ` for every action `a`. -/
theorem pcRacpSet_of_top {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) {x : 𝒳}
    (hb : pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x = ⊤) (a : 𝒜) :
    pcRacpSet κ_hat u u_max π_b aHat α Z_cal x a = Set.univ := by
  classical
  simp [pcRacpSet, hb]

/-- When `pcRacpBetaStar ... x ≠ ⊤`, `pcRacpSet ... x (aHat x)` equals the `theta` superlevel set
at `bStar.toReal`. -/
theorem pcRacpSet_aHat_of_ne_top {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) {x : 𝒳}
    (hb : pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤) :
    pcRacpSet κ_hat u u_max π_b aHat α Z_cal x (aHat x) =
      {y : 𝒴 | theta κ_hat u u_max x
        (gOpt κ_hat u u_max x (pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x).toReal) ≤
        u (aHat x) y} := by
  classical
  simp [pcRacpSet, hb]

/-- When `a ≠ aHat x` and `pcRacpBetaStar ... x ≠ ⊤`, `pcRacpSet ... x a` equals the `gamma`
superlevel set at `bStar.toReal`. -/
theorem pcRacpSet_of_ne_of_ne_top {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) {x : 𝒳} {a : 𝒜}
    (ha : a ≠ aHat x) (hb : pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤) :
    pcRacpSet κ_hat u u_max π_b aHat α Z_cal x a =
      {y : 𝒴 | gamma κ_hat u u_max x
        (gOpt κ_hat u u_max x (pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x).toReal) a ≤
        u a y} := by
  classical
  simp [pcRacpSet, hb, ha]

/-- Membership in `pcRacpSet ... x (aHat x)` is equivalent to `pcRacpRel` at `pcRacpBetaStar`. -/
theorem mem_pcRacpSet_aHat_iff {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) (y : 𝒴) :
    y ∈ pcRacpSet κ_hat u u_max π_b aHat α Z_cal x (aHat x) ↔
      pcRacpRel κ_hat u u_max (x, aHat x, y)
        (pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x) := by
  classical
  dsimp [pcRacpSet]
  set bStar := pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x
  by_cases hb : bStar = ⊤
  · simp [hb, pcRacpRel_def]
  · simp only [hb, ↓reduceIte, Set.mem_ofPred_eq, pcRacpRel_def, false_or, calibScore_def,
      sub_nonneg]

/-- Exact/full `PC-RACP` prediction set $\hat{C}^{\mathrm{full}}(x, a)$:
uses $\beta^{\mathrm{full}}(y)$ on $a = \hat{a}(x)$ (with fallback $y \in \hat{C}^{\mathrm{full}}$
when $\beta^{\mathrm{full}}(y) = \top$) and $\beta_0^{\mathrm{full}}$ on $a \ne \hat{a}(x)$
(with fallback `Set.univ` when $\beta_0^{\mathrm{full}} = \top$). -/
@[nolint defsWithUnderscore]
noncomputable def pcRacpFullSet {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) (a : 𝒜) : Set 𝒴 := by
  classical
  exact if a = aHat x then
    {y : 𝒴 | pcRacpRel κ_hat u u_max (x, aHat x, y)
      (pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y)}
  else
    let b0 := pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x
    if b0 = ⊤ then Set.univ
    else {y : 𝒴 | gamma κ_hat u u_max x (gOpt κ_hat u u_max x b0.toReal) a ≤ u a y}

/-- When `a ≠ aHat x` and `pcRacpBetaFullMax ... x = ⊤`, `pcRacpFullSet ... x a` equals
`Set.univ`. -/
theorem pcRacpFullSet_of_ne_of_top {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) {x : 𝒳} {a : 𝒜}
    (ha : a ≠ aHat x) (hb0 : pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x = ⊤) :
    pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x a = Set.univ := by
  classical
  simp [pcRacpFullSet, ha, hb0]

/-- When `a ≠ aHat x` and `pcRacpBetaFullMax ... x ≠ ⊤`, `pcRacpFullSet ... x a` equals the `gamma`
superlevel set at `b0.toReal`. -/
theorem pcRacpFullSet_of_ne_of_ne_top {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) {x : 𝒳} {a : 𝒜}
    (ha : a ≠ aHat x) (hb0 : pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤) :
    pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x a =
      {y : 𝒴 | gamma κ_hat u u_max x
        (gOpt κ_hat u u_max x (pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x).toReal) a ≤
        u a y} := by
  classical
  simp [pcRacpFullSet, ha, hb0]

/-- Membership in `pcRacpFullSet ... x (aHat x)` is equivalent to `pcRacpRel` at
`pcRacpBetaFull`. -/
theorem mem_pcRacpFullSet_aHat_iff {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) (y : 𝒴) :
    y ∈ pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x (aHat x) ↔
      pcRacpRel κ_hat u u_max (x, aHat x, y)
        (pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y) := by
  classical
  simp [pcRacpFullSet]

/-- When `pcRacpBetaFull ... x y ≠ ⊤`, membership of `y` in `pcRacpFullSet ... x (aHat x)`
reduces to the literal Eq. (4.4) threshold `theta ... (gOpt ... bFull.toReal) ≤ u (aHat x) y`. -/
theorem mem_pcRacpFullSet_aHat_iff_of_ne_top {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) {x : 𝒳} {y : 𝒴}
    (hb : pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y ≠ ⊤) :
    y ∈ pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x (aHat x) ↔
      theta κ_hat u u_max x
        (gOpt κ_hat u u_max x (pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y).toReal) ≤
        u (aHat x) y := by
  rw [mem_pcRacpFullSet_aHat_iff, pcRacpRel_def, calibScore_def, sub_nonneg]
  simp [hb]

/-- Pointwise nesting $\hat{C}^{\mathrm{full}}(x, a) \subseteq \hat{C}(x, a)$ for all `x` and `a`
(`06_appendix.tex:1114-1140`). -/
theorem pcRacpFullSet_subset_pcRacpSet {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) (α : ℝ)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) [IsProbabilityMeasure (κ_hat x)] (a : 𝒜) :
    pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x a ⊆
      pcRacpSet κ_hat u u_max π_b aHat α Z_cal x a := by
  classical
  set bStar := pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x
  by_cases hbStar : bStar = ⊤
  · intro y _
    simp [pcRacpSet, bStar, hbStar]
  · by_cases ha : a = aHat x
    · subst ha
      intro y hy
      rw [mem_pcRacpSet_aHat_iff]
      rw [mem_pcRacpFullSet_aHat_iff] at hy
      exact pcRacpRel_mono κ_hat hu hmin hmax (x, aHat x, y)
        (pcRacpBetaFull_le_pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x y) hy
    · set b0 := pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x
      have hb0_le : b0 ≤ bStar :=
        pcRacpBetaFullMax_le_pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x
      have hb0_ne : b0 ≠ ⊤ := ne_top_of_le_ne_top hbStar hb0_le
      intro y hy
      dsimp [pcRacpFullSet] at hy
      simp only [ha, ↓reduceIte, b0, hb0_ne, Set.mem_ofPred_eq] at hy
      dsimp [pcRacpSet]
      simp only [bStar, hbStar, ha, ↓reduceIte, Set.mem_ofPred_eq]
      have hg_le : gOpt κ_hat u u_max x b0.toReal ≤ gOpt κ_hat u u_max x bStar.toReal := by
        simp only [gOpt_def]
        exact tHigh_monotone κ_hat x hu hmin hmax (ENNReal.toReal_mono hbStar hb0_le)
      have hγ_le : gamma κ_hat u u_max x (gOpt κ_hat u u_max x bStar.toReal) a ≤
          gamma κ_hat u u_max x (gOpt κ_hat u u_max x b0.toReal) a :=
        gamma_antitoneOn κ_hat x a (hu a) (hmin a) (hmax a)
          (by rw [gOpt_def]; exact tHigh_mem_Icc κ_hat hu hmin hmax)
          (by rw [gOpt_def]; exact tHigh_mem_Icc κ_hat hu hmin hmax) hg_le
      exact hγ_le.trans hy

/-- Step 3 worst-case utility dominance (`06_appendix.tex:1103-1112`): whenever
`pcRacpBetaStar ... x ≠ ⊤`, every action `a` has worst-case utility on `pcRacpSet` at most that
of `aHat x`. -/
theorem infUtility_le_at_aHat_pcRacpSet {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) (α : ℝ)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) [IsProbabilityMeasure (κ_hat x)]
    (hb : pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤) (a : 𝒜) :
    infUtility u u_max (pcRacpSet κ_hat u u_max π_b aHat α Z_cal x a) a ≤
      infUtility u u_max (pcRacpSet κ_hat u u_max π_b aHat α Z_cal x (aHat x)) (aHat x) := by
  classical
  by_cases ha : a = aHat x
  · subst ha; exact le_rfl
  · set bStar := pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x
    set t := gOpt κ_hat u u_max x bStar.toReal
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [show t = tHigh κ_hat u u_max x bStar.toReal from gOpt_def _ _ _ _ _]
      exact tHigh_mem_Icc κ_hat hu hmin hmax
    have hθ_le : theta κ_hat u u_max x t ≤
        infUtility u u_max (pcRacpSet κ_hat u u_max π_b aHat α Z_cal x (aHat x)) (aHat x) := by
      dsimp [pcRacpSet]
      simp only [bStar, hb, ↓reduceIte]
      exact le_infUtility_setOf_ge (theta_le_u_max κ_hat hu hmin hmax ht) (aHat x)
    have hγ_eq : infUtility u u_max (pcRacpSet κ_hat u u_max π_b aHat α Z_cal x a) a =
        gamma κ_hat u u_max x t a := by
      dsimp [pcRacpSet]
      simp only [bStar, hb, ha, ↓reduceIte, ← optimalThresholdSet_def]
      exact infUtility_optimalThresholdSet κ_hat (x := x) a (hu a) (hmin a) (hmax a) ht
    rw [hγ_eq]
    exact (gamma_le_theta κ_hat u u_max x t a).trans hθ_le

/-- Step 1 worst-case utility dominance (`06_appendix.tex:1012-1059`): whenever
`pcRacpBetaFullMax ... x ≠ ⊤`, every action `a` has worst-case utility on `pcRacpFullSet` at most
that of `aHat x`. -/
theorem infUtility_le_at_aHat_pcRacpFullSet {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) (α : ℝ)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) [IsProbabilityMeasure (κ_hat x)]
    (hb0 : pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤) (a : 𝒜) :
    infUtility u u_max (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x a) a ≤
      infUtility u u_max (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x (aHat x)) (aHat x) := by
  classical
  by_cases ha : a = aHat x
  · subst ha; exact le_rfl
  · set b0 := pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x
    set t0 := gOpt κ_hat u u_max x b0.toReal
    have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [show t0 = tHigh κ_hat u u_max x b0.toReal from gOpt_def _ _ _ _ _]
      exact tHigh_mem_Icc κ_hat hu hmin hmax
    have hsub : pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x (aHat x) ⊆
        {y : 𝒴 | theta κ_hat u u_max x t0 ≤ u (aHat x) y} := by
      intro y hy
      rw [mem_pcRacpFullSet_aHat_iff, pcRacpRel_def] at hy
      have hby_le : pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y ≤ b0 :=
        pcRacpBetaFull_le_pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x y
      have hby_ne : pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y ≠ ⊤ :=
        ne_top_of_le_ne_top hb0 hby_le
      rcases hy with htop | hscore
      · exact absurd htop hby_ne
      · rw [calibScore_def, sub_nonneg] at hscore
        have hθ_anti : theta κ_hat u u_max x t0 ≤
            theta κ_hat u u_max x
              (gOpt κ_hat u u_max x
                (pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y).toReal) := by
          simp only [t0, gOpt_def]
          exact theta_tHigh_antitone κ_hat x hu hmin hmax (ENNReal.toReal_mono hb0 hby_le)
        exact hθ_anti.trans hscore
    have hθ_le : theta κ_hat u u_max x t0 ≤
        infUtility u u_max (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x (aHat x)) (aHat x) :=
      (le_infUtility_setOf_ge (theta_le_u_max κ_hat hu hmin hmax ht0) (aHat x)).trans
        (infUtility_antitone_set hmin hmax hsub (aHat x))
    have hγ_eq : infUtility u u_max (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x a) a =
        gamma κ_hat u u_max x t0 a := by
      dsimp [pcRacpFullSet]
      simp only [ha, b0, hb0, ↓reduceIte, ← optimalThresholdSet_def]
      exact infUtility_optimalThresholdSet κ_hat (x := x) a (hu a) (hmin a) (hmax a) ht0
    rw [hγ_eq]
    exact (gamma_le_theta κ_hat u u_max x t0 a).trans hθ_le

/-- Whenever `pcRacpBetaStar ... x ≠ ⊤`, `piRAPref` on `pcRacpSet` equals `aHat x`. -/
theorem piRAPref_pcRacpSet_eq_aHat {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) (α : ℝ)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) [IsProbabilityMeasure (κ_hat x)]
    (hb : pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤) :
    piRAPref u u_max aHat (pcRacpSet κ_hat u u_max π_b aHat α Z_cal) x = aHat x := by
  classical
  have hnu : infUtility u u_max
      (pcRacpSet κ_hat u u_max π_b aHat α Z_cal x (aHat x)) (aHat x) =
      nuRA u u_max (pcRacpSet κ_hat u u_max π_b aHat α Z_cal) x :=
    le_antisymm (infUtility_le_nuRA u u_max _ x (aHat x))
      (by rw [nuRA_def, Finset.sup'_le_iff]
          exact fun a _ ↦ infUtility_le_at_aHat_pcRacpSet κ_hat hu hmin hmax π_b aHat α
            Z_cal x hb a)
  simp [piRAPref, hnu]

/-- Whenever `pcRacpBetaFullMax ... x ≠ ⊤`, `piRAPref` on `pcRacpFullSet` equals `aHat x`. -/
theorem piRAPref_pcRacpFullSet_eq_aHat {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) (α : ℝ)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) [IsProbabilityMeasure (κ_hat x)]
    (hb0 : pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤) :
    piRAPref u u_max aHat (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal) x = aHat x := by
  classical
  have hnu : infUtility u u_max
      (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x (aHat x)) (aHat x) =
      nuRA u u_max (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal) x :=
    le_antisymm (infUtility_le_nuRA u u_max _ x (aHat x))
      (by rw [nuRA_def, Finset.sup'_le_iff]
          exact fun a _ ↦ infUtility_le_at_aHat_pcRacpFullSet κ_hat hu hmin hmax π_b aHat α
            Z_cal x hb0 a)
  simp [piRAPref, hnu]

/-- Under strict dominance of `theta` over `gamma` for `a ≠ aHat x` at the calibrated split
multiplier, canonical `piRA` on `pcRacpSet` equals `aHat x` whenever `pcRacpBetaStar ... x ≠ ⊤`. -/
theorem piRA_pcRacpSet_eq_aHat_of_strict {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) (α : ℝ)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) [IsProbabilityMeasure (κ_hat x)]
    (hb : pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤)
    (hstrict : ∀ a ≠ aHat x,
      gamma κ_hat u u_max x
        (gOpt κ_hat u u_max x (pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x).toReal) a <
        theta κ_hat u u_max x
          (gOpt κ_hat u u_max x (pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x).toReal)) :
    piRA u u_max (pcRacpSet κ_hat u u_max π_b aHat α Z_cal) x = aHat x := by
  classical
  rw [piRA_def]
  refine finiteArgmax_eq_of_strict_max fun a ha ↦ ?_
  set bStar := pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x
  set t := gOpt κ_hat u u_max x bStar.toReal
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [show t = tHigh κ_hat u u_max x bStar.toReal from gOpt_def _ _ _ _ _]
    exact tHigh_mem_Icc κ_hat hu hmin hmax
  have hθ_le : theta κ_hat u u_max x t ≤
      infUtility u u_max (pcRacpSet κ_hat u u_max π_b aHat α Z_cal x (aHat x)) (aHat x) := by
    dsimp [pcRacpSet]
    simp only [bStar, hb, ↓reduceIte]
    exact le_infUtility_setOf_ge (theta_le_u_max κ_hat hu hmin hmax ht) (aHat x)
  have hγ_eq : infUtility u u_max (pcRacpSet κ_hat u u_max π_b aHat α Z_cal x a) a =
      gamma κ_hat u u_max x t a := by
    dsimp [pcRacpSet]
    simp only [bStar, hb, ha, ↓reduceIte, ← optimalThresholdSet_def]
    exact infUtility_optimalThresholdSet κ_hat (x := x) a (hu a) (hmin a) (hmax a) ht
  rw [hγ_eq]
  exact (hstrict a ha).trans_le hθ_le

/-- Under strict dominance of `theta` over `gamma` for `a ≠ aHat x` at `pcRacpBetaFullMax`,
canonical `piRA` on `pcRacpFullSet` equals `aHat x` whenever `pcRacpBetaFullMax ... x ≠ ⊤`. -/
theorem piRA_pcRacpFullSet_eq_aHat_of_strict {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) (α : ℝ)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x : 𝒳) [IsProbabilityMeasure (κ_hat x)]
    (hb0 : pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤)
    (hstrict : ∀ a ≠ aHat x,
      gamma κ_hat u u_max x
        (gOpt κ_hat u u_max x (pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x).toReal) a <
        theta κ_hat u u_max x
          (gOpt κ_hat u u_max x (pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x).toReal)) :
    piRA u u_max (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal) x = aHat x := by
  classical
  rw [piRA_def]
  refine finiteArgmax_eq_of_strict_max fun a ha ↦ ?_
  set b0 := pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x
  set t0 := gOpt κ_hat u u_max x b0.toReal
  have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [show t0 = tHigh κ_hat u u_max x b0.toReal from gOpt_def _ _ _ _ _]
    exact tHigh_mem_Icc κ_hat hu hmin hmax
  have hsub : pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x (aHat x) ⊆
      {y : 𝒴 | theta κ_hat u u_max x t0 ≤ u (aHat x) y} := by
    intro y hy
    rw [mem_pcRacpFullSet_aHat_iff, pcRacpRel_def] at hy
    have hby_le : pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y ≤ b0 :=
      pcRacpBetaFull_le_pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x y
    have hby_ne : pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y ≠ ⊤ :=
      ne_top_of_le_ne_top hb0 hby_le
    rcases hy with htop | hscore
    · exact absurd htop hby_ne
    · rw [calibScore_def, sub_nonneg] at hscore
      have hθ_anti : theta κ_hat u u_max x t0 ≤
          theta κ_hat u u_max x
            (gOpt κ_hat u u_max x
              (pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x y).toReal) := by
        simp only [t0, gOpt_def]
        exact theta_tHigh_antitone κ_hat x hu hmin hmax (ENNReal.toReal_mono hb0 hby_le)
      exact hθ_anti.trans hscore
  have hθ_le : theta κ_hat u u_max x t0 ≤
      infUtility u u_max (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x (aHat x)) (aHat x) :=
    (le_infUtility_setOf_ge (theta_le_u_max κ_hat hu hmin hmax ht0) (aHat x)).trans
      (infUtility_antitone_set hmin hmax hsub (aHat x))
  have hγ_eq : infUtility u u_max (pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x a) a =
      gamma κ_hat u u_max x t0 a := by
    dsimp [pcRacpFullSet]
    simp only [ha, b0, hb0, ↓reduceIte, ← optimalThresholdSet_def]
    exact infUtility_optimalThresholdSet κ_hat (x := x) a (hu a) (hmin a) (hmax a) ht0
  rw [hγ_eq]
  exact (hstrict a ha).trans_le hθ_le

end Step3ConformalDefs

end Papers.arxiv_2607_02206
