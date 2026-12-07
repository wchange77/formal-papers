module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Osvaldo Simeone,
   "Risk-Averse Decision Making with Multi-Level Reliability Guarantees", arXiv:2609.11524 (v1),
   https://arxiv.org/abs/2609.11524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2609_11524.Formulation

import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Local Reliability Allocations, Conditional Utility Quantiles, and Lagrangian Dual Problem

This file formalizes Section 3.1–3.3 of `arXiv:2609.11524v1`:
1. Conditional reliability $\Pr[u(a, Y) \ge v \mid X = x]$ (`condCoverage`), local reliability
   allocations $t_k(x) = \Pr[u(a(x), Y) \ge \nu_k(x) \mid X = x]$ (`localCoverage`), conditional
   utility quantiles $Q_t(x; a)$ (`condUtilityQuantile`), threshold attainment
   (`le_condCoverage_condUtilityQuantile`), exact Galois threshold characterization
   (`le_condUtilityQuantile_iff`), and general joint measurability and Reverse-Fatou upper
   semicontinuity criteria (`measurable_condUtilityQuantile`, `measurable_weightedQuantileObj`,
   `upperSemicontinuousOn_condUtilityQuantile`, `upperSemicontinuousOn_weightedQuantileObj`).
2. The ordered coverage simplex $\mathcal{T} = \{\mathbf{t} \in [0, 1]^K : t_1 \le \cdots \le t_K\}$
   (`orderedCoverageSet`), the reduced local-coverage optimization problem (`IsReducedFeasible`,
   `reducedObj`, `reducedOpt`), and its bidirectional equivalence with Borel-measurable
   $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ (`borelRADPOOpt_eq_borelReducedOpt`).
3. The decoupled pointwise Lagrangian (`pointwiseLagrangian`, `pointwiseDualSup`), the dual
   objective $d(\boldsymbol{\beta})$ and dual optimum (`dualObj`, `dualOpt`), weak duality
   (`reducedObj_le_dualObj`, `reducedOpt_le_dualOpt`), and ordered Slater strict feasibility
   (`slaterAllocation`, `slaterAllocation_strict_feasible`, `exists_slater_eps`).

## Main declarations

* `Papers.arxiv_2609_11524.condCoverage`, `Papers.arxiv_2609_11524.localCoverage`,
  `Papers.arxiv_2609_11524.condUtilityQuantile`,
  `Papers.arxiv_2609_11524.le_condCoverage_condUtilityQuantile`,
  `Papers.arxiv_2609_11524.le_condUtilityQuantile_iff`.
* `Papers.arxiv_2609_11524.measurable_condUtilityQuantile`,
  `Papers.arxiv_2609_11524.measurable_weightedQuantileObj`,
  `Papers.arxiv_2609_11524.upperSemicontinuousOn_condUtilityQuantile`,
  `Papers.arxiv_2609_11524.upperSemicontinuousOn_weightedQuantileObj`.
* `Papers.arxiv_2609_11524.orderedCoverageSet`, `Papers.arxiv_2609_11524.IsReducedFeasible`,
  `Papers.arxiv_2609_11524.reducedObj`, `Papers.arxiv_2609_11524.reducedOpt`,
  `Papers.arxiv_2609_11524.IsBorelRADPOFeasible`, `Papers.arxiv_2609_11524.borelRADPOOpt`,
  `Papers.arxiv_2609_11524.borelReducedOpt`,
  `Papers.arxiv_2609_11524.borelRADPOOpt_eq_borelReducedOpt`,
  `Papers.arxiv_2609_11524.exists_isReducedFeasible_of_isRADPOFeasible`,
  `Papers.arxiv_2609_11524.borelRADPOOpt_le_radpoOpt_restrict`,
  `Papers.arxiv_2609_11524.radpoOpt_restrict_le_reducedOpt`,
  `Papers.arxiv_2609_11524.borelRADPOOpt_le_radpoOpt_univ`,
  `Papers.arxiv_2609_11524.radpoOpt_le_reducedOpt_univ`.
* `Papers.arxiv_2609_11524.weightedQuantileObj`,
  `Papers.arxiv_2609_11524.pointwiseLagrangian`, `Papers.arxiv_2609_11524.pointwiseDualSup`,
  `Papers.arxiv_2609_11524.dualObj`, `Papers.arxiv_2609_11524.dualOpt`,
  `Papers.arxiv_2609_11524.reducedObj_le_dualObj`,
  `Papers.arxiv_2609_11524.reducedOpt_le_dualOpt`,
  `Papers.arxiv_2609_11524.slaterAllocation`,
  `Papers.arxiv_2609_11524.slaterAllocation_strict_feasible`,
  `Papers.arxiv_2609_11524.exists_slater_eps`.

## Source correspondence

* Section 3, Eqs. (6)–(8): `condCoverage`, `localCoverage`, `condUtilityQuantile`,
  `le_condCoverage_condUtilityQuantile`, `orderedCoverageSet`, `IsReducedFeasible`, `reducedObj`,
  `reducedOpt`, `radpoObj_le_reducedObj_localCoverage`, `isReducedFeasible_localCoverage`,
  `isRADPOFeasible_condUtilityQuantile`, `borelRADPOOpt_eq_borelReducedOpt`,
  `exists_isReducedFeasible_of_isRADPOFeasible`, `radpoOpt_restrict_le_reducedOpt`,
  `radpoOpt_le_reducedOpt_univ`.
* Section 3, Eq. (9): `weightedQuantileObj`, `pointwiseLagrangian`,
  `pointwiseDualSup`, `dualObj`, `dualOpt`, `reducedObj_le_dualObj`, `reducedOpt_le_dualObj`,
  `reducedOpt_le_dualOpt`.
* Appendix B, Slater strict feasibility and regularity criteria:
  `slaterAllocation`, `slaterAllocation_strict_feasible`, `exists_slater_eps`,
  `measurable_weightedQuantileObj`, `upperSemicontinuousOn_weightedQuantileObj`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2609_11524

section LocalCoverageAndQuantiles

variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ### Section 3.1: Local Coverage and Conditional Utility Quantile -/

/-- Conditional coverage $\Pr[u(a, Y) \ge v \mid X = x]$ under a conditional distribution kernel
$\kappa : \mathcal{X} \leadsto \mathcal{Y}$ at input $x$, action $a$, and utility threshold $v$. -/
noncomputable def condCoverage (κ : Kernel X Y) (u : A → Y → ℝ) (x : X) (a : A) (v : ℝ) : ℝ :=
  (κ x).real {y : Y | v ≤ u a y}

theorem condCoverage_def (κ : Kernel X Y) (u : A → Y → ℝ) (x : X) (a : A) (v : ℝ) :
    condCoverage κ u x a v = (κ x).real {y : Y | v ≤ u a y} := by
  rfl

theorem condCoverage_nonneg (κ : Kernel X Y) (u : A → Y → ℝ) (x : X) (a : A) (v : ℝ) :
    0 ≤ condCoverage κ u x a v :=
  measureReal_nonneg

theorem condCoverage_le_one (κ : Kernel X Y) [IsMarkovKernel κ] (u : A → Y → ℝ) (x : X) (a : A)
    (v : ℝ) :
    condCoverage κ u x a v ≤ 1 :=
  measureReal_le_one

theorem condCoverage_zero (κ : Kernel X Y) [IsMarkovKernel κ] {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (x : X) (a : A) :
    condCoverage κ u x a 0 = 1 := by
  unfold condCoverage
  have huniv : {y : Y | (0 : ℝ) ≤ u a y} = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ hu.nonneg a y
  rw [huniv, probReal_univ]

theorem condCoverage_antitone (κ : Kernel X Y) [IsMarkovKernel κ] (u : A → Y → ℝ) (x : X)
    (a : A) :
    Antitone (condCoverage κ u x a) :=
  fun _ _ hv ↦ measureReal_mono fun _ hy ↦ le_trans hv hy

/-- Local coverage allocation $t_k(x) = \Pr[u(a(x), Y) \ge \nu_k(x) \mid X = x]$ at service level
$k$ and input $x$. -/
noncomputable def localCoverage (κ : Kernel X Y) (u : A → Y → ℝ) {K : ℕ}
    (a : X → A) (ν : Fin K → X → ℝ) (k : Fin K) (x : X) : ℝ :=
  condCoverage κ u x (a x) (ν k x)

theorem localCoverage_def (κ : Kernel X Y) (u : A → Y → ℝ) {K : ℕ}
    (a : X → A) (ν : Fin K → X → ℝ) (k : Fin K) (x : X) :
    localCoverage κ u a ν k x = condCoverage κ u x (a x) (ν k x) := by
  rfl

@[simp, grind =]
theorem localCoverage_apply (κ : Kernel X Y) (u : A → Y → ℝ) {K : ℕ}
    (a : X → A) (ν : Fin K → X → ℝ) (k : Fin K) (x : X) :
    localCoverage κ u a ν k x = (κ x).real {y : Y | ν k x ≤ u (a x) y} := by
  rfl

theorem localCoverage_nonneg (κ : Kernel X Y) (u : A → Y → ℝ) {K : ℕ}
    (a : X → A) (ν : Fin K → X → ℝ) (k : Fin K) (x : X) :
    0 ≤ localCoverage κ u a ν k x :=
  condCoverage_nonneg κ u x (a x) (ν k x)

theorem localCoverage_le_one (κ : Kernel X Y) [IsMarkovKernel κ] (u : A → Y → ℝ) {K : ℕ}
    (a : X → A) (ν : Fin K → X → ℝ) (k : Fin K) (x : X) :
    localCoverage κ u a ν k x ≤ 1 :=
  condCoverage_le_one κ u x (a x) (ν k x)

theorem localCoverage_monotone_of_antitone (κ : Kernel X Y) [IsMarkovKernel κ] (u : A → Y → ℝ)
    {K : ℕ} (a : X → A) {ν : Fin K → X → ℝ} {x : X}
    (hν : Antitone (fun k : Fin K ↦ ν k x)) :
    Monotone (fun k : Fin K ↦ localCoverage κ u a ν k x) :=
  fun _ _ hij ↦ condCoverage_antitone κ u x (a x) (hν hij)

/-- Conditional utility quantile
$Q_t(x; a) = \sup\{v \in [0, u_{\max}] : \Pr[u(a, Y) \ge v \mid X = x] \ge t\}$
certifying the largest utility level achievable at conditional coverage $t$ for input $x$ and
action $a$. -/
noncomputable def condUtilityQuantile (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (x : X) (a : A) (t : ℝ) : ℝ :=
  sSup {v : ℝ | (0 ≤ v ∧ v ≤ umax) ∧ t ≤ condCoverage κ u x a v}

theorem condUtilityQuantile_def (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (x : X) (a : A) (t : ℝ) :
    condUtilityQuantile κ u umax x a t =
      sSup {v : ℝ | (0 ≤ v ∧ v ≤ umax) ∧ t ≤ condCoverage κ u x a v} := by
  rfl

theorem zero_mem_condUtilityQuantileSet (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (x : X) (a : A) {t : ℝ} (ht : t ≤ 1) :
    (0 : ℝ) ∈ {v : ℝ | (0 ≤ v ∧ v ≤ umax) ∧ t ≤ condCoverage κ u x a v} :=
  ⟨⟨le_rfl, humax⟩, (condCoverage_zero κ hu x a).symm ▸ ht⟩

theorem condUtilityQuantileSet_nonempty (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (x : X) (a : A) {t : ℝ} (ht : t ≤ 1) :
    {v : ℝ | (0 ≤ v ∧ v ≤ umax) ∧ t ≤ condCoverage κ u x a v}.Nonempty :=
  ⟨0, zero_mem_condUtilityQuantileSet κ hu humax x a ht⟩

theorem condUtilityQuantileSet_bddAbove (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (x : X) (a : A) (t : ℝ) :
    BddAbove {v : ℝ | (0 ≤ v ∧ v ≤ umax) ∧ t ≤ condCoverage κ u x a v} :=
  ⟨umax, fun _ hv ↦ hv.1.2⟩

theorem condUtilityQuantile_nonneg (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (x : X) (a : A) (t : ℝ) :
    0 ≤ condUtilityQuantile κ u umax x a t :=
  Real.sSup_nonneg fun _ hv ↦ hv.1.1

theorem condUtilityQuantile_le_umax (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ}
    (humax : 0 ≤ umax) (x : X) (a : A) (t : ℝ) :
    condUtilityQuantile κ u umax x a t ≤ umax :=
  Real.sSup_le (fun _ hv ↦ hv.1.2) humax

theorem le_condUtilityQuantile (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (x : X) (a : A) {t v : ℝ} (hv0 : 0 ≤ v) (hv_umax : v ≤ umax)
    (ht : t ≤ condCoverage κ u x a v) :
    v ≤ condUtilityQuantile κ u umax x a t :=
  le_csSup (condUtilityQuantileSet_bddAbove κ u umax x a t) ⟨⟨hv0, hv_umax⟩, ht⟩

theorem condUtilityQuantile_antitone (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (x : X) (a : A) {t₁ t₂ : ℝ} (h₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    condUtilityQuantile κ u umax x a t₂ ≤ condUtilityQuantile κ u umax x a t₁ :=
  csSup_le_csSup (condUtilityQuantileSet_bddAbove κ u umax x a t₁)
    (condUtilityQuantileSet_nonempty κ hu humax x a ht₂)
    fun _ hv ↦ ⟨hv.1, le_trans h₁₂ hv.2⟩

/-- Every certificate $\nu_k(x) \in [0, u_{\max}]$ is bounded above by the conditional utility
quantile $Q_{t_k(x)}(x; a(x))$ evaluated at its own local coverage
$t_k(x) = \Pr[u(a(x), Y) \ge \nu_k(x) \mid X = x]$. -/
theorem cert_le_condUtilityQuantile_localCoverage (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (a : X → A) {ν : Fin K → X → ℝ} (k : Fin K) (x : X)
    (hν0 : 0 ≤ ν k x) (hν_umax : ν k x ≤ umax) :
    ν k x ≤ condUtilityQuantile κ u umax x (a x) (localCoverage κ u a ν k x) :=
  le_condUtilityQuantile κ u umax x (a x) hν0 hν_umax le_rfl

/-- By upper continuity of probability measures along decreasing intersections of closed superlevel
sets, the supremum in $Q_t(x; a)$ is attained whenever $y \mapsto u(a, y)$ is measurable and
$t \le 1$, so that $\Pr[u(a, Y) \ge Q_t(x; a) \mid X = x] \ge t$. -/
theorem le_condCoverage_condUtilityQuantile (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (x : X) (a : A) (hu_meas : Measurable (u a)) {t : ℝ} (ht : t ≤ 1) :
    t ≤ condCoverage κ u x a (condUtilityQuantile κ u umax x a t) := by
  set q := condUtilityQuantile κ u umax x a t
  have hS_ne := condUtilityQuantileSet_nonempty κ hu humax x a ht
  let Aseq : ℕ → Set Y := fun n ↦ {y : Y | q - 1 / ((n : ℝ) + 1) ≤ u a y}
  have hA_meas : ∀ n : ℕ, MeasurableSet (Aseq n) :=
    fun _ ↦ measurableSet_Ici.preimage hu_meas
  have hA_anti : Antitone Aseq := fun m n hmn y hy ↦ by
    change q - 1 / ((n : ℝ) + 1) ≤ u a y at hy
    change q - 1 / ((m : ℝ) + 1) ≤ u a y
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hmn'
    linarith
  have hInter : {y : Y | q ≤ u a y} = ⋂ n : ℕ, Aseq n := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Aseq]
    refine ⟨fun hqy n ↦ ?_, fun hall ↦ ?_⟩
    · have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · have hlim : Tendsto (fun n : ℕ ↦ q - 1 / ((n : ℝ) + 1)) atTop (𝓝 (q - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hlim
      exact le_of_tendsto' hlim hall
  have hAn_ge : ∀ n : ℕ, t ≤ (κ x).real (Aseq n) := fun n ↦ by
    have hlt : q - 1 / ((n : ℝ) + 1) < q := by
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨v, hvS, hlt_v⟩ :=
      (lt_csSup_iff (condUtilityQuantileSet_bddAbove κ u umax x a t) hS_ne).mp hlt
    exact le_trans hvS.2 (condCoverage_antitone κ u x a (le_of_lt hlt_v))
  have htend_meas :
      Tendsto (fun n : ℕ ↦ (κ x) (Aseq n)) atTop (𝓝 ((κ x) (⋂ n : ℕ, Aseq n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top (κ x) (Aseq 0)⟩
  have htend_real :
      Tendsto (fun n : ℕ ↦ (κ x).real (Aseq n)) atTop
        (𝓝 ((κ x).real (⋂ n : ℕ, Aseq n))) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top (κ x) _)).comp htend_meas
  change t ≤ (κ x).real {y : Y | q ≤ u a y}
  rw [hInter]
  exact ge_of_tendsto' htend_real hAn_ge

/-- Galois threshold characterization of `condUtilityQuantile`: for any positive threshold
$v \in (0, u_{\max}]$ and any real level $t \in \mathbb{R}$, $v \le Q_t(x; a)$ holds if and only if
$t \le \Pr[u(a, Y) \ge v \mid X = x]$. -/
theorem le_condUtilityQuantile_iff (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (x : X) (a : A) (hu_meas : Measurable (u a))
    {v : ℝ} (hv_pos : 0 < v) (hv_umax : v ≤ umax) {t : ℝ} :
    v ≤ condUtilityQuantile κ u umax x a t ↔ t ≤ condCoverage κ u x a v := by
  refine ⟨fun hv_le ↦ ?_, fun ht_le ↦ le_condUtilityQuantile κ u umax x a hv_pos.le hv_umax ht_le⟩
  have ht_le_one : t ≤ 1 := by
    by_contra ht_gt
    push Not at ht_gt
    have hemp : {w : ℝ | (0 ≤ w ∧ w ≤ umax) ∧ t ≤ condCoverage κ u x a w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ htw
      linarith [condCoverage_le_one κ u x a w]
    have hq0 : condUtilityQuantile κ u umax x a t = 0 := by
      rw [condUtilityQuantile_def, hemp, Real.sSup_empty]
    linarith
  exact (le_condCoverage_condUtilityQuantile κ hu humax x a hu_meas ht_le_one).trans
    (condCoverage_antitone κ u x a hv_le)

/-- Joint measurability of $(x, a) \mapsto \Pr[u(a, Y) \ge v \mid X = x]$ whenever $\kappa$ is an
s-finite kernel and $(a, y) \mapsto u(a, y)$ is jointly measurable. -/
theorem measurable_condCoverage_of_measurable [MeasurableSpace A]
    (κ : Kernel X Y) [IsSFiniteKernel κ] {u : A → Y → ℝ}
    (hu_meas : Measurable (Function.uncurry u)) (v : ℝ) :
    Measurable (fun p : X × A ↦ condCoverage κ u p.1 p.2 v) := by
  let κ' : Kernel (X × A) Y := κ.comap Prod.fst measurable_fst
  let S : Set ((X × A) × Y) := {q : (X × A) × Y | v ≤ u q.1.2 q.2}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const
      (hu_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h_enn : Measurable (fun p : X × A ↦ κ' p (Prod.mk p ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left hS
  exact h_enn.ennreal_toReal

private theorem measurable_real_of_measurableSet_Ici {Z : Type*} [MeasurableSpace Z] {f : Z → ℝ}
    (hf : ∀ c : ℝ, MeasurableSet (f ⁻¹' Set.Ici c)) : Measurable f := by
  rw [(BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ici ℝ)]
  refine measurable_generateFrom ?_
  rintro _ ⟨c, rfl⟩
  exact hf c

/-- Joint measurability of $(x, a, t) \mapsto Q_t(x; a)$ whenever $\kappa$ is a Markov kernel and
$u : \mathcal{A} \times \mathcal{Y} \to [0, u_{\max}]$ is jointly measurable. -/
theorem measurable_condUtilityQuantile [MeasurableSpace A]
    (κ : Kernel X Y) [IsMarkovKernel κ] {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (hu_meas : Measurable (Function.uncurry u)) :
    Measurable (fun q : X × (A × ℝ) ↦ condUtilityQuantile κ u umax q.1 q.2.1 q.2.2) := by
  refine measurable_real_of_measurableSet_Ici fun c ↦ ?_
  by_cases hc0 : c ≤ 0
  · have huniv :
        (fun q : X × (A × ℝ) ↦ condUtilityQuantile κ u umax q.1 q.2.1 q.2.2) ⁻¹' Set.Ici c =
          Set.univ :=
      Set.eq_univ_of_forall fun q ↦ hc0.trans (condUtilityQuantile_nonneg κ u umax q.1 q.2.1 q.2.2)
    rw [huniv]
    exact MeasurableSet.univ
  · push Not at hc0
    by_cases hcumax : c ≤ umax
    · have hua : ∀ a : A, Measurable (u a) :=
        fun a ↦ hu_meas.comp (measurable_const.prodMk measurable_id)
      have heq :
          (fun q : X × (A × ℝ) ↦ condUtilityQuantile κ u umax q.1 q.2.1 q.2.2) ⁻¹' Set.Ici c =
            {q : X × (A × ℝ) | q.2.2 ≤ condCoverage κ u q.1 q.2.1 c} := by
        ext q
        exact le_condUtilityQuantile_iff κ hu humax q.1 q.2.1 (hua q.2.1) hc0 hcumax
      rw [heq]
      have hcov := measurable_condCoverage_of_measurable κ hu_meas c
      exact measurableSet_le (measurable_snd.comp measurable_snd)
        (hcov.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    · push Not at hcumax
      have hemp :
          (fun q : X × (A × ℝ) ↦ condUtilityQuantile κ u umax q.1 q.2.1 q.2.2) ⁻¹' Set.Ici c =
            ∅ := by
        ext q
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_le]
        exact (condUtilityQuantile_le_umax κ u humax q.1 q.2.1 q.2.2).trans_lt hcumax
      rw [hemp]
      exact MeasurableSet.empty

/-- **Reverse-Fatou upper semicontinuity of conditional utility quantiles**: if $A$ is first
countable, $\kappa$ is a Markov kernel, $u : A \times Y \to [0, u_{\max}]$ is bounded, $y \mapsto
u(a, y)$ is measurable for every $a \in \mathcal{A}$, and $a \mapsto u(a, y)$ is upper
semicontinuous on $\mathcal{A}$ for every $y \in Y$, then $(a, t) \mapsto Q_t(x; a)$ is upper
semicontinuous on $\mathcal{A} \times (-\infty, 1]$ at every input $x \in \mathcal{X}$. -/
theorem upperSemicontinuousOn_condUtilityQuantile
    [TopologicalSpace A] [FirstCountableTopology A]
    (κ : Kernel X Y) [IsMarkovKernel κ] {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax) {Aset : Set A}
    (hu_meas : ∀ a ∈ Aset, Measurable (u a))
    (hu_usc : ∀ y : Y, UpperSemicontinuousOn (fun a : A ↦ u a y) Aset) (x : X) :
    UpperSemicontinuousOn (fun p : A × ℝ ↦ condUtilityQuantile κ u umax x p.1 p.2)
      (Aset ×ˢ Set.Iic (1 : ℝ)) := by
  let D : Set (A × ℝ) := Aset ×ˢ Set.Iic (1 : ℝ)
  let f : A × ℝ → ℝ := fun p ↦ condUtilityQuantile κ u umax x p.1 p.2
  intro p₀ hp₀ c hc
  by_contra hnot
  have hfreq : ∃ᶠ p in 𝓝[D] p₀, c ≤ f p := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun _ hp ↦ not_lt.mp hp
  obtain ⟨seq, hseq_tend, hseq_ge⟩ := exists_seq_forall_of_frequently hfreq
  rw [tendsto_nhdsWithin_iff] at hseq_tend
  rcases hseq_tend with ⟨hseq_nhds, hseq_D⟩
  rw [Filter.eventually_atTop] at hseq_D
  obtain ⟨N₀, hN₀⟩ := hseq_D
  let p : ℕ → A × ℝ := fun n ↦ seq (n + N₀)
  have hp_D : ∀ n : ℕ, p n ∈ D := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hp_ge : ∀ n : ℕ, c ≤ f (p n) := fun n ↦ hseq_ge (n + N₀)
  have hp_nhds : Tendsto p atTop (𝓝 p₀) := hseq_nhds.comp (tendsto_add_atTop_nat N₀)
  have ha_Aset : Tendsto (fun n : ℕ ↦ (p n).1) atTop (𝓝[Aset] p₀.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.tendsto.comp hp_nhds,
      Filter.Eventually.of_forall fun n ↦ (hp_D n).1⟩
  have ht_nhds : Tendsto (fun n : ℕ ↦ (p n).2) atTop (𝓝 p₀.2) :=
    continuous_snd.continuousAt.tendsto.comp hp_nhds
  obtain ⟨v, hfp₀_lt_v, hv_lt_c⟩ := exists_between hc
  have hv_pos : 0 < v :=
    (condUtilityQuantile_nonneg κ u umax x p₀.1 p₀.2).trans_lt hfp₀_lt_v
  have hv_umax : v ≤ umax := by
    have h0_le : f (p 0) ≤ umax := condUtilityQuantile_le_umax κ u humax x (p 0).1 (p 0).2
    linarith [hp_ge 0]
  let E : ℕ → Set Y := fun n ↦ {y : Y | v ≤ u (p n).1 y}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) :=
    fun n ↦ measurableSet_Ici.preimage (hu_meas (p n).1 (hp_D n).1)
  have htn_le : ∀ n : ℕ, (p n).2 ≤ (κ x).real (E n) := fun n ↦ by
    have hvf : v ≤ f (p n) := hv_lt_c.le.trans (hp_ge n)
    exact (le_condUtilityQuantile_iff κ hu humax x (p n).1
      (hu_meas (p n).1 (hp_D n).1) hv_pos hv_umax).mp hvf
  let F : ℕ → Set Y := fun N ↦ ⋃ k : ℕ, E (N + k)
  have hF_meas : ∀ N : ℕ, MeasurableSet (F N) :=
    fun N ↦ MeasurableSet.iUnion fun k ↦ hE_meas (N + k)
  have hF_anti : Antitone F := fun N₁ N₂ h12 y hy ↦ by
    rcases Set.mem_iUnion.mp hy with ⟨k, hyk⟩
    refine Set.mem_iUnion.mpr ⟨(N₂ - N₁) + k, ?_⟩
    have hidx : N₁ + ((N₂ - N₁) + k) = N₂ + k := by omega
    rwa [hidx]
  have htN_le_F : ∀ N : ℕ, (p N).2 ≤ (κ x).real (F N) := fun N ↦
    (htn_le N).trans (measureReal_mono (Set.subset_iUnion (fun k ↦ E (N + k)) 0))
  have htend_F :
      Tendsto (fun N : ℕ ↦ (κ x).real (F N)) atTop (𝓝 ((κ x).real (⋂ N : ℕ, F N))) := by
    have htend_m := tendsto_measure_iInter_atTop (fun N ↦ (hF_meas N).nullMeasurableSet) hF_anti
      ⟨0, measure_ne_top (κ x) (F 0)⟩
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top (κ x) _)).comp htend_m
  have ht₀_le_inter : p₀.2 ≤ (κ x).real (⋂ N : ℕ, F N) :=
    le_of_tendsto_of_tendsto ht_nhds htend_F (Filter.Eventually.of_forall htN_le_F)
  have hinter_sub : (⋂ N : ℕ, F N) ⊆ {y : Y | v ≤ u p₀.1 y} := by
    intro y hy
    change v ≤ u p₀.1 y
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ n : ℕ in atTop, u (p n).1 y < v :=
      ha_Aset.eventually (hu_usc y p₀.1 hp₀.1 v hlt)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₁, hN₁⟩ := hev
    rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hy N₁) with ⟨k, hyk⟩
    have hlt_k : u (p (N₁ + k)).1 y < v := hN₁ (N₁ + k) (Nat.le_add_right N₁ k)
    change v ≤ u (p (N₁ + k)).1 y at hyk
    linarith
  have ht₀_le_cov : p₀.2 ≤ condCoverage κ u x p₀.1 v :=
    ht₀_le_inter.trans (measureReal_mono hinter_sub)
  have hv_le_fp₀ : v ≤ f p₀ :=
    le_condUtilityQuantile κ u umax x p₀.1 hv_pos.le hv_umax ht₀_le_cov
  linarith

/-! ### Section 3.2: Ordered Coverage Simplex $\mathcal{T}$ and Reduced Formulation -/

/-- The ordered coverage allocation simplex
$\mathcal{T} = \{\mathbf{t} \in [0, 1]^K : t_1 \le \cdots \le t_K\}$. -/
def orderedCoverageSet (K : ℕ) : Set (Fin K → ℝ) :=
  {t : Fin K → ℝ | (∀ k : Fin K, 0 ≤ t k ∧ t k ≤ 1) ∧ Monotone t}

theorem orderedCoverageSet_def (K : ℕ) :
    orderedCoverageSet K =
      {t : Fin K → ℝ | (∀ k : Fin K, 0 ≤ t k ∧ t k ≤ 1) ∧ Monotone t} := by
  rfl

@[simp, grind =]
theorem mem_orderedCoverageSet_iff {K : ℕ} {t : Fin K → ℝ} :
    t ∈ orderedCoverageSet K ↔ (∀ k : Fin K, 0 ≤ t k ∧ t k ≤ 1) ∧ Monotone t :=
  Iff.rfl

theorem zero_mem_orderedCoverageSet (K : ℕ) :
    (0 : Fin K → ℝ) ∈ orderedCoverageSet K :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ le_rfl⟩

theorem orderedCoverageSet_nonempty (K : ℕ) :
    (orderedCoverageSet K).Nonempty :=
  ⟨0, zero_mem_orderedCoverageSet K⟩

theorem convex_orderedCoverageSet (K : ℕ) :
    Convex ℝ (orderedCoverageSet K) := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  refine ⟨fun k ↦ ⟨add_nonneg (mul_nonneg ha (ht₁.1 k).1) (mul_nonneg hb (ht₂.1 k).1), ?_⟩,
    fun i j hij ↦ add_le_add (mul_le_mul_of_nonneg_left (ht₁.2 hij) ha)
      (mul_le_mul_of_nonneg_left (ht₂.2 hij) hb)⟩
  calc a * t₁ k + b * t₂ k
      ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (ht₁.1 k).2 ha)
          (mul_le_mul_of_nonneg_left (ht₂.1 k).2 hb)
    _ = 1 := by linarith

theorem isClosed_orderedCoverageSet (K : ℕ) :
    IsClosed (orderedCoverageSet K) := by
  have heq : orderedCoverageSet K =
      (⋂ k : Fin K, {t : Fin K → ℝ | 0 ≤ t k} ∩ {t : Fin K → ℝ | t k ≤ 1}) ∩
        ⋂ (i : Fin K) (j : Fin K) (_ : i ≤ j), {t : Fin K → ℝ | t i ≤ t j} := by
    ext t
    simp [orderedCoverageSet, Monotone]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun k ↦ IsClosed.inter
      (isClosed_le continuous_const (continuous_apply k))
      (isClosed_le (continuous_apply k) continuous_const))
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j))

theorem isCompact_orderedCoverageSet (K : ℕ) :
    IsCompact (orderedCoverageSet K) :=
  (isCompact_univ_pi fun _ : Fin K ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_orderedCoverageSet K) fun _ ht k _ ↦ ht.1 k

theorem localCoverage_mem_orderedCoverageSet (κ : Kernel X Y) [IsMarkovKernel κ] (u : A → Y → ℝ)
    {K : ℕ} (a : X → A) {ν : Fin K → X → ℝ} {x : X}
    (hν : Antitone (fun k : Fin K ↦ ν k x)) :
    (fun k : Fin K ↦ localCoverage κ u a ν k x) ∈ orderedCoverageSet K :=
  ⟨fun k ↦ ⟨localCoverage_nonneg κ u a ν k x, localCoverage_le_one κ u a ν k x⟩,
    localCoverage_monotone_of_antitone κ u a hν⟩

/-- Feasibility of a local reliability allocation family $t : \mathrm{Fin}\,K \to \mathcal{X} \to
\mathbb{R}$ for the reduced formulation of $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$:
1. Pointwise ordered coverage: $(t_1(x), \dots, t_K(x)) \in \mathcal{T}$ for all $x \in
   \mathcal{X}$;
2. Marginal coverage guarantee: each $t_k$ is $P_X$-integrable with
   $\mathbb{E}_X[t_k(X)] \ge 1 - \alpha_k$. -/
def IsReducedFeasible (P_X : Measure X) {K : ℕ} (α : Fin K → ℝ) (t : Fin K → X → ℝ) : Prop :=
  (∀ x : X, (fun k ↦ t k x) ∈ orderedCoverageSet K) ∧
    ∀ k : Fin K, Integrable (t k) P_X ∧ 1 - α k ≤ ∫ x, t k x ∂P_X

theorem isReducedFeasible_def (P_X : Measure X) {K : ℕ} (α : Fin K → ℝ) (t : Fin K → X → ℝ) :
    IsReducedFeasible P_X α t =
      ((∀ x : X, (fun k ↦ t k x) ∈ orderedCoverageSet K) ∧
        ∀ k : Fin K, Integrable (t k) P_X ∧ 1 - α k ≤ ∫ x, t k x ∂P_X) := by
  rfl

@[simp, grind =]
theorem isReducedFeasible_iff {P_X : Measure X} {K : ℕ} {α : Fin K → ℝ} {t : Fin K → X → ℝ} :
    IsReducedFeasible P_X α t ↔
      (∀ x : X, (fun k ↦ t k x) ∈ orderedCoverageSet K) ∧
        ∀ k : Fin K, Integrable (t k) P_X ∧ 1 - α k ≤ ∫ x, t k x ∂P_X :=
  Iff.rfl

theorem IsReducedFeasible.mem_orderedCoverageSet {P_X : Measure X} {K : ℕ} {α : Fin K → ℝ}
    {t : Fin K → X → ℝ} (ht : IsReducedFeasible P_X α t) (x : X) :
    (fun k ↦ t k x) ∈ orderedCoverageSet K :=
  ht.1 x

theorem IsReducedFeasible.nonneg {P_X : Measure X} {K : ℕ} {α : Fin K → ℝ}
    {t : Fin K → X → ℝ} (ht : IsReducedFeasible P_X α t) (k : Fin K) (x : X) :
    0 ≤ t k x :=
  ((ht.1 x).1 k).1

theorem IsReducedFeasible.le_one {P_X : Measure X} {K : ℕ} {α : Fin K → ℝ}
    {t : Fin K → X → ℝ} (ht : IsReducedFeasible P_X α t) (k : Fin K) (x : X) :
    t k x ≤ 1 :=
  ((ht.1 x).1 k).2

theorem IsReducedFeasible.monotone {P_X : Measure X} {K : ℕ} {α : Fin K → ℝ}
    {t : Fin K → X → ℝ} (ht : IsReducedFeasible P_X α t) (x : X) :
    Monotone (fun k : Fin K ↦ t k x) :=
  (ht.1 x).2

theorem IsReducedFeasible.integrable {P_X : Measure X} {K : ℕ} {α : Fin K → ℝ}
    {t : Fin K → X → ℝ} (ht : IsReducedFeasible P_X α t) (k : Fin K) :
    Integrable (t k) P_X :=
  (ht.2 k).1

theorem IsReducedFeasible.coverage {P_X : Measure X} {K : ℕ} {α : Fin K → ℝ}
    {t : Fin K → X → ℝ} (ht : IsReducedFeasible P_X α t) (k : Fin K) :
    1 - α k ≤ ∫ x, t k x ∂P_X :=
  (ht.2 k).2

/-- The constant allocation $t_k(x) = 1$ is feasible for the reduced problem whenever
$\alpha_k \ge 0$ for all $k$. -/
theorem isReducedFeasible_one (P_X : Measure X) [IsProbabilityMeasure P_X]
    {K : ℕ} {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) :
    IsReducedFeasible P_X α (fun _ _ ↦ 1) := by
  refine ⟨fun _ ↦ ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩, fun k ↦ ?_⟩
  refine ⟨integrable_const 1, ?_⟩
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [hα k]

/-- Objective function $\sum_{k=1}^K w_k \mathbb{E}_X[Q_{t_k(X)}(X; a(X))]$ of the reduced
local-coverage formulation. -/
noncomputable def reducedObj (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (a : X → A) (t : Fin K → X → ℝ) : ℝ :=
  ∑ k : Fin K, w k * rieszIntegralExt P_X (fun x ↦ condUtilityQuantile κ u umax x (a x) (t k x))

theorem reducedObj_def (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (a : X → A) (t : Fin K → X → ℝ) :
    reducedObj P_X κ u umax w a t =
      ∑ k : Fin K, w k *
        rieszIntegralExt P_X (fun x ↦ condUtilityQuantile κ u umax x (a x) (t k x)) := by
  rfl

theorem reducedObj_nonneg (P_X : Measure X) [IsFiniteMeasure P_X] (κ : Kernel X Y)
    (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax) {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k) (a : X → A) (t : Fin K → X → ℝ) :
    0 ≤ reducedObj P_X κ u umax w a t :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k)
    (rieszIntegralExt_nonneg_of_bdd
      (fun x ↦ condUtilityQuantile_nonneg κ u umax x (a x) (t k x))
      ⟨umax, fun x ↦ condUtilityQuantile_le_umax κ u humax x (a x) (t k x)⟩)

theorem reducedObj_le_sum_mul_umax (P_X : Measure X) [IsProbabilityMeasure P_X] (κ : Kernel X Y)
    (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax) {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k) (a : X → A) (t : Fin K → X → ℝ) :
    reducedObj P_X κ u umax w a t ≤ ∑ k : Fin K, w k * umax :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (rieszIntegralExt_le_const
      (fun x ↦ condUtilityQuantile_nonneg κ u umax x (a x) (t k x))
      (fun x ↦ condUtilityQuantile_le_umax κ u humax x (a x) (t k x)))
    (hw k)

theorem reducedObj_le_umax (P_X : Measure X) [IsProbabilityMeasure P_X] (κ : Kernel X Y)
    (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax) {K : ℕ} {w : Fin K → ℝ}
    (hw : IsSimplexWeight w) (a : X → A) (t : Fin K → X → ℝ) :
    reducedObj P_X κ u umax w a t ≤ umax := by
  calc reducedObj P_X κ u umax w a t
      ≤ ∑ k : Fin K, w k * umax := reducedObj_le_sum_mul_umax P_X κ u humax hw.nonneg a t
    _ = (∑ k : Fin K, w k) * umax := (Finset.sum_mul _ _ _).symm
    _ = umax := by rw [hw.sum_eq_one, one_mul]

/-- Set of achievable objective values for the reduced problem over action policies taking values
in $\mathcal{A}$ (`Aset : Set A`) and reduced-feasible allocations $t$. -/
def reducedFeasibleValSet (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) : Set ℝ :=
  {v : ℝ | ∃ (a : X → A) (t : Fin K → X → ℝ),
    (∀ x : X, a x ∈ Aset) ∧ IsReducedFeasible P_X α t ∧ v = reducedObj P_X κ u umax w a t}

theorem reducedFeasibleValSet_def (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) :
    reducedFeasibleValSet P_X κ u umax Aset α w =
      {v : ℝ | ∃ (a : X → A) (t : Fin K → X → ℝ),
        (∀ x : X, a x ∈ Aset) ∧ IsReducedFeasible P_X α t ∧ v = reducedObj P_X κ u umax w a t} := by
  rfl

@[simp, grind =]
theorem mem_reducedFeasibleValSet_iff {P_X : Measure X} {κ : Kernel X Y}
    {u : A → Y → ℝ} {umax : ℝ} {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ} {v : ℝ} :
    v ∈ reducedFeasibleValSet P_X κ u umax Aset α w ↔
      ∃ (a : X → A) (t : Fin K → X → ℝ),
        (∀ x : X, a x ∈ Aset) ∧ IsReducedFeasible P_X α t ∧ v = reducedObj P_X κ u umax w a t :=
  Iff.rfl

theorem reducedFeasibleValSet_nonempty (P_X : Measure X) [IsProbabilityMeasure P_X]
    (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ) {Aset : Set A} (hA : Aset.Nonempty)
    {K : ℕ} {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (w : Fin K → ℝ) :
    (reducedFeasibleValSet P_X κ u umax Aset α w).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact ⟨reducedObj P_X κ u umax w (fun _ ↦ a₀) (fun _ _ ↦ 1),
    fun _ ↦ a₀, fun _ _ ↦ 1, fun _ ↦ ha₀, isReducedFeasible_one P_X hα, rfl⟩

theorem reducedFeasibleValSet_bddAbove (P_X : Measure X) [IsProbabilityMeasure P_X]
    (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax) (Aset : Set A)
    {K : ℕ} (α : Fin K → ℝ) {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) :
    BddAbove (reducedFeasibleValSet P_X κ u umax Aset α w) := by
  refine ⟨∑ k : Fin K, w k * umax, ?_⟩
  rintro _ ⟨a, t, _, _, rfl⟩
  exact reducedObj_le_sum_mul_umax P_X κ u humax hw a t

/-- Optimal value of the reduced local-coverage optimization problem over policies taking values
in `Aset`. -/
noncomputable def reducedOpt (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) : ℝ :=
  sSup (reducedFeasibleValSet P_X κ u umax Aset α w)

theorem reducedOpt_def (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) :
    reducedOpt P_X κ u umax Aset α w = sSup (reducedFeasibleValSet P_X κ u umax Aset α w) := by
  rfl

theorem le_reducedOpt_of_isReducedFeasible {P_X : Measure X} [IsProbabilityMeasure P_X]
    {κ : Kernel X Y} {u : A → Y → ℝ} {umax : ℝ} (humax : 0 ≤ umax) {Aset : Set A}
    {K : ℕ} {α w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {a : X → A} {t : Fin K → X → ℝ} (ha : ∀ x : X, a x ∈ Aset)
    (ht : IsReducedFeasible P_X α t) :
    reducedObj P_X κ u umax w a t ≤ reducedOpt P_X κ u umax Aset α w :=
  le_csSup (reducedFeasibleValSet_bddAbove P_X κ u humax Aset α hw) ⟨a, t, ha, ht, rfl⟩

/-- Disintegration of the joint probability $(P_X \otimes \kappa)(S)$ of a product-measurable
event $S \subseteq \mathcal{X} \times \mathcal{Y}$ as the Bochner integral of its conditional
slice probabilities $x \mapsto (\kappa x)(\{y : (x, y) \in S\})$. -/
private theorem compProd_measureReal_eq_integral (P_X : Measure X) [IsFiniteMeasure P_X]
    (κ : Kernel X Y) [IsMarkovKernel κ] {S : Set (X × Y)} (hS : MeasurableSet S) :
    Integrable (fun x : X ↦ (κ x).real {y : Y | (x, y) ∈ S}) P_X ∧
      (P_X.compProd κ).real S = ∫ x : X, (κ x).real {y : Y | (x, y) ∈ S} ∂P_X := by
  have hmeas_enn : Measurable (fun x : X ↦ κ x (Prod.mk x ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left hS
  have hint : Integrable (fun x : X ↦ (κ x).real {y : Y | (x, y) ∈ S}) P_X :=
    (integrable_const (1 : ℝ)).mono' hmeas_enn.ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  refine ⟨hint, ?_⟩
  rw [measureReal_def, Measure.compProd_apply hS,
    ← integral_toReal hmeas_enn.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ measure_lt_top (κ x) _)]
  rfl

/-- For any $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$-feasible pair $(a, \nu)$, replacing each
certificate $\nu_k(x)$ by the conditional utility quantile $Q_{t_k(x)}(x; a(x))$ at its local
coverage $t_k(x) = \Pr[u(a(x), Y) \ge \nu_k(x) \mid X = x]$ can only increase the objective. -/
theorem radpoObj_le_reducedObj_localCoverage (P_X : Measure X) [IsFiniteMeasure P_X]
    (κ : Kernel X Y) {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ} (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {a : X → A} {ν : Fin K → X → ℝ} (hfeas : IsRADPOFeasible P u umax α a ν) :
    radpoObj P_X w ν ≤ reducedObj P_X κ u umax w a (localCoverage κ u a ν) := by
  rw [radpoObj_def, reducedObj_def]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hw k)
  exact rieszIntegralExt_mono_of_nonneg
    (fun x ↦ hfeas.cert_nonneg k x)
    (fun x ↦ cert_le_condUtilityQuantile_localCoverage κ u umax a k x
      (hfeas.cert_nonneg k x) (hfeas.cert_le_umax k x))
    ⟨umax, fun x ↦ condUtilityQuantile_le_umax κ u humax x (a x) (localCoverage κ u a ν k x)⟩

/-- Under the joint distribution $P = P_X \otimes \kappa$, the local coverage allocation
$t_k(x) = \Pr[u(a(x), Y) \ge \nu_k(x) \mid X = x]$ of any
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$-feasible pair $(a, \nu)$ with measurable utility
superlevel sets is feasible for the reduced problem. -/
theorem isReducedFeasible_localCoverage (P_X : Measure X) [IsProbabilityMeasure P_X]
    (κ : Kernel X Y) [IsMarkovKernel κ] {u : A → Y → ℝ} {umax : ℝ}
    {K : ℕ} {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible (P_X.compProd κ) u umax α a ν)
    (hmeas : ∀ k : Fin K, MeasurableSet {p : X × Y | ν k p.1 ≤ u (a p.1) p.2}) :
    IsReducedFeasible P_X α (localCoverage κ u a ν) := by
  refine ⟨fun x ↦ localCoverage_mem_orderedCoverageSet κ u a (hfeas.antitone x), fun k ↦ ?_⟩
  obtain ⟨hint, heq⟩ := compProd_measureReal_eq_integral P_X κ (hmeas k)
  exact ⟨hint, heq ▸ hfeas.reliability_of_measurableSet k (hmeas k)⟩

/-- Conversely, for any reduced-feasible allocation family $t$ and action policy
$a : \mathcal{X} \to \mathcal{A}$ with measurable conditional utility slices and superlevel sets,
the quantile certificates $\nu_k(x) = Q_{t_k(x)}(x; a(x))$ form a feasible solution for
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ under $P = P_X \otimes \kappa$ with identical
objective value. -/
theorem isRADPOFeasible_condUtilityQuantile (P_X : Measure X) [IsProbabilityMeasure P_X]
    (κ : Kernel X Y) [IsMarkovKernel κ] {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax) {K : ℕ} {α : Fin K → ℝ}
    (w : Fin K → ℝ) (a : X → A) {t : Fin K → X → ℝ} (ht : IsReducedFeasible P_X α t)
    (hu_meas : ∀ x : X, Measurable (u (a x)))
    (hS_meas : ∀ k : Fin K, MeasurableSet {p : X × Y |
      condUtilityQuantile κ u umax p.1 (a p.1) (t k p.1) ≤ u (a p.1) p.2}) :
    let ν : Fin K → X → ℝ := fun k x ↦ condUtilityQuantile κ u umax x (a x) (t k x)
    IsRADPOFeasible (P_X.compProd κ) u umax α a ν ∧
      radpoObj P_X w ν = reducedObj P_X κ u umax w a t := by
  intro ν
  rw [isRADPOFeasible_iff_of_measurableSet hS_meas, radpoObj_def, reducedObj_def]
  refine ⟨⟨fun k x ↦ ⟨condUtilityQuantile_nonneg κ u umax x (a x) (t k x),
    condUtilityQuantile_le_umax κ u humax x (a x) (t k x)⟩,
    fun k ↦ ?_, fun x _ _ hij ↦ ?_⟩, rfl⟩
  · obtain ⟨hint, heq⟩ := compProd_measureReal_eq_integral P_X κ (hS_meas k)
    rw [heq]
    refine le_trans (ht.coverage k) (integral_mono (ht.integrable k) hint fun x ↦ ?_)
    exact le_condCoverage_condUtilityQuantile κ hu humax x (a x) (hu_meas x) (ht.le_one k x)
  · exact condUtilityQuantile_antitone κ hu humax x (a x) (ht.monotone x hij) (ht.le_one _ x)

/-- Borel-measurable $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ feasibility over action policies
$a : \mathcal{X} \to A$ valued in $\mathcal{A}$ (`Aset : Set A`) and Borel-measurable certificates
$\nu_k : \mathcal{X} \to [0, u_{\max}]$. -/
def IsBorelRADPOFeasible [MeasurableSpace A] (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α : Fin K → ℝ) (a : X → A) (ν : Fin K → X → ℝ) : Prop :=
  Measurable a ∧ (∀ x : X, a x ∈ Aset) ∧ (∀ k : Fin K, Measurable (ν k)) ∧
    IsRADPOFeasible P u umax α a ν

@[simp, grind =]
theorem isBorelRADPOFeasible_iff [MeasurableSpace A] {P : Measure (X × Y)}
    {u : A → Y → ℝ} {umax : ℝ} {Aset : Set A} {K : ℕ} {α : Fin K → ℝ}
    {a : X → A} {ν : Fin K → X → ℝ} :
    IsBorelRADPOFeasible P u umax Aset α a ν ↔
      Measurable a ∧ (∀ x : X, a x ∈ Aset) ∧ (∀ k : Fin K, Measurable (ν k)) ∧
        IsRADPOFeasible P u umax α a ν :=
  Iff.rfl

/-- Optimal value of Borel-measurable $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ over policies
valued in `Aset`. -/
noncomputable def borelRADPOOpt [MeasurableSpace A] (P : Measure (X × Y))
    (u : A → Y → ℝ) (umax : ℝ) (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (a : X → A) (ν : Fin K → X → ℝ),
    IsBorelRADPOFeasible P u umax Aset α a ν ∧ v = radpoObj P.fst w ν}

theorem borelRADPOOpt_def [MeasurableSpace A] (P : Measure (X × Y))
    (u : A → Y → ℝ) (umax : ℝ) (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) :
    borelRADPOOpt P u umax Aset α w =
      sSup {v : ℝ | ∃ (a : X → A) (ν : Fin K → X → ℝ),
        IsBorelRADPOFeasible P u umax Aset α a ν ∧ v = radpoObj P.fst w ν} := by
  rfl

/-- Optimal value of the Borel-measurable reduced local-coverage problem over policies valued in
`Aset` and Borel-measurable allocations $t_k$. -/
noncomputable def borelReducedOpt [MeasurableSpace A] (P_X : Measure X) (κ : Kernel X Y)
    (u : A → Y → ℝ) (umax : ℝ) (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (a : X → A) (t : Fin K → X → ℝ),
    Measurable a ∧ (∀ x : X, a x ∈ Aset) ∧ (∀ k : Fin K, Measurable (t k)) ∧
      IsReducedFeasible P_X α t ∧ v = reducedObj P_X κ u umax w a t}

theorem borelReducedOpt_def [MeasurableSpace A] (P_X : Measure X) (κ : Kernel X Y)
    (u : A → Y → ℝ) (umax : ℝ) (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) :
    borelReducedOpt P_X κ u umax Aset α w =
      sSup {v : ℝ | ∃ (a : X → A) (t : Fin K → X → ℝ),
        Measurable a ∧ (∀ x : X, a x ∈ Aset) ∧ (∀ k : Fin K, Measurable (t k)) ∧
          IsReducedFeasible P_X α t ∧ v = reducedObj P_X κ u umax w a t} := by
  rfl

/-- **Optimal-value equivalence between Borel-measurable
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ and the reduced local-coverage problem**: for any
probability measure $P_X$, Markov kernel $\kappa$, nonempty action set $\mathcal{A}$, and jointly
measurable bounded utility $u : A \times Y \to [0, u_{\max}]$, `borelRADPOOpt` under
$P = P_X \otimes \kappa$ coincides exactly with `borelReducedOpt` and is bounded above by
`reducedOpt`. -/
theorem borelRADPOOpt_eq_borelReducedOpt [MeasurableSpace A]
    (P_X : Measure X) [IsProbabilityMeasure P_X] (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (hu_meas : Measurable (Function.uncurry u))
    {Aset : Set A} (hA : Aset.Nonempty)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    borelRADPOOpt (P_X.compProd κ) u umax Aset α w =
      borelReducedOpt P_X κ u umax Aset α w ∧
    borelReducedOpt P_X κ u umax Aset α w ≤ reducedOpt P_X κ u umax Aset α w := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hfst : (P_X.compProd κ).fst = P_X := Measure.fst_compProd P_X κ
  let S_dpo : Set ℝ := {v : ℝ | ∃ (a : X → A) (ν : Fin K → X → ℝ),
    IsBorelRADPOFeasible (P_X.compProd κ) u umax Aset α a ν ∧
      v = radpoObj (P_X.compProd κ).fst w ν}
  let S_red : Set ℝ := {v : ℝ | ∃ (a : X → A) (t : Fin K → X → ℝ),
    Measurable a ∧ (∀ x : X, a x ∈ Aset) ∧ (∀ k : Fin K, Measurable (t k)) ∧
      IsReducedFeasible P_X α t ∧ v = reducedObj P_X κ u umax w a t}
  have hS_dpo_ne : S_dpo.Nonempty := ⟨0, fun _ ↦ a₀, fun _ _ ↦ 0,
    ⟨measurable_const, fun _ ↦ ha₀, fun _ ↦ measurable_const,
      isRADPOFeasible_zero (P_X.compProd κ) hu humax hα (fun _ ↦ a₀)⟩,
    (radpoObj_zero _ w).symm⟩
  have hS_red_ne : S_red.Nonempty :=
    ⟨reducedObj P_X κ u umax w (fun _ ↦ a₀) (fun _ _ ↦ 1), fun _ ↦ a₀, fun _ _ ↦ 1,
      measurable_const, fun _ ↦ ha₀, fun _ ↦ measurable_const, isReducedFeasible_one P_X hα, rfl⟩
  have hS_dpo_bdd : BddAbove S_dpo := ⟨∑ k : Fin K, w k * umax, fun _ ⟨_, _, h, hv⟩ ↦
    hv ▸ radpoObj_le_sum_mul_umax hw h.2.2.2⟩
  have hS_red_bdd : BddAbove S_red := ⟨∑ k : Fin K, w k * umax, fun _ ⟨a, t, _, _, _, _, hv⟩ ↦
    hv ▸ reducedObj_le_sum_mul_umax P_X κ u humax hw a t⟩
  have hle_red : borelReducedOpt P_X κ u umax Aset α w ≤ reducedOpt P_X κ u umax Aset α w :=
    csSup_le_csSup (reducedFeasibleValSet_bddAbove P_X κ u humax Aset α hw) hS_red_ne
      fun _ ⟨a, t, _, ha, _, ht, hv⟩ ↦ ⟨a, t, ha, ht, hv⟩
  refine ⟨le_antisymm ?_ ?_, hle_red⟩
  · refine csSup_le hS_dpo_ne ?_
    rintro _ ⟨a, ν, ⟨ha_m, ha_A, hν_m, hfeas⟩, rfl⟩
    have hS_meas : ∀ k : Fin K, MeasurableSet {p : X × Y | ν k p.1 ≤ u (a p.1) p.2} := fun k ↦
      measurableSet_le ((hν_m k).comp measurable_fst)
        (hu_meas.comp ((ha_m.comp measurable_fst).prodMk measurable_snd))
    have ht_m : ∀ k : Fin K, Measurable (localCoverage κ u a ν k) := fun k ↦
      (Kernel.measurable_kernel_prodMk_left (hS_meas k)).ennreal_toReal
    have ht_feas : IsReducedFeasible P_X α (localCoverage κ u a ν) :=
      isReducedFeasible_localCoverage P_X κ hfeas hS_meas
    rw [hfst]
    exact (radpoObj_le_reducedObj_localCoverage P_X κ humax hw hfeas).trans
      (le_csSup hS_red_bdd ⟨a, localCoverage κ u a ν, ha_m, ha_A, ht_m, ht_feas, rfl⟩)
  · refine csSup_le hS_red_ne ?_
    rintro _ ⟨a, t, ha_m, ha_A, ht_m, ht_feas, rfl⟩
    let ν : Fin K → X → ℝ := fun k x ↦ condUtilityQuantile κ u umax x (a x) (t k x)
    have hQ_meas := measurable_condUtilityQuantile κ hu humax hu_meas
    have hν_m : ∀ k : Fin K, Measurable (ν k) := fun k ↦
      hQ_meas.comp (measurable_id.prodMk (ha_m.prodMk (ht_m k)))
    have hua_m : ∀ x : X, Measurable (u (a x)) :=
      fun x ↦ hu_meas.comp (measurable_const.prodMk measurable_id)
    have hS_meas : ∀ k : Fin K, MeasurableSet {p : X × Y | ν k p.1 ≤ u (a p.1) p.2} := fun k ↦
      measurableSet_le ((hν_m k).comp measurable_fst)
        (hu_meas.comp ((ha_m.comp measurable_fst).prodMk measurable_snd))
    obtain ⟨hfeas, hobj⟩ :=
      isRADPOFeasible_condUtilityQuantile P_X κ hu humax w a ht_feas hua_m hS_meas
    have hrad_eq : radpoObj P_X w ν = radpoObj (P_X.compProd κ).fst w ν := by rw [hfst]
    rw [← hobj, hrad_eq]
    exact le_csSup hS_dpo_bdd ⟨a, ν, ⟨ha_m, ha_A, hν_m, hfeas⟩, rfl⟩

/-- **Nested Inner-Measure Reduction**: for any outage-guarded $\mathrm{RA\text{-}DPO}$ feasible
pair $(a, \nu)$ under $P = P_X \otimes \kappa$ (without assuming measurability of $a$, $\nu$, or
$u$), taking cumulative unions $M_k = \bigcup_{j \le k} M_{0, j}$ of measurable inner-measure
reliability events produces a Borel-measurable reduced-feasible allocation
$t_k(x) = (\kappa x)\{y : (x, y) \in M_k\}$ dominating $\nu_k(x)$ via $Q_{t_k(x)}(x; a(x))$. -/
theorem exists_isReducedFeasible_of_isRADPOFeasible (P_X : Measure X)
    [IsProbabilityMeasure P_X] (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible (P_X.compProd κ) u umax α a ν) :
    ∃ t : Fin K → X → ℝ,
      (∀ k : Fin K, Measurable (t k)) ∧
      IsReducedFeasible P_X α t ∧
      (∀ (k : Fin K) (x : X), ν k x ≤ condUtilityQuantile κ u umax x (a x) (t k x)) ∧
      radpoObj P_X w ν ≤ reducedObj P_X κ u umax w a t := by
  choose M₀ hM₀_meas hM₀_sub hM₀_prob using fun k ↦ hfeas.exists_measurableSet_subset k
  let M : Fin K → Set (X × Y) := fun k ↦ ⋃ (j : Fin K) (_ : j ≤ k), M₀ j
  have hM_meas : ∀ k : Fin K, MeasurableSet (M k) :=
    fun k ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hM₀_meas j
  have hM_mono : Monotone M := fun i j hij p hp ↦ by
    rcases Set.mem_iUnion.mp hp with ⟨l, hpl⟩
    rcases Set.mem_iUnion.mp hpl with ⟨hli, hpl'⟩
    exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨le_trans hli hij, hpl'⟩⟩
  have hM_sub : ∀ k : Fin K, M k ⊆ {p : X × Y | ν k p.1 ≤ u (a p.1) p.2} := fun k p hp ↦ by
    rcases Set.mem_iUnion.mp hp with ⟨j, hpj⟩
    rcases Set.mem_iUnion.mp hpj with ⟨hjk, hpj'⟩
    exact le_trans (hfeas.antitone p.1 hjk) (hM₀_sub j hpj')
  have hM_prob : ∀ k : Fin K, 1 - α k ≤ (P_X.compProd κ).real (M k) := fun k ↦
    (hM₀_prob k).trans (measureReal_mono fun p hp ↦
      Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨le_rfl, hp⟩⟩)
  let t : Fin K → X → ℝ := fun k x ↦ (κ x).real {y : Y | (x, y) ∈ M k}
  have ht_meas : ∀ k : Fin K, Measurable (t k) :=
    fun k ↦ (Kernel.measurable_kernel_prodMk_left (hM_meas k)).ennreal_toReal
  have ht_ord : ∀ x : X, (fun k ↦ t k x) ∈ orderedCoverageSet K := fun x ↦
    ⟨fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩,
      fun _ _ hij ↦ measureReal_mono fun _ hy ↦ hM_mono hij hy⟩
  have ht_feas : IsReducedFeasible P_X α t := ⟨ht_ord, fun k ↦ by
    obtain ⟨hint, heq⟩ := compProd_measureReal_eq_integral P_X κ (hM_meas k)
    exact ⟨hint, heq ▸ hM_prob k⟩⟩
  have hdom : ∀ (k : Fin K) (x : X),
      ν k x ≤ condUtilityQuantile κ u umax x (a x) (t k x) := fun k x ↦
    le_condUtilityQuantile κ u umax x (a x) (hfeas.cert_nonneg k x) (hfeas.cert_le_umax k x)
      (measureReal_mono fun _ hy ↦ hM_sub k hy)
  refine ⟨t, ht_meas, ht_feas, hdom, ?_⟩
  rw [radpoObj_def, reducedObj_def]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (rieszIntegralExt_mono_of_nonneg (hfeas.cert_nonneg k) (hdom k)
      ⟨umax, fun x ↦ condUtilityQuantile_le_umax κ u humax x (a x) (t k x)⟩)
    (hw k)

/-- Every Borel-feasible $\mathrm{RA\text{-}DPO}$ solution valued in `Aset` is feasible for
`radpoOpt` on the restricted action subtype `↥Aset`. -/
theorem borelRADPOOpt_le_radpoOpt_restrict [MeasurableSpace A]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {Aset : Set A} (hA : Aset.Nonempty)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    borelRADPOOpt P u umax Aset α w ≤
      radpoOpt P (fun (a : ↥Aset) y ↦ u a.1 y) umax α w := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hS_ne : {v : ℝ | ∃ (a : X → A) (ν : Fin K → X → ℝ),
      IsBorelRADPOFeasible P u umax Aset α a ν ∧ v = radpoObj P.fst w ν}.Nonempty :=
    ⟨0, fun _ ↦ a₀, fun _ _ ↦ 0,
      ⟨measurable_const, fun _ ↦ ha₀, fun _ ↦ measurable_const,
        isRADPOFeasible_zero P hu humax hα (fun _ ↦ a₀)⟩,
      (radpoObj_zero _ w).symm⟩
  refine csSup_le hS_ne ?_
  rintro _ ⟨a, ν, ⟨_, ha_A, _, hfeas⟩, rfl⟩
  have hfeas_sub : IsRADPOFeasible P (fun (a : ↥Aset) y ↦ u a.1 y) umax α
      (fun x ↦ ⟨a x, ha_A x⟩) ν := by
    simpa [isRADPOFeasible_iff] using hfeas
  exact le_radpoOpt_of_isRADPOFeasible hw hfeas_sub

/-- Under $P = P_X \otimes \kappa$, the outage-guarded optimal value `radpoOpt` over policies
valued in `↥Aset` is bounded above by `reducedOpt` on `Aset`. -/
theorem radpoOpt_restrict_le_reducedOpt
    (P_X : Measure X) [IsProbabilityMeasure P_X] (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {Aset : Set A} (hA : Aset.Nonempty)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    radpoOpt (P_X.compProd κ) (fun (a : ↥Aset) y ↦ u a.1 y) umax α w ≤
      reducedOpt P_X κ u umax Aset α w := by
  have : Nonempty ↥Aset := hA.to_subtype
  have hu_sub : IsBoundedUtility (fun (a : ↥Aset) y ↦ u a.1 y) umax :=
    isBoundedUtility_iff.mpr fun a y ↦ ⟨hu.nonneg a.1 y, hu.le_umax a.1 y⟩
  rw [radpoOpt_le_iff hu_sub humax hα hw, Measure.fst_compProd]
  intro a_sub ν hfeas_sub
  have hfeas : IsRADPOFeasible (P_X.compProd κ) u umax α (fun x ↦ (a_sub x).1) ν := by
    simpa [isRADPOFeasible_iff] using hfeas_sub
  obtain ⟨t, _, ht_feas, _, hobj_le⟩ :=
    exists_isReducedFeasible_of_isRADPOFeasible P_X κ humax hw hfeas
  exact hobj_le.trans
    (le_reducedOpt_of_isReducedFeasible humax hw (fun x ↦ (a_sub x).2) ht_feas)

/-- Full-action-space specialization: `borelRADPOOpt` on `Set.univ` is bounded above by
`radpoOpt`. -/
theorem borelRADPOOpt_le_radpoOpt_univ [MeasurableSpace A] [Nonempty A]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    borelRADPOOpt P u umax Set.univ α w ≤ radpoOpt P u umax α w := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hS_ne : {v : ℝ | ∃ (a : X → A) (ν : Fin K → X → ℝ),
      IsBorelRADPOFeasible P u umax Set.univ α a ν ∧ v = radpoObj P.fst w ν}.Nonempty :=
    ⟨0, fun _ ↦ a₀, fun _ _ ↦ 0,
      ⟨measurable_const, fun _ ↦ Set.mem_univ _, fun _ ↦ measurable_const,
        isRADPOFeasible_zero P hu humax hα (fun _ ↦ a₀)⟩,
      (radpoObj_zero _ w).symm⟩
  refine csSup_le hS_ne ?_
  rintro _ ⟨a, ν, ⟨_, _, _, hfeas⟩, rfl⟩
  exact le_radpoOpt_of_isRADPOFeasible hw hfeas

/-- Full-action-space specialization: under $P = P_X \otimes \kappa$, `radpoOpt` is bounded above
by `reducedOpt` on `Set.univ`. -/
theorem radpoOpt_le_reducedOpt_univ [Nonempty A]
    (P_X : Measure X) [IsProbabilityMeasure P_X] (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    radpoOpt (P_X.compProd κ) u umax α w ≤ reducedOpt P_X κ u umax Set.univ α w := by
  rw [radpoOpt_le_iff hu humax hα hw, Measure.fst_compProd]
  intro a ν hfeas
  obtain ⟨t, _, ht_feas, _, hobj_le⟩ :=
    exists_isReducedFeasible_of_isRADPOFeasible P_X κ humax hw hfeas
  exact hobj_le.trans
    (le_reducedOpt_of_isReducedFeasible humax hw (fun _ ↦ Set.mem_univ _) ht_feas)

/-! ### Section 3.3: Dual Problem, Weak Duality, and Slater Strict Feasibility -/

/-- Weighted conditional quantile sum
$G(x, a, \mathbf{t}) = \sum_{k=1}^K w_k Q_{t_k}(x; a)$. -/
noncomputable def weightedQuantileObj (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (x : X) (a : A) (t : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w k * condUtilityQuantile κ u umax x a (t k)

theorem weightedQuantileObj_def (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (x : X) (a : A) (t : Fin K → ℝ) :
    weightedQuantileObj κ u umax w x a t =
      ∑ k : Fin K, w k * condUtilityQuantile κ u umax x a (t k) := by
  rfl

theorem weightedQuantileObj_nonneg (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (x : X) (a : A) (t : Fin K → ℝ) :
    0 ≤ weightedQuantileObj κ u umax w x a t :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (condUtilityQuantile_nonneg κ u umax x a (t k))

theorem weightedQuantileObj_le_sum_mul_umax (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ}
    (humax : 0 ≤ umax) {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (x : X) (a : A) (t : Fin K → ℝ) :
    weightedQuantileObj κ u umax w x a t ≤ ∑ k : Fin K, w k * umax :=
  Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (condUtilityQuantile_le_umax κ u humax x a (t k)) (hw k)

theorem weightedQuantileObj_le_umax (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ}
    (humax : 0 ≤ umax) {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w)
    (x : X) (a : A) (t : Fin K → ℝ) :
    weightedQuantileObj κ u umax w x a t ≤ umax := by
  calc weightedQuantileObj κ u umax w x a t
      ≤ ∑ k : Fin K, w k * umax := weightedQuantileObj_le_sum_mul_umax κ u humax hw.nonneg x a t
    _ = (∑ k : Fin K, w k) * umax := (Finset.sum_mul _ _ _).symm
    _ = umax := by rw [hw.sum_eq_one, one_mul]

/-- Joint measurability of $(x, a, \mathbf{t}) \mapsto \sum_{k=1}^K w_k Q_{t_k}(x; a)$ whenever
$\kappa$ is a Markov kernel and $u : A \times Y \to [0, u_{\max}]$ is jointly measurable. -/
theorem measurable_weightedQuantileObj [MeasurableSpace A]
    (κ : Kernel X Y) [IsMarkovKernel κ] {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (hu_meas : Measurable (Function.uncurry u)) {K : ℕ} (w : Fin K → ℝ) :
    Measurable (fun q : X × (A × (Fin K → ℝ)) ↦
      weightedQuantileObj κ u umax w q.1 q.2.1 q.2.2) := by
  have hQ := measurable_condUtilityQuantile κ hu humax hu_meas
  unfold weightedQuantileObj
  refine Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul ?_
  exact hQ.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))))

private theorem upperSemicontinuousOn_const_mul {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ} {s : Set Z} {c : ℝ} (hc : 0 ≤ c) (hf : UpperSemicontinuousOn f s) :
    UpperSemicontinuousOn (fun z ↦ c * f z) s :=
  Continuous.comp_upperSemicontinuousOn (continuous_const.mul continuous_id) hf
    fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc

private theorem upperSemicontinuousOn_add {Z : Type*} [TopologicalSpace Z]
    {f g : Z → ℝ} {s : Set Z}
    (hf : UpperSemicontinuousOn f s) (hg : UpperSemicontinuousOn g s) :
    UpperSemicontinuousOn (fun z ↦ f z + g z) s := by
  intro z₀ hz₀ c hc
  change f z₀ + g z₀ < c at hc
  obtain ⟨d, hfd, hdc⟩ := exists_between (lt_sub_iff_add_lt.mpr hc)
  filter_upwards [hf z₀ hz₀ d hfd, hg z₀ hz₀ (c - d) (lt_sub_comm.mp hdc)] with z h1 h2
  linarith

/-- Pointwise upper semicontinuity of $(a, \mathbf{t}) \mapsto \sum_{k=1}^K w_k Q_{t_k}(x; a)$ on
$\mathcal{A} \times \mathcal{T}$ whenever $A$ is first countable, $\kappa$ is a Markov kernel,
$u : A \times Y \to [0, u_{\max}]$ has measurable slices $u(a, \cdot)$ for $a \in \mathcal{A}$ and
upper semicontinuous slices $a \mapsto u(a, y)$ on $\mathcal{A}$, and $w_k \ge 0$. -/
theorem upperSemicontinuousOn_weightedQuantileObj
    [TopologicalSpace A] [FirstCountableTopology A]
    (κ : Kernel X Y) [IsMarkovKernel κ] {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax) {Aset : Set A}
    (hu_meas : ∀ a ∈ Aset, Measurable (u a))
    (hu_usc : ∀ y : Y, UpperSemicontinuousOn (fun a : A ↦ u a y) Aset)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) (x : X) :
    UpperSemicontinuousOn (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2)
      (Aset ×ˢ orderedCoverageSet K) := by
  let D : Set (A × (Fin K → ℝ)) := Aset ×ˢ orderedCoverageSet K
  have hQ_usc := upperSemicontinuousOn_condUtilityQuantile κ hu humax hu_meas hu_usc x
  have hterm : ∀ k : Fin K,
      UpperSemicontinuousOn
        (fun p : A × (Fin K → ℝ) ↦ w k * condUtilityQuantile κ u umax x p.1 (p.2 k)) D :=
    fun k ↦ by
      have hproj_cont : Continuous (fun p : A × (Fin K → ℝ) ↦ (p.1, p.2 k)) :=
        continuous_fst.prodMk ((continuous_apply k).comp continuous_snd)
      have hmaps : Set.MapsTo (fun p : A × (Fin K → ℝ) ↦ (p.1, p.2 k)) D
          (Aset ×ˢ Set.Iic (1 : ℝ)) :=
        fun _ hp ↦ ⟨hp.1, (hp.2.1 k).2⟩
      exact upperSemicontinuousOn_const_mul (hw k) (hQ_usc.comp hproj_cont.continuousOn hmaps)
  suffices h : ∀ S : Finset (Fin K),
      UpperSemicontinuousOn
        (fun p : A × (Fin K → ℝ) ↦ ∑ k ∈ S, w k * condUtilityQuantile κ u umax x p.1 (p.2 k)) D
    from h Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    simpa using continuousOn_const.upperSemicontinuousOn
  | @insert k S hk ih =>
    have heq :
        (fun p : A × (Fin K → ℝ) ↦
          ∑ j ∈ insert k S, w j * condUtilityQuantile κ u umax x p.1 (p.2 j)) =
        fun p : A × (Fin K → ℝ) ↦
          w k * condUtilityQuantile κ u umax x p.1 (p.2 k) +
            ∑ j ∈ S, w j * condUtilityQuantile κ u umax x p.1 (p.2 j) := by
      ext p
      exact Finset.sum_insert hk
    rw [heq]
    exact upperSemicontinuousOn_add (hterm k) ih

/-- By finite-sum additivity and nonnegative homogeneity of `rieszIntegralExt`, `reducedObj` equals
the `rieszIntegralExt` of $x \mapsto G(x, a(x), \mathbf{t}(x))$. -/
theorem rieszIntegralExt_weightedQuantileObj_eq_reducedObj (P_X : Measure X) [IsFiniteMeasure P_X]
    (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (a : X → A) (t : Fin K → X → ℝ) :
    rieszIntegralExt P_X (fun x ↦ weightedQuantileObj κ u umax w x (a x) (fun k ↦ t k x)) =
      reducedObj P_X κ u umax w a t := by
  unfold weightedQuantileObj reducedObj
  rw [rieszIntegralExt_sum_eq Finset.univ
    (fun k _ x ↦ mul_nonneg (hw k) (condUtilityQuantile_nonneg κ u umax x (a x) (t k x)))
    (fun k _ ↦ ⟨w k * umax, fun x ↦
      mul_le_mul_of_nonneg_left (condUtilityQuantile_le_umax κ u humax x (a x) (t k x)) (hw k)⟩)]
  exact Finset.sum_congr rfl fun k _ ↦
    rieszIntegralExt_smul_of_nonneg (w k)
      (fun x ↦ condUtilityQuantile_nonneg κ u umax x (a x) (t k x))
      ⟨umax, fun x ↦ condUtilityQuantile_le_umax κ u humax x (a x) (t k x)⟩

/-- Pointwise Lagrangian objective
$\sum_{k=1}^K w_k Q_{t_k}(x; a) + \sum_{k=1}^K \beta_k t_k$
at input $x$, action $a$, local coverage vector $\mathbf{t}$, and dual multipliers
$\boldsymbol{\beta}$. -/
noncomputable def pointwiseLagrangian (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w β : Fin K → ℝ) (x : X) (a : A) (t : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w k * condUtilityQuantile κ u umax x a (t k) + ∑ k : Fin K, β k * t k

theorem pointwiseLagrangian_def (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w β : Fin K → ℝ) (x : X) (a : A) (t : Fin K → ℝ) :
    pointwiseLagrangian κ u umax w β x a t =
      ∑ k : Fin K, w k * condUtilityQuantile κ u umax x a (t k) + ∑ k : Fin K, β k * t k := by
  rfl

theorem pointwiseLagrangian_eq_weightedQuantileObj_add (κ : Kernel X Y) (u : A → Y → ℝ)
    (umax : ℝ) {K : ℕ} (w β : Fin K → ℝ) (x : X) (a : A) (t : Fin K → ℝ) :
    pointwiseLagrangian κ u umax w β x a t =
      weightedQuantileObj κ u umax w x a t + ∑ k : Fin K, β k * t k := by
  rfl

theorem pointwiseLagrangian_nonneg_of_nonneg (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} {w β : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) (hβ : ∀ k : Fin K, 0 ≤ β k)
    (x : X) (a : A) {t : Fin K → ℝ} (ht : t ∈ orderedCoverageSet K) :
    0 ≤ pointwiseLagrangian κ u umax w β x a t :=
  add_nonneg (weightedQuantileObj_nonneg κ u umax hw x a t)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hβ k) (ht.1 k).1)

theorem pointwiseLagrangian_le_bound (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ}
    (humax : 0 ≤ umax) {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (β : Fin K → ℝ) (x : X) (a : A) {t : Fin K → ℝ} (ht : t ∈ orderedCoverageSet K) :
    pointwiseLagrangian κ u umax w β x a t ≤
      ∑ k : Fin K, w k * umax + ∑ k : Fin K, |β k| := by
  refine add_le_add (weightedQuantileObj_le_sum_mul_umax κ u humax hw x a t)
    (Finset.sum_le_sum fun k _ ↦ ?_)
  calc β k * t k
      ≤ |β k| * t k := mul_le_mul_of_nonneg_right (le_abs_self (β k)) (ht.1 k).1
    _ ≤ |β k| * 1 := mul_le_mul_of_nonneg_left (ht.1 k).2 (abs_nonneg (β k))
    _ = |β k| := mul_one _

/-- Pointwise dual supremum
$\sup_{a \in \mathcal{A},\, \mathbf{t} \in \mathcal{T}}
\bigl\{\sum_{k=1}^K w_k Q_{t_k}(x; a) + \sum_{k=1}^K \beta_k t_k\bigr\}$
at input $x$. -/
noncomputable def pointwiseDualSup (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ) (Aset : Set A)
    {K : ℕ} (w β : Fin K → ℝ) (x : X) : ℝ :=
  sSup ((fun p : A × (Fin K → ℝ) ↦ pointwiseLagrangian κ u umax w β x p.1 p.2) ''
    (Aset ×ˢ orderedCoverageSet K))

theorem pointwiseDualSup_def (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ) (Aset : Set A)
    {K : ℕ} (w β : Fin K → ℝ) (x : X) :
    pointwiseDualSup κ u umax Aset w β x =
      sSup ((fun p : A × (Fin K → ℝ) ↦ pointwiseLagrangian κ u umax w β x p.1 p.2) ''
        (Aset ×ˢ orderedCoverageSet K)) := by
  rfl

theorem pointwiseLagrangian_image_bddAbove (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ}
    (humax : 0 ≤ umax) (Aset : Set A) {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (β : Fin K → ℝ) (x : X) :
    BddAbove ((fun p : A × (Fin K → ℝ) ↦ pointwiseLagrangian κ u umax w β x p.1 p.2) ''
      (Aset ×ˢ orderedCoverageSet K)) := by
  refine ⟨∑ k : Fin K, w k * umax + ∑ k : Fin K, |β k|, ?_⟩
  rintro _ ⟨⟨a, t⟩, ⟨_, ht⟩, rfl⟩
  exact pointwiseLagrangian_le_bound κ u humax hw β x a ht

theorem le_pointwiseDualSup (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax)
    {Aset : Set A} {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (β : Fin K → ℝ) (x : X) {a : A} (ha : a ∈ Aset)
    {t : Fin K → ℝ} (ht : t ∈ orderedCoverageSet K) :
    pointwiseLagrangian κ u umax w β x a t ≤ pointwiseDualSup κ u umax Aset w β x :=
  le_csSup (pointwiseLagrangian_image_bddAbove κ u humax Aset hw β x)
    (Set.mem_image_of_mem (fun p : A × (Fin K → ℝ) ↦ pointwiseLagrangian κ u umax w β x p.1 p.2)
      (Set.mk_mem_prod ha ht))

theorem pointwiseDualSup_le_bound (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ}
    (humax : 0 ≤ umax) (Aset : Set A) {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (β : Fin K → ℝ) (x : X) :
    pointwiseDualSup κ u umax Aset w β x ≤
      ∑ k : Fin K, w k * umax + ∑ k : Fin K, |β k| := by
  refine Real.sSup_le ?_ (add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) humax)
    (Finset.sum_nonneg fun k _ ↦ abs_nonneg (β k)))
  rintro _ ⟨⟨a, t⟩, ⟨_, ht⟩, rfl⟩
  exact pointwiseLagrangian_le_bound κ u humax hw β x a ht

theorem pointwiseDualSup_nonneg_of_nonneg (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} {w β : Fin K → ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k) (hβ : ∀ k : Fin K, 0 ≤ β k) (x : X) :
    0 ≤ pointwiseDualSup κ u umax Aset w β x := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨⟨a, t⟩, ⟨_, ht⟩, rfl⟩
  exact pointwiseLagrangian_nonneg_of_nonneg κ u umax hw hβ x a ht

/-- Dual objective function
$d(\boldsymbol{\beta}) = \mathbb{E}_X\bigl[\sup_{a \in \mathcal{A},\, \mathbf{t} \in \mathcal{T}}
\{\sum_{k=1}^K w_k Q_{t_k}(X; a) + \sum_{k=1}^K \beta_k t_k\}\bigr] -
\sum_{k=1}^K \beta_k (1 - \alpha_k)$. -/
noncomputable def dualObj (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w β : Fin K → ℝ) : ℝ :=
  rieszIntegralExt P_X (pointwiseDualSup κ u umax Aset w β) - ∑ k : Fin K, β k * (1 - α k)

theorem dualObj_def (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w β : Fin K → ℝ) :
    dualObj P_X κ u umax Aset α w β =
      rieszIntegralExt P_X (pointwiseDualSup κ u umax Aset w β) - ∑ k : Fin K, β k * (1 - α k) := by
  rfl

/-- Set of achievable dual objective values
$\{d(\boldsymbol{\beta}) : \boldsymbol{\beta} \ge \mathbf{0}\}$. -/
def dualFeasibleValSet (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) : Set ℝ :=
  {v : ℝ | ∃ β : Fin K → ℝ, (∀ k : Fin K, 0 ≤ β k) ∧ v = dualObj P_X κ u umax Aset α w β}

theorem dualFeasibleValSet_def (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) :
    dualFeasibleValSet P_X κ u umax Aset α w =
      {v : ℝ | ∃ β : Fin K → ℝ, (∀ k : Fin K, 0 ≤ β k) ∧ v = dualObj P_X κ u umax Aset α w β} := by
  rfl

@[simp, grind =]
theorem mem_dualFeasibleValSet_iff {P_X : Measure X} {κ : Kernel X Y}
    {u : A → Y → ℝ} {umax : ℝ} {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ} {v : ℝ} :
    v ∈ dualFeasibleValSet P_X κ u umax Aset α w ↔
      ∃ β : Fin K → ℝ, (∀ k : Fin K, 0 ≤ β k) ∧ v = dualObj P_X κ u umax Aset α w β :=
  Iff.rfl

theorem dualFeasibleValSet_nonempty (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ)
    (umax : ℝ) (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) :
    (dualFeasibleValSet P_X κ u umax Aset α w).Nonempty :=
  ⟨dualObj P_X κ u umax Aset α w 0, 0, fun _ ↦ le_rfl, rfl⟩

/-- Optimal value $\inf_{\boldsymbol{\beta} \ge \mathbf{0}} d(\boldsymbol{\beta})$ of the dual
problem. -/
noncomputable def dualOpt (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) : ℝ :=
  sInf (dualFeasibleValSet P_X κ u umax Aset α w)

theorem dualOpt_def (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) :
    dualOpt P_X κ u umax Aset α w = sInf (dualFeasibleValSet P_X κ u umax Aset α w) := by
  rfl

/-- **Weak Duality**: for every reduced-feasible pair $(a, t)$ with $a(x) \in \mathcal{A}$ and
every nonnegative multiplier vector $\boldsymbol{\beta} \ge \mathbf{0}$, the reduced objective is
bounded above by the dual objective $d(\boldsymbol{\beta})$. -/
theorem reducedObj_le_dualObj (P_X : Measure X) [IsFiniteMeasure P_X] (κ : Kernel X Y)
    (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax) (Aset : Set A)
    {K : ℕ} {α w β : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) (hβ : ∀ k : Fin K, 0 ≤ β k)
    {a : X → A} {t : Fin K → X → ℝ} (ha : ∀ x : X, a x ∈ Aset)
    (ht : IsReducedFeasible P_X α t) :
    reducedObj P_X κ u umax w a t ≤ dualObj P_X κ u umax Aset α w β := by
  have hlag_le :
      rieszIntegralExt P_X
          (fun x ↦ pointwiseLagrangian κ u umax w β x (a x) (fun k ↦ t k x)) ≤
        rieszIntegralExt P_X (pointwiseDualSup κ u umax Aset w β) :=
    rieszIntegralExt_mono_of_nonneg
      (fun x ↦ pointwiseLagrangian_nonneg_of_nonneg κ u umax hw hβ x (a x) (ht.1 x))
      (fun x ↦ le_pointwiseDualSup κ u humax hw β x (ha x) (ht.1 x))
      ⟨∑ k : Fin K, w k * umax + ∑ k : Fin K, |β k|,
        fun x ↦ pointwiseDualSup_le_bound κ u humax Aset hw β x⟩
  have hsum_int : Integrable (fun x ↦ ∑ k : Fin K, β k * t k x) P_X :=
    integrable_finsetSum Finset.univ fun k _ ↦ (ht.integrable k).const_mul (β k)
  have hlag_split :
      rieszIntegralExt P_X
          (fun x ↦ pointwiseLagrangian κ u umax w β x (a x) (fun k ↦ t k x)) =
        reducedObj P_X κ u umax w a t + ∑ k : Fin K, β k * ∫ x, t k x ∂P_X := by
    simp only [pointwiseLagrangian_eq_weightedQuantileObj_add]
    rw [rieszIntegralExt_add
      ⟨fun _ ↦ 0, integrable_zero X ℝ P_X,
        fun x ↦ weightedQuantileObj_nonneg κ u umax hw x (a x) (fun k ↦ t k x)⟩
      ⟨fun _ ↦ ∑ k : Fin K, w k * umax, integrable_const _,
        fun x ↦ weightedQuantileObj_le_sum_mul_umax κ u humax hw x (a x) (fun k ↦ t k x)⟩
      ⟨fun x ↦ ∑ k : Fin K, β k * t k x, hsum_int, fun _ ↦ le_rfl⟩
      ⟨fun x ↦ ∑ k : Fin K, β k * t k x, hsum_int, fun _ ↦ le_rfl⟩]
    rw [rieszIntegralExt_weightedQuantileObj_eq_reducedObj P_X κ u humax hw a t,
      rieszIntegralExt_eq_integral hsum_int,
      integral_finsetSum Finset.univ fun k _ ↦ (ht.integrable k).const_mul (β k)]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (β k) (t k)
  have hcov_sum : ∑ k : Fin K, β k * (1 - α k) ≤ ∑ k : Fin K, β k * ∫ x, t k x ∂P_X :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ht.coverage k) (hβ k)
  unfold dualObj
  linarith

theorem reducedOpt_le_dualObj (P_X : Measure X) [IsProbabilityMeasure P_X] (κ : Kernel X Y)
    (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax) {Aset : Set A} (hA : Aset.Nonempty)
    {K : ℕ} {α w β : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k)
    (hw : ∀ k : Fin K, 0 ≤ w k) (hβ : ∀ k : Fin K, 0 ≤ β k) :
    reducedOpt P_X κ u umax Aset α w ≤ dualObj P_X κ u umax Aset α w β := by
  refine csSup_le (reducedFeasibleValSet_nonempty P_X κ u umax hA hα w) ?_
  rintro _ ⟨a, t, ha, ht, rfl⟩
  exact reducedObj_le_dualObj P_X κ u humax Aset hw hβ ha ht

theorem dualFeasibleValSet_bddBelow (P_X : Measure X) [IsProbabilityMeasure P_X]
    (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax)
    {Aset : Set A} (hA : Aset.Nonempty) {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    BddBelow (dualFeasibleValSet P_X κ u umax Aset α w) := by
  refine ⟨reducedOpt P_X κ u umax Aset α w, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  exact reducedOpt_le_dualObj P_X κ u humax hA hα hw hβ

theorem dualOpt_le_dualObj (P_X : Measure X) [IsProbabilityMeasure P_X] (κ : Kernel X Y)
    (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax) {Aset : Set A} (hA : Aset.Nonempty)
    {K : ℕ} {α w β : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k)
    (hw : ∀ k : Fin K, 0 ≤ w k) (hβ : ∀ k : Fin K, 0 ≤ β k) :
    dualOpt P_X κ u umax Aset α w ≤ dualObj P_X κ u umax Aset α w β :=
  csInf_le (dualFeasibleValSet_bddBelow P_X κ u humax hA hα hw) ⟨β, hβ, rfl⟩

/-- **Weak Duality between Primal Reduced Optimum and Dual Optimum**:
$\mathrm{reducedOpt} \le \mathrm{dualOpt}$. -/
theorem reducedOpt_le_dualOpt (P_X : Measure X) [IsProbabilityMeasure P_X] (κ : Kernel X Y)
    (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax) {Aset : Set A} (hA : Aset.Nonempty)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    reducedOpt P_X κ u umax Aset α w ≤ dualOpt P_X κ u umax Aset α w := by
  refine le_csInf (dualFeasibleValSet_nonempty P_X κ u umax Aset α w) ?_
  rintro _ ⟨β, hβ, rfl⟩
  exact reducedOpt_le_dualObj P_X κ u humax hA hα hw hβ

/-- Ordered constant Slater coverage allocation $t_k = 1 - \alpha_k + \varepsilon$. -/
def slaterAllocation {K : ℕ} (α : Fin K → ℝ) (ε : ℝ) (k : Fin K) : ℝ :=
  1 - α k + ε

theorem slaterAllocation_def {K : ℕ} (α : Fin K → ℝ) (ε : ℝ) (k : Fin K) :
    slaterAllocation α ε k = 1 - α k + ε := by
  rfl

theorem slaterAllocation_mem_orderedCoverageSet {K : ℕ} {α : Fin K → ℝ}
    (hα : IsOutageLevelSeq α) {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ∀ k : Fin K, ε < α k) :
    slaterAllocation α ε ∈ orderedCoverageSet K := by
  refine ⟨fun k ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · have h1 := hα.one_sub_pos k
    unfold slaterAllocation
    linarith
  · have h2 := hε_lt k
    unfold slaterAllocation
    linarith
  · have h3 := hα.monotone_one_sub hij
    unfold slaterAllocation
    linarith

/-- For any $\varepsilon \in (0, \min_k \alpha_k)$, the ordered constant allocation
$t_k(x) = 1 - \alpha_k + \varepsilon$ is strictly feasible for the reduced problem. -/
theorem slaterAllocation_strict_feasible (P_X : Measure X) [IsProbabilityMeasure P_X]
    {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ∀ k : Fin K, ε < α k) :
    IsReducedFeasible P_X α (fun k _ ↦ slaterAllocation α ε k) ∧
      (∀ k : Fin K, ∫ _ : X, slaterAllocation α ε k ∂P_X = 1 - α k + ε) ∧
      ∀ k : Fin K, 1 - α k < ∫ _ : X, slaterAllocation α ε k ∂P_X := by
  have hint_eq : ∀ k : Fin K, ∫ _ : X, slaterAllocation α ε k ∂P_X = 1 - α k + ε := fun k ↦ by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, slaterAllocation_def]
  exact ⟨⟨fun _ ↦ slaterAllocation_mem_orderedCoverageSet hα hε_pos hε_lt,
    fun k ↦ ⟨integrable_const _, by linarith [hint_eq k]⟩⟩,
    hint_eq, fun k ↦ by linarith [hint_eq k]⟩

/-- Every valid outage level sequence $1 > \alpha_1 \ge \cdots \ge \alpha_K > 0$ admits a strictly
positive Slater margin $\varepsilon \in (0, \min_k \alpha_k)$. -/
theorem exists_slater_eps {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : Fin K, ε < α k := by
  cases K with
  | zero => exact ⟨1, zero_lt_one, fun k ↦ Fin.elim0 k⟩
  | succ n =>
    refine ⟨α (Fin.last n) / 2, half_pos (hα.pos (Fin.last n)), fun k ↦ ?_⟩
    have hle : α (Fin.last n) ≤ α k := hα.antitone (Fin.le_last k)
    linarith [hα.pos (Fin.last n)]

end LocalCoverageAndQuantiles

end Papers.arxiv_2609_11524
