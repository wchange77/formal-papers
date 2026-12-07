module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Chiariotti, Andrea Zanella, "A
   Theory of Goal-Oriented Medium Access: Protocol Design and Distributed Bandit Learning",
   arXiv:2508.19141 (v1), https://arxiv.org/abs/2508.19141. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2508_19141.Defs
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Goal-Oriented Medium Access (GoMA): Continuous Value Domains

Formalization of the continuous-VoI extension of the Goal-Oriented Medium Access (GoMA) model via
the probability integral transform and quantile functions, together with the threshold
best-response characterization (Theorem 3).

## Main declarations

- `contStrategySet`, `contExpectedTxProb`, `contOtherSilenceProb`, `contExpectedReward`:
  measurable quantile-space strategy sets $[0, 1]$ on $(0, 1)$, average transmission
  probabilities $\bar{x}_n = \int_0^1 x_n(p)\,dp$, other-node silence probabilities $\zeta_n$,
  and continuous expected reward $\mathbb{E}[R \mid \mathbf{x}]$.
- `contThresholdStrategy`, `valThresholdStrategy`, `contThresholdStrategy_cdf_eq`,
  `contExpectedReward_quantile_threshold_eq_setIntegral_Ioi`: quantile and value threshold
  strategies and inverse-transform equivalence via `MeasureTheory.Measure.quantile`.
- `contBestResponseValue`, `contBestResponseQuantile`, `contExpectedReward_update_eq`,
  `contExpectedReward_update_sub_eq`, `isBestResponseOn_contThresholdStrategy`,
  `isBestResponseOn_contThresholdStrategy_one_of_zero`,
  `exists_contThresholdStrategy_isBestResponseOn`: optimal value and quantile best-response
  thresholds, affine reward decomposition, constrained threshold best-response optimality
  (Theorem 3), degenerate $\zeta_n = 0$ coverage, and unconditional threshold best-response
  existence.
- `exists_contThresholdProfile_ge_contExpectedReward`,
  `isMaxOn_contExpectedReward_of_isMaxOn_threshold`,
  `isNashEquilibriumOn_of_isMaxOn_contThreshold`: continuous extension of Corollary 2.1 showing
  threshold-profile reward dominance, global maximality over `contStrategySet`, and constrained
  pure-strategy Nash equilibrium optimality.
- `contBestResponseQuantile_threshold_eq`, `exists_eq15_typo_mismatch`: specialization to
  threshold opponent profiles and counterexample showing the typographical discrepancy in
  Equation (15) relative to Equation (16).

## Source correspondence

- `paper.tex` (`arXiv:2508.19141v1`), Section III-B, Equation (13)
  (`eq:continuous_reward`), Problem (P4) (`prob:cont_br`), Theorem 3
  (`th:cont_best_response_threshold`), Equations (15)–(17) (`eq:tyhresholdcont`,
  `eq:threshold2`), and the continuous extension of Corollary 2.1 (`cor:threshold`).

## Formalization Notes

- Equation (15) (`eq:tyhresholdcont`) prints $\psi / \theta_n$ in place of $\psi / \zeta_n$ and
  $Q_n(p)$ in place of $Q_m(p)$ inside the sum over $m \neq n$; Equation (16) (`eq:threshold2`)
  gives the corrected expression, which `contBestResponseValue` and `contBestResponseQuantile`
  formalize (`exists_eq15_typo_mismatch` exhibits a concrete mismatch for Equation (15)).
-/

public section

namespace Papers.arxiv_2508_19141

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section ContinuousModel

/-- Feasible quantile-space strategy set for each node in the continuous GoMA problem:
measurable functions `x : ℝ → ℝ` taking values in `[0, 1]` on `(0, 1)`. -/
def contStrategySet (ι : Type*) : ι → Set (ℝ → ℝ) :=
  fun _ ↦ {x : ℝ → ℝ | Measurable x ∧ ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ x p ∧ x p ≤ 1}

/-- Definitional equation for `contStrategySet`. -/
theorem contStrategySet_def (ι : Type*) (i : ι) :
    contStrategySet ι i =
      {x : ℝ → ℝ | Measurable x ∧ ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ x p ∧ x p ≤ 1} := by
  unfold contStrategySet
  rfl

/-- Membership characterization for `contStrategySet`. -/
@[simp, grind =]
theorem mem_contStrategySet_iff {ι : Type*} {i : ι} {x : ℝ → ℝ} :
    x ∈ contStrategySet ι i ↔
      Measurable x ∧ ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ x p ∧ x p ≤ 1 := by
  rw [contStrategySet_def]
  rfl

/-- Expected transmission probability $\bar{x}_n = \int_0^1 x_n(p)\,dp$ in quantile space. -/
noncomputable def contExpectedTxProb (x : ℝ → ℝ) : ℝ :=
  ∫ p in Set.Ioo (0 : ℝ) 1, x p

/-- Definitional equation for `contExpectedTxProb`. -/
theorem contExpectedTxProb_def (x : ℝ → ℝ) :
    contExpectedTxProb x = ∫ p in Set.Ioo (0 : ℝ) 1, x p := by
  unfold contExpectedTxProb
  rfl

/-- Any strategy in `contStrategySet` is Bochner integrable on `(0, 1)`. -/
theorem integrableOn_of_mem_contStrategySet {ι : Type*} {i : ι} {x : ℝ → ℝ}
    (hx : x ∈ contStrategySet ι i) :
    IntegrableOn x (Set.Ioo (0 : ℝ) 1) := by
  rw [mem_contStrategySet_iff] at hx
  refine IntegrableOn.of_bound (by simp) hx.1.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 p hp).1]
  exact (hx.2 p hp).2

/-- Nonnegativity of `contExpectedTxProb` for strategies in `contStrategySet`. -/
theorem contExpectedTxProb_nonneg {ι : Type*} {i : ι} {x : ℝ → ℝ}
    (hx : x ∈ contStrategySet ι i) :
    0 ≤ contExpectedTxProb x := by
  rw [mem_contStrategySet_iff] at hx
  rw [contExpectedTxProb_def]
  exact setIntegral_nonneg measurableSet_Ioo fun p hp ↦ (hx.2 p hp).1

/-- Upper bound `contExpectedTxProb ≤ 1` for strategies in `contStrategySet`. -/
theorem contExpectedTxProb_le_one {ι : Type*} {i : ι} {x : ℝ → ℝ}
    (hx : x ∈ contStrategySet ι i) :
    contExpectedTxProb x ≤ 1 := by
  have hx' := hx
  rw [mem_contStrategySet_iff] at hx'
  rw [contExpectedTxProb_def]
  calc
    ∫ p in Set.Ioo (0 : ℝ) 1, x p ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
      refine setIntegral_mono_on (integrableOn_of_mem_contStrategySet hx)
        (integrableOn_const (by simp)) measurableSet_Ioo fun p hp ↦ (hx'.2 p hp).2
    _ = 1 := by simp

section ContinuousNetwork

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Silence probability $\zeta_n = \prod_{\ell \neq n} (1 - \bar{x}_\ell)$ that all nodes other
than `n` remain silent under continuous strategy profile `x`. -/
noncomputable def contOtherSilenceProb (x : ι → ℝ → ℝ) (n : ι) : ℝ :=
  ∏ l ∈ Finset.univ.erase n, (1 - contExpectedTxProb (x l))

/-- Definitional equation for `contOtherSilenceProb`. -/
theorem contOtherSilenceProb_def (x : ι → ℝ → ℝ) (n : ι) :
    contOtherSilenceProb x n =
      ∏ l ∈ Finset.univ.erase n, (1 - contExpectedTxProb (x l)) := by
  unfold contOtherSilenceProb
  rfl

/-- Updating node `n`'s own strategy does not change `contOtherSilenceProb x n`. -/
@[simp]
theorem contOtherSilenceProb_update_self (x : ι → ℝ → ℝ) (n : ι) (f : ℝ → ℝ) :
    contOtherSilenceProb (Function.update x n f) n = contOtherSilenceProb x n := by
  rw [contOtherSilenceProb_def, contOtherSilenceProb_def]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- Factoring out `1 - x̄_n` from `contOtherSilenceProb` at another node `m ≠ n`. -/
theorem contOtherSilenceProb_eq_mul_of_ne (x : ι → ℝ → ℝ) {m n : ι} (hmn : m ≠ n) :
    contOtherSilenceProb x m =
      (1 - contExpectedTxProb (x n)) *
        ∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l)) := by
  rw [contOtherSilenceProb_def]
  have hn_mem : n ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ n⟩
  exact (Finset.mul_prod_erase (Finset.univ.erase m) _ hn_mem).symm

/-- Updating node `n`'s strategy scales `contOtherSilenceProb` at `m ≠ n` linearly in
`1 - x̄_n`. -/
theorem contOtherSilenceProb_update_of_ne (x : ι → ℝ → ℝ) {m n : ι} (hmn : m ≠ n) (f : ℝ → ℝ) :
    contOtherSilenceProb (Function.update x n f) m =
      (1 - contExpectedTxProb f) *
        ∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l)) := by
  rw [contOtherSilenceProb_eq_mul_of_ne (Function.update x n f) hmn, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

/-- Nonnegativity of `contOtherSilenceProb` when each node plays a strategy in
`contStrategySet`. -/
theorem contOtherSilenceProb_nonneg {x : ι → ℝ → ℝ}
    (hx : ∀ l, x l ∈ contStrategySet ι l) (n : ι) :
    0 ≤ contOtherSilenceProb x n := by
  rw [contOtherSilenceProb_def]
  exact Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (contExpectedTxProb_le_one (hx l))

/-- Upper bound `contOtherSilenceProb ≤ 1` when each node plays a strategy in
`contStrategySet`. -/
theorem contOtherSilenceProb_le_one {x : ι → ℝ → ℝ}
    (hx : ∀ l, x l ∈ contStrategySet ι l) (n : ι) :
    contOtherSilenceProb x n ≤ 1 := by
  rw [contOtherSilenceProb_def]
  have h0 : ∀ l, 0 ≤ 1 - contExpectedTxProb (x l) := fun l ↦
    sub_nonneg.mpr (contExpectedTxProb_le_one (hx l))
  have h1 : ∀ l, 1 - contExpectedTxProb (x l) ≤ 1 := fun l ↦
    sub_le_self _ (contExpectedTxProb_nonneg (hx l))
  induction Finset.univ.erase n using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_nonneg : 0 ≤ ∏ l ∈ s, (1 - contExpectedTxProb (x l)) :=
      Finset.prod_nonneg fun l _ ↦ h0 l
    calc
      (1 - contExpectedTxProb (x a)) * ∏ l ∈ s, (1 - contExpectedTxProb (x l))
        ≤ 1 * ∏ l ∈ s, (1 - contExpectedTxProb (x l)) :=
          mul_le_mul_of_nonneg_right (h1 a) hprod_nonneg
      _ = ∏ l ∈ s, (1 - contExpectedTxProb (x l)) := one_mul _
      _ ≤ 1 := ih

/-- Continuous expected GoMA reward (Equation (13)):
$\mathbb{E}[R \mid \mathbf{x}] = \sum_{n \in \mathcal{N}} \left(\zeta_n \int_0^1 Q_n(p) x_n(p)\,dp -
\psi \bar{x}_n\right)$. -/
noncomputable def contExpectedReward (μ : ι → Measure ℝ) (ψ : ℝ) (x : ι → ℝ → ℝ) : ℝ :=
  ∑ n : ι,
    (contOtherSilenceProb x n * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * x n p) -
      ψ * contExpectedTxProb (x n))

/-- Definitional equation for `contExpectedReward`. -/
theorem contExpectedReward_def (μ : ι → Measure ℝ) (ψ : ℝ) (x : ι → ℝ → ℝ) :
    contExpectedReward μ ψ x =
      ∑ n : ι,
        (contOtherSilenceProb x n * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * x n p) -
          ψ * contExpectedTxProb (x n)) := by
  unfold contExpectedReward
  rfl

end ContinuousNetwork

end ContinuousModel

section ContinuousThreshold

/-- Quantile-space threshold indicator strategy $\mathbf{1}_{p \ge \theta}$: transmits with
probability `1` when `θ ≤ p` and `0` when `p < θ`. -/
noncomputable def contThresholdStrategy (θ p : ℝ) : ℝ :=
  if θ ≤ p then 1 else 0

/-- Definitional equation for `contThresholdStrategy`. -/
theorem contThresholdStrategy_def (θ p : ℝ) :
    contThresholdStrategy θ p = if θ ≤ p then 1 else 0 := by
  unfold contThresholdStrategy
  rfl

/-- Evaluation of `contThresholdStrategy` when `θ ≤ p`. -/
@[simp]
theorem contThresholdStrategy_of_le {θ p : ℝ} (hp : θ ≤ p) :
    contThresholdStrategy θ p = 1 := by
  simp [contThresholdStrategy_def, hp]

/-- Evaluation of `contThresholdStrategy` when `p < θ`. -/
@[simp]
theorem contThresholdStrategy_of_lt {θ p : ℝ} (hp : p < θ) :
    contThresholdStrategy θ p = 0 := by
  simp [contThresholdStrategy_def, not_le.mpr hp]

/-- Measurability of `contThresholdStrategy θ`. -/
theorem measurable_contThresholdStrategy (θ : ℝ) :
    Measurable (contThresholdStrategy θ) := by
  unfold contThresholdStrategy
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Every `contThresholdStrategy` belongs to `contStrategySet`. -/
theorem contThresholdStrategy_mem_contStrategySet {ι : Type*} (i : ι) (θ : ℝ) :
    contThresholdStrategy θ ∈ contStrategySet ι i := by
  rw [mem_contStrategySet_iff]
  refine ⟨measurable_contThresholdStrategy θ, fun p _ ↦ ?_⟩
  by_cases hp : θ ≤ p
  · simp [hp]
  · simp [contThresholdStrategy_def, hp]

/-- Value-space threshold indicator strategy $\mathbf{1}_{v \ge v_{\mathrm{thr}}}$: transmits
with probability `1` when `v_thr ≤ v` and `0` when `v < v_thr`. -/
noncomputable def valThresholdStrategy (v_thr v : ℝ) : ℝ :=
  if v_thr ≤ v then 1 else 0

/-- Definitional equation for `valThresholdStrategy`. -/
theorem valThresholdStrategy_def (v_thr v : ℝ) :
    valThresholdStrategy v_thr v = if v_thr ≤ v then 1 else 0 := by
  unfold valThresholdStrategy
  rfl

/-- Evaluation of `valThresholdStrategy` when `v_thr ≤ v`. -/
@[simp]
theorem valThresholdStrategy_of_le {v_thr v : ℝ} (hv : v_thr ≤ v) :
    valThresholdStrategy v_thr v = 1 := by
  simp [valThresholdStrategy_def, hv]

/-- Evaluation of `valThresholdStrategy` when `v < v_thr`. -/
@[simp]
theorem valThresholdStrategy_of_lt {v_thr v : ℝ} (hv : v < v_thr) :
    valThresholdStrategy v_thr v = 0 := by
  simp [valThresholdStrategy_def, not_le.mpr hv]

/-- Pointwise bridge between quantile-space and value-space threshold strategies on `(0, 1)`
when `cdf μ` is continuous and strictly monotone on `cdf μ ⁻¹' Ioo 0 1`. -/
theorem contThresholdStrategy_cdf_eq (μ : Measure ℝ) (hμ : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo (0 : ℝ) 1)) (v_thr : ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    contThresholdStrategy (cdf μ v_thr) p = valThresholdStrategy v_thr (μ.quantile p) := by
  have h_iff : v_thr ≤ μ.quantile p ↔ cdf μ v_thr ≤ p := by
    rw [← not_lt, ← not_lt, μ.quantile_lt_iff hμ hmono hp.1 hp.2]
  by_cases hcp : cdf μ v_thr ≤ p
  · have hvq : v_thr ≤ μ.quantile p := h_iff.mpr hcp
    simp [hcp, hvq]
  · have hvq : μ.quantile p < v_thr := not_le.mp (fun h ↦ hcp (h_iff.mp h))
    simp [not_le.mp hcp, hvq]

/-- Almost-everywhere bridge between quantile-space and value-space threshold strategies on
`(0, 1)` for any atomless probability measure `μ` on `ℝ`. -/
theorem contThresholdStrategy_cdf_ae_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (v_thr : ℝ) :
    (fun p ↦ contThresholdStrategy (cdf μ v_thr) p) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun p ↦ valThresholdStrategy v_thr (μ.quantile p) := by
  have h_null_sing : volume.restrict (Set.Ioo (0 : ℝ) 1) {cdf μ v_thr} = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton _) |> fun h ↦ by
      rwa [Measure.restrict_apply (measurableSet_singleton _)]
  have h_null_pre : volume.restrict (Set.Ioo (0 : ℝ) 1) (μ.quantile ⁻¹' {v_thr}) = 0 := by
    rw [(μ.measurePreserving_quantile).measure_preimage
      (measurableSet_singleton v_thr).nullMeasurableSet]
    exact measure_singleton v_thr
  filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr h_null_sing,
    compl_mem_ae_iff.mpr h_null_pre] with p hp hp_ne_cdf hp_ne_val
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage] at hp_ne_cdf hp_ne_val
  by_cases hcp : cdf μ v_thr ≤ p
  · have hlt : cdf μ v_thr < p := lt_of_le_of_ne hcp (Ne.symm hp_ne_cdf)
    have hvq : v_thr < μ.quantile p := by
      by_contra hle
      exact not_lt.mpr ((μ.quantile_le_iff hp.1 hp.2).mp (not_lt.mp hle)) hlt
    simp [hcp, hvq.le]
  · have hle : μ.quantile p ≤ v_thr := (μ.quantile_le_iff hp.1 hp.2).mpr (not_le.mp hcp).le
    have hvq : μ.quantile p < v_thr := lt_of_le_of_ne hle hp_ne_val
    simp [not_le.mp hcp, hvq]

/-- Expected transmission probability of `contThresholdStrategy θ` for `θ ∈ [0, 1]` equals
`1 - θ`. -/
theorem contExpectedTxProb_contThresholdStrategy {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    contExpectedTxProb (contThresholdStrategy θ) = 1 - θ := by
  rw [contExpectedTxProb_def]
  have h_null : volume.restrict (Set.Ioo (0 : ℝ) 1) {θ} = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton _) |> fun h ↦ by
      rwa [Measure.restrict_apply (measurableSet_singleton _)]
  have h_ae :
      contThresholdStrategy θ =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        ((Set.Ioi θ).indicator fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr h_null] with p _ hne
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
    by_cases hp : θ ≤ p
    · have hgt : θ < p := lt_of_le_of_ne hp (Ne.symm hne)
      simp [hp, Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
    · simp [contThresholdStrategy_def, hp,
        Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_le.mp hp).le)]
  rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have h_inter : Set.Ioi θ ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo θ 1 := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hθ0.trans_lt h1, h3⟩⟩
  rw [h_inter, setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1)]
  simp

/-- Expected transmission probability at quantile threshold `cdf μ v_thr` equals
`1 - cdf μ v_thr`. -/
theorem contExpectedTxProb_contThresholdStrategy_cdf (μ : Measure ℝ) (v_thr : ℝ) :
    contExpectedTxProb (contThresholdStrategy (cdf μ v_thr)) = 1 - cdf μ v_thr :=
  contExpectedTxProb_contThresholdStrategy (cdf_nonneg μ v_thr) (cdf_le_one μ v_thr)

/-- Inverse-transform identity connecting the quantile-space threshold reward integral
$\int_0^1 Q_n(p) \mathbf{1}_{p \ge P_n(v_{\mathrm{thr}})}\,dp$ with the value-space strict
upper-tail integral $\int_{(v_{\mathrm{thr}}, \infty)} v\,d\mu_n(v)$. -/
theorem contExpectedReward_quantile_threshold_eq_setIntegral_Ioi
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v_thr : ℝ) :
    ∫ p in Set.Ioo (0 : ℝ) 1,
      μ.quantile p * contThresholdStrategy (cdf μ v_thr) p =
    ∫ v in Set.Ioi v_thr, v ∂μ := by
  have h_null : volume.restrict (Set.Ioo (0 : ℝ) 1) {cdf μ v_thr} = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton _) |> fun h ↦ by
      rwa [Measure.restrict_apply (measurableSet_singleton _)]
  have h_ae :
      (fun p ↦ μ.quantile p * contThresholdStrategy (cdf μ v_thr) p)
        =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun p ↦ (Set.Ioi v_thr).indicator (fun v ↦ v) (μ.quantile p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr h_null] with p hp hne
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
    by_cases hcp : cdf μ v_thr ≤ p
    · have hlt : cdf μ v_thr < p := lt_of_le_of_ne hcp (Ne.symm hne)
      have hvq : v_thr < μ.quantile p := by
        by_contra hle
        exact not_lt.mpr ((μ.quantile_le_iff hp.1 hp.2).mp (not_lt.mp hle)) hlt
      simp [hcp, Set.indicator_of_mem (Set.mem_Ioi.mpr hvq)]
    · have hle : μ.quantile p ≤ v_thr := (μ.quantile_le_iff hp.1 hp.2).mpr (not_le.mp hcp).le
      simp [not_le.mp hcp, Set.indicator_of_notMem (Set.notMem_Ioi.mpr hle)]
  rw [integral_congr_ae h_ae,
    ← integral_map (f := (Set.Ioi v_thr).indicator fun x ↦ x)
      (μ.measurable_quantile).aemeasurable
      (aestronglyMeasurable_id.indicator measurableSet_Ioi),
    μ.map_quantile_volume_Ioo, integral_indicator measurableSet_Ioi]

/-- Under `[NullSingletonClass μ]`, the quantile-space threshold reward integral also equals the
closed upper-tail integral $\int_{[v_{\mathrm{thr}}, \infty)} v\,d\mu_n(v)$. -/
theorem contExpectedReward_quantile_threshold_eq_setIntegral_Ici
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (v_thr : ℝ) :
    ∫ p in Set.Ioo (0 : ℝ) 1,
      μ.quantile p * contThresholdStrategy (cdf μ v_thr) p =
    ∫ v in Set.Ici v_thr, v ∂μ := by
  rw [contExpectedReward_quantile_threshold_eq_setIntegral_Ioi]
  exact setIntegral_congr_set Ioi_ae_eq_Ici

end ContinuousThreshold

section ContinuousBestResponse

/-- Product of `μ.quantile` and a bounded measurable strategy `f ∈ contStrategySet` is
Bochner integrable on `(0, 1)` whenever `μ` has finite first moment. -/
theorem integrableOn_quantile_mul_of_mem_contStrategySet {ι : Type*} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_int : Integrable id μ)
    {i : ι} {f : ℝ → ℝ} (hf : f ∈ contStrategySet ι i) :
    IntegrableOn (fun p ↦ μ.quantile p * f p) (Set.Ioo (0 : ℝ) 1) := by
  have hq : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (μ.integrableOn_quantile_iff).mpr hμ_int
  have h_bdd : ∀ᵐ p ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ‖f p‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 p hp).1]
    exact (hf.2 p hp).2
  have hmul : Integrable (fun p ↦ f p * μ.quantile p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hq.bdd_mul hf.1.aestronglyMeasurable h_bdd
  have hcomm : (fun p ↦ f p * μ.quantile p) = fun p ↦ μ.quantile p * f p := by
    ext p
    exact mul_comm (f p) (μ.quantile p)
  rwa [hcomm] at hmul

section BestResponseTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Value-space optimal best-response threshold (Equation (16)):
$v_n^*(\mathbf{x}_{-n}) = \frac{\psi}{\zeta_n} +
\sum_{m \neq n} \frac{\int_0^1 Q_m(p) x_m(p)\,dp}{1 - \bar{x}_m}$. -/
noncomputable def contBestResponseValue (μ : ι → Measure ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) : ℝ :=
  ψ / contOtherSilenceProb x n +
    ∑ m ∈ Finset.univ.erase n,
      (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) /
        (1 - contExpectedTxProb (x m))

/-- Definitional equation for `contBestResponseValue`. -/
theorem contBestResponseValue_def (μ : ι → Measure ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) :
    contBestResponseValue μ ψ x n =
      ψ / contOtherSilenceProb x n +
        ∑ m ∈ Finset.univ.erase n,
          (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) /
            (1 - contExpectedTxProb (x m)) := by
  unfold contBestResponseValue
  rfl

/-- Quantile-space optimal best-response threshold $\theta_n^*(\mathbf{x}_{-n}) =
P_n(v_n^*(\mathbf{x}_{-n}))$ (Equation (16)). -/
noncomputable def contBestResponseQuantile (μ : ι → Measure ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) : ℝ :=
  cdf (μ n) (contBestResponseValue μ ψ x n)

/-- Definitional equation for `contBestResponseQuantile`. -/
theorem contBestResponseQuantile_def (μ : ι → Measure ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) :
    contBestResponseQuantile μ ψ x n =
      cdf (μ n) (contBestResponseValue μ ψ x n) := by
  unfold contBestResponseQuantile
  rfl

/-- Affine decomposition of `contExpectedReward μ ψ (Function.update x n f)` with respect to
node `n`'s strategy `f`: separates terms independent of `f` from a linear functional of `f`. -/
theorem contExpectedReward_update_eq (μ : ι → Measure ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) (f : ℝ → ℝ) :
    contExpectedReward μ ψ (Function.update x n f) =
      ((∑ m ∈ Finset.univ.erase n,
          (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
            ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
        ψ * ∑ m ∈ Finset.univ.erase n, contExpectedTxProb (x m)) +
      (contOtherSilenceProb x n * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * f p) -
        ((∑ m ∈ Finset.univ.erase n,
            (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
              ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) + ψ) *
          contExpectedTxProb f) := by
  rw [contExpectedReward_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  simp only [Function.update_self, contOtherSilenceProb_update_self]
  set A : ℝ := ∑ m ∈ Finset.univ.erase n,
    (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
      ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p
  have h_other :
      ∑ m ∈ Finset.univ.erase n,
        (contOtherSilenceProb (Function.update x n f) m *
            (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * Function.update x n f m p) -
          ψ * contExpectedTxProb (Function.update x n f m)) =
        (A - contExpectedTxProb f * A) -
          ψ * ∑ m ∈ Finset.univ.erase n, contExpectedTxProb (x m) := by
    have h_eq :
        ∑ m ∈ Finset.univ.erase n,
          (contOtherSilenceProb (Function.update x n f) m *
              (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * Function.update x n f m p) -
            ψ * contExpectedTxProb (Function.update x n f m)) =
          ∑ m ∈ Finset.univ.erase n,
            (((∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
                ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
              contExpectedTxProb f *
                ((∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
                  ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
              ψ * contExpectedTxProb (x m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≠ n := Finset.ne_of_mem_erase hm
      rw [contOtherSilenceProb_update_of_ne x hmn f, Function.update_of_ne hmn]
      ring
    rw [h_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h_other]
  ring

/-- Exact affine reward-difference identity in continuous quantile space:
$\mathbb{E}[R \mid f, \mathbf{x}_{-n}] - \mathbb{E}[R \mid g, \mathbf{x}_{-n}] =
\zeta_n \int_0^1 (Q_n(p) - v_n^*(\mathbf{x}_{-n}))(f(p) - g(p))\,dp$. -/
theorem contExpectedReward_update_sub_eq (μ : ι → Measure ℝ) {n : ι}
    [IsProbabilityMeasure (μ n)] (hμ_int : Integrable id (μ n)) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (hζ : contOtherSilenceProb x n ≠ 0)
    {f g : ℝ → ℝ} (hf : f ∈ contStrategySet ι n) (hg : g ∈ contStrategySet ι n) :
    contExpectedReward μ ψ (Function.update x n f) -
      contExpectedReward μ ψ (Function.update x n g) =
    contOtherSilenceProb x n *
      (∫ p in Set.Ioo (0 : ℝ) 1,
        ((μ n).quantile p - contBestResponseValue μ ψ x n) * (f p - g p)) := by
  have h_one_sub_ne : ∀ m ∈ Finset.univ.erase n, 1 - contExpectedTxProb (x m) ≠ 0 := by
    intro m hm h0
    apply hζ
    rw [contOtherSilenceProb_def]
    exact Finset.prod_eq_zero hm h0
  have h_eval : ∀ h : ℝ → ℝ,
      contExpectedReward μ ψ (Function.update x n h) =
        (contOtherSilenceProb x n * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * h p) -
          ψ * contExpectedTxProb h) +
        ∑ m ∈ Finset.univ.erase n,
          ((1 - contExpectedTxProb h) *
              (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
              (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
            ψ * contExpectedTxProb (x m)) := by
    intro h
    rw [contExpectedReward_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    simp only [Function.update_self, contOtherSilenceProb_update_self]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≠ n := Finset.ne_of_mem_erase hm
    rw [contOtherSilenceProb_update_of_ne x hmn h, Function.update_of_ne hmn]
  have h_prod_rel : ∀ m ∈ Finset.univ.erase n,
      (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
        (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) =
      contOtherSilenceProb x n *
        ((∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) /
          (1 - contExpectedTxProb (x m))) := by
    intro m hm
    have h_erase : (Finset.univ.erase m).erase n = (Finset.univ.erase n).erase m :=
      Finset.erase_right_comm
    have h_fac : contOtherSilenceProb x n =
        (1 - contExpectedTxProb (x m)) *
          ∏ l ∈ (Finset.univ.erase n).erase m, (1 - contExpectedTxProb (x l)) := by
      rw [contOtherSilenceProb_def]
      exact (Finset.mul_prod_erase (Finset.univ.erase n) _ hm).symm
    rw [h_erase, h_fac]
    field_simp [h_one_sub_ne m hm]
  rw [h_eval f, h_eval g]
  have h_diff_other :
      ∑ m ∈ Finset.univ.erase n,
        ((1 - contExpectedTxProb f) *
            (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
            (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
          ψ * contExpectedTxProb (x m)) -
      ∑ m ∈ Finset.univ.erase n,
        ((1 - contExpectedTxProb g) *
            (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
            (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
          ψ * contExpectedTxProb (x m)) =
      -(contExpectedTxProb f - contExpectedTxProb g) *
        (contOtherSilenceProb x n *
          ∑ m ∈ Finset.univ.erase n,
            (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) /
              (1 - contExpectedTxProb (x m))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have h_rel := h_prod_rel m hm
    set P := ∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))
    set J := ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p
    calc
      ((1 - contExpectedTxProb f) * P * J - ψ * contExpectedTxProb (x m)) -
          ((1 - contExpectedTxProb g) * P * J - ψ * contExpectedTxProb (x m))
        = -(contExpectedTxProb f - contExpectedTxProb g) * (P * J) := by ring
      _ = -(contExpectedTxProb f - contExpectedTxProb g) *
            (contOtherSilenceProb x n * (J / (1 - contExpectedTxProb (x m)))) := by rw [h_rel]
  have h_qf : IntegrableOn (fun p ↦ (μ n).quantile p * f p) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_quantile_mul_of_mem_contStrategySet hμ_int hf
  have h_qg : IntegrableOn (fun p ↦ (μ n).quantile p * g p) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_quantile_mul_of_mem_contStrategySet hμ_int hg
  have h_f : IntegrableOn f (Set.Ioo (0 : ℝ) 1) := integrableOn_of_mem_contStrategySet hf
  have h_g : IntegrableOn g (Set.Ioo (0 : ℝ) 1) := integrableOn_of_mem_contStrategySet hg
  have h_int_comb :
      (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * f p) -
        (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * g p) -
        contBestResponseValue μ ψ x n *
          (contExpectedTxProb f - contExpectedTxProb g) =
      ∫ p in Set.Ioo (0 : ℝ) 1,
        ((μ n).quantile p - contBestResponseValue μ ψ x n) * (f p - g p) := by
    have h_1 :
        (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * f p) -
          (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * g p) =
        ∫ p in Set.Ioo (0 : ℝ) 1, ((μ n).quantile p * f p - (μ n).quantile p * g p) :=
      (integral_sub h_qf h_qg).symm
    have h_2 :
        contBestResponseValue μ ψ x n * (contExpectedTxProb f - contExpectedTxProb g) =
        ∫ p in Set.Ioo (0 : ℝ) 1, contBestResponseValue μ ψ x n * (f p - g p) := by
      rw [contExpectedTxProb_def, contExpectedTxProb_def, ← integral_sub h_f h_g,
        ← integral_const_mul]
    have h_sub_int :
        IntegrableOn (fun p ↦ (μ n).quantile p * f p - (μ n).quantile p * g p)
          (Set.Ioo (0 : ℝ) 1) := h_qf.sub h_qg
    have h_cmul_int :
        IntegrableOn (fun p ↦ contBestResponseValue μ ψ x n * (f p - g p))
          (Set.Ioo (0 : ℝ) 1) := (h_f.sub h_g).const_mul (contBestResponseValue μ ψ x n)
    rw [h_1, h_2, ← integral_sub h_sub_int h_cmul_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ ?_
    ring
  have hψ : contOtherSilenceProb x n * (ψ / contOtherSilenceProb x n) = ψ :=
    mul_div_cancel₀ ψ hζ
  set A : ℝ := ∑ m ∈ Finset.univ.erase n,
    (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) / (1 - contExpectedTxProb (x m))
  set B : ℝ := (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * f p) -
    (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * g p)
  set D : ℝ := contExpectedTxProb f - contExpectedTxProb g
  set Z : ℝ := contOtherSilenceProb x n
  have h_rearr :
      ((Z * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * f p) - ψ * contExpectedTxProb f) +
          ∑ m ∈ Finset.univ.erase n,
            ((1 - contExpectedTxProb f) *
                (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
                (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
              ψ * contExpectedTxProb (x m))) -
        ((Z * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * g p) - ψ * contExpectedTxProb g) +
          ∑ m ∈ Finset.univ.erase n,
            ((1 - contExpectedTxProb g) *
                (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
                (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
              ψ * contExpectedTxProb (x m))) =
      Z * (B - contBestResponseValue μ ψ x n * D) := by
    have h_step :
        ((Z * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * f p) - ψ * contExpectedTxProb f) +
            ∑ m ∈ Finset.univ.erase n,
              ((1 - contExpectedTxProb f) *
                  (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
                  (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
                ψ * contExpectedTxProb (x m))) -
          ((Z * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * g p) - ψ * contExpectedTxProb g) +
            ∑ m ∈ Finset.univ.erase n,
              ((1 - contExpectedTxProb g) *
                  (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
                  (∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) -
                ψ * contExpectedTxProb (x m))) =
        (Z * B - ψ * D) + (-D * (Z * A)) := by
      have h_lin :
          (Z * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * f p) - ψ * contExpectedTxProb f) -
            (Z * (∫ p in Set.Ioo (0 : ℝ) 1, (μ n).quantile p * g p) - ψ * contExpectedTxProb g) =
          Z * B - ψ * D := by
        dsimp only [B, D]
        ring
      linarith [h_diff_other, h_lin]
    rw [h_step, contBestResponseValue_def]
    change (Z * B - ψ * D) + (-D * (Z * A)) = Z * (B - (ψ / Z + A) * D)
    calc
      (Z * B - ψ * D) + (-D * (Z * A)) = Z * B - (Z * (ψ / Z)) * D - D * (Z * A) := by
        rw [hψ]
        ring
      _ = Z * (B - (ψ / Z + A) * D) := by ring
  rw [h_rearr, h_int_comb]

/-- **Theorem 3** (`th:cont_best_response_threshold`): for any probability laws `μ` with finite
first moments, strategy profile `x`, and node `n` with `0 < contOtherSilenceProb x n`, the
quantile threshold policy `contThresholdStrategy (contBestResponseQuantile μ ψ x n)` is a
constrained best response in `contStrategySet ι n`. -/
theorem isBestResponseOn_contThresholdStrategy (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ_int : ∀ m, Integrable id (μ m))
    (ψ : ℝ) (x : ι → ℝ → ℝ) (n : ι) (hζ : 0 < contOtherSilenceProb x n) :
    GameTheory.IsBestResponseOn (contStrategySet ι)
      (fun _ y ↦ contExpectedReward μ ψ y) n x
      (contThresholdStrategy (contBestResponseQuantile μ ψ x n)) := by
  set v_star := contBestResponseValue μ ψ x n
  set θ_star := contBestResponseQuantile μ ψ x n
  refine ⟨contThresholdStrategy_mem_contStrategySet n θ_star, fun g hg ↦ ?_⟩
  have hg' := hg
  rw [mem_contStrategySet_iff] at hg'
  dsimp only
  rw [← sub_nonneg, contExpectedReward_update_sub_eq μ (hμ_int n) ψ x hζ.ne'
    (contThresholdStrategy_mem_contStrategySet n θ_star) hg]
  refine mul_nonneg hζ.le (integral_nonneg_of_ae ?_)
  have h_null : volume.restrict (Set.Ioo (0 : ℝ) 1) {θ_star} = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton _) |> fun h ↦ by
      rwa [Measure.restrict_apply (measurableSet_singleton _)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr h_null] with p hp hne
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
  have hθ_def : θ_star = cdf (μ n) v_star := contBestResponseQuantile_def μ ψ x n
  rcases lt_trichotomy p θ_star with hlt | rfl | hgt
  · have hlt' : p < cdf (μ n) v_star := hθ_def ▸ hlt
    have hq_le : (μ n).quantile p ≤ v_star :=
      (μ n).quantile_le_iff hp.1 hp.2 |>.mpr hlt'.le
    rw [contThresholdStrategy_of_lt hlt, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq_le) (neg_nonpos.mpr (hg'.2 p hp).1)
  · exact absurd rfl hne
  · have hgt' : cdf (μ n) v_star < p := hθ_def ▸ hgt
    have hq_gt : v_star < (μ n).quantile p :=
      ((μ n).lt_quantile_iff hp.1 hp.2).mpr hgt'
    rw [contThresholdStrategy_of_le hgt.le]
    exact mul_nonneg (sub_nonneg.mpr hq_gt.le) (sub_nonneg.mpr (hg'.2 p hp).2)

/-- Nonnegativity of `μ.quantile` on `(0, 1)` when `μ` is a probability measure supported on
`[0, ∞)`. -/
private lemma quantile_nonneg_of_measure_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ μ.quantile p := by
  by_contra hlt
  push Not at hlt
  have hzero : μ (Set.Iic (μ.quantile p)) = 0 :=
    measure_mono_null (Set.Iic_subset_Iio.mpr hlt) hμ
  have hcdf : cdf μ (μ.quantile p) = 0 := by
    rw [cdf_eq_real, Measure.real, hzero, ENNReal.toReal_zero]
  have hp_le : p ≤ cdf μ (μ.quantile p) := μ.le_cdf_quantile hp.2
  linarith [hp.1, hcdf, hp_le]

/-- Nonnegativity of the cross-node interference coefficient `A` when every node's distribution
is supported on `[0, ∞)` and every node plays a feasible strategy in `contStrategySet`. -/
private lemma contInterferenceCoeff_nonneg {μ : ι → Measure ℝ}
    [∀ m, IsProbabilityMeasure (μ m)] (hμ_int : ∀ m, Integrable id (μ m))
    (hμ_nonneg : ∀ m, μ m (Set.Iio 0) = 0)
    {x : ι → ℝ → ℝ} (hx : ∀ l, x l ∈ contStrategySet ι l) (n : ι) :
    0 ≤ ∑ m ∈ Finset.univ.erase n,
      (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
        ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p := by
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (contExpectedTxProb_le_one (hx l))
  · have hmono :
        ∫ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ) ≤
          ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p := by
      refine setIntegral_mono_on integrableOn_zero
        (integrableOn_quantile_mul_of_mem_contStrategySet (hμ_int m) (hx m))
        measurableSet_Ioo fun p hp ↦ mul_nonneg ?_ ?_
      · exact quantile_nonneg_of_measure_Iio_zero (hμ_nonneg m) hp
      · exact ((mem_contStrategySet_iff.mp (hx m)).2 p hp).1
    simpa only [integral_zero] using hmono

/-- In the degenerate case `contOtherSilenceProb x n = 0`, if the marginal transmission cost
`A + ψ` is nonnegative, `contThresholdStrategy 1` is a constrained best response for node `n`. -/
private lemma isBestResponseOn_contThresholdStrategy_one_of_zero_of_nonneg (μ : ι → Measure ℝ)
    (ψ : ℝ) (x : ι → ℝ → ℝ) (n : ι) (hζ : contOtherSilenceProb x n = 0)
    (hAψ : 0 ≤ (∑ m ∈ Finset.univ.erase n,
        (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
          ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) + ψ) :
    GameTheory.IsBestResponseOn (contStrategySet ι)
      (fun _ y ↦ contExpectedReward μ ψ y) n x (contThresholdStrategy 1) := by
  refine ⟨contThresholdStrategy_mem_contStrategySet n 1, fun g hg ↦ ?_⟩
  dsimp only
  rw [contExpectedReward_update_eq, contExpectedReward_update_eq, hζ]
  have h1 : contExpectedTxProb (contThresholdStrategy 1) = 0 := by
    rw [contExpectedTxProb_contThresholdStrategy zero_le_one le_rfl, sub_self]
  have hg0 : 0 ≤ contExpectedTxProb g := contExpectedTxProb_nonneg hg
  have hprod :
      0 ≤ ((∑ m ∈ Finset.univ.erase n,
          (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
            ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p) + ψ) *
        contExpectedTxProb g :=
    mul_nonneg hAψ hg0
  rw [h1]
  simp only [zero_mul, zero_sub, mul_zero, sub_zero]
  linarith

/-- Degenerate $\zeta_n = 0$ case: when all other nodes already block the channel
(`contOtherSilenceProb x n = 0`), every VoI law is supported on $[0, \infty)$, $0 \le \psi$, and
all strategies lie in `contStrategySet`, `contThresholdStrategy 1` is a constrained best response
for node `n`. -/
theorem isBestResponseOn_contThresholdStrategy_one_of_zero (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ_int : ∀ m, Integrable id (μ m))
    (hμ_nonneg : ∀ m, μ m (Set.Iio 0) = 0) (ψ : ℝ) (hψ : 0 ≤ ψ)
    (x : ι → ℝ → ℝ) (hx : ∀ l, x l ∈ contStrategySet ι l) (n : ι)
    (hζ : contOtherSilenceProb x n = 0) :
    GameTheory.IsBestResponseOn (contStrategySet ι)
      (fun _ y ↦ contExpectedReward μ ψ y) n x (contThresholdStrategy 1) := by
  have hA : 0 ≤ ∑ m ∈ Finset.univ.erase n,
      (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
        ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p :=
    contInterferenceCoeff_nonneg hμ_int hμ_nonneg hx n
  exact isBestResponseOn_contThresholdStrategy_one_of_zero_of_nonneg μ ψ x n hζ (add_nonneg hA hψ)

/-- Unconditional existence of a constrained best-response quantile threshold $\theta \in [0, 1]$
for node `n` against any feasible profile `x ∈ Set.pi Set.univ (contStrategySet ι)`. -/
theorem exists_contThresholdStrategy_isBestResponseOn (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ_int : ∀ m, Integrable id (μ m))
    (ψ : ℝ) {x : ι → ℝ → ℝ} (hx : x ∈ Set.pi Set.univ (contStrategySet ι)) (n : ι) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      GameTheory.IsBestResponseOn (contStrategySet ι)
        (fun _ y ↦ contExpectedReward μ ψ y) n x (contThresholdStrategy θ) := by
  have hx' : ∀ l, x l ∈ contStrategySet ι l := fun l ↦ hx l trivial
  rcases lt_or_eq_of_le (contOtherSilenceProb_nonneg hx' n) with hζ_pos | hζ_zero
  · refine ⟨contBestResponseQuantile μ ψ x n, ?_,
        isBestResponseOn_contThresholdStrategy μ hμ_int ψ x n hζ_pos⟩
    rw [contBestResponseQuantile_def]
    exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  · set A : ℝ := ∑ m ∈ Finset.univ.erase n,
      (∏ l ∈ (Finset.univ.erase m).erase n, (1 - contExpectedTxProb (x l))) *
        ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * x m p
    by_cases hAψ : 0 ≤ A + ψ
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩,
        isBestResponseOn_contThresholdStrategy_one_of_zero_of_nonneg μ ψ x n hζ_zero.symm hAψ⟩
    · push Not at hAψ
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, contThresholdStrategy_mem_contStrategySet n 0,
        fun g hg ↦ ?_⟩
      dsimp only
      rw [contExpectedReward_update_eq, contExpectedReward_update_eq, ← hζ_zero]
      have h0 : contExpectedTxProb (contThresholdStrategy 0) = 1 := by
        rw [contExpectedTxProb_contThresholdStrategy le_rfl zero_le_one, sub_zero]
      have hg1 : contExpectedTxProb g ≤ 1 := contExpectedTxProb_le_one hg
      have hnonneg : 0 ≤ -(A + ψ) := by linarith
      have hmul : -(A + ψ) * contExpectedTxProb g ≤ -(A + ψ) * 1 :=
        mul_le_mul_of_nonneg_left hg1 hnonneg
      rw [h0]
      simp only [zero_mul, zero_sub, mul_one]
      linarith

/-- Sequential player-by-player best-response replacement over `Finset.univ`: every feasible
continuous strategy profile `x ∈ Set.pi Set.univ (contStrategySet ι)` is dominated in expected
reward by a threshold profile `fun n ↦ contThresholdStrategy (θ n)` with `θ n ∈ [0, 1]`. -/
theorem exists_contThresholdProfile_ge_contExpectedReward (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ_int : ∀ m, Integrable id (μ m))
    (ψ : ℝ) {x : ι → ℝ → ℝ} (hx : x ∈ Set.pi Set.univ (contStrategySet ι)) :
    ∃ θ ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1),
      contExpectedReward μ ψ x ≤
        contExpectedReward μ ψ (fun n ↦ contThresholdStrategy (θ n)) := by
  have hstep : ∀ s : Finset ι,
      ∃ (y : ι → ℝ → ℝ) (θ : ι → ℝ),
        y ∈ Set.pi Set.univ (contStrategySet ι) ∧
        (∀ i ∈ s, θ i ∈ Set.Icc (0 : ℝ) 1 ∧ y i = contThresholdStrategy (θ i)) ∧
        contExpectedReward μ ψ x ≤ contExpectedReward μ ψ y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨x, fun _ ↦ 0, hx, fun _ hi ↦ absurd hi (Finset.notMem_empty _), le_rfl⟩
    | @insert n s hn ih =>
      obtain ⟨y, θ, hy_mem, hy_eq, hy_le⟩ := ih
      obtain ⟨θn, hθn_mem, hbr⟩ :=
        exists_contThresholdStrategy_isBestResponseOn μ hμ_int ψ hy_mem n
      refine ⟨Function.update y n (contThresholdStrategy θn),
        Function.update θ n θn, ?_, ?_, ?_⟩
      · intro i _
        by_cases hin : i = n
        · subst hin
          simpa only [Function.update_self] using contThresholdStrategy_mem_contStrategySet i θn
        · simpa only [Function.update_of_ne hin] using hy_mem i trivial
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp only [Function.update_self]
          exact ⟨hθn_mem, trivial⟩
        · have hin : i ≠ n := fun h ↦ hn (h ▸ his)
          simp only [Function.update_of_ne hin]
          exact hy_eq i his
      · have hle_upd :
            contExpectedReward μ ψ y ≤
              contExpectedReward μ ψ (Function.update y n (contThresholdStrategy θn)) := by
          have h := hbr.le (hy_mem n trivial)
          simpa only [Function.update_eq_self] using h
        exact hy_le.trans hle_upd
  obtain ⟨y, θ, _, hy_eq, hy_le⟩ := hstep Finset.univ
  have hy_prof : y = fun n ↦ contThresholdStrategy (θ n) := by
    funext i
    exact (hy_eq i (Finset.mem_univ i)).2
  refine ⟨θ, fun i _ ↦ (hy_eq i (Finset.mem_univ i)).1, ?_⟩
  rwa [← hy_prof]

/-- **Continuous Corollary 2.1** (global maximality): if
`θ_star ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1)` maximizes the threshold-restricted
continuous expected reward over `[0, 1]^ι`, then `fun n ↦ contThresholdStrategy (θ_star n)`
globally maximizes `contExpectedReward μ ψ` over `Set.pi Set.univ (contStrategySet ι)`. -/
theorem isMaxOn_contExpectedReward_of_isMaxOn_threshold (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ_int : ∀ m, Integrable id (μ m))
    (ψ : ℝ) {θ_star : ι → ℝ}
    (_hθ_mem : θ_star ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1))
    (hmax : IsMaxOn (fun θ ↦ contExpectedReward μ ψ (fun n ↦ contThresholdStrategy (θ n)))
      (Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1)) θ_star) :
    IsMaxOn (contExpectedReward μ ψ) (Set.pi Set.univ (contStrategySet ι))
      (fun n ↦ contThresholdStrategy (θ_star n)) := by
  intro x hx
  obtain ⟨θ, hθ, hle⟩ := exists_contThresholdProfile_ge_contExpectedReward μ hμ_int ψ hx
  exact hle.trans (hmax hθ)

/-- **Continuous Corollary 2.1** (Nash equilibrium): if
`θ_star ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1)` maximizes the threshold-restricted
continuous expected reward over `[0, 1]^ι`, then `fun n ↦ contThresholdStrategy (θ_star n)` is a
constrained pure-strategy Nash equilibrium on `contStrategySet ι`. -/
theorem isNashEquilibriumOn_of_isMaxOn_contThreshold (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ_int : ∀ m, Integrable id (μ m))
    (ψ : ℝ) {θ_star : ι → ℝ}
    (hθ_mem : θ_star ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1))
    (hmax : IsMaxOn (fun θ ↦ contExpectedReward μ ψ (fun n ↦ contThresholdStrategy (θ n)))
      (Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1)) θ_star) :
    GameTheory.IsNashEquilibriumOn (contStrategySet ι)
      (fun _ y ↦ contExpectedReward μ ψ y) (fun n ↦ contThresholdStrategy (θ_star n)) := by
  have hglobal :=
    isMaxOn_contExpectedReward_of_isMaxOn_threshold μ hμ_int ψ hθ_mem hmax
  refine ⟨fun i ↦ contThresholdStrategy_mem_contStrategySet i (θ_star i), fun i f hf ↦ ?_⟩
  refine isMaxOn_iff.mp hglobal (Function.update (fun n ↦ contThresholdStrategy (θ_star n)) i f)
    fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simpa only [Function.update_self] using hf
  · simp only [Function.update_of_ne hji]
    exact contThresholdStrategy_mem_contStrategySet j (θ_star j)

/-- Specialization of the continuous best-response quantile threshold (Equation (17)) when all
other nodes apply quantile threshold strategies `θ m ∈ (0, 1]`. -/
theorem contBestResponseQuantile_threshold_eq (μ : ι → Measure ℝ) (ψ : ℝ)
    (θ : ι → ℝ) {n : ι} (hθ : ∀ m ∈ Finset.univ.erase n, θ m ∈ Set.Ioc (0 : ℝ) 1) :
    contBestResponseQuantile μ ψ (fun m ↦ contThresholdStrategy (θ m)) n =
      cdf (μ n)
        (ψ / (∏ m ∈ Finset.univ.erase n, θ m) +
          ∑ m ∈ Finset.univ.erase n, (∫ p in Set.Ioo (θ m) 1, (μ m).quantile p) / θ m) := by
  rw [contBestResponseQuantile_def, contBestResponseValue_def]
  have h_sil_m : ∀ m ∈ Finset.univ.erase n,
      1 - contExpectedTxProb (contThresholdStrategy (θ m)) = θ m := by
    intro m hm
    rw [contExpectedTxProb_contThresholdStrategy (hθ m hm).1.le (hθ m hm).2]
    ring
  have h_zeta :
      contOtherSilenceProb (fun m ↦ contThresholdStrategy (θ m)) n =
        ∏ m ∈ Finset.univ.erase n, θ m := by
    rw [contOtherSilenceProb_def]
    exact Finset.prod_congr rfl fun m hm ↦ h_sil_m m hm
  have h_int_m : ∀ m ∈ Finset.univ.erase n,
      ∫ p in Set.Ioo (0 : ℝ) 1, (μ m).quantile p * contThresholdStrategy (θ m) p =
        ∫ p in Set.Ioo (θ m) 1, (μ m).quantile p := by
    intro m hm
    have h_eq :
        Set.EqOn (fun p ↦ (μ m).quantile p * contThresholdStrategy (θ m) p)
          ((Set.Ici (θ m)).indicator (μ m).quantile) (Set.Ioo (0 : ℝ) 1) := by
      intro p _
      by_cases hp : θ m ≤ p
      · simp [hp, Set.indicator_of_mem]
      · simp [contThresholdStrategy_def, hp, Set.indicator_of_notMem]
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq,
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have h_inter : Set.Ici (θ m) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ico (θ m) 1 := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_Ico]
      constructor
      · rintro ⟨h1, _, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, (hθ m hm).1.trans_le h1, h3⟩
    rw [h_inter]
    exact setIntegral_congr_set Ioo_ae_eq_Ico.symm
  congr 1
  rw [h_zeta]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [h_sil_m m hm, h_int_m m hm]

end BestResponseTheorems

/-- Concrete 2-node discrepancy witness between the literal Equation (15) formula (which uses
node `n`'s own quantile `Q_n` inside the sum over `m ≠ n`) and the true optimal best-response
threshold Equation (16) (`contBestResponseQuantile`): even with `ψ = 0`, Equation (15) produces
a threshold strategy that fails `GameTheory.IsBestResponseOn`. -/
theorem exists_eq15_typo_mismatch :
    ∃ (μ : Fin 2 → Measure ℝ) (x : Fin 2 → ℝ → ℝ),
      (∀ m, IsProbabilityMeasure (μ m)) ∧
      (∀ m, Integrable id (μ m)) ∧
      0 < contOtherSilenceProb x 0 ∧
      let eq15_val : ℝ :=
        ∑ m ∈ Finset.univ.erase (0 : Fin 2),
          (∫ p in Set.Ioo (0 : ℝ) 1, (μ 0).quantile p * x m p) /
            (1 - contExpectedTxProb (x m))
      let eq15_quantile : ℝ := cdf (μ 0) eq15_val
      eq15_quantile ≠ contBestResponseQuantile μ 0 x 0 ∧
      ¬ GameTheory.IsBestResponseOn (contStrategySet (Fin 2))
          (fun _ y ↦ contExpectedReward μ 0 y) 0 x
          (contThresholdStrategy eq15_quantile) := by
  let μ : Fin 2 → Measure ℝ := fun i ↦ if i = 0 then Measure.dirac 2 else Measure.dirac 1
  let x : Fin 2 → ℝ → ℝ := fun _ ↦ contThresholdStrategy (1 / 2)
  have hprob : ∀ m, IsProbabilityMeasure (μ m) := by
    intro m
    fin_cases m <;> dsimp [μ] <;> infer_instance
  have hint : ∀ m, Integrable id (μ m) := by
    intro m
    fin_cases m <;> dsimp [μ] <;> exact integrable_dirac (by norm_num)
  have h_tx : contExpectedTxProb (contThresholdStrategy (1 / 2)) = 1 / 2 := by
    rw [contExpectedTxProb_contThresholdStrategy (by norm_num) (by norm_num)]
    norm_num
  have h_erase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h_zeta : contOtherSilenceProb x 0 = 1 / 2 := by
    rw [contOtherSilenceProb_def, h_erase, Finset.prod_singleton]
    dsimp [x]
    rw [h_tx]
    norm_num
  have h_dirac_cdf_one : ∀ (c y : ℝ), c ≤ y → cdf (Measure.dirac c) y = 1 := fun c y hcy ↦
    (Measure.dirac c).cdf_eq_one_of_ae_le ((ae_dirac_iff measurableSet_Iic).mpr hcy)
  have h_dirac_cdf_zero : ∀ (c y : ℝ), y < c → cdf (Measure.dirac c) y = 0 := fun c y hyc ↦
    (Measure.dirac c).cdf_eq_zero_of_ae_lt ((ae_dirac_iff measurableSet_Ioi).mpr hyc)
  have h_dirac_quantile : ∀ (c p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
      (Measure.dirac c).quantile p = c := by
    intro c p hp
    apply le_antisymm
    · exact ((Measure.dirac c).quantile_le_iff hp.1 hp.2).mpr
        (hp.2.le.trans_eq (h_dirac_cdf_one c c le_rfl).symm)
    · by_contra hlt
      have hlt' : (Measure.dirac c).quantile p < c := not_le.mp hlt
      have hle_q : p ≤ cdf (Measure.dirac c) ((Measure.dirac c).quantile p) :=
        ((Measure.dirac c).quantile_le_iff hp.1 hp.2).mp le_rfl
      rw [h_dirac_cdf_zero c _ hlt'] at hle_q
      linarith [hp.1]
  have h_q0 : ∀ p ∈ Set.Ioo (0 : ℝ) 1, (μ 0).quantile p = 2 := by
    intro p hp
    dsimp [μ]
    exact h_dirac_quantile 2 p hp
  have h_q1 : ∀ p ∈ Set.Ioo (0 : ℝ) 1, (μ 1).quantile p = 1 := by
    intro p hp
    dsimp [μ]
    exact h_dirac_quantile 1 p hp
  have h_int_q0 :
      ∫ p in Set.Ioo (0 : ℝ) 1, (μ 0).quantile p * x 1 p = 1 := by
    have h_eq :
        Set.EqOn (fun p ↦ (μ 0).quantile p * x 1 p)
          (fun p ↦ 2 * contThresholdStrategy (1 / 2) p) (Set.Ioo (0 : ℝ) 1) := by
      intro p hp
      dsimp [x]
      rw [h_q0 p hp]
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq, integral_const_mul,
      ← contExpectedTxProb_def, h_tx]
    norm_num
  have h_int_q1 :
      ∫ p in Set.Ioo (0 : ℝ) 1, (μ 1).quantile p * x 1 p = 1 / 2 := by
    have h_eq :
        Set.EqOn (fun p ↦ (μ 1).quantile p * x 1 p)
          (contThresholdStrategy (1 / 2)) (Set.Ioo (0 : ℝ) 1) := by
      intro p hp
      dsimp [x]
      rw [h_q1 p hp, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq, ← contExpectedTxProb_def, h_tx]
  have h_eq15_val :
      ∑ m ∈ Finset.univ.erase (0 : Fin 2),
        (∫ p in Set.Ioo (0 : ℝ) 1, (μ 0).quantile p * x m p) /
          (1 - contExpectedTxProb (x m)) = 2 := by
    rw [h_erase, Finset.sum_singleton, h_int_q0]
    dsimp [x]
    rw [h_tx]
    norm_num
  have h_true_val : contBestResponseValue μ 0 x 0 = 1 := by
    rw [contBestResponseValue_def, h_erase, Finset.sum_singleton, h_int_q1]
    dsimp [x]
    rw [h_tx]
    norm_num
  have h_eq15_q : cdf (μ 0) 2 = 1 := h_dirac_cdf_one 2 2 le_rfl
  have h_true_q : contBestResponseQuantile μ 0 x 0 = 0 := by
    rw [contBestResponseQuantile_def, h_true_val]
    exact h_dirac_cdf_zero 2 1 (by norm_num)
  refine ⟨μ, x, hprob, hint, by linarith, ?_, ?_⟩
  · show cdf (μ 0) (∑ m ∈ Finset.univ.erase (0 : Fin 2),
        (∫ p in Set.Ioo (0 : ℝ) 1, (μ 0).quantile p * x m p) /
          (1 - contExpectedTxProb (x m))) ≠ contBestResponseQuantile μ 0 x 0
    rw [h_eq15_val, h_eq15_q, h_true_q]
    norm_num
  · show ¬ GameTheory.IsBestResponseOn (contStrategySet (Fin 2))
        (fun _ y ↦ contExpectedReward μ 0 y) 0 x
        (contThresholdStrategy (cdf (μ 0) (∑ m ∈ Finset.univ.erase (0 : Fin 2),
          (∫ p in Set.Ioo (0 : ℝ) 1, (μ 0).quantile p * x m p) /
            (1 - contExpectedTxProb (x m)))))
    rw [h_eq15_val, h_eq15_q]
    intro hbr
    have hle := hbr.2 (contThresholdStrategy 0) (contThresholdStrategy_mem_contStrategySet 0 0)
    dsimp only at hle
    have hsub := contExpectedReward_update_sub_eq μ (hint 0) 0 x (by linarith)
      (contThresholdStrategy_mem_contStrategySet 0 0)
      (contThresholdStrategy_mem_contStrategySet 0 1)
    have h_int_pos :
        ∫ p in Set.Ioo (0 : ℝ) 1,
          ((μ 0).quantile p - contBestResponseValue μ 0 x 0) *
            (contThresholdStrategy 0 p - contThresholdStrategy 1 p) = 1 := by
      have h_eq :
          Set.EqOn
            (fun p ↦ ((μ 0).quantile p - contBestResponseValue μ 0 x 0) *
              (contThresholdStrategy 0 p - contThresholdStrategy 1 p))
            (fun _ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
        intro p hp
        dsimp only
        rw [h_q0 p hp, h_true_val, contThresholdStrategy_of_le hp.1.le,
          contThresholdStrategy_of_lt hp.2]
        norm_num
      rw [setIntegral_congr_fun measurableSet_Ioo h_eq, setIntegral_const]
      simp
    rw [h_zeta, h_int_pos] at hsub
    linarith [hle, hsub]

end ContinuousBestResponse

end Papers.arxiv_2508_19141
