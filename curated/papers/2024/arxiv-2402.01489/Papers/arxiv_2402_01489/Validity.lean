module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Lin, Erick Delage, and Timothy C. Y. Chan, "Conformal Inverse Optimization",
arXiv:2402.01489 (NeurIPS 2024 preprint), https://arxiv.org/abs/2402.01489.
Original paper copyright (c) 2024 Bo Lin, Erick Delage, and Timothy C. Y. Chan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2402_01489.Calibration

import PaperLib.Probability.EmpiricalProcess.Generalization
import PaperLib.Probability.EmpiricalProcess.Shattering
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Finite-Sample Conservative Validity and Asymptotic Exactness

This module formalizes finite-sample conservative validity (`ineq:conserv_valid`) and the
high-probability asymptotic exactness bound (`ineq:asy_exact_valid`) for the conformal inverse
optimization calibration uncertainty set.

## Main declarations

* `Papers.arxiv_2402_01489.ForwardProblem.conservative_validity`,
  `ForwardProblem.conservative_validity_calibAngle`,
  `ForwardProblem.conservative_validity_of_opt`, and
  `ForwardProblem.conservative_validity_exists_opt`: exchangeability-based finite-sample
  conservative validity $\mathbb{P}(\Theta^{\mathrm{OPT}}(\hat{x}, u) \cap
  \mathcal{C}(\bar{\theta}, \alpha_\gamma) \neq \emptyset) \ge \gamma$ for all
  $\gamma \in [0, N / (N + 1)]$.
* `Papers.arxiv_2402_01489.ForwardProblem.asymptotic_exact_validity`,
  `ForwardProblem.asymptotic_exact_validity_calibAngle`,
  `ForwardProblem.asymptotic_exact_validity_of_opt`, and
  `ForwardProblem.asymptotic_exact_validity_exists_opt`: high-probability coverage concentration
  under atomless conformity scores (`NullSingletonClass`) for $N \ge 1$ and
  $\gamma \in [0, N / (N + 1)]$.
* `Papers.arxiv_2402_01489.exists_counterexample_asy_exact_validity_atom`,
  `exists_counterexample_calib_infeasible_gt`, and
  `not_asymptotic_exact_validity_exists_opt_at_one`: formal counterexample showing why the
  asymptotic exactness bound requires atomlessness of the conformity score law, and why
  calibration is infeasible when $\gamma > N / (N + 1)$.
* `Papers.arxiv_2402_01489.diskProblem`, `diskThetaBar`, `diskAngleMeasure`, and
  `exists_validity_nonvacuity_witness`: non-vacuous 2-dimensional unit-disk forward optimization
  model satisfying all assumptions of both validity guarantees with an atomless conformity score
  distribution.

## Source correspondence

Formalizes `paper.tex` (`arXiv:2402.01489`):

* Section 3.2 (`subsec:prop`): Theorem 2 (`thm:valid`, `ineq:conserv_valid`,
  `ineq:asy_exact_valid`).
* Appendix B.5 (lines 1216–1403): proof of Theorem `thm:valid`.

## Formalization Notes

* Documented in `README.md#formalization-notes` (Theorem 2 / `thm:valid` and Appendix B.5):
  (1) `ineq:asy_exact_valid` is stated for all $\gamma \in [0, 1]$, even though $\mathbf{CP}$ is
  infeasible when $\gamma > N_{\mathrm{val}} / (N_{\mathrm{val}} + 1)$ (`not_calibFeasible_of_gt`,
  `exists_counterexample_calib_infeasible_gt`); (2) Appendix B.5 assumes equality between the
  empirical coverage of $\mathcal{C}(\bar{\theta}, \alpha_\gamma)$ and
  $\lceil \gamma (N_{\mathrm{val}} + 1) \rceil / N_{\mathrm{val}}$ and omits atomlessness of the
  conformity score distribution, which fails in the presence of ties
  (`exists_counterexample_asy_exact_validity_atom` on `counterexampleProblem` at $N = 2048$,
  $\gamma = 1 / 2$); (3) Appendix B.5 applies $\{0, 1\}$-valued indicators inside $\{-1, 1\}$
  Massart/Rademacher bounds and omits the cross-term when combining square roots, though centering
  $g_r = \mathbf{1}_{[r, \infty)} - 1 / 2 \in \{-1 / 2, 1 / 2\}$ yields the valid constant
  $\sqrt{(8 \log(N_{\mathrm{val}} + 1) + 2 \log N_{\mathrm{val}}) / N_{\mathrm{val}}} +
  2 / N_{\mathrm{val}}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2402_01489

/-! ### Finite-Sample Conservative Validity -/

section ConservativeValidity

private lemma sum_indicator_ge_of_card_ge {ι : Type*} [Fintype ι]
    (s : ι → Set (ι → ℝ)) {a : ι → ℝ} {τ : ℕ}
    (hs : ∀ j, s j = {x : ι → ℝ | ProbabilityTheory.descOrderStat x τ ≤ x j})
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card ι) :
    (τ : ℝ) ≤ ∑ j : ι, (s j).indicator (1 : (ι → ℝ) → ℝ) a := by
  classical
  have hind :
      ∀ j : ι,
        (s j).indicator (1 : (ι → ℝ) → ℝ) a =
          if ProbabilityTheory.descOrderStat a τ ≤ a j then (1 : ℝ) else 0 := by
    intro j
    rw [hs j]
    by_cases h : ProbabilityTheory.descOrderStat a τ ≤ a j <;> simp [h]
  simp_rw [hind, Finset.sum_boole]
  have hfilter :
      (Finset.univ.filter fun j : ι ↦ ProbabilityTheory.descOrderStat a τ ≤ a j).card =
        Set.ncard {j : ι | ProbabilityTheory.descOrderStat a τ ≤ a j} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext j
    simp
  rw [hfilter]
  exact_mod_cast ProbabilityTheory.card_ge_descOrderStat_ge a hτ1 hτn

/-- Finite-sample conservative validity for `P.calibAngle` on `0 < γ ≤ N / (N + 1)`: under i.i.d.
draws from `μ`, the joint probability over the `N` validation samples and one fresh test sample that
`P.invFeasSet` intersects `sphericalCap θBar α_γ` is at least `γ`. -/
theorem ForwardProblem.conservative_validity_calibAngle {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {xHat : Ω → X} {u : Ω → U}
    (hne : ∀ ω, (P.invFeasSet (xHat ω) (u ω)).Nonempty)
    (hc_meas : Measurable (fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    {N : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ (N : ℝ) / ((N : ℝ) + 1)) :
    γ ≤ (Measure.pi fun _ : Fin (N + 1) ↦ μ).real
      {ω : Fin (N + 1) → Ω |
        (P.invFeasSet (xHat (ω (Fin.last N))) (u (ω (Fin.last N))) ∩
          sphericalCap θBar (P.calibAngle θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
            (fun k : Fin N ↦ u (ω k.castSucc)) γ)).Nonempty} := by
  let c : Ω → ℝ := fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)
  let τ : ℕ := Nat.ceil (γ * ((N : ℝ) + 1))
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    norm_num at hγ1
    linarith
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hτ1 : 1 ≤ τ := Nat.ceil_pos.mpr (mul_pos hγ0 hden)
  have hτN : τ ≤ N := Nat.ceil_le.mpr <|
    (mul_le_mul_of_nonneg_right hγ1 hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')
  have hτNP1 : τ ≤ Fintype.card (Fin (N + 1)) := by
    simpa using Nat.le_succ_of_le hτN
  let μNP1 : Measure (Fin (N + 1) → Ω) := Measure.pi (fun _ : Fin (N + 1) ↦ μ)
  let F : Fin (N + 1) → Set (Fin (N + 1) → Ω) :=
    fun j ↦ {ω | ProbabilityTheory.descOrderStat (fun i ↦ c (ω i)) τ ≤ c (ω j)}
  have hF_meas : ∀ j, MeasurableSet (F j) := by
    intro j
    have hcomp : Measurable (fun ω : Fin (N + 1) → Ω ↦ fun i : Fin (N + 1) ↦ c (ω i)) :=
      measurable_pi_iff.mpr fun i ↦ hc_meas.comp (measurable_pi_apply i)
    exact measurableSet_le
      ((ProbabilityTheory.measurable_descOrderStat hτ1 hτNP1).comp hcomp)
      (hc_meas.comp (measurable_pi_apply j))
  have hE_eq :
      {ω : Fin (N + 1) → Ω |
        (P.invFeasSet (xHat (ω (Fin.last N))) (u (ω (Fin.last N))) ∩
          sphericalCap θBar (P.calibAngle θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
            (fun k : Fin N ↦ u (ω k.castSucc)) γ)).Nonempty} = F (Fin.last N) := by
    ext ω
    simp only [F, Set.mem_ofPred_eq]
    rw [P.inter_sphericalCap_nonempty_iff_cos_le_conformityScore (hne (ω (Fin.last N))),
      P.cos_calibAngle hθBar (fun k : Fin N ↦ hne (ω k.castSucc)) hγ0
        (by rw [Fintype.card_fin]; exact hγ1), Fintype.card_fin]
    exact ProbabilityTheory.descOrderStat_castSucc_le_iff hτ1 hτN (fun i ↦ c (ω i))
  have hF_swap : ∀ j : Fin (N + 1), μNP1 (F j) = μNP1 (F (Fin.last N)) := by
    intro j
    let e : Fin (N + 1) ≃ Fin (N + 1) := Equiv.swap j (Fin.last N)
    let me := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) ↦ Ω) e
    have hmp : MeasurePreserving me μNP1 μNP1 :=
      measurePreserving_piCongrLeft (fun _ : Fin (N + 1) ↦ μ) e
    have hpre : me ⁻¹' F (Fin.last N) = F j := by
      ext ω
      have hdesc :
          ProbabilityTheory.descOrderStat (fun i ↦ c (me ω i)) τ =
            ProbabilityTheory.descOrderStat (fun i ↦ c (ω i)) τ := by
        have hfun : (fun i ↦ c (me ω i)) = (fun i ↦ c (ω i)) ∘ e.symm := by
          ext i
          change c ((Equiv.piCongrLeft (fun _ : Fin (N + 1) ↦ Ω) e) ω i) = c (ω (e.symm i))
          conv_lhs => rw [← e.apply_symm_apply i]
          rw [Equiv.piCongrLeft_apply_apply]
        rw [hfun]
        exact ProbabilityTheory.descOrderStat_comp_equiv e.symm (fun i ↦ c (ω i)) τ
      have hlast : me ω (Fin.last N) = ω j := by
        change (Equiv.piCongrLeft (fun _ : Fin (N + 1) ↦ Ω) e) ω (Fin.last N) = ω j
        have hej : e j = Fin.last N := Equiv.swap_apply_left j (Fin.last N)
        rw [← hej, Equiv.piCongrLeft_apply_apply]
      simp only [Set.mem_preimage, F, Set.mem_ofPred_eq, hdesc, hlast]
    rw [← hpre, hmp.measure_preimage (hF_meas (Fin.last N)).nullMeasurableSet]
  have hF_real : ∀ j : Fin (N + 1), μNP1.real (F j) = μNP1.real (F (Fin.last N)) := by
    intro j
    simp only [measureReal_def, hF_swap j]
  have hint_ind :
      ∀ j : Fin (N + 1), Integrable ((F j).indicator (1 : (Fin (N + 1) → Ω) → ℝ)) μNP1 :=
    fun j ↦ (integrable_const (1 : ℝ)).indicator (hF_meas j)
  have hsum_le :
      ∀ ω : Fin (N + 1) → Ω,
        (τ : ℝ) ≤ ∑ j : Fin (N + 1), (F j).indicator (1 : (Fin (N + 1) → Ω) → ℝ) ω := by
    intro ω
    let S : Fin (N + 1) → Set (Fin (N + 1) → ℝ) :=
      fun j ↦ {x | ProbabilityTheory.descOrderStat x τ ≤ x j}
    have hind_eq :
        ∀ j, (F j).indicator (1 : (Fin (N + 1) → Ω) → ℝ) ω =
          (S j).indicator (1 : (Fin (N + 1) → ℝ) → ℝ) (fun i ↦ c (ω i)) := by
      intro j
      by_cases h : ProbabilityTheory.descOrderStat (fun i ↦ c (ω i)) τ ≤ c (ω j) <;>
        simp [F, S, h]
    simp_rw [hind_eq]
    exact sum_indicator_ge_of_card_ge S (fun _ ↦ rfl) hτ1 hτNP1
  have hint_mono :
      (τ : ℝ) ≤ ∫ ω, ∑ j : Fin (N + 1), (F j).indicator (1 : (Fin (N + 1) → Ω) → ℝ) ω ∂μNP1 := by
    calc
      (τ : ℝ) = ∫ _ : Fin (N + 1) → Ω, (τ : ℝ) ∂μNP1 := by simp
      _ ≤ ∫ ω, ∑ j : Fin (N + 1), (F j).indicator (1 : (Fin (N + 1) → Ω) → ℝ) ω ∂μNP1 :=
        integral_mono (integrable_const _)
          (integrable_finsetSum Finset.univ fun j _ ↦ hint_ind j) hsum_le
  have hsum_int :
      ∫ ω, ∑ j : Fin (N + 1), (F j).indicator (1 : (Fin (N + 1) → Ω) → ℝ) ω ∂μNP1 =
        ((N : ℝ) + 1) * μNP1.real (F (Fin.last N)) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ind j]
    have hterm : ∀ j : Fin (N + 1),
        ∫ ω, (F j).indicator (1 : (Fin (N + 1) → Ω) → ℝ) ω ∂μNP1 =
          μNP1.real (F (Fin.last N)) := by
      intro j
      rw [integral_indicator_one (hF_meas j), hF_real j]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hceil : γ * ((N : ℝ) + 1) ≤ (τ : ℝ) := Nat.le_ceil _
  have hmul_le : γ * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) * μNP1.real (F (Fin.last N)) :=
    hceil.trans (hint_mono.trans_eq hsum_int)
  rw [hE_eq]
  nlinarith

/-- Finite-sample conservative validity for any optimal calibration solution `α` on
`0 ≤ γ ≤ N / (N + 1)`: under i.i.d. draws from `μ`, the joint probability over the `N` validation
samples and one fresh test sample that `P.invFeasSet` intersects `sphericalCap θBar α` is at
least `γ`. -/
theorem ForwardProblem.conservative_validity {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {xHat : Ω → X} {u : Ω → U}
    (hne : ∀ ω, (P.invFeasSet (xHat ω) (u ω)).Nonempty)
    (hc_meas : Measurable (fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    {N : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (N : ℝ) / ((N : ℝ) + 1)) :
    γ ≤ (Measure.pi fun _ : Fin (N + 1) ↦ μ).real
      {ω : Fin (N + 1) → Ω |
        ∀ α : ℝ, P.IsCalibOptimal θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
          (fun k : Fin N ↦ u (ω k.castSucc)) γ α →
        (P.invFeasSet (xHat (ω (Fin.last N))) (u (ω (Fin.last N))) ∩
          sphericalCap θBar α).Nonempty} := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · exact measureReal_nonneg
  · have hsub :
        {ω : Fin (N + 1) → Ω |
          (P.invFeasSet (xHat (ω (Fin.last N))) (u (ω (Fin.last N))) ∩
            sphericalCap θBar (P.calibAngle θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
              (fun k : Fin N ↦ u (ω k.castSucc)) γ)).Nonempty} ⊆
          {ω : Fin (N + 1) → Ω |
            ∀ α : ℝ, P.IsCalibOptimal θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
              (fun k : Fin N ↦ u (ω k.castSucc)) γ α →
            (P.invFeasSet (xHat (ω (Fin.last N))) (u (ω (Fin.last N))) ∩
              sphericalCap θBar α).Nonempty} := by
      intro ω hω α hopt
      have hEq : α = P.calibAngle θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
          (fun k : Fin N ↦ u (ω k.castSucc)) γ :=
        (P.isCalibOptimal_iff_eq_calibAngle hθBar (fun k ↦ hne _) hγ_pos (by simpa using hγ1)).mp
          hopt
      rwa [hEq]
    exact (P.conservative_validity_calibAngle hθBar μ hne hc_meas hγ_pos hγ1).trans
      (measureReal_mono hsub)

/-- Finite-sample conservative validity stated with perceived unit parameters `θHat` such that
`xHat ω ∈ P.optSet (θHat ω) (u ω)` almost surely (or pointwise). -/
theorem ForwardProblem.conservative_validity_of_opt {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {xHat : Ω → X} {u : Ω → U}
    (hθHat : ∀ ω, ‖θHat ω‖ = 1)
    (hxHat : ∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hc_meas : Measurable (fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    {N : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (N : ℝ) / ((N : ℝ) + 1)) :
    γ ≤ (Measure.pi fun _ : Fin (N + 1) ↦ μ).real
      {ω : Fin (N + 1) → Ω |
        ∀ α : ℝ, P.IsCalibOptimal θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
          (fun k : Fin N ↦ u (ω k.castSucc)) γ α →
        (P.invFeasSet (xHat (ω (Fin.last N))) (u (ω (Fin.last N))) ∩
          sphericalCap θBar α).Nonempty} :=
  P.conservative_validity hθBar μ
    (fun ω ↦ ⟨θHat ω, (P.mem_invFeasSet_iff).mpr ⟨hxHat ω, hθHat ω⟩⟩) hc_meas hγ0 hγ1

/-- Finite-sample conservative validity with existential calibration optimality (`∃ α`), ruling
out vacuous satisfaction when no optimal calibration angle exists. -/
theorem ForwardProblem.conservative_validity_exists_opt {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {xHat : Ω → X} {u : Ω → U}
    (hθHat : ∀ ω, ‖θHat ω‖ = 1)
    (hxHat : ∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hc_meas : Measurable (fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    {N : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (N : ℝ) / ((N : ℝ) + 1)) :
    γ ≤ (Measure.pi fun _ : Fin (N + 1) ↦ μ).real
      {ω : Fin (N + 1) → Ω |
        ∃ α : ℝ, P.IsCalibOptimal θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
          (fun k : Fin N ↦ u (ω k.castSucc)) γ α ∧
        (P.invFeasSet (xHat (ω (Fin.last N))) (u (ω (Fin.last N))) ∩
          sphericalCap θBar α).Nonempty} := by
  have hne : ∀ ω, (P.invFeasSet (xHat ω) (u ω)).Nonempty :=
    fun ω ↦ ⟨θHat ω, (P.mem_invFeasSet_iff).mpr ⟨hxHat ω, hθHat ω⟩⟩
  refine (P.conservative_validity_of_opt hθBar μ hθHat hxHat hc_meas hγ0 hγ1).trans
    (measureReal_mono fun ω hω ↦ ?_)
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · have hopt : P.IsCalibOptimal θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
        (fun k : Fin N ↦ u (ω k.castSucc)) 0 0 :=
      P.isCalibOptimal_zero fun k ↦ hne (ω k.castSucc)
    exact ⟨0, hopt, hω 0 hopt⟩
  · have hopt : P.IsCalibOptimal θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
        (fun k : Fin N ↦ u (ω k.castSucc)) γ
        (P.calibAngle θBar (fun k : Fin N ↦ xHat (ω k.castSucc))
          (fun k : Fin N ↦ u (ω k.castSucc)) γ) :=
      P.calibAngle_isCalibOptimal hθBar (fun k ↦ hne (ω k.castSucc)) hγ_pos (by simpa using hγ1)
    exact ⟨_, hopt, hω _ hopt⟩

end ConservativeValidity

/-! ### Asymptotic Exactness under Atomless Conformity Scores -/

section AsymptoticExactness

private def centeredUpperRays : Set (ℝ → ℝ) :=
  Set.range fun r : ℝ ↦ fun z : ℝ ↦ (Set.Ici r).indicator (1 : ℝ → ℝ) z - 1 / 2

private lemma hasCountablePointwiseDense_centeredUpperRays :
    ProbabilityTheory.HasCountablePointwiseDense centeredUpperRays := by
  let 𝒢₀ : Set (ℝ → ℝ) :=
    Set.range fun q : ℚ ↦ fun z : ℝ ↦ (Set.Ici (q : ℝ)).indicator (1 : ℝ → ℝ) z - 1 / 2
  refine ⟨𝒢₀, ?_, Set.countable_range _, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨(q : ℝ), rfl⟩
  · rintro _ ⟨r, rfl⟩
    have hex : ∀ k : ℕ, ∃ q : ℚ, r - 1 / ((k : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < r := fun k ↦
      exists_rat_btwn (sub_lt_self r (by positivity))
    choose q hq_lo hq_hi using hex
    refine ⟨fun k z ↦ (Set.Ici ((q k : ℚ) : ℝ)).indicator (1 : ℝ → ℝ) z - 1 / 2,
      fun k ↦ ⟨q k, rfl⟩, fun z ↦ ?_⟩
    by_cases hz : r ≤ z
    · have hconst :
          ∀ k : ℕ, (Set.Ici ((q k : ℚ) : ℝ)).indicator (1 : ℝ → ℝ) z - 1 / 2 =
            (Set.Ici r).indicator (1 : ℝ → ℝ) z - 1 / 2 := fun k ↦ by
        have hqz : (q k : ℝ) ≤ z := (hq_hi k).le.trans hz
        simp [Set.mem_Ici.mpr hqz, Set.mem_Ici.mpr hz]
      simp_rw [hconst]
      exact tendsto_const_nhds
    · push Not at hz
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      have hev : ∀ k : ℕ, K ≤ k →
          (Set.Ici ((q k : ℚ) : ℝ)).indicator (1 : ℝ → ℝ) z - 1 / 2 =
            (Set.Ici r).indicator (1 : ℝ → ℝ) z - 1 / 2 := fun k hk ↦ by
        have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        have hlt_q : z < (q k : ℝ) := by linarith [hq_lo k, hK, hdiv]
        simp [hlt_q.not_ge, hz.not_ge]
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ (hev k hk).symm⟩)

private lemma measurable_of_mem_centeredUpperRays {g : ℝ → ℝ} (hg : g ∈ centeredUpperRays) :
    Measurable g := by
  rcases hg with ⟨r, rfl⟩
  exact (measurable_one.indicator measurableSet_Ici).sub measurable_const

private lemma abs_le_half_of_mem_centeredUpperRays {g : ℝ → ℝ} (hg : g ∈ centeredUpperRays)
    (z : ℝ) : |g z| ≤ (1 / 2 : ℝ) := by
  rcases hg with ⟨r, rfl⟩
  by_cases hz : r ≤ z
  · simp [hz]
    norm_num
  · simp [hz]

private lemma absEmpiricalRademacherComplexity_centeredUpperRays_le {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → ℝ) :
    ProbabilityTheory.absEmpiricalRademacherComplexity centeredUpperRays y ≤
      (1 / 2 : ℝ) * √(2 * Real.log (2 * ((n : ℝ) + 1)) / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let 𝒞 : Set (Set ℝ) := ProbabilityTheory.closedLeftHalfRays
  let trace := ProbabilityTheory.tupleTrace 𝒞 (fun i : Fin n ↦ -y i)
  let decode : Finset (Fin n) → (Fin n → ℝ) :=
    fun s i ↦ if i ∈ s then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  let S : Finset (Fin n → ℝ) := trace.image decode
  have h𝒞_ne : 𝒞.Nonempty := ⟨Set.Iic 0, 0, rfl⟩
  have htrace_ne : trace.Nonempty :=
    (ProbabilityTheory.tupleTrace_nonempty_iff).mpr h𝒞_ne
  have hS_ne : S.Nonempty := htrace_ne.image decode
  have hsub :
      (fun g : ℝ → ℝ ↦ fun i : Fin n ↦ g (y i)) '' centeredUpperRays ⊆
        (S : Set (Fin n → ℝ)) := by
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ -y i ≤ -r
    have hs_mem : s ∈ trace := by
      have hr : Set.Iic (-r) ∈ 𝒞 := ⟨-r, rfl⟩
      simpa [s, trace, Set.Iic] using ProbabilityTheory.filter_mem_tupleTrace hr (fun i ↦ -y i)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hs_mem, ?_⟩)
    ext i
    by_cases hi : r ≤ y i
    · have his : i ∈ s := by simp [s, hi]
      simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hi), Pi.one_apply, decode, his, ↓reduceIte]
      norm_num
    · have his : i ∉ s := by simp [s, hi]
      simp only [Set.indicator_of_notMem (Set.mem_Ici.not.mpr hi), decode, his, ↓reduceIte,
        zero_sub]
      norm_num
  have hbdd : ∀ v ∈ S, ∀ i : Fin n, |v i| ≤ (1 / 2 : ℝ) := by
    intro v hv i
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases hi : i ∈ s <;> norm_num [decode, hi]
  have hrad :=
    ProbabilityTheory.absEmpiricalRademacherComplexity_le_of_eval_finset hS_ne hsub
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hbdd
  have hcard_le : S.card ≤ n + 1 :=
    Finset.card_image_le.trans (ProbabilityTheory.card_tupleTrace_closedLeftHalfRays_le n _)
  have hlog_le : Real.log (2 * (S.card : ℝ)) ≤ Real.log (2 * ((n : ℝ) + 1)) := by
    refine Real.log_le_log (by positivity [hS_ne.card_pos]) ?_
    exact_mod_cast Nat.mul_le_mul_left 2 hcard_le
  refine hrad.trans ?_
  rw [Fintype.card_fin]
  gcongr

private lemma two_mul_absPopulationRademacherComplexity_centeredUpperRays_le
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {n : ℕ} (hn : 1 ≤ n) :
    2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin n) Q centeredUpperRays ≤
      √(2 * Real.log (2 * ((n : ℝ) + 1)) / n) := by
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_centeredUpperRays
  rw [ProbabilityTheory.absPopulationRademacherComplexity_eq_of_pointwiseDense Q (Fin n) hsub
    (fun g hg z ↦ abs_le_half_of_mem_centeredUpperRays hg z) hlim,
    ProbabilityTheory.absPopulationRademacherComplexity_def]
  have hint : Integrable (ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢₀)
      (Measure.pi fun _ : Fin n ↦ Q) :=
    ProbabilityTheory.integrable_absEmpiricalRademacherComplexity_of_bdd Q hcnt
      (fun g hg ↦ measurable_of_mem_centeredUpperRays (hsub hg)) (by norm_num)
      (fun g hg z ↦ abs_le_half_of_mem_centeredUpperRays (hsub hg) z)
  have hpt :
      ∀ y : Fin n → ℝ,
        ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢₀ y ≤
          (1 / 2 : ℝ) * √(2 * Real.log (2 * ((n : ℝ) + 1)) / n) := by
    intro y
    rw [← ProbabilityTheory.absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub
      (fun g hg z ↦ abs_le_half_of_mem_centeredUpperRays hg z) hlim y]
    exact absEmpiricalRademacherComplexity_centeredUpperRays_le hn y
  have hint_le :
      ∫ y : Fin n → ℝ, ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢₀ y
          ∂Measure.pi (fun _ : Fin n ↦ Q) ≤
        (1 / 2 : ℝ) * √(2 * Real.log (2 * ((n : ℝ) + 1)) / n) := by
    refine (integral_mono hint (integrable_const _) hpt).trans_eq ?_
    simp
  linarith

private lemma tail_centeredUpperRays_prob_ge (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 1 ≤ n) :
    1 - 1 / (n : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ Q).real
      {y : Fin n → ℝ |
        ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y ≤
          √((8 * Real.log ((n : ℝ) + 1) + 2 * Real.log n) / n)} := by
  let μQ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ Q
  let t : ℝ := √(Real.log n / (2 * n))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog_n : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have htail :=
    ProbabilityTheory.measureReal_empiricalSupDiscrepancy_ge_two_mul_absRad_add_le Q hn
      hasCountablePointwiseDense_centeredUpperRays
      (fun _ hg ↦ measurable_of_mem_centeredUpperRays hg) (by norm_num : (0 : ℝ) < 1 / 2)
      (fun _ hg z ↦ abs_le_half_of_mem_centeredUpperRays hg z) ht_nn
  have hexp : Real.exp (-(n : ℝ) * t ^ 2 / (2 * (1 / 2 : ℝ) ^ 2)) = 1 / (n : ℝ) := by
    have hsq : t ^ 2 = Real.log n / (2 * n) := Real.sq_sqrt (by positivity)
    have harg : -(n : ℝ) * t ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) = -Real.log n := by
      rw [hsq]
      field_simp [hn_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log hn_pos, one_div]
  rw [hexp] at htail
  have hrad := two_mul_absPopulationRademacherComplexity_centeredUpperRays_le Q hn
  have h2_le : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  have hlog2np1 : Real.log (2 * ((n : ℝ) + 1)) ≤ 2 * Real.log ((n : ℝ) + 1) := by
    have hmul : 2 * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    calc
      Real.log (2 * ((n : ℝ) + 1)) ≤ Real.log (((n : ℝ) + 1) ^ 2) :=
        Real.log_le_log (by positivity) hmul
      _ = 2 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; norm_num
  let A : ℝ := √(2 * Real.log (2 * ((n : ℝ) + 1)) / n)
  let B : ℝ := t
  have hA_sq : A ^ 2 ≤ 4 * Real.log ((n : ℝ) + 1) / n := by
    have hinside : 0 ≤ 2 * Real.log (2 * ((n : ℝ) + 1)) / n := by
      have : 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
      exact div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg this)) hn_pos.le
    dsimp [A]
    rw [Real.sq_sqrt hinside]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hB_sq : B ^ 2 = Real.log n / (2 * n) := Real.sq_sqrt (by positivity)
  have hsum_bound : A + B ≤ √((8 * Real.log ((n : ℝ) + 1) + 2 * Real.log n) / n) := by
    have hsq_le : (A + B) ^ 2 ≤ (8 * Real.log ((n : ℝ) + 1) + 2 * Real.log n) / n := by
      have h1 : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
      have h2 : 2 * A ^ 2 ≤ 8 * Real.log ((n : ℝ) + 1) / n := by
        linarith [hA_sq, show 2 * (4 * Real.log ((n : ℝ) + 1) / n) =
          8 * Real.log ((n : ℝ) + 1) / n by ring]
      have h3 : 2 * B ^ 2 ≤ 2 * Real.log n / n := by
        rw [hB_sq]
        have hle : Real.log n / n ≤ 2 * Real.log n / n :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
        linarith [show 2 * (Real.log n / (2 * n)) = Real.log n / n by ring]
      linarith [show (8 * Real.log ((n : ℝ) + 1) + 2 * Real.log n) / n =
        8 * Real.log ((n : ℝ) + 1) / n + 2 * Real.log n / n by ring]
    exact Real.le_sqrt_of_sq_le hsq_le
  let M : ℝ :=
    2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin n) Q centeredUpperRays + t
  have hcompl :
      1 - 1 / (n : ℝ) ≤ μQ.real {y : Fin n → ℝ |
        ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y ≤ M} := by
    have hcov :
        (Set.univ : Set (Fin n → ℝ)) ⊆
          {y | ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y ≤ M} ∪
            {y | M ≤ ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y} :=
      fun y _ ↦
        (le_total (ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y) M).elim
          Or.inl Or.inr
    have hun :
        1 ≤ μQ.real {y | ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y ≤ M} +
          μQ.real {y | M ≤ ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y} :=
      (probReal_univ (μ := μQ)).symm.le.trans
        ((measureReal_mono hcov).trans (measureReal_union_le _ _))
    have htail' :
        μQ.real {y | M ≤ ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y} ≤
          1 / (n : ℝ) := htail
    linarith
  refine hcompl.trans (measureReal_mono fun y hy ↦ ?_)
  have hy' : ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y ≤ M := by
    simpa only [Set.mem_ofPred_eq] using hy
  exact hy'.trans ((add_le_add hrad le_rfl).trans hsum_bound)

private lemma ae_injective_pi_of_nullSingleton (Q : Measure ℝ) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] (n : ℕ) :
    ∀ᵐ y : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ Q), Function.Injective y := by
  let μQ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ Q
  have hpair : ∀ i j : Fin n, i ≠ j → μQ {y : Fin n → ℝ | y i = y j} = 0 := by
    intro i j hij
    let p : Fin n → Prop := fun k ↦ k = i
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p
    let S : Set (({k : Fin n // p k} → ℝ) × ({k : Fin n // ¬p k} → ℝ)) :=
      {z | z.1 ⟨i, rfl⟩ = z.2 ⟨j, hij.symm⟩}
    have hS_meas : MeasurableSet S :=
      measurableSet_eq_fun
        ((measurable_pi_apply (⟨i, rfl⟩ : {k : Fin n // p k})).comp measurable_fst)
        ((measurable_pi_apply (⟨j, hij.symm⟩ : {k : Fin n // ¬p k})).comp measurable_snd)
    have hpre : {y : Fin n → ℝ | y i = y j} = e ⁻¹' S := by
      ext y
      rfl
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ Q) p
    change μQ {y : Fin n → ℝ | y i = y j} = 0
    rw [hpre]
    have hpre_eq := hmp.measure_preimage hS_meas.nullMeasurableSet
    dsimp only [μQ, e] at hpre_eq ⊢
    rw [hpre_eq, Measure.prod_apply_symm hS_meas]
    have hfiber : ∀ b : {k : Fin n // ¬p k} → ℝ,
        (@Measure.pi {k : Fin n // p k} (fun _ ↦ ℝ) (Subtype.fintype p) _ (fun _ ↦ Q))
          ((fun a : {k : Fin n // p k} → ℝ ↦ (a, b)) ⁻¹' S) = 0 := by
      intro b
      let : Fintype {k : Fin n // p k} := Subtype.fintype p
      simpa [S] using
        Measure.pi_hyperplane (fun _ : {k : Fin n // p k} ↦ Q) ⟨i, rfl⟩ (b ⟨j, hij.symm⟩)
    simp_rw [hfiber, lintegral_zero]
  have hnot_inj :
      {y : Fin n → ℝ | ¬ Function.Injective y} =
        ⋃ (i : Fin n) (j : Fin n) (_ : i ≠ j), {y : Fin n → ℝ | y i = y j} := by
    ext y
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, j, hEq, hne⟩
      exact ⟨i, j, hne, hEq⟩
    · rintro ⟨i, j, hne, hEq⟩
      exact ⟨i, j, hEq, hne⟩
  have hnull : μQ {y : Fin n → ℝ | ¬ Function.Injective y} = 0 := by
    rw [hnot_inj]
    exact measure_iUnion_null fun i ↦
      measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ hpair i j hij
  exact ae_iff.mpr hnull

private lemma abs_empirical_sub_measureReal_Ici_le (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) (r : ℝ) :
    |((Finset.univ.filter fun k : Fin n ↦ r ≤ y k).card : ℝ) / n - Q.real (Set.Ici r)| ≤
      ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g : ℝ → ℝ := fun z ↦ (Set.Ici r).indicator (1 : ℝ → ℝ) z - 1 / 2
  have hg_mem : g ∈ centeredUpperRays := ⟨r, rfl⟩
  have hemp :
      ProbabilityTheory.empiricalExpectation y g =
        ((Finset.univ.filter fun k : Fin n ↦ r ≤ y k).card : ℝ) / n - 1 / 2 := by
    rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
    have hsum :
        ∑ k : Fin n, g (y k) =
          ((Finset.univ.filter fun k : Fin n ↦ r ≤ y k).card : ℝ) - (n : ℝ) / 2 := by
      have hterm :
          ∀ k : Fin n, g (y k) = (if r ≤ y k then (1 : ℝ) else 0) - 1 / 2 := by
        intro k
        by_cases h : r ≤ y k <;> simp [g, h]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hint_Q : ∫ z, g z ∂Q = Q.real (Set.Ici r) - 1 / 2 := by
    have h1 : Integrable ((Set.Ici r).indicator (1 : ℝ → ℝ)) Q :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ici
    rw [show g = fun z ↦ (Set.Ici r).indicator (1 : ℝ → ℝ) z - (1 / 2 : ℝ) from rfl,
      integral_sub h1 (integrable_const _), integral_indicator_one measurableSet_Ici,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hdiff :
      ((Finset.univ.filter fun k : Fin n ↦ r ≤ y k).card : ℝ) / n - Q.real (Set.Ici r) =
        ProbabilityTheory.empiricalExpectation y g - ∫ z, g z ∂Q := by
    rw [hemp, hint_Q]
    ring
  rw [hdiff]
  have hint_all : ∀ f ∈ centeredUpperRays, Integrable f Q := fun f hf ↦
    Integrable.of_bound (measurable_of_mem_centeredUpperRays hf).aestronglyMeasurable (1 / 2)
      (ae_of_all Q fun z ↦
        (Real.norm_eq_abs _).trans_le (abs_le_half_of_mem_centeredUpperRays hf z))
  have hosc_all : ∀ f ∈ centeredUpperRays, ∀ a b : ℝ, |f a - f b| ≤ 1 := fun f hf a b ↦ by
    calc
      |f a - f b| ≤ |f a| + |f b| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (abs_le_half_of_mem_centeredUpperRays hf a)
        (abs_le_half_of_mem_centeredUpperRays hf b)
      _ = 1 := by norm_num
  exact ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy
    (ProbabilityTheory.bddAbove_empiricalSupDiscrepancy_of_osc Q hint_all hosc_all y) hg_mem

/-- High-probability asymptotic exactness of conformal IO calibration under atomless conformity
scores (`NullSingletonClass`) for `N ≥ 1` and `0 < γ ≤ N / (N + 1)` using `P.calibAngle`. -/
theorem ForwardProblem.asymptotic_exact_validity_calibAngle {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {xHat : Ω → X} {u : Ω → U}
    (hne : ∀ ω, (P.invFeasSet (xHat ω) (u ω)).Nonempty)
    (hc_meas : Measurable (fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    (hnoAtom : NullSingletonClass (μ.map fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ (N : ℝ) / ((N : ℝ) + 1)) :
    1 - 1 / (N : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {ωVal : Fin N → Ω |
        |μ.real {ω : Ω |
          (P.invFeasSet (xHat ω) (u ω) ∩
            sphericalCap θBar (P.calibAngle θBar (fun k ↦ xHat (ωVal k))
              (fun k ↦ u (ωVal k)) γ)).Nonempty} - γ| ≤
          √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} := by
  let c : Ω → ℝ := fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)
  let Q : Measure ℝ := μ.map c
  have : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hc_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : NullSingletonClass Q := hnoAtom
  let τ : ℕ := Nat.ceil (γ * ((N : ℝ) + 1))
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hτ1 : 1 ≤ τ := Nat.ceil_pos.mpr (mul_pos hγ0 hden)
  have hτN : τ ≤ N := Nat.ceil_le.mpr <|
    (mul_le_mul_of_nonneg_right hγ1 hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')
  have hτ_le_card : τ ≤ Fintype.card (Fin N) := by simpa using hτN
  have hγ_le_one : γ ≤ 1 := hγ1.trans ((div_le_one hden).mpr (by linarith))
  have hn_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have htau_diff : |(τ : ℝ) / N - γ| ≤ 2 / N := by
    have hlow : γ * N ≤ (τ : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith : (N : ℝ) ≤ (N : ℝ) + 1) hγ0.le).trans
        (Nat.le_ceil _)
    have hhi : (τ : ℝ) < γ * ((N : ℝ) + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : γ ≤ (τ : ℝ) / N := (le_div_iff₀ hn_pos).mpr hlow
    have h2 : (τ : ℝ) / N ≤ γ + 2 / N := by
      rw [div_le_iff₀ hn_pos]
      have hmul : (γ + 2 / (N : ℝ)) * N = γ * N + 2 := by field_simp [hn_pos.ne']
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let μN : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ μ
  let μQ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ Q
  let mapC : (Fin N → Ω) → (Fin N → ℝ) := fun ωVal k ↦ c (ωVal k)
  have hmapC_meas : Measurable mapC :=
    measurable_pi_iff.mpr fun k ↦ hc_meas.comp (measurable_pi_apply k)
  have hmapC_eq : μN.map mapC = μQ :=
    Measure.pi_map_pi fun _ ↦ hc_meas.aemeasurable
  let ε : ℝ := √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N)
  let B : Set (Fin N → ℝ) :=
    {y | ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y ≤ ε}
  let A : Set (Fin N → ℝ) := {y | Function.Injective y}
  have hB_prob : 1 - 1 / (N : ℝ) ≤ μQ.real B := tail_centeredUpperRays_prob_ge Q hN
  have hA_ae : ∀ᵐ y ∂μQ, y ∈ A := ae_injective_pi_of_nullSingleton Q N
  have hAc_null : μQ Aᶜ = 0 := ae_iff.mp hA_ae
  have hAB_prob : 1 - 1 / (N : ℝ) ≤ μQ.real (A ∩ B) := by
    refine hB_prob.trans ?_
    have hsub : B ⊆ (A ∩ B) ∪ Aᶜ := fun y hy ↦ by
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨hyA, hy⟩
      · exact Or.inr hyA
    have hle : μQ B ≤ μQ (A ∩ B) := calc
      μQ B ≤ μQ ((A ∩ B) ∪ Aᶜ) := measure_mono hsub
      _ ≤ μQ (A ∩ B) + μQ Aᶜ := measure_union_le _ _
      _ = μQ (A ∩ B) := by rw [hAc_null, add_zero]
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  have hpre_sub :
      mapC ⁻¹' (A ∩ B) ⊆
        {ωVal : Fin N → Ω |
          |μ.real {ω : Ω |
            (P.invFeasSet (xHat ω) (u ω) ∩
              sphericalCap θBar (P.calibAngle θBar (fun k ↦ xHat (ωVal k))
                (fun k ↦ u (ωVal k)) γ)).Nonempty} - γ| ≤ ε + 2 / N} := by
    rintro ωVal ⟨hy_inj, hy_disc⟩
    let y : Fin N → ℝ := mapC ωVal
    let r : ℝ := ProbabilityTheory.descOrderStat y τ
    have hcos : Real.cos (P.calibAngle θBar (fun k ↦ xHat (ωVal k))
        (fun k ↦ u (ωVal k)) γ) = r := by
      rw [P.cos_calibAngle hθBar (fun k : Fin N ↦ hne (ωVal k)) hγ0
        (by rw [Fintype.card_fin]; exact hγ1), Fintype.card_fin]
    have hcov_eq :
        μ.real {ω : Ω |
          (P.invFeasSet (xHat ω) (u ω) ∩
            sphericalCap θBar (P.calibAngle θBar (fun k ↦ xHat (ωVal k))
              (fun k ↦ u (ωVal k)) γ)).Nonempty} = Q.real (Set.Ici r) := by
      have hpre_ω :
          {ω : Ω |
            (P.invFeasSet (xHat ω) (u ω) ∩
              sphericalCap θBar (P.calibAngle θBar (fun k ↦ xHat (ωVal k))
                (fun k ↦ u (ωVal k)) γ)).Nonempty} = c ⁻¹' Set.Ici r := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
        rw [P.inter_sphericalCap_nonempty_iff_cos_le_conformityScore (hne ω), hcos]
      dsimp only [Q]
      rw [hpre_ω, measureReal_def, measureReal_def,
        Measure.map_apply hc_meas measurableSet_Ici]
    have hcard_eq : (Finset.univ.filter fun k : Fin N ↦ r ≤ y k).card = τ := by
      have h1 : (Finset.univ.filter fun k : Fin N ↦ r ≤ y k).card =
          Set.ncard {k : Fin N | r ≤ y k} := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext k
        simp
      rw [h1]
      exact ProbabilityTheory.card_ge_descOrderStat_eq_of_injective hy_inj hτ1 hτ_le_card
    have hemp_diff : |(τ : ℝ) / N - Q.real (Set.Ici r)| ≤ ε := by
      calc
        |(τ : ℝ) / N - Q.real (Set.Ici r)|
            = |((Finset.univ.filter fun k : Fin N ↦ r ≤ y k).card : ℝ) / N - Q.real (Set.Ici r)| :=
          by rw [hcard_eq]
        _ ≤ ProbabilityTheory.empiricalSupDiscrepancy Q centeredUpperRays y :=
          abs_empirical_sub_measureReal_Ici_le Q hN y r
        _ ≤ ε := hy_disc
    have htri : |Q.real (Set.Ici r) - γ| ≤
        |Q.real (Set.Ici r) - (τ : ℝ) / N| + |(τ : ℝ) / N - γ| := by
      have hsplit : Q.real (Set.Ici r) - γ =
          (Q.real (Set.Ici r) - (τ : ℝ) / N) + ((τ : ℝ) / N - γ) := by ring
      rw [hsplit]
      exact abs_add_le _ _
    have hsymm : |Q.real (Set.Ici r) - (τ : ℝ) / N| = |(τ : ℝ) / N - Q.real (Set.Ici r)| :=
      abs_sub_comm _ _
    change |μ.real {ω : Ω | _} - γ| ≤ ε + 2 / N
    rw [hcov_eq]
    linarith [htri, hsymm, hemp_diff, htau_diff]
  have hmeas_AB : MeasurableSet (A ∩ B) := by
    have hA_meas : MeasurableSet A := by
      let bad := ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j), {y : Fin N → ℝ | y i = y j}
      have hbad : MeasurableSet bad :=
        MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
          measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
      have hcompl : A = badᶜ := by
        ext y
        simp only [A, bad, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq,
          Function.Injective, not_exists, not_and]
        constructor
        · intro hinj i j hne hEq
          exact hne (hinj hEq)
        · intro h i j hEq
          by_contra hne
          exact h i j hne hEq
      exact hcompl ▸ hbad.compl
    have hB_meas : MeasurableSet B := by
      obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_centeredUpperRays
      have heq_B :
          B = {y | ProbabilityTheory.empiricalSupDiscrepancy Q 𝒢₀ y ≤ ε} := by
        ext y
        simp only [B, Set.mem_ofPred_eq]
        rw [ProbabilityTheory.empiricalSupDiscrepancy_eq_of_pointwiseDense Q hsub
          (fun _ hg ↦ measurable_of_mem_centeredUpperRays hg)
          (fun _ hg z ↦ abs_le_half_of_mem_centeredUpperRays hg z) hlim y]
      rw [heq_B]
      exact measurableSet_le
        (ProbabilityTheory.measurable_empiricalSupDiscrepancy Q hcnt
          fun _ hg ↦ measurable_of_mem_centeredUpperRays (hsub hg))
        measurable_const
    exact hA_meas.inter hB_meas
  have hpre_eq : μN.real (mapC ⁻¹' (A ∩ B)) = μQ.real (A ∩ B) := by
    rw [measureReal_def, measureReal_def, ← hmapC_eq, Measure.map_apply hmapC_meas hmeas_AB]
  exact hAB_prob.trans (hpre_eq.symm.trans_le (measureReal_mono hpre_sub))

/-- High-probability asymptotic exactness of conformal IO calibration under atomless conformity
scores (`NullSingletonClass`) for all optimal calibration angles `α` on `N ≥ 1` and
`0 ≤ γ ≤ N / (N + 1)`. -/
theorem ForwardProblem.asymptotic_exact_validity {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {xHat : Ω → X} {u : Ω → U}
    (hne : ∀ ω, (P.invFeasSet (xHat ω) (u ω)).Nonempty)
    (hc_meas : Measurable (fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    (hnoAtom : NullSingletonClass (μ.map fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (N : ℝ) / ((N : ℝ) + 1)) :
    1 - 1 / (N : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {ωVal : Fin N → Ω |
        ∀ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ α →
        |μ.real {ω : Ω |
          (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - γ| ≤
          √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · let c : Ω → ℝ := fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)
    have hzero :
        μ.real {ω : Ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar 0).Nonempty} = 0 := by
      have hsub : {ω : Ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar 0).Nonempty} ⊆
          c ⁻¹' {1} := by
        intro ω hω
        have hle1 : (P.conformityScore θBar (xHat ω) (u ω)) ≤ 1 :=
          (P.conformityScore_mem_Icc hθBar (hne ω)).2
        have hge1 : 1 ≤ P.conformityScore θBar (xHat ω) (u ω) := by
          rw [← Real.cos_zero]
          exact (P.inter_sphericalCap_nonempty_iff_cos_le_conformityScore (hne ω)).mp hω
        exact le_antisymm hle1 hge1
      have hnull : μ (c ⁻¹' {1}) = 0 := by
        rw [← Measure.map_apply hc_meas (measurableSet_singleton 1)]
        exact hnoAtom.measure_singleton 1
      have hμ0 : μ {ω : Ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar 0).Nonempty} = 0 :=
        measure_mono_null hsub hnull
      rw [measureReal_def, hμ0, ENNReal.toReal_zero]
    have huniv :
        {ωVal : Fin N → Ω |
          ∀ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) 0 α →
          |μ.real {ω : Ω |
            (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - 0| ≤
            √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} = Set.univ := by
      ext ωVal
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro α hopt
      have hα0 : α = 0 := (P.isCalibOptimal_zero_iff (fun k ↦ hne _)).mp hopt
      subst hα0
      rw [hzero, sub_zero, abs_zero]
      positivity
    rw [huniv, probReal_univ]
    have hn_pos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have hsub :
        {ωVal : Fin N → Ω |
          |μ.real {ω : Ω |
            (P.invFeasSet (xHat ω) (u ω) ∩
              sphericalCap θBar (P.calibAngle θBar (fun k ↦ xHat (ωVal k))
                (fun k ↦ u (ωVal k)) γ)).Nonempty} - γ| ≤
            √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} ⊆
          {ωVal : Fin N → Ω |
            ∀ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k))
              (fun k ↦ u (ωVal k)) γ α →
            |μ.real {ω : Ω |
              (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - γ| ≤
              √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} := by
      intro ωVal hωVal α hopt
      have hEq : α = P.calibAngle θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ :=
        (P.isCalibOptimal_iff_eq_calibAngle hθBar (fun k ↦ hne _) hγ_pos (by simpa using hγ1)).mp
          hopt
      simpa only [hEq, Set.mem_ofPred_eq] using hωVal
    exact (P.asymptotic_exact_validity_calibAngle hθBar μ hne hc_meas hnoAtom hN hγ_pos hγ1).trans
      (measureReal_mono hsub)

/-- High-probability asymptotic exactness of conformal IO calibration stated with perceived unit
parameters `θHat` such that `xHat ω ∈ P.optSet (θHat ω) (u ω)`. -/
theorem ForwardProblem.asymptotic_exact_validity_of_opt {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {xHat : Ω → X} {u : Ω → U}
    (hθHat : ∀ ω, ‖θHat ω‖ = 1)
    (hxHat : ∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hc_meas : Measurable (fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    (hnoAtom : NullSingletonClass (μ.map fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (N : ℝ) / ((N : ℝ) + 1)) :
    1 - 1 / (N : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {ωVal : Fin N → Ω |
        ∀ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ α →
        |μ.real {ω : Ω |
          (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - γ| ≤
          √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} :=
  P.asymptotic_exact_validity hθBar μ
    (fun ω ↦ ⟨θHat ω, (P.mem_invFeasSet_iff).mpr ⟨hxHat ω, hθHat ω⟩⟩)
    hc_meas hnoAtom hN hγ0 hγ1

/-- High-probability asymptotic exactness of conformal IO calibration with existential calibration
optimality (`∃ α`), ruling out vacuous satisfaction when no optimal calibration angle exists. -/
theorem ForwardProblem.asymptotic_exact_validity_exists_opt {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {xHat : Ω → X} {u : Ω → U}
    (hθHat : ∀ ω, ‖θHat ω‖ = 1)
    (hxHat : ∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hc_meas : Measurable (fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    (hnoAtom : NullSingletonClass (μ.map fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)))
    {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (N : ℝ) / ((N : ℝ) + 1)) :
    1 - 1 / (N : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {ωVal : Fin N → Ω |
        ∃ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ α ∧
        |μ.real {ω : Ω |
          (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - γ| ≤
          √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} := by
  have hne : ∀ ω, (P.invFeasSet (xHat ω) (u ω)).Nonempty :=
    fun ω ↦ ⟨θHat ω, (P.mem_invFeasSet_iff).mpr ⟨hxHat ω, hθHat ω⟩⟩
  refine (P.asymptotic_exact_validity_of_opt hθBar μ hθHat hxHat hc_meas hnoAtom hN hγ0 hγ1).trans
    (measureReal_mono fun ωVal hωVal ↦ ?_)
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · have hopt : P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) 0 0 :=
      P.isCalibOptimal_zero fun k ↦ hne (ωVal k)
    exact ⟨0, hopt, hωVal 0 hopt⟩
  · have hopt : P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ
        (P.calibAngle θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ) :=
      P.calibAngle_isCalibOptimal hθBar (fun k ↦ hne (ωVal k)) hγ_pos (by simpa using hγ1)
    exact ⟨_, hopt, hωVal _ hopt⟩

end AsymptoticExactness

/-! ### Source Discrepancy Counterexamples -/

section Counterexamples

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_log zero_lt_two two_lt_exp_one
  simpa using h

/-- Counterexample on `counterexampleProblem` (`[0, 1]` linear forward problem with bounded
inverse feasible set `η = 0` and bounded divergence `σ = 0`) at `N = 2048`, `γ = 1 / 2`: when the
conformity score distribution has a point mass (not `NullSingletonClass`), every sample yields
`α_γ = π` with true coverage `1`, so `|1 - 1 / 2| = 1 / 2` strictly exceeds the stated error bound
with probability `1`, causing the confidence event to have probability `0 < 1 - 1 / 2048`. -/
theorem exists_counterexample_asy_exact_validity_atom :
    let P := counterexampleProblem
    let θBar := counterexampleThetaBar
    let μ : Measure Unit := Measure.dirac ()
    let θStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let θHat : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ θStar
    let xHat : Unit → ℝ := fun _ ↦ 1
    let u : Unit → Unit := fun _ ↦ ()
    let N : ℕ := 2048
    let γ : ℝ := 1 / 2
    ‖θBar‖ = 1 ∧
      P.HasBoundedInvFeasSet Set.univ 0 ∧
      HasBoundedDivergence μ θHat θStar 0 ∧
      (∀ ω, ‖θHat ω‖ = 1) ∧
      (∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω)) ∧
      Measurable (fun ω ↦ P.conformityScore θBar (xHat ω) (u ω)) ∧
      0 < γ ∧ γ ≤ (N : ℝ) / ((N : ℝ) + 1) ∧
      (∀ ωVal : Fin N → Unit,
        P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ Real.pi) ∧
      (Measure.pi fun _ : Fin N ↦ μ).real
        {ωVal : Fin N → Unit |
          ∀ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ α →
          |μ.real {ω : Unit |
            (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - γ| ≤
            √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} = 0 ∧
      (Measure.pi fun _ : Fin N ↦ μ).real
        {ωVal : Fin N → Unit |
          ∀ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ α →
          |μ.real {ω : Unit |
            (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - γ| ≤
            √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} <
        1 - 1 / (N : ℝ) := by
  intro P θBar μ θStar θHat xHat u N γ
  have hθStar_norm : ‖θStar‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [θStar]
  have hθHat_opt : ∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω) := by
    intro _
    have hmem : θStar ∈ P.invFeasSet 1 () := by
      rw [counterexampleProblem_invFeasSet_one]
      exact Set.mem_singleton _
    exact (P.mem_invFeasSet_iff.mp hmem).1
  have hσ : HasBoundedDivergence μ θHat θStar 0 := by
    rw [hasBoundedDivergence_iff, integral_dirac]
    simp [θHat]
  have hne : ∀ ω, (P.invFeasSet (xHat ω) (u ω)).Nonempty :=
    fun ω ↦ ⟨θHat ω, P.mem_invFeasSet_iff.mpr ⟨hθHat_opt ω, hθStar_norm⟩⟩
  have hopt_pi : ∀ ωVal : Fin N → Unit,
      P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ Real.pi := by
    intro ωVal
    have hγ1_card : γ ≤ (Fintype.card (Fin N) : ℝ) / ((Fintype.card (Fin N) : ℝ) + 1) := by
      rw [Fintype.card_fin]
      norm_num [N, γ]
    rw [P.isCalibOptimal_iff_eq_calibAngle norm_counterexampleThetaBar
      (fun k : Fin N ↦ hne (ωVal k)) (by norm_num [γ]) hγ1_card]
    rw [ForwardProblem.calibAngle_def]
    let τ : ℕ := Nat.ceil (γ * ((Fintype.card (Fin N) : ℝ) + 1))
    have hτ1 : 1 ≤ τ := Nat.ceil_pos.mpr (by positivity)
    have hτN : τ ≤ Fintype.card (Fin N) := by
      have hτ_eq : τ = 1025 := by
        dsimp [τ]
        rw [Fintype.card_fin]
        exact (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num [N, γ], by norm_num [N, γ]⟩
      rw [Fintype.card_fin, hτ_eq]
      decide
    obtain ⟨k₀, hk₀⟩ := ProbabilityTheory.descOrderStat_mem_range
      (fun k : Fin N ↦ P.conformityScore θBar (xHat (ωVal k)) (u (ωVal k))) hτ1 hτN
    rw [hk₀, counterexampleProblem_conformityScore_one, Real.arccos_neg_one]
  have hcov_one :
      μ.real {ω : Unit | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar Real.pi).Nonempty} =
        1 := by
    have huniv : {ω : Unit | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar Real.pi).Nonempty} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨θStar, ?_, ?_⟩
      · rw [counterexampleProblem_invFeasSet_one]
        exact Set.mem_singleton _
      · rw [sphericalCap_pi norm_counterexampleThetaBar, Metric.mem_sphere, dist_zero_right]
        exact hθStar_norm
    rw [huniv, probReal_univ]
  have hrhs_lt : √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N < 1 / 2 := by
    have hlog2048 : Real.log (N : ℝ) < 11 := by
      have heq : (N : ℝ) = (2 : ℝ) ^ 11 := by norm_num [N]
      rw [heq, Real.log_pow]
      push_cast
      linarith [log_two_lt_one]
    have hlog2049 : Real.log ((N : ℝ) + 1) < 12 := by
      have hle : (N : ℝ) + 1 ≤ (2 : ℝ) ^ 12 := by norm_num [N]
      have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ 12) :=
        Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [log_two_lt_one]
    have hinside_lt : (8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N < 1 / 16 := by
      have hnum : 8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N < 118 := by linarith
      have hN_pos : (0 : ℝ) < N := by norm_num [N]
      rw [div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 16)]
      have hN_eq : (N : ℝ) = 2048 := by norm_num [N]
      linarith
    have hsqrt_lt : √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) < 1 / 4 := by
      have h14 : (1 / 4 : ℝ) = √(1 / 16) := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h14]
      exact Real.sqrt_lt_sqrt (by positivity) hinside_lt
    have h2N : (2 : ℝ) / N < 1 / 4 := by norm_num [N]
    linarith
  have hemp :
      {ωVal : Fin N → Unit |
        ∀ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ α →
        |μ.real {ω : Unit |
          (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - γ| ≤
          √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} = ∅ := by
    ext ωVal
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    refine ⟨Real.pi, hopt_pi ωVal, ?_⟩
    rw [hcov_one]
    have habs : |(1 : ℝ) - γ| = 1 / 2 := by norm_num [γ]
    linarith
  have hprob0 :
      (Measure.pi fun _ : Fin N ↦ μ).real
        {ωVal : Fin N → Unit |
          ∀ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) γ α →
          |μ.real {ω : Unit |
            (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - γ| ≤
            √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} = 0 := by
    rw [hemp, measureReal_empty]
  refine ⟨norm_counterexampleThetaBar, counterexampleProblem_hasBoundedInvFeasSet, hσ,
    fun _ ↦ hθStar_norm, hθHat_opt,
    by dsimp only [xHat, u]; exact measurable_const,
    by norm_num [γ], by norm_num [N, γ], hopt_pi, hprob0, ?_⟩
  rw [hprob0]
  norm_num [N]

/-- Boundary witness showing why `γ ∈ [0, 1]` in the validity statement cannot exceed
`N / (N + 1)`: for any `N ≥ 1` and `γ = 1` (indeed any `γ > N / (N + 1)`), no calibration angle
`α : ℝ` is feasible on `counterexampleProblem`. -/
theorem exists_counterexample_calib_infeasible_gt (N : ℕ) :
    ∀ (xHat : Fin N → ℝ) (u : Fin N → Unit) (α : ℝ),
      ¬ counterexampleProblem.CalibFeasible counterexampleThetaBar xHat u 1 α := by
  intro xHat u α
  refine counterexampleProblem.not_calibFeasible_of_gt ?_ α
  have hden : (0 : ℝ) < (Fintype.card (Fin N) : ℝ) + 1 := by positivity
  rw [div_lt_one hden]
  linarith

/-- At `γ = 1` and `N = 2` (`γ > N / (N + 1)`), no calibration angle is optimal, so the
existential confidence event in `asymptotic_exact_validity_exists_opt` is empty and has measure
`0 < 1 - 1 / 2` for any forward problem `P` and measure `μ`. -/
theorem not_asymptotic_exact_validity_exists_opt_at_one {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) (θBar : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (xHat : Ω → X) (u : Ω → U) :
    (Measure.pi fun _ : Fin 2 ↦ μ).real
      {ωVal : Fin 2 → Ω |
        ∃ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) 1 α ∧
        |μ.real {ω : Ω |
          (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - 1| ≤
          √((8 * Real.log ((2 : ℝ) + 1) + 2 * Real.log 2) / 2) + 2 / 2} <
      1 - 1 / (2 : ℝ) := by
  have hemp :
      {ωVal : Fin 2 → Ω |
        ∃ α : ℝ, P.IsCalibOptimal θBar (fun k ↦ xHat (ωVal k)) (fun k ↦ u (ωVal k)) 1 α ∧
        |μ.real {ω : Ω |
          (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α).Nonempty} - 1| ≤
          √((8 * Real.log ((2 : ℝ) + 1) + 2 * Real.log 2) / 2) + 2 / 2} = ∅ := by
    ext ωVal
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro α hopt _
    rw [P.isCalibOptimal_iff] at hopt
    refine P.not_calibFeasible_of_gt ?_ α hopt.1
    rw [Fintype.card_fin]
    norm_num
  rw [hemp, measureReal_empty]
  norm_num

end Counterexamples

/-! ### Non-Vacuity Witness with Atomless Conformity Scores -/

section NonVacuity

/-- The 2-dimensional linear forward optimization problem on the closed Euclidean unit disk
`{x ∈ ℝ² | ‖x‖ ≤ 1}`. -/
def diskProblem : ForwardProblem 2 (EuclideanSpace ℝ (Fin 2)) Unit where
  basis i x := x i
  feasible _ := {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1}

lemma diskProblem_def :
    diskProblem =
      { basis := fun i x ↦ x i
        feasible := fun _ ↦ {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} } := rfl

@[simp, grind =]
lemma diskProblem_obj (θ x : EuclideanSpace ℝ (Fin 2)) :
    diskProblem.obj θ x = inner ℝ θ x := by
  rw [ForwardProblem.obj_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp [diskProblem, mul_comm]

@[simp, grind =]
lemma mem_diskProblem_feasible_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ diskProblem.feasible () ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- Reference center `θBar = (1, 0)` in `ℝ²`. -/
def diskThetaBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

lemma norm_diskThetaBar : ‖diskThetaBar‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [diskThetaBar]

/-- Uniform probability measure on `(0, π)`. -/
def diskAngleMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / Real.pi) • volume.restrict (Set.Ioo 0 Real.pi)

lemma diskAngleMeasure_def :
    diskAngleMeasure = ENNReal.ofReal (1 / Real.pi) • volume.restrict (Set.Ioo 0 Real.pi) := rfl

lemma isProbabilityMeasure_diskAngleMeasure : IsProbabilityMeasure diskAngleMeasure := by
  refine ⟨?_⟩
  rw [diskAngleMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hmul : (1 / Real.pi) * Real.pi = 1 := by field_simp [Real.pi_ne_zero]
  rw [hmul, ENNReal.ofReal_one]

/-- Angle-parametrized unit vector `(cos δ, sin δ)` in `ℝ²`. -/
def diskTheta (δ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos δ, Real.sin δ]

lemma diskTheta_norm (δ : ℝ) : ‖diskTheta δ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : diskTheta δ 0 = Real.cos δ := rfl
  have h1 : diskTheta δ 1 = Real.sin δ := rfl
  rw [h0, h1]
  simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

private lemma diskProblem_invFeasSet_neg_unit {θ : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ = 1) :
    diskProblem.invFeasSet (-θ) () = {θ} := by
  ext ϑ
  rw [ForwardProblem.mem_invFeasSet_iff, ForwardProblem.mem_optSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hopt⟩, hϑ⟩
    have hneg_feas : -ϑ ∈ diskProblem.feasible () := by
      rw [mem_diskProblem_feasible_iff, norm_neg]
      exact hϑ.le
    have hle := hopt (-ϑ) hneg_feas
    rw [diskProblem_obj, diskProblem_obj, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, hϑ, one_pow, neg_le_neg_iff] at hle
    have hsq : ‖ϑ - θ‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hϑ, hθ]
      linarith
    have h0 : ‖ϑ - θ‖ = 0 := by nlinarith [norm_nonneg (ϑ - θ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro hEq
    rw [hEq]
    refine ⟨⟨?_, fun y hy ↦ ?_⟩, hθ⟩
    · rw [mem_diskProblem_feasible_iff, norm_neg]
      exact hθ.le
    · rw [mem_diskProblem_feasible_iff] at hy
      rw [diskProblem_obj, diskProblem_obj, inner_neg_right, real_inner_self_eq_norm_sq, hθ,
        one_pow]
      have hcs := abs_real_inner_le_norm θ y
      rw [hθ, one_mul] at hcs
      linarith [(abs_le.mp hcs).1]

private lemma diskProblem_conformityScore_eq_cos (δ : ℝ) :
    diskProblem.conformityScore diskThetaBar (-diskTheta δ) () = Real.cos δ := by
  rw [ForwardProblem.conformityScore_def, diskProblem_invFeasSet_neg_unit (diskTheta_norm δ),
    Set.image_singleton, csSup_singleton, PiLp.inner_apply, Fin.sum_univ_two]
  have h0 : diskTheta δ 0 = Real.cos δ := rfl
  have h1 : diskTheta δ 1 = Real.sin δ := rfl
  have b0 : diskThetaBar 0 = 1 := rfl
  have b1 : diskThetaBar 1 = 0 := rfl
  simp [h0, h1, b0, b1]

/-- Joint non-vacuity witness showing that on `diskProblem` with uniform angles on `(0, π)`, all
assumptions of both `conservative_validity_of_opt` and `asymptotic_exact_validity_of_opt`
(including `HasBoundedInvFeasSet Set.univ 0` and `NullSingletonClass` on the conformity score
distribution) hold simultaneously for any `N ≥ 1` and `γ ∈ [0, N / (N + 1)]`. -/
theorem exists_validity_nonvacuity_witness {N : ℕ} (hN : 1 ≤ N) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (N : ℝ) / ((N : ℝ) + 1)) :
    let _ : IsProbabilityMeasure diskAngleMeasure := isProbabilityMeasure_diskAngleMeasure
    let θHat : ℝ → EuclideanSpace ℝ (Fin 2) := diskTheta
    let xHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun δ ↦ -diskTheta δ
    let u : ℝ → Unit := fun _ ↦ ()
    ‖diskThetaBar‖ = 1 ∧
      diskProblem.HasBoundedInvFeasSet Set.univ 0 ∧
      (∀ δ, ‖θHat δ‖ = 1) ∧
      (∀ δ, xHat δ ∈ diskProblem.optSet (θHat δ) (u δ)) ∧
      Measurable (fun δ ↦ diskProblem.conformityScore diskThetaBar (xHat δ) (u δ)) ∧
      NullSingletonClass
        (diskAngleMeasure.map fun δ ↦ diskProblem.conformityScore diskThetaBar (xHat δ) (u δ)) ∧
      γ ≤ (Measure.pi fun _ : Fin (N + 1) ↦ diskAngleMeasure).real
        {δVal : Fin (N + 1) → ℝ |
          ∀ α : ℝ, diskProblem.IsCalibOptimal diskThetaBar
            (fun k : Fin N ↦ xHat (δVal k.castSucc)) (fun k : Fin N ↦ u (δVal k.castSucc)) γ α →
          (diskProblem.invFeasSet (xHat (δVal (Fin.last N))) (u (δVal (Fin.last N))) ∩
            sphericalCap diskThetaBar α).Nonempty} ∧
      1 - 1 / (N : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ diskAngleMeasure).real
        {δVal : Fin N → ℝ |
          ∀ α : ℝ, diskProblem.IsCalibOptimal diskThetaBar
            (fun k ↦ xHat (δVal k)) (fun k ↦ u (δVal k)) γ α →
          |diskAngleMeasure.real {δ : ℝ |
            (diskProblem.invFeasSet (xHat δ) (u δ) ∩ sphericalCap diskThetaBar α).Nonempty} -
            γ| ≤
            √((8 * Real.log ((N : ℝ) + 1) + 2 * Real.log N) / N) + 2 / N} := by
  let _ : IsProbabilityMeasure diskAngleMeasure := isProbabilityMeasure_diskAngleMeasure
  let θHat : ℝ → EuclideanSpace ℝ (Fin 2) := diskTheta
  let xHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun δ ↦ -diskTheta δ
  let u : ℝ → Unit := fun _ ↦ ()
  have hη : diskProblem.HasBoundedInvFeasSet Set.univ 0 := by
    rw [ForwardProblem.hasBoundedInvFeasSet_iff]
    rintro ⟨⟩ _ x hx θ hθ θ' hθ'
    have hneg_mem : ‖-θ‖ = 1 := by
      rw [norm_neg]
      exact (diskProblem.mem_invFeasSet_iff.mp hθ).2
    have hθ_eq : θ' = θ := by
      have h1 : θ' ∈ diskProblem.invFeasSet x () := hθ'
      have hx_eq : x = -θ := by
        have hx' : x ∈ diskProblem.feasible () := hx
        have hnegθ : -θ ∈ diskProblem.feasible () := by
          rw [mem_diskProblem_feasible_iff]
          exact hneg_mem.le
        have hle := (diskProblem.mem_optSet_iff.mp (diskProblem.mem_invFeasSet_iff.mp hθ).1).2
          (-θ) hnegθ
        rw [diskProblem_obj, diskProblem_obj, inner_neg_right,
          real_inner_self_eq_norm_sq, (diskProblem.mem_invFeasSet_iff.mp hθ).2, one_pow] at hle
        have hxnorm : ‖x‖ ≤ 1 := by simpa using hx'
        have hsq : ‖x + θ‖ ^ 2 ≤ 0 := by
          rw [norm_add_sq_real, (diskProblem.mem_invFeasSet_iff.mp hθ).2]
          rw [real_inner_comm] at hle
          nlinarith [norm_nonneg x]
        have h0 : ‖x + θ‖ = 0 := by nlinarith [norm_nonneg (x + θ)]
        have hsum : x + θ = 0 := norm_eq_zero.mp h0
        exact eq_neg_of_add_eq_zero_left hsum
      rw [hx_eq, diskProblem_invFeasSet_neg_unit (diskProblem.mem_invFeasSet_iff.mp hθ).2,
        Set.mem_singleton_iff] at h1
      exact h1
    rw [hθ_eq, sub_self, norm_zero]
  have hxHat : ∀ δ, xHat δ ∈ diskProblem.optSet (θHat δ) (u δ) := fun δ ↦ by
    have hmem : diskTheta δ ∈ diskProblem.invFeasSet (-diskTheta δ) () := by
      rw [diskProblem_invFeasSet_neg_unit (diskTheta_norm δ)]
      exact Set.mem_singleton _
    exact (diskProblem.mem_invFeasSet_iff.mp hmem).1
  have hc_eq : (fun δ ↦ diskProblem.conformityScore diskThetaBar (xHat δ) (u δ)) = Real.cos :=
    funext diskProblem_conformityScore_eq_cos
  have hc_meas : Measurable (fun δ ↦ diskProblem.conformityScore diskThetaBar (xHat δ) (u δ)) := by
    rw [hc_eq]
    exact Real.continuous_cos.measurable
  have hnoAtom : NullSingletonClass
      (diskAngleMeasure.map fun δ ↦ diskProblem.conformityScore diskThetaBar (xHat δ) (u δ)) := by
    refine ⟨fun r ↦ ?_⟩
    rw [Measure.map_apply hc_meas (measurableSet_singleton r), hc_eq, diskAngleMeasure_def,
      smul_apply, smul_eq_mul,
      Measure.restrict_apply (Real.continuous_cos.measurable (measurableSet_singleton r))]
    have hsub : Real.cos ⁻¹' {r} ∩ Set.Ioo 0 Real.pi ⊆
        (fun x : ℝ ↦ x) '' (Real.cos ⁻¹' {r} ∩ Set.Ioo 0 Real.pi) := by simp
    have hsubsing : (Real.cos ⁻¹' {r} ∩ Set.Ioo 0 Real.pi).Subsingleton := by
      rintro a ⟨ha_cos, ha_Ioo⟩ b ⟨hb_cos, hb_Ioo⟩
      have hIcc_a : a ∈ Set.Icc 0 Real.pi := ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩
      have hIcc_b : b ∈ Set.Icc 0 Real.pi := ⟨hb_Ioo.1.le, hb_Ioo.2.le⟩
      have heq : Real.cos a = Real.cos b := by
        have h1 : Real.cos a = r := ha_cos
        have h2 : Real.cos b = r := hb_cos
        exact h1.trans h2.symm
      exact Real.strictAntiOn_cos.injOn hIcc_a hIcc_b heq
    rw [hsubsing.countable.measure_zero volume, mul_zero]
  refine ⟨norm_diskThetaBar, hη, diskTheta_norm, hxHat, hc_meas, hnoAtom,
    diskProblem.conservative_validity_of_opt norm_diskThetaBar diskAngleMeasure diskTheta_norm hxHat
      hc_meas hγ0 hγ1,
    diskProblem.asymptotic_exact_validity_of_opt norm_diskThetaBar diskAngleMeasure diskTheta_norm
      hxHat hc_meas hnoAtom hN hγ0 hγ1⟩

end NonVacuity

end Papers.arxiv_2402_01489
