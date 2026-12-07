module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zachary Robertson, "Mutual Evaluation and Supervision without Peers", arXiv:2609.20789 (v1),
https://arxiv.org/abs/2609.20789v1. Original paper copyright (c) 2026 Zachary Robertson, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2609_20789.Replication

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Information Envelopes, Posterior Regret, Sufficiency, and Truthful Equilibrium

This module formalizes Section 5 of Zachary Robertson,
*Mutual Evaluation and Supervision without Peers* (`arXiv:2609.20789v1`):

* Pearson and KL critic envelopes `Papers.arxiv_2609_20789.pearsonEnvelope`
  ($V_{\chi^2}(P, k)$) and `Papers.arxiv_2609_20789.klEnvelope` ($V_{\mathrm{KL}}(P, k)$) and
  regrets `Papers.arxiv_2609_20789.pearsonRegret` ($r_{\chi^2}(c; P, k)$) and
  `Papers.arxiv_2609_20789.klRegret` ($r_{\mathrm{KL}}(c; P, k)$).
* Task posterior beliefs given raw reports `Papers.arxiv_2609_20789.reportPosterior`
  ($\pi_y(x)$) and given annotations `Papers.arxiv_2609_20789.annotationPosterior`
  ($\bar{\pi}_a(x)$), together with conditional mutual information
  `Papers.arxiv_2609_20789.condMutualInfo` ($I(X; Y \mid A)$).
* Theorem 5.1: exact envelope identities
  $V_{\chi^2}(P, k) = I_{\chi^2}(X; Y)$ and $V_{\mathrm{KL}}(P, k) = I(X; Y)$, attainment by
  `literalCritic R`, closed-form Pearson and KL regret formulas, and exact zero-regret
  posterior sufficiency characterizations ($\pi_y = \bar{\pi}_{g(y)}$ on support).
* Section 5 worked nuisance-bit example (`Papers.arxiv_2609_20789.nuisanceBitChannel`):
  $Y = (X, U)$ with independent fair bits $X, U$, comparing literal agreement, nuisance-removing
  projection $g(x, u) = x$, constant annotations, and bijective annotations.
* Section 5.1: critic garbling monotonicity
  $u_\bullet(c_{h \circ g}; P, k) \le u_\bullet(c_g; P, k)$, worker garbling bounds
  $u_\bullet(d; P, k_\sigma) \le V_\bullet(P, k_\sigma) \le V_\bullet(P, w_1)$, and global and Nash
  optimality of truth plus any truth-optimal critic under replication.

## Source correspondence

* Section 5 (`\label{sec:information-incentives}`,
  `sections/information-and-incentives.tex` lines 6–120): `pearsonEnvelope`, `klEnvelope`,
  `pearsonRegret`, `klRegret`, `reportPosterior`, `annotationPosterior`, `condMutualInfo`,
  `pearsonEnvelope_eq`, `klEnvelope_eq`, `pearsonScore_literalCritic`, `klScore_literalCritic`,
  `pearsonRegret_literalCritic`, `klRegret_literalCritic`, `pearsonRegret_annotationCritic`,
  `klRegret_annotationCritic`, `pearsonRegret_annotationCritic_eq_zero_iff`,
  `klRegret_annotationCritic_eq_zero_iff`, and the `nuisanceBitChannel` worked examples.
* Section 5.1 (`\label{cor:truthful-replication}`,
  `sections/information-and-incentives.tex` lines 121–155):
  `pearsonScore_comp_le`, `klScore_comp_le`, `pearsonScore_reportedChannel_le`,
  `klScore_reportedChannel_le`, `truthful_replication_pearson_global`,
  `truthful_replication_kl_global`, `truthful_replication_pearson_nash_worker`,
  `truthful_replication_pearson_nash_critic`, `truthful_replication_kl_nash_worker`,
  `truthful_replication_kl_nash_critic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_20789

open scoped BigOperators ENNReal

section EnvelopeAndPosteriorDefs

variable {X R B : Type*}

/-- Pearson value envelope (`Section 5`): $V_{\chi^2}(P, k) := \sup_c u_{\chi^2}(c; P, k)$. -/
noncomputable def pearsonEnvelope (P : PMF X) (k : X → PMF R) : ℝ :=
  ⨆ c : R × R → Bool, pearsonScore c P k

/-- Definitional unfolding of `pearsonEnvelope`. -/
theorem pearsonEnvelope_def (P : PMF X) (k : X → PMF R) :
    pearsonEnvelope P k = ⨆ c : R × R → Bool, pearsonScore c P k :=
  rfl

/-- KL value envelope (`Section 5`): $V_{\mathrm{KL}}(P, k) := \sup_c u_{\mathrm{KL}}(c; P, k)$. -/
noncomputable def klEnvelope (P : PMF X) (k : X → PMF R) : ℝ :=
  ⨆ c : R × R → Bool, klScore c P k

/-- Definitional unfolding of `klEnvelope`. -/
theorem klEnvelope_def (P : PMF X) (k : X → PMF R) :
    klEnvelope P k = ⨆ c : R × R → Bool, klScore c P k :=
  rfl

/-- Pearson critic regret (`Section 5`):
$r_{\chi^2}(c; P, k) := V_{\chi^2}(P, k) - u_{\chi^2}(c; P, k)$. -/
noncomputable def pearsonRegret (c : R × R → Bool)
    (P : PMF X) (k : X → PMF R) : ℝ :=
  pearsonEnvelope P k - pearsonScore c P k

/-- Definitional unfolding of `pearsonRegret`. -/
theorem pearsonRegret_def (c : R × R → Bool)
    (P : PMF X) (k : X → PMF R) :
    pearsonRegret c P k = pearsonEnvelope P k - pearsonScore c P k :=
  rfl

/-- KL critic regret (`Section 5`):
$r_{\mathrm{KL}}(c; P, k) := V_{\mathrm{KL}}(P, k) - u_{\mathrm{KL}}(c; P, k)$. -/
noncomputable def klRegret (c : R × R → Bool)
    (P : PMF X) (k : X → PMF R) : ℝ :=
  klEnvelope P k - klScore c P k

/-- Definitional unfolding of `klRegret`. -/
theorem klRegret_def (c : R × R → Bool)
    (P : PMF X) (k : X → PMF R) :
    klRegret c P k = klEnvelope P k - klScore c P k :=
  rfl

/-- Posterior task distribution given raw report `y` (`Section 5`):
$\pi_y(x) := \Pr(X = x \mid Y = y)$. -/
noncomputable def reportPosterior (P : PMF X) (k : X → PMF R) (y : R) (x : X) : ℝ :=
  (jointTaskReturn P k (x, y)).toReal / ((jointTaskReturn P k).map Prod.snd y).toReal

/-- Definitional unfolding of `reportPosterior`. -/
theorem reportPosterior_def (P : PMF X) (k : X → PMF R) (y : R) (x : X) :
    reportPosterior P k y x =
      (jointTaskReturn P k (x, y)).toReal / ((jointTaskReturn P k).map Prod.snd y).toReal :=
  rfl

/-- Posterior task distribution given annotation `a = g(y)` (`Section 5`):
$\bar{\pi}_a(x) := \Pr(X = x \mid A = a)$. -/
noncomputable def annotationPosterior (P : PMF X) (k : X → PMF R) (g : R → B)
    (a : B) (x : X) : ℝ :=
  (jointTaskReturn P (fun x' ↦ (k x').map g) (x, a)).toReal /
    ((jointTaskReturn P (fun x' ↦ (k x').map g)).map Prod.snd a).toReal

/-- Definitional unfolding of `annotationPosterior`. -/
theorem annotationPosterior_def (P : PMF X) (k : X → PMF R) (g : R → B) (a : B) (x : X) :
    annotationPosterior P k g a x =
      (jointTaskReturn P (fun x' ↦ (k x').map g) (x, a)).toReal /
        ((jointTaskReturn P (fun x' ↦ (k x').map g)).map Prod.snd a).toReal :=
  rfl

/-- Conditional mutual information $I(X; Y \mid A)$ for $A = g(Y)$ (`Section 5`):
$$I(X; Y \mid A) := \sum_{y : p_Y(y) > 0} p_Y(y)
  \sum_{x} \pi_y(x) \log \frac{\pi_y(x)}{\bar{\pi}_{g(y)}(x)}.$$ -/
noncomputable def condMutualInfo [Fintype X] [Fintype R] (P : PMF X) (k : X → PMF R)
    (g : R → B) : ℝ :=
  ∑ y : R,
    if 0 < ((jointTaskReturn P k).map Prod.snd y).toReal then
      ((jointTaskReturn P k).map Prod.snd y).toReal *
        ∑ x : X, reportPosterior P k y x *
          Real.log (reportPosterior P k y x / annotationPosterior P k g (g y) x)
    else 0

/-- Definitional unfolding of `condMutualInfo`. -/
theorem condMutualInfo_def [Fintype X] [Fintype R] (P : PMF X) (k : X → PMF R)
    (g : R → B) :
    condMutualInfo P k g =
      ∑ y : R,
        if 0 < ((jointTaskReturn P k).map Prod.snd y).toReal then
          ((jointTaskReturn P k).map Prod.snd y).toReal *
            ∑ x : X, reportPosterior P k y x *
              Real.log (reportPosterior P k y x / annotationPosterior P k g (g y) x)
        else 0 :=
  rfl

end EnvelopeAndPosteriorDefs

section EnvelopesRegretAndSufficiency

variable {X R B : Type*}

private lemma map_id_eq_self (μ : PMF R) : μ.map id = μ := by
  ext y
  rw [PMF.map_apply, tsum_eq_single y]
  · simp
  · intro x hx
    simp [hx.symm]

private lemma jointTaskReturn_map_id (P : PMF X) (k : X → PMF R) :
    (jointTaskReturn P fun x ↦ (k x).map id) = jointTaskReturn P k := by
  simp_rw [map_id_eq_self]

private lemma map_jointTaskReturn_eq (P : PMF X) (k : X → PMF R) (g : R → B) :
    ((jointTaskReturn P k).map fun q ↦ (q.1, g q.2)) =
      jointTaskReturn P fun x ↦ (k x).map g := by
  rw [jointTaskReturn_def, jointTaskReturn_def, PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp, PMF.map_comp]
  rfl

/-- Pearson value envelope identity (`\label{thm:information-regret}`, `V_chiSquared_eq`):
$V_{\chi^2}(P, k) = I_{\chi^2}(X; Y)$. -/
theorem pearsonEnvelope_eq [Fintype X] [Fintype R]
    (P : PMF X) (k : X → PMF R) :
    pearsonEnvelope P k = pearsonMutualInfo (jointTaskReturn P k) := by
  classical
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun c ↦ ?_
    by_cases hc : IsEquivCritic c
    · obtain ⟨n, g, _, rfl⟩ := exists_fin_annotation_of_isEquivCritic hc
      rw [pearsonScore_annotationCritic, ← map_jointTaskReturn_eq]
      exact pearsonMutualInfo_map_snd_le (jointTaskReturn P k) g
    · rw [pearsonScore_of_not_isEquivCritic hc]
      exact pearsonMutualInfo_nonneg (jointTaskReturn P k)
  · calc pearsonMutualInfo (jointTaskReturn P k)
        = pearsonScore (literalCritic R) P k := by
          have hlit : literalCritic R = annotationCritic id := rfl
          rw [hlit, pearsonScore_annotationCritic, jointTaskReturn_map_id]
      _ ≤ pearsonEnvelope P k :=
          le_ciSup (f := fun c ↦ pearsonScore c P k)
            (Set.Finite.bddAbove (Set.finite_range _)) (literalCritic R)

/-- KL value envelope identity (`\label{thm:information-regret}`, `V_KL_eq`):
$V_{\mathrm{KL}}(P, k) = I(X; Y)$. -/
theorem klEnvelope_eq [Fintype X] [Fintype R]
    (P : PMF X) (k : X → PMF R) :
    klEnvelope P k = shannonMutualInfo (jointTaskReturn P k) := by
  classical
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun c ↦ ?_
    by_cases hc : IsEquivCritic c
    · obtain ⟨n, g, _, rfl⟩ := exists_fin_annotation_of_isEquivCritic hc
      rw [klScore_annotationCritic, ← map_jointTaskReturn_eq]
      exact shannonMutualInfo_map_snd_le (jointTaskReturn P k) g
    · rw [klScore_of_not_isEquivCritic hc]
      exact shannonMutualInfo_nonneg (jointTaskReturn P k)
  · calc shannonMutualInfo (jointTaskReturn P k)
        = klScore (literalCritic R) P k := by
          have hlit : literalCritic R = annotationCritic id := rfl
          rw [hlit, klScore_annotationCritic, jointTaskReturn_map_id]
      _ ≤ klEnvelope P k :=
          le_ciSup (f := fun c ↦ klScore c P k)
            (Set.Finite.bddAbove (Set.finite_range _)) (literalCritic R)

/-- Literal agreement attains the Pearson value envelope (`\label{thm:information-regret}`,
`chiSquared_literal_optimal`): $u_{\chi^2}(c_{\mathrm{id}}; P, k) = V_{\chi^2}(P, k)$. -/
theorem pearsonScore_literalCritic [Finite X] [Finite R] [DecidableEq R]
    (P : PMF X) (k : X → PMF R) :
    pearsonScore (literalCritic R) P k = pearsonEnvelope P k := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  have hlit : literalCritic R = annotationCritic id := rfl
  rw [hlit, pearsonScore_annotationCritic, jointTaskReturn_map_id, pearsonEnvelope_eq]

/-- Literal agreement attains the KL value envelope (`\label{thm:information-regret}`,
`kl_literal_optimal`): $u_{\mathrm{KL}}(c_{\mathrm{id}}; P, k) = V_{\mathrm{KL}}(P, k)$. -/
theorem klScore_literalCritic [Finite X] [Finite R] [DecidableEq R]
    (P : PMF X) (k : X → PMF R) :
    klScore (literalCritic R) P k = klEnvelope P k := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  have hlit : literalCritic R = annotationCritic id := rfl
  rw [hlit, klScore_annotationCritic, jointTaskReturn_map_id, klEnvelope_eq]

/-- Literal agreement incurs zero Pearson regret. -/
@[simp, grind =]
theorem pearsonRegret_literalCritic [Finite X] [Finite R] [DecidableEq R]
    (P : PMF X) (k : X → PMF R) :
    pearsonRegret (literalCritic R) P k = 0 := by
  rw [pearsonRegret_def, pearsonScore_literalCritic, sub_self]

/-- Literal agreement incurs zero KL regret. -/
@[simp, grind =]
theorem klRegret_literalCritic [Finite X] [Finite R] [DecidableEq R]
    (P : PMF X) (k : X → PMF R) :
    klRegret (literalCritic R) P k = 0 := by
  rw [klRegret_def, klScore_literalCritic, sub_self]

/-- Mutual information difference identity for Pearson regret. -/
theorem pearsonRegret_annotationCritic_eq_sub [Fintype X] [Fintype R] [Fintype B]
    [DecidableEq B] (P : PMF X) (k : X → PMF R) (g : R → B) :
    pearsonRegret (annotationCritic g) P k =
      pearsonMutualInfo (jointTaskReturn P k) -
        pearsonMutualInfo (jointTaskReturn P fun x ↦ (k x).map g) := by
  rw [pearsonRegret_def, pearsonEnvelope_eq, pearsonScore_annotationCritic]

/-- Mutual information difference identity for KL regret. -/
theorem klRegret_annotationCritic_eq_sub [Fintype X] [Fintype R] [Fintype B]
    [DecidableEq B] (P : PMF X) (k : X → PMF R) (g : R → B) :
    klRegret (annotationCritic g) P k =
      shannonMutualInfo (jointTaskReturn P k) -
        shannonMutualInfo (jointTaskReturn P fun x ↦ (k x).map g) := by
  rw [klRegret_def, klEnvelope_eq, klScore_annotationCritic]

private lemma sum_fiber_jointTaskReturn [Fintype R] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (g : R → B) (x : X) (a : B) :
    (∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a), (jointTaskReturn P k (x, y)).toReal) =
      (jointTaskReturn P (fun x' ↦ (k x').map g) (x, a)).toReal := by
  simp_rw [jointTaskReturn_apply, ENNReal.toReal_mul, ← Finset.mul_sum]
  congr 1
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _), Finset.sum_filter,
    ENNReal.toReal_sum fun y _ ↦ by
      split_ifs
      · exact (k x).apply_ne_top y
      · exact ENNReal.zero_ne_top]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : g y = a <;> simp [h, Ne.symm]

private lemma sum_fiber_marginal [Finite X] [Fintype R] [Finite B] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (g : R → B) (a : B) :
    (∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
        ((jointTaskReturn P k).map Prod.snd y).toReal) =
      ((jointTaskReturn P (fun x' ↦ (k x').map g)).map Prod.snd a).toReal := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite B
  simp_rw [snd_toReal_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ sum_fiber_jointTaskReturn P k g x a

/-- Explicit posterior squared-difference formula for Pearson regret
(`\label{thm:information-regret}`, `r_chiSquared_annotation`):
$$r_{\chi^2}(c_g; P, k) =
  \sum_{y : p_Y(y) > 0} p_Y(y)
    \sum_{x : P(x) > 0} \frac{(\pi_y(x) - \bar{\pi}_{g(y)}(x))^2}{P(x)}.$$ -/
theorem pearsonRegret_annotationCritic [Fintype X] [Fintype R] [Finite B]
    [DecidableEq B] (P : PMF X) (k : X → PMF R) (g : R → B) :
    pearsonRegret (annotationCritic g) P k =
      ∑ y : R,
        if 0 < ((jointTaskReturn P k).map Prod.snd y).toReal then
          ((jointTaskReturn P k).map Prod.snd y).toReal *
            ∑ x : X,
              if 0 < (P x).toReal then
                (reportPosterior P k y x - annotationPosterior P k g (g y) x) ^ 2 / (P x).toReal
              else 0
        else 0 := by
  classical
  let _ := Fintype.ofFinite B
  let lawXY := jointTaskReturn P k
  let lawXA := jointTaskReturn P fun x ↦ (k x).map g
  let pY : R → ℝ := fun y ↦ (lawXY.map Prod.snd y).toReal
  let pA : B → ℝ := fun a ↦ (lawXA.map Prod.snd a).toReal
  have hpY_nn : ∀ y, 0 ≤ pY y := fun _ ↦ ENNReal.toReal_nonneg
  have hpA_nn : ∀ a, 0 ≤ pA a := fun _ ↦ ENNReal.toReal_nonneg
  have hp_nn : ∀ x, 0 ≤ (P x).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hfiber_sum : ∀ (a : B) (x : X), 0 < (P x).toReal → 0 < pA a →
      (∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
        if 0 < pY y then
          pY y * ((reportPosterior P k y x - annotationPosterior P k g a x) ^ 2 / (P x).toReal)
        else 0) =
      (∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
        if 0 < pY y then (lawXY (x, y)).toReal ^ 2 / ((P x).toReal * pY y) else 0) -
      (lawXA (x, a)).toReal ^ 2 / ((P x).toReal * pA a) := by
    intro a x hx ha
    have hx0 : (P x).toReal ≠ 0 := hx.ne'
    have ha0 : pA a ≠ 0 := ha.ne'
    have hpy : ∀ y, reportPosterior P k y x = (lawXY (x, y)).toReal / pY y := fun _ ↦ rfl
    have hpiA : annotationPosterior P k g a x = (lawXA (x, a)).toReal / pA a := rfl
    have hident : ∀ y : R,
        (if 0 < pY y then
          pY y * ((reportPosterior P k y x - annotationPosterior P k g a x) ^ 2 / (P x).toReal)
        else 0) =
        (if 0 < pY y then (lawXY (x, y)).toReal ^ 2 / ((P x).toReal * pY y) else 0) -
          (2 * (lawXA (x, a)).toReal / ((P x).toReal * pA a)) * (lawXY (x, y)).toReal +
          ((lawXA (x, a)).toReal ^ 2 / ((P x).toReal * pA a ^ 2)) * pY y := by
      intro y
      by_cases hy : 0 < pY y
      · rw [ite_eq_left hy, ite_eq_left hy, hpy y, hpiA]
        have hy0 : pY y ≠ 0 := hy.ne'
        field_simp
        ring
      · have hy0 : pY y = 0 := le_antisymm (not_lt.mp hy) (hpY_nn y)
        have hxy0 : (lawXY (x, y)).toReal = 0 := apply_toReal_eq_zero_of_snd hy0 x
        simp [hy0, hxy0]
    simp_rw [hident, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_fiber_jointTaskReturn P k g x a, sum_fiber_marginal P k g a]
    change _ - (2 * (lawXA (x, a)).toReal / ((P x).toReal * pA a)) * (lawXA (x, a)).toReal +
      ((lawXA (x, a)).toReal ^ 2 / ((P x).toReal * pA a ^ 2)) * pA a = _
    field_simp
    have hsum_comm : (∑ y with g y = a,
        if 0 < pY y then (lawXY (x, y)).toReal ^ 2 / (pY y * (P x).toReal) else 0) =
        ∑ y with g y = a,
        if 0 < pY y then (lawXY (x, y)).toReal ^ 2 / ((P x).toReal * pY y) else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by rw [mul_comm (pY y)]
    rw [hsum_comm]
    ring
  rw [pearsonRegret_annotationCritic_eq_sub, pearsonMutualInfo_eq_sum_pos,
    pearsonMutualInfo_eq_sum_pos]
  have hXY_eq : (∑ x : X, ∑ y : R,
      if 0 < (lawXY.map Prod.fst x).toReal * pY y then
        (lawXY (x, y)).toReal ^ 2 / ((lawXY.map Prod.fst x).toReal * pY y)
      else 0) =
      ∑ x : X, if 0 < (P x).toReal then
        ∑ a : B, if 0 < pA a then
          ∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
            if 0 < pY y then (lawXY (x, y)).toReal ^ 2 / ((P x).toReal * pY y) else 0
        else 0
      else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [jointTaskReturn_fst_toReal P k x]
    by_cases hx : 0 < (P x).toReal
    · rw [ite_eq_left hx, ← Finset.sum_fiberwise Finset.univ g]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : 0 < pA a
      · rw [ite_eq_left ha]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : 0 < pY y
        · rw [ite_eq_left (mul_pos hx hy), ite_eq_left hy]
        · have hy0 : pY y = 0 := le_antisymm (not_lt.mp hy) (hpY_nn y)
          rw [ite_eq_right (by simp [hy0]), ite_eq_right hy]
      · rw [ite_eq_right ha]
        have ha0 : pA a = 0 := le_antisymm (not_lt.mp ha) (hpA_nn a)
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hle : pY y ≤ pA a := by
          dsimp only [pA]
          rw [← sum_fiber_marginal P k g a]
          exact Finset.single_le_sum
            (f := fun y' ↦ ((jointTaskReturn P k).map Prod.snd y').toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) hy
        have hy0 : pY y = 0 := le_antisymm (hle.trans_eq ha0) (hpY_nn y)
        have hzero : (P x).toReal * pY y = 0 := mul_eq_zero_of_right _ hy0
        rw [ite_eq_right hzero.not_gt]
    · rw [ite_eq_right hx]
      have hx0 : (P x).toReal = 0 := le_antisymm (not_lt.mp hx) (hp_nn x)
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [ite_eq_right (by simp [hx0])]
  have hXA_eq : (∑ x : X, ∑ a : B,
      if 0 < (lawXA.map Prod.fst x).toReal * pA a then
        (lawXA (x, a)).toReal ^ 2 / ((lawXA.map Prod.fst x).toReal * pA a)
      else 0) =
      ∑ x : X, if 0 < (P x).toReal then
        ∑ a : B, if 0 < pA a then
          (lawXA (x, a)).toReal ^ 2 / ((P x).toReal * pA a)
        else 0
      else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [jointTaskReturn_fst_toReal P (fun x' ↦ (k x').map g) x]
    by_cases hx : 0 < (P x).toReal
    · rw [ite_eq_left hx]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : 0 < pA a
      · rw [ite_eq_left (mul_pos hx ha), ite_eq_left ha]
      · have ha0 : pA a = 0 := le_antisymm (not_lt.mp ha) (hpA_nn a)
        rw [ite_eq_right (by simp [ha0]), ite_eq_right ha]
    · rw [ite_eq_right hx]
      have hx0 : (P x).toReal = 0 := le_antisymm (not_lt.mp hx) (hp_nn x)
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [ite_eq_right (by simp [hx0])]
  have hsub1 : (∑ x : X, ∑ y : R,
      if 0 < (lawXY.map Prod.fst x).toReal * pY y then
        (lawXY (x, y)).toReal ^ 2 / ((lawXY.map Prod.fst x).toReal * pY y)
      else 0) - 1 -
      ((∑ x : X, ∑ a : B,
        if 0 < (lawXA.map Prod.fst x).toReal * pA a then
          (lawXA (x, a)).toReal ^ 2 / ((lawXA.map Prod.fst x).toReal * pA a)
        else 0) - 1) =
      (∑ x : X, ∑ y : R,
        if 0 < (lawXY.map Prod.fst x).toReal * pY y then
          (lawXY (x, y)).toReal ^ 2 / ((lawXY.map Prod.fst x).toReal * pY y)
        else 0) -
      (∑ x : X, ∑ a : B,
        if 0 < (lawXA.map Prod.fst x).toReal * pA a then
          (lawXA (x, a)).toReal ^ 2 / ((lawXA.map Prod.fst x).toReal * pA a)
        else 0) := by ring
  rw [hsub1, hXY_eq, hXA_eq, ← Finset.sum_sub_distrib]
  have hrhs : (∑ y : R,
      if 0 < pY y then
        pY y * ∑ x : X, if 0 < (P x).toReal then
          (reportPosterior P k y x - annotationPosterior P k g (g y) x) ^ 2 / (P x).toReal
        else 0
      else 0) =
      ∑ x : X, (if 0 < (P x).toReal then
        (∑ a : B, if 0 < pA a then
          ∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
            if 0 < pY y then (lawXY (x, y)).toReal ^ 2 / ((P x).toReal * pY y) else 0
        else 0) -
        (∑ a : B, if 0 < pA a then
          (lawXA (x, a)).toReal ^ 2 / ((P x).toReal * pA a)
        else 0)
      else 0) := by
    have hdist : ∀ y : R,
        (if 0 < pY y then
          pY y * ∑ x : X, if 0 < (P x).toReal then
            (reportPosterior P k y x - annotationPosterior P k g (g y) x) ^ 2 / (P x).toReal
          else 0
        else 0) =
        ∑ x : X, if 0 < (P x).toReal then
          if 0 < pY y then
            pY y *
              ((reportPosterior P k y x - annotationPosterior P k g (g y) x) ^ 2 / (P x).toReal)
          else 0
        else 0 := by
      intro y
      by_cases hy : 0 < pY y
      · simp only [ite_eq_left hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
      · simp [hy]
    simp_rw [hdist]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : 0 < (P x).toReal
    · simp only [ite_eq_left hx]
      rw [← Finset.sum_fiberwise Finset.univ g, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : 0 < pA a
      · rw [ite_eq_left ha, ite_eq_left ha, ← hfiber_sum a x hx ha]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [(Finset.mem_filter.mp hy).2]
      · rw [ite_eq_right ha, ite_eq_right ha, sub_self]
        have ha0 : pA a = 0 := le_antisymm (not_lt.mp ha) (hpA_nn a)
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hle : pY y ≤ pA a := by
          dsimp only [pA]
          rw [← sum_fiber_marginal P k g a]
          exact Finset.single_le_sum
            (f := fun y' ↦ ((jointTaskReturn P k).map Prod.snd y').toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) hy
        have hy0 : pY y = 0 := le_antisymm (hle.trans_eq ha0) (hpY_nn y)
        rw [ite_eq_right hy0.not_gt]
    · simp [hx]
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-- Conditional mutual information identity for KL regret (`\label{thm:information-regret}`,
`r_KL_annotation`): $r_{\mathrm{KL}}(c_g; P, k) = I(X; Y \mid A)$. -/
theorem klRegret_annotationCritic [Fintype X] [Fintype R] [Finite B]
    [DecidableEq B] (P : PMF X) (k : X → PMF R) (g : R → B) :
    klRegret (annotationCritic g) P k = condMutualInfo P k g := by
  classical
  let _ := Fintype.ofFinite B
  let lawXY := jointTaskReturn P k
  let lawXA := jointTaskReturn P fun x ↦ (k x).map g
  let pY : R → ℝ := fun y ↦ (lawXY.map Prod.snd y).toReal
  let pA : B → ℝ := fun a ↦ (lawXA.map Prod.snd a).toReal
  have hpY_nn : ∀ y, 0 ≤ pY y := fun _ ↦ ENNReal.toReal_nonneg
  have hpA_nn : ∀ a, 0 ≤ pA a := fun _ ↦ ENNReal.toReal_nonneg
  have hp_nn : ∀ x, 0 ≤ (P x).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hpy : ∀ y x, reportPosterior P k y x = (lawXY (x, y)).toReal / pY y := fun _ _ ↦ rfl
  have hpiA : ∀ a x, annotationPosterior P k g a x = (lawXA (x, a)).toReal / pA a :=
    fun _ _ ↦ rfl
  rw [klRegret_annotationCritic_eq_sub, shannonMutualInfo_eq_sum_pos, shannonMutualInfo_eq_sum_pos,
    condMutualInfo_def]
  have hXY_eq : (∑ x : X, ∑ y : R,
      if 0 < (lawXY (x, y)).toReal then
        (lawXY (x, y)).toReal *
          Real.log ((lawXY (x, y)).toReal / ((lawXY.map Prod.fst x).toReal * pY y))
      else 0) =
      ∑ y : R, if 0 < pY y then
        pY y * ∑ x : X,
          if 0 < (lawXY (x, y)).toReal then
            reportPosterior P k y x *
              Real.log (reportPosterior P k y x / (P x).toReal)
          else 0
      else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : 0 < pY y
    · rw [ite_eq_left hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [jointTaskReturn_fst_toReal P k x]
      by_cases hxy : 0 < (lawXY (x, y)).toReal
      · rw [ite_eq_left hxy, ite_eq_left hxy, hpy y x]
        have hy0 : pY y ≠ 0 := hy.ne'
        have hx0 : (P x).toReal ≠ 0 :=
          (lt_of_lt_of_le hxy (apply_toReal_le_fst lawXY x y |>.trans_eq
            (jointTaskReturn_fst_toReal P k x))).ne'
        have hdiv : (lawXY (x, y)).toReal / pY y / (P x).toReal =
            (lawXY (x, y)).toReal / ((P x).toReal * pY y) := by
          field_simp
        rw [hdiv]
        field_simp
      · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]
    · rw [ite_eq_right hy]
      have hy0 : pY y = 0 := le_antisymm (not_lt.mp hy) (hpY_nn y)
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hxy0 : (lawXY (x, y)).toReal = 0 := apply_toReal_eq_zero_of_snd hy0 x
      rw [ite_eq_right hxy0.not_gt]
  have hXA_eq : (∑ x : X, ∑ a : B,
      if 0 < (lawXA (x, a)).toReal then
        (lawXA (x, a)).toReal *
          Real.log ((lawXA (x, a)).toReal / ((lawXA.map Prod.fst x).toReal * pA a))
      else 0) =
      ∑ y : R, if 0 < pY y then
        pY y * ∑ x : X,
          if 0 < (lawXY (x, y)).toReal then
            reportPosterior P k y x *
              Real.log (annotationPosterior P k g (g y) x / (P x).toReal)
          else 0
      else 0 := by
    have hlhs : (∑ x : X, ∑ a : B,
        if 0 < (lawXA (x, a)).toReal then
          (lawXA (x, a)).toReal *
            Real.log ((lawXA (x, a)).toReal / ((lawXA.map Prod.fst x).toReal * pA a))
        else 0) =
        ∑ a : B, ∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
          if 0 < pY y then
            pY y * ∑ x : X,
              if 0 < (lawXY (x, y)).toReal then
                reportPosterior P k y x *
                  Real.log (annotationPosterior P k g a x / (P x).toReal)
              else 0
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hswap : (∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
          if 0 < pY y then
            pY y * ∑ x : X,
              if 0 < (lawXY (x, y)).toReal then
                reportPosterior P k y x *
                  Real.log (annotationPosterior P k g a x / (P x).toReal)
              else 0
          else 0) =
          ∑ x : X, ∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
            if 0 < (lawXY (x, y)).toReal then
              (lawXY (x, y)).toReal *
                Real.log (annotationPosterior P k g a x / (P x).toReal)
            else 0 := by
        have hterm : ∀ y : R,
            (if 0 < pY y then
              pY y * ∑ x : X,
                if 0 < (lawXY (x, y)).toReal then
                  reportPosterior P k y x *
                    Real.log (annotationPosterior P k g a x / (P x).toReal)
                else 0
            else 0) =
            ∑ x : X,
              if 0 < (lawXY (x, y)).toReal then
                (lawXY (x, y)).toReal *
                  Real.log (annotationPosterior P k g a x / (P x).toReal)
              else 0 := by
          intro y
          by_cases hy : 0 < pY y
          · rw [ite_eq_left hy, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hxy : 0 < (lawXY (x, y)).toReal
            · rw [ite_eq_left hxy, ite_eq_left hxy, hpy y x]
              have hy0 : pY y ≠ 0 := hy.ne'
              field_simp
            · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]
          · rw [ite_eq_right hy]
            have hy0 : pY y = 0 := le_antisymm (not_lt.mp hy) (hpY_nn y)
            symm
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            have hxy0 : (lawXY (x, y)).toReal = 0 := apply_toReal_eq_zero_of_snd hy0 x
            rw [ite_eq_right hxy0.not_gt]
        simp_rw [hterm]
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [jointTaskReturn_fst_toReal P (fun x' ↦ (k x').map g) x]
      by_cases hxa : 0 < (lawXA (x, a)).toReal
      · rw [ite_eq_left hxa]
        have ha0 : pA a ≠ 0 := (lt_of_lt_of_le hxa (apply_toReal_le_snd lawXA x a)).ne'
        have hx0 : (P x).toReal ≠ 0 :=
          (lt_of_lt_of_le hxa (apply_toReal_le_fst lawXA x a |>.trans_eq
            (jointTaskReturn_fst_toReal P (fun x' ↦ (k x').map g) x))).ne'
        have hconst : ∀ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
            (if 0 < (lawXY (x, y)).toReal then
              (lawXY (x, y)).toReal *
                Real.log (annotationPosterior P k g a x / (P x).toReal)
            else 0) =
            (if 0 < (lawXY (x, y)).toReal then (lawXY (x, y)).toReal else 0) *
              Real.log ((lawXA (x, a)).toReal / ((P x).toReal * pA a)) := by
          intro y _
          rw [hpiA a x]
          have hdiv : (lawXA (x, a)).toReal / pA a / (P x).toReal =
              (lawXA (x, a)).toReal / ((P x).toReal * pA a) := by
            field_simp
          rw [hdiv]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
        congr 1
        have hpos_sum : (∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
            if 0 < (lawXY (x, y)).toReal then (lawXY (x, y)).toReal else 0) =
            ∑ y ∈ Finset.univ.filter (fun y : R ↦ g y = a), (lawXY (x, y)).toReal := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hxy : 0 < (lawXY (x, y)).toReal
          · exact ite_eq_left hxy
          · have hxy0 : (lawXY (x, y)).toReal = 0 :=
              le_antisymm (not_lt.mp hxy) ENNReal.toReal_nonneg
            rw [ite_eq_right hxy, hxy0]
        rw [hpos_sum]
        dsimp only [lawXY, lawXA]
        rw [sum_fiber_jointTaskReturn P k g x a]
      · rw [ite_eq_right hxa]
        have hxa0 : (lawXA (x, a)).toReal = 0 :=
          le_antisymm (not_lt.mp hxa) ENNReal.toReal_nonneg
        symm
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hle : (lawXY (x, y)).toReal ≤ (lawXA (x, a)).toReal := by
          dsimp only [lawXY, lawXA]
          rw [← sum_fiber_jointTaskReturn P k g x a]
          exact Finset.single_le_sum
            (f := fun y' ↦ (jointTaskReturn P k (x, y')).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) hy
        have hxy0 : (lawXY (x, y)).toReal = 0 :=
          le_antisymm (hle.trans_eq hxa0) ENNReal.toReal_nonneg
        rw [ite_eq_right hxy0.not_gt]
    rw [hlhs, ← Finset.sum_fiberwise Finset.univ g]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    rw [(Finset.mem_filter.mp hy).2]
  rw [hXY_eq, hXA_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : 0 < pY y
  · have hy' : 0 < ((jointTaskReturn P k).map Prod.snd y).toReal := hy
    rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy', ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (pY y * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    by_cases hxy : 0 < (lawXY (x, y)).toReal
    · rw [ite_eq_left hxy, ite_eq_left hxy, ← mul_sub]
      have hxpos : 0 < (P x).toReal :=
        lt_of_lt_of_le hxy (apply_toReal_le_fst lawXY x y |>.trans_eq
          (jointTaskReturn_fst_toReal P k x))
      have ha : y ∈ Finset.univ.filter (fun z : R ↦ g z = g y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hapos : 0 < pA (g y) := by
        refine lt_of_lt_of_le hy ?_
        dsimp only [pA]
        rw [← sum_fiber_marginal P k g (g y)]
        exact Finset.single_le_sum
          (f := fun y' ↦ ((jointTaskReturn P k).map Prod.snd y').toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) ha
      have hxa : 0 < (lawXA (x, g y)).toReal := by
        refine lt_of_lt_of_le hxy ?_
        dsimp only [lawXY, lawXA]
        rw [← sum_fiber_jointTaskReturn P k g x (g y)]
        exact Finset.single_le_sum
          (f := fun y' ↦ (jointTaskReturn P k (x, y')).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) ha
      have h1 : 0 < reportPosterior P k y x / (P x).toReal := by
        rw [reportPosterior_def]
        positivity
      have h2 : 0 < annotationPosterior P k g (g y) x / (P x).toReal := by
        rw [annotationPosterior_def]
        positivity
      rw [← Real.log_div h1.ne' h2.ne']
      congr 2
      field_simp [hxpos.ne']
    · have hxy0 : (lawXY (x, y)).toReal = 0 :=
        le_antisymm (not_lt.mp hxy) ENNReal.toReal_nonneg
      have hpi0 : reportPosterior P k y x = 0 := by
        rw [reportPosterior_def, hxy0, zero_div]
      simp [hxy, hpi0]
  · have hy' : ¬ 0 < ((jointTaskReturn P k).map Prod.snd y).toReal := hy
    rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy', sub_self]

private lemma sum_reportPosterior_eq_one [Fintype X] [Finite R]
    (P : PMF X) (k : X → PMF R) {y : R}
    (hy : 0 < ((jointTaskReturn P k).map Prod.snd y).toReal) :
    (∑ x : X, reportPosterior P k y x) = 1 := by
  simp_rw [reportPosterior_def, ← Finset.sum_div, ← snd_toReal_eq_sum]
  exact div_self hy.ne'

private lemma sum_annotationPosterior_eq_one [Fintype X] [Finite B]
    (P : PMF X) (k : X → PMF R) (g : R → B) {a : B}
    (ha : 0 < ((jointTaskReturn P fun x ↦ (k x).map g).map Prod.snd a).toReal) :
    (∑ x : X, annotationPosterior P k g a x) = 1 := by
  simp_rw [annotationPosterior_def, ← Finset.sum_div, ← snd_toReal_eq_sum]
  exact div_self ha.ne'

private lemma reportPosterior_nonneg (P : PMF X) (k : X → PMF R) (y : R) (x : X) :
    0 ≤ reportPosterior P k y x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma annotationPosterior_nonneg (P : PMF X) (k : X → PMF R) (g : R → B) (a : B) (x : X) :
    0 ≤ annotationPosterior P k g a x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma klTerm_nonneg_and_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ u * Real.log (u / v) + v - u ∧
      (u * Real.log (u / v) + v - u = 0 ↔ u = v) := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp only [zero_mul, zero_div, Real.log_zero, zero_add, sub_zero]
    exact ⟨hv.le, ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩⟩
  · have hdiv_pos : 0 < v / u := div_pos hv hupos
    have hlog : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hneg_log : Real.log (v / u) = -Real.log (u / v) := by
      rw [Real.log_div hv.ne' hupos.ne', Real.log_div hupos.ne' hv.ne']
      ring
    have hge : 0 ≤ u * Real.log (u / v) + v - u := by
      have hmul := mul_le_mul_of_nonneg_left hlog hu
      rw [hneg_log] at hmul
      have h1 : u * (v / u - 1) = v - u := by
        field_simp [hupos.ne']
      linarith
    refine ⟨hge, ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
    · have hlog_eq : Real.log (v / u) = v / u - 1 := by
        have hsub : v - u = u * (v / u - 1) := by field_simp [hupos.ne']
        nlinarith [mul_left_cancel₀ hupos.ne' (show u * Real.log (v / u) = u * (v / u - 1) by
          rw [hneg_log]
          linarith)]
      have hvu1 : v / u = 1 := by
        by_contra hne
        exact absurd hlog_eq (Real.log_lt_sub_one_of_pos hdiv_pos hne).ne
      exact ((div_eq_one_iff_eq hupos.ne').mp hvu1).symm
    · subst heq
      simp

private lemma kl_fiber_nonneg_and_eq_zero_iff [Fintype X] [Finite R] [Finite B]
    (P : PMF X) (k : X → PMF R) (g : R → B) {y : R}
    (hy : 0 < ((jointTaskReturn P k).map Prod.snd y).toReal) :
    0 ≤ (∑ x : X, reportPosterior P k y x *
        Real.log (reportPosterior P k y x / annotationPosterior P k g (g y) x)) ∧
      ((∑ x : X, reportPosterior P k y x *
          Real.log (reportPosterior P k y x / annotationPosterior P k g (g y) x)) = 0 ↔
        reportPosterior P k y = annotationPosterior P k g (g y)) := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite B
  let lawXY := jointTaskReturn P k
  let lawXA := jointTaskReturn P fun x ↦ (k x).map g
  have hmem : y ∈ Finset.univ.filter (fun z : R ↦ g z = g y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have ha_pos : 0 < (lawXA.map Prod.snd (g y)).toReal := by
    refine lt_of_lt_of_le hy ?_
    dsimp only [lawXA]
    rw [← sum_fiber_marginal P k g (g y)]
    exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hmem
  have himp : ∀ x : X,
      annotationPosterior P k g (g y) x = 0 → reportPosterior P k y x = 0 := by
    intro x ha0
    rw [annotationPosterior_def, div_eq_zero_iff] at ha0
    rcases ha0 with hxa0 | ha_zero
    · have hxy_le : (lawXY (x, y)).toReal ≤ (lawXA (x, g y)).toReal := by
        dsimp only [lawXY, lawXA]
        rw [← sum_fiber_jointTaskReturn P k g x (g y)]
        exact Finset.single_le_sum
          (f := fun y' ↦ (jointTaskReturn P k (x, y')).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) hmem
      have hxy0 : (lawXY (x, y)).toReal = 0 :=
        le_antisymm (hxy_le.trans_eq hxa0) ENNReal.toReal_nonneg
      rw [reportPosterior_def, hxy0, zero_div]
    · exact absurd ha_zero ha_pos.ne'
  let f : X → ℝ := fun x ↦
    if annotationPosterior P k g (g y) x = 0 then 0
    else reportPosterior P k y x *
        Real.log (reportPosterior P k y x / annotationPosterior P k g (g y) x) +
      annotationPosterior P k g (g y) x - reportPosterior P k y x
  have hf_nn : ∀ x : X, 0 ≤ f x := by
    intro x
    dsimp only [f]
    split_ifs with ha0
    · exact le_rfl
    · have hapos : 0 < annotationPosterior P k g (g y) x :=
        lt_of_le_of_ne (annotationPosterior_nonneg P k g (g y) x) (Ne.symm ha0)
      exact (klTerm_nonneg_and_eq_zero_iff (reportPosterior_nonneg P k y x) hapos).1
  have hf_sum : (∑ x : X, f x) =
      ∑ x : X, reportPosterior P k y x *
        Real.log (reportPosterior P k y x / annotationPosterior P k g (g y) x) := by
    have hterm : ∀ x : X, f x =
        reportPosterior P k y x *
          Real.log (reportPosterior P k y x / annotationPosterior P k g (g y) x) +
        (annotationPosterior P k g (g y) x - reportPosterior P k y x) := by
      intro x
      dsimp only [f]
      split_ifs with ha0
      · have hy0 := himp x ha0
        simp [ha0, hy0]
      · ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_reportPosterior_eq_one P k hy, sum_annotationPosterior_eq_one P k g ha_pos, sub_self,
      add_zero]
  rw [← hf_sum]
  refine ⟨Finset.sum_nonneg (fun x _ ↦ hf_nn x), ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hf_nn x)]
  constructor
  · intro h
    ext x
    have hx := h x (Finset.mem_univ x)
    dsimp only [f] at hx
    split_ifs at hx with ha0
    · rw [himp x ha0, ha0]
    · have hapos : 0 < annotationPosterior P k g (g y) x :=
        lt_of_le_of_ne (annotationPosterior_nonneg P k g (g y) x) (Ne.symm ha0)
      exact (klTerm_nonneg_and_eq_zero_iff (reportPosterior_nonneg P k y x) hapos).2.mp hx
  · intro heq x _
    dsimp only [f]
    split_ifs with ha0
    · rfl
    · have hapos : 0 < annotationPosterior P k g (g y) x :=
        lt_of_le_of_ne (annotationPosterior_nonneg P k g (g y) x) (Ne.symm ha0)
      exact (klTerm_nonneg_and_eq_zero_iff (reportPosterior_nonneg P k y x) hapos).2.mpr
        (congr_fun heq x)

/-- Sufficiency characterization for zero Pearson regret (`\label{thm:information-regret}`,
`chiSquared_annotation_zero_iff`): for any annotation critic $c_g$,
$r_{\chi^2}(c_g; P, k) = 0 \iff \forall y,\; p_Y(y) > 0 \to \pi_y = \bar{\pi}_{g(y)}$. -/
theorem pearsonRegret_annotationCritic_eq_zero_iff [Finite X] [Finite R] [Finite B]
    [DecidableEq B] (P : PMF X) (k : X → PMF R) (g : R → B) :
    pearsonRegret (annotationCritic g) P k = 0 ↔
      ∀ y : R, 0 < ((jointTaskReturn P k).map Prod.snd y).toReal →
        reportPosterior P k y = annotationPosterior P k g (g y) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite B
  let lawXY := jointTaskReturn P k
  let lawXA := jointTaskReturn P fun x ↦ (k x).map g
  rw [pearsonRegret_annotationCritic]
  have hterm_nn : ∀ y : R,
      0 ≤ (if 0 < (lawXY.map Prod.snd y).toReal then
        (lawXY.map Prod.snd y).toReal *
          ∑ x : X,
            if 0 < (P x).toReal then
              (reportPosterior P k y x - annotationPosterior P k g (g y) x) ^ 2 / (P x).toReal
            else 0
      else 0) := by
    intro y
    split_ifs
    · refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun x _ ↦ ?_)
      split_ifs
      · positivity
      · exact le_rfl
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hterm_nn y)]
  constructor
  · intro h y hy
    have hterm := h y (Finset.mem_univ y)
    rw [ite_eq_left hy, mul_eq_zero] at hterm
    rcases hterm with hy0 | hsum0
    · exact absurd hy0 hy.ne'
    · have hinner_nn : ∀ x : X,
          0 ≤ (if 0 < (P x).toReal then
            (reportPosterior P k y x - annotationPosterior P k g (g y) x) ^ 2 / (P x).toReal
          else 0) := by
        intro x
        split_ifs
        · positivity
        · exact le_rfl
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hinner_nn x)] at hsum0
      ext x
      by_cases hx : 0 < (P x).toReal
      · have hxterm := hsum0 x (Finset.mem_univ x)
        rw [ite_eq_left hx, div_eq_zero_iff] at hxterm
        rcases hxterm with hsq0 | hx0
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        · exact absurd hx0 hx.ne'
      · have hx0 : (P x).toReal = 0 :=
          le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
        have hxy0 : (lawXY (x, y)).toReal = 0 := by
          refine apply_toReal_eq_zero_of_fst ?_ y
          dsimp only [lawXY]
          rw [jointTaskReturn_fst_toReal P k x, hx0]
        have hxa0 : (lawXA (x, g y)).toReal = 0 := by
          refine apply_toReal_eq_zero_of_fst ?_ (g y)
          dsimp only [lawXA]
          rw [jointTaskReturn_fst_toReal P (fun x' ↦ (k x').map g) x, hx0]
        rw [reportPosterior_def, annotationPosterior_def, hxy0, hxa0, zero_div, zero_div]
  · intro hsuff y _
    by_cases hy : 0 < (lawXY.map Prod.snd y).toReal
    · rw [ite_eq_left hy, hsuff y hy]
      simp
    · rw [ite_eq_right hy]

/-- Sufficiency characterization for zero KL regret (`\label{thm:information-regret}`,
`kl_annotation_zero_iff`): for any annotation critic $c_g$,
$r_{\mathrm{KL}}(c_g; P, k) = 0 \iff \forall y,\; p_Y(y) > 0 \to \pi_y = \bar{\pi}_{g(y)}$. -/
theorem klRegret_annotationCritic_eq_zero_iff [Finite X] [Finite R] [Finite B]
    [DecidableEq B] (P : PMF X) (k : X → PMF R) (g : R → B) :
    klRegret (annotationCritic g) P k = 0 ↔
      ∀ y : R, 0 < ((jointTaskReturn P k).map Prod.snd y).toReal →
        reportPosterior P k y = annotationPosterior P k g (g y) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite B
  let lawXY := jointTaskReturn P k
  rw [klRegret_annotationCritic, condMutualInfo_def]
  have hterm_nn : ∀ y : R,
      0 ≤ (if 0 < (lawXY.map Prod.snd y).toReal then
        (lawXY.map Prod.snd y).toReal *
          ∑ x : X, reportPosterior P k y x *
            Real.log (reportPosterior P k y x / annotationPosterior P k g (g y) x)
      else 0) := by
    intro y
    by_cases hy : 0 < (lawXY.map Prod.snd y).toReal
    · rw [ite_eq_left hy]
      exact mul_nonneg ENNReal.toReal_nonneg (kl_fiber_nonneg_and_eq_zero_iff P k g hy).1
    · rw [ite_eq_right hy]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hterm_nn y)]
  constructor
  · intro h y hy
    have hterm := h y (Finset.mem_univ y)
    rw [ite_eq_left hy, mul_eq_zero] at hterm
    rcases hterm with hy0 | hsum0
    · exact absurd hy0 hy.ne'
    · exact (kl_fiber_nonneg_and_eq_zero_iff P k g hy).2.mp hsum0
  · intro hsuff y _
    by_cases hy : 0 < (lawXY.map Prod.snd y).toReal
    · rw [ite_eq_left hy, (kl_fiber_nonneg_and_eq_zero_iff P k g hy).2.mpr (hsuff y hy), mul_zero]
    · rw [ite_eq_right hy]

end EnvelopesRegretAndSufficiency

section NuisanceBitExamples

variable {X R B : Type*}

/-- Section 5 worked example channel: given task bit `x : Bool` and independent fair nuisance
bit `u ~ Uniform(Bool)`, return the pair `(x, u) : Bool × Bool`. -/
noncomputable def nuisanceBitChannel (x : Bool) : PMF (Bool × Bool) :=
  (PMF.uniformFintype Bool).map fun u ↦ (x, u)

private lemma nuisanceBitChannel_apply_toReal (x a b : Bool) :
    (nuisanceBitChannel x (a, b)).toReal = if a = x then (1 / 2 : ℝ) else 0 := by
  rw [nuisanceBitChannel, PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
    Fintype.sum_bool]
  cases x <;> cases a <;> cases b <;> simp

private lemma jointTaskReturn_nuisance_apply_toReal (x a b : Bool) :
    (jointTaskReturn (PMF.uniformFintype Bool) nuisanceBitChannel (x, (a, b))).toReal =
      if a = x then (1 / 4 : ℝ) else 0 := by
  rw [jointTaskReturn_apply, ENNReal.toReal_mul, nuisanceBitChannel_apply_toReal,
    PMF.uniformFintype_apply, Fintype.card_bool]
  cases x <;> cases a <;> cases b <;> simp <;> norm_num

/-- In the Section 5 worked example with independent fair bits `X` and `U` and `Y = (X, U)`,
the Pearson envelope is $V_{\chi^2}(P, k) = 1$. -/
theorem pearsonEnvelope_nuisanceBitExample :
    pearsonEnvelope (PMF.uniformFintype Bool) nuisanceBitChannel = 1 := by
  rw [pearsonEnvelope_eq, pearsonMutualInfo_def]
  have hsnd : ∀ y : Bool × Bool,
      ((jointTaskReturn (PMF.uniformFintype Bool) nuisanceBitChannel).map Prod.snd y).toReal =
        (1 / 4 : ℝ) := by
    rintro ⟨a, b⟩
    rw [snd_toReal_eq_sum, Fintype.sum_bool]
    simp_rw [jointTaskReturn_nuisance_apply_toReal]
    cases a <;> cases b <;> norm_num
  have hfst : ∀ x : Bool,
      ((jointTaskReturn (PMF.uniformFintype Bool) nuisanceBitChannel).map Prod.fst x).toReal =
        (1 / 2 : ℝ) := by
    intro x
    rw [fst_toReal_eq_sum]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, jointTaskReturn_nuisance_apply_toReal]
    cases x <;> norm_num
  simp_rw [hfst, hsnd, Fintype.sum_prod_type, Fintype.sum_bool,
    jointTaskReturn_nuisance_apply_toReal]
  norm_num

/-- In the Section 5 worked example with independent fair bits `X` and `U` and `Y = (X, U)`,
the KL envelope is $V_{\mathrm{KL}}(P, k) = \log 2$. -/
theorem klEnvelope_nuisanceBitExample :
    klEnvelope (PMF.uniformFintype Bool) nuisanceBitChannel = Real.log 2 := by
  rw [klEnvelope_eq, shannonMutualInfo_eq_sum_pos]
  have hsnd : ∀ y : Bool × Bool,
      ((jointTaskReturn (PMF.uniformFintype Bool) nuisanceBitChannel).map Prod.snd y).toReal =
        (1 / 4 : ℝ) := by
    rintro ⟨a, b⟩
    rw [snd_toReal_eq_sum, Fintype.sum_bool]
    simp_rw [jointTaskReturn_nuisance_apply_toReal]
    cases a <;> cases b <;> norm_num
  have hfst : ∀ x : Bool,
      ((jointTaskReturn (PMF.uniformFintype Bool) nuisanceBitChannel).map Prod.fst x).toReal =
        (1 / 2 : ℝ) := by
    intro x
    rw [fst_toReal_eq_sum]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, jointTaskReturn_nuisance_apply_toReal]
    cases x <;> norm_num
  simp_rw [hfst, hsnd, Fintype.sum_prod_type, Fintype.sum_bool,
    jointTaskReturn_nuisance_apply_toReal]
  norm_num
  ring

private lemma nuisanceBitChannel_map_fst (x : Bool) :
    (nuisanceBitChannel x).map Prod.fst = PMF.pure x := by
  ext a
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, nuisanceBitChannel]
  rw [PMF.pure_apply]
  cases x <;> cases a <;> simp [ENNReal.inv_two_add_inv_two]

/-- In the Section 5 worked example, the nuisance-removing annotation $g(x, u) = x$ attains
full Pearson information $u_{\chi^2}(c_g; P, k) = 1$ with zero regret. -/
theorem pearsonScore_nuisanceBitProj :
    pearsonScore (annotationCritic (Prod.fst : Bool × Bool → Bool))
      (PMF.uniformFintype Bool) nuisanceBitChannel = 1 := by
  rw [pearsonScore_annotationCritic]
  simp_rw [nuisanceBitChannel_map_fst]
  rw [pearsonMutualInfo_def]
  have hmem : ∀ x a : Bool,
      (jointTaskReturn (PMF.uniformFintype Bool) PMF.pure (x, a)).toReal =
        if a = x then (1 / 2 : ℝ) else 0 := by
    intro x a
    rw [jointTaskReturn_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_bool,
      PMF.pure_apply]
    cases x <;> cases a <;> simp
  have hsnd : ∀ a : Bool,
      ((jointTaskReturn (PMF.uniformFintype Bool) PMF.pure).map Prod.snd a).toReal =
        (1 / 2 : ℝ) := by
    intro a
    rw [snd_toReal_eq_sum, Fintype.sum_bool, hmem true a, hmem false a]
    cases a <;> norm_num
  have hfst : ∀ x : Bool,
      ((jointTaskReturn (PMF.uniformFintype Bool) PMF.pure).map Prod.fst x).toReal =
        (1 / 2 : ℝ) := by
    intro x
    rw [fst_toReal_eq_sum, Fintype.sum_bool, hmem x true, hmem x false]
    cases x <;> norm_num
  simp_rw [hfst, hsnd, Fintype.sum_bool, hmem]
  norm_num

/-- In the Section 5 worked example, the nuisance-removing annotation $g(x, u) = x$ attains
full Shannon information $u_{\mathrm{KL}}(c_g; P, k) = \log 2$ with zero regret. -/
theorem klScore_nuisanceBitProj :
    klScore (annotationCritic (Prod.fst : Bool × Bool → Bool))
      (PMF.uniformFintype Bool) nuisanceBitChannel = Real.log 2 := by
  rw [klScore_annotationCritic]
  simp_rw [nuisanceBitChannel_map_fst]
  rw [shannonMutualInfo_eq_sum_pos]
  have hmem : ∀ x a : Bool,
      (jointTaskReturn (PMF.uniformFintype Bool) PMF.pure (x, a)).toReal =
        if a = x then (1 / 2 : ℝ) else 0 := by
    intro x a
    rw [jointTaskReturn_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_bool,
      PMF.pure_apply]
    cases x <;> cases a <;> simp
  have hsnd : ∀ a : Bool,
      ((jointTaskReturn (PMF.uniformFintype Bool) PMF.pure).map Prod.snd a).toReal =
        (1 / 2 : ℝ) := by
    intro a
    rw [snd_toReal_eq_sum, Fintype.sum_bool, hmem true a, hmem false a]
    cases a <;> norm_num
  have hfst : ∀ x : Bool,
      ((jointTaskReturn (PMF.uniformFintype Bool) PMF.pure).map Prod.fst x).toReal =
        (1 / 2 : ℝ) := by
    intro x
    rw [fst_toReal_eq_sum, Fintype.sum_bool, hmem x true, hmem x false]
    cases x <;> norm_num
  simp_rw [hfst, hsnd, Fintype.sum_bool, hmem]
  norm_num
  ring

/-- In the Section 5 worked example, the nuisance-removing annotation $g(x, u) = x$ incurs zero
Pearson regret. -/
theorem pearsonRegret_nuisanceBitProj :
    pearsonRegret (annotationCritic (Prod.fst : Bool × Bool → Bool))
      (PMF.uniformFintype Bool) nuisanceBitChannel = 0 := by
  rw [pearsonRegret_def, pearsonEnvelope_nuisanceBitExample, pearsonScore_nuisanceBitProj, sub_self]

/-- In the Section 5 worked example, the nuisance-removing annotation $g(x, u) = x$ incurs zero
KL regret. -/
theorem klRegret_nuisanceBitProj :
    klRegret (annotationCritic (Prod.fst : Bool × Bool → Bool))
      (PMF.uniformFintype Bool) nuisanceBitChannel = 0 := by
  rw [klRegret_def, klEnvelope_nuisanceBitExample, klScore_nuisanceBitProj, sub_self]

/-- Constant annotations incur full Pearson regret equal to the Pearson envelope
(`Section 5`). -/
theorem pearsonRegret_const_annotation [Fintype X] [Fintype R]
    (P : PMF X) (k : X → PMF R) :
    pearsonRegret (annotationCritic fun _ : R ↦ ()) P k =
      pearsonMutualInfo (jointTaskReturn P k) := by
  classical
  rw [pearsonRegret_def, pearsonEnvelope_eq, pearsonScore_annotationCritic]
  have hzero : pearsonMutualInfo (jointTaskReturn P fun x ↦ (k x).map fun _ : R ↦ ()) = 0 := by
    refine le_antisymm ?_ (pearsonMutualInfo_nonneg _)
    rw [pearsonMutualInfo_eq_sum_pos]
    have hsnd :
        ((jointTaskReturn P fun x ↦ (k x).map fun _ : R ↦ ()).map Prod.snd ()).toReal = 1 := by
      rw [snd_toReal_eq_sum]
      have hterm : ∀ x : X,
          (jointTaskReturn P (fun x ↦ (k x).map fun _ : R ↦ ()) (x, ())).toReal =
            (P x).toReal := by
        intro x
        rw [jointTaskReturn_apply, ENNReal.toReal_mul]
        have hmap : ((k x).map fun _ : R ↦ ()) () = 1 := by
          rw [PMF.map_apply]
          simp only [ite_true, (k x).tsum_coe]
        rw [hmap, ENNReal.toReal_one, mul_one]
      simp_rw [hterm, pmf_toReal_sum_univ]
    have hfst : ∀ x : X,
        ((jointTaskReturn P fun x ↦ (k x).map fun _ : R ↦ ()).map Prod.fst x).toReal =
          (P x).toReal := fun x ↦ jointTaskReturn_fst_toReal P _ x
    simp_rw [Fintype.sum_unique, hsnd, hfst, mul_one]
    have hterm_eq : (∑ x : X,
        if 0 < (P x).toReal then
          (jointTaskReturn P (fun x ↦ (k x).map fun _ : R ↦ ()) (x, ())).toReal ^ 2 / (P x).toReal
        else 0) = 1 := by
      have hterm : ∀ x : X,
          (if 0 < (P x).toReal then
            (jointTaskReturn P (fun x ↦ (k x).map fun _ : R ↦ ()) (x, ())).toReal ^ 2 / (P x).toReal
          else 0) = (P x).toReal := by
        intro x
        have h1 : (jointTaskReturn P (fun x ↦ (k x).map fun _ : R ↦ ()) (x, ())).toReal =
            (P x).toReal := by
          rw [jointTaskReturn_apply, ENNReal.toReal_mul]
          have hmap : ((k x).map fun _ : R ↦ ()) () = 1 := by
            rw [PMF.map_apply]
            simp only [ite_true, (k x).tsum_coe]
          rw [hmap, ENNReal.toReal_one, mul_one]
        rw [h1]
        by_cases hx : 0 < (P x).toReal
        · rw [ite_eq_left hx, sq, mul_div_cancel_right₀ _ hx.ne']
        · have hx0 : (P x).toReal = 0 := le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
          rw [ite_eq_right hx, hx0]
      simp_rw [hterm, pmf_toReal_sum_univ]
    rw [hterm_eq, sub_self]
  rw [hzero, sub_zero]

/-- In the Section 5 worked example, a constant annotation has Pearson regret `1`. -/
theorem pearsonRegret_nuisanceBitConst :
    pearsonRegret (annotationCritic fun _ : Bool × Bool ↦ ())
      (PMF.uniformFintype Bool) nuisanceBitChannel = 1 := by
  have h1 : pearsonRegret (annotationCritic fun _ : Bool × Bool ↦ ())
      (PMF.uniformFintype Bool) nuisanceBitChannel =
      pearsonEnvelope (PMF.uniformFintype Bool) nuisanceBitChannel := by
    rw [pearsonRegret_const_annotation, pearsonEnvelope_eq]
  rw [h1, pearsonEnvelope_nuisanceBitExample]

/-- In the Section 5 worked example, a constant annotation has KL regret $\log 2$. -/
theorem klRegret_nuisanceBitConst :
    klRegret (annotationCritic fun _ : Bool × Bool ↦ ())
      (PMF.uniformFintype Bool) nuisanceBitChannel = Real.log 2 := by
  rw [klRegret_def, klEnvelope_nuisanceBitExample, klScore_annotationCritic]
  have hzero : shannonMutualInfo
      (jointTaskReturn (PMF.uniformFintype Bool) fun x ↦ (nuisanceBitChannel x).map fun _ ↦ ()) =
      0 := by
    rw [shannonMutualInfo_eq_sum_pos]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Fintype.sum_unique]
    have hmap : ((nuisanceBitChannel x).map fun _ : Bool × Bool ↦ ()) () = 1 := by
      rw [PMF.map_apply]
      simp only [ite_true, (nuisanceBitChannel x).tsum_coe]
    have hxa : (jointTaskReturn (PMF.uniformFintype Bool)
        (fun x ↦ (nuisanceBitChannel x).map fun _ : Bool × Bool ↦ ()) (x, ())).toReal =
        ((PMF.uniformFintype Bool) x).toReal := by
      rw [jointTaskReturn_apply, ENNReal.toReal_mul, hmap, ENNReal.toReal_one, mul_one]
    have hfst : ((jointTaskReturn (PMF.uniformFintype Bool)
        (fun x ↦ (nuisanceBitChannel x).map fun _ : Bool × Bool ↦ ())).map Prod.fst x).toReal =
        ((PMF.uniformFintype Bool) x).toReal :=
      jointTaskReturn_fst_toReal _ _ x
    have hsnd : ((jointTaskReturn (PMF.uniformFintype Bool)
        (fun x ↦ (nuisanceBitChannel x).map fun _ : Bool × Bool ↦ ())).map Prod.snd ()).toReal =
        1 := by
      rw [snd_toReal_eq_sum]
      have hterm : ∀ x' : Bool,
          (jointTaskReturn (PMF.uniformFintype Bool)
            (fun x ↦ (nuisanceBitChannel x).map fun _ : Bool × Bool ↦ ()) (x', ())).toReal =
            ((PMF.uniformFintype Bool) x').toReal := by
        intro x'
        rw [jointTaskReturn_apply, ENNReal.toReal_mul]
        have hm' : ((nuisanceBitChannel x').map fun _ : Bool × Bool ↦ ()) () = 1 := by
          rw [PMF.map_apply]
          simp only [ite_true, (nuisanceBitChannel x').tsum_coe]
        rw [hm', ENNReal.toReal_one, mul_one]
      simp_rw [hterm, pmf_toReal_sum_univ]
    rw [hxa, hfst, hsnd, mul_one, div_self (by
      rw [PMF.uniformFintype_apply]
      norm_num), Real.log_one, mul_zero, ite_self]
  rw [hzero, sub_zero]

/-- Bijective annotations merely relabel reports and incur zero regret (`Section 5`). -/
theorem pearsonRegret_equiv_annotation [Finite X] [Finite R] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (e : R ≃ B) :
    pearsonRegret (annotationCritic e) P k = 0 := by
  classical
  have hcritic : annotationCritic (e : R → B) = literalCritic R := by
    ext ⟨y, y'⟩
    simp [e.apply_eq_iff_eq]
  rw [hcritic, pearsonRegret_literalCritic]

/-- Bijective annotations merely relabel reports and incur zero KL regret (`Section 5`). -/
theorem klRegret_equiv_annotation [Finite X] [Finite R] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (e : R ≃ B) :
    klRegret (annotationCritic e) P k = 0 := by
  classical
  have hcritic : annotationCritic (e : R → B) = literalCritic R := by
    ext ⟨y, y'⟩
    simp [e.apply_eq_iff_eq]
  rw [hcritic, klRegret_literalCritic]

end NuisanceBitExamples

section GarblingAndTruthfulReplication

variable {X R B C : Type*}

private lemma map_comp_eq (μ : PMF R) (g : R → B) (h : B → C) :
    (μ.map g).map h = μ.map (h ∘ g) :=
  PMF.map_comp (f := g) (g := h) μ

/-- Critic garbling monotonicity for Pearson score (`Section 5.1`): post-composing an annotation
$g : R \to B$ with $h : B \to C$ decreases expected score,
$u_{\chi^2}(c_{h \circ g}; P, k) \le u_{\chi^2}(c_g; P, k)$. -/
theorem pearsonScore_comp_le [Finite X] [Finite R] [Finite B] [Finite C]
    [DecidableEq B] [DecidableEq C] (P : PMF X) (k : X → PMF R) (g : R → B) (h : B → C) :
    pearsonScore (annotationCritic (h ∘ g)) P k ≤ pearsonScore (annotationCritic g) P k := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite C
  rw [pearsonScore_annotationCritic, pearsonScore_annotationCritic]
  simp_rw [← map_comp_eq]
  rw [← map_jointTaskReturn_eq]
  exact pearsonMutualInfo_map_snd_le (jointTaskReturn P fun x ↦ (k x).map g) h

/-- Critic garbling monotonicity for KL score (`Section 5.1`): post-composing an annotation
$g : R \to B$ with $h : B \to C$ decreases expected score,
$u_{\mathrm{KL}}(c_{h \circ g}; P, k) \le u_{\mathrm{KL}}(c_g; P, k)$. -/
theorem klScore_comp_le [Finite X] [Finite R] [Finite B] [Finite C]
    [DecidableEq B] [DecidableEq C] (P : PMF X) (k : X → PMF R) (g : R → B) (h : B → C) :
    klScore (annotationCritic (h ∘ g)) P k ≤ klScore (annotationCritic g) P k := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite C
  rw [klScore_annotationCritic, klScore_annotationCritic]
  simp_rw [← map_comp_eq]
  rw [← map_jointTaskReturn_eq]
  exact shannonMutualInfo_map_snd_le (jointTaskReturn P fun x ↦ (k x).map g) h

private lemma jointTaskReturn_reportedChannel_eq_postProcessSnd
    (P : PMF X) (w₁ : X → PMF R) (σ : R → PMF R) :
    jointTaskReturn P (reportedChannel w₁ σ) = postProcessSnd (jointTaskReturn P w₁) σ := by
  rw [jointTaskReturn_def, postProcessSnd_def, jointTaskReturn_def, PMF.bind_bind]
  congr 1
  funext x'
  rw [reportedChannel_def, PMF.map_bind, PMF.bind_map]
  rfl

/-- Worker garbling data-processing inequality for Pearson envelope (`Section 5.1`):
$V_{\chi^2}(P, k_\sigma) \le V_{\chi^2}(P, w_1)$. -/
theorem pearsonEnvelope_reportedChannel_le [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) (σ : R → PMF R) :
    pearsonEnvelope P (reportedChannel w₁ σ) ≤ pearsonEnvelope P w₁ := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  rw [pearsonEnvelope_eq, pearsonEnvelope_eq, jointTaskReturn_reportedChannel_eq_postProcessSnd]
  exact pearsonMutualInfo_postProcessSnd_le (jointTaskReturn P w₁) σ

/-- Worker garbling data-processing inequality for KL envelope (`Section 5.1`):
$V_{\mathrm{KL}}(P, k_\sigma) \le V_{\mathrm{KL}}(P, w_1)$. -/
theorem klEnvelope_reportedChannel_le [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) (σ : R → PMF R) :
    klEnvelope P (reportedChannel w₁ σ) ≤ klEnvelope P w₁ := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  rw [klEnvelope_eq, klEnvelope_eq, jointTaskReturn_reportedChannel_eq_postProcessSnd]
  exact shannonMutualInfo_postProcessSnd_le (jointTaskReturn P w₁) σ

/-- Worker garbling bound for Pearson score (`Section 5.1`): for every reporting kernel $\sigma$ and
every critic $d$,
$u_{\chi^2}(d; P, k_\sigma) \le V_{\chi^2}(P, k_\sigma) \le V_{\chi^2}(P, w_1)$. -/
theorem pearsonScore_reportedChannel_le [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) (σ : R → PMF R) (d : R × R → Bool) :
    pearsonScore d P (reportedChannel w₁ σ) ≤ pearsonEnvelope P w₁ :=
  (le_ciSup (f := fun c ↦ pearsonScore c P (reportedChannel w₁ σ))
    (Set.Finite.bddAbove (Set.finite_range _)) d).trans
    (pearsonEnvelope_reportedChannel_le P w₁ σ)

/-- Worker garbling bound for KL score (`Section 5.1`): for every reporting kernel $\sigma$ and
every critic $d$,
$u_{\mathrm{KL}}(d; P, k_\sigma) \le V_{\mathrm{KL}}(P, k_\sigma) \le V_{\mathrm{KL}}(P, w_1)$. -/
theorem klScore_reportedChannel_le [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) (σ : R → PMF R) (d : R × R → Bool) :
    klScore d P (reportedChannel w₁ σ) ≤ klEnvelope P w₁ :=
  (le_ciSup (f := fun c ↦ klScore c P (reportedChannel w₁ σ))
    (Set.Finite.bddAbove (Set.finite_range _)) d).trans
    (klEnvelope_reportedChannel_le P w₁ σ)

/-- Global optimality of truth under Pearson replication (`\label{cor:truthful-replication}`,
`chiSquared_truthful_global_optimal`): truth (`truthKernel R`) together with any truth-optimal
critic $c^*$ maximizes $u_{\chi^2}(d; P, k_\sigma)$ jointly over all worker reporting kernels
$\sigma$ and critics $d$. -/
theorem truthful_replication_pearson_global [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) {cStar : R × R → Bool}
    (hcStar : pearsonScore cStar P (reportedChannel w₁ (truthKernel R)) =
      pearsonEnvelope P (reportedChannel w₁ (truthKernel R)))
    (d : R × R → Bool) (σ : R → PMF R) :
    pearsonScore d P (reportedChannel w₁ σ) ≤
      pearsonScore cStar P (reportedChannel w₁ (truthKernel R)) := by
  have htr : reportedChannel w₁ (truthKernel R) = w₁ :=
    funext fun x ↦ PMF.bind_pure (w₁ x)
  rw [htr] at hcStar ⊢
  exact (pearsonScore_reportedChannel_le P w₁ σ d).trans_eq hcStar.symm

/-- Global optimality of truth under KL replication (`\label{cor:truthful-replication}`,
`kl_truthful_global_optimal`): truth (`truthKernel R`) together with any truth-optimal critic
$c^*$ maximizes $u_{\mathrm{KL}}(d; P, k_\sigma)$ jointly over all worker reporting kernels
$\sigma$ and critics $d$. -/
theorem truthful_replication_kl_global [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) {cStar : R × R → Bool}
    (hcStar : klScore cStar P (reportedChannel w₁ (truthKernel R)) =
      klEnvelope P (reportedChannel w₁ (truthKernel R)))
    (d : R × R → Bool) (σ : R → PMF R) :
    klScore d P (reportedChannel w₁ σ) ≤
      klScore cStar P (reportedChannel w₁ (truthKernel R)) := by
  have htr : reportedChannel w₁ (truthKernel R) = w₁ :=
    funext fun x ↦ PMF.bind_pure (w₁ x)
  rw [htr] at hcStar ⊢
  exact (klScore_reportedChannel_le P w₁ σ d).trans_eq hcStar.symm

/-- Nash equilibrium (worker deviation) under Pearson replication
(`\label{cor:truthful-replication}`, `chiSquared_truthful_nash`): against a truth-optimal critic
$c^*$, no worker reporting kernel $\sigma$ improves expected Pearson score over truthful
reporting. -/
theorem truthful_replication_pearson_nash_worker [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) {cStar : R × R → Bool}
    (hcStar : pearsonScore cStar P (reportedChannel w₁ (truthKernel R)) =
      pearsonEnvelope P (reportedChannel w₁ (truthKernel R)))
    (σ : R → PMF R) :
    pearsonScore cStar P (reportedChannel w₁ σ) ≤
      pearsonScore cStar P (reportedChannel w₁ (truthKernel R)) :=
  truthful_replication_pearson_global P w₁ hcStar cStar σ

/-- Nash equilibrium (critic deviation) under Pearson replication
(`\label{cor:truthful-replication}`, `chiSquared_truthful_nash`): when the worker reports
truthfully, no critic $d$ improves expected Pearson score over $c^*$. -/
theorem truthful_replication_pearson_nash_critic [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) {cStar : R × R → Bool}
    (hcStar : pearsonScore cStar P (reportedChannel w₁ (truthKernel R)) =
      pearsonEnvelope P (reportedChannel w₁ (truthKernel R)))
    (d : R × R → Bool) :
    pearsonScore d P (reportedChannel w₁ (truthKernel R)) ≤
      pearsonScore cStar P (reportedChannel w₁ (truthKernel R)) :=
  truthful_replication_pearson_global P w₁ hcStar d (truthKernel R)

/-- Nash equilibrium (worker deviation) under KL replication
(`\label{cor:truthful-replication}`, `kl_truthful_nash`): against a truth-optimal critic $c^*$,
no worker reporting kernel $\sigma$ improves expected KL score over truthful reporting. -/
theorem truthful_replication_kl_nash_worker [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) {cStar : R × R → Bool}
    (hcStar : klScore cStar P (reportedChannel w₁ (truthKernel R)) =
      klEnvelope P (reportedChannel w₁ (truthKernel R)))
    (σ : R → PMF R) :
    klScore cStar P (reportedChannel w₁ σ) ≤
      klScore cStar P (reportedChannel w₁ (truthKernel R)) :=
  truthful_replication_kl_global P w₁ hcStar cStar σ

/-- Nash equilibrium (critic deviation) under KL replication
(`\label{cor:truthful-replication}`, `kl_truthful_nash`): when the worker reports truthfully,
no critic $d$ improves expected KL score over $c^*$. -/
theorem truthful_replication_kl_nash_critic [Finite X] [Finite R]
    (P : PMF X) (w₁ : X → PMF R) {cStar : R × R → Bool}
    (hcStar : klScore cStar P (reportedChannel w₁ (truthKernel R)) =
      klEnvelope P (reportedChannel w₁ (truthKernel R)))
    (d : R × R → Bool) :
    klScore d P (reportedChannel w₁ (truthKernel R)) ≤
      klScore cStar P (reportedChannel w₁ (truthKernel R)) :=
  truthful_replication_kl_global P w₁ hcStar d (truthKernel R)

end GarblingAndTruthfulReplication

end Papers.arxiv_2609_20789
