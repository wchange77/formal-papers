module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03955.Defs
public import PaperLib.Probability.EmpiricalProcess.OscillationGeneralization

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generalization Error of Retention Constraints

This module formalizes Lemma 2, its Appendix B.1 proof, and its post-lemma Remark (line 640) from
`arXiv:2410.03955v1` (`Papers/arxiv_2410_03955/README.md`) under standard Lean axioms.

Given `m` protected tasks with independent training datasets
$\mathcal{D}_k \sim \mathfrak{D}_k^{\otimes n_k}$ ($k = 1, \dots, m$) of sizes $n_k \ge 1$ and
$[0, 1]$-valued measurable loss classes $\mathcal{H}_k = \{\ell_k(w, \cdot) : w \in W\}$ whose
population Rademacher complexities satisfy $R_{n_k}(\mathcal{H}_k) \le C n_k^{-\alpha}$, applying
the sharp oscillation Rademacher concentration inequality (Boucheron, Bousquet, and Lugosi 2005,
Theorem 3.2) to each task at confidence $\delta / m$ and taking a union bound over $k = 1, \dots, m$
yields simultaneous retention generalization guarantees across all tasks and all model updates
$(w_{\mathrm{new}}, w_{\mathrm{old}})$ (including data-dependent constrained learners).

## Main declarations

* `Papers.arxiv_2410_03955.uniform_multiTask_loss_generalization`: uniform multi-task
  concentration $|\mathcal{L}_k(w, \mathfrak{D}_k) - \mathcal{L}_k(w, \mathcal{D}_k)| \le
  2 C / n_k^\alpha + \sqrt{\ln(2 m / \delta) / (2 n_k)}$ with probability at least $1 - \delta$
  (Appendix B.1, lines 1480--1486).
* `Papers.arxiv_2410_03955.safety_generalization_bound`,
  `Papers.arxiv_2410_03955.safety_generalization_bound_fixed`,
  `safety_generalization_bound_of_continuous`: Lemma 2 simultaneously over all
  $(w_{\mathrm{new}}, w_{\mathrm{old}})$, specialized to fixed pairs, and specialized to continuous
  losses on second-countable parameter spaces (holding for arbitrary $\alpha \in \mathbb{R}$,
  generalizing the paper's $\alpha \le 0.5$).
* `Papers.arxiv_2410_03955.minSampleSize`,
  `Papers.arxiv_2410_03955.safety_generalization_of_empiricalDevelopmentalSafety`,
  `Papers.arxiv_2410_03955.safety_generalization_of_isRetentionMinimizer`,
  `Papers.arxiv_2410_03955.safety_generalization_minSampleSize_of_empiricalDevelopmentalSafety`,
  `Papers.arxiv_2410_03955.safety_generalization_pow_rate_of_empiricalDevelopmentalSafety`,
  `Papers.arxiv_2410_03955.safety_generalization_pow_rate_of_isRetentionMinimizer`:
  post-Lemma-2 Remark (line 640) bounding population retention violation for any data-dependent
  learner satisfying `EmpiricalDevelopmentalSafety` or `IsRetentionMinimizer`, including both the
  two-term worst-case $n_{\min}$ bound ($\alpha \ge 0$) and the single-term $O(n_{\min}^{-\alpha})$
  bound when $0 \le \alpha \le 1 / 2$.
* `Papers.arxiv_2410_03955.exists_clip_safety_generalization_witness`,
  `Papers.arxiv_2410_03955.exists_clipZeroOne_safety_generalization_witness`: concrete `m = 2`
  normalized CLIP cross-entropy and CLIP zero-one argmax classification loss instances on
  `EuclideanSpace ℝ (Fin 2)` jointly satisfying all hypotheses of `safety_generalization_bound` and
  the $O(n_{\min}^{-1/2})$ retention Remark with distinct task distributions and `n = ![4, 9]`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Lemma 2 (`\label{thm:safety_generalization}`, lines 629--638) and Appendix B.1
    (`\label{sec:safety_generalization}`, lines 1477--1492):
    `uniform_multiTask_loss_generalization`, `safety_generalization_bound`,
    `safety_generalization_bound_fixed`, `safety_generalization_bound_of_continuous`.
  * Post-Lemma-2 Remark (line 640): `minSampleSize`,
    `safety_generalization_of_empiricalDevelopmentalSafety`,
    `safety_generalization_of_isRetentionMinimizer`,
    `safety_generalization_minSampleSize_of_empiricalDevelopmentalSafety`,
    `safety_generalization_pow_rate_of_empiricalDevelopmentalSafety`,
    `safety_generalization_pow_rate_of_isRetentionMinimizer`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace

/-! ### 1. Multi-Task Product Measure Concentration Helpers -/

section MeasureHelpers

private lemma probReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) {c : ℝ}
    (hge : 1 - c ≤ μ.real A) : μ.real Aᶜ ≤ c := by
  have hc : μ.real Aᶜ = 1 - μ.real A := by
    rw [measureReal_def, measureReal_def, measure_compl hA (measure_ne_top μ A), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

private lemma measureReal_eval_preimage {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {s : Set (Ω i)} (hs : MeasurableSet s) :
    (Measure.pi μ).real ((fun x : ∀ j, Ω j ↦ x i) ⁻¹' s) = (μ i).real s := by
  have hmp : (Measure.pi μ).map (fun x : ∀ j, Ω j ↦ x i) = μ i :=
    (measurePreserving_eval μ i).map_eq
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_pi_apply i) hs, hmp]

private lemma measureReal_iUnion_fintype_le_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Set Ω) :
    μ.real (⋃ i : ι, A i) ≤ ∑ i : ι, μ.real (A i) := by
  classical
  have h1 : μ (⋃ i : ι, A i) ≤ ∑ i : ι, μ (A i) := by
    simpa using measure_biUnion_finset_le (Finset.univ : Finset ι) A
  have hfin : ∀ i ∈ (Finset.univ : Finset ι), μ (A i) ≠ ⊤ := fun i _ ↦ measure_ne_top μ (A i)
  simp_rw [measureReal_def]
  rw [← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) h1

private lemma probReal_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G B : Set Ω} (hcov : univ ⊆ G ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real G := by
  have h1 : 1 ≤ μ.real G + μ.real B := (probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono hcov).trans (measureReal_union_le _ _))
  linarith

end MeasureHelpers

/-! ### 2. Lemma 2: Generalization Error of Retention -/

section SafetyGeneralization

/-- **Appendix B.1 uniform multi-task concentration** (lines 1480--1486): across `m > 0`
independent task datasets $\mathcal{D}_k \sim \mathfrak{D}_k^{\otimes n_k}$ ($n_k > 0$) with
$[0, 1]$-valued pointwise-separable measurable loss classes satisfying
$R_{n_k}(\mathcal{H}_k) \le C / n_k^\alpha$, with probability at least $1 - \delta$ simultaneously
for all $k \in \mathrm{Fin}\,m$ and all $w \in W$,
$|\mathcal{L}_k(w, \mathfrak{D}_k) - \mathcal{L}_k(w, \mathcal{D}_k)| \le
2 C / n_k^\alpha + \sqrt{\ln(2 m / \delta) / (2 n_k)}$. -/
theorem uniform_multiTask_loss_generalization {W : Type*} {m : ℕ} (hm : 0 < m)
    {Z : Fin m → Type*} [∀ k, MeasurableSpace (Z k)] (D : ∀ k, Measure (Z k))
    [∀ k, IsProbabilityMeasure (D k)] {n : Fin m → ℕ} (hn : ∀ k, 0 < n k)
    (ℓ : ∀ k, W → Z k → ℝ) (hmeas : ∀ k w, Measurable (ℓ k w))
    (hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k))) {C α : ℝ}
    (hrad : ∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
      C / (n k : ℝ) ^ α)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun k : Fin m ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
      {cD : ∀ k : Fin m, Fin (n k) → Z k | ∀ (k : Fin m) (w : W),
        |expectedTaskLoss (ℓ k) (D k) w - empiricalTaskLoss (ℓ k) (cD k) w| ≤
          2 * C / (n k : ℝ) ^ α + √(Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ)))} := by
  let μk : ∀ k : Fin m, Measure (Fin (n k) → Z k) := fun k ↦ Measure.pi fun _ : Fin (n k) ↦ D k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  have hδm_pos : 0 < δ / (m : ℝ) := div_pos hδ hm_pos
  have hδm_le_one : δ / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (hδ1.trans hm_ge_one)
  have hlog_eq : 2 / (δ / (m : ℝ)) = 2 * (m : ℝ) / δ := by
    have := hδ.ne'; field_simp
  let err : Fin m → ℝ := fun k ↦
    2 * C / (n k : ℝ) ^ α + √(Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ)))
  let Good : ∀ k : Fin m, Set (Fin (n k) → Z k) := fun k ↦
    {S | empiricalSupDiscrepancy (D k) (range (ℓ k)) S ≤ err k}
  have hm_range : ∀ k, ∀ f ∈ range (ℓ k), Measurable f := by
    rintro k _ ⟨w, rfl⟩; exact hmeas k w
  have hbdd_range : ∀ k, ∀ f ∈ range (ℓ k), ∀ z, f z ∈ Icc (0 : ℝ) 1 := by
    rintro k _ ⟨w, rfl⟩ z; exact hbdd k w z
  have habs_range : ∀ k, ∀ f ∈ range (ℓ k), ∀ z, |f z| ≤ (1 : ℝ) := fun k f hf z ↦
    abs_le.mpr ⟨by linarith [(hbdd_range k f hf z).1], (hbdd_range k f hf z).2⟩
  have hGood_meas : ∀ k : Fin m, MeasurableSet (Good k) := fun k ↦
    measurableSet_le
      (measurable_empiricalSupDiscrepancy_of_pointwiseDense (D k) (hsep k) (hm_range k)
        (habs_range k))
      measurable_const
  have hGood_prob : ∀ k : Fin m, 1 - δ / (m : ℝ) ≤ (μk k).real (Good k) := fun k ↦ by
    have hosc := measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_unit (D k) (hn k)
      (hsep k) (hm_range k) (hbdd_range k) hδm_pos hδm_le_one
    rw [hlog_eq] at hosc
    refine hosc.trans (measureReal_mono fun S hS ↦ ?_)
    have hS' : empiricalSupDiscrepancy (D k) (range (ℓ k)) S ≤
        2 * populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) +
          √(Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ))) := hS
    have h2 : 2 * populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
        2 * C / (n k : ℝ) ^ α := by
      calc 2 * populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k))
          ≤ 2 * (C / (n k : ℝ) ^ α) := mul_le_mul_of_nonneg_left (hrad k) zero_le_two
        _ = 2 * C / (n k : ℝ) ^ α := (mul_div_assoc 2 C _).symm
    exact hS'.trans (add_le_add h2 le_rfl)
  let Bad : Set (∀ k : Fin m, Fin (n k) → Z k) :=
    ⋃ k : Fin m, (fun cD : ∀ j, Fin (n j) → Z j ↦ cD k) ⁻¹' (Good k)ᶜ
  have hBad_le : (Measure.pi μk).real Bad ≤ δ := by
    calc (Measure.pi μk).real Bad
        ≤ ∑ k : Fin m,
            (Measure.pi μk).real ((fun cD : ∀ j, Fin (n j) → Z j ↦ cD k) ⁻¹' (Good k)ᶜ) :=
          measureReal_iUnion_fintype_le_sum (Measure.pi μk) _
      _ = ∑ k : Fin m, (μk k).real (Good k)ᶜ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact measureReal_eval_preimage μk k (hGood_meas k).compl
      _ ≤ ∑ _ : Fin m, (δ / (m : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ probReal_compl_le (hGood_meas k) (hGood_prob k)
      _ = δ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hm_ne]
  refine probReal_ge_one_sub_of_compl_le ?_ hBad_le
  intro cD _
  by_cases hcD : cD ∈ Bad
  · exact Or.inr hcD
  · refine Or.inl fun k w ↦ ?_
    have hk_good : cD k ∈ Good k := by
      by_contra hk_bad
      exact hcD (mem_iUnion.mpr ⟨k, hk_bad⟩)
    have : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
    have hint_k : ∀ f ∈ range (ℓ k), Integrable f (D k) := fun f hf ↦
      Integrable.of_bound (hm_range k f hf).aestronglyMeasurable 1
        (ae_of_all (D k) fun z ↦ (Real.norm_eq_abs _).trans_le (habs_range k f hf z))
    have hosc_k : ∀ f ∈ range (ℓ k), ∀ u v : Z k, |f u - f v| ≤ (1 : ℝ) := fun f hf u v ↦
      abs_le.mpr ⟨by linarith [(hbdd_range k f hf u).1, (hbdd_range k f hf v).2],
        by linarith [(hbdd_range k f hf u).2, (hbdd_range k f hf v).1]⟩
    have hpt := abs_sub_le_empiricalSupDiscrepancy
      (bddAbove_empiricalSupDiscrepancy_of_osc (D k) hint_k hosc_k (cD k)) ⟨w, rfl⟩
    rw [expectedTaskLoss_apply, empiricalTaskLoss_apply, abs_sub_comm]
    exact hpt.trans hk_good

/-- **Lemma 2 (`\label{thm:safety_generalization}`, Generalization Error of Retention)**:
Assume `0 < m`, `∀ k, 0 < n k`, measurable `[0, 1]`-valued task losses `ℓ k`, pointwise-separable
loss classes `Set.range (ℓ k)`, and Rademacher complexity decay
$R_{n_k}(\mathcal{H}_k) \le C / n_k^\alpha$ for any $C, \alpha \in \mathbb{R}$ (note $C \ge 0$ is
already forced by nonnegativity of population Rademacher complexity, and the paper's
$\alpha \le 0.5$ is not used in the proof, so holding for all $\alpha \in \mathbb{R}$ strictly
generalizes it). Then with probability at least $1 - \delta$ over independent task datasets
$\mathcal{D}_k \sim \mathfrak{D}_k^{\otimes n_k}$, simultaneously for all tasks
$k \in \mathrm{Fin}\,m$ and all model pairs $(w_{\mathrm{new}}, w_{\mathrm{old}})$,
$\mathcal{L}_k(w_{\mathrm{new}}, \mathfrak{D}_k) - \mathcal{L}_k(w_{\mathrm{old}}, \mathfrak{D}_k)
\le \mathcal{L}_k(w_{\mathrm{new}}, \mathcal{D}_k) - \mathcal{L}_k(w_{\mathrm{old}}, \mathcal{D}_k)
+ \frac{4 C}{n_k^\alpha} + 2 \sqrt{\frac{\ln(2 m / \delta)}{2 n_k}}$. -/
theorem safety_generalization_bound {W : Type*} {m : ℕ} (hm : 0 < m)
    {Z : Fin m → Type*} [∀ k, MeasurableSpace (Z k)] (D : ∀ k, Measure (Z k))
    [∀ k, IsProbabilityMeasure (D k)] {n : Fin m → ℕ} (hn : ∀ k, 0 < n k)
    (ℓ : ∀ k, W → Z k → ℝ) (hmeas : ∀ k w, Measurable (ℓ k w))
    (hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k))) {C α : ℝ}
    (hrad : ∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
      C / (n k : ℝ) ^ α)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun k : Fin m ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
      {cD : ∀ k : Fin m, Fin (n k) → Z k | ∀ (k : Fin m) (wNew wOld : W),
        expectedTaskLoss (ℓ k) (D k) wNew - expectedTaskLoss (ℓ k) (D k) wOld ≤
          empiricalTaskLoss (ℓ k) (cD k) wNew - empiricalTaskLoss (ℓ k) (cD k) wOld +
            4 * C / (n k : ℝ) ^ α +
            2 * √(Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ)))} := by
  refine (uniform_multiTask_loss_generalization hm D hn ℓ hmeas hbdd hsep hrad hδ hδ1).trans
    (measureReal_mono fun cD hcD k wNew wOld ↦ ?_)
  have hNew := (abs_le.mp (hcD k wNew)).2
  have hOld := (abs_le.mp (hcD k wOld)).1
  have hdiv : 2 * C / (n k : ℝ) ^ α + 2 * C / (n k : ℝ) ^ α = 4 * C / (n k : ℝ) ^ α := by ring
  linarith

/-- Fixed-pair `(wNew, wOld)` corollary matching the exact display of Lemma 2. -/
theorem safety_generalization_bound_fixed {W : Type*} {m : ℕ} (hm : 0 < m)
    {Z : Fin m → Type*} [∀ k, MeasurableSpace (Z k)] (D : ∀ k, Measure (Z k))
    [∀ k, IsProbabilityMeasure (D k)] {n : Fin m → ℕ} (hn : ∀ k, 0 < n k)
    (ℓ : ∀ k, W → Z k → ℝ) (hmeas : ∀ k w, Measurable (ℓ k w))
    (hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k))) {C α : ℝ}
    (hrad : ∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
      C / (n k : ℝ) ^ α)
    (wNew wOld : W) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun k : Fin m ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
      {cD : ∀ k : Fin m, Fin (n k) → Z k | ∀ k : Fin m,
        expectedTaskLoss (ℓ k) (D k) wNew - expectedTaskLoss (ℓ k) (D k) wOld ≤
          empiricalTaskLoss (ℓ k) (cD k) wNew - empiricalTaskLoss (ℓ k) (cD k) wOld +
            4 * C / (n k : ℝ) ^ α +
            2 * √(Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ)))} :=
  (safety_generalization_bound hm D hn ℓ hmeas hbdd hsep hrad hδ hδ1).trans
    (measureReal_mono fun _ hcD k ↦ hcD k wNew wOld)

/-- Continuous-loss specialization of Lemma 2 on any second-countable parameter space `W`
(such as `EuclideanSpace ℝ (Fin d)`), discharging `HasCountablePointwiseDense` automatically. -/
theorem safety_generalization_bound_of_continuous {W : Type*} [TopologicalSpace W]
    [SecondCountableTopology W] {m : ℕ} (hm : 0 < m) {Z : Fin m → Type*}
    [∀ k, MeasurableSpace (Z k)] (D : ∀ k, Measure (Z k)) [∀ k, IsProbabilityMeasure (D k)]
    {n : Fin m → ℕ} (hn : ∀ k, 0 < n k) (ℓ : ∀ k, W → Z k → ℝ)
    (hcont : ∀ k z, Continuous (fun w ↦ ℓ k w z)) (hmeas : ∀ k w, Measurable (ℓ k w))
    (hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1) {C α : ℝ}
    (hrad : ∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
      C / (n k : ℝ) ^ α)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun k : Fin m ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
      {cD : ∀ k : Fin m, Fin (n k) → Z k | ∀ (k : Fin m) (wNew wOld : W),
        expectedTaskLoss (ℓ k) (D k) wNew - expectedTaskLoss (ℓ k) (D k) wOld ≤
          empiricalTaskLoss (ℓ k) (cD k) wNew - empiricalTaskLoss (ℓ k) (cD k) wOld +
            4 * C / (n k : ℝ) ^ α +
            2 * √(Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ)))} := by
  have hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k)) := fun k ↦ by
    rw [← image_univ]
    exact hasCountablePointwiseDense_image_of_continuous univ (ℓ k) (hcont k)
  exact safety_generalization_bound hm D hn ℓ hmeas hbdd hsep hrad hδ hδ1

end SafetyGeneralization

/-! ### 3. Post-Lemma-2 Remark: Empirical Retention Feasibility & `O(n_min^{-α})` Guarantee -/

section RetentionRemark

/-- Minimum protected-task sample size $n_{\min} = \min_{k \in \mathrm{Fin}\,m} n_k$ (`0 < m`). -/
def minSampleSize {m : ℕ} (hm : 0 < m) (n : Fin m → ℕ) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) n

theorem minSampleSize_def {m : ℕ} (hm : 0 < m) (n : Fin m → ℕ) :
    minSampleSize hm n =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) n := by rfl

theorem minSampleSize_le {m : ℕ} (hm : 0 < m) (n : Fin m → ℕ) (k : Fin m) :
    minSampleSize hm n ≤ n k :=
  Finset.inf'_le n (Finset.mem_univ k)

theorem minSampleSize_pos {m : ℕ} (hm : 0 < m) {n : Fin m → ℕ} (hn : ∀ k, 0 < n k) :
    0 < minSampleSize hm n :=
  (Finset.lt_inf'_iff _).mpr fun k _ ↦ hn k

/-- **Post-Lemma-2 Remark** (line 640): for any data-dependent continual learner
`wNew : (∀ k, Fin (n k) → Z) → W` satisfying empirical retention constraints
`EmpiricalDevelopmentalSafety ℓ cD wOld (wNew cD)` on every sample draw `cD`, population
model developmental safety holds up to $4 C / n_k^\alpha + 2 \sqrt{\ln(2 m / \delta) / (2 n_k)}$
across all $k \in \mathrm{Fin}\,m$ with probability at least $1 - \delta$. -/
theorem safety_generalization_of_empiricalDevelopmentalSafety {W Z : Type*} [MeasurableSpace Z]
    {m : ℕ} (hm : 0 < m) (D : Fin m → Measure Z) [∀ k, IsProbabilityMeasure (D k)]
    {n : Fin m → ℕ} (hn : ∀ k, 0 < n k) (ℓ : Fin m → W → Z → ℝ)
    (hmeas : ∀ k w, Measurable (ℓ k w)) (hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k))) {C α : ℝ}
    (hrad : ∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
      C / (n k : ℝ) ^ α)
    (wOld : W) (wNew : (∀ k : Fin m, Fin (n k) → Z) → W)
    (hsafe : ∀ cD, EmpiricalDevelopmentalSafety ℓ cD wOld (wNew cD))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun k : Fin m ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
      {cD : ∀ k : Fin m, Fin (n k) → Z | ∀ k : Fin m,
        expectedTaskLoss (ℓ k) (D k) (wNew cD) - expectedTaskLoss (ℓ k) (D k) wOld ≤
          4 * C / (n k : ℝ) ^ α +
            2 * √(Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ)))} := by
  refine (safety_generalization_bound hm D hn ℓ hmeas hbdd hsep hrad hδ hδ1).trans
    (measureReal_mono fun cD hcD k ↦ ?_)
  have hemp : empiricalTaskLoss (ℓ k) (cD k) (wNew cD) - empiricalTaskLoss (ℓ k) (cD k) wOld ≤ 0 :=
    sub_nonpos.mpr ((empiricalDevelopmentalSafety_iff.mp (hsafe cD)) k)
  linarith [hcD k (wNew cD) wOld]

/-- Specialization of the Remark to any empirical retention-constrained optimizer solving
`IsRetentionMinimizer (F cD) ℓ cD wOld (wNew cD)` (`\eqref{eqn:cons_population}`). -/
theorem safety_generalization_of_isRetentionMinimizer {W Z : Type*} [MeasurableSpace Z]
    {m : ℕ} (hm : 0 < m) (D : Fin m → Measure Z) [∀ k, IsProbabilityMeasure (D k)]
    {n : Fin m → ℕ} (hn : ∀ k, 0 < n k) (ℓ : Fin m → W → Z → ℝ)
    (hmeas : ∀ k w, Measurable (ℓ k w)) (hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k))) {C α : ℝ}
    (hrad : ∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
      C / (n k : ℝ) ^ α)
    (F : (∀ k : Fin m, Fin (n k) → Z) → W → ℝ) (wOld : W)
    (wNew : (∀ k : Fin m, Fin (n k) → Z) → W)
    (hmin : ∀ cD, IsRetentionMinimizer (F cD) ℓ cD wOld (wNew cD))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun k : Fin m ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
      {cD : ∀ k : Fin m, Fin (n k) → Z | ∀ k : Fin m,
        expectedTaskLoss (ℓ k) (D k) (wNew cD) - expectedTaskLoss (ℓ k) (D k) wOld ≤
          4 * C / (n k : ℝ) ^ α +
            2 * √(Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ)))} :=
  safety_generalization_of_empiricalDevelopmentalSafety hm D hn ℓ hmeas hbdd hsep hrad wOld wNew
    (fun cD ↦ (isRetentionMinimizer_iff.mp (hmin cD)).1) hδ hδ1

/-- **Worst-case $n_{\min} = \min_k n_k$ statistical safety bound** (Remark, line 640): when
`0 ≤ C`, `0 ≤ α`, and `EmpiricalDevelopmentalSafety` holds, every protected task's population
retention error is bounded uniformly by
$4 C / n_{\min}^\alpha + 2 \sqrt{\ln(2 m / \delta) / (2 n_{\min})}$ with probability at least
$1 - \delta$. -/
theorem safety_generalization_minSampleSize_of_empiricalDevelopmentalSafety {W Z : Type*}
    [MeasurableSpace Z] {m : ℕ} (hm : 0 < m) (D : Fin m → Measure Z)
    [∀ k, IsProbabilityMeasure (D k)] {n : Fin m → ℕ} (hn : ∀ k, 0 < n k)
    (ℓ : Fin m → W → Z → ℝ) (hmeas : ∀ k w, Measurable (ℓ k w))
    (hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k))) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hrad : ∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
      C / (n k : ℝ) ^ α)
    (wOld : W) (wNew : (∀ k : Fin m, Fin (n k) → Z) → W)
    (hsafe : ∀ cD, EmpiricalDevelopmentalSafety ℓ cD wOld (wNew cD))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun k : Fin m ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
      {cD : ∀ k : Fin m, Fin (n k) → Z | ∀ k : Fin m,
        expectedTaskLoss (ℓ k) (D k) (wNew cD) - expectedTaskLoss (ℓ k) (D k) wOld ≤
          4 * C / (minSampleSize hm n : ℝ) ^ α +
            2 * √(Real.log (2 * (m : ℝ) / δ) / (2 * (minSampleSize hm n : ℝ)))} := by
  have hmin_pos : (0 : ℝ) < (minSampleSize hm n : ℝ) :=
    Nat.cast_pos.mpr (minSampleSize_pos hm hn)
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  refine (safety_generalization_of_empiricalDevelopmentalSafety hm D hn ℓ hmeas hbdd hsep hrad
    wOld wNew hsafe hδ hδ1).trans (measureReal_mono fun cD hcD k ↦ ?_)
  have hn_le : (minSampleSize hm n : ℝ) ≤ (n k : ℝ) :=
    Nat.cast_le.mpr (minSampleSize_le hm n k)
  have hrpow_le : (minSampleSize hm n : ℝ) ^ α ≤ (n k : ℝ) ^ α :=
    Real.rpow_le_rpow hmin_pos.le hn_le hα
  have hterm1 : 4 * C / (n k : ℝ) ^ α ≤ 4 * C / (minSampleSize hm n : ℝ) ^ α :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hmin_pos α) hrpow_le
  have hdiv_le : Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ)) ≤
      Real.log (2 * (m : ℝ) / δ) / (2 * (minSampleSize hm n : ℝ)) :=
    div_le_div_of_nonneg_left hlog_nn (by positivity) (by linarith)
  have hterm2 : 2 * √(Real.log (2 * (m : ℝ) / δ) / (2 * (n k : ℝ))) ≤
      2 * √(Real.log (2 * (m : ℝ) / δ) / (2 * (minSampleSize hm n : ℝ))) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) zero_le_two
  exact (hcD k).trans (add_le_add hterm1 hterm2)

/-- **Post-Lemma-2 Remark (`O(n_min^{-α})` rate)** (line 640): when `0 ≤ C` and `0 ≤ α ≤ 1 / 2`,
since `n_min ≥ 1` implies `n_min ^ α ≤ √n_min`, the Hoeffding term
`2 * √(Real.log (2 * m / δ) / (2 * n_min)) = √(2 * Real.log (2 * m / δ)) / √n_min` is dominated
by `√(2 * Real.log (2 * m / δ)) / n_min ^ α`, collapsing the statistical safety bound for any
empirically safe continual learner to the single-term $O(n_{\min}^{-\alpha})$ rate
`(4 * C + √(2 * Real.log (2 * m / δ))) / (minSampleSize hm n : ℝ) ^ α`. -/
theorem safety_generalization_pow_rate_of_empiricalDevelopmentalSafety {W Z : Type*}
    [MeasurableSpace Z] {m : ℕ} (hm : 0 < m) (D : Fin m → Measure Z)
    [∀ k, IsProbabilityMeasure (D k)] {n : Fin m → ℕ} (hn : ∀ k, 0 < n k)
    (ℓ : Fin m → W → Z → ℝ) (hmeas : ∀ k w, Measurable (ℓ k w))
    (hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k))) {C α : ℝ} (hC : 0 ≤ C)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hrad : ∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
      C / (n k : ℝ) ^ α)
    (wOld : W) (wNew : (∀ k : Fin m, Fin (n k) → Z) → W)
    (hsafe : ∀ cD, EmpiricalDevelopmentalSafety ℓ cD wOld (wNew cD))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun k : Fin m ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
      {cD : ∀ k : Fin m, Fin (n k) → Z | ∀ k : Fin m,
        expectedTaskLoss (ℓ k) (D k) (wNew cD) - expectedTaskLoss (ℓ k) (D k) wOld ≤
          (4 * C + √(2 * Real.log (2 * (m : ℝ) / δ))) /
            (minSampleSize hm n : ℝ) ^ α} := by
  have hmin_pos_nat : 0 < minSampleSize hm n := minSampleSize_pos hm hn
  have hmin_pos : (0 : ℝ) < (minSampleSize hm n : ℝ) := Nat.cast_pos.mpr hmin_pos_nat
  have hmin_ge_one : (1 : ℝ) ≤ (minSampleSize hm n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hmin_pos_nat
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  refine (safety_generalization_minSampleSize_of_empiricalDevelopmentalSafety hm D hn ℓ hmeas hbdd
    hsep hC hα0 hrad wOld wNew hsafe hδ hδ1).trans (measureReal_mono fun cD hcD k ↦ ?_)
  set N : ℝ := (minSampleSize hm n : ℝ)
  set L : ℝ := Real.log (2 * (m : ℝ) / δ)
  have hs2_sq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt zero_le_two
  have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsN : √N ≠ 0 := (Real.sqrt_pos.mpr hmin_pos).ne'
  have hsqrt_eq : 2 * √(L / (2 * N)) = √(2 * L) / √N := by
    rw [Real.sqrt_div hlog_nn, Real.sqrt_mul zero_le_two N, Real.sqrt_mul zero_le_two L]
    calc 2 * (√L / (√2 * √N))
        = (√2 * √2) * (√L / (√2 * √N)) := by rw [hs2_sq]
      _ = (√2 * √L) / √N := by field_simp
  have hpow_le : N ^ α ≤ √N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hmin_ge_one hα1
  have hterm2 : √(2 * L) / √N ≤ √(2 * L) / N ^ α :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hmin_pos α) hpow_le
  have hbound : 4 * C / N ^ α + 2 * √(L / (2 * N)) ≤ (4 * C + √(2 * L)) / N ^ α := by
    calc 4 * C / N ^ α + 2 * √(L / (2 * N))
        = 4 * C / N ^ α + √(2 * L) / √N := by rw [hsqrt_eq]
      _ ≤ 4 * C / N ^ α + √(2 * L) / N ^ α := add_le_add le_rfl hterm2
      _ = (4 * C + √(2 * L)) / N ^ α := (add_div _ _ _).symm
  exact (hcD k).trans hbound

/-- **Post-Lemma-2 Remark (`O(n_min^{-α})` rate for retention minimizers)** (line 640):
specialization of `safety_generalization_pow_rate_of_empiricalDevelopmentalSafety` to any
retention-constrained empirical minimizer solving
`IsRetentionMinimizer (F cD) ℓ cD wOld (wNew cD)` (`\eqref{eqn:cons_population}`). -/
theorem safety_generalization_pow_rate_of_isRetentionMinimizer {W Z : Type*}
    [MeasurableSpace Z] {m : ℕ} (hm : 0 < m) (D : Fin m → Measure Z)
    [∀ k, IsProbabilityMeasure (D k)] {n : Fin m → ℕ} (hn : ∀ k, 0 < n k)
    (ℓ : Fin m → W → Z → ℝ) (hmeas : ∀ k w, Measurable (ℓ k w))
    (hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k))) {C α : ℝ} (hC : 0 ≤ C)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hrad : ∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
      C / (n k : ℝ) ^ α)
    (F : (∀ k : Fin m, Fin (n k) → Z) → W → ℝ) (wOld : W)
    (wNew : (∀ k : Fin m, Fin (n k) → Z) → W)
    (hmin : ∀ cD, IsRetentionMinimizer (F cD) ℓ cD wOld (wNew cD))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun k : Fin m ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
      {cD : ∀ k : Fin m, Fin (n k) → Z | ∀ k : Fin m,
        expectedTaskLoss (ℓ k) (D k) (wNew cD) - expectedTaskLoss (ℓ k) (D k) wOld ≤
          (4 * C + √(2 * Real.log (2 * (m : ℝ) / δ))) /
            (minSampleSize hm n : ℝ) ^ α} :=
  safety_generalization_pow_rate_of_empiricalDevelopmentalSafety hm D hn ℓ hmeas hbdd hsep hC hα0
    hα1 hrad wOld wNew (fun cD ↦ (isRetentionMinimizer_iff.mp (hmin cD)).1) hδ hδ1

end RetentionRemark

/-! ### 4. Joint Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

private noncomputable def unitBallProj (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 + ‖v‖)⁻¹ • v

private lemma norm_unitBallProj_le_one (v : EuclideanSpace ℝ (Fin 2)) :
    ‖unitBallProj v‖ ≤ 1 := by
  have hpos : 0 < 1 + ‖v‖ := by positivity
  rw [unitBallProj, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (inv_mul_le_iff₀ hpos).mpr (by linarith [norm_nonneg v])

private lemma continuous_unitBallProj : Continuous unitBallProj :=
  ((continuous_const.add continuous_norm).inv₀
    (fun v ↦ (by linarith [norm_nonneg v] : (0 : ℝ) < 1 + ‖v‖).ne')).smul continuous_id

private noncomputable def witnessImgEnc (_w : EuclideanSpace ℝ (Fin 2)) (x : Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  unitBallProj (WithLp.toLp 2 x)

private noncomputable def witnessTxtEnc (w : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  if c = 0 then unitBallProj w else -unitBallProj w

private noncomputable def normalizedClipCELoss (w : EuclideanSpace ℝ (Fin 2))
    (p : (Fin 2 → ℝ) × Fin 2) : ℝ :=
  clipCrossEntropyLoss witnessImgEnc witnessTxtEnc id 2 w p / (Real.log 2 + 1)

private lemma normalizedClipCELoss_mem_Icc (w : EuclideanSpace ℝ (Fin 2))
    (p : (Fin 2 → ℝ) × Fin 2) :
    normalizedClipCELoss w p ∈ Icc (0 : ℝ) 1 := by
  have hden_pos : 0 < Real.log 2 + 1 := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have htxt : ∀ c : Fin 2, ‖witnessTxtEnc w (id c)‖ ≤ 1 := fun c ↦ by
    dsimp [witnessTxtEnc]
    split_ifs <;> simp [norm_unitBallProj_le_one]
  have hce := clipCrossEntropyLoss_mem_Icc_of_norm_le_one (E₁ := witnessImgEnc)
    (E₂ := witnessTxtEnc) (prompt := id) (τ₀ := 2) zero_lt_two (w := w) (p := p)
    (norm_unitBallProj_le_one _) htxt
  have hub : Real.log (Fintype.card (Fin 2) : ℝ) + 2 / (2 : ℝ) = Real.log 2 + 1 := by
    rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num]; norm_num
  rw [hub] at hce
  exact ⟨div_nonneg hce.1 hden_pos.le, (div_le_one hden_pos).mpr hce.2⟩

private lemma continuous_normalizedClipCELoss (p : (Fin 2 → ℝ) × Fin 2) :
    Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ normalizedClipCELoss w p) := by
  have htxt_cont : ∀ c : Fin 2, Continuous (fun w ↦ witnessTxtEnc w c) := fun c ↦ by
    by_cases hc : c = 0 <;> simp [witnessTxtEnc, hc, continuous_unitBallProj]
  have hlogit_cont : ∀ c : Fin 2,
      Continuous (fun w ↦ clipLogit witnessImgEnc witnessTxtEnc w p.1 c) := fun c ↦ by
    simp_rw [clipLogit_apply, witnessImgEnc]
    exact continuous_const.inner (htxt_cont c)
  have hexp_cont : ∀ c : Fin 2,
      Continuous (fun w ↦ Real.exp (clipLogit witnessImgEnc witnessTxtEnc w p.1 c / 2)) :=
    fun c ↦ Real.continuous_exp.comp ((hlogit_cont c).div_const 2)
  have hsum_cont : Continuous (fun w ↦
      ∑ c : Fin 2, Real.exp (clipLogit witnessImgEnc witnessTxtEnc w p.1 c / 2)) := by
    simp_rw [Fin.sum_univ_two]
    exact (hexp_cont 0).add (hexp_cont 1)
  have hsum_pos : ∀ w, 0 <
      ∑ c : Fin 2, Real.exp (clipLogit witnessImgEnc witnessTxtEnc w p.1 c / 2) := fun w ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hquot_cont : Continuous (fun w ↦
      Real.exp (clipLogit witnessImgEnc witnessTxtEnc w p.1 p.2 / 2) /
        ∑ c : Fin 2, Real.exp (clipLogit witnessImgEnc witnessTxtEnc w p.1 c / 2)) :=
    (hexp_cont p.2).div hsum_cont fun w ↦ (hsum_pos w).ne'
  have hquot_ne : ∀ w,
      Real.exp (clipLogit witnessImgEnc witnessTxtEnc w p.1 p.2 / 2) /
        (∑ c : Fin 2, Real.exp (clipLogit witnessImgEnc witnessTxtEnc w p.1 c / 2)) ≠ 0 :=
    fun w ↦ (div_pos (Real.exp_pos _) (hsum_pos w)).ne'
  simp_rw [normalizedClipCELoss, clipCrossEntropyLoss_apply, id_eq]
  exact (Continuous.neg (Continuous.log hquot_cont hquot_ne)).div_const _

private lemma measurable_normalizedClipCELoss (w : EuclideanSpace ℝ (Fin 2)) :
    Measurable (normalizedClipCELoss w) := by
  have himg_cont : Continuous (fun x : Fin 2 → ℝ ↦ witnessImgEnc w x) :=
    continuous_unitBallProj.comp (PiLp.continuous_toLp 2 _)
  have hlogit_meas : ∀ c : Fin 2,
      Measurable (fun p : (Fin 2 → ℝ) × Fin 2 ↦
        clipLogit witnessImgEnc witnessTxtEnc w p.1 c) := fun c ↦ by
    simp_rw [clipLogit_apply]
    exact (himg_cont.inner continuous_const).measurable.comp measurable_fst
  have hnum_logit : Measurable (fun p : (Fin 2 → ℝ) × Fin 2 ↦
      clipLogit witnessImgEnc witnessTxtEnc w p.1 p.2) := by
    have heq : (fun p : (Fin 2 → ℝ) × Fin 2 ↦ clipLogit witnessImgEnc witnessTxtEnc w p.1 p.2) =
        fun p ↦ if p.2 = 0 then clipLogit witnessImgEnc witnessTxtEnc w p.1 0
          else clipLogit witnessImgEnc witnessTxtEnc w p.1 1 := by
      ext ⟨x, y⟩; fin_cases y <;> rfl
    rw [heq]
    exact Measurable.ite ((MeasurableSet.singleton (0 : Fin 2)).preimage measurable_snd)
      (hlogit_meas 0) (hlogit_meas 1)
  have hnum_meas : Measurable (fun p : (Fin 2 → ℝ) × Fin 2 ↦
      Real.exp (clipLogit witnessImgEnc witnessTxtEnc w p.1 p.2 / 2)) :=
    Real.continuous_exp.measurable.comp (hnum_logit.div_const 2)
  have hden_meas : Measurable (fun p : (Fin 2 → ℝ) × Fin 2 ↦
      ∑ c : Fin 2, Real.exp (clipLogit witnessImgEnc witnessTxtEnc w p.1 c / 2)) :=
    Finset.measurable_sum Finset.univ fun c _ ↦
      Real.continuous_exp.measurable.comp ((hlogit_meas c).div_const 2)
  change Measurable fun p ↦ normalizedClipCELoss w p
  simp_rw [normalizedClipCELoss, clipCrossEntropyLoss_apply, id_eq]
  exact (Measurable.neg (Real.measurable_log.comp (hnum_meas.div hden_meas))).div_const _

/-- Concrete non-vacuity witness on `W = EuclideanSpace ℝ (Fin 2)` with `m = 2` protected tasks,
distinct task distributions `D 0 ≠ D 1`, distinct sample sizes `n = ![4, 9]`, and normalized CLIP
cross-entropy loss `normalizedClipCELoss` (`[0, 1]`-valued and strictly parameter-dependent),
jointly satisfying every hypothesis of `safety_generalization_bound` at canonical decay exponent
`α = 1 / 2` and confidence `1 - 1 / 2`. -/
theorem exists_clip_safety_generalization_witness :
    ∃ (D : Fin 2 → Measure ((Fin 2 → ℝ) × Fin 2)) (n : Fin 2 → ℕ)
      (ℓ : Fin 2 → EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) × Fin 2 → ℝ)
      (wNew wOld : EuclideanSpace ℝ (Fin 2)),
      (∀ k, IsProbabilityMeasure (D k)) ∧
      D 0 ≠ D 1 ∧
      (∀ k, 0 < n k) ∧ n 0 ≠ n 1 ∧
      (∀ k w, Measurable (ℓ k w)) ∧
      (∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, HasCountablePointwiseDense (range (ℓ k))) ∧
      (∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
        (3 : ℝ) / (n k : ℝ) ^ (1 / 2 : ℝ)) ∧
      expectedTaskLoss (ℓ 0) (D 0) wNew < expectedTaskLoss (ℓ 0) (D 0) wOld ∧
      1 - (1 / 2 : ℝ) ≤
        (Measure.pi fun k : Fin 2 ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
          {cD : ∀ k : Fin 2, Fin (n k) → (Fin 2 → ℝ) × Fin 2 |
            ∀ (k : Fin 2) (w₁ w₂ : EuclideanSpace ℝ (Fin 2)),
              expectedTaskLoss (ℓ k) (D k) w₁ - expectedTaskLoss (ℓ k) (D k) w₂ ≤
                empiricalTaskLoss (ℓ k) (cD k) w₁ - empiricalTaskLoss (ℓ k) (cD k) w₂ +
                  4 * (3 : ℝ) / (n k : ℝ) ^ (1 / 2 : ℝ) +
                  2 * √(Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) / (2 * (n k : ℝ)))} := by
  let p₀ : (Fin 2 → ℝ) × Fin 2 := (![1, 0], 0)
  let p₁ : (Fin 2 → ℝ) × Fin 2 := (![0, 1], 1)
  let D : Fin 2 → Measure ((Fin 2 → ℝ) × Fin 2) := fun k ↦
    if k = 0 then Measure.dirac p₀ else Measure.dirac p₁
  have hProb : ∀ k : Fin 2, IsProbabilityMeasure (D k) := fun k ↦ by
    dsimp [D]; split_ifs <;> infer_instance
  let n : Fin 2 → ℕ := fun k ↦ if k = 0 then 4 else 9
  let ℓ : Fin 2 → EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) × Fin 2 → ℝ :=
    fun _ ↦ normalizedClipCELoss
  let wOld : EuclideanSpace ℝ (Fin 2) := 0
  let wNew : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hD_ne : D 0 ≠ D 1 := by
    intro heq
    have hp_ne : p₀ ≠ p₁ := fun h ↦ by
      have h2 := congrArg Prod.snd h
      norm_num [p₀, p₁] at h2
    have hmeas_p₀ : MeasurableSet ({p₀} : Set ((Fin 2 → ℝ) × Fin 2)) :=
      MeasurableSet.singleton p₀
    have hval := congrArg (fun μ : Measure ((Fin 2 → ℝ) × Fin 2) ↦ μ {p₀}) heq
    simp [D, Measure.dirac_apply' _ hmeas_p₀, hp_ne.symm] at hval
  have hn_pos : ∀ k : Fin 2, 0 < n k := fun k ↦ by fin_cases k <;> decide
  have hn_ne : n 0 ≠ n 1 := by decide
  have hmeas : ∀ k w, Measurable (ℓ k w) := fun _ w ↦ measurable_normalizedClipCELoss w
  have hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1 := fun _ w z ↦ normalizedClipCELoss_mem_Icc w z
  have hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k)) := fun _ ↦ by
    rw [← image_univ]
    exact hasCountablePointwiseDense_image_of_continuous univ normalizedClipCELoss
      continuous_normalizedClipCELoss
  have hrad : ∀ k : Fin 2,
      populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
        (3 : ℝ) / (n k : ℝ) ^ (1 / 2 : ℝ) := fun k ↦ by
    have habs : ∀ f ∈ range (ℓ k), ∀ z, |f z| ≤ (1 : ℝ) := fun f hf z ↦ by
      rcases hf with ⟨w, rfl⟩
      exact abs_le.mpr ⟨by linarith [(normalizedClipCELoss_mem_Icc w z).1],
        (normalizedClipCELoss_mem_Icc w z).2⟩
    have hle1 : populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤ 1 := by
      obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep k
      rw [populationRademacherComplexity_eq_of_pointwiseDense (D k) (Fin (n k)) hsub habs hlim,
        populationRademacherComplexity_def]
      refine (integral_mono
        (integrable_empiricalRademacherComplexity_of_bdd (D k) hcnt
          (fun f hf ↦ by rcases hsub hf with ⟨w, rfl⟩; exact measurable_normalizedClipCELoss w)
          zero_le_one (fun f hf z ↦ habs f (hsub hf) z))
        (integrable_const (1 : ℝ)) fun x ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      exact (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
        ⟨1, fun f hf i ↦ habs f (hsub hf) (x i)⟩).trans
        (absEmpiricalRademacherComplexity_le_of_bdd zero_le_one fun f hf i ↦ habs f (hsub hf) (x i))
    refine hle1.trans ?_
    fin_cases k
    · change (1 : ℝ) ≤ 3 / (4 : ℝ) ^ (1 / 2 : ℝ)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul zero_le_two]
      norm_num
    · change (1 : ℝ) ≤ 3 / (9 : ℝ) ^ (1 / 2 : ℝ)
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← Real.rpow_natCast (3 : ℝ) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
  have hlt_loss : expectedTaskLoss (ℓ 0) (D 0) wNew < expectedTaskLoss (ℓ 0) (D 0) wOld := by
    have hmp₀ : MeasurableSingletonClass ((Fin 2 → ℝ) × Fin 2) := inferInstance
    rw [expectedTaskLoss_apply, expectedTaskLoss_apply]
    change ∫ z, normalizedClipCELoss wNew z ∂Measure.dirac p₀ <
      ∫ z, normalizedClipCELoss wOld z ∂Measure.dirac p₀
    rw [integral_dirac, integral_dirac]
    dsimp only [normalizedClipCELoss]
    have hden_pos : 0 < Real.log 2 + 1 := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    refine div_lt_div_of_pos_right ?_ hden_pos
    have hwOld_val : clipCrossEntropyLoss witnessImgEnc witnessTxtEnc id 2 wOld p₀ =
        Real.log 2 := by
      simp [clipCrossEntropyLoss_apply, clipLogit_apply, witnessTxtEnc, wOld, unitBallProj,
        div_eq_inv_mul]
    have hwNew_norm : ‖wNew‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [wNew]
    have hwNew_inner : ⟪unitBallProj wNew, unitBallProj wNew⟫_ℝ = (1 / 4 : ℝ) := by
      rw [unitBallProj, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hwNew_norm]
      norm_num
    have hwNew_val : clipCrossEntropyLoss witnessImgEnc witnessTxtEnc id 2 wNew p₀ =
        -Real.log (Real.exp (1 / 8) / (Real.exp (1 / 8) + Real.exp (-1 / 8))) := by
      simp only [clipCrossEntropyLoss_apply, clipLogit_apply, witnessImgEnc, witnessTxtEnc, p₀,
        id_eq, Fin.sum_univ_two]
      change -Real.log (Real.exp (⟪unitBallProj wNew, unitBallProj wNew⟫_ℝ / 2) /
        (Real.exp (⟪unitBallProj wNew, unitBallProj wNew⟫_ℝ / 2) +
          Real.exp (⟪unitBallProj wNew, -unitBallProj wNew⟫_ℝ / 2))) = _
      rw [inner_neg_right, hwNew_inner]
      norm_num
    rw [hwOld_val, hwNew_val, show Real.log 2 = -Real.log (1 / 2) by
      rw [one_div, Real.log_inv, neg_neg], neg_lt_neg_iff]
    have hsum_pos : 0 < Real.exp (1 / 8) + Real.exp (-1 / 8) := by positivity
    refine Real.log_lt_log (by norm_num) ?_
    rw [div_lt_div_iff₀ zero_lt_two hsum_pos]
    have hexp_lt : Real.exp (-1 / 8 : ℝ) < Real.exp (1 / 8 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact ⟨D, n, ℓ, wNew, wOld, hProb, hD_ne, hn_pos, hn_ne, hmeas, hbdd, hsep, hrad, hlt_loss,
    safety_generalization_bound (by decide : 0 < 2) D hn_pos ℓ hmeas hbdd hsep hrad
      (by norm_num) (by norm_num)⟩

/-- Concrete non-vacuity witness instantiating the CLIP zero-one argmax classification loss
`clipZeroOneLoss (clipArgmaxPred E₁ E₂ id)` from `Defs.lean` across `m = 2` protected tasks on
`W = EuclideanSpace ℝ (Fin 2)` and finite image-label pairs `Z = Fin 2 × Fin 2` (embedded into
`EuclideanSpace ℝ (Fin 2)` via unit-ball-normalized basis encoders `E₁`, `E₂`) with distinct task
distributions `D 0 ≠ D 1`, distinct sample sizes `n = ![4, 9]` (`minSampleSize = 4`), active
parameter improvement `expectedTaskLoss (ℓ 0) (D 0) (wNew cD₀) < expectedTaskLoss (ℓ 0) (D 0) wOld`,
and the single-term $O(n_{\min}^{-1/2})$ retention generalization bound
`safety_generalization_pow_rate_of_empiricalDevelopmentalSafety`. -/
theorem exists_clipZeroOne_safety_generalization_witness :
    ∃ (E₁ : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (E₂ : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (D : Fin 2 → Measure (Fin 2 × Fin 2)) (n : Fin 2 → ℕ)
      (ℓ : Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 2 × Fin 2 → ℝ)
      (wOld : EuclideanSpace ℝ (Fin 2))
      (wNew : (∀ k : Fin 2, Fin (n k) → Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ w x, ‖E₁ w x‖ ≤ 1) ∧
      (∀ w c, ‖E₂ w c‖ ≤ 1) ∧
      (∀ k, ℓ k = clipZeroOneLoss (clipArgmaxPred E₁ E₂ id)) ∧
      (∀ k, IsProbabilityMeasure (D k)) ∧
      D 0 ≠ D 1 ∧
      (∀ k, 0 < n k) ∧ n 0 ≠ n 1 ∧
      (∀ k w, Measurable (ℓ k w)) ∧
      (∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, HasCountablePointwiseDense (range (ℓ k))) ∧
      (∀ k, populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
        (3 : ℝ) / (n k : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∀ cD, EmpiricalDevelopmentalSafety ℓ cD wOld (wNew cD)) ∧
      (∃ cD, expectedTaskLoss (ℓ 0) (D 0) (wNew cD) < expectedTaskLoss (ℓ 0) (D 0) wOld) ∧
      1 - (1 / 2 : ℝ) ≤
        (Measure.pi fun k : Fin 2 ↦ Measure.pi fun _ : Fin (n k) ↦ D k).real
          {cD : ∀ k : Fin 2, Fin (n k) → Fin 2 × Fin 2 | ∀ k : Fin 2,
            expectedTaskLoss (ℓ k) (D k) (wNew cD) - expectedTaskLoss (ℓ k) (D k) wOld ≤
              (4 * (3 : ℝ) + √(2 * Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)))) /
                (minSampleSize (by decide : 0 < 2) n : ℝ) ^ (1 / 2 : ℝ)} := by
  let E₁ : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ x ↦ if x = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
  let E₂ : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) := witnessTxtEnc
  let p₀ : Fin 2 × Fin 2 := (0, 0)
  let p₁ : Fin 2 × Fin 2 := (1, 1)
  let D : Fin 2 → Measure (Fin 2 × Fin 2) := fun k ↦
    if k = 0 then Measure.dirac p₀ else Measure.dirac p₁
  have hProb : ∀ k : Fin 2, IsProbabilityMeasure (D k) := fun k ↦ by
    dsimp [D]; split_ifs <;> infer_instance
  let n : Fin 2 → ℕ := fun k ↦ if k = 0 then 4 else 9
  let ℓ₀ : EuclideanSpace ℝ (Fin 2) → Fin 2 × Fin 2 → ℝ :=
    clipZeroOneLoss (clipArgmaxPred E₁ E₂ id)
  let ℓ : Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 2 × Fin 2 → ℝ := fun _ ↦ ℓ₀
  let wOld : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let wCand : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let wNew : (∀ k : Fin 2, Fin (n k) → Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun cD ↦
      if ∀ k : Fin 2, empiricalTaskLoss (ℓ k) (cD k) wCand ≤ empiricalTaskLoss (ℓ k) (cD k) wOld
      then wCand else wOld
  have hE₁ : ∀ w x, ‖E₁ w x‖ ≤ 1 := fun _ x ↦ by
    dsimp [E₁]
    split_ifs <;> simp [EuclideanSpace.norm_eq]
  have hE₂ : ∀ w c, ‖E₂ w c‖ ≤ 1 := fun w c ↦ by
    dsimp [E₂, witnessTxtEnc]
    split_ifs <;> simp [norm_unitBallProj_le_one]
  have hD_ne : D 0 ≠ D 1 := by
    intro heq
    have hp_ne : p₀ ≠ p₁ := by decide
    have hmeas_p₀ : MeasurableSet ({p₀} : Set (Fin 2 × Fin 2)) := MeasurableSet.singleton p₀
    have hval := congrArg (fun μ : Measure (Fin 2 × Fin 2) ↦ μ {p₀}) heq
    simp [D, Measure.dirac_apply' _ hmeas_p₀, hp_ne.symm] at hval
  have hn_pos : ∀ k : Fin 2, 0 < n k := fun k ↦ by fin_cases k <;> decide
  have hn_ne : n 0 ≠ n 1 := by decide
  have hmeas : ∀ k w, Measurable (ℓ k w) := fun _ _ ↦ Measurable.of_discrete
  have hbdd : ∀ k w z, ℓ k w z ∈ Icc (0 : ℝ) 1 := fun _ w z ↦
    clipZeroOneLoss_clipArgmaxPred_mem_Icc E₁ E₂ id w z
  have hsep : ∀ k, HasCountablePointwiseDense (range (ℓ k)) := fun _ ↦ by
    classical
    have hsub : range ℓ₀ ⊆ {f : Fin 2 × Fin 2 → ℝ | ∀ z, f z = 0 ∨ f z = 1} := by
      rintro _ ⟨w, rfl⟩ z
      dsimp [ℓ₀]
      rw [clipZeroOneLoss_def]
      dsimp only
      split_ifs <;> simp
    have hfin_S : Finite {f : Fin 2 × Fin 2 → ℝ | ∀ z, f z = 0 ∨ f z = 1} := by
      refine Finite.of_injective (fun f z ↦ decide (f.1 z = 0)) fun f g hfg ↦ ?_
      ext z
      have hz := congrFun hfg z
      rcases f.2 z with hf | hf <;> rcases g.2 z with hg | hg <;> simp_all
    exact HasCountablePointwiseDense.of_countable
      ((Set.finite_coe_iff.mp hfin_S).subset hsub).countable
  have hrad : ∀ k : Fin 2,
      populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤
        (3 : ℝ) / (n k : ℝ) ^ (1 / 2 : ℝ) := fun k ↦ by
    have habs : ∀ f ∈ range (ℓ k), ∀ z, |f z| ≤ (1 : ℝ) := fun f hf z ↦ by
      rcases hf with ⟨w, rfl⟩
      exact abs_le.mpr ⟨by linarith [(hbdd k w z).1], (hbdd k w z).2⟩
    have hle1 : populationRademacherComplexity (Fin (n k)) (D k) (range (ℓ k)) ≤ 1 := by
      obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep k
      rw [populationRademacherComplexity_eq_of_pointwiseDense (D k) (Fin (n k)) hsub habs hlim,
        populationRademacherComplexity_def]
      refine (integral_mono
        (integrable_empiricalRademacherComplexity_of_bdd (D k) hcnt
          (fun f hf ↦ by rcases hsub hf with ⟨w, rfl⟩; exact hmeas k w)
          zero_le_one (fun f hf z ↦ habs f (hsub hf) z))
        (integrable_const (1 : ℝ)) fun x ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      exact (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
        ⟨1, fun f hf i ↦ habs f (hsub hf) (x i)⟩).trans
        (absEmpiricalRademacherComplexity_le_of_bdd zero_le_one fun f hf i ↦ habs f (hsub hf) (x i))
    refine hle1.trans ?_
    fin_cases k
    · change (1 : ℝ) ≤ 3 / (4 : ℝ) ^ (1 / 2 : ℝ)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul zero_le_two]
      norm_num
    · change (1 : ℝ) ≤ 3 / (9 : ℝ) ^ (1 / 2 : ℝ)
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← Real.rpow_natCast (3 : ℝ) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
  have him0_old : ⟪WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ), wOld⟫_ℝ = -1 := by
    simp [wOld, EuclideanSpace.inner_eq_star_dotProduct]
  have him0_cand : ⟪WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ), wCand⟫_ℝ = 1 := by
    simp [wCand, EuclideanSpace.inner_eq_star_dotProduct]
  have him1_old : ⟪WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ), wOld⟫_ℝ = -1 := by
    simp [wOld, EuclideanSpace.inner_eq_star_dotProduct]
  have him1_cand : ⟪WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ), wCand⟫_ℝ = -1 := by
    simp [wCand, EuclideanSpace.inner_eq_star_dotProduct]
  have hloss_old_0 : ℓ₀ wOld p₀ = 1 := by
    dsimp [ℓ₀]
    apply clipZeroOneLoss_clipArgmaxPred_eq_one_of_lt
    refine ⟨1, ?_⟩
    have hpos : 0 < 1 + ‖wOld‖ := by positivity
    simp only [clipLogit_apply, E₁, E₂, witnessTxtEnc, unitBallProj, p₀, id_eq]
    norm_num [inner_neg_right, real_inner_smul_right, him0_old]
    nlinarith [inv_pos.mpr hpos]
  have hloss_cand_0 : ℓ₀ wCand p₀ = 0 := by
    dsimp [ℓ₀]
    apply clipZeroOneLoss_clipArgmaxPred_eq_zero_of_strict
    intro c hc
    have hc1 : c = 1 := by
      fin_cases c
      · exact (hc rfl).elim
      · rfl
    subst hc1
    have hpos : 0 < 1 + ‖wCand‖ := by positivity
    simp only [clipLogit_apply, E₁, E₂, witnessTxtEnc, unitBallProj, p₀, id_eq]
    norm_num [inner_neg_right, real_inner_smul_right, him0_cand]
    nlinarith [inv_pos.mpr hpos]
  have hloss_old_1 : ℓ₀ wOld p₁ = 0 := by
    dsimp [ℓ₀]
    apply clipZeroOneLoss_clipArgmaxPred_eq_zero_of_strict
    intro c hc
    have hc0 : c = 0 := by
      fin_cases c
      · rfl
      · exact (hc rfl).elim
    subst hc0
    have hpos : 0 < 1 + ‖wOld‖ := by positivity
    simp only [clipLogit_apply, E₁, E₂, witnessTxtEnc, unitBallProj, p₁, id_eq]
    norm_num [inner_neg_right, real_inner_smul_right, him1_old]
    nlinarith [inv_pos.mpr hpos]
  have hloss_cand_1 : ℓ₀ wCand p₁ = 0 := by
    dsimp [ℓ₀]
    apply clipZeroOneLoss_clipArgmaxPred_eq_zero_of_strict
    intro c hc
    have hc0 : c = 0 := by
      fin_cases c
      · rfl
      · exact (hc rfl).elim
    subst hc0
    have hpos : 0 < 1 + ‖wCand‖ := by positivity
    simp only [clipLogit_apply, E₁, E₂, witnessTxtEnc, unitBallProj, p₁, id_eq]
    norm_num [inner_neg_right, real_inner_smul_right, him1_cand]
    nlinarith [inv_pos.mpr hpos]
  have hsafe : ∀ cD, EmpiricalDevelopmentalSafety ℓ cD wOld (wNew cD) := by
    intro cD
    rw [empiricalDevelopmentalSafety_iff]
    dsimp only [wNew]
    split_ifs with hcond
    · exact hcond
    · intro k; exact le_rfl
  have hlt_cand : ∃ cD,
      expectedTaskLoss (ℓ 0) (D 0) (wNew cD) < expectedTaskLoss (ℓ 0) (D 0) wOld := by
    let cD₀ : ∀ k : Fin 2, Fin (n k) → Fin 2 × Fin 2 := fun k _ ↦
      if k = 0 then p₀ else p₁
    have hwNew_cD₀ : wNew cD₀ = wCand := by
      refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot fun k ↦ ?_)
      have : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn_pos k)
      fin_cases k
      · change empiricalTaskLoss ℓ₀ (fun _ : Fin (n 0) ↦ p₀) wCand ≤
          empiricalTaskLoss ℓ₀ (fun _ : Fin (n 0) ↦ p₀) wOld
        rw [empiricalTaskLoss_apply, empiricalExpectation_const_sample,
          empiricalTaskLoss_apply, empiricalExpectation_const_sample, hloss_cand_0, hloss_old_0]
        exact zero_le_one
      · change empiricalTaskLoss ℓ₀ (fun _ : Fin (n 1) ↦ p₁) wCand ≤
          empiricalTaskLoss ℓ₀ (fun _ : Fin (n 1) ↦ p₁) wOld
        rw [empiricalTaskLoss_apply, empiricalExpectation_const_sample,
          empiricalTaskLoss_apply, empiricalExpectation_const_sample, hloss_cand_1, hloss_old_1]
    refine ⟨cD₀, ?_⟩
    have hmp₀ : MeasurableSingletonClass (Fin 2 × Fin 2) := inferInstance
    rw [hwNew_cD₀, expectedTaskLoss_apply, expectedTaskLoss_apply]
    change ∫ z, ℓ₀ wCand z ∂Measure.dirac p₀ < ∫ z, ℓ₀ wOld z ∂Measure.dirac p₀
    rw [integral_dirac, integral_dirac, hloss_cand_0, hloss_old_0]
    exact zero_lt_one
  have hgen := safety_generalization_pow_rate_of_empiricalDevelopmentalSafety (by decide : 0 < 2)
    D hn_pos ℓ hmeas hbdd hsep (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    le_rfl hrad wOld wNew hsafe (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨E₁, E₂, D, n, ℓ, wOld, wNew, hE₁, hE₂, fun _ ↦ rfl, hProb, hD_ne,
    hn_pos, hn_ne, hmeas, hbdd, hsep, hrad, hsafe, hlt_cand, hgen⟩

end NonVacuityWitness

end Papers.arxiv_2410_03955
