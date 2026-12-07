module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking
   interaction", arXiv:2306.07658v1, https://arxiv.org/abs/2306.07658, DOI:
   https://doi.org/10.3934/mcrf.2024029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07658.ContinuumFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Continuum Support Envelopes and One-Step Diameter Bounds

Formalization of history support diameters, inner-product support envelopes along characteristic
flows, uniform support-ball bounds, and the one-step history support diameter inequality for
Section 4 of Continelli and Pignotti, *Convergence to consensus results for Hegselmann-Krause type
models with attractive-lacking interaction* (`arXiv:2306.07658v1`).

## Main declarations

* History support diameters and envelopes at time `S`:
  `Papers.«arxiv-2306.07658».historySupportDiameterAt`,
  `Papers.«arxiv-2306.07658».maxInnerSupport`,
  `Papers.«arxiv-2306.07658».minInnerSupport`,
  `Papers.«arxiv-2306.07658».dist_le_historySupportDiameterAt`,
  `Papers.«arxiv-2306.07658».historySupportDiameterAt_le`.
* Envelope invariance and uniform ball bounds along characteristics:
  `Papers.«arxiv-2306.07658».inner_bounds_of_isContinuumHKSol`,
  `Papers.«arxiv-2306.07658».norm_le_initHistorySupportRadius_of_isContinuumHKSol`,
  `Papers.«arxiv-2306.07658».norm_sub_le_historySupportDiameterAt_of_isContinuumHKSol`,
  `Papers.«arxiv-2306.07658».historySupportDiameterAt_tseq_le_of_le`,
  `Papers.«arxiv-2306.07658».supportDiameter_le_historySupportDiameterAt_of_isContinuumHKSol`,
  `Papers.«arxiv-2306.07658».psiMinOnBall_le_of_isContinuumHKSol`,
  `Papers.«arxiv-2306.07658».historySupportDiameterAt_tseq_succ_le_weighted_sum`.

## Source correspondence

* Section 4 (`\eqref{kinetic}`–`d_X[g]`) and continuum analogues of Section 3 (`Lemma \ref{L1}`,
  Lemma 3.3, `Lemma \ref{L3}`, `Remark \ref{R1}`, `\eqref{decgen}`, `\eqref{n+1gen}`) in
  `main.tex` (`arXiv:2306.07658v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2306_07658

section ContinuumSupport

private lemma measure_support_nonempty {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] (ν : ProbabilityMeasure E) : (ν : Measure E).support.Nonempty :=
  Set.nonempty_iff_ne_empty.2 (mt Measure.support_eq_empty_iff.1 (IsProbabilityMeasure.ne_zero _))

private lemma continuous_of_psi_lipschitz {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖)) :
    Continuous (Function.uncurry ψ) := by
  obtain ⟨L, hL⟩ := hψ_lip
  let L' : ℝ := max L 0
  have hL'_pos : 0 < L' + 1 := by linarith [le_max_right L 0]
  rw [Metric.continuous_iff]
  rintro ⟨x₀, y₀⟩ ε hε
  refine ⟨ε / (2 * (L' + 1)), div_pos hε (by positivity), fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Real.dist_eq, Function.uncurry_apply_pair]
  have hdx : ‖x - x₀‖ < ε / (2 * (L' + 1)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_left _ _).trans_lt hxy
  have hdy : ‖y - y₀‖ < ε / (2 * (L' + 1)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_right _ _).trans_lt hxy
  have hsum : ‖y - y₀‖ + ‖x - x₀‖ < 2 * (ε / (2 * (L' + 1))) := by linarith
  calc |ψ x y - ψ x₀ y₀|
    _ ≤ L * (‖y - y₀‖ + ‖x - x₀‖) := hL x y x₀ y₀
    _ ≤ L' * (‖y - y₀‖ + ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_right (le_max_left L 0) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (L' + 1) * (‖y - y₀‖ + ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ < (L' + 1) * (2 * (ε / (2 * (L' + 1)))) := mul_lt_mul_of_pos_left hsum hL'_pos
    _ = ε := by field_simp

private lemma psiMinOnBall_le_influenceSupNorm {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K) (hψ_cont : Continuous (Function.uncurry ψ))
    {M : ℝ} (hM : 0 ≤ M) : psiMinOnBall ψ M ≤ influenceSupNorm ψ :=
  (psiMinOnBall_le hψ_cont (y := (0 : EuclideanSpace ℝ (Fin d))) (z := 0)
    (by simpa) (by simpa)).trans (psi_le_influenceSupNorm hψ_bdd 0 0)

private lemma psiMinOnBall_mul_exp_lt_one {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T αbar M : ℝ}
    (hT : 0 < T) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM : 0 ≤ M) :
    psiMinOnBall ψ M * Real.exp (-(influenceSupNorm ψ * T)) * αbar < 1 := by
  have hK : 0 < influenceSupNorm ψ := influenceSupNorm_pos hψ_pos hψ_bdd
  have hψ₀ : 0 < psiMinOnBall ψ M := psiMinOnBall_pos hψ_pos hψ_cont hM
  have hψ₀_le : psiMinOnBall ψ M ≤ influenceSupNorm ψ :=
    psiMinOnBall_le_influenceSupNorm hψ_bdd hψ_cont hM
  have hKT_pos : 0 < influenceSupNorm ψ * T := mul_pos hK hT
  have hlt_exp : influenceSupNorm ψ * T < Real.exp (influenceSupNorm ψ * T) := by
    linarith [Real.add_one_lt_exp hKT_pos.ne']
  calc psiMinOnBall ψ M * Real.exp (-(influenceSupNorm ψ * T)) * αbar
    _ ≤ influenceSupNorm ψ * Real.exp (-(influenceSupNorm ψ * T)) * T :=
        mul_le_mul (mul_le_mul_of_nonneg_right hψ₀_le (Real.exp_pos _).le) hαbar_le hαbar_pos.le
          (by positivity)
    _ = (influenceSupNorm ψ * T) * (Real.exp (influenceSupNorm ψ * T))⁻¹ := by
        rw [Real.exp_neg]; ring
    _ < Real.exp (influenceSupNorm ψ * T) * (Real.exp (influenceSupNorm ψ * T))⁻¹ :=
        mul_lt_mul_of_pos_right hlt_exp (inv_pos.2 (Real.exp_pos _))
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'

/-- History support diameter over `[S - τ, S]`:
`\mathrm{diam}(\bigcup_{s \in [S - \tau, S]} \mathrm{supp}\,\mu_s)`. -/
noncomputable def historySupportDiameterAt {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (S τ : ℝ) : ℝ :=
  Metric.diam (⋃ s ∈ Icc (S - τ) S, (μ s : Measure (EuclideanSpace ℝ (Fin d))).support)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».historySupportDiameterAt`. -/
lemma historySupportDiameterAt_def {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (S τ : ℝ) :
    historySupportDiameterAt μ S τ = Metric.diam
      (⋃ s ∈ Icc (S - τ) S, (μ s : Measure (EuclideanSpace ℝ (Fin d))).support) := rfl

/-- At `S = 0`, `historySupportDiameterAt μ 0 τ` equals `historySupportDiameter μ τ`. -/
@[simp, grind =] theorem historySupportDiameterAt_zero {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    historySupportDiameterAt μ 0 τ = historySupportDiameter μ τ := by
  rw [historySupportDiameterAt_def, historySupportDiameter_def]; simp only [zero_sub]

/-- At zero delay `τ = 0`, `historySupportDiameterAt μ S 0` equals `supportDiameter (μ S)`. -/
@[simp, grind =] theorem historySupportDiameterAt_zero_delay {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (S : ℝ) :
    historySupportDiameterAt μ S 0 = supportDiameter (μ S) := by
  simp [historySupportDiameterAt_def, supportDiameter_def]

/-- Nonnegativity of `Papers.«arxiv-2306.07658».historySupportDiameterAt`. -/
theorem historySupportDiameterAt_nonneg {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (S τ : ℝ) :
    0 ≤ historySupportDiameterAt μ S τ := Metric.diam_nonneg

/-- Distance between points in supports on `[S - τ, S]` is bounded by
`historySupportDiameterAt μ S τ` when the support union is bounded. -/
theorem dist_le_historySupportDiameterAt {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {S τ : ℝ}
    (hb : Bornology.IsBounded
      (⋃ r ∈ Icc (S - τ) S, (μ r : Measure (EuclideanSpace ℝ (Fin d))).support))
    {s t : ℝ} (hs : s ∈ Icc (S - τ) S) (ht : t ∈ Icc (S - τ) S)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (μ s : Measure (EuclideanSpace ℝ (Fin d))).support)
    (hy : y ∈ (μ t : Measure (EuclideanSpace ℝ (Fin d))).support) :
    dist x y ≤ historySupportDiameterAt μ S τ :=
  Metric.dist_le_diam_of_mem hb (mem_iUnion₂.2 ⟨s, hs, hx⟩) (mem_iUnion₂.2 ⟨t, ht, hy⟩)

/-- Upper bound `historySupportDiameterAt μ S τ ≤ M` from pairwise bounds on `[S - τ, S]`. -/
theorem historySupportDiameterAt_le {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {S τ M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc (S - τ) S, ∀ t ∈ Icc (S - τ) S,
      ∀ x ∈ (μ s : Measure (EuclideanSpace ℝ (Fin d))).support,
      ∀ y ∈ (μ t : Measure (EuclideanSpace ℝ (Fin d))).support, dist x y ≤ M) :
    historySupportDiameterAt μ S τ ≤ M := by
  refine Metric.diam_le_of_forall_dist_le hM fun x hx y hy ↦ ?_
  rcases mem_iUnion₂.1 hx with ⟨s, hs, hxs⟩
  rcases mem_iUnion₂.1 hy with ⟨t, ht, hyt⟩
  exact h s hs t ht x hxs y hyt

/-- Maximum inner product `⟪x, v⟫` over supports in `[S - τ, S]`. -/
noncomputable def maxInnerSupport {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (S τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun x ↦ ⟪x, v⟫) '' (⋃ s ∈ Icc (S - τ) S,
    (μ s : Measure (EuclideanSpace ℝ (Fin d))).support))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».maxInnerSupport`. -/
lemma maxInnerSupport_def {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (S τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    maxInnerSupport μ S τ v =
      sSup ((fun x ↦ ⟪x, v⟫) '' (⋃ s ∈ Icc (S - τ) S,
        (μ s : Measure (EuclideanSpace ℝ (Fin d))).support)) := rfl

/-- Minimum inner product `⟪x, v⟫` over supports in `[S - τ, S]`. -/
noncomputable def minInnerSupport {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (S τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun x ↦ ⟪x, v⟫) '' (⋃ s ∈ Icc (S - τ) S,
    (μ s : Measure (EuclideanSpace ℝ (Fin d))).support))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».minInnerSupport`. -/
lemma minInnerSupport_def {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (S τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    minInnerSupport μ S τ v =
      sInf ((fun x ↦ ⟪x, v⟫) '' (⋃ s ∈ Icc (S - τ) S,
        (μ s : Measure (EuclideanSpace ℝ (Fin d))).support)) := rfl

private lemma inner_image_neg_eq {d : ℕ} (S_set : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ ⟪x, -v⟫) '' S_set = -((fun x ↦ ⟪x, v⟫) '' S_set) := by
  ext r; simp only [mem_image, Set.mem_neg, inner_neg_right]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩

/-- Symmetry `maxInnerSupport μ S τ (-v) = -minInnerSupport μ S τ v`. -/
lemma maxInnerSupport_neg {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (S τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    maxInnerSupport μ S τ (-v) = -minInnerSupport μ S τ v := by
  rw [maxInnerSupport_def, minInnerSupport_def, inner_image_neg_eq, Real.sSup_neg]

private lemma abs_inner_le_of_isBounded {d : ℕ} {S_set : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded S_set) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ B : ℝ, ∀ x ∈ S_set, |⟪x, v⟫| ≤ B := by
  obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) |>.1 hb
  refine ⟨max R 0 * ‖v‖, fun x hx ↦ (abs_real_inner_le_norm x v).trans
    (mul_le_mul_of_nonneg_right ((mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left R 0))
      (norm_nonneg v))⟩

private lemma inner_image_bddAbove {d : ℕ} {S_set : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded S_set) (v : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun x ↦ ⟪x, v⟫) '' S_set) :=
  let ⟨B, hB⟩ := abs_inner_le_of_isBounded hb v
  ⟨B, forall_mem_image.2 fun x hx ↦ (le_abs_self _).trans (hB x hx)⟩

private lemma inner_image_bddBelow {d : ℕ} {S_set : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded S_set) (v : EuclideanSpace ℝ (Fin d)) :
    BddBelow ((fun x ↦ ⟪x, v⟫) '' S_set) :=
  let ⟨B, hB⟩ := abs_inner_le_of_isBounded hb v
  ⟨-B, forall_mem_image.2 fun x hx ↦ (abs_le.1 (hB x hx)).1⟩

/-- Pointwise inner product upper bound over bounded supports in `[S - τ, S]`. -/
theorem inner_le_maxInnerSupport {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {S τ : ℝ}
    (hb : Bornology.IsBounded (⋃ r ∈ Icc (S - τ) S,
      (μ r : Measure (EuclideanSpace ℝ (Fin d))).support))
    (v : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ∈ Icc (S - τ) S)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (μ s : Measure (EuclideanSpace ℝ (Fin d))).support) :
    ⟪x, v⟫ ≤ maxInnerSupport μ S τ v :=
  le_csSup (inner_image_bddAbove hb v) ⟨x, mem_iUnion₂.2 ⟨s, hs, hx⟩, rfl⟩

/-- Pointwise inner product lower bound over bounded supports in `[S - τ, S]`. -/
theorem minInnerSupport_le_inner {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {S τ : ℝ}
    (hb : Bornology.IsBounded (⋃ r ∈ Icc (S - τ) S,
      (μ r : Measure (EuclideanSpace ℝ (Fin d))).support))
    (v : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ∈ Icc (S - τ) S)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (μ s : Measure (EuclideanSpace ℝ (Fin d))).support) :
    minInnerSupport μ S τ v ≤ ⟪x, v⟫ :=
  csInf_le (inner_image_bddBelow hb v) ⟨x, mem_iUnion₂.2 ⟨s, hs, hx⟩, rfl⟩

/-- Ordering `minInnerSupport μ S τ v ≤ maxInnerSupport μ S τ v` for `τ ≥ 0`. -/
theorem minInnerSupport_le_maxInnerSupport {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {S τ : ℝ} (hτ : 0 ≤ τ)
    (hb : Bornology.IsBounded (⋃ r ∈ Icc (S - τ) S,
      (μ r : Measure (EuclideanSpace ℝ (Fin d))).support))
    (v : EuclideanSpace ℝ (Fin d)) :
    minInnerSupport μ S τ v ≤ maxInnerSupport μ S τ v := by
  obtain ⟨x₀, hx₀⟩ := measure_support_nonempty (μ S)
  have hS : S ∈ Icc (S - τ) S := ⟨sub_le_self S hτ, le_rfl⟩
  exact (minInnerSupport_le_inner hb v hS hx₀).trans (inner_le_maxInnerSupport hb v hS hx₀)

/-- Oscillation bound `maxInnerSupport - minInnerSupport ≤ historySupportDiameterAt` for
unit vectors `v`. -/
theorem maxInnerSupport_sub_minInnerSupport_le_historySupportDiameterAt {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {S τ : ℝ} (hτ : 0 ≤ τ)
    (hb : Bornology.IsBounded (⋃ r ∈ Icc (S - τ) S,
      (μ r : Measure (EuclideanSpace ℝ (Fin d))).support))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    maxInnerSupport μ S τ v - minInnerSupport μ S τ v ≤ historySupportDiameterAt μ S τ := by
  obtain ⟨x₀, hx₀⟩ := measure_support_nonempty (μ S)
  have hS : S ∈ Icc (S - τ) S := ⟨sub_le_self S hτ, le_rfl⟩
  have hne : ((fun x ↦ ⟪x, v⟫) '' (⋃ r ∈ Icc (S - τ) S,
      (μ r : Measure (EuclideanSpace ℝ (Fin d))).support)).Nonempty :=
    ⟨⟪x₀, v⟫, x₀, mem_iUnion₂.2 ⟨S, hS, hx₀⟩, rfl⟩
  rw [maxInnerSupport_def, minInnerSupport_def, sub_le_iff_le_add]
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← sub_le_iff_le_add']
  refine le_csInf hne ?_
  rintro _ ⟨y, hy, rfl⟩
  have hdiff : ⟪x, v⟫ - ⟪y, v⟫ ≤ historySupportDiameterAt μ S τ := by
    rw [← inner_sub_left]
    calc ⟪x - y, v⟫
      _ ≤ ‖x - y‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ = dist x y := by rw [hv, mul_one, dist_eq_norm]
      _ ≤ historySupportDiameterAt μ S τ := Metric.dist_le_diam_of_mem hb hx hy
  linarith

end ContinuumSupport

section EnvelopePreservation

private lemma support_union_closedBall_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ t ∈ Icc (-τ) A,
      (μ t).toProbabilityMeasure.toMeasure.support ⊆ closedBall 0 R₀ := by
  obtain ⟨R_bnd, hR_bnd, hsupp⟩ :=
    apriori_support_subset_closedBall hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hA
  let M₀ := initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ
  have hM₀ : 0 ≤ M₀ := initHistorySupportRadius_nonneg _ τ
  refine ⟨max R_bnd M₀, le_max_of_le_right hM₀, fun t ht x hx ↦ ?_⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · have htx : x ∈ (g t).toProbabilityMeasure.toMeasure.support := by
      rwa [← hμ.1 t ⟨ht.1, ht0⟩]
    have hnx := norm_le_initHistorySupportRadius hg_supp ⟨ht.1, ht0⟩ htx
    exact mem_closedBall_zero_iff.2 (hnx.trans (le_max_right R_bnd M₀))
  · exact closedBall_subset_closedBall (le_max_left R_bnd M₀) (hsupp t ⟨ht0.le, ht.2⟩ hx)

/-- Boundedness of the history support union on `[S - τ, S]` for a continuum solution. -/
lemma isBounded_support_union_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {S : ℝ} (hS : 0 ≤ S) :
    Bornology.IsBounded (⋃ r ∈ Icc (S - τ) S,
      ((μ r).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))).support) := by
  obtain ⟨R₀, _, hball⟩ :=
    support_union_closedBall_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hS
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R₀)).subset
    (iUnion₂_subset fun r hr ↦ hball r ⟨by linarith [hr.1], hr.2⟩)

private lemma integrable_hkVelocity_integrand {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) (α : ℝ → ℝ)
    (ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (α t * ψ z y) • (y - z))
      ν.toProbabilityMeasure.toMeasure := by
  let K := influenceSupNorm ψ
  have hK : 0 ≤ K := (influenceSupNorm_pos hψ_pos hψ_bdd).le
  have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      ν.toProbabilityMeasure.toMeasure := by
    simpa [dist_zero_right] using ν.integrable_dist_rpow 0
  have hcont : Continuous (fun y ↦ (α t * ψ z y) • (y - z)) :=
    (continuous_const.mul (hψ_cont.comp (continuous_const.prodMk continuous_id))).smul
      (continuous_id.sub continuous_const)
  refine ((hint_y.add (integrable_const ‖z‖)).const_mul (|α t| * K)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hψ_pos z y).le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (psi_le_influenceSupNorm hψ_bdd z y)
    (abs_nonneg _)) (norm_sub_le y z) (norm_nonneg _) (by positivity)

/-- Integrability of the scalar projection of the continuum Hegselmann-Krause integrand. -/
lemma integrable_inner_hkVelocity {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) (αr : ℝ)
    (ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    (z v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ αr * ψ z y * ⟪y - z, v⟫)
      ν.toProbabilityMeasure.toMeasure := by
  have h1 := (innerSL ℝ v).integrable_comp
    (integrable_hkVelocity_integrand hψ_pos hψ_bdd hψ_cont (fun _ ↦ αr) ν 0 z)
  refine h1.congr (ae_of_all _ fun y ↦ ?_)
  simp [innerSL_apply_apply, real_inner_comm, mul_assoc]

/-- Derivative of `u ↦ ⟪f u, v⟫` for a curve `f` with `HasDerivAt f f' r`. -/
lemma hasDerivAt_inner_const {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {r : ℝ} (v : EuclideanSpace ℝ (Fin d))
    (hf : HasDerivAt f f' r) : HasDerivAt (fun u ↦ ⟪f u, v⟫) ⟪f', v⟫ r :=
  (HasDerivAt.inner ℝ hf (hasDerivAt_const r v)).congr_deriv (by simp)

/-- Derivative of `u ↦ ⟪Φ S u x₀, v⟫` along the continuum Hegselmann-Krause flow. -/
lemma hasDerivAt_inner_flow {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {α : ℝ → ℝ}
    {μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {S r : ℝ}
    {x₀ v : EuclideanSpace ℝ (Fin d)}
    (hderiv : HasDerivAt (fun u ↦ Φ S u x₀)
      (hkVelocity ψ α (μ (r - τ)).toProbabilityMeasure.toMeasure r (Φ S r x₀)) r) :
    HasDerivAt (fun u ↦ ⟪Φ S u x₀, v⟫)
      (∫ y : EuclideanSpace ℝ (Fin d), α r * ψ (Φ S r x₀) y * ⟪y - Φ S r x₀, v⟫
        ∂(μ (r - τ)).toProbabilityMeasure.toMeasure) r := by
  refine (hasDerivAt_inner_const v hderiv).congr_deriv ?_
  have hint := integrable_hkVelocity_integrand hψ_pos hψ_bdd hψ_cont α (μ (r - τ)) r (Φ S r x₀)
  change ⟪hkVelocity ψ α (μ (r - τ)).toProbabilityMeasure.toMeasure r (Φ S r x₀), v⟫ = _
  rw [real_inner_comm]
  change (innerSL ℝ v) (hkVelocity ψ α (μ (r - τ)).toProbabilityMeasure.toMeasure r (Φ S r x₀)) = _
  rw [hkVelocity_def, ← (innerSL ℝ v).integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [innerSL_apply_apply, real_inner_comm, mul_assoc]

private lemma inner_deriv_le_const_of_ae {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    (ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    {αr M_val : ℝ} (hαr : αr ∈ Icc 0 1) {z v : EuclideanSpace ℝ (Fin d)}
    (hz : ⟪z, v⟫ ≤ M_val)
    (hν_ae : ∀ᵐ y ∂ν.toProbabilityMeasure.toMeasure, ⟪y, v⟫ ≤ M_val) :
    ∫ y : EuclideanSpace ℝ (Fin d), αr * ψ z y * ⟪y - z, v⟫ ∂ν.toProbabilityMeasure.toMeasure ≤
      influenceSupNorm ψ * (M_val - ⟪z, v⟫) := by
  let νm := ν.toProbabilityMeasure.toMeasure
  let K := influenceSupNorm ψ
  have hint_lhs := integrable_inner_hkVelocity hψ_pos hψ_bdd hψ_cont αr ν z v
  calc ∫ y, αr * ψ z y * ⟪y - z, v⟫ ∂νm
    _ ≤ ∫ _, K * (M_val - ⟪z, v⟫) ∂νm := by
        refine integral_mono_ae hint_lhs (integrable_const _) ?_
        filter_upwards [hν_ae] with y hy
        have hdiff : ⟪y - z, v⟫ ≤ M_val - ⟪z, v⟫ := by rw [inner_sub_left]; linarith
        have h1 : αr * ψ z y * ⟪y - z, v⟫ ≤ αr * ψ z y * (M_val - ⟪z, v⟫) :=
          mul_le_mul_of_nonneg_left hdiff (mul_nonneg hαr.1 (hψ_pos z y).le)
        have hcoef : αr * ψ z y ≤ K :=
          (mul_le_of_le_one_left (hψ_pos z y).le hαr.2).trans (psi_le_influenceSupNorm hψ_bdd z y)
        exact h1.trans (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.2 hz))
    _ = K * (M_val - ⟪z, v⟫) := by
        rw [integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]

private lemma inner_le_maxInnerSupport_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {S : ℝ} (hS : 0 ≤ S)
    (v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : S - τ ≤ t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (μ t).toProbabilityMeasure.toMeasure.support) :
    ⟪x, v⟫ ≤ maxInnerSupport (fun s ↦ (μ s).toProbabilityMeasure) S τ v := by
  let μp : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun s ↦ (μ s).toProbabilityMeasure
  have hbS := isBounded_support_union_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
    hg_supp hμ hS
  rcases le_or_gt t S with htS | hSt
  · exact inner_le_maxInnerSupport hbS v ⟨ht, htS⟩ hx
  have hA : 0 ≤ t := hS.trans hSt.le
  obtain ⟨R₀, hR₀_nn, hR₀⟩ :=
    support_union_closedBall_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hA
  obtain ⟨Φ, hΦ_self, _, _, _, hΦ_supp, hΦ_deriv⟩ :=
    exists_flow_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hA
  have hx_img : x ∈ Φ S t '' (μ S).toProbabilityMeasure.toMeasure.support := by
    rwa [← hΦ_supp S ⟨hS, hSt.le⟩ t ⟨hA, le_rfl⟩]
  obtain ⟨x₀, hx₀, rfl⟩ := hx_img
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have hψ_cont := continuous_of_psi_lipschitz hψ_lip
  let M_S := maxInnerSupport μp S τ v
  let L_t : ℝ := K * (2 * R₀) * ‖v‖
  have hL_t_nn : 0 ≤ L_t := by positivity
  have hflow_lip : ∀ y₀ ∈ (μ S).toProbabilityMeasure.toMeasure.support,
      ∀ r₁ ∈ Icc S t, ∀ r₂ ∈ Icc S t, ‖⟪Φ S r₁ y₀, v⟫ - ⟪Φ S r₂ y₀, v⟫‖ ≤ L_t * |r₁ - r₂| := by
    intro y₀ hy₀ r₁ hr₁ r₂ hr₂
    have hd : ∀ r ∈ Icc S t, HasDerivWithinAt (fun u ↦ ⟪Φ S u y₀, v⟫)
        ⟪hkVelocity ψ α (μ (r - τ)).toProbabilityMeasure.toMeasure r (Φ S r y₀), v⟫
        (Icc S t) r := fun r hr ↦
      (hasDerivAt_inner_const v
        (hΦ_deriv S ⟨hS, hSt.le⟩ y₀ hy₀ r ⟨hS.trans hr.1, hr.2⟩)).hasDerivWithinAt
    have hnorm : ∀ r ∈ Icc S t,
        ‖⟪hkVelocity ψ α (μ (r - τ)).toProbabilityMeasure.toMeasure r (Φ S r y₀), v⟫‖ ≤ L_t := by
      intro r hr
      have hr0 : r ∈ Icc 0 t := ⟨hS.trans hr.1, hr.2⟩
      have hmem_r : Φ S r y₀ ∈ (μ r).toProbabilityMeasure.toMeasure.support := by
        rw [hΦ_supp S ⟨hS, hSt.le⟩ r hr0]; exact ⟨y₀, hy₀, rfl⟩
      have hn_cur : ‖Φ S r y₀‖ ≤ R₀ :=
        mem_closedBall_zero_iff.1 (hR₀ r ⟨by linarith [hr0.1, hτ], hr.2⟩ hmem_r)
      have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
          (μ (r - τ)).toProbabilityMeasure.toMeasure := by
        simpa [dist_zero_right] using (μ (r - τ)).integrable_dist_rpow 0
      have hae_del : ∀ᵐ y ∂(μ (r - τ)).toProbabilityMeasure.toMeasure, ‖y‖ ≤ R₀ := by
        have hs : ∀ᵐ y ∂(μ (r - τ)).toProbabilityMeasure.toMeasure,
            y ∈ (μ (r - τ)).toProbabilityMeasure.toMeasure.support :=
          (μ (r - τ)).toProbabilityMeasure.toMeasure.support_mem_ae
        exact hs.mono fun y hy ↦
          mem_closedBall_zero_iff.1 (hR₀ (r - τ) ⟨by linarith [hr0.1], by linarith [hr.2, hτ]⟩ hy)
      have hn_del : ∫ y, ‖y‖ ∂(μ (r - τ)).toProbabilityMeasure.toMeasure ≤ R₀ := by
        calc ∫ y, ‖y‖ ∂(μ (r - τ)).toProbabilityMeasure.toMeasure
          _ ≤ ∫ _, R₀ ∂(μ (r - τ)).toProbabilityMeasure.toMeasure :=
              integral_mono_ae hint_y (integrable_const R₀) hae_del
          _ = R₀ := by rw [integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
      have hv_le : ‖hkVelocity ψ α (μ (r - τ)).toProbabilityMeasure.toMeasure r (Φ S r y₀)‖ ≤
          K * (2 * R₀) :=
        (hkVelocity_norm_le hψ_pos hψ_bdd r ⟨hWF.nonneg hr0.1, hWF.le_one hr0.1⟩ (μ (r - τ))
          (Φ S r y₀)).trans (mul_le_mul_of_nonneg_left (by linarith) hK.le)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ v).trans (mul_le_mul_of_nonneg_right hv_le (norm_nonneg v))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hnorm (convex_Icc S t) hr₂ hr₁
    simpa only [Real.norm_eq_abs] using hmvt
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let U : Set ℝ := {b : ℝ | b ∈ Ioc S t ∧
    ∀ y₀ ∈ (μ S).toProbabilityMeasure.toMeasure.support, ∀ r ∈ Ico S b, ⟪Φ S r y₀, v⟫ < M_S + ε}
  have hopen_ext : ∀ c ∈ Ico S t, ∀ η > 0,
      (∀ y₀ ∈ (μ S).toProbabilityMeasure.toMeasure.support, ⟪Φ S c y₀, v⟫ ≤ M_S + ε - η) →
      ∃ δ > 0, c + δ ≤ t ∧
        ∀ y₀ ∈ (μ S).toProbabilityMeasure.toMeasure.support,
        ∀ r ∈ Ico c (c + δ), ⟪Φ S r y₀, v⟫ < M_S + ε := fun c hc η hη hc_le ↦ by
    let δ := min (t - c) (η / (2 * (L_t + 1)))
    have hδ : 0 < δ := lt_min (sub_pos.2 hc.2) (div_pos hη (by positivity))
    refine ⟨δ, hδ, by linarith [min_le_left (t - c) (η / (2 * (L_t + 1)))], fun y₀ hy₀ r hr ↦ ?_⟩
    have hr_icc : r ∈ Icc S t :=
      ⟨hc.1.trans hr.1, by linarith [hr.2, min_le_left (t - c) (η / (2 * (L_t + 1)))]⟩
    have hlip := hflow_lip y₀ hy₀ r hr_icc c ⟨hc.1, hc.2.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hr.1)] at hlip
    have hr_c : r - c < η / (2 * (L_t + 1)) :=
      (sub_lt_iff_lt_add'.2 hr.2).trans_le (min_le_right _ _)
    have hmul : L_t * (r - c) < η / 2 := by
      have h1 : L_t * (r - c) ≤ (L_t + 1) * (r - c) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hr.1)
      have h2 : (L_t + 1) * (r - c) < (L_t + 1) * (η / (2 * (L_t + 1))) :=
        mul_lt_mul_of_pos_left hr_c (by positivity)
      have hdiv : (L_t + 1) * (η / (2 * (L_t + 1))) = η / 2 := by field_simp
      linarith
    linarith [(abs_le.1 hlip).2, hc_le y₀ hy₀]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hδ₀_sub⟩ := hopen_ext S ⟨le_rfl, hSt⟩ ε hε fun y₀ hy₀ ↦ by
    rw [hΦ_self, add_sub_cancel_right]
    exact inner_le_maxInnerSupport hbS v ⟨sub_le_self S hτ, le_rfl⟩ hy₀
  have hU_ne : U.Nonempty := ⟨S + δ₀, ⟨by linarith, hδ₀_le⟩, hδ₀_sub⟩
  have hU_bdd : BddAbove U := ⟨t, fun _ hu ↦ hu.1.2⟩
  let b := sSup U
  have hb_gt : S < b :=
    (by linarith : S < S + δ₀).trans_le (le_csSup hU_bdd ⟨⟨by linarith, hδ₀_le⟩, hδ₀_sub⟩)
  have hb_le : b ≤ t := csSup_le hU_ne fun _ hu ↦ hu.1.2
  have hb_strict : ∀ y₀ ∈ (μ S).toProbabilityMeasure.toMeasure.support,
      ∀ r ∈ Ico S b, ⟪Φ S r y₀, v⟫ < M_S + ε := fun y₀ hy₀ r hr ↦ by
    obtain ⟨u, huU, hru⟩ := exists_lt_of_lt_csSup hU_ne hr.2
    exact huU.2 y₀ hy₀ r ⟨hr.1, hru⟩
  have hgr_b : ∀ y₀ ∈ (μ S).toProbabilityMeasure.toMeasure.support,
      ⟪Φ S b y₀, v⟫ ≤ M_S + ε - ε * Real.exp (-(K * t)) := fun y₀ hy₀ ↦ by
    have hf_cont : ContinuousOn (fun r ↦ ⟪Φ S r y₀, v⟫) (Icc S b) := fun r hr ↦
      (hasDerivAt_inner_const v (hΦ_deriv S ⟨hS, hSt.le⟩ y₀ hy₀ r
        ⟨hS.trans hr.1, hr.2.trans hb_le⟩)).continuousAt.continuousWithinAt
    have hf_deriv : ∀ r ∈ Ioo S b, HasDerivAt (fun u ↦ ⟪Φ S u y₀, v⟫)
        (∫ y, α r * ψ (Φ S r y₀) y * ⟪y - Φ S r y₀, v⟫
          ∂(μ (r - τ)).toProbabilityMeasure.toMeasure) r := fun r hr ↦
      hasDerivAt_inner_flow hψ_pos hψ_bdd hψ_cont
        (hΦ_deriv S ⟨hS, hSt.le⟩ y₀ hy₀ r ⟨hS.trans hr.1.le, hr.2.le.trans hb_le⟩)
    have hstep : ∀ r ∈ Ioo S b,
        (∫ y, α r * ψ (Φ S r y₀) y * ⟪y - Φ S r y₀, v⟫
          ∂(μ (r - τ)).toProbabilityMeasure.toMeasure) ≤ K * (M_S + ε - ⟪Φ S r y₀, v⟫) := by
      intro r hr
      have hae : ∀ᵐ y ∂(μ (r - τ)).toProbabilityMeasure.toMeasure, ⟪y, v⟫ ≤ M_S + ε :=
        Eventually.mono (μ (r - τ)).toProbabilityMeasure.toMeasure.support_mem_ae fun y hy ↦ by
          rcases lt_or_ge (r - τ) S with hlt | hge
          · exact (inner_le_maxInnerSupport hbS v ⟨by linarith [hr.1], hlt.le⟩ hy).trans
              (by linarith)
          · have hy_img : y ∈ Φ S (r - τ) '' (μ S).toProbabilityMeasure.toMeasure.support := by
              rwa [← hΦ_supp S ⟨hS, hSt.le⟩ (r - τ) ⟨hS.trans hge, by linarith [hr.2]⟩]
            obtain ⟨z₀, hz₀, rfl⟩ := hy_img
            exact (hb_strict z₀ hz₀ (r - τ) ⟨hge, by linarith [hr.2]⟩).le
      exact inner_deriv_le_const_of_ae hψ_pos hψ_bdd hψ_cont (μ (r - τ))
        ⟨hWF.nonneg (hS.trans hr.1.le), hWF.le_one (hS.trans hr.1.le)⟩
        (hb_strict y₀ hy₀ r ⟨hr.1.le, hr.2⟩).le hae
    have hgr := le_mul_exp_add_const_of_hasDerivAt_le hb_gt.le hf_cont hf_deriv hstep b
      ⟨hb_gt.le, le_rfl⟩
    rw [hΦ_self] at hgr
    have hy₀_le : ⟪y₀, v⟫ ≤ M_S := inner_le_maxInnerSupport hbS v ⟨sub_le_self S hτ, le_rfl⟩ hy₀
    have hexp_ge : Real.exp (-(K * t)) ≤ Real.exp (-(K * (b - S))) :=
      Real.exp_le_exp.2 (by nlinarith [hK, hS, hb_le])
    have hexp_nn : 0 ≤ Real.exp (-(K * (b - S))) := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hy₀_le hexp_nn
    nlinarith [hgr, h1, hexp_ge, hε]
  have hb_eq : b = t := by
    by_contra hne
    have hbt : b < t := lt_of_le_of_ne hb_le hne
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_sub⟩ :=
      hopen_ext b ⟨hb_gt.le, hbt⟩ (ε * Real.exp (-(K * t))) (mul_pos hε (Real.exp_pos _)) hgr_b
    have hmem : b + δ₁ ∈ U := ⟨⟨by linarith, hδ₁_le⟩, fun y₀ hy₀ r hr ↦ by
      rcases lt_or_ge r b with hrb | hbr
      · exact hb_strict y₀ hy₀ r ⟨hr.1, hrb⟩
      · exact hδ₁_sub y₀ hy₀ r ⟨hbr, hr.2⟩⟩
    linarith [le_csSup hU_bdd hmem]
  rw [hb_eq] at hgr_b
  exact (hgr_b x₀ hx₀).trans_lt (sub_lt_self _ (mul_pos hε (Real.exp_pos _)))

/-- Continuum envelope preservation (`Lemma \ref{L1}`, `\eqref{scalpr}`): for any `v : ℝ^d`,
`S ≥ 0`, `t ≥ S - τ`, and `x ∈ supp(μ t)`, `⟪x, v⟫` lies between `minInnerSupport` and
`maxInnerSupport` on `[S - τ, S]`. -/
theorem inner_bounds_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {S : ℝ} (hS : 0 ≤ S)
    (v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : S - τ ≤ t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (μ t).toProbabilityMeasure.toMeasure.support) :
    minInnerSupport (fun s ↦ (μ s).toProbabilityMeasure) S τ v ≤ ⟪x, v⟫ ∧
      ⟪x, v⟫ ≤ maxInnerSupport (fun s ↦ (μ s).toProbabilityMeasure) S τ v := by
  have hup := inner_le_maxInnerSupport_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
    hg_supp hμ hS v ht hx
  have hdown := inner_le_maxInnerSupport_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
    hg_supp hμ hS (-v) ht hx
  rw [inner_neg_right, maxInnerSupport_neg] at hdown
  exact ⟨by linarith, hup⟩

/-- Uniform norm bound along the continuum dynamics (`Lemma \ref{L3}`, `\eqref{boundsol}`):
every point in `supp(μ t)` for `t ≥ -τ` has norm at most `initHistorySupportRadius g τ`. -/
theorem norm_le_initHistorySupportRadius_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {t : ℝ} (ht : -τ ≤ t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (μ t).toProbabilityMeasure.toMeasure.support) :
    ‖x‖ ≤ initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ := by
  by_cases hzero : x = 0
  · rw [hzero, norm_zero]; exact initHistorySupportRadius_nonneg _ τ
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_inner_eq_norm hzero
  have hup := (inner_bounds_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ
    le_rfl v (by linarith) hx).2
  have hne : ((fun y ↦ ⟪y, v⟫) ''
      (⋃ s ∈ Icc (0 - τ) 0, ((μ s).toProbabilityMeasure : Measure _).support)).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := measure_support_nonempty (μ 0).toProbabilityMeasure
    exact ⟨⟪y₀, v⟫, y₀, mem_iUnion₂.2 ⟨0, ⟨by linarith, le_rfl⟩, hy₀⟩, rfl⟩
  have hM₀_le : maxInnerSupport (fun s ↦ (μ s).toProbabilityMeasure) 0 τ v ≤
      initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ := by
    rw [maxInnerSupport_def]
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    rcases mem_iUnion₂.1 hy with ⟨s, hs, hys⟩
    rw [zero_sub] at hs
    have hys' : y ∈ (g s).toProbabilityMeasure.toMeasure.support := by rwa [← hμ.1 s hs]
    calc ⟪y, v⟫
      _ ≤ ‖y‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm y v)
      _ = ‖y‖ := by rw [hv_norm, mul_one]
      _ ≤ initHistorySupportRadius (fun r ↦ (g r).toProbabilityMeasure) τ :=
          norm_le_initHistorySupportRadius hg_supp hs hys'
  linarith

/-- Pairwise distance bound `\eqref{distgen}` for continuum supports: for `S ≥ 0` and
`s, t ≥ S - τ`, any `x ∈ supp(μ s)` and `y ∈ supp(μ t)` satisfy
`dist x y ≤ historySupportDiameterAt μ S τ`. -/
theorem norm_sub_le_historySupportDiameterAt_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {S : ℝ} (hS : 0 ≤ S) {s t : ℝ}
    (hs : S - τ ≤ s) (ht : S - τ ≤ t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (μ s).toProbabilityMeasure.toMeasure.support)
    (hy : y ∈ (μ t).toProbabilityMeasure.toMeasure.support) :
    dist x y ≤ historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) S τ := by
  by_cases hxy : x = y
  · rw [hxy, dist_self]; exact historySupportDiameterAt_nonneg _ _ _
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_inner_eq_norm (sub_ne_zero.2 hxy)
  have hbx := (inner_bounds_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hS
    v hs hx).2
  have hby := (inner_bounds_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hS
    v ht hy).1
  have hbS := isBounded_support_union_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
    hg_supp hμ hS
  have hosc := maxInnerSupport_sub_minInnerSupport_le_historySupportDiameterAt hτ hbS hv_norm
  rw [dist_eq_norm, ← hv_eq, inner_sub_left]
  linarith

/-- Nonincreasing history support diameters `\eqref{decgen}`:
`historySupportDiameterAt μ (tseq n) τ ≤ historySupportDiameterAt μ (tseq m) τ` for `m ≤ n`. -/
theorem historySupportDiameterAt_tseq_le_of_le {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {m n : ℕ} (hmn : m ≤ n) :
    historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq n) τ ≤
      historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq m) τ := by
  refine historySupportDiameterAt_le (historySupportDiameterAt_nonneg _ _ _)
    fun s hs t ht x hx y hy ↦ ?_
  have htm : tseq m ≤ tseq n := hWF.strictMono.monotone hmn
  exact norm_sub_le_historySupportDiameterAt_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF
    hg_cont hg_supp hμ (hWF.tseq_nonneg m) (by linarith [hs.1]) (by linarith [ht.1]) hx hy

/-- Single-time support diameter bound: `supportDiameter (μ t) ≤ historySupportDiameterAt μ S τ`
for `0 ≤ S` and `t ≥ S - τ`. -/
theorem supportDiameter_le_historySupportDiameterAt_of_isContinuumHKSol {d : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {S : ℝ} (hS : 0 ≤ S) {t : ℝ} (ht : S - τ ≤ t) :
    supportDiameter (μ t).toProbabilityMeasure ≤
      historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) S τ :=
  supportDiameter_le (historySupportDiameterAt_nonneg _ _ _) fun _ hx _ hy ↦
    norm_sub_le_historySupportDiameterAt_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
      hg_supp hμ hS ht ht hx hy

/-- Lower bound `\ref{R1}` (`\eqref{stima_psi}`): `psiMinOnBall ψ M₀ ≤ ψ x y` for `t ≥ 0`,
`x ∈ supp(μ t)`, and `y ∈ supp(μ (t - τ))`. -/
theorem psiMinOnBall_le_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {t : ℝ} (ht : 0 ≤ t)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (μ t).toProbabilityMeasure.toMeasure.support)
    (hy : y ∈ (μ (t - τ)).toProbabilityMeasure.toMeasure.support) :
    psiMinOnBall ψ (initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ) ≤ ψ x y :=
  psiMinOnBall_le (continuous_of_psi_lipschitz hψ_lip)
    (norm_le_initHistorySupportRadius_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
      hg_supp hμ (by linarith) hx)
    (norm_le_initHistorySupportRadius_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
      hg_supp hμ (by linarith) hy)

private lemma flow_inner_le_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {A S : ℝ} (hS : 0 ≤ S) (hSA : S ≤ A)
    {Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ_supp : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 A,
      (μ t).toProbabilityMeasure.toMeasure.support =
        Φ s t '' (μ s).toProbabilityMeasure.toMeasure.support)
    (hΦ_deriv : ∀ s ∈ Icc 0 A, ∀ x₀ ∈ (μ s).toProbabilityMeasure.toMeasure.support, ∀ r ∈ Icc 0 A,
      HasDerivAt (fun u ↦ Φ s u x₀)
        (hkVelocity ψ α (μ (r - τ)).toProbabilityMeasure.toMeasure r (Φ s r x₀)) r)
    (v : EuclideanSpace ℝ (Fin d)) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ (μ S).toProbabilityMeasure.toMeasure.support)
    {tbar t : ℝ} (htbar : S ≤ tbar) (ht : tbar ≤ t) (htA : t ≤ A) :
    ⟪Φ S t x₀, v⟫ ≤
      Real.exp (-(influenceSupNorm ψ * (t - tbar))) * ⟪Φ S tbar x₀, v⟫ +
        (1 - Real.exp (-(influenceSupNorm ψ * (t - tbar)))) *
          maxInnerSupport (fun s ↦ (μ s).toProbabilityMeasure) S τ v := by
  have hψ_cont := continuous_of_psi_lipschitz hψ_lip
  have hA : 0 ≤ A := hS.trans hSA
  have hf_cont : ContinuousOn (fun r ↦ ⟪Φ S r x₀, v⟫) (Icc tbar t) := fun r hr ↦
    (hasDerivAt_inner_const v (hΦ_deriv S ⟨hS, hSA⟩ x₀ hx₀ r
      ⟨hS.trans (htbar.trans hr.1), hr.2.trans htA⟩)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ r ∈ Ioo tbar t, HasDerivAt (fun u ↦ ⟪Φ S u x₀, v⟫)
      (∫ y, α r * ψ (Φ S r x₀) y * ⟪y - Φ S r x₀, v⟫
        ∂(μ (r - τ)).toProbabilityMeasure.toMeasure) r := fun r hr ↦
    hasDerivAt_inner_flow hψ_pos hψ_bdd hψ_cont
      (hΦ_deriv S ⟨hS, hSA⟩ x₀ hx₀ r ⟨hS.trans (htbar.trans hr.1.le), hr.2.le.trans htA⟩)
  have hstep : ∀ r ∈ Ioo tbar t,
      (∫ y, α r * ψ (Φ S r x₀) y * ⟪y - Φ S r x₀, v⟫
        ∂(μ (r - τ)).toProbabilityMeasure.toMeasure) ≤
      influenceSupNorm ψ *
        (maxInnerSupport (fun s ↦ (μ s).toProbabilityMeasure) S τ v - ⟪Φ S r x₀, v⟫) := by
    intro r hr
    have hr_icc : r ∈ Icc 0 A := ⟨hS.trans (htbar.trans hr.1.le), hr.2.le.trans htA⟩
    have hmem : Φ S r x₀ ∈ (μ r).toProbabilityMeasure.toMeasure.support := by
      rw [hΦ_supp S ⟨hS, hSA⟩ r hr_icc]; exact ⟨x₀, hx₀, rfl⟩
    have hz := (inner_bounds_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hS
      v (by linarith [hr.1]) hmem).2
    have hae : ∀ᵐ y ∂(μ (r - τ)).toProbabilityMeasure.toMeasure,
        ⟪y, v⟫ ≤ maxInnerSupport (fun s ↦ (μ s).toProbabilityMeasure) S τ v :=
      Eventually.mono (μ (r - τ)).toProbabilityMeasure.toMeasure.support_mem_ae fun y hy ↦
        (inner_bounds_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hS v
          (by linarith [hr.1]) hy).2
    exact inner_deriv_le_const_of_ae hψ_pos hψ_bdd hψ_cont (μ (r - τ))
      ⟨hWF.nonneg hr_icc.1, hWF.le_one hr_icc.1⟩ hz hae
  exact le_mul_exp_add_const_of_hasDerivAt_le ht hf_cont hf_deriv hstep t ⟨ht, le_rfl⟩

/-- One-step history diameter bound `\eqref{n+1gen}`: when `τ ≤ tseq (n + 1) - tseq n`,
`historySupportDiameterAt μ (tseq (n + 1)) τ` is at most
`exp(-KT) * supportDiameter (μ (tseq n)) + (1 - exp(-KT)) * historySupportDiameterAt μ (tseq n) τ`.
-/
theorem historySupportDiameterAt_tseq_succ_le_weighted_sum {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) (n : ℕ) (hstep : τ ≤ tseq (n + 1) - tseq n) :
    historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq (n + 1)) τ ≤
      Real.exp (-(influenceSupNorm ψ * T)) * supportDiameter (μ (tseq n)).toProbabilityMeasure +
        (1 - Real.exp (-(influenceSupNorm ψ * T))) *
          historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq n) τ := by
  let S := tseq n
  let A := tseq (n + 1)
  have hS : 0 ≤ S := hWF.tseq_nonneg n
  have hSA : S ≤ A := (hWF.strictMono (Nat.lt_succ_self n)).le
  have hA : 0 ≤ A := hS.trans hSA
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have hexp_nn : 0 ≤ Real.exp (-(K * T)) := (Real.exp_pos _).le
  have h1m_nn : 0 ≤ 1 - Real.exp (-(K * T)) := by
    rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith [hWF.T_pos]
  have hrhs_nn : 0 ≤ Real.exp (-(K * T)) * supportDiameter (μ S).toProbabilityMeasure +
      (1 - Real.exp (-(K * T))) *
        historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) S τ :=
    add_nonneg (mul_nonneg hexp_nn (supportDiameter_nonneg _))
      (mul_nonneg h1m_nn (historySupportDiameterAt_nonneg _ _ _))
  obtain ⟨Φ, hΦ_self, _, _, _, hΦ_supp, hΦ_deriv⟩ :=
    exists_flow_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hA
  have hbS := isBounded_support_union_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
    hg_supp hμ hS
  have hbS_pt : Bornology.IsBounded ((μ S).toProbabilityMeasure : Measure _).support :=
    hbS.subset fun z hz ↦ mem_iUnion₂.2 ⟨S, ⟨sub_le_self S hτ, le_rfl⟩, hz⟩
  refine historySupportDiameterAt_le hrhs_nn fun s hs t ht x hx y hy ↦ ?_
  by_cases hxy : x = y
  · rw [hxy, dist_self]; exact hrhs_nn
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_inner_eq_norm (sub_ne_zero.2 hxy)
  have hs_icc : s ∈ Icc 0 A := ⟨by linarith [hs.1], hs.2⟩
  have ht_icc : t ∈ Icc 0 A := ⟨by linarith [ht.1], ht.2⟩
  have hx_img : x ∈ Φ S s '' (μ S).toProbabilityMeasure.toMeasure.support := by
    rw [← hΦ_supp S ⟨hS, hSA⟩ s hs_icc]; exact hx
  have hy_img : y ∈ Φ S t '' (μ S).toProbabilityMeasure.toMeasure.support := by
    rw [← hΦ_supp S ⟨hS, hSA⟩ t ht_icc]; exact hy
  obtain ⟨x₀, hx₀, rfl⟩ := hx_img
  obtain ⟨y₀, hy₀, rfl⟩ := hy_img
  have hx_up := flow_inner_le_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ
    hS hSA hΦ_supp hΦ_deriv v hx₀ le_rfl (by linarith [hs.1]) hs.2
  have hy_low := flow_inner_le_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ
    hS hSA hΦ_supp hΦ_deriv (-v) hy₀ le_rfl (by linarith [ht.1]) ht.2
  rw [hΦ_self, inner_neg_right, inner_neg_right, maxInnerSupport_neg] at hy_low
  rw [hΦ_self] at hx_up
  let M_S := maxInnerSupport (fun r ↦ (μ r).toProbabilityMeasure) S τ v
  let m_S := minInnerSupport (fun r ↦ (μ r).toProbabilityMeasure) S τ v
  have hx₀_le : ⟪x₀, v⟫ ≤ M_S := inner_le_maxInnerSupport hbS v ⟨sub_le_self S hτ, le_rfl⟩ hx₀
  have hy₀_ge : m_S ≤ ⟪y₀, v⟫ := minInnerSupport_le_inner hbS v ⟨sub_le_self S hτ, le_rfl⟩ hy₀
  have hT_bnd := hWF.step_le (n := n + 1) (Nat.succ_pos n)
  simp only [Nat.add_sub_cancel] at hT_bnd
  have hexp_s : Real.exp (-(K * T)) ≤ Real.exp (-(K * (s - S))) :=
    Real.exp_le_exp.2 (by nlinarith [hs.2, hT_bnd])
  have hexp_t : Real.exp (-(K * T)) ≤ Real.exp (-(K * (t - S))) :=
    Real.exp_le_exp.2 (by nlinarith [ht.2, hT_bnd])
  have hx_T : ⟪Φ S s x₀, v⟫ ≤ Real.exp (-(K * T)) * (⟪x₀, v⟫ - M_S) + M_S := by
    have h1 : Real.exp (-(K * (s - S))) * (⟪x₀, v⟫ - M_S) ≤ Real.exp (-(K * T)) * (⟪x₀, v⟫ - M_S) :=
      mul_le_mul_of_nonpos_right hexp_s (sub_nonpos.2 hx₀_le)
    linarith
  have hy_T : Real.exp (-(K * T)) * (⟪y₀, v⟫ - m_S) + m_S ≤ ⟪Φ S t y₀, v⟫ := by
    have h1 : Real.exp (-(K * T)) * (⟪y₀, v⟫ - m_S) ≤ Real.exp (-(K * (t - S))) * (⟪y₀, v⟫ - m_S) :=
      mul_le_mul_of_nonneg_right hexp_t (sub_nonneg.2 hy₀_ge)
    linarith
  have hxy₀ : ⟪x₀ - y₀, v⟫ ≤ supportDiameter (μ S).toProbabilityMeasure := by
    calc ⟪x₀ - y₀, v⟫
      _ ≤ ‖x₀ - y₀‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ = dist x₀ y₀ := by rw [hv_norm, mul_one, dist_eq_norm]
      _ ≤ supportDiameter (μ S).toProbabilityMeasure := dist_le_supportDiameter hbS_pt hx₀ hy₀
  have hosc := maxInnerSupport_sub_minInnerSupport_le_historySupportDiameterAt hτ hbS hv_norm
  rw [dist_eq_norm, ← hv_eq, inner_sub_left]
  calc ⟪Φ S s x₀, v⟫ - ⟪Φ S t y₀, v⟫
    _ ≤ Real.exp (-(K * T)) * ⟪x₀ - y₀, v⟫ + (1 - Real.exp (-(K * T))) * (M_S - m_S) := by
        rw [inner_sub_left]; linarith
    _ ≤ Real.exp (-(K * T)) * supportDiameter (μ S).toProbabilityMeasure +
          (1 - Real.exp (-(K * T))) *
            historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) S τ :=
        add_le_add (mul_le_mul_of_nonneg_left hxy₀ hexp_nn)
          (mul_le_mul_of_nonneg_left hosc h1m_nn)

end EnvelopePreservation


end Papers.arxiv_2306_07658
