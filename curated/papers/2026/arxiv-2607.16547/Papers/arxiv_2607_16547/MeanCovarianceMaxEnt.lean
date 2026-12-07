module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideitsu Hino, "Projective Maximum Entropy:
   Universality and Acceptance-Region Calibration", arXiv:2607.16547v1,
   https://arxiv.org/abs/2607.16547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16547.GaussianBetaIntegrals
public import Papers.arxiv_2607_16547.ProjectiveCone

import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Mean–Covariance Projective Maximum Entropy (Theorem 3)

Formalization of Section 5 and Appendix A.2 of Hideitsu Hino,
*"Projective Maximum Entropy: Universality and Acceptance-Region Calibration"*,
`arXiv:2607.16547v1` under standard Lean axioms:

1. **Mean–covariance feasible set** (`meanCovFeasible`): unit-mass densities in
   `positiveCone volume γ` with finite second moment, mean `μ`, and covariance `V`, bridged to
   `feasibleSection` (`meanCovFeasible_eq_feasibleSection`), `TauCeti.covMatrix`, and
   `integral_mahalanobisSq_of_mem_meanCovFeasible`.
2. **Universal mean–covariance maximum entropy** (Theorem 3): global optimality, `volume`-a.e.
   uniqueness, and universality across all `γ`-admissible entropies for `0 < γ`
   (`universal_meanCov_maxEnt_pos`) and `-2 / (d + 2) < γ < 0` (`universal_meanCov_maxEnt_neg`).

## Source correspondence

* Section 5, Theorem 3, Appendix A.2 (`projective_MaxEnt_arXiv.tex:451-514, 757-783`):
  `meanCovFeasible`, `qGaussianPDF_mem_argmaxSet_meanCov`, `universal_meanCov_maxEnt_pos`,
  `studentMaxEntPDF_mem_argmaxSet_meanCov`, `universal_meanCov_maxEnt_neg`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2607_16547

/-! ### 1. Mean–Covariance Feasible Set and Moment Identities -/

section MeanCovFeasible

/-- The mean–covariance projective feasible set `\mathcal{P}_{\mu,V}` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def meanCovFeasible {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { p | p ∈ positiveCone volume γ ∧ (∫ x, p x = 1) ∧
      Integrable (fun x ↦ ‖x‖ ^ 2 * p x) volume ∧ (∫ x, p x • x = μ) ∧
      ∀ i j : Fin d, ∫ x, (x i - μ i) * (x j - μ j) * p x = V i j }

/-- Unfolding lemma for `meanCovFeasible`. -/
theorem meanCovFeasible_def {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) :
    meanCovFeasible γ μ V =
      { p | p ∈ positiveCone volume γ ∧ (∫ x, p x = 1) ∧
          Integrable (fun x ↦ ‖x‖ ^ 2 * p x) volume ∧ (∫ x, p x • x = μ) ∧
          ∀ i j : Fin d, ∫ x, (x i - μ i) * (x j - μ j) * p x = V i j } := rfl

/-- Membership characterization for `meanCovFeasible`. -/
@[grind =]
theorem mem_meanCovFeasible_iff {d : ℕ} {γ : ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    p ∈ meanCovFeasible γ μ V ↔
      p ∈ positiveCone volume γ ∧ (∫ x, p x = 1) ∧
        Integrable (fun x ↦ ‖x‖ ^ 2 * p x) volume ∧ (∫ x, p x • x = μ) ∧
        ∀ i j : Fin d, ∫ x, (x i - μ i) * (x j - μ j) * p x = V i j := Iff.rfl

/-- Every density in `meanCovFeasible γ μ V` belongs to `positiveCone volume γ`. -/
theorem meanCovFeasible_subset_positiveCone {d : ℕ} {γ : ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} :
    meanCovFeasible γ μ V ⊆ positiveCone volume γ := fun _ hp ↦ hp.1

/-- First- and second-order moment statistic vector packing `x i` and
`(x i - μ i) * (x j - μ j)`. -/
@[expose] def meanCovStat {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin (d + d * d)) : ℝ :=
  match finSumFinEquiv.symm k with
  | Sum.inl i => x i
  | Sum.inr m => let ij := finProdFinEquiv.symm m; (x ij.1 - μ ij.1) * (x ij.2 - μ ij.2)

/-- Target moment vector packing `μ` and `V` into `Fin (d + d * d) → ℝ`. -/
@[expose] def meanCovTarget {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (k : Fin (d + d * d)) : ℝ :=
  match finSumFinEquiv.symm k with
  | Sum.inl i => μ i
  | Sum.inr m => let ij := finProdFinEquiv.symm m; V ij.1 ij.2

/-- Unfolding lemma for `meanCovStat` on first-moment coordinates. -/
@[simp, grind =]
theorem meanCovStat_inl {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    meanCovStat μ x (Fin.castAdd (d * d) i) = x i := by
  rw [← finSumFinEquiv_apply_left]; simp [meanCovStat]

/-- Unfolding lemma for `meanCovStat` on second-moment coordinates. -/
@[simp, grind =]
theorem meanCovStat_inr {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    meanCovStat μ x (Fin.natAdd d (finProdFinEquiv (i, j))) = (x i - μ i) * (x j - μ j) := by
  rw [← finSumFinEquiv_apply_right]; simp [meanCovStat]

/-- Unfolding lemma for `meanCovTarget` on first-moment coordinates. -/
@[simp, grind =]
theorem meanCovTarget_inl {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    meanCovTarget μ V (Fin.castAdd (d * d) i) = μ i := by
  rw [← finSumFinEquiv_apply_left]; simp [meanCovTarget]

/-- Unfolding lemma for `meanCovTarget` on second-moment coordinates. -/
@[simp, grind =]
theorem meanCovTarget_inr {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    meanCovTarget μ V (Fin.natAdd d (finProdFinEquiv (i, j))) = V i j := by
  rw [← finSumFinEquiv_apply_right]; simp [meanCovTarget]

private lemma integrable_coord_mul_of_norm_sq {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * p x) volume) (i : Fin d) :
    Integrable (fun x ↦ |x i| * p x) volume ∧ Integrable (fun x ↦ x i * p x) volume := by
  have habs : Integrable (fun x ↦ |x i| * p x) volume := by
    refine (hp_sq.add hp_int).mono'
      ((continuous_abs.comp (EuclideanSpace.proj i).continuous).aestronglyMeasurable.mul
        hp_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hx : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hsq : |x i| ≤ ‖x‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2), norm_nonneg x]
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hp_nn x))]
    simpa only [Pi.add_apply] using (mul_le_mul_of_nonneg_right hsq (hp_nn x)).trans_eq (by ring)
  refine ⟨habs, habs.mono'
    ((EuclideanSpace.proj i).continuous.aestronglyMeasurable.mul hp_int.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn x)])⟩

private lemma integrable_centered_mul_of_norm_sq {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * p x) volume) (i j : Fin d) :
    Integrable (fun x ↦ |(x i - μ i) * (x j - μ j)| * p x) volume ∧
      Integrable (fun x ↦ (x i - μ i) * (x j - μ j) * p x) volume := by
  have habs : Integrable (fun x ↦ |(x i - μ i) * (x j - μ j)| * p x) volume := by
    refine ((hp_sq.const_mul 2).add (hp_int.const_mul (2 * ‖μ‖ ^ 2))).mono'
      ((continuous_abs.comp (((EuclideanSpace.proj i).continuous.sub continuous_const).mul
        ((EuclideanSpace.proj j).continuous.sub continuous_const))).aestronglyMeasurable.mul
        hp_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hi : |x i - μ i| ≤ ‖x - μ‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - μ) i
    have hj : |x j - μ j| ≤ ‖x - μ‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - μ) j
    have htri : ‖x - μ‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖μ‖ ^ 2 := by
      have h1 := norm_sub_le x μ
      nlinarith [norm_nonneg x, norm_nonneg μ, norm_nonneg (x - μ), sq_nonneg (‖x‖ - ‖μ‖)]
    have hprod : |(x i - μ i) * (x j - μ j)| ≤ 2 * ‖x‖ ^ 2 + 2 * ‖μ‖ ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)).trans (by simpa [sq] using htri)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hp_nn x))]
    simpa only [Pi.add_apply] using (mul_le_mul_of_nonneg_right hprod (hp_nn x)).trans_eq (by ring)
  refine ⟨habs, habs.mono'
    ((((EuclideanSpace.proj i).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj j).continuous.sub continuous_const)).aestronglyMeasurable.mul
      hp_int.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn x)])⟩

private lemma integrable_norm_sq_mul_of_abs_centered {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (habs : ∀ i : Fin d, Integrable (fun x ↦ |(x i - μ i) * (x i - μ i)| * p x) volume) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * p x) volume := by
  have hsum : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, (2 * |(x i - μ i) * (x i - μ i)| * p x + 2 * μ i ^ 2 * p x)) volume :=
    integrable_finsetSum _ fun i _ ↦
      ((by simpa only [mul_assoc] using (habs i).const_mul 2 :
        Integrable (fun x ↦ 2 * |(x i - μ i) * (x i - μ i)| * p x) volume)).add
        (hp_int.const_mul (2 * μ i ^ 2))
  refine hsum.mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul hp_int.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp_nn x)), EuclideanSpace.real_norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : x i ^ 2 ≤ 2 * (x i - μ i) ^ 2 + 2 * μ i ^ 2 := by nlinarith [sq_nonneg (x i - 2 * μ i)]
  have hsq_abs : |(x i - μ i) * (x i - μ i)| = (x i - μ i) ^ 2 := by
    rw [← sq, abs_of_nonneg (sq_nonneg _)]
  nlinarith [hp_nn x, hsq_abs]

/-- Bridge between `meanCovFeasible γ μ V` and `feasibleSection`. -/
theorem meanCovFeasible_eq_feasibleSection {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) :
    meanCovFeasible γ μ V = feasibleSection volume γ (meanCovStat μ) (meanCovTarget μ V) := by
  ext p; rw [mem_meanCovFeasible_iff, mem_feasibleSection_iff]; constructor
  · rintro ⟨hp_cone, hp_mass, hp_sq, hp_mean, hp_cov⟩
    have hp_nn := (mem_positiveCone_iff.mp hp_cone).1
    have hp_int := (mem_positiveCone_iff.mp hp_cone).2.1
    refine ⟨hp_cone, hp_mass, fun k ↦ ?_, ?_⟩
    · cases hk : finSumFinEquiv.symm k with
      | inl i =>
        rw [← finSumFinEquiv.apply_symm_apply k, hk, finSumFinEquiv_apply_left]
        simp_rw [meanCovStat_inl]; exact (integrable_coord_mul_of_norm_sq hp_nn hp_int hp_sq i).1
      | inr m =>
        rw [← finSumFinEquiv.apply_symm_apply k, hk]
        simpa only [meanCovStat, finSumFinEquiv.symm_apply_apply] using
          (integrable_centered_mul_of_norm_sq μ hp_nn hp_int hp_sq
            (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2).1
    · ext k; cases hk : finSumFinEquiv.symm k with
      | inl i =>
        rw [← finSumFinEquiv.apply_symm_apply k, hk, finSumFinEquiv_apply_left]
        simp_rw [meanCovStat_inl, meanCovTarget_inl]
        have hsmul : ∀ j : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (p x • x) j)
            volume := fun j ↦ by
          simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using
            (integrable_coord_mul_of_norm_sq hp_nn hp_int hp_sq j).2
        have hev := eval_integral_piLp hsmul i; rw [hp_mean] at hev
        simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using hev.symm
      | inr m =>
        rw [← finSumFinEquiv.apply_symm_apply k, hk]
        simp only [meanCovStat, meanCovTarget, finSumFinEquiv.symm_apply_apply]; exact hp_cov _ _
  · rintro ⟨hp_cone, hp_mass, hp_abs, hp_mom⟩
    have hp_nn := (mem_positiveCone_iff.mp hp_cone).1
    have hp_int := (mem_positiveCone_iff.mp hp_cone).2.1
    have hp_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * p x) volume :=
      integrable_norm_sq_mul_of_abs_centered μ hp_nn hp_int fun i ↦ by
        simpa only [meanCovStat_inr] using hp_abs (Fin.natAdd d (finProdFinEquiv (i, i)))
    refine ⟨hp_cone, hp_mass, hp_sq, ?_, fun i j ↦ ?_⟩
    · ext i
      have hsmul : ∀ j : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (p x • x) j)
          volume := fun j ↦ by
        simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using
          (integrable_coord_mul_of_norm_sq hp_nn hp_int hp_sq j).2
      rw [eval_integral_piLp hsmul i]
      have hmom_i := congr_fun hp_mom (Fin.castAdd (d * d) i)
      simp only [meanCovStat_inl, meanCovTarget_inl] at hmom_i
      simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using hmom_i
    · have hmom_ij := congr_fun hp_mom (Fin.natAdd d (finProdFinEquiv (i, j)))
      simpa only [meanCovStat_inr, meanCovTarget_inr] using hmom_ij

/-- For `-1 < γ`, `meanCovFeasible γ μ V` is convex. -/
theorem convex_meanCovFeasible {d : ℕ} {γ : ℝ} (hγ : -1 < γ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) : Convex ℝ (meanCovFeasible γ μ V) := by
  rw [meanCovFeasible_eq_feasibleSection]; exact convex_feasibleSection hγ

/-- For every `p ∈ meanCovFeasible γ μ V`, `volume.withDensity (fun x ↦ ENNReal.ofReal (p x))`
has `TauCeti.covMatrix` equal to `V`. -/
theorem covMatrix_withDensity_of_mem_meanCovFeasible {d : ℕ} {γ : ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ meanCovFeasible γ μ V) :
    TauCeti.covMatrix (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) = V := by
  rcases hp with ⟨hp_cone, hp_mass, hp_sq, hp_mean, hp_cov⟩
  rcases mem_positiveCone_iff.mp hp_cone with ⟨hp_nn, hp_int, _, _⟩
  let P : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_withDensity_ofReal hp_int (ae_of_all _ hp_nn) hp_mass
  have hp_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (p x)) volume :=
    hp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hp_lt_top : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hmean_coord (k : Fin d) : ∫ x, x k ∂P = μ k := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp_meas hp_lt_top]
    have hpt : (fun x : EuclideanSpace ℝ (Fin d) ↦ (ENNReal.ofReal (p x)).toReal • x k) =
        fun x ↦ (p x • x) k := by
      ext x; rw [ENNReal.toReal_ofReal (hp_nn x), smul_eq_mul, PiLp.smul_apply, smul_eq_mul]
    have hsmul : ∀ j : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (p x • x) j)
        volume := fun j ↦ by
      simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using
        (integrable_coord_mul_of_norm_sq hp_nn hp_int hp_sq j).2
    rw [hpt, ← eval_integral_piLp hsmul k, hp_mean]
  ext i j
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance, hmean_coord i, hmean_coord j,
    integral_withDensity_eq_integral_toReal_smul₀ hp_meas hp_lt_top]
  have hpt : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (ENNReal.ofReal (p x)).toReal • ((x i - μ i) * (x j - μ j))) =
      fun x ↦ (x i - μ i) * (x j - μ j) * p x := by
    ext x; rw [ENNReal.toReal_ofReal (hp_nn x), smul_eq_mul, mul_comm]
  rw [hpt, hp_cov i j]

private lemma mahalanobisSq_mul_eq_sum {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    (fun x ↦ ProbabilityTheory.mahalanobisSq μ V x * q x) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, V⁻¹ i j * ((x i - μ i) * (x j - μ j) * q x) := by
  ext x; rw [mahalanobisSq_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, PiLp.sub_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- For `q ∈ meanCovFeasible γ μ V`, `x ↦ ProbabilityTheory.mahalanobisSq μ V x * q x` is
Lebesgue-integrable. -/
theorem integrable_mahalanobisSq_of_mem_meanCovFeasible {d : ℕ} {γ : ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ meanCovFeasible γ μ V) :
    Integrable (fun x ↦ ProbabilityTheory.mahalanobisSq μ V x * q x) volume := by
  rcases hq with ⟨hq_cone, _, hq_sq, _, _⟩
  rcases mem_positiveCone_iff.mp hq_cone with ⟨hq_nn, hq_int, _, _⟩
  rw [mahalanobisSq_mul_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_centered_mul_of_norm_sq μ hq_nn hq_int hq_sq i j).2.const_mul _

/-- For positive definite `V` and `q ∈ meanCovFeasible γ μ V`,
`∫ x, ProbabilityTheory.mahalanobisSq μ V x * q x = d`. -/
theorem integral_mahalanobisSq_of_mem_meanCovFeasible {d : ℕ} {γ : ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ meanCovFeasible γ μ V) :
    ∫ x, ProbabilityTheory.mahalanobisSq μ V x * q x = (d : ℝ) := by
  rcases hq with ⟨hq_cone, _, hq_sq, _, hq_cov⟩
  rcases mem_positiveCone_iff.mp hq_cone with ⟨hq_nn, hq_int, _, _⟩
  have hint (i j : Fin d) :
      Integrable (fun x ↦ V⁻¹ i j * ((x i - μ i) * (x j - μ j) * q x)) volume :=
    (integrable_centered_mul_of_norm_sq μ hq_nn hq_int hq_sq i j).2.const_mul _
  have hsymm : V.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hV.isHermitian.eq
  rw [mahalanobisSq_mul_eq_sum,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  calc ∑ i : Fin d, ∫ x, ∑ j : Fin d, V⁻¹ i j * ((x i - μ i) * (x j - μ j) * q x)
      = ∑ i : Fin d, ∑ j : Fin d, V⁻¹ i j * V j i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint i j]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hq_cov i j, hsymm.apply j i]
    _ = ∑ i : Fin d, (V⁻¹ * V) i i :=
        Finset.sum_congr rfl fun i _ ↦ (Matrix.mul_apply (M := V⁻¹) (N := V) (i := i) (k := i)).symm
    _ = (d : ℝ) := by simp [Matrix.nonsing_inv_mul V hV.det_pos.ne'.isUnit]

end MeanCovFeasible

/-! ### 2. Theorem 3: Universal Mean–Covariance Maximum Entropy -/

section TheoremThree

private lemma rpow_one_add_split {x γ : ℝ} (hx : 0 ≤ x) (hγ : -1 < γ) :
    x ^ (1 + γ) = x ^ γ * x := by
  rw [add_comm, Real.rpow_add' hx (by linarith), Real.rpow_one]

private lemma convexity_rpow_one_add_pos {γ : ℝ} (hγ : 0 < γ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) ≤ b ^ (1 + γ) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow hγ.ne', mul_zero, zero_mul, zero_add]
    exact Real.rpow_nonneg hb _
  · have hbern := one_add_mul_self_le_rpow_one_add
      (by linarith [div_nonneg hb ha_pos.le] : -1 ≤ b / a - 1) (by linarith : (1 : ℝ) ≤ 1 + γ)
    have ha_pow : 0 < a ^ (1 + γ) := Real.rpow_pos_of_pos ha_pos _
    have hmul := mul_le_mul_of_nonneg_left hbern ha_pow.le
    rw [show 1 + (b / a - 1) = b / a by ring, Real.div_rpow hb ha_pos.le,
      mul_div_cancel₀ _ ha_pow.ne'] at hmul
    have hlhs : a ^ (1 + γ) * (1 + (1 + γ) * (b / a - 1)) =
        a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) := by
      have hsplit := rpow_one_add_split ha_pos.le (by linarith : -1 < γ)
      calc a ^ (1 + γ) * (1 + (1 + γ) * (b / a - 1))
          = a ^ (1 + γ) + (1 + γ) * (a ^ (1 + γ) * (b / a - 1)) := by ring
        _ = a ^ (1 + γ) + (1 + γ) * (a ^ γ * a * (b / a - 1)) := by rw [hsplit]
        _ = a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) := by field_simp [ha_pos.ne']
    linarith [hlhs, hmul]

private lemma concavity_rpow_one_add_neg {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b ^ (1 + γ) ≤ a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) := by
  have hbern := rpow_one_add_le_one_add_mul_self
    (by linarith [div_nonneg hb ha.le] : -1 ≤ b / a - 1) (by linarith : 0 ≤ 1 + γ)
    (by linarith : 1 + γ ≤ 1)
  have ha_pow : 0 < a ^ (1 + γ) := Real.rpow_pos_of_pos ha _
  have hmul := mul_le_mul_of_nonneg_left hbern ha_pow.le
  rw [show 1 + (b / a - 1) = b / a by ring, Real.div_rpow hb ha.le,
    mul_div_cancel₀ _ ha_pow.ne'] at hmul
  have hrhs : a ^ (1 + γ) * (1 + (1 + γ) * (b / a - 1)) =
      a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) := by
    have hsplit := rpow_one_add_split ha.le hγ_lo
    calc a ^ (1 + γ) * (1 + (1 + γ) * (b / a - 1))
        = a ^ (1 + γ) + (1 + γ) * (a ^ (1 + γ) * (b / a - 1)) := by ring
      _ = a ^ (1 + γ) + (1 + γ) * (a ^ γ * a * (b / a - 1)) := by rw [hsplit]
      _ = a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) := by field_simp [ha.ne']
  linarith [hrhs, hmul]

/-- For `0 < γ` and positive definite `V`, `qGaussianPDF γ μ V` belongs to
`meanCovFeasible γ μ V`. -/
theorem qGaussianPDF_mem_meanCovFeasible {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    qGaussianPDF γ μ V ∈ meanCovFeasible γ μ V := by
  have hmass := integral_qGaussianPDF_eq_one hγ μ hV
  refine ⟨⟨qGaussianPDF_nonneg hγ μ V, integrable_qGaussianPDF hγ μ hV, hmass ▸ one_pos,
      integrable_rpow_qGaussianPDF hγ μ hV⟩, hmass,
    integrable_norm_sq_mul_qGaussianPDF hγ μ hV,
    integral_smul_qGaussianPDF_eq_mean hγ μ hV, integral_cov_qGaussianPDF hγ μ hV⟩

private lemma qGaussianPDF_rpow_gamma {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (qGaussianPDF γ μ V x) ^ γ =
      (qGaussianConst γ d / Real.sqrt V.det) ^ γ *
        max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0 := by
  have hC : 0 ≤ qGaussianConst γ d / Real.sqrt V.det :=
    div_nonneg (qGaussianConst_pos hγ d).le (Real.sqrt_nonneg _)
  have hmax : 0 ≤ max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0 :=
    le_max_right _ _
  rw [qGaussianPDF_def, Real.mul_rpow hC (Real.rpow_nonneg hmax _),
    ← Real.rpow_mul hmax, one_div_mul_cancel hγ.ne', Real.rpow_one]

private lemma integral_qGaussianPDF_rpow_mul_le {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {μ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ meanCovFeasible γ μ V) :
    ∫ x, (qGaussianPDF γ μ V x) ^ (1 + γ) ≤ ∫ x, (qGaussianPDF γ μ V x) ^ γ * q x := by
  let g := qGaussianPDF γ μ V
  have hg_mem := qGaussianPDF_mem_meanCovFeasible hγ μ hV
  let K : ℝ := (qGaussianConst γ d / Real.sqrt V.det) ^ γ
  have hK_nn : 0 ≤ K :=
    Real.rpow_nonneg (div_nonneg (qGaussianConst_pos hγ d).le (Real.sqrt_nonneg _)) γ
  let a : ℝ := qGaussianSlope γ d
  have hint_gq : Integrable (fun x ↦ (g x) ^ γ * q x) volume := by
    simpa only [mul_comm] using integrable_mul_rpow_of_mem_positiveCone hγ hq.1 hg_mem.1
  have hq_mah := integrable_mahalanobisSq_of_mem_meanCovFeasible hq
  have hg_mah := integrable_mahalanobisSq_of_mem_meanCovFeasible hg_mem
  have hint_lin_q : Integrable
      (fun x ↦ K * (q x - a * (ProbabilityTheory.mahalanobisSq μ V x * q x))) volume :=
    (hq.1.2.1.sub (hq_mah.const_mul a)).const_mul K
  have hle_q : ∫ x, K * (q x - a * (ProbabilityTheory.mahalanobisSq μ V x * q x)) ≤
      ∫ x, (g x) ^ γ * q x := by
    refine integral_mono hint_lin_q hint_gq fun x ↦ ?_
    rw [qGaussianPDF_rpow_gamma hγ μ V x]
    have hpt := le_max_left (1 - a * ProbabilityTheory.mahalanobisSq μ V x) 0
    calc K * (q x - a * (ProbabilityTheory.mahalanobisSq μ V x * q x))
        = K * (1 - a * ProbabilityTheory.mahalanobisSq μ V x) * q x := by ring
      _ ≤ K * max (1 - a * ProbabilityTheory.mahalanobisSq μ V x) 0 * q x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpt hK_nn) (hq.1.1 x)
  have heq_g : ∫ x, (g x) ^ (1 + γ) =
      ∫ x, K * (g x - a * (ProbabilityTheory.mahalanobisSq μ V x * g x)) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change g x ^ (1 + γ) = K * (g x - a * (ProbabilityTheory.mahalanobisSq μ V x * g x))
    rw [rpow_one_add_split (qGaussianPDF_nonneg hγ μ V x) (by linarith),
      qGaussianPDF_rpow_gamma hγ μ V x]
    by_cases hact : 0 ≤ 1 - a * ProbabilityTheory.mahalanobisSq μ V x
    · rw [max_eq_left hact]; dsimp [K, a]; ring
    · have hmax0 : max (1 - a * ProbabilityTheory.mahalanobisSq μ V x) 0 = 0 :=
        max_eq_right (not_le.mp hact).le
      have hg0 : qGaussianPDF γ μ V x = 0 := by
        rw [qGaussianPDF_def, hmax0, Real.zero_rpow (one_div_ne_zero hγ.ne'), mul_zero]
      change (qGaussianConst γ d / Real.sqrt V.det) ^ γ *
          max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0 *
          qGaussianPDF γ μ V x =
        K * (qGaussianPDF γ μ V x -
          a * (ProbabilityTheory.mahalanobisSq μ V x * qGaussianPDF γ μ V x))
      rw [hg0, hmax0]; ring
  have hval_q : ∫ x, K * (q x - a * (ProbabilityTheory.mahalanobisSq μ V x * q x)) =
      K * (1 - a * (d : ℝ)) := by
    rw [integral_const_mul, integral_sub hq.1.2.1 (hq_mah.const_mul a), integral_const_mul,
      hq.2.1, integral_mahalanobisSq_of_mem_meanCovFeasible hV hq]
  have hval_g : ∫ x, K * (g x - a * (ProbabilityTheory.mahalanobisSq μ V x * g x)) =
      K * (1 - a * (d : ℝ)) := by
    rw [integral_const_mul, integral_sub hg_mem.1.2.1 (hg_mah.const_mul a), integral_const_mul,
      hg_mem.2.1, integral_mahalanobisSq_of_mem_meanCovFeasible hV hg_mem]
  linarith [heq_g, hval_g, hval_q, hle_q]

private lemma integral_rpow_qGaussianPDF_le {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {μ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ meanCovFeasible γ μ V) :
    ∫ x, (qGaussianPDF γ μ V x) ^ (1 + γ) ≤ ∫ x, (q x) ^ (1 + γ) := by
  let g := qGaussianPDF γ μ V
  have hg_mem := qGaussianPDF_mem_meanCovFeasible hγ μ hV
  have hint_gq : Integrable (fun x ↦ (g x) ^ γ * q x) volume := by
    simpa only [mul_comm] using integrable_mul_rpow_of_mem_positiveCone hγ hq.1 hg_mem.1
  have hpt : (fun x ↦ (g x) ^ (1 + γ) + (1 + γ) * (g x) ^ γ * (q x - g x)) =
      fun x ↦ (1 + γ) * ((g x) ^ γ * q x) - γ * (g x) ^ (1 + γ) := by
    ext x
    have hpow := rpow_one_add_split (qGaussianPDF_nonneg hγ μ V x) (by linarith : -1 < γ)
    change g x ^ (1 + γ) + (1 + γ) * g x ^ γ * (q x - g x) =
      (1 + γ) * (g x ^ γ * q x) - γ * g x ^ (1 + γ)
    calc g x ^ (1 + γ) + (1 + γ) * g x ^ γ * (q x - g x)
        = g x ^ (1 + γ) + (1 + γ) * (g x ^ γ * q x) - (1 + γ) * (g x ^ γ * g x) := by ring
      _ = g x ^ (1 + γ) + (1 + γ) * (g x ^ γ * q x) - (1 + γ) * g x ^ (1 + γ) := by rw [← hpow]
      _ = (1 + γ) * (g x ^ γ * q x) - γ * g x ^ (1 + γ) := by ring
  have hint_lhs : Integrable (fun x ↦ (g x) ^ (1 + γ) + (1 + γ) * (g x) ^ γ * (q x - g x))
      volume := by rw [hpt]; exact (hint_gq.const_mul (1 + γ)).sub (hg_mem.1.2.2.2.const_mul γ)
  have hmono := integral_mono hint_lhs hq.1.2.2.2 fun x ↦
    convexity_rpow_one_add_pos hγ (qGaussianPDF_nonneg hγ μ V x) (hq.1.1 x)
  have hint_eq : ∫ x, (g x ^ (1 + γ) + (1 + γ) * g x ^ γ * (q x - g x)) =
      (1 + γ) * (∫ x, g x ^ γ * q x) - γ * (∫ x, g x ^ (1 + γ)) := by
    rw [hpt, integral_sub (hint_gq.const_mul (1 + γ)) (hg_mem.1.2.2.2.const_mul γ),
      integral_const_mul, integral_const_mul]
  rw [hint_eq] at hmono
  have hcross := integral_qGaussianPDF_rpow_mul_le hγ hV hq
  dsimp [g] at hmono hcross; nlinarith [hγ, hcross, hmono]

/-- For `0 < γ`, positive definite `V`, and every `γ`-admissible transform `F`, `qGaussianPDF γ μ V`
maximizes `sectionEntropy volume γ F` over `meanCovFeasible γ μ V`. -/
theorem qGaussianPDF_mem_argmaxSet_meanCov {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {F : ℝ → ℝ} (hF : IsAdmissibleTransform γ F) :
    qGaussianPDF γ μ V ∈ argmaxSet (meanCovFeasible γ μ V) (sectionEntropy volume γ F) := by
  refine ⟨qGaussianPDF_mem_meanCovFeasible hγ μ hV, fun q hq ↦ ?_⟩
  exact ((hF.1 hγ).le_iff_ge (integral_rpow_pos_of_mem_positiveCone (by linarith) hq.1)
    (integral_rpow_pos_of_mem_positiveCone (by linarith)
      (qGaussianPDF_mem_meanCovFeasible hγ μ hV).1)).mpr
    (integral_rpow_qGaussianPDF_le hγ hV hq)

/-- Characterization of the global maximizer set for `0 < γ` and positive definite `V`. -/
theorem mem_argmaxSet_meanCov_iff_ae_eq_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {F : ℝ → ℝ} (hF : IsAdmissibleTransform γ F) {q : EuclideanSpace ℝ (Fin d) → ℝ} :
    q ∈ argmaxSet (meanCovFeasible γ μ V) (sectionEntropy volume γ F) ↔
      q ∈ meanCovFeasible γ μ V ∧ q =ᵐ[volume] qGaussianPDF γ μ V := by
  have hg_opt := qGaussianPDF_mem_argmaxSet_meanCov hγ μ hV hF
  constructor
  · intro hq
    exact ⟨hq.1, ae_eq_of_mem_argmaxSet_sectionEntropy_of_convex
      meanCovFeasible_subset_positiveCone (convex_meanCovFeasible (by linarith) μ V)
      (by linarith) hγ.ne' hF hq hg_opt⟩
  · rintro ⟨hq_mem, hq_ae⟩; refine ⟨hq_mem, fun r hr ↦ ?_⟩
    have hent : sectionEntropy volume γ F q = sectionEntropy volume γ F (qGaussianPDF γ μ V) := by
      simp only [sectionEntropy_def]
      exact congrArg F (integral_congr_ae (hq_ae.mono fun _ hx ↦ congrArg (· ^ (1 + γ)) hx))
    rw [hent]; exact hg_opt.2 r hr

/-- For `0 < γ` and positive definite `V`, `qGaussianPDF γ μ V` belongs to `meanCovFeasible γ μ V`,
uniquely maximizes `sectionEntropy volume γ F` over `meanCovFeasible γ μ V` up to `volume`-a.e.
equality for every `γ`-admissible transform `F`, and has support closure
`{x | mahalanobisSq μ V x ≤ qGaussianRadiusSq γ d}`. -/
theorem universal_meanCov_maxEnt_pos {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    qGaussianPDF γ μ V ∈ meanCovFeasible γ μ V ∧
      (∀ F : ℝ → ℝ, IsAdmissibleTransform γ F →
        qGaussianPDF γ μ V ∈ argmaxSet (meanCovFeasible γ μ V) (sectionEntropy volume γ F) ∧
        ∀ q ∈ argmaxSet (meanCovFeasible γ μ V) (sectionEntropy volume γ F),
          q =ᵐ[volume] qGaussianPDF γ μ V) ∧
      closure (Function.support (qGaussianPDF γ μ V)) =
        {x | ProbabilityTheory.mahalanobisSq μ V x ≤ qGaussianRadiusSq γ d} :=
  ⟨qGaussianPDF_mem_meanCovFeasible hγ μ hV,
    fun _ hF ↦ ⟨qGaussianPDF_mem_argmaxSet_meanCov hγ μ hV hF,
      fun _ hq ↦ ((mem_argmaxSet_meanCov_iff_ae_eq_qGaussianPDF hγ μ hV hF).mp hq).2⟩,
    closure_support_qGaussianPDF hγ hV⟩

private lemma neg_one_lt_of_neg_two_div_add_two_lt {d : ℕ} {γ : ℝ}
    (hγ : -2 / ((d : ℝ) + 2) < γ) : -1 < γ := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hle : (-1 : ℝ) ≤ -2 / ((d : ℝ) + 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- For `-2 / (d + 2) < γ < 0` and positive definite `V`, `studentMaxEntPDF γ μ V` belongs to
`meanCovFeasible γ μ V`. -/
theorem studentMaxEntPDF_mem_meanCovFeasible {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    studentMaxEntPDF γ μ V ∈ meanCovFeasible γ μ V := by
  have hmass := integral_studentMaxEntPDF_eq_one hγ_lo hγ_hi μ hV
  refine ⟨⟨fun x ↦ (studentMaxEntPDF_pos hγ_lo hγ_hi μ hV x).le,
      integrable_studentMaxEntPDF hγ_lo hγ_hi μ hV, hmass ▸ one_pos,
      integrable_rpow_studentMaxEntPDF hγ_lo hγ_hi μ hV⟩, hmass,
    integrable_norm_sq_mul_studentMaxEntPDF hγ_lo hγ_hi μ hV,
    integral_smul_studentMaxEntPDF_eq_mean hγ_lo hγ_hi μ hV,
    integral_cov_studentMaxEntPDF hγ_lo hγ_hi μ hV⟩

private lemma studentMaxEntPDF_rpow_gamma {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    (studentMaxEntPDF γ μ V x) ^ γ =
      (Real.Gamma ((studentDoF γ d + (d : ℝ)) / 2) /
        (Real.Gamma (studentDoF γ d / 2) *
          (Real.pi * (studentDoF γ d - 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det)) ^ γ *
        (1 + ProbabilityTheory.mahalanobisSq μ V x / (studentDoF γ d - 2)) := by
  set ν := studentDoF γ d
  have hν2 : 2 < ν := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hG1 := Real.Gamma_pos_of_pos (by positivity : 0 < (ν + (d : ℝ)) / 2)
  have hG2 := Real.Gamma_pos_of_pos (by positivity : 0 < ν / 2)
  have hdet := Real.sqrt_pos.mpr hV.det_pos
  have hB : 0 < Real.Gamma ((ν + (d : ℝ)) / 2) /
      (Real.Gamma (ν / 2) * (Real.pi * (ν - 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det) := by positivity
  have hQ := mahalanobisSq_nonneg hV.posSemidef μ x
  have hK : 0 < 1 + ProbabilityTheory.mahalanobisSq μ V x / (ν - 2) := by
    have : 0 < ν - 2 := sub_pos.mpr hν2; positivity
  have hexp : -(ν + (d : ℝ)) / 2 * γ = 1 := by
    have h1 : ν + (d : ℝ) = -2 / γ := by dsimp [ν]; rw [studentDoF_def]; ring
    rw [h1]; field_simp [hγ_hi.ne]
  rw [studentMaxEntPDF_def, Real.mul_rpow hB.le (Real.rpow_nonneg hK.le _),
    ← Real.rpow_mul hK.le, hexp, Real.rpow_one]

private lemma integral_rpow_le_studentMaxEntPDF {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0)
    {μ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ meanCovFeasible γ μ V) :
    ∫ x, (q x) ^ (1 + γ) ≤ ∫ x, (studentMaxEntPDF γ μ V x) ^ (1 + γ) := by
  let g := studentMaxEntPDF γ μ V
  have hγ_gt : -1 < γ := neg_one_lt_of_neg_two_div_add_two_lt hγ_lo
  have hg_mem := studentMaxEntPDF_mem_meanCovFeasible hγ_lo hγ_hi μ hV
  set ν := studentDoF γ d
  let K : ℝ := (Real.Gamma ((ν + (d : ℝ)) / 2) /
    (Real.Gamma (ν / 2) * (Real.pi * (ν - 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det)) ^ γ
  let b : ℝ := (ν - 2)⁻¹
  have hpow_form (x : EuclideanSpace ℝ (Fin d)) :
      (g x) ^ γ = K * (1 + b * ProbabilityTheory.mahalanobisSq μ V x) := by
    simpa only [K, ν, b, div_eq_mul_inv, mul_comm b] using
      studentMaxEntPDF_rpow_gamma hγ_lo hγ_hi μ hV x
  have hint_prod {r : EuclideanSpace ℝ (Fin d) → ℝ} (hr : r ∈ meanCovFeasible γ μ V) :
      Integrable (fun x ↦ (g x) ^ γ * r x) volume ∧
        ∫ x, (g x) ^ γ * r x = K * (1 + b * (d : ℝ)) := by
    have hr_mah := integrable_mahalanobisSq_of_mem_meanCovFeasible hr
    have hpt : (fun x ↦ (g x) ^ γ * r x) =
        fun x ↦ K * (r x + b * (ProbabilityTheory.mahalanobisSq μ V x * r x)) := by
      ext x; rw [hpow_form x]; ring
    rw [hpt]
    refine ⟨(hr.1.2.1.add (hr_mah.const_mul b)).const_mul K, ?_⟩
    rw [integral_const_mul, integral_add hr.1.2.1 (hr_mah.const_mul b), integral_const_mul,
      hr.2.1, integral_mahalanobisSq_of_mem_meanCovFeasible hV hr]
  obtain ⟨hint_gq, hval_q⟩ := hint_prod hq
  obtain ⟨hint_gg, hval_g⟩ := hint_prod hg_mem
  have hint_diff : Integrable (fun x ↦ (g x) ^ γ * (q x - g x)) volume :=
    (hint_gq.sub hint_gg).congr (.of_forall fun x ↦ by dsimp; ring)
  have hlin_zero : ∫ x, (g x) ^ γ * (q x - g x) = 0 := by
    rw [show (fun x ↦ (g x) ^ γ * (q x - g x)) = fun x ↦ (g x) ^ γ * q x - (g x) ^ γ * g x from
      funext fun x ↦ by ring, integral_sub hint_gq hint_gg, hval_q, hval_g, sub_self]
  have hint_g : Integrable (fun x ↦ (g x) ^ (1 + γ)) volume := hg_mem.1.2.2.2
  have hint_rhs : Integrable (fun x ↦ (g x) ^ (1 + γ) + (1 + γ) * ((g x) ^ γ * (q x - g x)))
      volume := (hint_g.add (hint_diff.const_mul (1 + γ))).congr (.of_forall fun _ ↦ rfl)
  have hmono := integral_mono hq.1.2.2.2 hint_rhs fun x ↦ by
    simpa only [mul_assoc] using
      concavity_rpow_one_add_neg hγ_gt hγ_hi (studentMaxEntPDF_pos hγ_lo hγ_hi μ hV x) (hq.1.1 x)
  have hadd : ∫ x, (g x ^ (1 + γ) + (1 + γ) * (g x ^ γ * (q x - g x))) =
      ∫ x, g x ^ (1 + γ) := by
    rw [integral_add hint_g (hint_diff.const_mul (1 + γ)), integral_const_mul,
      hlin_zero, mul_zero, add_zero]
  exact hmono.trans_eq hadd

/-- For `-2 / (d + 2) < γ < 0`, positive definite `V`, and every `γ`-admissible transform `F`,
`studentMaxEntPDF γ μ V` maximizes `sectionEntropy volume γ F` over `meanCovFeasible γ μ V`. -/
theorem studentMaxEntPDF_mem_argmaxSet_meanCov {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {F : ℝ → ℝ} (hF : IsAdmissibleTransform γ F) :
    studentMaxEntPDF γ μ V ∈ argmaxSet (meanCovFeasible γ μ V) (sectionEntropy volume γ F) := by
  have hγ_gt : -1 < γ := neg_one_lt_of_neg_two_div_add_two_lt hγ_lo
  refine ⟨studentMaxEntPDF_mem_meanCovFeasible hγ_lo hγ_hi μ hV, fun q hq ↦ ?_⟩
  exact ((hF.2 ⟨hγ_gt, hγ_hi⟩).le_iff_le
    (integral_rpow_pos_of_mem_positiveCone hγ_gt hq.1)
    (integral_rpow_pos_of_mem_positiveCone hγ_gt
      (studentMaxEntPDF_mem_meanCovFeasible hγ_lo hγ_hi μ hV).1)).mpr
    (integral_rpow_le_studentMaxEntPDF hγ_lo hγ_hi hV hq)

/-- Characterization of the global maximizer set for `-2 / (d + 2) < γ < 0` and `V.PosDef`. -/
theorem mem_argmaxSet_meanCov_iff_ae_eq_studentMaxEntPDF {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {F : ℝ → ℝ} (hF : IsAdmissibleTransform γ F) {q : EuclideanSpace ℝ (Fin d) → ℝ} :
    q ∈ argmaxSet (meanCovFeasible γ μ V) (sectionEntropy volume γ F) ↔
      q ∈ meanCovFeasible γ μ V ∧ q =ᵐ[volume] studentMaxEntPDF γ μ V := by
  have hγ_gt : -1 < γ := neg_one_lt_of_neg_two_div_add_two_lt hγ_lo
  have hg_opt := studentMaxEntPDF_mem_argmaxSet_meanCov hγ_lo hγ_hi μ hV hF
  constructor
  · intro hq
    exact ⟨hq.1, ae_eq_of_mem_argmaxSet_sectionEntropy_of_convex
      meanCovFeasible_subset_positiveCone (convex_meanCovFeasible hγ_gt μ V)
      hγ_gt hγ_hi.ne hF hq hg_opt⟩
  · rintro ⟨hq_mem, hq_ae⟩; refine ⟨hq_mem, fun r hr ↦ ?_⟩
    have hent : sectionEntropy volume γ F q =
        sectionEntropy volume γ F (studentMaxEntPDF γ μ V) := by
      simp only [sectionEntropy_def]
      exact congrArg F (integral_congr_ae (hq_ae.mono fun _ hx ↦ congrArg (· ^ (1 + γ)) hx))
    rw [hent]; exact hg_opt.2 r hr

/-- For `-2 / ((d : ℝ) + 2) < γ < 0` and positive definite `V`, `studentMaxEntPDF γ μ V` belongs to
`meanCovFeasible γ μ V`, uniquely maximizes `sectionEntropy volume γ F` over `meanCovFeasible γ μ V`
up to `volume`-a.e. equality for every `γ`-admissible transform `F`, satisfies
`2 < studentDoF γ d`, and agrees pointwise with `multivariateTPDFReal` at covariance-matched scale
`((studentDoF γ d - 2) / studentDoF γ d) • V`. -/
theorem universal_meanCov_maxEnt_neg {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    studentMaxEntPDF γ μ V ∈ meanCovFeasible γ μ V ∧
      (∀ F : ℝ → ℝ, IsAdmissibleTransform γ F →
        studentMaxEntPDF γ μ V ∈ argmaxSet (meanCovFeasible γ μ V) (sectionEntropy volume γ F) ∧
        ∀ q ∈ argmaxSet (meanCovFeasible γ μ V) (sectionEntropy volume γ F),
          q =ᵐ[volume] studentMaxEntPDF γ μ V) ∧
      2 < studentDoF γ d ∧
      ∀ x, studentMaxEntPDF γ μ V x =
        TauCeti.Probability.multivariateTPDFReal μ
          (((studentDoF γ d - 2) / studentDoF γ d) • V) (studentDoF γ d) x :=
  ⟨studentMaxEntPDF_mem_meanCovFeasible hγ_lo hγ_hi μ hV,
    fun _ hF ↦ ⟨studentMaxEntPDF_mem_argmaxSet_meanCov hγ_lo hγ_hi μ hV hF,
      fun _ hq ↦ ((mem_argmaxSet_meanCov_iff_ae_eq_studentMaxEntPDF hγ_lo hγ_hi μ hV hF).mp hq).2⟩,
    (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo,
    fun x ↦ studentMaxEntPDF_eq_multivariateTPDFReal hγ_lo hγ_hi μ hV x⟩

end TheoremThree

end Papers.arxiv_2607_16547

end

