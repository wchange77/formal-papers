module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivek Gupta, Amit K. Verma, "Short time
   quaternion quadratic phase Fourier transform and its uncertainty principles",
   arXiv:2204.09017 (v1), https://arxiv.org/abs/2204.09017. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09017.LiebUncertainty
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Phase-Space Entropy Uncertainty Principles and Errata Witnesses

This module formalizes Section 4.4 (Theorem 4.9 and Corollaries 4.9.1–4.9.2) of Bivek Gupta and
Amit K. Verma, *Short time quaternion quadratic phase Fourier transform and its uncertainty
principles* (`arXiv:2204.09017v1`), together with explicit counterexample witnesses for the two
statement-level errata in Section 4.1 (`README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2204_09017.stqqpftEntropy`,
  `Papers.arxiv_2204_09017.entropy_uncertainty_stqqpft`: phase-space Shannon entropy
  uncertainty principle for the STQQPFT (Theorem 4.9, `\eqref{P5eqn54}`).
* `Papers.arxiv_2204_09017.qqpafEntropy`,
  `Papers.arxiv_2204_09017.entropy_uncertainty_qqpaf`: phase-space Shannon entropy
  uncertainty principle for the QQPAF (Corollary 4.9.1, `\eqref{P5eqn62}`).
* `Papers.arxiv_2204_09017.qqpwvdEntropy`,
  `Papers.arxiv_2204_09017.entropy_uncertainty_qqpwvd`: phase-space Shannon entropy
  uncertainty principle for the QQPWVD (Corollary 4.9.2, `\eqref{P5eqn54}` [duplicate label]).
* `Papers.arxiv_2204_09017.lemma4_1_literal_counterexample`,
  `Papers.arxiv_2204_09017.theorem4_2_iv_literal_counterexample`: explicit counterexample
  witnesses for the two statement-level errata in Section 4.1.

## Source correspondence

Corresponds to `QPQWFT_Bivek_5th_Paper.tex` (`arXiv:2204.09017v1`),
Section 4.4:
* Theorem 4.9 (`\label{P5Theo4.9}`, `\eqref{P5eqn54}`): `stqqpftEntropy`,
  `entropy_uncertainty_stqqpft`.
* Corollary 4.9.1 (`\eqref{P5eqn62}`): `qqpafEntropy`, `entropy_uncertainty_qqpaf`.
* Corollary 4.9.2 (`\eqref{P5eqn54}` [duplicate label]): `qqpwvdEntropy`,
  `entropy_uncertainty_qqpwvd`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Quaternion ENNReal

namespace Papers.arxiv_2204_09017

/-! ### 1. Phase-Space Entropy Uncertainty Principles (Theorem 4.9, Corollaries 4.9.1 & 4.9.2) -/

/-- Phase-space Shannon entropy `ℰ_S(f, g, Λ₁, Λ₂)` of the STQQPFT (Theorem 4.9). -/
def stqqpftEntropy (Λ₁ Λ₂ : QPFTParams) (g f : EuclideanSpace ℝ (Fin 2) → ℍ) : ℝ :=
  - ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 * Real.log (‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2)

/-- Phase-space Shannon entropy `ℰ_A(f, g, Λ₁, Λ₂)` of the QQPAF (Corollary 4.9.1). -/
def qqpafEntropy (Λ₁ Λ₂ : QPFTParams) (f g : EuclideanSpace ℝ (Fin 2) → ℍ) : ℝ :=
  - ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖qqpafFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2 * Real.log (‖qqpafFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2)

/-- Phase-space Shannon entropy `ℰ_W(f, g, Λ₁, Λ₂)` of the QQPWVD (Corollary 4.9.2). -/
def qqpwvdEntropy (Λ₁ Λ₂ : QPFTParams) (f g : EuclideanSpace ℝ (Fin 2) → ℍ) : ℝ :=
  - ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖qqpwvdFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2 * Real.log (‖qqpwvdFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2)

private lemma rpow_diff_div_le_neg_mul_log {u lam : ℝ} (hu₀ : 0 ≤ u) (hlam : 0 < lam) :
    (1 / lam) * (u * (1 - u ^ lam)) ≤ -(u * Real.log u) := by
  rcases hu₀.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hlam.ne']
  · have hexp := Real.add_one_le_exp (lam * Real.log u)
    have hrpow : Real.exp (lam * Real.log u) = u ^ lam := by
      rw [Real.rpow_def_of_pos hpos, mul_comm]
    rw [hrpow] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (div_nonneg hpos.le hlam.le)
    calc (1 / lam) * (u * (1 - u ^ lam))
        = (u / lam) * (1 - u ^ lam) := by ring
      _ ≤ (u / lam) * (-(lam * Real.log u)) := by nlinarith [div_nonneg hpos.le hlam.le]
      _ = -(u * Real.log u) := by field_simp [hlam.ne']

private lemma tendsto_rpow_diff_div (u : ℝ) (hu₀ : 0 ≤ u) :
    Tendsto (fun lam : ℝ ↦ (1 / lam) * (u * (1 - u ^ lam))) (𝓝[>] 0)
      (nhds (-(u * Real.log u))) := by
  rcases hu₀.eq_or_lt with rfl | hpos
  · simp only [zero_mul, mul_zero, Real.log_zero, neg_zero]
    exact tendsto_const_nhds
  · have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (x * Real.log u))
        (Real.exp (0 * Real.log u) * (1 * Real.log u)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log u)).exp
    rw [zero_mul, Real.exp_zero, one_mul, one_mul, hasDerivAt_iff_tendsto_slope] at hderiv
    have hslope := hderiv.mono_left (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ (Set.mem_Ioi.1 hx).ne')
    have hneg : Tendsto (fun lam : ℝ ↦ (-u) * slope (fun x : ℝ ↦ Real.exp (x * Real.log u)) 0 lam)
        (𝓝[>] 0) (nhds (-(u * Real.log u))) := by
      simpa [neg_mul] using (tendsto_const_nhds (x := -u)).mul hslope
    refine hneg.congr' (eventually_nhdsWithin_of_forall fun lam hlam ↦ ?_)
    have hlam0 : lam ≠ 0 := (Set.mem_Ioi.1 hlam).ne'
    simp only [slope, vsub_eq_sub, sub_zero, zero_mul, Real.exp_zero, smul_eq_mul,
      Real.rpow_def_of_pos hpos, mul_comm lam]
    field_simp [hlam0]; ring

/-- **Theorem 4.9 (`\eqref{P5eqn54}`, Entropy uncertainty principle for STQQPFT)**:
if `g` is a QWF, `f ∈ L²(ℝ², ℍ)`, `‖g‖_{L²} ‖f‖_{L²} = 1`, and the entropy density is integrable,
then `ℰ_S(f, g, Λ₁, Λ₂) ≥ 2 / |B₁ B₂|`. -/
theorem entropy_uncertainty_stqqpft (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume)
    (hunit : Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) = 1)
    (hInt : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      -(‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 *
        Real.log (‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2))) volume) :
    2 / |Λ₁.B * Λ₂.B| ≤ stqqpftEntropy Λ₁ Λ₂ g f := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have hS_mem := memLp_stqqpftFun_prod Λ₁ Λ₂ hB₁ hB₂ hg hf
  have hS_sq_int := hS_mem.integrable_norm_pow two_ne_zero
  have hI2 : ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 = 1 / |Λ₁.B * Λ₂.B| := by
    rw [norm_sq_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hg hf]
    have hsq_unit : (∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2) = 1 := by
      have h := congrArg (· ^ 2) hunit
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), one_pow] at h
      linarith
    calc (1 / |Λ₁.B * Λ₂.B|) * (∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2)
        = (1 / |Λ₁.B * Λ₂.B|) * ((∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2)) := by ring
      _ = 1 / |Λ₁.B * Λ₂.B| := by rw [hsq_unit, mul_one]
  -- Pointwise bound `‖S f‖² ≤ 1` from Theorem 4.2(i)
  have hu_le_one : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 ≤ 1 := by
    intro p
    have h1 := norm_stqqpftFun_le Λ₁ Λ₂ hg.1 hf p.1 p.2
    rw [mul_assoc, hunit, mul_one] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hdiv : 1 / (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hpi (by positivity)
    exact h2.trans (pow_le_one₀ (by positivity) hdiv)
  -- Dominated convergence for `R(λ) = (I(2) - I(2 + 2λ)) / λ` as `λ → 0⁺`
  let F : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun lam p ↦ (1 / lam) * (‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 *
      (1 - (‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2) ^ lam))
  let bound : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ -(‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 *
      Real.log (‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2))
  have hmeas_S := stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.1 hf
  have hdom : Tendsto (fun lam : ℝ ↦ ∫ p, F lam p) (𝓝[>] 0) (nhds (∫ p, bound p)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (eventually_nhdsWithin_of_forall fun lam _ ↦ ?_)
      (eventually_nhdsWithin_of_forall fun lam hlam ↦ ?_)
      hInt
      (ae_of_all _ fun p ↦ tendsto_rpow_diff_div _ (sq_nonneg _))
    · exact (((hmeas_S.norm.pow 2).aemeasurable.mul
        (aemeasurable_const.sub ((hmeas_S.norm.pow 2).aemeasurable.pow_const lam))).const_mul
        (1 / lam)).aestronglyMeasurable
    · refine ae_of_all _ fun p ↦ ?_
      have hlam_pos : 0 < lam := Set.mem_Ioi.1 hlam
      have hu₀ : 0 ≤ ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 := sq_nonneg _
      have hu₁ : ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 ≤ 1 := hu_le_one p
      have hnn : 0 ≤ F lam p := by
        dsimp only [F]
        have hrpow_le : (‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2) ^ lam ≤ 1 :=
          Real.rpow_le_one hu₀ hu₁ hlam_pos.le
        exact mul_nonneg (one_div_nonneg.2 hlam_pos.le) (mul_nonneg hu₀ (sub_nonneg.2 hrpow_le))
      rw [Real.norm_of_nonneg hnn]
      exact rpow_diff_div_le_neg_mul_log hu₀ hlam_pos
  -- Lower bound on `∫ p, F lam p` via Lieb's inequality (Lemma 4.7)
  have hR_ge : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      (2 + lam) / (|Λ₁.B * Λ₂.B| * (1 + lam) ^ 2) ≤ ∫ p, F lam p := by
    refine eventually_nhdsWithin_of_forall fun lam hlam ↦ ?_
    have hlam_pos : 0 < lam := Set.mem_Ioi.1 hlam
    set q : ℝ := 2 + 2 * lam
    have hq_gt : 2 < q := by dsimp only [q]; linarith
    have hq_pos : 0 < q := zero_lt_two.trans hq_gt
    set p : ℝ := q / (q - 1)
    have hpq : p.HolderConjugate q :=
      (Real.HolderConjugate.conjExponent (one_lt_two.trans hq_gt)).symm
    have hlieb := lieb_stqqpft_rpow_integral Λ₁ Λ₂ hB₁ hB₂ hg hf hq_gt.le hpq
    rw [mul_assoc _ (Real.sqrt _), hunit, mul_one] at hlieb
    have hlieb_pow := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
      hlieb hq_pos.le
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hq_pos.ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB.le _))
        (Real.rpow_nonneg (by positivity) _),
      Real.div_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB.le _),
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hB.le,
      ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hlieb_pow
    have h1p1q : 1 / p + 1 / q = 1 := by
      simpa only [one_div] using hpq.inv_add_inv_eq_one
    have hexp_pi : (1 / q - 1 / p) * q = -2 * lam := by
      have h1 : 1 / q - 1 / p = 2 / q - 1 := by ring_nf at h1p1q ⊢; linarith
      rw [h1]
      have : (2 / q - 1) * q = 2 - q := by field_simp [hq_pos.ne']
      rw [this]; dsimp only [q]; ring
    have hexp_2q : (2 / q) * q = 2 := div_mul_cancel₀ 2 hq_pos.ne'
    have h2q_eq : 2 / q = 1 / (1 + lam) := by
      dsimp only [q]; field_simp [hlam_pos.ne']
    rw [hexp_pi, hexp_2q, h2q_eq] at hlieb_pow
    have hpow_eq : (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ 2) *
          (‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ 2) ^ lam) =
        fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q := by
      funext p₀
      rw [← Real.rpow_natCast ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ 2,
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_add' (norm_nonneg _) (by positivity)]
      congr 1
    have hF_int : ∫ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), F lam p₀ =
        (1 / lam) * ((∫ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ 2) -
          ∫ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q) := by
      have hint_q : Integrable (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q) volume := by
        refine hS_sq_int.mono' (hmeas_S.norm.aemeasurable.pow_const q).aestronglyMeasurable
          (ae_of_all _ fun p₀ ↦ ?_)
        have hn0 : 0 ≤ ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ := norm_nonneg _
        have hn1 : ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ≤ 1 := by
          have hsq := hu_le_one p₀
          nlinarith
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0 q), ← Real.rpow_natCast _ 2]
        exact Real.rpow_le_rpow_of_exponent_ge' hn0 hn1 (by norm_num) hq_gt.le
      have hF_rewrite : F lam = fun p₀ ↦
          (1 / lam) * (‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ 2 -
            ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q) := by
        funext p₀
        dsimp only [F]
        have hpt := congr_fun hpow_eq p₀
        rw [mul_sub, mul_one, hpt]
      have hS_sq_int' : Integrable (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ 2) volume := hS_sq_int
      rw [hF_rewrite, integral_const_mul, integral_sub hS_sq_int' hint_q]
    rw [hF_int, hI2]
    have hpi_rpow : (2 * Real.pi) ^ (-2 * lam) ≤ 1 := by
      have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      exact Real.rpow_le_one_of_one_le_of_nonpos hpi1 (by linarith)
    have hstep1 : ∫ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q ≤
        1 / (|Λ₁.B * Λ₂.B| * (1 + lam) ^ 2) := by
      refine hlieb_pow.trans ?_
      calc (2 * Real.pi) ^ (-2 * lam) / |Λ₁.B * Λ₂.B| * (1 / (1 + lam)) ^ (2 : ℝ)
          ≤ 1 / |Λ₁.B * Λ₂.B| * (1 / (1 + lam)) ^ (2 : ℝ) := by
            gcongr
        _ = 1 / (|Λ₁.B * Λ₂.B| * (1 + lam) ^ 2) := by
          rw [Real.rpow_two, one_div_pow, one_div_mul_one_div]
    have halg : (2 + lam) / (|Λ₁.B * Λ₂.B| * (1 + lam) ^ 2) =
        (1 / lam) * (1 / |Λ₁.B * Λ₂.B| - 1 / (|Λ₁.B * Λ₂.B| * (1 + lam) ^ 2)) := by
      have hden_ne : |Λ₁.B * Λ₂.B| * (1 + lam) ^ 2 ≠ 0 :=
        mul_ne_zero hB.ne' (pow_ne_zero 2 (by linarith))
      rw [div_sub_div _ _ hB.ne' hden_ne]
      have hnum1 : 1 * (|Λ₁.B * Λ₂.B| * (1 + lam) ^ 2) - |Λ₁.B * Λ₂.B| * 1 =
          |Λ₁.B * Λ₂.B| * ((2 + lam) * lam) := by ring
      rw [hnum1, mul_div_mul_left _ _ hB.ne', one_div_mul_eq_div, div_div]
      exact (mul_div_mul_right (2 + lam) (|Λ₁.B * Λ₂.B| * (1 + lam) ^ 2)
        (ne_of_gt hlam_pos)).symm
    rw [halg]
    gcongr
  have hrhs_lim : Tendsto (fun lam : ℝ ↦ (2 + lam) / (|Λ₁.B * Λ₂.B| * (1 + lam) ^ 2))
      (𝓝[>] 0) (nhds (2 / |Λ₁.B * Λ₂.B|)) := by
    have hid : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun lam : ℝ ↦ 2 + lam) (𝓝[>] 0) (nhds (2 + 0)) :=
      tendsto_const_nhds.add hid
    have hden : Tendsto (fun lam : ℝ ↦ |Λ₁.B * Λ₂.B| * (1 + lam) ^ 2)
        (𝓝[>] 0) (nhds (|Λ₁.B * Λ₂.B| * (1 + 0) ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add hid).pow 2)
    have hdiv : Tendsto (fun lam : ℝ ↦ (2 + lam) / (|Λ₁.B * Λ₂.B| * (1 + lam) ^ 2))
        (𝓝[>] 0) (nhds ((2 + 0) / (|Λ₁.B * Λ₂.B| * (1 + 0) ^ 2))) :=
      hnum.div hden (mul_ne_zero hB.ne' (by norm_num))
    convert hdiv using 2
    ring
  have hle := le_of_tendsto_of_tendsto hrhs_lim hdom hR_ge
  dsimp only [stqqpftEntropy, bound] at hle ⊢
  rwa [integral_neg] at hle

/-- **Corollary 4.9.1 (`\eqref{P5eqn62}`, Entropy uncertainty principle for QQPAF)**:
`ℰ_A(f, g, Λ₁, Λ₂) ≥ 2 / |B₁ B₂|`. -/
theorem entropy_uncertainty_qqpaf (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume)
    (hunit : Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) = 1)
    (hInt : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      -(‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 *
        Real.log (‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2))) volume) :
    2 / |Λ₁.B * Λ₂.B| ≤ qqpafEntropy Λ₁ Λ₂ f g := by
  have heq : qqpafEntropy Λ₁ Λ₂ f g = stqqpftEntropy Λ₁ Λ₂ g f := by
    dsimp only [qqpafEntropy, stqqpftEntropy]
    congr 1
    have hpt : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖qqpafFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2 * Real.log (‖qqpafFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2) =
          ‖stqqpftFun Λ₁ Λ₂ g f (ambiguityPhaseShift Λ₁ Λ₂ p).1
            (ambiguityPhaseShift Λ₁ Λ₂ p).2‖ ^ 2 *
            Real.log (‖stqqpftFun Λ₁ Λ₂ g f (ambiguityPhaseShift Λ₁ Λ₂ p).1
              (ambiguityPhaseShift Λ₁ Λ₂ p).2‖ ^ 2) := fun p ↦ by
      rw [norm_qqpafFun_eq_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2]; rfl
    simp_rw [hpt]
    exact (measurePreserving_ambiguityPhaseShift Λ₁ Λ₂).integral_comp
      (ambiguityPhaseShiftEquiv Λ₁ Λ₂).measurableEmbedding
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖stqqpftFun Λ₁ Λ₂ g f q.1 q.2‖ ^ 2 *
          Real.log (‖stqqpftFun Λ₁ Λ₂ g f q.1 q.2‖ ^ 2))
  rw [heq]
  exact entropy_uncertainty_stqqpft Λ₁ Λ₂ hB₁ hB₂ hg hf hunit hInt

/-- **Corollary 4.9.2 (`\eqref{P5eqn54}` [duplicate label],
Entropy uncertainty principle for QQPWVD)**:
`ℰ_W(f, g, Λ₁, Λ₂) ≥ (2 - log 16) / |B₁ B₂|`. -/
theorem entropy_uncertainty_qqpwvd (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume)
    (hunit : Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) = 1)
    (hInt : Integrable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      -(‖stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2‖ ^ 2 *
        Real.log (‖stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2‖ ^ 2)))
      volume) :
    (2 - Real.log 16) / |Λ₁.B * Λ₂.B| ≤ qqpwvdEntropy Λ₁ Λ₂ f g := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have hB₁' : Λ₁.wignerScale.B ≠ 0 := by simp [hB₁]
  have hB₂' : Λ₂.wignerScale.B ≠ 0 := by simp [hB₂]
  have hB_prod : |Λ₁.wignerScale.B * Λ₂.wignerScale.B| = 4 * |Λ₁.B * Λ₂.B| := by
    simp only [QPFTParams.wignerScale_B]
    have h4 : (2 * Λ₁.B) * (2 * Λ₂.B) = 4 * (Λ₁.B * Λ₂.B) := by ring
    rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hunit' : Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖quatReflect g t‖ ^ 2) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) = 1 := by
    rwa [integral_norm_sq_quatReflect]
  have hS' := entropy_uncertainty_stqqpft Λ₁.wignerScale Λ₂.wignerScale hB₁' hB₂'
    hg.reflect hf hunit' hInt
  rw [hB_prod] at hS'
  have hS_sq_int := (memLp_stqqpftFun_prod Λ₁.wignerScale Λ₂.wignerScale hB₁' hB₂'
    hg.reflect hf).integrable_norm_pow two_ne_zero
  have hI2' : ∫ q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2‖ ^ 2 =
      1 / (4 * |Λ₁.B * Λ₂.B|) := by
    rw [norm_sq_stqqpftFun Λ₁.wignerScale Λ₂.wignerScale hB₁' hB₂' hg.reflect hf,
      integral_norm_sq_quatReflect, hB_prod]
    have hsq_unit : (∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2) = 1 := by
      have h := congrArg (· ^ 2) hunit
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), one_pow] at h
      linarith
    calc (1 / (4 * |Λ₁.B * Λ₂.B|)) * (∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2)
        = (1 / (4 * |Λ₁.B * Λ₂.B|)) * ((∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2)) := by ring
      _ = 1 / (4 * |Λ₁.B * Λ₂.B|) := by rw [hsq_unit, mul_one]
  -- Expand `qqpwvdEntropy` via `wignerPhaseShift`
  have hW_eq : qqpwvdEntropy Λ₁ Λ₂ f g =
      -(Real.log 16 / |Λ₁.B * Λ₂.B|) +
        4 * stqqpftEntropy Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f := by
    dsimp only [qqpwvdEntropy, stqqpftEntropy]
    set S' := fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2
    have hpt : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖qqpwvdFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2 * Real.log (‖qqpwvdFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2) =
          (16 : ℝ) • (‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ ^ 2 * Real.log 16 +
            ‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ ^ 2 *
              Real.log (‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ ^ 2)) := by
      intro p
      rw [norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2,
        mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, smul_eq_mul]
      change 16 * ‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ ^ 2 *
          Real.log (16 * ‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ ^ 2) =
        16 * (‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ ^ 2 * Real.log 16 +
          ‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ ^ 2 *
            Real.log (‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ ^ 2))
      by_cases h0 : ‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ = 0
      · simp [h0]
      · have hpos : 0 < ‖S' (wignerPhaseShift Λ₁ Λ₂ p)‖ ^ 2 := sq_pos_of_ne_zero h0
        rw [Real.log_mul (by norm_num) hpos.ne']
        ring
    simp_rw [hpt]
    rw [integral_smul, integral_comp_wignerPhaseShift Λ₁ Λ₂
      (fun q ↦ ‖S' q‖ ^ 2 * Real.log 16 + ‖S' q‖ ^ 2 * Real.log (‖S' q‖ ^ 2))]
    have hint1 : Integrable (fun q ↦ ‖S' q‖ ^ 2 * Real.log 16) volume :=
      hS_sq_int.mul_const _
    have hint2 : Integrable (fun q ↦ ‖S' q‖ ^ 2 * Real.log (‖S' q‖ ^ 2)) volume := by
      simpa [S'] using hInt.neg
    rw [integral_add hint1 hint2, integral_mul_const, hI2', smul_eq_mul, smul_eq_mul]
    have h4 : (16 : ℝ) * ((1 / 4 : ℝ) * (1 / (4 * |Λ₁.B * Λ₂.B|) * Real.log 16 +
        ∫ q, ‖S' q‖ ^ 2 * Real.log (‖S' q‖ ^ 2))) =
        Real.log 16 / |Λ₁.B * Λ₂.B| + 4 * ∫ q, ‖S' q‖ ^ 2 * Real.log (‖S' q‖ ^ 2) := by
      ring
    dsimp only [S'] at h4
    rw [h4]
    ring
  rw [hW_eq]
  have h4s : 4 * (2 / (4 * |Λ₁.B * Λ₂.B|)) = 2 / |Λ₁.B * Λ₂.B| := by ring
  have hsub_div : (2 - Real.log 16) / |Λ₁.B * Λ₂.B| =
      -(Real.log 16 / |Λ₁.B * Λ₂.B|) + 2 / |Λ₁.B * Λ₂.B| := by ring
  linarith [mul_le_mul_of_nonneg_left hS' (by norm_num : (0 : ℝ) ≤ 4), h4s, hsub_div]

/-! ### 2. Explicit Counterexample Witnesses for Section 4.1 Errata -/

private lemma coe_mul_comm (r : ℝ) (q : ℍ) : (r : ℍ) * q = q * (r : ℍ) := by
  ext <;> simp [mul_comm]

private noncomputable def quatReCLM : ℍ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun q : ℍ ↦ q.re, map_add' := fun p q ↦ by simp, map_smul' := fun r q ↦ by simp }
    1 fun q ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_le]
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg q)
      have hnq : Quaternion.normSq q = ‖q‖ ^ 2 := by
        rw [Quaternion.normSq_eq_norm_mul_self, sq]
      have hdef := Quaternion.normSq_def' q
      change q.re ^ 2 ≤ ‖q‖ ^ 2
      nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

/-- **Counterexample witness to the literal formula in Lemma 4.1 (`\eqref{P5eqn30}`)**:
for `Λ = (1, 2, -1, 3, -2)` (where `E = -2 ≠ 0`), `t = 0`, `r = 1`, `k = 1`, `ξ = 0`,
omitting the factor `E` in the final term `-2 r A k / B` yields a strictly different quaternion
value from `kernelI Λ (0 + 1 * 1) 0`. -/
theorem lemma4_1_literal_counterexample :
    let Λ : QPFTParams := ⟨1, 2, -1, 3, -2⟩
    let literalPhiI : ℍ :=
      NormedSpace.exp (-(Λ.A * 1 ^ 2 * 1 ^ 2 + Λ.D * 1 * 1 + Λ.B * 1 * 1 * 0 -
        4 * 1 ^ 2 * Λ.A ^ 2 * Λ.C * 1 ^ 2 / Λ.B ^ 2 -
        4 * 1 * Λ.A * Λ.C * 1 * 0 / Λ.B -
        2 * 1 * Λ.A * 1 / Λ.B) • Quaternion.quatI)
    kernelI Λ (0 + 1 * 1) 0 ≠
      kernelI Λ 0 (0 + 2 * 1 * 1 * Λ.A / Λ.B) * literalPhiI := by
  intro Λ literalPhiI h
  rw [kernelI_def, kernelI_def, mul_one,
    mul_assoc ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ)] at h
  have hc_ne : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) ≠ 0 := by
    intro h0
    have hre : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ).re = (0 : ℍ).re :=
      congrArg QuaternionAlgebra.re h0
    change 1 / Real.sqrt (2 * Real.pi) = 0 at hre
    linarith [show (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi) by positivity]
  have hexp_eq := mul_left_cancel₀ hc_ne h
  have hre_lhs :
      (NormedSpace.exp (-(Λ.A * (0 + 1) ^ 2 + Λ.B * (0 + 1) * 0 + Λ.C * 0 ^ 2 +
        Λ.D * (0 + 1) + Λ.E * 0) • Quaternion.quatI)).re = Real.cos (-4) := by
    rw [Quaternion.exp_smul_quatI]
    simp [Λ]; norm_num
  have hre_rhs :
      (NormedSpace.exp (-(Λ.A * 0 ^ 2 + Λ.B * 0 * (0 + 2 * 1 * 1 * Λ.A / Λ.B) +
        Λ.C * (0 + 2 * 1 * 1 * Λ.A / Λ.B) ^ 2 + Λ.D * 0 +
        Λ.E * (0 + 2 * 1 * 1 * Λ.A / Λ.B)) • Quaternion.quatI) * literalPhiI).re =
      Real.cos (-1) := by
    dsimp only [literalPhiI]
    rw [← Quaternion.exp_smul_quatI_add, Quaternion.exp_smul_quatI]
    simp [Λ]; norm_num
  have hcos_eq : Real.cos (-4) = Real.cos (-1) := by
    rw [← hre_lhs, ← hre_rhs, hexp_eq]
  rw [Real.cos_neg, Real.cos_neg] at hcos_eq
  have hcos1_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hcos4_neg : Real.cos 4 < 0 := by
    refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
    · linarith [Real.pi_lt_four]
    · have h3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
      linarith
  linarith

private lemma memLp_indicator_box (a b c d : ℝ) :
    MemLp ({t : EuclideanSpace ℝ (Fin 2) | t 0 ∈ Set.Icc a b ∧ t 1 ∈ Set.Icc c d}.indicator
      (fun _ ↦ (1 : ℍ))) 2 volume := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {t | t 0 ∈ Set.Icc a b ∧ t 1 ∈ Set.Icc c d}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  let R : ℝ := max |a| |b| + max |c| |d| + 1
  have hS_sub : S ⊆ Metric.closedBall 0 R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |t 0| ≤ max |a| |b| := abs_le.2
      ⟨le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le a |>.trans ht.1.1),
       ht.1.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
    have h1 : |t 1| ≤ max |c| |d| := abs_le.2
      ⟨le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le c |>.trans ht.2.1),
       ht.2.2.trans ((le_abs_self d).trans (le_max_right _ _))⟩
    have hnorm : ‖t‖ = Real.sqrt (t 0 ^ 2 + t 1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    refine Real.sqrt_le_iff.2 ⟨by dsimp only [R]; positivity, ?_⟩
    dsimp only [R]
    nlinarith [abs_nonneg (t 0), sq_abs (t 0), abs_nonneg (t 1), sq_abs (t 1),
      abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d,
      le_max_left |a| |b|, le_max_left |c| |d|]
  have hS_fin : volume S ≠ ⊤ :=
    ((measure_mono hS_sub).trans_lt measure_closedBall_lt_top).ne
  exact memLp_indicator_const 2 hS_meas.nullMeasurableSet (1 : ℍ) (Or.inr hS_fin)

private lemma isQuatWindowFun_indicator_box (a b c d : ℝ) :
    IsQuatWindowFun
      ({t : EuclideanSpace ℝ (Fin 2) | t 0 ∈ Set.Icc a b ∧ t 1 ∈ Set.Icc c d}.indicator
        (fun _ ↦ (1 : ℍ))) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {t | t 0 ∈ Set.Icc a b ∧ t 1 ∈ Set.Icc c d}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  refine ⟨memLp_indicator_box a b c d, memLp_top_of_bound ?_ 1 (ae_of_all _ fun t ↦ ?_)⟩
  · exact (aestronglyMeasurable_const.indicator hS_meas)
  · rw [norm_indicator_eq_indicator_norm]
    exact Set.indicator_le' (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) t

/-- **Counterexample witness to the literal `ξ'_x` typo in Theorem 4.2(iv) (line 312)**:
writing `ξ'_x = (ξ₁ + 2 A₁ x₁ / B₁, ξ₂ + 2 A₂ x₂ / B₂)` in terms of `x` rather than `k` gives the
wrong frequency shift at `x = (0, 0)`, `k = (2, 0)` for compactly supported box signals. -/
theorem theorem4_2_iv_literal_counterexample :
    ∃ (Λ₁ Λ₂ : QPFTParams) (g f : EuclideanSpace ℝ (Fin 2) → ℍ)
      (k x ξ : EuclideanSpace ℝ (Fin 2)),
      Λ₁.B ≠ 0 ∧ Λ₂.B ≠ 0 ∧ IsQuatWindowFun g ∧ MemLp f 2 volume ∧
      stqqpftFun Λ₁ Λ₂ g (quatTranslate k f) x ξ ≠
        phiI Λ₁ 1 (k 0) (ξ 0) *
          stqqpftFun Λ₁ Λ₂ g f (x - k)
            (WithLp.toLp 2 ![ξ 0 + 2 * Λ₁.A * x 0 / Λ₁.B, ξ 1 + 2 * Λ₂.A * x 1 / Λ₂.B]) *
          phiJ Λ₂ 1 (k 1) (ξ 1) := by
  let Λ₁ : QPFTParams := ⟨1, 2, 0, 0, 0⟩
  let Λ₂ : QPFTParams := ⟨0, 1, 0, 0, 0⟩
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {t | t 0 ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) ∧ t 1 ∈ Set.Icc (0 : ℝ) 1}
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {t | t 0 ∈ Set.Icc (5 / 2 : ℝ) (11 / 4) ∧ t 1 ∈ Set.Icc (0 : ℝ) 1}
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := B₀.indicator (fun _ ↦ (1 : ℍ))
  let g : EuclideanSpace ℝ (Fin 2) → ℍ := B₁.indicator (fun _ ↦ (1 : ℍ))
  let k : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let ξ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  have hB₀_meas : MeasurableSet B₀ :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  have hB₀_pos : 0 < volume B₀ := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {t | t 0 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) ∧ t 1 ∈ Set.Ioo (0 : ℝ) 1}
    have hU_open : IsOpen U :=
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
    have hU_ne : U.Nonempty := ⟨!₂[5 / 8, 1 / 2], by simp [U]; norm_num⟩
    have hU_sub : U ⊆ B₀ := fun t ht ↦ ⟨Set.Ioo_subset_Icc_self ht.1, Set.Ioo_subset_Icc_self ht.2⟩
    exact (hU_open.measure_pos volume hU_ne).trans_le (measure_mono hU_sub)
  have hB₀_fin : volume B₀ < ⊤ := by
    have hsub : B₀ ⊆ Metric.closedBall 0 3 := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 : |t 0| ≤ 1 := abs_le.2 ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
      have h1 : |t 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
      have hnorm : ‖t‖ = Real.sqrt (t 0 ^ 2 + t 1 ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      nlinarith [abs_nonneg (t 0), sq_abs (t 0), abs_nonneg (t 1), sq_abs (t 1)]
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
  refine ⟨Λ₁, Λ₂, g, f, k, x, ξ, by norm_num [Λ₁], by norm_num [Λ₂],
    isQuatWindowFun_indicator_box (5 / 2) (11 / 4) 0 1,
    memLp_indicator_box (1 / 2) (3 / 4) 0 1, ?_⟩
  intro heq
  rw [stqqpftFun_translate Λ₁ Λ₂ (by norm_num [Λ₁]) (by norm_num [Λ₂])
    (memLp_indicator_box (5 / 2) (11 / 4) 0 1) (memLp_indicator_box (1 / 2) (3 / 4) 0 1)
    k x ξ] at heq
  have hphiI_ne : phiI Λ₁ 1 (k 0) (ξ 0) ≠ 0 := by
    intro hz; have hn := norm_phiI Λ₁ 1 (k 0) (ξ 0); rw [hz, norm_zero] at hn; norm_num at hn
  have hphiJ_ne : phiJ Λ₂ 1 (k 1) (ξ 1) ≠ 0 := by
    intro hz; have hn := norm_phiJ Λ₂ 1 (k 1) (ξ 1); rw [hz, norm_zero] at hn; norm_num at hn
  rw [mul_assoc (phiI Λ₁ 1 (k 0) (ξ 0)), mul_assoc (phiI Λ₁ 1 (k 0) (ξ 0))] at heq
  have hS_eq :
      stqqpftFun Λ₁ Λ₂ g f (x - k)
        (WithLp.toLp 2 ![ξ 0 + 2 * Λ₁.A * k 0 / Λ₁.B, ξ 1 + 2 * Λ₂.A * k 1 / Λ₂.B]) =
      stqqpftFun Λ₁ Λ₂ g f (x - k)
        (WithLp.toLp 2 ![ξ 0 + 2 * Λ₁.A * x 0 / Λ₁.B, ξ 1 + 2 * Λ₂.A * x 1 / Λ₂.B]) :=
    mul_right_cancel₀ hphiJ_ne (mul_left_cancel₀ hphiI_ne heq)
  -- Helper expressing `(stqqpftFun Λ₁ Λ₂ g f (x - k) !₂[η₀, 0]).re` as a box integral of `cos`
  have hre_formula : ∀ η₀ : ℝ,
      (stqqpftFun Λ₁ Λ₂ g f (x - k) (WithLp.toLp 2 ![η₀, 0])).re =
        ∫ t in B₀, (1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * η₀) := by
    intro η₀
    have hint_eq :
        (fun t : EuclideanSpace ℝ (Fin 2) ↦
          kernelI Λ₁ (t 0) ((WithLp.toLp 2 ![η₀, 0] : EuclideanSpace ℝ (Fin 2)) 0) *
            (f t * star (g (t - (x - k)))) *
            kernelJ Λ₂ (t 1) ((WithLp.toLp 2 ![η₀, 0] : EuclideanSpace ℝ (Fin 2)) 1)) =
        B₀.indicator (fun t : EuclideanSpace ℝ (Fin 2) ↦
          ((1 / (2 * Real.pi) : ℝ) : ℍ) *
            NormedSpace.exp (-(t 0 ^ 2 + 2 * t 0 * η₀) • Quaternion.quatI)) := by
      funext t
      have hmem_iff : t - (x - k) ∈ B₁ ↔ t ∈ B₀ := by
        simp only [B₀, B₁, Set.mem_ofPred_eq, PiLp.sub_apply, x, k, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
        constructor <;> rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hfg_t : f t * star (g (t - (x - k))) = B₀.indicator (fun _ ↦ (1 : ℍ)) t := by
        by_cases ht : t ∈ B₀
        · have ht1 : t - (x - k) ∈ B₁ := hmem_iff.2 ht
          simp [f, g, ht, ht1]
        · have ht1 : t - (x - k) ∉ B₁ := mt hmem_iff.1 ht
          simp [f, g, ht, ht1]
      have hkJ : kernelJ Λ₂ (t 1)
          ((WithLp.toLp 2 ![η₀, 0] : EuclideanSpace ℝ (Fin 2)) 1) =
          ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) := by
        rw [kernelJ_def]
        simp [Λ₂]
      have hkI : kernelI Λ₁ (t 0)
          ((WithLp.toLp 2 ![η₀, 0] : EuclideanSpace ℝ (Fin 2)) 0) =
          ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
            NormedSpace.exp (-(t 0 ^ 2 + 2 * t 0 * η₀) • Quaternion.quatI) := by
        rw [kernelI_def]
        simp only [Λ₁, Matrix.cons_val_zero, zero_mul, add_zero]
        congr 2; congr 1; ring
      by_cases ht : t ∈ B₀
      · rw [hfg_t, Set.indicator_of_mem ht, Set.indicator_of_mem ht, hkI, hkJ, mul_one,
          mul_assoc, ← coe_mul_comm (1 / Real.sqrt (2 * Real.pi)), ← mul_assoc,
          ← Quaternion.coe_mul, one_div_mul_one_div,
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      · rw [hfg_t, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero, zero_mul]
    rw [stqqpftFun_def, hint_eq]
    have hcont_exp : Continuous (fun t : EuclideanSpace ℝ (Fin 2) ↦
        ((1 / (2 * Real.pi) : ℝ) : ℍ) *
          NormedSpace.exp (-(t 0 ^ 2 + 2 * t 0 * η₀) • Quaternion.quatI)) := by
      have hcoe : ∀ r : ℝ, ((r : ℝ) : ℍ) = r • (1 : ℍ) := fun r ↦ by ext <;> simp
      simp_rw [Quaternion.exp_smul_quatI, hcoe]
      fun_prop
    have hcomm := ContinuousLinearMap.integral_comp_comm quatReCLM
      ((integrableOn_const (hs := hB₀_fin.ne)
        (C := ‖((1 / (2 * Real.pi) : ℝ) : ℍ)‖)).integrable_indicator hB₀_meas |>.mono'
        (hcont_exp.aestronglyMeasurable.indicator hB₀_meas)
        (ae_of_all _ fun t ↦ by
          by_cases ht : t ∈ B₀
          · simp [ht, norm_mul]
          · simp [ht]))
    change quatReCLM
        (∫ t, B₀.indicator (fun t : EuclideanSpace ℝ (Fin 2) ↦
          ((1 / (2 * Real.pi) : ℝ) : ℍ) *
            NormedSpace.exp (-(t 0 ^ 2 + 2 * t 0 * η₀) • Quaternion.quatI)) t) = _
    rw [← hcomm, ← integral_indicator hB₀_meas]
    congr 1; funext t
    by_cases ht : t ∈ B₀
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      change (((1 / (2 * Real.pi) : ℝ) : ℍ) *
        NormedSpace.exp (-(t 0 ^ 2 + 2 * t 0 * η₀) • Quaternion.quatI)).re =
        1 / (2 * Real.pi) * Real.cos (t 0 ^ 2 + 2 * t 0 * η₀)
      rw [Quaternion.exp_smul_quatI, mul_add, ← Quaternion.coe_mul, mul_smul_comm, Real.cos_neg]
      have hre_add : ∀ a b : ℍ, (a + b).re = a.re + b.re := fun _ _ ↦ rfl
      have hre_smul_qI : ∀ r s : ℝ, (r • (((s : ℝ) : ℍ) * Quaternion.quatI)).re = 0 := by
        intro r s
        rw [Quaternion.quatI_def]
        simp
      rw [hre_add, hre_smul_qI, add_zero]
      rfl
    · simp [ht]
  have harg_k : (WithLp.toLp 2 ![ξ 0 + 2 * Λ₁.A * k 0 / Λ₁.B, ξ 1 + 2 * Λ₂.A * k 1 / Λ₂.B] :
      EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![2, 0] := by
    ext i; fin_cases i <;> simp [Λ₁, Λ₂, ξ, k]
  have harg_x : (WithLp.toLp 2 ![ξ 0 + 2 * Λ₁.A * x 0 / Λ₁.B, ξ 1 + 2 * Λ₂.A * x 1 / Λ₂.B] :
      EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext i; fin_cases i <;> simp [Λ₁, Λ₂, ξ, x]
  rw [harg_k, harg_x] at hS_eq
  have hre_eq := congrArg quatReCLM hS_eq
  change (stqqpftFun Λ₁ Λ₂ g f (x - k) (WithLp.toLp 2 ![2, 0])).re =
    (stqqpftFun Λ₁ Λ₂ g f (x - k) (WithLp.toLp 2 ![0, 0])).re at hre_eq
  rw [hre_formula 2, hre_formula 0] at hre_eq
  -- At `η₀ = 0`, integrand is `> 0` on `B₀`; at `η₀ = 2`, integrand is `< 0` on `B₀`
  have hpos_int : 0 < ∫ t in B₀, (1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 0) := by
    have hcont : ContinuousOn (fun t : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 0)) B₀ :=
      Continuous.continuousOn (by fun_prop)
    have hint_on : IntegrableOn (fun t : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 0)) B₀ volume :=
      (integrableOn_const (hs := hB₀_fin.ne) (C := 1 / (2 * Real.pi))).mono'
        (hcont.aestronglyMeasurable hB₀_meas)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hB₀_meas fun t ht ↦ ?_) hint_on]
    · have hsupp : B₀ ⊆ Function.support (fun t : EuclideanSpace ℝ (Fin 2) ↦
          (1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 0)) := by
        intro t ht
        rw [Function.mem_support]
        have hcos : 0 < Real.cos (t 0 ^ 2 + 2 * t 0 * 0) :=
          Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1.1, Real.pi_pos],
            by nlinarith [ht.1.1, ht.1.2, Real.two_le_pi]⟩
        positivity
      rw [Set.inter_eq_right.2 hsupp]
      exact hB₀_pos
    · have hcos : 0 < Real.cos (t 0 ^ 2 + 2 * t 0 * 0) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1.1, Real.pi_pos],
          by nlinarith [ht.1.1, ht.1.2, Real.two_le_pi]⟩
      positivity
  have hneg_int : ∫ t in B₀, (1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 2) < 0 := by
    have hpos_neg : 0 < ∫ t in B₀, -((1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 2)) := by
      have hcont : ContinuousOn (fun t : EuclideanSpace ℝ (Fin 2) ↦
          -((1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 2))) B₀ :=
        Continuous.continuousOn (by fun_prop)
      have hint_on : IntegrableOn (fun t : EuclideanSpace ℝ (Fin 2) ↦
          -((1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 2))) B₀ volume :=
        (integrableOn_const (hs := hB₀_fin.ne) (C := 1 / (2 * Real.pi))).mono'
          (hcont.aestronglyMeasurable hB₀_meas)
          (ae_of_all _ fun t ↦ by
            rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
      have hcos_neg : ∀ t ∈ B₀, Real.cos (t 0 ^ 2 + 2 * t 0 * 2) < 0 := by
        intro t ht
        refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
        · have hpi4 : Real.pi < 4 := Real.pi_lt_four
          nlinarith [ht.1.1]
        · have hpi3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
          nlinarith [ht.1.1, ht.1.2]
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hB₀_meas fun t ht ↦ ?_) hint_on]
      · have hsupp : B₀ ⊆ Function.support (fun t : EuclideanSpace ℝ (Fin 2) ↦
            -((1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 2))) := by
          intro t ht
          rw [Function.mem_support]
          have hc := hcos_neg t ht
          have hpi : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
          have hneg : (1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 2) < 0 :=
            mul_neg_of_pos_of_neg hpi hc
          linarith
        rw [Set.inter_eq_right.2 hsupp]
        exact hB₀_pos
      · have hc := hcos_neg t ht
        have hpi : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
        have hneg : (1 / (2 * Real.pi)) * Real.cos (t 0 ^ 2 + 2 * t 0 * 2) < 0 :=
          mul_neg_of_pos_of_neg hpi hc
        dsimp only [Pi.zero_apply]
        linarith
    rw [integral_neg] at hpos_neg
    linarith
  linarith

end Papers.arxiv_2204_09017
