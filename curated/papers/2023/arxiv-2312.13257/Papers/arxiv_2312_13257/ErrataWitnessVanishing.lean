module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13257.Defs
public import Papers.arxiv_2312_13257.ErrataWitnessVanishingSub
public import Papers.arxiv_2312_13257.Invariance
public import Papers.arxiv_2312_13257.LossWitnesses

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2312_13257.SmoothedConsistencySub
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.SubGaussian

/-!
# Vanishing Smooth Noise Discrepancy Witness (`\eqref{concl_vanishing_noise}`)

Formalizes a standard-Lean-axioms-only counterexample to the literal inequality in
`\eqref{concl_vanishing_noise}` (`main.tex:1619-1644`), which omits
the square root on `‖h_μ‖ * ‖h₀ - h_μ‖` (`main.tex:1636`) and writes `B = ‖φ''‖_∞` instead of
`Real.sqrt B` (`main.tex:1641`).

## Main declarations

- `Papers.arxiv_2312_13257.vanishing_concl_counterexample_eventually`: verifies all standing and
  local hypotheses of Lemma `lemma_vanishing` for `p n = n / 4`, `ρ = scalarHuberLoss 1`,
  `μ n = n ^ (-1 / 16)`, `σ n = n ^ (-1 / 32)`, `φ n = scaledGaussianPotential (n ^ (-1 / 8))`,
  `F_tilde = Measure.dirac 0`, and `hHat = minNormMEstimator (scalarHuberLoss 1)`, and proves that
  the literal `\eqref{concl_vanishing_noise}` inequality fails strictly for all sufficiently large
  `n`.
- `Papers.arxiv_2312_13257.refute_literal_concl_vanishing_noise`: unconditional refutation of
  the universal finite-`n` statement of literal `\eqref{concl_vanishing_noise}` under standard
  Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & formalization notes

`main.tex` (`arXiv:2312.13257`): lines 1619–1644.
See `Papers/arxiv_2312_13257/ErrataWitnessVanishingSub.lean` for helper potential, KKT, and
spectral bounds, and `Papers/arxiv_2312_13257/SmoothedVanishing.lean`
(`lemma_vanishing_moment_bound`) for the repaired bound with `Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)`
and `Real.sqrt B`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Gaussian Vector-Norm, Linear-Functional, and Tail Concentration -/

section TailBounds

private lemma prob_sum_sq_gt_le {n : ℕ} :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {u : Fin n → ℝ | 2 * (n : ℝ) < ∑ i : Fin n, u i ^ 2} ≤ Real.exp (-(n : ℝ) / 12) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let μ_u := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let S : (Fin n → ℝ) → ℝ := fun u ↦ ∑ i : Fin n, u i ^ 2
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  have hmp : MeasurePreserving S μ_u (TauCeti.Probability.chiSquaredMeasure n) := by
    refine ⟨hS_meas, ?_⟩
    have hm := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin n) 1
    simpa [μ_u, S] using hm
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) := ⟨by
    rw [← hmp.map_eq, Measure.map_apply hS_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hsub : {u : Fin n → ℝ | 2 * (n : ℝ) < S u} ⊆ S ⁻¹' {x : ℝ | 2 * (n : ℝ) ≤ x} :=
    fun u hu ↦ le_of_lt (by simpa [S] using hu)
  have hE_meas : MeasurableSet {x : ℝ | 2 * (n : ℝ) ≤ x} :=
    measurableSet_le measurable_const measurable_id
  have hpre : μ_u.real {u : Fin n → ℝ | 2 * (n : ℝ) < S u} ≤
      (TauCeti.Probability.chiSquaredMeasure n).real {x : ℝ | 2 * (n : ℝ) ≤ x} := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans_eq ?_
    rw [Measure.real, Measure.real, hmp.measure_preimage hE_meas.nullMeasurableSet]
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x))
      (TauCeti.Probability.chiSquaredMeasure n) := by
    have hmem : (1 / 4 : ℝ) ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure n) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr hn)]
      norm_num
    simpa [integrableExpSet] using hmem
  have hch := measure_ge_le_exp_mul_mgf (2 * (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 4) hint
  have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure (k := (n : ℝ)) (Nat.cast_nonneg n)
    (by norm_num : (1 / 4 : ℝ) < 2⁻¹)
  rw [show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] at hmgf
  have hpow_eq : (1 / 2 : ℝ) ^ (-((n : ℝ) / 2)) = Real.exp ((n : ℝ) / 2 * Real.log 2) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
      Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) ((n : ℝ) / 2)]
  have hlog2 : Real.log 2 < 5 / 6 := Real.log_two_lt_d9.trans (by norm_num)
  have hbound : Real.exp (-(1 / 4 : ℝ) * (2 * (n : ℝ))) * Real.exp ((n : ℝ) / 2 * Real.log 2) ≤
      Real.exp (-(n : ℝ) / 12) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine hpre.trans (hch.trans ?_)
  rw [show (fun ω : ℝ ↦ ω) = id from rfl, hmgf, hpow_eq]
  exact hbound

private lemma prob_pi_gaussianReal_abs_linear_ge_le {n : ℕ} (a : Fin n → ℝ)
    (ha : ∑ i : Fin n, a i ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {u : Fin n → ℝ | t ≤ |∑ i : Fin n, a i * u i|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  let μ_u := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
    exact (measureReal_le_one : μ_u.real _ ≤ 1).trans (by norm_num)
  have hindep : iIndepFun (fun (i : Fin n) (u : Fin n → ℝ) ↦ u i) μ_u :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hsubG : ∀ i : Fin n, HasSubgaussianMGF (fun u : Fin n → ℝ ↦ u i) 1 μ_u := fun i ↦
    HasLaw.hasSubgaussianMGF ⟨(measurable_pi_apply i).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq⟩
  let c_nn : ℝ≥0 := ∑ i : Fin n, ‖a i‖₊ ^ 2 * 1
  have hdot := hindep.hasSubgaussianMGF_dotProduct hsubG a
  have hS_subG : HasSubgaussianMGF (fun u : Fin n → ℝ ↦ ∑ i : Fin n, a i * u i) c_nn μ_u := by
    refine hdot.congr (ae_of_all _ fun u ↦ ?_)
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (a i)
  have hc_eq : (c_nn : ℝ) = ∑ i : Fin n, a i ^ 2 := by
    simp [c_nn, NNReal.coe_sum, NNReal.coe_pow, Real.norm_eq_abs, sq_abs]
  rcases eq_or_lt_of_le (show 0 ≤ (c_nn : ℝ) from c_nn.coe_nonneg) with hc0 | hc_pos
  · have hsum0 : ∑ i : Fin n, a i ^ 2 = 0 := hc_eq.symm.trans hc0.symm
    have ha0 : ∀ i : Fin n, a i = 0 := fun i ↦ by
      have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp hsum0
      exact sq_eq_zero_iff.mp (hmem i (Finset.mem_univ i))
    have hempty : {u : Fin n → ℝ | t ≤ |∑ i : Fin n, a i * u i|} = ∅ := by
      ext u; simp [ha0, ht_pos]
    change μ_u.real _ ≤ _
    rw [hempty, measureReal_empty]
    positivity
  have h_pos_tail := hS_subG.measure_ge_le ht
  have h_neg_tail := hS_subG.neg.measure_ge_le ht
  have hexp_le : Real.exp (-t ^ 2 / (2 * (c_nn : ℝ))) ≤ Real.exp (-t ^ 2 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hc1 : (c_nn : ℝ) ≤ 1 := hc_eq ▸ ha
    have hneg_t2 : -t ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg t)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  have hsub : {u : Fin n → ℝ | t ≤ |∑ i : Fin n, a i * u i|} ⊆
      {u : Fin n → ℝ | t ≤ ∑ i : Fin n, a i * u i} ∪
        {u : Fin n → ℝ | t ≤ -(∑ i : Fin n, a i * u i)} := fun u hu ↦ by
    simp only [mem_ofPred_eq, mem_union] at hu ⊢
    exact le_abs.mp hu
  have h1 : μ_u.real {u : Fin n → ℝ | t ≤ ∑ i : Fin n, a i * u i} ≤ Real.exp (-t ^ 2 / 2) :=
    h_pos_tail.trans hexp_le
  have h2 : μ_u.real {u : Fin n → ℝ | t ≤ -(∑ i : Fin n, a i * u i)} ≤ Real.exp (-t ^ 2 / 2) :=
    h_neg_tail.trans hexp_le
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (by linarith))

private lemma measurable_matrix_inv_aux {p : ℕ} :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) := by
  rw [show (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate from
    funext fun A ↦ by ext i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]]
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

private lemma measurable_resCoord (n p : ℕ) (α c : ℝ) (i : Fin n) :
    Measurable (fun gu : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦ let ε := α • WithLp.toLp 2 gu.2
      (ε - gu.1.toEuclideanLin ((gu.1ᵀ * gu.1 +
        c • 1)⁻¹.toEuclideanLin (gu.1ᵀ.toEuclideanLin ε))) i) := by
  let M_fn : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ := fun G ↦ Gᵀ * G + c • 1
  have hM_meas : Measurable M_fn := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun l ↦
    (Finset.measurable_sum Finset.univ fun r _ ↦ (Matrix.measurable_apply (i := r) (j := j)).mul
      (Matrix.measurable_apply (i := r) (j := l))).add measurable_const
  have hMinv_meas : Measurable (fun G ↦ (M_fn G)⁻¹) := measurable_matrix_inv_aux.comp hM_meas
  have h1 : Measurable (fun gu : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦ α * gu.2 i) :=
    measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)
  have hGw_meas : Measurable (fun gu : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦ ∑ k : Fin p,
      gu.1 i k * ∑ l : Fin p, (M_fn gu.1)⁻¹ k l * ∑ j : Fin n, gu.1 j l * (α * gu.2 j)) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ ((Matrix.measurable_apply (i := i) (j := k)).comp
      measurable_fst).mul (Finset.measurable_sum Finset.univ fun l _ ↦
        ((Matrix.measurable_apply (i := k) (j := l)).comp (hMinv_meas.comp measurable_fst)).mul
          (Finset.measurable_sum Finset.univ fun j _ ↦ ((Matrix.measurable_apply (i := j)
            (j := l)).comp measurable_fst).mul (measurable_const.mul ((measurable_pi_apply j).comp
              measurable_snd))))
  have heq : (fun gu : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦ let ε := α • WithLp.toLp 2 gu.2
      (ε - gu.1.toEuclideanLin ((gu.1ᵀ * gu.1 +
        c • 1)⁻¹.toEuclideanLin (gu.1ᵀ.toEuclideanLin ε))) i) =
      fun gu ↦ α * gu.2 i - ∑ k : Fin p, gu.1 i k *
        ∑ l : Fin p, (M_fn gu.1)⁻¹ k l * ∑ j : Fin n, gu.1 j l * (α * gu.2 j) := by
    ext gu; simp only [M_fn, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [heq]; exact h1.sub hGw_meas

private lemma prob_resid_inf_ge_one_le {n : ℕ} {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (GoodG : Set (Matrix (Fin n) (Fin (n / 4)) ℝ)) (hGood_meas : MeasurableSet GoodG)
    (hGood_pd : ∀ G ∈ GoodG, (Gᵀ * G).PosDef) :
    let p := n / 4
    let M_fn : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ := fun G ↦ Gᵀ * G + c • 1
    let resCoord : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) → Fin n → ℝ := fun gu i ↦
      let ε := α • WithLp.toLp 2 gu.2
      (ε - gu.1.toEuclideanLin ((M_fn gu.1)⁻¹.toEuclideanLin (gu.1ᵀ.toEuclideanLin ε))) i
    ((TauCeti.Probability.stdGaussianMatrix n p).prod
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
      {gu | gu.1 ∈ GoodG ∧
        ∃ i : Fin n, 1 ≤ |resCoord gu i|} ≤ 2 * (n : ℝ) * Real.exp (-α⁻¹ ^ 2 / 2) := by
  intro p M_fn resCoord
  let μ_G := TauCeti.Probability.stdGaussianMatrix n p
  let μ_u := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let S : Set (Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ)) :=
    {gu | gu.1 ∈ GoodG ∧ ∃ i : Fin n, 1 ≤ |resCoord gu i|}
  have hS_meas : MeasurableSet S := by
    rw [show S = (GoodG ×ˢ Set.univ) ∩ ⋃ i : Fin n, {gu | 1 ≤ |resCoord gu i|} by
      ext gu
      simp only [S, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_iUnion]
      exact Iff.rfl]
    exact (hGood_meas.prod MeasurableSet.univ).inter (MeasurableSet.iUnion fun i ↦
      measurableSet_le measurable_const (measurable_resCoord n p α c i).norm)
  have hslice : ∀ G : Matrix (Fin n) (Fin p) ℝ,
      μ_u (Prod.mk G ⁻¹' S) ≤ ENNReal.ofReal (2 * (n : ℝ) * Real.exp (-α⁻¹ ^ 2 / 2)) := fun G ↦ by
    by_cases hG : G ∈ GoodG
    · have hM : (M_fn G).PosDef := posDef_gram_add_nonneg_smul hc (hGood_pd G hG)
      have hcoord_le : ∀ i : Fin n, μ_u.real {u : Fin n → ℝ | 1 ≤ |resCoord (G, u) i|} ≤
          2 * Real.exp (-α⁻¹ ^ 2 / 2) := fun i ↦ by
        obtain ⟨hres_id, hv_norm⟩ := resid_eq_inner_of_gram_add_smul G hc rfl hM i
        let v := EuclideanSpace.single i (1 : ℝ) - G.toEuclideanLin
          ((M_fn G)⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin (EuclideanSpace.single i 1)))
        rw [show {u : Fin n → ℝ | 1 ≤ |resCoord (G, u) i|} =
            {u : Fin n → ℝ | α⁻¹ ≤ |∑ j : Fin n, v j * u j|} by
          ext u; simp only [mem_ofPred_eq]
          have hrc : resCoord (G, u) i = α * ∑ j : Fin n, v j * u j := by
            dsimp only [resCoord, M_fn, v]; rw [hres_id, real_inner_smul_right, PiLp.inner_apply]
            refine congrArg (α * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            simp [RCLike.inner_apply, conj_trivial, mul_comm]
          rw [hrc, abs_mul, abs_of_pos hα, ← inv_le_iff_one_le_mul₀' hα]]
        exact prob_pi_gaussianReal_abs_linear_ge_le v
          (by rw [← EuclideanSpace.real_norm_sq_eq]; exact hv_norm) (inv_pos.mpr hα).le
      have hsum_real : μ_u.real (Prod.mk G ⁻¹' S) ≤ 2 * (n : ℝ) * Real.exp (-α⁻¹ ^ 2 / 2) := by
        rw [show Prod.mk G ⁻¹' S = ⋃ i : Fin n, {u : Fin n → ℝ | 1 ≤ |resCoord (G, u) i|} by
          ext u; simp [S, hG]]
        calc μ_u.real (⋃ i : Fin n, {u : Fin n → ℝ | 1 ≤ |resCoord (G, u) i|})
            ≤ ∑ i : Fin n, μ_u.real {u : Fin n → ℝ | 1 ≤ |resCoord (G, u) i|} :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _ : Fin n, (2 * Real.exp (-α⁻¹ ^ 2 / 2)) := Finset.sum_le_sum fun i _ ↦ hcoord_le i
          _ = 2 * (n : ℝ) * Real.exp (-α⁻¹ ^ 2 / 2) := by simp; ring
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hsum_real
    · rw [show Prod.mk G ⁻¹' S = ∅ by ext u; simp [S, hG], measure_empty]; exact bot_le
  have hprod_le : (μ_G.prod μ_u) S ≤ ENNReal.ofReal (2 * (n : ℝ) * Real.exp (-α⁻¹ ^ 2 / 2)) := by
    rw [Measure.prod_apply hS_meas]; exact (lintegral_mono hslice).trans_eq (by simp [μ_G])
  rw [Measure.real_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hprod_le

end TailBounds

/-! ### 4. Main Counterexample and Refutation Theorems -/

section Counterexample

private lemma exp_neg_rpow_le_of_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial k : ℝ) * x ^ (-((k : ℝ))) := by
  have h1 : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx.le k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ ≤ (x ^ k / (Nat.factorial k : ℝ))⁻¹ :=
        inv_anti₀ (div_pos (pow_pos hx k) hfac_pos) h1
    _ = (Nat.factorial k : ℝ) * (x ^ k)⁻¹ := by rw [inv_div]; ring
    _ = (Nat.factorial k : ℝ) * x ^ (-((k : ℝ))) := by
        rw [← Real.rpow_natCast x k, ← Real.rpow_neg hx.le]

private lemma exp_neg_div_le_mul_rpow {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) :
    Real.exp (-(n : ℝ) / d) ≤ d * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp := exp_neg_rpow_le_of_pow (by positivity : (0 : ℝ) < (n : ℝ) / d) 1
  rw [Nat.factorial_one, Nat.cast_one, one_mul,
    show ((n : ℝ) / d) ^ (-(1 : ℝ)) = d * (n : ℝ) ^ (-1 : ℝ) by
      rw [Real.rpow_neg (by positivity), Real.rpow_one, inv_div, div_eq_mul_inv,
        Real.rpow_neg_one], show -((n : ℝ) / d) = -(n : ℝ) / d by ring] at hexp
  exact hexp.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)) hd.le)

private lemma one_div_le_rpow_neg_quarter {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rw [one_div, ← Real.rpow_neg_one (n : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

private lemma tendsto_p_div_n_one_fourth :
    Tendsto (fun n : ℕ ↦ ((n / 4 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 4)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnat : 4 * (n / 4) ≤ n ∧ n ≤ 4 * (n / 4) + 3 := by omega
  have hdiff_abs : |((n / 4 : ℕ) : ℝ) / (n : ℝ) - 1 / 4| ≤ 3 / (4 * (n : ℝ)) := by
    rw [show ((n / 4 : ℕ) : ℝ) / (n : ℝ) - 1 / 4 =
      (4 * ((n / 4 : ℕ) : ℝ) - (n : ℝ)) / (4 * (n : ℝ)) by field_simp [hn_pos.ne'],
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * n)]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by positivity)
    · linarith [show (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 from by exact_mod_cast hnat.2]
    · linarith [show 4 * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) from by exact_mod_cast hnat.1]
  have hlt : 3 / (4 * (n : ℝ)) < ε := by
    have h1 : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
    rw [div_lt_iff₀ hε] at h1; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * n)]; linarith
  rw [Real.dist_eq]; exact hdiff_abs.trans_lt hlt

private noncomputable def sphereNet (p : ℕ) (hp : 1 ≤ p) :
    Finset (EuclideanSpace ℝ (Fin p)) :=
  Classical.choose (exists_sphere_covering_finset p hp)

private lemma sphereNet_spec {p : ℕ} (hp : 1 ≤ p) :
    (sphereNet p hp).card ≤ 61 ^ p ∧
      (∀ u ∈ sphereNet p hp, ‖u‖ = 1) ∧
      (∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → ∃ u ∈ sphereNet p hp, ‖v - u‖ ≤ 1 / 30) :=
  Classical.choose_spec (exists_sphere_covering_finset p hp)

private def goodDesignSet (n : ℕ) (hn : 16 ≤ n) :
    Set (Matrix (Fin n) (Fin (n / 4)) ℝ) :=
  have hp : 1 ≤ n / 4 := by omega
  {G | ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ) ∧
    ∀ u ∈ sphereNet (n / 4) hp, (n : ℝ) / 25 < ‖G.toEuclideanLin u‖ ^ 2}

private lemma measurable_apply_norm_sq {n p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ‖G.toEuclideanLin u‖ ^ 2) := by
  have heq : (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ‖G.toEuclideanLin u‖ ^ 2) =
      fun G ↦ ∑ i : Fin n, (∑ j : Fin p, G i j * u j) ^ 2 := by
    funext G
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (Matrix.measurable_apply (i := i) (j := j)).mul measurable_const).pow_const 2

private lemma measurableSet_goodDesignSet {n : ℕ} (hn : 16 ≤ n) :
    MeasurableSet (goodDesignSet n hn) := by
  have hp : 1 ≤ n / 4 := by omega
  rw [show goodDesignSet n hn =
      {G : Matrix (Fin n) (Fin (n / 4)) ℝ |
        ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)} ∩
      ⋂ u ∈ sphereNet (n / 4) hp,
        {G : Matrix (Fin n) (Fin (n / 4)) ℝ | (n : ℝ) / 25 < ‖G.toEuclideanLin u‖ ^ 2} by
    ext G; simp [goodDesignSet]]
  exact (measurableSet_le (measurable_toEuclideanCLM_opNorm_aux n (n / 4)) measurable_const).inter
    (Finset.measurableSet_biInter _ fun u _ ↦
      measurableSet_lt measurable_const (measurable_apply_norm_sq u))

private lemma norm_ge_and_posDef_of_mem_goodDesignSet {n : ℕ} (hn : 16 ≤ n)
    {G : Matrix (Fin n) (Fin (n / 4)) ℝ} (hG : G ∈ goodDesignSet n hn) :
    (∀ v : EuclideanSpace ℝ (Fin (n / 4)),
        Real.sqrt (n : ℝ) / 10 * ‖v‖ ≤ ‖G.toEuclideanLin v‖) ∧
      (Gᵀ * G).PosDef := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp : 1 ≤ n / 4 := by omega
  obtain ⟨hop, hnet⟩ := hG
  have hnet' : ∀ u ∈ sphereNet (n / 4) hp, Real.sqrt (n : ℝ) / 5 ≤ ‖G.toEuclideanLin u‖ := by
    intro u hu
    have hlt := hnet u hu
    have hle : (Real.sqrt (n : ℝ) / 5) ^ 2 ≤ ‖G.toEuclideanLin u‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le, show (5 : ℝ) ^ 2 = 25 by norm_num]
      exact hlt.le
    exact le_of_sq_le_sq hle (norm_nonneg _)
  have hlow := norm_ge_of_net_and_opNorm (sphereNet_spec hp).2.2 hop hnet'
  exact ⟨hlow, posDef_gram_of_norm_ge (by positivity) hlow⟩

private def vanishingResBad (n : ℕ) (hn : 16 ≤ n) (c : ℝ) :
    Set (Matrix (Fin n) (Fin (n / 4)) ℝ × (Fin n → ℝ)) :=
  let ε_u : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ ((n : ℝ) ^ (-(1 / 32 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ))) • WithLp.toLp 2 u
  {gu | gu.1 ∈ goodDesignSet n hn ∧
    ∃ i : Fin n, 1 ≤ |(ε_u gu.2 - gu.1.toEuclideanLin ((gu.1ᵀ * gu.1 + c • 1)⁻¹.toEuclideanLin
      (gu.1ᵀ.toEuclideanLin (ε_u gu.2)))) i|}

private def vanishingBad (n : ℕ) (hn : 16 ≤ n) :
    Set (Matrix (Fin n) (Fin (n / 4)) ℝ × (Fin n → ℝ)) :=
  have hp : 1 ≤ n / 4 := by omega
  {gu | 3 * Real.sqrt (n : ℝ) < ‖gu.1.toEuclideanLin.toContinuousLinearMap‖} ∪
    {gu | ∃ u ∈ sphereNet (n / 4) hp, ‖gu.1.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} ∪
    {gu | 2 * (n : ℝ) < ∑ i : Fin n, gu.2 i ^ 2} ∪
    vanishingResBad n hn 0 ∪
    vanishingResBad n hn ((n : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ)))

private lemma vanishing_bad_prob_le {n : ℕ} (hn : 16 ≤ n) :
    let P₀ := (TauCeti.Probability.stdGaussianMatrix n (n / 4)).prod
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    MeasurableSet (vanishingBad n hn) ∧
      P₀.real (vanishingBad n hn) ≤ 1589 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro P₀; let p := n / 4; let μ : ℝ := (n : ℝ) ^ (-(1 / 16 : ℝ))
  let σ : ℝ := (n : ℝ) ^ (-(1 / 32 : ℝ)); let s : ℝ := (n : ℝ) ^ (-(1 / 8 : ℝ))
  have hn1 : 1 ≤ n := by omega
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let B₁ : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {G | 3 * Real.sqrt (n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖}
  let B₂ : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {G | ∃ u ∈ sphereNet p hp1, ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25}
  let B₃ : Set (Fin n → ℝ) := {u | 2 * (n : ℝ) < ∑ i : Fin n, u i ^ 2}
  let Bad₁ := B₁ ×ˢ (Set.univ : Set (Fin n → ℝ))
  let Bad₂ := B₂ ×ˢ (Set.univ : Set (Fin n → ℝ))
  let Bad₃ := (Set.univ : Set (Matrix (Fin n) (Fin p) ℝ)) ×ˢ B₃
  have hm_res : ∀ c : ℝ, MeasurableSet (vanishingResBad n hn c) := fun c ↦ by
    have hset : vanishingResBad n hn c =
        ((goodDesignSet n hn) ×ˢ (Set.univ : Set (Fin n → ℝ))) ∩
        ⋃ i : Fin n, {gu | 1 ≤ |((σ * s) • WithLp.toLp 2 gu.2 - gu.1.toEuclideanLin
          ((gu.1ᵀ * gu.1 + c • 1)⁻¹.toEuclideanLin
            (gu.1ᵀ.toEuclideanLin ((σ * s) • WithLp.toLp 2 gu.2)))) i|} := by
      ext gu; simp [vanishingResBad, σ, s]
    rw [hset]
    exact ((measurableSet_goodDesignSet hn).prod MeasurableSet.univ).inter
      (MeasurableSet.iUnion fun i ↦
        measurableSet_le measurable_const (measurable_resCoord n p (σ * s) c i).norm)
  have hm_B₂ : MeasurableSet B₂ := by
    rw [show B₂ = ⋃ u ∈ sphereNet p hp1, {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} by
      ext G; simp [B₂]]
    exact Finset.measurableSet_biUnion _ fun u _ ↦
      measurableSet_le (measurable_apply_norm_sq u) measurable_const
  have hm_Bad : MeasurableSet (vanishingBad n hn) :=
    ((((measurableSet_lt measurable_const ((measurable_toEuclideanCLM_opNorm_aux n p).comp
        measurable_fst)).union (hm_B₂.preimage measurable_fst)).union
      (measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).pow_const 2))).union
      (hm_res 0)).union (hm_res ((n : ℝ) * μ))
  refine ⟨hm_Bad, ?_⟩
  have hBad_eq : vanishingBad n hn =
      Bad₁ ∪ Bad₂ ∪ Bad₃ ∪ vanishingResBad n hn 0 ∪ vanishingResBad n hn ((n : ℝ) * μ) := by
    ext gu
    dsimp only [vanishingBad, Bad₁, Bad₂, Bad₃, B₁, B₂, B₃, μ, p]
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, mem_ofPred_eq, and_true, true_and]
  have hBad₁_le : P₀.real Bad₁ ≤ 1 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [show P₀.real Bad₁ = (TauCeti.Probability.stdGaussianMatrix n p).real B₁ by
      simp [P₀, Bad₁, p, Measure.real, Measure.prod_prod, measure_univ]]
    simpa only [one_mul] using
      (prob_opNorm_stdGaussianMatrix_gt_le hn1 (by dsimp [p]; omega)).trans
        (one_div_le_rpow_neg_quarter hn1)
  have hBad₂_le : P₀.real Bad₂ ≤ 40 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [show P₀.real Bad₂ = (TauCeti.Probability.stdGaussianMatrix n p).real B₂ by
      simp [P₀, Bad₂, p, Measure.real, Measure.prod_prod, measure_univ]]
    have hnet := prob_sphere_net_bad_le hn (sphereNet_spec hp1).1 (sphereNet_spec hp1).2.1
    calc (TauCeti.Probability.stdGaussianMatrix n p).real B₂
        ≤ 40 / (n : ℝ) := hnet
      _ = 40 * (1 / (n : ℝ)) := by ring
      _ ≤ 40 * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_div_le_rpow_neg_quarter hn1) (by norm_num)
  have hBad₃_le : P₀.real Bad₃ ≤ 12 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [show P₀.real Bad₃ = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real B₃ by
      simp [P₀, Bad₃, Measure.real, Measure.prod_prod, measure_univ]]
    exact prob_sum_sq_gt_le.trans (exp_neg_div_le_mul_rpow hn1 (by norm_num))
  have hres_tail : ∀ c : ℝ, 0 ≤ c →
      P₀.real (vanishingResBad n hn c) ≤ 768 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := fun c hc ↦ by
    have hpr : P₀.real (vanishingResBad n hn c) ≤ 2 * (n : ℝ) * Real.exp (-((σ * s)⁻¹) ^ 2 / 2) :=
      prob_resid_inf_ge_one_le (mul_pos (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_pos_of_pos hn_pos _)) hc (goodDesignSet n hn) (measurableSet_goodDesignSet hn)
        (fun G hG ↦ (norm_ge_and_posDef_of_mem_goodDesignSet hn hG).2)
    have hinv_sq : -((σ * s)⁻¹) ^ 2 / 2 = -((n : ℝ) ^ (5 / 16 : ℝ) / 2) := by
      have hss : σ * s = (n : ℝ) ^ (-(5 / 32 : ℝ)) := by
        dsimp [σ, s]; rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [hss, ← Real.rpow_neg hn_pos.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      rw [show (5 / 32 : ℝ) * (2 : ℕ) = 5 / 16 by push_cast; norm_num]; ring
    have hx4 : ((n : ℝ) ^ (5 / 16 : ℝ) / 2) ^ (-((4 : ℕ) : ℝ)) = 16 * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      push_cast; rw [show -(-(4 : ℝ)) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num; ring
    have hexp := (exp_neg_rpow_le_of_pow (by positivity : (0 : ℝ) < (n : ℝ) ^ (5 / 16 : ℝ) / 2)
      4).trans_eq (by rw [hx4, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]])
    rw [hinv_sq] at hpr; refine hpr.trans ?_
    calc 2 * (n : ℝ) * Real.exp (-((n : ℝ) ^ (5 / 16 : ℝ) / 2))
        ≤ 2 * (n : ℝ) * (24 * (16 * (n : ℝ) ^ (-(5 / 4 : ℝ)))) := by gcongr
      _ = 768 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [show 2 * (n : ℝ) * (24 * (16 * (n : ℝ) ^ (-(5 / 4 : ℝ)))) =
              768 * ((n : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ))) by ring]
            congr 1; nth_rw 1 [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  rw [hBad_eq]
  linarith [hBad₁_le, hBad₂_le, hBad₃_le, hres_tail 0 le_rfl,
    hres_tail ((n : ℝ) * μ) (by positivity), show (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) by positivity,
    measureReal_union_le (Bad₁ ∪ Bad₂ ∪ Bad₃ ∪ vanishingResBad n hn 0)
      (vanishingResBad n hn ((n : ℝ) * μ)) (μ := P₀),
    measureReal_union_le (Bad₁ ∪ Bad₂ ∪ Bad₃) (vanishingResBad n hn 0) (μ := P₀),
    measureReal_union_le (Bad₁ ∪ Bad₂) Bad₃ (μ := P₀), measureReal_union_le Bad₁ Bad₂ (μ := P₀)]

private lemma vanishing_good_pointwise_bounds {n : ℕ} (hn : 16 ≤ n)
    {gu : Matrix (Fin n) (Fin (n / 4)) ℝ × (Fin n → ℝ)} (hgu : gu ∉ vanishingBad n hn) :
    let μ : ℝ := (n : ℝ) ^ (-(1 / 16 : ℝ))
    let σ : ℝ := (n : ℝ) ^ (-(1 / 32 : ℝ))
    let s : ℝ := (n : ℝ) ^ (-(1 / 8 : ℝ))
    let φ := scaledGaussianPotential s
    let ε := (σ * s) • WithLp.toLp 2 gu.2
    let h₀ := minNormMEstimator (scalarHuberLoss 1) gu.1 ε
    let h_μ := ridgeMEstimator (scalarHuberLoss 1) μ gu.1 ε
    let trV_0 := jacobianTrace (fun ε' ↦ vecMap (deriv (scalarHuberLoss 1))
      (ε' - gu.1.toEuclideanLin (minNormMEstimator (scalarHuberLoss 1) gu.1 ε'))) ε
    let trV_μ := jacobianTrace (fun ε' ↦ vecMap (deriv (scalarHuberLoss 1))
      (ε' - gu.1.toEuclideanLin (ridgeMEstimator (scalarHuberLoss 1) μ gu.1 ε'))) ε
    let phiDerivNorm := Real.sqrt (∑ i : Fin n, deriv φ (s * gu.2 i) ^ 2)
    (1 / 50 : ℝ) * μ ≤ |trV_0 - trV_μ| / (n : ℝ) ∧
      (phiDerivNorm / Real.sqrt (n : ℝ)) * (‖h_μ‖ * ‖h₀ - h_μ‖) ≤
        400 * Real.sqrt 2 * (n : ℝ) ^ (-(3 / 16 : ℝ)) := by
  intro μ σ s φ ε h₀ h_μ trV_0 trV_μ phiDerivNorm
  have hp1 : 1 ≤ n / 4 := by omega
  have hnot := hgu; simp only [vanishingBad, mem_union, not_or] at hnot
  have h2 : ‖gu.1.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ) :=
    not_lt.mp hnot.1.1.1.1
  have hnet_gt : ∀ u ∈ sphereNet (n / 4) hp1, (n : ℝ) / 25 < ‖gu.1.toEuclideanLin u‖ ^ 2 := by
    intro u hu
    by_contra hle
    exact hnot.1.1.1.2 ⟨u, hu, not_lt.mp hle⟩
  have hG_good : gu.1 ∈ goodDesignSet n hn := ⟨h2, hnet_gt⟩
  have h3 : ∑ i : Fin n, gu.2 i ^ 2 ≤ 2 * (n : ℝ) := not_lt.mp hnot.1.1.2
  have h4₀ : ∀ i : Fin n, |(ε - gu.1.toEuclideanLin ((gu.1ᵀ * gu.1)⁻¹.toEuclideanLin
      (gu.1ᵀ.toEuclideanLin ε))) i| < 1 := fun i ↦ by
    by_contra hi
    exact hnot.1.2 ⟨hG_good, i, by simpa [vanishingResBad, ε, σ, s] using not_lt.mp hi⟩
  have h4₁ : ∀ i : Fin n, |(ε - gu.1.toEuclideanLin ((gu.1ᵀ * gu.1 +
      ((n : ℝ) * μ) • 1)⁻¹.toEuclideanLin (gu.1ᵀ.toEuclideanLin ε))) i| < 1 := fun i ↦ by
    by_contra hi
    exact hnot.2 ⟨hG_good, i, by simpa [vanishingResBad, ε, σ, s, μ] using not_lt.mp hi⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hn_pos _
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hn_pos _
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hn_pos _
  obtain ⟨hG_low, hM₀⟩ := norm_ge_and_posDef_of_mem_goodDesignSet hn hG_good
  let M₁ : Matrix (Fin (n / 4)) (Fin (n / 4)) ℝ := gu.1ᵀ * gu.1 + ((n : ℝ) * μ) • 1
  have hM₁ : M₁.PosDef := posDef_gram_add_nonneg_smul (by positivity) hM₀
  obtain ⟨hh0_eq, htr0_eq⟩ := minNormMEstimator_huber_eq_and_trace hn1 hM₀ h4₀
  obtain ⟨hhμ_eq, htrμ_eq⟩ := ridgeMEstimator_huber_eq_and_trace hn1 hμ_pos gu.1 h4₁
  have htr_diff : |trV_0 - trV_μ| / (n : ℝ) = μ * M₁⁻¹.trace := by
    dsimp only [trV_0, trV_μ]; rw [htr0_eq, htrμ_eq]
    have htr_nn : 0 ≤ M₁⁻¹.trace :=
      Finset.sum_nonneg fun j _ ↦ (diag_mul_inv_ge_one_of_posDef hM₁ j).1.le
    rw [show ((n : ℝ) - ((n / 4 : ℕ) : ℝ)) -
          ((n : ℝ) - ((n / 4 : ℕ) : ℝ) + ((n : ℝ) * μ) * M₁⁻¹.trace) =
        -(((n : ℝ) * μ) * M₁⁻¹.trace) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by positivity) htr_nn)]
    field_simp [hn_pos.ne']
  have hdiag_inv : ∀ j : Fin (n / 4), (10 * (n : ℝ))⁻¹ ≤ M₁⁻¹ j j := fun j ↦ by
    obtain ⟨hinv_pos, hge1⟩ := diag_mul_inv_ge_one_of_posDef hM₁ j
    have hcol_sq : ∑ i : Fin n, (gu.1 i j) ^ 2 ≤ 9 * (n : ℝ) := by
      let e : EuclideanSpace ℝ (Fin (n / 4)) := EuclideanSpace.single j 1
      have hGe : gu.1.toEuclideanLin e = WithLp.toLp 2 (fun i : Fin n ↦ gu.1 i j) := by
        ext i; simp [e, Matrix.toLpLin_apply, Matrix.mulVec_single]
      have hle_op : ‖gu.1.toEuclideanLin e‖ ≤ 3 * Real.sqrt (n : ℝ) :=
        (ContinuousLinearMap.le_opNorm gu.1.toEuclideanLin.toContinuousLinearMap e).trans
          (by rw [show ‖e‖ = 1 by simp [e], mul_one]; exact h2)
      rw [show ∑ i : Fin n, (gu.1 i j) ^ 2 = ‖gu.1.toEuclideanLin e‖ ^ 2 by
        rw [hGe, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
      exact (pow_le_pow_left₀ (norm_nonneg _) hle_op 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num)
    have hμ_le1 : μ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
    have hMjj_le : M₁ j j ≤ 10 * (n : ℝ) := by
      rw [show M₁ j j = ∑ i : Fin n, (gu.1 i j) ^ 2 + (n : ℝ) * μ by
        simp [M₁, Matrix.mul_apply, sq]]; nlinarith
    have hMjj_pos : 0 < M₁ j j := by
      by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hinv_pos.le]
    exact (inv_anti₀ hMjj_pos hMjj_le).trans ((inv_le_iff_one_le_mul₀' hMjj_pos).mpr hge1)
  have htr_ge : (1 / 50 : ℝ) ≤ M₁⁻¹.trace := by
    calc (1 / 50 : ℝ) = ((n : ℝ) / 5) * (10 * (n : ℝ))⁻¹ := by field_simp [hn_pos.ne']; norm_num
      _ ≤ ((n / 4 : ℕ) : ℝ) * (10 * (n : ℝ))⁻¹ := by
          gcongr; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show n ≤ (n / 4) * 5 by omega)
      _ = ∑ _j : Fin (n / 4), (10 * (n : ℝ))⁻¹ := by simp
      _ ≤ ∑ j : Fin (n / 4), M₁⁻¹ j j := Finset.sum_le_sum fun j _ ↦ hdiag_inv j
  have hLHS_bd : (1 / 50 : ℝ) * μ ≤ |trV_0 - trV_μ| / (n : ℝ) := by
    rw [htr_diff, mul_comm (1 / 50 : ℝ) μ]; exact mul_le_mul_of_nonneg_left htr_ge hμ_pos.le
  have hε_norm : ‖ε‖ ≤ σ * s * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    have hu_norm : ‖WithLp.toLp 2 gu.2‖ ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := le_of_sq_le_sq (by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn_pos.le]
      simpa [Real.norm_eq_abs, sq_abs] using h3) (by positivity)
    dsimp [ε]; rw [norm_smul, Real.norm_of_nonneg (mul_pos hσ_pos hs_pos).le]
    exact (mul_le_mul_of_nonneg_left hu_norm (by positivity)).trans_eq (by ring)
  have hκ_pos : 0 < Real.sqrt (n : ℝ) / 10 := by positivity
  have hκ_inv : (Real.sqrt (n : ℝ) / 10)⁻¹ = 10 * (Real.sqrt (n : ℝ))⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
  have hM_le : ∀ (c : ℝ) (_hc : 0 ≤ c) (M : Matrix (Fin (n / 4)) (Fin (n / 4)) ℝ)
      (_hM_eq : M = gu.1ᵀ * gu.1 + c • 1) (_hM : M.PosDef),
      ‖M⁻¹.toEuclideanLin (gu.1ᵀ.toEuclideanLin ε)‖ ≤ 10 * Real.sqrt 2 * σ * s :=
    fun c hc M hM_eq hM ↦ by
      have hb := (norm_inv_gram_add_smul_mul_le hc hκ_pos hG_low hM_eq hM ε).trans
        (mul_le_mul_of_nonneg_left hε_norm (inv_pos.mpr hκ_pos).le)
      rw [hκ_inv] at hb; exact hb.trans_eq (by field_simp [(Real.sqrt_pos.mpr hn_pos).ne'])
  have h0_norm : ‖h₀‖ ≤ 10 * Real.sqrt 2 * σ * s := by
    change ‖minNormMEstimator (scalarHuberLoss 1) gu.1 ε‖ ≤ _; rw [hh0_eq]
    exact hM_le 0 le_rfl (gu.1ᵀ * gu.1) (by simp) hM₀
  have hμ_norm : ‖h_μ‖ ≤ 10 * Real.sqrt 2 * σ * s := by
    change ‖ridgeMEstimator (scalarHuberLoss 1) μ gu.1 ε‖ ≤ _; rw [hhμ_eq]
    exact hM_le ((n : ℝ) * μ) (by positivity) M₁ rfl hM₁
  have hphi_norm : phiDerivNorm / Real.sqrt (n : ℝ) ≤ Real.sqrt 2 / s := by
    have hsum_le : ∑ i : Fin n, deriv φ (s * gu.2 i) ^ 2 ≤ 2 * (n : ℝ) / s ^ 2 := by
      rw [show ∑ i : Fin n, deriv φ (s * gu.2 i) ^ 2 = (∑ i : Fin n, gu.2 i ^ 2) / s ^ 2 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by
          change deriv (scaledGaussianPotential s) (s * gu.2 i) ^ 2 = gu.2 i ^ 2 / s ^ 2
          rw [deriv_scaledGaussianPotential hs_pos.ne']; field_simp [hs_pos.ne']]
      exact div_le_div_of_nonneg_right h3 (sq_nonneg _)
    have hrt_le := Real.sqrt_le_sqrt hsum_le
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hs_pos.le]
      at hrt_le
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) hs_pos]
    exact (mul_le_mul_of_nonneg_right hrt_le hs_pos.le).trans_eq (div_mul_cancel₀ _ hs_pos.ne')
  have hRHS_bd : (phiDerivNorm / Real.sqrt (n : ℝ)) * (‖h_μ‖ * ‖h₀ - h_μ‖) ≤
      400 * Real.sqrt 2 * (n : ℝ) ^ (-(3 / 16 : ℝ)) := by
    have h1 : (phiDerivNorm / Real.sqrt (n : ℝ)) * (‖h_μ‖ * ‖h₀ - h_μ‖) ≤
        (Real.sqrt 2 / s) * ((10 * Real.sqrt 2 * σ * s) * (20 * Real.sqrt 2 * σ * s)) := by
      gcongr; exact (norm_sub_le _ _).trans (by linarith)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3_exp : σ ^ 2 * s = (n : ℝ) ^ (-(3 / 16 : ℝ)) := by
      dsimp [σ, s]; rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 32 : ℝ))) 2,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; push_cast; norm_num
    refine h1.trans_eq ?_; rw [← h3_exp,
      show (Real.sqrt 2 / s) * ((10 * Real.sqrt 2 * σ * s) * (20 * Real.sqrt 2 * σ * s)) =
        200 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) * (σ ^ 2 * s) by
          field_simp [hs_pos.ne']; ring, hsq2]; ring
  exact ⟨hLHS_bd, hRHS_bd⟩

/-- **Eventual failure of the literal `\eqref{concl_vanishing_noise}` inequality
(`main.tex:1619-1644`)**: verifies all standing and local hypotheses of `lemma_vanishing` and
`lemma_vanishing_moment_bound` for `p n = n / 4`, `ρ = scalarHuberLoss 1`, `μ n = n ^ (-1 / 16)`,
`σ n = n ^ (-1 / 32)`, `φ n = scaledGaussianPotential (n ^ (-1 / 8))`, `B n = n ^ (1 / 4)`,
`F_tilde = Measure.dirac 0`, and `hHat = minNormMEstimator (scalarHuberLoss 1)`, and proves that
the literal inequality fails strictly (`literalRHS < LHS`) for all sufficiently large `n`. -/
theorem vanishing_concl_counterexample_eventually :
    let p : ℕ → ℕ := fun n ↦ n / 4
    let ρ : ℝ → ℝ := scalarHuberLoss 1
    let μ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 16 : ℝ))
    let σ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 32 : ℝ))
    let s : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 8 : ℝ))
    let φ : ℕ → ℝ → ℝ := fun n ↦ scaledGaussianPotential (s n)
    let B : ℕ → ℝ := fun n ↦ (s n) ^ (-2 : ℝ)
    let F_tilde : Measure ℝ := Measure.dirac 0
    let hHat : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin (p n)) :=
      fun _ q ↦ minNormMEstimator (scalarHuberLoss 1) q.1 q.2
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧
      Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 4)) ∧
      Tendsto σ atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ σ n * Real.sqrt (n : ℝ)) atTop atTop ∧
      (∀ n ≥ 1, 0 < μ n ∧ Real.sqrt (μ n) ≤ σ n) ∧
      AsLoss ρ ∧
      (∀ n ≥ 1, ContDiff ℝ 2 (φ n) ∧
        (∀ x : ℝ, |deriv (deriv (φ n)) x| ≤ B n) ∧
        IsProbabilityMeasure (logDensityMeasure (φ n))) ∧
      IsProbabilityMeasure F_tilde ∧
      (∀ n : ℕ, Measurable (hHat n) ∧
        ∀ G ε', IsMinOn (mEstimatorObj ρ G ε') Set.univ (hHat n (G, ε'))) ∧
      ∀ᶠ n : ℕ in atTop,
        let Q := (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
          ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n (φ n)))
        let ε := fun q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
          WithLp.toLp 2 (fun i : Fin n ↦ q.2.1 i + σ n * q.2.2 i)
        let h₀ := fun q ↦ hHat n (q.1, ε q)
        let h_μ := fun q ↦ ridgeMEstimator ρ (μ n) q.1 (ε q)
        let trV_0 := fun q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) (ε q)
        let trV_μ := fun q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) (ε q)
        let phiDerivNorm := fun q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
          Real.sqrt (∑ i : Fin n, deriv (φ n) (q.2.2 i) ^ 2)
        (∫ q, min 2 ((phiDerivNorm q / Real.sqrt (n : ℝ)) *
            (‖h_μ q‖ * ‖h₀ q - h_μ q‖)) ∂Q) +
          2 * B n * psiSupNorm ρ / (σ n * Real.sqrt (n : ℝ)) +
          2 / Real.sqrt (n : ℝ) <
        ∫ q, |trV_0 q - trV_μ q| / (n : ℝ) ∂Q := by
  intro p ρ μ σ s φ B F_tilde hHat
  refine ⟨by norm_num, by norm_num, tendsto_p_div_n_one_fourth, ?_, ?_, fun n hn ↦ ?_,
    asLoss_huberLoss, fun n hn ↦ ?_, inferInstance, fun n ↦ ?_, ?_⟩
  · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp tendsto_natCast_atTop_atTop
  · refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 15 / 32)).comp
      tendsto_natCast_atTop_atTop).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    dsimp [σ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr hn)]; congr 1; norm_num
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨Real.rpow_pos_of_pos hn_pos _, ?_⟩
    dsimp [μ, σ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    exact le_of_eq (congrArg (fun r ↦ (n : ℝ) ^ r) (by norm_num))
  · have hs_pos : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    exact ⟨contDiff_scaledGaussianPotential (s n),
      fun x ↦ abs_deriv_deriv_scaledGaussianPotential_le hs_pos x,
      isProbabilityMeasure_logDensityMeasure_scaledGaussianPotential hs_pos⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hm0 : hHat 0 = fun _ ↦ 0 := by ext q i; exact Fin.elim0 i
      refine ⟨hm0 ▸ measurable_const, fun G ε' h _ ↦ by simp [mEstimatorObj_def]⟩
    · exact ⟨measurable_minNormMEstimator hn (convexOn_scalarHuberLoss zero_le_one)
        (differentiable_scalarHuberLoss zero_le_one) strictMinZero_huberLoss
        lipschitzWith_deriv_scalarHuberLoss_one abs_deriv_scalarHuberLoss_one_le_one,
        fun G ε' ↦ isMinOn_minNormMEstimator hn (convexOn_scalarHuberLoss zero_le_one)
          (differentiable_scalarHuberLoss zero_le_one) strictMinZero_huberLoss G ε'⟩
  have hrhs_tend : Tendsto (fun n : ℕ ↦ (400 * Real.sqrt 2 * (n : ℝ) ^ (-(3 / 16 : ℝ)) +
      3178 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * (n : ℝ) ^ (-(7 / 32 : ℝ)) +
      2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) / (n : ℝ) ^ (-(1 / 16 : ℝ))) atTop (𝓝 0) := by
    have ht (r c : ℝ) (hr : 0 < r) : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-r)) atTop (𝓝 0) :=
      by simpa using ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul c
    have hsum : Tendsto (fun n : ℕ ↦ 400 * Real.sqrt 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) +
        3178 * (n : ℝ) ^ (-(3 / 16 : ℝ)) + 2 * (n : ℝ) ^ (-(5 / 32 : ℝ)) +
        2 * (n : ℝ) ^ (-(7 / 16 : ℝ))) atTop (𝓝 0) := by
      simpa using (((ht (1 / 8) (400 * Real.sqrt 2) (by norm_num)).add
        (ht (3 / 16) 3178 (by norm_num))).add (ht (5 / 32) 2 (by norm_num))).add
        (ht (7 / 16) 2 (by norm_num))
    refine hsum.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    dsimp only; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv (a c : ℝ) (hc : a - (-(1 / 16)) = c) :
        (n : ℝ) ^ a / (n : ℝ) ^ (-(1 / 16 : ℝ)) = (n : ℝ) ^ c := by rw [← Real.rpow_sub hn_pos, hc]
    rw [add_div, add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc,
      hdiv (-(3 / 16)) (-(1 / 8)) (by norm_num), hdiv (-(1 / 4)) (-(3 / 16)) (by norm_num),
      hdiv (-(7 / 32)) (-(5 / 32)) (by norm_num), hdiv (-(1 / 2)) (-(7 / 16)) (by norm_num)]
  have hprob_ev := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop).const_mul 1589).eventually
    (Iic_mem_nhds (by norm_num : 1589 * (0 : ℝ) < 1 / 2))
  have hrhs_ev := hrhs_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  filter_upwards [eventually_ge_atTop 16, hprob_ev, hrhs_ev] with n hn hprob_le hrhs_lt
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos hn_pos _
  have hs_pos : 0 < s n := Real.rpow_pos_of_pos hn_pos _
  have hinst_prob := isProbabilityMeasure_logDensityMeasure_scaledGaussianPotential hs_pos
  intro Q ε h₀ h_μ trV_0 trV_μ phiDerivNorm
  let P₀ := (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  let T : Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ) →
      Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun gu ↦ (gu.1, ((0 : Fin n → ℝ), fun i ↦ s n * gu.2 i))
  have hmp : MeasurePreserving T P₀ Q := measurePreserving_jointReduction n (p n) hs_pos
  have hε_meas : Measurable ε := (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
    (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd)).add (measurable_const.mul
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  have hh0_meas : Measurable (hHat n) := measurable_minNormMEstimator hn1
    (convexOn_scalarHuberLoss zero_le_one) (differentiable_scalarHuberLoss zero_le_one)
    strictMinZero_huberLoss lipschitzWith_deriv_scalarHuberLoss_one
    abs_deriv_scalarHuberLoss_one_le_one
  have hh0_opt : ∀ G ε', IsMinOn (mEstimatorObj ρ G ε') Set.univ (hHat n (G, ε')) := fun G ε' ↦
    isMinOn_minNormMEstimator hn1 (convexOn_scalarHuberLoss zero_le_one)
      (differentiable_scalarHuberLoss zero_le_one) strictMinZero_huberLoss G ε'
  have hhμ_meas := measurable_ridgeMEstimator (p := p n) (ρ := ρ) hn1 asLoss_huberLoss hμ_pos
  have hlhs_meas : Measurable (fun q ↦ |trV_0 q - trV_μ q| / (n : ℝ)) :=
    (continuous_abs.measurable.comp (((measurable_unregJacobianTrace asLoss_huberLoss hh0_meas
      hh0_opt).comp (measurable_fst.prodMk hε_meas)).sub ((measurable_ridgeJacobianTrace
        asLoss_huberLoss hμ_pos).comp (measurable_fst.prodMk hε_meas)))).div_const _
  have hmin_meas : Measurable (fun q ↦
      min (2 : ℝ) ((phiDerivNorm q / Real.sqrt (n : ℝ)) * (‖h_μ q‖ * ‖h₀ q - h_μ q‖))) :=
    measurable_const.min ((((Finset.measurable_sum Finset.univ fun i _ ↦
      ((contDiff_scaledGaussianPotential (s n)).differentiable_deriv_two.continuous.pow
        2).measurable.comp ((measurable_pi_apply i).comp
          (measurable_snd.comp measurable_snd))).sqrt).div_const _).mul
      ((hhμ_meas.comp (measurable_fst.prodMk hε_meas)).norm.mul ((hh0_meas.comp
        (measurable_fst.prodMk hε_meas)).sub (hhμ_meas.comp (measurable_fst.prodMk hε_meas))).norm))
  have hlhs_int : Integrable (fun gu ↦ |trV_0 (T gu) - trV_μ (T gu)| / (n : ℝ)) P₀ :=
    Integrable.of_bound (hlhs_meas.comp hmp.measurable).aestronglyMeasurable 2
      (ae_of_all _ fun gu ↦ by
        have h1 := abs_unregJacobianTrace_le asLoss_huberLoss hh0_opt (T gu).1 (ε (T gu))
        have h2 := abs_ridgeJacobianTrace_le asLoss_huberLoss hμ_pos (T gu).1 (ε (T gu))
        rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hn_pos.le), div_le_iff₀ hn_pos]
        exact (abs_sub _ _).trans (by linarith))
  have hmin_int : Integrable (fun gu ↦ min (2 : ℝ) ((phiDerivNorm (T gu) / Real.sqrt (n : ℝ)) *
      (‖h_μ (T gu)‖ * ‖h₀ (T gu) - h_μ (T gu)‖))) P₀ :=
    Integrable.of_bound (hmin_meas.comp hmp.measurable).aestronglyMeasurable 2
      (ae_of_all _ fun gu ↦ by
        rw [Real.norm_of_nonneg (le_min (by norm_num) (by positivity))]; exact min_le_left _ _)
  have hε_T : ∀ gu, ε (T gu) = (σ n * s n) • WithLp.toLp 2 gu.2 := fun gu ↦ by
    ext i; simp [ε, T, mul_assoc]
  let Bad := vanishingBad n hn; let Good := Badᶜ
  obtain ⟨hm_Bad, hBad_prob⟩ := vanishing_bad_prob_le hn
  have hm_Good : MeasurableSet Good := hm_Bad.compl
  have hGood_prob : 1 / 2 ≤ P₀.real Good := by
    have hc := measureReal_compl hm_Bad (μ := P₀); rw [probReal_univ] at hc
    linarith [hBad_prob.trans hprob_le]
  have hGood_prop : ∀ gu ∈ Good, (1 / 50 : ℝ) * μ n ≤ |trV_0 (T gu) - trV_μ (T gu)| / (n : ℝ) ∧
      (phiDerivNorm (T gu) / Real.sqrt (n : ℝ)) * (‖h_μ (T gu)‖ * ‖h₀ (T gu) - h_μ (T gu)‖) ≤
        400 * Real.sqrt 2 * (n : ℝ) ^ (-(3 / 16 : ℝ)) := fun gu hgu ↦ by
    simpa only [h₀, h_μ, trV_0, trV_μ, phiDerivNorm, hε_T gu, T, ρ] using
      vanishing_good_pointwise_bounds hn hgu
  have hLHS_int : (1 / 100 : ℝ) * μ n ≤ ∫ q, |trV_0 q - trV_μ q| / (n : ℝ) ∂Q := by
    rw [← hmp.map_eq, integral_map hmp.aemeasurable hlhs_meas.aestronglyMeasurable]
    let c_lo : ℝ := (1 / 50 : ℝ) * μ n
    calc (1 / 100 : ℝ) * μ n = c_lo * (1 / 2) := by dsimp [c_lo]; ring
      _ ≤ c_lo * P₀.real Good := mul_le_mul_of_nonneg_left hGood_prob (by dsimp [c_lo]; positivity)
      _ = ∫ gu, Good.indicator (fun _ ↦ c_lo) gu ∂P₀ := by
          rw [integral_indicator hm_Good, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ gu, |trV_0 (T gu) - trV_μ (T gu)| / (n : ℝ) ∂P₀ :=
          integral_mono ((integrable_const c_lo).indicator hm_Good) hlhs_int fun gu ↦ by
            by_cases hgu : gu ∈ Good
            · rw [Set.indicator_of_mem hgu]; exact (hGood_prop gu hgu).1
            · rw [Set.indicator_of_notMem hgu]; exact div_nonneg (abs_nonneg _) hn_pos.le
  have hTerm1_int : ∫ q, min 2 ((phiDerivNorm q / Real.sqrt (n : ℝ)) *
        (‖h_μ q‖ * ‖h₀ q - h_μ q‖)) ∂Q ≤
      400 * Real.sqrt 2 * (n : ℝ) ^ (-(3 / 16 : ℝ)) + 3178 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← hmp.map_eq, integral_map hmp.aemeasurable hmin_meas.aestronglyMeasurable]
    let c_hi : ℝ := 400 * Real.sqrt 2 * (n : ℝ) ^ (-(3 / 16 : ℝ))
    have hG_int := (integrable_const (μ := P₀) c_hi).indicator hm_Good
    have hB_int := (integrable_const (μ := P₀) (2 : ℝ)).indicator hm_Bad
    calc ∫ gu, min (2 : ℝ) ((phiDerivNorm (T gu) / Real.sqrt (n : ℝ)) *
            (‖h_μ (T gu)‖ * ‖h₀ (T gu) - h_μ (T gu)‖)) ∂P₀
        ≤ ∫ gu, (Good.indicator (fun _ ↦ c_hi) gu + Bad.indicator (fun _ ↦ (2 : ℝ)) gu) ∂P₀ :=
          integral_mono hmin_int (hG_int.add hB_int) fun gu ↦ by
            by_cases hgu : gu ∈ Good
            · rw [Set.indicator_of_mem hgu, Set.indicator_of_notMem hgu, add_zero]
              exact (min_le_right _ _).trans (hGood_prop gu hgu).2
            · rw [Set.indicator_of_notMem hgu, Set.indicator_of_mem (by simpa [Good] using hgu),
                zero_add]; exact min_le_left _ _
      _ = c_hi * P₀.real Good + 2 * P₀.real Bad := by
          rw [integral_add hG_int hB_int, integral_indicator hm_Good, setIntegral_const,
            smul_eq_mul, integral_indicator hm_Bad, setIntegral_const, smul_eq_mul]
          dsimp only [Bad]
          ring
      _ ≤ c_hi + 3178 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
          have hc_hi_nn : 0 ≤ c_hi := by dsimp only [c_hi]; positivity
          linarith [mul_le_of_le_one_right hc_hi_nn (measureReal_le_one : P₀.real Good ≤ 1)]
  have hTerm2_eq : 2 * B n * psiSupNorm ρ / (σ n * Real.sqrt (n : ℝ)) =
      2 * (n : ℝ) ^ (-(7 / 32 : ℝ)) := by
    rw [psiSupNorm_huberLoss, mul_one, (show B n = (n : ℝ) ^ (1 / 4 : ℝ) by
        dsimp [B, s]; rw [← Real.rpow_mul hn_pos.le]; congr 1; norm_num),
      (show σ n * Real.sqrt (n : ℝ) = (n : ℝ) ^ (15 / 32 : ℝ) by
        dsimp [σ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; congr 1; norm_num),
      mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; norm_num
  have hTerm3_eq : 2 / Real.sqrt (n : ℝ) = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
  have hrhs_bound : (400 * Real.sqrt 2 * (n : ℝ) ^ (-(3 / 16 : ℝ)) +
    3178 * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
      2 * (n : ℝ) ^ (-(7 / 32 : ℝ)) + 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) < (1 / 100 : ℝ) * μ n :=
    (div_lt_iff₀ hμ_pos).mp hrhs_lt
  linarith

/-- **Unconditional refutation of literal `\eqref{concl_vanishing_noise}`
(`main.tex:1619-1644`)**: under standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`), the literal inequality omitting `Real.sqrt` on
`‖h_μ‖ * ‖h₀ - h_μ‖` and replacing `Real.sqrt B` with `B` is false under the hypotheses of
Lemma `lemma_vanishing` (`lemma_vanishing_moment_bound`). -/
theorem refute_literal_concl_vanishing_noise :
    ¬ (∀ (n p : ℕ) (_hn : 0 < n) (ρ : ℝ → ℝ) (_hρ : AsLoss ρ)
        (μ σ : ℝ) (_hμ : 0 < μ) (_hσ_lb : Real.sqrt μ ≤ σ)
        (φ : ℝ → ℝ) (B : ℝ) (_hφ : ContDiff ℝ 2 φ)
        (_hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
        [IsProbabilityMeasure (logDensityMeasure φ)]
        (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde]
        (hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin p))
        (_hmeas : Measurable hHat)
        (_hopt : ∀ G ε', IsMinOn (mEstimatorObj ρ G ε') Set.univ (hHat (G, ε'))),
        let Q := (TauCeti.Probability.stdGaussianMatrix n p).prod
          ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ))
        let ε := fun q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
          WithLp.toLp 2 (fun i : Fin n ↦ q.2.1 i + σ * q.2.2 i)
        let h₀ := fun q ↦ hHat (q.1, ε q)
        let h_μ := fun q ↦ ridgeMEstimator ρ μ q.1 (ε q)
        let trV_0 := fun q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat (q.1, ε')))) (ε q)
        let trV_μ := fun q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 ε'))) (ε q)
        let phiDerivNorm := fun q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
          Real.sqrt (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2)
        ∫ q, |trV_0 q - trV_μ q| / (n : ℝ) ∂Q ≤
          (∫ q, min 2 ((phiDerivNorm q / Real.sqrt (n : ℝ)) *
              (‖h_μ q‖ * ‖h₀ q - h_μ q‖)) ∂Q) +
            2 * B * psiSupNorm ρ / (σ * Real.sqrt (n : ℝ)) +
            2 / Real.sqrt (n : ℝ)) := by
  intro hall
  obtain ⟨_, _, _, _, _, hμσ, hρ, hφB, hF, hh, hev⟩ := vanishing_concl_counterexample_eventually
  obtain ⟨n, hn1, hlt⟩ := ((eventually_ge_atTop 1).and hev).exists
  let _ := (hφB n hn1).2.2
  exact not_le_of_gt hlt (hall n (n / 4) hn1 (scalarHuberLoss 1) hρ ((n : ℝ) ^ (-(1 / 16 : ℝ)))
    ((n : ℝ) ^ (-(1 / 32 : ℝ))) (hμσ n hn1).1 (hμσ n hn1).2
    (scaledGaussianPotential ((n : ℝ) ^ (-(1 / 8 : ℝ)))) (((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ (-2 : ℝ))
    (hφB n hn1).1 (hφB n hn1).2.1 (Measure.dirac 0)
    (fun q ↦ minNormMEstimator (scalarHuberLoss 1) q.1 q.2) (hh n).1 (hh n).2)

end Counterexample

end Papers.arxiv_2312_13257

end
