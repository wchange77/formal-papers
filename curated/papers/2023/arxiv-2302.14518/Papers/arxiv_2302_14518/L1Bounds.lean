module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Issa, Amedeo Roberto Esposito,
   Michael Gastpar, "Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal
   Leakage", arXiv:2302.14518 (v1), https://arxiv.org/abs/2302.14518. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14518.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# $L_1$-Boundedness Leakage Bounds for Laplace and Gaussian Noise

This module formalizes Section 5 (Boundedness in $L_1$-Norm), Appendix E, and Appendix F of Issa,
Esposito, and Gastpar, *Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal
Leakage*:

* Properties of the canonical one-dimensional Laplace density `TauCeti.Probability.laplacePDFReal`
  ($\mathrm{Lap}(\mu, b)$ with $b = 1/\lambda$), its normalization, symmetry/unimodality at
  $\mu = 0$, variance $2 b^2$ (so $b = \sigma / \sqrt{2}$ has variance $\sigma^2$), and product
  density formula in terms of $\|\cdot\|_1$.
* Coordinatewise truncation and the exact $L_1$-distance infimum to $\mathcal{B}_1^d(0, R)$ in the
  positive octant (`iInf_lpNorm_one_sub_eq`, Lemma 12).
* The dimensional recurrence and closed-form sum for the Laplace outer-ball leakage integral
  $h(d, 1, f_t, r)$ (`ballLeakageIntegral_laplace_eq_div_sqrt_two`), the single-step bound identity
  (`l1LaplaceStepTerm_eq`, Theorem 8), and its finite asymptotic limit as $d \to \infty$
  (`tendsto_l1LaplaceBound_atTop`).
* The Euclidean projection lower bound on the positive-octant face of $\mathcal{B}_1^d(0, R)$, the
  standard simplex slice volume $s^m / m!$, and the semi-closed-form Gaussian $L_1$ step bound
  (`l1GaussianStepTerm_le`, Theorem 9).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_14518

/-! ### 1. One-Dimensional Laplace Density and Product Representation -/

theorem laplacePDFReal_neg (b x : ℝ) :
    TauCeti.Probability.laplacePDFReal 0 b (-x) = TauCeti.Probability.laplacePDFReal 0 b x := by
  by_cases hb : 0 < b
  · simp [TauCeti.Probability.laplacePDFReal_of_pos hb]
  · push Not at hb
    simp [TauCeti.Probability.laplacePDFReal_of_nonpos hb]

/-- Centered Laplace density `TauCeti.Probability.laplacePDFReal 0 b` is even and antitone on
$[0, \infty)$. -/
theorem isSymmetricNonincreasing1D_laplacePDFReal {b : ℝ} (hb : 0 < b) :
    IsSymmetricNonincreasing1D (TauCeti.Probability.laplacePDFReal 0 b) := by
  refine ⟨fun x => laplacePDFReal_neg b x, fun x hx y hy hxy => ?_⟩
  rw [Set.mem_Ici] at hx hy
  simp only [TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero, abs_of_nonneg hx,
    abs_of_nonneg hy]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact div_le_div_of_nonneg_right (neg_le_neg hxy) hb.le

private lemma integral_Ioi_pow_mul_exp_neg_div {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x / b) = b ^ (k + 1) * (Nat.factorial k : ℝ) := by
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k : ℝ)) (b := b⁻¹)
    zero_lt_one (by exact_mod_cast (Nat.cast_nonneg k).trans_lt' (by norm_num)) (inv_pos.mpr hb)
  have hcongr : ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x / b) =
      ∫ x in Ioi (0 : ℝ), x ^ (k : ℝ) * Real.exp (-b⁻¹ * x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Real.rpow_natCast, Real.rpow_one]; congr 2; ring
  rw [hcongr, hgam, div_one, div_one, div_one, mul_one, Real.Gamma_nat_eq_factorial,
    Real.inv_rpow hb.le, Real.rpow_neg hb.le, inv_inv]
  norm_cast

private lemma integrableOn_Ioi_pow_mul_exp_neg_div {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-x / b)) (Ioi 0) volume := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [integral_Ioi_pow_mul_exp_neg_div hb k] at h0
  exact (by positivity : (0 : ℝ) < b ^ (k + 1) * (Nat.factorial k : ℝ)).ne' h0

private lemma integral_Ioi_exp_neg_sub_div {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∫ x in Ioi a, (2 * b)⁻¹ * Real.exp (-(x - a) / b) = 1 / 2 := by
  have h_eq : ∫ x in Ioi a, (2 * b)⁻¹ * Real.exp (-(x - a) / b) =
      ∫ x in Ioi a, TauCeti.Probability.laplacePDFReal a b x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [TauCeti.Probability.laplacePDFReal_of_pos hb,
      abs_of_pos (sub_pos.mpr (Set.mem_Ioi.mp hx))]
  rw [h_eq, TauCeti.Probability.integral_laplacePDFReal_Ioi hb le_rfl]
  simp

private lemma integrableOn_Ioi_exp_neg_sub_div {b : ℝ} (hb : 0 < b) (a : ℝ) :
    IntegrableOn (fun x : ℝ => (2 * b)⁻¹ * Real.exp (-(x - a) / b)) (Ioi a) volume := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [integral_Ioi_exp_neg_sub_div hb a] at h0
  norm_num at h0

/-- `productDensity 1 (TauCeti.Probability.laplacePDFReal μ b)` is a normalized probability density
on `Fin 1 → ℝ`. -/
theorem isNormalizedDensity_laplacePDFReal (μ : ℝ) {b : ℝ} (hb : 0 < b) :
    IsNormalizedDensity (productDensity 1 (TauCeti.Probability.laplacePDFReal μ b)) := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : productDensity 1 (TauCeti.Probability.laplacePDFReal μ b) =
        fun x => ∏ i : Fin 1, TauCeti.Probability.laplacePDFReal μ b (x i) := by
      ext x; rw [productDensity_def]
    rw [heq]
    exact Finset.measurable_fun_prod _ fun i _ =>
      (TauCeti.Probability.measurable_laplacePDFReal μ b).comp (measurable_pi_apply i)
  · intro x
    rw [productDensity_def, Fin.prod_univ_one]
    exact TauCeti.Probability.laplacePDFReal_nonneg μ b (x 0)
  · let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hemp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
    have heq : (fun x : Fin 1 → ℝ => productDensity 1 (TauCeti.Probability.laplacePDFReal μ b) x) =
        fun x => TauCeti.Probability.laplacePDFReal μ b (e x) := by ext x; simp [e]
    rw [heq, hemp.integral_comp e.measurableEmbedding (TauCeti.Probability.laplacePDFReal μ b),
      TauCeti.Probability.integral_laplacePDFReal hb μ]

/-- The variance of `TauCeti.Probability.laplacePDFReal μ b` is `2 * b ^ 2` (`main.tex:523`). -/
theorem laplacePDFReal_variance (μ : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, (x - μ) ^ 2 * TauCeti.Probability.laplacePDFReal μ b x = 2 * b ^ 2 := by
  have h_mom := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb μ 2
  rw [TauCeti.Probability.integral_laplaceMeasure_eq] at h_mom
  have h_congr :
      (∫ x : ℝ, (x - μ) ^ 2 * TauCeti.Probability.laplacePDFReal μ b x) =
        ∫ x : ℝ, TauCeti.Probability.laplacePDFReal μ b x • |x - μ| ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul, sq_abs, mul_comm]
  rw [h_congr, h_mom]
  norm_num

/-- Setting scale $b = \sigma / \sqrt{2}$ gives variance $\sigma^2$ (`main.tex:526`). -/
theorem laplacePDFReal_variance_div_sqrt_two (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, (x - μ) ^ 2 * TauCeti.Probability.laplacePDFReal μ (σ / Real.sqrt 2) x = σ ^ 2 := by
  rw [laplacePDFReal_variance μ (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)),
    div_pow, Real.sq_sqrt zero_le_two]; ring

/-- Product Laplace density in terms of the $L_1$-norm. -/
theorem productDensity_laplacePDFReal (d : ℕ) {b : ℝ} (hb : 0 < b) (w : Fin d → ℝ) :
    productDensity d (TauCeti.Probability.laplacePDFReal 0 b) w =
      (2 * b)⁻¹ ^ d * Real.exp (-lpNorm d 1 w / b) := by
  simp only [productDensity_def, TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    lpNorm_one, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Value of the product Laplace density with scale $b = \sigma / \sqrt{2}$ at $0$. -/
theorem productDensity_laplacePDFReal_div_sqrt_two_zero (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    productDensity d (TauCeti.Probability.laplacePDFReal 0 (σ / Real.sqrt 2)) 0 =
      ((σ * Real.sqrt 2) ^ d)⁻¹ := by
  have hb : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  rw [productDensity_laplacePDFReal d hb, lpNorm_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    ← inv_pow]
  congr 2
  have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
  calc
    2 * (σ / Real.sqrt 2) = Real.sqrt 2 * Real.sqrt 2 * (σ / Real.sqrt 2) := by rw [← h2]
    _ = σ * Real.sqrt 2 := by field_simp [ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)]

/-! ### 2. $L_1$-Ball Projection and Lemma 12 -/

/-- Coordinatewise truncation $x'_i = \min(x_i, w_i)$ for $w \in A_d$ stays inside
$\mathcal{B}_1^d(0, R)$ and does not increase $\|w - x\|_1$ (`main.tex:800-803`). -/
theorem l1_truncation_mem_and_le {d : ℕ} {R : ℝ} {w x : Fin d → ℝ}
    (hw : w ∈ positiveOctant d) (hx : x ∈ lpBall d 1 0 R) :
    let x' : Fin d → ℝ := fun i => min (x i) (w i)
    x' ∈ lpBall d 1 0 R ∧ (∀ i, x' i ≤ w i) ∧ lpNorm d 1 (w - x') ≤ lpNorm d 1 (w - x) ∧
      ((∃ j, w j < x j) → lpNorm d 1 x' < lpNorm d 1 x) := by
  intro x'
  have habs_le : ∀ i, |x' i| ≤ |x i| := by
    intro i; dsimp [x']
    rcases le_total (x i) (w i) with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge, abs_of_nonneg (hw i)]; exact hge.trans (le_abs_self (x i))
  have hx'_mem : x' ∈ lpBall d 1 0 R := by
    rw [mem_lpBall_iff, sub_zero, lpNorm_one] at hx ⊢
    exact (Finset.sum_le_sum fun i _ => habs_le i).trans hx
  have hsub_le : lpNorm d 1 (w - x') ≤ lpNorm d 1 (w - x) := by
    simp only [lpNorm_one, Pi.sub_apply]
    refine Finset.sum_le_sum fun i _ => ?_; dsimp [x']
    rcases le_total (x i) (w i) with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge, sub_self, abs_zero]; exact abs_nonneg _
  refine ⟨hx'_mem, fun i => min_le_right _ _, hsub_le, ?_⟩
  rintro ⟨j, hj⟩
  simp only [lpNorm_one]
  refine Finset.sum_lt_sum (fun i _ => habs_le i) ⟨j, Finset.mem_univ j, ?_⟩
  dsimp [x']; rw [min_eq_right hj.le, abs_of_nonneg (hw j)]; exact hj.trans_le (le_abs_self (x j))

private lemma exists_l1_proj_dist {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {w : Fin d → ℝ}
    (hw : w ∈ (lpBall d 1 0 R)ᶜ ∩ positiveOctant d) :
    ∃ xstar ∈ lpBall d 1 0 R, lpNorm d 1 (w - xstar) = (∑ i, w i) - R := by
  obtain ⟨hw_out, hw_pos⟩ := hw
  rw [mem_compl_iff, mem_lpBall_iff, sub_zero, lpNorm_one, not_le] at hw_out
  rw [Finset.sum_congr rfl fun i _ => abs_of_nonneg (hw_pos i)] at hw_out
  set S : ℝ := ∑ i, w i
  have hS_pos : 0 < S := hR.trans_lt hw_out
  let xstar : Fin d → ℝ := fun i => (R / S) * w i
  have hxstar_mem : xstar ∈ lpBall d 1 0 R := by
    rw [mem_lpBall_iff, sub_zero, lpNorm_one]
    have habs : ∀ i, |xstar i| = (R / S) * w i := fun i =>
      abs_of_nonneg (mul_nonneg (div_nonneg hR hS_pos.le) (hw_pos i))
    simp_rw [habs, ← Finset.mul_sum]; change (R / S) * S ≤ R; rw [div_mul_cancel₀ R hS_pos.ne']
  have hdist : lpNorm d 1 (w - xstar) = S - R := by
    rw [lpNorm_one]
    have habs : ∀ i, |(w - xstar) i| = w i - xstar i := fun i => by
      rw [Pi.sub_apply, abs_of_nonneg]; dsimp [xstar]
      nlinarith [hw_pos i, (div_le_one hS_pos).mpr hw_out.le]
    simp_rw [habs, Finset.sum_sub_distrib]
    have hsum_x : ∑ i, xstar i = R := by
      simp_rw [xstar, ← Finset.mul_sum]; change (R / S) * S = R; rw [div_mul_cancel₀ R hS_pos.ne']
    rw [hsum_x]
  exact ⟨xstar, hxstar_mem, hdist⟩

/-- **Lemma 12 (`main.tex:790-811`)**:
For $R \ge 0$ and $w \in \overline{\mathcal{B}_1^d}(0, R) \cap A_d$,
$\inf_{x \in \mathcal{B}_1^d(0, R)} \|w - x\|_1 = \sum_{i=1}^d w_i - R$. -/
theorem iInf_lpNorm_one_sub_eq {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {w : Fin d → ℝ}
    (hw : w ∈ (lpBall d 1 0 R)ᶜ ∩ positiveOctant d) :
    (⨅ x : lpBall d 1 0 R, lpNorm d 1 (w - x.1)) = (∑ i, w i) - R := by
  have : Nonempty (lpBall d 1 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
  have hbdd : BddBelow (Set.range fun x : lpBall d 1 0 R => lpNorm d 1 (w - x.1)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact lpNorm_nonneg d 1 _⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨xstar, hxstar_mem, hdist⟩ := exists_l1_proj_dist hR hw
    rw [← hdist]; exact ciInf_le hbdd ⟨xstar, hxstar_mem⟩
  · refine le_ciInf fun x => ?_
    have hx_norm : ∑ i, |x.1 i| ≤ R := by
      have hx := x.2; rwa [mem_lpBall_iff, sub_zero, lpNorm_one] at hx
    rw [lpNorm_one]
    have htri : ∑ i, w i ≤ ∑ i, |x.1 i| + ∑ i, |(w - x.1) i| := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_; rw [Pi.sub_apply]
      calc w i ≤ |w i| := le_abs_self (w i)
        _ = |x.1 i + (w i - x.1 i)| := by ring_nf
        _ ≤ |x.1 i| + |w i - x.1 i| := abs_add_le _ _
    linarith

/-- Pointwise evaluation of $\sup_{x \in \mathcal{B}_1^d(0, R)} f(w - x)$ for product Laplace
density in the positive octant outside $\mathcal{B}_1^d(0, R)$. -/
theorem ballSup_laplace_eq {d : ℕ} {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) {w : Fin d → ℝ}
    (hw : w ∈ (lpBall d 1 0 R)ᶜ ∩ positiveOctant d) :
    (⨆ x : lpBall d 1 0 R, productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1)) =
      (2 * b)⁻¹ ^ d * Real.exp (-((∑ i, w i) - R) / b) := by
  have : Nonempty (lpBall d 1 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
  have hbdd : BddAbove (Set.range fun x : lpBall d 1 0 R =>
      productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1)) := by
    refine ⟨(2 * b)⁻¹ ^ d, ?_⟩
    rintro _ ⟨x, rfl⟩; dsimp only; rw [productDensity_laplacePDFReal d hb]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (lpNorm_nonneg d 1 _)) hb.le
  have hinf := iInf_lpNorm_one_sub_eq hR hw
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x => ?_
    rw [productDensity_laplacePDFReal d hb]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) hb.le
    rw [← hinf]
    exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact lpNorm_nonneg d 1 _⟩ x
  · obtain ⟨xstar, hxstar_mem, hdist⟩ := exists_l1_proj_dist hR hw
    have hval : productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - xstar) =
        (2 * b)⁻¹ ^ d * Real.exp (-((∑ i, w i) - R) / b) := by
      rw [productDensity_laplacePDFReal d hb, hdist]
    rw [← hval]; exact le_ciSup hbdd ⟨xstar, hxstar_mem⟩

/-! ### 3. Simplex Slice Volume, Laplace Recurrence, and Theorem 8 -/

private def signFlip {d : ℕ} (s : Fin d → Bool) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if s i then w i else -w i

private lemma signFlip_involutive {d : ℕ} (s : Fin d → Bool) :
    Function.Involutive (signFlip s) := fun w => by ext i; dsimp [signFlip]; cases s i <;> simp

private lemma measurable_signFlip {d : ℕ} (s : Fin d → Bool) : Measurable (signFlip s) := by
  refine Measurable.of_eval fun i => ?_; dsimp [signFlip]; cases s i
  · exact (measurable_pi_apply i).neg
  · exact measurable_pi_apply i

private lemma measurePreserving_signFlip {d : ℕ} (s : Fin d → Bool) :
    MeasurePreserving (signFlip s) volume volume := by
  let fi : Fin d → ℝ → ℝ := fun i t => if s i then t else -t
  change MeasurePreserving (fun (a : Fin d → ℝ) (i : Fin d) => fi i (a i)) volume volume
  refine volume_preserving_pi fun i => ?_; dsimp [fi]; cases s i
  · exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · exact MeasurePreserving.id (volume : Measure ℝ)

private lemma measurableEmbedding_signFlip {d : ℕ} (s : Fin d → Bool) :
    MeasurableEmbedding (signFlip s) where
  injective := (signFlip_involutive s).injective
  measurable := measurable_signFlip s
  measurableSet_image' U hU := by
    have himg : signFlip s '' U = signFlip s ⁻¹' U := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ => by rw [mem_preimage, ← hyx, signFlip_involutive]; exact hy,
        fun hx => ⟨signFlip s x, hx, signFlip_involutive s x⟩⟩
    rw [himg]; exact hU.preimage (measurable_signFlip s)

private lemma signFlip_mem_lpBall_iff {d : ℕ} {p : ℝ≥0∞} {r : ℝ} (s : Fin d → Bool)
    (x : Fin d → ℝ) : signFlip s x ∈ lpBall d p 0 r ↔ x ∈ lpBall d p 0 r := by
  simp only [mem_lpBall_iff, sub_zero]
  have h := lpNorm_sign_invariant d p s x
  change lpNorm d p (fun i => if s i then x i else -x i) ≤ r ↔ lpNorm d p x ≤ r; rw [h]

private lemma signFlip_ballSup {d : ℕ} {p : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ} {r : ℝ}
    (hf : IsCoordSignInvariant f) (s : Fin d → Bool) (w : Fin d → ℝ) :
    (⨆ x : lpBall d p 0 r, f (signFlip s w - x.1)) =
      ⨆ x : lpBall d p 0 r, f (w - x.1) := by
  let e : lpBall d p 0 r ≃ lpBall d p 0 r :=
    { toFun := fun x => ⟨signFlip s x.1, (signFlip_mem_lpBall_iff s x.1).mpr x.2⟩
      invFun := fun x => ⟨signFlip s x.1, (signFlip_mem_lpBall_iff s x.1).mpr x.2⟩
      left_inv := fun x => Subtype.ext (signFlip_involutive s x.1)
      right_inv := fun x => Subtype.ext (signFlip_involutive s x.1) }
  refine Equiv.iSup_congr e fun x => ?_; dsimp [e]
  have hsub : signFlip s (w - signFlip s x.1) = signFlip s w - x.1 := by
    ext i; dsimp [signFlip]; cases s i <;> simp [sub_eq_add_neg, add_comm]
  rw [← hsub]; exact (hf s (w - signFlip s x.1)).symm

private lemma volume_nullHyperplanes_eq_zero (d : ℕ) :
    volume (⋃ i : Fin d, {w : Fin d → ℝ | w i = 0}) = 0 := by
  rw [measure_iUnion_null_iff]
  intro i
  have hpre : {w : Fin d → ℝ | w i = 0} =
      Set.pi Set.univ (fun j : Fin d => if j = i then ({0} : Set ℝ) else Set.univ) := by
    ext w
    simp only [mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun hw j => ?_, fun h => by simpa using h i⟩
    split_ifs with hj
    · subst hj; exact hw
    · trivial
  have hpi_eq : (volume : Measure (Fin d → ℝ)) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi.symm
  rw [hpre, hpi_eq, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma iUnion_strictPos_octants_eq (d : ℕ) (S : Set (Fin d → ℝ)) :
    (⋃ b : Fin d → Bool, S ∩ signFlip b ⁻¹' {w : Fin d → ℝ | ∀ i, 0 < w i}) =
      S \ (⋃ i : Fin d, {w : Fin d → ℝ | w i = 0}) := by
  ext w
  simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq, signFlip, mem_sdiff,
    not_exists]
  refine ⟨fun ⟨b, hw, hb⟩ => ⟨hw, fun i hwi => ?_⟩,
    fun ⟨hw, hne0⟩ => ⟨fun i => decide (0 < w i), hw, fun i => ?_⟩⟩
  · specialize hb i; cases hbi : b i <;> simp_all
  · by_cases hwi : 0 < w i
    · simp [hwi]
    · have hneg : w i < 0 := lt_of_le_of_ne (not_lt.mp hwi) (hne0 i); simp [hwi, hneg]

/-- Volume of the positive-octant $L_1$-ball $\mathcal{B}_1^m(0, s) \cap A_m$ is $s^m / m!$. -/
theorem volume_lpBall_one_inter_positiveOctant (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (volume (lpBall m 1 0 s ∩ positiveOctant m)).toReal = s ^ m / (Nat.factorial m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have huniv : lpBall 0 1 0 s ∩ positiveOctant 0 =
        Set.pi Set.univ (fun _ : Fin 0 => (Set.univ : Set ℝ)) := by
      ext w; simp [mem_lpBall_iff, hs]
    have hpi : (volume : Measure (Fin 0 → ℝ)) =
        Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) := volume_pi.symm
    rw [huniv, hpi, Measure.pi_pi]; simp
  · let strictPos : Set (Fin m → ℝ) := {w | ∀ i, 0 < w i}
    let oct : (Fin m → Bool) → Set (Fin m → ℝ) := fun b =>
      lpBall m 1 0 s ∩ signFlip b ⁻¹' strictPos
    have h_strict_meas : MeasurableSet strictPos := by
      have h : strictPos = ⋂ i : Fin m, {w : Fin m → ℝ | 0 < w i} := by ext w; simp [strictPos]
      rw [h]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    have h_oct_meas : ∀ b : Fin m → Bool, MeasurableSet (oct b) := fun b =>
      (measurableSet_lpBall m 1 0 s).inter (h_strict_meas.preimage (measurable_signFlip b))
    have h_oct_disj : Pairwise fun b₁ b₂ => Disjoint (oct b₁) (oct b₂) := by
      intro b₁ b₂ hne; rw [Set.disjoint_left]; intro w ⟨_, hw1⟩ ⟨_, hw2⟩
      obtain ⟨i, _⟩ := Function.ne_iff.mp hne
      have h1 := hw1 i; have h2 := hw2 i; dsimp [signFlip] at h1 h2
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all <;> linarith
    have h_ball_ae : (lpBall m 1 0 s \ (⋃ i : Fin m, {w : Fin m → ℝ | w i = 0}) :
        Set (Fin m → ℝ)) =ᵐ[volume] lpBall m 1 0 s :=
      sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
        (volume_nullHyperplanes_eq_zero m))
    have h_pos_ae : (lpBall m 1 0 s ∩ strictPos : Set (Fin m → ℝ)) =ᵐ[volume]
        (lpBall m 1 0 s ∩ positiveOctant m : Set (Fin m → ℝ)) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null ?_ (volume_nullHyperplanes_eq_zero m),
        measure_mono_null ?_ (volume_nullHyperplanes_eq_zero m)⟩
      · intro w ⟨⟨hw1, hw2⟩, hw3⟩; exact absurd ⟨hw1, fun i => le_of_lt (hw2 i)⟩ hw3
      · intro w ⟨⟨hw1, hw2⟩, hw3⟩
        simp only [strictPos, mem_inter_iff, mem_ofPred_eq, not_and_or, not_forall, not_lt] at hw3
        rcases hw3 with hnb | ⟨i, hwi⟩
        · exact absurd hw1 hnb
        · exact mem_iUnion.mpr ⟨i, le_antisymm hwi (hw2 i)⟩
    have h_each : ∀ b : Fin m → Bool,
        volume (oct b) = volume (lpBall m 1 0 s ∩ positiveOctant m) := by
      intro b
      have hpre : signFlip b ⁻¹' (lpBall m 1 0 s ∩ strictPos) = oct b := by
        ext w; simp only [oct, mem_inter_iff, mem_preimage, signFlip_mem_lpBall_iff]
      rw [← measure_congr h_pos_ae, ← hpre,
        (measurePreserving_signFlip b).measure_preimage
          ((measurableSet_lpBall m 1 0 s).inter h_strict_meas).nullMeasurableSet]
    have h_tot : lpBallVolume m 1 s =
        (2 : ℝ) ^ m * (volume (lpBall m 1 0 s ∩ positiveOctant m)).toReal := by
      rw [lpBallVolume_def, ← measure_congr h_ball_ae, ← iUnion_strictPos_octants_eq,
        measure_iUnion h_oct_disj h_oct_meas, tsum_fintype]
      simp_rw [h_each]
      rw [ENNReal.toReal_sum (fun _ _ =>
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
          (lpBall_volume_lt_top zero_lt_one 0 s)).ne)]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [lpBallVolume_one_eq hm hs, mul_pow] at h_tot
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    calc
      (volume (lpBall m 1 0 s ∩ positiveOctant m)).toReal =
          ((2 : ℝ) ^ m * (volume (lpBall m 1 0 s ∩ positiveOctant m)).toReal) / (2 : ℝ) ^ m := by
        field_simp
      _ = ((2 : ℝ) ^ m * s ^ m / (Nat.factorial m : ℝ)) / (2 : ℝ) ^ m := by rw [← h_tot]
      _ = s ^ m / (Nat.factorial m : ℝ) := by field_simp

/-- **Simplex slice volume (`main.tex:873`)**: for $m \in \mathbb{N}$ and $s \ge 0$,
$\mathrm{vol}(\{w \in \mathbb{R}^m : \forall i,\, 0 \le w_i \text{ and } \sum_{i=1}^m w_i \le s\})
= s^m / m!$. -/
theorem volume_simplex_le (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (volume {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ s}).toReal =
      s ^ m / (Nat.factorial m : ℝ) := by
  have heq : {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ s} =
      lpBall m 1 0 s ∩ positiveOctant m := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_lpBall_iff, sub_zero, lpNorm_one,
      mem_positiveOctant_iff]
    refine ⟨fun ⟨hpos, hsum⟩ => ⟨?_, hpos⟩, fun ⟨hnorm, hpos⟩ => ⟨hpos, ?_⟩⟩
    · rwa [Finset.sum_congr rfl fun i _ => abs_of_nonneg (hpos i)]
    · rwa [← Finset.sum_congr rfl fun i _ => abs_of_nonneg (hpos i)]
  rw [heq, volume_lpBall_one_inter_positiveOctant m hs]

private lemma integrableOn_compl_of_posOctant {d : ℕ} {p : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ} {r : ℝ}
    (hf_sym : IsCoordSignInvariant f)
    (hf_pos : IntegrableOn (fun w => ⨆ x : lpBall d p 0 r, f (w - x.1))
      ((lpBall d p 0 r)ᶜ ∩ positiveOctant d) volume) :
    IntegrableOn (fun w => ⨆ x : lpBall d p 0 r, f (w - x.1)) (lpBall d p 0 r)ᶜ volume := by
  let g : (Fin d → ℝ) → ℝ := fun w => ⨆ x : lpBall d p 0 r, f (w - x.1)
  let strictPos : Set (Fin d → ℝ) := {w | ∀ i, 0 < w i}
  let strictOct : (Fin d → Bool) → Set (Fin d → ℝ) := fun s =>
    (lpBall d p 0 r)ᶜ ∩ signFlip s ⁻¹' strictPos
  have h_pos_strict : IntegrableOn g ((lpBall d p 0 r)ᶜ ∩ strictPos) volume :=
    hf_pos.mono_set fun w ⟨hw1, hw2⟩ => ⟨hw1, fun i => le_of_lt (hw2 i)⟩
  have h_oct : ∀ s : Fin d → Bool, IntegrableOn g (strictOct s) volume := by
    intro s
    have hpre : signFlip s ⁻¹' ((lpBall d p 0 r)ᶜ ∩ strictPos) = strictOct s := by
      ext w
      simp only [strictOct, mem_inter_iff, mem_preimage, mem_compl_iff, signFlip_mem_lpBall_iff]
    have h1 : IntegrableOn (fun w => g (signFlip s w)) (strictOct s) volume := by
      rw [← hpre]
      exact ((measurePreserving_signFlip s).integrableOn_comp_preimage
        (measurableEmbedding_signFlip s)).mpr h_pos_strict
    have h2 : ∀ w, g (signFlip s w) = g w := fun w => signFlip_ballSup hf_sym s w
    simpa [h2] using h1
  have h_ae : (⋃ s : Fin d → Bool, strictOct s) =ᵐ[volume] (lpBall d p 0 r)ᶜ := by
    rw [iUnion_strictPos_octants_eq]
    exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
      (volume_nullHyperplanes_eq_zero d))
  have h_univ : (⋃ s : Fin d → Bool, strictOct s) =
      ⋃ s ∈ (Finset.univ : Finset (Fin d → Bool)), strictOct s := by simp
  rw [h_univ] at h_ae
  exact (integrableOn_finset_iUnion.mpr fun s _ => h_oct s).congr_set_ae h_ae.symm

private lemma integrableOn_and_posOctant_laplace_one {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    IntegrableOn (fun w => ⨆ x : lpBall 1 1 0 R,
      productDensity 1 (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1))
      ((lpBall 1 1 0 R)ᶜ ∩ positiveOctant 1) volume ∧
    posOctantBallLeakageIntegral 1 1
      (productDensity 1 (TauCeti.Probability.laplacePDFReal 0 b)) R = 1 / 2 := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hemp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Ioi R = (lpBall 1 1 0 R)ᶜ ∩ positiveOctant 1 := by
    ext w
    simp only [e, MeasurableEquiv.funUnique_apply, mem_preimage, mem_Ioi, mem_inter_iff,
      mem_compl_iff, mem_lpBall_iff, sub_zero, lpNorm_one, Fin.sum_univ_one,
      mem_positiveOctant_iff, Fin.forall_fin_one, not_le]
    refine ⟨fun hw => ⟨?_, ?_⟩, fun ⟨habs, h0⟩ => ?_⟩
    · rw [Fin.default_eq_zero] at hw
      rwa [abs_of_pos (hR.trans_lt hw)]
    · rw [Fin.default_eq_zero] at hw
      exact (hR.trans_lt hw).le
    · rw [Fin.default_eq_zero]
      rwa [abs_of_nonneg h0] at habs
  have hfun : ∀ w ∈ (lpBall 1 1 0 R)ᶜ ∩ positiveOctant 1,
      (⨆ x : lpBall 1 1 0 R,
        productDensity 1 (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1)) =
        (2 * b)⁻¹ * Real.exp (-(e w - R) / b) := by
    intro w hw; rw [ballSup_laplace_eq hb hR hw, pow_one, Fin.sum_univ_one]; rfl
  have hint_pre : IntegrableOn (fun w : Fin 1 → ℝ => (2 * b)⁻¹ * Real.exp (-(e w - R) / b))
      ((lpBall 1 1 0 R)ᶜ ∩ positiveOctant 1) volume := by
    rw [← hpre]
    exact (hemp.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (integrableOn_Ioi_exp_neg_sub_div hb R)
  have hmeas_set : MeasurableSet ((lpBall 1 1 0 R)ᶜ ∩ positiveOctant 1) :=
    (measurableSet_lpBall 1 1 0 R).compl.inter (measurableSet_positiveOctant 1)
  refine ⟨hint_pre.congr_fun (fun w hw => (hfun w hw).symm) hmeas_set, ?_⟩
  rw [posOctantBallLeakageIntegral_def, setIntegral_congr_fun hmeas_set hfun, ← hpre,
    hemp.setIntegral_preimage_emb e.measurableEmbedding
      (fun t : ℝ => (2 * b)⁻¹ * Real.exp (-(t - R) / b)) (Ioi R),
    integral_Ioi_exp_neg_sub_div hb R]

private def splitLastEquiv (d : ℕ) : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) where
  toFun w := (w (Fin.last d), fun j : Fin d => w j.castSucc)
  invFun q := Fin.lastCases q.1 q.2
  left_inv w := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun _ => measurable_pi_apply _)
  measurable_invFun := by
    refine Measurable.of_eval fun i => ?_
    dsimp; refine Fin.lastCases ?_ ?_ i
    · simp_rw [Fin.lastCases_last]; exact measurable_fst
    · intro j; simp_rw [Fin.lastCases_castSucc]; exact (measurable_pi_apply j).comp measurable_snd

@[simp] private lemma splitLastEquiv_apply (d : ℕ) (w : Fin (d + 1) → ℝ) :
    splitLastEquiv d w = (w (Fin.last d), fun j : Fin d => w j.castSucc) := rfl

@[simp] private lemma splitLastEquiv_symm_apply (d : ℕ) (q : ℝ × (Fin d → ℝ)) :
    (splitLastEquiv d).symm q = Fin.lastCases q.1 q.2 := rfl

private lemma measurePreserving_splitLastEquiv (d : ℕ) :
    MeasurePreserving (splitLastEquiv d) volume (volume.prod volume) := by
  suffices h : MeasurePreserving (splitLastEquiv d).symm (volume.prod volume) volume from h.symm
  refine ⟨(splitLastEquiv d).symm.measurable, ?_⟩
  have hpi : (volume : Measure (Fin (d + 1) → ℝ)) =
      Measure.pi (fun _ : Fin (d + 1) => (volume : Measure ℝ)) := volume_pi.symm
  rw [hpi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (splitLastEquiv d).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitLastEquiv d).symm ⁻¹' Set.pi Set.univ s =
      s (Fin.last d) ×ˢ Set.pi Set.univ (fun j : Fin d => s j.castSucc) := by
    ext q
    simp only [splitLastEquiv_symm_apply, mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, mem_prod]
    refine ⟨fun h => ⟨by simpa using h (Fin.last d), fun j => by simpa using h j.castSucc⟩,
      fun ⟨hl, hc⟩ i => Fin.lastCases (by simpa using hl) (fun j => by simpa using hc j) i⟩
  have hpi_d : (volume : Measure (Fin d → ℝ)) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi.symm
  rw [hpre, Measure.prod_prod, hpi_d, Measure.pi_pi, Fin.prod_univ_castSucc, mul_comm]

private lemma integrableOn_and_posOctant_laplace_succ {d : ℕ} {b R : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R)
    (ih_int : IntegrableOn (fun w => ⨆ x : lpBall d 1 0 R,
      productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1))
      ((lpBall d 1 0 R)ᶜ ∩ positiveOctant d) volume) :
    IntegrableOn (fun w => ⨆ x : lpBall (d + 1) 1 0 R,
      productDensity (d + 1) (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1))
      ((lpBall (d + 1) 1 0 R)ᶜ ∩ positiveOctant (d + 1)) volume ∧
    posOctantBallLeakageIntegral (d + 1) 1
      (productDensity (d + 1) (TauCeti.Probability.laplacePDFReal 0 b)) R =
      (1 / 2) * posOctantBallLeakageIntegral d 1
        (productDensity d (TauCeti.Probability.laplacePDFReal 0 b)) R +
        (1 / 2) * (R / (2 * b)) ^ d / (Nat.factorial d : ℝ) := by
  let e := splitLastEquiv d
  have hemp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_splitLastEquiv d
  let g1 : ℝ × (Fin d → ℝ) → ℝ := fun q =>
    ((2 * b)⁻¹ * Real.exp (-q.1 / b)) *
      ((2 * b)⁻¹ ^ d * Real.exp (-((∑ j, q.2 j) - R) / b))
  let g2 : ℝ × (Fin d → ℝ) → ℝ := fun q =>
    ((2 * b)⁻¹ * Real.exp (-(q.1 - (R - ∑ j, q.2 j)) / b)) * ((2 * b)⁻¹ ^ d)
  let A1 : Set (ℝ × (Fin d → ℝ)) := Ioi (0 : ℝ) ×ˢ ((lpBall d 1 0 R)ᶜ ∩ positiveOctant d)
  let A2 : Set (ℝ × (Fin d → ℝ)) :=
    {q : ℝ × (Fin d → ℝ) | q.2 ∈ lpBall d 1 0 R ∩ positiveOctant d ∧ R - ∑ j, q.2 j < q.1}
  have hA1_meas : MeasurableSet A1 := measurableSet_Ioi.prod
    ((measurableSet_lpBall d 1 0 R).compl.inter (measurableSet_positiveOctant d))
  have hA2_meas : MeasurableSet A2 :=
    (((measurableSet_lpBall d 1 0 R).inter (measurableSet_positiveOctant d)).preimage
      measurable_snd).inter
      (measurableSet_lt (measurable_const.sub (Finset.measurable_fun_sum _ fun j _ =>
        (measurable_pi_apply j).comp measurable_snd)) measurable_fst)
  have hdisj : Disjoint A1 A2 := Set.disjoint_left.mpr fun _ hq1 hq2 => hq1.2.1 hq2.1.1
  have hsum_e : ∀ w : Fin (d + 1) → ℝ, ∑ i, w i = (e w).1 + ∑ j, (e w).2 j := fun w => by
    simp only [e, splitLastEquiv_apply]; rw [Fin.sum_univ_castSucc, add_comm]
  have hpos_iff : ∀ w : Fin (d + 1) → ℝ,
      (∀ i, 0 ≤ w i) ↔ 0 ≤ (e w).1 ∧ ∀ j, 0 ≤ (e w).2 j := fun w => by
    simp only [e, splitLastEquiv_apply]
    exact ⟨fun h => ⟨h (Fin.last d), fun j => h j.castSucc⟩,
      fun ⟨h0, h1⟩ i => Fin.lastCases h0 h1 i⟩
  have h_eq_g12 : ∀ q : ℝ × (Fin d → ℝ), g1 q = g2 q := fun q => by
    dsimp [g1, g2]
    calc
      (2 * b)⁻¹ * Real.exp (-q.1 / b) * ((2 * b)⁻¹ ^ d * Real.exp (-(∑ j, q.2 j - R) / b)) =
          ((2 * b)⁻¹ * (2 * b)⁻¹ ^ d) *
            (Real.exp (-q.1 / b) * Real.exp (-(∑ j, q.2 j - R) / b)) := by ring
      _ = ((2 * b)⁻¹ * (2 * b)⁻¹ ^ d) * Real.exp (-(q.1 - (R - ∑ j, q.2 j)) / b) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = (2 * b)⁻¹ * Real.exp (-(q.1 - (R - ∑ j, q.2 j)) / b) * (2 * b)⁻¹ ^ d := by ring
  have h_integrand_eq : ∀ w ∈ (lpBall (d + 1) 1 0 R)ᶜ ∩ positiveOctant (d + 1),
      (⨆ x : lpBall (d + 1) 1 0 R,
        productDensity (d + 1) (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1)) =
        g1 (e w) := by
    intro w hw; rw [ballSup_laplace_eq hb hR hw, hsum_e w]; dsimp [g1]
    calc
      (2 * b)⁻¹ ^ (d + 1) * Real.exp (-((e w).1 + ∑ j, (e w).2 j - R) / b) =
          ((2 * b)⁻¹ * (2 * b)⁻¹ ^ d) *
            (Real.exp (-(e w).1 / b) * Real.exp (-(∑ j, (e w).2 j - R) / b)) := by
          rw [pow_succ', ← Real.exp_add]; congr 2; ring
      _ = (2 * b)⁻¹ * Real.exp (-(e w).1 / b) *
            ((2 * b)⁻¹ ^ d * Real.exp (-(∑ j, (e w).2 j - R) / b)) := by ring
  have h_domain_ae : ((lpBall (d + 1) 1 0 R)ᶜ ∩ positiveOctant (d + 1) : Set (Fin (d + 1) → ℝ))
      =ᵐ[volume] e ⁻¹' (A1 ∪ A2) := by
    have hdiff : symmDiff ((lpBall (d + 1) 1 0 R)ᶜ ∩ positiveOctant (d + 1)) (e ⁻¹' (A1 ∪ A2)) ⊆
        {w : Fin (d + 1) → ℝ | w (Fin.last d) = 0} := by
      intro w hw
      simp only [mem_symmDiff, mem_inter_iff, mem_compl_iff, mem_lpBall_iff, sub_zero, lpNorm_one,
        mem_positiveOctant_iff, mem_preimage, mem_union, A1, A2, mem_prod, mem_Ioi,
        mem_ofPred_eq, not_le] at hw
      have habs_pos : (∀ i, 0 ≤ w i) → ∑ i, |w i| = (e w).1 + ∑ j, (e w).2 j := fun hpos => by
        rw [Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hpos i)), hsum_e w]
      have habs_sub : (∀ j, 0 ≤ (e w).2 j) → ∑ j, |(e w).2 j| = ∑ j, (e w).2 j := fun hpos =>
        Finset.sum_congr rfl fun j _ => abs_of_nonneg (hpos j)
      rcases hw with ⟨⟨hnorm, hpos⟩, hnot⟩ | ⟨hor, hnot⟩
      · rw [habs_pos hpos] at hnorm
        obtain ⟨hw0, hw2⟩ := (hpos_iff w).mp hpos
        by_contra hne0
        simp only [mem_ofPred_eq] at hne0
        simp only [e, splitLastEquiv_apply] at hw0 hw2
        have hw0_pos : 0 < w (Fin.last d) := lt_of_le_of_ne hw0 (Ne.symm hne0)
        by_cases hsum2 : R < ∑ j : Fin d, w j.castSucc
        · exact hnot (Or.inl ⟨hw0_pos, by rwa [habs_sub hw2], hw2⟩)
        · push Not at hsum2
          refine hnot (Or.inr ⟨⟨?_, hw2⟩, by linarith⟩)
          rwa [habs_sub hw2]
      · exfalso
        rcases hor with ⟨hw0_pos, hnorm2, hw2⟩ | ⟨⟨hnorm2, hw2⟩, hgt⟩
        · rw [habs_sub hw2] at hnorm2
          have hpos := (hpos_iff w).mpr ⟨hw0_pos.le, hw2⟩
          refine hnot ⟨?_, hpos⟩; rw [habs_pos hpos]; linarith
        · rw [habs_sub hw2] at hnorm2
          have hpos := (hpos_iff w).mpr ⟨by linarith, hw2⟩
          refine hnot ⟨?_, hpos⟩; rw [habs_pos hpos]; linarith
    rw [ae_eq_set]
    have hnull : volume {w : Fin (d + 1) → ℝ | w (Fin.last d) = 0} = 0 :=
      measure_mono_null
        (Set.subset_iUnion (fun i : Fin (d + 1) => {w : Fin (d + 1) → ℝ | w i = 0}) (Fin.last d))
        (volume_nullHyperplanes_eq_zero (d + 1))
    exact ⟨measure_mono_null (Set.subset_union_left.trans hdiff) hnull,
      measure_mono_null (Set.subset_union_right.trans hdiff) hnull⟩
  have hint_pos_d : IntegrableOn (fun v : Fin d → ℝ =>
      (2 * b)⁻¹ ^ d * Real.exp (-((∑ j, v j) - R) / b))
      ((lpBall d 1 0 R)ᶜ ∩ positiveOctant d) volume :=
    ih_int.congr_fun (fun v hv => ballSup_laplace_eq hb hR hv)
      ((measurableSet_lpBall d 1 0 R).compl.inter (measurableSet_positiveOctant d))
  have hint_A1 : IntegrableOn g1 A1 (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    simpa [g1, sub_zero] using (integrableOn_Ioi_exp_neg_sub_div hb 0).mul_prod hint_pos_d
  let B2 : Set (Fin d → ℝ) := lpBall d 1 0 R ∩ positiveOctant d
  have hB2_meas : MeasurableSet B2 :=
    (measurableSet_lpBall d 1 0 R).inter (measurableSet_positiveOctant d)
  have hint_A2 : IntegrableOn g2 A2 (volume.prod volume) := by
    refine ⟨(by dsimp [g2]; fun_prop : Measurable g2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator hA2_meas]
    simp_rw [fun q => Real.eNorm_eq_ofReal (by dsimp [g2]; positivity : 0 ≤ g2 q)]
    rw [lintegral_prod_symm]
    swap
    · exact ((ENNReal.measurable_ofReal.comp
        (by dsimp [g2]; fun_prop)).indicator hA2_meas).aemeasurable
    have hinner : ∀ v : Fin d → ℝ,
        (∫⁻ y : ℝ, A2.indicator (fun q => ENNReal.ofReal (g2 q)) (y, v)) =
          B2.indicator (fun _ => ENNReal.ofReal ((1 / 2) * (2 * b)⁻¹ ^ d)) v := by
      intro v; by_cases hv : v ∈ B2
      · rw [Set.indicator_of_mem hv]
        have hsec : ∀ y : ℝ, A2.indicator (fun q => ENNReal.ofReal (g2 q)) (y, v) =
            (Ioi (R - ∑ j, v j)).indicator
              (fun y => ENNReal.ofReal (((2 * b)⁻¹ * Real.exp (-(y - (R - ∑ j, v j)) / b)) *
                (2 * b)⁻¹ ^ d)) y := by
          intro y; by_cases hy : R - ∑ j, v j < y
          · have hmem : (y, v) ∈ A2 := ⟨hv, hy⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
          · have hmem : (y, v) ∉ A2 := fun h => by dsimp [A2] at h; exact hy h.2
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy]
        simp_rw [hsec]
        rw [lintegral_indicator measurableSet_Ioi,
          ← ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_Ioi_exp_neg_sub_div hb (R - ∑ j, v j)).mul_const _)
            (Filter.Eventually.of_forall fun y => by positivity),
          integral_mul_const, integral_Ioi_exp_neg_sub_div hb (R - ∑ j, v j)]
      · rw [Set.indicator_of_notMem hv]
        have hsec : ∀ y : ℝ, A2.indicator (fun q => ENNReal.ofReal (g2 q)) (y, v) = 0 := fun y =>
          Set.indicator_of_notMem (fun h => by dsimp [A2] at h; exact hv h.1) _
        simp_rw [hsec]; exact MeasureTheory.lintegral_zero
    rw [lintegral_congr hinner, lintegral_indicator hB2_meas, lintegral_const,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (lpBall_volume_lt_top zero_lt_one 0 R))
  have hint_A2_g1 : IntegrableOn g1 A2 (volume.prod volume) :=
    hint_A2.congr_fun (fun q _ => (h_eq_g12 q).symm) hA2_meas
  have hmeas_dom : MeasurableSet ((lpBall (d + 1) 1 0 R)ᶜ ∩ positiveOctant (d + 1)) :=
    (measurableSet_lpBall (d + 1) 1 0 R).compl.inter (measurableSet_positiveOctant (d + 1))
  refine ⟨(((hemp.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (hint_A1.union hint_A2_g1)).congr_set_ae h_domain_ae).congr_fun
      (fun w hw => (h_integrand_eq w hw).symm) hmeas_dom, ?_⟩
  have h_I1 : ∫ q in A1, g1 q ∂(volume.prod volume) =
      (1 / 2) * posOctantBallLeakageIntegral d 1
        (productDensity d (TauCeti.Probability.laplacePDFReal 0 b)) R := by
    dsimp [A1, g1]
    rw [setIntegral_prod_mul (fun y : ℝ => (2 * b)⁻¹ * Real.exp (-y / b))
      (fun v : Fin d → ℝ => (2 * b)⁻¹ ^ d * Real.exp (-((∑ j, v j) - R) / b))]
    have h0 : ∫ x in Ioi (0 : ℝ), (2 * b)⁻¹ * Real.exp (-x / b) = 1 / 2 := by
      simpa [sub_zero] using integral_Ioi_exp_neg_sub_div hb 0
    rw [h0]; congr 1; rw [posOctantBallLeakageIntegral_def]
    exact setIntegral_congr_fun
      ((measurableSet_lpBall d 1 0 R).compl.inter (measurableSet_positiveOctant d))
      fun v hv => (ballSup_laplace_eq hb hR hv).symm
  have h_I2 : ∫ q in A2, g1 q ∂(volume.prod volume) =
      (1 / 2) * (R / (2 * b)) ^ d / (Nat.factorial d : ℝ) := by
    rw [setIntegral_congr_fun hA2_meas (fun q _ => h_eq_g12 q), ← integral_indicator hA2_meas,
      integral_prod_symm _ (hint_A2.integrable_indicator hA2_meas)]
    have hinner : ∀ v : Fin d → ℝ,
        (∫ y : ℝ, A2.indicator g2 (y, v)) =
          B2.indicator (fun _ => (1 / 2) * (2 * b)⁻¹ ^ d) v := by
      intro v; by_cases hv : v ∈ B2
      · rw [Set.indicator_of_mem hv]
        have hsec : ∀ y : ℝ, A2.indicator g2 (y, v) =
            (Ioi (R - ∑ j, v j)).indicator (fun y => g2 (y, v)) y := by
          intro y; by_cases hy : R - ∑ j, v j < y
          · rw [Set.indicator_of_mem (⟨hv, hy⟩ : (y, v) ∈ A2), Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem (fun h : (y, v) ∈ A2 => hy h.2), Set.indicator_of_notMem hy]
        simp_rw [hsec]; rw [integral_indicator measurableSet_Ioi]
        dsimp [g2]; rw [integral_mul_const, integral_Ioi_exp_neg_sub_div hb (R - ∑ j, v j)]
      · rw [Set.indicator_of_notMem hv]
        have hsec : ∀ y : ℝ, A2.indicator g2 (y, v) = 0 := fun y =>
          Set.indicator_of_notMem (fun h : (y, v) ∈ A2 => hv h.1) _
        simp [hsec]
    simp_rw [hinner]
    rw [integral_indicator hB2_meas, setIntegral_const, Measure.real, smul_eq_mul,
      volume_lpBall_one_inter_positiveOctant d hR, div_pow, inv_pow, one_div]; ring
  rw [posOctantBallLeakageIntegral_def, setIntegral_congr_fun hmeas_dom h_integrand_eq,
    setIntegral_congr_set h_domain_ae,
    hemp.setIntegral_preimage_emb e.measurableEmbedding g1 (A1 ∪ A2),
    setIntegral_union hdisj hA2_meas hint_A1 hint_A2_g1, h_I1, h_I2]

private lemma integrableOn_and_posOctant_laplace (d : ℕ) (hd : 1 ≤ d) {b R : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R) :
    IntegrableOn (fun w => ⨆ x : lpBall d 1 0 R,
      productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1))
      ((lpBall d 1 0 R)ᶜ ∩ positiveOctant d) volume ∧
    (d = 1 →
      posOctantBallLeakageIntegral 1 1
        (productDensity 1 (TauCeti.Probability.laplacePDFReal 0 b)) R = 1 / 2) := by
  induction d, hd using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2⟩ := integrableOn_and_posOctant_laplace_one hb hR; exact ⟨h1, fun _ => h2⟩
  | succ k _ ih =>
    obtain ⟨h1, _⟩ := integrableOn_and_posOctant_laplace_succ hb hR ih.1
    exact ⟨h1, fun h => by omega⟩

/-- Integrability of the Laplace ball supremum on $\overline{\mathcal{B}_1^d}(0, R)$
for $d \ge 1$. -/
theorem integrableOn_ballSup_laplace_compl {d : ℕ} (hd : 1 ≤ d) {b R : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R) :
    IntegrableOn (fun w => ⨆ x : lpBall d 1 0 R,
      productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1))
      (lpBall d 1 0 R)ᶜ volume :=
  integrableOn_compl_of_posOctant
    (isCoordSignInvariant_productDensity d (laplacePDFReal_neg b))
    (integrableOn_and_posOctant_laplace d hd hb hR).1

/-- Integrability of the Laplace ball supremum on all of $\mathbb{R}^d$ for $d \ge 1$. -/
theorem integrable_ballSup_laplace {d : ℕ} (hd : 1 ≤ d) {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    Integrable (fun w => ⨆ x : lpBall d 1 0 R,
      productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1)) volume := by
  let g : (Fin d → ℝ) → ℝ := fun w =>
    ⨆ x : lpBall d 1 0 R, productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1)
  have hg_inner : IntegrableOn g (lpBall d 1 0 R) volume := by
    have hconst : ∀ w ∈ lpBall d 1 0 R,
        g w = productDensity d (TauCeti.Probability.laplacePDFReal 0 b) 0 := by
      intro w hw
      have : Nonempty (lpBall d 1 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
      have hf0 : IsMaximizedAtZero (productDensity d (TauCeti.Probability.laplacePDFReal 0 b)) :=
        isMaximizedAtZero_productDensity d (TauCeti.Probability.laplacePDFReal_nonneg 0 b)
          (isSymmetricNonincreasing1D_laplacePDFReal hb)
      have hbdd : BddAbove (Set.range fun x : lpBall d 1 0 R =>
          productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1)) :=
        ⟨productDensity d (TauCeti.Probability.laplacePDFReal 0 b) 0,
          by rintro _ ⟨x, rfl⟩; exact hf0 _⟩
      refine le_antisymm (ciSup_le fun x => hf0 _) ?_
      have hatt : productDensity d (TauCeti.Probability.laplacePDFReal 0 b)
          (w - (⟨w, hw⟩ : lpBall d 1 0 R).1) =
          productDensity d (TauCeti.Probability.laplacePDFReal 0 b) 0 := by simp
      rw [← hatt]; exact le_ciSup hbdd ⟨w, hw⟩
    refine (integrableOn_const (hs := (lpBall_volume_lt_top zero_lt_one 0 R).ne)).congr_fun
      (fun w hw => (hconst w hw).symm) (measurableSet_lpBall d 1 0 R)
  rw [← integrableOn_univ, ← Set.union_compl_self (lpBall d 1 0 R)]
  exact hg_inner.union (integrableOn_ballSup_laplace_compl hd hb hR)

/-- Base case $h(1, 1, f_0, r) = 1$ for $f_0 = \mathrm{Lap}(0, \sigma/\sqrt{2})$
(`main.tex:827`). -/
theorem ballLeakageIntegral_laplace_one_div_sqrt_two {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    ballLeakageIntegral 1 1
      (productDensity 1 (TauCeti.Probability.laplacePDFReal 0 (σ / Real.sqrt 2))) r = 1 := by
  have hb : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  rw [ballLeakageIntegral_eq_two_pow_mul_posOctant 1 1 r
      (isCoordSignInvariant_productDensity 1 (laplacePDFReal_neg _))
      (integrableOn_ballSup_laplace_compl le_rfl hb hr),
    (integrableOn_and_posOctant_laplace_one hb hr).2]; norm_num

/-- Recurrence $h(d+1, 1, f_0, r) = h(d, 1, f_0, r) + (\sqrt{2} r / \sigma)^d / d!$ for $d \ge 1$
(`main.tex:825`). -/
theorem ballLeakageIntegral_laplace_succ_div_sqrt_two {d : ℕ} (hd : 1 ≤ d) {σ r : ℝ}
    (hσ : 0 < σ) (hr : 0 ≤ r) :
    ballLeakageIntegral (d + 1) 1
        (productDensity (d + 1) (TauCeti.Probability.laplacePDFReal 0 (σ / Real.sqrt 2))) r =
      ballLeakageIntegral d 1
          (productDensity d (TauCeti.Probability.laplacePDFReal 0 (σ / Real.sqrt 2))) r +
        (Real.sqrt 2 * r / σ) ^ d / (Nat.factorial d : ℝ) := by
  have hb : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  rw [ballLeakageIntegral_eq_two_pow_mul_posOctant (d + 1) 1 r
      (isCoordSignInvariant_productDensity (d + 1) (laplacePDFReal_neg _))
      (integrableOn_ballSup_laplace_compl (Nat.le_add_right_of_le hd) hb hr),
    ballLeakageIntegral_eq_two_pow_mul_posOctant d 1 r
      (isCoordSignInvariant_productDensity d (laplacePDFReal_neg _))
      (integrableOn_ballSup_laplace_compl hd hb hr),
    (integrableOn_and_posOctant_laplace_succ hb hr
      (integrableOn_and_posOctant_laplace d hd hb hr).1).2]
  have hratio : r / (2 * (σ / Real.sqrt 2)) = (Real.sqrt 2 * r / σ) / 2 := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr zero_lt_two), hσ.ne']
  rw [hratio, div_pow, pow_succ']; field_simp

/-- Closed form $h(d, 1, f_0, r) = \sum_{i=0}^{d-1} (\sqrt{2} r / \sigma)^i / i!$ for $d \ge 1$
(`main.tex:829`). -/
theorem ballLeakageIntegral_laplace_eq_div_sqrt_two {d : ℕ} (hd : 1 ≤ d) {σ r : ℝ}
    (hσ : 0 < σ) (hr : 0 ≤ r) :
    ballLeakageIntegral d 1
        (productDensity d (TauCeti.Probability.laplacePDFReal 0 (σ / Real.sqrt 2))) r =
      ∑ i ∈ Finset.range d, (Real.sqrt 2 * r / σ) ^ i / (Nat.factorial i : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base => rw [ballLeakageIntegral_laplace_one_div_sqrt_two hσ hr]; simp
  | succ k hk ih =>
    rw [ballLeakageIntegral_laplace_succ_div_sqrt_two hk hσ hr, ih, Finset.sum_range_succ]

/-- **Theorem 8 step bound identity (Eq. (42), `main.tex:528`)**:
$f_0(0) V_1(d, r) + h(d, 1, f_0, r) = \frac{V_1(d, r)}{(\sigma\sqrt{2})^d} +
\sum_{i=0}^{d-1} \frac{(\sqrt{2} r / \sigma)^i}{i!}$ for $d \ge 1$. -/
theorem l1LaplaceStepTerm_eq {d : ℕ} (hd : 1 ≤ d) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    productDensity d (TauCeti.Probability.laplacePDFReal 0 (σ / Real.sqrt 2)) 0 *
        lpBallVolume d 1 r +
      ballLeakageIntegral d 1
        (productDensity d (TauCeti.Probability.laplacePDFReal 0 (σ / Real.sqrt 2))) r =
      lpBallVolume d 1 r / (σ * Real.sqrt 2) ^ d +
        ∑ i ∈ Finset.range d, (Real.sqrt 2 * r / σ) ^ i / (Nat.factorial i : ℝ) := by
  rw [productDensity_laplacePDFReal_div_sqrt_two_zero d hσ,
    ballLeakageIntegral_laplace_eq_div_sqrt_two hd hσ hr, inv_mul_eq_div]

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Theorem 8 asymptotic limit (Eq. (43), `main.tex:532`)**:
As $d \to \infty$, the Laplace $L_1$ leakage bound converges to
$\sum_{t=1}^T \frac{\sqrt{2}\eta_t L}{\sigma_t}$. -/
theorem tendsto_l1LaplaceBound_atTop {T : ℕ} {η σ : Fin T → ℝ} {L : ℝ}
    (hη : ∀ t, 0 ≤ η t) (hL : 0 ≤ L) (hσ : ∀ t, 0 < σ t) :
    Filter.Tendsto
      (fun d : ℕ => ∑ t : Fin T, Real.log
        (lpBallVolume d 1 (η t * L) / (σ t * Real.sqrt 2) ^ d +
          ∑ i ∈ Finset.range d, (Real.sqrt 2 * η t * L / σ t) ^ i / (Nat.factorial i : ℝ)))
      Filter.atTop (nhds (∑ t : Fin T, Real.sqrt 2 * η t * L / σ t)) := by
  refine tendsto_finset_sum_atTop Finset.univ fun t _ => ?_
  set a : ℝ := Real.sqrt 2 * η t * L / σ t
  have hvol_eq : ∀ d : ℕ, 1 ≤ d →
      lpBallVolume d 1 (η t * L) / (σ t * Real.sqrt 2) ^ d = a ^ d / (Nat.factorial d : ℝ) := by
    intro d hd
    rw [lpBallVolume_one_eq hd (mul_nonneg (hη t) hL), div_div, mul_comm (Nat.factorial d : ℝ),
      ← div_div, ← div_pow]
    congr 2
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
    dsimp [a]
    calc
      2 * (η t * L) / (σ t * Real.sqrt 2) =
          (Real.sqrt 2 * Real.sqrt 2) * (η t * L) / (σ t * Real.sqrt 2) := by rw [← h2]
      _ = Real.sqrt 2 * η t * L / σ t := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr zero_lt_two), (hσ t).ne']
  have hlim2 : Filter.Tendsto
      (fun d : ℕ => ∑ i ∈ Finset.range d, a ^ i / (Nat.factorial i : ℝ))
      Filter.atTop (nhds (Real.exp a)) := by
    have hsum : HasSum (fun i : ℕ => a ^ i / (Nat.factorial i : ℝ)) (Real.exp a) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp a
    exact hsum.tendsto_sum_nat
  have hterm0 : Filter.Tendsto (fun d : ℕ => a ^ d / (Nat.factorial d : ℝ))
      Filter.atTop (nhds 0) := by
    have hdiff := (hlim2.comp (Filter.tendsto_add_atTop_nat 1)).sub hlim2
    rw [sub_self] at hdiff
    refine hdiff.congr fun d => ?_
    dsimp [Function.comp_def]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hlim1 : Filter.Tendsto (fun d : ℕ => lpBallVolume d 1 (η t * L) / (σ t * Real.sqrt 2) ^ d)
      Filter.atTop (nhds 0) := by
    refine hterm0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd; exact (hvol_eq d hd).symm
  have hsum_lim : Filter.Tendsto
      (fun d : ℕ => lpBallVolume d 1 (η t * L) / (σ t * Real.sqrt 2) ^ d +
        ∑ i ∈ Finset.range d, a ^ i / (Nat.factorial i : ℝ))
      Filter.atTop (nhds (Real.exp a)) := by simpa using hlim1.add hlim2
  have hlog := (Real.continuousAt_log (Real.exp_pos a).ne').tendsto.comp hsum_lim
  change Filter.Tendsto (Real.log ∘ fun d : ℕ => lpBallVolume d 1 (η t * L) /
    (σ t * Real.sqrt 2) ^ d + ∑ i ∈ Finset.range d, a ^ i / (Nat.factorial i : ℝ))
    Filter.atTop (nhds a)
  simpa [Real.log_exp] using hlog

/-! ### 4. Euclidean $L_1$-Ball Distance Lower Bound and Theorem 9 (Gaussian Noise) -/

/-- **Euclidean projection lower bound on the positive-octant face of $\mathcal{B}_1^d(0, R)$
(`main.tex:861`)**: for $d \ge 1$, $R \ge 0$,
$w \in \overline{\mathcal{B}_1^d}(0, R) \cap A_d$, and $x \in \mathcal{B}_1^d(0, R)$,
$\frac{\sum_{i=1}^d w_i - R}{\sqrt{d}} \le \|w - x\|_2$. -/
theorem div_sqrt_le_lpNorm_two_sub {d : ℕ} (hd : 1 ≤ d) {R : ℝ} {w x : Fin d → ℝ}
    (hw : w ∈ (lpBall d 1 0 R)ᶜ ∩ positiveOctant d) (hx : x ∈ lpBall d 1 0 R) :
    ((∑ i, w i) - R) / Real.sqrt d ≤ lpNorm d 2 (w - x) := by
  obtain ⟨hw_out, hw_pos⟩ := hw
  rw [mem_compl_iff, mem_lpBall_iff, sub_zero, lpNorm_one, not_le] at hw_out
  rw [Finset.sum_congr rfl fun i _ => abs_of_nonneg (hw_pos i)] at hw_out
  rw [mem_lpBall_iff, sub_zero, lpNorm_one] at hx
  have hdiff : (∑ i, w i) - R ≤ ∑ i, (w i - x i) := by
    rw [Finset.sum_sub_distrib]
    have hx_sum : ∑ i, x i ≤ ∑ i, |x i| := Finset.sum_le_sum fun i _ => le_abs_self (x i)
    linarith
  have hcs : (∑ i : Fin d, (w i - x i)) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (w i - x i) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ))
      (fun i => w i - x i)
  have hsq : ((∑ i, w i) - R) ^ 2 ≤ (d : ℝ) * ∑ i, (w i - x i) ^ 2 :=
    (pow_le_pow_left₀ (by linarith) hdiff 2).trans hcs
  have hsqrt : ((∑ i, w i) - R) ≤ Real.sqrt d * lpNorm d 2 (w - x) := by
    rw [lpNorm_two, ← Real.sqrt_mul (Nat.cast_nonneg d),
      ← Real.sqrt_sq (by linarith : 0 ≤ (∑ i, w i) - R)]
    exact Real.sqrt_le_sqrt hsq
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)), mul_comm]; exact hsqrt

/-- Pointwise upper bound on $\sup_{x \in \mathcal{B}_1^d(0, R)} g_\sigma(w - x)$ in the positive
octant outside $\mathcal{B}_1^d(0, R)$ (`main.tex:865-867`). -/
theorem ballSup_gaussian_le {d : ℕ} (hd : 1 ≤ d) {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ)
    {w : Fin d → ℝ} (hw : w ∈ (lpBall d 1 0 R)ᶜ ∩ positiveOctant d) :
    (⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1)) ≤
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * d * σ ^ 2)) := by
  have : Nonempty (lpBall d 1 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
  refine ciSup_le fun x => ?_; rw [isotropicGaussianDensity_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
  have hproj := div_sqrt_le_lpNorm_two_sub hd hw x.2
  have hnum_nonneg : 0 ≤ (∑ i, w i) - R := by
    obtain ⟨hw_out, hw_pos⟩ := hw
    rw [mem_compl_iff, mem_lpBall_iff, sub_zero, lpNorm_one, not_le] at hw_out
    rw [Finset.sum_congr rfl fun i _ => abs_of_nonneg (hw_pos i)] at hw_out; linarith
  have hsq : ((∑ i, w i) - R) ^ 2 / (d : ℝ) ≤ ∑ i, (w i - x.1 i) ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg hnum_nonneg (Real.sqrt_nonneg d)) hproj 2
    rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg d), lpNorm_two,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
  have hdiv : ((∑ i, w i) - R) ^ 2 / (2 * d * σ ^ 2) ≤ (∑ i, (w i - x.1 i) ^ 2) / (2 * σ ^ 2) := by
    calc ((∑ i, w i) - R) ^ 2 / (2 * d * σ ^ 2) =
        (((∑ i, w i) - R) ^ 2 / (d : ℝ)) / (2 * σ ^ 2) := by ring
      _ ≤ (∑ i, (w i - x.1 i) ^ 2) / (2 * σ ^ 2) := div_le_div_of_nonneg_right hsq (by positivity)
  simpa [Finset.sum_div, neg_div] using neg_le_neg hdiv

private lemma integral_Ioi_pow_mul_exp_neg_div_two_sq {τ : ℝ} (hτ : 0 < τ) (i : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ i * Real.exp (-u ^ 2 / (2 * τ ^ 2)) =
      (τ * Real.sqrt 2) ^ (i + 1) * (Real.Gamma (((i : ℝ) + 1) / 2) / 2) := by
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (i : ℝ)) (b := (2 * τ ^ 2)⁻¹)
    zero_lt_two (by exact_mod_cast (Nat.cast_nonneg i).trans_lt' (by norm_num)) (by positivity)
  have hcongr : ∫ u in Ioi (0 : ℝ), u ^ i * Real.exp (-u ^ 2 / (2 * τ ^ 2)) =
      ∫ u in Ioi (0 : ℝ), u ^ (i : ℝ) * Real.exp (-(2 * τ ^ 2)⁻¹ * u ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      rw [Real.rpow_natCast, Real.rpow_two]; congr 2; ring
  rw [hcongr, hgam]
  have hbase : 2 * τ ^ 2 = (τ * Real.sqrt 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hpow : ((2 * τ ^ 2)⁻¹) ^ (-((i : ℝ) + 1) / 2) = (τ * Real.sqrt 2) ^ (i + 1) := by
    rw [hbase, Real.inv_rpow (by positivity), neg_div, Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast (τ * Real.sqrt 2) 2, ← Real.rpow_mul (by positivity)]
    push_cast
    have hexp : (2 : ℝ) * (((i : ℝ) + 1) / 2) = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [hpow]; ring

private lemma integrableOn_Ioi_pow_mul_exp_neg_div_two_sq {τ : ℝ} (hτ : 0 < τ) (i : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ i * Real.exp (-u ^ 2 / (2 * τ ^ 2))) (Ioi 0) volume := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [integral_Ioi_pow_mul_exp_neg_div_two_sq hτ i] at h0
  have hgam : 0 < Real.Gamma (((i : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  exact (by positivity :
    (0 : ℝ) < (τ * Real.sqrt 2) ^ (i + 1) * (Real.Gamma (((i : ℝ) + 1) / 2) / 2)).ne' h0

private lemma integral_range_sum_Ioi (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i ∈ Finset.range n, IntegrableOn (f i) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun u => ∑ i ∈ Finset.range n, f i u) (Ioi (0 : ℝ)) volume ∧
      ∫ u in Ioi (0 : ℝ), ∑ i ∈ Finset.range n, f i u =
        ∑ i ∈ Finset.range n, ∫ u in Ioi (0 : ℝ), f i u := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hfk : ∀ i ∈ Finset.range k, IntegrableOn (f i) (Ioi (0 : ℝ)) volume :=
      fun i hi => hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hfk_self : IntegrableOn (f k) (Ioi (0 : ℝ)) volume :=
      hf k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    obtain ⟨hint_k, heq_k⟩ := ih hfk
    simp only [Finset.sum_range_succ]
    exact ⟨hint_k.add hfk_self, by rw [integral_add hint_k hfk_self, heq_k]⟩

/-- **1D Gaussian-polynomial tail integral (`main.tex:689-694, 874`)**:
for $m \in \mathbb{N}$, $R \ge 0$, and $\tau > 0$,
$\int_R^\infty s^m \exp(-(s - R)^2 / (2\tau^2))\,ds =
(\tau\sqrt{2}) \sum_{i=0}^m \binom{m}{i} R^{m-i} (\tau\sqrt{2})^i \frac{\Gamma((i+1)/2)}{2}$. -/
theorem integral_Ioi_pow_mul_exp_neg_sub_sq (m : ℕ) {R τ : ℝ} (hτ : 0 < τ) :
    ∫ s in Ioi R, s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2)) =
      (τ * Real.sqrt 2) * ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : ℝ) * R ^ (m - i) * (τ * Real.sqrt 2) ^ i *
          (Real.Gamma (((i : ℝ) + 1) / 2) / 2) := by
  have hpre : (fun u : ℝ => u + R) ⁻¹' Ioi R = Ioi 0 := by ext u; simp
  have hshift : ∫ s in Ioi R, s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2)) =
      ∫ u in Ioi (0 : ℝ), (u + R) ^ m * Real.exp (-u ^ 2 / (2 * τ ^ 2)) := by
    have heq : (∫ u in Ioi (0 : ℝ), (u + R) ^ m * Real.exp (-u ^ 2 / (2 * τ ^ 2))) =
        ∫ u in Ioi (0 : ℝ), (u + R) ^ m * Real.exp (-((u + R) - R) ^ 2 / (2 * τ ^ 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [add_sub_cancel_right]
    rw [heq, ← hpre, ← (measurePreserving_add_right volume R).setIntegral_preimage_emb
      (MeasurableEquiv.addRight R).measurableEmbedding
      (fun s : ℝ => s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2))) (Ioi R)]
  rw [hshift]
  have hexpand : ∀ u : ℝ, (u + R) ^ m * Real.exp (-u ^ 2 / (2 * τ ^ 2)) =
      ∑ i ∈ Finset.range (m + 1),
        ((Nat.choose m i : ℝ) * R ^ (m - i)) * (u ^ i * Real.exp (-u ^ 2 / (2 * τ ^ 2))) := by
    intro u; rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  simp_rw [hexpand]
  rw [(integral_range_sum_Ioi (m + 1) _ fun i _ =>
      (integrableOn_Ioi_pow_mul_exp_neg_div_two_sq hτ i).const_mul _).2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg_div_two_sq hτ i, pow_succ']; ring

private lemma integrableOn_Ioi_pow_mul_exp_neg_sub_sq (m : ℕ) {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) :
    IntegrableOn (fun s : ℝ => s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2))) (Ioi R) volume := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [integral_Ioi_pow_mul_exp_neg_sub_sq m hτ] at h0
  have hsum_pos : 0 < ∑ i ∈ Finset.range (m + 1),
      (Nat.choose m i : ℝ) * R ^ (m - i) * (τ * Real.sqrt 2) ^ i *
        (Real.Gamma (((i : ℝ) + 1) / 2) / 2) := by
    refine Finset.sum_pos' (fun i _ => ?_)
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩
    · have hg : 0 < Real.Gamma (((i : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    · have hg : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]; positivity
  exact (by positivity : (0 : ℝ) < (τ * Real.sqrt 2) * ∑ i ∈ Finset.range (m + 1),
    (Nat.choose m i : ℝ) * R ^ (m - i) * (τ * Real.sqrt 2) ^ i *
      (Real.Gamma (((i : ℝ) + 1) / 2) / 2)).ne' h0

private def shearEquiv (m : ℕ) : (ℝ × (Fin m → ℝ)) ≃ᵐ (ℝ × (Fin m → ℝ)) where
  toFun q := (q.1 + ∑ j, q.2 j, q.2)
  invFun q := (q.1 - ∑ j, q.2 j, q.2)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun :=
    (measurable_fst.add (Finset.measurable_fun_sum _ fun j _ =>
      (measurable_pi_apply j).comp measurable_snd)).prodMk measurable_snd
  measurable_invFun :=
    (measurable_fst.sub (Finset.measurable_fun_sum _ fun j _ =>
      (measurable_pi_apply j).comp measurable_snd)).prodMk measurable_snd

private lemma measurePreserving_shear (m : ℕ) :
    MeasurePreserving (shearEquiv m) (volume.prod volume) (volume.prod volume) := by
  refine ⟨(shearEquiv m).measurable, ?_⟩
  ext E hE
  rw [Measure.map_apply (shearEquiv m).measurable hE, Measure.prod_apply_symm hE,
    Measure.prod_apply_symm (hE.preimage (shearEquiv m).measurable)]
  refine lintegral_congr fun v => ?_
  have hsec : (fun y : ℝ => (y, v)) ⁻¹' (E.preimage (shearEquiv m)) =
      (fun y : ℝ => y + ∑ j, v j) ⁻¹' ((fun y : ℝ => (y, v)) ⁻¹' E) := by ext y; rfl
  rw [hsec, (measurePreserving_add_right volume (∑ j, v j)).measure_preimage
    (measurable_prodMk_right hE).nullMeasurableSet]

/-- **Change of variables $\tilde{w}_d = \sum_{i=1}^d w_i$ (`main.tex:869-873`)**:
for $d \ge 1$, $R \ge 0$, and $\tau > 0$,
$\int_{\overline{\mathcal{B}_1^d}(0, R) \cap A_d} \exp(-(\sum_{i=1}^d w_i - R)^2 / (2\tau^2))\,dw =
\frac{1}{(d-1)!} \int_R^\infty s^{d-1} \exp(-(s - R)^2 / (2\tau^2))\,ds$. -/
theorem integral_posOctant_exp_neg_sum_sub_sq {d : ℕ} (hd : 1 ≤ d) {R τ : ℝ}
    (hR : 0 ≤ R) (hτ : 0 < τ) :
    IntegrableOn (fun w : Fin d → ℝ => Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * τ ^ 2)))
      ((lpBall d 1 0 R)ᶜ ∩ positiveOctant d) volume ∧
    ∫ w in (lpBall d 1 0 R)ᶜ ∩ positiveOctant d,
      Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * τ ^ 2)) =
      ((Nat.factorial (d - 1) : ℝ))⁻¹ *
        ∫ s in Ioi R, s ^ (d - 1) * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  change IntegrableOn _ ((lpBall (m + 1) 1 0 R)ᶜ ∩ positiveOctant (m + 1)) volume ∧
    ∫ w in (lpBall (m + 1) 1 0 R)ᶜ ∩ positiveOctant (m + 1),
      Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * τ ^ 2)) =
      ((Nat.factorial m : ℝ))⁻¹ *
        ∫ s in Ioi R, s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2))
  let e1 := splitLastEquiv m
  let Ψ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) := e1.trans (shearEquiv m)
  have hemp : MeasurePreserving Ψ volume (volume.prod volume) :=
    (measurePreserving_splitLastEquiv m).trans (measurePreserving_shear m)
  let D : Set (ℝ × (Fin m → ℝ)) :=
    {q : ℝ × (Fin m → ℝ) | q.1 ∈ Ioi R ∧ (∀ j, 0 ≤ q.2 j) ∧ ∑ j, q.2 j ≤ q.1}
  have hD_meas : MeasurableSet D :=
    (measurableSet_Ioi.preimage measurable_fst).inter
      (((measurableSet_positiveOctant m).preimage measurable_snd).inter
        (measurableSet_le (Finset.measurable_fun_sum _ fun j _ =>
          (measurable_pi_apply j).comp measurable_snd) measurable_fst))
  have hΨ_fst : ∀ w : Fin (m + 1) → ℝ, (Ψ w).1 = ∑ i, w i := fun w => by
    simp only [Ψ, e1, MeasurableEquiv.trans_apply, splitLastEquiv_apply, shearEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_castSucc, add_comm]
  have hpre : Ψ ⁻¹' D = (lpBall (m + 1) 1 0 R)ᶜ ∩ positiveOctant (m + 1) := by
    ext w
    have hsum_w : ∑ i, w i = (e1 w).1 + ∑ j, (e1 w).2 j := by
      simp only [e1, splitLastEquiv_apply]; rw [Fin.sum_univ_castSucc, add_comm]
    have hpos_iff : (∀ i, 0 ≤ w i) ↔ 0 ≤ (e1 w).1 ∧ ∀ j, 0 ≤ (e1 w).2 j := by
      simp only [e1, splitLastEquiv_apply]
      exact ⟨fun h => ⟨h (Fin.last m), fun j => h j.castSucc⟩,
        fun ⟨h0, h1⟩ i => Fin.lastCases h0 h1 i⟩
    simp only [Ψ, MeasurableEquiv.trans_apply, shearEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      D, mem_preimage, mem_ofPred_eq, mem_Ioi, mem_inter_iff, mem_compl_iff, mem_lpBall_iff,
      sub_zero, lpNorm_one, mem_positiveOctant_iff, not_le]
    refine ⟨fun ⟨hR_lt, hv_pos, hv_le⟩ => ?_, fun ⟨hnorm, hw_pos⟩ => ?_⟩
    · have hw_pos : ∀ i, 0 ≤ w i := hpos_iff.mpr ⟨by linarith, hv_pos⟩
      rw [Finset.sum_congr rfl fun i _ => abs_of_nonneg (hw_pos i), hsum_w]
      exact ⟨hR_lt, hw_pos⟩
    · obtain ⟨_, hv_pos⟩ := hpos_iff.mp hw_pos
      rw [Finset.sum_congr rfl fun i _ => abs_of_nonneg (hw_pos i), hsum_w] at hnorm
      exact ⟨hnorm, hv_pos, by linarith⟩
  let S_slice : ℝ → Set (Fin m → ℝ) := fun s =>
    {v : Fin m → ℝ | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ s}
  have hS_meas : ∀ s : ℝ, MeasurableSet (S_slice s) := fun s =>
    (measurableSet_positiveOctant m).inter
      (measurableSet_le (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j)
        measurable_const)
  let F : ℝ × (Fin m → ℝ) → ℝ := fun q => Real.exp (-(q.1 - R) ^ 2 / (2 * τ ^ 2))
  have hsec_enn_pos : ∀ {s : ℝ} (hs : s ∈ Ioi R) (v : Fin m → ℝ),
      D.indicator (fun q => ENNReal.ofReal (F q)) (s, v) =
        (S_slice s).indicator (fun _ => ENNReal.ofReal (F (s, 0))) v := by
    intro s hs v; by_cases hv : v ∈ S_slice s
    · rw [Set.indicator_of_mem (⟨hs, hv.1, hv.2⟩ : (s, v) ∈ D), Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem (fun h : (s, v) ∈ D => hv ⟨h.2.1, h.2.2⟩),
        Set.indicator_of_notMem hv]
  have hsec_enn_neg : ∀ {s : ℝ} (hs : s ∉ Ioi R) (v : Fin m → ℝ),
      D.indicator (fun q => ENNReal.ofReal (F q)) (s, v) = 0 := fun {s} hs v =>
    Set.indicator_of_notMem (fun h : (s, v) ∈ D => hs h.1) _
  have hsec_real_pos : ∀ {s : ℝ} (hs : s ∈ Ioi R) (v : Fin m → ℝ),
      D.indicator F (s, v) = (S_slice s).indicator (fun _ => F (s, 0)) v := by
    intro s hs v; by_cases hv : v ∈ S_slice s
    · rw [Set.indicator_of_mem (⟨hs, hv.1, hv.2⟩ : (s, v) ∈ D), Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem (fun h : (s, v) ∈ D => hv ⟨h.2.1, h.2.2⟩),
        Set.indicator_of_notMem hv]
  have hsec_real_neg : ∀ {s : ℝ} (hs : s ∉ Ioi R) (v : Fin m → ℝ),
      D.indicator F (s, v) = 0 := fun {s} hs v =>
    Set.indicator_of_notMem (fun h : (s, v) ∈ D => hs h.1) _
  have hint_D : IntegrableOn F D (volume.prod volume) := by
    refine ⟨(by dsimp [F]; fun_prop : Measurable F).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator hD_meas]
    simp_rw [fun q : ℝ × (Fin m → ℝ) => Real.eNorm_eq_ofReal (by dsimp [F]; positivity : 0 ≤ F q)]
    rw [lintegral_prod]
    swap
    · exact ((ENNReal.measurable_ofReal.comp
        (by dsimp [F]; fun_prop)).indicator hD_meas).aemeasurable
    have hinner : ∀ s : ℝ,
        (∫⁻ v : Fin m → ℝ, D.indicator (fun q => ENNReal.ofReal (F q)) (s, v)) =
          (Ioi R).indicator (fun s => ENNReal.ofReal (((Nat.factorial m : ℝ))⁻¹ *
            (s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2))))) s := by
      intro s; by_cases hs : s ∈ Ioi R
      · rw [Set.indicator_of_mem hs]; simp_rw [hsec_enn_pos hs]
        rw [lintegral_indicator (hS_meas s), lintegral_const, Measure.restrict_apply_univ]
        have hs0 : 0 ≤ s := hR.trans (Set.mem_Ioi.mp hs).le
        have hvol_lt : volume (S_slice s) < ⊤ := by
          refine lt_of_le_of_lt (measure_mono fun v hv => ?_) (lpBall_volume_lt_top zero_lt_one 0 s)
          rw [mem_lpBall_iff, sub_zero, lpNorm_one,
            Finset.sum_congr rfl fun j _ => abs_of_nonneg (hv.1 j)]
          exact hv.2
        rw [← ENNReal.ofReal_toReal hvol_lt.ne, volume_simplex_le m hs0,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [F]; ring
      · rw [Set.indicator_of_notMem hs]; simp_rw [hsec_enn_neg hs]; exact lintegral_zero
    simp_rw [hinner]
    have h1d_enorm := ((integrableOn_Ioi_pow_mul_exp_neg_sub_sq m hR hτ).const_mul
      ((Nat.factorial m : ℝ))⁻¹).2
    rw [hasFiniteIntegral_iff_eNorm] at h1d_enorm
    have hcongr : (∫⁻ s : ℝ, (Ioi R).indicator (fun s => ENNReal.ofReal
        (((Nat.factorial m : ℝ))⁻¹ * (s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2))))) s) =
        ∫⁻ s in Ioi R, ‖((Nat.factorial m : ℝ))⁻¹ *
          (s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2)))‖ₑ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Ioi R
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
        have hs0 : 0 ≤ s := hR.trans (Set.mem_Ioi.mp hs).le
        exact (Real.eNorm_eq_ofReal (by positivity)).symm
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
    rw [hcongr]; exact h1d_enorm
  have hmeas_dom : MeasurableSet ((lpBall (m + 1) 1 0 R)ᶜ ∩ positiveOctant (m + 1)) :=
    (measurableSet_lpBall (m + 1) 1 0 R).compl.inter (measurableSet_positiveOctant (m + 1))
  have hfun_eq : ∀ w : Fin (m + 1) → ℝ,
      F (Ψ w) = Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * τ ^ 2)) := fun w => by
    dsimp [F]; rw [hΨ_fst w]
  refine ⟨by rw [← hpre]; exact ((hemp.integrableOn_comp_preimage Ψ.measurableEmbedding).mpr
    hint_D).congr_fun (fun w _ => hfun_eq w) (hD_meas.preimage Ψ.measurable), ?_⟩
  have h_eval : ∫ q in D, F q ∂(volume.prod volume) =
      ((Nat.factorial m : ℝ))⁻¹ *
        ∫ s in Ioi R, s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2)) := by
    rw [← integral_indicator hD_meas, integral_prod _ (hint_D.integrable_indicator hD_meas)]
    have hinner : ∀ s : ℝ,
        (∫ v : Fin m → ℝ, D.indicator F (s, v)) =
          (Ioi R).indicator (fun s => ((Nat.factorial m : ℝ))⁻¹ *
            (s ^ m * Real.exp (-(s - R) ^ 2 / (2 * τ ^ 2)))) s := by
      intro s; by_cases hs : s ∈ Ioi R
      · rw [Set.indicator_of_mem hs]; simp_rw [hsec_real_pos hs]
        rw [integral_indicator (hS_meas s), setIntegral_const, Measure.real, smul_eq_mul,
          volume_simplex_le m (hR.trans (Set.mem_Ioi.mp hs).le)]
        dsimp [F]; ring
      · rw [Set.indicator_of_notMem hs]; simp_rw [hsec_real_neg hs]; exact integral_zero _ _
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul]
  rw [setIntegral_congr_fun hmeas_dom (fun w _ => (hfun_eq w).symm), ← hpre,
    hemp.setIntegral_preimage_emb Ψ.measurableEmbedding F D, h_eval]

private lemma measurable_ballSup_gaussian {d : ℕ} {R σ : ℝ} (hR : 0 ≤ R) :
    Measurable
      (fun w : Fin d → ℝ => ⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1)) := by
  have : Nonempty (lpBall d 1 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (lpBall d 1 0 R)
  have heq : (fun w : Fin d → ℝ => ⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1)) =
      fun w => ⨆ n : ℕ, isotropicGaussianDensity d σ (w - (u n).1) := by
    ext w
    let f : lpBall d 1 0 R → ℝ := fun x => isotropicGaussianDensity d σ (w - x.1)
    have hcont : Continuous f := by
      let g : (Fin d → ℝ) → ℝ := fun y => isotropicGaussianDensity d σ (w - y)
      exact (by simp_rw [g, isotropicGaussianDensity_apply]; fun_prop : Continuous g).comp
        continuous_subtype_val
    let M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
    have hf_le : ∀ x : lpBall d 1 0 R, f x ≤ M := by
      intro x; dsimp [f, M]
      refine mul_le_of_le_one_right
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * σ ^ 2) _)
        (Real.exp_le_one_iff.mpr ?_)
      exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by positivity))
    have hbdd : BddAbove (Set.range f) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hf_le x⟩
    have hbdd_n : BddAbove (Set.range fun n : ℕ => f (u n)) :=
      ⟨M, by rintro _ ⟨n, rfl⟩; exact hf_le (u n)⟩
    refine le_antisymm (ciSup_le fun x => ?_) (ciSup_le fun n => le_ciSup hbdd (u n))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := Metric.mem_closure_iff.mp (hu x) δ hδ
    have hclose : |f (u n) - f x| < ε := hdist (by rwa [dist_comm])
    exact (by linarith [(abs_lt.mp hclose).1] : f x ≤ f (u n) + ε).trans
      (add_le_add_left (le_ciSup hbdd_n n) ε)
  rw [heq]; refine Measurable.iSup fun n => ?_; simp_rw [isotropicGaussianDensity_apply]; fun_prop

/-- Integrability of the Gaussian ball supremum on $\overline{\mathcal{B}_1^d}(0, R)$ for
$d \ge 1$. -/
theorem integrableOn_ballSup_gaussian_l1_compl {d : ℕ} (hd : 1 ≤ d) {R σ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 < σ) :
    IntegrableOn (fun w => ⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1))
      (lpBall d 1 0 R)ᶜ volume := by
  refine integrableOn_compl_of_posOctant (isCoordSignInvariant_isotropicGaussianDensity d σ) ?_
  have hτ : 0 < σ * Real.sqrt d := mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  have hdom := (integral_posOctant_exp_neg_sum_sub_sq hd hR hτ).1.const_mul
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2))
  refine hdom.mono' (measurable_ballSup_gaussian hR).aestronglyMeasurable ?_
  have hmeas_dom : MeasurableSet ((lpBall d 1 0 R)ᶜ ∩ positiveOctant d) :=
    (measurableSet_lpBall d 1 0 R).compl.inter (measurableSet_positiveOctant d)
  filter_upwards [ae_restrict_mem hmeas_dom] with w hw
  have hnonneg : 0 ≤ ⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1) := by
    have : Nonempty (lpBall d 1 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
    have hbdd : BddAbove
        (Set.range fun x : lpBall d 1 0 R => isotropicGaussianDensity d σ (w - x.1)) :=
      ⟨isotropicGaussianDensity d σ 0,
        by rintro _ ⟨x, rfl⟩; exact isMaximizedAtZero_isotropicGaussianDensity d σ _⟩
    exact (isotropicGaussianDensity_nonneg d σ _).trans (le_ciSup hbdd ⟨0, self_mem_lpBall hR⟩)
  rw [Real.norm_of_nonneg hnonneg]
  have hle := ballSup_gaussian_le hd hR hσ hw
  have hsq : 2 * (σ * Real.sqrt d) ^ 2 = 2 * d * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  rwa [hsq]

/-- Positive-octant Gaussian $L_1$ leakage integral bound (`main.tex:874`). -/
theorem posOctantBallLeakageIntegral_gaussian_l1_le {d : ℕ} (hd : 1 ≤ d) {R σ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 < σ) :
    posOctantBallLeakageIntegral d 1 (isotropicGaussianDensity d σ) R ≤
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * ((Nat.factorial (d - 1) : ℝ))⁻¹ *
        ((σ * Real.sqrt (2 * d)) * ∑ i ∈ Finset.range d,
          (Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i) * (σ * Real.sqrt (2 * d)) ^ i *
            (Real.Gamma (((i : ℝ) + 1) / 2) / 2)) := by
  have hτ : 0 < σ * Real.sqrt d := mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  have hmeas_dom : MeasurableSet ((lpBall d 1 0 R)ᶜ ∩ positiveOctant d) :=
    (measurableSet_lpBall d 1 0 R).compl.inter (measurableSet_positiveOctant d)
  have hint_lhs : IntegrableOn
      (fun w => ⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1))
      ((lpBall d 1 0 R)ᶜ ∩ positiveOctant d) volume :=
    (integrableOn_ballSup_gaussian_l1_compl hd hR hσ).mono_set Set.inter_subset_left
  have hsq : ∀ w : Fin d → ℝ,
      Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * d * σ ^ 2)) =
        Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * (σ * Real.sqrt d) ^ 2)) := fun w => by
    congr 2; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  have hint_rhs : IntegrableOn (fun w : Fin d → ℝ =>
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * d * σ ^ 2)))
      ((lpBall d 1 0 R)ᶜ ∩ positiveOctant d) volume := by
    simp_rw [hsq]
    exact (integral_posOctant_exp_neg_sum_sub_sq hd hR hτ).1.const_mul
      ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2))
  have hcongr_int : ∫ w in (lpBall d 1 0 R)ᶜ ∩ positiveOctant d,
      Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * d * σ ^ 2)) =
      ∫ w in (lpBall d 1 0 R)ᶜ ∩ positiveOctant d,
        Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * (σ * Real.sqrt d) ^ 2)) :=
    setIntegral_congr_fun hmeas_dom fun w _ => hsq w
  rw [posOctantBallLeakageIntegral_def]
  calc
    ∫ w in (lpBall d 1 0 R)ᶜ ∩ positiveOctant d,
        ⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1)
      ≤ ∫ w in (lpBall d 1 0 R)ᶜ ∩ positiveOctant d,
          (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
            Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * d * σ ^ 2)) :=
        setIntegral_mono_on hint_lhs hint_rhs hmeas_dom fun w hw => ballSup_gaussian_le hd hR hσ hw
    _ = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          ∫ w in (lpBall d 1 0 R)ᶜ ∩ positiveOctant d,
            Real.exp (-((∑ i, w i) - R) ^ 2 / (2 * (σ * Real.sqrt d) ^ 2)) := by
        rw [integral_const_mul ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)), hcongr_int]
    _ = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * ((Nat.factorial (d - 1) : ℝ))⁻¹ *
          ((σ * Real.sqrt (2 * d)) * ∑ i ∈ Finset.range d,
            (Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i) * (σ * Real.sqrt (2 * d)) ^ i *
              (Real.Gamma (((i : ℝ) + 1) / 2) / 2)) := by
        rw [(integral_posOctant_exp_neg_sum_sub_sq hd hR hτ).2,
          integral_Ioi_pow_mul_exp_neg_sub_sq (d - 1) (R := R) hτ, Nat.sub_add_cancel hd]
        have hsqrt : (σ * Real.sqrt d) * Real.sqrt 2 = σ * Real.sqrt (2 * d) := by
          rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg d), mul_comm (d : ℝ) 2]
        rw [hsqrt]; ring

/-- Gaussian $L_1$ leakage integral bound valid for all $R \ge 0$ (`main.tex:876`). -/
theorem ballLeakageIntegral_gaussian_l1_le_of_nonneg {d : ℕ} (hd : 1 ≤ d) {R σ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 < σ) :
    ballLeakageIntegral d 1 (isotropicGaussianDensity d σ) R ≤
      2 ^ (d - 1) * (σ * Real.sqrt (2 * d)) /
        ((2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) * (Nat.factorial (d - 1) : ℝ)) *
        ∑ i ∈ Finset.range d,
          (Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i) * (σ * Real.sqrt (2 * d)) ^ i *
            Real.Gamma (((i : ℝ) + 1) / 2) := by
  rw [ballLeakageIntegral_eq_two_pow_mul_posOctant d 1 R
    (isCoordSignInvariant_isotropicGaussianDensity d σ)
    (integrableOn_ballSup_gaussian_l1_compl hd hR hσ)]
  refine (mul_le_mul_of_nonneg_left
    (posOctantBallLeakageIntegral_gaussian_l1_le hd hR hσ) (by positivity)).trans_eq ?_
  have hpow2 : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  have hrpow : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) =
      ((2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2))⁻¹ := by rw [neg_div, Real.rpow_neg (by positivity)]
  have hsum : ∑ i ∈ Finset.range d,
      (Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i) * (σ * Real.sqrt (2 * d)) ^ i *
        (Real.Gamma (((i : ℝ) + 1) / 2) / 2) =
      (∑ i ∈ Finset.range d,
        (Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i) * (σ * Real.sqrt (2 * d)) ^ i *
          Real.Gamma (((i : ℝ) + 1) / 2)) / 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hpow2, hrpow, hsum]; ring

/-- Gaussian $L_1$ leakage integral bound in ratio form for $R > 0$ (`main.tex:553`, `876`). -/
theorem ballLeakageIntegral_gaussian_l1_le {d : ℕ} (hd : 1 ≤ d) {R σ : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) :
    ballLeakageIntegral d 1 (isotropicGaussianDensity d σ) R ≤
      (2 * R) ^ (d - 1) * (σ * Real.sqrt (2 * d)) /
        ((2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) * (Nat.factorial (d - 1) : ℝ)) *
        ∑ i ∈ Finset.range d,
          (Nat.choose (d - 1) i : ℝ) * (σ * Real.sqrt (2 * d) / R) ^ i *
            Real.Gamma (((i : ℝ) + 1) / 2) := by
  refine (ballLeakageIntegral_gaussian_l1_le_of_nonneg hd hR.le hσ).trans_eq ?_
  rw [mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, Finset.mul_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
  have hR_split : R ^ (d - 1) = R ^ (d - 1 - i) * R ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  rw [hR_split, div_pow]; field_simp [hR.ne']

/-- **Theorem 9 step bound for $R \ge 0$ (Eq. (45), `main.tex:553`)**:
generalizes the Gaussian $L_1$ single-step bound to all $R \ge 0$ without division by $R$. -/
theorem l1GaussianStepTerm_le_of_nonneg {d : ℕ} (hd : 1 ≤ d) {R σ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 < σ) :
    isotropicGaussianDensity d σ 0 * lpBallVolume d 1 R +
      ballLeakageIntegral d 1 (isotropicGaussianDensity d σ) R ≤
      lpBallVolume d 1 R / (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) +
        2 ^ (d - 1) * (σ * Real.sqrt (2 * d)) /
          ((2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) * (Nat.factorial (d - 1) : ℝ)) *
          ∑ i ∈ Finset.range d,
            (Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i) * (σ * Real.sqrt (2 * d)) ^ i *
              Real.Gamma (((i : ℝ) + 1) / 2) := by
  rw [isotropicGaussianDensity_zero, neg_div, Real.rpow_neg (by positivity), inv_mul_eq_div]
  gcongr; exact ballLeakageIntegral_gaussian_l1_le_of_nonneg hd hR hσ

/-- **Theorem 9 step bound (Eq. (45), `main.tex:553`)**:
$g_\sigma(0) V_1(d, R) + h(d, 1, g_\sigma, R) \le \frac{V_1(d, R)}{(2\pi\sigma^2)^{d/2}} +
\frac{(2R)^{d-1}(\sigma\sqrt{2d})}{(2\pi\sigma^2)^{d/2}(d-1)!}
\sum_{i=0}^{d-1} \binom{d-1}{i} \left(\frac{\sigma\sqrt{2d}}{R}\right)^i
\Gamma\left(\frac{i+1}{2}\right)$ for $d \ge 1$ and $R > 0$. -/
theorem l1GaussianStepTerm_le {d : ℕ} (hd : 1 ≤ d) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    isotropicGaussianDensity d σ 0 * lpBallVolume d 1 R +
      ballLeakageIntegral d 1 (isotropicGaussianDensity d σ) R ≤
      lpBallVolume d 1 R / (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) +
        (2 * R) ^ (d - 1) * (σ * Real.sqrt (2 * d)) /
          ((2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) * (Nat.factorial (d - 1) : ℝ)) *
          ∑ i ∈ Finset.range d,
            (Nat.choose (d - 1) i : ℝ) * (σ * Real.sqrt (2 * d) / R) ^ i *
              Real.Gamma (((i : ℝ) + 1) / 2) := by
  rw [isotropicGaussianDensity_zero, neg_div, Real.rpow_neg (by positivity), inv_mul_eq_div]
  gcongr; exact ballLeakageIntegral_gaussian_l1_le hd hR hσ

end Papers.arxiv_2302_14518
