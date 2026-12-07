module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Moharrer, Khashayar Kamran, Edmund
   Yeh, Stratis Ioannidis, "Robust Regression via Model Based Methods", arXiv:2106.10759 (v1),
   https://arxiv.org/abs/2106.10759. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10759.SadmBounds
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Counterexamples to Discrepant OADM and SADM Bounds

This module constructs explicit canonical-carrier counterexamples verifying the source statement
discrepancies identified in `arXiv:2106.10759v1` (`main.tex` and `suppl.tex`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10759.feasBound_suppl_counterexample`: refutes the literal feasibility
  sum bound `` (`suppl.tex`, lines 62--64).
- `Papers.arxiv_2106_10759.tail_suppl_step_counterexample`: exhibits the step-level event
  probability discrepancy between $P(\frac{1}{T}\sum_{t=1}^T \delta_t \ge M/\sqrt{T})$ and
  $P(\sum_{t=1}^T \delta_t \ge M\sigma\sqrt{T})$ (`suppl.tex`, lines 180--181).
- `Papers.arxiv_2106_10759.optBound_k1_algebraic_counterexample`: refutes the algebraic
  equivalence claim for $k_1$ (`suppl.tex`, lines 183--188).
- `Papers.arxiv_2106_10759.tail_suppl_counterexample`: refutes the literal sub-Gaussian tail
  bound `` (`suppl.tex`, line 179).
- `Papers.arxiv_2106_10759.oadm_opt_bound_counterexample`: refutes the literal high-probability
  bound `` (`main.tex`, line 580) under ``.
- `Papers.arxiv_2106_10759.scaledDual_oadm_regret_counterexample`: refutes Lemma 1
  (``, `suppl.tex`, lines 58--61) under the literal scaled dual update
  `` (`(10c)`, `main.tex`, line 484) with time-varying $\rho_t = \beta(t+1)$.
-/

public section

namespace Papers.arxiv_2106_10759

open MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### One-Dimensional Euclidean, Calculus, and OADM Step Helpers -/

private lemma ext_fin1 {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  ext i; fin_cases i; exact h

private lemma norm_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_sq_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [norm_fin1, sq_abs]

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma lpNorm_one_fin1 (u : EuclideanSpace ℝ (Fin 1)) : lpNorm 1 u = |u 0| := by
  rw [lpNorm_one_eq_sum]; simp

private lemma mem_closedBall_fin1_iff (c u : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    u ∈ Metric.closedBall c r ↔ |u 0 - c 0| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, norm_fin1, PiLp.sub_apply]

private lemma diam_closedBall_fin1 (c : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (Metric.closedBall c r) = 2 * r := by
  refine le_antisymm (Metric.diam_closedBall hr) ?_
  let u : EuclideanSpace ℝ (Fin 1) := c - WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  let v : EuclideanSpace ℝ (Fin 1) := c + WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  have hu : u ∈ Metric.closedBall c r := by
    rw [mem_closedBall_fin1_iff]; simp [u, PiLp.sub_apply, abs_of_nonneg hr]
  have hv : v ∈ Metric.closedBall c r := by
    rw [mem_closedBall_fin1_iff]; simp [v, PiLp.add_apply, abs_of_nonneg hr]
  have huv : dist u v = 2 * r := by
    rw [dist_eq_norm, norm_fin1, PiLp.sub_apply, show u 0 - v 0 = -(2 * r) by
      simp [u, v, PiLp.sub_apply, PiLp.add_apply]; ring, abs_neg, abs_of_nonneg (by positivity)]
  exact huv ▸ Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hu hv

private lemma contDiff_affine_fin1 (k₁ k₂ : ℝ) :
    ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ k₁) + k₂ • θ) :=
  contDiff_const.add ((k₂ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).contDiff)

private lemma fderiv_affine_fin1 (k₁ k₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ k₁) + k₂ • θ') θ =
      k₂ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  simpa using (((hasFDerivAt_id (𝕜 := ℝ) θ).const_smul k₂).const_add
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ k₁))).fderiv

private lemma quadReg_props (c : EuclideanSpace ℝ (Fin 1)) {r α B L β : ℝ}
    (hα : 0 ≤ α) (hc : |c 0| + r ≤ B) (hβ : β = 2 * α) (hL : L = 2 * α * B) :
    let C := Metric.closedBall c r
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ α * ‖θ‖ ^ 2
    g 0 = 0 ∧ (∀ θ ∈ C, 0 ≤ g θ) ∧ ContinuousOn g C ∧ StrongConvexOn C β g ∧
      ∀ u ∈ C, ∀ v ∈ C, |g u - g v| ≤ L * ‖u - v‖ := by
  intro C g
  have hsc : StrongConvexOn C β g := by
    rw [hβ, strongConvexOn_iff_convex, show (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      g θ - (2 * α) / 2 * ‖θ‖ ^ 2) = fun _ ↦ 0 by ext θ; dsimp [g]; ring]
    exact convexOn_const 0 (convex_closedBall c r)
  refine ⟨by simp [g], fun θ _ ↦ by dsimp [g]; positivity,
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn, hsc, fun u hu v hv ↦ ?_⟩
  rw [mem_closedBall_fin1_iff] at hu hv
  have hb {w : EuclideanSpace ℝ (Fin 1)} (hw : |w 0 - c 0| ≤ r) : ‖w‖ ≤ B := by
    rw [norm_fin1]; have := abs_add_le (w 0 - c 0) (c 0); rw [sub_add_cancel] at this; linarith
  have hB : 0 ≤ B := (norm_nonneg u).trans (hb hu)
  rw [hL, show g u - g v = α * (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by dsimp [g]; ring, abs_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul (by nlinarith [hb hu, hb hv]) (abs_norm_sub_norm_le u v)
    (abs_nonneg _) (by positivity)

private lemma oadmStepTheta1_fin1_eq {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin 1))} {ρ γ μ A : ℝ}
    {θ₁Prev θ₂ lam r : EuclideanSpace ℝ (Fin 1)}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hf_cont : ContinuousOn f C) (hf_sc : StrongConvexOn C μ f)
    (hμ : 0 < μ + ρ + γ) (hA : 0 < A) (hr : r ∈ C)
    (hquad : ∀ w ∈ C, (A / 2) * (w 0 - r 0) ^ 2 ≤
      (f w + ⟪lam, w - θ₂⟫_ℝ + (ρ / 2) * ‖w - θ₂‖ ^ 2 + (γ / 2) * ‖w - θ₁Prev‖ ^ 2) -
        (f r + ⟪lam, r - θ₂⟫_ℝ + (ρ / 2) * ‖r - θ₂‖ ^ 2 + (γ / 2) * ‖r - θ₁Prev‖ ^ 2)) :
    oadmStepTheta1 f C ρ γ θ₁Prev θ₂ lam = r := by
  have hspec := oadmStepTheta1_spec hC_ne hC_closed hf_cont hf_sc hμ
    (θ₁Prev := θ₁Prev) (θ₂ := θ₂) (lam := lam)
  have hsq : (A / 2) * (oadmStepTheta1 f C ρ γ θ₁Prev θ₂ lam 0 - r 0) ^ 2 ≤ 0 := by
    linarith [hspec.2.1 r hr, hquad _ hspec.1]
  exact ext_fin1 (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hsq (half_pos hA)) (sq_nonneg _))))

private lemma oadmStepTheta2_fin1_eq {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin 1))} {ρ μ A : ℝ}
    {θ₁Next lam r : EuclideanSpace ℝ (Fin 1)}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C μ g)
    (hμ : 0 < μ + ρ) (hA : 0 < A) (hr : r ∈ C)
    (hquad : ∀ w ∈ C, (A / 2) * (w 0 - r 0) ^ 2 ≤
      (g w + ⟪lam, θ₁Next - w⟫_ℝ + (ρ / 2) * ‖θ₁Next - w‖ ^ 2) -
        (g r + ⟪lam, θ₁Next - r⟫_ℝ + (ρ / 2) * ‖θ₁Next - r‖ ^ 2)) :
    oadmStepTheta2 g C ρ θ₁Next lam = r := by
  have hspec := oadmStepTheta2_spec hC_ne hC_closed hg_cont hg_sc hμ
    (θ₁Next := θ₁Next) (lam := lam)
  have hsq : (A / 2) * (oadmStepTheta2 g C ρ θ₁Next lam 0 - r 0) ^ 2 ≤ 0 := by
    linarith [hspec.2.1 r hr, hquad _ hspec.1]
  exact ext_fin1 (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hsq (half_pos hA)) (sq_nonneg _))))

/-! ### Product-Measure and Numerical Helpers -/

private lemma infinitePi_uniform_fin_range_eq (n : ℕ) [NeZero n] (T : ℕ) (a : ℕ → Fin n) :
    (Measure.infinitePi
        (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))).real
        {ω : ℕ → Fin n | ∀ t ∈ Finset.range T, ω t = a t} =
      (1 / (n : ℝ)) ^ T := by
  have hset : {ω : ℕ → Fin n | ∀ t ∈ Finset.range T, ω t = a t} =
      (Finset.range T : Set ℕ).pi (fun t ↦ ({a t} : Set (Fin n))) := by
    ext ω; simp [Set.mem_pi]
  rw [hset, measureReal_def, Measure.infinitePi_pi _
    (fun t _ ↦ measurableSet_singleton (a t))]
  simp only [Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ↓reduceIte,
    Finset.card_univ, Fintype.card_fin, Finset.prod_const, Finset.card_range,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private lemma exp_neg_nine_lt : Real.exp (-9) < 1 / 512 := by
  have hp := pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : 9 ≠ 0)
  rw [← Real.exp_nat_mul] at hp; norm_num at hp
  rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hp)

private lemma log_two_gt : (9 : ℝ) / 13 < Real.log 2 := by
  have hlt := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 2.7183)
    (Real.exp_pos 1).le (by norm_num : 9 ≠ 0)
  rw [← Real.exp_nat_mul] at hlt; norm_num at hlt
  have hlog := Real.log_lt_log (Real.exp_pos 9) (by linarith : Real.exp 9 < (2 : ℝ) ^ 13)
  rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; linarith

private lemma log_lt_of_pow_lt {a : ℝ} {k m : ℕ} (ha : 0 < a) (hk : 0 < k) (hm : m ≠ 0)
    (hle : a ^ k < (2.718 : ℝ) ^ m) : Real.log a < (m : ℝ) / k := by
  have hexp := pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9)
    (by norm_num : (0 : ℝ) ≤ 2.718) hm
  rw [← Real.exp_nat_mul] at hexp
  have hlog := Real.log_lt_log (by positivity) (hle.trans hexp)
  rw [Real.log_pow, Real.log_exp, mul_comm] at hlog
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hk)).mpr (by simpa [mul_comm] using hlog)

private lemma log_three_lt : Real.log 3 < 1.1 := by
  linarith [log_lt_of_pow_lt (a := 3) (k := 10) (m := 11) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]

private lemma log_four_lt : Real.log 4 < 1.4 := by
  linarith [log_lt_of_pow_lt (a := 4) (k := 5) (m := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]

private lemma log_six_lt : Real.log 6 < 1.8 := by
  linarith [log_lt_of_pow_lt (a := 6) (k := 5) (m := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]

private lemma sqrt_three_gt : (1.7 : ℝ) < Real.sqrt 3 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

/-! ### Counterexample 1: Literal Feasibility Bound `` (`suppl.tex:62-64`) -/

private noncomputable def feasF (θ x_pt : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1050 : ℝ) * (30 + x_pt 0 * θ 0))

private noncomputable def feasX : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (-1 : ℝ) else (1 : ℝ))

private lemma feasF_eq_affine (x_pt : EuclideanSpace ℝ (Fin 1)) :
    (fun θ ↦ feasF θ x_pt) =
      fun θ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 31500) + (1050 * x_pt 0) • θ := by
  ext θ i; fin_cases i; simp [feasF]; ring

private lemma feas_sadmSampleObj_eq {s : ℝ} (hs : |s| = 1) {w : EuclideanSpace ℝ (Fin 1)}
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 30) :
    sadmSampleObj 1 1 feasF 0 (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) w =
      1050 * (30 + s * w 0) + (1 / 2) * (w 0) ^ 2 := by
  rw [mem_closedBall_fin1_iff] at hw; simp only [PiLp.zero_apply, sub_zero] at hw
  have hlin : fderiv ℝ (fun θ' ↦ feasF θ' (WithLp.toLp 2 (fun _ : Fin 1 ↦ s))) 0 =
      (1050 * s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [feasF_eq_affine]; simpa using fderiv_affine_fin1 31500 (1050 * s) 0
  have harg : (feasF 0 (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) +
      (1050 * s) • w) 0 = 1050 * (30 + s * w 0) := by simp [feasF]; ring
  have hpos : 0 ≤ 1050 * (30 + s * w 0) := by
    have hsw : |s * w 0| ≤ 30 := by rw [abs_mul, hs, one_mul]; exact hw
    nlinarith [neg_abs_le (s * w 0)]
  rw [sadmSampleObj_apply, linearizedSampleLoss_apply, sub_zero, hlin]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  rw [lpNorm_one_fin1, harg, abs_of_nonneg hpos, norm_sq_fin1]

private lemma feas_iterates :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 30
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (3 / 2 : ℝ) * ‖θ‖ ^ 2
    let idx : ℕ → Fin 2 := fun t ↦ ⟨t % 2, Nat.mod_lt t (by norm_num)⟩
    let θ₁ := sadmTheta1 1 1 3 feasF 0 feasX g C idx
    let θ₂ := sadmTheta2 1 1 3 feasF 0 feasX g C idx
    let lam := oadmLam 1 3 (fun s ↦ sadmSampleObj 1 1 feasF 0 (feasX (idx s))) g C
    θ₁ 1 = WithLp.toLp 2 (fun _ ↦ 30) ∧ θ₁ 2 = WithLp.toLp 2 (fun _ ↦ -30) ∧
    θ₁ 3 = WithLp.toLp 2 (fun _ ↦ 30) ∧ θ₁ 4 = WithLp.toLp 2 (fun _ ↦ -30) ∧
    θ₁ 5 = WithLp.toLp 2 (fun _ ↦ 30) ∧ θ₂ 0 = WithLp.toLp 2 (fun _ ↦ 0) ∧
    θ₂ 1 = WithLp.toLp 2 (fun _ ↦ 15) ∧ θ₂ 2 = WithLp.toLp 2 (fun _ ↦ -15) ∧
    θ₂ 3 = WithLp.toLp 2 (fun _ ↦ 75 / 4) ∧ θ₂ 4 = WithLp.toLp 2 (fun _ ↦ -81 / 4) ∧
    θ₂ 5 = WithLp.toLp 2 (fun _ ↦ 173 / 8) ∧ lam 0 = WithLp.toLp 2 (fun _ ↦ 0) ∧
    lam 1 = WithLp.toLp 2 (fun _ ↦ 45) ∧ lam 2 = WithLp.toLp 2 (fun _ ↦ -45) ∧
    lam 3 = WithLp.toLp 2 (fun _ ↦ 225 / 4) ∧ lam 4 = WithLp.toLp 2 (fun _ ↦ -243 / 4) := by
  intro C g idx θ₁ θ₂ lam
  have h0C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by simp [C]
  have hg := quadReg_props (0 : EuclideanSpace ℝ (Fin 1)) (r := 30) (α := 3 / 2)
    (B := 30) (L := 90) (β := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have step1 : ∀ (t : ℕ) {r0 r1 r2 rL : ℝ}, |r0| ≤ 30 →
      θ₁ t = WithLp.toLp 2 (fun _ ↦ r1) → θ₂ t = WithLp.toLp 2 (fun _ ↦ r2) →
      lam t = WithLp.toLp 2 (fun _ ↦ rL) →
      (∀ w0 : ℝ, -30 ≤ w0 → w0 ≤ 30 →
        0 ≤ ((4 * (t : ℝ) + 5) * r0 + (1050 * (if t % 2 = 0 then (-1 : ℝ) else 1) + rL -
          3 * ((t : ℝ) + 1) * r2 - ((t : ℝ) + 1) * r1)) * (w0 - r0)) →
      θ₁ (t + 1) = WithLp.toLp 2 (fun _ ↦ r0) := by
    intro t r0 r1 r2 rL hr h1 h2 hL hgrad
    let s : ℝ := if t % 2 = 0 then (-1 : ℝ) else 1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hxs : feasX (idx t) = WithLp.toLp 2 (fun _ ↦ s) := by
      ext i; fin_cases i; simp [feasX, idx, s, Fin.ext_iff]
    have hrC : WithLp.toLp 2 (fun _ : Fin 1 ↦ r0) ∈ C := by
      rw [mem_closedBall_fin1_iff]; simpa using hr
    dsimp only [θ₁] at h1 ⊢; dsimp only [θ₂] at h2; dsimp only [lam] at hL
    rw [sadmTheta1_eq_oadmTheta1, oadmTheta1_succ, ← sadmTheta1_eq_oadmTheta1,
      ← sadmTheta2_eq_oadmTheta2, h1, h2, hL, hxs]
    refine oadmStepTheta1_fin1_eq ⟨0, h0C⟩ Metric.isClosed_closedBall
      (continuous_sadmSampleObj le_rfl 1 feasF 0 _).continuousOn
      (strongConvexOn_sadmSampleObj le_rfl 1 feasF 0 _ (convex_closedBall 0 30))
      (by positivity) (by positivity : 0 < 4 * (t : ℝ) + 5) hrC fun w hw ↦ ?_
    have hw_bnd : -30 ≤ w 0 ∧ w 0 ≤ 30 := by
      rw [mem_closedBall_fin1_iff] at hw; simp only [PiLp.zero_apply, sub_zero] at hw
      exact abs_le.mp hw
    have hg0 := hgrad (w 0) hw_bnd.1 hw_bnd.2
    rw [inner_fin1, inner_fin1, norm_sq_fin1, norm_sq_fin1, norm_sq_fin1, norm_sq_fin1,
      feas_sadmSampleObj_eq hs_abs hw, feas_sadmSampleObj_eq hs_abs hrC]
    simp only [PiLp.sub_apply]; dsimp [s] at hg0; nlinarith
  have step2 : ∀ (t : ℕ) {r0 r1 rL : ℝ}, |r0| ≤ 30 →
      θ₁ (t + 1) = WithLp.toLp 2 (fun _ ↦ r1) → lam t = WithLp.toLp 2 (fun _ ↦ rL) →
      r0 = (rL + 3 * ((t : ℝ) + 1) * r1) / (3 + 3 * ((t : ℝ) + 1)) →
      θ₂ (t + 1) = WithLp.toLp 2 (fun _ ↦ r0) := by
    intro t r0 r1 rL hr h1 hL heq
    have hrC : WithLp.toLp 2 (fun _ : Fin 1 ↦ r0) ∈ C := by
      rw [mem_closedBall_fin1_iff]; simpa using hr
    dsimp only [θ₂]; dsimp only [θ₁] at h1; dsimp only [lam] at hL
    rw [sadmTheta2_eq_oadmTheta2, oadmTheta2_succ, ← sadmTheta1_eq_oadmTheta1, h1, hL]
    refine oadmStepTheta2_fin1_eq ⟨0, h0C⟩ Metric.isClosed_closedBall hg.2.2.1 hg.2.2.2.1
      (by positivity) (by positivity : 0 < 3 + 3 * ((t : ℝ) + 1)) hrC fun w _ ↦ ?_
    have hzero : (3 + 3 * ((t : ℝ) + 1)) * r0 - (rL + 3 * ((t : ℝ) + 1) * r1) = 0 := by
      rw [heq, mul_div_cancel₀ _ (by positivity), sub_self]
    have hmul0 : ((3 + 3 * ((t : ℝ) + 1)) * r0 - (rL + 3 * ((t : ℝ) + 1) * r1)) *
        (w 0 - r0) = 0 := by rw [hzero, zero_mul]
    dsimp only [g]
    rw [inner_fin1, inner_fin1, norm_sq_fin1, norm_sq_fin1, norm_sq_fin1, norm_sq_fin1]
    simp only [PiLp.sub_apply]
    linarith [hmul0, show (3 + 3 * ((t : ℝ) + 1)) / 2 * (w 0 - r0) ^ 2 =
      (3 / 2 * (w 0) ^ 2 + rL * (r1 - w 0) + 3 * ((t : ℝ) + 1) / 2 * (r1 - w 0) ^ 2) -
        (3 / 2 * r0 ^ 2 + rL * (r1 - r0) + 3 * ((t : ℝ) + 1) / 2 * (r1 - r0) ^ 2) -
        ((3 + 3 * ((t : ℝ) + 1)) * r0 - (rL + 3 * ((t : ℝ) + 1) * r1)) * (w 0 - r0) by ring]
  have stepL : ∀ (t : ℕ) {r0 r1 r2 rL : ℝ},
      θ₁ (t + 1) = WithLp.toLp 2 (fun _ ↦ r1) → θ₂ (t + 1) = WithLp.toLp 2 (fun _ ↦ r2) →
      lam t = WithLp.toLp 2 (fun _ ↦ rL) → r0 = rL + 3 * ((t : ℝ) + 1) * (r1 - r2) →
      lam (t + 1) = WithLp.toLp 2 (fun _ ↦ r0) := by
    intro t r0 r1 r2 rL h1 h2 hL heq
    dsimp only [lam] at hL ⊢; dsimp only [θ₁] at h1; dsimp only [θ₂] at h2
    rw [oadmLam_succ, oadmStepLam_def, ← sadmTheta1_eq_oadmTheta1, ← sadmTheta2_eq_oadmTheta2,
      h1, h2, hL]
    exact ext_fin1 (by simp [PiLp.add_apply, PiLp.sub_apply, heq])
  have h0v : (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 (fun _ ↦ (0 : ℝ)) := ext_fin1 rfl
  have hθ₁0 : θ₁ 0 = WithLp.toLp 2 (fun _ ↦ 0) := by
    dsimp [θ₁]; rw [sadmTheta1_eq_oadmTheta1, oadmTheta1_zero, h0v]
  have hθ₂0 : θ₂ 0 = WithLp.toLp 2 (fun _ ↦ 0) := by
    dsimp [θ₂]; rw [sadmTheta2_eq_oadmTheta2, oadmTheta2_zero, h0v]
  have hlam0 : lam 0 = WithLp.toLp 2 (fun _ ↦ 0) := by dsimp [lam]; rw [oadmLam_zero, h0v]
  have hθ₁1 : θ₁ 1 = WithLp.toLp 2 (fun _ ↦ 30) :=
    step1 0 (by norm_num) hθ₁0 hθ₂0 hlam0 fun w0 _ _ ↦ by norm_num; nlinarith
  have hθ₂1 : θ₂ 1 = WithLp.toLp 2 (fun _ ↦ 15) := step2 0 (by norm_num) hθ₁1 hlam0 (by norm_num)
  have hlam1 : lam 1 = WithLp.toLp 2 (fun _ ↦ 45) := stepL 0 hθ₁1 hθ₂1 hlam0 (by norm_num)
  have hθ₁2 : θ₁ 2 = WithLp.toLp 2 (fun _ ↦ -30) :=
    step1 1 (by norm_num) hθ₁1 hθ₂1 hlam1 fun w0 _ _ ↦ by norm_num; nlinarith
  have hθ₂2 : θ₂ 2 = WithLp.toLp 2 (fun _ ↦ -15) := step2 1 (by norm_num) hθ₁2 hlam1 (by norm_num)
  have hlam2 : lam 2 = WithLp.toLp 2 (fun _ ↦ -45) := stepL 1 hθ₁2 hθ₂2 hlam1 (by norm_num)
  have hθ₁3 : θ₁ 3 = WithLp.toLp 2 (fun _ ↦ 30) :=
    step1 2 (by norm_num) hθ₁2 hθ₂2 hlam2 fun w0 _ _ ↦ by norm_num; nlinarith
  have hθ₂3 : θ₂ 3 = WithLp.toLp 2 (fun _ ↦ 75 / 4) :=
    step2 2 (by norm_num) hθ₁3 hlam2 (by norm_num)
  have hlam3 : lam 3 = WithLp.toLp 2 (fun _ ↦ 225 / 4) := stepL 2 hθ₁3 hθ₂3 hlam2 (by norm_num)
  have hθ₁4 : θ₁ 4 = WithLp.toLp 2 (fun _ ↦ -30) :=
    step1 3 (by norm_num) hθ₁3 hθ₂3 hlam3 fun w0 _ _ ↦ by norm_num; nlinarith
  have hθ₂4 : θ₂ 4 = WithLp.toLp 2 (fun _ ↦ -81 / 4) :=
    step2 3 (by norm_num) hθ₁4 hlam3 (by norm_num)
  have hlam4 : lam 4 = WithLp.toLp 2 (fun _ ↦ -243 / 4) := stepL 3 hθ₁4 hθ₂4 hlam3 (by norm_num)
  have hθ₁5 : θ₁ 5 = WithLp.toLp 2 (fun _ ↦ 30) :=
    step1 4 (by norm_num) hθ₁4 hθ₂4 hlam4 fun w0 _ _ ↦ by norm_num; nlinarith
  have hθ₂5 : θ₂ 5 = WithLp.toLp 2 (fun _ ↦ 173 / 8) :=
    step2 4 (by norm_num) hθ₁5 hlam4 (by norm_num)
  exact ⟨hθ₁1, hθ₁2, hθ₁3, hθ₁4, hθ₁5, hθ₂0, hθ₂1, hθ₂2, hθ₂3, hθ₂4, hθ₂5,
    hlam0, hlam1, hlam2, hlam3, hlam4⟩

/-- Explicit counterexample refuting the literal feasibility sum bound ``
(`suppl.tex`, lines 62--64) while satisfying every standing assumption on canonical
`EuclideanSpace` carriers. -/
theorem feasBound_suppl_counterexample :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 30
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (3 / 2 : ℝ) * ‖θ‖ ^ 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (-1 : ℝ) else (1 : ℝ))
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun θ x_pt ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1050 : ℝ) * (30 + x_pt 0 * θ 0))
    let θk : EuclideanSpace ℝ (Fin 1) := 0
    let θStar : EuclideanSpace ℝ (Fin 1) := 0
    let sampleIdx : ℕ → Fin 2 := fun t ↦ ⟨t % 2, Nat.mod_lt t (by norm_num)⟩
    let θ₁ := sadmTheta1 1 1 3 F θk x g C sampleIdx
    let θ₂ := sadmTheta2 1 1 3 F θk x g C sampleIdx
    let lam := oadmLam 1 3 (fun s ↦ sadmSampleObj 1 1 F θk (x (sampleIdx s))) g C
    (θk ∈ C ∧ Convex ℝ C ∧ IsClosed C ∧ Bornology.IsBounded C ∧ Metric.diam C = 60) ∧
    (g 0 = 0 ∧ (∀ θ ∈ C, 0 ≤ g θ) ∧ ContinuousOn g C ∧ StrongConvexOn C 3 g ∧
      ∀ u ∈ C, ∀ v ∈ C, |g u - g v| ≤ 90 * ‖u - v‖) ∧
    ((∀ i : Fin 2, ContDiff ℝ 1 (fun θ ↦ F θ (x i))) ∧
      (∀ i : Fin 2, ∀ θ ∈ C, |F θ (x i) 0| ≤ 63000) ∧
      (∀ i : Fin 2, ∀ θ ∈ C, |jacobianEntry F (x i) θ 0 0| ≤ 1050)) ∧
    (θStar ∈ C ∧ ∀ θ ∈ C, sadmAvgObj 1 1 F x θk θStar + g θStar ≤
      sadmAvgObj 1 1 F x θk θ + g θ) ∧
    (∀ t ∈ Finset.range 5, θ₁ (t + 1) 0 = (-1 : ℝ) ^ t * 30) ∧
    (θ₂ 1 0 = 15 ∧ θ₂ 2 0 = -15 ∧ θ₂ 3 0 = 75 / 4 ∧ θ₂ 4 0 = -81 / 4 ∧ θ₂ 5 0 = 173 / 8) ∧
    (∀ t ∈ Finset.range 5, lam t 0 = 3 * θ₂ t 0) ∧
    (∑ t ∈ Finset.range 5, (‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2) =
      200971 / 32) ∧
    ((2 / 3) * (Real.sqrt 1 * oadmLipConst 1 1 1 1050 + 1 * Metric.diam C + 90) *
        Real.log (5 + 1) + (1 + 1 / 3) * (Metric.diam C) ^ 2 <
      ∑ t ∈ Finset.range 5, (‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2)) := by
  intro C g x F θk θStar sampleIdx θ₁ θ₂ lam
  have hF : F = feasF := rfl
  have h0C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by simp [C]
  have hC_diam : Metric.diam C = 60 := by
    dsimp [C]; rw [diam_closedBall_fin1 _ (by norm_num : (0 : ℝ) ≤ 30)]; norm_num
  have hg := quadReg_props (0 : EuclideanSpace ℝ (Fin 1)) (r := 30) (α := 3 / 2)
    (B := 30) (L := 90) (β := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF_cd : ∀ i : Fin 2, ContDiff ℝ 1 (fun θ ↦ F θ (x i)) := fun i ↦ by
    rw [hF, feasF_eq_affine]; exact contDiff_affine_fin1 _ _
  have hF_bnd : ∀ i : Fin 2, ∀ θ ∈ C, |F θ (x i) 0| ≤ 63000 := by
    intro i θ hθ
    rw [mem_closedBall_fin1_iff] at hθ; simp only [PiLp.zero_apply, sub_zero] at hθ
    have hx : |x i 0| = 1 := by fin_cases i <;> simp [x]
    have hmul : |x i 0 * θ 0| ≤ 30 := by rw [abs_mul, hx, one_mul]; exact hθ
    have hadd : |30 + x i 0 * θ 0| ≤ 60 := by
      have := abs_add_le (30 : ℝ) (x i 0 * θ 0); linarith [show |(30 : ℝ)| = 30 by norm_num]
    rw [hF]; dsimp [feasF]; rw [WithLp.ofLp_toLp, abs_mul, abs_of_nonneg (by norm_num)]; linarith
  have hJac_bnd : ∀ i : Fin 2, ∀ θ ∈ C, |jacobianEntry F (x i) θ 0 0| ≤ 1050 := by
    intro i θ _
    have hf : fderiv ℝ (fun θ' ↦ F θ' (x i)) θ =
        (1050 * x i 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      rw [hF, feasF_eq_affine]; exact fderiv_affine_fin1 _ _ θ
    rw [jacobianEntry_def, hf]
    have hx : |x i 0| = 1 := by fin_cases i <;> simp [x]
    simp [abs_mul, hx]
  have hmin : ∀ θ ∈ C, sadmAvgObj 1 1 F x θk θStar + g θStar ≤
      sadmAvgObj 1 1 F x θk θ + g θ := fun θ hθ ↦ by
    have hx0 : x 0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by ext i; fin_cases i; rfl
    have hx1 : x 1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by ext i; fin_cases i; rfl
    have hs0 := feas_sadmSampleObj_eq (by norm_num : |(-1 : ℝ)| = 1) hθ
    have hs1 := feas_sadmSampleObj_eq (by norm_num : |(1 : ℝ)| = 1) hθ
    have hs0' := feas_sadmSampleObj_eq (by norm_num : |(-1 : ℝ)| = 1) h0C
    have hs1' := feas_sadmSampleObj_eq (by norm_num : |(1 : ℝ)| = 1) h0C
    rw [hF, sadmAvgObj_apply, sadmAvgObj_apply, Fin.sum_univ_two, Fin.sum_univ_two, hx0, hx1]
    simp only [θk, θStar, g, norm_sq_fin1, PiLp.zero_apply] at hs0 hs1 hs0' hs1' ⊢
    rw [hs0, hs1, hs0', hs1']; nlinarith [sq_nonneg (θ 0)]
  obtain ⟨hθ₁1, hθ₁2, hθ₁3, hθ₁4, hθ₁5, hθ₂0, hθ₂1, hθ₂2, hθ₂3, hθ₂4, hθ₂5,
    hlam0, hlam1, hlam2, hlam3, hlam4⟩ := feas_iterates
  change θ₁ 1 = _ at hθ₁1; change θ₁ 2 = _ at hθ₁2; change θ₁ 3 = _ at hθ₁3
  change θ₁ 4 = _ at hθ₁4; change θ₁ 5 = _ at hθ₁5; change θ₂ 0 = _ at hθ₂0
  change θ₂ 1 = _ at hθ₂1; change θ₂ 2 = _ at hθ₂2; change θ₂ 3 = _ at hθ₂3
  change θ₂ 4 = _ at hθ₂4; change θ₂ 5 = _ at hθ₂5; change lam 0 = _ at hlam0
  change lam 1 = _ at hlam1; change lam 2 = _ at hlam2; change lam 3 = _ at hlam3
  change lam 4 = _ at hlam4
  have hsum : ∑ t ∈ Finset.range 5,
      (‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2) = 200971 / 32 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      norm_sq_fin1, PiLp.sub_apply]
    rw [hθ₁1, hθ₁2, hθ₁3, hθ₁4, hθ₁5, hθ₂0, hθ₂1, hθ₂2, hθ₂3, hθ₂4, hθ₂5]; simp; norm_num
  have hrhs : (2 / 3) * (Real.sqrt 1 * oadmLipConst 1 1 1 1050 + 1 * Metric.diam C + 90) *
      Real.log (5 + 1) + (1 + 1 / 3) * (Metric.diam C) ^ 2 < 200971 / 32 := by
    rw [hC_diam, oadmLipConst_def]; norm_num; nlinarith [log_six_lt]
  refine ⟨⟨h0C, convex_closedBall 0 30, Metric.isClosed_closedBall, Metric.isBounded_closedBall,
    hC_diam⟩, hg, ⟨hF_cd, hF_bnd, hJac_bnd⟩, ⟨h0C, hmin⟩, ?_, ?_, ?_, hsum, hsum ▸ hrhs⟩
  · intro t ht; rw [Finset.mem_range] at ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [hθ₁1]; simp
    · rw [hθ₁2]; simp
    · rw [hθ₁3]; simp
    · rw [hθ₁4]; simp; norm_num
    · rw [hθ₁5]; simp; norm_num
  · rw [hθ₂1, hθ₂2, hθ₂3, hθ₂4, hθ₂5]; simp
  · intro t ht; rw [Finset.mem_range] at ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [hlam0, hθ₂0]; simp
    · rw [hlam1, hθ₂1]; simp; norm_num
    · rw [hlam2, hθ₂2]; simp; norm_num
    · rw [hlam3, hθ₂3]; simp; norm_num
    · rw [hlam4, hθ₂4]; simp; norm_num

/-! ### Counterexample 2: Step Identity Discrepancy (`suppl.tex:180-181`) -/

private noncomputable def tailF (a : ℝ) (θ x_pt : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a * (2 + x_pt 0 * (θ 0 - 1)))

private lemma tailF_eq_affine (a : ℝ) (x_pt : EuclideanSpace ℝ (Fin 1)) :
    (fun θ ↦ tailF a θ x_pt) =
      fun θ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ a * (2 - x_pt 0)) + (a * x_pt 0) • θ := by
  ext θ i; fin_cases i; simp [tailF]; ring

private lemma tailF_props {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 1))
    (hx : ∀ i : Fin n, |x i 0| = 1) :
    let C := Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2)
    (∀ i : Fin n, ContDiff ℝ 1 (fun θ ↦ tailF a θ (x i))) ∧
    (∀ i : Fin n, ∀ θ ∈ C, |tailF a θ (x i) 0| ≤ 3 * a) ∧
    (∀ i : Fin n, ∀ θ ∈ C, |jacobianEntry (tailF a) (x i) θ 0 0| ≤ a) := by
  intro C
  refine ⟨fun i ↦ by rw [tailF_eq_affine]; exact contDiff_affine_fin1 _ _, ?_, ?_⟩
  · intro i θ hθ
    rw [mem_closedBall_fin1_iff] at hθ
    have h01 : 0 ≤ θ 0 ∧ θ 0 ≤ 1 := by
      have := abs_le.mp (by simpa using hθ); exact ⟨by linarith, by linarith⟩
    have hmul : |x i 0 * (θ 0 - 1)| ≤ 1 := by
      rw [abs_mul, hx i, one_mul, abs_le]; exact ⟨by linarith, by linarith⟩
    have htri : |2 + x i 0 * (θ 0 - 1)| ≤ 3 := by
      have := abs_add_le (2 : ℝ) (x i 0 * (θ 0 - 1)); linarith [show |(2 : ℝ)| = 2 by norm_num]
    dsimp [tailF]; rw [WithLp.ofLp_toLp, abs_mul, abs_of_nonneg ha]; nlinarith
  · intro i θ _
    have hf : fderiv ℝ (fun θ' ↦ tailF a θ' (x i)) θ =
        (a * x i 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      rw [tailF_eq_affine]; exact fderiv_affine_fin1 _ _ θ
    rw [jacobianEntry_def, hf]; simp [hx i, abs_of_nonneg ha]

private lemma tail_sadmSampleObj_eq {a s : ℝ} (ha : 0 ≤ a) (hs : |s| = 1) (h : ℝ)
    {w : EuclideanSpace ℝ (Fin 1)}
    (hw : w ∈ Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2)) :
    sadmSampleObj 1 h (tailF a) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) w =
      a * (2 + s * (w 0 - 1)) + (h / 2) * (w 0 - 1) ^ 2 := by
  rw [mem_closedBall_fin1_iff] at hw
  have hw0 : 0 ≤ w 0 ∧ w 0 ≤ 1 := by
    have := abs_le.mp (by simpa using hw); exact ⟨by linarith, by linarith⟩
  let θk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let xp : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ s)
  have hlin : fderiv ℝ (fun θ' ↦ tailF a θ' xp) θk =
      (a * s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [tailF_eq_affine]; simpa [xp] using fderiv_affine_fin1 (a * (2 - s)) (a * s) θk
  have harg : (tailF a θk xp + (a * s) • (w - θk)) 0 = a * (2 + s * (w 0 - 1)) := by
    simp [tailF, θk, xp, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
  have hpos : 0 ≤ a * (2 + s * (w 0 - 1)) := by
    have hsw : |s * (w 0 - 1)| ≤ 1 := by
      rw [abs_mul, hs, one_mul, abs_le]; exact ⟨by linarith, by linarith⟩
    exact mul_nonneg ha (by linarith [neg_abs_le (s * (w 0 - 1))])
  rw [sadmSampleObj_apply, linearizedSampleLoss_apply, hlin]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  rw [lpNorm_one_fin1, harg, abs_of_nonneg hpos, norm_sq_fin1, PiLp.sub_apply]

/-- Explicit counterexample witnessing the step-level probability mismatch between
$P(\frac{1}{T}\sum_{t=1}^T \delta_t \ge M/\sqrt{T})$ and
$P(\sum_{t=1}^T \delta_t \ge M\sigma\sqrt{T})$ at `` (`suppl.tex`, lines
180--181). -/
theorem tail_suppl_step_counterexample :
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall c (1 / 2)
    let θk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let θStar : EuclideanSpace ℝ (Fin 1) := c
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (-1 : ℝ) else (1 : ℝ))
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun θ x_pt ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 + x_pt 0 * (θ 0 - 1))
    let P : Measure (ℕ → Fin 2) :=
      Measure.infinitePi (fun _ ↦ Measure.uniformOfFinset Finset.univ)
    let δ : (ℕ → Fin 2) → ℕ → ℝ := fun ω t ↦
      sadmSampleDelta 1 1 F θk θStar (sadmTheta1 1 1 1 F θk x g C (fun s ↦ ω s) t) x (ω t)
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ C ∧ Convex ℝ C ∧ IsClosed C ∧ Bornology.IsBounded C ∧
      Metric.diam C = 1) ∧
    (θk ∈ C ∧ θStar ∈ C ∧ ∀ θ ∈ C, sadmAvgObj 1 1 F x θk θStar + g θStar ≤
      sadmAvgObj 1 1 F x θk θ + g θ) ∧
    ((∀ i : Fin 2, ContDiff ℝ 1 (fun θ ↦ F θ (x i))) ∧
      (∀ i : Fin 2, |F θk (x i) 0| ≤ 2) ∧
      (∀ i : Fin 2, ∀ θ ∈ C, |F θ (x i) 0| ≤ 3) ∧
      (∀ i : Fin 2, ∀ θ ∈ C, |jacobianEntry F (x i) θ 0 0| ≤ 1)) ∧
    (g 0 = 0 ∧ (∀ θ ∈ C, 0 ≤ g θ) ∧ ContinuousOn g C ∧ StrongConvexOn C 1 g ∧
      ∀ u ∈ C, ∀ v ∈ C, |g u - g v| ≤ 1 * ‖u - v‖) ∧
    (2 * ((1 : ℝ) ^ (1 / (1 : ℝ)) * 3 +
      (1 : ℝ) ^ (1 / (1 : ℝ)) * Real.sqrt 1 * 1 * Metric.diam C) = 8) ∧
    P.real {ω : ℕ → Fin 2 | (1 / 4 : ℝ) / Real.sqrt 1 ≤ ∑ t ∈ Finset.range 1, δ ω t} = 1 / 2 ∧
    P.real {ω : ℕ → Fin 2 | (1 / 4 : ℝ) * 8 * Real.sqrt 1 ≤ ∑ t ∈ Finset.range 1, δ ω t} = 0 := by
  intro c C θk θStar g x F P δ
  have hF : F = tailF 1 := by ext θ x_pt i; simp [F, tailF]
  have h0C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by rw [mem_closedBall_fin1_iff]; norm_num [c]
  have hC_diam : Metric.diam C = 1 := by
    simpa [C] using diam_closedBall_fin1 c (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hθkC : θk ∈ C := by rw [mem_closedBall_fin1_iff]; norm_num [θk, c]
  have hθSC : θStar ∈ C := by rw [mem_closedBall_fin1_iff]; norm_num [θStar, c]
  have hx0 : x 0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by ext i; fin_cases i; rfl
  have hx1 : x 1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by ext i; fin_cases i; rfl
  have hmin : ∀ θ ∈ C, sadmAvgObj 1 1 F x θk θStar + g θStar ≤
      sadmAvgObj 1 1 F x θk θ + g θ := fun θ hθ ↦ by
    have hs0 := tail_sadmSampleObj_eq zero_le_one (by norm_num : |(-1 : ℝ)| = 1) 1 hθ
    have hs1 := tail_sadmSampleObj_eq zero_le_one (by norm_num : |(1 : ℝ)| = 1) 1 hθ
    have hs0' := tail_sadmSampleObj_eq zero_le_one (by norm_num : |(-1 : ℝ)| = 1) 1 hθSC
    have hs1' := tail_sadmSampleObj_eq zero_le_one (by norm_num : |(1 : ℝ)| = 1) 1 hθSC
    rw [hF, sadmAvgObj_apply, sadmAvgObj_apply, Fin.sum_univ_two, Fin.sum_univ_two, hx0, hx1]
    simp only [θk, g, norm_sq_fin1] at hs0 hs1 hs0' hs1' ⊢
    rw [hs0, hs1, hs0', hs1']; simp only [θStar, c]; nlinarith [sq_nonneg (θ 0 - 1 / 2)]
  have hFp := tailF_props zero_le_one x (fun i ↦ by fin_cases i <;> simp [x])
  have hg := quadReg_props c (r := 1 / 2) (α := 1 / 2) (B := 1) (L := 1) (β := 1)
    (by norm_num) (by norm_num [c]) (by norm_num) (by norm_num)
  have hδ : ∀ ω : ℕ → Fin 2,
      ∑ t ∈ Finset.range 1, δ ω t = if ω 0 = 0 then (-1 / 2 : ℝ) else 1 / 2 := by
    intro ω
    rw [Finset.sum_range_one]
    have hθ0 : sadmTheta1 1 1 1 F θk x g C (fun s ↦ ω s) 0 = 0 := by
      simp [sadmTheta1_eq_oadmTheta1]
    have hs0 := tail_sadmSampleObj_eq zero_le_one (by norm_num : |(-1 : ℝ)| = 1) 1 h0C
    have hs1 := tail_sadmSampleObj_eq zero_le_one (by norm_num : |(1 : ℝ)| = 1) 1 h0C
    have hs0' := tail_sadmSampleObj_eq zero_le_one (by norm_num : |(-1 : ℝ)| = 1) 1 hθSC
    have hs1' := tail_sadmSampleObj_eq zero_le_one (by norm_num : |(1 : ℝ)| = 1) 1 hθSC
    dsimp only [δ]
    rw [hθ0, hF, sadmSampleDelta_def, sadmAvgObj_apply, sadmAvgObj_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, hx0, hx1]
    by_cases h0 : ω 0 = 0
    · rw [h0, hx0]; simp only [θk] at hs0 hs1 hs0' hs1' ⊢
      rw [hs0, hs1, hs0', hs1']; simp [θStar, c]; norm_num
    · have h1 : ω 0 = 1 := by omega
      rw [h1, hx1]; simp only [θk] at hs0 hs1 hs0' hs1' ⊢
      rw [hs0, hs1, hs0', hs1']; simp [θStar, c]; norm_num
  have hset1 : {ω : ℕ → Fin 2 | (1 / 4 : ℝ) / Real.sqrt 1 ≤ ∑ t ∈ Finset.range 1, δ ω t} =
      {ω : ℕ → Fin 2 | ∀ t ∈ Finset.range 1, ω t = 1} := by
    ext ω; simp only [Set.mem_ofPred_eq, hδ ω, Real.sqrt_one, div_one, Finset.mem_range,
      Nat.lt_one_iff, forall_eq]
    split_ifs with hω
    · exact ⟨fun h ↦ by exfalso; linarith, fun h ↦ absurd (hω.symm.trans h) (by decide)⟩
    · have h1 : ω 0 = 1 := by omega
      simp [h1]; norm_num
  have hset2 :
      {ω : ℕ → Fin 2 | (1 / 4 : ℝ) * 8 * Real.sqrt 1 ≤ ∑ t ∈ Finset.range 1, δ ω t} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hδ ω,
      Real.sqrt_one, mul_one]; split_ifs <;> norm_num
  refine ⟨⟨h0C, convex_closedBall c (1 / 2), Metric.isClosed_closedBall,
    Metric.isBounded_closedBall, hC_diam⟩, ⟨hθkC, hθSC, hmin⟩,
    ⟨by simpa [hF] using hFp.1, fun i ↦ by simp [F, θk],
      by simpa [C, c, hF] using hFp.2.1, by simpa [C, c, hF] using hFp.2.2⟩, hg,
    by rw [hC_diam]; norm_num, ?_, by rw [hset2, measureReal_empty]⟩
  dsimp only [P]; rw [hset1, infinitePi_uniform_fin_range_eq 2 1 (fun _ ↦ 1)]; norm_num

/-! ### Counterexample 3: Algebraic $k_1$ Equivalence (`suppl.tex:183-188`) -/

/-- Explicit algebraic counterexample refuting the deterministic equivalence claimed between
`` and `` via `` (`suppl.tex`, lines
183--188). -/
theorem optBound_k1_algebraic_counterexample :
    max (((1 : ℝ) ^ (1 / (1 : ℝ)) * 1 * 1 + 1 * 1) ^ 2 * Real.log 3 /
        (2 * 1 * Real.log 2)) ((6 + 1) / 2 * (1 : ℝ) ^ 2) * Real.log 3 / 3 <
      ((1 : ℝ) ^ (1 / (1 : ℝ)) * 1 * 1 + 1 * 1) ^ 2 / (2 * 1 * 3) * Real.log (3 + 1) +
        (6 + 1) / (2 * 3) * (1 : ℝ) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcmp : (2 : ℝ) * Real.log 3 / Real.log 2 ≤ 7 / 2 := by
    rw [div_le_iff₀ hlog2_pos]
    have hlog := Real.log_le_log (by positivity) (by norm_num : (3 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 7)
    rw [Real.log_pow, Real.log_pow] at hlog; norm_num at hlog; linarith
  have hmax : max (((1 : ℝ) ^ (1 / (1 : ℝ)) * 1 * 1 + 1 * 1) ^ 2 * Real.log 3 /
      (2 * 1 * Real.log 2)) ((6 + 1) / 2 * (1 : ℝ) ^ 2) = 7 / 2 := by
    norm_num
    rw [show (4 : ℝ) * Real.log 3 / (2 * Real.log 2) = 2 * Real.log 3 / Real.log 2 by ring]
    exact hcmp
  rw [hmax]; norm_num; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [log_three_lt, log_two_gt]

/-! ### Counterexamples 4 & 5: Tail Bounds (`suppl.tex:179`, `main.tex:580`) -/

private noncomputable def tailExC : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2)

private noncomputable def tailExG (θ : EuclideanSpace ℝ (Fin 1)) : ℝ := (10 : ℝ) * ‖θ‖ ^ 2

private noncomputable def tailExX : Fin 8 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (1 : ℝ) else (-1 : ℝ))

private noncomputable def tailExθk : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma tailEx_hyps :
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ tailExC ∧ Convex ℝ tailExC ∧ IsClosed tailExC ∧
      Bornology.IsBounded tailExC ∧ Metric.diam tailExC = 1) ∧
    (tailExθk ∈ tailExC ∧
      (∀ θ ∈ tailExC, sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk tailExθk + tailExG tailExθk ≤
        sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk θ + tailExG θ) ∧
      (∀ θ ∈ tailExC, θ ≠ tailExθk →
        sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk tailExθk + tailExG tailExθk <
        sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk θ + tailExG θ)) ∧
    ((∀ i : Fin 8, ContDiff ℝ 1 (fun θ ↦ tailF 2000 θ (tailExX i))) ∧
      (∀ i : Fin 8, ∀ θ ∈ tailExC, |tailF 2000 θ (tailExX i) 0| ≤ 6000) ∧
      (∀ i : Fin 8, ∀ θ ∈ tailExC, |jacobianEntry (tailF 2000) (tailExX i) θ 0 0| ≤ 2000)) ∧
    (tailExG 0 = 0 ∧ (∀ θ ∈ tailExC, 0 ≤ tailExG θ) ∧ ContinuousOn tailExG tailExC ∧
      StrongConvexOn tailExC 20 tailExG ∧
      ∀ u ∈ tailExC, ∀ v ∈ tailExC, |tailExG u - tailExG v| ≤ 20 * ‖u - v‖) := by
  have h0C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ tailExC := by
    rw [tailExC, mem_closedBall_fin1_iff]; norm_num
  have hC_diam : Metric.diam tailExC = 1 := by
    simpa [tailExC] using diam_closedBall_fin1 _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hθkC : tailExθk ∈ tailExC := by rw [tailExC, mem_closedBall_fin1_iff]; norm_num [tailExθk]
  have hX_val : tailExX 0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      ∀ i : Fin 8, i ≠ 0 → tailExX i = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) :=
    ⟨by ext j; fin_cases j; rfl, fun i hi ↦ by ext j; fin_cases j; simp [tailExX, hi]⟩
  have havg_eq : ∀ θ ∈ tailExC,
      sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk θ + tailExG θ =
        1010 * (θ 0) ^ 2 - 3500 * (θ 0) + 6500 := fun θ hθ ↦ by
    have hs1 := tail_sadmSampleObj_eq (by norm_num : (0 : ℝ) ≤ 2000)
      (by norm_num : |(1 : ℝ)| = 1) 2000 hθ
    have hsm1 := tail_sadmSampleObj_eq (by norm_num : (0 : ℝ) ≤ 2000)
      (by norm_num : |(-1 : ℝ)| = 1) 2000 hθ
    have hi : ∀ i : Fin 8, sadmSampleObj 1 2000 (tailF 2000) tailExθk (tailExX i) θ =
        if i = 0 then 2000 * (2 + 1 * (θ 0 - 1)) + (2000 / 2) * (θ 0 - 1) ^ 2
        else 2000 * (2 + (-1) * (θ 0 - 1)) + (2000 / 2) * (θ 0 - 1) ^ 2 := fun i ↦ by
      by_cases h0 : i = 0
      · subst h0; simp only [↓reduceIte, hX_val.1, tailExθk]; exact hs1
      · simp only [h0, ↓reduceIte, hX_val.2 i h0, tailExθk]; exact hsm1
    rw [sadmAvgObj_apply, Finset.sum_congr rfl fun i _ ↦ hi i, Fin.sum_univ_eight]
    simp only [tailExG, norm_sq_fin1]; norm_num; ring
  have hmin_diff : ∀ θ ∈ tailExC,
      sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk θ + tailExG θ -
        (sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk tailExθk + tailExG tailExθk) =
        (1 - θ 0) * (2490 - 1010 * θ 0) := fun θ hθ ↦ by
    rw [havg_eq θ hθ, havg_eq tailExθk hθkC]; simp [tailExθk]; ring
  have hmin : ∀ θ ∈ tailExC,
      sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk tailExθk + tailExG tailExθk ≤
        sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk θ + tailExG θ := fun θ hθ ↦ by
    have hθ' := hθ; rw [tailExC, mem_closedBall_fin1_iff] at hθ'
    have h01 := abs_le.mp (by simpa using hθ')
    linarith [hmin_diff θ hθ, mul_nonneg (show 0 ≤ 1 - θ 0 by linarith)
      (show 0 ≤ 2490 - 1010 * θ 0 by linarith)]
  have huniq : ∀ θ ∈ tailExC, θ ≠ tailExθk →
      sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk tailExθk + tailExG tailExθk <
        sadmAvgObj 1 2000 (tailF 2000) tailExX tailExθk θ + tailExG θ := fun θ hθ hne ↦ by
    have hθ' := hθ; rw [tailExC, mem_closedBall_fin1_iff] at hθ'
    have h01 := abs_le.mp (by simpa using hθ')
    have hne0 : θ 0 ≠ 1 := fun h1 ↦ hne (ext_fin1 (by simpa [tailExθk] using h1))
    have hpos : 0 < (1 - θ 0) * (2490 - 1010 * θ 0) :=
      mul_pos (lt_of_le_of_ne (by linarith) (fun h ↦ hne0 (by linarith))) (by linarith)
    linarith [hmin_diff θ hθ]
  have hFp := tailF_props (by norm_num : (0 : ℝ) ≤ 2000) tailExX
    (fun i ↦ by by_cases h0 : i = 0 <;> simp [tailExX, h0])
  have hg := quadReg_props (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (r := 1 / 2)
    (α := 10) (B := 1) (L := 20) (β := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨h0C, convex_closedBall _ _, Metric.isClosed_closedBall, Metric.isBounded_closedBall,
    hC_diam⟩, ⟨hθkC, hmin, huniq⟩,
    ⟨hFp.1, fun i θ hθ ↦ by linarith [hFp.2.1 i θ hθ], hFp.2.2⟩, hg⟩

private lemma tailEx_zero_path_residual (ω : ℕ → Fin 8)
    (hω : ∀ t ∈ Finset.range 3, ω t = 0) :
    sadmResidual 1 2000 (tailF 2000) tailExX tailExG tailExθk tailExθk
        (sadmAvgTheta1 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC
          (fun t ↦ ω t) 3)
        (sadmAvgTheta2 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC
          (fun t ↦ ω t) 3) =
      2490 := by
  have hyps := tailEx_hyps
  let idx : ℕ → Fin 8 := fun t ↦ ω t
  let θ₁ := sadmTheta1 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC idx
  let θ₂ := sadmTheta2 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC idx
  let lam := oadmLam 2000 20 (fun s ↦ sadmSampleObj 1 2000 (tailF 2000) tailExθk
    (tailExX (idx s))) tailExG tailExC
  have hx0 : tailExX 0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by ext j; fin_cases j; rfl
  have hiter : ∀ t ≤ 3, θ₁ t = 0 ∧ θ₂ t = 0 ∧ lam t = 0 := by
    intro t ht
    induction t with
    | zero => dsimp only [θ₁, θ₂, lam]; simp [sadmTheta1_eq_oadmTheta1, sadmTheta2_eq_oadmTheta2]
    | succ t ih =>
      obtain ⟨ih1, ih2, ihlam⟩ := ih (Nat.le_of_succ_le ht)
      dsimp only [θ₁, θ₂, lam] at ih1 ih2 ihlam
      have hωt : idx t = 0 := hω t (Finset.mem_range.mpr ht)
      have hθ₁N : θ₁ (t + 1) = 0 := by
        dsimp only [θ₁]
        rw [sadmTheta1_eq_oadmTheta1, oadmTheta1_succ, ← sadmTheta1_eq_oadmTheta1,
          ← sadmTheta2_eq_oadmTheta2, ih1, ih2, ihlam, hωt]
        refine oadmStepTheta1_fin1_eq ⟨0, hyps.1.1⟩ hyps.1.2.2.1
          (continuous_sadmSampleObj le_rfl 2000 (tailF 2000) tailExθk (tailExX 0)).continuousOn
          (strongConvexOn_sadmSampleObj le_rfl 2000 (tailF 2000) tailExθk (tailExX 0) hyps.1.2.1)
          (by positivity) (by positivity : 0 < 2000 + 20 * ((t : ℝ) + 1) + 2000 * ((t : ℝ) + 1))
          hyps.1.1 fun w hw ↦ ?_
        have hfw := tail_sadmSampleObj_eq (by norm_num : (0 : ℝ) ≤ 2000)
          (by norm_num : |(1 : ℝ)| = 1) 2000 hw
        have hf0 := tail_sadmSampleObj_eq (by norm_num : (0 : ℝ) ≤ 2000)
          (by norm_num : |(1 : ℝ)| = 1) 2000 hyps.1.1
        rw [hx0]; dsimp only [tailExθk]; rw [hfw, hf0]
        simp only [inner_fin1, norm_sq_fin1, PiLp.zero_apply, zero_mul, sub_zero, zero_sub]
        have hring : (2000 * (2 + 1 * (w 0 - 1)) + 2000 / 2 * (w 0 - 1) ^ 2 + 0 +
            20 * ((t : ℝ) + 1) / 2 * (w 0) ^ 2 + 2000 * ((t : ℝ) + 1) / 2 * (w 0) ^ 2) -
            (2000 * (2 + 1 * (0 - 1)) + 2000 / 2 * (0 - 1) ^ 2 + 0 +
              20 * ((t : ℝ) + 1) / 2 * 0 ^ 2 + 2000 * ((t : ℝ) + 1) / 2 * 0 ^ 2) =
            (2000 + 20 * ((t : ℝ) + 1) + 2000 * ((t : ℝ) + 1)) / 2 * (w 0 - 0) ^ 2 := by ring
        linarith
      have hθ₂N : θ₂ (t + 1) = 0 := by
        dsimp only [θ₁] at hθ₁N; dsimp only [θ₂]
        rw [sadmTheta2_eq_oadmTheta2, oadmTheta2_succ, ← sadmTheta1_eq_oadmTheta1, hθ₁N, ihlam]
        refine oadmStepTheta2_fin1_eq ⟨0, hyps.1.1⟩ hyps.1.2.2.1 hyps.2.2.2.2.2.1
          hyps.2.2.2.2.2.2.1 (by positivity) (by positivity : 0 < 20 + 20 * ((t : ℝ) + 1))
          hyps.1.1 fun w _ ↦ ?_
        dsimp [tailExG]
        simp only [inner_fin1, norm_sq_fin1, PiLp.zero_apply, zero_mul, sub_zero, zero_sub]
        have hsq : ((-w).ofLp 0) ^ 2 = (w 0) ^ 2 := by simp [PiLp.neg_apply]
        rw [hsq]; linarith
      have hlamN : lam (t + 1) = 0 := by
        dsimp only [θ₁] at hθ₁N; dsimp only [θ₂] at hθ₂N; dsimp only [lam]
        rw [oadmLam_succ, oadmStepLam_def, ← sadmTheta1_eq_oadmTheta1, ← sadmTheta2_eq_oadmTheta2,
          hθ₁N, hθ₂N, ihlam]
        simp
      exact ⟨hθ₁N, hθ₂N, hlamN⟩
  have havg1 : sadmAvgTheta1 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC idx 3 = 0 := by
    rw [sadmAvgTheta1_def]
    change (1 / (3 : ℝ)) • ∑ t ∈ Finset.range 3, θ₁ t = 0
    rw [Finset.sum_eq_zero fun t ht ↦ (hiter t (Nat.le_of_lt (Finset.mem_range.mp ht))).1,
      smul_zero]
  have havg2 : sadmAvgTheta2 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC idx 3 = 0 := by
    rw [sadmAvgTheta2_def]
    change (1 / (3 : ℝ)) • ∑ t ∈ Finset.range 3, θ₂ (t + 1) = 0
    rw [Finset.sum_eq_zero fun t ht ↦ (hiter (t + 1) (Finset.mem_range.mp ht)).2.1, smul_zero]
  rw [sadmResidual_def, show sadmAvgTheta1 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC
      (fun t ↦ ω t) 3 = 0 from havg1,
    show sadmAvgTheta2 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC
      (fun t ↦ ω t) 3 = 0 from havg2]
  have hs1_0 := tail_sadmSampleObj_eq (by norm_num : (0 : ℝ) ≤ 2000)
    (by norm_num : |(1 : ℝ)| = 1) 2000 hyps.1.1
  have hsm1_0 := tail_sadmSampleObj_eq (by norm_num : (0 : ℝ) ≤ 2000)
    (by norm_num : |(-1 : ℝ)| = 1) 2000 hyps.1.1
  have hs1_k := tail_sadmSampleObj_eq (by norm_num : (0 : ℝ) ≤ 2000)
    (by norm_num : |(1 : ℝ)| = 1) 2000 hyps.2.1.1
  have hsm1_k := tail_sadmSampleObj_eq (by norm_num : (0 : ℝ) ≤ 2000)
    (by norm_num : |(-1 : ℝ)| = 1) 2000 hyps.2.1.1
  have hX_val : ∀ i : Fin 8, i ≠ 0 → tailExX i = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) :=
    fun i hi ↦ by ext j; fin_cases j; simp [tailExX, hi]
  rw [sadmAvgObj_apply, sadmAvgObj_apply, Fin.sum_univ_eight, Fin.sum_univ_eight, hx0]
  simp only [hX_val 1 (by decide), hX_val 2 (by decide), hX_val 3 (by decide),
    hX_val 4 (by decide), hX_val 5 (by decide), hX_val 6 (by decide), hX_val 7 (by decide),
    tailExθk] at hs1_0 hsm1_0 hs1_k hsm1_k ⊢
  rw [hs1_0, hsm1_0, hs1_k, hsm1_k]; simp [tailExG, norm_sq_fin1]; norm_num

private lemma tailEx_prob_gt {thr : ℝ} (hthr : thr < 2490) :
    let P : Measure (ℕ → Fin 8) :=
      Measure.infinitePi (fun _ ↦ Measure.uniformOfFinset Finset.univ)
    P.real {ω : ℕ → Fin 8 | ∀ t ∈ Finset.range 3, ω t = 0} = 1 / 512 ∧
    Real.exp (-9) < P.real {ω : ℕ → Fin 8 | thr ≤
      sadmResidual 1 2000 (tailF 2000) tailExX tailExG tailExθk tailExθk
        (sadmAvgTheta1 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC (fun t ↦ ω t) 3)
        (sadmAvgTheta2 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC
          (fun t ↦ ω t) 3)} := by
  intro P
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hp0 : P.real {ω : ℕ → Fin 8 | ∀ t ∈ Finset.range 3, ω t = 0} = 1 / 512 := by
    dsimp only [P]; rw [infinitePi_uniform_fin_range_eq 8 3 (fun _ ↦ 0)]; norm_num
  have hsub : {ω : ℕ → Fin 8 | ∀ t ∈ Finset.range 3, ω t = 0} ⊆
      {ω : ℕ → Fin 8 | thr ≤
        sadmResidual 1 2000 (tailF 2000) tailExX tailExG tailExθk tailExθk
          (sadmAvgTheta1 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC (fun t ↦ ω t) 3)
          (sadmAvgTheta2 1 2000 20 (tailF 2000) tailExθk tailExX tailExG tailExC
            (fun t ↦ ω t) 3)} := fun ω hω ↦ by
    change thr ≤ _; rw [tailEx_zero_path_residual ω hω]; exact hthr.le
  exact ⟨hp0, exp_neg_nine_lt.trans_le (hp0 ▸ measureReal_mono hsub)⟩

/-- Explicit counterexample refuting the literal sub-Gaussian tail bound ``
(`suppl.tex`, line 179) on the shared $n = 8, T = 3$ instance. -/
theorem tail_suppl_counterexample :
    let C : Set (EuclideanSpace ℝ (Fin 1)) :=
      Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (10 : ℝ) * ‖θ‖ ^ 2
    let x : Fin 8 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (1 : ℝ) else (-1 : ℝ))
    let θk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let θStar : EuclideanSpace ℝ (Fin 1) := θk
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun θ x_pt ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (2000 : ℝ) * (2 + x_pt 0 * (θ 0 - 1)))
    let P : Measure (ℕ → Fin 8) :=
      Measure.infinitePi (fun _ ↦ Measure.uniformOfFinset Finset.univ)
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ C ∧ Convex ℝ C ∧ IsClosed C ∧ Bornology.IsBounded C ∧
      Metric.diam C = 1) ∧
    (θk ∈ C ∧ θStar ∈ C ∧
      (∀ θ ∈ C, sadmAvgObj 1 2000 F x θk θStar + g θStar ≤ sadmAvgObj 1 2000 F x θk θ + g θ) ∧
      (∀ θ ∈ C, θ ≠ θStar →
        sadmAvgObj 1 2000 F x θk θStar + g θStar < sadmAvgObj 1 2000 F x θk θ + g θ)) ∧
    ((∀ i : Fin 8, ContDiff ℝ 1 (fun θ ↦ F θ (x i))) ∧
      (∀ i : Fin 8, ∀ θ ∈ C, |F θ (x i) 0| ≤ 6000) ∧
      (∀ i : Fin 8, ∀ θ ∈ C, |jacobianEntry F (x i) θ 0 0| ≤ 2000)) ∧
    (g 0 = 0 ∧ (∀ θ ∈ C, 0 ≤ g θ) ∧ ContinuousOn g C ∧ StrongConvexOn C 20 g ∧
      ∀ u ∈ C, ∀ v ∈ C, |g u - g v| ≤ 20 * ‖u - v‖) ∧
    P.real {ω : ℕ → Fin 8 | ∀ t ∈ Finset.range 3, ω t = 0} = 1 / 512 ∧
    Real.exp (-(6 : ℝ) ^ 2 / 4) <
      P.real {ω : ℕ → Fin 8 |
        (2000 * 1 + 2000 * 1) ^ 2 / (2 * 2000 * 3) * Real.log 4 +
          (20 + 2000) / (2 * 3) * 1 ^ 2 + 6 / Real.sqrt 3 ≤
          sadmResidual 1 2000 F x g θk θStar
            (sadmAvgTheta1 1 2000 20 F θk x g C (fun t ↦ ω t) 3)
            (sadmAvgTheta2 1 2000 20 F θk x g C (fun t ↦ ω t) 3)} := by
  intro C g x θk θStar F P
  have hthr : (2000 * 1 + 2000 * 1 : ℝ) ^ 2 / (2 * 2000 * 3) * Real.log 4 +
      (20 + 2000) / (2 * 3) * 1 ^ 2 + 6 / Real.sqrt 3 < 2490 := by
    have hdiv : (6 : ℝ) / Real.sqrt 3 < 4 := by
      rw [div_lt_iff₀ (by positivity)]; linarith [sqrt_three_gt]
    linarith [log_four_lt]
  have hyps := tailEx_hyps
  have hp := tailEx_prob_gt hthr
  rw [show -(6 : ℝ) ^ 2 / 4 = -9 by norm_num]
  exact ⟨hyps.1, ⟨hyps.2.1.1, hyps.2.1.1, hyps.2.1.2⟩, hyps.2.2.1, hyps.2.2.2, hp.1, hp.2⟩

/-- Explicit counterexample refuting the literal high-probability bound ``
(`main.tex`, line 580) with constants `` (`suppl.tex`, lines 186--187). -/
theorem oadm_opt_bound_counterexample :
    let C : Set (EuclideanSpace ℝ (Fin 1)) :=
      Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (10 : ℝ) * ‖θ‖ ^ 2
    let x : Fin 8 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (1 : ℝ) else (-1 : ℝ))
    let θk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let θStar : EuclideanSpace ℝ (Fin 1) := θk
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun θ x_pt ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (2000 : ℝ) * (2 + x_pt 0 * (θ 0 - 1)))
    let P : Measure (ℕ → Fin 8) :=
      Measure.infinitePi (fun _ ↦ Measure.uniformOfFinset Finset.univ)
    let k1 : ℝ := max
      (((1 : ℝ) ^ (1 / (1 : ℝ)) * 1 * 2000 + 2000 * Metric.diam C) ^ 2 * Real.log 3 /
        (2 * 2000 * Real.log 2))
      ((20 + 2000) / 2 * (Metric.diam C) ^ 2)
    let k2 : ℝ := 12
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ C ∧ Convex ℝ C ∧ IsClosed C ∧ Bornology.IsBounded C ∧
      Metric.diam C = 1) ∧
    (θk ∈ C ∧ θStar ∈ C ∧
      (∀ θ ∈ C, sadmAvgObj 1 2000 F x θk θStar + g θStar ≤ sadmAvgObj 1 2000 F x θk θ + g θ) ∧
      (∀ θ ∈ C, θ ≠ θStar →
        sadmAvgObj 1 2000 F x θk θStar + g θStar < sadmAvgObj 1 2000 F x θk θ + g θ)) ∧
    ((∀ i : Fin 8, ContDiff ℝ 1 (fun θ ↦ F θ (x i))) ∧
      (∀ i : Fin 8, ∀ θ ∈ C, |F θ (x i) 0| ≤ 6000) ∧
      (∀ i : Fin 8, ∀ θ ∈ C, |jacobianEntry F (x i) θ 0 0| ≤ 2000)) ∧
    (g 0 = 0 ∧ (∀ θ ∈ C, 0 ≤ g θ) ∧ ContinuousOn g C ∧ StrongConvexOn C 20 g ∧
      ∀ u ∈ C, ∀ v ∈ C, |g u - g v| ≤ 20 * ‖u - v‖) ∧
    (0 < k1 ∧ 0 < k2) ∧
    P.real {ω : ℕ → Fin 8 | ∀ t ∈ Finset.range 3, ω t = 0} = 1 / 512 ∧
    Real.exp (-(12 : ℝ) ^ 2 / 16) <
      P.real {ω : ℕ → Fin 8 | k1 * Real.log 3 / 3 + k2 * 12 / Real.sqrt 3 ≤
        sadmResidual 1 2000 F x g θk θStar
          (sadmAvgTheta1 1 2000 20 F θk x g C (fun t ↦ ω t) 3)
          (sadmAvgTheta2 1 2000 20 F θk x g C (fun t ↦ ω t) 3)} := by
  intro C g x θk θStar F P k1 k2
  have hyps := tailEx_hyps
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := hlog2.trans (Real.log_lt_log (by norm_num) (by norm_num))
  have hk1_eq : k1 = 4000 * Real.log 3 / Real.log 2 := by
    have hdiamC : Metric.diam C = 1 := hyps.1.2.2.2.2
    dsimp [k1]; rw [hdiamC]; norm_num
    rw [show (16000000 : ℝ) * Real.log 3 / (4000 * Real.log 2) =
        4000 * Real.log 3 / Real.log 2 by ring, max_eq_left_iff, le_div_iff₀ hlog2]
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]
  have hthr : k1 * Real.log 3 / 3 + k2 * 12 / Real.sqrt 3 < 2490 := by
    rw [hk1_eq]
    have hnum : 4000 * Real.log 3 * Real.log 3 < 4000 * 1.1 * 1.1 := by
      nlinarith [hlog3, log_three_lt]
    have hdiv1 : 4000 * Real.log 3 * Real.log 3 / (3 * Real.log 2) <
        (4000 * 1.1 * 1.1) / (3 * (9 / 13)) :=
      div_lt_div₀ hnum (by linarith [log_two_gt]) (by positivity) (by positivity)
    have hdiv2 : (144 : ℝ) / Real.sqrt 3 < 144 / 1.7 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt_three_gt
    rw [show (4000 * Real.log 3 / Real.log 2) * Real.log 3 / 3 =
        4000 * Real.log 3 * Real.log 3 / (3 * Real.log 2) by ring]
    dsimp [k2]; linarith
  have hp := tailEx_prob_gt hthr
  rw [show -(12 : ℝ) ^ 2 / 16 = -9 by norm_num]
  exact ⟨hyps.1, ⟨hyps.2.1.1, hyps.2.1.1, hyps.2.1.2⟩, hyps.2.2.1, hyps.2.2.2,
    ⟨by rw [hk1_eq]; positivity, by norm_num [k2]⟩, hp.1, hp.2⟩

/-! ### Counterexample 6: Scaled vs. Unscaled Dual Update (`main.tex:480-486`, `suppl.tex:59-61`) -/

private def proj01Q (z : ℚ) : ℚ := max 0 (min 1 z)

private def proj01 (z : ℝ) : ℝ := max 0 (min 1 z)

private def scaledStateQ : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (0, 0, 0, 0)
  | t + 1 =>
    let (th1, th2, u, reg) := scaledStateQ t
    let rho : ℚ := (1 / 10 : ℚ) * ((t : ℚ) + 1)
    let gam : ℚ := (t : ℚ) + 1
    let th1N := proj01Q ((1 + rho * (th2 - u) + gam * th1) / (1 + rho + gam))
    let th2N := proj01Q ((rho * (th1N + u) - 3) / (1 / 10 + rho))
    let regN := reg + ((1 / 2 : ℚ) * (th1 - 1) ^ 2 +
      (1 / 20 : ℚ) * th2N ^ 2 + 3 * th2N - 1 / 2)
    (th1N, th2N, u + th1N - th2N, regN)

private def scaledOadmQ (t : ℕ) : ℚ × ℚ × ℚ :=
  ((scaledStateQ t).1, (scaledStateQ t).2.1, (scaledStateQ t).2.2.1)

private def scaledRegretQ (t : ℕ) : ℚ :=
  (scaledStateQ t).2.2.2

private lemma scaledStateQ_step (t : ℕ) (th1 th2 u reg : ℚ)
    (h : scaledStateQ t = (th1, th2, u, reg)) :
    scaledStateQ (t + 1) =
      let rho : ℚ := (1 / 10 : ℚ) * ((t : ℚ) + 1)
      let gam : ℚ := (t : ℚ) + 1
      let th1N := proj01Q ((1 + rho * (th2 - u) + gam * th1) / (1 + rho + gam))
      let th2N := proj01Q ((rho * (th1N + u) - 3) / (1 / 10 + rho))
      let regN := reg + ((1 / 2 : ℚ) * (th1 - 1) ^ 2 +
        (1 / 20 : ℚ) * th2N ^ 2 + 3 * th2N - 1 / 2)
      (th1N, th2N, u + th1N - th2N, regN) := by
  rw [scaledStateQ, h]

private lemma scaledRegretQ_23_gt : (11 / 5 : ℚ) < scaledRegretQ 23 := by
  have h : scaledStateQ 0 = (0, 0, 0, 0) := rfl
  iterate 23 (replace h := scaledStateQ_step _ _ _ _ _ h; norm_num [proj01Q] at h)
  rw [scaledRegretQ, h]
  norm_num

private lemma ratCast_proj01Q (q : ℚ) : ((proj01Q q : ℚ) : ℝ) = proj01 (q : ℝ) := by
  dsimp [proj01Q, proj01]
  rcases le_total q 0 with hq0 | hq0
  · have hq0' : (q : ℝ) ≤ 0 := by exact_mod_cast hq0
    rw [min_eq_right (hq0.trans zero_le_one), max_eq_left hq0,
      min_eq_right (hq0'.trans zero_le_one), max_eq_left hq0']
    norm_num
  · rcases le_total q 1 with hq1 | hq1
    · have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
      have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
      rw [min_eq_right hq1, max_eq_right hq0, min_eq_right hq1', max_eq_right hq0']
    · have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      rw [min_eq_left hq1, max_eq_right zero_le_one, min_eq_left hq1', max_eq_right zero_le_one]
      norm_num

private lemma proj01_mem_Icc (z : ℝ) : 0 ≤ proj01 z ∧ proj01 z ≤ 1 :=
  ⟨le_max_left 0 (min 1 z), max_le zero_le_one (min_le_left 1 z)⟩

private lemma proj01_variational (z w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ (proj01 z - z) * (w - proj01 z) := by
  dsimp [proj01]
  rcases le_total z 0 with hz0 | hz0
  · rw [min_eq_right (hz0.trans zero_le_one), max_eq_left hz0]
    nlinarith
  · rcases le_total z 1 with hz1 | hz1
    · rw [min_eq_right hz1, max_eq_right hz0]
      norm_num
    · rw [min_eq_left hz1, max_eq_right zero_le_one]
      nlinarith

private lemma scaledOadmQ_mem_Icc (t : ℕ) :
    (0 ≤ ((scaledOadmQ t).1 : ℝ) ∧ ((scaledOadmQ t).1 : ℝ) ≤ 1) ∧
    (0 ≤ ((scaledOadmQ t).2.1 : ℝ) ∧ ((scaledOadmQ t).2.1 : ℝ) ≤ 1) := by
  cases t with
  | zero => norm_num [scaledOadmQ, scaledStateQ]
  | succ t =>
    simp only [scaledOadmQ, scaledStateQ, ratCast_proj01Q]
    exact ⟨proj01_mem_Icc _, proj01_mem_Icc _⟩

private lemma mem_scaledC_iff (θ : EuclideanSpace ℝ (Fin 1)) :
    θ ∈ Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2) ↔
      0 ≤ θ 0 ∧ θ 0 ≤ 1 := by
  rw [mem_closedBall_fin1_iff]
  simp only
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith

private lemma scaled_sadmSampleObj_eq (x_pt w : EuclideanSpace ℝ (Fin 1)) :
    sadmSampleObj 1 1 (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) x_pt w =
      (1 / 2 : ℝ) * (w 0 - 1) ^ 2 := by
  rw [sadmSampleObj_apply, linearizedSampleLoss_apply]
  have hf : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) = 0 := by
    ext v i; simp
  rw [hf]
  simp [norm_sq_fin1, PiLp.sub_apply]

private lemma scaled_g_props :
    let C : Set (EuclideanSpace ℝ (Fin 1)) :=
      Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 20 : ℝ) * ‖θ‖ ^ 2 + 3 * θ 0
    g 0 = 0 ∧ (∀ θ ∈ C, 0 ≤ g θ) ∧ ContinuousOn g C ∧ StrongConvexOn C (1 / 10) g ∧
      ∀ v₁ ∈ C, ∀ v₂ ∈ C, |g v₁ - g v₂| ≤ (31 / 10) * ‖v₁ - v₂‖ := by
  intro C g
  have hcoord : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hcont : ContinuousOn g C :=
    ((continuous_const.mul (continuous_norm.pow 2)).add
      (continuous_const.mul hcoord)).continuousOn
  have hsc : StrongConvexOn C (1 / 10) g := by
    rw [strongConvexOn_iff_convex, show (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      g θ - (1 / 10 : ℝ) / 2 * ‖θ‖ ^ 2) = fun θ ↦ 3 * θ 0 by ext θ; dsimp [g]; ring]
    exact ⟨convex_closedBall _ _, fun u _ v _ a b _ _ _ ↦ by simp; ring_nf; rfl⟩
  refine ⟨by simp [g], fun θ hθ ↦ ?_, hcont, hsc, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  · rw [mem_scaledC_iff] at hθ
    dsimp [g]
    rw [norm_sq_fin1]
    nlinarith
  · rw [mem_scaledC_iff] at hv₁ hv₂
    rw [norm_fin1, PiLp.sub_apply, show g v₁ - g v₂ =
        ((1 / 20 : ℝ) * (v₁ 0 + v₂ 0) + 3) * (v₁ 0 - v₂ 0) by
      dsimp [g]; rw [norm_sq_fin1, norm_sq_fin1]; ring, abs_mul,
      abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private noncomputable def scaledOadmSeq :
    ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  | 0 => (0, 0, 0)
  | t + 1 =>
    let prev := scaledOadmSeq t
    let C : Set (EuclideanSpace ℝ (Fin 1)) :=
      Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2)
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ 0
    let θk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 20 : ℝ) * ‖θ‖ ^ 2 + 3 * θ 0
    let ρ : ℝ := (1 / 10 : ℝ) * ((t : ℝ) + 1)
    let γ : ℝ := (1 : ℝ) * ((t : ℝ) + 1)
    let θ₁Next := oadmStepTheta1 (sadmSampleObj 1 1 F θk 0) C ρ γ
      prev.1 prev.2.1 (ρ • prev.2.2)
    let θ₂Next := oadmStepTheta2 g C ρ θ₁Next (ρ • prev.2.2)
    (θ₁Next, θ₂Next, prev.2.2 + θ₁Next - θ₂Next)

private lemma scaledOadmSeq_eq_rat (t : ℕ) :
    (scaledOadmSeq t).1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ ((scaledOadmQ t).1 : ℝ)) ∧
    (scaledOadmSeq t).2.1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ ((scaledOadmQ t).2.1 : ℝ)) ∧
    (scaledOadmSeq t).2.2 = WithLp.toLp 2 (fun _ : Fin 1 ↦ ((scaledOadmQ t).2.2 : ℝ)) := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall c (1 / 2)
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  let θk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 20 : ℝ) * ‖θ‖ ^ 2 + 3 * θ 0
  have h0C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by rw [mem_scaledC_iff]; norm_num
  have hg := scaled_g_props
  induction t with
  | zero =>
    refine ⟨ext_fin1 (by simp [scaledOadmSeq, scaledOadmQ, scaledStateQ]),
      ext_fin1 (by simp [scaledOadmSeq, scaledOadmQ, scaledStateQ]),
      ext_fin1 (by simp [scaledOadmSeq, scaledOadmQ, scaledStateQ])⟩
  | succ t ih =>
    rcases ih with ⟨ih1, ih2, ihu⟩
    set q1 : ℚ := (scaledOadmQ t).1
    set q2 : ℚ := (scaledOadmQ t).2.1
    set qu : ℚ := (scaledOadmQ t).2.2
    set rhoQ : ℚ := (1 / 10 : ℚ) * ((t : ℚ) + 1)
    set gamQ : ℚ := (t : ℚ) + 1
    set z1Q : ℚ := (1 + rhoQ * (q2 - qu) + gamQ * q1) / (1 + rhoQ + gamQ)
    set th1NQ : ℚ := proj01Q z1Q
    set z2Q : ℚ := (rhoQ * (th1NQ + qu) - 3) / (1 / 10 + rhoQ)
    set th2NQ : ℚ := proj01Q z2Q
    set uNQ : ℚ := qu + th1NQ - th2NQ
    have hq_succ : scaledOadmQ (t + 1) = (th1NQ, th2NQ, uNQ) := rfl
    rw [hq_succ]
    let ρ : ℝ := (1 / 10 : ℝ) * ((t : ℝ) + 1)
    let γ : ℝ := (1 : ℝ) * ((t : ℝ) + 1)
    let r₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (th1NQ : ℝ))
    let r₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (th2NQ : ℝ))
    have hρ_eq : (rhoQ : ℝ) = ρ := by dsimp [rhoQ, ρ]; push_cast; ring
    have hγ_eq : (gamQ : ℝ) = γ := by dsimp [gamQ, γ]; push_cast; ring
    have hA1_pos : (0 : ℝ) < 1 + ρ + γ := by positivity
    have hA2_pos : (0 : ℝ) < 1 / 10 + ρ := by positivity
    have hth1_eq : (th1NQ : ℝ) = proj01 (z1Q : ℝ) := ratCast_proj01Q z1Q
    have hth2_eq : (th2NQ : ℝ) = proj01 (z2Q : ℝ) := ratCast_proj01Q z2Q
    have hr₁C : r₁ ∈ C := by
      rw [mem_scaledC_iff]; simp [r₁, hth1_eq, proj01_mem_Icc]
    have hr₂C : r₂ ∈ C := by
      rw [mem_scaledC_iff]; simp [r₂, hth2_eq, proj01_mem_Icc]
    have hz1_mul :
        (1 + ρ + γ) * (z1Q : ℝ) = 1 + ρ * ((q2 : ℝ) - (qu : ℝ)) + γ * (q1 : ℝ) := by
      have hcast :
          (z1Q : ℝ) = (1 + ρ * ((q2 : ℝ) - (qu : ℝ)) + γ * (q1 : ℝ)) / (1 + ρ + γ) := by
        dsimp [z1Q]; rw [← hρ_eq, ← hγ_eq]; push_cast; ring
      rw [hcast, mul_div_cancel₀ _ hA1_pos.ne']
    have hz2_mul : (1 / 10 + ρ) * (z2Q : ℝ) = ρ * ((th1NQ : ℝ) + (qu : ℝ)) - 3 := by
      have hcast : (z2Q : ℝ) = (ρ * ((th1NQ : ℝ) + (qu : ℝ)) - 3) / (1 / 10 + ρ) := by
        dsimp [z2Q]; rw [← hρ_eq]; push_cast; ring
      rw [hcast, mul_div_cancel₀ _ hA2_pos.ne']
    have hθ₁N : (scaledOadmSeq (t + 1)).1 = r₁ := by
      change oadmStepTheta1 (sadmSampleObj 1 1 F θk 0) C ρ γ
        (scaledOadmSeq t).1 (scaledOadmSeq t).2.1 (ρ • (scaledOadmSeq t).2.2) = r₁
      rw [ih1, ih2, ihu]
      refine oadmStepTheta1_fin1_eq ⟨0, h0C⟩ Metric.isClosed_closedBall
        (continuous_sadmSampleObj le_rfl 1 F θk 0).continuousOn
        (strongConvexOn_sadmSampleObj le_rfl 1 F θk 0 (convex_closedBall c (1 / 2)))
        (by positivity) hA1_pos hr₁C fun w hw ↦ ?_
      rw [mem_scaledC_iff] at hw
      have hvar := proj01_variational (z1Q : ℝ) (w 0) hw.1 hw.2
      rw [← hth1_eq] at hvar
      have hnonneg : 0 ≤ (1 + ρ + γ) * (((th1NQ : ℝ) - (z1Q : ℝ)) * (w 0 - (th1NQ : ℝ))) :=
        mul_nonneg hA1_pos.le hvar
      rw [inner_fin1, inner_fin1, norm_sq_fin1, norm_sq_fin1, norm_sq_fin1, norm_sq_fin1,
        scaled_sadmSampleObj_eq, scaled_sadmSampleObj_eq]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, r₁]
      have hid :
          ((1 / 2 : ℝ) * (w 0 - 1) ^ 2 + (ρ * (qu : ℝ)) * (w 0 - (q2 : ℝ)) +
              (ρ / 2) * (w 0 - (q2 : ℝ)) ^ 2 + (γ / 2) * (w 0 - (q1 : ℝ)) ^ 2) -
            ((1 / 2 : ℝ) * ((th1NQ : ℝ) - 1) ^ 2 + (ρ * (qu : ℝ)) * ((th1NQ : ℝ) - (q2 : ℝ)) +
              (ρ / 2) * ((th1NQ : ℝ) - (q2 : ℝ)) ^ 2 + (γ / 2) * ((th1NQ : ℝ) - (q1 : ℝ)) ^ 2) =
            ((1 + ρ + γ) / 2) * (w 0 - (th1NQ : ℝ)) ^ 2 +
              (1 + ρ + γ) * (((th1NQ : ℝ) - (z1Q : ℝ)) * (w 0 - (th1NQ : ℝ))) +
              ((1 + ρ + γ) * (z1Q : ℝ) -
                (1 + ρ * ((q2 : ℝ) - (qu : ℝ)) + γ * (q1 : ℝ))) * (w 0 - (th1NQ : ℝ)) := by
        ring
      rw [hid, hz1_mul, sub_self, zero_mul, add_zero]
      linarith
    have hθ₂N : (scaledOadmSeq (t + 1)).2.1 = r₂ := by
      change oadmStepTheta2 g C ρ (scaledOadmSeq (t + 1)).1 (ρ • (scaledOadmSeq t).2.2) = r₂
      rw [hθ₁N, ihu]
      refine oadmStepTheta2_fin1_eq ⟨0, h0C⟩ Metric.isClosed_closedBall hg.2.2.1 hg.2.2.2.1
        (by positivity) hA2_pos hr₂C fun w hw ↦ ?_
      rw [mem_scaledC_iff] at hw
      have hvar := proj01_variational (z2Q : ℝ) (w 0) hw.1 hw.2
      rw [← hth2_eq] at hvar
      have hnonneg :
          0 ≤ (1 / 10 + ρ) * (((th2NQ : ℝ) - (z2Q : ℝ)) * (w 0 - (th2NQ : ℝ))) :=
        mul_nonneg hA2_pos.le hvar
      dsimp only [g]
      rw [inner_fin1, inner_fin1, norm_sq_fin1, norm_sq_fin1, norm_sq_fin1, norm_sq_fin1]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, r₁, r₂]
      have hid :
          ((1 / 20 : ℝ) * (w 0) ^ 2 + 3 * w 0 + (ρ * (qu : ℝ)) * ((th1NQ : ℝ) - w 0) +
              (ρ / 2) * ((th1NQ : ℝ) - w 0) ^ 2) -
            ((1 / 20 : ℝ) * (th2NQ : ℝ) ^ 2 + 3 * (th2NQ : ℝ) +
              (ρ * (qu : ℝ)) * ((th1NQ : ℝ) - (th2NQ : ℝ)) +
              (ρ / 2) * ((th1NQ : ℝ) - (th2NQ : ℝ)) ^ 2) =
            ((1 / 10 + ρ) / 2) * (w 0 - (th2NQ : ℝ)) ^ 2 +
              (1 / 10 + ρ) * (((th2NQ : ℝ) - (z2Q : ℝ)) * (w 0 - (th2NQ : ℝ))) +
              ((1 / 10 + ρ) * (z2Q : ℝ) -
                (ρ * ((th1NQ : ℝ) + (qu : ℝ)) - 3)) * (w 0 - (th2NQ : ℝ)) := by
        ring
      rw [hid, hz2_mul, sub_self, zero_mul, add_zero]
      linarith
    have huN : (scaledOadmSeq (t + 1)).2.2 =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (uNQ : ℝ)) := by
      change (scaledOadmSeq t).2.2 + (scaledOadmSeq (t + 1)).1 - (scaledOadmSeq (t + 1)).2.1 = _
      rw [ihu, hθ₁N, hθ₂N]
      refine ext_fin1 ?_
      simp only [PiLp.add_apply, PiLp.sub_apply, r₁, r₂, uNQ]
      push_cast
      ring
    exact ⟨hθ₁N, hθ₂N, huN⟩

/-- Explicit counterexample refuting Lemma 1 (``, `suppl.tex`, lines 58--61)
under the literal scaled dual update `` (`(10c)`, `main.tex`, line 484)
with time-varying penalty $\rho_t = \beta (t + 1)$. -/
theorem scaledDual_oadm_regret_counterexample :
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall c (1 / 2)
    let θk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let θStar : EuclideanSpace ℝ (Fin 1) := 0
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 20 : ℝ) * ‖θ‖ ^ 2 + 3 * θ 0
    let seq : ℕ →
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      Nat.rec (0, 0, 0) fun t prev ↦
        let ρ : ℝ := (1 / 10 : ℝ) * ((t : ℝ) + 1)
        let γ : ℝ := (1 : ℝ) * ((t : ℝ) + 1)
        let θ₁Next := oadmStepTheta1 (sadmSampleObj 1 1 F θk (x 0)) C ρ γ
          prev.1 prev.2.1 (ρ • prev.2.2)
        let θ₂Next := oadmStepTheta2 g C ρ θ₁Next (ρ • prev.2.2)
        (θ₁Next, θ₂Next, prev.2.2 + θ₁Next - θ₂Next)
    let θ₁ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (seq t).1
    let θ₂ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (seq t).2.1
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (seq t).2.2
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ C ∧ Convex ℝ C ∧ IsClosed C ∧ Bornology.IsBounded C ∧
      Metric.diam C = 1) ∧
    (θk ∈ C ∧ θStar ∈ C ∧
      (∀ θ ∈ C, sadmAvgObj 1 1 F x θk θStar + g θStar ≤ sadmAvgObj 1 1 F x θk θ + g θ) ∧
      (∀ θ ∈ C, θ ≠ θStar →
        sadmAvgObj 1 1 F x θk θStar + g θStar < sadmAvgObj 1 1 F x θk θ + g θ)) ∧
    ((∀ i : Fin 1, ContDiff ℝ 1 (fun θ ↦ F θ (x i))) ∧
      (∀ i : Fin 1, ∀ θ ∈ C, |F θ (x i) 0| ≤ 0) ∧
      (∀ i : Fin 1, ∀ θ ∈ C, |jacobianEntry F (x i) θ 0 0| ≤ 0)) ∧
    (g 0 = 0 ∧ (∀ θ ∈ C, 0 ≤ g θ) ∧ ContinuousOn g C ∧ StrongConvexOn C (1 / 10) g ∧
      ∀ v₁ ∈ C, ∀ v₂ ∈ C, |g v₁ - g v₂| ≤ (31 / 10) * ‖v₁ - v₂‖) ∧
    (u 0 = 0 ∧ θ₁ 0 = 0 ∧ θ₂ 0 = 0 ∧ (∀ t : ℕ, θ₁ t ∈ C ∧ θ₂ t ∈ C) ∧
      ∀ t : ℕ,
        θ₁ (t + 1) = oadmStepTheta1 (sadmSampleObj 1 1 F θk (x 0)) C
          ((1 / 10 : ℝ) * ((t : ℝ) + 1)) ((1 : ℝ) * ((t : ℝ) + 1))
          (θ₁ t) (θ₂ t) (((1 / 10 : ℝ) * ((t : ℝ) + 1)) • u t) ∧
        θ₂ (t + 1) = oadmStepTheta2 g C
          ((1 / 10 : ℝ) * ((t : ℝ) + 1))
          (θ₁ (t + 1)) (((1 / 10 : ℝ) * ((t : ℝ) + 1)) • u t) ∧
        u (t + 1) = u t + θ₁ (t + 1) - θ₂ (t + 1)) ∧
    (((1 : ℝ) ^ (1 / (1 : ℝ)) * 1 * 0 + 1 * Metric.diam C) ^ 2 / (2 * 1) * Real.log (23 + 1) +
        ((1 / 10 + 1) / 2) * (Metric.diam C) ^ 2 <
      ∑ t ∈ Finset.range 23,
        (sadmSampleObj 1 1 F θk (x 0) (θ₁ t) + g (θ₂ (t + 1)) -
          (sadmSampleObj 1 1 F θk (x 0) θStar + g θStar))) := by
  intro c C θk θStar x F g seq θ₁ θ₂ u
  have h0C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by rw [mem_scaledC_iff]; norm_num
  have hC_diam : Metric.diam C = 1 := by
    simpa [C] using diam_closedBall_fin1 c (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hθkC : θk ∈ C := by rw [mem_scaledC_iff]; norm_num [θk]
  have havg_eq : ∀ θ : EuclideanSpace ℝ (Fin 1),
      sadmAvgObj 1 1 F x θk θ + g θ = (11 / 20 : ℝ) * (θ 0) ^ 2 + 2 * θ 0 + 1 / 2 := by
    intro θ
    rw [sadmAvgObj_apply, Fin.sum_univ_one]
    simp only [x, Nat.cast_one, div_one, one_mul]
    rw [show F = fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) from rfl,
      show θk = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) from rfl, scaled_sadmSampleObj_eq]
    dsimp [g]
    rw [norm_sq_fin1]
    ring
  have havg_star : sadmAvgObj 1 1 F x θk θStar + g θStar = 1 / 2 := by
    rw [havg_eq θStar]
    simp [θStar]
  have hmin : ∀ θ ∈ C,
      sadmAvgObj 1 1 F x θk θStar + g θStar ≤ sadmAvgObj 1 1 F x θk θ + g θ := by
    intro θ hθ
    rw [mem_scaledC_iff] at hθ
    rw [havg_star, havg_eq θ]
    nlinarith
  have huniq : ∀ θ ∈ C, θ ≠ θStar →
      sadmAvgObj 1 1 F x θk θStar + g θStar < sadmAvgObj 1 1 F x θk θ + g θ := by
    intro θ hθ hne
    rw [mem_scaledC_iff] at hθ
    have hne0 : θ 0 ≠ 0 := fun h0 ↦ hne (ext_fin1 (by simpa [θStar] using h0))
    have hpos0 : 0 < θ 0 := lt_of_le_of_ne hθ.1 (Ne.symm hne0)
    rw [havg_star, havg_eq θ]
    nlinarith
  have hF_cd : ∀ i : Fin 1, ContDiff ℝ 1 (fun θ ↦ F θ (x i)) := fun _ ↦ contDiff_const
  have hF_bnd : ∀ i : Fin 1, ∀ θ ∈ C, |F θ (x i) 0| ≤ 0 := fun _ _ _ ↦ by simp [F]
  have hJac_bnd : ∀ i : Fin 1, ∀ θ ∈ C, |jacobianEntry F (x i) θ 0 0| ≤ 0 := by
    intro i θ _
    rw [jacobianEntry_def]
    have hf : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) θ =
        0 := by
      ext v j; simp
    simp [F, hf]
  have hseq : ∀ t : ℕ, seq t = scaledOadmSeq t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (let ρ : ℝ := (1 / 10 : ℝ) * ((t : ℝ) + 1)
        let γ : ℝ := (1 : ℝ) * ((t : ℝ) + 1)
        let θ₁Next := oadmStepTheta1 (sadmSampleObj 1 1 F θk (x 0)) C ρ γ
          (seq t).1 (seq t).2.1 (ρ • (seq t).2.2)
        let θ₂Next := oadmStepTheta2 g C ρ θ₁Next (ρ • (seq t).2.2)
        (θ₁Next, θ₂Next, (seq t).2.2 + θ₁Next - θ₂Next)) = scaledOadmSeq (t + 1)
      rw [ih]
      rfl
  have hmem : ∀ t : ℕ, θ₁ t ∈ C ∧ θ₂ t ∈ C := by
    intro t
    have hq := scaledOadmQ_mem_Icc t
    have hr := scaledOadmSeq_eq_rat t
    refine ⟨?_, ?_⟩
    · dsimp [θ₁]
      rw [hseq t, hr.1, mem_scaledC_iff]
      simpa using hq.1
    · dsimp [θ₂]
      rw [hseq t, hr.2.1, mem_scaledC_iff]
      simpa using hq.2
  have hsum : ∀ T : ℕ,
      ∑ t ∈ Finset.range T,
        (sadmSampleObj 1 1 F θk (x 0) (θ₁ t) + g (θ₂ (t + 1)) -
          (sadmSampleObj 1 1 F θk (x 0) θStar + g θStar)) =
        (scaledRegretQ T : ℝ) := by
    intro T
    induction T with
    | zero => simp [scaledRegretQ, scaledStateQ]
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      have hreg : (scaledRegretQ (T + 1) : ℝ) = (scaledRegretQ T : ℝ) +
          ((1 / 2 : ℝ) * (((scaledOadmQ T).1 : ℝ) - 1) ^ 2 +
            (1 / 20 : ℝ) * (((scaledOadmQ (T + 1)).2.1 : ℝ)) ^ 2 +
            3 * (((scaledOadmQ (T + 1)).2.1 : ℝ)) - 1 / 2) := by
        simp only [scaledRegretQ, scaledOadmQ, scaledStateQ]
        push_cast
        ring
      rw [hreg]
      have h1 : θ₁ T = WithLp.toLp 2 (fun _ : Fin 1 ↦ ((scaledOadmQ T).1 : ℝ)) := by
        dsimp [θ₁]; rw [hseq T]; exact (scaledOadmSeq_eq_rat T).1
      have h2 : θ₂ (T + 1) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ ((scaledOadmQ (T + 1)).2.1 : ℝ)) := by
        dsimp [θ₂]; rw [hseq (T + 1)]; exact (scaledOadmSeq_eq_rat (T + 1)).2.1
      rw [h1, h2]
      have hs1 : sadmSampleObj 1 1 F θk (x 0)
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ ((scaledOadmQ T).1 : ℝ))) =
          (1 / 2 : ℝ) * (((scaledOadmQ T).1 : ℝ) - 1) ^ 2 := by
        simpa [F, θk, x] using scaled_sadmSampleObj_eq (x 0)
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ ((scaledOadmQ T).1 : ℝ)))
      have hsStar : sadmSampleObj 1 1 F θk (x 0) θStar = 1 / 2 := by
        have h0 := scaled_sadmSampleObj_eq (x 0) θStar
        simpa [F, θk, x, θStar] using h0
      rw [hs1, hsStar]
      dsimp [g]
      rw [norm_sq_fin1, norm_sq_fin1]
      simp only [θStar, PiLp.zero_apply]
      ring
  have hlog24 : Real.log 24 < (16 : ℝ) / 5 :=
    log_lt_of_pow_lt (a := 24) (k := 5) (m := 16) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hq23 : (11 / 5 : ℝ) < (scaledRegretQ 23 : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr scaledRegretQ_23_gt
    norm_num at h
    exact h
  have hrhs :
      ((1 : ℝ) ^ (1 / (1 : ℝ)) * 1 * 0 + 1 * Metric.diam C) ^ 2 / (2 * 1) * Real.log (23 + 1) +
        ((1 / 10 + 1) / 2) * (Metric.diam C) ^ 2 < 11 / 5 := by
    rw [hC_diam]
    norm_num
    linarith
  refine ⟨⟨h0C, convex_closedBall c (1 / 2), Metric.isClosed_closedBall,
    Metric.isBounded_closedBall, hC_diam⟩, ⟨hθkC, h0C, hmin, huniq⟩,
    ⟨hF_cd, hF_bnd, hJac_bnd⟩, scaled_g_props,
    ⟨rfl, rfl, rfl, hmem, fun t ↦ ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  linarith [hsum 23]

end Papers.arxiv_2106_10759
