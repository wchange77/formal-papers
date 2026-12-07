module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. P. Ferreira, M. L. N. Goncalves, P. R.
   Oliveira, "Local convergence analysis of inexact Gauss-Newton like methods under majorant
   condition", arXiv:1008.1916v1, https://arxiv.org/abs/1008.1916. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1008_1916.LocalConvergence
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smale's Condition and Analytic Local Convergence

Formalization of Smale's `γ` parameter, the analytic second-derivative majorization lemma, the
general second-derivative criterion for the majorant condition, and the repaired local convergence
theorem and exact-residual corollary under Smale's condition from Ferreira, Goncalves, and
Oliveira, *Local convergence analysis of inexact Gauss-Newton like methods under majorant
condition* (`arXiv:1008.1916v1`, Section 3.2). Counterexamples and overdetermined analytic
witnesses are in `Papers.«arxiv-1008.1916».SmaleWitnesses`.

## Main declarations

* `smaleGamma`, `smaleGamma_def`, `smaleGamma_nonneg`, `norm_taylorCoeff_le_smaleGamma_pow`:
  Smale's `γ` invariant and Taylor coefficient bound.
* `norm_iteratedFDeriv_two_le_smale_on_ball`, `norm_iteratedFDeriv_two_le_smale`:
  analytic second-derivative growth bound on open balls inside the analyticity domain.
* `majorantCondition_of_norm_iteratedFDeriv_two_le`: second-derivative majorant criterion.
* `smaleRadius`, `smaleRadius_def`, `smaleRadius_zero_theta`: closed-form convergence radius under
  Smale's condition and its exact-residual (`ϑ = 0`) specialization.
* `smaleInexactGaussNewton_converges`, `smaleInexactGaussNewton_converges_of_pos`,
  `smaleGaussNewtonLike_converges`, `smaleGaussNewtonLike_converges_of_pos`: repaired Smale-type
  local convergence theorem and exact-residual corollary for analytic maps.

## Source correspondence

* Section 3.2, Eq. (17): `smaleGamma`, `smaleGamma_def`, `smaleGamma_nonneg`,
  `norm_taylorCoeff_le_smaleGamma_pow`.
* Section 3.2, Lemma 19: `norm_iteratedFDeriv_two_le_smale_on_ball`,
  `norm_iteratedFDeriv_two_le_smale`.
* Section 3.2, Lemma 20 (Eq. (19)):
  `majorantCondition_of_norm_iteratedFDeriv_two_le`.
* Section 3.2, Theorem 18 (Eq. (18)):
  `smaleRadius`, `smaleRadius_def`, `smaleInexactGaussNewton_converges`,
  `smaleInexactGaussNewton_converges_of_pos`.
* Section 3.2, Corollary 21:
  `smaleRadius_zero_theta`, `smaleGaussNewtonLike_converges`,
  `smaleGaussNewtonLike_converges_of_pos`.

## Formalization notes

* In Section 3.2, Theorem 18 and Corollary 21 assume `F : Ω → ℍ₂`
  is `C^1` rather than analytic on `Ω`, although the proof invokes Lemma 19. A
  `C^∞` bump perturbation near a stationary point in `B(0, r) \ {0}` satisfies all stated
  hypotheses (including closed range everywhere) while stalling the iteration
  (`not_smale_converges_of_contDiff` in `Papers.«arxiv-1008.1916».SmaleWitnesses`). We formalize
  the repaired statements with `AnalyticOnNhd 𝕜 F Ω` on `min κ (1 / γ)` without requiring
  `B(xStar, 1 / γ) ⊆ Ω`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProduct InnerProductSpace Interval Nat NNReal

namespace Papers.arxiv_1008_1916

/-! ### Smale's `γ` invariant (Eq. (17)) -/

section SmaleGamma

/-- Smale's `γ` invariant at `xStar`: supremum of `‖F^{(n)}(xStar) / n!‖ ^ (1 / (n - 1))` over
all orders `n ≥ 2` (`n = m + 2`). -/
noncomputable def smaleGamma (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (F : X → Y) (xStar : X) : ℝ :=
  sSup (Set.range fun m : ℕ ↦
    ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1)))

/-- Definitional unfolding lemma for `smaleGamma`. -/
theorem smaleGamma_def (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (F : X → Y) (xStar : X) :
    smaleGamma 𝕜 F xStar =
      sSup (Set.range fun m : ℕ ↦
        ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))) :=
  rfl

/-- Nonnegativity of `smaleGamma 𝕜 F xStar`. -/
theorem smaleGamma_nonneg (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (F : X → Y) (xStar : X) :
    0 ≤ smaleGamma 𝕜 F xStar := by
  rw [smaleGamma_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨m, rfl⟩
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- Taylor coefficient power bound `‖F^{(m+2)}(xStar) / (m+2)!‖ ≤ γ ^ (m + 1)` under
boundedness of `smaleGamma 𝕜 F xStar`. -/
theorem norm_taylorCoeff_le_smaleGamma_pow {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {F : X → Y} {xStar : X}
    (hBdd : BddAbove (Set.range fun m : ℕ ↦
      ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))))
    (m : ℕ) :
    ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ≤ smaleGamma 𝕜 F xStar ^ (m + 1) := by
  set a : ℝ := ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg ha_nn _) (le_csSup hBdd ⟨m, rfl⟩) (m + 1)
  have hleft : (a ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ (m + 1) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_nn,
      show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
      one_div_mul_cancel (by positivity : (m : ℝ) + 1 ≠ 0), Real.rpow_one]
  rwa [hleft] at hpow

end SmaleGamma

/-! ### Analytic second-derivative bound (Lemma 19) -/

section SmaleSecondDeriv

private lemma two_mul_choose_two_add (l : ℕ) :
    2 * Nat.choose (2 + l) l = (l + 2) * (l + 1) := by
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ 2 + l)
  have hfac : (2 + l)! = (l + 2) * (l + 1) * l ! := by
    rw [add_comm 2 l, Nat.factorial_succ, Nat.factorial_succ]; ring
  rw [show 2 + l - l = 2 by omega, Nat.factorial_two, hfac] at hch
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos l) (by linarith)

private lemma card_finset_fin_eq_choose (k l : ℕ) :
    Fintype.card { s : Finset (Fin (k + l)) // s.card = l } = Nat.choose (k + l) l := by
  rw [Fintype.card_subtype, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma norm_iteratedFDeriv_two_sum_le {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] {p : FormalMultilinearSeries 𝕜 X Y} {y : X}
    (hy : (‖y‖₊ : ℝ≥0∞) < p.radius) :
    ‖iteratedFDeriv 𝕜 2 p.sum y‖ ≤ 2 * ‖p.changeOrigin y 2‖ := by
  have hser : HasFPowerSeriesOnBall p.sum (p.changeOrigin y) y (p.radius - ‖y‖₊) := by
    simpa only [zero_add] using (p.hasFPowerSeriesOnBall (lt_of_le_of_lt bot_le hy)).changeOrigin hy
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [hser.iteratedFDeriv_eq_sum_of_completeSpace v]
  calc
    ‖∑ σ : Equiv.Perm (Fin 2), p.changeOrigin y 2 (fun i ↦ v (σ i))‖
        ≤ ∑ σ : Equiv.Perm (Fin 2), ‖p.changeOrigin y 2 (fun i ↦ v (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin 2), ‖p.changeOrigin y 2‖ * ∏ i : Fin 2, ‖v (σ i)‖ :=
          Finset.sum_le_sum fun σ _ ↦ ContinuousMultilinearMap.le_opNorm _ _
    _ = ∑ _σ : Equiv.Perm (Fin 2), ‖p.changeOrigin y 2‖ * ∏ i : Fin 2, ‖v i‖ :=
          Finset.sum_congr rfl fun σ _ ↦ by
            congr 1; exact Fintype.prod_equiv σ _ (fun i ↦ ‖v i‖) fun _ ↦ rfl
    _ = 2 * ‖p.changeOrigin y 2‖ * ∏ i : Fin 2, ‖v i‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            Nat.factorial_two, nsmul_eq_mul]; push_cast; ring

/-- Smale second-derivative estimate on any open ball `Metric.ball xStar R ⊆ Ω` with
`R ≤ 1 / smaleGamma 𝕜 F xStar` when `0 < smaleGamma 𝕜 F xStar`. -/
theorem norm_iteratedFDeriv_two_le_smale_on_ball {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] {Ω : Set X} {F : X → Y} {xStar x : X} {R : ℝ}
    (hF : AnalyticOnNhd 𝕜 F Ω) (hxStar : xStar ∈ Ω) (hR : 0 < R)
    (hBdd : BddAbove (Set.range fun m : ℕ ↦
      ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))))
    (hsub : Metric.ball xStar R ⊆ Ω)
    (hR_le : 0 < smaleGamma 𝕜 F xStar → R ≤ 1 / smaleGamma 𝕜 F xStar)
    (hx : x ∈ Metric.ball xStar R) :
    ‖iteratedFDeriv 𝕜 2 F x‖ ≤
      2 * smaleGamma 𝕜 F xStar / (1 - smaleGamma 𝕜 F xStar * ‖x - xStar‖) ^ 3 := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  let γ : ℝ := smaleGamma 𝕜 F xStar
  have hγ_nn : 0 ≤ γ := smaleGamma_nonneg 𝕜 F xStar
  let p : FormalMultilinearSeries 𝕜 X Y := fun n ↦ (n ! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 n F xStar
  have hp_coeff := norm_taylorCoeff_le_smaleGamma_pow hBdd
  have hR_rad : ENNReal.ofReal R ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt_R : (r : ℝ) < R := by
      simpa only [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] using hr
    refine p.le_radius_of_bound (max (max ‖p 0‖ (‖p 1‖ * r)) r) fun n ↦ ?_
    rcases n with _ | _ | m
    · rw [pow_zero, mul_one]; exact (le_max_left _ _).trans (le_max_left _ _)
    · rw [pow_one]; exact (le_max_right _ _).trans (le_max_left _ _)
    · have hpow_le : γ ^ (m + 1) * (r : ℝ) ^ (m + 2) ≤ (r : ℝ) := by
        rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
        · simp [← hγ0]
        · have hγr_lt : γ * (r : ℝ) < 1 :=
            (mul_lt_mul_of_pos_left (hr_lt_R.trans_le (hR_le hγ_pos)) hγ_pos).trans_eq
              (mul_one_div_cancel hγ_pos.ne')
          rw [show γ ^ (m + 1) * (r : ℝ) ^ (m + 2) = (r : ℝ) * (γ * (r : ℝ)) ^ (m + 1) by
            rw [pow_succ', mul_pow]; ring]
          exact mul_le_of_le_one_right r.coe_nonneg
            (pow_le_one₀ (mul_nonneg hγ_nn r.coe_nonneg) hγr_lt.le)
      exact ((mul_le_mul_of_nonneg_right (hp_coeff m)
        (pow_nonneg r.coe_nonneg _)).trans hpow_le).trans (le_max_right _ _)
  have hp_pos : 0 < p.radius := (ENNReal.ofReal_pos.2 hR).trans_le hR_rad
  have hsum_an : AnalyticOnNhd 𝕜 (fun z ↦ p.sum (z - xStar)) (Metric.ball xStar R) := by
    have hps := (p.hasFPowerSeriesOnBall hp_pos).comp_sub xStar
    rw [zero_add] at hps
    refine hps.analyticOnNhd.mono fun z hz ↦ ?_
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, eNorm_eq_nnNorm]
    exact lt_of_lt_of_le (by
      simpa only [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_lt_ofReal_iff hR,
        Metric.mem_ball, dist_eq_norm] using hz) hR_rad
  have hev : F =ᶠ[𝓝 xStar] fun z ↦ p.sum (z - xStar) := by
    obtain ⟨q, _, hq⟩ := hF xStar hxStar
    filter_upwards [Metric.eball_mem_nhds xStar hq.r_pos] with z hz
    have hs := hq.hasSum_iteratedFDeriv (by
      simpa only [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] using hz)
    rw [add_sub_cancel] at hs; exact hs.tsum_eq.symm
  let y : X := x - xStar
  have hy_norm : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm, y] using hx
  have hy_rad : (‖y‖₊ : ℝ≥0∞) < p.radius := lt_of_lt_of_le (by
    simpa only [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_lt_ofReal_iff hR] using
      hy_norm) hR_rad
  have h2_le : ‖iteratedFDeriv 𝕜 2 F x‖ ≤ 2 * ‖p.changeOrigin y 2‖ := by
    have heq_ball := (hF.mono hsub).eqOn_of_preconnected_of_eventuallyEq hsum_an
      (convex_ball xStar R).isPreconnected (Metric.mem_ball_self hR) hev
    have hev_x : F =ᶠ[𝓝 x] fun z ↦ p.sum (z - xStar) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) heq_ball
    rw [(hev_x.iteratedFDeriv 𝕜 2).eq_of_nhds, iteratedFDeriv_comp_sub]
    exact norm_iteratedFDeriv_two_sum_le hy_rad
  have hs_summ := p.changeOriginSeries_summable_aux₂ hy_rad 2
  have hfiber : ∀ l : ℕ,
      (∑' s : { s : Finset (Fin (2 + l)) // s.card = l }, ‖p (2 + l)‖₊ * ‖y‖₊ ^ l) =
        (Nat.choose (2 + l) l : ℝ≥0) * (‖p (2 + l)‖₊ * ‖y‖₊ ^ l) := fun l ↦ by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_finset_fin_eq_choose 2 l,
      nsmul_eq_mul]
  have hbase_summ :
      Summable fun l : ℕ ↦ (Nat.choose (2 + l) l : ℝ≥0) * (‖p (2 + l)‖₊ * ‖y‖₊ ^ l) :=
    (NNReal.summable_sigma.1 hs_summ).2.congr hfiber
  have hnn_coe :
      ‖p.changeOrigin y 2‖ ≤ ∑' l : ℕ, (Nat.choose (2 + l) l : ℝ) * (‖p (2 + l)‖ * ‖y‖ ^ l) := by
    have htsum_eq :
        (∑' s : Σ l : ℕ, { s : Finset (Fin (2 + l)) // s.card = l },
            ‖p (2 + s.1)‖₊ * ‖y‖₊ ^ s.1) =
          ∑' l : ℕ, (Nat.choose (2 + l) l : ℝ≥0) * (‖p (2 + l)‖₊ * ‖y‖₊ ^ l) := by
      rw [hs_summ.tsum_sigma' fun _ ↦ Summable.of_finite]; exact tsum_congr hfiber
    have h1 := NNReal.coe_le_coe.2 ((p.nnNorm_changeOrigin_le 2 hy_rad).trans_eq htsum_eq)
    rw [NNReal.coe_tsum] at h1
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, coe_nnNorm, NNReal.coe_pow] using h1
  have hrhs_summ : Summable fun l : ℕ ↦ ((l + 2 : ℝ) * (l + 1)) * (γ ^ (l + 1) * ‖y‖ ^ l) := by
    rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
    · exact summable_zero.congr fun l ↦ by simp [← hγ0]
    · have hγy_lt : γ * ‖y‖ < 1 :=
        (mul_lt_mul_of_pos_left (hy_norm.trans_le (hR_le hγ_pos)) hγ_pos).trans_eq
          (mul_one_div_cancel hγ_pos.ne')
      exact ((summable_add_two_mul_add_one_mul_pow
          (mul_nonneg hγ_nn (norm_nonneg y)) hγy_lt).mul_left γ).congr fun l ↦ by
        rw [pow_succ', mul_pow]; ring
  have hreal_le :
      2 * ‖p.changeOrigin y 2‖ ≤ ∑' l : ℕ, ((l + 2 : ℝ) * (l + 1)) * (γ ^ (l + 1) * ‖y‖ ^ l) := by
    have hlhs_summ :
        Summable fun l : ℕ ↦ (2 : ℝ) * ((Nat.choose (2 + l) l : ℝ) * (‖p (2 + l)‖ * ‖y‖ ^ l)) :=
      (NNReal.summable_coe.2 hbase_summ).const_smul 2 |>.congr fun l ↦ by simp
    have h2mul := mul_le_mul_of_nonneg_left hnn_coe zero_le_two
    rw [← tsum_mul_left] at h2mul
    refine h2mul.trans (hlhs_summ.tsum_le_tsum (fun l ↦ ?_) hrhs_summ)
    have hch_coe : (2 : ℝ) * (Nat.choose (2 + l) l : ℝ) = (l + 2 : ℝ) * (l + 1) := by
      exact_mod_cast two_mul_choose_two_add l
    have hpl : ‖p (2 + l)‖ ≤ γ ^ (l + 1) := by
      dsimp only [p]; rw [add_comm 2 l]; exact hp_coeff l
    calc
      (2 : ℝ) * ((Nat.choose (2 + l) l : ℝ) * (‖p (2 + l)‖ * ‖y‖ ^ l))
          = ((l + 2 : ℝ) * (l + 1)) * (‖p (2 + l)‖ * ‖y‖ ^ l) := by rw [← hch_coe]; ring
      _ ≤ ((l + 2 : ℝ) * (l + 1)) * (γ ^ (l + 1) * ‖y‖ ^ l) := by gcongr
  refine (h2_le.trans hreal_le).trans_eq ?_
  rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
  · rw [show smaleGamma 𝕜 F xStar = γ from rfl, ← hγ0]; simp
  · have hγy_lt : γ * ‖y‖ < 1 :=
      (mul_lt_mul_of_pos_left (hy_norm.trans_le (hR_le hγ_pos)) hγ_pos).trans_eq
        (mul_one_div_cancel hγ_pos.ne')
    have hfactor :
        (∑' l : ℕ, ((l + 2 : ℝ) * (l + 1)) * (γ ^ (l + 1) * ‖y‖ ^ l)) =
          γ * ∑' l : ℕ, ((l + 2 : ℝ) * (l + 1)) * (γ * ‖y‖) ^ l := by
      rw [← tsum_mul_left]; exact tsum_congr fun l ↦ by rw [pow_succ', mul_pow]; ring
    rw [hfactor, tsum_add_two_mul_add_one_mul_pow (mul_nonneg hγ_nn (norm_nonneg y)) hγy_lt]; ring

/-- Smale second-derivative estimate `‖F''(x)‖ ≤ 2 * γ / (1 - γ * ‖x - xStar‖) ^ 3` on the open
ball `Metric.ball xStar (1 / smaleGamma 𝕜 F xStar) ⊆ Ω`. -/
theorem norm_iteratedFDeriv_two_le_smale {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] {Ω : Set X} {F : X → Y} {xStar x : X}
    (hF : AnalyticOnNhd 𝕜 F Ω) (hxStar : xStar ∈ Ω)
    (hBdd : BddAbove (Set.range fun m : ℕ ↦
      ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))))
    (hsub : Metric.ball xStar (1 / smaleGamma 𝕜 F xStar) ⊆ Ω)
    (hx : x ∈ Metric.ball xStar (1 / smaleGamma 𝕜 F xStar)) :
    ‖iteratedFDeriv 𝕜 2 F x‖ ≤
      2 * smaleGamma 𝕜 F xStar / (1 - smaleGamma 𝕜 F xStar * ‖x - xStar‖) ^ 3 := by
  rcases eq_or_lt_of_le (smaleGamma_nonneg 𝕜 F xStar) with hγ0 | hγ_pos
  · exfalso; have hlt := Metric.mem_ball.1 hx; rw [← hγ0, div_zero] at hlt
    exact (not_lt.2 dist_nonneg) hlt
  · exact norm_iteratedFDeriv_two_le_smale_on_ball hF hxStar (one_div_pos.2 hγ_pos) hBdd hsub
      (fun _ ↦ le_rfl) hx

end SmaleSecondDeriv

/-! ### Second-derivative criterion for the majorant condition (Lemma 20, Eq. (19)) -/

section MajorantFromSecondDeriv

/-- Sufficient second-derivative criterion for the majorant condition: if
`‖F''(x)‖ ≤ f''(‖x - xStar‖)` on `Ω ∩ Metric.ball xStar R` where `f'` is differentiable with
continuous derivative `f''` on `[0, R)`, then `F` and `f'` satisfy the majorant condition on
`Metric.ball xStar (domainKappa Ω xStar R)`. -/
theorem majorantCondition_of_norm_iteratedFDeriv_two_le {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] {Ω : Set X} {F : X → Y} {xStar : X} {R : ℝ} {f' f'' : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn 𝕜 2 F Ω) (hR : 0 < R)
    (hderiv' : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f' (f'' t) (Set.Ico 0 R) t)
    (hf''_cont : ContinuousOn f'' (Set.Ico 0 R))
    (hbound : ∀ x ∈ Ω, ‖x - xStar‖ < R → ‖iteratedFDeriv 𝕜 2 F x‖ ≤ f'' ‖x - xStar‖) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
        f' ‖y - xStar‖ - f' (τ * ‖y - xStar‖) := by
  intro τ hτ y hy
  by_cases hyeq : y = xStar
  · subst hyeq; simp
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  let : NormedSpace ℝ Y := .restrictScalars ℝ 𝕜 Y
  set t : ℝ := ‖y - xStar‖
  have ht_pos : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hyeq)
  have hy_κ : t < domainKappa Ω xStar R := by simpa only [Metric.mem_ball, dist_eq_norm, t] using hy
  have ht_R : t < R := hy_κ.trans_le (domainKappa_le Ω xStar hR.le)
  let γ : ℝ → X := fun s ↦ xStar + (s : 𝕜) • (y - xStar)
  have hγ_norm : ∀ s ∈ Set.Icc τ 1, ‖γ s - xStar‖ = s * t := fun s hs ↦ by
    simp only [γ, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (hτ.1.trans hs.1), t]
  have hγ_mem : ∀ s ∈ Set.Icc τ 1, γ s ∈ Ω := fun s hs ↦
    ball_domainKappa_subset Ω xStar R (by
      rw [Metric.mem_ball, dist_eq_norm, hγ_norm s hs]
      exact (mul_le_of_le_one_left ht_pos.le hs.2).trans_lt hy_κ)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (y - xStar) s := by
    intro s
    let L : ℝ →L[ℝ] X := (RCLike.ofRealCLM (K := 𝕜)).smulRight (y - xStar)
    have hL := L.hasFDerivAt.hasDerivAt (x := s)
    have hL1 : L 1 = y - xStar := by simp [L]
    have hL_eq : (fun u : ℝ ↦ xStar + L u) = γ := by funext u; simp [γ, L]
    rw [hL1] at hL; rw [← hL_eq]; exact hL.const_add xStar
  have hF' : ContDiffOn 𝕜 1 (fderiv 𝕜 F) Ω := hF.fderiv_of_isOpen hΩ (by norm_num)
  have hf2_γ_cont : ContinuousOn (fun s : ℝ ↦ fderiv 𝕜 (fderiv 𝕜 F) (γ s) (y - xStar))
      (Set.Icc τ 1) :=
    ((hF'.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp
      (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt) hγ_mem).clm_apply continuousOn_const
  have hftc_DF :
      ∫ s in τ..1, fderiv 𝕜 (fderiv 𝕜 F) (γ s) (y - xStar) = fderiv 𝕜 F y - fderiv 𝕜 F (γ τ) := by
    have hγ1 : γ 1 = y := by simp [γ]
    conv_rhs => rw [← hγ1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ fderiv 𝕜 F (γ s))
      (fun s hs ↦ ?_) (hf2_γ_cont.intervalIntegrable_of_Icc hτ.2)
    have hdiff_at : DifferentiableAt 𝕜 (fderiv 𝕜 F) (γ s) :=
      (hF'.differentiableOn one_ne_zero).differentiableAt
        (hΩ.mem_nhds (hγ_mem s (Set.uIcc_of_le hτ.2 ▸ hs)))
    exact (hdiff_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hγ_deriv s)
  have hsub_Icc : Set.Icc (τ * t) t ⊆ Set.Ico 0 R :=
    fun u hu ↦ ⟨(mul_nonneg hτ.1 ht_pos.le).trans hu.1, hu.2.trans_lt ht_R⟩
  have hftc_f' : ∫ u in (τ * t)..t, f'' u = f' t - f' (τ * t) := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (mul_le_of_le_one_left ht_pos.le hτ.2)
      (fun u hu ↦ (hderiv' u (hsub_Icc hu)).continuousWithinAt.mono hsub_Icc) (fun u hu ↦ ?_)
      ((hf''_cont.mono hsub_Icc).intervalIntegrable_of_Icc
        (mul_le_of_le_one_left ht_pos.le hτ.2))
    have hIco_sub : Set.Ico 0 R ∈ 𝓝 u := mem_of_superset
      (Ioo_mem_nhds ((mul_nonneg hτ.1 ht_pos.le).trans_lt hu.1) (hu.2.trans ht_R))
      Set.Ioo_subset_Ico_self
    exact ((hderiv' u (hsub_Icc ⟨hu.1.le, hu.2.le⟩)).hasDerivAt hIco_sub).hasDerivWithinAt
  have hscale_f'' : ∫ s in τ..1, f'' (s * t) * t = f' t - f' (τ * t) := by
    have hsm := intervalIntegral.smul_integral_comp_mul_right f'' t (a := τ) (b := 1)
    rw [one_mul, smul_eq_mul, mul_comm] at hsm
    rw [intervalIntegral.integral_mul_const, hsm, hftc_f']
  have hcont_rhs : ContinuousOn (fun s : ℝ ↦ f'' (s * t) * t) (Set.Icc τ 1) :=
    (hf''_cont.comp (continuousOn_id.mul continuousOn_const) fun s (hs : s ∈ Set.Icc τ 1) ↦
      ⟨mul_nonneg (hτ.1.trans hs.1) ht_pos.le,
        (mul_le_of_le_one_left ht_pos.le hs.2).trans_lt ht_R⟩).mul_const t
  have hmono_int :
      (∫ s in τ..1, ‖fderiv 𝕜 (fderiv 𝕜 F) (γ s) (y - xStar)‖) ≤
        ∫ s in τ..1, f'' (s * t) * t := by
    refine intervalIntegral.integral_mono_on hτ.2
      (hf2_γ_cont.norm.intervalIntegrable_of_Icc hτ.2) (hcont_rhs.intervalIntegrable_of_Icc hτ.2)
      fun s hs ↦ ?_
    have hop : ‖fderiv 𝕜 (fderiv 𝕜 F) (γ s) (y - xStar)‖ ≤
        ‖iteratedFDeriv 𝕜 2 F (γ s)‖ * t := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hid := iteratedFDeriv_two_apply (𝕜 := 𝕜) F (γ s) ![y - xStar, v]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hid
      rw [← hid]
      calc
        ‖iteratedFDeriv 𝕜 2 F (γ s) ![y - xStar, v]‖
            ≤ ‖iteratedFDeriv 𝕜 2 F (γ s)‖ * ∏ i : Fin 2, ‖![y - xStar, v] i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv 𝕜 2 F (γ s)‖ * t * ‖v‖ := by
          rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, t]; ring
    have hb := hbound (γ s) (hγ_mem s hs)
      (by rw [hγ_norm s hs]; exact (mul_le_of_le_one_left ht_pos.le hs.2).trans_lt ht_R)
    rw [hγ_norm s hs] at hb; exact hop.trans (mul_le_mul_of_nonneg_right hb ht_pos.le)
  exact (hftc_DF ▸ intervalIntegral.norm_integral_le_integral_norm hτ.2).trans
    (hmono_int.trans_eq hscale_f'')

end MajorantFromSecondDeriv

/-! ### Smale scalar majorant properties and quadratic radius equivalence -/

section SmaleScalarMajorant

private lemma sSup_Ico_zero {m : ℝ} (hm : 0 < m) : sSup (Set.Ico (0 : ℝ) m) = m := by
  refine le_antisymm (csSup_le ⟨0, le_rfl, hm⟩ fun _ ht ↦ ht.2.le) (le_of_forall_lt fun r hr ↦ ?_)
  have hmax : max r 0 < m := max_lt hr hm
  have hle := le_csSup (⟨m, fun _ ht ↦ ht.2.le⟩ : BddAbove (Set.Ico (0 : ℝ) m))
    (⟨by positivity, by linarith⟩ : (max r 0 + m) / 2 ∈ Set.Ico (0 : ℝ) m)
  linarith [le_max_left r 0]

private lemma sSup_Ioo_zero {m : ℝ} (hm : 0 < m) : sSup (Set.Ioo (0 : ℝ) m) = m := by
  refine le_antisymm (csSup_le ⟨m / 2, half_pos hm, half_lt_self hm⟩ fun _ ht ↦ ht.2.le)
    (le_of_forall_lt fun r hr ↦ ?_)
  have hmax : max r 0 < m := max_lt hr hm
  have hle := le_csSup (⟨m, fun _ ht ↦ ht.2.le⟩ : BddAbove (Set.Ioo (0 : ℝ) m))
    (⟨by positivity, by linarith⟩ : (max r 0 + m) / 2 ∈ Set.Ioo (0 : ℝ) m)
  linarith [le_max_left r 0]

private lemma smale_one_sub_pos {γ R' t : ℝ} (hγ : 0 < γ) (hR' : R' ≤ 1 / γ)
    (ht : t ∈ Set.Ico 0 R') : 0 < 1 - γ * t := by
  have hlt := (mul_lt_mul_of_pos_left (ht.2.trans_le hR') hγ).trans_eq (mul_one_div_cancel hγ.ne')
  linarith

private lemma smale_one_sub_deriv (γ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - γ * u) (-γ) t := by
  convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul γ) using 1
  · ext u; simp
  · ring

private lemma smale_f_hasDerivWithinAt {γ R' : ℝ} (hγ : 0 < γ) (hR' : R' ≤ 1 / γ) :
    ∀ t ∈ Set.Ico 0 R',
      HasDerivWithinAt (fun u : ℝ ↦ u / (1 - γ * u) - 2 * u)
        (1 / (1 - γ * t) ^ 2 - 2) (Set.Ico 0 R') t := fun t ht ↦ by
  have hne := (smale_one_sub_pos hγ hR' ht).ne'
  exact ((by field_simp [hne]; ring :
    (1 * (1 - γ * t) - t * (-γ)) / (1 - γ * t) ^ 2 - 2 * 1 =
      1 / (1 - γ * t) ^ 2 - 2) ▸
    (((hasDerivAt_id t).fun_div (smale_one_sub_deriv γ t) hne).sub
      ((hasDerivAt_id t).const_mul 2))).hasDerivWithinAt

private lemma smale_f'_hasDerivWithinAt {γ R' : ℝ} (hγ : 0 < γ) (hR' : R' ≤ 1 / γ) :
    ∀ t ∈ Set.Ico 0 R',
      HasDerivWithinAt (fun u : ℝ ↦ 1 / (1 - γ * u) ^ 2 - 2)
        (2 * γ / (1 - γ * t) ^ 3) (Set.Ico 0 R') t := fun t ht ↦ by
  have hne := (smale_one_sub_pos hγ hR' ht).ne'
  exact ((by field_simp [hne]; ring :
    (0 * (1 - γ * t) ^ 2 - 1 * (2 * (1 - γ * t) ^ 1 * (-γ))) / ((1 - γ * t) ^ 2) ^ 2 - 0 =
      2 * γ / (1 - γ * t) ^ 3) ▸
    (((hasDerivAt_const t (1 : ℝ)).fun_div ((smale_one_sub_deriv γ t).pow 2)
      (pow_ne_zero 2 hne)).sub (hasDerivAt_const t (2 : ℝ)))).hasDerivWithinAt

private lemma smale_f'_continuousOn {γ R' : ℝ} (hγ : 0 < γ) (hR' : R' ≤ 1 / γ) :
    ContinuousOn (fun t : ℝ ↦ 1 / (1 - γ * t) ^ 2 - 2) (Set.Ico 0 R') :=
  (continuousOn_const.div (by fun_prop) fun t ht ↦
    pow_ne_zero 2 (smale_one_sub_pos hγ hR' ht).ne').sub continuousOn_const

private lemma smale_f''_continuousOn {γ R' : ℝ} (hγ : 0 < γ) (hR' : R' ≤ 1 / γ) :
    ContinuousOn (fun t : ℝ ↦ 2 * γ / (1 - γ * t) ^ 3) (Set.Ico 0 R') :=
  continuousOn_const.div (by fun_prop) fun t ht ↦ pow_ne_zero 3 (smale_one_sub_pos hγ hR' ht).ne'

private lemma smale_f'_strictMonoOn {γ R' : ℝ} (hγ : 0 < γ) (hR' : R' ≤ 1 / γ) :
    StrictMonoOn (fun t : ℝ ↦ 1 / (1 - γ * t) ^ 2 - 2) (Set.Ico 0 R') := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hp₁ := smale_one_sub_pos hγ hR' ht₁; have hp₂ := smale_one_sub_pos hγ hR' ht₂
  have hsq : (1 - γ * t₂) ^ 2 < (1 - γ * t₁) ^ 2 := sq_lt_sq' (by linarith) (by nlinarith)
  linarith [one_div_lt_one_div_of_lt (pow_pos hp₂ 2) hsq]

private lemma smale_f'_convexOn {γ R' : ℝ} (hγ : 0 < γ) (hR' : R' ≤ 1 / γ) :
    ConvexOn ℝ (Set.Ico 0 R') (fun t : ℝ ↦ 1 / (1 - γ * t) ^ 2 - 2) := by
  have hderiv' := smale_f'_hasDerivWithinAt hγ hR'
  have hIco_mem : ∀ {t : ℝ}, t ∈ Set.Ioo 0 R' → Set.Ico 0 R' ∈ 𝓝 t := fun ht ↦
    mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Set.Ioo_subset_Ico_self
  refine MonotoneOn.convexOn_of_deriv (convex_Ico 0 R') (smale_f'_continuousOn hγ hR')
    (fun t ht ↦ by
      rw [interior_Ico] at ht
      exact ((hderiv' t (Set.Ioo_subset_Ico_self ht)).hasDerivAt
        (hIco_mem ht)).differentiableAt.differentiableWithinAt)
    (fun t₁ ht₁ t₂ ht₂ h12 ↦ by
      rw [interior_Ico] at ht₁ ht₂
      rw [((hderiv' t₁ (Set.Ioo_subset_Ico_self ht₁)).hasDerivAt (hIco_mem ht₁)).deriv,
        ((hderiv' t₂ (Set.Ioo_subset_Ico_self ht₂)).hasDerivAt (hIco_mem ht₂)).deriv]
      have hp₂ := smale_one_sub_pos hγ hR' (Set.Ioo_subset_Ico_self ht₂)
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hp₂ 3)
        (pow_le_pow_left₀ hp₂.le (by nlinarith) 3))

private lemma smale_rightDerivZero_eq {γ R' : ℝ} (hγ : 0 < γ) (hR' : 0 < R') (hR'_le : R' ≤ 1 / γ) :
    rightDerivZero (fun t : ℝ ↦ 1 / (1 - γ * t) ^ 2 - 2) R' = 2 * γ := by
  let f' : ℝ → ℝ := fun t ↦ 1 / (1 - γ * t) ^ 2 - 2
  have htend1 := tendsto_secant_zero_rightDerivZero_of_monotoneOn hR' (smale_f'_convexOn hγ hR'_le)
    (smale_f'_strictMonoOn hγ hR'_le).monotoneOn
  have hcont : ContinuousAt (fun u : ℝ ↦ (2 * γ - γ ^ 2 * u) / (1 - γ * u) ^ 2) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have htend2 : Tendsto (fun u : ℝ ↦ (2 * γ - γ ^ 2 * u) / (1 - γ * u) ^ 2) (𝓝[>] 0) (𝓝 (2 * γ)) :=
    by
      convert hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)) using 1
      norm_num
  have heq : (fun u : ℝ ↦ (f' u - f' 0) / u) =ᶠ[𝓝[>] 0]
      (fun u : ℝ ↦ (2 * γ - γ ^ 2 * u) / (1 - γ * u) ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT hR'] with u hu
    have hne := (smale_one_sub_pos hγ hR'_le (Set.Ioo_subset_Ico_self hu)).ne'
    dsimp only [f']; field_simp [hu.1.ne', hne]; ring
  exact tendsto_nhds_unique htend1 (htend2.congr' heq.symm)

private lemma smale_f_alg_ids {β γ t : ℝ} (h1sub : 1 - γ * t ≠ 0) :
    let f : ℝ → ℝ := fun u ↦ u / (1 - γ * u) - 2 * u
    let f' : ℝ → ℝ := fun u ↦ 1 / (1 - γ * u) ^ 2 - 2
    (1 - β * (f' t + 1) =
      ((1 - γ * t) ^ 2 - β * γ * (2 * t - γ * t ^ 2)) / (1 - γ * t) ^ 2) ∧
    (t * f' t - f t = γ * t ^ 2 / (1 - γ * t) ^ 2) ∧
    (f' t + 1 = γ * t * (2 - γ * t) / (1 - γ * t) ^ 2) := by
  intro f f'
  have h2ne : (1 - γ * t) ^ 2 ≠ 0 := pow_ne_zero 2 h1sub
  have hmul1 : (1 / (1 - γ * t) ^ 2) * (1 - γ * t) ^ 2 = 1 := one_div_mul_cancel h2ne
  have hmul2 : (t / (1 - γ * t)) * (1 - γ * t) ^ 2 = t * (1 - γ * t) := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ h1sub]
  refine ⟨(eq_div_iff h2ne).2 ?_, (eq_div_iff h2ne).2 ?_, (eq_div_iff h2ne).2 ?_⟩
  · dsimp only [f']
    calc (1 - β * (1 / (1 - γ * t) ^ 2 - 2 + 1)) * (1 - γ * t) ^ 2
        = (1 - γ * t) ^ 2 - β * ((1 / (1 - γ * t) ^ 2) * (1 - γ * t) ^ 2 - (1 - γ * t) ^ 2) := by
          ring
      _ = (1 - γ * t) ^ 2 - β * γ * (2 * t - γ * t ^ 2) := by rw [hmul1]; ring
  · dsimp only [f, f']
    calc (t * (1 / (1 - γ * t) ^ 2 - 2) - (t / (1 - γ * t) - 2 * t)) * (1 - γ * t) ^ 2
        = t * ((1 / (1 - γ * t) ^ 2) * (1 - γ * t) ^ 2) -
          (t / (1 - γ * t)) * (1 - γ * t) ^ 2 := by ring
      _ = γ * t ^ 2 := by rw [hmul1, hmul2]; ring
  · dsimp only [f']
    calc (1 / (1 - γ * t) ^ 2 - 2 + 1) * (1 - γ * t) ^ 2
        = (1 / (1 - γ * t) ^ 2) * (1 - γ * t) ^ 2 - (1 - γ * t) ^ 2 := by ring
      _ = γ * t * (2 - γ * t) := by rw [hmul1]; ring

private lemma smale_majorantNu_eq {β γ R' : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hR' : 0 < R') (hR'_le : R' ≤ 1 / γ) :
    majorantNu β (fun t : ℝ ↦ 1 / (1 - γ * t) ^ 2 - 2) R' =
      min R' ((1 - Real.sqrt (β / (1 + β))) / γ) := by
  let f' : ℝ → ℝ := fun t ↦ 1 / (1 - γ * t) ^ 2 - 2
  let νSmale : ℝ := (1 - Real.sqrt (β / (1 + β))) / γ
  have hfrac_nn : 0 ≤ β / (1 + β) := by positivity
  have hsqrt_lt1 : Real.sqrt (β / (1 + β)) < 1 :=
    (Real.sqrt_lt_sqrt hfrac_nn ((div_lt_one (by positivity)).2 (by linarith))).trans_eq
      Real.sqrt_one
  have hiff : ∀ t ∈ Set.Ico 0 R', β * (f' t + 1) < 1 ↔ t < νSmale := by
    intro t ht
    have h1sub := smale_one_sub_pos hγ hR'_le ht
    have hid : 1 - β * (f' t + 1) = ((1 + β) * (1 - γ * t) ^ 2 - β) / (1 - γ * t) ^ 2 := by
      rw [(smale_f_alg_ids (β := β) h1sub.ne').1]; ring_nf
    calc
      β * (f' t + 1) < 1 ↔ 0 < 1 - β * (f' t + 1) := sub_pos.symm
      _ ↔ 0 < ((1 + β) * (1 - γ * t) ^ 2 - β) / (1 - γ * t) ^ 2 := by rw [hid]
      _ ↔ 0 < (1 + β) * (1 - γ * t) ^ 2 - β := div_pos_iff_of_pos_right (pow_pos h1sub 2)
      _ ↔ β / (1 + β) < (1 - γ * t) ^ 2 :=
            sub_pos.trans (div_lt_iff₀' (by positivity : 0 < 1 + β)).symm
      _ ↔ Real.sqrt (β / (1 + β)) < 1 - γ * t :=
            ⟨fun h ↦ by simpa only [Real.sqrt_sq h1sub.le] using Real.sqrt_lt_sqrt hfrac_nn h,
              fun h ↦ by
                have hs := sq_lt_sq' (by linarith [Real.sqrt_nonneg (β / (1 + β))]) h
                rwa [Real.sq_sqrt hfrac_nn] at hs⟩
      _ ↔ t < νSmale := (⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
            Real.sqrt (β / (1 + β)) < 1 - γ * t ↔ γ * t < 1 - Real.sqrt (β / (1 + β))).trans
            (lt_div_iff₀' hγ).symm
  have hset : {t ∈ Set.Ico 0 R' | β * (f' t + 1) < 1} = Set.Ico 0 (min R' νSmale) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht.1, lt_min ht.2 ((hiff t ht).1 h)⟩,
      fun ⟨ht0, htmin⟩ ↦ ⟨⟨ht0, (lt_min_iff.1 htmin).1⟩,
        (hiff t ⟨ht0, (lt_min_iff.1 htmin).1⟩).2 (lt_min_iff.1 htmin).2⟩⟩
  rw [majorantNu_def, hset, sSup_Ico_zero (lt_min hR' (div_pos (sub_pos.2 hsqrt_lt1) hγ))]

private lemma smale_quadratic_props {c β γ ϑ ω₁ ω₂ : ℝ}
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hγ : 0 < γ) (hϑ : 0 ≤ ϑ) (hω₁ : 0 ≤ ω₁)
    (hcond : ω₁ * (2 * Real.sqrt 2 * c * β ^ 2 * γ +
      2 * Real.sqrt 2 * c * β ^ 2 * γ * ϑ + ϑ) + ω₂ < 1) :
    let a := 1 - ϑ * ω₁ - ω₂
    let b := (1 + ϑ) * ω₁ * β
    let abar := b + 2 * a * (1 + β) - Real.sqrt 2 * γ * β * b * c
    let C := a - 2 * Real.sqrt 2 * c * β * b * γ
    let disc := abar ^ 2 - 4 * a * (1 + β) * C
    let ρSmale := (abar - Real.sqrt disc) / (2 * a * γ * (1 + β))
    let νSmale := (1 - Real.sqrt (β / (1 + β))) / γ
    0 < a ∧ 0 < C ∧ 0 < abar ∧ 0 ≤ disc ∧ 0 < ρSmale ∧ ρSmale ≤ νSmale ∧ νSmale ≤ 1 / γ ∧
      ∀ t ∈ Set.Ioo 0 νSmale,
        (t < ρSmale ↔ 0 < a * (1 + β) * (γ * t) ^ 2 - abar * (γ * t) + C) := by
  intro a b abar C disc ρSmale νSmale
  have ha_pos : 0 < a := by
    have hnn : 0 ≤ 2 * Real.sqrt 2 * c * β ^ 2 * γ + 2 * Real.sqrt 2 * c * β ^ 2 * γ * ϑ := by
      positivity
    have hle := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn : ϑ ≤ _) hω₁
    linarith
  have hC_pos : 0 < C := by
    have hC_eq : C = 1 - (ω₁ * (2 * Real.sqrt 2 * c * β ^ 2 * γ +
        2 * Real.sqrt 2 * c * β ^ 2 * γ * ϑ + ϑ) + ω₂) := by dsimp only [C, a, b]; ring
    linarith
  have hb_nn : 0 ≤ b := by positivity
  have habar_pos : 0 < abar := by
    have hid : abar = b + 2 * a * β + a + C + Real.sqrt 2 * γ * β * b * c := by
      dsimp only [abar, C]; ring
    have h1 : 0 ≤ 2 * a * β := by positivity
    have h2 : 0 ≤ Real.sqrt 2 * γ * β * b * c := by positivity
    linarith
  let xNu : ℝ := 1 - Real.sqrt (β / (1 + β))
  have hxNu_sq : (1 - xNu) ^ 2 = β / (1 + β) := by
    dsimp only [xNu]; rw [sub_sub_cancel, Real.sq_sqrt (by positivity)]
  have hxNu_quad : (1 + β) * (1 - xNu) ^ 2 - β = 0 := by
    rw [hxNu_sq]; field_simp [(by positivity : 1 + β ≠ 0)]; ring
  have hsqrt_lt1 : Real.sqrt (β / (1 + β)) < 1 :=
    (Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).2 (by linarith))).trans_eq
      Real.sqrt_one
  have hxNu_pos : 0 < xNu := sub_pos.2 hsqrt_lt1
  have hxNu_le1 : xNu ≤ 1 := sub_le_self 1 (Real.sqrt_nonneg _)
  have hQ_nu_le : a * (1 + β) * xNu ^ 2 - abar * xNu + C ≤ 0 := by
    have hQ : a * (1 + β) * xNu ^ 2 - abar * xNu + C =
        a * ((1 + β) * (1 - xNu) ^ 2 - β) - b * (xNu + Real.sqrt 2 * γ * c * β * (2 - xNu)) := by
      dsimp only [abar, C]; ring
    rw [hQ, hxNu_quad, mul_zero, zero_sub, neg_nonpos]
    have h2sub : 0 ≤ 2 - xNu := by linarith
    positivity
  let A : ℝ := a * (1 + β)
  have hA_pos : 0 < A := by positivity
  have h4AQ : (2 * A * xNu - abar) ^ 2 - disc = 4 * A * (A * xNu ^ 2 - abar * xNu + C) := by
    dsimp only [A, disc]; ring
  have hsq_le_disc : (2 * A * xNu - abar) ^ 2 ≤ disc := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * A) hQ_nu_le]
  have hdisc_nn : 0 ≤ disc := (sq_nonneg _).trans hsq_le_disc
  have hdisc_lt : disc < abar ^ 2 := by
    have h4AC : 0 < 4 * A * C := by positivity
    have hdisc_eq : disc = abar ^ 2 - 4 * A * C := by dsimp only [disc, A]; ring
    linarith
  have hsqrt_lt : Real.sqrt disc < abar :=
    (Real.sqrt_lt_sqrt hdisc_nn hdisc_lt).trans_eq (Real.sqrt_sq habar_pos.le)
  let xMinus : ℝ := (abar - Real.sqrt disc) / (2 * A)
  let xPlus : ℝ := (abar + Real.sqrt disc) / (2 * A)
  have hρ_eq : ρSmale = xMinus / γ := by
    dsimp only [ρSmale, xMinus, A]; field_simp [hA_pos.ne', hγ.ne']
  have hρ_pos : 0 < ρSmale := by
    rw [hρ_eq]; exact div_pos (div_pos (sub_pos.2 hsqrt_lt) (by positivity)) hγ
  have hρ_le_ν : ρSmale ≤ νSmale := by
    have h1 : (2 * A * xNu - abar) ^ 2 ≤ (Real.sqrt disc) ^ 2 := by rwa [Real.sq_sqrt hdisc_nn]
    have hle_abs := (abs_le_of_sq_le_sq' h1 (Real.sqrt_nonneg _)).1
    rw [hρ_eq]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < 2 * A)).2 (by linarith))
      hγ.le
  refine ⟨ha_pos, hC_pos, habar_pos, hdisc_nn, hρ_pos, hρ_le_ν,
    div_le_div_of_nonneg_right hxNu_le1 hγ.le, fun t ht ↦ ?_⟩
  let x : ℝ := γ * t
  have hx_lt1 : x < 1 := ((lt_div_iff₀' hγ).1 ht.2).trans_le hxNu_le1
  have hfactor : ∀ y : ℝ, A * y ^ 2 - abar * y + C = A * (y - xMinus) * (y - xPlus) := fun y ↦ by
    have hsq := Real.sq_sqrt hdisc_nn
    have h4AC : disc = abar ^ 2 - 4 * A * C := by dsimp only [disc, A]; ring
    have hrhs : A * (y - xMinus) * (y - xPlus) =
        A * y ^ 2 - abar * y + (abar ^ 2 - Real.sqrt disc ^ 2) / (4 * A) := by
      dsimp only [xMinus, xPlus]; field_simp [hA_pos.ne']; ring
    rw [hrhs, hsq, h4AC]; field_simp [hA_pos.ne']; ring
  have hxMinus_le_xPlus : xMinus ≤ xPlus := by
    dsimp only [xMinus, xPlus]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg disc]) (by positivity)
  have hQ_one_le : A * 1 ^ 2 - abar * 1 + C ≤ 0 := by
    have h1 : A * 1 ^ 2 - abar * 1 + C = -(a * β + b + Real.sqrt 2 * γ * β * b * c) := by
      dsimp only [A, abar, C]; ring
    rw [h1, neg_nonpos]; positivity
  rw [show t < ρSmale ↔ x < xMinus by rw [hρ_eq]; dsimp only [x]; exact lt_div_iff₀' hγ]
  constructor
  · intro hxm; change 0 < A * x ^ 2 - abar * x + C; rw [hfactor x]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hA_pos (sub_neg.2 hxm))
      (sub_neg.2 (hxm.trans_le hxMinus_le_xPlus))
  · intro hQpos; change 0 < A * x ^ 2 - abar * x + C at hQpos; rw [hfactor x] at hQpos
    by_contra hnot
    rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hm_lt
    · rw [← heq, sub_self, mul_zero, zero_mul] at hQpos; exact lt_irrefl 0 hQpos
    · have hp_lt : xPlus < x := by
        have hpos2 := (mul_pos_iff_of_pos_left (mul_pos hA_pos (sub_pos.2 hm_lt))).1 hQpos
        linarith
      have hQ_one_pos : 0 < A * 1 ^ 2 - abar * 1 + C := by
        rw [hfactor 1]; exact mul_pos (mul_pos hA_pos (by linarith [hm_lt.trans hx_lt1]))
          (by linarith [hp_lt.trans hx_lt1])
      linarith

private lemma smale_majorantRho_eq {c β γ ϑ ω₁ ω₂ R' : ℝ}
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hγ : 0 < γ) (hϑ : 0 ≤ ϑ) (hω₁ : 0 ≤ ω₁)
    (hR' : 0 < R') (hR'_le : R' ≤ 1 / γ)
    (hcond : ω₁ * (2 * Real.sqrt 2 * c * β ^ 2 * γ +
      2 * Real.sqrt 2 * c * β ^ 2 * γ * ϑ + ϑ) + ω₂ < 1) :
    let f : ℝ → ℝ := fun t ↦ t / (1 - γ * t) - 2 * t
    let f' : ℝ → ℝ := fun t ↦ 1 / (1 - γ * t) ^ 2 - 2
    let a := 1 - ϑ * ω₁ - ω₂
    let b := (1 + ϑ) * ω₁ * β
    let abar := b + 2 * a * (1 + β) - Real.sqrt 2 * γ * β * b * c
    let ρSmale :=
      (abar - Real.sqrt (abar ^ 2 - 4 * a * (1 + β) * (a - 2 * Real.sqrt 2 * c * β * b * γ))) /
        (2 * a * γ * (1 + β))
    majorantRho c β ϑ ω₁ ω₂ f f' R' = min R' ρSmale := by
  intro f f' a b abar ρSmale
  set νSmale : ℝ := (1 - Real.sqrt (β / (1 + β))) / γ
  obtain ⟨_, _, _, _, hρ_pos, hρ_le_ν, _, hquad_iff⟩ :=
    smale_quadratic_props hc hβ hγ hϑ hω₁ hcond
  have hnu_eq : majorantNu β f' R' = min R' νSmale := smale_majorantNu_eq hβ hγ hR' hR'_le
  have hiff : ∀ t ∈ Set.Ioo 0 (majorantNu β f' R'),
      ((1 + ϑ) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
        (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂ < 1) ↔ t < ρSmale := by
    intro t ht; rw [hnu_eq] at ht
    have h1sub := smale_one_sub_pos hγ hR'_le ⟨ht.1.le, ht.2.trans_le (min_le_left _ _)⟩
    have hden_pos : 0 < 1 - β * (f' t + 1) :=
      mul_add_one_lt_one_of_lt_majorantNu hR'.le hβ (smale_f'_strictMonoOn hγ hR'_le).monotoneOn
        ⟨ht.1.le, hnu_eq ▸ ht.2⟩ |> sub_pos.2
    obtain ⟨h1mβ, hnum, hf1⟩ := smale_f_alg_ids (β := β) h1sub.ne'
    have hid :
        a * (t * (1 - β * (f' t + 1))) -
            b * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) =
          (γ * t) / (γ * (1 - γ * t) ^ 2) *
            (a * (1 + β) * (γ * t) ^ 2 - abar * (γ * t) +
              (a - 2 * Real.sqrt 2 * c * β * b * γ)) := by
      rw [h1mβ, hnum, hf1]; dsimp only [abar]; field_simp [hγ.ne', pow_ne_zero 2 h1sub.ne']; ring
    calc
      (1 + ϑ) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
          (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂ < 1
          ↔ b * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
              (t * (1 - β * (f' t + 1))) < a := by
            dsimp only [a, b]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      _ ↔ 0 < a * (t * (1 - β * (f' t + 1))) -
            b * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) :=
            (div_lt_iff₀ (mul_pos ht.1 hden_pos)).trans sub_pos.symm
      _ ↔ 0 < (γ * t) / (γ * (1 - γ * t) ^ 2) *
            (a * (1 + β) * (γ * t) ^ 2 - abar * (γ * t) +
              (a - 2 * Real.sqrt 2 * c * β * b * γ)) := by rw [hid]
      _ ↔ 0 < a * (1 + β) * (γ * t) ^ 2 - abar * (γ * t) +
            (a - 2 * Real.sqrt 2 * c * β * b * γ) :=
            mul_pos_iff_of_pos_left (div_pos (mul_pos hγ ht.1) (mul_pos hγ (pow_pos h1sub 2)))
      _ ↔ t < ρSmale := (hquad_iff t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).symm
  have hset :
      {t ∈ Set.Ioo 0 (majorantNu β f' R') |
        (1 + ϑ) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
          (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂ < 1} =
        Set.Ioo 0 (min R' ρSmale) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, lt_min_iff]
    refine ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht.1, (hnu_eq ▸ ht).2.trans_le (min_le_left _ _), (hiff t ht).1 hlt⟩,
      fun ⟨ht0, htR', htρ⟩ ↦ ?_⟩
    have ht_nu : t < majorantNu β f' R' := by
      rw [hnu_eq, lt_min_iff]; exact ⟨htR', htρ.trans_le hρ_le_ν⟩
    exact ⟨⟨ht0, ht_nu⟩, (hiff t ⟨ht0, ht_nu⟩).2 htρ⟩
  rw [majorantRho_def, hset, sSup_Ioo_zero (lt_min hR' hρ_pos)]

private lemma smale_error_coeffs_eq {β γ t : ℝ} (ht0 : t ≠ 0) (h1sub : 1 - γ * t ≠ 0) :
    let f : ℝ → ℝ := fun u ↦ u / (1 - γ * u) - 2 * u
    let f' : ℝ → ℝ := fun u ↦ 1 / (1 - γ * u) ^ 2 - 2
    ((t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1))) =
      γ / ((1 - γ * t) ^ 2 - β * γ * (2 * t - γ * t ^ 2))) ∧
    ((f' t + 1) / (t * (1 - β * (f' t + 1))) =
      γ * (2 - γ * t) / ((1 - γ * t) ^ 2 - β * γ * (2 * t - γ * t ^ 2))) := by
  intro f f'
  obtain ⟨hden, hnum1, hnum2⟩ := smale_f_alg_ids (β := β) h1sub
  rw [hden, hnum1, hnum2]
  by_cases hd0 : (1 - γ * t) ^ 2 - β * γ * (2 * t - γ * t ^ 2) = 0
  · simp [hd0]
  · refine ⟨by field_simp [ht0, pow_ne_zero 2 h1sub, hd0],
      by field_simp [ht0, pow_ne_zero 2 h1sub, hd0]⟩

end SmaleScalarMajorant

/-! ### Smale convergence radius, theorem, and corollary (Theorem 18, Corollary 21) -/

section SmaleConvergence

/-- Closed-form convergence radius `min κ ρ` under Smale's condition (Theorem 18). -/
noncomputable def smaleRadius (c β γ κ ϑ ω₁ ω₂ : ℝ) : ℝ :=
  let a := 1 - ϑ * ω₁ - ω₂
  let b := (1 + ϑ) * ω₁ * β
  let abar := b + 2 * a * (1 + β) - Real.sqrt 2 * γ * β * b * c
  let ρ := (abar - Real.sqrt (abar ^ 2 - 4 * a * (1 + β) * (a - 2 * Real.sqrt 2 * c * β * b * γ))) /
    (2 * a * γ * (1 + β))
  min κ ρ

/-- Definitional unfolding of `smaleRadius`. -/
theorem smaleRadius_def (c β γ κ ϑ ω₁ ω₂ : ℝ) :
    smaleRadius c β γ κ ϑ ω₁ ω₂ =
      let a := 1 - ϑ * ω₁ - ω₂
      let b := (1 + ϑ) * ω₁ * β
      let abar := b + 2 * a * (1 + β) - Real.sqrt 2 * γ * β * b * c
      let ρ := (abar - Real.sqrt (abar ^ 2 - 4 * a * (1 + β) *
        (a - 2 * Real.sqrt 2 * c * β * b * γ))) / (2 * a * γ * (1 + β))
      min κ ρ :=
  rfl

/-- Exact-residual (`ϑ = 0`) simplification of `smaleRadius` (Corollary 21). -/
theorem smaleRadius_zero_theta (c β γ κ ω₁ ω₂ : ℝ) :
    smaleRadius c β γ κ 0 ω₁ ω₂ =
      let abar := ω₁ * β + 2 * (1 - ω₂) * (1 + β) - Real.sqrt 2 * γ * β ^ 2 * ω₁ * c
      let ρ := (abar - Real.sqrt (abar ^ 2 -
          4 * (1 - ω₂) * (1 + β) * (1 - ω₂ - 2 * Real.sqrt 2 * c * β ^ 2 * ω₁ * γ))) /
        (2 * (1 - ω₂) * γ * (1 + β))
      min κ ρ := by
  dsimp only [smaleRadius]
  congr 1
  ring_nf

/-- Smale-type local well-definedness and linear–quadratic convergence of inexact Gauss–Newton like
methods for analytic mappings. -/
theorem smaleInexactGaussNewton_converges {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R ϑ ω₁ ω₂ : ℝ}
    (hΩ : IsOpen Ω) (hF : AnalyticOnNhd 𝕜 F Ω) (hxStar : xStar ∈ Ω) (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hBdd : BddAbove (Set.range fun m : ℕ ↦
      ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))))
    (hϑ_nn : 0 ≤ ϑ) (hω₁_nn : 0 ≤ ω₁)
    (hcond :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let γ := smaleGamma 𝕜 F xStar
      let α := 2 * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * γ
      ω₁ * (α + α * ϑ + ϑ) + ω₂ < 1) :
    let c := ‖F xStar‖; let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let γ := smaleGamma 𝕜 F xStar; let κ := domainKappa Ω xStar R
    let r := smaleRadius c β γ κ ϑ ω₁ ω₂
    (0 < γ → 0 < r) ∧ ∀ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar →
      ∀ (B P : ℕ → (X →L[𝕜] X)) (θ : ℕ → ℝ) (rem : ℕ → X),
        (∀ k, (B k).IsInvertible) →
        (∀ k, ‖(B k).inverse ∘L ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
          fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))‖ ≤ ω₁) →
        (∀ k, ‖(B k).inverse ∘L ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
          fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)) - 1‖ ≤ ω₂) →
        (∀ k, (P k).IsInvertible) →
        (∀ k, ‖P k (rem k)‖ ≤
          θ k * ‖P k ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint
            (F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)))‖) →
        (∀ k, 0 ≤ θ k * opCond
            (P k ∘L ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
              fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) ∧
          θ k * opCond (P k ∘L ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
            fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) ≤ ϑ) →
        (∀ y ∈ Metric.ball xStar r, ((fderiv 𝕜 F y).adjoint ∘L fderiv 𝕜 F y).IsInvertible) ∧
        (∀ k, ∃! S : X,
          B k S = -((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint
            (F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) + rem k ∧
          inexactGaussNewtonIter 𝕜 F B rem x₀ (k + 1) =
            inexactGaussNewtonIter 𝕜 F B rem x₀ k + S) ∧
        (∀ k, inexactGaussNewtonIter 𝕜 F B rem x₀ k ∈ Metric.ball xStar r) ∧
        Tendsto (inexactGaussNewtonIter 𝕜 F B rem x₀) atTop (𝓝 xStar) ∧
        ∀ k, ‖inexactGaussNewtonIter 𝕜 F B rem x₀ (k + 1) - xStar‖ ≤
          (1 + ϑ) * ω₁ * β * γ /
              ((1 - γ * ‖x₀ - xStar‖) ^ 2 - β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ ^ 2 +
            ((1 + ϑ) * ω₁ * Real.sqrt 2 * c * β ^ 2 * γ * (2 - γ * ‖x₀ - xStar‖) /
                ((1 - γ * ‖x₀ - xStar‖) ^ 2 -
                  β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) + ω₁ * ϑ + ω₂) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ := by
  dsimp only [smaleRadius]
  set c : ℝ := ‖F xStar‖; set β : ℝ := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
  set γ : ℝ := smaleGamma 𝕜 F xStar; set κ : ℝ := domainKappa Ω xStar R
  set a : ℝ := 1 - ϑ * ω₁ - ω₂; set b : ℝ := (1 + ϑ) * ω₁ * β
  set abar : ℝ := b + 2 * a * (1 + β) - Real.sqrt 2 * γ * β * b * c
  set ρ : ℝ :=
    (abar - Real.sqrt (abar ^ 2 - 4 * a * (1 + β) * (a - 2 * Real.sqrt 2 * c * β * b * γ))) /
      (2 * a * γ * (1 + β))
  set r : ℝ := min κ ρ
  by_cases hγ : 0 < γ
  · have hκ_pos : 0 < κ := domainKappa_pos hΩ hxStar hR
    set R' : ℝ := min κ (1 / γ)
    have hR'_pos : 0 < R' := lt_min hκ_pos (one_div_pos.2 hγ)
    have hR'_le_κ : R' ≤ κ := min_le_left _ _; have hR'_le_inv : R' ≤ 1 / γ := min_le_right _ _
    let f : ℝ → ℝ := fun t ↦ t / (1 - γ * t) - 2 * t
    let f' : ℝ → ℝ := fun t ↦ 1 / (1 - γ * t) ^ 2 - 2
    let f'' : ℝ → ℝ := fun t ↦ 2 * γ / (1 - γ * t) ^ 3
    have hcond_gen :
        ω₁ * (majorantAlpha ‖F xStar‖ β f' R' +
          majorantAlpha ‖F xStar‖ β f' R' * ϑ + ϑ) + ω₂ < 1 := by
      rw [majorantAlpha_def, smale_rightDerivZero_eq hγ hR'_pos hR'_le_inv]
      rwa [show Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (2 * γ) =
        2 * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * γ by ring]
    have hball_sub : Metric.ball xStar R' ⊆ Ω :=
      (Metric.ball_subset_ball hR'_le_κ).trans (ball_domainKappa_subset Ω xStar R)
    have hmaj := majorantCondition_of_norm_iteratedFDeriv_two_le hΩ
      hF.contDiffOn_of_completeSpace hR'_pos (smale_f'_hasDerivWithinAt hγ hR'_le_inv)
      (smale_f''_continuousOn hγ hR'_le_inv) fun x _ hx_lt ↦
        norm_iteratedFDeriv_two_le_smale_on_ball hF hxStar hR'_pos hBdd hball_sub
          (fun _ ↦ hR'_le_inv) (by simpa only [Metric.mem_ball, dist_eq_norm] using hx_lt)
    obtain ⟨_, hmain⟩ := inexactGaussNewton_converges hΩ hF.contDiffOn_of_completeSpace hxStar
      hR'_pos hClosed hstat hinj (by norm_num [f]) (by norm_num [f'])
      (smale_f_hasDerivWithinAt hγ hR'_le_inv) (smale_f'_continuousOn hγ hR'_le_inv)
      (smale_f'_convexOn hγ hR'_le_inv) (smale_f'_strictMonoOn hγ hR'_le_inv) hmaj
      hϑ_nn hω₁_nn hcond_gen
    obtain ⟨_, _, _, _, hρ_pos, hρ_le_ν, hν_le, _⟩ :=
      smale_quadratic_props (norm_nonneg (F xStar)) (norm_nonneg _) hγ hϑ_nn hω₁_nn hcond
    have hr_eq : min (domainKappa Ω xStar R') (majorantRho ‖F xStar‖ β ϑ ω₁ ω₂ f f' R') = r := by
      rw [domainKappa_min_eq hR'_pos hR'_le_κ, smale_majorantRho_eq (norm_nonneg (F xStar))
        (norm_nonneg _) hγ hϑ_nn hω₁_nn hR'_pos hR'_le_inv hcond]
      calc min R' (min R' ρ) = min R' ρ := by rw [← min_assoc, min_self]
        _ = min κ (min (1 / γ) ρ) := min_assoc _ _ _
        _ = min κ ρ := by rw [min_eq_right (hρ_le_ν.trans hν_le)]
    refine ⟨fun _ ↦ lt_min hκ_pos hρ_pos,
      fun x₀ hx₀_ball hx₀_ne B P θ rem hB_inv hB1 hB2 hP_inv hrem hθ ↦ ?_⟩
    obtain ⟨hnormal, huniq, hball, htend, hq2⟩ :=
      hmain x₀ (hr_eq.symm ▸ hx₀_ball) hx₀_ne B P θ rem hB_inv hB1 hB2 hP_inv hrem hθ
    rw [hr_eq] at hnormal hball
    refine ⟨hnormal, huniq, hball, htend, fun k ↦ ?_⟩
    have ht0_ne : ‖x₀ - xStar‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx₀_ne)
    have ht0_lt_inv : ‖x₀ - xStar‖ < 1 / γ :=
      ((by simpa only [Metric.mem_ball, dist_eq_norm] using hx₀_ball :
        ‖x₀ - xStar‖ < r).trans_le (min_le_right _ _)).trans_le (hρ_le_ν.trans hν_le)
    have h1sub_ne := (smale_one_sub_pos hγ le_rfl ⟨norm_nonneg _, ht0_lt_inv⟩).ne'
    obtain ⟨hc1, hc2⟩ := smale_error_coeffs_eq (β := β) (γ := γ) ht0_ne h1sub_ne
    have hk := hq2 k
    dsimp only [f, f'] at hc1 hc2 hk
    rw [mul_div_assoc] at hk
    rw [hc1, hc2] at hk
    have hleft_eq :
        (1 + ϑ) * ω₁ * β * (γ / ((1 - γ * ‖x₀ - xStar‖) ^ 2 -
            β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2))) =
          (1 + ϑ) * ω₁ * β * γ / ((1 - γ * ‖x₀ - xStar‖) ^ 2 -
            β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) := by ring
    have hright_eq :
        (1 + ϑ) * ω₁ * Real.sqrt 2 * c * β ^ 2 * (γ * (2 - γ * ‖x₀ - xStar‖) /
            ((1 - γ * ‖x₀ - xStar‖) ^ 2 - β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2))) =
          (1 + ϑ) * ω₁ * Real.sqrt 2 * c * β ^ 2 * γ * (2 - γ * ‖x₀ - xStar‖) /
            ((1 - γ * ‖x₀ - xStar‖) ^ 2 -
              β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) := by ring
    rwa [hleft_eq, hright_eq] at hk
  · have hγ0 : γ = 0 := le_antisymm (le_of_not_gt hγ) (smaleGamma_nonneg 𝕜 F xStar)
    have hρ0 : ρ = 0 := by simp [ρ, hγ0]
    have hr0 : r = 0 :=
      le_antisymm (hρ0 ▸ min_le_right κ ρ) (le_min (domainKappa_nonneg Ω xStar R) hρ0.ge)
    refine ⟨fun h ↦ absurd h hγ, fun x₀ hx₀ _ ↦ ?_⟩
    exfalso; rw [hr0, Metric.mem_ball] at hx₀; exact (not_lt.2 dist_nonneg) hx₀

/-- Variant of `smaleInexactGaussNewton_converges` assuming `0 < smaleGamma 𝕜 F xStar` and yielding
`0 < r` directly. -/
theorem smaleInexactGaussNewton_converges_of_pos {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R ϑ ω₁ ω₂ : ℝ}
    (hΩ : IsOpen Ω) (hF : AnalyticOnNhd 𝕜 F Ω) (hxStar : xStar ∈ Ω) (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hBdd : BddAbove (Set.range fun m : ℕ ↦
      ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))))
    (hγ : 0 < smaleGamma 𝕜 F xStar) (hϑ_nn : 0 ≤ ϑ) (hω₁_nn : 0 ≤ ω₁)
    (hcond :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let γ := smaleGamma 𝕜 F xStar
      let α := 2 * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * γ
      ω₁ * (α + α * ϑ + ϑ) + ω₂ < 1) :
    let c := ‖F xStar‖; let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let γ := smaleGamma 𝕜 F xStar; let κ := domainKappa Ω xStar R
    let r := smaleRadius c β γ κ ϑ ω₁ ω₂
    0 < r ∧ ∀ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar →
      ∀ (B P : ℕ → (X →L[𝕜] X)) (θ : ℕ → ℝ) (rem : ℕ → X),
        (∀ k, (B k).IsInvertible) →
        (∀ k, ‖(B k).inverse ∘L ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
          fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))‖ ≤ ω₁) →
        (∀ k, ‖(B k).inverse ∘L ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
          fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)) - 1‖ ≤ ω₂) →
        (∀ k, (P k).IsInvertible) →
        (∀ k, ‖P k (rem k)‖ ≤
          θ k * ‖P k ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint
            (F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)))‖) →
        (∀ k, 0 ≤ θ k * opCond
            (P k ∘L ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
              fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) ∧
          θ k * opCond (P k ∘L ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
            fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) ≤ ϑ) →
        (∀ y ∈ Metric.ball xStar r, ((fderiv 𝕜 F y).adjoint ∘L fderiv 𝕜 F y).IsInvertible) ∧
        (∀ k, ∃! S : X,
          B k S = -((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint
            (F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) + rem k ∧
          inexactGaussNewtonIter 𝕜 F B rem x₀ (k + 1) =
            inexactGaussNewtonIter 𝕜 F B rem x₀ k + S) ∧
        (∀ k, inexactGaussNewtonIter 𝕜 F B rem x₀ k ∈ Metric.ball xStar r) ∧
        Tendsto (inexactGaussNewtonIter 𝕜 F B rem x₀) atTop (𝓝 xStar) ∧
        ∀ k, ‖inexactGaussNewtonIter 𝕜 F B rem x₀ (k + 1) - xStar‖ ≤
          (1 + ϑ) * ω₁ * β * γ /
              ((1 - γ * ‖x₀ - xStar‖) ^ 2 - β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ ^ 2 +
            ((1 + ϑ) * ω₁ * Real.sqrt 2 * c * β ^ 2 * γ * (2 - γ * ‖x₀ - xStar‖) /
                ((1 - γ * ‖x₀ - xStar‖) ^ 2 -
                  β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) + ω₁ * ϑ + ω₂) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ :=
  have ⟨hpos, hmain⟩ :=
    smaleInexactGaussNewton_converges hΩ hF hxStar hR hClosed hstat hinj hBdd hϑ_nn hω₁_nn hcond
  ⟨hpos hγ, hmain⟩

/-- Specialization of `smaleInexactGaussNewton_converges` to exact-residual Gauss–Newton like
methods (`ϑ = 0`) for analytic mappings. -/
theorem smaleGaussNewtonLike_converges {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R ω₁ ω₂ : ℝ}
    (hΩ : IsOpen Ω) (hF : AnalyticOnNhd 𝕜 F Ω) (hxStar : xStar ∈ Ω) (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hBdd : BddAbove (Set.range fun m : ℕ ↦
      ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))))
    (hω₁_nn : 0 ≤ ω₁)
    (hcond :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let γ := smaleGamma 𝕜 F xStar
      let α := 2 * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * γ
      ω₁ * α + ω₂ < 1) :
    let c := ‖F xStar‖; let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let γ := smaleGamma 𝕜 F xStar; let κ := domainKappa Ω xStar R
    let abar := ω₁ * β + 2 * (1 - ω₂) * (1 + β) - Real.sqrt 2 * γ * β ^ 2 * ω₁ * c
    let ρ := (abar - Real.sqrt (abar ^ 2 -
        4 * (1 - ω₂) * (1 + β) * (1 - ω₂ - 2 * Real.sqrt 2 * c * β ^ 2 * ω₁ * γ))) /
      (2 * (1 - ω₂) * γ * (1 + β))
    let r := min κ ρ
    (0 < γ → 0 < r) ∧ ∀ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar →
      ∀ (B : ℕ → (X →L[𝕜] X)),
        (∀ k, (B k).IsInvertible) →
        (∀ k, ‖(B k).inverse ∘L ((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint ∘L
          fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k))‖ ≤ ω₁) →
        (∀ k, ‖(B k).inverse ∘L ((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint ∘L
          fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)) - 1‖ ≤ ω₂) →
        (∀ y ∈ Metric.ball xStar r, ((fderiv 𝕜 F y).adjoint ∘L fderiv 𝕜 F y).IsInvertible) ∧
        (∀ k, ∃! S : X,
          B k S = -((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint
            (F (gaussNewtonLikeIter 𝕜 F B x₀ k))) ∧
          gaussNewtonLikeIter 𝕜 F B x₀ (k + 1) = gaussNewtonLikeIter 𝕜 F B x₀ k + S) ∧
        (∀ k, gaussNewtonLikeIter 𝕜 F B x₀ k ∈ Metric.ball xStar r) ∧
        Tendsto (gaussNewtonLikeIter 𝕜 F B x₀) atTop (𝓝 xStar) ∧
        ∀ k, ‖gaussNewtonLikeIter 𝕜 F B x₀ (k + 1) - xStar‖ ≤
          ω₁ * β * γ /
              ((1 - γ * ‖x₀ - xStar‖) ^ 2 - β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ ^ 2 +
            (ω₁ * Real.sqrt 2 * c * β ^ 2 * γ * (2 - γ * ‖x₀ - xStar‖) /
                ((1 - γ * ‖x₀ - xStar‖) ^ 2 -
                  β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) + ω₂) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ := by
  dsimp only
  have hcond' :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let γ := smaleGamma 𝕜 F xStar
      let α := 2 * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * γ
      ω₁ * (α + α * 0 + 0) + ω₂ < 1 := by simpa only [mul_zero, add_zero] using hcond
  obtain ⟨hpos, hmain⟩ :=
    smaleInexactGaussNewton_converges hΩ hF hxStar hR hClosed hstat hinj hBdd le_rfl hω₁_nn hcond'
  have hrad_eq :
      smaleRadius ‖F xStar‖ ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ (smaleGamma 𝕜 F xStar)
        (domainKappa Ω xStar R) 0 ω₁ ω₂ =
      let c := ‖F xStar‖; let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let γ := smaleGamma 𝕜 F xStar
      let abar := ω₁ * β + 2 * (1 - ω₂) * (1 + β) - Real.sqrt 2 * γ * β ^ 2 * ω₁ * c
      let ρ := (abar - Real.sqrt (abar ^ 2 -
          4 * (1 - ω₂) * (1 + β) * (1 - ω₂ - 2 * Real.sqrt 2 * c * β ^ 2 * ω₁ * γ))) /
        (2 * (1 - ω₂) * γ * (1 + β))
      min (domainKappa Ω xStar R) ρ :=
    smaleRadius_zero_theta _ _ _ _ _ _
  refine ⟨fun hγ ↦ hrad_eq ▸ hpos hγ, fun x₀ hx₀_ball hx₀_ne B hB_inv hB1 hB2 ↦ ?_⟩
  obtain ⟨hnormal, huniq, hball, htend, hq2⟩ :=
    hmain x₀ (hrad_eq.symm ▸ hx₀_ball) hx₀_ne B (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) hB_inv
      (fun k ↦ by simpa only [gaussNewtonLikeIter_def] using hB1 k)
      (fun k ↦ by simpa only [gaussNewtonLikeIter_def] using hB2 k)
      (fun _ ↦ ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl 𝕜 X))
      (fun _ ↦ by simp) (fun _ ↦ by simp)
  refine ⟨fun y hy ↦ hnormal y (hrad_eq.symm ▸ hy),
    fun k ↦ by simpa only [gaussNewtonLikeIter_def, add_zero] using huniq k,
    fun k ↦ by simpa only [gaussNewtonLikeIter_def, hrad_eq] using hball k,
    by simpa only [gaussNewtonLikeIter_def] using htend, fun k ↦ ?_⟩
  have hk := hq2 k; simp only [add_zero, one_mul, mul_zero] at hk
  simpa only [gaussNewtonLikeIter_def] using hk

/-- Variant of `smaleGaussNewtonLike_converges` assuming `0 < smaleGamma 𝕜 F xStar` and yielding
`0 < r` directly. -/
theorem smaleGaussNewtonLike_converges_of_pos {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R ω₁ ω₂ : ℝ}
    (hΩ : IsOpen Ω) (hF : AnalyticOnNhd 𝕜 F Ω) (hxStar : xStar ∈ Ω) (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hBdd : BddAbove (Set.range fun m : ℕ ↦
      ‖(((m + 2)! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))))
    (hγ : 0 < smaleGamma 𝕜 F xStar) (hω₁_nn : 0 ≤ ω₁)
    (hcond :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let γ := smaleGamma 𝕜 F xStar
      let α := 2 * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * γ
      ω₁ * α + ω₂ < 1) :
    let c := ‖F xStar‖; let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let γ := smaleGamma 𝕜 F xStar; let κ := domainKappa Ω xStar R
    let abar := ω₁ * β + 2 * (1 - ω₂) * (1 + β) - Real.sqrt 2 * γ * β ^ 2 * ω₁ * c
    let ρ := (abar - Real.sqrt (abar ^ 2 -
        4 * (1 - ω₂) * (1 + β) * (1 - ω₂ - 2 * Real.sqrt 2 * c * β ^ 2 * ω₁ * γ))) /
      (2 * (1 - ω₂) * γ * (1 + β))
    let r := min κ ρ
    0 < r ∧ ∀ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar →
      ∀ (B : ℕ → (X →L[𝕜] X)),
        (∀ k, (B k).IsInvertible) →
        (∀ k, ‖(B k).inverse ∘L ((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint ∘L
          fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k))‖ ≤ ω₁) →
        (∀ k, ‖(B k).inverse ∘L ((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint ∘L
          fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)) - 1‖ ≤ ω₂) →
        (∀ y ∈ Metric.ball xStar r, ((fderiv 𝕜 F y).adjoint ∘L fderiv 𝕜 F y).IsInvertible) ∧
        (∀ k, ∃! S : X,
          B k S = -((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint
            (F (gaussNewtonLikeIter 𝕜 F B x₀ k))) ∧
          gaussNewtonLikeIter 𝕜 F B x₀ (k + 1) = gaussNewtonLikeIter 𝕜 F B x₀ k + S) ∧
        (∀ k, gaussNewtonLikeIter 𝕜 F B x₀ k ∈ Metric.ball xStar r) ∧
        Tendsto (gaussNewtonLikeIter 𝕜 F B x₀) atTop (𝓝 xStar) ∧
        ∀ k, ‖gaussNewtonLikeIter 𝕜 F B x₀ (k + 1) - xStar‖ ≤
          ω₁ * β * γ /
              ((1 - γ * ‖x₀ - xStar‖) ^ 2 - β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ ^ 2 +
            (ω₁ * Real.sqrt 2 * c * β ^ 2 * γ * (2 - γ * ‖x₀ - xStar‖) /
                ((1 - γ * ‖x₀ - xStar‖) ^ 2 -
                  β * γ * (2 * ‖x₀ - xStar‖ - γ * ‖x₀ - xStar‖ ^ 2)) + ω₂) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ :=
  have ⟨hpos, hmain⟩ :=
    smaleGaussNewtonLike_converges hΩ hF hxStar hR hClosed hstat hinj hBdd hω₁_nn hcond
  ⟨hpos hγ, hmain⟩

end SmaleConvergence

end Papers.arxiv_1008_1916
