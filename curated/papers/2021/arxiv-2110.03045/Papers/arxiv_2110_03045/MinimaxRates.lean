module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix G. Jones, Gideon Simpson, "Iterate
   Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem", arXiv:2110.03045,
   https://arxiv.org/abs/2110.03045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03045.SimultaneousDiag

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Minimax Convergence Rates for Batch Spectral Cutoff and Iterate-Averaged 3DVAR (`Section 4.3`)

Minimax rate comparison under the simultaneous diagonalization setting `Assumption 2'`,
establishing:
* `AssumptionTwoPrime.batchSpectralCutoffEst`,
  `AssumptionTwoPrime.batchSpectralCutoffVarCyl`,
  `AssumptionTwoPrime.batchSpectralCutoffErrorCyl`: the batch spectral cutoff estimator
  $\bar{u}_{n,\alpha} = g_\alpha(A^* A) A^* \bar{y}_n$ (`\eqref{e:batch}`) and its cylindrical
  white-noise variance and estimation-error terms.
* `AssumptionTwoPrime.batchSpectralCutoff_mse_le`: **Theorem 1.8**,
  proving that at $\alpha_\star(n) = n^{-\frac{2p}{1 + 2p + 2\beta}}$, the batch spectral cutoff
  estimator achieves the minimax rate $O(n^{-\frac{t(1+2\varepsilon)+2\beta}{1+2p+2\beta}})$ when
  $1 + 2p > t(1 + 2\varepsilon)$, $O(n^{-1}(1 + \log n))$ when $1 + 2p = t(1 + 2\varepsilon)$,
  and $O(n^{-1})$ when $1 + 2p < t(1 + 2\varepsilon)$.
* `AssumptionTwoPrime.minimaxDiag3DVar_regime1` and
  `AssumptionTwoPrime.minimaxDiag3DVar_regime2`: **Corollary 1.9**,
  deriving the minimax-optimal iterate-averaged 3DVAR rates across both regimes
  $\bar{\tau}_{\mathrm{b}}, \bar{\tau}_{\mathrm{v}} \le 1$ and
  $\bar{\tau}_{\mathrm{b}}, \bar{\tau}_{\mathrm{v}} > 1$.

## Source correspondence

Corresponds to Theorem 1.8 (`\label{t:batchminimax1}`, lines 406--415), Corollary 1.9
(`\label{c:minimaxdiag1}`, lines 417--430), and Section 4.3 (`\label{s:minimax}`, lines 947--1018)
of `main.tex` (`arXiv:2110.03045`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_03045

section MinimaxRates

namespace AssumptionTwoPrime

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {bX : HilbertBasis ℕ ℝ X} {σ a : ℕ → ℝ} {A : X →L[ℝ] Y}
  {α γ ε p β c_low c_high : ℝ} {u₀ u_true : X}

/-- Uniform boundedness of the spectral cutoff multiplier sequence
$\{g_{\alpha'}(a_i^2)\}_{i \ge 0}$. -/
theorem bddAbove_spectralCutoff_a_sq
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {α' : ℝ} (hα' : 0 < α') :
    BddAbove (Set.range fun i : ℕ ↦ |spectralCutoff α' ((a i) ^ 2)|) :=
  HilbertBasis.bddAbove_abs_of_forall_le fun i ↦ by
    simp only [spectralCutoff_def]
    split_ifs with hle
    · have ha_pos : 0 < (a i) ^ 2 := sq_pos_of_pos (h.a_pos i)
      rw [abs_of_pos (inv_pos.mpr ha_pos)]
      exact inv_anti₀ hα' hle
    · simp only [abs_zero]
      exact inv_nonneg.mpr hα'.le

/-- Spectral cutoff operator $g_{\alpha'}(A^* A) : X \toL[\mathbb{R}] X$ acting by
$\varphi_i \mapsto g_{\alpha'}(a_i^2) \varphi_i$ with
$g_{\alpha'}(\lambda) = \lambda^{-1} \mathbf{1}_{[\alpha', \infty)}(\lambda)$. -/
noncomputable def spectralCutoffOp
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {α' : ℝ} (hα' : 0 < α') : X →L[ℝ] X :=
  bX.diagonalCLM (fun i ↦ spectralCutoff α' ((a i) ^ 2))
    (h.bddAbove_spectralCutoff_a_sq hα')

/-- **Batch spectral cutoff estimator** $\bar{u}_{n,\alpha'} = g_{\alpha'}(A^* A) A^* \bar{y}_n$
(`\eqref{e:batch}`). -/
noncomputable def batchSpectralCutoffEst
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {α' : ℝ} (hα' : 0 < α') (y_avg : Y) : X :=
  (h.spectralCutoffOp hα') (A.adjoint y_avg)

/-- Cylindrical white-noise variance component $g_{\alpha'}(A^* A) A^* \bar{\eta}_n$ of the
batch spectral cutoff estimator (`\eqref{e:batch}`):
$$\left(g_{\alpha'}(A^* A) A^* \bar{\eta}_n\right)(\omega) =
  \frac{1}{n} \sum_{k=1}^n \left(g_{\alpha'}(A^* A) A^* \xi_k\right)(\omega).$$ -/
noncomputable def batchSpectralCutoffVarCyl
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {ιY Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bY : HilbertBasis ιY ℝ Y)
    {α' : ℝ} (hα' : 0 < α') (ξ : ℕ → ιY → Ω → ℝ) (n : ℕ) (ω : Ω) : X :=
  ((n : ℝ)⁻¹) • ∑ k ∈ Finset.Icc 1 n,
    whiteNoiseApply P bY ((h.spectralCutoffOp hα').comp A.adjoint) ξ k ω

/-- Cylindrical white-noise estimation error $\bar{u}_{n,\alpha'}(\omega) - u^\dagger$ of the
batch spectral cutoff estimator (`\eqref{e:batch}`). -/
noncomputable def batchSpectralCutoffErrorCyl
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {ιY Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bY : HilbertBasis ιY ℝ Y)
    {α' : ℝ} (hα' : 0 < α') (ξ : ℕ → ιY → Ω → ℝ) (n : ℕ) (ω : Ω) : X :=
  ((h.spectralCutoffOp hα') (A.adjoint (A u_true)) - u_true) +
    h.batchSpectralCutoffVarCyl P bY hα' ξ n ω

/-- Finite-dimensional specialization: when `ιY` is finite, `batchSpectralCutoffErrorCyl`
agrees almost surely with `batchSpectralCutoffEst` applied to the $Y$-valued observation average
$A u^\dagger + \frac{1}{n}\sum_{k=1}^n \sum_m \xi_{k,m} b_{Y,m}$. -/
theorem batchSpectralCutoffErrorCyl_eq_of_fintype
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {ιY Ω : Type*} [Fintype ιY] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {α' : ℝ} (hα' : 0 < α')
    {ξ : ℕ → ιY → Ω → ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P) (n : ℕ) :
    h.batchSpectralCutoffErrorCyl P bY hα' ξ n =ᵐ[P]
      fun ω ↦ h.batchSpectralCutoffEst hα'
        (A u_true + ((n : ℝ)⁻¹) • ∑ k ∈ Finset.Icc 1 n, ∑ m : ιY, ξ k m ω • bY m) - u_true := by
  have hall :
      ∀ᵐ ω ∂P, ∀ k ∈ Finset.Icc 1 n,
        whiteNoiseApply P bY ((h.spectralCutoffOp hα').comp A.adjoint) ξ k ω =
          ((h.spectralCutoffOp hα').comp A.adjoint) (∑ m : ιY, ξ k m ω • bY m) :=
    (eventually_all_finset (Finset.Icc 1 n)).mpr fun k _ ↦
      whiteNoiseApply_eq_apply_of_fintype hξ bY _ k
  filter_upwards [hall] with ω hω
  rw [batchSpectralCutoffErrorCyl, batchSpectralCutoffVarCyl, batchSpectralCutoffEst]
  have hsum_eq :
      ∑ k ∈ Finset.Icc 1 n,
        whiteNoiseApply P bY ((h.spectralCutoffOp hα').comp A.adjoint) ξ k ω =
      (h.spectralCutoffOp hα') (A.adjoint (∑ k ∈ Finset.Icc 1 n, ∑ m : ιY, ξ k m ω • bY m)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simpa only [ContinuousLinearMap.comp_apply] using hω k hk
  rw [hsum_eq, map_add, map_add, map_smul, map_smul]
  abel

/-- Bias squared norm bound for the batch spectral cutoff estimator when $u_0 = 0$:
$$\|(g_{\alpha'}(A^* A) A^* A - I) u^\dagger\|_t^2 \le
  c_{\mathrm{high}}^t c_{\mathrm{low}}^{-\frac{t(1+2\varepsilon)+2\beta}{p}}
  \left(\sum_{i=0}^\infty (i + 1)^{2\beta} |u^\dagger_i|^2\right)
  (\alpha')^{\frac{t(1+2\varepsilon)+2\beta}{2p}}.$$ -/
theorem batchSpectralCutoff_bias_sq_le
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high 0 u_true)
    {t : ℝ} (ht0 : 0 ≤ t) {α' : ℝ} (hα' : 0 < α') :
    bX.hilbertScaleNorm σ (t / 2)
        ((h.spectralCutoffOp hα') (A.adjoint (A u_true)) - u_true) ^ 2 ≤
      c_high ^ t * c_low ^ (-(t * (1 + 2 * ε) + 2 * β) / p) *
        (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2) *
        α' ^ ((t * (1 + 2 * ε) + 2 * β) / (2 * p)) := by
  have hcoord : ∀ i : ℕ,
      bX.repr ((h.spectralCutoffOp hα') (A.adjoint (A u_true)) - u_true) i =
        (spectralCutoff α' ((a i) ^ 2) * (a i) ^ 2 - 1) * bX.repr u_true i := by
    intro i
    have hAA : A.adjoint (A u_true) = (A.adjoint.comp A) u_true := rfl
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, spectralCutoffOp,
      HilbertBasis.repr_diagonalCLM_apply, hAA, h.adjoint_comp_eq]
    ring
  rw [bX.hilbertScaleNorm_sq (fun i ↦ (h.sigma_pos i).le)]
  let C_b : ℝ := c_high ^ t * c_low ^ (-(t * (1 + 2 * ε) + 2 * β) / p) *
    α' ^ ((t * (1 + 2 * ε) + 2 * β) / (2 * p))
  have hCb_nonneg : 0 ≤ C_b := by
    dsimp only [C_b]
    have := h.c_high_pos; have := h.c_low_pos; positivity
  have hinit_u : Summable fun i : ℕ ↦ ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2 := by
    refine h.init_sobolev.congr fun i ↦ ?_
    simp only [zero_sub, map_neg, lp.coeFn_neg, Pi.neg_apply, neg_sq]
  have hterm : ∀ i : ℕ,
      (σ i) ^ (2 * (t / 2)) *
          (bX.repr ((h.spectralCutoffOp hα') (A.adjoint (A u_true)) - u_true) i) ^ 2 ≤
        C_b * (((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2) := by
    intro i
    rw [hcoord i]
    have h2t : 2 * (t / 2) = t := by ring
    rw [h2t]
    simp only [spectralCutoff_def]
    split_ifs with hle
    · have ha_ne : (a i) ^ 2 ≠ 0 := (sq_pos_of_pos (h.a_pos i)).ne'
      have hzero : ((a i) ^ 2)⁻¹ * (a i) ^ 2 - 1 = 0 := by
        rw [inv_mul_cancel₀ ha_ne, sub_self]
      rw [hzero]
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg hCb_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
    · push Not at hle
      have hfac1 : (0 * (a i) ^ 2 - 1) ^ 2 = 1 := by ring
      rw [mul_pow, hfac1, one_mul]
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have ha_sq_lo : c_low ^ 2 * ((i + 1 : ℝ)) ^ (-2 * p) ≤ (a i) ^ 2 := by
        have := h.c_low_pos
        have h1 := pow_le_pow_left₀ (by positivity) (h.a_lower i) 2
        rw [mul_pow, ← Real.rpow_natCast (((i + 1 : ℝ)) ^ (-p)) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hi_pos.le] at h1
        convert h1 using 3
        ring
      have hi_neg2p : ((i + 1 : ℝ)) ^ (-2 * p) ≤ α' / c_low ^ 2 := by
        rw [le_div_iff₀' (sq_pos_of_pos h.c_low_pos)]
        exact ha_sq_lo.trans hle.le
      have hexp_q : 0 ≤ (t * (1 + 2 * ε) + 2 * β) / (2 * p) := by
        have := h.eps_pos; have := h.p_pos; have := h.beta_nonneg; positivity
      have hi_rpow :
          ((i + 1 : ℝ)) ^ (-(t * (1 + 2 * ε) + 2 * β)) ≤
            c_low ^ (-(t * (1 + 2 * ε) + 2 * β) / p) *
              α' ^ ((t * (1 + 2 * ε) + 2 * β) / (2 * p)) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hi_pos.le _) hi_neg2p hexp_q
        rw [← Real.rpow_mul hi_pos.le, div_eq_mul_inv α' (c_low ^ 2),
          Real.mul_rpow hα'.le (inv_nonneg.mpr (sq_nonneg c_low)),
          Real.inv_rpow (sq_nonneg c_low), ← Real.rpow_neg (sq_nonneg c_low),
          ← Real.rpow_natCast c_low 2, Nat.cast_ofNat, ← Real.rpow_mul h.c_low_pos.le] at h1
        have hexp_l : -2 * p * ((t * (1 + 2 * ε) + 2 * β) / (2 * p)) =
            -(t * (1 + 2 * ε) + 2 * β) := by
          field_simp [h.p_pos.ne']
        have hexp_r : (2 : ℝ) * -((t * (1 + 2 * ε) + 2 * β) / (2 * p)) =
            -(t * (1 + 2 * ε) + 2 * β) / p := by
          field_simp [h.p_pos.ne']
        rw [hexp_l, hexp_r, mul_comm (α' ^ _)] at h1
        exact h1
      have hσ_t : (σ i) ^ t ≤ c_high ^ t * ((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε)) := by
        have h1 := Real.rpow_le_rpow (h.sigma_pos i).le (h.sigma_upper i) ht0
        rw [Real.mul_rpow h.c_high_pos.le (Real.rpow_nonneg hi_pos.le _),
          ← Real.rpow_mul hi_pos.le] at h1
        convert h1 using 3
        ring
      have hprod :
          ((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε)) =
            ((i + 1 : ℝ)) ^ (-(t * (1 + 2 * ε) + 2 * β)) * ((i + 1 : ℝ)) ^ (2 * β) := by
        rw [← Real.rpow_add hi_pos]
        congr 1
        ring
      calc
        (σ i) ^ t * (bX.repr u_true i) ^ 2
            ≤ (c_high ^ t * ((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε))) * (bX.repr u_true i) ^ 2 :=
              mul_le_mul_of_nonneg_right hσ_t (sq_nonneg _)
        _ = c_high ^ t * ((i + 1 : ℝ)) ^ (-(t * (1 + 2 * ε) + 2 * β)) *
              (((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2) := by
              rw [hprod]; ring
        _ ≤ c_high ^ t * (c_low ^ (-(t * (1 + 2 * ε) + 2 * β) / p) *
              α' ^ ((t * (1 + 2 * ε) + 2 * β) / (2 * p))) *
              (((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (Real.rpow_nonneg hi_pos.le _) (sq_nonneg _))
              exact mul_le_mul_of_nonneg_left hi_rpow (Real.rpow_nonneg h.c_high_pos.le _)
        _ = C_b * (((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2) := by
              dsimp only [C_b]; ring
  have hsumm_lhs : Summable fun i : ℕ ↦
      (σ i) ^ (2 * (t / 2)) *
        (bX.repr ((h.spectralCutoffOp hα') (A.adjoint (A u_true)) - u_true) i) ^ 2 :=
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _) (sq_nonneg _))
      hterm (hinit_u.mul_left C_b)
  calc
    ∑' i : ℕ, (σ i) ^ (2 * (t / 2)) *
        (bX.repr ((h.spectralCutoffOp hα') (A.adjoint (A u_true)) - u_true) i) ^ 2
        ≤ ∑' i : ℕ, C_b * (((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2) :=
          hsumm_lhs.tsum_le_tsum hterm (hinit_u.mul_left C_b)
    _ = C_b * ∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2 := tsum_mul_left
    _ = c_high ^ t * c_low ^ (-(t * (1 + 2 * ε) + 2 * β) / p) *
          (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2) *
          α' ^ ((t * (1 + 2 * ε) + 2 * β) / (2 * p)) := by
          dsimp only [C_b]; ring

private lemma summable_spectralCutoff_whiteNoise_sq
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {ιY : Type*} (bY : HilbertBasis ιY ℝ Y) {r_exp : ℝ} (hr0 : 0 ≤ r_exp)
    {α' : ℝ} (hα' : 0 < α') :
    let sigmaHalfR : X →L[ℝ] X :=
      rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (r_exp / 2) (by linarith)
    let K_op : Y →L[ℝ] X := sigmaHalfR.comp ((h.spectralCutoffOp hα').comp A.adjoint)
    (Summable fun m : ιY ↦ ‖K_op (bY m)‖ ^ 2) ∧
      (∑' m : ιY, ‖K_op (bY m)‖ ^ 2) =
        ∑' i : ℕ, (σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2 := by
  intro sigmaHalfR K_op
  let M : ℕ := Nat.floor ((c_high ^ 2 / α') ^ ((2 * p)⁻¹)) + 1
  have hvanish : ∀ i : ℕ, M ≤ i → spectralCutoff α' ((a i) ^ 2) = 0 := by
    intro i hiM
    simp only [spectralCutoff_def]
    split_ifs with hle
    · exfalso
      have hi_gt : (c_high ^ 2 / α') ^ ((2 * p)⁻¹) < (i : ℝ) + 1 := by
        have hfl := Nat.lt_floor_add_one ((c_high ^ 2 / α') ^ ((2 * p)⁻¹))
        have hM_le : (M : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hiM
        dsimp only [M] at hM_le
        push_cast at hM_le
        linarith
      have hi_pow : c_high ^ 2 / α' < ((i + 1 : ℝ)) ^ (2 * p) := by
        have h1 := Real.rpow_lt_rpow (by positivity) hi_gt
          (by have := h.p_pos; positivity : 0 < 2 * p)
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by have := h.p_pos; positivity),
          Real.rpow_one] at h1
        exact h1
      have ha_sq_up : (a i) ^ 2 ≤ c_high ^ 2 * ((i + 1 : ℝ)) ^ (-2 * p) := by
        have h1 := pow_le_pow_left₀ (h.a_pos i).le (h.a_upper i) 2
        rw [mul_pow, ← Real.rpow_natCast (((i + 1 : ℝ)) ^ (-p)) 2, Nat.cast_ofNat,
          ← Real.rpow_mul (by positivity)] at h1
        convert h1 using 3
        ring
      have hcontra : (a i) ^ 2 < α' := by
        have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have hmul := mul_lt_mul_of_pos_right hi_pow (Real.rpow_pos_of_pos hi_pos (-2 * p))
        have hcancel : ((i + 1 : ℝ)) ^ (2 * p) * ((i + 1 : ℝ)) ^ (-2 * p) = 1 := by
          rw [← Real.rpow_add hi_pos]
          norm_num
        rw [hcancel] at hmul
        have hmul2 := mul_lt_mul_of_pos_left hmul hα'
        have hcancel2 :
            α' * ((c_high ^ 2 / α') * ((i + 1 : ℝ)) ^ (-2 * p)) =
              c_high ^ 2 * ((i + 1 : ℝ)) ^ (-2 * p) := by
          field_simp [hα'.ne']
        rw [mul_one, hcancel2] at hmul2
        linarith
      linarith
    · rfl
  have hterm_mi : ∀ (m : ιY) (i : ℕ),
      ‖⟪bX i, K_op (bY m)⟫‖ ^ 2 =
        (σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * ⟪A (bX i), bY m⟫ ^ 2 := by
    intro m i
    have hcoord : bX.repr (K_op (bY m)) i =
        (σ i) ^ (r_exp / 2) * spectralCutoff α' ((a i) ^ 2) * ⟪A (bX i), bY m⟫ := by
      simp only [K_op, ContinuousLinearMap.comp_apply, sigmaHalfR,
        rpowOp_def, spectralCutoffOp, bX.repr_apply_apply]
      rw [← (bX.isSelfAdjoint_diagonalCLM _ _).adjoint_eq,
        ContinuousLinearMap.adjoint_inner_right,
        bX.diagonalCLM_basis, inner_smul_left,
        ← (bX.isSelfAdjoint_diagonalCLM _ _).adjoint_eq,
        ContinuousLinearMap.adjoint_inner_right,
        bX.diagonalCLM_basis, inner_smul_left,
        ContinuousLinearMap.adjoint_inner_right]
      simp only [starRingEnd_apply, star_trivial]
      ring
    rw [← bX.repr_apply_apply, hcoord, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat, ← Real.rpow_mul (h.sigma_pos i).le]
    have h2r : r_exp / 2 * 2 = r_exp := by ring
    rw [h2r]
  have hrhs_summ : Summable fun i : ℕ ↦
      (σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2 := by
    refine summable_of_ne_finset_zero (s := Finset.range M) fun i hi ↦ ?_
    have hiM : M ≤ i := by
      simp only [Finset.mem_range, not_lt] at hi
      exact hi
    simp [hvanish i hiM]
  have hnonneg_rhs : ∀ i : ℕ,
      0 ≤ (σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2 :=
    fun i ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _) (sq_nonneg _)) (sq_nonneg _)
  have henn :
      (∑' m : ιY, ENNReal.ofReal (‖K_op (bY m)‖ ^ 2)) =
        ∑' i : ℕ, ENNReal.ofReal
          ((σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2) := by
    calc
      (∑' m : ιY, ENNReal.ofReal (‖K_op (bY m)‖ ^ 2))
          = ∑' m : ιY, ∑' i : ℕ, ENNReal.ofReal (‖⟪bX i, K_op (bY m)⟫‖ ^ 2) := by
            refine tsum_congr fun m ↦ ?_
            rw [← bX.tsum_norm_sq_inner (K_op (bY m)),
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
                (bX.summable_norm_sq_inner _)]
      _ = ∑' i : ℕ, ∑' m : ιY,
            ENNReal.ofReal
              ((σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * ⟪A (bX i), bY m⟫ ^ 2) := by
          rw [tsum_comm]
          refine tsum_congr fun i ↦ tsum_congr fun m ↦ ?_
          rw [hterm_mi m i]
      _ = ∑' i : ℕ, ENNReal.ofReal
            ((σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2) := by
          refine tsum_congr fun i ↦ ?_
          have hsumm_m : Summable fun m : ιY ↦
              (σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * ⟪A (bX i), bY m⟫ ^ 2 := by
            have h1 := (bY.summable_norm_sq_inner (A (bX i))).mul_left
              ((σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2)
            refine h1.congr fun m ↦ ?_
            rw [real_inner_comm (bY m), Real.norm_eq_abs, sq_abs]
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ mul_nonneg
              (mul_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _) (sq_nonneg _)) (sq_nonneg _))
            hsumm_m, tsum_mul_left]
          have ha_parseval : ∑' m : ιY, ⟪A (bX i), bY m⟫ ^ 2 = (a i) ^ 2 := by
            have h1 : ∑' m : ιY, ‖⟪bY m, A (bX i)⟫‖ ^ 2 = ‖A (bX i)‖ ^ 2 :=
              bY.tsum_norm_sq_inner (A (bX i))
            have h2 : (fun m : ιY ↦ ‖⟪bY m, A (bX i)⟫‖ ^ 2) =
                fun m : ιY ↦ ⟪A (bX i), bY m⟫ ^ 2 := by
              ext m; rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
            rw [h2, ← inner_adjoint_comp_self_eq_norm_sq A (bX i), h.adjoint_comp_eq,
              bX.diagonalCLM_basis, inner_smul_left, real_inner_self_eq_norm_sq,
              bX.orthonormal.1 i, one_pow, mul_one] at h1
            exact h1
          rw [ha_parseval]
  have hlhs_summ : Summable fun m : ιY ↦ ‖K_op (bY m)‖ ^ 2 := by
    refine summable_of_sum_le
      (c := ∑' i : ℕ, (σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2)
      (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    have hs_le :
        ENNReal.ofReal (∑ m ∈ s, ‖K_op (bY m)‖ ^ 2) ≤
          ENNReal.ofReal
            (∑' i : ℕ, (σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2) := by
      calc
        ENNReal.ofReal (∑ m ∈ s, ‖K_op (bY m)‖ ^ 2)
            = ∑ m ∈ s, ENNReal.ofReal (‖K_op (bY m)‖ ^ 2) :=
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)
        _ ≤ ∑' m : ιY, ENNReal.ofReal (‖K_op (bY m)‖ ^ 2) := sum_le_tsum s
        _ = ∑' i : ℕ, ENNReal.ofReal
              ((σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2) := henn
        _ = ENNReal.ofReal
              (∑' i : ℕ, (σ i) ^ r_exp * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2) :=
              (ENNReal.ofReal_tsum_of_nonneg hnonneg_rhs hrhs_summ).symm
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnonneg_rhs)).mp hs_le
  refine ⟨hlhs_summ, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _) (tsum_nonneg hnonneg_rhs),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hlhs_summ, henn,
    ← ENNReal.ofReal_tsum_of_nonneg hnonneg_rhs hrhs_summ]

/-- Variance MSE identity and truncation bound for the batch spectral cutoff estimator:
$$\mathbb{E}\left[\|g_{\alpha'}(A^* A) A^* \bar{\eta}_n\|_t^2\right] \le
  \frac{\gamma^2}{n} c_{\mathrm{high}}^t c_{\mathrm{low}}^{-2}
  \sum_{i=0}^{\lfloor (c_{\mathrm{high}}^2 / \alpha')^{1/(2p)} \rfloor}
  (i + 1)^{2p - t(1 + 2\varepsilon)}.$$ -/
theorem batchSpectralCutoff_var_mse_le
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {t : ℝ} (ht0 : 0 ≤ t) {α' : ℝ} (hα' : 0 < α')
    {ιY Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, bX.hilbertScaleNorm σ (t / 2)
        (h.batchSpectralCutoffVarCyl P bY hα' ξ n ω) ^ 2 ∂P ≤
      (γ ^ 2 / (n : ℝ)) * c_high ^ t * c_low ^ (-2 : ℝ) *
        ∑ i ∈ Finset.range (Nat.floor ((c_high ^ 2 / α') ^ ((2 * p)⁻¹)) + 1),
          ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let sigmaHalfT : X →L[ℝ] X :=
    rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (t / 2) (by linarith)
  let K_cut : Y →L[ℝ] X := (h.spectralCutoffOp hα').comp A.adjoint
  let L : Y →L[ℝ] X := ((n : ℝ)⁻¹) • (sigmaHalfT.comp K_cut)
  have hK_cut_summ : Summable fun m : ιY ↦ ‖K_cut (bY m)‖ ^ 2 := by
    have h0 := (h.summable_spectralCutoff_whiteNoise_sq bY le_rfl hα').1
    refine h0.congr fun m ↦ ?_
    have hid :
        rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((0 : ℝ) / 2) (by norm_num)
          (K_cut (bY m)) = K_cut (bY m) := by
      apply bX.repr.injective
      ext i
      simp [rpowOp_def]
    simp only [ContinuousLinearMap.comp_apply]
    change ‖rpowOp bX σ _ _ ((0 : ℝ) / 2) _ (K_cut (bY m))‖ ^ 2 = ‖K_cut (bY m)‖ ^ 2
    rw [hid]
  have hL_summ_eq := h.summable_spectralCutoff_whiteNoise_sq bY ht0 hα'
  have hL_summ : Summable fun m : ιY ↦ ‖L (bY m)‖ ^ 2 := by
    have h1 := hL_summ_eq.1.mul_left (((n : ℝ)⁻¹) ^ 2)
    refine h1.congr fun m ↦ ?_
    simp only [L, smul_apply, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
    rfl
  have hL_sum :
      (∑' m : ιY, ‖L (bY m)‖ ^ 2) =
        ((n : ℝ)⁻¹) ^ 2 *
          ∑' i : ℕ, (σ i) ^ t * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2 := by
    have hfactor :
        (fun m : ιY ↦ ‖L (bY m)‖ ^ 2) =
          fun m : ιY ↦ ((n : ℝ)⁻¹) ^ 2 * ‖(sigmaHalfT.comp K_cut) (bY m)‖ ^ 2 := by
      ext m
      simp only [L, smul_apply, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hfactor, tsum_mul_left, hL_summ_eq.2]
  have hae_var :
      (fun ω ↦ sigmaHalfT (h.batchSpectralCutoffVarCyl P bY hα' ξ n ω)) =ᵐ[P]
        fun ω ↦ ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY L ξ k ω := by
    have hall :
        ∀ᵐ ω ∂P, ∀ k ∈ Finset.Icc 1 n,
          (((n : ℝ)⁻¹) • sigmaHalfT) (whiteNoiseApply P bY K_cut ξ k ω) =
            whiteNoiseApply P bY L ξ k ω :=
      (eventually_all_finset (Finset.Icc 1 n)).mpr fun k _ ↦
        whiteNoiseApply_comp_ae hξ bY hK_cut_summ (((n : ℝ)⁻¹) • sigmaHalfT) k
    filter_upwards [hall] with ω hω
    simp only [batchSpectralCutoffVarCyl, map_smul, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ hω k hk
  have hae_norm :
      (fun ω ↦ bX.hilbertScaleNorm σ (t / 2) (h.batchSpectralCutoffVarCyl P bY hα' ξ n ω) ^ 2) =ᵐ[P]
        fun ω ↦ ‖∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY L ξ k ω‖ ^ 2 := by
    filter_upwards [hae_var] with ω hω
    rw [AssumptionOne.hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
      h.bddAbove_abs_sigma (by linarith), hω]
  rw [integral_congr_ae hae_norm,
    integral_norm_sq_sum_whiteNoiseApply hξ bY (fun _ ↦ L) n (fun _ _ ↦ hL_summ)]
  let M : ℕ := Nat.floor ((c_high ^ 2 / α') ^ ((2 * p)⁻¹)) + 1
  have hvanish : ∀ i : ℕ, M ≤ i → spectralCutoff α' ((a i) ^ 2) = 0 := by
    intro i hiM
    simp only [spectralCutoff_def]
    split_ifs with hle
    · exfalso
      have hi_gt : (c_high ^ 2 / α') ^ ((2 * p)⁻¹) < (i : ℝ) + 1 := by
        have hfl := Nat.lt_floor_add_one ((c_high ^ 2 / α') ^ ((2 * p)⁻¹))
        have hM_le : (M : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hiM
        dsimp only [M] at hM_le
        push_cast at hM_le
        linarith
      have hi_pow : c_high ^ 2 / α' < ((i + 1 : ℝ)) ^ (2 * p) := by
        have h1 := Real.rpow_lt_rpow (by positivity) hi_gt
          (by have := h.p_pos; positivity : 0 < 2 * p)
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by have := h.p_pos; positivity),
          Real.rpow_one] at h1
        exact h1
      have ha_sq_up : (a i) ^ 2 ≤ c_high ^ 2 * ((i + 1 : ℝ)) ^ (-2 * p) := by
        have h1 := pow_le_pow_left₀ (h.a_pos i).le (h.a_upper i) 2
        rw [mul_pow, ← Real.rpow_natCast (((i + 1 : ℝ)) ^ (-p)) 2, Nat.cast_ofNat,
          ← Real.rpow_mul (by positivity)] at h1
        convert h1 using 3
        ring
      have hcontra : (a i) ^ 2 < α' := by
        have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have hmul := mul_lt_mul_of_pos_right hi_pow (Real.rpow_pos_of_pos hi_pos (-2 * p))
        have hcancel : ((i + 1 : ℝ)) ^ (2 * p) * ((i + 1 : ℝ)) ^ (-2 * p) = 1 := by
          rw [← Real.rpow_add hi_pos]
          norm_num
        rw [hcancel] at hmul
        have hmul2 := mul_lt_mul_of_pos_left hmul hα'
        have hcancel2 :
            α' * ((c_high ^ 2 / α') * ((i + 1 : ℝ)) ^ (-2 * p)) =
              c_high ^ 2 * ((i + 1 : ℝ)) ^ (-2 * p) := by
          field_simp [hα'.ne']
        rw [mul_one, hcancel2] at hmul2
        linarith
      linarith
    · rfl
  have htsum_eq_fin :
      (∑' i : ℕ, (σ i) ^ t * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2) =
        ∑ i ∈ Finset.range M, (σ i) ^ t * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2 := by
    refine tsum_eq_sum fun i hi ↦ ?_
    have hiM : M ≤ i := by
      simp only [Finset.mem_range, not_lt] at hi
      exact hi
    simp [hvanish i hiM]
  have hterm_bound : ∀ i : ℕ,
      (σ i) ^ t * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2 ≤
        c_high ^ t * c_low ^ (-2 : ℝ) * ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε)) := by
    intro i
    have := h.c_low_pos
    have := h.c_high_pos
    simp only [spectralCutoff_def]
    split_ifs with hle
    · have ha_ne : (a i) ^ 2 ≠ 0 := (sq_pos_of_pos (h.a_pos i)).ne'
      have hsimp : (((a i) ^ 2)⁻¹) ^ 2 * (a i) ^ 2 = ((a i) ^ 2)⁻¹ := by
        field_simp [ha_ne]
      rw [mul_assoc, hsimp]
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have ha_sq_lo : c_low ^ 2 * ((i + 1 : ℝ)) ^ (-2 * p) ≤ (a i) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) (h.a_lower i) 2
        rw [mul_pow, ← Real.rpow_natCast (((i + 1 : ℝ)) ^ (-p)) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hi_pos.le] at h1
        convert h1 using 3
        ring
      have ha_inv : ((a i) ^ 2)⁻¹ ≤ c_low ^ (-2 : ℝ) * ((i + 1 : ℝ)) ^ (2 * p) := by
        have h1 := inv_anti₀ (by positivity) ha_sq_lo
        rw [mul_inv, ← Real.rpow_neg hi_pos.le, show -(-2 * p) = 2 * p by ring,
          ← Real.rpow_natCast c_low 2, Nat.cast_ofNat, ← Real.rpow_neg h.c_low_pos.le] at h1
        exact h1
      have hσ_t : (σ i) ^ t ≤ c_high ^ t * ((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε)) := by
        have h1 := Real.rpow_le_rpow (h.sigma_pos i).le (h.sigma_upper i) ht0
        rw [Real.mul_rpow h.c_high_pos.le (Real.rpow_nonneg hi_pos.le _),
          ← Real.rpow_mul hi_pos.le] at h1
        convert h1 using 3
        ring
      calc
        (σ i) ^ t * ((a i) ^ 2)⁻¹
            ≤ (c_high ^ t * ((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε))) *
                (c_low ^ (-2 : ℝ) * ((i + 1 : ℝ)) ^ (2 * p)) :=
              mul_le_mul hσ_t ha_inv (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
        _ = c_high ^ t * c_low ^ (-2 : ℝ) *
              (((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε)) * ((i + 1 : ℝ)) ^ (2 * p)) := by ring
        _ = c_high ^ t * c_low ^ (-2 : ℝ) *
              ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε)) := by
              rw [← Real.rpow_add hi_pos]
              congr 2
              ring
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
      positivity
  have hsum_k :
      (∑ k ∈ Finset.Icc 1 n, ∑' m : ιY, ‖L (bY m)‖ ^ 2) =
        (n : ℝ) * (((n : ℝ)⁻¹) ^ 2 *
          ∑ i ∈ Finset.range M, (σ i) ^ t * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2) := by
    rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul, hL_sum,
      htsum_eq_fin]
  rw [hsum_k]
  have hfin_le :
      (∑ i ∈ Finset.range M, (σ i) ^ t * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2) ≤
        c_high ^ t * c_low ^ (-2 : ℝ) *
          ∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm_bound i
  calc
    γ ^ 2 * ((n : ℝ) * (((n : ℝ)⁻¹) ^ 2 *
        ∑ i ∈ Finset.range M, (σ i) ^ t * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2))
        = (γ ^ 2 / (n : ℝ)) *
            ∑ i ∈ Finset.range M, (σ i) ^ t * spectralCutoff α' ((a i) ^ 2) ^ 2 * (a i) ^ 2 := by
          field_simp [hn_pos.ne']
    _ ≤ (γ ^ 2 / (n : ℝ)) * (c_high ^ t * c_low ^ (-2 : ℝ) *
          ∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε))) :=
          mul_le_mul_of_nonneg_left hfin_le (by positivity)
    _ = (γ ^ 2 / (n : ℝ)) * c_high ^ t * c_low ^ (-2 : ℝ) *
          ∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε)) := by ring

/-- **Theorem 1.8 (`t:batchminimax1`)**: under `Assumption 2'` with $u_0 = 0$, for $t \ge 0$,
choosing $\alpha_\star(n) = n^{-\frac{2p}{1 + 2p + 2\beta}}$ in the batch spectral cutoff estimator
$\bar{u}_{n,\alpha_\star(n)}$ (`\eqref{e:batch}`) yields, for every $n \ge 1$:
* If $1 + 2p > t(1 + 2\varepsilon)$:
  $\mathbb{E}[\|\bar{u}_{n,\alpha_\star(n)} - u^\dagger\|_t^2] \le
    C_1 \, n^{-\frac{t(1 + 2\varepsilon) + 2\beta}{1 + 2p + 2\beta}}$,
* If $1 + 2p = t(1 + 2\varepsilon)$:
  $\mathbb{E}[\|\bar{u}_{n,\alpha_\star(n)} - u^\dagger\|_t^2] \le
    C_2 \, n^{-1}(1 + \log n)$,
* If $1 + 2p < t(1 + 2\varepsilon)$:
  $\mathbb{E}[\|\bar{u}_{n,\alpha_\star(n)} - u^\dagger\|_t^2] \le
    C_3 \, n^{-1}$. -/
theorem batchSpectralCutoff_mse_le
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high 0 u_true)
    {t : ℝ} (ht0 : 0 ≤ t)
    {ιY Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P) :
    (1 + 2 * p > t * (1 + 2 * ε) →
      ∃ C₁ > 0, ∀ {n : ℕ} (hn : 1 ≤ n),
        let α_star : ℝ := (n : ℝ) ^ (-(2 * p) / (1 + 2 * p + 2 * β))
        have hα_star : 0 < α_star :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) _
        ∫ ω, bX.hilbertScaleNorm σ (t / 2)
            (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2 ∂P ≤
          C₁ * (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β))) ∧
    (1 + 2 * p = t * (1 + 2 * ε) →
      ∃ C₂ > 0, ∀ {n : ℕ} (hn : 1 ≤ n),
        let α_star : ℝ := (n : ℝ) ^ (-(2 * p) / (1 + 2 * p + 2 * β))
        have hα_star : 0 < α_star :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) _
        ∫ ω, bX.hilbertScaleNorm σ (t / 2)
            (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2 ∂P ≤
          C₂ * ((n : ℝ)⁻¹ * (1 + Real.log (n : ℝ)))) ∧
    (1 + 2 * p < t * (1 + 2 * ε) →
      ∃ C₃ > 0, ∀ {n : ℕ} (hn : 1 ≤ n),
        let α_star : ℝ := (n : ℝ) ^ (-(2 * p) / (1 + 2 * p + 2 * β))
        have hα_star : 0 < α_star :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) _
        ∫ ω, bX.hilbertScaleNorm σ (t / 2)
            (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2 ∂P ≤
          C₃ * (n : ℝ)⁻¹) := by
  have hp_pos : 0 < p := h.p_pos
  have heps_pos : 0 < ε := h.eps_pos
  have hβ_nonneg : 0 ≤ β := h.beta_nonneg
  have hD_pos : 0 < 1 + 2 * p + 2 * β := by linarith
  let S_u : ℝ := ∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr u_true i) ^ 2
  have hSu_nonneg : 0 ≤ S_u :=
    tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  let K_b : ℝ := 2 * (c_high ^ t * c_low ^ (-(t * (1 + 2 * ε) + 2 * β) / p) * S_u)
  have hKb_nonneg : 0 ≤ K_b := by
    dsimp only [K_b]; have := h.c_high_pos; have := h.c_low_pos; positivity
  let K_v : ℝ := 2 * (γ ^ 2 * c_high ^ t * c_low ^ (-2 : ℝ))
  have hKv_nonneg : 0 ≤ K_v := by
    dsimp only [K_v]; have := h.c_high_pos; have := h.c_low_pos; positivity
  let H_ch : ℝ := max 1 (c_high ^ 2)
  have hH_ge_one : 1 ≤ H_ch := le_max_left 1 _
  have hH_ge_ch : c_high ^ 2 ≤ H_ch := le_max_right 1 _
  have hsplit :
      ∀ {n : ℕ} (hn : 1 ≤ n),
        let α_star : ℝ := (n : ℝ) ^ (-(2 * p) / (1 + 2 * p + 2 * β))
        have hα_star : 0 < α_star := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
        ∫ ω, bX.hilbertScaleNorm σ (t / 2)
            (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2 ∂P ≤
          K_b * (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) +
            K_v * (n : ℝ)⁻¹ *
              ∑ i ∈ Finset.range (Nat.floor ((c_high ^ 2 / α_star) ^ ((2 * p)⁻¹)) + 1),
                ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε)) := by
    intro n hn α_star hα_star
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let sigmaHalfT : X →L[ℝ] X :=
      rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (t / 2) (by linarith)
    let K_cut : Y →L[ℝ] X := (h.spectralCutoffOp hα_star).comp A.adjoint
    let L : Y →L[ℝ] X := ((n : ℝ)⁻¹) • (sigmaHalfT.comp K_cut)
    let b_vec : X := (h.spectralCutoffOp hα_star) (A.adjoint (A u_true)) - u_true
    have hK_cut_summ : Summable fun m : ιY ↦ ‖K_cut (bY m)‖ ^ 2 := by
      have h0 := (h.summable_spectralCutoff_whiteNoise_sq bY le_rfl hα_star).1
      refine h0.congr fun m ↦ ?_
      have hid :
          rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((0 : ℝ) / 2) (by norm_num)
            (K_cut (bY m)) = K_cut (bY m) := by
        apply bX.repr.injective
        ext i
        simp [rpowOp_def]
      simp only [ContinuousLinearMap.comp_apply]
      change ‖rpowOp bX σ _ _ ((0 : ℝ) / 2) _ (K_cut (bY m))‖ ^ 2 = ‖K_cut (bY m)‖ ^ 2
      rw [hid]
    have hae_var :
        (fun ω ↦ sigmaHalfT (h.batchSpectralCutoffVarCyl P bY hα_star ξ n ω)) =ᵐ[P]
          fun ω ↦ ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY L ξ k ω := by
      have hall :
          ∀ᵐ ω ∂P, ∀ k ∈ Finset.Icc 1 n,
            (((n : ℝ)⁻¹) • sigmaHalfT) (whiteNoiseApply P bY K_cut ξ k ω) =
              whiteNoiseApply P bY L ξ k ω :=
        (eventually_all_finset (Finset.Icc 1 n)).mpr fun k _ ↦
          whiteNoiseApply_comp_ae hξ bY hK_cut_summ (((n : ℝ)⁻¹) • sigmaHalfT) k
      filter_upwards [hall] with ω hω
      simp only [batchSpectralCutoffVarCyl, map_smul, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ hω k hk
    have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hmem_var_sum :
        MemLp (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY L ξ k ω) 2 P := by
      suffices h_ind : ∀ s : Finset ℕ,
          MemLp (fun ω ↦ ∑ k ∈ s, whiteNoiseApply P bY L ξ k ω) 2 P from h_ind (Finset.Icc 1 n)
      intro s
      classical
      refine Finset.induction_on s ?_ ?_
      · simpa only [Finset.sum_empty] using
          (memLp_const (0 : X) : MemLp (fun _ : Ω ↦ (0 : X)) 2 P)
      · intro a s' ha ih
        have heq : (fun ω ↦ ∑ k ∈ insert a s', whiteNoiseApply P bY L ξ k ω) =
            fun ω ↦ whiteNoiseApply P bY L ξ a ω + ∑ k ∈ s', whiteNoiseApply P bY L ξ k ω :=
          funext fun ω ↦ Finset.sum_insert ha
        rw [heq]
        exact (memLp_whiteNoiseApply P bY L ξ a).add ih
    have hvar_int :
        Integrable (fun ω ↦
          bX.hilbertScaleNorm σ (t / 2)
            (h.batchSpectralCutoffVarCyl P bY hα_star ξ n ω) ^ 2) P := by
      have h1 :
          Integrable (fun ω ↦ ‖∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY L ξ k ω‖ ^ 2) P := by
        have h := hmem_var_sum.integrable_norm_rpow (by norm_num) (by norm_num)
        simpa only [h2r, Real.rpow_two] using h
      refine h1.congr ?_
      filter_upwards [hae_var] with ω hω
      rw [AssumptionOne.hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
        h.bddAbove_abs_sigma (by linarith), hω]
    have hint_rhs :
        Integrable (fun ω ↦
          2 * bX.hilbertScaleNorm σ (t / 2) b_vec ^ 2 +
            2 * bX.hilbertScaleNorm σ (t / 2)
              (h.batchSpectralCutoffVarCyl P bY hα_star ξ n ω) ^ 2) P :=
      (integrable_const _).add (hvar_int.const_mul 2)
    have hint_lhs :
        Integrable (fun ω ↦
          bX.hilbertScaleNorm σ (t / 2)
            (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2) P := by
      have hmem_err :
          MemLp
            (fun ω ↦ sigmaHalfT b_vec + ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY L ξ k ω)
            2 P :=
        (memLp_const (sigmaHalfT b_vec)).add hmem_var_sum
      have h1 : Integrable (fun ω ↦
          ‖sigmaHalfT b_vec + ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY L ξ k ω‖ ^ 2) P := by
        have h := hmem_err.integrable_norm_rpow (by norm_num) (by norm_num)
        simpa only [h2r, Real.rpow_two] using h
      refine h1.congr ?_
      filter_upwards [hae_var] with ω hω
      rw [AssumptionOne.hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
        h.bddAbove_abs_sigma (by linarith), batchSpectralCutoffErrorCyl, map_add, hω]
    have hpoint : ∀ ω : Ω,
        bX.hilbertScaleNorm σ (t / 2)
            (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2 ≤
          2 * bX.hilbertScaleNorm σ (t / 2) b_vec ^ 2 +
            2 * bX.hilbertScaleNorm σ (t / 2)
              (h.batchSpectralCutoffVarCyl P bY hα_star ξ n ω) ^ 2 := fun ω ↦ by
      rw [batchSpectralCutoffErrorCyl]
      exact AssumptionOne.hilbertScaleNorm_add_sq_le_of_nonneg bX σ (fun i ↦ (h.sigma_pos i).le)
        h.sigma_le_c_high (by linarith) _ _
    have hbias := h.batchSpectralCutoff_bias_sq_le ht0 hα_star
    have hvar := h.batchSpectralCutoff_var_mse_le ht0 hα_star bY hξ hn
    have hα_pow :
        α_star ^ ((t * (1 + 2 * ε) + 2 * β) / (2 * p)) =
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) := by
      dsimp only [α_star]
      rw [← Real.rpow_mul hn_pos.le]
      congr 1
      field_simp [hp_pos.ne', hD_pos.ne']
    calc
      ∫ ω, bX.hilbertScaleNorm σ (t / 2)
          (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * bX.hilbertScaleNorm σ (t / 2) b_vec ^ 2 +
              2 * bX.hilbertScaleNorm σ (t / 2)
                (h.batchSpectralCutoffVarCyl P bY hα_star ξ n ω) ^ 2) ∂P :=
            integral_mono hint_lhs hint_rhs hpoint
      _ = 2 * bX.hilbertScaleNorm σ (t / 2) b_vec ^ 2 +
            2 * ∫ ω, bX.hilbertScaleNorm σ (t / 2)
              (h.batchSpectralCutoffVarCyl P bY hα_star ξ n ω) ^ 2 ∂P := by
          rw [integral_add (integrable_const _) (hvar_int.const_mul 2), integral_const,
            probReal_univ, one_smul, integral_const_mul]
      _ ≤ 2 * (c_high ^ t * c_low ^ (-(t * (1 + 2 * ε) + 2 * β) / p) * S_u *
              α_star ^ ((t * (1 + 2 * ε) + 2 * β) / (2 * p))) +
            2 * ((γ ^ 2 / (n : ℝ)) * c_high ^ t * c_low ^ (-2 : ℝ) *
              ∑ i ∈ Finset.range (Nat.floor ((c_high ^ 2 / α_star) ^ ((2 * p)⁻¹)) + 1),
                ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε))) := by linarith
      _ = K_b * (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) +
            K_v * (n : ℝ)⁻¹ *
              ∑ i ∈ Finset.range (Nat.floor ((c_high ^ 2 / α_star) ^ ((2 * p)⁻¹)) + 1),
                ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε)) := by
          rw [hα_pow]
          dsimp only [K_b, K_v]
          ring
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: 1 + 2p > t(1 + 2ε)
    intro hgt
    let r : ℝ := 2 * p - t * (1 + 2 * ε)
    have hr_gt : -1 < r := by dsimp only [r]; linarith
    let C₁ : ℝ := 1 + K_b +
      K_v * (3 ^ (r + 1) * H_ch ^ ((r + 1) / (2 * p)) / (r + 1))
    have hH_pos : 0 < H_ch := by positivity
    have hC₁_pos : 0 < C₁ := by
      dsimp only [C₁]
      have hterm_nn : 0 ≤ K_v * (3 ^ (r + 1) * H_ch ^ ((r + 1) / (2 * p)) / (r + 1)) :=
        mul_nonneg hKv_nonneg
          (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hH_pos.le _)) (by linarith))
      linarith
    refine ⟨C₁, hC₁_pos, ?_⟩
    intro n hn α_star hα_star
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    let M : ℕ := Nat.floor ((c_high ^ 2 / α_star) ^ ((2 * p)⁻¹)) + 1
    have hα_le_one : α_star ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_ge_one
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hD_pos.le)
    have hM_le : (M : ℝ) + 1 ≤ 3 * (H_ch / α_star) ^ ((2 * p)⁻¹) := by
      have hfl : (Nat.floor ((c_high ^ 2 / α_star) ^ ((2 * p)⁻¹)) : ℝ) ≤
          (c_high ^ 2 / α_star) ^ ((2 * p)⁻¹) := Nat.floor_le (by positivity)
      have hch_le : (c_high ^ 2 / α_star) ^ ((2 * p)⁻¹) ≤ (H_ch / α_star) ^ ((2 * p)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hH_ge_ch hα_star.le)
          (by positivity)
      have hge1 : 1 ≤ (H_ch / α_star) ^ ((2 * p)⁻¹) :=
        Real.one_le_rpow (one_le_div hα_star |>.mpr (hα_le_one.trans hH_ge_one)) (by positivity)
      dsimp only [M]
      push_cast
      linarith
    have hsum_r :
        (∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ r) ≤
          (3 ^ (r + 1) * H_ch ^ ((r + 1) / (2 * p)) / (r + 1)) *
            (n : ℝ) ^ ((r + 1) / (1 + 2 * p + 2 * β)) := by
      have hs1 := sum_natCast_rpow_le M hr_gt
      have hs2 : ((M : ℝ) + 1) ^ (r + 1) ≤ (3 * (H_ch / α_star) ^ ((2 * p)⁻¹)) ^ (r + 1) :=
        Real.rpow_le_rpow (by positivity) hM_le (by linarith)
      rw [Real.mul_rpow (by norm_num) (by positivity),
        div_eq_mul_inv,
        Real.mul_rpow hH_pos.le (inv_nonneg.mpr hα_star.le),
        Real.inv_rpow hα_star.le, ← Real.rpow_neg hα_star.le,
        Real.mul_rpow (Real.rpow_nonneg hH_pos.le _) (Real.rpow_nonneg hα_star.le _),
        ← Real.rpow_mul hH_pos.le (y := (2 * p)⁻¹) (z := r + 1),
        ← Real.rpow_mul hα_star.le (y := -((2 * p)⁻¹)) (z := r + 1)] at hs2
      have hα_neg :
          α_star ^ (-(2 * p)⁻¹ * (r + 1)) =
            (n : ℝ) ^ ((r + 1) / (1 + 2 * p + 2 * β)) := by
        dsimp only [α_star]
        rw [← Real.rpow_mul hn_pos.le]
        congr 1
        field_simp [hp_pos.ne', hD_pos.ne']
      rw [hα_neg] at hs2
      calc
        ∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ r
            ≤ ((M : ℝ) + 1) ^ (r + 1) / (r + 1) := hs1
        _ ≤ (3 ^ (r + 1) * (H_ch ^ ((2 * p)⁻¹ * (r + 1)) *
              (n : ℝ) ^ ((r + 1) / (1 + 2 * p + 2 * β)))) / (r + 1) :=
            div_le_div_of_nonneg_right hs2 (by linarith)
        _ = (3 ^ (r + 1) * H_ch ^ ((r + 1) / (2 * p)) / (r + 1)) *
              (n : ℝ) ^ ((r + 1) / (1 + 2 * p + 2 * β)) := by
            have hexp_H : (2 * p)⁻¹ * (r + 1) = (r + 1) / (2 * p) := by ring
            rw [hexp_H]
            ring
    have hn_var_exp :
        (n : ℝ)⁻¹ * (n : ℝ) ^ ((r + 1) / (1 + 2 * p + 2 * β)) =
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      congr 1
      dsimp only [r]
      field_simp [hD_pos.ne']
      ring
    calc
      ∫ ω, bX.hilbertScaleNorm σ (t / 2)
          (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2 ∂P
          ≤ K_b * (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) +
              K_v * (n : ℝ)⁻¹ * ∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ r := hsplit hn
      _ ≤ K_b * (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) +
            K_v * (n : ℝ)⁻¹ * ((3 ^ (r + 1) * H_ch ^ ((r + 1) / (2 * p)) / (r + 1)) *
              (n : ℝ) ^ ((r + 1) / (1 + 2 * p + 2 * β))) := by
          gcongr
      _ = (K_b + K_v * (3 ^ (r + 1) * H_ch ^ ((r + 1) / (2 * p)) / (r + 1))) *
            (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) := by
          have hrearr :
              K_v * (n : ℝ)⁻¹ * ((3 ^ (r + 1) * H_ch ^ ((r + 1) / (2 * p)) / (r + 1)) *
                (n : ℝ) ^ ((r + 1) / (1 + 2 * p + 2 * β))) =
              (K_v * (3 ^ (r + 1) * H_ch ^ ((r + 1) / (2 * p)) / (r + 1))) *
                ((n : ℝ)⁻¹ * (n : ℝ) ^ ((r + 1) / (1 + 2 * p + 2 * β))) := by ring
          rw [hrearr, hn_var_exp]
          ring
      _ ≤ C₁ * (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [C₁]
          linarith
  · -- Case 2: 1 + 2p = t(1 + 2ε)
    intro heq
    let L_const : ℝ := 1 + Real.log (2 * H_ch ^ ((2 * p)⁻¹))
    have hL_pos : 0 < L_const := by
      have hge1 : 1 ≤ H_ch ^ ((2 * p)⁻¹) := Real.one_le_rpow hH_ge_one (by positivity)
      have hlog : 0 ≤ Real.log (2 * H_ch ^ ((2 * p)⁻¹)) :=
        Real.log_nonneg (by linarith)
      dsimp only [L_const]
      linarith
    let C₂ : ℝ := 1 + K_b + K_v * L_const
    refine ⟨C₂, by dsimp only [C₂]; positivity, ?_⟩
    intro n hn α_star hα_star
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    let M : ℕ := Nat.floor ((c_high ^ 2 / α_star) ^ ((2 * p)⁻¹)) + 1
    have hM_pos : 1 ≤ M := Nat.succ_pos _
    have hα_le_one : α_star ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_ge_one
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hD_pos.le)
    have hM_le : (M : ℝ) ≤ 2 * H_ch ^ ((2 * p)⁻¹) * (n : ℝ) := by
      have hfl : (Nat.floor ((c_high ^ 2 / α_star) ^ ((2 * p)⁻¹)) : ℝ) ≤
          (c_high ^ 2 / α_star) ^ ((2 * p)⁻¹) := Nat.floor_le (by positivity)
      have hch_le : (c_high ^ 2 / α_star) ^ ((2 * p)⁻¹) ≤ (H_ch / α_star) ^ ((2 * p)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hH_ge_ch hα_star.le)
          (by positivity)
      have hsplit_H :
          (H_ch / α_star) ^ ((2 * p)⁻¹) =
            H_ch ^ ((2 * p)⁻¹) * (n : ℝ) ^ ((1 : ℝ) / (1 + 2 * p + 2 * β)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hα_star.le),
          Real.inv_rpow hα_star.le, ← Real.rpow_neg hα_star.le]
        congr 1
        dsimp only [α_star]
        rw [← Real.rpow_mul hn_pos.le]
        congr 1
        field_simp [hp_pos.ne', hD_pos.ne']
      have hn_rpow_le : (n : ℝ) ^ ((1 : ℝ) / (1 + 2 * p + 2 * β)) ≤ (n : ℝ) := by
        calc
          (n : ℝ) ^ ((1 : ℝ) / (1 + 2 * p + 2 * β)) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge_one (div_le_one hD_pos |>.mpr (by linarith))
          _ = (n : ℝ) := Real.rpow_one _
      have hge1 : 1 ≤ H_ch ^ ((2 * p)⁻¹) * (n : ℝ) :=
        one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow hH_ge_one (by positivity)) hn_ge_one
      dsimp only [M]
      push_cast
      nlinarith
    have hlogM : 1 + Real.log (M : ℝ) ≤ L_const * (1 + Real.log (n : ℝ)) := by
      have hlog_le : Real.log (M : ℝ) ≤ Real.log (2 * H_ch ^ ((2 * p)⁻¹) * (n : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr hM_pos) hM_le
      have h2H_pos : 0 < 2 * H_ch ^ ((2 * p)⁻¹) := by positivity
      rw [Real.log_mul h2H_pos.ne' hn_pos.ne'] at hlog_le
      have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_one
      have h2H_ge1 : 1 ≤ 2 * H_ch ^ ((2 * p)⁻¹) := by
        have := Real.one_le_rpow hH_ge_one (by positivity : 0 ≤ (2 * p)⁻¹)
        linarith
      have hlog2H_nonneg : 0 ≤ Real.log (2 * H_ch ^ ((2 * p)⁻¹)) := Real.log_nonneg h2H_ge1
      dsimp only [L_const]
      nlinarith
    have hsum_inv :
        (∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε))) ≤
          L_const * (1 + Real.log (n : ℝ)) := by
      have hexp_m1 : 2 * p - t * (1 + 2 * ε) = -1 := by linarith
      have hcongr :
          (∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε))) =
            ∑ i ∈ Finset.range M, ((i + 1 : ℝ))⁻¹ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hexp_m1, Real.rpow_neg_one]
      rw [hcongr]
      have hsum_le := sum_natCast_inv_le M
      rw [max_eq_right (Nat.one_le_cast.mpr hM_pos)] at hsum_le
      exact hsum_le.trans hlogM
    have hbias_exp :
        (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) =
          (n : ℝ)⁻¹ * (1 + 0) := by
      have hexp1 : -(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β) = -1 := by
        rw [← heq]
        field_simp [hD_pos.ne']
      rw [hexp1, Real.rpow_neg_one, add_zero, mul_one]
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_one
    calc
      ∫ ω, bX.hilbertScaleNorm σ (t / 2)
          (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2 ∂P
          ≤ K_b * (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) +
              K_v * (n : ℝ)⁻¹ *
                ∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε)) := hsplit hn
      _ ≤ K_b * ((n : ℝ)⁻¹ * (1 + Real.log (n : ℝ))) +
            K_v * (n : ℝ)⁻¹ * (L_const * (1 + Real.log (n : ℝ))) := by
          have hb_le :
              (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) ≤
                (n : ℝ)⁻¹ * (1 + Real.log (n : ℝ)) := by
            rw [hbias_exp]
            gcongr
          gcongr
      _ = (K_b + K_v * L_const) * ((n : ℝ)⁻¹ * (1 + Real.log (n : ℝ))) := by ring
      _ ≤ C₂ * ((n : ℝ)⁻¹ * (1 + Real.log (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [C₂]
          linarith
  · -- Case 3: 1 + 2p < t(1 + 2ε)
    intro hlt
    let δ : ℝ := t * (1 + 2 * ε) - (1 + 2 * p)
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    let C₃ : ℝ := 1 + K_b + K_v * (1 + δ⁻¹)
    refine ⟨C₃, by dsimp only [C₃]; positivity, ?_⟩
    intro n hn α_star hα_star
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    let M : ℕ := Nat.floor ((c_high ^ 2 / α_star) ^ ((2 * p)⁻¹)) + 1
    have hs_p : Summable fun i : ℕ ↦ ((i + 1 : ℝ)) ^ (-1 - δ) := by
      have hs1 := (Real.summable_nat_rpow_inv (p := 1 + δ)).mpr (by linarith)
      have hs2 : Summable fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ (1 + δ))⁻¹ :=
        (summable_nat_add_iff 1).mpr hs1
      refine hs2.congr fun i ↦ ?_
      push_cast
      rw [← Real.rpow_neg (by positivity)]
      congr 1
      ring
    have hsum_δ :
        (∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε))) ≤ 1 + δ⁻¹ := by
      have hcongr :
          (∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε))) =
            ∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (-1 - δ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        dsimp only [δ]
        ring
      rw [hcongr]
      exact (hs_p.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity).trans
        (tsum_natCast_rpow_le hδ_pos)
    have hbias_le :
        (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) ≤ (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le hn_ge_one ?_
      rw [div_le_iff₀ hD_pos]
      linarith
    calc
      ∫ ω, bX.hilbertScaleNorm σ (t / 2)
          (h.batchSpectralCutoffErrorCyl P bY hα_star ξ n ω) ^ 2 ∂P
          ≤ K_b * (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / (1 + 2 * p + 2 * β)) +
              K_v * (n : ℝ)⁻¹ *
                ∑ i ∈ Finset.range M, ((i + 1 : ℝ)) ^ (2 * p - t * (1 + 2 * ε)) := hsplit hn
      _ ≤ K_b * (n : ℝ)⁻¹ + K_v * (n : ℝ)⁻¹ * (1 + δ⁻¹) := by gcongr
      _ = (K_b + K_v * (1 + δ⁻¹)) * (n : ℝ)⁻¹ := by ring
      _ ≤ C₃ * (n : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [C₃]
          linarith

/-- **Corollary 1.9 (`c:minimaxdiag1`, Regime 1)**: under `Assumption 2'`, when
$\bar{\tau}_{\mathrm{b}} \le 1$ and $\bar{\tau}_{\mathrm{v}} \le 1$, for any $\theta \in (0, 1]$
choosing the optimal regularization parameter
$$\alpha_\star(\theta, n) =
  \theta^{-\frac{1 + 2p + 2\varepsilon}
    {1 + 2p + 2\beta + \theta[t(1 + 2\varepsilon) + 2\varepsilon]}}
  n^{\frac{2\beta - 2\varepsilon + \theta[t(1 + 2\varepsilon) + 2\varepsilon]}
    {1 + 2p + 2\beta + \theta[t(1 + 2\varepsilon) + 2\varepsilon]}}$$
yields
$$\mathbb{E}\left[\|\bar{u}_n - u^\dagger\|_t^2\right] \le
  C_{\mathrm{reg1}} \,
  \theta^{-\frac{2\beta + t(1 + 2\varepsilon)}
    {1 + 2p + 2\beta + \theta[t(1 + 2\varepsilon) + 2\varepsilon]}}
  n^{-\frac{t(1 + 2\varepsilon) + 2\beta}
    {1 + 2p + 2\beta + \theta[t(1 + 2\varepsilon) + 2\varepsilon]}}.$$ -/
theorem minimaxDiag3DVar_regime1
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hτb_bar : (t * (1 + 2 * ε) + 2 * β) / (2 * (1 + 2 * ε + 2 * p)) ≤ 1)
    (hτv_bar : (t * (1 + 2 * ε) + 2 * ε) / (1 + 2 * ε + 2 * p) ≤ 1)
    {ιY Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P) :
    ∃ C_reg1 > 0, ∀ {θ : ℝ} (hθ0 : 0 < θ), θ ≤ 1 → ∀ {n : ℕ} (hn : 1 ≤ n),
      let D : ℝ := 1 + 2 * p + 2 * β + θ * (t * (1 + 2 * ε) + 2 * ε)
      let α_star : ℝ :=
        θ ^ (-(1 + 2 * p + 2 * ε) / D) *
          (n : ℝ) ^ ((2 * β - 2 * ε + θ * (t * (1 + 2 * ε) + 2 * ε)) / D)
      have hα_star : 0 < α_star :=
        mul_pos (Real.rpow_pos_of_pos hθ0 _)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) _)
      let h_star : AssumptionTwoPrime bX σ a A α_star γ ε p β c_low c_high u₀ u_true := {
        alpha_pos := hα_star
        gamma_nonneg := h.gamma_nonneg
        eps_pos := h.eps_pos
        p_pos := h.p_pos
        beta_nonneg := h.beta_nonneg
        c_low_pos := h.c_low_pos
        c_high_pos := h.c_high_pos
        c_low_le := h.c_low_le
        sigma_pos := h.sigma_pos
        sigma_lower := h.sigma_lower
        sigma_upper := h.sigma_upper
        a_pos := h.a_pos
        a_lower := h.a_lower
        a_upper := h.a_upper
        bddAbove_a_sq := h.bddAbove_a_sq
        adjoint_comp_eq := h.adjoint_comp_eq
        init_sobolev := h.init_sobolev
      }
      ∫ ω, bX.hilbertScaleNorm σ (t / 2)
          (h_star.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ∂P ≤
        C_reg1 * θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D) := by
  have heps_pos : 0 < ε := h.eps_pos
  have hp_pos : 0 < p := h.p_pos
  have hβ_nonneg : 0 ≤ β := h.beta_nonneg
  let B : ℝ := t * (1 + 2 * ε) + 2 * β
  let V : ℝ := t * (1 + 2 * ε) + 2 * ε
  let S : ℝ := 1 + 2 * p + 2 * ε
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  have hV_pos : 0 < V := by dsimp only [V]; positivity
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  let C_b : ℝ := 2 * c_high ^ t * max 1 (c_low ^ (-6 : ℝ)) *
    (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2)
  let C_v : ℝ := 8 * c_high ^ (t + 1) * max 1 (c_low ^ (-3 : ℝ)) * (1 + V⁻¹) * γ ^ 2
  let C_reg1 : ℝ := 1 + C_b + C_v
  have hC_pos : 0 < C_reg1 := by
    have hSu : 0 ≤ ∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2 :=
      tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    have := h.c_high_pos
    dsimp only [C_reg1, C_b, C_v]
    positivity
  refine ⟨C_reg1, hC_pos, ?_⟩
  intro θ hθ0 hθ1 n hn D α_star hα_star h_star
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let τb : ℝ := B / (2 * S)
  let τv : ℝ := (1 - θ) * (V / S)
  have hτb0 : 0 ≤ τb := div_nonneg hB_nonneg (by positivity)
  have hτb1 : τb ≤ 1 := by
    dsimp only [τb, B, S]
    convert hτb_bar using 2
    ring
  have hτv0 : 0 ≤ τv := mul_nonneg (by linarith) (div_nonneg hV_pos.le hS_pos.le)
  have hτv1 : τv ≤ 1 := by
    have hVS : V / S ≤ 1 := by
      dsimp only [V, S]
      convert hτv_bar using 2
      ring
    nlinarith [div_nonneg hV_pos.le hS_pos.le]
  have hτv_lt : τv < (t * (1 + 2 * ε) + 2 * ε) / (1 + 2 * ε + 2 * p) := by
    have hVS_eq : (t * (1 + 2 * ε) + 2 * ε) / (1 + 2 * ε + 2 * p) = V / S := by
      dsimp only [V, S]; ring
    rw [hVS_eq]
    dsimp only [τv]
    nlinarith [div_pos hV_pos hS_pos]
  have hmse := h_star.diag3DVar_mse_le ht0 hτb0 hτb1
    (by dsimp only [τb, B, S]; ring_nf; exact le_rfl)
    hτv0 hτv1 hτv_lt bY hξ hn
  -- Key identity: n / α_star = (θ * n) ^ (S / D)
  have hratio : (n : ℝ) / α_star = (θ * (n : ℝ)) ^ (S / D) := by
    have hD_rel : D = S + (2 * β - 2 * ε + θ * V) := by
      dsimp only [D, S, V]; ring
    dsimp only [α_star]
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hθ0.le, ← Real.rpow_neg hn_pos.le]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [mul_left_comm ((n : ℝ) ^ (1 : ℝ)), ← Real.rpow_add hn_pos, Real.mul_rpow hθ0.le hn_pos.le]
    congr 1
    · congr 1; dsimp only [S]; ring
    · congr 1
      have h1 : (1 : ℝ) + -((2 * β - 2 * ε + θ * (t * (1 + 2 * ε) + 2 * ε)) / D) = S / D := by
        field_simp [hD_pos.ne']
        rw [hD_rel]
        dsimp only [V, S]
        ring
      exact h1
  have hbias_term :
      ((n : ℝ) / α_star) ^ (-2 * τb) =
        θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D) := by
    rw [hratio, ← Real.rpow_mul (by positivity), Real.mul_rpow hθ0.le hn_pos.le]
    have hexp : (S / D) * (-2 * τb) = -(t * (1 + 2 * ε) + 2 * β) / D := by
      dsimp only [τb, B]
      field_simp [hS_pos.ne', hD_pos.ne']
    rw [hexp]
    congr 1
    congr 1
    ring
  have hvar_term :
      θ⁻¹ * (α_star)⁻¹ * ((n : ℝ) / α_star) ^ (-τv) =
        θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D) := by
    have hD_rel : D = S + 2 * β - 2 * ε + θ * V := by dsimp only [D, S, V]; ring
    have hBV : 2 * β + t * (1 + 2 * ε) = B := by dsimp only [B]; ring
    rw [hratio, ← Real.rpow_mul (by positivity), Real.mul_rpow hθ0.le hn_pos.le]
    dsimp only [α_star]
    rw [mul_inv, ← Real.rpow_neg hθ0.le, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg_one θ]
    have hrearr :
        θ ^ (-1 : ℝ) * (θ ^ (-(-(1 + 2 * p + 2 * ε) / D)) *
          (n : ℝ) ^ (-((2 * β - 2 * ε + θ * (t * (1 + 2 * ε) + 2 * ε)) / D))) *
          (θ ^ ((S / D) * (-τv)) * (n : ℝ) ^ ((S / D) * (-τv))) =
        (θ ^ (-1 : ℝ) * θ ^ (-(-(1 + 2 * p + 2 * ε) / D)) * θ ^ ((S / D) * (-τv))) *
          ((n : ℝ) ^ (-((2 * β - 2 * ε + θ * (t * (1 + 2 * ε) + 2 * ε)) / D)) *
            (n : ℝ) ^ ((S / D) * (-τv))) := by ring
    rw [hrearr, ← Real.rpow_add hθ0, ← Real.rpow_add hθ0, ← Real.rpow_add hn_pos]
    congr 1
    · congr 1
      dsimp only [τv]
      have hS_eq : 1 + 2 * p + 2 * ε = S := rfl
      rw [hS_eq, hBV]
      field_simp [hS_pos.ne', hD_pos.ne']
      rw [hD_rel]
      dsimp only [B, V, S]
      ring
    · congr 1
      dsimp only [τv]
      have hV_eq : t * (1 + 2 * ε) + 2 * ε = V := rfl
      rw [hV_eq, hD_rel]
      field_simp [hS_pos.ne', hD_pos.ne']
      dsimp only [V, S]
      ring
  have hclow_b : c_low ^ (-6 * τb) ≤ max 1 (c_low ^ (-6 : ℝ)) := by
    by_cases hcl1 : 1 ≤ c_low
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hcl1 (by linarith)).trans (le_max_left 1 _)
    · push Not at hcl1
      have h1 : c_low ^ (-6 * τb) ≤ c_low ^ (-6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h.c_low_pos hcl1.le (by linarith)
      exact h1.trans (le_max_right 1 _)
  have hclow_v : c_low ^ (-3 * τv) ≤ max 1 (c_low ^ (-3 : ℝ)) := by
    by_cases hcl1 : 1 ≤ c_low
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hcl1 (by linarith)).trans (le_max_left 1 _)
    · push Not at hcl1
      have h1 : c_low ^ (-3 * τv) ≤ c_low ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h.c_low_pos hcl1.le (by linarith)
      exact h1.trans (le_max_right 1 _)
  have hdenom_eq :
      (t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p) = θ * V := by
    dsimp only [τv, V, S]
    field_simp [hS_pos.ne']
    ring
  have hgap :
      1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹ ≤ (1 + V⁻¹) * θ⁻¹ := by
    rw [hdenom_eq, mul_inv, mul_comm θ⁻¹ V⁻¹]
    have h1_le_θinv : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ0).mpr hθ1
    nlinarith [inv_pos.mpr hV_pos]
  have hgap_nonneg :
      0 ≤ 1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹ := by
    rw [hdenom_eq]
    positivity
  have hc_hi : 0 < c_high := h.c_high_pos
  have hc_lo : 0 < c_low := h.c_low_pos
  have hSu_nonneg : 0 ≤ ∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2 :=
    tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have hbias_le :
      2 * c_high ^ t * c_low ^ (-6 * τb) *
          (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) *
          ((n : ℝ) / α_star) ^ (-2 * τb) ≤
        C_b * (θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D)) := by
    rw [hbias_term]
    dsimp only [C_b]
    gcongr
  have hvar_le :
      8 * c_high ^ (t + 1) * c_low ^ (-3 * τv) *
          (1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹) *
          (γ ^ 2 / α_star) * ((n : ℝ) / α_star) ^ (-τv) ≤
        C_v * (θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D)) := by
    have hrearr :
        8 * c_high ^ (t + 1) * c_low ^ (-3 * τv) *
            (1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹) *
            (γ ^ 2 / α_star) * ((n : ℝ) / α_star) ^ (-τv) =
          (8 * c_high ^ (t + 1) * c_low ^ (-3 * τv) *
            (1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹) * γ ^ 2) *
            ((α_star)⁻¹ * ((n : ℝ) / α_star) ^ (-τv)) := by
      rw [div_eq_mul_inv]
      ring
    rw [hrearr]
    have hstep :
        (8 * c_high ^ (t + 1) * c_low ^ (-3 * τv) *
          (1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹) * γ ^ 2) *
          ((α_star)⁻¹ * ((n : ℝ) / α_star) ^ (-τv)) ≤
        (8 * c_high ^ (t + 1) * max 1 (c_low ^ (-3 : ℝ)) * ((1 + V⁻¹) * θ⁻¹) * γ ^ 2) *
          ((α_star)⁻¹ * ((n : ℝ) / α_star) ^ (-τv)) := by
      gcongr
    have hstep2 :
        (8 * c_high ^ (t + 1) * max 1 (c_low ^ (-3 : ℝ)) * ((1 + V⁻¹) * θ⁻¹) * γ ^ 2) *
          ((α_star)⁻¹ * ((n : ℝ) / α_star) ^ (-τv)) =
        C_v * (θ⁻¹ * (α_star)⁻¹ * ((n : ℝ) / α_star) ^ (-τv)) := by
      dsimp only [C_v]
      ring
    rw [hstep2, hvar_term] at hstep
    exact hstep
  calc
    ∫ ω, bX.hilbertScaleNorm σ (t / 2)
        (h_star.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ∂P
        ≤ 2 * c_high ^ t * c_low ^ (-6 * τb) *
            (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) *
            ((n : ℝ) / α_star) ^ (-2 * τb) +
          8 * c_high ^ (t + 1) * c_low ^ (-3 * τv) *
            (1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹) *
            (γ ^ 2 / α_star) * ((n : ℝ) / α_star) ^ (-τv) := hmse
    _ ≤ C_b * (θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D)) +
        C_v * (θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D)) := add_le_add hbias_le hvar_le
    _ = (C_b + C_v) * (θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D)) := by ring
    _ ≤ C_reg1 * (θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [C_reg1]
        linarith
    _ = C_reg1 * θ ^ (-(2 * β + t * (1 + 2 * ε)) / D) *
          (n : ℝ) ^ (-(t * (1 + 2 * ε) + 2 * β) / D) := by ring

/-- **Corollary 1.9 (`c:minimaxdiag1`, Regime 2)**: under `Assumption 2'`, when
$\bar{\tau}_{\mathrm{b}} > 1$ and $\bar{\tau}_{\mathrm{v}} > 1$, taking
$\tau_{\mathrm{b}} = \tau_{\mathrm{v}} = 1$ and $\alpha = 1$ yields
$$\mathbb{E}\left[\|\bar{u}_n - u^\dagger\|_t^2\right] \le C_{\mathrm{reg2}} \, n^{-1}.$$ -/
theorem minimaxDiag3DVar_regime2
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hτb_bar : 1 < (t * (1 + 2 * ε) + 2 * β) / (2 * (1 + 2 * ε + 2 * p)))
    (hτv_bar : 1 < (t * (1 + 2 * ε) + 2 * ε) / (1 + 2 * ε + 2 * p))
    {ιY Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P) :
    ∃ C_reg2 > 0, ∀ {n : ℕ}, 1 ≤ n →
      let h_one : AssumptionTwoPrime bX σ a A 1 γ ε p β c_low c_high u₀ u_true := {
        alpha_pos := zero_lt_one
        gamma_nonneg := h.gamma_nonneg
        eps_pos := h.eps_pos
        p_pos := h.p_pos
        beta_nonneg := h.beta_nonneg
        c_low_pos := h.c_low_pos
        c_high_pos := h.c_high_pos
        c_low_le := h.c_low_le
        sigma_pos := h.sigma_pos
        sigma_lower := h.sigma_lower
        sigma_upper := h.sigma_upper
        a_pos := h.a_pos
        a_lower := h.a_lower
        a_upper := h.a_upper
        bddAbove_a_sq := h.bddAbove_a_sq
        adjoint_comp_eq := h.adjoint_comp_eq
        init_sobolev := h.init_sobolev
      }
      ∫ ω, bX.hilbertScaleNorm σ (t / 2)
          (h_one.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ∂P ≤
        C_reg2 * (n : ℝ)⁻¹ := by
  have heps_pos : 0 < ε := h.eps_pos
  have hp_pos : 0 < p := h.p_pos
  let C_b : ℝ := 2 * c_high ^ t * c_low ^ (-6 : ℝ) *
    (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2)
  let C_v : ℝ := 8 * c_high ^ (t + 1) * c_low ^ (-3 : ℝ) *
    (1 + ((t * (1 + 2 * ε) + 2 * ε) - 1 * (1 + 2 * ε + 2 * p))⁻¹) * γ ^ 2
  let C_reg2 : ℝ := 1 + C_b + C_v
  have hgap_pos : 0 < (t * (1 + 2 * ε) + 2 * ε) - 1 * (1 + 2 * ε + 2 * p) := by
    rw [one_lt_div (by positivity)] at hτv_bar
    linarith
  have hC_pos : 0 < C_reg2 := by
    have hSu : 0 ≤ ∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2 :=
      tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    have := h.c_high_pos; have := h.c_low_pos
    dsimp only [C_reg2, C_b, C_v]
    positivity
  refine ⟨C_reg2, hC_pos, ?_⟩
  intro n hn h_one
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hmse := h_one.diag3DVar_mse_le ht0 zero_le_one le_rfl hτb_bar.le
    zero_le_one le_rfl hτv_bar bY hξ hn
  have hn_m2_le : ((n : ℝ) / 1) ^ (-2 * (1 : ℝ)) ≤ (n : ℝ)⁻¹ := by
    rw [div_one, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num)
  have hn_m1_eq : ((n : ℝ) / 1) ^ (-(1 : ℝ)) = (n : ℝ)⁻¹ := by
    rw [div_one, Real.rpow_neg_one]
  have hSu_nonneg : 0 ≤ ∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2 :=
    tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  calc
    ∫ ω, bX.hilbertScaleNorm σ (t / 2)
        (h_one.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ∂P
        ≤ 2 * c_high ^ t * c_low ^ (-6 * (1 : ℝ)) *
            (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) *
            ((n : ℝ) / 1) ^ (-2 * (1 : ℝ)) +
          8 * c_high ^ (t + 1) * c_low ^ (-3 * (1 : ℝ)) *
            (1 + ((t * (1 + 2 * ε) + 2 * ε) - 1 * (1 + 2 * ε + 2 * p))⁻¹) *
            (γ ^ 2 / 1) * ((n : ℝ) / 1) ^ (-(1 : ℝ)) := hmse
    _ ≤ C_b * (n : ℝ)⁻¹ + C_v * (n : ℝ)⁻¹ := by
        have hc_hi : 0 < c_high := h.c_high_pos
        have hc_lo : 0 < c_low := h.c_low_pos
        rw [hn_m1_eq]
        have hCb_eq :
            2 * c_high ^ t * c_low ^ (-6 * (1 : ℝ)) *
              (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) = C_b := by
          dsimp only [C_b]
          norm_num
        have hCv_eq :
            8 * c_high ^ (t + 1) * c_low ^ (-3 * (1 : ℝ)) *
              (1 + ((t * (1 + 2 * ε) + 2 * ε) - 1 * (1 + 2 * ε + 2 * p))⁻¹) *
              (γ ^ 2 / 1) = C_v := by
          dsimp only [C_v]
          norm_num
        rw [hCb_eq, hCv_eq]
        gcongr
    _ = (C_b + C_v) * (n : ℝ)⁻¹ := by ring
    _ ≤ C_reg2 * (n : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [C_reg2]
        linarith

end AssumptionTwoPrime

end MinimaxRates

end Papers.arxiv_2110_03045
