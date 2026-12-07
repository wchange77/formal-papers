module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19992.ErratumForcing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Proposition 4.2 and Theorem 4.1 Continuous-Forcing Counterexamples (`arXiv:2605.19992v1`)

Formalizes the counterexamples refuting the literal classical well-posedness claims of Proposition
4.2 (`MAS_arxive_0515.tex:697`) and Theorem 4.1 (`:622`) under the paper's standing forcing
regularity $f \in C(\overline{Q}_\infty)$ (`:470`), both for pointwise $C^{2,1}$ solutions and
for $C(\mathbb{R}_{\ge 0}; H^2(0, 1)) \cap C^1(\mathbb{R}_{\ge 0}; L^2(0, 1))$ solutions
(`prop_4_1_continuous_forcing_counterexample`, `theorem_4_1_continuous_forcing_counterexample`),
together with the lifted tracking-error Bessel-contradiction bridge used by
`Papers.arxiv_2605_19992.ClosedLoopErrata`.
-/

public section
noncomputable section
open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace Topology
namespace Papers.arxiv_2605_19992

local instance instIsFiniteMeasureInterval01_wpe :
    IsFiniteMeasure (volume.restrict (interval01 : Set ℝ)) := ⟨by simp⟩

private lemma integral_mul_eq_scalarL2_inner_wpe {f g : ℝ → ℝ} {u v : ScalarL2}
    (hf : f =ᵐ[volume.restrict (interval01 : Set ℝ)] u)
    (hg : g =ᵐ[volume.restrict (interval01 : Set ℝ)] v) :
    (∫ t in (0 : ℝ)..1, f t * g t) = ⟪u, v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| hf.mp <| hg.mono fun _ hgt hft ↦ by
    simp [hft, hgt, RCLike.inner_apply, mul_comm]

/-! ### Section 1: Proposition 4.2 and Theorem 4.1 $C(\overline{Q}_\infty)$ disproofs -/

private lemma orthonormal_erratum3Modes1 :
    Orthonormal ℝ (fun k ↦ toScalarL2 (drMode 1 zero_lt_one (erratum3Subseq k))) := by
  rw [orthonormal_iff_ite]; intro j k; by_cases hjk : j = k
  · subst hjk; simp [norm_toScalarL2_drMode]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    exact inner_toScalarL2_drMode_eq_zero 1 zero_lt_one
      (erratum3Subseq_strictMono.injective.ne hjk)

private lemma abs_integral_quad_mul_drMode1_le (n : ℕ) (a₀ a₁ a₂ M : ℝ)
    (ha₀ : |a₀| ≤ M) (ha₁ : |a₁| ≤ M) (ha₂ : |a₂| ≤ M) :
    |∫ x in (0 : ℝ)..1, (a₀ + a₁ * x + a₂ * x ^ 2) * drMode 1 zero_lt_one n x| ≤
      18 * M / drFreq 1 zero_lt_one n := by
  let p : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
  let p' : ℝ → ℝ := fun x ↦ a₁ + 2 * a₂ * x
  let ω := drFreq 1 zero_lt_one n; let c := drNorm 1 zero_lt_one n
  let v : ℝ → ℝ := fun x ↦ -c * Real.cos (ω * x) / ω
  have hω : 0 < ω := zero_lt_one.trans (drFreq_gt_one 1 zero_lt_one n)
  have hc := drNorm_bounds 1 zero_lt_one n; have hM : 0 ≤ M := (abs_nonneg a₀).trans ha₀
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := p) (v := v) (u' := p') (v' := drMode 1 zero_lt_one n)
    (fun x _ ↦ (((hasDerivAt_const x a₀).add ((hasDerivAt_id' x).const_mul a₁)).add
      ((hasDerivAt_pow 2 x).const_mul a₂)).congr_deriv (by dsimp only [p']; push_cast; ring))
    (fun x _ ↦ (((((hasDerivAt_id' x).const_mul ω).cos).const_mul (-c))).div_const ω |>.congr_deriv
      (by rw [drMode_def]; dsimp only [ω, c] at hω ⊢; field_simp [hω.ne']))
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    ((continuous_drMode 1 zero_lt_one n).intervalIntegrable 0 1)
  have hv_bd (x : ℝ) : |v x| ≤ 2 / ω := by
    dsimp only [v]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (zero_lt_one.trans hc.1), abs_of_pos hω]
    exact div_le_div_of_nonneg_right ((mul_le_mul hc.2.le (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_two).trans_eq (mul_one 2)) hω.le
  have hmul {a t : ℝ} (ha : |a| ≤ M) (h0 : 0 ≤ t) (h1 : t ≤ 1) : |a * t| ≤ M := by
    rw [abs_mul, abs_of_nonneg h0]; nlinarith
  have hp_bd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |p x| ≤ 3 * M := by
    linarith [abs_add_le (a₀ + a₁ * x) (a₂ * x ^ 2), abs_add_le a₀ (a₁ * x),
      hmul ha₁ hx.1 hx.2, hmul ha₂ (sq_nonneg x) (by nlinarith [hx.1, hx.2])]
  have hp'_bd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |p' x| ≤ 3 * M := by
    have h2 : |2 * a₂ * x| ≤ 2 * M := by
      rw [mul_assoc, abs_mul, abs_of_pos two_pos]; linarith [hmul ha₂ hx.1 hx.2]
    linarith [abs_add_le a₁ (2 * a₂ * x)]
  have hint_bd : |∫ x in (0 : ℝ)..1, p' x * v x| ≤ 3 * M * (2 / ω) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x ↦ p' x * v x) (C := 3 * M * (2 / ω)) fun x hx ↦ by
        rw [uIoc_of_le zero_le_one] at hx; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hp'_bd x (Ioc_subset_Icc_self hx)) (hv_bd x) (abs_nonneg _)
          (by positivity)
    simpa using hle
  have hpv (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |p x * v x| ≤ 3 * M * (2 / ω) :=
    abs_mul (p x) (v x) ▸ mul_le_mul (hp_bd x hx) (hv_bd x) (abs_nonneg _) (by positivity)
  rw [hibp]; linarith [abs_sub (p 1 * v 1 - p 0 * v 0) (∫ x in (0 : ℝ)..1, p' x * v x),
    abs_sub (p 1 * v 1) (p 0 * v 0), hpv 1 ⟨zero_le_one, le_rfl⟩,
    hpv 0 ⟨le_rfl, zero_le_one⟩, hint_bd,
    show (18 : ℝ) * M / ω = 3 * (3 * M * (2 / ω)) by ring]

private lemma erratum3_bessel_contradiction
    {Φ : ℝ → StateSpaceL2 2} (hΦ0 : Φ 0 = 0) (hΦ_cont : ContinuousOn Φ (Icc 0 1))
    {quadTerm : Fin 2 → ℝ → ℝ → ℝ}
    (hq_cont : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x ↦ quadTerm i x t) (Icc 0 1))
    {b₀ b₁ b₂ : ℝ → ℝ} (hb₀ : ContinuousOn b₀ (Icc 0 1)) (hb₁ : ContinuousOn b₁ (Icc 0 1))
    (hb₂ : ContinuousOn b₂ (Icc 0 1))
    (hsum_q : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      quadTerm 0 x t + quadTerm 1 x t = b₀ t + b₁ t * x + b₂ t * x ^ 2)
    (hderiv : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ ht : Φ t ∈ (opAL2 erratum3Params).domain,
      HasDerivWithinAt Φ (opAL2 erratum3Params ⟨Φ t, ht⟩ +
        toStateSpaceL2 (fun i x ↦ erratum3Forcing x t + quadTerm i x t)) (Icc 0 1) t) :
    False := by
  obtain ⟨h1, _⟩ := hderiv 1 ⟨zero_lt_one, le_rfl⟩
  let z : ScalarL2 := opAL2 erratum3Params ⟨Φ 1, h1⟩ 0 + opAL2 erratum3Params ⟨Φ 1, h1⟩ 1
  let e : ℕ → ScalarL2 := fun k ↦ toScalarL2 (drMode 1 zero_lt_one (erratum3Subseq k))
  let S_lin : StateSpaceL2 2 →L[ℝ] ScalarL2 := LinearMap.mkContinuous
    { toFun := fun u ↦ u 0 + u 1, map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; abel
      map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_add]; rfl } 2 fun u ↦ by
    have hcomp (i : Fin 2) : ‖u i‖ ≤ ‖u‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)
    exact (norm_add_le _ _).trans (by linarith [hcomp 0, hcomp 1])
  let L : ℕ → StateSpaceL2 2 →L[ℝ] ℝ := fun k ↦ (innerSL ℝ (e k)).comp S_lin
  let y : ℕ → ℝ → ℝ := fun k t ↦ L k (Φ t)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hb₀
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hb₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hb₂
  let M := max M₀ (max M₁ M₂)
  let r : ℕ → ℝ → ℝ := fun k s ↦ ∫ x in (0 : ℝ)..1,
    (b₀ s + b₁ s * x + b₂ s * x ^ 2) * drMode 1 zero_lt_one (erratum3Subseq k) x
  have hr_cont (k : ℕ) : ContinuousOn (r k) (Icc 0 1) := by
    have hc := continuous_drMode 1 zero_lt_one (erratum3Subseq k)
    have hr_eq : r k = fun s ↦ b₀ s * (∫ x in (0 : ℝ)..1,
          drMode 1 zero_lt_one (erratum3Subseq k) x) +
        b₁ s * (∫ x in (0 : ℝ)..1, x * drMode 1 zero_lt_one (erratum3Subseq k) x) +
        b₂ s * (∫ x in (0 : ℝ)..1, x ^ 2 * drMode 1 zero_lt_one (erratum3Subseq k) x) :=
      funext fun s ↦ by
        have hi0 : IntervalIntegrable (fun x ↦ b₀ s * drMode 1 zero_lt_one (erratum3Subseq k) x)
            volume 0 1 := (continuous_const.mul hc).intervalIntegrable 0 1
        have hi1 : IntervalIntegrable
            (fun x ↦ b₁ s * (x * drMode 1 zero_lt_one (erratum3Subseq k) x)) volume 0 1 :=
          (continuous_const.mul (continuous_id'.mul hc)).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable
            (fun x ↦ b₂ s * (x ^ 2 * drMode 1 zero_lt_one (erratum3Subseq k) x)) volume 0 1 :=
          (continuous_const.mul ((continuous_id'.pow 2).mul hc)).intervalIntegrable 0 1
        dsimp only [r]; simp_rw [add_mul, mul_assoc]
        rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    rw [hr_eq]; exact ((hb₀.mul continuousOn_const).add (hb₁.mul continuousOn_const)).add
      (hb₂.mul continuousOn_const)
  have hmode (k : ℕ) : let μ := drEigVal 1 zero_lt_one (erratum3Subseq k)
      μ * y k 1 = μ * ∫ s in (0 : ℝ)..1, Real.exp (-μ * (1 - s)) *
        (2 / Real.sqrt (k + 1 : ℝ) * tentBump k s + r k s) := by
    intro μ
    have hdy : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun τ ↦ Real.exp (μ * τ) * y k τ)
        (Real.exp (μ * s) * (2 / Real.sqrt (k + 1 : ℝ) * tentBump k s + r k s)) s := fun s hs ↦ by
      obtain ⟨hs_dom, hds⟩ := hderiv s ⟨hs.1, hs.2.le⟩
      have hys : HasDerivAt (fun τ ↦ y k τ) (L k (opAL2 erratum3Params ⟨Φ s, hs_dom⟩ +
          toStateSpaceL2 (fun i x ↦ erratum3Forcing x s + quadTerm i x s))) s :=
        (L k).hasFDerivAt.comp_hasDerivAt s (hds.hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      have hfc_s : ContinuousOn (fun x ↦ erratum3Forcing x s) (Icc 0 1) :=
        (erratum3Forcing_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hL_op : L k (opAL2 erratum3Params ⟨Φ s, hs_dom⟩) = -μ * y k s := by
        change ⟪e k, opAL2 erratum3Params ⟨Φ s, hs_dom⟩ 0 +
          opAL2 erratum3Params ⟨Φ s, hs_dom⟩ 1⟫_ℝ = -μ * ⟪e k, Φ s 0 + Φ s 1⟫_ℝ
        conv_lhs => rw [real_inner_comm]
        rw [opAL2_inner_drMode]; conv_rhs => rw [real_inner_comm]
      have hL_f : L k (toStateSpaceL2 (fun i x ↦ erratum3Forcing x s + quadTerm i x s)) =
          2 / Real.sqrt (k + 1 : ℝ) * tentBump k s + r k s := by
        have hs_icc := Ioo_subset_Icc_self hs
        have hsum_L2 : toScalarL2 (fun x ↦ erratum3Forcing x s + quadTerm 0 x s) +
            toScalarL2 (fun x ↦ erratum3Forcing x s + quadTerm 1 x s) =
            (2 : ℝ) • toScalarL2 (fun x ↦ erratum3Forcing x s) +
              toScalarL2 (fun x ↦ b₀ s + b₁ s * x + b₂ s * x ^ 2) := Lp.ext <| by
          filter_upwards [Lp.coeFn_add (toScalarL2 _) (toScalarL2 _),
            Lp.coeFn_add ((2 : ℝ) • toScalarL2 _) (toScalarL2 _),
            Lp.coeFn_smul (2 : ℝ) (toScalarL2 _),
            toScalarL2_ae_eq (hfc_s.fun_add (hq_cont 0 s hs_icc)),
            toScalarL2_ae_eq (hfc_s.fun_add (hq_cont 1 s hs_icc)),
            toScalarL2_ae_eq hfc_s, toScalarL2_ae_eq (by fun_prop : ContinuousOn
              (fun x ↦ b₀ s + b₁ s * x + b₂ s * x ^ 2) (Icc 0 1)),
            ae_restrict_mem measurableSet_Ioo] with x ha hb hc h0 h1 hf hp hx
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb hc
          rw [ha, hb, hc, h0, h1, hf, hp]; linarith [hsum_q x (Ioo_subset_Icc_self hx) s hs_icc]
        change ⟪e k, (toStateSpaceL2 _) 0 + (toStateSpaceL2 _) 1⟫_ℝ = _
        simp only [toStateSpaceL2_apply]
        conv_lhs => rw [real_inner_comm]
        rw [hsum_L2, inner_add_left, inner_smul_left, conj_trivial,
          inner_erratum3Forcing_drMode1, ← integral_mul_eq_scalarL2_inner_wpe (toScalarL2_ae_eq
            (by fun_prop : ContinuousOn (fun x ↦ b₀ s + b₁ s * x + b₂ s * x ^ 2)
              (Icc 0 1))).symm
            (toScalarL2_ae_eq (continuous_drMode 1 zero_lt_one _).continuousOn).symm]
        dsimp only [r]; ring
      refine ((((hasDerivAt_id' s).const_mul μ).exp).mul hys).congr_deriv ?_
      rw [map_add, hL_op, hL_f]; ring
    have hint_f : IntervalIntegrable (fun s ↦ Real.exp (μ * s) *
        (2 / Real.sqrt (k + 1 : ℝ) * tentBump k s + r k s)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((continuous_const.mul (continuous_tentBump k)).continuousOn).add
          (hr_cont k))).integrableOn_compact isCompact_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((L k).continuous.comp_continuousOn hΦ_cont)) hdy hint_f
    change ∫ s in (0 : ℝ)..1, Real.exp (μ * s) *
        (2 / Real.sqrt (k + 1 : ℝ) * tentBump k s + r k s) =
      Real.exp (μ * 1) * y k 1 - Real.exp (μ * 0) * y k 0 at hftc
    have hy0 : y k 0 = 0 := by dsimp only [y]; rw [hΦ0, map_zero]
    rw [mul_one, hy0, mul_zero, sub_zero] at hftc
    have hexp_c : Real.exp (-μ) * Real.exp μ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc μ * y k 1 = μ * (Real.exp (-μ) * (Real.exp μ * y k 1)) := by
          rw [← mul_assoc (Real.exp (-μ)), hexp_c, one_mul]
      _ = _ := by
          rw [← hftc, ← intervalIntegral.integral_const_mul]
          exact congrArg (μ * ·) (intervalIntegral.integral_congr fun s _ ↦ by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf)
  have hgoal_bound (K : ℕ) : Real.exp (-10) * (∑ k ∈ Finset.range K, 1 / (k + 1 : ℝ)) ≤
      2 * ‖z‖ ^ 2 + 4 * (9 * M) ^ 2 := by
    have hsum_terms : (∑ k ∈ Finset.range K, (drEigVal 1 zero_lt_one (erratum3Subseq k) *
        y k 1) ^ 2) ≤ ‖z‖ ^ 2 := (Finset.sum_congr rfl fun k _ ↦ by
      have hz : ⟪e k, z⟫_ℝ = -drEigVal 1 zero_lt_one (erratum3Subseq k) * y k 1 := by
        rw [real_inner_comm, opAL2_inner_drMode, real_inner_comm]; rfl
      rw [hz, Real.norm_eq_abs, sq_abs, neg_mul, neg_sq]).le.trans
        (orthonormal_erratum3Modes1.sum_inner_products_le (s := Finset.range K) z)
    have hterm_ge (k : ℕ) : Real.exp (-10) * (1 / (k + 1 : ℝ)) ≤
        2 * (drEigVal 1 zero_lt_one (erratum3Subseq k) * y k 1) ^ 2 + 2 * (9 * M / 2 ^ k) ^ 2 := by
      let μ := drEigVal 1 zero_lt_one (erratum3Subseq k)
      let A := μ * ∫ s in (0 : ℝ)..1, Real.exp (-μ * (1 - s)) *
        (2 / Real.sqrt (k + 1 : ℝ) * tentBump k s)
      let B := μ * ∫ s in (0 : ℝ)..1, Real.exp (-μ * (1 - s)) * r k s
      have hμ : 0 < μ := by dsimp only [μ]; linarith [four_lt_drEigVal k]
      have hint_a : IntervalIntegrable (fun s ↦ Real.exp (-μ * (1 - s)) *
          (2 / Real.sqrt (k + 1 : ℝ) * tentBump k s)) volume 0 1 := ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (continuous_const.mul (continuous_tentBump k))).intervalIntegrable 0 1
      have hint_b : IntervalIntegrable (fun s ↦ Real.exp (-μ * (1 - s)) * r k s) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
          continuous_id))).continuousOn.mul (hr_cont k)).integrableOn_compact isCompact_Icc
      have hy_split : μ * y k 1 = A + B := by
        rw [hmode k]; dsimp only [A, B]; rw [← mul_add, ← intervalIntegral.integral_add hint_a
          hint_b]; exact congrArg (μ * ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
      have hA_low : Real.exp (-5) / Real.sqrt (k + 1 : ℝ) ≤ A := by
        have hg := mul_le_mul_of_nonneg_left (integral_exp_mul_tentBump_ge k hμ.le (by linarith))
          (div_nonneg zero_le_two (Real.sqrt_nonneg (k + 1 : ℝ)))
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr
          (g := fun s ↦ Real.exp (-μ * (1 - s)) * (2 / Real.sqrt (k + 1 : ℝ) * tentBump k s))
          fun _ _ ↦ by ring] at hg
        have h2 := mul_le_mul_of_nonneg_left hg hμ.le
        rwa [show μ * (2 / Real.sqrt (k + 1 : ℝ) * (Real.exp (-5) / (2 * μ))) =
          Real.exp (-5) / Real.sqrt (k + 1 : ℝ) by field_simp [hμ.ne']] at h2
      have hB_up : |B| ≤ 9 * M / 2 ^ k := by
        have hM0 : 0 ≤ M := (norm_nonneg (b₀ 0)).trans
          (le_trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩) (le_max_left _ _))
        have hr_bd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |r k s| ≤ 9 * M / 2 ^ k :=
          (abs_integral_quad_mul_drMode1_le (erratum3Subseq k) (b₀ s) (b₁ s) (b₂ s) M
            (le_trans (hM₀ s hs) (le_max_left _ _)) (le_trans (hM₁ s hs) (le_trans
            (le_max_left _ _) (le_max_right _ _))) (le_trans (hM₂ s hs) (le_trans
            (le_max_right _ _) (le_max_right _ _)))).trans ((div_le_div_of_nonneg_left
            (by positivity) (by positivity) (two_mul_two_pow_lt_drFreq k).le).trans
            (by ring_nf; rfl))
        have he_int : IntervalIntegrable (fun s ↦ Real.exp (-μ * (1 - s))) volume 0 1 :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 1
        have hint_exp : (∫ s in (0 : ℝ)..1, Real.exp (-μ * (1 - s))) =
            (1 - Real.exp (-μ)) / μ := by
          simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun τ ↦ Real.exp (-μ * (1 - τ)) / μ) (fun s _ ↦
              ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).const_mul
                (-μ)).exp.div_const μ).congr_deriv (by simp [mul_div_cancel_right₀ _ hμ.ne']))
            he_int
        have hint_abs : |∫ s in (0 : ℝ)..1, Real.exp (-μ * (1 - s)) * r k s| ≤
            (9 * M / 2 ^ k) * ((1 - Real.exp (-μ)) / μ) := by
          refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
          rw [← hint_exp, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on zero_le_one hint_b.abs (he_int.const_mul _)
            fun s hs ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
              exact mul_le_mul_of_nonneg_right (hr_bd s hs) (Real.exp_pos _).le
        dsimp only [B]; rw [abs_mul, abs_of_pos hμ]
        exact (mul_le_mul_of_nonneg_left hint_abs hμ.le).trans (by
          rw [← mul_assoc, mul_comm μ _, mul_assoc, mul_div_cancel₀ _ hμ.ne']
          exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-μ)]))
      have hA_sq : Real.exp (-10) * (1 / (k + 1 : ℝ)) ≤ A ^ 2 := by
        rw [show Real.exp (-10) * (1 / (k + 1 : ℝ)) = (Real.exp (-5) / Real.sqrt (k + 1 : ℝ)) ^ 2
          from by rw [div_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]; ring_nf]
        exact pow_le_pow_left₀ (by positivity) hA_low 2
      have hB_sq : B ^ 2 ≤ (9 * M / 2 ^ k) ^ 2 := by
        rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg _) hB_up 2
      rw [hy_split]; nlinarith [sq_nonneg (A + 2 * B)]
    have hind : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k) ≤ 4 / 3 - (4 / 3) * (1 / 4 : ℝ) ^ N :=
      Nat.rec (by norm_num) fun N ih ↦ by rw [Finset.sum_range_succ, pow_succ]; linarith
    have hgeom : (∑ k ∈ Finset.range K, (9 * M / 2 ^ k) ^ 2) ≤ 2 * (9 * M) ^ 2 := by
      rw [show (∑ k ∈ Finset.range K, (9 * M / 2 ^ k) ^ 2) =
        (9 * M) ^ 2 * ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k from by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h4k : (1 / 4 : ℝ) ^ k = 1 / ((2 : ℝ) ^ k) ^ 2 := by
            rw [div_pow, one_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
          rw [h4k]; ring]
      nlinarith [sq_nonneg (9 * M), hind K, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) K]
    calc Real.exp (-10) * (∑ k ∈ Finset.range K, 1 / (k + 1 : ℝ))
        = ∑ k ∈ Finset.range K, Real.exp (-10) * (1 / (k + 1 : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range K,
            (2 * (drEigVal 1 zero_lt_one (erratum3Subseq k) * y k 1) ^ 2 +
              2 * (9 * M / 2 ^ k) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm_ge k
      _ ≤ 2 * ‖z‖ ^ 2 + 4 * (9 * M) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  obtain ⟨K, hK⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (Real.exp_pos (-10))).eventually_gt_atTop (2 * ‖z‖ ^ 2 + 4 * (9 * M) ^ 2) |>.exists
  exact absurd (hgoal_bound K) (not_le_of_gt hK)

/-- Counterexample refuting the literal classical $C([0, \infty); D(\mathcal{A})) \cap
C^1((0, \infty); X)$ solvability claim of Proposition 4.2 (`MAS_arxive_0515.tex:697`) under the
paper's standing assumption $f \in C(\overline{Q}_\infty)$. -/
theorem prop_4_1_continuous_forcing_counterexample :
    (¬ ∃ Φ : ℝ → StateSpaceL2 2, Φ 0 = 0 ∧ ContinuousOn Φ (Ici 0) ∧
      ∀ t : ℝ, 0 < t → ∃ ht : Φ t ∈ (opAL2 erratum3Params).domain,
        HasDerivWithinAt Φ (opAL2 erratum3Params ⟨Φ t, ht⟩ +
          toStateSpaceL2 (fun _ x ↦ erratum3Forcing x t)) (Ioi 0) t) ∧
    (¬ ∃ Φ : ℝ → StateSpaceL2 2,
      IsInhomogeneousClassicalSolution (opAL2 erratum3Params)
        (fun t ↦ toStateSpaceL2 (fun _ x ↦ erratum3Forcing x t)) 0 Φ) := by
  have hmain : ¬ ∃ Φ : ℝ → StateSpaceL2 2, Φ 0 = 0 ∧ ContinuousOn Φ (Ici 0) ∧
      ∀ t : ℝ, 0 < t → ∃ ht : Φ t ∈ (opAL2 erratum3Params).domain,
        HasDerivWithinAt Φ (opAL2 erratum3Params ⟨Φ t, ht⟩ +
          toStateSpaceL2 (fun _ x ↦ erratum3Forcing x t)) (Ioi 0) t := by
    rintro ⟨Φ, hΦ0, hΦ_cont, hderiv⟩
    exact erratum3_bessel_contradiction hΦ0 (hΦ_cont.mono Icc_subset_Ici_self) (quadTerm := 0)
      (fun _ _ _ ↦ continuousOn_const) (b₀ := 0) (b₁ := 0) (b₂ := 0) continuousOn_const
      continuousOn_const continuousOn_const (fun _ _ _ _ ↦ by simp) fun t ht ↦ by
        obtain ⟨hdom, hdt⟩ := hderiv t ht.1
        refine ⟨hdom, ((hdt.hasDerivAt (isOpen_Ioi.mem_nhds ht.1)).hasDerivWithinAt).congr_deriv ?_⟩
        simp only [Pi.zero_apply, add_zero]
  refine ⟨hmain, fun ⟨Φ, hsol⟩ ↦ hmain ⟨Φ, hsol.apply_zero, hsol.continuousOn, fun t ht ↦
    ⟨hsol.mem_domain ht.le, (hsol.hasDerivWithinAt ht.le).mono Ioi_subset_Ici_self⟩⟩⟩

private lemma hasDerivWithinAt_toScalarL2_wpe {u : ℝ → ℝ → ℝ} (hu : IsClassicalParabolicField u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ toScalarL2 (fun x ↦ u x s))
      (toScalarL2 (fun x ↦ partialT u x t)) (Icc 0 1) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, huc_bd⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
      (hu.continuousOn_partialT.mono fun p (hp : p ∈ Icc 0 1 ×ˢ Icc 0 1) ↦ ⟨hp.1, hp.2.1⟩))
    (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {s} ⟨hs_icc, hne⟩ hdist ↦ ?_⟩
  have hs_diff : ContinuousOn (fun x ↦ u x s - u x t) (Icc 0 1) :=
    (hu.continuousOn_slice hs_icc.1).fun_sub (hu.continuousOn_slice ht.1)
  have hpt_c : ContinuousOn (fun x ↦ partialT u x t) (Icc 0 1) :=
    hu.continuousOn_partialT.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht.1⟩
  have hslope_eq : slope (fun r ↦ toScalarL2 (fun x ↦ u x r)) t s -
      toScalarL2 (fun x ↦ partialT u x t) =
      toScalarL2 (fun x ↦ (s - t)⁻¹ * (u x s - u x t) - partialT u x t) := by
    rw [slope_def_module, ← toScalarL2_sub (hu.continuousOn_slice hs_icc.1)
      (hu.continuousOn_slice ht.1), ← toScalarL2_smul _ hs_diff,
      ← toScalarL2_sub (hs_diff.const_mul (s - t)⁻¹) hpt_c]
  have hstep {x a b : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hab : a < b) (ha : a ∈ Icc (0 : ℝ) 1)
      (hb : b ∈ Icc (0 : ℝ) 1) (hd : ∀ r ∈ Ioo a b, |r - t| < δ) :
      |(b - a)⁻¹ * (u x b - u x a) - partialT u x t| ≤ ε / 2 := by
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ u x r) (partialT u x) hab
      (hu.differentiable_t x hx |>.continuousOn.mono fun _ hr ↦ ha.1.trans hr.1)
      fun r hr ↦ by
        have hnhds : Ici (0 : ℝ) ∈ 𝓝 r := Ici_mem_nhds (ha.1.trans_lt hr.1)
        rw [partialT_def]
        exact (hu.differentiable_t x hx r (ha.1.trans hr.1.le)).hasDerivWithinAt.hasDerivAt
          hnhds
    rw [← div_eq_inv_mul, ← hξeq]
    refine (huc_bd (x, ξ) ⟨hx, ha.1.trans hξ.1.le, hξ.2.le.trans hb.2⟩ (x, t) ⟨hx, ht⟩ ?_).le
    rw [Prod.dist_eq, max_eq_right (by rw [dist_self]; exact dist_nonneg)]
    exact Real.dist_eq ξ t ▸ hd ξ hξ
  have hmem := memLp_of_continuousOn_Icc ((hs_diff.const_mul (s - t)⁻¹).fun_sub hpt_c)
  have hle := Lp.norm_le_of_ae_bound (half_pos hε).le (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hmem.coeFn_toLp] with x hm hcoe
    rw [Real.norm_eq_abs, hcoe]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [show (s - t)⁻¹ * (u x s - u x t) = (t - s)⁻¹ * (u x t - u x s) by
        field_simp [sub_ne_zero.mpr hne]; ring]
      exact hstep (Ioo_subset_Icc_self hm) hlt hs_icc ht fun r hr ↦ abs_lt.mpr
        ⟨by linarith [abs_lt.mp hdist, hr.1], by linarith [hr.2]⟩
    · exact hstep (Ioo_subset_Icc_self hm) hlt ht hs_icc fun r hr ↦ abs_lt.mpr
        ⟨by linarith [hr.1], by linarith [abs_lt.mp hdist, hr.2]⟩)
  have hvol : measureUnivNNReal (volume.restrict (interval01 : Set ℝ)) = 1 := by
    ext; simp [measureUnivNNReal, Real.volume_Ioo]
  rw [hvol] at hle; rw [dist_eq_norm, hslope_eq, toScalarL2_of_memLp hmem]
  exact (hle.trans_eq (by simp)).trans_lt (half_lt_self hε)

theorem continuousOn_partialXX_slice_wpe {F : ℝ → ℝ → ℝ} (hF : IsClassicalParabolicField F)
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun x ↦ partialXX F x t) (Icc 0 1) :=
  hF.continuousOn_partialXX.comp (continuousOn_id.prodMk (continuousOn_const (c := t)))
    fun _ hx ↦ ⟨hx, ht⟩

theorem continuousOn_partialT_slice_wpe {F : ℝ → ℝ → ℝ} (hF : IsClassicalParabolicField F)
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun x ↦ partialT F x t) (Icc 0 1) :=
  hF.continuousOn_partialT.comp (continuousOn_id.prodMk (continuousOn_const (c := t)))
    fun _ hx ↦ ⟨hx, ht⟩

theorem contradiction_of_isLiftedTrackingSolution
    {Φ F : Fin 2 → ℝ → ℝ → ℝ} (hlift : IsLiftedTrackingSolution erratum3Params Φ F 0)
    {quadTerm : Fin 2 → ℝ → ℝ → ℝ}
    (hq_cont : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x ↦ quadTerm i x t) (Icc 0 1))
    (hF : ∀ i x t, F i x t = erratum3Forcing x t + quadTerm i x t)
    {b₀ b₁ b₂ : ℝ → ℝ} (hb₀ : ContinuousOn b₀ (Icc 0 1)) (hb₁ : ContinuousOn b₁ (Icc 0 1))
    (hb₂ : ContinuousOn b₂ (Icc 0 1))
    (hsum_q : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      quadTerm 0 x t + quadTerm 1 x t = b₀ t + b₁ t * x + b₂ t * x ^ 2) : False := by
  let ΦL2 : ℝ → StateSpaceL2 2 := fun t ↦ toStateSpaceL2 (fun i x ↦ Φ i x t)
  have hΦ0 : ΦL2 0 = 0 := PiLp.ext fun i ↦ Lp.ext <| by
    filter_upwards [toScalarL2_ae_eq ((hlift.regularity i).continuousOn_slice le_rfl),
      Lp.coeFn_zero ℝ 2 (volume.restrict (interval01 : Set ℝ)), ae_restrict_mem measurableSet_Ioo]
      with x h1 h2 hx
    rw [toStateSpaceL2_apply, PiLp.zero_apply, h1, h2, hlift.ic i x (Ioo_subset_Icc_self hx)]; rfl
  have hΦ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ΦL2
      (toStateSpaceL2 (fun i x ↦ partialT (Φ i) x t)) (Icc 0 1) t := fun t ht ↦
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦
      ScalarL2)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.2 fun i ↦ hasDerivWithinAt_toScalarL2_wpe (hlift.regularity i) ht)
      ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ PiLp.ext fun i ↦ by rw [toStateSpaceL2_apply]; rfl)
      (PiLp.ext fun i ↦ by rw [toStateSpaceL2_apply]; rfl)).congr_deriv
      (PiLp.ext fun i ↦ by rw [toStateSpaceL2_apply]; rfl)
  refine erratum3_bessel_contradiction hΦ0 (fun t ht ↦ (hΦ_d t ht).continuousWithinAt)
    hq_cont hb₀ hb₁ hb₂ hsum_q fun t ht ↦ ?_
  have hdom : InOperatorDomain erratum3Params (fun i x ↦ Φ i x t) :=
    ⟨fun i ↦ (hlift.regularity i).differentiable_x t ht.1.le,
     fun i ↦ ((hlift.regularity i).differentiable_xx t ht.1.le).congr fun _ _ ↦
       (partialX_def _ _ _).symm,
     fun i ↦ by
       simpa only [partialXX_def, partialX_def] using
         continuousOn_partialXX_slice_wpe (hlift.regularity i) ht.1.le,
     fun i ↦ hlift.bc_left i t ht.1,
     fun i ↦ by simpa only [partialX_def] using hlift.bc_right i t ht.1⟩
  refine ⟨hdom.mem_opAL2_domain erratum3Params, ?_⟩
  have heq_rhs : opAL2 erratum3Params ⟨ΦL2 t, hdom.mem_opAL2_domain erratum3Params⟩ +
      toStateSpaceL2 (fun i x ↦ erratum3Forcing x t + quadTerm i x t) =
      toStateSpaceL2 (fun i x ↦ partialT (Φ i) x t) := by
    rw [hdom.opAL2_apply_eq erratum3Params]; refine PiLp.ext fun i ↦ Lp.ext ?_
    have hA_c : ContinuousOn
        (fun x ↦ erratum3Params.α * partialXX (Φ i) x t - erratum3Params.lam * Φ i x t)
        (Icc 0 1) :=
      ((continuousOn_partialXX_slice_wpe (hlift.regularity i) ht.1.le).const_mul _).fun_sub
        (((hlift.regularity i).continuousOn_slice ht.1.le).const_mul _)
    have hpxx {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
        deriv (deriv (fun y ↦ Φ i y t)) x = partialXX (Φ i) x t := by
      have hev : deriv (fun y ↦ Φ i y t) =ᶠ[𝓝 x] fun y ↦ partialX (Φ i) y t := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        rw [partialX_def]; exact (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).symm
      rw [partialXX_def, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), ← hev.deriv_eq]
    have hA_eq : toScalarL2 (operatorA erratum3Params (fun j x ↦ Φ j x t) i) =
        toScalarL2
          (fun x ↦ erratum3Params.α * partialXX (Φ i) x t - erratum3Params.lam * Φ i x t) :=
      toScalarL2_eq_of_eqOn_Ioo_right hA_c fun x hx ↦ by rw [operatorA_def, hpxx hx]
    have hg_c : ContinuousOn (fun x ↦ erratum3Forcing x t + quadTerm i x t) (Icc 0 1) :=
      (erratum3Forcing_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.fun_add
        (hq_cont i t (Ioc_subset_Icc_self ht))
    rw [PiLp.add_apply, toStateSpaceL2_apply, toStateSpaceL2_apply, toStateSpaceL2_apply, hA_eq]
    filter_upwards [Lp.coeFn_add (toScalarL2 _) (toScalarL2 _), toScalarL2_ae_eq hA_c,
      toScalarL2_ae_eq hg_c, toScalarL2_ae_eq (continuousOn_partialT_slice_wpe (hlift.regularity i)
        ht.1.le), ae_restrict_mem measurableSet_Ioo] with x hsum h1 h2 h3 hx
    rw [hsum, Pi.add_apply, h1, h2, h3, ← hF i x t, ← hlift.pde i x hx t ht.1]
  rw [heq_rhs]; exact hΦ_d t (Ioc_subset_Icc_self ht)

theorem continuousOn_deriv_zero_wpe (i : Fin 2) :
    ContinuousOn (derivWithin ((0 : Fin 2 → ℝ → ℝ) i) (Ici 0)) (Ici 0) := by
  rw [show derivWithin ((0 : Fin 2 → ℝ → ℝ) i) (Ici 0) = fun _ ↦ 0 from
    funext fun _ ↦ by simp]
  exact continuousOn_const

theorem erratum3_lift_of_tracking {uTilde qHat : Fin 2 → ℝ → ℝ → ℝ}
    {uTilde₀ : Fin 2 → ℝ → ℝ} (hqHat_reg : ∀ i, IsClassicalParabolicField (qHat i))
    (hsol : IsTrackingErrorSolution erratum3Params uTilde qHat
      (fun _ ↦ erratum3Forcing) 0 0 0 uTilde₀) :
    IsLiftedTrackingSolution erratum3Params (trackingLiftedPhi erratum3Params uTilde qHat 0 0 0)
      (trackingLiftedF erratum3Params qHat (fun _ ↦ erratum3Forcing) 0 0 0)
      (trackingLiftedInit erratum3Params uTilde₀ 0 0 0 qHat) :=
  ((trackingLiftedPhi_iff_isTrackingErrorSolution erratum3Params (fun _ ↦ continuousOn_const)
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
    (fun _ ↦ (differentiable_const 0).differentiableOn)
    (fun _ ↦ (differentiable_const 0).differentiableOn)
    (fun _ ↦ (differentiable_const 0).differentiableOn)
    continuousOn_deriv_zero_wpe continuousOn_deriv_zero_wpe continuousOn_deriv_zero_wpe
    hqHat_reg).mp hsol).1

/-- Counterexample refuting the literal classical well-posedness claim of Theorem 4.1
(`MAS_arxive_0515.tex:622`) under $f \in C(\overline{Q}_\infty)$ (`:470`), both for pointwise
$C^{2,1}$ solutions and for $C(\mathbb{R}_{\ge 0}; H^2(0, 1)) \cap
C^1(\mathbb{R}_{\ge 0}; L^2(0, 1))$ solutions. -/
theorem theorem_4_1_continuous_forcing_counterexample :
    (¬ ∃ uTilde : Fin 2 → ℝ → ℝ → ℝ,
      IsTrackingErrorSolution erratum3Params uTilde 0 (fun _ ↦ erratum3Forcing) 0 0 0 0) ∧
    (¬ ∃ uTilde : Fin 2 → ℝ → SobolevH201,
      IsH2TrackingErrorSolution erratum3Params uTilde 0
        (fun _ t ↦ toScalarL2 (fun x ↦ erratum3Forcing x t)) 0 0 0 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨uTilde, hsol⟩
    have h0 := erratum3_lift_of_tracking (qHat := 0) (fun _ ↦ by
      change IsClassicalParabolicField (fun _ _ ↦ 0)
      simpa [zero_mul] using isClassicalParabolicField_exp_linear 0 0 0 0) hsol
    have hlift : IsLiftedTrackingSolution erratum3Params
        (trackingLiftedPhi erratum3Params uTilde 0 0 0 0)
        (trackingLiftedF erratum3Params 0 (fun _ ↦ erratum3Forcing) 0 0 0) 0 :=
      ⟨h0.regularity, h0.pde, h0.bc_left, h0.bc_right, fun i x hx ↦ by
        rw [h0.ic i x hx]; simp [trackingLiftedInit_def, trackingLiftH_def, trackingBoundaryQ_def]⟩
    exact contradiction_of_isLiftedTrackingSolution hlift (quadTerm := 0)
      (fun _ _ _ ↦ continuousOn_const) (fun i x t ↦ by
        rw [trackingLiftedF_def, show trackingLiftH erratum3Params 0 0 0 0 i = fun _ _ ↦ 0 from
          funext fun _ ↦ funext fun _ ↦ by simp [trackingLiftH_def, trackingBoundaryQ_def],
          partialXX_def, partialT_def]; simp_rw [partialX_def]; simp)
      (b₀ := 0) (b₁ := 0) (b₂ := 0) continuousOn_const continuousOn_const continuousOn_const
      fun _ _ _ _ ↦ by simp
  · rintro ⟨uTilde, hsol⟩
    have hcls := hsol.toIsInhomogeneousClassicalSolution (fun _ ↦ isC1OnIci_const 0)
      (fun _ ↦ isC1OnIci_const 0) (fun _ ↦ isC1OnIci_const 0) (fun _ ↦ isC1OnIci_const 0)
    have hH (i : Fin 2) (s : ℝ) : trackingLiftH2 erratum3Params 0 0 0 0 i s = 0 := by
      rw [trackingLiftH2_def, quadLiftH2_def, trackingBoundaryB2_def]
      simp_rw [trackingBoundaryQH2_def]; simp
    have htd (i : Fin 2) (t : ℝ) : timeDerivL2 (trackingLiftH2 erratum3Params 0 0 0 0 i) t = 0 := by
      rw [timeDerivL2_def, show (fun s ↦ valH2L (trackingLiftH2 erratum3Params 0 0 0 0 i s)) =
        Function.const ℝ (0 : ScalarL2) from funext fun s ↦ by rw [hH i s, map_zero]; rfl,
        derivWithin_const]
      rfl
    have hF_eq : trackingLiftedFL2 erratum3Params 0 0 0 0
        (fun _ t ↦ toScalarL2 (fun x ↦ erratum3Forcing x t)) =
        fun t ↦ toStateSpaceL2 (fun _ x ↦ erratum3Forcing x t) := funext fun t ↦ PiLp.ext fun i ↦ by
      rw [trackingLiftedFL2_def, PiLp.toLp_apply, hH i t, htd i t, map_zero, map_zero, smul_zero,
        smul_zero, sub_zero, sub_zero, add_zero, toStateSpaceL2_apply]
    have hinit_eq : (WithLp.toLp 2 fun i ↦
        valH2L ((0 : Fin 2 → SobolevH201) i - trackingLiftH2 erratum3Params 0 0 0 0 i 0)) = 0 :=
      PiLp.ext fun i ↦ by rw [PiLp.toLp_apply, hH i 0, sub_zero, Pi.zero_apply, map_zero,
        PiLp.zero_apply]
    rw [hF_eq, hinit_eq] at hcls
    exact prop_4_1_continuous_forcing_counterexample.2 ⟨_, hcls⟩

end Papers.arxiv_2605_19992
end
