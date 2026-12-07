module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2606_12833.BchSlerp
public import Papers.arxiv_2606_12833.FilteredCalculus
public import Papers.arxiv_2606_12833.QuaternionGeometry

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# Left-Trivialized Logarithmic Data, Taylor Expansion, and Local SIDER Error

Formalizes the left-trivialized logarithmic coordinate infrastructure of Sections 5--7 of Shingyu
Leung, *A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation*
(`arXiv:2606.12833`), under standard Lean axioms:
- `curveQuat`, `logData`, `logTaylorCoeff` ($\Omega_\ell(s) \in \mathrm{Im}\,\mathbb{H}$), joint
  $C^\infty$ regularity (`contDiffAt_logData`), and the left-trivialized logarithmic Taylor
  expansion (`isBigO_logData_sub_taylorSum`, Equation (5.1)).
- Local SIDER-$k$ logarithmic error `siderLocalError` in $(s, \xi, h)$ coordinates, agreement
  with `siderLogError` along $s = \theta h$, $\xi = \theta - i$ (`siderLocalError_diag`), local
  BCH representations (`eventually_siderLocalError_two_eq_sider2Bch`,
  `eventually_siderLocalError_succ_eq_bchSlerp`), nodal vanishing
  (`eventually_siderLocalError_two_nodal_zero`), and preservation of the imaginary unit $2$-sphere
  (`siderCurve_mem_imaginaryUnitSphere`).
-/

@[expose] public section

open Filter Topology
open scoped Asymptotics ContDiff Nat Quaternion

namespace Papers.arxiv_2606_12833

section LogDataTaylor

/-- Embed a spherical curve $\gamma : \mathbb{R} \to S^2$ into $\mathbb{H}_1$ via
$q(t) = (0, \gamma(t))$. -/
def curveQuat (γ : ℝ → UnitSphereTwo) (t : ℝ) : ℍ :=
  sphereToQuat (γ t)

theorem curveQuat_def (γ : ℝ → UnitSphereTwo) (t : ℝ) :
    curveQuat γ t = sphereToQuat (γ t) := rfl

@[simp]
theorem norm_curveQuat (γ : ℝ → UnitSphereTwo) (t : ℝ) : ‖curveQuat γ t‖ = 1 :=
  norm_sphereToQuat (γ t)

@[simp]
theorem re_curveQuat (γ : ℝ → UnitSphereTwo) (t : ℝ) : (curveQuat γ t).re = 0 :=
  re_sphereToQuat (γ t)

/-- Left-trivialized logarithmic increment
$\log(q(s)^{-1} q(s + t)) \in \mathrm{Im}\,\mathbb{H}$. -/
noncomputable def logData (γ : ℝ → UnitSphereTwo) (s t : ℝ) : ℍ :=
  unitLog ((curveQuat γ s)⁻¹ * curveQuat γ (s + t))

theorem logData_def (γ : ℝ → UnitSphereTwo) (s t : ℝ) :
    logData γ s t = unitLog ((curveQuat γ s)⁻¹ * curveQuat γ (s + t)) := rfl

private lemma curveQuat_ne_zero (γ : ℝ → UnitSphereTwo) (t : ℝ) : curveQuat γ t ≠ 0 := by
  intro h
  have hn := norm_curveQuat γ t
  rw [h, norm_zero] at hn
  norm_num at hn

@[simp]
theorem logData_zero (γ : ℝ → UnitSphereTwo) (s : ℝ) : logData γ s 0 = 0 := by
  simp [logData_def, add_zero, inv_mul_cancel₀ (curveQuat_ne_zero γ s)]

@[simp]
theorem re_logData (γ : ℝ → UnitSphereTwo) (s t : ℝ) : (logData γ s t).re = 0 :=
  re_unitLog _

/-- The $\ell$-th left logarithmic Taylor coefficient $\Omega_\ell(s) \in \mathrm{Im}\,\mathbb{H}$
of $q(s)^{-1} q(s + t)$ at $t = 0$ (Equation (5.1)). -/
noncomputable def logTaylorCoeff (γ : ℝ → UnitSphereTwo) (ℓ : ℕ) (s : ℝ) : ℍ :=
  iteratedDeriv ℓ (logData γ s) 0

theorem logTaylorCoeff_def (γ : ℝ → UnitSphereTwo) (ℓ : ℕ) (s : ℝ) :
    logTaylorCoeff γ ℓ s = iteratedDeriv ℓ (logData γ s) 0 := rfl

@[simp]
theorem logTaylorCoeff_zero (γ : ℝ → UnitSphereTwo) (s : ℝ) : logTaylorCoeff γ 0 s = 0 := by
  simp [logTaylorCoeff_def]

/-- Every left logarithmic Taylor coefficient $\Omega_\ell(s)$ is pure imaginary. -/
@[simp]
theorem re_logTaylorCoeff_eq_zero (γ : ℝ → UnitSphereTwo) (ℓ : ℕ) (s : ℝ) :
    (logTaylorCoeff γ ℓ s).re = 0 := by
  have hre : ∀ n : ℕ, ∀ t : ℝ, (iteratedDeriv n (logData γ s) t).re = 0 := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [iteratedDeriv_succ]
      have h0 : (fun u ↦ (iteratedDeriv n (logData γ s) u).re) = fun _ ↦ (0 : ℝ) := by
        funext u; exact ih u
      by_cases hd : DifferentiableAt ℝ (iteratedDeriv n (logData γ s)) t
      · let reCLM : ℍ →L[ℝ] ℝ :=
          { toFun := fun q : ℍ ↦ q.re
            map_add' := Quaternion.re_add
            map_smul' := fun r q ↦ by simp
            cont := Quaternion.continuous_re }
        have hcomp : HasDerivAt (fun u ↦ (iteratedDeriv n (logData γ s) u).re)
            ((deriv (iteratedDeriv n (logData γ s)) t).re) t :=
          reCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
        rw [← hcomp.deriv, h0]; simp
      · rw [deriv_zero_of_not_differentiableAt hd]; simp
  exact hre ℓ 0

/-- Joint $C^\infty$ regularity of `(s, t) ↦ logData γ s t` near `(s₀, 0)` for a smooth
curve `γ`. -/
theorem contDiffAt_logData {γ : ℝ → UnitSphereTwo} (hγ : ContDiff ℝ ∞ (curveQuat γ)) (s₀ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ logData γ p.1 p.2) (s₀, 0) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  let q : ℝ × ℝ → ℍ := fun p ↦ (curveQuat γ p.1)⁻¹ * curveQuat γ (p.1 + p.2)
  have hinv : ContDiff ℝ ∞ (fun s : ℝ ↦ (curveQuat γ s)⁻¹) := by
    let starCLM : ℍ →L[ℝ] ℍ :=
      { toFun := star
        map_add' := star_add
        map_smul' := fun r q ↦ by simp
        cont := continuous_star }
    have hstar : ContDiff ℝ ∞ (fun s : ℝ ↦ star (curveQuat γ s)) := starCLM.contDiff.comp hγ
    have heq : (fun s : ℝ ↦ (curveQuat γ s)⁻¹) = fun s : ℝ ↦ star (curveQuat γ s) := by
      funext s
      refine inv_eq_of_mul_eq_one_right ?_
      have hsq : ‖curveQuat γ s‖ ^ 2 = 1 := by rw [norm_curveQuat]; norm_num
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), Quaternion.inner_self, Quaternion.normSq_def',
        RCLike.re_to_real] at hsq
      ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, Quaternion.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.re_one,
        QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
        re_curveQuat] at hsq ⊢ <;> linarith
    rw [heq]
    exact hstar
  have hq : ContDiff ℝ ∞ q :=
    (hinv.comp contDiff_fst).mul (hγ.comp (contDiff_fst.add contDiff_snd))
  have hq0 : q (s₀, 0) = 1 := by
    simp [q, add_zero, inv_mul_cancel₀ (curveQuat_ne_zero γ s₀)]
  have hball : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), ‖q p - 1‖ < 1 :=
    (hq.continuous.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const
      (by simp [hq0])
  have hlog : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ NormedSpace.log (q p)) (s₀, 0) :=
    (((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem
      (by rw [hq0]; exact Metric.mem_eball_self zero_lt_one)).contDiffAt).comp
      (s₀, 0) hq.contDiffAt
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [hball] with p hp
  have hnorm : ‖q p‖ = 1 := by
    simp only [q, norm_mul, norm_inv, norm_curveQuat, inv_one, one_mul]
  exact unitLog_eq_log_of_norm_sub_one_lt_one hnorm hp

private lemma iteratedDeriv_comp_const_mul (f : ℝ → ℍ) (c : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun u : ℝ ↦ f (c * u)) t = c ^ k • iteratedDeriv k f (c * t)
  | 0, t => by simp
  | k + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun u : ℝ ↦ f (c * u)) =
        fun u : ℝ ↦ c ^ k • iteratedDeriv k f (c * u) from
        funext (iteratedDeriv_comp_const_mul f c k)]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv k f) (c * t)
    · have hchain : HasDerivAt (fun u : ℝ ↦ c ^ k • iteratedDeriv k f (c * u))
          (c ^ (k + 1) • deriv (iteratedDeriv k f) (c * t)) t := by
        have hmul : HasDerivAt (fun u : ℝ ↦ c * u) (c * 1) t := (hasDerivAt_id t).const_mul c
        have h1 := hd.hasDerivAt.scomp t hmul
        simp only [Function.comp_def, mul_one] at h1
        convert h1.const_smul (c ^ k) using 1
        rw [pow_succ', mul_smul, smul_comm]
      exact hchain.deriv
    · rw [deriv_zero_of_not_differentiableAt hd, smul_zero]
      by_cases hc : c = 0
      · subst hc; simp
      · have hnd : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ c ^ k • iteratedDeriv k f (c * u)) t := by
          intro hdiff
          have h1 := hdiff.const_smul ((c ^ k)⁻¹)
          have heq : ((c ^ k)⁻¹ • fun u : ℝ ↦ c ^ k • iteratedDeriv k f (c * u)) =
              fun u ↦ iteratedDeriv k f (c * u) := by
            funext u; simp [smul_smul, inv_mul_cancel₀ (pow_ne_zero k hc)]
          rw [heq] at h1
          have h1' : DifferentiableAt ℝ (fun u ↦ iteratedDeriv k f (c * u)) (c⁻¹ * (c * t)) := by
            rwa [inv_mul_cancel_left₀ hc t]
          have hlin : DifferentiableAt ℝ (fun x : ℝ ↦ c⁻¹ * x) (c * t) :=
            differentiableAt_id.const_mul c⁻¹
          have h2 := h1'.comp (c * t) hlin
          have heq2 : ((fun u : ℝ ↦ iteratedDeriv k f (c * u)) ∘ fun x : ℝ ↦ c⁻¹ * x) =
              iteratedDeriv k f := by
            funext x; simp [← mul_assoc, mul_inv_cancel₀ hc]
          rw [heq2] at h2
          exact hd h2
        exact deriv_zero_of_not_differentiableAt hnd

/-- Scaling of iterated derivatives of `t ↦ logData γ s (c * t)` at `t = 0`. -/
theorem iteratedDeriv_logData_mul (γ : ℝ → UnitSphereTwo) (s c : ℝ) (ℓ : ℕ) :
    iteratedDeriv ℓ (fun t : ℝ ↦ logData γ s (c * t)) 0 = c ^ ℓ • logTaylorCoeff γ ℓ s := by
  simpa [logTaylorCoeff_def] using iteratedDeriv_comp_const_mul (logData γ s) c ℓ 0

/-- Left-trivialized logarithmic Taylor expansion (Equation (5.1)):
for any truncation order $M \in \mathbb{N}$ and shift $c = m - \xi$,
$\log(q(s)^{-1} q(s + c h)) = \sum_{\ell=1}^M \frac{c^\ell h^\ell}{\ell!} \Omega_\ell(s) +
O(|h|^{M+1})$. -/
theorem isBigO_logData_sub_taylorSum {γ : ℝ → UnitSphereTwo} (hγ : ContDiff ℝ ∞ (curveQuat γ))
    (s c : ℝ) (M : ℕ) :
    (fun h : ℝ ↦ logData γ s (c * h) -
        ∑ ℓ ∈ Finset.range (M + 1), (((ℓ.factorial : ℝ)⁻¹ * c ^ ℓ) * h ^ ℓ) • logTaylorCoeff γ ℓ s)
      =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (M + 1) := by
  let g : ℝ → ℍ := fun h ↦ logData γ s (c * h)
  have hle : ((M + 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hg_cd : ContDiffAt ℝ ((M + 1 : ℕ) : ℕ∞ω) g 0 := by
    have hf : ContDiffAt ℝ ((M + 1 : ℕ) : ℕ∞ω) (fun h : ℝ ↦ (s, c * h)) 0 :=
      (contDiff_const.prodMk (contDiff_const.mul contDiff_id) :
        ContDiff ℝ ∞ (fun h : ℝ ↦ (s, c * h))).contDiffAt.of_le hle
    have h0 : (fun h : ℝ ↦ (s, c * h)) 0 = (s, 0) := by simp
    have hlog_s : ContDiffAt ℝ ((M + 1 : ℕ) : ℕ∞ω) (fun p : ℝ × ℝ ↦ logData γ p.1 p.2)
        ((fun h : ℝ ↦ (s, c * h)) 0) := by
      rw [h0]
      exact (contDiffAt_logData hγ s).of_le hle
    exact ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ logData γ p.1 p.2)
      (f := fun h : ℝ ↦ (s, c * h)) (0 : ℝ) hlog_s hf
  obtain ⟨U, hU_nhds, hg_on⟩ := hg_cd.contDiffOn (n := ((M + 1 : ℕ) : ℕ∞ω)) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hIoo_sub : Set.Ioo (-r) r ⊆ U := fun x hx ↦
    hball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hx)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have htay := taylor_isLittleO (convex_Ioo (-r) r) h0_mem (hg_on.mono hIoo_sub)
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)] at htay
  have hsum_eq : ∀ h : ℝ, taylorWithinEval g (M + 1) (Set.Ioo (-r) r) 0 h =
      (∑ ℓ ∈ Finset.range (M + 1),
        (((ℓ.factorial : ℝ)⁻¹ * c ^ ℓ) * h ^ ℓ) • logTaylorCoeff γ ℓ s) +
      ((((M + 1).factorial : ℝ)⁻¹ * c ^ (M + 1)) * h ^ (M + 1)) •
        logTaylorCoeff γ (M + 1) s := by
    intro h
    rw [taylor_within_apply, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [sub_zero, iteratedDerivWithin_of_isOpen isOpen_Ioo h0_mem,
        iteratedDeriv_logData_mul γ s c ℓ, smul_smul]
      congr 1; ring
    · rw [sub_zero, iteratedDerivWithin_of_isOpen isOpen_Ioo h0_mem,
        iteratedDeriv_logData_mul γ s c (M + 1), smul_smul]
      congr 1; ring
  have hbig1 : (fun h : ℝ ↦ g h -
      ((∑ ℓ ∈ Finset.range (M + 1),
        (((ℓ.factorial : ℝ)⁻¹ * c ^ ℓ) * h ^ ℓ) • logTaylorCoeff γ ℓ s) +
      ((((M + 1).factorial : ℝ)⁻¹ * c ^ (M + 1)) * h ^ (M + 1)) •
        logTaylorCoeff γ (M + 1) s)) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (M + 1) := by
    have hb := htay.isBigO
    simp only [hsum_eq, sub_zero] at hb
    refine hb.trans (Asymptotics.isBigO_of_le (𝓝 (0 : ℝ)) fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (pow_nonneg (abs_nonneg h) _)]
  have hbig2 : (fun h : ℝ ↦
      ((((M + 1).factorial : ℝ)⁻¹ * c ^ (M + 1)) * h ^ (M + 1)) •
        logTaylorCoeff γ (M + 1) s) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (M + 1) := by
    refine Asymptotics.IsBigO.of_bound
      (|((M + 1).factorial : ℝ)⁻¹ * c ^ (M + 1)| * ‖logTaylorCoeff γ (M + 1) s‖) ?_
    filter_upwards with h
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
      Real.norm_of_nonneg (pow_nonneg (abs_nonneg h) _)]
    ring_nf; exact le_rfl
  have hsum_big := hbig1.add hbig2
  convert hsum_big using 2 with h
  abel

end LogDataTaylor

section SiderLocalErrorSection

private lemma re_slerp_eq_zero_of_re_eq_zero {q₁ q₂ : ℍ}
    (h₁ : q₁.re = 0) (h₂ : q₂.re = 0) (lam : ℝ) :
    (slerp q₁ q₂ lam).re = 0 := by
  by_cases h10 : q₁ = 0
  · simp [slerp_def, h10]
  · set r := q₁⁻¹ * q₂
    have hXre : (lam • unitLog r).re = 0 := by simp
    rw [slerp_def, Quaternion.exp_of_re_eq_zero _ hXre, mul_add, Quaternion.re_add,
      ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, h₁, smul_zero,
      zero_add]
    have hre_q1X : (q₁ * unitLog r).re = 0 := by
      rw [unitLog_def]
      split_ifs
      · simp
      · rw [mul_smul_comm, Quaternion.re_smul]
        have hr_im : r.im = r - (r.re : ℍ) := (Quaternion.sub_re_self r).symm
        have hre_im : (q₁ * r.im).re = 0 := by
          rw [hr_im, mul_sub, Quaternion.re_sub, show q₁ * r = q₂ from mul_inv_cancel_left₀ h10 q₂,
            h₂, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, h₁,
            smul_zero, sub_zero]
        rw [hre_im, smul_zero]
    rw [mul_smul_comm, Quaternion.re_smul, mul_smul_comm, Quaternion.re_smul, hre_q1X, smul_zero,
      smul_zero]

private lemma re_sider2_eq_zero_of_re_eq_zero {q₀ q₁ q₂ : ℍ}
    (h₀ : q₀.re = 0) (h₁ : q₁.re = 0) (h₂ : q₂.re = 0) (ξ : ℝ) :
    (sider2 q₀ q₁ q₂ ξ).re = 0 := by
  rw [sider2_def]
  exact re_slerp_eq_zero_of_re_eq_zero
    (re_slerp_eq_zero_of_re_eq_zero h₀ (re_slerp_eq_zero_of_re_eq_zero h₂ h₁ 2) (ξ / 2))
    (re_slerp_eq_zero_of_re_eq_zero (re_slerp_eq_zero_of_re_eq_zero h₀ h₁ 2) h₂ (ξ / 2))
    (ξ / 2)

private lemma re_sider_eq_zero :
    ∀ (k : ℕ) {Q : ℤ → ℍ}, (∀ j : ℤ, (Q j).re = 0) → ∀ (i : ℤ) (θ : ℝ), (sider k Q i θ).re = 0
  | 0, _, hQ, i, _ => hQ i
  | 1, _, hQ, i, θ => re_slerp_eq_zero_of_re_eq_zero (hQ i) (hQ (i + 1)) (θ - i)
  | 2, _, hQ, i, θ => re_sider2_eq_zero_of_re_eq_zero (hQ i) (hQ (i + 1)) (hQ (i + 2)) (θ - i)
  | k + 3, _, hQ, i, θ =>
    re_slerp_eq_zero_of_re_eq_zero (re_sider_eq_zero (k + 2) hQ i θ)
      (re_sider_eq_zero (k + 2) hQ (i + 1) θ) ((θ - i) / (k + 3))

/-- Unconditional preservation of the imaginary unit $2$-sphere $\mathbb{S} \subseteq
\mathbb{H}_1$ by SIDER-$k$ on spherical data. -/
theorem siderCurve_mem_imaginaryUnitSphere (γ : ℝ → UnitSphereTwo) (k : ℕ) (i : ℤ) (θ h : ℝ) :
    siderCurve γ k i θ h ∈ Quaternion.imaginaryUnitSphere :=
  ⟨re_sider_eq_zero k (fun j ↦ re_curveQuat γ ((j : ℝ) * h)) i θ, norm_siderCurve γ k i θ h⟩

/-- Local left-trivialized logarithmic error of SIDER-$k$ in $(s, \xi, h)$ coordinates:
$E_{\mathrm{loc}}(\gamma, k, s, \xi, h) =
\mathrm{unitLog}(q(s)^{-1} P_0^{[k]}(s + (\cdot - \xi)h; \xi))$. -/
noncomputable def siderLocalError (γ : ℝ → UnitSphereTwo) (k : ℕ) (s ξ h : ℝ) : ℍ :=
  unitLog ((curveQuat γ s)⁻¹ * sider k (fun m : ℤ ↦ curveQuat γ (s + (m - ξ) * h)) 0 ξ)

theorem siderLocalError_def (γ : ℝ → UnitSphereTwo) (k : ℕ) (s ξ h : ℝ) :
    siderLocalError γ k s ξ h =
      unitLog ((curveQuat γ s)⁻¹ * sider k (fun m : ℤ ↦ curveQuat γ (s + (m - ξ) * h)) 0 ξ) := rfl

private lemma sider_shift_index :
    ∀ (k : ℕ) (_Q : ℤ → ℍ) (i : ℤ) (θ : ℝ),
      sider k (fun m : ℤ ↦ _Q (i + m)) 0 (θ - i) = sider k _Q i θ
  | 0, _, _, _ => by simp [sider]
  | 1, _, _, _ => by simp [sider]
  | 2, _, _, _ => by simp [sider]
  | k + 3, Q, i, θ => by
    have hk : 2 ≤ k + 2 := by omega
    rw [sider_succ_of_ge_two hk (fun m : ℤ ↦ Q (i + m)) 0 (θ - i),
      sider_succ_of_ge_two hk Q i θ, Int.cast_zero, sub_zero,
      sider_shift_index (k + 2) Q i θ,
      ← sider_shift_index (k + 2) (fun m : ℤ ↦ Q (i + m)) (0 + 1) (θ - i),
      show (fun m : ℤ ↦ Q (i + (0 + 1 + m))) = fun m : ℤ ↦ Q ((i + 1) + m) by
        funext m; congr 1; ring,
      show θ - i - (0 + 1 : ℤ) = θ - ((i + 1 : ℤ) : ℝ) by push_cast; ring,
      sider_shift_index (k + 2) Q (i + 1) θ]

/-- Along the diagonal $s = \theta h$, $\xi = \theta - i$, `siderLocalError` agrees identically with
`siderLogError`. -/
theorem siderLocalError_diag (γ : ℝ → UnitSphereTwo) (k : ℕ) (i : ℤ) (θ h : ℝ) :
    siderLocalError γ k (θ * h) (θ - (i : ℝ)) h = siderLogError γ k i θ h := by
  rw [siderLocalError_def, siderLogError_def, siderCurve_def]
  congr 2
  have hseq : (fun m : ℤ ↦ curveQuat γ (θ * h + ((m : ℝ) - (θ - (i : ℝ))) * h)) =
      fun m : ℤ ↦ curveQuat γ (((i + m : ℤ) : ℝ) * h) := by
    funext m; congr 1; push_cast; ring
  rw [hseq, sider_shift_index k (fun j : ℤ ↦ curveQuat γ ((j : ℝ) * h)) i θ]
  rfl

/-- The 5-SLERP BCH composition representing SIDER-2 in left-trivialized logarithmic coordinates. -/
noncomputable def sider2Bch (ξ : ℝ) (X₀ X₁ X₂ : ℍ) : ℍ :=
  bchSlerp (ξ / 2)
    (bchSlerp (ξ / 2) X₀ (bchSlerp 2 X₂ X₁))
    (bchSlerp (ξ / 2) (bchSlerp 2 X₀ X₁) X₂)

theorem sider2Bch_def (ξ : ℝ) (X₀ X₁ X₂ : ℍ) :
    sider2Bch ξ X₀ X₁ X₂ =
      bchSlerp (ξ / 2)
        (bchSlerp (ξ / 2) X₀ (bchSlerp 2 X₂ X₁))
        (bchSlerp (ξ / 2) (bchSlerp 2 X₀ X₁) X₂) := rfl

/-- The affine (Euclidean quadratic interpolation) part of SIDER-2 in logarithmic coordinates. -/
noncomputable def affSider2 (X₀ X₁ X₂ : ℍ) (ξ : ℝ) : ℍ :=
  (1 - ξ / 2) • ((1 - ξ / 2) • X₀ + (ξ / 2) • ((1 - (2 : ℝ)) • X₂ + (2 : ℝ) • X₁)) +
    (ξ / 2) • ((1 - ξ / 2) • ((1 - (2 : ℝ)) • X₀ + (2 : ℝ) • X₁) + (ξ / 2) • X₂)

/-- Exact Lagrange quadratic interpolation formula for `affSider2`. -/
theorem affSider2_eq_lagrange (X₀ X₁ X₂ : ℍ) (ξ : ℝ) :
    affSider2 X₀ X₁ X₂ ξ =
      ((ξ - 1) * (ξ - 2) / 2) • X₀ + (-ξ * (ξ - 2)) • X₁ + (ξ * (ξ - 1) / 2) • X₂ := by
  dsimp only [affSider2]
  module

/-- Action of `affSider2` on the cubic Taylor polynomial of the logarithmic data: the linear and
quadratic terms cancel identically and the cubic remainder equals $-\frac{h^3}{6} \Pi_2(\xi)
\Omega_3$. -/
theorem affSider2_taylor3 (Ω₁ Ω₂ Ω₃ : ℍ) (ξ h : ℝ) :
    affSider2
      (((0 - ξ) * h) • Ω₁ + ((1 / 2 : ℝ) * ((0 - ξ) * h) ^ 2) • Ω₂ +
        ((1 / 6 : ℝ) * ((0 - ξ) * h) ^ 3) • Ω₃)
      (((1 - ξ) * h) • Ω₁ + ((1 / 2 : ℝ) * ((1 - ξ) * h) ^ 2) • Ω₂ +
        ((1 / 6 : ℝ) * ((1 - ξ) * h) ^ 3) • Ω₃)
      (((2 - ξ) * h) • Ω₁ + ((1 / 2 : ℝ) * ((2 - ξ) * h) ^ 2) • Ω₂ +
        ((1 / 6 : ℝ) * ((2 - ξ) * h) ^ 3) • Ω₃) ξ =
      (-(h ^ 3 / 6) * nodalVal 2 ξ) • Ω₃ := by
  rw [affSider2_eq_lagrange, show nodalVal 2 ξ = ξ * (ξ - 1) * (ξ - 2) by
    simp [nodalVal_def, Finset.prod_range_succ]]
  module

/-- Collinear exactness of `sider2Bch`: when the three logarithmic inputs are scalar multiples
$X_m = ((m - \xi) h) V$ of a single Lie algebra element $V \in \mathbb{H}$ with $|h|$ small,
all five SLERPs reduce exactly to `affSider2`. -/
theorem sider2Bch_smul_eq_affSider2 (ξ : ℝ) (V : ℍ) :
    ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
      sider2Bch ξ (((0 - ξ) * h) • V) (((1 - ξ) * h) • V) (((2 - ξ) * h) • V) =
        affSider2 (((0 - ξ) * h) • V) (((1 - ξ) * h) • V) (((2 - ξ) * h) • V) ξ := by
  let M : ℝ := (|ξ| + 3) * ‖V‖ + 1
  have hM : 0 < M := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnhds : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |h| < Real.log 2 / (4 * M) :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const
      (by simpa using div_pos hlog2 (by positivity : 0 < 4 * M))
  filter_upwards [hnhds] with h hh
  have hbound : ∀ c : ℝ, |c| ≤ 4 * (|ξ| + 3) → ‖(c * h) • V‖ < Real.log 2 := by
    intro c hc
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |c| * |h| * ‖V‖ ≤ (4 * (|ξ| + 3)) * |h| * ‖V‖ := by gcongr
      _ = 4 * ((|ξ| + 3) * ‖V‖) * |h| := by ring
      _ ≤ 4 * M * |h| := by gcongr; linarith
      _ < 4 * M * (Real.log 2 / (4 * M)) := mul_lt_mul_of_pos_left hh (by positivity)
      _ = Real.log 2 := mul_div_cancel₀ _ (by positivity)
  have hcA1 : ‖(((1 - ξ) - (2 - ξ)) * h) • V‖ < Real.log 2 :=
    hbound _ (by
      have heq : (1 - ξ) - (2 - ξ) = -1 := by ring
      rw [heq]; norm_num; linarith [abs_nonneg ξ])
  have hcA2 : ‖(((1 - (2 : ℝ)) * ((2 - ξ) * h) + (2 : ℝ) * ((1 - ξ) * h))) • V‖ < Real.log 2 := by
    have heq : (1 - (2 : ℝ)) * ((2 - ξ) * h) + (2 : ℝ) * ((1 - ξ) * h) = (-ξ) * h := by ring
    rw [heq]; exact hbound (-ξ) (by rw [abs_neg]; linarith [abs_nonneg ξ])
  have hA : bchSlerp 2 (((2 - ξ) * h) • V) (((1 - ξ) * h) • V) =
      ((1 - (2 : ℝ)) * ((2 - ξ) * h) + (2 : ℝ) * ((1 - ξ) * h)) • V :=
    bchSlerp_smul_eq_affine (by rwa [← sub_mul]) hcA2
  have hcB1 : ‖(((1 - ξ) - (0 - ξ)) * h) • V‖ < Real.log 2 :=
    hbound _ (by
      have heq : (1 - ξ) - (0 - ξ) = 1 := by ring
      rw [heq]; norm_num; linarith [abs_nonneg ξ])
  have hcB2 : ‖(((1 - (2 : ℝ)) * ((0 - ξ) * h) + (2 : ℝ) * ((1 - ξ) * h))) • V‖ < Real.log 2 := by
    have heq : (1 - (2 : ℝ)) * ((0 - ξ) * h) + (2 : ℝ) * ((1 - ξ) * h) = (2 - ξ) * h := by ring
    rw [heq]
    exact hbound (2 - ξ) ((abs_sub 2 ξ).trans (by norm_num; linarith [abs_nonneg ξ]))
  have hB : bchSlerp 2 (((0 - ξ) * h) • V) (((1 - ξ) * h) • V) =
      ((1 - (2 : ℝ)) * ((0 - ξ) * h) + (2 : ℝ) * ((1 - ξ) * h)) • V :=
    bchSlerp_smul_eq_affine (by rwa [← sub_mul]) hcB2
  have hA_simp : ((1 - (2 : ℝ)) * ((2 - ξ) * h) + (2 : ℝ) * ((1 - ξ) * h)) • V =
      ((0 - ξ) * h) • V := by congr 1; ring
  have hB_simp : ((1 - (2 : ℝ)) * ((0 - ξ) * h) + (2 : ℝ) * ((1 - ξ) * h)) • V =
      ((2 - ξ) * h) • V := by congr 1; ring
  have hL : bchSlerp (ξ / 2) (((0 - ξ) * h) • V) (((0 - ξ) * h) • V) =
      ((1 - ξ / 2) * ((0 - ξ) * h) + (ξ / 2) * ((0 - ξ) * h)) • V :=
    bchSlerp_smul_eq_affine (by simp [hlog2]) (by
      have heq : (1 - ξ / 2) * ((0 - ξ) * h) + (ξ / 2) * ((0 - ξ) * h) = (-ξ) * h := by ring
      rw [heq]; exact hbound (-ξ) (by rw [abs_neg]; linarith [abs_nonneg ξ]))
  have hR : bchSlerp (ξ / 2) (((2 - ξ) * h) • V) (((2 - ξ) * h) • V) =
      ((1 - ξ / 2) * ((2 - ξ) * h) + (ξ / 2) * ((2 - ξ) * h)) • V :=
    bchSlerp_smul_eq_affine (by simp [hlog2]) (by
      have heq : (1 - ξ / 2) * ((2 - ξ) * h) + (ξ / 2) * ((2 - ξ) * h) = (2 - ξ) * h := by ring
      rw [heq]; exact hbound (2 - ξ) ((abs_sub 2 ξ).trans (by norm_num; linarith [abs_nonneg ξ])))
  have hL_simp : ((1 - ξ / 2) * ((0 - ξ) * h) + (ξ / 2) * ((0 - ξ) * h)) • V =
      ((0 - ξ) * h) • V := by congr 1; ring
  have hR_simp : ((1 - ξ / 2) * ((2 - ξ) * h) + (ξ / 2) * ((2 - ξ) * h)) • V =
      ((2 - ξ) * h) • V := by congr 1; ring
  have hOuter : bchSlerp (ξ / 2) (((0 - ξ) * h) • V) (((2 - ξ) * h) • V) =
      ((1 - ξ / 2) * ((0 - ξ) * h) + (ξ / 2) * ((2 - ξ) * h)) • V :=
    bchSlerp_smul_eq_affine
      (by rw [← sub_mul]; exact hbound ((2 - ξ) - (0 - ξ)) (by norm_num; linarith [abs_nonneg ξ]))
      (by
        have heq : (1 - ξ / 2) * ((0 - ξ) * h) + (ξ / 2) * ((2 - ξ) * h) = 0 := by ring
        rw [heq, zero_smul, norm_zero]; exact hlog2)
  rw [sider2Bch_def, hA, hB, hA_simp, hB_simp, hL, hR, hL_simp, hR_simp, hOuter]
  dsimp only [affSider2]
  module

/-- Joint $C^\infty$ regularity of `bchSlerp` near `(lam₀, 0, 0)`. -/
theorem contDiffAt_bchSlerp_triple (lam₀ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℍ × ℍ ↦ bchSlerp p.1 p.2.1 p.2.2) (lam₀, 0, 0) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hlog : ∀ {A B : ℝ × ℍ × ℍ → ℍ},
      ContDiffAt ℝ ∞ A (lam₀, 0, 0) → ContDiffAt ℝ ∞ B (lam₀, 0, 0) →
      A (lam₀, 0, 0) = 0 → B (lam₀, 0, 0) = 0 →
      ContDiffAt ℝ ∞ (fun p ↦ bch (A p) (B p)) (lam₀, 0, 0) := by
    intro A B hA hB hA0 hB0
    have hmem : NormedSpace.exp (A (lam₀, 0, 0)) * NormedSpace.exp (B (lam₀, 0, 0)) ∈
        Metric.eball (1 : ℍ) 1 := by
      rw [hA0, hB0, NormedSpace.exp_zero, mul_one]; exact Metric.mem_eball_self zero_lt_one
    exact (((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem hmem).contDiffAt).comp
      (lam₀, 0, 0) (((NormedSpace.exp_analytic (A (lam₀, 0, 0))).contDiffAt.comp (lam₀, 0, 0)
        hA).mul ((NormedSpace.exp_analytic (B (lam₀, 0, 0))).contDiffAt.comp (lam₀, 0, 0) hB))
  have hinner : ContDiffAt ℝ ∞ (fun p : ℝ × ℍ × ℍ ↦ p.1 • bch (-p.2.1) p.2.2) (lam₀, 0, 0) :=
    contDiffAt_fst.smul (hlog (contDiff_fst.comp contDiff_snd).neg.contDiffAt
      (contDiff_snd.comp contDiff_snd).contDiffAt (by simp) (by simp))
  exact hlog (contDiff_fst.comp contDiff_snd).contDiffAt hinner (by simp) (by simp)

@[irreducible]
private noncomputable def bchSlerpTriple (p : ℝ × ℍ × ℍ) : ℍ :=
  bchSlerp p.1 p.2.1 p.2.2

private theorem bchSlerpTriple_zero (lam : ℝ) : bchSlerpTriple (lam, 0, 0) = 0 := by
  unfold bchSlerpTriple
  simp [bchSlerp_def, bch_def]

private theorem contDiffAt_bchSlerpTriple (lam₀ : ℝ) :
    ContDiffAt ℝ ∞ bchSlerpTriple (lam₀, 0, 0) := by
  unfold bchSlerpTriple
  exact contDiffAt_bchSlerp_triple lam₀

/-- Joint $C^\infty$ regularity of `sider2Bch` at `(ξ₀, 0, 0, 0)`. -/
theorem contDiffAt_sider2Bch (ξ₀ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℍ × ℍ × ℍ ↦ sider2Bch p.1 p.2.1 p.2.2.1 p.2.2.2)
      (ξ₀, 0, 0, 0) := by
  have hhalf : ContDiff ℝ ∞ (fun ξ : ℝ ↦ ξ / 2) := contDiff_id.div_const 2
  have hc2 : ContDiff ℝ ∞ (fun _ : ℝ × ℍ × ℍ × ℍ ↦ (2 : ℝ)) := contDiff_const
  have hA : ContDiffAt ℝ ∞ (fun p : ℝ × ℍ × ℍ × ℍ ↦ bchSlerpTriple (2, p.2.2.2, p.2.2.1))
      (ξ₀, 0, 0, 0) :=
    (contDiffAt_bchSlerpTriple 2).comp (ξ₀, 0, 0, 0)
      (hc2.prodMk ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).contDiffAt
  have hB : ContDiffAt ℝ ∞ (fun p : ℝ × ℍ × ℍ × ℍ ↦ bchSlerpTriple (2, p.2.1, p.2.2.1))
      (ξ₀, 0, 0, 0) :=
    (contDiffAt_bchSlerpTriple 2).comp (ξ₀, 0, 0, 0)
      (hc2.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).contDiffAt
  have hL_eq : (fun p : ℝ × ℍ × ℍ × ℍ ↦
      (p.1 / 2, p.2.1, bchSlerpTriple (2, p.2.2.2, p.2.2.1))) (ξ₀, 0, 0, 0) =
      (ξ₀ / 2, 0, 0) := by simp [bchSlerpTriple_zero]
  have htrL : ContDiffAt ℝ ∞ bchSlerpTriple ((fun p : ℝ × ℍ × ℍ × ℍ ↦
      (p.1 / 2, p.2.1, bchSlerpTriple (2, p.2.2.2, p.2.2.1))) (ξ₀, 0, 0, 0)) := by
    rw [hL_eq]
    exact contDiffAt_bchSlerpTriple (ξ₀ / 2)
  have hL : ContDiffAt ℝ ∞ (fun p : ℝ × ℍ × ℍ × ℍ ↦
      bchSlerpTriple (p.1 / 2, p.2.1, bchSlerpTriple (2, p.2.2.2, p.2.2.1))) (ξ₀, 0, 0, 0) :=
    htrL.comp (ξ₀, 0, 0, 0)
      ((hhalf.contDiffAt.comp (ξ₀, 0, 0, 0) contDiffAt_fst).prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk hA))
  have hR_eq : (fun p : ℝ × ℍ × ℍ × ℍ ↦
      (p.1 / 2, bchSlerpTriple (2, p.2.1, p.2.2.1), p.2.2.2)) (ξ₀, 0, 0, 0) =
      (ξ₀ / 2, 0, 0) := by simp [bchSlerpTriple_zero]
  have htrR : ContDiffAt ℝ ∞ bchSlerpTriple ((fun p : ℝ × ℍ × ℍ × ℍ ↦
      (p.1 / 2, bchSlerpTriple (2, p.2.1, p.2.2.1), p.2.2.2)) (ξ₀, 0, 0, 0)) := by
    rw [hR_eq]
    exact contDiffAt_bchSlerpTriple (ξ₀ / 2)
  have hR : ContDiffAt ℝ ∞ (fun p : ℝ × ℍ × ℍ × ℍ ↦
      bchSlerpTriple (p.1 / 2, bchSlerpTriple (2, p.2.1, p.2.2.1), p.2.2.2)) (ξ₀, 0, 0, 0) :=
    htrR.comp (ξ₀, 0, 0, 0)
      ((hhalf.contDiffAt.comp (ξ₀, 0, 0, 0) contDiffAt_fst).prodMk
        (hB.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt))
  have htop_eq : (fun p : ℝ × ℍ × ℍ × ℍ ↦
      (p.1 / 2,
        bchSlerpTriple (p.1 / 2, p.2.1, bchSlerpTriple (2, p.2.2.2, p.2.2.1)),
        bchSlerpTriple (p.1 / 2, bchSlerpTriple (2, p.2.1, p.2.2.1), p.2.2.2)))
      (ξ₀, 0, 0, 0) = (ξ₀ / 2, 0, 0) := by simp [bchSlerpTriple_zero]
  have htrTop : ContDiffAt ℝ ∞ bchSlerpTriple ((fun p : ℝ × ℍ × ℍ × ℍ ↦
      (p.1 / 2,
        bchSlerpTriple (p.1 / 2, p.2.1, bchSlerpTriple (2, p.2.2.2, p.2.2.1)),
        bchSlerpTriple (p.1 / 2, bchSlerpTriple (2, p.2.1, p.2.2.1), p.2.2.2)))
      (ξ₀, 0, 0, 0)) := by
    rw [htop_eq]
    exact contDiffAt_bchSlerpTriple (ξ₀ / 2)
  have htop : ContDiffAt ℝ ∞ (fun p : ℝ × ℍ × ℍ × ℍ ↦
      bchSlerpTriple (p.1 / 2,
        bchSlerpTriple (p.1 / 2, p.2.1, bchSlerpTriple (2, p.2.2.2, p.2.2.1)),
        bchSlerpTriple (p.1 / 2, bchSlerpTriple (2, p.2.1, p.2.2.1), p.2.2.2)))
      (ξ₀, 0, 0, 0) :=
    htrTop.comp (ξ₀, 0, 0, 0)
      ((hhalf.contDiffAt.comp (ξ₀, 0, 0, 0) contDiffAt_fst).prodMk (hL.prodMk hR))
  simpa only [sider2Bch_def, bchSlerpTriple] using htop

private lemma exists_delta_unitLog_slerp_step {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < 1 ∧ ∀ (lam : ℝ), |lam| ≤ M → ∀ (u v : ℍ),
      ‖u‖ = 1 → ‖v‖ = 1 → ‖u - 1‖ < δ → ‖v - 1‖ < δ →
      ‖slerp u v lam - 1‖ < ε ∧
      unitLog (slerp u v lam) = bchSlerp lam (unitLog u) (unitLog v) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  obtain ⟨δ₁, hδ₁, hbch⟩ := exists_delta_unitLog_slerp_eq_bchSlerp hM
  obtain ⟨C₀, _, δ_rem, hδ_rem, hrem⟩ := exists_bchSlerpRem_bound hM
  have hexp_an : AnalyticAt ℝ (NormedSpace.exp : ℍ → ℍ) 0 :=
    NormedSpace.exp_analytic (0 : ℍ)
  have hexp_cont : ContinuousAt (NormedSpace.exp : ℍ → ℍ) 0 :=
    hexp_an.continuousAt
  obtain ⟨η, hη, hexp_ball⟩ := Metric.continuousAt_iff.mp hexp_cont ε hε
  let K := 2 * (1 + M) + 8 * C₀ + 1
  have hK : 0 < K := by positivity
  let η₁ := min (min (min δ₁ δ_rem) (η / K)) 1
  have hη₁ : 0 < η₁ := lt_min (lt_min (lt_min hδ₁ hδ_rem) (div_pos hη hK)) zero_lt_one
  have hlog_cont : ContinuousAt (NormedSpace.log : ℍ → ℍ) 1 :=
    ((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem
      (Metric.mem_eball_self zero_lt_one)).continuousAt
  obtain ⟨δ₂, hδ₂, hlog_ball⟩ := Metric.continuousAt_iff.mp hlog_cont η₁ hη₁
  refine ⟨min (1 / 2) δ₂, lt_min (by norm_num) hδ₂,
    (min_le_left _ _).trans_lt (by norm_num), fun lam hlam u v hu1 hv1 hu_d hv_d ↦ ?_⟩
  have hu_ne : u ≠ -1 := by
    intro h; rw [h] at hu_d
    have h2 : ‖(-1 : ℍ) - 1‖ = 2 := by
      rw [show (-1 : ℍ) - 1 = (-2 : ℝ) • (1 : ℍ) by rw [neg_smul, two_smul]; abel,
        norm_smul, norm_one, mul_one, Real.norm_eq_abs]; norm_num
    rw [h2] at hu_d
    linarith [lt_of_lt_of_le hu_d (min_le_left _ _)]
  have hv_ne : v ≠ -1 := by
    intro h; rw [h] at hv_d
    have h2 : ‖(-1 : ℍ) - 1‖ = 2 := by
      rw [show (-1 : ℍ) - 1 = (-2 : ℝ) • (1 : ℍ) by rw [neg_smul, two_smul]; abel,
        norm_smul, norm_one, mul_one, Real.norm_eq_abs]; norm_num
    rw [h2] at hv_d
    linarith [lt_of_lt_of_le hv_d (min_le_left _ _)]
  have hu_log_eq : unitLog u = NormedSpace.log u :=
    unitLog_eq_log_of_norm_sub_one_lt_one hu1
      (lt_of_lt_of_le hu_d ((min_le_left _ _).trans (by norm_num)))
  have hv_log_eq : unitLog v = NormedSpace.log v :=
    unitLog_eq_log_of_norm_sub_one_lt_one hv1
      (lt_of_lt_of_le hv_d ((min_le_left _ _).trans (by norm_num)))
  have hXu_lt : ‖unitLog u‖ < η₁ := by
    rw [hu_log_eq]
    have hdist_u : dist u 1 < δ₂ := by
      rw [dist_eq_norm]; exact lt_of_lt_of_le hu_d (min_le_right _ _)
    simpa [dist_eq_norm, NormedSpace.log_one] using hlog_ball hdist_u
  have hXv_lt : ‖unitLog v‖ < η₁ := by
    rw [hv_log_eq]
    have hdist_v : dist v 1 < δ₂ := by
      rw [dist_eq_norm]; exact lt_of_lt_of_le hv_d (min_le_right _ _)
    simpa [dist_eq_norm, NormedSpace.log_one] using hlog_ball hdist_v
  have hb := hbch lam hlam (1 : ℍ) (unitLog u) (unitLog v) (by simp)
    (re_unitLog u) (re_unitLog v)
    (lt_of_lt_of_le hXu_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    (lt_of_lt_of_le hXv_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  rw [inv_one, one_mul, one_mul, one_mul,
    exp_unitLog_of_norm_eq_one hu1 hu_ne, exp_unitLog_of_norm_eq_one hv1 hv_ne] at hb
  have hZ_norm : ‖bchSlerp lam (unitLog u) (unitLog v)‖ < η := by
    have hrem_b := hrem lam hlam (unitLog u) (unitLog v)
      (lt_of_lt_of_le hXu_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      (lt_of_lt_of_le hXv_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    have h1m : |1 - lam| ≤ 1 + M := (abs_sub 1 lam).trans (by rw [abs_one]; linarith)
    have hs1 : ‖unitLog u‖ + ‖unitLog v‖ ≤ 2 * η₁ := by linarith
    have hs_le2 : ‖unitLog u‖ + ‖unitLog v‖ ≤ 2 := by
      have h1 := lt_of_lt_of_le hXu_lt (min_le_right _ _)
      have h2 := lt_of_lt_of_le hXv_lt (min_le_right _ _)
      linarith
    have hcube : (‖unitLog u‖ + ‖unitLog v‖) ^ 3 ≤ 4 * (‖unitLog u‖ + ‖unitLog v‖) := by
      set x := ‖unitLog u‖ + ‖unitLog v‖
      have hn : 0 ≤ x := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : x ^ 2 ≤ 4 := by nlinarith
      calc x ^ 3 = x ^ 2 * x := by ring
        _ ≤ 4 * x := mul_le_mul_of_nonneg_right hsq hn
    have hlin_b : ‖(1 - lam) • unitLog u + lam • unitLog v‖ ≤
        (1 + M) * (‖unitLog u‖ + ‖unitLog v‖) := by
      calc ‖(1 - lam) • unitLog u + lam • unitLog v‖
          ≤ ‖(1 - lam) • unitLog u‖ + ‖lam • unitLog v‖ := norm_add_le _ _
        _ = |1 - lam| * ‖unitLog u‖ + |lam| * ‖unitLog v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (1 + M) * ‖unitLog u‖ + (1 + M) * ‖unitLog v‖ := by gcongr; linarith
        _ = (1 + M) * (‖unitLog u‖ + ‖unitLog v‖) := by ring
    have htot : ‖bchSlerp lam (unitLog u) (unitLog v)‖ < K * η₁ := by
      rw [show bchSlerp lam (unitLog u) (unitLog v) =
          bchSlerpRem lam (unitLog u) (unitLog v) + ((1 - lam) • unitLog u + lam • unitLog v) by
        rw [bchSlerpRem_def]; abel]
      grw [norm_add_le, hrem_b, hcube, hlin_b]
      calc C₀ * (4 * (‖unitLog u‖ + ‖unitLog v‖)) + (1 + M) * (‖unitLog u‖ + ‖unitLog v‖)
          = (1 + M + 4 * C₀) * (‖unitLog u‖ + ‖unitLog v‖) := by ring
        _ ≤ (1 + M + 4 * C₀) * (2 * η₁) := by gcongr
        _ < K * η₁ := by dsimp only [K]; nlinarith [hη₁]
    calc ‖bchSlerp lam (unitLog u) (unitLog v)‖ < K * η₁ := htot
      _ ≤ K * (η / K) := mul_le_mul_of_nonneg_left
          (le_trans (min_le_left _ _) (min_le_right _ _)) hK.le
      _ = η := mul_div_cancel₀ _ hK.ne'
  refine ⟨?_, hb.1⟩
  rw [← hb.2.2.1]
  simpa [dist_eq_norm, NormedSpace.exp_zero] using
    hexp_ball (by simpa [dist_zero_right] using hZ_norm)

/-- Local BCH representation of `siderLocalError γ 2` near `(s₀, ξ₀, 0)`. -/
theorem eventually_siderLocalError_two_eq_sider2Bch {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) (s₀ ξ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
      siderLocalError γ 2 p.1 p.2.1 p.2.2 =
        sider2Bch p.2.1
          (logData γ p.1 ((0 - p.2.1) * p.2.2))
          (logData γ p.1 ((1 - p.2.1) * p.2.2))
          (logData γ p.1 ((2 - p.2.1) * p.2.2)) := by
  let M : ℝ := |ξ₀| + 4
  have hM : 0 ≤ M := by positivity
  obtain ⟨δ₃, hδ₃, _, hbch₃⟩ := exists_delta_unitLog_slerp_step hM one_pos
  obtain ⟨δ₂, hδ₂, _, hbch₂⟩ := exists_delta_unitLog_slerp_step hM hδ₃
  obtain ⟨δ₁, hδ₁, _, hbch₁⟩ := exists_delta_unitLog_slerp_step hM hδ₂
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsmall : ∀ m : ℤ, ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
      ‖curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2) - curveQuat γ p.1‖ < δ := by
    intro m
    have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
        curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2) - curveQuat γ p.1) :=
      (hγ.continuous.comp (continuous_fst.add ((continuous_const.sub (continuous_fst.comp
        continuous_snd)).mul (continuous_snd.comp continuous_snd)))).sub
        (hγ.continuous.comp continuous_fst)
    exact hcont.continuousAt.norm.eventually_lt continuousAt_const (by simp [hδ])
  have hlam_bound : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0), |p.2.1 / 2| ≤ M := by
    have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ |p.2.1 / 2|) :=
      continuous_abs.comp ((continuous_fst.comp continuous_snd).div_const 2)
    have hlt : |ξ₀ / 2| < M := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [M]; linarith [abs_nonneg ξ₀]
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hlt] with p hp; exact hp.le
  filter_upwards [hsmall 0, hsmall 1, hsmall 2, hlam_bound] with p h0 h1 h2 hlam
  have hM2 : |(2 : ℝ)| ≤ M := by
    rw [abs_of_pos (by norm_num)]
    dsimp only [M]
    linarith [abs_nonneg ξ₀]
  have h10 : curveQuat γ p.1 ≠ 0 := curveQuat_ne_zero γ p.1
  have hq_inv : ∀ t : ℝ, curveQuat γ t = curveQuat γ p.1 * ((curveQuat γ p.1)⁻¹ * curveQuat γ t) :=
    fun t ↦ by rw [← mul_assoc, mul_inv_cancel₀ h10, one_mul]
  have hnorm_rel : ∀ t : ℝ, ‖(curveQuat γ p.1)⁻¹ * curveQuat γ t‖ = 1 := fun t ↦ by
    simp [norm_mul, norm_inv, norm_curveQuat]
  have hdist_rel : ∀ t : ℝ,
      ‖(curveQuat γ p.1)⁻¹ * curveQuat γ t - 1‖ = ‖curveQuat γ t - curveQuat γ p.1‖ := fun t ↦ by
    have heq : curveQuat γ t - curveQuat γ p.1 =
        curveQuat γ p.1 * ((curveQuat γ p.1)⁻¹ * curveQuat γ t - 1) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ h10, one_mul]
    rw [heq, norm_mul, norm_curveQuat, one_mul]
  let u₀ := (curveQuat γ p.1)⁻¹ * curveQuat γ (p.1 + (0 - p.2.1) * p.2.2)
  let u₁ := (curveQuat γ p.1)⁻¹ * curveQuat γ (p.1 + (1 - p.2.1) * p.2.2)
  let u₂ := (curveQuat γ p.1)⁻¹ * curveQuat γ (p.1 + (2 - p.2.1) * p.2.2)
  have hu₀ : ‖u₀‖ = 1 ∧ ‖u₀ - 1‖ < δ := ⟨hnorm_rel _, by rw [hdist_rel]; simpa using h0⟩
  have hu₁ : ‖u₁‖ = 1 ∧ ‖u₁ - 1‖ < δ := ⟨hnorm_rel _, by rw [hdist_rel]; simpa using h1⟩
  have hu₂ : ‖u₂‖ = 1 ∧ ‖u₂ - 1‖ < δ := ⟨hnorm_rel _, by rw [hdist_rel]; simpa using h2⟩
  obtain ⟨hA_d, hA_eq⟩ := hbch₁ 2 hM2 u₂ u₁ hu₂.1 hu₁.1
    (lt_of_lt_of_le hu₂.2 (min_le_left _ _)) (lt_of_lt_of_le hu₁.2 (min_le_left _ _))
  obtain ⟨hB_d, hB_eq⟩ := hbch₁ 2 hM2 u₀ u₁ hu₀.1 hu₁.1
    (lt_of_lt_of_le hu₀.2 (min_le_left _ _)) (lt_of_lt_of_le hu₁.2 (min_le_left _ _))
  obtain ⟨hL_d, hL_eq⟩ := hbch₂ (p.2.1 / 2) hlam u₀ (slerp u₂ u₁ 2) hu₀.1
    (by rw [norm_slerp, hu₂.1]) (lt_of_lt_of_le hu₀.2 (min_le_right _ _)) hA_d
  obtain ⟨hR_d, hR_eq⟩ := hbch₂ (p.2.1 / 2) hlam (slerp u₀ u₁ 2) u₂
    (by rw [norm_slerp, hu₀.1]) hu₂.1 hB_d (lt_of_lt_of_le hu₂.2 (min_le_right _ _))
  obtain ⟨_, hO_eq⟩ := hbch₃ (p.2.1 / 2) hlam (slerp u₀ (slerp u₂ u₁ 2) (p.2.1 / 2))
    (slerp (slerp u₀ u₁ 2) u₂ (p.2.1 / 2))
    (by rw [norm_slerp, hu₀.1]) (by rw [norm_slerp, norm_slerp, hu₀.1]) hL_d hR_d
  rw [siderLocalError_def, sider_two, sider2_def]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero, zero_add]
  have hslerp_conj : ∀ (lam : ℝ) (a b : ℍ),
      slerp (curveQuat γ p.1 * a) (curveQuat γ p.1 * b) lam =
        curveQuat γ p.1 * slerp a b lam :=
    fun lam a b ↦ slerp_left_mul (norm_curveQuat γ p.1) a b lam
  have hrewrite : (curveQuat γ p.1)⁻¹ *
      slerp (slerp (curveQuat γ (p.1 + (0 - p.2.1) * p.2.2))
          (slerp (curveQuat γ (p.1 + (2 - p.2.1) * p.2.2))
            (curveQuat γ (p.1 + (1 - p.2.1) * p.2.2)) 2) (p.2.1 / 2))
        (slerp (slerp (curveQuat γ (p.1 + (0 - p.2.1) * p.2.2))
            (curveQuat γ (p.1 + (1 - p.2.1) * p.2.2)) 2)
          (curveQuat γ (p.1 + (2 - p.2.1) * p.2.2)) (p.2.1 / 2)) (p.2.1 / 2) =
      slerp (slerp u₀ (slerp u₂ u₁ 2) (p.2.1 / 2))
        (slerp (slerp u₀ u₁ 2) u₂ (p.2.1 / 2)) (p.2.1 / 2) := by
    conv_lhs =>
      rw [hq_inv (p.1 + (0 - p.2.1) * p.2.2), hq_inv (p.1 + (1 - p.2.1) * p.2.2),
        hq_inv (p.1 + (2 - p.2.1) * p.2.2)]
    dsimp only [u₀, u₁, u₂]
    rw [hslerp_conj, hslerp_conj, hslerp_conj, hslerp_conj, hslerp_conj,
      ← mul_assoc, inv_mul_cancel₀ h10, one_mul]
  rw [hrewrite, hO_eq, hL_eq, hR_eq, hA_eq, hB_eq]
  simp only [sider2Bch_def, logData_def, u₀, u₁, u₂]

/-- Recursive BCH relation for `siderLocalError γ k` ($k \ge 3$) near `(s₀, ξ₀, 0)` (supplying
`h_sider` in `OrderRaising.exists_isLocalDividedError_sider_succ`). -/
theorem eventually_siderLocalError_succ_eq_bchSlerp {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) {k : ℕ} (hk : 3 ≤ k) (s₀ ξ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
      siderLocalError γ k p.1 p.2.1 p.2.2 =
        bchSlerp (p.2.1 / (k : ℝ))
          (siderLocalError γ (k - 1) p.1 p.2.1 p.2.2)
          (siderLocalError γ (k - 1) p.1 (p.2.1 - 1) p.2.2) := by
  let M : ℝ := |ξ₀| + (k : ℝ) + 4
  have hM : 0 ≤ M := by positivity
  obtain ⟨δ, hδ, _, hbch⟩ := exists_delta_unitLog_slerp_step hM one_pos
  have hlam_bound : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0), |p.2.1 / (k : ℝ)| ≤ M := by
    have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ |p.2.1 / (k : ℝ)|) :=
      continuous_abs.comp ((continuous_fst.comp continuous_snd).div_const (k : ℝ))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hlt : |ξ₀ / (k : ℝ)| < M := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ))]
      have hdiv : |ξ₀| / (k : ℝ) ≤ |ξ₀| := div_le_self (abs_nonneg ξ₀) hk1
      dsimp only [M]; linarith
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hlt] with p hp; exact hp.le
  -- Bound the distance of `sider r` from `curveQuat γ p.1` on stencils of size `r + 1`.
  have hsider_close : ∀ (r : ℕ) (j₀ : ℤ) (ε : ℝ), 0 < ε →
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
        ‖sider r (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) j₀ p.2.1 -
          curveQuat γ p.1‖ < ε := by
    intro r
    induction r with
    | zero =>
      intro j₀ ε hε
      have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
          curveQuat γ (p.1 + ((j₀ : ℝ) - p.2.1) * p.2.2) - curveQuat γ p.1) :=
        (hγ.continuous.comp (continuous_fst.add ((continuous_const.sub (continuous_fst.comp
          continuous_snd)).mul (continuous_snd.comp continuous_snd)))).sub
          (hγ.continuous.comp continuous_fst)
      simpa only [sider_zero] using hcont.continuousAt.norm.eventually_lt continuousAt_const
        (by simp [hε])
    | succ r ihr =>
      intro j₀ ε hε
      let M_loc : ℝ := |ξ₀| + |(j₀ : ℝ)| + (r + 3 : ℝ) + 4
      have hM_loc : 0 ≤ M_loc := by positivity
      have hlam_r : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
          |(p.2.1 - (j₀ : ℝ)) / (r + 1 : ℝ)| ≤ M_loc := by
        have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ |(p.2.1 - (j₀ : ℝ)) / (r + 1 : ℝ)|) :=
          continuous_abs.comp (((continuous_fst.comp continuous_snd).sub continuous_const).div_const
            (r + 1 : ℝ))
        have hlt : |(ξ₀ - (j₀ : ℝ)) / (r + 1 : ℝ)| < M_loc := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r + 1 : ℝ))]
          have hdiv : |ξ₀ - (j₀ : ℝ)| / (r + 1 : ℝ) ≤ |ξ₀ - (j₀ : ℝ)| :=
            div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) r])
          have hsub : |ξ₀ - (j₀ : ℝ)| ≤ |ξ₀| + |(j₀ : ℝ)| := abs_sub _ _
          dsimp only [M_loc]; linarith
        filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hlt] with p hp
        exact hp.le
      rcases eq_or_ne r 0 with rfl | hr0
      · obtain ⟨η, hη, _, hbch_r⟩ := exists_delta_unitLog_slerp_step hM_loc hε
        filter_upwards [ihr j₀ η hη, ihr (j₀ + 1) η hη, hlam_r] with p h0 h1 hlam'
        have h10 : curveQuat γ p.1 ≠ 0 := curveQuat_ne_zero γ p.1
        let u₀ := (curveQuat γ p.1)⁻¹ * curveQuat γ (p.1 + ((j₀ : ℝ) - p.2.1) * p.2.2)
        let u₁ := (curveQuat γ p.1)⁻¹ * curveQuat γ (p.1 + (((j₀ + 1 : ℤ) : ℝ) - p.2.1) * p.2.2)
        have hdist : ∀ t : ℝ,
            ‖(curveQuat γ p.1)⁻¹ * curveQuat γ t - 1‖ = ‖curveQuat γ t - curveQuat γ p.1‖ :=
          fun t ↦ by
            have heq : curveQuat γ t - curveQuat γ p.1 =
                curveQuat γ p.1 * ((curveQuat γ p.1)⁻¹ * curveQuat γ t - 1) := by
              rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ h10, one_mul]
            rw [heq, norm_mul, norm_curveQuat, one_mul]
        obtain ⟨hd, _⟩ := hbch_r _ hlam' u₀ u₁
          (by simp [u₀, norm_mul, norm_inv, norm_curveQuat])
          (by simp [u₁, norm_mul, norm_inv, norm_curveQuat])
          (by rw [hdist]; simpa [sider_zero] using h0)
          (by rw [hdist]; simpa [sider_zero] using h1)
        have heq : sider 1 (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) j₀ p.2.1 -
            curveQuat γ p.1 = curveQuat γ p.1 * (slerp u₀ u₁ ((p.2.1 - j₀) / (0 + 1 : ℝ)) - 1) := by
          rw [sider_one, mul_sub, mul_one, ← slerp_left_mul (norm_curveQuat γ p.1)]
          simp only [u₀, u₁, ← mul_assoc, mul_inv_cancel₀ h10, one_mul, zero_add, div_one]
        rw [heq, norm_mul, norm_curveQuat, one_mul]; simpa using hd
      · rcases eq_or_ne r 1 with rfl | hr1
        · obtain ⟨η₃, hη₃, _, hbch_c⟩ := exists_delta_unitLog_slerp_step hM_loc hε
          obtain ⟨η₂, hη₂, _, hbch_b⟩ := exists_delta_unitLog_slerp_step hM_loc hη₃
          obtain ⟨η₁, hη₁, _, hbch_a⟩ := exists_delta_unitLog_slerp_step hM_loc hη₂
          let η := min η₁ η₂
          have hη : 0 < η := lt_min hη₁ hη₂
          have h2_le : |(2 : ℝ)| ≤ M_loc := by
            rw [abs_of_pos (by norm_num)]; dsimp only [M_loc]
            linarith [abs_nonneg ξ₀, abs_nonneg (j₀ : ℝ)]
          have hsmall0 : ∀ j : ℤ, ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
              ‖curveQuat γ (p.1 + ((j : ℝ) - p.2.1) * p.2.2) - curveQuat γ p.1‖ < η := fun j ↦ by
            have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
                curveQuat γ (p.1 + ((j : ℝ) - p.2.1) * p.2.2) - curveQuat γ p.1) :=
              (hγ.continuous.comp (continuous_fst.add ((continuous_const.sub (continuous_fst.comp
                continuous_snd)).mul (continuous_snd.comp continuous_snd)))).sub
                (hγ.continuous.comp continuous_fst)
            exact hcont.continuousAt.norm.eventually_lt continuousAt_const (by simp [hη])
          filter_upwards [hsmall0 j₀, hsmall0 (j₀ + 1), hsmall0 (j₀ + 2), hlam_r]
            with p h0 h1 h2 hlam'
          have h10 : curveQuat γ p.1 ≠ 0 := curveQuat_ne_zero γ p.1
          let u₀ := (curveQuat γ p.1)⁻¹ * curveQuat γ (p.1 + ((j₀ : ℝ) - p.2.1) * p.2.2)
          let u₁ := (curveQuat γ p.1)⁻¹ * curveQuat γ (p.1 + (((j₀ + 1 : ℤ) : ℝ) - p.2.1) * p.2.2)
          let u₂ := (curveQuat γ p.1)⁻¹ * curveQuat γ (p.1 + (((j₀ + 2 : ℤ) : ℝ) - p.2.1) * p.2.2)
          have hdist : ∀ t : ℝ,
              ‖(curveQuat γ p.1)⁻¹ * curveQuat γ t - 1‖ = ‖curveQuat γ t - curveQuat γ p.1‖ :=
            fun t ↦ by
              have heq : curveQuat γ t - curveQuat γ p.1 =
                  curveQuat γ p.1 * ((curveQuat γ p.1)⁻¹ * curveQuat γ t - 1) := by
                rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ h10, one_mul]
              rw [heq, norm_mul, norm_curveQuat, one_mul]
          have hu₀ : ‖u₀‖ = 1 ∧ ‖u₀ - 1‖ < η := ⟨by simp [u₀, norm_mul, norm_inv, norm_curveQuat],
            by rw [hdist]; exact h0⟩
          have hu₁ : ‖u₁‖ = 1 ∧ ‖u₁ - 1‖ < η := ⟨by simp [u₁, norm_mul, norm_inv, norm_curveQuat],
            by rw [hdist]; exact h1⟩
          have hu₂ : ‖u₂‖ = 1 ∧ ‖u₂ - 1‖ < η := ⟨by simp [u₂, norm_mul, norm_inv, norm_curveQuat],
            by rw [hdist]; exact h2⟩
          obtain ⟨hAd, _⟩ := hbch_a 2 h2_le u₂ u₁ hu₂.1 hu₁.1
            (lt_of_lt_of_le hu₂.2 (min_le_left _ _)) (lt_of_lt_of_le hu₁.2 (min_le_left _ _))
          obtain ⟨hBd, _⟩ := hbch_a 2 h2_le u₀ u₁ hu₀.1 hu₁.1
            (lt_of_lt_of_le hu₀.2 (min_le_left _ _)) (lt_of_lt_of_le hu₁.2 (min_le_left _ _))
          have hhalf_eq : (p.2.1 - (j₀ : ℝ)) / 2 = (p.2.1 - (j₀ : ℝ)) / ((1 : ℕ) + 1 : ℝ) := by
            norm_num
          rw [← hhalf_eq] at hlam'
          obtain ⟨hLd, _⟩ := hbch_b ((p.2.1 - j₀) / 2) hlam' u₀ (slerp u₂ u₁ 2) hu₀.1
            (by rw [norm_slerp, hu₂.1]) (lt_of_lt_of_le hu₀.2 (min_le_right _ _)) hAd
          obtain ⟨hRd, _⟩ := hbch_b ((p.2.1 - j₀) / 2) hlam' (slerp u₀ u₁ 2) u₂
            (by rw [norm_slerp, hu₀.1]) hu₂.1 hBd (lt_of_lt_of_le hu₂.2 (min_le_right _ _))
          obtain ⟨hOd, _⟩ := hbch_c ((p.2.1 - j₀) / 2) hlam'
            (slerp u₀ (slerp u₂ u₁ 2) ((p.2.1 - j₀) / 2))
            (slerp (slerp u₀ u₁ 2) u₂ ((p.2.1 - j₀) / 2))
            (by rw [norm_slerp, hu₀.1]) (by rw [norm_slerp, norm_slerp, hu₀.1]) hLd hRd
          have heq : sider 2 (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) j₀ p.2.1 -
              curveQuat γ p.1 = curveQuat γ p.1 *
              (slerp (slerp u₀ (slerp u₂ u₁ 2) ((p.2.1 - j₀) / 2))
                (slerp (slerp u₀ u₁ 2) u₂ ((p.2.1 - j₀) / 2)) ((p.2.1 - j₀) / 2) - 1) := by
            rw [sider_two, sider2_def, mul_sub, mul_one,
              ← slerp_left_mul (norm_curveQuat γ p.1),
              ← slerp_left_mul (norm_curveQuat γ p.1),
              ← slerp_left_mul (norm_curveQuat γ p.1),
              ← slerp_left_mul (norm_curveQuat γ p.1),
              ← slerp_left_mul (norm_curveQuat γ p.1)]
            simp only [u₀, u₁, u₂, ← mul_assoc, mul_inv_cancel₀ h10, one_mul]
          rwa [heq, norm_mul, norm_curveQuat, one_mul]
        · have hr2 : 2 ≤ r := by omega
          obtain ⟨η, hη, _, hbch_r⟩ := exists_delta_unitLog_slerp_step hM_loc hε
          filter_upwards [ihr j₀ η hη, ihr (j₀ + 1) η hη, hlam_r] with p hL hR hlam'
          have h10 : curveQuat γ p.1 ≠ 0 := curveQuat_ne_zero γ p.1
          let uL := (curveQuat γ p.1)⁻¹ *
            sider r (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) j₀ p.2.1
          let uR := (curveQuat γ p.1)⁻¹ *
            sider r (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) (j₀ + 1) p.2.1
          have hdist : ∀ a : ℍ, ‖(curveQuat γ p.1)⁻¹ * a - 1‖ = ‖a - curveQuat γ p.1‖ := fun a ↦ by
            have heq : a - curveQuat γ p.1 = curveQuat γ p.1 * ((curveQuat γ p.1)⁻¹ * a - 1) := by
              rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ h10, one_mul]
            rw [heq, norm_mul, norm_curveQuat, one_mul]
          obtain ⟨hd, _⟩ := hbch_r ((p.2.1 - j₀) / (r + 1 : ℝ)) hlam' uL uR
            (by simp [uL, norm_mul, norm_inv, norm_sider, norm_curveQuat])
            (by simp [uR, norm_mul, norm_inv, norm_sider, norm_curveQuat])
            (by rw [hdist]; exact hL) (by rw [hdist]; exact hR)
          have heq : sider (r + 1) (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2))
              j₀ p.2.1 - curveQuat γ p.1 =
              curveQuat γ p.1 * (slerp uL uR ((p.2.1 - j₀) / (r + 1 : ℝ)) - 1) := by
            rw [sider_succ_of_ge_two hr2, mul_sub, mul_one,
              ← slerp_left_mul (norm_curveQuat γ p.1)]
            simp only [uL, uR, ← mul_assoc, mul_inv_cancel₀ h10, one_mul]
          rwa [heq, norm_mul, norm_curveQuat, one_mul]
  filter_upwards [hsider_close (k - 1) 0 δ hδ, hsider_close (k - 1) 1 δ hδ, hlam_bound]
    with p hL hR hlam
  have hk2 : 2 ≤ k - 1 := by omega
  have h10 : curveQuat γ p.1 ≠ 0 := curveQuat_ne_zero γ p.1
  let uL := (curveQuat γ p.1)⁻¹ *
    sider (k - 1) (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) 0 p.2.1
  let uR := (curveQuat γ p.1)⁻¹ *
    sider (k - 1) (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) 1 p.2.1
  have hdist : ∀ a : ℍ, ‖(curveQuat γ p.1)⁻¹ * a - 1‖ = ‖a - curveQuat γ p.1‖ := fun a ↦ by
    have heq : a - curveQuat γ p.1 = curveQuat γ p.1 * ((curveQuat γ p.1)⁻¹ * a - 1) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ h10, one_mul]
    rw [heq, norm_mul, norm_curveQuat, one_mul]
  obtain ⟨_, hO⟩ := hbch (p.2.1 / (k : ℝ)) hlam uL uR
    (by simp [uL, norm_mul, norm_inv, norm_sider, norm_curveQuat])
    (by simp [uR, norm_mul, norm_inv, norm_sider, norm_curveQuat])
    (by rw [hdist]; exact hL) (by rw [hdist]; exact hR)
  have hstep : sider k (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) 0 p.2.1 =
      curveQuat γ p.1 * slerp uL uR (p.2.1 / (k : ℝ)) := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
    have heq : sider (k - 1 + 1)
        (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) 0 p.2.1 =
        slerp (sider (k - 1) (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) 0 p.2.1)
          (sider (k - 1) (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) 1 p.2.1)
          (p.2.1 / ((k - 1 : ℕ) + 1 : ℝ)) := by
      rw [sider_succ_of_ge_two hk2]
      simp only [Int.cast_zero, sub_zero, zero_add]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hk_cast] at heq
    rw [heq, ← slerp_left_mul (norm_curveQuat γ p.1)]
    simp only [uL, uR, ← mul_assoc, mul_inv_cancel₀ h10, one_mul]
  have hshift : siderLocalError γ (k - 1) p.1 (p.2.1 - 1) p.2.2 = unitLog uR := by
    rw [siderLocalError_def]
    congr 2
    have hseq : (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - (p.2.1 - 1)) * p.2.2)) =
        fun m : ℤ ↦ curveQuat γ (p.1 + (((1 + m : ℤ) : ℝ) - p.2.1) * p.2.2) := by
      funext m; congr 1; push_cast; ring
    rw [hseq]
    simpa using sider_shift_index (k - 1)
      (fun m : ℤ ↦ curveQuat γ (p.1 + ((m : ℝ) - p.2.1) * p.2.2)) 1 p.2.1
  rw [siderLocalError_def, hstep, ← mul_assoc, inv_mul_cancel₀ h10, one_mul, hO,
    siderLocalError_def, hshift]

/-- Exact nodal vanishing of SIDER-2 at $\xi \in \{0, 1, 2\}$ for $(s, h)$ near $(s_0, 0)$. -/
theorem eventually_siderLocalError_two_nodal_zero {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) (s₀ : ℝ) :
    ∀ (m : ℕ), m ≤ 2 → ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), siderLocalError γ 2 p.1 (m : ℝ) p.2 = 0 := by
  have hsmall : ∀ j : ℤ, ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0),
      ‖curveQuat γ (p.1 + (j : ℝ) * p.2) - curveQuat γ p.1‖ < 1 / 8 := by
    intro j
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        curveQuat γ (p.1 + (j : ℝ) * p.2) - curveQuat γ p.1) :=
      (hγ.continuous.comp (continuous_fst.add (continuous_const.mul continuous_snd))).sub
        (hγ.continuous.comp continuous_fst)
    exact hcont.continuousAt.norm.eventually_lt continuousAt_const (by norm_num)
  intro m hm
  interval_cases m
  · filter_upwards with p
    have h10 : curveQuat γ p.1 ≠ 0 := by
      intro h; have hn := norm_curveQuat γ p.1; rw [h, norm_zero] at hn; norm_num at hn
    simp [siderLocalError_def, sider_two, sider2_zero, inv_mul_cancel₀ h10]
  · filter_upwards [hsmall (-1), hsmall 1] with p hm1 hp1
    have h10 : curveQuat γ p.1 ≠ 0 := by
      intro h; have hn := norm_curveQuat γ p.1; rw [h, norm_zero] at hn; norm_num at hn
    have hmid : sider 2 (fun j : ℤ ↦ curveQuat γ (p.1 + ((j : ℝ) - 1) * p.2)) 0 1 =
        curveQuat γ p.1 := by
      rw [sider_two, Int.cast_zero, sub_zero, zero_add]
      have hs1 := sider2_one_of_norm_sub_lt
        (norm_curveQuat γ (p.1 + ((0 : ℤ) - 1) * p.2))
        (norm_curveQuat γ (p.1 + ((1 : ℤ) - 1) * p.2))
        (norm_curveQuat γ (p.1 + ((2 : ℤ) - 1) * p.2))
        (by
          simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hm1
          simp only [Int.cast_zero, Int.cast_one, sub_self, zero_mul, add_zero, zero_sub,
            neg_one_mul]
          linarith)
        (by
          simp only [Int.cast_one, one_mul] at hp1
          simp only [Int.cast_one, Int.cast_ofNat, sub_self, zero_mul, add_zero]
          have heq : (2 : ℝ) - 1 = 1 := by norm_num
          rw [heq, one_mul]; linarith)
      simpa using hs1
    rw [siderLocalError_def, Nat.cast_one, hmid, inv_mul_cancel₀ h10, unitLog_one]
  · filter_upwards [hsmall (-2), hsmall (-1)] with p hm2 hm1
    have h10 : curveQuat γ p.1 ≠ 0 := curveQuat_ne_zero γ p.1
    have hne_of_lt : ∀ {a b : ℍ}, ‖a‖ = 1 → ‖b‖ = 1 → ‖b - a‖ < 1 → b ≠ -a := by
      intro a b ha _ hlt h
      rw [h, show -a - a = (-2 : ℝ) • a by rw [neg_smul, two_smul]; abel, norm_smul, ha,
        Real.norm_eq_abs] at hlt
      norm_num at hlt
    let q₀ := curveQuat γ (p.1 + (-2 : ℝ) * p.2)
    let q₁ := curveQuat γ (p.1 + (-1 : ℝ) * p.2)
    let q₂ := curveQuat γ p.1
    have hq₀_q₂ : ‖q₀ - q₂‖ < 1 / 8 := by simpa [q₀, q₂] using hm2
    have hq₁_q₂ : ‖q₁ - q₂‖ < 1 / 8 := by simpa [q₁, q₂] using hm1
    have hq₀_q₁ : ‖q₀ - q₁‖ < 1 / 4 := by
      calc ‖q₀ - q₁‖ = ‖(q₀ - q₂) + (q₂ - q₁)‖ := by congr 1; abel
        _ ≤ ‖q₀ - q₂‖ + ‖q₂ - q₁‖ := norm_add_le _ _
        _ < 1 / 8 + 1 / 8 := by rw [norm_sub_rev q₂ q₁]; linarith
        _ = 1 / 4 := by norm_num
    have hne_b2 : q₂ ≠ -slerp q₀ q₁ 2 := by
      have hb2 : slerp q₀ q₁ 2 = q₁ * q₀⁻¹ * q₁ :=
        slerp_two (norm_curveQuat γ _) (norm_curveQuat γ _)
          (hne_of_lt (norm_curveQuat γ _) (norm_curveQuat γ _)
            (by rw [norm_sub_rev]; linarith))
      have hdist_b : ‖slerp q₀ q₁ 2 - q₂‖ < 3 / 8 := by
        have h1 : ‖slerp q₀ q₁ 2 - q₁‖ = ‖q₁ - q₀‖ := by
          have h00 : q₀ ≠ 0 := curveQuat_ne_zero γ _
          have heq : q₁ * q₀⁻¹ * q₁ - q₁ = q₁ * q₀⁻¹ * (q₁ - q₀) := by
            rw [mul_sub, mul_assoc q₁ q₀⁻¹ q₀, inv_mul_cancel₀ h00, mul_one]
          rw [hb2, heq, norm_mul, norm_mul, norm_inv, norm_curveQuat, norm_curveQuat, inv_one,
            one_mul, one_mul]
        calc ‖slerp q₀ q₁ 2 - q₂‖ = ‖(slerp q₀ q₁ 2 - q₁) + (q₁ - q₂)‖ := by congr 1; abel
          _ ≤ ‖slerp q₀ q₁ 2 - q₁‖ + ‖q₁ - q₂‖ := norm_add_le _ _
          _ < 1 / 4 + 1 / 8 := by rw [h1, norm_sub_rev]; linarith
          _ = 3 / 8 := by norm_num
      have hne1 : slerp q₀ q₁ 2 ≠ -q₂ :=
        hne_of_lt (norm_curveQuat γ _) ((norm_slerp q₀ q₁ 2).trans (norm_curveQuat γ _))
          (by linarith)
      intro h; exact hne1 (by rw [h, neg_neg])
    have hne_outer : q₂ ≠ -slerp q₀ (slerp q₂ q₁ 2) 1 := by
      have ha2 : slerp q₂ q₁ 2 = q₁ * q₂⁻¹ * q₁ :=
        slerp_two (norm_curveQuat γ _) (norm_curveQuat γ _)
          (hne_of_lt (norm_curveQuat γ _) (norm_curveQuat γ _)
            (by linarith))
      have ha2_ne : slerp q₂ q₁ 2 ≠ -q₀ := by
        have hdist_a : ‖slerp q₂ q₁ 2 - q₀‖ < 3 / 8 := by
          have h1 : ‖slerp q₂ q₁ 2 - q₁‖ = ‖q₁ - q₂‖ := by
            have heq : q₁ * q₂⁻¹ * q₁ - q₁ = q₁ * q₂⁻¹ * (q₁ - q₂) := by
              rw [mul_sub, mul_assoc q₁ q₂⁻¹ q₂, inv_mul_cancel₀ h10, mul_one]
            rw [ha2, heq, norm_mul, norm_mul, norm_inv, norm_curveQuat, norm_curveQuat, inv_one,
              one_mul, one_mul]
          calc ‖slerp q₂ q₁ 2 - q₀‖ = ‖(slerp q₂ q₁ 2 - q₁) + (q₁ - q₀)‖ := by congr 1; abel
            _ ≤ ‖slerp q₂ q₁ 2 - q₁‖ + ‖q₁ - q₀‖ := norm_add_le _ _
            _ < 1 / 8 + 1 / 4 := by rw [h1, norm_sub_rev q₁ q₀]; linarith
            _ = 3 / 8 := by norm_num
        exact hne_of_lt (norm_curveQuat γ _) ((norm_slerp q₂ q₁ 2).trans (norm_curveQuat γ _))
          (by linarith)
      rw [slerp_one (norm_curveQuat γ _) ((norm_slerp q₂ q₁ 2).trans (norm_curveQuat γ _)) ha2_ne]
      have hdist_a : ‖slerp q₂ q₁ 2 - q₂‖ < 1 / 4 := by
        have h1 : ‖slerp q₂ q₁ 2 - q₁‖ = ‖q₁ - q₂‖ := by
          have heq : q₁ * q₂⁻¹ * q₁ - q₁ = q₁ * q₂⁻¹ * (q₁ - q₂) := by
            rw [mul_sub, mul_assoc q₁ q₂⁻¹ q₂, inv_mul_cancel₀ h10, mul_one]
          rw [ha2, heq, norm_mul, norm_mul, norm_inv, norm_curveQuat, norm_curveQuat, inv_one,
            one_mul, one_mul]
        calc ‖slerp q₂ q₁ 2 - q₂‖ = ‖(slerp q₂ q₁ 2 - q₁) + (q₁ - q₂)‖ := by congr 1; abel
          _ ≤ ‖slerp q₂ q₁ 2 - q₁‖ + ‖q₁ - q₂‖ := norm_add_le _ _
          _ < 1 / 8 + 1 / 8 := by rw [h1]; linarith
          _ = 1 / 4 := by norm_num
      have hne2 : slerp q₂ q₁ 2 ≠ -q₂ :=
        hne_of_lt (norm_curveQuat γ _) ((norm_slerp q₂ q₁ 2).trans (norm_curveQuat γ _))
          (by linarith)
      intro h
      exact hne2 ((congrArg Neg.neg h).trans (neg_neg _)).symm
    have hright : sider 2 (fun j : ℤ ↦ curveQuat γ (p.1 + ((j : ℝ) - 2) * p.2)) 0 2 =
        curveQuat γ p.1 := by
      rw [sider_two, Int.cast_zero, sub_zero, zero_add]
      have hs2 := sider2_two (norm_curveQuat γ _) (norm_curveQuat γ _) hne_b2 hne_outer
      convert hs2 using 3 <;> (push_cast; ring)
    rw [siderLocalError_def, Nat.cast_ofNat, hright, inv_mul_cancel₀ h10, unitLog_one]

end SiderLocalErrorSection

end Papers.arxiv_2606_12833
