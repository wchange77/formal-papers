module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2407_14993.OdeFlow
public import Papers.arxiv_2407_14993.Reduction

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Papers.arxiv_2407_14993.ChainRule

/-!
# Deterministic Lower Bounds and Varying-Timestep Identifiability in the Stubble Model

Formalizes under standard Lean axioms the deterministic lower bounds and varying-timestep
identifiability in the stubble model (`arXiv:2407.14993v1`, Section 3.3 and Appendix C.1):
periodic diffeomorphism perturbations (`stubble_deterministic_details`, `stubble_deterministic`),
sharp `β = 1` bound and `L 0`-scaling refutation (`norm_sub_le_of_odeFlow_eq_at_dt`,
`not_stubble_deterministic_details_unscaled`), and Kronecker-density identifiability
(`eq_of_odeFlow_eq_two_irrational`, `stubble_vary_timestep`).

## Source correspondence
* Theorem C.1 (`\label{thm:stubble:deterministic:details}`, `sec_app_stubble.tex`, lines 7–24) —
  `stubble_deterministic_details`, `norm_sub_le_of_odeFlow_eq_at_dt`,
  `not_stubble_deterministic_details_unscaled`.
* Theorem 3.6 (`\label{thm:stubble:deterministic}`, `sec_stubble.tex`, lines 159–176) —
  `stubble_deterministic`.
* Proposition 3.8 (`\label{stubble:propo:varytimestep}`, `sec_stubble.tex`, lines 205–215) —
  `eq_of_odeFlow_eq_two_irrational`, `stubble_vary_timestep`,
  `stubble_vary_timestep_odeSmoothClass`.

## Formalization Notes
Theorem C.1 (`sec_app_stubble.tex`, line 11) omits dividing by `L_0` in
`L := c_β min{1, L_0, …, L_ℓ, L_β}`, whereas `f_1(x) = (2 / 3) L_0 s(x)` (lines 45, 69) scales
higher derivatives and the `β`-Hölder seminorm by `(2 / 3) L_0`; `norm_sub_le_of_odeFlow_eq_at_dt`
gives `‖f_0(x_0) - f_1(x_0)‖ ≤ 2 L_β L_0 dt` (`d = 1, β = 1`), refuting the un-divided bound
(`not_stubble_deterministic_details_unscaled`). Dividing by `L_0` repairs Theorem C.1; Theorem 3.6
(`stubble_deterministic`) is unchanged.
-/

public section
namespace Papers.arxiv_2407_14993
noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Coordinate lifting and Lebesgue pushforward on `unitCube d` -/
private def firstCoordCLM {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearMap := { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x.ofLp ⟨0, hd⟩)
                   map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp continuous_id))
private lemma smul_comp_firstCoord_mem_holderSeminormClass {d : ℕ} (hd : 0 < d) {γ a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) {s : ℝ → ℝ} (hs_cd : ContDiff ℝ ∞ s)
    (hs_mem : (fun w : EuclideanSpace ℝ (Fin 1) ↦ s (w.ofLp 0)) ∈ holderSeminormClass 1 γ M) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ a * s (x.ofLp ⟨0, hd⟩)) ∈
      holderSeminormClass d γ (a * M) := by
  let F₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ s (w.ofLp 0); let π := firstCoordCLM hd
  have hπ_le : ∀ x, ‖π x‖ ≤ ‖x‖ := fun x ↦ by
    have hn : ‖π x‖ = |coordProj ⟨0, hd⟩ x| := by
      rw [EuclideanSpace.norm_eq]; simp [π, firstCoordCLM, Real.sqrt_sq_eq_abs]
    exact hn ▸ abs_coordProj_le ⟨0, hd⟩ x
  have hF₁_cd : ContDiff ℝ ∞ F₁ :=
    hs_cd.comp ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff)
  have hπ_sub : ∀ x y, ‖π x - π y‖ ≤ ‖x - y‖ := fun x y ↦ by rw [← map_sub]; exact hπ_le (x - y)
  by_cases hγ0 : γ ≤ 0
  · simp only [holderSeminormClass_def, hγ0, ↓reduceIte, Set.mem_ofPred_eq] at hs_mem ⊢
    exact fun x ↦ by
      rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left (hs_mem (π x)) ha.le
  · have hγ_pos : 0 < γ := not_le.mp hγ0
    by_cases hγ1 : γ ≤ 1
    · rw [mem_holderSeminormClass_of_mem_Ioc ⟨hγ_pos, hγ1⟩] at hs_mem ⊢
      intro x y; rw [← mul_sub, abs_mul, abs_of_pos ha, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hs_mem (π x) (π y)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hπ_sub x y) hγ_pos.le) hM)) ha.le
    · have hγ_gt : 1 < γ := not_le.mp hγ1; let ℓ := strictFloorNat γ
      rw [mem_holderSeminormClass_of_one_lt hγ_gt] at hs_mem ⊢
      have hcomp_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ a * F₁ (π x)) :=
        contDiff_const.mul (hF₁_cd.comp π.contDiff)
      refine ⟨isTimesDifferentiable_of_contDiff_top hcomp_cd ℓ, fun x y ↦ ?_⟩
      have hiter : ∀ z, iteratedFDeriv ℝ ℓ (fun w : EuclideanSpace ℝ (Fin d) ↦ a * F₁ (π w)) z =
          a • ((iteratedFDeriv ℝ ℓ F₁ (π z)).compContinuousLinearMap fun _ ↦ π) := fun z ↦ by
        change iteratedFDeriv ℝ ℓ (a • (F₁ ∘ π)) z = _
        rw [iteratedFDeriv_const_smul_apply ((hF₁_cd.comp π.contDiff).contDiffAt.of_le (by simp)),
          π.iteratedFDeriv_comp_right (hF₁_cd.of_le (by simp)) z le_rfl]
      change ‖iteratedFDeriv ℝ ℓ (fun w : EuclideanSpace ℝ (Fin d) ↦ a * F₁ (π w)) x -
          iteratedFDeriv ℝ ℓ (fun w : EuclideanSpace ℝ (Fin d) ↦ a * F₁ (π w)) y‖ ≤ _
      rw [hiter x, hiter y, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      have hsub_clm : (iteratedFDeriv ℝ ℓ F₁ (π x)).compContinuousLinearMap (fun _ ↦ π) -
            (iteratedFDeriv ℝ ℓ F₁ (π y)).compContinuousLinearMap (fun _ ↦ π) =
          (iteratedFDeriv ℝ ℓ F₁ (π x) - iteratedFDeriv ℝ ℓ F₁ (π y)).compContinuousLinearMap
            (fun _ ↦ π) := by ext v; rfl
      have hprod_le : (∏ _ : Fin ℓ, ‖π‖) ≤ 1 := by
        simpa using pow_le_one₀ (norm_nonneg π)
          (π.opNorm_le_bound zero_le_one fun z ↦ by simpa using hπ_le z)
      have hnorm_comp : ‖(iteratedFDeriv ℝ ℓ F₁ (π x)).compContinuousLinearMap (fun _ ↦ π) -
            (iteratedFDeriv ℝ ℓ F₁ (π y)).compContinuousLinearMap (fun _ ↦ π)‖ ≤
          ‖iteratedFDeriv ℝ ℓ F₁ (π x) - iteratedFDeriv ℝ ℓ F₁ (π y)‖ := by
        rw [hsub_clm]
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          ((mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)).trans_eq (mul_one _))
      exact hnorm_comp.trans ((hs_mem.2 (π x) (π y)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hπ_sub x y) (sub_strictFloorNat_pos hγ_pos).le) hM))
private lemma liftFirstCoord_mem_odeSmoothClass {d : ℕ} (hd : 0 < d) {β a : ℝ} (hβ : 0 < β)
    (ha : 0 < a) {L L_s : Fin (strictFloorNat β + 1) → ℝ} {Lβ Lβ_s : ℝ}
    (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ) (hLs : ∀ k, 0 ≤ L_s k) (hLβs : 0 ≤ Lβ_s)
    {s : ℝ → ℝ} (hs_cd : ContDiff ℝ ∞ s)
    (hs_mem : (fun w : EuclideanSpace ℝ (Fin 1) ↦ s (w.ofLp 0)) ∈ holderClassScalar 1 β L_s Lβ_s)
    (hs0 : ∀ u, |a * s u| ≤ L 0) (hsk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → a * L_s k ≤ L k)
    (hsβ : a * Lβ_s ≤ Lβ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (a * s (x.ofLp ⟨0, hd⟩)) • basisVec ⟨0, hd⟩) ∈
      odeSmoothClass d β L Lβ := by
  rw [mem_odeSmoothClass_iff]; intro j
  by_cases hj : j = ⟨0, hd⟩
  · subst hj
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((a * s (x.ofLp ⟨0, hd⟩)) • basisVec ⟨0, hd⟩).ofLp ⟨0, hd⟩) = fun x ↦ a * s (x.ofLp ⟨0, hd⟩)
      by ext x; simp [basisVec_ofLp], mem_holderClassScalar_iff]
    rcases mem_holderClassScalar_iff.mp hs_mem with ⟨hβ_mem, hk_mem⟩
    refine ⟨holderSeminormClass_mono hsβ
      (smul_comp_firstCoord_mem_holderSeminormClass hd ha hLβs hs_cd hβ_mem), fun k ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hkne
    · rw [Fin.val_zero, Nat.cast_zero, mem_holderSeminormClass_zero_iff]
      exact fun x ↦ hs0 (x.ofLp ⟨0, hd⟩)
    · exact holderSeminormClass_mono (hsk k hkne)
        (smul_comp_firstCoord_mem_holderSeminormClass hd ha (hLs k) hs_cd (hk_mem k))
  · rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((a * s (x.ofLp ⟨0, hd⟩)) • basisVec ⟨0, hd⟩).ofLp j) = fun _ ↦ 0 by
      ext x; simp [basisVec_ofLp, hj]]
    exact const_mem_holderClassScalar hβ (by simpa using hL 0) hL hLβ

private lemma map_firstCoord_restrict_unitCube {d : ℕ} (hd : 0 < d) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨0, hd⟩)
      (volume.restrict (unitCube d)) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i₀) :=
    (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable
  ext S hS
  rw [Measure.map_apply hmeas hS, Measure.restrict_apply (hS.preimage hmeas),
    Measure.restrict_apply hS]
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i₀) ⁻¹' S ∩ unitCube d =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi Set.univ (fun i : Fin d ↦
        if i = i₀ then S ∩ Set.Icc (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, mem_unitCube_iff, Set.mem_pi,
      Set.mem_univ, forall_true_left]
    refine ⟨fun ⟨hxS, hcube⟩ i ↦ ?_, fun h ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · split_ifs with hi; · subst hi; exact ⟨hxS, hcube _⟩
      · exact hcube i
    · have h0 := h i₀; simp only [↓reduceIte] at h0; exact h0.1
    · have hi := h i; split_ifs at hi <;> [exact hi.2; exact hi]
  have hpi_meas : MeasurableSet (Set.pi Set.univ (fun i : Fin d ↦
      if i = i₀ then S ∩ Set.Icc (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun i ↦ by
      split_ifs <;> [exact hS.inter measurableSet_Icc; exact measurableSet_Icc]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hpi_meas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : ∏ x ∈ Finset.univ.erase i₀,
      volume (if x = i₀ then S ∩ Set.Icc (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [Finset.ne_of_mem_erase hi, Real.volume_Icc]
  simp [hrest]

private lemma euclideanLpLoss_liftFirstCoord_eq {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p)
    {Δ : ℝ → ℝ} (hΔ_cont : Continuous Δ)
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ x, f₀ x - f₁ x = Δ (x.ofLp ⟨0, hd⟩) • basisVec ⟨0, hd⟩) :
    euclideanLpLoss (unitCube d) p f₀ f₁ =
      (ENNReal.ofReal (∫ u in (0 : ℝ)..1, |Δ u| ^ p)) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcoord_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨0, hd⟩) :=
    (EuclideanSpace.proj ⟨0, hd⟩ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ f₀ x - f₁ x) := by
    rw [funext hdiff]; exact (hΔ_cont.comp hcoord_cont).smul continuous_const
  rw [euclideanLpLoss_def, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top hf_cont.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le,
    eLpNorm'_eq_lintegral_eNorm]
  congr 1
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖f₀ x - f₁ x‖ₑ ^ p = ENNReal.ofReal (|Δ (x.ofLp ⟨0, hd⟩)| ^ p) := fun x ↦ by
    rw [hdiff x, eNorm_smul, show ‖basisVec (⟨0, hd⟩ : Fin d)‖ₑ = 1 by
      rw [← ofReal_norm, norm_basisVec, ENNReal.ofReal_one], mul_one,
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  simp_rw [hnorm_eq]
  have hφ_cont : Continuous (fun u : ℝ ↦ |Δ u| ^ p) :=
    hΔ_cont.abs.rpow_const fun _ ↦ Or.inr hp_pos.le
  rw [← lintegral_map (f := fun u ↦ ENNReal.ofReal (|Δ u| ^ p))
      (ENNReal.measurable_ofReal.comp hφ_cont.measurable) hcoord_cont.measurable,
    map_firstCoord_restrict_unitCube hd,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hφ_cont.integrableOn_Icc
      (Filter.Eventually.of_forall fun u ↦ Real.rpow_nonneg (abs_nonneg _) p),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma deriv_periodic_perturbation {β Lscale r z : ℝ} (hr_pos : 0 < r) (y : ℝ) :
    deriv (fun x ↦ x + Lscale * r ^ (β + 1) * periodicStdKernel ((x - z) / r)) y =
      1 + Lscale * r ^ β * deriv periodicStdKernel ((y - z) / r) := by
  have haff : HasDerivAt (fun w : ℝ ↦ (w - z) / r) r⁻¹ y := by
    simpa [div_eq_inv_mul] using ((hasDerivAt_id y).sub_const z).div_const r
  have hK : HasDerivAt (fun w : ℝ ↦ periodicStdKernel ((w - z) / r))
      (deriv periodicStdKernel ((y - z) / r) * r⁻¹) y :=
    (contDiff_periodicStdKernel.differentiable (by simp) _).hasDerivAt.comp y haff
  have hg_at : HasDerivAt (fun x ↦ x + Lscale * r ^ (β + 1) * periodicStdKernel ((x - z) / r))
      (1 + Lscale * r ^ (β + 1) * (deriv periodicStdKernel ((y - z) / r) * r⁻¹)) y :=
    (hasDerivAt_id y).add (hK.const_mul (Lscale * r ^ (β + 1)))
  rw [hg_at.deriv]
  have hrβ : r ^ (β + 1) * r⁻¹ = r ^ β := by
    rw [Real.rpow_add hr_pos, Real.rpow_one, mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
  linear_combination Lscale * deriv periodicStdKernel ((y - z) / r) * hrβ

private lemma integral_periodic_diffeo_rpow_ge {p β Lscale r z : ℝ}
    (hp : 1 ≤ p) (hLscale : 0 < Lscale) (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hg_deriv_bounds : ∀ y : ℝ,
      (1 / 2 : ℝ) ≤ deriv (fun x ↦ x + Lscale * r ^ (β + 1) * periodicStdKernel ((x - z) / r)) y) :
    let g : ℝ → ℝ := fun x ↦ x + Lscale * r ^ (β + 1) * periodicStdKernel ((x - z) / r)
    let s : ℝ → ℝ := fun u ↦ deriv g (globalSmoothInv g u)
    (1 / 4 : ℝ) * (Lscale * r ^ β) ^ p * (∫ w in (0 : ℝ)..1, |deriv periodicStdKernel w| ^ p) ≤
      ∫ u in (0 : ℝ)..1, |1 - s u| ^ p := by
  intro g s
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases hr with ⟨hr_pos, hr_half⟩
  have hg_cd : ContDiff ℝ ∞ g := contDiff_id.add (contDiff_const.mul
    (contDiff_periodicStdKernel.comp ((contDiff_id.sub contDiff_const).div_const r)))
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
  have hc₁ : (0 : ℝ) < 1 / 2 := by norm_num
  have hs_cd : ContDiff ℝ ∞ s :=
    (hg_cd.deriv' (n := ∞)).comp (contDiff_globalSmoothInv hg_cd hc₁ hg_deriv_bounds)
  let F : ℝ → ℝ := fun u ↦ |1 - s u| ^ p
  have hF_cont : Continuous F :=
    (continuous_const.sub hs_cd.continuous).abs.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hg_shift : ∀ y : ℝ, g (y + r) = g y + r := fun y ↦ by
    have harg : (y + r - z) / r = (y - z) / r + (1 : ℤ) := by
      push_cast; field_simp [hr_pos.ne']; ring
    dsimp [g]; rw [harg, periodicStdKernel_add_intCast]; ring
  have hg_deriv_per : Function.Periodic (deriv g) r := fun y ↦ by
    have hfun := congrArg (fun φ ↦ deriv φ y) (funext hg_shift)
    linarith [hfun, deriv_comp_add_const g r y, deriv_add_const (f := g) (x := y) r]
  have hF_per : Function.Periodic F r := fun u ↦ by
    have hgInv : globalSmoothInv g (u + r) = globalSmoothInv g u + r := by
      have h1 : g (globalSmoothInv g u + r) = u + r := by
        rw [hg_shift, apply_globalSmoothInv hg_diff hc₁ hg_deriv_bounds]
      have h2 := congrArg (globalSmoothInv g) h1
      rwa [globalSmoothInv_apply hg_diff hc₁ hg_deriv_bounds, eq_comm] at h2
    dsimp [F, s]; rw [hgInv, hg_deriv_per (globalSmoothInv g u)]
  let N : ℕ := ⌊1 / r⌋₊
  have h2_le_inv : 2 ≤ 1 / r := (le_div_iff₀ hr_pos).mpr (by linarith)
  have hNr_le : (N : ℝ) * r ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hr_pos.le).trans_eq
      (one_div_mul_cancel hr_pos.ne')
  have hNr_ge : (1 / 2 : ℝ) ≤ (N : ℝ) * r := by
    have hN_ge : (1 / r) / 2 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one (1 / r)]
    exact (show (1 / 2 : ℝ) = ((1 / r) / 2) * r by field_simp [hr_pos.ne']).symm ▸
      mul_le_mul_of_nonneg_right hN_ge hr_pos.le
  have hsub_int : ∫ u in (0 : ℝ)..((N : ℝ) * r), F u ≤ ∫ u in (0 : ℝ)..1, F u :=
    intervalIntegral.integral_mono_interval (by positivity) (by positivity) hNr_le
      (Filter.Eventually.of_forall fun u ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (hF_cont.intervalIntegrable (μ := volume) _ _)
  have hsum_per : ∫ u in (0 : ℝ)..((N : ℝ) * r), F u = (N : ℝ) * ∫ u in z..(z + r), F u := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) * r) (n := N) (μ := volume) (f := F)
      (fun k _ ↦ hF_cont.intervalIntegrable (μ := volume) _ _)
    have heach : ∀ k : ℕ, ∫ u in ((k : ℝ) * r)..(((k + 1 : ℕ) : ℝ) * r), F u =
        ∫ u in z..(z + r), F u := fun k ↦ by
      rw [show ((k + 1 : ℕ) : ℝ) * r = (k : ℝ) * r + r by push_cast; ring]
      exact hF_per.intervalIntegral_add_eq ((k : ℝ) * r) z
    rw [show ((0 : ℕ) : ℝ) * r = 0 by simp] at hadj
    exact hadj.symm.trans (by
      rw [Finset.sum_congr rfl fun k _ ↦ heach k, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul])
  have hgz0 : g z = z := by
    dsimp [g]; rw [sub_self, zero_div, show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num,
      periodicStdKernel_intCast, mul_zero, add_zero]
  let φ : ℝ → ℝ := fun w ↦ g (z + r * w)
  let φ' : ℝ → ℝ := fun w ↦ deriv g (z + r * w) * r
  have hφ_deriv : ∀ w : ℝ, HasDerivAt φ (φ' w) w := fun w ↦ by
    have haff : HasDerivAt (fun t : ℝ ↦ z + r * t) r w := by
      simpa using ((hasDerivAt_id w).const_mul r).const_add z
    simpa [φ, φ', Function.comp_def] using (hg_diff (z + r * w)).hasDerivAt.comp w haff
  have hφ'_cont : Continuous φ' := ((hg_cd.deriv' (n := ∞)).continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id))).mul continuous_const
  have hsubst : ∫ u in z..(z + r), F u = ∫ w in (0 : ℝ)..1, F (φ w) * φ' w := by
    have hc := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
      (f := φ) (f' := φ') (g := F) (fun w _ ↦ hφ_deriv w) hφ'_cont.continuousOn hF_cont
    rw [show φ 0 = z by simp [φ, hgz0], show φ 1 = z + r by simp [φ, hg_shift z, hgz0]] at hc
    exact hc.symm
  have hFφ : ∀ w : ℝ, F (φ w) = (Lscale * r ^ β) ^ p * |deriv periodicStdKernel w| ^ p := fun w ↦ by
    dsimp [F, s, φ]
    rw [globalSmoothInv_apply hg_diff hc₁ hg_deriv_bounds (z + r * w),
      deriv_periodic_perturbation hr_pos (z + r * w), show (z + r * w - z) / r = w by
        field_simp [hr_pos.ne']; ring,
      show 1 - (1 + Lscale * r ^ β * deriv periodicStdKernel w) =
        -(Lscale * r ^ β * deriv periodicStdKernel w) by ring, abs_neg, abs_mul,
      abs_of_pos (mul_pos hLscale (Real.rpow_pos_of_pos hr_pos β)),
      Real.mul_rpow (mul_nonneg hLscale.le (Real.rpow_nonneg hr_pos.le β)) (abs_nonneg _)]
  have hd1_cont : Continuous (deriv periodicStdKernel) := by
    rw [← iteratedDeriv_one]; exact contDiff_periodicStdKernel.continuous_iteratedDeriv 1 (by simp)
  have hK_cont : Continuous (fun w : ℝ ↦ |deriv periodicStdKernel w| ^ p) :=
    hd1_cont.abs.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hone_period : (1 / 2 : ℝ) * r * (Lscale * r ^ β) ^ p *
      (∫ w in (0 : ℝ)..1, |deriv periodicStdKernel w| ^ p) ≤ ∫ u in z..(z + r), F u := by
    rw [hsubst]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hK_cont.const_mul ((1 / 2 : ℝ) * r * (Lscale * r ^ β) ^ p)).intervalIntegrable
        (μ := volume) 0 1)
      (((hF_cont.comp (hg_cd.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).mul
        hφ'_cont).intervalIntegrable (μ := volume) 0 1) fun w _ ↦ by
        change (1 / 2 : ℝ) * r * (Lscale * r ^ β) ^ p * |deriv periodicStdKernel w| ^ p ≤
          F (φ w) * φ' w
        rw [hFφ w]
        have hφ'_ge : (1 / 2 : ℝ) * r ≤ φ' w :=
          mul_le_mul_of_nonneg_right (hg_deriv_bounds (z + r * w)) hr_pos.le
        have hnn : 0 ≤ (Lscale * r ^ β) ^ p * |deriv periodicStdKernel w| ^ p :=
          mul_nonneg (Real.rpow_nonneg (by positivity) p) (Real.rpow_nonneg (abs_nonneg _) p)
        exact (by ring : (1 / 2 : ℝ) * r * (Lscale * r ^ β) ^ p * |deriv periodicStdKernel w| ^ p =
          ((Lscale * r ^ β) ^ p * |deriv periodicStdKernel w| ^ p) * ((1 / 2 : ℝ) * r)).trans_le
          (mul_le_mul_of_nonneg_left hφ'_ge hnn)
    simpa [intervalIntegral.integral_const_mul, mul_assoc] using hmono
  have hIntK_nn : 0 ≤ ∫ w in (0 : ℝ)..1, |deriv periodicStdKernel w| ^ p :=
    (integral_rpow_abs_deriv_periodicStdKernel_pos hp).le
  have h1 : (1 / 4 : ℝ) ≤ (N : ℝ) * r * (1 / 2 : ℝ) := by linarith
  exact ((by ring : (1 / 4 : ℝ) * (Lscale * r ^ β) ^ p *
      (∫ w in (0 : ℝ)..1, |deriv periodicStdKernel w| ^ p) = (1 / 4 : ℝ) *
      ((Lscale * r ^ β) ^ p * ∫ w in (0 : ℝ)..1, |deriv periodicStdKernel w| ^ p)).trans_le
    (mul_le_mul_of_nonneg_right h1
      (mul_nonneg (Real.rpow_nonneg (by positivity) p) hIntK_nn))).trans
    (((by ring : ((N : ℝ) * r * (1 / 2 : ℝ)) *
      ((Lscale * r ^ β) ^ p * ∫ w in (0 : ℝ)..1, |deriv periodicStdKernel w| ^ p) =
      (N : ℝ) * ((1 / 2 : ℝ) * r * (Lscale * r ^ β) ^ p *
        ∫ w in (0 : ℝ)..1, |deriv periodicStdKernel w| ^ p)).trans_le
      (mul_le_mul_of_nonneg_left hone_period (Nat.cast_nonneg N))).trans
      (hsum_per.symm.trans_le hsub_int))

/-! ### 2. Detailed deterministic stubble lower bound and `L 0`-scaling counterexample -/

/-- Detailed deterministic lower bound for equidistant observations in the stubble model: for
`0 < d`, `1 ≤ β`, positive smoothness bounds `L` and `Lβ`, and `1 ≤ p`, there exist universal
`c₀ > 0`, `c_scale, c_pt > 0` depending only on `β`, and `c_lp > 0` depending only on `d, β, p`
such that for `Lscale = c_scale * min 1 (min (inf_k (L k / L 0)) (Lβ / L 0))`, every
`dt ∈ (0, c₀ * (L 0)⁻¹]`, and every `x₀ ∈ ℝ^d`, some `f₀, f₁ ∈ odeSmoothClass d β L Lβ` have
matching ODE flows at all `i * dt` (`i : ℤ`) with `dt ^ β` separation at `x₀` and in `L^p`. -/
theorem stubble_deterministic_details :
    ∃ c₀ > (0 : ℝ), ∀ {β : ℝ}, 1 ≤ β →
      ∃ c_scale > (0 : ℝ), ∃ c_pt > (0 : ℝ), ∀ {d : ℕ}, 0 < d → ∀ {p : ℝ}, 1 ≤ p →
        ∃ c_lp > (0 : ℝ), ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ},
          (∀ k, 0 < L k) → 0 < Lβ →
          let Lmin : ℝ := min 1
            (min (Finset.univ.inf' Finset.univ_nonempty fun k ↦ L k / L 0) (Lβ / L 0))
          let Lscale : ℝ := c_scale * Lmin
          ∀ {dt : ℝ}, dt ∈ Set.Ioc 0 (c₀ * (L 0)⁻¹) → ∀ x₀ : EuclideanSpace ℝ (Fin d),
            ∃ f₀ ∈ odeSmoothClass d β L Lβ, ∃ f₁ ∈ odeSmoothClass d β L Lβ,
              (∀ (i : ℤ) (x : EuclideanSpace ℝ (Fin d)),
                odeFlow f₀ x ((i : ℝ) * dt) = odeFlow f₁ x ((i : ℝ) * dt)) ∧
              c_pt * Lscale * (L 0) ^ (β + 1) * dt ^ β ≤ ‖f₀ x₀ - f₁ x₀‖ ∧
              ENNReal.ofReal (c_lp * Lscale * (L 0) ^ (β + 1) * dt ^ β) ≤
                euclideanLpLoss (unitCube d) p f₀ f₁ := by
  refine ⟨3 / 4, by norm_num, fun {β} hβ ↦ ?_⟩
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let ℓ := strictFloorNat β
  obtain ⟨Ckern, hCkern_pos, hCkern⟩ := exists_bound_iteratedDeriv_periodicStdKernel (ℓ + 1)
  obtain ⟨LK, hLK_pos, hLK_mem⟩ := exists_periodicStdKernel_mem_holderSeminormClass hβ
  obtain ⟨C_chain, hCchain_pos, hchain⟩ := chain_remainder_mem_holderClassScalar hβ (g₀ := 2)
    (r₀ := 1) (by norm_num) zero_lt_one hCkern_pos.le
  let c_scale : ℝ := min (1 / (2 * Ckern)) (min (3 / (2 * C_chain)) (3 / (2 * C_chain * LK)))
  have hc_scale_pos : 0 < c_scale := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let c_pt : ℝ := deriv periodicStdKernel (1 / 4) * (2 / 3 : ℝ) ^ (β + 1)
  have hc_pt_pos : 0 < c_pt :=
    mul_pos deriv_periodicStdKernel_one_fourth_pos (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨c_scale, hc_scale_pos, c_pt, hc_pt_pos, fun {d} hd {p} hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let IK : ℝ := ∫ w in (0 : ℝ)..1, |deriv periodicStdKernel w| ^ p
  have hIK_pos : 0 < IK := integral_rpow_abs_deriv_periodicStdKernel_pos hp
  let c_lp : ℝ := ((1 / 4 : ℝ) * IK) ^ (1 / p) * (2 / 3 : ℝ) ^ (β + 1)
  have hc_lp_pos : 0 < c_lp :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨c_lp, hc_lp_pos, fun {L} {Lβ} hL hLβ {dt} hdt x₀ ↦ ?_⟩
  let Lmin : ℝ := min 1 (min (Finset.univ.inf' Finset.univ_nonempty fun k ↦ L k / L 0) (Lβ / L 0))
  let Lscale : ℝ := c_scale * Lmin
  have hL0 : 0 < L 0 := hL 0
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ (hL k).le
  have hLmin_pos : 0 < Lmin := lt_min zero_lt_one (lt_min
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ div_pos (hL k) hL0) (div_pos hLβ hL0))
  have hLscale_pos : 0 < Lscale := mul_pos hc_scale_pos hLmin_pos
  have hLscale_le : Lscale ≤ c_scale := mul_le_of_le_one_right hc_scale_pos.le (min_le_left _ _)
  let r : ℝ := (2 / 3 : ℝ) * L 0 * dt
  have hr_pos : 0 < r := by have := hdt.1; positivity
  have hr_half : r ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hdt.2 (by positivity : 0 ≤ (2 / 3 : ℝ) * L 0)).trans_eq
      (by field_simp [hL0.ne']; ring)
  have hr_one : r ≤ 1 := hr_half.trans (by norm_num)
  let z : ℝ := x₀.ofLp ⟨0, hd⟩ - r / 4 - Lscale * r ^ (β + 1) * periodicStdKernel (1 / 4)
  let g : ℝ → ℝ := fun y ↦ y + Lscale * r ^ (β + 1) * periodicStdKernel ((y - z) / r)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_id.add (contDiff_const.mul
    (contDiff_periodicStdKernel.comp ((contDiff_id.sub contDiff_const).div_const r)))
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
  have hg_deriv_half : ∀ y : ℝ, (1 / 2 : ℝ) ≤ deriv g y ∧ deriv g y ≤ 3 / 2 := fun y ↦ by
    rw [deriv_periodic_perturbation hr_pos y]
    have hKd : |deriv periodicStdKernel ((y - z) / r)| ≤ Ckern := by
      simpa using hCkern 1 (Nat.succ_pos ℓ) ((y - z) / r)
    have hrβ_le1 : r ^ β ≤ 1 := Real.rpow_le_one hr_pos.le hr_one hβ_pos.le
    have habs : |Lscale * r ^ β * deriv periodicStdKernel ((y - z) / r)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (mul_pos hLscale_pos (Real.rpow_pos_of_pos hr_pos β))]
      exact ((mul_le_mul (mul_le_mul hLscale_le hrβ_le1 (by positivity) hc_scale_pos.le) hKd
        (abs_nonneg _) (by positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le_one) hCkern_pos.le)).trans_eq
        (by field_simp [hCkern_pos.ne'])
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  let s : ℝ → ℝ := fun u ↦ deriv g (globalSmoothInv g u)
  have hs_cd : ContDiff ℝ ∞ s := (hg_cd.deriv' (n := ∞)).comp
    (contDiff_globalSmoothInv hg_cd (by norm_num : (0 : ℝ) < 1 / 2) fun y ↦ (hg_deriv_half y).1)
  have hs_holder := hchain periodicStdKernel_nonneg contDiff_periodicStdKernel hLK_pos hLK_mem
    hCkern z hLscale_pos ⟨hr_pos, hr_one⟩
    fun y ↦ ⟨by linarith [(hg_deriv_half y).1], by linarith [(hg_deriv_half y).2]⟩
  let a : ℝ := (2 / 3 : ℝ) * L 0
  have ha_pos : 0 < a := by positivity
  let f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ ↦ a • basisVec ⟨0, hd⟩
  let f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (a * s (x.ofLp ⟨0, hd⟩)) • basisVec ⟨0, hd⟩
  have hf₀_mem : f₀ ∈ odeSmoothClass d β L Lβ := by
    refine const_mem_odeSmoothClass hβ_pos (fun j ↦ ?_) hL_nn hLβ.le
    by_cases hj : j = ⟨0, hd⟩
    · subst hj; simp [a, basisVec_ofLp, abs_of_pos ha_pos]; linarith
    · simp [basisVec_ofLp, hj, hL0.le]
  have hf₁_mem : f₁ ∈ odeSmoothClass d β L Lβ := by
    refine liftFirstCoord_mem_odeSmoothClass hd hβ_pos ha_pos hL_nn hLβ.le
      (fun k ↦ by split_ifs <;> positivity) (by positivity) hs_cd hs_holder
      (fun u ↦ ?_) (fun k hkne ↦ ?_) ?_
    · have hsu := hg_deriv_half (globalSmoothInv g u)
      rw [abs_mul, abs_of_pos ha_pos, abs_of_pos (by dsimp [s]; linarith [hsu.1])]
      dsimp [a, s]; nlinarith [hsu.2, hL0]
    · simp only [hkne, ↓reduceIte]
      have hk_lt : (k.1 : ℝ) < β := lt_of_le_of_lt
        (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (strictFloorNat_lt_self hβ_pos)
      have hrk_le1 : r ^ (β - (k.1 : ℝ)) ≤ 1 :=
        Real.rpow_le_one hr_pos.le hr_one (sub_pos.mpr hk_lt).le
      have hLmin_k : L 0 * Lmin ≤ L k :=
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
          ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ k)))) hL0.le).trans_eq
          (mul_div_cancel₀ _ hL0.ne')
      have hcs : c_scale ≤ 3 / (2 * C_chain) := (min_le_right _ _).trans (min_le_left _ _)
      exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrk_le1 (by positivity))
        ha_pos.le).trans_eq (by dsimp [a, Lscale]; ring : a * (C_chain * Lscale * 1) =
          ((2 / 3 : ℝ) * C_chain * c_scale) * (L 0 * Lmin))).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hcs (by positivity)) hLmin_k
          (by positivity) (by positivity)).trans_eq (by field_simp [hCchain_pos.ne']))
    · have hLmin_β : L 0 * Lmin ≤ Lβ :=
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hL0.le).trans_eq
          (mul_div_cancel₀ _ hL0.ne')
      have hcs : c_scale ≤ 3 / (2 * C_chain * LK) := (min_le_right _ _).trans (min_le_right _ _)
      exact (by dsimp [a, Lscale]; ring : a * (C_chain * Lscale * LK) =
        ((2 / 3 : ℝ) * C_chain * LK * c_scale) * (L 0 * Lmin)).trans_le
        ((mul_le_mul (mul_le_mul_of_nonneg_left hcs (by positivity)) hLmin_β
          (by positivity) (by positivity)).trans_eq
          (by field_simp [hCchain_pos.ne', hLK_pos.ne']))
  have hr_pow : a * r ^ β = (2 / 3 : ℝ) ^ (β + 1) * (L 0) ^ (β + 1) * dt ^ β := by
    have hr_split : r ^ β = (2 / 3 : ℝ) ^ β * (L 0) ^ β * dt ^ β := by
      dsimp [r]; rw [Real.mul_rpow (by positivity) hdt.1.le, Real.mul_rpow (by norm_num) hL0.le]
    rw [hr_split]; dsimp [a]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 3), Real.rpow_one,
      Real.rpow_add hL0, Real.rpow_one]; ring
  refine ⟨f₀, hf₀_mem, f₁, hf₁_mem, ?_, ?_, ?_⟩
  · intro i x
    rw [odeFlow_const]
    let x0c := x.ofLp ⟨0, hd⟩
    let y0 := globalSmoothInv g x0c
    have hgy0 : g y0 = x0c :=
      apply_globalSmoothInv hg_diff (by norm_num : (0 : ℝ) < 1 / 2) (fun y ↦ (hg_deriv_half y).1) _
    let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ x + (g (y0 + a * t) - x0c) • basisVec ⟨0, hd⟩
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (f₁ (γ t)) t := fun t ↦ by
      have haff : HasDerivAt (fun τ : ℝ ↦ y0 + a * τ) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).const_add y0
      have hgt : HasDerivAt (fun τ ↦ g (y0 + a * τ) - x0c) (deriv g (y0 + a * t) * a) t := by
        simpa [Function.comp_def] using
          ((hg_diff (y0 + a * t)).hasDerivAt.comp t haff).sub_const x0c
      have hvec : HasDerivAt γ ((deriv g (y0 + a * t) * a) • basisVec ⟨0, hd⟩) t := by
        simpa [γ] using (hgt.smul_const (basisVec ⟨0, hd⟩)).const_add x
      have hs_γ : s ((γ t).ofLp ⟨0, hd⟩) = deriv g (y0 + a * t) := by
        dsimp [s]
        rw [show (γ t).ofLp ⟨0, hd⟩ = g (y0 + a * t) by simp [γ, x0c, basisVec_ofLp],
          globalSmoothInv_apply hg_diff (by norm_num : (0 : ℝ) < 1 / 2)
            (fun y ↦ (hg_deriv_half y).1)]
      rwa [show (deriv g (y0 + a * t) * a) • basisVec ⟨0, hd⟩ = f₁ (γ t) by
        dsimp [f₁]; rw [hs_γ, mul_comm]] at hvec
    have hflow₁ : odeFlow f₁ x = γ := by
      have hu := eq_odeFlow_of_mem_odeSmoothClass hβ hL_nn hLβ.le hf₁_mem hγ_deriv
      rw [show γ 0 = x by simp [γ, hgy0]] at hu; exact hu.symm
    rw [hflow₁]
    have hat : a * ((i : ℝ) * dt) = (i : ℝ) * r := by dsimp [a, r]; ring
    have hg_per_i : g (y0 + (i : ℝ) * r) = x0c + (i : ℝ) * r := by
      have harg : (y0 + (i : ℝ) * r - z) / r = (y0 - z) / r + (i : ℝ) := by
        field_simp [hr_pos.ne']; ring
      have hgi : g (y0 + (i : ℝ) * r) = y0 + (i : ℝ) * r +
          Lscale * r ^ (β + 1) * periodicStdKernel ((y0 - z) / r + (i : ℝ)) := by
        dsimp [g]; rw [harg]
      rw [hgi, periodicStdKernel_add_intCast]; dsimp [g] at hgy0; linarith
    dsimp [γ]; rw [hat, hg_per_i, add_sub_cancel_left, ← hat]
    simp only [mul_comm a, mul_smul]
  · have hgz : g (z + r / 4) = x₀.ofLp ⟨0, hd⟩ := by
      have harg : (z + r / 4 - z) / r = 1 / 4 := by field_simp [hr_pos.ne']; ring
      dsimp [g]; rw [harg]; dsimp [z]; ring
    have hs_x₀ : s (x₀.ofLp ⟨0, hd⟩) = 1 + Lscale * r ^ β * deriv periodicStdKernel (1 / 4) := by
      dsimp [s]
      rw [← hgz, globalSmoothInv_apply hg_diff (by norm_num : (0 : ℝ) < 1 / 2)
        (fun y ↦ (hg_deriv_half y).1), deriv_periodic_perturbation hr_pos (z + r / 4),
        show (z + r / 4 - z) / r = 1 / 4 by field_simp [hr_pos.ne']; ring]
    have hdiff_x₀ : f₀ x₀ - f₁ x₀ =
        (-(a * Lscale * r ^ β * deriv periodicStdKernel (1 / 4))) • basisVec ⟨0, hd⟩ := by
      dsimp [f₀, f₁]; rw [← sub_smul, hs_x₀]; congr 1; ring
    rw [hdiff_x₀, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos (mul_pos (mul_pos ha_pos hLscale_pos) (Real.rpow_pos_of_pos hr_pos β))
        deriv_periodicStdKernel_one_fourth_pos)]
    exact le_of_eq (by
      dsimp only [c_pt]
      linear_combination (deriv periodicStdKernel (1 / 4) * Lscale) * hr_pow.symm)
  · let Δ : ℝ → ℝ := fun u ↦ a * (1 - s u)
    have hΔ_cont : Continuous Δ := continuous_const.mul (continuous_const.sub hs_cd.continuous)
    have hdiff : ∀ x : EuclideanSpace ℝ (Fin d),
        f₀ x - f₁ x = Δ (x.ofLp ⟨0, hd⟩) • basisVec ⟨0, hd⟩ := fun x ↦ by
      dsimp [f₀, f₁, Δ]; rw [← sub_smul]; congr 1; ring
    rw [euclideanLpLoss_liftFirstCoord_eq hd hp hΔ_cont hdiff]
    have hΔ_abs : ∀ u : ℝ, |Δ u| ^ p = a ^ p * |1 - s u| ^ p := fun u ↦ by
      dsimp [Δ]; rw [abs_mul, abs_of_pos ha_pos, Real.mul_rpow ha_pos.le (abs_nonneg _)]
    have hInt_ge : ((1 / 4 : ℝ) * IK) * (a * Lscale * r ^ β) ^ p ≤
        ∫ u in (0 : ℝ)..1, |Δ u| ^ p := by
      simp_rw [hΔ_abs]; rw [intervalIntegral.integral_const_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (integral_periodic_diffeo_rpow_ge hp hLscale_pos ⟨hr_pos, hr_half⟩
          (fun y ↦ (hg_deriv_half y).1)) (Real.rpow_nonneg ha_pos.le p))
      rw [mul_assoc a Lscale, Real.mul_rpow ha_pos.le (by positivity)]; dsimp [IK]; ring_nf
      exact le_rfl
    let target : ℝ := c_lp * Lscale * (L 0) ^ (β + 1) * dt ^ β
    have htarget_nn : 0 ≤ target := by have := hdt.1; positivity
    have htarget_p : target ^ p = ((1 / 4 : ℝ) * IK) * (a * Lscale * r ^ β) ^ p := by
      have ht_eq : target = ((1 / 4 : ℝ) * IK) ^ (1 / p) * (a * Lscale * r ^ β) := by
        dsimp only [target, c_lp]
        linear_combination (((1 / 4 : ℝ) * IK) ^ (1 / p) * Lscale) * hr_pow.symm
      rw [ht_eq, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hrpow := ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (htarget_p ▸ hInt_ge)) (by positivity : 0 ≤ 1 / p)
    rwa [← ENNReal.ofReal_rpow_of_nonneg htarget_nn hp_pos.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow

/-- Sharp `β = 1` flow-coincidence upper bound on `ℝ^1`: if `f₀, f₁ ∈ odeSmoothClass 1 1 L Lβ`
(`0 ≤ L 0`, `0 ≤ Lβ`) have `odeFlow f₀ x₀ dt = odeFlow f₁ x₀ dt` at `dt > 0`, then
`‖f₀ x₀ - f₁ x₀‖ ≤ 2 * Lβ * L 0 * dt`. -/
theorem norm_sub_le_of_odeFlow_eq_at_dt {L : Fin (strictFloorNat 1 + 1) → ℝ} {Lβ dt : ℝ}
    (hL0 : 0 ≤ L 0) (hLβ : 0 ≤ Lβ) (hdt : 0 < dt)
    {f₀ f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf₀ : f₀ ∈ odeSmoothClass 1 1 L Lβ) (hf₁ : f₁ ∈ odeSmoothClass 1 1 L Lβ)
    {x₀ : EuclideanSpace ℝ (Fin 1)} (heq : odeFlow f₀ x₀ dt = odeFlow f₁ x₀ dt) :
    ‖f₀ x₀ - f₁ x₀‖ ≤ 2 * Lβ * L 0 * dt := by
  have hL_all : ∀ k : Fin (strictFloorNat 1 + 1), 0 ≤ L k := fun ⟨n, hn⟩ ↦ by
    rw [strictFloorNat_one] at hn; obtain rfl : n = 0 := by omega
    exact hL0
  have herr : ∀ {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)},
      f ∈ odeSmoothClass 1 1 L Lβ →
      ‖(odeFlow f x₀ dt - x₀) - dt • f x₀‖ ≤ Lβ * L 0 * dt ^ 2 := fun {f} hf ↦ by
    have hf_vec : f ∈ holderClassVec 1 1 1 L Lβ := by rwa [odeSmoothClass_def] at hf
    have hf_norm : ∀ x, ‖f x‖ ≤ L 0 := fun x ↦ by
      simpa using norm_le_of_mem_holderClassVec hL0 hf_vec x
    have hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lβ * ‖x - y‖ := fun x y ↦ by
      have h0 := (mem_holderClassScalar_iff.mp (mem_holderClassVec_iff.mp hf_vec 0)).1
      rw [mem_holderSeminormClass_one_iff] at h0
      have hn : ‖f x - f y‖ = |(f x).ofLp 0 - (f y).ofLp 0| := by
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      rw [hn]; exact h0 x y
    have hf_cont : Continuous f := continuous_of_mem_holderClassVec le_rfl hL_all hLβ hf_vec
    have hdisp : ∀ s ∈ Set.Icc (0 : ℝ) dt, ‖odeFlow f x₀ s - x₀‖ ≤ L 0 * dt := fun s hs ↦ by
      rw [odeFlow_eq_integral_of_mem_odeSmoothClass le_rfl hL_all hLβ hf x₀ s, add_sub_cancel_left]
      have h1 : ‖∫ τ in (0 : ℝ)..s, f (odeFlow f x₀ τ)‖ ≤ L 0 * |s - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hf_norm (odeFlow f x₀ τ)
      rw [sub_zero, abs_of_nonneg hs.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hs.2 hL0)
    have hint_eq : (odeFlow f x₀ dt - x₀) - dt • f x₀ =
        ∫ s in (0 : ℝ)..dt, (f (odeFlow f x₀ s) - f x₀) := by
      have hc : (∫ s in (0 : ℝ)..dt, f x₀) = dt • f x₀ := by
        rw [intervalIntegral.integral_const, sub_zero]
      rw [odeFlow_eq_integral_of_mem_odeSmoothClass le_rfl hL_all hLβ hf x₀ dt, add_sub_cancel_left,
        ← hc]
      exact (intervalIntegral.integral_sub (f := fun s ↦ f (odeFlow f x₀ s)) (g := fun _ ↦ f x₀)
        ((hf_cont.comp (continuous_odeFlow_apply f x₀)).intervalIntegrable (μ := volume) 0 dt)
        (continuous_const.intervalIntegrable (μ := volume) 0 dt)).symm
    rw [hint_eq]
    have h2 : ‖∫ s in (0 : ℝ)..dt, (f (odeFlow f x₀ s) - f x₀)‖ ≤ (Lβ * L 0 * dt) * |dt - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [Set.uIoc_of_le hdt.le] at hs
        exact (hf_lip _ _).trans
          ((mul_le_mul_of_nonneg_left (hdisp s ⟨hs.1.le, hs.2⟩) hLβ).trans_eq (by ring))
    rw [sub_zero, abs_of_pos hdt] at h2; exact h2.trans_eq (by ring)
  have hsum : ‖dt • (f₀ x₀ - f₁ x₀)‖ ≤ 2 * Lβ * L 0 * dt ^ 2 := by
    rw [show dt • (f₀ x₀ - f₁ x₀) = ((odeFlow f₁ x₀ dt - x₀) - dt • f₁ x₀) -
      ((odeFlow f₀ x₀ dt - x₀) - dt • f₀ x₀) by rw [heq, smul_sub]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add (herr hf₁) (herr hf₀)).trans_eq (by ring))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt] at hsum; nlinarith

/-- Genuine-carrier refutation of the un-divided `L 0` perturbation scale
`c_scale * min 1 (min (inf_k (L k)) Lβ)`: on `d = 1` and `β = 1`, no positive constants
`c₀, c_scale, c_pt` satisfy
`c_pt * (c_scale * min 1 (min (L 0) Lβ)) * (L 0) ^ 2 * dt ≤ ‖f₀ x₀ - f₁ x₀‖` across all `L 0 > 0`
when `odeFlow f₀ x₀ dt = odeFlow f₁ x₀ dt`. -/
theorem not_stubble_deterministic_details_unscaled :
    ¬ ∃ c₀ > (0 : ℝ), ∃ c_scale > (0 : ℝ), ∃ c_pt > (0 : ℝ),
        ∀ (L : Fin (strictFloorNat 1 + 1) → ℝ) (Lβ : ℝ), (∀ k, 0 < L k) → 0 < Lβ →
          let Lmin_unscaled : ℝ := min 1 (min (Finset.univ.inf' Finset.univ_nonempty L) Lβ)
          ∀ dt ∈ Set.Ioc 0 (c₀ * (L 0)⁻¹), ∀ x₀ : EuclideanSpace ℝ (Fin 1),
            ∃ f₀ ∈ odeSmoothClass 1 1 L Lβ, ∃ f₁ ∈ odeSmoothClass 1 1 L Lβ,
              (∀ (i : ℤ) (x : EuclideanSpace ℝ (Fin 1)),
                odeFlow f₀ x ((i : ℝ) * dt) = odeFlow f₁ x ((i : ℝ) * dt)) ∧
              c_pt * (c_scale * Lmin_unscaled) * (L 0) ^ ((1 : ℝ) + 1) * dt ^ (1 : ℝ) ≤
                ‖f₀ x₀ - f₁ x₀‖ := by
  rintro ⟨c₀, hc₀, c_scale, hc_scale, c_pt, hc_pt, hclaim⟩
  let Lval : ℝ := max 2 (3 / (c_pt * c_scale))
  have hLval_pos : 0 < Lval := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let L : Fin (strictFloorNat 1 + 1) → ℝ := fun _ ↦ Lval
  let dt : ℝ := c₀ * Lval⁻¹
  have hdt_pos : 0 < dt := mul_pos hc₀ (inv_pos.mpr hLval_pos)
  obtain ⟨f₀, hf₀, f₁, hf₁, hflow, hsep⟩ :=
    hclaim L 1 (fun _ ↦ hLval_pos) zero_lt_one dt ⟨hdt_pos, le_rfl⟩ 0
  have hupper := norm_sub_le_of_odeFlow_eq_at_dt hLval_pos.le zero_le_one hdt_pos hf₀ hf₁
    (by simpa using hflow 1 0)
  have hinf : Finset.univ.inf' Finset.univ_nonempty L = Lval :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      ((Finset.le_inf'_iff Finset.univ_nonempty L).mpr fun _ _ ↦ le_rfl)
  have hmin1 : min 1 (min (Finset.univ.inf' Finset.univ_nonempty L) 1) = 1 := by
    rw [hinf, min_eq_right (le_trans (by norm_num) (le_max_left 2 _)), min_self]
  have hpow : (L 0) ^ ((1 : ℝ) + 1) * dt ^ (1 : ℝ) = Lval * (Lval * dt) := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
    dsimp [L]; ring
  change c_pt * (c_scale * min 1 (min (Finset.univ.inf' Finset.univ_nonempty L) 1)) *
      (L 0) ^ ((1 : ℝ) + 1) * dt ^ (1 : ℝ) ≤ ‖f₀ 0 - f₁ 0‖ at hsep
  rw [hmin1, mul_one, mul_assoc (c_pt * c_scale), hpow] at hsep
  have hprod_le : c_pt * c_scale * Lval ≤ 2 :=
    le_of_mul_le_mul_right (by linarith [hsep, hupper]) (mul_pos hLval_pos hdt_pos)
  have hprod_ge : 3 ≤ c_pt * c_scale * Lval :=
    (show (3 : ℝ) = (c_pt * c_scale) * (3 / (c_pt * c_scale)) by
      field_simp [hc_pt.ne', hc_scale.ne']).trans_le
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_pos hc_pt hc_scale).le)
  linarith

/-! ### 3. Consolidated deterministic stubble lower bound -/

/-- Deterministic minimax-separation theorem for equidistant observations in the stubble model:
for `0 < d`, `1 ≤ β`, positive smoothness bounds `L` and `Lβ`, and `1 ≤ p`, some `C > 0` ensures
that for every `x₀ ∈ unitCube d` and `dt ∈ (0, C⁻¹]`, there exist `f₀, f₁ ∈ odeSmoothClass d β L Lβ`
matching at all `i * dt` (`i : ℤ`) with `dt ^ β` separation at `x₀` and in `L^p([0, 1]^d)`. -/
theorem stubble_deterministic {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ p : ℝ} (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ)
    (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ x₀ ∈ unitCube d, ∀ dt ∈ Set.Ioc 0 C⁻¹,
      ∃ f₀ ∈ odeSmoothClass d β L Lβ, ∃ f₁ ∈ odeSmoothClass d β L Lβ,
        (∀ (i : ℤ) (x : EuclideanSpace ℝ (Fin d)),
          odeFlow f₀ x ((i : ℝ) * dt) = odeFlow f₁ x ((i : ℝ) * dt)) ∧
        dt ^ β ≤ C * ‖f₀ x₀ - f₁ x₀‖ ∧
        ENNReal.ofReal (dt ^ β) ≤ ENNReal.ofReal C * euclideanLpLoss (unitCube d) p f₀ f₁ := by
  obtain ⟨c₀, hc₀, hdet1⟩ := stubble_deterministic_details
  obtain ⟨c_scale, hc_scale, c_pt, hc_pt, hdet2⟩ := hdet1 hβ
  obtain ⟨c_lp, hc_lp, hdet3⟩ := hdet2 hd hp
  have hL0 : 0 < L 0 := hL 0
  let Lmin : ℝ := min 1 (min (Finset.univ.inf' Finset.univ_nonempty fun k ↦ L k / L 0) (Lβ / L 0))
  have hLmin_pos : 0 < Lmin := lt_min zero_lt_one (lt_min
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ div_pos (hL k) hL0) (div_pos hLβ hL0))
  let Lscale : ℝ := c_scale * Lmin
  have hLscale_pos : 0 < Lscale := mul_pos hc_scale hLmin_pos
  let K_pt : ℝ := c_pt * Lscale * (L 0) ^ (β + 1)
  let K_lp : ℝ := c_lp * Lscale * (L 0) ^ (β + 1)
  have hK_pt_pos : 0 < K_pt := mul_pos (mul_pos hc_pt hLscale_pos) (Real.rpow_pos_of_pos hL0 _)
  have hK_lp_pos : 0 < K_lp := mul_pos (mul_pos hc_lp hLscale_pos) (Real.rpow_pos_of_pos hL0 _)
  let C : ℝ := max (L 0 / c₀) (max K_pt⁻¹ K_lp⁻¹)
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos hL0 hc₀) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x₀ _ dt hdt ↦ ?_⟩
  have hdt_c₀ : dt ≤ c₀ * (L 0)⁻¹ := hdt.2.trans
    ((inv_anti₀ (div_pos hL0 hc₀) (le_max_left _ _)).trans_eq (by rw [inv_div, div_eq_mul_inv]))
  obtain ⟨f₀, hf₀, f₁, hf₁, hflow, hpt, hlp⟩ := hdet3 hL hLβ ⟨hdt.1, hdt_c₀⟩ x₀
  refine ⟨f₀, hf₀, f₁, hf₁, hflow, ?_, ?_⟩
  · exact (by field_simp [hK_pt_pos.ne'] : dt ^ β = K_pt⁻¹ * (K_pt * dt ^ β)).trans_le
      (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hpt
        (mul_nonneg hK_pt_pos.le (Real.rpow_nonneg hdt.1.le β)) hC_pos.le)
  · exact (by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hK_lp_pos.le),
      inv_mul_cancel_left₀ hK_lp_pos.ne'] :
      ENNReal.ofReal (dt ^ β) = ENNReal.ofReal K_lp⁻¹ * ENNReal.ofReal (K_lp * dt ^ β)).trans_le
      (mul_le_mul (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))
        hlp bot_le bot_le)

/-! ### 4. Varying-timestep identifiability via Kronecker density -/

private lemma odeFlow_zsmul_eq {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf₀ : ∃ K : ℝ≥0, LipschitzWith K f₀) (hf₁ : ∃ K : ℝ≥0, LipschitzWith K f₁)
    {s : ℝ} (hs : ∀ x, odeFlow f₀ x s = odeFlow f₁ x s) (k : ℤ) :
    ∀ x, odeFlow f₀ x ((k : ℝ) * s) = odeFlow f₁ x ((k : ℝ) * s) := by
  have hnat : ∀ {u : ℝ}, (∀ x, odeFlow f₀ x u = odeFlow f₁ x u) → ∀ (n : ℕ) x,
      odeFlow f₀ x ((n : ℝ) * u) = odeFlow f₁ x ((n : ℝ) * u) := fun {u} hu n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x; rw [show ((n + 1 : ℕ) : ℝ) * u = (n : ℝ) * u + u by push_cast; ring,
        ← odeFlow_semigroup hf₀, ← odeFlow_semigroup hf₁, ih x, hu]
  have hneg : ∀ x, odeFlow f₀ x (-s) = odeFlow f₁ x (-s) := fun x ↦ by
    let y := odeFlow f₀ x (-s)
    have hy : odeFlow f₁ y s = x := by
      rw [← hs y, odeFlow_semigroup hf₀, neg_add_cancel, odeFlow_zero]
    calc odeFlow f₀ x (-s) = odeFlow f₁ y (s + -s) := by rw [add_neg_cancel, odeFlow_zero]
      _ = odeFlow f₁ (odeFlow f₁ y s) (-s) := (odeFlow_semigroup hf₁ y s (-s)).symm
      _ = odeFlow f₁ x (-s) := by rw [hy]
  cases k with
  | ofNat n => exact hnat hs n
  | negSucc n =>
    intro x; rw [show ((Int.negSucc n : ℤ) : ℝ) * s = ((n + 1 : ℕ) : ℝ) * (-s) by push_cast; ring]
    exact hnat hneg (n + 1) x

/-- Two globally Lipschitz autonomous vector fields `f₀, f₁` on `ℝ^d` whose ODE flows agree at
a positive time `t₁ > 0` and an incommensurable time `t₂` (`Irrational (t₂ / t₁)`) satisfy
`f₀ = f₁`. -/
theorem eq_of_odeFlow_eq_two_irrational {d : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (hirr : Irrational (t₂ / t₁)) {f₀ f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf₀ : ∃ K : ℝ≥0, LipschitzWith K f₀) (hf₁ : ∃ K : ℝ≥0, LipschitzWith K f₁)
    (h₁ : ∀ x, odeFlow f₀ x t₁ = odeFlow f₁ x t₁)
    (h₂ : ∀ x, odeFlow f₀ x t₂ = odeFlow f₁ x t₂) : f₀ = f₁ := by
  have hcomb : ∀ (k₁ k₂ : ℤ) (x : EuclideanSpace ℝ (Fin d)),
      odeFlow f₀ x ((k₁ : ℝ) * t₁ + (k₂ : ℝ) * t₂) =
        odeFlow f₁ x ((k₁ : ℝ) * t₁ + (k₂ : ℝ) * t₂) := fun k₁ k₂ x ↦ by
    rw [← odeFlow_semigroup hf₀, ← odeFlow_semigroup hf₁,
      odeFlow_zsmul_eq hf₀ hf₁ h₁ k₁ x, odeFlow_zsmul_eq hf₀ hf₁ h₂ k₂]
  have hdense : Dense {r : ℝ | ∃ k₁ k₂ : ℤ, r = (k₁ : ℝ) * t₁ + (k₂ : ℝ) * t₂} := by
    have : Fact (0 < t₁) := ⟨ht₁⟩
    refine (QuotientAddGroup.dense_preimage_mk.mpr
      ((AddCircle.denseRange_zsmul_coe_iff (a := t₂) (p := t₁)).mpr hirr)).mono fun r hr ↦ ?_
    rcases Set.mem_preimage.mp hr with ⟨k₂, hk₂⟩
    have hcoe : (((k₂ : ℝ) * t₂ : ℝ) : AddCircle t₁) = k₂ • (t₂ : AddCircle t₁) := by
      rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]
    obtain ⟨k₁, hk₁⟩ := (AddCircle.coe_eq_zero_iff (p := t₁)).mp
      (by rw [QuotientAddGroup.mk_sub, ← hk₂, hcoe, sub_self] :
        ((r - (k₂ : ℝ) * t₂ : ℝ) : AddCircle t₁) = 0)
    rw [zsmul_eq_mul] at hk₁; exact ⟨k₁, k₂, by linarith⟩
  have hall : ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ), odeFlow f₀ x t = odeFlow f₁ x t :=
    fun x t ↦ closure_minimal (s := {r : ℝ | ∃ k₁ k₂ : ℤ, r = (k₁ : ℝ) * t₁ + (k₂ : ℝ) * t₂})
      (t := {r : ℝ | odeFlow f₀ x r = odeFlow f₁ x r}) (fun r ⟨k₁, k₂, hr⟩ ↦ hr ▸ hcomb k₁ k₂ x)
      (isClosed_eq (continuous_odeFlow_apply f₀ x) (continuous_odeFlow_apply f₁ x)) (hdense t)
  ext x i
  have hd₀ := hasDerivAt_odeFlow hf₀ x 0; have hd₁ := hasDerivAt_odeFlow hf₁ x 0
  rw [odeFlow_zero] at hd₀ hd₁; rw [← funext (hall x)] at hd₁
  exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) (hd₀.unique hd₁)

/-- Varying-timestep identifiability in the 1D Lipschitz seminorm class `Σ(1, L)`: if
`t₁ > 0` and `t₂` satisfy `Irrational (t₂ / t₁)` and `f₀, f₁ : ℝ^1 → ℝ^1` have scalar components in
`holderSeminormClass 1 1 L` (`0 < L`) with matching ODE flows at `t₁` and `t₂`, then `f₀ = f₁`. -/
theorem stubble_vary_timestep {t₁ t₂ L : ℝ} (ht₁ : 0 < t₁) (hirr : Irrational (t₂ / t₁))
    (hL : 0 < L) {f₀ f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf₀ : (fun x ↦ (f₀ x).ofLp 0) ∈ holderSeminormClass 1 1 L)
    (hf₁ : (fun x ↦ (f₁ x).ofLp 0) ∈ holderSeminormClass 1 1 L)
    (h₁ : ∀ x, odeFlow f₀ x t₁ = odeFlow f₁ x t₁)
    (h₂ : ∀ x, odeFlow f₀ x t₂ = odeFlow f₁ x t₂) : f₀ = f₁ := by
  have hlip : ∀ {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)},
      (fun x ↦ (f x).ofLp 0) ∈ holderSeminormClass 1 1 L → ∃ K : ℝ≥0, LipschitzWith K f :=
    fun {f} hf ↦ ⟨⟨L, hL.le⟩, LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      exact mem_holderSeminormClass_one_iff.mp hf x y⟩
  exact eq_of_odeFlow_eq_two_irrational ht₁ hirr (hlip hf₀) (hlip hf₁) h₁ h₂

/-- Specialization of `eq_of_odeFlow_eq_two_irrational` to `f₀, f₁ ∈ odeSmoothClass d 1 L Lβ` on
`ℝ^d` (`0 ≤ L 0`, `0 ≤ Lβ`). -/
theorem stubble_vary_timestep_odeSmoothClass {d : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (hirr : Irrational (t₂ / t₁)) {L : Fin (strictFloorNat 1 + 1) → ℝ} {Lβ : ℝ}
    (hL0 : 0 ≤ L 0) (hLβ : 0 ≤ Lβ) {f₀ f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf₀ : f₀ ∈ odeSmoothClass d 1 L Lβ) (hf₁ : f₁ ∈ odeSmoothClass d 1 L Lβ)
    (h₁ : ∀ x, odeFlow f₀ x t₁ = odeFlow f₁ x t₁)
    (h₂ : ∀ x, odeFlow f₀ x t₂ = odeFlow f₁ x t₂) : f₀ = f₁ := by
  have hL : ∀ k : Fin (strictFloorNat 1 + 1), 0 ≤ L k := fun ⟨n, hn⟩ ↦ by
    rw [strictFloorNat_one] at hn; obtain rfl : n = 0 := by omega
    exact hL0
  exact eq_of_odeFlow_eq_two_irrational ht₁ hirr
    (exists_lipschitzWith_of_mem_odeSmoothClass le_rfl hL hLβ hf₀)
    (exists_lipschitzWith_of_mem_odeSmoothClass le_rfl hL hLβ hf₁) h₁ h₂

end
end Papers.arxiv_2407_14993
end
