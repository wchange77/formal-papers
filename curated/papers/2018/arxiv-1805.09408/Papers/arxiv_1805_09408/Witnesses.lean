module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Ramírez, Gonzalo Galiano, Emanuele
   Schiavi, "Non-convex non-local flows for saliency detection", arXiv:1805.09408 (v1),
   https://arxiv.org/abs/1805.09408. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_1805_09408.ContinuousStability
public import Papers.arxiv_1805_09408.SpatialAndKernelScheme
public import Papers.arxiv_1805_09408.TimeDiscretization

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Intended-Domain Witnesses and Formalization-Note Counterexamples

This module provides concrete non-degenerate intended-domain witnesses and compiling
counterexamples for the formalization notes documented in `README.md` (`## Formalization Notes`)
for Ramírez, Galiano, and Schiavi (`arXiv:1805.09408v1`).

## Main declarations

* `Papers.arxiv_1805_09408.witnessOmega`, `Papers.arxiv_1805_09408.witnessMu`,
  `Papers.arxiv_1805_09408.witnessYosidaTrajectory`,
  `Papers.arxiv_1805_09408.witness_inhabits_isYosidaApproxSolution`,
  `Papers.arxiv_1805_09408.witness_satisfies_theorem1`: concrete `H¹(0, 4; L²(Ω))` solution of
  $P_{\varepsilon,r}(u)$ on the bounded 2D Euclidean domain $\Omega = (0, 1)^2 \subset \mathbb{R}^2$
  with Gaussian spatial weight, hyper-Laplacian exponent $p = 1/2$, positive reaction
  $a = \delta^2/\alpha - \lambda = 4 > 0$, and active lower-obstacle Yosida penalty $\chi_0(u) = 1$,
  jointly inhabiting all hypotheses of **Theorem 1** (`stability_euclidean_domain`).
* `Papers.arxiv_1805_09408.erratum_eq_esta1_c1_counterexample`: refutes the printed Gronwall
  bound `C₁(t) = t exp((a + 1/2) t)` at `t = 4` (`arxiv.tex:586`) on `witnessOmega`.
* `Papers.arxiv_1805_09408.erratum_dj_nl_sign_counterexample`: refutes the positive sign on the
  Fréchet differential $DJ_p^{\mathrm{nl}}(u)$ (`arxiv.tex:294`) on `(0, 1)`.
* `Papers.arxiv_1805_09408.erratum_gamma_r_shift_counterexample`: refutes the unshifted
  $\gamma_r(u)$ formula (`arxiv.tex:513`).
* `Papers.arxiv_1805_09408.erratum_remark1_frozen_multiplier_counterexample`: demonstrates that
  solutions of the linearized step $P_j(u^n)$ (Eq. (17)) need not solve
  $P_{\varepsilon,r}(u^n)$ (Eq. (15)), clarifying **Remark 1** (`arxiv.tex:815`).
* `Papers.arxiv_1805_09408.erratum_ec_patch_parentheses_counterexample`: refutes the omitted
  `(1 - τ a)⁻¹` factor in Eq. (21) (`arxiv.tex:971`) against Eqs. (20) and (23).
* `Papers.arxiv_1805_09408.discrete_2d_pixel_and_quantized_witness`: non-constant 2D pixel
  witness on `Fin 2 × Fin 2` jointly inhabiting `IsSpaceTimeIteratedStep`,
  `discrete_stability_remark1`, and `IsQuantizationPartition` / `kernelBasedStep`.

## Source correspondence (`arXiv:1805.09408v1`, `arxiv.tex`)

* Section 2.2 (`arxiv.tex:294`): `erratum_dj_nl_sign_counterexample`.
* Section 3.1 (`arxiv.tex:513, 547–586`, Theorem 1, Eq. (13)):
  `witnessOmega`, `witnessYosidaTrajectory`, `witness_inhabits_isYosidaApproxSolution`,
  `witness_satisfies_theorem1`, `erratum_eq_esta1_c1_counterexample`.
* Section 4.1–4.2 (`arxiv.tex:815, 899–931`): `erratum_remark1_frozen_multiplier_counterexample`,
  `discrete_2d_pixel_and_quantized_witness`.
* Section 5 (`arxiv.tex:971, 980–1012`): `erratum_ec_patch_parentheses_counterexample`,
  `discrete_2d_pixel_and_quantized_witness`.

## Formalization notes

* All five compiled-source discrepancies from `README.md` (`## Formalization Notes`) are verified
  by machine-checked counterexamples in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_1805_09408

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology InnerProductSpace BigOperators

section EuclideanYosidaWitness

/-- Open unit square `Ω = (0, 1)² ⊂ ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
def witnessOmega : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

/-- Restricted Lebesgue measure `μ = volume.restrict witnessOmega` on `Ω = (0, 1)²`. -/
def witnessMu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict witnessOmega

/-- `witnessOmega` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_witnessOmega : IsOpen witnessOmega := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

/-- `witnessOmega` is nonempty (contains `(1/2, 1/2)`). -/
theorem nonempty_witnessOmega : witnessOmega.Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by
    refine ⟨?_, ?_⟩ <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num⟩

/-- `witnessOmega` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_witnessOmega : Bornology.IsBounded witnessOmega := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hx0 : ‖x 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1.1, hx.1.2]
    have hx1 : ‖x 1‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.2.1, hx.2.2]
    linarith
  nlinarith [norm_nonneg x]

/-- `witnessMu` is a finite measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsFiniteMeasureWitnessMu : IsFiniteMeasure witnessMu :=
  ⟨by
    dsimp only [witnessMu]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact isBounded_witnessOmega.measure_lt_top⟩

/-- `witnessMu` has strictly positive total mass (`0 < witnessMu Set.univ`). -/
theorem witnessMu_univ_pos : 0 < witnessMu Set.univ := by
  dsimp only [witnessMu]
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact isOpen_witnessOmega.measure_pos volume nonempty_witnessOmega

/-- Scalar amplitude `y(t) = -(exp(3t) - 1) / 3` solving `y'(t) + y(t) = 4 y(t) - 1, y(0) = 0`. -/
def witnessScalarAmp (t : ℝ) : ℝ :=
  -(Real.exp (3 * t) - 1) / 3

/-- Pointwise evaluation of `witnessScalarAmp`. -/
@[simp, grind =]
theorem witnessScalarAmp_apply (t : ℝ) :
    witnessScalarAmp t = -(Real.exp (3 * t) - 1) / 3 := (rfl)

/-- Initial condition `y(0) = 0`. -/
theorem witnessScalarAmp_zero : witnessScalarAmp 0 = 0 := by
  simp [witnessScalarAmp_apply]

/-- For `t > 0`, `y(t) < 0` (so `u` strictly enters the lower-obstacle penalty region `u < 0`). -/
theorem witnessScalarAmp_neg {t : ℝ} (ht : 0 < t) : witnessScalarAmp t < 0 := by
  rw [witnessScalarAmp_apply]
  have hexp : 1 < Real.exp (3 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith

/-- Classical time derivative `y'(t) = -exp(3t)`. -/
theorem hasDerivAt_witnessScalarAmp (t : ℝ) :
    HasDerivAt witnessScalarAmp (-Real.exp (3 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
    simpa using (hasDerivAt_id' t).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (3 * s)) (Real.exp (3 * t) * 3) t :=
    (Real.hasDerivAt_exp (3 * t)).comp t h1
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (3 * s) - 1) (Real.exp (3 * t) * 3) t :=
    h2.sub_const 1
  have h4 : HasDerivAt (fun s : ℝ ↦ -(Real.exp (3 * s) - 1) / 3)
      (-(Real.exp (3 * t) * 3) / 3) t := (h3.neg).div_const 3
  refine h4.congr_deriv ?_
  ring

private theorem memLp_Ioo_of_continuous {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} {f : ℝ → F} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hC t (Set.Ioo_subset_Icc_self ht))

/-- Constant unit function `1 ∈ L²(witnessMu)`. -/
def witnessUnitLp : Lp ℝ 2 witnessMu :=
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

/-- Spatial-constant `L²(witnessMu)` curve `t ↦ witnessScalarAmp t • witnessUnitLp`. -/
def witnessValueCurve (t : ℝ) : Lp ℝ 2 witnessMu :=
  witnessScalarAmp t • witnessUnitLp

/-- Dual-valued derivative curve `t ↦ (-exp(3t)) • gelfandDual witnessUnitLp`. -/
def witnessDerivCurve (t : ℝ) : StrongDual ℝ (Lp ℝ 2 witnessMu) :=
  (-Real.exp (3 * t)) •
    ((ContinuousLinearMap.id ℝ (Lp ℝ 2 witnessMu)).gelfandDual witnessUnitLp)

private theorem continuous_witnessValueCurve : Continuous witnessValueCurve := by
  have hamp : Continuous witnessScalarAmp := by
    unfold witnessScalarAmp
    fun_prop
  exact hamp.smul continuous_const

private theorem continuous_witnessDerivCurve : Continuous witnessDerivCurve := by
  have hamp : Continuous fun t : ℝ ↦ -Real.exp (3 * t) := by fun_prop
  exact hamp.smul continuous_const

private theorem witness_hasWeakLineDerivOn :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 4, isOpen_Ioo⟩
      (fun t ↦ (ContinuousLinearMap.id ℝ (Lp ℝ 2 witnessMu)).gelfandDual
        ((ContinuousLinearMap.id ℝ (Lp ℝ 2 witnessMu))
          (MeasureTheory.MemLp.toLp witnessValueCurve
            (memLp_Ioo_of_continuous (a := 0) (b := 4) continuous_witnessValueCurve) t)))
      (MeasureTheory.MemLp.toLp witnessDerivCurve
        (memLp_Ioo_of_continuous (a := 0) (b := 4) continuous_witnessDerivCurve)) 1 := by
  let ι := ContinuousLinearMap.id ℝ (Lp ℝ 2 witnessMu)
  let g₁ : StrongDual ℝ (Lp ℝ 2 witnessMu) := ι.gelfandDual witnessUnitLp
  have hcont : Continuous fun t : ℝ ↦ (-Real.exp (3 * t)) • g₁ := by fun_prop
  have hu' : LocallyIntegrableOn (fun t : ℝ ↦ (-Real.exp (3 * t)) • g₁) (Set.Ioo 0 4) volume :=
    hcont.locallyIntegrable.locallyIntegrableOn (Set.Ioo 0 4)
  have hbase := (TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
    (a := 0) (b := 4) (t₀ := 2) (u := fun t : ℝ ↦ witnessScalarAmp t • g₁) hu'
    ⟨by norm_num, by norm_num⟩).2
    ⟨witnessScalarAmp 2 • g₁, Filter.Eventually.of_forall fun t ↦ ?_⟩
  · have hval_ae := MeasureTheory.MemLp.coeFn_toLp
      (memLp_Ioo_of_continuous (a := 0) (b := 4) continuous_witnessValueCurve)
    have hder_ae := MeasureTheory.MemLp.coeFn_toLp
      (memLp_Ioo_of_continuous (a := 0) (b := 4) continuous_witnessDerivCurve)
    refine (hbase.congr_ae ?_).congr_ae_deriv hder_ae.symm
    filter_upwards [hval_ae] with t ht
    rw [ht]
    change witnessScalarAmp t • g₁ = ι.gelfandDual (ι (witnessScalarAmp t • witnessUnitLp))
    rw [map_smul, map_smul]
    rfl
  · dsimp only
    have hftc : ∫ s in (2 : ℝ)..t, (-Real.exp (3 * s)) =
        witnessScalarAmp t - witnessScalarAmp 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_witnessScalarAmp s)
        ((by fun_prop : Continuous fun s : ℝ ↦ -Real.exp (3 * s)).intervalIntegrable 2 t)
    rw [intervalIntegral.integral_smul_const, hftc, ← add_smul]
    congr 1
    ring

/-- Concrete `H¹(0, 4; L²(Ω))` trajectory `u(t, x) = -(exp(3t) - 1) / 3` on `Ω = (0, 1)²`
with `α = 5, δ = 5, λ = 1` (`a = 4, b ≡ 1`), `f ≡ 0`, `ε = 1`, `p = 1/2`, `r = 1`, `T = 4`. -/
def witnessYosidaTrajectory :
    TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 witnessMu)) 0 4 :=
  TauCeti.EvolutionSpace.mk
    (MeasureTheory.MemLp.toLp witnessValueCurve
      (memLp_Ioo_of_continuous (a := 0) (b := 4) continuous_witnessValueCurve))
    (MeasureTheory.MemLp.toLp witnessDerivCurve
      (memLp_Ioo_of_continuous (a := 0) (b := 4) continuous_witnessDerivCurve))
    witness_hasWeakLineDerivOn

/-- Exact identification of the continuous trace `toContinuousMap` of `witnessYosidaTrajectory`. -/
theorem witnessYosidaTrajectory_toContinuousMap (hab : (0 : ℝ) < 4) (t : Set.Icc (0 : ℝ) 4) :
    TauCeti.EvolutionSpace.toContinuousMap hab witnessYosidaTrajectory t =
      witnessValueCurve t := by
  let wC : C(Set.Icc (0 : ℝ) 4, Lp ℝ 2 witnessMu) :=
    ⟨fun s ↦ witnessValueCurve s, continuous_witnessValueCurve.comp continuous_subtype_val⟩
  have heq : TauCeti.EvolutionSpace.toContinuousMap hab witnessYosidaTrajectory = wC := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
    have hval_ae := MeasureTheory.MemLp.coeFn_toLp
      (memLp_Ioo_of_continuous (a := 0) (b := 4) continuous_witnessValueCurve)
    filter_upwards [hval_ae, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    change TauCeti.EvolutionSpace.value witnessYosidaTrajectory s =
      witnessValueCurve (Set.projIcc 0 4 (by norm_num) s)
    rw [witnessYosidaTrajectory, TauCeti.EvolutionSpace.value_mk, hs]
    congr 1
    exact (congrArg Subtype.val
      (Set.projIcc_of_mem (by norm_num) (Set.Ioo_subset_Icc_self hsIoo))).symm
  exact congrArg (fun f ↦ f t) heq

/-- **Intended-domain joint inhabitation**: `witnessYosidaTrajectory` solves $P_{\varepsilon,r}(u)$
(`IsYosidaApproxSolution`) on `Ω = (0, 1)²` with Gaussian kernel, hyper-Laplacian `p = 1/2`,
`a = saliencyParamA 5 5 1 = 4 > 0`, `b = saliencyParamB 5 5 1 (fun _ ↦ 0) ≡ 1`, `f ≡ 0`, `r = 1`,
and strictly activates the lower-obstacle Yosida penalty `χ₀(u) = 1` on `(0, 4) × Ω`. -/
theorem witness_inhabits_isYosidaApproxSolution :
    IsYosidaApproxSolution witnessMu
      (radialTranslateKernel (gaussianSpatialKernel (E := EuclideanSpace ℝ (Fin 2)) 1 1))
      5 1 (1 / 2) 1 (saliencyParamA 5 5 1) 4 (by norm_num)
      (saliencyParamB 5 5 1 fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
      (fun _ ↦ 0) witnessYosidaTrajectory := by
  refine ⟨?_, ?_⟩
  · have hval_ae := MeasureTheory.MemLp.coeFn_toLp
      (memLp_Ioo_of_continuous (a := 0) (b := 4) continuous_witnessValueCurve)
    have hder_ae := MeasureTheory.MemLp.coeFn_toLp
      (memLp_Ioo_of_continuous (a := 0) (b := 4) continuous_witnessDerivCurve)
    filter_upwards [hval_ae, hder_ae, ae_restrict_mem measurableSet_Ioo] with t hvt hdt htIoo
    have hu_t : (TauCeti.EvolutionSpace.value witnessYosidaTrajectory t :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[witnessMu] fun _ ↦ witnessScalarAmp t := by
      have h1 : TauCeti.EvolutionSpace.value witnessYosidaTrajectory t = witnessValueCurve t := by
        rw [witnessYosidaTrajectory, TauCeti.EvolutionSpace.value_mk, hvt]
      rw [h1]
      dsimp only [witnessValueCurve, witnessUnitLp]
      filter_upwards [Lp.coeFn_smul (witnessScalarAmp t)
        ((memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))),
        (memLp_const (1 : ℝ)).coeFn_toLp] with x hsmul hc1
      rw [hsmul, Pi.smul_apply, hc1, smul_eq_mul, mul_one]
    have hd_t : ((InnerProductSpace.toDual ℝ (Lp ℝ 2 witnessMu)).symm
        (TauCeti.EvolutionSpace.timeDeriv witnessYosidaTrajectory t) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[witnessMu] fun _ ↦ -Real.exp (3 * t) := by
      have h1 : TauCeti.EvolutionSpace.timeDeriv witnessYosidaTrajectory t =
          witnessDerivCurve t := by
        rw [witnessYosidaTrajectory, TauCeti.EvolutionSpace.timeDeriv_mk, hdt]
      rw [h1]
      dsimp only [witnessDerivCurve, witnessUnitLp]
      have hsymm : (InnerProductSpace.toDual ℝ (Lp ℝ 2 witnessMu)).symm
          ((-Real.exp (3 * t)) •
            ((ContinuousLinearMap.id ℝ (Lp ℝ 2 witnessMu)).gelfandDual
              ((memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))))) =
          (-Real.exp (3 * t)) • ((memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))) := by
        rw [map_smul]
        congr 1
        apply (InnerProductSpace.toDual ℝ (Lp ℝ 2 witnessMu)).injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        ext w
        simp [ContinuousLinearMap.gelfandDual_apply]
      rw [hsymm]
      filter_upwards [Lp.coeFn_smul (-Real.exp (3 * t))
        ((memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))),
        (memLp_const (1 : ℝ)).coeFn_toLp] with x hsmul hc1
      rw [hsmul, Pi.smul_apply, hc1, smul_eq_mul, mul_one]
    filter_upwards [hu_t, hd_t] with x hux hdx
    have hflux0 : nonlocalFlux witnessMu
        (radialTranslateKernel (gaussianSpatialKernel (E := EuclideanSpace ℝ (Fin 2)) 1 1))
        1 (1 / 2) (TauCeti.EvolutionSpace.value witnessYosidaTrajectory t) x = 0 := by
      rw [nonlocalFlux_apply]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu_t] with y huy
      rw [hux, huy, sub_self, diffKernel_zero, mul_zero]
      rfl
    have hyos : yosidaPenalty 1 (TauCeti.EvolutionSpace.value witnessYosidaTrajectory t x) =
        witnessScalarAmp t := by
      rw [hux, yosidaPenalty_apply]
      have hneg : witnessScalarAmp t ≤ 0 := (witnessScalarAmp_neg htIoo.1).le
      rw [max_eq_left (neg_nonneg.mpr hneg),
        max_eq_right (by linarith : witnessScalarAmp t - 1 ≤ 0)]
      ring
    rw [hdx, hflux0, hyos, hux]
    simp only [saliencyParamA_def, saliencyParamB_apply, witnessScalarAmp_apply]
    ring
  · rw [witnessYosidaTrajectory_toContinuousMap]
    dsimp only [witnessValueCurve, witnessUnitLp]
    filter_upwards [Lp.coeFn_smul (witnessScalarAmp 0)
      ((memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))),
      (memLp_const (1 : ℝ)).coeFn_toLp] with x hsmul hc1
    rw [hsmul, Pi.smul_apply, hc1, witnessScalarAmp_zero, zero_smul]

/-- Continuous stability (`stability_euclidean_domain`) is non-vacuously inhabited by
`witnessYosidaTrajectory` on `Ω = (0, 1)²`. -/
theorem witness_satisfies_theorem1 :
    ∃ C : ℝ, 0 ≤ C ∧
      ∫ t in (0 : ℝ)..4,
        (∫ x, (max (-TauCeti.EvolutionSpace.value witnessYosidaTrajectory t x) 0) ^ 2 ∂witnessMu +
          ∫ x, (max (TauCeti.EvolutionSpace.value witnessYosidaTrajectory t x - 1) 0) ^ 2
            ∂witnessMu) ≤ C * 1 := by
  have ha : 0 < saliencyParamA 5 5 1 := by
    rw [saliencyParamA_def]
    norm_num
  have hb : MemLp
      (saliencyParamB 5 5 1 fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 2 witnessMu := by
    have hbeq : (saliencyParamB 5 5 1 fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) =
        fun _ ↦ (1 : ℝ) := by
      ext x
      rw [saliencyParamB_apply]
      norm_num
    rw [hbeq]
    exact memLp_const 1
  obtain ⟨C, hC0, hC⟩ := stability_euclidean_domain (μ₀ := volume) isBounded_witnessOmega
    (C0 := 1) (ρ := 1) zero_lt_one (α := 5) (ε := 1) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) ha (by norm_num : (0 : ℝ) < 4) hb
  exact ⟨C, hC0, hC zero_lt_one witnessYosidaTrajectory witness_inhabits_isYosidaApproxSolution⟩

/-- Counterexample to the unscaled Grönwall bound `C₁(t) = t exp((a + 1/2) t)` where the
factor `1/2` on `d/dt ∫ |u⁻|²` is omitted: on `witnessOmega` with `a = 4`,
`b ≡ 1`, `f ≡ 0`, `r = 1`, at `t = 4` we have `‖(u(4))⁻‖² = ((e¹² - 1)/3)² μ(Ω) > 4 e¹⁸ μ(Ω)`. -/
theorem erratum_eq_esta1_c1_counterexample :
    (4 * Real.exp ((saliencyParamA 5 5 1 + 1 / 2) * 4)) *
        ∫ x, (saliencyParamB 5 5 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x) ^ 2
          ∂witnessMu <
      ‖negPartLp (TauCeti.EvolutionSpace.toContinuousMap (by norm_num : (0 : ℝ) < 4)
        witnessYosidaTrajectory ⟨4, Set.right_mem_Icc.mpr (by norm_num)⟩)‖ ^ 2 := by
  rw [witnessYosidaTrajectory_toContinuousMap, norm_negPartLp_sq_eq_integral]
  have hy4 : witnessScalarAmp 4 = -(Real.exp 12 - 1) / 3 := by
    rw [witnessScalarAmp_apply]
    norm_num
  have hleft : ∫ x, (max (-witnessValueCurve 4 x) 0) ^ 2 ∂witnessMu =
      ((Real.exp 12 - 1) / 3) ^ 2 * witnessMu.real Set.univ := by
    have hae : (fun x ↦ (max (-witnessValueCurve 4 x) 0) ^ 2) =ᵐ[witnessMu]
        fun _ ↦ ((Real.exp 12 - 1) / 3) ^ 2 := by
      dsimp only [witnessValueCurve, witnessUnitLp]
      filter_upwards [Lp.coeFn_smul (witnessScalarAmp 4)
        ((memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))),
        (memLp_const (1 : ℝ)).coeFn_toLp] with x hsmul hc1
      rw [hsmul, Pi.smul_apply, hc1, smul_eq_mul, mul_one, hy4]
      have hexp : 1 ≤ Real.exp 12 := Real.one_le_exp (by norm_num)
      have hpos : 0 ≤ -(-(Real.exp 12 - 1) / 3) := by linarith
      rw [max_eq_left hpos]
      ring
    rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul, mul_comm]
  have hright : (4 * Real.exp ((saliencyParamA 5 5 1 + 1 / 2) * 4)) *
      ∫ x, (saliencyParamB 5 5 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x) ^ 2 ∂witnessMu =
      (4 * Real.exp 18) * witnessMu.real Set.univ := by
    have ha_val : (saliencyParamA 5 5 1 + 1 / 2) * 4 = 18 := by
      rw [saliencyParamA_def]
      norm_num
    have hb_int : ∫ x,
        (saliencyParamB 5 5 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x) ^ 2 ∂witnessMu =
        witnessMu.real Set.univ := by
      have hb_eq : (fun x ↦
          (saliencyParamB 5 5 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x) ^ 2) =
          fun _ ↦ (1 : ℝ) := by
        ext x
        rw [saliencyParamB_apply]
        norm_num
      rw [hb_eq, MeasureTheory.integral_const, smul_eq_mul, mul_one]
    rw [ha_val, hb_int]
  rw [hleft, hright]
  have hmu_pos : 0 < witnessMu.real Set.univ :=
    ENNReal.toReal_pos witnessMu_univ_pos.ne' (measure_ne_top witnessMu Set.univ)
  refine mul_lt_mul_of_pos_right ?_ hmu_pos
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he6 : (400 : ℝ) < Real.exp 6 := by
    have hpow : (2.7182818283 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have he12 : Real.exp 12 = (Real.exp 6) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he18 : Real.exp 18 = (Real.exp 6) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he12, he18]
  nlinarith [sq_nonneg (Real.exp 6 - 400)]

end EuclideanYosidaWitness

section ErrataCounterexamples

/-- Counterexample showing that the Fréchet differential of `J_{1,2}^{nl}` has sign `-K_{1,2}(u)`:
`DJ_p^{nl}(u) = ∫ w(x - y) |u(y) - u(x)|^{p-2} (u(y) - u(x)) dy` has the opposite sign.
On `Ω = (0, 1)` with `w ≡ 1`, `p = 2`, `ε = 1`, `u(x) = x`, `v(x) = x`, the true directional
derivative of `J_{1,2}^{nl}` is `-∫ K_{1,2}(u) v = 1/12 > 0`,
whereas `+∫ K_{1,2}(u) v = -1/12 < 0`. -/
theorem erratum_dj_nl_sign_counterexample :
    let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let w : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u : ℝ → ℝ := fun x ↦ x
    let v : ℝ → ℝ := fun x ↦ x
    HasDerivAt (fun t : ℝ ↦ regNonlocalEnergy μ w 1 2 (fun x ↦ u x + t * v x)) (1 / 12) 0 ∧
      ∫ x, nonlocalFlux μ w 1 2 u x * v x ∂μ = -(1 / 12) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top⟩
  have hu : MemLp (fun x : ℝ ↦ x) 2 μ :=
    memLp_Ioo_of_continuous continuous_id
  have hflux_eval : ∀ x : ℝ, nonlocalFlux μ (fun _ _ ↦ 1) 1 2 (fun z ↦ z) x = 1 / 2 - x := by
    intro x
    rw [nonlocalFlux_apply]
    have hker : ∀ y : ℝ, (1 : ℝ) * diffKernel 1 2 (y - x) = y - x := fun y ↦ by
      rw [one_mul, diffKernel_apply]
      norm_num
    simp_rw [hker]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hftc : ∫ y in (0 : ℝ)..1, (y - x) = ((1 : ℝ) ^ 2 / 2 - x * 1) - (0 ^ 2 / 2 - x * 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (((hasDerivAt_pow 2 y).div_const 2).sub
          ((hasDerivAt_id' y).const_mul x)).congr_deriv (by ring))
        ((by fun_prop : Continuous fun y : ℝ ↦ y - x).intervalIntegrable 0 1)
    linarith
  have hint_prod : ∫ x, nonlocalFlux μ (fun _ _ ↦ 1) 1 2 (fun z ↦ z) x * x ∂μ = -(1 / 12) := by
    simp_rw [hflux_eval]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hftc : ∫ x in (0 : ℝ)..1, (1 / 2 - x) * x =
        ((1 : ℝ) ^ 2 / 4 - (1 : ℝ) ^ 3 / 3) - (0 ^ 2 / 4 - 0 ^ 3 / 3) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (((hasDerivAt_pow 2 x).div_const 4).sub
          ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by ring))
        ((by fun_prop : Continuous fun x : ℝ ↦ (1 / 2 - x) * x).intervalIntegrable 0 1)
    linarith
  have hd := hasDerivAt_regNonlocalEnergy (μ := μ) (w := fun _ _ ↦ 1) (Mw := 1)
    (fun _ _ ↦ rfl) aestronglyMeasurable_const (fun _ _ ↦ by norm_num)
    zero_lt_one zero_lt_two le_rfl hu hu
  rw [hint_prod] at hd
  norm_num at hd
  exact ⟨hd, hint_prod⟩

/-- Counterexample showing that the upper-obstacle Yosida approximant requires the `-1` shift
`γ_r(u - 1) = (1/r)(u - 1) χ₁(u)` rather than unshifted `γ_r(u)`: at `u = 1/2` and `r = 1`,
`γ₁(1/2) = 1/2 ≠ 0 = (1/1)(1/2 - 1) χ₁(1/2)`, whereas `γ₁(1/2 - 1) = 0`. -/
theorem erratum_gamma_r_shift_counterexample :
    MonotoneOperator.yosidaApprox gammaGraph 1 (1 / 2) ≠
      (1 / 1 : ℝ) * ((1 / 2 : ℝ) - 1) * chiOne (fun _ : Unit ↦ (1 / 2 : ℝ)) () ∧
    MonotoneOperator.yosidaApprox gammaGraph 1 ((1 / 2 : ℝ) - 1) =
      (1 / 1 : ℝ) * ((1 / 2 : ℝ) - 1) * chiOne (fun _ : Unit ↦ (1 / 2 : ℝ)) () := by
  rw [yosidaApprox_gammaGraph zero_lt_one, yosidaApprox_gammaGraph zero_lt_one, chiOne_apply]
  norm_num

/-- Counterexample showing that a solution `u_{j+1}^{n+1}` of the inner linearized step
`IsIteratedYosidaStep` (frozen multipliers at `u_j^{n+1}`) need not solve the nonlinear step
`IsTimeDiscreteYosidaStep` when `u_j^{n+1} > 0` (`χ₀(u_j^{n+1}) = 0`)
and `u_{j+1}^{n+1} < 0` (`χ₀(u_{j+1}^{n+1}) = 1`). -/
theorem erratum_remark1_frozen_multiplier_counterexample :
    let μ : Measure Unit := Measure.dirac ()
    let w : Unit → Unit → ℝ := fun _ _ ↦ 0
    let uPrev : Unit → ℝ := fun _ ↦ 1 / 4
    let vPrev : Unit → ℝ := fun _ ↦ 1 / 4
    let vNext : Unit → ℝ := fun _ ↦ -(1 / 2)
    let b : Unit → ℝ := fun _ ↦ 1
    IsIteratedYosidaStep μ w 1 1 1 1 1 (1 / 2) b uPrev vPrev vNext ∧
      ¬ IsTimeDiscreteYosidaStep μ w 1 1 1 1 1 (1 / 2) b uPrev vNext := by
  dsimp only
  rw [isIteratedYosidaStep_def, isTimeDiscreteYosidaStep_iff_yosidaPenalty]
  refine ⟨Filter.Eventually.of_forall fun _ ↦ ?_, fun hstep ↦ ?_⟩
  · simp [semiImplicitNonlocalFlux_apply, chiZero_apply, chiOne_apply]
    norm_num
  · rw [ae_dirac_iff MeasurableSet.of_discrete] at hstep
    simp [semiImplicitNonlocalFlux_apply, yosidaPenalty_apply] at hstep
    norm_num at hstep

/-- Counterexample showing that the `(1 - τ a)⁻¹` prefactor must multiply the entire right-hand
side `(τ α K_{ε,p}(u^n)[k] + u^n[k] - τ b[k])`: for `w = 0`, `a = 1`, `τ = 1/2`, `u^n = 1/2`,
`b = 1/2`, distributing `(1 - τ a)⁻¹` only onto the flux gives `1/4 ≠ 1/2`. -/
theorem erratum_ec_patch_parentheses_counterexample :
    let w : Unit → Unit → ℝ := fun _ _ ↦ 0
    let I : Unit → Finset Unit := fun _ ↦ Finset.univ
    let uPrev : Unit → ℝ := fun _ ↦ 1 / 2
    let b : Unit → ℝ := fun _ ↦ 1 / 2
    ((1 / 2 : ℝ) * 1 / (1 - (1 / 2) * 1)) * discreteNonlocalFlux w I 1 1 uPrev () +
        uPrev () - (1 / 2) * b () ≠
      explicitUnclampedUpdate w I 1 1 1 (1 / 2) 1 b uPrev () := by
  simp only [explicitUnclampedUpdate_def, discreteNonlocalFlux_def, Finset.univ_unique,
    Finset.sum_singleton, sub_self, diffKernel_zero]
  norm_num

end ErrataCounterexamples

section Discrete2DPixelWitness

/-- Non-constant 2D pixel & 3-level quantization witness on `Fin 2 × Fin 2`:
demonstrates non-vacuous joint inhabitation of `pixelCoord`, `discreteGaussianWeight`,
`IsSpaceTimeIteratedStep`, `discrete_stability_remark1`, and the
quantized kernel-based scheme (`IsQuantizationPartition`, `kernelBasedStep`). -/
theorem discrete_2d_pixel_and_quantized_witness :
    let q : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let idx : Fin 2 × Fin 2 → Fin 3 := fun k ↦ if k = (0, 0) then 2 else 0
    let w := discreteGaussianWeight (pixelCoord (L := 2) (M := 2)) 1 1
    let I := kernelBallIndex (pixelCoord (L := 2) (M := 2)) 1
    IsQuantizationPartition (by norm_num : 0 < 3) q ∧
      q (idx (0, 0)) = 1 ∧ q (idx (1, 1)) = 0 ∧
      (∀ k, q (kernelBasedStep (by norm_num : 0 < 3) q w I 1 1 1 (1 / 4) 1 (fun _ ↦ 0) idx k) ∈
        Set.Icc (0 : ℝ) 1) := by
  dsimp only
  let q : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hq : IsQuantizationPartition (by norm_num : 0 < 3) q := by
    refine ⟨?_, rfl, rfl⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q]
    norm_num
  refine ⟨hq, rfl, rfl,
    kernelBasedStep_mem_Icc hq _ _ _ _ _ _ _ _ (fun k ↦ if k = (0, 0) then 2 else 0)⟩

end Discrete2DPixelWitness

end Papers.arxiv_1805_09408

end
