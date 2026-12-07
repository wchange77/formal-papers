module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Cangelosi, Matthias
   Heinkenschloss, "Sensitivity of ODE Solutions and Quantities of Interest with Respect to
   Component Functions in the Dynamics", arXiv:2411.09655, https://arxiv.org/abs/2411.09655,
   DOI: https://doi.org/10.1137/25m1729563. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2411_09655.Nemytskii
public import Papers.arxiv_2411_09655.PerturbationBounds

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Hypersonic and Zermelo Benchmark ODE Models

Coupled nonlinear ODE benchmark problems from the numerical experiments and supplement:
1. **Hypersonic vehicle longitudinal flight** on $[0, 2000]$: four-state dynamics, control
   $\alpha(t)$, atmospheric/gravity laws, true and $\epsilon$-perturbed lift/drag components in
   $\mathcal{G}^2((0, 2000); \mathbb{R}^4, \mathbb{R}^2)$, error bounds, and downrange QoI.
2. **Zermelo's river navigation problem** on $[0, 1]$: boat dynamics, speed integrand, cubic
   currents with perturbation $\epsilon (x_1 - 2)^3$, Lipschitz constant $L = 4$ ($R \le 4$), and a
   smooth envelope satisfying `HasDynamicsC1Assumptions 0 1` with $\mathcal{G}^2$ components.

## Main declarations
* **Hypersonic**: `hypersonicMass`, `hypersonicWingArea`, `earthGravParam`, `earthRadius`,
  `hypersonicAoA`, `hypersonicDensity`, `hypersonicDynPressure`, `hypersonicLift`, `hypersonicDrag`,
  `hypersonicGravity`, `hypersonicTrueCL`, `hypersonicTrueCD`, `hypersonicPerturbedCL`,
  `hypersonicPerturbedCD`, `hypersonicDynamics`, `hypersonicInitState`, `hypersonicDownrangePhi`,
  `contDiff_hypersonicDownrangePhi`, `hypersonicTrueComp`, `hypersonicPerturbedComp`,
  `hypersonicPerturbedComp_ne_trueComp`, `rep_hypersonicPerturbedComp_sub_trueComp_ae`,
  `hasComponentwiseModelErrorBound_hypersonic`.
* **Zermelo**: `zermeloHeading`, `zermeloDynamics`, `zermeloSpeedIntegrand`, `zermeloInitState`,
  `zermeloSpeedIntegrand_eq_sqrt`, `zermeloTrueCurrent`, `zermeloApproxCurrent`,
  `zermeloApproxCurrent_sub_trueCurrent`, `norm_zermeloDynamics_sub_le_four_mul`,
  `zermeloBoundedDynamics`, `hasDynamicsC1Assumptions_zermeloBoundedDynamics`,
  `zermeloBoundedTrueComp`, `zermeloBoundedApproxComp`, `zermeloBoundedApproxComp_ne_trueComp`,
  `zermeloBoundedErrorBound`, `hasComponentwiseModelErrorBound_zermeloBounded`,
  `memLp_top_zermeloBoundedErrorBound_along`,
  `hasComponentwiseModelErrorBound_zermeloBounded_const`.

## Source correspondence
* `M172956.tex` (`arXiv:2411.09655`), `\label{sec:numerics_flap}`
  (`M172956.tex:1049–1162`): Hypersonic parameters, dynamics, aerodynamic laws, and error bounds.
* `M172956_supplement.tex` (`arXiv:2411.09655`), `\label{eq:model-error-bound-zermelo}`
  (`M172956_supplement.tex:37–155`): Zermelo dynamics, currents, speed QoI, and smooth envelope.

## Formalization Notes
None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2411_09655

private lemma ae_neBot_Ioo {a b : ℝ} (hab : a < b) : (ae (volume.restrict (Ioo a b))).NeBot :=
  ae_neBot.mpr fun h0 ↦ by
    have hm : (volume.restrict (Ioo a b)) univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hm

private lemma continuous_toLp_fin2 {f₀ f₁ : ℝ → ℝ} (h₀ : Continuous f₀) (h₁ : Continuous f₁) :
    Continuous (fun t : ℝ ↦ (!₂[f₀ t, f₁ t] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> assumption)

/-! ### 1. Hypersonic vehicle longitudinal flight benchmark -/

section Hypersonic

local instance instIsFiniteMeasureHypersonicIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 2000)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 2000

/-- Hypersonic vehicle mass $m = 1200\;\mathrm{kg}$. -/
def hypersonicMass : ℝ := 1200
theorem hypersonicMass_def : hypersonicMass = 1200 := by rfl
/-- Hypersonic vehicle reference wing area $A_w = 10\;\mathrm{m}^2$. -/
def hypersonicWingArea : ℝ := 10
theorem hypersonicWingArea_def : hypersonicWingArea = 10 := by rfl
/-- Standard Earth gravitational parameter
$\mu = 3.986 \times 10^{14}\;\mathrm{m}^3/\mathrm{s}^2$. -/
def earthGravParam : ℝ := 3.986e14
theorem earthGravParam_def : earthGravParam = 3.986e14 := by rfl
/-- Nominal Earth radius $R_E = 6.371 \times 10^6\;\mathrm{m}$. -/
def earthRadius : ℝ := 6.371e6
theorem earthRadius_def : earthRadius = 6.371e6 := by rfl

/-- Prescribed angle-of-attack profile $\alpha(t) = (10 - (t / 2000) \cdot 4)(\pi / 180)$ rad. -/
noncomputable def hypersonicAoA (t : ℝ) : ℝ := (10 - (t / 2000) * 4) * (Real.pi / 180)
theorem hypersonicAoA_def (t : ℝ) :
    hypersonicAoA t = (10 - (t / 2000) * 4) * (Real.pi / 180) := by rfl
/-- Exponential atmospheric density profile $\rho(x_2) = 1.225 \exp(-0.14\,x_2)$. -/
noncomputable def hypersonicDensity (x₂ : ℝ) : ℝ := 1.225 * Real.exp (-0.14 * x₂)
theorem hypersonicDensity_def (x₂ : ℝ) :
    hypersonicDensity x₂ = 1.225 * Real.exp (-0.14 * x₂) := by rfl
/-- Dynamic pressure $\overline{q}(x_2, v) = \frac{1}{2} \rho(x_2) v^2$. -/
noncomputable def hypersonicDynPressure (x₂ v : ℝ) : ℝ := (1 / 2) * hypersonicDensity x₂ * v ^ 2
theorem hypersonicDynPressure_def (x₂ v : ℝ) :
    hypersonicDynPressure x₂ v = (1 / 2) * hypersonicDensity x₂ * v ^ 2 := by rfl
/-- Aerodynamic lift $L(x_2, v, c_L) = \overline{q}(x_2, v)\, c_L\, A_w$. -/
noncomputable def hypersonicLift (x₂ v cL : ℝ) : ℝ :=
  hypersonicDynPressure x₂ v * cL * hypersonicWingArea
theorem hypersonicLift_def (x₂ v cL : ℝ) :
    hypersonicLift x₂ v cL = hypersonicDynPressure x₂ v * cL * hypersonicWingArea := by rfl
/-- Aerodynamic drag $D(x_2, v, c_D) = \overline{q}(x_2, v)\, c_D\, A_w$. -/
noncomputable def hypersonicDrag (x₂ v cD : ℝ) : ℝ :=
  hypersonicDynPressure x₂ v * cD * hypersonicWingArea
theorem hypersonicDrag_def (x₂ v cD : ℝ) :
    hypersonicDrag x₂ v cD = hypersonicDynPressure x₂ v * cD * hypersonicWingArea := by rfl
/-- Inverse-square gravitational acceleration $g(x_2) = \mu / (R_E + x_2)^2$. -/
noncomputable def hypersonicGravity (x₂ : ℝ) : ℝ := earthGravParam / (earthRadius + x₂) ^ 2
theorem hypersonicGravity_def (x₂ : ℝ) :
    hypersonicGravity x₂ = earthGravParam / (earthRadius + x₂) ^ 2 := by rfl
/-- Strict positivity of `hypersonicGravity x₂` above Earth's center (`-earthRadius < x₂`). -/
theorem hypersonicGravity_pos {x₂ : ℝ} (hx₂ : -earthRadius < x₂) :
    0 < hypersonicGravity x₂ := by
  have hden : 0 < earthRadius + x₂ := by rw [earthRadius_def] at hx₂ ⊢; linarith
  rw [hypersonicGravity_def, earthGravParam_def]; exact div_pos (by norm_num) (sq_pos_of_pos hden)

/-- True lift coefficient law $C_L^*(\alpha) = -0.04 + 0.8\,\alpha$. -/
def hypersonicTrueCL (α : ℝ) : ℝ := -0.04 + 0.8 * α
theorem hypersonicTrueCL_def (α : ℝ) : hypersonicTrueCL α = -0.04 + 0.8 * α := by rfl
/-- True drag coefficient law $C_D^*(\alpha) = 0.012 - 0.01\,\alpha + 0.6\,\alpha^2$. -/
def hypersonicTrueCD (α : ℝ) : ℝ := 0.012 - 0.01 * α + 0.6 * α ^ 2
theorem hypersonicTrueCD_def (α : ℝ) :
    hypersonicTrueCD α = 0.012 - 0.01 * α + 0.6 * α ^ 2 := by rfl
/-- Perturbed lift coefficient law $C_L^\epsilon(\alpha) = -0.04 + (0.8 + \epsilon)\,\alpha$. -/
def hypersonicPerturbedCL (ε α : ℝ) : ℝ := -0.04 + (0.8 + ε) * α
theorem hypersonicPerturbedCL_def (ε α : ℝ) :
    hypersonicPerturbedCL ε α = -0.04 + (0.8 + ε) * α := by rfl
/-- Perturbed drag coefficient law
$C_D^\epsilon(\alpha) = 0.012 - 0.01\,\alpha + (0.6 - \epsilon)\,\alpha^2$. -/
def hypersonicPerturbedCD (ε α : ℝ) : ℝ := 0.012 - 0.01 * α + (0.6 - ε) * α ^ 2
theorem hypersonicPerturbedCD_def (ε α : ℝ) :
    hypersonicPerturbedCD ε α = 0.012 - 0.01 * α + (0.6 - ε) * α ^ 2 := by rfl

/-- Four-state longitudinal flight ODE right-hand side for state
$x = (x_1, x_2, v, \gamma) \in \mathbb{R}^4$ and $g = (C_L, C_D) \in \mathbb{R}^2$ ($v \ne 0$,
$R_E + x_2 \ne 0$). -/
noncomputable def hypersonicDynamics (_t : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (g : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 2 * Real.cos (x 3), x 2 * Real.sin (x 3),
    -(1 / hypersonicMass) * (hypersonicDrag (x 1) (x 2) (g 1) +
        hypersonicMass * hypersonicGravity (x 1) * Real.sin (x 3)),
    (1 / (hypersonicMass * x 2)) * (hypersonicLift (x 1) (x 2) (g 0) -
        hypersonicMass * hypersonicGravity (x 1) * Real.cos (x 3) +
        hypersonicMass * x 2 ^ 2 * Real.cos (x 3) / (earthRadius + x 1))]
theorem hypersonicDynamics_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (g : EuclideanSpace ℝ (Fin 2)) :
    hypersonicDynamics t x g =
      !₂[x 2 * Real.cos (x 3), x 2 * Real.sin (x 3),
        -(1 / hypersonicMass) * (hypersonicDrag (x 1) (x 2) (g 1) +
            hypersonicMass * hypersonicGravity (x 1) * Real.sin (x 3)),
        (1 / (hypersonicMass * x 2)) * (hypersonicLift (x 1) (x 2) (g 0) -
            hypersonicMass * hypersonicGravity (x 1) * Real.cos (x 3) +
            hypersonicMass * x 2 ^ 2 * Real.cos (x 3) / (earthRadius + x 1))] := by rfl

/-- Initial state $(0, 80, 5, -5\pi / 180) \in \mathbb{R}^4$ of the hypersonic vehicle. -/
noncomputable def hypersonicInitState : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, 80, 5, -5 * Real.pi / 180]
theorem hypersonicInitState_def :
    hypersonicInitState = !₂[0, 80, 5, -5 * Real.pi / 180] := by rfl

/-- Downrange terminal quantity-of-interest map $\phi(x) = x_1 = x_0$. -/
def hypersonicDownrangePhi (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0
theorem hypersonicDownrangePhi_def :
    hypersonicDownrangePhi = fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 := by rfl
@[simp, grind =]
theorem hypersonicDownrangePhi_apply (x : EuclideanSpace ℝ (Fin 4)) :
    hypersonicDownrangePhi x = x 0 := by rfl
/-- Continuous differentiability of `hypersonicDownrangePhi`. -/
theorem contDiff_hypersonicDownrangePhi : ContDiff ℝ 1 hypersonicDownrangePhi := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff

/-- Raw spatially constant aerodynamic coefficient vector $(C_L^*(\alpha(t)), C_D^*(\alpha(t)))$. -/
noncomputable def hypersonicTrueRaw (t : ℝ) (_x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[hypersonicTrueCL (hypersonicAoA t), hypersonicTrueCD (hypersonicAoA t)]
theorem hypersonicTrueRaw_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    hypersonicTrueRaw t x =
      !₂[hypersonicTrueCL (hypersonicAoA t), hypersonicTrueCD (hypersonicAoA t)] := by rfl
/-- Raw spatially constant perturbed aerodynamic coefficient vector
$(C_L^\epsilon(\alpha(t)), C_D^\epsilon(\alpha(t)))$. -/
noncomputable def hypersonicPerturbedRaw (ε t : ℝ) (_x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[hypersonicPerturbedCL ε (hypersonicAoA t), hypersonicPerturbedCD ε (hypersonicAoA t)]
theorem hypersonicPerturbedRaw_def (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    hypersonicPerturbedRaw ε t x =
      !₂[hypersonicPerturbedCL ε (hypersonicAoA t), hypersonicPerturbedCD ε (hypersonicAoA t)] := by
  rfl

private lemma isPreCaratheodoryCk_of_continuous_constX {a b : ℝ} {h : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hh : Continuous h) :
    MeasureTheory.IsPreCaratheodoryCk (volume.restrict (Ioo a b)) 2
      (fun t (_ : EuclideanSpace ℝ (Fin 4)) ↦ h t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.continuousOn (s := Icc a b))
  have hm : MemLp h ⊤ (volume.restrict (Ioo a b)) :=
    memLp_top_of_bound hh.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hC t (Ioo_subset_Icc_self ht))
  exact (MeasureTheory.CaratheodoryCk.isPreCaratheodoryCk_constX (EuclideanSpace ℝ (Fin 4)) 2
    (hm.toLp _)).congr_ae (hm.coeFn_toLp.mono fun _ ht _ ↦ ht)

/-- Order-2 Carathéodory pre-space membership of `hypersonicTrueRaw` on `(0, 2000)`. -/
theorem isPreCaratheodoryCk_hypersonicTrueRaw :
    MeasureTheory.IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 2000)) 2 hypersonicTrueRaw :=
  isPreCaratheodoryCk_of_continuous_constX (continuous_toLp_fin2
    (by unfold hypersonicTrueCL hypersonicAoA; fun_prop)
    (by unfold hypersonicTrueCD hypersonicAoA; fun_prop))

/-- Order-2 Carathéodory pre-space membership of `hypersonicPerturbedRaw ε` on `(0, 2000)`. -/
theorem isPreCaratheodoryCk_hypersonicPerturbedRaw (ε : ℝ) :
    MeasureTheory.IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 2000)) 2
      (hypersonicPerturbedRaw ε) :=
  isPreCaratheodoryCk_of_continuous_constX (continuous_toLp_fin2
    (by unfold hypersonicPerturbedCL hypersonicAoA; fun_prop)
    (by unfold hypersonicPerturbedCD hypersonicAoA; fun_prop))

/-- True hypersonic aerodynamic model in `ComponentSpace 0 2000 (Fin 4) (Fin 2) 2`. -/
noncomputable def hypersonicTrueComp : ComponentSpace 0 2000 (Fin 4) (Fin 2) 2 :=
  MeasureTheory.CaratheodoryCk.mkOfPre hypersonicTrueRaw isPreCaratheodoryCk_hypersonicTrueRaw
theorem hypersonicTrueComp_def :
    hypersonicTrueComp = MeasureTheory.CaratheodoryCk.mkOfPre hypersonicTrueRaw
      isPreCaratheodoryCk_hypersonicTrueRaw := by rfl
/-- Perturbed hypersonic aerodynamic model in `ComponentSpace 0 2000 (Fin 4) (Fin 2) 2`. -/
noncomputable def hypersonicPerturbedComp (ε : ℝ) : ComponentSpace 0 2000 (Fin 4) (Fin 2) 2 :=
  MeasureTheory.CaratheodoryCk.mkOfPre (hypersonicPerturbedRaw ε)
    (isPreCaratheodoryCk_hypersonicPerturbedRaw ε)
theorem hypersonicPerturbedComp_def (ε : ℝ) :
    hypersonicPerturbedComp ε = MeasureTheory.CaratheodoryCk.mkOfPre (hypersonicPerturbedRaw ε)
      (isPreCaratheodoryCk_hypersonicPerturbedRaw ε) := by rfl

/-- Exact almost-everywhere perturbation identity
$(\widehat{g}^\epsilon - g_*)(t, x) = (\epsilon\,\alpha(t), -\epsilon\,\alpha(t)^2)$. -/
theorem rep_hypersonicPerturbedComp_sub_trueComp_ae (ε : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2000), ∀ x : EuclideanSpace ℝ (Fin 4),
      (hypersonicPerturbedComp ε - hypersonicTrueComp).rep t x =
        !₂[ε * hypersonicAoA t, -ε * hypersonicAoA t ^ 2] := by
  filter_upwards [MeasureTheory.CaratheodoryCk.rep_sub_ae
      (hypersonicPerturbedComp ε) hypersonicTrueComp,
    MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae (hypersonicPerturbedRaw ε)
      (isPreCaratheodoryCk_hypersonicPerturbedRaw ε),
    MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae hypersonicTrueRaw
      isPreCaratheodoryCk_hypersonicTrueRaw] with t hsub hp ht x
  rw [hsub x, hypersonicPerturbedComp_def, hypersonicTrueComp_def, hp x, ht x]
  ext i; fin_cases i
  · simp [hypersonicPerturbedRaw, hypersonicTrueRaw, hypersonicPerturbedCL, hypersonicTrueCL]; ring
  · simp [hypersonicPerturbedRaw, hypersonicTrueRaw, hypersonicPerturbedCD, hypersonicTrueCD]; ring

/-- For every $\epsilon \ne 0$, `hypersonicPerturbedComp ε ≠ hypersonicTrueComp`. -/
theorem hypersonicPerturbedComp_ne_trueComp {ε : ℝ} (hε : ε ≠ 0) :
    hypersonicPerturbedComp ε ≠ hypersonicTrueComp := by
  intro heq
  have hne := ae_neBot_Ioo (by norm_num : (0 : ℝ) < 2000)
  have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2000),
      t ∈ Ioo (0 : ℝ) 2000 ∧ ε * hypersonicAoA t = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      rep_hypersonicPerturbedComp_sub_trueComp_ae ε,
      MeasureTheory.CaratheodoryCk.rep_zero_ae (μ := volume.restrict (Ioo (0 : ℝ) 2000))
        (E := EuclideanSpace ℝ (Fin 4)) (F := EuclideanSpace ℝ (Fin 2)) (k := 2)]
      with t hmem hdiff h0
    rw [sub_eq_zero.mpr heq] at hdiff
    exact ⟨hmem, by simpa using congrArg (fun v ↦ v 0) ((hdiff 0).symm.trans (h0 0))⟩
  obtain ⟨t, ht_mem, hmul⟩ := hae.exists
  have haoa : 0 < hypersonicAoA t := by
    rw [hypersonicAoA_def]
    exact mul_pos (by linarith [ht_mem.2]) (div_pos Real.pi_pos (by norm_num))
  exact mul_ne_zero hε haoa.ne' hmul

/-- Componentwise model-error bound `HasComponentwiseModelErrorBound` for the hypersonic vehicle
with exact componentwise majorant $(|\epsilon|\,|\alpha(t)|, |\epsilon|\,\alpha(t)^2)$. -/
theorem hasComponentwiseModelErrorBound_hypersonic (ε : ℝ) :
    HasComponentwiseModelErrorBound 0 2000 Set.univ
      (hypersonicPerturbedComp ε).rep hypersonicTrueComp.rep
      (fun t _ ↦ !₂[|ε| * |hypersonicAoA t|, |ε| * hypersonicAoA t ^ 2]) := by
  filter_upwards [MeasureTheory.CaratheodoryCk.rep_sub_ae
      (hypersonicPerturbedComp ε) hypersonicTrueComp,
    rep_hypersonicPerturbedComp_sub_trueComp_ae ε] with t hsub hval x _ j
  have hdiff := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) ((hsub x).symm.trans (hval x))
  simp only [PiLp.sub_apply] at hdiff; rw [hdiff]; fin_cases j
  · simp [abs_mul]
  · simp [abs_mul, abs_of_nonneg (sq_nonneg (hypersonicAoA t))]

end Hypersonic

/-! ### 2. Zermelo's river navigation problem and globally smooth coupled envelope -/

section Zermelo

local instance instIsFiniteMeasureZermeloIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- Prescribed boat heading input $u(t) = (1 - 2t)\pi / 3$ in radians. -/
noncomputable def zermeloHeading (t : ℝ) : ℝ := (1 - 2 * t) * Real.pi / 3
theorem zermeloHeading_def (t : ℝ) : zermeloHeading t = (1 - 2 * t) * Real.pi / 3 := by rfl
/-- Exact Zermelo river navigation ODE right-hand side
$f(t, x, g) = (\cos u(t) + g_0\, x_2, \sin u(t))$ on $\mathbb{R}^2 \times \mathbb{R}^1$. -/
noncomputable def zermeloDynamics (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (zermeloHeading t) + g 0 * x 1, Real.sin (zermeloHeading t)]
theorem zermeloDynamics_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 1)) :
    zermeloDynamics t x g =
      !₂[Real.cos (zermeloHeading t) + g 0 * x 1, Real.sin (zermeloHeading t)] := by rfl

/-- Arc-length speed integrand $\|f(t, x, g)\|_2$ for the total distance traveled QoI. -/
noncomputable def zermeloSpeedIntegrand (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖zermeloDynamics t x g‖
theorem zermeloSpeedIntegrand_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 1)) :
    zermeloSpeedIntegrand t x g = ‖zermeloDynamics t x g‖ := by rfl
/-- Explicit radical formula $\sqrt{(\cos u(t) + g_0\,x_2)^2 + \sin^2 u(t)}$ for
`zermeloSpeedIntegrand`. -/
theorem zermeloSpeedIntegrand_eq_sqrt (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 1)) :
    zermeloSpeedIntegrand t x g =
      Real.sqrt ((Real.cos (zermeloHeading t) + g 0 * x 1) ^ 2 +
        Real.sin (zermeloHeading t) ^ 2) := by
  rw [zermeloSpeedIntegrand_def, zermeloDynamics_def, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Origin initial state $(0, 0) \in \mathbb{R}^2$ for Zermelo's problem. -/
noncomputable def zermeloInitState : EuclideanSpace ℝ (Fin 2) := 0
theorem zermeloInitState_def : zermeloInitState = 0 := by rfl
/-- True cubic river current profile $g_*(x_1) = 2 + 10\,x_1 - (x_1 - 2)^3$. -/
def zermeloTrueCurrent (x₁ : ℝ) : ℝ := 2 + 10 * x₁ - (x₁ - 2) ^ 3
theorem zermeloTrueCurrent_def (x₁ : ℝ) :
    zermeloTrueCurrent x₁ = 2 + 10 * x₁ - (x₁ - 2) ^ 3 := by rfl
/-- Perturbed cubic river current profile
$\widehat{g}^\epsilon(x_1) = 2 + 10\,x_1 - (1 - \epsilon)(x_1 - 2)^3$. -/
def zermeloApproxCurrent (ε x₁ : ℝ) : ℝ := 2 + 10 * x₁ - (1 - ε) * (x₁ - 2) ^ 3
theorem zermeloApproxCurrent_def (ε x₁ : ℝ) :
    zermeloApproxCurrent ε x₁ = 2 + 10 * x₁ - (1 - ε) * (x₁ - 2) ^ 3 := by rfl
/-- Exact algebraic perturbation identity
$\widehat{g}^\epsilon(x_1) - g_*(x_1) = \epsilon (x_1 - 2)^3$. -/
@[simp, grind =]
theorem zermeloApproxCurrent_sub_trueCurrent (ε x₁ : ℝ) :
    zermeloApproxCurrent ε x₁ - zermeloTrueCurrent x₁ = ε * (x₁ - 2) ^ 3 := by
  rw [zermeloApproxCurrent_def, zermeloTrueCurrent_def]; ring

/-- Ball-wise component Lipschitz bound $\|f(t, x, g_1) - f(t, x, g_2)\|_2 \le 4\,\|g_1 - g_2\|_2$
on any closed ball $\overline{\mathcal{B}}_R(0) \subset \mathbb{R}^2$ of radius $R \le 4$. -/
theorem norm_zermeloDynamics_sub_le_four_mul {R : ℝ} (hR : R ≤ 4) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖zermeloDynamics t x g₁ - zermeloDynamics t x g₂‖ ≤ 4 * ‖g₁ - g₂‖ := by
  have hx1 : |x 1| ≤ 4 := by
    have hc : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    linarith [mem_closedBall_zero_iff.mp hx]
  have hdiff : zermeloDynamics t x g₁ - zermeloDynamics t x g₂ = !₂[(g₁ 0 - g₂ 0) * x 1, 0] := by
    ext i; fin_cases i <;> simp [zermeloDynamics]; ring
  have hg : ‖g₁ - g₂‖ = |g₁ 0 - g₂ 0| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hdiff, hg, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)

/-- Globally smooth state-coupled Zermelo envelope dynamics
$f_{\mathrm{bdd}}(t, x, g) = (\cos u(t) + \frac{8}{\pi} \arctan(g_0) \sin x_2, \sin u(t))$
satisfying `HasDynamicsC1Assumptions 0 1` on $\mathbb{R}^2 \times \mathbb{R}^1$. -/
noncomputable def zermeloBoundedDynamics (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (zermeloHeading t) + (8 / Real.pi) * Real.arctan (g 0) * Real.sin (x 1),
    Real.sin (zermeloHeading t)]
theorem zermeloBoundedDynamics_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 1)) :
    zermeloBoundedDynamics t x g =
      !₂[Real.cos (zermeloHeading t) + (8 / Real.pi) * Real.arctan (g 0) * Real.sin (x 1),
        Real.sin (zermeloHeading t)] := by rfl

private noncomputable abbrev proj20 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
private noncomputable abbrev proj21 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
private noncomputable abbrev proj10 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
private noncomputable def e20 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

private lemma norm_e20 : ‖e20‖ = 1 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num [e20]
private lemma abs_arctan_le_pi_div_two (s : ℝ) : |Real.arctan s| ≤ Real.pi / 2 :=
  abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan s).le, (Real.arctan_lt_pi_div_two s).le⟩
private lemma abs_arctan_sub_two_le (s : ℝ) : |Real.arctan s - 2| ≤ Real.pi / 2 + 2 :=
  (abs_sub _ _).trans (add_le_add (abs_arctan_le_pi_div_two s) (by norm_num))
private lemma inv_one_add_sq_le_one (s : ℝ) : 1 / (1 + s ^ 2) ≤ 1 :=
  div_le_one_of_le₀ (by linarith [sq_nonneg s]) (by positivity)

private lemma abs_arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have hlip : LipschitzWith 1 Real.arctan :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun s ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.deriv_arctan, Real.norm_eq_abs,
        abs_of_pos (div_pos zero_lt_one (by positivity : 0 < 1 + s ^ 2))]
      exact inv_one_add_sq_le_one s
  simpa [Real.dist_eq] using hlip.dist_le_mul a b

private lemma hasDerivAt_inv_one_add_sq (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 / (1 + u ^ 2)) (-2 * s / (1 + s ^ 2) ^ 2) s := by
  have hsq : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * s) s :=
    ((hasDerivAt_pow 2 s).const_add 1).congr_deriv (by ring)
  have heq : (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) = fun u : ℝ ↦ 1 / (1 + u ^ 2) :=
    funext fun _ ↦ (one_div _).symm
  exact heq ▸ (hsq.inv (by positivity : (1 : ℝ) + s ^ 2 ≠ 0)).congr_deriv (by ring)

private lemma abs_deriv_inv_one_add_sq_le (s : ℝ) : |-2 * s / (1 + s ^ 2) ^ 2| ≤ 1 := by
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (1 + s ^ 2) ^ 2)]
  have hnum : |(-2 : ℝ)| * |s| ≤ 1 + s ^ 2 := by
    rw [show |(-2 : ℝ)| * |s| = 1 + s ^ 2 - (|s| - 1) ^ 2 by
      rw [show |(-2 : ℝ)| = 2 by norm_num, sub_sq, sq_abs]; ring]
    exact sub_le_self _ (sq_nonneg _)
  have hden : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left (by linarith [sq_nonneg s] : 1 ≤ 1 + s ^ 2)
      (by positivity : 0 ≤ 1 + s ^ 2)
  exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)

private lemma abs_inv_one_add_sq_sub_le (a b : ℝ) :
    |1 / (1 + a ^ 2) - 1 / (1 + b ^ 2)| ≤ |a - b| := by
  have hlip : LipschitzWith 1 (fun s : ℝ ↦ 1 / (1 + s ^ 2)) :=
    lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_inv_one_add_sq s).differentiableAt)
      fun s ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hasDerivAt_inv_one_add_sq s).deriv,
          Real.norm_eq_abs]; exact abs_deriv_inv_one_add_sq_le s
  simpa [Real.dist_eq] using hlip.dist_le_mul a b

private lemma fderiv_zermeloBounded_x (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun u ↦ zermeloBoundedDynamics t u y) x =
      ((8 / Real.pi) * Real.arctan (y 0) * Real.cos (x 1)) • proj21.smulRight e20 := by
  let c : ℝ := (8 / Real.pi) * Real.arctan (y 0)
  have hd_sin := (Real.hasDerivAt_sin (proj21 x)).comp_hasFDerivAt x proj21.hasFDerivAt
  have hd_vec := (((hd_sin.const_mul c).const_add (Real.cos (zermeloHeading t))).smul_const
    e20).add_const !₂[0, Real.sin (zermeloHeading t)]
  rw [show (fun u ↦ zermeloBoundedDynamics t u y) =
      fun u ↦ (Real.cos (zermeloHeading t) + c * (Real.sin ∘ ⇑proj21) u) • e20 +
        !₂[0, Real.sin (zermeloHeading t)] by
    ext u i; fin_cases i <;> simp [zermeloBoundedDynamics, e20, proj21, c]]
  refine hd_vec.fderiv.trans ?_; ext v i; simp [c, proj21, mul_assoc]

private lemma fderiv_zermeloBounded_y (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun v ↦ zermeloBoundedDynamics t x v) y =
      ((8 / Real.pi) * (1 / (1 + y 0 ^ 2)) * Real.sin (x 1)) • proj10.smulRight e20 := by
  have hd_atan := (Real.hasDerivAt_arctan (proj10 y)).comp_hasFDerivAt y proj10.hasFDerivAt
  have hd_vec := ((((hd_atan.const_mul (8 / Real.pi)).mul_const (Real.sin (x 1))).const_add
    (Real.cos (zermeloHeading t))).smul_const e20).add_const !₂[0, Real.sin (zermeloHeading t)]
  rw [show (fun v ↦ zermeloBoundedDynamics t x v) =
      fun v ↦ (Real.cos (zermeloHeading t) +
          (8 / Real.pi) * (Real.arctan ∘ ⇑proj10) v * Real.sin (x 1)) • e20 +
        !₂[0, Real.sin (zermeloHeading t)] by
    ext v i; fin_cases i <;> simp [zermeloBoundedDynamics, e20, proj10]]
  refine hd_vec.fderiv.trans ?_; ext w i; simp [proj10, mul_assoc, mul_comm, mul_left_comm]

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ ca cb da db : ℝ}
    (hca : 0 ≤ ca) (hcb : 0 ≤ cb) (hada : |a₁ - a₂| ≤ da) (hbdb : |b₁ - b₂| ≤ db)
    (ha₂ : |a₂| ≤ ca) (hb₁ : |b₁| ≤ cb) :
    |a₁ * b₁ - a₂ * b₂| ≤ cb * da + ca * db := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm]; exact mul_le_mul hb₁ hada (abs_nonneg _) hcb
  · rw [abs_mul]; exact mul_le_mul ha₂ hbdb (abs_nonneg _) hca

/-- The smooth state-coupled Zermelo envelope dynamics satisfy `HasDynamicsC1Assumptions 0 1` on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasDynamicsC1Assumptions_zermeloBoundedDynamics :
    HasDynamicsC1Assumptions 0 1 zermeloBoundedDynamics := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h8pi_pos : 0 < 8 / Real.pi := div_pos (by norm_num) hpi
  have hc_head : Continuous zermeloHeading := by unfold zermeloHeading; fun_prop
  have hx_le : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2), |x₁ 1 - x₂ 1| ≤ ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 1
  have hy_le : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 1), |y₁ 0 - y₂ 0| ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) 0
  have hp_norm : ∀ {d : ℕ} (i : Fin d),
      ‖(EuclideanSpace.proj (𝕜 := ℝ) i).smulRight e20‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_e20, mul_one, one_mul]
      exact PiLp.norm_apply_le v i
  have hsat_bd : ∀ s : ℝ, |(8 / Real.pi) * Real.arctan s| ≤ 4 := fun s ↦ by
    rw [abs_mul, abs_of_pos h8pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_arctan_le_pi_div_two s) h8pi_pos.le).trans_eq
      (by field_simp [hpi.ne']; ring)
  have hsat_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 1),
      |(8 / Real.pi) * Real.arctan (y₁ 0) - (8 / Real.pi) * Real.arctan (y₂ 0)| ≤
        (8 / Real.pi) * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    rw [← mul_sub, abs_mul, abs_of_pos h8pi_pos]
    exact mul_le_mul_of_nonneg_left ((abs_arctan_sub_le _ _).trans (hy_le y₁ y₂)) h8pi_pos.le
  have hcont_t : ∀ x y, Continuous (fun t ↦ zermeloBoundedDynamics t x y) := fun x y ↦
    continuous_toLp_fin2 ((Real.continuous_cos.comp hc_head).add continuous_const)
      (Real.continuous_sin.comp hc_head)
  have hc1_xy : ∀ t, ContDiff ℝ 1 (Function.uncurry (zermeloBoundedDynamics t)) := fun t ↦ by
    rw [show Function.uncurry (zermeloBoundedDynamics t) =
        fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
          (EuclideanSpace.equiv (Fin 2) ℝ).symm
            ![Real.cos (zermeloHeading t) +
                (8 / Real.pi) * Real.arctan (proj10 p.2) * Real.sin (proj21 p.1),
              Real.sin (zermeloHeading t)] from funext fun _ ↦ by ext i; fin_cases i <;> rfl]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const.add ((contDiff_const.mul
        (Real.contDiff_arctan.comp (proj10.contDiff.comp contDiff_snd))).mul
        (Real.contDiff_sin.comp (proj21.contDiff.comp contDiff_fst)))
    · exact contDiff_const
  refine ⟨⟨fun _ ↦ 5, fun _ ↦ 4 + 8 / Real.pi,
      ⟨ae_of_all _ fun t ↦ (hc1_xy t).continuous, fun x y ↦ (hcont_t x y).aestronglyMeasurable,
        memLp_const 5, ae_of_all _ fun t x y ↦ ?_⟩,
      ⟨memLp_const (4 + 8 / Real.pi), ae_of_all _ fun t x₁ x₂ y₁ y₂ ↦ ?_⟩, memLp_top_const 5⟩,
    ⟨⟨ae_of_all _ hc1_xy, fun x y ↦ (hcont_t x y).aestronglyMeasurable⟩,
      ⟨1, zero_lt_one, ae_of_all _ fun t ↦ ?_⟩,
      fun _ _ ↦ ⟨4 + 16 / Real.pi, by positivity,
        ae_of_all _ fun t x₁ _ x₂ _ y₁ _ y₂ _ ↦ ?_⟩⟩⟩
  · have hsplit : zermeloBoundedDynamics t x y =
        !₂[Real.cos (zermeloHeading t), Real.sin (zermeloHeading t)] +
          ((8 / Real.pi) * Real.arctan (y 0) * Real.sin (x 1)) • e20 := by
      ext i; fin_cases i <;> simp [zermeloBoundedDynamics, e20]
    have htrig : ‖(!₂[Real.cos (zermeloHeading t), Real.sin (zermeloHeading t)] :
        EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    have hle := (hsplit ▸ norm_add_le _ _).trans_eq
      (by rw [htrig, norm_smul, norm_e20, mul_one, Real.norm_eq_abs, abs_mul])
    linarith [hle, mul_le_mul (hsat_bd (y 0)) (Real.abs_sin_le_one (x 1)) (abs_nonneg _)
      (by norm_num), norm_nonneg y]
  · rw [show zermeloBoundedDynamics t x₁ y₁ - zermeloBoundedDynamics t x₂ y₂ =
        ((8 / Real.pi) * Real.arctan (y₁ 0) * Real.sin (x₁ 1) -
          (8 / Real.pi) * Real.arctan (y₂ 0) * Real.sin (x₂ 1)) • e20 by
      ext i; fin_cases i <;> simp [zermeloBoundedDynamics, e20],
      norm_smul, norm_e20, mul_one, Real.norm_eq_abs]
    have hbd := abs_mul_sub_mul_le (by norm_num) zero_le_one (hsat_lip y₁ y₂)
      ((Real.abs_sin_sub_sin_le _ _).trans (hx_le x₁ x₂)) (hsat_bd _) (Real.abs_sin_le_one _)
    rw [one_mul] at hbd; dsimp only
    rw [show (4 + 8 / Real.pi) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) = 4 * ‖x₁ - x₂‖ + 4 * ‖y₁ - y₂‖ +
        (8 / Real.pi * ‖x₁ - x₂‖) + (8 / Real.pi * ‖y₁ - y₂‖) by ring]
    linarith [hbd, mul_nonneg h8pi_pos.le (norm_nonneg (x₁ - x₂)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg (y₁ - y₂))]
  · rw [fderiv_zermeloBounded_x, fderiv_zermeloBounded_y]; simp [Real.arctan_zero, Real.sin_zero]
  · rw [fderiv_zermeloBounded_x, fderiv_zermeloBounded_x, fderiv_zermeloBounded_y,
      fderiv_zermeloBounded_y, ← sub_smul, ← sub_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hdx := abs_mul_sub_mul_le (by norm_num) zero_le_one (hsat_lip y₁ y₂)
      ((Real.abs_cos_sub_cos_le _ _).trans (hx_le x₁ x₂)) (hsat_bd _) (Real.abs_cos_le_one (x₁ 1))
    have hinv_lip : |(8 / Real.pi) * (1 / (1 + y₁ 0 ^ 2)) - (8 / Real.pi) * (1 / (1 + y₂ 0 ^ 2))| ≤
        (8 / Real.pi) * ‖y₁ - y₂‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos h8pi_pos]
      exact mul_le_mul_of_nonneg_left ((abs_inv_one_add_sq_sub_le _ _).trans (hy_le y₁ y₂))
        h8pi_pos.le
    have hinv_bd : |(8 / Real.pi) * (1 / (1 + y₂ 0 ^ 2))| ≤ 8 / Real.pi := by
      rw [abs_mul, abs_of_pos h8pi_pos,
        abs_of_pos (div_pos zero_lt_one (by positivity : 0 < 1 + y₂ 0 ^ 2))]
      exact mul_le_of_le_one_right h8pi_pos.le (inv_one_add_sq_le_one _)
    have hdy := abs_mul_sub_mul_le h8pi_pos.le zero_le_one hinv_lip
      ((Real.abs_sin_sub_sin_le _ _).trans (hx_le x₁ x₂)) hinv_bd (Real.abs_sin_le_one (x₁ 1))
    have h1le := (mul_le_of_le_one_right (abs_nonneg _) (hp_norm (1 : Fin 2))).trans hdx
    have h2le := (mul_le_of_le_one_right (abs_nonneg _) (hp_norm (0 : Fin 1))).trans hdy
    rw [one_mul] at h1le h2le
    rw [show (4 + 16 / Real.pi) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) = 4 * ‖x₁ - x₂‖ + 4 * ‖y₁ - y₂‖ +
        2 * (8 / Real.pi * ‖x₁ - x₂‖) + 2 * (8 / Real.pi * ‖y₁ - y₂‖) by ring]
    linarith [h1le, h2le, mul_nonneg h8pi_pos.le (norm_nonneg (x₁ - x₂)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg (y₁ - y₂))]

private noncomputable def fin1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := !₂[r]; invFun v := v 0
  map_add' _ _ := by ext i; fin_cases i; simp
  map_smul' _ _ := by ext i; fin_cases i; simp
  left_inv _ := by simp
  right_inv v := by ext i; fin_cases i; simp
  norm_map' _ := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma isPreCaratheodoryCk_of_scalar_coord0 {μ : Measure ℝ} {k : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ k φ) (hbd : ∀ n ≤ k, ∃ C : ℝ, ∀ s : ℝ, |iteratedDeriv n φ s| ≤ C) :
    MeasureTheory.IsPreCaratheodoryCk μ k
      (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ (!₂[φ (x 0)] : EuclideanSpace ℝ (Fin 1))) := by
  let S : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearMap.id ℝ ℝ).smulRight e20
  have hPS : Function.RightInverse S proj20 := fun r ↦ by simp [proj20, S, e20]
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (!₂[φ (x 0)] : EuclideanSpace ℝ (Fin 1))) =
      fin1Equiv ∘ (φ ∘ proj20) := rfl
  refine ⟨ae_of_all μ fun _ ↦ heq ▸ fin1Equiv.contDiff.comp (hφ.comp proj20.contDiff),
    fun _ ↦ aestronglyMeasurable_const, fun n hn ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbd n hn
  refine (essSup_le_of_ae_le (ENNReal.ofReal (max C 0 * ‖proj20‖ ^ n))
    (ae_of_all μ fun _ ↦ iSup_le fun x ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_norm, heq, fin1Equiv.norm_iteratedFDeriv_comp_left]
  refine ENNReal.ofReal_le_ofReal ((proj20.norm_iteratedFDeriv_comp_right_le_of_rightInverse S hPS
    φ x n).trans ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left C 0)) (by positivity)

private noncomputable def zermeloSatCurrent (c s : ℝ) : ℝ :=
  2 + 10 * Real.arctan s + c * (Real.arctan s - 2) ^ 3

private lemma isPreCaratheodoryCk_zermeloSat (c : ℝ) :
    MeasureTheory.IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) 2
      (fun _t (x : EuclideanSpace ℝ (Fin 2)) ↦
        (!₂[zermeloSatCurrent c (x 0)] : EuclideanSpace ℝ (Fin 1))) := by
  let M : ℝ := Real.pi / 2 + 2
  let d1 : ℝ → ℝ := fun s ↦ (10 + 3 * c * (Real.arctan s - 2) ^ 2) * (1 / (1 + s ^ 2))
  let d2 : ℝ → ℝ := fun s ↦ 6 * c * (Real.arctan s - 2) * (1 / (1 + s ^ 2)) ^ 2 +
    (10 + 3 * c * (Real.arctan s - 2) ^ 2) * (-2 * s / (1 + s ^ 2) ^ 2)
  have hd1 : ∀ s, HasDerivAt (zermeloSatCurrent c) (d1 s) s := fun s ↦ by
    have hatan := Real.hasDerivAt_arctan s
    exact (((hatan.const_mul 10).const_add 2).add
      (((hatan.sub_const 2).pow 3).const_mul c)).congr_deriv (by dsimp [d1]; ring)
  have hd2 : ∀ s, HasDerivAt d1 (d2 s) s := fun s ↦
    ((((((Real.hasDerivAt_arctan s).sub_const 2).pow 2).const_mul (3 * c)).const_add 10).mul
      (hasDerivAt_inv_one_add_sq s)).congr_deriv (by dsimp [d2]; ring)
  have hA_bd : ∀ s : ℝ, |10 + 3 * c * (Real.arctan s - 2) ^ 2| ≤ 10 + 3 * |c| * M ^ 2 := fun s ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, show |(10 : ℝ)| = 10 by norm_num, show |(3 : ℝ)| = 3 by norm_num]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_arctan_sub_two_le s) 2)
      (mul_nonneg (by norm_num) (abs_nonneg c)))
  have hc2 : ContDiff ℝ 2 (zermeloSatCurrent c) :=
    (contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)).add
      (contDiff_const.mul ((Real.contDiff_arctan.sub contDiff_const).pow 3))
  refine isPreCaratheodoryCk_of_scalar_coord0 hc2 fun n hn ↦ ?_
  interval_cases n
  · refine ⟨2 + 10 * (Real.pi / 2) + |c| * M ^ 3, fun s ↦ ?_⟩
    rw [iteratedDeriv_zero]; unfold zermeloSatCurrent
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, show |(10 : ℝ)| = 10 by norm_num]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_arctan_le_pi_div_two s) (by norm_num))
    · rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_arctan_sub_two_le s) 3) (abs_nonneg c)
  · refine ⟨10 + 3 * |c| * M ^ 2, fun s ↦ ?_⟩
    rw [iteratedDeriv_one, (hd1 s).deriv]; dsimp only [d1]
    rw [abs_mul, abs_of_pos (div_pos zero_lt_one (by positivity : 0 < 1 + s ^ 2))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_one_add_sq_le_one s)).trans (hA_bd s)
  · refine ⟨6 * |c| * M + (10 + 3 * |c| * M ^ 2), fun s ↦ ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (zermeloSatCurrent c) = d1 from funext fun u ↦ (hd1 u).deriv, (hd2 s).deriv]
    dsimp only [d2]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hinv2 : |(1 / (1 + s ^ 2)) ^ 2| ≤ 1 := by
        rw [abs_pow, abs_of_pos (div_pos zero_lt_one (by positivity : 0 < 1 + s ^ 2))]
        exact pow_le_one₀ (by positivity) (inv_one_add_sq_le_one s)
      rw [abs_mul, abs_mul, abs_mul, show |(6 : ℝ)| = 6 by norm_num]
      exact (mul_le_of_le_one_right (by positivity) hinv2).trans
        (mul_le_mul_of_nonneg_left (abs_arctan_sub_two_le s)
          (mul_nonneg (by norm_num) (abs_nonneg c)))
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_deriv_inv_one_add_sq_le s)).trans (hA_bd s)

/-- Raw state-dependent river-current map $(t, x) \mapsto (g_*(\arctan x_1))$. -/
noncomputable def zermeloBoundedTrueRaw (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) := !₂[zermeloTrueCurrent (Real.arctan (x 0))]
theorem zermeloBoundedTrueRaw_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    zermeloBoundedTrueRaw t x = !₂[zermeloTrueCurrent (Real.arctan (x 0))] := by rfl
/-- Raw state-dependent perturbed river-current map
$(t, x) \mapsto (\widehat{g}^\epsilon(\arctan x_1))$. -/
noncomputable def zermeloBoundedApproxRaw (ε _t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) := !₂[zermeloApproxCurrent ε (Real.arctan (x 0))]
theorem zermeloBoundedApproxRaw_def (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    zermeloBoundedApproxRaw ε t x = !₂[zermeloApproxCurrent ε (Real.arctan (x 0))] := by rfl

/-- Order-2 Carathéodory pre-space membership of `zermeloBoundedTrueRaw` on `(0, 1)`. -/
theorem isPreCaratheodoryCk_zermeloBoundedTrueRaw :
    MeasureTheory.IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) 2
      zermeloBoundedTrueRaw := by
  refine (isPreCaratheodoryCk_zermeloSat (-1)).congr_ae (ae_of_all _ fun t x ↦ ?_)
  ext i; fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    zermeloBoundedTrueRaw_def, zermeloTrueCurrent_def, zermeloSatCurrent]; ring

/-- Order-2 Carathéodory pre-space membership of `zermeloBoundedApproxRaw ε` on `(0, 1)`. -/
theorem isPreCaratheodoryCk_zermeloBoundedApproxRaw (ε : ℝ) :
    MeasureTheory.IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) 2
      (zermeloBoundedApproxRaw ε) := by
  refine (isPreCaratheodoryCk_zermeloSat (-(1 - ε))).congr_ae (ae_of_all _ fun t x ↦ ?_)
  ext i; fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    zermeloBoundedApproxRaw_def, zermeloApproxCurrent_def, zermeloSatCurrent]; ring

/-- True saturated Zermelo river-current component in `ComponentSpace 0 1 (Fin 2) (Fin 1) 2`. -/
noncomputable def zermeloBoundedTrueComp : ComponentSpace 0 1 (Fin 2) (Fin 1) 2 :=
  MeasureTheory.CaratheodoryCk.mkOfPre zermeloBoundedTrueRaw
    isPreCaratheodoryCk_zermeloBoundedTrueRaw
theorem zermeloBoundedTrueComp_def :
    zermeloBoundedTrueComp = MeasureTheory.CaratheodoryCk.mkOfPre zermeloBoundedTrueRaw
      isPreCaratheodoryCk_zermeloBoundedTrueRaw := by rfl
/-- Perturbed saturated Zermelo river-current component in
`ComponentSpace 0 1 (Fin 2) (Fin 1) 2`. -/
noncomputable def zermeloBoundedApproxComp (ε : ℝ) : ComponentSpace 0 1 (Fin 2) (Fin 1) 2 :=
  MeasureTheory.CaratheodoryCk.mkOfPre (zermeloBoundedApproxRaw ε)
    (isPreCaratheodoryCk_zermeloBoundedApproxRaw ε)
theorem zermeloBoundedApproxComp_def (ε : ℝ) :
    zermeloBoundedApproxComp ε = MeasureTheory.CaratheodoryCk.mkOfPre (zermeloBoundedApproxRaw ε)
      (isPreCaratheodoryCk_zermeloBoundedApproxRaw ε) := by rfl

/-- For every $\epsilon \ne 0$, `zermeloBoundedApproxComp ε ≠ zermeloBoundedTrueComp`. -/
theorem zermeloBoundedApproxComp_ne_trueComp {ε : ℝ} (hε : ε ≠ 0) :
    zermeloBoundedApproxComp ε ≠ zermeloBoundedTrueComp := by
  intro heq
  have hne := ae_neBot_Ioo (by norm_num : (0 : ℝ) < 1)
  have hae : ∀ᵐ _t ∂volume.restrict (Ioo (0 : ℝ) 1), (-8 : ℝ) * ε = 0 := by
    filter_upwards [MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae (zermeloBoundedApproxRaw ε)
        (isPreCaratheodoryCk_zermeloBoundedApproxRaw ε),
      MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae zermeloBoundedTrueRaw
        isPreCaratheodoryCk_zermeloBoundedTrueRaw] with t hp ht
    have hrep : (zermeloBoundedApproxComp ε).rep t 0 = zermeloBoundedTrueComp.rep t 0 := by rw [heq]
    rw [zermeloBoundedApproxComp_def, zermeloBoundedTrueComp_def, hp 0, ht 0] at hrep
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hrep
    simp only [zermeloBoundedApproxRaw_def, zermeloBoundedTrueRaw_def, WithLp.ofLp_zero,
      Pi.zero_apply, Real.arctan_zero, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      zermeloApproxCurrent_def, zermeloTrueCurrent_def] at h0
    linarith
  exact (mul_ne_zero (by norm_num) hε) hae.exists.choose_spec

/-- Pointwise river-current model-error majorant
$\epsilon_{\mathrm{bdd}}(t, x) = (|\epsilon|\,|\arctan x_1 - 2|^3) \in \mathbb{R}^1$. -/
noncomputable def zermeloBoundedErrorBound (ε _t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) := !₂[|ε| * |Real.arctan (x 0) - 2| ^ 3]
theorem zermeloBoundedErrorBound_def (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    zermeloBoundedErrorBound ε t x = !₂[|ε| * |Real.arctan (x 0) - 2| ^ 3] := by rfl

/-- Exact state-dependent `HasComponentwiseModelErrorBound` for saturated Zermelo river-current
components on `(0, 1) × ℝ²`. -/
theorem hasComponentwiseModelErrorBound_zermeloBounded (ε : ℝ) :
    HasComponentwiseModelErrorBound 0 1 Set.univ
      (zermeloBoundedApproxComp ε).rep zermeloBoundedTrueComp.rep (zermeloBoundedErrorBound ε) := by
  filter_upwards [MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae (zermeloBoundedApproxRaw ε)
      (isPreCaratheodoryCk_zermeloBoundedApproxRaw ε),
    MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae zermeloBoundedTrueRaw
      isPreCaratheodoryCk_zermeloBoundedTrueRaw] with t hp ht x _ j
  rw [zermeloBoundedApproxComp_def, zermeloBoundedTrueComp_def, hp x, ht x]; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    zermeloBoundedApproxRaw_def, zermeloBoundedTrueRaw_def, zermeloBoundedErrorBound_def,
    zermeloApproxCurrent_sub_trueCurrent, abs_mul, abs_pow, le_rfl]

/-- Along any measurable trajectory `x`, `t ↦ zermeloBoundedErrorBound ε t (x t)` is in
`L^\infty(Ioo 0 1)`. -/
theorem memLp_top_zermeloBoundedErrorBound_along (ε : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : AEStronglyMeasurable x (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun t ↦ zermeloBoundedErrorBound ε t (x t)) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      fin1Equiv (|ε| * |Real.arctan (proj20 z) - 2| ^ 3)) :=
    fin1Equiv.continuous.comp (continuous_const.mul
      (((Real.continuous_arctan.comp proj20.continuous).sub continuous_const).abs.pow 3))
  refine memLp_top_of_bound (hcont.comp_aestronglyMeasurable hx)
    (|ε| * (Real.pi / 2 + 2) ^ 3) (ae_of_all _ fun t ↦ ?_)
  change ‖fin1Equiv (|ε| * |Real.arctan (x t 0) - 2| ^ 3)‖ ≤ _
  rw [fin1Equiv.norm_map, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_arctan_sub_two_le _) 3) (abs_nonneg ε)

/-- Uniform constant-in-$(t, x)$ `HasComponentwiseModelErrorBound` for `zermeloBoundedApproxComp ε`
and `zermeloBoundedTrueComp` with explicit `L^\infty` constant majorant
$|\epsilon| (\pi / 2 + 2)^3$. -/
theorem hasComponentwiseModelErrorBound_zermeloBounded_const (ε : ℝ) :
    HasComponentwiseModelErrorBound 0 1 Set.univ
      (zermeloBoundedApproxComp ε).rep zermeloBoundedTrueComp.rep
      (fun _ _ ↦ !₂[|ε| * (Real.pi / 2 + 2) ^ 3]) ∧
    MemLp (fun _ : ℝ ↦ (!₂[|ε| * (Real.pi / 2 + 2) ^ 3] : EuclideanSpace ℝ (Fin 1))) ⊤
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ⟨(hasComponentwiseModelErrorBound_zermeloBounded ε).mono fun t ht x hx j ↦ ?_,
    memLp_top_const _⟩
  fin_cases j; refine (ht x hx 0).trans ?_
  simp only [Fin.isValue, zermeloBoundedErrorBound_def, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_arctan_sub_two_le _) 3) (abs_nonneg ε)

end Zermelo

end Papers.arxiv_2411_09655
