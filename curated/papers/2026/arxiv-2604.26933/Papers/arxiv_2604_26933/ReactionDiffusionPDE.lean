module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi,
   "Data-driven discovery of polynomial ODEs with provably bounded solutions", arXiv:2604.26933v1,
   https://arxiv.org/abs/2604.26933v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AbsorbingSet
public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Absorbing Ellipsoid for the One-Dimensional Reaction--Diffusion PDE

This module formalizes the one-dimensional two-species reaction--diffusion PDE system and its
infinite-dimensional absorbing ellipsoid in $L^2(-1, 1) \times L^2(-1, 1)$ from
`arXiv:2604.26933` (`\label{ss:reacDiff-pde}`, `\label{app:pde-boundedness}`).

On the spatial domain $(-1, 1)$ with diffusion coefficient $D = 0.1289228$, the PDE system
(`\label{e:rd-pde}`) is
$$r_t = D r_{\xi\xi} + 100(s - r^2 - r^3), \qquad s_t = D s_{\xi\xi} - r + 0.01,$$
subject to the inhomogeneous Dirichlet boundary conditions $r(\pm 1, t) = -2$ and
$s(\pm 1, t) = -4$. Using the shifted quadratic Lyapunov functional
$$v(r, s) = \int_{-1}^1 \bigl((r + 2)^2 + 100 (s + 4)^2\bigr) \, d\xi$$
on the Hilbert state space $\mathcal{X} = L^2(-1, 1) \times L^2(-1, 1)$, we establish:

1. **Coercivity and Fréchet differentiability on $L^2(-1, 1) \times L^2(-1, 1)$**:
   `pdeLyapunov` is norm-coercive (`ODE.IsCoercive`), everywhere Fréchet differentiable, has
   closed bounded sublevel sets in $\mathcal{X}$, and admits an explicit radial projection bound
   toward the center $(-2, -4)$ for `Metric.infDist`.
2. **Sobolev $H^2(-1, 1)$ domain and PDE vector field**: for $r, s \in W^{2,2}(-1, 1)$, the
   cubic nonlinearity $r^2 + r^3$ lies in $L^2(-1, 1)$, giving a well-defined right-hand side
   `rdPdeRhs r s` in $\mathcal{X}$ whose directional Fréchet derivative of `pdeLyapunov` equals
   the dissipation integral `pdeLyapDeriv r s`.
3. **Integration by parts, Wirtinger estimate, and Lyapunov dissipation inequality**: shifting to
   homogeneous Dirichlet traces in $H^1(-1, 1)$ and applying integration by parts plus the
   one-dimensional Dirichlet Wirtinger inequality yields the explicit Lyapunov dissipation bound
   (`\label{e:lyap-pde-explicit}`) for every $\alpha > 1 / D$ via an exact quartic
   sum-of-squares lower bound and quadratic completion in $s + 4$.
4. **Infinite-dimensional absorbing ellipsoid and non-vacuity witness**: via affine Grönwall
   comparison and radial scaling toward $(-2, -4)$, any trajectory remaining in the Dirichlet
   $H^2(-1, 1)$ domain satisfies exponential decay toward a uniform nonempty closed bounded
   ellipsoid $\{z \in \mathcal{X} : v(z) \le b\}$, and a non-constant polynomial $H^2(-1, 1)$
   state verifies that the Dirichlet domain is nonempty.

All results are proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2604.26933».rdDomain`, `Papers.«arxiv-2604.26933».rdMeasure`,
  `Papers.«arxiv-2604.26933».RDState`, `Papers.«arxiv-2604.26933».rdDiffusion`.
* `Papers.«arxiv-2604.26933».pdeLyapunov`, `Papers.«arxiv-2604.26933».isCoercive_pdeLyapunov`,
  `Papers.«arxiv-2604.26933».hasFDerivAt_pdeLyapunov`,
  `Papers.«arxiv-2604.26933».isBounded_sublevel_pdeLyapunov`.
* `Papers.«arxiv-2604.26933».rdPdeRhs`, `Papers.«arxiv-2604.26933».pdeLyapDeriv`,
  `Papers.«arxiv-2604.26933».fderiv_pdeLyapunov_rdPdeRhs`.
* `Papers.«arxiv-2604.26933».pdeLyapDeriv_eq_integral`,
  `Papers.«arxiv-2604.26933».integral_shift_r_sq_le`,
  `Papers.«arxiv-2604.26933».integral_shift_s_sq_le`.
* `Papers.«arxiv-2604.26933».quartic_sos_eq`, `Papers.«arxiv-2604.26933».neg_29_le_quartic`,
  `Papers.«arxiv-2604.26933».exists_lyapunov_dissipation_pde`,
  `Papers.«arxiv-2604.26933».pde_absorbing_ellipsoid_of_trajectory`,
  `Papers.«arxiv-2604.26933».pde_absorbing_ellipsoid`,
  `Papers.«arxiv-2604.26933».exists_dirichlet_h2_witness`.

## Source correspondence

* `sections/03-numerics.tex` (`\label{ss:reacDiff-pde}`):
  * `\label{e:rd-pde}`, `\label{eq:pde-u}`, `\label{eq:pde-v}`: `rdDomain`, `rdDiffusion`,
    `rdPdeRhs`.
* `sections/appendix-B.tex` (`\label{app:pde-boundedness}`):
  * Coercivity and bounded sublevels: `pdeLyapunov`, `isCoercive_pdeLyapunov`,
    `isBounded_sublevel_pdeLyapunov`.
  * Integration by parts identity: `pdeLyapDeriv`, `fderiv_pdeLyapunov_rdPdeRhs`,
    `pdeLyapDeriv_eq_integral`.
  * Poincaré/Wirtinger estimate and `\label{e:lyap-pde-explicit}`: `integral_shift_r_sq_le`,
    `integral_shift_s_sq_le`, `quartic_sos_eq`, `neg_29_le_quartic`,
    `exists_lyapunov_dissipation_pde`.
  * Absorbing ellipsoid conclusion: `pde_absorbing_ellipsoid_of_trajectory`,
    `pde_absorbing_ellipsoid`.

-/

@[expose] public section

namespace Papers.arxiv_2604_26933

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

/-! ### 1. Domain, State Space, and Quadratic Lyapunov Functional -/

/-- The open spatial interval `(-1, 1)` for the reaction--diffusion PDE. -/
abbrev rdDomain : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

/-- Lebesgue measure restricted to the spatial interval `(-1, 1)`. -/
abbrev rdMeasure : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

/-- The Hilbert state space `L²(-1, 1) × L²(-1, 1)` for `(r, s)`. -/
abbrev RDState := MeasureTheory.Lp ℝ 2 rdMeasure × MeasureTheory.Lp ℝ 2 rdMeasure

/-- Strict ordering `-1 < 1` for the spatial interval endpoints. -/
theorem rdIntervalLt : (-1 : ℝ) < 1 := by norm_num

/-- The fixed diffusion coefficient `D = 0.1289228`. -/
def rdDiffusion : ℝ := 0.1289228

/-- Definitional formula for `rdDiffusion`. -/
theorem rdDiffusion_def : rdDiffusion = 0.1289228 := rfl

/-- Positivity of the diffusion coefficient `rdDiffusion`. -/
theorem rdDiffusion_pos : 0 < rdDiffusion := by rw [rdDiffusion_def]; norm_num

/-- Constant `-2` function in `L²(-1, 1)` matching the Dirichlet value of `r` at `±1`. -/
def rdCenterR : MeasureTheory.Lp ℝ 2 rdMeasure :=
  have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
  MeasureTheory.Lp.const 2 rdMeasure (-2 : ℝ)

/-- Constant `-4` function in `L²(-1, 1)` matching the Dirichlet value of `s` at `±1`. -/
def rdCenterS : MeasureTheory.Lp ℝ 2 rdMeasure :=
  have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
  MeasureTheory.Lp.const 2 rdMeasure (-4 : ℝ)

/-- The center `(-2, -4)` of the quadratic Lyapunov functional in `L²(-1, 1) × L²(-1, 1)`. -/
def rdCenter : RDState := (rdCenterR, rdCenterS)

/-- Definitional formula for `rdCenter`. -/
theorem rdCenter_def : rdCenter = (rdCenterR, rdCenterS) := rfl

/-- The quadratic Lyapunov functional `v(r, s) = ∫_{-1}^1 ((r + 2)^2 + 100 (s + 4)^2) dξ`
written in `L²(-1, 1)` norms. -/
def pdeLyapunov (z : RDState) : ℝ :=
  ‖z.1 - rdCenterR‖ ^ 2 + 100 * ‖z.2 - rdCenterS‖ ^ 2

/-- Definitional formula for `pdeLyapunov`. -/
theorem pdeLyapunov_def (z : RDState) :
    pdeLyapunov z = ‖z.1 - rdCenterR‖ ^ 2 + 100 * ‖z.2 - rdCenterS‖ ^ 2 := rfl

/-- `pdeLyapunov` vanishes at the center `(-2, -4)`. -/
@[simp]
theorem pdeLyapunov_center : pdeLyapunov rdCenter = 0 := by
  simp [pdeLyapunov_def, rdCenter_def]

/-- Nonnegativity of `pdeLyapunov`. -/
theorem pdeLyapunov_nonneg (z : RDState) : 0 ≤ pdeLyapunov z := by
  rw [pdeLyapunov_def]; positivity

/-- Quadratic scaling of `pdeLyapunov` along rays from `rdCenter`. -/
theorem pdeLyapunov_sub_center_smul (t : ℝ) (z : RDState) :
    pdeLyapunov (rdCenter + t • (z - rdCenter)) = t ^ 2 * pdeLyapunov z := by
  simp only [pdeLyapunov_def, rdCenter_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

private lemma ae_uIoc_of_ae_rdMeasure {f g : ℝ → ℝ} (h : f =ᵐ[rdMeasure] g) :
    ∀ᵐ ξ ∂volume, ξ ∈ Ι (-1 : ℝ) 1 → f ξ = g ξ := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, volume.ae_ne (1 : ℝ)]
    with ξ hξ hne hmem
  rw [uIoc_of_le rdIntervalLt.le] at hmem
  exact hξ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩

private lemma intervalIntegrable_of_integrable {f : ℝ → ℝ} (hf : Integrable f rdMeasure) :
    IntervalIntegrable f volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le rdIntervalLt.le).mpr hf

private lemma intervalIntegrable_of_memLp_two {f : ℝ → ℝ} (hf : MemLp f 2 rdMeasure) :
    IntervalIntegrable f volume (-1) 1 := by
  have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
  exact intervalIntegrable_of_integrable (hf.integrable one_le_two)

private lemma lp_coeFn_const (c : ℝ) :
    have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
    (MeasureTheory.Lp.const 2 rdMeasure c : ℝ → ℝ) =ᵐ[rdMeasure] fun _ ↦ c :=
  have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
  MeasureTheory.Lp.coeFn_const 2 rdMeasure c

private lemma intervalIntegrable_shift_sq (f : MeasureTheory.Lp ℝ 2 rdMeasure) (c : ℝ) :
    IntervalIntegrable (fun ξ ↦ (f ξ + c) ^ 2) volume (-1) 1 := by
  have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
  have hmem : MemLp (fun ξ ↦ f ξ + c) 2 rdMeasure := by
    have hae : (fun ξ ↦ (f - MeasureTheory.Lp.const 2 rdMeasure (-c)) ξ) =ᵐ[rdMeasure]
        fun ξ ↦ f ξ + c := by
      filter_upwards [MeasureTheory.Lp.coeFn_sub f (MeasureTheory.Lp.const 2 rdMeasure (-c)),
        lp_coeFn_const (-c)] with ξ hsub hc
      rw [hsub, Pi.sub_apply, hc]; ring
    exact (MeasureTheory.Lp.memLp _).ae_eq hae
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le rdIntervalLt.le).mpr hmem.integrable_sq

private lemma norm_sub_const_sq_eq_intervalIntegral (f g : MeasureTheory.Lp ℝ 2 rdMeasure)
    (c : ℝ) (hg : (g : ℝ → ℝ) =ᵐ[rdMeasure] fun _ ↦ -c) :
    ‖f - g‖ ^ 2 = ∫ ξ in (-1 : ℝ)..1, (f ξ + c) ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    intervalIntegral.integral_of_le rdIntervalLt.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_sub f g, hg] with ξ hsub hc
  rw [hsub, Pi.sub_apply, hc, Real.norm_eq_abs, sq_abs]; ring

/-- Integral representation of `pdeLyapunov`:
`pdeLyapunov (r, s) = ∫ ξ in (-1 : ℝ)..1, (r ξ + 2) ^ 2 + 100 * (s ξ + 4) ^ 2`. -/
theorem pdeLyapunov_eq_intervalIntegral (r s : MeasureTheory.Lp ℝ 2 rdMeasure) :
    pdeLyapunov (r, s) = ∫ ξ in (-1 : ℝ)..1, ((r ξ + 2) ^ 2 + 100 * (s ξ + 4) ^ 2) := by
  have hr := norm_sub_const_sq_eq_intervalIntegral r rdCenterR 2 (lp_coeFn_const (-2 : ℝ))
  have hs := norm_sub_const_sq_eq_intervalIntegral s rdCenterS 4 (lp_coeFn_const (-4 : ℝ))
  rw [pdeLyapunov_def, hr, hs, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (intervalIntegrable_shift_sq r 2)
      ((intervalIntegrable_shift_sq s 4).const_mul 100)]

/-- Norm-coercivity of `pdeLyapunov` on the infinite-dimensional space `RDState`. -/
theorem isCoercive_pdeLyapunov : ODE.IsCoercive pdeLyapunov := by
  rw [ODE.isCoercive_iff_forall_exists_norm_le]
  intro M
  let M₀ : ℝ := max ‖rdCenterR‖ ‖rdCenterS‖
  refine ⟨Real.sqrt (max M 0) + M₀ + 1, fun z hz ↦ ?_⟩
  have h1sq : ‖z.1 - rdCenterR‖ ^ 2 ≤ pdeLyapunov z := by
    rw [pdeLyapunov_def]; linarith [show 0 ≤ 100 * ‖z.2 - rdCenterS‖ ^ 2 by positivity]
  have h2sq : ‖z.2 - rdCenterS‖ ^ 2 ≤ pdeLyapunov z := by
    rw [pdeLyapunov_def]
    linarith [show 0 ≤ ‖z.1 - rdCenterR‖ ^ 2 by positivity,
      show 0 ≤ 99 * ‖z.2 - rdCenterS‖ ^ 2 by positivity]
  have hz1 : ‖z.1‖ ≤ Real.sqrt (pdeLyapunov z) + M₀ := by
    have htri : ‖z.1‖ ≤ ‖z.1 - rdCenterR‖ + ‖rdCenterR‖ := by
      simpa [sub_add_cancel] using norm_add_le (z.1 - rdCenterR) rdCenterR
    linarith [Real.le_sqrt_of_sq_le h1sq, le_max_left ‖rdCenterR‖ ‖rdCenterS‖]
  have hz2 : ‖z.2‖ ≤ Real.sqrt (pdeLyapunov z) + M₀ := by
    have htri : ‖z.2‖ ≤ ‖z.2 - rdCenterS‖ + ‖rdCenterS‖ := by
      simpa [sub_add_cancel] using norm_add_le (z.2 - rdCenterS) rdCenterS
    linarith [Real.le_sqrt_of_sq_le h2sq, le_max_right ‖rdCenterR‖ ‖rdCenterS‖]
  have hznorm : ‖z‖ ≤ Real.sqrt (pdeLyapunov z) + M₀ := by rw [Prod.norm_def]; exact max_le hz1 hz2
  have hsqrt_lt : Real.sqrt (max M 0) < Real.sqrt (pdeLyapunov z) := by linarith
  have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
  rw [Real.sq_sqrt (le_max_right M 0), Real.sq_sqrt (pdeLyapunov_nonneg z)] at hsq
  exact (le_max_left M 0).trans hsq.le

/-- Continuous linear Fréchet derivative of `pdeLyapunov` at `z : RDState`. -/
def pdeLyapunovFDeriv (z : RDState) : RDState →L[ℝ] ℝ :=
  (2 : ℝ) • ((innerSL ℝ (z.1 - rdCenterR)).comp
      (ContinuousLinearMap.fst ℝ (MeasureTheory.Lp ℝ 2 rdMeasure)
        (MeasureTheory.Lp ℝ 2 rdMeasure))) +
    (200 : ℝ) • ((innerSL ℝ (z.2 - rdCenterS)).comp
      (ContinuousLinearMap.snd ℝ (MeasureTheory.Lp ℝ 2 rdMeasure)
        (MeasureTheory.Lp ℝ 2 rdMeasure)))

/-- Evaluation formula for `pdeLyapunovFDeriv`. -/
@[simp]
theorem pdeLyapunovFDeriv_apply (z h : RDState) :
    pdeLyapunovFDeriv z h = 2 * ⟪z.1 - rdCenterR, h.1⟫_ℝ + 200 * ⟪z.2 - rdCenterS, h.2⟫_ℝ := by
  simp only [pdeLyapunovFDeriv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]

/-- `pdeLyapunovFDeriv` vanishes at the center `rdCenter`. -/
@[simp]
theorem pdeLyapunovFDeriv_center : pdeLyapunovFDeriv rdCenter = 0 := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp [rdCenter_def]

/-- `pdeLyapunov` is Fréchet differentiable everywhere on `RDState`. -/
theorem hasFDerivAt_pdeLyapunov (z : RDState) :
    HasFDerivAt pdeLyapunov (pdeLyapunovFDeriv z) z := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := MeasureTheory.Lp ℝ 2 rdMeasure)
    (F := MeasureTheory.Lp ℝ 2 rdMeasure) (p := z)).sub_const rdCenterR).norm_sq
  have h2 := (((hasFDerivAt_snd (𝕜 := ℝ) (E := MeasureTheory.Lp ℝ 2 rdMeasure)
    (F := MeasureTheory.Lp ℝ 2 rdMeasure) (p := z)).sub_const rdCenterS).norm_sq).const_smul
    (100 : ℝ)
  have hd :
      (2 • ((innerSL ℝ (z.1 - rdCenterR)).comp
          (ContinuousLinearMap.fst ℝ (MeasureTheory.Lp ℝ 2 rdMeasure)
            (MeasureTheory.Lp ℝ 2 rdMeasure))) +
        (100 : ℝ) • (2 • ((innerSL ℝ (z.2 - rdCenterS)).comp
          (ContinuousLinearMap.snd ℝ (MeasureTheory.Lp ℝ 2 rdMeasure)
            (MeasureTheory.Lp ℝ 2 rdMeasure))))) = pdeLyapunovFDeriv z := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp only [pdeLyapunovFDeriv_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  rw [← hd]
  exact h1.add h2

/-- Continuity of `pdeLyapunov` on `RDState`. -/
theorem continuous_pdeLyapunov : Continuous pdeLyapunov :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_pdeLyapunov z).continuousAt

/-- Every sublevel set `{z : RDState | pdeLyapunov z ≤ b}` is closed in `RDState`. -/
theorem isClosed_sublevel_pdeLyapunov (b : ℝ) : IsClosed {z : RDState | pdeLyapunov z ≤ b} :=
  isClosed_le continuous_pdeLyapunov continuous_const

/-- Every sublevel set `{z : RDState | pdeLyapunov z ≤ b}` is bounded in `RDState`. -/
theorem isBounded_sublevel_pdeLyapunov (b : ℝ) :
    Bornology.IsBounded {z : RDState | pdeLyapunov z ≤ b} :=
  isCoercive_pdeLyapunov.isBounded_sublevel b

/-- Explicit radial ellipsoid projection bound: for `0 ≤ b` and any `z : RDState`, the distance
from `z` to `{w : RDState | pdeLyapunov w ≤ b}` is at most `√(max (pdeLyapunov z - b) 0)`. -/
theorem infDist_sublevel_pdeLyapunov_le {b : ℝ} (hb : 0 ≤ b) (z : RDState) :
    Metric.infDist z {w : RDState | pdeLyapunov w ≤ b} ≤ Real.sqrt (max (pdeLyapunov z - b) 0) := by
  let A : Set RDState := {w : RDState | pdeLyapunov w ≤ b}
  rcases le_or_gt (pdeLyapunov z) b with hz | hz
  · rw [Metric.infDist_zero_of_mem (hz : z ∈ A)]; exact Real.sqrt_nonneg _
  · have hpos : 0 < pdeLyapunov z := lt_of_le_of_lt hb hz
    let lam : ℝ := Real.sqrt (b / pdeLyapunov z)
    have hlam_lt : lam < 1 := by
      simpa [lam] using Real.sqrt_lt_sqrt (div_nonneg hb hpos.le) ((div_lt_one hpos).mpr hz)
    let w : RDState := rdCenter + lam • (z - rdCenter)
    have hwA : w ∈ A := by
      change pdeLyapunov w ≤ b
      rw [pdeLyapunov_sub_center_smul, Real.sq_sqrt (div_nonneg hb hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    have hnorm_diff : ‖z - rdCenter‖ ≤ Real.sqrt (pdeLyapunov z) := by
      have h1 : ‖z.1 - rdCenterR‖ ≤ Real.sqrt (pdeLyapunov z) := by
        apply Real.le_sqrt_of_sq_le; rw [pdeLyapunov_def]
        linarith [show 0 ≤ 100 * ‖z.2 - rdCenterS‖ ^ 2 by positivity]
      have h2 : ‖z.2 - rdCenterS‖ ≤ Real.sqrt (pdeLyapunov z) := by
        apply Real.le_sqrt_of_sq_le; rw [pdeLyapunov_def]
        linarith [show 0 ≤ ‖z.1 - rdCenterR‖ ^ 2 by positivity,
          show 0 ≤ 99 * ‖z.2 - rdCenterS‖ ^ 2 by positivity]
      rw [Prod.norm_def]; exact max_le h1 h2
    have hzw : ‖z - w‖ = (1 - lam) * ‖z - rdCenter‖ := by
      have hvec : z - w = (1 - lam) • (z - rdCenter) := by
        simp only [w]; rw [sub_smul, one_smul]; abel
      rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hlam_mul : lam * Real.sqrt (pdeLyapunov z) = Real.sqrt b := by
      dsimp only [lam]; rw [Real.sqrt_div hb, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)]
    have hsqrt_sub : Real.sqrt (pdeLyapunov z) - Real.sqrt b ≤ Real.sqrt (pdeLyapunov z - b) := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (sub_nonneg.mpr hz.le)]
      have hcross : 0 ≤ Real.sqrt b * (Real.sqrt (pdeLyapunov z) - Real.sqrt b) :=
        mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Real.sqrt_le_sqrt hz.le))
      nlinarith [Real.sq_sqrt hb, Real.sq_sqrt hpos.le]
    calc Metric.infDist z A ≤ dist z w := Metric.infDist_le_dist_of_mem hwA
      _ = ‖z - w‖ := dist_eq_norm z w
      _ = (1 - lam) * ‖z - rdCenter‖ := hzw
      _ ≤ (1 - lam) * Real.sqrt (pdeLyapunov z) :=
          mul_le_mul_of_nonneg_left hnorm_diff (by linarith)
      _ = Real.sqrt (pdeLyapunov z) - Real.sqrt b := by linarith
      _ ≤ Real.sqrt (pdeLyapunov z - b) := hsqrt_sub
      _ = Real.sqrt (max (pdeLyapunov z - b) 0) := by rw [max_eq_left (sub_nonneg.mpr hz.le)]

/-! ### 2. Second-Order Sobolev Domain and PDE Vector Field -/

/-- Weak second derivative of `u ∈ W^{2,2}(-1, 1)` as an element of `L²(-1, 1)`. -/
def rdSecondDeriv (u : TauCeti.Wkp volume rdDomain 2 2) : MeasureTheory.Lp ℝ 2 rdMeasure :=
  TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (-1) 1 2 u)

/-- Almost everywhere on `(-1, 1)`, `rdSecondDeriv u` equals `ξ ↦ Wkp.iteratedGradient 1 u ξ 1`. -/
theorem rdSecondDeriv_ae_eq (u : TauCeti.Wkp volume rdDomain 2 2) :
    (rdSecondDeriv u : ℝ → ℝ) =ᵐ[rdMeasure] fun ξ ↦ TauCeti.Wkp.iteratedGradient 1 u ξ 1 :=
  TauCeti.Wkp.gradient_derivW1pL_ae u

private lemma memLp_iteratedGradient_one (u : TauCeti.Wkp volume rdDomain 2 2) :
    MemLp (fun ξ ↦ TauCeti.Wkp.iteratedGradient 1 u ξ 1) 2 rdMeasure :=
  (MeasureTheory.Lp.memLp (rdSecondDeriv u)).ae_eq (rdSecondDeriv_ae_eq u)

private lemma memLp_value_pow (u : TauCeti.Wkp volume rdDomain 2 2) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (fun ξ ↦ TauCeti.Wkp.value 2 u ξ ^ k) p rdMeasure := by
  let R : ℝ → ℝ := fun ξ ↦
    TauCeti.W1p.intervalRepresentativeL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 u)
      (projIcc (-1) 1 rdIntervalLt.le ξ)
  have hR_cont : Continuous R :=
    (TauCeti.W1p.intervalRepresentativeL rdIntervalLt
      (TauCeti.Wkp.lowerOrder 1 u)).continuous.comp continuous_projIcc
  have hR_pow : MemLp (fun ξ ↦ R ξ ^ k) p rdMeasure :=
    ContinuousOn.memLp_restrict_of_subset_isCompact (hR_cont.pow k).continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p
  have hval : (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[rdMeasure] R := by
    rw [← TauCeti.Wkp.value_lowerOrder_one u]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 u)
  have hae : (fun ξ ↦ R ξ ^ k) =ᵐ[rdMeasure] fun ξ ↦ TauCeti.Wkp.value 2 u ξ ^ k :=
    hval.symm.mono fun ξ hξ ↦ congrArg (· ^ k) hξ
  exact hR_pow.ae_eq hae

/-- Square-integrability of the first component `D r_{ξξ} + 100 (s - r^2 - r^3)` of the PDE
right-hand side for `r, s ∈ H²(-1, 1)`. -/
theorem rdFirstComponentMemLp (r s : TauCeti.Wkp volume rdDomain 2 2) :
    MemLp (fun ξ ↦ rdDiffusion * TauCeti.Wkp.iteratedGradient 1 r ξ 1 +
      100 * (TauCeti.Wkp.value 2 s ξ - TauCeti.Wkp.value 2 r ξ ^ 2 -
        TauCeti.Wkp.value 2 r ξ ^ 3)) 2 rdMeasure :=
  ((memLp_iteratedGradient_one r).const_smul rdDiffusion).add
    ((((MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 s)).sub (memLp_value_pow r 2 2)).sub
      (memLp_value_pow r 3 2)).const_smul (100 : ℝ))

/-- Square-integrability of the second component `D s_{ξξ} - r + 0.01` of the PDE right-hand side
for `r, s ∈ H²(-1, 1)`. -/
theorem rdSecondComponentMemLp (r s : TauCeti.Wkp volume rdDomain 2 2) :
    MemLp (fun ξ ↦ rdDiffusion * TauCeti.Wkp.iteratedGradient 1 s ξ 1 -
      TauCeti.Wkp.value 2 r ξ + 0.01) 2 rdMeasure := by
  have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
  exact (((memLp_iteratedGradient_one s).const_smul rdDiffusion).sub
    (MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 r))).add (memLp_const (0.01 : ℝ))

/-- The reaction--diffusion PDE vector field `(r_t, s_t)` as a point in
`RDState = L²(-1, 1) × L²(-1, 1)` for `(r, s) ∈ H²(-1, 1) × H²(-1, 1)`. -/
def rdPdeRhs (r s : TauCeti.Wkp volume rdDomain 2 2) : RDState :=
  ((rdFirstComponentMemLp r s).toLp _, (rdSecondComponentMemLp r s).toLp _)

/-- Almost-everywhere pointwise formula for the first component of `rdPdeRhs r s`. -/
theorem rdPdeRhs_fst_ae (r s : TauCeti.Wkp volume rdDomain 2 2) :
    ((rdPdeRhs r s).1 : ℝ → ℝ) =ᵐ[rdMeasure]
      fun ξ ↦ rdDiffusion * TauCeti.Wkp.iteratedGradient 1 r ξ 1 +
        100 * (TauCeti.Wkp.value 2 s ξ - TauCeti.Wkp.value 2 r ξ ^ 2 -
          TauCeti.Wkp.value 2 r ξ ^ 3) :=
  (rdFirstComponentMemLp r s).coeFn_toLp

/-- Almost-everywhere pointwise formula for the second component of `rdPdeRhs r s`. -/
theorem rdPdeRhs_snd_ae (r s : TauCeti.Wkp volume rdDomain 2 2) :
    ((rdPdeRhs r s).2 : ℝ → ℝ) =ᵐ[rdMeasure]
      fun ξ ↦ rdDiffusion * TauCeti.Wkp.iteratedGradient 1 s ξ 1 -
        TauCeti.Wkp.value 2 r ξ + 0.01 :=
  (rdSecondComponentMemLp r s).coeFn_toLp

/-- The Lyapunov dissipation functional `ℒv(r, s)` along the reaction--diffusion PDE vector field
for `(r, s) ∈ H²(-1, 1) × H²(-1, 1)`. -/
def pdeLyapDeriv (r s : TauCeti.Wkp volume rdDomain 2 2) : ℝ :=
  2 * ∫ ξ in (-1 : ℝ)..1,
    ((TauCeti.Wkp.value 2 r ξ + 2) * (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 r ξ 1 +
      100 * (TauCeti.Wkp.value 2 s ξ - TauCeti.Wkp.value 2 r ξ ^ 2 -
        TauCeti.Wkp.value 2 r ξ ^ 3)) +
    100 * (TauCeti.Wkp.value 2 s ξ + 4) *
      (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 s ξ 1 - TauCeti.Wkp.value 2 r ξ + 0.01))

/-- Definitional formula for `pdeLyapDeriv`. -/
theorem pdeLyapDeriv_def (r s : TauCeti.Wkp volume rdDomain 2 2) :
    pdeLyapDeriv r s = 2 * ∫ ξ in (-1 : ℝ)..1,
      ((TauCeti.Wkp.value 2 r ξ + 2) * (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 r ξ 1 +
        100 * (TauCeti.Wkp.value 2 s ξ - TauCeti.Wkp.value 2 r ξ ^ 2 -
          TauCeti.Wkp.value 2 r ξ ^ 3)) +
      100 * (TauCeti.Wkp.value 2 s ξ + 4) *
        (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 s ξ 1 - TauCeti.Wkp.value 2 r ξ + 0.01)) :=
  rfl

private lemma memLp_shift_r (r : TauCeti.Wkp volume rdDomain 2 2) :
    MemLp (fun ξ ↦ TauCeti.Wkp.value 2 r ξ + 2) 2 rdMeasure := by
  have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
  exact (MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 r)).add (memLp_const (2 : ℝ))

private lemma memLp_shift_s (s : TauCeti.Wkp volume rdDomain 2 2) :
    MemLp (fun ξ ↦ TauCeti.Wkp.value 2 s ξ + 4) 2 rdMeasure := by
  have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
  exact (MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 s)).add (memLp_const (4 : ℝ))

/-- The Fréchet derivative of `pdeLyapunov` at `(Wkp.value 2 r, Wkp.value 2 s)` evaluated in the
direction `rdPdeRhs r s` equals `pdeLyapDeriv r s`. -/
theorem fderiv_pdeLyapunov_rdPdeRhs (r s : TauCeti.Wkp volume rdDomain 2 2) :
    fderiv ℝ pdeLyapunov (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) (rdPdeRhs r s) =
      pdeLyapDeriv r s := by
  rw [(hasFDerivAt_pdeLyapunov (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s)).fderiv,
    pdeLyapunovFDeriv_apply, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have h1_eq : ∫ ξ, ⟪(TauCeti.Wkp.value 2 r - rdCenterR) ξ, (rdPdeRhs r s).1 ξ⟫_ℝ ∂rdMeasure =
      ∫ ξ in (-1 : ℝ)..1, (TauCeti.Wkp.value 2 r ξ + 2) *
        (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 r ξ 1 +
          100 * (TauCeti.Wkp.value 2 s ξ - TauCeti.Wkp.value 2 r ξ ^ 2 -
            TauCeti.Wkp.value 2 r ξ ^ 3)) := by
    rw [intervalIntegral.integral_of_le rdIntervalLt.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hcR : (rdCenterR : ℝ → ℝ) =ᵐ[rdMeasure] fun _ ↦ (-2 : ℝ) := lp_coeFn_const (-2 : ℝ)
    filter_upwards [MeasureTheory.Lp.coeFn_sub (TauCeti.Wkp.value 2 r) rdCenterR,
      hcR, rdPdeRhs_fst_ae r s] with ξ hsub hc h1
    rw [hsub, Pi.sub_apply, hc, h1, RCLike.inner_apply, conj_trivial, mul_comm]; ring
  have h2_eq : ∫ ξ, ⟪(TauCeti.Wkp.value 2 s - rdCenterS) ξ, (rdPdeRhs r s).2 ξ⟫_ℝ ∂rdMeasure =
      ∫ ξ in (-1 : ℝ)..1, (TauCeti.Wkp.value 2 s ξ + 4) *
        (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 s ξ 1 -
          TauCeti.Wkp.value 2 r ξ + 0.01) := by
    rw [intervalIntegral.integral_of_le rdIntervalLt.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hcS : (rdCenterS : ℝ → ℝ) =ᵐ[rdMeasure] fun _ ↦ (-4 : ℝ) := lp_coeFn_const (-4 : ℝ)
    filter_upwards [MeasureTheory.Lp.coeFn_sub (TauCeti.Wkp.value 2 s) rdCenterS,
      hcS, rdPdeRhs_snd_ae r s] with ξ hsub hc h2
    rw [hsub, Pi.sub_apply, hc, h2, RCLike.inner_apply, conj_trivial, mul_comm]; ring
  have hi1 : IntervalIntegrable (fun ξ ↦ (TauCeti.Wkp.value 2 r ξ + 2) *
      (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 r ξ 1 +
        100 * (TauCeti.Wkp.value 2 s ξ - TauCeti.Wkp.value 2 r ξ ^ 2 -
          TauCeti.Wkp.value 2 r ξ ^ 3))) volume (-1) 1 :=
    intervalIntegrable_of_integrable ((memLp_shift_r r).integrable_mul (rdFirstComponentMemLp r s))
  have hi2 : IntervalIntegrable (fun ξ ↦ 100 * (TauCeti.Wkp.value 2 s ξ + 4) *
      (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 s ξ 1 -
        TauCeti.Wkp.value 2 r ξ + 0.01)) volume (-1) 1 := by
    simpa [mul_assoc] using (intervalIntegrable_of_integrable
      ((memLp_shift_s s).integrable_mul (rdSecondComponentMemLp r s))).const_mul (100 : ℝ)
  have hlin : 200 * ∫ ξ in (-1 : ℝ)..1, (TauCeti.Wkp.value 2 s ξ + 4) *
      (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 s ξ 1 -
        TauCeti.Wkp.value 2 r ξ + 0.01) =
      2 * ∫ ξ in (-1 : ℝ)..1, 100 * (TauCeti.Wkp.value 2 s ξ + 4) *
        (rdDiffusion * TauCeti.Wkp.iteratedGradient 1 s ξ 1 -
          TauCeti.Wkp.value 2 r ξ + 0.01) := by
    rw [show (200 : ℝ) = 2 * 100 by norm_num, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [h1_eq, h2_eq, hlin, ← mul_add, ← intervalIntegral.integral_add hi1 hi2, pdeLyapDeriv_def]

/-! ### 3. Integration by Parts and Wirtinger Bounds -/

/-- Integration by parts for a second-order Sobolev function `u ∈ H²(-1, 1)` satisfying
`u(±1) = -c`: `∫_{-1}^1 (u + c) u'' = - ∫_{-1}^1 (u')^2`. -/
theorem integral_shift_mul_secondDeriv_eq (u : TauCeti.Wkp volume rdDomain 2 2) (c : ℝ)
    (hc : TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 u) = (-c, -c)) :
    ∫ ξ in (-1 : ℝ)..1, (TauCeti.Wkp.value 2 u ξ + c) * TauCeti.Wkp.iteratedGradient 1 u ξ 1 =
      -∫ ξ in (-1 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) ξ ^ 2 := by
  let U : ℝ → ℝ := fun ξ ↦
    TauCeti.W1p.intervalRepresentativeL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 u)
      (projIcc (-1) 1 rdIntervalLt.le ξ)
  let U' : ℝ → ℝ := fun ξ ↦
    TauCeti.Wkp.derivIntervalRepresentativeL rdIntervalLt u (projIcc (-1) 1 rdIntervalLt.le ξ)
  have hU'_eq : U' = fun ξ ↦
      TauCeti.W1p.intervalRepresentativeL rdIntervalLt (TauCeti.Wkp.derivW1pL (-1) 1 2 u)
        (projIcc (-1) 1 rdIntervalLt.le ξ) :=
    funext fun ξ ↦ congrArg (fun f : C(Icc (-1 : ℝ) 1, ℝ) ↦ f (projIcc (-1) 1 rdIntervalLt.le ξ))
      (TauCeti.Wkp.derivIntervalRepresentativeL_def rdIntervalLt u)
  have hU_ac : AbsolutelyContinuousOnInterval (fun ξ ↦ U ξ + c) (-1) 1 :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL rdIntervalLt
      (TauCeti.Wkp.lowerOrder 1 u)).fun_add
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hU'_ac : AbsolutelyContinuousOnInterval U' (-1) 1 := by
    rw [hU'_eq]
    exact TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL rdIntervalLt
      (TauCeti.Wkp.derivW1pL (-1) 1 2 u)
  have hU_deriv : ∀ᵐ ξ, ξ ∈ Ι (-1 : ℝ) 1 → HasDerivAt (fun t ↦ U t + c) (U' ξ) ξ := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with ξ hne hmem
    rw [uIoc_of_le rdIntervalLt.le] at hmem
    have hIoo : ξ ∈ Ioo (-1 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    simpa [U, U', projIcc_of_mem rdIntervalLt.le (Ioo_subset_Icc_self hIoo)] using
      (TauCeti.Wkp.hasDerivAt_intervalRepresentativeL rdIntervalLt u hIoo).add_const c
  have hU'_deriv : ∀ᵐ ξ, ξ ∈ Ι (-1 : ℝ) 1 →
      HasDerivAt U' (TauCeti.Wkp.iteratedGradient 1 u ξ 1) ξ := by
    rw [hU'_eq]
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL rdIntervalLt
        (TauCeti.Wkp.derivW1pL (-1) 1 2 u),
      ae_uIoc_of_ae_rdMeasure (TauCeti.Wkp.gradient_derivW1pL_ae u)] with ξ hd hgrad hmem
    exact (hd hmem).congr_deriv (hgrad hmem)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hU_ac hU'_ac hU_deriv hU'_deriv
  have htr := TauCeti.W1p.intervalTraceL_apply rdIntervalLt (TauCeti.Wkp.lowerOrder 1 u)
  have hU_m1 : U (-1) = -c := by
    have hfst := congrArg Prod.fst hc; rw [htr] at hfst
    simpa [U, projIcc_of_mem rdIntervalLt.le (left_mem_Icc.2 rdIntervalLt.le)] using hfst
  have hU_p1 : U 1 = -c := by
    have hsnd := congrArg Prod.snd hc; rw [htr] at hsnd
    simpa [U, projIcc_of_mem rdIntervalLt.le (right_mem_Icc.2 rdIntervalLt.le)] using hsnd
  have hLHS : ∫ ξ in (-1 : ℝ)..1, (TauCeti.Wkp.value 2 u ξ + c) *
      TauCeti.Wkp.iteratedGradient 1 u ξ 1 =
      ∫ ξ in (-1 : ℝ)..1, (U ξ + c) * TauCeti.Wkp.iteratedGradient 1 u ξ 1 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[rdMeasure] U := by
      rw [← TauCeti.Wkp.value_lowerOrder_one u]
      exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL rdIntervalLt
        (TauCeti.Wkp.lowerOrder 1 u)
    filter_upwards [ae_uIoc_of_ae_rdMeasure hae] with ξ hξ hmem; rw [hξ hmem]
  have hRHS : ∫ ξ in (-1 : ℝ)..1, U' ξ * U' ξ =
      ∫ ξ in (-1 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) ξ ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae :=
      (TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL rdIntervalLt u).symm
    filter_upwards [ae_uIoc_of_ae_rdMeasure hae] with ξ hξ hmem
    dsimp only [U']; rw [hξ hmem, sq]
  rw [hLHS, hibp, hU_p1, hU_m1, neg_add_cancel, zero_mul, zero_mul, sub_zero, zero_sub, hRHS]

/-- Exact integration-by-parts identity for `pdeLyapDeriv r s` under the Dirichlet boundary
conditions `r(±1) = -2`, `s(±1) = -4`. -/
theorem pdeLyapDeriv_eq_integral (r s : TauCeti.Wkp volume rdDomain 2 2)
    (hr : TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 r) = (-2, -2))
    (hs : TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 s) = (-4, -4)) :
    pdeLyapDeriv r s = ∫ ξ in (-1 : ℝ)..1,
      (-2 * rdDiffusion * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 r) ξ ^ 2 -
        200 * (4 * TauCeti.Wkp.value 2 r ξ + 2 * TauCeti.Wkp.value 2 r ξ ^ 2 +
          3 * TauCeti.Wkp.value 2 r ξ ^ 3 + TauCeti.Wkp.value 2 r ξ ^ 4) -
        200 * rdDiffusion * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 s) ξ ^ 2 +
        402 * TauCeti.Wkp.value 2 s ξ + 8) := by
  let r₀ : ℝ → ℝ := TauCeti.Wkp.value 2 r
  let s₀ : ℝ → ℝ := TauCeti.Wkp.value 2 s
  let r₁ : ℝ → ℝ := TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 r)
  let s₁ : ℝ → ℝ := TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 s)
  let r₂ : ℝ → ℝ := fun ξ ↦ TauCeti.Wkp.iteratedGradient 1 r ξ 1
  let s₂ : ℝ → ℝ := fun ξ ↦ TauCeti.Wkp.iteratedGradient 1 s ξ 1
  have hr_ibp := integral_shift_mul_secondDeriv_eq r 2 hr
  have hs_ibp := integral_shift_mul_secondDeriv_eq s 4 hs
  have hmem_rnl : MemLp (fun ξ ↦ s₀ ξ - r₀ ξ ^ 2 - r₀ ξ ^ 3) 2 rdMeasure :=
    ((MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 s)).sub (memLp_value_pow r 2 2)).sub
      (memLp_value_pow r 3 2)
  have hmem_snl : MemLp (fun ξ ↦ -r₀ ξ + 0.01) 2 rdMeasure := by
    have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
    exact (MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 r)).neg.add (memLp_const (0.01 : ℝ))
  have hi_r2 : IntervalIntegrable (fun ξ ↦ 2 * rdDiffusion * ((r₀ ξ + 2) * r₂ ξ)) volume (-1) 1 :=
    (intervalIntegrable_of_integrable
      ((memLp_shift_r r).integrable_mul (memLp_iteratedGradient_one r))).const_mul _
  have hi_s2 : IntervalIntegrable (fun ξ ↦ 200 * rdDiffusion * ((s₀ ξ + 4) * s₂ ξ))
      volume (-1) 1 :=
    (intervalIntegrable_of_integrable
      ((memLp_shift_s s).integrable_mul (memLp_iteratedGradient_one s))).const_mul _
  have hi_nl : IntervalIntegrable (fun ξ ↦ 200 * (r₀ ξ + 2) * (s₀ ξ - r₀ ξ ^ 2 - r₀ ξ ^ 3) +
      200 * (s₀ ξ + 4) * (-r₀ ξ + 0.01)) volume (-1) 1 := by
    have hiA := (intervalIntegrable_of_integrable
      ((memLp_shift_r r).integrable_mul hmem_rnl)).const_mul (200 : ℝ)
    have hiB := (intervalIntegrable_of_integrable
      ((memLp_shift_s s).integrable_mul hmem_snl)).const_mul (200 : ℝ)
    simpa [mul_assoc] using hiA.add hiB
  have hcongr_lhs : pdeLyapDeriv r s =
      ∫ ξ in (-1 : ℝ)..1, (2 * rdDiffusion * ((r₀ ξ + 2) * r₂ ξ) +
        200 * rdDiffusion * ((s₀ ξ + 4) * s₂ ξ) +
        (200 * (r₀ ξ + 2) * (s₀ ξ - r₀ ξ ^ 2 - r₀ ξ ^ 3) +
          200 * (s₀ ξ + 4) * (-r₀ ξ + 0.01))) := by
    rw [pdeLyapDeriv_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp only [r₀, s₀, r₂, s₂]; ring
  have hr₁_sq : IntervalIntegrable (fun ξ ↦ -2 * rdDiffusion * r₁ ξ ^ 2) volume (-1) 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le rdIntervalLt.le).mpr
      (MeasureTheory.Lp.memLp
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 r))).integrable_sq).const_mul _
  have hs₁_sq : IntervalIntegrable (fun ξ ↦ -200 * rdDiffusion * s₁ ξ ^ 2) volume (-1) 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le rdIntervalLt.le).mpr
      (MeasureTheory.Lp.memLp
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 s))).integrable_sq).const_mul _
  have hi_q : IntervalIntegrable (fun ξ ↦ 4 * r₀ ξ + 2 * r₀ ξ ^ 2 + 3 * r₀ ξ ^ 3 + r₀ ξ ^ 4)
      volume (-1) 1 :=
    ((((intervalIntegrable_of_memLp_two
      (MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 r))).const_mul (4 : ℝ)).add
      ((intervalIntegrable_of_memLp_two (memLp_value_pow r 2 2)).const_mul (2 : ℝ))).add
      ((intervalIntegrable_of_memLp_two (memLp_value_pow r 3 2)).const_mul (3 : ℝ))).add
      (intervalIntegrable_of_memLp_two (memLp_value_pow r 4 2))
  have hi_nl' : IntervalIntegrable (fun ξ ↦
      -200 * (4 * r₀ ξ + 2 * r₀ ξ ^ 2 + 3 * r₀ ξ ^ 3 + r₀ ξ ^ 4) + 402 * s₀ ξ + 8)
      volume (-1) 1 :=
    ((hi_q.const_mul (-200 : ℝ)).add
      ((intervalIntegrable_of_memLp_two
        (MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 s))).const_mul (402 : ℝ))).add
      intervalIntegrable_const
  have hnl_eq : ∫ ξ in (-1 : ℝ)..1, (200 * (r₀ ξ + 2) * (s₀ ξ - r₀ ξ ^ 2 - r₀ ξ ^ 3) +
        200 * (s₀ ξ + 4) * (-r₀ ξ + 0.01)) =
      ∫ ξ in (-1 : ℝ)..1, (-200 * (4 * r₀ ξ + 2 * r₀ ξ ^ 2 + 3 * r₀ ξ ^ 3 + r₀ ξ ^ 4) +
        402 * s₀ ξ + 8) :=
    intervalIntegral.integral_congr fun ξ _ ↦ by ring
  have hterm_r : 2 * rdDiffusion * -∫ ξ in (-1 : ℝ)..1, r₁ ξ ^ 2 =
      ∫ ξ in (-1 : ℝ)..1, -2 * rdDiffusion * r₁ ξ ^ 2 := by
    rw [mul_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hterm_s : 200 * rdDiffusion * -∫ ξ in (-1 : ℝ)..1, s₁ ξ ^ 2 =
      ∫ ξ in (-1 : ℝ)..1, -200 * rdDiffusion * s₁ ξ ^ 2 := by
    rw [mul_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  change pdeLyapDeriv r s = ∫ ξ in (-1 : ℝ)..1,
    (-2 * rdDiffusion * r₁ ξ ^ 2 - 200 * (4 * r₀ ξ + 2 * r₀ ξ ^ 2 + 3 * r₀ ξ ^ 3 + r₀ ξ ^ 4) -
      200 * rdDiffusion * s₁ ξ ^ 2 + 402 * s₀ ξ + 8)
  rw [hcongr_lhs, intervalIntegral.integral_add (hi_r2.add hi_s2) hi_nl,
    intervalIntegral.integral_add hi_r2 hi_s2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hr_ibp, hs_ibp, hnl_eq, hterm_r, hterm_s,
    ← intervalIntegral.integral_add hr₁_sq hs₁_sq,
    ← intervalIntegral.integral_add (hr₁_sq.add hs₁_sq) hi_nl']
  exact intervalIntegral.integral_congr fun ξ _ ↦ by ring

private lemma integral_shift_sq_le_of_trace (u : TauCeti.Wkp volume rdDomain 2 2) (c : ℝ)
    (hc : TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 u) = (-c, -c)) :
    ∫ ξ in (-1 : ℝ)..1, (TauCeti.Wkp.value 2 u ξ + c) ^ 2 ≤
      2 * ∫ ξ in (-1 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) ξ ^ 2 := by
  have : IsFiniteMeasure rdMeasure := ⟨by simp⟩
  let u₁ : TauCeti.W1p volume rdDomain 2 := TauCeti.Wkp.lowerOrder 1 u
  let w : TauCeti.W1p volume rdDomain 2 := u₁ + TauCeti.W1p.const c
  have htrace_const : TauCeti.W1p.intervalTraceL rdIntervalLt
      (TauCeti.W1p.const c : TauCeti.W1p volume rdDomain 2) = (c, c) := by
    rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalRepresentativeL_const]; rfl
  have hc' : TauCeti.W1p.intervalTraceL rdIntervalLt u₁ = (-c, -c) := hc
  have htrace : TauCeti.W1p.intervalTraceL rdIntervalLt w = (0, 0) := by
    dsimp only [w]; rw [map_add, hc', htrace_const]; ext <;> simp
  have hwirt := TauCeti.W1p.integral_value_sq_le_wirtinger rdIntervalLt w htrace
  have hL : ∫ ξ in (-1 : ℝ)..1, TauCeti.W1p.value w ξ ^ 2 =
      ∫ ξ in (-1 : ℝ)..1, (TauCeti.Wkp.value 2 u ξ + c) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_rdMeasure (TauCeti.W1p.value_add_const_ae u₁ c)]
      with ξ hξ hmem
    dsimp only [w]; rw [hξ hmem]; simp only [u₁, TauCeti.Wkp.value_lowerOrder_one]
  have hR : ∫ ξ in (-1 : ℝ)..1, TauCeti.W1p.gradient w ξ ^ 2 =
      ∫ ξ in (-1 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) ξ ^ 2 := by
    dsimp only [w]; rw [TauCeti.W1p.gradient_add_const u₁ c]
  have hconst : ((1 - (-1 : ℝ)) / Real.pi) ^ 2 ≤ 2 := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hdiv : (1 - (-1 : ℝ)) / Real.pi ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hnn : 0 ≤ (1 - (-1 : ℝ)) / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
    nlinarith [sq_nonneg ((1 - (-1 : ℝ)) / Real.pi - 1)]
  have hgrad_nn : 0 ≤ ∫ ξ in (-1 : ℝ)..1,
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) ξ ^ 2 :=
    intervalIntegral.integral_nonneg rdIntervalLt.le fun _ _ ↦ sq_nonneg _
  rw [hL, hR] at hwirt
  exact hwirt.trans (mul_le_mul_of_nonneg_right hconst hgrad_nn)

/-- Wirtinger bound `∫_{-1}^1 (r + 2)^2 ≤ 2 ∫_{-1}^1 (r_ξ)^2` for `r ∈ H²(-1, 1)` with
`r(±1) = -2`. -/
theorem integral_shift_r_sq_le (r : TauCeti.Wkp volume rdDomain 2 2)
    (hr : TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 r) = (-2, -2)) :
    ∫ ξ in (-1 : ℝ)..1, (TauCeti.Wkp.value 2 r ξ + 2) ^ 2 ≤
      2 * ∫ ξ in (-1 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 r) ξ ^ 2 :=
  integral_shift_sq_le_of_trace r 2 hr

/-- Wirtinger bound `∫_{-1}^1 (s + 4)^2 ≤ 2 ∫_{-1}^1 (s_ξ)^2` for `s ∈ H²(-1, 1)` with
`s(±1) = -4`. -/
theorem integral_shift_s_sq_le (s : TauCeti.Wkp volume rdDomain 2 2)
    (hs : TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 s) = (-4, -4)) :
    ∫ ξ in (-1 : ℝ)..1, (TauCeti.Wkp.value 2 s ξ + 4) ^ 2 ≤
      2 * ∫ ξ in (-1 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 s) ξ ^ 2 :=
  integral_shift_sq_le_of_trace s 4 hs

/-! ### 4. Lyapunov Dissipation Inequality and Absorbing Ellipsoid Theorem -/

/-- Exact sum-of-squares decomposition for `4 t + 2 t^2 + 3 t^3 + t^4 + 29`. -/
theorem quartic_sos_eq (t : ℝ) :
    4 * t + 2 * t ^ 2 + 3 * t ^ 3 + t ^ 4 =
      (t ^ 2 / 2 + 3 * t) ^ 2 + (3 / 4) * (t ^ 2 - 6) ^ 2 + 2 * (t + 1) ^ 2 - 29 := by
  ring

/-- Global quartic lower bound `-29 ≤ 4 t + 2 t^2 + 3 t^3 + t^4` for all `t : ℝ`. -/
theorem neg_29_le_quartic (t : ℝ) : (-29 : ℝ) ≤ 4 * t + 2 * t ^ 2 + 3 * t ^ 3 + t ^ 4 := by
  rw [quartic_sos_eq]
  linarith [sq_nonneg (t ^ 2 / 2 + 3 * t), sq_nonneg (t ^ 2 - 6), sq_nonneg (t + 1)]

/-- For every `α > 1 / D`, there exists `b > 0` such that the infinite-dimensional Lyapunov
dissipation inequality `0 ≤ b - pdeLyapunov (r, s) - α * pdeLyapDeriv r s` holds uniformly for all
`(r, s) ∈ H²(-1, 1)²` satisfying `r(±1) = -2` and `s(±1) = -4`. -/
theorem exists_lyapunov_dissipation_pde {α : ℝ} (hα : 1 / rdDiffusion < α) :
    ∃ b : ℝ, 0 < b ∧
      ∀ r s : TauCeti.Wkp volume rdDomain 2 2,
        TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 r) = (-2, -2) →
        TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 s) = (-4, -4) →
        0 ≤ b - pdeLyapunov (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) -
          α * pdeLyapDeriv r s := by
  have hD : 0 < rdDiffusion := rdDiffusion_pos
  have hα_pos : 0 < α := lt_trans (one_div_pos.mpr hD) hα
  have hδα : 0 < α * rdDiffusion - 1 := by
    have hmul : 1 < α * rdDiffusion := (div_lt_iff₀ hD).mp hα
    linarith
  let δ : ℝ := α * rdDiffusion - 1
  have hδ_ne : δ ≠ 0 := hδα.ne'
  refine ⟨8400 * α + (201 * α) ^ 2 / (50 * δ), by positivity, fun r s hr hs ↦ ?_⟩
  let r₀ : ℝ → ℝ := TauCeti.Wkp.value 2 r
  let s₀ : ℝ → ℝ := TauCeti.Wkp.value 2 s
  let r₁ : ℝ → ℝ := TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 r)
  let s₁ : ℝ → ℝ := TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 s)
  have hv_int : pdeLyapunov (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) =
      (∫ ξ in (-1 : ℝ)..1, (r₀ ξ + 2) ^ 2) + 100 * ∫ ξ in (-1 : ℝ)..1, (s₀ ξ + 4) ^ 2 := by
    rw [pdeLyapunov_eq_intervalIntegral, intervalIntegral.integral_add
      (intervalIntegrable_shift_sq _ 2) ((intervalIntegrable_shift_sq _ 4).const_mul 100),
      intervalIntegral.integral_const_mul]
  have hi_r1 : IntervalIntegrable (fun ξ ↦ r₁ ξ ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le rdIntervalLt.le).mpr
      (MeasureTheory.Lp.memLp
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 r))).integrable_sq
  have hi_s1 : IntervalIntegrable (fun ξ ↦ s₁ ξ ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le rdIntervalLt.le).mpr
      (MeasureTheory.Lp.memLp
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 s))).integrable_sq
  have hi_q : IntervalIntegrable (fun ξ ↦ 4 * r₀ ξ + 2 * r₀ ξ ^ 2 + 3 * r₀ ξ ^ 3 + r₀ ξ ^ 4)
      volume (-1) 1 :=
    ((((intervalIntegrable_of_memLp_two
      (MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 r))).const_mul (4 : ℝ)).add
      ((intervalIntegrable_of_memLp_two (memLp_value_pow r 2 2)).const_mul (2 : ℝ))).add
      ((intervalIntegrable_of_memLp_two (memLp_value_pow r 3 2)).const_mul (3 : ℝ))).add
      (intervalIntegrable_of_memLp_two (memLp_value_pow r 4 2))
  have hi_s0 : IntervalIntegrable (fun ξ ↦ 402 * s₀ ξ + 8) volume (-1) 1 :=
    ((intervalIntegrable_of_memLp_two
      (MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 s))).const_mul (402 : ℝ)).add
      intervalIntegrable_const
  have hderiv_split : pdeLyapDeriv r s =
      -2 * rdDiffusion * (∫ ξ in (-1 : ℝ)..1, r₁ ξ ^ 2) -
        200 * (∫ ξ in (-1 : ℝ)..1, 4 * r₀ ξ + 2 * r₀ ξ ^ 2 + 3 * r₀ ξ ^ 3 + r₀ ξ ^ 4) -
        200 * rdDiffusion * (∫ ξ in (-1 : ℝ)..1, s₁ ξ ^ 2) +
        (∫ ξ in (-1 : ℝ)..1, 402 * s₀ ξ + 8) := by
    have h1 := hi_r1.const_mul (-2 * rdDiffusion)
    have h2 := hi_q.const_mul (200 : ℝ)
    have h3 : IntervalIntegrable (fun ξ ↦ 200 * rdDiffusion * s₁ ξ ^ 2) volume (-1) 1 := by
      simpa only [mul_assoc] using (hi_s1.const_mul rdDiffusion).const_mul (200 : ℝ)
    have h12 := h1.sub h2
    have h123 := h12.sub h3
    have h_congr : pdeLyapDeriv r s = ∫ ξ in (-1 : ℝ)..1,
        ((-2 * rdDiffusion * r₁ ξ ^ 2 -
          200 * (4 * r₀ ξ + 2 * r₀ ξ ^ 2 + 3 * r₀ ξ ^ 3 + r₀ ξ ^ 4) -
          200 * rdDiffusion * s₁ ξ ^ 2) + (402 * s₀ ξ + 8)) := by
      rw [pdeLyapDeriv_eq_integral r s hr hs]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [h_congr, intervalIntegral.integral_add h123 hi_s0, intervalIntegral.integral_sub h12 h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hwR := integral_shift_r_sq_le r hr
  have hwS := integral_shift_s_sq_le s hs
  have hr1_nn : 0 ≤ ∫ ξ in (-1 : ℝ)..1, r₁ ξ ^ 2 :=
    intervalIntegral.integral_nonneg rdIntervalLt.le fun _ _ ↦ sq_nonneg _
  have hR_bound : 0 ≤ 2 * (α * rdDiffusion) * (∫ ξ in (-1 : ℝ)..1, r₁ ξ ^ 2) -
      ∫ ξ in (-1 : ℝ)..1, (r₀ ξ + 2) ^ 2 := by
    have hdelta_nn : 0 ≤ 2 * δ * ∫ ξ in (-1 : ℝ)..1, r₁ ξ ^ 2 := by positivity
    have haux : 2 * ∫ ξ in (-1 : ℝ)..1, r₁ ξ ^ 2 =
        2 * (α * rdDiffusion) * (∫ ξ in (-1 : ℝ)..1, r₁ ξ ^ 2) -
        2 * δ * (∫ ξ in (-1 : ℝ)..1, r₁ ξ ^ 2) := by dsimp only [δ]; ring
    linarith
  have hS_grad_bound : 100 * δ * (∫ ξ in (-1 : ℝ)..1, (s₀ ξ + 4) ^ 2) ≤
      200 * (α * rdDiffusion) * (∫ ξ in (-1 : ℝ)..1, s₁ ξ ^ 2) -
      100 * ∫ ξ in (-1 : ℝ)..1, (s₀ ξ + 4) ^ 2 := by
    have h1 : 100 * δ * ∫ ξ in (-1 : ℝ)..1, (s₀ ξ + 4) ^ 2 ≤
        100 * δ * (2 * ∫ ξ in (-1 : ℝ)..1, s₁ ξ ^ 2) :=
      mul_le_mul_of_nonneg_left hwS (by positivity)
    dsimp only [δ] at h1 ⊢; linarith
  have hquartic_int : -58 ≤
      ∫ ξ in (-1 : ℝ)..1, (4 * r₀ ξ + 2 * r₀ ξ ^ 2 + 3 * r₀ ξ ^ 3 + r₀ ξ ^ 4) := by
    have hle := intervalIntegral.integral_mono_on rdIntervalLt.le
      (intervalIntegrable_const (c := (-29 : ℝ))) hi_q fun ξ _ ↦ neg_29_le_quartic (r₀ ξ)
    have hc : ∫ _ in (-1 : ℝ)..1, (-29 : ℝ) = -58 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    linarith
  have hs_pt : ∀ ξ : ℝ,
      1600 * α - (201 * α) ^ 2 / (100 * δ) ≤
        100 * δ * (s₀ ξ + 4) ^ 2 - α * (402 * s₀ ξ + 8) := fun ξ ↦ by
    have hsq : 0 ≤ (100 * δ * (s₀ ξ + 4) - 201 * α) ^ 2 / (100 * δ) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : (100 * δ * (s₀ ξ + 4) - 201 * α) ^ 2 / (100 * δ) =
        100 * δ * (s₀ ξ + 4) ^ 2 - α * (402 * s₀ ξ + 8) -
          (1600 * α - (201 * α) ^ 2 / (100 * δ)) := by
      field_simp [hδ_ne]; ring
    linarith
  have hs_int : 3200 * α - (201 * α) ^ 2 / (50 * δ) ≤
      100 * δ * (∫ ξ in (-1 : ℝ)..1, (s₀ ξ + 4) ^ 2) -
      α * ∫ ξ in (-1 : ℝ)..1, (402 * s₀ ξ + 8) := by
    have hi_lhs :=
      ((intervalIntegrable_shift_sq (TauCeti.Wkp.value 2 s) 4).const_mul (100 * δ)).sub
        (hi_s0.const_mul α)
    have hmono := intervalIntegral.integral_mono_on rdIntervalLt.le
      (intervalIntegrable_const (c := 1600 * α - (201 * α) ^ 2 / (100 * δ))) hi_lhs
      fun ξ _ ↦ hs_pt ξ
    have hc : ∫ _ in (-1 : ℝ)..1, (1600 * α - (201 * α) ^ 2 / (100 * δ)) =
        3200 * α - (201 * α) ^ 2 / (50 * δ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hδ_ne]; ring
    rw [intervalIntegral.integral_sub
        ((intervalIntegrable_shift_sq (TauCeti.Wkp.value 2 s) 4).const_mul (100 * δ))
        (hi_s0.const_mul α), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hmono
    linarith
  have hr_quart_mul : -11600 * α ≤
      200 * α * ∫ ξ in (-1 : ℝ)..1, (4 * r₀ ξ + 2 * r₀ ξ ^ 2 + 3 * r₀ ξ ^ 3 + r₀ ξ ^ 4) := by
    nlinarith
  rw [hv_int, hderiv_split]
  linarith

/-- **Global PDE Ellipsoid Absorption Theorem**: given any trajectory `X : ℝ → RDState` that
remains in the Dirichlet `H²(-1, 1)` domain for all `t ≥ 0` and satisfies `X'(t) = rdPdeRhs r s`
on `[0, ∞)` together with the Lyapunov dissipation inequality, `pdeLyapunov (X t)` decays
exponentially toward `b` and `{z : RDState | pdeLyapunov z ≤ b}` is a nonempty, closed, bounded
absorbing ellipsoid in `L²(-1, 1) × L²(-1, 1)`. -/
theorem pde_absorbing_ellipsoid_of_trajectory {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b)
    (hdiss : ∀ r s : TauCeti.Wkp volume rdDomain 2 2,
      TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 r) = (-2, -2) →
      TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 s) = (-4, -4) →
      0 ≤ b - pdeLyapunov (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) -
        α * pdeLyapDeriv r s)
    {X : ℝ → RDState}
    (hX : ∀ t ≥ (0 : ℝ), ∃ r s : TauCeti.Wkp volume rdDomain 2 2,
      TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 r) = (-2, -2) ∧
      TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 s) = (-4, -4) ∧
      X t = (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) ∧
      HasDerivWithinAt X (rdPdeRhs r s) (Ici 0) t) :
    (∀ t ≥ (0 : ℝ), pdeLyapunov (X t) ≤ b + (pdeLyapunov (X 0) - b) * Real.exp (-t / α)) ∧
      {z : RDState | pdeLyapunov z ≤ b}.Nonempty ∧
      IsClosed {z : RDState | pdeLyapunov z ≤ b} ∧
      Bornology.IsBounded {z : RDState | pdeLyapunov z ≤ b} ∧
      Tendsto (fun t ↦ Metric.infDist (X t) {z : RDState | pdeLyapunov z ≤ b}) atTop (𝓝 0) ∧
      ∀ b' > b, ∃ T : ℝ, ∀ t ≥ T, pdeLyapunov (X t) ≤ b' := by
  let V : ℝ → ℝ := fun t ↦ pdeLyapunov (X t)
  let V' : ℝ → ℝ := fun t ↦
    if ht : 0 ≤ t then pdeLyapDeriv (hX t ht).choose (hX t ht).choose_spec.choose else 0
  have hX_cont : ContinuousOn X (Ici 0) := fun t ht ↦ by
    obtain ⟨_, _, _, _, _, hder⟩ := hX t ht; exact hder.continuousWithinAt
  have hV_cont : ContinuousOn V (Ici 0) := continuous_pdeLyapunov.comp_continuousOn hX_cont
  have hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht
    let r := (hX t ht0).choose
    let s := (hX t ht0).choose_spec.choose
    have hspec := (hX t ht0).choose_spec.choose_spec
    have hcomp := (hasFDerivAt_pdeLyapunov (X t)).comp_hasDerivWithinAt t
      (hspec.2.2.2.mono (Ici_subset_Ici.mpr ht0))
    have hval : pdeLyapunovFDeriv (X t) (rdPdeRhs r s) = V' t := by
      rw [hspec.2.2.1, ← (hasFDerivAt_pdeLyapunov _).fderiv, fderiv_pdeLyapunov_rdPdeRhs]
      dsimp only [V']
      split_ifs
      rfl
    exact hval ▸ hcomp
  have hVle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -α⁻¹ * V t + b * α⁻¹ := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht
    let r := (hX t ht0).choose
    let s := (hX t ht0).choose_spec.choose
    have hspec := (hX t ht0).choose_spec.choose_spec
    have hd := hdiss r s hspec.1 hspec.2.1
    have hVt : V t = pdeLyapunov (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) :=
      congrArg pdeLyapunov hspec.2.2.1
    have hV't : V' t = pdeLyapDeriv r s := by dsimp only [V']; split_ifs; rfl
    rw [← hVt, ← hV't] at hd
    have hmul : α * V' t ≤ b - V t := by linarith
    calc V' t = α⁻¹ * (α * V' t) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * (b - V t) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)
      _ = -α⁻¹ * V t + b * α⁻¹ := by ring
  have hdecay : ∀ t ≥ (0 : ℝ),
      pdeLyapunov (X t) ≤ b + (pdeLyapunov (X 0) - b) * Real.exp (-t / α) := fun t ht ↦ by
    have hgr := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (inv_pos.mpr hα)
      hV_cont hVd hVle ht
    have hdiv : (b * α⁻¹) / α⁻¹ = b := by field_simp [hα.ne']
    have hexp : -α⁻¹ * t = -t / α := by ring
    rw [hdiv, hexp] at hgr; dsimp only [V] at hgr; linarith
  have htend_exp : Tendsto (fun t : ℝ ↦ (pdeLyapunov (X 0) - b) * Real.exp (-t / α))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ (-1 / α) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num) hα)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t / α)) atTop (𝓝 0) := by
      rw [show (fun t : ℝ ↦ Real.exp (-t / α)) = Real.exp ∘ fun t ↦ (-1 / α) * t by
        ext t; simp only [Function.comp_apply]; ring_nf]
      exact Real.tendsto_exp_atBot.comp hdiv
    simpa [mul_zero] using tendsto_const_nhds.mul hexp
  have htend_sqrt : Tendsto
      (fun t : ℝ ↦ Real.sqrt (max ((pdeLyapunov (X 0) - b) * Real.exp (-t / α)) 0))
      atTop (𝓝 0) := by
    simpa using (htend_exp.max (tendsto_const_nhds (x := (0 : ℝ)))).sqrt
  have htend_inf : Tendsto (fun t ↦ Metric.infDist (X t) {z : RDState | pdeLyapunov z ≤ b})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_sqrt
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (infDist_sublevel_pdeLyapunov_le hb (X t)).trans
      (Real.sqrt_le_sqrt (max_le_max_right 0 (by linarith [hdecay t ht])))
  refine ⟨hdecay, ⟨rdCenter, by simpa using hb⟩, isClosed_sublevel_pdeLyapunov b,
    isBounded_sublevel_pdeLyapunov b, htend_inf, fun b' hb' ↦ ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htend_exp.eventually (gt_mem_nhds (sub_pos.mpr hb')))
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  linarith [hdecay t ((le_max_right T 0).trans ht), hT t ((le_max_left T 0).trans ht)]

/-- **Absorbing ellipsoid in `L²(-1, 1) × L²(-1, 1)` for the reaction--diffusion PDE**: there
exists `b > 0` such that `{z : RDState | pdeLyapunov z ≤ b}` is nonempty, closed, bounded, and
absorbs every trajectory remaining in the Dirichlet `H²(-1, 1)` domain. -/
theorem pde_absorbing_ellipsoid :
    ∃ b : ℝ, 0 < b ∧
      {z : RDState | pdeLyapunov z ≤ b}.Nonempty ∧
      IsClosed {z : RDState | pdeLyapunov z ≤ b} ∧
      Bornology.IsBounded {z : RDState | pdeLyapunov z ≤ b} ∧
      ∀ X : ℝ → RDState,
        (∀ t ≥ (0 : ℝ), ∃ r s : TauCeti.Wkp volume rdDomain 2 2,
          TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 r) = (-2, -2) ∧
          TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 s) = (-4, -4) ∧
          X t = (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) ∧
          HasDerivWithinAt X (rdPdeRhs r s) (Ici 0) t) →
        Tendsto (fun t ↦ Metric.infDist (X t) {z : RDState | pdeLyapunov z ≤ b}) atTop (𝓝 0) ∧
          ∀ b' > b, ∃ T : ℝ, ∀ t ≥ T, pdeLyapunov (X t) ≤ b' := by
  let α : ℝ := 1 / rdDiffusion + 1
  have hα : 1 / rdDiffusion < α := lt_add_one _
  have hα_pos : 0 < α := lt_trans (one_div_pos.mpr rdDiffusion_pos) hα
  obtain ⟨b, hb_pos, hdiss⟩ := exists_lyapunov_dissipation_pde hα
  refine ⟨b, hb_pos, ⟨rdCenter, by simpa using hb_pos.le⟩,
    isClosed_sublevel_pdeLyapunov b, isBounded_sublevel_pdeLyapunov b, fun X hX ↦ ?_⟩
  obtain ⟨_, _, _, _, htend, henter⟩ :=
    pde_absorbing_ellipsoid_of_trajectory hα_pos hb_pos.le hdiss hX
  exact ⟨htend, henter⟩

/-! ### 5. Non-Vacuity Witness on the Dirichlet `H²(-1, 1)` Domain -/

/-- Non-vacuity witness: the smooth functions `r(ξ) = -2 + (1 - ξ^2)` and `s(ξ) = -4` define a
non-center state in `H²(-1, 1) × H²(-1, 1)` satisfying the Dirichlet boundary conditions
`r(±1) = -2`, `s(±1) = -4` and `0 < pdeLyapunov (r, s)`. -/
theorem exists_dirichlet_h2_witness :
    ∃ r s : TauCeti.Wkp volume rdDomain 2 2,
      TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 r) = (-2, -2) ∧
      TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 s) = (-4, -4) ∧
      (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) ≠ rdCenter ∧
      0 < pdeLyapunov (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) ∧
      (TauCeti.Wkp.value 2 r : ℝ → ℝ) =ᵐ[rdMeasure] (fun ξ ↦ -2 + (1 - ξ ^ 2)) ∧
      (TauCeti.Wkp.value 2 s : ℝ → ℝ) =ᵐ[rdMeasure] (fun _ ↦ -4) := by
  let rFun : ℝ → ℝ := fun ξ ↦ -2 + (1 - ξ ^ 2)
  let sFun : ℝ → ℝ := fun _ ↦ -4
  have mkLp : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (-1) 1) → MemLp f 2 rdMeasure := fun hf ↦
    ContinuousOn.memLp_restrict_of_subset_isCompact hf isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hr_cont : Continuous rFun := by fun_prop
  have hr_cd : ContDiffOn ℝ 2 rFun (Ioo (-1) 1) :=
    ((contDiff_const (c := (-2 : ℝ))).add
      ((contDiff_const (c := (1 : ℝ))).sub (contDiff_id.pow 2))).contDiffOn
  have hdr : deriv rFun = fun ξ ↦ -2 * ξ := by
    ext ξ
    have h1 : HasDerivAt rFun (-2 * ξ) ξ := by
      convert (hasDerivAt_const ξ (-2 : ℝ)).add
        ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ)) using 1
      ring
    exact h1.deriv
  have hd2r : iteratedDeriv 2 rFun = fun _ ↦ -2 := by
    ext ξ; rw [iteratedDeriv_succ, iteratedDeriv_one, hdr]
    exact (by simpa using (hasDerivAt_id' ξ).const_mul (-2 : ℝ) :
      HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) ξ).deriv
  obtain ⟨r, hr0_ae, _, _⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hr_cd
    (mkLp hr_cont.continuousOn)
    (mkLp (hdr ▸ (continuous_const.mul continuous_id).continuousOn))
    (mkLp (hd2r ▸ continuousOn_const))
  have hds : deriv sFun = fun _ ↦ 0 := by ext ξ; simp [sFun]
  have hd2s : iteratedDeriv 2 sFun = fun _ ↦ 0 := by
    ext ξ; rw [iteratedDeriv_succ, iteratedDeriv_one, hds]; simp
  obtain ⟨s, hs0_ae, _, _⟩ := TauCeti.Wkp.exists_two_of_contDiffOn
    (contDiffOn_const : ContDiffOn ℝ 2 sFun (Ioo (-1) 1))
    (mkLp continuousOn_const) (mkLp (hds ▸ continuousOn_const)) (mkLp (hd2s ▸ continuousOn_const))
  have hr_trace : TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 r) =
      (-2, -2) := by
    let r₁ : TauCeti.W1p volume rdDomain 2 := TauCeti.Wkp.lowerOrder 1 r
    have hae1 : (TauCeti.W1p.value r₁ : ℝ → ℝ) =ᵐ[rdMeasure] rFun := by
      simpa [r₁, TauCeti.Wkp.value_lowerOrder_one] using hr0_ae
    change TauCeti.W1p.intervalTraceL rdIntervalLt r₁ = (-2, -2)
    rw [TauCeti.W1p.intervalTraceL_apply,
      TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn rdIntervalLt
        r₁ hr_cont.continuousOn hae1 (left_mem_Icc.2 rdIntervalLt.le),
      TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn rdIntervalLt
        r₁ hr_cont.continuousOn hae1 (right_mem_Icc.2 rdIntervalLt.le)]
    norm_num [rFun]
  have hs_trace : TauCeti.W1p.intervalTraceL rdIntervalLt (TauCeti.Wkp.lowerOrder 1 s) =
      (-4, -4) := by
    let s₁ : TauCeti.W1p volume rdDomain 2 := TauCeti.Wkp.lowerOrder 1 s
    have hae1 : (TauCeti.W1p.value s₁ : ℝ → ℝ) =ᵐ[rdMeasure] sFun := by
      simpa [s₁, TauCeti.Wkp.value_lowerOrder_one] using hs0_ae
    change TauCeti.W1p.intervalTraceL rdIntervalLt s₁ = (-4, -4)
    rw [TauCeti.W1p.intervalTraceL_apply,
      TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn rdIntervalLt
        s₁ continuousOn_const hae1 (left_mem_Icc.2 rdIntervalLt.le),
      TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn rdIntervalLt
        s₁ continuousOn_const hae1 (right_mem_Icc.2 rdIntervalLt.le)]
  have hlyap_pos : 0 < pdeLyapunov (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) := by
    rw [pdeLyapunov_eq_intervalIntegral]
    have hcongr : ∫ ξ in (-1 : ℝ)..1,
        ((TauCeti.Wkp.value 2 r ξ + 2) ^ 2 + 100 * (TauCeti.Wkp.value 2 s ξ + 4) ^ 2) =
        ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_rdMeasure hr0_ae,
        ae_uIoc_of_ae_rdMeasure hs0_ae] with ξ hrξ hsξ hmem
      rw [hrξ hmem, hsξ hmem]; dsimp only [rFun, sFun]; ring
    rw [hcongr]
    exact intervalIntegral.integral_pos rdIntervalLt (by fun_prop)
      (fun ξ _ ↦ sq_nonneg _) ⟨0, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hne : (TauCeti.Wkp.value 2 r, TauCeti.Wkp.value 2 s) ≠ rdCenter := by
    intro h; rw [h, pdeLyapunov_center] at hlyap_pos; exact lt_irrefl 0 hlyap_pos
  exact ⟨r, s, hr_trace, hs_trace, hne, hlyap_pos, hr0_ae, hs0_ae⟩

end

end Papers.arxiv_2604_26933
