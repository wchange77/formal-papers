module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-Driven Model Selections of Second-Order Particle Dynamics via Integrating Gaussian
   Processes with Low-Dimensional Interacting Structures", arXiv:2311.00902 (v1),
   https://arxiv.org/abs/2311.00902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2311_00902.ExplorationMeasures
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coercivity for i.i.d. Product Measures and Uniform-Cube Non-Degeneracy

This module establishes the nonnegativity of pairwise difference expectations for three i.i.d.
random vectors in $\mathbb{R}^d$, proves the sharp coercivity inequality with constant
$\frac{N - 1}{N^2}$ for independent compactly supported i.i.d. position and velocity product
measures, verifies open-positivity non-degeneracy of $\tilde{\rho}_r = \tilde{\rho}_r^E \times
\tilde{\rho}_r^A$ when single-agent positions and velocities are uniform on a cube of side
length $L_{\mathrm{cube}} \ge R / \sqrt{d}$, and exhibits a concrete joint well-posed RKHS
configuration for `arXiv:2311.00902v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_00902.integral_iid_diff_mul_nonneg`,
  `Papers.arxiv_2311_00902.integral_iid_diff_mul_inner_nonneg`: nonnegativity of
  $\mathbb{E}[g(X - Y) g(X - Z)]$ and $\mathbb{E}[g(X - Y) g(X - Z)\langle X - Y, X - Z\rangle]$
  for i.i.d. random vectors $X, Y, Z$ in $\mathbb{R}^d$ under integrability alone.
* `Papers.arxiv_2311_00902.iidStateMeasure`,
  `Papers.arxiv_2311_00902.stateL2NormSq_iidStateMeasure_ge`,
  `Papers.arxiv_2311_00902.satisfiesCoercivity_iidStateMeasure`,
  `Papers.arxiv_2311_00902.stateL2NormSq_interactionForce_iidStateMeasure_ge`: i.i.d. product
  phase-space measure and sharp coercivity lower bound with constants
  $c_{\mathcal{H}_{K^E}} = c_{\mathcal{H}_{K^A}} = \frac{N - 1}{N^2}$.
* `Papers.arxiv_2311_00902.uniformCubeMeasure`,
  `Papers.arxiv_2311_00902.isProbabilityMeasure_uniformCubeMeasure`,
  `Papers.arxiv_2311_00902.isCompact_support_uniformCubeMeasure`,
  `Papers.arxiv_2311_00902.isNonDegeneratePairMeasure_uniformCube`,
  `Papers.arxiv_2311_00902.exists_joint_wellPosed_uniformCube_rkhs`: uniform measure on
  $[0, L_{\mathrm{cube}}]^d$, open-positivity non-degeneracy for $L_{\mathrm{cube}} \ge R /
  \sqrt{d}$, and explicit joint non-vacuity witness with injective RKHS forward operator.

## Source correspondence

* `\label{2ndordersingle:coercivity}`, `\label{coercivityidex}` (`ms.tex:1008–1014`),
  uniform-cube non-degeneracy remark for `\label{assump2}` (`ms.tex:1025`), and RKHS injectivity
  (`ms.tex:1027`).
* `\label{2ndordersingle:coercivity2}`, and `\label{lemma1B}`
  (`ms.tex:2217–2278`).
-/

public section

namespace Papers.arxiv_2311_00902

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ### Section 1: Difference expectations for three i.i.d. random vectors -/

private noncomputable def truncBall {d : ℕ} (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖u‖ ≤ (n : ℝ) then max (-(n : ℝ)) (min (n : ℝ) (g u)) else 0

private theorem truncBall_props {d : ℕ} (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) :
    Measurable (truncBall n g) ∧
      (∀ u, |truncBall n g u| ≤ (n : ℝ) ∧ |truncBall n g u| ≤ |g u|) ∧
      (∀ u, Filter.Tendsto (fun m : ℕ ↦ truncBall m g u) Filter.atTop (nhds (g u))) := by
  refine ⟨Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    (measurable_const.max (measurable_const.min hg)) measurable_const, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    unfold truncBall; split_ifs
    · refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
        abs_le.mpr ⟨(le_min (by linarith [abs_nonneg (g u)]) (neg_abs_le _)).trans
          (le_max_right _ _), max_le (by linarith [abs_nonneg (g u)])
          ((min_le_right _ _).trans (le_abs_self _))⟩⟩
    · simp [hn, abs_nonneg]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max ‖u‖ |g u|)] with m hm
    have hgu := abs_le.mp ((le_max_right _ _).trans hm)
    simp [truncBall, (le_max_left _ _).trans hm, min_eq_right hgu.2, max_eq_right hgu.1]

private theorem integral_iid_diff_mul_nonneg_of_bounded {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hInd : iIndepFun ![X, Y, Z] P) (hXY : IdentDistrib X Y P P) (hXZ : IdentDistrib X Z P P)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : 0 ≤ B) (hBdd : ∀ u, |ψ u| ≤ B) :
    0 ≤ ∫ ω, ψ (X ω - Y ω) * ψ (X ω - Z ω) ∂P := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable_fst).mpr ‹_›
  have hFm : ∀ i : Fin 3, AEMeasurable (![X, Y, Z] i) P := fun i ↦ by
    fin_cases i; exacts [hXY.aemeasurable_fst, hXY.aemeasurable_snd, hXZ.aemeasurable_snd]
  have hYZ : Y ⟂ᵢ[P] Z := by simpa using hInd.indepFun (show (1 : Fin 3) ≠ 2 by decide)
  have hX_YZ : X ⟂ᵢ[P] (fun ω ↦ (Y ω, Z ω)) :=
    (hInd.indepFun_prodMk₀ hFm 1 2 0 (by decide) (by decide)).symm
  have hMap : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) = (P.map X).prod ((P.map X).prod (P.map X)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXY.aemeasurable_fst
        (hXY.aemeasurable_snd.prodMk hXZ.aemeasurable_snd)).mp hX_YZ,
      (indepFun_iff_map_prod_eq_prod_map_map hXY.aemeasurable_snd hXZ.aemeasurable_snd).mp hYZ,
      ← hXY.map_eq, ← hXZ.map_eq]
  let Φ : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ ψ (p.1 - p.2.1) * ψ (p.1 - p.2.2)
  have hmΦ : Measurable Φ :=
    (hψ.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).mul
      (hψ.comp (measurable_fst.sub (measurable_snd.comp measurable_snd)))
  have hIntΦ : Integrable Φ ((P.map X).prod ((P.map X).prod (P.map X))) :=
    Integrable.of_bound hmΦ.aestronglyMeasurable (B ^ 2) <| Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, sq]; exact mul_le_mul (hBdd _) (hBdd _) (abs_nonneg _) hB
  rw [show (∫ ω, ψ (X ω - Y ω) * ψ (X ω - Z ω) ∂P) =
      ∫ p, Φ p ∂((P.map X).prod ((P.map X).prod (P.map X))) by
    rw [← hMap, integral_map (hXY.aemeasurable_fst.prodMk
      (hXY.aemeasurable_snd.prodMk hXZ.aemeasurable_snd)) hmΦ.aestronglyMeasurable],
    integral_prod Φ hIntΦ]
  refine integral_nonneg fun x ↦ ?_
  change 0 ≤ ∫ yz, ψ (x - yz.1) * ψ (x - yz.2) ∂((P.map X).prod (P.map X))
  rw [integral_prod_mul (μ := P.map X) (ν := P.map X) (fun y ↦ ψ (x - y)) (fun z ↦ ψ (x - z)),
    ← sq]; exact sq_nonneg _

/-- For any three i.i.d. random vectors $X, Y, Z$ in $\mathbb{R}^d$ and any measurable scalar
function $g : \mathbb{R}^d \to \mathbb{R}$ such that $g(X - Y) g(X - Z)$ is integrable,
$\mathbb{E}[g(X - Y) g(X - Z)] \ge 0$. -/
theorem integral_iid_diff_mul_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hIndep : iIndepFun ![X, Y, Z] P) (hXY : IdentDistrib X Y P P) (hXZ : IdentDistrib X Z P P)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    (hInt : Integrable (fun ω ↦ g (X ω - Y ω) * g (X ω - Z ω)) P) :
    0 ≤ ∫ ω, g (X ω - Y ω) * g (X ω - Z ω) ∂P := by
  let F : ℕ → Ω → ℝ := fun n ω ↦ truncBall n g (X ω - Y ω) * truncBall n g (X ω - Z ω)
  have hMeasF (n) : AEStronglyMeasurable (F n) P :=
    (((truncBall_props n hg).1.comp_aemeasurable
      (hXY.aemeasurable_fst.sub hXY.aemeasurable_snd)).mul
      ((truncBall_props n hg).1.comp_aemeasurable
        (hXY.aemeasurable_fst.sub hXZ.aemeasurable_snd))).aestronglyMeasurable
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖g (X ω - Y ω) * g (X ω - Z ω)‖) hMeasF hInt.norm
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [F, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((truncBall_props n hg).2.1 _).2 ((truncBall_props n hg).2.1 _).2
        (abs_nonneg _) (abs_nonneg _))
    (Filter.Eventually.of_forall fun ω ↦
      ((truncBall_props 0 hg).2.2 (X ω - Y ω)).mul ((truncBall_props 0 hg).2.2 (X ω - Z ω))))
    fun n ↦ integral_iid_diff_mul_nonneg_of_bounded hIndep hXY hXZ (truncBall_props n hg).1
      (Nat.cast_nonneg n) fun u ↦ ((truncBall_props n hg).2.1 u).1

/-- For any three i.i.d. random vectors $X, Y, Z$ in $\mathbb{R}^d$ and any measurable scalar
function $g : \mathbb{R}^d \to \mathbb{R}$ such that
$g(X - Y) g(X - Z)\langle X - Y, X - Z\rangle$ is integrable,
$\mathbb{E}[g(X - Y) g(X - Z)\langle X - Y, X - Z\rangle] \ge 0$. -/
theorem integral_iid_diff_mul_inner_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hIndep : iIndepFun ![X, Y, Z] P) (hXY : IdentDistrib X Y P P) (hXZ : IdentDistrib X Z P P)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    (hInt : Integrable (fun ω ↦ g (X ω - Y ω) * g (X ω - Z ω) * ⟪X ω - Y ω, X ω - Z ω⟫) P) :
    0 ≤ ∫ ω, g (X ω - Y ω) * g (X ω - Z ω) * ⟪X ω - Y ω, X ω - Z ω⟫ ∂P := by
  have hDXY := hXY.aemeasurable_fst.sub hXY.aemeasurable_snd
  have hDXZ := hXY.aemeasurable_fst.sub hXZ.aemeasurable_snd
  let F : ℕ → Ω → ℝ := fun n ω ↦
    truncBall n g (X ω - Y ω) * truncBall n g (X ω - Z ω) * ⟪X ω - Y ω, X ω - Z ω⟫
  have hMeasF (n) : AEStronglyMeasurable (F n) P :=
    ((((truncBall_props n hg).1.comp_aemeasurable hDXY).mul
      ((truncBall_props n hg).1.comp_aemeasurable hDXZ)).mul
      (continuous_inner.measurable.comp_aemeasurable (hDXY.prodMk hDXZ))).aestronglyMeasurable
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖g (X ω - Y ω) * g (X ω - Z ω) * ⟪X ω - Y ω, X ω - Z ω⟫‖) hMeasF hInt.norm
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [F, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul ((truncBall_props n hg).2.1 _).2
        ((truncBall_props n hg).2.1 _).2 (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (Filter.Eventually.of_forall fun ω ↦ (((truncBall_props 0 hg).2.2 (X ω - Y ω)).mul
      ((truncBall_props 0 hg).2.2 (X ω - Z ω))).mul tendsto_const_nhds)) fun n ↦ ?_
  let ψ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun a u ↦ truncBall n g u * u a
  have hψm (a) : Measurable (ψ a) :=
    (truncBall_props n hg).1.mul (PiLp.continuous_apply 2 _ a).measurable
  have hBdd (a) (u) : |ψ a u| ≤ (n : ℝ) ^ 2 := by
    by_cases hu : ‖u‖ ≤ (n : ℝ)
    · rw [abs_mul, sq]; exact mul_le_mul ((truncBall_props n hg).2.1 u).1
        ((Real.norm_eq_abs (u a) ▸ PiLp.norm_apply_le u a).trans hu)
        (abs_nonneg _) (Nat.cast_nonneg n)
    · simp [ψ, truncBall, hu, sq_nonneg (n : ℝ)]
  have hSumEq (ω) : F n ω = ∑ a : Fin d, ψ a (X ω - Y ω) * ψ a (X ω - Z ω) := by
    simp only [F, ψ, PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp; ring
  have hCoordInt (a) : Integrable (fun ω ↦ ψ a (X ω - Y ω) * ψ a (X ω - Z ω)) P :=
    Integrable.of_bound (((hψm a).comp_aemeasurable hDXY).mul
        ((hψm a).comp_aemeasurable hDXZ)).aestronglyMeasurable ((n : ℝ) ^ 4)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, show (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
        exact mul_le_mul (hBdd a _) (hBdd a _) (abs_nonneg _) (sq_nonneg _))
  simp_rw [hSumEq]; rw [integral_finsetSum Finset.univ fun a _ ↦ hCoordInt a]
  exact Finset.sum_nonneg fun a _ ↦ integral_iid_diff_mul_nonneg_of_bounded hIndep hXY hXZ
    (hψm a) (sq_nonneg (n : ℝ)) (hBdd a)

/-! ### Section 2: Coercivity for i.i.d. compactly supported product measures -/

/-- Joint phase-space measure $\rho_{\mathbf{Y}} = \rho_{\mathbf{X}} \times \rho_{\mathbf{V}}$ in
which $\rho_{\mathbf{X}} = \mu_X^{\otimes N}$ and $\rho_{\mathbf{V}} = \mu_V^{\otimes N}$ are
independent $N$-fold i.i.d. product measures on $(\mathbb{R}^d)^N$
(` \label{2ndordersingle:coercivity}`). -/
noncomputable def iidStateMeasure {d : ℕ} (N : ℕ)
    (μX μV : Measure (EuclideanSpace ℝ (Fin d))) : Measure (StateConfig d N) :=
  (Measure.pi fun _ : Fin N ↦ μX).prod (Measure.pi fun _ : Fin N ↦ μV)

/-- Definitional formula for `iidStateMeasure`. -/
theorem iidStateMeasure_def {d : ℕ} (N : ℕ)
    (μX μV : Measure (EuclideanSpace ℝ (Fin d))) :
    iidStateMeasure N μX μV =
      (Measure.pi fun _ : Fin N ↦ μX).prod (Measure.pi fun _ : Fin N ↦ μV) := by rfl

/-- When $\mu_X$ and $\mu_V$ are probability measures on $\mathbb{R}^d$,
`iidStateMeasure N μX μV` is a probability measure on `StateConfig d N`. -/
theorem isProbabilityMeasure_iidStateMeasure {d : ℕ} (N : ℕ)
    (μX μV : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μV] :
    IsProbabilityMeasure (iidStateMeasure N μX μV) := by rw [iidStateMeasure_def]; infer_instance

/-- Marginal position distribution of `iidStateMeasure N μX μV` under `Prod.fst`. -/
theorem map_fst_iidStateMeasure {d : ℕ} (N : ℕ)
    (μX μV : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μV] :
    (iidStateMeasure N μX μV).map Prod.fst = Measure.pi fun _ : Fin N ↦ μX := by
  rw [iidStateMeasure_def]
  exact (MeasureTheory.measurePreserving_fst
    (μ := Measure.pi fun _ : Fin N ↦ μX) (ν := Measure.pi fun _ : Fin N ↦ μV)).map_eq

private theorem ae_pi_bounds {d N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hComp : IsCompact (Measure.support μ)) :
    ∃ r B : ℝ, 0 ≤ r ∧ 0 ≤ B ∧
      (∀ᵐ X ∂Measure.pi (fun _ : Fin N ↦ μ), ∀ i : Fin N, ‖X i‖ ≤ r) ∧
      (∀ᵐ X ∂Measure.pi (fun _ : Fin N ↦ μ), ∀ i j : Fin N, ‖X j - X i‖ ≤ B) := by
  obtain ⟨r₀, hr₀⟩ := hComp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hSupp : ∀ᵐ X ∂Measure.pi (fun _ : Fin N ↦ μ), ∀ i : Fin N, X i ∈ Measure.support μ :=
    Filter.eventually_all.mpr fun i ↦
      (MeasureTheory.measurePreserving_eval _ i).quasiMeasurePreserving.ae Measure.support_mem_ae
  have hNorm : ∀ᵐ X ∂Measure.pi (fun _ : Fin N ↦ μ), ∀ i : Fin N, ‖X i‖ ≤ max r₀ 0 := by
    filter_upwards [hSupp] with X hX i
    exact ((dist_zero_right (X i)).symm ▸ Metric.mem_closedBall.mp (hr₀ (hX i))).trans
      (le_max_left r₀ 0)
  refine ⟨max r₀ 0, 2 * max r₀ 0, le_max_right r₀ 0, by positivity, hNorm, ?_⟩
  filter_upwards [hNorm] with X hX i j
  exact (norm_sub_le (X j) (X i)).trans (by linarith [hX j, hX i])

private theorem integrable_pairDiff_sq_pi {d N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hComp : IsCompact (Measure.support μ)) (i j : Fin N) :
    Integrable (fun X : PosConfig d N ↦ ‖X j - X i‖ ^ 2) (Measure.pi fun _ : Fin N ↦ μ) := by
  obtain ⟨_, B, _, _, _, hAe⟩ := ae_pi_bounds (N := N) hComp
  refine Integrable.of_bound
    (((continuous_apply j).sub (continuous_apply i)).norm.pow 2).aestronglyMeasurable (B ^ 2) ?_
  filter_upwards [hAe] with X hX
  exact (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ pow_le_pow_left₀ (norm_nonneg _) (hX i j) 2

private theorem integrable_snd_pairDiff_sq_iidStateMeasure {d N : ℕ}
    {μX μV : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μV]
    (hCompV : IsCompact (Measure.support μV)) (i j : Fin N) :
    Integrable (fun Y : StateConfig d N ↦ ‖Y.2 j - Y.2 i‖ ^ 2) (iidStateMeasure N μX μV) := by
  have hMap : Integrable (fun V : PosConfig d N ↦ ‖V j - V i‖ ^ 2)
      ((iidStateMeasure N μX μV).map Prod.snd) := by
    rw [iidStateMeasure_def, (MeasureTheory.measurePreserving_snd
      (μ := Measure.pi fun _ : Fin N ↦ μX) (ν := Measure.pi fun _ : Fin N ↦ μV)).map_eq]
    exact integrable_pairDiff_sq_pi hCompV i j
  exact (integrable_map_measure (((continuous_apply j).sub
    (continuous_apply i)).norm.pow 2).aestronglyMeasurable measurable_snd.aemeasurable).mp hMap

/-- Finiteness of both exploration measures $\tilde{\rho}_r^E$ and $\tilde{\rho}_r^A$ for
`iidStateMeasure N μX μV` when $\mu_X$ and $\mu_V$ are compactly supported probability measures.
-/
theorem isFiniteMeasure_tildeRho_iidStateMeasure {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {μX μV : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μV]
    (hCompX : IsCompact (Measure.support μX)) (hCompV : IsCompact (Measure.support μV)) :
    IsFiniteMeasure (tildeRhoE R hR ((iidStateMeasure N μX μV).map Prod.fst)) ∧
      IsFiniteMeasure (tildeRhoA R hR (iidStateMeasure N μX μV)) := by
  rw [map_fst_iidStateMeasure]
  exact ⟨isFiniteMeasure_tildeRhoE R hR (integrable_pairDiff_sq_pi hCompX),
    isFiniteMeasure_tildeRhoA R hR (integrable_snd_pairDiff_sq_iidStateMeasure hCompV)⟩

private theorem iid_triple_pi {d N : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    iIndepFun ![fun X : PosConfig d N ↦ X i, fun X ↦ X j, fun X ↦ X k]
        (Measure.pi fun _ : Fin N ↦ μ) ∧
      IdentDistrib (fun X : PosConfig d N ↦ X i) (fun X ↦ X j)
        (Measure.pi fun _ : Fin N ↦ μ) (Measure.pi fun _ : Fin N ↦ μ) ∧
      IdentDistrib (fun X : PosConfig d N ↦ X i) (fun X ↦ X k)
        (Measure.pi fun _ : Fin N ↦ μ) (Measure.pi fun _ : Fin N ↦ μ) := by
  have hInj : Function.Injective ![i, j, k] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hij, Ne.symm hik, Ne.symm hjk]
  have hPre := (iIndepFun_pi (μ := fun _ : Fin N ↦ μ) (fun _ ↦ aemeasurable_id)).precomp hInj
  rw [show (fun (r : Fin 3) (X : PosConfig d N) ↦ id (X (![i, j, k] r))) =
      ![fun X : PosConfig d N ↦ X i, fun X ↦ X j, fun X ↦ X k] by
    ext r X; fin_cases r <;> rfl] at hPre
  refine ⟨hPre, ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable, ?_⟩,
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply k).aemeasurable, ?_⟩⟩
  · rw [(MeasureTheory.measurePreserving_eval _ i).map_eq,
      (MeasureTheory.measurePreserving_eval _ j).map_eq]
  · rw [(MeasureTheory.measurePreserving_eval _ i).map_eq,
      (MeasureTheory.measurePreserving_eval _ k).map_eq]

private theorem integral_pi_diff_mul_inner_nonneg {d N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hComp : IsCompact (Measure.support μ)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ u, ‖g u‖ ≤ M)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 ≤ ∫ X : PosConfig d N, g (X i - X j) * g (X i - X k) * ⟪X i - X j, X i - X k⟫
      ∂(Measure.pi fun _ : Fin N ↦ μ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨_, B, _, hB0, _, hAe⟩ := ae_pi_bounds (N := N) hComp
  obtain ⟨hInd, hIJ, hIK⟩ := iid_triple_pi μ hij hik hjk
  refine integral_iid_diff_mul_inner_nonneg hInd hIJ hIK hg
    (Integrable.of_bound ?_ (M ^ 2 * B ^ 2) ?_)
  · exact (((hg.comp ((continuous_apply i).sub (continuous_apply j)).measurable).mul
      (hg.comp ((continuous_apply i).sub (continuous_apply k)).measurable)).mul
      (continuous_inner.measurable.comp
        (((continuous_apply i).sub (continuous_apply j)).measurable.prodMk
          ((continuous_apply i).sub (continuous_apply k)).measurable))).aestronglyMeasurable
  · filter_upwards [hAe] with X hX
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h12 : |g (X i - X j)| * |g (X i - X k)| ≤ M ^ 2 := by
      simpa only [sq, Real.norm_eq_abs] using
        mul_le_mul (hM (X i - X j)) (hM (X i - X k)) (abs_nonneg _) hM0
    have h3 : |⟪X i - X j, X i - X k⟫| ≤ B ^ 2 := (abs_real_inner_le_norm _ _).trans <| by
      simpa only [sq] using mul_le_mul (hX j i) (hX k i) (norm_nonneg _) hB0
    exact mul_le_mul h12 h3 (abs_nonneg _) (sq_nonneg _)

private theorem measurable_pairDistIcc {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (p q : Fin N) :
    Measurable (fun X : PosConfig d N ↦ pairDistIcc R hR X p q) := by
  simp only [pairDistIcc_def]
  exact (continuous_projIcc.comp ((continuous_apply q).sub (continuous_apply p)).norm).measurable

private theorem inner_pairForce_rev {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φ : Set.Icc (0 : ℝ) R → ℝ) (X : PosConfig d N)
    (u j k : EuclideanSpace ℝ (Fin d)) (i p q : Fin N) :
    ⟪φ (pairDistIcc R hR X i p) • (j - u), φ (pairDistIcc R hR X i q) • (k - u)⟫ =
      (φ (Set.projIcc 0 R hR ‖X i - X p‖) * φ (Set.projIcc 0 R hR ‖X i - X q‖)) *
        ⟪u - j, u - k⟫ := by
  rw [real_inner_smul_left, real_inner_smul_right, pairDistIcc_apply, pairDistIcc_apply,
    norm_sub_rev (X p) (X i), norm_sub_rev (X q) (X i), show ⟪j - u, k - u⟫ = ⟪u - j, u - k⟫ by
      rw [← neg_sub u j, ← neg_sub u k, inner_neg_left, inner_neg_right, neg_neg]]; ring

/-- Quantitative coercivity lower bound for any compactly supported i.i.d. product state measure
and any bounded measurable radial kernels $\varphi^E, \varphi^A : [0, R] \to \mathbb{R}$:
$\|\mathbf{f}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{Y}})}^2 \ge
\frac{N - 1}{N^2}\|\varphi^E\|_{L^2(\tilde{\rho}_r^E)}^2 +
\frac{N - 1}{N^2}\|\varphi^A\|_{L^2(\tilde{\rho}_r^A)}^2$. -/
theorem stateL2NormSq_iidStateMeasure_ge {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {μX μV : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μV]
    (hCompX : IsCompact (Measure.support μX)) (hCompV : IsCompact (Measure.support μV))
    {φE φA : Set.Icc (0 : ℝ) R → ℝ} (hφE : Measurable φE) (hφA : Measurable φA)
    {ME MA : ℝ} (hME : ∀ r, ‖φE r‖ ≤ ME) (hMA : ∀ r, ‖φA r‖ ≤ MA) :
    (((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        (∫ r, (φE r) ^ 2 ∂tildeRhoE R hR ((iidStateMeasure N μX μV).map Prod.fst)) +
      (((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR (iidStateMeasure N μX μV)) ≤
      stateL2NormSq (iidStateMeasure N μX μV) (interactionForceIcc R hR φE φA) := by
  set ρX := Measure.pi fun _ : Fin N ↦ μX
  set ρV := Measure.pi fun _ : Fin N ↦ μV
  set ρY := iidStateMeasure N μX μV
  have hρY : ρY = ρX.prod ρV := iidStateMeasure_def N μX μV
  have : IsProbabilityMeasure ρY := isProbabilityMeasure_iidStateMeasure N μX μV
  by_cases hN : N < 2
  · have hSub : N - 1 = 0 := by omega
    simp only [hSub, Nat.cast_zero, zero_div, zero_mul, add_zero, stateL2NormSq_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (integral_nonneg fun Y ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖interactionForceIcc R hR φE φA Y i‖)
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hME0 : 0 ≤ ME := (norm_nonneg _).trans (hME ⟨0, Set.left_mem_Icc.mpr hR⟩)
    have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA ⟨0, Set.left_mem_Icc.mpr hR⟩)
    obtain ⟨_, BX, _, hBX0, _, hAeX⟩ := ae_pi_bounds (N := N) hCompX
    obtain ⟨rV, BV, _, _, hAeV1, hAeV⟩ := ae_pi_bounds (N := N) hCompV
    have hMpFst :=
      (MeasureTheory.measurePreserving_fst (μ := ρX) (ν := ρV)).quasiMeasurePreserving
    have hMpSnd :=
      (MeasureTheory.measurePreserving_snd (μ := ρX) (ν := ρV)).quasiMeasurePreserving
    let eTerm (Y : StateConfig d N) (i j : Fin N) :=
      φE (pairDistIcc R hR Y.1 i j) • (Y.1 j - Y.1 i)
    let aTerm (Y : StateConfig d N) (i j : Fin N) :=
      φA (pairDistIcc R hR Y.1 i j) • (Y.2 j - Y.2 i)
    have hMeasE (i j) : Measurable (fun Y ↦ eTerm Y i j) :=
      (hφE.comp ((measurable_pairDistIcc R hR i j).comp measurable_fst)).smul
        (((continuous_apply j).comp continuous_fst).sub
          ((continuous_apply i).comp continuous_fst)).measurable
    have hMeasA (i j) : Measurable (fun Y ↦ aTerm Y i j) :=
      (hφA.comp ((measurable_pairDistIcc R hR i j).comp measurable_fst)).smul
        (((continuous_apply j).comp continuous_snd).sub
          ((continuous_apply i).comp continuous_snd)).measurable
    have hBddE (i j) : ∀ᵐ Y ∂ρY, ‖eTerm Y i j‖ ≤ ME * BX := by
      filter_upwards [hρY ▸ hMpFst.ae hAeX] with Y hY
      rw [norm_smul]; exact mul_le_mul (hME _) (hY i j) (norm_nonneg _) hME0
    have hBddA (i j) : ∀ᵐ Y ∂ρY, ‖aTerm Y i j‖ ≤ MA * BV := by
      filter_upwards [hρY ▸ hMpSnd.ae hAeV] with Y hY
      rw [norm_smul]; exact mul_le_mul (hMA _) (hY i j) (norm_nonneg _) hMA0
    have hIntInner {u v : StateConfig d N → EuclideanSpace ℝ (Fin d)} {Bu Bv : ℝ}
        (hu : Measurable u) (hv : Measurable v) (hBu : 0 ≤ Bu)
        (hAeU : ∀ᵐ Y ∂ρY, ‖u Y‖ ≤ Bu) (hAeV : ∀ᵐ Y ∂ρY, ‖v Y‖ ≤ Bv) :
        Integrable (fun Y ↦ ⟪u Y, v Y⟫) ρY := by
      refine Integrable.of_bound
        (continuous_inner.measurable.comp (hu.prodMk hv)).aestronglyMeasurable (Bu * Bv) ?_
      filter_upwards [hAeU, hAeV] with Y hYU hYV
      exact Real.norm_eq_abs _ ▸ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hYU hYV (norm_nonneg _) hBu)
    have hIEE (i j k) :=
      hIntInner (hMeasE i j) (hMeasE i k) (by positivity) (hBddE i j) (hBddE i k)
    have hIAA (i j k) :=
      hIntInner (hMeasA i j) (hMeasA i k) (by positivity) (hBddA i j) (hBddA i k)
    have hIEA (i j k) :=
      hIntInner (hMeasE i j) (hMeasA i k) (by positivity) (hBddE i j) (hBddA i k)
    have hIAE (i j k) :=
      hIntInner (hMeasA i j) (hMeasE i k) (by positivity) (hBddA i j) (hBddE i k)
    have hIntBlock (i j k) : Integrable (fun Y ↦
        (⟪eTerm Y i j, eTerm Y i k⟫ + ⟪aTerm Y i j, aTerm Y i k⟫) +
          (⟪eTerm Y i j, aTerm Y i k⟫ + ⟪aTerm Y i j, eTerm Y i k⟫)) ρY :=
      ((hIEE i j k).add (hIAA i j k)).add ((hIEA i j k).add (hIAE i j k))
    have hCrossZero (i j k : Fin N) : (∫ Y, ⟪eTerm Y i j, aTerm Y i k⟫ ∂ρY) = 0 := by
      let fX : PosConfig d N → EuclideanSpace ℝ (Fin d) := fun X ↦
        (φE (pairDistIcc R hR X i j) * φA (pairDistIcc R hR X i k)) • (X j - X i)
      have hIntC (idx : Fin N) : Integrable (fun V : PosConfig d N ↦ V idx) ρV :=
        Integrable.of_bound (continuous_apply idx).aestronglyMeasurable rV
          (by filter_upwards [hAeV1] with V hV using hV idx)
      have hEval (idx : Fin N) : (∫ V : PosConfig d N, V idx ∂ρV) = ∫ v, v ∂μV :=
        integral_comp_eval (μ := fun _ : Fin N ↦ μV) (i := idx) aestronglyMeasurable_id
      have hMeanZero : ∫ V : PosConfig d N, (V k - V i) ∂ρV = 0 := by
        rw [integral_sub (hIntC k) (hIntC i), hEval k, hEval i, sub_self]
      have hfXm : Measurable fX :=
        ((hφE.comp (measurable_pairDistIcc R hR i j)).mul
          (hφA.comp (measurable_pairDistIcc R hR i k))).smul
          ((continuous_apply j).sub (continuous_apply i)).measurable
      have hIntProd : Integrable (fun Y : StateConfig d N ↦ ⟪fX Y.1, Y.2 k - Y.2 i⟫) ρY := by
        refine Integrable.of_bound (continuous_inner.measurable.comp
          ((hfXm.comp measurable_fst).prodMk (((continuous_apply k).comp continuous_snd).sub
            ((continuous_apply i).comp continuous_snd)).measurable)).aestronglyMeasurable
          (ME * MA * BX * (2 * rV)) ?_
        filter_upwards [hρY ▸ hMpFst.ae hAeX, hρY ▸ hMpSnd.ae hAeV1] with Y hYX hYV
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_
          ((norm_sub_le _ _).trans (by linarith [hYV k, hYV i])) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hME0 hMA0) hBX0))
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul (Real.norm_eq_abs _ ▸ hME _) (Real.norm_eq_abs _ ▸ hMA _)
          (abs_nonneg _) hME0) (hYX i j) (norm_nonneg _) (mul_nonneg hME0 hMA0)
      have hEq (Y : StateConfig d N) : ⟪eTerm Y i j, aTerm Y i k⟫ = ⟪fX Y.1, Y.2 k - Y.2 i⟫ := by
        simp only [eTerm, aTerm, fX, real_inner_smul_left, real_inner_smul_right]; ring
      simp_rw [hEq] at hIntProd ⊢; rw [hρY] at hIntProd ⊢; rw [integral_prod _ hIntProd]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun X ↦ ?_); dsimp only
      have hComm := (innerSL ℝ (fX X)).integral_comp_comm (φ := fun V : PosConfig d N ↦ V k - V i)
        ((hIntC k).sub (hIntC i))
      change (∫ y, (innerSL ℝ (fX X)) (y k - y i) ∂ρV) = 0
      rw [hComm, hMeanZero, map_zero]
    have hAgentExpand (Y) (i : Fin N) : ‖interactionForceIcc R hR φE φA Y i‖ ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          ((⟪eTerm Y i j, eTerm Y i k⟫ + ⟪aTerm Y i j, aTerm Y i k⟫) +
            (⟪eTerm Y i j, aTerm Y i k⟫ + ⟪aTerm Y i j, eTerm Y i k⟫)) := by
      rw [interactionForceIcc_apply_erase_self, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      congr 1; rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪eTerm Y i j + aTerm Y i j, eTerm Y i k + aTerm Y i k⟫ = _
      rw [inner_add_left, inner_add_right, inner_add_right]; ring
    let wE (i j : Fin N) := ∫ Y, (φE (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.1 j - Y.1 i‖ ^ 2 ∂ρY
    let wA (i j : Fin N) := ∫ Y, (φA (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.2 j - Y.2 i‖ ^ 2 ∂ρY
    have hAgentGe (i : Fin N) : ((N : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.univ.erase i, (wE i j + wA i j) ≤
          ∫ Y, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2 ∂ρY := by
      simp_rw [fun Y ↦ hAgentExpand Y i]; rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [integral_finsetSum (Finset.univ.erase i) fun j _ ↦
        integrable_finsetSum (Finset.univ.erase i) fun k _ ↦ hIntBlock i j k]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [integral_finsetSum (Finset.univ.erase i) fun k _ ↦ hIntBlock i j k]
      have hDropCross : (∑ k ∈ Finset.univ.erase i,
          ∫ Y, (⟪eTerm Y i j, eTerm Y i k⟫ + ⟪aTerm Y i j, aTerm Y i k⟫) +
            (⟪eTerm Y i j, aTerm Y i k⟫ + ⟪aTerm Y i j, eTerm Y i k⟫) ∂ρY) =
          ∑ k ∈ Finset.univ.erase i,
            ((∫ Y, ⟪eTerm Y i j, eTerm Y i k⟫ ∂ρY) + (∫ Y, ⟪aTerm Y i j, aTerm Y i k⟫ ∂ρY)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          have h5 : (∫ Y, ⟪aTerm Y i j, eTerm Y i k⟫ ∂ρY) = 0 := by
            rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)]
            exact hCrossZero i k j
          have hAdd1 : (∫ Y, (⟪eTerm Y i j, eTerm Y i k⟫ + ⟪aTerm Y i j, aTerm Y i k⟫) +
              (⟪eTerm Y i j, aTerm Y i k⟫ + ⟪aTerm Y i j, eTerm Y i k⟫) ∂ρY) =
              (∫ Y, ⟪eTerm Y i j, eTerm Y i k⟫ + ⟪aTerm Y i j, aTerm Y i k⟫ ∂ρY) +
              ∫ Y, ⟪eTerm Y i j, aTerm Y i k⟫ + ⟪aTerm Y i j, eTerm Y i k⟫ ∂ρY :=
            integral_add ((hIEE i j k).add (hIAA i j k)) ((hIEA i j k).add (hIAE i j k))
          rw [hAdd1, integral_add (hIEE i j k) (hIAA i j k),
            integral_add (hIEA i j k) (hIAE i j k), hCrossZero i j k, h5, add_zero, add_zero]
      rw [hDropCross, ← Finset.add_sum_erase _ _ hj]
      have hDiagE : (∫ Y, ⟪eTerm Y i j, eTerm Y i j⟫ ∂ρY) = wE i j := integral_congr_ae <|
        Filter.Eventually.of_forall fun Y ↦ by
          simp only [eTerm, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs]
      have hDiagA : (∫ Y, ⟪aTerm Y i j, aTerm Y i j⟫ ∂ρY) = wA i j := integral_congr_ae <|
        Filter.Eventually.of_forall fun Y ↦ by
          simp only [aTerm, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs]
      have hOffNonneg : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j,
          ((∫ Y, ⟪eTerm Y i j, eTerm Y i k⟫ ∂ρY) + (∫ Y, ⟪aTerm Y i j, aTerm Y i k⟫ ∂ρY)) := by
        refine Finset.sum_nonneg fun k hk ↦ ?_
        have hij := (Finset.mem_erase.mp hj).1.symm
        have hik := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hjk := (Finset.mem_erase.mp hk).1.symm
        refine add_nonneg ?_ ?_
        · simp_rw [eTerm, fun Y : StateConfig d N ↦
            inner_pairForce_rev R hR φE Y.1 (Y.1 i) (Y.1 j) (Y.1 k) i j k, hρY]
          rw [integral_fun_fst (μ := ρX) (ν := ρV)
            (fun X : PosConfig d N ↦ φE (Set.projIcc 0 R hR ‖X i - X j‖) *
              φE (Set.projIcc 0 R hR ‖X i - X k‖) * ⟪X i - X j, X i - X k⟫),
            probReal_univ, one_smul]
          exact integral_pi_diff_mul_inner_nonneg hCompX
            (hφE.comp (continuous_projIcc.comp continuous_norm).measurable)
            (fun _ ↦ hME _) hij hik hjk
        · let gA : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ φA (Set.projIcc 0 R hR ‖u‖)
          have hgA : Measurable gA :=
            hφA.comp (continuous_projIcc.comp continuous_norm).measurable
          simp_rw [aTerm, fun Y : StateConfig d N ↦
            inner_pairForce_rev R hR φA Y.1 (Y.2 i) (Y.2 j) (Y.2 k) i j k, hρY]
          rw [integral_prod_mul (μ := ρX) (ν := ρV)
            (fun X : PosConfig d N ↦ gA (X i - X j) * gA (X i - X k))
            (fun V : PosConfig d N ↦ ⟪V i - V j, V i - V k⟫)]
          refine mul_nonneg ?_ ?_
          · obtain ⟨hIndX, hIJX, hIKX⟩ := iid_triple_pi μX hij hik hjk
            refine integral_iid_diff_mul_nonneg hIndX hIJX hIKX hgA (Integrable.of_bound
              ((hgA.comp ((continuous_apply i).sub (continuous_apply j)).measurable).mul
                (hgA.comp ((continuous_apply i).sub (continuous_apply k)).measurable)
              ).aestronglyMeasurable (MA ^ 2) (Filter.Eventually.of_forall fun X ↦ by
                rw [Real.norm_eq_abs, abs_mul, sq]
                exact mul_le_mul (Real.norm_eq_abs _ ▸ hMA _) (Real.norm_eq_abs _ ▸ hMA _)
                  (abs_nonneg _) hMA0))
          · simpa only [one_mul] using integral_pi_diff_mul_inner_nonneg hCompV
              (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
              (M := 1) (fun _ ↦ by norm_num) hij hik hjk
      linarith
    have hAgentInt (i : Fin N) : Integrable (fun Y ↦ ‖interactionForceIcc R hR φE φA Y i‖ ^ 2)
        ρY := by
      simp_rw [fun Y ↦ hAgentExpand Y i]
      exact Integrable.const_mul (integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ hIntBlock i j k) _
    set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2)
    have hSumOffDiag (g : Fin N → Fin N → ℝ) :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j) = ∑ p ∈ S, g p.1 p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
    have hE_eq := integral_tildeRhoE R hR (integrable_pairDiff_sq_pi (N := N) hCompX)
      (hφE.pow_const 2) (C := ME ^ 2) fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hME r) 2
    have hA_eq := integral_tildeRhoA R hR
      (integrable_snd_pairDiff_sq_iidStateMeasure (N := N) (μX := μX) hCompV)
      (hφA.pow_const 2) (C := MA ^ 2) fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hMA r) 2
    have hSumE : (∑ p ∈ S, wE p.1 p.2) =
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * ∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) := by
      rw [map_fst_iidStateMeasure, hE_eq, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN0 hN1),
        one_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hFst := integral_fun_fst (μ := ρX) (ν := ρV)
        (fun X : PosConfig d N ↦ (φE (pairDistIcc R hR X p.1 p.2)) ^ 2 * ‖X p.2 - X p.1‖ ^ 2)
      rw [probReal_univ, one_smul] at hFst; exact hFst
    have hSumA : (∑ p ∈ S, wA p.1 p.2) =
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * ∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY := by
      rw [hA_eq, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN0 hN1), one_mul]
    rw [stateL2NormSq_apply, integral_finsetSum Finset.univ fun i _ ↦ hAgentInt i]
    have hSumLe : ((N : ℝ)⁻¹) ^ 2 * ((∑ p ∈ S, wE p.1 p.2) + (∑ p ∈ S, wA p.1 p.2)) ≤
        ∑ i : Fin N, ∫ Y, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2 ∂ρY := by
      rw [← Finset.sum_add_distrib, ← hSumOffDiag (fun i j ↦ wE i j + wA i j), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hAgentGe i
    rw [hSumE, hSumA] at hSumLe
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hSumLe (by positivity))
    field_simp [hN0]

/-- Continuous-kernel specialization of `stateL2NormSq_iidStateMeasure_ge` on the compact interval
$[0, R]$. -/
theorem stateL2NormSq_iidStateMeasure_ge_of_continuous {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {μX μV : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μV]
    (hCompX : IsCompact (Measure.support μX)) (hCompV : IsCompact (Measure.support μV))
    {φE φA : Set.Icc (0 : ℝ) R → ℝ} (hφE : Continuous φE) (hφA : Continuous φA) :
    (((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        (∫ r, (φE r) ^ 2 ∂tildeRhoE R hR ((iidStateMeasure N μX μV).map Prod.fst)) +
      (((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR (iidStateMeasure N μX μV)) ≤
      stateL2NormSq (iidStateMeasure N μX μV) (interactionForceIcc R hR φE φA) := by
  obtain ⟨ME, hME⟩ := isCompact_univ.exists_bound_of_continuousOn hφE.continuousOn
  obtain ⟨MA, hMA⟩ := isCompact_univ.exists_bound_of_continuousOn hφA.continuousOn
  exact stateL2NormSq_iidStateMeasure_ge R hR hCompX hCompV hφE.measurable hφA.measurable
    (fun r ↦ hME r trivial) (fun r ↦ hMA r trivial)

/-- Explicit RKHS coercivity bound with constant $\frac{N - 1}{N^2}$ for any Mercer-kernel RKHS
pair $(\mathcal{H}_{K^E}, \mathcal{H}_{K^A})$ under `iidStateMeasure N μX μV`. -/
theorem stateL2NormSq_iidStateMeasure_rkhs_ge {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {HE HA : Type*} [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
    [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
    [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    {μX μV : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μV]
    (hCompX : IsCompact (Measure.support μX)) (hCompV : IsCompact (Measure.support μV))
    (φE : HE) (φA : HA) :
    (((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        (∫ r, (φE r) ^ 2 ∂tildeRhoE R hR ((iidStateMeasure N μX μV).map Prod.fst)) +
      (((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR (iidStateMeasure N μX μV)) ≤
      stateL2NormSq (iidStateMeasure N μX μV) (interactionForceIcc R hR φE φA) := by
  obtain ⟨hContE, hContA⟩ := continuous_of_mercerKernelAssump hMercer
  exact stateL2NormSq_iidStateMeasure_ge_of_continuous R hR hCompX hCompV (hContE φE) (hContA φA)

/-- For $N \ge 2$ agents and compactly supported single-agent probability measures $\mu_X, \mu_V$,
`iidStateMeasure N μX μV` satisfies `SatisfiesCoercivity` with constants
$c_{\mathcal{H}_{K^E}} = c_{\mathcal{H}_{K^A}} = \frac{N - 1}{N^2} > 0$. -/
theorem satisfiesCoercivity_iidStateMeasure {d N : ℕ} (hN : 2 ≤ N) (R : ℝ) (hR : 0 ≤ R)
    {HE HA : Type*} [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
    [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
    [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    {μX μV : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μV]
    (hCompX : IsCompact (Measure.support μX)) (hCompV : IsCompact (Measure.support μV)) :
    SatisfiesCoercivity R hR HE HA (iidStateMeasure N μX μV) := by
  rw [satisfiesCoercivity_iff]
  obtain ⟨hFinE, hFinA⟩ := isFiniteMeasure_tildeRho_iidStateMeasure (N := N) R hR hCompX hCompV
  have : IsFiniteMeasure (tildeRhoE R hR ((iidStateMeasure N μX μV).map Prod.fst)) := hFinE
  have : IsFiniteMeasure (tildeRhoA R hR (iidStateMeasure N μX μV)) := hFinA
  obtain ⟨hContE, hContA⟩ := continuous_of_mercerKernelAssump hMercer
  have hc : 0 < ((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2 :=
    div_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))
  refine ⟨hN, hFinE, hFinA, _, hc, _, hc, fun φE φA ↦ ?_⟩
  obtain ⟨ME, hME⟩ := isCompact_univ.exists_bound_of_continuousOn (hContE φE).continuousOn
  obtain ⟨MA, hMA⟩ := isCompact_univ.exists_bound_of_continuousOn (hContA φA).continuousOn
  have hMemLpE : MemLp (⇑φE) 2 (tildeRhoE R hR ((iidStateMeasure N μX μV).map Prod.fst)) :=
    MemLp.of_bound (hContE φE).aestronglyMeasurable ME
      (Filter.Eventually.of_forall fun r ↦ hME r trivial)
  have hMemLpA : MemLp (⇑φA) 2 (tildeRhoA R hR (iidStateMeasure N μX μV)) :=
    MemLp.of_bound (hContA φA).aestronglyMeasurable MA
      (Filter.Eventually.of_forall fun r ↦ hMA r trivial)
  obtain ⟨BE, hBE⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hContE φE).pow 2).continuousOn
  obtain ⟨BA, hBA⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hContA φA).pow 2).continuousOn
  exact ⟨Integrable.of_bound ((hContE φE).pow 2).aestronglyMeasurable BE
      (Filter.Eventually.of_forall fun r ↦ hBE r trivial),
    Integrable.of_bound ((hContA φA).pow 2).aestronglyMeasurable BA
      (Filter.Eventually.of_forall fun r ↦ hBA r trivial),
    integrable_sum_norm_sq_interactionForceIcc R hR (iidStateMeasure N μX μV)
      (hContE φE).measurable (hContA φA).measurable hMemLpE hMemLpA,
    stateL2NormSq_iidStateMeasure_rkhs_ge R hR hMercer hCompX hCompV φE φA⟩

/-- Almost-everywhere pairwise distance bound `PairDistBounded R Y.1` under
`iidStateMeasure N μX μV` whenever the diameter of `Measure.support μX` is at most $R$. -/
theorem ae_pairDistBounded_iidStateMeasure {d N : ℕ} {R : ℝ}
    {μX μV : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μV]
    (hDiam : ∀ x ∈ Measure.support μX, ∀ y ∈ Measure.support μX, ‖y - x‖ ≤ R) :
    ∀ᵐ Y ∂iidStateMeasure N μX μV, PairDistBounded R Y.1 := by
  rw [iidStateMeasure_def]
  have hSupp : ∀ᵐ X ∂Measure.pi (fun _ : Fin N ↦ μX), ∀ i : Fin N, X i ∈ Measure.support μX :=
    Filter.eventually_all.mpr fun i ↦
      (MeasureTheory.measurePreserving_eval _ i).quasiMeasurePreserving.ae Measure.support_mem_ae
  have hAeX := (MeasureTheory.measurePreserving_fst (μ := Measure.pi fun _ : Fin N ↦ μX)
    (ν := Measure.pi fun _ : Fin N ↦ μV)).quasiMeasurePreserving.ae hSupp
  filter_upwards [hAeX] with Y hY
  exact pairDistBounded_iff.mpr fun i j ↦ hDiam (Y.1 i) (hY i) (Y.1 j) (hY j)

/-- Coercivity lower bound for the unclamped `interactionForce` whenever all pairwise distances on
`Measure.support μX` are bounded above by $R$. -/
theorem stateL2NormSq_interactionForce_iidStateMeasure_ge {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {μX μV : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μV]
    (hCompX : IsCompact (Measure.support μX)) (hCompV : IsCompact (Measure.support μV))
    (hDiam : ∀ x ∈ Measure.support μX, ∀ y ∈ Measure.support μX, ‖y - x‖ ≤ R)
    {φE φA : ℝ → ℝ} (hφE : Measurable φE) (hφA : Measurable φA)
    {ME MA : ℝ} (hME : ∀ r : Set.Icc (0 : ℝ) R, ‖φE r.1‖ ≤ ME)
    (hMA : ∀ r : Set.Icc (0 : ℝ) R, ‖φA r.1‖ ≤ MA) :
    (((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        (∫ r, (φE r.1) ^ 2 ∂tildeRhoE R hR ((iidStateMeasure N μX μV).map Prod.fst)) +
      (((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        (∫ r, (φA r.1) ^ 2 ∂tildeRhoA R hR (iidStateMeasure N μX μV)) ≤
      stateL2NormSq (iidStateMeasure N μX μV) (interactionForce φE φA) := by
  refine (stateL2NormSq_iidStateMeasure_ge (N := N) R hR hCompX hCompV
    (hφE.comp measurable_subtype_coe) (hφA.comp measurable_subtype_coe) hME hMA).trans
    (le_of_eq ?_)
  simp only [stateL2NormSq_apply]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_pairDistBounded_iidStateMeasure (N := N) (μV := μV) hDiam] with Y hY
  change (∑ i : Fin N, ‖interactionForceIcc R hR (fun r ↦ φE r.1) (fun r ↦ φA r.1) Y i‖ ^ 2) =
    ∑ i : Fin N, ‖interactionForce φE φA Y i‖ ^ 2
  rw [interactionForceIcc_comp_val_of_bounded hR φE φA hY]

/-! ### Section 3: Uniform-cube non-degeneracy and joint well-posedness witness -/

/-- Uniform probability measure on the cube $[0, L_{\mathrm{cube}}]^d \subset \mathbb{R}^d$,
constructed as the pushforward of the $d$-fold product of `TauCeti.Probability.uniformMeasure` on
$[0, L_{\mathrm{cube}}]$ into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uniformCubeMeasure (d : ℕ) (Lcube : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 Lcube).map (WithLp.toLp 2)

/-- Definitional formula for `uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (d : ℕ) (Lcube : ℝ) :
    uniformCubeMeasure d Lcube =
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 Lcube).map
        (WithLp.toLp 2) := by rfl

/-- For $L_{\mathrm{cube}} > 0$, `uniformCubeMeasure d Lcube` is a probability measure on
$\mathbb{R}^d$. -/
theorem isProbabilityMeasure_uniformCubeMeasure (d : ℕ) {Lcube : ℝ} (hL : 0 < Lcube) :
    IsProbabilityMeasure (uniformCubeMeasure d Lcube) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Lcube) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hL
  rw [uniformCubeMeasure_def, Measure.isProbabilityMeasure_map_iff
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).aemeasurable]
  infer_instance

/-- The topological support of `uniformCubeMeasure d Lcube` is contained in the closed cube
$[0, L_{\mathrm{cube}}]^d$ for $L_{\mathrm{cube}} > 0$. -/
theorem support_uniformCubeMeasure_subset (d : ℕ) {Lcube : ℝ} (hL : 0 < Lcube) :
    Measure.support (uniformCubeMeasure d Lcube) ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ a : Fin d, x a ∈ Set.Icc 0 Lcube} := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Lcube) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hL
  set cube : Set (EuclideanSpace ℝ (Fin d)) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ a : Fin d, x a ∈ Set.Icc 0 Lcube}
  have hClosed : IsClosed cube := by
    rw [show cube = ⋂ a : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x a) ⁻¹' Set.Icc 0 Lcube by
      ext x; simp [cube]]
    exact isClosed_iInter fun a ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ a)
  refine Measure.support_subset_of_isClosed hClosed ?_
  rw [uniformCubeMeasure_def]
  change (Measure.map (WithLp.toLp 2)
    (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 Lcube)) cubeᶜ = 0
  rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hClosed.measurableSet.compl,
    show (WithLp.toLp 2) ⁻¹' cubeᶜ = {u : Fin d → ℝ | ¬ (WithLp.toLp 2 u ∈ cube)} from rfl,
    ← ae_iff]
  refine Filter.eventually_all.mpr fun a ↦ ?_
  filter_upwards [(MeasureTheory.measurePreserving_eval _ a).quasiMeasurePreserving.ae
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u hu
  exact Set.Ioc_subset_Icc_self hu

/-- Compactness of `Measure.support (uniformCubeMeasure d Lcube)` for $L_{\mathrm{cube}} > 0$. -/
theorem isCompact_support_uniformCubeMeasure (d : ℕ) {Lcube : ℝ} (hL : 0 < Lcube) :
    IsCompact (Measure.support (uniformCubeMeasure d Lcube)) := by
  set cube : Set (EuclideanSpace ℝ (Fin d)) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ a : Fin d, x a ∈ Set.Icc 0 Lcube}
  have hCubeEq : cube = (WithLp.toLp 2) '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc 0 Lcube) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun a _ ↦ hx a, rfl⟩, fun ⟨u, hu, hux⟩ a ↦ hux ▸ hu a trivial⟩
  have hCompCube : IsCompact cube := hCubeEq ▸
    (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  exact IsCompact.of_isClosed_subset hCompCube Measure.isClosed_support
    (support_uniformCubeMeasure_subset d hL)

/-- When $0 < L_{\mathrm{cube}} \le R / \sqrt{d}$, all pairwise distances under
`iidStateMeasure N (uniformCubeMeasure d Lcube) μV` lie in $[0, R]$ almost everywhere. -/
theorem ae_pairDistBounded_uniformCubeMeasure {d N : ℕ} {R Lcube : ℝ}
    (hL : 0 < Lcube) (hLR : Real.sqrt (d : ℝ) * Lcube ≤ R)
    (μV : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μV] :
    ∀ᵐ Y ∂iidStateMeasure N (uniformCubeMeasure d Lcube) μV, PairDistBounded R Y.1 := by
  have : IsProbabilityMeasure (uniformCubeMeasure d Lcube) :=
    isProbabilityMeasure_uniformCubeMeasure d hL
  refine ae_pairDistBounded_iidStateMeasure fun x hx y hy ↦ ?_
  have hxC := support_uniformCubeMeasure_subset d hL hx
  have hyC := support_uniformCubeMeasure_subset d hL hy
  have hNormSq : ‖y - x‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * Lcube) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ a : Fin d, ‖(y - x) a‖ ^ 2 ≤ ∑ _ : Fin d, Lcube ^ 2 := Finset.sum_le_sum fun a _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← sq_abs (y a - x a)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [(hxC a).2, (hyC a).1], by linarith [(hxC a).1, (hyC a).2]⟩) 2
      _ = (d : ℝ) * Lcube ^ 2 := by simp
      _ = (Real.sqrt (d : ℝ) * Lcube) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hL.le)).mp hNormSq).trans hLR

private theorem pos_pi_uniformCube_of_isOpen {d N : ℕ} {Lcube : ℝ} (hL : 0 < Lcube)
    {W : Set (PosConfig d N)} (hW : IsOpen W) {X₀ : PosConfig d N} (hX₀W : X₀ ∈ W)
    (hX₀Int : ∀ (i : Fin N) (a : Fin d), X₀ i a ∈ Set.Ioo 0 Lcube) :
    0 < (Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d Lcube) W := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Lcube) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hL
  have : IsProbabilityMeasure (uniformCubeMeasure d Lcube) :=
    isProbabilityMeasure_uniformCubeMeasure d hL
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hW X₀ hX₀W
  refine lt_of_lt_of_le ?_ (measure_mono
    (show Set.univ.pi (fun i : Fin N ↦ Metric.ball (X₀ i) (ε / 2)) ⊆ W from fun X hX ↦
      hBall ((Metric.mem_ball.trans (dist_pi_lt_iff hε)).mpr fun i ↦
        (Metric.mem_ball.mp (hX i trivial)).trans (half_lt_self hε))))
  rw [Measure.pi_pi]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  let δ : Fin d → ℝ := fun a ↦
    min ((ε / 2) / (2 * ((d : ℝ) + 1))) (min (X₀ i a / 2) ((Lcube - X₀ i a) / 2))
  let box : Set (Fin d → ℝ) :=
    Set.univ.pi fun a : Fin d ↦ Set.Ioo (X₀ i a - δ a) (X₀ i a + δ a)
  have hBoxSub : box ⊆ (WithLp.toLp 2) ⁻¹' Metric.ball (X₀ i) (ε / 2) := fun u hu ↦ by
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    refine (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp ?_; rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ a : Fin d, ‖(WithLp.toLp 2 u - X₀ i) a‖ ^ 2
        ≤ ∑ _ : Fin d, ((ε / 2) / (2 * ((d : ℝ) + 1))) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
          have h1 : δ a ≤ (ε / 2) / (2 * ((d : ℝ) + 1)) := min_le_left _ _
          change ‖u a - X₀ i a‖ ^ 2 ≤ _
          rw [Real.norm_eq_abs, sq_abs, ← sq_abs (u a - X₀ i a)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [(hu a trivial).1], by linarith [(hu a trivial).2]⟩) 2
      _ = (d : ℝ) * ((ε / 2) / (2 * ((d : ℝ) + 1))) ^ 2 := by simp
      _ ≤ ((d : ℝ) + 1) ^ 2 * ((ε / 2) / (2 * ((d : ℝ) + 1))) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_nonneg _)
      _ = ((ε / 2) / 2) ^ 2 := by field_simp [hd1]
      _ < (ε / 2) ^ 2 := by nlinarith [sq_pos_of_pos (half_pos hε)]
  rw [uniformCubeMeasure_def, Measure.map_apply
    (PiLp.continuous_toLp 2 _).measurable Metric.isOpen_ball.measurableSet]
  refine ne_of_gt <| lt_of_lt_of_le ?_ (measure_mono hBoxSub); rw [Measure.pi_pi]
  refine (Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_).bot_lt
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hδPos : 0 < δ a := lt_min (div_pos (half_pos hε) (by positivity))
    (lt_min (half_pos (hX₀Int i a).1) (half_pos (sub_pos.mpr (hX₀Int i a).2)))
  have hSubIoc : Set.Ioo (X₀ i a - δ a) (X₀ i a + δ a) ⊆ Set.Ioc 0 Lcube := fun t ht ↦ by
    have h1 : δ a ≤ X₀ i a / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ a ≤ (Lcube - X₀ i a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1, (hX₀Int i a).1], by linarith [ht.2, (hX₀Int i a).2]⟩
  rw [Set.inter_eq_self_of_subset_left hSubIoc, Real.volume_Ioo]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'

private theorem lintegral_indicator_mul_pos {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {W : Set α} (hW : MeasurableSet W) (hνW : 0 < ν W) {R : ℝ} {Q : Set (Set.Icc (0 : ℝ) R)}
    {distFun : α → Set.Icc (0 : ℝ) R} {w : α → ℝ} {c0 : ℝ} (hc0 : 0 < c0)
    (hMem : ∀ x ∈ W, distFun x ∈ Q ∧ c0 ≤ w x) :
    0 < ∫⁻ x, Q.indicator 1 (distFun x) * ENNReal.ofReal (w x) ∂ν := by
  refine lt_of_lt_of_le (b := ∫⁻ x, W.indicator (fun _ ↦ ENNReal.ofReal c0) x ∂ν) ?_
    (lintegral_mono fun x ↦ ?_)
  · rw [lintegral_indicator hW, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc0).ne' hνW.ne'
  · by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hMem x hx).1, Pi.one_apply, one_mul]
      exact ENNReal.ofReal_le_ofReal (hMem x hx).2
    · simp [Set.indicator_of_notMem hx]

/-- Open-positivity non-degeneracy of $\tilde{\rho}_r = \tilde{\rho}_r^E \times \tilde{\rho}_r^A$
on $[0, R] \times [0, R]$ when agent positions and velocities follow `uniformCubeMeasure d Lcube`
on a cube of side length $L_{\mathrm{cube}} \ge R / \sqrt{d}$ (`ms.tex:1025`).
-/
theorem isNonDegeneratePairMeasure_uniformCube {d N : ℕ} [NeZero d]
    (hN : 2 ≤ N) {R : ℝ} (hR : 0 ≤ R) (hRpos : 0 < R)
    {Lcube : ℝ} (hLcube : R / Real.sqrt (d : ℝ) ≤ Lcube) :
    IsNonDegeneratePairMeasure R hR
      (iidStateMeasure N (uniformCubeMeasure d Lcube) (uniformCubeMeasure d Lcube)) := by
  have hdPos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hSqrtPos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdPos
  have hLpos : 0 < Lcube := (div_pos hRpos hSqrtPos).trans_le hLcube
  set μ := uniformCubeMeasure d Lcube
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformCubeMeasure d hLpos
  let ρX : Measure (PosConfig d N) := Measure.pi fun _ : Fin N ↦ μ
  let ρY : Measure (StateConfig d N) := iidStateMeasure N μ μ
  have hComp := isCompact_support_uniformCubeMeasure d hLpos
  obtain ⟨_, _⟩ := isFiniteMeasure_tildeRho_iidStateMeasure (N := N) R hR hComp hComp
  let i₀ : Fin N := ⟨0, by omega⟩; let j₀ : Fin N := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hp₀ : (i₀, j₀) ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩
  set c : ℝ≥0∞ := ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹
  have hcPos : 0 < c := by
    rw [pos_iff_ne_zero, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.natCast_ne_top (N - 1))
  have hContDist : Continuous (fun X : PosConfig d N ↦ pairDistIcc R hR X i₀ j₀) := by
    simp only [pairDistIcc_def]
    exact continuous_projIcc.comp (((continuous_apply j₀).sub (continuous_apply i₀)).norm)
  have hTwoPt {t : ℝ} (ht0 : 0 < t) (htBound : t < Real.sqrt (d : ℝ) * Lcube) :
      ∃ X₀ : PosConfig d N, (∀ i a, X₀ i a ∈ Set.Ioo 0 Lcube) ∧ ‖X₀ j₀ - X₀ i₀‖ = t := by
    set s := t / Real.sqrt (d : ℝ); set δ := (Lcube - s) / 2
    have hs : s < Lcube := (div_lt_iff₀ hSqrtPos).mpr (by simpa [mul_comm] using htBound)
    have hδ0 : 0 < δ := half_pos (sub_pos.mpr hs)
    refine ⟨fun i ↦ WithLp.toLp 2 fun _ : Fin d ↦ if i = i₀ then δ else δ + s, fun i a ↦ ?_, ?_⟩
    · change (if i = i₀ then δ else δ + s) ∈ Set.Ioo 0 Lcube
      by_cases hi : i = i₀ <;> simp only [hi, ↓reduceIte]
      · exact ⟨hδ0, by dsimp [δ]; linarith [div_pos ht0 hSqrtPos]⟩
      · exact ⟨by linarith [div_pos ht0 hSqrtPos], by dsimp [δ]; linarith [hs]⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) ht0.le).mp ?_; rw [PiLp.norm_sq_eq_of_L2]
      have hCoord (a : Fin d) :
          ‖((WithLp.toLp 2 fun _ : Fin d ↦ if j₀ = i₀ then δ else δ + s) -
            (WithLp.toLp 2 fun _ : Fin d ↦ if i₀ = i₀ then δ else δ + s)) a‖ ^ 2 = s ^ 2 := by
        change ‖(if j₀ = i₀ then δ else δ + s) - (if i₀ = i₀ then δ else δ + s)‖ ^ 2 = s ^ 2
        rw [Real.norm_eq_abs, sq_abs]; simp [Ne.symm hij₀]
      rw [Finset.sum_congr rfl fun a _ ↦ hCoord a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp only [s, div_pow, Real.sq_sqrt hdPos.le, mul_div_cancel₀ _ hdPos.ne']
  have hSetup {Q : Set (Set.Icc (0 : ℝ) R)} (hQ : IsOpen Q) (hQne : Q.Nonempty) :
      ∃ (rStar : Set.Icc (0 : ℝ) R) (X₀ : PosConfig d N), rStar ∈ Q ∧ 0 < rStar.1 ∧ rStar.1 < R ∧
        (∀ i a, X₀ i a ∈ Set.Ioo 0 Lcube) ∧ ‖X₀ j₀ - X₀ i₀‖ = rStar.1 ∧
        pairDistIcc R hR X₀ i₀ j₀ = rStar := by
    obtain ⟨r₀, hr₀⟩ := hQne; obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hQ
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hV r₀.1 hr₀
    obtain ⟨rStar, hrQ, ht0, htR⟩ : ∃ r ∈ (Subtype.val ⁻¹' V : Set (Set.Icc (0 : ℝ) R)),
        0 < (r : ℝ) ∧ (r : ℝ) < R := by
      by_cases hL : r₀.1 = 0
      · let t := min (R / 2) (ε / 2)
        have ht0 : 0 < t := lt_min (half_pos hRpos) (half_pos hε)
        refine ⟨⟨t, ht0.le, (min_le_left _ _).trans (half_lt_self hRpos).le⟩, hBall ?_, ht0,
          (min_le_left _ _).trans_lt (half_lt_self hRpos)⟩
        rw [Metric.mem_ball, Real.dist_eq, hL, sub_zero, abs_of_pos ht0]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
      · by_cases hRi : r₀.1 = R
        · let t := max (R / 2) (R - ε / 2)
          have ht0 : 0 < t := (half_pos hRpos).trans_le (le_max_left _ _)
          have htR : t < R := max_lt (half_lt_self hRpos) (by linarith)
          refine ⟨⟨t, ht0.le, htR.le⟩, hBall ?_, ht0, htR⟩
          rw [Metric.mem_ball, Real.dist_eq, hRi, abs_sub_comm, abs_of_pos (sub_pos.mpr htR)]
          linarith [le_max_right (R / 2) (R - ε / 2)]
        · exact ⟨r₀, hr₀, lt_of_le_of_ne r₀.2.1 (Ne.symm hL), lt_of_le_of_ne r₀.2.2 hRi⟩
    obtain ⟨X₀, hX₀Int, hNormX₀⟩ := hTwoPt ht0
      (htR.trans_le ((div_le_iff₀ hSqrtPos).mp hLcube |>.trans_eq (mul_comm _ _)))
    exact ⟨rStar, X₀, hrQ, ht0, htR, hX₀Int, hNormX₀, Subtype.ext <| by
      rw [pairDistIcc_apply, hNormX₀, Set.projIcc_of_mem hR rStar.2]⟩
  obtain ⟨V₀, hV₀Int, hNormV₀⟩ := hTwoPt
    (half_pos (mul_pos hSqrtPos hLpos)) (half_lt_self (mul_pos hSqrtPos hLpos))
  let w₀ := (Real.sqrt (d : ℝ) * Lcube / 2) ^ 2
  have hw₀Pos : 0 < w₀ := sq_pos_of_pos (half_pos (mul_pos hSqrtPos hLpos))
  let UV : Set (PosConfig d N) := {V | w₀ / 2 < ‖V j₀ - V i₀‖ ^ 2}
  have hOpenUV : IsOpen UV :=
    isOpen_lt continuous_const (((continuous_apply j₀).sub (continuous_apply i₀)).norm.pow 2)
  have hPosUV : 0 < ρX UV := pos_pi_uniformCube_of_isOpen hLpos hOpenUV
    (by change w₀ / 2 < ‖V₀ j₀ - V₀ i₀‖ ^ 2; rw [hNormV₀]; exact half_lt_self hw₀Pos) hV₀Int
  have hOpenE : (tildeRhoE R hR (ρY.map Prod.fst)).IsOpenPosMeasure := by
    refine ⟨fun Q hQ hQne ↦ ne_of_gt ?_⟩
    obtain ⟨rStar, X₀, hrQ, ht0, _, hX₀Int, hNormX₀, hDistX₀⟩ := hSetup hQ hQne
    let UX : Set (PosConfig d N) :=
      {X | pairDistIcc R hR X i₀ j₀ ∈ Q} ∩ {X | rStar.1 ^ 2 / 2 < ‖X j₀ - X i₀‖ ^ 2}
    have hOpenUX : IsOpen UX := (hQ.preimage hContDist).inter
      (isOpen_lt continuous_const (((continuous_apply j₀).sub (continuous_apply i₀)).norm.pow 2))
    have hMemUX : X₀ ∈ UX := ⟨by change pairDistIcc R hR X₀ i₀ j₀ ∈ Q; rw [hDistX₀]; exact hrQ,
      by change rStar.1 ^ 2 / 2 < ‖X₀ j₀ - X₀ i₀‖ ^ 2; rw [hNormX₀]
         exact half_lt_self (sq_pos_of_pos ht0)⟩
    rw [show ρY.map Prod.fst = ρX from map_fst_iidStateMeasure N μ μ,
      ← lintegral_indicator_one hQ.measurableSet,
      lintegral_tildeRhoE R hR ρX (measurable_one.indicator hQ.measurableSet)]
    exact ENNReal.mul_pos hcPos.ne' (ne_of_gt (lt_of_lt_of_le
      (lintegral_indicator_mul_pos hOpenUX.measurableSet
        (pos_pi_uniformCube_of_isOpen hLpos hOpenUX hMemUX hX₀Int)
        (half_pos (sq_pos_of_pos ht0)) fun _ hX ↦ ⟨hX.1, hX.2.le⟩)
      (Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ ∫⁻ X,
        Q.indicator 1 (pairDistIcc R hR X p.1 p.2) * ENNReal.ofReal (‖X p.2 - X p.1‖ ^ 2) ∂ρX)
        (fun _ _ ↦ bot_le) hp₀)))
  have hOpenA : (tildeRhoA R hR ρY).IsOpenPosMeasure := by
    refine ⟨fun Q hQ hQne ↦ ne_of_gt ?_⟩
    obtain ⟨_, X₀, hrQ, _, _, hX₀Int, _, hDistX₀⟩ := hSetup hQ hQne
    let UX : Set (PosConfig d N) := {X | pairDistIcc R hR X i₀ j₀ ∈ Q}
    have hPosUY : 0 < ρY (UX ×ˢ UV) := by
      rw [show ρY = ρX.prod ρX from iidStateMeasure_def N μ μ, Measure.prod_prod]
      exact ENNReal.mul_pos (pos_pi_uniformCube_of_isOpen hLpos (hQ.preimage hContDist)
        (by change pairDistIcc R hR X₀ i₀ j₀ ∈ Q; rw [hDistX₀]; exact hrQ) hX₀Int).ne'
        hPosUV.ne'
    rw [← lintegral_indicator_one hQ.measurableSet,
      lintegral_tildeRhoA R hR ρY (measurable_one.indicator hQ.measurableSet)]
    exact ENNReal.mul_pos hcPos.ne' (ne_of_gt (lt_of_lt_of_le
      (lintegral_indicator_mul_pos ((hQ.preimage hContDist).prod hOpenUV).measurableSet hPosUY
        (half_pos hw₀Pos) fun _ hY ↦ ⟨hY.1, hY.2.le⟩)
      (Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ ∫⁻ Y, Q.indicator 1
        (pairDistIcc R hR Y.1 p.1 p.2) * ENNReal.ofReal (‖Y.2 p.2 - Y.2 p.1‖ ^ 2) ∂ρY)
        (fun _ _ ↦ bot_le) hp₀)))
  rw [isNonDegeneratePairMeasure_iff]
  refine ⟨fun W hW ⟨⟨r₁, r₂⟩, hrW⟩ ↦ ne_of_gt ?_⟩
  obtain ⟨U, V, hU, hV, hrU, hrV, hUV⟩ := isOpen_prod_iff.mp hW r₁ r₂ hrW
  refine lt_of_lt_of_le ?_ (measure_mono hUV); rw [Measure.prod_prod]
  exact ENNReal.mul_pos (hU.measure_ne_zero _ ⟨r₁, hrU⟩) (hV.measure_ne_zero _ ⟨r₂, hrV⟩)

private theorem posSemidef_scalarIdOp {α : Type} {k : α → α → ℝ} (hk : Matrix.PosSemidef k) :
    (Matrix.of fun x y : α ↦ k x y • ContinuousLinearMap.id ℝ ℝ).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  have hsym (a b : α) : k a b = k b a := by simpa using hk.isHermitian.apply b a
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply,
      ContinuousLinearMap.star_eq_adjoint]
    refine ext_inner_right ℝ fun (w : ℝ) ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right, hsym y x]
  · have hEq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
        ⟪(Matrix.of fun a b : α ↦ k a b • ContinuousLinearMap.id ℝ ℝ) x' x w, w'⟫) =
        vv.sum fun x w ↦ vv.sum fun x' w' ↦ star w * k x x' * w' :=
      Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun x' _ ↦ by
        simp only [Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
          RCLike.inner_apply, conj_trivial, star_trivial, hsym x' x]; ring
    simpa only [RCLike.re_to_real, hEq] using hk.2 vv

/-- Explicit joint intended-domain witness for $d = 2, N = 3, R = 1$: with single-agent uniform
measure on $[0, 1 / \sqrt{2}]^2$ and distinct quadratic Mercer-kernel RKHSs $\mathcal{H}_{K^E},
\mathcal{H}_{K^A}$ of dimension at least $2$ on $[0, 1]$, `MercerKernelAssump`, quantitative
coercivity with $c_E = c_A = 2 / 9$, `IsNonDegeneratePairMeasure`, almost-everywhere unclamped
`PairDistBounded 1`, and injectivity of `forwardOpRKHS` hold simultaneously. -/
theorem exists_joint_wellPosed_uniformCube_rkhs :
    let μ := uniformCubeMeasure 2 (1 / Real.sqrt 2)
    let ρY := iidStateMeasure 3 μ μ
    ∃ (HE HA : Type)
      (_ : NormedAddCommGroup HE) (_ : InnerProductSpace ℝ HE) (_ : CompleteSpace HE)
      (_ : RKHS ℝ HE (Set.Icc (0 : ℝ) 1) ℝ)
      (_ : NormedAddCommGroup HA) (_ : InnerProductSpace ℝ HA) (_ : CompleteSpace HA)
      (_ : RKHS ℝ HA (Set.Icc (0 : ℝ) 1) ℝ)
      (KE KA : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      (hMercer : MercerKernelAssump 1 HE HA KE KA)
      (_ : IsFiniteMeasure (tildeRhoE 1 zero_le_one (ρY.map Prod.fst)))
      (_ : IsFiniteMeasure (tildeRhoA 1 zero_le_one ρY)),
      ((∃ f₀ f₁ : HE, LinearIndependent ℝ ![f₀, f₁]) ∧
        (∃ g₀ g₁ : HA, LinearIndependent ℝ ![g₀, g₁])) ∧
      (∀ (φE : HE) (φA : HA),
        (2 / 9 : ℝ) * (∫ r, (φE r) ^ 2 ∂tildeRhoE 1 zero_le_one (ρY.map Prod.fst)) +
          (2 / 9 : ℝ) * (∫ r, (φA r) ^ 2 ∂tildeRhoA 1 zero_le_one ρY) ≤
          stateL2NormSq ρY (interactionForceIcc 1 zero_le_one φE φA)) ∧
      SatisfiesCoercivity 1 zero_le_one HE HA ρY ∧
      IsNonDegeneratePairMeasure 1 zero_le_one ρY ∧
      (∀ᵐ Y ∂ρY, PairDistBounded 1 Y.1) ∧
      Function.Injective (forwardOpRKHS 1 zero_le_one hMercer ρY) := by
  intro μ ρY
  let KE : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ :=
    fun r r' ↦ RKHS.polyKernel (E := ℝ) 1 1 2 r.1 r'.1
  let KA : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ :=
    fun r r' ↦ RKHS.polyKernel (E := ℝ) 2 1 2 r.1 r'.1
  have hPsdE : Matrix.PosSemidef KE :=
    (RKHS.posSemidef_polyKernel (E := ℝ) zero_le_one zero_le_one 2).submatrix Subtype.val
  have hPsdA : Matrix.PosSemidef KA :=
    (RKHS.posSemidef_polyKernel (E := ℝ) (by norm_num) zero_le_one 2).submatrix Subtype.val
  let KOpE := Matrix.of fun r r' ↦ KE r r' • ContinuousLinearMap.id ℝ ℝ
  let KOpA := Matrix.of fun r r' ↦ KA r r' • ContinuousLinearMap.id ℝ ℝ
  let : Fact KOpE.PosSemidef := ⟨posSemidef_scalarIdOp hPsdE⟩
  let : Fact KOpA.PosSemidef := ⟨posSemidef_scalarIdOp hPsdA⟩
  let HE := RKHS.OfKernel KOpE; let HA := RKHS.OfKernel KOpA
  have hScalarE : RKHS.IsScalarIdKernel HE KE :=
    (RKHS.isScalarIdKernel_iff HE KE).mpr fun r r' ↦ by rw [RKHS.OfKernel.kernel_ofKernel]; rfl
  have hScalarA : RKHS.IsScalarIdKernel HA KA :=
    (RKHS.isScalarIdKernel_iff HA KA).mpr fun r r' ↦ by rw [RKHS.OfKernel.kernel_ofKernel]; rfl
  have hContPoly (γ : ℝ) : Continuous (Function.uncurry fun r r' : Set.Icc (0 : ℝ) 1 ↦
      RKHS.polyKernel (E := ℝ) γ 1 2 r.1 r'.1) := by
    rw [show (Function.uncurry fun r r' : Set.Icc (0 : ℝ) 1 ↦
          RKHS.polyKernel (E := ℝ) γ 1 2 r.1 r'.1) =
        fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (γ * (p.2.1 * p.1.1) + 1) ^ 2 by
      ext ⟨r, r'⟩; simp [RKHS.polyKernel_apply, RCLike.inner_apply]]
    exact ((continuous_const.mul ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst))).add continuous_const).pow 2
  have hLinInd {γ : ℝ} (hγ : 0 < γ) (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
      (hScalar : RKHS.IsScalarIdKernel H
        (fun r r' : Set.Icc (0 : ℝ) 1 ↦ RKHS.polyKernel (E := ℝ) γ 1 2 r.1 r'.1)) :
      ∃ f₀ f₁ : H, LinearIndependent ℝ ![f₀, f₁] := by
    let r₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let r₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    refine ⟨RKHS.kerFun H r₀ 1, RKHS.kerFun H r₁ 1,
      Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
    have h0 := congrArg (fun f : H ↦ f r₀) hc; have h1 := congrArg (fun f : H ↦ f r₁) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RKHS.coe_add,
      RKHS.coe_smul, RKHS.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      RKHS.kerFun_apply, smul_eq_mul] at h0 h1
    rw [(RKHS.isScalarIdKernel_iff H _).mp hScalar r₀ r₀,
      (RKHS.isScalarIdKernel_iff H _).mp hScalar r₀ r₁] at h0
    rw [(RKHS.isScalarIdKernel_iff H _).mp hScalar r₁ r₀,
      (RKHS.isScalarIdKernel_iff H _).mp hScalar r₁ r₁] at h1
    simp only [smul_apply, ContinuousLinearMap.id_apply, RKHS.polyKernel_apply,
      RCLike.inner_apply, conj_trivial, r₀, r₁, mul_zero, zero_add, one_pow, mul_one,
      smul_eq_mul] at h0 h1
    have hc1 : c 1 = 0 := (mul_eq_zero.mp
      (by linarith : c 1 * ((γ + 1) ^ 2 - 1) = 0)).resolve_right (by nlinarith)
    have hc0 : c 0 = 0 := by linarith
    intro idx; fin_cases idx <;> assumption
  have hMercer : MercerKernelAssump 1 HE HA KE KA := (mercerKernelAssump_iff).mpr
    ⟨zero_lt_one, isMercerKernel_iff.mpr ⟨hContPoly 1, hPsdE⟩,
      isMercerKernel_iff.mpr ⟨hContPoly 2, hPsdA⟩, hScalarE, hScalarA⟩
  have hLpos : 0 < (1 : ℝ) / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr two_pos)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformCubeMeasure 2 hLpos
  have hComp : IsCompact (Measure.support μ) := isCompact_support_uniformCubeMeasure 2 hLpos
  obtain ⟨hFinE, hFinA⟩ :=
    isFiniteMeasure_tildeRho_iidStateMeasure (N := 3) 1 zero_le_one hComp hComp
  have hCoerc := satisfiesCoercivity_iidStateMeasure (d := 2) (N := 3) (by decide) 1 zero_le_one
    hMercer hComp hComp
  have hND : IsNonDegeneratePairMeasure 1 zero_le_one ρY :=
    isNonDegeneratePairMeasure_uniformCube (d := 2) (N := 3) (by decide) zero_le_one zero_lt_one
      (by simp)
  refine ⟨HE, HA, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, KE, KA, hMercer, hFinE, hFinA,
    ⟨hLinInd zero_lt_one HE hScalarE, hLinInd zero_lt_two HA hScalarA⟩,
    fun φE φA ↦ ?_, hCoerc, hND, ae_pairDistBounded_uniformCubeMeasure hLpos (by simp) μ,
    injective_forwardOpRKHS 1 zero_le_one hMercer hCoerc hND⟩
  have hRkhs := stateL2NormSq_iidStateMeasure_rkhs_ge (d := 2) (N := 3) 1 zero_le_one
    hMercer hComp hComp φE φA
  have hCoeff : (((3 - 1 : ℕ) : ℝ) / (3 : ℝ) ^ 2) = (2 / 9 : ℝ) := by norm_num
  change (2 / 9 : ℝ) * (∫ r, (φE r) ^ 2 ∂tildeRhoE 1 zero_le_one (ρY.map Prod.fst)) +
      (2 / 9 : ℝ) * (∫ r, (φA r) ^ 2 ∂tildeRhoA 1 zero_le_one ρY) ≤
    stateL2NormSq ρY (interactionForceIcc 1 zero_le_one φE φA)
  rwa [← hCoeff]

end Papers.arxiv_2311_00902
