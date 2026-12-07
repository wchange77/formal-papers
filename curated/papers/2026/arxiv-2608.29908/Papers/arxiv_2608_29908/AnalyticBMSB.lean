module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negin Musavi, Ziyao Guo, Geir E. Dullerud,
   Yingying Li, "Finite Sample Identification of Analytic Nonlinear Systems", arXiv:2608.29908
   (v1), https://arxiv.org/abs/2608.29908. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.SemiContinuous
public import PaperLib.Statistics.TimeSeries.MartingaleSmallBall
public import Papers.arxiv_2608_29908.ProblemFormulation

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import TauCeti.Probability.Independence.CondExp

/-!
# Block-Martingale Small-Ball Condition for Analytic Nonlinear Systems

This module formalizes the block-martingale small-ball (BMSB) analysis for linearly parameterized
nonlinear (LPN) systems with real-analytic feature maps and semi-continuous bounded i.i.d. noises
from Negin Musavi, Ziyao Guo, Geir E. Dullerud, and Yingying Li, *Finite Sample Identification of
Analytic Nonlinear Systems* (`arXiv:2608.29908v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29908».compactInputSet`,
  `Papers.«arxiv-2608.29908».compactStateSet`,
  `Papers.«arxiv-2608.29908».compactStateActionSet`,
  `Papers.«arxiv-2608.29908».compactDisturbanceSet`: compact state, input, state-action, and
  disturbance sets bounding open-loop LPN trajectories.
* `Papers.«arxiv-2608.29908».exists_compact_stateAction_set`,
  `Papers.«arxiv-2608.29908».exists_feature_norm_bound_on_compact`,
  `Papers.«arxiv-2608.29908».exists_ae_openLoop_feature_norm_bound`: uniform state-action
  compactness and feature-vector norm boundedness along open-loop trajectories.
* `Papers.«arxiv-2608.29908».paleyZygmund_nonneg_gt`: fourth-moment Paley–Zygmund
  anti-concentration inequality for non-negative random variables.
* `Papers.«arxiv-2608.29908».analyticOnNhd_linear_comb`,
  `Papers.«arxiv-2608.29908».analyticOnNhd_euclidean_iff_coord`,
  `Papers.«arxiv-2608.29908».analyticOnNhd_comp`,
  `Papers.«arxiv-2608.29908».volume_zeroSet_eq_zero_of_analyticOnNhd`: closure and Lebesgue
  zero-set properties of real-analytic functions.
* `Papers.«arxiv-2608.29908».hvz`, `Papers.«arxiv-2608.29908».nvzSet`,
  `Papers.«arxiv-2608.29908».hvz_analytic_and_volume_nvzSet_eq_zero`: real-analyticity and
  Lebesgue-null zero set of the one-step directional feature map $h_{v,z}(w, \eta)$.
* `Papers.«arxiv-2608.29908».existsUnique_lebesgueDecomposition_euclidean`,
  `Papers.«arxiv-2608.29908».isSemiContinuous_euclidean_iff_withDensity_ne_zero`,
  `Papers.«arxiv-2608.29908».isSemiContinuous_map_prod_of_indepFun`,
  `Papers.«arxiv-2608.29908».prod_noise_nvzSet_lt_one`: Lebesgue decomposition characterization,
  preservation of semi-continuity under independent products, and strict sub-unity zero-set mass.
* `Papers.«arxiv-2608.29908».integral_hvz_sq_pos`,
  `Papers.«arxiv-2608.29908».continuous_integral_hvz_sq`,
  `Papers.«arxiv-2608.29908».exists_pos_inf_integral_hvz_sq`,
  `Papers.«arxiv-2608.29908».exists_condExp_feature_sq_lower_bound`,
  `Papers.«arxiv-2608.29908».condExp_feature_pow_four_le`: strict positivity, joint continuity,
  and uniform conditional directional second- and fourth-moment bounds.
* `Papers.«arxiv-2608.29908».lpn_openLoop_bmsb`: existence of horizon-independent $(1, s_\phi^2 I,
  p_\phi)$-BMSB parameters for open-loop LPN systems under real-analytic features, bounded
  semi-continuous i.i.d. noise, and local input-to-state stability.

## Source correspondence

* Section 3.1 (`Main_Results.tex:24-28`): Theorem 1 (`\label{th:BMSB-o-l}`).
* Section 4.1 (`proof_main.tex:10-195`): Step 1 (`\label{lem: compact Z}`,
  `\label{lem: bdd phi(z) on Z}`), Step 2 (`\label{prop: paley zygmund ineq}`,
  `\label{equ: bmsb paley zygmund}`), Step 3 (`\label{equ: define hvz}`,
  `\label{equ:def of Nvz}`, `\label{prop: real analytic properties}`,
  `\label{lem: real analytic hvz}`, `\label{lem: P(Nvz)<1}`), Step 4, and Step 5.
* Appendix B (`appendix_1.tex:25-64`): Lemma 5 (`\label{lem: semi continuous w eta}`),
  Proposition 4 (`\label{prop: lebesgue decompose}`), and Claim 1.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2608_29908

/-! ### 1. Compact State-Action and Disturbance Sets -/

section CompactStateAction

/-- Compact $\ell^\infty$ input box $\mathcal{U} = \{u \in \mathbb{R}^{n_u} : \|u\|_\infty \le
\eta_{\max}\}$. -/
def compactInputSet (nu : ℕ) (η_max : ℝ) : Set (EuclideanSpace ℝ (Fin nu)) :=
  {u | ‖u.ofLp‖ ≤ η_max}

/-- Definitional unfolding of `compactInputSet`. -/
theorem compactInputSet_def (nu : ℕ) (η_max : ℝ) :
    compactInputSet nu η_max = {u | ‖u.ofLp‖ ≤ η_max} := by rfl

/-- Membership characterization for `compactInputSet`. -/
@[simp, grind =] theorem mem_compactInputSet_iff {nu : ℕ} {η_max : ℝ}
    {u : EuclideanSpace ℝ (Fin nu)} :
    u ∈ compactInputSet nu η_max ↔ ‖u.ofLp‖ ≤ η_max := Iff.rfl

/-- The $\ell^\infty$ box `compactInputSet` is closed in `EuclideanSpace ℝ (Fin nu)`. -/
theorem isClosed_compactInputSet (nu : ℕ) (η_max : ℝ) :
    IsClosed (compactInputSet nu η_max) :=
  isClosed_le (continuous_norm.comp (PiLp.continuous_ofLp 2 _)) continuous_const

/-- The $\ell^\infty$ box `compactInputSet` is compact in `EuclideanSpace ℝ (Fin nu)`. -/
theorem isCompact_compactInputSet (nu : ℕ) (η_max : ℝ) :
    IsCompact (compactInputSet nu η_max) := by
  let R : ℝ := Real.sqrt (nu : ℝ) * max η_max 0
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin nu)) R).of_isClosed_subset
    (isClosed_compactInputSet nu η_max) fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hcoord : ∀ i : Fin nu, ‖u.ofLp i‖ ^ 2 ≤ (max η_max 0) ^ 2 := fun i ↦
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm u.ofLp i).trans (hu.trans (le_max_left _ _))) 2
  have hsum : ∑ i : Fin nu, ‖u.ofLp i‖ ^ 2 ≤ R ^ 2 := by
    calc ∑ i : Fin nu, ‖u.ofLp i‖ ^ 2
        ≤ ∑ _ : Fin nu, (max η_max 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (nu : ℝ) * (max η_max 0) ^ 2 := by simp
      _ = R ^ 2 := by
        dsimp [R]
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg nu)]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- The origin belongs to `compactInputSet nu η_max` whenever $0 \le \eta_{\max}$. -/
theorem zero_mem_compactInputSet {nu : ℕ} {η_max : ℝ} (hη : 0 ≤ η_max) :
    (0 : EuclideanSpace ℝ (Fin nu)) ∈ compactInputSet nu η_max := by
  simpa using hη

/-- Compact Euclidean state ball $\mathcal{X} = \{x \in \mathbb{R}^{n_x} : \|x\|_2 \le R_x\}$. -/
def compactStateSet (nx : ℕ) (R_x : ℝ) : Set (EuclideanSpace ℝ (Fin nx)) :=
  Metric.closedBall 0 R_x

/-- Definitional unfolding of `compactStateSet`. -/
theorem compactStateSet_def (nx : ℕ) (R_x : ℝ) :
    compactStateSet nx R_x = Metric.closedBall 0 R_x := by rfl

/-- Membership characterization for `compactStateSet`. -/
@[simp, grind =] theorem mem_compactStateSet_iff {nx : ℕ} {R_x : ℝ}
    {x : EuclideanSpace ℝ (Fin nx)} :
    x ∈ compactStateSet nx R_x ↔ ‖x‖ ≤ R_x := by
  simp [compactStateSet_def]

/-- The Euclidean ball `compactStateSet` is compact. -/
theorem isCompact_compactStateSet (nx : ℕ) (R_x : ℝ) :
    IsCompact (compactStateSet nx R_x) :=
  isCompact_closedBall 0 R_x

/-- The origin belongs to `compactStateSet nx R_x` whenever $0 \le R_x$. -/
theorem zero_mem_compactStateSet {nx : ℕ} {R_x : ℝ} (hR : 0 ≤ R_x) :
    (0 : EuclideanSpace ℝ (Fin nx)) ∈ compactStateSet nx R_x := by
  simpa using hR

/-- Compact product state-action set $\mathcal{Z} = \mathcal{X} \times \mathcal{U}$. -/
def compactStateActionSet (nx nu : ℕ) (R_x η_max : ℝ) :
    Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :=
  compactStateSet nx R_x ×ˢ compactInputSet nu η_max

/-- Definitional unfolding of `compactStateActionSet`. -/
theorem compactStateActionSet_def (nx nu : ℕ) (R_x η_max : ℝ) :
    compactStateActionSet nx nu R_x η_max =
      compactStateSet nx R_x ×ˢ compactInputSet nu η_max := by rfl

/-- Membership characterization for `compactStateActionSet`. -/
@[simp, grind =] theorem mem_compactStateActionSet_iff {nx nu : ℕ} {R_x η_max : ℝ}
    {z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)} :
    z ∈ compactStateActionSet nx nu R_x η_max ↔ ‖z.1‖ ≤ R_x ∧ ‖z.2.ofLp‖ ≤ η_max := by
  simp [compactStateActionSet_def]

/-- The product state-action set `compactStateActionSet` is compact. -/
theorem isCompact_compactStateActionSet (nx nu : ℕ) (R_x η_max : ℝ) :
    IsCompact (compactStateActionSet nx nu R_x η_max) :=
  (isCompact_compactStateSet nx R_x).prod (isCompact_compactInputSet nu η_max)

/-- The origin belongs to `compactStateActionSet` whenever $0 \le R_x$ and $0 \le \eta_{\max}$. -/
theorem zero_mem_compactStateActionSet {nx nu : ℕ} {R_x η_max : ℝ}
    (hR : 0 ≤ R_x) (hη : 0 ≤ η_max) :
    (0 : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) ∈
      compactStateActionSet nx nu R_x η_max :=
  ⟨zero_mem_compactStateSet hR, zero_mem_compactInputSet hη⟩

/-- Compact disturbance set
$\mathcal{D} = \{\eta : \|\eta\|_\infty \le \eta_{\max}\} \times \{w : \|w\|_\infty \le w_{\max}\}$.
-/
def compactDisturbanceSet (nu nx : ℕ) (η_max w_max : ℝ) :
    Set (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nx)) :=
  compactInputSet nu η_max ×ˢ compactInputSet nx w_max

/-- Definitional unfolding of `compactDisturbanceSet`. -/
theorem compactDisturbanceSet_def (nu nx : ℕ) (η_max w_max : ℝ) :
    compactDisturbanceSet nu nx η_max w_max =
      compactInputSet nu η_max ×ˢ compactInputSet nx w_max := by rfl

/-- Membership characterization for `compactDisturbanceSet`. -/
@[simp, grind =] theorem mem_compactDisturbanceSet_iff {nu nx : ℕ} {η_max w_max : ℝ}
    {d : EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nx)} :
    d ∈ compactDisturbanceSet nu nx η_max w_max ↔ ‖d.1.ofLp‖ ≤ η_max ∧ ‖d.2.ofLp‖ ≤ w_max := by
  simp [compactDisturbanceSet_def]

/-- The product disturbance set `compactDisturbanceSet` is compact. -/
theorem isCompact_compactDisturbanceSet (nu nx : ℕ) (η_max w_max : ℝ) :
    IsCompact (compactDisturbanceSet nu nx η_max w_max) :=
  (isCompact_compactInputSet nu η_max).prod (isCompact_compactInputSet nx w_max)

/-- Under `SatisfiesNoiseAssumptions`, $(\eta_t, w_t)$ lies in `compactDisturbanceSet` for all
$t \ge 0$ almost surely. -/
theorem ae_forall_mem_compactDisturbanceSet {Ω : Type*} [MeasurableSpace Ω] {nx nu : ℕ}
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ, (η t ω, w t ω) ∈ compactDisturbanceSet nu nx η_max w_max :=
  hnoise.ae_forall_norm_le.mono fun _ hω t ↦ ⟨(hω t).2, (hω t).1⟩

/-- Deterministic open-loop trajectory containment in `compactStateActionSet` under
`SatisfiesOpenLoopLISS` and $\ell^\infty$-bounded disturbances. -/
theorem exists_openLoopStateAction_mem_compactStateActionSet {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) {η_max w_max : ℝ}
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max) :
    ∃ γ : ℝ → ℝ, ODE.IsClassK γ ∧
      ∀ (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)),
        0 ≤ η_max → 0 ≤ w_max →
        (∀ s : ℕ, ‖(w s).ofLp‖ ≤ w_max) → (∀ s : ℕ, ‖(η s).ofLp‖ ≤ η_max) →
        ∀ t : ℕ, sys.openLoopStateAction w η t ∈
          compactStateActionSet nx nu (γ (max η_max w_max)) η_max := by
  obtain ⟨γ, hγ, htraj⟩ := hliss.exists_openLoopTrajectory_bound
  refine ⟨γ, hγ, fun w η hη0 hw0 hw hη t ↦ ?_⟩
  simp only [LPNSystem.openLoopStateAction_apply, mem_compactStateActionSet_iff]
  exact ⟨htraj w η hη0 hw0 hw hη t, hη t⟩

/-- Under `SatisfiesNoiseAssumptions` and `SatisfiesOpenLoopLISS`, there exists a compact set
$\mathcal{Z}$ containing the origin such that the open-loop state-action pair $z_t = (x_t, \eta_t)$
lies in $\mathcal{Z}$ for all $t \ge 0$ almost surely. -/
theorem exists_compact_stateAction_set {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max) :
    ∃ Z : Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)),
      0 ∈ Z ∧ IsCompact Z ∧
        ∀ᵐ ω ∂μ, ∀ t : ℕ,
          sys.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω) t ∈ Z := by
  obtain ⟨γ, hγ, hmem⟩ := exists_openLoopStateAction_mem_compactStateActionSet sys hliss
  let R_x : ℝ := γ (max η_max w_max)
  have hmax0 : 0 ≤ max η_max w_max := le_max_of_le_left hnoise.η_max_nonneg
  have hR0 : 0 ≤ R_x := by
    have hmono := hγ.monotoneOn (by simp : (0 : ℝ) ∈ Set.Ici 0) hmax0 hmax0
    rwa [hγ.map_zero] at hmono
  refine ⟨compactStateActionSet nx nu R_x η_max,
    zero_mem_compactStateActionSet hR0 hnoise.η_max_nonneg,
    isCompact_compactStateActionSet nx nu R_x η_max, ?_⟩
  exact hnoise.ae_forall_norm_le.mono fun ω hω t ↦
    hmem (fun s ↦ w s ω) (fun s ↦ η s ω) hnoise.η_max_nonneg hnoise.w_max_nonneg
      (fun s ↦ (hω s).1) (fun s ↦ (hω s).2) t

/-- On any compact state-action set $\mathcal{Z}$, a real-analytic feature map $\phi$ has a finite
nonnegative Euclidean norm upper bound $\phi_{\max}$. -/
theorem exists_feature_norm_bound_on_compact {nx nu nφ : ℕ}
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    (hφ : HasRealAnalyticFeatures φ)
    {Z : Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))} (hZ : IsCompact Z) :
    ∃ φ_max : ℝ, 0 ≤ φ_max ∧ ∀ z ∈ Z, ‖φ z‖ ≤ φ_max := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨z₀, _, hmax⟩ :=
      hZ.exists_isMaxOn hne (continuous_norm.comp hφ.continuous).continuousOn
    exact ⟨‖φ z₀‖, norm_nonneg _, fun z hz ↦ hmax hz⟩

/-- Under `HasRealAnalyticFeatures`, `SatisfiesNoiseAssumptions`, and `SatisfiesOpenLoopLISS`,
there exists a finite nonnegative constant $\phi_{\max}$ bounding $\|\phi(x_t, \eta_t)\|_2 \le
\phi_{\max}$ for all $t \ge 0$ almost surely. -/
theorem exists_ae_openLoop_feature_norm_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max) :
    ∃ φ_max : ℝ, 0 ≤ φ_max ∧
      ∀ᵐ ω ∂μ, ∀ t : ℕ,
        ‖sys.φ (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t, η t ω)‖ ≤ φ_max := by
  obtain ⟨Z, _, hZ_comp, hae_Z⟩ := exists_compact_stateAction_set sys hnoise hliss
  obtain ⟨φ_max, hφ0, hφ_le⟩ := exists_feature_norm_bound_on_compact hφ hZ_comp
  refine ⟨φ_max, hφ0, hae_Z.mono fun ω hω t ↦ ?_⟩
  simpa only [LPNSystem.openLoopStateAction_apply] using hφ_le _ (hω t)

end CompactStateAction

/-! ### 2. Fourth-Moment Paley–Zygmund Anti-Concentration -/

section PaleyZygmund

/-- Fourth-moment Paley–Zygmund anti-concentration inequality for an almost-everywhere
non-negative random variable $X \in L^4(\mu)$ with positive second moment and $r \in (0, 1)$. -/
theorem paleyZygmund_nonneg_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nonneg : 0 ≤ᵐ[μ] X) (hX : MemLp X 4 μ)
    (hX2 : 0 < ∫ ω, X ω ^ 2 ∂μ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - r ^ 2) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 / (∫ ω, X ω ^ 4 ∂μ) ≤
      μ.real {ω | r * Real.sqrt (∫ ω', X ω' ^ 2 ∂μ) < X ω} := by
  have hpz := ProbabilityTheory.paleyZygmund_abs_gt_sqrt_le hX hr.1.le hr.2 hX2
  have hcongr : ({ω | r * Real.sqrt (∫ ω', X ω' ^ 2 ∂μ) < |X ω|} : Set Ω) =ᵐ[μ]
      {ω | r * Real.sqrt (∫ ω', X ω' ^ 2 ∂μ) < X ω} :=
    hX_nonneg.mono fun ω hω ↦ by simp [abs_of_nonneg hω]
  rwa [measureReal_congr hcongr] at hpz

end PaleyZygmund

/-! ### 3. Real-Analytic Functions, Zero Sets, and Semi-Continuous Product Laws -/

section RealAnalyticAndSemiContinuous

/-- Linear combinations $a_1 f_1 + a_2 f_2$ of real-analytic maps on `U` are real-analytic on
`U`. -/
theorem analyticOnNhd_linear_comb {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {U : Set E}
    (a₁ a₂ : ℝ) (hf₁ : AnalyticOnNhd ℝ f₁ U) (hf₂ : AnalyticOnNhd ℝ f₂ U) :
    AnalyticOnNhd ℝ (fun x ↦ a₁ • f₁ x + a₂ • f₂ x) U :=
  fun x hx ↦ ((analyticAt_const.smul (hf₁ x hx)).add (analyticAt_const.smul (hf₂ x hx)))

/-- A map into `EuclideanSpace ℝ (Fin m)` is real-analytic on `U` if and only if each scalar
coordinate function is real-analytic on `U`. -/
theorem analyticOnNhd_euclidean_iff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → EuclideanSpace ℝ (Fin m)} {U : Set E} :
    AnalyticOnNhd ℝ f U ↔ ∀ i : Fin m, AnalyticOnNhd ℝ (fun x ↦ (f x).ofLp i) U := by
  constructor
  · intro hf i x hx
    exact ((EuclideanSpace.proj i).analyticAt (f x)).comp (hf x hx)
  · intro h x hx
    have hsum : f = fun z ↦ ∑ i : Fin m,
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
          ((f z).ofLp i) := by
      ext z i
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hsum]
    have hterm : ∀ i : Fin m, AnalyticAt ℝ
        (fun z ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
          ((f z).ofLp i)) x := fun i ↦
      (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single i (1 : ℝ))).analyticAt _).comp (h i x hx)
    induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
    | empty => simpa using analyticAt_const (𝕜 := ℝ) (v := (0 : EuclideanSpace ℝ (Fin m)))
    | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      exact (hterm a).add ih

/-- The composition $g \circ f$ of real-analytic maps is real-analytic. -/
theorem analyticOnNhd_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {U : Set E} {V : Set F}
    (hg : AnalyticOnNhd ℝ g V) (hf : AnalyticOnNhd ℝ f U) (hmaps : Set.MapsTo f U V) :
    AnalyticOnNhd ℝ (g ∘ f) U :=
  hg.comp hf hmaps

/-- Global real-analyticity is preserved under composition. -/
theorem IsRealAnalyticMap.comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} (hg : IsRealAnalyticMap g) (hf : IsRealAnalyticMap f) :
    IsRealAnalyticMap (g ∘ f) := by
  rw [isRealAnalyticMap_iff] at hg hf ⊢
  exact hg.comp hf (Set.mapsTo_univ f _)

/-- If a real-analytic scalar function $f$ on a preconnected domain $U \subseteq \mathbb{R}^n$ is
not identically zero on $U$, then its zero set in $U$ has Lebesgue measure zero. -/
theorem volume_zeroSet_eq_zero_of_analyticOnNhd {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticOnNhd ℝ f U) (hconn : IsPreconnected U) (hne : ∃ x ∈ U, f x ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {x ∈ U | f x = 0} = 0 :=
  hf.measure_setOf_eq_zero hconn hne

/-- One-step directional feature evaluation
$h_{v,z}(w, \eta) = \langle v, \phi(\Theta_* \phi(z) + w, \eta) \rangle$. -/
def hvz {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) : ℝ :=
  ⟪v, sys.φ (sys.Θ_star.toEuclideanLin (sys.φ z) + wη.1, wη.2)⟫_ℝ

/-- Unapplied definitional unfolding of `hvz`. -/
theorem hvz_def {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    hvz sys v z = fun wη ↦
      ⟪v, sys.φ (sys.Θ_star.toEuclideanLin (sys.φ z) + wη.1, wη.2)⟫_ℝ := by rfl

/-- Pointwise evaluation of `hvz`. -/
@[simp, grind =] theorem hvz_apply {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    hvz sys v z wη = ⟪v, sys.φ (sys.Θ_star.toEuclideanLin (sys.φ z) + wη.1, wη.2)⟫_ℝ := by rfl

/-- Bounded-disturbance zero set
$\mathcal{N}_{v,z} = \{(w, \eta) : \|w\|_\infty \le w_{\max},\ \|\eta\|_\infty \le \eta_{\max},\
h_{v,z}(w, \eta) = 0\}$. -/
def nvzSet {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (w_max η_max : ℝ) :
    Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :=
  {wη | ‖wη.1.ofLp‖ ≤ w_max ∧ ‖wη.2.ofLp‖ ≤ η_max ∧ hvz sys v z wη = 0}

/-- Definitional unfolding of `nvzSet`. -/
theorem nvzSet_def {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (w_max η_max : ℝ) :
    nvzSet sys v z w_max η_max =
      {wη | ‖wη.1.ofLp‖ ≤ w_max ∧ ‖wη.2.ofLp‖ ≤ η_max ∧ hvz sys v z wη = 0} := by rfl

/-- Membership characterization for `nvzSet`. -/
@[simp, grind =] theorem mem_nvzSet_iff {nx nu nφ : ℕ} {sys : LPNSystem nx nu nφ}
    {v : EuclideanSpace ℝ (Fin nφ)}
    {z wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)} {w_max η_max : ℝ} :
    wη ∈ nvzSet sys v z w_max η_max ↔
      ‖wη.1.ofLp‖ ≤ w_max ∧ ‖wη.2.ofLp‖ ≤ η_max ∧ hvz sys v z wη = 0 := Iff.rfl

/-- Under `HasRealAnalyticFeatures`, $h_{v,z}$ is globally real-analytic on
$\mathbb{R}^{n_x} \times \mathbb{R}^{n_u}$ for every $v$ and $z$. -/
theorem analyticOnNhd_hvz {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (hφ : HasRealAnalyticFeatures sys.φ) (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    AnalyticOnNhd ℝ (hvz sys v z) Set.univ := by
  intro wη _
  let c : EuclideanSpace ℝ (Fin nx) := sys.Θ_star.toEuclideanLin (sys.φ z)
  have hfst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin nx))
    (EuclideanSpace ℝ (Fin nu))).analyticAt wη
  have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
    (EuclideanSpace ℝ (Fin nu))).analyticAt wη
  have haff : AnalyticAt ℝ (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      (c + p.1, p.2)) wη :=
    (analyticAt_const.add hfst).prod hsnd
  have hcomp : AnalyticAt ℝ (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      (innerSL ℝ v) (sys.φ (c + p.1, p.2))) wη :=
    ((innerSL ℝ v).analyticAt _).comp ((hφ.analyticOnNhd _ trivial).comp haff)
  simpa only [hvz_def, innerSL_apply_apply, c] using hcomp

/-- Under `HasRealAnalyticFeatures`, $h_{v,z}$ is continuous for every $v$ and $z$. -/
theorem continuous_hvz {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (hφ : HasRealAnalyticFeatures sys.φ) (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    Continuous (hvz sys v z) :=
  continuousOn_univ.mp (analyticOnNhd_hvz sys hφ v z).continuousOn

/-- For any unit vector $v$ and any state-action pair $z$, the global zero set
$\{(w, \eta) : h_{v,z}(w, \eta) = 0\}$ has Lebesgue measure zero. -/
theorem volume_hvz_zeroSet_eq_zero {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (hφ : HasRealAnalyticFeatures sys.φ) {v : EuclideanSpace ℝ (Fin nφ)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    (volume : Measure (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)))
      {wη | hvz sys v z wη = 0} = 0 := by
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv
    exact zero_ne_one hv
  have hne : ∃ wη ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))),
      hvz sys v z wη ≠ 0 := by
    by_contra! hall
    have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin nφ)),
        v.ofLp i • (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
          (sys.φ q).ofLp i) = 0 := by
      ext q
      have hq := hall (q.1 - sys.Θ_star.toEuclideanLin (sys.φ z), q.2) trivial
      simp only [hvz_apply, add_sub_cancel, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        at hq
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using hq
    have hv0 : v = 0 := by
      ext i
      exact linearIndependent_iff'.mp sys.features_linIndep Finset.univ
        (fun j ↦ v.ofLp j) hcomb i (Finset.mem_univ i)
    exact hv_ne hv0
  have hhaar : (volume : Measure (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)))
      |>.IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  simpa using (analyticOnNhd_hvz sys hφ v z).measure_setOf_eq_zero isPreconnected_univ hne

/-- For any unit vector $v$ and state-action pair $z$, the bounded-disturbance zero set
`nvzSet sys v z w_max η_max` has Lebesgue measure zero. -/
theorem volume_nvzSet_eq_zero {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (hφ : HasRealAnalyticFeatures sys.φ) {v : EuclideanSpace ℝ (Fin nφ)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (w_max η_max : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)))
      (nvzSet sys v z w_max η_max) = 0 :=
  measure_mono_null (fun _ hwη ↦ hwη.2.2) (volume_hvz_zeroSet_eq_zero sys hφ hv z)

/-- Combined real-analyticity and Lebesgue-null zero-set property of $h_{v,z}$. -/
theorem hvz_analytic_and_volume_nvzSet_eq_zero {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (hφ : HasRealAnalyticFeatures sys.φ) {v : EuclideanSpace ℝ (Fin nφ)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (w_max η_max : ℝ) :
    AnalyticOnNhd ℝ (hvz sys v z) Set.univ ∧
      (volume : Measure (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)))
        (nvzSet sys v z w_max η_max) = 0 :=
  ⟨analyticOnNhd_hvz sys hφ v z, volume_nvzSet_eq_zero sys hφ hv z w_max η_max⟩

/-- Existence and uniqueness of the Lebesgue decomposition $P = P_{\mathrm{ac}} + P_{\mathrm{s}}$
of a probability measure $P$ on $\mathbb{R}^n$ into finite absolutely continuous and singular
measures with respect to Lebesgue measure. -/
theorem existsUnique_lebesgueDecomposition_euclidean {n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] :
    ∃! p : Measure (EuclideanSpace ℝ (Fin n)) × Measure (EuclideanSpace ℝ (Fin n)),
      IsFiniteMeasure p.1 ∧ IsFiniteMeasure p.2 ∧
        P = p.1 + p.2 ∧ p.1 ≪ volume ∧ p.2 ⟂ₘ volume := by
  refine ⟨(volume.withDensity (P.rnDeriv volume), P.singularPart volume), ?_, ?_⟩
  · refine ⟨inferInstance, inferInstance, Measure.eq_withDensity_add_singularPart P volume,
      withDensity_absolutelyContinuous volume (P.rnDeriv volume),
      Measure.mutuallySingular_singularPart P volume⟩
  · rintro ⟨P_ac, P_s⟩ ⟨hfin_ac, _, heq, hac, hs⟩
    have : IsFiniteMeasure P_ac := hfin_ac
    have huniq := Measure.lebesgueDecomposition_unique heq hac hs
    exact Prod.ext huniq.1 huniq.2

/-- A probability measure $P$ on $\mathbb{R}^n$ is semi-continuous with respect to Lebesgue measure
if and only if its absolutely continuous component $P_{\mathrm{ac}}$ is nonzero. -/
theorem isSemiContinuous_euclidean_iff_withDensity_ne_zero {n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] :
    P.IsSemiContinuous (volume : Measure (EuclideanSpace ℝ (Fin n))) ↔
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (P.rnDeriv volume) ≠ 0 :=
  Measure.isSemiContinuous_iff_withDensity_ne_zero

/-- If $\eta$ and $w$ are independent Euclidean random vectors whose marginal distributions are
semi-continuous with respect to Lebesgue measure, then the joint distribution of $(\eta, w)$ is
also semi-continuous with respect to Lebesgue measure. -/
theorem isSemiContinuous_map_prod_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n₁ n₂ : ℕ}
    {η : Ω → EuclideanSpace ℝ (Fin n₁)} {w : Ω → EuclideanSpace ℝ (Fin n₂)}
    (hη_meas : Measurable η) (hw_meas : Measurable w)
    (hind : ProbabilityTheory.IndepFun η w μ)
    (hη : (μ.map η).IsSemiContinuous volume) (hw : (μ.map w).IsSemiContinuous volume) :
    (μ.map (fun ω ↦ (η ω, w ω))).IsSemiContinuous volume := by
  have : IsProbabilityMeasure (μ.map η) :=
    (Measure.isProbabilityMeasure_map_iff hη_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map w) :=
    (Measure.isProbabilityMeasure_map_iff hw_meas.aemeasurable).mpr inferInstance
  rw [hind.map_prod_eq_prod_map_map hη_meas.aemeasurable hw_meas.aemeasurable]
  exact hη.prod hw

private lemma isProbabilityMeasure_map_w0 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu : ℕ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    IsProbabilityMeasure (μ.map (w 0)) := by
  have := hnoise.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff (hnoise.measurable_w 0).aemeasurable).mpr
    inferInstance

private lemma isProbabilityMeasure_map_η0 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu : ℕ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    IsProbabilityMeasure (μ.map (η 0)) := by
  have := hnoise.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff (hnoise.measurable_η 0).aemeasurable).mpr
    inferInstance

private lemma isProbabilityMeasure_prod_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu : ℕ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    IsProbabilityMeasure ((μ.map (w 0)).prod (μ.map (η 0))) := by
  have := isProbabilityMeasure_map_w0 hnoise
  have := isProbabilityMeasure_map_η0 hnoise
  infer_instance

private lemma isSemiContinuous_prod_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu : ℕ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    ((μ.map (w 0)).prod (μ.map (η 0))).IsSemiContinuous volume := by
  have := isProbabilityMeasure_map_w0 hnoise
  have := isProbabilityMeasure_map_η0 hnoise
  exact (hnoise.isSemiContinuous_w 0).prod (hnoise.isSemiContinuous_η 0)

private lemma isClosed_hvz_zeroSet {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (hφ : HasRealAnalyticFeatures sys.φ) (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    IsClosed {wη | hvz sys v z wη = 0} :=
  isClosed_singleton.preimage (continuous_hvz sys hφ v z)

private lemma isClosed_nvzSet {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (hφ : HasRealAnalyticFeatures sys.φ) (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (w_max η_max : ℝ) :
    IsClosed (nvzSet sys v z w_max η_max) := by
  have heq : nvzSet sys v z w_max η_max =
      (compactInputSet nx w_max ×ˢ compactInputSet nu η_max) ∩ {wη | hvz sys v z wη = 0} := by
    ext wη
    simp [nvzSet_def, compactInputSet_def, and_assoc]
  rw [heq]
  exact ((isClosed_compactInputSet nx w_max).prod
    (isClosed_compactInputSet nu η_max)).inter (isClosed_hvz_zeroSet sys hφ v z)

/-- Under `HasRealAnalyticFeatures` and `SatisfiesNoiseAssumptions`, the joint step-noise law
assigns probability strictly less than $1$ to $\{h_{v,z} = 0\}$ for every unit vector $v$ and
state-action pair $z$. -/
theorem prod_noise_hvz_zeroSet_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    {v : EuclideanSpace ℝ (Fin nφ)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    ((μ.map (w 0)).prod (μ.map (η 0))) {wη | hvz sys v z wη = 0} < 1 := by
  have := isProbabilityMeasure_prod_noise hnoise
  exact Measure.isSemiContinuous_iff_lt_one.mp (isSemiContinuous_prod_noise hnoise) _
    (isClosed_hvz_zeroSet sys hφ v z).measurableSet
    (volume_hvz_zeroSet_eq_zero sys hφ hv z)

/-- Under `HasRealAnalyticFeatures` and `SatisfiesNoiseAssumptions`, the joint step-noise law
assigns probability strictly less than $1$ to $\mathcal{N}_{v,z}$ for every unit vector $v$ and
state-action pair $z$. -/
theorem prod_noise_nvzSet_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    {v : EuclideanSpace ℝ (Fin nφ)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    ((μ.map (w 0)).prod (μ.map (η 0))) (nvzSet sys v z w_max η_max) < 1 := by
  have := isProbabilityMeasure_prod_noise hnoise
  exact Measure.isSemiContinuous_iff_lt_one.mp (isSemiContinuous_prod_noise hnoise) _
    (isClosed_nvzSet sys hφ v z w_max η_max).measurableSet
    (volume_nvzSet_eq_zero sys hφ hv z w_max η_max)

private lemma ae_prod_noise_mem_compact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu : ℕ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    ∀ᵐ wη ∂((μ.map (w 0)).prod (μ.map (η 0))),
      wη ∈ compactInputSet nx w_max ×ˢ compactInputSet nu η_max := by
  have := isProbabilityMeasure_map_η0 hnoise
  have hs_meas : MeasurableSet (compactInputSet nx w_max ×ˢ compactInputSet nu η_max) :=
    ((isClosed_compactInputSet nx w_max).prod (isClosed_compactInputSet nu η_max)).measurableSet
  rw [Measure.ae_prod_mem_iff_ae_ae_mem hs_meas]
  have hw_ae : ∀ᵐ w' ∂(μ.map (w 0)), w' ∈ compactInputSet nx w_max :=
    (ae_map_iff (hnoise.measurable_w 0).aemeasurable
      (isClosed_compactInputSet nx w_max).measurableSet).mpr (hnoise.ae_norm_w_le 0)
  have hη_ae : ∀ᵐ η' ∂(μ.map (η 0)), η' ∈ compactInputSet nu η_max :=
    (ae_map_iff (hnoise.measurable_η 0).aemeasurable
      (isClosed_compactInputSet nu η_max).measurableSet).mpr (hnoise.ae_norm_η_le 0)
  exact hw_ae.mono fun _ hw' ↦ hη_ae.mono fun _ hη' ↦ ⟨hw', hη'⟩

private lemma norm_le_of_mem_compactInputSet {n : ℕ} {R : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ compactInputSet n R) : ‖u‖ ≤ Real.sqrt (n : ℝ) * max R 0 := by
  rw [EuclideanSpace.norm_eq]
  have hcoord : ∀ i : Fin n, ‖u.ofLp i‖ ^ 2 ≤ (max R 0) ^ 2 := fun i ↦
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm u.ofLp i).trans (hu.trans (le_max_left _ _))) 2
  have hsum : ∑ i : Fin n, ‖u.ofLp i‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * max R 0) ^ 2 := by
    calc ∑ i : Fin n, ‖u.ofLp i‖ ^ 2
        ≤ ∑ _ : Fin n, (max R 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * (max R 0) ^ 2 := by simp
      _ = (Real.sqrt (n : ℝ) * max R 0) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

private lemma memLp_hvz_prod_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (p : ℝ≥0∞) :
    MemLp (hvz sys v z) p ((μ.map (w 0)).prod (μ.map (η 0))) := by
  have := isProbabilityMeasure_prod_noise hnoise
  let D : Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :=
    compactInputSet nx w_max ×ˢ compactInputSet nu η_max
  have hD_comp : IsCompact D :=
    (isCompact_compactInputSet nx w_max).prod (isCompact_compactInputSet nu η_max)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ wη ∈ D, ‖hvz sys v z wη‖ ≤ C := by
    rcases D.eq_empty_or_nonempty with hD_empty | hne
    · exact ⟨0, by simp [hD_empty]⟩
    · obtain ⟨q, _, hmax⟩ :=
        hD_comp.exists_isMaxOn hne (continuous_norm.comp (continuous_hvz sys hφ v z)).continuousOn
      exact ⟨‖hvz sys v z q‖, fun wη hwη ↦ hmax hwη⟩
  exact MemLp.of_bound (continuous_hvz sys hφ v z).aestronglyMeasurable C
    ((ae_prod_noise_mem_compact hnoise).mono fun wη hwη ↦ hC wη hwη)

private lemma integrable_hvz_pow_prod_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (v : EuclideanSpace ℝ (Fin nφ))
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (k : ℕ) :
    Integrable (fun wη ↦ (hvz sys v z wη) ^ k) ((μ.map (w 0)).prod (μ.map (η 0))) := by
  have := isProbabilityMeasure_prod_noise hnoise
  let D : Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :=
    compactInputSet nx w_max ×ˢ compactInputSet nu η_max
  have hD_comp : IsCompact D :=
    (isCompact_compactInputSet nx w_max).prod (isCompact_compactInputSet nu η_max)
  have hcont : Continuous (fun wη ↦ (hvz sys v z wη) ^ k) := (continuous_hvz sys hφ v z).pow k
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ wη ∈ D, ‖(hvz sys v z wη) ^ k‖ ≤ C := by
    rcases D.eq_empty_or_nonempty with hD_empty | hne
    · exact ⟨0, by simp [hD_empty]⟩
    · obtain ⟨q, _, hmax⟩ := hD_comp.exists_isMaxOn hne (continuous_norm.comp hcont).continuousOn
      exact ⟨‖(hvz sys v z q) ^ k‖, fun wη hwη ↦ hmax hwη⟩
  exact Integrable.of_bound hcont.aestronglyMeasurable C
    ((ae_prod_noise_mem_compact hnoise).mono fun wη hwη ↦ hC wη hwη)

/-- Strict positivity of the one-step directional second moment
$\mathbb{E}[h_{v,z}(w, \eta)^2] > 0$ for every unit vector $v$ and state-action pair $z$. -/
theorem integral_hvz_sq_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    {v : EuclideanSpace ℝ (Fin nφ)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    0 < ∫ wη, (hvz sys v z wη) ^ 2 ∂((μ.map (w 0)).prod (μ.map (η 0))) := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
    (integrable_hvz_pow_prod_noise sys hφ hnoise v z 2)]
  have hsupp : Function.support (fun wη ↦ (hvz sys v z wη) ^ 2) =
      {wη | hvz sys v z wη = 0}ᶜ := by
    ext wη
    simp
  rw [hsupp]
  exact (isSemiContinuous_prod_noise hnoise).compl_pos
    (isClosed_hvz_zeroSet sys hφ v z).measurableSet
    (volume_hvz_zeroSet_eq_zero sys hφ hv z)

private lemma integral_hvz_pow_four_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    {v : EuclideanSpace ℝ (Fin nφ)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    0 < ∫ wη, (hvz sys v z wη) ^ 4 ∂((μ.map (w 0)).prod (μ.map (η 0))) := by
  have hnonneg : (0 : (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) → ℝ) ≤
      fun wη ↦ (hvz sys v z wη) ^ 4 := fun wη ↦ Even.pow_nonneg (by decide) (hvz sys v z wη)
  rw [integral_pos_iff_support_of_nonneg hnonneg
    (integrable_hvz_pow_prod_noise sys hφ hnoise v z 4)]
  have hsupp : Function.support (fun wη ↦ (hvz sys v z wη) ^ 4) =
      {wη | hvz sys v z wη = 0}ᶜ := by
    ext wη
    simp
  rw [hsupp]
  exact (isSemiContinuous_prod_noise hnoise).compl_pos
    (isClosed_hvz_zeroSet sys hφ v z).measurableSet
    (volume_hvz_zeroSet_eq_zero sys hφ hv z)

private lemma continuous_integral_drift_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    Continuous (fun q : EuclideanSpace ℝ (Fin nφ) × EuclideanSpace ℝ (Fin nx) ↦
      ∫ wη, ⟪q.1, sys.φ (q.2 + wη.1, wη.2)⟫_ℝ ^ 2 ∂((μ.map (w 0)).prod (μ.map (η 0)))) := by
  have := isProbabilityMeasure_prod_noise hnoise
  rw [continuous_iff_continuousAt]
  intro q₀
  let R₁ : ℝ := ‖q₀.2‖ + 1 + Real.sqrt (nx : ℝ) * max w_max 0
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_feature_norm_bound_on_compact hφ
    (isCompact_compactStateActionSet nx nu R₁ η_max)
  let B : ℝ := ((‖q₀.1‖ + 1) * M₂) ^ 2
  have hnhds : Metric.closedBall q₀.1 1 ×ˢ Metric.closedBall q₀.2 1 ∈ 𝓝 q₀ :=
    prod_mem_nhds (Metric.closedBall_mem_nhds q₀.1 zero_lt_one)
      (Metric.closedBall_mem_nhds q₀.2 zero_lt_one)
  refine continuousAt_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
  · refine Filter.Eventually.of_forall fun q ↦ ?_
    have hcont_wη : Continuous (fun wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
        ⟪q.1, sys.φ (q.2 + wη.1, wη.2)⟫_ℝ ^ 2) :=
      (((innerSL ℝ q.1).continuous.comp (hφ.continuous.comp
        ((continuous_const.add continuous_fst).prodMk continuous_snd))).pow 2)
    exact hcont_wη.aestronglyMeasurable
  · filter_upwards [hnhds] with q ⟨hq1_mem, hq2_mem⟩
    have hv_le : ‖q.1‖ ≤ ‖q₀.1‖ + 1 := by
      have h1 : dist q.1 q₀.1 ≤ 1 := Metric.mem_closedBall.mp hq1_mem
      have h2 := norm_sub_norm_le q.1 q₀.1
      rw [← dist_eq_norm] at h2
      linarith
    have hu_le : ‖q.2‖ ≤ ‖q₀.2‖ + 1 := by
      have h1 : dist q.2 q₀.2 ≤ 1 := Metric.mem_closedBall.mp hq2_mem
      have h2 := norm_sub_norm_le q.2 q₀.2
      rw [← dist_eq_norm] at h2
      linarith
    refine (ae_prod_noise_mem_compact hnoise).mono fun wη hwη ↦ ?_
    have hnext_mem : (q.2 + wη.1, wη.2) ∈ compactStateActionSet nx nu R₁ η_max := by
      refine ⟨?_, hwη.2⟩
      rw [mem_compactStateSet_iff]
      calc ‖q.2 + wη.1‖
          ≤ ‖q.2‖ + ‖wη.1‖ := norm_add_le _ _
        _ ≤ ‖q₀.2‖ + 1 + Real.sqrt (nx : ℝ) * max w_max 0 :=
            add_le_add hu_le (norm_le_of_mem_compactInputSet hwη.1)
    have habs : |⟪q.1, sys.φ (q.2 + wη.1, wη.2)⟫_ℝ| ≤ (‖q₀.1‖ + 1) * M₂ := by
      calc |⟪q.1, sys.φ (q.2 + wη.1, wη.2)⟫_ℝ|
          ≤ ‖q.1‖ * ‖sys.φ (q.2 + wη.1, wη.2)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖q₀.1‖ + 1) * M₂ :=
            mul_le_mul hv_le (hM₂ _ hnext_mem) (norm_nonneg _) (by positivity)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  · refine Filter.Eventually.of_forall fun wη ↦ ?_
    have hcont_q : Continuous (fun q : EuclideanSpace ℝ (Fin nφ) × EuclideanSpace ℝ (Fin nx) ↦
        ⟪q.1, sys.φ (q.2 + wη.1, wη.2)⟫_ℝ ^ 2) :=
      (continuous_inner.comp (continuous_fst.prodMk
        (hφ.continuous.comp ((continuous_snd.add continuous_const).prodMk
          continuous_const)))).pow 2
    exact hcont_q.continuousAt

/-- Joint continuity of $(v, z) \mapsto \mathbb{E}[h_{v,z}(w, \eta)^2]$ via dominated convergence
on the compact support of the step-noise law. -/
theorem continuous_integral_hvz_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    Continuous (fun p : EuclideanSpace ℝ (Fin nφ) ×
        (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) ↦
      ∫ wη, (hvz sys p.1 p.2 wη) ^ 2 ∂((μ.map (w 0)).prod (μ.map (η 0)))) := by
  have hlin : Continuous (fun z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      sys.Θ_star.toEuclideanLin (sys.φ z)) :=
    sys.Θ_star.toEuclideanLin.continuous_of_finiteDimensional.comp hφ.continuous
  exact ((continuous_integral_drift_sq sys hφ hnoise).comp
    (continuous_fst.prodMk (hlin.comp continuous_snd))).congr
    fun p ↦ by simp only [Function.comp_apply, hvz_apply]

/-- When $n_\phi > 0$ and $\mathcal{Z}$ is nonempty and compact, the directional second moment
$\mathbb{E}[h_{v,z}(w, \eta)^2]$ achieves a strictly positive uniform lower bound over
$\|v\|_2 = 1$ and $z \in \mathcal{Z}$. -/
theorem exists_pos_inf_integral_hvz_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (hnφ : 0 < nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    {Z : Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))}
    (hZ_ne : Z.Nonempty) (hZ_comp : IsCompact Z) :
    ∃ m₂ : ℝ, 0 < m₂ ∧ ∀ (v : EuclideanSpace ℝ (Fin nφ)), ‖v‖ = 1 → ∀ z ∈ Z,
      m₂ ≤ ∫ wη, (hvz sys v z wη) ^ 2 ∂((μ.map (w 0)).prod (μ.map (η 0))) := by
  have hlin : Continuous (fun z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      sys.Θ_star.toEuclideanLin (sys.φ z)) :=
    sys.Θ_star.toEuclideanLin.continuous_of_finiteDimensional.comp hφ.continuous
  let S : Set (EuclideanSpace ℝ (Fin nφ)) := Metric.sphere 0 1
  let Ku : Set (EuclideanSpace ℝ (Fin nx)) :=
    (fun z ↦ sys.Θ_star.toEuclideanLin (sys.φ z)) '' Z
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hnφ⟩ 1, by simp [S]⟩
  have hKu_ne : Ku.Nonempty := hZ_ne.image _
  have hSKu_comp : IsCompact (S ×ˢ Ku) :=
    (isCompact_sphere 0 1).prod (hZ_comp.image hlin)
  obtain ⟨⟨v₀, u₀⟩, ⟨hv₀, z₀, _, rfl⟩, hmin⟩ :=
    hSKu_comp.exists_isMinOn (hS_ne.prod hKu_ne)
      (continuous_integral_drift_sq sys hφ hnoise).continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀
  refine ⟨∫ wη, (hvz sys v₀ z₀ wη) ^ 2 ∂((μ.map (w 0)).prod (μ.map (η 0))),
    integral_hvz_sq_pos sys hφ hnoise hv₀_norm z₀, fun v hv z hz ↦ ?_⟩
  have hmem : (v, sys.Θ_star.toEuclideanLin (sys.φ z)) ∈ S ×ˢ Ku :=
    ⟨by simpa [S] using hv, Set.mem_image_of_mem _ hz⟩
  have hle := isMinOn_iff.mp hmin _ hmem
  simpa only [hvz_apply] using hle

end RealAnalyticAndSemiContinuous

/-! ### 4. Open-Loop Block-Martingale Small-Ball Theorem -/

section OpenLoopBMSB

private lemma continuous_fstDisturbance {nu nx : ℕ} :
    Continuous (@fstDisturbance nu nx) := by
  have heq : (@fstDisturbance nu nx) =
      fun d ↦ WithLp.toLp 2 (fun i : Fin nu ↦ (EuclideanSpace.proj (Fin.castAdd nx i)) d) :=
    funext fstDisturbance_def
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (Fin.castAdd nx i)).continuous)

private lemma continuous_sndDisturbance {nu nx : ℕ} :
    Continuous (@sndDisturbance nu nx) := by
  have heq : (@sndDisturbance nu nx) =
      fun d ↦ WithLp.toLp 2 (fun j : Fin nx ↦ (EuclideanSpace.proj (Fin.natAdd nu j)) d) :=
    funext sndDisturbance_def
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (EuclideanSpace.proj (Fin.natAdd nu j)).continuous)

private lemma continuous_packNoise {nx nu : ℕ} :
    Continuous (fun wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      combineDisturbance wη.2 wη.1) := by
  have heq : (fun wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      combineDisturbance wη.2 wη.1) =
      fun wη ↦ WithLp.toLp 2 (Fin.append wη.2.ofLp wη.1.ofLp) := by
    ext wη k
    simp [combineDisturbance_def]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Fin.append_left]
    exact (EuclideanSpace.proj i).continuous.comp continuous_snd
  · simp only [Fin.append_right]
    exact (EuclideanSpace.proj j).continuous.comp continuous_fst

private lemma measurable_drift_sysFiltration {Ω : Type*} [MeasurableSpace Ω]
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (hφ : HasRealAnalyticFeatures sys.φ)
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    let x := fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k
    Measurable[sysFiltration x w η t]
      (fun ω ↦ sys.Θ_star.toEuclideanLin (sys.φ (x t ω, η t ω))) := by
  intro x
  exact (sys.Θ_star.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    hφ.measurable).comp
    (stronglyMeasurable_openLoopStateAction sys hφ.measurable hnoise t).measurable

private lemma condExp_drift_packNoise_ae_eq {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (hφ : HasRealAnalyticFeatures sys.φ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ)
    {F : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (nu + nx)) → ℝ}
    (hF : StronglyMeasurable F)
    (hint : Integrable (fun ω ↦ F (sys.Θ_star.toEuclideanLin
      (sys.φ (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t, η t ω)),
      combineDisturbance (η (t + 1) ω) (w t ω))) μ) :
    let x := fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k
    μ[fun ω ↦ F (sys.Θ_star.toEuclideanLin (sys.φ (x t ω, η t ω)),
        combineDisturbance (η (t + 1) ω) (w t ω)) | sysFiltration x w η t] =ᵐ[μ]
      fun ω ↦ ∫ wη, F (sys.Θ_star.toEuclideanLin (sys.φ (x t ω, η t ω)),
        combineDisturbance wη.2 wη.1) ∂((μ.map (w 0)).prod (μ.map (η 0))) := by
  intro x
  have := hnoise.isProbabilityMeasure
  let ℱ := sysFiltration x w η
  let U : Ω → EuclideanSpace ℝ (Fin nx) :=
    fun ω ↦ sys.Θ_star.toEuclideanLin (sys.φ (x t ω, η t ω))
  let Dstep : Ω → EuclideanSpace ℝ (Fin (nu + nx)) :=
    fun ω ↦ combineDisturbance (η (t + 1) ω) (w t ω)
  have hU : Measurable[ℱ t] U := measurable_drift_sysFiltration sys hφ hnoise t
  have hstep_meas : Measurable (fun ω ↦ (w t ω, η (t + 1) ω)) :=
    (hnoise.measurable_w t).prodMk (hnoise.measurable_η (t + 1))
  have hpack_meas : Measurable (fun wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      combineDisturbance wη.2 wη.1) := continuous_packNoise.measurable
  have hDstep : Measurable Dstep := hpack_meas.comp hstep_meas
  have hindep_D : ProbabilityTheory.Indep
      (MeasurableSpace.comap Dstep inferInstance) (ℱ t) μ := by
    refine ProbabilityTheory.indep_of_indep_of_le_left
      (indep_step_noise_sysFiltration sys hφ.measurable hnoise t) ?_
    have hp : Measurable[MeasurableSpace.comap (fun ω ↦ (w t ω, η (t + 1) ω)) inferInstance]
        (fun ω ↦ (w t ω, η (t + 1) ω)) := Measurable.of_comap_le le_rfl
    exact (hpack_meas.comp hp).comap_le
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (mΩ := m₀) (mα := inferInstance) (mβ := inferInstance)
    (ℱ.le t) hU hDstep hindep_D hF hint
  have hmap_D : μ.map Dstep =
      ((μ.map (w 0)).prod (μ.map (η 0))).map
        (fun wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
          combineDisturbance wη.2 wη.1) := by
    have hcomp : Dstep = (fun wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
        combineDisturbance wη.2 wη.1) ∘ fun ω ↦ (w t ω, η (t + 1) ω) := rfl
    rw [hcomp, ← Measure.map_map hpack_meas hstep_meas, map_step_noise_eq_prod hnoise t]
  refine hce.mono fun ω hω ↦ ?_
  rw [hω, hmap_D]
  have hslice_sm : StronglyMeasurable (fun d : EuclideanSpace ℝ (Fin (nu + nx)) ↦ F (U ω, d)) :=
    hF.comp_measurable (measurable_const.prodMk measurable_id)
  exact integral_map hpack_meas.aemeasurable hslice_sm.aestronglyMeasurable

/-- Uniform positive lower bound on the conditional directional second moment
$\mathbb{E}[\langle v, \phi(z_{t+1}) \rangle^2 \mid \mathcal{F}_t]$ along open-loop trajectories
when $n_\phi > 0$. -/
theorem exists_condExp_feature_sq_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (hnφ : 0 < nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ m₂ : ℝ, 0 < m₂ ∧ ∀ (t : ℕ) (v : EuclideanSpace ℝ (Fin nφ)), ‖v‖ = 1 →
      ∀ᵐ ω ∂μ, m₂ ≤
        (μ[fun ω' ↦ ⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ ^ 2 |
          sysFiltration x w η t]) ω := by
  intro x
  have := hnoise.isProbabilityMeasure
  obtain ⟨Z, h0Z, hZ_comp, hae_Z⟩ := exists_compact_stateAction_set sys hnoise hliss
  obtain ⟨φ_max, _, hφ_le⟩ := exists_feature_norm_bound_on_compact hφ hZ_comp
  have hae_φ : ∀ᵐ ω ∂μ, ∀ t : ℕ, ‖sys.φ (x t ω, η t ω)‖ ≤ φ_max :=
    hae_Z.mono fun ω hω t ↦ by
      simpa only [LPNSystem.openLoopStateAction_apply] using hφ_le _ (hω t)
  obtain ⟨m₂, hm₂_pos, hm₂_le⟩ :=
    exists_pos_inf_integral_hvz_sq sys hnφ hφ hnoise ⟨0, h0Z⟩ hZ_comp
  refine ⟨m₂, hm₂_pos, fun t v hv ↦ ?_⟩
  let ℱ := sysFiltration x w η
  let F₂ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (nu + nx)) → ℝ :=
    fun p ↦ ⟪v, sys.φ (p.1 + sndDisturbance p.2, fstDisturbance p.2)⟫_ℝ ^ 2
  have hF₂_cont : Continuous F₂ :=
    (((innerSL ℝ v).continuous.comp (hφ.continuous.comp
      ((continuous_fst.add (continuous_sndDisturbance.comp continuous_snd)).prodMk
        (continuous_fstDisturbance.comp continuous_snd)))).pow 2)
  have hF₂_eq : (fun ω' ↦ F₂ (sys.Θ_star.toEuclideanLin (sys.φ (x t ω', η t ω')),
        combineDisturbance (η (t + 1) ω') (w t ω'))) =
      fun ω' ↦ ⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ ^ 2 := by
    ext ω'
    simp [F₂, x, LPNSystem.openLoopTrajectory_succ, LPNSystem.step_apply]
  have hmeas_rhs : Measurable (fun ω' ↦ ⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ ^ 2) := by
    have hx1 : Measurable (fun ω' ↦ (x (t + 1) ω', η (t + 1) ω')) :=
      (stronglyMeasurable_openLoopStateAction sys hφ.measurable hnoise (t + 1)).measurable.mono
        (ℱ.le (t + 1)) le_rfl
    exact (((innerSL ℝ v).continuous.measurable.comp (hφ.measurable.comp hx1)).pow_const 2)
  have hF₂_int : Integrable (fun ω' ↦ F₂ (sys.Θ_star.toEuclideanLin (sys.φ (x t ω', η t ω')),
      combineDisturbance (η (t + 1) ω') (w t ω'))) μ := by
    rw [hF₂_eq]
    refine Integrable.of_bound hmeas_rhs.aestronglyMeasurable (φ_max ^ 2)
      (hae_φ.mono fun ω' hω' ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs : |⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ| ≤ φ_max := by
      calc |⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ|
          ≤ ‖v‖ * ‖sys.φ (x (t + 1) ω', η (t + 1) ω')‖ := abs_real_inner_le_norm _ _
        _ = ‖sys.φ (x (t + 1) ω', η (t + 1) ω')‖ := by rw [hv, one_mul]
        _ ≤ φ_max := hω' (t + 1)
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hce := condExp_drift_packNoise_ae_eq sys hφ hnoise t hF₂_cont.stronglyMeasurable hF₂_int
  rw [← hF₂_eq]
  filter_upwards [hce, hae_Z] with ω hce_ω hZ_ω
  rw [hce_ω]
  have hfun : (fun wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      F₂ (sys.Θ_star.toEuclideanLin (sys.φ (x t ω, η t ω)), combineDisturbance wη.2 wη.1)) =
      fun wη ↦ (hvz sys v (x t ω, η t ω) wη) ^ 2 := by
    ext wη
    simp [F₂, hvz_apply]
  rw [hfun]
  exact hm₂_le v hv (x t ω, η t ω)
    (by simpa only [x, LPNSystem.openLoopStateAction_apply] using hZ_ω t)

/-- Conditional directional fourth-moment upper bound
$\mathbb{E}[\langle v, \phi(z_{t+1}) \rangle^4 \mid \mathcal{F}_t] \le \phi_{\max}^4$ along
open-loop trajectories. -/
theorem condExp_feature_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max φ_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hae_φ : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      ‖sys.φ (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t, η t ω)‖ ≤ φ_max)
    (t : ℕ) {v : EuclideanSpace ℝ (Fin nφ)} (hv : ‖v‖ = 1) :
    let x := fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k
    ∀ᵐ ω ∂μ,
      (μ[fun ω' ↦ ⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ ^ 4 |
        sysFiltration x w η t]) ω ≤ φ_max ^ 4 := by
  intro x
  have := hnoise.isProbabilityMeasure
  let ℱ := sysFiltration x w η
  have hmeas : Measurable (fun ω' ↦ ⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ ^ 4) := by
    have hx1 : Measurable (fun ω' ↦ (x (t + 1) ω', η (t + 1) ω')) :=
      (stronglyMeasurable_openLoopStateAction sys hφ.measurable hnoise (t + 1)).measurable.mono
        (ℱ.le (t + 1)) le_rfl
    exact (((innerSL ℝ v).continuous.measurable.comp (hφ.measurable.comp hx1)).pow_const 4)
  have hae_le : ∀ᵐ ω' ∂μ, ⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ ^ 4 ≤ φ_max ^ 4 := by
    refine hae_φ.mono fun ω' hω' ↦ ?_
    rw [← Even.pow_abs (by decide : Even 4)]
    have habs : |⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ| ≤ φ_max := by
      calc |⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ|
          ≤ ‖v‖ * ‖sys.φ (x (t + 1) ω', η (t + 1) ω')‖ := abs_real_inner_le_norm _ _
        _ = ‖sys.φ (x (t + 1) ω', η (t + 1) ω')‖ := by rw [hv, one_mul]
        _ ≤ φ_max := hω' (t + 1)
    exact pow_le_pow_left₀ (abs_nonneg _) habs 4
  have hint : Integrable (fun ω' ↦ ⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ ^ 4) μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (φ_max ^ 4) (hae_le.mono fun ω' hω' ↦ ?_)
    rwa [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)]
  filter_upwards [condExp_mono hint (integrable_const _) hae_le] with ω hω
  rwa [condExp_const (ℱ.le t)] at hω

private lemma ae_fiber_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max φ_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hae_φ : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      ‖sys.φ (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t, η t ω)‖ ≤ φ_max)
    (t : ℕ) {v : EuclideanSpace ℝ (Fin nφ)} (hv : ‖v‖ = 1) :
    let x := fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k
    ∀ᵐ ω ∂μ, ∫ wη, (hvz sys v (x t ω, η t ω) wη) ^ 4 ∂((μ.map (w 0)).prod (μ.map (η 0))) ≤
      φ_max ^ 4 := by
  intro x
  have := hnoise.isProbabilityMeasure
  let ℱ := sysFiltration x w η
  let F₄ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (nu + nx)) → ℝ :=
    fun p ↦ ⟪v, sys.φ (p.1 + sndDisturbance p.2, fstDisturbance p.2)⟫_ℝ ^ 4
  have hF₄_cont : Continuous F₄ :=
    (((innerSL ℝ v).continuous.comp (hφ.continuous.comp
      ((continuous_fst.add (continuous_sndDisturbance.comp continuous_snd)).prodMk
        (continuous_fstDisturbance.comp continuous_snd)))).pow 4)
  have hF₄_eq : (fun ω ↦ F₄ (sys.Θ_star.toEuclideanLin (sys.φ (x t ω, η t ω)),
        combineDisturbance (η (t + 1) ω) (w t ω))) =
      fun ω ↦ ⟪v, sys.φ (x (t + 1) ω, η (t + 1) ω)⟫_ℝ ^ 4 := by
    ext ω
    simp [F₄, x, LPNSystem.openLoopTrajectory_succ, LPNSystem.step_apply]
  have hmeas_rhs : Measurable (fun ω' ↦ ⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ ^ 4) := by
    have hx1 : Measurable (fun ω' ↦ (x (t + 1) ω', η (t + 1) ω')) :=
      (stronglyMeasurable_openLoopStateAction sys hφ.measurable hnoise (t + 1)).measurable.mono
        (ℱ.le (t + 1)) le_rfl
    exact (((innerSL ℝ v).continuous.measurable.comp (hφ.measurable.comp hx1)).pow_const 4)
  have hF₄_int : Integrable (fun ω ↦ F₄ (sys.Θ_star.toEuclideanLin (sys.φ (x t ω, η t ω)),
      combineDisturbance (η (t + 1) ω) (w t ω))) μ := by
    rw [hF₄_eq]
    refine Integrable.of_bound hmeas_rhs.aestronglyMeasurable (φ_max ^ 4)
      (hae_φ.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _), ← Even.pow_abs (by decide : Even 4)]
    have habs : |⟪v, sys.φ (x (t + 1) ω, η (t + 1) ω)⟫_ℝ| ≤ φ_max := by
      calc |⟪v, sys.φ (x (t + 1) ω, η (t + 1) ω)⟫_ℝ|
          ≤ ‖v‖ * ‖sys.φ (x (t + 1) ω, η (t + 1) ω)‖ := abs_real_inner_le_norm _ _
        _ = ‖sys.φ (x (t + 1) ω, η (t + 1) ω)‖ := by rw [hv, one_mul]
        _ ≤ φ_max := hω (t + 1)
    exact pow_le_pow_left₀ (abs_nonneg _) habs 4
  have hce_eq := condExp_drift_packNoise_ae_eq sys hφ hnoise t hF₄_cont.stronglyMeasurable hF₄_int
  have hce_le : ∀ᵐ ω ∂μ,
      (μ[fun ω' ↦ ⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ ^ 4 | ℱ t]) ω ≤ φ_max ^ 4 :=
    condExp_feature_pow_four_le sys hφ hnoise hae_φ t hv
  rw [← hF₄_eq] at hce_le
  filter_upwards [hce_eq, hce_le] with ω h1 h2
  have hfun : (fun wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      F₄ (sys.Θ_star.toEuclideanLin (sys.φ (x t ω, η t ω)), combineDisturbance wη.2 wη.1)) =
      fun wη ↦ (hvz sys v (x t ω, η t ω) wη) ^ 4 := by
    ext wη
    simp [F₄, hvz_apply]
  rw [hfun] at h1
  exact h1.symm.trans_le h2

/-- Under `HasRealAnalyticFeatures`, `SatisfiesNoiseAssumptions`, and `SatisfiesOpenLoopLISS`,
there exist horizon-independent constants $s_\phi > 0$ and $0 < p_\phi < 1$ such that the
open-loop feature process $\{\phi(x_t, \eta_t)\}_{t \ge 0}$ satisfies the
$(1, s_\phi^2 I_{n_\phi}, p_\phi)$-block martingale small-ball condition with respect to
`sysFiltration x w η`. -/
theorem lpn_openLoop_bmsb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (s_φ p_φ : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧
      ProbabilityTheory.IsBlockMartingaleSmallBall
        (fun t ω ↦ sys.φ (x t ω, η t ω))
        (sysFiltration x w η) μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ := by
  intro x
  have := hnoise.isProbabilityMeasure
  have := isProbabilityMeasure_prod_noise hnoise
  rcases Nat.eq_zero_or_pos nφ with rfl | hnφ
  · refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, ?_⟩
    rw [isBlockMartingaleSmallBall_one_smul_one_iff zero_lt_one]
    refine ⟨by norm_num, by norm_num,
      stronglyAdapted_openLoopFeature sys hφ.measurable hnoise, fun _ v hv ↦ ?_⟩
    rw [Subsingleton.elim v 0, norm_zero] at hv
    exact False.elim (zero_ne_one hv)
  · obtain ⟨Z, h0Z, hZ_comp, hae_Z⟩ := exists_compact_stateAction_set sys hnoise hliss
    obtain ⟨φ_max, _, hφ_le⟩ := exists_feature_norm_bound_on_compact hφ hZ_comp
    have hae_φ : ∀ᵐ ω ∂μ, ∀ t : ℕ, ‖sys.φ (x t ω, η t ω)‖ ≤ φ_max :=
      hae_Z.mono fun ω hω t ↦ by
        simpa only [LPNSystem.openLoopStateAction_apply] using hφ_le _ (hω t)
    obtain ⟨m₂, hm₂_pos, hm₂_le⟩ :=
      exists_pos_inf_integral_hvz_sq sys hnφ hφ hnoise ⟨0, h0Z⟩ hZ_comp
    let ν := (μ.map (w 0)).prod (μ.map (η 0))
    let v₁ : EuclideanSpace ℝ (Fin nφ) := EuclideanSpace.single ⟨0, hnφ⟩ 1
    have hv₁ : ‖v₁‖ = 1 := by simp [v₁]
    have hae_witness : ∀ᵐ ω ∂μ,
        (x 0 ω, η 0 ω) ∈ Z ∧
          ∫ wη, (hvz sys v₁ (x 0 ω, η 0 ω) wη) ^ 4 ∂ν ≤ φ_max ^ 4 := by
      filter_upwards [hae_Z, ae_fiber_fourth_moment_le sys hφ hnoise hae_φ 0 hv₁]
        with ω hω1 hω2
      exact ⟨by simpa [x, LPNSystem.openLoopStateAction_apply] using hω1 0, hω2⟩
    obtain ⟨ω₀, hZ₀, hE4_le₀⟩ := hae_witness.exists
    have hE2_pos₀ : 0 < ∫ wη, (hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη) ^ 2 ∂ν :=
      integral_hvz_sq_pos sys hφ hnoise hv₁ _
    have hE4_pos₀ : 0 < ∫ wη, (hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη) ^ 4 ∂ν :=
      integral_hvz_pow_four_pos sys hφ hnoise hv₁ _
    have hφ4_pos : 0 < φ_max ^ 4 := hE4_pos₀.trans_le hE4_le₀
    have hratio_le_one : m₂ ^ 2 / φ_max ^ 4 ≤ 1 := by
      have hpz0 := ProbabilityTheory.paleyZygmund_abs_ge_sqrt_le
        (memLp_hvz_prod_noise sys hφ hnoise v₁ (x 0 ω₀, η 0 ω₀) 4)
        le_rfl zero_lt_one hE2_pos₀
      have hprob_le : ν.real {wη | 0 * Real.sqrt
          (∫ wη', (hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη') ^ 2 ∂ν) ≤
            |hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη|} ≤ 1 := measureReal_le_one
      have h1 : (∫ wη, (hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη) ^ 2 ∂ν) ^ 2 /
          (∫ wη, (hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη) ^ 4 ∂ν) ≤ 1 := by
        simpa using hpz0.trans hprob_le
      have hm₂_sq_le : m₂ ^ 2 ≤ (∫ wη, (hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη) ^ 2 ∂ν) ^ 2 :=
        pow_le_pow_left₀ hm₂_pos.le (hm₂_le v₁ hv₁ _ hZ₀) 2
      calc m₂ ^ 2 / φ_max ^ 4
          ≤ (∫ wη, (hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη) ^ 2 ∂ν) ^ 2 / φ_max ^ 4 :=
            div_le_div_of_nonneg_right hm₂_sq_le hφ4_pos.le
        _ ≤ (∫ wη, (hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη) ^ 2 ∂ν) ^ 2 /
            (∫ wη, (hvz sys v₁ (x 0 ω₀, η 0 ω₀) wη) ^ 4 ∂ν) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hE4_pos₀ hE4_le₀
        _ ≤ 1 := h1
    let s_φ : ℝ := (1 / 2 : ℝ) * Real.sqrt m₂
    let p_φ : ℝ := (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * (m₂ ^ 2 / φ_max ^ 4)
    have hs_pos : 0 < s_φ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hm₂_pos)
    have hp_pos : 0 < p_φ := mul_pos (by norm_num) (div_pos (sq_pos_of_pos hm₂_pos) hφ4_pos)
    have hp_lt_one : p_φ < 1 := by
      dsimp [p_φ]
      nlinarith
    refine ⟨s_φ, p_φ, hs_pos, hp_pos, hp_lt_one, ?_⟩
    rw [isBlockMartingaleSmallBall_one_smul_one_iff hs_pos]
    refine ⟨hp_pos, hp_lt_one,
      stronglyAdapted_openLoopFeature sys hφ.measurable hnoise, fun t v hv ↦ ?_⟩
    let ℱ := sysFiltration x w η
    let Ev : Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (nu + nx))) :=
      {p | s_φ ≤ |⟪v, sys.φ (p.1 + sndDisturbance p.2, fstDisturbance p.2)⟫_ℝ|}
    have hEv_meas : MeasurableSet Ev := by
      have hcont : Continuous
          (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (nu + nx)) ↦
            |⟪v, sys.φ (p.1 + sndDisturbance p.2, fstDisturbance p.2)⟫_ℝ|) :=
        continuous_abs.comp ((innerSL ℝ v).continuous.comp (hφ.continuous.comp
          ((continuous_fst.add (continuous_sndDisturbance.comp continuous_snd)).prodMk
            (continuous_fstDisturbance.comp continuous_snd))))
      exact (isClosed_le continuous_const hcont).measurableSet
    let f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (nu + nx)) → ℝ :=
      Set.indicator Ev (fun _ ↦ (1 : ℝ))
    have hf_sm : StronglyMeasurable f := stronglyMeasurable_const.indicator hEv_meas
    have hf_comp_eq : (fun ω' ↦ f (sys.Θ_star.toEuclideanLin (sys.φ (x t ω', η t ω')),
          combineDisturbance (η (t + 1) ω') (w t ω'))) =
        Set.indicator {ω' | s_φ ≤ |⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ|}
          (fun _ ↦ (1 : ℝ)) := by
      ext ω'
      simp [f, Ev, x, Set.indicator, LPNSystem.openLoopTrajectory_succ, LPNSystem.step_apply]
    have hf_int : Integrable (fun ω' ↦ f (sys.Θ_star.toEuclideanLin (sys.φ (x t ω', η t ω')),
        combineDisturbance (η (t + 1) ω') (w t ω'))) μ := by
      have hx1 : Measurable (fun ω' ↦ (x (t + 1) ω', η (t + 1) ω')) :=
        (stronglyMeasurable_openLoopStateAction sys hφ.measurable hnoise (t + 1)).measurable.mono
          (ℱ.le (t + 1)) le_rfl
      have hset_m : MeasurableSet {ω' | s_φ ≤ |⟪v, sys.φ (x (t + 1) ω', η (t + 1) ω')⟫_ℝ|} :=
        (isClosed_le continuous_const
          (continuous_abs.comp ((innerSL ℝ v).continuous.comp hφ.continuous))).measurableSet
          |>.preimage hx1
      rw [hf_comp_eq]
      exact (integrable_const (1 : ℝ)).indicator hset_m
    have hce := condExp_drift_packNoise_ae_eq sys hφ hnoise t hf_sm hf_int
    rw [← hf_comp_eq]
    filter_upwards [hce, hae_Z, ae_fiber_fourth_moment_le sys hφ hnoise hae_φ t hv]
      with ω hce_ω hZ_ω hE4_ω
    rw [hce_ω]
    let zω : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) := (x t ω, η t ω)
    have hz_mem : zω ∈ Z := by
      simpa only [zω, x, LPNSystem.openLoopStateAction_apply] using hZ_ω t
    have hslice_meas : MeasurableSet {wη | s_φ ≤ |hvz sys v zω wη|} :=
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_hvz sys hφ v zω))).measurableSet
    have hint_eq : (∫ wη, f (sys.Θ_star.toEuclideanLin (sys.φ zω),
          combineDisturbance wη.2 wη.1) ∂ν) =
        ν.real {wη | s_φ ≤ |hvz sys v zω wη|} := by
      have hfun : (fun wη : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
          f (sys.Θ_star.toEuclideanLin (sys.φ zω), combineDisturbance wη.2 wη.1)) =
          Set.indicator {wη | s_φ ≤ |hvz sys v zω wη|} 1 := by
        ext wη
        simp [f, Ev, zω, hvz_apply, Set.indicator]
      rw [hfun, integral_indicator_one hslice_meas]
    change p_φ ≤ ∫ wη, f (sys.Θ_star.toEuclideanLin (sys.φ zω), combineDisturbance wη.2 wη.1) ∂ν
    rw [hint_eq]
    have hE2_pos : 0 < ∫ wη, (hvz sys v zω wη) ^ 2 ∂ν :=
      integral_hvz_sq_pos sys hφ hnoise hv zω
    have hE4_pos : 0 < ∫ wη, (hvz sys v zω wη) ^ 4 ∂ν :=
      integral_hvz_pow_four_pos sys hφ hnoise hv zω
    have hm₂_ω : m₂ ≤ ∫ wη, (hvz sys v zω wη) ^ 2 ∂ν := hm₂_le v hv zω hz_mem
    have hpz := ProbabilityTheory.paleyZygmund_abs_ge_sqrt_le
      (memLp_hvz_prod_noise sys hφ hnoise v zω 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hE2_pos
    have hmono_prob : ν.real {wη | (1 / 2 : ℝ) *
        Real.sqrt (∫ wη', (hvz sys v zω wη') ^ 2 ∂ν) ≤ |hvz sys v zω wη|} ≤
          ν.real {wη | s_φ ≤ |hvz sys v zω wη|} := by
      refine measureReal_mono fun wη hwη ↦ ?_
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm₂_ω) (by norm_num)).trans hwη
    have hratio : m₂ ^ 2 / φ_max ^ 4 ≤
        (∫ wη, (hvz sys v zω wη) ^ 2 ∂ν) ^ 2 /
          (∫ wη, (hvz sys v zω wη) ^ 4 ∂ν) := by
      calc m₂ ^ 2 / φ_max ^ 4
          ≤ (∫ wη, (hvz sys v zω wη) ^ 2 ∂ν) ^ 2 / φ_max ^ 4 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hm₂_pos.le hm₂_ω 2) hφ4_pos.le
        _ ≤ (∫ wη, (hvz sys v zω wη) ^ 2 ∂ν) ^ 2 /
            (∫ wη, (hvz sys v zω wη) ^ 4 ∂ν) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hE4_pos hE4_ω
    calc p_φ
        = (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * (m₂ ^ 2 / φ_max ^ 4) := rfl
      _ ≤ (1 - (1 / 2 : ℝ) ^ 2) ^ 2 *
          ((∫ wη, (hvz sys v zω wη) ^ 2 ∂ν) ^ 2 /
            (∫ wη, (hvz sys v zω wη) ^ 4 ∂ν)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (1 - (1 / 2 : ℝ) ^ 2) ^ 2 *
          (∫ wη, (hvz sys v zω wη) ^ 2 ∂ν) ^ 2 /
            (∫ wη, (hvz sys v zω wη) ^ 4 ∂ν) := by rw [mul_div_assoc]
      _ ≤ ν.real {wη | (1 / 2 : ℝ) *
          Real.sqrt (∫ wη', (hvz sys v zω wη') ^ 2 ∂ν) ≤ |hvz sys v zω wη|} := hpz
      _ ≤ ν.real {wη | s_φ ≤ |hvz sys v zω wη|} := hmono_prob

end OpenLoopBMSB

end Papers.arxiv_2608_29908
