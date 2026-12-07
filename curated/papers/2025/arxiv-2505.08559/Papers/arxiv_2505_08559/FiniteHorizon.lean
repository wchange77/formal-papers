module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Fochesato, Han Wang, Antonis
   Papachristodoulou, Paul Goulart, "Synthesis of safety certificates for discrete-time
   uncertain systems via convex optimization", arXiv:2505.08559,
   https://arxiv.org/abs/2505.08559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08559.Setup
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Matrix.PosDef

/-!
# Finite-Horizon Stochastic Safety Synthesis (`arXiv:2505.08559` §3.2, App. A.2–A.4)

Formalizes finite-horizon probabilistic safety certification for linear discrete-time systems
with unbounded sub-Gaussian disturbances from Fochesato–Wang–Papachristodoulou–Goulart
(`arXiv:2505.08559`):

- **Stochastic CBF & stopped supermartingale (§3.2, App. A.2)**: `SatisfiesStochasticCBF`,
  quadratic-form equivalence `satisfiesStochasticCBF_iff_condExp_quadForm_le`, automatic `L^p`
  moments and quadratic integrability under linear feedback (`memLp_closedLoopTraj_linearFeedback`,
  `integrable_quadForm_closedLoopTraj_linearFeedback`), stopped supermartingale `zetaProcess`, and
  supermartingale certification (`supermartingale_zetaProcess`,
  `supermartingale_zetaProcess_of_sub_le`).
- **Ville safety bound & geometric design (§3.2, App. A.3)**: `villeThreshold`,
  `villeThresholdInf`, `prob_closedLoopTraj_in_ellipsoid_ge`, `exitBoundAlpha1`,
  `exitBoundAlpha2`, monotonicity (`antitoneOn_exitBoundAlpha1`, `monotoneOn_exitBoundAlpha2`), and
  optimal `η★` evaluations.
- **Repaired finite-horizon SDP & big-M risk budgeting (§3.2, App. A.4)**: `IsFinHorizonFeasible`,
  conditional expectation identity under `IsDisturbanceLaw`,
  `satisfiesStochasticCBF_of_isFinHorizonFeasible`, `finHorizonAlphaBound`,
  `finHorizon_convex_design`, `finHorizon_convex_design_opt`, `IsBigMFeasible`,
  `isFinHorizonSafe_of_isBigMFeasible`, and `exists_isBigMFeasible_of_finHorizonOptAlpha_le`.

## Main declarations

- `Papers.arxiv_2505_08559.SatisfiesStochasticCBF`,
  `Papers.arxiv_2505_08559.satisfiesStochasticCBF_iff_condExp_quadForm_le`,
  `Papers.arxiv_2505_08559.memLp_closedLoopTraj_linearFeedback`,
  `Papers.arxiv_2505_08559.integrable_quadForm_closedLoopTraj_linearFeedback`,
  `Papers.arxiv_2505_08559.zetaProcess`,
  `Papers.arxiv_2505_08559.supermartingale_zetaProcess`,
  `Papers.arxiv_2505_08559.supermartingale_zetaProcess_of_sub_le`.
- `Papers.arxiv_2505_08559.villeThreshold`, `Papers.arxiv_2505_08559.villeThresholdInf`,
  `Papers.arxiv_2505_08559.prob_closedLoopTraj_in_ellipsoid_ge`,
  `Papers.arxiv_2505_08559.exitBoundAlpha1`, `Papers.arxiv_2505_08559.exitBoundAlpha2`,
  `Papers.arxiv_2505_08559.antitoneOn_exitBoundAlpha1`,
  `Papers.arxiv_2505_08559.monotoneOn_exitBoundAlpha2`,
  `Papers.arxiv_2505_08559.finHorizonAlphaBound`,
  `Papers.arxiv_2505_08559.prob_closedLoopTraj_in_ellipsoid_ge_geom`.
- `Papers.arxiv_2505_08559.IsFinHorizonFeasible`,
  `Papers.arxiv_2505_08559.convex_setOf_isFinHorizonFeasible`,
  `Papers.arxiv_2505_08559.covLMI_iff_trace_le`,
  `Papers.arxiv_2505_08559.covLMI_iff_scalar_unique`,
  `Papers.arxiv_2505_08559.satisfiesStochasticCBF_of_isFinHorizonFeasible`,
  `Papers.arxiv_2505_08559.finHorizonOptAlpha`,
  `Papers.arxiv_2505_08559.finHorizon_convex_design`,
  `Papers.arxiv_2505_08559.finHorizon_convex_design_opt`,
  `Papers.arxiv_2505_08559.IsBigMFeasible`,
  `Papers.arxiv_2505_08559.finHorizonOptAlpha_le_of_isBigMFeasible`,
  `Papers.arxiv_2505_08559.isFinHorizonSafe_of_isBigMFeasible`,
  `Papers.arxiv_2505_08559.exists_isBigMFeasible_of_finHorizonOptAlpha_le`.

## Source correspondence

In `sections_new/synthesis_new_v2.tex` (§3.2) and
`sections_new/appendix_new.tex` (Appendix A.2–A.4):
- `\label{eq:safety:martingale}`: `SatisfiesStochasticCBF`,
  `satisfiesStochasticCBF_iff_condExp_quadForm_le`.
- `\label{lemma:super:general}` & App. A.2: `zetaProcess`, `supermartingale_zetaProcess`,
  `supermartingale_zetaProcess_of_sub_le`.
- `\label{prop:Ville:general}` & App. A.3: `villeThreshold`, `villeThresholdInf`,
  `prob_closedLoopTraj_in_ellipsoid_ge`.
- Example 1:
  `villeThreshold_geom_eq`, `exitBoundAlpha1`, `exitBoundAlpha2`,
  `antitoneOn_exitBoundAlpha1`, `monotoneOn_exitBoundAlpha2`,
  `prob_closedLoopTraj_in_ellipsoid_ge_geom`.
- `\label{eq:convex-without-input-constraints-finite}` (`(14a)–(14h)`),
  `\label{th:convex-design:pp}` & App. A.4: `IsFinHorizonFeasible`,
  `convex_setOf_isFinHorizonFeasible`, `satisfiesStochasticCBF_of_isFinHorizonFeasible`,
  `finHorizon_convex_design`, `finHorizon_convex_design_opt`.
- `\label{eq:bigM}` (`(15a)–(15e)`): `IsBigMFeasible`, `isFinHorizonSafe_of_isBigMFeasible`,
  `exists_isBigMFeasible_of_finHorizonOptAlpha_le`.

## Formalization Notes

Five statement discrepancies in §3.2 and Appendix A.2–A.4 (`arXiv:2505.08559`) are repaired:
1. Condition (iii) of `\label{lemma:super:general}` prints `≤ h_{t+1} - h_t`, whereas the proof
   and geometric design `h_i = ψ η^i` use `≤ h_{t+1}` with `H = ψ ∑_{i=1}^T η^i`.
2. Covariance LMI `(14d)–(14e)` uses scalar `λ I` (bounding spectral norm rather than trace when
   `dim(w) ≥ 2`) and omits `D`; repaired via matrix slack `Λ` with `Λ.trace ≤ β - δ` and
   `D * CFC.sqrt S`.
3. Off-diagonal block `(14f)` prints `Ω Aᵀ + Bᵀ Yᵀ` instead of `Ω Aᵀ + Yᵀ Bᵀ`.
4. Initial-set LMI `(14g)` uses `R / (1 - σ)`, which only yields `b(x) ≥ 0` rather than
   `b(x) ≥ σ`; repaired via `0 ≤ fromBlocks R 1 1 Ω`.
5. `\label{th:convex-design:pp}` omits the `α₁(η)` fallback when `δ ≥ 0` and `η < 1 / (1 - ψ)`,
   and big-M constraints `(15d)–(15e)` swap `M z` and `M (1 - z)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_08559

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal InnerProductSpace MatrixOrder

/-! ### 1. Martingale CBF Condition and Stopped Supermartingale -/

section StochasticCBF

variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
  [Fintype ιw] [DecidableEq ιw]

/-- **Stochastic control barrier function condition**: the conditional expectation of `quadCBF Ω`
at step `t + 1` given the disturbance history up to `t` satisfies the drift lower bound
`(1 - β) * quadCBF Ω x_t + δ` almost surely for all `t < T`. -/
def SatisfiesStochasticCBF {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (x₀ : EuclideanSpace ℝ ιx) (P : Measure Ωs)
    (w : ℕ → Ωs → EuclideanSpace ℝ ιw) (hw : ∀ t, Measurable (w t))
    (Ω : Matrix ιx ιx ℝ) (β δ : ℝ) (T : ℕ) : Prop :=
  ∀ t < T,
    (fun ω ↦ (1 - β) * quadCBF Ω (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t) + δ) ≤ᵐ[P]
      P[(fun ω ↦ quadCBF Ω (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) (t + 1))) |
        disturbanceFiltration w hw t]

/-- Definitional expansion of `SatisfiesStochasticCBF`. -/
lemma satisfiesStochasticCBF_def {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (x₀ : EuclideanSpace ℝ ιx) (P : Measure Ωs)
    (w : ℕ → Ωs → EuclideanSpace ℝ ιw) (hw : ∀ t, Measurable (w t))
    (Ω : Matrix ιx ιx ℝ) (β δ : ℝ) (T : ℕ) :
    SatisfiesStochasticCBF A B D u x₀ P w hw Ω β δ T =
      (∀ t < T,
        (fun ω ↦ (1 - β) * quadCBF Ω (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t) + δ) ≤ᵐ[P]
          P[(fun ω ↦ quadCBF Ω (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) (t + 1))) |
            disturbanceFiltration w hw t]) := rfl

/-- Characterization of `SatisfiesStochasticCBF`. -/
@[simp, grind =]
lemma satisfiesStochasticCBF_iff {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (x₀ : EuclideanSpace ℝ ιx) (P : Measure Ωs)
    (w : ℕ → Ωs → EuclideanSpace ℝ ιw) (hw : ∀ t, Measurable (w t))
    (Ω : Matrix ιx ιx ℝ) (β δ : ℝ) (T : ℕ) :
    SatisfiesStochasticCBF A B D u x₀ P w hw Ω β δ T ↔
      ∀ t < T,
        (fun ω ↦ (1 - β) * quadCBF Ω (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t) + δ) ≤ᵐ[P]
          P[(fun ω ↦ quadCBF Ω (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) (t + 1))) |
            disturbanceFiltration w hw t] := Iff.rfl

/-- Equivalent conditional expectation upper bound on `⟪x, Ω⁻¹ x⟫` for `SatisfiesStochasticCBF`
when the quadratic forms are integrable. -/
theorem satisfiesStochasticCBF_iff_condExp_quadForm_le {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} {x₀ : EuclideanSpace ℝ ιx}
    {P : Measure Ωs} [IsFiniteMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw}
    {hw : ∀ t, Measurable (w t)} {Ω : Matrix ιx ιx ℝ} {β δ : ℝ} {T : ℕ}
    (hint : ∀ t < T, Integrable (fun ω ↦
      ⟪closedLoopTraj A B D u x₀ (fun k ↦ w k ω) (t + 1),
        Ω⁻¹.toEuclideanLin (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) (t + 1))⟫_ℝ) P) :
    SatisfiesStochasticCBF A B D u x₀ P w hw Ω β δ T ↔
      ∀ t < T,
        P[(fun ω ↦
          ⟪closedLoopTraj A B D u x₀ (fun k ↦ w k ω) (t + 1),
            Ω⁻¹.toEuclideanLin (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) (t + 1))⟫_ℝ) |
          disturbanceFiltration w hw t] ≤ᵐ[P]
        fun ω ↦ (1 - β) *
          ⟪closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t,
            Ω⁻¹.toEuclideanLin (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t)⟫_ℝ + (β - δ) := by
  let x : ℕ → Ωs → EuclideanSpace ℝ ιx :=
    fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t
  let ℱ := disturbanceFiltration w hw
  have hstep : ∀ t < T, P[(fun ω ↦ quadCBF Ω (x (t + 1) ω)) | ℱ t] =ᵐ[P]
      fun ω ↦ 1 - P[(fun ω ↦ ⟪x (t + 1) ω, Ω⁻¹.toEuclideanLin (x (t + 1) ω)⟫_ℝ) | ℱ t] ω :=
    fun t ht ↦ by
      have hfn : (fun ω ↦ quadCBF Ω (x (t + 1) ω)) =
          (fun _ ↦ (1 : ℝ)) - fun ω ↦ ⟪x (t + 1) ω, Ω⁻¹.toEuclideanLin (x (t + 1) ω)⟫_ℝ :=
        funext fun ω ↦ quadCBF_eq_one_sub_inner Ω (x (t + 1) ω)
      rw [hfn]
      have hsub := condExp_sub (integrable_const (1 : ℝ)) (hint t ht) (ℱ t)
      have h1 : P[(fun _ : Ωs ↦ (1 : ℝ)) | ℱ t] = fun _ ↦ 1 := condExp_const (ℱ.le t) 1
      filter_upwards [hsub] with ω hω
      simpa only [Pi.sub_apply, h1] using hω
  rw [satisfiesStochasticCBF_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hrhs : ∀ ω, (1 - β) * quadCBF Ω (x t ω) + δ =
      1 - ((1 - β) * ⟪x t ω, Ω⁻¹.toEuclideanLin (x t ω)⟫_ℝ + (β - δ)) := fun ω ↦ by
    rw [quadCBF_eq_one_sub_inner]; ring
  constructor
  · intro h
    filter_upwards [h, hstep t ht] with ω h1 h2
    have h1' : (1 - β) * quadCBF Ω (x t ω) + δ ≤
        P[(fun ω' ↦ quadCBF Ω (x (t + 1) ω')) | ℱ t] ω := h1
    rw [h2, hrhs ω] at h1'; linarith
  · intro h
    filter_upwards [h, hstep t ht] with ω h1 h2
    have h1' : P[(fun ω' ↦ ⟪x (t + 1) ω', Ω⁻¹.toEuclideanLin (x (t + 1) ω')⟫_ℝ) | ℱ t] ω ≤
        (1 - β) * ⟪x t ω, Ω⁻¹.toEuclideanLin (x t ω)⟫_ℝ + (β - δ) := h1
    change (1 - β) * quadCBF Ω (x t ω) + δ ≤ P[(fun ω' ↦ quadCBF Ω (x (t + 1) ω')) | ℱ t] ω
    rw [h2, hrhs ω]; linarith

private lemma integrable_inner_of_memLp_two {ι : Type*} [Fintype ι]
    {Ωs : Type*} {mΩ : MeasurableSpace Ωs} {P : Measure Ωs}
    {f g : Ωs → EuclideanSpace ℝ ι} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm (f ω) (g ω)

/-- Under `IsDisturbanceLaw`, every linear-feedback trajectory `x_t` lies in `L^p(P)` for every
finite `p : ℝ≥0`. -/
theorem memLp_closedLoopTraj_linearFeedback {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) (x₀ : EuclideanSpace ℝ ιx)
    {P : Measure Ωs} [IsFiniteMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c) (t : ℕ) (p : ℝ≥0) :
    MemLp (fun ω ↦ closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t) p P := by
  induction t with
  | zero =>
    simp only [closedLoopTraj_zero]
    exact memLp_const x₀
  | succ t ih =>
    have hfn : (fun ω ↦ closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) (t + 1)) =
        (fun ω ↦ (A + B * (Y * Ω⁻¹)).toEuclideanLin.toContinuousLinearMap
          (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t) +
          D.toEuclideanLin.toContinuousLinearMap (w t ω)) := funext fun ω ↦
      closedLoopTraj_linearFeedback_succ A B D Ω Y x₀ (fun k ↦ w k ω) t
    rw [hfn]
    exact ((A + B * (Y * Ω⁻¹)).toEuclideanLin.toContinuousLinearMap.comp_memLp' ih).add
      (D.toEuclideanLin.toContinuousLinearMap.comp_memLp' (hw.memLp t p))

/-- Under `IsDisturbanceLaw`, every quadratic form `⟪x_t, Q x_t⟫` along a linear-feedback
trajectory is integrable. -/
theorem integrable_quadForm_closedLoopTraj_linearFeedback {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) (x₀ : EuclideanSpace ℝ ιx)
    {P : Measure Ωs} [IsFiniteMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c) (Q : Matrix ιx ιx ℝ) (t : ℕ) :
    Integrable (fun ω ↦
      ⟪closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t,
        Q.toEuclideanLin
          (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t)⟫_ℝ) P := by
  have hx := memLp_closedLoopTraj_linearFeedback A B D Ω Y x₀ hw t 2
  exact integrable_inner_of_memLp_two hx (Q.toEuclideanLin.toContinuousLinearMap.comp_memLp' hx)

/-- Stopped shifted-and-scaled quadratic Lyapunov process `ζ_t` stopped at horizon `T`. -/
def zetaProcess {Ωs : Type*} (Ω : Matrix ιx ιx ℝ) (x : ℕ → Ωs → EuclideanSpace ℝ ιx)
    (g h : ℕ → ℝ) (H : ℝ) (T t : ℕ) (ω : Ωs) : ℝ :=
  if t ≤ T then
    (∏ i ∈ Finset.Icc 1 t, g i) * ⟪x t ω, Ω⁻¹.toEuclideanLin (x t ω)⟫_ℝ +
      (H - ∑ i ∈ Finset.Icc 1 t, h i)
  else
    (∏ i ∈ Finset.Icc 1 T, g i) * ⟪x T ω, Ω⁻¹.toEuclideanLin (x T ω)⟫_ℝ +
      (H - ∑ i ∈ Finset.Icc 1 T, h i)

/-- Definitional formula for `zetaProcess`. -/
lemma zetaProcess_def {Ωs : Type*} (Ω : Matrix ιx ιx ℝ) (x : ℕ → Ωs → EuclideanSpace ℝ ιx)
    (g h : ℕ → ℝ) (H : ℝ) (T t : ℕ) (ω : Ωs) :
    zetaProcess Ω x g h H T t ω =
      (∏ i ∈ Finset.Icc 1 (min t T), g i) *
          ⟪x (min t T) ω, Ω⁻¹.toEuclideanLin (x (min t T) ω)⟫_ℝ +
        (H - ∑ i ∈ Finset.Icc 1 (min t T), h i) := by
  by_cases ht : t ≤ T
  · simp [zetaProcess, ht]
  · simp [zetaProcess, ht, min_eq_right (le_of_not_ge ht)]

/-- Value of `zetaProcess` before or at the stopping horizon `T`. -/
@[simp, grind =]
lemma zetaProcess_of_le {Ωs : Type*} (Ω : Matrix ιx ιx ℝ) (x : ℕ → Ωs → EuclideanSpace ℝ ιx)
    (g h : ℕ → ℝ) (H : ℝ) {T t : ℕ} (ht : t ≤ T) (ω : Ωs) :
    zetaProcess Ω x g h H T t ω =
      (∏ i ∈ Finset.Icc 1 t, g i) * ⟪x t ω, Ω⁻¹.toEuclideanLin (x t ω)⟫_ℝ +
        (H - ∑ i ∈ Finset.Icc 1 t, h i) := by
  simp [zetaProcess, ht]

/-- Value of `zetaProcess` beyond the stopping horizon `T`. -/
lemma zetaProcess_of_ge {Ωs : Type*} (Ω : Matrix ιx ιx ℝ) (x : ℕ → Ωs → EuclideanSpace ℝ ιx)
    (g h : ℕ → ℝ) (H : ℝ) {T t : ℕ} (ht : T ≤ t) (ω : Ωs) :
    zetaProcess Ω x g h H T t ω = zetaProcess Ω x g h H T T ω := by
  rw [zetaProcess_def, min_eq_right ht, zetaProcess_of_le _ _ _ _ _ le_rfl]

/-- Initial value of `zetaProcess` at `t = 0`. -/
lemma zetaProcess_zero {Ωs : Type*} (Ω : Matrix ιx ιx ℝ) (x : ℕ → Ωs → EuclideanSpace ℝ ιx)
    (g h : ℕ → ℝ) (H : ℝ) (T : ℕ) (ω : Ωs) :
    zetaProcess Ω x g h H T 0 ω = ⟪x 0 ω, Ω⁻¹.toEuclideanLin (x 0 ω)⟫_ℝ + H := by
  simp

private lemma quadForm_inv_nonneg {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    (v : EuclideanSpace ℝ ιx) : 0 ≤ ⟪v, Ω⁻¹.toEuclideanLin v⟫_ℝ := by
  rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
  exact hΩ.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp

/-- Pointwise nonnegativity of `zetaProcess` whenever `Ω` is positive definite, `g` and `h` are
nonnegative on `1..T`, and `∑ i ∈ Icc 1 T, h i ≤ H`. -/
theorem zetaProcess_nonneg {Ωs : Type*} {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    (x : ℕ → Ωs → EuclideanSpace ℝ ιx) {g h : ℕ → ℝ} {H : ℝ} (T t : ℕ) (ω : Ωs)
    (hg : ∀ i ∈ Finset.Icc 1 T, 0 ≤ g i) (hh : ∀ i ∈ Finset.Icc 1 T, 0 ≤ h i)
    (hH : ∑ i ∈ Finset.Icc 1 T, h i ≤ H) :
    0 ≤ zetaProcess Ω x g h H T t ω := by
  rw [zetaProcess_def]
  have hsub : Finset.Icc 1 (min t T) ⊆ Finset.Icc 1 T :=
    Finset.Icc_subset_Icc_right (min_le_right t T)
  have hg_prod : 0 ≤ ∏ i ∈ Finset.Icc 1 (min t T), g i :=
    Finset.prod_nonneg fun i hi ↦ hg i (hsub hi)
  have hsum_le : ∑ i ∈ Finset.Icc 1 (min t T), h i ≤ ∑ i ∈ Finset.Icc 1 T, h i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hh i hi
  exact add_nonneg (mul_nonneg hg_prod (quadForm_inv_nonneg hΩ (x (min t T) ω)))
    (sub_nonneg.mpr (hsum_le.trans hH))

/-- Under the sharp condition `(∏ i ∈ Icc 1 (t + 1), g i) * (β - δ) ≤ h (t + 1)`, the stopped
process `zetaProcess` is a supermartingale with respect to the natural disturbance filtration. -/
theorem supermartingale_zetaProcess {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} (hu : Measurable u)
    {x₀ : EuclideanSpace ℝ ιx} {P : Measure Ωs} [IsFiniteMeasure P]
    {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {hw : ∀ t, Measurable (w t)}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {β δ : ℝ} (hβ : β < 1)
    {g h : ℕ → ℝ} {H : ℝ} {T : ℕ}
    (hint : ∀ t ≤ T, Integrable (fun ω ↦
      ⟪closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t,
        Ω⁻¹.toEuclideanLin (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t)⟫_ℝ) P)
    (hg_pos : ∀ i ∈ Finset.Icc 1 T, 0 < g i)
    (hg_le : ∀ i ∈ Finset.Icc 1 T, g i ≤ 1 / (1 - β))
    (hgh : ∀ t < T, (∏ i ∈ Finset.Icc 1 (t + 1), g i) * (β - δ) ≤ h (t + 1))
    (hcbf : SatisfiesStochasticCBF A B D u x₀ P w hw Ω β δ T) :
    Supermartingale
      (zetaProcess Ω (fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t) g h H T)
      (disturbanceFiltration w hw) P := by
  let x : ℕ → Ωs → EuclideanSpace ℝ ιx :=
    fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t
  let ℱ := disturbanceFiltration w hw
  let ζ := zetaProcess Ω x g h H T
  have hx_adp : StronglyAdapted ℱ x := stronglyAdapted_closedLoopTraj A B D hu x₀ hw
  have hV_adp : StronglyAdapted ℱ (fun t ω ↦ ⟪x t ω, Ω⁻¹.toEuclideanLin (x t ω)⟫_ℝ) := fun t ↦
    (hx_adp t).inner
      (Ω⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp_stronglyMeasurable (hx_adp t))
  have hζ_fn : ∀ t, ζ t = fun ω ↦ (∏ i ∈ Finset.Icc 1 (min t T), g i) *
      ⟪x (min t T) ω, Ω⁻¹.toEuclideanLin (x (min t T) ω)⟫_ℝ +
      (H - ∑ i ∈ Finset.Icc 1 (min t T), h i) :=
    fun t ↦ funext fun ω ↦ zetaProcess_def Ω x g h H T t ω
  have hζ_adp : StronglyAdapted ℱ ζ := fun t ↦ by
    rw [hζ_fn t]
    exact (((hV_adp (min t T)).mono (ℱ.mono (min_le_left t T))).const_mul _).add
      stronglyMeasurable_const
  have hζ_int : ∀ t, Integrable (ζ t) P := fun t ↦ by
    rw [hζ_fn t]
    exact ((hint (min t T) (min_le_right t T)).const_mul _).add (integrable_const _)
  refine supermartingale_of_condExp_succ_le hζ_adp hζ_int fun t ↦ ?_
  by_cases ht : t < T
  · have hcbf_q := (satisfiesStochasticCBF_iff_condExp_quadForm_le
      fun k hk ↦ hint (k + 1) hk).mp hcbf t ht
    set Gt := ∏ i ∈ Finset.Icc 1 t, g i
    set Gt1 := ∏ i ∈ Finset.Icc 1 (t + 1), g i
    have hGt_nn : 0 ≤ Gt :=
      Finset.prod_nonneg fun i hi ↦ (hg_pos i (Finset.Icc_subset_Icc_right ht.le hi)).le
    have hGt1_eq : Gt1 = Gt * g (t + 1) := by
      simpa [Gt, Gt1] using Finset.prod_Icc_succ_top (Nat.succ_pos t) g
    have hGt1_nn : 0 ≤ Gt1 :=
      Finset.prod_nonneg fun i hi ↦ (hg_pos i (Finset.Icc_subset_Icc_right ht hi)).le
    have hsum1 : ∑ i ∈ Finset.Icc 1 (t + 1), h i = (∑ i ∈ Finset.Icc 1 t, h i) + h (t + 1) :=
      Finset.sum_Icc_succ_top (Nat.succ_pos t) h
    have hζ_t1 : ζ (t + 1) = (fun ω ↦ Gt1 * ⟪x (t + 1) ω, Ω⁻¹.toEuclideanLin (x (t + 1) ω)⟫_ℝ) +
        fun _ ↦ H - ∑ i ∈ Finset.Icc 1 (t + 1), h i :=
      funext fun ω ↦ zetaProcess_of_le Ω x g h H ht ω
    have hcond_add := condExp_add ((hint (t + 1) ht).const_mul Gt1)
      (integrable_const (H - ∑ i ∈ Finset.Icc 1 (t + 1), h i)) (ℱ t)
    have hcond_smul := condExp_smul (μ := P) Gt1
      (fun ω ↦ ⟪x (t + 1) ω, Ω⁻¹.toEuclideanLin (x (t + 1) ω)⟫_ℝ) (ℱ t)
    have hcond_c : P[(fun _ : Ωs ↦ H - ∑ i ∈ Finset.Icc 1 (t + 1), h i) | ℱ t] =
        fun _ ↦ H - ∑ i ∈ Finset.Icc 1 (t + 1), h i := condExp_const (ℱ.le t) _
    have hg1β : g (t + 1) * (1 - β) ≤ 1 := by
      have h1β : 0 < 1 - β := sub_pos.mpr hβ
      have hle := mul_le_mul_of_nonneg_right
        (hg_le (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩)) h1β.le
      rwa [one_div, inv_mul_cancel₀ h1β.ne'] at hle
    filter_upwards [hcond_add, hcond_smul, hcbf_q] with ω hca hcs hq
    have hca' : P[ζ (t + 1) | ℱ t] ω =
        P[(fun ω' ↦ Gt1 * ⟪x (t + 1) ω', Ω⁻¹.toEuclideanLin (x (t + 1) ω')⟫_ℝ) | ℱ t] ω +
          (H - ∑ i ∈ Finset.Icc 1 (t + 1), h i) := by
      rw [hζ_t1, hca, Pi.add_apply, hcond_c]
    have hcs' : P[(fun ω' ↦ Gt1 * ⟪x (t + 1) ω', Ω⁻¹.toEuclideanLin (x (t + 1) ω')⟫_ℝ) | ℱ t] ω =
        Gt1 * P[(fun ω' ↦ ⟪x (t + 1) ω', Ω⁻¹.toEuclideanLin (x (t + 1) ω')⟫_ℝ) | ℱ t] ω := hcs
    have hmul := mul_le_mul_of_nonneg_left hq hGt1_nn
    have hquad := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg1β hGt_nn)
      (quadForm_inv_nonneg hΩ (x t ω))
    have hdrift := hgh t ht
    have hlin : Gt1 * ((1 - β) * ⟪x t ω, Ω⁻¹.toEuclideanLin (x t ω)⟫_ℝ + (β - δ)) =
        Gt * (g (t + 1) * (1 - β)) * ⟪x t ω, Ω⁻¹.toEuclideanLin (x t ω)⟫_ℝ +
          Gt1 * (β - δ) := by
      rw [hGt1_eq]; ring
    rw [hca', hcs', zetaProcess_of_le Ω x g h H ht.le ω, hsum1]
    rw [hlin] at hmul
    linarith
  · have hTt : T ≤ t := le_of_not_gt ht
    have hconst : ζ (t + 1) = ζ t := funext fun ω ↦ by
      dsimp only [ζ]
      rw [zetaProcess_of_ge Ω x g h H (hTt.trans t.le_succ), zetaProcess_of_ge Ω x g h H hTt]
    change P[ζ (t + 1) | ℱ t] ≤ᵐ[P] ζ t
    rw [hconst]
    exact (Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (ℱ.le t) (hζ_adp t) (hζ_int t))).le

/-- Corollary of `supermartingale_zetaProcess` under the stronger difference condition
`(∏ i ∈ Icc 1 (t + 1), g i) * (β - δ) ≤ h (t + 1) - h t`. -/
theorem supermartingale_zetaProcess_of_sub_le {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} (hu : Measurable u)
    {x₀ : EuclideanSpace ℝ ιx} {P : Measure Ωs} [IsFiniteMeasure P]
    {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {hw : ∀ t, Measurable (w t)}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {β δ : ℝ} (hβ : β < 1)
    {g h : ℕ → ℝ} {H : ℝ} {T : ℕ}
    (hint : ∀ t ≤ T, Integrable (fun ω ↦
      ⟪closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t,
        Ω⁻¹.toEuclideanLin (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t)⟫_ℝ) P)
    (hg_pos : ∀ i ∈ Finset.Icc 1 T, 0 < g i)
    (hg_le : ∀ i ∈ Finset.Icc 1 T, g i ≤ 1 / (1 - β))
    (hh_nonneg : ∀ i ≤ T, 0 ≤ h i)
    (hgh_sub : ∀ t < T, (∏ i ∈ Finset.Icc 1 (t + 1), g i) * (β - δ) ≤ h (t + 1) - h t)
    (hcbf : SatisfiesStochasticCBF A B D u x₀ P w hw Ω β δ T) :
    Supermartingale
      (zetaProcess Ω (fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t) g h H T)
      (disturbanceFiltration w hw) P :=
  supermartingale_zetaProcess hu hΩ hβ hint hg_pos hg_le
    (fun t ht ↦ (hgh_sub t ht).trans (sub_le_self _ (hh_nonneg t ht.le))) hcbf

end StochasticCBF

/-! ### 2. Ville Safety Probability Bound -/

section VilleSafety

/-- Time-indexed threshold `a(t) = (∏_{i=1}^t g_i) + (H - ∑_{i=1}^t h_i)` mapping the level set
`{ζ_t < a(t)}` into the CBF ellipsoid `{b(x_t) ≥ 0}`. -/
def villeThreshold (g h : ℕ → ℝ) (H : ℝ) (t : ℕ) : ℝ :=
  (∏ i ∈ Finset.Icc 1 t, g i) + (H - ∑ i ∈ Finset.Icc 1 t, h i)

/-- Definitional formula for `villeThreshold`. -/
lemma villeThreshold_def (g h : ℕ → ℝ) (H : ℝ) (t : ℕ) :
    villeThreshold g h H t = (∏ i ∈ Finset.Icc 1 t, g i) + (H - ∑ i ∈ Finset.Icc 1 t, h i) := rfl

/-- Minimum threshold `a★ = min_{0 ≤ t ≤ T} a(t)` over the finite horizon `{0, …, T}`. -/
def villeThresholdInf (g h : ℕ → ℝ) (H : ℝ) (T : ℕ) : ℝ :=
  Finset.inf' (Finset.range (T + 1)) Finset.nonempty_range_add_one (villeThreshold g h H)

/-- Definitional formula for `villeThresholdInf`. -/
lemma villeThresholdInf_def (g h : ℕ → ℝ) (H : ℝ) (T : ℕ) :
    villeThresholdInf g h H T =
      Finset.inf' (Finset.range (T + 1)) Finset.nonempty_range_add_one (villeThreshold g h H) := rfl

/-- Strict positivity of `villeThresholdInf` when `g > 0`, `h ≥ 0` on `1..T`, and
`∑_{i=1}^T h_i ≤ H`. -/
theorem villeThresholdInf_pos {g h : ℕ → ℝ} {H : ℝ} {T : ℕ}
    (hg : ∀ i ∈ Finset.Icc 1 T, 0 < g i) (hh : ∀ i ∈ Finset.Icc 1 T, 0 ≤ h i)
    (hH : ∑ i ∈ Finset.Icc 1 T, h i ≤ H) :
    0 < villeThresholdInf g h H T := by
  rw [villeThresholdInf_def, Finset.lt_inf'_iff]
  intro t ht
  have hsub : Finset.Icc 1 t ⊆ Finset.Icc 1 T :=
    Finset.Icc_subset_Icc_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
  have hprod : 0 < ∏ i ∈ Finset.Icc 1 t, g i := Finset.prod_pos fun i hi ↦ hg i (hsub hi)
  have hsum : ∑ i ∈ Finset.Icc 1 t, h i ≤ H :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hh i hi).trans hH
  rw [villeThreshold_def]
  linarith

/-- Closed-form expectation of `zetaProcess` at time `0` for deterministic initial state `x₀`. -/
theorem integral_zetaProcess_zero {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} {x₀ : EuclideanSpace ℝ ιx}
    {P : Measure Ωs} [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw}
    (Ω : Matrix ιx ιx ℝ) (g h : ℕ → ℝ) (H : ℝ) (T : ℕ) :
    ∫ ω, zetaProcess Ω (fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t) g h H T 0 ω ∂P =
      1 - quadCBF Ω x₀ + H := by
  have hconst : (fun ω ↦ zetaProcess Ω
      (fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t) g h H T 0 ω) =
      fun _ ↦ 1 - quadCBF Ω x₀ + H := funext fun ω ↦ by
    rw [zetaProcess_zero, closedLoopTraj_zero, quadCBF_eq_one_sub_inner]; ring
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- **Ville finite-horizon safety lower bound**: whenever `zetaProcess` is a nonnegative
supermartingale on `{0, …, T}`, the joint-in-time ellipsoid safety probability is at least
`1 - 𝔼[ζ₀] / a★`. -/
theorem prob_closedLoopTraj_in_ellipsoid_ge {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} (hu : Measurable u)
    {x₀ : EuclideanSpace ℝ ιx} {P : Measure Ωs} [IsProbabilityMeasure P]
    {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {hw : ∀ t, Measurable (w t)}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {β δ : ℝ} (hβ : β < 1)
    {g h : ℕ → ℝ} {H : ℝ} {T : ℕ}
    (hint : ∀ t ≤ T, Integrable (fun ω ↦
      ⟪closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t,
        Ω⁻¹.toEuclideanLin (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t)⟫_ℝ) P)
    (hg_pos : ∀ i ∈ Finset.Icc 1 T, 0 < g i)
    (hg_le : ∀ i ∈ Finset.Icc 1 T, g i ≤ 1 / (1 - β))
    (hh_nonneg : ∀ i ∈ Finset.Icc 1 T, 0 ≤ h i)
    (hgh : ∀ t < T, (∏ i ∈ Finset.Icc 1 (t + 1), g i) * (β - δ) ≤ h (t + 1))
    (hH : ∑ i ∈ Finset.Icc 1 T, h i ≤ H)
    (hcbf : SatisfiesStochasticCBF A B D u x₀ P w hw Ω β δ T) :
    1 - (∫ ω, zetaProcess Ω (fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t)
        g h H T 0 ω ∂P) / villeThresholdInf g h H T ≤
      P.real {ω | ∀ t ≤ T,
        closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∈ Matrix.quadraticEllipsoid 0 Ω} := by
  let x : ℕ → Ωs → EuclideanSpace ℝ ιx :=
    fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t
  let ζ := zetaProcess Ω x g h H T
  let aStar := villeThresholdInf g h H T
  have hsuper := supermartingale_zetaProcess (H := H) hu hΩ hβ hint hg_pos hg_le hgh hcbf
  have hnn : ∀ t, 0 ≤ᵐ[P] ζ t := fun t ↦ ae_of_all P fun ω ↦
    zetaProcess_nonneg hΩ x T t ω (fun i hi ↦ (hg_pos i hi).le) hh_nonneg hH
  have haStar : 0 < aStar := villeThresholdInf_pos hg_pos hh_nonneg hH
  have hville := ville_ineq_partialSups hsuper hnn T haStar
  have hmeas_bad : MeasurableSet {ω | ∃ t ≤ T, aStar ≤ ζ t ω} := by
    have heq : {ω | ∃ t ≤ T, aStar ≤ ζ t ω} =
        ⋃ t ∈ Finset.range (T + 1), {ω | aStar ≤ ζ t ω} := by
      ext ω; simp
    rw [heq]
    refine Finset.measurableSet_biUnion (Finset.range (T + 1)) fun t _ ↦
      measurableSet_le measurable_const
        ((hsuper.stronglyAdapted t).mono ((disturbanceFiltration w hw).le t)).measurable
  have hcompl : ({ω | ∃ t ≤ T, aStar ≤ ζ t ω}ᶜ) = {ω | ∀ t ≤ T, ζ t ω < aStar} := by
    ext ω; simp [not_le]
  have hsub : {ω | ∀ t ≤ T, ζ t ω < aStar} ⊆
      {ω | ∀ t ≤ T, x t ω ∈ Matrix.quadraticEllipsoid 0 Ω} := by
    intro ω hω t ht
    have hlt := (hω t ht).trans_le (Finset.inf'_le (villeThreshold g h H)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
    dsimp only [ζ] at hlt
    rw [zetaProcess_of_le Ω x g h H ht ω, villeThreshold_def] at hlt
    have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 t, g i :=
      Finset.prod_pos fun i hi ↦ hg_pos i (Finset.Icc_subset_Icc_right ht hi)
    have hdiff : (∏ i ∈ Finset.Icc 1 t, g i) *
        (⟪x t ω, Ω⁻¹.toEuclideanLin (x t ω)⟫_ℝ - 1) < 0 := by linarith
    have hq : ⟪x t ω, Ω⁻¹.toEuclideanLin (x t ω)⟫_ℝ < 1 := by
      have := neg_of_mul_neg_right hdiff hprod_pos.le; linarith
    rw [Matrix.mem_quadraticEllipsoid_iff, sub_zero]
    exact hq.le
  have hmono := measureReal_mono hsub (measure_ne_top P _)
  have hcompl_real : P.real {ω | ∀ t ≤ T, ζ t ω < aStar} =
      1 - P.real {ω | ∃ t ≤ T, aStar ≤ ζ t ω} := by
    rw [← hcompl, measureReal_compl hmeas_bad, probReal_univ]
  linarith

end VilleSafety

/-! ### 3. Geometric Constructive Supermartingale Design -/

section GeometricDesign

/-- First-regime finite-horizon exit probability upper bound `α₁(η)` for geometric design. -/
def exitBoundAlpha1 (ψ : ℝ) (T : ℕ) (η b0 : ℝ) : ℝ :=
  (1 - b0 + (ψ * η / (η - 1)) * (η ^ T - 1)) / η ^ T

/-- Definitional formula for `exitBoundAlpha1`. -/
lemma exitBoundAlpha1_def (ψ : ℝ) (T : ℕ) (η b0 : ℝ) :
    exitBoundAlpha1 ψ T η b0 = (1 - b0 + (ψ * η / (η - 1)) * (η ^ T - 1)) / η ^ T := rfl

/-- Second-regime finite-horizon exit probability upper bound `α₂(η)` for geometric design. -/
def exitBoundAlpha2 (ψ : ℝ) (T : ℕ) (η b0 : ℝ) : ℝ :=
  1 - b0 / (1 + (ψ * η / (η - 1)) * (η ^ T - 1))

/-- Definitional formula for `exitBoundAlpha2`. -/
lemma exitBoundAlpha2_def (ψ : ℝ) (T : ℕ) (η b0 : ℝ) :
    exitBoundAlpha2 ψ T η b0 = 1 - b0 / (1 + (ψ * η / (η - 1)) * (η ^ T - 1)) := rfl

private lemma sum_Icc_one_sub_Icc_one_geom {η : ℝ} (hη : η ≠ 1) (T t : ℕ) :
    ∑ i ∈ Finset.Icc 1 T, η ^ i - ∑ i ∈ Finset.Icc 1 t, η ^ i =
      η / (η - 1) * (η ^ T - η ^ t) := by
  have h1 : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, η ^ i = η * ∑ k ∈ Finset.range n, η ^ k := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Finset.sum_range_succ, mul_add, pow_succ']
  rw [h1 T, h1 t, geom_sum_eq hη T, geom_sum_eq hη t]
  have hη1 : η - 1 ≠ 0 := sub_ne_zero.mpr hη
  field_simp [hη1]
  ring

/-- Closed-form threshold `a(t)` for geometric choices `g_i = η`, `h_i = ψ η^i`, and
`H = ψ ∑_{i=1}^T η^i`. -/
theorem villeThreshold_geom_eq {ψ η : ℝ} (hη : 1 < η) (T t : ℕ) :
    villeThreshold (fun _ ↦ η) (fun i ↦ ψ * η ^ i) (ψ * ∑ i ∈ Finset.Icc 1 T, η ^ i) t =
      η ^ t * (1 - ψ * η / (η - 1)) + (ψ * η / (η - 1)) * η ^ T := by
  rw [villeThreshold_def, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← Finset.mul_sum,
    ← mul_sub, sum_Icc_one_sub_Icc_one_geom hη.ne' T t]
  ring

/-- When `1 - ψ η / (η - 1) ≤ 0`, `villeThresholdInf` for the geometric design equals `η ^ T`. -/
theorem villeThresholdInf_geom_eq_pow {ψ η : ℝ} (hη : 1 < η) (T : ℕ)
    (hκ : 1 - ψ * η / (η - 1) ≤ 0) :
    villeThresholdInf (fun _ ↦ η) (fun i ↦ ψ * η ^ i)
        (ψ * ∑ i ∈ Finset.Icc 1 T, η ^ i) T = η ^ T := by
  rw [villeThresholdInf_def]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun t ht ↦ ?_)
  · have hT := Finset.inf'_le (villeThreshold (fun _ ↦ η) (fun i ↦ ψ * η ^ i)
        (ψ * ∑ i ∈ Finset.Icc 1 T, η ^ i))
      (Finset.mem_range.mpr (Nat.lt_succ_self T))
    rw [villeThreshold_geom_eq hη T T] at hT
    linarith
  · rw [villeThreshold_geom_eq hη T t]
    have hmul := mul_le_mul_of_nonpos_right
      (pow_le_pow_right₀ hη.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))) hκ
    linarith

/-- When `0 ≤ 1 - ψ η / (η - 1)`, `villeThresholdInf` for the geometric design is attained at
`t = 0`. -/
theorem villeThresholdInf_geom_eq_zero {ψ η : ℝ} (hη : 1 < η) (T : ℕ)
    (hκ : 0 ≤ 1 - ψ * η / (η - 1)) :
    villeThresholdInf (fun _ ↦ η) (fun i ↦ ψ * η ^ i)
        (ψ * ∑ i ∈ Finset.Icc 1 T, η ^ i) T =
      1 + (ψ * η / (η - 1)) * (η ^ T - 1) := by
  rw [villeThresholdInf_def]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun t _ht ↦ ?_)
  · have h0 := Finset.inf'_le (villeThreshold (fun _ ↦ η) (fun i ↦ ψ * η ^ i)
        (ψ * ∑ i ∈ Finset.Icc 1 T, η ^ i))
      (Finset.mem_range.mpr (Nat.succ_pos T))
    rw [villeThreshold_geom_eq hη T 0, pow_zero] at h0
    linarith
  · rw [villeThreshold_geom_eq hη T t]
    have hmul := mul_le_mul_of_nonneg_right (one_le_pow₀ hη.le : 1 ≤ η ^ t) hκ
    linarith

private lemma div_pow_eq_inv_pow_sub {x : ℝ} (hx : x ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    x ^ a / x ^ b = (x⁻¹) ^ (b - a) := by
  rw [inv_pow, pow_sub₀ x hx hab, mul_inv, inv_inv, mul_comm, div_eq_mul_inv]

/-- Polynomial expansion of `exitBoundAlpha1` in powers of `η⁻¹`. -/
theorem exitBoundAlpha1_eq_sum {ψ η b0 : ℝ} (hη : 1 < η) (T : ℕ) :
    exitBoundAlpha1 ψ T η b0 = (1 - b0) * (η⁻¹) ^ T + ψ * ∑ i ∈ Finset.range T, (η⁻¹) ^ i := by
  have hη0 : η ≠ 0 := by linarith
  have hrew : (ψ * η / (η - 1)) * (η ^ T - 1) = ψ * (η * ∑ k ∈ Finset.range T, η ^ k) := by
    rw [geom_sum_eq hη.ne' T]; ring
  have hterm : (η * ∑ k ∈ Finset.range T, η ^ k) / η ^ T = ∑ i ∈ Finset.range T, (η⁻¹) ^ i := by
    rw [Finset.mul_sum, Finset.sum_div]
    calc ∑ k ∈ Finset.range T, (η * η ^ k) / η ^ T
        = ∑ k ∈ Finset.range T, (η⁻¹) ^ (T - 1 - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← pow_succ', div_pow_eq_inv_pow_sub hη0 (Finset.mem_range.mp hk)]
          congr 1; omega
      _ = ∑ i ∈ Finset.range T, (η⁻¹) ^ i := by
          simpa only [Nat.sub_sub] using Finset.sum_range_reflect (fun i ↦ (η⁻¹) ^ i) T
  rw [exitBoundAlpha1_def, add_div, hrew, mul_div_assoc, hterm, div_eq_mul_inv, inv_pow]

/-- Monotone decreasing property of `exitBoundAlpha1` in `η` on `(1, ∞)` when `0 ≤ ψ` and
`b0 ≤ 1`. -/
theorem antitoneOn_exitBoundAlpha1 {ψ b0 : ℝ} (hψ : 0 ≤ ψ) (hb0 : b0 ≤ 1) (T : ℕ) :
    AntitoneOn (fun η ↦ exitBoundAlpha1 ψ T η b0) (Set.Ioi 1) := by
  intro η₁ hη₁ η₂ hη₂ hle
  rw [Set.mem_Ioi] at hη₁ hη₂
  dsimp only
  rw [exitBoundAlpha1_eq_sum hη₁ T, exitBoundAlpha1_eq_sum hη₂ T]
  have hinv : η₂⁻¹ ≤ η₁⁻¹ := inv_anti₀ (by linarith) hle
  have hinv_nn : 0 ≤ η₂⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinv_nn hinv T) (sub_nonneg.mpr hb0)
  have h2 : ψ * ∑ i ∈ Finset.range T, η₂⁻¹ ^ i ≤ ψ * ∑ i ∈ Finset.range T, η₁⁻¹ ^ i :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hinv_nn hinv i) hψ
  linarith

/-- Evaluation of `exitBoundAlpha1` at the optimal rate `η★ = 1 / (1 - β)`. -/
theorem exitBoundAlpha1_eval_opt {ψ β b0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (T : ℕ) :
    exitBoundAlpha1 ψ T (1 / (1 - β)) b0 =
      (1 - b0) * (1 - β) ^ T + ψ * ∑ i ∈ Finset.range T, (1 - β) ^ i := by
  have hη : 1 < 1 / (1 - β) := by rw [one_lt_div (sub_pos.mpr hβ1)]; linarith
  rw [exitBoundAlpha1_eq_sum hη T, one_div, inv_inv]

/-- Monotone increasing property of `exitBoundAlpha2` in `η` on `(1, ∞)` when `0 ≤ ψ` and
`0 ≤ b0`. -/
theorem monotoneOn_exitBoundAlpha2 {ψ b0 : ℝ} (hψ : 0 ≤ ψ) (hb0 : 0 ≤ b0) (T : ℕ) :
    MonotoneOn (fun η ↦ exitBoundAlpha2 ψ T η b0) (Set.Ioi 1) := by
  intro η₁ hη₁ η₂ hη₂ hle
  rw [Set.mem_Ioi] at hη₁ hη₂
  have hexp : ∀ {η : ℝ}, 1 < η →
      1 + (ψ * η / (η - 1)) * (η ^ T - 1) = 1 + ψ * ∑ k ∈ Finset.range T, η ^ (k + 1) :=
    fun {η} hη ↦ by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← geom_sum_eq hη.ne' T, mul_assoc, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ (pow_succ' η k).symm
  dsimp only
  rw [exitBoundAlpha2_def, exitBoundAlpha2_def, hexp hη₁, hexp hη₂]
  have hden1 : 0 < 1 + ψ * ∑ k ∈ Finset.range T, η₁ ^ (k + 1) := by
    have hnn : 0 ≤ ψ * ∑ k ∈ Finset.range T, η₁ ^ (k + 1) :=
      mul_nonneg hψ (Finset.sum_nonneg fun k _ ↦ pow_nonneg (by linarith) (k + 1))
    linarith
  have hden_le : 1 + ψ * ∑ k ∈ Finset.range T, η₁ ^ (k + 1) ≤
      1 + ψ * ∑ k ∈ Finset.range T, η₂ ^ (k + 1) :=
    add_le_add_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by linarith) hle _) hψ) 1
  have hdiv := div_le_div_of_nonneg_left hb0 hden1 hden_le
  linarith

/-- Evaluation of `exitBoundAlpha2` at the optimal rate `η★ = 1 / (1 - ψ)` for `0 < ψ < 1`. -/
theorem exitBoundAlpha2_eval_opt {ψ b0 : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (T : ℕ) :
    exitBoundAlpha2 ψ T (1 / (1 - ψ)) b0 = 1 - b0 * (1 - ψ) ^ T := by
  have h1ψ : 0 < 1 - ψ := sub_pos.mpr hψ1
  have hfac : ψ * (1 / (1 - ψ)) / (1 / (1 - ψ) - 1) = 1 := by
    field_simp [h1ψ.ne', hψ0.ne']; ring
  rw [exitBoundAlpha2_def, hfac, one_mul, add_sub_cancel, div_eq_mul_inv, one_div, inv_pow, inv_inv]

/-- Specialization of `exitBoundAlpha2` at `ψ = 0`. -/
@[simp]
theorem exitBoundAlpha2_zero_left (T : ℕ) (η b0 : ℝ) : exitBoundAlpha2 0 T η b0 = 1 - b0 := by
  simp [exitBoundAlpha2_def]

private lemma exitBoundAlpha1_antitone_b0 {ψ η b1 b2 : ℝ} (hη : 1 < η) (hb : b1 ≤ b2) (T : ℕ) :
    exitBoundAlpha1 ψ T η b2 ≤ exitBoundAlpha1 ψ T η b1 := by
  rw [exitBoundAlpha1_def, exitBoundAlpha1_def]
  exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg (by linarith) T)

private lemma exitBoundAlpha2_antitone_b0 {ψ η b1 b2 : ℝ} (hψ : 0 ≤ ψ) (hη : 1 < η)
    (hb : b1 ≤ b2) (T : ℕ) :
    exitBoundAlpha2 ψ T η b2 ≤ exitBoundAlpha2 ψ T η b1 := by
  rw [exitBoundAlpha2_def, exitBoundAlpha2_def]
  have hden : 0 < 1 + (ψ * η / (η - 1)) * (η ^ T - 1) := by
    have h1 : 0 ≤ ψ * η / (η - 1) := div_nonneg (mul_nonneg hψ (by linarith)) (by linarith)
    linarith [mul_nonneg h1 (sub_nonneg.mpr (one_le_pow₀ hη.le : 1 ≤ η ^ T))]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hb hden.le) 1

/-- Piece-wise finite-horizon exit bound `α(η)` in `η ∈ (1, 1 / (1 - β)]`, falling back to
`exitBoundAlpha1` whenever `δ < 0` or `η < 1 / (1 - (β - δ))`. -/
def finHorizonAlphaBound (β δ σ : ℝ) (T : ℕ) (η : ℝ) : ℝ :=
  if δ < 0 ∨ η < 1 / (1 - (β - δ)) then exitBoundAlpha1 (β - δ) T η σ
  else exitBoundAlpha2 (β - δ) T η σ

/-- Definitional formula for `finHorizonAlphaBound`. -/
lemma finHorizonAlphaBound_def (β δ σ : ℝ) (T : ℕ) (η : ℝ) :
    finHorizonAlphaBound β δ σ T η =
      if δ < 0 ∨ η < 1 / (1 - (β - δ)) then exitBoundAlpha1 (β - δ) T η σ
      else exitBoundAlpha2 (β - δ) T η σ := rfl

private lemma one_sub_geom_ratio_nonpos_of_lt {β δ η : ℝ} (hβ1 : β < 1) (hδ : δ < 0)
    (hη1 : 1 < η) (hη2 : η ≤ 1 / (1 - β)) : 1 - (β - δ) * η / (η - 1) ≤ 0 := by
  have hmul : (1 - β) * η ≤ 1 := by linarith [(le_div_iff₀ (sub_pos.mpr hβ1)).mp hη2]
  have hlt : (1 - (β - δ)) * η < (1 - β) * η := mul_lt_mul_of_pos_right (by linarith) (by linarith)
  rw [sub_nonpos, le_div_iff₀ (sub_pos.mpr hη1)]; linarith

private lemma one_sub_geom_ratio_nonpos_iff {ψ η : ℝ} (hψ1 : ψ < 1) (hη1 : 1 < η) :
    1 - ψ * η / (η - 1) ≤ 0 ↔ η ≤ 1 / (1 - ψ) := by
  rw [sub_nonpos, le_div_iff₀ (sub_pos.mpr hη1), le_div_iff₀ (sub_pos.mpr hψ1)]
  constructor <;> intro h <;> linarith

private lemma zero_le_one_sub_geom_ratio_iff {ψ η : ℝ} (hψ1 : ψ < 1) (hη1 : 1 < η) :
    0 ≤ 1 - ψ * η / (η - 1) ↔ 1 / (1 - ψ) ≤ η := by
  rw [sub_nonneg, div_le_iff₀ (sub_pos.mpr hη1), div_le_iff₀ (sub_pos.mpr hψ1)]
  constructor <;> intro h <;> linarith

/-- Joint-in-time ellipsoid safety probability lower bound `1 - finHorizonAlphaBound β δ σ T η`
from `SatisfiesStochasticCBF` and geometric rate `η ∈ (1, 1 / (1 - β)]`. -/
theorem prob_closedLoopTraj_in_ellipsoid_ge_geom {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} (hu : Measurable u)
    {x₀ : EuclideanSpace ℝ ιx} {P : Measure Ωs} [IsProbabilityMeasure P]
    {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {hw : ∀ t, Measurable (w t)}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {β δ σ η : ℝ} (hβ1 : β < 1) (hδ : δ ≤ β)
    (hη1 : 1 < η) (hη2 : η ≤ 1 / (1 - β)) {T : ℕ}
    (hint : ∀ t ≤ T, Integrable (fun ω ↦
      ⟪closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t,
        Ω⁻¹.toEuclideanLin (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t)⟫_ℝ) P)
    (hcbf : SatisfiesStochasticCBF A B D u x₀ P w hw Ω β δ T) (hb0 : σ ≤ quadCBF Ω x₀) :
    1 - finHorizonAlphaBound β δ σ T η ≤
      P.real {ω | ∀ t ≤ T,
        closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∈ Matrix.quadraticEllipsoid 0 Ω} := by
  let ψ := β - δ
  let g : ℕ → ℝ := fun _ ↦ η
  let h : ℕ → ℝ := fun i ↦ ψ * η ^ i
  let H : ℝ := ψ * ∑ i ∈ Finset.Icc 1 T, η ^ i
  have hψ : 0 ≤ ψ := sub_nonneg.mpr hδ
  have hg_pos : ∀ i ∈ Finset.Icc 1 T, 0 < g i := fun _ _ ↦ by linarith
  have hg_le : ∀ i ∈ Finset.Icc 1 T, g i ≤ 1 / (1 - β) := fun _ _ ↦ hη2
  have hh_nonneg : ∀ i ∈ Finset.Icc 1 T, 0 ≤ h i :=
    fun i _ ↦ mul_nonneg hψ (pow_nonneg (by linarith) i)
  have hgh : ∀ t < T, (∏ i ∈ Finset.Icc 1 (t + 1), g i) * (β - δ) ≤ h (t + 1) := fun t _ ↦ by
    simp only [g, h, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]; rw [mul_comm]
  have hH : ∑ i ∈ Finset.Icc 1 T, h i ≤ H := by simp only [h, H, Finset.mul_sum, le_refl]
  have hbase := prob_closedLoopTraj_in_ellipsoid_ge hu hΩ hβ1 hint
    hg_pos hg_le hh_nonneg hgh hH hcbf
  have hint0 : ∫ ω, zetaProcess Ω (fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t)
      g h H T 0 ω ∂P = 1 - quadCBF Ω x₀ + (ψ * η / (η - 1)) * (η ^ T - 1) := by
    rw [integral_zetaProcess_zero, show H = (ψ * η / (η - 1)) * (η ^ T - 1) from by
      have h0 := sum_Icc_one_sub_Icc_one_geom hη1.ne' T 0
      simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty, sub_zero, pow_zero] at h0
      dsimp only [H]; rw [h0]; ring]
  have hα_le : (1 - quadCBF Ω x₀ + (ψ * η / (η - 1)) * (η ^ T - 1)) /
      villeThresholdInf g h H T ≤ finHorizonAlphaBound β δ σ T η := by
    by_cases hcond : δ < 0 ∨ η < 1 / (1 - ψ)
    · have hκ : 1 - ψ * η / (η - 1) ≤ 0 := by
        rcases hcond with hδ0 | hηlt
        · exact one_sub_geom_ratio_nonpos_of_lt hβ1 hδ0 hη1 hη2
        · have hψ1 : ψ < 1 := by
            by_contra! hψge
            have hinv_le : 1 / (1 - ψ) ≤ 0 :=
              div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
            linarith
          exact (one_sub_geom_ratio_nonpos_iff hψ1 hη1).mpr hηlt.le
      rw [villeThresholdInf_geom_eq_pow hη1 T hκ, finHorizonAlphaBound_def]
      split_ifs with h'
      · exact exitBoundAlpha1_antitone_b0 hη1 hb0 T
      · exact absurd hcond h'
    · push Not at hcond
      have hκ : 0 ≤ 1 - ψ * η / (η - 1) :=
        (zero_le_one_sub_geom_ratio_iff (by linarith [hcond.1]) hη1).mpr hcond.2
      rw [villeThresholdInf_geom_eq_zero hη1 T hκ, finHorizonAlphaBound_def]
      split_ifs with h'
      · exfalso
        rcases h' with hδ0 | hηlt
        · exact not_lt_of_ge hcond.1 hδ0
        · exact not_lt_of_ge hcond.2 hηlt
      · have hden_pos : 0 < 1 + (ψ * η / (η - 1)) * (η ^ T - 1) := by
          have h1 : 0 ≤ ψ * η / (η - 1) := div_nonneg (mul_nonneg hψ (by linarith)) (by linarith)
          linarith [mul_nonneg h1 (sub_nonneg.mpr (one_le_pow₀ hη1.le : 1 ≤ η ^ T))]
        have heq_den : 1 - quadCBF Ω x₀ + (ψ * η / (η - 1)) * (η ^ T - 1) =
            (1 + (ψ * η / (η - 1)) * (η ^ T - 1)) - quadCBF Ω x₀ := by ring
        rw [heq_den, sub_div, div_self hden_pos.ne']
        exact exitBoundAlpha2_antitone_b0 hψ hη1 hb0 T
  rw [hint0] at hbase
  linarith

end GeometricDesign

/-! ### 4. Repaired Finite-Horizon Convex SDP and Big-M Risk Budgeting -/

section FinHorizonSDP

/-- **Repaired finite-horizon convex co-design feasibility**: matrix-slack covariance trace LMI
(accounting for `D`), corrected closed-loop transpose `Ω Aᵀ + Yᵀ Bᵀ`, unscaled initial ellipsoid
inclusion `fromBlocks R 1 1 Ω ≥ 0`, and polytopic safe-set inclusion `a_jᵀ Ω a_j ≤ 1`. -/
def IsFinHorizonFeasible {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιw] {q : ℕ} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (R : Matrix ιx ιx ℝ) (S : Matrix ιw ιw ℝ) (a : Fin q → ιx → ℝ)
    (β δ : ℝ) (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) : Prop :=
  Ω.PosDef ∧
    (∃ Λ : Matrix ιw ιw ℝ,
      0 ≤ Matrix.fromBlocks Λ
          (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S))ᵀ
          (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S)) Ω ∧
        Λ.trace ≤ β - δ) ∧
    0 ≤ Matrix.fromBlocks ((1 - β) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
    0 ≤ Matrix.fromBlocks R 1 1 Ω ∧
    ∀ j : Fin q, a j ⬝ᵥ Ω *ᵥ a j ≤ 1

/-- Definitional expansion of `IsFinHorizonFeasible`. -/
lemma isFinHorizonFeasible_def {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιw] {q : ℕ} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (R : Matrix ιx ιx ℝ) (S : Matrix ιw ιw ℝ) (a : Fin q → ιx → ℝ)
    (β δ : ℝ) (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) :
    IsFinHorizonFeasible A B D R S a β δ Ω Y =
      (Ω.PosDef ∧
        (∃ Λ : Matrix ιw ιw ℝ,
          0 ≤ Matrix.fromBlocks Λ
              (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S))ᵀ
              (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S)) Ω ∧
            Λ.trace ≤ β - δ) ∧
        0 ≤ Matrix.fromBlocks ((1 - β) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
        0 ≤ Matrix.fromBlocks R 1 1 Ω ∧
        ∀ j : Fin q, a j ⬝ᵥ Ω *ᵥ a j ≤ 1) := rfl

/-- Characterization of `IsFinHorizonFeasible`. -/
@[simp, grind =]
lemma isFinHorizonFeasible_iff {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιw] {q : ℕ} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (R : Matrix ιx ιx ℝ) (S : Matrix ιw ιw ℝ) (a : Fin q → ιx → ℝ)
    (β δ : ℝ) (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) :
    IsFinHorizonFeasible A B D R S a β δ Ω Y ↔
      Ω.PosDef ∧
        (∃ Λ : Matrix ιw ιw ℝ,
          0 ≤ Matrix.fromBlocks Λ
              (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S))ᵀ
              (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S)) Ω ∧
            Λ.trace ≤ β - δ) ∧
        0 ≤ Matrix.fromBlocks ((1 - β) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
        0 ≤ Matrix.fromBlocks R 1 1 Ω ∧
        ∀ j : Fin q, a j ⬝ᵥ Ω *ᵥ a j ≤ 1 := Iff.rfl

/-- The feasible set of `IsFinHorizonFeasible A B D R S a β δ` is jointly convex in `(Ω, Y)`. -/
theorem convex_setOf_isFinHorizonFeasible {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [Fintype ιw] {q : ℕ} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (R : Matrix ιx ιx ℝ) (S : Matrix ιw ιw ℝ) (a : Fin q → ιx → ℝ)
    (β δ : ℝ) :
    Convex ℝ {p : Matrix ιx ιx ℝ × Matrix ιu ιx ℝ |
      IsFinHorizonFeasible A B D R S a β δ p.1 p.2} := by
  rintro ⟨Ω₁, Y₁⟩ ⟨hΩ₁, ⟨Λ₁, hΛ₁, htr₁⟩, hLMI₁, hR₁, ha₁⟩
    ⟨Ω₂, Y₂⟩ ⟨hΩ₂, ⟨Λ₂, hΛ₂, htr₂⟩, hLMI₂, hR₂, ha₂⟩ a₀ b₀ ha₀ hb₀ hab
  change IsFinHorizonFeasible A B D R S a β δ (a₀ • Ω₁ + b₀ • Ω₂) (a₀ • Y₁ + b₀ • Y₂)
  obtain rfl : a₀ = 1 - b₀ := by linarith
  let DS := D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S)
  refine ⟨TauCeti.convex_setOfPred_posDef hΩ₁ hΩ₂ ha₀ hb₀ hab,
    ⟨(1 - b₀) • Λ₁ + b₀ • Λ₂, ?_, ?_⟩, ?_, ?_, fun j ↦ ?_⟩
  · rw [show Matrix.fromBlocks ((1 - b₀) • Λ₁ + b₀ • Λ₂) DSᵀ DS ((1 - b₀) • Ω₁ + b₀ • Ω₂) =
        (1 - b₀) • Matrix.fromBlocks Λ₁ DSᵀ DS Ω₁ + b₀ • Matrix.fromBlocks Λ₂ DSᵀ DS Ω₂ by
      ext (i | i) (j | j) <;>
        simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; all_goals ring,
      Matrix.nonneg_iff_posSemidef]
    exact (hΛ₁.posSemidef.smul ha₀).add (hΛ₂.posSemidef.smul hb₀)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  · rw [show Matrix.fromBlocks ((1 - β) • ((1 - b₀) • Ω₁ + b₀ • Ω₂))
          (((1 - b₀) • Ω₁ + b₀ • Ω₂) * Aᵀ + ((1 - b₀) • Y₁ + b₀ • Y₂)ᵀ * Bᵀ)
          (A * ((1 - b₀) • Ω₁ + b₀ • Ω₂) + B * ((1 - b₀) • Y₁ + b₀ • Y₂))
          ((1 - b₀) • Ω₁ + b₀ • Ω₂) =
        (1 - b₀) • Matrix.fromBlocks ((1 - β) • Ω₁) (Ω₁ * Aᵀ + Y₁ᵀ * Bᵀ) (A * Ω₁ + B * Y₁) Ω₁ +
        b₀ • Matrix.fromBlocks ((1 - β) • Ω₂) (Ω₂ * Aᵀ + Y₂ᵀ * Bᵀ) (A * Ω₂ + B * Y₂) Ω₂ by
      ext (i | i) (j | j) <;> simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.transpose_add, Matrix.transpose_smul]; all_goals ring,
      Matrix.nonneg_iff_posSemidef]
    exact (hLMI₁.posSemidef.smul ha₀).add (hLMI₂.posSemidef.smul hb₀)
  · rw [show Matrix.fromBlocks R 1 1 ((1 - b₀) • Ω₁ + b₀ • Ω₂) =
        (1 - b₀) • Matrix.fromBlocks R 1 1 Ω₁ + b₀ • Matrix.fromBlocks R 1 1 Ω₂ by
      ext (i | i) (j | j) <;>
        simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; all_goals ring,
      Matrix.nonneg_iff_posSemidef]
    exact (hR₁.posSemidef.smul ha₀).add (hR₂.posSemidef.smul hb₀)
  · simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]; nlinarith [ha₁ j, ha₂ j]

private lemma zero_le_fromBlocks_iff_of_posDef₂₂ {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] (X : Matrix m m ℝ) (B : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosDef) : 0 ≤ Matrix.fromBlocks X B Bᵀ C ↔ B * C⁻¹ * Bᵀ ≤ X := by
  have : Fintype m := Fintype.ofFinite m
  classical
  let _ : Invertible C := hC.isUnit.invertible
  have hB : Bᵀ = Bᴴ := (conjTranspose_eq_transpose_of_trivial B).symm
  rw [Matrix.le_iff, sub_zero, Matrix.le_iff, hB, hC.fromBlocks₂₂ X B, ← hB]

private lemma sqrt_transpose_self {ιw : Type*} [Fintype ιw] (S : Matrix ιw ιw ℝ) :
    (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S)ᵀ =
      (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S) := by
  let _ : DecidableEq ιw := Classical.decEq ιw
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq]

/-- Exact equivalence between the matrix-slack covariance LMI and the trace inequality
`Tr(Dᵀ Ω⁻¹ D S) ≤ β - δ` when `Ω ≻ 0` and `S ⪰ 0`. -/
theorem covLMI_iff_trace_le {ιx ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιw]
    (D : Matrix ιx ιw ℝ) {S : Matrix ιw ιw ℝ} (hS : S.PosSemidef)
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) (β δ : ℝ) :
    (∃ Λ : Matrix ιw ιw ℝ,
        0 ≤ Matrix.fromBlocks Λ
            (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S))ᵀ
            (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S)) Ω ∧
          Λ.trace ≤ β - δ) ↔
      (Dᵀ * Ω⁻¹ * D * S).trace ≤ β - δ := by
  let _ : DecidableEq ιw := Classical.decEq ιw
  have hS_eq : (D * CFC.sqrt S)ᵀ * Ω⁻¹ * (D * CFC.sqrt S) =
      CFC.sqrt S * (Dᵀ * Ω⁻¹ * D) * CFC.sqrt S := by
    rw [Matrix.transpose_mul, sqrt_transpose_self S]; simp only [Matrix.mul_assoc]
  have htr : (CFC.sqrt S * (Dᵀ * Ω⁻¹ * D) * CFC.sqrt S).trace = (Dᵀ * Ω⁻¹ * D * S).trace :=
    hS.trace_sqrt_mul_mul_sqrt (Dᵀ * Ω⁻¹ * D)
  have hblock : ∀ Λ : Matrix ιw ιw ℝ,
      0 ≤ Matrix.fromBlocks Λ (D * CFC.sqrt S)ᵀ (D * CFC.sqrt S) Ω ↔
        (D * CFC.sqrt S)ᵀ * Ω⁻¹ * (D * CFC.sqrt S) ≤ Λ := fun Λ ↦ by
    have hT : ((D * CFC.sqrt S)ᵀ)ᵀ = D * CFC.sqrt S := transpose_transpose _
    conv_lhs => rw [← hT]
    simpa only [transpose_transpose] using
      zero_le_fromBlocks_iff_of_posDef₂₂ Λ (D * CFC.sqrt S)ᵀ hΩ
  constructor
  · rintro ⟨Λ, hLMI, htrΛ⟩
    have hpsd : (Λ - CFC.sqrt S * (Dᵀ * Ω⁻¹ * D) * CFC.sqrt S).PosSemidef := by
      rw [← hS_eq]; exact Matrix.le_iff.mp ((hblock Λ).mp hLMI)
    have hdiff_nn := hpsd.trace_nonneg
    rw [Matrix.trace_sub, htr] at hdiff_nn
    linarith
  · intro htr_le
    exact ⟨CFC.sqrt S * (Dᵀ * Ω⁻¹ * D) * CFC.sqrt S, by rw [hblock, hS_eq], by rwa [htr]⟩

/-- In scalar disturbance dimension (`Unique ιw`), the repaired matrix-slack covariance LMI is
equivalent to the scalar `λ • 1` form. -/
theorem covLMI_iff_scalar_unique {ιx ιw : Type*} [Finite ιx] [Fintype ιw] [DecidableEq ιw]
    [Unique ιw] (D : Matrix ιx ιw ℝ) (S : Matrix ιw ιw ℝ)
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) (β δ : ℝ) :
    (∃ Λ : Matrix ιw ιw ℝ,
        0 ≤ Matrix.fromBlocks Λ
            (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S))ᵀ
            (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S)) Ω ∧
          Λ.trace ≤ β - δ) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        0 ≤ Matrix.fromBlocks (lam • (1 : Matrix ιw ιw ℝ))
            (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S))ᵀ
            (D * (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S)) Ω ∧
          lam ≤ β - δ := by
  have : Fintype ιx := Fintype.ofFinite ιx
  classical
  let cS : Matrix ιw ιw ℝ := (let _ : DecidableEq ιw := Classical.decEq ιw; CFC.sqrt S)
  constructor
  · rintro ⟨Λ, hLMI, htr⟩
    refine ⟨Λ default default, ?_, ?_, ?_⟩
    · have hpsd : Λ.PosSemidef := by
        have h1 : ((D * cS)ᵀ * Ω⁻¹ * (D * cS)).PosSemidef := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            hΩ.inv.posSemidef.conjTranspose_mul_mul_same (D * cS)
        have hL' : 0 ≤ Matrix.fromBlocks Λ (D * cS)ᵀ ((D * cS)ᵀ)ᵀ Ω := by
          simpa only [transpose_transpose] using hLMI
        have hle := (zero_le_fromBlocks_iff_of_posDef₂₂ Λ (D * cS)ᵀ hΩ).mp hL'
        simpa only [transpose_transpose, add_sub_cancel] using h1.add (Matrix.le_iff.mp hle)
      simpa only [star_trivial] using hpsd.diag_nonneg
    · convert hLMI using 3
      ext i j; rw [Unique.eq_default i, Unique.eq_default j]; simp
    · simpa [Matrix.trace] using htr
  · rintro ⟨lam, _, hLMI, hlam⟩
    exact ⟨lam • 1, hLMI, by simpa [Matrix.trace] using hlam⟩

/-- Unscaled initial-set LMI `0 ≤ fromBlocks R 1 1 Ω` implies `σ ≤ quadCBF Ω x` for every
`x ∈ ellipsoidalInitSet R σ`. -/
theorem quadCBF_ge_of_fromBlocks_le {ιx : Type*} [Fintype ιx] [DecidableEq ιx]
    {R Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) (hLMI : 0 ≤ Matrix.fromBlocks R 1 1 Ω)
    {σ : ℝ} {x : EuclideanSpace ℝ ιx} (hx : x ∈ ellipsoidalInitSet R σ) :
    σ ≤ quadCBF Ω x := by
  have hLMI' : 0 ≤ Matrix.fromBlocks R (1 : Matrix ιx ιx ℝ) (1 : Matrix ιx ιx ℝ)ᵀ Ω := by
    rwa [transpose_one]
  have hinv_le : Ω⁻¹ ≤ R := by
    simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using
      (zero_le_fromBlocks_iff_of_posDef₂₂ R 1 hΩ).mp hLMI'
  have hquad : 0 ≤ x.ofLp ⬝ᵥ (R - Ω⁻¹) *ᵥ x.ofLp :=
    (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg x.ofLp
  rw [sub_mulVec, dotProduct_sub] at hquad
  rw [mem_ellipsoidalInitSet_iff] at hx
  rw [quadCBF_def]
  linarith

/-- Polytopic safe-set LMI `∀ j, a_jᵀ Ω a_j ≤ 1` implies
`quadraticEllipsoid 0 Ω ⊆ polytopicSafeSet a` when `Ω ≻ 0`. -/
theorem quadraticEllipsoid_subset_polytopicSafeSet_of_dotProduct_le {ιx : Type*} [Fintype ιx]
    [DecidableEq ιx] {q : ℕ} {a : Fin q → ιx → ℝ} {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    (ha : ∀ j : Fin q, a j ⬝ᵥ Ω *ᵥ a j ≤ 1) :
    Matrix.quadraticEllipsoid 0 Ω ⊆ polytopicSafeSet a := by
  intro x hx
  let E := CFC.sqrt Ω
  have hfac : Ω = E * Eᵀ := hΩ.posSemidef.sqrt_mul_transpose_sqrt.symm
  obtain ⟨u, hu, rfl⟩ := Matrix.mem_factorizedEllipsoid_iff.mp
    ((Matrix.mem_quadraticEllipsoid_iff_mem_factorizedEllipsoid hΩ hfac).mp hx)
  rw [zero_add, mem_polytopicSafeSet_iff]
  intro j
  let aj : EuclideanSpace ℝ ιx := WithLp.toLp 2 (a j)
  have hinner : a j ⬝ᵥ (E.toEuclideanLin u).ofLp = ⟪Eᵀ.toEuclideanLin aj, u⟫_ℝ := by
    have hdot : a j ⬝ᵥ (E.toEuclideanLin u).ofLp = ⟪aj, E.toEuclideanLin u⟫_ℝ := by
      rw [real_inner_comm, PiLp.inner_apply]
      simp [aj, dotProduct]
    rw [hdot, ← Matrix.inner_toEuclideanLin_eq_inner_transpose E aj u]
  have hnorm_aj : ‖Eᵀ.toEuclideanLin aj‖ ≤ 1 := by
    have hsq : ‖Eᵀ.toEuclideanLin aj‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.inner_toEuclideanLin_eq_inner_transpose,
        transpose_transpose, ← Matrix.mul_toEuclideanLin_apply, ← hfac, real_inner_comm,
        Matrix.inner_toEuclideanLin_eq_dotProduct]
      exact ha j
    nlinarith [norm_nonneg (Eᵀ.toEuclideanLin aj)]
  have hle1 : |⟪Eᵀ.toEuclideanLin aj, u⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hnorm_aj hu (norm_nonneg u) zero_le_one).trans_eq (one_mul 1))
  rw [abs_le] at hle1
  linarith [hinner, hle1.1]

private lemma continuous_linearFeedback {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx] [Finite ιu]
    (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) :
    Continuous (linearFeedback Ω Y) := by
  have : Fintype ιu := Fintype.ofFinite ιu
  have hfn : linearFeedback Ω Y = (Y * Ω⁻¹).toEuclideanLin := funext (linearFeedback_def Ω Y)
  rw [hfn]
  exact (Y * Ω⁻¹).toEuclideanLin.continuous_of_finiteDimensional

variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
  [Fintype ιw] [DecidableEq ιw]

/-- Exact one-step conditional expectation identity for `⟪x_{t+1}, Ω⁻¹ x_{t+1}⟫` under linear
state feedback `u(x) = Y Ω⁻¹ x` and `IsDisturbanceLaw`. -/
theorem condExp_quadForm_closedLoopTraj_linearFeedback {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) (Y : Matrix ιu ιx ℝ)
    (x₀ : EuclideanSpace ℝ ιx) {P : Measure Ωs} [IsProbabilityMeasure P]
    {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0} (hw : IsDisturbanceLaw P w c) (t : ℕ) :
    P[(fun ω ↦
      ⟪closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) (t + 1),
        Ω⁻¹.toEuclideanLin
          (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) (t + 1))⟫_ℝ) |
      disturbanceFiltration w hw.1 t] =ᵐ[P]
    fun ω ↦
      ⟪closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t,
        ((A + B * (Y * Ω⁻¹))ᵀ * Ω⁻¹ * (A + B * (Y * Ω⁻¹))).toEuclideanLin
          (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t)⟫_ℝ +
        (Dᵀ * Ω⁻¹ * D * disturbanceCov P w).trace := by
  let x : ℕ → Ωs → EuclideanSpace ℝ ιx :=
    fun k ω ↦ closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun r ↦ w r ω) k
  let ℱ := disturbanceFiltration w hw.1
  let Atilde := A + B * (Y * Ω⁻¹)
  let T1 : Ωs → ℝ := fun ω ↦ ⟪x t ω, (Atildeᵀ * Ω⁻¹ * Atilde).toEuclideanLin (x t ω)⟫_ℝ
  let T2 : Ωs → ℝ := fun ω ↦ 2 * ⟪Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin (x t ω)),
    D.toEuclideanLin (w t ω)⟫_ℝ
  let T3 : Ωs → ℝ := fun ω ↦ ⟪(Dᵀ * Ω⁻¹ * D).toEuclideanLin (w t ω), w t ω⟫_ℝ
  have hx_adp : StronglyAdapted ℱ x :=
    stronglyAdapted_closedLoopTraj A B D (continuous_linearFeedback Ω Y).measurable x₀ hw.1
  have hT1_meas : StronglyMeasurable[ℱ t] T1 := (hx_adp t).inner
    ((Atildeᵀ * Ω⁻¹ * Atilde).toEuclideanLin.continuous_of_finiteDimensional.comp_stronglyMeasurable
      (hx_adp t))
  have hx2 := memLp_closedLoopTraj_linearFeedback A B D Ω Y x₀ hw t 2
  have hw2 := hw.memLp_two t
  have hT1_int : Integrable T1 P := integrable_quadForm_closedLoopTraj_linearFeedback
    A B D Ω Y x₀ hw (Atildeᵀ * Ω⁻¹ * Atilde) t
  have hf2 : MemLp (fun ω ↦ Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin (x t ω))) 2 P :=
    Ω⁻¹.toEuclideanLin.toContinuousLinearMap.comp_memLp'
      (Atilde.toEuclideanLin.toContinuousLinearMap.comp_memLp' hx2)
  have hg2 : MemLp (fun ω ↦ D.toEuclideanLin (w t ω)) 2 P :=
    D.toEuclideanLin.toContinuousLinearMap.comp_memLp' hw2
  have hT2_int : Integrable T2 P := (integrable_inner_of_memLp_two hf2 hg2).const_mul 2
  have hT3_int : Integrable T3 P := integrable_inner_of_memLp_two
    ((Dᵀ * Ω⁻¹ * D).toEuclideanLin.toContinuousLinearMap.comp_memLp' hw2) hw2
  have hexp : (fun ω ↦ ⟪x (t + 1) ω, Ω⁻¹.toEuclideanLin (x (t + 1) ω)⟫_ℝ) = (T1 + T2) + T3 := by
    refine funext fun ω ↦ ?_
    have hsucc := closedLoopTraj_linearFeedback_succ A B D Ω Y x₀ (fun k ↦ w k ω) t
    change ⟪x (t + 1) ω, Ω⁻¹.toEuclideanLin (x (t + 1) ω)⟫_ℝ = (T1 + T2 + T3) ω
    dsimp only [x]
    rw [hsucc, Ω⁻¹.toEuclideanLin.map_add, inner_add_left, inner_add_right, inner_add_right]
    have h1 : ⟪Atilde.toEuclideanLin (x t ω),
        Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin (x t ω))⟫_ℝ = T1 ω := by
      simpa only [T1, conjTranspose_eq_transpose_of_trivial] using
        Matrix.inner_toEuclideanLin_toEuclideanLin Atilde Ω⁻¹ (x t ω)
    have hcross : ⟪D.toEuclideanLin (w t ω), Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin (x t ω))⟫_ℝ =
        ⟪Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin (x t ω)), D.toEuclideanLin (w t ω)⟫_ℝ :=
      real_inner_comm _ _
    have hsym : ⟪Atilde.toEuclideanLin (x t ω), Ω⁻¹.toEuclideanLin (D.toEuclideanLin (w t ω))⟫_ℝ =
        ⟪Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin (x t ω)), D.toEuclideanLin (w t ω)⟫_ℝ :=
      (Matrix.inner_toEuclideanLin_comm_of_isSymm hΩ.inv.isHermitian.isSymm _ _).trans
        (real_inner_comm _ _)
    have h3 : ⟪D.toEuclideanLin (w t ω), Ω⁻¹.toEuclideanLin (D.toEuclideanLin (w t ω))⟫_ℝ =
        T3 ω := by
      have ht := Matrix.inner_toEuclideanLin_toEuclideanLin D Ω⁻¹ (w t ω)
      rw [conjTranspose_eq_transpose_of_trivial] at ht
      rw [ht, real_inner_comm]
    dsimp only [Pi.add_apply, T2]
    rw [h1, hcross, hsym, h3]; ring
  have hCE1 : P[T1 | ℱ t] =ᵐ[P] T1 :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) hT1_meas hT1_int)
  have hind := indep_comap_disturbanceFiltration hw.1 hw.2.1 t
  have hCE2 : P[T2 | ℱ t] =ᵐ[P] 0 := by
    let f : Ωs → EuclideanSpace ℝ ιx := fun ω ↦ Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin (x t ω))
    let gD : Ωs → EuclideanSpace ℝ ιx := fun ω ↦ D.toEuclideanLin (w t ω)
    have hf_meas : StronglyMeasurable[ℱ t] f :=
      Ω⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp_stronglyMeasurable
        (Atilde.toEuclideanLin.continuous_of_finiteDimensional.comp_stronglyMeasurable (hx_adp t))
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hf_meas
      (integrable_inner_of_memLp_two hf2 hg2) (hg2.integrable one_le_two)
    have hgD_meas : StronglyMeasurable[MeasurableSpace.comap (w t) inferInstance] gD :=
      D.toEuclideanLin.continuous_of_finiteDimensional.comp_stronglyMeasurable
        (Measurable.of_comap_le le_rfl).stronglyMeasurable
    have hce_gD := condExp_indep_eq (hw.1 t).comap_le (ℱ.le t) hgD_meas hind
    have hint_gD : ∫ ω, gD ω ∂P = 0 := by
      have hcomm := D.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
        (hw2.integrable one_le_two)
      change ∫ ω, D.toEuclideanLin.toContinuousLinearMap (w t ω) ∂P = 0
      rw [hcomm, hw.2.2.2.1 t, map_zero]
    have hsm : P[T2 | ℱ t] =ᵐ[P] (2 : ℝ) • P[(fun ω ↦ ⟪f ω, gD ω⟫_ℝ) | ℱ t] :=
      condExp_smul (2 : ℝ) (fun ω ↦ ⟪f ω, gD ω⟫_ℝ) (ℱ t)
    filter_upwards [hsm, hpull, hce_gD] with ω h1 h2 h3
    have h2' : P[(fun ω' ↦ ⟪f ω', gD ω'⟫_ℝ) | ℱ t] ω = ⟪f ω, P[gD | ℱ t] ω⟫_ℝ := h2
    have h3' : P[gD | ℱ t] ω = 0 := by simpa only [hint_gD] using h3
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1, h2', h3', inner_zero_right, mul_zero]
  have hCE3 : P[T3 | ℱ t] =ᵐ[P] fun _ ↦ (Dᵀ * Ω⁻¹ * D * disturbanceCov P w).trace := by
    have hT3_meas : StronglyMeasurable[MeasurableSpace.comap (w t) inferInstance] T3 :=
      ((Dᵀ * Ω⁻¹ * D).toEuclideanLin.continuous_of_finiteDimensional.inner continuous_id
        ).comp_stronglyMeasurable (Measurable.of_comap_le le_rfl).stronglyMeasurable
    have hce3 := condExp_indep_eq (hw.1 t).comap_le (ℱ.le t) hT3_meas hind
    have hint3 : ∫ ω, T3 ω ∂P = (Dᵀ * Ω⁻¹ * D * disturbanceCov P w).trace :=
      hw.integral_inner_eq_trace t (Dᵀ * Ω⁻¹ * D)
    filter_upwards [hce3] with ω hω
    simpa only [hint3] using hω
  have hadd1 := condExp_add (hT1_int.add hT2_int) hT3_int (ℱ t)
  have hadd2 := condExp_add hT1_int hT2_int (ℱ t)
  rw [hexp]
  filter_upwards [hadd1, hadd2, hCE1, hCE2, hCE3] with ω ha1 ha2 h1 h2 h3
  have ha1' : P[(T1 + T2) + T3 | ℱ t] ω = P[T1 + T2 | ℱ t] ω + P[T3 | ℱ t] ω := ha1
  have ha2' : P[T1 + T2 | ℱ t] ω = P[T1 | ℱ t] ω + P[T2 | ℱ t] ω := ha2
  have h2' : P[T2 | ℱ t] ω = 0 := h2
  rw [ha1', ha2', h1, h2', h3, add_zero]

/-- Any feasible solution of the repaired finite-horizon SDP certifies `SatisfiesStochasticCBF`
under `IsDisturbanceLaw` with covariance `disturbanceCov P w`. -/
theorem satisfiesStochasticCBF_of_isFinHorizonFeasible {q : ℕ} {Ωs : Type*}
    {mΩ : MeasurableSpace Ωs} {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {R : Matrix ιx ιx ℝ} {a : Fin q → ιx → ℝ} {β δ : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    {P : Measure Ωs} [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c)
    (hFeas : IsFinHorizonFeasible A B D R (disturbanceCov P w) a β δ Ω Y)
    (x₀ : EuclideanSpace ℝ ιx) (T : ℕ) :
    SatisfiesStochasticCBF A B D (linearFeedback Ω Y) x₀ P w hw.1 Ω β δ T := by
  obtain ⟨hΩ, hcov, hstepLMI, -, -⟩ := hFeas
  have htr : (Dᵀ * Ω⁻¹ * D * disturbanceCov P w).trace ≤ β - δ :=
    (covLMI_iff_trace_le D hw.disturbanceCov_posSemidef hΩ β δ).mp hcov
  let Atilde := A + B * (Y * Ω⁻¹)
  have hAΩ : A * Ω + B * Y = Atilde * Ω := by
    let _ : Invertible Ω := hΩ.isUnit.invertible
    dsimp only [Atilde]
    rw [Matrix.add_mul, Matrix.mul_assoc B, Matrix.mul_assoc Y, Matrix.inv_mul_of_invertible,
      Matrix.mul_one]
  have hAΩT : Ω * Aᵀ + Yᵀ * Bᵀ = (Atilde * Ω)ᵀ := by
    rw [← hAΩ, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hΩ.isHermitian.isSymm.eq]
  have hstepLMI' : 0 ≤ Matrix.fromBlocks ((1 - β) • Ω) (Atilde * Ω)ᵀ ((Atilde * Ω)ᵀ)ᵀ Ω := by
    simpa only [transpose_transpose, hAΩ, hAΩT] using hstepLMI
  have hschur := (zero_le_fromBlocks_iff_of_posDef₂₂ ((1 - β) • Ω) (Atilde * Ω)ᵀ hΩ).mp hstepLMI'
  have hle0 : (Atilde * Ω)ᵀ * Ω⁻¹ * (Atilde * Ω) - (1 - β) • Ω ≤ 0 := by
    rw [Matrix.le_iff] at hschur ⊢
    simpa only [zero_sub, neg_sub, transpose_transpose] using hschur
  have hcong := Matrix.transpose_mul_mul_le_zero_of_le_zero hle0 Ω⁻¹
  have hmat_le : Atildeᵀ * Ω⁻¹ * Atilde ≤ (1 - β) • Ω⁻¹ := by
    let _ : Invertible Ω := hΩ.isUnit.invertible
    have hcalc : (Ω⁻¹)ᵀ * ((Atilde * Ω)ᵀ * Ω⁻¹ * (Atilde * Ω) - (1 - β) • Ω) * Ω⁻¹ =
        Atildeᵀ * Ω⁻¹ * Atilde - (1 - β) • Ω⁻¹ := by
      rw [hΩ.inv.isHermitian.isSymm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul,
        hΩ.isHermitian.isSymm.eq, Matrix.mul_smul, Matrix.smul_mul]
      have hL : Ω⁻¹ * (Ω * Atildeᵀ * Ω⁻¹ * (Atilde * Ω)) * Ω⁻¹ = Atildeᵀ * Ω⁻¹ * Atilde := by
        calc Ω⁻¹ * (Ω * Atildeᵀ * Ω⁻¹ * (Atilde * Ω)) * Ω⁻¹
            = (Ω⁻¹ * Ω) * Atildeᵀ * Ω⁻¹ * Atilde * (Ω * Ω⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Atildeᵀ * Ω⁻¹ * Atilde := by
              rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
                Matrix.mul_one]
      rw [hL, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rw [hcalc, Matrix.le_iff, zero_sub, neg_sub] at hcong
    exact Matrix.le_iff.mpr hcong
  have hint : ∀ t < T, Integrable (fun ω ↦
      ⟪closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) (t + 1),
        Ω⁻¹.toEuclideanLin
          (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) (t + 1))⟫_ℝ) P :=
    fun t _ ↦ integrable_quadForm_closedLoopTraj_linearFeedback A B D Ω Y x₀ hw Ω⁻¹ (t + 1)
  refine (satisfiesStochasticCBF_iff_condExp_quadForm_le hint).mpr fun t _ ↦ ?_
  filter_upwards [condExp_quadForm_closedLoopTraj_linearFeedback A B D hΩ Y x₀ hw t] with ω hce
  rw [hce]
  let xt := closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t
  have hdiff : 0 ≤ xt.ofLp ⬝ᵥ ((1 - β) • Ω⁻¹ - Atildeᵀ * Ω⁻¹ * Atilde) *ᵥ xt.ofLp :=
    (Matrix.le_iff.mp hmat_le).dotProduct_mulVec_nonneg xt.ofLp
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    ← Matrix.inner_toEuclideanLin_eq_dotProduct,
    ← Matrix.inner_toEuclideanLin_eq_dotProduct] at hdiff
  change ⟪xt, (Atildeᵀ * Ω⁻¹ * Atilde).toEuclideanLin xt⟫_ℝ +
      (Dᵀ * Ω⁻¹ * D * disturbanceCov P w).trace ≤
    (1 - β) * ⟪xt, Ω⁻¹.toEuclideanLin xt⟫_ℝ + (β - δ)
  linarith

/-- **Repaired finite-horizon convex co-design theorem** for an arbitrary rate parameter
`η ∈ (1, 1 / (1 - β)]`: any feasible solution `(Ω, Y)` of the repaired SDP produces a linear
controller `u(x) = Y Ω⁻¹ x` certifying `(1 - finHorizonAlphaBound β δ σ T η)`-safety from
`ellipsoidalInitSet R σ` into `polytopicSafeSet a`. -/
theorem finHorizon_convex_design {q : ℕ} {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {R : Matrix ιx ιx ℝ} {a : Fin q → ιx → ℝ}
    {β δ σ η : ℝ} (hβ1 : β < 1) (hδ : δ ≤ β) (hη1 : 1 < η) (hη2 : η ≤ 1 / (1 - β))
    {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} {P : Measure Ωs} [IsProbabilityMeasure P]
    {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0} (hw : IsDisturbanceLaw P w c)
    (hFeas : IsFinHorizonFeasible A B D R (disturbanceCov P w) a β δ Ω Y) (T : ℕ) :
    IsFinHorizonSafe A B D (linearFeedback Ω Y) (ellipsoidalInitSet R σ)
      (polytopicSafeSet a) P w T (finHorizonAlphaBound β δ σ T η) := by
  rw [isFinHorizonSafe_def]
  intro x₀ hx₀
  have hcbf := satisfiesStochasticCBF_of_isFinHorizonFeasible hw hFeas x₀ T
  obtain ⟨hΩ, -, -, hinitLMI, hsafeLMI⟩ := hFeas
  have hb0 := quadCBF_ge_of_fromBlocks_le hΩ hinitLMI hx₀
  have hsub_safe := quadraticEllipsoid_subset_polytopicSafeSet_of_dotProduct_le hΩ hsafeLMI
  have hint : ∀ t ≤ T, Integrable (fun ω ↦
      ⟪closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t,
        Ω⁻¹.toEuclideanLin
          (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t)⟫_ℝ) P :=
    fun t _ ↦ integrable_quadForm_closedLoopTraj_linearFeedback A B D Ω Y x₀ hw Ω⁻¹ t
  have hprob := prob_closedLoopTraj_in_ellipsoid_ge_geom (continuous_linearFeedback Ω Y).measurable
    hΩ hβ1 hδ hη1 hη2 hint hcbf hb0
  have hevent : {ω | ∀ t ≤ T, closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t ∈
      Matrix.quadraticEllipsoid 0 Ω} ⊆
      {ω | ∀ t ≤ T, closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t ∈
        polytopicSafeSet a} := fun ω hω t ht ↦ hsub_safe (hω t ht)
  exact hprob.trans (measureReal_mono hevent (measure_ne_top P _))

/-- Optimal finite-horizon exit probability upper bound evaluated at `η★`. -/
def finHorizonOptAlpha (β δ σ : ℝ) (T : ℕ) : ℝ :=
  if δ < 0 then (1 - σ) * (1 - β) ^ T + (β - δ) * ∑ i ∈ Finset.range T, (1 - β) ^ i
  else 1 - σ * (1 - β + δ) ^ T

/-- Definitional formula for `finHorizonOptAlpha`. -/
lemma finHorizonOptAlpha_def (β δ σ : ℝ) (T : ℕ) :
    finHorizonOptAlpha β δ σ T =
      if δ < 0 then (1 - σ) * (1 - β) ^ T + (β - δ) * ∑ i ∈ Finset.range T, (1 - β) ^ i
      else 1 - σ * (1 - β + δ) ^ T := rfl

/-- Optimal-rate finite-horizon safety theorem evaluating `finHorizon_convex_design` at `η★`. -/
theorem finHorizon_convex_design_opt {q : ℕ} {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {R : Matrix ιx ιx ℝ} {a : Fin q → ιx → ℝ} {β δ σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ : δ ≤ β) {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    {P : Measure Ωs} [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c)
    (hFeas : IsFinHorizonFeasible A B D R (disturbanceCov P w) a β δ Ω Y) (T : ℕ) :
    IsFinHorizonSafe A B D (linearFeedback Ω Y) (ellipsoidalInitSet R σ)
      (polytopicSafeSet a) P w T (finHorizonOptAlpha β δ σ T) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hη_opt : 1 < 1 / (1 - β) := by rw [one_lt_div h1β]; linarith
  by_cases hδ0 : δ < 0
  · have hsafe := finHorizon_convex_design (σ := σ) hβ1 hδ hη_opt le_rfl hw hFeas T
    have hbd : finHorizonAlphaBound β δ σ T (1 / (1 - β)) = finHorizonOptAlpha β δ σ T := by
      rw [finHorizonAlphaBound_def, finHorizonOptAlpha_def]
      simp only [hδ0, true_or, ↓reduceIte, exitBoundAlpha1_eval_opt hβ0 hβ1 T]
    rwa [hbd] at hsafe
  · push Not at hδ0
    by_cases hδβ : δ = β
    · subst δ
      have hsafe := finHorizon_convex_design (σ := σ) hβ1 le_rfl hη_opt le_rfl hw hFeas T
      have hbd : finHorizonAlphaBound β β σ T (1 / (1 - β)) = finHorizonOptAlpha β β σ T := by
        have hnot1 : ¬ (β < 0 ∨ 1 / (1 - β) < 1 / (1 - (β - β))) := by
          push Not
          refine ⟨hβ0.le, ?_⟩
          simpa [sub_self, sub_zero, div_one] using hη_opt.le
        have hnot2 : ¬ β < 0 := not_lt_of_ge hβ0.le
        rw [finHorizonAlphaBound_def, finHorizonOptAlpha_def]
        split_ifs
        simp [exitBoundAlpha2_zero_left]
      rwa [hbd] at hsafe
    · have hψ0 : 0 < β - δ := sub_pos.mpr (lt_of_le_of_ne hδ hδβ)
      have hψ1 : β - δ < 1 := by linarith
      have hη1 : 1 < 1 / (1 - (β - δ)) := by rw [one_lt_div (sub_pos.mpr hψ1)]; linarith
      have hη2 : 1 / (1 - (β - δ)) ≤ 1 / (1 - β) :=
        one_div_le_one_div_of_le h1β (by linarith)
      have hsafe := finHorizon_convex_design (σ := σ) hβ1 hδ hη1 hη2 hw hFeas T
      have hbd : finHorizonAlphaBound β δ σ T (1 / (1 - (β - δ))) =
          finHorizonOptAlpha β δ σ T := by
        have hnot1 : ¬ (δ < 0 ∨ 1 / (1 - (β - δ)) < 1 / (1 - (β - δ))) := by
          push Not; exact ⟨hδ0, le_rfl⟩
        have hnot2 : ¬ δ < 0 := not_lt_of_ge hδ0
        rw [finHorizonAlphaBound_def, finHorizonOptAlpha_def]
        split_ifs
        rw [exitBoundAlpha2_eval_opt hψ0 hψ1 T, show 1 - (β - δ) = 1 - β + δ by ring]
      rwa [hbd] at hsafe

/-- First affine big-M constant `θ₁ = (1 - β)^T`. -/
def bigMTheta1 (β : ℝ) (T : ℕ) : ℝ := (1 - β) ^ T
/-- Definitional formula for `bigMTheta1`. -/
lemma bigMTheta1_def (β : ℝ) (T : ℕ) : bigMTheta1 β T = (1 - β) ^ T := rfl
/-- Second affine big-M constant `θ₂ = (1 - β)^T + β ∑_{i=0}^{T-1} (1 - β)^i`. -/
def bigMTheta2 (β : ℝ) (T : ℕ) : ℝ := (1 - β) ^ T + β * ∑ i ∈ Finset.range T, (1 - β) ^ i
/-- Definitional formula for `bigMTheta2`. -/
lemma bigMTheta2_def (β : ℝ) (T : ℕ) :
    bigMTheta2 β T = (1 - β) ^ T + β * ∑ i ∈ Finset.range T, (1 - β) ^ i := rfl
/-- Third affine big-M constant `θ₃ = ∑_{i=0}^{T-1} (1 - β)^i`. -/
def bigMTheta3 (β : ℝ) (T : ℕ) : ℝ := ∑ i ∈ Finset.range T, (1 - β) ^ i
/-- Definitional formula for `bigMTheta3`. -/
lemma bigMTheta3_def (β : ℝ) (T : ℕ) :
    bigMTheta3 β T = ∑ i ∈ Finset.range T, (1 - β) ^ i := rfl
/-- Fourth affine big-M constant `θ₄ = ((1 - αbar) / σ)^{1/T}`. -/
def bigMTheta4 (σ αbar : ℝ) (T : ℕ) : ℝ := ((1 - αbar) / σ) ^ ((T : ℝ)⁻¹)
/-- Definitional formula for `bigMTheta4`. -/
lemma bigMTheta4_def (σ αbar : ℝ) (T : ℕ) :
    bigMTheta4 σ αbar T = ((1 - αbar) / σ) ^ ((T : ℝ)⁻¹) := rfl

/-- **Repaired big-M risk-budgeting feasibility** enforcing `finHorizonOptAlpha β δ σ T ≤ αbar`
using binary variable `z : Fin 2` (`z = 1` when `δ ≥ 0`, `z = 0` when `δ ≤ 0`). -/
def IsBigMFeasible (β σ αbar : ℝ) (T : ℕ) (M δ : ℝ) (z : Fin 2) : Prop :=
  β - 1 < δ ∧ δ ≤ β ∧ -M * (1 - (z.val : ℝ)) ≤ δ ∧ δ ≤ M * (z.val : ℝ) ∧
    bigMTheta2 β T - bigMTheta1 β T * σ - αbar - bigMTheta3 β T * δ ≤ M * (z.val : ℝ) ∧
    bigMTheta4 σ αbar T + β - 1 - δ ≤ M * (1 - (z.val : ℝ))

/-- Definitional expansion of `IsBigMFeasible`. -/
lemma isBigMFeasible_def (β σ αbar : ℝ) (T : ℕ) (M δ : ℝ) (z : Fin 2) :
    IsBigMFeasible β σ αbar T M δ z =
      (β - 1 < δ ∧ δ ≤ β ∧ -M * (1 - (z.val : ℝ)) ≤ δ ∧ δ ≤ M * (z.val : ℝ) ∧
        bigMTheta2 β T - bigMTheta1 β T * σ - αbar - bigMTheta3 β T * δ ≤ M * (z.val : ℝ) ∧
        bigMTheta4 σ αbar T + β - 1 - δ ≤ M * (1 - (z.val : ℝ))) := rfl

private lemma geom_one_sub_mul_sum (β : ℝ) (T : ℕ) :
    β * ∑ i ∈ Finset.range T, (1 - β) ^ i = 1 - (1 - β) ^ T := by
  have hdiff : ∀ i, β * (1 - β) ^ i = (1 - β) ^ i - (1 - β) ^ (i + 1) := fun i ↦ by
    rw [pow_succ']; ring
  rw [Finset.mul_sum]; simp_rw [hdiff]; simpa using Finset.sum_range_sub' (fun i ↦ (1 - β) ^ i) T

/-- Soundness of the repaired big-M constraints: `IsBigMFeasible` implies
`finHorizonOptAlpha β δ σ T ≤ αbar`. -/
theorem finHorizonOptAlpha_le_of_isBigMFeasible {β σ αbar M δ : ℝ} {T : ℕ} {z : Fin 2}
    (hT : 0 < T) (hσ : 0 < σ) (hα : αbar ≤ 1) (hBM : IsBigMFeasible β σ αbar T M δ z) :
    finHorizonOptAlpha β δ σ T ≤ αbar := by
  obtain ⟨hδ_gt, _, h15b, h15c, h15d, h15e⟩ := hBM
  fin_cases z
  · norm_num at h15c h15d
    have hcomb : (1 - σ) * (1 - β) ^ T + (β - δ) * ∑ i ∈ Finset.range T, (1 - β) ^ i ≤ αbar := by
      dsimp only [bigMTheta1, bigMTheta2, bigMTheta3] at h15d; linarith
    rw [finHorizonOptAlpha_def]
    split_ifs with hlt
    · exact hcomb
    · obtain rfl : δ = 0 := le_antisymm h15c (not_lt.mp hlt)
      simp only [sub_zero, add_zero] at hcomb ⊢
      have hgeom := geom_one_sub_mul_sum β T
      have hsplit : (1 - σ) * (1 - β) ^ T = (1 - β) ^ T - σ * (1 - β) ^ T := by ring
      linarith
  · norm_num at h15b h15e
    rw [finHorizonOptAlpha_def]; simp only [not_lt.mpr h15b, ↓reduceIte]
    have hθ4 : ((1 - αbar) / σ) ^ ((T : ℝ)⁻¹) ≤ 1 - β + δ := by
      dsimp only [bigMTheta4] at h15e; linarith
    have hpow : (1 - αbar) / σ ≤ (1 - β + δ) ^ (T : ℝ) :=
      (Real.rpow_inv_le_iff_of_pos (div_nonneg (sub_nonneg.mpr hα) hσ.le) (by linarith)
        (Nat.cast_pos.mpr hT)).mp hθ4
    rw [Real.rpow_natCast, div_le_iff₀ hσ] at hpow; linarith

/-- Risk-budgeted finite-horizon safety theorem: any feasible solution of the repaired SDP whose
`δ` satisfies `IsBigMFeasible` achieves the target safety level `1 - αbar`. -/
theorem isFinHorizonSafe_of_isBigMFeasible {q : ℕ} {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {R : Matrix ιx ιx ℝ} {a : Fin q → ιx → ℝ} {β δ σ αbar M : ℝ} {T : ℕ} {z : Fin 2}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 < T) (hσ : 0 < σ) (hα : αbar ≤ 1)
    (hBM : IsBigMFeasible β σ αbar T M δ z) {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    {P : Measure Ωs} [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c)
    (hFeas : IsFinHorizonFeasible A B D R (disturbanceCov P w) a β δ Ω Y) :
    IsFinHorizonSafe A B D (linearFeedback Ω Y) (ellipsoidalInitSet R σ)
      (polytopicSafeSet a) P w T αbar := by
  have hsafe := finHorizon_convex_design_opt (σ := σ) hβ0 hβ1 hBM.2.1 hw hFeas T
  have hle := finHorizonOptAlpha_le_of_isBigMFeasible hT hσ hα hBM
  rw [isFinHorizonSafe_def] at hsafe ⊢
  exact fun x₀ hx₀ ↦ (sub_le_sub_left hle 1).trans (hsafe x₀ hx₀)

/-- Completeness of the repaired big-M formulation: whenever `finHorizonOptAlpha β δ σ T ≤ αbar`,
`IsBigMFeasible` holds for all sufficiently large `M`. -/
theorem exists_isBigMFeasible_of_finHorizonOptAlpha_le {β δ σ αbar : ℝ} {T : ℕ}
    (hδ1 : β - 1 < δ) (hδ2 : δ ≤ β) (hT : 0 < T) (hσ : 0 < σ) (hα : αbar ≤ 1)
    (hopt : finHorizonOptAlpha β δ σ T ≤ αbar) :
    ∃ M₀ > 0, ∀ M ≥ M₀, ∃ z : Fin 2, IsBigMFeasible β σ αbar T M δ z := by
  let M₀ := max 1 (max |δ|
    (max (bigMTheta2 β T - bigMTheta1 β T * σ - αbar - bigMTheta3 β T * δ)
      (bigMTheta4 σ αbar T + β - 1 - δ)))
  refine ⟨M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun M hM ↦ ?_⟩
  have hM_abs : |δ| ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM_d : bigMTheta2 β T - bigMTheta1 β T * σ - αbar - bigMTheta3 β T * δ ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hM_e : bigMTheta4 σ αbar T + β - 1 - δ ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  by_cases hδ0 : δ < 0
  · have hz0 : ((0 : Fin 2).val : ℝ) = 0 := by norm_num
    refine ⟨0, hδ1, hδ2, by rw [hz0]; linarith [neg_abs_le δ], by rw [hz0, mul_zero]; exact hδ0.le,
      ?_, by rw [hz0]; simpa using hM_e⟩
    rw [hz0, mul_zero]; rw [finHorizonOptAlpha_def] at hopt
    simp only [hδ0, ↓reduceIte] at hopt; dsimp only [bigMTheta1, bigMTheta2, bigMTheta3]; linarith
  · push Not at hδ0
    have hz1 : ((1 : Fin 2).val : ℝ) = 1 := by norm_num
    refine ⟨1, hδ1, hδ2, by rw [hz1]; simpa using hδ0,
      by rw [hz1, mul_one]; exact (le_abs_self δ).trans hM_abs,
      by rw [hz1, mul_one]; exact hM_d, ?_⟩
    rw [hz1, sub_self, mul_zero]; rw [finHorizonOptAlpha_def] at hopt
    simp only [not_lt.mpr hδ0, ↓reduceIte] at hopt
    have hpow : (1 - αbar) / σ ≤ (1 - β + δ) ^ (T : ℝ) := by
      rw [Real.rpow_natCast, div_le_iff₀ hσ]; linarith
    have hθ4 := (Real.rpow_inv_le_iff_of_pos (div_nonneg (sub_nonneg.mpr hα) hσ.le)
      (by linarith) (Nat.cast_pos.mpr hT)).mpr hpow
    dsimp only [bigMTheta4]; linarith

/-- Non-vacuity witness on `Fin 2`: the repaired SDP and big-M constraints are jointly inhabited
on a two-dimensional linear system (`A = 0`, `B = 0`, `D = 1`, `S = (1/10) • 1`, `Ω = 1`). -/
theorem exists_isFinHorizonFeasible_and_isBigMFeasible_fin_two :
    ∃ (Ω Y : Matrix (Fin 2) (Fin 2) ℝ) (M δ : ℝ) (z : Fin 2),
      IsFinHorizonFeasible (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
        ((1 / 10 : ℝ) • 1) (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → ℝ)
        (1 / 2) δ Ω Y ∧
      IsBigMFeasible (1 / 2) (1 / 2) (3 / 4) 1 M δ z := by
  refine ⟨1, 0, 10, 1 / 5, 1, ⟨PosDef.one, ?_, ?_, ?_, fun j ↦ by
      fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by dsimp only [bigMTheta1, bigMTheta2, bigMTheta3]; simp; norm_num,
      by dsimp only [bigMTheta4]; norm_num⟩⟩
  · rw [covLMI_iff_trace_le 1 (PosDef.one.posSemidef.smul (by norm_num)) PosDef.one]
    simp [Matrix.trace]; norm_num
  · simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [show Matrix.fromBlocks ((1 - 1 / 2 : ℝ) • 1) 0 0 1 =
        Matrix.fromBlocks ((1 - 1 / 2 : ℝ) • 1) 0 0ᵀ 1 by rw [transpose_zero],
      zero_le_fromBlocks_iff_of_posDef₂₂ ((1 - 1 / 2 : ℝ) • 1) 0 PosDef.one]
    simp only [Matrix.zero_mul, Matrix.le_iff, sub_zero]
    exact PosDef.one.posSemidef.smul (by norm_num)
  · rw [show Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 =
      Matrix.fromBlocks 1 1 1ᵀ 1 by rw [transpose_one],
      zero_le_fromBlocks_iff_of_posDef₂₂ 1 1 PosDef.one]
    simp

end FinHorizonSDP
end Papers.arxiv_2505_08559
end
