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

public import PaperLib.Algebra.Order.RealNullstellensatz
public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Probability.Martingale.Concentration
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import TauCeti.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Process.Basic

/-!
# Problem Setup, Preliminaries, and Quadratic CBF Parametrization (`arXiv:2505.08559` §§1–3)

Formalizes the foundational objects and preliminaries of Fochesato–Wang–Papachristodoulou–Goulart
(`arXiv:2505.08559`):

- **Discrete-time martingale & polynomial preliminaries (§1.2)**: supermartingale criterion
  (`supermartingale_of_condExp_succ_le`, Definition 1.1), Ville's maximal inequality
  (`ville_ineq_partialSups`, `ville_ineq_iSup`, Lemma 1.2 via
  `PaperLib.Probability.Martingale.Concentration`), and the polynomial S-lemma
  (`s_lemma_mvPolynomial`, Lemma 1.3 via `IsSumSq` and `MvPolynomial.basicClosedSet`).
- **Uncertain discrete-time linear system & stochastic disturbance law (§2)**: closed-loop
  trajectories (`closedLoopTraj`, bridged to `Matrix.disturbanceTrajectory`), the natural
  disturbance filtration (`disturbanceFiltration`), i.i.d. zero-mean sub-Gaussian disturbance laws
  (`IsDisturbanceLaw`, Assumption 2.1) with automatic finite second moments and covariance
  `disturbanceCov`.
- **Semi-algebraic, polytopic, and ellipsoidal sets & safety definitions (§2.1, §3)**:
  `semiAlgebraicSet`, `polytopicSafeSet`, `ellipsoidalInitSet`, `unitBallSupport`,
  `IsInfHorizonSafe`, `IsRobustInfHorizonSafe`, `IsFinHorizonSafe`, `finHorizonExitProb`, and the
  quadratic CBF / linear feedback parametrization `quadCBF` and `linearFeedback`.

## Main declarations

- `Papers.arxiv_2505_08559.supermartingale_of_condExp_succ_le`,
  `Papers.arxiv_2505_08559.ville_ineq_partialSups`,
  `Papers.arxiv_2505_08559.ville_ineq_iSup`,
  `Papers.arxiv_2505_08559.s_lemma_mvPolynomial`.
- `Papers.arxiv_2505_08559.closedLoopTraj`,
  `Papers.arxiv_2505_08559.closedLoopTraj_ofLp_eq_disturbanceTrajectory`,
  `Papers.arxiv_2505_08559.disturbanceFiltration`,
  `Papers.arxiv_2505_08559.IsDisturbanceLaw`,
  `Papers.arxiv_2505_08559.disturbanceCov`.
- `Papers.arxiv_2505_08559.semiAlgebraicSet`, `Papers.arxiv_2505_08559.polytopicSafeSet`,
  `Papers.arxiv_2505_08559.ellipsoidalInitSet`, `Papers.arxiv_2505_08559.unitBallSupport`,
  `Papers.arxiv_2505_08559.IsInfHorizonSafe`, `Papers.arxiv_2505_08559.IsRobustInfHorizonSafe`,
  `Papers.arxiv_2505_08559.IsFinHorizonSafe`, `Papers.arxiv_2505_08559.finHorizonExitProb`,
  `Papers.arxiv_2505_08559.quadCBF`, `Papers.arxiv_2505_08559.linearFeedback`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_08559

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal InnerProductSpace

/-! ### 1. Martingale, Ville Inequality, and Polynomial S-Lemma Preliminaries (§1.2) -/

section MartingaleAndSLemma

/-- **Supermartingale criterion**: an adapted integrable sequence `X : ℕ → Ω → ℝ` satisfying
`𝔼[X_{t+1} | ℱ_t] ≤ X_t` almost surely for every `t` is a `Supermartingale`. -/
theorem supermartingale_of_condExp_succ_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hadp : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) P)
    (hstep : ∀ t, P[X (t + 1) | ℱ t] ≤ᵐ[P] X t) :
    Supermartingale X ℱ P :=
  supermartingale_nat hadp hint hstep

/-- **Finite-horizon Ville maximal inequality**: for any nonnegative supermartingale
`X : ℕ → Ω → ℝ`, horizon `T : ℕ`, and threshold `a > 0`,
`P.real {ω | ∃ t ≤ T, a ≤ X t ω} ≤ (∫ ω, X 0 ω ∂P) / a`. -/
theorem ville_ineq_partialSups {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Supermartingale X ℱ P) (hX0 : ∀ t, 0 ≤ᵐ[P] X t) (T : ℕ) {a : ℝ} (ha : 0 < a) :
    P.real {ω | ∃ t ≤ T, a ≤ X t ω} ≤ (∫ ω, X 0 ω ∂P) / a := by
  have hsub : {ω | ∃ t ≤ T, a ≤ X t ω} ⊆ {ω | a ≤ partialSups X T ω} := by
    rintro ω ⟨t, ht, hlt⟩
    simpa only [Set.mem_ofPred_eq, Pi.partialSups_apply] using
      hlt.trans (le_partialSups_of_le X ht ω)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (hX.measureReal_partialSups_ge_le hX0 T ha)

/-- **Infinite-horizon Ville maximal inequality**: for any nonnegative supermartingale
`X : ℕ → Ω → ℝ` and threshold `a > 0`,
`P.real {ω | ENNReal.ofReal a < ⨆ t : ℕ, ENNReal.ofReal (X t ω)} ≤ (∫ ω, X 0 ω ∂P) / a`. -/
theorem ville_ineq_iSup {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Supermartingale X ℱ P) (hX0 : ∀ t, 0 ≤ᵐ[P] X t) {a : ℝ} (ha : 0 < a) :
    P.real {ω | ENNReal.ofReal a < ⨆ t : ℕ, ENNReal.ofReal (X t ω)} ≤ (∫ ω, X 0 ω ∂P) / a := by
  rw [le_div_iff₀ ha, mul_comm]
  exact hX.mul_measureReal_iSup_ofReal_gt_le hX0 ha

/-- **Polynomial S-lemma**: if `t i` are sum-of-squares polynomials and
`f - ∑ i, t i * g i` is a sum of squares, then `f` evaluates nonnegatively on
`⋂ i, {x | 0 ≤ eval x (g i)}`. -/
theorem s_lemma_mvPolynomial {σ ι : Type*} [Fintype ι] {f : MvPolynomial σ ℝ}
    {t g : ι → MvPolynomial σ ℝ} (ht : ∀ i, IsSumSq (t i))
    (hsos : IsSumSq (f - ∑ i : ι, t i * g i)) {x : σ → ℝ}
    (hx : ∀ i, 0 ≤ MvPolynomial.eval x (g i)) :
    0 ≤ MvPolynomial.eval x f := by
  have h1 : 0 ≤ MvPolynomial.eval x (f - ∑ i : ι, t i * g i) :=
    MvPolynomial.isSumSq_eval_nonneg hsos x
  have h2 : 0 ≤ ∑ i : ι, MvPolynomial.eval x (t i) * MvPolynomial.eval x (g i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (MvPolynomial.isSumSq_eval_nonneg (ht i) x) (hx i)
  simp only [map_sub, map_sum, map_mul] at h1
  linarith

end MartingaleAndSLemma

/-! ### 2. Discrete-Time Linear Uncertain System and Disturbance Law (§2) -/

section DynamicsAndDisturbance

/-- **Closed-loop state trajectory**: discrete-time solution `x_t` of
`x_{t+1} = A x_t + B u(x_t) + D w_t` starting from deterministic initial state `x₀`. -/
def closedLoopTraj {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (x₀ : EuclideanSpace ℝ ιx)
    (w : ℕ → EuclideanSpace ℝ ιw) : ℕ → EuclideanSpace ℝ ιx
  | 0 => x₀
  | t + 1 =>
    A.toEuclideanLin (closedLoopTraj A B D u x₀ w t) +
      B.toEuclideanLin (u (closedLoopTraj A B D u x₀ w t)) +
      D.toEuclideanLin (w t)

/-- Recursive unfolding of `closedLoopTraj`. -/
lemma closedLoopTraj_def {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (x₀ : EuclideanSpace ℝ ιx)
    (w : ℕ → EuclideanSpace ℝ ιw) :
    closedLoopTraj A B D u x₀ w = Nat.rec x₀ fun t x ↦
      A.toEuclideanLin x + B.toEuclideanLin (u x) + D.toEuclideanLin (w t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [closedLoopTraj, ih]

/-- Initial state evaluation of `closedLoopTraj`. -/
@[simp, grind =]
lemma closedLoopTraj_zero {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (x₀ : EuclideanSpace ℝ ιx)
    (w : ℕ → EuclideanSpace ℝ ιw) :
    closedLoopTraj A B D u x₀ w 0 = x₀ := rfl

/-- Step recurrence of `closedLoopTraj`. -/
@[simp, grind =]
lemma closedLoopTraj_succ {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (x₀ : EuclideanSpace ℝ ιx)
    (w : ℕ → EuclideanSpace ℝ ιw) (t : ℕ) :
    closedLoopTraj A B D u x₀ w (t + 1) =
      A.toEuclideanLin (closedLoopTraj A B D u x₀ w t) +
        B.toEuclideanLin (u (closedLoopTraj A B D u x₀ w t)) +
        D.toEuclideanLin (w t) := rfl

/-- Coordinate bridge identifying `closedLoopTraj` with `Matrix.disturbanceTrajectory`. -/
theorem closedLoopTraj_ofLp_eq_disturbanceTrajectory {ιx ιu ιw : Type*} [Fintype ιx]
    [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (x₀ : EuclideanSpace ℝ ιx)
    (w : ℕ → EuclideanSpace ℝ ιw) (t : ℕ) :
    (closedLoopTraj A B D u x₀ w t).ofLp =
      Matrix.disturbanceTrajectory A B D x₀.ofLp
        (fun k ↦ (u (closedLoopTraj A B D u x₀ w k)).ofLp) (fun k ↦ (w k).ofLp) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [closedLoopTraj_succ, Matrix.disturbanceTrajectory_succ, ← ih]
    rfl

/-- **Natural disturbance filtration**: `ℱ_t = σ(w_0, …, w_{t-1})` generated by the prefix
disturbance history strictly prior to time `t`. -/
def disturbanceFiltration {ιw : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (w : ℕ → Ω → EuclideanSpace ℝ ιw) (hw : ∀ t, Measurable (w t)) :
    Filtration ℕ mΩ where
  seq t := ⨆ s : {s : ℕ // s < t}, MeasurableSpace.comap (w s.1) inferInstance
  mono' _t₁ _t₂ hle :=
    iSup_le fun s ↦ le_iSup_of_le ⟨s.1, lt_of_lt_of_le s.2 hle⟩ le_rfl
  le' _ := iSup_le fun s ↦ (hw s.1).comap_le

/-- Definitional formula for `disturbanceFiltration`. -/
lemma disturbanceFiltration_apply {ιw : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (w : ℕ → Ω → EuclideanSpace ℝ ιw) (hw : ∀ t, Measurable (w t)) (t : ℕ) :
    disturbanceFiltration w hw t =
      ⨆ s : {s : ℕ // s < t}, MeasurableSpace.comap (w s.1) inferInstance := rfl

/-- At `t = 0`, the natural disturbance filtration is trivial `⊥`. -/
@[simp]
lemma disturbanceFiltration_zero {ιw : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (w : ℕ → Ω → EuclideanSpace ℝ ιw) (hw : ∀ t, Measurable (w t)) :
    disturbanceFiltration w hw 0 = ⊥ := by
  rw [disturbanceFiltration_apply]
  refine le_bot_iff.mp (iSup_le fun s ↦ False.elim (Nat.not_lt_zero s.1 s.2))

/-- For any `s < t`, the disturbance `w s` is measurable with respect to `disturbanceFiltration t`.
-/
lemma measurable_of_lt_disturbanceFiltration {ιw : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {w : ℕ → Ω → EuclideanSpace ℝ ιw} (hw : ∀ t, Measurable (w t)) {s t : ℕ} (hst : s < t) :
    Measurable[disturbanceFiltration w hw t] (w s) :=
  (Measurable.of_comap_le le_rfl).mono
    (le_iSup (fun r : {r : ℕ // r < t} ↦ MeasurableSpace.comap (w r.1) inferInstance) ⟨s, hst⟩)
    le_rfl

/-- **Adaptedness of closed-loop trajectories**: if `u` is measurable, then `t ↦ x_t` is strongly
adapted to `disturbanceFiltration w hw`. -/
theorem stronglyAdapted_closedLoopTraj {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} (hu : Measurable u)
    (x₀ : EuclideanSpace ℝ ιx) {w : ℕ → Ω → EuclideanSpace ℝ ιw} (hw : ∀ t, Measurable (w t)) :
    StronglyAdapted (disturbanceFiltration w hw)
      (fun t ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t) := by
  intro t
  refine Measurable.stronglyMeasurable ?_
  induction t with
  | zero =>
    simp only [closedLoopTraj_zero]
    exact measurable_const
  | succ t ih =>
    simp only [closedLoopTraj_succ]
    have hx_le : Measurable[disturbanceFiltration w hw (t + 1)]
        (fun ω ↦ closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t) :=
      ih.mono ((disturbanceFiltration w hw).mono t.le_succ) le_rfl
    have hw_meas : Measurable[disturbanceFiltration w hw (t + 1)] (w t) :=
      measurable_of_lt_disturbanceFiltration hw t.lt_succ_self
    have hA : Measurable[disturbanceFiltration w hw (t + 1)]
        (fun ω ↦ A.toEuclideanLin (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t)) :=
      A.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hx_le
    have hB : Measurable[disturbanceFiltration w hw (t + 1)]
        (fun ω ↦ B.toEuclideanLin (u (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t))) :=
      (B.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hu).comp hx_le
    have hD : Measurable[disturbanceFiltration w hw (t + 1)] (fun ω ↦ D.toEuclideanLin (w t ω)) :=
      D.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hw_meas
    exact (hA.add hB).add hD

/-- When disturbances `(w_t)` are mutually independent, `σ(w_t)` is independent of
`disturbanceFiltration w hw t`. -/
theorem indep_comap_disturbanceFiltration {ιw : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ ιw}
    (hw : ∀ t, Measurable (w t)) (hindep : iIndepFun w P) (t : ℕ) :
    Indep (MeasurableSpace.comap (w t) inferInstance) (disturbanceFiltration w hw t) P := by
  have hdisj : Disjoint ({t} : Set ℕ) (Set.Iio t) :=
    Set.disjoint_singleton_left.mpr Set.self_notMem_Iio
  have hind :=
    ProbabilityTheory.indep_iSup_of_disjoint (fun i ↦ (hw i).comap_le) hindep.iIndep hdisj
  have hleft :
      (⨆ s ∈ ({t} : Set ℕ), MeasurableSpace.comap (w s) inferInstance) =
        MeasurableSpace.comap (w t) inferInstance := by
    simp
  have hright :
      (⨆ s ∈ Set.Iio t, MeasurableSpace.comap (w s) inferInstance) =
        disturbanceFiltration w hw t := by
    rw [disturbanceFiltration_apply, iSup_subtype']
    rfl
  rwa [hleft, hright] at hind

/-- **Zero-mean i.i.d. sub-Gaussian disturbance model**: `(w_t)` is a sequence of measurable,
mutually independent, identically distributed, zero-mean, `c`-sub-Gaussian random vectors taking
values in `EuclideanSpace ℝ ιw`. -/
def IsDisturbanceLaw {ιw : Type*} [Fintype ιw] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ ιw) (c : ℝ≥0) : Prop :=
  (∀ t, Measurable (w t)) ∧
    iIndepFun w P ∧
    (∀ t, P.map (w t) = P.map (w 0)) ∧
    (∀ t, ∫ ω, w t ω ∂P = 0) ∧
    (∀ t, IsSubgaussianVec (w t) c P)

/-- Definitional expansion of `IsDisturbanceLaw`. -/
lemma isDisturbanceLaw_def {ιw : Type*} [Fintype ιw] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ ιw) (c : ℝ≥0) :
    IsDisturbanceLaw P w c =
      ((∀ t, Measurable (w t)) ∧ iIndepFun w P ∧ (∀ t, P.map (w t) = P.map (w 0)) ∧
        (∀ t, ∫ ω, w t ω ∂P = 0) ∧ (∀ t, IsSubgaussianVec (w t) c P)) := rfl

/-- Characterization of `IsDisturbanceLaw`. -/
@[simp, grind =]
lemma isDisturbanceLaw_iff {ιw : Type*} [Fintype ιw] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ ιw} {c : ℝ≥0} :
    IsDisturbanceLaw P w c ↔
      (∀ t, Measurable (w t)) ∧ iIndepFun w P ∧ (∀ t, P.map (w t) = P.map (w 0)) ∧
        (∀ t, ∫ ω, w t ω ∂P = 0) ∧ (∀ t, IsSubgaussianVec (w t) c P) := Iff.rfl

/-- Every coordinate `(w t · i)` of a sub-Gaussian disturbance satisfies `MemLp · p P` for all
finite `p : ℝ≥0`. -/
theorem IsDisturbanceLaw.coord_memLp {ιw : Type*} [Fintype ιw] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ ιw} {c : ℝ≥0} (hw : IsDisturbanceLaw P w c)
    (t : ℕ) (i : ιw) (p : ℝ≥0) :
    MemLp (fun ω ↦ w t ω i) p P :=
  ((hw.2.2.2.2 t).hasSubgaussianMGF_coord_euclideanSpace i).memLp p

/-- Every sub-Gaussian disturbance `w t` has finite `L^p` moment (`MemLp (w t) p P`) for all
finite `p : ℝ≥0`. -/
theorem IsDisturbanceLaw.memLp {ιw : Type*} [Fintype ιw] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ ιw} {c : ℝ≥0} (hw : IsDisturbanceLaw P w c)
    (t : ℕ) (p : ℝ≥0) :
    MemLp (w t) p P := by
  classical
  have hsum : (fun ω ↦ ∑ i : ιw, (w t ω i) • EuclideanSpace.single i (1 : ℝ)) = w t := by
    ext ω j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hsum]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (hw.coord_memLp t i p).smul (memLp_top_const (EuclideanSpace.single i (1 : ℝ)))

/-- Every sub-Gaussian disturbance `w t` has finite second moment (`MemLp (w t) 2 P`). -/
theorem IsDisturbanceLaw.memLp_two {ιw : Type*} [Fintype ιw] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ ιw} {c : ℝ≥0} (hw : IsDisturbanceLaw P w c)
    (t : ℕ) :
    MemLp (w t) 2 P :=
  hw.memLp t 2

/-- Common disturbance covariance matrix `Σ = 𝔼[w_t w_tᵀ]` under `IsDisturbanceLaw`. -/
def disturbanceCov {ιw : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (w : ℕ → Ω → EuclideanSpace ℝ ιw) : Matrix ιw ιw ℝ :=
  TauCeti.covMatrix (P.map (w 0))

/-- Definitional formula for `disturbanceCov`. -/
lemma disturbanceCov_def {ιw : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (w : ℕ → Ω → EuclideanSpace ℝ ιw) :
    disturbanceCov P w = TauCeti.covMatrix (P.map (w 0)) := rfl

/-- Under `IsDisturbanceLaw`, every time step `t` has the same covariance matrix `disturbanceCov`.
-/
theorem IsDisturbanceLaw.covMatrix_map_eq {ιw : Type*} [Fintype ιw] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c) (t : ℕ) :
    TauCeti.covMatrix (P.map (w t)) = disturbanceCov P w := by
  rw [disturbanceCov_def, hw.2.2.1 t]

/-- Under `IsDisturbanceLaw`, `disturbanceCov P w` is positive semidefinite. -/
theorem IsDisturbanceLaw.disturbanceCov_posSemidef {ιw : Type*} [Fintype ιw] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ ιw} {c : ℝ≥0} (hw : IsDisturbanceLaw P w c) :
    (disturbanceCov P w).PosSemidef := by
  have hm : AEMeasurable (w 0) P := (hw.1 0).aemeasurable
  have hid : MemLp id 2 (P.map (w 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr (hw.memLp_two 0)
  exact TauCeti.posSemidef_covMatrix (P.map (w 0)) hid

/-- Expected quadratic form `𝔼[⟨w_t, Q w_t⟩] = Tr(Q Σ)` under `IsDisturbanceLaw`. -/
theorem IsDisturbanceLaw.integral_inner_eq_trace {ιw : Type*} [Fintype ιw] [DecidableEq ιw]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ ιw} {c : ℝ≥0} (hw : IsDisturbanceLaw P w c) (t : ℕ)
    (Q : Matrix ιw ιw ℝ) :
    ∫ ω, ⟪Q.toEuclideanLin (w t ω), w t ω⟫_ℝ ∂P = (Q * disturbanceCov P w).trace := by
  have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map
    (hw.memLp_two t) Q
  simpa only [hw.2.2.2.1 t, sub_zero, hw.covMatrix_map_eq t] using htr

end DynamicsAndDisturbance

/-! ### 3. Semi-Algebraic Sets, Quadratic CBFs, and Safety Definitions (§2.1, §3) -/

section SetsAndSafety

/-- **Basic closed semi-algebraic set**: `{x ∈ ℝ^n | ∀ j, s_j(x) ≥ 0}` in `EuclideanSpace ℝ ιx`. -/
def semiAlgebraicSet {ιx : Type*} {q : ℕ} (s : Fin q → MvPolynomial ιx ℝ) :
    Set (EuclideanSpace ℝ ιx) :=
  {x | ∀ j, 0 ≤ MvPolynomial.eval x.ofLp (s j)}

/-- Definitional expansion of `semiAlgebraicSet`. -/
lemma semiAlgebraicSet_def {ιx : Type*} {q : ℕ} (s : Fin q → MvPolynomial ιx ℝ) :
    semiAlgebraicSet s = {x | ∀ j, 0 ≤ MvPolynomial.eval x.ofLp (s j)} := rfl

/-- Membership characterization for `semiAlgebraicSet`. -/
@[simp, grind =]
lemma mem_semiAlgebraicSet_iff {ιx : Type*} {q : ℕ} {s : Fin q → MvPolynomial ιx ℝ}
    {x : EuclideanSpace ℝ ιx} :
    x ∈ semiAlgebraicSet s ↔ ∀ j, 0 ≤ MvPolynomial.eval x.ofLp (s j) := Iff.rfl

/-- Bridge between `semiAlgebraicSet` and `MvPolynomial.basicClosedSet`. -/
theorem mem_semiAlgebraicSet_iff_mem_basicClosedSet {ιx : Type*} {q : ℕ}
    {s : Fin q → MvPolynomial ιx ℝ} {x : EuclideanSpace ℝ ιx} :
    x ∈ semiAlgebraicSet s ↔ x.ofLp ∈ MvPolynomial.basicClosedSet (Set.range s) := by
  simp [MvPolynomial.mem_basicClosedSet_iff, Set.mem_range]

/-- **Polytopic safe set**: `𝒮 = ⋂ j, {x | a_jᵀ x + 1 ≥ 0}`. -/
def polytopicSafeSet {ιx : Type*} [Fintype ιx] {q : ℕ} (a : Fin q → ιx → ℝ) :
    Set (EuclideanSpace ℝ ιx) :=
  {x | ∀ j, 0 ≤ a j ⬝ᵥ x.ofLp + 1}

/-- Definitional expansion of `polytopicSafeSet`. -/
lemma polytopicSafeSet_def {ιx : Type*} [Fintype ιx] {q : ℕ} (a : Fin q → ιx → ℝ) :
    polytopicSafeSet a = {x | ∀ j, 0 ≤ a j ⬝ᵥ x.ofLp + 1} := rfl

/-- Membership characterization for `polytopicSafeSet`. -/
@[simp, grind =]
lemma mem_polytopicSafeSet_iff {ιx : Type*} [Fintype ιx] {q : ℕ} {a : Fin q → ιx → ℝ}
    {x : EuclideanSpace ℝ ιx} :
    x ∈ polytopicSafeSet a ↔ ∀ j, 0 ≤ a j ⬝ᵥ x.ofLp + 1 := Iff.rfl

/-- **Ellipsoidal initial set**: `ℐ = {x | 1 - xᵀ R x ≥ σ}` (`σ = 0` for infinite horizon,
`σ ∈ (0, 1)` for finite horizon). -/
def ellipsoidalInitSet {ιx : Type*} [Fintype ιx] (R : Matrix ιx ιx ℝ) (σ : ℝ) :
    Set (EuclideanSpace ℝ ιx) :=
  {x | σ ≤ 1 - x.ofLp ⬝ᵥ R *ᵥ x.ofLp}

/-- Definitional expansion of `ellipsoidalInitSet`. -/
lemma ellipsoidalInitSet_def {ιx : Type*} [Fintype ιx] (R : Matrix ιx ιx ℝ) (σ : ℝ) :
    ellipsoidalInitSet R σ = {x | σ ≤ 1 - x.ofLp ⬝ᵥ R *ᵥ x.ofLp} := rfl

/-- Membership characterization for `ellipsoidalInitSet`. -/
@[simp, grind =]
lemma mem_ellipsoidalInitSet_iff {ιx : Type*} [Fintype ιx] {R : Matrix ιx ιx ℝ} {σ : ℝ}
    {x : EuclideanSpace ℝ ιx} :
    x ∈ ellipsoidalInitSet R σ ↔ σ ≤ 1 - x.ofLp ⬝ᵥ R *ᵥ x.ofLp := Iff.rfl

/-- When `R.PosDef` and `σ = 0`, `ellipsoidalInitSet R 0` equals `Matrix.quadraticEllipsoid 0 R⁻¹`.
-/
theorem ellipsoidalInitSet_zero_eq_quadraticEllipsoid {ιx : Type*} [Fintype ιx] [DecidableEq ιx]
    {R : Matrix ιx ιx ℝ} (hR : R.PosDef) :
    ellipsoidalInitSet R 0 = Matrix.quadraticEllipsoid 0 R⁻¹ := by
  ext x
  let _ : Invertible R := hR.isUnit.invertible
  rw [mem_ellipsoidalInitSet_iff, Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero,
    Matrix.inv_inv_of_invertible]
  constructor <;> intro h <;> linarith

/-- **Bounded disturbance support**: unit Euclidean ball `{w | ‖w‖ ≤ 1}`. -/
def unitBallSupport (ιw : Type*) [Fintype ιw] : Set (EuclideanSpace ℝ ιw) :=
  Metric.closedBall 0 1

/-- Definitional expansion of `unitBallSupport`. -/
lemma unitBallSupport_def (ιw : Type*) [Fintype ιw] :
    unitBallSupport ιw = Metric.closedBall (0 : EuclideanSpace ℝ ιw) 1 := rfl

/-- Membership characterization for `unitBallSupport` as `wᵀ w ≤ 1`. -/
@[simp, grind =]
lemma mem_unitBallSupport_iff {ιw : Type*} [Fintype ιw] {w : EuclideanSpace ℝ ιw} :
    w ∈ unitBallSupport ιw ↔ w.ofLp ⬝ᵥ w.ofLp ≤ 1 := by
  rw [unitBallSupport_def, mem_closedBall_zero_iff]
  have hnorm : ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq]
  constructor
  · intro h
    rw [← hnorm]
    nlinarith [norm_nonneg w]
  · intro h
    rw [← hnorm] at h
    nlinarith [norm_nonneg w]

/-- **Quadratic control barrier function parametrization**: `b(x) = 1 - xᵀ Ω⁻¹ x`. -/
def quadCBF {ιx : Type*} [Fintype ιx] [DecidableEq ιx] (Ω : Matrix ιx ιx ℝ)
    (x : EuclideanSpace ℝ ιx) : ℝ :=
  1 - x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp

/-- Definitional formula for `quadCBF`. -/
lemma quadCBF_def {ιx : Type*} [Fintype ιx] [DecidableEq ιx] (Ω : Matrix ιx ιx ℝ)
    (x : EuclideanSpace ℝ ιx) :
    quadCBF Ω x = 1 - x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp := rfl

/-- Inner-product evaluation formula for `quadCBF`. -/
lemma quadCBF_eq_one_sub_inner {ιx : Type*} [Fintype ιx] [DecidableEq ιx] (Ω : Matrix ιx ιx ℝ)
    (x : EuclideanSpace ℝ ιx) :
    quadCBF Ω x = 1 - ⟪x, Ω⁻¹.toEuclideanLin x⟫_ℝ := by
  rw [quadCBF_def, Matrix.inner_toEuclideanLin_eq_dotProduct]

/-- Zero-superlevel set of `quadCBF Ω` coincides with `Matrix.quadraticEllipsoid 0 Ω`. -/
@[simp]
theorem setOf_nonneg_quadCBF_eq_quadraticEllipsoid {ιx : Type*} [Fintype ιx] [DecidableEq ιx]
    (Ω : Matrix ιx ιx ℝ) :
    {x : EuclideanSpace ℝ ιx | 0 ≤ quadCBF Ω x} = Matrix.quadraticEllipsoid 0 Ω := by
  ext x
  rw [Set.mem_ofPred_eq, quadCBF_eq_one_sub_inner, Matrix.mem_quadraticEllipsoid_iff, sub_zero]
  constructor <;> intro h <;> linarith

/-- **Linear state-feedback controller parametrization**: `u(x) = Y Ω⁻¹ x`. -/
def linearFeedback {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx] (Ω : Matrix ιx ιx ℝ)
    (Y : Matrix ιu ιx ℝ) (x : EuclideanSpace ℝ ιx) :
    EuclideanSpace ℝ ιu :=
  (Y * Ω⁻¹).toEuclideanLin x

/-- Definitional formula for `linearFeedback`. -/
lemma linearFeedback_def {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx] (Ω : Matrix ιx ιx ℝ)
    (Y : Matrix ιu ιx ℝ) (x : EuclideanSpace ℝ ιx) :
    linearFeedback Ω Y x = (Y * Ω⁻¹).toEuclideanLin x := rfl

/-- Coordinate evaluation formula for `linearFeedback`. -/
@[simp]
lemma linearFeedback_ofLp {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx] (Ω : Matrix ιx ιx ℝ)
    (Y : Matrix ιu ιx ℝ) (x : EuclideanSpace ℝ ιx) :
    (linearFeedback Ω Y x).ofLp = (Y * Ω⁻¹) *ᵥ x.ofLp := rfl

section ClosedLoopSafety

variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
  [Fintype ιw] [DecidableEq ιw]

/-- Closed-loop one-step dynamics under `linearFeedback Ω Y`. -/
theorem closedLoopTraj_linearFeedback_succ (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ)
    (x₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιw) (t : ℕ) :
    closedLoopTraj A B D (linearFeedback Ω Y) x₀ w (t + 1) =
      (A + B * (Y * Ω⁻¹)).toEuclideanLin
          (closedLoopTraj A B D (linearFeedback Ω Y) x₀ w t) +
        D.toEuclideanLin (w t) := by
  rw [closedLoopTraj_succ, linearFeedback_def, ← mul_toEuclideanLin_apply,
    map_add (Matrix.toEuclideanLin (𝕜 := ℝ) (n := ιx) (m := ιx)), LinearMap.add_apply]

/-- **Infinite-horizon stochastic safety**: for every initial state `x₀ ∈ ℐ` and every time
`t : ℕ`, `x(t, x₀, w) ∈ 𝒮` almost surely. -/
def IsInfHorizonSafe {Ω : Type*} {mΩ : MeasurableSpace Ω} (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (ℐ 𝒮 : Set (EuclideanSpace ℝ ιx)) (P : Measure Ω)
    (w : ℕ → Ω → EuclideanSpace ℝ ιw) : Prop :=
  ∀ x₀ ∈ ℐ, ∀ t : ℕ, ∀ᵐ ω ∂P, closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∈ 𝒮

/-- Definitional expansion of `IsInfHorizonSafe`. -/
lemma isInfHorizonSafe_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (ℐ 𝒮 : Set (EuclideanSpace ℝ ιx)) (P : Measure Ω)
    (w : ℕ → Ω → EuclideanSpace ℝ ιw) :
    IsInfHorizonSafe A B D u ℐ 𝒮 P w =
      ∀ x₀ ∈ ℐ, ∀ t : ℕ, ∀ᵐ ω ∂P, closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∈ 𝒮 := rfl

/-- **Worst-case / adversarial bounded-support infinite-horizon safety**: for every `x₀ ∈ ℐ`,
every disturbance realization `(w_t)` remaining in `𝕎`, and every `t : ℕ`, `x(t, x₀, w) ∈ 𝒮`. -/
def IsRobustInfHorizonSafe (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (ℐ 𝒮 : Set (EuclideanSpace ℝ ιx)) (𝕎 : Set (EuclideanSpace ℝ ιw)) : Prop :=
  ∀ x₀ ∈ ℐ, ∀ w : ℕ → EuclideanSpace ℝ ιw, (∀ t, w t ∈ 𝕎) →
    ∀ t : ℕ, closedLoopTraj A B D u x₀ w t ∈ 𝒮

/-- Definitional expansion of `IsRobustInfHorizonSafe`. -/
lemma isRobustInfHorizonSafe_def (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (ℐ 𝒮 : Set (EuclideanSpace ℝ ιx)) (𝕎 : Set (EuclideanSpace ℝ ιw)) :
    IsRobustInfHorizonSafe A B D u ℐ 𝒮 𝕎 =
      ∀ x₀ ∈ ℐ, ∀ w : ℕ → EuclideanSpace ℝ ιw, (∀ t, w t ∈ 𝕎) →
        ∀ t : ℕ, closedLoopTraj A B D u x₀ w t ∈ 𝒮 := rfl

/-- Any robust positive invariant set `ℬ` satisfying `ℐ ⊆ ℬ ⊆ 𝒮` certifies worst-case
infinite-horizon safety. -/
theorem isRobustInfHorizonSafe_of_isRobustPositiveInvariantSet (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    {ℐ ℬ 𝒮 : Set (EuclideanSpace ℝ ιx)} {𝕎 : Set (EuclideanSpace ℝ ιw)}
    (hinv : Dynamics.IsRobustPositiveInvariantSet
      (fun x w ↦ A.toEuclideanLin x + B.toEuclideanLin (u x) + D.toEuclideanLin w) 𝒮 𝕎 ℬ)
    (hI : ℐ ⊆ ℬ) :
    IsRobustInfHorizonSafe A B D u ℐ 𝒮 𝕎 := by
  intro x₀ hx₀ w hw t
  have hmem : closedLoopTraj A B D u x₀ w t ∈ ℬ := by
    induction t with
    | zero => exact hI hx₀
    | succ t ih => exact hinv.step_mem ih (hw t)
  exact hinv.subset hmem

/-- Worst-case infinite-horizon safety implies almost-sure stochastic safety whenever each
disturbance `w_t` lies in `𝕎` almost surely. -/
theorem IsRobustInfHorizonSafe.isInfHorizonSafe {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} {ℐ 𝒮 : Set (EuclideanSpace ℝ ιx)}
    {𝕎 : Set (EuclideanSpace ℝ ιw)} (hrob : IsRobustInfHorizonSafe A B D u ℐ 𝒮 𝕎)
    {P : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ ιw} (hw : ∀ t, ∀ᵐ ω ∂P, w t ω ∈ 𝕎) :
    IsInfHorizonSafe A B D u ℐ 𝒮 P w := by
  intro x₀ hx₀ t
  have hall : ∀ᵐ ω ∂P, ∀ k, w k ω ∈ 𝕎 := ae_all_iff.mpr hw
  filter_upwards [hall] with ω hω
  exact hrob x₀ hx₀ (fun k ↦ w k ω) hω t

/-- **Finite-horizon `(1 - α)`-safety**: for every initial state `x₀ ∈ ℐ`,
`Pr(∀ t ≤ T, x_t ∈ 𝒮) ≥ 1 - α`. -/
def IsFinHorizonSafe {Ω : Type*} {mΩ : MeasurableSpace Ω} (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (ℐ 𝒮 : Set (EuclideanSpace ℝ ιx)) (P : Measure Ω)
    (w : ℕ → Ω → EuclideanSpace ℝ ιw) (T : ℕ) (α : ℝ) : Prop :=
  ∀ x₀ ∈ ℐ, 1 - α ≤ P.real {ω | ∀ t ≤ T, closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∈ 𝒮}

/-- Definitional expansion of `IsFinHorizonSafe`. -/
lemma isFinHorizonSafe_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (ℐ 𝒮 : Set (EuclideanSpace ℝ ιx)) (P : Measure Ω)
    (w : ℕ → Ω → EuclideanSpace ℝ ιw) (T : ℕ) (α : ℝ) :
    IsFinHorizonSafe A B D u ℐ 𝒮 P w T α =
      ∀ x₀ ∈ ℐ, 1 - α ≤ P.real {ω | ∀ t ≤ T, closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∈ 𝒮} :=
  rfl

/-- **`T`-step exit probability**: probability that the closed-loop trajectory exits the safe
set `𝒮` at some step `t ≤ T`. -/
def finHorizonExitProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (𝒮 : Set (EuclideanSpace ℝ ιx)) (P : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ ιw)
    (T : ℕ) (x₀ : EuclideanSpace ℝ ιx) : ℝ :=
  P.real {ω | ∃ t ≤ T, closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∉ 𝒮}

/-- Definitional formula for `finHorizonExitProb`. -/
lemma finHorizonExitProb_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (𝒮 : Set (EuclideanSpace ℝ ιx)) (P : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ ιw)
    (T : ℕ) (x₀ : EuclideanSpace ℝ ιx) :
    finHorizonExitProb A B D u 𝒮 P w T x₀ =
      P.real {ω | ∃ t ≤ T, closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∉ 𝒮} := rfl

/-- Exact equivalence between finite-horizon `(1 - α)`-safety and exit probability `≤ α` when
the safe trajectory event is measurable. -/
theorem isFinHorizonSafe_iff_forall_exitProb_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} {ℐ 𝒮 : Set (EuclideanSpace ℝ ιx)}
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℕ → Ω → EuclideanSpace ℝ ιw} {T : ℕ} {α : ℝ}
    (hmeas : ∀ x₀ ∈ ℐ,
      MeasurableSet {ω | ∀ t ≤ T, closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∈ 𝒮}) :
    IsFinHorizonSafe A B D u ℐ 𝒮 P w T α ↔
      ∀ x₀ ∈ ℐ, finHorizonExitProb A B D u 𝒮 P w T x₀ ≤ α := by
  refine forall₂_congr fun x₀ hx₀ ↦ ?_
  have hcompl :
      {ω | ∃ t ≤ T, closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∉ 𝒮} =
        ({ω | ∀ t ≤ T, closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t ∈ 𝒮})ᶜ := by
    ext ω
    simp [not_forall]
  rw [finHorizonExitProb_def, hcompl, measureReal_compl (hmeas x₀ hx₀)]
  simp only [probReal_univ]
  constructor <;> intro h <;> linarith

/-- Explicit polynomial-inequality characterization of `finHorizonExitProb` for a semi-algebraic
safe set `semiAlgebraicSet s`. -/
theorem finHorizonExitProb_semiAlgebraicSet_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) {q : ℕ} (s : Fin q → MvPolynomial ιx ℝ)
    (P : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ ιw) (T : ℕ) (x₀ : EuclideanSpace ℝ ιx) :
    finHorizonExitProb A B D u (semiAlgebraicSet s) P w T x₀ =
      P.real {ω | ∃ t ≤ T, ∃ j : Fin q,
        MvPolynomial.eval (closedLoopTraj A B D u x₀ (fun k ↦ w k ω) t).ofLp (s j) < 0} := by
  rw [finHorizonExitProb_def]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_semiAlgebraicSet_iff, not_forall, not_le]

end ClosedLoopSafety

end SetsAndSafety

end Papers.arxiv_2505_08559

end
