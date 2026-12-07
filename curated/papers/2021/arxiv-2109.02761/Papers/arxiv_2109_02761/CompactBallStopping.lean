module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.EmpiricalSLLN
public import PaperLib.Probability.StochasticDifferentialEquation.GlobalLipschitzPicard

/-!
# Compact-Ball Exit Stopping Time, FPF SDE Predicates, and Theorem 1.2 Constants

This module provides the stopping-time infrastructure, stochastic integral solution predicates,
and explicit `N`-independent Grönwall constants used in the trajectorial propagation-of-chaos
proof for the diffusion map feedback particle filter on `EuclideanSpace ℝ (Fin d)`:

1. Compact-ball exit stopping time `ballExitTime` and horizon-truncated stopping time
   `compactBallStopTime`, with stopping-time measurability on raw filtrations and pathwise ball
   control.
2. Strong solution predicates for the exact finite-`N` (`SolvesExactFiniteNFPF`) and coupled
   McKean–Vlasov mean-field (`SolvesCoupledMeanFieldFPF`) feedback particle filter SDEs.
3. Explicit `N`-independent propagation-of-chaos constants (`pocGronwallRate`, `pocSourceConst`,
   `pocBoundConst`) and their nonnegativity lemmas.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d N : ℕ}

/-! ### Part 1: Compact-Ball Exit Stopping Time `ζ_R^N` -/

section StoppingTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- First time at which any particle of `X` or `Xbar` reaches norm at least `R`. -/
def ballExitTime (R : ℝ)
    (X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = t ∧
    ∃ i : Fin N, R ≤ ‖X i s ω‖ ∨ R ≤ ‖Xbar i s ω‖}

/-- Definitional unfolding of `ballExitTime`. -/
theorem ballExitTime_def (R : ℝ) (X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    ballExitTime R X Xbar = fun ω ↦
      sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = t ∧
        ∃ i : Fin N, R ≤ ‖X i s ω‖ ∨ R ≤ ‖Xbar i s ω‖} := by rfl

/-- Pointwise evaluation of `ballExitTime`. -/
@[simp] theorem ballExitTime_apply (R : ℝ)
    (X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ballExitTime R X Xbar ω =
      sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = t ∧
        ∃ i : Fin N, R ≤ ‖X i s ω‖ ∨ R ≤ ‖Xbar i s ω‖} := by rfl

/-- Horizon-truncated compact-ball exit stopping time `min T (ballExitTime R X Xbar ω)`. -/
def compactBallStopTime (T : ℝ≥0) (R : ℝ)
    (X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : WithTop ℝ≥0 :=
  min (T : WithTop ℝ≥0) (ballExitTime R X Xbar ω)

/-- Definitional unfolding of `compactBallStopTime`. -/
theorem compactBallStopTime_def (T : ℝ≥0) (R : ℝ)
    (X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    compactBallStopTime T R X Xbar = fun ω ↦
      min (T : WithTop ℝ≥0) (ballExitTime R X Xbar ω) := by rfl

/-- Pointwise evaluation of `compactBallStopTime`. -/
@[simp] theorem compactBallStopTime_apply (T : ℝ≥0) (R : ℝ)
    (X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    compactBallStopTime T R X Xbar ω =
      min (T : WithTop ℝ≥0) (ballExitTime R X Xbar ω) := by rfl

private lemma exists_le_of_stoppedProcess {E : Type*} (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    ∃ u : ℝ≥0, u ≤ s ∧ (u : WithTop ℝ≥0) ≤ τ ω ∧
      ∀ f : ℝ≥0 → Ω → E, stoppedProcess f τ s ω = f u ω := by
  cases hτ : τ ω with
  | top => exact ⟨s, le_rfl, le_top, fun f ↦ stoppedProcess_eq_of_le (by rw [hτ]; exact le_top)⟩
  | coe v =>
    rcases le_total s v with hsv | hvs
    · exact ⟨s, le_rfl, WithTop.coe_le_coe.mpr hsv,
        fun f ↦ stoppedProcess_eq_of_le (by rw [hτ]; exact WithTop.coe_le_coe.mpr hsv)⟩
    · refine ⟨v, hvs, le_rfl, fun f ↦ ?_⟩
      rw [stoppedProcess_eq_of_ge (by rw [hτ]; exact WithTop.coe_le_coe.mpr hvs), hτ]; rfl

private lemma ballExitTime_le_iff {R : ℝ}
    {X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hX_cont : ∀ i, Continuous (fun s ↦ X i s ω))
    (hXbar_cont : ∀ i, Continuous (fun s ↦ Xbar i s ω)) (t : ℝ≥0) :
    ballExitTime R X Xbar ω ≤ (t : WithTop ℝ≥0) ↔
      ∃ s ∈ Set.Icc (0 : ℝ≥0) t, ∃ i : Fin N, R ≤ ‖X i s ω‖ ∨ R ≤ ‖Xbar i s ω‖ := by
  rw [ballExitTime_apply]
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    let U : Set ℝ≥0 :=
      ⋂ i : Fin N, ((fun s ↦ ‖X i s ω‖) ⁻¹' Set.Iio R) ∩
        ((fun s ↦ ‖Xbar i s ω‖) ⁻¹' Set.Iio R)
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
      (isOpen_Iio.preimage (hX_cont i).norm).inter (isOpen_Iio.preimage (hXbar_cont i).norm)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open t
      (Set.mem_iInter.mpr fun i ↦ hno t ⟨zero_le, le_rfl⟩ i)
    let t' : ℝ≥0 := t + ⟨δ / 2, by positivity⟩
    have htt' : t < t' := lt_add_of_pos_right t (by exact_mod_cast half_pos hδ_pos)
    have hle_sInf : (t' : WithTop ℝ≥0) ≤
        sInf {x : WithTop ℝ≥0 | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = x ∧
          ∃ i : Fin N, R ≤ ‖X i s ω‖ ∨ R ≤ ‖Xbar i s ω‖} := by
      refine le_sInf ?_
      rintro _ ⟨s, rfl, i, hi⟩
      by_contra hlt
      push Not at hlt
      have hst' : s ≤ t' := le_of_lt (WithTop.coe_lt_coe.mp hlt)
      have hs_mem : s ∈ U := by
        rcases le_total s t with hst | hts
        · exact Set.mem_iInter.mpr fun j ↦ hno s ⟨zero_le, hst⟩ j
        · refine hball ?_
          rw [Metric.mem_ball, NNReal.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hts))]
          have : (s : ℝ) ≤ (t : ℝ) + δ / 2 := by exact_mod_cast hst'
          linarith
      have hlt_i := Set.mem_iInter.mp hs_mem i
      rcases hi with h1 | h2
      · exact not_lt_of_ge h1 hlt_i.1
      · exact not_lt_of_ge h2 hlt_i.2
    exact not_lt_of_ge (WithTop.coe_le_coe.mp (hle_sInf.trans hle)) htt'
  · rintro ⟨s, hs, i, hi⟩
    refine (sInf_le ?_).trans (WithTop.coe_le_coe.mpr hs.2)
    exact ⟨s, rfl, i, hi⟩

private lemma exists_Icc_le_iff_forall_rat {g : ℝ≥0 → ℝ} (hg : Continuous g) (R : ℝ) (t : ℝ≥0) :
    (∃ s ∈ Set.Icc (0 : ℝ≥0) t, R ≤ g s) ↔
      ∀ n : ℕ, ∃ q : ℚ, R - 1 / ((n : ℝ) + 1) < g (min (q : ℝ).toNNReal t) := by
  constructor
  · rintro ⟨s, hs, hRs⟩ n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases hs.2.eq_or_lt with hst | hst
    · refine ⟨(⌈(t : ℝ)⌉₊ : ℚ), ?_⟩
      have hmin : min ((⌈(t : ℝ)⌉₊ : ℚ) : ℝ).toNNReal t = t := by
        refine min_eq_right ?_
        rw [Real.le_toNNReal_iff_coe_le (by positivity)]
        exact_mod_cast Nat.le_ceil (t : ℝ)
      rw [hmin, ← hst]; linarith
    · obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.mp hg s (1 / ((n : ℝ) + 1)) hδ
      obtain ⟨r, hsr, hrm⟩ := exists_rat_btwn
        (lt_min (NNReal.coe_lt_coe.mpr hst) (lt_add_of_pos_right (s : ℝ) hη_pos))
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := s.coe_nonneg.trans hsr.le
      have hqr : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = (r : ℝ) := Real.coe_toNNReal _ hr_nn
      have hqt : (r : ℝ).toNNReal ≤ t :=
        Real.toNNReal_le_iff_le_coe.mpr (lt_of_lt_of_le hrm (min_le_left _ _)).le
      have hdist : dist (r : ℝ).toNNReal s < η := by
        rw [NNReal.dist_eq, hqr, abs_of_nonneg (sub_nonneg.mpr hsr.le)]
        linarith [lt_of_lt_of_le hrm (min_le_right _ _)]
      have hclose := hη (r : ℝ).toNNReal hdist
      rw [Real.dist_eq, abs_lt] at hclose
      refine ⟨r, ?_⟩
      rw [min_eq_left hqt]; linarith
  · intro hall
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(0 : ℝ≥0), le_rfl, zero_le⟩ hg.continuousOn
    refine ⟨s₀, hs₀, ?_⟩
    have hbound : ∀ n : ℕ, R - 1 / ((n : ℝ) + 1) ≤ g s₀ := fun n ↦ by
      obtain ⟨q, hq⟩ := hall n
      exact hq.le.trans (hmax ⟨zero_le, min_le_right _ _⟩)
    have htend : Tendsto (fun n : ℕ ↦ R - 1 / ((n : ℝ) + 1)) atTop (𝓝 R) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := R)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto htend (.of_forall hbound)

private lemma measurableSet_exists_Icc_le_norm
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_sa : StronglyAdapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun s ↦ Y s ω))
    (R : ℝ) (t : ℝ≥0) :
    MeasurableSet[ℱ t] {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) t, R ≤ ‖Y s ω‖} := by
  have heq : {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) t, R ≤ ‖Y s ω‖} =
      ⋂ n : ℕ, ⋃ q : ℚ,
        (fun ω ↦ ‖Y (min (q : ℝ).toNNReal t) ω‖) ⁻¹' Set.Ioi (R - 1 / ((n : ℝ) + 1)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioi]
    exact exists_Icc_le_iff_forall_rat (hY_cont ω).norm R t
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦ ?_
  exact (((hY_sa (min (q : ℝ).toNNReal t)).mono
    (ℱ.mono (min_le_right _ _))).norm.measurable) measurableSet_Ioi

/-- The compact-ball exit time `ballExitTime` of everywhere-continuous adapted processes is an
`ℱ`-stopping time (without right-continuity of `ℱ`). -/
theorem isStoppingTime_ballExitTime {R : ℝ}
    {X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_sa : ∀ i, StronglyAdapted ℱ (X i)) (hX_cont : ∀ i ω, Continuous (fun s ↦ X i s ω))
    (hXbar_sa : ∀ i, StronglyAdapted ℱ (Xbar i))
    (hXbar_cont : ∀ i ω, Continuous (fun s ↦ Xbar i s ω)) :
    IsStoppingTime ℱ (ballExitTime R X Xbar) := by
  intro t
  have heq : {ω | ballExitTime R X Xbar ω ≤ (t : WithTop ℝ≥0)} =
      ⋃ i : Fin N, ({ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) t, R ≤ ‖X i s ω‖} ∪
        {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) t, R ≤ ‖Xbar i s ω‖}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union]
    rw [ballExitTime_le_iff (fun i ↦ hX_cont i ω) (fun i ↦ hXbar_cont i ω) t]
    constructor
    · rintro ⟨s, hs, i, h1 | h2⟩
      · exact ⟨i, Or.inl ⟨s, hs, h1⟩⟩
      · exact ⟨i, Or.inr ⟨s, hs, h2⟩⟩
    · rintro ⟨i, ⟨s, hs, h1⟩ | ⟨s, hs, h2⟩⟩
      · exact ⟨s, hs, i, Or.inl h1⟩
      · exact ⟨s, hs, i, Or.inr h2⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    (measurableSet_exists_Icc_le_norm (hX_sa i) (hX_cont i) R t).union
      (measurableSet_exists_Icc_le_norm (hXbar_sa i) (hXbar_cont i) R t)

/-- The horizon-truncated exit time `compactBallStopTime` is an `ℱ`-stopping time. -/
theorem isStoppingTime_compactBallStopTime (T : ℝ≥0) {R : ℝ}
    {X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_sa : ∀ i, StronglyAdapted ℱ (X i)) (hX_cont : ∀ i ω, Continuous (fun s ↦ X i s ω))
    (hXbar_sa : ∀ i, StronglyAdapted ℱ (Xbar i))
    (hXbar_cont : ∀ i ω, Continuous (fun s ↦ Xbar i s ω)) :
    IsStoppingTime ℱ (compactBallStopTime T R X Xbar) :=
  (isStoppingTime_const ℱ T).min (isStoppingTime_ballExitTime hX_sa hX_cont hXbar_sa hXbar_cont)

/-- Up to `ballExitTime R X Xbar ω` (for strictly positive times `s > 0`), all particles of `X`
and `Xbar` remain inside the closed ball `B(0, R)`. -/
theorem norm_le_of_le_ballExitTime {R : ℝ}
    {X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hX_cont : ∀ i, Continuous (fun s ↦ X i s ω))
    (hXbar_cont : ∀ i, Continuous (fun s ↦ Xbar i s ω))
    {s : ℝ≥0} (hs_pos : 0 < s) (hs_le : (s : WithTop ℝ≥0) ≤ ballExitTime R X Xbar ω) :
    ∀ i : Fin N, ‖X i s ω‖ ≤ R ∧ ‖Xbar i s ω‖ ≤ R := by
  have hlt : ∀ u : ℝ≥0, u < s → ∀ i : Fin N, ‖X i u ω‖ ≤ R ∧ ‖Xbar i u ω‖ ≤ R := by
    intro u hus i
    have hlt_exit : (u : WithTop ℝ≥0) < ballExitTime R X Xbar ω :=
      (WithTop.coe_lt_coe.mpr hus).trans_le hs_le
    have hnot : ¬ (R ≤ ‖X i u ω‖ ∨ R ≤ ‖Xbar i u ω‖) := by
      intro h
      have hle : ballExitTime R X Xbar ω ≤ (u : WithTop ℝ≥0) := by
        rw [ballExitTime_apply]
        exact sInf_le ⟨u, rfl, i, h⟩
      exact not_lt_of_ge hle hlt_exit
    push Not at hnot
    exact ⟨hnot.1.le, hnot.2.le⟩
  let u : ℕ → ℝ≥0 := fun n ↦ s * ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2)
  have hu_lt : ∀ n : ℕ, u n < s := fun n ↦ by
    dsimp only [u]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ≥0) < (n : ℝ≥0) + 2)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self (n + 1)) hs_pos
  have hu_tend : Tendsto u atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    have hrew : (fun n : ℕ ↦ ((u n : ℝ≥0) : ℝ)) =
        fun n : ℕ ↦ (s : ℝ) * (1 - 1 / ((n : ℝ) + 2)) := by
      ext n; dsimp only [u]; push_cast
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hrew]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        using h1.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := (s : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
  intro i
  exact ⟨le_of_tendsto ((hX_cont i).norm.continuousAt.tendsto.comp hu_tend)
      (.of_forall fun n ↦ (hlt (u n) (hu_lt n) i).1),
    le_of_tendsto ((hXbar_cont i).norm.continuousAt.tendsto.comp hu_tend)
      (.of_forall fun n ↦ (hlt (u n) (hu_lt n) i).2)⟩

/-- If `X` and `Xbar` share initial condition at `t = 0` and have continuous paths, the stopped
particle difference `Xbar i - X i` at `compactBallStopTime T R X Xbar` is bounded by `2 * R`. -/
theorem norm_stopped_sub_le_of_init_eq (T : ℝ≥0) {R : ℝ} (hR : 0 ≤ R)
    {X Xbar : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hX_cont : ∀ j, Continuous (fun r ↦ X j r ω))
    (hXbar_cont : ∀ j, Continuous (fun r ↦ Xbar j r ω))
    (i : Fin N) (hinit : X i 0 ω = Xbar i 0 ω) (s : ℝ≥0) :
    ‖stoppedProcess (fun r ω' ↦ Xbar i r ω' - X i r ω')
      (compactBallStopTime T R X Xbar) s ω‖ ≤ 2 * R := by
  obtain ⟨u, -, hu_le, hstop⟩ :=
    exists_le_of_stoppedProcess (E := EuclideanSpace ℝ (Fin d))
      (compactBallStopTime T R X Xbar) s ω
  rw [hstop (fun r ω' ↦ Xbar i r ω' - X i r ω')]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with hu0 | hu_pos
  · rw [← hu0, hinit, sub_self, norm_zero]; positivity
  · have hbd := norm_le_of_le_ballExitTime hX_cont hXbar_cont hu_pos
      (hu_le.trans (min_le_right _ _)) i
    exact (norm_sub_le _ _).trans (by linarith)

end StoppingTime

/-! ### Part 2: Exact Finite-`N` and Coupled Mean-Field FPF SDE Predicates -/

section SDEPredicates

/-- Strong solution predicate for the exact finite-`N` diffusion map feedback particle filter SDE
with exact discrete Poisson potential (`empGainInf`) and observation signal `dZ_t = h(S_t) dt +
dW_t`. -/
def SolvesExactFiniteNFPF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (V : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (X₀ : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (X : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, StronglyAdapted ℱ (X i)) ∧
  (∀ i ω, Continuous (fun t ↦ X i t ω)) ∧
  (∀ i, BrownianIntegrableVec ℱ P (fun t ω ↦ empGainInf ε (fun m ↦ X m t ω) h i)) ∧
  (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    IntervalIntegrable
      (fun s : ℝ ↦ M (X i s.toNNReal ω) +
        (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
          (h (X i s.toNNReal ω) + empMeanUnif (fun m ↦ X m s.toNNReal ω) h)) •
        empGainInf ε (fun m ↦ X m s.toNNReal ω) h i) volume 0 (t : ℝ)) ∧
  (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    X i t ω = X₀ i ω +
      (∫ s in (0 : ℝ)..(t : ℝ),
        (M (X i s.toNNReal ω) +
          (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
            (h (X i s.toNNReal ω) + empMeanUnif (fun m ↦ X m s.toNNReal ω) h)) •
          empGainInf ε (fun m ↦ X m s.toNNReal ω) h i)) +
      V i t ω +
      itoIntegralVec hW (fun s ω' ↦ empGainInf ε (fun m ↦ X m s ω') h i) t ω)

/-- Definitional unfolding of `SolvesExactFiniteNFPF`. -/
theorem solvesExactFiniteNFPF_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (V : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (X₀ : Fin N → Ω → EuclideanSpace ℝ (Fin d)) :
    SolvesExactFiniteNFPF hW ε M h S V X₀ = fun X ↦
      (∀ i, StronglyAdapted ℱ (X i)) ∧
      (∀ i ω, Continuous (fun t ↦ X i t ω)) ∧
      (∀ i, BrownianIntegrableVec ℱ P (fun t ω ↦ empGainInf ε (fun m ↦ X m t ω) h i)) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntervalIntegrable
          (fun s : ℝ ↦ M (X i s.toNNReal ω) +
            (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
              (h (X i s.toNNReal ω) + empMeanUnif (fun m ↦ X m s.toNNReal ω) h)) •
            empGainInf ε (fun m ↦ X m s.toNNReal ω) h i) volume 0 (t : ℝ)) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X i t ω = X₀ i ω +
          (∫ s in (0 : ℝ)..(t : ℝ),
            (M (X i s.toNNReal ω) +
              (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
                (h (X i s.toNNReal ω) + empMeanUnif (fun m ↦ X m s.toNNReal ω) h)) •
              empGainInf ε (fun m ↦ X m s.toNNReal ω) h i)) +
          V i t ω +
          itoIntegralVec hW (fun s ω' ↦ empGainInf ε (fun m ↦ X m s ω') h i) t ω) := by rfl

/-- Componentwise characterization of `SolvesExactFiniteNFPF`. -/
@[simp] theorem solvesExactFiniteNFPF_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    {ε : ℝ} {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {V : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X₀ : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {X : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    SolvesExactFiniteNFPF hW ε M h S V X₀ X ↔
      (∀ i, StronglyAdapted ℱ (X i)) ∧
      (∀ i ω, Continuous (fun t ↦ X i t ω)) ∧
      (∀ i, BrownianIntegrableVec ℱ P (fun t ω ↦ empGainInf ε (fun m ↦ X m t ω) h i)) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntervalIntegrable
          (fun s : ℝ ↦ M (X i s.toNNReal ω) +
            (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
              (h (X i s.toNNReal ω) + empMeanUnif (fun m ↦ X m s.toNNReal ω) h)) •
            empGainInf ε (fun m ↦ X m s.toNNReal ω) h i) volume 0 (t : ℝ)) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X i t ω = X₀ i ω +
          (∫ s in (0 : ℝ)..(t : ℝ),
            (M (X i s.toNNReal ω) +
              (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
                (h (X i s.toNNReal ω) + empMeanUnif (fun m ↦ X m s.toNNReal ω) h)) •
              empGainInf ε (fun m ↦ X m s.toNNReal ω) h i)) +
          V i t ω +
          itoIntegralVec hW (fun s ω' ↦ empGainInf ε (fun m ↦ X m s ω') h i) t ω) := by rfl

/-- Strong solution predicate for the `N`-particle coupled McKean–Vlasov mean-field FPF system
on product space `Ω_Z × Ω_V` driven by the common observation noise `W` and particle noises `V`. -/
def SolvesCoupledMeanFieldFPF {Ω_Z Ω_V : Type*} [MeasurableSpace Ω_Z] [MeasurableSpace Ω_V]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω_Z × Ω_V))}
    {W : ℝ≥0 → Ω_Z × Ω_V → ℝ} {P : Measure (Ω_Z × Ω_V)}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ≥0 → Ω_Z → Measure (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ≥0 → Ω_Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d))
    (V : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d))
    (X₀ : Fin N → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d))
    (Xbar : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, StronglyAdapted ℱ (Xbar i)) ∧
  (∀ i ω, Continuous (fun t ↦ Xbar i t ω)) ∧
  (∀ i, BrownianIntegrableVec ℱ P
    (fun t ω ↦ meanFieldGainMeas ε (μ t ω.1) h (φ t ω.1) (Xbar i t ω))) ∧
  (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    IntervalIntegrable
      (fun s : ℝ ↦ M (Xbar i s.toNNReal ω) +
        (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
          (h (Xbar i s.toNNReal ω) + ∫ y, h y ∂(μ s.toNNReal ω.1))) •
        meanFieldGainMeas ε (μ s.toNNReal ω.1) h (φ s.toNNReal ω.1) (Xbar i s.toNNReal ω))
      volume 0 (t : ℝ)) ∧
  (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    Xbar i t ω = X₀ i ω +
      (∫ s in (0 : ℝ)..(t : ℝ),
        (M (Xbar i s.toNNReal ω) +
          (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
            (h (Xbar i s.toNNReal ω) + ∫ y, h y ∂(μ s.toNNReal ω.1))) •
          meanFieldGainMeas ε (μ s.toNNReal ω.1) h (φ s.toNNReal ω.1) (Xbar i s.toNNReal ω))) +
      V i t ω +
      itoIntegralVec hW
        (fun s ω' ↦ meanFieldGainMeas ε (μ s ω'.1) h (φ s ω'.1) (Xbar i s ω')) t ω)

/-- Definitional unfolding of `SolvesCoupledMeanFieldFPF`. -/
theorem solvesCoupledMeanFieldFPF_def {Ω_Z Ω_V : Type*} [MeasurableSpace Ω_Z]
    [MeasurableSpace Ω_V] {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω_Z × Ω_V))}
    {W : ℝ≥0 → Ω_Z × Ω_V → ℝ} {P : Measure (Ω_Z × Ω_V)}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ≥0 → Ω_Z → Measure (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ≥0 → Ω_Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d))
    (V : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d))
    (X₀ : Fin N → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)) :
    SolvesCoupledMeanFieldFPF hW ε M h μ φ S V X₀ = fun Xbar ↦
      (∀ i, StronglyAdapted ℱ (Xbar i)) ∧
      (∀ i ω, Continuous (fun t ↦ Xbar i t ω)) ∧
      (∀ i, BrownianIntegrableVec ℱ P
        (fun t ω ↦ meanFieldGainMeas ε (μ t ω.1) h (φ t ω.1) (Xbar i t ω))) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntervalIntegrable
          (fun s : ℝ ↦ M (Xbar i s.toNNReal ω) +
            (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
              (h (Xbar i s.toNNReal ω) + ∫ y, h y ∂(μ s.toNNReal ω.1))) •
            meanFieldGainMeas ε (μ s.toNNReal ω.1) h (φ s.toNNReal ω.1) (Xbar i s.toNNReal ω))
          volume 0 (t : ℝ)) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Xbar i t ω = X₀ i ω +
          (∫ s in (0 : ℝ)..(t : ℝ),
            (M (Xbar i s.toNNReal ω) +
              (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
                (h (Xbar i s.toNNReal ω) + ∫ y, h y ∂(μ s.toNNReal ω.1))) •
              meanFieldGainMeas ε (μ s.toNNReal ω.1) h (φ s.toNNReal ω.1)
                (Xbar i s.toNNReal ω))) +
          V i t ω +
          itoIntegralVec hW
            (fun s ω' ↦ meanFieldGainMeas ε (μ s ω'.1) h (φ s ω'.1) (Xbar i s ω')) t ω) := by
  rfl

/-- Componentwise characterization of `SolvesCoupledMeanFieldFPF`. -/
@[simp] theorem solvesCoupledMeanFieldFPF_iff {Ω_Z Ω_V : Type*} [MeasurableSpace Ω_Z]
    [MeasurableSpace Ω_V] {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω_Z × Ω_V))}
    {W : ℝ≥0 → Ω_Z × Ω_V → ℝ} {P : Measure (Ω_Z × Ω_V)}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    {ε : ℝ} {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : ℝ≥0 → Ω_Z → Measure (EuclideanSpace ℝ (Fin d))}
    {φ : ℝ≥0 → Ω_Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    {V : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    {X₀ : Fin N → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    {Xbar : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)} :
    SolvesCoupledMeanFieldFPF hW ε M h μ φ S V X₀ Xbar ↔
      (∀ i, StronglyAdapted ℱ (Xbar i)) ∧
      (∀ i ω, Continuous (fun t ↦ Xbar i t ω)) ∧
      (∀ i, BrownianIntegrableVec ℱ P
        (fun t ω ↦ meanFieldGainMeas ε (μ t ω.1) h (φ t ω.1) (Xbar i t ω))) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntervalIntegrable
          (fun s : ℝ ↦ M (Xbar i s.toNNReal ω) +
            (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
              (h (Xbar i s.toNNReal ω) + ∫ y, h y ∂(μ s.toNNReal ω.1))) •
            meanFieldGainMeas ε (μ s.toNNReal ω.1) h (φ s.toNNReal ω.1) (Xbar i s.toNNReal ω))
          volume 0 (t : ℝ)) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Xbar i t ω = X₀ i ω +
          (∫ s in (0 : ℝ)..(t : ℝ),
            (M (Xbar i s.toNNReal ω) +
              (h (S s.toNNReal ω) - (1 / 2 : ℝ) *
                (h (Xbar i s.toNNReal ω) + ∫ y, h y ∂(μ s.toNNReal ω.1))) •
              meanFieldGainMeas ε (μ s.toNNReal ω.1) h (φ s.toNNReal ω.1)
                (Xbar i s.toNNReal ω))) +
          V i t ω +
          itoIntegralVec hW
            (fun s ω' ↦ meanFieldGainMeas ε (μ s ω'.1) h (φ s ω'.1) (Xbar i s ω')) t ω) := by
  rfl

end SDEPredicates

/-! ### Part 3: Explicit `N`-Independent Theorem 1.2 Constants -/

section PropagationOfChaosConstants

/-- Explicit `N`-independent Grönwall exponential rate in Theorem 1.2. -/
def pocGronwallRate (ε R T L_M L_h M_h : ℝ) : ℝ :=
  let Kb := (R / ε) * cGammaBall ε R M_h
  6 * T * (L_M + (1 / 2 : ℝ) * L_h * Kb) ^ 2 +
    (48 * T * M_h ^ 2 + 16) * cKBall ε R L_h M_h +
    3 * T * Kb ^ 2 * L_h ^ 2

/-- Definitional unfolding of `pocGronwallRate`. -/
theorem pocGronwallRate_def :
    pocGronwallRate = fun ε R T L_M L_h M_h ↦
      let Kb := (R / ε) * cGammaBall ε R M_h
      6 * T * (L_M + (1 / 2 : ℝ) * L_h * Kb) ^ 2 +
        (48 * T * M_h ^ 2 + 16) * cKBall ε R L_h M_h +
        3 * T * Kb ^ 2 * L_h ^ 2 := by rfl

/-- Pointwise evaluation of `pocGronwallRate`. -/
@[simp] theorem pocGronwallRate_apply (ε R T L_M L_h M_h : ℝ) :
    pocGronwallRate ε R T L_M L_h M_h =
      let Kb := (R / ε) * cGammaBall ε R M_h
      6 * T * (L_M + (1 / 2 : ℝ) * L_h * Kb) ^ 2 +
        (48 * T * M_h ^ 2 + 16) * cKBall ε R L_h M_h +
        3 * T * Kb ^ 2 * L_h ^ 2 := by rfl

/-- Nonnegativity of `pocGronwallRate`. -/
theorem pocGronwallRate_nonneg {ε R T L_M L_h M_h : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) :
    0 ≤ pocGronwallRate ε R T L_M L_h M_h := by
  rw [pocGronwallRate_apply]
  have hck := cKBall_nonneg (R := R) hε hLh hMh
  positivity

/-- Explicit `N`-independent `O(1)` SLLN source constant in Theorem 1.2. -/
def pocSourceConst (ε R c₀ T M_h M_φ : ℝ) : ℝ :=
  let Kb := (R / ε) * cGammaBall ε R M_h
  T * ((48 * T * M_h ^ 2 + 16) * sllnGainConst ε R c₀ M_h M_φ +
    3 * T * Kb ^ 2 * M_h ^ 2)

/-- Definitional unfolding of `pocSourceConst`. -/
theorem pocSourceConst_def :
    pocSourceConst = fun ε R c₀ T M_h M_φ ↦
      let Kb := (R / ε) * cGammaBall ε R M_h
      T * ((48 * T * M_h ^ 2 + 16) * sllnGainConst ε R c₀ M_h M_φ +
        3 * T * Kb ^ 2 * M_h ^ 2) := by rfl

/-- Pointwise evaluation of `pocSourceConst`. -/
@[simp] theorem pocSourceConst_apply (ε R c₀ T M_h M_φ : ℝ) :
    pocSourceConst ε R c₀ T M_h M_φ =
      let Kb := (R / ε) * cGammaBall ε R M_h
      T * ((48 * T * M_h ^ 2 + 16) * sllnGainConst ε R c₀ M_h M_φ +
        3 * T * Kb ^ 2 * M_h ^ 2) := by rfl

/-- Nonnegativity of `pocSourceConst`. -/
theorem pocSourceConst_nonneg {ε R c₀ T M_h M_φ : ℝ}
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hT : 0 ≤ T) :
    0 ≤ pocSourceConst ε R c₀ T M_h M_φ := by
  rw [pocSourceConst_apply]
  have hs := sllnGainConst_nonneg (R := R) (M_h := M_h) (M_φ := M_φ) hε hc₀
  positivity

/-- Explicit `N`-independent constant `C` in Theorem 1.2 (`E[sup ...] ≤ C / N`). -/
def pocBoundConst (ε R c₀ T L_M L_h M_h M_φ : ℝ) : ℝ :=
  pocSourceConst ε R c₀ T M_h M_φ * Real.exp (pocGronwallRate ε R T L_M L_h M_h * T)

/-- Definitional unfolding of `pocBoundConst`. -/
theorem pocBoundConst_def :
    pocBoundConst = fun ε R c₀ T L_M L_h M_h M_φ ↦
      pocSourceConst ε R c₀ T M_h M_φ * Real.exp (pocGronwallRate ε R T L_M L_h M_h * T) := by
  rfl

/-- Pointwise evaluation of `pocBoundConst`. -/
@[simp] theorem pocBoundConst_apply (ε R c₀ T L_M L_h M_h M_φ : ℝ) :
    pocBoundConst ε R c₀ T L_M L_h M_h M_φ =
      pocSourceConst ε R c₀ T M_h M_φ * Real.exp (pocGronwallRate ε R T L_M L_h M_h * T) := by
  rfl

/-- Nonnegativity of `pocBoundConst`. -/
theorem pocBoundConst_nonneg {ε R c₀ T L_M L_h M_h M_φ : ℝ}
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hT : 0 ≤ T) :
    0 ≤ pocBoundConst ε R c₀ T L_M L_h M_h M_φ := by
  rw [pocBoundConst_apply]
  exact mul_nonneg (pocSourceConst_nonneg hε hc₀ hT) (Real.exp_nonneg _)

end PropagationOfChaosConstants

end
end
end Papers.arxiv_2109_02761
