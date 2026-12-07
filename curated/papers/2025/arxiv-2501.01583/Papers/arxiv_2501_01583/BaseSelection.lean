module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keziban Saloglu, Ehsan Taheri,
   "Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional
   Trajectories", arXiv:2501.01583 (v1), https://arxiv.org/abs/2501.01583v1. Original paper
   copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Kepler.InclinedTransfers
public import Papers.arxiv_2501_01583.BaseTrajectory

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Base-Solution Selection Regimes, Mission-Time Relaxation, and 3D Coaxial/Inclined Benchmarks

Formalization of Section I (`Introduction.tex` line 48), Section II.A (`Methods.tex` lines
94–185, Eq. (9), Figs. 4–5), and Section V (`Discussion.tex` Secs. V.A–V.B) of Keziban Saloglu
and Ehsan Taheri, *"Classification and Feasibility Assessment of Infinitely Many Iso-Impulse
Three-Dimensional Trajectories"* (`arXiv:2501.01583v1`), under standard Lean axioms.

## Main declarations

- `BaseAnchorChain.insertZeroImpulse` (`insertZeroImpulse_def`),
  `chainTotalImpulse_insertZeroImpulse`, `IsBoundKeplerChain.insertZeroImpulse`:
  zero-midcourse-impulse embedding of 2-impulse base chains into 3-impulse base chains.
- `BaseCandidateChoice`, `selectBaseTimeFree` (`selectBaseTimeFree_def`,
  `selectBaseTimeFree_ne_unrecoverable`), `selectBaseTimeFixed` (`selectBaseTimeFixed_def`),
  `selectBaseTimeFixed_threeImpulse_of_ge`, `selectBaseTimeFixed_twoImpulse_sacrifice`,
  `selectBaseTimeFixed_unrecoverable_of_lt`: two-stage time-free and time-fixed base-solution
  selectors and exact three-regime partition.
- `availableTOF_add_nat_targetPeriod`, `IsBoundKeplerChain.targetState_add_nat_targetPeriod`,
  `exists_nat_relaxation_timeFeasible`, `terminalCoastTime` (`terminalCoastTime_def`),
  `connectingCoastTime` (`connectingCoastTime_def`), `availableTOF_lt_of_terminalCoast_gt`:
  $\kappa T_f$ mission-time relaxation and terminal-coast tie-breaking.
- `hohmannChain3D`, `biEllipticInclinedChain3D`, `biEllipticChain3D`,
  `nodalPlaneChangeTrajectory3D`, `hohmannChain3D_lt_biEllipticChain3D`,
  `exists_biEllipticChain3D_eq_hohmannChain3D`, `biEllipticChain3D_lt_hohmannChain3D`,
  `exists_biEllipticInclinedChain3D_lt_nodalPlaneChange`,
  `exists_biEllipticInclinedChain3D_lt_nodalPlaneChange_pi_div_three`,
  `chainTotalImpulse_biEllipticInclinedChain3D_eq_radius`: explicit 3D coaxial Hohmann and
  exterior/inclined bi-elliptic base chains and exact optimality regimes.
- `nodalTwoImpulseSplitDeltaV`, `nodalTwoImpulseOptDeltaV`, `nodalThreeImpulseSplitDeltaV`,
  `nodalTwoImpulseOptDeltaV_zero_inc`, `nodalTwoImpulseOptDeltaV_eq_radius`,
  `exists_mem_Icc_nodalTwoImpulseOptDeltaV_eq`, `exists_nodalTwoImpulseSplitDeltaV_lt_endpoints`,
  `nodalThreeImpulseSplitDeltaV_zeros`, `nodalThreeImpulseSplitDeltaV_eq_radius`,
  `nodalThreeImpulseSplitDeltaV_eq_rf`,
  `biParabolicDeltaV_lt_symmetricBiEllipticInclinationDeltaV_of_pi_div_three_le`,
  `exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt_biParabolicDeltaV`,
  `biParabolicDeltaV_lt_biEllipticInclinedChain3D_of_pi_div_three_le`,
  `exists_gt_forall_biEllipticInclinedChain3D_lt_biParabolicDeltaV`: Marec's 3D coaxial nodal
  two- and three-impulse split-inclination cost framework, strict interior split optimality, and
  exact Point-E $i = \pi / 3$ ($60^\circ$) boundary separating bi-parabolic dominance from finite
  bi-elliptic superiority.
- `MaxThreeImpulseHypothesis` (`maxThreeImpulseHypothesis_def`, `maxThreeImpulseHypothesis_iff`),
  `phaseFreeLowerBound_of_maxThreeImpulse`, `maxThreeImpulseHypothesis_circular_self`,
  `witness_phaseFreeLowerBound_of_maxThreeImpulse`: explicit at-most-three-impulse phase-free
  hypothesis and time-fixed rendezvous lower-bound theorem with joint non-vacuity witness.

## Source correspondence

From `arXiv:2501.01583v1`:
- `Introduction.tex` line 48, `Methods.tex` Sec. II.A line 95, `Discussion.tex` Sec. V.A line 41:
  `BaseAnchorChain.insertZeroImpulse`, `chainTotalImpulse_insertZeroImpulse`,
  `IsBoundKeplerChain.insertZeroImpulse`, `MaxThreeImpulseHypothesis`,
  `phaseFreeLowerBound_of_maxThreeImpulse`.
- `Methods.tex` Sec. II.A lines 98–122 & Fig. `\ref{fig:two_three_imp}` (Fig. 4): exact coplanar
  (`i = 0`) Hoelker–Silber–Edelbaum partition (`hohmannChain3D`, `biEllipticChain3D`,
  `hohmannChain3D_lt_biEllipticChain3D`, `exists_biEllipticChain3D_eq_hohmannChain3D`,
  `biEllipticChain3D_lt_hohmannChain3D`), nodal two- and three-impulse split-inclination
  optimization (`nodalTwoImpulseSplitDeltaV`, `nodalTwoImpulseOptDeltaV`,
  `exists_nodalTwoImpulseSplitDeltaV_lt_endpoints`, `nodalThreeImpulseSplitDeltaV`), and the
  equal-radius (`β = 1`) symmetric bi-elliptic vs. direct plane-change and Point-E $i = \pi / 3$
  ($60^\circ$) bi-parabolic thresholds (`biEllipticInclinedChain3D`,
  `nodalPlaneChangeTrajectory3D`, `exists_biEllipticInclinedChain3D_lt_nodalPlaneChange`,
  `exists_biEllipticInclinedChain3D_lt_nodalPlaneChange_pi_div_three`,
  `biParabolicDeltaV_lt_biEllipticInclinedChain3D_of_pi_div_three_le`,
  `exists_gt_forall_biEllipticInclinedChain3D_lt_biParabolicDeltaV`).
- `Methods.tex` Sec. II.A Eq. `\eqref{eq:addkappaTf}` (9), Fig. `\ref{fig:flowchart_base}` (Fig. 5)
  & `Discussion.tex` Secs. V.A–V.B: `selectBaseTimeFree`, `selectBaseTimeFixed`,
  `selectBaseTimeFixed_threeImpulse_of_ge`, `selectBaseTimeFixed_twoImpulse_sacrifice`,
  `selectBaseTimeFixed_unrecoverable_of_lt`, `exists_nat_relaxation_timeFeasible`,
  `availableTOF_lt_of_terminalCoast_gt`.

## Formalization notes

None in this module (see `Papers/arxiv_2501_01583/README.md` for compiled-source discrepancy
analyses in Sections I.B, III, III.B, and the Appendix, and the minor Fig. 4 Point-E digitization
note).
-/

public section

namespace Papers.arxiv_2501_01583

open scoped InnerProductSpace BigOperators

private lemma norm_sq_euclidean3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-! ### Zero-midcourse-impulse 2-into-3 base-chain embedding -/

/-- **Zero-midcourse-impulse 2-into-3 embedding**: subdividing the connecting coast arc of a
two-impulse base chain at local time `s` inserts a zero-magnitude middle impulse. -/
def BaseAnchorChain.insertZeroImpulse (chain : TwoImpulseBaseTrajectory) (s : ℝ) :
    ThreeImpulseBaseTrajectory :=
  mkThreeImpulseBase (chain.baseArcs 0) (chain.baseArcs 1) (fun t ↦ chain.baseArcs 1 (t + s))
    (chain.baseArcs 2) (chain.segDurations 0) s (chain.segDurations 1 - s) (chain.segDurations 2)

lemma insertZeroImpulse_def (chain : TwoImpulseBaseTrajectory) (s : ℝ) :
    chain.insertZeroImpulse s = mkThreeImpulseBase (chain.baseArcs 0) (chain.baseArcs 1)
      (fun t ↦ chain.baseArcs 1 (t + s)) (chain.baseArcs 2)
      (chain.segDurations 0) s (chain.segDurations 1 - s) (chain.segDurations 2) := by rfl

@[simp, grind =] theorem anchorDeltaV_insertZeroImpulse_zero (chain : TwoImpulseBaseTrajectory)
    (s : ℝ) : (chain.insertZeroImpulse s).anchorDeltaV 0 = chain.anchorDeltaV 0 := by
  simp [insertZeroImpulse_def, anchorDeltaV_def, velOut_def, velIn_def]

@[simp, grind =] theorem anchorDeltaV_insertZeroImpulse_one (chain : TwoImpulseBaseTrajectory)
    (s : ℝ) : (chain.insertZeroImpulse s).anchorDeltaV 1 = 0 := by
  simp only [insertZeroImpulse_def, anchorDeltaV_def, velOut_def, velIn_def,
    mkThreeImpulseBase_baseArcs, mkThreeImpulseBase_segDurations]
  dsimp; rw [deriv_comp_add_const, zero_add, sub_self]

@[simp, grind =] theorem anchorDeltaV_insertZeroImpulse_two (chain : TwoImpulseBaseTrajectory)
    (s : ℝ) : (chain.insertZeroImpulse s).anchorDeltaV 2 = chain.anchorDeltaV 1 := by
  simp only [insertZeroImpulse_def, anchorDeltaV_def, velOut_def, velIn_def,
    mkThreeImpulseBase_baseArcs, mkThreeImpulseBase_segDurations]
  dsimp; rw [deriv_comp_add_const, sub_add_cancel]

@[simp, grind =] theorem chainTotalImpulse_insertZeroImpulse (chain : TwoImpulseBaseTrajectory)
    (s : ℝ) : (chain.insertZeroImpulse s).chainTotalImpulse = chain.chainTotalImpulse := by
  rw [chainTotalImpulse_threeImpulse, chainTotalImpulse_twoImpulse,
    anchorDeltaV_insertZeroImpulse_zero, anchorDeltaV_insertZeroImpulse_one,
    anchorDeltaV_insertZeroImpulse_two, norm_zero, add_zero]

@[simp, grind =] theorem baseCoastTime_insertZeroImpulse (chain : TwoImpulseBaseTrajectory)
    (s : ℝ) : (chain.insertZeroImpulse s).baseCoastTime = chain.baseCoastTime := by
  rw [baseCoastTime_def, baseCoastTime_def, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [insertZeroImpulse_def, mkThreeImpulseBase_segDurations]; dsimp; ring

@[simp, grind =] theorem availableTOF_insertZeroImpulse (chain : TwoImpulseBaseTrajectory)
    (s missionTime : ℝ) :
    (chain.insertZeroImpulse s).availableTOF missionTime = chain.availableTOF missionTime := by
  rw [availableTOF_def, availableTOF_def, baseCoastTime_insertZeroImpulse]

/-- Subdividing a bound two-impulse chain at `s ∈ [0, segDurations 1]` yields a bound three-impulse
chain. -/
theorem IsBoundKeplerChain.insertZeroImpulse {mu : ℝ} {chain : TwoImpulseBaseTrajectory}
    (h : IsBoundKeplerChain mu chain) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ chain.segDurations 1) :
    IsBoundKeplerChain mu (chain.insertZeroImpulse s) := by
  have hEs_eq := (h.isKeplerSolutionOn 1).visVivaEnergy_eq_of_convex convex_univ
    (Set.mem_univ s) (Set.mem_univ 0)
  have hE_s : Dynamics.visVivaEnergy mu (chain.baseArcs 1 s) (deriv (chain.baseArcs 1) s) < 0 :=
    hEs_eq.symm ▸ h.visVivaEnergy_zero_neg 1
  have hper_s : Dynamics.keplerStatePeriod mu (chain.baseArcs 1 s) (deriv (chain.baseArcs 1) s) =
      chain.segPeriod mu 1 := by
    rw [segPeriod_def, Dynamics.keplerStatePeriod_eq_iff_visVivaEnergy_eq h.mu_pos hE_s
      (h.visVivaEnergy_zero_neg 1)]; exact hEs_eq
  have hli_s : LinearIndependent ℝ ![chain.baseArcs 1 s, deriv (chain.baseArcs 1) s] := by
    rw [← Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent,
      (h.isKeplerSolutionOn 1).keplerAngularMomentumSq_eq_of_convex convex_univ (Set.mem_univ s)
        (Set.mem_univ 0), Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent]
    exact h.linearIndependent_zero 1
  rw [isBoundKeplerChain_iff]
  refine ⟨h.mu_pos, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j k t ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> simp only [insertZeroImpulse_def, mkThreeImpulseBase_segDurations]
    exacts [h.segDurations_nonneg 0, hs0, by dsimp; linarith, h.segDurations_nonneg 2]
  · fin_cases j <;> simp only [insertZeroImpulse_def, mkThreeImpulseBase_baseArcs]
    exacts [h.isKeplerSolutionOn 0, h.isKeplerSolutionOn 1,
      ((h.isKeplerSolutionOn 1).shift s).mono fun _ _ ↦ Set.mem_univ _, h.isKeplerSolutionOn 2]
  · fin_cases j <;> simp only [insertZeroImpulse_def, mkThreeImpulseBase_baseArcs]
    exacts [h.visVivaEnergy_zero_neg 0, h.visVivaEnergy_zero_neg 1,
      by dsimp; rwa [deriv_comp_add_const, zero_add], h.visVivaEnergy_zero_neg 2]
  · fin_cases j <;> simp only [insertZeroImpulse_def, mkThreeImpulseBase_baseArcs]
    exacts [h.linearIndependent_zero 0, h.linearIndependent_zero 1,
      by dsimp; rwa [deriv_comp_add_const, zero_add], h.linearIndependent_zero 2]
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hp0 : (chain.insertZeroImpulse s).segPeriod mu 0 = chain.segPeriod mu 0 := by
        simp [segPeriod_def, insertZeroImpulse_def]
      rw [hp0]; simp only [insertZeroImpulse_def, mkThreeImpulseBase_baseArcs]; dsimp
      exact h.periodic 0 k t
    · have hp1 : (chain.insertZeroImpulse s).segPeriod mu 1 = chain.segPeriod mu 1 := by
        simp [segPeriod_def, insertZeroImpulse_def]
      rw [hp1]; simp only [insertZeroImpulse_def, mkThreeImpulseBase_baseArcs]; dsimp
      exact h.periodic 1 k t
    · have hp2 : (chain.insertZeroImpulse s).segPeriod mu 2 = chain.segPeriod mu 1 := by
        rw [segPeriod_def, insertZeroImpulse_def, mkThreeImpulseBase_baseArcs]
        dsimp; rwa [deriv_comp_add_const, zero_add]
      rw [hp2]; simp only [insertZeroImpulse_def, mkThreeImpulseBase_baseArcs]; dsimp
      rw [deriv_comp_add_const, deriv_comp_add_const,
        show t + ↑k * chain.segPeriod mu 1 + s = (t + s) + ↑k * chain.segPeriod mu 1 by ring]
      exact h.periodic 1 k (t + s)
    · have hp3 : (chain.insertZeroImpulse s).segPeriod mu 3 = chain.segPeriod mu 2 := by
        simp [segPeriod_def, insertZeroImpulse_def]
      rw [hp3]; simp only [insertZeroImpulse_def, mkThreeImpulseBase_baseArcs]; dsimp
      exact h.periodic 2 k t
  · fin_cases i <;>
      simp only [insertZeroImpulse_def, mkThreeImpulseBase_baseArcs,
        mkThreeImpulseBase_segDurations]
    exacts [h.junction_eq 0, by dsimp; rw [zero_add],
      by dsimp; rw [sub_add_cancel]; exact h.junction_eq 1]

/-! ### Base-solution selection and mission-time relaxation -/

/-- Candidate outcome of the two-stage base-solution selection procedure. -/
inductive BaseCandidateChoice | twoImpulse | threeImpulse | unrecoverable
  deriving DecidableEq, Repr

/-- Total impulse associated with `choice` given candidate totals `dv₂` and `dv₃`. -/
def selectedDeltaV (choice : BaseCandidateChoice) (dv₂ dv₃ : ℝ) : ℝ :=
  match choice with
  | .twoImpulse => dv₂ | .threeImpulse => dv₃ | .unrecoverable => max dv₂ dv₃

@[simp, grind =] lemma selectedDeltaV_twoImpulse (dv₂ dv₃ : ℝ) :
    selectedDeltaV .twoImpulse dv₂ dv₃ = dv₂ := by rfl
@[simp, grind =] lemma selectedDeltaV_threeImpulse (dv₂ dv₃ : ℝ) :
    selectedDeltaV .threeImpulse dv₂ dv₃ = dv₃ := by rfl
@[simp, grind =] lemma selectedDeltaV_unrecoverable (dv₂ dv₃ : ℝ) :
    selectedDeltaV .unrecoverable dv₂ dv₃ = max dv₂ dv₃ := by rfl

/-- Base coast flight time associated with `choice` given candidate durations `t₂` and `t₃`. -/
def selectedFlightTime (choice : BaseCandidateChoice) (t₂ t₃ : ℝ) : ℝ :=
  match choice with
  | .twoImpulse => t₂ | .threeImpulse => t₃ | .unrecoverable => max t₂ t₃

@[simp, grind =] lemma selectedFlightTime_twoImpulse (t₂ t₃ : ℝ) :
    selectedFlightTime .twoImpulse t₂ t₃ = t₂ := by rfl
@[simp, grind =] lemma selectedFlightTime_threeImpulse (t₂ t₃ : ℝ) :
    selectedFlightTime .threeImpulse t₂ t₃ = t₃ := by rfl
@[simp, grind =] lemma selectedFlightTime_unrecoverable (t₂ t₃ : ℝ) :
    selectedFlightTime .unrecoverable t₂ t₃ = max t₂ t₃ := by rfl

/-- **Time-free base-solution selector**: sorts primarily by total impulse `min dv₂ dv₃` and breaks
ties by shorter base flight time `min t₂ t₃`. -/
noncomputable def selectBaseTimeFree (dv₂ t₂ dv₃ t₃ : ℝ) : BaseCandidateChoice :=
  if dv₂ < dv₃ then .twoImpulse
  else if dv₃ < dv₂ then .threeImpulse
  else if t₂ ≤ t₃ then .twoImpulse else .threeImpulse

lemma selectBaseTimeFree_def (dv₂ t₂ dv₃ t₃ : ℝ) :
    selectBaseTimeFree dv₂ t₂ dv₃ t₃ =
      if dv₂ < dv₃ then .twoImpulse
      else if dv₃ < dv₂ then .threeImpulse
      else if t₂ ≤ t₃ then .twoImpulse else .threeImpulse := by rfl

/-- `selectBaseTimeFree` always selects either `.twoImpulse` or `.threeImpulse`. -/
theorem selectBaseTimeFree_ne_unrecoverable (dv₂ t₂ dv₃ t₃ : ℝ) :
    selectBaseTimeFree dv₂ t₂ dv₃ t₃ ≠ .unrecoverable := by
  rw [selectBaseTimeFree_def]; split_ifs <;> decide

/-- `selectBaseTimeFree` achieves the exact minimum total impulse `min dv₂ dv₃`. -/
theorem selectedDeltaV_selectBaseTimeFree_eq_min (dv₂ t₂ dv₃ t₃ : ℝ) :
    selectedDeltaV (selectBaseTimeFree dv₂ t₂ dv₃ t₃) dv₂ dv₃ = min dv₂ dv₃ := by
  rw [selectBaseTimeFree_def]; split_ifs with h₁ h₂
  · exact (min_eq_left h₁.le).symm
  · exact (min_eq_right h₂.le).symm
  · simp [le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)]
  · simp [le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)]

/-- Upper bound companion to `selectedDeltaV_selectBaseTimeFree_eq_min`. -/
theorem selectedDeltaV_selectBaseTimeFree_le_min (dv₂ t₂ dv₃ t₃ : ℝ) :
    selectedDeltaV (selectBaseTimeFree dv₂ t₂ dv₃ t₃) dv₂ dv₃ ≤ min dv₂ dv₃ :=
  (selectedDeltaV_selectBaseTimeFree_eq_min dv₂ t₂ dv₃ t₃).le

/-- When `dv₂ = dv₃`, `selectBaseTimeFree` achieves the minimum base flight time `min t₂ t₃`. -/
theorem selectedFlightTime_selectBaseTimeFree_eq_min_of_eq {dv₂ dv₃ : ℝ} (h : dv₂ = dv₃)
    (t₂ t₃ : ℝ) :
    selectedFlightTime (selectBaseTimeFree dv₂ t₂ dv₃ t₃) t₂ t₃ = min t₂ t₃ := by
  subst h; rw [selectBaseTimeFree_def]; simp only [lt_irrefl, ↓reduceIte]; split_ifs with ht
  · exact (min_eq_left ht).symm
  · exact (min_eq_right (not_le.mp ht).le).symm

/-- **Time-fixed rendezvous base-solution selector**: filters first by time feasibility
`T₀ ≤ tof` and second by minimum total impulse. -/
noncomputable def selectBaseTimeFixed (T₀ tof₂ dv₂ tof₃ dv₃ : ℝ) : BaseCandidateChoice :=
  if T₀ ≤ tof₂ ∧ T₀ ≤ tof₃ then if dv₂ ≤ dv₃ then .twoImpulse else .threeImpulse
  else if T₀ ≤ tof₂ then .twoImpulse
  else if T₀ ≤ tof₃ then .threeImpulse else .unrecoverable

lemma selectBaseTimeFixed_def (T₀ tof₂ dv₂ tof₃ dv₃ : ℝ) :
    selectBaseTimeFixed T₀ tof₂ dv₂ tof₃ dv₃ =
      if T₀ ≤ tof₂ ∧ T₀ ≤ tof₃ then if dv₂ ≤ dv₃ then .twoImpulse else .threeImpulse
      else if T₀ ≤ tof₂ then .twoImpulse
      else if T₀ ≤ tof₃ then .threeImpulse else .unrecoverable := by rfl

/-- `selectBaseTimeFixed` returns `.unrecoverable` iff both available times fall strictly below
`T₀`. -/
theorem selectBaseTimeFixed_eq_unrecoverable_iff (T₀ tof₂ dv₂ tof₃ dv₃ : ℝ) :
    selectBaseTimeFixed T₀ tof₂ dv₂ tof₃ dv₃ = .unrecoverable ↔ tof₂ < T₀ ∧ tof₃ < T₀ := by
  rw [selectBaseTimeFixed_def]
  refine ⟨fun h ↦ by split_ifs at h; exact ⟨not_le.mp ‹¬ T₀ ≤ tof₂›, not_le.mp ‹¬ T₀ ≤ tof₃›⟩, ?_⟩
  rintro ⟨h₂, h₃⟩; simp [not_le.mpr h₂, not_le.mpr h₃]

/-- **Time-fixed selection Regime 1**: when `missionTime ≥ tCoast₃ + T₀`, `dv₃ < dv₂`, and
`tCoast₂ ≤ tCoast₃`, `selectBaseTimeFixed` recovers `.threeImpulse`. -/
theorem selectBaseTimeFixed_threeImpulse_of_ge {T₀ tCoast₂ tCoast₃ dv₂ dv₃ missionTime : ℝ}
    (hdv : dv₃ < dv₂) (htc : tCoast₂ ≤ tCoast₃) (hm : tCoast₃ + T₀ ≤ missionTime) :
    selectBaseTimeFixed T₀ (missionTime - tCoast₂) dv₂ (missionTime - tCoast₃) dv₃ =
      .threeImpulse := by
  simp [selectBaseTimeFixed_def, show T₀ ≤ missionTime - tCoast₂ by linarith,
    show T₀ ≤ missionTime - tCoast₃ by linarith, not_le.mpr hdv]

/-- **Time-fixed selection Regime 2**: when `tCoast₂ + T₀ ≤ missionTime < tCoast₃ + T₀` and
`dv₃ < dv₂`, `selectBaseTimeFixed` selects `.twoImpulse` with positive impulse sacrifice
`0 < dv₂ - dv₃`. -/
theorem selectBaseTimeFixed_twoImpulse_sacrifice {T₀ tCoast₂ tCoast₃ dv₂ dv₃ missionTime : ℝ}
    (hdv : dv₃ < dv₂) (hm_lo : tCoast₂ + T₀ ≤ missionTime) (hm_hi : missionTime < tCoast₃ + T₀) :
    selectBaseTimeFixed T₀ (missionTime - tCoast₂) dv₂ (missionTime - tCoast₃) dv₃ = .twoImpulse ∧
      0 < dv₂ - dv₃ :=
  ⟨by simp [selectBaseTimeFixed_def, show T₀ ≤ missionTime - tCoast₂ by linarith,
      show ¬ T₀ ≤ missionTime - tCoast₃ by linarith], sub_pos.mpr hdv⟩

/-- **Time-fixed selection Regime 3**: when `missionTime < tCoast₂ + T₀` and `tCoast₂ ≤ tCoast₃`,
neither base candidate is time-feasible and `selectBaseTimeFixed` returns `.unrecoverable`. -/
theorem selectBaseTimeFixed_unrecoverable_of_lt {T₀ tCoast₂ tCoast₃ dv₂ dv₃ missionTime : ℝ}
    (htc : tCoast₂ ≤ tCoast₃) (hm : missionTime < tCoast₂ + T₀) :
    selectBaseTimeFixed T₀ (missionTime - tCoast₂) dv₂ (missionTime - tCoast₃) dv₃ =
      .unrecoverable :=
  (selectBaseTimeFixed_eq_unrecoverable_iff _ _ _ _ _).mpr ⟨by linarith, by linarith⟩

/-- **Mission-time relaxation identity**: extending `missionTime` by `κ` target-orbit revolutions
adds `κ * targetPeriod` directly to `availableTOF`. -/
theorem availableTOF_add_nat_targetPeriod (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (missionTime : ℝ) (κ : ℕ) :
    chain.availableTOF (missionTime + (κ : ℝ) * chain.targetPeriod mu) =
      chain.availableTOF missionTime + (κ : ℝ) * chain.targetPeriod mu := by
  rw [availableTOF_def, availableTOF_def]; ring

/-- **Target-orbit rendezvous state invariance**: shifting the arrival epoch by `κ` target orbital
periods preserves both position and velocity on the target orbit. -/
theorem IsBoundKeplerChain.targetState_add_nat_targetPeriod {mu : ℝ} {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain) (t_f : ℝ) (κ : ℕ) :
    chain.baseArcs (Fin.last n_i) (t_f + (κ : ℝ) * chain.targetPeriod mu) =
        chain.baseArcs (Fin.last n_i) t_f ∧
      deriv (chain.baseArcs (Fin.last n_i)) (t_f + (κ : ℝ) * chain.targetPeriod mu) =
        deriv (chain.baseArcs (Fin.last n_i)) t_f := by
  simpa only [targetPeriod_def, Int.cast_natCast] using h.periodic (Fin.last n_i) (κ : ℤ) t_f

/-- **Recovery of time feasibility via $\kappa T_f$ relaxation**: whenever `0 < targetPeriod`, some
natural multiple `κ` of the target period makes `T₀ ≤ availableTOF`. -/
theorem exists_nat_relaxation_timeFeasible {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (hTf : 0 < chain.targetPeriod mu) (T₀ missionTime : ℝ) :
    ∃ κ : ℕ, T₀ ≤ chain.availableTOF (missionTime + (κ : ℝ) * chain.targetPeriod mu) := by
  obtain ⟨κ, hκ⟩ := exists_nat_gt ((T₀ - chain.availableTOF missionTime) / chain.targetPeriod mu)
  exact ⟨κ, by rw [availableTOF_add_nat_targetPeriod]; linarith [(div_lt_iff₀ hTf).mp hκ]⟩

/-- Sum $t_{c,1} + t_{c,2}$ of initial and final terminal coast durations of `chain`. -/
def BaseAnchorChain.terminalCoastTime {m : ℕ} (chain : BaseAnchorChain (m + 1)) : ℝ :=
  chain.segDurations 0 + chain.segDurations (Fin.last (m + 1))

lemma terminalCoastTime_def {m : ℕ} (chain : BaseAnchorChain (m + 1)) :
    chain.terminalCoastTime = chain.segDurations 0 + chain.segDurations (Fin.last (m + 1)) := by rfl

/-- Sum of interior connecting-arc coast durations of `chain`. -/
def BaseAnchorChain.connectingCoastTime {m : ℕ} (chain : BaseAnchorChain (m + 1)) : ℝ :=
  ∑ i : Fin m, chain.segDurations i.castSucc.succ

lemma connectingCoastTime_def {m : ℕ} (chain : BaseAnchorChain (m + 1)) :
    chain.connectingCoastTime = ∑ i : Fin m, chain.segDurations i.castSucc.succ := by rfl

export BaseAnchorChain (terminalCoastTime connectingCoastTime)

/-- Decomposition of `baseCoastTime` into `terminalCoastTime + connectingCoastTime`. -/
theorem baseCoastTime_eq_terminalCoastTime_add_connectingCoastTime {m : ℕ}
    (chain : BaseAnchorChain (m + 1)) :
    chain.baseCoastTime = chain.terminalCoastTime + chain.connectingCoastTime := by
  rw [baseCoastTime_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last,
    terminalCoastTime_def, connectingCoastTime_def]; ring

/-- **Equal-$\Delta v$ terminal-coast tie-breaking**: among base chains with equal interior
connecting coast time, smaller `terminalCoastTime` yields strictly larger `availableTOF`. -/
theorem availableTOF_lt_of_terminalCoast_gt {m : ℕ} {c₁ c₂ : BaseAnchorChain (m + 1)}
    (hconn : c₁.connectingCoastTime = c₂.connectingCoastTime)
    (hterm : c₁.terminalCoastTime < c₂.terminalCoastTime) (missionTime : ℝ) :
    c₂.availableTOF missionTime < c₁.availableTOF missionTime := by
  rw [availableTOF_def, availableTOF_def,
    baseCoastTime_eq_terminalCoastTime_add_connectingCoastTime,
    baseCoastTime_eq_terminalCoastTime_add_connectingCoastTime, hconn]; linarith

/-! ### Explicit 3D coaxial Hohmann and exterior/inclined bi-elliptic base chains -/

private noncomputable def basisX3D : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
private noncomputable def basisY3D : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
private noncomputable def inclinedY3D (inc : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, Real.cos inc, Real.sin inc]

private lemma norm_basisX3D : ‖basisX3D‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_euclidean3]; simp [basisX3D])

private lemma norm_basisY3D : ‖basisY3D‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_euclidean3]; simp [basisY3D])

private lemma norm_inclinedY3D (inc : ℝ) : ‖inclinedY3D inc‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [norm_sq_euclidean3]; dsimp [inclinedY3D]
    rw [zero_pow (by decide), zero_add, Real.cos_sq_add_sin_sq, one_pow])

private lemma inclinedY3D_zero : inclinedY3D 0 = basisY3D := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [inclinedY3D, basisY3D]

private lemma inner_basisX3D_inclinedY3D (inc : ℝ) : ⟪basisX3D, inclinedY3D inc⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp [basisX3D, inclinedY3D]

private lemma inner_basisX3D_basisY3D : ⟪basisX3D, basisY3D⟫_ℝ = 0 := by
  rw [← inclinedY3D_zero]; exact inner_basisX3D_inclinedY3D 0

private lemma norm_basisY3D_sub_inclinedY3D {inc : ℝ} (hinc : inc ∈ Set.Icc 0 Real.pi) :
    ‖basisY3D - inclinedY3D inc‖ = 2 * Real.sin (inc / 2) := by
  have hsin_nn : 0 ≤ Real.sin (inc / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hinc.1 zero_le_two)
      (by linarith [hinc.2, Real.pi_pos])
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hsin_nn)).mp ?_
  have hcos : Real.cos inc = Real.cos (inc / 2) ^ 2 - Real.sin (inc / 2) ^ 2 :=
    calc Real.cos inc = Real.cos (inc / 2 + inc / 2) := congrArg Real.cos (by ring)
      _ = Real.cos (inc / 2) ^ 2 - Real.sin (inc / 2) ^ 2 := by rw [Real.cos_add]; ring
  rw [norm_sq_euclidean3]; dsimp [basisY3D, inclinedY3D]
  linear_combination 1 * Real.cos_sq_add_sin_sq inc - 2 * hcos -
    2 * Real.cos_sq_add_sin_sq (inc / 2)

private lemma linearIndependent_orthog_smul {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0) {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0)
    (hc₂ : c₂ ≠ 0) : LinearIndependent ℝ ![c₁ • p, c₂ • q] := by
  rw [← Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent,
    Dynamics.keplerAngularMomentumSq_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hp, hq, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hpq,
    mul_zero, mul_zero, zero_pow (by decide), sub_zero]
  exact mul_pos (sq_pos_of_ne_zero hc₁) (sq_pos_of_ne_zero hc₂)

private lemma deriv_circularKeplerOrbit_zero {mu R : ℝ} (hmu : 0 ≤ mu) (hR : 0 < R)
    (p q : EuclideanSpace ℝ (Fin 3)) :
    deriv (Dynamics.circularKeplerOrbit mu R p q) 0 = Real.sqrt (mu / R) • q := by
  rw [Dynamics.deriv_circularKeplerOrbit, mul_zero, Real.sin_zero, Real.cos_zero, mul_zero,
    neg_zero, zero_smul, zero_add, mul_one]; congr 1
  refine (sq_eq_sq₀ (mul_nonneg hR.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg hmu (pow_pos hR 3).le), Real.sq_sqrt (div_nonneg hmu hR.le)]
  field_simp [hR.ne']

private lemma isBoundSegment_circular {mu R : ℝ} (hmu : 0 < mu) (hR : 0 < R)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    let r := Dynamics.circularKeplerOrbit mu R p q
    Dynamics.IsKeplerSolutionOn mu r Set.univ ∧ Dynamics.visVivaEnergy mu (r 0) (deriv r 0) < 0 ∧
      LinearIndependent ℝ ![r 0, deriv r 0] ∧
      ∀ (k : ℤ) (t : ℝ), r (t + (k : ℝ) * Dynamics.keplerStatePeriod mu (r 0) (deriv r 0)) = r t ∧
        deriv r (t + (k : ℝ) * Dynamics.keplerStatePeriod mu (r 0) (deriv r 0)) = deriv r t := by
  intro r
  have heq : r = Dynamics.perifocalKeplerOrbit mu R 0 0 p q :=
    funext fun t ↦ (Dynamics.perifocalKeplerOrbit_zero_ecc_zero_phase mu R p q t).symm
  refine ⟨Dynamics.isKeplerSolutionOn_circularKeplerOrbit hp hq hpq hR hmu,
    by rw [Dynamics.visVivaEnergy_circularKeplerOrbit hp hq hpq hR hmu 0]
       exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hmu) (mul_pos two_pos hR),
    by dsimp [r]; rw [Dynamics.circularKeplerOrbit_zero, deriv_circularKeplerOrbit_zero hmu.le hR]
       exact linearIndependent_orthog_smul hp hq hpq hR.ne'
         (Real.sqrt_pos.mpr (div_pos hmu hR)).ne', fun k t ↦ ?_⟩
  rw [heq, Dynamics.keplerStatePeriod_perifocalKeplerOrbit hp hq hpq hmu hR le_rfl zero_lt_one 0 0]
  exact ⟨Dynamics.perifocalKeplerOrbit_periodic hmu hR le_rfl zero_lt_one 0 p q t k,
    Dynamics.deriv_perifocalKeplerOrbit_periodic hmu hR le_rfl zero_lt_one 0 p q t k⟩

private lemma apsidal_perifocal_eval {mu r₁ r₂ : ℝ} (hmu : 0 < mu) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (p q : EuclideanSpace ℝ (Fin 3)) :
    let a := (r₁ + r₂) / 2; let e := (r₂ - r₁) / (r₁ + r₂)
    let thalf := Dynamics.keplerPeriodOfSma mu a / 2
    0 < a ∧ 0 ≤ e ∧ e < 1 ∧ 0 ≤ thalf ∧
      Dynamics.perifocalKeplerOrbit mu a e 0 p q 0 = r₁ • p ∧
      deriv (Dynamics.perifocalKeplerOrbit mu a e 0 p q) 0 =
        (Real.sqrt (2 * r₂ / (r₁ + r₂)) * Real.sqrt (mu / r₁)) • q ∧
      Dynamics.perifocalKeplerOrbit mu a e 0 p q thalf = (-r₂) • p ∧
      deriv (Dynamics.perifocalKeplerOrbit mu a e 0 p q) thalf =
        (-(Real.sqrt (2 * r₁ / (r₁ + r₂)) * Real.sqrt (mu / r₂))) • q ∧
      Dynamics.perifocalKeplerOrbit mu a e Real.pi p q 0 = (-r₂) • p ∧
      deriv (Dynamics.perifocalKeplerOrbit mu a e Real.pi p q) 0 =
        (-(Real.sqrt (2 * r₁ / (r₁ + r₂)) * Real.sqrt (mu / r₂))) • q ∧
      Dynamics.perifocalKeplerOrbit mu a e Real.pi p q thalf = r₁ • p ∧
      deriv (Dynamics.perifocalKeplerOrbit mu a e Real.pi p q) thalf =
        (Real.sqrt (2 * r₂ / (r₁ + r₂)) * Real.sqrt (mu / r₁)) • q := by
  intro a e thalf; have hr₂ : 0 < r₂ := hr₁.trans hr₁₂; have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have ha : 0 < a := div_pos hsum two_pos
  have he0 : 0 ≤ e := div_nonneg (sub_nonneg.mpr hr₁₂.le) hsum.le
  have he1 : e < 1 := (div_lt_one hsum).mpr (by linarith)
  have hthalf : 0 ≤ thalf := div_nonneg (Dynamics.keplerPeriodOfSma_pos hmu ha).le zero_le_two
  have h1me : 1 - e = 2 * r₁ / (r₁ + r₂) := by dsimp [e]; field_simp [hsum.ne']; ring
  have h1pe : 1 + e = 2 * r₂ / (r₁ + r₂) := by dsimp [e]; field_simp [hsum.ne']; ring
  have hn_pos : 0 < Dynamics.keplerMeanMotion mu a := Dynamics.keplerMeanMotion_pos hmu ha
  have hn_thalf : Dynamics.keplerMeanMotion mu a * thalf = Real.pi := by
    dsimp [thalf]; rw [← mul_div_assoc, Dynamics.keplerMeanMotion_mul_keplerPeriodOfSma hmu ha]
    ring
  have hperi_spd : a * Dynamics.keplerMeanMotion mu a / (1 - e) * Real.sqrt (1 - e ^ 2) =
      Real.sqrt (2 * r₂ / (r₁ + r₂)) * Real.sqrt (mu / r₁) := by
    refine (sq_eq_sq₀ (mul_nonneg (div_nonneg (mul_nonneg ha.le hn_pos.le) (sub_pos.mpr he1).le)
      (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, div_pow, mul_pow, Dynamics.keplerMeanMotion_sq hmu.le ha.le,
      Real.sq_sqrt (by nlinarith), mul_pow,
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hr₂.le) hsum.le),
      Real.sq_sqrt (div_nonneg hmu.le hr₁.le), show 1 - e ^ 2 = (1 - e) * (1 + e) by ring, h1me,
      h1pe]; dsimp [a]; field_simp [hr₁.ne', hsum.ne']
  have hapo_spd : a * Dynamics.keplerMeanMotion mu a / (1 + e) * Real.sqrt (1 - e ^ 2) =
      Real.sqrt (2 * r₁ / (r₁ + r₂)) * Real.sqrt (mu / r₂) := by
    refine (sq_eq_sq₀ (mul_nonneg (div_nonneg (mul_nonneg ha.le hn_pos.le) (by linarith))
      (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, div_pow, mul_pow, Dynamics.keplerMeanMotion_sq hmu.le ha.le,
      Real.sq_sqrt (by nlinarith), mul_pow,
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hr₁.le) hsum.le),
      Real.sq_sqrt (div_nonneg hmu.le hr₂.le), show 1 - e ^ 2 = (1 - e) * (1 + e) by ring, h1me,
      h1pe]; dsimp [a]; field_simp [hr₂.ne', hsum.ne']
  have hshift_pi : Dynamics.perifocalKeplerOrbit mu a e Real.pi p q =
      fun t ↦ Dynamics.perifocalKeplerOrbit mu a e 0 p q (t + thalf) := funext fun t ↦ by
    simp only [Dynamics.perifocalKeplerOrbit_def, ← hn_thalf, mul_add, add_zero]
  have hp0 : Dynamics.perifocalKeplerOrbit mu a e 0 p q 0 = r₁ • p := by
    rw [Dynamics.perifocalKeplerOrbit_def, mul_zero, add_zero,
      Dynamics.keplerEccentricAnomaly_zero_right, Real.cos_zero, Real.sin_zero, mul_zero,
      zero_smul, add_zero, h1me]; congr 1; dsimp [a]; field_simp [hsum.ne']
  have hv0 : deriv (Dynamics.perifocalKeplerOrbit mu a e 0 p q) 0 =
      (Real.sqrt (2 * r₂ / (r₁ + r₂)) * Real.sqrt (mu / r₁)) • q := by
    rw [Dynamics.deriv_perifocalKeplerOrbit he0 he1, mul_zero, add_zero,
      Dynamics.keplerEccentricAnomaly_zero_right, Real.cos_zero, Real.sin_zero, mul_one, neg_zero,
      zero_smul, zero_add, smul_smul, mul_one, hperi_spd]
  have hpt : Dynamics.perifocalKeplerOrbit mu a e 0 p q thalf = (-r₂) • p := by
    rw [Dynamics.perifocalKeplerOrbit_def, hn_thalf, add_zero, Dynamics.keplerEccentricAnomaly_pi,
      Real.cos_pi, Real.sin_pi, mul_zero, zero_smul, add_zero,
      show a * (-1 - e) = -(a * (1 + e)) by ring, h1pe]; congr 1; dsimp [a]; field_simp [hsum.ne']
  have hvt : deriv (Dynamics.perifocalKeplerOrbit mu a e 0 p q) thalf =
      (-(Real.sqrt (2 * r₁ / (r₁ + r₂)) * Real.sqrt (mu / r₂))) • q := by
    rw [Dynamics.deriv_perifocalKeplerOrbit he0 he1, hn_thalf, add_zero,
      Dynamics.keplerEccentricAnomaly_pi, Real.cos_pi, Real.sin_pi, neg_zero, zero_smul, zero_add,
      smul_smul, show 1 - e * -1 = 1 + e by ring,
      show a * Dynamics.keplerMeanMotion mu a / (1 + e) * (Real.sqrt (1 - e ^ 2) * -1) =
        -(a * Dynamics.keplerMeanMotion mu a / (1 + e) * Real.sqrt (1 - e ^ 2)) by ring, hapo_spd]
  have h2half : thalf + thalf = 0 + (1 : ℤ) * Dynamics.keplerPeriodOfSma mu a := by
    dsimp [thalf]; push_cast; ring
  refine ⟨ha, he0, he1, hthalf, hp0, hv0, hpt, hvt,
    by rw [hshift_pi]; dsimp only; rw [zero_add, hpt],
    by rw [hshift_pi, deriv_comp_add_const, zero_add, hvt],
    by rw [hshift_pi]; dsimp only
       rw [h2half, Dynamics.perifocalKeplerOrbit_periodic hmu ha he0 he1, hp0],
    by rw [hshift_pi, deriv_comp_add_const, h2half,
      Dynamics.deriv_perifocalKeplerOrbit_periodic hmu ha he0 he1, hv0]⟩

private lemma isBoundSegment_perifocal {mu r₁ r₂ M₀ : ℝ} (hmu : 0 < mu) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hM₀ : M₀ = 0 ∨ M₀ = Real.pi) {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    let r := Dynamics.perifocalKeplerOrbit mu ((r₁ + r₂) / 2) ((r₂ - r₁) / (r₁ + r₂)) M₀ p q
    Dynamics.IsKeplerSolutionOn mu r Set.univ ∧ Dynamics.visVivaEnergy mu (r 0) (deriv r 0) < 0 ∧
      LinearIndependent ℝ ![r 0, deriv r 0] ∧
      ∀ (k : ℤ) (t : ℝ), r (t + (k : ℝ) * Dynamics.keplerStatePeriod mu (r 0) (deriv r 0)) = r t ∧
        deriv r (t + (k : ℝ) * Dynamics.keplerStatePeriod mu (r 0) (deriv r 0)) = deriv r t := by
  intro r; have hr₂ : 0 < r₂ := hr₁.trans hr₁₂; have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  obtain ⟨ha, he0, he1, _, hp0, hv0, _, _, hppi, hvpi, _, _⟩ :=
    apsidal_perifocal_eval hmu hr₁ hr₁₂ p q
  refine ⟨Dynamics.isKeplerSolutionOn_perifocalKeplerOrbit hp hq hpq hmu ha he0 he1 M₀,
    by rw [Dynamics.visVivaEnergy_perifocalKeplerOrbit hp hq hpq hmu ha he0 he1 M₀ 0]
       exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hmu) (mul_pos two_pos ha), ?_, fun k t ↦ ?_⟩
  · rcases hM₀ with rfl | rfl
    · dsimp [r]; rw [hp0, hv0]; exact linearIndependent_orthog_smul hp hq hpq hr₁.ne'
        (mul_pos (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hr₂) hsum))
          (Real.sqrt_pos.mpr (div_pos hmu hr₁))).ne'
    · dsimp [r]; rw [hppi, hvpi]; exact linearIndependent_orthog_smul hp hq hpq
        (neg_ne_zero.mpr hr₂.ne') (neg_ne_zero.mpr (mul_pos
          (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hr₁) hsum))
          (Real.sqrt_pos.mpr (div_pos hmu hr₂))).ne')
  · dsimp [r]; rw [Dynamics.keplerStatePeriod_perifocalKeplerOrbit hp hq hpq hmu ha he0 he1 M₀ 0]
    exact ⟨Dynamics.perifocalKeplerOrbit_periodic hmu ha he0 he1 M₀ p q t k,
      Dynamics.deriv_perifocalKeplerOrbit_periodic hmu ha he0 he1 M₀ p q t k⟩

/-- Explicit 3D coaxial Hohmann 2-impulse base trajectory chain. -/
noncomputable def hohmannChain3D (mu r₀ r_f : ℝ) : TwoImpulseBaseTrajectory :=
  mkTwoImpulseBase (Dynamics.circularKeplerOrbit mu r₀ basisX3D basisY3D)
    (Dynamics.perifocalKeplerOrbit mu ((r₀ + r_f) / 2) ((r_f - r₀) / (r₀ + r_f)) 0
      basisX3D basisY3D)
    (Dynamics.circularKeplerOrbit mu r_f (-basisX3D) (-basisY3D))
    0 (Dynamics.keplerPeriodOfSma mu ((r₀ + r_f) / 2) / 2) 0

private lemma hohmannChain3D_def (mu r₀ r_f : ℝ) :
    hohmannChain3D mu r₀ r_f =
      mkTwoImpulseBase (Dynamics.circularKeplerOrbit mu r₀ basisX3D basisY3D)
        (Dynamics.perifocalKeplerOrbit mu ((r₀ + r_f) / 2) ((r_f - r₀) / (r₀ + r_f)) 0
          basisX3D basisY3D)
        (Dynamics.circularKeplerOrbit mu r_f (-basisX3D) (-basisY3D))
        0 (Dynamics.keplerPeriodOfSma mu ((r₀ + r_f) / 2) / 2) 0 := by rfl

/-- `hohmannChain3D mu r₀ r_f` is a bound 3D Keplerian base chain for `0 < mu` and `0 < r₀ < r_f`.
-/
theorem isBoundKeplerChain_hohmannChain3D {mu r₀ r_f : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hrf : r₀ < r_f) : IsBoundKeplerChain mu (hohmannChain3D mu r₀ r_f) := by
  obtain ⟨_, _, _, hthalf, hp0, _, hpt, _, _, _, _, _⟩ :=
    apsidal_perifocal_eval hmu hr₀ hrf basisX3D basisY3D
  have hc₀ := isBoundSegment_circular hmu hr₀ norm_basisX3D norm_basisY3D inner_basisX3D_basisY3D
  have hc₁ := isBoundSegment_perifocal hmu hr₀ hrf (Or.inl rfl) norm_basisX3D norm_basisY3D
    inner_basisX3D_basisY3D
  have hc₂ := isBoundSegment_circular hmu (hr₀.trans hrf) (by rw [norm_neg, norm_basisX3D])
    (by rw [norm_neg, norm_basisY3D]) (by simp [inner_basisX3D_basisY3D])
  rw [isBoundKeplerChain_iff]
  refine ⟨hmu, fun s ↦ by fin_cases s <;> simp [hohmannChain3D_def, hthalf],
    fun s ↦ by
      fin_cases s <;> simp only [hohmannChain3D_def, mkTwoImpulseBase_baseArcs]
      exacts [hc₀.1, hc₁.1, hc₂.1],
    fun s ↦ by
      fin_cases s <;> simp only [hohmannChain3D_def, mkTwoImpulseBase_baseArcs]
      exacts [hc₀.2.1, hc₁.2.1, hc₂.2.1],
    fun s ↦ by
      fin_cases s <;> simp only [hohmannChain3D_def, mkTwoImpulseBase_baseArcs]
      exacts [hc₀.2.2.1, hc₁.2.2.1, hc₂.2.2.1],
    fun s k t ↦ by
      fin_cases s <;> simp only [hohmannChain3D_def, segPeriod_def, mkTwoImpulseBase_baseArcs]
      exacts [hc₀.2.2.2 k t, hc₁.2.2.2 k t, hc₂.2.2.2 k t],
    fun i ↦ ?_⟩
  fin_cases i
  · simp only [hohmannChain3D_def, mkTwoImpulseBase_baseArcs, mkTwoImpulseBase_segDurations]
    dsimp; rw [Dynamics.circularKeplerOrbit_zero, hp0]
  · simp only [hohmannChain3D_def, mkTwoImpulseBase_baseArcs, mkTwoImpulseBase_segDurations]
    dsimp; rw [hpt, Dynamics.circularKeplerOrbit_zero, smul_neg, neg_smul]

/-- `hohmannChain3D mu r₀ r_f` has total impulse equal to `Dynamics.hohmannDeltaV mu r₀ r_f`. -/
theorem chainTotalImpulse_hohmannChain3D {mu r₀ r_f : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hrf : r₀ < r_f) :
    (hohmannChain3D mu r₀ r_f).chainTotalImpulse = Dynamics.hohmannDeltaV mu r₀ r_f := by
  have hr_f : 0 < r_f := hr₀.trans hrf
  have hgt1 : 1 < Real.sqrt (2 * r_f / (r₀ + r_f)) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one
      ((one_lt_div (add_pos hr₀ hr_f)).mpr (by linarith))
  have hlt1 : Real.sqrt (2 * r₀ / (r₀ + r_f)) < 1 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg zero_le_two hr₀.le)
      (add_pos hr₀ hr_f).le) ((div_lt_one (add_pos hr₀ hr_f)).mpr (by linarith))
  obtain ⟨_, _, _, _, _, hv0, _, hvt, _, _, _, _⟩ :=
    apsidal_perifocal_eval hmu hr₀ hrf basisX3D basisY3D
  rw [chainTotalImpulse_twoImpulse, Dynamics.hohmannDeltaV_def]
  have hdv0 : (hohmannChain3D mu r₀ r_f).anchorDeltaV 0 =
      ((Real.sqrt (2 * r_f / (r₀ + r_f)) - 1) * Real.sqrt (mu / r₀)) • basisY3D := by
    simp only [anchorDeltaV_def, velOut_def, velIn_def, hohmannChain3D_def,
      mkTwoImpulseBase_baseArcs, mkTwoImpulseBase_segDurations]
    dsimp; rw [hv0, deriv_circularKeplerOrbit_zero hmu.le hr₀, ← sub_smul]; congr 1; ring
  have hdv1 : (hohmannChain3D mu r₀ r_f).anchorDeltaV 1 =
      (-(1 - Real.sqrt (2 * r₀ / (r₀ + r_f))) * Real.sqrt (mu / r_f)) • basisY3D := by
    simp only [anchorDeltaV_def, velOut_def, velIn_def, hohmannChain3D_def,
      mkTwoImpulseBase_baseArcs, mkTwoImpulseBase_segDurations]
    dsimp; rw [hvt, deriv_circularKeplerOrbit_zero hmu.le hr_f, smul_neg, ← neg_smul, ← sub_smul]
    congr 1; ring
  rw [hdv0, hdv1, norm_smul, norm_smul, norm_basisY3D, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), neg_mul,
    abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]

/-- Explicit 3D exterior bi-elliptic 3-impulse base chain with inclination change `inc` at `r_b`. -/
noncomputable def biEllipticInclinedChain3D (mu r₀ r_f r_b inc : ℝ) : ThreeImpulseBaseTrajectory :=
  mkThreeImpulseBase (Dynamics.circularKeplerOrbit mu r₀ basisX3D basisY3D)
    (Dynamics.perifocalKeplerOrbit mu ((r₀ + r_b) / 2) ((r_b - r₀) / (r₀ + r_b)) 0
      basisX3D basisY3D)
    (Dynamics.perifocalKeplerOrbit mu ((r_f + r_b) / 2) ((r_b - r_f) / (r_f + r_b)) Real.pi
      basisX3D (inclinedY3D inc))
    (Dynamics.circularKeplerOrbit mu r_f basisX3D (inclinedY3D inc))
    0 (Dynamics.keplerPeriodOfSma mu ((r₀ + r_b) / 2) / 2)
    (Dynamics.keplerPeriodOfSma mu ((r_f + r_b) / 2) / 2) 0

private lemma biEllipticInclinedChain3D_def (mu r₀ r_f r_b inc : ℝ) :
    biEllipticInclinedChain3D mu r₀ r_f r_b inc =
      mkThreeImpulseBase (Dynamics.circularKeplerOrbit mu r₀ basisX3D basisY3D)
        (Dynamics.perifocalKeplerOrbit mu ((r₀ + r_b) / 2) ((r_b - r₀) / (r₀ + r_b)) 0
          basisX3D basisY3D)
        (Dynamics.perifocalKeplerOrbit mu ((r_f + r_b) / 2) ((r_b - r_f) / (r_f + r_b)) Real.pi
          basisX3D (inclinedY3D inc))
        (Dynamics.circularKeplerOrbit mu r_f basisX3D (inclinedY3D inc))
        0 (Dynamics.keplerPeriodOfSma mu ((r₀ + r_b) / 2) / 2)
        (Dynamics.keplerPeriodOfSma mu ((r_f + r_b) / 2) / 2) 0 := by rfl

/-- Coplanar 3D exterior bi-elliptic 3-impulse base chain (`inc = 0`). -/
noncomputable abbrev biEllipticChain3D (mu r₀ r_f r_b : ℝ) : ThreeImpulseBaseTrajectory :=
  biEllipticInclinedChain3D mu r₀ r_f r_b 0

/-- `biEllipticInclinedChain3D` is a bound 3D Keplerian base chain for `0 < r₀ ≤ r_f < r_b`. -/
theorem isBoundKeplerChain_biEllipticInclinedChain3D {mu r₀ r_f r_b : ℝ} (hmu : 0 < mu)
    (hr₀ : 0 < r₀) (hr₀f : r₀ ≤ r_f) (hrb : r_f < r_b) (inc : ℝ) :
    IsBoundKeplerChain mu (biEllipticInclinedChain3D mu r₀ r_f r_b inc) := by
  have hr_f : 0 < r_f := lt_of_lt_of_le hr₀ hr₀f; have hr₀b : r₀ < r_b := lt_of_le_of_lt hr₀f hrb
  obtain ⟨_, _, _, hth₁, hp₁0, _, hp₁t, _, _, _, _, _⟩ :=
    apsidal_perifocal_eval hmu hr₀ hr₀b basisX3D basisY3D
  obtain ⟨_, _, _, hth₂, _, _, _, _, hp₂0, _, hp₂t, _⟩ :=
    apsidal_perifocal_eval hmu hr_f hrb basisX3D (inclinedY3D inc)
  have hc₀ := isBoundSegment_circular hmu hr₀ norm_basisX3D norm_basisY3D inner_basisX3D_basisY3D
  have hc₁ := isBoundSegment_perifocal hmu hr₀ hr₀b (Or.inl rfl) norm_basisX3D norm_basisY3D
    inner_basisX3D_basisY3D
  have hc₂ := isBoundSegment_perifocal hmu hr_f hrb (Or.inr rfl) norm_basisX3D
    (norm_inclinedY3D inc) (inner_basisX3D_inclinedY3D inc)
  have hc₃ := isBoundSegment_circular hmu hr_f norm_basisX3D (norm_inclinedY3D inc)
    (inner_basisX3D_inclinedY3D inc)
  rw [isBoundKeplerChain_iff]
  refine ⟨hmu,
    fun s ↦ by fin_cases s <;> simp [biEllipticInclinedChain3D_def, hth₁, hth₂],
    fun s ↦ by
      fin_cases s <;> simp only [biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]
      exacts [hc₀.1, hc₁.1, hc₂.1, hc₃.1],
    fun s ↦ by
      fin_cases s <;> simp only [biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]
      exacts [hc₀.2.1, hc₁.2.1, hc₂.2.1, hc₃.2.1],
    fun s ↦ by
      fin_cases s <;> simp only [biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]
      exacts [hc₀.2.2.1, hc₁.2.2.1, hc₂.2.2.1, hc₃.2.2.1],
    fun s k t ↦ by
      fin_cases s <;>
        simp only [biEllipticInclinedChain3D_def, segPeriod_def, mkThreeImpulseBase_baseArcs]
      exacts [hc₀.2.2.2 k t, hc₁.2.2.2 k t, hc₂.2.2.2 k t, hc₃.2.2.2 k t],
    fun i ↦ ?_⟩
  fin_cases i <;>
    simp only [biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
      mkThreeImpulseBase_segDurations]
  exacts [
    by dsimp; rw [Dynamics.circularKeplerOrbit_zero, hp₁0],
    by dsimp; rw [hp₁t, hp₂0],
    by dsimp; rw [hp₂t, Dynamics.circularKeplerOrbit_zero]]

/-- `biEllipticChain3D` is a bound 3D Keplerian base chain for `0 < r₀ < r_f < r_b`. -/
theorem isBoundKeplerChain_biEllipticChain3D {mu r₀ r_f r_b : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hrf : r₀ < r_f) (hrb : r_f < r_b) :
    IsBoundKeplerChain mu (biEllipticChain3D mu r₀ r_f r_b) :=
  isBoundKeplerChain_biEllipticInclinedChain3D hmu hr₀ hrf.le hrb 0

private lemma anchorDeltaV_biEllipticInclined {mu r₀ r_f r_b : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hr₀f : r₀ ≤ r_f) (hrb : r_f < r_b) (inc : ℝ) :
    let c := biEllipticInclinedChain3D mu r₀ r_f r_b inc
    ‖c.anchorDeltaV 0‖ = (Real.sqrt (2 * r_b / (r₀ + r_b)) - 1) * Real.sqrt (mu / r₀) ∧
      c.anchorDeltaV 1 =
        (-(Real.sqrt (2 * r_f / (r_f + r_b)) * Real.sqrt (mu / r_b))) • inclinedY3D inc -
          (-(Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b))) • basisY3D ∧
      ‖c.anchorDeltaV 2‖ = (Real.sqrt (2 * r_b / (r_f + r_b)) - 1) * Real.sqrt (mu / r_f) := by
  intro c; have hr_f : 0 < r_f := lt_of_lt_of_le hr₀ hr₀f
  have hr₀b : r₀ < r_b := lt_of_le_of_lt hr₀f hrb; have hr_b : 0 < r_b := hr_f.trans hrb
  obtain ⟨_, _, _, _, _, hv₁0, _, hv₁t, _, _, _, _⟩ :=
    apsidal_perifocal_eval hmu hr₀ hr₀b basisX3D basisY3D
  obtain ⟨_, _, _, _, _, _, _, _, _, hv₂0, _, hv₂t⟩ :=
    apsidal_perifocal_eval hmu hr_f hrb basisX3D (inclinedY3D inc)
  have hgt0 : 1 < Real.sqrt (2 * r_b / (r₀ + r_b)) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one
      ((one_lt_div (add_pos hr₀ hr_b)).mpr (by linarith))
  have hgt2 : 1 < Real.sqrt (2 * r_b / (r_f + r_b)) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one
      ((one_lt_div (add_pos hr_f hr_b)).mpr (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · simp only [c, anchorDeltaV_def, velOut_def, velIn_def, biEllipticInclinedChain3D_def,
      mkThreeImpulseBase_baseArcs, mkThreeImpulseBase_segDurations]
    dsimp
    rw [hv₁0, deriv_circularKeplerOrbit_zero hmu.le hr₀, ← sub_smul, norm_smul, norm_basisY3D,
      mul_one, Real.norm_eq_abs,
      show Real.sqrt (2 * r_b / (r₀ + r_b)) * Real.sqrt (mu / r₀) - Real.sqrt (mu / r₀) =
        (Real.sqrt (2 * r_b / (r₀ + r_b)) - 1) * Real.sqrt (mu / r₀) by ring,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]
  · simp only [c, anchorDeltaV_def, velOut_def, velIn_def, biEllipticInclinedChain3D_def,
      mkThreeImpulseBase_baseArcs, mkThreeImpulseBase_segDurations]
    dsimp; rw [hv₂0, hv₁t]
  · simp only [c, anchorDeltaV_def, velOut_def, velIn_def, biEllipticInclinedChain3D_def,
      mkThreeImpulseBase_baseArcs, mkThreeImpulseBase_segDurations]
    dsimp
    rw [hv₂t, deriv_circularKeplerOrbit_zero hmu.le hr_f, ← sub_smul, norm_smul,
      norm_inclinedY3D inc, mul_one, Real.norm_eq_abs,
      show Real.sqrt (mu / r_f) - Real.sqrt (2 * r_b / (r_f + r_b)) * Real.sqrt (mu / r_f) =
        -((Real.sqrt (2 * r_b / (r_f + r_b)) - 1) * Real.sqrt (mu / r_f)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]

/-- `biEllipticChain3D mu r₀ r_f r_b` has total impulse equal to
`Dynamics.biEllipticDeltaV mu r₀ r_f r_b` (`0 < r₀ < r_f < r_b`). -/
theorem chainTotalImpulse_biEllipticChain3D {mu r₀ r_f r_b : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hrf : r₀ < r_f) (hrb : r_f < r_b) :
    (biEllipticChain3D mu r₀ r_f r_b).chainTotalImpulse =
      Dynamics.biEllipticDeltaV mu r₀ r_f r_b := by
  have hr_f : 0 < r_f := hr₀.trans hrf; have hr_b : 0 < r_b := hr_f.trans hrb
  have hgt1 : Real.sqrt (2 * r₀ / (r₀ + r_b)) < Real.sqrt (2 * r_f / (r_f + r_b)) := by
    refine Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg zero_le_two hr₀.le) (add_pos hr₀ hr_b).le) ?_
    rw [div_lt_div_iff₀ (add_pos hr₀ hr_b) (add_pos hr_f hr_b)]; nlinarith
  obtain ⟨hdv0, hdv1, hdv2⟩ := anchorDeltaV_biEllipticInclined hmu hr₀ hrf.le hrb 0
  rw [chainTotalImpulse_threeImpulse, Dynamics.biEllipticDeltaV_def, hdv0, hdv1, hdv2,
    inclinedY3D_zero, ← sub_smul, norm_smul, norm_basisY3D, mul_one, Real.norm_eq_abs,
    show -(Real.sqrt (2 * r_f / (r_f + r_b)) * Real.sqrt (mu / r_b)) -
        -(Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) =
      -((Real.sqrt (2 * r_f / (r_f + r_b)) - Real.sqrt (2 * r₀ / (r₀ + r_b))) *
        Real.sqrt (mu / r_b)) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]

/-- **3D Coaxial Subcritical Hohmann Regime**: for $1 < r_f / r_0 < \sigma_1$, Hohmann strictly
beats every exterior bi-elliptic chain (`r_b > r_f`). -/
theorem hohmannChain3D_lt_biEllipticChain3D {mu r₀ r_f r_b : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (h1 : 1 < r_f / r₀) (hlt : r_f / r₀ < Dynamics.hohmannBiParabolicRatio) (hrb : r_f < r_b) :
    (hohmannChain3D mu r₀ r_f).chainTotalImpulse <
      (biEllipticChain3D mu r₀ r_f r_b).chainTotalImpulse := by
  have hrf : r₀ < r_f := (one_lt_div hr₀).mp h1
  rw [chainTotalImpulse_hohmannChain3D hmu hr₀ hrf,
    chainTotalImpulse_biEllipticChain3D hmu hr₀ hrf hrb]
  exact Dynamics.hohmannDeltaV_lt_biEllipticDeltaV hmu hr₀ h1 hlt hrb

/-- **3D Coaxial Equal-$\Delta v$ Separatrix**: for $\sigma_1 < r_f / r_0 < \sigma_2$, some
apoapsis `r_b > r_f` achieves exact equality between `biEllipticChain3D` and `hohmannChain3D`. -/
theorem exists_biEllipticChain3D_eq_hohmannChain3D {mu r₀ r_f : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hgt : Dynamics.hohmannBiParabolicRatio < r_f / r₀)
    (hlt : r_f / r₀ < Dynamics.biEllipticCriticalRatio) :
    ∃ r_b > r_f, (biEllipticChain3D mu r₀ r_f r_b).chainTotalImpulse =
      (hohmannChain3D mu r₀ r_f).chainTotalImpulse := by
  have hrf : r₀ < r_f := (one_lt_div hr₀).mp (Dynamics.one_lt_hohmannBiParabolicRatio.trans hgt)
  obtain ⟨r_b, hrb, heq⟩ := Dynamics.exists_gt_biEllipticDeltaV_eq_hohmannDeltaV hmu hr₀ hgt hlt
  exact ⟨r_b, hrb, by rw [chainTotalImpulse_biEllipticChain3D hmu hr₀ hrf hrb,
    chainTotalImpulse_hohmannChain3D hmu hr₀ hrf, heq]⟩

/-- **3D Coaxial Supercritical Bi-Elliptic Regime**: for $r_f / r_0 > \sigma_2$, every exterior
bi-elliptic chain (`r_b > r_f`) strictly beats `hohmannChain3D`. -/
theorem biEllipticChain3D_lt_hohmannChain3D {mu r₀ r_f r_b : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hgt : Dynamics.biEllipticCriticalRatio < r_f / r₀) (hrb : r_f < r_b) :
    (biEllipticChain3D mu r₀ r_f r_b).chainTotalImpulse <
      (hohmannChain3D mu r₀ r_f).chainTotalImpulse := by
  have hrf : r₀ < r_f := (one_lt_div hr₀).mp (Dynamics.one_lt_biEllipticCriticalRatio.trans hgt)
  rw [chainTotalImpulse_biEllipticChain3D hmu hr₀ hrf hrb,
    chainTotalImpulse_hohmannChain3D hmu hr₀ hrf]
  exact Dynamics.biEllipticDeltaV_lt_hohmannDeltaV hmu hr₀ hgt hrb

/-- For equal-radius inclined circular orbits (`r_f = r₀ < r_b`, `inc ∈ [0, π]`), the total impulse
of `biEllipticInclinedChain3D mu r₀ r₀ r_b inc` scales homogeneously with normalized
`Dynamics.symmetricBiEllipticInclinationDeltaV 1 1 (r_b / r₀) inc`. -/
theorem chainTotalImpulse_biEllipticInclinedChain3D_eq_mul_unit {mu r₀ r_b inc : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrb : r₀ < r_b) (hinc : inc ∈ Set.Icc 0 Real.pi) :
    (biEllipticInclinedChain3D mu r₀ r₀ r_b inc).chainTotalImpulse =
      Dynamics.circularOrbitalSpeed mu r₀ *
        Dynamics.symmetricBiEllipticInclinationDeltaV 1 1 (r_b / r₀) inc := by
  have hr_b : 0 < r_b := hr₀.trans hrb; have hsum : 0 < r₀ + r_b := add_pos hr₀ hr_b
  set γ : ℝ := r_b / r₀
  have h1γ_eq : 1 + γ = (r₀ + r_b) / r₀ := by dsimp [γ]; field_simp [hr₀.ne']
  have h1 : 2 * r_b / (r₀ + r_b) = 2 * γ / (1 + γ) := by
    rw [h1γ_eq]; dsimp [γ]; field_simp [hr₀.ne', hsum.ne']
  have hspd : Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b) =
      Real.sqrt (mu / r₀) * Real.sqrt (2 * 1 ^ 2 / (γ * (1 + γ))) := by
    rw [← Real.sqrt_mul (div_nonneg (mul_nonneg zero_le_two hr₀.le) hsum.le),
      show 2 * r₀ / (r₀ + r_b) * (mu / r_b) = mu / r₀ * (2 * 1 ^ 2 / (γ * (1 + γ))) by
        rw [h1γ_eq]; dsimp [γ]; field_simp [hr₀.ne', hr_b.ne', hsum.ne'],
      Real.sqrt_mul (div_nonneg hmu.le hr₀.le)]
  obtain ⟨hdv0, hdv1, hdv2⟩ := anchorDeltaV_biEllipticInclined hmu hr₀ le_rfl hrb inc
  rw [chainTotalImpulse_threeImpulse, Dynamics.symmetricBiEllipticInclinationDeltaV_def,
    Dynamics.circularOrbitalSpeed_one_one, Dynamics.circularOrbitalSpeed_def, ← h1, hdv0, hdv1,
    hdv2, show (-(Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b))) • inclinedY3D inc -
        (-(Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b))) • basisY3D =
      (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) • (basisY3D - inclinedY3D inc) by
        module,
    norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    norm_basisY3D_sub_inclinedY3D hinc, hspd]
  ring

/-- Direct 3D single-impulse nodal plane-change trajectory between equal-radius circular orbits. -/
noncomputable def nodalPlaneChangeTrajectory3D (mu r₀ inc : ℝ) : ImpulsiveKeplerTrajectory 1 where
  times := ![0, 0, 0]
  arcs := ![Dynamics.circularKeplerOrbit mu r₀ basisX3D basisY3D,
    Dynamics.circularKeplerOrbit mu r₀ basisX3D (inclinedY3D inc)]

private lemma nodalPlaneChangeTrajectory3D_def (mu r₀ inc : ℝ) :
    nodalPlaneChangeTrajectory3D mu r₀ inc =
      { times := ![0, 0, 0]
        arcs := ![Dynamics.circularKeplerOrbit mu r₀ basisX3D basisY3D,
          Dynamics.circularKeplerOrbit mu r₀ basisX3D (inclinedY3D inc)] } := by rfl

/-- `nodalPlaneChangeTrajectory3D` is a valid 3D impulsive Kepler trajectory for `0 < mu, r₀`. -/
theorem isImpulsiveKeplerTrajectory_nodalPlaneChangeTrajectory3D {mu r₀ : ℝ} (hmu : 0 < mu)
    (hr₀ : 0 < r₀) (inc : ℝ) :
    IsImpulsiveKeplerTrajectory mu (nodalPlaneChangeTrajectory3D mu r₀ inc) := by
  rw [isImpulsiveKeplerTrajectory_iff]
  refine ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [nodalPlaneChangeTrajectory3D_def],
    fun j ↦ ?_, fun i ↦ by fin_cases i; simp [nodalPlaneChangeTrajectory3D_def]⟩
  fin_cases j <;> simp only [nodalPlaneChangeTrajectory3D_def]
  exacts [(Dynamics.isKeplerSolutionOn_circularKeplerOrbit norm_basisX3D norm_basisY3D
      inner_basisX3D_basisY3D hr₀ hmu).mono fun _ _ ↦ Set.mem_univ _,
    (Dynamics.isKeplerSolutionOn_circularKeplerOrbit norm_basisX3D (norm_inclinedY3D inc)
      (inner_basisX3D_inclinedY3D inc) hr₀ hmu).mono fun _ _ ↦ Set.mem_univ _]

/-- Total impulse of `nodalPlaneChangeTrajectory3D` equals `Dynamics.inclinationDeltaV`. -/
theorem totalImpulse_nodalPlaneChangeTrajectory3D {mu r₀ inc : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hinc : inc ∈ Set.Icc 0 Real.pi) :
    (nodalPlaneChangeTrajectory3D mu r₀ inc).totalImpulse =
      Dynamics.inclinationDeltaV (Dynamics.circularOrbitalSpeed mu r₀) inc := by
  rw [totalImpulse_def, Fin.sum_univ_one, impulseVector_def, Dynamics.inclinationDeltaV_def,
    Dynamics.circularOrbitalSpeed_def]; simp only [nodalPlaneChangeTrajectory3D_def]; dsimp
  rw [deriv_circularKeplerOrbit_zero hmu.le hr₀, deriv_circularKeplerOrbit_zero hmu.le hr₀,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_sub_rev,
    norm_basisY3D_sub_inclinedY3D hinc]; ring

/-- **3D Equal-Radius Inclined Bi-Elliptic Advantage**: when $\sin(i / 2) > \sqrt{2} - 1$, for all
sufficiently large apoapsis `r_b > R`, `biEllipticInclinedChain3D` strictly beats
`nodalPlaneChangeTrajectory3D`. -/
theorem exists_biEllipticInclinedChain3D_lt_nodalPlaneChange {mu r₀ inc : ℝ} (hmu : 0 < mu)
    (hr₀ : 0 < r₀) (hinc : inc ∈ Set.Ioc 0 Real.pi)
    (hsin : Real.sqrt 2 - 1 < Real.sin (inc / 2)) :
    ∃ R > r₀, ∀ r_b > R,
      IsBoundKeplerChain mu (biEllipticInclinedChain3D mu r₀ r₀ r_b inc) ∧
        (biEllipticInclinedChain3D mu r₀ r₀ r_b inc).chainTotalImpulse <
          (nodalPlaneChangeTrajectory3D mu r₀ inc).totalImpulse := by
  obtain ⟨Γ, hΓ, hlt⟩ :=
    Dynamics.exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt zero_lt_one zero_lt_one
      hinc hsin
  refine ⟨Γ * r₀, by nlinarith, fun r_b hrb ↦ ?_⟩
  have hrb_gt : r₀ < r_b := by nlinarith
  refine ⟨isBoundKeplerChain_biEllipticInclinedChain3D hmu hr₀ le_rfl hrb_gt inc, ?_⟩
  rw [chainTotalImpulse_biEllipticInclinedChain3D_eq_mul_unit hmu hr₀ hrb_gt ⟨hinc.1.le, hinc.2⟩,
    totalImpulse_nodalPlaneChangeTrajectory3D hmu hr₀ ⟨hinc.1.le, hinc.2⟩,
    show Dynamics.inclinationDeltaV (Dynamics.circularOrbitalSpeed mu r₀) inc =
      Dynamics.circularOrbitalSpeed mu r₀ *
        Dynamics.inclinationDeltaV (Dynamics.circularOrbitalSpeed 1 1) inc by
      rw [Dynamics.inclinationDeltaV_def, Dynamics.inclinationDeltaV_def,
        Dynamics.circularOrbitalSpeed_one_one]; ring]
  exact mul_lt_mul_of_pos_left (hlt (r_b / r₀) ((lt_div_iff₀ hr₀).mpr hrb))
    (Dynamics.circularOrbitalSpeed_pos hmu hr₀)

/-- Concrete specialization at inclination `π / 3` ($60^\circ$, where $\sin(\pi / 6) = 1 / 2 >
\sqrt{2} - 1$). -/
theorem exists_biEllipticInclinedChain3D_lt_nodalPlaneChange_pi_div_three {mu r₀ : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) :
    ∃ R > r₀, ∀ r_b > R,
      IsBoundKeplerChain mu (biEllipticInclinedChain3D mu r₀ r₀ r_b (Real.pi / 3)) ∧
        (biEllipticInclinedChain3D mu r₀ r₀ r_b (Real.pi / 3)).chainTotalImpulse <
          (nodalPlaneChangeTrajectory3D mu r₀ (Real.pi / 3)).totalImpulse := by
  refine exists_biEllipticInclinedChain3D_lt_nodalPlaneChange hmu hr₀
    ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩ ?_
  rw [show (Real.pi / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hsq : Real.sqrt 2 < 3 / 2 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  linarith

private lemma keplerPeriodOfSma_lt_of_lt {mu a₁ a₂ : ℝ} (hmu : 0 < mu) (ha₁ : 0 ≤ a₁)
    (hlt : a₁ < a₂) : Dynamics.keplerPeriodOfSma mu a₁ < Dynamics.keplerPeriodOfSma mu a₂ := by
  rw [Dynamics.keplerPeriodOfSma_def, Dynamics.keplerPeriodOfSma_def]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_nonneg (pow_nonneg ha₁ 3) hmu.le)
    ((div_lt_div_iff_of_pos_right hmu).mpr (pow_lt_pow_left₀ hlt ha₁ (by decide))))
    (mul_pos two_pos Real.pi_pos)

private lemma keplerStatePeriod_circular_zero {mu R : ℝ} (hmu : 0 < mu) (hR : 0 < R)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    Dynamics.keplerStatePeriod mu (Dynamics.circularKeplerOrbit mu R p q 0)
      (deriv (Dynamics.circularKeplerOrbit mu R p q) 0) = Dynamics.keplerPeriodOfSma mu R := by
  have heq : Dynamics.circularKeplerOrbit mu R p q = Dynamics.perifocalKeplerOrbit mu R 0 0 p q :=
    funext fun t ↦ (Dynamics.perifocalKeplerOrbit_zero_ecc_zero_phase mu R p q t).symm
  rw [heq]; exact Dynamics.keplerStatePeriod_perifocalKeplerOrbit hp hq hpq hmu hR le_rfl
    zero_lt_one 0 0

/-- Explicit segment orbital periods of `hohmannChain3D mu r₀ r_f` (`0 < mu`, `0 < r₀ < r_f`). -/
theorem segPeriod_hohmannChain3D {mu r₀ r_f : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrf : r₀ < r_f) :
    (hohmannChain3D mu r₀ r_f).segPeriod mu 0 = Dynamics.keplerPeriodOfSma mu r₀ ∧
      (hohmannChain3D mu r₀ r_f).segPeriod mu 1 = Dynamics.keplerPeriodOfSma mu ((r₀ + r_f) / 2) ∧
      (hohmannChain3D mu r₀ r_f).segPeriod mu 2 = Dynamics.keplerPeriodOfSma mu r_f := by
  have hr_f : 0 < r_f := hr₀.trans hrf
  obtain ⟨ha, he0, he1, _, _, _, _, _, _, _, _, _⟩ :=
    apsidal_perifocal_eval hmu hr₀ hrf basisX3D basisY3D
  refine ⟨?_, ?_, ?_⟩
  · simp only [segPeriod_def, hohmannChain3D_def, mkTwoImpulseBase_baseArcs]; dsimp
    exact keplerStatePeriod_circular_zero hmu hr₀ norm_basisX3D norm_basisY3D
      inner_basisX3D_basisY3D
  · simp only [segPeriod_def, hohmannChain3D_def, mkTwoImpulseBase_baseArcs]; dsimp
    exact Dynamics.keplerStatePeriod_perifocalKeplerOrbit norm_basisX3D norm_basisY3D
      inner_basisX3D_basisY3D hmu ha he0 he1 0 0
  · simp only [segPeriod_def, hohmannChain3D_def, mkTwoImpulseBase_baseArcs]; dsimp
    exact keplerStatePeriod_circular_zero hmu hr_f (by rw [norm_neg, norm_basisX3D])
      (by rw [norm_neg, norm_basisY3D]) (by simp [inner_basisX3D_basisY3D])

/-- Strict prograde period ordering $T_0 < T_{\mathrm{pf}} < T_f$ across both anchors of
`hohmannChain3D mu r₀ r_f` (`0 < mu`, `0 < r₀ < r_f`). -/
theorem anchorPeriod_lt_hohmannChain3D {mu r₀ r_f : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hrf : r₀ < r_f) :
    (hohmannChain3D mu r₀ r_f).anchorPeriodZero mu 0 <
        (hohmannChain3D mu r₀ r_f).anchorPeriodOne mu 0 ∧
      (hohmannChain3D mu r₀ r_f).anchorPeriodZero mu 1 <
        (hohmannChain3D mu r₀ r_f).anchorPeriodOne mu 1 := by
  have hb := isBoundKeplerChain_hohmannChain3D hmu hr₀ hrf
  obtain ⟨hp0, hp1, hp2⟩ := segPeriod_hohmannChain3D hmu hr₀ hrf
  refine ⟨?_, ?_⟩
  · rw [hb.anchorPeriodZero_eq_segPeriod 0, hb.anchorPeriodOne_eq_segPeriod 0]
    change (hohmannChain3D mu r₀ r_f).segPeriod mu 0 < (hohmannChain3D mu r₀ r_f).segPeriod mu 1
    rw [hp0, hp1]; exact keplerPeriodOfSma_lt_of_lt hmu hr₀.le (by linarith)
  · rw [hb.anchorPeriodZero_eq_segPeriod 1, hb.anchorPeriodOne_eq_segPeriod 1]
    change (hohmannChain3D mu r₀ r_f).segPeriod mu 1 < (hohmannChain3D mu r₀ r_f).segPeriod mu 2
    rw [hp1, hp2]; exact keplerPeriodOfSma_lt_of_lt hmu (by linarith) (by linarith)

/-- Explicit segment orbital periods of `biEllipticInclinedChain3D mu r₀ r_f r_b inc` (`0 < mu`,
`0 < r₀ ≤ r_f < r_b`). -/
theorem segPeriod_biEllipticInclinedChain3D {mu r₀ r_f r_b : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hr₀f : r₀ ≤ r_f) (hrb : r_f < r_b) (inc : ℝ) :
    (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 0 =
        Dynamics.keplerPeriodOfSma mu r₀ ∧
      (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 1 =
        Dynamics.keplerPeriodOfSma mu ((r₀ + r_b) / 2) ∧
      (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 2 =
        Dynamics.keplerPeriodOfSma mu ((r_f + r_b) / 2) ∧
      (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 3 =
        Dynamics.keplerPeriodOfSma mu r_f := by
  have hr_f : 0 < r_f := lt_of_lt_of_le hr₀ hr₀f; have hr₀b : r₀ < r_b := lt_of_le_of_lt hr₀f hrb
  obtain ⟨ha₁, he₁0, he₁1, _, _, _, _, _, _, _, _, _⟩ :=
    apsidal_perifocal_eval hmu hr₀ hr₀b basisX3D basisY3D
  obtain ⟨ha₂, he₂0, he₂1, _, _, _, _, _, _, _, _, _⟩ :=
    apsidal_perifocal_eval hmu hr_f hrb basisX3D (inclinedY3D inc)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [segPeriod_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]; dsimp
    exact keplerStatePeriod_circular_zero hmu hr₀ norm_basisX3D norm_basisY3D
      inner_basisX3D_basisY3D
  · simp only [segPeriod_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]; dsimp
    exact Dynamics.keplerStatePeriod_perifocalKeplerOrbit norm_basisX3D norm_basisY3D
      inner_basisX3D_basisY3D hmu ha₁ he₁0 he₁1 0 0
  · simp only [segPeriod_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]; dsimp
    exact Dynamics.keplerStatePeriod_perifocalKeplerOrbit norm_basisX3D (norm_inclinedY3D inc)
      (inner_basisX3D_inclinedY3D inc) hmu ha₂ he₂0 he₂1 Real.pi 0
  · simp only [segPeriod_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]; dsimp
    exact keplerStatePeriod_circular_zero hmu hr_f norm_basisX3D (norm_inclinedY3D inc)
      (inner_basisX3D_inclinedY3D inc)

/-- Strict anchor-period inequalities across all three anchors of
`biEllipticInclinedChain3D mu r₀ r_f r_b inc` (`0 < mu`, `0 < r₀ < r_f < r_b`). -/
theorem anchorPeriod_lt_biEllipticInclinedChain3D {mu r₀ r_f r_b : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hrf : r₀ < r_f) (hrb : r_f < r_b) (inc : ℝ) :
    (biEllipticInclinedChain3D mu r₀ r_f r_b inc).anchorPeriodZero mu 0 <
        (biEllipticInclinedChain3D mu r₀ r_f r_b inc).anchorPeriodOne mu 0 ∧
      (biEllipticInclinedChain3D mu r₀ r_f r_b inc).anchorPeriodZero mu 1 <
        (biEllipticInclinedChain3D mu r₀ r_f r_b inc).anchorPeriodOne mu 1 ∧
      (biEllipticInclinedChain3D mu r₀ r_f r_b inc).anchorPeriodOne mu 2 <
        (biEllipticInclinedChain3D mu r₀ r_f r_b inc).anchorPeriodZero mu 2 := by
  have hb := isBoundKeplerChain_biEllipticInclinedChain3D hmu hr₀ hrf.le hrb inc
  obtain ⟨hp0, hp1, hp2, hp3⟩ := segPeriod_biEllipticInclinedChain3D hmu hr₀ hrf.le hrb inc
  refine ⟨?_, ?_, ?_⟩
  · rw [hb.anchorPeriodZero_eq_segPeriod 0, hb.anchorPeriodOne_eq_segPeriod 0]
    change (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 0 <
      (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 1
    rw [hp0, hp1]; exact keplerPeriodOfSma_lt_of_lt hmu hr₀.le (by linarith)
  · rw [hb.anchorPeriodZero_eq_segPeriod 1, hb.anchorPeriodOne_eq_segPeriod 1]
    change (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 1 <
      (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 2
    rw [hp1, hp2]; exact keplerPeriodOfSma_lt_of_lt hmu (by linarith) (by linarith)
  · rw [hb.anchorPeriodOne_eq_segPeriod 2, hb.anchorPeriodZero_eq_segPeriod 2]
    change (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 3 <
      (biEllipticInclinedChain3D mu r₀ r_f r_b inc).segPeriod mu 2
    rw [hp3, hp2]; exact keplerPeriodOfSma_lt_of_lt hmu (hr₀.trans hrf).le (by linarith)

/-- Prograde and retrograde impulse-direction conditions at the three anchors of
`biEllipticInclinedChain3D`. -/
theorem anchorSigns_biEllipticInclinedChain3D {mu r₀ r_f r_b inc : ℝ} (hmu : 0 < mu)
    (hr₀ : 0 < r₀) (hrf : r₀ < r_f) (hrb : r_f < r_b)
    (hprog₁ : Real.sqrt (2 * r₀ / (r₀ + r_b)) ≤ Real.sqrt (2 * r_f / (r_f + r_b)) * Real.cos inc) :
    let c := biEllipticInclinedChain3D mu r₀ r_f r_b inc
    (c.anchorDeltaV 0 ≠ 0 ∧ 0 ≤ ⟪c.velIn 0, c.anchorDeltaV 0⟫_ℝ) ∧
      (c.anchorDeltaV 1 ≠ 0 ∧ 0 ≤ ⟪c.velIn 1, c.anchorDeltaV 1⟫_ℝ) ∧
      (c.anchorDeltaV 2 ≠ 0 ∧ ⟪c.velOut 2, c.anchorDeltaV 2⟫_ℝ ≤ 0) := by
  intro c; have hr_f : 0 < r_f := hr₀.trans hrf
  have hr₀b : r₀ < r_b := hrf.trans hrb; have hr_b : 0 < r_b := hr_f.trans hrb
  obtain ⟨_, _, _, _, _, hv₁0, _, hv₁t, _, _, _, _⟩ :=
    apsidal_perifocal_eval hmu hr₀ hr₀b basisX3D basisY3D
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv₂t⟩ :=
    apsidal_perifocal_eval hmu hr_f hrb basisX3D (inclinedY3D inc)
  obtain ⟨hdv0, hdv1, hdv2⟩ := anchorDeltaV_biEllipticInclined hmu hr₀ hrf.le hrb inc
  have hgt0 : 1 < Real.sqrt (2 * r_b / (r₀ + r_b)) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one
      ((one_lt_div (add_pos hr₀ hr_b)).mpr (by linarith))
  have hgt2 : 1 < Real.sqrt (2 * r_b / (r_f + r_b)) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one
      ((one_lt_div (add_pos hr_f hr_b)).mpr (by linarith))
  have hiy : ⟪basisY3D, inclinedY3D inc⟫_ℝ = Real.cos inc := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp [basisY3D, inclinedY3D]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine norm_pos_iff.mp ?_
    rw [hdv0]; exact mul_pos (by linarith) (Real.sqrt_pos.mpr (div_pos hmu hr₀))
  · have hvin0 : c.velIn 0 = Real.sqrt (mu / r₀) • basisY3D := by
      simp only [c, velIn_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
        mkThreeImpulseBase_segDurations]
      exact deriv_circularKeplerOrbit_zero hmu.le hr₀ basisX3D basisY3D
    have hvout0 : c.velOut 0 =
        (Real.sqrt (2 * r_b / (r₀ + r_b)) * Real.sqrt (mu / r₀)) • basisY3D := by
      simp only [c, velOut_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]
      exact hv₁0
    rw [anchorDeltaV_def, hvin0, hvout0, ← sub_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_basisY3D, one_pow, mul_one]
    exact mul_nonneg (Real.sqrt_nonneg _) (by nlinarith [Real.sqrt_nonneg (mu / r₀)])
  · intro hzero
    have hlt1 : Real.sqrt (2 * r₀ / (r₀ + r_b)) < Real.sqrt (2 * r_f / (r_f + r_b)) := by
      refine Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg zero_le_two hr₀.le)
        (add_pos hr₀ hr_b).le) ?_
      rw [div_lt_div_iff₀ (add_pos hr₀ hr_b) (add_pos hr_f hr_b)]; nlinarith
    have hnorm_eq : ‖(-(Real.sqrt (2 * r_f / (r_f + r_b)) * Real.sqrt (mu / r_b))) •
        inclinedY3D inc‖ =
        ‖(-(Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b))) • basisY3D‖ :=
      congrArg norm (sub_eq_zero.mp (hdv1.symm.trans hzero))
    rw [norm_smul, norm_smul, norm_inclinedY3D, norm_basisY3D, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_neg,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hnorm_eq
    linarith [mul_lt_mul_of_pos_right hlt1 (Real.sqrt_pos.mpr (div_pos hmu hr_b))]
  · have hvin1 : c.velIn 1 =
        (-(Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b))) • basisY3D := by
      simp only [c, velIn_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
        mkThreeImpulseBase_segDurations]; exact hv₁t
    rw [hvin1, hdv1, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, hiy, real_inner_self_eq_norm_sq, norm_basisY3D,
      one_pow, mul_one]
    have hmul := mul_le_mul_of_nonneg_right hprog₁
      (mul_nonneg (Real.sqrt_nonneg (2 * r₀ / (r₀ + r_b))) (sq_nonneg (Real.sqrt (mu / r_b))))
    nlinarith
  · refine norm_pos_iff.mp ?_
    rw [hdv2]; exact mul_pos (by linarith) (Real.sqrt_pos.mpr (div_pos hmu hr_f))
  · have hvin2 : c.velIn 2 =
        (Real.sqrt (2 * r_b / (r_f + r_b)) * Real.sqrt (mu / r_f)) • inclinedY3D inc := by
      simp only [c, velIn_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
        mkThreeImpulseBase_segDurations]; exact hv₂t
    have hvout2 : c.velOut 2 = Real.sqrt (mu / r_f) • inclinedY3D inc := by
      simp only [c, velOut_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]
      exact deriv_circularKeplerOrbit_zero hmu.le hr_f basisX3D (inclinedY3D inc)
    rw [anchorDeltaV_def, hvin2, hvout2, ← sub_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_inclinedY3D, one_pow, mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (by nlinarith [Real.sqrt_nonneg (mu / r_f)])

/-- Non-opposing anchor angular momenta, zero terminal coast durations, and 3D non-coplanar
orbital planes (`sin inc ≠ 0`) for `biEllipticInclinedChain3D`. -/
theorem orbitalPlanes_biEllipticInclinedChain3D {mu r₀ r_f r_b inc : ℝ} (hmu : 0 < mu)
    (hr₀ : 0 < r₀) (hr₀f : r₀ ≤ r_f) (hrb : r_f < r_b) (hcos : 0 ≤ Real.cos inc) :
    let c := biEllipticInclinedChain3D mu r₀ r_f r_b inc
    (∀ i : Fin 3, 0 ≤ ⟪Dynamics.keplerAngularMomentum3D (c.anchorPos i) (c.velIn i),
        Dynamics.keplerAngularMomentum3D (c.anchorPos i) (c.velOut i)⟫_ℝ) ∧
      c.segDurations 0 = 0 ∧ c.segDurations 3 = 0 ∧
      (Real.sin inc ≠ 0 →
        LinearIndependent ℝ ![Dynamics.keplerAngularMomentum3D (c.baseArcs 0 0)
            (deriv (c.baseArcs 0) 0),
          Dynamics.keplerAngularMomentum3D (c.baseArcs 3 0) (deriv (c.baseArcs 3) 0)]) := by
  intro c; have hr_f : 0 < r_f := lt_of_lt_of_le hr₀ hr₀f
  have hr₀b : r₀ < r_b := lt_of_le_of_lt hr₀f hrb; have hr_b : 0 < r_b := hr_f.trans hrb
  obtain ⟨_, _, _, _, _, hv₁0, hp₁t, hv₁t, _, _, _, _⟩ :=
    apsidal_perifocal_eval hmu hr₀ hr₀b basisX3D basisY3D
  obtain ⟨_, _, _, _, _, _, _, _, _, hv₂0, hp₂t, hv₂t⟩ :=
    apsidal_perifocal_eval hmu hr_f hrb basisX3D (inclinedY3D inc)
  have hh_y : Dynamics.keplerAngularMomentum3D basisX3D basisY3D = WithLp.toLp 2 ![0, 0, 1] := by
    apply WithLp.ofLp_injective 2; ext k; fin_cases k <;>
      simp [Dynamics.keplerAngularMomentum3D_def, crossProduct, basisX3D, basisY3D]
  have hh_inc : Dynamics.keplerAngularMomentum3D basisX3D (inclinedY3D inc) =
      WithLp.toLp 2 ![0, -Real.sin inc, Real.cos inc] := by
    apply WithLp.ofLp_injective 2; ext k; fin_cases k <;>
      simp [Dynamics.keplerAngularMomentum3D_def, crossProduct, basisX3D, inclinedY3D]
  refine ⟨fun i ↦ ?_, by simp [c, biEllipticInclinedChain3D_def],
    by simp [c, biEllipticInclinedChain3D_def], fun hsin ↦ ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hp : c.anchorPos 0 = r₀ • basisX3D := by
        simp only [c, anchorPos_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
          mkThreeImpulseBase_segDurations]
        exact Dynamics.circularKeplerOrbit_zero mu r₀ basisX3D basisY3D
      have hvi : c.velIn 0 = Real.sqrt (mu / r₀) • basisY3D := by
        simp only [c, velIn_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
          mkThreeImpulseBase_segDurations]
        exact deriv_circularKeplerOrbit_zero hmu.le hr₀ basisX3D basisY3D
      have hvo : c.velOut 0 =
          (Real.sqrt (2 * r_b / (r₀ + r_b)) * Real.sqrt (mu / r₀)) • basisY3D := by
        simp only [c, velOut_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]
        exact hv₁0
      rw [hp, hvi, hvo, Dynamics.keplerAngularMomentum3D_smul_left,
        Dynamics.keplerAngularMomentum3D_smul_left, Dynamics.keplerAngularMomentum3D_smul_right,
        Dynamics.keplerAngularMomentum3D_smul_right, smul_smul, smul_smul, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_nonneg (mul_nonneg hr₀.le (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg hr₀.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (sq_nonneg _))
    · have hp : c.anchorPos 1 = (-r_b) • basisX3D := by
        simp only [c, anchorPos_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
          mkThreeImpulseBase_segDurations]; exact hp₁t
      have hvi : c.velIn 1 =
          (-(Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b))) • basisY3D := by
        simp only [c, velIn_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
          mkThreeImpulseBase_segDurations]; exact hv₁t
      have hvo : c.velOut 1 =
          (-(Real.sqrt (2 * r_f / (r_f + r_b)) * Real.sqrt (mu / r_b))) • inclinedY3D inc := by
        simp only [c, velOut_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]
        exact hv₂0
      rw [hp, hvi, hvo, Dynamics.keplerAngularMomentum3D_smul_left,
        Dynamics.keplerAngularMomentum3D_smul_left, Dynamics.keplerAngularMomentum3D_smul_right,
        Dynamics.keplerAngularMomentum3D_smul_right, hh_y, hh_inc, smul_smul, smul_smul,
        real_inner_smul_left, real_inner_smul_right]
      have hih : ⟪(WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3)),
          WithLp.toLp 2 ![0, -Real.sin inc, Real.cos inc]⟫_ℝ = Real.cos inc := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
        simp
      rw [hih, neg_mul_neg, neg_mul_neg]
      exact mul_nonneg (mul_nonneg hr_b.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (mul_nonneg (mul_nonneg hr_b.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          hcos)
    · have hp : c.anchorPos 2 = r_f • basisX3D := by
        simp only [c, anchorPos_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
          mkThreeImpulseBase_segDurations]; exact hp₂t
      have hvi : c.velIn 2 =
          (Real.sqrt (2 * r_b / (r_f + r_b)) * Real.sqrt (mu / r_f)) • inclinedY3D inc := by
        simp only [c, velIn_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs,
          mkThreeImpulseBase_segDurations]; exact hv₂t
      have hvo : c.velOut 2 = Real.sqrt (mu / r_f) • inclinedY3D inc := by
        simp only [c, velOut_def, biEllipticInclinedChain3D_def, mkThreeImpulseBase_baseArcs]
        exact deriv_circularKeplerOrbit_zero hmu.le hr_f basisX3D (inclinedY3D inc)
      rw [hp, hvi, hvo, Dynamics.keplerAngularMomentum3D_smul_left,
        Dynamics.keplerAngularMomentum3D_smul_left, Dynamics.keplerAngularMomentum3D_smul_right,
        Dynamics.keplerAngularMomentum3D_smul_right, smul_smul, smul_smul, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_nonneg (mul_nonneg hr_f.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (mul_nonneg (mul_nonneg hr_f.le (Real.sqrt_nonneg _)) (sq_nonneg _))
  · have ha0 : c.baseArcs 0 = Dynamics.circularKeplerOrbit mu r₀ basisX3D basisY3D := by
      simp [c, biEllipticInclinedChain3D_def]
    have ha3 : c.baseArcs 3 = Dynamics.circularKeplerOrbit mu r_f basisX3D (inclinedY3D inc) := by
      simp [c, biEllipticInclinedChain3D_def]
    rw [ha0, ha3, Dynamics.circularKeplerOrbit_zero, deriv_circularKeplerOrbit_zero hmu.le hr₀,
      Dynamics.circularKeplerOrbit_zero, deriv_circularKeplerOrbit_zero hmu.le hr_f,
      Dynamics.keplerAngularMomentum3D_smul_left, Dynamics.keplerAngularMomentum3D_smul_right,
      Dynamics.keplerAngularMomentum3D_smul_left, Dynamics.keplerAngularMomentum3D_smul_right,
      hh_y, hh_inc, smul_smul, smul_smul, LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hab
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hab
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h2
    have hc2_ne : r_f * Real.sqrt (mu / r_f) ≠ 0 :=
      mul_ne_zero hr_f.ne' (Real.sqrt_pos.mpr (div_pos hmu hr_f)).ne'
    have hc1_ne : r₀ * Real.sqrt (mu / r₀) ≠ 0 :=
      mul_ne_zero hr₀.ne' (Real.sqrt_pos.mpr (div_pos hmu hr₀)).ne'
    have hb0 : b = 0 := by
      have hmul0 : b * (r_f * Real.sqrt (mu / r_f) * -Real.sin inc) = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_right (mul_ne_zero hc2_ne (neg_ne_zero.mpr hsin))
    subst hb0
    have ha_eq : a * (r₀ * Real.sqrt (mu / r₀)) = 0 := by
      simpa [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] using h2
    exact ⟨(mul_eq_zero.mp ha_eq).resolve_right hc1_ne, rfl⟩

/-- Exact unnormalized radius equality for `biEllipticInclinedChain3D`: its total impulse equals
`Dynamics.symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc`. -/
theorem chainTotalImpulse_biEllipticInclinedChain3D_eq_radius {mu r₀ r_b inc : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrb : r₀ < r_b) (hinc : inc ∈ Set.Icc 0 Real.pi) :
    (biEllipticInclinedChain3D mu r₀ r₀ r_b inc).chainTotalImpulse =
      Dynamics.symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc := by
  have hr_b : 0 < r_b := hr₀.trans hrb
  have hsum : 0 < r₀ + r_b := add_pos hr₀ hr_b
  have hspd : Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b) =
      Real.sqrt (2 * r₀ ^ 2 / (r_b * (r₀ + r_b))) * Real.sqrt (mu / r₀) := by
    rw [← Real.sqrt_mul (div_nonneg (mul_nonneg zero_le_two hr₀.le) hsum.le),
      ← Real.sqrt_mul (div_nonneg (mul_nonneg zero_le_two (sq_nonneg r₀)) (mul_pos hr_b hsum).le)]
    congr 1; field_simp [hr₀.ne', hr_b.ne', hsum.ne']
  obtain ⟨hdv0, hdv1, hdv2⟩ := anchorDeltaV_biEllipticInclined hmu hr₀ le_rfl hrb inc
  rw [chainTotalImpulse_threeImpulse, Dynamics.symmetricBiEllipticInclinationDeltaV_def,
    Dynamics.circularOrbitalSpeed_def, hdv0, hdv1, hdv2,
    show (-(Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b))) • inclinedY3D inc -
        (-(Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b))) • basisY3D =
      (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) • (basisY3D - inclinedY3D inc) by
        module,
    norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    norm_basisY3D_sub_inclinedY3D hinc, hspd]
  ring

/-! ### Marec's 3D coaxial nodal split-inclination and Point-E ($i = 60^\circ$) regimes -/

/-- Two-impulse nodal coaxial circular transfer cost with split `(θ₁, inc - θ₁)`. -/
public noncomputable abbrev nodalTwoImpulseSplitDeltaV : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  Dynamics.nodalTwoImpulseSplitDeltaV
/-- Optimal two-impulse nodal coaxial circular transfer cost over splits `θ₁ ∈ [0, inc]`. -/
public noncomputable abbrev nodalTwoImpulseOptDeltaV : ℝ → ℝ → ℝ → ℝ → ℝ :=
  Dynamics.nodalTwoImpulseOptDeltaV
/-- Three-impulse nodal bi-elliptic coaxial cost at apoapsis `r_b` with splits `(θ₁, θ₂, θ₃)`. -/
public noncomputable abbrev nodalThreeImpulseSplitDeltaV : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  Dynamics.nodalThreeImpulseSplitDeltaV
/-- Recall of `Dynamics.nodalTwoImpulseOptDeltaV_zero_inc`: Hohmann reduction at `inc = 0`. -/
theorem nodalTwoImpulseOptDeltaV_zero_inc (mu : ℝ) {r₀ r_f : ℝ} (hr₀ : 0 < r₀)
    (hrf : r₀ ≤ r_f) :
    nodalTwoImpulseOptDeltaV mu r₀ r_f 0 = Dynamics.hohmannDeltaV mu r₀ r_f :=
  Dynamics.nodalTwoImpulseOptDeltaV_zero_inc mu hr₀ hrf
/-- Recall of `Dynamics.nodalTwoImpulseOptDeltaV_eq_radius`: equal-radius reduction. -/
theorem nodalTwoImpulseOptDeltaV_eq_radius (mu r₀ : ℝ) {inc : ℝ}
    (hinc : inc ∈ Set.Icc 0 Real.pi) :
    nodalTwoImpulseOptDeltaV mu r₀ r₀ inc =
      Dynamics.inclinationDeltaV (Dynamics.circularOrbitalSpeed mu r₀) inc :=
  Dynamics.nodalTwoImpulseOptDeltaV_eq_radius mu r₀ hinc
/-- Recall of `Dynamics.exists_mem_Icc_nodalTwoImpulseOptDeltaV_eq`: minimizer attainment. -/
theorem exists_mem_Icc_nodalTwoImpulseOptDeltaV_eq (mu r₀ r_f : ℝ) {inc : ℝ} (hinc : 0 ≤ inc) :
    ∃ θ₁ ∈ Set.Icc 0 inc,
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ = nodalTwoImpulseOptDeltaV mu r₀ r_f inc :=
  Dynamics.exists_mem_Icc_nodalTwoImpulseOptDeltaV_eq mu r₀ r_f hinc
/-- **Strict Interior Inclination-Splitting Advantage** (`Methods.tex` line 116, Fig. 4):
for `0 < mu`, `0 < r₀ < r_f`, and `inc ∈ (0, π)`, the optimal two-impulse nodal split `θ₁` lies
strictly inside `(0, inc)` and beats both single-apsis plane changes `θ₁ = 0` and `θ₁ = inc`. -/
theorem exists_nodalTwoImpulseSplitDeltaV_lt_endpoints {mu r₀ r_f inc : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrf : r₀ < r_f) (hinc : inc ∈ Set.Ioo 0 Real.pi) :
    ∃ θ₁ ∈ Set.Ioo 0 inc,
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ = nodalTwoImpulseOptDeltaV mu r₀ r_f inc ∧
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ <
          nodalTwoImpulseSplitDeltaV mu r₀ r_f inc 0 ∧
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ <
          nodalTwoImpulseSplitDeltaV mu r₀ r_f inc inc :=
  Dynamics.exists_nodalTwoImpulseSplitDeltaV_lt_endpoints hmu hr₀ hrf hinc
/-- Recall of `Dynamics.nodalThreeImpulseSplitDeltaV_zeros`: coplanar bi-elliptic reduction. -/
theorem nodalThreeImpulseSplitDeltaV_zeros (mu : ℝ) {r₀ r_f r_b : ℝ} (hr₀ : 0 < r₀)
    (hrf : r₀ ≤ r_f) (hrb : r_f ≤ r_b) :
    nodalThreeImpulseSplitDeltaV mu r₀ r_f r_b 0 0 0 =
      Dynamics.biEllipticDeltaV mu r₀ r_f r_b :=
  Dynamics.nodalThreeImpulseSplitDeltaV_zeros mu hr₀ hrf hrb
/-- Recall of `Dynamics.nodalThreeImpulseSplitDeltaV_eq_radius`: equal-radius reduction. -/
theorem nodalThreeImpulseSplitDeltaV_eq_radius (mu : ℝ) {r₀ r_b inc : ℝ} (hr₀ : 0 < r₀)
    (hrb : r₀ ≤ r_b) (hinc : inc ∈ Set.Icc 0 Real.pi) :
    nodalThreeImpulseSplitDeltaV mu r₀ r₀ r_b 0 inc 0 =
      Dynamics.symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc :=
  Dynamics.nodalThreeImpulseSplitDeltaV_eq_radius mu hr₀ hrb hinc
/-- Recall of `Dynamics.nodalThreeImpulseSplitDeltaV_eq_rf`: reduction at `r_b = r_f`. -/
theorem nodalThreeImpulseSplitDeltaV_eq_rf {mu r₀ r_f : ℝ} (hrf : 0 < r_f) (inc θ₁ : ℝ) :
    nodalThreeImpulseSplitDeltaV mu r₀ r_f r_f θ₁ (inc - θ₁) 0 =
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ :=
  Dynamics.nodalThreeImpulseSplitDeltaV_eq_rf hrf inc θ₁
/-- Recall of `biParabolicDeltaV_lt_symmetricBiEllipticInclinationDeltaV_of_pi_div_three_le` in
`Dynamics`: above Point E (`inc ∈ [π / 3, π]`), equal-radius bi-parabolic escape-return strictly
beats every finite-apoapsis symmetric bi-elliptic excursion. -/
theorem biParabolicDeltaV_lt_symmetricBiEllipticInclinationDeltaV_of_pi_div_three_le
    {mu r₀ r_b inc : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrb : r₀ < r_b)
    (hinc : inc ∈ Set.Icc (Real.pi / 3) Real.pi) :
    Dynamics.biParabolicDeltaV mu r₀ r₀ <
      Dynamics.symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc :=
  Dynamics.biParabolicDeltaV_lt_symmetricBiEllipticInclinationDeltaV_of_pi_div_three_le
    hmu hr₀ hrb hinc
/-- Recall of `exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt_biParabolicDeltaV` in
`Dynamics`: below Point E (`inc ∈ [0, π / 3)`), large apoapses beat bi-parabolic cost. -/
theorem exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt_biParabolicDeltaV
    {mu r₀ inc : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hinc : inc ∈ Set.Ico 0 (Real.pi / 3)) :
    ∃ R > r₀, ∀ r_b > R,
      Dynamics.symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc <
        Dynamics.biParabolicDeltaV mu r₀ r₀ :=
  Dynamics.exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt_biParabolicDeltaV
    hmu hr₀ hinc

/-- **3D Equal-Radius Point-E Bi-Parabolic Dominance (`i ≥ π / 3`)**: for `inc ∈ [π / 3, π]`
and any `r_b > r₀`, the 3D `biEllipticInclinedChain3D` has strictly larger total impulse than the
equal-radius bi-parabolic limit. -/
theorem biParabolicDeltaV_lt_biEllipticInclinedChain3D_of_pi_div_three_le
    {mu r₀ r_b inc : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrb : r₀ < r_b)
    (hinc : inc ∈ Set.Icc (Real.pi / 3) Real.pi) :
    Dynamics.biParabolicDeltaV mu r₀ r₀ <
      (biEllipticInclinedChain3D mu r₀ r₀ r_b inc).chainTotalImpulse := by
  rw [chainTotalImpulse_biEllipticInclinedChain3D_eq_radius hmu hr₀ hrb
    ⟨le_trans (by positivity) hinc.1, hinc.2⟩]
  exact biParabolicDeltaV_lt_symmetricBiEllipticInclinationDeltaV_of_pi_div_three_le
    hmu hr₀ hrb hinc

/-- **3D Equal-Radius Point-E Finite-Apoapsis Regime (`i < π / 3`)**: for `inc ∈ [0, π / 3)`,
all sufficiently large apoapses `r_b > R` yield valid 3D chains `biEllipticInclinedChain3D`
strictly below the equal-radius bi-parabolic limit. -/
theorem exists_gt_forall_biEllipticInclinedChain3D_lt_biParabolicDeltaV
    {mu r₀ inc : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hinc : inc ∈ Set.Ico 0 (Real.pi / 3)) :
    ∃ R > r₀, ∀ r_b > R,
      IsBoundKeplerChain mu (biEllipticInclinedChain3D mu r₀ r₀ r_b inc) ∧
        (biEllipticInclinedChain3D mu r₀ r₀ r_b inc).chainTotalImpulse <
          Dynamics.biParabolicDeltaV mu r₀ r₀ := by
  obtain ⟨R, hR, hlt⟩ :=
    exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt_biParabolicDeltaV hmu hr₀ hinc
  refine ⟨R, hR, fun r_b hrb ↦ ?_⟩
  have hrb_gt : r₀ < r_b := hR.trans hrb
  refine ⟨isBoundKeplerChain_biEllipticInclinedChain3D hmu hr₀ le_rfl hrb_gt inc, ?_⟩
  rw [chainTotalImpulse_biEllipticInclinedChain3D_eq_radius hmu hr₀ hrb_gt
    ⟨hinc.1, hinc.2.le.trans (by linarith [Real.pi_pos])⟩]
  exact hlt r_b hrb

/-! ### At-most-three-impulse optimality hypothesis and rendezvous lower bound -/

/-- **At-most-three-impulse phase-free hypothesis** (`Introduction.tex` line 48,
`Methods.tex` line 95, `Discussion.tex` line 41): every finite-impulse phase-free Keplerian
transfer between `r₀` and `r_f` is bounded below in total impulse by a phase-free transfer having
at most three impulses (`m ≤ 3`). Passed explicitly as a `Prop` hypothesis rather than assumed as an
axiom. -/
def MaxThreeImpulseHypothesis (mu : ℝ) (r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ {n : ℕ} (tr : ImpulsiveKeplerTrajectory n),
    IsPhaseFreeTransfer mu r₀ r_f tr →
      ∃ m ≤ 3, ∃ base : ImpulsiveKeplerTrajectory m,
        IsPhaseFreeTransfer mu r₀ r_f base ∧ base.totalImpulse ≤ tr.totalImpulse

lemma maxThreeImpulseHypothesis_def (mu : ℝ) (r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)) :
    MaxThreeImpulseHypothesis mu r₀ r_f =
      ∀ {n : ℕ} (tr : ImpulsiveKeplerTrajectory n),
        IsPhaseFreeTransfer mu r₀ r_f tr →
          ∃ m ≤ 3, ∃ base : ImpulsiveKeplerTrajectory m,
            IsPhaseFreeTransfer mu r₀ r_f base ∧ base.totalImpulse ≤ tr.totalImpulse := by rfl

@[simp, grind =] lemma maxThreeImpulseHypothesis_iff (mu : ℝ)
    (r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)) :
    MaxThreeImpulseHypothesis mu r₀ r_f ↔
      ∀ {n : ℕ} (tr : ImpulsiveKeplerTrajectory n),
        IsPhaseFreeTransfer mu r₀ r_f tr →
          ∃ m ≤ 3, ∃ base : ImpulsiveKeplerTrajectory m,
            IsPhaseFreeTransfer mu r₀ r_f base ∧ base.totalImpulse ≤ tr.totalImpulse := by rfl

/-- Under `MaxThreeImpulseHypothesis`, any lower bound valid over all phase-free transfers with
at most three impulses (`m ≤ 3`) bounds from below the total impulse of every time-fixed rendezvous
maneuver between `r₀(t₀)` and `r_f(t_f)`. -/
theorem phaseFreeLowerBound_of_maxThreeImpulse {mu dvMin : ℝ}
    {r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f : ℝ}
    (hHyp : MaxThreeImpulseHypothesis mu r₀ r_f)
    (hBaseLower : ∀ {m : ℕ}, m ≤ 3 → ∀ base : ImpulsiveKeplerTrajectory m,
      IsPhaseFreeTransfer mu r₀ r_f base → dvMin ≤ base.totalImpulse)
    {n : ℕ} {traj : ImpulsiveKeplerTrajectory n}
    (hFixed : IsTimeFixedRendezvous mu r₀ r_f t₀ t_f traj) :
    dvMin ≤ traj.totalImpulse := by
  refine phaseFreeLowerBound_le_timeFixedRendezvous (fun tr htr ↦ ?_) hFixed
  obtain ⟨m, hm, base, hbase, hle⟩ := hHyp tr htr
  exact (hBaseLower hm base hbase).trans hle

/-- Unconditional verification of `MaxThreeImpulseHypothesis` for identical circular orbits
`circularKeplerOrbit mu R p q` (`0 < mu`, `0 < R`, orthonormal `p, q`). -/
theorem maxThreeImpulseHypothesis_circular_self {mu R : ℝ} (hmu : 0 < mu) (hR : 0 < R)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    MaxThreeImpulseHypothesis mu (Dynamics.circularKeplerOrbit mu R p q)
      (Dynamics.circularKeplerOrbit mu R p q) := by
  intro n tr htr
  rw [isPhaseFreeTransfer_iff] at htr
  obtain ⟨_, s₀, s_f, _⟩ := htr
  have hT : 0 < Dynamics.keplerPeriodOfSma mu R := Dynamics.keplerPeriodOfSma_pos hmu hR
  obtain ⟨k, hk⟩ := exists_nat_gt ((s₀ - s_f) / Dynamics.keplerPeriodOfSma mu R)
  let t₁ : ℝ := s_f + (k : ℝ) * Dynamics.keplerPeriodOfSma mu R - s₀
  have ht₁ : 0 ≤ t₁ := by
    dsimp [t₁]
    have hmul := (div_lt_iff₀ hT).mp hk
    linarith
  let r := Dynamics.circularKeplerOrbit mu R p q
  let base : ImpulsiveKeplerTrajectory 0 :=
    { times := ![0, t₁], arcs := ![fun t ↦ r (t + s₀)] }
  have hK : IsImpulsiveKeplerTrajectory mu base := by
    rw [isImpulsiveKeplerTrajectory_iff]
    refine ⟨Fin.monotone_iff_le_succ.mpr fun j ↦ ?_, fun j ↦ ?_, fun i ↦ Fin.elim0 i⟩
    · fin_cases j; simpa [base] using ht₁
    · fin_cases j
      have hsol := (Dynamics.isKeplerSolutionOn_circularKeplerOrbit hp hq hpq hR hmu).shift s₀
      exact hsol.mono fun _ _ ↦ Set.mem_univ _
  have hper := (isBoundSegment_circular hmu hR hp hq hpq).2.2.2 (k : ℤ) s_f
  have heq_per : Dynamics.keplerStatePeriod mu (r 0) (deriv r 0) =
      Dynamics.keplerPeriodOfSma mu R :=
    keplerStatePeriod_circular_zero hmu hR hp hq hpq
  rw [heq_per, Int.cast_natCast] at hper
  have hphase : IsPhaseFreeTransfer mu r r base := by
    rw [isPhaseFreeTransfer_iff]
    refine ⟨hK, s₀, s_f, ?_, ?_, ?_, ?_⟩
    · rw [departurePos_def]; dsimp [base]; rw [zero_add]
    · rw [departureVel_def]; dsimp [base]; rw [deriv_comp_add_const, zero_add]
    · rw [arrivalPos_def]
      change r (t₁ + s₀) = r s_f
      rw [show t₁ + s₀ = s_f + (k : ℝ) * Dynamics.keplerPeriodOfSma mu R by dsimp [t₁]; ring]
      exact hper.1
    · rw [arrivalVel_def]
      change deriv (fun t ↦ r (t + s₀)) t₁ = deriv r s_f
      rw [deriv_comp_add_const, show t₁ + s₀ = s_f + (k : ℝ) * Dynamics.keplerPeriodOfSma mu R by
        dsimp [t₁]; ring]
      exact hper.2
  refine ⟨0, by decide, base, hphase, ?_⟩
  rw [totalImpulse_def, Fin.sum_univ_zero]
  exact totalImpulse_nonneg tr

/-- Joint non-vacuity witness for `phaseFreeLowerBound_of_maxThreeImpulse` on a concrete
3D circular trajectory (`mu = 1`, `R = 1`). -/
theorem witness_phaseFreeLowerBound_of_maxThreeImpulse :
    let r := Dynamics.circularKeplerOrbit 1 1 (WithLp.toLp 2 ![1, 0, 0])
      (WithLp.toLp 2 ![0, 1, 0])
    MaxThreeImpulseHypothesis 1 r r ∧
      (∀ {m : ℕ}, m ≤ 3 → ∀ base : ImpulsiveKeplerTrajectory m,
        IsPhaseFreeTransfer 1 r r base → (0 : ℝ) ≤ base.totalImpulse) ∧
      IsTimeFixedRendezvous 1 r r 0 0 (nodalPlaneChangeTrajectory3D 1 1 0) ∧
      (0 : ℝ) ≤ (nodalPlaneChangeTrajectory3D 1 1 0).totalImpulse := by
  intro r
  refine ⟨maxThreeImpulseHypothesis_circular_self zero_lt_one zero_lt_one
      norm_basisX3D norm_basisY3D inner_basisX3D_basisY3D,
    fun _ base _ ↦ totalImpulse_nonneg base, ?_,
    totalImpulse_nonneg (nodalPlaneChangeTrajectory3D 1 1 0)⟩
  rw [isTimeFixedRendezvous_iff]
  refine ⟨isImpulsiveKeplerTrajectory_nodalPlaneChangeTrajectory3D zero_lt_one zero_lt_one 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nodalPlaneChangeTrajectory3D_def, departureTime_def]
  · simp [nodalPlaneChangeTrajectory3D_def, arrivalTime_def]
  · rw [departurePos_def, nodalPlaneChangeTrajectory3D_def]
    dsimp [basisX3D, basisY3D, r]
  · rw [departureVel_def, nodalPlaneChangeTrajectory3D_def]
    dsimp [basisX3D, basisY3D, r]
  · rw [arrivalPos_def, nodalPlaneChangeTrajectory3D_def]
    dsimp; rw [inclinedY3D_zero]; dsimp [basisX3D, basisY3D, r]
  · rw [arrivalVel_def, nodalPlaneChangeTrajectory3D_def]
    dsimp; rw [inclinedY3D_zero]; dsimp [basisX3D, basisY3D, r]

end Papers.arxiv_2501_01583
