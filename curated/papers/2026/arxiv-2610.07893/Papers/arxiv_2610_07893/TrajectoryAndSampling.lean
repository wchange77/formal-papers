module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ao Xiao, Fangfang Zhou, and Qiteng Guo, "Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees", arXiv:2610.07893v1, https://arxiv.org/abs/2610.07893.
Original paper copyright (c) 2026 Ao Xiao, Fangfang Zhou, and Qiteng Guo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2610_07893.Defs

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mission Trajectories, Area-Uniform Sampling, SAA Metrics, and Ablation Orders

This module formalizes mission execution accounting, area-uniform polar-square sampling,
sample-average approximation (SAA) and validation metrics, fixed-trajectory cost sensitivity, and
selection-objective ablation orders for Ao Xiao, Fangfang Zhou, and Qiteng Guo, *Time-Efficient
Active Bearing-Only Localization with Reception and Coverage Guarantees* (`arXiv:2610.07893v1`).

## Main declarations

- **Mission trajectories, path length, mission time, and success indicator**:
  - `BearingLocalization.MissionTrace`, `BearingLocalization.MissionTrace.allPoints`,
    `BearingLocalization.MissionTrace.numAttempts`,
    `BearingLocalization.MissionTrace.additionalReadings`,
    `BearingLocalization.MissionTrace.lastPoint`,
    `BearingLocalization.chainDist`,
    `BearingLocalization.MissionTrace.pathLength`,
    `BearingLocalization.MissionTrace.missionTime`,
    `BearingLocalization.successIndicator`.
- **Area-uniform polar-square sampling**:
  - `BearingLocalization.polarSqMap`, `BearingLocalization.annularWedge`,
    `BearingLocalization.map_polarSqMap_volume_eq`,
    `BearingLocalization.cond_map_polarSqMap_eq_cond_volume`,
    `BearingLocalization.isProbabilityMeasure_cond_map_polarSqMap`.
- **SAA and validation metrics**:
  - `BearingLocalization.saaMeanTime`, `BearingLocalization.empiricalSuccessRate`,
    `BearingLocalization.directCompletionRate`, `BearingLocalization.sampleMean`,
    `BearingLocalization.sampleStdDev`, `BearingLocalization.ci95HalfWidth`.
- **Fixed-trajectory cost sensitivity**:
  - `BearingLocalization.meanLengthDiff`, `BearingLocalization.meanReadingDiff`,
    `BearingLocalization.saaMeanTime_sub_eq`, `BearingLocalization.saaMeanTime_sub_pos_iff`,
    `BearingLocalization.refSensitivityDiff`.
- **Selection-objective ablation tie-breaking orders and separation**:
  - `BearingLocalization.AblationCandidate`, `BearingLocalization.TimeObjCand`,
    `BearingLocalization.TravelObjCand`, `BearingLocalization.ReadingObjCand`,
    `BearingLocalization.exists_ablation_time_strictly_better`.

## Source correspondence

- `main.tex` (`arXiv:2610.07893v1`):
  - Section IV-A (`lines 176–196`, ): mission trajectory accounting,
    area-uniform polar-square sampling on $\mathcal{F}_1$, and success indicator $S_\pi$.
  - Section IV-B (`lines 202–212`, ) and Section IV-D (`line 243`):
    sample-average approximation $\widehat{f}_M$, validation confidence intervals,
    $\widehat{p}_{\mathrm{succ}}$, and $\widehat{p}_2$.
  - Section V-D (`lines 342–348`, ): fixed-trajectory cost sensitivity
    and crossover condition.
  - Section V-F (`lines 380–401`): selection-objective ablation tie-breaking orders and strict
    separation of mean completion time from travel-only and reading-only selection.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace BearingLocalization

/-! ### 1. Mission trajectory, path length, mission time, and success indicator -/

/-- A recorded localization mission trace consisting of the initial observation point `A₁`, the list
of subsequent observation points `[A₂, ..., A_K]`, and the terminal service point `C_K`. -/
@[ext]
structure MissionTrace where
  /-- Initial observation point `A₁`. -/
  initialPoint : EuclideanSpace ℝ (Fin 2)
  /-- List of subsequent observation points `[A₂, ..., A_K]` (`K - 1` additional readings). -/
  subsequentPoints : List (EuclideanSpace ℝ (Fin 2))
  /-- Terminal inspection/service point `C_K`. -/
  terminalPoint : EuclideanSpace ℝ (Fin 2)

/-- The nonempty list `[A₁, A₂, ..., A_K]` of all observation positions attempted in `tr`. -/
def MissionTrace.allPoints (tr : MissionTrace) : List (EuclideanSpace ℝ (Fin 2)) :=
  tr.initialPoint :: tr.subsequentPoints

/-- Unfolding equation for `MissionTrace.allPoints`. -/
theorem MissionTrace.allPoints_def (tr : MissionTrace) :
    tr.allPoints = tr.initialPoint :: tr.subsequentPoints := by
  rfl

/-- `tr.allPoints` is never empty. -/
@[simp, grind .]
theorem MissionTrace.allPoints_ne_nil (tr : MissionTrace) : tr.allPoints ≠ [] := by
  simp [allPoints_def]

/-- Length of `tr.allPoints` equals `tr.subsequentPoints.length + 1`. -/
@[simp, grind =]
theorem MissionTrace.length_allPoints (tr : MissionTrace) :
    tr.allPoints.length = tr.subsequentPoints.length + 1 := by
  simp [allPoints_def]

/-- Total number of attempted bearing readings `K ≥ 1`. -/
def MissionTrace.numAttempts (tr : MissionTrace) : ℕ :=
  tr.subsequentPoints.length + 1

/-- Unfolding equation for `MissionTrace.numAttempts`. -/
theorem MissionTrace.numAttempts_def (tr : MissionTrace) :
    tr.numAttempts = tr.subsequentPoints.length + 1 := by
  rfl

/-- Number of additional readings `K - 1` after the first reading. -/
def MissionTrace.additionalReadings (tr : MissionTrace) : ℕ :=
  tr.subsequentPoints.length

/-- Unfolding equation for `MissionTrace.additionalReadings`. -/
theorem MissionTrace.additionalReadings_def (tr : MissionTrace) :
    tr.additionalReadings = tr.subsequentPoints.length := by
  rfl

/-- `tr.additionalReadings + 1 = tr.numAttempts`. -/
@[simp, grind =]
theorem MissionTrace.additionalReadings_add_one (tr : MissionTrace) :
    tr.additionalReadings + 1 = tr.numAttempts := by
  rfl

/-- The final observation position `A_K` in `tr`. -/
def MissionTrace.lastPoint (tr : MissionTrace) : EuclideanSpace ℝ (Fin 2) :=
  tr.allPoints.getLast tr.allPoints_ne_nil

/-- Unfolding equation for `MissionTrace.lastPoint`. -/
theorem MissionTrace.lastPoint_def (tr : MissionTrace) :
    tr.lastPoint = tr.allPoints.getLast tr.allPoints_ne_nil := by
  rfl

/-- When `tr.subsequentPoints = []`, `tr.lastPoint = tr.initialPoint`. -/
@[simp, grind =]
theorem MissionTrace.lastPoint_of_nil {A C : EuclideanSpace ℝ (Fin 2)} :
    (MissionTrace.mk A [] C).lastPoint = A := by
  rfl

/-- Cumulative Euclidean travel distance along a polygonal chain starting at `A` and visiting
`pts`. -/
noncomputable def chainDist (A : EuclideanSpace ℝ (Fin 2)) :
    List (EuclideanSpace ℝ (Fin 2)) → ℝ
  | [] => 0
  | B :: rest => ‖B - A‖ + chainDist B rest

/-- `chainDist A [] = 0`. -/
@[simp, grind =]
theorem chainDist_nil (A : EuclideanSpace ℝ (Fin 2)) : chainDist A [] = 0 := by
  rfl

/-- `chainDist A (B :: rest) = ‖B - A‖ + chainDist B rest`. -/
@[simp, grind =]
theorem chainDist_cons (A B : EuclideanSpace ℝ (Fin 2))
    (rest : List (EuclideanSpace ℝ (Fin 2))) :
    chainDist A (B :: rest) = ‖B - A‖ + chainDist B rest := by
  rfl

/-- `chainDist A pts` is always nonnegative. -/
theorem chainDist_nonneg (A : EuclideanSpace ℝ (Fin 2))
    (pts : List (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ chainDist A pts := by
  induction pts generalizing A with
  | nil => simp
  | cons B rest ih =>
      rw [chainDist_cons]
      exact add_nonneg (norm_nonneg _) (ih B)

/-- `chainDist` decomposes over list concatenation `xs ++ ys`, joining at the last point of
`A :: xs`. -/
theorem chainDist_append (A : EuclideanSpace ℝ (Fin 2))
    (xs ys : List (EuclideanSpace ℝ (Fin 2))) :
    chainDist A (xs ++ ys) =
      chainDist A xs + chainDist ((A :: xs).getLast (List.cons_ne_nil _ _)) ys := by
  induction xs generalizing A with
  | nil =>
      simp
  | cons B rest ih =>
      simp only [List.cons_append, chainDist_cons, List.getLast_cons (List.cons_ne_nil B rest)]
      rw [ih B, add_assoc]

/-- `chainDist` matches the indexed `Fin pts.length` sum of consecutive step lengths along
`A :: pts`. -/
theorem chainDist_eq_fin_sum (A : EuclideanSpace ℝ (Fin 2))
    (pts : List (EuclideanSpace ℝ (Fin 2))) :
    chainDist A pts =
      ∑ i : Fin pts.length,
        ‖(A :: pts)[i.1 + 1] - (A :: pts)[i.1]‖ := by
  induction pts generalizing A with
  | nil =>
      simp
  | cons B rest ih =>
      rw [chainDist_cons, ih B]
      have hlen : (B :: rest).length = rest.length + 1 := List.length_cons
      have hcast :
          ∑ i : Fin (B :: rest).length,
              ‖(A :: B :: rest)[i.1 + 1]'(by simpa [List.length_cons] using Nat.succ_lt_succ i.2) -
                (A :: B :: rest)[i.1]'(by simp)‖ =
            ∑ i : Fin (rest.length + 1),
              ‖(A :: B :: rest)[i.1 + 1]'(by simp [Nat.succ_lt_succ i.2]) -
                (A :: B :: rest)[i.1]'(by simp)‖ := by
        refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i ↦ ?_
        rfl
      rw [hcast, Fin.sum_univ_succ]
      congr 1

/-- Total mission path length `L_π = ∑_{i=1}^{K-1} ‖A_{i+1} - A_i‖ + ‖C_K - A_K‖`. -/
noncomputable def MissionTrace.pathLength (tr : MissionTrace) : ℝ :=
  chainDist tr.initialPoint tr.subsequentPoints + ‖tr.terminalPoint - tr.lastPoint‖

/-- Unfolding equation for `MissionTrace.pathLength`. -/
theorem MissionTrace.pathLength_def (tr : MissionTrace) :
    tr.pathLength =
      chainDist tr.initialPoint tr.subsequentPoints + ‖tr.terminalPoint - tr.lastPoint‖ := by
  rfl

/-- `tr.pathLength` is always nonnegative. -/
theorem MissionTrace.pathLength_nonneg (tr : MissionTrace) : 0 ≤ tr.pathLength := by
  rw [pathLength_def]
  exact add_nonneg (chainDist_nonneg _ _) (norm_nonneg _)

/-- Under close-range completion (`C_K = A_K`), `tr.pathLength` reduces to `chainDist`. -/
theorem MissionTrace.pathLength_closeRange {tr : MissionTrace}
    (hclose : tr.terminalPoint = tr.lastPoint) :
    tr.pathLength = chainDist tr.initialPoint tr.subsequentPoints := by
  rw [pathLength_def, hclose, sub_self, norm_zero, add_zero]

/-- Indexed-sum identity `L_π = ∑_{i : Fin (K - 1)} ‖A_{i+1} - A_i‖ + ‖C_K - A_K‖`. -/
theorem MissionTrace.pathLength_eq_sum_add_terminal (tr : MissionTrace) :
    tr.pathLength =
      (∑ i : Fin tr.additionalReadings,
        ‖tr.allPoints[i.1 + 1]'(by
            rw [length_allPoints, ← additionalReadings_def]
            exact Nat.succ_lt_succ i.2) -
          tr.allPoints[i.1]'(by
            rw [length_allPoints, ← additionalReadings_def]
            exact Nat.lt_succ_of_lt i.2)‖) +
        ‖tr.terminalPoint - tr.lastPoint‖ := by
  rw [pathLength_def, chainDist_eq_fin_sum]
  exact congrArg (· + ‖tr.terminalPoint - tr.lastPoint‖)
    (Fintype.sum_equiv (Fin.castOrderIso (additionalReadings_def tr).symm).toEquiv _ _
      fun _ ↦ rfl)

/-- Total mission completion time `T_π = L_π / vM + τM * (K - 1) + τT` measured from the end of
the first reading. -/
noncomputable def MissionTrace.missionTime (tr : MissionTrace) (vM τM τT : ℝ) : ℝ :=
  tr.pathLength / vM + τM * (tr.additionalReadings : ℝ) + τT

/-- Unfolding equation for `MissionTrace.missionTime`. -/
theorem MissionTrace.missionTime_def (tr : MissionTrace) (vM τM τT : ℝ) :
    tr.missionTime vM τM τT = tr.pathLength / vM + τM * (tr.additionalReadings : ℝ) + τT := by
  rfl

/-- Under positive speed `0 < vM` and nonnegative durations `0 ≤ τM`, `0 ≤ τT`, mission time is
nonnegative. -/
theorem MissionTrace.missionTime_nonneg (tr : MissionTrace) {vM τM τT : ℝ}
    (hv : 0 < vM) (hτM : 0 ≤ τM) (hτT : 0 ≤ τT) :
    0 ≤ tr.missionTime vM τM τT := by
  rw [missionTime_def]
  exact add_nonneg
    (add_nonneg (div_nonneg tr.pathLength_nonneg hv.le) (mul_nonneg hτM (Nat.cast_nonneg _)))
    hτT

/-- Binary terminal-service success indicator `S_π`: `1` if `‖G - tr.terminalPoint‖ ≤ ρ`,
else `0`. -/
noncomputable def successIndicator (ρ : ℝ) (tr : MissionTrace)
    (G : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖G - tr.terminalPoint‖ ≤ ρ then 1 else 0

/-- Unfolding equation for `successIndicator`. -/
theorem successIndicator_def (ρ : ℝ) (tr : MissionTrace)
    (G : EuclideanSpace ℝ (Fin 2)) :
    successIndicator ρ tr G = if ‖G - tr.terminalPoint‖ ≤ ρ then 1 else 0 := by
  rfl

/-- `successIndicator ρ tr G = 1` if and only if `‖G - tr.terminalPoint‖ ≤ ρ`. -/
@[simp, grind =]
theorem successIndicator_eq_one_iff {ρ : ℝ} {tr : MissionTrace}
    {G : EuclideanSpace ℝ (Fin 2)} :
    successIndicator ρ tr G = 1 ↔ ‖G - tr.terminalPoint‖ ≤ ρ := by
  rw [successIndicator_def]
  split_ifs with h <;> simp [h]

/-- `successIndicator ρ tr G = 0` if and only if `ρ < ‖G - tr.terminalPoint‖`. -/
@[simp, grind =]
theorem successIndicator_eq_zero_iff {ρ : ℝ} {tr : MissionTrace}
    {G : EuclideanSpace ℝ (Fin 2)} :
    successIndicator ρ tr G = 0 ↔ ρ < ‖G - tr.terminalPoint‖ := by
  rw [successIndicator_def]
  split_ifs with h
  · simp [not_lt.mpr h]
  · simp [lt_of_not_ge h]

/-- `successIndicator ρ tr G` lies in `[0, 1]`. -/
theorem successIndicator_mem_Icc (ρ : ℝ) (tr : MissionTrace)
    (G : EuclideanSpace ℝ (Fin 2)) :
    successIndicator ρ tr G ∈ Set.Icc (0 : ℝ) 1 := by
  rw [successIndicator_def]
  split_ifs <;> norm_num

/-! ### 2. Area-uniform polar-square sampling measure -/

/-- Polar-square sampling map `(r², ω) ↦ A₁ + √(r²) • e(θ₁ + ω)` used to draw area-uniform
source candidates on the annular bearing wedge from independent uniform draws of `r²` and `ω`. -/
noncomputable def polarSqMap (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  A₁ + Real.sqrt p.1 • unitDir (θ₁ + p.2)

/-- Unfolding equation for `polarSqMap`. -/
theorem polarSqMap_def (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) (p : ℝ × ℝ) :
    polarSqMap A₁ θ₁ p = A₁ + Real.sqrt p.1 • unitDir (θ₁ + p.2) := by
  rfl

/-- Annular bearing wedge `W(A₁, θ₁, α) ∩ {G | rNear < ‖G - A₁‖ ≤ RMax}` of positions
consistent with the first normal bearing reading outside close range and within `RMax`. -/
noncomputable def annularWedge (rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  bearingWedge A₁ θ₁ α ∩ {G | rNear < ‖G - A₁‖ ∧ ‖G - A₁‖ ≤ RMax}

/-- Unfolding equation for `annularWedge`. -/
theorem annularWedge_def (rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ) :
    annularWedge rNear A₁ θ₁ α RMax =
      bearingWedge A₁ θ₁ α ∩ {G | rNear < ‖G - A₁‖ ∧ ‖G - A₁‖ ≤ RMax} := by
  rfl

/-- Membership characterization for `annularWedge`. -/
@[simp, grind =]
theorem mem_annularWedge_iff {rNear : ℝ} {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ α RMax : ℝ}
    {G : EuclideanSpace ℝ (Fin 2)} :
    G ∈ annularWedge rNear A₁ θ₁ α RMax ↔
      G ∈ bearingWedge A₁ θ₁ α ∧ rNear < ‖G - A₁‖ ∧ ‖G - A₁‖ ≤ RMax := by
  rfl

private noncomputable def frameEquiv (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) where
  toEquiv :=
    { toFun := fun p ↦ fromLocalCoords A₁ θ₁ p.1 p.2
      invFun := fun G ↦ (localCoordS A₁ θ₁ G, localCoordT A₁ θ₁ G)
      left_inv := fun p ↦ by simp
      right_inv := fun G ↦ by simp }
  measurable_toFun := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ fromLocalCoords A₁ θ₁ p.1 p.2) := by
      simp_rw [fromLocalCoords_def]
      fun_prop
    exact hcont.measurable
  measurable_invFun := by
    exact (continuous_localCoordS A₁ θ₁).measurable.prodMk
      (continuous_localCoordT A₁ θ₁).measurable

private lemma frameEquiv_apply (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) (p : ℝ × ℝ) :
    frameEquiv A₁ θ₁ p = fromLocalCoords A₁ θ₁ p.1 p.2 := rfl

private noncomputable def rotLinMap (θ₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := pt2 (x 0 * Real.cos θ₁ - x 1 * Real.sin θ₁)
    (x 0 * Real.sin θ₁ + x 1 * Real.cos θ₁)
  map_add' x y := by
    rw [pt2_add, pt2_ext_iff]
    constructor <;> simp <;> ring
  map_smul' c x := by
    rw [RingHom.id_apply, pt2_smul, pt2_ext_iff]
    constructor <;> simp <;> ring

private lemma rotIso_measurePreserving (θ₁ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦
      (p.1 * Real.cos θ₁ - p.2 * Real.sin θ₁, p.1 * Real.sin θ₁ + p.2 * Real.cos θ₁))
      volume volume := by
  let L := rotLinMap θ₁
  let Linv := rotLinMap (-θ₁)
  have hL0 : ∀ x, L x 0 = x 0 * Real.cos θ₁ - x 1 * Real.sin θ₁ := fun x ↦
    pt2_apply_zero _ _
  have hL1 : ∀ x, L x 1 = x 0 * Real.sin θ₁ + x 1 * Real.cos θ₁ := fun x ↦
    pt2_apply_one _ _
  have hLinv0 : ∀ x, Linv x 0 = x 0 * Real.cos θ₁ + x 1 * Real.sin θ₁ := fun x ↦ by
    have h : Linv x 0 = x 0 * Real.cos (-θ₁) - x 1 * Real.sin (-θ₁) := pt2_apply_zero _ _
    rw [h, Real.cos_neg, Real.sin_neg]
    ring
  have hLinv1 : ∀ x, Linv x 1 = -x 0 * Real.sin θ₁ + x 1 * Real.cos θ₁ := fun x ↦ by
    have h : Linv x 1 = x 0 * Real.sin (-θ₁) + x 1 * Real.cos (-θ₁) := pt2_apply_one _ _
    rw [h, Real.cos_neg, Real.sin_neg]
    ring
  let Liso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.ofLinearIsometry
      (LinearMap.isometryOfInner L fun x y ↦ by
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, hL0, hL1]
        have hcs : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
        linear_combination (x 0 * y 0 + x 1 * y 1) * hcs)
      Linv
      (LinearMap.ext fun x ↦ by
        ext i
        have hcs : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
        fin_cases i
        · change L (Linv x) 0 = x 0
          rw [hL0, hLinv0, hLinv1]
          linear_combination x 0 * hcs
        · change L (Linv x) 1 = x 1
          rw [hL1, hLinv0, hLinv1]
          linear_combination x 1 * hcs)
      (LinearMap.ext fun x ↦ by
        ext i
        have hcs : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
        fin_cases i
        · change Linv (L x) 0 = x 0
          rw [hLinv0, hL0, hL1]
          linear_combination x 0 * hcs
        · change Linv (L x) 1 = x 1
          rw [hLinv1, hL0, hL1]
          linear_combination x 1 * hcs)
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ)
      volume volume := by
    simpa using volume_preserving_finTwoArrow ℝ
  have h2 : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have h3 : MeasurePreserving Liso volume volume := Liso.measurePreserving
  have h4 : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h5 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm
      volume volume := h1.symm
  have hcomp := (((h1.comp h2).comp h3).comp h4).comp h5
  convert hcomp using 1
  ext ⟨x, y⟩
  · simpa [Liso] using (hL0 !₂[x, y]).symm
  · simpa [Liso] using (hL1 !₂[x, y]).symm

private lemma frameEquiv_measurePreserving (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    MeasurePreserving (frameEquiv A₁ θ₁) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm
      volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have hL : MeasurePreserving (fun p : ℝ × ℝ ↦
      (p.1 * Real.cos θ₁ - p.2 * Real.sin θ₁, p.1 * Real.sin θ₁ + p.2 * Real.cos θ₁))
      volume volume := rotIso_measurePreserving θ₁
  have hadd : MeasurePreserving (fun G : EuclideanSpace ℝ (Fin 2) ↦ A₁ + G) volume volume :=
    measurePreserving_add_left volume A₁
  have hcomp := ((hadd.comp h2).comp h1).comp hL
  convert hcomp using 1
  ext p i
  fin_cases i
  · simp [frameEquiv_apply, fromLocalCoords_def, unitDir_def, unitNormal_def]
    ring
  · simp [frameEquiv_apply, fromLocalCoords_def, unitDir_def, unitNormal_def]
    ring

private lemma polarSqMap_eq_frameEquiv_comp_polarCoord (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    polarSqMap A₁ θ₁ =
      fun p : ℝ × ℝ ↦ frameEquiv A₁ θ₁ (polarCoord.symm (Real.sqrt p.1, p.2)) := by
  ext p
  rw [polarSqMap_def, frameEquiv_apply, add_smul_unitDir_add_eq_fromLocalCoords]
  rfl

private lemma preimage_frameEquiv_annularWedge
    {rNear : ℝ} (hr₀ : 0 ≤ rNear) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    {α RMax : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    frameEquiv A₁ θ₁ ⁻¹' annularWedge rNear A₁ θ₁ α RMax =
      polarCoord.symm '' (Set.Ioc rNear RMax ×ˢ Set.Icc (-α) α) := by
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, frameEquiv_apply, mem_annularWedge_iff,
    mem_bearingWedge_iff_exists_polar hα₀ hα₁]
  constructor
  · rintro ⟨⟨r, hr, ω, hω, hEq⟩, hr_gt, hr_le⟩
    have hnorm : ‖fromLocalCoords A₁ θ₁ u v - A₁‖ = r := by
      have hsub : fromLocalCoords A₁ θ₁ u v - A₁ = r • unitDir (θ₁ + ω) := by
        rw [hEq, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_of_nonneg hr, norm_unitDir, mul_one]
    rw [hnorm] at hr_gt hr_le
    refine ⟨(r, ω), ⟨⟨hr_gt, hr_le⟩, hω⟩, ?_⟩
    have hfrom := add_smul_unitDir_add_eq_fromLocalCoords A₁ θ₁ r ω
    rw [← hEq] at hfrom
    have hS := congrArg (localCoordS A₁ θ₁) hfrom
    have hT := congrArg (localCoordT A₁ θ₁) hfrom
    simp only [localCoordS_fromLocalCoords, localCoordT_fromLocalCoords] at hS hT
    exact Prod.ext hS.symm hT.symm
  · rintro ⟨⟨r, ω⟩, ⟨⟨hr_gt, hr_le⟩, hω⟩, hEq⟩
    have hr_nonneg : 0 ≤ r := hr₀.trans hr_gt.le
    have hpt : fromLocalCoords A₁ θ₁ u v = A₁ + r • unitDir (θ₁ + ω) := by
      rw [add_smul_unitDir_add_eq_fromLocalCoords]
      simpa [polarCoord_symm_apply] using
        congrArg (fun q : ℝ × ℝ ↦ fromLocalCoords A₁ θ₁ q.1 q.2) hEq.symm
    have hnorm : ‖fromLocalCoords A₁ θ₁ u v - A₁‖ = r := by
      rw [hpt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_nonneg, norm_unitDir, mul_one]
    exact ⟨⟨r, hr_nonneg, ω, hω, hpt⟩, hnorm ▸ hr_gt, hnorm ▸ hr_le⟩

private lemma fderiv_polarSqAux (p : ℝ × ℝ) (hp : p.1 ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ polarCoord.symm (Real.sqrt q.1, q.2))
      ((fderivPolarCoordSymm (Real.sqrt p.1, p.2)).comp
        (ContinuousLinearMap.prod
          ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt q.1)
      ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    convert (Real.hasDerivAt_sqrt hp).comp_hasFDerivAt p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) using 1
    ext x
    simp
  exact (hasFDerivAt_polarCoord_symm (Real.sqrt p.1, p.2)).comp p (h1.prodMk hasFDerivAt_snd)

private lemma det_fderiv_polarSqAux (p : ℝ × ℝ) (hp : 0 < p.1) :
    ((fderivPolarCoordSymm (Real.sqrt p.1, p.2)).comp
      (ContinuousLinearMap.prod
        ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ))).det = (2 : ℝ)⁻¹ := by
  have h1 : ((fderivPolarCoordSymm (Real.sqrt p.1, p.2)).comp
      (ContinuousLinearMap.prod
        ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ))).det =
      (fderivPolarCoordSymm (Real.sqrt p.1, p.2)).det *
        (ContinuousLinearMap.prod
          ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det]
    exact LinearMap.det_comp _ _
  have h2 : (ContinuousLinearMap.prod
      ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).det = 1 / (2 * Real.sqrt p.1) := by
    have heq : ((ContinuousLinearMap.prod
        ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
        Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
          (Matrix.of ![![1 / (2 * Real.sqrt p.1), 0], ![0, 1]]) := by
      refine LinearMap.ext fun q ↦ ?_
      simp [Matrix.toLin_finTwoProd_apply]
    rw [ContinuousLinearMap.det, heq, LinearMap.det_toLin, Matrix.det_fin_two_of]
    ring
  rw [h1, h2, det_fderivPolarCoordSymm]
  have hsq : Real.sqrt p.1 ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp [hsq]

private lemma prod_Ioc_Ioo_ae_eq_Icc (a b c d : ℝ) :
    Set.Ioc a b ×ˢ Set.Ioo c d =ᵐ[volume] Set.Ioc a b ×ˢ Set.Icc c d := by
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq (by rfl) Ioo_ae_eq_Icc

private lemma null_polarSq_boundary (rNear RMax α : ℝ) (hα : 0 < α) :
    volume (polarCoord.symm '' (Set.Ioc rNear RMax ×ˢ Set.Icc (-α) α) \
      polarCoord.symm '' (Set.Ioc rNear RMax ×ˢ Set.Ioo (-α) α)) = 0 := by
  have hdiff : polarCoord.symm '' (Set.Ioc rNear RMax ×ˢ Set.Icc (-α) α) \
      polarCoord.symm '' (Set.Ioc rNear RMax ×ˢ Set.Ioo (-α) α) ⊆
      polarCoord.symm '' ((Set.Ioc rNear RMax ×ˢ Set.Icc (-α) α) \
        (Set.Ioc rNear RMax ×ˢ Set.Ioo (-α) α)) := by
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, fun hx₀ ↦ hy ⟨x, hx₀, rfl⟩⟩, rfl⟩
  refine measure_mono_null hdiff ?_
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).differentiableAt.differentiableWithinAt) ?_
  have heq : (Set.Ioc rNear RMax ×ˢ Set.Icc (-α) α) \
      (Set.Ioc rNear RMax ×ˢ Set.Ioo (-α) α) =
      Set.Ioc rNear RMax ×ˢ ({-α, α} : Set ℝ) := by
    ext ⟨r, ω⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hr, hω⟩, hnot⟩
      refine ⟨hr, ?_⟩
      rcases hω.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · rcases hω.2.eq_or_lt with h2 | h2
        · exact Or.inr h2
        · exact absurd ⟨hr, h1, h2⟩ hnot
    · rintro ⟨hr, rfl | rfl⟩
      · exact ⟨⟨hr, le_rfl, by linarith⟩, fun h ↦ h.2.1.ne rfl⟩
      · exact ⟨⟨hr, by linarith, le_rfl⟩, fun h ↦ h.2.2.ne rfl⟩
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod]
  have h0 : volume ({-α, α} : Set ℝ) = 0 := by
    simp [Set.Finite.measure_zero (Set.toFinite _)]
  simp [h0]

/-- Pushing forward 2D Lebesgue measure on `(rNear², RMax²] × [-α, α]` under `polarSqMap A₁ θ₁`
equals `2 • volume.restrict (annularWedge rNear A₁ θ₁ α RMax)`. -/
theorem map_polarSqMap_volume_eq {rNear RMax α : ℝ} (hr₀ : 0 ≤ rNear) (hrR : rNear < RMax)
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    Measure.map (polarSqMap A₁ θ₁)
        (volume.restrict (Set.Ioc (rNear ^ 2) (RMax ^ 2) ×ˢ Set.Icc (-α) α)) =
      (2 : ℝ≥0∞) • volume.restrict (annularWedge rNear A₁ θ₁ α RMax) := by
  let S := Set.Ioc (rNear ^ 2) (RMax ^ 2) ×ˢ Set.Icc (-α) α
  let S₀ := Set.Ioc (rNear ^ 2) (RMax ^ 2) ×ˢ Set.Ioo (-α) α
  let T₀ := Set.Ioc rNear RMax ×ˢ Set.Ioo (-α) α
  let T := Set.Ioc rNear RMax ×ˢ Set.Icc (-α) α
  let φ : ℝ × ℝ → ℝ × ℝ := fun s ↦ polarCoord.symm (Real.sqrt s.1, s.2)
  have hmeas_S : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Icc
  have hmeas_S₀ : MeasurableSet S₀ := measurableSet_Ioc.prod measurableSet_Ioo
  have hS_ae : S₀ =ᵐ[volume] S := prod_Ioc_Ioo_ae_eq_Icc _ _ _ _
  have hφ_meas : Measurable φ :=
    continuous_polarCoord_symm.measurable.comp
      ((Real.continuous_sqrt.measurable.comp measurable_fst).prodMk measurable_snd)
  have himg_eq : φ '' S₀ = polarCoord.symm '' T₀ := by
    ext q
    simp only [Set.mem_image, S₀, T₀, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨⟨s, ω⟩, ⟨⟨hs_gt, hs_le⟩, hω⟩, rfl⟩
      have hs₀ : 0 ≤ s := (sq_nonneg rNear).trans hs_gt.le
      refine ⟨(Real.sqrt s, ω), ⟨⟨?_, ?_⟩, hω⟩, rfl⟩
      · exact (Real.lt_sqrt hr₀).mpr hs_gt
      · exact Real.sqrt_le_iff.mpr ⟨hr₀.trans hrR.le, hs_le⟩
    · rintro ⟨⟨r, ω⟩, ⟨⟨hr_gt, hr_le⟩, hω⟩, rfl⟩
      have hr_nonneg : 0 ≤ r := hr₀.trans hr_gt.le
      refine ⟨(r ^ 2, ω), ⟨⟨?_, ?_⟩, hω⟩, ?_⟩
      · exact sq_lt_sq' (by linarith) hr_gt
      · exact sq_le_sq' (by linarith) hr_le
      · simp [Real.sqrt_sq hr_nonneg]
  have himg_ae : polarCoord.symm '' T₀ =ᵐ[volume] polarCoord.symm '' T := by
    have hsub : polarCoord.symm '' T₀ ⊆ polarCoord.symm '' T :=
      Set.image_mono (Set.prod_mono_right Set.Ioo_subset_Icc_self)
    have hzero : volume (polarCoord.symm '' T \ polarCoord.symm '' T₀) = 0 :=
      null_polarSq_boundary rNear RMax α hα₀
    exact (hsub.eventuallySubset).antisymm (ae_subset.mpr hzero)
  have htarget_sub : T₀ ⊆ polarCoord.target := by
    rintro ⟨r, ω⟩ ⟨⟨hr_gt, _⟩, hω⟩
    exact ⟨hr₀.trans_lt hr_gt, ⟨by linarith [Real.pi_pos, hω.1], by linarith [Real.pi_pos, hω.2]⟩⟩
  have hφ_inj : Set.InjOn φ S₀ := by
    rintro ⟨s₁, ω₁⟩ hs₁ ⟨s₂, ω₂⟩ hs₂ heq
    have hs₁₀ : 0 ≤ s₁ := (sq_nonneg rNear).trans hs₁.1.1.le
    have hs₂₀ : 0 ≤ s₂ := (sq_nonneg rNear).trans hs₂.1.1.le
    have hmem₁ : (Real.sqrt s₁, ω₁) ∈ T₀ :=
      ⟨⟨(Real.lt_sqrt hr₀).mpr hs₁.1.1,
        Real.sqrt_le_iff.mpr ⟨hr₀.trans hrR.le, hs₁.1.2⟩⟩, hs₁.2⟩
    have hmem₂ : (Real.sqrt s₂, ω₂) ∈ T₀ :=
      ⟨⟨(Real.lt_sqrt hr₀).mpr hs₂.1.1,
        Real.sqrt_le_iff.mpr ⟨hr₀.trans hrR.le, hs₂.1.2⟩⟩, hs₂.2⟩
    have hpair := polarCoord.symm.injOn (htarget_sub hmem₁) (htarget_sub hmem₂) heq
    rw [Prod.mk.injEq] at hpair ⊢
    refine ⟨?_, hpair.2⟩
    calc
      s₁ = (Real.sqrt s₁) ^ 2 := (Real.sq_sqrt hs₁₀).symm
      _ = (Real.sqrt s₂) ^ 2 := by rw [hpair.1]
      _ = s₂ := Real.sq_sqrt hs₂₀
  have hφ_deriv : ∀ p ∈ S₀, HasFDerivWithinAt φ
      ((fderivPolarCoordSymm (Real.sqrt p.1, p.2)).comp
        (ContinuousLinearMap.prod
          ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) S₀ p := by
    intro p hp
    have hp_pos : 0 < p.1 := (sq_nonneg rNear).trans_lt hp.1.1
    exact (fderiv_polarSqAux p hp_pos.ne').hasFDerivWithinAt
  have hmap_φ : Measure.map φ (volume.restrict S) =
      (2 : ℝ≥0∞) • volume.restrict (polarCoord.symm '' T) := by
    have h_ae_res : volume.restrict S = volume.restrict S₀ :=
      Measure.restrict_congr_set hS_ae.symm
    have h_ae_img : volume.restrict (polarCoord.symm '' T) =
        volume.restrict (polarCoord.symm '' T₀) :=
      Measure.restrict_congr_set himg_ae.symm
    rw [h_ae_res, h_ae_img, ← himg_eq]
    have hjac := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
      (μ := volume) hmeas_S₀.nullMeasurableSet hφ_deriv hφ_inj
    have hdens : (volume.restrict S₀).withDensity
        (fun x ↦ ENNReal.ofReal |((fderivPolarCoordSymm (Real.sqrt x.1, x.2)).comp
          (ContinuousLinearMap.prod
            ((1 / (2 * Real.sqrt x.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
            (ContinuousLinearMap.snd ℝ ℝ ℝ))).det|) =
        (volume.restrict S₀).withDensity (fun _ ↦ ENNReal.ofReal (2 : ℝ)⁻¹) := by
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem hmeas_S₀] with p hp
      have hp_pos : 0 < p.1 := (sq_nonneg rNear).trans_lt hp.1.1
      rw [det_fderiv_polarSqAux p hp_pos, abs_of_nonneg (by positivity)]
    rw [hdens, withDensity_const] at hjac
    have h2_ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top 2
    have hinv_eq : ENNReal.ofReal (2 : ℝ)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hinv_eq] at hjac
    have hsmul : Measure.map φ ((2 : ℝ≥0∞) • ((2 : ℝ≥0∞)⁻¹ • volume.restrict S₀)) =
        (2 : ℝ≥0∞) • volume.restrict (φ '' S₀) := by
      rw [Measure.map_smul _ hφ_meas.aemeasurable, hjac]
    simpa [smul_smul, ENNReal.mul_inv_cancel h2_ne h2_top] using hsmul
  have hmap_comp : Measure.map (polarSqMap A₁ θ₁) (volume.restrict S) =
      Measure.map (frameEquiv A₁ θ₁) (Measure.map φ (volume.restrict S)) := by
    rw [Measure.map_map (frameEquiv A₁ θ₁).measurable hφ_meas,
      polarSqMap_eq_frameEquiv_comp_polarCoord]
    rfl
  rw [hmap_comp, hmap_φ, Measure.map_smul _ (frameEquiv A₁ θ₁).measurable.aemeasurable]
  have hframe_res : Measure.map (frameEquiv A₁ θ₁) (volume.restrict (polarCoord.symm '' T)) =
      volume.restrict (annularWedge rNear A₁ θ₁ α RMax) := by
    rw [← preimage_frameEquiv_annularWedge hr₀ A₁ θ₁ hα₀ hα₁,
      ← (frameEquiv A₁ θ₁).measurableEmbedding.restrict_map,
      (frameEquiv_measurePreserving A₁ θ₁).map_eq]
  rw [hframe_res]

/-- Conditioning the polar-square sampling measure onto `sourceDomain a` recovers the area-uniform
Lebesgue probability measure `volume[|sourceDomain a ∩ annularWedge rNear A₁ θ₁ α RMax]`. -/
theorem cond_map_polarSqMap_eq_cond_volume {rNear RMax α a : ℝ}
    (hr₀ : 0 ≤ rNear) (hrR : rNear < RMax) (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    (Measure.map (polarSqMap A₁ θ₁)
        (volume.restrict (Set.Ioc (rNear ^ 2) (RMax ^ 2) ×ˢ Set.Icc (-α) α)))[|sourceDomain a] =
      volume[|sourceDomain a ∩ annularWedge rNear A₁ θ₁ α RMax] := by
  have hmeas_dom : MeasurableSet (sourceDomain a) := (isClosed_sourceDomain a).measurableSet
  have hmeas_ann : MeasurableSet (annularWedge rNear A₁ θ₁ α RMax) := by
    rw [annularWedge_def]
    refine (isClosed_bearingWedge A₁ θ₁ α).measurableSet.inter ?_
    exact (measurableSet_lt measurable_const (continuous_norm.comp
      (continuous_id.sub continuous_const)).measurable).inter
      (measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
        measurable_const)
  rw [map_polarSqMap_volume_eq hr₀ hrR hα₀ hα₁ A₁ θ₁]
  ext E hE
  rw [ProbabilityTheory.cond_apply hmeas_dom,
    ProbabilityTheory.cond_apply (hmeas_dom.inter hmeas_ann)]
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hmeas_dom,
    Measure.restrict_apply (hmeas_dom.inter hE)]
  have hinter₁ : sourceDomain a ∩ annularWedge rNear A₁ θ₁ α RMax =
      annularWedge rNear A₁ θ₁ α RMax ∩ sourceDomain a := Set.inter_comm _ _
  have hinter₂ : sourceDomain a ∩ E ∩ annularWedge rNear A₁ θ₁ α RMax =
      sourceDomain a ∩ annularWedge rNear A₁ θ₁ α RMax ∩ E := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  rw [hinter₁, hinter₂, ← hinter₁]
  have h2_ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top 2
  rw [ENNReal.mul_inv (Or.inl h2_ne) (Or.inl h2_top), mul_assoc,
    mul_left_comm (volume (sourceDomain a ∩ annularWedge rNear A₁ θ₁ α RMax))⁻¹ 2 _,
    ← mul_assoc (2 : ℝ≥0∞)⁻¹ 2 _, ENNReal.inv_mul_cancel h2_ne h2_top, one_mul]

/-- When `sourceDomain a ∩ annularWedge rNear A₁ θ₁ α RMax` has positive Lebesgue measure, the
rejection-sampled conditional distribution is a genuine probability measure. -/
theorem isProbabilityMeasure_cond_map_polarSqMap {rNear RMax α a : ℝ}
    (hr₀ : 0 ≤ rNear) (hrR : rNear < RMax) (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (hpos : 0 < volume (sourceDomain a ∩ annularWedge rNear A₁ θ₁ α RMax)) :
    IsProbabilityMeasure
      (Measure.map (polarSqMap A₁ θ₁)
        (volume.restrict (Set.Ioc (rNear ^ 2) (RMax ^ 2) ×ˢ Set.Icc (-α) α)))[|sourceDomain a] := by
  rw [cond_map_polarSqMap_eq_cond_volume hr₀ hrR hα₀ hα₁ A₁ θ₁]
  have hfin : volume (sourceDomain a ∩ annularWedge rNear A₁ θ₁ α RMax) ≠ ∞ :=
    ((measure_mono Set.inter_subset_left).trans_lt
      (isBounded_sourceDomain a).measure_lt_top).ne
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite hpos.ne' hfin

/-! ### 3. Sample-average approximation (SAA) and validation metrics -/

/-- Sample-average approximation `f̂_M` of mean mission completion time across `M` simulated
mission traces `traces : Fin M → MissionTrace`. -/
noncomputable def saaMeanTime (vM τM τT : ℝ) {M : ℕ} (traces : Fin M → MissionTrace) : ℝ :=
  (M : ℝ)⁻¹ * ∑ j : Fin M, (traces j).missionTime vM τM τT

/-- Unfolding equation for `saaMeanTime`. -/
theorem saaMeanTime_def (vM τM τT : ℝ) {M : ℕ} (traces : Fin M → MissionTrace) :
    saaMeanTime vM τM τT traces = (M : ℝ)⁻¹ * ∑ j : Fin M, (traces j).missionTime vM τM τT := by
  rfl

/-- Under `0 < vM`, `0 ≤ τM`, `0 ≤ τT`, `saaMeanTime vM τM τT traces` is nonnegative. -/
theorem saaMeanTime_nonneg {vM τM τT : ℝ} (hv : 0 < vM) (hτM : 0 ≤ τM) (hτT : 0 ≤ τT)
    {M : ℕ} (traces : Fin M → MissionTrace) :
    0 ≤ saaMeanTime vM τM τT traces := by
  rw [saaMeanTime_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ (traces j).missionTime_nonneg hv hτM hτT)

/-- Empirical success rate `p̂_succ = N⁻¹ ∑_j S_π(tr_j, G_j)` over `N` paired validation
missions and source positions. -/
noncomputable def empiricalSuccessRate (ρ : ℝ) {N : ℕ} (traces : Fin N → MissionTrace)
    (sources : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, successIndicator ρ (traces j) (sources j)

/-- Unfolding equation for `empiricalSuccessRate`. -/
theorem empiricalSuccessRate_def (ρ : ℝ) {N : ℕ} (traces : Fin N → MissionTrace)
    (sources : Fin N → EuclideanSpace ℝ (Fin 2)) :
    empiricalSuccessRate ρ traces sources =
      (N : ℝ)⁻¹ * ∑ j : Fin N, successIndicator ρ (traces j) (sources j) := by
  rfl

/-- Empirical success rate lies in `[0, 1]` whenever `0 < N`. -/
theorem empiricalSuccessRate_mem_Icc {ρ : ℝ} {N : ℕ} (hN : 0 < N)
    (traces : Fin N → MissionTrace) (sources : Fin N → EuclideanSpace ℝ (Fin 2)) :
    empiricalSuccessRate ρ traces sources ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empiricalSuccessRate_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le)
    (Finset.sum_nonneg fun j _ ↦ (successIndicator_mem_Icc ρ (traces j) (sources j)).1), ?_⟩
  have hsum : ∑ j : Fin N, successIndicator ρ (traces j) (sources j) ≤ N := by
    calc
      ∑ j : Fin N, successIndicator ρ (traces j) (sources j)
          ≤ ∑ _j : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ (successIndicator_mem_Icc ρ (traces j) (sources j)).2
      _ = N := by simp
  calc
    (N : ℝ)⁻¹ * ∑ j : Fin N, successIndicator ρ (traces j) (sources j)
        ≤ (N : ℝ)⁻¹ * N := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
    _ = 1 := inv_mul_cancel₀ hN_pos.ne'

/-- When `0 < N` and every mission terminates within `ρ` of its source, `empiricalSuccessRate`
equals `1`. -/
theorem empiricalSuccessRate_eq_one {ρ : ℝ} {N : ℕ} (hN : 0 < N)
    (traces : Fin N → MissionTrace) (sources : Fin N → EuclideanSpace ℝ (Fin 2))
    (hsuff : ∀ j : Fin N, ‖sources j - (traces j).terminalPoint‖ ≤ ρ) :
    empiricalSuccessRate ρ traces sources = 1 := by
  rw [empiricalSuccessRate_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ j : Fin N, successIndicator ρ (traces j) (sources j) = N := by
    calc
      ∑ j : Fin N, successIndicator ρ (traces j) (sources j) = ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ successIndicator_eq_one_iff.mpr (hsuff j)
      _ = N := by simp
  rw [hsum, inv_mul_cancel₀ hN_ne]

/-- Empirical direct-completion rate `p̂₂ = N⁻¹ ∑_j 1{K_j = 2}` (fraction of missions completed
without a third reading). -/
noncomputable def directCompletionRate {N : ℕ} (traces : Fin N → MissionTrace) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, if (traces j).numAttempts = 2 then (1 : ℝ) else 0

/-- Unfolding equation for `directCompletionRate`. -/
theorem directCompletionRate_def {N : ℕ} (traces : Fin N → MissionTrace) :
    directCompletionRate traces =
      (N : ℝ)⁻¹ * ∑ j : Fin N, if (traces j).numAttempts = 2 then (1 : ℝ) else 0 := by
  rfl

/-- `directCompletionRate traces` lies in `[0, 1]` whenever `0 < N`. -/
theorem directCompletionRate_mem_Icc {N : ℕ} (hN : 0 < N) (traces : Fin N → MissionTrace) :
    0 ≤ directCompletionRate traces ∧ directCompletionRate traces ≤ 1 := by
  rw [directCompletionRate_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> norm_num), ?_⟩
  have hsum : ∑ j : Fin N, (if (traces j).numAttempts = 2 then (1 : ℝ) else 0) ≤ N := by
    calc
      ∑ j : Fin N, (if (traces j).numAttempts = 2 then (1 : ℝ) else 0) ≤ ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      _ = N := by simp
  calc
    (N : ℝ)⁻¹ * ∑ j : Fin N, (if (traces j).numAttempts = 2 then (1 : ℝ) else 0)
        ≤ (N : ℝ)⁻¹ * N := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
    _ = 1 := inv_mul_cancel₀ hN_pos.ne'

/-- Sample mean `(N : ℝ)⁻¹ * ∑ j : Fin N, vals j`. -/
noncomputable def sampleMean {N : ℕ} (vals : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, vals j

/-- Unfolding equation for `sampleMean`. -/
theorem sampleMean_def {N : ℕ} (vals : Fin N → ℝ) :
    sampleMean vals = (N : ℝ)⁻¹ * ∑ j : Fin N, vals j := by
  rfl

/-- Bessel-corrected sample standard deviation `s_T = √((N - 1)⁻¹ ∑_j (T_j - T̄)²)` for `N ≥ 2`
(and `0` for `N < 2`, guarding division by zero). -/
noncomputable def sampleStdDev {N : ℕ} (vals : Fin N → ℝ) : ℝ :=
  if 2 ≤ N then
    Real.sqrt (((N : ℝ) - 1)⁻¹ * ∑ j : Fin N, (vals j - sampleMean vals) ^ 2)
  else 0

/-- Unfolding equation for `sampleStdDev`. -/
theorem sampleStdDev_def {N : ℕ} (vals : Fin N → ℝ) :
    sampleStdDev vals =
      if 2 ≤ N then
        Real.sqrt (((N : ℝ) - 1)⁻¹ * ∑ j : Fin N, (vals j - sampleMean vals) ^ 2)
      else 0 := by
  rfl

/-- `sampleStdDev vals` is always nonnegative. -/
theorem sampleStdDev_nonneg {N : ℕ} (vals : Fin N → ℝ) : 0 ≤ sampleStdDev vals := by
  rw [sampleStdDev_def]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Approximate 95% normal-theory confidence interval half-width `1.96 * s_T / √N`. -/
noncomputable def ci95HalfWidth {N : ℕ} (vals : Fin N → ℝ) : ℝ :=
  1.96 * sampleStdDev vals / Real.sqrt (N : ℝ)

/-- Unfolding equation for `ci95HalfWidth`. -/
theorem ci95HalfWidth_def {N : ℕ} (vals : Fin N → ℝ) :
    ci95HalfWidth vals = 1.96 * sampleStdDev vals / Real.sqrt (N : ℝ) := by
  rfl

/-- `ci95HalfWidth vals` is always nonnegative. -/
theorem ci95HalfWidth_nonneg {N : ℕ} (vals : Fin N → ℝ) : 0 ≤ ci95HalfWidth vals := by
  rw [ci95HalfWidth_def]
  exact div_nonneg (mul_nonneg (by norm_num) (sampleStdDev_nonneg vals)) (Real.sqrt_nonneg _)

/-! ### 4. Fixed-trajectory cost sensitivity -/

/-- Sample-mean path-length difference `M⁻¹ ∑_j (L(tr₁ j) - L(tr₂ j))` between two paired
trace families. -/
noncomputable def meanLengthDiff {M : ℕ} (tr₁ tr₂ : Fin M → MissionTrace) : ℝ :=
  (M : ℝ)⁻¹ * ∑ j : Fin M, ((tr₁ j).pathLength - (tr₂ j).pathLength)

/-- Unfolding equation for `meanLengthDiff`. -/
theorem meanLengthDiff_def {M : ℕ} (tr₁ tr₂ : Fin M → MissionTrace) :
    meanLengthDiff tr₁ tr₂ =
      (M : ℝ)⁻¹ * ∑ j : Fin M, ((tr₁ j).pathLength - (tr₂ j).pathLength) := by
  rfl

/-- Sample-mean additional-reading difference `M⁻¹ ∑_j ((K₁ j - 1) - (K₂ j - 1))` between two
paired trace families. -/
noncomputable def meanReadingDiff {M : ℕ} (tr₁ tr₂ : Fin M → MissionTrace) : ℝ :=
  (M : ℝ)⁻¹ *
    ∑ j : Fin M, (((tr₁ j).additionalReadings : ℝ) - ((tr₂ j).additionalReadings : ℝ))

/-- Unfolding equation for `meanReadingDiff`. -/
theorem meanReadingDiff_def {M : ℕ} (tr₁ tr₂ : Fin M → MissionTrace) :
    meanReadingDiff tr₁ tr₂ =
      (M : ℝ)⁻¹ *
        ∑ j : Fin M, (((tr₁ j).additionalReadings : ℝ) - ((tr₂ j).additionalReadings : ℝ)) := by
  rfl

/-- Exact affine cost-sensitivity decomposition of paired SAA completion-time difference
`f̂_M(tr₁) - f̂_M(tr₂) = ΔL̄ / vM + ΔK̄ * τM` (with terminal service time `τT` cancelling
identically for `0 < M`). -/
theorem saaMeanTime_sub_eq (vM τM τT : ℝ) {M : ℕ} (hM : 0 < M)
    (tr₁ tr₂ : Fin M → MissionTrace) :
    saaMeanTime vM τM τT tr₁ - saaMeanTime vM τM τT tr₂ =
      meanLengthDiff tr₁ tr₂ / vM + meanReadingDiff tr₁ tr₂ * τM := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [saaMeanTime_def, saaMeanTime_def, meanLengthDiff_def, meanReadingDiff_def]
  simp_rw [MissionTrace.missionTime_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin M,
      ((tr₁ j).pathLength / vM + τM * ((tr₁ j).additionalReadings : ℝ) + τT) -
        ((tr₂ j).pathLength / vM + τM * ((tr₂ j).additionalReadings : ℝ) + τT) =
      ((tr₁ j).pathLength - (tr₂ j).pathLength) * vM⁻¹ +
        (((tr₁ j).additionalReadings : ℝ) - ((tr₂ j).additionalReadings : ℝ)) * τM := by
    intro j
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]
  ring

/-- Speed-reading crossover equivalence: when `0 < M`, `0 < vM`, and `0 < meanReadingDiff tr₁ tr₂`,
the paired completion-time difference favors `tr₂` (`0 < f̂_M(tr₁) - f̂_M(tr₂)`) if and only if
`-ΔL̄ / ΔK̄ < vM * τM`. -/
theorem saaMeanTime_sub_pos_iff {vM τM τT : ℝ} {M : ℕ} (hM : 0 < M) (hv : 0 < vM)
    {tr₁ tr₂ : Fin M → MissionTrace} (hK : 0 < meanReadingDiff tr₁ tr₂) :
    0 < saaMeanTime vM τM τT tr₁ - saaMeanTime vM τM τT tr₂ ↔
      -meanLengthDiff tr₁ tr₂ / meanReadingDiff tr₁ tr₂ < vM * τM := by
  rw [saaMeanTime_sub_eq vM τM τT hM tr₁ tr₂]
  have h1 : 0 < meanLengthDiff tr₁ tr₂ / vM + meanReadingDiff tr₁ tr₂ * τM ↔
      -meanLengthDiff tr₁ tr₂ / vM < meanReadingDiff tr₁ tr₂ * τM := by
    rw [neg_div]
    constructor <;> intro h <;> linarith
  have h2 : -meanLengthDiff tr₁ tr₂ / vM < meanReadingDiff tr₁ tr₂ * τM ↔
      -meanLengthDiff tr₁ tr₂ / meanReadingDiff tr₁ tr₂ < vM * τM := by
    rw [div_lt_iff₀ hK, div_lt_iff₀ hv]
    constructor <;> intro h <;> linarith
  exact h1.trans h2

/-- Reference cost-sensitivity formula `ΔT̄(vM, τM) = -1.4589 / vM + 0.1540 * τM` comparing the
short point `(100, 20)` against the selected point `(106, -34)` on the 5000 saved paired
validation missions. -/
noncomputable def refSensitivityDiff (vM τM : ℝ) : ℝ :=
  -1.4589 / vM + 0.1540 * τM

/-- Unfolding equation for `refSensitivityDiff`. -/
theorem refSensitivityDiff_def (vM τM : ℝ) :
    refSensitivityDiff vM τM = -1.4589 / vM + 0.1540 * τM := by
  rfl

/-- For `0 < vM`, `refSensitivityDiff vM τM > 0` if and only if `14589 / 1540 < vM * τM`. -/
theorem refSensitivityDiff_pos_iff {vM τM : ℝ} (hv : 0 < vM) :
    0 < refSensitivityDiff vM τM ↔ (14589 : ℝ) / 1540 < vM * τM := by
  rw [refSensitivityDiff_def]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hv
    have h1 : vM * ((-1.4589 : ℝ) / vM + 0.1540 * τM) =
        -(14589 / 10000 : ℝ) + vM * (1540 / 10000 * τM) := by
      field_simp [hv.ne']
      ring
    linarith
  · intro h
    have hmul : 0 < -(14589 / 10000 : ℝ) + vM * (1540 / 10000 * τM) := by linarith
    have h2 : (-1.4589 : ℝ) / vM + 0.1540 * τM =
        (-(14589 / 10000 : ℝ) + vM * (1540 / 10000 * τM)) / vM := by
      field_simp [hv.ne']
      ring
    rw [h2]
    exact div_pos hmul hv

/-- Numerical crossover bounds `9.473 < 14589 / 1540 < 9.474` and reference evaluations
`0 < refSensitivityDiff 5 5` and `refSensitivityDiff 5 1 < 0` (`-0.13778`). -/
theorem refSensitivityDiff_benchmarks :
    (9.473 : ℝ) < 14589 / 1540 ∧ (14589 : ℝ) / 1540 < 9.474 ∧
      0 < refSensitivityDiff 5 5 ∧ refSensitivityDiff 5 1 = -0.13778 ∧
      refSensitivityDiff 5 1 < 0 := by
  rw [refSensitivityDiff_def, refSensitivityDiff_def]
  norm_num

/-! ### 5. Selection-objective ablation tie-breaking orders and separation -/

/-- Summary evaluation record of a grid candidate in the selection-objective ablation study,
recording sample mean completion time, sample mean travel distance, sample mean additional
readings, and first-bearing local coordinates `(u, v)`. -/
@[ext]
structure AblationCandidate where
  /-- Sample mean completion time `f̂_M`. -/
  meanTime : ℝ
  /-- Sample mean total path length `L̄`. -/
  meanTravel : ℝ
  /-- Sample mean number of additional readings `K̄ - 1`. -/
  meanReadings : ℝ
  /-- First-bearing longitudinal coordinate `u`. -/
  uCoord : ℝ
  /-- First-bearing lateral coordinate `v`. -/
  vCoord : ℝ

/-- Lexicographic key `(meanTime, meanTravel, meanReadings, uCoord, vCoord)` for the
time-objective ranking. -/
def AblationCandidate.timeKey (c : AblationCandidate) :
    ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (c.meanTime, toLex (c.meanTravel, toLex (c.meanReadings, toLex (c.uCoord, c.vCoord))))

/-- Lexicographic key `(meanTravel, meanReadings, uCoord, vCoord)` for the travel-first
ranking (travel ties use fewer readings, remaining ties use `(u, v)`). -/
def AblationCandidate.travelKey (c : AblationCandidate) :
    ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (c.meanTravel, toLex (c.meanReadings, toLex (c.uCoord, c.vCoord)))

/-- Lexicographic key `(meanReadings, meanTravel, uCoord, vCoord)` for the reading-first
ranking (reading-count ties use lower travel, remaining ties use `(u, v)`). -/
def AblationCandidate.readingKey (c : AblationCandidate) :
    ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (c.meanReadings, toLex (c.meanTravel, toLex (c.uCoord, c.vCoord)))

/-- Wrapper equipping `AblationCandidate` with the time-objective lexicographic linear order on
`(meanTime, meanTravel, meanReadings, uCoord, vCoord)`. -/
@[ext]
structure TimeObjCand where
  /-- Underlying ablation candidate. -/
  val : AblationCandidate

/-- Lexicographic key `(meanTime, meanTravel, meanReadings, uCoord, vCoord)` on `TimeObjCand`. -/
def TimeObjCand.key (c : TimeObjCand) :
    ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  c.val.timeKey

noncomputable instance : LinearOrder TimeObjCand :=
  LinearOrder.lift' TimeObjCand.key fun a b h ↦ by
    ext <;> simp_all [TimeObjCand.key, AblationCandidate.timeKey]

/-- Characterization of `≤` for `TimeObjCand` in terms of `AblationCandidate.timeKey`. -/
@[simp, grind =]
theorem TimeObjCand.le_iff {a b : TimeObjCand} :
    a ≤ b ↔ a.val.timeKey ≤ b.val.timeKey := by
  rfl

/-- Characterization of `<` for `TimeObjCand` in terms of `AblationCandidate.timeKey`. -/
@[simp, grind =]
theorem TimeObjCand.lt_iff {a b : TimeObjCand} :
    a < b ↔ a.val.timeKey < b.val.timeKey := by
  rfl

/-- Wrapper equipping `AblationCandidate` with the travel-first lexicographic linear order on
`(meanTravel, meanReadings, uCoord, vCoord)`, using `meanTime` only as a final tie-breaker after
`(u, v)` so the order is antisymmetric on the full candidate record. -/
@[ext]
structure TravelObjCand where
  /-- Underlying ablation candidate. -/
  val : AblationCandidate

/-- Full lexicographic key `(meanTravel, meanReadings, uCoord, vCoord, meanTime)` on
`TravelObjCand`. -/
def TravelObjCand.key (c : TravelObjCand) :
    ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (c.val.meanTravel, toLex (c.val.meanReadings,
    toLex (c.val.uCoord, toLex (c.val.vCoord, c.val.meanTime))))

noncomputable instance : LinearOrder TravelObjCand :=
  LinearOrder.lift' TravelObjCand.key fun a b h ↦ by
    ext <;> simp_all [TravelObjCand.key]

/-- Characterization of `≤` for `TravelObjCand` in terms of `TravelObjCand.key`. -/
@[simp, grind =]
theorem TravelObjCand.le_iff {a b : TravelObjCand} :
    a ≤ b ↔ a.key ≤ b.key := by
  rfl

/-- Characterization of `<` for `TravelObjCand` in terms of `TravelObjCand.key`. -/
@[simp, grind =]
theorem TravelObjCand.lt_iff {a b : TravelObjCand} :
    a < b ↔ a.key < b.key := by
  rfl

/-- Strict comparison on `TravelObjCand` when `(meanTravel, meanReadings, uCoord, vCoord)`
differs. -/
theorem TravelObjCand.lt_of_key_lt {a b : TravelObjCand}
    (h : a.val.travelKey < b.val.travelKey) : a < b := by
  rw [TravelObjCand.lt_iff]
  rcases Prod.Lex.toLex_lt_toLex.mp h with h1 | ⟨h1eq, h2⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h1)
  · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h1eq, ?_⟩)
    rcases Prod.Lex.toLex_lt_toLex.mp h2 with h21 | ⟨h21eq, h3⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h21)
    · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h21eq, ?_⟩)
      rcases Prod.Lex.toLex_lt_toLex.mp h3 with h31 | ⟨h31eq, h4⟩
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h31)
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h31eq, Prod.Lex.toLex_lt_toLex.mpr (Or.inl h4)⟩)

/-- Wrapper equipping `AblationCandidate` with the reading-first lexicographic linear order on
`(meanReadings, meanTravel, uCoord, vCoord)`, using `meanTime` only as a final tie-breaker after
`(u, v)` so the order is antisymmetric on the full candidate record. -/
@[ext]
structure ReadingObjCand where
  /-- Underlying ablation candidate. -/
  val : AblationCandidate

/-- Full lexicographic key `(meanReadings, meanTravel, uCoord, vCoord, meanTime)` on
`ReadingObjCand`. -/
def ReadingObjCand.key (c : ReadingObjCand) :
    ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (c.val.meanReadings, toLex (c.val.meanTravel,
    toLex (c.val.uCoord, toLex (c.val.vCoord, c.val.meanTime))))

noncomputable instance : LinearOrder ReadingObjCand :=
  LinearOrder.lift' ReadingObjCand.key fun a b h ↦ by
    ext <;> simp_all [ReadingObjCand.key]

/-- Characterization of `≤` for `ReadingObjCand` in terms of `ReadingObjCand.key`. -/
@[simp, grind =]
theorem ReadingObjCand.le_iff {a b : ReadingObjCand} :
    a ≤ b ↔ a.key ≤ b.key := by
  rfl

/-- Characterization of `<` for `ReadingObjCand` in terms of `ReadingObjCand.key`. -/
@[simp, grind =]
theorem ReadingObjCand.lt_iff {a b : ReadingObjCand} :
    a < b ↔ a.key < b.key := by
  rfl

/-- Strict comparison on `ReadingObjCand` when `(meanReadings, meanTravel, uCoord, vCoord)`
differs. -/
theorem ReadingObjCand.lt_of_key_lt {a b : ReadingObjCand}
    (h : a.val.readingKey < b.val.readingKey) : a < b := by
  rw [ReadingObjCand.lt_iff]
  rcases Prod.Lex.toLex_lt_toLex.mp h with h1 | ⟨h1eq, h2⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h1)
  · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h1eq, ?_⟩)
    rcases Prod.Lex.toLex_lt_toLex.mp h2 with h21 | ⟨h21eq, h3⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h21)
    · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h21eq, ?_⟩)
      rcases Prod.Lex.toLex_lt_toLex.mp h3 with h31 | ⟨h31eq, h4⟩
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h31)
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h31eq, Prod.Lex.toLex_lt_toLex.mpr (Or.inl h4)⟩)

/-- Construct an `AblationCandidate` directly from a common scenario sample of `M` mission traces
and first-bearing local coordinates `(u, v)`. -/
noncomputable def AblationCandidate.ofTraces (vM τM τT : ℝ) {M : ℕ}
    (traces : Fin M → MissionTrace) (u v : ℝ) : AblationCandidate where
  meanTime := saaMeanTime vM τM τT traces
  meanTravel := (M : ℝ)⁻¹ * ∑ j : Fin M, (traces j).pathLength
  meanReadings := (M : ℝ)⁻¹ * ∑ j : Fin M, ((traces j).additionalReadings : ℝ)
  uCoord := u
  vCoord := v

private lemma fromLocalCoords_ne {A : EuclideanSpace ℝ (Fin 2)} {θ u₁ v₁ u₂ v₂ : ℝ}
    (h : u₁ ≠ u₂ ∨ v₁ ≠ v₂) :
    fromLocalCoords A θ u₁ v₁ ≠ fromLocalCoords A θ u₂ v₂ := by
  intro heq
  rcases h with hu | hv
  · exact hu (by simpa using congrArg (localCoordS A θ) heq)
  · exact hv (by simpa using congrArg (localCoordT A θ) heq)

private lemma norm_fromLocalCoords_sub_eq {A : EuclideanSpace ℝ (Fin 2)}
    {θ u₁ v₁ u₂ v₂ d : ℝ} (hd : 0 ≤ d) (hsq : (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 = d ^ 2) :
    ‖fromLocalCoords A θ u₁ v₁ - fromLocalCoords A θ u₂ v₂‖ = d := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_fromLocalCoords_sub_fromLocalCoords_sq, hsq,
    Real.sqrt_sq hd]

/-- Explicit mission-trace separation theorem for the selection-objective ablation: for any initial
sensor frame `(A₁, θ₁)` under the benchmark parameters `vM = 5`, `τM = 5`, `τT = 5` and `ρ = 20`,
there exist two distinct target sources `G : Fin 2 → EuclideanSpace ℝ (Fin 2)` and three valid
`MissionTrace` families on a common 2-scenario sample (`M = 2`) for coarse-grid candidates
`(80, -60)`, `(80, 0)`, and `(160, 120)` — each starting at `A₁`, visiting its own candidate point
`fromLocalCoords A₁ θ₁ u v` as the second observation `A₂` (`1 ≤ additionalReadings`), visiting
pairwise distinct observation points (`allPoints.Nodup`), and succeeding within `ρ = 20` on both
scenarios — such that:
- `candTime` strictly minimizes `TimeObjCand` (and `saaMeanTime`);
- `candTravel` strictly minimizes `TravelObjCand` (lowest mean travel);
- `candRead` strictly minimizes `ReadingObjCand` (fewest mean additional readings);
and both `candTravel` and `candRead` have strictly higher `saaMeanTime` than `candTime`. -/
theorem exists_ablation_time_strictly_better
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    ∃ (G : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (trTime trTravel trRead : Fin 2 → MissionTrace)
      (candTime candTravel candRead : AblationCandidate),
      G 0 ≠ G 1 ∧
      candTime = AblationCandidate.ofTraces 5 5 5 trTime 80 (-60) ∧
      candTravel = AblationCandidate.ofTraces 5 5 5 trTravel 80 0 ∧
      candRead = AblationCandidate.ofTraces 5 5 5 trRead 160 120 ∧
      (∀ j, (trTime j).initialPoint = A₁ ∧
        (trTime j).subsequentPoints.head? = some (fromLocalCoords A₁ θ₁ 80 (-60)) ∧
        1 ≤ (trTime j).additionalReadings ∧
        (trTime j).allPoints.Nodup ∧
        successIndicator 20 (trTime j) (G j) = 1) ∧
      (∀ j, (trTravel j).initialPoint = A₁ ∧
        (trTravel j).subsequentPoints.head? = some (fromLocalCoords A₁ θ₁ 80 0) ∧
        1 ≤ (trTravel j).additionalReadings ∧
        (trTravel j).allPoints.Nodup ∧
        successIndicator 20 (trTravel j) (G j) = 1) ∧
      (∀ j, (trRead j).initialPoint = A₁ ∧
        (trRead j).subsequentPoints.head? = some (fromLocalCoords A₁ θ₁ 160 120) ∧
        1 ≤ (trRead j).additionalReadings ∧
        (trRead j).allPoints.Nodup ∧
        successIndicator 20 (trRead j) (G j) = 1) ∧
      (⟨candTime⟩ : TimeObjCand) < ⟨candTravel⟩ ∧
      (⟨candTime⟩ : TimeObjCand) < ⟨candRead⟩ ∧
      (⟨candTravel⟩ : TravelObjCand) < ⟨candTime⟩ ∧
      (⟨candTravel⟩ : TravelObjCand) < ⟨candRead⟩ ∧
      (⟨candRead⟩ : ReadingObjCand) < ⟨candTime⟩ ∧
      (⟨candRead⟩ : ReadingObjCand) < ⟨candTravel⟩ ∧
      saaMeanTime 5 5 5 trTime < saaMeanTime 5 5 5 trTravel ∧
      saaMeanTime 5 5 5 trTime < saaMeanTime 5 5 5 trRead := by
  let qTime := fromLocalCoords A₁ θ₁ 80 (-60)
  let pTime₃ := fromLocalCoords A₁ θ₁ 128 (-24)
  let qTravel := fromLocalCoords A₁ θ₁ 80 0
  let pTravel₃ := fromLocalCoords A₁ θ₁ 120 42
  let qRead := fromLocalCoords A₁ θ₁ 160 120
  let C := fromLocalCoords A₁ θ₁ 160 0
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![C, fromLocalCoords A₁ θ₁ 160 5]
  let trTime : Fin 2 → MissionTrace :=
    ![⟨A₁, [qTime], C⟩, ⟨A₁, [qTime, pTime₃], C⟩]
  let trTravel : Fin 2 → MissionTrace :=
    fun _ ↦ ⟨A₁, [qTravel, pTravel₃], C⟩
  let trRead : Fin 2 → MissionTrace :=
    fun _ ↦ ⟨A₁, [qRead], C⟩
  let candTime := AblationCandidate.ofTraces 5 5 5 trTime 80 (-60)
  let candTravel := AblationCandidate.ofTraces 5 5 5 trTravel 80 0
  let candRead := AblationCandidate.ofTraces 5 5 5 trRead 160 120
  have hA₁ : A₁ = fromLocalCoords A₁ θ₁ 0 0 := (fromLocalCoords_zero_zero A₁ θ₁).symm
  have hd_qTime_A₁ : ‖qTime - A₁‖ = 100 := by
    rw [hA₁]; exact norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
  have hd_C_qTime : ‖C - qTime‖ = 100 :=
    norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
  have hd_pTime₃_qTime : ‖pTime₃ - qTime‖ = 60 :=
    norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
  have hd_C_pTime₃ : ‖C - pTime₃‖ = 40 :=
    norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
  have hd_qTravel_A₁ : ‖qTravel - A₁‖ = 80 := by
    rw [hA₁]; exact norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
  have hd_pTravel₃_qTravel : ‖pTravel₃ - qTravel‖ = 58 :=
    norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
  have hd_C_pTravel₃ : ‖C - pTravel₃‖ = 58 :=
    norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
  have hd_qRead_A₁ : ‖qRead - A₁‖ = 200 := by
    rw [hA₁]; exact norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
  have hd_C_qRead : ‖C - qRead‖ = 120 :=
    norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
  have hsucc : ∀ j : Fin 2, ‖G j - C‖ ≤ 20 := by
    intro j
    fin_cases j
    · simp [G]
    · have hd5 : ‖fromLocalCoords A₁ θ₁ 160 5 - C‖ = 5 :=
        norm_fromLocalCoords_sub_eq (by norm_num) (by norm_num)
      simpa [G, hd5] using (by norm_num : (5 : ℝ) ≤ 20)
  have hlen_time : ∀ j, (trTime j).pathLength = 200 := by
    intro j
    fin_cases j
    · simp [trTime, MissionTrace.pathLength_def, MissionTrace.lastPoint_def,
        MissionTrace.allPoints_def, hd_qTime_A₁, hd_C_qTime]
      norm_num
    · simp [trTime, MissionTrace.pathLength_def, MissionTrace.lastPoint_def,
        MissionTrace.allPoints_def, hd_qTime_A₁, hd_pTime₃_qTime, hd_C_pTime₃]
      norm_num
  have hlen_travel : ∀ j, (trTravel j).pathLength = 196 := fun _ ↦ by
    simp [trTravel, MissionTrace.pathLength_def, MissionTrace.lastPoint_def,
      MissionTrace.allPoints_def, hd_qTravel_A₁, hd_pTravel₃_qTravel, hd_C_pTravel₃]
    norm_num
  have hlen_read : ∀ j, (trRead j).pathLength = 320 := fun _ ↦ by
    simp [trRead, MissionTrace.pathLength_def, MissionTrace.lastPoint_def,
      MissionTrace.allPoints_def, hd_qRead_A₁, hd_C_qRead]
    norm_num
  have hread_time0 : (trTime 0).additionalReadings = 1 := rfl
  have hread_time1 : (trTime 1).additionalReadings = 2 := rfl
  have hread_travel : ∀ j, (trTravel j).additionalReadings = 2 := fun _ ↦ rfl
  have hread_read : ∀ j, (trRead j).additionalReadings = 1 := fun _ ↦ rfl
  have hsaa_time : saaMeanTime 5 5 5 trTime = 105 / 2 := by
    rw [saaMeanTime_def, Fin.sum_univ_two]
    simp [MissionTrace.missionTime_def, hlen_time, hread_time0, hread_time1]
    norm_num
  have hsaa_travel : saaMeanTime 5 5 5 trTravel = 271 / 5 := by
    rw [saaMeanTime_def, Fin.sum_univ_two]
    simp [MissionTrace.missionTime_def, hlen_travel, hread_travel]
    norm_num
  have hsaa_read : saaMeanTime 5 5 5 trRead = 74 := by
    rw [saaMeanTime_def, Fin.sum_univ_two]
    simp [MissionTrace.missionTime_def, hlen_read, hread_read]
    norm_num
  have htrav_time : candTime.meanTravel = 200 := by
    simp [candTime, AblationCandidate.ofTraces, Fin.sum_univ_two, hlen_time]
  have htrav_travel : candTravel.meanTravel = 196 := by
    simp [candTravel, AblationCandidate.ofTraces, Fin.sum_univ_two, hlen_travel]
  have htrav_read : candRead.meanTravel = 320 := by
    simp [candRead, AblationCandidate.ofTraces, Fin.sum_univ_two, hlen_read]
  have hrc_time : candTime.meanReadings = 3 / 2 := by
    simp [candTime, AblationCandidate.ofTraces, Fin.sum_univ_two, hread_time0, hread_time1]
    norm_num
  have hrc_travel : candTravel.meanReadings = 2 := by
    simp [candTravel, AblationCandidate.ofTraces, Fin.sum_univ_two, hread_travel]
  have hrc_read : candRead.meanReadings = 1 := by
    simp [candRead, AblationCandidate.ofTraces, Fin.sum_univ_two, hread_read]
  have hmt_time : candTime.meanTime = 105 / 2 := hsaa_time
  have hmt_travel : candTravel.meanTime = 271 / 5 := hsaa_travel
  have hmt_read : candRead.meanTime = 74 := hsaa_read
  refine ⟨G, trTime, trTravel, trRead, candTime, candTravel, candRead,
    fromLocalCoords_ne (Or.inr (by norm_num)), rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hne1 : A₁ ≠ qTime := hA₁ ▸ fromLocalCoords_ne (Or.inl (by norm_num))
    have hne2 : A₁ ≠ pTime₃ := hA₁ ▸ fromLocalCoords_ne (Or.inl (by norm_num))
    have hne3 : qTime ≠ pTime₃ := fromLocalCoords_ne (Or.inl (by norm_num))
    fin_cases j
    · refine ⟨rfl, rfl, le_rfl, ?_, successIndicator_eq_one_iff.mpr (hsucc 0)⟩
      simp [trTime, MissionTrace.allPoints_def, hne1]
    · refine ⟨rfl, rfl, Nat.le_succ 1, ?_, successIndicator_eq_one_iff.mpr (hsucc 1)⟩
      simp [trTime, MissionTrace.allPoints_def, hne1, hne2, hne3]
  · intro j
    have hne1 : A₁ ≠ qTravel := hA₁ ▸ fromLocalCoords_ne (Or.inl (by norm_num))
    have hne2 : A₁ ≠ pTravel₃ := hA₁ ▸ fromLocalCoords_ne (Or.inl (by norm_num))
    have hne3 : qTravel ≠ pTravel₃ := fromLocalCoords_ne (Or.inl (by norm_num))
    refine ⟨rfl, rfl, Nat.le_succ 1, ?_, successIndicator_eq_one_iff.mpr (hsucc j)⟩
    simp [trTravel, MissionTrace.allPoints_def, hne1, hne2, hne3]
  · intro j
    have hne1 : A₁ ≠ qRead := hA₁ ▸ fromLocalCoords_ne (Or.inl (by norm_num))
    refine ⟨rfl, rfl, le_rfl, ?_, successIndicator_eq_one_iff.mpr (hsucc j)⟩
    simp [trRead, MissionTrace.allPoints_def, hne1]
  · rw [TimeObjCand.lt_iff]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by linarith))
  · rw [TimeObjCand.lt_iff]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by linarith))
  · refine TravelObjCand.lt_of_key_lt ?_
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by linarith))
  · refine TravelObjCand.lt_of_key_lt ?_
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by linarith))
  · refine ReadingObjCand.lt_of_key_lt ?_
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by linarith))
  · refine ReadingObjCand.lt_of_key_lt ?_
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by linarith))
  · linarith
  · linarith

end BearingLocalization

end
