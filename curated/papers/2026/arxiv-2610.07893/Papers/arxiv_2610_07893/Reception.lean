module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ao Xiao, Fangfang Zhou, and Qiteng Guo, "Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees", arXiv:2610.07893v1, https://arxiv.org/abs/2610.07893.
Original paper copyright (c) 2026 Ao Xiao, Fangfang Zhou, and Qiteng Guo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_07893.Defs

/-!
# Reliable Reception Region and Three-Disk Safe Reduction

Conditional reception regions after a first normal bearing observation, the complete-sector
relaxation, the exact three-disk safe reduction, the equivalent two-inequality local coordinate
filter, and two-stage coarse-and-refined integer grid candidate generation for
Ao Xiao, Fangfang Zhou, and Qiteng Guo, *Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees* (`arXiv:2610.07893v1`, Section III and Section IV-B).

## Main declarations

- **First-observation possible source set and exact conditional reception region**:
  - `BearingLocalization.priorSourceSet`, `BearingLocalization.mem_priorSourceSet_iff`,
    `BearingLocalization.isBounded_priorSourceSet`,
    `BearingLocalization.mem_priorSourceSet_of_observe_normal`.
  - `BearingLocalization.exactRecvRegion`, `BearingLocalization.mem_exactRecvRegion_iff`,
    `BearingLocalization.isClosed_exactRecvRegion`,
    `BearingLocalization.convex_exactRecvRegion`,
    `BearingLocalization.mem_exactRecvRegion_iff_forall_usable`.
- **Enlarged complete sector, three-disk safe region, and two-inequality filter**:
  - `BearingLocalization.enlargedSector`, `BearingLocalization.mem_enlargedSector_iff`,
    `BearingLocalization.enlargedSector_eq_bearingWedge_inter_closedBall`,
    `BearingLocalization.priorSourceSet_subset_enlargedSector`,
    `BearingLocalization.isClosed_enlargedSector`, `BearingLocalization.convex_enlargedSector`,
    `BearingLocalization.isBounded_enlargedSector`.
  - `BearingLocalization.threeDiskSafeRegion`, `BearingLocalization.mem_threeDiskSafeRegion_iff`,
    `BearingLocalization.isClosed_threeDiskSafeRegion`,
    `BearingLocalization.convex_threeDiskSafeRegion`,
    `BearingLocalization.isBounded_threeDiskSafeRegion`,
    `BearingLocalization.self_mem_threeDiskSafeRegion`.
  - `BearingLocalization.norm_fromLocalCoords_sub_sectorPoint_sq`,
    `BearingLocalization.isLeast_angularProjection`.
  - `BearingLocalization.twoIneqFilter`, `BearingLocalization.twoIneqFilter_iff`,
    `BearingLocalization.u_nonneg_of_twoIneqFilter`,
    `BearingLocalization.fromLocalCoords_mem_threeDiskSafeRegion_iff_twoIneqFilter`,
    `BearingLocalization.mem_threeDiskSafeRegion_iff_twoIneqFilter`.
  - `BearingLocalization.iInter_enlargedSector_eq_threeDiskSafeRegion`,
    `BearingLocalization.threeDiskSafeRegion_subset_exactRecvRegion`,
    `BearingLocalization.usable_observe_of_mem_threeDiskSafeRegion`,
    `BearingLocalization.usable_observe_of_mem_priorSourceSet`.
- **Coarse and two-stage refined candidate grid filtering**:
  - `BearingLocalization.localGridEmbedding`,
    `BearingLocalization.coarseLocalGrid`, `BearingLocalization.zero_mem_coarseLocalGrid`,
    `BearingLocalization.coarseLocalGrid_nonempty`.
  - `BearingLocalization.refinementNeighborhood`,
    `BearingLocalization.mem_refinementNeighborhood_self`,
    `BearingLocalization.mem_refinementNeighborhood_reflect`,
    `BearingLocalization.card_refinementNeighborhood_le`,
    `BearingLocalization.card_refinementNeighborhood_eq_882`.
  - `BearingLocalization.filteredRefinementGrid`,
    `BearingLocalization.candidatePointsFromGrid`,
    `BearingLocalization.self_mem_candidatePointsFromGrid`,
    `BearingLocalization.candidatePointsFromGrid_nonempty`,
    `BearingLocalization.candidatePointsFromGrid_subset_threeDiskSafeRegion`,
    `BearingLocalization.usable_observe_of_mem_candidatePointsFromGrid`.

## Source correspondence

- `main.tex` (`arXiv:2610.07893v1`), Section III-A
  (`lines 106–121`):
  - Possible source set $\mathcal{F}_1$ after the first normal observation:
    `BearingLocalization.priorSourceSet`, `BearingLocalization.isBounded_priorSourceSet`,
    `BearingLocalization.mem_priorSourceSet_of_observe_normal`.
  - Exact conditional reception region $\mathcal{C}_{\mathrm{recv}}$, closedness, convexity, and
    iff characterization of guaranteed usable reception (, `lines 113–121`):
    `BearingLocalization.exactRecvRegion`, `BearingLocalization.isClosed_exactRecvRegion`,
    `BearingLocalization.convex_exactRecvRegion`,
    `BearingLocalization.mem_exactRecvRegion_iff_forall_usable`.
- Section III-B (`lines 122–167`):
  - Complete sector relaxation $\widetilde{\mathcal{F}}_1$ (`lines 123–128`):
    `BearingLocalization.enlargedSector`,
    `BearingLocalization.enlargedSector_eq_bearingWedge_inter_closedBall`,
    `BearingLocalization.priorSourceSet_subset_enlargedSector`.
  - Three-disk safe region $\mathcal{C}_{\mathrm{safe}}$, exact equality with the sector
    intersection, and conservative inclusion $\mathcal{C}_{\mathrm{safe}} \subseteq
    \mathcal{C}_{\mathrm{recv}}$ (, , `lines 130–156`):
    `BearingLocalization.threeDiskSafeRegion`,
    `BearingLocalization.norm_fromLocalCoords_sub_sectorPoint_sq`,
    `BearingLocalization.isLeast_angularProjection`,
    `BearingLocalization.iInter_enlargedSector_eq_threeDiskSafeRegion`,
    `BearingLocalization.threeDiskSafeRegion_subset_exactRecvRegion`,
    `BearingLocalization.usable_observe_of_mem_threeDiskSafeRegion`,
    `BearingLocalization.usable_observe_of_mem_priorSourceSet`.
  - Equivalent two-inequality local coordinate filter (, `lines 158–166`):
    `BearingLocalization.twoIneqFilter`, `BearingLocalization.u_nonneg_of_twoIneqFilter`,
    `BearingLocalization.fromLocalCoords_mem_threeDiskSafeRegion_iff_twoIneqFilter`,
    `BearingLocalization.mem_threeDiskSafeRegion_iff_twoIneqFilter`.
- Section IV-B (`line 209`):
  - Two-stage `20` m coarse and `2` m symmetric refined local `(u, v)` candidate grids filtered by
    :
    `BearingLocalization.coarseLocalGrid`, `BearingLocalization.refinementNeighborhood`,
    `BearingLocalization.filteredRefinementGrid`,
    `BearingLocalization.candidatePointsFromGrid`,
    `BearingLocalization.candidatePointsFromGrid_subset_threeDiskSafeRegion`.

## Formalization Notes

None.
-/

public section

namespace BearingLocalization

/-! ### 1. First-observation possible source set and exact conditional reception region -/

/-- Set `ℱ₁ = 𝒟 ∩ W₁ ∩ {G | rNear < ‖G - A₁‖ ≤ RMax}` of possible source locations consistent
with the circular source domain and a first normal bearing reading `(A₁, θ₁)`. -/
noncomputable def priorSourceSet (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  sourceDomain a ∩ bearingWedge A₁ θ₁ α ∩ {G | rNear < ‖G - A₁‖ ∧ ‖G - A₁‖ ≤ RMax}

/-- Unfolding equation for `priorSourceSet`. -/
theorem priorSourceSet_def (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ) :
    priorSourceSet a rNear A₁ θ₁ α RMax =
      sourceDomain a ∩ bearingWedge A₁ θ₁ α ∩ {G | rNear < ‖G - A₁‖ ∧ ‖G - A₁‖ ≤ RMax} := by
  rfl

/-- Membership characterization for `priorSourceSet`. -/
@[simp, grind =]
theorem mem_priorSourceSet_iff {a rNear : ℝ} {A₁ : EuclideanSpace ℝ (Fin 2)}
    {θ₁ α RMax : ℝ} {G : EuclideanSpace ℝ (Fin 2)} :
    G ∈ priorSourceSet a rNear A₁ θ₁ α RMax ↔
      G ∈ sourceDomain a ∧ G ∈ bearingWedge A₁ θ₁ α ∧
        rNear < ‖G - A₁‖ ∧ ‖G - A₁‖ ≤ RMax := by
  simp only [priorSourceSet_def, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

/-- The possible source set `priorSourceSet a rNear A₁ θ₁ α RMax` is metrically bounded in `ℝ²`. -/
theorem isBounded_priorSourceSet (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) :
    Bornology.IsBounded (priorSourceSet a rNear A₁ θ₁ α RMax) := by
  refine (isBounded_sourceDomain a).subset ?_
  intro G hG
  exact (mem_priorSourceSet_iff.mp hG).1

/-- Soundness of the first normal reading: if `G ∈ sourceDomain a`, `R ∈ [RMin, RMax]`,
`|ε₁| ≤ α` (`0 < α < π / 2`), `0 ≤ rNear`, and `observe rNear R G A₁ ε₁ = .normal θ₁`, then
`G ∈ priorSourceSet a rNear A₁ θ₁ α RMax` and `max RMin ‖G - A₁‖ ≤ R`. -/
theorem mem_priorSourceSet_of_observe_normal {a rNear R RMin RMax : ℝ}
    {G A₁ : EuclideanSpace ℝ (Fin 2)} {ε₁ θ₁ α : ℝ}
    (hG : G ∈ sourceDomain a) (hR : R ∈ Set.Icc RMin RMax) (hε₁ : |ε₁| ≤ α)
    (hrNear : 0 ≤ rNear) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    (hobs : observe rNear R G A₁ ε₁ = .normal θ₁) :
    G ∈ priorSourceSet a rNear A₁ θ₁ α RMax ∧ max RMin ‖G - A₁‖ ≤ R := by
  obtain ⟨hr, hGA₁, hW, -⟩ := observe_normal_spec hobs hrNear hε₁ hα₀ hα
  exact ⟨mem_priorSourceSet_iff.mpr ⟨hG, hW, hr, hGA₁.trans hR.2⟩, max_le hR.1 hGA₁⟩

/-- Exact conditional reception region
`𝒞_recv = ⋂ G ∈ priorSourceSet a rNear A₁ θ₁ α RMax, closedBall G (max RMin ‖G - A₁‖)`
guaranteeing usable feedback at the next observation point. -/
noncomputable def exactRecvRegion (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin RMax α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ G ∈ priorSourceSet a rNear A₁ θ₁ α RMax, Metric.closedBall G (max RMin ‖G - A₁‖)

/-- Unfolding equation for `exactRecvRegion`. -/
theorem exactRecvRegion_def (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin RMax α : ℝ) :
    exactRecvRegion a rNear A₁ θ₁ RMin RMax α =
      ⋂ G ∈ priorSourceSet a rNear A₁ θ₁ α RMax, Metric.closedBall G (max RMin ‖G - A₁‖) := by
  rfl

/-- Membership characterization for `exactRecvRegion`. -/
@[simp, grind =]
theorem mem_exactRecvRegion_iff {a rNear : ℝ} {A₁ : EuclideanSpace ℝ (Fin 2)}
    {θ₁ RMin RMax α : ℝ} {A₂ : EuclideanSpace ℝ (Fin 2)} :
    A₂ ∈ exactRecvRegion a rNear A₁ θ₁ RMin RMax α ↔
      ∀ G ∈ priorSourceSet a rNear A₁ θ₁ α RMax, ‖A₂ - G‖ ≤ max RMin ‖G - A₁‖ := by
  simp only [exactRecvRegion_def, Set.mem_iInter, Metric.mem_closedBall, dist_eq_norm]

/-- The exact conditional reception region `exactRecvRegion` is closed in `ℝ²`. -/
theorem isClosed_exactRecvRegion (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin RMax α : ℝ) :
    IsClosed (exactRecvRegion a rNear A₁ θ₁ RMin RMax α) := by
  rw [exactRecvRegion_def]
  exact isClosed_biInter fun G _ ↦ Metric.isClosed_closedBall

/-- The exact conditional reception region `exactRecvRegion` is convex in `ℝ²`. -/
theorem convex_exactRecvRegion (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin RMax α : ℝ) :
    Convex ℝ (exactRecvRegion a rNear A₁ θ₁ RMin RMax α) := by
  rw [exactRecvRegion_def]
  exact convex_iInter fun G ↦ convex_iInter fun _ ↦ convex_closedBall G (max RMin ‖G - A₁‖)

/-- Exactness characterization of `exactRecvRegion` (for `RMin ≤ RMax`): a next sensor location
`A₂` lies in `exactRecvRegion a rNear A₁ θ₁ RMin RMax α` if and only if `observe rNear R G A₂ ε`
is usable for every compatible source `G ∈ priorSourceSet`, compatible reception radius
`R ∈ [RMin, RMax]` with `‖G - A₁‖ ≤ R`, and angular error `ε`. -/
theorem mem_exactRecvRegion_iff_forall_usable {a rNear : ℝ}
    {A₁ A₂ : EuclideanSpace ℝ (Fin 2)} {θ₁ RMin RMax α : ℝ} (hR : RMin ≤ RMax) :
    A₂ ∈ exactRecvRegion a rNear A₁ θ₁ RMin RMax α ↔
      ∀ G ∈ priorSourceSet a rNear A₁ θ₁ α RMax, ∀ R ∈ Set.Icc RMin RMax,
        ‖G - A₁‖ ≤ R → ∀ ε, (observe rNear R G A₂ ε).isUsable := by
  rw [mem_exactRecvRegion_iff]
  constructor
  · intro hA₂ G hG R hR_mem hGA₁ ε
    rw [isUsable_observe_iff, norm_sub_rev]
    exact (hA₂ G hG).trans ((max_le hR_mem.1 hGA₁).trans (le_max_right rNear R))
  · intro h G hG
    obtain ⟨-, -, hrNear_lt, hRMax⟩ := mem_priorSourceSet_iff.mp hG
    set R := max RMin ‖G - A₁‖
    have hR_mem : R ∈ Set.Icc RMin RMax := ⟨le_max_left _ _, max_le hR hRMax⟩
    have husable : (observe rNear R G A₂ 0).isUsable :=
      h G hG R hR_mem (le_max_right _ _) 0
    rw [isUsable_observe_iff, norm_sub_rev] at husable
    have hmax : max rNear R = R := max_eq_right (hrNear_lt.le.trans (le_max_right _ _))
    exact hmax ▸ husable

/-! ### 2. Enlarged complete sector and three-disk safe reduction -/

/-- Complete circular sector
`ℱ̃₁ = {A₁ + r • unitDir (θ₁ + ω) | 0 ≤ r ≤ RMax, -α ≤ ω ≤ α}`
obtained by dropping the circular source-domain and close-range exclusions from `priorSourceSet`. -/
noncomputable def enlargedSector (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {G | ∃ r ∈ Set.Icc 0 RMax, ∃ ω ∈ Set.Icc (-α) α, G = A₁ + r • unitDir (θ₁ + ω)}

/-- Unfolding equation for `enlargedSector`. -/
theorem enlargedSector_def (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ) :
    enlargedSector A₁ θ₁ α RMax =
      {G | ∃ r ∈ Set.Icc 0 RMax, ∃ ω ∈ Set.Icc (-α) α, G = A₁ + r • unitDir (θ₁ + ω)} := by
  rfl

/-- Membership characterization for `enlargedSector`. -/
@[simp, grind =]
theorem mem_enlargedSector_iff {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ α RMax : ℝ}
    {G : EuclideanSpace ℝ (Fin 2)} :
    G ∈ enlargedSector A₁ θ₁ α RMax ↔
      ∃ r ∈ Set.Icc 0 RMax, ∃ ω ∈ Set.Icc (-α) α, G = A₁ + r • unitDir (θ₁ + ω) := by
  rfl

private lemma norm_sector_sub {A₁ : EuclideanSpace ℝ (Fin 2)} {r φ : ℝ} (hr : 0 ≤ r) :
    ‖(A₁ + r • unitDir φ) - A₁‖ = r := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_unitDir, mul_one]

/-- When `0 < α < π / 2`, the enlarged sector `enlargedSector A₁ θ₁ α RMax` equals the intersection
of the infinite bearing wedge `bearingWedge A₁ θ₁ α` with `Metric.closedBall A₁ RMax`. -/
theorem enlargedSector_eq_bearingWedge_inter_closedBall {A₁ : EuclideanSpace ℝ (Fin 2)}
    {θ₁ α RMax : ℝ} (hα₀ : 0 < α) (hα : α < Real.pi / 2) :
    enlargedSector A₁ θ₁ α RMax = bearingWedge A₁ θ₁ α ∩ Metric.closedBall A₁ RMax := by
  ext G
  simp only [mem_enlargedSector_iff, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨r, ⟨hr₀, hrMax⟩, ω, hω, rfl⟩
    refine ⟨(mem_bearingWedge_iff_exists_polar hα₀ hα).mpr ⟨r, hr₀, ω, hω, rfl⟩, ?_⟩
    rw [norm_sector_sub hr₀]
    exact hrMax
  · rintro ⟨hW, hBall⟩
    obtain ⟨ω, hω, hEq⟩ := exists_polar_eq_norm_of_mem_bearingWedge hα₀ hα hW
    exact ⟨‖G - A₁‖, ⟨norm_nonneg _, hBall⟩, ω, hω, hEq⟩

/-- When `0 < α < π / 2`, the first-observation possible source set is contained in the enlarged
complete sector `enlargedSector A₁ θ₁ α RMax`. -/
theorem priorSourceSet_subset_enlargedSector {a rNear : ℝ} {A₁ : EuclideanSpace ℝ (Fin 2)}
    {θ₁ α RMax : ℝ} (hα₀ : 0 < α) (hα : α < Real.pi / 2) :
    priorSourceSet a rNear A₁ θ₁ α RMax ⊆ enlargedSector A₁ θ₁ α RMax := by
  rw [enlargedSector_eq_bearingWedge_inter_closedBall hα₀ hα]
  intro G hG
  obtain ⟨-, hW, -, hRMax⟩ := mem_priorSourceSet_iff.mp hG
  exact ⟨hW, by simpa only [Metric.mem_closedBall, dist_eq_norm] using hRMax⟩

/-- When `0 < α < π / 2`, the enlarged sector `enlargedSector A₁ θ₁ α RMax` is closed in `ℝ²`. -/
theorem isClosed_enlargedSector {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ α RMax : ℝ}
    (hα₀ : 0 < α) (hα : α < Real.pi / 2) :
    IsClosed (enlargedSector A₁ θ₁ α RMax) := by
  rw [enlargedSector_eq_bearingWedge_inter_closedBall hα₀ hα]
  exact (isClosed_bearingWedge A₁ θ₁ α).inter Metric.isClosed_closedBall

/-- When `0 < α < π / 2`, the enlarged sector `enlargedSector A₁ θ₁ α RMax` is convex in `ℝ²`. -/
theorem convex_enlargedSector {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ α RMax : ℝ}
    (hα₀ : 0 < α) (hα : α < Real.pi / 2) :
    Convex ℝ (enlargedSector A₁ θ₁ α RMax) := by
  rw [enlargedSector_eq_bearingWedge_inter_closedBall hα₀ hα]
  exact (convex_bearingWedge A₁ θ₁ α).inter (convex_closedBall A₁ RMax)

/-- The enlarged sector `enlargedSector A₁ θ₁ α RMax` is metrically bounded in `ℝ²`. -/
theorem isBounded_enlargedSector (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ) :
    Bornology.IsBounded (enlargedSector A₁ θ₁ α RMax) := by
  refine (Metric.isBounded_closedBall (x := A₁) (r := RMax)).subset ?_
  rintro G ⟨r, ⟨hr₀, hrMax⟩, ω, -, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sector_sub hr₀]
  exact hrMax

/-- Three-disk reception-safe region
`𝒞_safe = closedBall A₁ RMin ∩ closedBall (A₁ + RMin • e(θ₁ - α)) RMin ∩
closedBall (A₁ + RMin • e(θ₁ + α)) RMin`. -/
noncomputable def threeDiskSafeRegion (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall A₁ RMin ∩
    Metric.closedBall (A₁ + RMin • unitDir (θ₁ - α)) RMin ∩
    Metric.closedBall (A₁ + RMin • unitDir (θ₁ + α)) RMin

/-- Unfolding equation for `threeDiskSafeRegion`. -/
theorem threeDiskSafeRegion_def (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ RMin α : ℝ) :
    threeDiskSafeRegion A₁ θ₁ RMin α =
      Metric.closedBall A₁ RMin ∩
        Metric.closedBall (A₁ + RMin • unitDir (θ₁ - α)) RMin ∩
        Metric.closedBall (A₁ + RMin • unitDir (θ₁ + α)) RMin := by
  rfl

/-- Membership characterization for `threeDiskSafeRegion`. -/
@[simp, grind =]
theorem mem_threeDiskSafeRegion_iff {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ RMin α : ℝ}
    {A₂ : EuclideanSpace ℝ (Fin 2)} :
    A₂ ∈ threeDiskSafeRegion A₁ θ₁ RMin α ↔
      ‖A₂ - A₁‖ ≤ RMin ∧
        ‖A₂ - (A₁ + RMin • unitDir (θ₁ - α))‖ ≤ RMin ∧
        ‖A₂ - (A₁ + RMin • unitDir (θ₁ + α))‖ ≤ RMin := by
  simp only [threeDiskSafeRegion_def, Set.mem_inter_iff, Metric.mem_closedBall,
    dist_eq_norm, and_assoc]

/-- The three-disk safe region `threeDiskSafeRegion A₁ θ₁ RMin α` is closed in `ℝ²`. -/
theorem isClosed_threeDiskSafeRegion (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ RMin α : ℝ) :
    IsClosed (threeDiskSafeRegion A₁ θ₁ RMin α) := by
  rw [threeDiskSafeRegion_def]
  exact (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall).inter
    Metric.isClosed_closedBall

/-- The three-disk safe region `threeDiskSafeRegion A₁ θ₁ RMin α` is convex in `ℝ²`. -/
theorem convex_threeDiskSafeRegion (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ RMin α : ℝ) :
    Convex ℝ (threeDiskSafeRegion A₁ θ₁ RMin α) := by
  rw [threeDiskSafeRegion_def]
  exact ((convex_closedBall _ _).inter (convex_closedBall _ _)).inter (convex_closedBall _ _)

/-- The three-disk safe region `threeDiskSafeRegion A₁ θ₁ RMin α` is metrically bounded in `ℝ²`. -/
theorem isBounded_threeDiskSafeRegion (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ RMin α : ℝ) :
    Bornology.IsBounded (threeDiskSafeRegion A₁ θ₁ RMin α) := by
  refine (Metric.isBounded_closedBall (x := A₁) (r := RMin)).subset ?_
  intro A₂ hA₂
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (mem_threeDiskSafeRegion_iff.mp hA₂).1

/-- For `0 ≤ RMin`, the initial sensor location `A₁` belongs to
`threeDiskSafeRegion A₁ θ₁ RMin α`. -/
theorem self_mem_threeDiskSafeRegion {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ RMin α : ℝ}
    (hRMin : 0 ≤ RMin) :
    A₁ ∈ threeDiskSafeRegion A₁ θ₁ RMin α := by
  rw [mem_threeDiskSafeRegion_iff, sub_self, norm_zero, norm_sub_rev, norm_sector_sub hRMin,
    norm_sub_rev, norm_sector_sub hRMin]
  exact ⟨hRMin, le_rfl, le_rfl⟩

/-- Squared Euclidean distance between `fromLocalCoords A₁ θ₁ u v` and a polar sector point
`A₁ + r • unitDir (θ₁ + ω)`. -/
theorem norm_fromLocalCoords_sub_sectorPoint_sq (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ u v r ω : ℝ) :
    ‖fromLocalCoords A₁ θ₁ u v - (A₁ + r • unitDir (θ₁ + ω))‖ ^ 2 =
      r ^ 2 + u ^ 2 + v ^ 2 - 2 * r * (u * Real.cos ω + v * Real.sin ω) := by
  rw [add_smul_unitDir_add_eq_fromLocalCoords, norm_fromLocalCoords_sub_fromLocalCoords_sq]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq ω

/-- For `0 ≤ u` and `0 < α < π / 2`, the minimum of `ω ↦ u * cos ω + v * sin ω` over `[-α, α]`
is attained at an angular endpoint and equals `u * cos α - |v| * sin α`. -/
theorem isLeast_angularProjection {u v α : ℝ} (hu : 0 ≤ u) (hα₀ : 0 < α)
    (hα : α < Real.pi / 2) :
    IsLeast ((fun ω ↦ u * Real.cos ω + v * Real.sin ω) '' Set.Icc (-α) α)
      (u * Real.cos α - |v| * Real.sin α) := by
  refine ⟨?_, ?_⟩
  · rcases le_total 0 v with hv | hv
    · refine ⟨-α, ⟨le_rfl, by linarith⟩, ?_⟩
      dsimp only
      rw [Real.cos_neg, Real.sin_neg, abs_of_nonneg hv]
      ring
    · refine ⟨α, ⟨by linarith, le_rfl⟩, ?_⟩
      dsimp only
      rw [abs_of_nonpos hv]
      ring
  · rintro _ ⟨ω, hω, rfl⟩
    have habs : |ω| ≤ α := abs_le.mpr hω
    have hcos : Real.cos α ≤ Real.cos ω := by
      rw [← Real.cos_abs ω]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg ω, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨(abs_nonneg ω).trans habs, by linarith [Real.pi_pos]⟩
        habs
    have hsin_hi : Real.sin ω ≤ Real.sin α :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hω.1]) hα.le hω.2
    have hsin_lo : -Real.sin α ≤ Real.sin ω := by
      simpa [Real.sin_neg] using
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hω.2]) hω.1
    have habs_sin : |Real.sin ω| ≤ Real.sin α := abs_le.mpr ⟨hsin_lo, hsin_hi⟩
    have hv_prod : -(v * Real.sin ω) ≤ |v| * Real.sin α := by
      calc
        -(v * Real.sin ω) ≤ |-(v * Real.sin ω)| := le_abs_self _
        _ = |v| * |Real.sin ω| := by rw [abs_neg, abs_mul]
        _ ≤ |v| * Real.sin α := mul_le_mul_of_nonneg_left habs_sin (abs_nonneg v)
    have hucos : u * Real.cos α ≤ u * Real.cos ω := mul_le_mul_of_nonneg_left hcos hu
    linarith

/-- Two-inequality local coordinate reception filter
`u ^ 2 + v ^ 2 ≤ RMin ^ 2 ∧ u ^ 2 + v ^ 2 ≤ 2 * RMin * (u * cos α - |v| * sin α)`. -/
def twoIneqFilter (RMin α u v : ℝ) : Prop :=
  u ^ 2 + v ^ 2 ≤ RMin ^ 2 ∧ u ^ 2 + v ^ 2 ≤ 2 * RMin * (u * Real.cos α - |v| * Real.sin α)

/-- Unfolding equation for `twoIneqFilter`. -/
theorem twoIneqFilter_def (RMin α u v : ℝ) :
    twoIneqFilter RMin α u v =
      (u ^ 2 + v ^ 2 ≤ RMin ^ 2 ∧
        u ^ 2 + v ^ 2 ≤ 2 * RMin * (u * Real.cos α - |v| * Real.sin α)) := by
  rfl

/-- Logical characterization of `twoIneqFilter`. -/
@[simp, grind =]
theorem twoIneqFilter_iff {RMin α u v : ℝ} :
    twoIneqFilter RMin α u v ↔
      u ^ 2 + v ^ 2 ≤ RMin ^ 2 ∧
        u ^ 2 + v ^ 2 ≤ 2 * RMin * (u * Real.cos α - |v| * Real.sin α) := by
  rfl

/-- When `0 < RMin` and `0 < α < π / 2`, any local coordinate pair `(u, v)` satisfying
`twoIneqFilter RMin α u v` has nonnegative longitudinal coordinate `0 ≤ u`. -/
theorem u_nonneg_of_twoIneqFilter {RMin α u v : ℝ} (hRMin : 0 < RMin) (hα₀ : 0 < α)
    (hα : α < Real.pi / 2) (hflt : twoIneqFilter RMin α u v) :
    0 ≤ u := by
  have hsq : 0 ≤ u ^ 2 + v ^ 2 := add_nonneg (sq_nonneg u) (sq_nonneg v)
  have hproj : 0 ≤ u * Real.cos α - |v| * Real.sin α :=
    nonneg_of_mul_nonneg_right (hsq.trans hflt.2) (by positivity)
  have hsin_nonneg : 0 ≤ |v| * Real.sin α :=
    mul_nonneg (abs_nonneg v)
      (Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith [Real.pi_pos])).le
  have hucos : 0 ≤ u * Real.cos α := by linarith
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  exact nonneg_of_mul_nonneg_left hucos hcos_pos

/-- For `0 ≤ RMin` and `0 < α < π / 2`, a point `fromLocalCoords A₁ θ₁ u v` belongs to
`threeDiskSafeRegion A₁ θ₁ RMin α` if and only if `(u, v)` satisfies `twoIneqFilter RMin α u v`. -/
theorem fromLocalCoords_mem_threeDiskSafeRegion_iff_twoIneqFilter
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ RMin α u v : ℝ}
    (hRMin : 0 ≤ RMin) (hα₀ : 0 < α) (hα : α < Real.pi / 2) :
    fromLocalCoords A₁ θ₁ u v ∈ threeDiskSafeRegion A₁ θ₁ RMin α ↔
      twoIneqFilter RMin α u v := by
  have hsq_iff : ∀ P : EuclideanSpace ℝ (Fin 2), ‖P‖ ≤ RMin ↔ ‖P‖ ^ 2 ≤ RMin ^ 2 :=
    fun P ↦ (sq_le_sq₀ (norm_nonneg P) hRMin).symm
  have hsub_angle : θ₁ - α = θ₁ + (-α) := sub_eq_add_neg θ₁ α
  have hsin_nonneg : 0 ≤ Real.sin α :=
    (Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith [Real.pi_pos])).le
  rw [mem_threeDiskSafeRegion_iff, hsq_iff, hsq_iff, hsq_iff, norm_fromLocalCoords_sub_sq,
    hsub_angle, norm_fromLocalCoords_sub_sectorPoint_sq, norm_fromLocalCoords_sub_sectorPoint_sq,
    Real.cos_neg, Real.sin_neg, twoIneqFilter_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, ?_⟩
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
      linarith
    · rw [abs_of_nonpos hv]
      linarith
  · rintro ⟨h₁, h₂⟩
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv] at h₂
      have hv_nonneg : 0 ≤ RMin * (v * Real.sin α) :=
        mul_nonneg hRMin (mul_nonneg hv hsin_nonneg)
      exact ⟨h₁, by linarith, by linarith⟩
    · rw [abs_of_nonpos hv] at h₂
      have hv_nonneg : 0 ≤ RMin * ((-v) * Real.sin α) :=
        mul_nonneg hRMin (mul_nonneg (neg_nonneg.mpr hv) hsin_nonneg)
      exact ⟨h₁, by linarith, by linarith⟩

/-- For `0 ≤ RMin` and `0 < α < π / 2`, a planar point `A₂` belongs to
`threeDiskSafeRegion A₁ θ₁ RMin α` if and only if its local coordinates
`(localCoordS A₁ θ₁ A₂, localCoordT A₁ θ₁ A₂)` satisfy `twoIneqFilter`. -/
theorem mem_threeDiskSafeRegion_iff_twoIneqFilter {A₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    {θ₁ RMin α : ℝ} (hRMin : 0 ≤ RMin) (hα₀ : 0 < α) (hα : α < Real.pi / 2) :
    A₂ ∈ threeDiskSafeRegion A₁ θ₁ RMin α ↔
      twoIneqFilter RMin α (localCoordS A₁ θ₁ A₂) (localCoordT A₁ θ₁ A₂) := by
  conv_lhs => rw [← fromLocalCoords_localCoord A₁ θ₁ A₂]
  exact fromLocalCoords_mem_threeDiskSafeRegion_iff_twoIneqFilter hRMin hα₀ hα

/-- For `0 < RMin ≤ RMax` and `0 < α < π / 2`, intersecting the reception balls
`Metric.closedBall G (max RMin ‖G - A₁‖)` over all `G` in the enlarged sector
`enlargedSector A₁ θ₁ α RMax` yields `threeDiskSafeRegion A₁ θ₁ RMin α`. -/
theorem iInter_enlargedSector_eq_threeDiskSafeRegion {A₁ : EuclideanSpace ℝ (Fin 2)}
    {θ₁ RMin RMax α : ℝ} (hRMin : 0 < RMin) (hR : RMin ≤ RMax)
    (hα₀ : 0 < α) (hα : α < Real.pi / 2) :
    (⋂ G ∈ enlargedSector A₁ θ₁ α RMax, Metric.closedBall G (max RMin ‖G - A₁‖)) =
      threeDiskSafeRegion A₁ θ₁ RMin α := by
  ext A₂
  simp only [Set.mem_iInter, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro hA₂
    have h0_mem : A₁ ∈ enlargedSector A₁ θ₁ α RMax :=
      ⟨0, ⟨le_rfl, hRMin.le.trans hR⟩, 0, ⟨by linarith, by linarith⟩, by simp⟩
    have hm_mem : A₁ + RMin • unitDir (θ₁ - α) ∈ enlargedSector A₁ θ₁ α RMax :=
      ⟨RMin, ⟨hRMin.le, hR⟩, -α, ⟨le_rfl, by linarith⟩, by rw [sub_eq_add_neg]⟩
    have hp_mem : A₁ + RMin • unitDir (θ₁ + α) ∈ enlargedSector A₁ θ₁ α RMax :=
      ⟨RMin, ⟨hRMin.le, hR⟩, α, ⟨by linarith, le_rfl⟩, rfl⟩
    have h0 := hA₂ A₁ h0_mem
    rw [sub_self, norm_zero, max_eq_left hRMin.le] at h0
    have hm := hA₂ (A₁ + RMin • unitDir (θ₁ - α)) hm_mem
    rw [norm_sector_sub hRMin.le, max_self] at hm
    have hp := hA₂ (A₁ + RMin • unitDir (θ₁ + α)) hp_mem
    rw [norm_sector_sub hRMin.le, max_self] at hp
    exact mem_threeDiskSafeRegion_iff.mpr ⟨h0, hm, hp⟩
  · intro hA₂ G hG
    set u := localCoordS A₁ θ₁ A₂
    set v := localCoordT A₁ θ₁ A₂
    have hflt : twoIneqFilter RMin α u v :=
      (mem_threeDiskSafeRegion_iff_twoIneqFilter hRMin.le hα₀ hα).mp hA₂
    have hu : 0 ≤ u := u_nonneg_of_twoIneqFilter hRMin hα₀ hα hflt
    obtain ⟨r, ⟨hr₀, -⟩, ω, hω, rfl⟩ := mem_enlargedSector_iff.mp hG
    rw [norm_sector_sub hr₀]
    set M := max RMin r
    have hM_nonneg : 0 ≤ M := hRMin.le.trans (le_max_left RMin r)
    rw [← sq_le_sq₀ (norm_nonneg _) hM_nonneg, ← fromLocalCoords_localCoord A₁ θ₁ A₂,
      norm_fromLocalCoords_sub_sectorPoint_sq]
    set hω_val := u * Real.cos ω + v * Real.sin ω
    set hmin := u * Real.cos α - |v| * Real.sin α
    have hmin_le : hmin ≤ hω_val :=
      (isLeast_angularProjection hu hα₀ hα).2 ⟨ω, hω, rfl⟩
    have huv_nonneg : 0 ≤ u ^ 2 + v ^ 2 := add_nonneg (sq_nonneg u) (sq_nonneg v)
    have hmin_nonneg : 0 ≤ hmin :=
      nonneg_of_mul_nonneg_right (huv_nonneg.trans hflt.2) (by positivity)
    have hω_nonneg : 0 ≤ hω_val := hmin_nonneg.trans hmin_le
    have huv_le_RMin_hω : u ^ 2 + v ^ 2 ≤ 2 * RMin * hω_val :=
      hflt.2.trans (mul_le_mul_of_nonneg_left hmin_le (by positivity))
    rcases le_total r RMin with hr_le | hr_ge
    · have hM_eq : M = RMin := max_eq_left hr_le
      rw [hM_eq]
      have hsub_nonneg : 0 ≤ RMin - r := sub_nonneg.mpr hr_le
      have hquad : 0 ≤ r * (RMin - r) := mul_nonneg hr₀ hsub_nonneg
      have hmul : RMin * (r ^ 2 + u ^ 2 + v ^ 2 - 2 * r * hω_val) ≤ RMin * RMin ^ 2 := by
        calc
          RMin * (r ^ 2 + u ^ 2 + v ^ 2 - 2 * r * hω_val)
              = (RMin - r) * (u ^ 2 + v ^ 2) + r * (u ^ 2 + v ^ 2 - 2 * RMin * hω_val) +
                  RMin * r ^ 2 := by ring
          _ ≤ (RMin - r) * RMin ^ 2 + r * 0 + RMin * r ^ 2 := by
                refine add_le_add (add_le_add ?_ ?_) le_rfl
                · exact mul_le_mul_of_nonneg_left hflt.1 hsub_nonneg
                · exact mul_le_mul_of_nonneg_left (sub_nonpos.mpr huv_le_RMin_hω) hr₀
          _ = RMin * RMin ^ 2 - RMin * (r * (RMin - r)) := by ring
          _ ≤ RMin * RMin ^ 2 := sub_le_self _ (mul_nonneg hRMin.le hquad)
      exact le_of_mul_le_mul_left hmul hRMin
    · have hM_eq : M = r := max_eq_right hr_ge
      rw [hM_eq]
      have huv_le_r_hω : u ^ 2 + v ^ 2 ≤ 2 * r * hω_val :=
        huv_le_RMin_hω.trans (mul_le_mul_of_nonneg_right (by linarith) hω_nonneg)
      linarith

/-- For `0 < RMin ≤ RMax` and `0 < α < π / 2`, the three-disk safe region
`threeDiskSafeRegion A₁ θ₁ RMin α` is contained in the exact conditional reception region
`exactRecvRegion a rNear A₁ θ₁ RMin RMax α`. -/
theorem threeDiskSafeRegion_subset_exactRecvRegion {a rNear : ℝ}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ RMin RMax α : ℝ}
    (hRMin : 0 < RMin) (hR : RMin ≤ RMax) (hα₀ : 0 < α) (hα : α < Real.pi / 2) :
    threeDiskSafeRegion A₁ θ₁ RMin α ⊆ exactRecvRegion a rNear A₁ θ₁ RMin RMax α := by
  rw [← iInter_enlargedSector_eq_threeDiskSafeRegion hRMin hR hα₀ hα, exactRecvRegion_def]
  exact Set.biInter_mono (priorSourceSet_subset_enlargedSector hα₀ hα) fun _ _ ↦ Set.Subset.rfl

/-- Direct usable-reception guarantee on `enlargedSector`: if `0 < RMin`, `0 < α < π / 2`,
`G ∈ enlargedSector A₁ θ₁ α RMax`, `R ∈ [RMin, RMax]`, `‖G - A₁‖ ≤ R`, and
`A₂ ∈ threeDiskSafeRegion A₁ θ₁ RMin α`, then `‖G - A₂‖ ≤ max RMin ‖G - A₁‖`, `‖G - A₂‖ ≤ R`,
and `observe rNear R G A₂ ε` is usable for every angular error `ε`. -/
theorem usable_observe_of_mem_threeDiskSafeRegion
    {A₁ A₂ G : EuclideanSpace ℝ (Fin 2)} {rNear θ₁ R RMin RMax α : ℝ}
    (hRMin : 0 < RMin) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    (hG : G ∈ enlargedSector A₁ θ₁ α RMax) (hR : R ∈ Set.Icc RMin RMax)
    (hGA₁ : ‖G - A₁‖ ≤ R) (hA₂ : A₂ ∈ threeDiskSafeRegion A₁ θ₁ RMin α) :
    ‖G - A₂‖ ≤ max RMin ‖G - A₁‖ ∧ ‖G - A₂‖ ≤ R ∧
      ∀ ε, (observe rNear R G A₂ ε).isUsable := by
  have hInter :
      A₂ ∈ ⋂ G' ∈ enlargedSector A₁ θ₁ α RMax, Metric.closedBall G' (max RMin ‖G' - A₁‖) :=
    (iInter_enlargedSector_eq_threeDiskSafeRegion hRMin (hR.1.trans hR.2) hα₀ hα).symm ▸ hA₂
  have hd : ‖G - A₂‖ ≤ max RMin ‖G - A₁‖ := by
    rw [norm_sub_rev, ← dist_eq_norm, ← Metric.mem_closedBall]
    exact Set.mem_iInter₂.mp hInter G hG
  have hdR : ‖G - A₂‖ ≤ R := hd.trans (max_le hR.1 hGA₁)
  refine ⟨hd, hdR, fun ε ↦ ?_⟩
  rw [isUsable_observe_iff]
  exact hdR.trans (le_max_right rNear R)

/-- Direct usable-reception guarantee on `priorSourceSet`: if `0 < RMin`, `0 < α < π / 2`,
`G ∈ priorSourceSet a rNear A₁ θ₁ α RMax`, `R ∈ [RMin, RMax]`, `‖G - A₁‖ ≤ R`, and
`A₂ ∈ threeDiskSafeRegion A₁ θ₁ RMin α`, then `‖G - A₂‖ ≤ max RMin ‖G - A₁‖`, `‖G - A₂‖ ≤ R`,
and `observe rNear R G A₂ ε` is usable for every angular error `ε`. -/
theorem usable_observe_of_mem_priorSourceSet
    {A₁ A₂ G : EuclideanSpace ℝ (Fin 2)} {a rNear θ₁ R RMin RMax α : ℝ}
    (hRMin : 0 < RMin) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    (hG : G ∈ priorSourceSet a rNear A₁ θ₁ α RMax) (hR : R ∈ Set.Icc RMin RMax)
    (hGA₁ : ‖G - A₁‖ ≤ R) (hA₂ : A₂ ∈ threeDiskSafeRegion A₁ θ₁ RMin α) :
    ‖G - A₂‖ ≤ max RMin ‖G - A₁‖ ∧ ‖G - A₂‖ ≤ R ∧
      ∀ ε, (observe rNear R G A₂ ε).isUsable :=
  usable_observe_of_mem_threeDiskSafeRegion hRMin hα₀ hα
    (priorSourceSet_subset_enlargedSector hα₀ hα hG) hR hGA₁ hA₂

/-! ### 3. Coarse and two-stage refined candidate grid filtering -/

/-- Injective embedding `(u, v) ↦ fromLocalCoords A₁ θ₁ u v` mapping integer local-frame
coordinates `(u, v) : ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def localGridEmbedding (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    ℤ × ℤ ↪ EuclideanSpace ℝ (Fin 2) where
  toFun p := fromLocalCoords A₁ θ₁ (p.1 : ℝ) (p.2 : ℝ)
  inj' := by
    intro p q hpq
    have h1 : (p.1 : ℝ) = (q.1 : ℝ) := by
      simpa using congrArg (localCoordS A₁ θ₁) hpq
    have h2 : (p.2 : ℝ) = (q.2 : ℝ) := by
      simpa using congrArg (localCoordT A₁ θ₁) hpq
    exact Prod.ext (Int.cast_inj.mp h1) (Int.cast_inj.mp h2)

/-- Unfolding equation for `localGridEmbedding`. -/
theorem localGridEmbedding_def (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    (localGridEmbedding A₁ θ₁ : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) =
      fun p ↦ fromLocalCoords A₁ θ₁ (p.1 : ℝ) (p.2 : ℝ) := by
  rfl

/-- Evaluation of `localGridEmbedding` at `(u, v) : ℤ × ℤ`. -/
@[simp, grind =]
theorem localGridEmbedding_apply (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) (p : ℤ × ℤ) :
    localGridEmbedding A₁ θ₁ p = fromLocalCoords A₁ θ₁ (p.1 : ℝ) (p.2 : ℝ) := by
  rfl

/-- Coarse `20` m local candidate grid on `0 ≤ u ≤ 1000`, `-880 ≤ v ≤ 880` (`u = 20 * i` for
`i ∈ [0, 50]` and `v = 20 * j` for `j ∈ [-44, 44]`) filtered by `twoIneqFilter RMin α u v`. -/
noncomputable def coarseLocalGrid (RMin α : ℝ) : Finset (ℤ × ℤ) :=
  @Finset.filter (ℤ × ℤ)
    (fun p ↦ twoIneqFilter RMin α (p.1 : ℝ) (p.2 : ℝ))
    (Classical.decPred _)
    ((Finset.Icc (0 : ℤ) 50 ×ˢ Finset.Icc (-44 : ℤ) 44).image fun q ↦ (20 * q.1, 20 * q.2))

/-- Unfolding equation for `coarseLocalGrid`. -/
theorem coarseLocalGrid_def (RMin α : ℝ) :
    coarseLocalGrid RMin α =
      @Finset.filter (ℤ × ℤ)
        (fun p ↦ twoIneqFilter RMin α (p.1 : ℝ) (p.2 : ℝ))
        (Classical.decPred _)
        ((Finset.Icc (0 : ℤ) 50 ×ˢ Finset.Icc (-44 : ℤ) 44).image
          fun q ↦ (20 * q.1, 20 * q.2)) := by
  rfl

/-- Membership characterization for `coarseLocalGrid`. -/
@[simp, grind =]
theorem mem_coarseLocalGrid_iff {RMin α : ℝ} {p : ℤ × ℤ} :
    p ∈ coarseLocalGrid RMin α ↔
      (∃ i ∈ Finset.Icc (0 : ℤ) 50, ∃ j ∈ Finset.Icc (-44 : ℤ) 44, p = (20 * i, 20 * j)) ∧
        twoIneqFilter RMin α (p.1 : ℝ) (p.2 : ℝ) := by
  rw [coarseLocalGrid_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨i, j⟩, hij, hp⟩, hflt⟩
    rw [Finset.mem_product] at hij
    exact ⟨⟨i, hij.1, j, hij.2, hp.symm⟩, hflt⟩
  · rintro ⟨⟨i, hi, j, hj, rfl⟩, hflt⟩
    exact ⟨⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩, hflt⟩

/-- Every coordinate pair in `coarseLocalGrid RMin α` satisfies `twoIneqFilter`. -/
theorem twoIneqFilter_of_mem_coarseLocalGrid {RMin α : ℝ} {p : ℤ × ℤ}
    (hp : p ∈ coarseLocalGrid RMin α) :
    twoIneqFilter RMin α (p.1 : ℝ) (p.2 : ℝ) :=
  (mem_coarseLocalGrid_iff.mp hp).2

/-- The origin `(0, 0)` always belongs to `coarseLocalGrid RMin α`. -/
theorem zero_mem_coarseLocalGrid (RMin α : ℝ) :
    (0, 0) ∈ coarseLocalGrid RMin α := by
  rw [mem_coarseLocalGrid_iff]
  refine ⟨⟨0, by simp, 0, by simp, by simp⟩, ?_⟩
  rw [twoIneqFilter_iff]
  simp [sq_nonneg RMin]

/-- The coarse candidate grid `coarseLocalGrid RMin α` is nonempty. -/
theorem coarseLocalGrid_nonempty (RMin α : ℝ) :
    (coarseLocalGrid RMin α).Nonempty :=
  ⟨(0, 0), zero_mem_coarseLocalGrid RMin α⟩

/-- Fine `2` m grid over the `±20` m square neighborhoods of `(uBest, vBest)` and its lateral
reflection `(uBest, -vBest)`. -/
def refinementNeighborhood (uBest vBest : ℤ) : Finset (ℤ × ℤ) :=
  let offsets := Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10
  (offsets.image fun d ↦ (uBest + 2 * d.1, vBest + 2 * d.2)) ∪
    (offsets.image fun d ↦ (uBest + 2 * d.1, -vBest + 2 * d.2))

/-- Unfolding equation for `refinementNeighborhood`. -/
theorem refinementNeighborhood_def (uBest vBest : ℤ) :
    refinementNeighborhood uBest vBest =
      ((Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).image
          fun d ↦ (uBest + 2 * d.1, vBest + 2 * d.2)) ∪
        ((Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).image
          fun d ↦ (uBest + 2 * d.1, -vBest + 2 * d.2)) := by
  rfl

/-- Membership characterization for `refinementNeighborhood`. -/
@[simp, grind =]
theorem mem_refinementNeighborhood_iff {uBest vBest : ℤ} {p : ℤ × ℤ} :
    p ∈ refinementNeighborhood uBest vBest ↔
      ∃ di ∈ Finset.Icc (-10 : ℤ) 10, ∃ dj ∈ Finset.Icc (-10 : ℤ) 10,
        p = (uBest + 2 * di, vBest + 2 * dj) ∨ p = (uBest + 2 * di, -vBest + 2 * dj) := by
  rw [refinementNeighborhood_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨⟨di, dj⟩, hd, rfl⟩ | ⟨⟨di, dj⟩, hd, rfl⟩)
    · rw [Finset.mem_product] at hd
      exact ⟨di, hd.1, dj, hd.2, Or.inl rfl⟩
    · rw [Finset.mem_product] at hd
      exact ⟨di, hd.1, dj, hd.2, Or.inr rfl⟩
  · rintro ⟨di, hdi, dj, hdj, rfl | rfl⟩
    · exact Or.inl ⟨(di, dj), Finset.mem_product.mpr ⟨hdi, hdj⟩, rfl⟩
    · exact Or.inr ⟨(di, dj), Finset.mem_product.mpr ⟨hdi, hdj⟩, rfl⟩

/-- The coarse optimum `(uBest, vBest)` belongs to `refinementNeighborhood uBest vBest`. -/
theorem mem_refinementNeighborhood_self (uBest vBest : ℤ) :
    (uBest, vBest) ∈ refinementNeighborhood uBest vBest := by
  rw [mem_refinementNeighborhood_iff]
  exact ⟨0, by simp, 0, by simp, Or.inl (by simp)⟩

/-- The reflected point `(uBest, -vBest)` belongs to `refinementNeighborhood uBest vBest`. -/
theorem mem_refinementNeighborhood_reflect (uBest vBest : ℤ) :
    (uBest, -vBest) ∈ refinementNeighborhood uBest vBest := by
  rw [mem_refinementNeighborhood_iff]
  exact ⟨0, by simp, 0, by simp, Or.inr (by simp)⟩

private lemma injective_shift_two (u₀ v₀ : ℤ) :
    Function.Injective (fun d : ℤ × ℤ ↦ (u₀ + 2 * d.1, v₀ + 2 * d.2)) := by
  intro d₁ d₂ h
  rw [Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

private lemma card_fine_box (u₀ v₀ : ℤ) :
    ((Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).image
      fun d ↦ (u₀ + 2 * d.1, v₀ + 2 * d.2)).card = 441 := by
  rw [Finset.card_image_of_injective _ (injective_shift_two u₀ v₀), Finset.card_product,
    Int.card_Icc]
  decide

/-- The symmetric `2` m refinement neighborhood has at most `882 = 2 * 21 ^ 2` grid points. -/
theorem card_refinementNeighborhood_le (uBest vBest : ℤ) :
    (refinementNeighborhood uBest vBest).card ≤ 882 := by
  rw [refinementNeighborhood_def]
  exact (Finset.card_union_le _ _).trans
    (by rw [card_fine_box uBest vBest, card_fine_box uBest (-vBest)])

/-- Whenever `20 < |vBest|`, the `±20` m neighborhoods around `(uBest, vBest)` and `(uBest, -vBest)`
are disjoint, so `refinementNeighborhood uBest vBest` has cardinality `882`. -/
theorem card_refinementNeighborhood_eq_882 {uBest vBest : ℤ} (hv : 20 < |vBest|) :
    (refinementNeighborhood uBest vBest).card = 882 := by
  rw [refinementNeighborhood_def, Finset.card_union_of_disjoint,
    card_fine_box uBest vBest, card_fine_box uBest (-vBest)]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [Finset.mem_image] at hp₁ hp₂
  obtain ⟨⟨di₁, dj₁⟩, hd₁, rfl⟩ := hp₁
  obtain ⟨⟨di₂, dj₂⟩, hd₂, hp⟩ := hp₂
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hd₁ hd₂
  rw [Prod.mk.injEq] at hp
  have hv_abs : 20 < vBest ∨ 20 < -vBest := lt_abs.mp hv
  omega

/-- Fine `2` m refinement grid around `(uBest, vBest)` and `(uBest, -vBest)` filtered by
`twoIneqFilter RMin α`. -/
noncomputable def filteredRefinementGrid (RMin α : ℝ) (uBest vBest : ℤ) : Finset (ℤ × ℤ) :=
  @Finset.filter (ℤ × ℤ)
    (fun p ↦ twoIneqFilter RMin α (p.1 : ℝ) (p.2 : ℝ))
    (Classical.decPred _)
    (refinementNeighborhood uBest vBest)

/-- Unfolding equation for `filteredRefinementGrid`. -/
theorem filteredRefinementGrid_def (RMin α : ℝ) (uBest vBest : ℤ) :
    filteredRefinementGrid RMin α uBest vBest =
      @Finset.filter (ℤ × ℤ)
        (fun p ↦ twoIneqFilter RMin α (p.1 : ℝ) (p.2 : ℝ))
        (Classical.decPred _)
        (refinementNeighborhood uBest vBest) := by
  rfl

/-- Membership characterization for `filteredRefinementGrid`. -/
@[simp, grind =]
theorem mem_filteredRefinementGrid_iff {RMin α : ℝ} {uBest vBest : ℤ} {p : ℤ × ℤ} :
    p ∈ filteredRefinementGrid RMin α uBest vBest ↔
      p ∈ refinementNeighborhood uBest vBest ∧ twoIneqFilter RMin α (p.1 : ℝ) (p.2 : ℝ) := by
  rw [filteredRefinementGrid_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Combined finite set of planar candidate observation points in `EuclideanSpace ℝ (Fin 2)`
obtained by mapping all `twoIneqFilter`-admissible coarse and refined integer local coordinates
`(u, v)` to `fromLocalCoords A₁ θ₁ u v`. -/
noncomputable def candidatePointsFromGrid (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin α : ℝ) (uBest vBest : ℤ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (coarseLocalGrid RMin α ∪ filteredRefinementGrid RMin α uBest vBest).map
    (localGridEmbedding A₁ θ₁)

/-- Unfolding equation for `candidatePointsFromGrid`. -/
theorem candidatePointsFromGrid_def (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin α : ℝ) (uBest vBest : ℤ) :
    candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest =
      (coarseLocalGrid RMin α ∪ filteredRefinementGrid RMin α uBest vBest).map
        (localGridEmbedding A₁ θ₁) := by
  rfl

/-- Membership characterization for `candidatePointsFromGrid`. -/
@[simp, grind =]
theorem mem_candidatePointsFromGrid_iff {A₁ : EuclideanSpace ℝ (Fin 2)}
    {θ₁ RMin α : ℝ} {uBest vBest : ℤ} {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest ↔
      ∃ p ∈ coarseLocalGrid RMin α ∪ filteredRefinementGrid RMin α uBest vBest,
        fromLocalCoords A₁ θ₁ (p.1 : ℝ) (p.2 : ℝ) = P := by
  simp only [candidatePointsFromGrid_def, Finset.mem_map, localGridEmbedding_apply]

/-- Cardinality of `candidatePointsFromGrid` equals the number of distinct admissible `(u, v)`
pairs across the coarse and refined grids. -/
theorem card_candidatePointsFromGrid (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin α : ℝ) (uBest vBest : ℤ) :
    (candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest).card =
      (coarseLocalGrid RMin α ∪ filteredRefinementGrid RMin α uBest vBest).card := by
  rw [candidatePointsFromGrid_def, Finset.card_map]

/-- The initial sensor position `A₁ = fromLocalCoords A₁ θ₁ 0 0` always belongs to
`candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest`. -/
theorem self_mem_candidatePointsFromGrid (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin α : ℝ) (uBest vBest : ℤ) :
    A₁ ∈ candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest := by
  rw [mem_candidatePointsFromGrid_iff]
  exact ⟨(0, 0), Finset.mem_union_left _ (zero_mem_coarseLocalGrid RMin α), by simp⟩

/-- The finite candidate set `candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest` is nonempty. -/
theorem candidatePointsFromGrid_nonempty (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ RMin α : ℝ) (uBest vBest : ℤ) :
    (candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest).Nonempty :=
  ⟨A₁, self_mem_candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest⟩

/-- For `0 ≤ RMin` and `0 < α < π / 2`, every candidate point generated by
`candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest` lies in `threeDiskSafeRegion A₁ θ₁ RMin α`. -/
theorem candidatePointsFromGrid_subset_threeDiskSafeRegion
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ RMin α : ℝ} {uBest vBest : ℤ}
    (hRMin : 0 ≤ RMin) (hα₀ : 0 < α) (hα : α < Real.pi / 2) :
    (candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      threeDiskSafeRegion A₁ θ₁ RMin α := by
  intro P hP
  rw [Finset.mem_coe, mem_candidatePointsFromGrid_iff] at hP
  obtain ⟨p, hp, rfl⟩ := hP
  rw [fromLocalCoords_mem_threeDiskSafeRegion_iff_twoIneqFilter hRMin hα₀ hα]
  rw [Finset.mem_union] at hp
  rcases hp with hp | hp
  · exact twoIneqFilter_of_mem_coarseLocalGrid hp
  · exact (mem_filteredRefinementGrid_iff.mp hp).2

/-- Every point in `candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest` guarantees usable sensor
feedback for any compatible source `G ∈ priorSourceSet a rNear A₁ θ₁ α RMax` and reception radius
`R ∈ [RMin, RMax]` satisfying `‖G - A₁‖ ≤ R` (when `0 < RMin` and `0 < α < π / 2`). -/
theorem usable_observe_of_mem_candidatePointsFromGrid
    {A₁ A₂ G : EuclideanSpace ℝ (Fin 2)} {a rNear θ₁ R RMin RMax α : ℝ} {uBest vBest : ℤ}
    (hRMin : 0 < RMin) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    (hA₂ : A₂ ∈ candidatePointsFromGrid A₁ θ₁ RMin α uBest vBest)
    (hG : G ∈ priorSourceSet a rNear A₁ θ₁ α RMax)
    (hR : R ∈ Set.Icc RMin RMax) (hGA₁ : ‖G - A₁‖ ≤ R) :
    ∀ ε, (observe rNear R G A₂ ε).isUsable :=
  (usable_observe_of_mem_priorSourceSet hRMin hα₀ hα hG hR hGA₁
    (candidatePointsFromGrid_subset_threeDiskSafeRegion hRMin.le hα₀ hα hA₂)).2.2

end BearingLocalization

end
