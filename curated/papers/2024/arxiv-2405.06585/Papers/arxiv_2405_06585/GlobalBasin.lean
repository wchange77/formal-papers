module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Emma D'Aniello, Henrique M.
   Oliveira, "Huygens Synchronization of Three Aligned Clocks", arXiv:2405.06585,
   https://arxiv.org/abs/2405.06585, DOI: https://doi.org/10.1007/s11071-024-10524-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2405_06585.Separatrix
public import Papers.arxiv_2405_06585.UnstableHeteroclinics
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-!
# Huygens Synchronization of Three Aligned Clocks: Global Basin and Tiling
Formalization of the global basin of attraction $A$ of $P_3 = (\pi, \pi)$ (Section 2.1 items
(1)–(3) and Section 5 of `arXiv:2405.06585`,
`BuescuDanielloOliveiraSubimission.tex`, lines 398–413, 1432–1460):
1. Four sectors (`sectorSouth`, `sectorWest`, `sectorNorth`, `sectorEast`) and `sepVal`.
2. Global basin `basinA`: openness, boundedness, symmetry, star-convexity, contractibility,
   simple connectivity, closure/interior/frontier, compactness, `diagEdgeL`, `diagEdgeR'`.
3. Strong invariance (`stepMap_image_basinA`), `basinA_eq_stableSet`, boundary fixed points,
   `fixedPtP3_local_attractor`, `fixedPtP0_local_repeller`, `saddle_witnesses_in_closure_basinA`.
4. Planar tiling (`iUnion_squareSet_eq_univ`, `iUnion_transSymm_closure_basinA`), basin
   disjointness, and `global_synchronization_compl_grid`.
5. Section 5 counterexamples (`not_subset_stableSet_pi_pi_squareSet`,
   `disjoint_transSymm_zero_one_squareSetPlus_basinA`, `quarterTurnPiPi_not_comm_stepMap`).
## Main declarations
- `Papers.arxiv_2405_06585.sectorSouth`, `sectorWest`, `sectorNorth`, `sectorEast`, `sepVal`,
  `continuous_sepVal`, `basinA`, `isOpen_basinA`, `isBounded_basinA`, `starConvex_basinA`,
  `contractibleSpace_basinA`, `simplyConnectedSpace_basinA`, `isSimplyConnected_basinA`,
  `isConnected_basinA`, `closure_basinA`, `interior_closure_basinA`, `frontier_basinA_eq`,
  `diagEdgeL`, `diagEdgeR'`, `basinA_inter_squareSet`, `basinA_eq_four_quadrants`,
  `stepMap_image_frontier_basinA`, `stepMap_image_basinA`, `basinA_eq_stableSet`, `uvBoxAt`,
  `fixedPtP3_local_attractor`, `fixedPtP0_local_repeller`, `saddle_witnesses_in_closure_basinA`,
  `iUnion_squareSet_eq_univ`, `iUnion_transSymm_closure_basinA`,
  `transSymm_image_basinA_eq_stableSet`, `pairwise_disjoint_transSymm_basinA`,
  `pairwise_disjoint_interior_tile`, `global_synchronization_compl_grid`,
  `not_subset_stableSet_pi_pi_squareSet`, `disjoint_transSymm_zero_one_squareSetPlus_basinA`,
  `quarterTurnPiPi`, `quarterTurnPiPi_not_comm_stepMap`
## Source correspondence
`BuescuDanielloOliveiraSubimission.tex`:
- Section 2.1 (lines 398–413): properties (1)–(3) of $A$, $\partial A$, fixed points, and tiling.
- Section 5 (lines 1432–1460): `diagEdgeL` ($L$), quadrant assembly, tiling, synchronization.
-/

public section

namespace Papers.arxiv_2405_06585

open scoped Topology

section FourSectorsAndSepVal

/-- Closed southern sector around `(Real.pi, Real.pi)` containing `squareSet 1 0`. -/
@[expose] noncomputable def sectorSouth : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | |z.1 - Real.pi| ≤ Real.pi - z.2}
lemma sectorSouth_def : sectorSouth = {z : ℝ × ℝ | |z.1 - Real.pi| ≤ Real.pi - z.2} := rfl
@[simp, grind =] lemma mem_sectorSouth_iff (z : ℝ × ℝ) :
    z ∈ sectorSouth ↔ |z.1 - Real.pi| ≤ Real.pi - z.2 := Iff.rfl

/-- Closed western sector around `(Real.pi, Real.pi)` containing `squareSet 1 1`. -/
@[expose] noncomputable def sectorWest : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | |z.2 - Real.pi| ≤ Real.pi - z.1}
lemma sectorWest_def : sectorWest = {z : ℝ × ℝ | |z.2 - Real.pi| ≤ Real.pi - z.1} := rfl
@[simp, grind =] lemma mem_sectorWest_iff (z : ℝ × ℝ) :
    z ∈ sectorWest ↔ |z.2 - Real.pi| ≤ Real.pi - z.1 := Iff.rfl

/-- Closed northern sector around `(Real.pi, Real.pi)` containing `squareSet 2 1`. -/
@[expose] noncomputable def sectorNorth : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | |z.1 - Real.pi| ≤ z.2 - Real.pi}
lemma sectorNorth_def : sectorNorth = {z : ℝ × ℝ | |z.1 - Real.pi| ≤ z.2 - Real.pi} := rfl
@[simp, grind =] lemma mem_sectorNorth_iff (z : ℝ × ℝ) :
    z ∈ sectorNorth ↔ |z.1 - Real.pi| ≤ z.2 - Real.pi := Iff.rfl

/-- Closed eastern sector around `(Real.pi, Real.pi)` containing `squareSet 2 0`. -/
@[expose] noncomputable def sectorEast : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | |z.2 - Real.pi| ≤ z.1 - Real.pi}
lemma sectorEast_def : sectorEast = {z : ℝ × ℝ | |z.2 - Real.pi| ≤ z.1 - Real.pi} := rfl
@[simp, grind =] lemma mem_sectorEast_iff (z : ℝ × ℝ) :
    z ∈ sectorEast ↔ |z.2 - Real.pi| ≤ z.1 - Real.pi := Iff.rfl

private lemma sectorSouth_inter_west {z : ℝ × ℝ} (hs : z ∈ sectorSouth) (hw : z ∈ sectorWest) :
    z.1 = z.2 := by
  rw [mem_sectorSouth_iff, abs_le] at hs; rw [mem_sectorWest_iff, abs_le] at hw; linarith
private lemma sectorSouth_inter_north {z : ℝ × ℝ} (hs : z ∈ sectorSouth) (hn : z ∈ sectorNorth) :
    z = (Real.pi, Real.pi) := by
  rw [mem_sectorSouth_iff, abs_le] at hs; rw [mem_sectorNorth_iff, abs_le] at hn
  exact Prod.ext (by linarith) (by linarith)
private lemma sectorSouth_inter_east {z : ℝ × ℝ} (hs : z ∈ sectorSouth) (he : z ∈ sectorEast) :
    z.2 = 2 * Real.pi - z.1 := by
  rw [mem_sectorSouth_iff, abs_le] at hs; rw [mem_sectorEast_iff, abs_le] at he; linarith
private lemma sectorWest_inter_north {z : ℝ × ℝ} (hw : z ∈ sectorWest) (hn : z ∈ sectorNorth) :
    z.2 = 2 * Real.pi - z.1 := by
  rw [mem_sectorWest_iff, abs_le] at hw; rw [mem_sectorNorth_iff, abs_le] at hn; linarith
private lemma sectorNorth_inter_east {z : ℝ × ℝ} (hn : z ∈ sectorNorth) (he : z ∈ sectorEast) :
    z.1 = z.2 := by
  rw [mem_sectorNorth_iff, abs_le] at hn; rw [mem_sectorEast_iff, abs_le] at he; linarith
private lemma sectorWest_inter_east {z : ℝ × ℝ} (hw : z ∈ sectorWest) (he : z ∈ sectorEast) :
    z = (Real.pi, Real.pi) := by
  rw [mem_sectorWest_iff, abs_le] at hw; rw [mem_sectorEast_iff, abs_le] at he
  exact Prod.ext (by linarith) (by linarith)

private lemma mem_four_sectors (z : ℝ × ℝ) :
    z ∈ sectorSouth ∨ z ∈ sectorWest ∨ z ∈ sectorNorth ∨ z ∈ sectorEast := by
  rcases le_total |z.1 - Real.pi| |z.2 - Real.pi| with h | h
  · rcases le_total z.2 Real.pi with hy | hy
    · rw [abs_of_nonpos (sub_nonpos.mpr hy), neg_sub] at h; exact Or.inl h
    · rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h; exact Or.inr (Or.inr (Or.inl h))
  · rcases le_total z.1 Real.pi with hx | hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub] at h; exact Or.inr (Or.inl h)
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h; exact Or.inr (Or.inr (Or.inr h))

private lemma reflPlusSymm_invol (z : ℝ × ℝ) : reflPlusSymm (reflPlusSymm z) = z := rfl
private lemma rotPiAroundPiPi_invol (z : ℝ × ℝ) :
    rotPiAroundPiPi (rotPiAroundPiPi z) = z := by ext <;> simp
private lemma reflAntiDiagPiPi_invol (z : ℝ × ℝ) :
    reflAntiDiagPiPi (reflAntiDiagPiPi z) = z := by ext <;> simp
private lemma reflPlusSymm_pi_pi : reflPlusSymm (Real.pi, Real.pi) = (Real.pi, Real.pi) := rfl
private lemma rotPiAroundPiPi_pi_pi : rotPiAroundPiPi (Real.pi, Real.pi) = (Real.pi, Real.pi) :=
  Prod.ext (by simp; ring) (by simp; ring)
private lemma reflAntiDiagPiPi_pi_pi :
    reflAntiDiagPiPi (Real.pi, Real.pi) = (Real.pi, Real.pi) :=
  Prod.ext (by simp; ring) (by simp; ring)
private lemma reflPlusSymm_mem_sectorSouth {z : ℝ × ℝ} :
    reflPlusSymm z ∈ sectorSouth ↔ z ∈ sectorWest := Iff.rfl
private lemma rotPi_mem_sectorNorth {z : ℝ × ℝ} :
    rotPiAroundPiPi z ∈ sectorNorth ↔ z ∈ sectorSouth := by
  simp only [mem_sectorNorth_iff, mem_sectorSouth_iff, rotPiAroundPiPi_apply]
  rw [show (2 * Real.pi - z.1) - Real.pi = -(z.1 - Real.pi) by ring, abs_neg,
    show (2 * Real.pi - z.2) - Real.pi = Real.pi - z.2 by ring]
private lemma rotPi_mem_sectorSouth {z : ℝ × ℝ} :
    rotPiAroundPiPi z ∈ sectorSouth ↔ z ∈ sectorNorth := by
  rw [← rotPi_mem_sectorNorth, rotPiAroundPiPi_invol]
private lemma rotPi_mem_sectorEast {z : ℝ × ℝ} :
    rotPiAroundPiPi z ∈ sectorEast ↔ z ∈ sectorWest := by
  simp only [mem_sectorEast_iff, mem_sectorWest_iff, rotPiAroundPiPi_apply]
  rw [show (2 * Real.pi - z.2) - Real.pi = -(z.2 - Real.pi) by ring, abs_neg,
    show (2 * Real.pi - z.1) - Real.pi = Real.pi - z.1 by ring]
private lemma reflAntiDiagPiPi_mem_sectorSouth {z : ℝ × ℝ} :
    reflAntiDiagPiPi z ∈ sectorSouth ↔ z ∈ sectorEast := by
  change rotPiAroundPiPi (reflPlusSymm z) ∈ sectorSouth ↔ z ∈ sectorEast
  rw [rotPi_mem_sectorSouth]; exact Iff.rfl

/-- Continuous boundary-defining function around `(Real.pi, Real.pi)` whose negative sublevel set
is `basinA a ha0 ha1` and whose zero set is its boundary. -/
@[expose] noncomputable def sepVal (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) : ℝ :=
  if |z.1 - Real.pi| ≤ Real.pi - z.2 then sepCurveEta a ha0 ha1 z.1 - z.2
  else if |z.2 - Real.pi| ≤ Real.pi - z.1 then sepCurveEta a ha0 ha1 z.2 - z.1
  else if |z.1 - Real.pi| ≤ z.2 - Real.pi then
    sepCurveEta a ha0 ha1 (2 * Real.pi - z.1) - (2 * Real.pi - z.2)
  else sepCurveEta a ha0 ha1 (2 * Real.pi - z.2) - (2 * Real.pi - z.1)
lemma sepVal_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    sepVal a ha0 ha1 z = if |z.1 - Real.pi| ≤ Real.pi - z.2 then sepCurveEta a ha0 ha1 z.1 - z.2
      else if |z.2 - Real.pi| ≤ Real.pi - z.1 then sepCurveEta a ha0 ha1 z.2 - z.1
      else if |z.1 - Real.pi| ≤ z.2 - Real.pi then
        sepCurveEta a ha0 ha1 (2 * Real.pi - z.1) - (2 * Real.pi - z.2)
      else sepCurveEta a ha0 ha1 (2 * Real.pi - z.2) - (2 * Real.pi - z.1) := rfl

/-- Formula for `sepVal` on `sectorSouth`. -/
theorem sepVal_of_mem_sectorSouth {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hz : z ∈ sectorSouth) : sepVal a ha0 ha1 z = sepCurveEta a ha0 ha1 z.1 - z.2 := by
  rw [sepVal_def]; simp only [(mem_sectorSouth_iff z).mp hz, ↓reduceIte]

/-- Formula for `sepVal` on `sectorWest`. -/
theorem sepVal_of_mem_sectorWest {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hz : z ∈ sectorWest) : sepVal a ha0 ha1 z = sepCurveEta a ha0 ha1 z.2 - z.1 := by
  rw [sepVal_def]; by_cases hs : |z.1 - Real.pi| ≤ Real.pi - z.2
  · simp only [hs, ↓reduceIte]; rw [sectorSouth_inter_west ((mem_sectorSouth_iff z).mpr hs) hz]
  · simp only [hs, (mem_sectorWest_iff z).mp hz, ↓reduceIte]

/-- Formula for `sepVal` on `sectorNorth`. -/
theorem sepVal_of_mem_sectorNorth {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hz : z ∈ sectorNorth) :
    sepVal a ha0 ha1 z = sepCurveEta a ha0 ha1 (2 * Real.pi - z.1) - (2 * Real.pi - z.2) := by
  rw [sepVal_def]; by_cases hs : |z.1 - Real.pi| ≤ Real.pi - z.2
  · simp only [hs, ↓reduceIte]; rw [sectorSouth_inter_north ((mem_sectorSouth_iff z).mpr hs) hz]
    simp [show 2 * Real.pi - Real.pi = Real.pi by ring]
  · by_cases hw : |z.2 - Real.pi| ≤ Real.pi - z.1
    · simp only [hs, hw, ↓reduceIte]
      have he := sectorWest_inter_north ((mem_sectorWest_iff z).mpr hw) hz
      rw [show 2 * Real.pi - z.1 = z.2 by linarith, show 2 * Real.pi - z.2 = z.1 by linarith]
    · simp only [hs, hw, (mem_sectorNorth_iff z).mp hz, ↓reduceIte]

/-- Formula for `sepVal` on `sectorEast`. -/
theorem sepVal_of_mem_sectorEast {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hz : z ∈ sectorEast) :
    sepVal a ha0 ha1 z = sepCurveEta a ha0 ha1 (2 * Real.pi - z.2) - (2 * Real.pi - z.1) := by
  rw [sepVal_def]; by_cases hs : |z.1 - Real.pi| ≤ Real.pi - z.2
  · simp only [hs, ↓reduceIte]
    have he := sectorSouth_inter_east ((mem_sectorSouth_iff z).mpr hs) hz
    rw [show 2 * Real.pi - z.2 = z.1 by linarith, show 2 * Real.pi - z.1 = z.2 by linarith]
  · by_cases hw : |z.2 - Real.pi| ≤ Real.pi - z.1
    · simp only [hs, hw, ↓reduceIte]; rw [sectorWest_inter_east ((mem_sectorWest_iff z).mpr hw) hz]
      simp [show 2 * Real.pi - Real.pi = Real.pi by ring]
    · by_cases hn : |z.1 - Real.pi| ≤ z.2 - Real.pi
      · simp only [hs, hw, hn, ↓reduceIte]
        rw [sectorNorth_inter_east ((mem_sectorNorth_iff z).mpr hn) hz]
      · simp only [hs, hw, hn, ↓reduceIte]

/-- Continuity of `sepVal a ha0 ha1` on `ℝ × ℝ`. -/
theorem continuous_sepVal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (sepVal a ha0 ha1) := by
  have hc := continuous_sepCurveEta ha0 ha1
  have hclS : IsClosed sectorSouth := isClosed_le (by fun_prop) (by fun_prop)
  have hclW : IsClosed sectorWest := isClosed_le (by fun_prop) (by fun_prop)
  have hclN : IsClosed sectorNorth := isClosed_le (by fun_prop) (by fun_prop)
  have hclE : IsClosed sectorEast := isClosed_le (by fun_prop) (by fun_prop)
  have huniv : ((sectorSouth ∪ sectorWest) ∪ sectorNorth) ∪ sectorEast = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases mem_four_sectors z with h | h | h | h <;> tauto
  rw [← continuousOn_univ, ← huniv]
  refine (((((hc.comp continuous_fst).sub continuous_snd).continuousOn.congr
      fun _ hz ↦ sepVal_of_mem_sectorSouth ha0 ha1 hz).union_of_isClosed
      (((hc.comp continuous_snd).sub continuous_fst).continuousOn.congr
      fun _ hz ↦ sepVal_of_mem_sectorWest ha0 ha1 hz) hclS hclW).union_of_isClosed
      (((hc.comp (continuous_const.sub continuous_fst)).sub
      (continuous_const.sub continuous_snd)).continuousOn.congr
      fun _ hz ↦ sepVal_of_mem_sectorNorth ha0 ha1 hz) (hclS.union hclW) hclN).union_of_isClosed
      (((hc.comp (continuous_const.sub continuous_snd)).sub
      (continuous_const.sub continuous_fst)).continuousOn.congr
      fun _ hz ↦ sepVal_of_mem_sectorEast ha0 ha1 hz) ((hclS.union hclW).union hclN) hclE

/-- Invariance of `sepVal` under diagonal reflection `reflPlusSymm`. -/
theorem sepVal_reflPlusSymm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    sepVal a ha0 ha1 (reflPlusSymm z) = sepVal a ha0 ha1 z := by
  rcases mem_four_sectors z with h | h | h | h
  · rw [sepVal_of_mem_sectorSouth ha0 ha1 h, sepVal_of_mem_sectorWest ha0 ha1 h]; rfl
  · rw [sepVal_of_mem_sectorWest ha0 ha1 h, sepVal_of_mem_sectorSouth ha0 ha1 h]; rfl
  · rw [sepVal_of_mem_sectorNorth ha0 ha1 h, sepVal_of_mem_sectorEast ha0 ha1 h]; rfl
  · rw [sepVal_of_mem_sectorEast ha0 ha1 h, sepVal_of_mem_sectorNorth ha0 ha1 h]; rfl

/-- Invariance of `sepVal` under $\pi$-rotation `rotPiAroundPiPi` around `(Real.pi, Real.pi)`. -/
theorem sepVal_rotPiAroundPiPi {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    sepVal a ha0 ha1 (rotPiAroundPiPi z) = sepVal a ha0 ha1 z := by
  rcases mem_four_sectors z with h | h | h | h
  · rw [sepVal_of_mem_sectorSouth ha0 ha1 h,
      sepVal_of_mem_sectorNorth ha0 ha1 (rotPi_mem_sectorNorth.mpr h)]; simp [sub_sub_cancel]
  · rw [sepVal_of_mem_sectorWest ha0 ha1 h,
      sepVal_of_mem_sectorEast ha0 ha1 (rotPi_mem_sectorEast.mpr h)]; simp [sub_sub_cancel]
  · rw [sepVal_of_mem_sectorNorth ha0 ha1 h,
      sepVal_of_mem_sectorSouth ha0 ha1 (rotPi_mem_sectorSouth.mpr h)]; rfl
  · rw [sepVal_of_mem_sectorEast ha0 ha1 h,
      sepVal_of_mem_sectorWest ha0 ha1 ((by rw [← rotPi_mem_sectorEast, rotPiAroundPiPi_invol] :
        rotPiAroundPiPi z ∈ sectorWest ↔ z ∈ sectorEast).mpr h)]; rfl

/-- Invariance of `sepVal` under anti-diagonal reflection `reflAntiDiagPiPi` across
$x + y = 2\pi$. -/
theorem sepVal_reflAntiDiagPiPi {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    sepVal a ha0 ha1 (reflAntiDiagPiPi z) = sepVal a ha0 ha1 z := by
  change sepVal a ha0 ha1 (rotPiAroundPiPi (reflPlusSymm z)) = sepVal a ha0 ha1 z
  rw [sepVal_rotPiAroundPiPi, sepVal_reflPlusSymm]

end FourSectorsAndSepVal

section GlobalBasinAndTopology

/-- Global basin of attraction $A$ of `(Real.pi, Real.pi)`. -/
@[expose] noncomputable def basinA (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | sepVal a ha0 ha1 z < 0}
lemma basinA_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    basinA a ha0 ha1 = {z : ℝ × ℝ | sepVal a ha0 ha1 z < 0} := rfl
@[simp, grind =] lemma mem_basinA_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    z ∈ basinA a ha0 ha1 ↔ sepVal a ha0 ha1 z < 0 := Iff.rfl

/-- `basinA a ha0 ha1` is open in `ℝ × ℝ`. -/
theorem isOpen_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) : IsOpen (basinA a ha0 ha1) :=
  isOpen_lt (continuous_sepVal ha0 ha1) continuous_const

/-- The sink `(Real.pi, Real.pi)` belongs to `basinA a ha0 ha1`. -/
theorem pi_pi_mem_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (Real.pi, Real.pi) ∈ basinA a ha0 ha1 := by
  have hs : (Real.pi, Real.pi) ∈ sectorSouth := by simp
  rw [mem_basinA_iff, sepVal_of_mem_sectorSouth ha0 ha1 hs, sepCurveEta_pi, zero_sub]
  exact neg_lt_zero.mpr Real.pi_pos

private lemma symm_image_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hsep : ∀ z, sepVal a ha0 ha1 (Φ z) = sepVal a ha0 ha1 z)
    (hinv : ∀ z, Φ (Φ z) = z) : Φ '' basinA a ha0 ha1 = basinA a ha0 ha1 := by
  rw [Φ.image_eq_preimage_symm]; ext z
  have hsymm : Φ.symm z = Φ z := Φ.injective (by rw [Φ.apply_symm_apply, hinv])
  simp only [Set.mem_preimage, mem_basinA_iff, hsymm, hsep]

/-- Diagonal reflection `reflPlusSymm` preserves `basinA`. -/
theorem reflPlusSymm_image_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    reflPlusSymm '' basinA a ha0 ha1 = basinA a ha0 ha1 :=
  symm_image_basinA ha0 ha1 (sepVal_reflPlusSymm ha0 ha1) reflPlusSymm_invol

/-- $\pi$-rotation `rotPiAroundPiPi` around `(Real.pi, Real.pi)` preserves `basinA`. -/
theorem rotPiAroundPiPi_image_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    rotPiAroundPiPi '' basinA a ha0 ha1 = basinA a ha0 ha1 :=
  symm_image_basinA ha0 ha1 (sepVal_rotPiAroundPiPi ha0 ha1) rotPiAroundPiPi_invol

/-- Anti-diagonal reflection `reflAntiDiagPiPi` preserves `basinA`. -/
theorem reflAntiDiagPiPi_image_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    reflAntiDiagPiPi '' basinA a ha0 ha1 = basinA a ha0 ha1 :=
  symm_image_basinA ha0 ha1 (sepVal_reflAntiDiagPiPi ha0 ha1) reflAntiDiagPiPi_invol

private lemma squareSet_one_zero_subset_sectorSouth : squareSet 1 0 ⊆ sectorSouth := fun z hz ↦ by
  rw [mem_squareSet_iff] at hz
  simp only [Int.cast_one, Int.cast_zero, sub_self, mul_zero, zero_mul, add_zero] at hz
  rw [mem_sectorSouth_iff, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma abs_sepCurveEta_lt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ}
    (hx0 : 0 < x) (hx2 : x < 2 * Real.pi) :
    |sepCurveEta a ha0 ha1 x| < x ∧ |sepCurveEta a ha0 ha1 x| < 2 * Real.pi - x := by
  have h1 := sepCurveEta_sub_abs_lt ha0 ha1 le_rfl hx0 hx2.le
  have h2 := sepCurveEta_sub_abs_lt ha0 ha1 hx0.le hx2 le_rfl
  rw [sepCurveEta_zero, zero_sub, abs_neg, sub_zero] at h1
  rw [sepCurveEta_two_pi, sub_zero] at h2; exact ⟨h1, h2⟩

private lemma mem_squareSet_one_zero_of_sectorSouth_nonpos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hs : z ∈ sectorSouth) (hsep : sepVal a ha0 ha1 z ≤ 0) : z ∈ squareSet 1 0 := by
  rw [sepVal_of_mem_sectorSouth ha0 ha1 hs] at hsep; rw [mem_sectorSouth_iff, abs_le] at hs
  have hbd : -z.1 ≤ z.2 ∧ z.1 - 2 * Real.pi ≤ z.2 := by
    rcases le_or_gt z.1 0 with hx0 | hx0
    · have := sepCurveEta_of_le_zero ha0 ha1 hx0; exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    · rcases lt_or_ge z.1 (2 * Real.pi) with hx2 | hx2
      · obtain ⟨h1, h2⟩ := abs_sepCurveEta_lt ha0 ha1 hx0 hx2
        rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
      · have := sepCurveEta_of_two_pi_le ha0 ha1 hx2; exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  rw [mem_squareSet_iff]; simp only [Int.cast_one, Int.cast_zero, sub_self, mul_zero, zero_mul,
    add_zero, zero_sub]; exact ⟨hbd.1, by linarith, by linarith [hbd.2], by linarith⟩

private lemma sepVal_nonpos_subset_four_squares {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    {z : ℝ × ℝ | sepVal a ha0 ha1 z ≤ 0} ⊆
      squareSet 1 0 ∪ squareSet 1 1 ∪ squareSet 2 1 ∪ squareSet 2 0 := by
  intro z hz; change sepVal a ha0 ha1 z ≤ 0 at hz; rcases mem_four_sectors z with h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (mem_squareSet_one_zero_of_sectorSouth_nonpos ha0 ha1 h hz)))
  · have hm := mem_squareSet_one_zero_of_sectorSouth_nonpos ha0 ha1
      (reflPlusSymm_mem_sectorSouth.mpr h) (by rwa [sepVal_reflPlusSymm])
    rw [squareSet_one_one]
    exact Or.inl (Or.inl (Or.inr ⟨reflPlusSymm z, hm, reflPlusSymm_invol z⟩))
  · have hm := mem_squareSet_one_zero_of_sectorSouth_nonpos ha0 ha1
      (rotPi_mem_sectorSouth.mpr h) (by rwa [sepVal_rotPiAroundPiPi])
    rw [squareSet_two_one_eq_rotPiAroundPiPi]
    exact Or.inl (Or.inr ⟨rotPiAroundPiPi z, hm, rotPiAroundPiPi_invol z⟩)
  · have hm := mem_squareSet_one_zero_of_sectorSouth_nonpos ha0 ha1
      (reflAntiDiagPiPi_mem_sectorSouth.mpr h) (by rwa [sepVal_reflAntiDiagPiPi])
    rw [squareSet_two_zero_eq_reflAntiDiagPiPi]
    exact Or.inr ⟨reflAntiDiagPiPi z, hm, reflAntiDiagPiPi_invol z⟩

/-- Inclusion of `basinA a ha0 ha1` in the union of the four squares around `(Real.pi, Real.pi)`.
-/
theorem basinA_subset_four_squares {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    basinA a ha0 ha1 ⊆ squareSet 1 0 ∪ squareSet 1 1 ∪ squareSet 2 1 ∪ squareSet 2 0 :=
  fun _ hz ↦ sepVal_nonpos_subset_four_squares ha0 ha1 ((mem_basinA_iff _ _ _ _).mp hz).le

/-- Boundedness of `basinA a ha0 ha1` in `ℝ × ℝ`. -/
theorem isBounded_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Bornology.IsBounded (basinA a ha0 ha1) :=
  ((((isCompact_squareSet 1 0).union (isCompact_squareSet 1 1)).union
    (isCompact_squareSet 2 1)).union (isCompact_squareSet 2 0)).isBounded.subset
    (basinA_subset_four_squares ha0 ha1)

private lemma star_ray_sectorSouth {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hs : z ∈ sectorSouth) (hsep : sepVal a ha0 ha1 z ≤ 0) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : (1 - t) • (Real.pi, Real.pi) + t • z ∈ basinA a ha0 ha1 := by
  let w : ℝ × ℝ := (1 - t) • (Real.pi, Real.pi) + t • z
  have hw1 : w.1 = (1 - t) * Real.pi + t * z.1 := by simp [w]
  have hw2 : w.2 = (1 - t) * Real.pi + t * z.2 := by simp [w]
  have hws : w ∈ sectorSouth := by
    rw [mem_sectorSouth_iff] at hs ⊢
    rw [hw1, hw2, show (1 - t) * Real.pi + t * z.1 - Real.pi = t * (z.1 - Real.pi) by ring,
      show Real.pi - ((1 - t) * Real.pi + t * z.2) = t * (Real.pi - z.2) by ring,
      abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left hs ht.1
  rw [mem_basinA_iff, sepVal_of_mem_sectorSouth ha0 ha1 hws]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [w, Real.pi_pos]
  · have hsq := (mem_squareSet_iff 1 0 z).mp
      (mem_squareSet_one_zero_of_sectorSouth_nonpos ha0 ha1 hs hsep)
    simp only [Int.cast_one, Int.cast_zero] at hsq
    have hz1 : z.1 ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    have hw1m : w.1 ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨by nlinarith [Real.pi_pos, ht.2, hz1.1], by nlinarith [Real.pi_pos, ht.2, hz1.2]⟩
    rw [sepVal_of_mem_sectorSouth ha0 ha1 hs] at hsep
    rcases eq_or_ne z.1 Real.pi with hzpi | hzne
    · rw [hzpi, sepCurveEta_pi] at hsep; rw [hw1, hzpi, show (1 - t) * Real.pi + t * Real.pi =
        Real.pi by ring, sepCurveEta_pi, zero_sub, neg_lt_zero, hw2]; nlinarith [Real.pi_pos, ht.2]
    · have hne : w.1 ≠ z.1 := by rw [hw1]; intro h; exact hzne (by nlinarith [sub_pos.mpr ht.2])
      have hstrict : |sepCurveEta a ha0 ha1 w.1 - sepCurveEta a ha0 ha1 z.1| < |w.1 - z.1| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
          exact sepCurveEta_sub_abs_lt ha0 ha1 hw1m.1 hlt hz1.2
        · rw [abs_sub_comm (sepCurveEta _ _ _ w.1), abs_of_pos (sub_pos.mpr hgt)]
          exact sepCurveEta_sub_abs_lt ha0 ha1 hz1.1 hgt hw1m.2
      have hle1 := (le_abs_self _).trans_lt ((show |w.1 - z.1| = (1 - t) * |z.1 - Real.pi| by
        rw [hw1, show (1 - t) * Real.pi + t * z.1 - z.1 = -(1 - t) * (z.1 - Real.pi) by ring,
          abs_mul, abs_neg, abs_of_nonneg (by linarith [ht.2])]) ▸ hstrict)
      rw [mem_sectorSouth_iff] at hs
      have := mul_le_mul_of_nonneg_left hs (by linarith [ht.2] : 0 ≤ 1 - t); rw [hw2]; linarith

private lemma star_ray_mem_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hsep : sepVal a ha0 ha1 z ≤ 0) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (1 - t) • (Real.pi, Real.pi) + t • z ∈ basinA a ha0 ha1 := by
  have sym : ∀ {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)},
      (Φ ((1 - t) • (Real.pi, Real.pi) + t • z) = (1 - t) • (Real.pi, Real.pi) + t • Φ z) →
      (∀ w, sepVal a ha0 ha1 (Φ w) = sepVal a ha0 ha1 w) → Φ z ∈ sectorSouth →
      (1 - t) • (Real.pi, Real.pi) + t • z ∈ basinA a ha0 ha1 := fun hray hs hf ↦ by
    have := star_ray_sectorSouth ha0 ha1 hf (by rwa [hs]) ht
    rwa [← hray, mem_basinA_iff, hs] at this
  rcases mem_four_sectors z with h | h | h | h
  · exact star_ray_sectorSouth ha0 ha1 h hsep ht
  · exact sym (Prod.ext rfl rfl) (sepVal_reflPlusSymm ha0 ha1) (reflPlusSymm_mem_sectorSouth.mpr h)
  · exact sym (Prod.ext (by simp; ring) (by simp; ring)) (sepVal_rotPiAroundPiPi ha0 ha1)
      (rotPi_mem_sectorSouth.mpr h)
  · exact sym (Prod.ext (by simp; ring) (by simp; ring)) (sepVal_reflAntiDiagPiPi ha0 ha1)
      (reflAntiDiagPiPi_mem_sectorSouth.mpr h)

/-- `basinA a ha0 ha1` is star-convex with respect to `(Real.pi, Real.pi)`. -/
theorem starConvex_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StarConvex ℝ (Real.pi, Real.pi) (basinA a ha0 ha1) := by
  intro z hz u v hu hv huv; rcases eq_or_lt_of_le hv with rfl | _
  · rw [show u = 1 by linarith, one_smul, zero_smul, add_zero]; exact pi_pi_mem_basinA ha0 ha1
  · rcases eq_or_lt_of_le hu with rfl | _
    · rw [show v = 1 by linarith, zero_smul, one_smul, zero_add]; exact hz
    · rw [show u = 1 - v by linarith]
      exact star_ray_mem_basinA ha0 ha1 (le_of_lt hz) ⟨hv, by linarith⟩

/-- `basinA a ha0 ha1` is a contractible topological space. -/
theorem contractibleSpace_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    ContractibleSpace (basinA a ha0 ha1) :=
  (starConvex_basinA ha0 ha1).contractibleSpace ⟨_, pi_pi_mem_basinA ha0 ha1⟩

/-- `basinA a ha0 ha1` is simply connected as a topological space. -/
theorem simplyConnectedSpace_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    SimplyConnectedSpace (basinA a ha0 ha1) :=
  let _ : ContractibleSpace (basinA a ha0 ha1) := contractibleSpace_basinA ha0 ha1
  SimplyConnectedSpace.ofContractible _

/-- `basinA a ha0 ha1` satisfies `IsSimplyConnected`. -/
theorem isSimplyConnected_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsSimplyConnected (basinA a ha0 ha1) := simplyConnectedSpace_basinA ha0 ha1

/-- `basinA a ha0 ha1` is connected. -/
theorem isConnected_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsConnected (basinA a ha0 ha1) := (isSimplyConnected_basinA ha0 ha1).isPathConnected.isConnected

/-- Exact characterization of `closure (basinA a ha0 ha1)` as `{z | sepVal a ha0 ha1 z ≤ 0}`. -/
theorem closure_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    closure (basinA a ha0 ha1) = {z : ℝ × ℝ | sepVal a ha0 ha1 z ≤ 0} := by
  refine subset_antisymm ((isClosed_le (continuous_sepVal ha0 ha1)
    continuous_const).closure_subset_iff.mpr fun _ hz ↦ le_of_lt hz) fun z hz ↦ ?_
  let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ht_mem : ∀ n : ℕ, t n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨by linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ n + 2) hn.le],
      by linarith [div_pos zero_lt_one hn]⟩
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 1) := by
    simpa [t] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact mem_closure_of_tendsto (by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).smul
      (tendsto_const_nhds (x := (Real.pi, Real.pi)))).add
      (ht_lim.smul (tendsto_const_nhds (x := z))))
    (Filter.Eventually.of_forall fun n ↦ star_ray_mem_basinA ha0 ha1 hz (ht_mem n))

private lemma not_mem_interior_closure_sectorSouth {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hs : z ∈ sectorSouth) (h0 : sepVal a ha0 ha1 z = 0)
    (hint : z ∈ interior (closure (basinA a ha0 ha1))) : False := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (z.1, z.2 - 1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 z) := by
    simpa using
      (tendsto_const_nhds (x := z.1)).prodMk_nhds ((tendsto_const_nhds (x := z.2)).sub hinv)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim (isOpen_interior.mem_nhds hint))
  have hw_cl : (z.1, z.2 - 1 / ((N : ℝ) + 1)) ∈ closure (basinA a ha0 ha1) :=
    interior_subset (hN N le_rfl)
  rw [closure_basinA ha0 ha1, Set.mem_ofPred_eq] at hw_cl
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  have hws : (z.1, z.2 - 1 / ((N : ℝ) + 1)) ∈ sectorSouth := by
    rw [mem_sectorSouth_iff] at hs ⊢; change |z.1 - Real.pi| ≤ Real.pi - (z.2 - 1 / ((N : ℝ) + 1))
    linarith
  rw [sepVal_of_mem_sectorSouth ha0 ha1 hs] at h0
  rw [sepVal_of_mem_sectorSouth ha0 ha1 hws] at hw_cl
  change sepCurveEta a ha0 ha1 z.1 - (z.2 - 1 / ((N : ℝ) + 1)) ≤ 0 at hw_cl; linarith

/-- Regularity of `basinA`: `interior (closure (basinA a ha0 ha1)) = basinA a ha0 ha1`. -/
theorem interior_closure_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    interior (closure (basinA a ha0 ha1)) = basinA a ha0 ha1 := by
  refine subset_antisymm ?_ (interior_maximal subset_closure (isOpen_basinA ha0 ha1))
  intro z hz; have hle : sepVal a ha0 ha1 z ≤ 0 := by
    have hcl := interior_subset hz; rwa [closure_basinA ha0 ha1] at hcl
  refine lt_of_le_of_ne hle fun h0 ↦ ?_
  have hsym : ∀ (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Φ '' basinA a ha0 ha1 = basinA a ha0 ha1 →
      Φ z ∈ interior (closure (basinA a ha0 ha1)) := fun Φ himg ↦ by
    have : Φ '' interior (closure (basinA a ha0 ha1)) = interior (closure (basinA a ha0 ha1)) := by
      rw [Φ.image_interior, Φ.image_closure, himg]
    exact this ▸ Set.mem_image_of_mem _ hz
  rcases mem_four_sectors z with h | h | h | h
  · exact not_mem_interior_closure_sectorSouth ha0 ha1 h h0 hz
  · exact not_mem_interior_closure_sectorSouth ha0 ha1 (reflPlusSymm_mem_sectorSouth.mpr h)
      (by rwa [sepVal_reflPlusSymm]) (hsym reflPlusSymm (reflPlusSymm_image_basinA ha0 ha1))
  · exact not_mem_interior_closure_sectorSouth ha0 ha1 (rotPi_mem_sectorSouth.mpr h)
      (by rwa [sepVal_rotPiAroundPiPi])
      (hsym rotPiAroundPiPi (rotPiAroundPiPi_image_basinA ha0 ha1))
  · exact not_mem_interior_closure_sectorSouth ha0 ha1 (reflAntiDiagPiPi_mem_sectorSouth.mpr h)
      (by rwa [sepVal_reflAntiDiagPiPi])
      (hsym reflAntiDiagPiPi (reflAntiDiagPiPi_image_basinA ha0 ha1))

/-- Exact zero-level characterization `frontier (basinA a ha0 ha1) = {z | sepVal a ha0 ha1 z = 0}`.
-/
theorem frontier_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    frontier (basinA a ha0 ha1) = {z : ℝ × ℝ | sepVal a ha0 ha1 z = 0} := by
  rw [frontier, (isOpen_basinA ha0 ha1).interior_eq, closure_basinA ha0 ha1]
  ext z; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_basinA_iff, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

private lemma mem_separatrixEta_iff_sectorSouth_sepVal_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (z : ℝ × ℝ) : z ∈ separatrixEta a ha0 ha1 ↔ z ∈ sectorSouth ∧ sepVal a ha0 ha1 z = 0 := by
  constructor
  · intro hz; have hs : z ∈ sectorSouth := by
      rw [separatrixEta_eq_graph ha0 ha1] at hz; rcases eq_or_lt_of_le hz.1.1 with hx0 | hx0
      · rw [mem_sectorSouth_iff, ← hx0, hz.2, ← hx0, sepCurveEta_zero]; simp
      · rcases eq_or_lt_of_le hz.1.2 with hx2 | hx2
        · rw [mem_sectorSouth_iff, hx2, hz.2, hx2, sepCurveEta_two_pi,
            show 2 * Real.pi - Real.pi = Real.pi by ring, abs_of_pos Real.pi_pos, sub_zero]
        · exact squareSet_one_zero_subset_sectorSouth (interior_subset
            ((Prod.ext rfl hz.2 : z = (z.1, sepCurveEta a ha0 ha1 z.1)) ▸
              sepCurveEta_mem_interior_squareSet ha0 ha1 ⟨hx0, hx2⟩))
    rw [separatrixEta_eq_graph ha0 ha1] at hz
    exact ⟨hs, by rw [sepVal_of_mem_sectorSouth ha0 ha1 hs, hz.2, sub_self]⟩
  · rintro ⟨hs, h0⟩; have hsq := (mem_squareSet_iff 1 0 z).mp
      (mem_squareSet_one_zero_of_sectorSouth_nonpos ha0 ha1 hs h0.le)
    rw [sepVal_of_mem_sectorSouth ha0 ha1 hs, sub_eq_zero] at h0
    rw [separatrixEta_eq_graph ha0 ha1]; simp only [Int.cast_one, Int.cast_zero] at hsq
    exact ⟨⟨by linarith, by linarith⟩, h0.symm⟩

/-- Exact characterization of `frontier (basinA a ha0 ha1)` as the union of `separatrixEta` and
its symmetry images. -/
theorem frontier_basinA_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    frontier (basinA a ha0 ha1) =
      separatrixEta a ha0 ha1 ∪ reflPlusSymm '' separatrixEta a ha0 ha1 ∪
        rotPiAroundPiPi '' separatrixEta a ha0 ha1 ∪
        reflAntiDiagPiPi '' separatrixEta a ha0 ha1 := by
  let P := mem_separatrixEta_iff_sectorSouth_sepVal_zero ha0 ha1
  rw [frontier_basinA ha0 ha1]; ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · intro h0; rcases mem_four_sectors z with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ((P z).mpr ⟨h, h0⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨reflPlusSymm z, (P _).mpr
        ⟨reflPlusSymm_mem_sectorSouth.mpr h, by rwa [sepVal_reflPlusSymm]⟩, reflPlusSymm_invol z⟩))
    · exact Or.inl (Or.inr ⟨rotPiAroundPiPi z, (P _).mpr
        ⟨rotPi_mem_sectorSouth.mpr h, by rwa [sepVal_rotPiAroundPiPi]⟩, rotPiAroundPiPi_invol z⟩)
    · exact Or.inr ⟨reflAntiDiagPiPi z, (P _).mpr
        ⟨reflAntiDiagPiPi_mem_sectorSouth.mpr h, by rwa [sepVal_reflAntiDiagPiPi]⟩,
        reflAntiDiagPiPi_invol z⟩
  · rintro (((hz | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
    · exact ((P z).mp hz).2
    · rw [sepVal_reflPlusSymm]; exact ((P w).mp hw).2
    · rw [sepVal_rotPiAroundPiPi]; exact ((P w).mp hw).2
    · rw [sepVal_reflAntiDiagPiPi]; exact ((P w).mp hw).2

/-- Compactness of `closure (basinA a ha0 ha1)`. -/
theorem isCompact_closure_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsCompact (closure (basinA a ha0 ha1)) :=
  ((((isCompact_squareSet 1 0).union (isCompact_squareSet 1 1)).union
    (isCompact_squareSet 2 1)).union (isCompact_squareSet 2 0)).of_isClosed_subset isClosed_closure
    (by rw [closure_basinA ha0 ha1]; exact sepVal_nonpos_subset_four_squares ha0 ha1)

/-- Compactness of `frontier (basinA a ha0 ha1)`. -/
theorem isCompact_frontier_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsCompact (frontier (basinA a ha0 ha1)) :=
  (isCompact_closure_basinA ha0 ha1).of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- Upper-left diagonal edge $L = \{(x, y) : x \in (0, \pi],\, y = x\}$ of `squareSet 1 0`. -/
@[expose] noncomputable def diagEdgeL : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Ioc 0 Real.pi ∧ z.2 = z.1}
lemma diagEdgeL_def : diagEdgeL = {z : ℝ × ℝ | z.1 ∈ Set.Ioc 0 Real.pi ∧ z.2 = z.1} := rfl
@[simp, grind =] lemma mem_diagEdgeL_iff (z : ℝ × ℝ) :
    z ∈ diagEdgeL ↔ z.1 ∈ Set.Ioc 0 Real.pi ∧ z.2 = z.1 := Iff.rfl

/-- Upper-right diagonal edge $L' = \{(x, y) : x \in [\pi, 2\pi),\, y = 2\pi - x\}$ of
`squareSet 1 0`. -/
@[expose] noncomputable def diagEdgeR' : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Ico Real.pi (2 * Real.pi) ∧ z.2 = 2 * Real.pi - z.1}
lemma diagEdgeR'_def :
    diagEdgeR' = {z : ℝ × ℝ | z.1 ∈ Set.Ico Real.pi (2 * Real.pi) ∧ z.2 = 2 * Real.pi - z.1} := rfl
@[simp, grind =] lemma mem_diagEdgeR'_iff (z : ℝ × ℝ) :
    z ∈ diagEdgeR' ↔ z.1 ∈ Set.Ico Real.pi (2 * Real.pi) ∧ z.2 = 2 * Real.pi - z.1 := Iff.rfl

/-- Intersection of `basinA a ha0 ha1` with `interior (squareSet 1 0)` equals `squareSetPlus`. -/
theorem basinA_inter_interior_squareSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    basinA a ha0 ha1 ∩ interior (squareSet 1 0) = squareSetPlus a ha0 ha1 := by
  ext z; simp only [Set.mem_inter_iff, mem_basinA_iff, mem_squareSetPlus_iff]
  have hmem := fun h : z ∈ interior (squareSet 1 0) ↦ sepVal_of_mem_sectorSouth ha0 ha1
    (squareSet_one_zero_subset_sectorSouth (interior_subset h))
  exact ⟨fun ⟨hzA, hi⟩ ↦ ⟨hi, by rwa [hmem hi, sub_lt_zero] at hzA⟩,
    fun ⟨hi, hlt⟩ ↦ ⟨by rwa [hmem hi, sub_lt_zero], hi⟩⟩

/-- Exact decomposition of `basinA a ha0 ha1 ∩ squareSet 1 0` as
`squareSetPlus a ha0 ha1 ∪ diagEdgeL ∪ diagEdgeR'`. -/
theorem basinA_inter_squareSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    basinA a ha0 ha1 ∩ squareSet 1 0 = squareSetPlus a ha0 ha1 ∪ diagEdgeL ∪ diagEdgeR' := by
  ext z; simp only [Set.mem_inter_iff, mem_basinA_iff, Set.mem_union, mem_squareSetPlus_iff,
    mem_diagEdgeL_iff, mem_diagEdgeR'_iff]
  have hmem : ∀ hzsq : z ∈ squareSet 1 0,
      sepVal a ha0 ha1 z < 0 ↔ sepCurveEta a ha0 ha1 z.1 < z.2 := fun hzsq ↦ by
    rw [sepVal_of_mem_sectorSouth ha0 ha1 (squareSet_one_zero_subset_sectorSouth hzsq), sub_lt_zero]
  have hsq_edge : ∀ {y}, y = z.1 ∧ z.1 ≤ Real.pi ∨ y = 2 * Real.pi - z.1 ∧ Real.pi ≤ z.1 →
      z.2 = y → 0 ≤ z.1 → z.1 ≤ 2 * Real.pi → z ∈ squareSet 1 0 := fun hor hy hx0 hx2 ↦ by
    rw [mem_squareSet_iff, hy]; simp only [Int.cast_one, Int.cast_zero]
    rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · rintro ⟨hzA, hzsq⟩; rw [hmem hzsq] at hzA
    have huv := (mem_squareSet_iff_uv 1 0 z).mp hzsq
    have hzsq' := (mem_squareSet_iff 1 0 z).mp hzsq
    simp only [Int.cast_one, Int.cast_zero, sub_self, mul_zero, zero_mul, zero_sub,
      mul_one] at huv hzsq'
    have h0_lt_u : 0 < uCoord z := lt_of_le_of_ne huv.1 fun hu0 ↦ by
      rw [uCoord_def] at hu0; rcases eq_or_lt_of_le (by linarith : 0 ≤ z.1) with hzx | hzx
      · rw [← hzx, sepCurveEta_zero] at hzA; linarith
      · have := (abs_sepCurveEta_lt ha0 ha1 hzx (by linarith [Real.pi_pos])).1
        rw [abs_lt] at this; linarith
    have hv_gt : -2 * Real.pi < vCoord z := lt_of_le_of_ne (by linarith [huv.2.2.1]) fun hv0 ↦ by
      rw [vCoord_def] at hv0; rcases eq_or_lt_of_le (by linarith : z.1 ≤ 2 * Real.pi) with hzx | hzx
      · rw [hzx, sepCurveEta_two_pi] at hzA; linarith
      · have := (abs_sepCurveEta_lt ha0 ha1 (by linarith [Real.pi_pos]) hzx).2
        rw [abs_lt] at this; linarith
    rcases eq_or_lt_of_le huv.2.1 with hu2 | hu2
    · right; rw [uCoord_def] at hu2; exact ⟨⟨by linarith, lt_of_le_of_ne (by linarith) fun h2 ↦ by
        rw [h2, sepCurveEta_two_pi] at hzA; linarith⟩, by linarith⟩
    · rcases eq_or_lt_of_le huv.2.2.2 with hv0 | hv0
      · left; right; rw [vCoord_def] at hv0; exact ⟨⟨lt_of_le_of_ne (by linarith) fun h0 ↦ by
          rw [← h0, sepCurveEta_zero] at hzA; linarith, by linarith⟩, by linarith⟩
      · left; left; refine ⟨(mem_interior_squareSet_iff_uv 1 0 z).mpr ?_, hzA⟩
        simp only [Int.cast_one, Int.cast_zero, sub_self, mul_zero, zero_mul, zero_sub, mul_one]
        exact ⟨h0_lt_u, hu2, by linarith, hv0⟩
  · rintro ((⟨hzint, hlt⟩ | ⟨⟨hx0, hxpi⟩, hz2⟩) | ⟨⟨hxpi, hx2⟩, hy⟩)
    · exact ⟨(hmem (interior_subset hzint)).mpr hlt, interior_subset hzint⟩
    · have hzsq := hsq_edge (Or.inl ⟨rfl, hxpi⟩) hz2 hx0.le (hxpi.trans (by linarith [Real.pi_pos]))
      refine ⟨(hmem hzsq).mpr ?_, hzsq⟩; rw [hz2]; rcases eq_or_lt_of_le hxpi with hpi | hlt
      · rw [hpi, sepCurveEta_pi]; exact Real.pi_pos
      · have h := (abs_sepCurveEta_lt ha0 ha1 hx0 (hlt.trans (by linarith [Real.pi_pos]))).1
        rw [abs_lt] at h; exact h.2
    · have hzsq := hsq_edge (Or.inr ⟨rfl, hxpi⟩) hy (Real.pi_pos.le.trans hxpi) hx2.le
      refine ⟨(hmem hzsq).mpr ?_, hzsq⟩; rw [hy]; rcases eq_or_lt_of_le hxpi with hpi | hpi
      · rw [← hpi, sepCurveEta_pi]; linarith [Real.pi_pos]
      · have h := (abs_sepCurveEta_lt ha0 ha1 (Real.pi_pos.trans hpi) hx2).2
        rw [abs_lt] at h; linarith

/-- Exact quadrant decomposition of `basinA a ha0 ha1` into `basinA ∩ squareSet 1 0` and its
three symmetry images under `reflPlusSymm`, `rotPiAroundPiPi`, and `reflAntiDiagPiPi`. -/
theorem basinA_eq_four_quadrants {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    basinA a ha0 ha1 =
      (basinA a ha0 ha1 ∩ squareSet 1 0) ∪
      reflPlusSymm '' (basinA a ha0 ha1 ∩ squareSet 1 0) ∪
      rotPiAroundPiPi '' (basinA a ha0 ha1 ∩ squareSet 1 0) ∪
      reflAntiDiagPiPi '' (basinA a ha0 ha1 ∩ squareSet 1 0) := by
  rw [Set.image_inter reflPlusSymm.injective, reflPlusSymm_image_basinA ha0 ha1,
    ← squareSet_one_one, Set.image_inter rotPiAroundPiPi.injective,
    rotPiAroundPiPi_image_basinA ha0 ha1, ← squareSet_two_one_eq_rotPiAroundPiPi,
    Set.image_inter reflAntiDiagPiPi.injective, reflAntiDiagPiPi_image_basinA ha0 ha1,
    ← squareSet_two_zero_eq_reflAntiDiagPiPi]
  ext z; simp only [Set.mem_union, Set.mem_inter_iff]
  constructor
  · intro hz; rcases basinA_subset_four_squares ha0 ha1 hz with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl ⟨hz, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h⟩))
    · exact Or.inl (Or.inr ⟨hz, h⟩)
    · exact Or.inr ⟨hz, h⟩
  · rintro (((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz

end GlobalBasinAndTopology

section StrongInvarianceAndFixedPoints

/-- Strong invariance of `frontier (basinA a ha0 ha1)` under `stepMap a`. -/
theorem stepMap_image_frontier_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    stepMap a '' frontier (basinA a ha0 ha1) = frontier (basinA a ha0 ha1) := by
  rw [frontier_basinA_eq ha0 ha1, Set.image_union, Set.image_union, Set.image_union,
    stepMap_image_separatrixEta ha0 ha1,
    equivariant_image_eq (stepMap_reflPlusSymm a) (stepMap_image_separatrixEta ha0 ha1),
    equivariant_image_eq (stepMap_rotPiAroundPiPi a) (stepMap_image_separatrixEta ha0 ha1),
    equivariant_image_eq (stepMap_reflAntiDiagPiPi a) (stepMap_image_separatrixEta ha0 ha1)]

private lemma isFixedPt_pi_pi' (a : ℝ) : stepMap a (Real.pi, Real.pi) = (Real.pi, Real.pi) := by
  have h := isFixedPt_stepMap_fixedPtP3 a 0 0; rwa [fixedPtP3_zero_zero] at h

/-- Strong invariance of `basinA a ha0 ha1` under `stepMap a`. -/
theorem stepMap_image_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    stepMap a '' basinA a ha0 ha1 = basinA a ha0 ha1 := by
  let H := stepHomeomorph a ha0 ha1
  have hfn : ⇑H = stepMap a := funext (stepHomeomorph_apply a ha0 ha1)
  have hfront_fwd : H '' frontier (basinA a ha0 ha1) = frontier (basinA a ha0 ha1) := by
    rw [hfn, stepMap_image_frontier_basinA ha0 ha1]
  have hfront_bwd : H.symm '' frontier (basinA a ha0 ha1) = frontier (basinA a ha0 ha1) := by
    conv_lhs => rw [← hfront_fwd]
    rw [← Set.image_comp]; simp [H]
  have hsub : ∀ (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), G (Real.pi, Real.pi) = (Real.pi, Real.pi) →
      G '' frontier (basinA a ha0 ha1) = frontier (basinA a ha0 ha1) →
      G '' basinA a ha0 ha1 ⊆ basinA a ha0 ha1 := fun G hfix hfr ↦ by
    refine ((isConnected_basinA ha0 ha1).isPreconnected.image G
      G.continuous.continuousOn).subset_of_closure_inter_subset (isOpen_basinA ha0 ha1)
      ⟨_, ⟨⟨_, pi_pi_mem_basinA ha0 ha1, hfix⟩, pi_pi_mem_basinA ha0 ha1⟩⟩ ?_
    rintro w ⟨hw_cl, z, _, hzw⟩; by_contra hnot
    have hw_fr : G z ∈ frontier (basinA a ha0 ha1) :=
      ⟨hzw ▸ hw_cl, by rw [hzw, (isOpen_basinA ha0 ha1).interior_eq]; exact hnot⟩
    rw [← hfr] at hw_fr; rcases hw_fr with ⟨z', hz'fr, hzeq⟩
    exact (G.injective hzeq ▸ hz'fr).2 (by rwa [(isOpen_basinA ha0 ha1).interior_eq])
  have hfwd := hsub H (by rw [hfn, isFixedPt_pi_pi']) hfront_fwd
  have hbwd := hsub H.symm (H.injective (by rw [H.apply_symm_apply, hfn, isFixedPt_pi_pi']))
    hfront_bwd
  refine subset_antisymm (by rwa [← hfn]) fun w hw ↦
    ⟨H.symm w, hbwd (Set.mem_image_of_mem _ hw), by rw [← hfn, H.apply_symm_apply]⟩

private lemma mem_stableSet_of_iterate_smallSquare2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} {N : ℕ} (hmem : (stepMap a)^[N] z ∈ smallSquare2)
    (hne : (stepMap a)^[N] z ≠ (Real.pi, 0)) : z ∈ stableSet a (Real.pi, Real.pi) := by
  rw [mem_stableSet_iff, ← Filter.tendsto_add_atTop_iff_nat N]
  exact (tendsto_stepMap_iterate_smallSquare2 ha0 ha1 hmem hne).congr
    fun n ↦ (Function.iterate_add_apply (stepMap a) n N z).symm

private lemma exists_nat_ge_of_add_mul_pos {f : ℕ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ n : ℕ, f 0 + n * δ ≤ f n) : ∃ N : ℕ, c ≤ f N :=
  let ⟨N, hN⟩ := exists_nat_gt ((c - f 0) / δ); ⟨N, by linarith [(div_lt_iff₀ hδ).mp hN, hstep N]⟩

/-- The upper-left diagonal edge `diagEdgeL` lies inside `stableSet a (Real.pi, Real.pi)`. -/
theorem diagEdgeL_subset_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    diagEdgeL ⊆ stableSet a (Real.pi, Real.pi) := by
  intro z hz; rw [mem_diagEdgeL_iff] at hz
  have horb : ∀ n : ℕ, ((stepMap a)^[n] z).1 ∈ Set.Ioc 0 Real.pi ∧
      ((stepMap a)^[n] z).2 = ((stepMap a)^[n] z).1 := fun n ↦ by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hsq := (mem_squareSet_iff 1 0 (stepMap a ((stepMap a)^[n] z))).mp
        (mapsTo_stepMap_squareSet ha0 ha1 1 0 (by
          rw [mem_squareSet_iff, ih.2]; simp only [Int.cast_one, Int.cast_zero]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [ih.1.1, ih.1.2]))
      have hlp : stepMap a ((stepMap a)^[n] z) ∈ linePlus 0 :=
        stepMap_image_linePlus a 0 ▸ ⟨_, by rw [mem_linePlus_iff, ih.2]; simp, rfl⟩
      rw [mem_linePlus_iff] at hlp; simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hlp
      have hfst : ((stepMap a)^[n] z).1 ≤ (stepMap a ((stepMap a)^[n] z)).1 := by
        rw [stepMap_fst, fMap_def, ih.2]
        have := Real.sin_nonneg_of_nonneg_of_le_pi ih.1.1.le ih.1.2; nlinarith
      simp only [Int.cast_one, Int.cast_zero] at hsq
      exact ⟨⟨ih.1.1.trans_le hfst, by linarith⟩, hlp⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Real.pi / 2 ≤ ((stepMap a)^[N] z).1 := by
    by_contra hnot; push Not at hnot; let δ : ℝ := 3 * a * Real.sin z.1
    have hδ : 0 < δ := mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hz.1.1
      ((by simpa using hnot 0 : z.1 < Real.pi / 2).trans (half_lt_self Real.pi_pos)))
    obtain ⟨N, hN⟩ := exists_nat_ge_of_add_mul_pos (f := fun n ↦ ((stepMap a)^[n] z).1)
      (c := Real.pi / 2) hδ fun n ↦ by
        rw [Function.iterate_zero_apply]; induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', stepMap_fst, fMap_def, (horb n).2]
          have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hz.1.1])
            (hnot n).le (le_trans (le_add_of_nonneg_right
              (mul_nonneg (Nat.cast_nonneg n) hδ.le)) ih)
          have : δ ≤ 2 * a * Real.sin ((stepMap a)^[n] z).1 +
              a * Real.sin ((stepMap a)^[n] z).1 := by dsimp [δ]; nlinarith
          push_cast; linarith
    exact absurd hN (not_le_of_gt (hnot N))
  exact mem_stableSet_of_iterate_smallSquare2 ha0 ha1 (by
    rw [mem_smallSquare2_iff_uv, uCoord_def, vCoord_def, (horb N).2]
    exact ⟨by linarith, by linarith [(horb N).1.2], by linarith [Real.pi_pos], by linarith⟩)
    (fun h ↦ by have := congr_arg Prod.snd h; rw [(horb N).2] at this; linarith [(horb N).1.1])

/-- The upper-right diagonal edge `diagEdgeR'` lies inside `stableSet a (Real.pi, Real.pi)`. -/
theorem diagEdgeR'_subset_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    diagEdgeR' ⊆ stableSet a (Real.pi, Real.pi) := by
  intro z hz; rw [mem_diagEdgeR'_iff] at hz
  have horb : ∀ n : ℕ, uCoord ((stepMap a)^[n] z) = 2 * Real.pi ∧
      -2 * Real.pi < vCoord ((stepMap a)^[n] z) ∧ vCoord ((stepMap a)^[n] z) ≤ 0 := fun n ↦ by
    induction n with
    | zero => rw [Function.iterate_zero_apply, uCoord_def, vCoord_def, hz.2]
              exact ⟨by ring, by linarith [hz.1.2], by linarith [hz.1.1]⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hu : uCoord (stepMap a ((stepMap a)^[n] z)) = 2 * Real.pi := by
        have hlm : stepMap a ((stepMap a)^[n] z) ∈ lineMinus 1 := stepMap_image_lineMinus a 1 ▸
          ⟨_, (mem_lineMinus_iff_uCoord 1 _).mpr (by simpa using ih.1), rfl⟩
        simpa using (mem_lineMinus_iff_uCoord 1 _).mp hlm
      have hsq := (mem_squareSet_iff_uv 1 0 (stepMap a ((stepMap a)^[n] z))).mp
        (mapsTo_stepMap_squareSet ha0 ha1 1 0 ((mem_squareSet_iff_uv 1 0 _).mpr (by
          simp only [Int.cast_one, Int.cast_zero, sub_self, mul_zero, zero_mul, mul_one]
          exact ⟨by linarith [Real.pi_pos, ih.1], ih.1.le, by linarith [ih.2.1], ih.2.2⟩)))
      have hv_inc : vCoord ((stepMap a)^[n] z) ≤ vCoord (stepMap a ((stepMap a)^[n] z)) := by
        rw [vCoord_stepMap_half, ih.1, show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
        have hsin : Real.sin (vCoord ((stepMap a)^[n] z) / 2) ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ih.2.2]) (by linarith [ih.2.1])
        nlinarith
      simp only [Int.cast_one, Int.cast_zero, sub_self, mul_zero, zero_mul, mul_one] at hsq
      exact ⟨hu, ih.2.1.trans_le hv_inc, hsq.2.2.2⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -Real.pi ≤ vCoord ((stepMap a)^[N] z) := by
    by_contra hnot; push Not at hnot
    have hv0_gt : -2 * Real.pi < vCoord z := by simpa using (horb 0).2.1
    let δ : ℝ := -(2 * a * Real.sin (vCoord z / 2))
    have hδ : 0 < δ := by
      have : Real.sin (vCoord z / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
        (by linarith [Real.pi_pos, show vCoord z < -Real.pi from by simpa using hnot 0])
        (by linarith)
      dsimp [δ]; nlinarith
    have hsin_eq : ∀ u : ℝ, Real.sin u = -Real.sin (u + Real.pi) := fun u ↦ by
      rw [Real.sin_add_pi, neg_neg]
    obtain ⟨N, hN⟩ := exists_nat_ge_of_add_mul_pos (f := fun n ↦ vCoord ((stepMap a)^[n] z))
      (c := -Real.pi) hδ fun n ↦ by
        rw [Function.iterate_zero_apply]; induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', vCoord_stepMap_half, (horb n).1,
            show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
          have hle_sin : Real.sin (vCoord ((stepMap a)^[n] z) / 2) ≤ Real.sin (vCoord z / 2) := by
            rw [hsin_eq (vCoord ((stepMap a)^[n] z) / 2), hsin_eq (vCoord z / 2), neg_le_neg_iff]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
              (by linarith [hnot n]) (by linarith [mul_nonneg (Nat.cast_nonneg n) hδ.le])
          have : δ ≤ 2 * a * -1 * Real.sin (vCoord ((stepMap a)^[n] z) / 2) := by
            dsimp [δ]; nlinarith
          push_cast; linarith
    exact absurd hN (not_le_of_gt (hnot N))
  exact mem_stableSet_of_iterate_smallSquare2 ha0 ha1 (by
    rw [mem_smallSquare2_iff_uv]
    exact ⟨by linarith [Real.pi_pos, (horb N).1], (horb N).1.le, hN, (horb N).2.2⟩)
    (fun h ↦ by have hu := congr_arg uCoord h; rw [(horb N).1, uCoord_apply, add_zero] at hu
                linarith [Real.pi_pos])

/-- Inclusion `basinA a ha0 ha1 ⊆ stableSet a (Real.pi, Real.pi)`. -/
theorem basinA_subset_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    basinA a ha0 ha1 ⊆ stableSet a (Real.pi, Real.pi) := by
  have hq : basinA a ha0 ha1 ∩ squareSet 1 0 ⊆ stableSet a (Real.pi, Real.pi) := by
    rw [basinA_inter_squareSet ha0 ha1]
    exact Set.union_subset (Set.union_subset (squareSetPlus_subset_stableSet ha0 ha1)
      (diagEdgeL_subset_stableSet ha0 ha1)) (diagEdgeR'_subset_stableSet ha0 ha1)
  rw [basinA_eq_four_quadrants ha0 ha1]
  refine Set.union_subset (Set.union_subset (Set.union_subset hq ?_) ?_) ?_
  · have h := Set.image_mono (f := reflPlusSymm) hq
    rwa [equivariant_image_stableSet (stepMap_reflPlusSymm a), reflPlusSymm_pi_pi] at h
  · have h := Set.image_mono (f := rotPiAroundPiPi) hq
    rwa [equivariant_image_stableSet (stepMap_rotPiAroundPiPi a), rotPiAroundPiPi_pi_pi] at h
  · have h := Set.image_mono (f := reflAntiDiagPiPi) hq
    rwa [equivariant_image_stableSet (stepMap_reflAntiDiagPiPi a), reflAntiDiagPiPi_pi_pi] at h

/-- Exact global basin identity `basinA a ha0 ha1 = stableSet a (Real.pi, Real.pi)`. -/
theorem basinA_eq_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    basinA a ha0 ha1 = stableSet a (Real.pi, Real.pi) := by
  refine subset_antisymm (basinA_subset_stableSet ha0 ha1) fun z hz ↦ ?_
  rw [mem_stableSet_iff] at hz
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hz ((isOpen_basinA ha0 ha1).mem_nhds
    (pi_pi_mem_basinA ha0 ha1)))
  have hmemN : (stepMap a)^[N] z ∈ basinA a ha0 ha1 := hN N le_rfl
  have hpre : stepMap a ⁻¹' basinA a ha0 ha1 = basinA a ha0 ha1 := by
    ext w; conv_lhs => rw [Set.mem_preimage, ← stepMap_image_basinA ha0 ha1]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ by rwa [(bijective_stepMap ha0 ha1).injective heq] at hu,
      fun hw ↦ ⟨w, hw, rfl⟩⟩
  clear hN hz; induction N generalizing z with
  | zero => simpa using hmemN
  | succ N ih => rw [Function.iterate_succ_apply] at hmemN; exact hpre ▸ ih (stepMap a z) hmemN

/-- The four boundary repellers `(0, 0)`, `(0, 2π)`, `(2π, 0)`, and `(2π, 2π)` lie in
`frontier (basinA a ha0 ha1)`. -/
theorem repellers_mem_frontier_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (0, (0 : ℝ)) ∈ frontier (basinA a ha0 ha1) ∧ (0, 2 * Real.pi) ∈ frontier (basinA a ha0 ha1) ∧
    (2 * Real.pi, (0 : ℝ)) ∈ frontier (basinA a ha0 ha1) ∧
    (2 * Real.pi, 2 * Real.pi) ∈ frontier (basinA a ha0 ha1) := by
  have h00 : (0, (0 : ℝ)) ∈ separatrixEta a ha0 ha1 :=
    (separatrixEta_def a ha0 ha1 ▸ range_curveL ha0 ha1 ▸ Or.inl (Or.inl rfl))
  have h20 : (2 * Real.pi, (0 : ℝ)) ∈ separatrixEta a ha0 ha1 :=
    (separatrixEta_def a ha0 ha1 ▸ range_curveR ha0 ha1 ▸ Or.inr (Or.inl rfl))
  rw [frontier_basinA_eq ha0 ha1]
  refine ⟨Or.inl (Or.inl (Or.inl h00)), Or.inl (Or.inl (Or.inr ⟨(2 * Real.pi, 0), h20, rfl⟩)),
    Or.inl (Or.inl (Or.inl h20)), Or.inl (Or.inr ⟨(0, 0), h00, Prod.ext (by simp) (by simp)⟩)⟩

/-- The four boundary saddles `(0, π)`, `(π, 0)`, `(π, 2π)`, and `(2π, π)` lie in
`frontier (basinA a ha0 ha1)`. -/
theorem saddles_mem_frontier_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (0, Real.pi) ∈ frontier (basinA a ha0 ha1) ∧ (Real.pi, (0 : ℝ)) ∈ frontier (basinA a ha0 ha1) ∧
    (Real.pi, 2 * Real.pi) ∈ frontier (basinA a ha0 ha1) ∧
    (2 * Real.pi, Real.pi) ∈ frontier (basinA a ha0 ha1) := by
  have hpi0 : (Real.pi, (0 : ℝ)) ∈ separatrixEta a ha0 ha1 :=
    (separatrixEta_def a ha0 ha1 ▸ range_curveL ha0 ha1 ▸ Or.inl (Or.inr (Or.inl rfl)))
  rw [frontier_basinA_eq ha0 ha1]
  refine ⟨Or.inl (Or.inl (Or.inr ⟨(Real.pi, 0), hpi0, rfl⟩)), Or.inl (Or.inl (Or.inl hpi0)),
    Or.inl (Or.inr ⟨(Real.pi, 0), hpi0, Prod.ext (by simp; ring) (by simp)⟩),
    Or.inr ⟨(Real.pi, 0), hpi0, Prod.ext (by simp) (by simp; ring)⟩⟩

/-- Tilted `(uCoord, vCoord)` box around `(u₀, v₀)` with coordinate radius `r`. -/
@[expose] def uvBoxAt (u₀ v₀ r : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | |uCoord z - u₀| ≤ r ∧ |vCoord z - v₀| ≤ r}
lemma uvBoxAt_def (u₀ v₀ r : ℝ) :
    uvBoxAt u₀ v₀ r = {z : ℝ × ℝ | |uCoord z - u₀| ≤ r ∧ |vCoord z - v₀| ≤ r} := rfl
@[simp, grind =] lemma mem_uvBoxAt_iff (u₀ v₀ r : ℝ) (z : ℝ × ℝ) :
    z ∈ uvBoxAt u₀ v₀ r ↔ |uCoord z - u₀| ≤ r ∧ |vCoord z - v₀| ≤ r := Iff.rfl

private lemma cos_half_ge_half {y : ℝ} (hy : |y| ≤ Real.pi / 2) :
    (1 / 2 : ℝ) ≤ Real.cos (y / 2) := by
  have h1 := Real.one_sub_mul_le_cos (x := |y| / 2) (by positivity) (by linarith [abs_nonneg y])
  have h2 : 1 - 2 / Real.pi * (Real.pi / 4) ≤ 1 - 2 / Real.pi * (|y| / 2) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _
  have hpi : 2 / Real.pi * (Real.pi / 4) = 1 / 2 := by field_simp [Real.pi_pos.ne']; ring
  have hcos_eq : Real.cos (|y| / 2) = Real.cos (y / 2) := by
    rw [← Real.cos_abs (y / 2), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma prod_sin_half_cos_half_lo {c x y : ℝ} (hc0 : 0 ≤ c) (hx0 : 0 ≤ x)
    (hx : x ≤ Real.pi / 2) (hy : |y| ≤ Real.pi / 2) :
    (c / (2 * Real.pi)) * x ≤ c * Real.sin (x / 2) * Real.cos (y / 2) := by
  have hsin_lo : x / Real.pi ≤ Real.sin (x / 2) := by
    have := Real.mul_le_sin (x := x / 2) (by linarith) (by linarith)
    linarith [(by ring : 2 / Real.pi * (x / 2) = x / Real.pi)]
  have := mul_le_mul (mul_le_mul_of_nonneg_left hsin_lo hc0) (cos_half_ge_half hy)
    (by norm_num) (mul_nonneg hc0 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos])))
  linarith [(by ring : c * (x / Real.pi) * (1 / 2) = c / (2 * Real.pi) * x)]

private lemma abs_sub_mul_sin_half_cos_half_le {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : |x| ≤ Real.pi / 2) (hy : |y| ≤ Real.pi / 2) :
    |x - c * Real.sin (x / 2) * Real.cos (y / 2)| ≤ (1 - c / (2 * Real.pi)) * |x| := by
  wlog hx0 : 0 ≤ x generalizing x
  · have hw := this (by rwa [abs_neg]) (by linarith : 0 ≤ -x)
    rwa [abs_neg, neg_div, Real.sin_neg, show -x - c * -Real.sin (x / 2) * Real.cos (y / 2) =
      -(x - c * Real.sin (x / 2) * Real.cos (y / 2)) by ring, abs_neg] at hw
  · rw [abs_of_nonneg hx0] at hx ⊢; have := prod_sin_half_cos_half_lo hc0 hx0 hx hy
    have hhi : c * Real.sin (x / 2) * Real.cos (y / 2) ≤ c * (x / 2) := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left (Real.sin_le (by linarith : 0 ≤ x / 2)) hc0)
        (Real.cos_le_one (y / 2)) (by linarith [cos_half_ge_half hy]) (by positivity); linarith
    rw [abs_of_nonneg (by nlinarith : 0 ≤ x - c * Real.sin (x / 2) * Real.cos (y / 2))]; linarith

private lemma abs_add_mul_sin_half_cos_half_ge {c x y : ℝ} (hc0 : 0 ≤ c)
    (hx : |x| ≤ Real.pi / 2) (hy : |y| ≤ Real.pi / 2) :
    (1 + c / (2 * Real.pi)) * |x| ≤ |x + c * Real.sin (x / 2) * Real.cos (y / 2)| := by
  wlog hx0 : 0 ≤ x generalizing x
  · have hw := this (by rwa [abs_neg]) (by linarith : 0 ≤ -x)
    rwa [abs_neg, neg_div, Real.sin_neg, show -x + c * -Real.sin (x / 2) * Real.cos (y / 2) =
      -(x + c * Real.sin (x / 2) * Real.cos (y / 2)) by ring, abs_neg] at hw
  · rw [abs_of_nonneg hx0] at hx ⊢; have := prod_sin_half_cos_half_lo hc0 hx0 hx hy
    exact (by linarith : (1 + c / (2 * Real.pi)) * x ≤
      x + c * Real.sin (x / 2) * Real.cos (y / 2)).trans (le_abs_self _)

private lemma abs_le_abs_add_mul_sin_half_cos_half {c x y : ℝ} (hc0 : 0 ≤ c)
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) :
    |x| ≤ |x + c * Real.sin (x / 2) * Real.cos (y / 2)| := by
  wlog hx0 : 0 ≤ x generalizing x
  · have hw := this (by rwa [abs_neg]) (by linarith : 0 ≤ -x)
    rwa [abs_neg, neg_div, Real.sin_neg, show -x + c * -Real.sin (x / 2) * Real.cos (y / 2) =
      -(x + c * Real.sin (x / 2) * Real.cos (y / 2)) by ring, abs_neg] at hw
  · have hcos : 0 ≤ Real.cos (y / 2) := by
      rw [abs_le] at hy
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [abs_of_nonneg hx0] at hx ⊢; have hsin : 0 ≤ Real.sin (x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    exact (by linarith [mul_nonneg (mul_nonneg hc0 hsin) hcos] :
      x ≤ x + c * Real.sin (x / 2) * Real.cos (y / 2)).trans (le_abs_self _)

private lemma abs_coord_le_pi_of_stepMap_le {c x w : ℝ} (hc1 : c < 1)
    (hw : |w| ≤ Real.pi / 2) (hdiff : |w - x| ≤ c / 2 * |x|) : |x| ≤ Real.pi := by
  have : (1 - c / 2) * |x| ≤ |w| := by linarith [abs_sub_abs_le_abs_sub x w, abs_sub_comm x w]
  nlinarith [abs_nonneg x]

private lemma abs_mul_sin_half_cos_half_le {c x y : ℝ} (hc0 : 0 ≤ c) :
    |c * Real.sin (x / 2) * Real.cos (y / 2)| ≤ c / 2 * |x| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hc0]
  calc c * |Real.sin (x / 2)| * |Real.cos (y / 2)|
      ≤ c * |x / 2| * 1 := mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hc0)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = c / 2 * |x| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma mem_nhds_uvBoxAt {z₀ : ℝ × ℝ} {u₀ v₀ r : ℝ} (hu : uCoord z₀ = u₀)
    (hv : vCoord z₀ = v₀) (hr : 0 < r) : uvBoxAt u₀ v₀ r ∈ 𝓝 z₀ := by
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds z₀ (half_pos hr)) fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    Prod.fst_sub, Prod.snd_sub] at hz
  have h1 := (le_max_left _ _).trans hz; have h2 := (le_max_right _ _).trans hz
  rw [mem_uvBoxAt_iff, ← hu, ← hv, uCoord_def, uCoord_def, vCoord_def, vCoord_def]
  exact ⟨(show z.1 + z.2 - (z₀.1 + z₀.2) = (z.1 - z₀.1) + (z.2 - z₀.2) by ring) ▸
      (abs_add_le _ _).trans (by linarith),
    (show z.2 - z.1 - (z₀.2 - z₀.1) = (z.2 - z₀.2) - (z.1 - z₀.1) by ring) ▸
      (abs_sub _ _).trans (by linarith)⟩

private lemma norm_le_max_uv (w : ℝ × ℝ) : ‖w‖ ≤ max |uCoord w| |vCoord w| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have := le_max_left (|uCoord w|) (|vCoord w|); have := le_max_right (|uCoord w|) (|vCoord w|)
  exact max_le
    (by rw [fst_eq_uCoord_sub_vCoord, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)).trans (by linarith))
    (by rw [snd_eq_uCoord_add_vCoord, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans (by linarith))

private lemma max_uv_le_two_mul_norm (w : ℝ × ℝ) : max |uCoord w| |vCoord w| ≤ 2 * ‖w‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have := le_max_left (|w.1|) (|w.2|); have := le_max_right (|w.1|) (|w.2|)
  exact max_le (by rw [uCoord_def]; exact (abs_add_le _ _).trans (by linarith))
    (by rw [vCoord_def]; exact (abs_sub _ _).trans (by linarith))

private lemma transSymm_fixedPtP3 (l k : ℤ) : transSymm l k (Real.pi, Real.pi) = fixedPtP3 l k :=
  Prod.ext (by simp [fixedPtP3_def]; ring) (by simp [fixedPtP3_def]; ring)
private lemma transSymm_fixedPtP0 (l k : ℤ) : transSymm l k (0, 0) = fixedPtP0 l k :=
  Prod.ext (by simp [fixedPtP0_def]) (by simp [fixedPtP0_def])
private lemma transSymm_sub_eq (l k : ℤ) (w z : ℝ × ℝ) :
    transSymm l k w - transSymm l k z = w - z := by ext <;> simp
private lemma transSymm_mem_nhds {l k : ℤ} {z₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 z₀) :
    transSymm l k '' U ∈ 𝓝 (transSymm l k z₀) := by
  rw [(transSymm l k).image_eq_preimage_symm]
  exact (transSymm l k).symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)

private lemma norm_bound_of_uv_rates {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : 0 ≤ r₂)
    {n : ℕ} {w v : ℝ × ℝ}
    (hu : |uCoord w| ≤ r₁ ^ n * |uCoord v|) (hv : |vCoord w| ≤ r₂ ^ n * |vCoord v|) :
    ‖w‖ ≤ r₂ ^ n * (2 * ‖v‖) := by
  calc ‖w‖ ≤ max |uCoord w| |vCoord w| := norm_le_max_uv w
    _ ≤ max (r₂ ^ n * |uCoord v|) (r₂ ^ n * |vCoord v|) := max_le_max
        (hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr1 h12 n) (abs_nonneg _))) hv
    _ = r₂ ^ n * max |uCoord v| |vCoord v| := by rw [← mul_max_of_nonneg _ _ (pow_nonneg hr2 n)]
    _ ≤ r₂ ^ n * (2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (max_uv_le_two_mul_norm v) (pow_nonneg hr2 n)

private lemma uv_pow_iter {g : (ℝ × ℝ) → (ℝ × ℝ)} {u₀ r r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hr2 : 0 ≤ r₂)
    (hstep : ∀ z ∈ uvBoxAt u₀ 0 r, |uCoord (g z) - u₀| ≤ r₁ * |uCoord z - u₀| ∧
      |vCoord (g z)| ≤ r₂ * |vCoord z| ∧ g z ∈ uvBoxAt u₀ 0 r)
    {w : ℝ × ℝ} (hw : w ∈ uvBoxAt u₀ 0 r) (n : ℕ) :
    |uCoord (g^[n] w) - u₀| ≤ r₁ ^ n * |uCoord w - u₀| ∧
    |vCoord (g^[n] w)| ≤ r₂ ^ n * |vCoord w| ∧ g^[n] w ∈ uvBoxAt u₀ 0 r := by
  induction n with
  | zero => simpa using hw
  | succ n ih => have hst := hstep _ ih.2.2; rw [Function.iterate_succ_apply']; exact ⟨hst.1.trans
      (mul_le_mul_of_nonneg_left ih.1 hr1) |>.trans_eq (by ring),
      hst.2.1.trans (mul_le_mul_of_nonneg_left ih.2.1 hr2) |>.trans_eq (by ring), hst.2.2⟩

private lemma tendsto_of_norm_le_pow {f : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ} {c r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : ∀ n : ℕ, ‖f n - z₀‖ ≤ r ^ n * c) :
    Filter.Tendsto f Filter.atTop (𝓝 z₀) :=
  (tendsto_iff_norm_sub_tendsto_zero).mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hb
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const c))

private lemma uvBoxAt_stepMap_pi_pi {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {r : ℝ}
    (hr : r ≤ Real.pi / 2) {z : ℝ × ℝ} (hz : z ∈ uvBoxAt (2 * Real.pi) 0 r) :
    |uCoord (stepMap a z) - 2 * Real.pi| ≤ (1 - 3 * a / Real.pi) * |uCoord z - 2 * Real.pi| ∧
    |vCoord (stepMap a z)| ≤ (1 - a / Real.pi) * |vCoord z| ∧
    stepMap a z ∈ uvBoxAt (2 * Real.pi) 0 r := by
  rw [mem_uvBoxAt_iff, sub_zero] at hz
  have hu_eq : uCoord (stepMap a z) - 2 * Real.pi = (uCoord z - 2 * Real.pi) -
      6 * a * Real.sin ((uCoord z - 2 * Real.pi) / 2) * Real.cos (vCoord z / 2) := by
    rw [uCoord_stepMap_half, show uCoord z / 2 = (uCoord z - 2 * Real.pi) / 2 + Real.pi by ring,
      Real.sin_add_pi]; ring
  have hv_eq : vCoord (stepMap a z) = vCoord z -
      2 * a * Real.sin (vCoord z / 2) * Real.cos ((uCoord z - 2 * Real.pi) / 2) := by
    rw [vCoord_stepMap_half, show uCoord z / 2 = (uCoord z - 2 * Real.pi) / 2 + Real.pi by ring,
      Real.cos_add_pi]; ring
  have hbu := (show 6 * a / (2 * Real.pi) = 3 * a / Real.pi by ring) ▸ hu_eq ▸
    abs_sub_mul_sin_half_cos_half_le (c := 6 * a) (by positivity) (by linarith)
      (hz.1.trans hr) (hz.2.trans hr)
  have hbv := (show 2 * a / (2 * Real.pi) = a / Real.pi by ring) ▸ hv_eq ▸
    abs_sub_mul_sin_half_cos_half_le (c := 2 * a) (by positivity) (by linarith)
      (hz.2.trans hr) (hz.1.trans hr)
  exact ⟨hbu, hbv, by rw [mem_uvBoxAt_iff, sub_zero]; exact
    ⟨hbu.trans ((mul_le_of_le_one_left (abs_nonneg _)
        (by linarith [show 0 < 3 * a / Real.pi by positivity])).trans hz.1),
     hbv.trans ((mul_le_of_le_one_left (abs_nonneg _)
        (by linarith [show 0 < a / Real.pi by positivity])).trans hz.2)⟩⟩

private lemma uvBoxAt_equivariant_iter {g : (ℝ × ℝ) → (ℝ × ℝ)} {z₀ : ℝ × ℝ} {u₀ r r₁ r₂ : ℝ}
    (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : 0 ≤ r₂) (l k : ℤ)
    (hcomm : ∀ z, g (transSymm l k z) = transSymm l k (g z))
    (hu₀ : ∀ w, uCoord (w - z₀) = uCoord w - u₀ ∧ vCoord (w - z₀) = vCoord w)
    (hstep : ∀ z ∈ uvBoxAt u₀ 0 r, |uCoord (g z) - u₀| ≤ r₁ * |uCoord z - u₀| ∧
      |vCoord (g z)| ≤ r₂ * |vCoord z| ∧ g z ∈ uvBoxAt u₀ 0 r)
    {w : ℝ × ℝ} (hw : w ∈ uvBoxAt u₀ 0 r) (n : ℕ) :
    |uCoord (g^[n] (transSymm l k w) - transSymm l k z₀)| ≤
      r₁ ^ n * |uCoord (transSymm l k w - transSymm l k z₀)| ∧
    |vCoord (g^[n] (transSymm l k w) - transSymm l k z₀)| ≤
      r₂ ^ n * |vCoord (transSymm l k w - transSymm l k z₀)| ∧
    ‖g^[n] (transSymm l k w) - transSymm l k z₀‖ ≤
      r₂ ^ n * (2 * ‖transSymm l k w - transSymm l k z₀‖) := by
  obtain ⟨hu, hv, _⟩ := uv_pow_iter hr1 hr2 hstep hw n; rw [equivariant_iterate_nat hcomm,
    transSymm_sub_eq, transSymm_sub_eq, (hu₀ _).1, (hu₀ _).2, (hu₀ w).1, (hu₀ w).2]
  exact ⟨hu, hv, norm_bound_of_uv_rates hr1 h12 hr2
    (by rwa [(hu₀ _).1, (hu₀ w).1]) (by rwa [(hu₀ _).2, (hu₀ w).2])⟩

/-- Nonlinear local attractor theorem at every sink `fixedPtP3 l k` for `0 < a < 1 / 6`:
`U = transSymm l k '' uvBoxAt (2 * Real.pi) 0 (Real.pi / 2)` is a compact forward-invariant
neighborhood of `fixedPtP3 l k` inside
`transSymm l k '' basinA a ha0 ha1 ∩ stableSet a (fixedPtP3 l k)`
with explicit exponential contraction and Lyapunov stability. -/
theorem fixedPtP3_local_attractor {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (l k : ℤ) :
    let U : Set (ℝ × ℝ) := transSymm l k '' uvBoxAt (2 * Real.pi) 0 (Real.pi / 2)
    U ∈ 𝓝 (fixedPtP3 l k) ∧ Set.MapsTo (stepMap a) U U ∧
    U ⊆ transSymm l k '' basinA a ha0 ha1 ∧ U ⊆ stableSet a (fixedPtP3 l k) ∧
    (∀ z ∈ U, ∀ n : ℕ,
      |uCoord ((stepMap a)^[n] z - fixedPtP3 l k)| ≤
        (1 - 3 * a / Real.pi) ^ n * |uCoord (z - fixedPtP3 l k)| ∧
      |vCoord ((stepMap a)^[n] z - fixedPtP3 l k)| ≤
        (1 - a / Real.pi) ^ n * |vCoord (z - fixedPtP3 l k)| ∧
      ‖(stepMap a)^[n] z - fixedPtP3 l k‖ ≤ (1 - a / Real.pi) ^ n * (2 * ‖z - fixedPtP3 l k‖)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℝ × ℝ, ‖z - fixedPtP3 l k‖ < δ → ∀ n : ℕ, ‖(stepMap a)^[n] z - fixedPtP3 l k‖ < ε) := by
  intro U; have ha_pi3 : 0 ≤ 1 - 3 * a / Real.pi := by
    linarith [(div_lt_one Real.pi_pos).mpr (by linarith [Real.two_le_pi] : 3 * a < Real.pi)]
  have ha_pi1 : 0 ≤ 1 - a / Real.pi := by
    linarith [(div_lt_one Real.pi_pos).mpr (by linarith [Real.two_le_pi] : a < Real.pi)]
  have hpi_le : 1 - 3 * a / Real.pi ≤ 1 - a / Real.pi := by
    linarith [div_le_div_of_nonneg_right (by linarith : a ≤ 3 * a) Real.pi_pos.le]
  have hlt1 : 1 - a / Real.pi < 1 := by linarith [div_pos ha0 Real.pi_pos]
  have huv_shift : ∀ w : ℝ × ℝ, uCoord (w - (Real.pi, Real.pi)) = uCoord w - 2 * Real.pi ∧
      vCoord (w - (Real.pi, Real.pi)) = vCoord w := fun w ↦ by
    simp only [uCoord_def, vCoord_def, Prod.fst_sub, Prod.snd_sub]; constructor <;> ring
  have hU_iter : ∀ z ∈ U, ∀ n : ℕ,
      |uCoord ((stepMap a)^[n] z - fixedPtP3 l k)| ≤
        (1 - 3 * a / Real.pi) ^ n * |uCoord (z - fixedPtP3 l k)| ∧
      |vCoord ((stepMap a)^[n] z - fixedPtP3 l k)| ≤
        (1 - a / Real.pi) ^ n * |vCoord (z - fixedPtP3 l k)| ∧
      ‖(stepMap a)^[n] z - fixedPtP3 l k‖ ≤ (1 - a / Real.pi) ^ n * (2 * ‖z - fixedPtP3 l k‖) := by
    rintro _ ⟨w, hw, rfl⟩ n; rw [← transSymm_fixedPtP3 l k]
    exact uvBoxAt_equivariant_iter ha_pi3 hpi_le ha_pi1 l k (stepMap_transSymm a l k) huv_shift
      (fun _ hz ↦ uvBoxAt_stepMap_pi_pi ha0 ha1 le_rfl hz) hw n
  have hU_st : U ⊆ stableSet a (fixedPtP3 l k) := fun z hz ↦
    tendsto_of_norm_le_pow ha_pi1 hlt1 fun n ↦ (hU_iter z hz n).2.2
  refine ⟨transSymm_fixedPtP3 l k ▸ transSymm_mem_nhds
      (mem_nhds_uvBoxAt (by simp; ring) (by simp) (half_pos Real.pi_pos)),
    ?_, ?_, hU_st, hU_iter, fun ε hε ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨stepMap a w, (uvBoxAt_stepMap_pi_pi ha0 ha1 le_rfl hw).2.2,
      (stepMap_transSymm a l k w).symm⟩
  · rintro _ ⟨w, hw, rfl⟩; refine ⟨w, ?_, rfl⟩; rw [basinA_eq_stableSet ha0 ha1]
    have hw_st := hU_st ⟨w, hw, rfl⟩; rw [← transSymm_fixedPtP3 l k,
      ← equivariant_image_stableSet (stepMap_transSymm a l k) (Real.pi, Real.pi)] at hw_st
    rcases hw_st with ⟨w', hw', heq⟩; rwa [(transSymm l k).injective heq] at hw'
  · let r : ℝ := min (ε / 2) (Real.pi / 2); let w : ℝ × ℝ → ℝ × ℝ := fun z ↦ (transSymm l k).symm z
    refine ⟨r / 2, half_pos (lt_min (half_pos hε) (half_pos Real.pi_pos)), fun z hz n ↦ ?_⟩
    have hzw : transSymm l k (w z) = z := (transSymm l k).apply_symm_apply z
    have hw_norm : ‖w z - (Real.pi, Real.pi)‖ < r / 2 := by
      rwa [← transSymm_sub_eq l k (w z) (Real.pi, Real.pi), hzw, transSymm_fixedPtP3]
    have hw_box : w z ∈ uvBoxAt (2 * Real.pi) 0 r := by
      have hsub := max_uv_le_two_mul_norm (w z - (Real.pi, Real.pi))
      rw [mem_uvBoxAt_iff, sub_zero, ← (huv_shift (w z)).1, ← (huv_shift (w z)).2]
      exact ⟨(le_max_left _ _).trans (hsub.trans (by linarith)),
        (le_max_right _ _).trans (hsub.trans (by linarith))⟩
    have hn_box := (uv_pow_iter ha_pi3 ha_pi1
      (fun _ hz' ↦ uvBoxAt_stepMap_pi_pi ha0 ha1 (min_le_right _ _) hz') hw_box n).2.2
    rw [mem_uvBoxAt_iff, sub_zero] at hn_box; rw [← hzw,
      equivariant_iterate_nat (stepMap_transSymm a l k), ← transSymm_fixedPtP3 l k,
      transSymm_sub_eq]; refine (norm_le_max_uv _).trans_lt ?_
    rw [(huv_shift _).1, (huv_shift _).2]
    exact (max_le hn_box.1 hn_box.2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

private lemma uvBoxAt_zero_zero_bwd {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (∀ z ∈ uvBoxAt 0 0 (Real.pi / 2),
      (1 + 3 * a / Real.pi) * |uCoord z| ≤ |uCoord (stepMap a z)| ∧
      (1 + a / Real.pi) * |vCoord z| ≤ |vCoord (stepMap a z)|) ∧
    Set.MapsTo (stepHomeomorph a ha0 ha1).symm (uvBoxAt 0 0 (Real.pi / 2))
      (uvBoxAt 0 0 (Real.pi / 2)) := by
  have hfwd : ∀ z ∈ uvBoxAt 0 0 (Real.pi / 2),
      (1 + 3 * a / Real.pi) * |uCoord z| ≤ |uCoord (stepMap a z)| ∧
      (1 + a / Real.pi) * |vCoord z| ≤ |vCoord (stepMap a z)| := fun z hz ↦ by
    rw [mem_uvBoxAt_iff, sub_zero, sub_zero] at hz
    have hbu := abs_add_mul_sin_half_cos_half_ge (c := 6 * a) (by positivity) hz.1 hz.2
    have hbv := abs_add_mul_sin_half_cos_half_ge (c := 2 * a) (by positivity) hz.2 hz.1
    rw [show 6 * a / (2 * Real.pi) = 3 * a / Real.pi by ring, ← uCoord_stepMap_half] at hbu
    rw [show 2 * a / (2 * Real.pi) = a / Real.pi by ring, mul_right_comm (2 * a),
      ← vCoord_stepMap_half] at hbv; exact ⟨hbu, hbv⟩
  refine ⟨hfwd, fun w hw ↦ ?_⟩; rw [mem_uvBoxAt_iff, sub_zero, sub_zero] at hw ⊢
  let z := (stepHomeomorph a ha0 ha1).symm w
  have hzw : stepMap a z = w := stepMap_stepHomeomorph_symm a ha0 ha1 w
  have huz_pi := abs_coord_le_pi_of_stepMap_le (c := 6 * a) (by linarith) hw.1 (by
    rw [← hzw, uCoord_stepMap_half, add_sub_cancel_left]
    exact abs_mul_sin_half_cos_half_le (by positivity))
  have hvz_pi := abs_coord_le_pi_of_stepMap_le (c := 2 * a) (by linarith) hw.2 (by
    rw [← hzw, vCoord_stepMap_half, add_sub_cancel_left, mul_right_comm (2 * a)]
    exact abs_mul_sin_half_cos_half_le (by positivity))
  have hu_le := abs_le_abs_add_mul_sin_half_cos_half (c := 6 * a) (by positivity) huz_pi hvz_pi
  have hv_le := abs_le_abs_add_mul_sin_half_cos_half (c := 2 * a) (by positivity) hvz_pi huz_pi
  rw [← uCoord_stepMap_half, hzw] at hu_le; rw [mul_right_comm (2 * a), ← vCoord_stepMap_half,
    hzw] at hv_le; exact ⟨hu_le.trans hw.1, hv_le.trans hw.2⟩

/-- Nonlinear local repeller theorem at every source `fixedPtP0 l k` for `0 < a < 1 / 6`:
`U = transSymm l k '' uvBoxAt 0 0 (Real.pi / 2)` is a compact neighborhood of `fixedPtP0 l k`
from which every point `z ≠ fixedPtP0 l k` exits in finite forward time, while `U` is backward
invariant under `(stepHomeomorph a ha0 ha1).symm` and every point converges exponentially to
`fixedPtP0 l k` under backward iteration. -/
theorem fixedPtP0_local_repeller {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (l k : ℤ) :
    let H := stepHomeomorph a ha0 ha1
    let U : Set (ℝ × ℝ) := transSymm l k '' uvBoxAt 0 0 (Real.pi / 2)
    U ∈ 𝓝 (fixedPtP0 l k) ∧ (∀ z ∈ U, z ≠ fixedPtP0 l k → ∃ N : ℕ, (stepMap a)^[N] z ∉ U) ∧
    Set.MapsTo H.symm U U ∧ U ⊆ unstableSet a ha0 ha1 (fixedPtP0 l k) ∧
    (∀ w ∈ U, ∀ n : ℕ,
      |uCoord (H.symm^[n] w - fixedPtP0 l k)| ≤
        (1 + 3 * a / Real.pi)⁻¹ ^ n * |uCoord (w - fixedPtP0 l k)| ∧
      |vCoord (H.symm^[n] w - fixedPtP0 l k)| ≤
        (1 + a / Real.pi)⁻¹ ^ n * |vCoord (w - fixedPtP0 l k)| ∧
      ‖H.symm^[n] w - fixedPtP0 l k‖ ≤ (1 + a / Real.pi)⁻¹ ^ n * (2 * ‖w - fixedPtP0 l k‖)) := by
  intro H U; obtain ⟨hfwd_exp, hbase_bwd⟩ := uvBoxAt_zero_zero_bwd ha0 ha1
  have hpi3_pos : 0 < 1 + 3 * a / Real.pi := by positivity
  have hpi1_pos : 0 < 1 + a / Real.pi := by positivity
  have hpi_le : 1 + a / Real.pi ≤ 1 + 3 * a / Real.pi := by
    linarith [div_le_div_of_nonneg_right (by linarith : a ≤ 3 * a) Real.pi_pos.le]
  have hinv_le : (1 + 3 * a / Real.pi)⁻¹ ≤ (1 + a / Real.pi)⁻¹ := inv_anti₀ hpi1_pos hpi_le
  have hinv_lt1 : (1 + a / Real.pi)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [div_pos ha0 Real.pi_pos])
  have hstep_bwd : ∀ z ∈ uvBoxAt 0 0 (Real.pi / 2),
      |uCoord (H.symm z) - 0| ≤ (1 + 3 * a / Real.pi)⁻¹ * |uCoord z - 0| ∧
      |vCoord (H.symm z)| ≤ (1 + a / Real.pi)⁻¹ * |vCoord z| ∧
      H.symm z ∈ uvBoxAt 0 0 (Real.pi / 2) := fun z hz ↦ by
    have hnext := hbase_bwd hz; obtain ⟨hu_exp, hv_exp⟩ := hfwd_exp _ hnext
    rw [stepMap_stepHomeomorph_symm] at hu_exp hv_exp; rw [sub_zero, sub_zero]
    exact ⟨by rw [inv_mul_eq_div, le_div_iff₀ hpi3_pos, mul_comm]; exact hu_exp,
      by rw [inv_mul_eq_div, le_div_iff₀ hpi1_pos, mul_comm]; exact hv_exp, hnext⟩
  have hU_iter : ∀ w ∈ U, ∀ n : ℕ,
      |uCoord (H.symm^[n] w - fixedPtP0 l k)| ≤
        (1 + 3 * a / Real.pi)⁻¹ ^ n * |uCoord (w - fixedPtP0 l k)| ∧
      |vCoord (H.symm^[n] w - fixedPtP0 l k)| ≤
        (1 + a / Real.pi)⁻¹ ^ n * |vCoord (w - fixedPtP0 l k)| ∧
      ‖H.symm^[n] w - fixedPtP0 l k‖ ≤ (1 + a / Real.pi)⁻¹ ^ n * (2 * ‖w - fixedPtP0 l k‖) := by
    rintro _ ⟨w, hw, rfl⟩ n; rw [← transSymm_fixedPtP0 l k]
    exact uvBoxAt_equivariant_iter (inv_nonneg.mpr hpi3_pos.le) hinv_le
      (inv_nonneg.mpr hpi1_pos.le) l k (stepHomeomorph_symm_transSymm ha0 ha1 l k)
      (fun x ↦ ⟨by rw [sub_zero, sub_zero], congrArg vCoord (sub_zero x)⟩) hstep_bwd hw n
  refine ⟨transSymm_fixedPtP0 l k ▸ transSymm_mem_nhds
      (mem_nhds_uvBoxAt (by simp) (by simp) (half_pos Real.pi_pos)),
    ?_, ?_, fun w hw ↦ tendsto_of_norm_le_pow (inv_nonneg.mpr hpi1_pos.le) hinv_lt1
      fun n ↦ (hU_iter w hw n).2.2, hU_iter⟩
  · rintro _ ⟨w, hw, rfl⟩ hne
    have hmax_pos : 0 < max |uCoord w| |vCoord w| := (norm_pos_iff.mpr fun h ↦
      hne (by rw [Prod.zero_eq_mk] at h; rw [h, transSymm_fixedPtP0])).trans_le (norm_le_max_uv w)
    by_contra hall; push Not at hall
    have hmem_base : ∀ n : ℕ, (stepMap a)^[n] w ∈ uvBoxAt 0 0 (Real.pi / 2) := fun n ↦ by
      have hn := hall n; rw [equivariant_iterate_nat (stepMap_transSymm a l k)] at hn
      rcases hn with ⟨u, _, heq⟩; rwa [← (transSymm l k).injective heq]
    have hgrow : ∀ n : ℕ, (1 + a / Real.pi) ^ n * max |uCoord w| |vCoord w| ≤
        max |uCoord ((stepMap a)^[n] w)| |vCoord ((stepMap a)^[n] w)| := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨hu, hv⟩ := hfwd_exp _ (hmem_base n); rw [Function.iterate_succ_apply']
        have hsm : (1 + a / Real.pi) *
            max |uCoord ((stepMap a)^[n] w)| |vCoord ((stepMap a)^[n] w)| ≤
            max |uCoord (stepMap a ((stepMap a)^[n] w))|
              |vCoord (stepMap a ((stepMap a)^[n] w))| := by
          rw [mul_max_of_nonneg _ _ hpi1_pos.le]
          exact max_le (((mul_le_mul_of_nonneg_right hpi_le (abs_nonneg _)).trans hu).trans
            (le_max_left _ _)) (hv.trans (le_max_right _ _))
        exact (by ring : (1 + a / Real.pi) ^ (n + 1) * max |uCoord w| |vCoord w| =
          (1 + a / Real.pi) * ((1 + a / Real.pi) ^ n * max |uCoord w| |vCoord w|)).symm ▸
          (mul_le_mul_of_nonneg_left ih hpi1_pos.le).trans hsm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (r := 1 + a / Real.pi)
        (by linarith [div_pos ha0 Real.pi_pos])).atTop_mul_const hmax_pos) (Real.pi / 2 + 1))
    have hboxN := (mem_uvBoxAt_iff 0 0 (Real.pi / 2) _).mp (hmem_base N)
    simp only [sub_zero] at hboxN; linarith [hN N le_rfl, hgrow N, max_le hboxN.1 hboxN.2]
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨H.symm w, hbase_bwd hw, (stepHomeomorph_symm_transSymm ha0 ha1 l k w).symm⟩

private lemma saddle_witnesses_of_symm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hcomm : ∀ z, stepMap a (Φ z) = Φ (stepMap a z))
    (hfix : Φ (Real.pi, Real.pi) = (Real.pi, Real.pi))
    (hbasin : Φ '' basinA a ha0 ha1 = basinA a ha0 ha1) :
    let s := Φ (Real.pi, 0); s ∈ frontier (basinA a ha0 ha1) ∧
    (∃ z_s ∈ frontier (basinA a ha0 ha1), z_s ≠ s ∧ z_s ∈ stableSet a s) ∧
    (∃ z_u ∈ basinA a ha0 ha1, z_u ≠ s ∧
      z_u ∈ unstableSet a ha0 ha1 s ∧ z_u ∈ stableSet a (Real.pi, Real.pi)) := by
  intro s; have hfront : Φ '' frontier (basinA a ha0 ha1) = frontier (basinA a ha0 ha1) := by
    rw [Φ.image_frontier, hbasin]
  have hzL_ne : curveLReal a ha0 ha1 0 ≠ (Real.pi, 0) := fun h ↦ by
    have := (mem_interior_smallSquare1_iff_uv _).mp (curveLReal_mem_interior_smallSquare1 ha0 ha1 0)
    rw [h, vCoord_apply] at this; linarith [this.2.2.1]
  have hzU_ne : curveUReal a ha0 ha1 0 ≠ (Real.pi, 0) := fun h ↦ by
    have := (mem_interior_smallSquare2_iff_uv _).mp (curveUReal_mem_interior_smallSquare2 ha0 ha1 0)
    rw [h, uCoord_apply] at this; linarith [this.1]
  refine ⟨hfront ▸ Set.mem_image_of_mem _ (saddles_mem_frontier_basinA ha0 ha1).2.1,
    ⟨Φ (curveLReal a ha0 ha1 0), hfront ▸ Set.mem_image_of_mem _ (by
      rw [frontier_basinA_eq ha0 ha1, separatrixEta_def, range_curveL ha0 ha1]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨0, rfl⟩)))))),
      fun h ↦ hzL_ne (Φ.injective h), (equivariant_image_stableSet hcomm (Real.pi, 0)) ▸
        Set.mem_image_of_mem _ (curveLReal_mem_stableSet ha0 ha1 0)⟩,
    ⟨Φ (curveUReal a ha0 ha1 0), hbasin ▸ Set.mem_image_of_mem _ (by
      rw [basinA_eq_stableSet ha0 ha1]; exact curveUReal_mem_stableSet ha0 ha1 0),
      fun h ↦ hzU_ne (Φ.injective h),
      (equivariant_image_unstableSet ha0 ha1 hcomm (Real.pi, 0)) ▸
        Set.mem_image_of_mem _ (curveUReal_mem_unstableSet ha0 ha1 0),
      hfix ▸ (equivariant_image_stableSet hcomm (Real.pi, Real.pi)) ▸
        Set.mem_image_of_mem _ (curveUReal_mem_stableSet ha0 ha1 0)⟩⟩

/-- Each boundary saddle `(Real.pi, 0)`, `(0, Real.pi)`, `(Real.pi, 2 * Real.pi)`, and
`(2 * Real.pi, Real.pi)` lies in `frontier (basinA a ha0 ha1)` and admits a non-fixed stable
witness in `frontier (basinA a ha0 ha1)` and unstable/convergent witness in `basinA a ha0 ha1`. -/
theorem saddle_witnesses_in_closure_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    ∀ s ∈ ({(Real.pi, 0), (0, Real.pi), (Real.pi, 2 * Real.pi), (2 * Real.pi, Real.pi)} :
        Set (ℝ × ℝ)),
      s ∈ frontier (basinA a ha0 ha1) ∧
      (∃ z_s ∈ frontier (basinA a ha0 ha1), z_s ≠ s ∧ z_s ∈ stableSet a s) ∧
      (∃ z_u ∈ basinA a ha0 ha1, z_u ≠ s ∧
        z_u ∈ unstableSet a ha0 ha1 s ∧ z_u ∈ stableSet a (Real.pi, Real.pi)) := by
  intro s hs; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact saddle_witnesses_of_symm ha0 ha1 (Homeomorph.refl _) (fun _ ↦ rfl) rfl (Set.image_id _)
  · simpa using saddle_witnesses_of_symm ha0 ha1 reflPlusSymm (stepMap_reflPlusSymm a)
      reflPlusSymm_pi_pi (reflPlusSymm_image_basinA ha0 ha1)
  · simpa [show rotPiAroundPiPi (Real.pi, 0) = (Real.pi, 2 * Real.pi) by ext <;> simp; ring]
      using saddle_witnesses_of_symm ha0 ha1 rotPiAroundPiPi (stepMap_rotPiAroundPiPi a)
        rotPiAroundPiPi_pi_pi (rotPiAroundPiPi_image_basinA ha0 ha1)
  · simpa [show reflAntiDiagPiPi (Real.pi, 0) = (2 * Real.pi, Real.pi) by ext <;> simp; ring]
      using saddle_witnesses_of_symm ha0 ha1 reflAntiDiagPiPi (stepMap_reflAntiDiagPiPi a)
        reflAntiDiagPiPi_pi_pi (reflAntiDiagPiPi_image_basinA ha0 ha1)

end StrongInvarianceAndFixedPoints

section TilingAndGlobalSynchronization

private lemma floor_two_pi_bounds (x : ℝ) :
    (Int.floor (x / (2 * Real.pi)) : ℝ) * (2 * Real.pi) ≤ x ∧
    x ≤ ((Int.floor (x / (2 * Real.pi)) : ℝ) + 1) * (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo := (mul_le_mul_iff_left₀ hpi).mpr (Int.floor_le (x / (2 * Real.pi)))
  have hhi := (mul_le_mul_iff_left₀ hpi).mpr ((Int.lt_floor_add_one (x / (2 * Real.pi))).le)
  rw [div_mul_cancel₀ _ hpi.ne'] at hlo hhi; exact ⟨by linarith, by linarith⟩

/-- The doubly indexed family of tilted squares `squareSet l k` covers `ℝ × ℝ`. -/
theorem iUnion_squareSet_eq_univ : (⋃ (l : ℤ) (k : ℤ), squareSet l k) = Set.univ := by
  ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨_, _⟩ := floor_two_pi_bounds (uCoord z); obtain ⟨_, _⟩ := floor_two_pi_bounds (vCoord z)
  refine ⟨_, _, (mem_squareSet_iff_uv (Int.floor (uCoord z / (2 * Real.pi)) + 1)
    (Int.floor (vCoord z / (2 * Real.pi)) + 1) z).mpr ?_⟩
  simp only [Int.cast_add, Int.cast_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma transSymm_add (l₁ k₁ l₂ k₂ : ℤ) (z : ℝ × ℝ) :
    transSymm l₁ k₁ (transSymm l₂ k₂ z) = transSymm (l₁ + l₂) (k₁ + k₂) z :=
  Prod.ext (by simp; ring) (by simp; ring)

private lemma iUnion_transSymm_closure_symm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hinv : ∀ u, Φ (Φ u) = u)
    (hbasin : Φ '' basinA a ha0 ha1 = basinA a ha0 ha1)
    (hcommT : ∀ l k : ℤ, ∃ l' k' : ℤ, ∀ w : ℝ × ℝ, Φ (transSymm l k w) = transSymm l' k' (Φ w))
    {z : ℝ × ℝ} (hz : Φ z ∈ ⋃ (l : ℤ) (k : ℤ), transSymm l k '' closure (basinA a ha0 ha1)) :
    z ∈ ⋃ (l : ℤ) (k : ℤ), transSymm l k '' closure (basinA a ha0 ha1) := by
  simp only [Set.mem_iUnion, Set.mem_image] at hz ⊢; obtain ⟨l, k, w, hw, hweq⟩ := hz
  obtain ⟨l', k', hcomm⟩ := hcommT l k; exact ⟨l', k', Φ w,
    by rw [← hbasin, ← Φ.image_closure]; exact Set.mem_image_of_mem _ hw,
    by rw [← hcomm, hweq, hinv]⟩

private lemma mem_Icc_two_pi_sectorSouth_mem_tile {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz2 : 0 ≤ z.2) (hs : z ∈ sectorSouth) :
    z ∈ ⋃ (l : ℤ) (k : ℤ), transSymm l k '' closure (basinA a ha0 ha1) := by
  simp only [Set.mem_iUnion, Set.mem_image]; rcases le_or_gt (sepVal a ha0 ha1 z) 0 with hle | hgt
  · exact ⟨0, 0, z, (closure_basinA ha0 ha1).symm ▸ hle, by simp⟩
  · have hwN : transSymm 0 1 z ∈ sectorNorth := by
      rw [mem_sectorNorth_iff, transSymm_apply]; rw [mem_sectorSouth_iff] at hs
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, Int.cast_one, mul_one]; linarith
    have hw_sep : sepVal a ha0 ha1 (transSymm 0 1 z) ≤ 0 := by
      rw [sepVal_of_mem_sectorNorth ha0 ha1 hwN, transSymm_apply]; simp only [Int.cast_zero,
        mul_zero, zero_mul, zero_add, Int.cast_one, mul_one, sepCurveEta_two_pi_sub]
      rw [sepVal_of_mem_sectorSouth ha0 ha1 hs] at hgt; linarith
    exact ⟨0, -1, transSymm 0 1 z, (closure_basinA ha0 ha1).symm ▸ hw_sep,
      by rw [transSymm_add]; simp⟩

/-- The `2πℤ × 2πℤ`-translates of `closure (basinA a ha0 ha1)` tile `ℝ × ℝ`. -/
theorem iUnion_transSymm_closure_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (⋃ (l : ℤ) (k : ℤ), transSymm l k '' closure (basinA a ha0 ha1)) = Set.univ := by
  have hIcc : ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 (2 * Real.pi) → w.2 ∈ Set.Icc 0 (2 * Real.pi) →
      w ∈ ⋃ (l : ℤ) (k : ℤ), transSymm l k '' closure (basinA a ha0 ha1) := by
    intro w hw1 hw2; rcases mem_four_sectors w with hs | hw | hn | he
    · exact mem_Icc_two_pi_sectorSouth_mem_tile ha0 ha1 hw2.1 hs
    · exact iUnion_transSymm_closure_symm ha0 ha1 reflPlusSymm reflPlusSymm_invol
        (reflPlusSymm_image_basinA ha0 ha1) (fun l k ↦ ⟨k, l, fun u ↦ Prod.ext rfl rfl⟩)
        (mem_Icc_two_pi_sectorSouth_mem_tile ha0 ha1 hw1.1 (reflPlusSymm_mem_sectorSouth.mpr hw))
    · exact iUnion_transSymm_closure_symm ha0 ha1 rotPiAroundPiPi rotPiAroundPiPi_invol
        (rotPiAroundPiPi_image_basinA ha0 ha1)
        (fun l k ↦ ⟨-l, -k, fun u ↦ Prod.ext (by simp; ring) (by simp; ring)⟩)
        (mem_Icc_two_pi_sectorSouth_mem_tile ha0 ha1 (by simp; linarith [hw2.2])
          (rotPi_mem_sectorSouth.mpr hn))
    · exact iUnion_transSymm_closure_symm ha0 ha1 reflAntiDiagPiPi reflAntiDiagPiPi_invol
        (reflAntiDiagPiPi_image_basinA ha0 ha1)
        (fun l k ↦ ⟨-k, -l, fun u ↦ Prod.ext (by simp; ring) (by simp; ring)⟩)
        (mem_Icc_two_pi_sectorSouth_mem_tile ha0 ha1 (by simp; linarith [hw1.2])
          (reflAntiDiagPiPi_mem_sectorSouth.mpr he))
  ext z; simp only [Set.mem_univ, iff_true]
  let l : ℤ := Int.floor (z.1 / (2 * Real.pi)); let k : ℤ := Int.floor (z.2 / (2 * Real.pi))
  obtain ⟨_, _⟩ := floor_two_pi_bounds z.1; obtain ⟨_, _⟩ := floor_two_pi_bounds z.2
  obtain ⟨l', k', u, hu, hueq⟩ := by
    have := hIcc (transSymm (-l) (-k) z)
      (by simp only [transSymm_apply, Int.cast_neg, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩)
      (by simp only [transSymm_apply, Int.cast_neg, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩)
    simpa only [Set.mem_iUnion, Set.mem_image] using this
  simp only [Set.mem_iUnion, Set.mem_image]; exact ⟨l + l', k + k', u, hu,
    by rw [← transSymm_add, hueq, transSymm_add, add_neg_cancel, add_neg_cancel]; simp⟩

/-- Every `2π`-translate `transSymm l k '' basinA a ha0 ha1` equals the forward stable set of
`fixedPtP3 l k`. -/
theorem transSymm_image_basinA_eq_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (l k : ℤ) :
    transSymm l k '' basinA a ha0 ha1 = stableSet a (fixedPtP3 l k) := by
  rw [basinA_eq_stableSet ha0 ha1,
    equivariant_image_stableSet (stepMap_transSymm a l k) (Real.pi, Real.pi), transSymm_fixedPtP3]

/-- Distinct translates `transSymm l₁ k₁ '' basinA a ha0 ha1` and
`transSymm l₂ k₂ '' basinA a ha0 ha1` are disjoint. -/
theorem pairwise_disjoint_transSymm_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {l₁ k₁ l₂ k₂ : ℤ} (hne : (l₁, k₁) ≠ (l₂, k₂)) :
    Disjoint (transSymm l₁ k₁ '' basinA a ha0 ha1) (transSymm l₂ k₂ '' basinA a ha0 ha1) := by
  rw [transSymm_image_basinA_eq_stableSet ha0 ha1, transSymm_image_basinA_eq_stableSet ha0 ha1,
    Set.disjoint_left]; intro z hz1 hz2
  have heq := tendsto_nhds_unique
    ((mem_stableSet_iff a _ z).mp hz1) ((mem_stableSet_iff a _ z).mp hz2)
  have h1 : (l₁ : ℝ) = l₂ := mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    (by have hfst := congr_arg Prod.fst heq; simp only [fixedPtP3_fst] at hfst; linarith)
  have h2 : (k₁ : ℝ) = k₂ := mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    (by have hsnd := congr_arg Prod.snd heq; simp only [fixedPtP3_snd] at hsnd; linarith)
  exact hne (Prod.ext (Int.cast_injective h1) (Int.cast_injective h2))

/-- Distinct closed tiles `transSymm l k '' closure (basinA a ha0 ha1)` have disjoint interiors.
-/
theorem pairwise_disjoint_interior_tile {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {l₁ k₁ l₂ k₂ : ℤ} (hne : (l₁, k₁) ≠ (l₂, k₂)) :
    Disjoint (interior (transSymm l₁ k₁ '' closure (basinA a ha0 ha1)))
      (interior (transSymm l₂ k₂ '' closure (basinA a ha0 ha1))) := by
  rw [← (transSymm l₁ k₁).image_interior, interior_closure_basinA ha0 ha1,
    ← (transSymm l₂ k₂).image_interior, interior_closure_basinA ha0 ha1]
  exact pairwise_disjoint_transSymm_basinA ha0 ha1 hne

/-- Global synchronization off the heteroclinic boundary grid: every point `z` outside
`⋃ (l : ℤ) (k : ℤ), frontier (transSymm l k '' basinA a ha0 ha1)` belongs to a unique translated
basin `transSymm p.1 p.2 '' basinA a ha0 ha1` and converges under iteration of `stepMap a` to
`fixedPtP3 p.1 p.2`. -/
theorem global_synchronization_compl_grid {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hz : z ∉ ⋃ (l : ℤ) (k : ℤ), frontier (transSymm l k '' basinA a ha0 ha1)) :
    ∃! p : ℤ × ℤ, z ∈ transSymm p.1 p.2 '' basinA a ha0 ha1 ∧
      Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] z) Filter.atTop (𝓝 (fixedPtP3 p.1 p.2)) := by
  have huniv : z ∈ ⋃ (l : ℤ) (k : ℤ), transSymm l k '' closure (basinA a ha0 ha1) :=
    (iUnion_transSymm_closure_basinA ha0 ha1).symm ▸ Set.mem_univ z
  simp only [Set.mem_iUnion] at huniv hz; obtain ⟨l, k, hcl⟩ := huniv
  have hmem : z ∈ transSymm l k '' basinA a ha0 ha1 := by
    have hopen := (transSymm l k).isOpenMap _ (isOpen_basinA ha0 ha1)
    by_contra hnot; exact hz ⟨l, k, ((transSymm l k).image_closure (basinA a ha0 ha1)) ▸ hcl,
      by rwa [hopen.interior_eq]⟩
  refine ⟨(l, k), ⟨hmem, ?_⟩, fun p ⟨hp_mem, _⟩ ↦ ?_⟩
  · rw [← mem_stableSet_iff, ← transSymm_image_basinA_eq_stableSet ha0 ha1]; exact hmem
  · by_contra hne; exact Set.disjoint_left.mp
      (pairwise_disjoint_transSymm_basinA ha0 ha1 (Ne.symm hne)) hmem hp_mem

end TilingAndGlobalSynchronization

section Section5ErrataCounterexamples

/-- Counterexample showing `squareSet 1 0 ⊈ stableSet a (Real.pi, Real.pi)` (even when unified
with the upper-left diagonal edge `diagEdgeL`): the point `(Real.pi, -Real.pi / 2)` belongs to
`squareSet 1 0` (in fact to `squareSetMinus a ha0 ha1`) and converges to
`(Real.pi, -Real.pi) ≠ (Real.pi, Real.pi)`. -/
theorem not_subset_stableSet_pi_pi_squareSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (Real.pi, -Real.pi / 2) ∈ squareSet 1 0 ∧
    (Real.pi, -Real.pi / 2) ∉ stableSet a (Real.pi, Real.pi) := by
  refine ⟨by rw [mem_squareSet_iff]; simp only [Int.cast_one, Int.cast_zero]
             refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos], fun hst ↦ ?_⟩
  have hm : (Real.pi, -Real.pi / 2) ∈ squareSetMinus a ha0 ha1 := by
    rw [mem_squareSetMinus_iff, mem_interior_squareSet_iff_uv, uCoord_apply, vCoord_apply,
      sepCurveEta_pi]
    simp only [Int.cast_one, Int.cast_zero, sub_self, mul_zero, zero_mul, mul_one]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩, by linarith [Real.pi_pos]⟩
  linarith [congr_arg Prod.snd (tendsto_nhds_unique ((mem_stableSet_iff a _ _).mp hst)
    ((mem_stableSet_iff a _ _).mp (squareSetMinus_subset_stableSet ha0 ha1 hm))), Real.pi_pos]

/-- The vertical `2π`-translate `transSymm 0 1 '' squareSetPlus a ha0 ha1` converges to
`fixedPtP3 0 1 = (Real.pi, 3 * Real.pi)` and is therefore disjoint from `basinA a ha0 ha1`. -/
theorem disjoint_transSymm_zero_one_squareSetPlus_basinA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Disjoint (transSymm 0 1 '' squareSetPlus a ha0 ha1) (basinA a ha0 ha1) := by
  have hsub : squareSetPlus a ha0 ha1 ⊆ basinA a ha0 ha1 :=
    (basinA_inter_interior_squareSet ha0 ha1).symm ▸ Set.inter_subset_left
  rw [← Set.image_id (basinA a ha0 ha1), ← (funext fun z ↦ Prod.ext (by simp) (by simp) :
    (transSymm 0 0 : (ℝ × ℝ) → (ℝ × ℝ)) = id)]
  exact (pairwise_disjoint_transSymm_basinA ha0 ha1
    (by decide : ((0 : ℤ), (1 : ℤ)) ≠ (0, 0))).mono_left (Set.image_mono hsub)

/-- Counterclockwise rotation by $\pi / 2$ around `(Real.pi, Real.pi)`:
$(x, y) \mapsto (2\pi - y, x)$. -/
@[expose] noncomputable def quarterTurnPiPi (z : ℝ × ℝ) : ℝ × ℝ := (2 * Real.pi - z.2, z.1)
lemma quarterTurnPiPi_def (z : ℝ × ℝ) : quarterTurnPiPi z = (2 * Real.pi - z.2, z.1) := rfl
@[simp, grind =] lemma quarterTurnPiPi_apply (x y : ℝ) :
    quarterTurnPiPi (x, y) = (2 * Real.pi - y, x) := rfl

/-- Failure of `quarterTurnPiPi` to commute with `stepMap a` for any `a ≠ 0` (in particular all
`0 < a < 1 / 6`): at `z = (Real.pi / 2, 0)`, the first coordinates of
`stepMap a (quarterTurnPiPi z)` and `quarterTurnPiPi (stepMap a z)` differ by `2 * a ≠ 0`. -/
theorem quarterTurnPiPi_not_comm_stepMap {a : ℝ} (ha : a ≠ 0) :
    stepMap a (quarterTurnPiPi (Real.pi / 2, 0)) ≠
      quarterTurnPiPi (stepMap a (Real.pi / 2, 0)) := by
  intro heq; have hfst := congr_arg Prod.fst heq
  simp only [quarterTurnPiPi_apply, stepMap_apply, fMap_def, sub_zero, Real.sin_two_pi,
    Real.sin_pi_div_two, Real.sin_zero, mul_zero, add_zero, mul_one] at hfst
  exact ha (by linarith)

end Section5ErrataCounterexamples

end Papers.arxiv_2405_06585
