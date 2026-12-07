module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonin Clerc, Michael Quellmalz, Moritz Piening, Philipp Flotho, Gregor Kornhardt, and Gabriele
Steidl, "HOT-POT: Optimal Transport for Sparse Stereo Matching", arXiv:2601.12423 (v2),
https://arxiv.org/abs/2601.12423, published in Journal of Mathematical Imaging and Vision 68(6),
pages 951-976, 2026, https://doi.org/10.1007/s10851-026-01336-3. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12423.EpipolarDistance
public import Papers.arxiv_2601_12423.HierarchicalMatching

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2601.12423v2`)

Compiling Lean 4 counterexamples under standard Lean axioms on genuine domain carriers in
`namespace Papers.arxiv_2601_12423` for the six mathematical statement discrepancies in
compiled `arXiv:2601.12423v2` (`main.tex`):

1. **Remark 2.1 (`\label{rem:model_general}`, line 455)**: $t_r - R_r t_l \neq
   t_r - R_r R_l^\top t_l$ and failure of `\eqref{eq:model}` (`discrepancy_remark_2_1_translation`).
2. **Equation `\eqref{eq:closest_points}` (lines 514–520)**: while `v2` fixes the denominators
   to $\langle r_x, n_y \rangle$ and $\langle r_y, n_x \rangle$, it retains unswapped numerators
   and inverted signs, producing points $b_x, b_y$ outside $\mathcal{W}$ with separation $2 \neq 0$
   on an exact visible intersection (`discrepancy_eq_closest_points_formula`).
3. **Remark 2.4 (`\label{rem:rot}`, lines 602–611)**: failure of unconditional invariance of
   $d^{\mathrm{ray}}$ under $R^\top t = (R')^\top t'$ when a closest point leaves the rotated
   visible region (`discrepancy_remark_2_4_rotation_invariance`).
4. **Remark 2.6 (`\label{eq:epipole}`, line 761)**: left-epipole print $-K_l R^\top t$ vs right
   epipole $\lambda_r y_{\mathrm{e}} = K_r t$ (`discrepancy_remark_2_6_epipole`).
5. **Section 3.1 (line 834)**: missing $\frac{1}{N}$ factor in $\mathrm{OT}_c(X, Y)$
   (`discrepancy_section_3_1_ot_normalization`).
6. **Section 3.1 (lines 854–855)**: non-integrality of asymmetric-marginal POT at
   $m = \frac{\min\{N, M\}}{\max\{N, M\}}$ for $N = 2, M = 3$
   (`discrepancy_section_3_1_pot_non_binary`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12423

open Matrix WithLp
open scoped RealInnerProductSpace

/-! ### 1. Private Concrete $\mathrm{SO}(3)$ Rotations and Unit-Baseline Camera -/

private def rotZ90 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 1 => -1
    | 1, 0 => 1
    | 2, 2 => 1
    | _, _ => 0

private theorem rotZ90_mem_SO3 : rotZ90 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ90, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  · rw [Matrix.det_fin_three]; simp [rotZ90]

private theorem mulVec3_rotZ90 (a b c : ℝ) : mulVec3 rotZ90 (vec3 a b c) = vec3 (-b) a c := by
  apply euclideanSpace_fin3_ext <;> simp [rotZ90, mulVec3_apply, Fin.sum_univ_three]

private theorem mulVec3_rotZ90_transpose (a b c : ℝ) :
    mulVec3 rotZ90ᵀ (vec3 a b c) = vec3 b (-a) c := by
  apply euclideanSpace_fin3_ext <;>
    simp [rotZ90, mulVec3_apply, Fin.sum_univ_three, Function.swap]

private def rotX90 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 1, 2 => 1
    | 2, 1 => -1
    | _, _ => 0

private theorem rotX90_mem_SO3 : rotX90 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX90, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  · rw [Matrix.det_fin_three]; simp [rotX90]

private def rotY90 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 2 => 1
    | 1, 1 => 1
    | 2, 0 => -1
    | _, _ => 0

private theorem rotY90_mem_SO3 : rotY90 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotY90, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  · rw [Matrix.det_fin_three]; simp [rotY90]

private theorem mulVec3_rotY90_transpose (a b c : ℝ) :
    mulVec3 rotY90ᵀ (vec3 a b c) = vec3 (-c) b a := by
  apply euclideanSpace_fin3_ext <;>
    simp [rotY90, mulVec3_apply, Fin.sum_univ_three, Function.swap]

private def unitBaselineCam : StereoCameraPair where
  kl := 1
  kr := 1
  rot := 1
  trans := vec3 (-1) 0 0
  kl_spec := isUpperTriangularPosDiag_one
  kr_spec := isUpperTriangularPosDiag_one
  rot_mem_SO3 := (Matrix.specialOrthogonalGroup (Fin 3) ℝ).one_mem
  trans_ne_zero := by
    intro h
    have h0 := congrFun (congrArg ofLp h) 0
    simp at h0

/-! ### 2. Compiling Counterexamples for Compiled-Source Discrepancies (`arXiv:2601.12423v2`) -/

/-- **Source Discrepancy 1 (Remark 2.1, `main.tex:455`)**:
under $\tilde{w} = R_l^\top (w - t_l)$ in `\eqref{eq:model_general}`, the exact canonical
translation is $t_{\mathrm{exact}} = t_r - R_r R_l^\top t_l$, whereas the source's formula
$t_{\mathrm{paper}} = t_r - R_r t_l$ differs from $t_{\mathrm{exact}}$ and violates
`\eqref{eq:model}` for the projected point $w = R_l \tilde{w} + t_l$. -/
theorem discrepancy_remark_2_1_translation :
    ∃ (gcam : GeneralCameraPair) (wTilde : EuclideanSpace ℝ (Fin 3))
      (x y : ImagePlane) (lamL lamR : ℝ),
      let w := mulVec3 gcam.rotL wTilde + gcam.transL
      let tPaper := gcam.transR - mulVec3 gcam.rotR gcam.transL
      gcam.transL ≠ 0 ∧ gcam.transR ≠ 0 ∧
        tPaper ≠ gcam.toStereoCameraPair.trans ∧
        gcam.IsGeneralProjection wTilde x y lamL lamR ∧
        gcam.toStereoCameraPair.IsProjection w x y lamL lamR ∧
        w ∈ gcam.toStereoCameraPair.visibleRegion ∧
        ¬ ∃ lamR' : ℝ, lamR' • (y : EuclideanSpace ℝ (Fin 3)) =
          mulVec3 gcam.kr (mulVec3 gcam.toStereoCameraPair.rot w + tPaper) := by
  let gcam : GeneralCameraPair := {
    kl := 1
    kr := 1
    rotL := rotZ90
    rotR := 1
    transL := vec3 1 0 0
    transR := vec3 2 0 0
    kl_spec := isUpperTriangularPosDiag_one
    kr_spec := isUpperTriangularPosDiag_one
    rotL_mem_SO3 := rotZ90_mem_SO3
    rotR_mem_SO3 := (Matrix.specialOrthogonalGroup (Fin 3) ℝ).one_mem
    centers_distinct := by
      intro h
      have h1 := congrFun (congrArg ofLp h) 1
      simp [mulVec3_rotZ90_transpose] at h1
  }
  let wTilde := vec3 0 0 1
  let w := mulVec3 gcam.rotL wTilde + gcam.transL
  let x := ImagePlane.mkXY 1 0
  let y := ImagePlane.mkXY 2 0
  have hgen : gcam.IsGeneralProjection wTilde x y 1 1 := by
    rw [gcam.isGeneralProjection_iff]
    refine ⟨zero_lt_one, zero_lt_one, ?_, ?_⟩
    · apply euclideanSpace_fin3_ext <;> simp [gcam, wTilde, x, mulVec3_rotZ90]
    · apply euclideanSpace_fin3_ext <;> simp [gcam, wTilde, y]
  have hw_eq : mulVec3 gcam.rotLᵀ (w - gcam.transL) = wTilde := by
    dsimp [w]
    rw [add_sub_cancel_right, mulVec3_rot_transpose_cancel gcam.rotL_mem_SO3]
  have hcanon : gcam.toStereoCameraPair.IsProjection w x y 1 1 :=
    (gcam.isGeneralProjection_iff_isProjection w x y 1 1).1 (hw_eq ▸ hgen)
  refine ⟨gcam, wTilde, x, y, 1, 1, ?_, ?_, ?_, hgen, hcanon, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrArg ofLp h) 0
    simp [gcam] at h0
  · intro h
    have h0 := congrFun (congrArg ofLp h) 0
    simp [gcam] at h0
  · intro h
    have h1 := congrFun (congrArg ofLp h) 1
    simp [gcam, mulVec3_rotZ90_transpose] at h1
  · exact (gcam.toStereoCameraPair.exists_projection_iff_mem_visibleRegion w).1
      ⟨x, y, 1, 1, hcanon⟩
  · rintro ⟨lamR', hlam⟩
    have hw_val : w = vec3 1 0 1 := by
      dsimp [w, gcam, wTilde]
      rw [mulVec3_rotZ90]
      apply euclideanSpace_fin3_ext <;> simp
    have hrot_val : mulVec3 gcam.toStereoCameraPair.rot w = vec3 0 (-1) 1 := by
      rw [GeneralCameraPair.toStereoCameraPair_rot, hw_val]
      change mulVec3 (1 * rotZ90ᵀ) (vec3 1 0 1) = vec3 0 (-1) 1
      rw [one_mul, mulVec3_rotZ90_transpose]
    have htp_val : gcam.transR - mulVec3 gcam.rotR gcam.transL = vec3 1 0 0 := by
      dsimp [gcam]
      rw [mulVec3_one]
      apply euclideanSpace_fin3_ext <;> simp; norm_num
    have hkr_val : gcam.kr = 1 := rfl
    rw [hrot_val, htp_val, hkr_val, mulVec3_one] at hlam
    have hc1 := congrFun (congrArg ofLp hlam) 1
    simp only [y, ofLp_smul, Pi.smul_apply, ImagePlane.mkXY_apply_one, smul_eq_mul, mul_zero,
      ofLp_add, Pi.add_apply, vec3_apply_one] at hc1
    norm_num at hc1

/-- **Source Discrepancy 2 (Equation `\eqref{eq:closest_points}`, `main.tex:514-520`)**:
in `v2`, the denominators $\langle r_x, n_y \rangle = \|r_x \times r_y\|^2 > 0$ and
$\langle r_y, n_x \rangle = -\|r_x \times r_y\|^2 < 0$ are non-vanishing when
$r_x \times r_y \neq 0$, but the numerators $n_x, n_y$ remain unswapped and the signs remain
inverted, yielding points `bxPaper = (-1, 0, -1)` and `byPaper = (1, 0, -1)` outside
`visibleRegion` at distance `2 ≠ 0` on a visible point `w = (1, 0, 1)` where both rays
intersect with `lineDist x y = 0` and `rayDist x y = 0`. -/
theorem discrepancy_eq_closest_points_formula :
    ∃ (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3))
      (x y : ImagePlane) (lamL lamR : ℝ),
      let rx := cam.dirLeft x
      let ry := cam.dirRight y
      let sx : EuclideanSpace ℝ (Fin 3) := 0
      let sy := cam.originRight
      let n := cross3 rx ry
      let nx := cross3 rx n
      let ny := cross3 ry n
      let bxPaper := sx + (⟪sx - sy, nx⟫ / ⟪rx, ny⟫) • rx
      let byPaper := sy - (⟪sx - sy, ny⟫ / ⟪ry, nx⟫) • ry
      cam.IsProjection w x y lamL lamR ∧
      w ∈ cam.visibleRegion ∧
      n ≠ 0 ∧
      ⟪rx, ny⟫ = ‖n‖ ^ 2 ∧ 0 < ⟪rx, ny⟫ ∧
      ⟪ry, nx⟫ = -‖n‖ ^ 2 ∧ ⟪ry, nx⟫ < 0 ∧
      cam.closestPointLeft x y = w ∧
      cam.closestPointRight x y = w ∧
      cam.lineDist x y = 0 ∧
      cam.rayDist x y = 0 ∧
      bxPaper = vec3 (-1) 0 (-1) ∧
      byPaper = vec3 1 0 (-1) ∧
      bxPaper ≠ cam.closestPointLeft x y ∧
      byPaper ≠ cam.closestPointRight x y ∧
      bxPaper ∉ cam.visibleRegion ∧
      byPaper ∉ cam.visibleRegion ∧
      dist bxPaper byPaper = 2 ∧
      dist bxPaper byPaper ≠ cam.lineDist x y := by
  let cam := unitBaselineCam
  let w := vec3 1 0 1
  let x := ImagePlane.mkXY 1 0
  let y := ImagePlane.mkXY 0 0
  refine ⟨cam, w, x, y, 1, 1, ?_⟩
  dsimp only
  have hproj : cam.IsProjection w x y 1 1 := by
    rw [cam.isProjection_iff]
    refine ⟨zero_lt_one, zero_lt_one, ?_, ?_⟩
    · apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam, w, x]
    · apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam, w, y]
  have hw_vis : w ∈ cam.visibleRegion :=
    (cam.exists_projection_iff_mem_visibleRegion w).1 ⟨x, y, 1, 1, hproj⟩
  have hrx : cam.dirLeft x = vec3 1 0 1 := by
    rw [StereoCameraPair.dirLeft_def]
    apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam, x]
  have hry : cam.dirRight y = vec3 0 0 1 := by
    rw [StereoCameraPair.dirRight_def]
    apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam, y]
  have hsy : cam.originRight = vec3 1 0 0 := by
    rw [StereoCameraPair.originRight_def]
    apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam]
  have hn : cross3 (cam.dirLeft x) (cam.dirRight y) = vec3 0 (-1) 0 := by
    rw [hrx, hry]
    apply euclideanSpace_fin3_ext <;> simp [cross3_def]
  have hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg ofLp h) 1
    rw [hn] at h1
    simp at h1
  have hnx : cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y)) =
      vec3 1 0 (-1) := by
    rw [hn, hrx]
    apply euclideanSpace_fin3_ext <;> simp [cross3_def]
  have hny : cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y)) =
      vec3 1 0 0 := by
    rw [hn, hry]
    apply euclideanSpace_fin3_ext <;> simp [cross3_def]
  have hrx_ny :
      ⟪cam.dirLeft x, cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ =
        ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖ ^ 2 := by
    rw [← inner_cross3_swap, real_inner_self_eq_norm_sq]
  have hry_nx :
      ⟪cam.dirRight y, cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ =
        -‖cross3 (cam.dirLeft x) (cam.dirRight y)‖ ^ 2 := by
    rw [← inner_cross3_swap, cross3_anticomm (cam.dirRight y) (cam.dirLeft x), inner_neg_left,
      real_inner_self_eq_norm_sq]
  have hn_pos : 0 < ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 hne)
  have hrx_ny_pos :
      0 < ⟪cam.dirLeft x, cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ :=
    hrx_ny ▸ hn_pos
  have hry_nx_neg :
      ⟪cam.dirRight y, cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ < 0 := by
    linarith
  obtain ⟨_, _, hwL, hwR⟩ := (cam.isProjection_iff_lines w x y 1 1).1 hproj
  obtain ⟨hbx_w, hby_w⟩ := cam.eq_closestPoints_of_mem_lines x y hne
    ((cam.mem_lineLeft_iff x w).2 ⟨1, hwL⟩) ((cam.mem_lineRight_iff y w).2 ⟨1, hwR⟩)
  have hbx_exact : cam.closestPointLeft x y = w := hbx_w.symm
  have hby_exact : cam.closestPointRight x y = w := hby_w.symm
  have hray : cam.rayDist x y = 0 := cam.rayDist_eq_zero_of_isProjection hw_vis hproj
  have hline : cam.lineDist x y = 0 :=
    le_antisymm (hray ▸ cam.lineDist_le_rayDist x y) (cam.lineDist_nonneg x y)
  have hsx_sy : (0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight = vec3 (-1) 0 0 := by
    rw [zero_sub, hsy]
    apply euclideanSpace_fin3_ext <;> simp
  have hnum_x :
      ⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
        cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ = -1 := by
    rw [hsx_sy, hnx, inner_fin3_eq]; norm_num
  have hnum_y :
      ⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
        cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ = -1 := by
    rw [hsx_sy, hny, inner_fin3_eq]; norm_num
  have hden_x :
      ⟪cam.dirLeft x, cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ = 1 := by
    rw [hny, hrx, inner_fin3_eq]; norm_num
  have hden_y :
      ⟪cam.dirRight y, cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ = -1 := by
    rw [hnx, hry, inner_fin3_eq]; norm_num
  have hbxPaper :
      (0 : EuclideanSpace ℝ (Fin 3)) +
        (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
            cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
          ⟪cam.dirLeft x, cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
          cam.dirLeft x = vec3 (-1) 0 (-1) := by
    rw [hnum_x, hden_x, hrx, zero_add]
    apply euclideanSpace_fin3_ext <;> simp
  have hbyPaper :
      cam.originRight -
        (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
            cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
          ⟪cam.dirRight y, cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
          cam.dirRight y = vec3 1 0 (-1) := by
    rw [hnum_y, hden_y, hsy, hry]
    apply euclideanSpace_fin3_ext <;> simp
  have hbx_ne :
      (0 : EuclideanSpace ℝ (Fin 3)) +
        (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
            cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
          ⟪cam.dirLeft x, cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
          cam.dirLeft x ≠ cam.closestPointLeft x y := by
    rw [hbxPaper, hbx_exact]
    intro h
    have h2 := congrFun (congrArg ofLp h) 2
    simp [w] at h2
    norm_num at h2
  have hby_ne :
      cam.originRight -
        (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
            cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
          ⟪cam.dirRight y, cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
          cam.dirRight y ≠ cam.closestPointRight x y := by
    rw [hbyPaper, hby_exact]
    intro h
    have h2 := congrFun (congrArg ofLp h) 2
    simp [w] at h2
    norm_num at h2
  have hbx_not_vis :
      (0 : EuclideanSpace ℝ (Fin 3)) +
        (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
            cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
          ⟪cam.dirLeft x, cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
          cam.dirLeft x ∉ cam.visibleRegion := by
    rw [hbxPaper, cam.mem_visibleRegion_iff, inner_e3]
    rintro ⟨h0, _⟩
    simp at h0
    norm_num at h0
  have hby_not_vis :
      cam.originRight -
        (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
            cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
          ⟪cam.dirRight y, cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
          cam.dirRight y ∉ cam.visibleRegion := by
    rw [hbyPaper, cam.mem_visibleRegion_iff, inner_e3]
    rintro ⟨h0, _⟩
    simp at h0
    norm_num at h0
  have hdist :
      dist
        ((0 : EuclideanSpace ℝ (Fin 3)) +
          (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
              cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
            ⟪cam.dirLeft x,
              cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
            cam.dirLeft x)
        (cam.originRight -
          (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
              cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
            ⟪cam.dirRight y,
              cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
            cam.dirRight y) = 2 := by
    rw [hbxPaper, hbyPaper, dist_eq_norm]
    have hsub : vec3 (-1) 0 (-1) - vec3 1 0 (-1) = vec3 (-2) 0 0 := by
      apply euclideanSpace_fin3_ext <;> simp; norm_num
    rw [hsub]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [norm_sq_fin3_eq]
    simp
  have hdist_ne :
      dist
        ((0 : EuclideanSpace ℝ (Fin 3)) +
          (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
              cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
            ⟪cam.dirLeft x,
              cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
            cam.dirLeft x)
        (cam.originRight -
          (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
              cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
            ⟪cam.dirRight y,
              cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
            cam.dirRight y) ≠ cam.lineDist x y := by
    rw [hdist, hline]
    norm_num
  exact ⟨hproj, hw_vis, hne, hrx_ny, hrx_ny_pos, hry_nx, hry_nx_neg, hbx_exact, hby_exact,
    hline, hray, hbxPaper, hbyPaper, hbx_ne, hby_ne, hbx_not_vis, hby_not_vis, hdist, hdist_ne⟩

/-- **Source Discrepancy 3 (Remark 2.4, `main.tex:602-611`)**:
two stereo camera pairs with identical intrinsics and the same right focal point
$R^\top t = (R')^\top t'$ and positive-depth projections $y, y'$ of $w \in \mathcal{W} \cap
\mathcal{W}'$ can have distinct 3D ray distances
$d^{\mathrm{ray}}(x, y) = \frac{1}{\sqrt{2}} \neq 1 = d^{\mathrm{ray}'}(x, y')$ when a closest
point leaves the rotated visible region $\mathcal{W}'$. -/
theorem discrepancy_remark_2_4_rotation_invariance :
    ∃ (cam cam' : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3))
      (x y y' : ImagePlane) (lamR lamR' : ℝ),
      cam'.kl = cam.kl ∧
      cam'.kr = cam.kr ∧
      mulVec3 cam'.rotᵀ cam'.trans = mulVec3 cam.rotᵀ cam.trans ∧
      w ∈ cam.visibleRegion ∧
      w ∈ cam'.visibleRegion ∧
      0 < lamR ∧ 0 < lamR' ∧
      w = lamR • cam.dirRight y + cam.originRight ∧
      w = lamR' • cam'.dirRight y' + cam'.originRight ∧
      cam.closestPointLeft x y ∈ cam.visibleRegion ∧
      cam.closestPointRight x y ∈ cam.visibleRegion ∧
      cam'.closestPointLeft x y' ∉ cam'.visibleRegion ∧
      cam.rayDist x y = 1 / Real.sqrt 2 ∧
      cam'.rayDist x y' = 1 ∧
      cam.rayDist x y ≠ cam'.rayDist x y' := by
  classical
  let cam : StereoCameraPair := unitBaselineCam
  let cam' : StereoCameraPair := {
    kl := 1
    kr := 1
    rot := rotX90
    trans := vec3 (-1) 0 0
    kl_spec := isUpperTriangularPosDiag_one
    kr_spec := isUpperTriangularPosDiag_one
    rot_mem_SO3 := rotX90_mem_SO3
    trans_ne_zero := unitBaselineCam.trans_ne_zero
  }
  let w := vec3 (1 / 2) (-1 / 2) (1 / 2)
  let x := ImagePlane.mkXY 0 0
  let y := ImagePlane.mkXY (-1) (-1)
  let y' := ImagePlane.mkXY (-1) 1
  have hfocal : mulVec3 cam'.rotᵀ cam'.trans = mulVec3 cam.rotᵀ cam.trans := by
    apply euclideanSpace_fin3_ext <;> simp [cam', cam, unitBaselineCam, rotX90, mulVec3_apply,
      Fin.sum_univ_three, Function.swap]
  have hw_ray : w = (1 / 2 : ℝ) • cam.dirRight y + cam.originRight := by
    rw [StereoCameraPair.dirRight_def, StereoCameraPair.originRight_def]
    apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam, w, y] <;> norm_num
  have hw'_ray : w = (1 / 2 : ℝ) • cam'.dirRight y' + cam'.originRight := by
    rw [StereoCameraPair.dirRight_def, StereoCameraPair.originRight_def]
    apply euclideanSpace_fin3_ext <;>
      simp [cam', rotX90, mulVec3_apply, Fin.sum_univ_three, Function.swap, w, y'] <;> norm_num
  have hw_vis' : w ∈ cam'.visibleRegion := by
    rw [cam'.mem_visibleRegion_iff]
    refine ⟨by simp [w], ?_⟩
    have h : mulVec3 cam'.rot w + cam'.trans = vec3 (-1 / 2) (1 / 2) (1 / 2) := by
      apply euclideanSpace_fin3_ext <;>
        simp [cam', rotX90, mulVec3_apply, Fin.sum_univ_three, w] <;> norm_num
    rw [h]
    simp
  have hdirL : cam.dirLeft x = vec3 0 0 1 := by
    rw [StereoCameraPair.dirLeft_def]
    apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam, x]
  have hdirR : cam.dirRight y = vec3 (-1) (-1) 1 := by
    rw [StereoCameraPair.dirRight_def]
    apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam, y]
  have hdirR' : cam'.dirRight y' = cam.dirRight y := by
    rw [StereoCameraPair.dirRight_def, hdirR]
    apply euclideanSpace_fin3_ext <;>
      simp [cam', rotX90, mulVec3_apply, Fin.sum_univ_three, Function.swap, y']
  have hcross : cross3 (cam.dirLeft x) (cam.dirRight y) = vec3 1 (-1) 0 := by
    rw [hdirL, hdirR]
    apply euclideanSpace_fin3_ext <;> simp [cross3_def]
  have hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg ofLp h) 0
    rw [hcross] at h0
    simp at h0
  have hbx : cam.closestPointLeft x y = vec3 0 0 (1 / 2) := by
    rw [StereoCameraPair.closestPointLeft_def]
    dsimp only
    rw [hcross, hdirL, hdirR, StereoCameraPair.originRight_def]
    (apply euclideanSpace_fin3_ext <;>
      simp [cam, unitBaselineCam, cross3_def, inner_fin3_eq]); norm_num
  have hby : cam.closestPointRight x y = w := by
    rw [StereoCameraPair.closestPointRight_def]
    dsimp only
    rw [hcross, hdirL, hdirR, StereoCameraPair.originRight_def]
    apply euclideanSpace_fin3_ext <;>
      simp [cam, unitBaselineCam, w, cross3_def, inner_fin3_eq] <;> norm_num
  have hbx_vis : cam.closestPointLeft x y ∈ cam.visibleRegion := by
    rw [cam.mem_visibleRegion_iff, hbx]
    refine ⟨by simp, ?_⟩
    have h : mulVec3 cam.rot (vec3 0 0 (1 / 2)) + cam.trans = vec3 (-1) 0 (1 / 2) := by
      apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam]
    rw [h]
    simp
  have hby_vis : cam.closestPointRight x y ∈ cam.visibleRegion := by
    rw [cam.mem_visibleRegion_iff, hby]
    refine ⟨by simp [w], ?_⟩
    have h : mulVec3 cam.rot w + cam.trans = vec3 (-1 / 2) (-1 / 2) (1 / 2) := by
      (apply euclideanSpace_fin3_ext <;> simp [cam, unitBaselineCam, w]); norm_num
    rw [h]
    simp
  have hw_vis : w ∈ cam.visibleRegion := hby ▸ hby_vis
  have hnorm_cross : ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖ = Real.sqrt 2 := by
    rw [hcross]
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _), ← sq, norm_sq_fin3_eq]
    simp; norm_num
  have hray1 : cam.rayDist x y = 1 / Real.sqrt 2 := by
    have hcond : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0 ∧
        cam.closestPointLeft x y ∈ cam.visibleRegion ∧
        cam.closestPointRight x y ∈ cam.visibleRegion := ⟨hne, hbx_vis, hby_vis⟩
    rw [StereoCameraPair.rayDist_def, ite_eq_left_iff.2 (fun h ↦ False.elim (h hcond)),
      hnorm_cross, hcross]
    have hnum : |⟪vec3 1 (-1) 0, mulVec3 cam.rotᵀ cam.trans⟫| = 1 := by
      rw [inner_fin3_eq]
      simp [cam, unitBaselineCam]
    rw [hnum]
  have hinv := cam.lineDist_invariant_of_focal_eq cam' rfl hfocal x y y' zero_lt_one
    (by rw [one_smul]; exact hdirR')
  have hbx'_not_vis : cam'.closestPointLeft x y' ∉ cam'.visibleRegion := by
    intro hvis
    rw [hinv.1, hbx, cam'.mem_visibleRegion_iff] at hvis
    have h2 := hvis.2
    have hrot : mulVec3 cam'.rot (vec3 0 0 (1 / 2)) + cam'.trans = vec3 (-1) (1 / 2) 0 := by
      apply euclideanSpace_fin3_ext <;> simp [cam', rotX90, mulVec3_apply, Fin.sum_univ_three]
    rw [hrot, inner_e3] at h2
    simp at h2
  have hray2 : cam'.rayDist x y' = 1 := by
    have hne' : cross3 (cam'.dirLeft x) (cam'.dirRight y') ≠ 0 := by
      have hrx : cam'.dirLeft x = cam.dirLeft x := by
        rw [StereoCameraPair.dirLeft_def, StereoCameraPair.dirLeft_def]
        rfl
      rw [hrx, hdirR']
      exact hne
    rw [StereoCameraPair.rayDist_def,
      ite_eq_right_iff.2 (fun h ↦ False.elim (hbx'_not_vis h.2.1)),
      ite_eq_right_iff.2 (fun h ↦ False.elim (hne' h))]
    have hnorm : ‖cam'.trans‖ ^ 2 = 1 := by
      rw [norm_sq_fin3_eq]
      simp [cam']
    exact (sq_eq_one_iff.1 hnorm).resolve_right (by linarith [norm_nonneg cam'.trans])
  have hdiff : cam.rayDist x y ≠ cam'.rayDist x y' := by
    rw [hray1, hray2]
    intro heq
    have hsqrt : Real.sqrt 2 = 1 := by
      have h := congrArg (· * Real.sqrt 2) heq
      rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 (by norm_num)), one_mul] at h
      exact h.symm
    have hsq := congrArg (· ^ 2) hsqrt
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨cam, cam', w, x, y, y', 1 / 2, 1 / 2, rfl, rfl, hfocal, hw_vis, hw_vis',
    by norm_num, by norm_num, hw_ray, hw'_ray, hbx_vis, hby_vis, hbx'_not_vis, hray1, hray2, hdiff⟩

/-- **Source Discrepancy 4 (Remark 2.6, `main.tex:761`)**:
for $K_l = K_r = I_3, R = \mathrm{rotY90}, t = (0, 0, 1)^\top$, the right epipole
$y_{\mathrm{e}} = (0, 0, 1)^\top \in \mathbb{P}^2$ satisfies $1 \cdot y_{\mathrm{e}} = K_r t$
and lies on every right epipolar line, whereas the source's left-epipole formula
$-K_l R^\top t = (1, 0, 0)^\top$ has third coordinate $0$ and cannot be written as
$\lambda_l x_{\mathrm{e}}$ for any $\lambda_l \in \mathbb{R}$ and $x_{\mathrm{e}} \in \mathbb{P}^2$.
-/
theorem discrepancy_remark_2_6_epipole :
    ∃ (cam : StereoCameraPair) (lamR : ℝ),
      0 < lamR ∧
      cam.trans 2 ≠ 0 ∧
      cam.IsEpipoleRight cam.epipoleRight ∧
      lamR • (cam.epipoleRight : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kr cam.trans ∧
      (∀ x : ImagePlane, cam.epipoleRight ∈ cam.epipolarLineRight x) ∧
      ¬ ∃ (lamL : ℝ) (xe : ImagePlane),
        lamL • (xe : EuclideanSpace ℝ (Fin 3)) =
          -mulVec3 cam.kl (mulVec3 cam.rotᵀ cam.trans) := by
  let cam : StereoCameraPair := {
    kl := 1
    kr := 1
    rot := rotY90
    trans := vec3 0 0 1
    kl_spec := isUpperTriangularPosDiag_one
    kr_spec := isUpperTriangularPosDiag_one
    rot_mem_SO3 := rotY90_mem_SO3
    trans_ne_zero := by
      intro h
      have h2 := congrFun (congrArg ofLp h) 2
      simp at h2
  }
  have ht2 : cam.trans 2 ≠ 0 := by simp [cam]
  have hepi_prop : cam.IsEpipoleRight cam.epipoleRight :=
    (cam.isEpipoleRight_iff_eq_epipoleRight ht2 cam.epipoleRight).2 rfl
  have hspec : (1 : ℝ) • (cam.epipoleRight : EuclideanSpace ℝ (Fin 3)) =
      mulVec3 cam.kr cam.trans := by
    have h := cam.epipoleRight_spec ht2
    have hv2 : mulVec3 cam.kr cam.trans 2 = 1 := by simp [cam]
    rwa [hv2] at h
  have hmem : ∀ x : ImagePlane, cam.epipoleRight ∈ cam.epipolarLineRight x :=
    fun x ↦ cam.epipoleRight_mem_epipolarLineRight ht2 x
  have hfail : ¬ ∃ (lamL : ℝ) (xe : ImagePlane),
      lamL • (xe : EuclideanSpace ℝ (Fin 3)) = -mulVec3 cam.kl (mulVec3 cam.rotᵀ cam.trans) := by
    rintro ⟨lamL, xe, h⟩
    have hvec : -mulVec3 cam.kl (mulVec3 cam.rotᵀ cam.trans) = -(vec3 (-1) 0 0) := by
      change -mulVec3 1 (mulVec3 rotY90ᵀ (vec3 0 0 1)) = _
      rw [mulVec3_rotY90_transpose, mulVec3_one]
    have hc0 := congrFun (congrArg ofLp h) 0
    have hc2 := congrFun (congrArg ofLp h) 2
    rw [hvec, ofLp_smul, Pi.smul_apply, smul_eq_mul, ofLp_neg, Pi.neg_apply,
      vec3_apply_zero] at hc0
    rw [hvec, ofLp_smul, Pi.smul_apply, ImagePlane.coe_apply_two, smul_eq_mul, mul_one,
      ofLp_neg, Pi.neg_apply, vec3_apply_two, neg_zero] at hc2
    rw [hc2] at hc0
    norm_num at hc0
  exact ⟨cam, 1, zero_lt_one, ht2, hepi_prop, hspec, hmem, hfail⟩

/-- **Source Discrepancy 5 (Section 3.1, `main.tex:834`)**:
for $N = 2$, point clouds $X, Y \in (\mathbb{P}^2)^2$, and unit cost $c \equiv 1$,
$\mathrm{OT}_c(X, Y) = 1$, whereas the unnormalized permutation sum
$\sum_{i=1}^N c(x^i, y^{\sigma(i)}) = 2 \neq 1$. -/
theorem discrepancy_section_3_1_ot_normalization :
    let X : Fin 2 → ImagePlane := fun i ↦ ImagePlane.mkXY (i : ℝ) 0
    let Y : Fin 2 → ImagePlane := fun j ↦ ImagePlane.mkXY (j : ℝ) 1
    let c : ImagePlane → ImagePlane → ℝ := fun _ _ ↦ 1
    (∀ x y : ImagePlane, 0 ≤ c x y) ∧
      otCost c X Y = 1 ∧
      ∀ σ : Equiv.Perm (Fin 2),
        ∑ i : Fin 2, c (X i) (Y (σ i)) = 2 ∧
        otCost c X Y ≠ ∑ i : Fin 2, c (X i) (Y (σ i)) := by
  intro X Y c
  have hnonneg : ∀ x y : ImagePlane, 0 ≤ c x y := fun _ _ ↦ zero_le_one
  have hot : otCost c X Y = 1 := by
    obtain ⟨σ, _, hσ⟩ := exists_perm_otCost_eq c X Y
    rw [hσ]
    simp [c]
  refine ⟨hnonneg, hot, fun σ ↦ ?_⟩
  have hsum : ∑ i : Fin 2, c (X i) (Y (σ i)) = 2 := by simp [c]
  exact ⟨hsum, by rw [hot, hsum]; norm_num⟩

/-- **Source Discrepancy 6 (Section 3.1, `main.tex:854-855`)**:
for $N = 2, M = 3, m = \frac{\min\{N, M\}}{\max\{N, M\}} = \frac{2}{3}$, point clouds
$X \in (\mathbb{P}^2)^2, Y \in (\mathbb{P}^2)^3$, and nonnegative cost $c \ge 0$ with cost matrix
$C = \bigl(\begin{smallmatrix} 0 & 0 & 1 \\ 1 & 1 & 1 \end{smallmatrix}\bigr)$, the
asymmetric-marginal partial OT problem `\eqref{eq:POT_matching}` achieves
$\mathrm{POT}_c(X, Y) \le \frac{1}{6}$,
whereas every feasible scaled binary plan $\Pi = c_0 B$ ($B \in \{0, 1\}^{2 \times 3}$) has cost
at least $\frac{2}{9} > \frac{1}{6}$. -/
theorem discrepancy_section_3_1_pot_non_binary :
    let X : Fin 2 → ImagePlane := fun i ↦ ImagePlane.mkXY (i : ℝ) 0
    let Y : Fin 3 → ImagePlane := fun j ↦ ImagePlane.mkXY (j : ℝ) 0
    let c : ImagePlane → ImagePlane → ℝ := fun x y ↦
      if (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧ (y : EuclideanSpace ℝ (Fin 3)) 0 ≠ 2 then 0 else 1
    let m : ℝ := ((min 2 3 : ℕ) : ℝ) / ((max 2 3 : ℕ) : ℝ)
    m = 2 / 3 ∧
      (∀ x y : ImagePlane, 0 ≤ c x y) ∧
      potCost c m X Y ≤ 1 / 6 ∧
      ∀ (scale : ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ),
        (∀ i j, B i j = 0 ∨ B i j = 1) →
        IsPartialTransportPlan 2 3 m (scale • B) →
        2 / 9 ≤ transportCost c X Y (scale • B) ∧
          potCost c m X Y < transportCost c X Y (scale • B) := by
  intro X Y c m
  have hm : m = 2 / 3 := by dsimp [m]; norm_num
  rw [hm]
  have hc_nonneg : ∀ x y : ImagePlane, 0 ≤ c x y := by
    intro x y
    dsimp [c]
    split_ifs <;> norm_num
  have hc_eval : ∀ (i : Fin 2) (j : Fin 3),
      c (X i) (Y j) = if i = 0 ∧ j ≠ 2 then 0 else 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, c]
  let P₀ : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      match i, j with
      | 0, 0 => 1 / 4
      | 0, 1 => 1 / 4
      | 1, 0 => 1 / 12
      | 1, 1 => 1 / 12
      | _, _ => 0
  have hP₀ : IsPartialTransportPlan 2 3 (2 / 3) P₀ := by
    rw [isPartialTransportPlan_iff]
    refine ⟨fun i j ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [P₀]
    · simp [Fin.sum_univ_two, Fin.sum_univ_three, P₀]; norm_num
    · fin_cases i <;> simp [Fin.sum_univ_three, P₀] <;> norm_num
    · fin_cases j <;> simp [Fin.sum_univ_two, P₀] <;> norm_num
  have hpot_le : potCost c (2 / 3) X Y ≤ 1 / 6 := by
    refine (potCost_le_of_isPartialTransportPlan c X Y hP₀).trans_eq ?_
    rw [transportCost_def]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, P₀, hc_eval]; norm_num
  refine ⟨rfl, hc_nonneg, hpot_le, fun scale B hB hplan ↦ ?_⟩
  rw [isPartialTransportPlan_iff] at hplan
  obtain ⟨_, hmass, hrow, _⟩ := hplan
  have hb_nonneg : ∀ i j, 0 ≤ B i j := fun i j ↦ by rcases hB i j with h | h <;> linarith
  have hb_le_one : ∀ i j, B i j ≤ 1 := fun i j ↦ by rcases hB i j with h | h <;> linarith
  have hmass_exp : scale * (B 0 0 + B 0 1 + B 0 2 + B 1 0 + B 1 1 + B 1 2) = 2 / 3 := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul] at hmass
    linarith
  have hscale_pos : 0 < scale := by
    by_contra hle
    push Not at hle
    have hsum_nonneg : 0 ≤ B 0 0 + B 0 1 + B 0 2 + B 1 0 + B 1 1 + B 1 2 := by
      linarith [hb_nonneg 0 0, hb_nonneg 0 1, hb_nonneg 0 2,
        hb_nonneg 1 0, hb_nonneg 1 1, hb_nonneg 1 2]
    have hprod_le : scale * (B 0 0 + B 0 1 + B 0 2 + B 1 0 + B 1 1 + B 1 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hsum_nonneg
    linarith
  have hrow0 : scale * (B 0 0 + B 0 1 + B 0 2) ≤ 1 / 2 := by
    have hr := hrow 0
    simp only [Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul] at hr
    linarith
  let z₀ : ℝ := B 0 0 + B 0 1
  let z₁ : ℝ := B 0 2 + B 1 0 + B 1 1 + B 1 2
  have hz₀_le : z₀ ≤ 2 := by dsimp [z₀]; linarith [hb_le_one 0 0, hb_le_one 0 1]
  have hz₁_ge : 1 ≤ z₁ := by
    by_contra hlt
    push Not at hlt
    have h02 : B 0 2 = 0 := (hB 0 2).resolve_right (fun h ↦ by
      dsimp [z₁] at hlt; linarith [hb_nonneg 1 0, hb_nonneg 1 1, hb_nonneg 1 2])
    have h10 : B 1 0 = 0 := (hB 1 0).resolve_right (fun h ↦ by
      dsimp [z₁] at hlt; linarith [hb_nonneg 0 2, hb_nonneg 1 1, hb_nonneg 1 2])
    have h11 : B 1 1 = 0 := (hB 1 1).resolve_right (fun h ↦ by
      dsimp [z₁] at hlt; linarith [hb_nonneg 0 2, hb_nonneg 1 0, hb_nonneg 1 2])
    have h12 : B 1 2 = 0 := (hB 1 2).resolve_right (fun h ↦ by
      dsimp [z₁] at hlt; linarith [hb_nonneg 0 2, hb_nonneg 1 0, hb_nonneg 1 1])
    have hmass0 : scale * (B 0 0 + B 0 1) = 2 / 3 := by
      have hm := hmass_exp; rw [h02, h10, h11, h12] at hm; linarith
    have hrow0' : scale * (B 0 0 + B 0 1) ≤ 1 / 2 := by
      have hr := hrow0; rw [h02] at hr; linarith
    linarith
  have hsum_le : z₀ + z₁ ≤ 3 * z₁ := by linarith
  have hmul_le : scale * (z₀ + z₁) ≤ 3 * (scale * z₁) := by
    have := mul_le_mul_of_nonneg_left hsum_le hscale_pos.le
    linarith
  have hmass_z : scale * (z₀ + z₁) = 2 / 3 := by dsimp [z₀, z₁]; linarith
  have hcost_eq : transportCost c X Y (scale • B) = scale * z₁ := by
    rw [transportCost_def]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, hc_eval, z₁]
    ring
  have hcost_ge : 2 / 9 ≤ transportCost c X Y (scale • B) := by rw [hcost_eq]; linarith
  exact ⟨hcost_ge, lt_of_le_of_lt hpot_le (lt_of_lt_of_le (by norm_num) hcost_ge)⟩

end Papers.arxiv_2601_12423
