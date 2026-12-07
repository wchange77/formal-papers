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

public import Papers.arxiv_2601_12423.RayDistance

/-!
# Fundamental Matrix, Epipolar Lines, Epipolar Distance, and Epipolar Rays

Section 2.2 of *HOT-POT: Optimal Transport for Sparse Stereo Matching*
(`arXiv:2601.12423v2`) in `Papers.arxiv_2601_12423`:
- Skew-symmetric `crossMatrix`, `fundamentalMatrix` (`\eqref{eq:fundamental_constraint}`), and swap.
- Epipolar lines (`epipolarLineRight`, `epipolarLineLeft`, `\eqref{epiline}`), line-intersection
  equivalence, `epipolarDistRight`/`Left` (`\eqref{eq:di}`, `\eqref{eq:dj}`), attainment, and
  `epipolarDist` (`\eqref{eq:epipolar_distance}`).
- Degenerate cases (Remark 2.5), right epipole (`epipoleRight`, `IsEpipoleRight`), epipolar rays
  (`epipolarRayRight`, `\eqref{eq:half-epipolar}`), and `squareImage` coincidence
  (`\eqref{eq:half-line-intersection}`).

## Source discrepancies
- Remark 2.6 (`\label{eq:epipole}`, line 761): the prose defines the right epipole $y_{\mathrm{e}}$
  via $w = 0$ ($\lambda_r y_{\mathrm{e}} = K_r t$), whereas `\eqref{eq:epipole}` prints
  $\lambda_l x_{\mathrm{e}} = -K_l R^\top t$.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12423

open Matrix WithLp
open scoped RealInnerProductSpace

/-! ### 1. Skew-Symmetric Cross-Product Matrix (`\eqref{eq:epi-cross}`) and Square Image -/

/-- Definitional unfolding of `crossMatrix` via `TauCeti.crossProductMatrix`. -/
theorem crossMatrix_def (t : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix t = TauCeti.crossProductMatrix ℝ (ofLp t) := rfl

/-- Left multiplication by `crossMatrix t` computes the 3D cross product $t \times v$. -/
@[simp] theorem mulVec3_crossMatrix (t v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 (crossMatrix t) v = cross3 t v := by
  rw [crossMatrix_def, mulVec3_eq_toEuclideanLin]
  exact (EuclideanSpace.cross3_eq_toEuclideanLin_crossProductMatrix t v).symm

/-- `crossMatrix t` is skew-symmetric: $T^\top = -T$. -/
@[simp] theorem crossMatrix_transpose (t : EuclideanSpace ℝ (Fin 3)) :
    (crossMatrix t)ᵀ = -crossMatrix t := TauCeti.transpose_crossProductMatrix (ofLp t)

@[simp] theorem crossMatrix_neg (t : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix (-t) = -crossMatrix t := map_neg (TauCeti.crossProductMatrix ℝ) (ofLp t)

@[simp] theorem crossMatrix_smul (c : ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix (c • t) = c • crossMatrix t := map_smul (TauCeti.crossProductMatrix ℝ) c (ofLp t)

/-- $\mathrm{SO}(3)$ conjugation of the cross-product matrix:
$[R t]_\times = R [t]_\times R^\top$. -/
theorem crossMatrix_mulVec3_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix (mulVec3 R t) = R * crossMatrix t * Rᵀ := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [Matrix.toLin'_apply, crossMatrix_def, ofLp_mulVec3, TauCeti.crossProductMatrix_mulVec,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR,
    Matrix.mulVec_mulVec, rot_mul_transpose hR, Matrix.one_mulVec]

/-- Square image region $I_a := [-a, a]^2 \times \{1\} \subset \mathbb{P}^2$
(Remark 2.6, lines 754–756). -/
def squareImage (a : ℝ) : Set ImagePlane :=
  {y | (y : EuclideanSpace ℝ (Fin 3)) 0 ∈ Set.Icc (-a) a ∧
    (y : EuclideanSpace ℝ (Fin 3)) 1 ∈ Set.Icc (-a) a}
@[simp] theorem mem_squareImage_iff (a : ℝ) (y : ImagePlane) :
    y ∈ squareImage a ↔
      (y : EuclideanSpace ℝ (Fin 3)) 0 ∈ Set.Icc (-a) a ∧
        (y : EuclideanSpace ℝ (Fin 3)) 1 ∈ Set.Icc (-a) a := Iff.rfl

/-! ### 2. Fundamental Matrix and Epipolar Constraint -/

namespace StereoCameraPair

section
variable (cam : StereoCameraPair)

/-- Action of the fundamental matrix: $F x = K_r^{-\top} (t \times R K_l^{-1} x)$. -/
theorem mulVec3_fundamentalMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 cam.fundamentalMatrix x =
      mulVec3 (cam.kr⁻¹)ᵀ (cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x))) := by
  rw [fundamentalMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
    mulVec3_mul, mulVec3_mul, mulVec3_mul, mulVec3_crossMatrix]

/-- Bilinear form $\langle F x, y \rangle = \langle t \times R K_l^{-1} x, K_r^{-1} y \rangle$. -/
theorem inner_fundamentalMatrix_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪mulVec3 cam.fundamentalMatrix x, y⟫ =
      ⟪cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x)), mulVec3 cam.kr⁻¹ y⟫ := by
  rw [mulVec3_fundamentalMatrix, inner_mulVec3_right, Matrix.transpose_transpose]

/-- Ray-direction identity $\langle F x, y \rangle = \langle r_x \times r_y, R^\top t \rangle$. -/
theorem inner_fundamentalMatrix_eq_inner_cross3 (x y : ImagePlane) :
    ⟪mulVec3 cam.fundamentalMatrix x, y⟫ =
      ⟪cross3 (cam.dirLeft x) (cam.dirRight y), mulVec3 cam.rotᵀ cam.trans⟫ := by
  rw [inner_fundamentalMatrix_eq, ← dirLeft_def]
  have ht : cam.trans = mulVec3 cam.rot (mulVec3 cam.rotᵀ cam.trans) :=
    (mulVec3_rot_cancel cam.rot_mem_SO3 cam.trans).symm
  have hy : mulVec3 cam.kr⁻¹ y = mulVec3 cam.rot (cam.dirRight y) := by
    rw [dirRight_def, mulVec3_rot_cancel cam.rot_mem_SO3]
  conv_lhs =>
    rw [ht, hy, cross3_mulVec3_of_mem_SO3 cam.rot_mem_SO3,
      inner_mulVec3_of_mem_SO3 cam.rot_mem_SO3,
      cross3_anticomm (mulVec3 cam.rotᵀ cam.trans), inner_neg_left, inner_cross3_swap,
      cross3_anticomm (mulVec3 cam.rotᵀ cam.trans), inner_neg_right, neg_neg,
      ← inner_cross3_swap]

/-- **Epipolar constraint** (`\eqref{eq:fundamental_constraint}`, line 643):
projective correspondences satisfy $y^\top F x = \langle F x, y \rangle = 0$. -/
theorem inner_fundamentalMatrix_eq_zero_of_isProjectiveRel
    {w : EuclideanSpace ℝ (Fin 3)} {x y : ImagePlane} {lamL lamR : ℝ}
    (hproj : cam.IsProjectiveRel w x y lamL lamR) :
    ⟪mulVec3 cam.fundamentalMatrix x, y⟫ = 0 := by
  obtain ⟨hwL, hwR⟩ := (cam.isProjectiveRel_iff_lines w x y lamL lamR).1 hproj
  rw [inner_fundamentalMatrix_eq_inner_cross3]
  have hdiff : mulVec3 cam.rotᵀ cam.trans = lamR • cam.dirRight y - lamL • cam.dirLeft x := by
    have h0 : lamL • cam.dirLeft x = lamR • cam.dirRight y - mulVec3 cam.rotᵀ cam.trans := by
      rw [← hwL, hwR, originRight_def, sub_eq_add_neg]
    rw [h0]; abel
  rw [hdiff, inner_sub_right, inner_smul_right, inner_smul_right, cross3_inner_right,
    cross3_inner_left, mul_zero, mul_zero, sub_self]

/-- Left-right camera swap transposes the fundamental matrix: $F_{\mathrm{swap}} = F^\top$. -/
theorem fundamentalMatrix_swap : cam.swap.fundamentalMatrix = cam.fundamentalMatrixᵀ := by
  have hconj : crossMatrix (-mulVec3 cam.rotᵀ cam.trans) * cam.rotᵀ =
      cam.rotᵀ * (crossMatrix cam.trans)ᵀ := by
    rw [crossMatrix_neg, crossMatrix_mulVec3_of_mem_SO3 (transpose_mem_SO3 cam.rot_mem_SO3),
      Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_assoc,
      rot_mul_transpose cam.rot_mem_SO3, Matrix.mul_one, crossMatrix_transpose, Matrix.mul_neg]
  rw [fundamentalMatrix_def, fundamentalMatrix_def, swap_kl, swap_kr, swap_rot, swap_trans,
    Matrix.mul_assoc (cam.kl⁻¹)ᵀ _ cam.rotᵀ, hconj]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! ### 3. Epipolar Lines and Symmetric Epipolar Distance
(`\eqref{epiline}`, `\eqref{eq:di}`, `\eqref{eq:dj}`, `\eqref{eq:epipolar_distance}`) -/

/-- Right epipolar line (`\eqref{epiline}`, line 648):
$\{y \in \mathbb{P}^2 \mid \langle F x, y \rangle = 0\}$. -/
def epipolarLineRight (x : ImagePlane) : Set ImagePlane :=
  {y | ⟪mulVec3 cam.fundamentalMatrix x, y⟫ = 0}
@[simp] theorem mem_epipolarLineRight_iff (x y : ImagePlane) :
    y ∈ cam.epipolarLineRight x ↔ ⟪mulVec3 cam.fundamentalMatrix x, y⟫ = 0 := Iff.rfl

/-- 2D coordinate form of the right epipolar line (`\eqref{epiline}`, line 648). -/
def epipolarLineRightCoords (x : ImagePlane) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | ⟪mulVec3 cam.fundamentalMatrix x, ImagePlane.mkXY (s 0) (s 1)⟫ = 0}
@[simp] theorem mem_epipolarLineRightCoords_iff (x : ImagePlane) (s : EuclideanSpace ℝ (Fin 2)) :
    s ∈ cam.epipolarLineRightCoords x ↔
      ⟪mulVec3 cam.fundamentalMatrix x, ImagePlane.mkXY (s 0) (s 1)⟫ = 0 := Iff.rfl

/-- `imagePlaneEquiv` identifies `epipolarLineRight` with `epipolarLineRightCoords`. -/
theorem imagePlaneEquiv_mem_epipolarLineRightCoords_iff (x y : ImagePlane) :
    imagePlaneEquiv y ∈ cam.epipolarLineRightCoords x ↔ y ∈ cam.epipolarLineRight x := by
  have hy : ImagePlane.mkXY (imagePlaneEquiv y 0) (imagePlaneEquiv y 1) = y :=
    imagePlaneEquiv.left_inv y
  rw [mem_epipolarLineRightCoords_iff, hy, mem_epipolarLineRight_iff]

/-- Left epipolar line (line 701): $\{x \in \mathbb{P}^2 \mid \langle x, F^\top y \rangle = 0\}$. -/
def epipolarLineLeft (y : ImagePlane) : Set ImagePlane :=
  {x | ⟪(x : EuclideanSpace ℝ (Fin 3)), mulVec3 cam.fundamentalMatrixᵀ y⟫ = 0}
@[simp] theorem mem_epipolarLineLeft_iff (x y : ImagePlane) :
    x ∈ cam.epipolarLineLeft y ↔
      ⟪(x : EuclideanSpace ℝ (Fin 3)), mulVec3 cam.fundamentalMatrixᵀ y⟫ = 0 := Iff.rfl

/-- Epipolar incidence symmetry: $x \in E_l(y) \iff y \in E_r(x)$. -/
theorem mem_epipolarLineLeft_iff_mem_epipolarLineRight (x y : ImagePlane) :
    x ∈ cam.epipolarLineLeft y ↔ y ∈ cam.epipolarLineRight x := by
  rw [mem_epipolarLineLeft_iff, mem_epipolarLineRight_iff, ← inner_mulVec3_right, real_inner_comm]

/-- Left epipolar line equals the right epipolar line of `cam.swap`. -/
theorem epipolarLineLeft_eq_swap_epipolarLineRight (y : ImagePlane) :
    cam.epipolarLineLeft y = cam.swap.epipolarLineRight y := by
  ext x; rw [mem_epipolarLineLeft_iff, mem_epipolarLineRight_iff, cam.fundamentalMatrix_swap,
    real_inner_comm]

/-- Any projective correspondence $(x, y)$ satisfies $y \in E_r(x)$. -/
theorem mem_epipolarLineRight_of_isProjectiveRel
    {w : EuclideanSpace ℝ (Fin 3)} {x y : ImagePlane} {lamL lamR : ℝ}
    (hproj : cam.IsProjectiveRel w x y lamL lamR) : y ∈ cam.epipolarLineRight x :=
  cam.inner_fundamentalMatrix_eq_zero_of_isProjectiveRel hproj

/-- Geometric characterization for non-parallel rays:
$y \in E_r(x)$ iff the back-projected 3D lines $\mathcal{L}_x$ and $\mathcal{L}_y$ intersect. -/
theorem mem_epipolarLineRight_iff_inter_lines (x y : ImagePlane)
    (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0) :
    y ∈ cam.epipolarLineRight x ↔ (cam.lineLeft x ∩ cam.lineRight y).Nonempty := by
  constructor
  · intro hy
    have h0 : ⟪cross3 (cam.dirLeft x) (cam.dirRight y), mulVec3 cam.rotᵀ cam.trans⟫ = 0 := by
      rw [← inner_fundamentalMatrix_eq_inner_cross3]; exact hy
    have hbeq : cam.closestPointLeft x y = cam.closestPointRight x y := by
      rw [← sub_eq_zero, cam.closestPointLeft_sub_closestPointRight x y hne, h0, zero_div,
        zero_smul]
    exact ⟨cam.closestPointLeft x y, cam.closestPointLeft_mem_lineLeft x y,
      hbeq ▸ cam.closestPointRight_mem_lineRight x y⟩
  · rintro ⟨w, hwL, hwR⟩
    obtain ⟨lamL, hwL'⟩ := (cam.mem_lineLeft_iff x w).1 hwL
    obtain ⟨lamR, hwR'⟩ := (cam.mem_lineRight_iff y w).1 hwR
    exact cam.mem_epipolarLineRight_of_isProjectiveRel
      ((cam.isProjectiveRel_iff_lines w x y lamL lamR).2 ⟨hwL', hwR'⟩)

/-- Degenerate epipolar line (line 672): if $P_2(F x) = 0$ and $(F x)_3 = 0$,
$E_r(x) = \mathbb{P}^2$. -/
theorem epipolarLineRight_eq_univ_of_proj2_eq_zero (x : ImagePlane)
    (hp2 : proj2 (mulVec3 cam.fundamentalMatrix x) = 0)
    (h3 : mulVec3 cam.fundamentalMatrix x 2 = 0) : cam.epipolarLineRight x = Set.univ := by
  have hfx : mulVec3 cam.fundamentalMatrix x = 0 := by
    rw [eq_smul_e3_of_proj2_eq_zero hp2, h3, zero_smul]
  ext y; simp [mem_epipolarLineRight_iff, hfx]

/-- Degenerate epipolar line (line 673): if $P_2(F x) = 0$ and $(F x)_3 \neq 0$,
$E_r(x) = \emptyset$. -/
theorem epipolarLineRight_eq_empty_of_proj2_eq_zero (x : ImagePlane)
    (hp2 : proj2 (mulVec3 cam.fundamentalMatrix x) = 0)
    (h3 : mulVec3 cam.fundamentalMatrix x 2 ≠ 0) : cam.epipolarLineRight x = ∅ := by
  ext y
  rw [mem_epipolarLineRight_iff, eq_smul_e3_of_proj2_eq_zero hp2, inner_smul_left, conj_trivial,
    e3_inner, ImagePlane.coe_apply_two, mul_one, Set.mem_empty_iff_false, iff_false]
  exact h3

/-- Epipolar distance $d_r^{\mathrm{epi}}(x, y)$ in the right image (`\eqref{eq:di}`,
lines 655–665). -/
def epipolarDistRight (x y : ImagePlane) : ℝ :=
  let fx := mulVec3 cam.fundamentalMatrix x
  if proj2 fx ≠ 0 then |⟪fx, y⟫| / ‖proj2 fx‖ else |fx 2|
theorem epipolarDistRight_def (x y : ImagePlane) :
    cam.epipolarDistRight x y =
      let fx := mulVec3 cam.fundamentalMatrix x
      if proj2 fx ≠ 0 then |⟪fx, y⟫| / ‖proj2 fx‖ else |fx 2| := by rfl
theorem epipolarDistRight_nonneg (x y : ImagePlane) : 0 ≤ cam.epipolarDistRight x y := by
  rw [epipolarDistRight_def]; dsimp only; split_ifs <;> positivity

/-- Epipolar distance $d_l^{\mathrm{epi}}(x, y)$ in the left image (`\eqref{eq:dj}`,
lines 702–713). -/
def epipolarDistLeft (x y : ImagePlane) : ℝ :=
  let fty := mulVec3 cam.fundamentalMatrixᵀ y
  if proj2 fty ≠ 0 then |⟪(x : EuclideanSpace ℝ (Fin 3)), fty⟫| / ‖proj2 fty‖ else |fty 2|
theorem epipolarDistLeft_def (x y : ImagePlane) :
    cam.epipolarDistLeft x y =
      let fty := mulVec3 cam.fundamentalMatrixᵀ y
      if proj2 fty ≠ 0 then
        |⟪(x : EuclideanSpace ℝ (Fin 3)), fty⟫| / ‖proj2 fty‖
      else |fty 2| := by rfl
theorem epipolarDistLeft_nonneg (x y : ImagePlane) : 0 ≤ cam.epipolarDistLeft x y := by
  rw [epipolarDistLeft_def]; dsimp only; split_ifs <;> positivity

/-- Left epipolar distance equals right epipolar distance for `cam.swap`. -/
theorem epipolarDistLeft_eq_swap_epipolarDistRight (x y : ImagePlane) :
    cam.epipolarDistLeft x y = cam.swap.epipolarDistRight y x := by
  rw [epipolarDistLeft_def, epipolarDistRight_def, cam.fundamentalMatrix_swap]
  dsimp only; rw [real_inner_comm]

/-- Symmetric epipolar distance $d^{\mathrm{epi}}(x, y) :=
\frac{d_l^{\mathrm{epi}}(x, y) + d_r^{\mathrm{epi}}(x, y)}{2}$
(`\eqref{eq:epipolar_distance}`, lines 716–721). -/
def epipolarDist (x y : ImagePlane) : ℝ :=
  (cam.epipolarDistLeft x y + cam.epipolarDistRight x y) / 2
theorem epipolarDist_def (x y : ImagePlane) :
    cam.epipolarDist x y = (cam.epipolarDistLeft x y + cam.epipolarDistRight x y) / 2 := by rfl
theorem epipolarDist_nonneg (x y : ImagePlane) : 0 ≤ cam.epipolarDist x y := by
  rw [epipolarDist_def]
  exact div_nonneg (add_nonneg (cam.epipolarDistLeft_nonneg x y)
    (cam.epipolarDistRight_nonneg x y)) (by norm_num)

/-- Left-right camera swap symmetry: $d_{\mathrm{swap}}^{\mathrm{epi}}(y, x) =
d^{\mathrm{epi}}(x, y)$. -/
theorem epipolarDist_swap (x y : ImagePlane) :
    cam.swap.epipolarDist y x = cam.epipolarDist x y := by
  have hr : cam.swap.epipolarDistLeft y x = cam.epipolarDistRight x y := by
    rw [cam.swap.epipolarDistLeft_eq_swap_epipolarDistRight, epipolarDistRight_def,
      epipolarDistRight_def, fundamentalMatrix_swap, fundamentalMatrix_swap,
      Matrix.transpose_transpose]
  rw [epipolarDist_def, epipolarDist_def, hr,
    ← cam.epipolarDistLeft_eq_swap_epipolarDistRight x y, add_comm]

/-- Explicit symmetric formula `\eqref{eq:epipolar_distance}` (lines 723–729). -/
theorem epipolarDist_eq_of_proj2_ne_zero (x y : ImagePlane)
    (hx : proj2 (mulVec3 cam.fundamentalMatrix x) ≠ 0)
    (hy : proj2 (mulVec3 cam.fundamentalMatrixᵀ y) ≠ 0) :
    cam.epipolarDist x y =
      (|⟪mulVec3 cam.fundamentalMatrix x, y⟫| / 2) *
        (1 / ‖proj2 (mulVec3 cam.fundamentalMatrix x)‖ +
          1 / ‖proj2 (mulVec3 cam.fundamentalMatrixᵀ y)‖) := by
  have hinner : |⟪(x : EuclideanSpace ℝ (Fin 3)), mulVec3 cam.fundamentalMatrixᵀ y⟫| =
      |⟪mulVec3 cam.fundamentalMatrix x, y⟫| := by rw [← inner_mulVec3_right, real_inner_comm]
  rw [epipolarDist_def, epipolarDistLeft_def, epipolarDistRight_def]; dsimp only
  rw [ite_eq_left_iff.2 (fun h ↦ False.elim (hy (not_not.1 h))),
    ite_eq_left_iff.2 (fun h ↦ False.elim (hx (not_not.1 h))), hinner]; ring

/-- Vanishing of `epipolarDistRight`, `epipolarDistLeft`, and `epipolarDist` on projective
correspondences `\eqref{eq:model}`. -/
theorem epipolarDistRight_eq_zero_of_isProjectiveRel
    {w : EuclideanSpace ℝ (Fin 3)} {x y : ImagePlane} {lamL lamR : ℝ}
    (hproj : cam.IsProjectiveRel w x y lamL lamR) : cam.epipolarDistRight x y = 0 := by
  have h0 := cam.inner_fundamentalMatrix_eq_zero_of_isProjectiveRel hproj
  rw [epipolarDistRight_def]; dsimp only; split_ifs with hp2
  · simp [h0]
  · rw [eq_smul_e3_of_proj2_eq_zero (not_not.1 hp2), inner_smul_left, conj_trivial, e3_inner,
      ImagePlane.coe_apply_two, mul_one] at h0; simp [h0]
theorem epipolarDistLeft_eq_zero_of_isProjectiveRel
    {w : EuclideanSpace ℝ (Fin 3)} {x y : ImagePlane} {lamL lamR : ℝ}
    (hproj : cam.IsProjectiveRel w x y lamL lamR) : cam.epipolarDistLeft x y = 0 := by
  have h0 : ⟪(x : EuclideanSpace ℝ (Fin 3)), mulVec3 cam.fundamentalMatrixᵀ y⟫ = 0 := by
    rw [← inner_mulVec3_right]; exact cam.inner_fundamentalMatrix_eq_zero_of_isProjectiveRel hproj
  rw [epipolarDistLeft_def]; dsimp only; split_ifs with hp2
  · simp [h0]
  · rw [eq_smul_e3_of_proj2_eq_zero (not_not.1 hp2), inner_smul_right, inner_e3,
      ImagePlane.coe_apply_two, mul_one] at h0; simp [h0]
theorem epipolarDist_eq_zero_of_isProjectiveRel
    {w : EuclideanSpace ℝ (Fin 3)} {x y : ImagePlane} {lamL lamR : ℝ}
    (hproj : cam.IsProjectiveRel w x y lamL lamR) : cam.epipolarDist x y = 0 := by
  rw [epipolarDist_def, cam.epipolarDistLeft_eq_zero_of_isProjectiveRel hproj,
    cam.epipolarDistRight_eq_zero_of_isProjectiveRel hproj]; norm_num

/-- Minimal point-to-line distance property of `epipolarDistRight` (line 653). -/
theorem epipolarDistRight_le_dist_of_mem_epipolarLineRight (x y : ImagePlane)
    (hp2 : proj2 (mulVec3 cam.fundamentalMatrix x) ≠ 0)
    {y' : ImagePlane} (hy' : y' ∈ cam.epipolarLineRight x) :
    cam.epipolarDistRight x y ≤ dist y y' := by
  let fx := mulVec3 cam.fundamentalMatrix x
  have hnorm_pos : 0 < ‖proj2 fx‖ := norm_pos_iff.2 hp2
  rw [epipolarDistRight_def]; dsimp only
  rw [ite_eq_left_iff.2 (fun h ↦ False.elim (hp2 (not_not.1 h))), div_le_iff₀ hnorm_pos]
  have hinner : ⟪fx, y⟫ = ⟪proj2 fx, proj2 y - proj2 y'⟫ := by
    calc ⟪fx, y⟫ = ⟪fx, y⟫ - ⟪fx, y'⟫ := by rw [show ⟪fx, y'⟫ = 0 from hy', sub_zero]
      _ = ⟪proj2 fx, proj2 y - proj2 y'⟫ := by
          simp only [inner_fin3_eq, inner_fin2_eq, PiLp.sub_apply, proj2_apply_zero,
            proj2_apply_one, ImagePlane.coe_apply_two]; ring
  have hdist : ‖proj2 y - proj2 y'‖ = dist y y' := by
    refine (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).1 ?_
    change ‖proj2 y - proj2 y'‖ ^ 2 =
      dist (y : EuclideanSpace ℝ (Fin 3)) (y' : EuclideanSpace ℝ (Fin 3)) ^ 2
    rw [dist_eq_norm]
    simp only [norm_sq_fin2_eq, norm_sq_fin3_eq, PiLp.sub_apply, proj2_apply_zero,
      proj2_apply_one, ImagePlane.coe_apply_two, sub_self]; ring
  calc |⟪fx, y⟫| = |⟪proj2 fx, proj2 y - proj2 y'⟫| := by rw [hinner]
    _ ≤ ‖proj2 fx‖ * ‖proj2 y - proj2 y'‖ := abs_real_inner_le_norm _ _
    _ = dist y y' * ‖proj2 fx‖ := by rw [hdist, mul_comm]

/-- Attainment of `epipolarDistRight` on the right epipolar line (line 653). -/
theorem exists_mem_epipolarLineRight_dist_eq (x y : ImagePlane)
    (hp2 : proj2 (mulVec3 cam.fundamentalMatrix x) ≠ 0) :
    ∃ y' ∈ cam.epipolarLineRight x, dist y y' = cam.epipolarDistRight x y := by
  let fx := mulVec3 cam.fundamentalMatrix x
  have hnorm_pos : 0 < ‖proj2 fx‖ := norm_pos_iff.2 hp2
  have hnorm_sq_eq : ‖proj2 fx‖ ^ 2 = fx 0 ^ 2 + fx 1 ^ 2 := by rw [norm_sq_fin2_eq]; rfl
  let c : ℝ := ⟪fx, y⟫ / ‖proj2 fx‖ ^ 2
  let y' : ImagePlane := ImagePlane.mkXY
    ((y : EuclideanSpace ℝ (Fin 3)) 0 - c * fx 0)
    ((y : EuclideanSpace ℝ (Fin 3)) 1 - c * fx 1)
  refine ⟨y', ?_, ?_⟩
  · rw [mem_epipolarLineRight_iff]; change ⟪fx, y'⟫ = 0
    have hmul : c * (fx 0 ^ 2 + fx 1 ^ 2) = ⟪fx, y⟫ := by
      dsimp [c]; rw [← hnorm_sq_eq, div_mul_cancel₀ _ (pow_pos hnorm_pos 2).ne']
    have hy_eq : ⟪fx, y⟫ = fx 0 * (y : EuclideanSpace ℝ (Fin 3)) 0 +
        fx 1 * (y : EuclideanSpace ℝ (Fin 3)) 1 + fx 2 := by
      rw [inner_fin3_eq, y.coe_apply_two, mul_one]
    rw [inner_fin3_eq]
    simp only [y', ImagePlane.mkXY_apply_zero, ImagePlane.mkXY_apply_one,
      ImagePlane.coe_apply_two, mul_one]; linarith
  · rw [epipolarDistRight_def]; dsimp only
    rw [ite_eq_left_iff.2 (fun h ↦ False.elim (hp2 (not_not.1 h)))]
    refine (sq_eq_sq₀ dist_nonneg (div_nonneg (abs_nonneg _) hnorm_pos.le)).1 ?_
    change dist (y : EuclideanSpace ℝ (Fin 3)) (y' : EuclideanSpace ℝ (Fin 3)) ^ 2 = _
    rw [dist_eq_norm, norm_sq_fin3_eq, div_pow, sq_abs]
    simp only [y', PiLp.sub_apply, ImagePlane.mkXY_apply_zero, ImagePlane.mkXY_apply_one,
      ImagePlane.coe_apply_two, sub_self, zero_pow two_ne_zero, add_zero]
    calc ((y : EuclideanSpace ℝ (Fin 3)) 0 - ((y : EuclideanSpace ℝ (Fin 3)) 0 - c * fx 0)) ^ 2 +
          ((y : EuclideanSpace ℝ (Fin 3)) 1 - ((y : EuclideanSpace ℝ (Fin 3)) 1 - c * fx 1)) ^ 2
        = c ^ 2 * ‖proj2 fx‖ ^ 2 := by rw [hnorm_sq_eq]; ring
      _ = ⟪mulVec3 cam.fundamentalMatrix x, y⟫ ^ 2 / ‖proj2 fx‖ ^ 2 := by
          dsimp [c, fx]; field_simp [hnorm_pos.ne']

/-- Minimal point-to-line distance property of `epipolarDistLeft` (line 700). -/
theorem epipolarDistLeft_le_dist_of_mem_epipolarLineLeft (x y : ImagePlane)
    (hp2 : proj2 (mulVec3 cam.fundamentalMatrixᵀ y) ≠ 0)
    {x' : ImagePlane} (hx' : x' ∈ cam.epipolarLineLeft y) :
    cam.epipolarDistLeft x y ≤ dist x x' := by
  rw [cam.epipolarDistLeft_eq_swap_epipolarDistRight]
  rw [cam.epipolarLineLeft_eq_swap_epipolarLineRight] at hx'
  exact cam.swap.epipolarDistRight_le_dist_of_mem_epipolarLineRight y x
    (by simpa only [cam.fundamentalMatrix_swap] using hp2) hx'

/-- Attainment of `epipolarDistLeft` on the left epipolar line (line 700). -/
theorem exists_mem_epipolarLineLeft_dist_eq (x y : ImagePlane)
    (hp2 : proj2 (mulVec3 cam.fundamentalMatrixᵀ y) ≠ 0) :
    ∃ x' ∈ cam.epipolarLineLeft y, dist x x' = cam.epipolarDistLeft x y := by
  rw [cam.epipolarDistLeft_eq_swap_epipolarDistRight,
    cam.epipolarLineLeft_eq_swap_epipolarLineRight]
  exact cam.swap.exists_mem_epipolarLineRight_dist_eq y x
    (by simpa only [cam.fundamentalMatrix_swap] using hp2)

/-- Exact comparison between `epipolarDistRight` and unclipped `lineDist`. -/
theorem epipolarDistRight_mul_norm_proj2_eq_lineDist_mul_norm_cross3 (x y : ImagePlane)
    (hp2 : proj2 (mulVec3 cam.fundamentalMatrix x) ≠ 0)
    (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0) :
    cam.epipolarDistRight x y * ‖proj2 (mulVec3 cam.fundamentalMatrix x)‖ =
      cam.lineDist x y * ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖ := by
  have hp2_pos : 0 < ‖proj2 (mulVec3 cam.fundamentalMatrix x)‖ := norm_pos_iff.2 hp2
  have hne_pos : 0 < ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖ := norm_pos_iff.2 hne
  rw [epipolarDistRight_def]; dsimp only
  rw [ite_eq_left_iff.2 (fun h ↦ False.elim (hp2 (not_not.1 h))), div_mul_cancel₀ _ hp2_pos.ne',
    lineDist_def, ite_eq_left_iff.2 (fun h ↦ False.elim (h hne)), div_mul_cancel₀ _ hne_pos.ne',
    inner_fundamentalMatrix_eq_inner_cross3]

/-! ### 4. Degenerate Epipolar Geometry (Remark 2.5) -/

private theorem mulVec3_transpose_e3_of_isUpperTriangularPosDiag
    {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsUpperTriangularPosDiag) :
    mulVec3 Kᵀ e3 = (K 2 2) • e3 := by
  apply euclideanSpace_fin3_ext
  · simp [mulVec3_apply, Fin.sum_univ_three, hK.isUpperTriangular (by decide : (0 : Fin 3) < 2)]
  · simp [mulVec3_apply, Fin.sum_univ_three, hK.isUpperTriangular (by decide : (1 : Fin 3) < 2)]
  · simp [mulVec3_apply, Fin.sum_univ_three]

/-- **Remark 2.5** (`\label{rem:special_case}`, lines 680–685):
when $P_2(F x) = 0$ with $\alpha := (F x)_3$, $t \times R K_l^{-1} x = \alpha (K_r)_{3,3} e_3$. -/
theorem cross3_trans_rot_dirLeft_eq_of_proj2_eq_zero (x : ImagePlane)
    (hp2 : proj2 (mulVec3 cam.fundamentalMatrix x) = 0) :
    cross3 cam.trans (mulVec3 cam.rot (cam.dirLeft x)) =
      (mulVec3 cam.fundamentalMatrix x 2 * cam.kr 2 2) • e3 := by
  have hmul := congrArg (mulVec3 cam.krᵀ) (eq_smul_e3_of_proj2_eq_zero hp2)
  conv_lhs at hmul =>
    rw [mulVec3_fundamentalMatrix, ← mulVec3_mul,
      IsUpperTriangularPosDiag.transpose_mul_inv_transpose cam.kr_spec, mulVec3_one, ← dirLeft_def]
  conv_rhs at hmul =>
    rw [mulVec3_smul, mulVec3_transpose_e3_of_isUpperTriangularPosDiag cam.kr_spec, smul_smul]
  exact hmul

/-- **Remark 2.5** (`\label{rem:special_case}`, lines 686–691):
if $P_2(F x) = 0$ and $(F x)_3 \neq 0$, no $w \in \mathcal{W}$ projects to $x$ on the left. -/
theorem not_mem_visibleRegion_of_proj2_eq_zero_of_apply_two_ne_zero (x : ImagePlane)
    (hp2 : proj2 (mulVec3 cam.fundamentalMatrix x) = 0)
    (h3 : mulVec3 cam.fundamentalMatrix x 2 ≠ 0)
    {w : EuclideanSpace ℝ (Fin 3)} {lamL : ℝ}
    (hl : lamL • (x : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kl w) :
    w ∉ cam.visibleRegion := by
  intro hw
  have hlamL_pos : 0 < lamL := by
    have h2 := congrFun (congrArg ofLp hl) 2
    simp only [ofLp_smul, Pi.smul_apply, ImagePlane.coe_apply_two, smul_eq_mul, mul_one,
      IsUpperTriangularPosDiag.mulVec3_apply_two cam.kl_spec] at h2
    rw [h2]; exact mul_pos (cam.kl_spec.diag_pos 2) ((cam.mem_visibleRegion_iff_coord w).1 hw).1
  have hw_eq : w = lamL • cam.dirLeft x := by
    have hl' := congrArg (mulVec3 cam.kl⁻¹) hl
    rw [mulVec3_smul, IsUpperTriangularPosDiag.inv_mulVec3_cancel cam.kl_spec,
      ← dirLeft_def] at hl'; exact hl'.symm
  have hcross : cross3 cam.trans (mulVec3 cam.rot w) =
      (lamL * mulVec3 cam.fundamentalMatrix x 2 * cam.kr 2 2) • e3 := by
    rw [hw_eq, mulVec3_smul, cross3_smul_right,
      cam.cross3_trans_rot_dirLeft_eq_of_proj2_eq_zero x hp2, smul_smul, mul_assoc]
  have hcoeff_ne : lamL * mulVec3 cam.fundamentalMatrix x 2 * cam.kr 2 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlamL_pos.ne' h3) (IsUpperTriangularPosDiag.diag_ne_zero cam.kr_spec 2)
  have ht_e3 : ⟪cam.trans, e3⟫ = 0 := by
    have h0 := inner_cross3_left cam.trans (mulVec3 cam.rot w)
    rw [hcross, inner_smul_right] at h0; exact (mul_eq_zero.1 h0).resolve_left hcoeff_ne
  have hrw_e3 : ⟪mulVec3 cam.rot w, e3⟫ = 0 := by
    have h0 := inner_cross3_right cam.trans (mulVec3 cam.rot w)
    rw [hcross, inner_smul_right] at h0; exact (mul_eq_zero.1 h0).resolve_left hcoeff_ne
  linarith [((cam.mem_visibleRegion_iff w).1 hw).2,
    show ⟪mulVec3 cam.rot w + cam.trans, e3⟫ = 0 by rw [inner_add_left, hrw_e3, ht_e3, add_zero]]

/-- **Remark 2.5** (`\label{rem:special_case}`, lines 694–696):
if $F x = 0$, then $r_x = K_l^{-1} x$ is a scalar multiple of $-R^\top t$. -/
theorem exists_smul_originRight_of_fundamentalMatrix_mulVec3_eq_zero (x : ImagePlane)
    (hfx : mulVec3 cam.fundamentalMatrix x = 0) :
    ∃ c : ℝ, cam.dirLeft x = c • cam.originRight := by
  have hp2 : proj2 (mulVec3 cam.fundamentalMatrix x) = 0 := by
    rw [hfx]; exact euclideanSpace_fin2_ext rfl rfl
  have h3 : mulVec3 cam.fundamentalMatrix x 2 = 0 := by rw [hfx]; rfl
  have hcross : cross3 cam.trans (mulVec3 cam.rot (cam.dirLeft x)) = 0 := by
    rw [cam.cross3_trans_rot_dirLeft_eq_of_proj2_eq_zero x hp2, h3, zero_mul, zero_smul]
  have hpar : cross3 cam.originRight (cam.dirLeft x) = 0 := by
    have ht : cam.trans = mulVec3 cam.rot (mulVec3 cam.rotᵀ cam.trans) :=
      (mulVec3_rot_cancel cam.rot_mem_SO3 cam.trans).symm
    rw [ht, cross3_mulVec3_of_mem_SO3 cam.rot_mem_SO3] at hcross
    have h0 := congrArg (mulVec3 cam.rotᵀ) hcross
    rw [mulVec3_rot_transpose_cancel cam.rot_mem_SO3, mulVec3_zero] at h0
    rw [originRight_def, cross3_neg_left, h0, neg_zero]
  exact (cross3_eq_zero_iff_smul cam.originRight_ne_zero).1 hpar

/-- **Remark 2.5** (`\label{rem:special_case}`, lines 694–696):
if $F x = 0$, every $w \in \mathcal{L}_x$ lies on the baseline spanned by $-R^\top t$. -/
theorem mem_lineLeft_eq_smul_originRight_of_fundamentalMatrix_mulVec3_eq_zero (x : ImagePlane)
    (hfx : mulVec3 cam.fundamentalMatrix x = 0)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ cam.lineLeft x) :
    ∃ c : ℝ, w = c • cam.originRight := by
  obtain ⟨c, hc⟩ := cam.exists_smul_originRight_of_fundamentalMatrix_mulVec3_eq_zero x hfx
  obtain ⟨lam, rfl⟩ := (cam.mem_lineLeft_iff x w).1 hw; exact ⟨lam * c, by rw [hc, smul_smul]⟩

/-! ### 5. Epipolar Half-Rays and Square Image Coincidence
(Remark 2.6, `\label{eq:half-epipolar}`–`\label{eq:half-line-intersection}`) -/

/-- Right epipolar ray $H_x$ (`\eqref{eq:half-epipolar}`, lines 746–748). -/
def epipolarRayRight (x : ImagePlane) : Set ImagePlane :=
  {y | ⟪(y : EuclideanSpace ℝ (Fin 3)), mulVec3 cam.fundamentalMatrix x⟫ = 0 ∧
    0 < ⟪cross3 cam.trans (mulVec3 cam.kr⁻¹ y),
      cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x))⟫}
@[simp] theorem mem_epipolarRayRight_iff (x y : ImagePlane) :
    y ∈ cam.epipolarRayRight x ↔
      ⟪(y : EuclideanSpace ℝ (Fin 3)), mulVec3 cam.fundamentalMatrix x⟫ = 0 ∧
        0 < ⟪cross3 cam.trans (mulVec3 cam.kr⁻¹ y),
          cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x))⟫ := Iff.rfl

/-- Every epipolar ray $H_x$ is a subset of the epipolar line $E_r(x)$. -/
theorem epipolarRayRight_subset_epipolarLineRight (x : ImagePlane) :
    cam.epipolarRayRight x ⊆ cam.epipolarLineRight x := by
  intro y hy; rw [mem_epipolarLineRight_iff, real_inner_comm]; exact hy.1

/-- Cross-product ray proportionality `\eqref{eq:epi-cross}` and half-ray sign condition
`\eqref{eq:half-epipolar-eq}` (lines 736–744) for a visible projection. -/
theorem epipolar_cross_smul_of_isProjection
    {w : EuclideanSpace ℝ (Fin 3)} {x y : ImagePlane} {lamL lamR : ℝ}
    (hproj : cam.IsProjection w x y lamL lamR) :
    lamR • cross3 cam.trans (mulVec3 cam.kr⁻¹ y) =
      lamL • cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x)) ∧
    (0 < ⟪cross3 cam.trans (mulVec3 cam.kr⁻¹ y),
        cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x))⟫ ∨
      (cross3 cam.trans (mulVec3 cam.kr⁻¹ y) = 0 ∧
        cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x)) = 0)) := by
  obtain ⟨hlamL, hlamR, hwL, hwR⟩ := (cam.isProjection_iff_lines w x y lamL lamR).1 hproj
  have h1 : lamR • mulVec3 cam.kr⁻¹ y =
      lamL • mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x) + cam.trans := by
    have hdirR : mulVec3 cam.kr⁻¹ y = mulVec3 cam.rot (cam.dirRight y) := by
      rw [dirRight_def, mulVec3_rot_cancel cam.rot_mem_SO3]
    rw [hdirR, ← mulVec3_smul, show lamR • cam.dirRight y = w - cam.originRight from
      eq_sub_of_add_eq hwR.symm, hwL, originRight_def, sub_neg_eq_add, mulVec3_add, mulVec3_smul,
      dirLeft_def, mulVec3_rot_cancel cam.rot_mem_SO3]
  have hcross : lamR • cross3 cam.trans (mulVec3 cam.kr⁻¹ y) =
      lamL • cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x)) := by
    rw [← cross3_smul_right, h1, cross3_add_right, cross3_smul_right, cross3_self, add_zero]
  refine ⟨hcross, ?_⟩
  let u := cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x))
  have hv : cross3 cam.trans (mulVec3 cam.kr⁻¹ y) = (lamL / lamR) • u := by
    have h := congrArg ((lamR⁻¹ : ℝ) • ·) hcross
    rwa [smul_smul, inv_mul_cancel₀ hlamR.ne', one_smul, smul_smul, ← div_eq_inv_mul] at h
  by_cases hu : u = 0
  · right; change cross3 cam.trans (mulVec3 cam.kr⁻¹ y) = 0 ∧ u = 0
    rw [hv, hu, smul_zero]; exact ⟨rfl, rfl⟩
  · left; rw [hv, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    exact mul_pos (div_pos hlamL hlamR) (sq_pos_of_pos (norm_pos_iff.2 hu))

/-- Right epipole $y_{\mathrm{e}} \in \mathbb{P}^2$ (`\eqref{eq:epipole}`, line 761, repaired from
$x_{\mathrm{e}}$): projection of $w = 0$ via $\lambda_r y_{\mathrm{e}} = K_r t$ ($t_3 \neq 0$). -/
def epipoleRight : ImagePlane :=
  let v := mulVec3 cam.kr cam.trans; ImagePlane.mkXY (v 0 / v 2) (v 1 / v 2)
theorem epipoleRight_def : cam.epipoleRight =
    let v := mulVec3 cam.kr cam.trans; ImagePlane.mkXY (v 0 / v 2) (v 1 / v 2) := by rfl

/-- $(K_r t)_3 \neq 0$ holds if and only if $t_3 \neq 0$. -/
theorem kr_mulVec3_trans_apply_two_ne_zero_iff :
    mulVec3 cam.kr cam.trans 2 ≠ 0 ↔ cam.trans 2 ≠ 0 := by
  rw [IsUpperTriangularPosDiag.mulVec3_apply_two cam.kr_spec]
  exact mul_ne_zero_iff_left (IsUpperTriangularPosDiag.diag_ne_zero cam.kr_spec 2)

/-- Projective scaling relation $\lambda_r y_{\mathrm{e}} = K_r t$ when $t_3 \neq 0$. -/
theorem epipoleRight_spec (ht2 : cam.trans 2 ≠ 0) :
    (mulVec3 cam.kr cam.trans 2) • (cam.epipoleRight : EuclideanSpace ℝ (Fin 3)) =
      mulVec3 cam.kr cam.trans := by
  have hv2 := (cam.kr_mulVec3_trans_apply_two_ne_zero_iff).2 ht2
  apply euclideanSpace_fin3_ext
  · simp only [ofLp_smul, Pi.smul_apply, epipoleRight_def, ImagePlane.mkXY_apply_zero, smul_eq_mul]
    exact mul_div_cancel₀ _ hv2
  · simp only [ofLp_smul, Pi.smul_apply, epipoleRight_def, ImagePlane.mkXY_apply_one, smul_eq_mul]
    exact mul_div_cancel₀ _ hv2
  · simp [epipoleRight_def]

private theorem inv_kr_epipoleRight (ht2 : cam.trans 2 ≠ 0) :
    mulVec3 cam.kr⁻¹ cam.epipoleRight = (mulVec3 cam.kr cam.trans 2)⁻¹ • cam.trans := by
  have hv2 := (cam.kr_mulVec3_trans_apply_two_ne_zero_iff).2 ht2
  have h1 := congrArg (fun v ↦ (mulVec3 cam.kr cam.trans 2)⁻¹ • mulVec3 cam.kr⁻¹ v)
    (cam.epipoleRight_spec ht2)
  rwa [mulVec3_smul, smul_smul, inv_mul_cancel₀ hv2, one_smul,
    IsUpperTriangularPosDiag.inv_mulVec3_cancel cam.kr_spec] at h1

/-- When $t_3 \neq 0$, $t \times K_r^{-1} y_{\mathrm{e}} = 0$. -/
theorem cross3_trans_inv_kr_epipoleRight (ht2 : cam.trans 2 ≠ 0) :
    cross3 cam.trans (mulVec3 cam.kr⁻¹ cam.epipoleRight) = 0 := by
  rw [inv_kr_epipoleRight cam ht2, cross3_smul_right, cross3_self, smul_zero]

/-- When $t_3 \neq 0$, $y_{\mathrm{e}} \in E_r(x)$ for every $x \in \mathbb{P}^2$. -/
theorem epipoleRight_mem_epipolarLineRight (ht2 : cam.trans 2 ≠ 0) (x : ImagePlane) :
    cam.epipoleRight ∈ cam.epipolarLineRight x := by
  rw [mem_epipolarLineRight_iff, inner_fundamentalMatrix_eq, inv_kr_epipoleRight cam ht2,
    inner_smul_right, cross3_inner_left, mul_zero]

/-- Right-epipole predicate (`\eqref{eq:epipole}`, line 761, repaired from $x_{\mathrm{e}}$):
$\exists \lambda_r \in \mathbb{R},\; \lambda_r y_{\mathrm{e}} = K_r t$. -/
def IsEpipoleRight (ye : ImagePlane) : Prop :=
  ∃ lamR : ℝ, lamR • (ye : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kr cam.trans
@[simp] theorem isEpipoleRight_iff (ye : ImagePlane) :
    cam.IsEpipoleRight ye ↔
      ∃ lamR : ℝ, lamR • (ye : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kr cam.trans := Iff.rfl

/-- Characterization of `IsEpipoleRight` as collinearity of $K_r^{-1} y_{\mathrm{e}}$ with $t$. -/
theorem isEpipoleRight_iff_exists_inv_kr_eq_smul_trans (ye : ImagePlane) :
    cam.IsEpipoleRight ye ↔ ∃ c : ℝ, mulVec3 cam.kr⁻¹ ye = c • cam.trans := by
  constructor
  · rintro ⟨lamR, hlam⟩
    have hlam_ne : lamR ≠ 0 := fun h0 ↦ cam.trans_ne_zero (by
      have h1 := congrArg (mulVec3 cam.kr⁻¹) (by simpa [h0] using hlam)
      rwa [mulVec3_zero, IsUpperTriangularPosDiag.inv_mulVec3_cancel cam.kr_spec, eq_comm] at h1)
    have h1 := congrArg (fun v ↦ lamR⁻¹ • mulVec3 cam.kr⁻¹ v) hlam
    rw [mulVec3_smul, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul,
      IsUpperTriangularPosDiag.inv_mulVec3_cancel cam.kr_spec] at h1; exact ⟨lamR⁻¹, h1⟩
  · rintro ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 ↦ ye.coe_ne_zero (by
      have h1 := congrArg (mulVec3 cam.kr) (by simpa [h0] using hc)
      rwa [IsUpperTriangularPosDiag.mulVec3_inv_cancel cam.kr_spec, mulVec3_zero] at h1)
    have h1 := congrArg (fun v ↦ c⁻¹ • mulVec3 cam.kr v) hc
    rw [IsUpperTriangularPosDiag.mulVec3_inv_cancel cam.kr_spec, mulVec3_smul, smul_smul,
      inv_mul_cancel₀ hc_ne, one_smul] at h1; exact ⟨c⁻¹, h1⟩

/-- When $t_3 \neq 0$, `epipoleRight` is the unique point satisfying `IsEpipoleRight`. -/
theorem isEpipoleRight_iff_eq_epipoleRight (ht2 : cam.trans 2 ≠ 0) (ye : ImagePlane) :
    cam.IsEpipoleRight ye ↔ ye = cam.epipoleRight := by
  constructor
  · rintro ⟨lamR, hlam⟩
    have hv2 := (cam.kr_mulVec3_trans_apply_two_ne_zero_iff).2 ht2
    have h2 := congrFun (congrArg ofLp hlam) 2
    simp only [ofLp_smul, Pi.smul_apply, ImagePlane.coe_apply_two, smul_eq_mul, mul_one] at h2
    rw [h2] at hlam; exact ImagePlane.ext (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hv2
      (hlam.trans (cam.epipoleRight_spec ht2).symm))
  · rintro rfl; exact ⟨mulVec3 cam.kr cam.trans 2, cam.epipoleRight_spec ht2⟩

/-- **Remark 2.6** (`\label{eq:half-line-intersection}`, lines 763–770):
assume no right epipole lies in $I_a = [-a, a]^2 \times \{1\}$ (vacuous when $t_3 = 0$), and
$w \in \mathcal{W}$ projects onto $x \in \mathbb{P}^2$ and $y_0 \in I_a$. Then
$H_x \cap I_a = \{y \in I_a \mid \langle y, F x \rangle = 0\}$. -/
theorem epipolarRayRight_inter_squareImage_eq (a : ℝ)
    (hepi : ∀ ye : ImagePlane, cam.IsEpipoleRight ye → ye ∉ squareImage a)
    {w : EuclideanSpace ℝ (Fin 3)} {x y₀ : ImagePlane} {lamL lamR : ℝ}
    (hy₀ : y₀ ∈ squareImage a) (hproj : cam.IsProjection w x y₀ lamL lamR) :
    cam.epipolarRayRight x ∩ squareImage a = cam.epipolarLineRight x ∩ squareImage a := by
  ext y
  refine ⟨fun ⟨hyH, hyI⟩ ↦ ⟨cam.epipolarRayRight_subset_epipolarLineRight x hyH, hyI⟩, ?_⟩
  rintro ⟨hyE, hyI⟩
  refine ⟨(mem_epipolarRayRight_iff cam x y).2 ⟨by rw [real_inner_comm]; exact hyE, ?_⟩, hyI⟩
  let u₀ := cross3 cam.trans (mulVec3 cam.rot (mulVec3 cam.kl⁻¹ x))
  let g : ImagePlane → ℝ := fun z ↦ ⟪cross3 cam.trans (mulVec3 cam.kr⁻¹ z), u₀⟫
  change 0 < g y
  obtain ⟨hlamL, hlamR, _, _⟩ := (cam.isProjection_iff w x y₀ lamL lamR).1 hproj
  obtain ⟨hcross₀, _⟩ := cam.epipolar_cross_smul_of_isProjection hproj
  have hu₀_ne : u₀ ≠ 0 := fun hu₀ ↦ hepi y₀
    ((cam.isEpipoleRight_iff_exists_inv_kr_eq_smul_trans y₀).2
      ((cross3_eq_zero_iff_smul cam.trans_ne_zero).1 ((smul_eq_zero.1
        (by rw [hcross₀]; change lamL • u₀ = 0; rw [hu₀, smul_zero])).resolve_left hlamR.ne'))) hy₀
  have hgy₀_pos : 0 < g y₀ := by
    have hv : cross3 cam.trans (mulVec3 cam.kr⁻¹ y₀) = (lamL / lamR) • u₀ := by
      have h := congrArg ((lamR⁻¹ : ℝ) • ·) hcross₀
      rwa [smul_smul, inv_mul_cancel₀ hlamR.ne', one_smul, smul_smul, ← div_eq_inv_mul] at h
    dsimp only [g]; rw [hv, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    exact mul_pos (div_pos hlamL hlamR) (sq_pos_of_pos (norm_pos_iff.2 hu₀_ne))
  have hzero_epi : ∀ z : ImagePlane,
      ⟪mulVec3 cam.fundamentalMatrix x, z⟫ = 0 → g z = 0 → cam.IsEpipoleRight z := by
    intro z hzE hgz
    have htu₀ : ⟪cam.trans, u₀⟫ = 0 := inner_cross3_left _ _
    have hzu₀ : ⟪mulVec3 cam.kr⁻¹ z, u₀⟫ = 0 := by
      rw [real_inner_comm, ← inner_fundamentalMatrix_eq]; exact hzE
    have hztu₀ : ⟪mulVec3 cam.kr⁻¹ z, cross3 cam.trans u₀⟫ = 0 := by
      have hswap : g z = -⟪mulVec3 cam.kr⁻¹ z, cross3 cam.trans u₀⟫ := by
        dsimp only [g]; rw [inner_cross3_swap, cross3_anticomm _ u₀, inner_neg_right,
          ← inner_cross3_swap, real_inner_comm]
      linarith
    have hz_double : ⟪mulVec3 cam.kr⁻¹ z, cross3 cam.trans (cross3 cam.trans u₀)⟫ = 0 := by
      rw [cross3_cross3, htu₀, zero_smul, zero_sub, inner_neg_right, inner_smul_right,
        hzu₀, mul_zero, neg_zero]
    have hexp := triple_basis_expansion cam.trans u₀ (mulVec3 cam.kr⁻¹ z)
    rw [hz_double, zero_smul, sub_zero, hztu₀, zero_smul, add_zero] at hexp
    have hnorm_tu₀ : ‖cross3 cam.trans u₀‖ ^ 2 ≠ 0 := by
      rw [norm_sq_cross3, htu₀]; norm_num; exact ⟨cam.trans_ne_zero, hu₀_ne⟩
    exact (cam.isEpipoleRight_iff_exists_inv_kr_eq_smul_trans z).2
      ⟨⟪mulVec3 cam.kr⁻¹ z, cross3 u₀ (cross3 cam.trans u₀)⟫ / ‖cross3 cam.trans u₀‖ ^ 2,
        smul_right_injective (EuclideanSpace ℝ (Fin 3)) hnorm_tu₀
          (by dsimp only; rw [← hexp, smul_smul, mul_div_cancel₀ _ hnorm_tu₀])⟩
  by_contra hle; push Not at hle
  have hgy_neg : g y < 0 := lt_of_le_of_ne hle (fun h0 ↦ hepi y (hzero_epi y hyE h0) hyI)
  have hden_pos : 0 < g y₀ - g y := sub_pos.2 (hgy_neg.trans hgy₀_pos)
  let θ : ℝ := g y₀ / (g y₀ - g y)
  have hθ_pos : 0 < θ := div_pos hgy₀_pos hden_pos
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 ((div_lt_one hden_pos).2 (by linarith))
  let yθ : ImagePlane := ImagePlane.mkXY
    ((1 - θ) * (y₀ : EuclideanSpace ℝ (Fin 3)) 0 + θ * (y : EuclideanSpace ℝ (Fin 3)) 0)
    ((1 - θ) * (y₀ : EuclideanSpace ℝ (Fin 3)) 1 + θ * (y : EuclideanSpace ℝ (Fin 3)) 1)
  have hyθ_vec : (yθ : EuclideanSpace ℝ (Fin 3)) =
      (1 - θ) • (y₀ : EuclideanSpace ℝ (Fin 3)) + θ • (y : EuclideanSpace ℝ (Fin 3)) := by
    apply euclideanSpace_fin3_ext <;> simp [yθ]
  have hyθ_mem : yθ ∈ squareImage a := by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := (mem_squareImage_iff a y₀).1 hy₀
    obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := (mem_squareImage_iff a y).1 hyI
    simp only [mem_squareImage_iff, yθ, ImagePlane.mkXY_apply_zero, ImagePlane.mkXY_apply_one,
      Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have hyθ_epi : ⟪mulVec3 cam.fundamentalMatrix x, yθ⟫ = 0 := by
    rw [hyθ_vec, inner_add_right, inner_smul_right, inner_smul_right,
      cam.inner_fundamentalMatrix_eq_zero_of_isProjectiveRel hproj.toIsProjectiveRel, hyE]
    ring
  have hyθ_g : g yθ = 0 := by
    dsimp only [g]; rw [hyθ_vec, mulVec3_add, mulVec3_smul, mulVec3_smul, cross3_add_right,
      cross3_smul_right, cross3_smul_right, inner_add_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial]
    change (1 - θ) * g y₀ + θ * g y = 0; dsimp [θ]; field_simp [hden_pos.ne']; ring
  exact hepi yθ (hzero_epi yθ hyθ_epi hyθ_g) hyθ_mem

/-- **Remark 2.6** (`\label{eq:half-line-intersection}`, lines 763–770) when $t_3 \neq 0$ and
`cam.epipoleRight ∉ squareImage a`. -/
theorem epipolarRayRight_inter_squareImage_eq_of_trans_two_ne_zero (a : ℝ)
    (ht2 : cam.trans 2 ≠ 0) (hepi : cam.epipoleRight ∉ squareImage a)
    {w : EuclideanSpace ℝ (Fin 3)} {x y₀ : ImagePlane} {lamL lamR : ℝ}
    (hy₀ : y₀ ∈ squareImage a) (hproj : cam.IsProjection w x y₀ lamL lamR) :
    cam.epipolarRayRight x ∩ squareImage a = cam.epipolarLineRight x ∩ squareImage a := by
  refine cam.epipolarRayRight_inter_squareImage_eq a (fun ye hye ↦ ?_) hy₀ hproj
  rwa [(cam.isEpipoleRight_iff_eq_epipoleRight ht2 ye).1 hye]

end

end StereoCameraPair

end Papers.arxiv_2601_12423
