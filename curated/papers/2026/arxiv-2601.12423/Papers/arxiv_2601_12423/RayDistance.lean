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

public import Papers.arxiv_2601_12423.CameraModel

/-!
# Back-Projected 3D Rays, 3D Ray Distance, and Triangulation

Section 2.1 and 3D midpoint triangulation (Section 4.2) of *HOT-POT: Optimal Transport for Sparse
Stereo Matching* (`arXiv:2601.12423v2`) in `Papers.arxiv_2601_12423`:
- 3D cross product bridge lemmas (`cross3 := EuclideanSpace.cross3`), back-projected lines,
  `\eqref{eq:lines}`, unclipped `lineDist`, swapped-normal closest points, and attainment.
- Visibility-clipped `rayDist`, Proposition 2.2 (`rayDist_pseudo_definite`, visible recovery),
  `depthRegRayDist` (Remark 2.3), rotation invariance (Remark 2.4), and `triangulateMidpoint`.

## Source discrepancies
- `\eqref{eq:closest_points}` (lines 514–520): `v2` fixes the denominators to
  $\langle r_x, n_y \rangle$ and $\langle r_y, n_x \rangle$, but retains unswapped numerators
  ($n_x$ in $b_x$, $n_y$ in $b_y$) and inverted signs ($+$ in $b_x$, $-$ in $b_y$); swapping
  numerators and flipping signs yields the valid closest-point formulas.
- Remark 2.4 (lines 602–611): `lineDist` and $b_x, b_y$ are invariant under $R^\top t =
  (R')^\top t'$; `rayDist` invariance also requires $b_x, b_y \in \mathcal{W}$ preservation.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12423

open Matrix WithLp
open scoped RealInnerProductSpace

/-! ### 1. 3D Cross Product Bridge Lemmas on `EuclideanSpace ℝ (Fin 3)` -/

section
variable (u v : EuclideanSpace ℝ (Fin 3))

/-- Coordinate-vector unfolding of `cross3` (`EuclideanSpace.cross3`). -/
theorem cross3_def : cross3 u v =
    vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) := by
  apply euclideanSpace_fin3_ext
  exacts [EuclideanSpace.cross3_apply_zero u v, EuclideanSpace.cross3_apply_one u v,
    EuclideanSpace.cross3_apply_two u v]
theorem cross3_apply_zero : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 :=
  EuclideanSpace.cross3_apply_zero u v
theorem cross3_apply_one : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 :=
  EuclideanSpace.cross3_apply_one u v
theorem cross3_apply_two : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 :=
  EuclideanSpace.cross3_apply_two u v
theorem cross3_self : cross3 u u = 0 := EuclideanSpace.cross3_self u
theorem cross3_zero_left : cross3 0 u = 0 := by simp
theorem cross3_zero_right : cross3 u 0 = 0 := map_zero (cross3 u)
theorem cross3_anticomm : cross3 u v = -cross3 v u := EuclideanSpace.cross3_anticomm u v
theorem cross3_neg_left : cross3 (-u) v = -cross3 u v := by rw [map_neg, LinearMap.neg_apply]
theorem cross3_neg_right : cross3 u (-v) = -cross3 u v := map_neg (cross3 u) v
theorem inner_cross3_left : ⟪u, cross3 u v⟫ = 0 := EuclideanSpace.inner_left_cross3 u v
theorem inner_cross3_right : ⟪v, cross3 u v⟫ = 0 := EuclideanSpace.inner_right_cross3 u v
theorem cross3_inner_left : ⟪cross3 u v, u⟫ = 0 := EuclideanSpace.inner_cross3_left u v
theorem cross3_inner_right : ⟪cross3 u v, v⟫ = 0 := EuclideanSpace.inner_cross3_right u v
theorem norm_sq_cross3 : ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 :=
  EuclideanSpace.norm_cross3_sq u v
end

theorem cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by rw [map_smul, LinearMap.smul_apply]
theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := map_smul (cross3 u) c v
theorem cross3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by rw [map_add, LinearMap.add_apply]
theorem cross3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := map_add (cross3 u) v₁ v₂
theorem cross3_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ - u₂) v = cross3 u₁ v - cross3 u₂ v := by rw [map_sub, LinearMap.sub_apply]
theorem cross3_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ - v₂) = cross3 u v₁ - cross3 u v₂ := map_sub (cross3 u) v₁ v₂
theorem inner_cross3_swap (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, w⟫ = ⟪u, cross3 v w⟫ :=
  (EuclideanSpace.inner_cross3_eq_inner_cross3_left u v w).symm
theorem cross3_cross3 (a b c : EuclideanSpace ℝ (Fin 3)) :
    cross3 a (cross3 b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c :=
  EuclideanSpace.cross3_cross3_right a b c
theorem inner_cross3_cross3 (a b c d : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 a b, cross3 c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ :=
  EuclideanSpace.inner_cross3_cross3 a b c d

/-- For $u \neq 0$, $u \times v = 0$ if and only if $v$ is a scalar multiple of $u$. -/
theorem cross3_eq_zero_iff_smul {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    cross3 u v = 0 ↔ ∃ c : ℝ, v = c • u := by
  refine ⟨fun h ↦ ⟨⟪u, v⟫ / ‖u‖ ^ 2, ?_⟩, by rintro ⟨c, rfl⟩; simp⟩
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  have h0 : ‖u‖ ^ 2 • v = ⟪u, v⟫ • u := (sub_eq_zero.1 (by
    rw [← real_inner_self_eq_norm_sq, ← cross3_cross3, h, cross3_zero_right])).symm
  calc v = (‖u‖ ^ 2)⁻¹ • (‖u‖ ^ 2 • v) := by rw [smul_smul, inv_mul_cancel₀ hu2, one_smul]
    _ = (⟪u, v⟫ / ‖u‖ ^ 2) • u := by rw [h0, smul_smul, div_eq_inv_mul]

/-- Orthogonal expansion of $s \in \mathbb{R}^3$ in the frame $(r_x, r_y, r_x \times r_y)$. -/
theorem triple_basis_expansion (rx ry s : EuclideanSpace ℝ (Fin 3)) :
    ⟪s, cross3 ry (cross3 rx ry)⟫ • rx - ⟪s, cross3 rx (cross3 rx ry)⟫ • ry +
      ⟪s, cross3 rx ry⟫ • cross3 rx ry = ‖cross3 rx ry‖ ^ 2 • s := by
  apply euclideanSpace_fin3_ext <;>
    simp [inner_fin3_eq, norm_sq_fin3_eq, cross3_apply_zero, cross3_apply_one,
      cross3_apply_two] <;> ring

/-- Special orthogonal matrices $R \in \mathrm{SO}(3)$ commute with the 3D cross product. -/
theorem cross3_mulVec3_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (mulVec3 R u) (mulVec3 R v) = mulVec3 R (cross3 u v) := by
  simp only [mulVec3_eq_toEuclideanLin]
  exact EuclideanSpace.cross3_toEuclideanLin_of_mem_specialOrthogonalGroup hR u v

/-- Quadratic soft-threshold depth penalty outside $[\gamma_1, \gamma_2]$
(`\eqref{eq:corrected_distance_line_z}`). -/
def depthPenalty (γ₁ γ₂ b : ℝ) : ℝ :=
  if b < γ₁ then (b - γ₁) ^ 2 else if b ≤ γ₂ then 0 else (b - γ₂) ^ 2
theorem depthPenalty_def (γ₁ γ₂ b : ℝ) : depthPenalty γ₁ γ₂ b =
    if b < γ₁ then (b - γ₁) ^ 2 else if b ≤ γ₂ then 0 else (b - γ₂) ^ 2 := by rfl
theorem depthPenalty_nonneg (γ₁ γ₂ b : ℝ) : 0 ≤ depthPenalty γ₁ γ₂ b := by
  rw [depthPenalty_def]; split_ifs <;> positivity
theorem depthPenalty_eq_zero_iff (γ₁ γ₂ b : ℝ) :
    depthPenalty γ₁ γ₂ b = 0 ↔ b ∈ Set.Icc γ₁ γ₂ := by
  rw [depthPenalty_def, Set.mem_Icc]; split_ifs with hlt hle
  · exact ⟨fun h ↦ by linarith [sub_eq_zero.1 (sq_eq_zero_iff.1 h)], fun ⟨h1, _⟩ ↦ by linarith⟩
  · exact ⟨fun _ ↦ ⟨not_lt.1 hlt, hle⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by linarith [sub_eq_zero.1 (sq_eq_zero_iff.1 h)], fun ⟨_, h2⟩ ↦ by linarith⟩

/-! ### 2. Back-Projected Rays and 3D Lines (`\eqref{eq:lines}`, `\eqref{eq:line_3d}`) -/

namespace StereoCameraPair

section
variable (cam : StereoCameraPair)

/-- Back-projected left ray direction $r_x = \tilde{x} := K_l^{-1} x$ (`\eqref{eq:lines}`). -/
def dirLeft (x : ImagePlane) : EuclideanSpace ℝ (Fin 3) := mulVec3 cam.kl⁻¹ x
theorem dirLeft_def (x : ImagePlane) : cam.dirLeft x = mulVec3 cam.kl⁻¹ x := by rfl

/-- Back-projected right ray direction $r_y = R^\top K_r^{-1} y$ (`\eqref{eq:lines}`). -/
def dirRight (y : ImagePlane) : EuclideanSpace ℝ (Fin 3) :=
  mulVec3 cam.rotᵀ (mulVec3 cam.kr⁻¹ y)
theorem dirRight_def (y : ImagePlane) :
    cam.dirRight y = mulVec3 cam.rotᵀ (mulVec3 cam.kr⁻¹ y) := by rfl

/-- Right camera optical center $s_y := -R^\top t$ (`\eqref{eq:line_3d}`). -/
def originRight : EuclideanSpace ℝ (Fin 3) := -mulVec3 cam.rotᵀ cam.trans
theorem originRight_def : cam.originRight = -mulVec3 cam.rotᵀ cam.trans := by rfl

theorem dirLeft_ne_zero (x : ImagePlane) : cam.dirLeft x ≠ 0 := by
  rw [dirLeft_def]; exact IsUpperTriangularPosDiag.inv_mulVec3_ne_zero_of_imagePlane cam.kl_spec x
theorem dirRight_ne_zero (y : ImagePlane) : cam.dirRight y ≠ 0 := by
  intro h; have h1 := congrArg (mulVec3 cam.rot) h
  rw [dirRight_def, mulVec3_rot_cancel cam.rot_mem_SO3, mulVec3_zero] at h1
  exact IsUpperTriangularPosDiag.inv_mulVec3_ne_zero_of_imagePlane cam.kr_spec y h1
theorem originRight_ne_zero : cam.originRight ≠ 0 := by
  intro h; rw [originRight_def, neg_eq_zero] at h
  have h1 := congrArg (mulVec3 cam.rot) h
  rw [mulVec3_rot_cancel cam.rot_mem_SO3, mulVec3_zero] at h1; exact cam.trans_ne_zero h1

/-- 3D line $\mathcal{L}_x = \{\lambda_x r_x \mid \lambda_x \in \mathbb{R}\}$
(`\eqref{eq:line_3d}`). -/
def lineLeft (x : ImagePlane) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | ∃ lam : ℝ, w = lam • cam.dirLeft x}
@[simp] theorem mem_lineLeft_iff (x : ImagePlane) (w : EuclideanSpace ℝ (Fin 3)) :
    w ∈ cam.lineLeft x ↔ ∃ lam : ℝ, w = lam • cam.dirLeft x := Iff.rfl

/-- 3D line $\mathcal{L}_y = \{\lambda_y r_y - R^\top t \mid \lambda_y \in \mathbb{R}\}$
(`\eqref{eq:line_3d}`). -/
def lineRight (y : ImagePlane) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | ∃ lam : ℝ, w = lam • cam.dirRight y + cam.originRight}
@[simp] theorem mem_lineRight_iff (y : ImagePlane) (w : EuclideanSpace ℝ (Fin 3)) :
    w ∈ cam.lineRight y ↔ ∃ lam : ℝ, w = lam • cam.dirRight y + cam.originRight := Iff.rfl

/-- Parallelism characterization: $r_x \times r_y = 0 \iff \exists c \neq 0, r_y = c r_x$. -/
theorem cross3_dirLeft_dirRight_eq_zero_iff (x y : ImagePlane) :
    cross3 (cam.dirLeft x) (cam.dirRight y) = 0 ↔
      ∃ c : ℝ, c ≠ 0 ∧ cam.dirRight y = c • cam.dirLeft x := by
  rw [cross3_eq_zero_iff_smul (cam.dirLeft_ne_zero x)]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun h0 ↦ cam.dirRight_ne_zero y (by rw [hc, h0, zero_smul]), hc⟩,
    fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩

/-- Equivalence `\eqref{eq:lines}` between `\eqref{eq:model}` and back-projected 3D lines. -/
theorem isProjectiveRel_iff_lines (w : EuclideanSpace ℝ (Fin 3))
    (x y : ImagePlane) (lamL lamR : ℝ) :
    cam.IsProjectiveRel w x y lamL lamR ↔
      w = lamL • cam.dirLeft x ∧ w = lamR • cam.dirRight y + cam.originRight := by
  rw [cam.isProjectiveRel_iff, dirLeft_def, dirRight_def, originRight_def]
  constructor
  · rintro ⟨hl, hr⟩
    have hl' := congrArg (mulVec3 cam.kl⁻¹) hl
    rw [mulVec3_smul, IsUpperTriangularPosDiag.inv_mulVec3_cancel cam.kl_spec] at hl'
    have hr' := congrArg (fun v ↦ mulVec3 cam.rotᵀ (mulVec3 cam.kr⁻¹ v)) hr
    rw [mulVec3_smul, mulVec3_smul, IsUpperTriangularPosDiag.inv_mulVec3_cancel cam.kr_spec,
      mulVec3_add, mulVec3_rot_transpose_cancel cam.rot_mem_SO3] at hr'
    exact ⟨hl'.symm, eq_add_neg_of_add_eq hr'.symm⟩
  · rintro ⟨hl, hr⟩
    have hl' := congrArg (mulVec3 cam.kl) hl
    rw [mulVec3_smul, IsUpperTriangularPosDiag.mulVec3_inv_cancel cam.kl_spec] at hl'
    have h1 := congrArg (mulVec3 cam.rot) (show w + mulVec3 cam.rotᵀ cam.trans =
        lamR • mulVec3 cam.rotᵀ (mulVec3 cam.kr⁻¹ y) by
      rw [← sub_neg_eq_add]; exact sub_eq_iff_eq_add.2 hr)
    rw [mulVec3_add, mulVec3_smul, mulVec3_rot_cancel cam.rot_mem_SO3,
      mulVec3_rot_cancel cam.rot_mem_SO3] at h1
    have hkr := congrArg (mulVec3 cam.kr) h1
    rw [mulVec3_smul, IsUpperTriangularPosDiag.mulVec3_inv_cancel cam.kr_spec] at hkr
    exact ⟨hl'.symm, hkr.symm⟩

/-- Equivalence between `IsProjection` and `\eqref{eq:lines}` with $\lambda_l, \lambda_r > 0$. -/
theorem isProjection_iff_lines (w : EuclideanSpace ℝ (Fin 3))
    (x y : ImagePlane) (lamL lamR : ℝ) :
    cam.IsProjection w x y lamL lamR ↔ 0 < lamL ∧ 0 < lamR ∧
      w = lamL • cam.dirLeft x ∧ w = lamR • cam.dirRight y + cam.originRight := by
  rw [cam.isProjection_iff, ← cam.isProjectiveRel_iff, cam.isProjectiveRel_iff_lines]

/-! ### 3. Unclipped 3D Line Distance and Corrected Closest Points (`\eqref{eq:closest_points}`) -/

/-- Unclipped minimal distance $d(\mathcal{L}_x, \mathcal{L}_y)$ (lines 491–505). -/
def lineDist (x y : ImagePlane) : ℝ :=
  if cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0 then
    |⟪cross3 (cam.dirLeft x) (cam.dirRight y), mulVec3 cam.rotᵀ cam.trans⟫| /
      ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖
  else ‖cross3 (cam.dirLeft x) (mulVec3 cam.rotᵀ cam.trans)‖ / ‖cam.dirLeft x‖
theorem lineDist_def (x y : ImagePlane) : cam.lineDist x y =
    if cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0 then
      |⟪cross3 (cam.dirLeft x) (cam.dirRight y), mulVec3 cam.rotᵀ cam.trans⟫| /
        ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖
    else ‖cross3 (cam.dirLeft x) (mulVec3 cam.rotᵀ cam.trans)‖ / ‖cam.dirLeft x‖ := by rfl
theorem lineDist_nonneg (x y : ImagePlane) : 0 ≤ cam.lineDist x y := by
  rw [lineDist_def]; split_ifs <;> positivity

/-- Closest point $b_x \in \mathcal{L}_x$ (`\eqref{eq:closest_points}`, lines 514–520, with
corrected numerator $n_y$ and flipped sign). -/
def closestPointLeft (x y : ImagePlane) : EuclideanSpace ℝ (Fin 3) :=
  let n := cross3 (cam.dirLeft x) (cam.dirRight y)
  (⟪cam.originRight, cross3 (cam.dirRight y) n⟫ /
    ⟪cam.dirLeft x, cross3 (cam.dirRight y) n⟫) • cam.dirLeft x
theorem closestPointLeft_def (x y : ImagePlane) : cam.closestPointLeft x y =
    let n := cross3 (cam.dirLeft x) (cam.dirRight y)
    (⟪cam.originRight, cross3 (cam.dirRight y) n⟫ /
      ⟪cam.dirLeft x, cross3 (cam.dirRight y) n⟫) • cam.dirLeft x := by rfl

/-- Closest point $b_y \in \mathcal{L}_y$ (`\eqref{eq:closest_points}`, lines 514–520, with
corrected numerator $n_x$ and flipped sign). -/
def closestPointRight (x y : ImagePlane) : EuclideanSpace ℝ (Fin 3) :=
  let n := cross3 (cam.dirLeft x) (cam.dirRight y)
  cam.originRight - (⟪cam.originRight, cross3 (cam.dirLeft x) n⟫ /
    ⟪cam.dirRight y, cross3 (cam.dirLeft x) n⟫) • cam.dirRight y
theorem closestPointRight_def (x y : ImagePlane) : cam.closestPointRight x y =
    let n := cross3 (cam.dirLeft x) (cam.dirRight y)
    cam.originRight - (⟪cam.originRight, cross3 (cam.dirLeft x) n⟫ /
      ⟪cam.dirRight y, cross3 (cam.dirLeft x) n⟫) • cam.dirRight y := by rfl

theorem closestPointLeft_eq_swapped_normals (x y : ImagePlane) :
    cam.closestPointLeft x y = (0 : EuclideanSpace ℝ (Fin 3)) -
      (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
          cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
        ⟪cam.dirLeft x, cross3 (cam.dirRight y) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
        cam.dirLeft x := by
  rw [closestPointLeft_def, zero_sub, zero_sub, inner_neg_left, neg_div, neg_smul, neg_neg]
theorem closestPointRight_eq_swapped_normals (x y : ImagePlane) :
    cam.closestPointRight x y = cam.originRight +
      (⟪(0 : EuclideanSpace ℝ (Fin 3)) - cam.originRight,
          cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫ /
        ⟪cam.dirRight y, cross3 (cam.dirLeft x) (cross3 (cam.dirLeft x) (cam.dirRight y))⟫) •
        cam.dirRight y := by
  rw [closestPointRight_def, zero_sub, inner_neg_left, neg_div, neg_smul, sub_eq_add_neg]

theorem closestPointLeft_mem_lineLeft (x y : ImagePlane) :
    cam.closestPointLeft x y ∈ cam.lineLeft x := by
  rw [mem_lineLeft_iff, closestPointLeft_def]; exact ⟨_, rfl⟩
theorem closestPointRight_mem_lineRight (x y : ImagePlane) :
    cam.closestPointRight x y ∈ cam.lineRight y := by
  rw [mem_lineRight_iff, closestPointRight_def]
  exact ⟨_, by rw [neg_smul, sub_eq_add_neg, add_comm]⟩

private theorem inner_dirLeft_ny (rx ry : EuclideanSpace ℝ (Fin 3)) :
    ⟪rx, cross3 ry (cross3 rx ry)⟫ = ‖cross3 rx ry‖ ^ 2 := by
  rw [← inner_cross3_swap, real_inner_self_eq_norm_sq]
private theorem inner_dirRight_nx (rx ry : EuclideanSpace ℝ (Fin 3)) :
    ⟪ry, cross3 rx (cross3 rx ry)⟫ = -‖cross3 rx ry‖ ^ 2 := by
  rw [← inner_cross3_swap, cross3_anticomm ry rx, inner_neg_left, real_inner_self_eq_norm_sq]

/-- Exact orthogonal separation vector $b_x - b_y$ when $r_x \times r_y \neq 0$. -/
theorem closestPointLeft_sub_closestPointRight (x y : ImagePlane)
    (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0) :
    cam.closestPointLeft x y - cam.closestPointRight x y =
      (⟪cross3 (cam.dirLeft x) (cam.dirRight y), mulVec3 cam.rotᵀ cam.trans⟫ /
        ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖ ^ 2) •
        cross3 (cam.dirLeft x) (cam.dirRight y) := by
  let rx := cam.dirLeft x; let ry := cam.dirRight y; let sy := cam.originRight
  let n := cross3 rx ry
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
  have hsy_neg : -⟪sy, n⟫ = ⟪n, mulVec3 cam.rotᵀ cam.trans⟫ := by
    dsimp only [sy]; rw [originRight_def, inner_neg_left, neg_neg, real_inner_comm]
  rw [closestPointLeft_def, closestPointRight_def]
  change (⟪sy, cross3 ry n⟫ / ⟪rx, cross3 ry n⟫) • rx -
      (sy - (⟪sy, cross3 rx n⟫ / ⟪ry, cross3 rx n⟫) • ry) =
    (⟪n, mulVec3 cam.rotᵀ cam.trans⟫ / ‖n‖ ^ 2) • n
  rw [inner_dirLeft_ny rx ry, inner_dirRight_nx rx ry, ← hsy_neg, div_neg, neg_smul, sub_neg_eq_add]
  have hc (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖n‖ ^ 2 • ((a / ‖n‖ ^ 2) • v) = a • v := by
    rw [smul_smul, mul_div_cancel₀ _ hn2]
  apply smul_right_injective (EuclideanSpace ℝ (Fin 3)) hn2; dsimp only
  rw [smul_sub, smul_add, hc, hc, hc, ← triple_basis_expansion rx ry sy]; module

/-- When $r_x \times r_y \neq 0$, `dist (closestPointLeft x y) (closestPointRight x y)` equals
`lineDist x y`. -/
theorem dist_closestPointLeft_closestPointRight (x y : ImagePlane)
    (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0) :
    dist (cam.closestPointLeft x y) (cam.closestPointRight x y) = cam.lineDist x y := by
  have hpos : 0 < ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖ := norm_pos_iff.2 hne
  rw [dist_eq_norm, closestPointLeft_sub_closestPointRight cam x y hne, norm_smul,
    Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hpos), sq, ← div_div,
    div_mul_cancel₀ _ hpos.ne', lineDist_def]
  exact (ite_eq_left_iff.2 (fun h ↦ False.elim (h hne))).symm

/-- Minimal distance bound: $d(\mathcal{L}_x, \mathcal{L}_y) \le \|p - q\|$ for
$p \in \mathcal{L}_x$, $q \in \mathcal{L}_y$. -/
theorem lineDist_le_dist_of_mem_lines (x y : ImagePlane)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ cam.lineLeft x) (hq : q ∈ cam.lineRight y) :
    cam.lineDist x y ≤ dist p q := by
  obtain ⟨lamX, rfl⟩ := hp; obtain ⟨lamY, rfl⟩ := hq
  rw [lineDist_def, dist_eq_norm]; split_ifs with hne
  · let n := cross3 (cam.dirLeft x) (cam.dirRight y)
    rw [div_le_iff₀ (norm_pos_iff.2 hne)]
    have hinner : ⟪n, lamX • cam.dirLeft x - (lamY • cam.dirRight y + cam.originRight)⟫ =
        ⟪n, mulVec3 cam.rotᵀ cam.trans⟫ := by
      rw [originRight_def, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_neg_right, cross3_inner_left, cross3_inner_right]; ring
    rw [← hinner, mul_comm]; exact abs_real_inner_le_norm _ _
  · push Not at hne
    have hrx_ne := cam.dirLeft_ne_zero x
    have hrx_pos : 0 < ‖cam.dirLeft x‖ := norm_pos_iff.2 hrx_ne
    rw [div_le_iff₀ hrx_pos]
    obtain ⟨c, hc⟩ := (cross3_eq_zero_iff_smul hrx_ne).1 hne
    have hcross : cross3 (cam.dirLeft x)
        (lamX • cam.dirLeft x - (lamY • cam.dirRight y + cam.originRight)) =
        cross3 (cam.dirLeft x) (mulVec3 cam.rotᵀ cam.trans) := by simp [originRight_def, hc]
    have hsq : ‖cross3 (cam.dirLeft x) (mulVec3 cam.rotᵀ cam.trans)‖ ^ 2 ≤
        (‖lamX • cam.dirLeft x - (lamY • cam.dirRight y + cam.originRight)‖ *
          ‖cam.dirLeft x‖) ^ 2 := by
      rw [← hcross, norm_sq_cross3, mul_pow]
      nlinarith [sq_nonneg ⟪cam.dirLeft x,
        lamX • cam.dirLeft x - (lamY • cam.dirRight y + cam.originRight)⟫]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hrx_pos.le)).1 hsq

/-- Unconditional minimal distance attainment over $\mathcal{L}_x \times \mathcal{L}_y$. -/
theorem exists_mem_lines_dist_eq (x y : ImagePlane) :
    ∃ p ∈ cam.lineLeft x, ∃ q ∈ cam.lineRight y, dist p q = cam.lineDist x y := by
  by_cases hpar : cross3 (cam.dirLeft x) (cam.dirRight y) = 0
  · let rx := cam.dirLeft x; have hrx_pos : 0 < ‖rx‖ := norm_pos_iff.2 (cam.dirLeft_ne_zero x)
    let p : EuclideanSpace ℝ (Fin 3) := (⟪cam.originRight, rx⟫ / ‖rx‖ ^ 2) • rx
    refine ⟨p, ⟨_, rfl⟩, cam.originRight, ⟨0, by rw [zero_smul, zero_add]⟩, ?_⟩
    have hcross : cross3 rx (p - cam.originRight) = cross3 rx (mulVec3 cam.rotᵀ cam.trans) := by
      simp [p, originRight_def]
    have hinner : ⟪rx, p - cam.originRight⟫ = 0 := by
      dsimp only [p]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hrx_pos.ne'), real_inner_comm, sub_self]
    have hsq : (dist p cam.originRight * ‖rx‖) ^ 2 =
        ‖cross3 rx (mulVec3 cam.rotᵀ cam.trans)‖ ^ 2 := by
      have hlag := norm_sq_cross3 rx (p - cam.originRight)
      rw [hcross, hinner, zero_pow two_ne_zero, sub_zero, ← dist_eq_norm] at hlag
      rw [mul_pow, mul_comm, ← hlag]
    rw [lineDist_def, ite_eq_right_iff.2 (fun h ↦ False.elim (h hpar)), eq_div_iff hrx_pos.ne']
    exact (sq_eq_sq₀ (mul_nonneg dist_nonneg hrx_pos.le) (norm_nonneg _)).1 hsq
  · exact ⟨cam.closestPointLeft x y, cam.closestPointLeft_mem_lineLeft x y,
      cam.closestPointRight x y, cam.closestPointRight_mem_lineRight x y,
      cam.dist_closestPointLeft_closestPointRight x y hpar⟩

/-- Common points of non-parallel lines coincide with `closestPointLeft` and `closestPointRight`. -/
theorem eq_closestPoints_of_mem_lines (x y : ImagePlane)
    (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0)
    {w : EuclideanSpace ℝ (Fin 3)} (hwL : w ∈ cam.lineLeft x) (hwR : w ∈ cam.lineRight y) :
    w = cam.closestPointLeft x y ∧ w = cam.closestPointRight x y := by
  obtain ⟨lamX, rfl⟩ := hwL; obtain ⟨lamY, hwEq⟩ := hwR
  let rx := cam.dirLeft x; let ry := cam.dirRight y; let sy := cam.originRight
  let n := cross3 rx ry; have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
  have hdiff : lamX • rx - lamY • ry = sy := by rw [hwEq, add_sub_cancel_left]
  have hlamX : lamX = ⟪sy, cross3 ry n⟫ / ⟪rx, cross3 ry n⟫ := by
    have h1 := congrArg (fun v ↦ ⟪v, cross3 ry n⟫) hdiff
    simp only [inner_sub_left, inner_smul_left, conj_trivial, inner_cross3_left, mul_zero,
      sub_zero] at h1
    rw [inner_dirLeft_ny rx ry] at h1 ⊢; rw [eq_div_iff hn2]; exact h1
  have hlamY : lamY = -(⟪sy, cross3 rx n⟫ / ⟪ry, cross3 rx n⟫) := by
    have h1 := congrArg (fun v ↦ ⟪v, cross3 rx n⟫) hdiff
    simp only [inner_sub_left, inner_smul_left, conj_trivial, inner_cross3_left, mul_zero,
      zero_sub] at h1
    rw [inner_dirRight_nx rx ry] at h1 ⊢; rw [div_neg, neg_neg, eq_div_iff hn2]; linarith
  exact ⟨by rw [closestPointLeft_def]; exact congrArg (· • rx) hlamX,
    by rw [hwEq, closestPointRight_def, hlamY, neg_smul, sub_eq_add_neg, add_comm]⟩

/-! ### 4. 3D Ray Distance (`\eqref{eq:line_corrected_distance}`) and Proposition 2.2 -/

/-- Decidability of membership in `visibleRegion`. -/
instance decidableMemVisibleRegion (w : EuclideanSpace ℝ (Fin 3)) :
    Decidable (w ∈ cam.visibleRegion) :=
  decidable_of_iff (0 < ⟪w, e3⟫ ∧ 0 < ⟪mulVec3 cam.rot w + cam.trans, e3⟫)
    (cam.mem_visibleRegion_iff w).symm

/-- Visibility-clipped 3D ray distance $d^{\mathrm{ray}}(x, y)$
(`\eqref{eq:line_corrected_distance}`, lines 528–544). -/
def rayDist (x y : ImagePlane) : ℝ :=
  if cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0 ∧
      cam.closestPointLeft x y ∈ cam.visibleRegion ∧
      cam.closestPointRight x y ∈ cam.visibleRegion then
    |⟪cross3 (cam.dirLeft x) (cam.dirRight y), mulVec3 cam.rotᵀ cam.trans⟫| /
      ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖
  else if cross3 (cam.dirLeft x) (cam.dirRight y) = 0 then
    ‖cross3 (cam.dirLeft x) (mulVec3 cam.rotᵀ cam.trans)‖ / ‖cam.dirLeft x‖
  else ‖cam.trans‖
theorem rayDist_def (x y : ImagePlane) : cam.rayDist x y =
    if cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0 ∧
        cam.closestPointLeft x y ∈ cam.visibleRegion ∧
        cam.closestPointRight x y ∈ cam.visibleRegion then
      |⟪cross3 (cam.dirLeft x) (cam.dirRight y), mulVec3 cam.rotᵀ cam.trans⟫| /
        ‖cross3 (cam.dirLeft x) (cam.dirRight y)‖
    else if cross3 (cam.dirLeft x) (cam.dirRight y) = 0 then
      ‖cross3 (cam.dirLeft x) (mulVec3 cam.rotᵀ cam.trans)‖ / ‖cam.dirLeft x‖
    else ‖cam.trans‖ := by rfl
theorem rayDist_nonneg (x y : ImagePlane) : 0 ≤ cam.rayDist x y := by
  classical
  rw [rayDist_def]; split_ifs <;> positivity

theorem rayDist_le_norm_trans (x y : ImagePlane) : cam.rayDist x y ≤ ‖cam.trans‖ := by
  classical
  have hrot : ‖mulVec3 cam.rotᵀ cam.trans‖ = ‖cam.trans‖ :=
    norm_mulVec3_of_mem_SO3 (transpose_mem_SO3 cam.rot_mem_SO3) cam.trans
  rw [rayDist_def]; split_ifs with h1 h2
  · rw [div_le_iff₀ (norm_pos_iff.2 h1.1), mul_comm, ← hrot]; exact abs_real_inner_le_norm _ _
  · have hpos : 0 < ‖cam.dirLeft x‖ := norm_pos_iff.2 (cam.dirLeft_ne_zero x)
    rw [div_le_iff₀ hpos]
    have hsq : ‖cross3 (cam.dirLeft x) (mulVec3 cam.rotᵀ cam.trans)‖ ^ 2 ≤
        (‖cam.trans‖ * ‖cam.dirLeft x‖) ^ 2 := by
      rw [norm_sq_cross3, hrot, mul_pow]
      nlinarith [sq_nonneg ⟪cam.dirLeft x, mulVec3 cam.rotᵀ cam.trans⟫]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hpos.le)).1 hsq
  · exact le_rfl

theorem lineDist_le_rayDist (x y : ImagePlane) : cam.lineDist x y ≤ cam.rayDist x y := by
  classical
  have hbase : cam.lineDist x y ≤ ‖cam.trans‖ := by
    have hle := cam.lineDist_le_dist_of_mem_lines x y
      ⟨0, by rw [zero_smul]⟩ ⟨0, by rw [zero_smul, zero_add]⟩
    rwa [dist_zero_left, originRight_def, norm_neg,
      norm_mulVec3_of_mem_SO3 (transpose_mem_SO3 cam.rot_mem_SO3)] at hle
  rw [rayDist_def]; split_ifs with h1 h2
  · rw [lineDist_def, ite_eq_left_iff.2 (fun h ↦ False.elim (h h1.1))]
  · rw [lineDist_def, ite_eq_right_iff.2 (fun h ↦ False.elim (h h2))]
  · exact hbase

/-- **Proposition 2.2 (forward)**: visible projections yield $d^{\mathrm{ray}}(x, y) = 0$. -/
theorem rayDist_eq_zero_of_isProjection {w : EuclideanSpace ℝ (Fin 3)} {x y : ImagePlane}
    {lamL lamR : ℝ} (hw : w ∈ cam.visibleRegion) (hproj : cam.IsProjection w x y lamL lamR) :
    cam.rayDist x y = 0 := by
  classical
  obtain ⟨_, _, hwL, hwR⟩ := (cam.isProjection_iff_lines w x y lamL lamR).1 hproj
  by_cases hpar : cross3 (cam.dirLeft x) (cam.dirRight y) = 0
  · rw [rayDist_def, ite_eq_right_iff.2 (fun h ↦ False.elim (h.1 hpar)),
      ite_eq_left_iff.2 (fun h ↦ False.elim (h hpar))]
    have heq : mulVec3 cam.rotᵀ cam.trans + lamL • cam.dirLeft x = lamR • cam.dirRight y := by
      rw [hwL.symm.trans hwR, originRight_def]; abel
    simp [eq_sub_of_add_eq heq, hpar]
  · obtain ⟨hbx, hby⟩ := cam.eq_closestPoints_of_mem_lines x y hpar ⟨lamL, hwL⟩ ⟨lamR, hwR⟩
    rw [rayDist_def, ite_eq_left_iff.2 (fun h ↦ False.elim (h ⟨hpar, hbx ▸ hw, hby ▸ hw⟩))]
    have hdist0 : dist (cam.closestPointLeft x y) (cam.closestPointRight x y) = 0 := by
      rw [← hbx, ← hby, dist_self]
    rwa [cam.dist_closestPointLeft_closestPointRight x y hpar, lineDist_def,
      ite_eq_left_iff.2 (fun h ↦ False.elim (h hpar))] at hdist0

private theorem visible_isProjection_of_rayDist_eq_zero_of_cross3_ne_zero {x y : ImagePlane}
    (hzero : cam.rayDist x y = 0) (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0) :
    cam.closestPointLeft x y ∈ cam.visibleRegion ∧ ∃ lamL lamR : ℝ, 0 < lamL ∧ 0 < lamR ∧
      cam.IsProjection (cam.closestPointLeft x y) x y lamL lamR := by
  classical
  rw [rayDist_def] at hzero; split_ifs at hzero with h1
  · have hinner0 : ⟪cross3 (cam.dirLeft x) (cam.dirRight y), mulVec3 cam.rotᵀ cam.trans⟫ = 0 :=
      abs_eq_zero.1 ((div_eq_zero_iff.1 hzero).resolve_right (norm_pos_iff.2 hne).ne')
    have hbeq : cam.closestPointLeft x y = cam.closestPointRight x y := by
      rw [← sub_eq_zero, cam.closestPointLeft_sub_closestPointRight x y hne, hinner0,
        zero_div, zero_smul]
    obtain ⟨lamL, hlamL⟩ := cam.closestPointLeft_mem_lineLeft x y
    obtain ⟨lamR, hlamR⟩ := cam.closestPointRight_mem_lineRight x y
    have hrel := (cam.isProjectiveRel_iff_lines _ x y lamL lamR).2 ⟨hlamL, hbeq.trans hlamR⟩
    obtain ⟨hL, hR⟩ := (cam.isProjectiveRel_iff _ x y lamL lamR).1 hrel
    obtain ⟨hwL_pos, hwR_pos⟩ := (cam.mem_visibleRegion_iff _).1 h1.2.1
    have hlamL_pos : 0 < lamL := by
      have h2 := congrFun (congrArg ofLp hL) 2
      simp only [ofLp_smul, Pi.smul_apply, ImagePlane.coe_apply_two, smul_eq_mul, mul_one,
        ← depthLeft_def] at h2
      exact h2 ▸ (cam.depthLeft_pos_iff _).2 hwL_pos
    have hlamR_pos : 0 < lamR := by
      have h2 := congrFun (congrArg ofLp hR) 2
      simp only [ofLp_smul, Pi.smul_apply, ImagePlane.coe_apply_two, smul_eq_mul, mul_one,
        ← depthRight_def] at h2
      exact h2 ▸ (cam.depthRight_pos_iff _).2 hwR_pos
    exact ⟨h1.2.1, lamL, lamR, hlamL_pos, hlamR_pos,
      (cam.isProjection_iff _ x y lamL lamR).2 ⟨hlamL_pos, hlamR_pos, hL, hR⟩⟩
  · exact absurd (norm_eq_zero.1 hzero) cam.trans_ne_zero

/-- **Proposition 2.2 (converse existence)**: $d^{\mathrm{ray}}(x, y) = 0$ implies projective
incidence for some $w, \lambda_l, \lambda_r$. -/
theorem exists_isProjectiveRel_of_rayDist_eq_zero {x y : ImagePlane}
    (hzero : cam.rayDist x y = 0) :
    ∃ (w : EuclideanSpace ℝ (Fin 3)) (lamL lamR : ℝ), cam.IsProjectiveRel w x y lamL lamR := by
  classical
  by_cases hne : cross3 (cam.dirLeft x) (cam.dirRight y) = 0
  · rw [rayDist_def, ite_eq_right_iff.2 (fun h ↦ False.elim (h.1 hne)),
      ite_eq_left_iff.2 (fun h ↦ False.elim (h hne))] at hzero
    have hrx_ne := cam.dirLeft_ne_zero x
    have hcross0 : cross3 (cam.dirLeft x) (mulVec3 cam.rotᵀ cam.trans) = 0 :=
      norm_eq_zero.1 ((div_eq_zero_iff.1 hzero).resolve_right (norm_pos_iff.2 hrx_ne).ne')
    obtain ⟨c₁, hc₁⟩ := (cross3_eq_zero_iff_smul hrx_ne).1 hne
    obtain ⟨c₂, hc₂⟩ := (cross3_eq_zero_iff_smul hrx_ne).1 hcross0
    have hc₁_ne : c₁ ≠ 0 := fun hc0 ↦ cam.dirRight_ne_zero y (by rw [hc₁, hc0, zero_smul])
    refine ⟨cam.dirLeft x, 1, (1 + c₂) / c₁, (cam.isProjectiveRel_iff_lines _ _ _ _ _).2
      ⟨(one_smul _ _).symm, ?_⟩⟩
    rw [hc₁, originRight_def, hc₂, smul_smul, div_mul_cancel₀ _ hc₁_ne]; module
  · obtain ⟨_, lamL, lamR, _, _, hproj⟩ :=
      visible_isProjection_of_rayDist_eq_zero_of_cross3_ne_zero cam hzero hne
    exact ⟨_, lamL, lamR, hproj.toIsProjectiveRel⟩

/-- **Proposition 2.2 (uniqueness)**: when $r_x \times r_y \neq 0$, $w$ is uniquely determined. -/
theorem unique_of_isProjectiveRel_of_cross3_ne_zero {x y : ImagePlane}
    (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 3)} {lamL₁ lamR₁ lamL₂ lamR₂ : ℝ}
    (h1 : cam.IsProjectiveRel w₁ x y lamL₁ lamR₁)
    (h2 : cam.IsProjectiveRel w₂ x y lamL₂ lamR₂) : w₁ = w₂ := by
  obtain ⟨h1L, h1R⟩ := (cam.isProjectiveRel_iff_lines w₁ x y lamL₁ lamR₁).1 h1
  obtain ⟨h2L, h2R⟩ := (cam.isProjectiveRel_iff_lines w₂ x y lamL₂ lamR₂).1 h2
  exact (cam.eq_closestPoints_of_mem_lines x y hne ⟨lamL₁, h1L⟩ ⟨lamR₁, h1R⟩).1.trans
    (cam.eq_closestPoints_of_mem_lines x y hne ⟨lamL₂, h2L⟩ ⟨lamR₂, h2R⟩).1.symm

/-- **Proposition 2.2 (visible non-parallel recovery)** (lines 572–573): when
$d^{\mathrm{ray}}(x, y) = 0$ and $r_x \times r_y \neq 0$, there is a unique $w \in \mathcal{W}$
admitting positive depths with `cam.IsProjection w x y lamL lamR`. -/
theorem existsUnique_visible_isProjection_of_rayDist_eq_zero_of_cross3_ne_zero
    {x y : ImagePlane} (hzero : cam.rayDist x y = 0)
    (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0) :
    ∃! w : EuclideanSpace ℝ (Fin 3),
      w ∈ cam.visibleRegion ∧ ∃ lamL lamR : ℝ, 0 < lamL ∧ 0 < lamR ∧
        cam.IsProjection w x y lamL lamR := by
  obtain ⟨hvis, lamL, lamR, hl, hr, hproj⟩ :=
    visible_isProjection_of_rayDist_eq_zero_of_cross3_ne_zero cam hzero hne
  refine ⟨cam.closestPointLeft x y, ⟨hvis, lamL, lamR, hl, hr, hproj⟩, ?_⟩
  rintro w' ⟨_, _, _, _, _, hproj'⟩
  exact cam.unique_of_isProjectiveRel_of_cross3_ne_zero hne
    hproj'.toIsProjectiveRel hproj.toIsProjectiveRel

/-- **Proposition 2.2** (`\label{prop:ray_distance_pseudo_definite_property}`, lines 551–574). -/
theorem rayDist_pseudo_definite (x y : ImagePlane) :
    (∀ {w : EuclideanSpace ℝ (Fin 3)} {lamL lamR : ℝ},
      w ∈ cam.visibleRegion → cam.IsProjection w x y lamL lamR → cam.rayDist x y = 0) ∧
    (cam.rayDist x y = 0 →
      (∃ (w : EuclideanSpace ℝ (Fin 3)) (lamL lamR : ℝ), cam.IsProjectiveRel w x y lamL lamR) ∧
      (cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0 →
        ∀ {w₁ w₂ : EuclideanSpace ℝ (Fin 3)} {lamL₁ lamR₁ lamL₂ lamR₂ : ℝ},
          cam.IsProjectiveRel w₁ x y lamL₁ lamR₁ →
          cam.IsProjectiveRel w₂ x y lamL₂ lamR₂ → w₁ = w₂)) :=
  ⟨fun hw hproj ↦ cam.rayDist_eq_zero_of_isProjection hw hproj,
   fun hzero ↦ ⟨cam.exists_isProjectiveRel_of_rayDist_eq_zero hzero,
     fun hne _ _ _ _ _ _ h1 h2 ↦ cam.unique_of_isProjectiveRel_of_cross3_ne_zero hne h1 h2⟩⟩

/-! ### 5. Depth-Regularized Ray Distance (Remark 2.3) -/

/-- Depth-regularized ray distance $d^{\mathrm{reg}}_{\beta, \gamma}(x, y)$ (Remark 2.3). -/
def depthRegRayDist (β γ₁ γ₂ : ℝ) (x y : ImagePlane) : ℝ :=
  cam.rayDist x y + β * depthPenalty γ₁ γ₂
    ⟪(1 / 2 : ℝ) • (cam.closestPointLeft x y + cam.closestPointRight x y), e3⟫
theorem depthRegRayDist_def (β γ₁ γ₂ : ℝ) (x y : ImagePlane) :
    cam.depthRegRayDist β γ₁ γ₂ x y = cam.rayDist x y + β * depthPenalty γ₁ γ₂
      ⟪(1 / 2 : ℝ) • (cam.closestPointLeft x y + cam.closestPointRight x y), e3⟫ := by rfl
theorem depthRegRayDist_nonneg {β : ℝ} (hβ : 0 ≤ β) (γ₁ γ₂ : ℝ) (x y : ImagePlane) :
    0 ≤ cam.depthRegRayDist β γ₁ γ₂ x y := by
  rw [depthRegRayDist_def]
  exact add_nonneg (cam.rayDist_nonneg x y) (mul_nonneg hβ (depthPenalty_nonneg γ₁ γ₂ _))
theorem rayDist_le_depthRegRayDist {β : ℝ} (hβ : 0 ≤ β) (γ₁ γ₂ : ℝ) (x y : ImagePlane) :
    cam.rayDist x y ≤ cam.depthRegRayDist β γ₁ γ₂ x y := by
  rw [depthRegRayDist_def]
  exact le_add_of_nonneg_right (mul_nonneg hβ (depthPenalty_nonneg γ₁ γ₂ _))
theorem depthRegRayDist_eq_zero_of_isProjection (β γ₁ γ₂ : ℝ) {w : EuclideanSpace ℝ (Fin 3)}
    {x y : ImagePlane} {lamL lamR : ℝ} (hw : w ∈ cam.visibleRegion)
    (hproj : cam.IsProjection w x y lamL lamR) (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0)
    (hdepth : ⟪w, e3⟫ ∈ Set.Icc γ₁ γ₂) : cam.depthRegRayDist β γ₁ γ₂ x y = 0 := by
  obtain ⟨_, _, hwL, hwR⟩ := (cam.isProjection_iff_lines w x y lamL lamR).1 hproj
  obtain ⟨hbx, hby⟩ := cam.eq_closestPoints_of_mem_lines x y hne ⟨lamL, hwL⟩ ⟨lamR, hwR⟩
  have hmid : (1 / 2 : ℝ) • (cam.closestPointLeft x y + cam.closestPointRight x y) = w := by
    rw [← hbx, ← hby, ← two_smul ℝ w, smul_smul]; norm_num
  rw [depthRegRayDist_def, cam.rayDist_eq_zero_of_isProjection hw hproj, hmid,
    (depthPenalty_eq_zero_iff γ₁ γ₂ ⟪w, e3⟫).2 hdepth, mul_zero, add_zero]

end

/-! ### 6. Rotation Invariance Around Right Focal Point (Remark 2.4) -/

section
variable (cam cam' : StereoCameraPair)

/-- Positive-ray alignment of right-camera projections across cameras sharing $-R^\top t$. -/
theorem exists_pos_smul_dirRight_of_same_ray
    (hfocal : mulVec3 cam'.rotᵀ cam'.trans = mulVec3 cam.rotᵀ cam.trans)
    {w : EuclideanSpace ℝ (Fin 3)} {y y' : ImagePlane} {lamR lamR' : ℝ}
    (hlamR : 0 < lamR) (hlamR' : 0 < lamR')
    (hw : w = lamR • cam.dirRight y + cam.originRight)
    (hw' : w = lamR' • cam'.dirRight y' + cam'.originRight) :
    ∃ c : ℝ, 0 < c ∧ cam'.dirRight y' = c • cam.dirRight y := by
  have hvec : lamR' • cam'.dirRight y' = lamR • cam.dirRight y := add_right_cancel (by
    rw [originRight_def, hfocal, ← originRight_def] at hw'; exact hw'.symm.trans hw)
  refine ⟨lamR / lamR', div_pos hlamR hlamR', ?_⟩
  rw [div_eq_inv_mul, ← smul_smul, ← hvec, smul_smul, inv_mul_cancel₀ hlamR'.ne', one_smul]

/-- Unconditional invariance of $b_x, b_y$ and `lineDist` under right-camera rotations preserving
$-R^\top t$ (Remark 2.4). -/
theorem lineDist_invariant_of_focal_eq (hkl : cam'.kl = cam.kl)
    (hfocal : mulVec3 cam'.rotᵀ cam'.trans = mulVec3 cam.rotᵀ cam.trans)
    (x y y' : ImagePlane) {c : ℝ} (hc : 0 < c)
    (hdir : cam'.dirRight y' = c • cam.dirRight y) :
    cam'.closestPointLeft x y' = cam.closestPointLeft x y ∧
      cam'.closestPointRight x y' = cam.closestPointRight x y ∧
      cam'.lineDist x y' = cam.lineDist x y := by
  have hrx : cam'.dirLeft x = cam.dirLeft x := by rw [dirLeft_def, dirLeft_def, hkl]
  have hc_ne : c ≠ 0 := hc.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [closestPointLeft_def, closestPointLeft_def]; dsimp only
    rw [hrx, hdir, originRight_def, originRight_def, hfocal, cross3_smul_right, cross3_smul_left,
      cross3_smul_right, smul_smul, inner_smul_right, inner_smul_right,
      mul_div_mul_left _ _ (mul_ne_zero hc_ne hc_ne)]
  · rw [closestPointRight_def, closestPointRight_def]; dsimp only
    rw [hrx, hdir, originRight_def, originRight_def, hfocal, cross3_smul_right,
      cross3_smul_right, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
      mul_div_mul_left _ _ hc_ne, smul_smul, mul_comm c _, ← div_div, div_mul_cancel₀ _ hc_ne]
  · have hiff : cross3 (cam'.dirLeft x) (cam'.dirRight y') ≠ 0 ↔
        cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0 := by
      rw [hrx, hdir, cross3_smul_right, ne_eq, smul_eq_zero, or_iff_right hc_ne]
    simp only [lineDist_def, hiff]; split_ifs
    · rw [hrx, hdir, hfocal, cross3_smul_right, inner_smul_left, conj_trivial, abs_mul,
        abs_of_pos hc, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_div_mul_left _ _ hc_ne]
    · rw [hrx, hfocal]

/-- Conditional invariance of `rayDist` under right-camera rotations preserving $-R^\top t$
(Remark 2.4) when closest-point visibility is preserved. -/
theorem rayDist_invariant_of_focal_eq_of_visible_iff (hkl : cam'.kl = cam.kl)
    (hfocal : mulVec3 cam'.rotᵀ cam'.trans = mulVec3 cam.rotᵀ cam.trans)
    (x y y' : ImagePlane) {c : ℝ} (hc : 0 < c)
    (hdir : cam'.dirRight y' = c • cam.dirRight y)
    (hvis : (cam.closestPointLeft x y ∈ cam.visibleRegion ∧
        cam.closestPointRight x y ∈ cam.visibleRegion) ↔
      (cam'.closestPointLeft x y' ∈ cam'.visibleRegion ∧
        cam'.closestPointRight x y' ∈ cam'.visibleRegion)) :
    cam'.rayDist x y' = cam.rayDist x y := by
  classical
  have hrx : cam'.dirLeft x = cam.dirLeft x := by rw [dirLeft_def, dirLeft_def, hkl]
  have htrans_norm : ‖cam'.trans‖ = ‖cam.trans‖ := by
    rw [← norm_mulVec3_of_mem_SO3 (transpose_mem_SO3 cam'.rot_mem_SO3) cam'.trans, hfocal,
      norm_mulVec3_of_mem_SO3 (transpose_mem_SO3 cam.rot_mem_SO3) cam.trans]
  have hc_ne : c ≠ 0 := hc.ne'
  have hiff_eq : cross3 (cam'.dirLeft x) (cam'.dirRight y') = 0 ↔
      cross3 (cam.dirLeft x) (cam.dirRight y) = 0 := by
    rw [hrx, hdir, cross3_smul_right, smul_eq_zero, or_iff_right hc_ne]
  simp only [rayDist_def, and_congr (not_congr hiff_eq) hvis.symm, hiff_eq]; split_ifs
  · rw [hrx, hdir, hfocal, cross3_smul_right, inner_smul_left, conj_trivial, abs_mul,
      abs_of_pos hc, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_div_mul_left _ _ hc_ne]
  · rw [hrx, hfocal]
  · exact htrans_norm

/-- Direct Remark 2.4 corollary for two cameras with equal `kl` and right focal point `-Rᵀ t`
observing a common 3D point `w` with positive depths and preserved closest-point visibility. -/
theorem rayDist_invariant_of_same_focal_projection (hkl : cam'.kl = cam.kl)
    (hfocal : mulVec3 cam'.rotᵀ cam'.trans = mulVec3 cam.rotᵀ cam.trans)
    {w : EuclideanSpace ℝ (Fin 3)} {x y y' : ImagePlane} {lamR lamR' : ℝ}
    (hlamR : 0 < lamR) (hlamR' : 0 < lamR')
    (hw : w = lamR • cam.dirRight y + cam.originRight)
    (hw' : w = lamR' • cam'.dirRight y' + cam'.originRight)
    (hvis : (cam.closestPointLeft x y ∈ cam.visibleRegion ∧
        cam.closestPointRight x y ∈ cam.visibleRegion) ↔
      (cam'.closestPointLeft x y' ∈ cam'.visibleRegion ∧
        cam'.closestPointRight x y' ∈ cam'.visibleRegion)) :
    cam'.rayDist x y' = cam.rayDist x y := by
  obtain ⟨c, hc, hdir⟩ :=
    exists_pos_smul_dirRight_of_same_ray cam cam' hfocal hlamR hlamR' hw hw'
  exact rayDist_invariant_of_focal_eq_of_visible_iff cam cam' hkl hfocal x y y' hc hdir hvis

end

/-! ### 7. 3D Midpoint Triangulation (Section 4.2) -/

/-- 3D midpoint reconstruction $\widehat{w}(x, y) := \frac{1}{2}(b_x + b_y) \in \mathbb{R}^3$. -/
def triangulateMidpoint (cam : StereoCameraPair) (x y : ImagePlane) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (cam.closestPointLeft x y + cam.closestPointRight x y)
theorem triangulateMidpoint_def (cam : StereoCameraPair) (x y : ImagePlane) :
    cam.triangulateMidpoint x y =
      (1 / 2 : ℝ) • (cam.closestPointLeft x y + cam.closestPointRight x y) := by rfl

/-- Exact 3D point recovery from projective incidence when $r_x \times r_y \neq 0$. -/
theorem triangulateMidpoint_eq_of_isProjectiveRel (cam : StereoCameraPair)
    {w : EuclideanSpace ℝ (Fin 3)} {x y : ImagePlane} {lamL lamR : ℝ}
    (hproj : cam.IsProjectiveRel w x y lamL lamR)
    (hne : cross3 (cam.dirLeft x) (cam.dirRight y) ≠ 0) : cam.triangulateMidpoint x y = w := by
  obtain ⟨hwL, hwR⟩ := (cam.isProjectiveRel_iff_lines w x y lamL lamR).1 hproj
  obtain ⟨hbx, hby⟩ := cam.eq_closestPoints_of_mem_lines x y hne ⟨lamL, hwL⟩ ⟨lamR, hwR⟩
  rw [triangulateMidpoint_def, ← hbx, ← hby, ← two_smul ℝ w, smul_smul]; norm_num

/-- Exact 3D point recovery from forward projections for visible points with non-parallel rays. -/
theorem triangulateMidpoint_project_eq (cam : StereoCameraPair)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ cam.visibleRegion)
    (hne : cross3 (cam.dirLeft (cam.projectLeft w)) (cam.dirRight (cam.projectRight w)) ≠ 0) :
    cam.triangulateMidpoint (cam.projectLeft w) (cam.projectRight w) = w :=
  cam.triangulateMidpoint_eq_of_isProjectiveRel
    (cam.isProjection_project hw).toIsProjectiveRel hne

end StereoCameraPair

end Papers.arxiv_2601_12423
