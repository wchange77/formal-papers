module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abinash Nayak, "Interpretation of
   Plug-and-Play (PnP) algorithms from a different angle", arXiv:2106.07795,
   https://arxiv.org/abs/2106.07795. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_07795.AdmmPnP
public import Papers.arxiv_2106_07795.ForwardBackwardPnP

/-!
# Domain Rescaling, Cross-Validation Splitting, and Ill-Conditioned Benchmarks

Formalizes the analytical denoiser min-max rescaling, hold-out cross-validation splitting, and
joint intended-domain benchmark witnesses on `EuclideanSpace ℝ (Fin 2)` for Section 5 of Abinash
Nayak, *Interpretation of Plug-and-Play (PnP) algorithms from a different angle*
(`arXiv:2106.07795v1`, https://arxiv.org/abs/2106.07795, dedicated to the public domain under
CC0 1.0).

## Main declarations

* **Section 5 — Min-max denoiser domain rescaling**:
  `Papers.arxiv_2106_07795.vecMin`, `Papers.arxiv_2106_07795.vecMax`,
  `Papers.arxiv_2106_07795.vecMin_le`, `Papers.arxiv_2106_07795.le_vecMax`,
  `Papers.arxiv_2106_07795.vecMin_le_vecMax`, `Papers.arxiv_2106_07795.oneVec`,
  `Papers.arxiv_2106_07795.vecMin_eq_vecMax_iff_forall_eq`,
  `Papers.arxiv_2106_07795.vecMin_lt_vecMax_iff_exists_ne`,
  `Papers.arxiv_2106_07795.minMaxScale`, `Papers.arxiv_2106_07795.minMaxUnscale`,
  `Papers.arxiv_2106_07795.minMaxScale_mem_Icc`,
  `Papers.arxiv_2106_07795.minMaxUnscale_minMaxScale`,
  `Papers.arxiv_2106_07795.rescaledDenoiser`, `Papers.arxiv_2106_07795.rescaledDenoiser_id`,
  `Papers.arxiv_2106_07795.rescaledDenoiser_mem_Icc`,
  `Papers.arxiv_2106_07795.rescaledDenoiser_smul_add_oneVec`.
* **Section 5 — Hold-out cross-validation measurement splitting**:
  `Papers.arxiv_2106_07795.coordMaskProj`, `Papers.arxiv_2106_07795.coordMaskProj_def`,
  `Papers.arxiv_2106_07795.coordMaskProj_apply`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_eq_add_coordMaskProj_sq`.
* **Section 5 — Joint ill-conditioned benchmark witnesses**:
  `Papers.arxiv_2106_07795.illCondPlanarOp`,
  `Papers.arxiv_2106_07795.adjoint_illCondPlanarOp`,
  `Papers.arxiv_2106_07795.opNorm_illCondPlanarOp`,
  `Papers.arxiv_2106_07795.norm_illCondPlanarOp_ge`,
  `Papers.arxiv_2106_07795.tikhonovMinimizer_illCondPlanarOp_apply`,
  `Papers.arxiv_2106_07795.planarGradOp`,
  `Papers.arxiv_2106_07795.isJointlyCoercive_fstProjFinTwo_planarGradOp`,
  `Papers.arxiv_2106_07795.exists_joint_illConditioned_pnp_benchmark`.

## Source correspondence

* Section 5, Examples 5.1–5.4 (lines 601–648).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07795

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Min-Max Denoiser Domain Rescaling (Section 5) -/

section MinMaxScaling

/-- Coordinatewise minimum of a vector `x : EuclideanSpace ℝ ι` over `[Fintype ι] [Nonempty ι]`. -/
@[nolint defsWithUnderscore]
def vecMin {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i)

theorem vecMin_def {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    vecMin x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i) := by rfl

/-- Coordinatewise maximum of a vector `x : EuclideanSpace ℝ ι` over `[Fintype ι] [Nonempty ι]`. -/
@[nolint defsWithUnderscore]
def vecMax {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)

theorem vecMax_def {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    vecMax x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) := by rfl

/-- Every coordinate `x i` satisfies `vecMin x ≤ x i`. -/
theorem vecMin_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    vecMin x ≤ x i := by
  exact Finset.inf'_le (fun j ↦ x j) (Finset.mem_univ i)

/-- Every coordinate `x i` satisfies `x i ≤ vecMax x`. -/
theorem le_vecMax {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    x i ≤ vecMax x := by
  exact Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)

/-- Ordering `vecMin x ≤ vecMax x`. -/
theorem vecMin_le_vecMax {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    vecMin x ≤ vecMax x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (vecMin_le x i₀).trans (le_vecMax x i₀)

/-- All-ones vector `(1, …, 1)` in `EuclideanSpace ℝ ι`. -/
@[nolint defsWithUnderscore]
noncomputable def oneVec (ι : Type*) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

theorem oneVec_def (ι : Type*) : oneVec ι = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

@[simp, grind =] theorem oneVec_apply {ι : Type*} (i : ι) : oneVec ι i = 1 := by rfl

/-- Exact characterization of `vecMin x = vecMax x`: `x` is a constant multiple of `oneVec ι`. -/
theorem vecMin_eq_vecMax_iff_forall_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : EuclideanSpace ℝ ι) : vecMin x = vecMax x ↔ ∀ i j : ι, x i = x j := by
  refine ⟨fun heq i j ↦ ?_, fun hconst ↦ le_antisymm (vecMin_le_vecMax x) ?_⟩
  · have hi : x i = vecMin x := le_antisymm ((le_vecMax x i).trans_eq heq.symm) (vecMin_le x i)
    have hj : x j = vecMin x := le_antisymm ((le_vecMax x j).trans_eq heq.symm) (vecMin_le x j)
    exact hi.trans hj.symm
  · obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ x j)
    obtain ⟨j₀, -, hj₀_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ x j)
    rw [vecMax_def, hi₀_max, vecMin_def, hj₀_min, hconst i₀ j₀]

/-- Strict inequality `vecMin x < vecMax x` holds iff `x` has two distinct coordinates. -/
theorem vecMin_lt_vecMax_iff_exists_ne {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : EuclideanSpace ℝ ι) : vecMin x < vecMax x ↔ ∃ i j : ι, x i ≠ x j := by
  rw [(vecMin_le_vecMax x).lt_iff_ne, not_iff_comm, not_exists]
  simp_rw [not_exists, not_ne_iff]
  exact (vecMin_eq_vecMax_iff_forall_eq x).symm

/-- Affine min-max normalization `(x - vecMin x • 1) / (vecMax x - vecMin x)` mapping a
non-constant vector `x` into `[0, 1]^ι`. -/
@[nolint defsWithUnderscore]
noncomputable def minMaxScale {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (vecMax x - vecMin x)⁻¹ • (x - vecMin x • oneVec ι)

theorem minMaxScale_def {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    minMaxScale x = (vecMax x - vecMin x)⁻¹ • (x - vecMin x • oneVec ι) := by rfl

@[simp, grind =] theorem minMaxScale_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : EuclideanSpace ℝ ι) (i : ι) :
    minMaxScale x i = (x i - vecMin x) / (vecMax x - vecMin x) := by
  rw [minMaxScale_def]
  change (vecMax x - vecMin x)⁻¹ * (x i - vecMin x * 1) = (x i - vecMin x) / (vecMax x - vecMin x)
  ring

/-- Inverse affine min-max unscaling `(xMax - xMin) • y + xMin • 1`. -/
@[nolint defsWithUnderscore]
noncomputable def minMaxUnscale {ι : Type*} (xMin xMax : ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (xMax - xMin) • y + xMin • oneVec ι

theorem minMaxUnscale_def {ι : Type*} (xMin xMax : ℝ) (y : EuclideanSpace ℝ ι) :
    minMaxUnscale xMin xMax y = (xMax - xMin) • y + xMin • oneVec ι := by rfl

@[simp, grind =] theorem minMaxUnscale_apply {ι : Type*} (xMin xMax : ℝ)
    (y : EuclideanSpace ℝ ι) (i : ι) :
    minMaxUnscale xMin xMax y i = (xMax - xMin) * y i + xMin := by
  rw [minMaxUnscale_def]
  change (xMax - xMin) * y i + xMin * 1 = (xMax - xMin) * y i + xMin
  ring

/-- When `vecMin x < vecMax x`, every coordinate of `minMaxScale x` lies in `[0, 1]`. -/
theorem minMaxScale_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {x : EuclideanSpace ℝ ι}
    (h : vecMin x < vecMax x) (i : ι) : minMaxScale x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < vecMax x - vecMin x := sub_pos.mpr h
  rw [minMaxScale_apply, mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr (vecMin_le x i)) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right (le_vecMax x i) _)⟩

/-- Exact round-trip identity `minMaxUnscale (vecMin x) (vecMax x) (minMaxScale x) = x` whenever
`vecMin x < vecMax x`. -/
theorem minMaxUnscale_minMaxScale {ι : Type*} [Fintype ι] [Nonempty ι] {x : EuclideanSpace ℝ ι}
    (h : vecMin x < vecMax x) :
    minMaxUnscale (vecMin x) (vecMax x) (minMaxScale x) = x := by
  have hden : vecMax x - vecMin x ≠ 0 := (sub_pos.mpr h).ne'
  ext i
  rw [minMaxUnscale_apply, minMaxScale_apply, mul_div_cancel₀ _ hden, sub_add_cancel]

/-- Domain-adapted denoiser wrapper: rescales a non-constant input into `[0, 1]^ι`, applies `H`,
and unscales back to `[vecMin x, vecMax x]^ι`, returning `x` on constant vectors where
`vecMin x = vecMax x`. -/
@[nolint defsWithUnderscore]
noncomputable def rescaledDenoiser {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  if vecMin x < vecMax x then minMaxUnscale (vecMin x) (vecMax x) (H (minMaxScale x)) else x

theorem rescaledDenoiser_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    rescaledDenoiser H x =
      if vecMin x < vecMax x then minMaxUnscale (vecMin x) (vecMax x) (H (minMaxScale x)) else x :=
  by rfl

/-- For `H = id`, `rescaledDenoiser id` is the exact identity on all `EuclideanSpace ℝ ι`. -/
@[simp, grind =] theorem rescaledDenoiser_id {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : EuclideanSpace ℝ ι) : rescaledDenoiser id x = x := by
  rw [rescaledDenoiser_def]
  split_ifs with h
  · exact minMaxUnscale_minMaxScale h
  · rfl

/-- If `H` preserves `[0, 1]^ι`, then `rescaledDenoiser H x` preserves `[vecMin x, vecMax x]^ι`. -/
theorem rescaledDenoiser_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hH : ∀ y : EuclideanSpace ℝ ι, (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ j, H y j ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    rescaledDenoiser H x i ∈ Set.Icc (vecMin x) (vecMax x) := by
  rw [rescaledDenoiser_def]
  split_ifs with h
  · obtain ⟨h0, h1⟩ := hH (minMaxScale x) (minMaxScale_mem_Icc h) i
    have hpos : 0 ≤ vecMax x - vecMin x := (sub_pos.mpr h).le
    rw [minMaxUnscale_apply, mem_Icc]
    refine ⟨?_, ?_⟩
    · nlinarith
    · have hmul : (vecMax x - vecMin x) * H (minMaxScale x) i ≤ (vecMax x - vecMin x) * 1 :=
        mul_le_mul_of_nonneg_left h1 hpos
      linarith
  · exact ⟨vecMin_le x i, le_vecMax x i⟩

/-- Equivariance of `rescaledDenoiser H` under positive affine transformations `a • x + c • 1`
(`0 < a`). -/
theorem rescaledDenoiser_smul_add_oneVec {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {a : ℝ} (ha : 0 < a) (c : ℝ)
    (x : EuclideanSpace ℝ ι) :
    rescaledDenoiser H (a • x + c • oneVec ι) = a • rescaledDenoiser H x + c • oneVec ι := by
  set y := a • x + c • oneVec ι
  have hy_coord : ∀ j, y j = a * x j + c := fun j ↦ by
    dsimp only [y]
    change a * x j + c * 1 = a * x j + c
    ring
  have hmin : vecMin y = a * vecMin x + c := by
    refine le_antisymm ?_ ?_
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ x j)
      have hmin_x : vecMin x = x j₀ := by rw [vecMin_def]; exact hj₀
      rw [hmin_x, ← hy_coord j₀]
      exact vecMin_le y j₀
    · rw [vecMin_def]
      change a * vecMin x + c ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j)
      rw [Finset.le_inf'_iff]
      intro j _
      rw [hy_coord j]
      nlinarith [vecMin_le x j]
  have hmax : vecMax y = a * vecMax x + c := by
    refine le_antisymm ?_ ?_
    · rw [vecMax_def, Finset.sup'_le_iff]
      intro j _
      rw [hy_coord j]
      nlinarith [le_vecMax x j]
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ x j)
      have hmax_x : vecMax x = x j₀ := by rw [vecMax_def]; exact hj₀
      rw [hmax_x, ← hy_coord j₀]
      exact le_vecMax y j₀
  by_cases hlt : vecMin x < vecMax x
  · have hlt_y : vecMin y < vecMax y := by rw [hmin, hmax]; nlinarith
    have hscale : minMaxScale y = minMaxScale x := by
      ext j
      rw [minMaxScale_apply, minMaxScale_apply, hy_coord j, hmin, hmax]
      have ha_ne : a ≠ 0 := ha.ne'
      have hsub1 : a * x j + c - (a * vecMin x + c) = a * (x j - vecMin x) := by ring
      have hsub2 : a * vecMax x + c - (a * vecMin x + c) = a * (vecMax x - vecMin x) := by ring
      rw [hsub1, hsub2, mul_div_mul_left _ _ ha_ne]
    ext j
    rw [rescaledDenoiser_def, ite_eq_left hlt_y, hscale]
    change minMaxUnscale (vecMin y) (vecMax y) (H (minMaxScale x)) j =
      a * rescaledDenoiser H x j + c * 1
    rw [rescaledDenoiser_def, ite_eq_left hlt, minMaxUnscale_apply, minMaxUnscale_apply, hmin,
      hmax]
    ring
  · have hge : vecMax x ≤ vecMin x := le_of_not_gt hlt
    have heq : vecMin x = vecMax x := le_antisymm (vecMin_le_vecMax x) hge
    have hnot_y : ¬ vecMin y < vecMax y := by rw [hmin, hmax, heq]; exact lt_irrefl _
    rw [rescaledDenoiser_def, ite_eq_right hnot_y, rescaledDenoiser_def, ite_eq_right hlt]

end MinMaxScaling

/-! ### 2. Hold-Out Cross-Validation Measurement Splitting (Section 5) -/

section HoldOutSplitting

/-- Coordinate-mask orthogonal projection `(P_S y)_j = y_j` for `j ∈ S`, `0` otherwise, modeling
leave-out measurement subset selection for cross-validation. -/
@[nolint defsWithUnderscore]
noncomputable def coordMaskProj {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ if j ∈ S then y j else 0)
      map_add' := fun y₁ y₂ ↦ by
        ext j
        change (if j ∈ S then (y₁ + y₂) j else 0) =
          (if j ∈ S then y₁ j else 0) + (if j ∈ S then y₂ j else 0)
        split_ifs <;> simp
      map_smul' := fun c y ↦ by
        ext j
        change (if j ∈ S then (c • y) j else 0) = c * (if j ∈ S then y j else 0)
        split_ifs <;> simp }
    1 fun y ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ‖(if j ∈ S then y j else 0 : ℝ)‖ ^ 2 ≤ ‖y j‖ ^ 2
      split_ifs <;> simp [sq_nonneg]

@[simp, grind =] theorem coordMaskProj_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (y : EuclideanSpace ℝ ι) (j : ι) :
    coordMaskProj S y j = if j ∈ S then y j else 0 := by rfl

theorem coordMaskProj_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (y : EuclideanSpace ℝ ι) :
    coordMaskProj S y = WithLp.toLp 2 (fun j ↦ if j ∈ S then y j else 0) := by rfl

/-- **Exact hold-out cross-validation discrepancy decomposition:** for every coordinate subset
`S : Finset ι`, the full measurement discrepancy splits orthogonally as
`lsDiscrepancy A b_δ x = lsDiscrepancy (coordMaskProj S ∘L A) (coordMaskProj S b_δ) x +
  lsDiscrepancy (coordMaskProj Sᶜ ∘L A) (coordMaskProj Sᶜ b_δ) x`. -/
theorem lsDiscrepancy_eq_add_coordMaskProj_sq {H₁ ι : Type*} [SeminormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [Fintype ι] [DecidableEq ι]
    (A : H₁ →L[ℝ] EuclideanSpace ℝ ι) (b_δ : EuclideanSpace ℝ ι) (S : Finset ι) (x : H₁) :
    lsDiscrepancy A b_δ x =
      lsDiscrepancy ((coordMaskProj S).comp A) (coordMaskProj S b_δ) x +
        lsDiscrepancy ((coordMaskProj Sᶜ).comp A) (coordMaskProj Sᶜ b_δ) x := by
  simp only [lsDiscrepancy_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.norm_sq_eq]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.sub_apply, coordMaskProj_apply, Finset.mem_compl]
  by_cases hj : j ∈ S <;> simp [hj]

end HoldOutSplitting

/-! ### 3. Ill-Conditioned Benchmark Witnesses (Section 5) -/

section IllConditionedBenchmark

private lemma norm_sq_finTwo (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_finTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Ill-conditioned planar forward operator `A_ε (x₀, x₁) = (x₀, ε * x₁)` on
`EuclideanSpace ℝ (Fin 2)` with singular values `1` and `ε` (`0 < ε < 1`). -/
@[nolint defsWithUnderscore]
noncomputable def illCondPlanarOp (ε : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.fstProjFinTwo +
    ε • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

theorem illCondPlanarOp_def (ε : ℝ) :
    illCondPlanarOp ε =
      ContinuousLinearMap.fstProjFinTwo +
        ε • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) :=
  by rfl

@[simp, grind =] theorem illCondPlanarOp_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    illCondPlanarOp ε x i = if i = 0 then x 0 else ε * x 1 := by
  rw [illCondPlanarOp_def]
  change (ContinuousLinearMap.fstProjFinTwo x) i +
      ε * (InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) x) i =
    if i = 0 then x 0 else ε * x 1
  rw [ContinuousLinearMap.fstProjFinTwo_apply, InnerProductSpace.rankOne_apply,
    EuclideanSpace.inner_single_left]
  fin_cases i <;> simp

/-- Self-adjointness of `illCondPlanarOp ε`. -/
@[simp, grind =] theorem adjoint_illCondPlanarOp (ε : ℝ) :
    (illCondPlanarOp ε).adjoint = illCondPlanarOp ε := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_finTwo, inner_finTwo,
    illCondPlanarOp_apply, illCondPlanarOp_apply, illCondPlanarOp_apply, illCondPlanarOp_apply]
  simp only [↓reduceIte]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h10, ↓reduceIte]
  ring

/-- Operator norm `‖illCondPlanarOp ε‖ = 1` for `0 ≤ ε ≤ 1`. -/
theorem opNorm_illCondPlanarOp {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖illCondPlanarOp ε‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_finTwo, norm_sq_finTwo, illCondPlanarOp_apply, illCondPlanarOp_apply]
    simp only [↓reduceIte]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [h10, ↓reduceIte, mul_pow]
    have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (x 1)]
  · have he0 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      have hsq : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_sq_finTwo]; norm_num
      nlinarith [norm_nonneg (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
    have himg : ‖illCondPlanarOp ε !₂[1, 0]‖ = 1 := by
      have hsq : ‖illCondPlanarOp ε !₂[1, 0]‖ ^ 2 = 1 := by
        rw [norm_sq_finTwo]; simp [illCondPlanarOp_apply]
      nlinarith [norm_nonneg (illCondPlanarOp ε !₂[1, 0])]
    have hle := (illCondPlanarOp ε).le_opNorm !₂[1, 0]
    rwa [himg, he0, mul_one] at hle

/-- Lower-bound coercivity `ε * ‖x‖ ≤ ‖illCondPlanarOp ε x‖` (`0 ≤ ε ≤ 1`). -/
theorem norm_illCondPlanarOp_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ε * ‖x‖ ≤ ‖illCondPlanarOp ε x‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, norm_sq_finTwo, norm_sq_finTwo, illCondPlanarOp_apply, illCondPlanarOp_apply]
  simp only [↓reduceIte]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h10, ↓reduceIte, mul_pow]
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (x 0)]

/-- Closed-form Tikhonov minimizer for `illCondPlanarOp ε` (`0 < ρ`):
`((b_δ 0 + ρ * v 0) / (1 + ρ), (ε * b_δ 1 + ρ * v 1) / (ε ^ 2 + ρ))`. -/
theorem tikhonovMinimizer_illCondPlanarOp_apply {ε ρ : ℝ} (hρ : 0 < ρ)
    (b_δ v : EuclideanSpace ℝ (Fin 2)) :
    (illCondPlanarOp ε).tikhonovMinimizer hρ b_δ v =
      !₂[(b_δ 0 + ρ * v 0) / (1 + ρ), (ε * b_δ 1 + ρ * v 1) / (ε ^ 2 + ρ)] := by
  symm
  refine (illCondPlanarOp ε).eq_tikhonovMinimizer_of_normal_eq hρ ?_
  rw [adjoint_illCondPlanarOp]
  have hd1 : (1 : ℝ) + ρ ≠ 0 := by linarith
  have hd2 : ε ^ 2 + ρ ≠ 0 := by positivity
  ext i
  fin_cases i
  · change ((illCondPlanarOp ε) ((illCondPlanarOp ε)
        !₂[(b_δ 0 + ρ * v 0) / (1 + ρ), (ε * b_δ 1 + ρ * v 1) / (ε ^ 2 + ρ)]) +
        ρ • !₂[(b_δ 0 + ρ * v 0) / (1 + ρ), (ε * b_δ 1 + ρ * v 1) / (ε ^ 2 + ρ)]) 0 =
      ((illCondPlanarOp ε) b_δ + ρ • v) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, illCondPlanarOp_apply, ↓reduceIte,
      Matrix.cons_val_zero]
    field_simp [hd1]
  · change ((illCondPlanarOp ε) ((illCondPlanarOp ε)
        !₂[(b_δ 0 + ρ * v 0) / (1 + ρ), (ε * b_δ 1 + ρ * v 1) / (ε ^ 2 + ρ)]) +
        ρ • !₂[(b_δ 0 + ρ * v 0) / (1 + ρ), (ε * b_δ 1 + ρ * v 1) / (ε ^ 2 + ρ)]) 1 =
      ((illCondPlanarOp ε) b_δ + ρ • v) 1
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, illCondPlanarOp_apply, h10,
      ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hd2]

/-- Planar discrete gradient preconditioning operator `L (x₀, x₁) = (x₁ - x₀, 0)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def planarGradOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1 - EuclideanSpace.single 0 1)

theorem planarGradOp_def :
    planarGradOp =
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1 - EuclideanSpace.single 0 1) := by rfl

@[simp, grind =] theorem planarGradOp_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarGradOp x i = if i = 0 then x 1 - x 0 else 0 := by
  rw [planarGradOp_def, InnerProductSpace.rankOne_apply, inner_sub_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  fin_cases i <;> simp

/-- Non-injectivity of `planarGradOp` along constant vectors (`ker planarGradOp ≠ ⊥`) coupled with
joint coercivity `IsJointlyCoercive ContinuousLinearMap.fstProjFinTwo planarGradOp` alongside the
non-injective projection `fstProjFinTwo`. -/
theorem isJointlyCoercive_fstProjFinTwo_planarGradOp :
    ¬ Function.Injective ContinuousLinearMap.fstProjFinTwo ∧
      ¬ Function.Injective planarGradOp ∧
      IsJointlyCoercive ContinuousLinearMap.fstProjFinTwo planarGradOp := by
  refine ⟨?_, ?_, (ker_inf_ker_eq_bot_iff_isJointlyCoercive _ _).mp ?_⟩
  · intro hinj
    have hEq : ContinuousLinearMap.fstProjFinTwo !₂[0, 1] =
        ContinuousLinearMap.fstProjFinTwo !₂[0, 0] := by
      ext i; fin_cases i <;> simp
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) (hinj hEq)
    norm_num at this
  · intro hinj
    have hEq : planarGradOp !₂[1, 1] = planarGradOp !₂[0, 0] := by
      ext i; fin_cases i <;> simp
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) (hinj hEq)
    norm_num at this
  · rw [eq_bot_iff]
    intro u ⟨huA, huL⟩
    rw [Submodule.mem_bot]
    have h0 : ContinuousLinearMap.fstProjFinTwo u 0 = 0 := by
      have : ContinuousLinearMap.fstProjFinTwo u = 0 := huA
      rw [this]; simp
    have h1 : planarGradOp u 0 = 0 := by
      have : planarGradOp u = 0 := huL
      rw [this]; simp
    simp only [ContinuousLinearMap.fstProjFinTwo_apply, ↓reduceIte, planarGradOp_apply] at h0 h1
    ext i; fin_cases i
    · exact h0
    · change u 1 = 0; linarith

/-- **Joint ill-conditioned PnP benchmark witness:** on `EuclideanSpace ℝ (Fin 2)` with the
ill-conditioned forward operator `A = illCondPlanarOp (1 / 10)` (condition number `10`), true signal
`x_hat = !₂[1, 1]`, noisy data `b_δ = !₂[1, 3 / 10]` (where naive unregularized inversion `x_dag =
!₂[1, 3]` amplifies small-singular-value noise to squared error `4`), and a `1 / 2`-contractive
denoiser family `H_fam σ u = (1 + σ)⁻¹ • u`:
1. **Semi-convergence / early stopping:** `1`-step `fbsPnpIter` strictly beats both naive inversion
   `x_dag` and the zero baseline;
2. **Strong-denoiser attenuation:** at `z = !₂[1 / 2, 1]`, an unattenuated strong denoiser step
   `fbsPnpDir` fails `IsDescentDir`, while `relaxedFbsPnpDir` with `α = 1 / 10` strictly restores
   `IsDescentDir`;
3. **ADMM-PnP `ρ` sensitivity:** zero-initialized `1`-step ADMM-PnP at tuned `ρ = 1 / 10` achieves
   squared error `< 5 / 8` (`≪ 4`), and at large `ρ = 10`, un-updated `H_fam σ` vs scaled
   `scaledDenoiser H_fam σ ρ` produce distinct second-step iterates. -/
theorem exists_joint_illConditioned_pnp_benchmark :
    let A := illCondPlanarOp (1 / 10)
    let x_hat : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[1, 3 / 10]
    let x_dag : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]
    let H_fam : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun σ u ↦ (1 + σ)⁻¹ • u
    ‖A‖ = 1 ∧ (∀ u, (1 / 10 : ℝ) * ‖u‖ ≤ ‖A u‖) ∧
      A x_dag = b_δ ∧ ‖x_dag - x_hat‖ ^ 2 = 4 ∧
      LipschitzWith (1 / 2) (H_fam 1) ∧
      (let z₁ := fbsPnpIter (lsGrad A b_δ) (fun _ ↦ H_fam 1) (fun _ ↦ 1) 0 1
       ‖z₁ - x_hat‖ ^ 2 < ‖(0 : EuclideanSpace ℝ (Fin 2)) - x_hat‖ ^ 2 ∧
         ‖z₁ - x_hat‖ ^ 2 < ‖x_dag - x_hat‖ ^ 2) ∧
      (let z : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1]
       ¬ IsDescentDir (lsGrad A b_δ) z (fbsPnpDir (lsGrad A b_δ) (H_fam 9) (1 / 2) z) ∧
         IsDescentDir (lsGrad A b_δ) z
           (relaxedFbsPnpDir (lsGrad A b_δ) (H_fam 9) (1 / 2) (1 / 10) z)) ∧
      (∀ (hρ_tune : (0 : ℝ) < 1 / 10) (hρ_large : (0 : ℝ) < 10),
        ‖admmPnpX A b_δ hρ_tune (fun _ ↦ H_fam 1) (0, 0, 0) 1 - x_hat‖ ^ 2 < 5 / 8 ∧
          admmPnpX A b_δ hρ_large (fun _ ↦ H_fam 1) (0, 0, 0) 2 ≠
            admmPnpX A b_δ hρ_large (fun _ ↦ scaledDenoiser H_fam 1 10) (0, 0, 0) 2) := by
  intro A x_hat b_δ x_dag H_fam
  have hAnorm : ‖A‖ = 1 := opNorm_illCondPlanarOp (by norm_num) (by norm_num)
  have hAbelow : ∀ u, (1 / 10 : ℝ) * ‖u‖ ≤ ‖A u‖ :=
    norm_illCondPlanarOp_ge (by norm_num) (by norm_num)
  have hAx_dag : A x_dag = b_δ := by
    ext i; fin_cases i <;> simp [A, x_dag, b_δ, illCondPlanarOp_apply]; norm_num
  have herr_dag : ‖x_dag - x_hat‖ ^ 2 = 4 := by
    rw [norm_sq_finTwo]; simp [x_dag, x_hat]; norm_num
  have hLip : LipschitzWith (1 / 2) (H_fam 1) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [H_fam, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm,
      ← smul_sub, norm_smul]
    norm_num
  have hgrad0 : lsGrad A b_δ 0 = !₂[-1, -3 / 100] := by
    rw [lsGrad_apply, map_zero, zero_sub, map_neg, adjoint_illCondPlanarOp]
    ext i; fin_cases i <;> simp [b_δ, illCondPlanarOp_apply]; norm_num
  refine ⟨hAnorm, hAbelow, hAx_dag, herr_dag, hLip, ?_, ?_, ?_⟩
  · dsimp only
    rw [fbsPnpIter_succ, fbsPnpIter_zero, fbsPnpStep_apply, hgrad0, one_smul, zero_sub]
    have hz1 : H_fam 1 (-!₂[(-1 : ℝ), -3 / 100]) = !₂[1 / 2, 3 / 200] := by
      ext i; fin_cases i <;> simp [H_fam] <;> norm_num
    rw [hz1, norm_sq_finTwo, norm_sq_finTwo, herr_dag]
    simp [x_hat]; norm_num
  · set z : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1]
    have hgz : lsGrad A b_δ z = !₂[-1 / 2, -1 / 50] := by
      rw [lsGrad_apply, adjoint_illCondPlanarOp]
      ext i; fin_cases i <;> simp [A, b_δ, z, illCondPlanarOp_apply] <;> norm_num
    have hprox : fbsPnpDir (lsGrad A b_δ) (H_fam 9) (1 / 2) z = !₂[-17 / 40, -899 / 1000] := by
      rw [fbsPnpDir_apply, fbsPnpStep_apply, hgz]
      ext i; fin_cases i <;> simp [H_fam, z] <;> norm_num
    have hnot_desc : ¬ IsDescentDir (lsGrad A b_δ) z
        (fbsPnpDir (lsGrad A b_δ) (H_fam 9) (1 / 2) z) := by
      rw [isDescentDir_iff, hprox, hgz, inner_finTwo]; norm_num
    refine ⟨hnot_desc, ?_⟩
    refine (isDescentDir_relaxedFbsPnpDir_of_lt (lsGrad A b_δ) (H_fam 9) (by norm_num)
      (by norm_num) ?_).2.2.2
    rw [attenuationRatio_apply, fbsPnpDataStep_apply]
    have heq : H_fam 9 (z - (1 / 2 : ℝ) • lsGrad A b_δ z) -
        (z - (1 / 2 : ℝ) • lsGrad A b_δ z) = !₂[-27 / 40, -909 / 1000] := by
      rw [hgz]; ext i; fin_cases i <;> simp [H_fam, z] <;> norm_num
    have hstep_pos : 0 < ‖H_fam 9 (z - (1 / 2 : ℝ) • lsGrad A b_δ z) -
        (z - (1 / 2 : ℝ) • lsGrad A b_δ z)‖ := by
      have hsq : 0 < ‖H_fam 9 (z - (1 / 2 : ℝ) • lsGrad A b_δ z) -
          (z - (1 / 2 : ℝ) • lsGrad A b_δ z)‖ ^ 2 := by
        rw [heq, norm_sq_finTwo]; norm_num
      nlinarith [norm_nonneg (H_fam 9 (z - (1 / 2 : ℝ) • lsGrad A b_δ z) -
        (z - (1 / 2 : ℝ) • lsGrad A b_δ z))]
    have hstep_lt : ‖H_fam 9 (z - (1 / 2 : ℝ) • lsGrad A b_δ z) -
        (z - (1 / 2 : ℝ) • lsGrad A b_δ z)‖ < 3 / 2 := by
      have hsq : ‖H_fam 9 (z - (1 / 2 : ℝ) • lsGrad A b_δ z) -
          (z - (1 / 2 : ℝ) • lsGrad A b_δ z)‖ ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [heq, norm_sq_finTwo]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hgrad_gt : (1 / 4 : ℝ) < ‖-(1 / 2 : ℝ) • lsGrad A b_δ z‖ := by
      rw [neg_smul, norm_neg, norm_smul]
      have hsq : (1 / 2 : ℝ) ^ 2 < ‖lsGrad A b_δ z‖ ^ 2 := by
        rw [hgz, norm_sq_finTwo]; norm_num
      have hgt : (1 / 2 : ℝ) < ‖lsGrad A b_δ z‖ :=
        lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
      norm_num at *; linarith
    rw [lt_div_iff₀ hstep_pos]
    linarith
  · intro hρ_tune hρ_large
    refine ⟨?_, ?_⟩
    · rw [admmPnpX_succ, admmPnpZ_zero, admmPnpU_zero, sub_self,
        tikhonovMinimizer_illCondPlanarOp_apply hρ_tune]
      have hvec : !₂[(b_δ 0 + 1 / 10 * (0 : EuclideanSpace ℝ (Fin 2)) 0) / (1 + 1 / 10),
            (1 / 10 * b_δ 1 + 1 / 10 * (0 : EuclideanSpace ℝ (Fin 2)) 1) /
              ((1 / 10) ^ 2 + 1 / 10)] =
          !₂[10 / 11, 3 / 11] := by
        ext i; fin_cases i <;> simp [b_δ] <;> norm_num
      rw [hvec, norm_sq_finTwo]
      simp [x_hat]; norm_num
    · intro heq
      have hx1 : admmPnpX A b_δ hρ_large (fun _ ↦ H_fam 1) (0, 0, 0) 1 =
          !₂[1 / 11, 3 / 1001] := by
        rw [admmPnpX_succ, admmPnpZ_zero, admmPnpU_zero, sub_self,
          tikhonovMinimizer_illCondPlanarOp_apply hρ_large]
        ext i; fin_cases i <;> simp [b_δ] <;> norm_num
      have hx1' : admmPnpX A b_δ hρ_large (fun _ ↦ scaledDenoiser H_fam 1 10) (0, 0, 0) 1 =
          !₂[1 / 11, 3 / 1001] := by
        rw [admmPnpX_succ, admmPnpZ_zero, admmPnpU_zero, sub_self,
          tikhonovMinimizer_illCondPlanarOp_apply hρ_large]
        ext i; fin_cases i <;> simp [b_δ] <;> norm_num
      have h0_lhs : admmPnpX A b_δ hρ_large (fun _ ↦ H_fam 1) (0, 0, 0) 2 0 =
          ((1 : ℝ) + 10 * (1 / 2 * (1 / 11) - (1 / 11 - 1 / 2 * (1 / 11)))) / 11 := by
        rw [admmPnpX_succ, admmPnpU_succ, admmPnpZ_succ, admmPnpU_zero, hx1, zero_add, add_zero,
          tikhonovMinimizer_illCondPlanarOp_apply hρ_large]
        simp [H_fam, b_δ]; norm_num
      have h0_rhs : admmPnpX A b_δ hρ_large (fun _ ↦ scaledDenoiser H_fam 1 10) (0, 0, 0) 2 0 =
          ((1 : ℝ) + 10 * ((10 / 11 : ℝ) * (1 / 11) - (1 / 11 - (10 / 11 : ℝ) * (1 / 11)))) /
            11 := by
        rw [admmPnpX_succ, admmPnpU_succ, admmPnpZ_succ, admmPnpU_zero, hx1', zero_add, add_zero,
          tikhonovMinimizer_illCondPlanarOp_apply hρ_large]
        simp [scaledDenoiser_apply, H_fam, b_δ]; norm_num
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      rw [h0_lhs, h0_rhs] at h0
      norm_num at h0

end IllConditionedBenchmark

end Papers.arxiv_2106_07795
