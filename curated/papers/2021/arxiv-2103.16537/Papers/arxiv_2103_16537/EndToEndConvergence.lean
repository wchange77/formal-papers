module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs
public import Papers.arxiv_2103_16537.SRVTPreShape
public import Papers.arxiv_2103_16537.OptimalReparamExistence
public import Papers.arxiv_2103_16537.ValueFunctionPaths
public import Papers.arxiv_2103_16537.ValueFunctionProperties
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu
public import Papers.arxiv_2103_16537.SchemeFrameworkQuad
public import Papers.arxiv_2103_16537.ProposedSchemesPart1
public import Papers.arxiv_2103_16537.SchemeConvergenceQuad
public import Papers.arxiv_2103_16537.FDApprox
public import Papers.arxiv_2103_16537.DdpSchemeConvergence
public import Papers.arxiv_2103_16537.PerturbedForcingDu
public import Papers.arxiv_2103_16537.PerturbedForcingQuad

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Non-Causal Counterexample, Finite-Difference Consistency, and End-to-End Shape Distance

Explicit non-causal `IsValidInterpFamily` witness refuting the paper's $B_{Ch}^-(x)$ and
finite-$N$ DAG existence claim (`chapters/dphjb.tex:79-83,114-133`), uniform grid bounds and
local uniform convergence of backward finite-difference forcing `fdForcing`, positive scaling of
`valueFunction`, and end-to-end geodesic distance convergence $\arccos(u_N(1, 1)) \to
\mathrm{dist}^{\mathcal{S}}([c_1], [c_2])$ for exact and finite-difference SRVT forcings across all
convergent schemes ($U_1, U_\infty, V_1, V_\infty$, and `(DDP)`).

## Main declarations

* `Papers.arxiv_2103_16537.futMixInterp`, `futMixInterp_isValidInterpFamily`,
  `futMixInterp_exceeds_causal_max_and_no_solution_N1`: erratum counterexample showing non-causal
  `IsValidInterpFamily` violates the claimed `max_{B^-_{Ch}(x)} u` bound and finite-$N$ DAG
  existence.
* `Papers.arxiv_2103_16537.fdForcing_bounds_on_gridInterior`,
  `fdForcing_loc_unif_of_isC1Immersion`, `valueFunction_smul`: uniform grid bounds and local
  uniform convergence of `fdForcing` for $C^1$ immersions, and positive scaling of `valueFunction`.
* `Papers.arxiv_2103_16537.duScheme_arccos_tendsto_shapeDistCurves`,
  `duSqScheme_quadInterp_arccos_tendsto_shapeDistCurves`,
  `ddpScheme_arccos_tendsto_shapeDistCurves`, `duScheme_fdForcing_convergesOnGrid`,
  `duSqScheme_quadInterp_fdForcing_convergesOnGrid`, `ddpScheme_fdForcing_convergesOnGrid`,
  `duScheme_fdForcing_arccos_tendsto_shapeDistCurves_of_unitLength`,
  `duSqScheme_quadInterp_fdForcing_arccos_tendsto_shapeDistCurves_of_unitLength`,
  `ddpScheme_fdForcing_arccos_tendsto_shapeDistCurves_of_unitLength`: end-to-end geodesic
  distance convergence for exact and finite-difference SRVT approximations.

## Source correspondence & formalization notes

* `chapters/dphjb.tex`: Section 4.1 (`\label{asm:g}`, lines 71–133), Section 5.
* `chapters/appendix.tex`: Appendix A (`\label{sec:appf}`, lines 4–41).
* `chapters/experiments.tex`: Section 7.3 (`\arccos u_h(\bm 1)` convergence, lines 115–123).
* `Papers/arxiv_2103_16537/README.md#formalization-notes`: non-causal `asm:g` vs. `B^-_{Ch}(x)` and
  DAG solvability.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal

private lemma vec2_one_one_mem_grid01_ee {N : ℕ} (hN : 1 ≤ N) :
    vec2 1 1 ∈ grid01 N := by
  refine mem_grid01_iff.mpr ⟨N, N, le_rfl, le_rfl, ?_⟩
  rw [mul_gridStep_self hN]

/-! ### Section 1: Non-Causal `IsValidInterpFamily` Erratum Counterexample -/

/-- Non-causal interpolation family mixing `linCellInterp` with the forward grid neighbour
`vec2 (min 1 (x 0 + h)) (x 1)`: satisfies every condition of `IsValidInterpFamily` on $A_1(1)$,
yet violates causality and finite-$N$ DAG solvability (`chapters/dphjb.tex:79-83,114-133`). -/
def futMixInterp : InterpFamily := fun N x α u ↦
  (1 - gridStep N) * linCellInterp N x α u +
    gridStep N * u (vec2 (min 1 (x 0 + gridStep N)) (x 1))

/-- Definitional unfolding of `futMixInterp`. -/
theorem futMixInterp_def :
    futMixInterp = fun N x α u ↦
      (1 - gridStep N) * linCellInterp N x α u +
        gridStep N * u (vec2 (min 1 (x 0 + gridStep N)) (x 1)) := by rfl

@[simp] theorem futMixInterp_apply (N : ℕ) (x α : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    futMixInterp N x α u =
      (1 - gridStep N) * linCellInterp N x α u +
        gridStep N * u (vec2 (min 1 (x 0 + gridStep N)) (x 1)) := by rfl

private lemma gridStep_le_one_ee {N : ℕ} (hN : 1 ≤ N) : gridStep N ≤ 1 := by
  rw [gridStep_def]; exact div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg N)

private lemma futPt_mem_grid01_and_dist {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridInterior N) :
    let y := vec2 (min 1 (x 0 + gridStep N)) (x 1)
    y ∈ grid01 N ∧ y ∈ box01 ∧ dist y x ≤ gridStep N := by
  rcases mem_gridInterior_iff.mp hx with ⟨i, j, _, hiN, _, hjN, rfl⟩
  set h := gridStep N
  have hh := gridStep_pos hN
  have hmin_eq : min 1 (vec2 ((i : ℝ) * h) ((j : ℝ) * h) 0 + h) =
      ((min N (i + 1) : ℕ) : ℝ) * h := by
    simp only [vec2_zero_apply]
    have h1 : (1 : ℝ) = (N : ℝ) * h := (mul_gridStep_self hN).symm
    have h2 : (i : ℝ) * h + h = ((i + 1 : ℕ) : ℝ) * h := by push_cast; ring
    rw [h1, h2]
    rcases le_or_gt N (i + 1) with hm | hm
    · rw [min_eq_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hh.le),
        min_eq_left hm]
    · rw [min_eq_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) hh.le),
        min_eq_right hm.le]
  have hy_grid : vec2 (min 1 (vec2 ((i : ℝ) * h) ((j : ℝ) * h) 0 + h))
      (vec2 ((i : ℝ) * h) ((j : ℝ) * h) 1) ∈ grid01 N := by
    rw [hmin_eq, vec2_one_apply]
    exact mem_grid01_iff.mpr ⟨min N (i + 1), j, min_le_left _ _, hjN, rfl⟩
  refine ⟨hy_grid, grid01_subset_box01 N hy_grid, ?_⟩
  rw [dist_eq_norm, norm_eq_sqrt_fin2]
  simp only [PiLp.sub_apply, vec2_zero_apply, vec2_one_apply, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
  have hx0_le : (i : ℝ) * h ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hiN) hh.le).trans_eq (mul_gridStep_self hN)
  have hmin_ge : (i : ℝ) * h ≤ min 1 ((i : ℝ) * h + h) :=
    le_min hx0_le (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hmin_ge)]
  linarith [min_le_right (1 : ℝ) ((i : ℝ) * h + h)]

/-- `futMixInterp` satisfies all four axioms of `IsValidInterpFamily` on $A_1(1)$. -/
theorem futMixInterp_isValidInterpFamily :
    IsValidInterpFamily (lpDirectionSphere 1 1) futMixInterp := by
  have hlin := isCausalInterpFamily_iff.mp (linCellInterp_isCausalInterpFamily (r := 1) le_rfl)
  rw [isValidInterpFamily_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isMonotoneInterp_iff]; intro N hN x hx α hα u v huv
    have h1 := gridStep_nonneg N
    have h2 : 0 ≤ 1 - gridStep N := sub_nonneg.mpr (gridStep_le_one_ee hN)
    have hm_lin := (isMonotoneInterp_iff.mp hlin.1) N hN x hx α hα u v huv
    have hm_fut := huv _ (futPt_mem_grid01_and_dist hN hx).1
    rw [futMixInterp_apply, futMixInterp_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left hm_lin h2) (mul_le_mul_of_nonneg_left hm_fut h1)
  · rw [isLocalisedInterp_iff]
    obtain ⟨C, hC, hloc⟩ := isLocalisedInterp_iff.mp hlin.2.1.isLocalisedInterp
    refine ⟨max C 2, lt_max_of_lt_left hC, fun N hN x hx α hα u v huv ↦ ?_⟩
    have hloc_lin := hloc N hN x hx α hα u v fun y hy hdy ↦
      huv y hy (hdy.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (gridStep_nonneg N)))
    have hfut := futPt_mem_grid01_and_dist hN hx
    have hfut_d : dist (vec2 (min 1 (x 0 + gridStep N)) (x 1)) x <
        max C 2 * gridStep N :=
      hfut.2.2.trans_lt (by
        have hh := gridStep_pos hN
        have h2 : (2 : ℝ) ≤ max C 2 := le_max_right _ _
        nlinarith)
    rw [futMixInterp_apply, futMixInterp_apply, hloc_lin, huv _ hfut.1 hfut_d]
  · rw [isConstPreservingInterp_iff]; intro N hN x hx α hα c
    rw [futMixInterp_apply, isConstPreservingInterp_iff.mp hlin.2.2.1 N hN x hx α hα c]
    ring
  · rw [isSuperlinearInterp_iff]; intro ψ hψ L hL
    obtain ⟨ω₀, hω₀_m, hω₀_bd⟩ := isSuperlinearInterp_iff.mp hlin.2.2.2 ψ hψ L hL
    have hcb : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) :=
      isCompact_closedBall _ _
    obtain ⟨M₀, hM₀⟩ :=
      hcb.exists_bound_of_continuousOn (hψ.continuous_gradient (by simp)).continuousOn
    set M_g := max M₀ 0
    have hM_g : 0 ≤ M_g := le_max_right M₀ 0
    have hbox_sub3 : box01 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := fun z hz ↦ by
      rw [mem_box01_iff] at hz
      rw [Metric.mem_closedBall, dist_zero_right, norm_eq_sqrt_fin2]
      exact (Real.sqrt_le_sqrt (by nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2])).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hlip_ψ : ∀ z w : EuclideanSpace ℝ (Fin 2), z ∈ box01 → w ∈ box01 →
        |ψ z - ψ w| ≤ M_g * ‖z - w‖ := fun z w hz hw ↦ by
      have hconv_cb := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3
      have hmvt := hconv_cb.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hψ.differentiable (by simp) y).hasGradientAt.hasFDerivAt.differentiableAt)
        (fun y hy ↦ by
          have hg := hasGradientAt_iff_hasFDerivAt.mp (hψ.differentiable (by simp) y).hasGradientAt
          rw [hg.fderiv, LinearIsometryEquiv.norm_map]
          exact (hM₀ y hy).trans (le_max_left M₀ 0))
        (hbox_sub3 hw) (hbox_sub3 hz)
      rwa [Real.norm_eq_abs] at hmvt
    refine ⟨fun h ↦ ω₀ h + 3 * M_g * h, isModulusOfContinuity_iff.mpr ?_,
        fun N hN x hx α hα ξ hξ ↦ ?_⟩
    · have hm0 := isModulusOfContinuity_iff.mp hω₀_m
      refine ⟨fun h hh ↦ add_nonneg (hm0.1 h hh) (by positivity),
        fun _ ha _ hb hab ↦ add_le_add (hm0.2.1 ha hb hab) (by nlinarith), ?_⟩
      have htend : Tendsto (fun h : ℝ ↦ ω₀ h + 3 * M_g * h) (𝓝[>] 0) (𝓝 (0 + 3 * M_g * 0)) :=
        hm0.2.2.add (((continuous_const.mul continuous_id).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds)
      simpa using htend
    · have hh := gridStep_pos hN
      have hh1 := gridStep_le_one_ee hN
      set h := gridStep N
      set y := vec2 (min 1 (x 0 + h)) (x 1)
      have hfut := futPt_mem_grid01_and_dist hN hx
      obtain ⟨ha0, ha0', ha1, ha1', _⟩ := lpDirectionSphere_bounds le_rfl hα
      have hy0_box : x - h • α ∈ box01 := by
        rw [mem_box01_iff]
        rcases mem_gridInterior_iff.mp hx with ⟨i, j, hi1, hiN, hj1, hjN, rfl⟩
        have hi1r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        have hiN_r : (i : ℝ) * h ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hiN) hh.le).trans_eq
            (mul_gridStep_self hN)
        have hjN_r : (j : ℝ) * h ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hh.le).trans_eq
            (mul_gridStep_self hN)
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero_apply, vec2_one_apply]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      have hα_norm : ‖α‖ ≤ 2 := by
        rw [norm_eq_sqrt_fin2]
        exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by norm_num))
      have hdist_y : ‖y - (x - h • α)‖ ≤ 3 * h := by
        calc ‖y - (x - h • α)‖ = ‖(y - x) + h • α‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖h • α‖ := norm_add_le _ _
          _ ≤ h + h * ‖α‖ := by
              rw [norm_smul, Real.norm_of_nonneg hh.le]; exact add_le_add hfut.2.2 le_rfl
          _ ≤ h + h * 2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hα_norm hh.le)
          _ = 3 * h := by ring
      have hψ_diff : |ψ y - ψ (x - h • α)| ≤ 3 * M_g * h :=
        (hlip_ψ y (x - h • α) hfut.2.1 hy0_box).trans
          ((mul_le_mul_of_nonneg_left hdist_y hM_g).trans_eq (by ring))
      have hlin_err := hω₀_bd N hN x hx α hα ξ hξ
      set Lval := linCellInterp N x α fun z ↦ ψ z + ξ
      have hsplit : (futMixInterp N x α (fun z ↦ ψ z + ξ) - ψ (x - h • α) - ξ) / h =
          (1 - h) * ((Lval - ψ (x - h • α) - ξ) / h) + (ψ y - ψ (x - h • α)) := by
        rw [futMixInterp_apply]; dsimp only [y]
        change ((1 - gridStep N) * Lval + gridStep N * (ψ y + ξ) - ψ (x - h • α) - ξ) / h = _
        have hgh : gridStep N = h := rfl
        rw [hgh]
        field_simp [hh.ne']; ring
      rw [hsplit]
      have h1h_abs : |1 - h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(1 - h) * ((Lval - ψ (x - h • α) - ξ) / h) + (ψ y - ψ (x - h • α))|
          ≤ |1 - h| * |(Lval - ψ (x - h • α) - ξ) / h| + |ψ y - ψ (x - h • α)| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 * ω₀ h + 3 * M_g * h :=
            add_le_add (mul_le_mul h1h_abs hlin_err (abs_nonneg _) zero_le_one) hψ_diff
        _ = ω₀ h + 3 * M_g * h := by ring

/-- Erratum witness refuting the `B^-_{Ch}(x)` bound and finite-$N$ DAG existence claimed in
`chapters/dphjb.tex:116-133`: `futMixInterp` satisfies `IsValidInterpFamily` on $A_1(1)$, yet at
$N = 2$ exceeds `sup` over the causal past by $1/2$, and at $N = 1$ admits no grid solution for
$f \equiv 1$. -/
theorem futMixInterp_exceeds_causal_max_and_no_solution_N1 :
    IsValidInterpFamily (lpDirectionSphere 1 1) futMixInterp ∧
    (let x := vec2 (1 / 2 : ℝ) (1 / 2)
     let α := vec2 (1 : ℝ) 0
     let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if z = vec2 1 (1 / 2) then 1 else 0
     x ∈ gridInterior 2 ∧ α ∈ lpDirectionSphere 1 1 ∧
       (∀ y ∈ grid01 2, CoordLe y x → u y = 0) ∧
       futMixInterp 2 x α u = 1 / 2) ∧
    (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution (lpDirectionSphere 1 1) (fun _ ↦ 1) futMixInterp 1 u) := by
  refine ⟨futMixInterp_isValidInterpFamily, ?_, ?_⟩
  · intro x α u
    have hx_int : x ∈ gridInterior 2 :=
      mem_gridInterior_iff.mpr ⟨1, 1, le_rfl, by omega, le_rfl, by omega, by
        ext i; fin_cases i <;> simp [x, gridStep_def]⟩
    have hα_mem : α ∈ lpDirectionSphere 1 1 := by
      rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      simp [α]
    have hpast0 : ∀ y ∈ grid01 2, CoordLe y x → u y = 0 := fun y _ hle ↦ by
      have hy0 := (coordLe_iff.mp hle).1
      have hne : y ≠ vec2 1 (1 / 2) := fun heq ↦ by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
        simp only [vec2_zero_apply] at this
        have hx0 : x 0 = 1 / 2 := by simp [x]
        linarith
      dsimp only [u]; split_ifs with heq
      · exact absurd heq hne
      · rfl
    have hval : futMixInterp 2 x α u = 1 / 2 := by
      have hh2 : gridStep 2 = 1 / 2 := by rw [gridStep_def]; norm_num
      have hfut : vec2 (min 1 (x 0 + gridStep 2)) (x 1) = vec2 1 (1 / 2) := by
        ext i; fin_cases i <;> simp [x, hh2]; norm_num
      have hc00 : x - vec2 (gridStep 2) (gridStep 2) ∈ grid01 2 :=
        mem_grid01_iff.mpr ⟨0, 0, by omega, by omega, by
          ext i; fin_cases i <;> simp [x, hh2]⟩
      have hc01 : x - vec2 (gridStep 2) 0 ∈ grid01 2 :=
        mem_grid01_iff.mpr ⟨0, 1, by omega, by omega, by
          ext i; fin_cases i <;> simp [x, hh2]⟩
      have hc10 : x - vec2 0 (gridStep 2) ∈ grid01 2 :=
        mem_grid01_iff.mpr ⟨1, 0, by omega, by omega, by
          ext i; fin_cases i <;> simp [x, hh2]⟩
      have hle00 : CoordLe (x - vec2 (gridStep 2) (gridStep 2)) x :=
        coordLe_iff.mpr ⟨by simp [x, hh2], by simp [x, hh2]⟩
      have hle01 : CoordLe (x - vec2 (gridStep 2) 0) x :=
        coordLe_iff.mpr ⟨by simp [x, hh2], by simp⟩
      have hle10 : CoordLe (x - vec2 0 (gridStep 2)) x :=
        coordLe_iff.mpr ⟨by simp, by simp [x, hh2]⟩
      rw [futMixInterp_apply, linCellInterp_apply, hfut, hpast0 _ hc00 hle00,
        hpast0 _ hc10 hle10, hpast0 _ hc01 hle01, hh2]
      simp [u]
    exact ⟨hx_int, hα_mem, hpast0, hval⟩
  · rintro ⟨u, hsol⟩
    have hx1 : vec2 (1 : ℝ) 1 ∈ gridInterior 1 :=
      mem_gridInterior_iff.mpr ⟨1, 1, le_rfl, le_rfl, le_rfl, le_rfl, by simp [gridStep_def]⟩
    have heq := (isDuSchemeSolution_iff.mp hsol).2 _ hx1
    have hh1 : gridStep 1 = 1 := by simp [gridStep_def]
    have hα_half : vec2 (1 / 2 : ℝ) (1 / 2) ∈ lpDirectionSphere 1 1 := by
      rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      simp; norm_num
    have hvalid := isValidInterpFamily_iff.mp futMixInterp_isValidInterpFamily
    have hle := le_csSup (duSchemeRhs_bddAbove (isCompactDirectionSet_lpDirectionSphere le_rfl)
      hvalid.1 hvalid.2.2.1 (fun _ ↦ 1) le_rfl hx1 u)
      ⟨vec2 (1 / 2) (1 / 2), hα_half, rfl⟩
    rw [duSchemeRhs_def] at heq
    dsimp only at heq hle
    rw [← heq, futMixInterp_apply, hh1] at hle
    have hfut1 : vec2 (min 1 (vec2 (1 : ℝ) 1 0 + 1)) (vec2 (1 : ℝ) 1 1) = vec2 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hfut1] at hle
    have hsq : Real.sqrt (vec2 (1 / 2 : ℝ) (1 / 2) 0 * vec2 (1 / 2 : ℝ) (1 / 2) 1) = 1 / 2 := by
      simp only [vec2_zero_apply, vec2_one_apply]
      rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq] at hle
    linarith

/-! ### Section 2: Uniform Bounds and Consistency of `fdForcing`, Scaling, and Shape Distance -/

private lemma norm_fdSrvt_le_of_isC1Immersion {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) {M_v : ℝ} (_hM_v : 0 ≤ M_v)
    (hbd : ∀ t ∈ unitInterval01, ‖derivWithin c unitInterval01 t‖ ≤ M_v)
    {h t : ℝ} (hh : 0 < h) (ht : t ∈ unitInterval01) (hth : t - h ∈ unitInterval01) :
    ‖fdSrvt c h t‖ ≤ Real.sqrt M_v := by
  have hc_cont := continuousOn_derivWithin_of_isC1Immersion hc
  have h1 := integral_derivWithin_unitInterval01_eq_sub (isC1Immersion_iff.mp hc).1 ht
  have h2 := integral_derivWithin_unitInterval01_eq_sub (isC1Immersion_iff.mp hc).1 hth
  have hsub1 : uIcc 0 (t - h) ⊆ unitInterval01 := by
    rw [uIcc_of_le (mem_unitInterval01_iff.mp hth).1, unitInterval01_def]
    exact Icc_subset_Icc_right (mem_unitInterval01_iff.mp hth).2
  have hsub2 : uIcc (t - h) t ⊆ unitInterval01 := by
    rw [uIcc_of_le (by linarith), unitInterval01_def]
    exact Icc_subset_Icc (mem_unitInterval01_iff.mp hth).1 (mem_unitInterval01_iff.mp ht).2
  have hi2 : IntervalIntegrable (derivWithin c unitInterval01) volume (t - h) t :=
    (hc_cont.mono hsub2).intervalIntegrable
  have hc_int : c t - c (t - h) = ∫ s in (t - h)..t, derivWithin c unitInterval01 s := by
    have hsub := eq_sub_of_add_eq'
      (intervalIntegral.integral_add_adjacent_intervals (hc_cont.mono hsub1).intervalIntegrable hi2)
    rw [h1, h2] at hsub; rw [hsub]; abel
  have hdiff_le : ‖c t - c (t - h)‖ ≤ M_v * h := by
    rw [hc_int]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - h) (b := t)
      (C := M_v) fun s hs ↦ by
        rw [uIoc_of_le (by linarith)] at hs
        exact hbd s (mem_unitInterval01_iff.mpr
          ⟨(mem_unitInterval01_iff.mp hth).1.trans hs.1.le,
            hs.2.trans (mem_unitInterval01_iff.mp ht).2⟩)
    rw [show t - (t - h) = h by ring, abs_of_pos hh] at hle
    exact hle
  rw [fdSrvt_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  set r := ‖c t - c (t - h)‖
  by_cases hr : r = 0
  · rw [hr, mul_zero]; exact Real.sqrt_nonneg _
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    have hsq : ((Real.sqrt (h * r))⁻¹ * r) ^ 2 ≤ M_v := by
      have hhr_pos : 0 < h * r := mul_pos hh hr_pos
      rw [mul_pow, inv_pow, Real.sq_sqrt hhr_pos.le]
      rw [show (h * r)⁻¹ * r ^ 2 = r / h by field_simp [hh.ne', hr_pos.ne']]
      exact (div_le_iff₀ hh).mpr hdiff_le
    exact (Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt (h * r))⁻¹ * r)).symm.trans_le
      (Real.sqrt_le_sqrt hsq)

/-- Uniform non-negativity and upper boundedness of `fdForcing c₁ c₂ (gridStep N)` on
`gridInterior N` across all `N ≥ 1` for arbitrary $C^1$ immersions $c_1, c_2$. -/
theorem fdForcing_bounds_on_gridInterior {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    ∃ M_f ≥ 0, ∀ N ≥ 1, ∀ y ∈ gridInterior N,
      0 ≤ fdForcing c₁ c₂ (gridStep N) y ∧ fdForcing c₁ c₂ (gridStep N) y ≤ M_f := by
  have h01_comp : IsCompact unitInterval01 := unitInterval01_def ▸ isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := h01_comp.exists_bound_of_continuousOn
    (continuousOn_derivWithin_of_isC1Immersion hc₁)
  obtain ⟨M₂, hM₂⟩ := h01_comp.exists_bound_of_continuousOn
    (continuousOn_derivWithin_of_isC1Immersion hc₂)
  set M₁' := max M₁ 0; set M₂' := max M₂ 0
  have hM₁_nn : 0 ≤ M₁' := le_max_right M₁ 0
  have hM₂_nn : 0 ≤ M₂' := le_max_right M₂ 0
  refine ⟨Real.sqrt M₁' * Real.sqrt M₂', by positivity, fun N hN y hy ↦ ?_⟩
  rcases mem_gridInterior_iff.mp hy with ⟨i, j, hi1, hiN, hj1, hjN, rfl⟩
  have hh := gridStep_pos hN
  have hy0_u : (i : ℝ) * gridStep N ∈ unitInterval01 :=
    mem_unitInterval01_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hiN) hh.le).trans_eq (mul_gridStep_self hN)⟩
  have hy1_u : (j : ℝ) * gridStep N ∈ unitInterval01 :=
    mem_unitInterval01_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hh.le).trans_eq (mul_gridStep_self hN)⟩
  have hy0h_u : (i : ℝ) * gridStep N - gridStep N ∈ unitInterval01 :=
    mem_unitInterval01_iff.mpr
      ⟨by have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
          nlinarith [hh.le],
       by linarith [(mem_unitInterval01_iff.mp hy0_u).2, hh.le]⟩
  have hy1h_u : (j : ℝ) * gridStep N - gridStep N ∈ unitInterval01 :=
    mem_unitInterval01_iff.mpr
      ⟨by have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          nlinarith [hh.le],
       by linarith [(mem_unitInterval01_iff.mp hy1_u).2, hh.le]⟩
  have hb1 := norm_fdSrvt_le_of_isC1Immersion hc₁ hM₁_nn
    (fun t ht ↦ (hM₁ t ht).trans (le_max_left M₁ 0)) hh hy0_u hy0h_u
  have hb2 := norm_fdSrvt_le_of_isC1Immersion hc₂ hM₂_nn
    (fun t ht ↦ (hM₂ t ht).trans (le_max_left M₂ 0)) hh hy1_u hy1h_u
  rw [fdForcing_apply, vec2_zero_apply, vec2_one_apply]
  exact ⟨le_max_right _ _, max_le ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hb1 hb2 (norm_nonneg _) (Real.sqrt_nonneg _)))) (by positivity)⟩

/-- Local uniform convergence on $(0, 1]^2$ of `fdForcing c₁ c₂ (gridStep N)` to
$\sqrt{\mathrm{Length}(c_1) \mathrm{Length}(c_2)}\, f_{c_1, c_2}$ as $N \to \infty$. -/
theorem fdForcing_loc_unif_of_isC1Immersion {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop, ∀ y ∈ gridInterior N,
      dist y x₀ < δ →
        |fdForcing c₁ c₂ (gridStep N) y -
          Real.sqrt (curveLength c₁ * curveLength c₂) * srvConvexForcing c₁ c₂ y| < ε := by
  intro x₀ hx₀
  have hx₀' := mem_hjbDomain_iff.mp hx₀
  set a := x₀ 0 / 2; set b := x₀ 1 / 2
  have ha : 0 < a := half_pos hx₀'.1.1
  have hb : 0 < b := half_pos hx₀'.2.1
  refine ⟨min a b, lt_min ha hb, fun ε hε ↦ ?_⟩
  obtain ⟨h₀, hh₀, hunif⟩ := uniform_fdForcing hc₁ hc₂ ha hb ε hε
  filter_upwards [eventually_ge_atTop 1, tendsto_gridStep_atTop.eventually (Iio_mem_nhds hh₀)]
    with N hN hhN y hy hdy
  have hy_dom := mem_hjbDomain_iff.mp (gridInterior_subset_hjbDomain hN hy)
  have hdy' : ‖y - x₀‖ < min a b := by rwa [← dist_eq_norm]
  have hy0_gt : a ≤ y 0 := by
    have h0 := (abs_apply_le_norm_fin2 (y - x₀) 0).trans_lt (hdy'.trans_le (min_le_left a b))
    have ha0 := (abs_lt.mp h0).1
    have hsub : (y - x₀) 0 = y 0 - x₀ 0 := rfl
    dsimp only [a] at ha0 ⊢; linarith
  have hy1_gt : b ≤ y 1 := by
    have h1 := (abs_apply_le_norm_fin2 (y - x₀) 1).trans_lt (hdy'.trans_le (min_le_right a b))
    have ha1 := (abs_lt.mp h1).1
    have hsub : (y - x₀) 1 = y 1 - x₀ 1 := rfl
    dsimp only [b] at ha1 ⊢; linarith
  exact hunif (gridStep N) ⟨gridStep_pos hN, hhN⟩ y ⟨hy0_gt, hy_dom.1.2⟩ ⟨hy1_gt, hy_dom.2.2⟩

/-- Positive scaling of the stationary value function: for $c \ge 0$ and continuous $f$ on
$[0, 1]^2$, `valueFunction (fun z ↦ c * f z) x = c * valueFunction f x`. -/
theorem valueFunction_smul {c : ℝ} (hc : 0 ≤ c) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) :
    valueFunction (fun z ↦ c * f z) x = c * valueFunction f x := by
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hcf : ContinuousOn (fun z ↦ c * f z) box01 := continuousOn_const.mul hf
  have hact_eq : ∀ φ : ℝ → EuclideanSpace ℝ (Fin 2),
      pathActionOn (fun z ↦ c * f z) 0 1 φ = c * pathActionOn f 0 1 φ := fun φ ↦ by
    rw [pathActionOn_def, pathActionOn_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [valueFunction_def, timeValueFunction_def, valueFunction_def, timeValueFunction_def]
  have hne := (admissiblePathTo_nonempty ht1 hx).image (pathActionOn f 0 1)
  have hne_c := (admissiblePathTo_nonempty ht1 hx).image (pathActionOn (fun z ↦ c * f z) 0 1)
  have hbdd := bddAbove_pathActionOn_admissiblePathTo hf ht1 hx
  have hbdd_c := bddAbove_pathActionOn_admissiblePathTo hcf ht1 hx
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_mul] at hcf hact_eq hne_c hbdd_c ⊢
    refine le_antisymm (csSup_le hne_c ?_) (le_csSup hbdd_c ?_)
    · rintro _ ⟨φ, _, rfl⟩; dsimp only; rw [hact_eq φ]
    · obtain ⟨_, ⟨φ, hφ, rfl⟩⟩ := hne
      exact ⟨φ, hφ, by dsimp only; rw [hact_eq φ]⟩
  · refine le_antisymm (csSup_le hne_c ?_) ?_
    · rintro _ ⟨φ, hφ, rfl⟩; rw [hact_eq φ]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨φ, hφ, rfl⟩) hc
    · rw [mul_comm, ← le_div_iff₀ hc_pos]
      refine csSup_le hne ?_
      rintro _ ⟨φ, hφ, rfl⟩
      rw [le_div_iff₀ hc_pos, mul_comm, ← hact_eq φ]
      exact le_csSup hbdd_c ⟨φ, hφ, rfl⟩

/-! ### Section 3: End-to-End Geodesic Distance Convergence -/

private lemma arccos_tendsto_shapeDist_of_converges {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvergesOnGrid uSeq (valueFunction (srvConvexForcing c₁ c₂))) :
    Tendsto (fun N ↦ Real.arccos (uSeq N (vec2 1 1))) atTop (𝓝 (shapeDistCurves c₁ c₂)) := by
  have htend : Tendsto (fun N ↦ uSeq N (vec2 1 1)) atTop
      (𝓝 (valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((convergesOnGrid_iff.mp hconv) ε hε)
    exact ⟨max N₀ 1, fun N hN ↦ by
      rw [Real.dist_eq]
      exact hN₀ N ((le_max_left N₀ 1).trans hN) (vec2 1 1)
        (vec2_one_one_mem_grid01_ee ((le_max_right N₀ 1).trans hN))⟩
  rw [shapeDistCurves_eq_arccos_valueFunction hc₁ hc₂]
  exact (Real.continuous_arccos.tendsto _).comp htend

/-- End-to-end geodesic distance convergence for causal $Du$-based monotone schemes with exact
forcing `srvConvexForcing`: $\arccos(u_N(1, 1)) \to \mathrm{dist}^{\mathcal{S}}([c_1], [c_2])$
(covering $U_1$ and $U_\infty$). -/
theorem duScheme_arccos_tendsto_shapeDistCurves {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A (srvConvexForcing c₁ c₂) g N (uSeq N)) :
    Tendsto (fun N ↦ Real.arccos (uSeq N (vec2 1 1))) atTop (𝓝 (shapeDistCurves c₁ c₂)) :=
  arccos_tendsto_shapeDist_of_converges hc₁ hc₂
    (duScheme_convergesOnGrid_of_causal hA hg (continuousOn_srvConvexForcing hc₁ hc₂)
      (fun x _ ↦ srvConvexForcing_nonneg c₁ c₂ x) hsol)

/-- End-to-end geodesic distance convergence for causal $v = u^2$-interpolated $D(u^2)$ schemes
with exact forcing `srvConvexForcing` (covering $V_1$ and $V_\infty$). -/
theorem duSqScheme_quadInterp_arccos_tendsto_shapeDistCurves {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {G g_low : InterpFamily} (hG : IsCausalInterpFamily A G)
    (hg_low : IsCausalInterpFamily A g_low)
    (hg_le : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ grid01 N, 0 ≤ w y) → g_low N x α w ≤ quadSqrtInterp G N x α w)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSqSchemeSolution A (srvConvexForcing c₁ c₂) (quadSqrtInterp G) N (uSeq N)) :
    Tendsto (fun N ↦ Real.arccos (uSeq N (vec2 1 1))) atTop (𝓝 (shapeDistCurves c₁ c₂)) :=
  arccos_tendsto_shapeDist_of_converges hc₁ hc₂
    (duSqScheme_quadInterp_convergesOnGrid hA hG hg_low hg_le
      (continuousOn_srvConvexForcing hc₁ hc₂) (fun x _ ↦ srvConvexForcing_nonneg c₁ c₂ x) hsol)

/-- End-to-end geodesic distance convergence for fully discretised `(DDP)` schemes with exact
forcing `srvConvexForcing`. -/
theorem ddpScheme_arccos_tendsto_shapeDistCurves {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {Ah : ℝ → Finset (ℕ × ℕ)} (hAh : IsDiscreteDirectionFamily Ah)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDdpSchemeSolution Ah (srvConvexForcing c₁ c₂) N (uSeq N)) :
    Tendsto (fun N ↦ Real.arccos (uSeq N (vec2 1 1))) atTop (𝓝 (shapeDistCurves c₁ c₂)) := by
  have hconv := ddpScheme_convergesOnGrid hAh (continuousOn_srvConvexForcing hc₁ hc₂)
    (fun x _ ↦ srvConvexForcing_nonneg c₁ c₂ x) hsol
  exact arccos_tendsto_shapeDist_of_converges hc₁ hc₂ hconv

private lemma fdForcing_limit_data {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    let L := Real.sqrt (curveLength c₁ * curveLength c₂)
    let fLim : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ L * srvConvexForcing c₁ c₂ x
    0 < L ∧ ContinuousOn fLim box01 ∧ (∀ x ∈ box01, 0 ≤ fLim x) ∧
      (∀ x ∈ box01, valueFunction fLim x = L * valueFunction (srvConvexForcing c₁ c₂) x) := by
  intro L fLim
  have hL : 0 < L := Real.sqrt_pos.mpr (mul_pos (curveLength_pos hc₁) (curveLength_pos hc₂))
  have hfLim_cont : ContinuousOn fLim box01 :=
    continuousOn_const.mul (continuousOn_srvConvexForcing hc₁ hc₂)
  have hfLim_nn : ∀ x ∈ box01, 0 ≤ fLim x := fun x _ ↦
    mul_nonneg hL.le (srvConvexForcing_nonneg c₁ c₂ x)
  exact ⟨hL, hfLim_cont, hfLim_nn, fun _ hx ↦
    valueFunction_smul hL.le (continuousOn_srvConvexForcing hc₁ hc₂) hx⟩

private lemma arccos_scaled_tendsto_shapeDist {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvergesOnGrid uSeq (fun x ↦
      Real.sqrt (curveLength c₁ * curveLength c₂) * valueFunction (srvConvexForcing c₁ c₂) x)) :
    Tendsto (fun N ↦
        Real.arccos (uSeq N (vec2 1 1) / Real.sqrt (curveLength c₁ * curveLength c₂)))
      atTop (𝓝 (shapeDistCurves c₁ c₂)) := by
  set L := Real.sqrt (curveLength c₁ * curveLength c₂)
  have hL : 0 < L := Real.sqrt_pos.mpr (mul_pos (curveLength_pos hc₁) (curveLength_pos hc₂))
  have htend : Tendsto (fun N ↦ uSeq N (vec2 1 1)) atTop
      (𝓝 (L * valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((convergesOnGrid_iff.mp hconv) ε hε)
    exact ⟨max N₀ 1, fun N hN ↦ by
      rw [Real.dist_eq]
      exact hN₀ N ((le_max_left N₀ 1).trans hN) (vec2 1 1)
        (vec2_one_one_mem_grid01_ee ((le_max_right N₀ 1).trans hN))⟩
  have hdiv : Tendsto (fun N ↦ uSeq N (vec2 1 1) / L) atTop
      (𝓝 (valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1))) := by
    have h0 := htend.div_const L
    rwa [mul_div_cancel_left₀ _ hL.ne'] at h0
  rw [shapeDistCurves_eq_arccos_valueFunction hc₁ hc₂]
  exact (Real.continuous_arccos.tendsto _).comp hdiv

private lemma fdForcing_converges_and_arccos {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hRun : ∀ (M_f : ℝ) (_hM_f : 0 ≤ M_f)
      (_hfd_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N,
        0 ≤ fdForcing c₁ c₂ (gridStep N) y ∧ fdForcing c₁ c₂ (gridStep N) y ≤ M_f)
      (fLim : EuclideanSpace ℝ (Fin 2) → ℝ) (_hfLim_cont : ContinuousOn fLim box01)
      (_hfLim_nn : ∀ x ∈ box01, 0 ≤ fLim x)
      (_hloc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
        ∀ y ∈ gridInterior N, dist y x₀ < δ →
          |fdForcing c₁ c₂ (gridStep N) y - fLim y| < ε),
      ConvergesOnGrid uSeq (valueFunction fLim)) :
    ConvergesOnGrid uSeq (fun x ↦
        Real.sqrt (curveLength c₁ * curveLength c₂) * valueFunction (srvConvexForcing c₁ c₂) x) ∧
      Tendsto (fun N ↦
          Real.arccos (uSeq N (vec2 1 1) / Real.sqrt (curveLength c₁ * curveLength c₂)))
        atTop (𝓝 (shapeDistCurves c₁ c₂)) := by
  obtain ⟨M_f, hM_f, hfd_bd⟩ := fdForcing_bounds_on_gridInterior hc₁ hc₂
  obtain ⟨_, hfLim_cont, hfLim_nn, hval_eq⟩ := fdForcing_limit_data hc₁ hc₂
  have hconv0 := hRun M_f hM_f (eventually_ge_atTop 1 |>.mono fun N hN ↦ hfd_bd N hN)
    _ hfLim_cont hfLim_nn (fdForcing_loc_unif_of_isC1Immersion hc₁ hc₂)
  have hconv : ConvergesOnGrid uSeq (fun x ↦
      Real.sqrt (curveLength c₁ * curveLength c₂) * valueFunction (srvConvexForcing c₁ c₂) x) := by
    rw [convergesOnGrid_iff] at hconv0 ⊢
    intro ε hε
    filter_upwards [hconv0 ε hε] with N hN x hx
    rw [← hval_eq x (grid01_subset_box01 N hx)]
    exact hN x hx
  exact ⟨hconv, arccos_scaled_tendsto_shapeDist hc₁ hc₂ hconv⟩

/-- Finite-difference SRVT convergence for causal $Du$-based schemes (covering `linCellInterp` on
any $\ell^r$ sphere, hence $U_1$ and $U_\infty$): uniform grid convergence to
$\sqrt{\mathrm{Length}(c_1) \mathrm{Length}(c_2)}\, u$ and convergence of the normalised $\arccos$
estimate to `shapeDistCurves c₁ c₂`. -/
theorem duScheme_fdForcing_convergesOnGrid {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A (fdForcing c₁ c₂ (gridStep N)) g N (uSeq N)) :
    ConvergesOnGrid uSeq (fun x ↦
        Real.sqrt (curveLength c₁ * curveLength c₂) * valueFunction (srvConvexForcing c₁ c₂) x) ∧
      Tendsto (fun N ↦
          Real.arccos (uSeq N (vec2 1 1) / Real.sqrt (curveLength c₁ * curveLength c₂)))
        atTop (𝓝 (shapeDistCurves c₁ c₂)) :=
  fdForcing_converges_and_arccos hc₁ hc₂ fun _ hM_f hfd_bd _ hfLim_cont hfLim_nn hloc ↦
    duScheme_convergesOnGrid_of_perturbedForcing hA hg hfLim_cont hfLim_nn hM_f hfd_bd hloc hsol

/-- Unit-length corollary of `duScheme_fdForcing_convergesOnGrid`: when
$\mathrm{Length}(c_1) = \mathrm{Length}(c_2) = 1$, causal $Du$-scheme solutions with backward
finite-difference forcing `fdForcing` converge directly to `valueFunction (srvConvexForcing c₁ c₂)`
and `Real.arccos (uSeq N (vec2 1 1)) → shapeDistCurves c₁ c₂`. -/
theorem duScheme_fdForcing_arccos_tendsto_shapeDistCurves_of_unitLength {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hlen₁ : curveLength c₁ = 1) (hlen₂ : curveLength c₂ = 1)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A (fdForcing c₁ c₂ (gridStep N)) g N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction (srvConvexForcing c₁ c₂)) ∧
      Tendsto (fun N ↦ Real.arccos (uSeq N (vec2 1 1))) atTop (𝓝 (shapeDistCurves c₁ c₂)) := by
  simpa [hlen₁, hlen₂] using duScheme_fdForcing_convergesOnGrid hc₁ hc₂ hA hg hsol

/-- Finite-difference SRVT convergence for causal $v = u^2$-interpolated $D(u^2)$ schemes
(`quadSqrtInterp G`, covering $V_1$ and $V_\infty$): uniform grid convergence to
$\sqrt{\mathrm{Length}(c_1) \mathrm{Length}(c_2)}\, u$ and convergence of the normalised $\arccos$
estimate to `shapeDistCurves c₁ c₂`. -/
theorem duSqScheme_quadInterp_fdForcing_convergesOnGrid {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {G g_low : InterpFamily} (hG : IsCausalInterpFamily A G)
    (hg_low : IsCausalInterpFamily A g_low)
    (hg_le : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ grid01 N, 0 ≤ w y) → g_low N x α w ≤ quadSqrtInterp G N x α w)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSqSchemeSolution A (fdForcing c₁ c₂ (gridStep N)) (quadSqrtInterp G) N (uSeq N)) :
    ConvergesOnGrid uSeq (fun x ↦
        Real.sqrt (curveLength c₁ * curveLength c₂) * valueFunction (srvConvexForcing c₁ c₂) x) ∧
      Tendsto (fun N ↦
          Real.arccos (uSeq N (vec2 1 1) / Real.sqrt (curveLength c₁ * curveLength c₂)))
        atTop (𝓝 (shapeDistCurves c₁ c₂)) :=
  fdForcing_converges_and_arccos hc₁ hc₂ fun _ hM_f hfd_bd _ hfLim_cont hfLim_nn hloc ↦
    duSqScheme_quadInterp_convergesOnGrid_of_perturbedForcing hA hG hg_low hg_le
      hfLim_cont hfLim_nn hM_f hfd_bd hloc hsol

/-- Unit-length corollary of `duSqScheme_quadInterp_fdForcing_convergesOnGrid`. -/
theorem duSqScheme_quadInterp_fdForcing_arccos_tendsto_shapeDistCurves_of_unitLength {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hlen₁ : curveLength c₁ = 1) (hlen₂ : curveLength c₂ = 1)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {G g_low : InterpFamily} (hG : IsCausalInterpFamily A G)
    (hg_low : IsCausalInterpFamily A g_low)
    (hg_le : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ grid01 N, 0 ≤ w y) → g_low N x α w ≤ quadSqrtInterp G N x α w)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSqSchemeSolution A (fdForcing c₁ c₂ (gridStep N)) (quadSqrtInterp G) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction (srvConvexForcing c₁ c₂)) ∧
      Tendsto (fun N ↦ Real.arccos (uSeq N (vec2 1 1))) atTop (𝓝 (shapeDistCurves c₁ c₂)) := by
  simpa [hlen₁, hlen₂] using
    duSqScheme_quadInterp_fdForcing_convergesOnGrid hc₁ hc₂ hA hG hg_low hg_le hsol

/-- Finite-difference SRVT convergence for fully discretised `(DDP)` schemes: uniform grid
convergence to $\sqrt{\mathrm{Length}(c_1)\mathrm{Length}(c_2)}\, u$ and convergence of the
normalised $\arccos$ estimate to `shapeDistCurves c₁ c₂`. -/
theorem ddpScheme_fdForcing_convergesOnGrid {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {Ah : ℝ → Finset (ℕ × ℕ)} (hAh : IsDiscreteDirectionFamily Ah)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDdpSchemeSolution Ah (fdForcing c₁ c₂ (gridStep N)) N (uSeq N)) :
    ConvergesOnGrid uSeq (fun x ↦
        Real.sqrt (curveLength c₁ * curveLength c₂) * valueFunction (srvConvexForcing c₁ c₂) x) ∧
      Tendsto (fun N ↦
          Real.arccos (uSeq N (vec2 1 1) / Real.sqrt (curveLength c₁ * curveLength c₂)))
        atTop (𝓝 (shapeDistCurves c₁ c₂)) :=
  fdForcing_converges_and_arccos hc₁ hc₂ fun _ hM_f hfd_bd _ hfLim_cont hfLim_nn hloc ↦
    ddpScheme_convergesOnGrid_of_perturbedForcing hAh hfLim_cont hfLim_nn hM_f hfd_bd hloc hsol

/-- Unit-length corollary of `ddpScheme_fdForcing_convergesOnGrid`. -/
theorem ddpScheme_fdForcing_arccos_tendsto_shapeDistCurves_of_unitLength {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hlen₁ : curveLength c₁ = 1) (hlen₂ : curveLength c₂ = 1)
    {Ah : ℝ → Finset (ℕ × ℕ)} (hAh : IsDiscreteDirectionFamily Ah)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDdpSchemeSolution Ah (fdForcing c₁ c₂ (gridStep N)) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction (srvConvexForcing c₁ c₂)) ∧
      Tendsto (fun N ↦ Real.arccos (uSeq N (vec2 1 1))) atTop (𝓝 (shapeDistCurves c₁ c₂)) := by
  simpa [hlen₁, hlen₂] using ddpScheme_fdForcing_convergesOnGrid hc₁ hc₂ hAh hsol

end Papers.arxiv_2103_16537
