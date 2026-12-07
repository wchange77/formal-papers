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
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu
public import Papers.arxiv_2103_16537.SchemeFrameworkQuad

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Linear Cell Interpolation and Explicit $Du$ Schemes

Linear cell interpolation `linCellInterp`, its monotonicity, causal validity on $\ell^r$ spheres
($1 \le r \le \infty$), Jensen domination under `quadSqrtInterp`, and the concrete monotone
closed-form $Du$-based schemes $U_1$ and $U_\infty$ together with erratum counterexamples from
Section 5.1 of `arXiv:2103.16537`.

## Main declarations

* `Papers.arxiv_2103_16537.linCellInterp`, `linCellInterp_isMonotoneInterp_iff`,
  `linCellInterp_isCausalInterpFamily`, `linCellInterp_le_quadSqrtInterp`: linear cell
  interpolation, exact monotonicity characterisation, causal validity on $\ell^r$ spheres
  ($1 \le r \le \infty$), and Jensen lower bound under `quadSqrtInterp`.
* `Papers.arxiv_2103_16537.u1StepVal`, `u1AlphaOpt`, `duSchemeRhs_linCell_lp1`,
  `u1AlphaPaper_not_optimal`, `u1ResidualPaper_ne`: closed-form $Du$ scheme $U_1$, optimal
  direction attainment, and `(eq:u1)` erratum counterexamples.
* `Papers.arxiv_2103_16537.uInfStepVal`, `uInfAlphaOpt`, `duSchemeRhs_linCell_lpTop`,
  `uInfAlphaPaper_not_optimal`, `uInfResidualPaper_ne`: closed-form $Du$ scheme $U_\infty$,
  optimal direction attainment, and `(eq:uinf)` erratum counterexamples.

## Source correspondence

* `chapters/dphjb.tex`: `\label{se:proposed}`, `\label{eq:uinf}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 1: Linear Cell Interpolation -/

/-- Linear cell interpolation $g_h(\bm x, \bm\alpha, u)$ through the three corners
$\bm x_0^0 = \bm x - (h, h)$, $\bm x_1^0 = \bm x - (0, h)$, and $\bm x_0^1 = \bm x - (h, 0)$. -/
def linCellInterp : InterpFamily := fun N x α u ↦
  let h := gridStep N
  (α 0 + α 1 - 1) * u (x - vec2 h h) + (1 - α 0) * u (x - vec2 0 h) +
    (1 - α 1) * u (x - vec2 h 0)

/-- Definitional unfolding of `linCellInterp`. -/
theorem linCellInterp_def :
    linCellInterp = fun N x α u ↦
      let h := gridStep N
      (α 0 + α 1 - 1) * u (x - vec2 h h) + (1 - α 0) * u (x - vec2 0 h) +
        (1 - α 1) * u (x - vec2 h 0) := by rfl

@[simp]
theorem linCellInterp_apply (N : ℕ) (x α : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    linCellInterp N x α u =
      (α 0 + α 1 - 1) * u (x - vec2 (gridStep N) (gridStep N)) +
        (1 - α 0) * u (x - vec2 0 (gridStep N)) +
        (1 - α 1) * u (x - vec2 (gridStep N) 0) := by rfl

/-- Equivalent incremental form
$u_0^0 + (1 - \alpha_1)(u_1^0 - u_0^0) + (1 - \alpha_2)(u_0^1 - u_0^0)$ of `linCellInterp`. -/
theorem linCellInterp_eq_sub (N : ℕ) (x α : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    linCellInterp N x α u =
      u (x - vec2 (gridStep N) (gridStep N)) +
        (1 - α 0) * (u (x - vec2 0 (gridStep N)) - u (x - vec2 (gridStep N) (gridStep N))) +
        (1 - α 1) * (u (x - vec2 (gridStep N) 0) - u (x - vec2 (gridStep N) (gridStep N))) := by
  rw [linCellInterp_apply]; ring

/-- Reduction of `linCellInterp` on the $\ell^1$ unit sphere $A_1(1)$, where
$\alpha_1 + \alpha_2 = 1$. -/
theorem linCellInterp_eq_of_mem_lp1 {N : ℕ} {x α : EuclideanSpace ℝ (Fin 2)}
    (hα : α ∈ lpDirectionSphere 1 1) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    linCellInterp N x α u =
      α 0 * u (x - vec2 (gridStep N) 0) + α 1 * u (x - vec2 0 (gridStep N)) := by
  rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff] at hα
  have hnorm := hα.2
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two] at hnorm
  simp only [Real.norm_eq_abs, abs_of_nonneg hα.1.1, abs_of_nonneg hα.1.2] at hnorm
  rw [linCellInterp_apply]
  have h0 : 1 - α 0 = α 1 := by linarith
  have h1 : 1 - α 1 = α 0 := by linarith
  have hsum : α 0 + α 1 - 1 = 0 := by linarith
  rw [h0, h1, hsum, zero_mul, zero_add, add_comm]

private lemma grid_cell_corners_mem {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridInterior N) :
    let h := gridStep N
    x - vec2 h h ∈ grid01 N ∧ x - vec2 0 h ∈ grid01 N ∧ x - vec2 h 0 ∈ grid01 N ∧
    CoordLe (x - vec2 h h) x ∧ CoordLe (x - vec2 0 h) x ∧ CoordLe (x - vec2 h 0) x ∧
    x - vec2 h h ≠ x ∧ x - vec2 0 h ≠ x ∧ x - vec2 h 0 ≠ x ∧
    dist (x - vec2 h h) x < 2 * h ∧ dist (x - vec2 0 h) x < 2 * h ∧
    dist (x - vec2 h 0) x < 2 * h := by
  rcases mem_gridInterior_iff.mp hx with ⟨i, j, hi1, hiN, hj1, hjN, rfl⟩
  have hh := gridStep_pos hN
  set h := gridStep N
  have hpt (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hai : a ≤ i) (hbj : b ≤ j)
      (hpos : a = 1 ∨ b = 1) :
      let p := vec2 ((i : ℝ) * h) ((j : ℝ) * h) - vec2 ((a : ℝ) * h) ((b : ℝ) * h)
      p ∈ grid01 N ∧ CoordLe p (vec2 ((i : ℝ) * h) ((j : ℝ) * h)) ∧
      p ≠ vec2 ((i : ℝ) * h) ((j : ℝ) * h) ∧
      dist p (vec2 ((i : ℝ) * h) ((j : ℝ) * h)) < 2 * h := by
    intro p
    have hsub : p = vec2 ((i : ℝ) * h - (a : ℝ) * h) ((j : ℝ) * h - (b : ℝ) * h) :=
      (vec2_sub _ _ _ _).symm
    have hnat : p = vec2 (((i - a : ℕ) : ℝ) * h) (((j - b : ℕ) : ℝ) * h) := by
      rw [hsub, Nat.cast_sub hai, Nat.cast_sub hbj]; ring_nf
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnat]; exact mem_grid01_iff.mpr ⟨i - a, j - b, by omega, by omega, rfl⟩
    · rw [hsub, coordLe_iff, vec2_zero_apply, vec2_one_apply, vec2_zero_apply, vec2_one_apply]
      exact ⟨by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)],
        by nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]⟩
    · rw [hsub]; intro heq
      rcases hpos with rfl | rfl
      · have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq; simp at this; linarith
      · have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq; simp at this; linarith
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_eq_sqrt_fin2, vec2_zero_apply,
        vec2_one_apply]
      have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha
      have hb1 : (b : ℝ) ≤ 1 := by exact_mod_cast hb
      have ha_h : (a : ℝ) * h ≤ h := (mul_le_mul_of_nonneg_right ha1 hh.le).trans_eq (one_mul h)
      have hb_h : (b : ℝ) * h ≤ h := (mul_le_mul_of_nonneg_right hb1 hh.le).trans_eq (one_mul h)
      have ha_nn : 0 ≤ (a : ℝ) * h := mul_nonneg (Nat.cast_nonneg a) hh.le
      have hb_nn : 0 ≤ (b : ℝ) * h := mul_nonneg (Nat.cast_nonneg b) hh.le
      exact (Real.sqrt_lt' (by positivity)).mpr (by nlinarith [sq_pos_of_pos hh])
  have p11 := hpt 1 1 le_rfl le_rfl hi1 hj1 (Or.inl rfl)
  have p01 := hpt 0 1 (Nat.zero_le 1) le_rfl (Nat.zero_le i) hj1 (Or.inr rfl)
  have p10 := hpt 1 0 le_rfl (Nat.zero_le 1) hi1 (Nat.zero_le j) (Or.inl rfl)
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul] at p11 p01 p10
  exact ⟨p11.1, p01.1, p10.1, p11.2.1, p01.2.1, p10.2.1, p11.2.2.1, p01.2.2.1, p10.2.2.1,
    p11.2.2.2, p01.2.2.2, p10.2.2.2⟩

/-- Exact characterisation of monotonicity for linear cell interpolation `linCellInterp`. -/
theorem linCellInterp_isMonotoneInterp_iff (A : Set (EuclideanSpace ℝ (Fin 2))) :
    IsMonotoneInterp A linCellInterp ↔
      ∀ α ∈ A, 0 ≤ α 0 ∧ α 0 ≤ 1 ∧ 0 ≤ α 1 ∧ α 1 ≤ 1 ∧ 1 ≤ α 0 + α 1 := by
  rw [isMonotoneInterp_iff]
  constructor
  · intro hmono α hα
    have hx : vec2 1 1 ∈ gridInterior 1 :=
      mem_gridInterior_iff.mpr ⟨1, 1, le_rfl, le_rfl, le_rfl, le_rfl, by simp [gridStep_def]⟩
    have hh1 : gridStep 1 = 1 := by simp [gridStep_def]
    have h00_10 : vec2 (0 : ℝ) 0 ≠ vec2 1 0 := fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp at this
    have h00_01 : vec2 (0 : ℝ) 0 ≠ vec2 0 1 := fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h; simp at this
    have h10_01 : vec2 (1 : ℝ) 0 ≠ vec2 0 1 := fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp at this
    have htest (p : EuclideanSpace ℝ (Fin 2)) :
        0 ≤ linCellInterp 1 (vec2 1 1) α (fun z ↦ if z = p then 1 else 0) := by
      classical
      simpa [linCellInterp_apply] using hmono 1 le_rfl (vec2 1 1) hx α hα (fun _ ↦ 0)
        (fun z ↦ if z = p then 1 else 0) (fun y _ ↦ by split_ifs <;> norm_num)
    have hsub1 : vec2 1 1 - vec2 (1 : ℝ) 1 = vec2 0 0 := by rw [← vec2_sub]; simp
    have hsub2 : vec2 1 1 - vec2 0 (1 : ℝ) = vec2 1 0 := by rw [← vec2_sub]; simp
    have hsub3 : vec2 1 1 - vec2 (1 : ℝ) 0 = vec2 0 1 := by rw [← vec2_sub]; simp
    have w00 := htest (vec2 0 0)
    have w10 := htest (vec2 1 0)
    have w01 := htest (vec2 0 1)
    simp only [linCellInterp_apply, hh1, hsub1, hsub2, hsub3, ↓reduceIte, h00_10.symm,
      h00_01.symm, h00_10, h10_01.symm, h00_01, h10_01, mul_one, mul_zero, add_zero, zero_add]
      at w00 w10 w01
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro hbd N hN x hx α hα u v huv
    obtain ⟨_, _, _, _, _⟩ := hbd α hα
    obtain ⟨hc00, hc10, hc01, _⟩ := grid_cell_corners_mem hN hx
    rw [linCellInterp_apply, linCellInterp_apply]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (huv _ hc00) (by linarith))
        (mul_le_mul_of_nonneg_left (huv _ hc10) (by linarith)))
      (mul_le_mul_of_nonneg_left (huv _ hc01) (by linarith))

/-- Causal past-stencil localisation of `linCellInterp` on any direction set. -/
theorem linCellInterp_isCausalLocalisedInterp (A : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCausalLocalisedInterp A linCellInterp := by
  rw [isCausalLocalisedInterp_iff]
  refine ⟨2, by norm_num, fun N hN x hx α _ u v huv ↦ ?_⟩
  obtain ⟨hc00, hc10, hc01, hl00, hl10, hl01, hn00, hn10, hn01, hd00, hd10, hd01⟩ :=
    grid_cell_corners_mem hN hx
  rw [linCellInterp_apply, linCellInterp_apply, huv _ hc00 hl00 hn00 hd00,
    huv _ hc10 hl10 hn10 hd10, huv _ hc01 hl01 hn01 hd01]

/-- Constant preservation of `linCellInterp` on any direction set. -/
theorem linCellInterp_isConstPreservingInterp (A : Set (EuclideanSpace ℝ (Fin 2))) :
    IsConstPreservingInterp A linCellInterp := by
  rw [isConstPreservingInterp_iff]
  intro N _ x _ α _ c
  rw [linCellInterp_apply]; ring

private lemma taylor_rem_bound_on_box01 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {K : ℝ} (hK : 0 ≤ K)
    (hgrad_lip : ∀ z w : EuclideanSpace ℝ (Fin 2),
      z ∈ Metric.closedBall 0 6 → w ∈ box01 → ‖∇ ψ z - ∇ ψ w‖ ≤ K * ‖z - w‖)
    (hbox_sub : box01 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    {y₀ z : EuclideanSpace ℝ (Fin 2)} (hy0 : y₀ ∈ box01) (hz : z ∈ box01) :
    |ψ z - ψ y₀ - ⟪∇ ψ y₀, z - y₀⟫_ℝ| ≤ K * ‖z - y₀‖ ^ 2 := by
  let r_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ψ w - ψ y₀ - ⟪∇ ψ y₀, w - y₀⟫_ℝ
  have hr_fderiv : ∀ w, HasFDerivAt r_fn (InnerProductSpace.toDual ℝ _ (∇ ψ w - ∇ ψ y₀)) w :=
    fun w ↦ by
      have h1 := hasGradientAt_iff_hasFDerivAt.mp (hψ.differentiable (by simp) w).hasGradientAt
      have h2 : HasFDerivAt (fun v ↦ ⟪∇ ψ y₀, v - y₀⟫_ℝ)
          (InnerProductSpace.toDual ℝ _ (∇ ψ y₀)) w :=
        ((innerSL ℝ (∇ ψ y₀)).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub_const y₀)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
      exact ((h1.sub_const _).sub h2).congr_fderiv (map_sub _ _ _).symm
  have hy0_n : ‖y₀‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hbox_sub hy0
  have hz_n : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hbox_sub hz
  have hzy : ‖z - y₀‖ ≤ 4 := (norm_sub_le z y₀).trans (by linarith)
  have hmvt := (convex_closedBall y₀ ‖z - y₀‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ (hr_fderiv w).differentiableAt)
    (fun w hw ↦ by
      rw [(hr_fderiv w).fderiv, LinearIsometryEquiv.norm_map]
      have hwy : ‖w - y₀‖ ≤ ‖z - y₀‖ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
      have hw6 : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖w‖ = ‖y₀ + (w - y₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖y₀‖ + ‖w - y₀‖ := norm_add_le _ _
          _ ≤ 6 := by linarith
      exact (hgrad_lip w y₀ hw6 hy0).trans (mul_le_mul_of_nonneg_left hwy hK))
    (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
  have hr0 : r_fn y₀ = 0 := by simp [r_fn]
  rw [hr0, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by ring)

/-- Superlinear Taylor consistency of `linCellInterp` on any subset of $[0, 1]^2$. -/
theorem linCellInterp_isSuperlinearInterp_of_subset_box01 {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A ⊆ box01) :
    IsSuperlinearInterp A linCellInterp := by
  rw [isSuperlinearInterp_iff]
  intro ψ hψ L _
  have hgrad_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ ∇ ψ z) :=
    hψ.gradient_right (by simp)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6)
    |>.exists_bound_of_continuousOn (hgrad_cd.continuous_fderiv (by simp)).continuousOn
  set K := max M₂ 0
  have hK_nn : 0 ≤ K := le_max_right M₂ 0
  have hbox_sub : box01 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun z hz ↦ by
    rw [mem_box01_iff] at hz
    rw [Metric.mem_closedBall, dist_zero_right, norm_eq_sqrt_fin2]
    exact (Real.sqrt_le_sqrt (by nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2])).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hgrad_lip : ∀ z w : EuclideanSpace ℝ (Fin 2),
      z ∈ Metric.closedBall 0 6 → w ∈ box01 → ‖∇ ψ z - ∇ ψ w‖ ≤ K * ‖z - w‖ := fun z w hz hw ↦
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hgrad_cd.differentiable (by simp) y)
      (fun y hy ↦ (hM₂ y hy).trans (le_max_left _ _))
      (Metric.closedBall_subset_closedBall (by norm_num) (hbox_sub hw)) hz
  refine ⟨fun h ↦ 6 * K * h, isModulusOfContinuity_iff.mpr
    ⟨fun h _ ↦ by positivity, fun a _ b _ hab ↦ by nlinarith, ?_⟩, ?_⟩
  · have htend : Tendsto (fun h : ℝ ↦ 6 * K * h) (𝓝 0) (𝓝 0) := by
      have h1 := (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul (6 * K)
      rwa [mul_zero] at h1
    exact htend.mono_left nhdsWithin_le_nhds
  · intro N hN x hx α hα ξ _
    have hh := gridStep_pos hN
    have hshift_eq : linCellInterp N x α (fun z ↦ ψ z + ξ) - ψ (x - gridStep N • α) - ξ =
        linCellInterp N x α ψ - ψ (x - gridStep N • α) := by
      rw [linCellInterp_apply, linCellInterp_apply]; ring
    rw [hshift_eq]
    rcases mem_gridInterior_iff.mp hx with ⟨i, j, hi1, hiN, hj1, hjN, rfl⟩
    set h := gridStep N
    set x_pt := vec2 ((i : ℝ) * h) ((j : ℝ) * h)
    set y₀ := x_pt - h • α
    have hα_b := mem_box01_iff.mp (hA hα)
    have hy0_box : y₀ ∈ box01 := by
      rw [mem_box01_iff]
      have hi1r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hir : (i : ℝ) * h ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hiN) hh.le).trans_eq (mul_gridStep_self hN)
      have hjr : (j : ℝ) * h ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hh.le).trans_eq (mul_gridStep_self hN)
      simp only [y₀, x_pt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero_apply,
        vec2_one_apply]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    obtain ⟨hc00, hc10, hc01, _⟩ := grid_cell_corners_mem hN hx
    let r_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ψ z - ψ y₀ - ⟪∇ ψ y₀, z - y₀⟫_ℝ
    have hr00 := taylor_rem_bound_on_box01 hψ hK_nn hgrad_lip hbox_sub hy0_box
      (grid01_subset_box01 N hc00)
    have hr10 := taylor_rem_bound_on_box01 hψ hK_nn hgrad_lip hbox_sub hy0_box
      (grid01_subset_box01 N hc10)
    have hr01 := taylor_rem_bound_on_box01 hψ hK_nn hgrad_lip hbox_sub hy0_box
      (grid01_subset_box01 N hc01)
    have hdist_sq (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ box01) :
        ‖(x_pt - h • p) - y₀‖ ^ 2 ≤ 2 * h ^ 2 := by
      rw [mem_box01_iff] at hp
      have hdiff : (x_pt - h • p) - y₀ = h • (α - p) := by dsimp only [y₀]; rw [smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow, norm_sq_eq_fin2]
      simp only [PiLp.sub_apply]
      have hs0 : (α 0 - p 0) ^ 2 ≤ 1 := by
        nlinarith [hα_b.1.1, hα_b.1.2, hp.1.1, hp.1.2]
      have hs1 : (α 1 - p 1) ^ 2 ≤ 1 := by
        nlinarith [hα_b.2.1, hα_b.2.2, hp.2.1, hp.2.2]
      exact (mul_le_mul_of_nonneg_left (add_le_add hs0 hs1) (sq_nonneg h)).trans_eq (by ring)
    have hd00 : ‖(x_pt - vec2 h h) - y₀‖ ^ 2 ≤ 2 * h ^ 2 := by
      have hv : vec2 h h = h • vec2 1 1 := by rw [← vec2_smul]; simp
      rw [hv]; exact hdist_sq (vec2 1 1) (mem_box01_iff.mpr (by simp))
    have hd10 : ‖(x_pt - vec2 0 h) - y₀‖ ^ 2 ≤ 2 * h ^ 2 := by
      have hv : vec2 0 h = h • vec2 0 1 := by rw [← vec2_smul]; simp
      rw [hv]; exact hdist_sq (vec2 0 1) (mem_box01_iff.mpr (by simp))
    have hd01 : ‖(x_pt - vec2 h 0) - y₀‖ ^ 2 ≤ 2 * h ^ 2 := by
      have hv : vec2 h 0 = h • vec2 1 0 := by rw [← vec2_smul]; simp
      rw [hv]; exact hdist_sq (vec2 1 0) (mem_box01_iff.mpr (by simp))
    have hcomb_vec : (α 0 + α 1 - 1) • ((x_pt - vec2 h h) - y₀) +
        (1 - α 0) • ((x_pt - vec2 0 h) - y₀) +
        (1 - α 1) • ((x_pt - vec2 h 0) - y₀) = 0 := by
      ext k
      fin_cases k <;>
        simp [y₀, vec2_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have herr_eq : linCellInterp N x_pt α ψ - ψ y₀ =
        (α 0 + α 1 - 1) * r_fn (x_pt - vec2 h h) + (1 - α 0) * r_fn (x_pt - vec2 0 h) +
          (1 - α 1) * r_fn (x_pt - vec2 h 0) := by
      have hinner : (α 0 + α 1 - 1) * ⟪∇ ψ y₀, (x_pt - vec2 h h) - y₀⟫_ℝ +
          (1 - α 0) * ⟪∇ ψ y₀, (x_pt - vec2 0 h) - y₀⟫_ℝ +
          (1 - α 1) * ⟪∇ ψ y₀, (x_pt - vec2 h 0) - y₀⟫_ℝ = 0 := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, ← real_inner_smul_right,
          ← inner_add_right, ← inner_add_right, hcomb_vec, inner_zero_right]
      dsimp only [r_fn]; rw [linCellInterp_apply]; linarith
    have hw0 : |α 0 + α 1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hw1 : |1 - α 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hw2 : |1 - α 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |linCellInterp N x_pt α ψ - ψ y₀| ≤ 6 * K * h ^ 2 := by
      rw [herr_eq]
      have h0 := mul_le_mul hw0 (hr00.trans (mul_le_mul_of_nonneg_left hd00 hK_nn))
        (abs_nonneg _) zero_le_one
      have h1 := mul_le_mul hw1 (hr10.trans (mul_le_mul_of_nonneg_left hd10 hK_nn))
        (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul hw2 (hr01.trans (mul_le_mul_of_nonneg_left hd01 hK_nn))
        (abs_nonneg _) zero_le_one
      rw [← abs_mul] at h0 h1 h2
      have hsum := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) h2)
      linarith
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    linarith [show (6 * K * h) * h = 6 * K * h ^ 2 by ring]

/-- For every $1 \le r \le \infty$, `linCellInterp` is a causal interpolation family on the
positive-quadrant $\ell^r$ sphere `lpDirectionSphere r 1`. -/
theorem linCellInterp_isCausalInterpFamily {r : ℝ≥0∞} (hr : 1 ≤ r) :
    IsCausalInterpFamily (lpDirectionSphere r 1) linCellInterp := by
  rw [isCausalInterpFamily_iff]
  refine ⟨(linCellInterp_isMonotoneInterp_iff _).mpr fun α hα ↦ lpDirectionSphere_bounds hr hα,
    linCellInterp_isCausalLocalisedInterp _, linCellInterp_isConstPreservingInterp _,
    linCellInterp_isSuperlinearInterp_of_subset_box01 fun α hα ↦ ?_⟩
  obtain ⟨h0, h0', h1, h1', _⟩ := lpDirectionSphere_bounds hr hα
  exact mem_box01_iff.mpr ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩

/-- For every $1 \le r \le \infty$, `linCellInterp` is a valid interpolation family on
`lpDirectionSphere r 1`. -/
theorem linCellInterp_isValidInterpFamily {r : ℝ≥0∞} (hr : 1 ≤ r) :
    IsValidInterpFamily (lpDirectionSphere r 1) linCellInterp :=
  (linCellInterp_isCausalInterpFamily hr).isValidInterpFamily

/-- Pointwise Jensen lower bound: when the convex-combination weights of `linCellInterp` are
non-negative and the corner values of $u$ are non-negative, `linCellInterp` is bounded above by
`quadSqrtInterp linCellInterp`. -/
theorem linCellInterp_le_quadSqrtInterp_of_nonneg {N : ℕ} {x α : EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα0' : α 0 ≤ 1) (hα1' : α 1 ≤ 1) (hsum : 1 ≤ α 0 + α 1)
    (hu00 : 0 ≤ u (x - vec2 (gridStep N) (gridStep N)))
    (hu10 : 0 ≤ u (x - vec2 0 (gridStep N)))
    (hu01 : 0 ≤ u (x - vec2 (gridStep N) 0)) :
    linCellInterp N x α u ≤ quadSqrtInterp linCellInterp N x α u := by
  set c0 := α 0 + α 1 - 1
  set c1 := 1 - α 0
  set c2 := 1 - α 1
  have hc0 : 0 ≤ c0 := by dsimp [c0]; linarith
  have hc1 : 0 ≤ c1 := by dsimp [c1]; linarith
  have hc2 : 0 ≤ c2 := by dsimp [c2]; linarith
  set u0 := u (x - vec2 (gridStep N) (gridStep N))
  set u1 := u (x - vec2 0 (gridStep N))
  set u2 := u (x - vec2 (gridStep N) 0)
  have hlin_nn : 0 ≤ linCellInterp N x α u := by rw [linCellInterp_apply]; positivity
  have hjensen : (linCellInterp N x α u) ^ 2 ≤ linCellInterp N x α (fun z ↦ (u z) ^ 2) := by
    rw [linCellInterp_apply, linCellInterp_apply]
    have hcsum : c0 + c1 + c2 = 1 := by dsimp [c0, c1, c2]; ring
    have hid : c0 * u0 ^ 2 + c1 * u1 ^ 2 + c2 * u2 ^ 2 - (c0 * u0 + c1 * u1 + c2 * u2) ^ 2 =
        c0 * c1 * (u0 - u1) ^ 2 + c0 * c2 * (u0 - u2) ^ 2 + c1 * c2 * (u1 - u2) ^ 2 +
          (1 - (c0 + c1 + c2)) * (c0 * u0 + c1 * u1 + c2 * u2) ^ 2 := by ring
    rw [hcsum, sub_self, zero_mul, add_zero] at hid
    have hdiff_nn : 0 ≤ c0 * c1 * (u0 - u1) ^ 2 + c0 * c2 * (u0 - u2) ^ 2 +
        c1 * c2 * (u1 - u2) ^ 2 := by positivity
    change (c0 * u0 + c1 * u1 + c2 * u2) ^ 2 ≤ c0 * u0 ^ 2 + c1 * u1 ^ 2 + c2 * u2 ^ 2
    linarith
  rw [quadSqrtInterp_def, max_eq_left ((sq_nonneg _).trans hjensen)]
  exact (Real.sqrt_sq hlin_nn).symm.trans_le (Real.sqrt_le_sqrt hjensen)

/-- Grid Jensen lower bound: on `lpDirectionSphere r 1` ($1 \le r$) and for grid functions
$u \ge 0$ on `grid01 N`, `linCellInterp` is dominated by `quadSqrtInterp linCellInterp`. -/
theorem linCellInterp_le_quadSqrtInterp {r : ℝ≥0∞} (hr : 1 ≤ r) {N : ℕ} (hN : 1 ≤ N)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N)
    {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ lpDirectionSphere r 1)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ∀ y ∈ grid01 N, 0 ≤ u y) :
    linCellInterp N x α u ≤ quadSqrtInterp linCellInterp N x α u := by
  obtain ⟨_, h0', _, h1', hsum⟩ := lpDirectionSphere_bounds hr hα
  obtain ⟨hc00, hc10, hc01, _⟩ := grid_cell_corners_mem hN hx
  exact linCellInterp_le_quadSqrtInterp_of_nonneg h0' h1' hsum
    (hu _ hc00) (hu _ hc10) (hu _ hc01)

/-! ### Section 2: Explicit $Du$ Schemes $U_1$ and $U_\infty$ -/

/-- Closed-form update value $U_1(u_0^1, u_1^0, h f)$ for the $Du$-based scheme on $A_1(1)$. -/
def u1StepVal (u01 u10 hf : ℝ) : ℝ :=
  1 / 2 * (u01 + u10 + Real.sqrt ((u01 - u10) ^ 2 + hf ^ 2))

/-- Definitional unfolding of `u1StepVal`. -/
theorem u1StepVal_def (u01 u10 hf : ℝ) :
    u1StepVal u01 u10 hf = 1 / 2 * (u01 + u10 + Real.sqrt ((u01 - u10) ^ 2 + hf ^ 2)) := by rfl

/-- Optimal direction $\bm\alpha^*$ attaining the $U_1$ supremum on $A_1(1)$ (restoring the
missing square root in the denominator of `(eq:u1)`). -/
def u1AlphaOpt (u01 u10 hf : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let d := Real.sqrt ((u01 - u10) ^ 2 + hf ^ 2)
  vec2 (1 / 2 * (1 + (u01 - u10) / d)) (1 / 2 * (1 - (u01 - u10) / d))

/-- Definitional unfolding of `u1AlphaOpt`. -/
theorem u1AlphaOpt_def (u01 u10 hf : ℝ) :
    u1AlphaOpt u01 u10 hf =
      let d := Real.sqrt ((u01 - u10) ^ 2 + hf ^ 2)
      vec2 (1 / 2 * (1 + (u01 - u10) / d)) (1 / 2 * (1 - (u01 - u10) / d)) := by rfl

@[simp]
theorem u1AlphaOpt_zero_apply (u01 u10 hf : ℝ) :
    u1AlphaOpt u01 u10 hf 0 =
      1 / 2 * (1 + (u01 - u10) / Real.sqrt ((u01 - u10) ^ 2 + hf ^ 2)) := by
  rw [u1AlphaOpt_def]; simp

@[simp]
theorem u1AlphaOpt_one_apply (u01 u10 hf : ℝ) :
    u1AlphaOpt u01 u10 hf 1 =
      1 / 2 * (1 - (u01 - u10) / Real.sqrt ((u01 - u10) ^ 2 + hf ^ 2)) := by
  rw [u1AlphaOpt_def]; simp

/-- The optimal direction `u1AlphaOpt` always lies in `lpDirectionSphere 1 1`. -/
theorem u1AlphaOpt_mem_lpDirectionSphere (u01 u10 hf : ℝ) :
    u1AlphaOpt u01 u10 hf ∈ lpDirectionSphere 1 1 := by
  set d := Real.sqrt ((u01 - u10) ^ 2 + hf ^ 2)
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have habs_le : |u01 - u10| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg hf])
  have hratio : |(u01 - u10) / d| ≤ 1 := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
      rwa [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
  obtain ⟨hr1, hr2⟩ := abs_le.mp hratio
  rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff]
  refine ⟨⟨by simp; linarith, by simp; linarith⟩, ?_⟩
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  simp only [u1AlphaOpt_zero_apply, u1AlphaOpt_one_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

private lemma u1_form_le_u1StepVal {u01 u10 hf : ℝ}
    {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ lpDirectionSphere 1 1) :
    α 0 * u01 + α 1 * u10 + hf * Real.sqrt (α 0 * α 1) ≤ u1StepVal u01 u10 hf := by
  rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff] at hα
  have hnorm := hα.2
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two] at hnorm
  simp only [Real.norm_eq_abs, abs_of_nonneg hα.1.1, abs_of_nonneg hα.1.2] at hnorm
  set t := α 0 - α 1
  have ha0 : α 0 = (1 + t) / 2 := by dsimp [t]; linarith
  have ha1 : α 1 = (1 - t) / 2 := by dsimp [t]; linarith
  have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith [hα.1.1, hα.1.2]
  have hprod : 2 * Real.sqrt (α 0 * α 1) = Real.sqrt (1 - t ^ 2) := by
    rw [ha0, ha1, show (1 + t) / 2 * ((1 - t) / 2) = (1 / 2) ^ 2 * (1 - t ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]; ring
  set d := Real.sqrt ((u01 - u10) ^ 2 + hf ^ 2)
  have hcs : ((u01 - u10) * t + hf * Real.sqrt (1 - t ^ 2)) ^ 2 ≤ d ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hid : (u01 - u10) ^ 2 + hf ^ 2 -
        ((u01 - u10) * t + hf * Real.sqrt (1 - t ^ 2)) ^ 2 =
        ((u01 - u10) * Real.sqrt (1 - t ^ 2) - hf * t) ^ 2 +
          ((u01 - u10) ^ 2 + hf ^ 2) * (1 - t ^ 2 - (Real.sqrt (1 - t ^ 2)) ^ 2) := by ring
    rw [Real.sq_sqrt h1mt] at hid
    nlinarith [sq_nonneg ((u01 - u10) * Real.sqrt (1 - t ^ 2) - hf * t)]
  have hlin_le : (u01 - u10) * t + hf * Real.sqrt (1 - t ^ 2) ≤ d := by
    by_cases hneg : (u01 - u10) * t + hf * Real.sqrt (1 - t ^ 2) ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · push Not at hneg
      have hsq : ((u01 - u10) * t + hf * Real.sqrt (1 - t ^ 2)) ≤ Real.sqrt (d ^ 2) :=
        (Real.sqrt_sq hneg.le).symm.trans_le (Real.sqrt_le_sqrt hcs)
      rwa [Real.sqrt_sq (Real.sqrt_nonneg _)] at hsq
  rw [u1StepVal_def]
  have heq : 2 * (α 0 * u01 + α 1 * u10 + hf * Real.sqrt (α 0 * α 1)) - (u01 + u10) =
      (u01 - u10) * t + hf * Real.sqrt (1 - t ^ 2) := by rw [← hprod, ha0, ha1]; ring
  linarith

private lemma u1_form_at_alphaOpt (u01 u10 : ℝ) {hf : ℝ} (hhf : 0 ≤ hf) :
    u1AlphaOpt u01 u10 hf 0 * u01 + u1AlphaOpt u01 u10 hf 1 * u10 +
      hf * Real.sqrt (u1AlphaOpt u01 u10 hf 0 * u1AlphaOpt u01 u10 hf 1) =
      u1StepVal u01 u10 hf := by
  set d := Real.sqrt ((u01 - u10) ^ 2 + hf ^ 2)
  rw [u1AlphaOpt_zero_apply, u1AlphaOpt_one_apply, u1StepVal_def]
  change 1 / 2 * (1 + (u01 - u10) / d) * u01 + 1 / 2 * (1 - (u01 - u10) / d) * u10 +
    hf * Real.sqrt ((1 / 2 * (1 + (u01 - u10) / d)) * (1 / 2 * (1 - (u01 - u10) / d))) =
    1 / 2 * (u01 + u10 + d)
  by_cases hd0 : d = 0
  · have hsq0 : (u01 - u10) ^ 2 + hf ^ 2 = 0 := by
      have hsqd := congrArg (· ^ 2) hd0
      rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at hsqd
    have hu_eq : u01 - u10 = 0 := by nlinarith [sq_nonneg (u01 - u10), sq_nonneg hf]
    have hhf0 : hf = 0 := by nlinarith [sq_nonneg (u01 - u10), sq_nonneg hf]
    rw [hd0, hu_eq, hhf0]
    simp only [div_zero, add_zero, sub_zero, mul_one]; ring
  · have hd_pos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
    have hd_sq : d ^ 2 = (u01 - u10) ^ 2 + hf ^ 2 := Real.sq_sqrt (by positivity)
    have hprod : (1 / 2 * (1 + (u01 - u10) / d)) * (1 / 2 * (1 - (u01 - u10) / d)) =
        (hf / (2 * d)) ^ 2 := by field_simp [hd_pos.ne']; linarith
    rw [hprod, Real.sqrt_sq (div_nonneg hhf (by positivity))]
    field_simp [hd_pos.ne']; linarith

private lemma duSchemeOp_mul_gridStep_eq {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hAne : A.Nonempty) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : InterpFamily)
    {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) {R : ℝ}
    (hbd : ∀ α ∈ A, g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) ≤ R)
    (hrhs : duSchemeRhs A f g N x u = R) :
    gridStep N * duSchemeOp A f g N x t u = R - t := by
  have hh := gridStep_pos hN
  have hbdd : BddAbove
      ((fun α ↦ g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1)) '' A) :=
    ⟨R, by rintro _ ⟨α, hα, rfl⟩; exact hbd α hα⟩
  have hbdd_op : BddAbove
      ((fun α ↦ (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1)) '' A) :=
    ⟨(R - t) / gridStep N, by
      rintro _ ⟨α, hα, rfl⟩; dsimp only
      have h1 := hbd α hα
      rw [show (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1) =
        (g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) - t) / gridStep N by
        field_simp [hh.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hh.le⟩
  rw [duSchemeOp_def, ← hrhs, duSchemeRhs_def]
  have hs_eq : sSup ((fun α ↦ (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1)) '' A) =
      (sSup ((fun α ↦ g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1)) '' A) - t) /
        gridStep N := by
    refine le_antisymm (csSup_le (hAne.image _) ?_) ?_
    · rintro _ ⟨α, hα, rfl⟩; dsimp only
      have hle := le_csSup hbdd ⟨α, hα, rfl⟩; dsimp only at hle
      rw [show (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1) =
        (g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) - t) / gridStep N by
        field_simp [hh.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hh.le
    · rw [div_le_iff₀ hh, sub_le_iff_le_add]
      refine csSup_le (hAne.image _) ?_
      rintro _ ⟨α, hα, rfl⟩; dsimp only
      have hle := le_csSup hbdd_op ⟨α, hα, rfl⟩; dsimp only at hle
      rw [show g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) =
        ((g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1)) * gridStep N + t by
        field_simp [hh.ne']; ring]
      nlinarith
  rw [hs_eq]; field_simp [hh.ne']

/-- Closed-form characterisation of `duSchemeRhs`, attainment at `u1AlphaOpt`, and residual
identity for the $U_1$ scheme. -/
theorem duSchemeRhs_linCell_lp1 {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : 0 ≤ f x) :
    let u01 := u (x - vec2 (gridStep N) 0)
    let u10 := u (x - vec2 0 (gridStep N))
    let hfVal := gridStep N * f x
    duSchemeRhs (lpDirectionSphere 1 1) f linCellInterp N x u = u1StepVal u01 u10 hfVal ∧
    u1AlphaOpt u01 u10 hfVal ∈ lpDirectionSphere 1 1 ∧
    linCellInterp N x (u1AlphaOpt u01 u10 hfVal) u +
      hfVal * Real.sqrt (u1AlphaOpt u01 u10 hfVal 0 * u1AlphaOpt u01 u10 hfVal 1) =
      u1StepVal u01 u10 hfVal ∧
    gridStep N * duSchemeOp (lpDirectionSphere 1 1) f linCellInterp N x (u x) u =
      u1StepVal u01 u10 hfVal - u x := by
  intro u01 u10 hfVal
  have hh := gridStep_pos hN
  have hopt_mem := u1AlphaOpt_mem_lpDirectionSphere u01 u10 hfVal
  have hopt_eq : linCellInterp N x (u1AlphaOpt u01 u10 hfVal) u +
      hfVal * Real.sqrt (u1AlphaOpt u01 u10 hfVal 0 * u1AlphaOpt u01 u10 hfVal 1) =
      u1StepVal u01 u10 hfVal := by
    rw [linCellInterp_eq_of_mem_lp1 hopt_mem u]
    exact u1_form_at_alphaOpt u01 u10 (mul_nonneg hh.le hf)
  have hbd : ∀ α ∈ lpDirectionSphere 1 1,
      linCellInterp N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) ≤
        u1StepVal u01 u10 hfVal := fun α hα ↦ by
    rw [linCellInterp_eq_of_mem_lp1 hα u]; exact u1_form_le_u1StepVal hα
  have hrhs_eq : duSchemeRhs (lpDirectionSphere 1 1) f linCellInterp N x u =
      u1StepVal u01 u10 hfVal := by
    rw [duSchemeRhs_def]
    refine le_antisymm ?_
      (le_csSup ⟨u1StepVal u01 u10 hfVal, by rintro _ ⟨α, hα, rfl⟩; exact hbd α hα⟩
        ⟨u1AlphaOpt u01 u10 hfVal, hopt_mem, hopt_eq⟩)
    exact csSup_le ((isCompactDirectionSet_lpDirectionSphere le_rfl).nonempty.image _)
      (by rintro _ ⟨α, hα, rfl⟩; exact hbd α hα)
  exact ⟨hrhs_eq, hopt_mem, hopt_eq, duSchemeOp_mul_gridStep_eq
    (isCompactDirectionSet_lpDirectionSphere le_rfl).nonempty f linCellInterp hN x (u x) u
    hbd hrhs_eq⟩

/-- Paper's typographical `α*` in `(eq:u1)` omitting the square root in the denominator. -/
def u1AlphaPaper (u01 u10 hf : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let d2 := (u01 - u10) ^ 2 + hf ^ 2
  vec2 (1 / 2 * (1 + (u01 - u10) / d2)) (1 / 2 * (1 - (u01 - u10) / d2))

/-- Definitional unfolding of `u1AlphaPaper`. -/
theorem u1AlphaPaper_def (u01 u10 hf : ℝ) :
    u1AlphaPaper u01 u10 hf =
      let d2 := (u01 - u10) ^ 2 + hf ^ 2
      vec2 (1 / 2 * (1 + (u01 - u10) / d2)) (1 / 2 * (1 - (u01 - u10) / d2)) := by rfl

/-- Erratum witness for `(eq:u1)`: at $(u_0^0, u_0^1, u_1^0, h f) = (0, 3, 1, 2)$, the paper's
denominator $(u_0^1 - u_1^0)^2 + (hf)^2$ yields a feasible direction in $A_1(1)$ whose objective
value is strictly smaller than `duSchemeRhs`. -/
theorem u1AlphaPaper_not_optimal :
    let x := vec2 (1 : ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 + 3 * z 1
    u1AlphaPaper 3 1 2 ∈ lpDirectionSphere 1 1 ∧
    linCellInterp 1 x (u1AlphaPaper 3 1 2) u +
      gridStep 1 * f x * Real.sqrt (u1AlphaPaper 3 1 2 0 * u1AlphaPaper 3 1 2 1) <
      duSchemeRhs (lpDirectionSphere 1 1) f linCellInterp 1 x u := by
  intro x f u
  have hu10 : u (x - vec2 0 (gridStep 1)) = 1 := by simp [u, x, gridStep_def]
  have hu01 : u (x - vec2 (gridStep 1) 0) = 3 := by simp [u, x, gridStep_def]
  have hrhs := (duSchemeRhs_linCell_lp1 (N := 1) le_rfl (x := x) (f := f) (u := u)
    (by norm_num [f])).1
  rw [hu10, hu01] at hrhs
  have hmem : u1AlphaPaper 3 1 2 ∈ lpDirectionSphere 1 1 := by
    rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [u1AlphaPaper_def, vec2_zero_apply, vec2_one_apply, Real.norm_eq_abs]; norm_num
  refine ⟨hmem, ?_⟩
  rw [linCellInterp_eq_of_mem_lp1 hmem u, hu10, hu01, hrhs, u1StepVal_def]
  have ha0 : u1AlphaPaper 3 1 2 0 = 5 / 8 := by rw [u1AlphaPaper_def, vec2_zero_apply]; norm_num
  have ha1 : u1AlphaPaper 3 1 2 1 = 3 / 8 := by rw [u1AlphaPaper_def, vec2_one_apply]; norm_num
  have hh1 : gridStep 1 = 1 := by simp [gridStep_def]
  rw [ha0, ha1, hh1, one_mul]
  dsimp [f]
  have hsqrt15 : Real.sqrt (5 / 8 * (3 / 8)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt8 : (28 / 10 : ℝ) < Real.sqrt ((3 - 1) ^ 2 + 2 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-- Erratum witness for the residual sign in `(eq:u1)`: `u11 - u1StepVal` differs from
`gridStep N * duSchemeOp` whenever `u11 ≠ u1StepVal`. -/
theorem u1ResidualPaper_ne {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : 0 ≤ f x)
    (hne : u x ≠ u1StepVal (u (x - vec2 (gridStep N) 0)) (u (x - vec2 0 (gridStep N)))
      (gridStep N * f x)) :
    u x - u1StepVal (u (x - vec2 (gridStep N) 0)) (u (x - vec2 0 (gridStep N)))
      (gridStep N * f x) ≠
      gridStep N * duSchemeOp (lpDirectionSphere 1 1) f linCellInterp N x (u x) u := by
  have hop := (duSchemeRhs_linCell_lp1 hN (x := x) (f := f) (u := u) hf).2.2.2
  rw [hop]; intro heq; exact hne (by linarith)

/-- Closed-form update value $U_\infty(u_0^0, u_0^1, u_1^0, hf)$ for the $Du$-based scheme on
$A_\infty(1)$. -/
def uInfStepVal (u00 u01 u10 hf : ℝ) : ℝ :=
  let ustar := max u01 u10
  if 2 * (ustar - u00) > |hf| then ustar + hf ^ 2 / (4 * (ustar - u00))
  else u00 + hf

/-- Definitional unfolding of `uInfStepVal`. -/
theorem uInfStepVal_def (u00 u01 u10 hf : ℝ) :
    uInfStepVal u00 u01 u10 hf =
      let ustar := max u01 u10
      if 2 * (ustar - u00) > |hf| then ustar + hf ^ 2 / (4 * (ustar - u00))
      else u00 + hf := by rfl

/-- Optimal direction $\bm\alpha^*$ attaining the $U_\infty$ supremum on $A_\infty(1)$ (restoring
the missing square on the off-diagonal component in `(eq:uinf)`). -/
def uInfAlphaOpt (u00 u01 u10 hf : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if u01 ≥ u10 ∧ 2 * (u01 - u00) > |hf| then
    vec2 1 ((hf / (2 * (u01 - u00))) ^ 2)
  else if u10 > u01 ∧ 2 * (u10 - u00) > |hf| then
    vec2 ((hf / (2 * (u10 - u00))) ^ 2) 1
  else
    vec2 1 1

/-- Definitional unfolding of `uInfAlphaOpt`. -/
theorem uInfAlphaOpt_def (u00 u01 u10 hf : ℝ) :
    uInfAlphaOpt u00 u01 u10 hf =
      if u01 ≥ u10 ∧ 2 * (u01 - u00) > |hf| then
        vec2 1 ((hf / (2 * (u01 - u00))) ^ 2)
      else if u10 > u01 ∧ 2 * (u10 - u00) > |hf| then
        vec2 ((hf / (2 * (u10 - u00))) ^ 2) 1
      else
        vec2 1 1 := by rfl

/-- Coordinate characterisation of the positive-quadrant $\ell^\infty$ unit sphere
`lpDirectionSphere ⊤ 1`. -/
theorem mem_lpDirectionSphere_top_iff {α : EuclideanSpace ℝ (Fin 2)} :
    α ∈ lpDirectionSphere ⊤ 1 ↔
      0 ≤ α 0 ∧ α 0 ≤ 1 ∧ 0 ≤ α 1 ∧ α 1 ≤ 1 ∧ (α 0 = 1 ∨ α 1 = 1) := by
  have hsup_eq (h0 : 0 ≤ α 0) (h1 : 0 ≤ α 1) :
      ‖WithLp.toLp ⊤ (WithLp.ofLp α)‖ = max (α 0) (α 1) := by
    rw [PiLp.norm_eq_ciSup]
    have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ (WithLp.ofLp α)) i‖) :=
      (Set.finite_range _).bddAbove
    refine le_antisymm (ciSup_le fun i ↦ by
      fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg h1]) ?_
    exact max_le (by simpa [Real.norm_eq_abs, abs_of_nonneg h0] using le_ciSup hbdd (0 : Fin 2))
      (by simpa [Real.norm_eq_abs, abs_of_nonneg h1] using le_ciSup hbdd (1 : Fin 2))
  constructor
  · intro hα
    obtain ⟨h0, h0', h1, h1', _⟩ := lpDirectionSphere_bounds (r := ⊤) le_top hα
    rw [mem_lpDirectionSphere_iff, hsup_eq h0 h1] at hα
    rcases max_choice (α 0) (α 1) with h | h
    · exact ⟨h0, h0', h1, h1', Or.inl (by linarith)⟩
    · exact ⟨h0, h0', h1, h1', Or.inr (by linarith)⟩
  · rintro ⟨h0, h0', h1, h1', h1eq⟩
    rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff, hsup_eq h0 h1]
    refine ⟨⟨h0, h1⟩, le_antisymm (max_le h0' h1') ?_⟩
    rcases h1eq with h | h <;> simp [h]

/-- The optimal direction `uInfAlphaOpt` always lies in `lpDirectionSphere ⊤ 1`. -/
theorem uInfAlphaOpt_mem_lpDirectionSphere (u00 u01 u10 hf : ℝ) :
    uInfAlphaOpt u00 u01 u10 hf ∈ lpDirectionSphere ⊤ 1 := by
  have hsq_le (a b : ℝ) (h : |a| < b) : (a / b) ^ 2 ≤ 1 := by
    have hb : 0 < b := (abs_nonneg a).trans_lt h
    have habs : |a / b| < 1 := by rwa [abs_div, abs_of_pos hb, div_lt_one hb]
    have : (a / b) ^ 2 = |a / b| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (a / b)]
  rw [uInfAlphaOpt_def, mem_lpDirectionSphere_top_iff]
  split_ifs with h1 h2
  · simp [sq_nonneg, hsq_le hf (2 * (u01 - u00)) h1.2]
  · simp [sq_nonneg, hsq_le hf (2 * (u10 - u00)) h2.2]
  · simp

private lemma uInf_edge_le {u00 ustar hf s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hhf : 0 ≤ hf) :
    s * u00 + (1 - s) * ustar + hf * Real.sqrt s ≤
      if 2 * (ustar - u00) > hf then ustar + hf ^ 2 / (4 * (ustar - u00)) else u00 + hf := by
  split_ifs with hcond
  · have hD : 0 < ustar - u00 := by linarith
    have hss : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs0
    have hrhs : 4 * (ustar - u00) * (ustar + hf ^ 2 / (4 * (ustar - u00))) =
        4 * (ustar - u00) * ustar + hf ^ 2 := by field_simp [hD.ne']
    have hid : 4 * (ustar - u00) * ustar + hf ^ 2 -
        4 * (ustar - u00) * (s * u00 + (1 - s) * ustar + hf * Real.sqrt s) =
        (2 * (ustar - u00) * Real.sqrt s - hf) ^ 2 := by
      calc 4 * (ustar - u00) * ustar + hf ^ 2 -
          4 * (ustar - u00) * (s * u00 + (1 - s) * ustar + hf * Real.sqrt s)
          = 4 * (ustar - u00) * ustar + hf ^ 2 -
              4 * (ustar - u00) * ((Real.sqrt s) ^ 2 * u00 +
                (1 - (Real.sqrt s) ^ 2) * ustar + hf * Real.sqrt s) := by rw [hss]
        _ = (2 * (ustar - u00) * Real.sqrt s - hf) ^ 2 := by ring
    have hmul : 4 * (ustar - u00) * (s * u00 + (1 - s) * ustar + hf * Real.sqrt s) ≤
        4 * (ustar - u00) * (ustar + hf ^ 2 / (4 * (ustar - u00))) := by
      rw [hrhs]; linarith [sq_nonneg (2 * (ustar - u00) * Real.sqrt s - hf), hid]
    exact le_of_mul_le_mul_left hmul (by linarith)
  · have hsqrt0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
    have hsqrt1 : Real.sqrt s ≤ 1 := (Real.sqrt_le_sqrt hs1).trans_eq Real.sqrt_one
    have hss : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs0
    have hfac : u00 + hf - (s * u00 + (1 - s) * ustar + hf * Real.sqrt s) =
        (1 - Real.sqrt s) * (hf - (1 + Real.sqrt s) * (ustar - u00)) := by
      calc u00 + hf - (s * u00 + (1 - s) * ustar + hf * Real.sqrt s)
          = u00 + hf - ((Real.sqrt s) ^ 2 * u00 + (1 - (Real.sqrt s) ^ 2) * ustar +
              hf * Real.sqrt s) := by rw [hss]
        _ = (1 - Real.sqrt s) * (hf - (1 + Real.sqrt s) * (ustar - u00)) := by ring
    have h2 : 0 ≤ hf - (1 + Real.sqrt s) * (ustar - u00) := by
      by_cases hD : 0 ≤ ustar - u00
      · linarith [mul_le_mul_of_nonneg_right (show 1 + Real.sqrt s ≤ 2 by linarith) hD]
      · push Not at hD; linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith) hD.le]
    linarith [mul_nonneg (sub_nonneg.mpr hsqrt1) h2]

private lemma uInf_form_le_uInfStepVal {u00 u01 u10 hf : ℝ} (hhf : 0 ≤ hf)
    {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ lpDirectionSphere ⊤ 1) :
    (α 0 + α 1 - 1) * u00 + (1 - α 0) * u10 + (1 - α 1) * u01 + hf * Real.sqrt (α 0 * α 1) ≤
      uInfStepVal u00 u01 u10 hf := by
  rw [mem_lpDirectionSphere_top_iff] at hα
  rcases hα with ⟨h0, h0', h1, h1', h1eq⟩
  rw [uInfStepVal_def, abs_of_nonneg hhf]
  set ustar := max u01 u10
  rcases h1eq with ha0 | ha1
  · have hle1 : (α 0 + α 1 - 1) * u00 + (1 - α 0) * u10 + (1 - α 1) * u01 +
        hf * Real.sqrt (α 0 * α 1) ≤ α 1 * u00 + (1 - α 1) * ustar + hf * Real.sqrt (α 1) := by
      rw [ha0]; simp only [one_mul, sub_self, zero_mul, add_zero, add_sub_cancel_left]
      gcongr; exact le_max_left u01 u10
    exact hle1.trans (uInf_edge_le h1 h1' hhf)
  · have hle1 : (α 0 + α 1 - 1) * u00 + (1 - α 0) * u10 + (1 - α 1) * u01 +
        hf * Real.sqrt (α 0 * α 1) ≤ α 0 * u00 + (1 - α 0) * ustar + hf * Real.sqrt (α 0) := by
      rw [ha1]; simp only [mul_one, sub_self, zero_mul, add_zero, add_sub_cancel_right]
      gcongr; exact le_max_right u01 u10
    exact hle1.trans (uInf_edge_le h0 h0' hhf)

private lemma uInf_form_at_alphaOpt (u00 u01 u10 : ℝ) {hf : ℝ} (hhf : 0 ≤ hf) :
    let α := uInfAlphaOpt u00 u01 u10 hf
    (α 0 + α 1 - 1) * u00 + (1 - α 0) * u10 + (1 - α 1) * u01 + hf * Real.sqrt (α 0 * α 1) =
      uInfStepVal u00 u01 u10 hf := by
  intro α; dsimp only [α]
  rw [uInfAlphaOpt_def, uInfStepVal_def, abs_of_nonneg hhf]
  split_ifs with h1 h2
  · have hmax : max u01 u10 = u01 := max_eq_left h1.1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hmax]; exact h1.2) h, hmax]
    simp only [vec2_zero_apply, vec2_one_apply, one_mul, sub_self, zero_mul, add_zero,
      add_sub_cancel_left]
    have hD : 0 < u01 - u00 := by linarith
    rw [Real.sqrt_sq (div_nonneg hhf (by linarith))]; field_simp [hD.ne']; ring
  · have hlt : u01 < u10 := by
      by_contra! hle; exact h1 ⟨hle, by linarith [max_eq_left hle]⟩
    have hmax : max u01 u10 = u10 := max_eq_right hlt.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hmax]; exact h2.2) h, hmax]
    simp only [vec2_zero_apply, vec2_one_apply, mul_one, sub_self, zero_mul, add_zero,
      add_sub_cancel_right]
    have hD : 0 < u10 - u00 := by linarith
    rw [Real.sqrt_sq (div_nonneg hhf (by linarith))]; field_simp [hD.ne']; ring
  · have hcond_false : ¬ (2 * (max u01 u10 - u00) > hf) := fun hgt ↦ by
      by_cases hle : u01 ≥ u10
      · exact h1 ⟨hle, by simpa [max_eq_left hle] using hgt⟩
      · push Not at hle; exact h2 ⟨hle, by simpa [max_eq_right hle.le] using hgt⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond_false]
    simp only [vec2_zero_apply, vec2_one_apply, sub_self, zero_mul, mul_one, Real.sqrt_one]; ring

/-- Closed-form characterisation of `duSchemeRhs`, attainment at `uInfAlphaOpt`, and residual
identity for the $U_\infty$ scheme. -/
theorem duSchemeRhs_linCell_lpTop {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : 0 ≤ f x) :
    let u00 := u (x - vec2 (gridStep N) (gridStep N))
    let u01 := u (x - vec2 (gridStep N) 0)
    let u10 := u (x - vec2 0 (gridStep N))
    let hfVal := gridStep N * f x
    duSchemeRhs (lpDirectionSphere ⊤ 1) f linCellInterp N x u =
      uInfStepVal u00 u01 u10 hfVal ∧
    uInfAlphaOpt u00 u01 u10 hfVal ∈ lpDirectionSphere ⊤ 1 ∧
    linCellInterp N x (uInfAlphaOpt u00 u01 u10 hfVal) u +
      hfVal * Real.sqrt (uInfAlphaOpt u00 u01 u10 hfVal 0 * uInfAlphaOpt u00 u01 u10 hfVal 1) =
      uInfStepVal u00 u01 u10 hfVal ∧
    gridStep N * duSchemeOp (lpDirectionSphere ⊤ 1) f linCellInterp N x (u x) u =
      uInfStepVal u00 u01 u10 hfVal - u x := by
  intro u00 u01 u10 hfVal
  have hh := gridStep_pos hN
  have hhf : 0 ≤ hfVal := mul_nonneg hh.le hf
  have hopt_mem := uInfAlphaOpt_mem_lpDirectionSphere u00 u01 u10 hfVal
  have hopt_eq : linCellInterp N x (uInfAlphaOpt u00 u01 u10 hfVal) u +
      hfVal * Real.sqrt (uInfAlphaOpt u00 u01 u10 hfVal 0 * uInfAlphaOpt u00 u01 u10 hfVal 1) =
      uInfStepVal u00 u01 u10 hfVal := by
    rw [linCellInterp_apply]; exact uInf_form_at_alphaOpt u00 u01 u10 hhf
  have hbd : ∀ α ∈ lpDirectionSphere ⊤ 1,
      linCellInterp N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) ≤
        uInfStepVal u00 u01 u10 hfVal := fun α hα ↦ by
    rw [linCellInterp_apply]; exact uInf_form_le_uInfStepVal hhf hα
  have hrhs_eq : duSchemeRhs (lpDirectionSphere ⊤ 1) f linCellInterp N x u =
      uInfStepVal u00 u01 u10 hfVal := by
    rw [duSchemeRhs_def]
    refine le_antisymm ?_
      (le_csSup ⟨uInfStepVal u00 u01 u10 hfVal, by rintro _ ⟨α, hα, rfl⟩; exact hbd α hα⟩
        ⟨uInfAlphaOpt u00 u01 u10 hfVal, hopt_mem, hopt_eq⟩)
    exact csSup_le ((isCompactDirectionSet_lpDirectionSphere le_top).nonempty.image _)
      (by rintro _ ⟨α, hα, rfl⟩; exact hbd α hα)
  exact ⟨hrhs_eq, hopt_mem, hopt_eq, duSchemeOp_mul_gridStep_eq
    (isCompactDirectionSet_lpDirectionSphere le_top).nonempty f linCellInterp hN x (u x) u
    hbd hrhs_eq⟩

/-- Paper's typographical `α*` in `(eq:uinf)` omitting the square on the ratio. -/
def uInfAlphaPaper (u00 u01 u10 hf : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if u01 ≥ u10 ∧ 2 * (u01 - u00) > |hf| then vec2 1 (hf / (2 * (u01 - u00)))
  else if u10 > u01 ∧ 2 * (u10 - u00) > |hf| then vec2 (hf / (2 * (u10 - u00))) 1
  else vec2 1 1

/-- Definitional unfolding of `uInfAlphaPaper`. -/
theorem uInfAlphaPaper_def (u00 u01 u10 hf : ℝ) :
    uInfAlphaPaper u00 u01 u10 hf =
      if u01 ≥ u10 ∧ 2 * (u01 - u00) > |hf| then vec2 1 (hf / (2 * (u01 - u00)))
      else if u10 > u01 ∧ 2 * (u10 - u00) > |hf| then vec2 (hf / (2 * (u10 - u00))) 1
      else vec2 1 1 := by rfl

/-- Erratum witness for `(eq:uinf)`: at $(u_0^0, u_0^1, u_1^0, hf) = (0, 2, 1, 1)$, the paper's
unsquared candidate $(1, 1/4)$ gives $2 < 17/8 = U_\infty$. -/
theorem uInfAlphaPaper_not_optimal :
    let x := vec2 (1 : ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 + 2 * z 1
    uInfAlphaPaper 0 2 1 1 ∈ lpDirectionSphere ⊤ 1 ∧
    linCellInterp 1 x (uInfAlphaPaper 0 2 1 1) u +
      gridStep 1 * f x * Real.sqrt (uInfAlphaPaper 0 2 1 1 0 * uInfAlphaPaper 0 2 1 1 1) = 2 ∧
    (2 : ℝ) < duSchemeRhs (lpDirectionSphere ⊤ 1) f linCellInterp 1 x u ∧
    duSchemeRhs (lpDirectionSphere ⊤ 1) f linCellInterp 1 x u = 17 / 8 := by
  intro x f u
  have hu00 : u (x - vec2 (gridStep 1) (gridStep 1)) = 0 := by simp [u, x, gridStep_def]
  have hu10 : u (x - vec2 0 (gridStep 1)) = 1 := by simp [u, x, gridStep_def]
  have hu01 : u (x - vec2 (gridStep 1) 0) = 2 := by simp [u, x, gridStep_def]
  have hopt_eq : uInfAlphaPaper 0 2 1 1 = vec2 1 (1 / 4) := by
    rw [uInfAlphaPaper_def]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (And.intro (by norm_num) (by norm_num)) h]
    norm_num
  have hmem : uInfAlphaPaper 0 2 1 1 ∈ lpDirectionSphere ⊤ 1 := by
    rw [hopt_eq, mem_lpDirectionSphere_top_iff]; norm_num
  have hrhs := (duSchemeRhs_linCell_lpTop (N := 1) le_rfl (x := x) (f := f) (u := u)
    (by norm_num [f])).1
  rw [hu00, hu01, hu10] at hrhs
  have hrhs_val : uInfStepVal 0 2 1 (gridStep 1 * f x) = 17 / 8 := by
    rw [uInfStepVal_def]
    simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f]; norm_num
  refine ⟨hmem, ?_, by rw [hrhs, hrhs_val]; norm_num, hrhs.trans hrhs_val⟩
  rw [linCellInterp_apply, hopt_eq, hu00, hu10, hu01]
  simp only [vec2_zero_apply, vec2_one_apply, gridStep_def, Nat.cast_one, div_one, one_mul, f]
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Erratum witness for the residual sign in `(eq:uinf)`: `u11 - uInfStepVal` differs from
`gridStep N * duSchemeOp` whenever `u11 ≠ uInfStepVal`. -/
theorem uInfResidualPaper_ne {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : 0 ≤ f x)
    (hne : u x ≠ uInfStepVal (u (x - vec2 (gridStep N) (gridStep N)))
      (u (x - vec2 (gridStep N) 0)) (u (x - vec2 0 (gridStep N))) (gridStep N * f x)) :
    u x - uInfStepVal (u (x - vec2 (gridStep N) (gridStep N)))
      (u (x - vec2 (gridStep N) 0)) (u (x - vec2 0 (gridStep N))) (gridStep N * f x) ≠
      gridStep N * duSchemeOp (lpDirectionSphere ⊤ 1) f linCellInterp N x (u x) u := by
  have hop := (duSchemeRhs_linCell_lpTop hN (x := x) (f := f) (u := u) hf).2.2.2
  rw [hop]; intro heq; exact hne (by linarith)

end Papers.arxiv_2103_16537
