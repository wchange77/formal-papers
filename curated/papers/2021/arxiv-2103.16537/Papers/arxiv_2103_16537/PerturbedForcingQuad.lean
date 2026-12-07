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
public import Papers.arxiv_2103_16537.ValueFunctionPaths
public import Papers.arxiv_2103_16537.ValueFunctionProperties
public import Papers.arxiv_2103_16537.ViscosityHJB
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu
public import Papers.arxiv_2103_16537.SchemeFrameworkQuad
public import Papers.arxiv_2103_16537.ProposedSchemesPart1
public import Papers.arxiv_2103_16537.PerturbedForcingDu

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Perturbed-Forcing Convergence for Causal $D(u^2)$ Schemes

Barles–Souganidis uniform grid convergence for causal $u$-interpolated and $v = u^2$-interpolated
$D(u^2)$ monotone schemes (`quadSqrtInterp G`) driven by bounded, locally uniformly convergent
perturbed forcing sequences `fSeq`, covering the explicit linear-cell schemes $V_1$ and $V_\infty$
(`arXiv:2103.16537`, Section 4.2 and Section 5.2).

## Main declarations

* `Papers.arxiv_2103_16537.duSqScheme_upperHalfRelaxed_subsolution_pos_of_perturbedForcing`,
  `duSqScheme_quadInterp_upperHalfRelaxed_subsolution_pos_of_perturbedForcing`: positive-locus
  Barles–Souganidis subsolution consistency for $u$- and $u^2$-interpolated $D(u^2)$ schemes with
  perturbed forcing.
* `Papers.arxiv_2103_16537.duSqScheme_convergesOnGrid_of_perturbedForcing`,
  `duSqScheme_quadInterp_convergesOnGrid_of_perturbedForcing`: uniform grid convergence for causal
  $D(u^2)$ schemes with perturbed forcing.
* `Papers.arxiv_2103_16537.duSqScheme_quadLinCell_lp_convergesOnGrid_of_perturbedForcing`,
  `duSqScheme_quadLinCell_lp1_convergesOnGrid_of_perturbedForcing`,
  `duSqScheme_quadLinCell_lpTop_convergesOnGrid_of_perturbedForcing`: perturbed-forcing convergence
  for $v = u^2$-interpolated linear-cell schemes on $\ell^r$ spheres, including $V_1$ and
  $V_\infty$.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal

private lemma strictTouchesFromAbove_add_norm_sq_cInfty {u φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (ht : TauCeti.PDE.TouchesFromAboveOn hjbDomain u φ x₀) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ TauCeti.PDE.StrictTouchesFromAboveOn hjbDomain u ψ x₀ ∧
      ∇ ψ x₀ = ∇ φ x₀ := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have hsq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) := by
    have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - x₀) :=
      contDiff_id.sub contDiff_const
    simpa [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
  refine ⟨hφ.add hsq_cd, ?_, ?_⟩
  · rw [TauCeti.PDE.strictTouchesFromAboveOn_iff]
    refine ⟨ht.1, by simp [ht.2.1], ht.2.2.mono fun y hy hne ↦ ?_⟩
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  · change ∇ (φ + fun y ↦ ‖y - x₀‖ ^ 2) x₀ = ∇ φ x₀
    rw [TauCeti.gradient_add (hφ.differentiable (by simp) x₀)
        (hsq_cd.differentiable (by simp) x₀),
      TauCeti.gradient_norm_sq_sub x₀ x₀, sub_self, smul_zero, add_zero]

private lemma tendsto_backward_diff_quotient_cInfty {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ α₀ : EuclideanSpace ℝ (Fin 2)} {ySeq αSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    {hSeq : ℕ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hy : Tendsto ySeq atTop (𝓝 x₀))
    (hα : Tendsto αSeq atTop (𝓝 α₀)) (hh : Tendsto hSeq atTop (𝓝 0))
    (hh_pos : ∀ k, 0 < hSeq k) :
    Tendsto (fun k ↦ (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k) atTop
      (𝓝 (-⟪∇ ψ x₀, α₀⟫_ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let p₀ := ∇ ψ x₀
  let r_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ψ z - ⟪p₀, z⟫_ℝ
  have hfderiv_r :
      ∀ z, HasFDerivAt r_fn (InnerProductSpace.toDual ℝ _ (∇ ψ z - p₀)) z := fun z ↦ by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hψ.differentiable (by simp) z).hasGradientAt
    have h2 : HasFDerivAt (fun w ↦ ⟪p₀, w⟫_ℝ) (InnerProductSpace.toDual ℝ _ p₀) z :=
      ((innerSL ℝ p₀).hasFDerivAt (x := z)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact (h1.sub h2).congr_fderiv (map_sub _ _ _).symm
  set Cα := ‖α₀‖ + 2
  have hCα : 0 < Cα := by positivity
  have hcont0 : ∀ᶠ z in 𝓝 x₀, ‖∇ ψ z - p₀‖ < ε / (2 * Cα) := by
    have ht :=
      ((hψ.continuous_gradient (by simp)).tendsto x₀).sub (tendsto_const_nhds (x := p₀))
    rw [sub_self] at ht
    exact (ht.eventually
      (Metric.ball_mem_nhds 0 (show 0 < ε / (2 * Cα) by positivity))).mono fun z hz ↦ by
      simpa [dist_zero_right] using hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hcont0
  have hshift_tend : Tendsto (fun k ↦ ySeq k - hSeq k • αSeq k) atTop (𝓝 x₀) := by
    simpa using hy.sub (hh.smul hα)
  have hev := (hy.eventually (Metric.ball_mem_nhds x₀ hδ)).and
    ((hshift_tend.eventually (Metric.ball_mem_nhds x₀ hδ)).and
      (((hα.norm).eventually (Iio_mem_nhds (show ‖α₀‖ < Cα by dsimp [Cα]; linarith))).and
        (((tendsto_const_nhds.inner hα).neg).eventually
          (Metric.ball_mem_nhds (-⟪p₀, α₀⟫_ℝ) (half_pos hε)))))
  refine eventually_atTop.mp (hev.mono fun k ⟨hyk, hsk, hαk, hink⟩ ↦ ?_)
  have hmvt := (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hfderiv_r z).differentiableAt)
    (fun z hz ↦ by
      rw [(hfderiv_r z).fderiv, LinearIsometryEquiv.norm_map]
      exact (hball hz).le) (Metric.mem_ball.mpr hyk) (Metric.mem_ball.mpr hsk)
  have hrem_eq : r_fn (ySeq k - hSeq k • αSeq k) - r_fn (ySeq k) =
      (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) + hSeq k * ⟪p₀, αSeq k⟫_ℝ := by
    dsimp only [r_fn]; rw [inner_sub_right, real_inner_smul_right]; ring
  rw [hrem_eq, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hh_pos k)] at hmvt
  have hquot : |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - (-⟪p₀, αSeq k⟫_ℝ)| ≤
      ε / 2 := by
    have hdiv :
        ((ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) + hSeq k * ⟪p₀, αSeq k⟫_ℝ) / hSeq k =
          (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - (-⟪p₀, αSeq k⟫_ℝ) := by
      field_simp [(hh_pos k).ne']; ring
    rw [← hdiv, abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)]
    refine hmvt.trans ?_
    calc ε / (2 * Cα) * (hSeq k * ‖αSeq k‖)
        ≤ ε / (2 * Cα) * (hSeq k * Cα) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_of_lt hαk) (hh_pos k).le) (by positivity)
      _ = ε / 2 * hSeq k := by field_simp [hCα.ne']
  rw [Real.dist_eq] at hink ⊢
  calc |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - -⟪p₀, α₀⟫_ℝ|
      ≤ |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - -⟪p₀, αSeq k⟫_ℝ| +
          |-⟪p₀, αSeq k⟫_ℝ - -⟪p₀, α₀⟫_ℝ| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hquot hink
    _ = ε := add_halves ε

/-- Positive-locus Barles–Souganidis subsolution consistency for $u$-interpolated $D(u^2)$
schemes with locally uniformly convergent perturbed forcing. -/
theorem duSqScheme_upperHalfRelaxed_subsolution_pos_of_perturbedForcing
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfSeq_nn : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A (fSeq N) g N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, 0 < upperHalfRelaxed uSeq x₀ → ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ →
        TauCeti.PDE.TouchesFromAboveOn hjbDomain (upperHalfRelaxed uSeq) φ x₀ →
          (0 : EReal) ≤ hamiltonianEReal A f x₀ (∇ φ x₀) := by
  intro x₀ hx₀ hx₀_pos φ hφ htouch
  rcases isCompactDirectionSet_iff.mp hA with ⟨_, hA_comp⟩
  rcases isValidInterpFamily_iff.mp hg with ⟨hg_mono, hg_loc, hg_const, hg_sup⟩
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ max M 0 :=
    hbd.mono fun N hN y hy ↦ abs_le.mpr
      ⟨by linarith [(hN y hy).1, le_max_right M 0], (hN y hy).2.trans (le_max_left M 0)⟩
  obtain ⟨hψ_cd, hψ_strict, hψ_grad⟩ := strictTouchesFromAbove_add_norm_sq_cInfty hφ htouch
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
  have hψ_x0 : ψ x₀ = upperHalfRelaxed uSeq x₀ := by
    have heq := (TauCeti.PDE.touchesFromAboveOn_iff.mp htouch).2.1
    dsimp [ψ]; simp [heq]
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, hξ_tend, hmax⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd_abs hψ_cd.continuous hψ_strict
  obtain ⟨C, _, hloc⟩ := isLocalisedInterp_iff.mp hg_loc
  obtain ⟨ω, hω_m, hω_bd⟩ :=
    isSuperlinearInterp_iff.mp hg_sup ψ hψ_cd 1 zero_lt_one
  let ξSeq : ℕ → ℝ := fun k ↦ uSeq (NSeq k) (ySeq k) - ψ (ySeq k)
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  obtain ⟨hh_pos, hh_tend, hCh_tend, hω_tend⟩ :=
    gridStep_modulus_tendsto C hω_m hN_mono fun k ↦ (hy_mem k).1
  have ht_tend : Tendsto (fun k ↦ uSeq (NSeq k) (ySeq k)) atTop (𝓝 (upperHalfRelaxed uSeq x₀)) := by
    have heq : (fun k ↦ uSeq (NSeq k) (ySeq k)) = fun k ↦ ψ (ySeq k) + ξSeq k := by
      ext k; dsimp [ξSeq]; ring
    rw [heq, ← add_zero (upperHalfRelaxed uSeq x₀), ← hψ_x0]
    exact ((hψ_cd.continuous.tendsto x₀).comp hy_tend).add hξ_tend
  have hev_k : ∀ᶠ k in atTop,
      (∀ y ∈ grid01 (NSeq k), 0 ≤ uSeq (NSeq k) y ∧ uSeq (NSeq k) y ≤ M) ∧
      (∀ y ∈ gridInterior (NSeq k), 0 ≤ fSeq (NSeq k) y) ∧
      IsDuSqSchemeSolution A (fSeq (NSeq k)) g (NSeq k) (uSeq (NSeq k)) ∧
      dist (ySeq k) x₀ < r / 2 ∧ C * hSeq k < r / 2 ∧ |ξSeq k| ≤ 1 ∧
      upperHalfRelaxed uSeq x₀ / 2 < uSeq (NSeq k) (ySeq k) := by
    filter_upwards [hN_mono.tendsto_atTop.eventually hbd,
      hN_mono.tendsto_atTop.eventually hfSeq_nn,
      hN_mono.tendsto_atTop.eventually hsol,
      hy_tend.eventually (Metric.ball_mem_nhds x₀ (half_pos hr)),
      hCh_tend.eventually (Iio_mem_nhds (half_pos hr)),
      hξ_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      ht_tend.eventually (Ioi_mem_nhds (half_lt_self hx₀_pos))] with
        k hk1 hk1f hk2 hk3 hk4 hk5 hk6
    exact ⟨hk1, hk1f, hk2, hk3, hk4, (by simpa [Real.dist_eq] using hk5 : |ξSeq k| < 1).le, hk6⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_k
  have hex_α : ∀ m : ℕ, ∃ α ∈ A,
      -hSeq (m + k₀) ≤
        ((ψ (ySeq (m + k₀) - hSeq (m + k₀) • α) + ξSeq (m + k₀) +
            ω (hSeq (m + k₀)) * hSeq (m + k₀)) + uSeq (NSeq (m + k₀)) (ySeq (m + k₀))) /
          (2 * uSeq (NSeq (m + k₀)) (ySeq (m + k₀))) *
            ((ψ (ySeq (m + k₀) - hSeq (m + k₀) • α) - ψ (ySeq (m + k₀))) / hSeq (m + k₀) +
              ω (hSeq (m + k₀))) +
          fSeq (NSeq (m + k₀)) (ySeq (m + k₀)) * Real.sqrt (α 0 * α 1) := by
    intro m
    let k := m + k₀
    rcases hk₀ k (Nat.le_add_left k₀ m) with ⟨hbd_k, hfnn_k, hsol_k, hdy_k, hCh_k, hξ_k, ht_gt⟩
    have hy_int := (hy_mem k).2.1
    have h1N := (hy_mem k).1
    have ht_pos : 0 < uSeq (NSeq k) (ySeq k) := (half_pos hx₀_pos).trans ht_gt
    have hfx_nn : 0 ≤ fSeq (NSeq k) (ySeq k) := hfnn_k (ySeq k) hy_int
    have hM_nn : 0 ≤ max M 0 := le_max_right M 0
    have hg_abs : ∀ α ∈ A, |g (NSeq k) (ySeq k) α (uSeq (NSeq k))| ≤ max M 0 := fun α hα ↦ by
      have hgb := interp_bdd_of_grid01_bdd hg_mono hg_const h1N hy_int hα hbd_k
      rw [abs_of_nonneg hgb.1]; exact hgb.2.trans (le_max_left M 0)
    have hop0 : duSqSchemeOp A (fSeq (NSeq k)) g (NSeq k) (ySeq k)
        (uSeq (NSeq k) (ySeq k)) (uSeq (NSeq k)) = 0 :=
      (duSqSchemeOp_eq_zero_iff hA (fSeq (NSeq k)) h1N ht_pos hfx_nn (uSeq (NSeq k)) hM_nn
        hg_abs).mpr ((isDuSqSchemeSolution_iff.mp hsol_k).2 (ySeq k) hy_int)
    have hlt_op : -hSeq k <
        duSqSchemeOp A (fSeq (NSeq k)) g (NSeq k) (ySeq k)
          (uSeq (NSeq k) (ySeq k)) (uSeq (NSeq k)) := by
      rw [hop0]; linarith [hh_pos k]
    rw [duSqSchemeOp_def] at hlt_op
    obtain ⟨_, ⟨α, hα, rfl⟩, hα_gt⟩ := exists_lt_of_lt_csSup (hA.nonempty.image _) hlt_op
    dsimp only at hα_gt
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ min (uSeq (NSeq k) z) (ψ z + ξSeq k)
    have hg_loc_eq : g (NSeq k) (ySeq k) α (uSeq (NSeq k)) = g (NSeq k) (ySeq k) α w :=
      hloc (NSeq k) h1N (ySeq k) hy_int α hα _ _ fun z hz hdz ↦ by
        have hzr : dist z x₀ ≤ r :=
          ((dist_triangle z (ySeq k) x₀).trans_lt
            ((add_lt_add (hdz.trans hCh_k) hdy_k).trans_eq (add_halves r))).le
        have hm := hmax k z hz hzr
        exact (min_eq_left (by dsimp [ξSeq]; linarith)).symm
    have hg_m : g (NSeq k) (ySeq k) α w ≤ g (NSeq k) (ySeq k) α (fun z ↦ ψ z + ξSeq k) :=
      isMonotoneInterp_iff.mp hg_mono (NSeq k) h1N (ySeq k) hy_int α hα _ _
        fun z _ ↦ min_le_right _ _
    have hsup := hω_bd (NSeq k) h1N (ySeq k) hy_int α hα (ξSeq k) hξ_k
    rw [abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)] at hsup
    have hg_nn : 0 ≤ g (NSeq k) (ySeq k) α (uSeq (NSeq k)) :=
      (interp_bdd_of_grid01_bdd hg_mono hg_const h1N hy_int hα hbd_k).1
    let B := ψ (ySeq k - hSeq k • α) + ξSeq k + ω (hSeq k) * hSeq k
    have hg_le_B : g (NSeq k) (ySeq k) α (uSeq (NSeq k)) ≤ B := by
      rw [hg_loc_eq]; exact hg_m.trans (by dsimp only [B]; linarith [(abs_le.mp hsup).2])
    have hg_sq_le : (g (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 ≤ B ^ 2 := by
      nlinarith [hg_nn, hg_le_B]
    have hden_pos : 0 < 2 * uSeq (NSeq k) (ySeq k) * hSeq k :=
      mul_pos (mul_pos zero_lt_two ht_pos) (hh_pos k)
    have hdiv_le : ((g (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 - (uSeq (NSeq k) (ySeq k)) ^ 2) /
          (2 * uSeq (NSeq k) (ySeq k) * gridStep (NSeq k)) ≤
        (B ^ 2 - (uSeq (NSeq k) (ySeq k)) ^ 2) / (2 * uSeq (NSeq k) (ySeq k) * hSeq k) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have hid : (B ^ 2 - (uSeq (NSeq k) (ySeq k)) ^ 2) / (2 * uSeq (NSeq k) (ySeq k) * hSeq k) =
        (B + uSeq (NSeq k) (ySeq k)) / (2 * uSeq (NSeq k) (ySeq k)) *
          ((ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k + ω (hSeq k)) := by
      have hsub_eq : B - uSeq (NSeq k) (ySeq k) =
          (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) + ω (hSeq k) * hSeq k := by
        dsimp only [B, ξSeq]; ring
      have hsq_diff : B ^ 2 - (uSeq (NSeq k) (ySeq k)) ^ 2 =
          (B + uSeq (NSeq k) (ySeq k)) * (B - uSeq (NSeq k) (ySeq k)) := by ring
      rw [hsq_diff, hsub_eq]; dsimp only [hSeq]; field_simp [ht_pos.ne', (hh_pos k).ne']
    have hstep : -hSeq k ≤ (B + uSeq (NSeq k) (ySeq k)) / (2 * uSeq (NSeq k) (ySeq k)) *
        ((ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k + ω (hSeq k)) +
        fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1) := by
      have h1 := hα_gt.le.trans (add_le_add hdiv_le le_rfl)
      rwa [hid] at h1
    exact ⟨α, hα, hstep⟩
  choose αSeq hα_mem hα_ineq using hex_α
  obtain ⟨α_star, hα_star, φ_sub, hφ_mono, hα_sub⟩ := hA_comp.tendsto_subseq hα_mem
  let idx : ℕ → ℕ := fun j ↦ φ_sub j + k₀
  have hidx_tend : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp hφ_mono.tendsto_atTop
  have hquot_tend := tendsto_backward_diff_quotient_cInfty hψ_cd (hy_tend.comp hidx_tend) hα_sub
    (hh_tend.comp hidx_tend) (fun j ↦ hh_pos (idx j))
  have hshift_tend : Tendsto (fun j ↦ ySeq (idx j) - hSeq (idx j) • αSeq (φ_sub j))
      atTop (𝓝 x₀) := by
    have h0 := (hy_tend.comp hidx_tend).sub ((hh_tend.comp hidx_tend).smul hα_sub)
    simpa [zero_smul, sub_zero] using h0
  have hB_tend : Tendsto (fun j ↦ ψ (ySeq (idx j) - hSeq (idx j) • αSeq (φ_sub j)) +
      ξSeq (idx j) + ω (hSeq (idx j)) * hSeq (idx j)) atTop (𝓝 (upperHalfRelaxed uSeq x₀)) := by
    have h0 := (((hψ_cd.continuous.tendsto x₀).comp hshift_tend).add
      (hξ_tend.comp hidx_tend)).add
      ((hω_tend.comp hidx_tend).mul (hh_tend.comp hidx_tend))
    have heq_lim : φ x₀ + ‖x₀ - x₀‖ ^ 2 + 0 + 0 * 0 = upperHalfRelaxed uSeq x₀ := by
      have h := hψ_x0; dsimp only [ψ] at h; linarith
    exact heq_lim ▸ h0
  have hfac_tend : Tendsto (fun j ↦
      ((ψ (ySeq (idx j) - hSeq (idx j) • αSeq (φ_sub j)) + ξSeq (idx j) +
          ω (hSeq (idx j)) * hSeq (idx j)) + uSeq (NSeq (idx j)) (ySeq (idx j))) /
        (2 * uSeq (NSeq (idx j)) (ySeq (idx j)))) atTop (𝓝 1) := by
    have hdiv := (hB_tend.add (ht_tend.comp hidx_tend)).div
      ((ht_tend.comp hidx_tend).const_mul 2) (by linarith [hx₀_pos])
    have heq1 : (upperHalfRelaxed uSeq x₀ + upperHalfRelaxed uSeq x₀) /
        (2 * upperHalfRelaxed uSeq x₀) = 1 := by
      field_simp [hx₀_pos.ne']; ring
    rwa [heq1] at hdiv
  have hf_tend := tendsto_perturbedForcing_subseq hf hx₀ hfSeq_loc
    (hN_mono.tendsto_atTop.comp hidx_tend) (fun j ↦ (hy_mem (idx j)).2.1)
    (hy_tend.comp hidx_tend)
  have hsqrt_tend : Tendsto (fun j ↦ Real.sqrt (αSeq (φ_sub j) 0 * αSeq (φ_sub j) 1)) atTop
      (𝓝 (Real.sqrt (α_star 0 * α_star 1))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (((continuous_apply_fin2 0).tendsto _ |>.comp hα_sub).mul
        ((continuous_apply_fin2 1).tendsto _ |>.comp hα_sub))
  have hrhs_tend := (hfac_tend.mul (hquot_tend.add (hω_tend.comp hidx_tend))).add
    (hf_tend.mul hsqrt_tend)
  have hlhs_tend : Tendsto (fun j ↦ -hSeq (idx j)) atTop (𝓝 0) := by
    simpa using (hh_tend.comp hidx_tend).neg
  have hlim_ineq := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Filter.Eventually.of_forall fun j ↦ hα_ineq (φ_sub j))
  rw [add_zero, one_mul, hψ_grad, ← hamiltonianTerm_def] at hlim_ineq
  rw [hamiltonianEReal_def]
  exact (EReal.coe_le_coe_iff.mpr hlim_ineq).trans (le_iSup₂_of_le α_star hα_star le_rfl)

/-- Positive-locus Barles–Souganidis subsolution consistency for $v = u^2$-interpolated
$D(u^2)$-schemes (`quadSqrtInterp G`) with locally uniformly convergent perturbed forcing. -/
theorem duSqScheme_quadInterp_upperHalfRelaxed_subsolution_pos_of_perturbedForcing
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {G : InterpFamily} (hG : IsValidInterpFamily A G)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfSeq_nn : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A (fSeq N) (quadSqrtInterp G) N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, 0 < upperHalfRelaxed uSeq x₀ → ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ →
        TauCeti.PDE.TouchesFromAboveOn hjbDomain (upperHalfRelaxed uSeq) φ x₀ →
          (0 : EReal) ≤ hamiltonianEReal A f x₀ (∇ φ x₀) := by
  intro x₀ hx₀ hx₀_pos φ hφ htouch
  rcases isCompactDirectionSet_iff.mp hA with ⟨_, hA_comp⟩
  rcases isValidInterpFamily_iff.mp hG with ⟨hG_mono, hG_loc, hG_const, hG_sup⟩
  let vSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N y ↦ (uSeq N y) ^ 2
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have hbd_v : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |vSeq N y| ≤ (max M 0) ^ 2 :=
    hbd.mono fun N hN y hy ↦ by
      dsimp only [vSeq]; rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hN y hy).1 ((hN y hy).2.trans (le_max_left M 0)) 2
  obtain ⟨hψ₁_cd, hψ₁_strict, hψ₁_grad⟩ := strictTouchesFromAbove_add_norm_sq_cInfty hφ htouch
  let ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
  let ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (ψ₁ y) ^ 2
  have hψ₁_x0 : ψ₁ x₀ = upperHalfRelaxed uSeq x₀ := by
    have heq := (TauCeti.PDE.touchesFromAboveOn_iff.mp htouch).2.1
    dsimp [ψ₁]; simp [heq]
  have hψ₂_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₂ := hψ₁_cd.pow 2
  have hψ₂_grad : ∇ ψ₂ x₀ = (2 * upperHalfRelaxed uSeq x₀) • ∇ φ x₀ := by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hψ₁_cd.differentiable (by simp) x₀).hasGradientAt
    have h2 : HasFDerivAt ψ₂
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 * ψ₁ x₀) • ∇ ψ₁ x₀)) x₀ := by
      change HasFDerivAt (fun y ↦ (ψ₁ y) ^ 2) _ x₀
      convert h1.pow 2 using 1
      ext v
      simp only [smul_apply, nsmul_eq_mul, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        real_inner_smul_left]; ring
    rw [(hasGradientAt_iff_hasFDerivAt.mpr h2).gradient, hψ₁_grad, hψ₁_x0]
  have hψ₂_strict :
      TauCeti.PDE.StrictTouchesFromAboveOn hjbDomain (upperHalfRelaxed vSeq) ψ₂ x₀ := by
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at hψ₁_strict ⊢
    rcases hψ₁_strict with ⟨hx₀_hjb, _, hstrict₁⟩
    have hv_x0 : upperHalfRelaxed vSeq x₀ = ψ₂ x₀ := by
      dsimp only [ψ₂]
      rw [(upperHalfRelaxed_sq_eq (hjbDomain_subset_box01 hx₀_hjb) hbd).2, hψ₁_x0]
    refine ⟨hx₀_hjb, hv_x0, ?_⟩
    have hψ₁_pos0 : 0 < ψ₁ x₀ := hψ₁_x0.symm ▸ hx₀_pos
    have hψ₁_pos : ∀ᶠ y in 𝓝 x₀, 0 < ψ₁ y :=
      (hψ₁_cd.continuous.tendsto x₀).eventually (Ioi_mem_nhds hψ₁_pos0)
    filter_upwards [hstrict₁, nhdsWithin_le_nhds hψ₁_pos,
      eventually_mem_nhdsWithin] with y hy_lt hy_pos hy_hjb hy_ne
    have hy_box := hjbDomain_subset_box01 hy_hjb
    have hsq := upperHalfRelaxed_sq_eq hy_box hbd
    rw [hsq.2]
    have hlt_y := hy_lt hy_ne
    dsimp only [ψ₂]
    nlinarith [hsq.1]
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, hξ_tend, hmax⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd_v hψ₂_cd.continuous hψ₂_strict
  obtain ⟨C, _, hloc⟩ := isLocalisedInterp_iff.mp hG_loc
  obtain ⟨ω, hω_m, hω_bd⟩ :=
    isSuperlinearInterp_iff.mp hG_sup ψ₂ hψ₂_cd 1 zero_lt_one
  let ξSeq : ℕ → ℝ := fun k ↦ vSeq (NSeq k) (ySeq k) - ψ₂ (ySeq k)
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  obtain ⟨hh_pos, hh_tend, hCh_tend, hω_tend⟩ :=
    gridStep_modulus_tendsto C hω_m hN_mono fun k ↦ (hy_mem k).1
  have hv_tend : Tendsto (fun k ↦ vSeq (NSeq k) (ySeq k)) atTop
      (𝓝 ((upperHalfRelaxed uSeq x₀) ^ 2)) := by
    have heq : (fun k ↦ vSeq (NSeq k) (ySeq k)) = fun k ↦ ψ₂ (ySeq k) + ξSeq k := by
      ext k; dsimp [ξSeq]; ring
    have hψ₂_x0 : ψ₂ x₀ = (upperHalfRelaxed uSeq x₀) ^ 2 := by dsimp [ψ₂]; rw [hψ₁_x0]
    rw [heq, ← add_zero ((upperHalfRelaxed uSeq x₀) ^ 2), ← hψ₂_x0]
    exact ((hψ₂_cd.continuous.tendsto x₀).comp hy_tend).add hξ_tend
  have ht_tend : Tendsto (fun k ↦ uSeq (NSeq k) (ySeq k)) atTop (𝓝 (upperHalfRelaxed uSeq x₀)) := by
    have hsqrt_tend := (Real.continuous_sqrt.tendsto _).comp hv_tend
    rw [Real.sqrt_sq hx₀_pos.le] at hsqrt_tend
    refine hsqrt_tend.congr' ?_
    filter_upwards [hN_mono.tendsto_atTop.eventually hbd] with k hk
    exact Real.sqrt_sq (hk (ySeq k) (gridInterior_subset_grid01 _ (hy_mem k).2.1)).1
  have hev_k : ∀ᶠ k in atTop,
      (∀ y ∈ grid01 (NSeq k), 0 ≤ uSeq (NSeq k) y ∧ uSeq (NSeq k) y ≤ M) ∧
      (∀ y ∈ gridInterior (NSeq k), 0 ≤ fSeq (NSeq k) y) ∧
      IsDuSqSchemeSolution A (fSeq (NSeq k)) (quadSqrtInterp G) (NSeq k) (uSeq (NSeq k)) ∧
      dist (ySeq k) x₀ < r / 2 ∧ C * hSeq k < r / 2 ∧ |ξSeq k| ≤ 1 ∧
      upperHalfRelaxed uSeq x₀ / 2 < uSeq (NSeq k) (ySeq k) := by
    filter_upwards [hN_mono.tendsto_atTop.eventually hbd,
      hN_mono.tendsto_atTop.eventually hfSeq_nn,
      hN_mono.tendsto_atTop.eventually hsol,
      hy_tend.eventually (Metric.ball_mem_nhds x₀ (half_pos hr)),
      hCh_tend.eventually (Iio_mem_nhds (half_pos hr)),
      hξ_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      ht_tend.eventually (Ioi_mem_nhds (half_lt_self hx₀_pos))] with
        k hk1 hk1f hk2 hk3 hk4 hk5 hk6
    exact ⟨hk1, hk1f, hk2, hk3, hk4, (by simpa [Real.dist_eq] using hk5 : |ξSeq k| < 1).le, hk6⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_k
  have hex_α : ∀ m : ℕ, ∃ α ∈ A,
      -hSeq (m + k₀) ≤
        (1 / (2 * uSeq (NSeq (m + k₀)) (ySeq (m + k₀)))) *
          ((ψ₂ (ySeq (m + k₀) - hSeq (m + k₀) • α) - ψ₂ (ySeq (m + k₀))) / hSeq (m + k₀) +
            ω (hSeq (m + k₀))) +
          fSeq (NSeq (m + k₀)) (ySeq (m + k₀)) * Real.sqrt (α 0 * α 1) := by
    intro m
    let k := m + k₀
    rcases hk₀ k (Nat.le_add_left k₀ m) with ⟨hbd_k, hfnn_k, hsol_k, hdy_k, hCh_k, hξ_k, ht_gt⟩
    have hy_int := (hy_mem k).2.1
    have h1N := (hy_mem k).1
    have ht_pos : 0 < uSeq (NSeq k) (ySeq k) := (half_pos hx₀_pos).trans ht_gt
    have hfx_nn : 0 ≤ fSeq (NSeq k) (ySeq k) := hfnn_k (ySeq k) hy_int
    have hq_abs : ∀ α ∈ A, |quadSqrtInterp G (NSeq k) (ySeq k) α (uSeq (NSeq k))| ≤ max M 0 := by
      intro α hα
      have hv_bd : ∀ z ∈ grid01 (NSeq k), 0 ≤ vSeq (NSeq k) z ∧ vSeq (NSeq k) z ≤ (max M 0) ^ 2 :=
        fun z hz ↦ ⟨sq_nonneg _,
          pow_le_pow_left₀ (hbd_k z hz).1 ((hbd_k z hz).2.trans (le_max_left M 0)) 2⟩
      have hGb := interp_bdd_of_grid01_bdd hG_mono hG_const h1N hy_int hα hv_bd
      rw [quadSqrtInterp_def, max_eq_left hGb.1, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt hGb.2).trans_eq (Real.sqrt_sq hM_nn)
    have hop0 : duSqSchemeOp A (fSeq (NSeq k)) (quadSqrtInterp G) (NSeq k) (ySeq k)
        (uSeq (NSeq k) (ySeq k)) (uSeq (NSeq k)) = 0 :=
      (duSqSchemeOp_eq_zero_iff hA (fSeq (NSeq k)) h1N ht_pos hfx_nn (uSeq (NSeq k)) hM_nn
        hq_abs).mpr ((isDuSqSchemeSolution_iff.mp hsol_k).2 (ySeq k) hy_int)
    have hlt_op : -hSeq k <
        duSqSchemeOp A (fSeq (NSeq k)) (quadSqrtInterp G) (NSeq k) (ySeq k)
          (uSeq (NSeq k) (ySeq k)) (uSeq (NSeq k)) := by
      rw [hop0]; linarith [hh_pos k]
    rw [duSqSchemeOp_def] at hlt_op
    obtain ⟨_, ⟨α, hα, rfl⟩, hα_gt⟩ := exists_lt_of_lt_csSup (hA.nonempty.image _) hlt_op
    dsimp only at hα_gt
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ min (vSeq (NSeq k) z) (ψ₂ z + ξSeq k)
    have hG_loc_eq : G (NSeq k) (ySeq k) α (vSeq (NSeq k)) = G (NSeq k) (ySeq k) α w :=
      hloc (NSeq k) h1N (ySeq k) hy_int α hα _ _ fun z hz hdz ↦ by
        have hzr : dist z x₀ ≤ r :=
          ((dist_triangle z (ySeq k) x₀).trans_lt
            ((add_lt_add (hdz.trans hCh_k) hdy_k).trans_eq (add_halves r))).le
        have hm := hmax k z hz hzr
        exact (min_eq_left (by dsimp [ξSeq]; linarith)).symm
    have hG_m : G (NSeq k) (ySeq k) α w ≤ G (NSeq k) (ySeq k) α (fun z ↦ ψ₂ z + ξSeq k) :=
      isMonotoneInterp_iff.mp hG_mono (NSeq k) h1N (ySeq k) hy_int α hα _ _
        fun z _ ↦ min_le_right _ _
    have hsup := hω_bd (NSeq k) h1N (ySeq k) hy_int α hα (ξSeq k) hξ_k
    rw [abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)] at hsup
    have hq_sq := quadSqrtInterp_sq_of_nonneg hG_mono hG_const h1N hy_int hα (uSeq (NSeq k))
    have hG_le : (quadSqrtInterp G (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 -
          (uSeq (NSeq k) (ySeq k)) ^ 2 ≤
        (ψ₂ (ySeq k - hSeq k • α) - ψ₂ (ySeq k)) + ω (hSeq k) * hSeq k := by
      change (quadSqrtInterp G (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 - vSeq (NSeq k) (ySeq k) ≤ _
      have hv_eq : vSeq (NSeq k) (ySeq k) = ψ₂ (ySeq k) + ξSeq k := by dsimp [ξSeq]; ring
      rw [hq_sq]
      change G (NSeq k) (ySeq k) α (vSeq (NSeq k)) - vSeq (NSeq k) (ySeq k) ≤ _
      rw [hG_loc_eq, hv_eq]
      linarith [(abs_le.mp hsup).2]
    have hden_pos : 0 < 2 * uSeq (NSeq k) (ySeq k) * hSeq k :=
      mul_pos (mul_pos zero_lt_two ht_pos) (hh_pos k)
    have hdiv_le : ((quadSqrtInterp G (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 -
            (uSeq (NSeq k) (ySeq k)) ^ 2) /
          (2 * uSeq (NSeq k) (ySeq k) * gridStep (NSeq k)) ≤
        (1 / (2 * uSeq (NSeq k) (ySeq k))) *
          ((ψ₂ (ySeq k - hSeq k • α) - ψ₂ (ySeq k)) / hSeq k + ω (hSeq k)) := by
      refine (div_le_div_of_nonneg_right hG_le hden_pos.le).trans_eq ?_
      change ((ψ₂ (ySeq k - hSeq k • α) - ψ₂ (ySeq k)) + ω (hSeq k) * hSeq k) /
          (2 * uSeq (NSeq k) (ySeq k) * hSeq k) = _
      dsimp only [hSeq]; field_simp [ht_pos.ne', (hh_pos k).ne']
    have hstep : -hSeq k ≤ (1 / (2 * uSeq (NSeq k) (ySeq k))) *
        ((ψ₂ (ySeq k - hSeq k • α) - ψ₂ (ySeq k)) / hSeq k + ω (hSeq k)) +
        fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1) :=
      hα_gt.le.trans (add_le_add hdiv_le le_rfl)
    exact ⟨α, hα, hstep⟩
  choose αSeq hα_mem hα_ineq using hex_α
  obtain ⟨α_star, hα_star, φ_sub, hφ_mono, hα_sub⟩ := hA_comp.tendsto_subseq hα_mem
  let idx : ℕ → ℕ := fun j ↦ φ_sub j + k₀
  have hidx_tend : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp hφ_mono.tendsto_atTop
  have hquot_tend := tendsto_backward_diff_quotient_cInfty hψ₂_cd (hy_tend.comp hidx_tend) hα_sub
    (hh_tend.comp hidx_tend) (fun j ↦ hh_pos (idx j))
  have hinv_tend : Tendsto (fun j ↦ 1 / (2 * uSeq (NSeq (idx j)) (ySeq (idx j)))) atTop
      (𝓝 (1 / (2 * upperHalfRelaxed uSeq x₀))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div ((ht_tend.comp hidx_tend).const_mul 2)
      (by linarith [hx₀_pos])
  have hf_tend := tendsto_perturbedForcing_subseq hf hx₀ hfSeq_loc
    (hN_mono.tendsto_atTop.comp hidx_tend) (fun j ↦ (hy_mem (idx j)).2.1)
    (hy_tend.comp hidx_tend)
  have hsqrt_tend : Tendsto (fun j ↦ Real.sqrt (αSeq (φ_sub j) 0 * αSeq (φ_sub j) 1)) atTop
      (𝓝 (Real.sqrt (α_star 0 * α_star 1))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (((continuous_apply_fin2 0).tendsto _ |>.comp hα_sub).mul
        ((continuous_apply_fin2 1).tendsto _ |>.comp hα_sub))
  have hrhs_tend := (hinv_tend.mul (hquot_tend.add (hω_tend.comp hidx_tend))).add
    (hf_tend.mul hsqrt_tend)
  have hlhs_tend : Tendsto (fun j ↦ -hSeq (idx j)) atTop (𝓝 0) := by
    simpa using (hh_tend.comp hidx_tend).neg
  have hlim_ineq := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Filter.Eventually.of_forall fun j ↦ hα_ineq (φ_sub j))
  rw [add_zero, hψ₂_grad, real_inner_smul_left] at hlim_ineq
  have hcancel : 1 / (2 * upperHalfRelaxed uSeq x₀) *
      -(2 * upperHalfRelaxed uSeq x₀ * ⟪∇ φ x₀, α_star⟫_ℝ) = -⟪∇ φ x₀, α_star⟫_ℝ := by
    field_simp [hx₀_pos.ne']
  rw [hcancel, ← hamiltonianTerm_def] at hlim_ineq
  rw [hamiltonianEReal_def]
  exact (EReal.coe_le_coe_iff.mpr hlim_ineq).trans (le_iSup₂_of_le α_star hα_star le_rfl)

/-- Uniform convergence on $[0, 1]_{1/N}^2$ of any causal $u$-interpolated $D(u^2)$ scheme with
uniformly bounded, locally uniformly convergent perturbed forcing `fSeq`. -/
theorem duSqScheme_convergesOnGrid_of_perturbedForcing {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A (fSeq N) g N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  classical
  rcases isCausalInterpFamily_iff.mp hg with ⟨hg_mono, _, hg_const, _⟩
  have hM_nn : 0 ≤ 4 * M_f * dirMaxGeomMean A :=
    mul_nonneg (mul_nonneg (by norm_num) hM_f) (dirMaxGeomMean_nonneg hA)
  have hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
      0 ≤ uSeq N y ∧ uSeq N y ≤ 4 * M_f * dirMaxGeomMean A := by
    filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hsol] with N hN hfN hsolN y hy
    obtain ⟨_, hfc_bd, _, hfc_sq⟩ := exists_clampedForcing_props fSeq M_f hM_f hfN
    obtain ⟨⟨u₀, hu₀_sol, hu₀_bd⟩, huniq⟩ :=
      exists_unique_duSqSchemeSolution_of_causal hA hg hM_f hfc_bd hN
    rw [huniq (uSeq N) u₀ ((hfc_sq A g (uSeq N)).mp hsolN) hu₀_sol y hy]
    exact hu₀_bd y hy
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ 4 * M_f * dirMaxGeomMean A :=
    hbd.mono fun N hN y hy ↦ abs_le.mpr ⟨by linarith [(hN y hy).1, hM_nn], (hN y hy).2⟩
  let f_const : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ M_f
  have hex_top : ∀ N ≥ 1, ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSqSchemeSolution A f_const g N u ∧
      ∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ 4 * M_f * dirMaxGeomMean A := fun N hN ↦
    (exists_unique_duSqSchemeSolution_of_causal hA hg hM_f (fun _ _ ↦ ⟨hM_f, le_rfl⟩) hN).1
  let uTopSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N ↦
    if h : 1 ≤ N then Classical.choose (hex_top N h) else 0
  have htop_sol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A f_const g N (uTopSeq N) :=
    eventually_ge_atTop 1 |>.mono fun N hN ↦ by
      dsimp only [uTopSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hex_top N hN)).1
      · exact absurd hN h_if
  have htop_bd0 : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
      0 ≤ uTopSeq N y ∧ uTopSeq N y ≤ 4 * M_f * dirMaxGeomMean A :=
    eventually_ge_atTop 1 |>.mono fun N hN y hy ↦ by
      dsimp only [uTopSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hex_top N hN)).2 y hy
      · exact absurd hN h_if
  have htop_bd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uTopSeq N y| ≤ 4 * M_f * dirMaxGeomMean A :=
    htop_bd0.mono fun N hN y hy ↦ abs_le.mpr ⟨by linarith [(hN y hy).1, hM_nn], (hN y hy).2⟩
  have hle_top : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, uSeq N y ≤ uTopSeq N y := by
    filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hsol, htop_sol]
      with N hN hfN hsolN htopN y hy
    exact (duSqScheme_le_of_le_forcing_of_causal hA hg hN (fun x hx ↦ (hfN x hx).1)
      (fun x hx ↦ (hfN x hx).2) hsolN htopN y hy).2
  have hbd_inflow : ∀ z ∈ inflowBoundary,
      upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 := fun z hz ↦ by
    have hbox_z := (mem_inflowBoundary_iff.mp hz).1
    have htop0 := duSqScheme_inflowBoundary_zero hA hg.isValidInterpFamily hM_f
      (fun _ _ ↦ ⟨hM_f, le_rfl⟩) htop_bd0 htop_sol hz
    have hup_le : upperHalfRelaxed uSeq z ≤ 0 :=
      (upperHalfRelaxed_mono hbox_z hbd_abs htop_bd hle_top).trans_eq htop0.1
    have hlo_ge : 0 ≤ lowerHalfRelaxed uSeq z := by
      rw [lowerHalfRelaxed_apply, Left.nonneg_neg_iff]
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbd
      have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ 4 * M_f * dirMaxGeomMean A :=
        hbd_abs.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
      exact upperHalfRelaxed_le_of_eventually_le hbox_z hbd_neg
        ⟨1, zero_lt_one, N₀, fun N hN y hy _ ↦ by linarith [(hN₀ N hN y hy).1]⟩
    have hord := lowerHalfRelaxed_le_upperHalfRelaxed hbox_z hbd_abs
    exact ⟨by linarith, by linarith⟩
  have hvis := valueFunction_isHJBViscositySolution hA hf hf_nonneg
  rcases isHJBViscositySolution_iff.mp hvis with ⟨hu_cont, _, _, hu_sup⟩
  rw [isHJBSupersolution_iff] at hu_sup
  have hup_le : ∀ x ∈ box01, upperHalfRelaxed uSeq x ≤ valueFunction f x :=
    hjb_comparisonPrinciple_smooth_posSub hA hf (upperSemicontinuousOn_upperHalfRelaxed hbd_abs)
      hu_cont.lowerSemicontinuousOn (fun z hz ↦ valueFunction_nonneg hf hf_nonneg hz)
      (fun z hz ↦ by rw [(hbd_inflow z hz).1]; exact (valueFunction_eq_zero_of_mem_inflowBoundary
        f hz).ge)
      (fun x hx hpos φ hφ ht ↦
        duSqScheme_upperHalfRelaxed_subsolution_pos_of_perturbedForcing hA hg.isValidInterpFamily
          hf (hfSeq_bd.mono fun _ hN y hy ↦ (hN y hy).1) hfSeq_loc hbd hsol x hx hpos φ
          (hφ.of_le le_top) ht)
      (fun x hx φ hφ ht ↦ hu_sup x hx φ (hφ.of_le le_top).contDiffAt ht)
  have hex_low : ∀ᶠ N in atTop, ∃ uTilde : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution (A := A) (fSeq N) g N uTilde ∧
      ∀ y ∈ grid01 N, 0 ≤ uTilde y ∧ uTilde y ≤ uSeq N y := by
    filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hbd, hsol] with N hN hfN hbdN hsolN
    obtain ⟨f_c, hfc_bd, hfc_du, hfc_sq⟩ := exists_clampedForcing_props fSeq M_f hM_f hfN
    obtain ⟨uTilde, huT_sol, huT_le⟩ :=
      exists_duSchemeSolution_le_duSq hA hg_mono hg_const (fun _ _ _ _ _ _ _ _ ↦ le_rfl)
        (fun x hx ↦ (hfc_bd x hx).1) hN (fun y hy ↦ (hbdN y hy).1)
        ((hfc_sq A g (uSeq N)).mp hsolN) fun x hx ↦ by
          refine duSqSchemeRhs_bddAbove_of_abs_le hA f_c (uSeq N) hM_nn (fun α hα ↦ ?_)
            (hfc_bd x (grid01_subset_box01 N (gridInterior_subset_grid01 N hx))).1
          have hgb := interp_bdd_of_grid01_bdd hg_mono hg_const hN hx hα hbdN
          rw [abs_of_nonneg hgb.1]; exact hgb.2
    exact ⟨uTilde, (hfc_du A g uTilde).mpr huT_sol, huT_le⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hex_low
  let uTildeSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N ↦
    if h : N₀ ≤ N then Classical.choose (hN₀ N h) else 0
  have ht_sol : ∀ᶠ N in atTop, IsDuSchemeSolution A (fSeq N) g N (uTildeSeq N) :=
    eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      dsimp only [uTildeSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hN₀ N hN)).1
      · exact absurd hN h_if⟩
  have ht_le : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, uTildeSeq N y ≤ uSeq N y :=
    eventually_atTop.mpr ⟨N₀, fun N hN y hy ↦ by
      dsimp only [uTildeSeq]; split_ifs with h_if
      · exact ((Classical.choose_spec (hN₀ N hN)).2 y hy).2
      · exact absurd hN h_if⟩
  have ht_bd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uTildeSeq N y| ≤ 4 * M_f * dirMaxGeomMean A := by
    filter_upwards [eventually_atTop.mpr ⟨N₀, fun N hN ↦ hN⟩, hbd] with N hN hbdN y hy
    dsimp only [uTildeSeq]; split_ifs with h_if
    · have hs := (Classical.choose_spec (hN₀ N hN)).2 y hy
      exact abs_le.mpr ⟨by linarith [hs.1, hM_nn], hs.2.trans (hbdN y hy).2⟩
    · exact absurd hN h_if
  have ht_conv : ConvergesOnGrid uTildeSeq (valueFunction f) :=
    duScheme_convergesOnGrid_of_perturbedForcing hA hg hf hf_nonneg hM_f hfSeq_bd hfSeq_loc ht_sol
  have hle_lo : ∀ x ∈ box01, valueFunction f x ≤ lowerHalfRelaxed uSeq x := fun x hx ↦
    (lowerHalfRelaxed_le_of_convergesOnGrid ht_bd hu_cont ht_conv hx).trans
      (lowerHalfRelaxed_mono hx ht_bd hbd_abs ht_le)
  exact convergesOnGrid_of_halfRelaxed_sandwich hbd_abs hu_cont
    fun x hx ↦ ⟨hup_le x hx, hle_lo x hx⟩

/-- Uniform convergence on $[0, 1]_{1/N}^2$ of any causal $v = u^2$-interpolated $D(u^2)$ scheme
(`quadSqrtInterp G`) dominated by a causal lower family $g_{\mathrm{low}}$ with perturbed
forcing. -/
theorem duSqScheme_quadInterp_convergesOnGrid_of_perturbedForcing
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {G g_low : InterpFamily} (hG : IsCausalInterpFamily A G)
    (hg_low : IsCausalInterpFamily A g_low)
    (hg_le : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ grid01 N, 0 ≤ w y) → g_low N x α w ≤ quadSqrtInterp G N x α w)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A (fSeq N) (quadSqrtInterp G) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  classical
  rcases isCausalInterpFamily_iff.mp hG with ⟨hG_mono, _, hG_const, _⟩
  rcases isCausalInterpFamily_iff.mp hg_low with ⟨hg_mono, _, hg_const, _⟩
  have hM_nn : 0 ≤ 4 * M_f * dirMaxGeomMean A :=
    mul_nonneg (mul_nonneg (by norm_num) hM_f) (dirMaxGeomMean_nonneg hA)
  have hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
      0 ≤ uSeq N y ∧ uSeq N y ≤ 4 * M_f * dirMaxGeomMean A := by
    filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hsol] with N hN hfN hsolN y hy
    obtain ⟨_, hfc_bd, _, hfc_sq⟩ := exists_clampedForcing_props fSeq M_f hM_f hfN
    obtain ⟨⟨u₀, hu₀_sol, hu₀_bd⟩, huniq⟩ :=
      exists_unique_duSqSchemeSolution_of_quadInterp hA hG hM_f hfc_bd hN
    rw [huniq (uSeq N) u₀ ((hfc_sq A (quadSqrtInterp G) (uSeq N)).mp hsolN) hu₀_sol y hy]
    exact hu₀_bd y hy
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ 4 * M_f * dirMaxGeomMean A :=
    hbd.mono fun N hN y hy ↦ abs_le.mpr ⟨by linarith [(hN y hy).1, hM_nn], (hN y hy).2⟩
  let f_const : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ M_f
  have hex_top : ∀ N ≥ 1, ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSqSchemeSolution A f_const (quadSqrtInterp G) N u ∧
      ∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ 4 * M_f * dirMaxGeomMean A := fun N hN ↦
    (exists_unique_duSqSchemeSolution_of_quadInterp hA hG hM_f (fun _ _ ↦ ⟨hM_f, le_rfl⟩) hN).1
  let uTopSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N ↦
    if h : 1 ≤ N then Classical.choose (hex_top N h) else 0
  have htop_sol : ∀ᶠ N in atTop,
      IsDuSqSchemeSolution A f_const (quadSqrtInterp G) N (uTopSeq N) :=
    eventually_ge_atTop 1 |>.mono fun N hN ↦ by
      dsimp only [uTopSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hex_top N hN)).1
      · exact absurd hN h_if
  have htop_bd0 : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
      0 ≤ uTopSeq N y ∧ uTopSeq N y ≤ 4 * M_f * dirMaxGeomMean A :=
    eventually_ge_atTop 1 |>.mono fun N hN y hy ↦ by
      dsimp only [uTopSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hex_top N hN)).2 y hy
      · exact absurd hN h_if
  have htop_bd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uTopSeq N y| ≤ 4 * M_f * dirMaxGeomMean A :=
    htop_bd0.mono fun N hN y hy ↦ abs_le.mpr ⟨by linarith [(hN y hy).1, hM_nn], (hN y hy).2⟩
  have hle_top : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, uSeq N y ≤ uTopSeq N y := by
    filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hsol, htop_sol]
      with N hN hfN hsolN htopN y hy
    exact (duSqScheme_quadInterp_le_of_le_forcing hA hG hN (fun x hx ↦ (hfN x hx).1)
      (fun x hx ↦ (hfN x hx).2) hsolN htopN y hy).2
  have hbd_inflow : ∀ z ∈ inflowBoundary,
      upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 := fun z hz ↦ by
    have hbox_z := (mem_inflowBoundary_iff.mp hz).1
    have htop0 := duSqScheme_quadInterp_inflowBoundary_zero hA hG.isValidInterpFamily hM_f
      (fun _ _ ↦ ⟨hM_f, le_rfl⟩) htop_bd0 htop_sol hz
    have hup_le : upperHalfRelaxed uSeq z ≤ 0 :=
      (upperHalfRelaxed_mono hbox_z hbd_abs htop_bd hle_top).trans_eq htop0.1
    have hlo_ge : 0 ≤ lowerHalfRelaxed uSeq z := by
      rw [lowerHalfRelaxed_apply, Left.nonneg_neg_iff]
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbd
      have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ 4 * M_f * dirMaxGeomMean A :=
        hbd_abs.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
      exact upperHalfRelaxed_le_of_eventually_le hbox_z hbd_neg
        ⟨1, zero_lt_one, N₀, fun N hN y hy _ ↦ by linarith [(hN₀ N hN y hy).1]⟩
    have hord := lowerHalfRelaxed_le_upperHalfRelaxed hbox_z hbd_abs
    exact ⟨by linarith, by linarith⟩
  have hvis := valueFunction_isHJBViscositySolution hA hf hf_nonneg
  rcases isHJBViscositySolution_iff.mp hvis with ⟨hu_cont, _, _, hu_sup⟩
  rw [isHJBSupersolution_iff] at hu_sup
  have hup_le : ∀ x ∈ box01, upperHalfRelaxed uSeq x ≤ valueFunction f x :=
    hjb_comparisonPrinciple_smooth_posSub hA hf (upperSemicontinuousOn_upperHalfRelaxed hbd_abs)
      hu_cont.lowerSemicontinuousOn (fun z hz ↦ valueFunction_nonneg hf hf_nonneg hz)
      (fun z hz ↦ by rw [(hbd_inflow z hz).1]; exact (valueFunction_eq_zero_of_mem_inflowBoundary
        f hz).ge)
      (fun x hx hpos φ hφ ht ↦
        duSqScheme_quadInterp_upperHalfRelaxed_subsolution_pos_of_perturbedForcing hA
          hG.isValidInterpFamily hf (hfSeq_bd.mono fun _ hN y hy ↦ (hN y hy).1) hfSeq_loc hbd
          hsol x hx hpos φ (hφ.of_le le_top) ht)
      (fun x hx φ hφ ht ↦ hu_sup x hx φ (hφ.of_le le_top).contDiffAt ht)
  have hex_low : ∀ᶠ N in atTop, ∃ uTilde : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution A (fSeq N) g_low N uTilde ∧
      ∀ y ∈ grid01 N, 0 ≤ uTilde y ∧ uTilde y ≤ uSeq N y := by
    filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hbd, hsol] with N hN hfN hbdN hsolN
    obtain ⟨f_c, hfc_bd, hfc_du, hfc_sq⟩ := exists_clampedForcing_props fSeq M_f hM_f hfN
    obtain ⟨uTilde, huT_sol, huT_le⟩ :=
      exists_duSchemeSolution_le_duSq hA hg_mono hg_const hg_le
        (fun x hx ↦ (hfc_bd x hx).1) hN (fun y hy ↦ (hbdN y hy).1)
        ((hfc_sq A (quadSqrtInterp G) (uSeq N)).mp hsolN) fun x hx ↦ by
          refine duSqSchemeRhs_bddAbove_of_abs_le hA f_c (uSeq N) hM_nn (fun α hα ↦ ?_)
            (hfc_bd x (grid01_subset_box01 N (gridInterior_subset_grid01 N hx))).1
          have hv_bd : ∀ z ∈ grid01 N,
              0 ≤ (uSeq N z) ^ 2 ∧ (uSeq N z) ^ 2 ≤ (4 * M_f * dirMaxGeomMean A) ^ 2 :=
            fun z hz ↦ ⟨sq_nonneg _, pow_le_pow_left₀ (hbdN z hz).1 (hbdN z hz).2 2⟩
          have hGb := interp_bdd_of_grid01_bdd hG_mono hG_const hN hx hα hv_bd
          rw [quadSqrtInterp_def, max_eq_left hGb.1, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (Real.sqrt_le_sqrt hGb.2).trans_eq (Real.sqrt_sq hM_nn)
    exact ⟨uTilde, (hfc_du A g_low uTilde).mpr huT_sol, huT_le⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hex_low
  let uTildeSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N ↦
    if h : N₀ ≤ N then Classical.choose (hN₀ N h) else 0
  have ht_sol : ∀ᶠ N in atTop, IsDuSchemeSolution A (fSeq N) g_low N (uTildeSeq N) :=
    eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      dsimp only [uTildeSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hN₀ N hN)).1
      · exact absurd hN h_if⟩
  have ht_le : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, uTildeSeq N y ≤ uSeq N y :=
    eventually_atTop.mpr ⟨N₀, fun N hN y hy ↦ by
      dsimp only [uTildeSeq]; split_ifs with h_if
      · exact ((Classical.choose_spec (hN₀ N hN)).2 y hy).2
      · exact absurd hN h_if⟩
  have ht_bd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uTildeSeq N y| ≤ 4 * M_f * dirMaxGeomMean A := by
    filter_upwards [eventually_atTop.mpr ⟨N₀, fun N hN ↦ hN⟩, hbd] with N hN hbdN y hy
    dsimp only [uTildeSeq]; split_ifs with h_if
    · have hs := (Classical.choose_spec (hN₀ N hN)).2 y hy
      exact abs_le.mpr ⟨by linarith [hs.1, hM_nn], hs.2.trans (hbdN y hy).2⟩
    · exact absurd hN h_if
  have ht_conv : ConvergesOnGrid uTildeSeq (valueFunction f) :=
    duScheme_convergesOnGrid_of_perturbedForcing hA hg_low hf hf_nonneg hM_f hfSeq_bd hfSeq_loc
      ht_sol
  have hle_lo : ∀ x ∈ box01, valueFunction f x ≤ lowerHalfRelaxed uSeq x := fun x hx ↦
    (lowerHalfRelaxed_le_of_convergesOnGrid ht_bd hu_cont ht_conv hx).trans
      (lowerHalfRelaxed_mono hx ht_bd hbd_abs ht_le)
  exact convergesOnGrid_of_halfRelaxed_sandwich hbd_abs hu_cont
    fun x hx ↦ ⟨hup_le x hx, hle_lo x hx⟩

/-- Perturbed-forcing convergence of the $v = u^2$-interpolated linear-cell $D(u^2)$ scheme on any
$\ell^r$ direction sphere ($1 \le r \le \infty$), covering $V_1$ ($r = 1$) and $V_\infty$
($r = \infty$). -/
theorem duSqScheme_quadLinCell_lp_convergesOnGrid_of_perturbedForcing {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution (lpDirectionSphere r 1) (fSeq N)
      (quadSqrtInterp linCellInterp) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duSqScheme_quadInterp_convergesOnGrid_of_perturbedForcing
    (isCompactDirectionSet_lpDirectionSphere hr) (linCellInterp_isCausalInterpFamily hr)
    (linCellInterp_isCausalInterpFamily hr)
    (fun _ hN _ hx _ hα _ hu ↦ linCellInterp_le_quadSqrtInterp hr hN hx hα hu)
    hf hf_nonneg hM_f hfSeq_bd hfSeq_loc hsol

/-- Perturbed-forcing convergence of the explicit $V_1$ scheme ($A = A_1(1)$,
`quadSqrtInterp linCellInterp`). -/
theorem duSqScheme_quadLinCell_lp1_convergesOnGrid_of_perturbedForcing
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution (lpDirectionSphere 1 1) (fSeq N)
      (quadSqrtInterp linCellInterp) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duSqScheme_quadLinCell_lp_convergesOnGrid_of_perturbedForcing le_rfl hf hf_nonneg hM_f hfSeq_bd
    hfSeq_loc hsol

/-- Perturbed-forcing convergence of the explicit $V_\infty$ scheme ($A = A_\infty(1)$,
`quadSqrtInterp linCellInterp`). -/
theorem duSqScheme_quadLinCell_lpTop_convergesOnGrid_of_perturbedForcing
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution (lpDirectionSphere ⊤ 1) (fSeq N)
      (quadSqrtInterp linCellInterp) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duSqScheme_quadLinCell_lp_convergesOnGrid_of_perturbedForcing le_top hf hf_nonneg hM_f hfSeq_bd
    hfSeq_loc hsol

end Papers.arxiv_2103_16537
