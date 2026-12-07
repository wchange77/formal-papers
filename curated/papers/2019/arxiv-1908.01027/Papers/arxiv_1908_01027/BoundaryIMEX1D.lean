module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weifeng Zhao and Juntao Huang, "Boundary treatment of implicit-explicit Runge-Kutta method for
hyperbolic systems with source terms", arXiv:1908.01027 (v1), https://arxiv.org/abs/1908.01027
(DOI: 10.1016/j.jcp.2020.109828). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor

/-!
# One-Dimensional IMEX Runge–Kutta Boundary Treatment for Hyperbolic Systems with Source Terms

One-dimensional nonlinear hyperbolic balance laws with stiff source terms, semi-discrete
implicit–explicit Runge–Kutta (IMEX-RK) stage systems, local characteristic decomposition and the
inverse Lax–Wendroff (ILW) boundary procedure at $t_n$, and boundary IMEX-RK stage solvers for
intermediate stage values, first spatial derivatives, and ghost-point Taylor reconstructions.

## Main declarations

- `IsHyperbolicSourceSolution1D`, `deriv_flux_comp_eq`,
  `Papers.arxiv_1908_01027.IsHyperbolicSourceSolution1D.deriv_time_add_fderiv_flux`,
  `Papers.arxiv_1908_01027.iteratedDeriv_two_flux_comp_eq`.
- `Papers.arxiv_1908_01027.IsIMEXHyperbolicStage1D`, `Papers.arxiv_1908_01027.imexHyperbolicStep1D`,
  `Papers.arxiv_1908_01027.isIMEXHyperbolicStage1D_iff_of_isDIRKExplicit`,
  `Papers.arxiv_1908_01027.explicit_nodes_eq_sum_filter_lt`,
  `Papers.arxiv_1908_01027.implicit_nodes_eq_sum_filter_le`,
  `Papers.arxiv_1908_01027.imexHyperbolicStep1D_eq_last_of_isStifflyAccurate`,
  `Papers.arxiv_1908_01027.isIMEXHyperbolicStage1D_iff_of_implicit_matrix_zero`,
  `Papers.arxiv_1908_01027.imexHyperbolicStep1D_eq_of_implicit_weights_zero`.
- `Papers.arxiv_1908_01027.charVar1D`, `Papers.arxiv_1908_01027.IsILWBoundaryZero`,
  `isILWBoundaryZero_of_boundary`, `ilwBoundaryTimeRhs`,
  `IsILWBoundaryFirst`, `fderiv_boundary_deriv_time_eq`,
  `isILWBoundaryFirst_of_solution`, `ilwKreissLinearMap`,
  `Papers.arxiv_1908_01027.isILWBoundaryFirst_iff_ilwKreissLinearMap`,
  `Papers.arxiv_1908_01027.existsUnique_isILWBoundaryFirst`,
  `Papers.arxiv_1908_01027.isBigO_ilwBoundaryFirst_sub`,
  `Papers.arxiv_1908_01027.isBigO_ilwBoundaryFirst_sub_of_eq`,
  `Papers.arxiv_1908_01027.ilwBoundarySecond`, `Papers.arxiv_1908_01027.mulVec_ilwBoundarySecond`,
  `Papers.arxiv_1908_01027.eq_ilwBoundarySecond_of_mulVec_eq`,
  `Papers.arxiv_1908_01027.isBigO_ilwBoundarySecond_sub`.
- `IsBoundaryIMEXStageVal`, `IsBoundaryIMEXStageDeriv`,
  `Papers.arxiv_1908_01027.isBoundaryIMEXStageVal_iff_of_isDIRKExplicit`,
  `Papers.arxiv_1908_01027.isBoundaryIMEXStageDeriv_iff_of_isDIRKExplicit`,
  `IsFirstBoundaryStageVal`, `IsFirstBoundaryStageDeriv`,
  `Papers.arxiv_1908_01027.isBoundaryIMEXStageVal_ars443Tableau_one_iff`,
  `Papers.arxiv_1908_01027.isBoundaryIMEXStageDeriv_ars443Tableau_one_iff`,
  `Papers.arxiv_1908_01027.deriv_boundaryStage_eq`,
  `Papers.arxiv_1908_01027.existsUnique_isFirstBoundaryStageVal`,
  `Papers.arxiv_1908_01027.isBigO_firstBoundaryStageVal_sub`,
  `Papers.arxiv_1908_01027.existsUnique_isFirstBoundaryStageDeriv`,
  `Papers.arxiv_1908_01027.isBigO_firstBoundaryStageDeriv_sub`,
  `Papers.arxiv_1908_01027.isBigO_firstBoundaryStage_val_and_deriv_sub`,
  `Papers.arxiv_1908_01027.boundaryTaylor2`, `Papers.arxiv_1908_01027.isBigO_boundaryTaylor2_sub`.
- `Papers.arxiv_1908_01027.relaxationFlux1D`, `Papers.arxiv_1908_01027.relaxationSource1D`,
  `Papers.arxiv_1908_01027.relaxationSol1D`, `Papers.arxiv_1908_01027.relaxationInflowBC1D`,
  `Papers.arxiv_1908_01027.relaxationLeftEig1D`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_relaxation`,
  `Papers.arxiv_1908_01027.bijective_ilwKreissLinearMap_relaxation`.

## Source correspondence

- `arXiv:1908.01027v1`, Section 2:
  - Eq. (2.1): `Papers.arxiv_1908_01027.IsHyperbolicSourceSolution1D`,
    `Papers.arxiv_1908_01027.deriv_flux_comp_eq`,
    `Papers.arxiv_1908_01027.IsHyperbolicSourceSolution1D.deriv_time_add_fderiv_flux`,
    `Papers.arxiv_1908_01027.iteratedDeriv_two_flux_comp_eq`.
  - Eq. (2.2): `Papers.arxiv_1908_01027.IsILWBoundaryZero`,
    `Papers.arxiv_1908_01027.fderiv_boundary_deriv_time_eq`.
  - Eqs. (2.3), (2.3a), (2.3b): `Papers.arxiv_1908_01027.IsIMEXHyperbolicStage1D`,
    `Papers.arxiv_1908_01027.imexHyperbolicStep1D`,
    `Papers.arxiv_1908_01027.isIMEXHyperbolicStage1D_iff_of_isDIRKExplicit`,
    `Papers.arxiv_1908_01027.explicit_nodes_eq_sum_filter_lt`,
    `Papers.arxiv_1908_01027.implicit_nodes_eq_sum_filter_le`,
    `Papers.arxiv_1908_01027.imexHyperbolicStep1D_eq_last_of_isStifflyAccurate`.
- `arXiv:1908.01027v1`, Subsection 3.1:
  - Eq. (3.4): `Papers.arxiv_1908_01027.IsBoundaryIMEXStageVal`,
    `Papers.arxiv_1908_01027.isBoundaryIMEXStageVal_iff_of_isDIRKExplicit`,
    `Papers.arxiv_1908_01027.IsFirstBoundaryStageVal`,
    `Papers.arxiv_1908_01027.isBoundaryIMEXStageVal_ars443Tableau_one_iff`,
    `Papers.arxiv_1908_01027.existsUnique_isFirstBoundaryStageVal`,
    `Papers.arxiv_1908_01027.isBigO_firstBoundaryStageVal_sub`.
  - Eq. (3.5): `Papers.arxiv_1908_01027.IsBoundaryIMEXStageDeriv`,
    `Papers.arxiv_1908_01027.isBoundaryIMEXStageDeriv_iff_of_isDIRKExplicit`,
    `Papers.arxiv_1908_01027.IsFirstBoundaryStageDeriv`,
    `Papers.arxiv_1908_01027.isBoundaryIMEXStageDeriv_ars443Tableau_one_iff`,
    `Papers.arxiv_1908_01027.deriv_boundaryStage_eq`,
    `Papers.arxiv_1908_01027.existsUnique_isFirstBoundaryStageDeriv`,
    `Papers.arxiv_1908_01027.isBigO_firstBoundaryStageDeriv_sub`,
    `Papers.arxiv_1908_01027.isBigO_firstBoundaryStage_val_and_deriv_sub`,
    `Papers.arxiv_1908_01027.boundaryTaylor2`, `Papers.arxiv_1908_01027.isBigO_boundaryTaylor2_sub`.
  - Remark 3.3: `Papers.arxiv_1908_01027.isIMEXHyperbolicStage1D_iff_of_implicit_matrix_zero`,
    `Papers.arxiv_1908_01027.imexHyperbolicStep1D_eq_of_implicit_weights_zero`.
- `arXiv:1908.01027v1`, Subsection 3.2:
  - Eq. (3.6): `Papers.arxiv_1908_01027.charVar1D`.
  - Eq. (3.8): `Papers.arxiv_1908_01027.IsILWBoundaryZero`,
    `Papers.arxiv_1908_01027.isILWBoundaryZero_of_boundary`.
  - Eqs. (3.9), (3.9a), (3.9b): `Papers.arxiv_1908_01027.ilwBoundaryTimeRhs`,
    `IsILWBoundaryFirst`, `isILWBoundaryFirst_of_solution`,
    `Papers.arxiv_1908_01027.ilwKreissLinearMap`,
    `Papers.arxiv_1908_01027.isILWBoundaryFirst_iff_ilwKreissLinearMap`,
    `Papers.arxiv_1908_01027.existsUnique_isILWBoundaryFirst`,
    `Papers.arxiv_1908_01027.isBigO_ilwBoundaryFirst_sub`,
    `Papers.arxiv_1908_01027.isBigO_ilwBoundaryFirst_sub_of_eq`,
    `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_relaxation`,
    `Papers.arxiv_1908_01027.bijective_ilwKreissLinearMap_relaxation`.
  - Eq. (3.10): `Papers.arxiv_1908_01027.ilwBoundarySecond`,
    `Papers.arxiv_1908_01027.mulVec_ilwBoundarySecond`,
    `Papers.arxiv_1908_01027.eq_ilwBoundarySecond_of_mulVec_eq`,
    `Papers.arxiv_1908_01027.isBigO_ilwBoundarySecond_sub`.
-/

public section

namespace Papers.arxiv_1908_01027

open Asymptotics Filter Matrix Topology
open scoped NNReal

/-! ### Private Asymptotic and Perturbation Helpers -/

section AsymptoticHelpers

private abbrev posNhdsZero : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)

private lemma tendsto_id_posNhdsZero : Tendsto (fun dx : ℝ ↦ dx) posNhdsZero (nhds 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private lemma tendsto_pow_posNhdsZero {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun dx : ℝ ↦ dx ^ k) posNhdsZero (nhds 0) := by
  simpa [zero_pow hk] using tendsto_id_posNhdsZero.pow k

private lemma tendsto_zero_of_isBigO_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {k : ℕ} (hk : k ≠ 0) (hf : f =O[posNhdsZero] fun dx ↦ dx ^ k) :
    Tendsto f posNhdsZero (nhds 0) :=
  hf.trans_tendsto (tendsto_pow_posNhdsZero hk)

private lemma isBigO_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun dx : ℝ ↦ dx ^ n) =O[posNhdsZero] fun dx ↦ dx ^ m := by
  refine IsBigO.of_bound 1 ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ posNhdsZero :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, Set.mem_Iio.mpr zero_lt_one,
      fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with dx hdx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hdx.1 n),
    abs_of_pos (pow_pos hdx.1 m)]
  exact pow_le_pow_of_le_one hdx.1.le hdx.2.le hmn

private lemma clm_comp_isBigO {α E F' G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [SeminormedAddCommGroup G']
    (L : E →L[ℝ] F') {l : Filter α} {f : α → E} {g : α → G'} (hf : f =O[l] g) :
    (fun x ↦ L (f x)) =O[l] g := (L.isBigO_comp f l).trans hf

private lemma isBigO_smul_pow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → ℝ} {v : ℝ → E} {j k : ℕ} (hc : c =O[posNhdsZero] fun dx ↦ dx ^ j)
    (hv : v =O[posNhdsZero] fun dx ↦ dx ^ k) :
    (fun dx ↦ c dx • v dx) =O[posNhdsZero] fun dx ↦ dx ^ (j + k) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hc.exists_pos
  obtain ⟨C₂, _, hC₂⟩ := hv.exists_pos
  refine IsBigO.of_bound (C₁ * C₂) ?_
  filter_upwards [hC₁.bound, hC₂.bound] with dx h1 h2
  calc
    ‖c dx • v dx‖ = ‖c dx‖ * ‖v dx‖ := norm_smul (c dx) (v dx)
    _ ≤ (C₁ * ‖dx ^ j‖) * (C₂ * ‖dx ^ k‖) :=
      mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC₁_pos.le (norm_nonneg _))
    _ = C₁ * C₂ * ‖dx ^ (j + k)‖ := by rw [pow_add, norm_mul]; ring

private lemma isBigO_prod_mk {E₁ E₂ G' : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [SeminormedAddCommGroup G']
    {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {r : ℝ → G'}
    (h₁ : f₁ =O[posNhdsZero] r) (h₂ : f₂ =O[posNhdsZero] r) :
    (fun dx ↦ (f₁ dx, f₂ dx)) =O[posNhdsZero] r := by
  obtain ⟨C₁, hC₁_pos, h₁'⟩ := h₁.exists_pos
  obtain ⟨C₂, hC₂_pos, h₂'⟩ := h₂.exists_pos
  refine IsBigO.of_bound (C₁ + C₂) ?_
  filter_upwards [h₁'.bound, h₂'.bound] with dx hb₁ hb₂
  rw [Prod.norm_def, add_mul]
  exact max_le (hb₁.trans (le_add_of_nonneg_right (mul_nonneg hC₂_pos.le (norm_nonneg _))))
    (hb₂.trans (le_add_of_nonneg_left (mul_nonneg hC₁_pos.le (norm_nonneg _))))

private lemma isBigO_comp_locallyLipschitz {E F' G' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [SeminormedAddCommGroup G']
    {Φ : E → F'} (hΦ : ContDiff ℝ 1 Φ) {u v : ℝ → E} {y₀ : E} {r : ℝ → G'}
    (hv : Tendsto v posNhdsZero (nhds y₀))
    (hsub_tend : Tendsto (fun dx ↦ u dx - v dx) posNhdsZero (nhds 0))
    (hsub : (fun dx ↦ u dx - v dx) =O[posNhdsZero] r) :
    (fun dx ↦ Φ (u dx) - Φ (v dx)) =O[posNhdsZero] r := by
  obtain ⟨K, t, ht, hLip⟩ := hΦ.locallyLipschitz y₀
  have hu : Tendsto u posNhdsZero (nhds y₀) := by simpa [sub_add_cancel] using hsub_tend.add hv
  refine (IsBigO.of_bound K ?_).trans hsub
  filter_upwards [hu.eventually ht, hv.eventually ht] with dx hux hvx
  simpa [dist_eq_norm] using hLip.dist_le_mul (u dx) hux (v dx) hvx

private lemma isBigO_clm_apply_of_bdd {E F' G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [SeminormedAddCommGroup G']
    {B_op : ℝ → E →L[ℝ] F'} {v : ℝ → E} {r : ℝ → G'}
    (hB : B_op =O[posNhdsZero] r) (hv : IsBigO posNhdsZero v (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun dx ↦ B_op dx (v dx)) =O[posNhdsZero] r := by
  obtain ⟨C, _, hvC⟩ := hv.exists_pos
  refine (IsBigO.of_bound C ?_).trans hB
  filter_upwards [hvC.bound] with dx hdx
  have hv_le : ‖v dx‖ ≤ C := by simpa using hdx
  calc
    ‖B_op dx (v dx)‖ ≤ ‖B_op dx‖ * ‖v dx‖ := (B_op dx).le_opNorm (v dx)
    _ ≤ ‖B_op dx‖ * C := mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
    _ = C * ‖B_op dx‖ := mul_comm _ _

private lemma isBigO_clm_apply_sub {E F' G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [SeminormedAddCommGroup G']
    {A : ℝ → E →L[ℝ] F'} {A₀ : E →L[ℝ] F'} {v : ℝ → E} {v₀ : E} {r : ℝ → G'}
    (hA : (fun dx ↦ A dx - A₀) =O[posNhdsZero] r)
    (hv : (fun dx ↦ v dx - v₀) =O[posNhdsZero] r)
    (hv_tend : Tendsto (fun dx ↦ v dx - v₀) posNhdsZero (nhds 0)) :
    (fun dx ↦ A dx (v dx) - A₀ v₀) =O[posNhdsZero] r := by
  have hv_lim : Tendsto v posNhdsZero (nhds v₀) := by
    simpa using hv_tend.add (tendsto_const_nhds (x := v₀))
  have h1 := isBigO_clm_apply_of_bdd hA (hv_lim.isBigO_one ℝ)
  refine (h1.add (clm_comp_isBigO A₀ hv)).congr' ?_ EventuallyEq.rfl
  filter_upwards with dx
  change (A dx (v dx) - A₀ (v dx)) + A₀ (v dx - v₀) = A dx (v dx) - A₀ v₀
  rw [map_sub]; abel

private lemma isBigO_of_perturbed_cle {E F' G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [SeminormedAddCommGroup G']
    (A₀ : E ≃L[ℝ] F') {A : ℝ → E →L[ℝ] F'} {u : ℝ → E} {u₀ : E}
    {b : ℝ → F'} {b₀ : F'} {r : ℝ → G'}
    (hA_tend : Tendsto (fun dx ↦ A dx - (A₀ : E →L[ℝ] F')) posNhdsZero (nhds 0))
    (hEq : ∀ᶠ dx in posNhdsZero, A dx (u dx) = b dx) (hExact : A₀ u₀ = b₀)
    (hdef : (fun dx ↦ (b dx - b₀) - (A dx - (A₀ : E →L[ℝ] F')) u₀) =O[posNhdsZero] r) :
    (fun dx ↦ u dx - u₀) =O[posNhdsZero] r := by
  let S : F' →L[ℝ] E := A₀.symm
  have hsmall : ∀ᶠ dx in posNhdsZero, ‖S‖ * ‖A dx - (A₀ : E →L[ℝ] F')‖ ≤ 1 / 2 := by
    have hnorm : Tendsto (fun dx ↦ ‖S‖ * ‖A dx - (A₀ : E →L[ℝ] F')‖) posNhdsZero (nhds 0) := by
      simpa using hA_tend.norm.const_mul ‖S‖
    exact hnorm.eventually (ge_mem_nhds (by positivity))
  refine (IsBigO.of_bound (2 * ‖S‖) ?_).trans hdef
  filter_upwards [hEq, hsmall] with dx hdx hsm
  have hrel : (A₀ : E →L[ℝ] F') (u dx - u₀) =
      ((b dx - b₀) - (A dx - (A₀ : E →L[ℝ] F')) u₀) - (A dx - (A₀ : E →L[ℝ] F')) (u dx - u₀) := by
    change (A₀ : E →L[ℝ] F') (u dx - u₀) =
      ((b dx - b₀) - (A dx u₀ - A₀ u₀)) - (A dx (u dx - u₀) - (A₀ : E →L[ℝ] F') (u dx - u₀))
    rw [map_sub, map_sub, hdx, ← hExact]; abel
  have hinv : u dx - u₀ = S ((b dx - b₀) - (A dx - (A₀ : E →L[ℝ] F')) u₀) -
      S ((A dx - (A₀ : E →L[ℝ] F')) (u dx - u₀)) := by
    simpa [S, map_sub] using congrArg S hrel
  have htri : ‖u dx - u₀‖ ≤ ‖S‖ * ‖(b dx - b₀) - (A dx - (A₀ : E →L[ℝ] F')) u₀‖ +
      (‖S‖ * ‖A dx - (A₀ : E →L[ℝ] F')‖) * ‖u dx - u₀‖ := by
    calc
      ‖u dx - u₀‖ ≤ ‖S ((b dx - b₀) - (A dx - (A₀ : E →L[ℝ] F')) u₀)‖ +
          ‖S ((A dx - (A₀ : E →L[ℝ] F')) (u dx - u₀))‖ :=
        (congrArg norm hinv).trans_le (norm_sub_le _ _)
      _ ≤ ‖S‖ * ‖(b dx - b₀) - (A dx - (A₀ : E →L[ℝ] F')) u₀‖ +
          ‖S‖ * (‖A dx - (A₀ : E →L[ℝ] F')‖ * ‖u dx - u₀‖) :=
        add_le_add (S.le_opNorm _) (le_trans (S.le_opNorm _)
          (mul_le_mul_of_nonneg_left ((A dx - (A₀ : E →L[ℝ] F')).le_opNorm _) (norm_nonneg _)))
      _ = ‖S‖ * ‖(b dx - b₀) - (A dx - (A₀ : E →L[ℝ] F')) u₀‖ +
          (‖S‖ * ‖A dx - (A₀ : E →L[ℝ] F')‖) * ‖u dx - u₀‖ := by ring
  linarith [mul_le_mul_of_nonneg_right hsm (norm_nonneg (u dx - u₀))]

end AsymptoticHelpers

/-! ### 1D Nonlinear Hyperbolic System with Source and Spatial Chain Rules -/

section HyperbolicSystem1D

/-- A spacetime state `U : ℝ → ℝ → (Fin M → ℝ)` solves the one-dimensional nonlinear hyperbolic
system with source term `∂_t U + ∂_x F(U) = Q(U)` on a spatial set `Ω : Set ℝ`. -/
def IsHyperbolicSourceSolution1D {M : ℕ} (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (U : ℝ → ℝ → (Fin M → ℝ)) (Ω : Set ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ U τ x) t ∧
      DifferentiableAt ℝ (fun ξ ↦ F (U t ξ)) x ∧
      deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ F (U t ξ)) x = Q (U t x)
lemma isHyperbolicSourceSolution1D_def {M : ℕ} (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (U : ℝ → ℝ → (Fin M → ℝ)) (Ω : Set ℝ) :
    IsHyperbolicSourceSolution1D F Q U Ω =
      ∀ t : ℝ, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ U τ x) t ∧
          DifferentiableAt ℝ (fun ξ ↦ F (U t ξ)) x ∧
          deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ F (U t ξ)) x = Q (U t x) := by rfl
@[simp, grind =] lemma isHyperbolicSourceSolution1D_iff {M : ℕ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {U : ℝ → ℝ → (Fin M → ℝ)} {Ω : Set ℝ} :
    IsHyperbolicSourceSolution1D F Q U Ω ↔
      ∀ t : ℝ, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ U τ x) t ∧
          DifferentiableAt ℝ (fun ξ ↦ F (U t ξ)) x ∧
          deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ F (U t ξ)) x = Q (U t x) := by rfl

/-- First-order spatial chain rule for a nonlinear flux `F`: if `F` is differentiable at `u x` and
`u` is differentiable at `x`, then `deriv (F ∘ u) x = fderiv ℝ F (u x) (deriv u x)`. -/
theorem deriv_flux_comp_eq {M : ℕ} {F : (Fin M → ℝ) → (Fin M → ℝ)} {u : ℝ → (Fin M → ℝ)}
    {x : ℝ} (hF : DifferentiableAt ℝ F (u x)) (hu : DifferentiableAt ℝ u x) :
    deriv (F ∘ u) x = fderiv ℝ F (u x) (deriv u x) :=
  (hF.hasFDerivAt.comp_hasDerivAt x hu.hasDerivAt).deriv

/-- Quasilinear form of the one-dimensional hyperbolic balance law at `(t, x)` with `x ∈ Ω`
where `F` and `U t` are differentiable. -/
theorem IsHyperbolicSourceSolution1D.deriv_time_add_fderiv_flux {M : ℕ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {U : ℝ → ℝ → (Fin M → ℝ)} {Ω : Set ℝ}
    (hSol : IsHyperbolicSourceSolution1D F Q U Ω) {t x : ℝ} (hx : x ∈ Ω)
    (hF : DifferentiableAt ℝ F (U t x)) (hUx : DifferentiableAt ℝ (U t) x) :
    deriv (fun τ ↦ U τ x) t + fderiv ℝ F (U t x) (deriv (U t) x) = Q (U t x) := by
  have hpde := (hSol t x hx).2.2
  rwa [show (fun ξ ↦ F (U t ξ)) = F ∘ U t from rfl, deriv_flux_comp_eq hF hUx] at hpde

/-- Second-order spatial chain rule for a `C^2` nonlinear flux `F` along a `C^2` spatial profile
`u`, expressing `∂_{xx} F(u(x))` via `F_{UU}(u(x))` and `F_U(u(x))`. -/
theorem iteratedDeriv_two_flux_comp_eq {M : ℕ} {F : (Fin M → ℝ) → (Fin M → ℝ)}
    {u : ℝ → (Fin M → ℝ)} (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u) (x : ℝ) :
    iteratedDeriv 2 (F ∘ u) x =
      fderiv ℝ (fderiv ℝ F) (u x) (deriv u x) (deriv u x) +
        fderiv ℝ F (u x) (iteratedDeriv 2 u x) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hderiv_eq : deriv (F ∘ u) = fun y ↦ (fderiv ℝ F (u y)) (deriv u y) :=
    funext fun y ↦ deriv_flux_comp_eq (hF1.differentiable one_ne_zero (u y))
      (hu1.differentiable one_ne_zero y)
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) (u x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (u x)
  have hg := hF'_diff.hasFDerivAt.comp_hasDerivAt x (hu1.differentiable one_ne_zero x).hasDerivAt
  have hw : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    have hdu := ((contDiff_succ_iff_deriv.mp hu).2.2.differentiable one_ne_zero) x
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdu.hasDerivAt
  have hbilin := (isBoundedBilinearMap_apply (𝕜 := ℝ)
    (E := Fin M → ℝ) (F := Fin M → ℝ)).hasFDerivAt (fderiv ℝ F (u x), deriv u x)
  have hcomp := (hbilin.comp_hasDerivAt x (hg.prodMk hw)).deriv
  change deriv (fun y ↦ (fderiv ℝ F (u y)) (deriv u y)) x = _ at hcomp
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, hcomp, IsBoundedBilinearMap.deriv_apply,
    add_comm]

end HyperbolicSystem1D

/-! ### Semi-Discrete 1D IMEX Runge–Kutta Stage System and Readout -/

section SemiDiscreteIMEX1D

/-- Semi-discrete one-dimensional IMEX Runge–Kutta stage equations on spatial profiles
`Ustage : Fin s → ℝ → (Fin M → ℝ)`, treating the flux derivative `dxOp (F ∘ Ustage j)` explicitly
and the source `Q` implicitly. -/
def IsIMEXHyperbolicStage1D {s M : ℕ} (T : IMEXButcherTableau s)
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) (Ustage : Fin s → ℝ → (Fin M → ℝ)) : Prop :=
  ∀ i : Fin s, ∀ x : ℝ,
    Ustage i x = Un x - dt • ∑ j : Fin s, T.explicit.matrix i j • dxOp (F ∘ Ustage j) x +
      dt • ∑ j : Fin s, T.implicit.matrix i j • Q (Ustage j x)
lemma isIMEXHyperbolicStage1D_def {s M : ℕ} (T : IMEXButcherTableau s)
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) (Ustage : Fin s → ℝ → (Fin M → ℝ)) :
    IsIMEXHyperbolicStage1D T dxOp F Q dt Un Ustage = ∀ i : Fin s, ∀ x : ℝ,
      Ustage i x = Un x - dt • ∑ j : Fin s, T.explicit.matrix i j • dxOp (F ∘ Ustage j) x +
        dt • ∑ j : Fin s, T.implicit.matrix i j • Q (Ustage j x) := by rfl
@[simp, grind =] lemma isIMEXHyperbolicStage1D_iff {s M : ℕ} {T : IMEXButcherTableau s}
    {dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))} {F Q : (Fin M → ℝ) → (Fin M → ℝ)}
    {dt : ℝ} {Un : ℝ → (Fin M → ℝ)} {Ustage : Fin s → ℝ → (Fin M → ℝ)} :
    IsIMEXHyperbolicStage1D T dxOp F Q dt Un Ustage ↔ ∀ i : Fin s, ∀ x : ℝ,
      Ustage i x = Un x - dt • ∑ j : Fin s, T.explicit.matrix i j • dxOp (F ∘ Ustage j) x +
        dt • ∑ j : Fin s, T.implicit.matrix i j • Q (Ustage j x) := by rfl

/-- Next-step profile `U^{n+1}` of the semi-discrete one-dimensional IMEX Runge–Kutta method. -/
def imexHyperbolicStep1D {s M : ℕ} (T : IMEXButcherTableau s)
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) (Ustage : Fin s → ℝ → (Fin M → ℝ)) (x : ℝ) : Fin M → ℝ :=
  Un x - dt • ∑ i : Fin s, T.explicit.weights i • dxOp (F ∘ Ustage i) x +
    dt • ∑ i : Fin s, T.implicit.weights i • Q (Ustage i x)
lemma imexHyperbolicStep1D_def {s M : ℕ} (T : IMEXButcherTableau s)
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (dt : ℝ) :
    imexHyperbolicStep1D T dxOp F Q dt = fun Un Ustage x ↦
      Un x - dt • ∑ i : Fin s, T.explicit.weights i • dxOp (F ∘ Ustage i) x +
        dt • ∑ i : Fin s, T.implicit.weights i • Q (Ustage i x) := by rfl
@[simp, grind =] lemma imexHyperbolicStep1D_apply {s M : ℕ} (T : IMEXButcherTableau s)
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) (Ustage : Fin s → ℝ → (Fin M → ℝ)) (x : ℝ) :
    imexHyperbolicStep1D T dxOp F Q dt Un Ustage x =
      Un x - dt • ∑ i : Fin s, T.explicit.weights i • dxOp (F ∘ Ustage i) x +
        dt • ∑ i : Fin s, T.implicit.weights i • Q (Ustage i x) := by rfl

private lemma sum_smul_eq_filter_lt_of_isExplicit {s : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {T : ButcherTableau s} (hE : T.IsExplicit) (i : Fin s) (g : Fin s → E) :
    (∑ j : Fin s, T.matrix i j • g j) = ∑ j ∈ Finset.univ.filter (· < i), T.matrix i j • g j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hle : i ≤ j := le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  rw [ButcherTableau.isExplicit_iff.mp hE i j hle, zero_smul]

private lemma sum_smul_eq_filter_le_of_isDiagonallyImplicit {s : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {T : ButcherTableau s} (hDI : T.IsDiagonallyImplicit) (i : Fin s) (g : Fin s → E) :
    (∑ j : Fin s, T.matrix i j • g j) = ∑ j ∈ Finset.univ.filter (· ≤ i), T.matrix i j • g j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hlt : i < j := lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  rw [ButcherTableau.isDiagonallyImplicit_iff.mp hDI i j hlt, zero_smul]

/-- For a DIRK–explicit IMEX Butcher tableau, the explicit convection sum in
`IsIMEXHyperbolicStage1D` runs strictly over `j < i` and the implicit source sum runs over
`j ≤ i`. -/
theorem isIMEXHyperbolicStage1D_iff_of_isDIRKExplicit {s M : ℕ} {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ)))
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (dt : ℝ)
    (Un : ℝ → (Fin M → ℝ)) (Ustage : Fin s → ℝ → (Fin M → ℝ)) :
    IsIMEXHyperbolicStage1D T dxOp F Q dt Un Ustage ↔
      ∀ i : Fin s, ∀ x : ℝ,
        Ustage i x = Un x -
          dt • ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j • dxOp (F ∘ Ustage j) x +
          dt • ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j • Q (Ustage j x) := by
  obtain ⟨hDI, hExp⟩ := IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK
  rw [isIMEXHyperbolicStage1D_iff]
  refine forall_congr' fun i ↦ forall_congr' fun x ↦ ?_
  rw [sum_smul_eq_filter_lt_of_isExplicit hExp i (fun j ↦ dxOp (F ∘ Ustage j) x),
    sum_smul_eq_filter_le_of_isDiagonallyImplicit hDI i (fun j ↦ Q (Ustage j x))]

/-- For a node-consistent DIRK–explicit IMEX Butcher tableau, each explicit abscissa equals the
strictly lower-triangular row sum `∑_{j < i} â_{ij}`. -/
theorem explicit_nodes_eq_sum_filter_lt {s : ℕ} {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) (hNC : T.IsNodeConsistent) (i : Fin s) :
    T.explicit.nodes i = ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j := by
  rw [ButcherTableau.isNodeConsistent_iff.mp (IMEXButcherTableau.isNodeConsistent_iff.mp hNC).2.1 i]
  simpa using sum_smul_eq_filter_lt_of_isExplicit
    (IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK).2 i (fun _ ↦ (1 : ℝ))

/-- For a node-consistent DIRK–explicit IMEX Butcher tableau, each implicit abscissa equals the
lower-triangular row sum `∑_{j ≤ i} a_{ij}`. -/
theorem implicit_nodes_eq_sum_filter_le {s : ℕ} {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) (hNC : T.IsNodeConsistent) (i : Fin s) :
    T.implicit.nodes i = ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j := by
  rw [ButcherTableau.isNodeConsistent_iff.mp (IMEXButcherTableau.isNodeConsistent_iff.mp hNC).1 i]
  simpa using sum_smul_eq_filter_le_of_isDiagonallyImplicit
    (IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK).1 i (fun _ ↦ (1 : ℝ))

/-- For a stiffly accurate `(s + 1)`-stage IMEX Butcher tableau, the full-step hyperbolic readout
`imexHyperbolicStep1D` coincides with the final internal stage `Ustage (Fin.last s)`. -/
theorem imexHyperbolicStep1D_eq_last_of_isStifflyAccurate {s M : ℕ}
    {T : IMEXButcherTableau (s + 1)} (hSA : T.IsStifflyAccurate)
    {dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))} {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {dt : ℝ}
    {Un : ℝ → (Fin M → ℝ)} {Ustage : Fin (s + 1) → ℝ → (Fin M → ℝ)}
    (hStage : IsIMEXHyperbolicStage1D T dxOp F Q dt Un Ustage) :
    imexHyperbolicStep1D T dxOp F Q dt Un Ustage = Ustage (Fin.last s) := by
  obtain ⟨hSAi, hSAe⟩ := IMEXButcherTableau.isStifflyAccurate_iff.mp hSA
  ext x m
  have he : (∑ j : Fin (s + 1), T.explicit.weights j • dxOp (F ∘ Ustage j) x) =
      ∑ j : Fin (s + 1), T.explicit.matrix (Fin.last s) j • dxOp (F ∘ Ustage j) x :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ButcherTableau.isStifflyAccurate_iff.mp hSAe j]
  have hi : (∑ j : Fin (s + 1), T.implicit.weights j • Q (Ustage j x)) =
      ∑ j : Fin (s + 1), T.implicit.matrix (Fin.last s) j • Q (Ustage j x) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ButcherTableau.isStifflyAccurate_iff.mp hSAi j]
  rw [imexHyperbolicStep1D_apply, he, hi, ← hStage (Fin.last s) x]

/-- Explicit Runge–Kutta specialization of `IsIMEXHyperbolicStage1D` when `T.implicit.matrix = 0`:
the source term drops out of the stage equations, reducing to `T.explicit.IsStageSolution` for the
convection operator `u ↦ -dxOp (F ∘ u)`. -/
theorem isIMEXHyperbolicStage1D_iff_of_implicit_matrix_zero {s M : ℕ}
    {T : IMEXButcherTableau s} (hImp : T.implicit.matrix = 0)
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) (Ustage : Fin s → ℝ → (Fin M → ℝ)) :
    IsIMEXHyperbolicStage1D T dxOp F Q dt Un Ustage ↔
      T.explicit.IsStageSolution (fun u x ↦ -dxOp (F ∘ u) x) dt Un Ustage := by
  rw [isIMEXHyperbolicStage1D_iff, ButcherTableau.isStageSolution_iff_forall]
  refine forall_congr' fun i ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [hImp, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_neg, Finset.sum_neg_distrib,
    sub_eq_add_neg, eq_comm]

/-- Explicit Runge–Kutta specialization of `imexHyperbolicStep1D` when `T.implicit.weights = 0`:
the step readout coincides with `T.explicit.stageOut` for `u ↦ -dxOp (F ∘ u)`. -/
theorem imexHyperbolicStep1D_eq_of_implicit_weights_zero {s M : ℕ}
    {T : IMEXButcherTableau s} (hWeights : T.implicit.weights = 0)
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) (Ustage : Fin s → ℝ → (Fin M → ℝ)) :
    imexHyperbolicStep1D T dxOp F Q dt Un Ustage =
      T.explicit.stageOut (fun u x ↦ -dxOp (F ∘ u) x) dt Un Ustage := by
  ext x m
  simp [imexHyperbolicStep1D_apply, ButcherTableau.stageOut_apply, hWeights, sub_eq_add_neg]

end SemiDiscreteIMEX1D

/-! ### Local Characteristic Decomposition and Inverse Lax–Wendroff Procedure -/

section ILWBoundary1D

/-- Local characteristic variable vector `V = L *ᵥ u` associated with left-eigenvector
matrix `L`. -/
def charVar1D {M : ℕ} (L : Matrix (Fin M) (Fin M) ℝ) (u : Fin M → ℝ) : Fin M → ℝ := L *ᵥ u
lemma charVar1D_def {M : ℕ} (L : Matrix (Fin M) (Fin M) ℝ) : charVar1D L = L.mulVec := by rfl
@[simp, grind =] lemma charVar1D_apply {M : ℕ} (L : Matrix (Fin M) (Fin M) ℝ) (u : Fin M → ℝ) :
    charVar1D L u = L *ᵥ u := by rfl

/-- Zeroth-order boundary algebraic system pairing the `M - p` extrapolated outgoing characteristic
modes `p ≤ m.1` with the `p` physical inflow boundary conditions `B U0 tn = 0`. -/
def IsILWBoundaryZero {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)) (tn : ℝ) (Vstar0 U0 : Fin M → ℝ) : Prop :=
  (∀ m : Fin M, p ≤ m.1 → (L *ᵥ U0) m = Vstar0 m) ∧ B U0 tn = 0
lemma isILWBoundaryZero_def {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)) (tn : ℝ) (Vstar0 U0 : Fin M → ℝ) :
    IsILWBoundaryZero L B tn Vstar0 U0 =
      ((∀ m : Fin M, p ≤ m.1 → (L *ᵥ U0) m = Vstar0 m) ∧ B U0 tn = 0) := by rfl
@[simp, grind =] lemma isILWBoundaryZero_iff {M p : ℕ} {L : Matrix (Fin M) (Fin M) ℝ}
    {B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)} {tn : ℝ} {Vstar0 U0 : Fin M → ℝ} :
    IsILWBoundaryZero L B tn Vstar0 U0 ↔
      (∀ m : Fin M, p ≤ m.1 → (L *ᵥ U0) m = Vstar0 m) ∧ B U0 tn = 0 := by rfl

/-- Exact consistency of `IsILWBoundaryZero`: any boundary state satisfying `B (U tn xb) tn = 0`
solves `IsILWBoundaryZero` with exact characteristic vector `L *ᵥ U tn xb`. -/
theorem isILWBoundaryZero_of_boundary {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    {B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)} {U : ℝ → ℝ → (Fin M → ℝ)} {tn xb : ℝ}
    (hBC : B (U tn xb) tn = 0) :
    IsILWBoundaryZero L B tn (L *ᵥ U tn xb) (U tn xb) := ⟨fun _ _ ↦ rfl, hBC⟩

/-- Boundary time-derivative forcing term `g(U0, t_n) = -∂_t B(U0, t_n)` in the first-order
inverse Lax–Wendroff boundary system. -/
noncomputable def ilwBoundaryTimeRhs {M p : ℕ} (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ))
    (U0 : Fin M → ℝ) (tn : ℝ) : Fin p → ℝ := -deriv (fun t ↦ B U0 t) tn
lemma ilwBoundaryTimeRhs_def {M p : ℕ} (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)) :
    ilwBoundaryTimeRhs B = fun U0 tn ↦ -deriv (fun t ↦ B U0 t) tn := by rfl
@[simp, grind =] lemma ilwBoundaryTimeRhs_apply {M p : ℕ} (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ))
    (U0 : Fin M → ℝ) (tn : ℝ) : ilwBoundaryTimeRhs B U0 tn = -deriv (fun t ↦ B U0 t) tn := by rfl

/-- First-order inverse Lax–Wendroff boundary system for `U1 ≈ ∂_x U(t_n, x_b)`, combining
extrapolated outgoing characteristic derivatives `(L *ᵥ U1)_m = V^{*(1)}_m` (`p ≤ m.1`) with the
PDE-projected incoming boundary equation `B_U(U0, t_n) F_U(U0) U1 = B_U(U0, t_n) Q(U0) - g`. -/
def IsILWBoundaryFirst {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ))
    (tn : ℝ) (U0 Vstar1 U1 : Fin M → ℝ) : Prop :=
  (∀ m : Fin M, p ≤ m.1 → (L *ᵥ U1) m = Vstar1 m) ∧
    (fderiv ℝ (fun u ↦ B u tn) U0) ((fderiv ℝ F U0) U1) =
      (fderiv ℝ (fun u ↦ B u tn) U0) (Q U0) - ilwBoundaryTimeRhs B U0 tn
lemma isILWBoundaryFirst_def {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ))
    (tn : ℝ) (U0 Vstar1 U1 : Fin M → ℝ) :
    IsILWBoundaryFirst L F Q B tn U0 Vstar1 U1 =
      ((∀ m : Fin M, p ≤ m.1 → (L *ᵥ U1) m = Vstar1 m) ∧
        (fderiv ℝ (fun u ↦ B u tn) U0) ((fderiv ℝ F U0) U1) =
          (fderiv ℝ (fun u ↦ B u tn) U0) (Q U0) - ilwBoundaryTimeRhs B U0 tn) := by rfl
@[simp, grind =] lemma isILWBoundaryFirst_iff {M p : ℕ} {L : Matrix (Fin M) (Fin M) ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)}
    {tn : ℝ} {U0 Vstar1 U1 : Fin M → ℝ} :
    IsILWBoundaryFirst L F Q B tn U0 Vstar1 U1 ↔
      (∀ m : Fin M, p ≤ m.1 → (L *ᵥ U1) m = Vstar1 m) ∧
        (fderiv ℝ (fun u ↦ B u tn) U0) ((fderiv ℝ F U0) U1) =
          (fderiv ℝ (fun u ↦ B u tn) U0) (Q U0) - ilwBoundaryTimeRhs B U0 tn := by rfl

/-- Differentiating the boundary condition `B (U t xb) t = 0` with respect to `t` yields
`B_U(U(t_n, x_b), t_n) ∂_t U(t_n, x_b) = -∂_t B(U(t_n, x_b), t_n)`. -/
theorem fderiv_boundary_deriv_time_eq {M p : ℕ}
    {B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)} {U : ℝ → ℝ → (Fin M → ℝ)} {tn xb : ℝ}
    (hBC : ∀ t : ℝ, B (U t xb) t = 0)
    (hB : DifferentiableAt ℝ (Function.uncurry B) (U tn xb, tn))
    (hUt : DifferentiableAt ℝ (fun t ↦ U t xb) tn) :
    (fderiv ℝ (fun u ↦ B u tn) (U tn xb)) (deriv (fun t ↦ U t xb) tn) =
      ilwBoundaryTimeRhs B (U tn xb) tn := by
  let u₀ : Fin M → ℝ := U tn xb
  let ut : Fin M → ℝ := deriv (fun t ↦ U t xb) tn
  let D := fderiv ℝ (Function.uncurry B) (u₀, tn)
  let γ : ℝ → (Fin M → ℝ) × ℝ := fun t ↦ (U t xb, t)
  have hγ : HasDerivAt γ (ut, 1) tn := HasDerivAt.prodMk hUt.hasDerivAt (hasDerivAt_id' tn)
  have hcurve := (show HasFDerivAt (Function.uncurry B) D (γ tn) from hB.hasFDerivAt)
    |>.comp_hasDerivAt tn hγ
  change HasDerivAt (fun t ↦ B (U t xb) t) (D (ut, 1)) tn at hcurve
  have hzero : HasDerivAt (fun t ↦ B (U t xb) t) 0 tn := by
    simpa [funext hBC] using hasDerivAt_const tn (0 : Fin p → ℝ)
  have htot : D (ut, 1) = 0 := hcurve.unique hzero
  let ι : (Fin M → ℝ) → (Fin M → ℝ) × ℝ := fun u ↦ (u, tn)
  have hι : HasFDerivAt ι (ContinuousLinearMap.inl ℝ (Fin M → ℝ) ℝ) u₀ :=
    hasFDerivAt_prodMk_left u₀ tn
  have hBU := (show HasFDerivAt (Function.uncurry B) D (ι u₀) from hB.hasFDerivAt).comp u₀ hι
  change HasFDerivAt (fun u ↦ B u tn)
    (D.comp (ContinuousLinearMap.inl ℝ (Fin M → ℝ) ℝ)) u₀ at hBU
  let τ : ℝ → (Fin M → ℝ) × ℝ := fun t ↦ (u₀, t)
  have hτ : HasDerivAt τ (0, 1) tn := HasDerivAt.prodMk (hasDerivAt_const tn u₀) (hasDerivAt_id' tn)
  have hBt := (show HasFDerivAt (Function.uncurry B) D (τ tn) from hB.hasFDerivAt)
    |>.comp_hasDerivAt tn hτ
  change HasDerivAt (fun t ↦ B u₀ t) (D (0, 1)) tn at hBt
  have hsplit : D (ut, 1) = (fderiv ℝ (fun u ↦ B u tn) u₀) ut + deriv (fun t ↦ B u₀ t) tn := by
    rw [hBU.fderiv, hBt.deriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ← D.map_add]; simp
  rw [ilwBoundaryTimeRhs_apply]
  exact eq_neg_of_add_eq_zero_left (hsplit ▸ htot)

/-- **Exact PDE-to-ILW derivation**: any smooth solution `U` of `∂_t U + ∂_x F(U) = Q(U)` on `Ω`
satisfying the boundary condition `∀ t, B (U t xb) t = 0` at `xb ∈ Ω` satisfies both the boundary
time-derivative relation and the first-order inverse Lax–Wendroff system `IsILWBoundaryFirst` for
`∂_x U(t_n, x_b)`. -/
theorem isILWBoundaryFirst_of_solution {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)}
    {U : ℝ → ℝ → (Fin M → ℝ)} {Ω : Set ℝ} {tn xb : ℝ}
    (hSol : IsHyperbolicSourceSolution1D F Q U Ω) (hxb : xb ∈ Ω)
    (hBC : ∀ t : ℝ, B (U t xb) t = 0) (hF : DifferentiableAt ℝ F (U tn xb))
    (hB : DifferentiableAt ℝ (Function.uncurry B) (U tn xb, tn))
    (hUt : DifferentiableAt ℝ (fun t ↦ U t xb) tn) (hUx : DifferentiableAt ℝ (U tn) xb) :
    (fderiv ℝ (fun u ↦ B u tn) (U tn xb)) (deriv (fun t ↦ U t xb) tn) =
        ilwBoundaryTimeRhs B (U tn xb) tn ∧
      IsILWBoundaryFirst L F Q B tn (U tn xb) (L *ᵥ deriv (U tn) xb) (deriv (U tn) xb) := by
  have htime := fderiv_boundary_deriv_time_eq hBC hB hUt
  refine ⟨htime, fun _ _ ↦ rfl, ?_⟩
  rw [eq_sub_of_add_eq' (hSol.deriv_time_add_fderiv_flux hxb hF hUx), map_sub, htime]

/-- The Kreiss boundary-characteristic linear operator mapping a candidate spatial derivative
`u : Fin M → ℝ` to its outgoing characteristic components `(L *ᵥ u)_m` (`p ≤ m.1`) paired with the
projected incoming flux `B_U(U0, t_n) (F_U(U0) u)`. -/
noncomputable def ilwKreissLinearMap {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (F : (Fin M → ℝ) → (Fin M → ℝ)) (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ))
    (tn : ℝ) (U0 : Fin M → ℝ) :
    (Fin M → ℝ) →ₗ[ℝ] ({m : Fin M // p ≤ m.1} → ℝ) × (Fin p → ℝ) :=
  LinearMap.prod
    ((LinearMap.funLeft ℝ ℝ (Subtype.val : {m : Fin M // p ≤ m.1} → Fin M)).comp L.mulVecLin)
    (((fderiv ℝ (fun v ↦ B v tn) U0).toLinearMap).comp ((fderiv ℝ F U0).toLinearMap))
lemma ilwKreissLinearMap_def {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (F : (Fin M → ℝ) → (Fin M → ℝ)) (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ))
    (tn : ℝ) (U0 : Fin M → ℝ) :
    ilwKreissLinearMap L F B tn U0 = LinearMap.prod
      ((LinearMap.funLeft ℝ ℝ (Subtype.val : {m : Fin M // p ≤ m.1} → Fin M)).comp L.mulVecLin)
      (((fderiv ℝ (fun v ↦ B v tn) U0).toLinearMap).comp ((fderiv ℝ F U0).toLinearMap)) := by rfl
@[simp, grind =] lemma ilwKreissLinearMap_apply {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (F : (Fin M → ℝ) → (Fin M → ℝ)) (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ))
    (tn : ℝ) (U0 u : Fin M → ℝ) :
    ilwKreissLinearMap L F B tn U0 u =
      (fun m ↦ (L *ᵥ u) m.1, (fderiv ℝ (fun v ↦ B v tn) U0) ((fderiv ℝ F U0) u)) := by rfl

/-- Linear-operator reformulation of `IsILWBoundaryFirst` via `ilwKreissLinearMap`. -/
theorem isILWBoundaryFirst_iff_ilwKreissLinearMap {M p : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (B : (Fin M → ℝ) → ℝ → (Fin p → ℝ))
    (tn : ℝ) (U0 Vstar1 U1 : Fin M → ℝ) :
    IsILWBoundaryFirst L F Q B tn U0 Vstar1 U1 ↔
      ilwKreissLinearMap L F B tn U0 U1 =
        (fun m ↦ Vstar1 m.1,
          (fderiv ℝ (fun v ↦ B v tn) U0) (Q U0) - ilwBoundaryTimeRhs B U0 tn) := by
  simp only [isILWBoundaryFirst_iff, ilwKreissLinearMap_apply, Prod.mk.injEq, funext_iff,
    Subtype.forall]

/-- Under Kreiss bijectivity of `ilwKreissLinearMap L F B tn U0`, the first-order ILW boundary
system admits a unique solution `U1 : Fin M → ℝ`. -/
theorem existsUnique_isILWBoundaryFirst {M p : ℕ} {L : Matrix (Fin M) (Fin M) ℝ}
    {F : (Fin M → ℝ) → (Fin M → ℝ)} (Q : (Fin M → ℝ) → (Fin M → ℝ))
    {B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)} {tn : ℝ} {U0 : Fin M → ℝ} (Vstar1 : Fin M → ℝ)
    (hKreiss : Function.Bijective (ilwKreissLinearMap L F B tn U0)) :
    ∃! U1 : Fin M → ℝ, IsILWBoundaryFirst L F Q B tn U0 Vstar1 U1 := by
  simp_rw [isILWBoundaryFirst_iff_ilwKreissLinearMap]
  exact hKreiss.existsUnique _

/-- **Second-order error propagation of the first-order ILW boundary solver**: if `F` and
`Function.uncurry B` are `C^2`, `Q` is `C^1`, `ilwKreissLinearMap` is bijective at `uExact`,
`U0 dx - uExact = O(dx ^ 3)`, and `Vstar1 dx - L *ᵥ uxExact = O(dx ^ 2)`, then any family `U1 dx`
solving `IsILWBoundaryFirst` satisfies `U1 dx - uxExact = O(dx ^ 2)` as `dx → 0+`. -/
theorem isBigO_ilwBoundaryFirst_sub {M p : ℕ} {L : Matrix (Fin M) (Fin M) ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)}
    {tn : ℝ} {uExact uxExact : Fin M → ℝ} {U0 Vstar1 U1 : ℝ → (Fin M → ℝ)}
    (hF : ContDiff ℝ 2 F) (hB : ContDiff ℝ 2 (Function.uncurry B)) (hQ : ContDiff ℝ 1 Q)
    (hKreiss : Function.Bijective (ilwKreissLinearMap L F B tn uExact))
    (hExact : IsILWBoundaryFirst L F Q B tn uExact (L *ᵥ uxExact) uxExact)
    (hApprox : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      IsILWBoundaryFirst L F Q B tn (U0 dx) (Vstar1 dx) (U1 dx))
    (hU0 : (fun dx ↦ U0 dx - uExact) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 3)
    (hV1 : (fun dx ↦ Vstar1 dx - L *ᵥ uxExact) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2) :
    (fun dx ↦ U1 dx - uxExact) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2 := by
  let OutT := ({m : Fin M // p ≤ m.1} → ℝ) × (Fin p → ℝ)
  let A₀ : (Fin M → ℝ) ≃L[ℝ] OutT :=
    (LinearEquiv.ofBijective (ilwKreissLinearMap L F B tn uExact) hKreiss).toContinuousLinearEquiv
  let A : ℝ → (Fin M → ℝ) →L[ℝ] OutT :=
    fun dx ↦ (ilwKreissLinearMap L F B tn (U0 dx)).toContinuousLinearMap
  have hU0_tend := tendsto_zero_of_isBigO_pow (by decide) hU0
  have hBU_cd : ContDiff ℝ 1 (fun u ↦ fderiv ℝ (fun v ↦ B v tn) u) :=
    (hB.comp (contDiff_id.prodMk contDiff_const)).fderiv_right (m := 1) (by norm_num)
  have hFU_cd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have hBU_sub := isBigO_comp_locallyLipschitz hBU_cd tendsto_const_nhds hU0_tend hU0
  have hcomp_cd : ContDiff ℝ 1 (fun u ↦ (fderiv ℝ (fun v ↦ B v tn) u).comp (fderiv ℝ F u)) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Fin M → ℝ) (F := Fin M → ℝ)
      (G := Fin p → ℝ)).contDiff.comp (hBU_cd.prodMk hFU_cd)
  have hcomp_sub := isBigO_comp_locallyLipschitz hcomp_cd tendsto_const_nhds hU0_tend hU0
  have hA_sub : (fun dx ↦ A dx - (A₀ : (Fin M → ℝ) →L[ℝ] OutT)) =O[posNhdsZero]
      fun dx ↦ dx ^ 3 := by
    refine (IsBigO.of_bound 1 ?_).trans hcomp_sub
    filter_upwards with dx
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    have happ : (A dx - (A₀ : (Fin M → ℝ) →L[ℝ] OutT)) u =
        ((0 : {m : Fin M // p ≤ m.1} → ℝ),
          ((fderiv ℝ (fun v ↦ B v tn) (U0 dx)).comp (fderiv ℝ F (U0 dx)) -
            (fderiv ℝ (fun v ↦ B v tn) uExact).comp (fderiv ℝ F uExact)) u) := by
      change ilwKreissLinearMap L F B tn (U0 dx) u - ilwKreissLinearMap L F B tn uExact u = _
      rw [ilwKreissLinearMap_apply, ilwKreissLinearMap_apply, Prod.mk_sub_mk]; simp
    rw [happ, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact ((fderiv ℝ (fun v ↦ B v tn) (U0 dx)).comp (fderiv ℝ F (U0 dx)) -
      (fderiv ℝ (fun v ↦ B v tn) uExact).comp (fderiv ℝ F uExact)).le_opNorm u
  have hA_tend := tendsto_zero_of_isBigO_pow (by decide) hA_sub
  have hQ_sub := isBigO_comp_locallyLipschitz hQ tendsto_const_nhds hU0_tend hU0
  have hBUQ := isBigO_clm_apply_sub hBU_sub hQ_sub (tendsto_zero_of_isBigO_pow (by decide) hQ_sub)
  have hg_eq : ∀ u, ilwBoundaryTimeRhs B u tn =
      -(fderiv ℝ (Function.uncurry B) (u, tn)) (0, 1) := fun u ↦ by
    have hd := (hB.of_le (m := 1) (by norm_num)).differentiable one_ne_zero (u, tn)
    have ht := hd.hasFDerivAt.comp_hasDerivAt tn
      (HasDerivAt.prodMk (hasDerivAt_const tn u) (hasDerivAt_id' tn))
    change HasDerivAt (fun t ↦ B u t) ((fderiv ℝ (Function.uncurry B) (u, tn)) (0, 1)) tn at ht
    rw [ilwBoundaryTimeRhs_apply, ht.deriv]
  have hg_cd : ContDiff ℝ 1 (fun u ↦ ilwBoundaryTimeRhs B u tn) := by
    have hDB : ContDiff ℝ 1 (fun u ↦ fderiv ℝ (Function.uncurry B) (u, tn)) :=
      (hB.fderiv_right (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    have hev : ContDiff ℝ 1 (fun u ↦ (fderiv ℝ (Function.uncurry B) (u, tn)) (0, 1)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := (Fin M → ℝ) × ℝ)
        (F := Fin p → ℝ)).contDiff.comp
          (hDB.prodMk (contDiff_const (c := ((0 : Fin M → ℝ), (1 : ℝ)))))
    simpa only [funext hg_eq] using hev.neg
  have hg_sub := isBigO_comp_locallyLipschitz hg_cd tendsto_const_nhds hU0_tend hU0
  let b : ℝ → OutT := fun dx ↦ (fun m ↦ Vstar1 dx m.1,
    (fderiv ℝ (fun v ↦ B v tn) (U0 dx)) (Q (U0 dx)) - ilwBoundaryTimeRhs B (U0 dx) tn)
  let b₀ : OutT := (fun m ↦ (L *ᵥ uxExact) m.1,
    (fderiv ℝ (fun v ↦ B v tn) uExact) (Q uExact) - ilwBoundaryTimeRhs B uExact tn)
  have hb_fst := clm_comp_isBigO (LinearMap.funLeft ℝ ℝ
    (Subtype.val : {m : Fin M // p ≤ m.1} → Fin M)).toContinuousLinearMap hV1
  have hb_snd : (fun dx ↦ ((fderiv ℝ (fun v ↦ B v tn) (U0 dx)) (Q (U0 dx)) -
      ilwBoundaryTimeRhs B (U0 dx) tn) -
      ((fderiv ℝ (fun v ↦ B v tn) uExact) (Q uExact) - ilwBoundaryTimeRhs B uExact tn))
      =O[posNhdsZero] fun dx ↦ dx ^ 2 :=
    ((hBUQ.sub hg_sub).trans (isBigO_pow_of_le (m := 2) (n := 3) (by decide))).congr'
      (Eventually.of_forall fun _ ↦ by abel_nf) EventuallyEq.rfl
  have hb : (fun dx ↦ b dx - b₀) =O[posNhdsZero] fun dx ↦ dx ^ 2 :=
    (isBigO_prod_mk hb_fst hb_snd).congr'
      (Eventually.of_forall fun _ ↦ by ext m <;> rfl) EventuallyEq.rfl
  have hAu₀ : (fun dx ↦ (A dx - (A₀ : (Fin M → ℝ) →L[ℝ] OutT)) uxExact) =O[posNhdsZero]
      fun dx ↦ dx ^ 2 := by
    refine ((IsBigO.of_bound ‖uxExact‖ ?_).trans hA_sub).trans
      (isBigO_pow_of_le (m := 2) (n := 3) (by decide))
    filter_upwards with dx
    rw [mul_comm]; exact (A dx - (A₀ : (Fin M → ℝ) →L[ℝ] OutT)).le_opNorm uxExact
  refine isBigO_of_perturbed_cle A₀ hA_tend ?_ ?_ (hb.sub hAu₀)
  · filter_upwards [hApprox] with dx hdx
    exact (isILWBoundaryFirst_iff_ilwKreissLinearMap L F Q B tn (U0 dx) (Vstar1 dx) (U1 dx)).mp hdx
  · exact (isILWBoundaryFirst_iff_ilwKreissLinearMap L F Q B tn uExact (L *ᵥ uxExact) uxExact).mp
      hExact

/-- Specialization of `isBigO_ilwBoundaryFirst_sub` when the boundary state `U0` is exact
(requiring no smoothness beyond Kreiss bijectivity at `U0`). -/
theorem isBigO_ilwBoundaryFirst_sub_of_eq {M p : ℕ} {L : Matrix (Fin M) (Fin M) ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {B : (Fin M → ℝ) → ℝ → (Fin p → ℝ)}
    {tn : ℝ} {U0 uxExact : Fin M → ℝ} {Vstar1 U1 : ℝ → (Fin M → ℝ)}
    (hKreiss : Function.Bijective (ilwKreissLinearMap L F B tn U0))
    (hExact : IsILWBoundaryFirst L F Q B tn U0 (L *ᵥ uxExact) uxExact)
    (hApprox : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      IsILWBoundaryFirst L F Q B tn U0 (Vstar1 dx) (U1 dx))
    (hV1 : (fun dx ↦ Vstar1 dx - L *ᵥ uxExact) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2) :
    (fun dx ↦ U1 dx - uxExact) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2 := by
  let OutT := ({m : Fin M // p ≤ m.1} → ℝ) × (Fin p → ℝ)
  let A₀ : (Fin M → ℝ) ≃L[ℝ] OutT :=
    (LinearEquiv.ofBijective (ilwKreissLinearMap L F B tn U0) hKreiss).toContinuousLinearEquiv
  let proj : (Fin M → ℝ) →L[ℝ] OutT :=
    ((ContinuousLinearMap.inl ℝ ({m : Fin M // p ≤ m.1} → ℝ) (Fin p → ℝ)).comp
      (LinearMap.funLeft ℝ ℝ (Subtype.val : {m : Fin M // p ≤ m.1} → Fin M)).toContinuousLinearMap)
  have hdiff : ∀ᶠ dx in posNhdsZero,
      U1 dx - uxExact = A₀.symm (proj (Vstar1 dx - L *ᵥ uxExact)) := by
    filter_upwards [hApprox] with dx hdx
    have h1 := (isILWBoundaryFirst_iff_ilwKreissLinearMap L F Q B tn U0 (Vstar1 dx) (U1 dx)).mp hdx
    have h0 := (isILWBoundaryFirst_iff_ilwKreissLinearMap L F Q B tn U0 (L *ᵥ uxExact) uxExact).mp
      hExact
    apply A₀.injective
    rw [A₀.apply_symm_apply, map_sub]
    have hA₀ : ∀ v, A₀ v = ilwKreissLinearMap L F B tn U0 v := fun _ ↦ rfl
    rw [hA₀, hA₀, h1, h0, Prod.mk_sub_mk]
    ext m <;> simp [proj]
  exact (clm_comp_isBigO ((A₀.symm : OutT →L[ℝ] (Fin M → ℝ)).comp proj) hV1).congr'
    (hdiff.mono fun _ h ↦ h.symm) EventuallyEq.rfl

/-- Second-order boundary derivative reconstruction `U^{n,(2)} = L⁻¹ *ᵥ V^{*(2)}` from extrapolated
characteristic second derivatives. -/
noncomputable def ilwBoundarySecond {M : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (Vstar2 : Fin M → ℝ) : Fin M → ℝ := L⁻¹ *ᵥ Vstar2
lemma ilwBoundarySecond_def {M : ℕ} (L : Matrix (Fin M) (Fin M) ℝ) :
    ilwBoundarySecond L = L⁻¹.mulVec := by rfl
@[simp, grind =] lemma ilwBoundarySecond_apply {M : ℕ} (L : Matrix (Fin M) (Fin M) ℝ)
    (Vstar2 : Fin M → ℝ) : ilwBoundarySecond L Vstar2 = L⁻¹ *ᵥ Vstar2 := by rfl

/-- When `L` is nonsingular (`IsUnit L.det`), `ilwBoundarySecond L Vstar2` solves
`L *ᵥ U2 = Vstar2`. -/
theorem mulVec_ilwBoundarySecond {M : ℕ} {L : Matrix (Fin M) (Fin M) ℝ} (hL : IsUnit L.det)
    (Vstar2 : Fin M → ℝ) : L *ᵥ ilwBoundarySecond L Vstar2 = Vstar2 := by
  rw [ilwBoundarySecond_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL, Matrix.one_mulVec]

/-- Uniqueness of the second-order characteristic reconstruction `ilwBoundarySecond` when `L` is
nonsingular. -/
theorem eq_ilwBoundarySecond_of_mulVec_eq {M : ℕ} {L : Matrix (Fin M) (Fin M) ℝ}
    (hL : IsUnit L.det) {Vstar2 U2 : Fin M → ℝ} (hEq : L *ᵥ U2 = Vstar2) :
    U2 = ilwBoundarySecond L Vstar2 := by
  rw [ilwBoundarySecond_apply, ← hEq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL,
    Matrix.one_mulVec]

/-- First-order `O(dx)` accuracy of `ilwBoundarySecond`: if `IsUnit L.det` and
`Vstar2 dx - L *ᵥ Uxx = O(dx)`, then `ilwBoundarySecond L (Vstar2 dx) - Uxx = O(dx)`. -/
theorem isBigO_ilwBoundarySecond_sub {M : ℕ} {L : Matrix (Fin M) (Fin M) ℝ} (hL : IsUnit L.det)
    {Uxx : Fin M → ℝ} {Vstar2 : ℝ → (Fin M → ℝ)}
    (hV2 : (fun dx ↦ Vstar2 dx - L *ᵥ Uxx) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx) :
    (fun dx ↦ ilwBoundarySecond L (Vstar2 dx) - Uxx) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx := by
  let invMap : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) := L⁻¹.mulVecLin.toContinuousLinearMap
  have hcongr : ∀ dx, ilwBoundarySecond L (Vstar2 dx) - Uxx = invMap (Vstar2 dx - L *ᵥ Uxx) := by
    intro dx
    have hUxx : L⁻¹ *ᵥ (L *ᵥ Uxx) = Uxx := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL, Matrix.one_mulVec]
    simp [invMap, ilwBoundarySecond_apply, Matrix.mulVec_sub, hUxx]
  exact (clm_comp_isBigO invMap hV2).congr'
    (Eventually.of_forall fun dx ↦ (hcongr dx).symm) EventuallyEq.rfl

end ILWBoundary1D

/-! ### Boundary IMEX-RK Stage Solvers for Stage Values and Spatial Derivatives -/

section BoundaryIMEXStages1D

/-- General `s`-stage boundary algebraic equation at stage `i : Fin s` for the boundary stage
approximations `Ustage0` from initial boundary value `U0` and stage first derivatives `Ustage1`. -/
def IsBoundaryIMEXStageVal {s M : ℕ} (T : IMEXButcherTableau s) (dt : ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (U0 : Fin M → ℝ)
    (Ustage0 Ustage1 : Fin s → (Fin M → ℝ)) (i : Fin s) : Prop :=
  Ustage0 i = U0 -
    dt • ∑ j : Fin s, T.explicit.matrix i j • (fderiv ℝ F (Ustage0 j)) (Ustage1 j) +
    dt • ∑ j : Fin s, T.implicit.matrix i j • Q (Ustage0 j)
lemma isBoundaryIMEXStageVal_def {s M : ℕ} (T : IMEXButcherTableau s) (dt : ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (U0 : Fin M → ℝ)
    (Ustage0 Ustage1 : Fin s → (Fin M → ℝ)) (i : Fin s) :
    IsBoundaryIMEXStageVal T dt F Q U0 Ustage0 Ustage1 i = (Ustage0 i = U0 -
      dt • ∑ j : Fin s, T.explicit.matrix i j • (fderiv ℝ F (Ustage0 j)) (Ustage1 j) +
      dt • ∑ j : Fin s, T.implicit.matrix i j • Q (Ustage0 j)) := by rfl
@[simp, grind =] lemma isBoundaryIMEXStageVal_iff {s M : ℕ} {T : IMEXButcherTableau s} {dt : ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {U0 : Fin M → ℝ}
    {Ustage0 Ustage1 : Fin s → (Fin M → ℝ)} {i : Fin s} :
    IsBoundaryIMEXStageVal T dt F Q U0 Ustage0 Ustage1 i ↔ Ustage0 i = U0 -
      dt • ∑ j : Fin s, T.explicit.matrix i j • (fderiv ℝ F (Ustage0 j)) (Ustage1 j) +
      dt • ∑ j : Fin s, T.implicit.matrix i j • Q (Ustage0 j) := by rfl

/-- General `s`-stage differentiated boundary equation at stage `i : Fin s` for the boundary first
derivatives `Ustage1` from initial derivative `U1` and stage boundary approximations `Ustage0`,
`Ustage1`, `Ustage2`. -/
def IsBoundaryIMEXStageDeriv {s M : ℕ} (T : IMEXButcherTableau s) (dt : ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (U1 : Fin M → ℝ)
    (Ustage0 Ustage1 Ustage2 : Fin s → (Fin M → ℝ)) (i : Fin s) : Prop :=
  Ustage1 i = U1 -
    dt • ∑ j : Fin s, T.explicit.matrix i j •
      (fderiv ℝ (fderiv ℝ F) (Ustage0 j) (Ustage1 j) (Ustage1 j) +
        (fderiv ℝ F (Ustage0 j)) (Ustage2 j)) +
    dt • ∑ j : Fin s, T.implicit.matrix i j • (fderiv ℝ Q (Ustage0 j)) (Ustage1 j)
lemma isBoundaryIMEXStageDeriv_def {s M : ℕ} (T : IMEXButcherTableau s) (dt : ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (U1 : Fin M → ℝ)
    (Ustage0 Ustage1 Ustage2 : Fin s → (Fin M → ℝ)) (i : Fin s) :
    IsBoundaryIMEXStageDeriv T dt F Q U1 Ustage0 Ustage1 Ustage2 i = (Ustage1 i = U1 -
      dt • ∑ j : Fin s, T.explicit.matrix i j •
        (fderiv ℝ (fderiv ℝ F) (Ustage0 j) (Ustage1 j) (Ustage1 j) +
          (fderiv ℝ F (Ustage0 j)) (Ustage2 j)) +
      dt • ∑ j : Fin s, T.implicit.matrix i j • (fderiv ℝ Q (Ustage0 j)) (Ustage1 j)) := by rfl
@[simp, grind =] lemma isBoundaryIMEXStageDeriv_iff {s M : ℕ} {T : IMEXButcherTableau s} {dt : ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {U1 : Fin M → ℝ}
    {Ustage0 Ustage1 Ustage2 : Fin s → (Fin M → ℝ)} {i : Fin s} :
    IsBoundaryIMEXStageDeriv T dt F Q U1 Ustage0 Ustage1 Ustage2 i ↔ Ustage1 i = U1 -
      dt • ∑ j : Fin s, T.explicit.matrix i j •
        (fderiv ℝ (fderiv ℝ F) (Ustage0 j) (Ustage1 j) (Ustage1 j) +
          (fderiv ℝ F (Ustage0 j)) (Ustage2 j)) +
      dt • ∑ j : Fin s, T.implicit.matrix i j • (fderiv ℝ Q (Ustage0 j)) (Ustage1 j) := by rfl

/-- Triangular decomposition of `IsBoundaryIMEXStageVal` for a DIRK–explicit IMEX Butcher tableau,
isolating strictly earlier stages `j < i` and the diagonal implicit source evaluation `j = i`. -/
theorem isBoundaryIMEXStageVal_iff_of_isDIRKExplicit {s M : ℕ} {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) {dt : ℝ} {F Q : (Fin M → ℝ) → (Fin M → ℝ)}
    {U0 : Fin M → ℝ} {Ustage0 Ustage1 : Fin s → (Fin M → ℝ)} (i : Fin s) :
    IsBoundaryIMEXStageVal T dt F Q U0 Ustage0 Ustage1 i ↔
      Ustage0 i = U0 -
        dt • ∑ j ∈ Finset.univ.filter (· < i),
          T.explicit.matrix i j • (fderiv ℝ F (Ustage0 j)) (Ustage1 j) +
        dt • ∑ j ∈ Finset.univ.filter (· < i), T.implicit.matrix i j • Q (Ustage0 j) +
        (dt * T.implicit.matrix i i) • Q (Ustage0 i) := by
  obtain ⟨hDI, hExp⟩ := IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK
  have hpart : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt, eq_comm]
  rw [isBoundaryIMEXStageVal_iff,
    sum_smul_eq_filter_lt_of_isExplicit hExp i (fun j ↦ (fderiv ℝ F (Ustage0 j)) (Ustage1 j)),
    sum_smul_eq_filter_le_of_isDiagonallyImplicit hDI i (fun j ↦ Q (Ustage0 j)),
    hpart, Finset.sum_insert (by simp), smul_add, smul_smul]
  exact Eq.to_iff (congrArg (Ustage0 i = ·) (by abel))

/-- Triangular decomposition of `IsBoundaryIMEXStageDeriv` for a DIRK–explicit IMEX Butcher
tableau, isolating strictly earlier stages `j < i` and the diagonal implicit Jacobian term
`(dt * a_{ii}) • Q_U(Ustage0 i) (Ustage1 i)`. -/
theorem isBoundaryIMEXStageDeriv_iff_of_isDIRKExplicit {s M : ℕ} {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) {dt : ℝ} {F Q : (Fin M → ℝ) → (Fin M → ℝ)}
    {U1 : Fin M → ℝ} {Ustage0 Ustage1 Ustage2 : Fin s → (Fin M → ℝ)} (i : Fin s) :
    IsBoundaryIMEXStageDeriv T dt F Q U1 Ustage0 Ustage1 Ustage2 i ↔
      Ustage1 i = U1 -
        dt • ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j •
          (fderiv ℝ (fderiv ℝ F) (Ustage0 j) (Ustage1 j) (Ustage1 j) +
            (fderiv ℝ F (Ustage0 j)) (Ustage2 j)) +
        dt • ∑ j ∈ Finset.univ.filter (· < i),
          T.implicit.matrix i j • (fderiv ℝ Q (Ustage0 j)) (Ustage1 j) +
        (dt * T.implicit.matrix i i) • (fderiv ℝ Q (Ustage0 i)) (Ustage1 i) := by
  obtain ⟨hDI, hExp⟩ := IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK
  have hpart : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt, eq_comm]
  rw [isBoundaryIMEXStageDeriv_iff,
    sum_smul_eq_filter_lt_of_isExplicit hExp i (fun j ↦
      fderiv ℝ (fderiv ℝ F) (Ustage0 j) (Ustage1 j) (Ustage1 j) +
        (fderiv ℝ F (Ustage0 j)) (Ustage2 j)),
    sum_smul_eq_filter_le_of_isDiagonallyImplicit hDI i
      (fun j ↦ (fderiv ℝ Q (Ustage0 j)) (Ustage1 j)),
    hpart, Finset.sum_insert (by simp), smul_add, smul_smul]
  exact Eq.to_iff (congrArg (Ustage1 i = ·) (by abel))

/-- First-stage boundary value algebraic equation
`U^{(1),(0)} = U^{n,(0)} - (ã_{10} * dt) • F_U(U^{n,(0)}) U^{n,(1)} +
(dt * a_{11}) • Q(U^{(1),(0)})`. -/
def IsFirstBoundaryStageVal {M : ℕ} (aTilde aImp dt : ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (U0 U1 Ustage0 : Fin M → ℝ) : Prop :=
  Ustage0 = U0 - (aTilde * dt) • (fderiv ℝ F U0) U1 + (dt * aImp) • Q Ustage0
lemma isFirstBoundaryStageVal_def {M : ℕ} (aTilde aImp dt : ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (U0 U1 Ustage0 : Fin M → ℝ) :
    IsFirstBoundaryStageVal aTilde aImp dt F Q U0 U1 Ustage0 =
      (Ustage0 = U0 - (aTilde * dt) • (fderiv ℝ F U0) U1 + (dt * aImp) • Q Ustage0) := by rfl
@[simp, grind =] lemma isFirstBoundaryStageVal_iff {M : ℕ} {aTilde aImp dt : ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {U0 U1 Ustage0 : Fin M → ℝ} :
    IsFirstBoundaryStageVal aTilde aImp dt F Q U0 U1 Ustage0 ↔
      Ustage0 = U0 - (aTilde * dt) • (fderiv ℝ F U0) U1 + (dt * aImp) • Q Ustage0 := by rfl

/-- Differentiated first-stage boundary linear equation for `U^{(1),(1)} ≈ ∂_x U^{(1)}(x_b)`. -/
def IsFirstBoundaryStageDeriv {M : ℕ} (aTilde aImp dt : ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (U0 U1 U2 Ustage0 Ustage1 : Fin M → ℝ) : Prop :=
  Ustage1 = U1 -
    (aTilde * dt) • (fderiv ℝ (fderiv ℝ F) U0 U1 U1 + (fderiv ℝ F U0) U2) +
    (dt * aImp) • (fderiv ℝ Q Ustage0) Ustage1
lemma isFirstBoundaryStageDeriv_def {M : ℕ} (aTilde aImp dt : ℝ)
    (F Q : (Fin M → ℝ) → (Fin M → ℝ)) (U0 U1 U2 Ustage0 Ustage1 : Fin M → ℝ) :
    IsFirstBoundaryStageDeriv aTilde aImp dt F Q U0 U1 U2 Ustage0 Ustage1 = (Ustage1 = U1 -
      (aTilde * dt) • (fderiv ℝ (fderiv ℝ F) U0 U1 U1 + (fderiv ℝ F U0) U2) +
      (dt * aImp) • (fderiv ℝ Q Ustage0) Ustage1) := by rfl
@[simp, grind =] lemma isFirstBoundaryStageDeriv_iff {M : ℕ} {aTilde aImp dt : ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {U0 U1 U2 Ustage0 Ustage1 : Fin M → ℝ} :
    IsFirstBoundaryStageDeriv aTilde aImp dt F Q U0 U1 U2 Ustage0 Ustage1 ↔ Ustage1 = U1 -
      (aTilde * dt) • (fderiv ℝ (fderiv ℝ F) U0 U1 U1 + (fderiv ℝ F U0) U2) +
      (dt * aImp) • (fderiv ℝ Q Ustage0) Ustage1 := by rfl

/-- Stage-`1` bridge for `ars443Tableau`: when stage `0` carries `(U0, U1)`, the general boundary
equation `IsBoundaryIMEXStageVal ars443Tableau` at `1 : Fin 5` reduces to
`IsFirstBoundaryStageVal (1 / 2) (1 / 2)`. -/
theorem isBoundaryIMEXStageVal_ars443Tableau_one_iff {M : ℕ} {dt : ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {U0 : Fin M → ℝ}
    {Ustage0 Ustage1 : Fin 5 → (Fin M → ℝ)} (h0 : Ustage0 0 = U0) :
    IsBoundaryIMEXStageVal ars443Tableau dt F Q U0 Ustage0 Ustage1 1 ↔
      IsFirstBoundaryStageVal (1 / 2) (1 / 2) dt F Q U0 (Ustage1 0) (Ustage0 1) := by
  rw [isBoundaryIMEXStageVal_iff, isFirstBoundaryStageVal_iff, ars443Tableau_def]
  simp only [Fin.sum_univ_five, Matrix.of_apply, Fin.coe_ofNat_eq_mod, Nat.mod_succ, zero_smul,
    add_zero, zero_add, h0, smul_smul, mul_comm dt (1 / 2 : ℝ)]

/-- Stage-`1` differentiated bridge for `ars443Tableau`: when stage `0` carries `(U0, U1, U2)`, the
general differentiated boundary equation `IsBoundaryIMEXStageDeriv ars443Tableau` at `1 : Fin 5`
reduces to `IsFirstBoundaryStageDeriv (1 / 2) (1 / 2)`. -/
theorem isBoundaryIMEXStageDeriv_ars443Tableau_one_iff {M : ℕ} {dt : ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {U0 U1 : Fin M → ℝ}
    {Ustage0 Ustage1 Ustage2 : Fin 5 → (Fin M → ℝ)}
    (h0 : Ustage0 0 = U0) (h1 : Ustage1 0 = U1) :
    IsBoundaryIMEXStageDeriv ars443Tableau dt F Q U1 Ustage0 Ustage1 Ustage2 1 ↔
      IsFirstBoundaryStageDeriv (1 / 2) (1 / 2) dt F Q U0 U1
        (Ustage2 0) (Ustage0 1) (Ustage1 1) := by
  rw [isBoundaryIMEXStageDeriv_iff, isFirstBoundaryStageDeriv_iff, ars443Tableau_def]
  simp only [Fin.sum_univ_five, Matrix.of_apply, Fin.coe_ofNat_eq_mod, Nat.mod_succ, zero_smul,
    add_zero, zero_add, h0, h1, smul_smul, mul_comm dt (1 / 2 : ℝ)]

/-- **Exact spatial differentiation of the first boundary stage equation**: if `Un` and `Ustage`
satisfy `∀ x, Ustage x = Un x - (aTilde * dt) • deriv (F ∘ Un) x + (dt * aImp) • Q (Ustage x)` with
`C^2` flux `F`, `C^2` profile `Un`, and differentiability of `Q` at `Ustage xb` and `Ustage` at
`xb`, then `deriv Ustage xb` satisfies `IsFirstBoundaryStageDeriv`. -/
theorem deriv_boundaryStage_eq {M : ℕ} {aTilde aImp dt : ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {Un Ustage : ℝ → (Fin M → ℝ)} {xb : ℝ}
    (hStage : ∀ x : ℝ,
      Ustage x = Un x - (aTilde * dt) • deriv (F ∘ Un) x + (dt * aImp) • Q (Ustage x))
    (hF : ContDiff ℝ 2 F) (hUn : ContDiff ℝ 2 Un)
    (hQ : DifferentiableAt ℝ Q (Ustage xb)) (hUstage : DifferentiableAt ℝ Ustage xb) :
    IsFirstBoundaryStageDeriv aTilde aImp dt F Q
      (Un xb) (deriv Un xb) (iteratedDeriv 2 Un xb) (Ustage xb) (deriv Ustage xb) := by
  have hUn1 := (hUn.of_le (m := 1) (by norm_num)).differentiable one_ne_zero xb
  have hFUn : ContDiff ℝ 2 (F ∘ Un) := hF.comp hUn
  have hdFUn_diff := ((contDiff_succ_iff_deriv.mp hFUn).2.2.differentiable one_ne_zero) xb
  have hdFUn : HasDerivAt (fun x ↦ (aTilde * dt) • deriv (F ∘ Un) x)
      ((aTilde * dt) • (fderiv ℝ (fderiv ℝ F) (Un xb) (deriv Un xb) (deriv Un xb) +
        fderiv ℝ F (Un xb) (iteratedDeriv 2 Un xb))) xb := by
    have h2 := iteratedDeriv_two_flux_comp_eq hF hUn xb
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    exact (h2 ▸ hdFUn_diff.hasDerivAt).const_smul (aTilde * dt)
  have hdQ : HasDerivAt (fun x ↦ (dt * aImp) • Q (Ustage x))
      ((dt * aImp) • (fderiv ℝ Q (Ustage xb)) (deriv Ustage xb)) xb :=
    (hQ.hasFDerivAt.comp_hasDerivAt xb hUstage.hasDerivAt).const_smul (dt * aImp)
  have hrhs := ((hUn1.hasDerivAt.sub hdFUn).add hdQ).deriv
  have hcongr : (Un - fun x ↦ (aTilde * dt) • deriv (F ∘ Un) x) +
      (fun x ↦ (dt * aImp) • Q (Ustage x)) = Ustage := funext fun x ↦ (hStage x).symm
  rw [hcongr] at hrhs
  exact isFirstBoundaryStageDeriv_iff.mpr hrhs

/-- **Banach contraction existence and uniqueness for `IsFirstBoundaryStageVal`**: if `Q` is
`K`-Lipschitz and `|dt * aImp| * K < 1`, there exists a unique `Ustage0 : Fin M → ℝ` solving
`IsFirstBoundaryStageVal`. -/
theorem existsUnique_isFirstBoundaryStageVal {M : ℕ} (aTilde aImp dt : ℝ)
    (F : (Fin M → ℝ) → (Fin M → ℝ)) {Q : (Fin M → ℝ) → (Fin M → ℝ)} {K : ℝ≥0}
    (U0 U1 : Fin M → ℝ) (hQ : LipschitzWith K Q) (hdt : |dt * aImp| * (K : ℝ) < 1) :
    ∃! Ustage0 : Fin M → ℝ, IsFirstBoundaryStageVal aTilde aImp dt F Q U0 U1 Ustage0 := by
  let G : (Fin M → ℝ) → (Fin M → ℝ) :=
    fun u ↦ U0 - (aTilde * dt) • (fderiv ℝ F U0) U1 + (dt * aImp) • Q u
  have hκ_nonneg : 0 ≤ |dt * aImp| * (K : ℝ) := mul_nonneg (abs_nonneg _) K.coe_nonneg
  have hcontr : ContractingWith ⟨|dt * aImp| * (K : ℝ), hκ_nonneg⟩ G := by
    refine ⟨by exact_mod_cast hdt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (G u) (G v) ≤ (|dt * aImp| * (K : ℝ)) * dist u v
    have hsub : G u - G v = (dt * aImp) • (Q u - Q v) := by simp [G, smul_sub]
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hQ.dist_le_mul u v) (abs_nonneg _)
  refine ⟨hcontr.fixedPoint G, isFirstBoundaryStageVal_iff.mpr hcontr.fixedPoint_isFixedPt.symm,
    fun _ hu ↦ hcontr.fixedPoint_unique (isFirstBoundaryStageVal_iff.mp hu).symm⟩

/-- **Third-order `O(dx ^ 3)` accuracy of `IsFirstBoundaryStageVal`**: under hyperbolic CFL scaling
`dt = O(dx)`, `C^2` flux `F`, `K`-Lipschitz source `Q`, `U0 dx - Un xb = O(dx ^ 3)`, and
`U1 dx - deriv Un xb = O(dx ^ 2)`, the numerical boundary stage solution `Ustage0 dx` approximates
the exact boundary stage solution `Uexact dx` to `O(dx ^ 3)`. -/
theorem isBigO_firstBoundaryStageVal_sub {M : ℕ} {aTilde aImp : ℝ} {dt : ℝ → ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {K : ℝ≥0} {Un : ℝ → (Fin M → ℝ)} {xb : ℝ}
    {U0 U1 Uexact Ustage0 : ℝ → (Fin M → ℝ)}
    (hCFL : dt =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx)
    (hF : ContDiff ℝ 2 F) (hQ : LipschitzWith K Q)
    (hU0 : (fun dx ↦ U0 dx - Un xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 3)
    (hU1 : (fun dx ↦ U1 dx - deriv Un xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2)
    (hExact : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      Uexact dx = Un xb - (aTilde * dt dx) • (fderiv ℝ F (Un xb)) (deriv Un xb) +
        (dt dx * aImp) • Q (Uexact dx))
    (hStage : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      IsFirstBoundaryStageVal aTilde aImp (dt dx) F Q (U0 dx) (U1 dx) (Ustage0 dx)) :
    (fun dx ↦ Ustage0 dx - Uexact dx) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 3 := by
  have hdt_tend : Tendsto dt posNhdsZero (nhds 0) := hCFL.trans_tendsto tendsto_id_posNhdsZero
  have hsmall : ∀ᶠ dx in posNhdsZero, |dt dx * aImp| * (K : ℝ) ≤ 1 / 2 := by
    have hlim : Tendsto (fun dx ↦ |dt dx * aImp| * (K : ℝ)) posNhdsZero (nhds 0) := by
      simpa using ((hdt_tend.mul_const aImp).abs.mul_const (K : ℝ))
    exact hlim.eventually (ge_mem_nhds (by positivity))
  have hFU_sub := (isBigO_comp_locallyLipschitz (hF.fderiv_right (m := 1) (by norm_num))
    tendsto_const_nhds (tendsto_zero_of_isBigO_pow (by decide) hU0) hU0).trans
      (isBigO_pow_of_le (m := 2) (n := 3) (by decide))
  have hflux_err := isBigO_clm_apply_sub hFU_sub hU1 (tendsto_zero_of_isBigO_pow (by decide) hU1)
  have hdt_a : (fun dx ↦ aTilde * dt dx) =O[posNhdsZero] fun dx ↦ dx ^ 1 := by
    simpa only [pow_one] using hCFL.const_mul_left aTilde
  have hscaled_flux := isBigO_smul_pow (j := 1) (k := 2) hdt_a hflux_err
  let defVec : ℝ → (Fin M → ℝ) := fun dx ↦ (U0 dx - Un xb) -
    (aTilde * dt dx) • ((fderiv ℝ F (U0 dx)) (U1 dx) - (fderiv ℝ F (Un xb)) (deriv Un xb))
  refine (IsBigO.of_bound 2 ?_).trans (hU0.sub hscaled_flux)
  filter_upwards [hExact, hStage, hsmall] with dx hex hst hsm
  have hst' := isFirstBoundaryStageVal_iff.mp hst
  have hrel : Ustage0 dx - Uexact dx =
      defVec dx + (dt dx * aImp) • (Q (Ustage0 dx) - Q (Uexact dx)) := by
    conv_lhs => rw [hst', hex]
    simp only [defVec, smul_sub]; abel
  have hQlip : ‖(dt dx * aImp) • (Q (Ustage0 dx) - Q (Uexact dx))‖ ≤
      (1 / 2 : ℝ) * ‖Ustage0 dx - Uexact dx‖ := by
    calc
      ‖(dt dx * aImp) • (Q (Ustage0 dx) - Q (Uexact dx))‖
          = |dt dx * aImp| * ‖Q (Ustage0 dx) - Q (Uexact dx)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |dt dx * aImp| * ((K : ℝ) * ‖Ustage0 dx - Uexact dx‖) :=
          mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using hQ.dist_le_mul (Ustage0 dx) (Uexact dx)) (abs_nonneg _)
      _ = (|dt dx * aImp| * (K : ℝ)) * ‖Ustage0 dx - Uexact dx‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖Ustage0 dx - Uexact dx‖ :=
          mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
  linarith [(congrArg norm hrel).trans_le (norm_add_le _ _)]

/-- **Linear unique solvability of `IsFirstBoundaryStageDeriv`**: whenever the shifted
source-Jacobian operator `LinearMap.id - (dt * aImp) • (fderiv ℝ Q Ustage0).toLinearMap` is
bijective, there exists a unique `Ustage1 : Fin M → ℝ` solving `IsFirstBoundaryStageDeriv`. -/
theorem existsUnique_isFirstBoundaryStageDeriv {M : ℕ} (aTilde aImp dt : ℝ)
    (F : (Fin M → ℝ) → (Fin M → ℝ)) {Q : (Fin M → ℝ) → (Fin M → ℝ)}
    (U0 U1 U2 : Fin M → ℝ) {Ustage0 : Fin M → ℝ}
    (hbij : Function.Bijective
      (LinearMap.id - (dt * aImp) • (fderiv ℝ Q Ustage0).toLinearMap :
        (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ))) :
    ∃! Ustage1 : Fin M → ℝ,
      IsFirstBoundaryStageDeriv aTilde aImp dt F Q U0 U1 U2 Ustage0 Ustage1 := by
  have heq : ∀ Ustage1 : Fin M → ℝ,
      IsFirstBoundaryStageDeriv aTilde aImp dt F Q U0 U1 U2 Ustage0 Ustage1 ↔
        (LinearMap.id - (dt * aImp) • (fderiv ℝ Q Ustage0).toLinearMap :
            (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)) Ustage1 =
          U1 - (aTilde * dt) • (fderiv ℝ (fderiv ℝ F) U0 U1 U1 + (fderiv ℝ F U0) U2) := by
    intro Ustage1
    rw [isFirstBoundaryStageDeriv_iff]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe]
    constructor <;> intro h
    · conv_lhs => enter [1]; rw [h]
      abel
    · rw [← h]; abel
  simp_rw [heq]
  exact hbij.existsUnique _

private lemma isBigO_one_of_firstBoundaryStageDeriv {M : ℕ} {aTilde aImp : ℝ} {dt : ℝ → ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {u₀ u₁ u₂ : Fin M → ℝ} {Uexact0 Uexact1 : ℝ → (Fin M → ℝ)}
    (hdt_tend : Tendsto dt posNhdsZero (nhds 0))
    (hQU_tend : Tendsto (fun dx ↦ fderiv ℝ Q (Uexact0 dx)) posNhdsZero (nhds (fderiv ℝ Q u₀)))
    (hExact1 : ∀ᶠ dx in posNhdsZero,
      IsFirstBoundaryStageDeriv aTilde aImp (dt dx) F Q u₀ u₁ u₂ (Uexact0 dx) (Uexact1 dx)) :
    IsBigO posNhdsZero Uexact1 (fun _ : ℝ ↦ (1 : ℝ)) := by
  let I_cle : (Fin M → ℝ) ≃L[ℝ] (Fin M → ℝ) := ContinuousLinearEquiv.refl ℝ (Fin M → ℝ)
  let A_ex : ℝ → (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) :=
    fun dx ↦ ContinuousLinearMap.id ℝ (Fin M → ℝ) - (dt dx * aImp) • fderiv ℝ Q (Uexact0 dx)
  have hA_tend : Tendsto (fun dx ↦ A_ex dx - (I_cle : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ)))
      posNhdsZero (nhds 0) := by
    have hsm : Tendsto (fun dx ↦ -((dt dx * aImp) • fderiv ℝ Q (Uexact0 dx)))
        posNhdsZero (nhds 0) := by simpa using ((hdt_tend.mul_const aImp).smul hQU_tend).neg
    exact hsm.congr fun dx ↦ by ext v; simp [A_ex, I_cle]
  let flux2 : Fin M → ℝ := fderiv ℝ (fderiv ℝ F) u₀ u₁ u₁ + (fderiv ℝ F u₀) u₂
  let rhsEx : ℝ → (Fin M → ℝ) := fun dx ↦ u₁ - (aTilde * dt dx) • flux2
  have heq_ex : ∀ᶠ dx in posNhdsZero, A_ex dx (Uexact1 dx) = rhsEx dx := by
    filter_upwards [hExact1] with dx hdx
    have h := isFirstBoundaryStageDeriv_iff.mp hdx
    change Uexact1 dx - (dt dx * aImp) • (fderiv ℝ Q (Uexact0 dx)) (Uexact1 dx) = rhsEx dx
    conv_lhs => enter [1]; rw [h]
    simp only [rhsEx, flux2]; abel
  have h1 : Tendsto (fun dx ↦ rhsEx dx - u₁) posNhdsZero (nhds 0) := by
    have hsm : Tendsto (fun dx ↦ -((aTilde * dt dx) • flux2)) posNhdsZero (nhds 0) := by
      simpa using ((hdt_tend.const_mul aTilde).smul (tendsto_const_nhds (x := flux2))).neg
    exact hsm.congr fun dx ↦ by simp [rhsEx]
  have h2 : Tendsto (fun dx ↦ (A_ex dx - (I_cle : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ))) u₁)
      posNhdsZero (nhds 0) := by
    refine (IsBigO.of_bound ‖u₁‖ ?_).trans_tendsto hA_tend
    filter_upwards with dx; rw [mul_comm]
    exact (A_ex dx - (I_cle : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ))).le_opNorm u₁
  have hsub0 : Tendsto (fun dx ↦ (rhsEx dx - u₁) -
      (A_ex dx - (I_cle : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ))) u₁) posNhdsZero (nhds 0) := by
    simpa using h1.sub h2
  have hsub_one := isBigO_of_perturbed_cle I_cle hA_tend heq_ex rfl (hsub0.isBigO_one ℝ)
  exact (hsub_one.add ((tendsto_const_nhds (x := u₁)).isBigO_one ℝ)).congr'
    (Eventually.of_forall fun dx ↦ sub_add_cancel (Uexact1 dx) u₁) EventuallyEq.rfl

/-- **Second-order `O(dx ^ 2)` accuracy of `IsFirstBoundaryStageDeriv`**: under `dt = O(dx)`,
`ContDiff ℝ 3 F`, `ContDiff ℝ 2 Q`, `Tendsto Uexact0 (nhdsWithin 0 (Set.Ioi 0)) (nhds (Un xb))`,
`U0 dx - Un xb = O(dx ^ 3)`, `U1 dx - deriv Un xb = O(dx ^ 2)`,
`U2 dx - iteratedDeriv 2 Un xb = O(dx)`, and `Ustage0 dx - Uexact0 dx = O(dx ^ 3)`, the numerical
derivative stage `Ustage1 dx` approximates `Uexact1 dx` to `O(dx ^ 2)`. -/
theorem isBigO_firstBoundaryStageDeriv_sub {M : ℕ} {aTilde aImp : ℝ} {dt : ℝ → ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {Un : ℝ → (Fin M → ℝ)} {xb : ℝ}
    {U0 U1 U2 Uexact0 Ustage0 Uexact1 Ustage1 : ℝ → (Fin M → ℝ)}
    (hCFL : dt =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx)
    (hF : ContDiff ℝ 3 F) (hQ : ContDiff ℝ 2 Q)
    (hUexact0_tend : Tendsto Uexact0 (nhdsWithin 0 (Set.Ioi 0)) (nhds (Un xb)))
    (hU0 : (fun dx ↦ U0 dx - Un xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 3)
    (hU1 : (fun dx ↦ U1 dx - deriv Un xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2)
    (hU2 : (fun dx ↦ U2 dx - iteratedDeriv 2 Un xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx)
    (hStage0 : (fun dx ↦ Ustage0 dx - Uexact0 dx) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 3)
    (hExact1 : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      IsFirstBoundaryStageDeriv aTilde aImp (dt dx) F Q
        (Un xb) (deriv Un xb) (iteratedDeriv 2 Un xb) (Uexact0 dx) (Uexact1 dx))
    (hStage1 : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      IsFirstBoundaryStageDeriv aTilde aImp (dt dx) F Q
        (U0 dx) (U1 dx) (U2 dx) (Ustage0 dx) (Ustage1 dx)) :
    (fun dx ↦ Ustage1 dx - Uexact1 dx) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2 := by
  have hU0_tend := tendsto_zero_of_isBigO_pow (by decide) hU0
  have hU1_tend := tendsto_zero_of_isBigO_pow (by decide) hU1
  have hU2_tend := tendsto_zero_of_isBigO_pow one_ne_zero (by simpa only [pow_one] using hU2)
  have hStage0_tend := tendsto_zero_of_isBigO_pow (by decide) hStage0
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hFUU_cd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hFUU_sub := (isBigO_comp_locallyLipschitz hFUU_cd tendsto_const_nhds hU0_tend hU0).trans
    (isBigO_pow_of_le (m := 2) (n := 3) (by decide))
  have hFUU_1 := isBigO_clm_apply_sub hFUU_sub hU1 hU1_tend
  have hFUU_2 : (fun dx ↦ fderiv ℝ (fderiv ℝ F) (U0 dx) (U1 dx) (U1 dx) -
      fderiv ℝ (fderiv ℝ F) (Un xb) (deriv Un xb) (deriv Un xb)) =O[posNhdsZero] fun dx ↦ dx :=
    (isBigO_clm_apply_sub hFUU_1 hU1 hU1_tend).trans
      (by simpa only [pow_one] using isBigO_pow_of_le (m := 1) (n := 2) (by decide))
  have hFU_sub : (fun dx ↦ fderiv ℝ F (U0 dx) - fderiv ℝ F (Un xb)) =O[posNhdsZero]
      fun dx ↦ dx :=
    (isBigO_comp_locallyLipschitz (hF2.fderiv_right (m := 1) (by norm_num)) tendsto_const_nhds
      hU0_tend hU0).trans
        (by simpa only [pow_one] using isBigO_pow_of_le (m := 1) (n := 3) (by decide))
  have hFU_U2 := isBigO_clm_apply_sub hFU_sub hU2 hU2_tend
  have hflux2_err : (fun dx ↦
      (fderiv ℝ (fderiv ℝ F) (U0 dx) (U1 dx) (U1 dx) + (fderiv ℝ F (U0 dx)) (U2 dx)) -
      (fderiv ℝ (fderiv ℝ F) (Un xb) (deriv Un xb) (deriv Un xb) +
        (fderiv ℝ F (Un xb)) (iteratedDeriv 2 Un xb))) =O[posNhdsZero] fun dx ↦ dx ^ 1 := by
    simpa only [pow_one] using (hFUU_2.add hFU_U2).congr'
      (Eventually.of_forall fun _ ↦ by abel_nf) EventuallyEq.rfl
  have hdt_a : (fun dx ↦ aTilde * dt dx) =O[posNhdsZero] fun dx ↦ dx ^ 1 := by
    simpa only [pow_one] using hCFL.const_mul_left aTilde
  have hscaled_flux2 := isBigO_smul_pow (j := 1) (k := 1) hdt_a hflux2_err
  have hQU_cd : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (m := 1) (by norm_num)
  have hdt_tend : Tendsto dt posNhdsZero (nhds 0) := hCFL.trans_tendsto tendsto_id_posNhdsZero
  have hUstage0_tend : Tendsto Ustage0 posNhdsZero (nhds (Un xb)) := by
    simpa using hStage0_tend.add hUexact0_tend
  have hUexact1_bdd := isBigO_one_of_firstBoundaryStageDeriv hdt_tend
    (hQU_cd.continuous.continuousAt.tendsto.comp hUexact0_tend) hExact1
  have hQU_diff := isBigO_comp_locallyLipschitz hQU_cd hUexact0_tend hStage0_tend hStage0
  have hdt_imp : (fun dx ↦ dt dx * aImp) =O[posNhdsZero] fun dx ↦ dx ^ 1 := by
    simpa only [pow_one, mul_comm] using hCFL.const_mul_left aImp
  have hQU_apply := (isBigO_smul_pow (j := 1) (k := 3) hdt_imp
    (isBigO_clm_apply_of_bdd hQU_diff hUexact1_bdd)).trans
      (isBigO_pow_of_le (m := 2) (n := 4) (by decide))
  let I_cle : (Fin M → ℝ) ≃L[ℝ] (Fin M → ℝ) := ContinuousLinearEquiv.refl ℝ (Fin M → ℝ)
  let A_st : ℝ → (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) :=
    fun dx ↦ ContinuousLinearMap.id ℝ (Fin M → ℝ) - (dt dx * aImp) • fderiv ℝ Q (Ustage0 dx)
  have hA_st_tend : Tendsto (fun dx ↦ A_st dx - (I_cle : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ)))
      posNhdsZero (nhds 0) := by
    have hsm : Tendsto (fun dx ↦ -((dt dx * aImp) • fderiv ℝ Q (Ustage0 dx)))
        posNhdsZero (nhds 0) := by
      simpa using ((hdt_tend.mul_const aImp).smul
        (hQU_cd.continuous.continuousAt.tendsto.comp hUstage0_tend)).neg
    exact hsm.congr fun dx ↦ by ext v; simp [A_st, I_cle]
  let totalDef : ℝ → (Fin M → ℝ) := fun dx ↦ (U1 dx - deriv Un xb) -
    (aTilde * dt dx) • (
      (fderiv ℝ (fderiv ℝ F) (U0 dx) (U1 dx) (U1 dx) + (fderiv ℝ F (U0 dx)) (U2 dx)) -
      (fderiv ℝ (fderiv ℝ F) (Un xb) (deriv Un xb) (deriv Un xb) +
        (fderiv ℝ F (Un xb)) (iteratedDeriv 2 Un xb))) +
    (dt dx * aImp) • ((fderiv ℝ Q (Ustage0 dx) - fderiv ℝ Q (Uexact0 dx)) (Uexact1 dx))
  have heq_diff : ∀ᶠ dx in posNhdsZero, A_st dx (Ustage1 dx - Uexact1 dx) = totalDef dx := by
    filter_upwards [hExact1, hStage1] with dx hex hst
    have hex' := isFirstBoundaryStageDeriv_iff.mp hex
    have hst' := isFirstBoundaryStageDeriv_iff.mp hst
    change (Ustage1 dx - Uexact1 dx) -
        (dt dx * aImp) • (fderiv ℝ Q (Ustage0 dx)) (Ustage1 dx - Uexact1 dx) = totalDef dx
    rw [map_sub, smul_sub]
    conv_lhs => enter [1]; rw [hst', hex']
    simp only [totalDef, FunLike.coe_sub, Pi.sub_apply, smul_sub]; abel
  have htot_bigO : totalDef =O[posNhdsZero] fun dx ↦ dx ^ 2 :=
    (hU1.sub hscaled_flux2).add hQU_apply
  simpa using isBigO_of_perturbed_cle (u := fun dx ↦ Ustage1 dx - Uexact1 dx) (u₀ := 0)
    (b := totalDef) (b₀ := 0) I_cle hA_st_tend heq_diff (map_zero _) (by simpa using htot_bigO)

/-- Combined Step-2 boundary stage theorem under globally Lipschitz `C^2` source `Q`: any exact
stage value `Uexact0` solving `IsFirstBoundaryStageVal` at `Un xb` automatically converges to
`Un xb` as `dx → 0+`, yielding joint `O(dx ^ 3)` accuracy of `Ustage0` and `O(dx ^ 2)` accuracy of
`Ustage1`. -/
theorem isBigO_firstBoundaryStage_val_and_deriv_sub {M : ℕ} {aTilde aImp : ℝ} {dt : ℝ → ℝ}
    {F Q : (Fin M → ℝ) → (Fin M → ℝ)} {K : ℝ≥0} {Un : ℝ → (Fin M → ℝ)} {xb : ℝ}
    {U0 U1 U2 Uexact0 Ustage0 Uexact1 Ustage1 : ℝ → (Fin M → ℝ)}
    (hCFL : dt =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx)
    (hF : ContDiff ℝ 3 F) (hQ : ContDiff ℝ 2 Q) (hQLip : LipschitzWith K Q)
    (hU0 : (fun dx ↦ U0 dx - Un xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 3)
    (hU1 : (fun dx ↦ U1 dx - deriv Un xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2)
    (hU2 : (fun dx ↦ U2 dx - iteratedDeriv 2 Un xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx)
    (hExact0 : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      IsFirstBoundaryStageVal aTilde aImp (dt dx) F Q (Un xb) (deriv Un xb) (Uexact0 dx))
    (hStage0 : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      IsFirstBoundaryStageVal aTilde aImp (dt dx) F Q (U0 dx) (U1 dx) (Ustage0 dx))
    (hExact1 : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      IsFirstBoundaryStageDeriv aTilde aImp (dt dx) F Q
        (Un xb) (deriv Un xb) (iteratedDeriv 2 Un xb) (Uexact0 dx) (Uexact1 dx))
    (hStage1 : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      IsFirstBoundaryStageDeriv aTilde aImp (dt dx) F Q
        (U0 dx) (U1 dx) (U2 dx) (Ustage0 dx) (Ustage1 dx)) :
    ((fun dx ↦ Ustage0 dx - Uexact0 dx) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 3) ∧
      ((fun dx ↦ Ustage1 dx - Uexact1 dx) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2) := by
  have hEx0_eq := hExact0.mono fun dx h ↦ isFirstBoundaryStageVal_iff.mp h
  have hErr0 := isBigO_firstBoundaryStageVal_sub hCFL (hF.of_le (by norm_num)) hQLip hU0 hU1
    hEx0_eq hStage0
  have hdt_tend : Tendsto dt posNhdsZero (nhds 0) := hCFL.trans_tendsto tendsto_id_posNhdsZero
  have hsmall : ∀ᶠ dx in posNhdsZero, |dt dx * aImp| * (K : ℝ) ≤ 1 / 2 := by
    have hlim : Tendsto (fun dx ↦ |dt dx * aImp| * (K : ℝ)) posNhdsZero (nhds 0) := by
      simpa using ((hdt_tend.mul_const aImp).abs.mul_const (K : ℝ))
    exact hlim.eventually (ge_mem_nhds (by positivity))
  have hUex0_O : (fun dx ↦ Uexact0 dx - Un xb) =O[posNhdsZero] dt := by
    let C₀ : ℝ := |aTilde| * ‖(fderiv ℝ F (Un xb)) (deriv Un xb)‖ + |aImp| * ‖Q (Un xb)‖
    refine IsBigO.of_bound (2 * C₀) ?_
    filter_upwards [hEx0_eq, hsmall] with dx hex hsm
    have hsplit : Uexact0 dx - Un xb =
        (-(aTilde * dt dx) • (fderiv ℝ F (Un xb)) (deriv Un xb) + (dt dx * aImp) • Q (Un xb)) +
          (dt dx * aImp) • (Q (Uexact0 dx) - Q (Un xb)) := by
      conv_lhs => rw [hex]
      simp only [neg_smul, smul_sub]; abel
    have hbase : ‖-(aTilde * dt dx) • (fderiv ℝ F (Un xb)) (deriv Un xb) +
        (dt dx * aImp) • Q (Un xb)‖ ≤ C₀ * ‖dt dx‖ := by
      calc
        ‖-(aTilde * dt dx) • (fderiv ℝ F (Un xb)) (deriv Un xb) + (dt dx * aImp) • Q (Un xb)‖
            ≤ ‖(aTilde * dt dx) • (fderiv ℝ F (Un xb)) (deriv Un xb)‖ +
                ‖(dt dx * aImp) • Q (Un xb)‖ := by
              simpa [norm_neg] using norm_add_le
                (-(aTilde * dt dx) • (fderiv ℝ F (Un xb)) (deriv Un xb))
                ((dt dx * aImp) • Q (Un xb))
        _ = C₀ * ‖dt dx‖ := by
          simp only [C₀, norm_smul, Real.norm_eq_abs, abs_mul]; ring
    have hlip : ‖(dt dx * aImp) • (Q (Uexact0 dx) - Q (Un xb))‖ ≤
        (1 / 2 : ℝ) * ‖Uexact0 dx - Un xb‖ := by
      calc
        ‖(dt dx * aImp) • (Q (Uexact0 dx) - Q (Un xb))‖
            = |dt dx * aImp| * ‖Q (Uexact0 dx) - Q (Un xb)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |dt dx * aImp| * ((K : ℝ) * ‖Uexact0 dx - Un xb‖) :=
            mul_le_mul_of_nonneg_left
              (by simpa [dist_eq_norm] using hQLip.dist_le_mul (Uexact0 dx) (Un xb)) (abs_nonneg _)
        _ = (|dt dx * aImp| * (K : ℝ)) * ‖Uexact0 dx - Un xb‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖Uexact0 dx - Un xb‖ := mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
    linarith [(congrArg norm hsplit).trans_le (norm_add_le _ _)]
  have hUex0_tend : Tendsto Uexact0 posNhdsZero (nhds (Un xb)) := by
    simpa [sub_add_cancel] using
      (hUex0_O.trans_tendsto hdt_tend).add (tendsto_const_nhds (x := Un xb))
  exact ⟨hErr0, isBigO_firstBoundaryStageDeriv_sub hCFL hF hQ hUex0_tend hU0 hU1 hU2 hErr0
    hExact1 hStage1⟩

/-- Second-degree boundary Taylor polynomial `U0 + (x - xb) • U1 + ((x - xb) ^ 2 / 2) • U2`
evaluating third-order ghost-point approximations near `xb`. -/
noncomputable def boundaryTaylor2 {M : ℕ} (xb : ℝ) (U0 U1 U2 : Fin M → ℝ) (x : ℝ) : Fin M → ℝ :=
  U0 + (x - xb) • U1 + ((x - xb) ^ 2 / 2) • U2
lemma boundaryTaylor2_def {M : ℕ} (xb : ℝ) (U0 U1 U2 : Fin M → ℝ) :
    boundaryTaylor2 xb U0 U1 U2 = fun x ↦ U0 + (x - xb) • U1 + ((x - xb) ^ 2 / 2) • U2 := by rfl
@[simp, grind =] lemma boundaryTaylor2_apply {M : ℕ} (xb : ℝ) (U0 U1 U2 : Fin M → ℝ) (x : ℝ) :
    boundaryTaylor2 xb U0 U1 U2 x = U0 + (x - xb) • U1 + ((x - xb) ^ 2 / 2) • U2 := by rfl

/-- **Third-order `O(dx ^ 3)` accuracy of the ghost-point Taylor reconstruction**: if `u` is `C^3`,
`xj dx - xb = O(dx)`, `U0 dx - u xb = O(dx ^ 3)`, `U1 dx - deriv u xb = O(dx ^ 2)`, and
`U2 dx - iteratedDeriv 2 u xb = O(dx)`, then `boundaryTaylor2 xb (U0 dx) (U1 dx) (U2 dx) (xj dx)`
approximates `u (xj dx)` to `O(dx ^ 3)` as `dx → 0+`. -/
theorem isBigO_boundaryTaylor2_sub {M : ℕ} {xb : ℝ} {u : ℝ → (Fin M → ℝ)}
    {xj : ℝ → ℝ} {U0 U1 U2 : ℝ → (Fin M → ℝ)} (hu : ContDiff ℝ 3 u)
    (hxj : (fun dx ↦ xj dx - xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx)
    (hU0 : (fun dx ↦ U0 dx - u xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 3)
    (hU1 : (fun dx ↦ U1 dx - deriv u xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 2)
    (hU2 : (fun dx ↦ U2 dx - iteratedDeriv 2 u xb) =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx) :
    (fun dx ↦ boundaryTaylor2 xb (U0 dx) (U1 dx) (U2 dx) (xj dx) - u (xj dx))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun dx ↦ dx ^ 3 := by
  have hxj_tend : Tendsto xj posNhdsZero (nhds xb) := by
    simpa using (hxj.trans_tendsto tendsto_id_posNhdsZero).add (tendsto_const_nhds (x := xb))
  have htaylor_rem : (fun x ↦ u x - boundaryTaylor2 xb (u xb) (deriv u xb)
      (iteratedDeriv 2 u xb) x) =O[nhds xb] fun x ↦ (x - xb) ^ 3 := by
    have hlo := (taylor_isLittleO_univ (x₀ := xb) (n := 3) hu).isBigO
    have hdeg3 : (fun x : ℝ ↦ (((3 : ℕ).factorial : ℝ)⁻¹ * (x - xb) ^ 3) •
        iteratedDeriv 3 u xb) =O[nhds xb] fun x ↦ (x - xb) ^ 3 := by
      refine IsBigO.of_bound (|((3 : ℕ).factorial : ℝ)⁻¹| * ‖iteratedDeriv 3 u xb‖) ?_
      filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_right_comm]
    refine (hlo.add hdeg3).congr' ?_ EventuallyEq.rfl
    filter_upwards with x
    have ht3 : taylorWithinEval u 3 Set.univ xb x =
        boundaryTaylor2 xb (u xb) (deriv u xb) (iteratedDeriv 2 u xb) x +
          (((3 : ℕ).factorial : ℝ)⁻¹ * (x - xb) ^ 3) • iteratedDeriv 3 u xb := by
      ext m
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
        Nat.zero_add, iteratedDeriv_one, boundaryTaylor2_apply, Nat.factorial, Nat.mul_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [ht3]; abel
  have hrem_dx : (fun dx ↦ boundaryTaylor2 xb (u xb) (deriv u xb) (iteratedDeriv 2 u xb) (xj dx) -
      u (xj dx)) =O[posNhdsZero] fun dx ↦ dx ^ 3 :=
    (((htaylor_rem.comp_tendsto hxj_tend).neg_left).trans (hxj.pow 3)).congr'
      (Eventually.of_forall fun _ ↦ by simp) EventuallyEq.rfl
  have hxj1 : (fun dx ↦ xj dx - xb) =O[posNhdsZero] fun dx ↦ dx ^ 1 := by
    simpa only [pow_one] using hxj
  have hU2_1 : (fun dx ↦ U2 dx - iteratedDeriv 2 u xb) =O[posNhdsZero] fun dx ↦ dx ^ 1 := by
    simpa only [pow_one] using hU2
  have herr1 := isBigO_smul_pow (j := 1) (k := 2) hxj1 hU1
  have hsq : (fun dx ↦ (xj dx - xb) ^ 2 / 2) =O[posNhdsZero] fun dx ↦ dx ^ 2 := by
    simpa only [div_eq_inv_mul] using (hxj.pow 2).const_mul_left (2 : ℝ)⁻¹
  have herr2 := isBigO_smul_pow (j := 2) (k := 1) hsq hU2_1
  refine (((hU0.add herr1).add herr2).add hrem_dx).congr' ?_ EventuallyEq.rfl
  filter_upwards with dx
  simp only [boundaryTaylor2_apply, smul_sub]; abel

end BoundaryIMEXStages1D

/-! ### Concrete 2×2 Stiff Hyperbolic Relaxation Benchmark -/

section RelaxationBenchmark1D

/-- Acoustic flux `F(u, v) = (v, u)` for the two-component linear hyperbolic relaxation system. -/
def relaxationFlux1D (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![u 1, u 0]
lemma relaxationFlux1D_def : relaxationFlux1D = fun u : Fin 2 → ℝ ↦ ![u 1, u 0] := by rfl
@[simp, grind =] lemma relaxationFlux1D_apply (u : Fin 2 → ℝ) :
    relaxationFlux1D u = ![u 1, u 0] := by rfl

/-- Stiff relaxation source `Q_ε(u, v) = (0, -(1 / ε) (u + v))` for `M = 2`. -/
noncomputable def relaxationSource1D (ε : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, -(1 / ε) * (u 0 + u 1)]
lemma relaxationSource1D_def (ε : ℝ) :
    relaxationSource1D ε = fun u : Fin 2 → ℝ ↦ ![0, -(1 / ε) * (u 0 + u 1)] := by rfl
@[simp, grind =] lemma relaxationSource1D_apply (ε : ℝ) (u : Fin 2 → ℝ) :
    relaxationSource1D ε u = ![0, -(1 / ε) * (u 0 + u 1)] := by rfl

/-- Smooth equilibrium analytical solution `U(t, x) = (exp(t + x), -exp(t + x))`. -/
noncomputable def relaxationSol1D (t x : ℝ) : Fin 2 → ℝ := ![Real.exp (t + x), -Real.exp (t + x)]
lemma relaxationSol1D_def :
    relaxationSol1D = fun t x : ℝ ↦ ![Real.exp (t + x), -Real.exp (t + x)] := by rfl
@[simp, grind =] lemma relaxationSol1D_apply (t x : ℝ) :
    relaxationSol1D t x = ![Real.exp (t + x), -Real.exp (t + x)] := by rfl

/-- Left-boundary inflow condition `B(u, t) = (u_0 - exp t)` at `x_b = 0` (`p = 1`). -/
noncomputable def relaxationInflowBC1D (u : Fin 2 → ℝ) (t : ℝ) : Fin 1 → ℝ := ![u 0 - Real.exp t]
lemma relaxationInflowBC1D_def :
    relaxationInflowBC1D = fun (u : Fin 2 → ℝ) (t : ℝ) ↦ ![u 0 - Real.exp t] := by rfl
@[simp, grind =] lemma relaxationInflowBC1D_apply (u : Fin 2 → ℝ) (t : ℝ) :
    relaxationInflowBC1D u t = ![u 0 - Real.exp t] := by rfl

/-- Left-eigenvector matrix `L = [[1, 1], [1, -1]]` diagonalizing the relaxation flux Jacobian into
incoming (`λ_0 = 1`) and outgoing (`λ_1 = -1`) characteristic modes at `x_b = 0`. -/
def relaxationLeftEig1D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 1 then -1 else 1
lemma relaxationLeftEig1D_def :
    relaxationLeftEig1D = Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 1 then -1 else 1 := by rfl
@[simp, grind =] lemma relaxationLeftEig1D_apply (i j : Fin 2) :
    relaxationLeftEig1D i j = if i.1 = 1 ∧ j.1 = 1 then -1 else 1 := by rfl

/-- `relaxationSol1D` solves the two-component hyperbolic relaxation balance law on `Set.univ` and
satisfies `relaxationInflowBC1D` at `x_b = 0` for every positive relaxation parameter `0 < ε`. -/
theorem isHyperbolicSourceSolution1D_relaxation {ε : ℝ} (hε : 0 < ε) :
    IsHyperbolicSourceSolution1D relaxationFlux1D (relaxationSource1D ε) relaxationSol1D Set.univ ∧
      ∀ t : ℝ, relaxationInflowBC1D (relaxationSol1D t 0) t = 0 := by
  have hε_ne : ε ≠ 0 := hε.ne'
  refine ⟨fun t x _ ↦ ?_, fun t ↦ ?_⟩
  · have ht0 : HasDerivAt (fun τ ↦ Real.exp (τ + x)) (Real.exp (t + x)) t := by
      have h := (Real.hasDerivAt_exp (t + x)).comp t ((hasDerivAt_id' t).add_const x)
      rw [mul_one] at h; exact h
    have hx0 : HasDerivAt (fun ξ ↦ Real.exp (t + ξ)) (Real.exp (t + x)) x := by
      have h := (Real.hasDerivAt_exp (t + x)).comp x ((hasDerivAt_id' x).const_add t)
      rw [mul_one] at h; exact h
    have hdt : HasDerivAt (fun τ ↦ relaxationSol1D τ x)
        ![Real.exp (t + x), -Real.exp (t + x)] t := by
      rw [hasDerivAt_pi]
      intro m; fin_cases m
      · exact ht0
      · exact ht0.neg
    have hdx : HasDerivAt (fun ξ ↦ relaxationFlux1D (relaxationSol1D t ξ))
        ![-Real.exp (t + x), Real.exp (t + x)] x := by
      rw [hasDerivAt_pi]
      intro m; fin_cases m
      · exact hx0.neg
      · exact hx0
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [hdt.deriv, hdx.deriv]
    ext m; fin_cases m <;> simp [relaxationSource1D_apply, relaxationSol1D_apply]
  · ext m; fin_cases m; simp [relaxationInflowBC1D_apply, relaxationSol1D_apply]

/-- Nonsingularity of `relaxationLeftEig1D` and Kreiss bijectivity of `ilwKreissLinearMap` for the
two-component hyperbolic relaxation system at every `(tn, U0)`. -/
theorem bijective_ilwKreissLinearMap_relaxation (tn : ℝ) (U0 : Fin 2 → ℝ) :
    IsUnit relaxationLeftEig1D.det ∧
      Function.Bijective
        (ilwKreissLinearMap relaxationLeftEig1D relaxationFlux1D relaxationInflowBC1D tn U0) := by
  have hdet : IsUnit relaxationLeftEig1D.det := by
    rw [Matrix.det_fin_two]
    norm_num [relaxationLeftEig1D_apply]
  let fluxCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := relaxationFlux1D
        map_add' := fun u v ↦ by ext m; fin_cases m <;> simp [relaxationFlux1D_apply]
        map_smul' := fun c u ↦ by ext m; fin_cases m <;> simp [relaxationFlux1D_apply] }
  have hF_fderiv : fderiv ℝ relaxationFlux1D U0 = fluxCLM :=
    (show HasFDerivAt relaxationFlux1D fluxCLM U0 from fluxCLM.hasFDerivAt).fderiv
  let bcCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ ![u 0]
        map_add' := fun u v ↦ by ext m; fin_cases m; simp
        map_smul' := fun c u ↦ by ext m; fin_cases m; simp }
  have hB_fderiv : fderiv ℝ (fun u ↦ relaxationInflowBC1D u tn) U0 = bcCLM := by
    have hsub : (fun u ↦ relaxationInflowBC1D u tn) = fun u ↦ bcCLM u - ![Real.exp tn] := by
      ext u m; fin_cases m; simp [relaxationInflowBC1D_apply, bcCLM]
    rw [hsub]
    exact (bcCLM.hasFDerivAt.sub_const ![Real.exp tn]).fderiv
  have hKreiss_eq : ∀ v : Fin 2 → ℝ,
      ilwKreissLinearMap relaxationLeftEig1D relaxationFlux1D relaxationInflowBC1D tn U0 v =
        (fun m ↦ (relaxationLeftEig1D *ᵥ v) m.1, ![v 1]) := fun v ↦ by
    rw [ilwKreissLinearMap_apply, hF_fderiv, hB_fderiv]; rfl
  refine ⟨hdet, Function.bijective_iff_has_inverse.mpr
    ⟨fun pq ↦ ![pq.1 ⟨1, le_rfl⟩ + pq.2 0, pq.2 0], fun u ↦ ?_, fun pq ↦ ?_⟩⟩
  · rw [hKreiss_eq]
    ext m; fin_cases m <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, relaxationLeftEig1D_apply]
  · rw [hKreiss_eq]
    refine Prod.ext ?_ ?_
    · ext ⟨m, hm⟩
      have hm1 : m = 1 := Fin.ext (by omega)
      subst hm1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, relaxationLeftEig1D_apply]
    · ext m; fin_cases m; rfl

end RelaxationBenchmark1D

end Papers.arxiv_1908_01027
