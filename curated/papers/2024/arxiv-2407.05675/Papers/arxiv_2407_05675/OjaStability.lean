module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Tsuzuki, Kentaro Ohki, "Low-rank
   approximated Kalman filter using Oja's principal component flow for discrete-time linear
   systems", arXiv:2407.05675, https://arxiv.org/abs/2407.05675v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05675.OjaSpectralDecomp

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

/-!
# Stability of Principal Oja Equilibria and Instability of Non-Principal Equilibria

This module formalizes Proposition 2 (Section 2.2) of Daiki Tsuzuki and Kentaro Ohki, *Low-rank
approximated Kalman filter using Oja's principal component flow for discrete-time linear systems*
(`arXiv:2407.05675v1`), proved under standard Lean axioms.

## Main declarations

- **Local exponential and asymptotic stability of $\mathcal{U}(A, r)$ (Proposition 2)**:
  `isSetExpStableOn_ojaPrincipalSet` and `isSetAsymptoticallyStable_ojaPrincipalSet`, establishing
  that under a real spectral gap `ojaSpectralGap A (Fintype.card r)` and $\varepsilon > 0$, the
  principal equilibrium set $\mathcal{U}(A, r)$ is locally exponentially (and hence asymptotically)
  stable on the Stiefel manifold $\mathrm{St}(r, n)$.
- **Instability of $\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ (Proposition 2)**:
  `not_isLyapunovStableOn_of_mem_sdiff_principal` and
  `not_isSetLyapunovStable_ojaEquilibriumSet_sdiff_principal`, establishing that every
  non-principal equilibrium in $\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ is pointwise
  Lyapunov unstable and the set $\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ is not set
  Lyapunov stable whenever it is nonempty.

## Source correspondence

Corresponds to `SICE24.tex`:
- Proposition 2 (`prop:Ojaflow_stability`, Section 2.2, lines 154–158):
  `isSetExpStableOn_ojaPrincipalSet`, `isSetAsymptoticallyStable_ojaPrincipalSet`,
  `not_isLyapunovStableOn_of_mem_sdiff_principal`,
  `not_isSetLyapunovStable_ojaEquilibriumSet_sdiff_principal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Polynomial Set Topology
open scoped Matrix.Norms.Frobenius

/-! ### Stability of $\mathcal{U}(A, r)$ and Instability of
$\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ (Proposition 2) -/

section OjaFlowStability

/-- **Local exponential stability of $\mathcal{U}(A, r)$ on $\mathrm{St}(r, n)$ (Proposition 2)**:
whenever $A$ admits a rank-$r$ spectral gap (`ojaSpectralGap A (Fintype.card r)`) and
`0 < ε`, the principal equilibrium set `ojaPrincipalSet A` is locally exponentially stable on
`Matrix.stiefelMatrixSet n r` under the Oja flow `ojaVecField A ε`. -/
theorem isSetExpStableOn_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε) :
    ODE.IsSetExpStableOn (ojaVecField A ε) (Matrix.stiefelMatrixSet n r)
      (ojaPrincipalSet A) := by
  obtain ⟨d⟩ := exists_ojaSpectralDecomp (r := r) hgap
  obtain ⟨η₀, C_inv, hη₀, hη₀_half, hC_inv, hinv_lem⟩ := inv_coord₁_of_small_coord₂
    (Matrix.mem_stiefelMatrixSet_iff.mp d.hUstar.1.1) d.hsum d.X
  let C_X1 : ℝ := ‖d.Ustar‖ * (‖(1 : Matrix r r ℝ)‖ + 1) + ‖d.X‖ * η₀ + 1
  let C_Y : ℝ := C_X1 * (d.K₂ * d.K₁) * C_inv + 1
  have hC_Y_gt : 1 < C_Y :=
    lt_add_of_pos_left _ (by dsimp [C_X1]; have := d.hK₁; have := d.hK₂; positivity)
  let c_rate : ℝ := (d.α₁ + d.α₂) / ε
  refine ⟨min (1 / (4 * (‖d.Up‖ + 1))) (η₀ / (2 * C_Y * (‖d.Up‖ + 1))), by positivity,
    (1 + ‖d.Ustar‖) * C_Y * (‖d.Up‖ + 1), by positivity,
    c_rate, div_pos (add_pos d.hα₁ d.hα₂) hε, ?_⟩
  intro U₀ _ hdist₀ U hU t ht
  have hX2_0_small : ‖d.Upᵀ * U 0‖ < η₀ / (2 * C_Y) := by
    rw [hU.apply_zero]
    exact ((d.norm_compl_le_mul_infDist U₀).trans_lt
      (mul_lt_mul_of_pos_left (hdist₀.trans_le (min_le_right _ _)) (by positivity))).trans_eq
      (by field_simp)
  have hdecay_on : ∀ T : ℝ, (∀ u ∈ Set.Ico 0 T, ‖d.Upᵀ * U u‖ ≤ η₀) →
      ∀ u ∈ Set.Ico 0 T, ‖d.Upᵀ * U u‖ ≤ C_Y * ‖d.Upᵀ * U 0‖ * Real.exp (-c_rate * u) := by
    intro T hbound u hu
    have hunit : ∀ v ∈ Set.Ico 0 T, IsUnit (d.coord₁ (U v)) := fun v hv ↦ by
      simpa only [OjaSpectralDecomp.coord₁_apply] using
        (hinv_lem (U v) (hU.mem_domain hv.1) (hbound v hv)).1
    have hinv : ∀ v ∈ Set.Ico 0 T, ‖(d.coord₁ (U v))⁻¹‖ ≤ C_inv := fun v hv ↦ by
      simpa only [OjaSpectralDecomp.coord₁_apply] using
        (hinv_lem (U v) (hU.mem_domain hv.1) (hbound v hv)).2
    have hq := oja_quot_exp_decay_on_Ico hε d (fun v hv ↦ hU.hasDerivWithinAt hv) hunit hinv u hu
    have hY0 : ‖(d.Upᵀ * U 0) * (d.coord₁ (U 0))⁻¹‖ ≤ C_inv * ‖d.Upᵀ * U 0‖ :=
      (Matrix.frobenius_norm_mul _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right
          (hinv 0 ⟨le_rfl, hu.1.trans_lt hu.2⟩) (norm_nonneg _))
    have hX1_norm : ‖d.coord₁ (U u)‖ ≤ C_X1 := by
      rw [OjaSpectralDecomp.coord₁_apply]
      refine (norm_coord₁_le d.X (hU.mem_domain hu.1)).trans (by
        have := mul_le_mul_of_nonneg_left (hbound u hu) (norm_nonneg d.X)
        dsimp [C_X1]; linarith)
    have hle_CY : C_X1 * (d.K₂ * d.K₁) * C_inv ≤ C_Y := by dsimp [C_Y]; linarith
    have hk1 := d.hK₁; have hk2 := d.hK₂
    rw [show d.Upᵀ * U u = ((d.Upᵀ * U u) * (d.coord₁ (U u))⁻¹) * d.coord₁ (U u) by
      rw [Matrix.mul_assoc, mat_inv_mul (hunit u hu), Matrix.mul_one], mul_right_comm C_Y]
    exact (((Matrix.frobenius_norm_mul _ _).trans
      (by dsimp [c_rate]; gcongr; exact hq.trans (by gcongr))).trans_eq
      (show ((d.K₂ * d.K₁) * Real.exp (-c_rate * u) * (C_inv * ‖d.Upᵀ * U 0‖)) * C_X1 =
        (C_X1 * (d.K₂ * d.K₁) * C_inv) * Real.exp (-c_rate * u) * ‖d.Upᵀ * U 0‖ by
        simp only [mul_assoc, mul_left_comm, mul_comm])).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle_CY (Real.exp_pos _).le) (norm_nonneg _))
  have hglobal_small : ∀ u ≥ 0, ‖d.Upᵀ * U u‖ < η₀ := by
    by_contra hnot; push Not at hnot
    let S_bad : Set ℝ := {u : ℝ | 0 ≤ u ∧ η₀ ≤ ‖d.Upᵀ * U u‖}
    have hS_bdd : BddBelow S_bad := ⟨0, fun _ hu ↦ hu.1⟩
    have hcont_UpU : ContinuousOn (fun u ↦ d.Upᵀ * U u) (Set.Ici 0) :=
      fun s hs ↦ tendsto_matrix_mul tendsto_const_nhds (hU.continuousOn s hs)
    have hS_closed : IsClosed S_bad :=
      (show S_bad = Set.Ici (0 : ℝ) ∩ (fun u : ℝ ↦ ‖d.Upᵀ * U u‖) ⁻¹' Set.Ici η₀ by
        ext u; simp [S_bad]) ▸
        hcont_UpU.norm.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    let T := sInf S_bad
    have hT_mem : T ∈ S_bad := hS_closed.csInf_mem hnot hS_bdd
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun hT0 ↦ by
      have := hT_mem.2; rw [← hT0] at this
      have : η₀ / (2 * C_Y) < η₀ := div_lt_self hη₀ (by linarith)
      linarith [hX2_0_small]
    have hIco_half : ∀ u ∈ Set.Ico 0 T, ‖d.Upᵀ * U u‖ ≤ η₀ / 2 := fun u hu ↦ by
      have hd := hdecay_on T (fun v hv ↦ by
        by_contra hgt; push Not at hgt
        exact not_le_of_gt hv.2 (csInf_le hS_bdd ⟨hv.1, hgt.le⟩)) u hu
      have hexp1 : Real.exp (-c_rate * u) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : 0 < c_rate := div_pos (add_pos d.hα₁ d.hα₂) hε; nlinarith [hu.1])
      exact hd.trans ((by gcongr : C_Y * ‖d.Upᵀ * U 0‖ * Real.exp (-c_rate * u) ≤
        C_Y * (η₀ / (2 * C_Y)) * 1).trans_eq (by field_simp))
    have : NeBot (𝓝[Set.Ico 0 T] T) := right_nhdsWithin_Ico_neBot hT_pos
    have hT_le : ‖d.Upᵀ * U T‖ ≤ η₀ / 2 := le_of_tendsto
      ((hcont_UpU.norm T hT_mem.1).mono (fun _ (h : _ ∈ Set.Ico 0 T) ↦ h.1))
      (eventually_nhdsWithin_of_forall hIco_half)
    linarith [hT_mem.2]
  have hX2_t := hdecay_on (t + 1) (fun u hu ↦ (hglobal_small u hu.1).le) t ⟨ht, lt_add_one t⟩
  rw [hU.apply_zero] at hX2_t
  have h1 := (infDist_ojaPrincipalSet_le_of_compl_small d.hUstar d.hUp d.hsum (hU.mem_domain ht)
    ((hglobal_small t ht).trans_le hη₀_half)).trans
    (mul_le_mul_of_nonneg_left hX2_t (by positivity))
  have h2 := d.norm_compl_le_mul_infDist U₀
  have h3 : (1 + ‖d.Ustar‖) * (C_Y * ‖d.Upᵀ * U₀‖ * Real.exp (-c_rate * t)) ≤
      (1 + ‖d.Ustar‖) * C_Y * (‖d.Up‖ + 1) * Metric.infDist U₀ (ojaPrincipalSet A) *
        Real.exp (-c_rate * t) := by
    have h4 : (1 + ‖d.Ustar‖) * (C_Y * ‖d.Upᵀ * U₀‖ * Real.exp (-c_rate * t)) =
        ((1 + ‖d.Ustar‖) * C_Y * Real.exp (-c_rate * t)) * ‖d.Upᵀ * U₀‖ := by ring
    have h5 : (1 + ‖d.Ustar‖) * C_Y * (‖d.Up‖ + 1) * Metric.infDist U₀ (ojaPrincipalSet A) *
        Real.exp (-c_rate * t) =
        ((1 + ‖d.Ustar‖) * C_Y * Real.exp (-c_rate * t)) *
          ((‖d.Up‖ + 1) * Metric.infDist U₀ (ojaPrincipalSet A)) := by ring
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  exact h1.trans h3

/-- **Local asymptotic stability of $\mathcal{U}(A, r)$ on $\mathrm{St}(r, n)$ (Proposition 2)**:
under `ojaSpectralGap A (Fintype.card r)` and `0 < ε`, `ojaPrincipalSet A` is locally
asymptotically stable on `Matrix.stiefelMatrixSet n r`. -/
theorem isSetAsymptoticallyStable_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε) :
    ODE.IsSetAsympStableOn (ojaVecField A ε) (Matrix.stiefelMatrixSet n r)
      (ojaPrincipalSet A) :=
  (isSetExpStableOn_ojaPrincipalSet hgap hε).isSetAsympStableOn

section SpectralDecomp2

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

private lemma exists_perturbation_isUnit_coord₁ {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) {U₀ : Matrix n r ℝ}
    (hU₀_st : U₀ ∈ Matrix.stiefelMatrixSet n r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U_η ∈ Matrix.stiefelMatrixSet n r, dist U_η U₀ < δ ∧ IsUnit (d.coord₁ U_η) := by
  let C_id : ℝ := ‖(1 : Matrix r r ℝ)‖ + 1
  let η_max : ℝ := min (1 / (6 * C_id ^ 2)) (δ / (4 * (‖d.Ustar‖ + 1)))
  have hη_max : 0 < η_max := by positivity
  let p_char : ℝ[X] := (-d.coord₁ U₀).charpoly
  obtain ⟨η, hη_mem⟩ :=
    ((Set.Ioo_infinite hη_max).sdiff p_char.roots.toFinset.finite_toSet).nonempty
  have hη_pos : 0 < η := hη_mem.1.1; have hη_lt : η < η_max := hη_mem.1.2
  have hη_eval : p_char.eval η ≠ 0 := fun hev ↦ hη_mem.2 (Finset.mem_coe.mpr
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hev)))
  let M_η : Matrix n r ℝ := U₀ + η • d.Ustar
  have hcoord_M_unit : IsUnit (d.coord₁ M_η) := by
    have hM_eq : d.coord₁ M_η = Matrix.scalar r η - (-d.coord₁ U₀) := by
      rw [show d.coord₁ (U₀ + η • d.Ustar) = d.coord₁ U₀ + η • d.coord₁ d.Ustar by
        simp only [OjaSpectralDecomp.coord₁_apply, Matrix.mul_add, Matrix.mul_smul, smul_add]
        abel,
        show d.coord₁ d.Ustar = 1 by
          simp only [OjaSpectralDecomp.coord₁_apply]
          rw [d.Up_mul_Ustar, Matrix.mul_zero, add_zero, stiefel_transpose_mul d.hUstar.1.1]]
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hM_eq, ← Matrix.eval_charpoly]
    exact hη_eval
  have hM_gram : ‖1 - M_ηᵀ * M_η‖ ≤ 1 / 2 := by
    have hU₀tU₀ := stiefel_transpose_mul hU₀_st
    have hUstUstar := stiefel_transpose_mul d.hUstar.1.1
    have hU₀_le := frobenius_norm_le_of_transpose_mul_eq_one hU₀tU₀
    have hUs_le := frobenius_norm_le_of_transpose_mul_eq_one hUstUstar
    have hCid_ge : (1 : ℝ) ≤ C_id := by dsimp [C_id]; linarith [norm_nonneg (1 : Matrix r r ℝ)]
    have hη_le1 : η ≤ 1 / (6 * C_id ^ 2) := hη_lt.le.trans (min_le_left _ _)
    have hη_le2 : η ≤ 1 := hη_le1.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
    have hterm1 : ‖U₀ᵀ * d.Ustar + d.Ustarᵀ * U₀‖ ≤ 2 * C_id ^ 2 :=
      (norm_add_le _ _).trans (by
        have := frobenius_norm_transpose_mul_le U₀ d.Ustar
        have := frobenius_norm_transpose_mul_le d.Ustar U₀
        nlinarith [norm_nonneg U₀, norm_nonneg d.Ustar])
    rw [show 1 - M_ηᵀ * M_η = -(η • (U₀ᵀ * d.Ustar + d.Ustarᵀ * U₀) + η ^ 2 • (1 : Matrix r r ℝ))
      by dsimp [M_η]; simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hU₀tU₀, hUstUstar, sq, smul_add,
        smul_smul, neg_add]; abel, norm_neg]
    have h1 : ‖η • (U₀ᵀ * d.Ustar + d.Ustarᵀ * U₀) + η ^ 2 • (1 : Matrix r r ℝ)‖ ≤
        η * (2 * C_id ^ 2) + η * C_id ^ 2 := by
      have : η ^ 2 ≤ η := by nlinarith
      have : ‖(1 : Matrix r r ℝ)‖ ≤ C_id ^ 2 := by
        dsimp [C_id] at hCid_ge ⊢; nlinarith [norm_nonneg (1 : Matrix r r ℝ)]
      exact ((norm_add_le _ _).trans (by rw [norm_smul, norm_smul,
        Real.norm_of_nonneg hη_pos.le, Real.norm_of_nonneg (sq_nonneg η)])).trans (by gcongr)
    have h2 : η * (3 * C_id ^ 2) ≤ (1 / (6 * C_id ^ 2)) * (3 * C_id ^ 2) :=
      mul_le_mul_of_nonneg_right hη_le1 (by positivity)
    have h3 : (1 / (6 * C_id ^ 2)) * (3 * C_id ^ 2) = 1 / 2 := by
      have hCid_pos : 0 < C_id := by positivity
      field_simp [hCid_pos.ne']
      norm_num
    linarith
  have hM_rank : M_η.rank = Fintype.card r := by
    obtain ⟨hgram_u, _⟩ := isUnit_and_norm_inv_of_norm_one_sub_le_half hM_gram
    refine (Matrix.rank_eq_card_iff_ker_toEuclideanLin_eq_bot M_η).mpr
      ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
    have hmul0 : M_η *ᵥ x.ofLp = 0 := by
      ext i; exact congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) (LinearMap.mem_ker.mp hx)
    have h0 := congrArg (fun v ↦ (M_ηᵀ * M_η)⁻¹ *ᵥ v)
      (by rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero] : (M_ηᵀ * M_η) *ᵥ x.ofLp = 0)
    rw [Matrix.mulVec_mulVec, mat_inv_mul hgram_u, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    ext i; exact congrFun h0 i
  let U_η := Matrix.stiefelPolarFactor M_η
  have hUη_proj : U_η ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet n r) M_η := by
    dsimp [U_η]
    rw [Matrix.stiefelPolarFactor_def,
      Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hM_rank, Set.mem_singleton_iff]
  have hdist_Uη : dist U_η U₀ < δ := by
    have hproj_le : dist U_η M_η ≤ dist M_η U₀ := by
      simpa [dist_comm] using hUη_proj.2.trans_le (Metric.infDist_le_dist_of_mem hU₀_st)
    have hM_U₀ : dist M_η U₀ = η * ‖d.Ustar‖ := by
      rw [dist_eq_norm, show M_η - U₀ = η • d.Ustar by dsimp [M_η]; abel,
        norm_smul, Real.norm_of_nonneg hη_pos.le]
    have hη_lt2 : η < δ / (4 * (‖d.Ustar‖ + 1)) := hη_lt.trans_le (min_le_right _ _)
    have hstep1 : dist U_η U₀ ≤ 2 * (η * ‖d.Ustar‖) :=
      (dist_triangle U_η M_η U₀).trans (by linarith)
    have hstep2 : 2 * (η * ‖d.Ustar‖) < 2 * ((δ / (4 * (‖d.Ustar‖ + 1))) * (‖d.Ustar‖ + 1)) := by
      have : η * ‖d.Ustar‖ < (δ / (4 * (‖d.Ustar‖ + 1))) * (‖d.Ustar‖ + 1) := by
        nlinarith [norm_nonneg d.Ustar]
      linarith
    have hstep3 : 2 * ((δ / (4 * (‖d.Ustar‖ + 1))) * (‖d.Ustar‖ + 1)) = δ / 2 := by
      have hpos : 0 < ‖d.Ustar‖ + 1 := by positivity
      field_simp [hpos.ne']
      norm_num
    linarith [half_lt_self hδ]
  obtain ⟨P, hM_fac⟩ := polarFactor_right_fac
    (Matrix.mem_stiefelMatrixSet_iff.mp hU₀_st).card_le hM_rank
  rw [Matrix.isUnit_iff_isUnit_det, hM_fac, d.coord₁_right_mul, Matrix.det_mul,
    IsUnit.mul_iff] at hcoord_M_unit
  exact ⟨U_η, hUη_proj.1, hdist_Uη, (Matrix.isUnit_iff_isUnit_det _).mpr hcoord_M_unit.1⟩

private lemma global_isUnit_coord₁_of_ojaSol {A : Matrix n n ℝ} {ε : ℝ} (hε : 0 < ε)
    (d : OjaSpectralDecomp (r := r) A) {U₀ : Matrix n r ℝ} {U : ℝ → Matrix n r ℝ}
    (hU : ODE.IsGlobalForwardODESol (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U₀ U)
    (hX1_0_unit : IsUnit (d.coord₁ (U 0))) : ∀ u ≥ 0, IsUnit (d.coord₁ (U u)) := by
  let M_Y : ℝ := (d.K₂ * d.K₁) * ‖(d.Upᵀ * U 0) * (d.coord₁ (U 0))⁻¹‖ + 1
  let K_norm : ℝ := ‖d.Ustar‖ * (‖(1 : Matrix r r ℝ)‖ + ‖d.X‖ * M_Y) + ‖d.Up‖ * M_Y + 1
  have hcont_coord₁ : ContinuousOn (fun u ↦ d.coord₁ (U u)) (Set.Ici 0) := by
    simpa only [Function.comp_def, OjaSpectralDecomp.coord₁CLM_apply] using
      d.coord₁CLM.continuous.comp_continuousOn hU.continuousOn
  by_contra hnot; push Not at hnot
  let S_bad : Set ℝ := {u : ℝ | 0 ≤ u ∧ (d.coord₁ (U u)).det = 0}
  have hS_ne : S_bad.Nonempty := by
    obtain ⟨u, hu0, hu_nu⟩ := hnot
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff] at hu_nu
    exact ⟨u, hu0, hu_nu⟩
  have hS_bdd : BddBelow S_bad := ⟨0, fun _ hu ↦ hu.1⟩
  have hS_closed : IsClosed S_bad :=
    (show S_bad = Set.Ici (0 : ℝ) ∩ (fun u : ℝ ↦ (d.coord₁ (U u)).det) ⁻¹' {0} by
      ext u; simp [S_bad]) ▸
      (continuous_id.matrix_det.comp_continuousOn hcont_coord₁).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_singleton
  let T := sInf S_bad
  have hT_mem : T ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun hT0 ↦
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hX1_0_unit)) (hT0 ▸ hT_mem.2)
  have hIco_unit : ∀ u ∈ Set.Ico 0 T, IsUnit (d.coord₁ (U u)) := fun u hu ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact fun hdet0 ↦ not_le_of_gt hu.2 (csInf_le hS_bdd ⟨hu.1, hdet0⟩)
  have hY_bound_Ico : ∀ u ∈ Set.Ico 0 T, ‖(d.Upᵀ * U u) * (d.coord₁ (U u))⁻¹‖ ≤ M_Y := fun u hu ↦ by
    let u' := (u + T) / 2
    have hu'_lt : u' < T := by dsimp [u']; linarith [hu.2]
    have hu_lt_u' : u < u' := by dsimp [u']; linarith [hu.2]
    have hunit_Icc : ∀ v ∈ Set.Icc 0 u', IsUnit (d.coord₁ (U v)) :=
      fun v hv ↦ hIco_unit v ⟨hv.1, hv.2.trans_lt hu'_lt⟩
    obtain ⟨C_loc, hC_loc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u')).exists_bound_of_continuousOn
      (continuousOn_matrix_inv (hcont_coord₁.mono fun _ (hv : _ ∈ Set.Icc 0 u') ↦ hv.1) hunit_Icc)
    have hq := oja_quot_exp_decay_on_Ico hε d (fun v hv ↦ hU.hasDerivWithinAt hv)
      (fun v hv ↦ hunit_Icc v ⟨hv.1, hv.2.le⟩) (fun v hv ↦ hC_loc v ⟨hv.1, hv.2.le⟩)
      (T := u') u ⟨hu.1, hu_lt_u'⟩
    have hexp1 : Real.exp (-((d.α₁ + d.α₂) / ε) * u) ≤ 1 := Real.exp_le_one_iff.mpr
      (by have : 0 < (d.α₁ + d.α₂) / ε := div_pos (add_pos d.hα₁ d.hα₂) hε; nlinarith [hu.1])
    have hk_pos : 0 ≤ d.K₂ * d.K₁ := mul_nonneg d.hK₂.le d.hK₁.le
    have hmul1 : (d.K₂ * d.K₁) * Real.exp (-((d.α₁ + d.α₂) / ε) * u) ≤ d.K₂ * d.K₁ :=
      mul_le_of_le_one_right hk_pos hexp1
    exact (hq.trans (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg _))).trans
      (by dsimp [M_Y]; linarith)
  have hlow_Ico : ∀ u ∈ Set.Ico 0 T, ∀ v : EuclideanSpace ℝ r,
      ‖v‖ ≤ K_norm * ‖(d.coord₁ (U u)).toEuclideanLin v‖ := fun u hu v ↦ by
    let Y_u := (d.Upᵀ * U u) * (d.coord₁ (U u))⁻¹
    have hUpU_eq : d.Upᵀ * U u = Y_u * d.coord₁ (U u) := by
      dsimp [Y_u]; rw [Matrix.mul_assoc, mat_inv_mul (hIco_unit u hu), Matrix.mul_one]
    have hU_fac : U u = (d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u) * d.coord₁ (U u) := by
      have h0 : (d.Ustar * d.Ustarᵀ + d.Up * d.Upᵀ) * U u =
          (d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u) * d.coord₁ (U u) := by
        simp only [Matrix.add_mul, Matrix.mul_assoc, hUpU_eq,
          show d.Ustarᵀ * U u = (1 - d.X * Y_u) * d.coord₁ (U u) by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc d.X Y_u, ← hUpU_eq]
            simp only [OjaSpectralDecomp.coord₁_apply]; abel]
      rwa [d.hsum, Matrix.one_mul] at h0
    have hcoeff_norm : ‖d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u‖ ≤ K_norm := by
      have h1 : ‖1 - d.X * Y_u‖ ≤ ‖(1 : Matrix r r ℝ)‖ + ‖d.X‖ * ‖Y_u‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact Matrix.frobenius_norm_mul _ _)
      have hY_le : ‖Y_u‖ ≤ M_Y := hY_bound_Ico u hu
      have h2 : ‖d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u‖ ≤
          ‖d.Ustar‖ * ‖1 - d.X * Y_u‖ + ‖d.Up‖ * ‖Y_u‖ :=
        (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
          (Matrix.frobenius_norm_mul _ _))
      have h3 : ‖d.Ustar‖ * ‖1 - d.X * Y_u‖ ≤ ‖d.Ustar‖ * (‖(1 : Matrix r r ℝ)‖ + ‖d.X‖ * M_Y) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hY_le (norm_nonneg _)) _))
          (norm_nonneg _)
      have h4 : ‖d.Up‖ * ‖Y_u‖ ≤ ‖d.Up‖ * M_Y :=
        mul_le_mul_of_nonneg_left hY_le (norm_nonneg _)
      dsimp [K_norm]
      linarith
    have hv_norm : ‖v‖ = ‖(U u).toEuclideanLin v‖ := by
      have h1 : ‖(U u).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
          show ((U u).toEuclideanLin.adjoint ∘ₗ (U u).toEuclideanLin) v = v by
            rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              conjTranspose_eq_transpose_of_trivial]
            ext i; change ((U u)ᵀ *ᵥ (U u *ᵥ v.ofLp)) i = v.ofLp i
            rw [Matrix.mulVec_mulVec, stiefel_transpose_mul (hU.mem_domain hu.1),
              Matrix.one_mulVec], real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg v, norm_nonneg ((U u).toEuclideanLin v)]
    rw [hv_norm, show (U u).toEuclideanLin v =
        (d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u).toEuclideanLin
          ((d.coord₁ (U u)).toEuclideanLin v) by
      ext i; change (U u *ᵥ v.ofLp) i =
        ((d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u) *ᵥ ((d.coord₁ (U u)) *ᵥ v.ofLp)) i
      rw [Matrix.mulVec_mulVec, ← hU_fac]]
    exact (((Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)).mp le_rfl _).trans
      (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm _) (norm_nonneg _))).trans
      (by gcongr)
  have : NeBot (𝓝[Set.Ico 0 T] T) := right_nhdsWithin_Ico_neBot hT_pos
  have hlow_T : ∀ v : EuclideanSpace ℝ r, ‖v‖ ≤ K_norm * ‖(d.coord₁ (U T)).toEuclideanLin v‖ := by
    intro v
    let ev : Matrix r r ℝ →L[ℝ] EuclideanSpace ℝ r :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M : Matrix r r ℝ ↦ M.toEuclideanLin v,
          map_add' := fun M N ↦ by
            ext i
            change ((M + N) *ᵥ v.ofLp) i = (M *ᵥ v.ofLp) i + (N *ᵥ v.ofLp) i
            rw [Matrix.add_mulVec, Pi.add_apply],
          map_smul' := fun c M ↦ by
            ext i
            change ((c • M) *ᵥ v.ofLp) i = c • (M *ᵥ v.ofLp) i
            rw [Matrix.smul_mulVec, Pi.smul_apply] }
    have hcont_ev : ContinuousWithinAt (fun u ↦ K_norm * ‖ev (d.coord₁ (U u))‖)
        (Set.Ico 0 T) T :=
      continuous_const.continuousWithinAt.mul
        ((ev.continuous.continuousAt.comp_continuousWithinAt
          ((hcont_coord₁ T hT_mem.1).mono (fun _ (h : _ ∈ Set.Ico 0 T) ↦ h.1))).norm)
    exact ge_of_tendsto hcont_ev (eventually_nhdsWithin_of_forall fun u hu ↦ hlow_Ico u hu v)
  have hunit_T : IsUnit (d.coord₁ (U T)) := isUnit_of_ker_toEuclideanLin_eq_bot
    ((Submodule.eq_bot_iff _).mpr fun v hv ↦ by
      have h0 := hlow_T v; rw [LinearMap.mem_ker.mp hv, norm_zero, mul_zero] at h0
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg v)))
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit_T)) hT_mem.2

private lemma exists_perturbation_tendsto_principal {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε)
    {U₀ : Matrix n r ℝ} (hU₀_st : U₀ ∈ Matrix.stiefelMatrixSet n r) :
    ∀ δ > (0 : ℝ), ∃ U_η ∈ Matrix.stiefelMatrixSet n r, dist U_η U₀ < δ ∧
      ∀ U : ℝ → Matrix n r ℝ,
        ODE.IsGlobalForwardODESol (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U_η U →
        Tendsto (fun t ↦ Metric.infDist (U t) (ojaPrincipalSet A)) atTop (𝓝 0) := by
  obtain ⟨d⟩ := exists_ojaSpectralDecomp (r := r) hgap
  intro δ hδ
  obtain ⟨U_η, hUη_st, hdist_Uη, hcoord_Uη_unit⟩ := exists_perturbation_isUnit_coord₁ d hU₀_st hδ
  refine ⟨U_η, hUη_st, hdist_Uη, fun U hU ↦ ?_⟩
  have hglobal_unit := global_isUnit_coord₁_of_ojaSol hε d hU (by rwa [hU.apply_zero])
  have hY_tendsto : Tendsto (fun t : ℝ ↦ (d.Upᵀ * U t) * (d.coord₁ (U t))⁻¹) atTop (𝓝 0) := by
    let C₀ : ℝ := (d.K₂ * d.K₁) * ‖(d.Upᵀ * U 0) * (d.coord₁ (U 0))⁻¹‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun t : ℝ ↦ C₀ * Real.exp (-((d.α₁ + d.α₂) / ε) * t))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (div_pos (add_pos d.hα₁ d.hα₂) hε)))).const_mul C₀))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨C_loc, hC_loc⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := t + 1)).exists_bound_of_continuousOn
        (continuousOn_matrix_inv
          ((by simpa only [Function.comp_def, OjaSpectralDecomp.coord₁CLM_apply] using
            d.coord₁CLM.continuous.comp_continuousOn hU.continuousOn :
              ContinuousOn (fun v ↦ d.coord₁ (U v)) (Set.Ici 0)).mono
            fun _ (hv : _ ∈ Set.Icc 0 (t + 1)) ↦ hv.1)
          fun v hv ↦ hglobal_unit v hv.1)
    dsimp [C₀]; rw [mul_right_comm]
    exact oja_quot_exp_decay_on_Ico hε d (fun v hv ↦ hU.hasDerivWithinAt hv)
      (fun v hv ↦ hglobal_unit v hv.1) (fun v hv ↦ hC_loc v ⟨hv.1, hv.2.le⟩)
      (T := t + 1) t ⟨ht, lt_add_one t⟩
  let C_X1 : ℝ := ‖d.Ustar‖ * (‖(1 : Matrix r r ℝ)‖ + 1) +
    ‖d.X‖ * (‖d.Up‖ * (‖(1 : Matrix r r ℝ)‖ + 1)) + 1
  have hX2_tendsto : Tendsto (fun t : ℝ ↦ d.Upᵀ * U t) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun t : ℝ ↦ ‖(d.Upᵀ * U t) * (d.coord₁ (U t))⁻¹‖ * C_X1)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hY_tendsto).mul_const C_X1))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hU_norm := frobenius_norm_le_of_transpose_mul_eq_one
      (stiefel_transpose_mul (hU.mem_domain ht))
    have hX1_norm : ‖d.coord₁ (U t)‖ ≤ C_X1 := by
      rw [OjaSpectralDecomp.coord₁_apply]
      refine (norm_coord₁_le d.X (hU.mem_domain ht)).trans (by
        have hUp_le := (frobenius_norm_transpose_mul_le d.Up (U t)).trans
          (mul_le_mul_of_nonneg_left hU_norm (norm_nonneg d.Up))
        have := mul_le_mul_of_nonneg_left hUp_le (norm_nonneg d.X)
        dsimp [C_X1]; linarith)
    have hfac :
        ‖d.Upᵀ * U t‖ = ‖((d.Upᵀ * U t) * (d.coord₁ (U t))⁻¹) * d.coord₁ (U t)‖ := by
      congr 1
      rw [Matrix.mul_assoc, mat_inv_mul (hglobal_unit t ht), Matrix.mul_one]
    rw [hfac]
    exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left hX1_norm (norm_nonneg _))
  refine squeeze_zero' (g := fun t : ℝ ↦ (1 + ‖d.Ustar‖) * ‖d.Upᵀ * U t‖)
    (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hX2_tendsto).const_mul (1 + ‖d.Ustar‖))
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (tendsto_zero_iff_norm_tendsto_zero.mp hX2_tendsto).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht hhalf
  exact infDist_ojaPrincipalSet_le_of_compl_small d.hUstar d.hUp d.hsum (hU.mem_domain ht) hhalf

end SpectralDecomp2

/-- **Pointwise Lyapunov instability of non-principal Oja equilibria (Proposition 2)**:
every equilibrium `U₀ ∈ ojaEquilibriumSet A \ ojaPrincipalSet A` is Lyapunov unstable on
`Matrix.stiefelMatrixSet n r` under `ojaVecField A ε`. -/
theorem not_isLyapunovStableOn_of_mem_sdiff_principal {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε)
    {U₀ : Matrix n r ℝ} (hU₀ : U₀ ∈ ojaEquilibriumSet A \ ojaPrincipalSet A) :
    ¬ ODE.IsLyapunovStableOn (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U₀ := by
  intro hstab
  have hne_prin := ojaPrincipalSet_nonempty_of_spectralGap (r := r) hgap
  set c₀ := Metric.infDist U₀ (ojaPrincipalSet A)
  have hc₀_pos : 0 < c₀ := lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
    hU₀.2 (((isCompact_ojaPrincipalSet A).isClosed.mem_iff_infDist_zero hne_prin).mpr h0.symm)
  obtain ⟨δ, hδ, hbound⟩ := hstab (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨U_η, hUη_st, hdist_Uη, htend⟩ :=
    exists_perturbation_tendsto_principal hgap hε hU₀.1.1 δ hδ
  obtain ⟨U, hU_sol, hU_st, _, _⟩ := existsUnique_globalForward_ojaSol A ε hUη_st
  have hU_dom : ODE.IsGlobalForwardODESol (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U_η U :=
    ODE.isGlobalForwardODESol_iff.mpr
      ⟨((isOjaSol_iff _ _ _ _).mp hU_sol).1, hU_st, ((isOjaSol_iff _ _ _ _).mp hU_sol).2⟩
  obtain ⟨t, ht0, ht_small⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((htend U hU_dom).eventually (gt_mem_nhds (half_pos hc₀_pos)))).exists
  have hdist_lt : dist (U t) U₀ < c₀ / 2 := hbound U_η hUη_st hdist_Uη U hU_dom t ht0
  have htri : c₀ - dist (U t) U₀ ≤ Metric.infDist (U t) (ojaPrincipalSet A) := by
    have : Nonempty (ojaPrincipalSet (r := r) A) := hne_prin.to_subtype
    rw [Metric.infDist_eq_iInf]; refine le_ciInf fun V ↦ ?_
    have h1 : Metric.infDist U₀ (ojaPrincipalSet A) ≤ dist U₀ V := Metric.infDist_le_dist_of_mem V.2
    have h2 : dist U₀ V ≤ dist (U t) U₀ + dist (U t) V := dist_comm (U t) U₀ ▸ dist_triangle _ _ _
    linarith
  linarith

private lemma norm_compl_gt_of_mem_sdiff_principal {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) {η₀ : ℝ}
    (hinv_lem : ∀ M ∈ Matrix.stiefelMatrixSet n r, ‖d.Upᵀ * M‖ ≤ η₀ → IsUnit (d.coord₁ M))
    {V : Matrix n r ℝ} (hV : V ∈ ojaEquilibriumSet A \ ojaPrincipalSet A) :
    η₀ < ‖d.Upᵀ * V‖ := by
  by_contra hle; push Not at hle
  have hunit_V : IsUnit (d.coord₁ V) := hinv_lem V hV.1.1 hle
  let C_V := Vᵀ * A * V
  have hAV : A * V = V * C_V := mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hV.1
  let Y_V := (d.Upᵀ * V) * (d.coord₁ V)⁻¹
  have hY_alg : (d.Upᵀ * A * d.Up) * Y_V = Y_V * (d.Ustarᵀ * A * d.Ustar) := by
    dsimp [Y_V]; rw [← Matrix.mul_assoc,
      show (d.Upᵀ * A * d.Up) * (d.Upᵀ * V) = (d.Upᵀ * V) * C_V by
        rw [← d.coord₂_mul_A, hAV, Matrix.mul_assoc],
      show (d.Upᵀ * V) * C_V * (d.coord₁ V)⁻¹ =
        (d.Upᵀ * V) * ((d.coord₁ V)⁻¹ * (d.coord₁ V * C_V)) * (d.coord₁ V)⁻¹ by
        rw [← Matrix.mul_assoc (d.coord₁ V)⁻¹, mat_inv_mul hunit_V, Matrix.one_mul],
      ← show (d.Ustarᵀ * A * d.Ustar) * d.coord₁ V = d.coord₁ V * C_V by
        rw [← d.coord₁_mul_A, hAV, d.coord₁_right_mul]]
    simp only [Matrix.mul_assoc]; rw [mat_mul_inv hunit_V, Matrix.mul_one]
  have hUpV_zero : d.Upᵀ * V = 0 := by
    have hsylv : (d.Upᵀ * A * d.Up - d.θ' • 1) * Y_V +
        Y_V * -(d.Ustarᵀ * A * d.Ustar - d.θ' • 1) = 0 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      have hsub : d.Upᵀ * A * d.Up * Y_V - Y_V * (d.Ustarᵀ * A * d.Ustar) = 0 :=
        sub_eq_zero.mpr hY_alg
      calc d.Upᵀ * A * d.Up * Y_V - d.θ' • Y_V + -(Y_V * (d.Ustarᵀ * A * d.Ustar) - d.θ' • Y_V)
          = d.Upᵀ * A * d.Up * Y_V - Y_V * (d.Ustarᵀ * A * d.Ustar) := by abel
        _ = 0 := hsub
    have h1 := congrArg (· * d.coord₁ V) (sylvester_eq_zero_of_hurwitz d.hH₂ d.hH₁ hsylv)
    change ((d.Upᵀ * V) * (d.coord₁ V)⁻¹) * d.coord₁ V = 0 * d.coord₁ V at h1
    rwa [Matrix.mul_assoc, mat_inv_mul hunit_V, Matrix.mul_one, Matrix.zero_mul] at h1
  have hV_eq : V = d.Ustar * (d.Ustarᵀ * V) := by
    have h0 : (d.Ustar * d.Ustarᵀ + d.Up * d.Upᵀ) * V = d.Ustar * (d.Ustarᵀ * V) := by
      simp only [Matrix.add_mul, Matrix.mul_assoc, hUpV_zero, Matrix.mul_zero, add_zero]
    rwa [d.hsum, Matrix.one_mul] at h0
  have horth : (d.Ustarᵀ * V)ᵀ * (d.Ustarᵀ * V) = 1 := by
    calc (d.Ustarᵀ * V)ᵀ * (d.Ustarᵀ * V)
        = Vᵀ * (d.Ustar * d.Ustarᵀ + d.Up * d.Upᵀ) * V := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.mul_assoc, hUpV_zero, Matrix.mul_zero, add_zero]
      _ = Vᵀ * V := by rw [d.hsum, Matrix.mul_one]
      _ = 1 := stiefel_transpose_mul hV.1.1
  exact hV.2 (hV_eq ▸ mul_mem_ojaPrincipalSet d.hUstar
    ((Matrix.mem_orthogonalGroup_iff' r ℝ).mpr horth))

/-- **Set Lyapunov instability of $\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ (Proposition 2)**:
whenever `ojaSpectralGap A (Fintype.card r)`, `0 < ε`, and
`(ojaEquilibriumSet A \ ojaPrincipalSet A).Nonempty`, the non-principal equilibrium set
`ojaEquilibriumSet A \ ojaPrincipalSet A` is not set-Lyapunov-stable on
`Matrix.stiefelMatrixSet n r`. -/
theorem not_isSetLyapunovStable_ojaEquilibriumSet_sdiff_principal {n r : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε)
    (hne : (ojaEquilibriumSet (r := r) A \ ojaPrincipalSet A).Nonempty) :
    ¬ ODE.IsSetLyapunovStableOn (ojaVecField A ε) (Matrix.stiefelMatrixSet n r)
      (ojaEquilibriumSet (r := r) A \ ojaPrincipalSet A) := by
  intro hstab
  obtain ⟨d⟩ := exists_ojaSpectralDecomp (r := r) hgap
  obtain ⟨η₀, _, hη₀, _, _, hinv_lem⟩ := inv_coord₁_of_small_coord₂ (r := r)
    (s := Fin (Fintype.card n - Fintype.card r))
    (Matrix.mem_stiefelMatrixSet_iff.mp d.hUstar.1.1) d.hsum d.X
  let ε_set : ℝ := η₀ / (2 * (‖d.Up‖ + 1))
  obtain ⟨δ, hδ, hbound⟩ := hstab ε_set (by positivity)
  obtain ⟨U₀, hU₀⟩ := hne
  obtain ⟨U_η, hUη_st, hdist_Uη, htend⟩ :=
    exists_perturbation_tendsto_principal hgap hε hU₀.1.1 δ hδ
  have hinf_Uη : Metric.infDist U_η (ojaEquilibriumSet A \ ojaPrincipalSet A) < δ :=
    (Metric.infDist_le_dist_of_mem hU₀).trans_lt hdist_Uη
  obtain ⟨U, hU_sol, hU_st, _, _⟩ := existsUnique_globalForward_ojaSol A ε hUη_st
  have hU_dom : ODE.IsGlobalForwardODESol (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U_η U :=
    ODE.isGlobalForwardODESol_iff.mpr
      ⟨((isOjaSol_iff _ _ _ _).mp hU_sol).1, hU_st, ((isOjaSol_iff _ _ _ _).mp hU_sol).2⟩
  obtain ⟨t, ht0, ht_small⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((htend U hU_dom).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε_set)))).exists
  have hinf_lt : Metric.infDist (U t) (ojaEquilibriumSet A \ ojaPrincipalSet A) < ε_set :=
    hbound U_η hUη_st hinf_Uη U hU_dom t ht0
  have hUt_Compl : ‖d.Upᵀ * U t‖ < η₀ / 2 :=
    (d.norm_compl_le_mul_infDist (U t)).trans_lt
      ((mul_lt_mul_of_pos_left ht_small (by positivity)).trans_eq (by dsimp [ε_set]; field_simp))
  have hinf_ge : ε_set ≤ Metric.infDist (U t) (ojaEquilibriumSet A \ ojaPrincipalSet A) := by
    have : Nonempty {V : Matrix n r ℝ // V ∈ ojaEquilibriumSet (r := r) A \ ojaPrincipalSet A} :=
      ⟨⟨U₀, hU₀⟩⟩
    rw [Metric.infDist_eq_iInf]; refine le_ciInf fun ⟨V, hV⟩ ↦ ?_
    have hV_gt := norm_compl_gt_of_mem_sdiff_principal d
      (fun M hM hm ↦ by simpa only [OjaSpectralDecomp.coord₁_apply] using (hinv_lem M hM hm).1) hV
    have htri : ‖d.Upᵀ * V‖ ≤ ‖d.Upᵀ * (V - U t)‖ + ‖d.Upᵀ * U t‖ := by
      simpa only [Matrix.mul_sub, sub_add_cancel] using
        norm_add_le (d.Upᵀ * (V - U t)) (d.Upᵀ * U t)
    have h1 : ‖d.Upᵀ * (V - U t)‖ ≤ (‖d.Up‖ + 1) * dist (U t) V :=
      (frobenius_norm_transpose_mul_le _ _).trans
        (by rw [dist_comm, dist_eq_norm]; gcongr; linarith)
    dsimp [ε_set]; rw [div_le_iff₀ (by positivity)]; linarith
  linarith

end OjaFlowStability

end Papers.arxiv_2407_05675
