module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Raphaëlle Tihon,
   "Simplified Kalman filter for online rating: one-fits-all approach", arXiv:2104.14012 (v1),
   https://arxiv.org/abs/2104.14012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14012.KLProjection
public import Papers.arxiv_2104_14012.FilterRecurrences

/-!
# Simplified Kalman Filters, Variance Positivity, and Scale Non-Identifiability

Formalizes the simplified Kalman filter and Stochastic Gradient hierarchy, posterior variance
positivity invariants, and scale non-identifiability from Szczecinski and Tihon
(`arXiv:2104.14012v1`) under standard Lean axioms:

1. **Exact Covariance-Model Reductions (`KF → vSKF → sSKF → fSKF → SG`)**: diagonal prior +
   `klProjDiagVar` recovers `vSKF`, inactive players (`m ∉ I_t ∪ J_t`) undergo pure damping and
   drift, isotropic prior on equal-sized teams `|I_t| = |J_t| = F` + `klProjScalarVar` recovers
   `sSKF`, constant variance `v̄` yields `fSKF`, zero curvature `h = 0` yields `SG`, and
   `v̄ = K s²` yields `sgStepGain`.
2. **Strict Variance Positivity**: one-step and recursive trajectory positivity for `vSKF` and
   `sSKF` variances whenever `s ≠ 0`, `0 ≤ h`, and `0 < v₀`.
3. **Scale Non-Identifiability**: scaling `(v₀, ε, μ₀) ↦ (s² v₀, s² ε, s • μ₀)` (or `v̄ ↦ s² v̄`)
   for `s ≠ 0` scales means by `s` and covariances/variances by `s²` across `KF` (`kfStep` and
   `kfStepReeval`), `vSKF`, `sSKF`, `fSKF`, and `SG`.

## Main declarations

* `Papers.arxiv_2104_14012.kfPredCov_diagonal`, `Papers.arxiv_2104_14012.kfPredVar_diagonal`,
  `Papers.arxiv_2104_14012.kfPredVar_diagonal_scheduleVec`,
  `Papers.arxiv_2104_14012.kfStep_diagonal_eq_vskfStep`,
  `Papers.arxiv_2104_14012.klProjDiagVar_kfStep_diagonal_eq_vskfStep`.
* `Papers.arxiv_2104_14012.vskfStep_mean_of_notMem`,
  `Papers.arxiv_2104_14012.vskfStep_mean_of_notMem_one`,
  `Papers.arxiv_2104_14012.vskfStep_var_of_notMem`,
  `Papers.arxiv_2104_14012.vskfActiveVarSum_const`,
  `Papers.arxiv_2104_14012.vskfStep_const_eq_sskfStep`,
  `Papers.arxiv_2104_14012.klProjScalarVar_kfStep_smul_one_eq_sskfStep`,
  `Papers.arxiv_2104_14012.sskfSwitchVar_eq_avg`.
* `Papers.arxiv_2104_14012.sskfStep_mean_eq_fskfStep`,
  `Papers.arxiv_2104_14012.fskfStep_zero_curv_eq`,
  `Papers.arxiv_2104_14012.fskfStep_zero_curv_eq_sgStep`,
  `Papers.arxiv_2104_14012.sgStep_gain_eq`.
* `Papers.arxiv_2104_14012.vskfVarUpdate_pos`, `Papers.arxiv_2104_14012.vskfVar_pos`,
  `Papers.arxiv_2104_14012.sskfVarUpdate_pos`, `Papers.arxiv_2104_14012.sskfVar_pos`.
* `Papers.arxiv_2104_14012.kfStep_scale`, `Papers.arxiv_2104_14012.kfStepReeval_scale`,
  `Papers.arxiv_2104_14012.kfSeqFrom_scale`, `Papers.arxiv_2104_14012.prop_skf_scale_kfMean`,
  `Papers.arxiv_2104_14012.prop_skf_scale_kfCov`, `Papers.arxiv_2104_14012.vskfSeqFrom_scale`,
  `Papers.arxiv_2104_14012.prop_skf_scale_vskf`, `Papers.arxiv_2104_14012.sskfSeqFrom_scale`,
  `Papers.arxiv_2104_14012.prop_skf_scale_sskf`, `Papers.arxiv_2104_14012.fskfSeqFrom_scale`,
  `Papers.arxiv_2104_14012.prop_skf_scale_fskf`, `Papers.arxiv_2104_14012.sgSeqFrom_scale`,
  `Papers.arxiv_2104_14012.prop_skf_scale_sg`,
  `Papers.arxiv_2104_14012.simplifiedFilters_example_fin10`.

## Source correspondence

* ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``,
  ``, `` in
  `main.arxiv.tex` (`arXiv:2104.14012v1`).

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2104_14012

open MeasureTheory ProbabilityTheory Matrix Real BigOperators
open scoped InnerProductSpace

/-! ### 1. Exact Covariance-Model Hierarchy Reductions (`KF → vSKF → sSKF → fSKF → SG`) -/

section HierarchyReductions
variable {ι Y : Type*}

private lemma smul_one_eq_diagonal_const [DecidableEq ι] (v : ℝ) :
    v • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ v) := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
/-- Diagonal prior covariance `Matrix.diagonal v` maps under `kfPredCov` to
`Matrix.diagonal (vskfPredVarVec β_t ε_t v)`. -/
theorem kfPredCov_diagonal [DecidableEq ι] (β_t ε_t : ℝ) (v : ι → ℝ) :
    kfPredCov β_t ε_t (Matrix.diagonal v) = Matrix.diagonal (vskfPredVarVec β_t ε_t v) := by
  rw [kfPredCov_def, vskfPredVarVec_def]
  ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
/-- On `Matrix.diagonal vbar`, `kfPredVar` evaluates to `∑ m, vbar m * x_m²`. -/
theorem kfPredVar_diagonal [Fintype ι] [DecidableEq ι] (vbar : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    kfPredVar (Matrix.diagonal vbar) x = ∑ m : ι, vbar m * x.ofLp m ^ 2 := by
  rw [kfPredVar_def]; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun m _ ↦ by ring
/-- For disjoint rosters `I` and `J`, `kfPredVar (Matrix.diagonal vbar) (scheduleVec I J)` equals
`vskfActiveVarSum I J vbar`. -/
theorem kfPredVar_diagonal_scheduleVec [Fintype ι] [DecidableEq ι] {I J : Finset ι}
    (hIJ : Disjoint I J) (vbar : ι → ℝ) :
    kfPredVar (Matrix.diagonal vbar) (scheduleVec I J) = vskfActiveVarSum I J vbar := by
  rw [kfPredVar_diagonal, vskfActiveVarSum_def]
  have hterm : ∀ m ∈ (Finset.univ : Finset ι), vbar m * (scheduleVec I J).ofLp m ^ 2 =
      if m ∈ I ∪ J then vbar m else 0 := fun m _ ↦ by
    rw [sq_scheduleVec_apply_of_disjoint hIJ m, abs_scheduleVec_apply_of_disjoint hIJ m]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.univ_inter]
/-- Starting from `Matrix.diagonal v` on disjoint rosters `I` and `J`, `kfStep` produces the exact
`vSKF` mean vector and a posterior covariance whose diagonal equals the `vSKF` variance vector. -/
theorem kfStep_diagonal_eq_vskfStep [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) {I J : Finset ι} (hIJ : Disjoint I J) (y : Y)
    (μ : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    let kf := kfStep g h s β_t ε_t (scheduleVec I J) y (μ, Matrix.diagonal v)
    let vskf := vskfStep g h s β_t ε_t I J y (μ, v)
    kf.1 = vskf.1 ∧ Matrix.diag kf.2 = vskf.2 := by
  dsimp only; rw [kfStep_def, vskfStep_def]; dsimp only; rw [kfPredCov_diagonal]
  set vbar := vskfPredVarVec β_t ε_t v; set x := scheduleVec I J
  have hω : kfPredVar (Matrix.diagonal vbar) x = vskfActiveVarSum I J vbar :=
    kfPredVar_diagonal_scheduleVec hIJ vbar
  refine ⟨PiLp.ext fun m ↦ ?_, funext fun m ↦ ?_⟩
  · rw [kfMeanUpdate_apply, vskfMeanUpdate_apply, hω, Matrix.mulVec_diagonal]; ring
  · rw [Matrix.diag_apply, kfCovUpdate_def, vskfVarUpdate_apply, hω]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
      Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply]
    have hsq : x.ofLp m * x.ofLp m = |x.ofLp m| := by
      rw [← sq, sq_scheduleVec_apply_of_disjoint hIJ m]
    rw [hsq]; ring
/-- When the posterior covariance of `kfStep` from a diagonal prior is positive-definite, its
diagonal KL Gaussian projection `klProjDiagVar` equals the `vSKF` variance update. -/
theorem klProjDiagVar_kfStep_diagonal_eq_vskfStep [Fintype ι] [DecidableEq ι]
    (g h : ℝ → Y → ℝ) (s β_t ε_t : ℝ) {I J : Finset ι} (hIJ : Disjoint I J) (y : Y)
    (μ : EuclideanSpace ℝ ι) (v : ι → ℝ)
    (hV : (kfStep g h s β_t ε_t (scheduleVec I J) y (μ, Matrix.diagonal v)).2.PosDef) :
    let kf := kfStep g h s β_t ε_t (scheduleVec I J) y (μ, Matrix.diagonal v)
    klProjDiagVar (multivariateGaussian kf.1 kf.2) = (vskfStep g h s β_t ε_t I J y (μ, v)).2 := by
  dsimp only
  rw [klProjDiagVar_def, TauCeti.Probability.covMatrix_multivariateGaussian _ hV.posSemidef]
  exact (kfStep_diagonal_eq_vskfStep g h s β_t ε_t hIJ y μ v).2

/-- For an inactive player `m ∉ I ∪ J`, `vSKF` updates the mean skill by `β_t * μ.ofLp m`. -/
theorem vskfStep_mean_of_notMem [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) {I J : Finset ι} (y : Y) (μ : EuclideanSpace ℝ ι) (v : ι → ℝ)
    {m : ι} (hm : m ∉ I ∪ J) :
    ((vskfStep g h s β_t ε_t I J y (μ, v)).1).ofLp m = β_t * μ.ofLp m := by
  rw [vskfStep_def]; dsimp only
  rw [vskfMeanUpdate_apply, scheduleVec_apply_of_notMem hm]; ring
/-- When `β_t = 1`, an inactive player `m ∉ I ∪ J` retains an unchanged mean skill in `vSKF`. -/
theorem vskfStep_mean_of_notMem_one [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s ε_t : ℝ) {I J : Finset ι} (y : Y) (μ : EuclideanSpace ℝ ι) (v : ι → ℝ)
    {m : ι} (hm : m ∉ I ∪ J) :
    ((vskfStep g h s 1 ε_t I J y (μ, v)).1).ofLp m = μ.ofLp m := by
  rw [vskfStep_mean_of_notMem g h s 1 ε_t y μ v hm, one_mul]
/-- For an inactive player `m ∉ I ∪ J`, `vSKF` updates variance by pure drift `β_t² v_m + ε_t`. -/
theorem vskfStep_var_of_notMem [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) {I J : Finset ι} (y : Y) (μ : EuclideanSpace ℝ ι) (v : ι → ℝ)
    {m : ι} (hm : m ∉ I ∪ J) :
    (vskfStep g h s β_t ε_t I J y (μ, v)).2 m = β_t ^ 2 * v m + ε_t := by
  rw [vskfStep_def]; dsimp only
  rw [vskfVarUpdate_apply, vskfPredVarVec_apply, scheduleVec_apply_of_notMem hm, abs_zero]; ring

/-- On disjoint rosters `I, J` of size `F`, `vskfActiveVarSum` on `fun _ ↦ vbar` is `2 F vbar`. -/
theorem vskfActiveVarSum_const [DecidableEq ι] {I J : Finset ι} {F : ℕ}
    (hIJ : Disjoint I J) (hI : I.card = F) (hJ : J.card = F) (vbar : ℝ) :
    vskfActiveVarSum I J (fun _ ↦ vbar) = 2 * (F : ℝ) * vbar := by
  rw [vskfActiveVarSum_def, Finset.sum_const, Finset.card_union_of_disjoint hIJ, hI, hJ,
    nsmul_eq_mul]; push_cast; ring
/-- Starting from uniform variance `fun _ ↦ v_prev` on nonempty `ι` with disjoint teams of size
`F`, `vSKF` matches the `sSKF` mean vector and its player-averaged posterior variance equals the
`sSKF` scalar variance update. -/
theorem vskfStep_const_eq_sskfStep [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (g h : ℝ → Y → ℝ) (s β_t ε_t : ℝ) {I J : Finset ι} {F : ℕ}
    (hIJ : Disjoint I J) (hI : I.card = F) (hJ : J.card = F) (y : Y)
    (μ : EuclideanSpace ℝ ι) (v_prev : ℝ) :
    let vskf := vskfStep g h s β_t ε_t I J y (μ, fun _ ↦ v_prev)
    let sskf := sskfStep g h s β_t ε_t F (scheduleVec I J) y (μ, v_prev)
    vskf.1 = sskf.1 ∧ (Fintype.card ι : ℝ)⁻¹ * (∑ m : ι, vskf.2 m) = sskf.2 := by
  dsimp only; rw [vskfStep_def, sskfStep_def]; dsimp only
  rw [vskfPredVarVec_def, vskfActiveVarSum_const hIJ hI hJ]
  set vbar := β_t ^ 2 * v_prev + ε_t; set x := scheduleVec I J
  set z_pred := β_t * skillDiff x μ / s
  refine ⟨PiLp.ext fun m ↦ ?_, ?_⟩
  · rw [vskfMeanUpdate_apply, sskfMeanUpdate_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have hsum_abs : ∑ m : ι, |x.ofLp m| = 2 * (F : ℝ) := by
      simp only [x, abs_scheduleVec_apply_of_disjoint hIJ, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.card_union_of_disjoint hIJ, hI, hJ, nsmul_eq_mul]
      push_cast; ring
    have hexp : ∀ m ∈ (Finset.univ : Finset ι),
        vskfVarUpdate s (h z_pred y) (2 * (F : ℝ) * vbar) (fun _ ↦ vbar) x m =
          vbar - (vbar ^ 2 * (h z_pred y / (s ^ 2 + h z_pred y * (2 * (F : ℝ) * vbar)))) *
            |x.ofLp m| := fun m _ ↦ by rw [vskfVarUpdate_apply]; ring
    have hM_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_abs, sskfVarUpdate_def]
    field_simp [hM_ne]
/-- When the posterior covariance of `kfStep` from an isotropic prior `v_prev • 1` is
positive-definite, `klProjScalarVar` recovers the `sSKF` posterior scalar variance. -/
theorem klProjScalarVar_kfStep_smul_one_eq_sskfStep [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (g h : ℝ → Y → ℝ) (s β_t ε_t : ℝ) {I J : Finset ι} {F : ℕ}
    (hIJ : Disjoint I J) (hI : I.card = F) (hJ : J.card = F) (y : Y)
    (μ : EuclideanSpace ℝ ι) (v_prev : ℝ)
    (hV : (kfStep g h s β_t ε_t (scheduleVec I J) y (μ, v_prev • (1 : Matrix ι ι ℝ))).2.PosDef) :
    let kf := kfStep g h s β_t ε_t (scheduleVec I J) y (μ, v_prev • (1 : Matrix ι ι ℝ))
    klProjScalarVar (multivariateGaussian kf.1 kf.2) =
      (sskfStep g h s β_t ε_t F (scheduleVec I J) y (μ, v_prev)).2 := by
  dsimp only
  have hdiag : v_prev • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ v_prev) :=
    smul_one_eq_diagonal_const v_prev
  rw [hdiag, klProjScalarVar_def, klProjDiagVar_kfStep_diagonal_eq_vskfStep g h s β_t ε_t hIJ y μ
    (fun _ ↦ v_prev) (hdiag ▸ hV)]
  exact (vskfStep_const_eq_sskfStep g h s β_t ε_t hIJ hI hJ y μ v_prev).2
/-- Player-switch variance recalculation identity (Section V-A, line 810): when players in `S` are
replaced by new players with prior variance `v₀` and the remaining players retain variance `v_prev`,
the player-averaged variance on nonempty finite `ι` equals `v_prev + (v₀ - v_prev) * |S| / |ι|`. -/
theorem sskfSwitchVar_eq_avg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Finset ι) (v_prev v₀ : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * (∑ m : ι, if m ∈ S then v₀ else v_prev) =
      v_prev + (v₀ - v_prev) * (S.card : ℝ) / (Fintype.card ι : ℝ) := by
  have hM_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsplit : ∀ m ∈ (Finset.univ : Finset ι),
      (if m ∈ S then v₀ else v_prev) = v_prev + if m ∈ S then v₀ - v_prev else 0 := fun m _ ↦ by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp [hM_ne]

/-- When `β_t² v_prev + ε_t = vbar`, the `sSKF` mean update equals `fskfStep`. -/
theorem sskfStep_mean_eq_fskfStep [Fintype ι] (g h : ℝ → Y → ℝ) (s β_t ε_t v_prev vbar : ℝ)
    (hvar : β_t ^ 2 * v_prev + ε_t = vbar) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : Y)
    (μ : EuclideanSpace ℝ ι) :
    (sskfStep g h s β_t ε_t F x y (μ, v_prev)).1 = fskfStep g h s β_t vbar F x y μ := by
  rw [sskfStep_def, fskfStep_def]; dsimp only; rw [hvar]
/-- For `s ≠ 0` and vanishing curvature `h = 0`, `fskfStep` simplifies to
`β_t • μ + ((vbar / s) * g(β_t xᵀ μ / s; y)) • x` independent of `F`. -/
theorem fskfStep_zero_curv_eq [Fintype ι] (g : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0)
    (β_t vbar : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : Y) (μ : EuclideanSpace ℝ ι) :
    fskfStep g (fun _ _ ↦ 0) s β_t vbar F x y μ =
      β_t • μ + ((vbar / s) * g (β_t * skillDiff x μ / s) y) • x := by
  rw [fskfStep_def, sskfMeanUpdate_def, zero_mul, add_zero, sq,
    mul_div_mul_left _ _ hs, mul_div_left_comm, mul_comm]
/-- For `s ≠ 0`, `β_t = 1`, and `h = 0`, `fSKF` coincides with `sgStep`. -/
theorem fskfStep_zero_curv_eq_sgStep [Fintype ι] (g : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0)
    (vbar : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : Y) (μ : EuclideanSpace ℝ ι) :
    fskfStep g (fun _ _ ↦ 0) s 1 vbar F x y μ = sgStep g s 1 vbar x y μ := by
  rw [fskfStep_zero_curv_eq g hs 1 vbar F x y μ, one_smul, sgStep_def]
/-- Substituting `vbar = K * s²` for `s ≠ 0` rewrites `sgStep` as `sgStepGain`. -/
theorem sgStep_gain_eq [Fintype ι] (g : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0)
    (β_t K : ℝ) (x : EuclideanSpace ℝ ι) (y : Y) (μ : EuclideanSpace ℝ ι) :
    sgStep g s β_t (K * s ^ 2) x y μ = sgStepGain g s β_t K x y μ := by
  rw [sgStep_def, sgStepGain_def, sq, ← mul_assoc, mul_div_cancel_right₀ (K * s) hs]

end HierarchyReductions

/-! ### 2. Strict Variance Positivity Invariants for `vSKF` and `sSKF` -/

section VariancePositivity
variable {ι Y : Type*}

private lemma predVar_pos_of_or {β_t ε_t v_m : ℝ}
    (hβε : (β_t ≠ 0 ∧ 0 ≤ ε_t) ∨ 0 < ε_t) (hv : 0 < v_m) : 0 < β_t ^ 2 * v_m + ε_t := by
  rcases hβε with ⟨hβ, hε⟩ | hε
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hβ) hv) hε
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg β_t) hv.le) hε
/-- One-step strict variance positivity for `vSKF` on disjoint rosters `I` and `J`. -/
theorem vskfVarUpdate_pos [DecidableEq ι] {I J : Finset ι} (hIJ : Disjoint I J)
    {s h_t : ℝ} (hs : s ≠ 0) (hh : 0 ≤ h_t) {vbar : ι → ℝ} (hvbar : ∀ m, 0 < vbar m) (m : ι) :
    0 < vskfVarUpdate s h_t (vskfActiveVarSum I J vbar) vbar (scheduleVec I J) m := by
  rw [vskfVarUpdate_apply, vskfActiveVarSum_def]
  set ω_t := ∑ k ∈ I ∪ J, vbar k
  have hω : 0 ≤ ω_t := Finset.sum_nonneg fun k _ ↦ (hvbar k).le
  have hdenom : 0 < s ^ 2 + h_t * ω_t :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (mul_nonneg hh hω)
  have hle_ω : vbar m * |(scheduleVec I J).ofLp m| ≤ ω_t := by
    rw [abs_scheduleVec_apply_of_disjoint hIJ m]
    by_cases hm : m ∈ I ∪ J
    · simp only [hm, ↓reduceIte, mul_one]; exact Finset.single_le_sum (fun k _ ↦ (hvbar k).le) hm
    · simp only [hm, ↓reduceIte, mul_zero]; exact hω
  have hnum_lt : vbar m * |(scheduleVec I J).ofLp m| * h_t < s ^ 2 + h_t * ω_t := by
    linarith [mul_le_mul_of_nonneg_right hle_ω hh, sq_pos_of_ne_zero hs]
  rw [← mul_div_assoc]; exact mul_pos (hvbar m) (sub_pos.mpr ((div_lt_one hdenom).mpr hnum_lt))
private lemma vskfSeqFrom_var_pos [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β : ℕ → ℝ) {s v₀ : ℝ} (hv₀ : 0 < v₀) (hs : s ≠ 0)
    {ε : ℕ → ℝ} (hIJ : ∀ t, Disjoint (I t) (J t)) (hh : ∀ z y, 0 ≤ h z y)
    (hβε : ∀ t, (β t ≠ 0 ∧ 0 ≤ ε t) ∨ 0 < ε t) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) (m : ι) :
    0 < (vskfSeqFrom g h I J y β s v₀ ε μ₀ t).2 m := by
  induction t generalizing m with
  | zero => rw [vskfSeqFrom_zero]; exact hv₀
  | succ t ih =>
    rw [vskfSeqFrom_succ, vskfStep_def]; dsimp only
    refine vskfVarUpdate_pos (hIJ t) hs (hh _ (y t)) (fun k ↦ ?_) m
    rw [vskfPredVarVec_apply]; exact predVar_pos_of_or (hβε t) (ih k)
/-- Recursive strict positivity of all `vSKF` coordinate variances `vskfVar` across time. -/
theorem vskfVar_pos [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β τ : ℕ → ℝ) {s v₀ : ℝ} (hv₀ : 0 < v₀) (hs : s ≠ 0)
    (ε : ℝ) (hIJ : ∀ t, Disjoint (I t) (J t)) (hh : ∀ z y, 0 ≤ h z y)
    (hβε : ∀ t, (β t ≠ 0 ∧ 0 ≤ driftVarStep ε τ t) ∨ 0 < driftVarStep ε τ t) (t : ℕ) (m : ι) :
    0 < vskfVar g h I J y β τ s v₀ ε t m := by
  rw [vskfVar_def]; exact vskfSeqFrom_var_pos g h I J y β hv₀ hs hIJ hh hβε 0 t m

/-- One-step strict variance positivity for `sSKF` when `s ≠ 0`, `0 ≤ h_t`, `0 < vbar`, `0 < M`. -/
theorem sskfVarUpdate_pos {s h_t vbar : ℝ} (hs : s ≠ 0) (hh : 0 ≤ h_t) (hvbar : 0 < vbar)
    (F : ℕ) {M : ℕ} (hM : 0 < M) : 0 < sskfVarUpdate s h_t vbar F M := by
  rw [sskfVarUpdate_def]; set ω_t := 2 * (F : ℝ) * vbar
  have hω : 0 ≤ ω_t := by positivity
  have hdenom : 0 < s ^ 2 + h_t * ω_t :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (mul_nonneg hh hω)
  have hnum_lt : ω_t / (M : ℝ) * h_t < s ^ 2 + h_t * ω_t := by
    linarith [mul_le_mul_of_nonneg_right (div_le_self hω (Nat.one_le_cast.mpr hM)) hh,
      sq_pos_of_ne_zero hs]
  rw [← mul_div_assoc]; exact mul_pos hvbar (sub_pos.mpr ((div_lt_one hdenom).mpr hnum_lt))
private lemma sskfSeqFrom_var_pos [Fintype ι] [Nonempty ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ) {s v₀ : ℝ}
    (hv₀ : 0 < v₀) (hs : s ≠ 0) {ε : ℕ → ℝ} (hh : ∀ z y, 0 ≤ h z y)
    (hβε : ∀ t, (β t ≠ 0 ∧ 0 ≤ ε t) ∨ 0 < ε t) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    0 < (sskfSeqFrom g h x y β F s v₀ ε μ₀ t).2 := by
  induction t with
  | zero => rw [sskfSeqFrom_zero]; exact hv₀
  | succ t ih =>
    rw [sskfSeqFrom_succ, sskfStep_def]; dsimp only
    exact sskfVarUpdate_pos hs (hh _ (y t)) (predVar_pos_of_or (hβε t) ih) F Fintype.card_pos
/-- Recursive strict positivity of the `sSKF` scalar variance `sskfVar` on nonempty `ι`. -/
theorem sskfVar_pos [Fintype ι] [Nonempty ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ) (F : ℕ) {s v₀ : ℝ}
    (hv₀ : 0 < v₀) (hs : s ≠ 0) (ε : ℝ) (hh : ∀ z y, 0 ≤ h z y)
    (hβε : ∀ t, (β t ≠ 0 ∧ 0 ≤ driftVarStep ε τ t) ∨ 0 < driftVarStep ε τ t) (t : ℕ) :
    0 < sskfVar g h x y β τ F s v₀ ε t := by
  rw [sskfVar_def]; exact sskfSeqFrom_var_pos g h x y β F hv₀ hs hh hβε 0 t

end VariancePositivity

/-! ### 3. Scale Non-Identifiability Across All Five Rating Algorithms -/

section ScaleNonIdentifiability
variable {ι Y : Type*}

private lemma skillDiff_div_scale [Fintype ι] {s : ℝ} (hs : s ≠ 0) (β_t : ℝ)
    (x μ : EuclideanSpace ℝ ι) :
    β_t * skillDiff x (s • μ) / s = β_t * skillDiff x μ / 1 := by
  rw [skillDiff_smul_right, div_one, show β_t * (s * skillDiff x μ) = s * (β_t * skillDiff x μ)
    by ring, mul_div_cancel_left₀ _ hs]
private lemma driftVarStep_scale (c ε : ℝ) (τ : ℕ → ℝ) :
    driftVarStep (c * ε) τ = fun t ↦ c * driftVarStep ε τ t := by
  ext t; simp only [driftVarStep_def]; ring
private lemma scale_div_denom {s : ℝ} (hs : s ≠ 0) (a h_t ω_t : ℝ) :
    s ^ 2 * a / (s ^ 2 + h_t * (s ^ 2 * ω_t)) = a / (1 ^ 2 + h_t * ω_t) := by
  rw [show s ^ 2 + h_t * (s ^ 2 * ω_t) = s ^ 2 * (1 ^ 2 + h_t * ω_t) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hs)]

/-- Scaling prior covariance and drift variance by `s²` scales `kfPredCov` by `s²`. -/
theorem kfPredCov_scale [DecidableEq ι] (s β_t ε_t : ℝ) (V : Matrix ι ι ℝ) :
    kfPredCov β_t (s ^ 2 * ε_t) (s ^ 2 • V) = s ^ 2 • kfPredCov β_t ε_t V := by
  simp only [kfPredCov_def, smul_add, smul_smul, mul_comm (β_t ^ 2) (s ^ 2)]
/-- Scaling predicted covariance by `c` scales predictive game variance `kfPredVar` by `c`. -/
theorem kfPredVar_scale [Fintype ι] (c : ℝ) (Vbar : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    kfPredVar (c • Vbar) x = c * kfPredVar Vbar x := by
  simp only [kfPredVar_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
/-- Scaling `Vbar ↦ s² • Vbar` and `μ ↦ s • μ` for `s ≠ 0` scales `kfMeanUpdate` by `s`. -/
theorem kfMeanUpdate_scale [Fintype ι] {s : ℝ} (hs : s ≠ 0) (β_t g_t h_t : ℝ)
    (Vbar : Matrix ι ι ℝ) (x μ : EuclideanSpace ℝ ι) :
    kfMeanUpdate s β_t g_t h_t (s ^ 2 • Vbar) x (s • μ) =
      s • kfMeanUpdate 1 β_t g_t h_t Vbar x μ := by
  apply PiLp.ext; intro m
  simp only [kfMeanUpdate_apply, PiLp.smul_apply, smul_eq_mul, kfPredVar_scale,
    Matrix.smul_mulVec, Pi.smul_apply]
  rw [show s * g_t / (s ^ 2 + h_t * (s ^ 2 * kfPredVar Vbar x)) * (s ^ 2 * (Vbar *ᵥ x.ofLp) m) =
      (s ^ 2 * (s * g_t) / (s ^ 2 + h_t * (s ^ 2 * kfPredVar Vbar x))) * (Vbar *ᵥ x.ofLp) m by
    ring, scale_div_denom hs]; ring
/-- Scaling `Vbar ↦ s² • Vbar` for `s ≠ 0` scales `kfCovUpdate` by `s²`. -/
theorem kfCovUpdate_scale [Fintype ι] {s : ℝ} (hs : s ≠ 0) (h_t : ℝ)
    (Vbar : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    kfCovUpdate s h_t (s ^ 2 • Vbar) x = s ^ 2 • kfCovUpdate 1 h_t Vbar x := by
  ext i j
  simp only [kfCovUpdate_def, kfPredVar_scale, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.smul_mul, Matrix.mul_smul]
  set M_ij := (Vbar * Matrix.vecMulVec x.ofLp x.ofLp * Vbar) i j
  rw [show h_t / (s ^ 2 + h_t * (s ^ 2 * kfPredVar Vbar x)) * (s ^ 2 * (s ^ 2 * M_ij)) =
      s ^ 2 * (s ^ 2 * h_t / (s ^ 2 + h_t * (s ^ 2 * kfPredVar Vbar x))) * M_ij by ring,
    scale_div_denom hs]; ring
/-- One-step scale equivariance of `kfStep` for `s ≠ 0`. -/
theorem kfStep_scale [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0)
    (β_t ε_t : ℝ) (x : EuclideanSpace ℝ ι) (y : Y) (μ : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) :
    kfStep g h s β_t (s ^ 2 * ε_t) x y (s • μ, s ^ 2 • V) =
      (s • (kfStep g h 1 β_t ε_t x y (μ, V)).1, s ^ 2 • (kfStep g h 1 β_t ε_t x y (μ, V)).2) := by
  rw [kfStep_def, kfStep_def]; dsimp only
  rw [kfPredCov_scale, skillDiff_div_scale hs, kfMeanUpdate_scale hs, kfCovUpdate_scale hs]
/-- One-step scale equivariance of curvature-reevaluated `kfStepReeval` for `s ≠ 0`. -/
theorem kfStepReeval_scale [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0)
    (β_t ε_t : ℝ) (x : EuclideanSpace ℝ ι) (y : Y) (μ : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) :
    kfStepReeval g h s β_t (s ^ 2 * ε_t) x y (s • μ, s ^ 2 • V) =
      (s • (kfStepReeval g h 1 β_t ε_t x y (μ, V)).1,
       s ^ 2 • (kfStepReeval g h 1 β_t ε_t x y (μ, V)).2) := by
  rw [kfStepReeval_def, kfStepReeval_def]; dsimp only
  rw [kfPredCov_scale, skillDiff_div_scale hs, kfMeanUpdate_scale hs, skillDiff_div_scale hs,
    kfCovUpdate_scale hs]
/-- Trajectory-wide scale equivariance of `kfSeqFrom` from scaled initial mean `s • μ₀`. -/
theorem kfSeqFrom_scale [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) {s : ℝ} (hs : s ≠ 0) (v₀ : ℝ)
    (ε : ℕ → ℝ) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    kfSeqFrom g h x y β s (s ^ 2 * v₀) (fun n ↦ s ^ 2 * ε n) (s • μ₀) t =
      (s • (kfSeqFrom g h x y β 1 v₀ ε μ₀ t).1,
       s ^ 2 • (kfSeqFrom g h x y β 1 v₀ ε μ₀ t).2) := by
  induction t with
  | zero => rw [kfSeqFrom_zero, kfSeqFrom_zero, mul_smul]
  | succ t ih => rw [kfSeqFrom_succ, kfSeqFrom_succ, ih, kfStep_scale g h hs]
/-- **Scale non-identifiability of Kalman Filter skill means**:
`μ_t(s, s² v₀, s² ε) = s μ_t(1, v₀, ε)` for every `s ≠ 0`. -/
theorem prop_skf_scale_kfMean [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (v₀ ε : ℝ) (t : ℕ) :
    kfMean g h x y β τ s (s ^ 2 * v₀) (s ^ 2 * ε) t = s • kfMean g h x y β τ 1 v₀ ε t := by
  have hsc := kfSeqFrom_scale g h x y β hs v₀ (driftVarStep ε τ) 0 t
  rw [smul_zero] at hsc; rw [kfMean_def, kfMean_def, driftVarStep_scale, hsc]
/-- **Scale non-identifiability of Kalman Filter skill covariances**:
`V_t(s, s² v₀, s² ε) = s² V_t(1, v₀, ε)` for every `s ≠ 0`. -/
theorem prop_skf_scale_kfCov [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (v₀ ε : ℝ) (t : ℕ) :
    kfCov g h x y β τ s (s ^ 2 * v₀) (s ^ 2 * ε) t = s ^ 2 • kfCov g h x y β τ 1 v₀ ε t := by
  have hsc := kfSeqFrom_scale g h x y β hs v₀ (driftVarStep ε τ) 0 t
  rw [smul_zero] at hsc; rw [kfCov_def, kfCov_def, driftVarStep_scale, hsc]

/-- One-step scale equivariance of `vskfStep` for `s ≠ 0`. -/
theorem vskfStep_scale [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0)
    (β_t ε_t : ℝ) (I J : Finset ι) (y : Y) (μ : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    vskfStep g h s β_t (s ^ 2 * ε_t) I J y (s • μ, fun m ↦ s ^ 2 * v m) =
      (s • (vskfStep g h 1 β_t ε_t I J y (μ, v)).1,
       fun m ↦ s ^ 2 * (vskfStep g h 1 β_t ε_t I J y (μ, v)).2 m) := by
  rw [vskfStep_def, vskfStep_def]; dsimp only; rw [skillDiff_div_scale hs]
  have hvbar : vskfPredVarVec β_t (s ^ 2 * ε_t) (fun m ↦ s ^ 2 * v m) =
      fun m ↦ s ^ 2 * vskfPredVarVec β_t ε_t v m := by
    ext m; simp only [vskfPredVarVec_apply]; ring
  have hω : vskfActiveVarSum I J (fun m ↦ s ^ 2 * vskfPredVarVec β_t ε_t v m) =
      s ^ 2 * vskfActiveVarSum I J (vskfPredVarVec β_t ε_t v) := by
    rw [vskfActiveVarSum_def, vskfActiveVarSum_def, ← Finset.mul_sum]
  rw [hvbar, hω]
  set vbar := vskfPredVarVec β_t ε_t v; set ω_t := vskfActiveVarSum I J vbar
  set x := scheduleVec I J; set z := β_t * skillDiff x μ / 1
  refine Prod.ext (PiLp.ext fun m ↦ ?_) (funext fun m ↦ ?_)
  · simp only [vskfMeanUpdate_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show s ^ 2 * vbar m * x.ofLp m * (s * g z y / (s ^ 2 + h z y * (s ^ 2 * ω_t))) =
        vbar m * x.ofLp m * (s ^ 2 * (s * g z y) / (s ^ 2 + h z y * (s ^ 2 * ω_t))) by ring,
      scale_div_denom hs]; ring
  · simp only [vskfVarUpdate_apply]
    rw [show s ^ 2 * vbar m * |x.ofLp m| * (h z y / (s ^ 2 + h z y * (s ^ 2 * ω_t))) =
        s ^ 2 * (vbar m * |x.ofLp m| * h z y) / (s ^ 2 + h z y * (s ^ 2 * ω_t)) by ring,
      scale_div_denom hs]; ring
/-- Trajectory-wide scale equivariance of `vskfSeqFrom` from scaled initial mean `s • μ₀`. -/
theorem vskfSeqFrom_scale [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β : ℕ → ℝ) {s : ℝ} (hs : s ≠ 0) (v₀ : ℝ)
    (ε : ℕ → ℝ) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    vskfSeqFrom g h I J y β s (s ^ 2 * v₀) (fun n ↦ s ^ 2 * ε n) (s • μ₀) t =
      (s • (vskfSeqFrom g h I J y β 1 v₀ ε μ₀ t).1,
       fun m ↦ s ^ 2 * (vskfSeqFrom g h I J y β 1 v₀ ε μ₀ t).2 m) := by
  induction t with
  | zero => rw [vskfSeqFrom_zero, vskfSeqFrom_zero]
  | succ t ih => rw [vskfSeqFrom_succ, vskfSeqFrom_succ, ih, vskfStep_scale g h hs]
/-- **Scale non-identifiability of `vSKF`**: scaling `(v₀, ε) ↦ (s² v₀, s² ε)` for `s ≠ 0` scales
`vskfMean` by `s` and `vskfVar` by `s²`. -/
theorem prop_skf_scale_vskf [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β τ : ℕ → ℝ) {s : ℝ} (hs : s ≠ 0) (v₀ ε : ℝ) (t : ℕ) :
    vskfMean g h I J y β τ s (s ^ 2 * v₀) (s ^ 2 * ε) t = s • vskfMean g h I J y β τ 1 v₀ ε t ∧
      vskfVar g h I J y β τ s (s ^ 2 * v₀) (s ^ 2 * ε) t =
        fun m ↦ s ^ 2 * vskfVar g h I J y β τ 1 v₀ ε t m := by
  have hsc := vskfSeqFrom_scale g h I J y β hs v₀ (driftVarStep ε τ) 0 t
  rw [smul_zero] at hsc
  rw [vskfMean_def, vskfMean_def, vskfVar_def, vskfVar_def, driftVarStep_scale, hsc]
  exact ⟨rfl, rfl⟩

/-- Scale equivariance of `sskfMeanUpdate` (shared by `sSKF` and `fSKF`) for `s ≠ 0`. -/
theorem sskfMeanUpdate_scale {s : ℝ} (hs : s ≠ 0) (β_t g_t h_t vbar : ℝ) (F : ℕ)
    (x μ : EuclideanSpace ℝ ι) :
    sskfMeanUpdate s β_t g_t h_t (s ^ 2 * vbar) F x (s • μ) =
      s • sskfMeanUpdate 1 β_t g_t h_t vbar F x μ := by
  rw [sskfMeanUpdate_def, sskfMeanUpdate_def, smul_add, smul_smul, smul_smul, smul_smul,
    show (s ^ 2 * vbar) * (s * g_t / (s ^ 2 + h_t * (2 * (F : ℝ) * (s ^ 2 * vbar)))) =
      vbar * (s ^ 2 * (s * g_t) / (s ^ 2 + h_t * (s ^ 2 * (2 * (F : ℝ) * vbar)))) by ring,
    scale_div_denom hs, mul_comm β_t s]
  congr 2; ring
/-- Scale equivariance of `sskfVarUpdate` for `s ≠ 0`. -/
theorem sskfVarUpdate_scale {s : ℝ} (hs : s ≠ 0) (h_t vbar : ℝ) (F M : ℕ) :
    sskfVarUpdate s h_t (s ^ 2 * vbar) F M = s ^ 2 * sskfVarUpdate 1 h_t vbar F M := by
  rw [sskfVarUpdate_def, sskfVarUpdate_def,
    show (2 * (F : ℝ) * (s ^ 2 * vbar) / (M : ℝ)) *
        (h_t / (s ^ 2 + h_t * (2 * (F : ℝ) * (s ^ 2 * vbar)))) =
      s ^ 2 * ((2 * (F : ℝ) * vbar / (M : ℝ)) * h_t) /
        (s ^ 2 + h_t * (s ^ 2 * (2 * (F : ℝ) * vbar))) by ring,
    scale_div_denom hs]; ring
/-- One-step scale equivariance of `sskfStep` for `s ≠ 0`. -/
theorem sskfStep_scale [Fintype ι] (g h : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0)
    (β_t ε_t : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : Y)
    (μ : EuclideanSpace ℝ ι) (v_prev : ℝ) :
    sskfStep g h s β_t (s ^ 2 * ε_t) F x y (s • μ, s ^ 2 * v_prev) =
      (s • (sskfStep g h 1 β_t ε_t F x y (μ, v_prev)).1,
       s ^ 2 * (sskfStep g h 1 β_t ε_t F x y (μ, v_prev)).2) := by
  rw [sskfStep_def, sskfStep_def]; dsimp only
  rw [show β_t ^ 2 * (s ^ 2 * v_prev) + s ^ 2 * ε_t = s ^ 2 * (β_t ^ 2 * v_prev + ε_t) by ring,
    skillDiff_div_scale hs, sskfMeanUpdate_scale hs, sskfVarUpdate_scale hs]
/-- Trajectory-wide scale equivariance of `sskfSeqFrom` from scaled initial mean `s • μ₀`. -/
theorem sskfSeqFrom_scale [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ) {s : ℝ} (hs : s ≠ 0)
    (v₀ : ℝ) (ε : ℕ → ℝ) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    sskfSeqFrom g h x y β F s (s ^ 2 * v₀) (fun n ↦ s ^ 2 * ε n) (s • μ₀) t =
      (s • (sskfSeqFrom g h x y β F 1 v₀ ε μ₀ t).1,
       s ^ 2 * (sskfSeqFrom g h x y β F 1 v₀ ε μ₀ t).2) := by
  induction t with
  | zero => rw [sskfSeqFrom_zero, sskfSeqFrom_zero]
  | succ t ih => rw [sskfSeqFrom_succ, sskfSeqFrom_succ, ih, sskfStep_scale g h hs]
/-- **Scale non-identifiability of `sSKF`**: scaling `(v₀, ε) ↦ (s² v₀, s² ε)` for `s ≠ 0` scales
`sskfMean` by `s` and `sskfVar` by `s²`. -/
theorem prop_skf_scale_sskf [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ) (F : ℕ) {s : ℝ} (hs : s ≠ 0)
    (v₀ ε : ℝ) (t : ℕ) :
    sskfMean g h x y β τ F s (s ^ 2 * v₀) (s ^ 2 * ε) t = s • sskfMean g h x y β τ F 1 v₀ ε t ∧
      sskfVar g h x y β τ F s (s ^ 2 * v₀) (s ^ 2 * ε) t =
        s ^ 2 * sskfVar g h x y β τ F 1 v₀ ε t := by
  have hsc := sskfSeqFrom_scale g h x y β F hs v₀ (driftVarStep ε τ) 0 t
  rw [smul_zero] at hsc
  rw [sskfMean_def, sskfMean_def, sskfVar_def, sskfVar_def, driftVarStep_scale, hsc]
  exact ⟨rfl, rfl⟩

/-- One-step scale equivariance of `fskfStep` for `s ≠ 0`. -/
theorem fskfStep_scale [Fintype ι] (g h : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0)
    (β_t vbar : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : Y) (μ : EuclideanSpace ℝ ι) :
    fskfStep g h s β_t (s ^ 2 * vbar) F x y (s • μ) = s • fskfStep g h 1 β_t vbar F x y μ := by
  rw [fskfStep_def, fskfStep_def]; dsimp only; rw [skillDiff_div_scale hs, sskfMeanUpdate_scale hs]
/-- Trajectory-wide scale equivariance of `fskfSeqFrom` from scaled initial mean `s • μ₀`. -/
theorem fskfSeqFrom_scale [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ) {s : ℝ} (hs : s ≠ 0)
    (vbar : ℝ) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    fskfSeqFrom g h x y β F s (s ^ 2 * vbar) (s • μ₀) t =
      s • fskfSeqFrom g h x y β F 1 vbar μ₀ t := by
  induction t with
  | zero => rw [fskfSeqFrom_zero, fskfSeqFrom_zero]
  | succ t ih => rw [fskfSeqFrom_succ, fskfSeqFrom_succ, ih, fskfStep_scale g h hs]
/-- **Scale non-identifiability of `fSKF`**: `μ_t(s, s² v̄) = s μ_t(1, v̄)` for `s ≠ 0`. -/
theorem prop_skf_scale_fskf [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ) {s : ℝ} (hs : s ≠ 0)
    (vbar : ℝ) (t : ℕ) :
    fskfMean g h x y β F s (s ^ 2 * vbar) t = s • fskfMean g h x y β F 1 vbar t := by
  have hsc := fskfSeqFrom_scale g h x y β F hs vbar 0 t
  rw [smul_zero] at hsc; rw [fskfMean_def, fskfMean_def, hsc]

/-- One-step scale equivariance of `sgStep` for `s ≠ 0`. -/
theorem sgStep_scale [Fintype ι] (g : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0)
    (β_t vbar : ℝ) (x : EuclideanSpace ℝ ι) (y : Y) (μ : EuclideanSpace ℝ ι) :
    sgStep g s β_t (s ^ 2 * vbar) x y (s • μ) = s • sgStep g 1 β_t vbar x y μ := by
  rw [sgStep_def, sgStep_def, skillDiff_div_scale hs, smul_add, smul_smul]
  have hgain : (s ^ 2 * vbar / s) * g (β_t * skillDiff x μ / 1) y =
      s * ((vbar / 1) * g (β_t * skillDiff x μ / 1) y) := by
    simp only [div_one]; rw [sq, mul_assoc, mul_div_cancel_left₀ _ hs, mul_assoc]
  rw [hgain]
/-- Trajectory-wide scale equivariance of `sgSeqFrom` from scaled initial mean `s • μ₀`. -/
theorem sgSeqFrom_scale [Fintype ι] (g : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (vbar : ℝ) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    sgSeqFrom g x y β s (s ^ 2 * vbar) (s • μ₀) t = s • sgSeqFrom g x y β 1 vbar μ₀ t := by
  induction t with
  | zero => rw [sgSeqFrom_zero, sgSeqFrom_zero]
  | succ t ih => rw [sgSeqFrom_succ, sgSeqFrom_succ, ih, sgStep_scale g hs]
/-- **Scale non-identifiability of Stochastic Gradient (`SG`)**: `μ_t(s, s² v̄) = s μ_t(1, v̄)` for
`s ≠ 0`. -/
theorem prop_skf_scale_sg [Fintype ι] (g : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (vbar : ℝ) (t : ℕ) :
    sgMean g x y β s (s ^ 2 * vbar) t = s • sgMean g x y β 1 vbar t := by
  have hsc := sgSeqFrom_scale g x y β hs vbar 0 t
  rw [smul_zero] at hsc; rw [sgMean_def, sgMean_def, hsc]

/-- Joint intended-domain instantiation on a ten-player 2v2 game (`I₀ = {3, 6}`, `J₀ = {2, 9}`) at
Elo scale `s = 400`, verifying `KF → vSKF → sSKF` reduction, inactive-player invariance, strict
variance positivity, and scale equivariance. -/
theorem simplifiedFilters_example_fin10 :
    let I₀ : Finset (Fin 10) := {3, 6}; let J₀ : Finset (Fin 10) := {2, 9}
    let I : ℕ → Finset (Fin 10) := fun _ ↦ I₀; let J : ℕ → Finset (Fin 10) := fun _ ↦ J₀
    let x : ℕ → EuclideanSpace ℝ (Fin 10) := fun t ↦ scheduleVec (I t) (J t)
    let g : ℝ → ℕ → ℝ := fun _ y ↦ if y = 1 then 1 / 2 else -(1 / 2)
    let h : ℝ → ℕ → ℝ := fun _ _ ↦ 1 / 4; let y : ℕ → ℕ := fun _ ↦ 1
    let β : ℕ → ℝ := fun _ ↦ 1; let τ : ℕ → ℝ := fun t ↦ (t : ℝ); let s : ℝ := 400
    (kfStep g h s 1 (1 / 10) (x 0) (y 0) (0, (1 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ))).1 =
        (sskfStep g h s 1 (1 / 10) 2 (x 0) (y 0) (0, 1)).1 ∧
      ((vskfStep g h s 1 (1 / 10) (I 0) (J 0) (y 0) (0, fun _ ↦ 1)).1).ofLp 0 = 0 ∧
      (vskfStep g h s 1 (1 / 10) (I 0) (J 0) (y 0) (0, fun _ ↦ 1)).2 0 = 11 / 10 ∧
      (∀ t m, 0 < vskfVar g h I J y β τ s 1 (1 / 10) t m) ∧
      (∀ t, 0 < sskfVar g h x y β τ 2 s 1 (1 / 10) t) ∧
      (∀ t, kfMean g h x y β τ s (s ^ 2 * 1) (s ^ 2 * (1 / 10)) t =
        s • kfMean g h x y β τ 1 1 (1 / 10) t) := by
  intro I₀ J₀ I J x g h y β τ s
  have hIJ : Disjoint I₀ J₀ := by decide
  have hI : I₀.card = 2 := by decide
  have hJ : J₀.card = 2 := by decide
  have hm0 : (0 : Fin 10) ∉ I₀ ∪ J₀ := by decide
  have hs : s ≠ 0 := by norm_num [s]
  have hh : ∀ z y_val, 0 ≤ h z y_val := fun _ _ ↦ by norm_num [h]
  have hβε : ∀ t, (β t ≠ 0 ∧ 0 ≤ driftVarStep (1 / 10) τ t) ∨ 0 < driftVarStep (1 / 10) τ t :=
    fun t ↦ Or.inr (by simp only [driftVarStep_def, τ]; push_cast; linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_one_eq_diagonal_const,
      (kfStep_diagonal_eq_vskfStep g h s 1 (1 / 10) hIJ (y 0) 0 (fun _ ↦ 1)).1]
    exact (vskfStep_const_eq_sskfStep g h s 1 (1 / 10) hIJ hI hJ (y 0) 0 1).1
  · rw [vskfStep_mean_of_notMem_one g h s (1 / 10) (y 0) 0 (fun _ ↦ 1) hm0]; rfl
  · have hvar := vskfStep_var_of_notMem g h s 1 (1 / 10) (y 0) 0 (fun _ ↦ 1) hm0
    norm_num at hvar ⊢; exact hvar
  · exact vskfVar_pos g h I J y β τ zero_lt_one hs (1 / 10) (fun _ ↦ hIJ) hh hβε
  · exact sskfVar_pos g h x y β τ 2 zero_lt_one hs (1 / 10) hh hβε
  · exact prop_skf_scale_kfMean g h x y β τ hs 1 (1 / 10)

end ScaleNonIdentifiability
end Papers.arxiv_2104_14012
