module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2603_27414.ContinuousObjective
public import Papers.arxiv_2603_27414.ContinuousProblem
public import Papers.arxiv_2603_27414.Defs
public import Papers.arxiv_2603_27414.SchurAndSDP

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2603_27414.ContinuousContinuity

/-!
# Large-Unlabeled Limiting Regimes, Erratum 2 Counterexample, and Plug-in PPI++ Bias

Multiple correlation coefficients `ρ_I = Cov_Iᵀ Σ_I⁻¹ Cov_I`, uniform `O(1 / m)` variance
expansion, convergence of continuous and rounded optimal allocations,
counterexample to the min-vs-max ratio typo in `arXiv:2603.27414v1`, and exact bias formula,
monotonicity, and limit for plug-in PPI++.

## Source correspondence

* `sections/appendix/additional_theory.tex`: `\label{sec:limiting}`, and
  `\label{sec:coverage-decay}` (lines 244–261, 341–364).
* `sections/appendix/proofs.tex`: proof of `\label{thm:limiting}` (lines 271–365).

## Formalization Notes

* In `sections/appendix/additional_theory.tex` (lines 250 and 253) in `arXiv:2603.27414v1`,
  Theorem `thm:limiting` states that the optimal allocation places positive weight on the subset
  `I*` that uniquely *minimizes* `α_I = ρ_I / c_I` over `ℐ_models`. Since the variance expansion
  has `- (1 / m ^ 2) ∑_{I ∈ ℐ_models} n_I ρ_I`, minimizing variance maximizes `∑ n_I ρ_I` and
  hence selects the unique *maximizer* of `α_I`, as refuted by
  `exists_limiting_regime_min_vs_max_counterexample`.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory ProbabilityTheory Topology

/-! ### 1. Multiple correlation coefficient `ρ_I` and correlation/cost ratio `α_I` -/

section MultipleCorrelation

variable {k : ℕ} [NeZero k]

/-- Cross-covariance vector `Cov_I = (Σ_{i, 0})_{i ∈ I}` between coordinates `I` and `0`. -/
def covVec (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) : I → ℝ :=
  fun i ↦ S i.1 0

/-- Definitional expansion of `covVec`. -/
theorem covVec_def (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) :
    covVec S I = fun i ↦ S i.1 0 := by rfl

/-- Entry evaluation for `covVec`. -/
@[simp, grind =]
theorem covVec_apply (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) (i : I) :
    covVec S I i = S i.1 0 := by rfl

/-- Multiple correlation coefficient `ρ_I = Cov_Iᵀ Σ_I⁻¹ Cov_I` (scaled by `Var(X_0)`). -/
noncomputable def modelCorrCoeff (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) : ℝ :=
  covVec S I ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ covVec S I

/-- Definitional expansion of `modelCorrCoeff`. -/
theorem modelCorrCoeff_def (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) :
    modelCorrCoeff S I = covVec S I ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ covVec S I := by rfl

/-- Correlation-to-cost ratio `α_I = ρ_I / c_I`. -/
noncomputable def modelCorrCostRatio (S : Matrix (Fin k) (Fin k) ℝ) (c : Finset (Fin k) → ℝ)
    (I : Finset (Fin k)) : ℝ :=
  modelCorrCoeff S I / c I

/-- Definitional expansion of `modelCorrCostRatio`. -/
theorem modelCorrCostRatio_def (S : Matrix (Fin k) (Fin k) ℝ) (c : Finset (Fin k) → ℝ)
    (I : Finset (Fin k)) :
    modelCorrCostRatio S c I = modelCorrCoeff S I / c I := by rfl

/-- `modelCorrCoeff S I` is nonnegative whenever `S.PosDef`. -/
theorem modelCorrCoeff_nonneg {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (I : Finset (Fin k)) : 0 ≤ modelCorrCoeff S I := by
  rw [modelCorrCoeff_def]
  simpa only [star_trivial] using
    (posDef_principalSubmatrix_inv hS I).posSemidef.dotProduct_mulVec_nonneg (covVec S I)

/-- `0 < modelCorrCoeff S I` iff `covVec S I ≠ 0` when `S.PosDef`. -/
theorem modelCorrCoeff_pos_iff {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (I : Finset (Fin k)) : 0 < modelCorrCoeff S I ↔ covVec S I ≠ 0 := by
  have hinv := posDef_principalSubmatrix_inv hS I
  refine ⟨fun hpos h0 ↦ ?_, fun hne ↦ ?_⟩
  · rw [modelCorrCoeff_def, h0, mulVec_zero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [modelCorrCoeff_def]
    simpa only [star_trivial] using hinv.dotProduct_mulVec_pos hne

/-- Strict Schur-complement bound: when `S.PosDef` and `0 ∉ I`, `modelCorrCoeff S I < S 0 0`. -/
theorem modelCorrCoeff_lt_diag {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {I : Finset (Fin k)} (hi0 : 0 ∉ I) : modelCorrCoeff S I < S 0 0 := by
  let ι : Unit ⊕ I → Fin k := Sum.elim (fun _ ↦ 0) Subtype.val
  have hι_inj : Function.Injective ι := by
    rintro (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) h
    · rfl
    · simp only [ι, Sum.elim_inl, Sum.elim_inr] at h
      exact (hi0 (h ▸ hj)).elim
    · simp only [ι, Sum.elim_inl, Sum.elim_inr] at h
      exact (hi0 (h.symm ▸ hi)).elim
    · congr 1
      exact Subtype.ext (by simpa [ι] using h)
  have hsub_pd : (S.submatrix ι ι).PosDef := hS.submatrix hι_inj
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ S 0 0
  let B : Matrix Unit I ℝ := Matrix.of fun _ j ↦ S j.1 0
  let D : Matrix I I ℝ := principalSubmatrix S I
  have hS_symm : ∀ a b : Fin k, S a b = S b a := fun a b ↦ by
    simpa only [conjTranspose_apply, star_trivial] using
      (congrFun (congrFun hS.isHermitian.eq a) b).symm
  have hblock : S.submatrix ι ι = fromBlocks A B Bᵀ D := by
    ext x y
    rcases x with _ | i <;> rcases y with _ | j
    · simp [ι, A]
    · simp [ι, B, hS_symm 0 j.1]
    · simp [ι, B]
    · simp [ι, D, principalSubmatrix_apply]
  rw [hblock] at hsub_pd
  have hschur : (A - B * D⁻¹ * Bᵀ).PosDef := posDef_schurComplement₁₁ hsub_pd
  have hpos := hschur.dotProduct_mulVec_pos (fun h : (fun _ : Unit ↦ (1 : ℝ)) = 0 ↦
    one_ne_zero (congrFun h ()))
  simp only [star_trivial] at hpos
  have hval : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ (fun _ : Unit ↦ (1 : ℝ)) =
      S 0 0 - modelCorrCoeff S I := by
    have hmul_BT : Bᵀ *ᵥ (fun _ : Unit ↦ (1 : ℝ)) = covVec S I := by
      ext i
      simp [mulVec, dotProduct, B, covVec_apply]
    have hdot_B : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ B *ᵥ (D⁻¹ *ᵥ covVec S I) =
        covVec S I ⬝ᵥ D⁻¹ *ᵥ covVec S I := by
      simp only [dotProduct, mulVec, Fintype.sum_unique, one_mul, B, Matrix.of_apply, covVec_apply]
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hmul_BT, hdot_B]
    simp [A, dotProduct, mulVec, D, modelCorrCoeff_def]
  linarith

end MultipleCorrelation

/-! ### 2. Uniform `O(1 / m)` variance expansion -/

section AsymptoticExpansion

variable {k : ℕ} [NeZero k]

private lemma dotProduct_mulVec_comm_of_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (u v : ι → ℝ) :
    u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  have hT : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  calc u ⬝ᵥ M *ᵥ v = (u ᵥ* M) ⬝ᵥ v := dotProduct_mulVec u M v
    _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [← mulVec_transpose]
    _ = v ⬝ᵥ Mᵀ *ᵥ u := dotProduct_comm _ _
    _ = v ⬝ᵥ M *ᵥ u := by rw [hT]

omit [NeZero k] in
private lemma coordEmbed_finsetUniv_coordProjVec (x : Fin k → ℝ) :
    coordEmbed Finset.univ (coordProjVec Finset.univ x) = x := by
  ext i
  rw [coordEmbed_apply_of_mem _ (Finset.mem_univ i), coordProjVec_apply]

private lemma dotProduct_single_mulVec_coordEmbed {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (I : Finset (Fin k)) (u : I → ℝ) :
    (Pi.single (0 : Fin k) (1 : ℝ)) ⬝ᵥ S *ᵥ coordEmbed I u = u ⬝ᵥ covVec S I := by
  rw [dotProduct_mulVec_comm_of_posDef hS _ _, coordEmbed_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : coordProjVec I (S *ᵥ Pi.single (0 : Fin k) (1 : ℝ)) i = covVec S I i := by
    rw [coordProjVec_apply, mulVec_single, covVec_apply]
    simp
  rw [hmul]

/-- Support coverage of `Pi.single 0 1` on `insert Finset.univ ℐ_models` whenever
`0 < n Finset.univ`. -/
theorem coversSupportReal_limiting {ℐ_models : Finset (Finset (Fin k))}
    {n : Finset (Fin k) → ℝ} (hm : 0 < n Finset.univ) :
    CoversSupportReal (insert Finset.univ ℐ_models) (Pi.single 0 1) n := by
  rw [coversSupportReal_iff]
  intro i _
  exact ⟨Finset.univ, Finset.mem_insert_self _ _, hm, Finset.mem_univ i⟩

omit [NeZero k] in
private lemma infoMatrix_limiting_posDef (ℐ_models : Finset (Finset (Fin k)))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {n : Finset (Fin k) → ℝ}
    (hm : 0 < n Finset.univ) (hn_nn : ∀ I ∈ ℐ_models, 0 ≤ n I) :
    (infoMatrix (insert Finset.univ ℐ_models) S n).PosDef := by
  have hnn_all : ∀ I ∈ insert Finset.univ ℐ_models, 0 ≤ n I := by
    intro I hI
    rcases Finset.mem_insert.mp hI with rfl | hIm
    · exact hm.le
    · exact hn_nn I hIm
  have hcov_univ : (coordZeroPad S Finset.univ).hermitianPseudoInverse = S⁻¹ := by
    have hcz : coordZeroPad S Finset.univ = S := by
      ext i j
      simp [coordZeroPad_apply]
    rw [hcz, hermitianPseudoInverse_of_posDef hS]
  have hmain_pd : (n Finset.univ • (coordZeroPad S Finset.univ).hermitianPseudoInverse).PosDef := by
    rw [hcov_univ]
    exact hS.inv.smul hm
  have hrest_psd :
      (∑ I ∈ (insert Finset.univ ℐ_models).erase Finset.univ,
        n I • (coordZeroPad S I).hermitianPseudoInverse).PosSemidef := by
    refine posSemidef_sum _ fun I hI ↦ ?_
    have hIm := (Finset.mem_erase.mp hI).2
    exact (posSemidef_hermitianPseudoInverse (posSemidef_coordZeroPad hS.posSemidef I)).smul
      (hnn_all I hIm)
  have hsplit : infoMatrix (insert Finset.univ ℐ_models) S n =
      n Finset.univ • (coordZeroPad S Finset.univ).hermitianPseudoInverse +
        ∑ I ∈ (insert Finset.univ ℐ_models).erase Finset.univ,
          n I • (coordZeroPad S I).hermitianPseudoInverse := by
    rw [infoMatrix_def, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _)]
  rw [hsplit]
  exact hmain_pd.add_posSemidef hrest_psd

/-- Exact asymptotic lower bound (zero remainder) for `allocMinVar` on
`insert Finset.univ ℐ_models` when `n Finset.univ = m > 0` and `∀ I ∈ ℐ_models, 0 ∉ I`. -/
theorem allocMinVar_limiting_lower {ℐ_models : Finset (Finset (Fin k))}
    (hdisj : ∀ I ∈ ℐ_models, 0 ∉ I) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {m : ℝ} (hm : 0 < m) {n : Finset (Fin k) → ℝ} (hn_univ : n Finset.univ = m)
    (hn_nn : ∀ I ∈ ℐ_models, 0 ≤ n I) :
    S 0 0 / m - (1 / m ^ 2) * ∑ I ∈ ℐ_models, n I * modelCorrCoeff S I ≤
      allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n := by
  classical
  let ℐ := insert Finset.univ ℐ_models
  have huniv_not : Finset.univ ∉ ℐ_models := fun h ↦ hdisj Finset.univ h (Finset.mem_univ 0)
  have hnn_all : ∀ I ∈ ℐ, 0 ≤ n I := fun I hI ↦ by
    rcases Finset.mem_insert.mp hI with rfl | hIm
    · exact hn_univ.symm ▸ hm.le
    · exact hn_nn I hIm
  have hcov : CoversSupportReal ℐ (Pi.single 0 1) n :=
    coversSupportReal_limiting (hn_univ.symm ▸ hm)
  let lam := optWeights ℐ S (Pi.single 0 1) n
  have hsum_lam : ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), coordEmbed I (lam I) = Pi.single 0 1 :=
    sum_coordEmbed_optWeights hS hnn_all hcov
  have hvar_eq : allocMinVar ℐ S (Pi.single 0 1) n =
      ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I),
        (n I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) :=
    (sum_optWeights_quadForm_eq_allocMinVar hS hnn_all hcov).symm
  let F_mod := ℐ_models.filter (fun I ↦ 0 < n I)
  have hfilt_eq : ℐ.filter (fun I ↦ 0 < n I) = insert Finset.univ F_mod := by
    ext I
    simp only [ℐ, F_mod, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hIm, hp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hIm, hp⟩
    · rintro (rfl | ⟨hIm, hp⟩)
      · exact ⟨Or.inl rfl, hn_univ.symm ▸ hm⟩
      · exact ⟨Or.inr hIm, hp⟩
  have huniv_not_F : Finset.univ ∉ F_mod := fun h ↦
    huniv_not (Finset.mem_filter.mp h).1
  let w : Fin k → ℝ := ∑ I ∈ F_mod, coordEmbed I (lam I)
  have hlam_univ_embed : coordEmbed Finset.univ (lam Finset.univ) = Pi.single 0 1 - w := by
    have h1 := hsum_lam
    rw [hfilt_eq, Finset.sum_insert huniv_not_F] at h1
    exact eq_sub_of_add_eq h1
  have hvar_split : allocMinVar ℐ S (Pi.single 0 1) n =
      m⁻¹ * ((Pi.single 0 1 - w) ⬝ᵥ S *ᵥ (Pi.single 0 1 - w)) +
        ∑ I ∈ F_mod, (n I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) := by
    rw [hvar_eq, hfilt_eq, Finset.sum_insert huniv_not_F, hn_univ]
    congr 1
    rw [← dotProduct_coordEmbed_mulVec, hlam_univ_embed]
  have hw_psd : 0 ≤ w ⬝ᵥ S *ᵥ w := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg w
  have hcross_eq : (Pi.single (0 : Fin k) (1 : ℝ)) ⬝ᵥ S *ᵥ w =
      ∑ I ∈ F_mod, lam I ⬝ᵥ covVec S I := by
    simp only [w, mulVec_sum, dotProduct_sum]
    exact Finset.sum_congr rfl fun I _ ↦ dotProduct_single_mulVec_coordEmbed hS I (lam I)
  have hmain_ge : S 0 0 / m - (2 / m) * ∑ I ∈ F_mod, lam I ⬝ᵥ covVec S I ≤
      m⁻¹ * ((Pi.single 0 1 - w) ⬝ᵥ S *ᵥ (Pi.single 0 1 - w)) := by
    have hsym : w ⬝ᵥ S *ᵥ (Pi.single 0 1) = (Pi.single 0 1) ⬝ᵥ S *ᵥ w :=
      dotProduct_mulVec_comm_of_posDef hS _ _
    have h00 : (Pi.single (0 : Fin k) (1 : ℝ)) ⬝ᵥ S *ᵥ (Pi.single 0 1) = S 0 0 := by
      simp [mulVec_single]
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, h00, hsym, hcross_eq]
    have hmul_nn : 0 ≤ m⁻¹ * (w ⬝ᵥ S *ᵥ w) := mul_nonneg (inv_nonneg.mpr hm.le) hw_psd
    have hrew : m⁻¹ * (S 0 0 - ∑ I ∈ F_mod, lam I ⬝ᵥ covVec S I -
          (∑ I ∈ F_mod, lam I ⬝ᵥ covVec S I - w ⬝ᵥ S *ᵥ w)) =
        S 0 0 / m - (2 / m) * ∑ I ∈ F_mod, lam I ⬝ᵥ covVec S I + m⁻¹ * (w ⬝ᵥ S *ᵥ w) := by
      ring
    linarith
  have hterm_ge : ∀ I ∈ F_mod, -(n I / m ^ 2) * modelCorrCoeff S I ≤
      (n I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) -
        (2 / m) * (lam I ⬝ᵥ covVec S I) := by
    intro I hIf
    have hn_pos : 0 < n I := (Finset.mem_filter.mp hIf).2
    let M := principalSubmatrix S I
    have hM : M.PosDef := posDef_principalSubmatrix hS I
    have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
    let b : I → ℝ := (n I / m) • (M⁻¹ *ᵥ covVec S I)
    have hsq_nn : 0 ≤ (n I)⁻¹ * ((lam I - b) ⬝ᵥ M *ᵥ (lam I - b)) :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg _)
    have hMinv_M : M *ᵥ (M⁻¹ *ᵥ covVec S I) = covVec S I := by
      rw [mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]
    have hlam_b : lam I ⬝ᵥ M *ᵥ b = (n I / m) * (lam I ⬝ᵥ covVec S I) := by
      simp only [b, mulVec_smul, dotProduct_smul, smul_eq_mul, hMinv_M]
    have hb_lam : b ⬝ᵥ M *ᵥ lam I = (n I / m) * (lam I ⬝ᵥ covVec S I) := by
      rw [dotProduct_mulVec_comm_of_posDef hM, hlam_b]
    have hb_b : b ⬝ᵥ M *ᵥ b = (n I / m) ^ 2 * modelCorrCoeff S I := by
      simp only [b, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hMinv_M,
        modelCorrCoeff_def]
      rw [dotProduct_comm _ (covVec S I)]
      ring
    have hexp : (n I)⁻¹ * ((lam I - b) ⬝ᵥ M *ᵥ (lam I - b)) =
        (n I)⁻¹ * (lam I ⬝ᵥ M *ᵥ lam I) - (2 / m) * (lam I ⬝ᵥ covVec S I) +
          (n I / m ^ 2) * modelCorrCoeff S I := by
      simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hlam_b, hb_lam, hb_b]
      field_simp [hn_pos.ne', hm.ne']
      ring
    linarith
  have hsum_ge : -(1 / m ^ 2) * ∑ I ∈ F_mod, n I * modelCorrCoeff S I ≤
      (∑ I ∈ F_mod, (n I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) -
        (2 / m) * ∑ I ∈ F_mod, lam I ⬝ᵥ covVec S I := by
    calc -(1 / m ^ 2) * ∑ I ∈ F_mod, n I * modelCorrCoeff S I
        = ∑ I ∈ F_mod, -(n I / m ^ 2) * modelCorrCoeff S I := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I _ ↦ by ring
      _ ≤ ∑ I ∈ F_mod, ((n I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) -
            (2 / m) * (lam I ⬝ᵥ covVec S I)) := Finset.sum_le_sum hterm_ge
      _ = (∑ I ∈ F_mod, (n I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) -
            (2 / m) * ∑ I ∈ F_mod, lam I ⬝ᵥ covVec S I := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hF_mod_sum : ∑ I ∈ F_mod, n I * modelCorrCoeff S I =
      ∑ I ∈ ℐ_models, n I * modelCorrCoeff S I := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I hIm hnot ↦ ?_
    have hn0 : n I = 0 := le_antisymm
      (not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hIm, hp⟩)) (hn_nn I hIm)
    rw [hn0, zero_mul]
  rw [← hF_mod_sum]
  linarith

/-- Explicit quadratic-form upper bound for `allocMinVar` on `insert Finset.univ ℐ_models`. -/
theorem allocMinVar_limiting_upper_explicit {ℐ_models : Finset (Finset (Fin k))}
    (hdisj : ∀ I ∈ ℐ_models, 0 ∉ I) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {m : ℝ} (hm : 0 < m) {n : Finset (Fin k) → ℝ} (hn_univ : n Finset.univ = m)
    (hn_nn : ∀ I ∈ ℐ_models, 0 ≤ n I) :
    let v_n : Fin k → ℝ :=
      ∑ I ∈ ℐ_models, n I • coordEmbed I ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I)
    allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n ≤
      S 0 0 / m - (1 / m ^ 2) * ∑ I ∈ ℐ_models, n I * modelCorrCoeff S I +
        (1 / m ^ 3) * (v_n ⬝ᵥ S *ᵥ v_n) := by
  classical
  intro v_n
  let ℐ := insert Finset.univ ℐ_models
  have huniv_not : Finset.univ ∉ ℐ_models := fun h ↦ hdisj Finset.univ h (Finset.mem_univ 0)
  have hnn_all : ∀ I ∈ ℐ, 0 ≤ n I := fun I hI ↦ by
    rcases Finset.mem_insert.mp hI with rfl | hIm
    · exact hn_univ.symm ▸ hm.le
    · exact hn_nn I hIm
  let w : Fin k → ℝ := m⁻¹ • v_n
  let lam : ∀ I : Finset (Fin k), I → ℝ := fun I ↦
    if hI : I = Finset.univ then hI ▸ coordProjVec Finset.univ (Pi.single 0 1 - w)
    else (n I / m) • ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I)
  have hlam_not_univ : ∀ I ∈ ℐ_models,
      lam I = (n I / m) • ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I) := fun I hIm ↦ by
    have hne : I ≠ Finset.univ := fun h ↦ huniv_not (h ▸ hIm)
    dsimp only [lam]
    split_ifs with h
    · exact (hne h).elim
    · rfl
  have hlam_univ : lam Finset.univ = coordProjVec Finset.univ (Pi.single 0 1 - w) := by
    dsimp only [lam]
    split_ifs with h
    · simp
    · exact (h rfl).elim
  have hsum_models : ∑ I ∈ ℐ_models, coordEmbed I (lam I) = w := by
    calc ∑ I ∈ ℐ_models, coordEmbed I (lam I)
        = ∑ I ∈ ℐ_models,
            coordEmbed I ((n I / m) • ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I)) :=
          Finset.sum_congr rfl fun I hIm ↦ by rw [hlam_not_univ I hIm]
      _ = ∑ I ∈ ℐ_models,
            m⁻¹ • (n I • coordEmbed I ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I)) :=
          Finset.sum_congr rfl fun I _ ↦ by
            rw [coordEmbed_smul, div_eq_inv_mul, ← smul_smul]
      _ = m⁻¹ • v_n := (Finset.smul_sum).symm
  let F_mod := ℐ_models.filter (fun I ↦ 0 < n I)
  have hfilt_eq : ℐ.filter (fun I ↦ 0 < n I) = insert Finset.univ F_mod := by
    ext I
    simp only [ℐ, F_mod, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hIm, hp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hIm, hp⟩
    · rintro (rfl | ⟨hIm, hp⟩)
      · exact ⟨Or.inl rfl, hn_univ.symm ▸ hm⟩
      · exact ⟨Or.inr hIm, hp⟩
  have huniv_not_F : Finset.univ ∉ F_mod := fun h ↦
    huniv_not (Finset.mem_filter.mp h).1
  have hsum_F : ∑ I ∈ F_mod, coordEmbed I (lam I) = w := by
    rw [← hsum_models]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I hIm hnot ↦ ?_
    have hn0 : n I = 0 := le_antisymm
      (not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hIm, hp⟩)) (hn_nn I hIm)
    rw [hlam_not_univ I hIm, hn0, zero_div, zero_smul]
    ext i; by_cases hi : i ∈ I
    · rw [coordEmbed_apply_of_mem _ hi]; rfl
    · exact coordEmbed_apply_of_notMem _ hi
  have hlam_sum : ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), coordEmbed I (lam I) = Pi.single 0 1 := by
    rw [hfilt_eq, Finset.sum_insert huniv_not_F, hlam_univ, coordEmbed_finsetUniv_coordProjVec,
      hsum_F, sub_add_cancel]
  have hdec := sum_quadForm_eq_allocMinVar_add hS hnn_all hlam_sum
  have hnn_rem : 0 ≤ ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), (n I)⁻¹ *
      ((lam I - optWeights ℐ S (Pi.single 0 1) n I) ⬝ᵥ principalSubmatrix S I *ᵥ
        (lam I - optWeights ℐ S (Pi.single 0 1) n I)) :=
    Finset.sum_nonneg fun I hI ↦ mul_nonneg (inv_nonneg.mpr (Finset.mem_filter.mp hI).2.le)
      ((posSemidef_principalSubmatrix hS.posSemidef I).dotProduct_mulVec_nonneg _)
  have hvar_le : allocMinVar ℐ S (Pi.single 0 1) n ≤
      ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), (n I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) := by
    linarith
  have hquad_models : ∀ I ∈ ℐ_models,
      lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I = (n I / m) ^ 2 * modelCorrCoeff S I := by
    intro I hIm
    have hM := posDef_principalSubmatrix hS I
    have hdet : IsUnit (principalSubmatrix S I).det :=
      (principalSubmatrix S I).isUnit_iff_isUnit_det.mp hM.isUnit
    have hMinv_M : principalSubmatrix S I *ᵥ ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I) =
        covVec S I := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [hlam_not_univ I hIm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hMinv_M,
      dotProduct_comm _ (covVec S I), modelCorrCoeff_def]
    ring
  have hsum_quad_models :
      ∑ I ∈ F_mod, (n I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) =
        (1 / m ^ 2) * ∑ I ∈ ℐ_models, n I * modelCorrCoeff S I := by
    have hsub : ∑ I ∈ F_mod, (n I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) =
        ∑ I ∈ F_mod, (1 / m ^ 2) * (n I * modelCorrCoeff S I) := by
      refine Finset.sum_congr rfl fun I hIf ↦ ?_
      obtain ⟨hIm, hn_pos⟩ := Finset.mem_filter.mp hIf
      rw [hquad_models I hIm]
      field_simp [hn_pos.ne', hm.ne']
    rw [hsub, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I hIm hnot ↦ ?_
    have hn0 : n I = 0 := le_antisymm
      (not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hIm, hp⟩)) (hn_nn I hIm)
    rw [hn0, zero_mul]
  have hcross_w : (Pi.single (0 : Fin k) (1 : ℝ)) ⬝ᵥ S *ᵥ w =
      (1 / m) * ∑ I ∈ ℐ_models, n I * modelCorrCoeff S I := by
    have hdot_term : ∀ I : Finset (Fin k),
        n I * ((Pi.single (0 : Fin k) (1 : ℝ)) ⬝ᵥ
            S *ᵥ coordEmbed I ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I)) =
          n I * modelCorrCoeff S I := fun I ↦ by
      rw [dotProduct_single_mulVec_coordEmbed hS, dotProduct_comm _ (covVec S I),
        modelCorrCoeff_def]
    simp only [w, v_n, mulVec_smul, dotProduct_smul, smul_eq_mul, mulVec_sum, dotProduct_sum]
    rw [one_div]
    congr 1
    exact Finset.sum_congr rfl fun I _ ↦ hdot_term I
  have hmain_quad : (n Finset.univ)⁻¹ *
      (lam Finset.univ ⬝ᵥ principalSubmatrix S Finset.univ *ᵥ lam Finset.univ) =
      S 0 0 / m - (2 / m ^ 2) * ∑ I ∈ ℐ_models, n I * modelCorrCoeff S I +
        (1 / m ^ 3) * (v_n ⬝ᵥ S *ᵥ v_n) := by
    rw [hn_univ, hlam_univ, ← dotProduct_coordEmbed_mulVec, coordEmbed_finsetUniv_coordProjVec]
    have h00 : (Pi.single (0 : Fin k) (1 : ℝ)) ⬝ᵥ S *ᵥ (Pi.single 0 1) = S 0 0 := by
      simp [mulVec_single]
    have hsym : w ⬝ᵥ S *ᵥ (Pi.single 0 1) = (Pi.single 0 1) ⬝ᵥ S *ᵥ w :=
      dotProduct_mulVec_comm_of_posDef hS _ _
    have hw_quad : w ⬝ᵥ S *ᵥ w = (1 / m ^ 2) * (v_n ⬝ᵥ S *ᵥ v_n) := by
      simp only [w, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, h00, hsym, hcross_w, hw_quad]
    ring
  rw [hfilt_eq, Finset.sum_insert huniv_not_F, hmain_quad, hsum_quad_models] at hvar_le
  exact hvar_le.trans_eq (by ring)

/-- Uniform `O(1 / m ^ 3)` variance upper bound over all budget-feasible allocations on
`ℐ_models` with `n Finset.univ = m`. -/
theorem exists_limiting_upper_const (ℐ_models : Finset (Finset (Fin k)))
    (hdisj : ∀ I ∈ ℐ_models, 0 ∉ I) {c : Finset (Fin k) → ℝ}
    (hc : ∀ I ∈ ℐ_models, 0 < c I) {B : ℝ} (hB : 0 ≤ B)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℝ}, 0 < m → ∀ {n : Finset (Fin k) → ℝ},
      n Finset.univ = m → (∀ I ∈ ℐ_models, 0 ≤ n I) → (∑ I ∈ ℐ_models, c I * n I ≤ B) →
        allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n ≤
          S 0 0 / m - (1 / m ^ 2) * ∑ I ∈ ℐ_models, n I * modelCorrCoeff S I + C / m ^ 3 := by
  let M_vec : ℝ := ∑ I ∈ ℐ_models,
    (B / c I) * ∑ j : I, |((principalSubmatrix S I)⁻¹ *ᵥ covVec S I) j|
  let C : ℝ := (∑ i : Fin k, ∑ j : Fin k, |S i j|) * M_vec ^ 2
  have hM_nn : 0 ≤ M_vec := Finset.sum_nonneg fun I hI ↦ mul_nonneg
    (div_nonneg hB (hc I hI).le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hC_nn : 0 ≤ C := mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg M_vec)
  refine ⟨C, hC_nn, fun {m} hm {n} hn_univ hn_nn hn_bud ↦ ?_⟩
  have hup := allocMinVar_limiting_upper_explicit hdisj hS hm hn_univ hn_nn
  dsimp only at hup
  set v_n : Fin k → ℝ :=
    ∑ I ∈ ℐ_models, n I • coordEmbed I ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I)
  have hn_le : ∀ I ∈ ℐ_models, n I ≤ B / c I := fun I hI ↦ by
    have hci : c I * n I ≤ B := by
      calc c I * n I ≤ ∑ J ∈ ℐ_models, c J * n J :=
            Finset.single_le_sum (fun J hJ ↦ mul_nonneg (hc J hJ).le (hn_nn J hJ)) hI
        _ ≤ B := hn_bud
    exact (le_div_iff₀ (hc I hI)).mpr (mul_comm (n I) (c I) ▸ hci)
  have hv_abs : ∀ i : Fin k, |v_n i| ≤ M_vec := fun i ↦ by
    have hsum_abs : |v_n i| ≤ ∑ I ∈ ℐ_models,
        |n I * coordEmbed I ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I) i| := by
      rw [show v_n i = ∑ I ∈ ℐ_models,
          n I * coordEmbed I ((principalSubmatrix S I)⁻¹ *ᵥ covVec S I) i by
        simp [v_n, Finset.sum_apply]]
      exact Finset.abs_sum_le_sum_abs _ _
    refine hsum_abs.trans (Finset.sum_le_sum fun I hI ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hn_nn I hI)]
    refine mul_le_mul (hn_le I hI) ?_ (abs_nonneg _) (div_nonneg hB (hc I hI).le)
    by_cases hiI : i ∈ I
    · rw [coordEmbed_apply_of_mem _ hiI]
      exact Finset.single_le_sum
        (f := fun j : I ↦ |((principalSubmatrix S I)⁻¹ *ᵥ covVec S I) j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨i, hiI⟩ : I))
    · rw [coordEmbed_apply_of_notMem _ hiI, abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hv_quad_le : v_n ⬝ᵥ S *ᵥ v_n ≤ C := by
    calc v_n ⬝ᵥ S *ᵥ v_n
        = ∑ i : Fin k, ∑ j : Fin k, v_n i * (S i j * v_n j) := by
            simp only [dotProduct, mulVec, Finset.mul_sum]
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, |v_n i * (S i j * v_n j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, |S i j| * M_vec ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, show |v_n i| * (|S i j| * |v_n j|) =
                |S i j| * (|v_n i| * |v_n j|) by ring]
            have hmul : |v_n i| * |v_n j| ≤ M_vec ^ 2 := by
              simpa only [sq] using mul_le_mul (hv_abs i) (hv_abs j) (abs_nonneg _) hM_nn
            exact mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
      _ = C := by
            dsimp only [C]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
  have hm3 : 0 < m ^ 3 := pow_pos hm 3
  have hrem : (1 / m ^ 3) * (v_n ⬝ᵥ S *ᵥ v_n) ≤ C / m ^ 3 := by
    rw [one_div, div_eq_mul_inv, mul_comm C]
    exact mul_le_mul_of_nonneg_left hv_quad_le (inv_nonneg.mpr hm3.le)
  linarith [hup, hrem]

end AsymptoticExpansion

/-! ### 3. Limiting optimal allocation convergence and Erratum 2 -/

section LimitingConvergence

variable {k : ℕ} [NeZero k]

/-- Continuous feasible set for the large-unlabeled limiting regime with `n Finset.univ = m`. -/
def limitingFeasibleSet (ℐ_models : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (B m : ℝ) : Set (Finset (Fin k) → ℝ) :=
  {n | n Finset.univ = m ∧ (∀ I ∈ ℐ_models, 0 ≤ n I) ∧
    (∑ I ∈ ℐ_models, c I * n I ≤ B) ∧ (∀ I ∉ insert Finset.univ ℐ_models, n I = 0)}

omit [NeZero k] in
/-- Definitional expansion of `limitingFeasibleSet`. -/
theorem limitingFeasibleSet_def (ℐ_models : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (B m : ℝ) :
    limitingFeasibleSet ℐ_models c B m =
      {n | n Finset.univ = m ∧ (∀ I ∈ ℐ_models, 0 ≤ n I) ∧
        (∑ I ∈ ℐ_models, c I * n I ≤ B) ∧ (∀ I ∉ insert Finset.univ ℐ_models, n I = 0)} := by
  rfl

omit [NeZero k] in
/-- Membership characterization for `limitingFeasibleSet`. -/
@[grind =]
theorem mem_limitingFeasibleSet_iff {ℐ_models : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → ℝ} {B m : ℝ} {n : Finset (Fin k) → ℝ} :
    n ∈ limitingFeasibleSet ℐ_models c B m ↔
      n Finset.univ = m ∧ (∀ I ∈ ℐ_models, 0 ≤ n I) ∧
        (∑ I ∈ ℐ_models, c I * n I ≤ B) ∧ (∀ I ∉ insert Finset.univ ℐ_models, n I = 0) :=
  Iff.rfl

/-- Set of optimal continuous allocations in `limitingFeasibleSet ℐ_models c B m`. -/
noncomputable def limitingMinSet (ℐ_models : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → ℝ) (B m : ℝ) (S : Matrix (Fin k) (Fin k) ℝ) :
    Set (Finset (Fin k) → ℝ) :=
  {n ∈ limitingFeasibleSet ℐ_models c B m |
    IsMinOn (fun n' ↦ allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n')
      (limitingFeasibleSet ℐ_models c B m) n}

/-- Definitional expansion of `limitingMinSet`. -/
theorem limitingMinSet_def (ℐ_models : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (B m : ℝ) (S : Matrix (Fin k) (Fin k) ℝ) :
    limitingMinSet ℐ_models c B m S =
      {n ∈ limitingFeasibleSet ℐ_models c B m |
        IsMinOn (fun n' ↦ allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n')
          (limitingFeasibleSet ℐ_models c B m) n} := by
  rfl

/-- Membership characterization for `limitingMinSet`. -/
@[grind =]
theorem mem_limitingMinSet_iff {ℐ_models : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → ℝ} {B m : ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    {n : Finset (Fin k) → ℝ} :
    n ∈ limitingMinSet ℐ_models c B m S ↔
      n ∈ limitingFeasibleSet ℐ_models c B m ∧
        IsMinOn (fun n' ↦ allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n')
          (limitingFeasibleSet ℐ_models c B m) n :=
  Iff.rfl

/-- Attainment of `limitingMinSet` whenever `0 < m`, `0 ≤ B`, `∀ I ∈ ℐ_models, 0 ∉ I`,
`∀ I ∈ ℐ_models, 0 < c I`, and `S.PosDef`. -/
theorem limitingMinSet_nonempty (ℐ_models : Finset (Finset (Fin k)))
    (hdisj : ∀ I ∈ ℐ_models, 0 ∉ I) {c : Finset (Fin k) → ℝ} (hc : ∀ I ∈ ℐ_models, 0 < c I)
    {B : ℝ} (hB : 0 ≤ B) {m : ℝ} (hm : 0 < m) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    (limitingMinSet ℐ_models c B m S).Nonempty := by
  let box : Set (Finset (Fin k) → ℝ) :=
    Set.pi Set.univ fun I ↦
      Set.Icc (0 : ℝ) (if I = Finset.univ then m else if I ∈ ℐ_models then B / c I else 0)
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : limitingFeasibleSet ℐ_models c B m ⊆ box := by
    intro n hn I _
    rw [mem_limitingFeasibleSet_iff] at hn
    dsimp only [box, Set.mem_Icc]
    split_ifs with hIu hIm
    · rw [hIu, hn.1]
      exact ⟨hm.le, le_rfl⟩
    · refine ⟨hn.2.1 I hIm, (le_div_iff₀ (hc I hIm)).mpr ?_⟩
      calc n I * c I = c I * n I := mul_comm _ _
        _ ≤ ∑ J ∈ ℐ_models, c J * n J :=
            Finset.single_le_sum (fun J hJ ↦ mul_nonneg (hc J hJ).le (hn.2.1 J hJ)) hIm
        _ ≤ B := hn.2.2.1
    · have hnot : I ∉ insert Finset.univ ℐ_models := by
        simp [Finset.mem_insert, hIu, hIm]
      rw [hn.2.2.2 I hnot]
      exact ⟨le_rfl, le_rfl⟩
  have hclosed : IsClosed (limitingFeasibleSet ℐ_models c B m) := by
    have hset : limitingFeasibleSet ℐ_models c B m =
        {n | n Finset.univ = m} ∩
          (⋂ I ∈ ℐ_models, {n | 0 ≤ n I}) ∩
          {n | ∑ I ∈ ℐ_models, c I * n I ≤ B} ∩
          (⋂ I, ⋂ (_ : I ∉ insert Finset.univ ℐ_models), {n | n I = 0}) := by
      ext n
      simp only [mem_limitingFeasibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, and_assoc]
    rw [hset]
    refine (((isClosed_eq (continuous_apply Finset.univ) continuous_const).inter
      (isClosed_biInter fun I _ ↦ isClosed_le continuous_const (continuous_apply I))).inter
      (isClosed_le (continuous_finsetSum _ fun I _ ↦
        continuous_const.mul (continuous_apply I)) continuous_const)).inter
      (isClosed_iInter fun I ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply I) continuous_const)
  have hcomp : IsCompact (limitingFeasibleSet ℐ_models c B m) :=
    hbox_comp.of_isClosed_subset hclosed hsub
  have huniv_not : Finset.univ ∉ ℐ_models := fun h ↦ hdisj Finset.univ h (Finset.mem_univ 0)
  have hne : (limitingFeasibleSet ℐ_models c B m).Nonempty := by
    let n₀ : Finset (Fin k) → ℝ := fun I ↦ if I = Finset.univ then m else 0
    refine ⟨n₀, ?_⟩
    rw [mem_limitingFeasibleSet_iff]
    refine ⟨by simp [n₀], fun I hIm ↦ ?_, ?_, fun I hnot ↦ ?_⟩
    · have hne_u : I ≠ Finset.univ := fun h ↦ huniv_not (h ▸ hIm)
      simp [n₀, hne_u]
    · have hsum0 : ∑ I ∈ ℐ_models, c I * n₀ I = 0 := Finset.sum_eq_zero fun I hIm ↦ by
        have hne_u : I ≠ Finset.univ := fun h ↦ huniv_not (h ▸ hIm)
        simp [n₀, hne_u]
      linarith
    · have hne_u : I ≠ Finset.univ := fun h ↦ hnot (by simp [h])
      simp [n₀, hne_u]
  have hcont : ContinuousOn
      (fun n' ↦ allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n')
      (limitingFeasibleSet ℐ_models c B m) := by
    have hcont_prod := continuousOn_allocMinVar_nonneg (insert Finset.univ ℐ_models)
      (Pi.single (0 : Fin k) (1 : ℝ))
    refine hcont_prod.comp (continuous_id.prodMk continuous_const).continuousOn fun n hn ↦ ?_
    rw [mem_limitingFeasibleSet_iff] at hn
    have hnu_pos : 0 < n Finset.univ := by rw [hn.1]; exact hm
    refine ⟨⟨fun I hI ↦ ?_, coversSupportReal_limiting hnu_pos⟩, hS⟩
    rcases Finset.mem_insert.mp hI with rfl | hIm
    · exact hnu_pos.le
    · exact hn.2.1 I hIm
  obtain ⟨n_star, hn_mem, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨n_star, mem_limitingMinSet_iff.mpr ⟨hn_mem, hmin⟩⟩

/-- Limiting regime convergence: if `I_star ∈ ℐ_models` uniquely
*maximizes* `modelCorrCostRatio S c` over `ℐ_models` with `0 < modelCorrCostRatio S c I_star`,
then any family of minimizers `n_opt x ∈ limitingMinSet ℐ_models c B (m x) S` with
`Tendsto m l atTop` satisfies `n_opt x I → if I = I_star then B / c I_star else 0` for every
`I ∈ ℐ_models`. -/
theorem tendsto_limiting_regime_opt_alloc {ι : Type*} {l : Filter ι}
    {ℐ_models : Finset (Finset (Fin k))} (hdisj : ∀ I ∈ ℐ_models, 0 ∉ I)
    {c : Finset (Fin k) → ℝ} (hc : ∀ I ∈ ℐ_models, 0 < c I) {B : ℝ} (hB : 0 < B)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {I_star : Finset (Fin k)}
    (hI_star : I_star ∈ ℐ_models)
    (huniq : ∀ I ∈ ℐ_models, I ≠ I_star →
      modelCorrCostRatio S c I < modelCorrCostRatio S c I_star)
    (hpos : 0 < modelCorrCostRatio S c I_star) {m : ι → ℝ} (hm_lim : Tendsto m l atTop)
    {n_opt : ι → Finset (Fin k) → ℝ}
    (hmin : ∀ᶠ x in l, n_opt x ∈ limitingMinSet ℐ_models c B (m x) S) :
    ∀ I ∈ ℐ_models,
      Tendsto (fun x ↦ n_opt x I) l (𝓝 (if I = I_star then B / c I_star else 0)) := by
  classical
  let α := modelCorrCostRatio S c
  have huniv_not : Finset.univ ∉ ℐ_models := fun h ↦ hdisj Finset.univ h (Finset.mem_univ 0)
  obtain ⟨C, _, hC_up⟩ := exists_limiting_upper_const ℐ_models hdisj hc hB.le hS
  let n_star : Finset (Fin k) → ℝ := fun I ↦ if I = I_star then B / c I_star else 0
  let n_star_m : ℝ → Finset (Fin k) → ℝ := fun r I ↦ if I = Finset.univ then r else n_star I
  have hn_star_feas : ∀ r : ℝ, n_star_m r ∈ limitingFeasibleSet ℐ_models c B r := by
    intro r
    rw [mem_limitingFeasibleSet_iff]
    refine ⟨by simp [n_star_m], fun I hIm ↦ ?_, ?_, fun I hnot ↦ ?_⟩
    · have hne_u : I ≠ Finset.univ := fun h ↦ huniv_not (h ▸ hIm)
      dsimp [n_star_m, n_star]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne_u h).elim]
      split_ifs with h
      · exact div_nonneg hB.le (hc I_star hI_star).le
      · exact le_rfl
    · have hsum : ∑ I ∈ ℐ_models, c I * n_star_m r I = B := by
        rw [Finset.sum_eq_single I_star]
        · have hne_u : I_star ≠ Finset.univ := fun h ↦ huniv_not (h ▸ hI_star)
          dsimp [n_star_m, n_star]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne_u h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          exact mul_div_cancel₀ B (hc I_star hI_star).ne'
        · intro I hIm hne
          have hne_u : I ≠ Finset.univ := fun h ↦ huniv_not (h ▸ hIm)
          dsimp [n_star_m, n_star]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne_u h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
        · intro hno; exact (hno hI_star).elim
      exact hsum.le
    · have hne_u : I ≠ Finset.univ := fun h ↦ hnot (by simp [h])
      have hne_s : I ≠ I_star := fun h ↦ hnot (by simp [h, hI_star])
      simp [n_star_m, n_star, hne_u, hne_s]
  have hn_star_sum_corr : ∀ r : ℝ,
      ∑ I ∈ ℐ_models, n_star_m r I * modelCorrCoeff S I = B * α I_star := by
    intro r
    rw [Finset.sum_eq_single I_star]
    · have hne_u : I_star ≠ Finset.univ := fun h ↦ huniv_not (h ▸ hI_star)
      dsimp [n_star_m, n_star]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne_u h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      simp only [α, modelCorrCostRatio_def]
      ring
    · intro I hIm hne
      have hne_u : I ≠ Finset.univ := fun h ↦ huniv_not (h ▸ hIm)
      dsimp [n_star_m, n_star]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne_u h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul]
    · intro hno; exact (hno hI_star).elim
  have hkey : ∀ᶠ x in l,
      (B - ∑ I ∈ ℐ_models, c I * n_opt x I) * α I_star +
        ∑ I ∈ ℐ_models, (c I * n_opt x I) * (α I_star - α I) ≤ C / m x := by
    have hm_pos : ∀ᶠ x in l, 0 < m x := hm_lim.eventually (eventually_gt_atTop 0)
    filter_upwards [hmin, hm_pos] with x hx_min hx_pos
    rw [mem_limitingMinSet_iff, mem_limitingFeasibleSet_iff] at hx_min
    have hlow := allocMinVar_limiting_lower hdisj hS hx_pos hx_min.1.1 hx_min.1.2.1
    have hopt : allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) (n_opt x) ≤
        allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) (n_star_m (m x)) :=
      hx_min.2 (hn_star_feas (m x))
    have hfeas_star := (mem_limitingFeasibleSet_iff.mp (hn_star_feas (m x)))
    have hup := hC_up hx_pos hfeas_star.1 hfeas_star.2.1 hfeas_star.2.2.1
    rw [hn_star_sum_corr] at hup
    have hdiff : (1 / (m x) ^ 2) * (B * α I_star - ∑ I ∈ ℐ_models, n_opt x I * modelCorrCoeff S I) ≤
        C / (m x) ^ 3 := by
      rw [mul_sub]
      linarith
    have hm2_pos : 0 < (m x) ^ 2 := sq_pos_of_pos hx_pos
    have hmul : B * α I_star - ∑ I ∈ ℐ_models, n_opt x I * modelCorrCoeff S I ≤ C / m x := by
      have h1 := mul_le_mul_of_nonneg_left hdiff hm2_pos.le
      have hLHS : (m x) ^ 2 * ((1 / (m x) ^ 2) *
          (B * α I_star - ∑ I ∈ ℐ_models, n_opt x I * modelCorrCoeff S I)) =
          B * α I_star - ∑ I ∈ ℐ_models, n_opt x I * modelCorrCoeff S I := by
        field_simp [hm2_pos.ne']
      have hRHS : (m x) ^ 2 * (C / (m x) ^ 3) = C / m x := by
        field_simp [hx_pos.ne']
      rwa [hLHS, hRHS] at h1
    have hid : (B - ∑ I ∈ ℐ_models, c I * n_opt x I) * α I_star +
        ∑ I ∈ ℐ_models, (c I * n_opt x I) * (α I_star - α I) =
        B * α I_star - ∑ I ∈ ℐ_models, n_opt x I * modelCorrCoeff S I := by
      have hsum_split : ∑ I ∈ ℐ_models, (c I * n_opt x I) * (α I_star - α I) =
          (∑ I ∈ ℐ_models, c I * n_opt x I) * α I_star -
            ∑ I ∈ ℐ_models, n_opt x I * modelCorrCoeff S I := by
        calc ∑ I ∈ ℐ_models, (c I * n_opt x I) * (α I_star - α I)
            = ∑ I ∈ ℐ_models, ((c I * n_opt x I) * α I_star - n_opt x I * modelCorrCoeff S I) := by
              refine Finset.sum_congr rfl fun I hIm ↦ ?_
              have hcI := (hc I hIm).ne'
              simp only [α, modelCorrCostRatio_def]
              field_simp [hcI]
          _ = (∑ I ∈ ℐ_models, (c I * n_opt x I) * α I_star) -
                ∑ I ∈ ℐ_models, n_opt x I * modelCorrCoeff S I := Finset.sum_sub_distrib _ _
          _ = (∑ I ∈ ℐ_models, c I * n_opt x I) * α I_star -
                ∑ I ∈ ℐ_models, n_opt x I * modelCorrCoeff S I := by rw [← Finset.sum_mul]
      rw [hsum_split]
      ring
    linarith
  have hterm_nn : ∀ᶠ x in l, ∀ I ∈ ℐ_models, 0 ≤ (c I * n_opt x I) * (α I_star - α I) := by
    filter_upwards [hmin] with x hx_min
    intro I hIm
    have hnn := (mem_limitingFeasibleSet_iff.mp (mem_limitingMinSet_iff.mp hx_min).1).2.1 I hIm
    have hdiff : 0 ≤ α I_star - α I := by
      rcases eq_or_ne I I_star with rfl | hne
      · simp
      · exact (sub_pos.mpr (huniq I hIm hne)).le
    exact mul_nonneg (mul_nonneg (hc I hIm).le hnn) hdiff
  have hbud_nn : ∀ᶠ x in l, 0 ≤ (B - ∑ I ∈ ℐ_models, c I * n_opt x I) * α I_star := by
    filter_upwards [hmin] with x hx_min
    have hbud := (mem_limitingFeasibleSet_iff.mp (mem_limitingMinSet_iff.mp hx_min).1).2.2.1
    exact mul_nonneg (sub_nonneg.mpr hbud) hpos.le
  have hinv_lim : Tendsto (fun x ↦ C / m x) l (𝓝 0) := by
    have hinv : Tendsto (fun x ↦ (m x)⁻¹) l (𝓝 0) :=
      hm_lim.inv_tendsto_atTop.congr (fun _ ↦ Pi.inv_apply _ _)
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
  have hne_lim : ∀ I ∈ ℐ_models, I ≠ I_star → Tendsto (fun x ↦ n_opt x I) l (𝓝 0) := by
    intro I hIm hne
    have hgap : 0 < c I * (α I_star - α I) := mul_pos (hc I hIm) (sub_pos.mpr (huniq I hIm hne))
    have hbd_le : ∀ᶠ x in l, n_opt x I ≤ (C / m x) / (c I * (α I_star - α I)) := by
      filter_upwards [hkey, hterm_nn, hbud_nn] with x hx_key hx_term hx_bud
      have hsingle : (c I * n_opt x I) * (α I_star - α I) ≤
          ∑ J ∈ ℐ_models, (c J * n_opt x J) * (α I_star - α J) :=
        Finset.single_le_sum (fun J hJm ↦ hx_term J hJm) hIm
      have hprod : n_opt x I * (c I * (α I_star - α I)) ≤ C / m x := by linarith
      exact (le_div_iff₀ hgap).mpr hprod
    have hbd_nn : ∀ᶠ x in l, 0 ≤ n_opt x I := by
      filter_upwards [hmin] with x hx_min
      exact (mem_limitingFeasibleSet_iff.mp (mem_limitingMinSet_iff.mp hx_min).1).2.1 I hIm
    have hup_lim : Tendsto (fun x ↦ (C / m x) / (c I * (α I_star - α I))) l (𝓝 0) := by
      simpa only [zero_div] using hinv_lim.div_const (c I * (α I_star - α I))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim hbd_nn hbd_le
  have hbud_gap : Tendsto (fun x ↦ B - ∑ I ∈ ℐ_models, c I * n_opt x I) l (𝓝 0) := by
    have hbd_le : ∀ᶠ x in l, B - ∑ I ∈ ℐ_models, c I * n_opt x I ≤ (C / m x) / α I_star := by
      filter_upwards [hkey, hterm_nn] with x hx_key hx_term
      have hsum_nn : 0 ≤ ∑ I ∈ ℐ_models, (c I * n_opt x I) * (α I_star - α I) :=
        Finset.sum_nonneg fun I hIm ↦ hx_term I hIm
      exact (le_div_iff₀ hpos).mpr (by linarith)
    have hbd_nn : ∀ᶠ x in l, 0 ≤ B - ∑ I ∈ ℐ_models, c I * n_opt x I := by
      filter_upwards [hmin] with x hx_min
      exact sub_nonneg.mpr
        (mem_limitingFeasibleSet_iff.mp (mem_limitingMinSet_iff.mp hx_min).1).2.2.1
    have hup_lim : Tendsto (fun x ↦ (C / m x) / α I_star) l (𝓝 0) := by
      simpa only [zero_div] using hinv_lim.div_const (α I_star)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim hbd_nn hbd_le
  have hsum_lim : Tendsto (fun x ↦ ∑ I ∈ ℐ_models, c I * n_opt x I) l (𝓝 B) := by
    have h := tendsto_const_nhds (x := B) |>.sub hbud_gap
    simpa only [sub_sub_cancel, sub_zero] using h
  have hrest_lim : Tendsto (fun x ↦ ∑ I ∈ ℐ_models.erase I_star, c I * n_opt x I) l (𝓝 0) := by
    have h0 : ∑ _I ∈ ℐ_models.erase I_star, (0 : ℝ) = 0 := Finset.sum_const_zero
    rw [← h0]
    refine tendsto_finsetSum _ fun I hIe ↦ ?_
    have hIm := (Finset.mem_erase.mp hIe).2
    have hne := (Finset.mem_erase.mp hIe).1
    simpa only [mul_zero] using tendsto_const_nhds.mul (hne_lim I hIm hne)
  have hstar_lim : Tendsto (fun x ↦ n_opt x I_star) l (𝓝 (B / c I_star)) := by
    have hmul_eq : ∀ x, c I_star * n_opt x I_star =
        (∑ I ∈ ℐ_models, c I * n_opt x I) - ∑ I ∈ ℐ_models.erase I_star, c I * n_opt x I := by
      intro x
      rw [← Finset.add_sum_erase _ _ hI_star]
      ring
    have hmul_lim : Tendsto (fun x ↦ c I_star * n_opt x I_star) l (𝓝 B) := by
      simp_rw [hmul_eq]
      simpa only [sub_zero] using hsum_lim.sub hrest_lim
    have hdiv := hmul_lim.const_mul (c I_star)⁻¹
    have hleft : (fun x ↦ (c I_star)⁻¹ * (c I_star * n_opt x I_star)) = fun x ↦ n_opt x I_star := by
      ext x
      rw [← mul_assoc, inv_mul_cancel₀ (hc I_star hI_star).ne', one_mul]
    rw [hleft, inv_mul_eq_div] at hdiv
    exact hdiv
  intro I hIm
  by_cases hI : I = I_star
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hI).elim, hI]
    exact hstar_lim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hI h).elim]
    exact hne_lim I hIm hI

/-- Specialization of `tendsto_limiting_regime_opt_alloc` to natural-number sample sizes
`m : ℕ → ∞`. -/
theorem tendsto_limiting_regime_opt_alloc_nat {ℐ_models : Finset (Finset (Fin k))}
    (hdisj : ∀ I ∈ ℐ_models, 0 ∉ I) {c : Finset (Fin k) → ℝ} (hc : ∀ I ∈ ℐ_models, 0 < c I)
    {B : ℝ} (hB : 0 < B) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {I_star : Finset (Fin k)} (hI_star : I_star ∈ ℐ_models)
    (huniq : ∀ I ∈ ℐ_models, I ≠ I_star →
      modelCorrCostRatio S c I < modelCorrCostRatio S c I_star)
    (hpos : 0 < modelCorrCostRatio S c I_star) {n_opt : ℕ → Finset (Fin k) → ℝ}
    (hmin : ∀ᶠ m : ℕ in atTop, n_opt m ∈ limitingMinSet ℐ_models c B (m : ℝ) S) :
    ∀ I ∈ ℐ_models,
      Tendsto (fun m : ℕ ↦ n_opt m I) atTop (𝓝 (if I = I_star then B / c I_star else 0)) :=
  tendsto_limiting_regime_opt_alloc hdisj hc hB hS hI_star huniq hpos
    tendsto_natCast_atTop_atTop hmin

/-- Integer-rounded optimal allocations `⌊n_opt x I⌋₊` eventually vanish for every suboptimal
subset `I ∈ ℐ_models` (`I ≠ I_star`). -/
theorem eventually_floor_limiting_regime_opt_alloc_eq_zero {ι : Type*} {l : Filter ι}
    {ℐ_models : Finset (Finset (Fin k))} (hdisj : ∀ I ∈ ℐ_models, 0 ∉ I)
    {c : Finset (Fin k) → ℝ} (hc : ∀ I ∈ ℐ_models, 0 < c I) {B : ℝ} (hB : 0 < B)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {I_star : Finset (Fin k)}
    (hI_star : I_star ∈ ℐ_models)
    (huniq : ∀ I ∈ ℐ_models, I ≠ I_star →
      modelCorrCostRatio S c I < modelCorrCostRatio S c I_star)
    (hpos : 0 < modelCorrCostRatio S c I_star) {m : ι → ℝ} (hm_lim : Tendsto m l atTop)
    {n_opt : ι → Finset (Fin k) → ℝ}
    (hmin : ∀ᶠ x in l, n_opt x ∈ limitingMinSet ℐ_models c B (m x) S) :
    ∀ I ∈ ℐ_models, I ≠ I_star → ∀ᶠ x in l, Nat.floor (n_opt x I) = 0 := by
  intro I hIm hne
  have hlim := tendsto_limiting_regime_opt_alloc hdisj hc hB hS hI_star huniq hpos hm_lim hmin I hIm
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hlim
  filter_upwards [hlim.eventually (eventually_lt_nhds zero_lt_one)] with x hx
  exact Nat.floor_eq_zero.mpr hx

/-- When `B / c I_star` is non-integral, `⌊n_opt x I_star⌋₊` eventually equals
`⌊B / c I_star⌋₊`. -/
theorem eventually_floor_limiting_regime_opt_alloc_eq_floor {ι : Type*} {l : Filter ι}
    {ℐ_models : Finset (Finset (Fin k))} (hdisj : ∀ I ∈ ℐ_models, 0 ∉ I)
    {c : Finset (Fin k) → ℝ} (hc : ∀ I ∈ ℐ_models, 0 < c I) {B : ℝ} (hB : 0 < B)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {I_star : Finset (Fin k)}
    (hI_star : I_star ∈ ℐ_models)
    (huniq : ∀ I ∈ ℐ_models, I ≠ I_star →
      modelCorrCostRatio S c I < modelCorrCostRatio S c I_star)
    (hpos : 0 < modelCorrCostRatio S c I_star)
    (hnotint : B / c I_star ≠ (Nat.floor (B / c I_star) : ℝ))
    {m : ι → ℝ} (hm_lim : Tendsto m l atTop) {n_opt : ι → Finset (Fin k) → ℝ}
    (hmin : ∀ᶠ x in l, n_opt x ∈ limitingMinSet ℐ_models c B (m x) S) :
    ∀ᶠ x in l, Nat.floor (n_opt x I_star) = Nat.floor (B / c I_star) := by
  have hlim := tendsto_limiting_regime_opt_alloc hdisj hc hB hS hI_star huniq hpos
    hm_lim hmin I_star hI_star
  rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hlim
  have hnn : 0 ≤ B / c I_star := div_nonneg hB.le (hc I_star hI_star).le
  have hlt1 : (Nat.floor (B / c I_star) : ℝ) < B / c I_star :=
    lt_of_le_of_ne (Nat.floor_le hnn) hnotint.symm
  have hlt2 : B / c I_star < (Nat.floor (B / c I_star) : ℝ) + 1 := Nat.lt_floor_add_one _
  filter_upwards [hlim.eventually (eventually_gt_nhds hlt1),
    hlim.eventually (eventually_lt_nhds hlt2)] with x hx1 hx2
  exact (Nat.floor_eq_iff (Nat.cast_nonneg _ |>.trans hx1.le)).mpr ⟨hx1.le, hx2⟩

/-- Counterexample refuting the min-vs-max ratio typo in `arXiv:2603.27414v1`
(`sections/appendix/additional_theory.tex`, lines 250 and 253): for `k = 3`,
`ℐ_models = {{1}, {2}}`, `c _ = 1`, `B = 1`, and
`S = !![1, 0, 1 / 2; 0, 1, 0; 1 / 2, 0, 1]`, `{1}` uniquely minimizes `α_I = ρ_I / c_I`
(`α {1} = 0 < α {2} = 1 / 4`), yet for every `m > 0`, the unique optimal continuous allocation
puts `n* {1} = 0` and `n* {2} = 1`. -/
theorem exists_limiting_regime_min_vs_max_counterexample :
    ∃ (ℐ_models : Finset (Finset (Fin 3))) (c : Finset (Fin 3) → ℝ)
      (S : Matrix (Fin 3) (Fin 3) ℝ) (B : ℝ),
      ({1} : Finset (Fin 3)) ∈ ℐ_models ∧ ({2} : Finset (Fin 3)) ∈ ℐ_models ∧
      (∀ I ∈ ℐ_models, 0 ∉ I) ∧ (∀ I ∈ ℐ_models, 0 < c I) ∧ 0 < B ∧ S.PosDef ∧
      modelCorrCostRatio S c {1} = 0 ∧ modelCorrCostRatio S c {2} = 1 / 4 ∧
      (∀ I ∈ ℐ_models, I ≠ {1} → modelCorrCostRatio S c {1} < modelCorrCostRatio S c I) ∧
      ∀ m : ℝ, 0 < m →
        limitingMinSet ℐ_models c B m S =
          {fun I ↦ if I = Finset.univ then m else if I = {2} then 1 else 0} := by
  let ℐ_models : Finset (Finset (Fin 3)) := {{1}, {2}}
  let c : Finset (Fin 3) → ℝ := fun _ ↦ 1
  let B : ℝ := 1
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1 / 2; 0, 1, 0; 1 / 2, 0, 1]
  have hdisj : ∀ I ∈ ℐ_models, 0 ∉ I := by
    intro I hI
    simp only [ℐ_models, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> decide
  have hc : ∀ I ∈ ℐ_models, 0 < c I := fun _ _ ↦ by norm_num [c]
  have hB : 0 < B := by norm_num [B]
  have hS_herm : S.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hS : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_herm, fun x hx ↦ ?_⟩
    have hq : star x ⬝ᵥ S *ᵥ x =
        (x 0 + x 2 / 2) ^ 2 + (3 / 4) * (x 2) ^ 2 + (x 1) ^ 2 := by
      have hS00 : S 0 0 = 1 := by simp [S]
      have hS01 : S 0 1 = 0 := by simp [S]
      have hS02 : S 0 2 = 1 / 2 := by simp [S]
      have hS10 : S 1 0 = 0 := by simp [S]
      have hS11 : S 1 1 = 1 := by simp [S]
      have hS12 : S 1 2 = 0 := by simp [S]
      have hS20 : S 2 0 = 1 / 2 := by simp [S]
      have hS21 : S 2 1 = 0 := by simp [S]
      have hS22 : S 2 2 = 1 := by simp [S]
      simp only [dotProduct, mulVec, star_trivial, Fin.sum_univ_three,
        hS00, hS01, hS02, hS10, hS11, hS12, hS20, hS21, hS22]
      ring
    rw [hq]
    by_contra hle
    push Not at hle
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 2 / 2), sq_nonneg (x 2), sq_nonneg (x 1)]
    have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 + x 2 / 2), sq_nonneg (x 2), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 2 / 2), sq_nonneg (x 2), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])
  have hα1 : modelCorrCostRatio S c {1} = 0 := by
    have hcov1 : covVec S {1} = 0 := by
      ext ⟨i, hi⟩
      rw [Finset.mem_singleton] at hi
      subst hi
      simp [covVec_apply, S]
    simp [modelCorrCostRatio_def, modelCorrCoeff_def, hcov1, c]
  have hsub2_eq : principalSubmatrix S {2} = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Finset.mem_singleton] at hi hj
    subst hi; subst hj
    simp [principalSubmatrix_apply, S]
  have hα2 : modelCorrCostRatio S c {2} = 1 / 4 := by
    have hinv2 : (principalSubmatrix S {2})⁻¹ = 1 := by rw [hsub2_eq, inv_one]
    have hcov2 : ∀ i : ({2} : Finset (Fin 3)), covVec S {2} i = 1 / 2 := fun ⟨i, hi⟩ ↦ by
      rw [Finset.mem_singleton] at hi; subst hi
      simp [covVec_apply, S]
    have hρ2 : modelCorrCoeff S {2} = 1 / 4 := by
      rw [modelCorrCoeff_def, hinv2, one_mulVec]
      simp only [dotProduct]
      rw [Finset.sum_eq_single ⟨2, Finset.mem_singleton_self 2⟩
        (fun b _ hb ↦ by
          rcases b with ⟨b, hb'⟩
          rw [Finset.mem_singleton] at hb'
          subst hb'
          exact (hb rfl).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [hcov2 ⟨2, Finset.mem_singleton_self 2⟩]
      norm_num
    simp [modelCorrCostRatio_def, hρ2, c]
  have huniq_min : ∀ I ∈ ℐ_models, I ≠ {1} →
      modelCorrCostRatio S c {1} < modelCorrCostRatio S c I := by
    intro I hI hne
    simp only [ℐ_models, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact (hne rfl).elim
    · rw [hα1, hα2]; norm_num
  refine ⟨ℐ_models, c, S, B, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    hdisj, hc, hB, hS, hα1, hα2, huniq_min, fun m hm ↦ ?_⟩
  let n_star : Finset (Fin 3) → ℝ := fun I ↦
    if I = Finset.univ then m else if I = {2} then 1 else 0
  let Sinv : Matrix (Fin 3) (Fin 3) ℝ := !![4 / 3, 0, -2 / 3; 0, 1, 0; -2 / 3, 0, 4 / 3]
  have hS_mul : S * Sinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Sinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hS_inv : S⁻¹ = Sinv := Matrix.inv_eq_right_inv hS_mul
  have hsub1_eq : principalSubmatrix S {1} = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Finset.mem_singleton] at hi hj
    subst hi; subst hj
    simp [principalSubmatrix_apply, S]
  have hvar_eq : ∀ n ∈ limitingFeasibleSet ℐ_models c B m,
      allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n =
        (4 * m + 3 * n {2}) / (4 * m * (m + n {2})) := by
    intro n hn
    rw [mem_limitingFeasibleSet_iff] at hn
    let ℐ := insert Finset.univ ℐ_models
    let M := infoMatrix ℐ S n
    have hM_pd : M.PosDef := infoMatrix_limiting_posDef ℐ_models hS (hn.1.symm ▸ hm) hn.2.1
    have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_pd.isUnit
    have h12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
    have hu1 : (Finset.univ : Finset (Fin 3)) ∉ ℐ_models := fun h ↦
      hdisj Finset.univ h (Finset.mem_univ 0)
    have hM_expand : M =
        m • S⁻¹ + n {1} • submatrixInvPad S {1} + n {2} • submatrixInvPad S {2} := by
      dsimp [M, ℐ]
      rw [infoMatrix_def, Finset.sum_insert hu1, Finset.sum_pair h12, hn.1]
      have hpad_u : (coordZeroPad S Finset.univ).hermitianPseudoInverse = S⁻¹ := by
        have hcz : coordZeroPad S Finset.univ = S := by ext i j; simp [coordZeroPad_apply]
        rw [hcz, hermitianPseudoInverse_of_posDef hS]
      rw [hpad_u, hermitianPseudoInverse_coordZeroPad_eq hS {1},
        hermitianPseudoInverse_coordZeroPad_eq hS {2}]
      abel
    have hn2_nn : 0 ≤ n {2} := hn.2.1 {2} (by simp [ℐ_models])
    have hmn2_pos : 0 < m + n {2} := add_pos_of_pos_of_nonneg hm hn2_nn
    let u : Fin 3 → ℝ := ![(4 * m + 3 * n {2}) / (4 * m * (m + n {2})), 0, 1 / (2 * (m + n {2}))]
    have hMu : M *ᵥ u = Pi.single 0 1 := by
      have hpad1 : ∀ i j : Fin 3, submatrixInvPad S {1} i j = if i = 1 ∧ j = 1 then 1 else 0 := by
        intro i j
        rw [submatrixInvPad_def, Matrix.of_apply]
        by_cases hi : i ∈ ({1} : Finset (Fin 3)) <;> by_cases hj : j ∈ ({1} : Finset (Fin 3))
        · rw [Finset.mem_singleton] at hi hj
          subst hi; subst hj
          simp [hsub1_eq]
        · rw [Finset.mem_singleton] at hi hj
          simp [hi, hj]
        · rw [Finset.mem_singleton] at hi hj
          simp [hi, hj]
        · rw [Finset.mem_singleton] at hi hj
          simp [hi, hj]
      have hpad2 : ∀ i j : Fin 3, submatrixInvPad S {2} i j = if i = 2 ∧ j = 2 then 1 else 0 := by
        intro i j
        rw [submatrixInvPad_def, Matrix.of_apply]
        by_cases hi : i ∈ ({2} : Finset (Fin 3)) <;> by_cases hj : j ∈ ({2} : Finset (Fin 3))
        · rw [Finset.mem_singleton] at hi hj
          subst hi; subst hj
          simp [hsub2_eq]
        · rw [Finset.mem_singleton] at hi hj
          simp [hi, hj]
        · rw [Finset.mem_singleton] at hi hj
          simp [hi, hj]
        · rw [Finset.mem_singleton] at hi hj
          simp [hi, hj]
      ext i
      rw [hM_expand, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, hS_inv]
      fin_cases i <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_three,
          hpad1, hpad2, Sinv, u, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
          Pi.single_apply] <;>
        norm_num <;>
        field_simp [hm.ne', hmn2_pos.ne'] <;>
        ring
    have hMinv_a : M⁻¹ *ᵥ Pi.single 0 1 = u := by
      rw [← hMu, mulVec_mulVec, nonsing_inv_mul M hM_det, one_mulVec]
    rw [allocMinVar_def, show (infoMatrix ℐ S n).hermitianPseudoInverse = M⁻¹ from
      hermitianPseudoInverse_of_posDef hM_pd, hMinv_a]
    simp [dotProduct, Fin.sum_univ_three, u]
  have hn_star_feas : n_star ∈ limitingFeasibleSet ℐ_models c B m := by
    rw [mem_limitingFeasibleSet_iff]
    refine ⟨by simp [n_star], fun I hIm ↦ ?_, ?_, fun I hnot ↦ ?_⟩
    · simp only [ℐ_models, Finset.mem_insert, Finset.mem_singleton] at hIm
      rcases hIm with rfl | rfl <;> simp [n_star]
    · have h12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
      simp [ℐ_models, Finset.sum_pair h12, n_star, c, B]
    · have hne_u : I ≠ Finset.univ := fun h ↦ hnot (by simp [h])
      have hne_2 : I ≠ {2} := fun h ↦ hnot (by simp [h, ℐ_models])
      simp [n_star, hne_u, hne_2]
  ext n
  simp only [mem_limitingMinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn_feas, hmin⟩
    have hle : allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n ≤
        allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n_star :=
      hmin hn_star_feas
    rw [hvar_eq n hn_feas, hvar_eq n_star hn_star_feas] at hle
    have hn_f := mem_limitingFeasibleSet_iff.mp hn_feas
    have h12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
    have hbud12 : n {1} + n {2} ≤ 1 := by
      have h := hn_f.2.2.1
      simpa [ℐ_models, Finset.sum_pair h12, c, B] using h
    have hn1_nn : 0 ≤ n {1} := hn_f.2.1 {1} (by simp [ℐ_models])
    have hn2_nn : 0 ≤ n {2} := hn_f.2.1 {2} (by simp [ℐ_models])
    have hmn2_pos : 0 < m + n {2} := add_pos_of_pos_of_nonneg hm hn2_nn
    have hn_star2 : n_star {2} = 1 := by simp [n_star]
    rw [hn_star2] at hle
    have hdiff_le : (4 * m + 3 * n {2}) * (4 * m * (m + 1)) ≤
        (4 * m + 3) * (4 * m * (m + n {2})) := by
      have h := (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hm) hmn2_pos)
        (mul_pos (mul_pos (by norm_num) hm) (add_pos hm zero_lt_one))).mp hle
      linarith
    have h1_le : 1 ≤ n {2} := by
      have hfac : 4 * m ^ 2 * (1 - n {2}) ≤ 0 := by nlinarith
      nlinarith [sq_pos_of_pos hm, hfac]
    have hn2_eq : n {2} = 1 := le_antisymm (by linarith) h1_le
    have hn1_eq : n {1} = 0 := by linarith
    ext I
    by_cases hIu : I = Finset.univ
    · rw [hIu, hn_f.1]; simp
    · by_cases hI1 : I = {1}
      · rw [hI1, hn1_eq]; simp
      · by_cases hI2 : I = {2}
        · rw [hI2, hn2_eq]; simp
        · have hnot : I ∉ insert Finset.univ ℐ_models := by
            simp [ℐ_models, hIu, hI1, hI2]
          rw [hn_f.2.2.2 I hnot]
          simp [hIu, hI2]
  · rintro rfl
    refine ⟨hn_star_feas, fun n hn_feas ↦ ?_⟩
    change allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n_star ≤
      allocMinVar (insert Finset.univ ℐ_models) S (Pi.single 0 1) n
    rw [hvar_eq n_star hn_star_feas, hvar_eq n hn_feas]
    have hn_f := mem_limitingFeasibleSet_iff.mp hn_feas
    have h12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
    have hbud12 : n {1} + n {2} ≤ 1 := by
      have h := hn_f.2.2.1
      simpa [ℐ_models, Finset.sum_pair h12, c, B] using h
    have hn1_nn : 0 ≤ n {1} := hn_f.2.1 {1} (by simp [ℐ_models])
    have hn2_nn : 0 ≤ n {2} := hn_f.2.1 {2} (by simp [ℐ_models])
    have hmn2_pos : 0 < m + n {2} := add_pos_of_pos_of_nonneg hm hn2_nn
    have hn_star2 : n_star {2} = 1 := by simp [n_star]
    rw [hn_star2]
    rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hm) (add_pos hm zero_lt_one))
      (mul_pos (mul_pos (by norm_num) hm) hmn2_pos)]
    have h1_ge : n {2} ≤ 1 := by linarith
    nlinarith [sq_pos_of_pos hm, h1_ge]

end LimitingConvergence

/-! ### 4. Plug-in PPI++ bias formula, monotonicity, and limit -/

section PlugInBias

/-- Plug-in PPI++ estimator with estimated control-variate slope `β_hat : (Fin n → ℝ × ℝ) → ℝ`
acting on labeled pairs `lab i = (Y_i, X_i)` and unlabeled predictions `unlab j = X̃_j`:
`(1 / n) ∑ Y_i + (N / (n + N)) * β_hat(lab) * ((1 / N) ∑ X̃_j - (1 / n) ∑ X_i)`. -/
noncomputable def plugInPPIEst (n N : ℕ) (β_hat : (Fin n → ℝ × ℝ) → ℝ)
    (lab : Fin n → ℝ × ℝ) (unlab : Fin N → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (lab i).1 +
    ((N : ℝ) / ((n + N : ℕ) : ℝ)) * β_hat lab *
      ((N : ℝ)⁻¹ * ∑ j : Fin N, unlab j - (n : ℝ)⁻¹ * ∑ i : Fin n, (lab i).2)

/-- Definitional expansion of `plugInPPIEst`. -/
theorem plugInPPIEst_def (n N : ℕ) (β_hat : (Fin n → ℝ × ℝ) → ℝ)
    (lab : Fin n → ℝ × ℝ) (unlab : Fin N → ℝ) :
    plugInPPIEst n N β_hat lab unlab =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (lab i).1 +
        ((N : ℝ) / ((n + N : ℕ) : ℝ)) * β_hat lab *
          ((N : ℝ)⁻¹ * ∑ j : Fin N, unlab j - (n : ℝ)⁻¹ * ∑ i : Fin n, (lab i).2) := by rfl

/-- Exact signed expectation bias of `plugInPPIEst` for a permutation-invariant slope estimator
`β_hat` on i.i.d. labeled pairs `(Y_i, X_i)` and independent unlabeled predictions `X̃_j`
with the same marginal law as `X_0`. -/
theorem expectation_plugInPPIEst_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {β_hat : (Fin n → ℝ × ℝ) → ℝ} (hβ_meas : Measurable β_hat)
    (hβ_symm : ∀ (σ : Equiv.Perm (Fin n)) (lab : Fin n → ℝ × ℝ),
      β_hat (lab ∘ σ) = β_hat lab)
    {Y X : Fin n → Ω → ℝ} {X_tilde : Fin N → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hX_meas : ∀ i, Measurable (X i))
    (hXt_meas : ∀ j, Measurable (X_tilde j))
    (hZ_indep : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hZ_id : ∀ i : Fin n, IdentDistrib (fun ω ↦ (Y i ω, X i ω))
      (fun ω ↦ (Y ⟨0, hn⟩ ω, X ⟨0, hn⟩ ω)) P P)
    (hXt_indep : ∀ j : Fin N, IndepFun (fun ω i ↦ (Y i ω, X i ω)) (X_tilde j) P)
    (hXt_id : ∀ j : Fin N, IdentDistrib (X_tilde j) (X ⟨0, hn⟩) P P)
    (hY_int : Integrable (Y ⟨0, hn⟩) P) (hX_memLp : MemLp (X ⟨0, hn⟩) 2 P)
    (hβ_memLp : MemLp (fun ω ↦ β_hat (fun i ↦ (Y i ω, X i ω))) 2 P) :
    (∫ ω, plugInPPIEst n N β_hat (fun i ↦ (Y i ω, X i ω)) (fun j ↦ X_tilde j ω) ∂P) -
        ∫ ω, Y ⟨0, hn⟩ ω ∂P =
      -((N : ℝ) / ((n + N : ℕ) : ℝ)) *
        cov[X ⟨0, hn⟩, fun ω ↦ β_hat (fun i ↦ (Y i ω, X i ω)); P] := by
  let Z : Fin n → Ω → ℝ × ℝ := fun i ω ↦ (Y i ω, X i ω)
  let Z_vec : Ω → Fin n → ℝ × ℝ := fun ω i ↦ Z i ω
  let β_rv : Ω → ℝ := fun ω ↦ β_hat (Z_vec ω)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (hY_meas i).prodMk (hX_meas i)
  have hZ_vec_meas : Measurable Z_vec := Measurable.of_eval hZ_meas
  have hβ_rv_meas : Measurable β_rv := hβ_meas.comp hZ_vec_meas
  have hβ_int : Integrable β_rv P := hβ_memLp.integrable one_le_two
  have hX0_int : Integrable (X ⟨0, hn⟩) P := hX_memLp.integrable one_le_two
  have hY_int_all : ∀ i : Fin n, Integrable (Y i) P := fun i ↦
    ((hZ_id i).comp measurable_fst).integrable_iff.mpr hY_int
  have hY_eq_all : ∀ i : Fin n, ∫ ω, Y i ω ∂P = ∫ ω, Y ⟨0, hn⟩ ω ∂P := fun i ↦
    ((hZ_id i).comp measurable_fst).integral_eq
  have hXt_int_all : ∀ j : Fin N, Integrable (X_tilde j) P := fun j ↦
    (hXt_id j).symm.integrable_snd hX0_int
  have hXt_eq_all : ∀ j : Fin N, ∫ ω, X_tilde j ω ∂P = ∫ ω, X ⟨0, hn⟩ ω ∂P := fun j ↦
    (hXt_id j).integral_eq
  have hβXt_int : ∀ j : Fin N, Integrable (fun ω ↦ β_rv ω * X_tilde j ω) P := fun j ↦ by
    have hind : IndepFun β_rv (X_tilde j) P := (hXt_indep j).comp hβ_meas measurable_id
    exact hind.integrable_mul hβ_int (hXt_int_all j)
  have hβXt_eq : ∀ j : Fin N,
      ∫ ω, β_rv ω * X_tilde j ω ∂P = (∫ ω, β_rv ω ∂P) * ∫ ω, X ⟨0, hn⟩ ω ∂P := fun j ↦ by
    have hind : IndepFun β_rv (X_tilde j) P := (hXt_indep j).comp hβ_meas measurable_id
    rw [hind.integral_fun_mul_eq_mul_integral hβ_rv_meas.aestronglyMeasurable
      (hXt_meas j).aestronglyMeasurable, hXt_eq_all j]
  have hβX0_int : Integrable (fun ω ↦ β_rv ω * X ⟨0, hn⟩ ω) P :=
    hβ_memLp.integrable_mul hX_memLp
  have hβX_id : ∀ i : Fin n,
      IdentDistrib (fun ω ↦ β_rv ω * X i ω) (fun ω ↦ β_rv ω * X ⟨0, hn⟩ ω) P P := by
    intro i
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ i
    let e_pi : (Fin n → ℝ × ℝ) ≃ᵐ (Fin n → ℝ × ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × ℝ) σ
    have he_apply : ∀ (z : Fin n → ℝ × ℝ) (j : Fin n), e_pi z j = z (σ j) := fun z j ↦ by
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ × ℝ) σ z (σ j)
      simpa only [e_pi, σ, Equiv.swap_apply_self] using h
    have hmap_Z : P.map Z_vec = Measure.pi fun _ : Fin n ↦ P.map (Z ⟨0, hn⟩) := by
      have hpi := (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hZ_meas j).aemeasurable).mp hZ_indep
      rw [hpi]
      congr 1
      funext j
      exact (hZ_id j).map_eq
    have hmap_swap : P.map (e_pi ∘ Z_vec) = P.map Z_vec := by
      rw [← Measure.map_map e_pi.measurable hZ_vec_meas, hmap_Z]
      simpa only using Measure.pi_map_piCongrLeft σ (fun _ : Fin n ↦ P.map (Z ⟨0, hn⟩))
    have hZ_swap_id : IdentDistrib (e_pi ∘ Z_vec) Z_vec P P :=
      ⟨(e_pi.measurable.comp hZ_vec_meas).aemeasurable, hZ_vec_meas.aemeasurable, hmap_swap⟩
    let Φ : (Fin n → ℝ × ℝ) → ℝ := fun z ↦ β_hat z * (z ⟨0, hn⟩).2
    have hΦ_meas : Measurable Φ :=
      hβ_meas.mul (measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × ℝ) ⟨0, hn⟩))
    have hcomp := hZ_swap_id.comp hΦ_meas
    have hL : Φ ∘ (e_pi ∘ Z_vec) = fun ω ↦ β_rv ω * X i ω := by
      ext ω
      simp only [Function.comp_apply, Φ]
      have h1 : β_hat (e_pi (Z_vec ω)) = β_rv ω := by
        have heq : e_pi (Z_vec ω) = Z_vec ω ∘ σ := funext fun j ↦ he_apply (Z_vec ω) j
        rw [heq]
        exact hβ_symm σ (Z_vec ω)
      have h2 : (e_pi (Z_vec ω) ⟨0, hn⟩).2 = X i ω := by
        rw [he_apply (Z_vec ω) ⟨0, hn⟩]
        simp [σ, Z_vec, Z]
      rw [h1, h2]
    have hR : Φ ∘ Z_vec = fun ω ↦ β_rv ω * X ⟨0, hn⟩ ω := rfl
    rwa [hL, hR] at hcomp
  have hβX_int_all : ∀ i : Fin n, Integrable (fun ω ↦ β_rv ω * X i ω) P := fun i ↦
    (hβX_id i).integrable_iff.mpr hβX0_int
  have hβX_eq_all : ∀ i : Fin n,
      ∫ ω, β_rv ω * X i ω ∂P = ∫ ω, β_rv ω * X ⟨0, hn⟩ ω ∂P := fun i ↦
    (hβX_id i).integral_eq
  let c_N : ℝ := (N : ℝ) / ((n + N : ℕ) : ℝ)
  have hfun_eq : (fun ω ↦ plugInPPIEst n N β_hat (fun i ↦ (Y i ω, X i ω))
      (fun j ↦ X_tilde j ω)) =
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω +
        (c_N * (N : ℝ)⁻¹ * ∑ j : Fin N, (β_rv ω * X_tilde j ω) -
          c_N * (n : ℝ)⁻¹ * ∑ i : Fin n, (β_rv ω * X i ω))) := by
    ext ω
    simp only [plugInPPIEst, c_N, β_rv, Z_vec, Z]
    have h1 : (N : ℝ)⁻¹ * ∑ j : Fin N, β_hat (fun i ↦ (Y i ω, X i ω)) * X_tilde j ω =
        β_hat (fun i ↦ (Y i ω, X i ω)) * ((N : ℝ)⁻¹ * ∑ j : Fin N, X_tilde j ω) := by
      rw [← Finset.mul_sum]
      ring
    have h2 : (n : ℝ)⁻¹ * ∑ i : Fin n, β_hat (fun i ↦ (Y i ω, X i ω)) * X i ω =
        β_hat (fun i ↦ (Y i ω, X i ω)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω) := by
      rw [← Finset.mul_sum]
      ring
    rw [mul_sub, mul_assoc c_N _ ((N : ℝ)⁻¹ * _), ← h1,
      mul_assoc c_N _ ((n : ℝ)⁻¹ * _), ← h2]
    ring
  have hI1 : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hY_int_all i).const_mul _
  have hI2 : Integrable (fun ω ↦ c_N * (N : ℝ)⁻¹ * ∑ j : Fin N, (β_rv ω * X_tilde j ω)) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hβXt_int j).const_mul _
  have hI3 : Integrable (fun ω ↦ c_N * (n : ℝ)⁻¹ * ∑ i : Fin n, (β_rv ω * X i ω)) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hβX_int_all i).const_mul _
  have hI23 : Integrable (fun ω ↦ c_N * (N : ℝ)⁻¹ * ∑ j : Fin N, (β_rv ω * X_tilde j ω) -
      c_N * (n : ℝ)⁻¹ * ∑ i : Fin n, (β_rv ω * X i ω)) P := hI2.sub hI3
  have hsub_int : ∫ ω, c_N * (N : ℝ)⁻¹ * ∑ j : Fin N, (β_rv ω * X_tilde j ω) -
      c_N * (n : ℝ)⁻¹ * ∑ i : Fin n, (β_rv ω * X i ω) ∂P =
      (∫ ω, c_N * (N : ℝ)⁻¹ * ∑ j : Fin N, (β_rv ω * X_tilde j ω) ∂P) -
        ∫ ω, c_N * (n : ℝ)⁻¹ * ∑ i : Fin n, (β_rv ω * X i ω) ∂P := integral_sub hI2 hI3
  rw [hfun_eq, integral_add hI1 hI23, hsub_int]
  have hE1 : ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ∂P = ∫ ω, Y ⟨0, hn⟩ ω ∂P := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hY_int_all i,
      Finset.sum_congr rfl fun i _ ↦ hY_eq_all i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  have hE2 : ∫ ω, c_N * (N : ℝ)⁻¹ * ∑ j : Fin N, (β_rv ω * X_tilde j ω) ∂P =
      c_N * ((∫ ω, β_rv ω ∂P) * ∫ ω, X ⟨0, hn⟩ ω ∂P) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hβXt_int j,
      Finset.sum_congr rfl fun j _ ↦ hβXt_eq j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← mul_assoc (N : ℝ)⁻¹ (N : ℝ),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  have hE3 : ∫ ω, c_N * (n : ℝ)⁻¹ * ∑ i : Fin n, (β_rv ω * X i ω) ∂P =
      c_N * ∫ ω, β_rv ω * X ⟨0, hn⟩ ω ∂P := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hβX_int_all i,
      Finset.sum_congr rfl fun i _ ↦ hβX_eq_all i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← mul_assoc (n : ℝ)⁻¹ (n : ℝ),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  rw [hE1, hE2, hE3, covariance_eq_sub hX_memLp hβ_memLp]
  have hcomm : ∫ x, (X ⟨0, hn⟩ * fun ω ↦ β_hat (fun i ↦ (Y i ω, X i ω))) x ∂P =
      ∫ ω, β_rv ω * X ⟨0, hn⟩ ω ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by rw [Pi.mul_apply]; exact mul_comm _ _)
  rw [hcomm]
  dsimp only [c_N, β_rv, Z_vec, Z]
  ring

/-- Absolute expectation bias of `plugInPPIEst` equals
`(N / (n + N)) * |cov[X₀, β_hat; P]|`. -/
theorem abs_expectation_plugInPPIEst_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {β_hat : (Fin n → ℝ × ℝ) → ℝ} (hβ_meas : Measurable β_hat)
    (hβ_symm : ∀ (σ : Equiv.Perm (Fin n)) (lab : Fin n → ℝ × ℝ),
      β_hat (lab ∘ σ) = β_hat lab)
    {Y X : Fin n → Ω → ℝ} {X_tilde : Fin N → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hX_meas : ∀ i, Measurable (X i))
    (hXt_meas : ∀ j, Measurable (X_tilde j))
    (hZ_indep : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hZ_id : ∀ i : Fin n, IdentDistrib (fun ω ↦ (Y i ω, X i ω))
      (fun ω ↦ (Y ⟨0, hn⟩ ω, X ⟨0, hn⟩ ω)) P P)
    (hXt_indep : ∀ j : Fin N, IndepFun (fun ω i ↦ (Y i ω, X i ω)) (X_tilde j) P)
    (hXt_id : ∀ j : Fin N, IdentDistrib (X_tilde j) (X ⟨0, hn⟩) P P)
    (hY_int : Integrable (Y ⟨0, hn⟩) P) (hX_memLp : MemLp (X ⟨0, hn⟩) 2 P)
    (hβ_memLp : MemLp (fun ω ↦ β_hat (fun i ↦ (Y i ω, X i ω))) 2 P) :
    |(∫ ω, plugInPPIEst n N β_hat (fun i ↦ (Y i ω, X i ω)) (fun j ↦ X_tilde j ω) ∂P) -
        ∫ ω, Y ⟨0, hn⟩ ω ∂P| =
      ((N : ℝ) / ((n + N : ℕ) : ℝ)) *
        |cov[X ⟨0, hn⟩, fun ω ↦ β_hat (fun i ↦ (Y i ω, X i ω)); P]| := by
  rw [expectation_plugInPPIEst_sub_eq hn hN hβ_meas hβ_symm hY_meas hX_meas hXt_meas
    hZ_indep hZ_id hXt_indep hXt_id hY_int hX_memLp hβ_memLp, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

/-- The plug-in PPI++ bias magnitude `N ↦ (N / (n + N)) * C_cov` is monotone increasing in `N`
on `ℕ` whenever `0 ≤ C_cov`. -/
theorem monotone_plugInPPIEst_bias (n : ℕ) {C_cov : ℝ} (hC : 0 ≤ C_cov) :
    Monotone (fun N : ℕ ↦ ((N : ℝ) / ((n + N : ℕ) : ℝ)) * C_cov) := by
  intro N₁ N₂ hle
  refine mul_le_mul_of_nonneg_right ?_ hC
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · rcases eq_or_lt_of_le (Nat.zero_le N₁) with rfl | hN₁
    · simp only [CharP.cast_eq_zero, add_zero, div_zero, zero_add]
      positivity
    · have hN₂ : 0 < N₂ := lt_of_lt_of_le hN₁ hle
      simp [hN₁.ne', hN₂.ne']
  · have hd1 : (0 : ℝ) < ((n + N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd2 : (0 : ℝ) < ((n + N₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hd1 hd2]
    have hleR : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hle
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Monotonicity of the actual plug-in PPI++ expectation bias on `N ≥ 1` for fixed labeled
sample size `n ≥ 1`. -/
theorem monotoneOn_plugInPPIEst_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {β_hat : (Fin n → ℝ × ℝ) → ℝ}
    (hβ_meas : Measurable β_hat)
    (hβ_symm : ∀ (σ : Equiv.Perm (Fin n)) (lab : Fin n → ℝ × ℝ),
      β_hat (lab ∘ σ) = β_hat lab)
    {Y X : Fin n → Ω → ℝ} {X_tilde : (N : ℕ) → Fin N → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hX_meas : ∀ i, Measurable (X i))
    (hXt_meas : ∀ N j, Measurable (X_tilde N j))
    (hZ_indep : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hZ_id : ∀ i : Fin n, IdentDistrib (fun ω ↦ (Y i ω, X i ω))
      (fun ω ↦ (Y ⟨0, hn⟩ ω, X ⟨0, hn⟩ ω)) P P)
    (hXt_indep : ∀ N j, IndepFun (fun ω i ↦ (Y i ω, X i ω)) (X_tilde N j) P)
    (hXt_id : ∀ N j, IdentDistrib (X_tilde N j) (X ⟨0, hn⟩) P P)
    (hY_int : Integrable (Y ⟨0, hn⟩) P) (hX_memLp : MemLp (X ⟨0, hn⟩) 2 P)
    (hβ_memLp : MemLp (fun ω ↦ β_hat (fun i ↦ (Y i ω, X i ω))) 2 P) :
    MonotoneOn (fun N : ℕ ↦
      |(∫ ω, plugInPPIEst n N β_hat (fun i ↦ (Y i ω, X i ω)) (fun j ↦ X_tilde N j ω) ∂P) -
        ∫ ω, Y ⟨0, hn⟩ ω ∂P|) (Set.Ici 1) := by
  intro N₁ hN₁ N₂ hN₂ hle
  dsimp only
  rw [abs_expectation_plugInPPIEst_sub_eq hn hN₁ hβ_meas hβ_symm hY_meas hX_meas (hXt_meas N₁)
    hZ_indep hZ_id (hXt_indep N₁) (hXt_id N₁) hY_int hX_memLp hβ_memLp,
    abs_expectation_plugInPPIEst_sub_eq hn hN₂ hβ_meas hβ_symm hY_meas hX_meas (hXt_meas N₂)
    hZ_indep hZ_id (hXt_indep N₂) (hXt_id N₂) hY_int hX_memLp hβ_memLp]
  exact monotone_plugInPPIEst_bias n (abs_nonneg _) hle

/-- As `N → ∞` for fixed `n`, the plug-in PPI++ bias converges to `|cov[X₀, β_hat; P]|`. -/
theorem tendsto_plugInPPIEst_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {β_hat : (Fin n → ℝ × ℝ) → ℝ}
    (hβ_meas : Measurable β_hat)
    (hβ_symm : ∀ (σ : Equiv.Perm (Fin n)) (lab : Fin n → ℝ × ℝ),
      β_hat (lab ∘ σ) = β_hat lab)
    {Y X : Fin n → Ω → ℝ} {X_tilde : (N : ℕ) → Fin N → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hX_meas : ∀ i, Measurable (X i))
    (hXt_meas : ∀ N j, Measurable (X_tilde N j))
    (hZ_indep : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hZ_id : ∀ i : Fin n, IdentDistrib (fun ω ↦ (Y i ω, X i ω))
      (fun ω ↦ (Y ⟨0, hn⟩ ω, X ⟨0, hn⟩ ω)) P P)
    (hXt_indep : ∀ N j, IndepFun (fun ω i ↦ (Y i ω, X i ω)) (X_tilde N j) P)
    (hXt_id : ∀ N j, IdentDistrib (X_tilde N j) (X ⟨0, hn⟩) P P)
    (hY_int : Integrable (Y ⟨0, hn⟩) P) (hX_memLp : MemLp (X ⟨0, hn⟩) 2 P)
    (hβ_memLp : MemLp (fun ω ↦ β_hat (fun i ↦ (Y i ω, X i ω))) 2 P) :
    Tendsto (fun N : ℕ ↦
      |(∫ ω, plugInPPIEst n N β_hat (fun i ↦ (Y i ω, X i ω)) (fun j ↦ X_tilde N j ω) ∂P) -
        ∫ ω, Y ⟨0, hn⟩ ω ∂P|) atTop
      (𝓝 |cov[X ⟨0, hn⟩, fun ω ↦ β_hat (fun i ↦ (Y i ω, X i ω)); P]|) := by
  let C_cov : ℝ := |cov[X ⟨0, hn⟩, fun ω ↦ β_hat (fun i ↦ (Y i ω, X i ω)); P]|
  have hev : (fun N : ℕ ↦
      |(∫ ω, plugInPPIEst n N β_hat (fun i ↦ (Y i ω, X i ω)) (fun j ↦ X_tilde N j ω) ∂P) -
        ∫ ω, Y ⟨0, hn⟩ ω ∂P|) =ᶠ[atTop] fun N : ℕ ↦ ((N : ℝ) / ((n + N : ℕ) : ℝ)) * C_cov := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact abs_expectation_plugInPPIEst_sub_eq hn hN hβ_meas hβ_symm hY_meas hX_meas (hXt_meas N)
      hZ_indep hZ_id (hXt_indep N) (hXt_id N) hY_int hX_memLp hβ_memLp
  have hlim_coeff : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((n + N : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hrewrite : (fun N : ℕ ↦ (N : ℝ) / ((n + N : ℕ) : ℝ)) =ᶠ[atTop]
        fun N : ℕ ↦ 1 - (n : ℝ) / ((n + N : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hpos : (0 : ℝ) < ((n + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      push_cast
      field_simp [hpos.ne']
      ring
    have hadd_lim : Tendsto (fun N : ℕ ↦ ((n + N : ℕ) : ℝ)) atTop atTop := by
      have hNat : Tendsto (fun N : ℕ ↦ n + N) atTop atTop := by
        simpa only [add_comm] using tendsto_add_atTop_nat n
      exact tendsto_natCast_atTop_atTop.comp hNat
    have hinv_lim : Tendsto (fun N : ℕ ↦ (((n + N : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      hadd_lim.inv_tendsto_atTop.congr (fun _ ↦ Pi.inv_apply _ _)
    have hfrac_lim : Tendsto (fun N : ℕ ↦ 1 - (n : ℝ) / ((n + N : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ ↦ (n : ℝ) * (((n + N : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := (n : ℝ))).mul hinv_lim
      have h1 : Tendsto (fun N : ℕ ↦ 1 - (n : ℝ) * (((n + N : ℕ) : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      simpa only [sub_zero, ← div_eq_mul_inv] using h1
    exact hfrac_lim.congr' hrewrite.symm
  have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((n + N : ℕ) : ℝ)) * C_cov) atTop (𝓝 C_cov) := by
    simpa only [one_mul] using hlim_coeff.mul_const C_cov
  exact hlim.congr' hev.symm

end PlugInBias

end Papers.arxiv_2603_27414
