module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Gradoni, Federico Panichi, Giorgio
   Turchetti, "Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov
   and Reversibility fast indicators", arXiv:2101.04589 (v1), https://arxiv.org/abs/2101.04589,
   DOI: https://doi.org/10.1063/5.0043782. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Dynamics.Ergodic.TwoDimOseledets
public import PaperLib.Probability.Ergodic.LyapunovExponent
public import Papers.arxiv_2101_04589.ReversibilityError

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Symplectic Singular-Value Symmetry, Channel Capacities, and Shadow-Orbit Limits

Formalization of symplectic singular-value reciprocity, channel capacities `C_{L,n}` and `C_{R,n}`
(`eq36`, `eq37`), Furstenberg–Kesten and 2D Oseledets bridges, the Section 4.1 (L634) erratum
repair and `SL(2, ℝ)` counterexample, shadow-orbit finite differences (`eq33`, `eq34`), block
decomposition (L1050–1060), Shannon–Hartley rate (`eq35`), phase averages (`eq40`), and quadratic
fit (`eq41`) from Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`), under standard Lean axioms.

## Source Correspondence

`paper.tex`, Sec. 4.1 (L625–637), Sec. 6 (L1034–1065,
`eq33`–`eq34`), and Sec. 7 (`eq35`–`eq37`, `eq40`, `eq41`).

## Formalization Notes

Line 634 of `paper.tex` writes `\lim_{n \to \infty} (E_{L,n})^{1/n} = \lambda_1`; the true
limit is `Real.exp \lambda_1` (`tendsto_rpow_lyapunovErrorSq_eq_exp`,
`l634_paper_limit_counterexample`).
-/

namespace Papers.arxiv_2101_04589

public section

open MeasureTheory Filter Matrix
open scoped InnerProductSpace Topology

section SymplecticSingularValues

/-- For any `T : E ≃L[ℝ] E` on finite-dimensional `E` (`finrank ℝ E = m`),
`σ_k(T⁻¹) = σ_{m - 1 - k}(T)⁻¹` for `k < m`. -/
theorem singularValues_symm_eq_inv_rev {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : E ≃L[ℝ] E) {m : ℕ}
    (hm : Module.finrank ℝ E = m) {k : ℕ} (hk : k < m) :
    (T.symm : E →ₗ[ℝ] E).singularValues k =
      ((T : E →ₗ[ℝ] E).singularValues (m - 1 - k))⁻¹ := by
  let A : E →ₗ[ℝ] E := (T : E →ₗ[ℝ] E)
  let Ainv : E →ₗ[ℝ] E := (T.symm : E →ₗ[ℝ] E)
  have hcomp_left : Ainv ∘ₗ A = LinearMap.id := by ext x; exact T.symm_apply_apply x
  have hadj_comp : LinearMap.adjoint Ainv ∘ₗ LinearMap.adjoint A = LinearMap.id := by
    rw [← LinearMap.adjoint_comp,
      show A ∘ₗ Ainv = LinearMap.id by ext x; exact T.apply_symm_apply x, LinearMap.adjoint_id]
  have hσ_pos (i : Fin (Module.finrank ℝ E)) : 0 < A.singularValues i :=
    (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos (T := A)).mp
      T.injective i i.isLt
  obtain ⟨w, hw⟩ := A.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hw_eq (i : _) : w i = A.leftSingularVector i := hw i i rfl (hσ_pos i).ne'
  have hAinv_w (i : Fin (Module.finrank ℝ E)) :
      Ainv (w i) = (A.singularValues i)⁻¹ • A.rightSingularBasis i := by
    have h1 := A.apply_rightSingularBasis i
    rw [← hw_eq i] at h1; simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    exact ((inv_smul_eq_iff₀ (hσ_pos i).ne').mpr (by
      rw [← map_smul, ← h1, ← LinearMap.comp_apply, hcomp_left, LinearMap.id_apply])).symm
  have hadj_v (i : Fin (Module.finrank ℝ E)) :
      LinearMap.adjoint Ainv (A.rightSingularBasis i) = (A.singularValues i)⁻¹ • w i := by
    have h1 := A.adjoint_leftSingularVector i
    rw [← hw_eq i] at h1; simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    exact ((inv_smul_eq_iff₀ (hσ_pos i).ne').mpr (by
      rw [← map_smul, ← h1, ← LinearMap.comp_apply, hadj_comp, LinearMap.id_apply])).symm
  let π : Fin (Module.finrank ℝ E) ≃ Fin m := (finCongr hm).trans Fin.revPerm
  let μ : Fin m → ℝ := fun j ↦ (A.singularValues (m - 1 - j.1))⁻¹ ^ 2
  have hπ_symm (j : Fin m) : (π.symm j : ℕ) = m - 1 - j.1 := by
    simp [π, Fin.revPerm]; omega
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    have hi := hσ_pos ⟨m - 1 - i.1, by omega⟩
    have hj := hσ_pos ⟨m - 1 - j.1, by omega⟩
    exact pow_le_pow_left₀ (inv_nonneg.mpr hj.le) ((inv_le_inv₀ hj hi).mpr
      (A.singularValues_antitone (Nat.sub_le_sub_left hij _))) 2
  have he_eigen (j : Fin m) :
      (LinearMap.adjoint Ainv ∘ₗ Ainv) (w.reindex π j) = (μ j) • (w.reindex π j) := by
    rw [OrthonormalBasis.reindex_apply, LinearMap.comp_apply, hAinv_w (π.symm j), map_smul,
      hadj_v (π.symm j), smul_smul, ← pow_two, hπ_symm j]
  exact (sq_eq_sq₀ (Ainv.singularValues_nonneg k) (inv_nonneg.mpr (A.singularValues_nonneg _))).mp
    (Ainv.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (w.reindex π) hμ_anti he_eigen ⟨k, hk⟩)

private theorem toEuclideanLin_unitaryGroup_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) :
    (Matrix.UnitaryGroup.toLinearIsometryEquiv U :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      Matrix.toEuclideanLin (U : Matrix ι ι ℝ) := by
  ext x i
  simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rfl

/-- Symplectic matrices have the same singular values as their inverses. -/
theorem singularValues_toEuclideanLin_inv_of_symplectic {l : Type*} [Fintype l]
    [DecidableEq l] {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hA : A ∈ Matrix.symplecticGroup l ℝ) :
    (Matrix.toEuclideanLin A⁻¹).singularValues = (Matrix.toEuclideanLin A).singularValues := by
  have hJ : Matrix.J l ℝ ∈ Matrix.unitaryGroup (l ⊕ l) ℝ := Matrix.J_mem_unitaryGroup l ℝ
  have hnegJ : -Matrix.J l ℝ ∈ Matrix.unitaryGroup (l ⊕ l) ℝ := by
    simpa [Matrix.mem_unitaryGroup_iff] using Matrix.mem_unitaryGroup_iff.mp hJ
  have hmul (X Y : Matrix (l ⊕ l) (l ⊕ l) ℝ) :
      Matrix.toEuclideanLin (X * Y) = Matrix.toEuclideanLin X ∘ₗ Matrix.toEuclideanLin Y := by
    ext x i
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (X * Y) x i =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) X * Matrix.toEuclideanCLM (𝕜 := ℝ) Y) x i
    rw [map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ))]
  have hinv_lin : Matrix.toEuclideanLin A⁻¹ =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨-Matrix.J l ℝ, hnegJ⟩ :
        EuclideanSpace ℝ (l ⊕ l) →ₗ[ℝ] EuclideanSpace ℝ (l ⊕ l)) ∘ₗ
        (Matrix.toEuclideanLin Aᵀ ∘ₗ
          (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Matrix.J l ℝ, hJ⟩ :
            EuclideanSpace ℝ (l ⊕ l) →ₗ[ℝ] EuclideanSpace ℝ (l ⊕ l))) := by
    rw [SymplecticGroup.inv_eq_symplectic_inv A hA, Matrix.mul_assoc, hmul, hmul,
      ← toEuclideanLin_unitaryGroup_coe ⟨-Matrix.J l ℝ, hnegJ⟩,
      ← toEuclideanLin_unitaryGroup_coe ⟨Matrix.J l ℝ, hJ⟩]
  rw [hinv_lin, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv,
    show Matrix.toEuclideanLin Aᵀ = LinearMap.adjoint (Matrix.toEuclideanLin A) by
      simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A,
    LinearMap.singularValues_adjoint]

/-- Symplectic matrices preserve operator norm under inversion. -/
theorem opNorm_toEuclideanCLM_inv_of_symplectic {l : Type*} [Fintype l] [DecidableEq l]
    {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hA : A ∈ Matrix.symplecticGroup l ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A⁻¹)‖ =
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    singularValues_toEuclideanLin_inv_of_symplectic hA]

/-- Every symplectic matrix on a nonempty index type `l ⊕ l` has operator norm at least `1`. -/
theorem one_le_opNorm_toEuclideanCLM_of_symplectic {l : Type*} [Fintype l] [DecidableEq l]
    [Nonempty l] {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hA : A ∈ Matrix.symplecticGroup l ℝ) :
    1 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  have h1 : (1 : ℝ) = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ := by
    change _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) A‖
    rw [← map_mul, Matrix.nonsing_inv_mul A (SymplecticGroup.symplectic_det hA), map_one]
    exact ContinuousLinearMap.norm_id.symm
  have hid := h1.trans_le (ContinuousLinearMap.opNorm_comp_le _ _)
  rw [opNorm_toEuclideanCLM_inv_of_symplectic hA, ← pow_two] at hid
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A)]

/-- **Reciprocal symplectic singular-value symmetry**: for `A ∈ Sp(l, ℝ)` (`d = card l`),
`σ k * σ (2 * d - 1 - k) = 1` for `k < 2 * d`, `log (σ (d + j)) = -log (σ (d - 1 - j))` for
`j < d`, and `1 ≤ σ k`, `0 ≤ log (σ k)` for `k < d`. -/
theorem symplectic_singularValues_pair {l : Type*} [Fintype l] [DecidableEq l]
    {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hA : A ∈ Matrix.symplecticGroup l ℝ) :
    let d := Fintype.card l
    let σ := (Matrix.toEuclideanLin A).singularValues
    (∀ k < 2 * d, σ k * σ (2 * d - 1 - k) = 1) ∧
      (∀ j < d, Real.log (σ (d + j)) = -Real.log (σ (d - 1 - j))) ∧
      (∀ k < d, 1 ≤ σ k ∧ 0 ≤ Real.log (σ k)) := by
  intro d σ
  let T := Matrix.toEuclideanCLE A (SymplecticGroup.symplectic_det hA).ne_zero
  have hT_coe : (T : EuclideanSpace ℝ (l ⊕ l) →ₗ[ℝ] EuclideanSpace ℝ (l ⊕ l)) =
      Matrix.toEuclideanLin A := by ext x i; simp [T, Matrix.toEuclideanCLE_apply]
  have hTsymm_coe : (T.symm : EuclideanSpace ℝ (l ⊕ l) →ₗ[ℝ] EuclideanSpace ℝ (l ⊕ l)) =
      Matrix.toEuclideanLin A⁻¹ := by ext x i; simp [T, Matrix.toEuclideanCLE_symm_apply]
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (l ⊕ l)) = 2 * d := by
    rw [finrank_euclideanSpace, Fintype.card_sum, two_mul]
  have hσ_pos (k : ℕ) (hk : k < 2 * d) : 0 < σ k :=
    (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos
      (T := Matrix.toEuclideanLin A)).mp (hT_coe ▸ T.injective) k (hm.symm ▸ hk)
  have hrecip (k : ℕ) (hk : k < 2 * d) : σ k = (σ (2 * d - 1 - k))⁻¹ := by
    have hrev := singularValues_symm_eq_inv_rev T hm hk
    rwa [hTsymm_coe, hT_coe, singularValues_toEuclideanLin_inv_of_symplectic hA] at hrev
  refine ⟨fun k hk ↦ by rw [hrecip k hk, inv_mul_cancel₀ (hσ_pos _ (by omega)).ne'],
    fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · rw [show d + j = 2 * d - 1 - (d - 1 - j) by omega]
    rw [hrecip _ (by omega), show 2 * d - 1 - (2 * d - 1 - (d - 1 - j)) = d - 1 - j by omega,
      Real.log_inv]
  · have hanti := (Matrix.toEuclideanLin A).singularValues_antitone
      (show k ≤ 2 * d - 1 - k by omega)
    have hmul : σ k * σ (2 * d - 1 - k) = 1 := by
      rw [hrecip k (by omega), inv_mul_cancel₀ (hσ_pos _ (by omega)).ne']
    have hge1 : 1 ≤ σ k := by nlinarith [(hσ_pos k (by omega)).le]
    exact ⟨hge1, Real.log_nonneg hge1⟩

/-- Squared Lyapunov error equals the sum of squared singular values. -/
theorem lyapunovErrorSq_eq_sum_sq_singularValues {l : Type*} [Fintype l] [DecidableEq l]
    (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) :
    lyapunovErrorSq A =
      ∑ k : Fin (2 * Fintype.card l), ((Matrix.toEuclideanLin A).singularValues k) ^ 2 := by
  rw [lyapunovErrorSq_eq_sq_frobenius, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (l ⊕ l)) = 2 * Fintype.card l := by
    rw [finrank_euclideanSpace, Fintype.card_sum, two_mul]
  exact Fintype.sum_equiv (finCongr hm) _ _ fun k ↦ by simp

end SymplecticSingularValues

section ChannelCapacityConvergence

/-- Finite-time Lyapunov channel capacity `C_{L,n} = (1 / n) * log E_{L,n}`. -/
@[expose] noncomputable def channelCapL {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ)
    (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * Real.log (Real.sqrt (lyapunovErrorSq (L n)))

theorem channelCapL_def {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    channelCapL L n = (n : ℝ)⁻¹ * Real.log (Real.sqrt (lyapunovErrorSq (L n))) := rfl

@[simp] theorem channelCapL_zero {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ) :
    channelCapL L 0 = 0 := by simp [channelCapL]

/-- Finite-time reversibility channel capacity `C_{R,n} = (1 / n) * log E_{R,n}`. -/
@[expose] noncomputable def channelCapR {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ)
    (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * Real.log (Real.sqrt (reversibilityErrorSq L n))

theorem channelCapR_def {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    channelCapR L n = (n : ℝ)⁻¹ * Real.log (Real.sqrt (reversibilityErrorSq L n)) := rfl

@[simp] theorem channelCapR_zero {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ) :
    channelCapR L 0 = 0 := by simp [channelCapR]

/-- For any `n ≥ 1`, `lyapunovErrorSq (L n) ≤ reversibilityErrorSq L n`. -/
theorem lyapunovErrorSq_le_reversibilityErrorSq {ι : Type*} [Fintype ι]
    (L : ℕ → Matrix ι ι ℝ) {n : ℕ} (hn : 1 ≤ n) :
    lyapunovErrorSq (L n) ≤ reversibilityErrorSq L n := by
  cases n with
  | zero => omega
  | succ k => rw [reversibilityErrorSq_succ]
              linarith [reversibilityErrorSq_nonneg L k, lyapunovErrorSq_nonneg (L k)]

/-- For a symplectic sequence on a nonempty phase space, `0 ≤ C_{L,n}` for every `n`. -/
theorem channelCapL_nonneg_of_mem_symplecticGroup {l : Type*} [Fintype l] [DecidableEq l]
    [Nonempty l] {L : ℕ → Matrix (l ⊕ l) (l ⊕ l) ℝ}
    (hsp : ∀ k, L k ∈ Matrix.symplecticGroup l ℝ) (n : ℕ) : 0 ≤ channelCapL L n := by
  rw [channelCapL_def]
  have hcard : (1 : ℝ) ≤ Fintype.card l := by exact_mod_cast Fintype.card_pos (α := l)
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Real.log_nonneg (Real.one_le_sqrt.mpr
    (by linarith [two_mul_card_le_lyapunovErrorSq_of_mem_symplecticGroup (hsp n)])))

/-- For `n ≥ 1`, `C_{L,n} ≤ C_{R,n}` on any nonempty symplectic phase space (`Sp(l, ℝ)`). -/
theorem channelCapL_le_channelCapR {l : Type*} [Fintype l] [DecidableEq l] [Nonempty l]
    {L : ℕ → Matrix (l ⊕ l) (l ⊕ l) ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hsp : L n ∈ Matrix.symplecticGroup l ℝ) : channelCapL L n ≤ channelCapR L n := by
  rw [channelCapL_def, channelCapR_def]
  have hcard : (1 : ℝ) ≤ Fintype.card l := by exact_mod_cast Fintype.card_pos (α := l)
  have hL_pos : 0 < lyapunovErrorSq (L n) := by
    linarith [two_mul_card_le_lyapunovErrorSq_of_mem_symplecticGroup hsp]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (Real.sqrt_pos.mpr hL_pos)
    (Real.sqrt_le_sqrt (lyapunovErrorSq_le_reversibilityErrorSq L hn)))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For a symplectic sequence on a nonempty phase space, `0 ≤ C_{R,n}` for every `n`. -/
theorem channelCapR_nonneg_of_mem_symplecticGroup {l : Type*} [Fintype l] [DecidableEq l]
    [Nonempty l] {L : ℕ → Matrix (l ⊕ l) (l ⊕ l) ℝ}
    (hsp : ∀ k, L k ∈ Matrix.symplecticGroup l ℝ) (n : ℕ) : 0 ≤ channelCapR L n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (channelCapL_nonneg_of_mem_symplecticGroup hsp n).trans
      (channelCapL_le_channelCapR hn (hsp n))

private theorem tendsto_log_natCast_div :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private theorem tendsto_const_div_natCast (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * (n : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv] using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- **Asymptotic equivalence of `C_{L,n}` and operator-norm growth**. -/
theorem tendsto_channelCapL_of_opNorm {l : Type*} [Fintype l] [DecidableEq l]
    (hl : 1 ≤ Fintype.card l) {L : ℕ → Matrix (l ⊕ l) (l ⊕ l) ℝ}
    (hsp : ∀ k, L k ∈ Matrix.symplecticGroup l ℝ) {lam : ℝ}
    (hnorm : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L n)‖)
      atTop (𝓝 lam)) :
    0 ≤ lam ∧ Tendsto (channelCapL L) atTop (𝓝 lam) := by
  have : Nonempty l := Fintype.card_pos_iff.mp hl
  have hpos (k : ℕ) : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L k)‖ :=
    lt_of_lt_of_le zero_lt_one (one_le_opNorm_toEuclideanCLM_of_symplectic (hsp k))
  have hlam : 0 ≤ lam := ge_of_tendsto hnorm (Eventually.of_forall fun k ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (Real.log_nonneg (one_le_opNorm_toEuclideanCLM_of_symplectic (hsp k))))
  have hdim_pos : (0 : ℝ) < Fintype.card (l ⊕ l) := by rw [Fintype.card_sum]; positivity
  have hlower : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L n)‖ ≤ channelCapL L n :=
    eventually_ge_atTop 1 |>.mono fun n _ ↦ by
      rw [channelCapL_def]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (hpos n)
        (Real.le_sqrt_of_sq_le (opNorm_sq_le_lyapunovErrorSq (L n))))
        (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hupper : ∀ᶠ n : ℕ in atTop, channelCapL L n ≤
      (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L n)‖ +
        Real.log (Real.sqrt (Fintype.card (l ⊕ l))) * (n : ℝ)⁻¹ :=
    eventually_ge_atTop 1 |>.mono fun n _ ↦ by
      rw [channelCapL_def]
      have hEL_pos : 0 < Real.sqrt (lyapunovErrorSq (L n)) := Real.sqrt_pos.mpr
        (lt_of_lt_of_le (pow_pos (hpos n) 2) (opNorm_sq_le_lyapunovErrorSq (L n)))
      have hsq_le : Real.sqrt (lyapunovErrorSq (L n)) ≤
          Real.sqrt (Fintype.card (l ⊕ l)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L n)‖ :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [mul_pow, Real.sq_sqrt hdim_pos.le]
          exact lyapunovErrorSq_le_card_mul_opNorm_sq (L n)⟩
      have hlog := (Real.log_le_log hEL_pos hsq_le).trans_eq
        (Real.log_mul (Real.sqrt_pos.mpr hdim_pos).ne' (hpos n).ne')
      exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
        (by rw [mul_add]; ring)
  have htop_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L n)‖ +
        Real.log (Real.sqrt (Fintype.card (l ⊕ l))) * (n : ℝ)⁻¹) atTop (𝓝 lam) := by
    simpa using hnorm.add
      (tendsto_const_div_natCast (Real.log (Real.sqrt (Fintype.card (l ⊕ l)))))
  exact ⟨hlam, tendsto_of_tendsto_of_tendsto_of_le_of_le' hnorm htop_lim hlower hupper⟩

/-- **Asymptotic equivalence of `C_{R,n}` and operator-norm growth**. -/
theorem tendsto_channelCapR_of_opNorm {l : Type*} [Fintype l] [DecidableEq l]
    (hl : 1 ≤ Fintype.card l) {L : ℕ → Matrix (l ⊕ l) (l ⊕ l) ℝ}
    (hsp : ∀ k, L k ∈ Matrix.symplecticGroup l ℝ) {lam : ℝ}
    (hnorm : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L n)‖)
      atTop (𝓝 lam)) :
    Tendsto (channelCapR L) atTop (𝓝 lam) := by
  have : Nonempty l := Fintype.card_pos_iff.mp hl
  obtain ⟨hlam, hCL⟩ := tendsto_channelCapL_of_opNorm hl hsp hnorm
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hnorm.eventually (eventually_le_nhds (by linarith : lam < lam + ε / 2)))
  let K' := max K 1
  let d2 : ℝ := Fintype.card (l ⊕ l)
  have hd2_pos : 0 < d2 := by simp only [d2, Fintype.card_sum]; positivity
  let C : ℝ := max ((Finset.range K').sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun k ↦ lyapunovErrorSq (L k)) d2
  have hC_pos : 0 < C := lt_of_lt_of_le hd2_pos (le_max_right _ _)
  have hlog_tail : Tendsto (fun n : ℕ ↦
      (2 : ℝ)⁻¹ * (Real.log (2 * C) * (n : ℝ)⁻¹ + Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_div_natCast (Real.log (2 * C))).add tendsto_log_natCast_div)
  rw [Metric.tendsto_atTop] at hCL hlog_tail
  obtain ⟨N₁, hN₁⟩ := hCL (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hlog_tail (ε / 2) (half_pos hε)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hle_L : channelCapL L n ≤ channelCapR L n := channelCapL_le_channelCapR hn1 (hsp n)
  have hlow : lam - ε < channelCapL L n := by linarith [abs_sub_lt_iff.mp (hN₁ n (by omega))]
  have hterm_le (k : ℕ) (hkn : k ≤ n) :
      lyapunovErrorSq (L k) ≤ C * Real.exp (2 * (lam + ε / 2) * n) := by
    by_cases hkK : k < K'
    · exact (Finset.le_sup' (fun j ↦ lyapunovErrorSq (L j)) (Finset.mem_range.mpr hkK)).trans
        ((le_max_left _ d2).trans
          (le_mul_of_one_le_right hC_pos.le (Real.one_le_exp (by positivity))))
    · have hk1 : 1 ≤ k := by omega
      have hlog_k := hK k (by omega)
      have hlog_mul : Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L k)‖ ≤ (lam + ε / 2) * k := by
        rwa [← div_eq_inv_mul, div_le_iff₀ (Nat.cast_pos.mpr hk1)] at hlog_k
      have hnorm_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L k)‖ :=
        lt_of_lt_of_le zero_lt_one (one_le_opNorm_toEuclideanCLM_of_symplectic (hsp k))
      have hnorm_le := (Real.log_le_iff_le_exp hnorm_pos).mp
        (hlog_mul.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkn) (by linarith)))
      have hpow : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L k)‖ ^ 2 ≤
          Real.exp (2 * (lam + ε / 2) * n) :=
        (pow_le_pow_left₀ hnorm_pos.le hnorm_le 2).trans_eq (by
          rw [← Real.exp_nat_mul]; ring_nf)
      exact (lyapunovErrorSq_le_card_mul_opNorm_sq (L k)).trans
        ((mul_le_mul_of_nonneg_left hpow hd2_pos.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  have hER_le : reversibilityErrorSq L n ≤ (2 * C * n) * Real.exp (2 * (lam + ε / 2) * n) := by
    rw [reversibilityErrorSq_eq_sum_range]
    have h1 : ∑ j ∈ Finset.range n, lyapunovErrorSq (L (j + 1)) ≤
        n * (C * Real.exp (2 * (lam + ε / 2) * n)) := by
      simpa using Finset.sum_le_sum (s := Finset.range n) fun j hj ↦
        hterm_le (j + 1) (Finset.mem_range.mp hj)
    have h2 : ∑ k ∈ Finset.range n, lyapunovErrorSq (L (n - 1 - k)) ≤
        n * (C * Real.exp (2 * (lam + ε / 2) * n)) := by
      simpa using Finset.sum_le_sum (s := Finset.range n) fun k _ ↦
        hterm_le (n - 1 - k) (by omega)
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hER_pos : 0 < reversibilityErrorSq L n := by
    have hcard : (1 : ℝ) ≤ Fintype.card l := by exact_mod_cast Fintype.card_pos (α := l)
    linarith [two_mul_card_le_lyapunovErrorSq_of_mem_symplecticGroup (hsp n),
      lyapunovErrorSq_le_reversibilityErrorSq L hn1]
  have hlog_ER : Real.log (Real.sqrt (reversibilityErrorSq L n)) ≤
      (2 : ℝ)⁻¹ * (Real.log (2 * C) + Real.log (n : ℝ)) + (lam + ε / 2) * n := by
    rw [Real.log_sqrt hER_pos.le]
    have hle := Real.log_le_log hER_pos hER_le
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) hn_pos.ne', Real.log_exp] at hle
    linarith
  have hCR_le : channelCapR L n ≤ lam + ε / 2 +
      (2 : ℝ)⁻¹ * (Real.log (2 * C) * (n : ℝ)⁻¹ + Real.log (n : ℝ) / (n : ℝ)) := by
    rw [channelCapR_def]
    refine (mul_le_mul_of_nonneg_left hlog_ER (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    field_simp [hn_pos.ne']; ring
  have htail_lt := hN₂ n (by omega)
  rw [Real.dist_eq, sub_zero] at htail_lt
  have htail_ub := lt_of_le_of_lt (le_abs_self _) htail_lt
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end ChannelCapacityConvergence

section ErgodicAndOseledetsBridge

/-- Matrix-valued tangent cocycle along an arbitrary dynamical system `T : Ω → Ω`. -/
@[expose] def orbitMatrixCocycle {Ω ι : Type*} [Fintype ι] [DecidableEq ι] (T : Ω → Ω)
    (A : Ω → Matrix ι ι ℝ) (ω : Ω) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | n + 1 => A (T^[n] ω) * orbitMatrixCocycle T A ω n

@[simp] theorem orbitMatrixCocycle_zero {Ω ι : Type*} [Fintype ι] [DecidableEq ι] (T : Ω → Ω)
    (A : Ω → Matrix ι ι ℝ) (ω : Ω) : orbitMatrixCocycle T A ω 0 = 1 := rfl

@[simp] theorem orbitMatrixCocycle_succ {Ω ι : Type*} [Fintype ι] [DecidableEq ι] (T : Ω → Ω)
    (A : Ω → Matrix ι ι ℝ) (ω : Ω) (n : ℕ) :
    orbitMatrixCocycle T A ω (n + 1) = A (T^[n] ω) * orbitMatrixCocycle T A ω n := rfl

theorem orbitMatrixCocycle_mem_symplecticGroup {Ω l : Type*} [Fintype l] [DecidableEq l]
    (T : Ω → Ω) (A : Ω → Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup l ℝ) (ω : Ω) (n : ℕ) :
    orbitMatrixCocycle T A ω n ∈ Matrix.symplecticGroup l ℝ := by
  induction n with
  | zero => exact (Matrix.symplecticGroup l ℝ).one_mem
  | succ n ih => exact (Matrix.symplecticGroup l ℝ).mul_mem (hsp _) ih

/-- Lift a symplectic matrix family `A` to continuous linear automorphisms on
`EuclideanSpace ℝ (l ⊕ l)`. -/
noncomputable def symplecticCocycleCLE {Ω l : Type*} [Fintype l] [DecidableEq l]
    (A : Ω → Matrix (l ⊕ l) (l ⊕ l) ℝ) (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup l ℝ) (ω : Ω) :
    EuclideanSpace ℝ (l ⊕ l) ≃L[ℝ] EuclideanSpace ℝ (l ⊕ l) :=
  Matrix.toEuclideanCLE (A ω) (SymplecticGroup.symplectic_det (hsp ω)).ne_zero

theorem coe_symplecticCocycleCLE {Ω l : Type*} [Fintype l] [DecidableEq l]
    (A : Ω → Matrix (l ⊕ l) (l ⊕ l) ℝ) (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup l ℝ) (ω : Ω) :
    (symplecticCocycleCLE A hsp ω :
      EuclideanSpace ℝ (l ⊕ l) →L[ℝ] EuclideanSpace ℝ (l ⊕ l)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω) :=
  Matrix.coe_toEuclideanCLE (A ω) (SymplecticGroup.symplectic_det (hsp ω)).ne_zero

theorem coe_symplecticCocycleCLE_symm {Ω l : Type*} [Fintype l] [DecidableEq l]
    (A : Ω → Matrix (l ⊕ l) (l ⊕ l) ℝ) (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup l ℝ) (ω : Ω) :
    ((symplecticCocycleCLE A hsp ω).symm :
      EuclideanSpace ℝ (l ⊕ l) →L[ℝ] EuclideanSpace ℝ (l ⊕ l)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)⁻¹ := by
  ext x i
  change (Matrix.toEuclideanCLE (A ω) _).symm x i = Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)⁻¹ x i
  rw [Matrix.toEuclideanCLE_symm_apply, Matrix.toEuclideanCLM_apply]

theorem operatorCocycle_symplecticCocycleCLE {Ω l : Type*} [Fintype l] [DecidableEq l]
    (T : Ω → Ω) (A : Ω → Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup l ℝ) (n : ℕ) (ω : Ω) :
    MeasureTheory.operatorCocycle T (symplecticCocycleCLE A hsp) n ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (orbitMatrixCocycle T A ω n) := by
  induction n with
  | zero =>
    rw [MeasureTheory.operatorCocycle_zero, orbitMatrixCocycle_zero]
    exact (map_one (Matrix.toEuclideanCLM (𝕜 := ℝ))).symm
  | succ n ih =>
    rw [MeasureTheory.operatorCocycle_succ, orbitMatrixCocycle_succ, ih, coe_symplecticCocycleCLE]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (A (T^[n] ω))) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (orbitMatrixCocycle T A ω n)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A (T^[n] ω) * orbitMatrixCocycle T A ω n)
    rw [← map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ))]

private theorem symplecticCocycleCLE_hypotheses {Ω l : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype l] [DecidableEq l] (A : Ω → Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup l ℝ)
    (hA : AEStronglyMeasurable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)) μ)
    (hint : Integrable (fun ω ↦ Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)‖) μ) :
    AEStronglyMeasurable (fun ω ↦ (symplecticCocycleCLE A hsp ω :
      EuclideanSpace ℝ (l ⊕ l) →L[ℝ] EuclideanSpace ℝ (l ⊕ l))) μ ∧
    Integrable (fun ω ↦ Real.log ‖(symplecticCocycleCLE A hsp ω :
      EuclideanSpace ℝ (l ⊕ l) →L[ℝ] EuclideanSpace ℝ (l ⊕ l))‖) μ ∧
    Integrable (fun ω ↦ Real.log ‖((symplecticCocycleCLE A hsp ω).symm :
      EuclideanSpace ℝ (l ⊕ l) →L[ℝ] EuclideanSpace ℝ (l ⊕ l))‖) μ :=
  ⟨by simpa only [coe_symplecticCocycleCLE] using hA,
   by simpa only [coe_symplecticCocycleCLE] using hint,
   hint.congr (Eventually.of_forall fun ω ↦ by
     dsimp only
     rw [coe_symplecticCocycleCLE_symm, opNorm_toEuclideanCLM_inv_of_symplectic (hsp ω)])⟩

/-- **Furstenberg–Kesten bridge**: for finite-measure-preserving `T` and measurable,
log-integrable symplectic cocycle `A`, `C_{L,n}` and `C_{R,n}` converge `μ`-a.e. to
`MeasureTheory.topLyapunovExponent`. -/
theorem ae_tendsto_channelCap_topLyapunovExponent {Ω l : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    [Fintype l] [DecidableEq l] (hl : 1 ≤ Fintype.card l)
    (A : Ω → Matrix (l ⊕ l) (l ⊕ l) ℝ) (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup l ℝ)
    (hA : AEStronglyMeasurable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)) μ)
    (hint : Integrable (fun ω ↦ Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)‖) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (channelCapL (orbitMatrixCocycle T A ω)) atTop
        (𝓝 (MeasureTheory.topLyapunovExponent T (symplecticCocycleCLE A hsp) μ ω)) ∧
      Tendsto (channelCapR (orbitMatrixCocycle T A ω)) atTop
        (𝓝 (MeasureTheory.topLyapunovExponent T (symplecticCocycleCLE A hsp) μ ω)) := by
  obtain ⟨hA', hint_A', hint_symm'⟩ := symplecticCocycleCLE_hypotheses A hsp hA hint
  have : Nonempty l := Fintype.card_pos_iff.mp hl
  have : Nonempty (l ⊕ l) := inferInstance
  filter_upwards [MeasureTheory.ae_tendsto_logOperatorCocycle_div_topLyapunovExponent
    hT hA' hint_A' hint_symm'] with ω hω
  have hnorm : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (orbitMatrixCocycle T A ω n)‖)
      atTop (𝓝 (MeasureTheory.topLyapunovExponent T (symplecticCocycleCLE A hsp) μ ω)) :=
    hω.congr fun n ↦ by
      rw [MeasureTheory.logOperatorCocycle_def, operatorCocycle_symplecticCocycleCLE,
        div_eq_inv_mul]
  exact ⟨(tendsto_channelCapL_of_opNorm hl (orbitMatrixCocycle_mem_symplecticGroup T A hsp ω)
      hnorm).2,
    tendsto_channelCapR_of_opNorm hl (orbitMatrixCocycle_mem_symplecticGroup T A hsp ω) hnorm⟩

/-- **Ergodic channel-capacity bridge**: under an ergodic probability-preserving map `T`, both
`C_{L,n}` and `C_{R,n}` converge `μ`-a.e. to `subadditiveConstant`. -/
theorem ergodic_ae_tendsto_channelCap_subadditiveConstant {Ω l : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Ergodic T μ)
    [Fintype l] [DecidableEq l] (hl : 1 ≤ Fintype.card l)
    (A : Ω → Matrix (l ⊕ l) (l ⊕ l) ℝ) (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup l ℝ)
    (hA : AEStronglyMeasurable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)) μ)
    (hint : Integrable (fun ω ↦ Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)‖) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (channelCapL (orbitMatrixCocycle T A ω)) atTop
        (𝓝 (MeasureTheory.subadditiveConstant
          (MeasureTheory.logOperatorCocycle T (symplecticCocycleCLE A hsp)) μ)) ∧
      Tendsto (channelCapR (orbitMatrixCocycle T A ω)) atTop
        (𝓝 (MeasureTheory.subadditiveConstant
          (MeasureTheory.logOperatorCocycle T (symplecticCocycleCLE A hsp)) μ)) := by
  obtain ⟨hA', hint_A', hint_symm'⟩ := symplecticCocycleCLE_hypotheses A hsp hA hint
  have : Nonempty l := Fintype.card_pos_iff.mp hl
  have : Nonempty (l ⊕ l) := inferInstance
  filter_upwards [ae_tendsto_channelCap_topLyapunovExponent hT.toMeasurePreserving hl A hsp hA
    hint, hT.topLyapunovExponent_ae_eq_subadditiveConstant hA' hint_A' hint_symm'] with
    ω hlim hconst
  rwa [← hconst]

/-- **2D Oseledets symmetry for area-preserving planar cocycles (`|det(A ω)| = 1`)**: `chiTop +
chiBot = 0` in integral and `μ`-a.e., hence `0 ≤ chiTop` and `chiBot = -chiTop` a.e. -/
theorem ae_chiTop_add_chiBot_eq_zero_of_abs_det_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ)
    {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : AEStronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) μ)
    (hint : Integrable
      (fun ω ↦ Real.log ‖(A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)
    (hdet : ∀ ω, |LinearMap.det
      (A ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| = 1) :
    (∫ ω, (MeasureTheory.chiTop T A μ ω + MeasureTheory.chiBot T A μ ω) ∂μ = 0) ∧
      (∀ᵐ ω ∂μ,
        MeasureTheory.chiTop T A μ ω + MeasureTheory.chiBot T A μ ω = 0 ∧
        0 ≤ MeasureTheory.chiTop T A μ ω ∧
        MeasureTheory.chiBot T A μ ω = -MeasureTheory.chiTop T A μ ω) := by
  have hint_symm : Integrable (fun ω ↦ Real.log
      ‖((A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ :=
    hint.congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [(A ω).norm_symm_euclidean_fin_two, hdet ω, div_one])
  have hint_sum : ∫ ω, (MeasureTheory.chiTop T A μ ω + MeasureTheory.chiBot T A μ ω) ∂μ = 0 := by
    rw [MeasureTheory.integral_chiTop_add_chiBot hT hA hint hint_symm]; simp [hdet]
  have hdet_cocycle (n : ℕ) (ω : Ω) : |LinearMap.det (MeasureTheory.linearEquivCocycle T A n ω :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| = 1 := by
    induction n with
    | zero =>
      change |LinearMap.det (LinearMap.id :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| = 1; simp
    | succ n ih =>
      have hcomp : (MeasureTheory.linearEquivCocycle T A (n + 1) ω :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          (A ((T : Ω → Ω)^[n] ω) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
            (MeasureTheory.linearEquivCocycle T A n ω :
              EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
      rw [hcomp, LinearMap.det_comp, abs_mul, hdet _, ih, mul_one]
  refine ⟨hint_sum, ?_⟩
  filter_upwards [MeasureTheory.ae_tendsto_log_norm_cocycle_div hT hA hint hint_symm,
    MeasureTheory.ae_tendsto_log_conorm_cocycle_div hT hA hint hint_symm,
    MeasureTheory.chiBot_le_chiTop_ae hT hA hint hint_symm] with ω hω_top hω_bot hω_le
  have hsum_lim := hω_top.add hω_bot
  have hzero_seq (n : ℕ) :
      Real.log ‖MeasureTheory.operatorCocycle T A n ω‖ / (n : ℝ) +
        -Real.log ‖((MeasureTheory.linearEquivCocycle T A n ω).symm :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ) = 0 := by
    have hlog := ContinuousLinearEquiv.log_abs_det_euclidean_fin_two
      (MeasureTheory.linearEquivCocycle T A n ω)
    rw [hdet_cocycle n ω, Real.log_one] at hlog
    have hnorm : Real.log ‖MeasureTheory.operatorCocycle T A n ω‖ =
        Real.log ‖((MeasureTheory.linearEquivCocycle T A n ω).symm :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ := by
      change Real.log ‖(MeasureTheory.linearEquivCocycle T A n ω :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ = _
      linarith
    rw [hnorm]; ring
  simp_rw [hzero_seq] at hsum_lim
  have hadd : MeasureTheory.chiTop T A μ ω + MeasureTheory.chiBot T A μ ω = 0 :=
    tendsto_nhds_unique hsum_lim tendsto_const_nhds
  exact ⟨hadd, by linarith, by linarith⟩

/-- Canonical linear isometric isomorphism `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ≃ₗᵢ[ℝ]
EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def finOneSumEquiv :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 1 ⊕ Fin 1) ℝ).equiv
    (EuclideanSpace.basisFun (Fin 2) ℝ) finSumFinEquiv

/-- Conjugate a `Sp(Fin 1, ℝ)` cocycle to a continuous linear automorphism cocycle on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def symplecticFinOneToE2 {Ω : Type*}
    (A : Ω → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup (Fin 1) ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  finOneSumEquiv.toContinuousLinearEquiv.symm.trans
    ((symplecticCocycleCLE A hsp ω).trans finOneSumEquiv.toContinuousLinearEquiv)

/-- **2D Oseledets symmetry for `Sp(Fin 1, ℝ)` cocycles**: every symplectic matrix cocycle in 2D
induces a unit-determinant planar cocycle with `chiTop + chiBot = 0`, `0 ≤ chiTop`, and
`chiBot = -chiTop` a.e. -/
theorem ae_chiTop_add_chiBot_eq_zero_of_symplecticGroup {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ)
    (A : Ω → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (hsp : ∀ ω, A ω ∈ Matrix.symplecticGroup (Fin 1) ℝ)
    (hA : AEStronglyMeasurable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)) μ)
    (hint : Integrable (fun ω ↦ Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)‖) μ) :
    ∀ᵐ ω ∂μ,
      MeasureTheory.chiTop T (symplecticFinOneToE2 A hsp) μ ω +
        MeasureTheory.chiBot T (symplecticFinOneToE2 A hsp) μ ω = 0 ∧
      0 ≤ MeasureTheory.chiTop T (symplecticFinOneToE2 A hsp) μ ω ∧
      MeasureTheory.chiBot T (symplecticFinOneToE2 A hsp) μ ω =
        -MeasureTheory.chiTop T (symplecticFinOneToE2 A hsp) μ ω := by
  let E11 := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let M (ω : Ω) : E11 →L[ℝ] E11 := Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)
  let S (ω : Ω) : E2 →L[ℝ] E2 := (symplecticFinOneToE2 A hsp ω : E2 →L[ℝ] E2)
  have hcoe (ω : Ω) : S ω = (finOneSumEquiv.toContinuousLinearEquiv : E11 →L[ℝ] E2).comp
      ((M ω).comp (finOneSumEquiv.toContinuousLinearEquiv.symm : E2 →L[ℝ] E11)) := by
    ext x i
    exact congrArg (fun z ↦ finOneSumEquiv z i)
      (DFunLike.congr_fun (coe_symplecticCocycleCLE A hsp ω) (finOneSumEquiv.symm x))
  have hA2 : AEStronglyMeasurable (fun ω ↦ S ω) μ := by
    simp_rw [hcoe]
    exact (Continuous.clm_comp continuous_const
      (Continuous.clm_comp continuous_id continuous_const)).comp_aestronglyMeasurable hA
  have hnorm_eq (ω : Ω) : ‖S ω‖ = ‖M ω‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
    · rw [hcoe ω]; change ‖finOneSumEquiv (M ω (finOneSumEquiv.symm x))‖ ≤ _
      simpa [finOneSumEquiv.norm_map, finOneSumEquiv.symm.norm_map] using
        (M ω).le_opNorm (finOneSumEquiv.symm x)
    · have hy : ‖M ω y‖ = ‖S ω (finOneSumEquiv y)‖ := by
        rw [hcoe ω]; change _ = ‖finOneSumEquiv (M ω (finOneSumEquiv.symm (finOneSumEquiv y)))‖
        simp [finOneSumEquiv.norm_map]
      rw [hy]; simpa [finOneSumEquiv.norm_map] using (S ω).le_opNorm (finOneSumEquiv y)
  have hint2 : Integrable (fun ω ↦ Real.log ‖S ω‖) μ :=
    hint.congr (Eventually.of_forall fun ω ↦ by dsimp only; rw [hnorm_eq ω])
  have hdet (ω : Ω) : |LinearMap.det (symplecticFinOneToE2 A hsp ω : E2 →ₗ[ℝ] E2)| = 1 := by
    have hconj : (symplecticFinOneToE2 A hsp ω : E2 →ₗ[ℝ] E2) =
        (finOneSumEquiv.toLinearEquiv : E11 →ₗ[ℝ] E2) ∘ₗ
          (symplecticCocycleCLE A hsp ω : E11 →ₗ[ℝ] E11) ∘ₗ
          (finOneSumEquiv.toLinearEquiv.symm : E2 →ₗ[ℝ] E11) := by ext x i; rfl
    have hlin : (symplecticCocycleCLE A hsp ω : E11 →ₗ[ℝ] E11) = (M ω : E11 →ₗ[ℝ] E11) := by
      ext x i; exact congrArg (fun f ↦ f x i) (coe_symplecticCocycleCLE A hsp ω)
    rw [hconj, LinearMap.det_conj, hlin, ← ContinuousLinearMap.det,
      Matrix.det_toEuclideanCLM (A ω), SymplecticGroup.det_eq_one (hsp ω), abs_one]
  exact (ae_chiTop_add_chiBot_eq_zero_of_abs_det_eq_one hT hA2 hint2 hdet).2

end ErgodicAndOseledetsBridge

section ErratumL634

/-- Exponential growth-rate limit `(E_{L,n}^2)^{1 / (2n)} → exp(λ)` for symplectic
cocycles. -/
theorem tendsto_rpow_lyapunovErrorSq_eq_exp {l : Type*} [Fintype l] [DecidableEq l]
    (hl : 1 ≤ Fintype.card l) {L : ℕ → Matrix (l ⊕ l) (l ⊕ l) ℝ}
    (hsp : ∀ k, L k ∈ Matrix.symplecticGroup l ℝ) {lam : ℝ}
    (hnorm : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L n)‖)
      atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦ (lyapunovErrorSq (L n)) ^ ((2 * (n : ℝ))⁻¹))
      atTop (𝓝 (Real.exp lam)) := by
  have : Nonempty l := Fintype.card_pos_iff.mp hl
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (channelCapL L n)) atTop (𝓝 (Real.exp lam)) :=
    (Real.continuous_exp.tendsto lam).comp (tendsto_channelCapL_of_opNorm hl hsp hnorm).2
  refine hexp.congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
  have hcard : (1 : ℝ) ≤ Fintype.card l := by exact_mod_cast Fintype.card_pos (α := l)
  have hL_pos : 0 < lyapunovErrorSq (L n) := by
    linarith [two_mul_card_le_lyapunovErrorSq_of_mem_symplecticGroup (hsp n)]
  dsimp only
  rw [channelCapL_def, Real.log_sqrt hL_pos.le]
  have hrpow : Real.exp ((n : ℝ)⁻¹ * (Real.log (lyapunovErrorSq (L n)) / 2)) =
      Real.exp (Real.log (lyapunovErrorSq (L n)) * (2 * (n : ℝ))⁻¹) := by ring_nf
  rw [hrpow, Real.rpow_def_of_pos hL_pos]

private lemma e11_norm_sq (w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖w‖ ^ 2 = w (Sum.inl 0) ^ 2 + w (Sum.inr 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [Real.norm_eq_abs, sq_abs]

private lemma opNorm_fromBlocks_diag_one {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks
      (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)))‖ = a := by
  let M := Matrix.fromBlocks
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hcoords (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) M x (Sum.inl 0) = a * x (Sum.inl 0) ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) M x (Sum.inr 0) = b * x (Sum.inr 0) := by
    rw [Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
      Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [M]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (hb.trans hba) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 ≤ (a * ‖x‖) ^ 2 := by
      rw [e11_norm_sq, (hcoords x).1, (hcoords x).2, mul_pow, mul_pow, mul_pow, e11_norm_sq x]
      nlinarith [pow_le_pow_left₀ hb hba 2, sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 0))]
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (hb.trans hba) (norm_nonneg x))]
      using Real.sqrt_le_sqrt hsq
  · let e₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := EuclideanSpace.single (Sum.inl 0) 1
    have hAe₀ : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M e₀‖ = a := by
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M e₀‖ ^ 2 = a ^ 2 := by
        rw [e11_norm_sq, (hcoords e₀).1, (hcoords e₀).2]; simp [e₀]
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) M e₀), hb.trans hba]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm e₀
    rwa [show ‖e₀‖ = 1 by simp [e₀], hAe₀, mul_one] at hle

/-- Explicit `SL(2, ℝ) = Sp(Fin 1, ℝ)` counterexamples showing `(E_{L,n})^{1/n}` converges to
`exp(λ)` rather than `λ`, refuted both at the identity (`λ = 0`, `1 ≠ 0`) and at a hyperbolic
diagonal matrix (`λ = log 2`, `2 ≠ log 2`). -/
theorem l634_paper_limit_counterexample :
    ∃ (A₁ A₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      A₁ ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧ A₂ ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧
      (Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ ^ n)‖)
        atTop (𝓝 0) ∧
       Tendsto (fun n : ℕ ↦ (lyapunovErrorSq (A₁ ^ n)) ^ ((2 * (n : ℝ))⁻¹)) atTop (𝓝 1) ∧
       (1 : ℝ) ≠ 0) ∧
      (Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₂ ^ n)‖)
        atTop (𝓝 (Real.log 2)) ∧
       Tendsto (fun n : ℕ ↦ (lyapunovErrorSq (A₂ ^ n)) ^ ((2 * (n : ℝ))⁻¹)) atTop (𝓝 2) ∧
       (2 : ℝ) ≠ Real.log 2) := by
  let A₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  let A₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • 1) 0 0 ((2 : ℝ)⁻¹ • 1)
  have hA₁_sp : A₁ ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
    (Matrix.symplecticGroup (Fin 1) ℝ).one_mem
  have hA₂_sp : A₂ ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
    apply SymplecticGroup.fromBlocks_diagonal_mem; simp
  have hnorm1 : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ ^ n)‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show A₁ ^ n = 1 from one_pow n, map_one (Matrix.toEuclideanCLM (𝕜 := ℝ))]
    change (0 : ℝ) = (n : ℝ)⁻¹ *
      Real.log ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))‖
    rw [ContinuousLinearMap.norm_id, Real.log_one, mul_zero]
  have hpow_A₂ (n : ℕ) : A₂ ^ n =
      Matrix.fromBlocks ((2 ^ n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
        (((2 : ℝ)⁻¹ ^ n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    induction n with
    | zero => simp [A₂]
    | succ n ih =>
      rw [pow_succ, ih]; simp only [A₂, Matrix.fromBlocks_multiply]
      simp [pow_succ, smul_smul, mul_comm]
  have hnorm2 : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₂ ^ n)‖)
      atTop (𝓝 (Real.log 2)) := by
    refine tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hpow_le : ((2 : ℝ)⁻¹ ^ n) ≤ (2 ^ n : ℝ) := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    dsimp only
    rw [hpow_A₂ n, opNorm_fromBlocks_diag_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n) hpow_le,
      Real.log_pow]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hr1 := tendsto_rpow_lyapunovErrorSq_eq_exp (by simp : 1 ≤ Fintype.card (Fin 1))
    (fun k ↦ pow_mem hA₁_sp k) hnorm1
  have hr2 := tendsto_rpow_lyapunovErrorSq_eq_exp (by simp : 1 ≤ Fintype.card (Fin 1))
    (fun k ↦ pow_mem hA₂_sp k) hnorm2
  rw [Real.exp_zero] at hr1; rw [Real.exp_log (by norm_num)] at hr2
  exact ⟨A₁, A₂, hA₁_sp, hA₂_sp, ⟨hnorm1, hr1, one_ne_zero⟩, ⟨hnorm2, hr2, by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩⟩

end ErratumL634

section ShadowOrbitAndBlocks

/-- Finite-difference shadow-orbit vector `w_j(n) = (M^n(x₀ + δ e_j) - M^n(x₀)) / δ`. -/
@[expose] noncomputable def shadowOrbitVec {ι : Type*} [Fintype ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x₀ : EuclideanSpace ℝ ι)
    (n : ℕ) (δ : ℝ) (j : ι) : EuclideanSpace ℝ ι :=
  δ⁻¹ • (M^[n] (x₀ + δ • EuclideanSpace.basisFun ι ℝ j) - M^[n] x₀)

theorem shadowOrbitVec_def {ι : Type*} [Fintype ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x₀ : EuclideanSpace ℝ ι)
    (n : ℕ) (δ : ℝ) (j : ι) :
    shadowOrbitVec M x₀ n δ j =
      δ⁻¹ • (M^[n] (x₀ + δ • EuclideanSpace.basisFun ι ℝ j) - M^[n] x₀) := rfl

/-- Shadow-orbit finite-difference squared Lyapunov error `∑_j ‖w_j(n)‖^2`. -/
@[expose] noncomputable def shadowLyapunovErrorSq {ι : Type*} [Fintype ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x₀ : EuclideanSpace ℝ ι)
    (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ j : ι, ‖shadowOrbitVec M x₀ n δ j‖ ^ 2

theorem shadowLyapunovErrorSq_def {ι : Type*} [Fintype ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x₀ : EuclideanSpace ℝ ι)
    (n : ℕ) (δ : ℝ) :
    shadowLyapunovErrorSq M x₀ n δ = ∑ j : ι, ‖shadowOrbitVec M x₀ n δ j‖ ^ 2 := rfl

/-- **Shadow-orbit tangent-column convergence**: `w_j(n) → L_n(x₀) e_j` as `δ → 0`. -/
theorem tendsto_shadowOrbitVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (x₀ : EuclideanSpace ℝ ι) (n : ℕ) (j : ι) :
    Tendsto (fun δ : ℝ ↦ shadowOrbitVec M x₀ n δ j) (𝓝[≠] 0)
      (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixCocycle M DM x₀ n)
        (EuclideanSpace.basisFun ι ℝ j))) := by
  rw [toEuclideanCLM_matrixCocycle]
  exact tendsto_forwardInitialNoisy_div hM x₀ (EuclideanSpace.basisFun ι ℝ j) n

private theorem tendsto_finset_sum_real {α ι : Type*} {f : ι → α → ℝ}
    {a : ι → ℝ} {F : Filter α} (s : Finset ι) (h : ∀ i ∈ s, Tendsto (f i) F (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Shadow-orbit Lyapunov error convergence**: `∑_j ‖w_j(n)‖^2 → E_{L,n}^2` as `δ → 0`. -/
theorem tendsto_shadowLyapunovErrorSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (x₀ : EuclideanSpace ℝ ι) (n : ℕ) :
    Tendsto (fun δ : ℝ ↦ shadowLyapunovErrorSq M x₀ n δ) (𝓝[≠] 0)
      (𝓝 (lyapunovErrorSq (matrixCocycle M DM x₀ n))) := by
  rw [← lyapunovErrorSq_eq_sum_orthonormalBasis (matrixCocycle M DM x₀ n)
    (EuclideanSpace.basisFun ι ℝ)]
  exact tendsto_finset_sum_real Finset.univ fun j _ ↦
    ((continuous_norm.pow 2).tendsto _).comp (tendsto_shadowOrbitVec hM x₀ n j)

theorem lyapunovErrorSq_pos_iff {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    0 < lyapunovErrorSq B ↔ B ≠ 0 := by
  rw [lyapunovErrorSq_eq_sum_sq]
  refine ⟨fun h hB ↦ by subst hB; simp at h, fun hB ↦ ?_⟩
  by_contra hle
  rw [not_lt] at hle
  refine hB (Matrix.ext fun i j ↦ ?_)
  have hsq : B i j ^ 2 ≤ ∑ a : ι, ∑ b : ι, B a b ^ 2 :=
    (Finset.single_le_sum (fun b _ ↦ sq_nonneg (B i b)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (B a b))
        (Finset.mem_univ i))
  simp only [Matrix.zero_apply]
  nlinarith [sq_nonneg (B i j)]

/-- **Block-diagonal Lyapunov error additivity**: for `fromBlocks A 0 0 B`,
`E_L^2(fromBlocks A 0 0 B) = E_L^2(A) + E_L^2(B) ≥ E_L^2(A)`, strictly whenever `B ≠ 0`. -/
theorem lyapunovErrorSq_fromBlocks_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₂ ℝ) :
    lyapunovErrorSq (Matrix.fromBlocks A 0 0 B) = lyapunovErrorSq A + lyapunovErrorSq B ∧
      lyapunovErrorSq A ≤ lyapunovErrorSq (Matrix.fromBlocks A 0 0 B) ∧
      (B ≠ 0 → lyapunovErrorSq A < lyapunovErrorSq (Matrix.fromBlocks A 0 0 B)) := by
  have heq :
      lyapunovErrorSq (Matrix.fromBlocks A 0 0 B) = lyapunovErrorSq A + lyapunovErrorSq B := by
    simp only [lyapunovErrorSq_eq_sum_sq, Fintype.sum_sum_type]; simp [Matrix.fromBlocks]
  exact ⟨heq, by rw [heq]; linarith [lyapunovErrorSq_nonneg B],
    fun hB ↦ by rw [heq]; linarith [(lyapunovErrorSq_pos_iff B).mpr hB]⟩

end ShadowOrbitAndBlocks

section ShannonHartleyAndPhaseAvg

/-- Base-2 Shannon–Hartley information rate `(1 / t) * log₂(Y(t) / X(t))`. -/
@[expose] noncomputable def shannonHartleyRate (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * Real.logb 2 (Y t / X t)

theorem shannonHartleyRate_def (X Y : ℝ → ℝ) (t : ℝ) :
    shannonHartleyRate X Y t = t⁻¹ * Real.logb 2 (Y t / X t) := rfl

theorem shannonHartleyRate_eq_log_div_log_two (X Y : ℝ → ℝ) (t : ℝ) :
    shannonHartleyRate X Y t = (t⁻¹ * Real.log (Y t / X t)) / Real.log 2 := by
  rw [shannonHartleyRate_def, Real.logb]; ring

/-- Phase-space average Lyapunov channel capacity `μ(E)⁻¹ ∫_E C_{L,n}(x) dμ`. -/
@[expose] noncomputable def phaseAvgChannelCapL {X : Type*} [MeasurableSpace X] {ι : Type*}
    [Fintype ι] (μ : Measure X) (Ecal : Set X) (L : X → ℕ → Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  (μ Ecal).toReal⁻¹ * ∫ x in Ecal, channelCapL (L x) n ∂μ

theorem phaseAvgChannelCapL_def {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    (μ : Measure X) (Ecal : Set X) (L : X → ℕ → Matrix ι ι ℝ) (n : ℕ) :
    phaseAvgChannelCapL μ Ecal L n =
      (μ Ecal).toReal⁻¹ * ∫ x in Ecal, channelCapL (L x) n ∂μ := rfl

/-- Phase-space average reversibility channel capacity `μ(E)⁻¹ ∫_E C_{R,n}(x) dμ`. -/
@[expose] noncomputable def phaseAvgChannelCapR {X : Type*} [MeasurableSpace X] {ι : Type*}
    [Fintype ι] (μ : Measure X) (Ecal : Set X) (L : X → ℕ → Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  (μ Ecal).toReal⁻¹ * ∫ x in Ecal, channelCapR (L x) n ∂μ

theorem phaseAvgChannelCapR_def {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    (μ : Measure X) (Ecal : Set X) (L : X → ℕ → Matrix ι ι ℝ) (n : ℕ) :
    phaseAvgChannelCapR μ Ecal L n =
      (μ Ecal).toReal⁻¹ * ∫ x in Ecal, channelCapR (L x) n ∂μ := rfl

/-- Phase-space averaged capacity inequality `c ≤ ⟨C_{L,n}⟩ ≤ ⟨C_{R,n}⟩`. -/
theorem phaseAvgChannelCapL_le_phaseAvgChannelCapR {X : Type*} [MeasurableSpace X]
    {l : Type*} [Fintype l] [DecidableEq l] [Nonempty l] {μ : Measure X} {Ecal : Set X}
    (hEcal_pos : 0 < μ Ecal) (hEcal_top : μ Ecal < ⊤)
    {L : X → ℕ → Matrix (l ⊕ l) (l ⊕ l) ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hsp : ∀ x ∈ Ecal, L x n ∈ Matrix.symplecticGroup l ℝ)
    (hIntL : IntegrableOn (fun x ↦ channelCapL (L x) n) Ecal μ)
    (hIntR : IntegrableOn (fun x ↦ channelCapR (L x) n) Ecal μ) :
    (n : ℝ)⁻¹ * Real.log (Real.sqrt (2 * Fintype.card l)) ≤ phaseAvgChannelCapL μ Ecal L n ∧
      phaseAvgChannelCapL μ Ecal L n ≤ phaseAvgChannelCapR μ Ecal L n := by
  have hvol_pos : 0 < (μ Ecal).toReal := ENNReal.toReal_pos hEcal_pos.ne' hEcal_top.ne
  have hcard : (1 : ℝ) ≤ Fintype.card l := by exact_mod_cast Fintype.card_pos (α := l)
  let c : ℝ := (n : ℝ)⁻¹ * Real.log (Real.sqrt (2 * Fintype.card l))
  have hc_nonneg : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Real.log_nonneg (Real.one_le_sqrt.mpr (by linarith)))
  have hpt_low (x : X) (hx : x ∈ Ecal) : c ≤ channelCapL (L x) n := by
    rw [channelCapL_def]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt (two_mul_card_le_lyapunovErrorSq_of_mem_symplecticGroup (hsp x hx))))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hint_low := MeasureTheory.setIntegral_mono_of_nonneg (fun _ _ ↦ hc_nonneg) hpt_low hIntL
  have hconst_int : ∫ _x in Ecal, c ∂μ = (μ Ecal).toReal * c := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]; rfl
  have hlow : c ≤ phaseAvgChannelCapL μ Ecal L n := by
    rw [phaseAvgChannelCapL_def]
    have hmul := mul_le_mul_of_nonneg_left hint_low (inv_nonneg.mpr hvol_pos.le)
    rw [hconst_int] at hmul
    simpa [hvol_pos.ne'] using hmul
  have hint_mono := MeasureTheory.setIntegral_mono_of_nonneg
    (fun x hx ↦ hc_nonneg.trans (hpt_low x hx))
    (fun x hx ↦ channelCapL_le_channelCapR hn (hsp x hx)) hIntR
  exact ⟨hlow, by
    rw [phaseAvgChannelCapL_def, phaseAvgChannelCapR_def]
    exact mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hvol_pos.le)⟩

/-- Empirical quadratic fit `C(ε) = 2.4 ε - 1.6 ε^2` for `0 ≤ ε ≤ 1 / 2`. -/
@[expose] def empiricalCapacityFit (ε : ℝ) : ℝ := 2.4 * ε - 1.6 * ε ^ 2

theorem empiricalCapacityFit_def (ε : ℝ) :
    empiricalCapacityFit ε = 2.4 * ε - 1.6 * ε ^ 2 := rfl

@[simp] theorem empiricalCapacityFit_zero : empiricalCapacityFit 0 = 0 := by
  norm_num [empiricalCapacityFit]

theorem empiricalCapacityFit_half : empiricalCapacityFit (1 / 2) = 0.8 := by
  norm_num [empiricalCapacityFit]

/-- The empirical fit `C(ε) = 2.4 ε - 1.6 ε^2` is strictly increasing on `[0, 1 / 2]`. -/
theorem strictMonoOn_empiricalCapacityFit :
    StrictMonoOn empiricalCapacityFit (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have hdiff : empiricalCapacityFit b - empiricalCapacityFit a =
      (b - a) * (2.4 - 1.6 * (a + b)) := by simp only [empiricalCapacityFit_def]; ring
  have hpos : 0 < 2.4 - 1.6 * (a + b) := by linarith [ha.2, hb.2]
  linarith [mul_pos (sub_pos.mpr hab) hpos]

/-- The empirical fit `C(ε) = 2.4 ε - 1.6 ε^2` is monotone on `[0, 1 / 2]`. -/
theorem monotoneOn_empiricalCapacityFit :
    MonotoneOn empiricalCapacityFit (Set.Icc 0 (1 / 2)) :=
  strictMonoOn_empiricalCapacityFit.monotoneOn

/-- On `[0, 1 / 2]`, the empirical fit `C(ε) = 2.4 ε - 1.6 ε^2` maps onto `[0, 0.8]`. -/
theorem image_empiricalCapacityFit_Icc :
    empiricalCapacityFit '' Set.Icc 0 (1 / 2) = Set.Icc 0 0.8 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨ε, hε, rfl⟩
    exact ⟨(by rw [← empiricalCapacityFit_zero]
               exact monotoneOn_empiricalCapacityFit ⟨le_rfl, by norm_num⟩ hε hε.1),
           (by rw [← empiricalCapacityFit_half]
               exact monotoneOn_empiricalCapacityFit hε ⟨by norm_num, le_rfl⟩ hε.2)⟩
  · have hcont : ContinuousOn empiricalCapacityFit (Set.Icc 0 (1 / 2)) :=
      ((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
    have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
    rwa [empiricalCapacityFit_zero, empiricalCapacityFit_half] at hivt

end ShannonHartleyAndPhaseAvg

end

end Papers.arxiv_2101_04589
