module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isambi S. Mbalawata, Simo Särkkä, Matti
   Vihola, Heikki Haario, "Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive
   Kalman Filter", arXiv:1308.5875, https://arxiv.org/abs/1308.5875. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1308_5875.Defs
public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic

/-!
# Free-Energy Descent and A Priori Bounds for the VB-AKF Inner Loop (`arXiv:1308.5875`, Theorem 7)

Formalizes the first part of the analysis of the inner fixed-point recursion of the Variational
Bayesian Adaptive Kalman Filter (VB-AKF, Algorithm 1 / Eq. (22), Theorem 7 `thm:vbak`) from
Mbalawata–Särkkä–Vihola–Haario (`arXiv:1308.5875`):
1. Boundary degeneracy counterexamples (`thm_vbak_literal_degeneracy_counterexample` and the
   strictly positive-definite UCO/UCC counterexample
   `thm_vbak_literal_degeneracy_counterexample_posDef`) showing that the literal condition
   `nu_k - d - 1 > 0` in Theorem 7 (`Revised_VBAM_corrected.tex:892-896`) permits
   `nu_{k-1} = d + 1` (with `rho = 1`), where `Sigma^{(j)} → 0` even when `P_pred.PosDef`.
2. Uniform a priori Loewner and norm bounds (`vbakfInnerIterate_posDef_and_bounds`) for the
   repaired inner iteration under `P_pred.PosDef`, `SigmaPred.PosDef`, and `d + 1 < nuPred`.
3. Exact Bregman log-determinant descent identities (`vbakfFreeEnergy_sub_step_mean_cov`,
   `vbakfFreeEnergy_sub_step_precision`, `vbakfFreeEnergy_antitone_iterate`, and
   `vbakfFreeEnergy_antitone_iterate_full`) for the variational free-energy objective
   `vbakfFreeEnergy`.
-/

public section

noncomputable section

open Matrix ProbabilityTheory Filter Topology
open scoped Matrix

namespace Papers.arxiv_1308_5875

/-! ### 1. Boundary Degeneracy Counterexamples for Literal Theorem 7 -/

/-- **Counterexample to literal Theorem 7 (`thm:vbak`, `Revised_VBAM_corrected.tex:892-896`)**:
for `rho = 1`, `d = 1`, and `nuPrev = d + 1 = 2`, the literal hypothesis `nuK - d - 1 = 1 > 0`
holds, yet for a noiseless stationary observation (`P_pred = 0`, `m_pred = 0`, `H = 1`, `y = 0`,
`SigmaPred = 1 > 0`), every inner iterate `j ≥ 1` satisfies `Sigma^{(j)} = 0`. Hence
`Sigma^{(j)} → 0`, violating strict positive definiteness `mu₁ • 1 ≤ Sigma_k` (`mu₁ > 0`). -/
theorem thm_vbak_literal_degeneracy_counterexample :
    let nuPrev : ℝ := 2
    let nuPred : ℝ := (1 : ℝ) * (nuPrev - 1 - 1) + 1 + 1
    let nuK : ℝ := nuPred + 1
    let step := vbakfInnerStepRepaired (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ) nuPred nuK
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
    0 < nuK - (1 : ℕ) - 1 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (∀ j : ℕ,
        (vbakfInnerIterate step (0 : Fin 1 → ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (j + 1)).Sigma = 0) ∧
      Tendsto
        (fun j : ℕ ↦ (vbakfInnerIterate step (0 : Fin 1 → ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) j).Sigma)
        atTop (𝓝 0) ∧
      ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  dsimp only
  have hstep : ∀ st : VBAKFInnerState 1 1,
      vbakfInnerStepRepaired (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ)
        ((1 : ℝ) * (2 - 1 - 1) + 1 + 1) (((1 : ℝ) * (2 - 1 - 1) + 1 + 1) + 1)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) st = ⟨0, 0, 0⟩ := fun st ↦ by
    rw [vbakfInnerStepRepaired_def]; dsimp only
    ext <;> simp; norm_num
  have hiter : ∀ j : ℕ,
      (vbakfInnerIterate
        (vbakfInnerStepRepaired (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ)
          ((1 : ℝ) * (2 - 1 - 1) + 1 + 1) (((1 : ℝ) * (2 - 1 - 1) + 1 + 1) + 1)
          (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (0 : Fin 1 → ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (j + 1)).Sigma = 0 := fun j ↦ by
    rw [vbakfInnerIterate_succ, hstep]
  refine ⟨by norm_num, Matrix.PosDef.one, hiter, ?_, fun h0 ↦ ?_⟩
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact hiter k
  · have hdet := h0.det_pos
    simp at hdet

/-- **Strengthened positive-definite counterexample to literal Theorem 7 (`thm:vbak`,
`Revised_VBAM_corrected.tex:892-896`)**: for `n = 1`, `d = 1`, `P_pred = (2 : ℝ) • 1`
(arising from `P₀ = 1 > 0`, `A = 1`, `Q = 1`, `H = 1`, a UCO and UCC model), `m_pred = 0`,
`H = 1`, `y = 0`, `rho = 1`, `nuPrev = 2`, `nuPred = 2`, `nuK = 3`, and `SigmaPred = 1 > 0`, the
literal hypothesis `0 < nuK - 1 - 1` holds alongside `P_pred.PosDef` and `SigmaPred.PosDef`, yet
`(st j).Sigma = (2 / (j + 2)) • 1` for every `j : ℕ`, so `(st j).Sigma → 0` (violating
`mu₁ • 1 ≤ Sigma_k` with `mu₁ > 0`). (When `rho = 1`, `vbakfInnerStepLiteral` and
`vbakfInnerStepRepaired` coincide via `vbakfInnerStepLiteral_eq_repaired_when_rho_one`.) -/
theorem thm_vbak_literal_degeneracy_counterexample_posDef :
    let nuPrev : ℝ := 2
    let nuPred : ℝ := (1 : ℝ) * (nuPrev - 1 - 1) + 1 + 1
    let nuK : ℝ := nuPred + 1
    let P_pred : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let SigmaPred : Matrix (Fin 1) (Fin 1) ℝ := 1
    let step := vbakfInnerStepRepaired P_pred (0 : Fin 1 → ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ) nuPred nuK SigmaPred
    let st := vbakfInnerIterate step (0 : Fin 1 → ℝ) P_pred SigmaPred
    0 < nuK - (1 : ℕ) - 1 ∧
      P_pred.PosDef ∧
      SigmaPred.PosDef ∧
      (∀ j : ℕ, (st j).Sigma = ((2 : ℝ) / ((j : ℝ) + 2)) • 1) ∧
      Tendsto (fun j : ℕ ↦ (st j).Sigma) atTop (𝓝 0) := by
  dsimp only
  let P_pred : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let SigmaPred : Matrix (Fin 1) (Fin 1) ℝ := 1
  let step := vbakfInnerStepRepaired P_pred (0 : Fin 1 → ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ)
    ((1 : ℝ) * (2 - 1 - 1) + 1 + 1) (((1 : ℝ) * (2 - 1 - 1) + 1 + 1) + 1) SigmaPred
  let st := vbakfInnerIterate step (0 : Fin 1 → ℝ) P_pred SigmaPred
  have hP_pd : P_pred.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hstep : ∀ (s : VBAKFInnerState 1 1) (c : ℝ), 0 < c → s.Sigma = c • 1 →
      (step s).Sigma = (2 * c / (2 + c)) • 1 := fun s c hc hsc ↦ by
    have hS_ne : (2 : ℝ) + c ≠ 0 := by linarith
    have hv0 : Matrix.vecMulVec (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = 0 := by ext i j; simp
    have hinv_smul : ((2 + c) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (2 + c)⁻¹ • 1 := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hS_ne, one_smul]
    dsimp only [step]
    rw [vbakfInnerStepRepaired_def]
    dsimp only
    rw [hsc]
    simp only [P_pred, SigmaPred, Matrix.transpose_one, Matrix.mul_one, Matrix.mulVec_zero,
      sub_zero, add_zero, hv0, smul_zero, Matrix.mul_smul, Matrix.transpose_smul, smul_smul,
      ← add_smul, hinv_smul, ← sub_smul]
    congr 1
    push_cast
    field_simp
    ring
  have hiter : ∀ j : ℕ, (st j).Sigma = ((2 : ℝ) / ((j : ℝ) + 2)) • 1 := fun j ↦ by
    induction j with
    | zero =>
      dsimp only [st]
      rw [vbakfInnerIterate_zero]
      norm_num [SigmaPred]
    | succ j ih =>
      dsimp only [st] at ih ⊢
      rw [vbakfInnerIterate_succ, hstep _ _ (by positivity) ih]
      congr 1
      push_cast
      field_simp
      ring
  refine ⟨by norm_num, hP_pd, Matrix.PosDef.one, hiter, ?_⟩
  have hfun : (fun j : ℕ ↦ (st j).Sigma) =
      fun j : ℕ ↦ ((2 : ℝ) / ((j : ℝ) + 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := funext hiter
  rw [hfun]
  have htend : Tendsto (fun j : ℕ ↦ (2 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [zero_smul] using
    htend.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 1) (Fin 1) ℝ)))

/-! ### 2. Shared Matrix Helpers and A Priori Loewner Bounds -/

/-- Trace identity `tr(W (v vᵀ)) = vᵀ W v` for a square real matrix `W` and vector `v`. -/
lemma trace_mul_vecMulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (W * Matrix.vecMulVec v v).trace = v ⬝ᵥ (W *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Cyclic trace identity `tr(W H P Hᵀ) = tr((Hᵀ W H) P)`. -/
lemma trace_mul_conjTranspose_right {d n : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (W * (H * P * Hᵀ)).trace = ((Hᵀ * W * H) * P).trace := by
  calc (W * (H * P * Hᵀ)).trace
      = ((W * H * P) * Hᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Hᵀ * (W * H * P)).trace := Matrix.trace_mul_comm _ _
    _ = ((Hᵀ * W * H) * P).trace := by simp only [Matrix.mul_assoc]

/-- The rank-one outer product `v vᵀ` is positive semidefinite. -/
lemma posSemidef_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.transpose_vecMulVec v v)) fun x ↦ ?_
  have hmv : x ⬝ᵥ Matrix.vecMulVec v v *ᵥ x = (x ⬝ᵥ v) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
    calc ∑ i, x i * ∑ j, v i * v j * x j
        = ∑ i, ∑ j, (x i * v i) * (x j * v j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i, x i * v i) * ∑ j, x j * v j := (Finset.sum_mul_sum _ _ _ _).symm
  simp only [star_trivial, hmv]
  exact sq_nonneg _

/-- Operator antitonicity of matrix inversion on positive definite matrices:
`0 < A ≤ B` implies `B⁻¹ ≤ A⁻¹` in the Loewner order. -/
lemma posDef_inv_sub_inv {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ}
    (hA : A.PosDef) (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hAB
  let _ := hA.isUnit.invertible; let _ := hB.isUnit.invertible
  have hblockA : (fromBlocks A (1 : Matrix m m ℝ) (1 : Matrix m m ℝ)ᴴ A⁻¹).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ _ _ hA).mpr (by simpa using Matrix.PosSemidef.zero)
  have hpad : (fromBlocks (B - A) (0 : Matrix m m ℝ) (0 : Matrix m m ℝ) 0).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext (i | i) (j | j) <;>
        simp [hAB.isHermitian.isSymm.apply]
    · have hmv : fromBlocks (B - A) (0 : Matrix m m ℝ) (0 : Matrix m m ℝ) 0 *ᵥ x =
          Sum.elim ((B - A) *ᵥ (x ∘ Sum.inl)) 0 := by
        ext (i | i) <;> simp [Matrix.fromBlocks_mulVec]
      rw [hmv]
      simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simpa [star_trivial, dotProduct] using hAB.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hblockB : (fromBlocks B (1 : Matrix m m ℝ) (1 : Matrix m m ℝ)ᴴ A⁻¹).PosSemidef := by
    convert hblockA.add hpad using 1; ext (i | i) (j | j) <;> simp
  simpa using (Matrix.PosDef.fromBlocks₁₁ _ _ hB).mp hblockB

/-- Inverse of a nonzero scalar multiple of the identity matrix. -/
lemma inv_smul_one {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix m m ℝ))⁻¹ = c⁻¹ • (1 : Matrix m m ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma spectral_quad_sum {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (x : Fin m → ℝ) :
    ∃ y : Fin m → ℝ, x ⬝ᵥ x = ∑ i, y i ^ 2 ∧
      x ⬝ᵥ A *ᵥ x = ∑ i, hA.eigenvalues i * y i ^ 2 := by
  let U : Matrix (Fin m) (Fin m) ℝ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_def] using hA.spectral_theorem
  let y : Fin m → ℝ := Uᵀ *ᵥ x
  refine ⟨y, ?_, ?_⟩
  · have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
      calc y ⬝ᵥ y = x ⬝ᵥ ((Uᵀ)ᵀ *ᵥ (Uᵀ *ᵥ x)) :=
            (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec Uᵀ x (Uᵀ *ᵥ x)).symm
        _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
    rw [← hyy]; simp [dotProduct, sq]
  · have hAx : A *ᵥ x = U *ᵥ (diagonal hA.eigenvalues *ᵥ y) := by
      nth_rw 1 [hspec]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hAx, dotProduct_comm x,
      (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec U _ x).symm]
    simp [y, dotProduct, Matrix.mulVec_diagonal, sq, mul_comm, mul_left_comm]

private lemma exists_posDef_loewner_bounds {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      (A - a • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
      (b • (1 : Matrix (Fin m) (Fin m) ℝ) - A).PosSemidef := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨1, 1, zero_lt_one, le_rfl, ?_, ?_⟩ <;>
      exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (by ext i; exact Fin.elim0 i) (fun x ↦ by simp)
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    set a := Finset.univ.inf' hne hA.isHermitian.eigenvalues
    set b := Finset.univ.sup' hne hA.isHermitian.eigenvalues
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne hA.isHermitian.eigenvalues
    refine ⟨a, b, by dsimp only [a]; rw [hi₀]; exact hA.eigenvalues_pos i₀,
      (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (Finset.le_sup' _ (Finset.mem_univ i₀)),
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (hA.isHermitian.isSymm.sub (Matrix.isSymm_one.smul a)) fun x ↦ ?_,
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((Matrix.isSymm_one.smul b).sub hA.isHermitian.isSymm) fun x ↦ ?_⟩
    · obtain ⟨y, hy1, hy2⟩ := spectral_quad_sum hA.isHermitian x
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, hy1, hy2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg (y i))
    · obtain ⟨y, hy1, hy2⟩ := spectral_quad_sum hA.isHermitian x
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, hy1, hy2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg (y i))

private lemma dotProduct_mulVec_le_trace_mul_dotProduct {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (v : Fin m → ℝ) : v ⬝ᵥ Q *ᵥ v ≤ Q.trace * (v ⬝ᵥ v) := by
  obtain ⟨y, hy1, hy2⟩ := spectral_quad_sum hQ.isHermitian v
  rw [hy2, hQ.isHermitian.trace_eq_sum_eigenvalues, hy1, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i))
    (hQ.eigenvalues_nonneg i)

private lemma vecMulVec_le_dotProduct_smul_one {d : ℕ} (r : Fin d → ℝ) :
    ((r ⬝ᵥ r) • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec r r).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isSymm_one.smul _).sub (Matrix.transpose_vecMulVec r r)) fun x ↦ ?_
  have hmv : x ⬝ᵥ Matrix.vecMulVec r r *ᵥ x = (x ⬝ᵥ r) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
    calc ∑ i, x i * ∑ j, r i * r j * x j
        = ∑ i, ∑ j, (x i * r i) * (x j * r j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i, x i * r i) * ∑ j, x j * r j := (Finset.sum_mul_sum _ _ _ _).symm
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, hmv]
  rw [mul_comm (r ⬝ᵥ r)]
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x r

/-- The covariance update in `vbakfInnerStepRepaired` equals the Joseph-form Kalman measurement
update covariance `kalmanMeasUpdateCov`. -/
lemma vbakfInnerStepRepaired_cov_eq {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) (nuPred nuK : ℝ) (SigmaPred : Matrix (Fin d) (Fin d) ℝ)
    {st : VBAKFInnerState n d} (hs : st.Sigma.PosDef) :
    (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st).cov =
      kalmanMeasUpdateCov H st.Sigma P_pred := by
  rw [vbakfInnerStepRepaired_def]; dsimp only
  exact (kalmanMeasUpdateCov_eq_sub_quad H hP.posSemidef hs).symm

/-- Normal equation satisfied by the updated posterior mean in `vbakfInnerStepRepaired`. -/
lemma vbakfInnerStepRepaired_mean_normal {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) (nuPred nuK : ℝ) (SigmaPred : Matrix (Fin d) (Fin d) ℝ)
    {st : VBAKFInnerState n d} (hs : st.Sigma.PosDef) :
    (P_pred⁻¹ + Hᵀ * st.Sigma⁻¹ * H) *ᵥ
        ((vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st).mean - m_pred) =
      Hᵀ *ᵥ (st.Sigma⁻¹ *ᵥ (y - H *ᵥ m_pred)) := by
  let s' := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st
  have hcov : s'.cov = kalmanMeasUpdateCov H st.Sigma P_pred :=
    vbakfInnerStepRepaired_cov_eq hP m_pred H y nuPred nuK SigmaPred hs
  have hcov_pd : s'.cov.PosDef := hcov ▸ posDef_kalmanMeasUpdateCov_of_posDef H hP hs
  have hinv : s'.cov⁻¹ = P_pred⁻¹ + Hᵀ * st.Sigma⁻¹ * H :=
    hcov ▸ inv_kalmanMeasUpdateCov_eq_precision H hP hs
  have hgain : kalmanFilterGain H st.Sigma P_pred = s'.cov * Hᵀ * st.Sigma⁻¹ :=
    hcov ▸ kalmanFilterGain_eq_mul_inv H hP.posSemidef hs
  have hmean : s'.mean - m_pred = s'.cov *ᵥ (Hᵀ *ᵥ (st.Sigma⁻¹ *ᵥ (y - H *ᵥ m_pred))) := by
    have hm : s'.mean - m_pred = kalmanFilterGain H st.Sigma P_pred *ᵥ (y - H *ᵥ m_pred) := by
      dsimp only [s']; rw [vbakfInnerStepRepaired_def, kalmanFilterGain_def]; dsimp only; abel
    rw [hm, hgain, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  let _ := hcov_pd.isUnit.invertible
  rw [← hinv, hmean, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]

private def vbakfQuadObj {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ) (m_pred : Fin n → ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (m : Fin n → ℝ) : ℝ :=
  (m - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (m - m_pred)) + (y - H *ᵥ m) ⬝ᵥ (W *ᵥ (y - H *ᵥ m))

private lemma vbakfInnerStepRepaired_quadObj_sub {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) (nuPred nuK : ℝ) (SigmaPred : Matrix (Fin d) (Fin d) ℝ)
    {st : VBAKFInnerState n d} (hs : st.Sigma.PosDef) (m : Fin n → ℝ) :
    vbakfQuadObj P_pred m_pred H y st.Sigma⁻¹ m -
      vbakfQuadObj P_pred m_pred H y st.Sigma⁻¹
        (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st).mean =
      (m - (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st).mean) ⬝ᵥ
        ((vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st).cov⁻¹ *ᵥ
          (m - (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st).mean)) := by
  let s' := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st
  let W := st.Sigma⁻¹
  have hPinv_sym : P_pred⁻¹.IsSymm := hP.inv.isHermitian.isSymm
  have hW_sym : W.IsSymm := hs.inv.isHermitian.isSymm
  have hcov_eq : s'.cov = kalmanMeasUpdateCov H st.Sigma P_pred :=
    vbakfInnerStepRepaired_cov_eq hP m_pred H y nuPred nuK SigmaPred hs
  have hcov_inv : s'.cov⁻¹ = P_pred⁻¹ + Hᵀ * W * H :=
    hcov_eq ▸ inv_kalmanMeasUpdateCov_eq_precision H hP hs
  have hnorm := vbakfInnerStepRepaired_mean_normal hP m_pred H y nuPred nuK SigmaPred hs
  set δ := m - s'.mean
  set dm := s'.mean - m_pred
  set r := y - H *ᵥ s'.mean
  have hm_split : m - m_pred = δ + dm := by dsimp [δ, dm]; abel
  have hy_split : y - H *ᵥ m = r - H *ᵥ δ := by
    dsimp [δ, r]; rw [Matrix.mulVec_sub]; abel
  have hq1 : (m - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (m - m_pred)) =
      δ ⬝ᵥ (P_pred⁻¹ *ᵥ δ) + 2 * (δ ⬝ᵥ (P_pred⁻¹ *ᵥ dm)) + dm ⬝ᵥ (P_pred⁻¹ *ᵥ dm) := by
    rw [hm_split]
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      hPinv_sym.dotProduct_mulVec_comm (x := δ) (y := dm)]
    ring
  have hq2 : (y - H *ᵥ m) ⬝ᵥ (W *ᵥ (y - H *ᵥ m)) =
      r ⬝ᵥ (W *ᵥ r) - 2 * (δ ⬝ᵥ (Hᵀ *ᵥ (W *ᵥ r))) + δ ⬝ᵥ ((Hᵀ * W * H) *ᵥ δ) := by
    rw [hy_split]
    have h1 : (H *ᵥ δ) ⬝ᵥ (W *ᵥ r) = δ ⬝ᵥ (Hᵀ *ᵥ (W *ᵥ r)) :=
      (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec H δ _).symm
    have h2 : (H *ᵥ δ) ⬝ᵥ (W *ᵥ (H *ᵥ δ)) = δ ⬝ᵥ ((Hᵀ * W * H) *ᵥ δ) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec H δ _).symm
    have hsym : r ⬝ᵥ (W *ᵥ (H *ᵥ δ)) = (H *ᵥ δ) ⬝ᵥ (W *ᵥ r) :=
      hW_sym.dotProduct_mulVec_comm (x := r) (y := H *ᵥ δ)
    rw [Matrix.mulVec_sub W, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym, h1, h2]
    ring
  have hcross : P_pred⁻¹ *ᵥ dm - Hᵀ *ᵥ (W *ᵥ r) = 0 := by
    have hy_m : r = (y - H *ᵥ m_pred) - H *ᵥ dm := by
      dsimp [r, dm]; rw [Matrix.mulVec_sub]; abel
    rw [hy_m, Matrix.mulVec_sub W, Matrix.mulVec_sub Hᵀ, sub_sub_eq_add_sub,
      Matrix.mulVec_mulVec (H *ᵥ dm) Hᵀ W, Matrix.mulVec_mulVec dm (Hᵀ * W) H,
      ← Matrix.add_mulVec, hnorm, sub_self]
  have hcross_dot : δ ⬝ᵥ (P_pred⁻¹ *ᵥ dm) - δ ⬝ᵥ (Hᵀ *ᵥ (W *ᵥ r)) = 0 := by
    rw [← dotProduct_sub, hcross, dotProduct_zero]
  dsimp [vbakfQuadObj, W]
  change (m - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (m - m_pred)) + (y - H *ᵥ m) ⬝ᵥ (W *ᵥ (y - H *ᵥ m)) -
    (dm ⬝ᵥ (P_pred⁻¹ *ᵥ dm) + r ⬝ᵥ (W *ᵥ r)) = δ ⬝ᵥ (s'.cov⁻¹ *ᵥ δ)
  rw [hq1, hq2, hcov_inv, Matrix.add_mulVec, dotProduct_add]
  linarith [hcross_dot]

/-- **Uniform a priori positive-definiteness and Loewner/norm bounds** for the repaired VB-AKF
inner loop (`alg:vbakf`) under `P_pred.PosDef`, `SigmaPred.PosDef`, `d + 1 < nuPred`, and
`nuK = nuPred + 1`. -/
theorem vbakfInnerIterate_posDef_and_bounds {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) {nuPred nuK : ℝ} (hnu : (d : ℝ) + 1 < nuPred) (hnuK : nuK = nuPred + 1)
    {SigmaPred : Matrix (Fin d) (Fin d) ℝ} (hSigma0 : SigmaPred.PosDef) :
    let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
    let st := vbakfInnerIterate step m_pred P_pred SigmaPred
    ∃ (sigma_lo sigma_hi p_lo p_hi M_m : ℝ),
      0 < sigma_lo ∧ sigma_lo ≤ sigma_hi ∧ 0 < p_lo ∧ p_lo ≤ p_hi ∧ 0 ≤ M_m ∧
      (∀ j : ℕ, (st j).Sigma.PosDef) ∧
      (∀ j : ℕ, ((st (j + 1)).Sigma - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) ∧
      (∀ j : ℕ, (sigma_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - (st (j + 2)).Sigma).PosSemidef) ∧
      (∀ j : ℕ, (st (j + 1)).cov.PosDef ∧
        ((st (j + 1)).cov - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (p_hi • (1 : Matrix (Fin n) (Fin n) ℝ) - (st (j + 1)).cov).PosSemidef) ∧
      (∀ j : ℕ, ∀ i : Fin n, |(st (j + 1)).mean i| ≤ M_m) := by
  dsimp only
  let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
  let st := vbakfInnerIterate step m_pred P_pred SigmaPred
  set c₁ : ℝ := nuPred - d - 1
  set c₂ : ℝ := nuK - d - 1
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  have hc₂_eq : c₂ = c₁ + 1 := by dsimp [c₁, c₂]; linarith
  have hc₂ : 0 < c₂ := by linarith
  set α : ℝ := c₁ / c₂
  set β : ℝ := 1 / c₂
  have hα : 0 < α := div_pos hc₁ hc₂
  have hβ : 0 < β := div_pos zero_lt_one hc₂
  have hstep_pd : ∀ s : VBAKFInnerState n d, s.Sigma.PosDef →
      (step s).Sigma.PosDef ∧ ((step s).Sigma - α • SigmaPred).PosSemidef := fun s hs ↦ by
    have hcov : (step s).cov = kalmanMeasUpdateCov H s.Sigma P_pred :=
      vbakfInnerStepRepaired_cov_eq hP m_pred H y nuPred nuK SigmaPred hs
    have hcov_psd : (step s).cov.PosSemidef :=
      hcov ▸ (posDef_kalmanMeasUpdateCov_of_posDef H hP hs).posSemidef
    have hdiff : (step s).Sigma - α • SigmaPred =
        β • (H * (step s).cov * Hᵀ) +
          β • Matrix.vecMulVec (y - H *ᵥ (step s).mean) (y - H *ᵥ (step s).mean) := by
      dsimp only [step, α, β, c₁, c₂]; rw [vbakfInnerStepRepaired_def]; dsimp only; abel
    have hdiff_psd : ((step s).Sigma - α • SigmaPred).PosSemidef := by
      rw [hdiff]
      exact ((hcov_psd.mul_mul_conjTranspose_same H).smul hβ.le).add
        ((posSemidef_vecMulVec_self _).smul hβ.le)
    have hsum : (step s).Sigma = α • SigmaPred + ((step s).Sigma - α • SigmaPred) := by abel
    exact ⟨hsum ▸ (hSigma0.smul hα).add_posSemidef hdiff_psd, hdiff_psd⟩
  have hst_pd : ∀ j : ℕ, (st j).Sigma.PosDef := fun j ↦ by
    induction j with
    | zero => exact hSigma0
    | succ j ih => exact (hstep_pd (st j) ih).1
  obtain ⟨s₀_lo, s₀_hi, hs₀_lo, hs₀_le, hs₀_lb, hs₀_ub⟩ := exists_posDef_loewner_bounds hSigma0
  obtain ⟨p_lo0, p_hi, hp_lo0, hp_le0, hp_lb0, hp_ub0⟩ := exists_posDef_loewner_bounds hP
  let sigma_lo : ℝ := α * s₀_lo
  have hsigma_lo : 0 < sigma_lo := mul_pos hα hs₀_lo
  have hst_sigma_lb : ∀ j : ℕ,
      ((st (j + 1)).Sigma - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := fun j ↦ by
    have h1 := (hstep_pd (st j) (hst_pd j)).2
    have h2 : (α • SigmaPred - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
      have heq : α • SigmaPred - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ) =
          α • (SigmaPred - s₀_lo • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        dsimp [sigma_lo]; rw [smul_sub, smul_smul]
      rw [heq]; exact hs₀_lb.smul hα.le
    have heq : (st (j + 1)).Sigma - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ) =
        ((step (st j)).Sigma - α • SigmaPred) +
          (α • SigmaPred - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      change (step (st j)).Sigma - _ = _; abel
    rw [heq]; exact h1.add h2
  have hW_ub_all : ∀ j : ℕ,
      (sigma_lo⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - (st j).Sigma⁻¹).PosSemidef := fun j ↦ by
    rcases j with _ | k
    · have hs0_ge : (SigmaPred - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
        have hsub : 0 ≤ s₀_lo - sigma_lo := by
          dsimp [sigma_lo]; nlinarith [(div_le_one hc₂).mpr (by linarith : c₁ ≤ c₂)]
        have hle : ((s₀_lo - sigma_lo) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
          Matrix.PosSemidef.one.smul hsub
        have heq : SigmaPred - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ) =
            (SigmaPred - s₀_lo • 1) + (s₀_lo - sigma_lo) • 1 := by
          rw [sub_smul]; abel
        rw [heq]; exact hs₀_lb.add hle
      have hinv := posDef_inv_sub_inv (Matrix.PosDef.one.smul hsigma_lo) hs0_ge
      rwa [inv_smul_one hsigma_lo.ne'] at hinv
    · have hinv := posDef_inv_sub_inv (Matrix.PosDef.one.smul hsigma_lo) (hst_sigma_lb k)
      rwa [inv_smul_one hsigma_lo.ne'] at hinv
  let p_lo : ℝ := (p_lo0⁻¹ + sigma_lo⁻¹ * (Hᵀ * H).trace)⁻¹
  have hp_lo : 0 < p_lo := inv_pos.mpr (add_pos_of_pos_of_nonneg (inv_pos.mpr hp_lo0)
    (mul_nonneg (inv_nonneg.mpr hsigma_lo.le) (Matrix.PosSemidef.conjTranspose_mul_mul_same
      Matrix.PosSemidef.one H |> fun h ↦ by simpa using h.trace_nonneg)))
  have hst_cov : ∀ j : ℕ, (st (j + 1)).cov.PosDef ∧
      ((st (j + 1)).cov - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (p_hi • (1 : Matrix (Fin n) (Fin n) ℝ) - (st (j + 1)).cov).PosSemidef := fun j ↦ by
    have hcov_eq : (st (j + 1)).cov = kalmanMeasUpdateCov H (st j).Sigma P_pred :=
      vbakfInnerStepRepaired_cov_eq hP m_pred H y nuPred nuK SigmaPred (hst_pd j)
    have hcov_pd : (st (j + 1)).cov.PosDef :=
      hcov_eq ▸ posDef_kalmanMeasUpdateCov_of_posDef H hP (hst_pd j)
    have hcov_inv : (st (j + 1)).cov⁻¹ = P_pred⁻¹ + Hᵀ * (st j).Sigma⁻¹ * H :=
      hcov_eq ▸ inv_kalmanMeasUpdateCov_eq_precision H hP (hst_pd j)
    have hupper : (p_hi • (1 : Matrix (Fin n) (Fin n) ℝ) - (st (j + 1)).cov).PosSemidef := by
      have hP_sub : (P_pred - (st (j + 1)).cov).PosSemidef := by
        have h1 : (st (j + 1)).cov⁻¹ - P_pred⁻¹ = Hᵀ * (st j).Sigma⁻¹ * H := by
          rw [hcov_inv, add_sub_cancel_left]
        have hpsd : ((st (j + 1)).cov⁻¹ - P_pred⁻¹).PosSemidef := by
          rw [h1]; exact (hst_pd j).inv.posSemidef.conjTranspose_mul_mul_same H
        have hinv2 := posDef_inv_sub_inv hP.inv hpsd
        let _ := hP.isUnit.invertible; let _ := hcov_pd.isUnit.invertible
        simpa only [Matrix.inv_inv_of_invertible] using hinv2
      simpa only [sub_add_sub_cancel] using hp_ub0.add hP_sub
    have hlower : ((st (j + 1)).cov - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      have hPinv_ub : (p_lo0⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - P_pred⁻¹).PosSemidef := by
        have hinv := posDef_inv_sub_inv (Matrix.PosDef.one.smul hp_lo0) hp_lb0
        rwa [inv_smul_one hp_lo0.ne'] at hinv
      have hprec_ub :
          (p_lo⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - (st (j + 1)).cov⁻¹).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          ((Matrix.isSymm_one.smul _).sub hcov_pd.inv.isHermitian.isSymm) fun x ↦ ?_
        rw [hcov_inv, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have h1 : x ⬝ᵥ P_pred⁻¹ *ᵥ x ≤ p_lo0⁻¹ * (x ⬝ᵥ x) := by
          have hd := hPinv_ub.dotProduct_mulVec_nonneg x
          simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hd
          exact hd
        have h2 : x ⬝ᵥ (Hᵀ * (st j).Sigma⁻¹ * H) *ᵥ x ≤
            sigma_lo⁻¹ * (x ⬝ᵥ (Hᵀ * H) *ᵥ x) := by
          have hHx : x ⬝ᵥ (Hᵀ * (st j).Sigma⁻¹ * H) *ᵥ x =
              (H *ᵥ x) ⬝ᵥ (st j).Sigma⁻¹ *ᵥ (H *ᵥ x) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            exact (Matrix.dotProduct_transpose_mulVec H x _).trans (dotProduct_comm _ _)
          have hHx2 : x ⬝ᵥ (Hᵀ * H) *ᵥ x = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec]
            exact Matrix.dotProduct_transpose_mulVec H x (H *ᵥ x)
          have hd := (hW_ub_all j).dotProduct_mulVec_nonneg (H *ᵥ x)
          simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hd
          rw [hHx, hHx2]; exact hd
        have hHtH_psd : (Hᵀ * H).PosSemidef := by
          simpa using Matrix.PosSemidef.one.conjTranspose_mul_mul_same H
        have h3 := dotProduct_mulVec_le_trace_mul_dotProduct hHtH_psd x
        dsimp [p_lo]; rw [inv_inv]
        simp only [star_trivial]
        nlinarith [inv_nonneg.mpr hsigma_lo.le, dotProduct_self_star_nonneg x]
      have hinv2 := posDef_inv_sub_inv hcov_pd.inv hprec_ub
      let _ := hcov_pd.isUnit.invertible
      rw [Matrix.inv_inv_of_invertible, inv_smul_one (inv_ne_zero hp_lo.ne'), inv_inv] at hinv2
      exact hinv2
    exact ⟨hcov_pd, hlower, hupper⟩
  let r₀ : Fin d → ℝ := y - H *ᵥ m_pred
  let C_q : ℝ := sigma_lo⁻¹ * (r₀ ⬝ᵥ r₀)
  have hCq_nn : 0 ≤ C_q :=
    mul_nonneg (inv_nonneg.mpr hsigma_lo.le) (dotProduct_self_star_nonneg r₀)
  let M_m : ℝ := (∑ i, |m_pred i|) + Real.sqrt (p_hi * C_q)
  have hMm_nn : 0 ≤ M_m :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Real.sqrt_nonneg _)
  have hst_mean : ∀ j : ℕ, ∀ i : Fin n, |(st (j + 1)).mean i| ≤ M_m := fun j i ↦ by
    have hq_sub : vbakfQuadObj P_pred m_pred H y (st j).Sigma⁻¹ m_pred -
        vbakfQuadObj P_pred m_pred H y (st j).Sigma⁻¹ (st (j + 1)).mean =
        (m_pred - (st (j + 1)).mean) ⬝ᵥ
          ((st (j + 1)).cov⁻¹ *ᵥ (m_pred - (st (j + 1)).mean)) :=
      vbakfInnerStepRepaired_quadObj_sub hP m_pred H y nuPred nuK SigmaPred (hst_pd j) m_pred
    have hcov_pd := (hst_cov j).1
    have hq_le : vbakfQuadObj P_pred m_pred H y (st j).Sigma⁻¹ (st (j + 1)).mean ≤
        vbakfQuadObj P_pred m_pred H y (st j).Sigma⁻¹ m_pred := by
      have hnn := hcov_pd.inv.posSemidef.dotProduct_mulVec_nonneg (m_pred - (st (j + 1)).mean)
      simp only [star_trivial] at hnn
      linarith
    have hq_m_pred : vbakfQuadObj P_pred m_pred H y (st j).Sigma⁻¹ m_pred ≤ C_q := by
      dsimp [vbakfQuadObj, C_q, r₀]
      simp only [sub_self, zero_dotProduct, zero_add]
      have hd := (hW_ub_all j).dotProduct_mulVec_nonneg r₀
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hd
      exact hd
    have hPinv_lb : (P_pred⁻¹ - p_hi⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      have hinv := posDef_inv_sub_inv hP hp_ub0
      rwa [inv_smul_one (hp_lo0.trans_le hp_le0).ne'] at hinv
    set δm := (st (j + 1)).mean - m_pred
    have hquad_nn : 0 ≤ (y - H *ᵥ (st (j + 1)).mean) ⬝ᵥ
        ((st j).Sigma⁻¹ *ᵥ (y - H *ᵥ (st (j + 1)).mean)) := by
      have h := (hst_pd j).inv.posSemidef.dotProduct_mulVec_nonneg (y - H *ᵥ (st (j + 1)).mean)
      simpa only [star_trivial] using h
    have hquad_m : δm ⬝ᵥ (P_pred⁻¹ *ᵥ δm) ≤ C_q := by
      have hle_Cq := hq_le.trans hq_m_pred
      dsimp only [vbakfQuadObj] at hle_Cq
      linarith
    have hphi_pos : 0 < p_hi := hp_lo0.trans_le hp_le0
    have hdot_le : δm ⬝ᵥ δm ≤ p_hi * C_q := by
      have hd := hPinv_lb.dotProduct_mulVec_nonneg δm
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hd
      have h1 : p_hi⁻¹ * (δm ⬝ᵥ δm) ≤ C_q := hd.trans hquad_m
      calc δm ⬝ᵥ δm = p_hi * (p_hi⁻¹ * (δm ⬝ᵥ δm)) := by field_simp [hphi_pos.ne']
        _ ≤ p_hi * C_q := mul_le_mul_of_nonneg_left h1 hphi_pos.le
    have hdot_sq : ∑ k, δm k ^ 2 = δm ⬝ᵥ δm := by simp [dotProduct, sq]
    have hcoord_sq : (δm i) ^ 2 ≤ p_hi * C_q :=
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (δm k)) (Finset.mem_univ i)).trans
        (hdot_sq ▸ hdot_le)
    have hcoord_abs : |δm i| ≤ Real.sqrt (p_hi * C_q) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcoord_sq
    have htri : |(st (j + 1)).mean i| ≤ |m_pred i| + |δm i| := by
      have heq : (st (j + 1)).mean i = m_pred i + δm i := by dsimp [δm]; ring
      rw [heq]; exact abs_add_le _ _
    have hmp_le : |m_pred i| ≤ ∑ k, |m_pred k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (m_pred k)) (Finset.mem_univ i)
    dsimp [M_m]; linarith
  let M_r : ℝ := ∑ i : Fin d, (|y i| + (∑ k : Fin n, |H i k|) * M_m) ^ 2
  let sigma_hi : ℝ := max sigma_lo
    (α * s₀_hi + β * (p_hi * (H * Hᵀ).trace) + β * M_r)
  have hsigma_le : sigma_lo ≤ sigma_hi := le_max_left _ _
  have hst_sigma_ub : ∀ j : ℕ,
      (sigma_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - (st (j + 2)).Sigma).PosSemidef := fun j ↦ by
    have hcov_ub := (hst_cov (j + 1)).2.2
    have hcov_psd := (hst_cov (j + 1)).1.posSemidef
    set r := y - H *ᵥ (st (j + 2)).mean
    have hr_dot : r ⬝ᵥ r ≤ M_r := by
      dsimp [r, M_r, dotProduct]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs : |y i - (H *ᵥ (st (j + 2)).mean) i| ≤ |y i| + (∑ k, |H i k|) * M_m := by
        calc |y i - (H *ᵥ (st (j + 2)).mean) i|
            ≤ |y i| + |(H *ᵥ (st (j + 2)).mean) i| := abs_sub _ _
          _ ≤ |y i| + ∑ k, |H i k| * |(st (j + 2)).mean k| := by
              gcongr
              simpa [Matrix.mulVec, dotProduct, abs_mul] using
                Finset.abs_sum_le_sum_abs (fun k ↦ H i k * (st (j + 2)).mean k) Finset.univ
          _ ≤ |y i| + ∑ k, |H i k| * M_m := by gcongr with k _; exact hst_mean (j + 1) k
          _ = |y i| + (∑ k, |H i k|) * M_m := by rw [Finset.sum_mul]
      calc (y i - (H *ᵥ (st (j + 2)).mean) i) * (y i - (H *ᵥ (st (j + 2)).mean) i)
          = |y i - (H *ᵥ (st (j + 2)).mean) i| ^ 2 := by rw [sq_abs, sq]
        _ ≤ (|y i| + (∑ k, |H i k|) * M_m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hHPH_ub : ((p_hi * (H * Hᵀ).trace) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        H * (st (j + 2)).cov * Hᵀ).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((Matrix.isSymm_one.smul _).sub
          (hcov_psd.mul_mul_conjTranspose_same H).isHermitian.isSymm) fun x ↦ ?_
      have h1 : x ⬝ᵥ (H * (st (j + 2)).cov * Hᵀ) *ᵥ x =
          (Hᵀ *ᵥ x) ⬝ᵥ (st (j + 2)).cov *ᵥ (Hᵀ *ᵥ x) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact (Matrix.dotProduct_transpose_mulVec H _ x).symm.trans (dotProduct_comm _ _)
      have hd := hcov_ub.dotProduct_mulVec_nonneg (Hᵀ *ᵥ x)
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hd
      have hHHt : (H * Hᵀ).PosSemidef := by
        simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same H
      have h2 := dotProduct_mulVec_le_trace_mul_dotProduct hHHt x
      have hHt_dot : (Hᵀ *ᵥ x) ⬝ᵥ (Hᵀ *ᵥ x) = x ⬝ᵥ (H * Hᵀ) *ᵥ x := by
        rw [← Matrix.mulVec_mulVec]
        exact Matrix.dotProduct_transpose_mulVec H (Hᵀ *ᵥ x) x
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
      have hd' : (Hᵀ *ᵥ x) ⬝ᵥ (st (j + 2)).cov *ᵥ (Hᵀ *ᵥ x) ≤
          p_hi * ((Hᵀ *ᵥ x) ⬝ᵥ (Hᵀ *ᵥ x)) := hd
      rw [← h1, hHt_dot] at hd'
      nlinarith [(hp_lo0.trans_le hp_le0).le]
    have hrr_ub : (M_r • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec r r).PosSemidef := by
      have h1 := vecMulVec_le_dotProduct_smul_one r
      have h2 : ((M_r - r ⬝ᵥ r) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sub_nonneg.mpr hr_dot)
      have heq : M_r • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec r r =
          ((r ⬝ᵥ r) • 1 - Matrix.vecMulVec r r) + (M_r - r ⬝ᵥ r) • 1 := by
        rw [sub_smul]; abel
      rw [heq]; exact h1.add h2
    have hsum_ub : ((α * s₀_hi + β * (p_hi * (H * Hᵀ).trace) + β * M_r) •
        (1 : Matrix (Fin d) (Fin d) ℝ) - (st (j + 2)).Sigma).PosSemidef := by
      have hst_eq : (st (j + 2)).Sigma = α • SigmaPred + β • (H * (st (j + 2)).cov * Hᵀ) +
          β • Matrix.vecMulVec r r := by
        dsimp only [st, step, r, α, β, c₁, c₂]
        rw [vbakfInnerIterate_succ, vbakfInnerStepRepaired_def]
      have hcomb : (α * s₀_hi + β * (p_hi * (H * Hᵀ).trace) + β * M_r) •
          (1 : Matrix (Fin d) (Fin d) ℝ) - (st (j + 2)).Sigma =
          α • (s₀_hi • 1 - SigmaPred) +
            β • ((p_hi * (H * Hᵀ).trace) • 1 - H * (st (j + 2)).cov * Hᵀ) +
            β • (M_r • 1 - Matrix.vecMulVec r r) := by
        rw [hst_eq]; simp only [add_smul, smul_sub, smul_smul]; abel
      rw [hcomb]
      exact ((hs₀_ub.smul hα.le).add (hHPH_ub.smul hβ.le)).add (hrr_ub.smul hβ.le)
    have hmax_le : ((sigma_hi - (α * s₀_hi + β * (p_hi * (H * Hᵀ).trace) + β * M_r)) •
        (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.mpr (le_max_right _ _))
    have heq : sigma_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - (st (j + 2)).Sigma =
        ((α * s₀_hi + β * (p_hi * (H * Hᵀ).trace) + β * M_r) • 1 - (st (j + 2)).Sigma) +
          (sigma_hi - (α * s₀_hi + β * (p_hi * (H * Hᵀ).trace) + β * M_r)) • 1 := by
      rw [sub_smul]; abel
    rw [heq]; exact hsum_ub.add hmax_le
  refine ⟨sigma_lo, sigma_hi, p_lo, p_hi, M_m, hsigma_lo, hsigma_le, hp_lo, ?_, hMm_nn,
    hst_pd, hst_sigma_lb, hst_sigma_ub, hst_cov, hst_mean⟩
  have htr_nn : 0 ≤ (Hᵀ * H).trace :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same Matrix.PosSemidef.one H |>
      fun h ↦ by simpa using h.trace_nonneg
  have hp_lo_le : p_lo ≤ p_lo0 := by
    dsimp [p_lo]
    have hle : p_lo0⁻¹ ≤ p_lo0⁻¹ + sigma_lo⁻¹ * (Hᵀ * H).trace :=
      le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hsigma_lo.le) htr_nn)
    calc (p_lo0⁻¹ + sigma_lo⁻¹ * (Hᵀ * H).trace)⁻¹ ≤ (p_lo0⁻¹)⁻¹ :=
          inv_anti₀ (inv_pos.mpr hp_lo0) hle
      _ = p_lo0 := inv_inv p_lo0
  exact hp_lo_le.trans hp_le0

/-! ### 3. Variational Free-Energy Descent and Bregman Log-Determinant Lower Bound -/

/-- Variational free-energy objective `L(W, m, P)` for precision `W = Sigma⁻¹`, posterior mean `m`,
and posterior covariance `P` whose coordinate minimization yields `vbakfInnerStepRepaired`. -/
def vbakfFreeEnergy {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ) (m_pred : Fin n → ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPred nuK : ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (nuPred - d - 1) * (SigmaPred * W).trace - (nuK - d - 1) * Real.log W.det +
    (P_pred⁻¹ * P).trace + (m - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (m - m_pred)) - Real.log P.det +
    (W * (H * P * Hᵀ + Matrix.vecMulVec (y - H *ᵥ m) (y - H *ᵥ m))).trace

/-- Exact free-energy decrease in the `(m, P)` block minimization step. -/
theorem vbakfFreeEnergy_sub_step_mean_cov {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) (nuPred nuK : ℝ) (SigmaPred : Matrix (Fin d) (Fin d) ℝ)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) (m : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hPcur : P.PosDef) :
    let s' := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred ⟨W⁻¹, m, P⟩
    vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred W m P -
      vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred W s'.mean s'.cov =
        (m - s'.mean) ⬝ᵥ (s'.cov⁻¹ *ᵥ (m - s'.mean)) + PaperLib.Matrix.logDetDiv P s'.cov := by
  dsimp only
  let s' := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred ⟨W⁻¹, m, P⟩
  have hWinv_pd : (W⁻¹).PosDef := hW.inv
  have hWinv_inv : (W⁻¹)⁻¹ = W := by
    let _ := hW.isUnit.invertible; exact Matrix.inv_inv_of_invertible W
  have hcov_eq : s'.cov = kalmanMeasUpdateCov H W⁻¹ P_pred :=
    vbakfInnerStepRepaired_cov_eq hP m_pred H y nuPred nuK SigmaPred hWinv_pd
  have hcov_pd : s'.cov.PosDef := hcov_eq ▸ posDef_kalmanMeasUpdateCov_of_posDef H hP hWinv_pd
  have hcov_inv : s'.cov⁻¹ = P_pred⁻¹ + Hᵀ * W * H := by
    rw [hcov_eq, inv_kalmanMeasUpdateCov_eq_precision H hP hWinv_pd, hWinv_inv]
  have hquad := vbakfInnerStepRepaired_quadObj_sub hP m_pred H y nuPred nuK SigmaPred
    (st := ⟨W⁻¹, m, P⟩) hWinv_pd m
  rw [hWinv_inv] at hquad
  have hlogdet := PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hPcur hcov_pd
  simp only [RCLike.re_to_real] at hlogdet
  have htr_id : (s'.cov⁻¹ * s'.cov).trace = (Fintype.card (Fin n) : ℝ) := by
    let _ := hcov_pd.isUnit.invertible
    rw [Matrix.inv_mul_of_invertible, Matrix.trace_one]
  dsimp [vbakfFreeEnergy, vbakfQuadObj] at hquad ⊢
  simp only [Matrix.mul_add, Matrix.trace_add, trace_mul_vecMulVec, trace_mul_conjTranspose_right]
  have hP1 : (P_pred⁻¹ * P).trace + ((Hᵀ * W * H) * P).trace = (P * s'.cov⁻¹).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, ← hcov_inv, Matrix.trace_mul_comm]
  have hP2 : (P_pred⁻¹ * s'.cov).trace + ((Hᵀ * W * H) * s'.cov).trace =
      (Fintype.card (Fin n) : ℝ) := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, ← hcov_inv, htr_id]
  linarith [hquad, hlogdet, hP1, hP2]

/-- Exact free-energy decrease in the `W = Sigma⁻¹` block minimization step. -/
theorem vbakfFreeEnergy_sub_step_precision {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ)
    {nuPred nuK : ℝ} (hnu : (d : ℝ) + 1 < nuPred) (hnuK : nuK = nuPred + 1)
    {SigmaPred : Matrix (Fin d) (Fin d) ℝ} (hSigma0 : SigmaPred.PosDef)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) (m : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hPcov :
      (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred ⟨W⁻¹, m, P⟩).cov.PosSemidef) :
    let s' := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred ⟨W⁻¹, m, P⟩
    vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred W s'.mean s'.cov -
      vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred s'.Sigma⁻¹ s'.mean s'.cov =
        (nuK - d - 1) * PaperLib.Matrix.logDetDiv W s'.Sigma⁻¹ := by
  dsimp only
  let s' := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred ⟨W⁻¹, m, P⟩
  set c₁ : ℝ := nuPred - d - 1
  set c₂ : ℝ := nuK - d - 1
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  have hc₂ : 0 < c₂ := by dsimp [c₂]; linarith
  have hs'_pd : s'.Sigma.PosDef := by
    have heq : s'.Sigma = (c₁ / c₂) • SigmaPred +
        ((1 / c₂) • (H * s'.cov * Hᵀ) +
          (1 / c₂) • Matrix.vecMulVec (y - H *ᵥ s'.mean) (y - H *ᵥ s'.mean)) := by
      dsimp only [s', c₁, c₂]; rw [vbakfInnerStepRepaired_def]; dsimp only; abel
    rw [heq]
    exact (hSigma0.smul (div_pos hc₁ hc₂)).add_posSemidef
      (((hPcov.mul_mul_conjTranspose_same H).smul (div_pos zero_lt_one hc₂).le).add
        ((posSemidef_vecMulVec_self _).smul (div_pos zero_lt_one hc₂).le))
  have hW'_pd : (s'.Sigma⁻¹).PosDef := hs'_pd.inv
  have hW'_inv : (s'.Sigma⁻¹)⁻¹ = s'.Sigma := by
    let _ := hs'_pd.isUnit.invertible; exact Matrix.inv_inv_of_invertible s'.Sigma
  have hlogdet := PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hW hW'_pd
  simp only [RCLike.re_to_real, hW'_inv] at hlogdet
  have htr_id : (s'.Sigma * s'.Sigma⁻¹).trace = (Fintype.card (Fin d) : ℝ) := by
    let _ := hs'_pd.isUnit.invertible
    rw [Matrix.mul_inv_of_invertible, Matrix.trace_one]
  set R : Matrix (Fin d) (Fin d) ℝ :=
    H * s'.cov * Hᵀ + Matrix.vecMulVec (y - H *ᵥ s'.mean) (y - H *ᵥ s'.mean)
  set M : Matrix (Fin d) (Fin d) ℝ := c₁ • SigmaPred + R
  have hM_eq : M = c₂ • s'.Sigma := by
    have hs_eq : s'.Sigma = (c₁ / c₂) • SigmaPred + (1 / c₂) • R := by
      dsimp only [s', R, c₁, c₂]; rw [vbakfInnerStepRepaired_def]; dsimp only
      rw [smul_add]; abel
    rw [hs_eq, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc₂.ne',
      mul_one_div_cancel hc₂.ne', one_smul]
  have hW_lin : c₁ * (SigmaPred * W).trace + (W * R).trace = (M * W).trace := by
    dsimp [M]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm W]
  have hW'_lin : c₁ * (SigmaPred * s'.Sigma⁻¹).trace + (s'.Sigma⁻¹ * R).trace =
      (M * s'.Sigma⁻¹).trace := by
    dsimp [M]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm s'.Sigma⁻¹]
  have hMW : (M * W).trace = c₂ * (W * s'.Sigma).trace := by
    rw [hM_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  have hMW' : (M * s'.Sigma⁻¹).trace = c₂ * (Fintype.card (Fin d) : ℝ) := by
    rw [hM_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_id]
  have hdiff : vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred W s'.mean s'.cov -
      vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred s'.Sigma⁻¹ s'.mean s'.cov =
      (c₁ * (SigmaPred * W).trace + (W * R).trace) -
        (c₁ * (SigmaPred * s'.Sigma⁻¹).trace + (s'.Sigma⁻¹ * R).trace) -
        c₂ * (Real.log W.det - Real.log (s'.Sigma⁻¹).det) := by
    dsimp only [vbakfFreeEnergy, c₁, c₂, R]
    ring
  rw [hdiff, hW_lin, hW'_lin, hMW, hMW', hlogdet]
  ring

/-- Monotone descent of `vbakfFreeEnergy` along the repaired VB-AKF inner iterate sequence,
quantified by `(nuK - d - 1) * Matrix.logDetDiv W^{(j)} W^{(j+1)}`. -/
theorem vbakfFreeEnergy_antitone_iterate {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) {nuPred nuK : ℝ} (hnu : (d : ℝ) + 1 < nuPred) (hnuK : nuK = nuPred + 1)
    {SigmaPred : Matrix (Fin d) (Fin d) ℝ} (hSigma0 : SigmaPred.PosDef) (j : ℕ) :
    let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
    let st := vbakfInnerIterate step m_pred P_pred SigmaPred
    vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred
        (st (j + 2)).Sigma⁻¹ (st (j + 2)).mean (st (j + 2)).cov +
      (nuK - d - 1) * PaperLib.Matrix.logDetDiv (st (j + 1)).Sigma⁻¹ (st (j + 2)).Sigma⁻¹ ≤
      vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred
        (st (j + 1)).Sigma⁻¹ (st (j + 1)).mean (st (j + 1)).cov := by
  dsimp only
  let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
  let st := vbakfInnerIterate step m_pred P_pred SigmaPred
  set s1 := st (j + 1)
  set s2 := st (j + 2)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hst_pd, _, _, hst_cov, _⟩ :=
    vbakfInnerIterate_posDef_and_bounds hP m_pred H y hnu hnuK hSigma0
  have hs1_pd : s1.Sigma.PosDef := hst_pd (j + 1)
  have hW_pd : (s1.Sigma⁻¹).PosDef := hs1_pd.inv
  have hWinv : (s1.Sigma⁻¹)⁻¹ = s1.Sigma := by
    let _ := hs1_pd.isUnit.invertible
    exact Matrix.inv_inv_of_invertible _
  have hs'_eq : vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
      ⟨(s1.Sigma⁻¹)⁻¹, s1.mean, s1.cov⟩ = s2 := by
    rw [hWinv]
    exact (vbakfInnerIterate_succ step m_pred P_pred SigmaPred (j + 1)).symm
  have hcov2_psd : (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
      ⟨(s1.Sigma⁻¹)⁻¹, s1.mean, s1.cov⟩).cov.PosSemidef := by
    rw [hs'_eq]; exact (hst_cov (j + 1)).1.posSemidef
  have hA := vbakfFreeEnergy_sub_step_mean_cov hP m_pred H y nuPred nuK SigmaPred
    hW_pd s1.mean (hst_cov j).1
  have hB := vbakfFreeEnergy_sub_step_precision P_pred m_pred H y hnu hnuK hSigma0
    hW_pd s1.mean s1.cov hcov2_psd
  dsimp only at hA hB
  rw [hs'_eq] at hA hB
  have hquad_nn : 0 ≤ (s1.mean - s2.mean) ⬝ᵥ (s2.cov⁻¹ *ᵥ (s1.mean - s2.mean)) := by
    have h := (hst_cov (j + 1)).1.inv.posSemidef.dotProduct_mulVec_nonneg (s1.mean - s2.mean)
    simpa only [star_trivial] using h
  have hld_nn : 0 ≤ PaperLib.Matrix.logDetDiv s1.cov s2.cov :=
    PaperLib.Matrix.PosDef.logDetDiv_nonneg (hst_cov j).1 (hst_cov (j + 1)).1
  linarith

/-- Full monotone descent inequality for `vbakfFreeEnergy` along the repaired VB-AKF inner
iterate sequence, retaining both the `(m, P)` block quadratic and log-determinant divergence
terms alongside the `(nuK - d - 1) * Matrix.logDetDiv` precision term. -/
theorem vbakfFreeEnergy_antitone_iterate_full {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) {nuPred nuK : ℝ} (hnu : (d : ℝ) + 1 < nuPred) (hnuK : nuK = nuPred + 1)
    {SigmaPred : Matrix (Fin d) (Fin d) ℝ} (hSigma0 : SigmaPred.PosDef) (j : ℕ) :
    let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
    let st := vbakfInnerIterate step m_pred P_pred SigmaPred
    vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred
        (st (j + 2)).Sigma⁻¹ (st (j + 2)).mean (st (j + 2)).cov +
      ((st (j + 1)).mean - (st (j + 2)).mean) ⬝ᵥ
        ((st (j + 2)).cov⁻¹ *ᵥ ((st (j + 1)).mean - (st (j + 2)).mean)) +
      PaperLib.Matrix.logDetDiv (st (j + 1)).cov (st (j + 2)).cov +
      (nuK - d - 1) * PaperLib.Matrix.logDetDiv (st (j + 1)).Sigma⁻¹ (st (j + 2)).Sigma⁻¹ ≤
      vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred
        (st (j + 1)).Sigma⁻¹ (st (j + 1)).mean (st (j + 1)).cov := by
  dsimp only
  let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
  let st := vbakfInnerIterate step m_pred P_pred SigmaPred
  set s1 := st (j + 1)
  set s2 := st (j + 2)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hst_pd, _, _, hst_cov, _⟩ :=
    vbakfInnerIterate_posDef_and_bounds hP m_pred H y hnu hnuK hSigma0
  have hs1_pd : s1.Sigma.PosDef := hst_pd (j + 1)
  have hW_pd : (s1.Sigma⁻¹).PosDef := hs1_pd.inv
  have hWinv : (s1.Sigma⁻¹)⁻¹ = s1.Sigma := by
    let _ := hs1_pd.isUnit.invertible
    exact Matrix.inv_inv_of_invertible _
  have hs'_eq : vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
      ⟨(s1.Sigma⁻¹)⁻¹, s1.mean, s1.cov⟩ = s2 := by
    rw [hWinv]
    exact (vbakfInnerIterate_succ step m_pred P_pred SigmaPred (j + 1)).symm
  have hcov2_psd : (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
      ⟨(s1.Sigma⁻¹)⁻¹, s1.mean, s1.cov⟩).cov.PosSemidef := by
    rw [hs'_eq]; exact (hst_cov (j + 1)).1.posSemidef
  have hA := vbakfFreeEnergy_sub_step_mean_cov hP m_pred H y nuPred nuK SigmaPred
    hW_pd s1.mean (hst_cov j).1
  have hB := vbakfFreeEnergy_sub_step_precision P_pred m_pred H y hnu hnuK hSigma0
    hW_pd s1.mean s1.cov hcov2_psd
  dsimp only at hA hB
  rw [hs'_eq] at hA hB
  linarith

end Papers.arxiv_1308_5875
