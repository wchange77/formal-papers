module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jindi Zhong, Ziyuan Guo, Hongxia Wang,
   Huanshui Zhang, "An Efficient Algorithm for Learning-Based Visual Localization",
   arXiv:2511.04232, https://arxiv.org/abs/2511.04232v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2511_04232.AlgorithmEquivalence
public import Papers.arxiv_2511_04232.Defs

/-!
# Curvature Bounds, Preconditioner Coercivity, and Per-Step Residual Estimates

Formalizes the second-moment Loewner and spectral norm bounds, step-size
contraction bounds with a `Fin 2` converse counterexample, preconditioner
coercivity with a `Fin 2` non-commuting counterexample, and Appendix A
per-step residual and smoothing bounds for Diag-OCP (`arXiv:2511.04232v1`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2511_04232

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {d : ℕ}

/-! ### Private quadratic-form and operator-norm helpers -/

private lemma toEuclideanLin_inner_eq (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin A v⟫ = WithLp.ofLp u ⬝ᵥ A *ᵥ WithLp.ofLp v := by
  change ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A v⟫ = _
  exact Matrix.inner_toEuclideanCLM A u v

private lemma dotProduct_self_ofLp (x : EuclideanSpace ℝ (Fin d)) :
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma quadForm_lower_of_posSemidef_sub {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hlo : (A - c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    c * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanLin A x⟫ := by
  have hnonneg := hlo.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hnonneg
  rwa [toEuclideanLin_inner_eq, ← dotProduct_self_ofLp]

private lemma quadForm_upper_of_posSemidef_sub {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hhi : (c • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Matrix.toEuclideanLin A x⟫ ≤ c * ‖x‖ ^ 2 := by
  have hnonneg := hhi.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hnonneg
  rwa [toEuclideanLin_inner_eq, ← dotProduct_self_ofLp]

private lemma posDef_of_posSemidef_sub {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hlo : (A - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) : A.PosDef := by
  simpa [sub_add_cancel] using (Matrix.PosDef.one.smul hμ).posSemidef_add hlo

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma symmetric_opNorm_le_of_quadForm_bound {A : Matrix (Fin d) (Fin d) ℝ}
    (hSym : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin d), |⟪x, Matrix.toEuclideanLin A x⟫| ≤ C * ‖x‖ ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  set T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A
  have hT_apply : ∀ v, T v = Matrix.toEuclideanLin A v := fun _ ↦ rfl
  by_cases hx : T x = 0
  · rw [hx, norm_zero]; positivity
  have hT_sym : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪T u, v⟫ = ⟪u, T v⟫ := by
    intro u v
    rw [real_inner_comm, hT_apply, hT_apply, toEuclideanLin_inner_eq, toEuclideanLin_inner_eq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show A j i = A i j from congrFun (congrFun hSym.eq i) j]; ring
  have hpol : ∀ u v : EuclideanSpace ℝ (Fin d),
      4 * ⟪T u, v⟫ = ⟪u + v, T (u + v)⟫ - ⟪u - v, T (u - v)⟫ := by
    intro u v
    have hvu : ⟪v, T u⟫ = ⟪u, T v⟫ := by rw [real_inner_comm, hT_sym]
    simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
    rw [hT_sym u v, hvu]; ring
  have h4 : ∀ u v : EuclideanSpace ℝ (Fin d), 4 * ⟪T u, v⟫ ≤ 2 * C * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    intro u v; rw [hpol u v]
    have hplus : ⟪u + v, T (u + v)⟫ ≤ C * ‖u + v‖ ^ 2 := (abs_le.mp (hquad (u + v))).2
    have hminus : -(C * ‖u - v‖ ^ 2) ≤ ⟪u - v, T (u - v)⟫ := (abs_le.mp (hquad (u - v))).1
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      simpa [sq] using parallelogram_law_with_norm ℝ u v
    nlinarith
  set y : EuclideanSpace ℝ (Fin d) := (‖x‖ / ‖T x‖) • T x
  have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hx
  have hy_norm : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg x) hTx_pos.le),
      div_mul_cancel₀ _ hTx_pos.ne']
  have hTxy : ⟪T x, y⟫ = ‖x‖ * ‖T x‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hTx_pos.ne']
  have hineq := h4 x y
  rw [hTxy, hy_norm] at hineq
  by_cases hx0 : ‖x‖ = 0
  · exfalso; exact hx (by simp [norm_eq_zero.mp hx0])
  · exact le_of_mul_le_mul_left (by linarith : ‖x‖ * ‖T x‖ ≤ ‖x‖ * (C * ‖x‖))
      (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0))

private lemma opNorm_inv_le_of_posDef_lower {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hlo : (A - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) : ‖A⁻¹‖ ≤ μ⁻¹ := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp (posDef_of_posSemidef_sub hμ hlo).isUnit
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hμ.le) fun w ↦ ?_
  set v : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin A⁻¹ w
  have hAv : Matrix.toEuclideanLin A v = w := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hdet]; simp
  have hmul : μ * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ :=
    (hAv ▸ quadForm_lower_of_posSemidef_sub hlo v).trans (real_inner_le_norm v w)
  by_cases hv : v = 0
  · change ‖v‖ ≤ μ⁻¹ * ‖w‖; rw [hv, norm_zero]; positivity
  · have hμv : μ * ‖v‖ ≤ ‖w‖ :=
      le_of_mul_le_mul_left (by linarith : ‖v‖ * (μ * ‖v‖) ≤ ‖v‖ * ‖w‖) (norm_pos_iff.mpr hv)
    change ‖v‖ ≤ μ⁻¹ * ‖w‖; rwa [inv_mul_eq_div, le_div_iff₀' hμ]

private lemma le_of_posSemidef_bounds [NeZero d] {μ G_d : ℝ} {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat).PosSemidef) : μ ≤ G_d := by
  have h0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have h1 := hlo.diag_nonneg (i := h0); have h2 := hhi.diag_nonneg (i := h0)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h1 h2
  linarith

private lemma geom_sum_matrix_sub (A : Matrix (Fin d) (Fin d) ℝ) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, A ^ i) * (1 - A) = 1 - A ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Matrix.add_mul, geom_sum_matrix_sub A n, Matrix.mul_sub,
      Matrix.mul_one, ← pow_succ]; abel

private lemma diagOcpGamma_smul_eq_sum {μ α : ℝ} (hμ : 0 < μ)
    {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (k : ℕ) :
    diagOcpGamma (α • (1 : Matrix (Fin d) (Fin d) ℝ)) D_hat k =
      α • ∑ i ∈ Finset.range (k + 1), (1 - α • D_hat) ^ i := by
  have hdet : IsUnit D_hat.det :=
    D_hat.isUnit_iff_isUnit_det.mp (posDef_of_posSemidef_sub hμ hlo).isUnit
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - α • D_hat
  have hsum : (∑ i ∈ Finset.range (k + 1), A ^ i) * (α • D_hat) = 1 - A ^ (k + 1) := by
    rw [show α • D_hat = 1 - A by simp [A], geom_sum_matrix_sub A (k + 1)]
  rw [diagOcpGamma_apply, Matrix.smul_mul, Matrix.one_mul]
  change (1 - A ^ (k + 1)) * D_hat⁻¹ = α • ∑ i ∈ Finset.range (k + 1), A ^ i
  calc
    (1 - A ^ (k + 1)) * D_hat⁻¹
      = ((∑ i ∈ Finset.range (k + 1), A ^ i) * (α • D_hat)) * D_hat⁻¹ := by rw [← hsum]
    _ = α • ((∑ i ∈ Finset.range (k + 1), A ^ i) * (D_hat * D_hat⁻¹)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = α • ∑ i ∈ Finset.range (k + 1), A ^ i := by
        rw [Matrix.mul_nonsing_inv D_hat hdet, Matrix.mul_one]

private lemma inner_conj_symmetric {S B : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, Matrix.toEuclideanLin (S * B * S) v⟫ =
      ⟪Matrix.toEuclideanLin S v, Matrix.toEuclideanLin B (Matrix.toEuclideanLin S v)⟫ := by
  rw [toEuclideanLin_inner_eq, toEuclideanLin_inner_eq]
  have hSv : WithLp.ofLp (Matrix.toEuclideanLin S v) = S *ᵥ WithLp.ofLp v := rfl
  rw [hSv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.isSymm.eq]

private lemma one_sub_pow_ge_one_sub {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - β ≤ 1 - β ^ k := by
  have : β ^ k ≤ β := by simpa using pow_le_pow_of_le_one hβ₀ hβ₁.le hk
  linarith

private lemma norm_diagOcpFirstMomentHat_le_div_pow {β₁ H_g : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hHg : 0 ≤ H_g)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k)
    (hg : ∀ j, 1 ≤ j → j ≤ k → ‖g j‖ ≤ H_g) :
    ‖diagOcpFirstMomentHat β₁ g k‖ ≤ H_g / (1 - β₁ ^ k) := by
  have hpos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk
  refine (norm_diagOcpFirstMomentHat_le hβ₁₀ hβ₁₁ hHg g hk hg).trans ?_
  rw [le_div_iff₀ hpos]
  nlinarith [pow_nonneg hβ₁₀ k]

/-! ### Lemma 2: Second-moment Loewner and spectral norm bounds -/

/-- Under `\mu I \preceq H_j` for `1 \le j \le k` with `0 \le \beta_2 < 1` and `1 \le k`, the
bias-corrected second moment satisfies `\mu I \preceq \hat{D}_k`. -/
theorem posSemidef_diagOcpSecondMomentHat_sub {μ β₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hlo : ∀ j, 1 ≤ j → j ≤ k → (H j - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    (diagOcpSecondMomentHat β₂ H k - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  rcases k with _ | m
  · omega
  have hpos : 0 < 1 - β₂ ^ (m + 1) := one_sub_pow_pos hβ₀ hβ₁ hk
  rw [diagOcpSecondMomentHat_succ, diagOcpSecondMoment_eq_sum]
  have hsum_pow :
      (∑ j ∈ Finset.range (m + 1), β₂ ^ (m + 1 - 1 - j)) =
        ∑ j ∈ Finset.range (m + 1), β₂ ^ j := by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun j ↦ β₂ ^ j) (m + 1)
  have hcoeff :
      (1 - β₂ ^ (m + 1))⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (1 - β₂) * β₂ ^ (m + 1 - 1 - j) = 1 := by
    rw [← Finset.mul_sum, hsum_pow, one_sub_mul_sum_pow_eq, inv_mul_cancel₀ hpos.ne']
  have hdiff :
      (1 - β₂ ^ (m + 1))⁻¹ •
            (∑ j ∈ Finset.range (m + 1), ((1 - β₂) * β₂ ^ (m + 1 - 1 - j)) • H (j + 1)) -
          μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
        (1 - β₂ ^ (m + 1))⁻¹ •
          ∑ j ∈ Finset.range (m + 1),
            ((1 - β₂) * β₂ ^ (m + 1 - 1 - j)) • (H (j + 1) - μ • 1) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, smul_sub, ← Finset.sum_smul, smul_smul, hcoeff, one_smul]
  rw [hdiff]
  exact (Matrix.posSemidef_sum _ fun j hj ↦
    (hlo (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)).smul
      (mul_nonneg (sub_nonneg.mpr hβ₁.le) (pow_nonneg hβ₀ _))).smul
    (inv_nonneg.mpr hpos.le)

/-- Under `H_j \preceq G_d I` for `1 \le j \le k` with `0 \le \beta_2 < 1` and `1 \le k`, the
bias-corrected second moment satisfies `\hat{D}_k \preceq G_d I`. -/
theorem posSemidef_sub_diagOcpSecondMomentHat {G_d β₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hhi : ∀ j, 1 ≤ j → j ≤ k → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j).PosSemidef) :
    (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - diagOcpSecondMomentHat β₂ H k).PosSemidef := by
  rcases k with _ | m
  · omega
  have hpos : 0 < 1 - β₂ ^ (m + 1) := one_sub_pow_pos hβ₀ hβ₁ hk
  rw [diagOcpSecondMomentHat_succ, diagOcpSecondMoment_eq_sum]
  have hsum_pow :
      (∑ j ∈ Finset.range (m + 1), β₂ ^ (m + 1 - 1 - j)) =
        ∑ j ∈ Finset.range (m + 1), β₂ ^ j := by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun j ↦ β₂ ^ j) (m + 1)
  have hcoeff :
      (1 - β₂ ^ (m + 1))⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (1 - β₂) * β₂ ^ (m + 1 - 1 - j) = 1 := by
    rw [← Finset.mul_sum, hsum_pow, one_sub_mul_sum_pow_eq, inv_mul_cancel₀ hpos.ne']
  have hdiff :
      G_d • (1 : Matrix (Fin d) (Fin d) ℝ) -
          (1 - β₂ ^ (m + 1))⁻¹ •
            (∑ j ∈ Finset.range (m + 1), ((1 - β₂) * β₂ ^ (m + 1 - 1 - j)) • H (j + 1)) =
        (1 - β₂ ^ (m + 1))⁻¹ •
          ∑ j ∈ Finset.range (m + 1),
            ((1 - β₂) * β₂ ^ (m + 1 - 1 - j)) • (G_d • 1 - H (j + 1)) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, smul_sub, ← Finset.sum_smul, smul_smul, hcoeff, one_smul]
  rw [hdiff]
  exact (Matrix.posSemidef_sum _ fun j hj ↦
    (hhi (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)).smul
      (mul_nonneg (sub_nonneg.mpr hβ₁.le) (pow_nonneg hβ₀ _))).smul
    (inv_nonneg.mpr hpos.le)

/-- Spectral operator norm bound `\|\hat{D}_k\| \le G_d` under `\mu I \preceq H_j \preceq G_d I`.
-/
theorem norm_diagOcpSecondMomentHat_le {μ G_d β₂ : ℝ} (hμ : 0 < μ) (hG : 0 < G_d)
    (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hlo : ∀ j, 1 ≤ j → j ≤ k → (H j - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : ∀ j, 1 ≤ j → j ≤ k → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j).PosSemidef) :
    ‖diagOcpSecondMomentHat β₂ H k‖ ≤ G_d := by
  have hloD := posSemidef_diagOcpSecondMomentHat_sub hβ₀ hβ₁ H hk hlo
  have hhiD := posSemidef_sub_diagOcpSecondMomentHat hβ₀ hβ₁ H hk hhi
  refine symmetric_opNorm_le_of_quadForm_bound (posDef_of_posSemidef_sub hμ hloD).isHermitian hG.le
    fun x ↦ abs_le.mpr ⟨by nlinarith [quadForm_lower_of_posSemidef_sub hloD x, sq_nonneg ‖x‖],
      quadForm_upper_of_posSemidef_sub hhiD x⟩

/-- Inverse spectral operator norm bound `\|\hat{D}_k^{-1}\| \le \mu^{-1}` under
`\mu I \preceq H_j`. -/
theorem norm_diagOcpSecondMomentHat_inv_le {μ β₂ : ℝ} (hμ : 0 < μ) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hlo : ∀ j, 1 ≤ j → j ≤ k → (H j - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    ‖(diagOcpSecondMomentHat β₂ H k)⁻¹‖ ≤ μ⁻¹ :=
  opNorm_inv_le_of_posDef_lower hμ (posSemidef_diagOcpSecondMomentHat_sub hβ₀ hβ₁ H hk hlo)

/-! ### Lemma 3: Step-size contraction, Loewner bounds, and counterexample -/

/-- Counterexample on `Fin 2` refuting the literal converse direction: taking
`\mu = 1`, `G_d = 1`, `\beta_2 = 0`, `H_j = I`, and `M = (3/2) I` satisfies every hypothesis
including `‖I - M \hat{D}_1‖ = 1/2 < 1`, yet neither `(3/2) \le \mu / (2 G_d^2)` nor
`‖I - M \hat{D}_1‖ \le 1 - (3/2)\mu` holds. -/
theorem exists_counterexample_lemma3_converse_fin2 :
    let μ : ℝ := 1
    let G_d : ℝ := 1
    let β₂ : ℝ := 0
    let α : ℝ := 3 / 2
    let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := α • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    0 < μ ∧ 0 < G_d ∧ 0 ≤ β₂ ∧ β₂ < 1 ∧
      (∀ j, 1 ≤ j → j ≤ 1 →
        (H j - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        (G_d • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H j).PosSemidef) ∧
      ‖1 - M * diagOcpSecondMomentHat β₂ H 1‖ < 1 ∧
      ¬ α ≤ μ / (2 * G_d ^ 2) ∧
      ¬ ‖1 - M * diagOcpSecondMomentHat β₂ H 1‖ ≤ 1 - α * μ := by
  dsimp only
  have hD1 : diagOcpSecondMomentHat (0 : ℝ) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 1 := by
    simp
  have hnorm : ‖1 - ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      diagOcpSecondMomentHat (0 : ℝ) (fun _ ↦ 1) 1‖ = (1 / 2 : ℝ) := by
    rw [hD1, Matrix.mul_one]
    have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (3 / 2 : ℝ) • 1 =
        Matrix.diagonal (fun _ ↦ (-1 / 2 : ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    refine le_antisymm (by rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro _; norm_num)
      ((by norm_num : (1 / 2 : ℝ) ≤ ‖(-1 / 2 : ℝ)‖).trans
        (norm_le_pi_norm (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) (0 : Fin 2)))
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, fun _ _ _ ↦ by simp [PosSemidef.zero],
    by rw [hnorm]; norm_num, by norm_num, by rw [hnorm]; norm_num⟩

/-- Lower Loewner bound `(1 - \alpha \hat{D}) \succeq 0` for `0 < \alpha \le 1 / G_d`. -/
theorem posSemidef_one_sub_smul_diagOcpSecondMomentHat {G_d α : ℝ} (hG : 0 < G_d)
    (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d) {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hhi : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat).PosSemidef) :
    (1 - α • D_hat).PosSemidef := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) - α • D_hat =
      (1 - α * G_d) • (1 : Matrix (Fin d) (Fin d) ℝ) + α • (G_d • 1 - D_hat) := by
    rw [smul_sub, smul_smul, sub_smul, one_smul]; abel
  rw [h1]
  exact (Matrix.PosSemidef.one.smul (by linarith [(le_div_iff₀ hG).mp hαG])).add (hhi.smul hα₀.le)

/-- Upper Loewner bound `(1 - \alpha \mu) I - (1 - \alpha \hat{D}) \succeq 0` for `0 < \alpha`. -/
theorem posSemidef_sub_one_sub_smul_diagOcpSecondMomentHat {μ α : ℝ} (hα₀ : 0 < α)
    {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    ((1 - α * μ) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 - α • D_hat)).PosSemidef := by
  have h1 : (1 - α * μ) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 - α • D_hat) =
      α • (D_hat - μ • 1) := by rw [sub_smul, one_smul, smul_sub, smul_smul]; abel
  rw [h1]; exact hlo.smul hα₀.le

/-- Sharp repaired contraction bound: under `\mu I \preceq \hat{D} \preceq G_d I`, for any scalar
learning rate `0 < \alpha \le 1 / G_d`, `‖I - (\alpha I) \hat{D}‖ \le 1 - \alpha \mu < 1`. -/
theorem norm_one_sub_smul_secondMomentHat_le [NeZero d] {μ G_d α : ℝ} (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d) {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat).PosSemidef) :
    ‖1 - (α • (1 : Matrix (Fin d) (Fin d) ℝ)) * D_hat‖ ≤ 1 - α * μ ∧ 1 - α * μ < 1 := by
  have hlo0 : ((1 - α • D_hat) - (0 : ℝ) • 1).PosSemidef := by
    simpa using posSemidef_one_sub_smul_diagOcpSecondMomentHat hG hα₀ hαG hhi
  have hhi0 := posSemidef_sub_one_sub_smul_diagOcpSecondMomentHat hα₀ hlo
  rw [Matrix.smul_mul, Matrix.one_mul]
  have hμ_le_G : μ ≤ G_d := le_of_posSemidef_bounds hlo hhi
  have h1am : 0 ≤ 1 - α * μ := by
    have : α * μ ≤ 1 := by
      calc
        α * μ ≤ (1 / G_d) * G_d := mul_le_mul hαG hμ_le_G hμ.le (by positivity)
        _ = 1 := one_div_mul_cancel hG.ne'
    linarith
  refine ⟨symmetric_opNorm_le_of_quadForm_bound
    (posSemidef_one_sub_smul_diagOcpSecondMomentHat hG hα₀ hαG hhi).isHermitian h1am fun x ↦
      abs_le.mpr ⟨by nlinarith [quadForm_lower_of_posSemidef_sub hlo0 x, sq_nonneg ‖x‖],
        quadForm_upper_of_posSemidef_sub hhi0 x⟩,
    by linarith [mul_pos hα₀ hμ]⟩

/-- Specialization of `norm_one_sub_smul_secondMomentHat_le` on the step-size range
`0 < α ≤ μ / (2 * G_d ^ 2)`, yielding `1 / 2 ≤ 1 - α * G_d` in addition to contraction. -/
theorem norm_one_sub_smul_secondMomentHat_le_of_le [NeZero d] {μ G_d α : ℝ} (hμ : 0 < μ)
    (hG : 0 < G_d) (hα₀ : 0 < α) (hα_le : α ≤ μ / (2 * G_d ^ 2))
    {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat).PosSemidef) :
    ‖1 - (α • (1 : Matrix (Fin d) (Fin d) ℝ)) * D_hat‖ ≤ 1 - α * μ ∧
      1 - α * μ < 1 ∧ (1 / 2 : ℝ) ≤ 1 - α * G_d := by
  have hμ_le_G : μ ≤ G_d := le_of_posSemidef_bounds hlo hhi
  have hα_half : α ≤ 1 / (2 * G_d) := by
    calc
      α ≤ μ / (2 * G_d ^ 2) := hα_le
      _ ≤ G_d / (2 * G_d ^ 2) := by gcongr
      _ = 1 / (2 * G_d) := by field_simp [hG.ne']
  obtain ⟨hn, hlt⟩ := norm_one_sub_smul_secondMomentHat_le hμ hG hα₀
    (hα_half.trans (by gcongr; linarith)) hlo hhi
  have hhalf : (1 / 2 : ℝ) ≤ 1 - α * G_d := by
    have : α * G_d ≤ 1 / 2 := by
      calc
        α * G_d ≤ (1 / (2 * G_d)) * G_d := by gcongr
        _ = 1 / 2 := by field_simp [hG.ne']
    linarith
  exact ⟨hn, hlt, hhalf⟩

/-- General operator norm bound on `\Gamma_k`: if `‖I - M \hat{D}‖ \le \rho` and
`‖\hat{D}^{-1}‖ \le \mu^{-1}`, then `‖\Gamma_k‖ \le (1 + \rho^{k+1}) \mu^{-1}`. -/
theorem norm_diagOcpGamma_le {M D_hat : Matrix (Fin d) (Fin d) ℝ} {ρ μ : ℝ}
    (hA : ‖1 - M * D_hat‖ ≤ ρ) (hDinv : ‖D_hat⁻¹‖ ≤ μ⁻¹) (k : ℕ) :
    ‖diagOcpGamma M D_hat k‖ ≤ (1 + ρ ^ (k + 1)) * μ⁻¹ := by
  rw [diagOcpGamma_apply]
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hA
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simp
  have hpow : ‖(1 - M * D_hat) ^ (k + 1)‖ ≤ ρ ^ (k + 1) :=
    (norm_pow_le' _ (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)
  have hleft : ‖1 - (1 - M * D_hat) ^ (k + 1)‖ ≤ 1 + ρ ^ (k + 1) :=
    (norm_sub_le _ _).trans (add_le_add h1 hpow)
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul hleft hDinv (norm_nonneg _) (by positivity))

/-- For scalar learning rate `0 < α ≤ 1 / G_d` and `\mu I \preceq \hat{D} \preceq G_d I`,
`\Gamma_k = (I - (I - \alpha \hat{D})^{k+1}) \hat{D}^{-1}` is positive semidefinite. -/
theorem posSemidef_diagOcpGamma_smul {μ G_d α : ℝ} (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d) {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat).PosSemidef) (k : ℕ) :
    (diagOcpGamma (α • (1 : Matrix (Fin d) (Fin d) ℝ)) D_hat k).PosSemidef := by
  rw [diagOcpGamma_smul_eq_sum hμ hlo k]
  have hA := posSemidef_one_sub_smul_diagOcpSecondMomentHat hG hα₀ hαG hhi
  exact (Matrix.posSemidef_sum _ fun i _ ↦ hA.pow i).smul hα₀.le

/-- Upper Loewner bound `\Gamma_k \preceq \mu^{-1} I` for scalar step size `α ≤ 1 / G_d` under
`\mu I \preceq \hat{D} \preceq G_d I`. -/
theorem posSemidef_sub_diagOcpGamma_smul {μ G_d α : ℝ} (hμ : 0 < μ) (hG : 0 < G_d)
    (hαG : α ≤ 1 / G_d) {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat).PosSemidef) (k : ℕ) :
    (μ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) -
      diagOcpGamma (α • (1 : Matrix (Fin d) (Fin d) ℝ)) D_hat k).PosSemidef := by
  have hD_pd : D_hat.PosDef := posDef_of_posSemidef_sub hμ hlo
  have hD_herm := hD_pd.isHermitian
  set u := hD_herm.eigenvectorUnitary
  set Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) (star u)
  have hU_unit : IsUnit (u : Matrix (Fin d) (Fin d) ℝ) :=
    isUnit_iff_exists_inv.mpr ⟨star (u : Matrix (Fin d) (Fin d) ℝ),
      Unitary.mul_star_self_of_mem u.prop⟩
  have hΦ_apply : ∀ X : Matrix (Fin d) (Fin d) ℝ,
      Φ X = star (u : Matrix (Fin d) (Fin d) ℝ) * X * (u : Matrix (Fin d) (Fin d) ℝ) := by
    intro X; simp [Φ, Unitary.conjStarAlgAut_apply]
  have hΦ_D : Φ D_hat = Matrix.diagonal hD_herm.eigenvalues := by
    simpa [Φ, RCLike.ofReal_real_eq_id] using hD_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hlam : ∀ i : Fin d, μ ≤ hD_herm.eigenvalues i ∧ hD_herm.eigenvalues i ≤ G_d := by
    intro i
    have hlo_u := hU_unit.posSemidef_star_left_conjugate_iff.mpr hlo
    have hhi_u := hU_unit.posSemidef_star_left_conjugate_iff.mpr hhi
    rw [← hΦ_apply, map_sub, map_smul, map_one, hΦ_D] at hlo_u hhi_u
    have h1 := hlo_u.diag_nonneg (i := i); have h2 := hhi_u.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hΦ_Dinv : Φ D_hat⁻¹ = Matrix.diagonal fun i ↦ (hD_herm.eigenvalues i)⁻¹ := by
    have hdetD : IsUnit D_hat.det := D_hat.isUnit_iff_isUnit_det.mp hD_pd.isUnit
    have hprod : Φ D_hat * Φ D_hat⁻¹ = 1 := by
      rw [← map_mul, Matrix.mul_nonsing_inv D_hat hdetD, map_one]
    rw [hΦ_D] at hprod
    have hinv_diag : (Matrix.diagonal hD_herm.eigenvalues)⁻¹ =
        Matrix.diagonal fun i ↦ (hD_herm.eigenvalues i)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (lt_of_lt_of_le hμ (hlam i).1).ne']
      · simp [hij]
    rw [← Matrix.inv_eq_right_inv hprod, hinv_diag]
  rw [← hU_unit.posSemidef_star_left_conjugate_iff, ← hΦ_apply]
  have h1sub_diag : (1 : Matrix (Fin d) (Fin d) ℝ) - α • Matrix.diagonal hD_herm.eigenvalues =
      Matrix.diagonal fun i ↦ 1 - α * hD_herm.eigenvalues i := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hΦ_tot : Φ (μ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) -
        diagOcpGamma (α • (1 : Matrix (Fin d) (Fin d) ℝ)) D_hat k) =
      Matrix.diagonal fun i ↦
        μ⁻¹ - (1 - (1 - α * hD_herm.eigenvalues i) ^ (k + 1)) * (hD_herm.eigenvalues i)⁻¹ := by
    rw [diagOcpGamma_apply, Matrix.smul_mul, Matrix.one_mul, map_sub, map_smul, map_one, map_mul,
      map_sub, map_one, map_pow, map_sub, map_one, map_smul, hΦ_D, hΦ_Dinv, h1sub_diag,
      Matrix.diagonal_pow]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hΦ_tot, Matrix.posSemidef_diagonal_iff]
  intro i
  obtain ⟨hlo_i, hhi_i⟩ := hlam i
  have hlam_pos : 0 < hD_herm.eigenvalues i := lt_of_lt_of_le hμ hlo_i
  have h_one_sub : 0 ≤ 1 - α * hD_herm.eigenvalues i := by
    have : α * hD_herm.eigenvalues i ≤ 1 := by
      calc
        α * hD_herm.eigenvalues i ≤ (1 / G_d) * G_d :=
          mul_le_mul hαG hhi_i hlam_pos.le (by positivity)
        _ = 1 := one_div_mul_cancel hG.ne'
    linarith
  have h1_sub_le : 1 - (1 - α * hD_herm.eigenvalues i) ^ (k + 1) ≤ 1 := by
    linarith [pow_nonneg h_one_sub (k + 1)]
  have hterm_le :
      (1 - (1 - α * hD_herm.eigenvalues i) ^ (k + 1)) * (hD_herm.eigenvalues i)⁻¹ ≤
        (hD_herm.eigenvalues i)⁻¹ := by
    simpa using mul_le_mul_of_nonneg_right h1_sub_le (inv_nonneg.mpr hlam_pos.le)
  linarith [inv_anti₀ hμ hlo_i]

/-- Tighter operator norm bound `\|\Gamma_k\| \le \mu^{-1}` for scalar learning rate
`0 < α ≤ 1 / G_d` under `\mu I \preceq \hat{D} \preceq G_d I`. -/
theorem norm_diagOcpGamma_smul_le {μ G_d α : ℝ} (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d) {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat).PosSemidef) (k : ℕ) :
    ‖diagOcpGamma (α • (1 : Matrix (Fin d) (Fin d) ℝ)) D_hat k‖ ≤ μ⁻¹ := by
  have hpsd_lo := posSemidef_diagOcpGamma_smul hμ hG hα₀ hαG hlo hhi k
  have hpsd_lo0 : (diagOcpGamma (α • 1) D_hat k - (0 : ℝ) • 1).PosSemidef := by simpa using hpsd_lo
  have hpsd_hi := posSemidef_sub_diagOcpGamma_smul hμ hG hαG hlo hhi k
  refine symmetric_opNorm_le_of_quadForm_bound hpsd_lo.isHermitian (inv_nonneg.mpr hμ.le) fun x ↦
    abs_le.mpr ⟨by nlinarith [quadForm_lower_of_posSemidef_sub hpsd_lo0 x, sq_nonneg ‖x‖,
      inv_nonneg.mpr hμ.le], quadForm_upper_of_posSemidef_sub hpsd_hi x⟩

/-- Necessary scalar step-size range: when `d \ge 1` (`[NeZero d]`) and
`\mu I \preceq \hat{D}`, if `‖I - (\alpha I) \hat{D}‖ < 1`, then `0 < \alpha` and
`\alpha < 2 / \mu`. -/
theorem scalar_step_range_of_norm_lt_one [NeZero d] {μ α : ℝ} (hμ : 0 < μ)
    {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hnorm : ‖1 - (α • (1 : Matrix (Fin d) (Fin d) ℝ)) * D_hat‖ < 1) :
    0 < α ∧ α < 2 / μ := by
  rw [Matrix.smul_mul, Matrix.one_mul] at hnorm
  have h0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  set e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single h0 (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hquad : |⟪e₀, Matrix.toEuclideanLin (1 - α • D_hat) e₀⟫| < 1 := by
    have hle := abs_real_inner_le_norm e₀ (Matrix.toEuclideanLin (1 - α • D_hat) e₀)
    have hop : ‖Matrix.toEuclideanLin (1 - α • D_hat) e₀‖ ≤ ‖1 - α • D_hat‖ * ‖e₀‖ :=
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) (1 - α • D_hat))
        e₀
    calc
      |⟪e₀, Matrix.toEuclideanLin (1 - α • D_hat) e₀⟫|
        ≤ ‖e₀‖ * (‖1 - α • D_hat‖ * ‖e₀‖) :=
          hle.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
      _ = ‖1 - α • D_hat‖ := by simp [he₀_norm]
      _ < 1 := hnorm
  have hD_diag : μ ≤ D_hat h0 h0 := by
    have h1 := hlo.diag_nonneg (i := h0)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      sub_nonneg] at h1
    exact h1
  have hval : ⟪e₀, Matrix.toEuclideanLin (1 - α • D_hat) e₀⟫ = 1 - α * D_hat h0 h0 := by
    rw [toEuclideanLin_inner_eq]
    have h1 : WithLp.ofLp e₀ ⬝ᵥ (1 - α • D_hat) *ᵥ WithLp.ofLp e₀ = (1 - α • D_hat) h0 h0 := by
      simp [e₀]
    rw [h1]; simp
  rw [hval, abs_lt] at hquad
  have hα_pos : 0 < α :=
    (mul_pos_iff_of_pos_right (lt_of_lt_of_le hμ hD_diag)).mp (by linarith)
  exact ⟨hα_pos, (lt_div_iff₀ hμ).mpr (by linarith [mul_le_mul_of_nonneg_left hD_diag hα_pos.le])⟩

/-! ### Lemma 4: Preconditioner coercivity and non-commuting counterexample -/

/-- Coercivity of the effective preconditioner `\Gamma_k = (I - (I - M \hat{D})^{k+1}) \hat{D}^{-1}`
when `M` commutes with `\hat{D}`: under `\mu I \preceq \hat{D} \preceq G_d I` (`0 < \mu`,
`0 < G_d`), `0 \le \rho < 1`, and `‖(I - M \hat{D})^{k+1}‖ \le \rho^{k+1}`, every vector `v`
satisfies `((1 - \rho^{k+1}) / G_d) ‖v‖^2 \le \langle v, \Gamma_k v \rangle` and
`((1 - \rho) / G_d) ‖v‖^2 \le \langle v, \Gamma_k v \rangle`. -/
theorem inner_diagOcpGamma_ge {μ G_d ρ : ℝ} (hμ : 0 < μ) (hG : 0 < G_d)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) {M D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat).PosSemidef)
    (hcomm : Commute M D_hat) {k : ℕ}
    (hpow : ‖(1 - M * D_hat) ^ (k + 1)‖ ≤ ρ ^ (k + 1)) (v : EuclideanSpace ℝ (Fin d)) :
    0 < (1 - ρ) / G_d ∧
      ((1 - ρ ^ (k + 1)) / G_d) * ‖v‖ ^ 2 ≤
        ⟪v, Matrix.toEuclideanLin (diagOcpGamma M D_hat k) v⟫ ∧
      ((1 - ρ) / G_d) * ‖v‖ ^ 2 ≤
        ⟪v, Matrix.toEuclideanLin (diagOcpGamma M D_hat k) v⟫ := by
  have hD_pd : D_hat.PosDef := posDef_of_posSemidef_sub hμ hlo
  have hD_herm := hD_pd.isHermitian
  set u := hD_herm.eigenvectorUnitary
  set Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) (star u)
  have hU_unit : IsUnit (u : Matrix (Fin d) (Fin d) ℝ) :=
    isUnit_iff_exists_inv.mpr ⟨star (u : Matrix (Fin d) (Fin d) ℝ),
      Unitary.mul_star_self_of_mem u.prop⟩
  have hΦ_apply : ∀ X : Matrix (Fin d) (Fin d) ℝ,
      Φ X = star (u : Matrix (Fin d) (Fin d) ℝ) * X * (u : Matrix (Fin d) (Fin d) ℝ) := by
    intro X; simp [Φ, Unitary.conjStarAlgAut_apply]
  have hΦ_D : Φ D_hat = Matrix.diagonal hD_herm.eigenvalues := by
    simpa [Φ, RCLike.ofReal_real_eq_id] using hD_herm.conjStarAlgAut_star_eigenvectorUnitary
  set lam := hD_herm.eigenvalues
  have hlam : ∀ i : Fin d, μ ≤ lam i ∧ lam i ≤ G_d := by
    intro i
    have hlo_u := hU_unit.posSemidef_star_left_conjugate_iff.mpr hlo
    have hhi_u := hU_unit.posSemidef_star_left_conjugate_iff.mpr hhi
    rw [← hΦ_apply, map_sub, map_smul, map_one, hΦ_D] at hlo_u hhi_u
    have h1 := hlo_u.diag_nonneg (i := i); have h2 := hhi_u.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hΦ_Dinv : Φ D_hat⁻¹ = Matrix.diagonal fun i ↦ (lam i)⁻¹ := by
    have hdetD : IsUnit D_hat.det := D_hat.isUnit_iff_isUnit_det.mp hD_pd.isUnit
    have hprod : Φ D_hat * Φ D_hat⁻¹ = 1 := by
      rw [← map_mul, Matrix.mul_nonsing_inv D_hat hdetD, map_one]
    rw [hΦ_D] at hprod
    have hinv_diag : (Matrix.diagonal lam)⁻¹ = Matrix.diagonal fun i ↦ (lam i)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (lt_of_lt_of_le hμ (hlam i).1).ne']
      · simp [hij]
    rw [← Matrix.inv_eq_right_inv hprod, hinv_diag]
  set s_inv : Fin d → ℝ := fun i ↦ (Real.sqrt (lam i))⁻¹
  set S_inv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal s_inv
  set D_inv_sqrt : Matrix (Fin d) (Fin d) ℝ := Φ.symm S_inv
  have hS_herm : S_inv.IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [S_inv]
    · simp [S_inv, hij, Ne.symm hij]
  have hD_inv_sqrt_herm : D_inv_sqrt.IsHermitian := by
    change star (Φ.symm S_inv) = Φ.symm S_inv
    rw [← map_star]
    exact congrArg Φ.symm hS_herm.eq
  have hD_inv_sqrt_sq : D_inv_sqrt * D_inv_sqrt = D_hat⁻¹ := by
    apply EquivLike.injective Φ
    rw [map_mul, Φ.apply_symm_apply, hΦ_Dinv, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, s_inv, ← mul_inv]
      rw [Real.mul_self_sqrt (lt_of_lt_of_le hμ (hlam i).1).le]
    · simp [hij]
  have hcomm_M_S : Commute (Φ M) S_inv := by
    have hΦ_comm : Φ M * Matrix.diagonal lam = Matrix.diagonal lam * Φ M := by
      rw [← hΦ_D, ← map_mul, ← map_mul, hcomm.eq]
    change Φ M * S_inv = S_inv * Φ M
    ext i j
    have hij_lam := congrFun (congrFun hΦ_comm i) j
    simp only [S_inv, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij_lam ⊢
    by_cases h0 : Φ M i j = 0
    · simp [h0]
    · have hlam_eq : lam j = lam i :=
        mul_left_cancel₀ h0 (hij_lam.trans (mul_comm (lam i) (Φ M i j)))
      rw [show s_inv j = s_inv i by simp [s_inv, hlam_eq], mul_comm]
  have hcomm_M : Commute M D_inv_sqrt := by
    change M * Φ.symm S_inv = Φ.symm S_inv * M
    apply EquivLike.injective Φ
    rw [map_mul, map_mul, Φ.apply_symm_apply, hcomm_M_S.eq]
  have hcomm_D : Commute D_hat D_inv_sqrt := by
    change D_hat * Φ.symm S_inv = Φ.symm S_inv * D_hat
    apply EquivLike.injective Φ
    rw [map_mul, map_mul, Φ.apply_symm_apply, hΦ_D, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
  set A : Matrix (Fin d) (Fin d) ℝ := (1 - M * D_hat) ^ (k + 1)
  have hcomm_A : Commute A D_inv_sqrt :=
    ((Commute.one_left D_inv_sqrt).sub_left (hcomm_M.mul_left hcomm_D)).pow_left (k + 1)
  have hGamma_eq : diagOcpGamma M D_hat k = D_inv_sqrt * (1 - A) * D_inv_sqrt := by
    calc
      diagOcpGamma M D_hat k = (1 - A) * (D_inv_sqrt * D_inv_sqrt) := by
        rw [diagOcpGamma_apply, hD_inv_sqrt_sq]
      _ = (D_inv_sqrt - A * D_inv_sqrt) * D_inv_sqrt := by
        rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]
      _ = D_inv_sqrt * (1 - A) * D_inv_sqrt := by
        rw [Matrix.mul_sub, Matrix.mul_one, hcomm_A.eq]
  set w : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin D_inv_sqrt v
  have hquad_Gamma : ⟪v, Matrix.toEuclideanLin (diagOcpGamma M D_hat k) v⟫ =
      ‖w‖ ^ 2 - ⟪w, Matrix.toEuclideanLin A w⟫ := by
    rw [hGamma_eq, inner_conj_symmetric hD_inv_sqrt_herm, map_sub, LinearMap.sub_apply,
      inner_sub_right]
    have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) w = w := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [h1, real_inner_self_eq_norm_sq]
  have hAw_le : ⟪w, Matrix.toEuclideanLin A w⟫ ≤ ρ ^ (k + 1) * ‖w‖ ^ 2 := by
    have hcs := real_inner_le_norm w (Matrix.toEuclideanLin A w)
    have hop : ‖Matrix.toEuclideanLin A w‖ ≤ ‖A‖ * ‖w‖ :=
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A) w
    calc
      ⟪w, Matrix.toEuclideanLin A w⟫ ≤ ‖w‖ * (‖A‖ * ‖w‖) :=
        hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg w))
      _ = ‖A‖ * ‖w‖ ^ 2 := by ring
      _ ≤ ρ ^ (k + 1) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖w‖)
  have hDinv_psd : (D_hat⁻¹ - G_d⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    rw [← hU_unit.posSemidef_star_left_conjugate_iff, ← hΦ_apply, map_sub, map_smul, map_one,
      hΦ_Dinv]
    have hdiag : Matrix.diagonal (fun i ↦ (lam i)⁻¹) - G_d⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) =
        Matrix.diagonal fun i ↦ (lam i)⁻¹ - G_d⁻¹ := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    exact sub_nonneg.mpr (inv_anti₀ (lt_of_lt_of_le hμ (hlam i).1) (hlam i).2)
  have hw_sq_ge : G_d⁻¹ * ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 : ‖w‖ ^ 2 = ⟪v, Matrix.toEuclideanLin D_hat⁻¹ v⟫ := by
      have hid := inner_conj_symmetric hD_inv_sqrt_herm (B := 1) v
      have hlin1 : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) w = w := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [Matrix.mul_one, hD_inv_sqrt_sq, hlin1, real_inner_self_eq_norm_sq] at hid
      exact hid.symm
    rw [h1]
    exact quadForm_lower_of_posSemidef_sub hDinv_psd v
  have hρ_pow_le : ρ ^ (k + 1) ≤ ρ := by
    simpa using pow_le_pow_of_le_one hρ₀ hρ₁.le (Nat.succ_pos k)
  have h1m_pos : 0 < (1 - ρ) / G_d := div_pos (sub_pos.mpr hρ₁) hG
  have h1mk_nn : 0 ≤ 1 - ρ ^ (k + 1) := by linarith
  have hbound1 : ((1 - ρ ^ (k + 1)) / G_d) * ‖v‖ ^ 2 ≤
      ⟪v, Matrix.toEuclideanLin (diagOcpGamma M D_hat k) v⟫ := by
    calc
      ((1 - ρ ^ (k + 1)) / G_d) * ‖v‖ ^ 2
        = (1 - ρ ^ (k + 1)) * (G_d⁻¹ * ‖v‖ ^ 2) := by rw [div_eq_mul_inv, mul_assoc]
      _ ≤ (1 - ρ ^ (k + 1)) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hw_sq_ge h1mk_nn
      _ ≤ ⟪v, Matrix.toEuclideanLin (diagOcpGamma M D_hat k) v⟫ := by
        rw [hquad_Gamma]; linarith
  have hbound2 : ((1 - ρ) / G_d) * ‖v‖ ^ 2 ≤ ((1 - ρ ^ (k + 1)) / G_d) * ‖v‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖v‖)
    exact div_le_div_of_nonneg_right (by linarith) hG.le
  exact ⟨h1m_pos, hbound1, hbound2.trans hbound1⟩

/-- Scalar step-size specialization of `inner_diagOcpGamma_ge`: for `M = \alpha I` with `d \ge 1`,
`0 < \alpha \le 1 / G_d`, and `\mu I \preceq \hat{D} \preceq G_d I`,
`((\alpha \mu) / G_d) ‖v‖^2 \le ((1 - (1 - \alpha \mu)^{k+1}) / G_d) ‖v‖^2 \le
\langle v, \Gamma_k v \rangle`. -/
theorem inner_diagOcpGamma_smul_ge [NeZero d] {μ G_d α : ℝ} (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d) {D_hat : Matrix (Fin d) (Fin d) ℝ}
    (hlo : (D_hat - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat).PosSemidef)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    0 < (α * μ) / G_d ∧
      ((1 - (1 - α * μ) ^ (k + 1)) / G_d) * ‖v‖ ^ 2 ≤
        ⟪v, Matrix.toEuclideanLin (diagOcpGamma (α • 1) D_hat k) v⟫ ∧
      ((α * μ) / G_d) * ‖v‖ ^ 2 ≤
        ⟪v, Matrix.toEuclideanLin (diagOcpGamma (α • 1) D_hat k) v⟫ := by
  obtain ⟨hnorm, hlt⟩ := norm_one_sub_smul_secondMomentHat_le hμ hG hα₀ hαG hlo hhi
  have hρ₀ : 0 ≤ 1 - α * μ := (norm_nonneg _).trans hnorm
  have hpow : ‖(1 - (α • (1 : Matrix (Fin d) (Fin d) ℝ)) * D_hat) ^ (k + 1)‖ ≤
      (1 - α * μ) ^ (k + 1) :=
    (norm_pow_le' _ (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
  have hcomm : Commute (α • (1 : Matrix (Fin d) (Fin d) ℝ)) D_hat := by
    simp [Commute, SemiconjBy]
  obtain ⟨hpos, hb1, hb2⟩ :=
    inner_diagOcpGamma_ge hμ hG hρ₀ hlt hlo hhi hcomm hpow v
  rw [sub_sub_cancel] at hpos hb2
  exact ⟨hpos, hb1, hb2⟩

/-- Explicit `Fin 2` counterexample showing that without commutativity of `M` and `\hat{D}_k`,
`\mu I \preceq \hat{D}_k \preceq G_d I` and `‖I - M \hat{D}_k‖ < 1` do not imply positive
coercivity of `\Gamma_k`: for `\hat{D}_1 = \mathrm{diag}(100, 1)`,
`I - M \hat{D}_1 = \begin{pmatrix} 0 & 1/2 \\ 0 & 1/2 \end{pmatrix}`, and `v = (10, 1)`,
`\langle v, \Gamma_1 v \rangle = -3/4 < 0`. -/
theorem exists_counterexample_lemma4_noncommuting_fin2 :
    let μ : ℝ := 1
    let G_d : ℝ := 100
    let D_hat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![100, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![0, 1 / 2]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 - A) * Matrix.diagonal ![1 / 100, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 1]
    0 < μ ∧ 0 < G_d ∧
      (D_hat - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      (G_d • (1 : Matrix (Fin 2) (Fin 2) ℝ) - D_hat).PosSemidef ∧
      ‖1 - M * D_hat‖ < 1 ∧
      ¬ Commute M D_hat ∧
      ⟪v, Matrix.toEuclideanLin (diagOcpGamma M D_hat 1) v⟫ = -3 / 4 ∧
      ⟪v, Matrix.toEuclideanLin (diagOcpGamma M D_hat 1) v⟫ < 0 ∧
      ∀ C₁ : ℝ, 0 < C₁ →
        ¬ C₁ * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (diagOcpGamma M D_hat 1) v⟫ := by
  dsimp only
  set D_hat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![100, 1]
  set D_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 100, 1]
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![0, 1 / 2]]
  set M : Matrix (Fin 2) (Fin 2) ℝ := (1 - A) * D_inv
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 1]
  have hD_mul : D_inv * D_hat = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD_inv_eq : D_hat⁻¹ = D_inv := Matrix.inv_eq_left_inv hD_mul
  have hMD : 1 - M * D_hat = A := by
    rw [show M * D_hat = (1 - A) * (D_inv * D_hat) from Matrix.mul_assoc _ _ _, hD_mul,
      Matrix.mul_one, sub_sub_cancel]
  have hlo : (D_hat - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    have hdiag : D_hat - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![99, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D_hat]; norm_num
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hhi : ((100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - D_hat).PosSemidef := by
    have hdiag : (100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - D_hat =
        Matrix.diagonal ![0, 99] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D_hat]; norm_num
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hAnorm : ‖A‖ < 1 := by
    have hle : ‖A‖ ≤ 3 / 4 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      have hsq : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x‖ ^ 2 ≤
          ((3 / 4 : ℝ) * ‖x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have hx0 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x) 0 =
            (1 / 2 : ℝ) * x 1 := by
          change (A *ᵥ x.ofLp) 0 = _
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hx1 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x) 1 =
            (1 / 2 : ℝ) * x 1 := by
          change (A *ᵥ x.ofLp) 1 = _
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hx0, hx1]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
    linarith
  have hnot_comm : ¬ Commute M D_hat := fun hc ↦ by
    have h01 := congrFun (congrFun hc.eq 0) 1
    simp [M, A, D_hat, D_inv, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hval : ⟪v, Matrix.toEuclideanLin (diagOcpGamma M D_hat 1) v⟫ = -3 / 4 := by
    rw [diagOcpGamma_apply, hMD, hD_inv_eq, toEuclideanLin_inner_eq, pow_two]
    simp [v, A, D_inv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hv_pos : 0 < ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [v, Fin.sum_univ_two]
    norm_num
  refine ⟨by norm_num, by norm_num, hlo, hhi, by rwa [hMD], hnot_comm, hval, by linarith,
    fun C₁ hC₁ hle ↦ ?_⟩
  have hpos : 0 < C₁ * ‖v‖ ^ 2 := mul_pos hC₁ hv_pos
  linarith

/-! ### Appendix A: Per-step residual and smoothing bounds -/

/-- Per-step bound on `diagOcpRes1` under bounded true and stochastic gradients. -/
theorem abs_diagOcpRes1_le {M D_hat_prev D_hat_curr : Matrix (Fin d) (Fin d) ℝ}
    {β₁ ρ μ H_grad H_g : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hμ : 0 < μ) (hHgrad : 0 ≤ H_grad) (hHg : 0 ≤ H_g)
    (grad_z : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 2 ≤ k)
    (hgrad_le : ‖grad_z‖ ≤ H_grad)
    (hAp : ‖1 - M * D_hat_prev‖ ≤ ρ) (hDp : ‖D_hat_prev⁻¹‖ ≤ μ⁻¹)
    (hAc : ‖1 - M * D_hat_curr‖ ≤ ρ) (hDc : ‖D_hat_curr⁻¹‖ ≤ μ⁻¹)
    (hg : ∀ j, 1 ≤ j → j ≤ k - 1 → ‖g j‖ ≤ H_g) :
    |diagOcpRes1 M β₁ grad_z D_hat_prev D_hat_curr (diagOcpFirstMomentHat β₁ g (k - 1)) k| ≤
      (β₁ / (1 - β₁)) * H_grad * (2 * (1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁)) := by
  rw [diagOcpRes1_apply, abs_mul, abs_of_nonneg (div_nonneg hβ₁₀ (sub_nonneg.mpr hβ₁₁.le))]
  have hk1 : 1 ≤ k - 1 := by omega
  have h1m_k : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ (by omega)
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have hratio_nn : 0 ≤ (1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k) :=
    div_nonneg (one_sub_pow_pos hβ₁₀ hβ₁₁ hk1).le h1m_k.le
  have hratio_le : (1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k) ≤ 1 := by
    rw [div_le_one h1m_k]
    have hpow : β₁ ^ k ≤ β₁ ^ (k - 1) := by
      rw [show k = (k - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hβ₁₀ _) hβ₁₁.le
    linarith
  have hGp : ‖diagOcpGamma M D_hat_prev (k - 1)‖ ≤ (1 + ρ ^ k) * μ⁻¹ := by
    have h := norm_diagOcpGamma_le hAp hDp (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  have hGc : ‖diagOcpGamma M D_hat_curr k‖ ≤ (1 + ρ ^ k) * μ⁻¹ := by
    have hpow_le : ρ ^ (k + 1) ≤ ρ ^ k := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ₀ _) hρ₁.le
    exact (norm_diagOcpGamma_le hAc hDc k).trans
      (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hμ.le))
  have hGdiff : ‖diagOcpGamma M D_hat_prev (k - 1) -
      ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma M D_hat_curr k‖ ≤
      2 * (1 + ρ ^ k) * μ⁻¹ := by
    have hsm : ‖((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma M D_hat_curr k‖ =
        ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) * ‖diagOcpGamma M D_hat_curr k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hratio_nn]
    calc
      ‖diagOcpGamma M D_hat_prev (k - 1) -
          ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma M D_hat_curr k‖
        ≤ ‖diagOcpGamma M D_hat_prev (k - 1)‖ +
            ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) * ‖diagOcpGamma M D_hat_curr k‖ := by
          rw [← hsm]; exact norm_sub_le _ _
      _ ≤ (1 + ρ ^ k) * μ⁻¹ + 1 * ((1 + ρ ^ k) * μ⁻¹) :=
          add_le_add hGp (mul_le_mul hratio_le hGc (norm_nonneg _) zero_le_one)
      _ = 2 * (1 + ρ ^ k) * μ⁻¹ := by ring
  have hm_le : ‖diagOcpFirstMomentHat β₁ g (k - 1)‖ ≤ H_g / (1 - β₁) :=
    norm_diagOcpFirstMomentHat_le_div hβ₁₀ hβ₁₁ hHg g hk1 hg
  have hinner := (abs_real_inner_le_norm grad_z _).trans (mul_le_mul hgrad_le
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hGdiff hm_le (norm_nonneg _) (by positivity)))
    (norm_nonneg _) hHgrad)
  exact (mul_le_mul_of_nonneg_left hinner
    (div_nonneg hβ₁₀ h1m_pos.le)).trans_eq (by ring)

/-- Expectation bound on `|diagOcpRes2|` under bounded gradient norm, bounded preconditioner,
and bounded noise variance `𝔼[‖ζ_k‖^2] ≤ σ_g^2`. -/
theorem integral_abs_diagOcpRes2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Matrix (Fin d) (Fin d) ℝ} {β₁ ρ μ H_grad σ_g : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hμ : 0 < μ) (hHgrad : 0 ≤ H_grad) (hσ : 0 ≤ σ_g)
    {grad_z ζ_k : Ω → EuclideanSpace ℝ (Fin d)} {D_hat_curr : Ω → Matrix (Fin d) (Fin d) ℝ}
    {k : ℕ} (hk : 1 ≤ k)
    (hgrad_le : ∀ ω, ‖grad_z ω‖ ≤ H_grad)
    (hA : ∀ ω, ‖1 - M * D_hat_curr ω‖ ≤ ρ) (hD : ∀ ω, ‖(D_hat_curr ω)⁻¹‖ ≤ μ⁻¹)
    (hζ_meas : Measurable ζ_k)
    (hres_meas : Measurable (fun ω ↦ diagOcpRes2 M β₁ (grad_z ω) (D_hat_curr ω) (ζ_k ω) k))
    (hζ_var : ∫ ω, ‖ζ_k ω‖ ^ 2 ∂P ≤ σ_g ^ 2)
    (hζ_sq_int : Integrable (fun ω ↦ ‖ζ_k ω‖ ^ 2) P) :
    Integrable (fun ω ↦ |diagOcpRes2 M β₁ (grad_z ω) (D_hat_curr ω) (ζ_k ω) k|) P ∧
      ∫ ω, |diagOcpRes2 M β₁ (grad_z ω) (D_hat_curr ω) (ζ_k ω) k| ∂P ≤
        (1 - β₁)⁻¹ * (2 * σ_g * H_grad / μ) := by
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1mk_pos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk
  have hGamma_bd : ∀ ω, ‖diagOcpGamma M (D_hat_curr ω) k‖ ≤ 2 * μ⁻¹ := fun ω ↦ by
    have hρ_le : ρ ^ (k + 1) ≤ 1 := pow_le_one₀ hρ₀ hρ₁.le
    exact (norm_diagOcpGamma_le (hA ω) (hD ω) k).trans
      (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hμ.le))
  have hpt : ∀ ω, |diagOcpRes2 M β₁ (grad_z ω) (D_hat_curr ω) (ζ_k ω) k| ≤
      (1 - β₁)⁻¹ * (H_grad * (2 * μ⁻¹) * ‖ζ_k ω‖) := fun ω ↦ by
    rw [diagOcpRes2_apply, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr h1mk_pos.le)]
    have hop : ‖Matrix.toEuclideanLin (diagOcpGamma M (D_hat_curr ω) k) (ζ_k ω)‖ ≤
        (2 * μ⁻¹) * ‖ζ_k ω‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hGamma_bd ω) (norm_nonneg _))
    have hinner : |⟪grad_z ω, Matrix.toEuclideanLin (diagOcpGamma M (D_hat_curr ω) k) (ζ_k ω)⟫| ≤
        H_grad * (2 * μ⁻¹ * ‖ζ_k ω‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hgrad_le ω) hop (norm_nonneg _) hHgrad)
    exact (mul_le_mul (inv_anti₀ h1m_pos (one_sub_pow_ge_one_sub hβ₁₀ hβ₁₁ hk)) hinner
      (abs_nonneg _) (inv_nonneg.mpr h1m_pos.le)).trans_eq (by ring)
  have hζ_norm_int : Integrable (fun ω ↦ ‖ζ_k ω‖) P := by
    refine ((integrable_const (1 : ℝ)).add hζ_sq_int).mono'
      hζ_meas.norm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hsq : 0 ≤ (‖ζ_k ω‖ - 1) ^ 2 := sq_nonneg _
    have hsum : ((fun _ : Ω ↦ (1 : ℝ)) + fun ω ↦ ‖ζ_k ω‖ ^ 2) ω = 1 + ‖ζ_k ω‖ ^ 2 := rfl
    rw [hsum]
    nlinarith [hsq]
  have hdom_int : Integrable (fun ω ↦ (1 - β₁)⁻¹ * (H_grad * (2 * μ⁻¹) * ‖ζ_k ω‖)) P :=
    (hζ_norm_int.const_mul _).const_mul _
  have habs_int : Integrable (fun ω ↦ |diagOcpRes2 M β₁ (grad_z ω) (D_hat_curr ω) (ζ_k ω) k|) P :=
    hdom_int.mono' (continuous_abs.measurable.comp hres_meas).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt ω)
  have hE_norm_le : ∫ ω, ‖ζ_k ω‖ ∂P ≤ σ_g := by
    have hsq_le : (∫ ω, ‖ζ_k ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖ζ_k ω‖ ^ 2 ∂P := by
      have hvar_nn : 0 ≤ ∫ ω, (‖ζ_k ω‖ - ∫ ω', ‖ζ_k ω'‖ ∂P) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      set E := ∫ ω, ‖ζ_k ω‖ ∂P
      have h_id : (fun ω ↦ (‖ζ_k ω‖ - E) ^ 2) =
          fun ω ↦ (‖ζ_k ω‖ ^ 2 - 2 * E * ‖ζ_k ω‖) + E ^ 2 := funext fun ω ↦ by ring
      have hadd := integral_add (hζ_sq_int.sub (hζ_norm_int.const_mul (2 * E)))
        (integrable_const (E ^ 2))
      have hsub := integral_sub hζ_sq_int (hζ_norm_int.const_mul (2 * E))
      have hcm := integral_const_mul (μ := P) (2 * E) (fun ω ↦ ‖ζ_k ω‖)
      have hc : ∫ _ω : Ω, E ^ 2 ∂P = E ^ 2 := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [h_id] at hvar_nn
      change 0 ≤ ∫ ω, ((‖ζ_k ω‖ ^ 2 - 2 * E * ‖ζ_k ω‖) + E ^ 2) ∂P at hvar_nn
      change ∫ ω, ((‖ζ_k ω‖ ^ 2 - 2 * E * ‖ζ_k ω‖) + E ^ 2) ∂P =
        ∫ ω, (‖ζ_k ω‖ ^ 2 - 2 * E * ‖ζ_k ω‖) ∂P + ∫ _ω : Ω, E ^ 2 ∂P at hadd
      change ∫ ω, (‖ζ_k ω‖ ^ 2 - 2 * E * ‖ζ_k ω‖) ∂P =
        ∫ ω, ‖ζ_k ω‖ ^ 2 ∂P - ∫ ω, 2 * E * ‖ζ_k ω‖ ∂P at hsub
      change ∫ ω, 2 * E * ‖ζ_k ω‖ ∂P = 2 * E * E at hcm
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hσ (hsq_le.trans hζ_var)
  have hmono := integral_mono habs_int hdom_int hpt
  rw [integral_const_mul, integral_const_mul] at hmono
  exact ⟨habs_int, hmono.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hE_norm_le (by positivity))
    (inv_nonneg.mpr h1m_pos.le)).trans_eq (by ring))⟩

/-- Per-step bound on `|diagOcpRes3|` under `L`-Lipschitz gradient, bounded gradients, and bounded
preconditioner. -/
theorem abs_diagOcpRes3_le {M D_hat_prev D_hat_curr : Matrix (Fin d) (Fin d) ℝ}
    {L β₁ ρ μ H_grad H_g : ℝ} (hL : 0 ≤ L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hρ₀ : 0 ≤ ρ) (hμ : 0 < μ) (hHgrad : 0 ≤ H_grad) (hHg : 0 ≤ H_g)
    (grad_z grad_x : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (z_k x_k : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 2 ≤ k)
    (hz_eq : z_k - x_k = -(β₁ / (1 - β₁)) •
      Matrix.toEuclideanLin (diagOcpGamma M D_hat_prev (k - 1))
        (diagOcpFirstMomentHat β₁ g (k - 1)))
    (hglip : ‖grad_z - grad_x‖ ≤ L * ‖z_k - x_k‖) (hgradx : ‖grad_x‖ ≤ H_grad)
    (hAp : ‖1 - M * D_hat_prev‖ ≤ ρ) (hDp : ‖D_hat_prev⁻¹‖ ≤ μ⁻¹)
    (hAc : ‖1 - M * D_hat_curr‖ ≤ ρ) (hDc : ‖D_hat_curr⁻¹‖ ≤ μ⁻¹)
    (hg : ∀ j, 1 ≤ j → j ≤ k - 1 → ‖g j‖ ≤ H_g) :
    |diagOcpRes3 M β₁ grad_z grad_x D_hat_curr k| ≤
      (1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * (1 + ρ ^ k) * (1 + ρ ^ (k + 1)) * μ⁻¹ ^ 2 *
        H_g * H_grad := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1mk_pos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ (by omega)
  have hGp : ‖diagOcpGamma M D_hat_prev (k - 1)‖ ≤ (1 + ρ ^ k) * μ⁻¹ := by
    have h := norm_diagOcpGamma_le hAp hDp (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  have hGc : ‖diagOcpGamma M D_hat_curr k‖ ≤ (1 + ρ ^ (k + 1)) * μ⁻¹ :=
    norm_diagOcpGamma_le hAc hDc k
  have hm_le : ‖diagOcpFirstMomentHat β₁ g (k - 1)‖ ≤ H_g / (1 - β₁) :=
    norm_diagOcpFirstMomentHat_le_div hβ₁₀ hβ₁₁ hHg g hk1 hg
  have hz_diff_le : ‖z_k - x_k‖ ≤
      (β₁ / (1 - β₁)) * ((1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁)) := by
    rw [hz_eq, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hβ₁₀ h1m_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hGp hm_le (norm_nonneg _) (by positivity)))
      (div_nonneg hβ₁₀ h1m_pos.le)).trans_eq (by ring)
  rw [diagOcpRes3_apply, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr h1mk_pos.le)]
  have hright : ‖Matrix.toEuclideanLin (diagOcpGamma M D_hat_curr k) grad_x‖ ≤
      (1 + ρ ^ (k + 1)) * μ⁻¹ * H_grad :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hGc hgradx (norm_nonneg _) (by positivity))
  have hleft : ‖grad_z - grad_x‖ ≤
      L * ((β₁ / (1 - β₁)) * ((1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁))) :=
    hglip.trans (mul_le_mul_of_nonneg_left hz_diff_le hL)
  have hinner : |⟪grad_z - grad_x, Matrix.toEuclideanLin (diagOcpGamma M D_hat_curr k) grad_x⟫| ≤
      L * ((β₁ / (1 - β₁)) * ((1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁))) *
        ((1 + ρ ^ (k + 1)) * μ⁻¹ * H_grad) :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hright (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hleft (mul_nonneg (by positivity) hHgrad)))
  have hprod := mul_le_mul (inv_anti₀ h1m_pos (one_sub_pow_ge_one_sub hβ₁₀ hβ₁₁ (by omega : 1 ≤ k)))
    hinner (abs_nonneg _) (inv_nonneg.mpr h1m_pos.le)
  have hbd : (1 - β₁)⁻¹ * (L * (β₁ / (1 - β₁) * ((1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁))) *
      ((1 + ρ ^ (k + 1)) * μ⁻¹ * H_grad)) =
      (1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * (1 + ρ ^ k) * (1 + ρ ^ (k + 1)) * μ⁻¹ ^ 2 *
        H_g * H_grad := by
    field_simp [h1m_pos.ne']
  exact hprod.trans_eq hbd

/-- Per-step bound on `‖z_{k+1} - z_k‖^2` under bounded stochastic gradients and contraction. -/
theorem norm_diagOcpAux_sub_sq_le {M : Matrix (Fin d) (Fin d) ℝ} {β₁ β₂ ρ μ H_g : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hρ₀ : 0 ≤ ρ) (hμ : 0 < μ) (hHg : 0 ≤ H_g)
    (x_init : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hnorm : ∀ j, 1 ≤ j → j ≤ k → ‖1 - M * diagOcpSecondMomentHat β₂ H j‖ < 1)
    (hA : ∀ j, 1 ≤ j → j ≤ k → ‖1 - M * diagOcpSecondMomentHat β₂ H j‖ ≤ ρ)
    (hD : ∀ j, 1 ≤ j → j ≤ k → ‖(diagOcpSecondMomentHat β₂ H j)⁻¹‖ ≤ μ⁻¹)
    (hg : ∀ j, 1 ≤ j → j ≤ k → ‖g j‖ ≤ H_g) :
    ‖diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) (k + 1) -
        diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) k‖ ^ 2 ≤
      2 * (((1 + ρ ^ (k + 1)) * H_g) / ((1 - β₁) * (1 - β₁ ^ k) * μ)) ^ 2 +
        2 * ((β₁ * (1 + ρ ^ k) * H_g) / ((1 - β₁) * (1 - β₁ ^ (k - 1)) * μ)) ^ 2 := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1mk_pos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ (by omega)
  have h1mk1_pos : 0 < 1 - β₁ ^ (k - 1) := one_sub_pow_pos hβ₁₀ hβ₁₁ hk1
  rw [diagOcpAux_succ_sub hβ₁₁.ne x_init g H (by omega) hnorm]
  set D_hat := diagOcpSecondMomentHat β₂ H
  set m_hat := diagOcpFirstMomentHat β₁ g
  have hGc : ‖diagOcpGamma M (D_hat k) k‖ ≤ (1 + ρ ^ (k + 1)) * μ⁻¹ :=
    norm_diagOcpGamma_le (hA k (by omega) le_rfl) (hD k (by omega) le_rfl) k
  have hGp : ‖diagOcpGamma M (D_hat (k - 1)) (k - 1)‖ ≤ (1 + ρ ^ k) * μ⁻¹ := by
    have h := norm_diagOcpGamma_le (hA (k - 1) hk1 (by omega)) (hD (k - 1) hk1 (by omega)) (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  have h1 : ‖-(1 - β₁)⁻¹ • Matrix.toEuclideanLin (diagOcpGamma M (D_hat k) k) (m_hat k)‖ ≤
      ((1 + ρ ^ (k + 1)) * H_g) / ((1 - β₁) * (1 - β₁ ^ k) * μ) := by
    rw [norm_smul, Real.norm_of_nonpos (by linarith [inv_pos.mpr h1m_pos]), neg_neg]
    have hm_c := norm_diagOcpFirstMomentHat_le_div_pow hβ₁₀ hβ₁₁ hHg g (by omega) hg
    exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hGc hm_c (norm_nonneg _) (by positivity))) (inv_nonneg.mpr h1m_pos.le)).trans_eq
      (by field_simp [h1m_pos.ne', h1mk_pos.ne', hμ.ne'])
  have h2 : ‖(β₁ / (1 - β₁)) •
      Matrix.toEuclideanLin (diagOcpGamma M (D_hat (k - 1)) (k - 1)) (m_hat (k - 1))‖ ≤
      (β₁ * (1 + ρ ^ k) * H_g) / ((1 - β₁) * (1 - β₁ ^ (k - 1)) * μ) := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ₁₀ h1m_pos.le)]
    have hm_p := norm_diagOcpFirstMomentHat_le_div_pow hβ₁₀ hβ₁₁ hHg g hk1
      fun j hj1 hjk ↦ hg j hj1 (by omega)
    exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hGp hm_p (norm_nonneg _) (by positivity)))
      (div_nonneg hβ₁₀ h1m_pos.le)).trans_eq
      (by field_simp [h1m_pos.ne', h1mk1_pos.ne', hμ.ne'])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h1 h2)) 2
  set A := ((1 + ρ ^ (k + 1)) * H_g) / ((1 - β₁) * (1 - β₁ ^ k) * μ)
  set B := (β₁ * (1 + ρ ^ k) * H_g) / ((1 - β₁) * (1 - β₁ ^ (k - 1)) * μ)
  exact hsq.trans (by nlinarith [sq_nonneg (A - B)])

end Papers.arxiv_2511_04232
