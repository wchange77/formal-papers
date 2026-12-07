module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Alemanno, "Residual subspace
   evolution strategies for nonlinear inverse problems", arXiv:2512.10325 (v1),
   https://arxiv.org/abs/2512.10325v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10325.Basic

/-!
# Ridge Parameter Selection and Uniform Coefficient Norm Bounds

This module formalizes Appendix B of Alemanno (2025),
deriving the operator-norm bound `‖(Bᵀ B + λ I)⁻¹ Bᵀ‖₂ ≤ 1 / (2 √λ)`, proving its sharpness across
matrices `B`, and establishing the uniform and small-residual bounds for the adaptive ridge
schedule `λ_t = max(β ‖r_t‖₂², ε)`:
`‖w*‖₂ ≤ min{ 1 / (2 √β), ‖r_t‖₂ / (2 √ε) }`.

## Main declarations

- `Papers.arxiv_2512_10325.ridgeFilter`: Tikhonov singular-value filter `σ / (σ ^ 2 + lam)`.
- `Papers.arxiv_2512_10325.ridgeFilter_le_inv_two_sqrt`,
  `Papers.arxiv_2512_10325.ridgeFilter_sqrt_eq`,
  `Papers.arxiv_2512_10325.ridgeFilter_eq_iff`: exact maximum `1 / (2 √lam)` of `ridgeFilter` at
  `σ = √lam`.
- `Papers.arxiv_2512_10325.l2_opNorm_ridgeOperator_le`: universal spectral operator-norm bound
  `‖(Bᵀ B + lam I)⁻¹ Bᵀ‖ ≤ 1 / (2 √lam)`.
- `Papers.arxiv_2512_10325.exists_matrix_l2_opNorm_ridgeOperator_eq`,
  `Papers.arxiv_2512_10325.exists_matrix_vec_norm_ridgeWeights_eq`: sharpness of the bound
  for any `0 < lam` and positive dimensions `0 < m`, `0 < k`.
- `Papers.arxiv_2512_10325.norm_ridgeWeights_le`,
  `Papers.arxiv_2512_10325.norm_ridgeWeights_le_of_ge_mul_norm_sq`,
  `Papers.arxiv_2512_10325.norm_ridgeWeights_ridgeSchedule_le`: uniform and residual-dependent
  upper bounds on `‖w*‖₂`.
- `Papers.arxiv_2512_10325.min_ridgeSchedule_bound_of_ge_sqrt_div`,
  `Papers.arxiv_2512_10325.min_ridgeSchedule_bound_of_le_sqrt_div`: asymptotic regime
  specialization above and below the threshold `‖r‖ = √(ε / β)`.

## Source correspondence

- `main.tex`:
  - Eq. (40) (`eq:w_star_closed`, `main.tex:508`): `ridgeWeights_eq_neg_mul` (`Basic.lean`).
  - Eq. (42) (`eq:operator_norm`, `main.tex:517`) & line 521: `ridgeFilter_le_inv_two_sqrt`,
    `l2_opNorm_ridgeOperator_le`, `exists_matrix_l2_opNorm_ridgeOperator_eq`.
  - Eq. (43) (`eq:w_bound`, `main.tex:522`): `norm_ridgeWeights_le`,
    `exists_matrix_vec_norm_ridgeWeights_eq`.
  - Eqs. (44)–(46) (`main.tex:531–542`): `norm_ridgeWeights_le_of_ge_mul_norm_sq`,
    `norm_ridgeWeights_ridgeSchedule_le`, `min_ridgeSchedule_bound_of_ge_sqrt_div`,
    `min_ridgeSchedule_bound_of_le_sqrt_div`.

## Formalization Notes

- In Eq. (42) (`eq:operator_norm`, `main.tex:519`), the paper writes
  `‖(Bᵀ B + λ I)⁻¹ Bᵀ‖₂ = max_{σ ≥ 0} σ / (σ² + λ)` for a fixed matrix `B`. For a fixed `B`,
  the operator norm equals the maximum over the singular values of `B` (for example `0` when
  `B = 0`, see `ridgeOperator_zero_eq_zero`), while `1 / (2 √λ)` is the sharp upper bound over
  all matrices `B` (`l2_opNorm_ridgeOperator_le` and `exists_matrix_l2_opNorm_ridgeOperator_eq`).
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_10325

/-! ### Scalar Tikhonov filter function -/

section ScalarFilter

/-- The Tikhonov singular-value filter factor `f_λ(σ) = σ / (σ² + λ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ridgeFilter (lam sigma : ℝ) : ℝ :=
  sigma / (sigma ^ 2 + lam)

/-- Definitional formula for `ridgeFilter`. -/
theorem ridgeFilter_def (lam sigma : ℝ) :
    ridgeFilter lam sigma = sigma / (sigma ^ 2 + lam) := rfl

/-- For `0 < lam`, `ridgeFilter lam sigma ≤ 1 / (2 * Real.sqrt lam)` for every `sigma : ℝ`. -/
theorem ridgeFilter_le_inv_two_sqrt {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ) :
    ridgeFilter lam sigma ≤ 1 / (2 * Real.sqrt lam) := by
  rw [ridgeFilter_def]
  have hden : 0 < sigma ^ 2 + lam := by positivity
  have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  rw [div_le_div_iff₀ hden (by positivity)]
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  nlinarith [sq_nonneg (sigma - Real.sqrt lam)]

/-- At `sigma = Real.sqrt lam`, `ridgeFilter lam` attains `1 / (2 * Real.sqrt lam)`. -/
theorem ridgeFilter_sqrt_eq {lam : ℝ} (hlam : 0 < lam) :
    ridgeFilter lam (Real.sqrt lam) = 1 / (2 * Real.sqrt lam) := by
  rw [ridgeFilter_def, Real.sq_sqrt hlam.le]
  have hsqrt : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  field_simp [hsqrt]
  rw [Real.sq_sqrt hlam.le]
  ring

/-- For `0 < lam`, `ridgeFilter lam sigma = 1 / (2 * Real.sqrt lam)` if and only if
`sigma = Real.sqrt lam`. -/
theorem ridgeFilter_eq_iff {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ) :
    ridgeFilter lam sigma = 1 / (2 * Real.sqrt lam) ↔ sigma = Real.sqrt lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ ridgeFilter_sqrt_eq hlam⟩
  rw [ridgeFilter_def] at heq
  have hden : sigma ^ 2 + lam ≠ 0 := (by positivity : 0 < sigma ^ 2 + lam).ne'
  have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  rw [div_eq_div_iff hden (by positivity)] at heq
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hdiff : (sigma - Real.sqrt lam) ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)

end ScalarFilter

/-! ### Spectral operator norm bound and tightness -/

section OperatorNormAndTightness

variable {m k : ℕ}

open scoped Matrix.Norms.L2Operator in
/-- **Operator norm bound (`eq:operator_norm`).** For every `0 < lam` and every matrix
`B : Matrix (Fin m) (Fin k) ℝ`, the Euclidean spectral operator norm of
`(Bᵀ * B + lam • 1)⁻¹ * Bᵀ` is at most `1 / (2 * Real.sqrt lam)`. -/
theorem l2_opNorm_ridgeOperator_le (B : Matrix (Fin m) (Fin k) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖(Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ * Bᵀ‖ ≤ 1 / (2 * Real.sqrt lam) := by
  have h := Matrix.l2_opNorm_tikhonovMatrix_le B hlam
  simpa only [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq] using h

/-- When `B = 0`, the ridge operator `(Bᵀ * B + lam • 1)⁻¹ * Bᵀ` is `0` (so its operator norm is
`0`, strictly smaller than `1 / (2 * Real.sqrt lam)` for `0 < lam`). -/
theorem ridgeOperator_zero_eq_zero (lam : ℝ) :
    (((0 : Matrix (Fin m) (Fin k) ℝ)ᵀ * (0 : Matrix (Fin m) (Fin k) ℝ) +
      lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ * (0 : Matrix (Fin m) (Fin k) ℝ)ᵀ) = 0 := by
  simp

/-- **Sharpness witness on rank-one matrix `√lam · e₀ e₀ᵀ`.** For `0 < lam`, `0 < m`, and `0 < k`,
setting `B = Matrix.single ⟨0, hm⟩ ⟨0, hk⟩ (Real.sqrt lam)` and
`r = WithLp.toLp 2 (Pi.single ⟨0, hm⟩ 1)`, we have
`ridgeWeights r B lam = WithLp.toLp 2 (Pi.single ⟨0, hk⟩ (-(1 / (2 * Real.sqrt lam))))`. -/
theorem ridgeWeights_single_sqrt_eq {lam : ℝ} (hlam : 0 < lam) (hm : 0 < m) (hk : 0 < k) :
    let i₀ : Fin m := ⟨0, hm⟩
    let j₀ : Fin k := ⟨0, hk⟩
    let B : Matrix (Fin m) (Fin k) ℝ := Matrix.single i₀ j₀ (Real.sqrt lam)
    let r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single i₀ 1)
    ridgeWeights r B lam = WithLp.toLp 2 (Pi.single j₀ (-(1 / (2 * Real.sqrt lam)))) := by
  intro i₀ j₀ B r
  have hunit : IsUnit (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)) :=
    ridgeGram_isUnit B hlam
  have hdet : IsUnit (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single j₀ (-(1 / (2 * Real.sqrt lam))))
  have hnorm_eq : (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin w =
      -(Bᵀ.toEuclideanLin r) := by
    ext j
    have hsqrt_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    change ((Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ w.ofLp) j =
      -((Bᵀ *ᵥ r.ofLp) j)
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, B, r, w,
      Matrix.single_apply, Pi.single_apply]
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [Finset.sum_eq_single j₀, Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single i₀]
        · simp only [↓reduceIte, and_self]
          field_simp [hsqrt_ne]
          nlinarith
        · intro i _ hi
          simp [Ne.symm hi]
        · intro hi
          exact absurd (Finset.mem_univ i₀) hi
      · intro i _ hi
        simp [Ne.symm hi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
      · intro l _ hl
        simp [hl]
      · intro hj₀
        exact absurd (Finset.mem_univ j₀) hj₀
    · have hsum1 : ∑ l : Fin k,
          ((∑ i : Fin m, (if i₀ = i ∧ j₀ = j then Real.sqrt lam else 0) *
            (if i₀ = i ∧ j₀ = l then Real.sqrt lam else 0)) +
            lam * (if j = l then 1 else 0)) *
          (if l = j₀ then -(1 / (2 * Real.sqrt lam)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rcases eq_or_ne l j₀ with rfl | hl
        · simp [hj, Ne.symm hj]
        · simp [hl]
      have hsum2 : ∑ i : Fin m,
          (if i₀ = i ∧ j₀ = j then Real.sqrt lam else 0) * (if i = i₀ then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [Ne.symm hj]
      rw [hsum1, hsum2, neg_zero]
  have hsol := ridgeWeights_normal_eq r B hlam
  have hinj : Function.Injective
      (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin := by
    intro u v huv
    have huv' : (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ u.ofLp =
        (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ v.ofLp :=
      congrArg WithLp.ofLp huv
    have hmul := congrArg (fun z ↦
      (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ *ᵥ z) huv'
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    exact (WithLp.ofLp_injective 2) hmul
  exact hinj (hsol.trans hnorm_eq.symm)

private lemma norm_toLp_single_one {m : ℕ} (i₀ : Fin m) :
    ‖(WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro hi
    exact absurd (Finset.mem_univ i₀) hi

private lemma norm_toLp_single_neg_inv_two_sqrt {k : ℕ} (j₀ : Fin k) {lam : ℝ} (hlam : 0 < lam) :
    ‖(WithLp.toLp 2 (Pi.single j₀ (-(1 / (2 * Real.sqrt lam)))) : EuclideanSpace ℝ (Fin k))‖ =
      1 / (2 * Real.sqrt lam) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j₀]
  · simp only [Pi.single_eq_same, Real.norm_eq_abs, sq_abs, neg_sq]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

open scoped Matrix.Norms.L2Operator in
/-- **Tightness of the operator-norm bound (`main.tex:526`).** For every `0 < lam` and positive
dimensions `0 < m`, `0 < k`, there exists `B : Matrix (Fin m) (Fin k) ℝ` attaining equality
`‖(Bᵀ * B + lam • 1)⁻¹ * Bᵀ‖ = 1 / (2 * Real.sqrt lam)`. -/
theorem exists_matrix_l2_opNorm_ridgeOperator_eq {lam : ℝ} (hlam : 0 < lam)
    (hm : 0 < m) (hk : 0 < k) :
    ∃ B : Matrix (Fin m) (Fin k) ℝ,
      ‖(Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ * Bᵀ‖ =
        1 / (2 * Real.sqrt lam) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin k := ⟨0, hk⟩
  let B : Matrix (Fin m) (Fin k) ℝ := Matrix.single i₀ j₀ (Real.sqrt lam)
  let r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single i₀ 1)
  refine ⟨B, le_antisymm (l2_opNorm_ridgeOperator_le B hlam) ?_⟩
  have hw := ridgeWeights_single_sqrt_eq hlam hm hk
  have hnorm_w : ‖ridgeWeights r B lam‖ = 1 / (2 * Real.sqrt lam) := by
    rw [hw]
    exact norm_toLp_single_neg_inv_two_sqrt j₀ hlam
  have hnorm_r : ‖r‖ = 1 := norm_toLp_single_one i₀
  have hop : ‖ridgeWeights r B lam‖ ≤ ‖B.tikhonovMatrix lam‖ * ‖r‖ := by
    rw [ridgeWeights_def, ← norm_neg r]
    exact (B.tikhonovMatrix lam).l2_opNorm_mulVec (-r)
  rw [hnorm_w, hnorm_r, mul_one, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] at hop
  exact hop

/-- **Tightness of the vector norm bound (`main.tex:526`).** For every `0 < lam` and positive
dimensions `0 < m`, `0 < k`, there exist `B` and `r ≠ 0` attaining
`‖ridgeWeights r B lam‖ = ‖r‖ / (2 * Real.sqrt lam)`. -/
theorem exists_matrix_vec_norm_ridgeWeights_eq {lam : ℝ} (hlam : 0 < lam)
    (hm : 0 < m) (hk : 0 < k) :
    ∃ (B : Matrix (Fin m) (Fin k) ℝ) (r : EuclideanSpace ℝ (Fin m)),
      r ≠ 0 ∧ ‖ridgeWeights r B lam‖ = ‖r‖ / (2 * Real.sqrt lam) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin k := ⟨0, hk⟩
  let B : Matrix (Fin m) (Fin k) ℝ := Matrix.single i₀ j₀ (Real.sqrt lam)
  let r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single i₀ 1)
  have hw := ridgeWeights_single_sqrt_eq hlam hm hk
  refine ⟨B, r, ?_, ?_⟩
  · intro hr
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i₀) hr
    simp [r] at h0
  · rw [hw, norm_toLp_single_neg_inv_two_sqrt j₀ hlam, norm_toLp_single_one i₀, one_div]

end OperatorNormAndTightness

/-! ### Uniform and residual-dependent ridge weight bounds -/

section WeightBounds

variable {m k : ℕ}

/-- **Eq. (`eq:w_bound`).** For every `0 < lam`, every `B : Matrix (Fin m) (Fin k) ℝ`, and every
residual `r : EuclideanSpace ℝ (Fin m)`, the ridge weight vector satisfies
`‖ridgeWeights r B lam‖ ≤ ‖r‖ / (2 * Real.sqrt lam)`. -/
theorem norm_ridgeWeights_le (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖ridgeWeights r B lam‖ ≤ ‖r‖ / (2 * Real.sqrt lam) := by
  open scoped Matrix.Norms.L2Operator in
  rw [ridgeWeights_def]
  calc ‖(B.tikhonovMatrix lam).toEuclideanLin (-r)‖
      ≤ ‖B.tikhonovMatrix lam‖ * ‖-r‖ := (B.tikhonovMatrix lam).l2_opNorm_mulVec (-r)
    _ ≤ (1 / (2 * Real.sqrt lam)) * ‖r‖ := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_tikhonovMatrix_le B hlam)
          (norm_nonneg r)
    _ = ‖r‖ / (2 * Real.sqrt lam) := by ring

/-- **Eq. (44) (`main.tex:532`).** Whenever `0 < lam`, `0 < beta`, and `lam ≥ beta * ‖r‖ ^ 2`, the
ridge weight norm is uniformly bounded independent of `B` and `‖r‖`:
`‖ridgeWeights r B lam‖ ≤ 1 / (2 * Real.sqrt beta)`. -/
theorem norm_ridgeWeights_le_of_ge_mul_norm_sq (r : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin k) ℝ) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (hge : beta * ‖r‖ ^ 2 ≤ lam) :
    ‖ridgeWeights r B lam‖ ≤ 1 / (2 * Real.sqrt beta) := by
  have h1 := norm_ridgeWeights_le r B hlam
  have hsqrt_le : Real.sqrt beta * ‖r‖ ≤ Real.sqrt lam := by
    calc Real.sqrt beta * ‖r‖
        = Real.sqrt beta * Real.sqrt (‖r‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg r)]
      _ = Real.sqrt (beta * ‖r‖ ^ 2) := (Real.sqrt_mul hbeta.le _).symm
      _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt hge
  have h2 : ‖r‖ / (2 * Real.sqrt lam) ≤ 1 / (2 * Real.sqrt beta) := by
    have hslam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hsbeta : 0 < Real.sqrt beta := Real.sqrt_pos.mpr hbeta
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact h1.trans h2

/-- **Eq. (46) (`main.tex:541`, cf. `eq:lambda_final`).** Under the adaptive schedule
`lam = ridgeSchedule beta eps r = max (beta * ‖r‖ ^ 2) eps` with `0 < beta` and `0 < eps`,
`‖ridgeWeights r B (ridgeSchedule beta eps r)‖ ≤
  min (1 / (2 * Real.sqrt beta)) (‖r‖ / (2 * Real.sqrt eps))`. -/
theorem norm_ridgeWeights_ridgeSchedule_le (r : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin k) ℝ) {beta eps : ℝ} (hbeta : 0 < beta) (heps : 0 < eps) :
    ‖ridgeWeights r B (ridgeSchedule beta eps r)‖ ≤
      min (1 / (2 * Real.sqrt beta)) (‖r‖ / (2 * Real.sqrt eps)) := by
  have hlam : 0 < ridgeSchedule beta eps r := ridgeSchedule_pos beta heps r
  refine le_min ?_ ?_
  · exact norm_ridgeWeights_le_of_ge_mul_norm_sq r B hlam hbeta
      (mul_norm_sq_le_ridgeSchedule beta eps r)
  · have h1 := norm_ridgeWeights_le r B hlam
    have hsqrt_le : Real.sqrt eps ≤ Real.sqrt (ridgeSchedule beta eps r) :=
      Real.sqrt_le_sqrt (le_ridgeSchedule beta eps r)
    have hseps : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
    have hslam : 0 < Real.sqrt (ridgeSchedule beta eps r) := Real.sqrt_pos.mpr hlam
    have h2 : ‖r‖ / (2 * Real.sqrt (ridgeSchedule beta eps r)) ≤ ‖r‖ / (2 * Real.sqrt eps) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg r]
    exact h1.trans h2

/-- **Large-residual regime (`main.tex:543`).** When `Real.sqrt (eps / beta) ≤ r_norm` (for
`0 < beta`, `0 < eps`), the minimum in `norm_ridgeWeights_ridgeSchedule_le` evaluates to
`1 / (2 * Real.sqrt beta)`. -/
theorem min_ridgeSchedule_bound_of_ge_sqrt_div {beta eps : ℝ} (hbeta : 0 < beta) (heps : 0 < eps)
    {r_norm : ℝ} (hlarge : Real.sqrt (eps / beta) ≤ r_norm) :
    min (1 / (2 * Real.sqrt beta)) (r_norm / (2 * Real.sqrt eps)) =
      1 / (2 * Real.sqrt beta) := by
  refine min_eq_left ?_
  have hsbeta : 0 < Real.sqrt beta := Real.sqrt_pos.mpr hbeta
  have hseps : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : Real.sqrt eps ≤ Real.sqrt beta * r_norm := by
    calc Real.sqrt eps
        = Real.sqrt beta * Real.sqrt (eps / beta) := by
            rw [← Real.sqrt_mul hbeta.le, mul_div_cancel₀ _ hbeta.ne']
      _ ≤ Real.sqrt beta * r_norm := mul_le_mul_of_nonneg_left hlarge hsbeta.le
  nlinarith

/-- **Small-residual regime (`main.tex:543`).** When `r_norm ≤ Real.sqrt (eps / beta)` (for
`0 < beta`, `0 < eps`), the minimum in `norm_ridgeWeights_ridgeSchedule_le` evaluates to
`r_norm / (2 * Real.sqrt eps)`. -/
theorem min_ridgeSchedule_bound_of_le_sqrt_div {beta eps : ℝ} (hbeta : 0 < beta) (heps : 0 < eps)
    {r_norm : ℝ} (hsmall : r_norm ≤ Real.sqrt (eps / beta)) :
    min (1 / (2 * Real.sqrt beta)) (r_norm / (2 * Real.sqrt eps)) =
      r_norm / (2 * Real.sqrt eps) := by
  refine min_eq_right ?_
  have hsbeta : 0 < Real.sqrt beta := Real.sqrt_pos.mpr hbeta
  have hseps : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : Real.sqrt beta * r_norm ≤ Real.sqrt eps := by
    calc Real.sqrt beta * r_norm
        ≤ Real.sqrt beta * Real.sqrt (eps / beta) := mul_le_mul_of_nonneg_left hsmall hsbeta.le
      _ = Real.sqrt eps := by
            rw [← Real.sqrt_mul hbeta.le, mul_div_cancel₀ _ hbeta.ne']
  nlinarith

end WeightBounds

end Papers.arxiv_2512_10325
