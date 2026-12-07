module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Vlachos, Anastasios Tsiamis,
   Aren Karapetyan, Efe C. Balta, John Lygeros, "Online Residual Learning from Offline Experts
   for Pedestrian Tracking", arXiv:2409.04069 (v1), https://arxiv.org/abs/2409.04069. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04069.Defs

/-!
# Single-Expert Discounted Projected RLS Analysis (`Section 3.1`, `Algorithm 1`, `Appendix A`)

This module proves the core analytical results for a single expert's discounted projected
recursive least-squares (RLS) learner in Vlachos, Tsiamis, Karapetyan, Balta, and Lygeros
(*Online Residual Learning from Offline Experts for Pedestrian Tracking*, `arXiv:2409.04069v1`):

1. **Spectral-to-Frobenius norm bounds** (`frobeniusNormSq_le_mul_spectralNorm_sq`,
   `frobeniusNorm_le_sqrt_mul_spectralNorm`, `frobeniusNorm_sub_le_of_mem_predictorConstraintSet`).
2. **Existence of projected RLS iterate sequences** (`exists_rlsIterateSeq`), constructing valid
   iterate sequences of `Algorithm 1` via weighted Frobenius projection onto `𝒮`.
3. **Exact recursive quadratic equivalence** (`rlsOneStep_surrogate_eq`,
   `isWeightedFrobeniusProj_iff_isMinOn_surrogate`, `unconstrained_rls_cost_eq`), linking the
   discounted regularized least-squares objective (`Equation (7)`) to the recursive updates of
   `Algorithm 1`.
4. **Residual prediction and squared-loss bounds** (`norm_sq_residualRegressor_le`,
   `norm_rlsResidualPred_le`, `sqLoss_orlExpertPred_le`) under bounded residuals, retaining the
   explicit memory factor `p`.
5. **Single-expert discounted projected RLS dynamic regret bound** (`rls_dynamic_regret_bound`,
   `Appendix A`, `eq:rls_dr`), bounding the cumulative loss difference against any admissible
   comparator sequence `M_{1:T,i}` of Frobenius path length at most `V_T`.
-/

public section

namespace Papers.arxiv_2409_04069

/-! ### Spectral-to-Frobenius Norm Bounds and Constraint Diameter -/

/-- The squared Frobenius norm of any real matrix is nonnegative. -/
theorem frobeniusNormSq_nonneg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_def]
  exact Matrix.colWeightedFrobeniusNormSq_nonneg Matrix.PosSemidef.one M

/-- The Frobenius norm of any real matrix is nonnegative. -/
theorem frobeniusNorm_nonneg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ frobeniusNorm M := by
  rw [frobeniusNorm_def]
  exact Matrix.colWeightedFrobeniusNorm_nonneg 1 M

/-- Squaring `frobeniusNorm M` recovers `frobeniusNormSq M`. -/
theorem frobeniusNorm_sq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNorm M ^ 2 = frobeniusNormSq M := by
  rw [frobeniusNorm_def, frobeniusNormSq_def]
  exact Matrix.colWeightedFrobeniusNorm_sq_of_posSemidef Matrix.PosSemidef.one M

/-- Negation preserves `frobeniusNorm`. -/
@[simp]
theorem frobeniusNorm_neg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNorm (-M) = frobeniusNorm M := by
  rw [frobeniusNorm_def, frobeniusNorm_def, Matrix.colWeightedFrobeniusNorm_def,
    Matrix.colWeightedFrobeniusNorm_def, Matrix.colWeightedFrobeniusNormSq_neg]

/-- Triangle inequality for `frobeniusNorm`. -/
theorem frobeniusNorm_add_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusNorm_def]
  exact Matrix.colWeightedFrobeniusNorm_add_le_of_posSemidef Matrix.PosSemidef.one A B

/-- Subtraction triangle inequality for `frobeniusNorm`. -/
theorem frobeniusNorm_sub_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [sub_eq_add_neg]
  exact (frobeniusNorm_add_le A (-B)).trans_eq (by rw [frobeniusNorm_neg])

/-- Squared Frobenius norm is bounded by the row count times squared spectral norm:
`‖M‖_F ^ 2 ≤ n * ‖M‖ ^ 2`. -/
theorem frobeniusNormSq_le_mul_spectralNorm_sq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNormSq M ≤ (n : ℝ) * spectralNorm M ^ 2 := by
  rw [frobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_one]
  have hrow : ∀ i : Fin n, ∑ j : Fin m, M i j ^ 2 ≤ spectralNorm M ^ 2 := by
    intro i
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ M i j
    set s : ℝ := ∑ j : Fin m, M i j ^ 2
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)
    have hv_sq : ‖v‖ ^ 2 = s := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, s, Real.norm_eq_abs, sq_abs]
    have hMv_i : (matMulVecEuc M v) i = s := by
      rw [matMulVecEuc_apply, Matrix.mulVec, dotProduct]; simp [v, s, sq]
    have hcoord : s ≤ ‖matMulVecEuc M v‖ := by
      have h1 : ‖(matMulVecEuc M v) i‖ ≤ ‖matMulVecEuc M v‖ := PiLp.norm_apply_le _ i
      rwa [hMv_i, Real.norm_eq_abs, abs_of_nonneg hs0] at h1
    have hop : s ≤ spectralNorm M * ‖v‖ := hcoord.trans (norm_matMulVecEuc_le M v)
    have hsq : s ^ 2 ≤ spectralNorm M ^ 2 * s := by
      have hnonneg : 0 ≤ spectralNorm M * ‖v‖ :=
        mul_nonneg (spectralNorm_nonneg M) (norm_nonneg v)
      calc s ^ 2 ≤ (spectralNorm M * ‖v‖) ^ 2 := by nlinarith
        _ = spectralNorm M ^ 2 * ‖v‖ ^ 2 := by ring
        _ = spectralNorm M ^ 2 * s := by rw [hv_sq]
    by_cases hs : s = 0
    · rw [hs]; exact sq_nonneg _
    · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      nlinarith
  calc ∑ i : Fin n, ∑ j : Fin m, M i j ^ 2
      ≤ ∑ _i : Fin n, spectralNorm M ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (n : ℝ) * spectralNorm M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Frobenius norm is bounded by `√n` times spectral norm: `‖M‖_F ≤ √n * ‖M‖`. -/
theorem frobeniusNorm_le_sqrt_mul_spectralNorm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNorm M ≤ Real.sqrt n * spectralNorm M := by
  have hnonneg : 0 ≤ Real.sqrt n * spectralNorm M :=
    mul_nonneg (Real.sqrt_nonneg n) (spectralNorm_nonneg M)
  rw [frobeniusNorm_def, Matrix.colWeightedFrobeniusNorm_def, ← frobeniusNormSq_def,
    Real.sqrt_le_iff]
  refine ⟨hnonneg, ?_⟩
  calc frobeniusNormSq M ≤ (n : ℝ) * spectralNorm M ^ 2 := frobeniusNormSq_le_mul_spectralNorm_sq M
    _ = Real.sqrt n ^ 2 * spectralNorm M ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    _ = (Real.sqrt n * spectralNorm M) ^ 2 := by ring

/-- Any two matrices in the spectral-norm ball `𝒮 = {M : ‖M‖ ≤ D}` are at Frobenius distance at
most `2 √n D`. -/
theorem frobeniusNorm_sub_le_of_mem_predictorConstraintSet {n p : ℕ} {D : ℝ}
    {M₁ M₂ : Matrix (Fin n) (Fin (n * p)) ℝ}
    (hM₁ : M₁ ∈ predictorConstraintSet n p D)
    (hM₂ : M₂ ∈ predictorConstraintSet n p D) :
    frobeniusNorm (M₁ - M₂) ≤ 2 * Real.sqrt n * D := by
  rw [mem_predictorConstraintSet_iff] at hM₁ hM₂
  have hsqrt : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hb1 : frobeniusNorm M₁ ≤ Real.sqrt n * D :=
    (frobeniusNorm_le_sqrt_mul_spectralNorm M₁).trans (mul_le_mul_of_nonneg_left hM₁ hsqrt)
  have hb2 : frobeniusNorm M₂ ≤ Real.sqrt n * D :=
    (frobeniusNorm_le_sqrt_mul_spectralNorm M₂).trans (mul_le_mul_of_nonneg_left hM₂ hsqrt)
  calc frobeniusNorm (M₁ - M₂) ≤ frobeniusNorm M₁ + frobeniusNorm M₂ := frobeniusNorm_sub_le M₁ M₂
    _ ≤ Real.sqrt n * D + Real.sqrt n * D := add_le_add hb1 hb2
    _ = 2 * Real.sqrt n * D := by ring

/-! ### Existence of Projected RLS Iterate Sequences -/

/-- For `0 ≤ D`, `0 < ε`, `0 < γ`, and any initial matrix `M₀ ∈ predictorConstraintSet n p D`,
there exists a valid projected RLS iterate sequence `Mhat` starting at `Mhat 0 = M₀` and
`Mhat 1 = M₀`. -/
theorem exists_rlsIterateSeq (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε D : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hD : 0 ≤ D)
    {M₀ : Matrix (Fin n) (Fin (n * p)) ℝ} (hM₀ : M₀ ∈ predictorConstraintSet n p D) :
    ∃ Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ,
      Mhat 0 = M₀ ∧ Mhat 1 = M₀ ∧ IsRLSIterateSeq n p r rOff_i γ ε D Mhat := by
  have hSne : (predictorConstraintSet n p D).Nonempty := ⟨0, zero_mem_predictorConstraintSet n p hD⟩
  have hSclosed : IsClosed (predictorConstraintSet n p D) := isClosed_predictorConstraintSet n p D
  let step : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ → Matrix (Fin n) (Fin (n * p)) ℝ :=
    fun t Mcur ↦ Classical.choose
      (Matrix.exists_isMinOn_colWeightedFrobeniusNormSq
        (rlsGramMatrix_posDef n p r rOff_i hε hγ t) hSne hSclosed
        (rlsUnconstrainedStep n p r rOff_i γ ε t Mcur))
  let Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ :=
    Nat.rec M₀ fun t prev ↦ if t = 0 then M₀ else step t prev
  refine ⟨Mhat, rfl, rfl, ?_⟩
  rw [isRLSIterateSeq_iff]
  refine ⟨hM₀, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hMhat_step : Mhat (k + 2) = step (k + 1) (Mhat (k + 1)) := by simp [Mhat]
  rw [isWeightedFrobeniusProj_iff, hMhat_step]
  have hspec := Classical.choose_spec
    (Matrix.exists_isMinOn_colWeightedFrobeniusNormSq
      (rlsGramMatrix_posDef n p r rOff_i hε hγ (k + 1)) hSne hSclosed
      (rlsUnconstrainedStep n p r rOff_i γ ε (k + 1) (Mhat (k + 1))))
  refine ⟨hspec.1, fun M hM ↦ ?_⟩
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusNormSq_def]
  exact hspec.2 M hM

/-! ### Exact Recursive Quadratic Equivalence -/

private lemma norm_sub_sq_eq_sum {n : ℕ} (u w : EuclideanSpace ℝ (Fin n)) :
    ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * (∑ i : Fin n, u.ofLp i * w.ofLp i) + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin n,
      (u.ofLp i - w.ofLp i) ^ 2 = u.ofLp i ^ 2 - 2 * (u.ofLp i * w.ofLp i) + w.ofLp i ^ 2 := by
    intro i; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma dotProduct_ofLp_self {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma rlsGramMatrix_step {n p : ℕ} (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    rlsGramMatrix n p r rOff_i γ ε t =
      γ • rlsGramMatrix n p r rOff_i γ ε (t - 1) +
        Matrix.vecMulVec (residualRegressor n p r rOff_i ((t : ℤ) - 1)).ofLp
          (residualRegressor n p r rOff_i ((t : ℤ) - 1)).ofLp := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hcast : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
  simp only [hcast]
  exact rlsGramMatrix_succ n p r rOff_i γ ε k

/-- One-step quadratic completion of the square for discounted RLS: at any step `t ≥ 1`, adding
the current squared residual loss to `γ` times the previous `P_{t-1}`-weighted quadratic distance
equals the `P_t`-weighted quadratic distance to the unconstrained RLS update `M̂⋆_{t+1}` plus an
`M`-independent constant. -/
theorem rlsOneStep_surrogate_eq (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε : ℝ} (hε : 0 < ε) (hγ : 0 < γ) {t : ℕ} (ht : 1 ≤ t)
    (Mhat_t M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    γ * weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε (t - 1)) (M - Mhat_t) +
      sqLoss (residualError r rOff_i (t : ℤ))
        (matMulVecEuc M (residualRegressor n p r rOff_i ((t : ℤ) - 1))) =
      weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε t)
        (M - rlsUnconstrainedStep n p r rOff_i γ ε t Mhat_t) +
        (sqLoss (residualError r rOff_i (t : ℤ))
           (matMulVecEuc Mhat_t (residualRegressor n p r rOff_i ((t : ℤ) - 1))) -
         weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε t)
           (rlsUnconstrainedStep n p r rOff_i γ ε t Mhat_t - Mhat_t)) := by
  set Pprev := rlsGramMatrix n p r rOff_i γ ε (t - 1)
  set Pt := rlsGramMatrix n p r rOff_i γ ε t
  set z := residualRegressor n p r rOff_i ((t : ℤ) - 1)
  set e := residualError r rOff_i (t : ℤ)
  set err := e - matMulVecEuc Mhat_t z
  set Δ := Matrix.vecMulVec err.ofLp z.ofLp * Pt⁻¹
  set Mstar := rlsUnconstrainedStep n p r rOff_i γ ε t Mhat_t
  have hMstar : Mstar = Mhat_t + Δ := rlsUnconstrainedStep_def n p r rOff_i γ ε t Mhat_t
  have hPt_pos : Pt.PosDef := rlsGramMatrix_posDef n p r rOff_i hε hγ t
  have hPt_symm : Pt.IsSymm := hPt_pos.isHermitian.eq
  have hPt_det : IsUnit Pt.det := isUnit_iff_ne_zero.mpr hPt_pos.det_pos.ne'
  have hPt_rec : Pt = γ • Pprev + Matrix.vecMulVec z.ofLp z.ofLp :=
    rlsGramMatrix_step r rOff_i γ ε ht
  have hweight_split :
      weightedFrobeniusNormSq Pt (M - Mhat_t) =
        γ * weightedFrobeniusNormSq Pprev (M - Mhat_t) + ‖matMulVecEuc (M - Mhat_t) z‖ ^ 2 := by
    rw [weightedFrobeniusNormSq_def, hPt_rec, Matrix.colWeightedFrobeniusNormSq_add_smul,
      Matrix.colWeightedFrobeniusNormSq_vecMulVec, ← weightedFrobeniusNormSq_def,
      EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [matMulVecEuc_apply, Real.norm_eq_abs, sq_abs]
  have hloss_expand :
      sqLoss e (matMulVecEuc M z) =
        sqLoss e (matMulVecEuc Mhat_t z) -
          2 * Matrix.colWeightedFrobeniusInner Pt (M - Mhat_t) Δ +
          ‖matMulVecEuc (M - Mhat_t) z‖ ^ 2 := by
    have hdiff : e - matMulVecEuc M z = err - matMulVecEuc (M - Mhat_t) z := by
      rw [matMulVecEuc_sub_left]; dsimp [err]; abel
    have hcross :
        ∑ i : Fin n, err.ofLp i * (matMulVecEuc (M - Mhat_t) z).ofLp i =
          Matrix.colWeightedFrobeniusInner Pt (M - Mhat_t) Δ := by
      have h1 := Matrix.colWeightedFrobeniusInner_vecMulVec_inv hPt_symm hPt_det (M - Mhat_t)
        err.ofLp z.ofLp
      calc ∑ i : Fin n, err.ofLp i * (matMulVecEuc (M - Mhat_t) z).ofLp i
          = ∑ i : Fin n, err.ofLp i * (M - Mhat_t).mulVec z.ofLp i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [matMulVecEuc_apply]
        _ = Matrix.colWeightedFrobeniusInner Pt (M - Mhat_t) Δ := h1.symm
    conv_lhs => rw [sqLoss_def, hdiff, norm_sub_sq_eq_sum]
    conv_rhs => rw [sqLoss_def]
    rw [hcross]
  have hproj_expand :
      weightedFrobeniusNormSq Pt (M - Mstar) =
        weightedFrobeniusNormSq Pt (M - Mhat_t) -
          2 * Matrix.colWeightedFrobeniusInner Pt (M - Mhat_t) Δ +
          weightedFrobeniusNormSq Pt Δ := by
    have hsub : M - Mstar = (M - Mhat_t) + (-Δ) := by rw [hMstar]; abel
    rw [weightedFrobeniusNormSq_def, hsub, Matrix.colWeightedFrobeniusNormSq_add hPt_symm,
      Matrix.colWeightedFrobeniusInner_neg_right, Matrix.colWeightedFrobeniusNormSq_neg,
      ← weightedFrobeniusNormSq_def, ← weightedFrobeniusNormSq_def]
    ring
  have hΔ : Mstar - Mhat_t = Δ := by rw [hMstar]; abel
  rw [hΔ]
  linarith

/-- Minimizing the one-step discounted RLS surrogate objective over `predictorConstraintSet n p D`
is equivalent to weighted Frobenius projection of `rlsUnconstrainedStep` onto
`predictorConstraintSet n p D`. -/
theorem isWeightedFrobeniusProj_iff_isMinOn_surrogate (n p : ℕ)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) {γ ε D : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {t : ℕ} (ht : 1 ≤ t) (Mhat_t Mproj : Matrix (Fin n) (Fin (n * p)) ℝ) :
    IsWeightedFrobeniusProj (rlsGramMatrix n p r rOff_i γ ε t)
        (predictorConstraintSet n p D)
        (rlsUnconstrainedStep n p r rOff_i γ ε t Mhat_t) Mproj ↔
      Mproj ∈ predictorConstraintSet n p D ∧
        ∀ M ∈ predictorConstraintSet n p D,
          γ * weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε (t - 1))
            (Mproj - Mhat_t) +
            sqLoss (residualError r rOff_i (t : ℤ))
              (matMulVecEuc Mproj (residualRegressor n p r rOff_i ((t : ℤ) - 1))) ≤
          γ * weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε (t - 1))
            (M - Mhat_t) +
            sqLoss (residualError r rOff_i (t : ℤ))
              (matMulVecEuc M (residualRegressor n p r rOff_i ((t : ℤ) - 1))) := by
  rw [isWeightedFrobeniusProj_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun M _ ↦ ?_
  have h1 := rlsOneStep_surrogate_eq n p r rOff_i hε hγ ht Mhat_t Mproj
  have h2 := rlsOneStep_surrogate_eq n p r rOff_i hε hγ ht Mhat_t M
  constructor <;> intro h <;> linarith

/-- One-step recursion for the regularized discounted RLS cost:
`J_{t+1}(M) + γ^{t+1} ε ‖M‖_F^2 = γ (J_t(M) + γ^t ε ‖M‖_F^2) + ‖e_{t+1} - M z_t‖^2`. -/
theorem regDiscountedRLSCost_succ (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    regDiscountedRLSCost n p r rOff_i γ ε (t + 1) M =
      γ * regDiscountedRLSCost n p r rOff_i γ ε t M +
        sqLoss (residualError r rOff_i ((t + 1 : ℕ) : ℤ))
          (matMulVecEuc M (residualRegressor n p r rOff_i (((t + 1 : ℕ) : ℤ) - 1))) := by
  rw [regDiscountedRLSCost_def, regDiscountedRLSCost_def, discountedRLSCost_def,
    discountedRLSCost_def]
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext τ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : t + 1 ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, one_mul]
  have hsum :
      ∑ τ ∈ Finset.Icc 1 t,
        γ ^ (t + 1 - τ) *
          sqLoss (residualError r rOff_i (τ : ℤ))
            (matMulVecEuc M (residualRegressor n p r rOff_i ((τ : ℤ) - 1))) =
      γ * ∑ τ ∈ Finset.Icc 1 t,
        γ ^ (t - τ) *
          sqLoss (residualError r rOff_i (τ : ℤ))
            (matMulVecEuc M (residualRegressor n p r rOff_i ((τ : ℤ) - 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [Finset.mem_Icc] at hτ
    have hexp : t + 1 - τ = (t - τ) + 1 := by omega
    rw [hexp, pow_succ']; ring
  rw [hsum, pow_succ']; ring

/-- Exact quadratic decomposition of the regularized discounted RLS objective around the
unconstrained RLS iterate sequence (`Mhat 1 = 0`, `Mhat (t + 1) = rlsUnconstrainedStep ... t
(Mhat t)` for `t ≥ 1`). -/
theorem unconstrained_rls_cost_eq (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMhat1 : Mhat 1 = 0)
    (hstep : ∀ t : ℕ, 1 ≤ t → Mhat (t + 1) = rlsUnconstrainedStep n p r rOff_i γ ε t (Mhat t))
    {t : ℕ} (ht : 1 ≤ t) (M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    regDiscountedRLSCost n p r rOff_i γ ε t M =
      regDiscountedRLSCost n p r rOff_i γ ε t (Mhat (t + 1)) +
        weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε t) (M - Mhat (t + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  clear ht
  induction k generalizing M with
  | zero =>
    have hcost0 :
        ∀ N : Matrix (Fin n) (Fin (n * p)) ℝ,
          regDiscountedRLSCost n p r rOff_i γ ε 0 N =
            weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε 0) (N - Mhat 1) := by
      intro N
      rw [regDiscountedRLSCost_def, discountedRLSCost_def, rlsGramMatrix_zero,
        weightedFrobeniusNormSq_def, frobeniusNormSq_def, hMhat1, sub_zero,
        Matrix.colWeightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_def,
        Matrix.colWeightedFrobeniusInner_def, Matrix.colWeightedFrobeniusInner_def]
      have hemp : Finset.Icc 1 0 = ∅ := by ext x; simp
      rw [hemp, Finset.sum_empty, zero_add, pow_zero, one_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hsurr :
        ∀ N : Matrix (Fin n) (Fin (n * p)) ℝ,
          regDiscountedRLSCost n p r rOff_i γ ε 1 N =
            weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε 1) (N - Mhat 2) +
              (sqLoss (residualError r rOff_i (1 : ℤ))
                 (matMulVecEuc (Mhat 1) (residualRegressor n p r rOff_i ((1 : ℤ) - 1))) -
               weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε 1) (Mhat 2 - Mhat 1)) := by
      intro N
      have hsucc := regDiscountedRLSCost_succ n p r rOff_i γ ε 0 N
      rw [hcost0 N] at hsucc
      have h1 := rlsOneStep_surrogate_eq n p r rOff_i hε hγ (le_rfl : 1 ≤ 1) (Mhat 1) N
      rw [← hstep 1 le_rfl] at h1
      simpa using hsucc.trans h1
    have hM2 := hsurr (Mhat 2)
    rw [sub_self, weightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_zero,
      zero_add] at hM2
    linarith [hsurr M]
  | succ k ih =>
    have hstep_k : Mhat (k + 3) = rlsUnconstrainedStep n p r rOff_i γ ε (k + 2) (Mhat (k + 2)) :=
      hstep (k + 2) (by omega)
    have hsurr :
        ∀ N : Matrix (Fin n) (Fin (n * p)) ℝ,
          regDiscountedRLSCost n p r rOff_i γ ε (k + 2) N =
            weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε (k + 2)) (N - Mhat (k + 3)) +
              (γ * regDiscountedRLSCost n p r rOff_i γ ε (k + 1) (Mhat (k + 2)) +
               (sqLoss (residualError r rOff_i ((k + 2 : ℕ) : ℤ))
                  (matMulVecEuc (Mhat (k + 2))
                    (residualRegressor n p r rOff_i (((k + 2 : ℕ) : ℤ) - 1))) -
                weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε (k + 2))
                  (Mhat (k + 3) - Mhat (k + 2)))) := by
      intro N
      rw [regDiscountedRLSCost_succ, ih N]
      have h1 := rlsOneStep_surrogate_eq n p r rOff_i hε hγ (by omega : 1 ≤ k + 2) (Mhat (k + 2)) N
      rw [← hstep_k] at h1
      have h12 : k + 1 + 1 = k + 2 := rfl
      have h21 : k + 2 - 1 = k + 1 := by omega
      simp only [Nat.succ_eq_add_one, h12, h21] at h1 ⊢
      linarith
    have hM3 := hsurr (Mhat (k + 3))
    rw [sub_self, weightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_zero,
      zero_add] at hM3
    linarith [hsurr M]

/-! ### Residual Regressor, Prediction, and Squared-Loss Bounds -/

/-- Squared Euclidean norm of the stacked residual regressor `z_s` is at most `p * D_r ^ 2`
whenever its `p` residual blocks are bounded by `D_r ≥ 0`. -/
theorem norm_sq_residualRegressor_le (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {Dr : ℝ} (hDr : 0 ≤ Dr) (s : ℤ)
    (hres : ∀ j : Fin p,
      ‖r (s - ((p - 1 - j.1 : ℕ) : ℤ)) - rOff_i (s - ((p - 1 - j.1 : ℕ) : ℤ))‖ ≤ Dr) :
    ‖residualRegressor n p r rOff_i s‖ ^ 2 ≤ (p : ℝ) * Dr ^ 2 := by
  rw [residualRegressor_def]
  refine norm_sq_stackPast_le n p hDr s fun j ↦ ?_
  rw [residualError_def]
  exact hres j

/-- Euclidean norm of the one-step residual prediction `ê_t = M̂_t z_{t-1}` is bounded by
`√p * D * D_r` when `M̂_t ∈ 𝒮` and `‖z_{t-1}‖^2 ≤ p * D_r ^ 2`. -/
theorem norm_rlsResidualPred_le (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) {D Dr : ℝ}
    (hDr : 0 ≤ Dr) (t : ℕ) (hM : Mhat t ∈ predictorConstraintSet n p D)
    (hreg : ‖residualRegressor n p r rOff_i ((t : ℤ) - 1)‖ ^ 2 ≤ (p : ℝ) * Dr ^ 2) :
    ‖rlsResidualPred n p r rOff_i Mhat t‖ ≤ Real.sqrt p * D * Dr := by
  rw [rlsResidualPred_def]
  rw [mem_predictorConstraintSet_iff] at hM
  have hz : ‖residualRegressor n p r rOff_i ((t : ℤ) - 1)‖ ≤ Real.sqrt p * Dr := by
    calc ‖residualRegressor n p r rOff_i ((t : ℤ) - 1)‖
        ≤ Real.sqrt ((p : ℝ) * Dr ^ 2) := Real.le_sqrt_of_sq_le hreg
      _ = Real.sqrt p * Real.sqrt (Dr ^ 2) := Real.sqrt_mul (Nat.cast_nonneg p) _
      _ = Real.sqrt p * Dr := by rw [Real.sqrt_sq hDr]
  calc ‖matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t : ℤ) - 1))‖
      ≤ spectralNorm (Mhat t) * ‖residualRegressor n p r rOff_i ((t : ℤ) - 1)‖ :=
        norm_matMulVecEuc_le _ _
    _ ≤ D * (Real.sqrt p * Dr) :=
        mul_le_mul hM hz (norm_nonneg _) (le_trans (spectralNorm_nonneg _) hM)
    _ = Real.sqrt p * D * Dr := by ring

/-- Squared prediction loss of an augmented expert is at most `2 * (D_r ^ 2 + p * D ^ 2 * D_r ^ 2)`
when `M̂_t ∈ 𝒮`, `‖r_t - r̂^{off}_{t,i}‖ ≤ D_r`, and `‖z_{t-1}‖^2 ≤ p * D_r ^ 2`. -/
theorem sqLoss_orlExpertPred_le (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) {D Dr : ℝ}
    (hDr : 0 ≤ Dr) (t : ℕ) (hM : Mhat t ∈ predictorConstraintSet n p D)
    (he : ‖r (t : ℤ) - rOff_i (t : ℤ)‖ ≤ Dr)
    (hreg : ‖residualRegressor n p r rOff_i ((t : ℤ) - 1)‖ ^ 2 ≤ (p : ℝ) * Dr ^ 2) :
    sqLoss (r (t : ℤ)) (orlExpertPred n p r rOff_i Mhat t) ≤
      2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) := by
  rw [sqLoss_def, orlExpertPred_def]
  have hsub :
      r (t : ℤ) - (rlsResidualPred n p r rOff_i Mhat t + rOff_i (t : ℤ)) =
        (r (t : ℤ) - rOff_i (t : ℤ)) - rlsResidualPred n p r rOff_i Mhat t := by abel
  have hpred := norm_rlsResidualPred_le n p r rOff_i Mhat hDr t hM hreg
  have hnorm :
      ‖r (t : ℤ) - (rlsResidualPred n p r rOff_i Mhat t + rOff_i (t : ℤ))‖ ≤
        Dr + Real.sqrt p * D * Dr := by
    rw [hsub]; exact (norm_sub_le _ _).trans (add_le_add he hpred)
  have h0 : 0 ≤ ‖r (t : ℤ) - (rlsResidualPred n p r rOff_i Mhat t + rOff_i (t : ℤ))‖ :=
    norm_nonneg _
  have hp : (Real.sqrt p * D * Dr) ^ 2 = (p : ℝ) * D ^ 2 * Dr ^ 2 := by
    calc (Real.sqrt p * D * Dr) ^ 2 = Real.sqrt p ^ 2 * D ^ 2 * Dr ^ 2 := by ring
      _ = (p : ℝ) * D ^ 2 * Dr ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  nlinarith [sq_nonneg (Dr - Real.sqrt p * D * Dr)]

/-! ### Single-Expert Discounted Projected RLS Dynamic Regret Bound -/

private lemma rlsGramMatrix_eq_discountedGramSeq (n p : ℕ)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) (γ ε : ℝ) (t : ℕ) :
    rlsGramMatrix n p r rOff_i γ ε t =
      Matrix.discountedGramSeq γ ε
        (fun s ↦ (residualRegressor n p r rOff_i (s : ℤ)).ofLp) t := by
  induction t with
  | zero => rw [rlsGramMatrix_zero, Matrix.discountedGramSeq_zero]
  | succ t ih => rw [rlsGramMatrix_succ, Matrix.discountedGramSeq_succ, ih]

private lemma rlsGramMatrix_quad_le (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε B2 : ℝ} (hε : 0 < ε) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hB2 : 0 ≤ B2)
    {t : ℕ} (hz : ∀ s < t, dotProduct (residualRegressor n p r rOff_i (s : ℤ)).ofLp
      (residualRegressor n p r rOff_i (s : ℤ)).ofLp ≤ B2)
    (v : Fin (n * p) → ℝ) :
    dotProduct v ((rlsGramMatrix n p r rOff_i γ ε t).mulVec v) ≤
      (ε + B2 / (1 - γ)) * dotProduct v v := by
  have hBsq : Real.sqrt B2 ^ 2 = B2 := Real.sq_sqrt hB2
  rw [rlsGramMatrix_eq_discountedGramSeq]
  simpa only [hBsq] using Matrix.discountedGramSeq_quad_le (B := Real.sqrt B2)
    hε hγ0 hγ1 (fun s hs ↦ by simpa only [hBsq] using hz s hs) v

private lemma rlsGramMatrix_elliptic_potential_le (n p : ℕ)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) {γ ε B2 : ℝ}
    (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB2 : 0 ≤ B2) {T : ℕ}
    (hz : ∀ s < T, dotProduct (residualRegressor n p r rOff_i (s : ℤ)).ofLp
      (residualRegressor n p r rOff_i (s : ℤ)).ofLp ≤ B2) :
    ∑ s ∈ Finset.range T,
      dotProduct (residualRegressor n p r rOff_i (s : ℤ)).ofLp
        ((rlsGramMatrix n p r rOff_i γ ε (s + 1))⁻¹.mulVec
          (residualRegressor n p r rOff_i (s : ℤ)).ofLp) ≤
      ((n * p : ℕ) : ℝ) * Real.log (1 + B2 / (ε * (1 - γ))) -
        ((n * p : ℕ) : ℝ) * (T : ℝ) * Real.log γ := by
  have hBsq : Real.sqrt B2 ^ 2 = B2 := Real.sq_sqrt hB2
  have h := Matrix.elliptic_potential_discountedGramSeq_le (B := Real.sqrt B2)
    hε hγ0 hγ1 (fun s hs ↦ by simpa only [hBsq] using hz s hs)
  simp_rw [rlsGramMatrix_eq_discountedGramSeq]
  simpa only [Fintype.card_fin, hBsq] using h

private lemma rls_oneStep_regret_le (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε D : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMhat : IsRLSIterateSeq n p r rOff_i γ ε D Mhat)
    {Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    {t : ℕ} (ht : 1 ≤ t) (hMseq_t : Mseq t ∈ predictorConstraintSet n p D) :
    sqLoss (r (t : ℤ)) (orlExpertPred n p r rOff_i Mhat t) -
      sqLoss (r (t : ℤ)) (comparatorPred n p r rOff_i Mseq t) ≤
        γ * weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε (t - 1)) (Mseq t - Mhat t) -
        weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε t) (Mseq t - Mhat (t + 1)) +
        sqLoss (residualError r rOff_i (t : ℤ))
          (matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t : ℤ) - 1))) *
          dotProduct (residualRegressor n p r rOff_i ((t : ℤ) - 1)).ofLp
            ((rlsGramMatrix n p r rOff_i γ ε t)⁻¹.mulVec
              (residualRegressor n p r rOff_i ((t : ℤ) - 1)).ofLp) := by
  set Pprev := rlsGramMatrix n p r rOff_i γ ε (t - 1)
  set Pt := rlsGramMatrix n p r rOff_i γ ε t
  set z := residualRegressor n p r rOff_i ((t : ℤ) - 1)
  set e := residualError r rOff_i (t : ℤ)
  set err := e - matMulVecEuc (Mhat t) z
  set Δ := Matrix.vecMulVec err.ofLp z.ofLp * Pt⁻¹
  set Mstar := rlsUnconstrainedStep n p r rOff_i γ ε t (Mhat t)
  have hMstar : Mstar = Mhat t + Δ := rlsUnconstrainedStep_def n p r rOff_i γ ε t (Mhat t)
  have hPt_pos : Pt.PosDef := rlsGramMatrix_posDef n p r rOff_i hε hγ t
  have hPt_symm : Pt.IsSymm := hPt_pos.isHermitian.eq
  have hPt_det : IsUnit Pt.det := isUnit_iff_ne_zero.mpr hPt_pos.det_pos.ne'
  have hPt_rec : Pt = γ • Pprev + Matrix.vecMulVec z.ofLp z.ofLp :=
    rlsGramMatrix_step r rOff_i γ ε ht
  have hloss_mhat :
      sqLoss (r (t : ℤ)) (orlExpertPred n p r rOff_i Mhat t) =
        sqLoss e (matMulVecEuc (Mhat t) z) := by
    rw [sqLoss_def, sqLoss_def, orlExpertPred_def, rlsResidualPred_def]
    congr 1; dsimp [e, z]; rw [residualError_def]; abel_nf
  have hloss_mseq :
      sqLoss (r (t : ℤ)) (comparatorPred n p r rOff_i Mseq t) =
        sqLoss e (matMulVecEuc (Mseq t) z) := by
    rw [sqLoss_def, sqLoss_def, comparatorPred_def]
    congr 1; dsimp [e, z]; rw [residualError_def]; abel_nf
  have hloss_diff :
      sqLoss e (matMulVecEuc (Mhat t) z) - sqLoss e (matMulVecEuc (Mseq t) z) =
        2 * Matrix.colWeightedFrobeniusInner Pt (Mseq t - Mhat t) Δ -
          Matrix.colWeightedFrobeniusNormSq (Matrix.vecMulVec z.ofLp z.ofLp) (Mseq t - Mhat t) := by
    have hdiff : e - matMulVecEuc (Mseq t) z = err - matMulVecEuc (Mseq t - Mhat t) z := by
      rw [matMulVecEuc_sub_left]; dsimp [err]; abel
    have hcross :
        ∑ i : Fin n, err.ofLp i * (matMulVecEuc (Mseq t - Mhat t) z).ofLp i =
          Matrix.colWeightedFrobeniusInner Pt (Mseq t - Mhat t) Δ := by
      have h1 := Matrix.colWeightedFrobeniusInner_vecMulVec_inv hPt_symm hPt_det (Mseq t - Mhat t)
        err.ofLp z.ofLp
      calc ∑ i : Fin n, err.ofLp i * (matMulVecEuc (Mseq t - Mhat t) z).ofLp i
          = ∑ i : Fin n, err.ofLp i * (Mseq t - Mhat t).mulVec z.ofLp i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [matMulVecEuc_apply]
        _ = Matrix.colWeightedFrobeniusInner Pt (Mseq t - Mhat t) Δ := h1.symm
    have hrank1 :
        ‖matMulVecEuc (Mseq t - Mhat t) z‖ ^ 2 =
          Matrix.colWeightedFrobeniusNormSq (Matrix.vecMulVec z.ofLp z.ofLp) (Mseq t - Mhat t) := by
      rw [Matrix.colWeightedFrobeniusNormSq_vecMulVec, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [matMulVecEuc_apply, Real.norm_eq_abs, sq_abs]
    conv_lhs => rhs; rw [sqLoss_def, hdiff, norm_sub_sq_eq_sum]
    rw [sqLoss_def, hcross, hrank1]
    ring
  rw [isRLSIterateSeq_iff] at hMhat
  have hproj := hMhat.2 t ht
  rw [isWeightedFrobeniusProj_iff] at hproj
  have hproj_min :
      ∀ M ∈ predictorConstraintSet n p D,
        Matrix.colWeightedFrobeniusNormSq Pt (Mhat (t + 1) - Mstar) ≤
          Matrix.colWeightedFrobeniusNormSq Pt (M - Mstar) := by
    intro M hM
    have hle := hproj.2 M hM
    rwa [weightedFrobeniusNormSq_def, weightedFrobeniusNormSq_def] at hle
  have hpyth := Matrix.colWeightedFrobeniusNormSq_sub_le_of_isMinOn hPt_pos
    (convex_predictorConstraintSet n p D) hproj.1 Mstar hproj_min hMseq_t
  have hproj_nonneg : 0 ≤ Matrix.colWeightedFrobeniusNormSq Pt (Mhat (t + 1) - Mstar) :=
    Matrix.colWeightedFrobeniusNormSq_nonneg hPt_pos.posSemidef _
  have hproj_le :
      weightedFrobeniusNormSq Pt (Mseq t - Mhat (t + 1)) ≤
        weightedFrobeniusNormSq Pt (Mseq t - Mstar) := by
    rw [weightedFrobeniusNormSq_def, weightedFrobeniusNormSq_def]; linarith
  have hstar_expand :
      weightedFrobeniusNormSq Pt (Mseq t - Mstar) =
        weightedFrobeniusNormSq Pt (Mseq t - Mhat t) -
          2 * Matrix.colWeightedFrobeniusInner Pt (Mseq t - Mhat t) Δ +
          weightedFrobeniusNormSq Pt Δ := by
    have hsub : Mseq t - Mstar = (Mseq t - Mhat t) + (-Δ) := by rw [hMstar]; abel
    rw [weightedFrobeniusNormSq_def, hsub, Matrix.colWeightedFrobeniusNormSq_add hPt_symm,
      Matrix.colWeightedFrobeniusInner_neg_right, Matrix.colWeightedFrobeniusNormSq_neg,
      ← weightedFrobeniusNormSq_def, ← weightedFrobeniusNormSq_def]
    ring
  have hPt_split :
      weightedFrobeniusNormSq Pt (Mseq t - Mhat t) =
        γ * weightedFrobeniusNormSq Pprev (Mseq t - Mhat t) +
          Matrix.colWeightedFrobeniusNormSq (Matrix.vecMulVec z.ofLp z.ofLp) (Mseq t - Mhat t) := by
    rw [weightedFrobeniusNormSq_def, hPt_rec, Matrix.colWeightedFrobeniusNormSq_add_smul,
      ← weightedFrobeniusNormSq_def]
  have hΔ_sq :
      weightedFrobeniusNormSq Pt Δ =
        sqLoss e (matMulVecEuc (Mhat t) z) * dotProduct z.ofLp (Pt⁻¹.mulVec z.ofLp) := by
    rw [weightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_def,
      Matrix.colWeightedFrobeniusInner_vecMulVec_inv hPt_symm hPt_det Δ err.ofLp z.ofLp]
    have hΔz : Δ.mulVec z.ofLp = dotProduct z.ofLp (Pt⁻¹.mulVec z.ofLp) • err.ofLp := by
      dsimp [Δ]; rw [← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    rw [hΔz]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ i : Fin n, err.ofLp i * (dotProduct z.ofLp (Pt⁻¹.mulVec z.ofLp) * err.ofLp i)
        = (∑ i : Fin n, err.ofLp i ^ 2) * dotProduct z.ofLp (Pt⁻¹.mulVec z.ofLp) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = sqLoss e (matMulVecEuc (Mhat t) z) * dotProduct z.ofLp (Pt⁻¹.mulVec z.ofLp) := by
          rw [sqLoss_def, EuclideanSpace.norm_sq_eq]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by simp [err, Real.norm_eq_abs, sq]
  rw [hloss_mhat, hloss_mseq]
  linarith

private lemma rls_comparator_drift_le (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε D Dr : ℝ} (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {Mhat Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ} {t : ℕ}
    (hMhat_t1 : Mhat (t + 1) ∈ predictorConstraintSet n p D)
    (hMseq_t : Mseq t ∈ predictorConstraintSet n p D)
    (hMseq_t1 : Mseq (t + 1) ∈ predictorConstraintSet n p D)
    (hz : ∀ s < t, dotProduct (residualRegressor n p r rOff_i (s : ℤ)).ofLp
      (residualRegressor n p r rOff_i (s : ℤ)).ofLp ≤ (p : ℝ) * Dr ^ 2) :
    γ * weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε t)
      (Mseq (t + 1) - Mhat (t + 1)) -
      weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε t) (Mseq t - Mhat (t + 1)) ≤
        4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
          frobeniusNorm (Mseq (t + 1) - Mseq t) := by
  set Pt := rlsGramMatrix n p r rOff_i γ ε t
  set A := Mseq (t + 1) - Mhat (t + 1)
  set B := Mseq t - Mhat (t + 1)
  set C := ε + (p : ℝ) * Dr ^ 2 / (1 - γ)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hC_nonneg : 0 ≤ C := by
    have : 0 ≤ (p : ℝ) * Dr ^ 2 / (1 - γ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg Dr)) h1γ.le
    linarith
  have hPt_pos : Pt.PosDef := rlsGramMatrix_posDef n p r rOff_i hε hγ0 t
  have hPt_symm : Pt.IsSymm := hPt_pos.isHermitian.eq
  have hA_nonneg : 0 ≤ weightedFrobeniusNormSq Pt A := by
    rw [weightedFrobeniusNormSq_def]
    exact Matrix.colWeightedFrobeniusNormSq_nonneg hPt_pos.posSemidef A
  have hγ_drop :
      γ * weightedFrobeniusNormSq Pt A - weightedFrobeniusNormSq Pt B ≤
        weightedFrobeniusNormSq Pt A - weightedFrobeniusNormSq Pt B := by nlinarith
  have hpol :
      weightedFrobeniusNormSq Pt A - weightedFrobeniusNormSq Pt B =
        Matrix.colWeightedFrobeniusInner Pt (A - B) (A + B) := by
    rw [weightedFrobeniusNormSq_def, weightedFrobeniusNormSq_def,
      Matrix.colWeightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_def]
    calc Matrix.colWeightedFrobeniusInner Pt A A - Matrix.colWeightedFrobeniusInner Pt B B
        = (Matrix.colWeightedFrobeniusInner Pt A A + Matrix.colWeightedFrobeniusInner Pt A B) -
            (Matrix.colWeightedFrobeniusInner Pt B A +
              Matrix.colWeightedFrobeniusInner Pt B B) := by
            rw [Matrix.colWeightedFrobeniusInner_symm hPt_symm B A]; ring
      _ = Matrix.colWeightedFrobeniusInner Pt A (A + B) -
            Matrix.colWeightedFrobeniusInner Pt B (A + B) := by
            rw [Matrix.colWeightedFrobeniusInner_add_right,
              Matrix.colWeightedFrobeniusInner_add_right]
      _ = Matrix.colWeightedFrobeniusInner Pt (A - B) (A + B) :=
            (Matrix.colWeightedFrobeniusInner_sub_left Pt A B (A + B)).symm
  have hcs :
      Matrix.colWeightedFrobeniusInner Pt (A - B) (A + B) ≤
        Matrix.colWeightedFrobeniusNorm Pt (A - B) * Matrix.colWeightedFrobeniusNorm Pt (A + B) :=
    (le_abs_self _).trans (Matrix.colWeightedFrobeniusInner_le_cauchySchwarz hPt_pos.posSemidef _ _)
  have hquad : ∀ v : Fin (n * p) → ℝ, dotProduct v (Pt.mulVec v) ≤ C * dotProduct v v :=
    rlsGramMatrix_quad_le n p r rOff_i hε hγ0.le hγ1
      (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg Dr)) hz
  have hnorm_le : ∀ X : Matrix (Fin n) (Fin (n * p)) ℝ,
      Matrix.colWeightedFrobeniusNorm Pt X ≤ Real.sqrt C * frobeniusNorm X := by
    intro X
    rw [Matrix.colWeightedFrobeniusNorm_def, frobeniusNorm_def, Matrix.colWeightedFrobeniusNorm_def,
      ← Real.sqrt_mul hC_nonneg]
    exact Real.sqrt_le_sqrt (Matrix.colWeightedFrobeniusNormSq_le_of_quad_le hquad X)
  have hAB_sub : A - B = Mseq (t + 1) - Mseq t := by dsimp [A, B]; abel
  have hAB_add_norm : frobeniusNorm (A + B) ≤ 4 * Real.sqrt n * D := by
    have hA_le := frobeniusNorm_sub_le_of_mem_predictorConstraintSet hMseq_t1 hMhat_t1
    have hB_le := frobeniusNorm_sub_le_of_mem_predictorConstraintSet hMseq_t hMhat_t1
    calc frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := frobeniusNorm_add_le A B
      _ ≤ 2 * Real.sqrt n * D + 2 * Real.sqrt n * D := add_le_add hA_le hB_le
      _ = 4 * Real.sqrt n * D := by ring
  have h1 : Matrix.colWeightedFrobeniusNorm Pt (A - B) ≤
      Real.sqrt C * frobeniusNorm (Mseq (t + 1) - Mseq t) := by
    rw [hAB_sub]; exact hnorm_le _
  have h2 : Matrix.colWeightedFrobeniusNorm Pt (A + B) ≤ Real.sqrt C * (4 * Real.sqrt n * D) :=
    (hnorm_le (A + B)).trans (mul_le_mul_of_nonneg_left hAB_add_norm (Real.sqrt_nonneg C))
  have hprod :
      Matrix.colWeightedFrobeniusNorm Pt (A - B) * Matrix.colWeightedFrobeniusNorm Pt (A + B) ≤
        4 * Real.sqrt n * D * C * frobeniusNorm (Mseq (t + 1) - Mseq t) := by
    have h2_nonneg : 0 ≤ Matrix.colWeightedFrobeniusNorm Pt (A + B) :=
      Matrix.colWeightedFrobeniusNorm_nonneg _ _
    have h1_rhs : 0 ≤ Real.sqrt C * frobeniusNorm (Mseq (t + 1) - Mseq t) :=
      mul_nonneg (Real.sqrt_nonneg C) (frobeniusNorm_nonneg _)
    calc Matrix.colWeightedFrobeniusNorm Pt (A - B) * Matrix.colWeightedFrobeniusNorm Pt (A + B)
        ≤ (Real.sqrt C * frobeniusNorm (Mseq (t + 1) - Mseq t)) *
            (Real.sqrt C * (4 * Real.sqrt n * D)) := mul_le_mul h1 h2 h2_nonneg h1_rhs
      _ = 4 * Real.sqrt n * D * (Real.sqrt C ^ 2) * frobeniusNorm (Mseq (t + 1) - Mseq t) := by
          ring
      _ = 4 * Real.sqrt n * D * C * frobeniusNorm (Mseq (t + 1) - Mseq t) := by
          rw [Real.sq_sqrt hC_nonneg]
  linarith

/-- **Single-expert discounted projected RLS dynamic regret bound** (`Appendix A`, `eq:rls_dr`):
for `0 < ε`, `0 < γ < 1`, `0 ≤ D`, bounded residuals `D_r > 0`, any projected RLS iterate sequence
`Mhat` of `Algorithm 1`, and any admissible comparator sequence `Mseq` with Frobenius path length
at most `V_T`, the cumulative loss difference `ℒ_{T,i} - ℒ_T(M_{1:T,i})` satisfies the explicit
finite-sample bound in terms of `ε`, `γ`, `D`, `D_r`, `V_T`, `n`, `p`, and `T`. -/
theorem rls_dynamic_regret_bound (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε D Dr VT : ℝ} (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hD : 0 ≤ D) (hDr : 0 < Dr) (T : ℕ)
    (hres : ∀ s : ℤ, -((p : ℤ) - 1) ≤ s → s ≤ (T : ℤ) → ‖r s - rOff_i s‖ ≤ Dr)
    {Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMhat : IsRLSIterateSeq n p r rOff_i γ ε D Mhat)
    {Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMseq : IsAdmissibleComparator n p D VT T Mseq) :
    cumulativeLoss (fun t ↦ r (t : ℤ)) (orlExpertPred n p r rOff_i Mhat) T -
      comparatorCumulativeLoss n p r rOff_i Mseq T ≤
        4 * γ * ε * (n : ℝ) * D ^ 2 +
        4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) * VT +
        2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
          (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) + ((1 - γ) / γ) * (T : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [isAdmissibleComparator_iff] at hMseq
  have hVT_nonneg : 0 ≤ VT := by
    have hpath : 0 ≤ pathLength Mseq T := by
      rw [pathLength_def]; exact Finset.sum_nonneg fun t _ ↦ frobeniusNorm_nonneg _
    exact hpath.trans hMseq.2
  have hlog_nonneg : 0 ≤ Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) := by
    apply Real.log_nonneg
    have : 0 ≤ (p : ℝ) * Dr ^ 2 / (ε * (1 - γ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg Dr)) (mul_pos hε h1γ).le
    linarith
  cases T with
  | zero =>
    rw [comparatorCumulativeLoss_def, cumulativeLoss_def, cumulativeLoss_def]
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, sub_self,
      Nat.cast_zero, mul_zero, add_zero]
    have hc : 0 ≤ ε + (p : ℝ) * Dr ^ 2 / (1 - γ) := by
      have : 0 ≤ (p : ℝ) * Dr ^ 2 / (1 - γ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg Dr)) h1γ.le
      linarith
    positivity
  | succ T =>
    have hreg_s : ∀ s < T + 1,
        dotProduct (residualRegressor n p r rOff_i (s : ℤ)).ofLp
          (residualRegressor n p r rOff_i (s : ℤ)).ofLp ≤ (p : ℝ) * Dr ^ 2 := by
      intro s hs
      rw [dotProduct_ofLp_self]
      refine norm_sq_residualRegressor_le n p r rOff_i hDr.le (s : ℤ) fun j ↦ ?_
      exact hres _ (by omega) (by omega)
    have hMhat_mem : ∀ t ∈ Finset.Icc 1 (T + 1), Mhat t ∈ predictorConstraintSet n p D := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      rw [isRLSIterateSeq_iff] at hMhat
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      cases k with
      | zero => exact hMhat.1
      | succ k =>
        have hp := hMhat.2 (k + 1) (by omega)
        rw [isWeightedFrobeniusProj_iff] at hp
        exact hp.1
    rw [comparatorCumulativeLoss_def, cumulativeLoss_def, cumulativeLoss_def,
      ← Finset.sum_sub_distrib]
    set W : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ → ℝ :=
      fun t X ↦ weightedFrobeniusNormSq (rlsGramMatrix n p r rOff_i γ ε t) X
    set lev : ℕ → ℝ :=
      fun t ↦
        dotProduct (residualRegressor n p r rOff_i ((t : ℤ) - 1)).ofLp
          ((rlsGramMatrix n p r rOff_i γ ε t)⁻¹.mulVec
            (residualRegressor n p r rOff_i ((t : ℤ) - 1)).ofLp)
    have hsum_step :
        ∑ t ∈ Finset.Icc 1 (T + 1),
          (sqLoss (r (t : ℤ)) (orlExpertPred n p r rOff_i Mhat t) -
            sqLoss (r (t : ℤ)) (comparatorPred n p r rOff_i Mseq t)) ≤
        (∑ t ∈ Finset.Icc 1 (T + 1),
          (γ * W (t - 1) (Mseq t - Mhat t) - W t (Mseq t - Mhat (t + 1)))) +
        ∑ t ∈ Finset.Icc 1 (T + 1),
          sqLoss (residualError r rOff_i (t : ℤ))
            (matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t : ℤ) - 1))) * lev t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      exact rls_oneStep_regret_le n p r rOff_i hε hγ0 hMhat ht.1
        (hMseq.1 t (Finset.mem_Icc.mpr ht))
    have htele :
        ∑ t ∈ Finset.Icc 1 (T + 1),
          (γ * W (t - 1) (Mseq t - Mhat t) - W t (Mseq t - Mhat (t + 1))) ≤
        γ * W 0 (Mseq 1 - Mhat 1) +
          ∑ t ∈ Finset.Icc 1 T,
            (γ * W t (Mseq (t + 1) - Mhat (t + 1)) - W t (Mseq t - Mhat (t + 1))) := by
      rw [Finset.sum_sub_distrib]
      have hIcc_left : Finset.Icc 1 (T + 1) = insert 1 (Finset.Icc 2 (T + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_left : (1 : ℕ) ∉ Finset.Icc 2 (T + 1) := by simp
      have hshift :
          ∑ t ∈ Finset.Icc 2 (T + 1), γ * W (t - 1) (Mseq t - Mhat t) =
            ∑ t ∈ Finset.Icc 1 T, γ * W t (Mseq (t + 1) - Mhat (t + 1)) := by
        refine Finset.sum_nbij' (fun t ↦ t - 1) (fun t ↦ t + 1) ?_ ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
        · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
        · intro t ht; rw [Finset.mem_Icc] at ht; omega
        · intro t _; omega
        · intro t ht
          rw [Finset.mem_Icc] at ht
          have ht1 : t - 1 + 1 = t := by omega
          rw [ht1]
      have hIcc_right : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_right : T + 1 ∉ Finset.Icc 1 T := by simp
      conv_lhs => arg 1; rw [hIcc_left, Finset.sum_insert hnot_left, hshift]
      conv_lhs => arg 2; rw [hIcc_right, Finset.sum_insert hnot_right]
      rw [Finset.sum_sub_distrib]
      have hlast_nonneg : 0 ≤ W (T + 1) (Mseq (T + 1) - Mhat (T + 2)) := by
        dsimp [W]; rw [weightedFrobeniusNormSq_def]
        exact Matrix.colWeightedFrobeniusNormSq_nonneg
          (rlsGramMatrix_posDef n p r rOff_i hε hγ0 (T + 1)).posSemidef _
      linarith
    have hinit : γ * W 0 (Mseq 1 - Mhat 1) ≤ 4 * γ * ε * (n : ℝ) * D ^ 2 := by
      have hW0 : W 0 (Mseq 1 - Mhat 1) = ε * frobeniusNormSq (Mseq 1 - Mhat 1) := by
        dsimp [W]
        rw [weightedFrobeniusNormSq_def, rlsGramMatrix_zero, frobeniusNormSq_def,
          Matrix.colWeightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_def,
          Matrix.colWeightedFrobeniusInner_def, Matrix.colWeightedFrobeniusInner_def]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hdiff_norm : frobeniusNorm (Mseq 1 - Mhat 1) ≤ 2 * Real.sqrt n * D :=
        frobeniusNorm_sub_le_of_mem_predictorConstraintSet
          (hMseq.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
          (hMhat_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      have hdiff_sq : frobeniusNormSq (Mseq 1 - Mhat 1) ≤ 4 * (n : ℝ) * D ^ 2 := by
        rw [← frobeniusNorm_sq]
        have h0 : 0 ≤ frobeniusNorm (Mseq 1 - Mhat 1) := frobeniusNorm_nonneg _
        calc frobeniusNorm (Mseq 1 - Mhat 1) ^ 2 ≤ (2 * Real.sqrt n * D) ^ 2 := by nlinarith
          _ = 4 * Real.sqrt n ^ 2 * D ^ 2 := by ring
          _ = 4 * (n : ℝ) * D ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [hW0]
      have hγε : 0 ≤ γ * ε := mul_nonneg hγ0.le hε.le
      nlinarith
    have hdrift :
        ∑ t ∈ Finset.Icc 1 T,
          (γ * W t (Mseq (t + 1) - Mhat (t + 1)) - W t (Mseq t - Mhat (t + 1))) ≤
        4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) * VT := by
      set Cd := 4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ))
      have hCd_nonneg : 0 ≤ Cd := by
        have : 0 ≤ ε + (p : ℝ) * Dr ^ 2 / (1 - γ) := by
          have : 0 ≤ (p : ℝ) * Dr ^ 2 / (1 - γ) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg Dr)) h1γ.le
          linarith
        positivity
      calc ∑ t ∈ Finset.Icc 1 T,
            (γ * W t (Mseq (t + 1) - Mhat (t + 1)) - W t (Mseq t - Mhat (t + 1)))
          ≤ ∑ t ∈ Finset.Icc 1 T, Cd * frobeniusNorm (Mseq (t + 1) - Mseq t) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [Finset.mem_Icc] at ht
            rw [isRLSIterateSeq_iff] at hMhat
            have hp := hMhat.2 t ht.1
            rw [isWeightedFrobeniusProj_iff] at hp
            exact rls_comparator_drift_le n p r rOff_i hε hγ0 hγ1 hp.1
              (hMseq.1 t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩))
              (hMseq.1 (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              (fun s hs ↦ hreg_s s (by omega))
        _ = Cd * pathLength Mseq (T + 1) := by
            rw [pathLength_def, Nat.add_sub_cancel, Finset.mul_sum]
        _ ≤ Cd * VT := mul_le_mul_of_nonneg_left hMseq.2 hCd_nonneg
    have hpot :
        ∑ t ∈ Finset.Icc 1 (T + 1),
          sqLoss (residualError r rOff_i (t : ℤ))
            (matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t : ℤ) - 1))) * lev t ≤
        2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
          (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) +
            ((1 - γ) / γ) * ((T + 1 : ℕ) : ℝ)) := by
      set Lmax := 2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2)
      have hLmax_nonneg : 0 ≤ Lmax := by positivity
      have hlev_nonneg : ∀ t ∈ Finset.Icc 1 (T + 1), 0 ≤ lev t := by
        intro t _; dsimp [lev]
        exact (rlsGramMatrix_posDef n p r rOff_i hε hγ0 t).inv.posSemidef.dotProduct_mulVec_nonneg _
      have hloss_le : ∀ t ∈ Finset.Icc 1 (T + 1),
          sqLoss (residualError r rOff_i (t : ℤ))
            (matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t : ℤ) - 1))) ≤ Lmax := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        have heq :
            sqLoss (residualError r rOff_i (t : ℤ))
              (matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t : ℤ) - 1))) =
            sqLoss (r (t : ℤ)) (orlExpertPred n p r rOff_i Mhat t) := by
          rw [sqLoss_def, sqLoss_def, orlExpertPred_def, rlsResidualPred_def, residualError_def]
          congr 1; abel_nf
        rw [heq]
        refine sqLoss_orlExpertPred_le n p r rOff_i Mhat hDr.le t
          (hMhat_mem t (Finset.mem_Icc.mpr ht)) (hres (t : ℤ) (by omega) (by omega)) ?_
        have hs := hreg_s (t - 1) (by omega)
        have hcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
        rwa [dotProduct_ofLp_self, hcast] at hs
      have hsum_lev :
          ∑ t ∈ Finset.Icc 1 (T + 1), lev t =
            ∑ s ∈ Finset.range (T + 1),
              dotProduct (residualRegressor n p r rOff_i (s : ℤ)).ofLp
                ((rlsGramMatrix n p r rOff_i γ ε (s + 1))⁻¹.mulVec
                  (residualRegressor n p r rOff_i (s : ℤ)).ofLp) := by
        refine Finset.sum_nbij' (fun t ↦ t - 1) (fun s ↦ s + 1) ?_ ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
        · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
        · intro t ht; rw [Finset.mem_Icc] at ht; omega
        · intro s _; omega
        · intro t ht
          rw [Finset.mem_Icc] at ht
          have ht1 : t - 1 + 1 = t := by omega
          have hcast : ((t : ℤ) - 1) = ((t - 1 : ℕ) : ℤ) := by omega
          dsimp [lev]; rw [hcast, ht1]
      have hellip := rlsGramMatrix_elliptic_potential_le n p r rOff_i hε hγ0 hγ1
        (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg Dr)) hreg_s
      rw [← hsum_lev] at hellip
      have hlogγ : -Real.log γ ≤ (1 - γ) / γ := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hγ0)
        rw [Real.log_inv] at h1
        have hdiv : γ⁻¹ - 1 = (1 - γ) / γ := by field_simp [hγ0.ne']
        linarith
      have hnpT : 0 ≤ ((n * p : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) := by positivity
      have hinner :
          ((n * p : ℕ) : ℝ) * Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) -
            ((n * p : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) * Real.log γ ≤
          ((n * p : ℕ) : ℝ) *
            (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) +
              ((1 - γ) / γ) * ((T + 1 : ℕ) : ℝ)) := by nlinarith
      calc ∑ t ∈ Finset.Icc 1 (T + 1),
            sqLoss (residualError r rOff_i (t : ℤ))
              (matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t : ℤ) - 1))) * lev t
          ≤ ∑ t ∈ Finset.Icc 1 (T + 1), Lmax * lev t :=
            Finset.sum_le_sum fun t ht ↦
              mul_le_mul_of_nonneg_right (hloss_le t ht) (hlev_nonneg t ht)
        _ = Lmax * ∑ t ∈ Finset.Icc 1 (T + 1), lev t := (Finset.mul_sum ..).symm
        _ ≤ Lmax * (((n * p : ℕ) : ℝ) * Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) -
              ((n * p : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) * Real.log γ) :=
            mul_le_mul_of_nonneg_left hellip hLmax_nonneg
        _ ≤ Lmax * (((n * p : ℕ) : ℝ) *
              (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) +
                ((1 - γ) / γ) * ((T + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner hLmax_nonneg
        _ = Lmax * ((n * p : ℕ) : ℝ) *
              (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) +
                ((1 - γ) / γ) * ((T + 1 : ℕ) : ℝ)) := by ring
    linarith

end Papers.arxiv_2409_04069

end
