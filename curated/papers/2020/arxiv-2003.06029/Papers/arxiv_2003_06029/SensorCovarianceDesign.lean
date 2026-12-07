module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya, "Eigen
   Value Analysis in Lower Bounding Uncertainty of Kalman Filter Estimates", arXiv:2003.06029
   (v1), https://arxiv.org/abs/2003.06029. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_06029.UareLowerBound
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

/-!
# Sensor Noise Covariance Design, Feasible Covariance Bounds, and Diagonal Specialization

This module formalizes Sections 6 and 7 of Niladri Das and Raktim Bhattacharya, *Eigen Value
Analysis in Lower Bounding Uncertainty of Kalman Filter Estimates* (`arXiv:2003.06029v1`).

## Main declarations

- `darePhiPrime`, `dareLowerBound₀Prime`, `dareLmiBlock₁₁`, `IsFeasibleNoiseCov`: the LMI
  feasibility region for designing the measurement noise covariance `R` to enforce a prescribed
  lower bound `P_l^f ⪯ P` on the steady-state Kalman filter DARE covariance (Section 6.1).
- `darePhiPrime_le_uarerPhi`, `dareLowerBound₀Prime_le`, `fromBlocks_lmi_iff_quadOverLin_le`,
  `dare_lower_bound_of_isFeasibleNoiseCov`, `dare_optimal_noiseCov_lower_bound`: Theorem 2
  (Section 6.1), proving that every feasible (and every cost-optimal feasible) `R`
  guarantees `P_l^f ⪯ P`.
- `IsZeroNoiseDARE`, `IsInfiniteNoiseLyapunov`, `existsUnique_infiniteNoiseLyapunov`,
  `dare_le_infiniteNoiseLyapunov`, `zeroNoiseRiccatiStep_le_of_isDARESolution`,
  `zeroNoiseDARE_eq_Q_and_le_dare_of_isUnit`, `convex_comb_mem_covariance_interval`: Section 6.2
  feasible covariance interval `[P^{lb}, P^{ub}]` obtained at `R = 0` and `R = ∞`.
- `isFeasibleNoiseCov_diagonal_iff`, `trace_diagonal_eq_l1`, `synthetic_noise_posSemidef`, and
  concrete `Fin 2` non-vacuity witnesses (`fin2_thm2_feasible_witness`,
  `fin2_thm2_lower_bound_witness`): Section 6 (Remarks 2) and Section 7 diagonal covariance
  specialization, `ℓ₁` trace minimization, additive synthetic privacy noise decomposition, and
  joint hypothesis satisfaction.

## Source correspondence

- Section 6.1 (Theorem 2, Eqs. (22)–(23), and unnumbered LMI displays): `darePhiPrime`,
  `dareLowerBound₀Prime`, `dareLmiBlock₁₁`, `IsFeasibleNoiseCov`,
  `dare_lower_bound_of_isFeasibleNoiseCov`, `dare_optimal_noiseCov_lower_bound`.
- Section 6.2 (`P^{lb}`, `P^{ub}`): `IsZeroNoiseDARE`, `IsInfiniteNoiseLyapunov`,
  `dare_le_infiniteNoiseLyapunov`, `zeroNoiseRiccatiStep_le_of_isDARESolution`,
  `zeroNoiseDARE_eq_Q_and_le_dare_of_isUnit`.
- Section 6 (Remarks 2) and Section 7 (diagonal `R = diag(λ)`, `ℓ₁` trace cost, `R = R_a + R_s`):
  `isFeasibleNoiseCov_diagonal_iff`, `trace_diagonal_eq_l1`, `synthetic_noise_posSemidef`.
-/

open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2003_06029

public section

/-! ### 1. Matrix and Quadratic Helper Lemmas for Theorem 2 -/

section Helpers

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

private lemma inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ny ny ℝ))⁻¹ = c⁻¹ • (1 : Matrix ny ny ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

omit [DecidableEq nx] in
private lemma singularValues_zero_pos_of_ne_zero
    {B : Matrix nx ny ℝ} (hB : B ≠ 0) :
    0 < B.toEuclideanLin.singularValues 0 := by
  classical
  refine lt_of_le_of_ne (B.toEuclideanLin.singularValues_nonneg 0) (Ne.symm ?_)
  intro h0
  have hle := mul_transpose_le_sq_singularValues_zero B
  rw [h0, sq, mul_zero, zero_smul, Matrix.le_iff, zero_sub] at hle
  have hneg : (B * Bᵀ).PosSemidef := Matrix.posSemidef_transpose_mul_self Bᵀ
  apply hB
  ext i k
  have hd_i : (B * Bᵀ) i i = 0 := by
    have h1 : 0 ≤ (B * Bᵀ) i i := hneg.diag_nonneg
    have h2 : 0 ≤ (-(B * Bᵀ)) i i := hle.diag_nonneg
    simp only [Matrix.neg_apply] at h2
    linarith
  have hsum : ∑ l : ny, B i l ^ 2 = 0 := by
    simpa [Matrix.mul_apply, sq] using hd_i
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg (B i l))).mp hsum k (Finset.mem_univ k))

/-- Algebraic identity connecting the `UARE-R` matrix `A_u + A_uᵀ + 1 • (A_uᵀ * A_u)` at
`A_u = Aᵀ - I` to `A * Aᵀ - I` in Theorem 2 (Section 6.1). -/
theorem uarer_shift_quad_eq (A : Matrix nx nx ℝ) :
    (Aᵀ - (1 : Matrix nx nx ℝ)) + (Aᵀ - (1 : Matrix nx nx ℝ))ᵀ +
      (1 : ℝ) • ((Aᵀ - (1 : Matrix nx nx ℝ))ᵀ * (Aᵀ - (1 : Matrix nx nx ℝ))) =
      A * Aᵀ - (1 : Matrix nx nx ℝ) := by
  rw [one_smul, Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

/-- Sufficient condition `β * (1 - q) ≤ α + q` for
`1 ≤ uarerQuadRoot (-(α + q * β)) (2 * β) (2 * q)` when `0 < β`. -/
theorem one_le_uarerQuadRoot {α β q : ℝ} (hβ : 0 < β) (hq : 0 ≤ q)
    (hcond : β * (1 - q) ≤ α + q) :
    1 ≤ uarerQuadRoot (-(α + q * β)) (2 * β) (2 * q) := by
  rw [uarerQuadRoot_def, le_div_iff₀ (by positivity), one_mul]
  have hdisc : 0 ≤ (-(α + q * β)) ^ 2 + 2 * β * (2 * q) := by
    have : (-(α + q * β)) ^ 2 = (α + q * β) ^ 2 := neg_sq _
    have h4 : 0 ≤ 4 * β * q := by positivity
    nlinarith
  by_cases hsign : 2 * β - (α + q * β) ≤ 0
  · have hs : 0 ≤ Real.sqrt ((-(α + q * β)) ^ 2 + 2 * β * (2 * q)) := Real.sqrt_nonneg _
    linarith
  · push Not at hsign
    have hsq : (2 * β - (α + q * β)) ^ 2 ≤ (-(α + q * β)) ^ 2 + 2 * β * (2 * q) := by
      have hdiff : ((-(α + q * β)) ^ 2 + 2 * β * (2 * q)) - (2 * β - (α + q * β)) ^ 2 =
          4 * β * ((α + q) - β * (1 - q)) := by ring
      have hnonneg : 0 ≤ 4 * β * ((α + q) - β * (1 - q)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hcond)
      linarith
    have hle_sqrt : 2 * β - (α + q * β) ≤
        Real.sqrt ((-(α + q * β)) ^ 2 + 2 * β * (2 * q)) := by
      calc 2 * β - (α + q * β)
          ≤ |2 * β - (α + q * β)| := le_abs_self _
        _ = Real.sqrt ((2 * β - (α + q * β)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((-(α + q * β)) ^ 2 + 2 * β * (2 * q)) := Real.sqrt_le_sqrt hsq
    linarith

omit [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny] in
/-- Symmetric `2 × 2` block-swap equivalence: `(fromBlocks T₁ Cᵀ C R).PosSemidef` holds if and only
if `(fromBlocks R C Cᵀ T₁).PosSemidef` holds. -/
theorem posSemidef_fromBlocks_swap_iff (T₁ : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (R : Matrix ny ny ℝ) :
    (Matrix.fromBlocks T₁ Cᵀ C R).PosSemidef ↔ (Matrix.fromBlocks R C Cᵀ T₁).PosSemidef := by
  have heq : (Matrix.fromBlocks T₁ Cᵀ C R).submatrix (Equiv.sumComm ny nx) (Equiv.sumComm ny nx) =
      Matrix.fromBlocks R C Cᵀ T₁ := by
    ext (i | i) (j | j) <;> simp
  constructor
  · intro h
    rw [← heq]
    exact h.submatrix (Equiv.sumComm ny nx)
  · intro h
    rw [← heq] at h
    simpa using h.submatrix (Equiv.sumComm ny nx).symm

omit [Fintype nx] [DecidableEq nx] in
/-- Schur-complement equivalence (Section 6.1, unnumbered LMI displays in the proof of Theorem 2):
for `R ≻ 0`, the block matrix `[T₁, Cᵀ; C, R]` is positive semidefinite if and only if
`Cᵀ * R⁻¹ * C ≤ T₁`. -/
theorem fromBlocks_lmi_iff_quadOverLin_le [Finite nx] {T₁ : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {R : Matrix ny ny ℝ} (hR : R.PosDef) :
    (Matrix.fromBlocks T₁ Cᵀ C R).PosSemidef ↔ Cᵀ * R⁻¹ * C ≤ T₁ := by
  rw [posSemidef_fromBlocks_swap_iff]
  have hschur := hR.posSemidef_fromBlocks_iff_quadOverLin_le C T₁
  simpa [Matrix.quadOverLin_def] using hschur

end Helpers

/-! ### 2. Theorem 2 (Section 6.1): Choosing `R` to Lower-Bound `P` -/

section Theorem2

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Scalar lower bound `φ'` in Theorem 2 (Section 6.1), obtained from `φ` by replacing
`λ_{max}(R⁻¹)` with its upper bound `λ_u^f`:
`φ' = f(-[λ_{min}(A Aᵀ - I) + λ_{min}(Q) λ_u^f σ₁(Cᵀ)²], 2 λ_u^f σ₁(Cᵀ)², 2 λ_{min}(Q))`. -/
noncomputable def darePhiPrime [Nonempty nx] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ) (lamU : ℝ) : ℝ :=
  let hA_sym : (A * Aᵀ - (1 : Matrix nx nx ℝ)).IsHermitian :=
    (Matrix.posSemidef_transpose_mul_self Aᵀ).isHermitian.sub Matrix.isHermitian_one
  let qMin : ℝ := by
    classical exact if h : Q.IsHermitian then h.minEigenvalue else 0
  let c₁ := lamU * ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2
  uarerQuadRoot
    (-(hA_sym.minEigenvalue + qMin * c₁))
    (2 * c₁)
    (2 * qMin)

/-- Lower-bound matrix `P'_{l0}` in Theorem 2 (Section 6.1):
`P'_{l0} = A (φ'⁻¹ I + λ_u^f Cᵀ C)⁻¹ Aᵀ + Q`. -/
noncomputable def dareLowerBound₀Prime [Nonempty nx] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ) (lamU : ℝ) : Matrix nx nx ℝ :=
  let φ' := darePhiPrime A C Q lamU
  A * ((φ')⁻¹ • (1 : Matrix nx nx ℝ) + lamU • (Cᵀ * C))⁻¹ * Aᵀ + Q

/-- Top-left LMI block `T₁` in Theorem 2 (Section 6.1):
`T₁ = Aᵀ (P_l^f - Q)⁻¹ A - (P'_{l0})⁻¹`. -/
noncomputable def dareLmiBlock₁₁ [Nonempty nx] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ) (lamU : ℝ) (Plf : Matrix nx nx ℝ) :
    Matrix nx nx ℝ :=
  Aᵀ * (Plf - Q)⁻¹ * A - (dareLowerBound₀Prime A C Q lamU)⁻¹

/-- Feasibility predicate for the measurement noise covariance matrix `R` in Theorem 2
(Section 6.1): `R ≻ 0`, `R ⪰ (1 / λ_u^f) I`, and `[T₁, Cᵀ; C, R] ⪰ 0`. -/
def IsFeasibleNoiseCov [Nonempty nx] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (lamU : ℝ) (Plf : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) : Prop :=
  R.PosDef ∧
    (lamU⁻¹ • (1 : Matrix ny ny ℝ) ≤ R) ∧
    (Matrix.fromBlocks (dareLmiBlock₁₁ A C Q lamU Plf) Cᵀ C R).PosSemidef

/-- Definitional expansion of `darePhiPrime` when `Q` is Hermitian. -/
theorem darePhiPrime_eq [Nonempty nx] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nx nx ℝ} (hQ : Q.IsHermitian) (lamU : ℝ) :
    darePhiPrime A C Q lamU =
      uarerQuadRoot
        (-(((Matrix.posSemidef_transpose_mul_self Aᵀ).isHermitian.sub
            Matrix.isHermitian_one).minEigenvalue +
          hQ.minEigenvalue * (lamU * ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2)))
        (2 * (lamU * ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2))
        (2 * hQ.minEigenvalue) := by
  unfold darePhiPrime
  rw [dite_eq_left hQ]
  rfl

/-- Definitional expansion of `dareLowerBound₀Prime`. -/
theorem dareLowerBound₀Prime_def [Nonempty nx] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ) (lamU : ℝ) :
    dareLowerBound₀Prime A C Q lamU =
      A * ((darePhiPrime A C Q lamU)⁻¹ • (1 : Matrix nx nx ℝ) + lamU • (Cᵀ * C))⁻¹ * Aᵀ + Q := by
  unfold dareLowerBound₀Prime; rfl

/-- Definitional expansion of `dareLmiBlock₁₁`. -/
theorem dareLmiBlock₁₁_def [Nonempty nx] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ) (lamU : ℝ) (Plf : Matrix nx nx ℝ) :
    dareLmiBlock₁₁ A C Q lamU Plf =
      Aᵀ * (Plf - Q)⁻¹ * A - (dareLowerBound₀Prime A C Q lamU)⁻¹ := by
  unfold dareLmiBlock₁₁; rfl

/-- Definitional expansion of `IsFeasibleNoiseCov`. -/
theorem isFeasibleNoiseCov_def [Nonempty nx] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ) (lamU : ℝ) (Plf : Matrix nx nx ℝ)
    (R : Matrix ny ny ℝ) :
    IsFeasibleNoiseCov A C Q lamU Plf R =
      (R.PosDef ∧
        (lamU⁻¹ • (1 : Matrix ny ny ℝ) ≤ R) ∧
        (Matrix.fromBlocks (dareLmiBlock₁₁ A C Q lamU Plf) Cᵀ C R).PosSemidef) := by
  unfold IsFeasibleNoiseCov; rfl

/-- Sufficient condition `I ⪯ Q` for `1 ≤ darePhiPrime A C Q lamU` whenever `C ≠ 0` and
`0 < lamU`. -/
theorem one_le_darePhiPrime_of_one_le_Q [Nonempty nx] {A : Matrix nx nx ℝ}
    {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {lamU : ℝ} (hC : C ≠ 0) (hlamU : 0 < lamU)
    (hQ1 : (1 : Matrix nx nx ℝ) ≤ Q) :
    1 ≤ darePhiPrime A C Q lamU := by
  have hQ_pd : Q.PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_one.add (Matrix.le_iff.mp hQ1).isHermitian |> fun h ↦ by
        simpa [sub_add_cancel] using h) (by
      intro x hx
      have h1 : x ⬝ᵥ ((1 : Matrix nx nx ℝ) *ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
        have hpos := (Matrix.le_iff.mp hQ1).dotProduct_mulVec_nonneg x
        rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hpos
        exact hpos
      have hpos1 : 0 < x ⬝ᵥ ((1 : Matrix nx nx ℝ) *ᵥ x) :=
        Matrix.PosDef.one.dotProduct_mulVec_pos hx
      simp only [star_trivial] at hpos1 ⊢
      linarith)
  have hq_ge1 : 1 ≤ hQ_pd.isHermitian.minEigenvalue := by
    rw [← smul_one_le_iff_minEigenvalue hQ_pd.isHermitian]
    simpa using hQ1
  have hAAT : (0 : Matrix nx nx ℝ) ≤ A * Aᵀ :=
    Matrix.le_iff.mpr (by simpa using Matrix.posSemidef_transpose_mul_self Aᵀ)
  have hα_ge : (-1 : ℝ) ≤
      ((Matrix.posSemidef_transpose_mul_self Aᵀ).isHermitian.sub
        Matrix.isHermitian_one).minEigenvalue := by
    rw [← smul_one_le_iff_minEigenvalue
      ((Matrix.posSemidef_transpose_mul_self Aᵀ).isHermitian.sub Matrix.isHermitian_one)]
    rw [Matrix.le_iff] at hAAT ⊢
    have hrew : (Aᵀᵀ * Aᵀ - (1 : Matrix nx nx ℝ)) - (-1 : ℝ) • (1 : Matrix nx nx ℝ) =
        A * Aᵀ - (0 : Matrix nx nx ℝ) := by
      rw [Matrix.transpose_transpose, neg_smul, one_smul, sub_neg_eq_add, sub_zero, sub_add_cancel]
    rw [hrew]
    exact hAAT
  have hC' : Cᵀ ≠ 0 := fun h0 ↦ hC (by simpa using congrArg Matrix.transpose h0)
  have hσ_pos : 0 < ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2 :=
    sq_pos_of_pos (singularValues_zero_pos_of_ne_zero hC')
  have hβ_pos : 0 < lamU * ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2 :=
    mul_pos hlamU hσ_pos
  have hcond : (lamU * ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2) *
      (1 - hQ_pd.isHermitian.minEigenvalue) ≤
      ((Matrix.posSemidef_transpose_mul_self Aᵀ).isHermitian.sub
        Matrix.isHermitian_one).minEigenvalue + hQ_pd.isHermitian.minEigenvalue := by
    have hnonpos : (lamU * ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2) *
        (1 - hQ_pd.isHermitian.minEigenvalue) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (sub_nonpos.mpr hq_ge1)
    linarith
  rw [darePhiPrime_eq A C hQ_pd.isHermitian lamU]
  exact one_le_uarerQuadRoot hβ_pos (by linarith) hcond

/-- **Monotonicity of `φ` with respect to `λ_u^f`** (proof of Theorem 2, line 434):
when `C ≠ 0`, `Q ⪰ 0`, `R ≻ 0`, `0 < lamU`, `lamU⁻¹ • I ≤ R`, and `0 < darePhiPrime A C Q lamU`,
we have `darePhiPrime A C Q lamU ≤ uarerPhi (Aᵀ - I) Cᵀ Q R 1`. -/
theorem darePhiPrime_le_uarerPhi [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {lamU : ℝ}
    (hC : C ≠ 0) (hQ : Q.PosSemidef) (hR : R.PosDef) (hlamU : 0 < lamU)
    (hR_lb : lamU⁻¹ • (1 : Matrix ny ny ℝ) ≤ R)
    (hφ'_pos : 0 < darePhiPrime A C Q lamU) :
    darePhiPrime A C Q lamU ≤ uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 := by
  have hC' : Cᵀ ≠ 0 := fun h0 ↦ hC (by simpa using congrArg Matrix.transpose h0)
  have hσ_pos : 0 < ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2 :=
    sq_pos_of_pos (singularValues_zero_pos_of_ne_zero hC')
  have hq_nonneg : 0 ≤ hQ.isHermitian.minEigenvalue :=
    (hQ.isHermitian.posSemidef_iff_minEigenvalue_nonneg).mp hQ
  have ht_pos : 0 < hR.inv.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hR.inv.minEigenvalue_pos hR.inv.isHermitian.minEigenvalue_le_maxEigenvalue
  have hinv_le : R⁻¹ ≤ lamU • (1 : Matrix ny ny ℝ) := by
    have h1 := (Matrix.PosDef.one.smul (inv_pos.mpr hlamU)).inv_le_inv hR_lb
    rwa [inv_smul_one (inv_ne_zero hlamU.ne'), inv_inv] at h1
  have htt' : hR.inv.isHermitian.maxEigenvalue ≤ lamU :=
    (le_smul_one_iff_maxEigenvalue hR.inv.isHermitian lamU).mp hinv_le
  set c₀ := ((Matrix.isHermitian_add_transpose_self (Aᵀ - (1 : Matrix nx nx ℝ))).add
    ((Matrix.posSemidef_transpose_mul_self (Aᵀ - (1 : Matrix nx nx ℝ))).isHermitian.smul
      (IsSelfAdjoint.all (1 : ℝ)))).minEigenvalue
  have hmin_eq :
      ((Matrix.posSemidef_transpose_mul_self Aᵀ).isHermitian.sub
        Matrix.isHermitian_one).minEigenvalue = c₀ := by
    dsimp only [c₀]
    congr 1
    exact (uarer_shift_quad_eq A).symm
  have hc₀_ge : (-1 : ℝ) ≤ c₀ := by
    rw [← hmin_eq, ← smul_one_le_iff_minEigenvalue
      ((Matrix.posSemidef_transpose_mul_self Aᵀ).isHermitian.sub Matrix.isHermitian_one),
      Matrix.le_iff]
    have hrew : (Aᵀᵀ * Aᵀ - (1 : Matrix nx nx ℝ)) - (-1 : ℝ) • (1 : Matrix nx nx ℝ) =
        A * Aᵀ := by
      rw [Matrix.transpose_transpose, neg_smul, one_smul, sub_neg_eq_add, sub_add_cancel]
    rw [hrew]
    exact Matrix.posSemidef_transpose_mul_self Aᵀ
  rw [darePhiPrime_eq A C hQ.isHermitian lamU] at hφ'_pos ⊢
  rw [uarerPhi_eq (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ hQ.isHermitian hR.inv.isHermitian 1]
  rw [hmin_eq] at hφ'_pos ⊢
  set q := hQ.isHermitian.minEigenvalue
  set β' := lamU * ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2
  set β := hR.inv.isHermitian.maxEigenvalue * ((Cᵀ).toEuclideanLin.singularValues 0) ^ 2
  have hβ_pos : 0 < β := mul_pos ht_pos hσ_pos
  have hβ_le : β ≤ β' := mul_le_mul_of_nonneg_right htt' hσ_pos.le
  have hβ'_pos : 0 < β' := lt_of_lt_of_le hβ_pos hβ_le
  set y := uarerQuadRoot (-(c₀ + q * β')) (2 * β') (2 * q)
  have hy_pos : 0 < y := hφ'_pos
  have hdisc' : 0 ≤ (-(c₀ + q * β')) ^ 2 + 2 * β' * (2 * q) := by
    have : (-(c₀ + q * β')) ^ 2 = (c₀ + q * β') ^ 2 := neg_sq _
    have h4 : 0 ≤ 4 * β' * q := by positivity
    nlinarith
  have hy_eq : β' * y ^ 2 - (c₀ + q * β') * y - q = 0 := by
    have h1 : 2 * β' * y - (c₀ + q * β') =
        Real.sqrt ((-(c₀ + q * β')) ^ 2 + 2 * β' * (2 * q)) := by
      dsimp only [y]
      rw [uarerQuadRoot_def, mul_div_cancel₀ _ (by positivity)]
      ring
    have h2 : (2 * β' * y - (c₀ + q * β')) ^ 2 =
        (-(c₀ + q * β')) ^ 2 + 2 * β' * (2 * q) := by
      rw [h1]; exact Real.sq_sqrt hdisc'
    have hdiff : 4 * β' * (β' * y ^ 2 - (c₀ + q * β') * y - q) =
        (2 * β' * y - (c₀ + q * β')) ^ 2 - ((-(c₀ + q * β')) ^ 2 + 2 * β' * (2 * q)) := by
      ring
    have hzero : 4 * β' * (β' * y ^ 2 - (c₀ + q * β') * y - q) = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have hq_le_y : q ≤ y := by
    by_contra hlt
    push Not at hlt
    have hq_pos : 0 < q := lt_trans hy_pos hlt
    have hlin_pos : 0 < β' * y - c₀ := by
      have hprod : 0 < y * (β' * y - c₀) := by
        have hid : y * (β' * y - c₀) =
            (β' * y ^ 2 - (c₀ + q * β') * y - q) + q * (β' * y + 1) := by ring
        rw [hid, hy_eq, zero_add]
        positivity
      exact pos_of_mul_pos_right hprod hy_pos.le
    have hid2 : (y - q) * (β' * y - c₀) =
        (β' * y ^ 2 - (c₀ + q * β') * y - q) + q * (c₀ + 1) := by ring
    have hlhs_neg : (y - q) * (β' * y - c₀) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hlin_pos
    have hrhs_nonneg : 0 ≤ q * (c₀ + 1) := mul_nonneg hq_pos.le (by linarith)
    linarith
  have hquad_y : β * y ^ 2 - (c₀ + q * β) * y - q ≤ 0 := by
    have hid3 : β * y ^ 2 - (c₀ + q * β) * y - q =
        (β' * y ^ 2 - (c₀ + q * β') * y - q) - (β' - β) * y * (y - q) := by ring
    have hsub_nonneg : 0 ≤ (β' - β) * y * (y - q) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ_le) hy_pos.le) (sub_nonneg.mpr hq_le_y)
    linarith
  have hdisc : 0 ≤ (-(c₀ + q * β)) ^ 2 + 2 * β * (2 * q) := by
    have : (-(c₀ + q * β)) ^ 2 = (c₀ + q * β) ^ 2 := neg_sq _
    have h4 : 0 ≤ 4 * β * q := by positivity
    nlinarith
  have hsq_le : (2 * β * y - (c₀ + q * β)) ^ 2 ≤ (-(c₀ + q * β)) ^ 2 + 2 * β * (2 * q) := by
    have hdiff : (2 * β * y - (c₀ + q * β)) ^ 2 - ((-(c₀ + q * β)) ^ 2 + 2 * β * (2 * q)) =
        4 * β * (β * y ^ 2 - (c₀ + q * β) * y - q) := by ring
    have hnonpos : 4 * β * (β * y ^ 2 - (c₀ + q * β) * y - q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad_y
    linarith
  have hle_sqrt : 2 * β * y - (c₀ + q * β) ≤
      Real.sqrt ((-(c₀ + q * β)) ^ 2 + 2 * β * (2 * q)) := by
    calc 2 * β * y - (c₀ + q * β)
        ≤ |2 * β * y - (c₀ + q * β)| := le_abs_self _
      _ = Real.sqrt ((2 * β * y - (c₀ + q * β)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((-(c₀ + q * β)) ^ 2 + 2 * β * (2 * q)) := Real.sqrt_le_sqrt hsq_le
  rw [one_mul, uarerQuadRoot_def, le_div_iff₀ (by positivity)]
  linarith

/-- Positive definiteness of `P'_{l0}` under `0 < φ'` and (`Q ≻ 0` or `IsUnit A`). -/
theorem posDef_dareLowerBound₀Prime [Nonempty nx] {A : Matrix nx nx ℝ}
    {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {lamU : ℝ}
    (hQ : Q.PosSemidef) (hlamU : 0 < lamU) (hφ' : 0 < darePhiPrime A C Q lamU)
    (hQ_or : Q.PosDef ∨ IsUnit A) :
    (dareLowerBound₀Prime A C Q lamU).PosDef := by
  rw [dareLowerBound₀Prime_def]
  have hinner : ((darePhiPrime A C Q lamU)⁻¹ • (1 : Matrix nx nx ℝ) +
      lamU • (Cᵀ * C)).PosDef := by
    have h := posDef_add_smul_mul_posSemidef_mul_transpose
      (Matrix.PosDef.one.smul (inv_pos.mpr hφ'))
      (Matrix.PosDef.one (n := ny)).posSemidef Cᵀ hlamU.le
    simpa [Matrix.mul_one, Matrix.transpose_transpose] using h
  rcases hQ_or with hQpd | hAunit
  · rw [add_comm]
    exact hQpd.add_posSemidef (hinner.inv.posSemidef.mul_mul_conjTranspose_same _)
  · refine Matrix.PosDef.add_posSemidef ?_ hQ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hinner.inv.posSemidef.mul_mul_conjTranspose_same _).isHermitian ?_
    intro x hx
    simp only [star_trivial]
    set M_inv := ((darePhiPrime A C Q lamU)⁻¹ • (1 : Matrix nx nx ℝ) + lamU • (Cᵀ * C))⁻¹
    have hM_symm : M_invᵀ = M_inv := hinner.inv.isHermitian
    have hATunit : IsUnit Aᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact hAunit
    have hATx_ne : Aᵀ *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      have h1 : (Aᵀ)⁻¹ *ᵥ (Aᵀ *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul Aᵀ ((Matrix.isUnit_iff_isUnit_det Aᵀ).mp hATunit),
          Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at h1
      exact h1.symm
    have hquad : (Aᵀ *ᵥ x) ⬝ᵥ (M_inv *ᵥ (Aᵀ *ᵥ x)) =
        x ⬝ᵥ ((A * M_inv * Aᵀ) *ᵥ x) := by
      calc (Aᵀ *ᵥ x) ⬝ᵥ (M_inv *ᵥ (Aᵀ *ᵥ x))
          = (Aᵀ *ᵥ x) ⬝ᵥ ((M_inv * Aᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = ((Aᵀ *ᵥ x) ᵥ* (M_inv * Aᵀ)) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
        _ = ((M_inv * Aᵀ)ᵀ *ᵥ (Aᵀ *ᵥ x)) ⬝ᵥ x := by rw [Matrix.mulVec_transpose (M_inv * Aᵀ)]
        _ = x ⬝ᵥ ((M_inv * Aᵀ)ᵀ *ᵥ (Aᵀ *ᵥ x)) := dotProduct_comm _ _
        _ = x ⬝ᵥ ((A * M_inv * Aᵀ) *ᵥ x) := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, hM_symm,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← hquad]
    exact hinner.inv.dotProduct_mulVec_pos hATx_ne

/-- Loewner chain `P'_{l0} ≤ P_{l0} ≤ P` (proof of Theorem 2, Section 6.1, Eq. (22)). -/
theorem dareLowerBound₀Prime_le [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    {lamU : ℝ} (hC : C ≠ 0) (hQ : Q.PosSemidef) (hR : R.PosDef) (hlamU : 0 < lamU)
    (hR_lb : lamU⁻¹ • (1 : Matrix ny ny ℝ) ≤ R) (hφ'_pos : 0 < darePhiPrime A C Q lamU)
    (hsol : IsDARESolution A C Q R P) :
    dareLowerBound₀Prime A C Q lamU ≤
      uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 ∧
    uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 ≤ P := by
  have hφ'_le := darePhiPrime_le_uarerPhi hC hQ hR hlamU hR_lb hφ'_pos
  have hφ_pos : 0 < uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 :=
    lt_of_lt_of_le hφ'_pos hφ'_le
  have hC' : Cᵀ ≠ 0 := fun h0 ↦ hC (by simpa using congrArg Matrix.transpose h0)
  have hsol' : IsUARERSolution (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 P := by
    rw [isDARESolution_def] at hsol
    rw [isUARERSolution_def]
    refine ⟨hsol.1, ?_⟩
    rw [uarerResidual_one_eq_dareResidual]
    exact hsol.2
  have hPl0_le := uarer_lowerBound₀_le zero_lt_one hC' hQ hR hφ_pos hsol'
  refine ⟨?_, hPl0_le⟩
  have hinv_R : R⁻¹ ≤ lamU • (1 : Matrix ny ny ℝ) := by
    have h1 := (Matrix.PosDef.one.smul (inv_pos.mpr hlamU)).inv_le_inv hR_lb
    rwa [inv_smul_one (inv_ne_zero hlamU.ne'), inv_inv] at h1
  have hCTC : Cᵀ * R⁻¹ * C ≤ lamU • (Cᵀ * C) := by
    rw [Matrix.le_iff] at hinv_R ⊢
    have h0 := hinv_R.mul_mul_conjTranspose_same Cᵀ
    simpa [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul] using h0
  have hinner_pd : ((uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ •
      (1 : Matrix nx nx ℝ) + (1 : ℝ) • (Cᵀ * R⁻¹ * Cᵀᵀ)).PosDef :=
    posDef_add_smul_mul_posSemidef_mul_transpose
      (Matrix.PosDef.one.smul (inv_pos.mpr hφ_pos)) hR.inv.posSemidef Cᵀ zero_le_one
  have hinner_le : (uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ •
      (1 : Matrix nx nx ℝ) + (1 : ℝ) • (Cᵀ * R⁻¹ * Cᵀᵀ) ≤
      (darePhiPrime A C Q lamU)⁻¹ • (1 : Matrix nx nx ℝ) + lamU • (Cᵀ * C) := by
    have hφ_inv : (uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ ≤
        (darePhiPrime A C Q lamU)⁻¹ := inv_anti₀ hφ'_pos hφ'_le
    rw [one_smul, Matrix.transpose_transpose]
    rw [Matrix.le_iff] at hCTC ⊢
    have hrew : ((darePhiPrime A C Q lamU)⁻¹ • (1 : Matrix nx nx ℝ) + lamU • (Cᵀ * C)) -
        ((uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ • (1 : Matrix nx nx ℝ) +
          Cᵀ * R⁻¹ * C) =
        ((darePhiPrime A C Q lamU)⁻¹ -
          (uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹) • (1 : Matrix nx nx ℝ) +
          (lamU • (Cᵀ * C) - Cᵀ * R⁻¹ * C) := by
      rw [sub_smul]; abel
    rw [hrew]
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hφ_inv)).add hCTC
  have hinv_mat := hinner_pd.inv_le_inv hinner_le
  have hA1 : (1 : ℝ) • (Aᵀ - (1 : Matrix nx nx ℝ)) + (1 : Matrix nx nx ℝ) = Aᵀ := by
    rw [one_smul, sub_add_cancel]
  rw [dareLowerBound₀Prime_def, uarerLowerBound₀_def, hA1, Matrix.transpose_transpose]
  simp only [one_smul]
  rw [Matrix.le_iff] at hinv_mat ⊢
  have hrew : (A * ((uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ •
      (1 : Matrix nx nx ℝ) + Cᵀ * R⁻¹ * Cᵀᵀ)⁻¹ * Aᵀ + Q) -
      (A * ((darePhiPrime A C Q lamU)⁻¹ • (1 : Matrix nx nx ℝ) + lamU • (Cᵀ * C))⁻¹ * Aᵀ + Q) =
      A * (((uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ •
        (1 : Matrix nx nx ℝ) + Cᵀ * R⁻¹ * Cᵀᵀ)⁻¹ -
        ((darePhiPrime A C Q lamU)⁻¹ • (1 : Matrix nx nx ℝ) + lamU • (Cᵀ * C))⁻¹) * Aᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hrew]
  simpa using hinv_mat.mul_mul_conjTranspose_same A

/-- **Theorem 2 (Section 6.1), feasibility lower bound**:
Suppose `C ≠ 0`, `Q ⪰ 0`, `0 < lamU`, `0 < darePhiPrime A C Q lamU`, `IsUnit A`, and
`(Plf - Q).PosDef`. For any measurement noise covariance `R` satisfying
`IsFeasibleNoiseCov A C Q lamU Plf R` and any steady-state DARE solution `P`
(`IsDARESolution A C Q R P`), we have `Plf ≤ P`. -/
theorem dare_lower_bound_of_isFeasibleNoiseCov [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {Plf : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    {P : Matrix nx nx ℝ} {lamU : ℝ}
    (hC : C ≠ 0) (hQ : Q.PosSemidef) (hlamU : 0 < lamU)
    (hφ'_pos : 0 < darePhiPrime A C Q lamU)
    (hAunit : IsUnit A) (hPlfQ : (Plf - Q).PosDef)
    (hfeas : IsFeasibleNoiseCov A C Q lamU Plf R)
    (hsol : IsDARESolution A C Q R P) :
    Plf ≤ P := by
  rw [isFeasibleNoiseCov_def] at hfeas
  rcases hfeas with ⟨hR, hR_lb, hlmi⟩
  have hPl0'_pd : (dareLowerBound₀Prime A C Q lamU).PosDef :=
    posDef_dareLowerBound₀Prime hQ hlamU hφ'_pos (Or.inr hAunit)
  have ⟨hPl0'_le, hPl0_le⟩ :=
    dareLowerBound₀Prime_le hC hQ hR hlamU hR_lb hφ'_pos hsol
  have hA1 : (1 : ℝ) • (Aᵀ - (1 : Matrix nx nx ℝ)) + (1 : Matrix nx nx ℝ) = Aᵀ := by
    rw [one_smul, sub_add_cancel]
  have hATunit : IsUnit Aᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hAunit
  have hφ_pos : 0 < uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 :=
    lt_of_lt_of_le hφ'_pos (darePhiPrime_le_uarerPhi hC hQ hR hlamU hR_lb hφ'_pos)
  have hPl1_le : uarerLowerBound₁ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 ≤ P :=
    dare_lowerBound₁_le hC hQ hR hφ_pos (Or.inr hAunit) hsol
  have hschur : Cᵀ * R⁻¹ * C ≤ dareLmiBlock₁₁ A C Q lamU Plf :=
    (fromBlocks_lmi_iff_quadOverLin_le hR).mp hlmi
  rw [dareLmiBlock₁₁_def] at hschur
  have hmid_le : (dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C ≤
      Aᵀ * (Plf - Q)⁻¹ * A := by
    rw [Matrix.le_iff] at hschur ⊢
    have hrew : (Aᵀ * (Plf - Q)⁻¹ * A) -
        ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C) =
        (Aᵀ * (Plf - Q)⁻¹ * A - (dareLowerBound₀Prime A C Q lamU)⁻¹) - Cᵀ * R⁻¹ * C := by
      abel
    rw [hrew]
    exact hschur
  have hlhs_pd : ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C).PosDef := by
    have h := posDef_add_smul_mul_posSemidef_mul_transpose
      hPl0'_pd.inv hR.inv.posSemidef Cᵀ zero_le_one
    simpa [one_smul, Matrix.transpose_transpose] using h
  have hinv1 := hlhs_pd.inv_le_inv hmid_le
  have hAinv_eq : (Aᵀ * (Plf - Q)⁻¹ * A)⁻¹ = A⁻¹ * (Plf - Q) * (Aᵀ)⁻¹ := by
    have h1 : (Aᵀ * (Plf - Q)⁻¹ * A) * (A⁻¹ * (Plf - Q) * (Aᵀ)⁻¹) = 1 := by
      calc (Aᵀ * (Plf - Q)⁻¹ * A) * (A⁻¹ * (Plf - Q) * (Aᵀ)⁻¹)
          = (Aᵀ * (Plf - Q)⁻¹) * (A * A⁻¹) * (Plf - Q) * (Aᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * ((Plf - Q)⁻¹ * (Plf - Q)) * (Aᵀ)⁻¹ := by
            rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hAunit),
              Matrix.mul_one, Matrix.mul_assoc Aᵀ]
        _ = Aᵀ * (Aᵀ)⁻¹ := by
            rw [Matrix.nonsing_inv_mul (Plf - Q)
              ((Matrix.isUnit_iff_isUnit_det (Plf - Q)).mp hPlfQ.isUnit), Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv Aᵀ ((Matrix.isUnit_iff_isUnit_det Aᵀ).mp hATunit)
    exact Matrix.inv_eq_right_inv h1
  rw [hAinv_eq] at hinv1
  have hconj : (A * ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C)⁻¹ * Aᵀ -
      A * (A⁻¹ * (Plf - Q) * (Aᵀ)⁻¹) * Aᵀ).PosSemidef := by
    have h0 : (A * (((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C)⁻¹ -
        A⁻¹ * (Plf - Q) * (Aᵀ)⁻¹) * Aᵀ).PosSemidef := by
      simpa using (Matrix.le_iff.mp hinv1).mul_mul_conjTranspose_same A
    rw [Matrix.mul_sub, Matrix.sub_mul] at h0
    exact h0
  have hPlf_sub : A * (A⁻¹ * (Plf - Q) * (Aᵀ)⁻¹) * Aᵀ = Plf - Q := by
    calc A * (A⁻¹ * (Plf - Q) * (Aᵀ)⁻¹) * Aᵀ
        = (A * A⁻¹) * (Plf - Q) * ((Aᵀ)⁻¹ * Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = Plf - Q := by
          rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hAunit),
            Matrix.one_mul,
            Matrix.nonsing_inv_mul Aᵀ ((Matrix.isUnit_iff_isUnit_det Aᵀ).mp hATunit),
            Matrix.mul_one]
  rw [hPlf_sub] at hconj
  have hPlf_le_mid : Plf ≤
      A * ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C)⁻¹ * Aᵀ + Q := by
    rw [Matrix.le_iff]
    have hrew : (A * ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C)⁻¹ * Aᵀ + Q) - Plf =
        A * ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C)⁻¹ * Aᵀ - (Plf - Q) := by
      abel
    rw [hrew]
    exact hconj
  have hinv_Pl0 : (uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ ≤
      (dareLowerBound₀Prime A C Q lamU)⁻¹ := hPl0'_pd.inv_le_inv hPl0'_le
  have hPl0_lhs_pd : ((uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ +
      (1 : ℝ) • (Cᵀ * R⁻¹ * Cᵀᵀ)).PosDef := by
    have hPl0_pd : (uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1).PosDef :=
      Matrix.posDef_of_posDef_of_posSemidef_sub hPl0'_pd (Matrix.le_iff.mp hPl0'_le)
    exact posDef_add_smul_mul_posSemidef_mul_transpose
      hPl0_pd.inv hR.inv.posSemidef Cᵀ zero_le_one
  have hstep_le : (uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ +
      (1 : ℝ) • (Cᵀ * R⁻¹ * Cᵀᵀ) ≤
      (dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C := by
    rw [one_smul, Matrix.transpose_transpose]
    rw [Matrix.le_iff] at hinv_Pl0 ⊢
    have hrew : ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C) -
        ((uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ + Cᵀ * R⁻¹ * C) =
        (dareLowerBound₀Prime A C Q lamU)⁻¹ -
          (uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ := by
      abel
    rw [hrew]
    exact hinv_Pl0
  have hinv2 := hPl0_lhs_pd.inv_le_inv hstep_le
  have hmid_le_Pl1 : A * ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C)⁻¹ * Aᵀ + Q ≤
      uarerLowerBound₁ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 := by
    rw [uarerLowerBound₁_def, hA1, Matrix.transpose_transpose]
    simp only [one_smul]
    rw [Matrix.le_iff] at hinv2 ⊢
    have hrew : (A * ((uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ +
        Cᵀ * R⁻¹ * Cᵀᵀ)⁻¹ * Aᵀ + Q) -
        (A * ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C)⁻¹ * Aᵀ + Q) =
        A * (((uarerLowerBound₀ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)⁻¹ +
          Cᵀ * R⁻¹ * Cᵀᵀ)⁻¹ -
          ((dareLowerBound₀Prime A C Q lamU)⁻¹ + Cᵀ * R⁻¹ * C)⁻¹) * Aᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hrew]
    simpa using hinv2.mul_mul_conjTranspose_same A
  exact hPlf_le_mid.trans (hmid_le_Pl1.trans hPl1_le)

/-- **Theorem 2 (Section 6.1), optimal noise covariance characterization**:
if `RStar` minimizes a scalar cost function `cost : Matrix ny ny ℝ → ℝ` over the LMI feasible
set `{R | IsFeasibleNoiseCov A C Q lamU Plf R}`, then `RStar` satisfies the spectrum bound and
block LMI constraints and every steady-state DARE covariance `P` for `(A, C, Q, RStar)` satisfies
`Plf ≤ P`. -/
theorem dare_optimal_noiseCov_lower_bound [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {Plf : Matrix nx nx ℝ} {RStar : Matrix ny ny ℝ}
    {P : Matrix nx nx ℝ} {lamU : ℝ} {cost : Matrix ny ny ℝ → ℝ}
    (hC : C ≠ 0) (hQ : Q.PosSemidef) (hlamU : 0 < lamU)
    (hφ'_pos : 0 < darePhiPrime A C Q lamU)
    (hAunit : IsUnit A) (hPlfQ : (Plf - Q).PosDef)
    (hopt : IsFeasibleNoiseCov A C Q lamU Plf RStar ∧
      ∀ R, IsFeasibleNoiseCov A C Q lamU Plf R → cost RStar ≤ cost R)
    (hsol : IsDARESolution A C Q RStar P) :
    (lamU⁻¹ • (1 : Matrix ny ny ℝ) ≤ RStar) ∧
    (Matrix.fromBlocks (dareLmiBlock₁₁ A C Q lamU Plf) Cᵀ C RStar).PosSemidef ∧
    Plf ≤ P := by
  refine ⟨hopt.1.2.1, hopt.1.2.2, ?_⟩
  exact dare_lower_bound_of_isFeasibleNoiseCov hC hQ hlamU hφ'_pos hAunit hPlfQ hopt.1 hsol

end Theorem2

/-! ### 3. Section 6.2: Feasible Covariance Interval `[P^{lb}, P^{ub}]` (`R = 0` and `R = ∞`) -/

section FeasibleCovarianceBounds

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Zero-noise (`R = 0`) Riccati operator from Section 6.2:
`P ↦ A (P - P Cᵀ (C P Cᵀ)⁻¹ C P) Aᵀ + Q`. -/
noncomputable def zeroNoiseRiccatiStep (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  A * (P - P * Cᵀ * (C * P * Cᵀ)⁻¹ * C * P) * Aᵀ + Q

/-- Zero-noise DARE predicate (`P^{lb}`, Section 6.2):
`P^{lb} ⪰ 0`, `C P^{lb} Cᵀ ≻ 0`, and
`P^{lb} = A (P^{lb} - P^{lb} Cᵀ (C P^{lb} Cᵀ)⁻¹ C P^{lb}) Aᵀ + Q`. -/
def IsZeroNoiseDARE (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    (Plb : Matrix nx nx ℝ) : Prop :=
  Plb.PosSemidef ∧ (C * Plb * Cᵀ).PosDef ∧ Plb = zeroNoiseRiccatiStep A C Q Plb

/-- Infinite-noise (`R = ∞`) discrete Lyapunov predicate (`P^{ub}`, Section 6.2):
`P^{ub} ⪰ 0` and `P^{ub} = A P^{ub} Aᵀ + Q`. -/
def IsInfiniteNoiseLyapunov (A : Matrix nx nx ℝ) (Q : Matrix nx nx ℝ)
    (Pub : Matrix nx nx ℝ) : Prop :=
  Pub.PosSemidef ∧ Pub = A * Pub * Aᵀ + Q

/-- Existence and uniqueness of `P^{ub}` when `A` is Schur stable and `Q ⪰ 0` (Section 6.2). -/
theorem existsUnique_infiniteNoiseLyapunov {A : Matrix nx nx ℝ} {Q : Matrix nx nx ℝ}
    (hA : A.IsSchurStable) (hQ : Q.PosSemidef) :
    ∃! Pub : Matrix nx nx ℝ, IsInfiniteNoiseLyapunov A Q Pub := by
  have hAT : Aᵀ.IsSchurStable := hA.transpose
  refine ⟨Matrix.steinSeries Aᵀ Q, ⟨hAT.posSemidef_steinSeries hQ, ?_⟩, ?_⟩
  · have hstein := hAT.steinLinearMap_steinSeries Q
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at hstein
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp hstein
  · rintro Pub ⟨_, hPub⟩
    apply hAT.eq_steinSeries_of_steinLinearMap_eq
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    refine sub_eq_iff_eq_add.mpr ?_
    rw [add_comm]
    exact hPub

/-- **Upper covariance bound (`P ≤ P^{ub}`, Section 6.2)**: when `A` is Schur stable, `Q ⪰ 0`,
`R ≻ 0`, `P` solves the DARE, and `P^{ub}` solves `P^{ub} = A P^{ub} Aᵀ + Q`, we have
`P ≤ P^{ub}`. -/
theorem dare_le_infiniteNoiseLyapunov {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {P Pub : Matrix nx nx ℝ}
    (hA : A.IsSchurStable) (hR : R.PosDef)
    (hsol : IsDARESolution A C Q R P) (hPub : IsInfiniteNoiseLyapunov A Q Pub) :
    P ≤ Pub := by
  rw [isDARESolution_def] at hsol
  rcases hsol with ⟨hP, hres⟩
  rw [dareResidual_def] at hres
  have hS_pd : (R + C * P * Cᵀ).PosDef :=
    hR.add_posSemidef (hP.posSemidef.mul_mul_conjTranspose_same C)
  have hAT : Aᵀ.IsSchurStable := hA.transpose
  have hstein : Matrix.steinLinearMap Aᵀ (Pub - P) =
      (A * P * Cᵀ) * (R + C * P * Cᵀ)⁻¹ * (A * P * Cᵀ)ᵀ := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    have hP_eq : P = A * P * Aᵀ -
        A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q := by
      have h0 : A * P * Aᵀ - P - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q = 0 := hres
      have h1 : A * P * Aᵀ - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q - P = 0 := by
        calc A * P * Aᵀ - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q - P
            = A * P * Aᵀ - P - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q := by abel
          _ = 0 := h0
      exact (sub_eq_zero.mp h1).symm
    have hPsymm : Pᵀ = P := hP.isHermitian
    have hT : (A * P * Cᵀ)ᵀ = C * P * Aᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hPsymm, Matrix.mul_assoc]
    rw [hT]
    calc (Pub - P) - A * (Pub - P) * Aᵀ
        = Pub - P - (A * Pub - A * P) * Aᵀ := by rw [Matrix.mul_sub]
      _ = Pub - P - (A * Pub * Aᵀ - A * P * Aᵀ) := by rw [Matrix.sub_mul]
      _ = (Pub - A * Pub * Aᵀ) - (P - A * P * Aᵀ) := by abel
      _ = Q - (P - A * P * Aᵀ) := by
            have hPub_sub : Pub - A * Pub * Aᵀ = Q := by
              nth_rw 1 [hPub.2]
              abel
            rw [hPub_sub]
      _ = A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * (C * P * Aᵀ) := by
            nth_rw 1 [hP_eq]
            simp only [Matrix.mul_assoc]
            abel
  have heq : Pub - P = Matrix.steinSeries Aᵀ (Matrix.steinLinearMap Aᵀ (Pub - P)) :=
    hAT.eq_steinSeries_of_steinLinearMap_eq rfl
  rw [Matrix.le_iff, heq, hstein]
  exact hAT.posSemidef_steinSeries (hS_pd.inv.posSemidef.mul_mul_conjTranspose_same _)

omit [DecidableEq nx] in
/-- Zero-noise Riccati comparison: for any `R ≻ 0` and DARE solution `P` with `C P Cᵀ ≻ 0`,
`zeroNoiseRiccatiStep A C Q P ≤ P`. -/
theorem zeroNoiseRiccatiStep_le_of_isDARESolution {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hR : R.PosDef) (hCPC : (C * P * Cᵀ).PosDef) (hsol : IsDARESolution A C Q R P) :
    zeroNoiseRiccatiStep A C Q P ≤ P := by
  rw [isDARESolution_def] at hsol
  rcases hsol with ⟨hP, hres⟩
  rw [dareResidual_def] at hres
  have hle : C * P * Cᵀ ≤ R + C * P * Cᵀ := by
    rw [Matrix.le_iff]
    have hrew : (R + C * P * Cᵀ) - C * P * Cᵀ = R := by abel
    rw [hrew]
    exact hR.posSemidef
  have hinv_le : (R + C * P * Cᵀ)⁻¹ ≤ (C * P * Cᵀ)⁻¹ := hCPC.inv_le_inv hle
  have hP_eq : P = A * P * Aᵀ - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q := by
    have h0 : A * P * Aᵀ - P - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q = 0 := hres
    have h1 : A * P * Aᵀ - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q - P = 0 := by
      calc A * P * Aᵀ - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q - P
          = A * P * Aᵀ - P - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q := by abel
        _ = 0 := h0
    exact (sub_eq_zero.mp h1).symm
  have hPsymm : Pᵀ = P := hP.isHermitian
  have hT : (A * P * Cᵀ)ᵀ = C * P * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPsymm, Matrix.mul_assoc]
  rw [zeroNoiseRiccatiStep, Matrix.le_iff]
  have hrew : P - (A * (P - P * Cᵀ * (C * P * Cᵀ)⁻¹ * C * P) * Aᵀ + Q) =
      (A * P * Cᵀ) * ((C * P * Cᵀ)⁻¹ - (R + C * P * Cᵀ)⁻¹) * (A * P * Cᵀ)ᵀ := by
    nth_rw 1 [hP_eq]
    rw [hT]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hrew]
  exact (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same _

/-- When `C` is square and invertible (`IsUnit C`), the unique zero-noise DARE solution is
`P^{lb} = Q` and satisfies `P^{lb} ≤ P` for every `R ≻ 0` DARE solution `P` (Section 6.2 &
Section 7, where `C = 2 I` gives `P^{lb} = I`). -/
theorem zeroNoiseDARE_eq_Q_and_le_dare_of_isUnit {A : Matrix nx nx ℝ} {C : Matrix nx nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix nx nx ℝ} {Plb P : Matrix nx nx ℝ}
    (hCunit : IsUnit C) (hR : R.PosDef)
    (hPlb : IsZeroNoiseDARE A C Q Plb) (hsol : IsDARESolution A C Q R P) :
    Plb = Q ∧ Plb ≤ P := by
  have hCTunit : IsUnit Cᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hCunit
  rcases hPlb with ⟨_, hCPC, hPlb_eq⟩
  have hcancel : Plb - Plb * Cᵀ * (C * Plb * Cᵀ)⁻¹ * C * Plb = 0 := by
    have hP_unit : IsUnit Plb := by
      have hdet : IsUnit (C * Plb * Cᵀ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hCPC.isUnit
      rw [Matrix.det_mul, Matrix.det_mul, isUnit_iff_ne_zero] at hdet
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0
      apply hdet
      simp [h0]
    have hinv : (C * Plb * Cᵀ)⁻¹ = (Cᵀ)⁻¹ * Plb⁻¹ * C⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc (C * Plb * Cᵀ) * ((Cᵀ)⁻¹ * Plb⁻¹ * C⁻¹)
          = (C * Plb) * (Cᵀ * (Cᵀ)⁻¹) * Plb⁻¹ * C⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (C * Plb) * Plb⁻¹ * C⁻¹ := by
            rw [Matrix.mul_nonsing_inv Cᵀ ((Matrix.isUnit_iff_isUnit_det Cᵀ).mp hCTunit),
              Matrix.mul_one]
        _ = C * (Plb * Plb⁻¹) * C⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C * C⁻¹ := by
            rw [Matrix.mul_nonsing_inv Plb ((Matrix.isUnit_iff_isUnit_det Plb).mp hP_unit),
              Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hCunit)
    rw [hinv]
    have hprod : Plb * Cᵀ * ((Cᵀ)⁻¹ * Plb⁻¹ * C⁻¹) * C * Plb = Plb := by
      calc Plb * Cᵀ * ((Cᵀ)⁻¹ * Plb⁻¹ * C⁻¹) * C * Plb
          = Plb * (Cᵀ * (Cᵀ)⁻¹) * Plb⁻¹ * (C⁻¹ * C) * Plb := by simp only [Matrix.mul_assoc]
        _ = (Plb * Plb⁻¹) * Plb := by
            rw [Matrix.mul_nonsing_inv Cᵀ ((Matrix.isUnit_iff_isUnit_det Cᵀ).mp hCTunit),
              Matrix.mul_one,
              Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hCunit),
              Matrix.mul_one]
        _ = Plb := by
            rw [Matrix.mul_nonsing_inv Plb ((Matrix.isUnit_iff_isUnit_det Plb).mp hP_unit),
              Matrix.one_mul]
    rw [hprod, sub_self]
  have hPlbQ : Plb = Q := by
    rw [hPlb_eq, zeroNoiseRiccatiStep, hcancel, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  refine ⟨hPlbQ, ?_⟩
  rw [hPlbQ]
  rw [isDARESolution_def] at hsol
  rcases hsol with ⟨hP, hres⟩
  have hres' : uarerResidual (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 P = 0 := by
    rw [uarerResidual_one_eq_dareResidual]; exact hres
  have hwood := uarer_woodbury_form zero_lt_one hR
    ((isUARERSolution_def (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 P).mpr ⟨hP, hres'⟩)
  have hM_pd : (P⁻¹ + (1 : ℝ) • (Cᵀ * R⁻¹ * Cᵀᵀ)).PosDef :=
    posDef_add_smul_mul_posSemidef_mul_transpose hP.inv hR.inv.posSemidef Cᵀ zero_le_one
  rw [Matrix.le_iff]
  have hrew : P - Q =
      ((Aᵀ - (1 : Matrix nx nx ℝ)) + (1 : Matrix nx nx ℝ))ᵀ *
        (P⁻¹ + (Cᵀ * R⁻¹ * Cᵀᵀ))⁻¹ *
        ((Aᵀ - (1 : Matrix nx nx ℝ)) + (1 : Matrix nx nx ℝ)) := by
    have h0 := congrArg (· - Q) hwood
    simpa [one_smul] using h0.symm
  rw [hrew]
  simpa using hM_pd.inv.posSemidef.conjTranspose_mul_mul_same
    ((Aᵀ - (1 : Matrix nx nx ℝ)) + (1 : Matrix nx nx ℝ))

omit [Fintype nx] [DecidableEq nx] in
/-- **Convex combination in `[P^{lb}, P^{ub}]` (Section 6.2 & Section 7)**: for any `t ∈ [0, 1]`,
`P_l^f := (1 - t) • P^{lb} + t • P^{ub}` lies in the Loewner interval `[P^{lb}, P^{ub}]`
whenever `P^{lb} ≤ P^{ub}`. -/
theorem convex_comb_mem_covariance_interval {Plb Pub : Matrix nx nx ℝ}
    (hord : Plb ≤ Pub) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Plb ≤ (1 - t) • Plb + t • Pub ∧ (1 - t) • Plb + t • Pub ≤ Pub := by
  rw [Matrix.le_iff] at hord
  constructor
  · rw [Matrix.le_iff]
    have hrew : ((1 - t) • Plb + t • Pub) - Plb = t • (Pub - Plb) := by
      ext i j; simp; ring
    rw [hrew]
    exact hord.smul ht0
  · rw [Matrix.le_iff]
    have hrew : Pub - ((1 - t) • Plb + t • Pub) = (1 - t) • (Pub - Plb) := by
      ext i j; simp; ring
    rw [hrew]
    exact hord.smul (sub_nonneg.mpr ht1)

end FeasibleCovarianceBounds

/-! ### 4. Section 7: Diagonal Covariance Specialization, `ℓ₁` Cost, and Non-Vacuity Witness -/

section DiagonalAndWitness

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Finite ny] [DecidableEq ny]

omit [Finite ny] in
private lemma isHermitian_diagonal (d : ny → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
  split_ifs with h1 h2 <;> simp_all

omit [Finite ny] in
private lemma dotProduct_diagonal_mulVec [Fintype ny] (d : ny → ℝ) (x : ny → ℝ) :
    x ⬝ᵥ ((Matrix.diagonal d) *ᵥ x) = ∑ i : ny, d i * x i ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positive semidefiniteness of a real diagonal matrix `Matrix.diagonal d` holds if and only
if every diagonal entry is non-negative. -/
theorem posSemidef_diagonal_iff (d : ny → ℝ) :
    (Matrix.diagonal d).PosSemidef ↔ ∀ i, 0 ≤ d i := by
  cases nonempty_fintype ny
  constructor
  · intro h i
    have hquad := h.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
    simp only [star_trivial] at hquad
    rw [dotProduct_diagonal_mulVec] at hquad
    simpa [Pi.single_apply] using hquad
  · intro hd
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_diagonal d) ?_
    intro x
    simp only [star_trivial, dotProduct_diagonal_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg (x i))

/-- Positive definiteness of a real diagonal matrix `Matrix.diagonal d` holds if and only if
every diagonal entry is strictly positive. -/
theorem posDef_diagonal_iff (d : ny → ℝ) :
    (Matrix.diagonal d).PosDef ↔ ∀ i, 0 < d i := by
  cases nonempty_fintype ny
  constructor
  · intro h i
    have hne : (Pi.single i (1 : ℝ) : ny → ℝ) ≠ 0 := by
      intro h0
      have h0i := congrFun h0 i
      simp at h0i
    have hquad := h.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hquad
    rw [dotProduct_diagonal_mulVec] at hquad
    simpa [Pi.single_apply] using hquad
  · intro hd
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_diagonal d) ?_
    intro x hx
    simp only [star_trivial, dotProduct_diagonal_mulVec]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg (x i)))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Componentwise characterization of `lamU⁻¹ • I ≤ Matrix.diagonal d` (Section 7). -/
theorem smul_one_le_diagonal_iff (c : ℝ) (d : ny → ℝ) :
    c • (1 : Matrix ny ny ℝ) ≤ Matrix.diagonal d ↔ ∀ i, c ≤ d i := by
  rw [Matrix.le_iff]
  have hdiff : Matrix.diagonal d - c • (1 : Matrix ny ny ℝ) =
      Matrix.diagonal (fun i ↦ d i - c) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hdiff, posSemidef_diagonal_iff]
  simp [sub_nonneg]

omit [Finite ny] in
/-- Diagonal specialization of `IsFeasibleNoiseCov` (Section 6, Remarks 2 & Section 7): when
`R = Matrix.diagonal d`, feasibility reduces to `∀ i, lamU⁻¹ ≤ d i` and the LMI
`[T₁, Cᵀ; C, diag(d)] ⪰ 0`. -/
theorem isFeasibleNoiseCov_diagonal_iff [Fintype ny] [Nonempty nx]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ) {lamU : ℝ} (hlamU : 0 < lamU)
    (Plf : Matrix nx nx ℝ) (d : ny → ℝ) :
    IsFeasibleNoiseCov A C Q lamU Plf (Matrix.diagonal d) ↔
      (∀ i, lamU⁻¹ ≤ d i) ∧
      (Matrix.fromBlocks (dareLmiBlock₁₁ A C Q lamU Plf) Cᵀ C (Matrix.diagonal d)).PosSemidef := by
  rw [isFeasibleNoiseCov_def, posDef_diagonal_iff, smul_one_le_diagonal_iff]
  refine ⟨fun ⟨_, hlb, hlmi⟩ ↦ ⟨hlb, hlmi⟩, fun ⟨hlb, hlmi⟩ ↦ ⟨fun i ↦ ?_, hlb, hlmi⟩⟩
  exact lt_of_lt_of_le (inv_pos.mpr hlamU) (hlb i)

omit [Finite ny] in
/-- **`ℓ₁`-norm trace cost identity (Section 7)**: for non-negative sensor
noise variances `d : ny → ℝ`, `Matrix.trace (Matrix.diagonal d) = ∑ i, |d i|`. -/
theorem trace_diagonal_eq_l1 [Fintype ny] {d : ny → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Matrix.trace (Matrix.diagonal d) = ∑ i, |d i| := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
  exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hd i)).symm

omit [Finite ny] [DecidableEq ny] in
/-- **Additive synthetic privacy noise decomposition (Section 7)**: when the designed
measurement covariance `R = R_a + R_s` satisfies `R_a ≤ R`, the synthetic noise covariance
`R_s = R - R_a` is positive semidefinite. -/
theorem synthetic_noise_posSemidef {Ra Rs : Matrix ny ny ℝ} (hRa : Ra ≤ Ra + Rs) :
    Rs.PosSemidef := by
  rw [Matrix.le_iff] at hRa
  simpa using hRa

/-! #### Concrete `Fin 2` Non-Vacuity Witness (Section 7 Structure) -/

/-- State transition matrix `A = diag(1/2, 3/4)` for a `Fin 2` linear-Gaussian filtering
system following Section 7 (`Q = I`, `C = 2 I`, `λ_u^f = 3/100`). -/
noncomputable def witnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1 / 2 : ℝ), (3 / 4 : ℝ)]

/-- Measurement matrix `C = 2 I` on `Fin 2`. -/
noncomputable def witnessC : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Process noise covariance `Q = I` on `Fin 2`. -/
noncomputable def witnessQ : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Prescribed lower bound `P_l^f = (1/16) • (P^{ub} + 15 P^{lb}) = diag(49/48, 121/112)` on
`Fin 2` (Section 7 convex combination). -/
noncomputable def witnessPlf : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(49 / 48 : ℝ), (121 / 112 : ℝ)]

/-- **Non-vacuity witness for Theorem 2 (Section 6.1)**: on the `Fin 2` system
`(witnessA, witnessC, witnessQ)` with `λ_u^f = 3/100` and `P_l^f = diag(49/48, 121/112)`,
all hypotheses of `dare_lower_bound_of_isFeasibleNoiseCov` hold simultaneously and
`R = 1000 • I` is strictly feasible (`IsFeasibleNoiseCov`). -/
theorem fin2_thm2_feasible_witness :
    witnessC ≠ 0 ∧
    witnessQ.PosSemidef ∧
    (0 : ℝ) < 3 / 100 ∧
    0 < darePhiPrime witnessA witnessC witnessQ (3 / 100) ∧
    IsUnit witnessA ∧
    (witnessPlf - witnessQ).PosDef ∧
    IsFeasibleNoiseCov witnessA witnessC witnessQ (3 / 100) witnessPlf
      ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hC : witnessC ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    norm_num [witnessC] at h00
  have hQ : witnessQ.PosSemidef := Matrix.PosDef.one.posSemidef
  have hlam : (0 : ℝ) < 3 / 100 := by norm_num
  have hφ'_pos : 0 < darePhiPrime witnessA witnessC witnessQ (3 / 100) :=
    lt_of_lt_of_le zero_lt_one (one_le_darePhiPrime_of_one_le_Q hC hlam le_rfl)
  have hAunit : IsUnit witnessA := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp only [witnessA, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hPlfQ : (witnessPlf - witnessQ).PosDef := by
    have heq : witnessPlf - witnessQ = Matrix.diagonal ![(1 / 48 : ℝ), (9 / 112 : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [witnessPlf, witnessQ] <;> norm_num
    rw [heq, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hR_pd : ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hR_lb : (3 / 100 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      (1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff]
    have hrew : (1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (3 / 100 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        ((1000 : ℝ) - (3 / 100 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sub_smul]
    rw [hrew]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hPl0'_ge1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      dareLowerBound₀Prime witnessA witnessC witnessQ (3 / 100) := by
    rw [dareLowerBound₀Prime_def, Matrix.le_iff]
    have hinner : ((darePhiPrime witnessA witnessC witnessQ (3 / 100))⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (3 / 100 : ℝ) • (witnessCᵀ * witnessC)).PosDef := by
      have h := posDef_add_smul_mul_posSemidef_mul_transpose
        (δ := (3 / 100 : ℝ))
        (Matrix.PosDef.one.smul (inv_pos.mpr hφ'_pos))
        (Matrix.PosDef.one (n := Fin 2)).posSemidef witnessCᵀ (by norm_num)
      simpa [Matrix.mul_one, Matrix.transpose_transpose] using h
    have hrew : (witnessA * ((darePhiPrime witnessA witnessC witnessQ (3 / 100))⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (3 / 100 : ℝ) • (witnessCᵀ * witnessC))⁻¹ * witnessAᵀ + witnessQ) -
        (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        witnessA * ((darePhiPrime witnessA witnessC witnessQ (3 / 100))⁻¹ •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (3 / 100 : ℝ) • (witnessCᵀ * witnessC))⁻¹ * witnessAᵀ := by
      simp [witnessQ]
    rw [hrew]
    exact hinner.inv.posSemidef.mul_mul_conjTranspose_same witnessA
  have hPl0'_inv_le1 : (dareLowerBound₀Prime witnessA witnessC witnessQ (3 / 100))⁻¹ ≤
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa using Matrix.PosDef.one.inv_le_inv hPl0'_ge1
  have hA_term : (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      witnessAᵀ * (witnessPlf - witnessQ)⁻¹ * witnessA := by
    have heq : witnessPlf - witnessQ = Matrix.diagonal ![(1 / 48 : ℝ), (9 / 112 : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [witnessPlf, witnessQ] <;> norm_num
    have hinv : (witnessPlf - witnessQ)⁻¹ = Matrix.diagonal ![(48 : ℝ), (112 / 9 : ℝ)] := by
      rw [heq]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Matrix.mul_apply]
    rw [hinv]
    have hleft : witnessAᵀ * Matrix.diagonal ![(48 : ℝ), (112 / 9 : ℝ)] =
        Matrix.diagonal ![(24 : ℝ), (28 / 3 : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessA, Matrix.diagonal, Matrix.mul_apply]
      · norm_num
      · norm_num
    rw [hleft]
    have hprod : Matrix.diagonal ![(24 : ℝ), (28 / 3 : ℝ)] * witnessA =
        Matrix.diagonal ![(12 : ℝ), (7 : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessA, Matrix.diagonal, Matrix.mul_apply] <;> norm_num
    rw [hprod, smul_one_le_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hschur : witnessCᵀ * ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * witnessC ≤
      dareLmiBlock₁₁ witnessA witnessC witnessQ (3 / 100) witnessPlf := by
    rw [dareLmiBlock₁₁_def]
    have hC_term : witnessCᵀ * ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * witnessC =
        (4 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [inv_smul_one (by norm_num)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [witnessC, Matrix.mul_apply]
      · norm_num
      · norm_num
    rw [hC_term]
    rw [Matrix.le_iff] at hA_term hPl0'_inv_le1 ⊢
    have hrew : (witnessAᵀ * (witnessPlf - witnessQ)⁻¹ * witnessA -
        (dareLowerBound₀Prime witnessA witnessC witnessQ (3 / 100))⁻¹) -
        (4 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (witnessAᵀ * (witnessPlf - witnessQ)⁻¹ * witnessA -
          (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (dareLowerBound₀Prime witnessA witnessC witnessQ (3 / 100))⁻¹) +
        (6 - 4 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hrew]
    exact (hA_term.add hPl0'_inv_le1).add (Matrix.PosSemidef.one.smul (by norm_num))
  have hlmi : (Matrix.fromBlocks (dareLmiBlock₁₁ witnessA witnessC witnessQ (3 / 100) witnessPlf)
      witnessCᵀ witnessC ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef :=
    (fromBlocks_lmi_iff_quadOverLin_le hR_pd).mpr hschur
  refine ⟨hC, hQ, hlam, hφ'_pos, hAunit, hPlfQ, ?_⟩
  rw [isFeasibleNoiseCov_def]
  exact ⟨hR_pd, hR_lb, hlmi⟩

/-- **End-to-end non-vacuity corollary on `Fin 2`**: the `Fin 2` linear-Gaussian system
`(witnessA, witnessC, witnessQ)` with `R = 1000 • I` admits an explicit positive-definite
steady-state DARE covariance `P = diag(p₀, p₁)`, and `dare_lower_bound_of_isFeasibleNoiseCov`
certifies `witnessPlf ≤ P`. -/
theorem fin2_thm2_lower_bound_witness :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      IsDARESolution witnessA witnessC witnessQ
        ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) P ∧
      witnessPlf ≤ P := by
  let p₀ : ℝ := uarerQuadRoot 746 8 2000
  let p₁ : ℝ := uarerQuadRoot (867 / 2) 8 2000
  have hp₀_pos : 0 < p₀ := uarerQuadRoot_pos (by norm_num) (Or.inl (by norm_num))
  have hp₁_pos : 0 < p₁ := uarerQuadRoot_pos (by norm_num) (Or.inl (by norm_num))
  have hp₀_quad : 4 * p₀ ^ 2 + 746 * p₀ - 1000 = 0 := by
    have h1 : 8 * p₀ = -746 + Real.sqrt (746 ^ 2 + 8 * 2000) := by
      dsimp only [p₀]; rw [uarerQuadRoot_def, mul_div_cancel₀ _ (by norm_num)]
    have h2 : (8 * p₀ + 746) ^ 2 = 746 ^ 2 + 8 * 2000 := by
      rw [show 8 * p₀ + 746 = Real.sqrt (746 ^ 2 + 8 * 2000) by linarith]
      exact Real.sq_sqrt (by norm_num)
    linarith
  have hp₁_quad : 4 * p₁ ^ 2 + (867 / 2) * p₁ - 1000 = 0 := by
    have h1 : 8 * p₁ = -(867 / 2) + Real.sqrt ((867 / 2) ^ 2 + 8 * 2000) := by
      dsimp only [p₁]; rw [uarerQuadRoot_def, mul_div_cancel₀ _ (by norm_num)]
    have h2 : (8 * p₁ + 867 / 2) ^ 2 = (867 / 2) ^ 2 + 8 * 2000 := by
      rw [show 8 * p₁ + 867 / 2 = Real.sqrt ((867 / 2) ^ 2 + 8 * 2000) by linarith]
      exact Real.sq_sqrt (by norm_num)
    linarith
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![p₀, p₁]
  have hP_pd : P.PosDef := by
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> assumption
  have hS_inv : ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      witnessC * P * witnessCᵀ)⁻¹ =
      Matrix.diagonal ![(1000 + 4 * p₀)⁻¹, (1000 + 4 * p₁)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessC, P, Matrix.diagonal, Matrix.mul_apply] <;>
      field_simp [show (1000 : ℝ) + 4 * p₀ ≠ 0 by linarith,
        show (1000 : ℝ) + 4 * p₁ ≠ 0 by linarith] <;>
      ring
  have hP_res : dareResidual witnessA witnessC witnessQ
      ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) P = 0 := by
    rw [dareResidual_def, hS_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessA, witnessC, witnessQ, P, Matrix.diagonal, Matrix.mul_apply]
    · field_simp [show (1000 : ℝ) + 4 * p₀ ≠ 0 by linarith]
      ring_nf
      linarith [hp₀_quad]
    · field_simp [show (1000 : ℝ) + 4 * p₁ ≠ 0 by linarith]
      ring_nf
      linarith [hp₁_quad]
  have hP_sol : IsDARESolution witnessA witnessC witnessQ
      ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) P :=
    (isDARESolution_def _ _ _ _ _).mpr ⟨hP_pd, hP_res⟩
  obtain ⟨hC, hQ, hlam, hφ'_pos, hAunit, hPlfQ, hfeas⟩ := fin2_thm2_feasible_witness
  have hPlf_le : witnessPlf ≤ P :=
    dare_lower_bound_of_isFeasibleNoiseCov hC hQ hlam hφ'_pos hAunit hPlfQ hfeas hP_sol
  exact ⟨P, hP_sol, hPlf_le⟩

end DiagonalAndWitness

end

end Papers.arxiv_2003_06029
