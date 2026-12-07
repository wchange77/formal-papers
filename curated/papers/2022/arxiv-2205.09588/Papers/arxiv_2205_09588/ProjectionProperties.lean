module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Evron, Edward Moroshko, Rachel Ward,
   Nati Srebro, Daniel Soudry, "How catastrophic can catastrophic forgetting be in linear
   regression?", arXiv:2205.09588 (v1), https://arxiv.org/abs/2205.09588. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09588.ForgettingDynamics

/-!
# Spectral Norm Properties, Projection Properties, and Eq. (`eq:forgetting-projection`) Erratum

This module formalizes Appendix A.2 (`prop:norms` and `prop:projections` of
`90_supplement.tex`) and proves the `d = 4, T = 3, k = 3` counterexample to equality in
Eq. (`eq:forgetting-projection`) (`03_forgetting.tex:195–217`).

## Main declarations

* `Papers.arxiv_2205_09588.opNorm_eq_singularValues_zero`,
  `Papers.arxiv_2205_09588.opNorm_adjoint_eq`,
  `Papers.arxiv_2205_09588.opNorm_add_le`,
  `Papers.arxiv_2205_09588.opNorm_sum_sq_le_card_mul_sum_opNorm_sq`,
  `Papers.arxiv_2205_09588.opNorm_comp_le`,
  `Papers.arxiv_2205_09588.opNorm_isometry_comp_eq`,
  `Papers.arxiv_2205_09588.opNorm_comp_adjoint_isometry_eq`,
  `Papers.arxiv_2205_09588.opNorm_isometry_comp_adjoint_isometry_eq`: spectral norm properties
  (`prop:norms` 1–6).
* `Papers.arxiv_2205_09588.norm_sub_starProjection_eq_iInf`,
  `Papers.arxiv_2205_09588.starProjection_adjoint_eq`,
  `Papers.arxiv_2205_09588.starProjection_comp_self`,
  `Papers.arxiv_2205_09588.id_sub_starProjection_eq`,
  `Papers.arxiv_2205_09588.norm_id_sub_starProjection_apply_sq`,
  `Papers.arxiv_2205_09588.norm_starProjection_apply_le_and_eq_iff`,
  `Papers.arxiv_2205_09588.singularValues_starProjection`,
  `Papers.arxiv_2205_09588.norm_starProjection_eq_one_iff`: orthogonal projection properties
  (`prop:projections` 1–7).
* `Papers.arxiv_2205_09588.worstCaseForgetting_identity_three_le`,
  `Papers.arxiv_2205_09588.opNorm_sup_identity_three_ge`,
  `Papers.arxiv_2205_09588.worstCaseForgetting_identity_three_lt_opNorm_sup`: global upper bound
  `≤ 7 / 32` and explicit `d = 4, T = 3, k = 3` counterexample (`42 / 192 < 43 / 192`) disproving
  equality in Eq. (`eq:forgetting-projection`).

## Source correspondence

* `90_supplement.tex`: `prop:norms` (lines 99–138),
  `prop:projections` (lines 148–185).
* `03_forgetting.tex`: Eq. (`eq:forgetting-projection`)
  (lines 195–217).

## Formalization Notes

* Eq. (`eq:forgetting-projection`) (`03_forgetting.tex:195–217`) claims equality between
  `worstCaseForgetting d τ k` and the supremum over subspaces `P` of
  `(1 / k) ∑_{t < k} ‖(I - P_{τ(t)}) P_{τ(k)} ⋯ P_{τ(1)}‖²`. For `d = 4, T = 3, k = 3` and
  `τ = identityOrdering`, `worstCaseForgetting_identity_three_lt_opNorm_sup` proves strict
  inequality `worstCaseForgetting 4 τ 3 ≤ 7 / 32 < 43 / 192 ≤ sup_P ...`.
-/

public section

namespace Papers.arxiv_2205_09588

open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### Spectral norm and orthogonal projection properties (`prop:norms`, `prop:projections`) -/

section NormAndProjectionProperties

/-- Property `prop:norms` (1) (`90_supplement.tex:106–116`): in finite dimension, the spectral
operator norm equals the largest singular value `σ₀`. -/
theorem opNorm_eq_singularValues_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →L[ℝ] F) :
    ‖A‖ = (A : E →ₗ[ℝ] F).singularValues 0 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (LinearMap.singularValues_nonneg _ 0) fun x ↦ ?_
    let L : E →ₗ[ℝ] F := (A : E →ₗ[ℝ] F)
    let idx := Fin (Module.finrank ℝ E)
    set v : OrthonormalBasis idx ℝ E := L.rightSingularBasis
    have hexp : L x = ∑ i : idx, ⟪v i, x⟫_ℝ • L (v i) := by
      conv_lhs => rw [← v.sum_repr' x]
      simp [map_sum, map_smul]
    have hsq : ‖L x‖ ^ 2 ≤ (L.singularValues 0 * ‖x‖) ^ 2 := by
      have hinner : ⟪L x, L x⟫_ℝ = ∑ i : idx, L.singularValues i ^ 2 * ⟪v i, x⟫_ℝ ^ 2 := by
        calc ⟪L x, L x⟫_ℝ = ⟪∑ i : idx, ⟪v i, x⟫_ℝ • L (v i), L x⟫_ℝ := by rw [← hexp]
          _ = ∑ i : idx, ⟪⟪v i, x⟫_ℝ • L (v i), L x⟫_ℝ := sum_inner _ _ _
          _ = ∑ i : idx, L.singularValues i ^ 2 * ⟪v i, x⟫_ℝ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_left]
              have hi := LinearMap.inner_apply_rightSingularBasis (A := L) i x
              simp only [RCLike.ofReal_real_eq_id, id_eq] at hi
              change ⟪v i, x⟫_ℝ * ⟪L (v i), L x⟫_ℝ = _
              rw [hi]
              ring
      have hle : ∑ i : idx, L.singularValues i ^ 2 * ⟪v i, x⟫_ℝ ^ 2 ≤
          ∑ i : idx, L.singularValues 0 ^ 2 * ⟪v i, x⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (LinearMap.sq_singularValues_antitone L (Nat.zero_le (i : ℕ))) (sq_nonneg _)
      rw [← real_inner_self_eq_norm_sq, hinner]
      calc ∑ i : idx, L.singularValues i ^ 2 * ⟪v i, x⟫_ℝ ^ 2
          ≤ ∑ i : idx, L.singularValues 0 ^ 2 * ⟪v i, x⟫_ℝ ^ 2 := hle
        _ = L.singularValues 0 ^ 2 * ∑ i : idx, ⟪v i, x⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = L.singularValues 0 ^ 2 * ‖x‖ ^ 2 := by
            congr 1
            have hp := v.sum_inner_mul_inner x x
            simp only [real_inner_comm x, ← sq, real_inner_self_eq_norm_sq] at hp
            rw [← hp]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
        _ = (L.singularValues 0 * ‖x‖) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq
      (mul_nonneg (LinearMap.singularValues_nonneg L 0) (norm_nonneg x))).2
  · exact LinearMap.singularValues_le_of_norm_apply_le (norm_nonneg A)
      (fun x ↦ A.le_opNorm x) 0

/-- Property `prop:norms` (4) (`90_supplement.tex:124–127`): squared operator norm of a finite
sum is at most `card * ∑ ‖A i‖²`. -/
theorem opNorm_sum_sq_le_card_mul_sum_opNorm_sq {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s : Finset ι) (A : ι → (E →L[ℝ] F)) :
    ‖∑ i ∈ s, A i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖A i‖ ^ 2 := by
  let c : ℝ := (s.card : ℝ) * ∑ i ∈ s, ‖A i‖ ^ 2
  have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hop : ‖∑ i ∈ s, A i‖ ≤ Real.sqrt c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun v ↦ ?_
    have hsum := norm_sum_sq_le_card_mul_sum_norm_sq (𝕜 := ℝ) s (fun i ↦ A i v)
    have hle : (s.card : ℝ) * ∑ i ∈ s, ‖A i v‖ ^ 2 ≤ c * ‖v‖ ^ 2 := by
      calc (s.card : ℝ) * ∑ i ∈ s, ‖A i v‖ ^ 2
          ≤ (s.card : ℝ) * ∑ i ∈ s, (‖A i‖ * ‖v‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            exact pow_le_pow_left₀ (norm_nonneg _) ((A i).le_opNorm v) 2
        _ = c * ‖v‖ ^ 2 := by
            dsimp [c]
            simp_rw [mul_pow, ← Finset.sum_mul]
            ring
    have hsq : ‖(∑ i ∈ s, A i) v‖ ^ 2 ≤ (Real.sqrt c * ‖v‖) ^ 2 := by
      rw [sum_apply]
      calc ‖∑ i ∈ s, A i v‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖A i v‖ ^ 2 := hsum
        _ ≤ c * ‖v‖ ^ 2 := hle
        _ = (Real.sqrt c * ‖v‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc_nn]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg v))).2
  calc ‖∑ i ∈ s, A i‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = c := Real.sq_sqrt hc_nn

/-- Property `prop:norms` (6a) (`90_supplement.tex:132–137`): left composition with a linear
isometry preserves the spectral norm `‖V₁ ∘L A‖ = ‖A‖`. -/
theorem opNorm_isometry_comp_eq {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (V₁ : F →ₗᵢ[ℝ] G) (A : E →L[ℝ] F) :
    ‖V₁.toContinuousLinearMap ∘L A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      V₁.norm_map]
    exact A.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← V₁.norm_map (A x)]
    exact (V₁.toContinuousLinearMap ∘L A).le_opNorm x

/-- Property `prop:norms` (6b) (`90_supplement.tex:132–137`): right composition with the adjoint
of a linear isometry preserves the spectral norm `‖A ∘L V₂ᵀ‖ = ‖A‖`. -/
theorem opNorm_comp_adjoint_isometry_eq {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (A : G →L[ℝ] F) (V₂ : G →ₗᵢ[ℝ] E) :
    ‖A ∘L V₂.toContinuousLinearMap.adjoint‖ = ‖A‖ := by
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint
      (A ∘L V₂.toContinuousLinearMap.adjoint),
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    opNorm_isometry_comp_eq V₂ A.adjoint, LinearIsometryEquiv.norm_map]

/-- Property `prop:norms` (6c) (`90_supplement.tex:132–137`): simultaneous left/right isometry
invariance `‖V₁ ∘L A ∘L V₂ᵀ‖ = ‖A‖`. -/
theorem opNorm_isometry_comp_adjoint_isometry_eq {E F G H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (V₁ : F →ₗᵢ[ℝ] H) (A : G →L[ℝ] F) (V₂ : G →ₗᵢ[ℝ] E) :
    ‖V₁.toContinuousLinearMap ∘L A ∘L V₂.toContinuousLinearMap.adjoint‖ = ‖A‖ := by
  rw [opNorm_isometry_comp_eq V₁, opNorm_comp_adjoint_isometry_eq A V₂]

/-- Property `prop:norms` (2) (`90_supplement.tex:118–120`): transposition invariance of spectral
norm `‖A‖ = ‖Aᵀ‖`. -/
theorem opNorm_adjoint_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) :
    ‖A‖ = ‖A.adjoint‖ :=
  (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A).symm

/-- Property `prop:norms` (3) (`90_supplement.tex:121–123`): triangle inequality for spectral
norm `‖A + B‖ ≤ ‖A‖ + ‖B‖`. -/
theorem opNorm_add_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →L[ℝ] F) :
    ‖A + B‖ ≤ ‖A‖ + ‖B‖ :=
  norm_add_le A B

/-- Property `prop:norms` (5) (`90_supplement.tex:129–131`): submultiplicativity of spectral
norm `‖B ∘L A‖ ≤ ‖B‖ * ‖A‖`. -/
theorem opNorm_comp_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F →L[ℝ] G) (A : E →L[ℝ] F) :
    ‖B ∘L A‖ ≤ ‖B‖ * ‖A‖ :=
  ContinuousLinearMap.opNorm_comp_le B A

/-- Property `prop:projections` (1) (`90_supplement.tex:155–158`): geometric characterization
`‖v - P_K v‖ = ⨅ x : K, ‖v - x‖`. -/
theorem norm_sub_starProjection_eq_iInf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (v : E) :
    ‖v - K.starProjection v‖ = ⨅ x : K, ‖v - x‖ :=
  K.starProjection_minimal v

/-- Property `prop:projections` (2) (`90_supplement.tex:160`): symmetry `P_K = P_Kᵀ`. -/
theorem starProjection_adjoint_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    K.starProjection = K.starProjection.adjoint :=
  (_root_.isSelfAdjoint_starProjection K).adjoint_eq.symm

/-- Property `prop:projections` (3) (`90_supplement.tex:162–163`): idempotence
`P_K ∘L P_K = P_K`. -/
theorem starProjection_comp_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    K.starProjection ∘L K.starProjection = K.starProjection :=
  K.isIdempotentElem_starProjection.eq

/-- Property `prop:projections` (4) (`90_supplement.tex:165–167`): `I - P_K = P_{Kᗮ}` and
`(I - P_K) ∘L P_K = 0`. -/
theorem id_sub_starProjection_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    ContinuousLinearMap.id ℝ E - K.starProjection = Kᗮ.starProjection ∧
      (ContinuousLinearMap.id ℝ E - K.starProjection) ∘L K.starProjection = 0 := by
  refine ⟨(Submodule.starProjection_orthogonal K).symm, ?_⟩
  ext x
  simp [K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)]

/-- Property `prop:projections` (5) (`90_supplement.tex:169–175`):
`‖(I - P_K) v‖² = ⟪v, (I - P_K) v⟫_ℝ = ‖v‖² - ‖P_K v‖²`. -/
theorem norm_id_sub_starProjection_apply_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (v : E) :
    ‖(ContinuousLinearMap.id ℝ E - K.starProjection) v‖ ^ 2 =
        ⟪v, (ContinuousLinearMap.id ℝ E - K.starProjection) v⟫_ℝ ∧
      ‖(ContinuousLinearMap.id ℝ E - K.starProjection) v‖ ^ 2 =
        ‖v‖ ^ 2 - ‖K.starProjection v‖ ^ 2 := by
  have hidem : (ContinuousLinearMap.id ℝ E - K.starProjection)
      ((ContinuousLinearMap.id ℝ E - K.starProjection) v) =
      (ContinuousLinearMap.id ℝ E - K.starProjection) v := by
    rw [← Submodule.starProjection_orthogonal (U := K)]
    exact Kᗮ.starProjection_eq_self_iff.mpr (Kᗮ.starProjection_apply_mem v)
  have hsymm : IsSelfAdjoint (ContinuousLinearMap.id ℝ E - K.starProjection) := by
    rw [← Submodule.starProjection_orthogonal (U := K)]
    exact _root_.isSelfAdjoint_starProjection Kᗮ
  have h1 : ‖(ContinuousLinearMap.id ℝ E - K.starProjection) v‖ ^ 2 =
      ⟪v, (ContinuousLinearMap.id ℝ E - K.starProjection) v⟫_ℝ := by
    let Q := ContinuousLinearMap.id ℝ E - K.starProjection
    change ‖Q v‖ ^ 2 = ⟪v, Q v⟫_ℝ
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right Q v (Q v),
      hsymm.adjoint_eq, hidem]
  have h2 : ‖(ContinuousLinearMap.id ℝ E - K.starProjection) v‖ ^ 2 =
      ‖v‖ ^ 2 - ‖K.starProjection v‖ ^ 2 := by
    rw [h1, sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      real_inner_self_eq_norm_sq]
    have hK : ⟪v, K.starProjection v⟫_ℝ = ‖K.starProjection v‖ ^ 2 := by
      have hid := K.inner_starProjection_left_eq_right v (K.starProjection v)
      rw [K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v),
        real_inner_self_eq_norm_sq] at hid
      exact hid.symm
    linarith
  exact ⟨h1, h2⟩

/-- Property `prop:projections` (6) (`90_supplement.tex:177–178`): contraction `‖P_K v‖ ≤ ‖v‖`,
with equality iff `P_K v = v`. -/
theorem norm_starProjection_apply_le_and_eq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (v : E) :
    ‖K.starProjection v‖ ≤ ‖v‖ ∧ (‖K.starProjection v‖ = ‖v‖ ↔ K.starProjection v = v) := by
  refine ⟨K.norm_starProjection_apply_le v, ?_⟩
  constructor
  · intro heq
    have hsq := (norm_id_sub_starProjection_apply_sq K v).2
    rw [heq, sub_self, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact (sub_eq_zero.mp (by simpa using hsq)).symm
  · intro h
    rw [h]

/-- Property `prop:projections` (7a) (`90_supplement.tex:180–182`): every singular value of a
finite-dimensional orthogonal projection is either `1` or `0`. -/
theorem singularValues_starProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) (i : ℕ) :
    (K.starProjection : E →ₗ[ℝ] E).singularValues i = 1 ∨
      (K.starProjection : E →ₗ[ℝ] E).singularValues i = 0 := by
  by_cases hi : i < Module.finrank ℝ E
  · let P : E →ₗ[ℝ] E := (K.starProjection : E →ₗ[ℝ] E)
    let j : Fin (Module.finrank ℝ E) := ⟨i, hi⟩
    have hGram : (LinearMap.adjoint P ∘ₗ P) (P.rightSingularBasis j) =
        (P.singularValues i ^ 2) • P.rightSingularBasis j := by
      simpa [j, RCLike.ofReal_real_eq_id] using
        LinearMap.adjoint_comp_self_rightSingularBasis P j
    have hPP : (LinearMap.adjoint P ∘ₗ P) = P := by
      ext x
      rw [LinearMap.comp_apply, K.starProjection_isSymmetric.adjoint_eq]
      change K.starProjection (K.starProjection x) = K.starProjection x
      exact K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)
    rw [hPP] at hGram
    have hP2 : P (P (P.rightSingularBasis j)) = P (P.rightSingularBasis j) := by
      change K.starProjection (K.starProjection _) = K.starProjection _
      exact K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem _)
    have hpow : (P.singularValues i ^ 2 * P.singularValues i ^ 2) • P.rightSingularBasis j =
        (P.singularValues i ^ 2) • P.rightSingularBasis j := by
      calc (P.singularValues i ^ 2 * P.singularValues i ^ 2) • P.rightSingularBasis j
          = P (P (P.rightSingularBasis j)) := by rw [hGram, map_smul, hGram, smul_smul]
        _ = P (P.rightSingularBasis j) := hP2
        _ = (P.singularValues i ^ 2) • P.rightSingularBasis j := hGram
    have hscal : P.singularValues i ^ 2 * P.singularValues i ^ 2 = P.singularValues i ^ 2 :=
      smul_left_injective ℝ (P.rightSingularBasis.toBasis.ne_zero j) hpow
    have hfac : P.singularValues i ^ 2 = 1 ∨ P.singularValues i ^ 2 = 0 := by
      have hz : P.singularValues i ^ 2 * (P.singularValues i ^ 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hz with h0 | h1
      · exact Or.inr h0
      · exact Or.inl (sub_eq_zero.mp h1)
    rcases hfac with h1 | h0
    · left
      nlinarith [LinearMap.singularValues_nonneg P i]
    · right
      exact sq_eq_zero_iff.mp h0
  · right
    exact LinearMap.singularValues_of_finrank_le_right _ (not_lt.mp hi)

/-- Property `prop:projections` (7b) (`90_supplement.tex:180–182`): `‖P_K‖ = 1 ↔ P_K ≠ 0`. -/
theorem norm_starProjection_eq_one_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    ‖K.starProjection‖ = 1 ↔ K.starProjection ≠ 0 := by
  constructor
  · intro h1 h0
    rw [h0, norm_zero] at h1
    norm_num at h1
  · intro hne
    refine le_antisymm ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa using K.norm_starProjection_apply_le x
    · obtain ⟨x, hx⟩ : ∃ x : E, K.starProjection x ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (ContinuousLinearMap.ext h)
      have hx_pos : 0 < ‖K.starProjection x‖ := norm_pos_iff.mpr hx
      have hle := K.starProjection.le_opNorm (K.starProjection x)
      rw [K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)] at hle
      exact (le_mul_iff_one_le_left hx_pos).mp hle

end NormAndProjectionProperties

/-! ### Source Erratum 1: Counterexample to equality in Eq. (`eq:forgetting-projection`) -/

section EqForgettingProjectionErratum

private theorem starProjection_sum_norm_three_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (P : Fin 3 → Submodule ℝ E)
    {w : E} (hw : ‖w‖ ≤ 1) :
    ‖(ContinuousLinearMap.id ℝ E - (P 0).starProjection)
        ((P 2).starProjection ((P 1).starProjection ((P 0).starProjection w)))‖ ^ 2 +
      ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection)
        ((P 2).starProjection ((P 1).starProjection ((P 0).starProjection w)))‖ ^ 2 ≤
      21 / 32 := by
  let u₀ := (P 0).starProjection w
  let u₁ := (P 1).starProjection u₀
  let u₂ := (P 2).starProjection u₁
  let s : ℝ := ‖u₁‖ ^ 2
  let r : ℝ := ‖u₂‖ ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg _
  have hr_nn : 0 ≤ r := sq_nonneg _
  have hu₀_le : ‖u₀‖ ≤ 1 := ((P 0).norm_starProjection_apply_le w).trans hw
  have hu₀_sq_le : ‖u₀‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu₀_le
  have hs_le_u₀ : s ≤ ‖u₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((P 1).norm_starProjection_apply_le u₀) 2
  have hr_le_s : r ≤ s :=
    pow_le_pow_left₀ (norm_nonneg _) ((P 2).norm_starProjection_apply_le u₁) 2
  have hs_le_one : s ≤ 1 := hs_le_u₀.trans hu₀_sq_le
  have hpyth_res : ∀ (K : Submodule ℝ E) (v : E),
      ‖(ContinuousLinearMap.id ℝ E - K.starProjection) v‖ ^ 2 =
        ‖v‖ ^ 2 - ‖K.starProjection v‖ ^ 2 := fun K v ↦ by
    have hsplit : K.starProjection v + (ContinuousLinearMap.id ℝ E - K.starProjection) v = v := by
      simp
    have horth :
        ⟪K.starProjection v, (ContinuousLinearMap.id ℝ E - K.starProjection) v⟫_ℝ = 0 := by
      rw [← Submodule.starProjection_orthogonal (U := K)]
      exact (Submodule.mem_orthogonal K _).mp
        (Submodule.starProjection_apply_mem Kᗮ v) _ (Submodule.starProjection_apply_mem K v)
    have hpyth : ‖v‖ ^ 2 =
        ‖K.starProjection v‖ ^ 2 + ‖(ContinuousLinearMap.id ℝ E - K.starProjection) v‖ ^ 2 := by
      conv_lhs => rw [← hsplit, norm_add_sq_real, horth]
      ring
    linarith
  have hterm1_eq :
      ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2 =
        r - ‖(P 1).starProjection u₂‖ ^ 2 := hpyth_res (P 1) u₂
  have hterm0_eq :
      ‖(ContinuousLinearMap.id ℝ E - (P 0).starProjection) u₂‖ ^ 2 =
        r - ‖(P 0).starProjection u₂‖ ^ 2 := hpyth_res (P 0) u₂
  have h_p1u2_u1 : ⟪(P 1).starProjection u₂, u₁⟫_ℝ = r := by
    have h1 : ⟪(P 1).starProjection u₂, u₁⟫_ℝ = ⟪u₂, (P 1).starProjection u₁⟫_ℝ :=
      (P 1).inner_starProjection_left_eq_right u₂ u₁
    have h2 : (P 1).starProjection u₁ = u₁ :=
      (P 1).starProjection_eq_self_iff.mpr ((P 1).starProjection_apply_mem u₀)
    have h3 : ⟪u₂, u₁⟫_ℝ = ⟪(P 2).starProjection u₁, u₁⟫_ℝ := rfl
    have h4 : ⟪(P 2).starProjection u₁, u₁⟫_ℝ = ⟪u₂, u₂⟫_ℝ := by
      have hidem : (P 2).starProjection ((P 2).starProjection u₁) = (P 2).starProjection u₁ :=
        (P 2).starProjection_eq_self_iff.mpr ((P 2).starProjection_apply_mem u₁)
      have hsym := (P 2).inner_starProjection_left_eq_right u₁ ((P 2).starProjection u₁)
      rw [hidem, real_inner_comm ((P 2).starProjection u₁) u₁] at hsym
      exact hsym.symm
    rw [h1, h2, h3, h4, real_inner_self_eq_norm_sq]
  have hs_term1 : s * ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2 ≤
      r * s - r ^ 2 := by
    have hcs : r ^ 2 ≤ ‖(P 1).starProjection u₂‖ ^ 2 * s := by
      have h1 := abs_real_inner_le_norm ((P 1).starProjection u₂) u₁
      rw [h_p1u2_u1, abs_of_nonneg hr_nn] at h1
      calc r ^ 2 ≤ (‖(P 1).starProjection u₂‖ * ‖u₁‖) ^ 2 := pow_le_pow_left₀ hr_nn h1 2
        _ = ‖(P 1).starProjection u₂‖ ^ 2 * s := by dsimp [s]; ring
    rw [hterm1_eq]
    nlinarith
  have hterm1_le_s4 : ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2 ≤ s / 4 := by
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hr0 : r = 0 := le_antisymm (hr_le_s.trans hs0.symm.le) hr_nn
      have hzero : ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2 ≤ 0 := by
        rw [hterm1_eq, hr0]
        linarith [sq_nonneg ‖(P 1).starProjection u₂‖]
      linarith [hs0]
    · have hquad : r * s - r ^ 2 ≤ s ^ 2 / 4 := by nlinarith [sq_nonneg (2 * r - s)]
      have hmul : s * ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2 ≤
          s * (s / 4) := by
        calc s * ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2
            ≤ r * s - r ^ 2 := hs_term1
          _ ≤ s ^ 2 / 4 := hquad
          _ = s * (s / 4) := by ring
      exact le_of_mul_le_mul_left hmul hs_pos
  have hterm0_le_r : ‖(ContinuousLinearMap.id ℝ E - (P 0).starProjection) u₂‖ ^ 2 ≤ r := by
    rw [hterm0_eq]
    linarith [sq_nonneg ‖(P 0).starProjection u₂‖]
  let x : ℝ := ⟪u₀, u₂⟫_ℝ
  have h_x_sq : x ^ 2 ≤ ‖(P 0).starProjection u₂‖ ^ 2 := by
    have h1 : ⟪(P 0).starProjection u₂, u₀⟫_ℝ = x := by
      calc ⟪(P 0).starProjection u₂, u₀⟫_ℝ
          = ⟪u₂, (P 0).starProjection u₀⟫_ℝ := (P 0).inner_starProjection_left_eq_right u₂ u₀
        _ = ⟪u₂, u₀⟫_ℝ := by
            rw [(P 0).starProjection_eq_self_iff.mpr ((P 0).starProjection_apply_mem w)]
        _ = x := real_inner_comm u₀ u₂
    have hcs : |x| ≤ ‖(P 0).starProjection u₂‖ * ‖u₀‖ := by
      simpa [h1] using abs_real_inner_le_norm ((P 0).starProjection u₂) u₀
    have hle : |x| ≤ ‖(P 0).starProjection u₂‖ :=
      hcs.trans (mul_le_of_le_one_right (norm_nonneg _) hu₀_le)
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ ‖(P 0).starProjection u₂‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hx_lb : (5 * r + 3 * s - 4) / 4 ≤ x := by
    have horth1 : ⟪u₀ - u₁, u₁⟫_ℝ = 0 := by
      have hsub : u₀ - u₁ = (P 1)ᗮ.starProjection u₀ := by
        rw [Submodule.starProjection_orthogonal]; rfl
      rw [hsub, real_inner_comm]
      exact (Submodule.mem_orthogonal (P 1) _).mp
        ((P 1)ᗮ.starProjection_apply_mem u₀) u₁ ((P 1).starProjection_apply_mem u₀)
    have horth2 : ⟪u₁ - u₂, u₂⟫_ℝ = 0 := by
      have hsub : u₁ - u₂ = (P 2)ᗮ.starProjection u₁ := by
        rw [Submodule.starProjection_orthogonal]; rfl
      rw [hsub, real_inner_comm]
      exact (Submodule.mem_orthogonal (P 2) _).mp
        ((P 2)ᗮ.starProjection_apply_mem u₁) u₂ ((P 2).starProjection_apply_mem u₁)
    have hx_decomp : x = r + ⟪u₀ - u₁, u₂ - u₁⟫_ℝ := by
      have hu0_split : u₀ = (u₀ - u₁) + u₁ := (sub_add_cancel u₀ u₁).symm
      have hu2_split : u₂ = (u₂ - u₁) + u₁ := (sub_add_cancel u₂ u₁).symm
      have hu1_split : u₁ = (u₁ - u₂) + u₂ := (sub_add_cancel u₁ u₂).symm
      have h_u1u2 : ⟪u₁, u₂⟫_ℝ = r := by
        conv_lhs => rw [hu1_split, inner_add_left, horth2, zero_add, real_inner_self_eq_norm_sq]
      have h_u01_u21 : ⟪u₀ - u₁, u₂⟫_ℝ = ⟪u₀ - u₁, u₂ - u₁⟫_ℝ := by
        conv_lhs => rw [hu2_split, inner_add_right, horth1, add_zero]
      dsimp [x]
      conv_lhs => rw [hu0_split, inner_add_left, h_u01_u21, h_u1u2]
      ring
    have hnorm_a : ‖u₀ - u₁‖ ^ 2 ≤ 1 - s := by
      have hsub : u₀ - u₁ = (ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₀ := rfl
      rw [hsub, hpyth_res (P 1) u₀]
      linarith
    have hnorm_b : ‖u₂ - u₁‖ ^ 2 = s - r := by
      have hsub : u₁ - u₂ = (ContinuousLinearMap.id ℝ E - (P 2).starProjection) u₁ := rfl
      rw [← norm_neg (u₂ - u₁), show -(u₂ - u₁) = u₁ - u₂ by abel, hsub, hpyth_res (P 2) u₁]
    have hcs_ab : |⟪u₀ - u₁, u₂ - u₁⟫_ℝ| ≤ 1 - (3 * s + r) / 4 := by
      have h1 : |⟪u₀ - u₁, u₂ - u₁⟫_ℝ| ≤ ‖u₀ - u₁‖ * ‖u₂ - u₁‖ := abs_real_inner_le_norm _ _
      have ham : ‖u₀ - u₁‖ * ‖u₂ - u₁‖ ≤ ‖u₀ - u₁‖ ^ 2 + ‖u₂ - u₁‖ ^ 2 / 4 := by
        nlinarith [sq_nonneg (2 * ‖u₀ - u₁‖ - ‖u₂ - u₁‖)]
      linarith
    have hneg := (abs_le.mp hcs_ab).1
    linarith
  by_cases hcase : 5 * r + 3 * s ≤ 4
  · have hr_half : r ≤ 1 / 2 := by linarith
    linarith
  · have hge : 4 ≤ 5 * r + 3 * s := (not_le.mp hcase).le
    have hs_pos : 0 < s := by linarith
    have hx_sq_ge : ((5 * r + 3 * s - 4) / 4) ^ 2 ≤ x ^ 2 := by
      have hnn : 0 ≤ (5 * r + 3 * s - 4) / 4 := by linarith
      exact pow_le_pow_left₀ hnn hx_lb 2
    have h0_bound : ‖(ContinuousLinearMap.id ℝ E - (P 0).starProjection) u₂‖ ^ 2 ≤
        r - ((5 * r + 3 * s - 4) / 4) ^ 2 := by linarith
    have h1_bound : ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2 ≤
        r - r ^ 2 / s := by
      rw [← sub_nonneg]
      have hnum : 0 ≤ s * r - (s * ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2 +
          r ^ 2) := by linarith
      have hid : r - r ^ 2 / s - ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2 =
          (s * r - (s * ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) u₂‖ ^ 2 +
            r ^ 2)) / s := by
        field_simp [hs_pos.ne']
        ring
      rw [hid]
      exact div_nonneg hnum hs_pos.le
    have hpoly : 0 ≤ (50 * s + 32) * r ^ 2 + (60 * s ^ 2 - 144 * s) * r +
        (18 * s ^ 3 - 48 * s ^ 2 + 53 * s) := by
      have hdisc_mul : 0 ≤ 1248 * (1248 * s ^ 2 - 2035 * s + 848) := by
        have hid_d : 1248 * (1248 * s ^ 2 - 2035 * s + 848) =
            (1248 * s - 2035 / 2) ^ 2 + (1248 * 848 - (2035 / 2) ^ 2) := by ring
        rw [hid_d]
        exact add_nonneg (sq_nonneg _) (by norm_num)
      have hdisc : 0 ≤ 1248 * s ^ 2 - 2035 * s + 848 := by linarith
      have hmul_pos : 0 < 50 * s + 32 := by linarith
      have hid : (50 * s + 32) * ((50 * s + 32) * r ^ 2 + (60 * s ^ 2 - 144 * s) * r +
          (18 * s ^ 3 - 48 * s ^ 2 + 53 * s)) =
          ((50 * s + 32) * r + (30 * s ^ 2 - 72 * s)) ^ 2 +
            2 * s * (1248 * s ^ 2 - 2035 * s + 848) := by ring
      have hrhs_nn : 0 ≤ (50 * s + 32) * ((50 * s + 32) * r ^ 2 + (60 * s ^ 2 - 144 * s) * r +
          (18 * s ^ 3 - 48 * s ^ 2 + 53 * s)) := by
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hdisc)
      exact nonneg_of_mul_nonneg_right hrhs_nn hmul_pos
    have hdiv_ge : r - ((5 * r + 3 * s - 4) / 4) ^ 2 + (r - r ^ 2 / s) ≤ 21 / 32 := by
      rw [← sub_nonneg]
      have hdiv_eq : 21 / 32 - (r - ((5 * r + 3 * s - 4) / 4) ^ 2 + (r - r ^ 2 / s)) =
          ((50 * s + 32) * r ^ 2 + (60 * s ^ 2 - 144 * s) * r +
            (18 * s ^ 3 - 48 * s ^ 2 + 53 * s)) / (32 * s) := by
        field_simp [hs_pos.ne']
        ring
      rw [hdiv_eq]
      exact div_nonneg hpoly (by linarith)
    linarith

/-- Global upper bound `worstCaseForgetting d (identityOrdering 3 _) 3 ≤ 7 / 32` for all ambient
dimensions `d` (`Source Erratum 1`, `03_forgetting.tex:195–217`). -/
theorem worstCaseForgetting_identity_three_le (d : ℕ) :
    worstCaseForgetting d (identityOrdering 3 (by decide)) 3 ≤ 7 / 32 := by
  rw [worstCaseForgetting_eq_vector_sup]
  refine csSup_le ⟨0, fun _ ↦ ⊥, 0, by simp, by simp⟩ ?_
  rintro r ⟨P, w, hw, rfl⟩
  have hidem : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P 2).starProjection)
      ((P 2).starProjection ((P 1).starProjection ((P 0).starProjection w)))‖ ^ 2 = 0 := by
    rw [sub_apply, ContinuousLinearMap.id_apply,
      (P 2).starProjection_eq_self_iff.mpr ((P 2).starProjection_apply_mem _), sub_self, norm_zero,
      sq, mul_zero]
  have hsum : ∑ t ∈ Finset.range 3,
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (P (identityOrdering 3 (by decide) t)).starProjection)
        (prefixProd (fun s ↦ (P (identityOrdering 3 (by decide) s)).starProjection) 3 w)‖ ^ 2 =
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P 0).starProjection)
          ((P 2).starProjection ((P 1).starProjection ((P 0).starProjection w)))‖ ^ 2 +
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P 1).starProjection)
          ((P 2).starProjection ((P 1).starProjection ((P 0).starProjection w)))‖ ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hprod :
        prefixProd (fun s ↦ (P (identityOrdering 3 (by decide) s)).starProjection) 3 w =
          (P 2).starProjection ((P 1).starProjection ((P 0).starProjection w)) := by
      rw [prefixProd_apply_succ (k := 2), prefixProd_apply_succ (k := 1),
        prefixProd_apply_succ (k := 0), prefixProd_zero, ContinuousLinearMap.id_apply,
        identityOrdering_of_lt (by decide : 0 < 3) (by decide : 2 < 3),
        identityOrdering_of_lt (by decide : 0 < 3) (by decide : 1 < 3),
        identityOrdering_of_lt (by decide : 0 < 3) (by decide : 0 < 3)]
      rfl
    rw [hprod, identityOrdering_of_lt (by decide : 0 < 3) (by decide : 0 < 3),
      identityOrdering_of_lt (by decide : 0 < 3) (by decide : 1 < 3),
      identityOrdering_of_lt (by decide : 0 < 3) (by decide : 2 < 3)]
    change _ + ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P 2).starProjection)
        ((P 2).starProjection ((P 1).starProjection ((P 0).starProjection w)))‖ ^ 2 = _
    rw [hidem, add_zero]
    rfl
  rw [hsum]
  have hle := starProjection_sum_norm_three_le P hw
  linarith

private theorem starProjection_span_two_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (x : E) :
    (Submodule.span ℝ {u, v}).starProjection x = ⟪u, x⟫_ℝ • u + ⟪v, x⟫_ℝ • v := by
  let K := Submodule.span ℝ ({u, v} : Set E)
  let p := ⟪u, x⟫_ℝ • u + ⟪v, x⟫_ℝ • v
  have hp_mem : p ∈ K :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u {v})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))
  have horth : x - p ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rcases Submodule.mem_span_pair.mp hy with ⟨a, b, rfl⟩
    have hxu : ⟪x - p, u⟫_ℝ = 0 := by
      dsimp [p]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm u v, huv, mul_zero,
        add_zero, real_inner_comm u x, sub_self]
    have hxv : ⟪x - p, v⟫_ℝ = 0 := by
      dsimp [p]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv, one_pow, mul_one, huv, mul_zero,
        zero_add, real_inner_comm v x, sub_self]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (x - p) u, real_inner_comm (x - p) v, hxu, hxv, mul_zero, mul_zero, add_zero]
  have hadd := congrArg K.starProjection (sub_add_cancel x p)
  rw [map_add, (Submodule.starProjection_apply_eq_zero_iff K).mpr horth, zero_add,
    K.starProjection_eq_self_iff.mpr hp_mem] at hadd
  exact hadd.symm

private theorem starProjection_orthogonal_singleton_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ‖u‖ = 1) (x : E) :
    (ℝ ∙ u)ᗮ.starProjection x = x - ⟪u, x⟫_ℝ • u := by
  have hsing : (ℝ ∙ u).starProjection x = ⟪u, x⟫_ℝ • u := by
    have hmem : ⟪u, x⟫_ℝ • u ∈ ℝ ∙ u := Submodule.mem_span_singleton.mpr ⟨⟪u, x⟫_ℝ, rfl⟩
    have horth : x - ⟪u, x⟫_ℝ • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
        real_inner_comm u x, sub_self]
    have hadd := congrArg (ℝ ∙ u).starProjection (sub_add_cancel x (⟪u, x⟫_ℝ • u))
    rw [map_add, ((ℝ ∙ u).starProjection_apply_eq_zero_iff).mpr horth, zero_add,
      (ℝ ∙ u).starProjection_eq_self_iff.mpr hmem] at hadd
    exact hadd.symm
  rw [Submodule.starProjection_orthogonal (U := ℝ ∙ u), sub_apply,
    ContinuousLinearMap.id_apply, hsing]

/-- Lower bound `43 / 192` on the operator-norm supremum RHS of Eq. (`eq:forgetting-projection`) at
`d = 4, T = 3, k = 3` (`Source Erratum 1`, `03_forgetting.tex:195–217`). -/
theorem opNorm_sup_identity_three_ge :
    (43 / 192 : ℝ) ≤
      sSup {r : ℝ | ∃ P : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
        r = (3 : ℝ)⁻¹ * ∑ t ∈ Finset.range 3,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) -
              (P (identityOrdering 3 (by decide) t)).starProjection) ∘L
            prefixProd (fun s ↦ (P (identityOrdering 3 (by decide) s)).starProjection) 3‖ ^ 2} := by
  let E := EuclideanSpace ℝ (Fin 4)
  let e : Fin 4 → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have horth : Orthonormal ℝ e := EuclideanSpace.orthonormal_single
  let s3 : ℝ := Real.sqrt 3 / 2
  let s2 : ℝ := Real.sqrt 2 / 2
  have hs3_sq : s3 ^ 2 = 3 / 4 := by
    dsimp [s3]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs2_sq : s2 ^ 2 = 1 / 2 := by
    dsimp [s2]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let u₁ : E := s3 • e 0 + (1 / 2 : ℝ) • e 1
  let u₂ : E := (1 / 2 : ℝ) • e 0 + s3 • e 1
  let w₂ : E := s2 • e 2 + s2 • e 3
  have he_norm : ∀ i, ‖e i‖ = 1 := horth.norm_eq_one
  have he_inner : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.mp horth
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      dsimp [u₁]
      rw [norm_add_sq_real, norm_smul, norm_smul, he_norm 0, he_norm 1, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, he_inner 0 1, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
      linarith [hs3_sq]
    nlinarith [norm_nonneg u₁]
  have hu₂_norm : ‖u₂‖ = 1 := by
    have hsq : ‖u₂‖ ^ 2 = 1 := by
      dsimp [u₂]
      rw [norm_add_sq_real, norm_smul, norm_smul, he_norm 0, he_norm 1, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, he_inner 0 1, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
      linarith [hs3_sq]
    nlinarith [norm_nonneg u₂]
  have hw₂_norm : ‖w₂‖ = 1 := by
    have hsq : ‖w₂‖ ^ 2 = 1 := by
      dsimp [w₂]
      simp only [norm_add_sq_real, norm_smul, he_norm, mul_one,
        real_inner_smul_left, real_inner_smul_right, he_inner, Real.norm_eq_abs, sq_abs,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
      linarith [hs2_sq]
    nlinarith [norm_nonneg w₂]
  have hu₁_e2 : ⟪u₁, e 2⟫_ℝ = 0 := by
    dsimp [u₁]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he_inner 0 2, he_inner 1 2]
    simp
  have hu₂_w₂ : ⟪u₂, w₂⟫_ℝ = 0 := by
    dsimp [u₂, w₂]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      he_inner 0 2, he_inner 0 3, he_inner 1 2, he_inner 1 3]
    simp
  let P : Fin 3 → Submodule ℝ E
    | 0 => (ℝ ∙ e 1)ᗮ
    | 1 => Submodule.span ℝ {u₁, e 2}
    | 2 => Submodule.span ℝ {u₂, w₂}
  let M : E →L[ℝ] E :=
    prefixProd (fun s ↦ (P (identityOrdering 3 (by decide) s)).starProjection) 3
  have hM_apply : ∀ v : E,
      M v = (P 2).starProjection ((P 1).starProjection ((P 0).starProjection v)) := fun v ↦ by
    dsimp [M]
    rw [prefixProd_apply_succ (k := 2), prefixProd_apply_succ (k := 1),
      prefixProd_apply_succ (k := 0), prefixProd_zero, ContinuousLinearMap.id_apply,
      identityOrdering_of_lt (by decide : 0 < 3) (by decide : 2 < 3),
      identityOrdering_of_lt (by decide : 0 < 3) (by decide : 1 < 3),
      identityOrdering_of_lt (by decide : 0 < 3) (by decide : 0 < 3)]
  have hP0_e0 : (P 0).starProjection (e 0) = e 0 := by
    dsimp [P]
    rw [starProjection_orthogonal_singleton_apply (he_norm 1), he_inner 1 0]
    simp
  have hP1_e0 : (P 1).starProjection (e 0) = s3 • u₁ := by
    dsimp [P]
    rw [starProjection_span_two_apply hu₁_norm (he_norm 2) hu₁_e2]
    have h1 : ⟪u₁, e 0⟫_ℝ = s3 := by
      dsimp [u₁]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he_inner 0 0, he_inner 1 0]
      simp
    have h2 : ⟪e 2, e 0⟫_ℝ = 0 := by rw [he_inner 2 0]; simp
    rw [h1, h2, zero_smul, add_zero]
  have hu₂_u₁ : ⟪u₂, u₁⟫_ℝ = s3 := by
    dsimp [u₂, u₁]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      he_inner 0 0, he_inner 0 1, he_inner 1 0, he_inner 1 1]
    simp
    ring
  have hw₂_u₁ : ⟪w₂, u₁⟫_ℝ = 0 := by
    dsimp [w₂, u₁]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      he_inner 2 0, he_inner 2 1, he_inner 3 0, he_inner 3 1]
    simp
  have hM_e0 : M (e 0) = (3 / 4 : ℝ) • u₂ := by
    rw [hM_apply, hP0_e0, hP1_e0]
    dsimp [P]
    rw [starProjection_span_two_apply hu₂_norm hw₂_norm hu₂_w₂, real_inner_smul_right,
      real_inner_smul_right, hu₂_u₁, hw₂_u₁, mul_zero, zero_smul, add_zero, ← sq, hs3_sq]
  have hterm0 :
      (27 / 64 : ℝ) ≤
        ‖(ContinuousLinearMap.id ℝ E - (P 0).starProjection) ∘L M‖ ^ 2 := by
    have hv : ‖(ContinuousLinearMap.id ℝ E - (P 0).starProjection) (M (e 0))‖ ^ 2 = 27 / 64 := by
      rw [hM_e0, sub_apply, ContinuousLinearMap.id_apply]
      dsimp [P]
      rw [starProjection_orthogonal_singleton_apply (he_norm 1), sub_sub_cancel, norm_smul,
        he_norm 1, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
      have he1_u2 : ⟪e 1, u₂⟫_ℝ = s3 := by
        dsimp [u₂]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, he_inner 1 0,
          he_inner 1 1]
        simp
      rw [he1_u2, mul_pow]
      linarith [hs3_sq]
    have hle := ((ContinuousLinearMap.id ℝ E - (P 0).starProjection) ∘L M).le_opNorm (e 0)
    rw [ContinuousLinearMap.comp_apply, he_norm 0, mul_one] at hle
    calc (27 / 64 : ℝ) = ‖(ContinuousLinearMap.id ℝ E - (P 0).starProjection) (M (e 0))‖ ^ 2 :=
          hv.symm
      _ ≤ ‖(ContinuousLinearMap.id ℝ E - (P 0).starProjection) ∘L M‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hP0_e2 : (P 0).starProjection (e 2) = e 2 := by
    dsimp [P]
    rw [starProjection_orthogonal_singleton_apply (he_norm 1), he_inner 1 2]
    simp
  have hP1_e2 : (P 1).starProjection (e 2) = e 2 := by
    dsimp [P]
    rw [starProjection_span_two_apply hu₁_norm (he_norm 2) hu₁_e2]
    have h1 : ⟪u₁, e 2⟫_ℝ = 0 := hu₁_e2
    have h2 : ⟪e 2, e 2⟫_ℝ = 1 := by rw [he_inner 2 2]; simp
    rw [h1, h2, zero_smul, one_smul, zero_add]
  have hM_e2 : M (e 2) = s2 • w₂ := by
    rw [hM_apply, hP0_e2, hP1_e2]
    dsimp [P]
    rw [starProjection_span_two_apply hu₂_norm hw₂_norm hu₂_w₂]
    have h1 : ⟪u₂, e 2⟫_ℝ = 0 := by
      dsimp [u₂]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he_inner 0 2, he_inner 1 2]
      simp
    have h2 : ⟪w₂, e 2⟫_ℝ = s2 := by
      dsimp [w₂]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he_inner 2 2, he_inner 3 2]
      simp
    rw [h1, h2, zero_smul, zero_add]
  have hterm1 :
      (16 / 64 : ℝ) ≤
        ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) ∘L M‖ ^ 2 := by
    have hv : ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) (M (e 2))‖ ^ 2 = 16 / 64 := by
      rw [hM_e2, sub_apply, ContinuousLinearMap.id_apply]
      dsimp [P]
      have hw₂_e2 : ⟪e 2, w₂⟫_ℝ = s2 := by
        dsimp [w₂]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, he_inner 2 2,
          he_inner 2 3]
        simp
      rw [starProjection_span_two_apply hu₁_norm (he_norm 2) hu₁_e2, real_inner_smul_right,
        real_inner_smul_right, show ⟪u₁, w₂⟫_ℝ = 0 by rw [real_inner_comm]; exact hw₂_u₁,
        hw₂_e2, mul_zero, zero_smul, zero_add, ← sq, hs2_sq]
      have hsub : s2 • w₂ - (1 / 2 : ℝ) • e 2 = (1 / 2 : ℝ) • e 3 := by
        dsimp [w₂]
        rw [smul_add, smul_smul, smul_smul, ← sq, hs2_sq]
        abel
      rw [hsub, norm_smul, he_norm 3, mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      norm_num
    have hle := ((ContinuousLinearMap.id ℝ E - (P 1).starProjection) ∘L M).le_opNorm (e 2)
    rw [ContinuousLinearMap.comp_apply, he_norm 2, mul_one] at hle
    calc (16 / 64 : ℝ) = ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) (M (e 2))‖ ^ 2 :=
          hv.symm
      _ ≤ ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) ∘L M‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hbdd : BddAbove {r : ℝ | ∃ Q : Fin 3 → Submodule ℝ E,
      r = (3 : ℝ)⁻¹ * ∑ t ∈ Finset.range 3,
        ‖(ContinuousLinearMap.id ℝ E -
            (Q (identityOrdering 3 (by decide) t)).starProjection) ∘L
          prefixProd (fun s ↦ (Q (identityOrdering 3 (by decide) s)).starProjection) 3‖ ^ 2} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨Q, rfl⟩
    calc (3 : ℝ)⁻¹ * ∑ t ∈ Finset.range 3, _
        ≤ (3 : ℝ)⁻¹ * ∑ _ ∈ Finset.range 3, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by norm_num)
          refine pow_le_one₀ (norm_nonneg _) ?_
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
          rw [ContinuousLinearMap.comp_apply, ← Submodule.starProjection_orthogonal]
          have h1 := (Q (identityOrdering 3 (by decide) t))ᗮ.norm_starProjection_apply_le
            (prefixProd (fun s ↦ (Q (identityOrdering 3 (by decide) s)).starProjection) 3 u)
          have h2 := norm_prefixProd_apply_le
            (fun s ↦ (Q (identityOrdering 3 (by decide) s)).starProjection)
            (fun s v ↦ (Q (identityOrdering 3 (by decide) s)).norm_starProjection_apply_le v) 3 u
          simpa using h1.trans h2
      _ = 1 := by norm_num
  refine le_trans ?_ (le_csSup hbdd ⟨P, rfl⟩)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    identityOrdering_of_lt (by decide : 0 < 3) (by decide),
    identityOrdering_of_lt (by decide : 0 < 3) (by decide),
    identityOrdering_of_lt (by decide : 0 < 3) (by decide)]
  change (43 / 192 : ℝ) ≤ (3 : ℝ)⁻¹ *
    ((‖(ContinuousLinearMap.id ℝ E - (P 0).starProjection) ∘L M‖ ^ 2 +
      ‖(ContinuousLinearMap.id ℝ E - (P 1).starProjection) ∘L M‖ ^ 2) +
      ‖(ContinuousLinearMap.id ℝ E - (P 2).starProjection) ∘L M‖ ^ 2)
  have h3_nn : 0 ≤ ‖(ContinuousLinearMap.id ℝ E - (P 2).starProjection) ∘L M‖ ^ 2 := sq_nonneg _
  linarith

/-- Strict counterexample disproving equality in Eq. (`eq:forgetting-projection`)
(`03_forgetting.tex:195–217`) at `d = 4, T = 3, k = 3` under `identityOrdering`. -/
theorem worstCaseForgetting_identity_three_lt_opNorm_sup :
    worstCaseForgetting 4 (identityOrdering 3 (by decide)) 3 <
      sSup {r : ℝ | ∃ P : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
        r = (3 : ℝ)⁻¹ * ∑ t ∈ Finset.range 3,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) -
              (P (identityOrdering 3 (by decide) t)).starProjection) ∘L
            prefixProd (fun s ↦ (P (identityOrdering 3 (by decide) s)).starProjection) 3‖ ^ 2} := by
  have h1 := worstCaseForgetting_identity_three_le 4
  have h2 := opNorm_sup_identity_three_ge
  linarith

end EqForgettingProjectionErratum

end Papers.arxiv_2205_09588
