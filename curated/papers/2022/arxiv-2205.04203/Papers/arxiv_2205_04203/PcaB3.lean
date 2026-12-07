module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Ilse C. F. Ipsen,
   Mansoor A. Haider, Arvind K. Saibaba, Ralph C. Smith, "Robust Parameter Identifiability
   Analysis via Column Subset Selection", arXiv:2205.04203, https://arxiv.org/abs/2205.04203.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04203.PcaB4
public import Papers.arxiv_2205_04203.SpectralAndQR

/-! # PCA Method B3 (`alg_PCAB3` / GKS-I)
Formalization of Section 4.3 (`s_PCAB3`, `t_PCAB3`, `alg_PCAB3`) and Appendix A.3 (`s_PCAB3p`) of
Pearce, Ipsen, Haider, Saibaba, and Smith (`arXiv:2205.04203`) inside
`namespace Papers.«arxiv-2205.04203»`, proved under standard Lean axioms. -/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04203

private theorem transpose_mem_orthogonalGroup {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mpr <| by
    rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ
private theorem spectralNorm_submatrix_le {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {e₁ : Fin m' → Fin m} {e₂ : Fin n' → Fin n} (he₁ : Function.Injective e₁)
    (he₂ : Function.Injective e₂) :
    Matrix.spectralNorm (A.submatrix e₁ e₂) ≤ Matrix.spectralNorm A := by
  simpa only [Matrix.singularValue_zero_eq_spectralNorm] using
    singularValue_submatrix_le A he₁ he₂ 0
private theorem spectralNorm_inv_pos_of_isUnit {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsUnit A) : 0 < Matrix.spectralNorm A⁻¹ :=
  (spectralNorm_inv_eq_inv_singularValue_last hk hA).symm ▸
    inv_pos.mpr ((isUnit_iff_singularValue_last_pos hk A).mp hA)
private theorem isPivotedQR_of_isGksIOutput {n p k : ℕ} {hk : k ≤ p}
    {S Q₀ : Matrix (Fin n) (Fin p) ℝ} {R₀ : Matrix (Fin p) (Fin p) ℝ} {D : Matrix.FullSVD p p}
    {π : Equiv.Perm (Fin p)} {Q_r R_out : Matrix (Fin p) (Fin p) ℝ}
    (hgks : IsGksIOutput S k hk Q₀ R₀ D π Q_r R_out) : IsPivotedQR S (Q₀ * Q_r) R_out π := by
  obtain ⟨hQR₀, _, hQR_r, _⟩ := (isGksIOutput_iff).mp hgks
  obtain ⟨hQ₀, _, hS⟩ := (isThinQR_iff).mp hQR₀
  obtain ⟨hQ_r, hR_out, hRP⟩ := (isThinQR_iff).mp hQR_r
  exact (isPivotedQR_iff).mpr ⟨hQ₀.mul hQ_r, hR_out,
    by rw [hS, Matrix.mul_assoc, hRP, ← Matrix.mul_assoc]⟩

/-! ### 1. Appendix A.3 / GKS-I Bounds (`gksI_block11_block22_bounds`) -/

/-- **Appendix A.3 (`sec_appendix3.tex:5-149`)**: for `1 ≤ k < p` and any GKS-I / Algorithm 3
output `IsGksIOutput S k hkp.le Q₀ R₀ D π Q_r R_out`, setting
`V₁₁ = block11 k hkp.le (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) π)`,
`R₁₁ = block11 k hkp.le R_out`, and `R₂₂ = block22 k hkp.le R_out`, we have
`σ_{k-1}(S) / ‖V₁₁⁻¹‖₂ ≤ σ_{k-1}(R₁₁) ≤ σ_{k-1}(S)` and
`σ_k(S) ≤ σ_0(R₂₂) ≤ ‖V₁₁⁻¹‖₂ * σ_k(S)`. -/
theorem gksI_block11_block22_bounds {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p)
    {S Q₀ : Matrix (Fin n) (Fin p) ℝ} {R₀ : Matrix (Fin p) (Fin p) ℝ}
    {D : Matrix.FullSVD p p} {π : Equiv.Perm (Fin p)} {Q_r R_out : Matrix (Fin p) (Fin p) ℝ}
    (hgks : IsGksIOutput S k hkp.le Q₀ R₀ D π Q_r R_out) :
    let V₁₁ := block11 k hkp.le (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) π)
    let R₁₁ := block11 k hkp.le R_out
    let R₂₂ := block22 k hkp.le R_out
    S.singularValue (k - 1) / Matrix.spectralNorm V₁₁⁻¹ ≤ R₁₁.singularValue (k - 1) ∧
      R₁₁.singularValue (k - 1) ≤ S.singularValue (k - 1) ∧
      S.singularValue k ≤ R₂₂.singularValue 0 ∧
      R₂₂.singularValue 0 ≤ Matrix.spectralNorm V₁₁⁻¹ * S.singularValue k := by
  dsimp only; have hQR_out := isPivotedQR_of_isGksIOutput hgks
  obtain ⟨hQR₀, hD, hQR_r, hV₁₁_unit⟩ := (isGksIOutput_iff).mp hgks
  obtain ⟨hD_U, hD_V, hD_s_nn, hD_s_anti, hR₀_eq⟩ := (D.isFullSVD_iff R₀).mp hD
  obtain ⟨hQ_r_orth, hR_out_tri, hRP⟩ := (isThinQR_iff).mp hQR_r
  let P := Matrix.permMatrixHom (R := ℝ) π; let M := D.Vᵀ * P; let W := D.Uᵀ * Q_r
  let V₁₁ := block11 k hkp.le M; let R₁₁ := block11 k hkp.le R_out
  let R₂₂ := block22 k hkp.le R_out
  have hM_mem : M ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    Submonoid.mul_mem _ (transpose_mem_orthogonalGroup hD_V) (permMatrixHom_mem_orthogonalGroup π)
  have hW_orth : W.IsOrthonormalCols :=
    ((isOrthonormalCols_iff_mem_orthogonalGroup D.Uᵀ).mpr
      (transpose_mem_orthogonalGroup hD_U)).mul hQ_r_orth
  have hWR : W * R_out = D.sigmaMatrix * M := by
    rw [show W * R_out = D.Uᵀ * (Q_r * R_out) from Matrix.mul_assoc _ _ _, ← hRP, hR₀_eq,
      D.eval_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Uᵀ, (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hD_U,
      Matrix.one_mul]
  have h11_eq : block11 k hkp.le W * R₁₁ = block11 k hkp.le D.sigmaMatrix * V₁₁ := by
    ext i j; have hij := congrFun (congrFun hWR (Fin.castLE hkp.le i)) (Fin.castLE hkp.le j)
    have hL0 : ∑ t : Fin (p - k), W (Fin.castLE hkp.le i) ⟨k + t.1, by omega⟩ *
        R_out ⟨k + t.1, by omega⟩ (Fin.castLE hkp.le j) = 0 := Finset.sum_eq_zero fun t _ ↦ by
      rw [hR_out_tri (by change j.1 < k + t.1; omega), mul_zero]
    have hR0 : ∑ t : Fin (p - k), D.sigmaMatrix (Fin.castLE hkp.le i) ⟨k + t.1, by omega⟩ *
        M ⟨k + t.1, by omega⟩ (Fin.castLE hkp.le j) = 0 := Finset.sum_eq_zero fun t _ ↦ by
      rw [D.sigmaMatrix_apply, dite_eq_right_iff.mpr (fun h ↦
        absurd h (by dsimp; have := i.isLt; omega)), zero_mul]
    rw [Matrix.mul_apply, sum_fin_split k hkp.le, hL0, add_zero, Matrix.mul_apply,
      sum_fin_split k hkp.le, hR0, add_zero] at hij
    simpa only [Matrix.mul_apply, block11_apply, R₁₁, V₁₁] using hij
  have hS_sv (j : Fin p) : D.s ⟨j.1, by omega⟩ = S.singularValue j.1 := by
    rw [hD.singularValues_eq ⟨j.1, by omega⟩, ← Matrix.singularValue_def,
      ← singularValue_eq_of_isThinQR hQR₀ j.1]
  have hSig1_sv : (block11 k hkp.le D.sigmaMatrix).singularValue (k - 1) =
      S.singularValue (k - 1) := by
    rw [show block11 k hkp.le D.sigmaMatrix =
        Matrix.diagonal (fun i : Fin k ↦ D.s ⟨i.1, by omega⟩) from by
      ext i j; by_cases hij : i = j <;> simp [block11_apply, hij, Fin.val_ne_of_ne]]
    exact (singularValue_diagonal_of_antitone (fun i : Fin k ↦ hD_s_nn ⟨i.1, by omega⟩)
      (fun a b hab ↦ hD_s_anti hab) ⟨k - 1, by omega⟩).trans (hS_sv ⟨k - 1, by omega⟩)
  have hW11_norm : Matrix.spectralNorm (block11 k hkp.le W) ≤ 1 := by
    rw [block11_def]; exact (spectralNorm_submatrix_le W (Fin.castLE_injective hkp.le)
      (Fin.castLE_injective hkp.le)).trans hW_orth.spectralNorm_le_one
  have hlow1 : S.singularValue (k - 1) / Matrix.spectralNorm V₁₁⁻¹ ≤
      R₁₁.singularValue (k - 1) := by
    have h1 := singularValue_le_mul_spectralNorm_inv_right
      (block11 k hkp.le D.sigmaMatrix) hV₁₁_unit (k - 1)
    have h3 : (block11 k hkp.le W * R₁₁).singularValue (k - 1) ≤ R₁₁.singularValue (k - 1) :=
      (singularValue_mul_le_spectralNorm_mul _ R₁₁ (k - 1)).trans (by
        simpa using mul_le_mul_of_nonneg_right hW11_norm (Matrix.singularValue_nonneg R₁₁ _))
    rw [hSig1_sv, ← h11_eq] at h1
    exact (div_le_iff₀ (spectralNorm_inv_pos_of_isUnit hk1 hV₁₁_unit)).mpr
      (h1.trans (mul_le_mul_of_nonneg_right h3 (Matrix.spectralNorm_nonneg _)))
  have ⟨hM22_unit, hM22_norm⟩ :=
    spectralNorm_block22_inv_eq_block11_inv k hk1 hkp hM_mem hV₁₁_unit
  have hRMt : R_out * Mᵀ = Wᵀ * D.sigmaMatrix := by
    rw [← Matrix.one_mul (R_out * Mᵀ), ← Matrix.isOrthonormalCols_iff.mp hW_orth,
      Matrix.mul_assoc Wᵀ, ← Matrix.mul_assoc W R_out, hWR, Matrix.mul_assoc D.sigmaMatrix,
      (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hM_mem, Matrix.mul_one]
  let M₂₂ := block22 k hkp.le M; let W₂₂ := block22 k hkp.le W
  have h22_eq : R₂₂ * M₂₂ᵀ = W₂₂ᵀ * block22 k hkp.le D.sigmaMatrix := by
    ext i j; have hij := congrFun (congrFun hRMt ⟨k + i.1, by omega⟩) ⟨k + j.1, by omega⟩
    have hL0 : ∑ t : Fin k, R_out ⟨k + i.1, by omega⟩ (Fin.castLE hkp.le t) *
        Mᵀ (Fin.castLE hkp.le t) ⟨k + j.1, by omega⟩ = 0 := Finset.sum_eq_zero fun t _ ↦ by
      rw [hR_out_tri (by change t.1 < k + i.1; omega), zero_mul]
    have hR0 : ∑ t : Fin k, Wᵀ ⟨k + i.1, by omega⟩ (Fin.castLE hkp.le t) *
        D.sigmaMatrix (Fin.castLE hkp.le t) ⟨k + j.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [D.sigmaMatrix_apply, dite_eq_right_iff.mpr (fun h ↦
        absurd h (by dsimp; have := t.isLt; omega)), mul_zero]
    rw [Matrix.mul_apply, sum_fin_split k hkp.le, hL0, zero_add, Matrix.mul_apply,
      sum_fin_split k hkp.le, hR0, zero_add] at hij
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, block22_apply, R₂₂, M₂₂, W₂₂] using hij
  have hW22t_norm : Matrix.spectralNorm W₂₂ᵀ ≤ 1 := by
    rw [Matrix.spectralNorm_transpose, show W₂₂ = block22 k hkp.le W from rfl, block22_def]
    exact (spectralNorm_submatrix_le W (fun _ _ h ↦ Fin.ext (by simp_all))
      (fun _ _ h ↦ Fin.ext (by simp_all))).trans hW_orth.spectralNorm_le_one
  have hSig2_sv : (block22 k hkp.le D.sigmaMatrix).singularValue 0 = S.singularValue k := by
    rw [show block22 k hkp.le D.sigmaMatrix =
        Matrix.diagonal (fun i : Fin (p - k) ↦ D.s ⟨k + i.1, by omega⟩) from by
      ext i j; by_cases hij : i = j <;> simp [block22_apply, hij, Fin.val_ne_of_ne]]
    exact (singularValue_diagonal_of_antitone (fun i : Fin (p - k) ↦ hD_s_nn ⟨k + i.1, by omega⟩)
      (fun a b hab ↦ hD_s_anti (Nat.add_le_add_left hab k)) ⟨0, Nat.sub_pos_of_lt hkp⟩).trans
      (hS_sv ⟨k, hkp⟩)
  have hup2 : R₂₂.singularValue 0 ≤ Matrix.spectralNorm V₁₁⁻¹ * S.singularValue k := by
    have h1 := singularValue_le_mul_spectralNorm_inv_right R₂₂
      (by simpa [Matrix.isUnit_iff_isUnit_det] using hM22_unit : IsUnit M₂₂ᵀ) 0
    rw [h22_eq, ← Matrix.transpose_nonsing_inv, Matrix.spectralNorm_transpose, hM22_norm] at h1
    have h3 : (W₂₂ᵀ * block22 k hkp.le D.sigmaMatrix).singularValue 0 ≤ S.singularValue k :=
      (singularValue_mul_le_spectralNorm_mul W₂₂ᵀ _ 0).trans (by
        rw [hSig2_sv]
        simpa using mul_le_mul_of_nonneg_right hW22t_norm (Matrix.singularValue_nonneg S k))
    exact h1.trans ((mul_le_mul_of_nonneg_right h3 (Matrix.spectralNorm_nonneg _)).trans_eq
      (mul_comm _ _))
  exact ⟨hlow1, singularValue_block11_le_of_isPivotedQR k hkp.le hQR_out (k - 1),
    by simpa only [add_zero] using singularValue_add_le_block22_of_isPivotedQR k hkp.le hQR_out 0,
    hup2⟩

/-! ### 2. Existence (`exists_gksIOutput_repaired`) and Repaired Theorem `t_PCAB3` -/

/-- Existence of a two-stage GKS-I / Algorithm 3 factorization `IsGksIOutput` satisfying the
repaired inverse-block bound `‖V₁₁⁻¹‖₂ ≤ √(kp) * 2^(k-1) ≤ p * 2^(k-1)` (`sec4.tex:330-353`),
constructed by applying `exists_pcaB4Trace` and `l_PCAB4tp` to the padded `V₁ᵀ` matrix. -/
theorem exists_gksIOutput_repaired {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hp : p ≤ n)
    (S : Matrix (Fin n) (Fin p) ℝ) :
    ∃ (Q₀ : Matrix (Fin n) (Fin p) ℝ) (R₀ : Matrix (Fin p) (Fin p) ℝ)
      (D : Matrix.FullSVD p p) (π : Equiv.Perm (Fin p)) (Q_r R_out : Matrix (Fin p) (Fin p) ℝ),
      IsGksIOutput S k hkp.le Q₀ R₀ D π Q_r R_out ∧
        let V₁₁ := block11 k hkp.le (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) π)
        Matrix.spectralNorm V₁₁⁻¹ ≤ Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) ∧
          Matrix.spectralNorm V₁₁⁻¹ ≤ (p : ℝ) * (2 : ℝ) ^ (k - 1) := by
  obtain ⟨Q₀, R₀, hQR₀, _, _⟩ := exists_thin_qr_real hp S
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD R₀
  have hDV_mem : D.Vᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    transpose_mem_orthogonalGroup ((D.isFullSVD_iff R₀).mp hD).2.1
  let d : Fin p → ℝ := fun i ↦ if i.1 < k then 1 else 0
  let Z : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal d * D.Vᵀ
  have hZ_sv : Z.singularValue (k - 1) = 1 := by
    rw [singularValue_mul_orthogonal_right (Matrix.diagonal d) hDV_mem (k - 1)]
    have hd_anti : Antitone d := fun a b hab ↦ by
      by_cases ha : a.1 < k <;> by_cases hb : b.1 < k <;> simp [d, ha, hb]; omega
    simpa [d, (by omega : k - 1 < k)] using singularValue_diagonal_of_antitone
      (fun i ↦ by dsimp [d]; split_ifs <;> norm_num) hd_anti ⟨k - 1, by omega⟩
  obtain ⟨st, hst⟩ := exists_pcaB4Trace hkp.le (le_refl p) Z
  let s := st (Fin.last k); let π := s.perm; let P := Matrix.permMatrixHom (R := ℝ) π
  obtain ⟨hl1, hl2⟩ := l_PCAB4tp hk1 hkp.le hst; rw [hZ_sv] at hl1 hl2
  let E : Matrix (Fin p) (Fin k) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hE_orth : E.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr <| by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, E,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.castLE hkp.le a) (fun x _ hx ↦ by
      simp [show x.1 ≠ a.1 from fun h ↦ hx (Fin.ext h)]) (by simp)]
    by_cases hab : a = b <;> simp [hab, Fin.val_ne_of_ne]
  let V₁₁ := block11 k hkp.le (D.Vᵀ * P)
  have hZP : colBlockLeft k hkp.le (Z * P) = E * V₁₁ := by
    ext i j; rw [colBlockLeft_apply, Matrix.mul_apply, Matrix.mul_apply]
    by_cases hi : i.1 < k
    · rw [show ∑ t, Z i t * P t (Fin.castLE hkp.le j) = (D.Vᵀ * P) i (Fin.castLE hkp.le j)
        from by rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun t _ ↦ by simp [Z, d, hi]]
      rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin k) (fun t _ ht ↦ by
        simp [E, show i.1 ≠ t.1 from fun h ↦ ht (Fin.ext h.symm)]) (by simp)]
      simp [E, V₁₁, block11_apply]
    · simp [Z, d, hi, E, show ∀ t : Fin k, i.1 ≠ t.1 from fun t h ↦ hi (h ▸ t.2)]
  have hV₁₁_sv : V₁₁.singularValue (k - 1) = (block11 k hkp.le s.R).singularValue (k - 1) := by
    rw [← singularValue_colBlockLeft_eq_block11 k hkp.le (pcaB4Trace_invariant hst (Fin.last k)),
      hZP, hE_orth.singularValue_mul_left V₁₁ (k - 1)]
  rw [← hV₁₁_sv] at hl1 hl2
  have hden_pos : 0 < Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) := mul_pos (Real.sqrt_pos.mpr
    (mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (by omega)))) (by positivity)
  have hV₁₁_unit : IsUnit V₁₁ := (isUnit_iff_singularValue_last_pos hk1 V₁₁).mpr
    (lt_of_lt_of_le (div_pos zero_lt_one hden_pos) hl1)
  have hinv_le {c : ℝ} (hc : 0 < c) (h : 1 / c ≤ V₁₁.singularValue (k - 1)) :
      Matrix.spectralNorm V₁₁⁻¹ ≤ c := by
    rw [spectralNorm_inv_eq_inv_singularValue_last hk1 hV₁₁_unit, ← one_div]
    exact (one_div_le_one_div_of_le (div_pos zero_lt_one hc) h).trans_eq (one_div_one_div _)
  obtain ⟨Q_r, R_out, hQR_r, _, _⟩ := exists_thin_qr_real (le_refl p) (R₀ * P)
  exact ⟨Q₀, R₀, D, π, Q_r, R_out, (isGksIOutput_iff).mpr ⟨hQR₀, hD, hQR_r, hV₁₁_unit⟩,
    hinv_le hden_pos hl1, hinv_le (mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity)) hl2⟩

/-- **Repaired Theorem `t_PCAB3` (deterministic form from `IsGksIOutput`)**: given any GKS-I
output `IsGksIOutput S k hkp.le Q₀ R₀ D π Q_r R_out` satisfying
`‖V₁₁⁻¹‖₂ ≤ √(kp) * 2^(k-1)`, all repaired singular-value bounds of `t_PCAB3` hold for
`R₁₁`, `S₁`, `R₂₂`, and `(I - S₁ S₁†) S₂`. -/
theorem t_PCAB3_of_isGksIOutput {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p)
    {S Q₀ : Matrix (Fin n) (Fin p) ℝ} {R₀ : Matrix (Fin p) (Fin p) ℝ}
    {D : Matrix.FullSVD p p} {π : Equiv.Perm (Fin p)} {Q_r R_out : Matrix (Fin p) (Fin p) ℝ}
    (hgks : IsGksIOutput S k hkp.le Q₀ R₀ D π Q_r R_out)
    (hV₁₁_bound :
      Matrix.spectralNorm (block11 k hkp.le (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) π))⁻¹ ≤
        Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) :
    let P := Matrix.permMatrixHom (R := ℝ) π; let Q := Q₀ * Q_r
    let S₁ := colBlockLeft k hkp.le (S * P); let S₂ := colBlockRight k hkp.le (S * P)
    let R₁₁ := block11 k hkp.le R_out; let R₂₂ := block22 k hkp.le R_out
    let V₁₁ := block11 k hkp.le (D.Vᵀ * P)
    IsPivotedQR S Q R_out π ∧
      Matrix.spectralNorm V₁₁⁻¹ ≤ (p : ℝ) * (2 : ℝ) ^ (k - 1) ∧
      S.singularValue (k - 1) / Matrix.spectralNorm V₁₁⁻¹ ≤ R₁₁.singularValue (k - 1) ∧
      S.singularValue (k - 1) / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) ≤
        R₁₁.singularValue (k - 1) ∧
      S.singularValue (k - 1) / ((p : ℝ) * (2 : ℝ) ^ (k - 1)) ≤
        R₁₁.singularValue (k - 1) ∧
      R₁₁.singularValue (k - 1) = S₁.singularValue (k - 1) ∧
      R₁₁.singularValue (k - 1) ≤ S.singularValue (k - 1) ∧
      S.singularValue k ≤ R₂₂.singularValue 0 ∧
      R₂₂.singularValue 0 ≤ Matrix.spectralNorm V₁₁⁻¹ * S.singularValue k ∧
      R₂₂.singularValue 0 ≤ Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) * S.singularValue k ∧
      R₂₂.singularValue 0 ≤ (p : ℝ) * (2 : ℝ) ^ (k - 1) * S.singularValue k ∧
      (0 < S.singularValue (k - 1) →
        IsUnit R₁₁ ∧ (cssResidual S₁ S₂).singularValue 0 = R₂₂.singularValue 0) ∧
      (IsUnit R₁₁ → (cssResidual S₁ S₂).singularValue 0 = R₂₂.singularValue 0) := by
  dsimp only; have hQR := isPivotedQR_of_isGksIOutput hgks
  have hV₁₁_pos := spectralNorm_inv_pos_of_isUnit hk1 ((isGksIOutput_iff).mp hgks).2.2.2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := gksI_block11_block22_bounds hk1 hkp hgks
  have hsqrt_le_p : Real.sqrt ((k : ℝ) * p) ≤ (p : ℝ) := (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkp.le) (Nat.cast_nonneg p))).trans_eq
    (Real.sqrt_mul_self (Nat.cast_nonneg p))
  have hV₁₁_p := hV₁₁_bound.trans (mul_le_mul_of_nonneg_right hsqrt_le_p (by positivity))
  have hden_pos : 0 < Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) := mul_pos (Real.sqrt_pos.mpr
    (mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (by omega)))) (by positivity)
  have hlow_sqrt := (div_le_div_of_nonneg_left (Matrix.singularValue_nonneg S (k - 1))
    hV₁₁_pos hV₁₁_bound).trans hb1
  have hlow_p := (div_le_div_of_nonneg_left (Matrix.singularValue_nonneg S (k - 1)) hden_pos
    (mul_le_mul_of_nonneg_right hsqrt_le_p (by positivity))).trans hlow_sqrt
  have hcss := fun h11 ↦ singularValue_cssResidual_colBlockRight_eq_block22 k hkp.le hQR h11 0
  exact ⟨hQR, hV₁₁_p, hb1, hlow_sqrt, hlow_p,
    (singularValue_colBlockLeft_eq_block11 k hkp.le hQR (k - 1)).symm, hb2, hb3, hb4,
    hb4.trans (mul_le_mul_of_nonneg_right hV₁₁_bound (Matrix.singularValue_nonneg S k)),
    hb4.trans (mul_le_mul_of_nonneg_right hV₁₁_p (Matrix.singularValue_nonneg S k)),
    (fun hS_pos ↦
      have h11 := (isUnit_iff_singularValue_last_pos hk1 _).mpr
        (lt_of_lt_of_le (div_pos hS_pos hV₁₁_pos) hb1)
      ⟨h11, hcss h11⟩), hcss⟩

/-- **Repaired Theorem `t_PCAB3` (`sec4.tex:330-353`)**: for `1 ≤ k < p ≤ n` and any sensitivity
matrix `S : Matrix (Fin n) (Fin p) ℝ`, there exists a two-stage GKS-I output
`(Q₀, R₀, D, π, Q_r, R_out)` yielding a pivoted QR factorization `S * P = (Q₀ * Q_r) * R_out`
with `‖V₁₁⁻¹‖₂ ≤ √(kp) * 2^(k-1) ≤ p * 2^(k-1)` and all repaired upper/lower bounds on
`σ_{k-1}(R₁₁) = σ_{k-1}(S₁)` and `σ_0(R₂₂)` (and `σ_0((I - S₁ S₁†) S₂) = σ_0(R₂₂)` whenever
`R₁₁` is invertible, in particular whenever `0 < σ_{k-1}(S)`). -/
theorem t_PCAB3 {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hp : p ≤ n)
    (S : Matrix (Fin n) (Fin p) ℝ) :
    ∃ (Q₀ : Matrix (Fin n) (Fin p) ℝ) (R₀ : Matrix (Fin p) (Fin p) ℝ)
      (D : Matrix.FullSVD p p) (π : Equiv.Perm (Fin p)) (Q_r R_out : Matrix (Fin p) (Fin p) ℝ),
      IsGksIOutput S k hkp.le Q₀ R₀ D π Q_r R_out ∧
        let P := Matrix.permMatrixHom (R := ℝ) π; let Q := Q₀ * Q_r
        let S₁ := colBlockLeft k hkp.le (S * P); let S₂ := colBlockRight k hkp.le (S * P)
        let R₁₁ := block11 k hkp.le R_out; let R₂₂ := block22 k hkp.le R_out
        let V₁₁ := block11 k hkp.le (D.Vᵀ * P)
        IsPivotedQR S Q R_out π ∧
          Matrix.spectralNorm V₁₁⁻¹ ≤ Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) ∧
          Matrix.spectralNorm V₁₁⁻¹ ≤ (p : ℝ) * (2 : ℝ) ^ (k - 1) ∧
          S.singularValue (k - 1) / Matrix.spectralNorm V₁₁⁻¹ ≤ R₁₁.singularValue (k - 1) ∧
          S.singularValue (k - 1) / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) ≤
            R₁₁.singularValue (k - 1) ∧
          S.singularValue (k - 1) / ((p : ℝ) * (2 : ℝ) ^ (k - 1)) ≤
            R₁₁.singularValue (k - 1) ∧
          R₁₁.singularValue (k - 1) = S₁.singularValue (k - 1) ∧
          R₁₁.singularValue (k - 1) ≤ S.singularValue (k - 1) ∧
          S.singularValue k ≤ R₂₂.singularValue 0 ∧
          R₂₂.singularValue 0 ≤ Matrix.spectralNorm V₁₁⁻¹ * S.singularValue k ∧
          R₂₂.singularValue 0 ≤ Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) * S.singularValue k ∧
          R₂₂.singularValue 0 ≤ (p : ℝ) * (2 : ℝ) ^ (k - 1) * S.singularValue k ∧
          (0 < S.singularValue (k - 1) →
            IsUnit R₁₁ ∧ (cssResidual S₁ S₂).singularValue 0 = R₂₂.singularValue 0) ∧
          (IsUnit R₁₁ → (cssResidual S₁ S₂).singularValue 0 = R₂₂.singularValue 0) := by
  obtain ⟨Q₀, R₀, D, π, Q_r, R_out, hgks, h1, _⟩ := exists_gksIOutput_repaired hk1 hkp hp S
  have hrest := t_PCAB3_of_isGksIOutput hk1 hkp hgks h1
  exact ⟨Q₀, R₀, D, π, Q_r, R_out, hgks, hrest.1, h1, hrest.2⟩

/-- **Repaired Theorem `t_PCAB3` under relative numerical rank (`sec4.tex:352`)**: if `S` has
relative numerical rank `k` at `η` (`1 ≤ k < p ≤ n`), then two-stage GKS-I produces a pivoted QR
factorization with invertible `R₁₁`, sensitivity-identifiable `S₁` of full column rank `k`,
`η * σ₀(S) / (√(kp) * 2^(k-1)) < σ_{k-1}(S₁)`, `(cssResidual S₁ S₂).singularValue 0 =
R₂₂.singularValue 0`, and `σ₀(R₂₂) ≤ √(kp) * 2^(k-1) * (η * σ₀(S))`. -/
theorem t_PCAB3_of_isRelNumericalRank {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hp : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} {η : ℝ} (hrank : IsRelNumericalRank S η k) :
    ∃ (Q₀ : Matrix (Fin n) (Fin p) ℝ) (R₀ : Matrix (Fin p) (Fin p) ℝ)
      (D : Matrix.FullSVD p p) (π : Equiv.Perm (Fin p)) (Q_r R_out : Matrix (Fin p) (Fin p) ℝ),
      IsGksIOutput S k hkp.le Q₀ R₀ D π Q_r R_out ∧
        let P := Matrix.permMatrixHom (R := ℝ) π
        let Q := Q₀ * Q_r
        let S₁ := colBlockLeft k hkp.le (S * P)
        let S₂ := colBlockRight k hkp.le (S * P)
        let R₁₁ := block11 k hkp.le R_out
        let R₂₂ := block22 k hkp.le R_out
        IsPivotedQR S Q R_out π ∧
          IsUnit R₁₁ ∧
          SensIdentifiable S₁ ∧
          S₁.rank = k ∧
          η * S.singularValue 0 / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) <
            S₁.singularValue (k - 1) ∧
          (cssResidual S₁ S₂).singularValue 0 = R₂₂.singularValue 0 ∧
          R₂₂.singularValue 0 ≤
            Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) * (η * S.singularValue 0) := by
  obtain ⟨Q₀, R₀, D, π, Q_r, R_out, hgks, hQR, _, _, _, hR₁₁_sqrt, _, hR₁₁_S₁, _, _, _,
    hR₂₂_sqrt, _, hpos_imp, _⟩ := t_PCAB3 hk1 hkp hp S
  have hη_nn : 0 ≤ η * S.singularValue 0 := by
    rw [Matrix.singularValue_zero_eq_spectralNorm]
    exact hrank.1
  obtain ⟨hlt, hle⟩ := (isRelNumericalRank_iff_of_pos hk1).mp hrank
  have hS_pos : 0 < S.singularValue (k - 1) := lt_of_le_of_lt hη_nn hlt
  obtain ⟨hR₁₁_unit, hcss⟩ := hpos_imp hS_pos
  have hden_pos : 0 < Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hk1)
      (Nat.cast_pos.mpr (by omega)))) (by positivity)
  have hS₁_strict : η * S.singularValue 0 / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) <
      (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ) π)).singularValue (k - 1) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hlt hden_pos) (hR₁₁_S₁ ▸ hR₁₁_sqrt)
  have hS₁_pos : 0 < (colBlockLeft k hkp.le
      (S * Matrix.permMatrixHom (R := ℝ) π)).singularValue (k - 1) :=
    lt_of_le_of_lt (div_nonneg hη_nn hden_pos.le) hS₁_strict
  have hS₁_sens : SensIdentifiable (colBlockLeft k hkp.le
      (S * Matrix.permMatrixHom (R := ℝ) π)) :=
    (sensIdentifiable_iff_singularValue_last_pos hk1 _).mpr hS₁_pos
  have hS₁_rank : (colBlockLeft k hkp.le
      (S * Matrix.permMatrixHom (R := ℝ) π)).rank = k :=
    (sensIdentifiable_iff_rank_eq _).mp hS₁_sens
  have hR₂₂_rel : (block22 k hkp.le R_out).singularValue 0 ≤
      Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) * (η * S.singularValue 0) :=
    hR₂₂_sqrt.trans (mul_le_mul_of_nonneg_left hle hden_pos.le)
  exact ⟨Q₀, R₀, D, π, Q_r, R_out, hgks, hQR, hR₁₁_unit, hS₁_sens, hS₁_rank, hS₁_strict,
    hcss, hR₂₂_rel⟩

/-! ### 3. Corrected Iterative Algorithm 3 (`alg_PCAB3`) Existence and Invariants -/

private theorem pcaB3Step_R_eq {n p k t : ℕ} (htk : t < k) (hkp : k ≤ p) {s s' : QRFactors n p}
    (hR : s.R.IsUpperTriangular) (hstep : PcaB3StepRel k t htk hkp s s') :
    ∃ (π' : Equiv.Perm (Fin (p - t))) (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
      Q'.IsOrthonormalCols ∧ R'₂₂.IsUpperTriangular ∧
      s.R * blockDiagJoin t (by omega) 1 (Matrix.permMatrixHom (R := ℝ) π') =
        blockDiagJoin t (by omega) 1 Q' * s'.R ∧
      s'.perm = s.perm * embedPermRight t (by omega) π' ∧
      s'.Q = s.Q * blockDiagJoin t (by omega) 1 Q' ∧
      s'.R = fromFinBlocks t (by omega) (block11 t (by omega) s.R)
        (block12 t (by omega) s.R * Matrix.permMatrixHom (R := ℝ) π') 0 R'₂₂ := by
  obtain ⟨_, π', Q', R'₂₂, _, _, hqr, hperm, hQ, hR'⟩ :=
    (pcaB3StepRel_def k t htk hkp s s').mp hstep
  obtain ⟨hQ'_orth, hR'₂₂_tri, hfac⟩ := (isThinQR_iff).mp hqr
  refine ⟨π', Q', R'₂₂, hQ'_orth, hR'₂₂_tri, ?_, hperm, hQ, hR'⟩
  rw [blockDiagJoin_def, blockDiagJoin_def, hR']
  conv_lhs => rw [← fromFinBlocks_eq_self t (by omega) s.R,
    block21_eq_zero_of_isUpperTriangular t (by omega) hR]
  rw [fromFinBlocks_mul, fromFinBlocks_mul]; simp only [Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hfac]

/-- Each corrected iterative Algorithm 3 step `PcaB3StepRel k t htk hkp s s'` preserves
`IsPivotedQR`. -/
theorem pcaB3Step_preserves_isPivotedQR {n p k t : ℕ} (htk : t < k) (hkp : k ≤ p)
    {S : Matrix (Fin n) (Fin p) ℝ} {s s' : QRFactors n p}
    (hs : IsPivotedQR S s.Q s.R s.perm) (hstep : PcaB3StepRel k t htk hkp s s') :
    IsPivotedQR S s'.Q s'.R s'.perm := by
  obtain ⟨hQ, hR, hfac⟩ := (isPivotedQR_iff).mp hs
  obtain ⟨π', Q', _, hQ'_orth, hR'₂₂_tri, hcomm, hperm, hQ', hR'⟩ :=
    pcaB3Step_R_eq htk hkp hR hstep
  refine (isPivotedQR_iff).mpr ⟨hQ' ▸ hQ.mul (blockDiagJoin_isOrthonormalCols t (by omega)
    Matrix.isOrthonormalCols_one hQ'_orth), hR' ▸ isUpperTriangular_fromFinBlocks_zero21 t
    (by omega) (block11_isUpperTriangular t (by omega) hR) hR'₂₂_tri, ?_⟩
  rw [hperm, map_mul, ← Matrix.mul_assoc, hfac, permMatrixHom_embedPermRight,
    Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ← hQ']

/-- Existence of a valid corrected Algorithm 3 step `PcaB3StepRel k t htk hkp s s'` preserving
`IsPivotedQR`. -/
theorem pcaB3Step_exists {n p k t : ℕ} (htk : t < k) (hkp : k ≤ p)
    {S : Matrix (Fin n) (Fin p) ℝ} {s : QRFactors n p}
    (hs : IsPivotedQR S s.Q s.R s.perm) :
    ∃ s' : QRFactors n p, PcaB3StepRel k t htk hkp s s' ∧ IsPivotedQR S s'.Q s'.R s'.perm := by
  let B := block22 t (by omega : t ≤ p) s.R; obtain ⟨D, hD⟩ := Matrix.exists_fullSVD B
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin (p - t) ↦
    leverageScoreSq (k - t) (by omega) D.V j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let π' : Equiv.Perm (Fin (p - t)) := Equiv.swap ⟨0, by omega⟩ j₀
  have hmax : ∀ j, leverageScoreSq (k - t) (by omega) D.V j ≤
      leverageScoreSq (k - t) (by omega) D.V (π' ⟨0, by omega⟩) :=
    fun j ↦ by simpa only [π', Equiv.swap_apply_left] using hj₀ j (Finset.mem_univ j)
  obtain ⟨Q', R'₂₂, hqr, _, _⟩ :=
    exists_thin_qr_real (le_refl (p - t)) (B * Matrix.permMatrixHom (R := ℝ) π')
  let s' : QRFactors n p := ⟨s.perm * embedPermRight t (by omega) π',
    s.Q * blockDiagJoin t (by omega) 1 Q', fromFinBlocks t (by omega) (block11 t (by omega) s.R)
      (block12 t (by omega) s.R * Matrix.permMatrixHom (R := ℝ) π') 0 R'₂₂⟩
  have hstep : PcaB3StepRel k t htk hkp s s' :=
    (pcaB3StepRel_def k t htk hkp s s').mpr ⟨D, π', Q', R'₂₂, hD, hmax, hqr, rfl, rfl, rfl⟩
  exact ⟨s', hstep, pcaB3Step_preserves_isPivotedQR htk hkp hs hstep⟩

/-- Every matrix `S : Matrix (Fin n) (Fin p) ℝ` with `k ≤ p ≤ n` admits a complete corrected
iterative Algorithm 3 execution trace `IsPcaB3Trace S k hk st`. -/
theorem exists_pcaB3Trace {n p k : ℕ} (hk : k ≤ p) (hp : p ≤ n)
    (S : Matrix (Fin n) (Fin p) ℝ) :
    ∃ st : Fin (k + 1) → QRFactors n p, IsPcaB3Trace S k hk st := by
  obtain ⟨Q₀, R₀, hqr₀, _, _⟩ := exists_thin_qr_real hp S
  have hinv₀ : IsPivotedQR S Q₀ R₀ 1 := let ⟨hQ, hR, hS⟩ := (isThinQR_iff).mp hqr₀
    (isPivotedQR_iff).mpr ⟨hQ, hR, by simpa only [map_one, Matrix.mul_one] using hS⟩
  let step (t : ℕ) (s : { s : QRFactors n p // IsPivotedQR S s.Q s.R s.perm }) :=
    if ht : t < k then let ex := pcaB3Step_exists ht hk s.2; ⟨ex.choose, ex.choose_spec.2⟩ else s
  let seq : ℕ → { s : QRFactors n p // IsPivotedQR S s.Q s.R s.perm } :=
    Nat.rec ⟨⟨1, Q₀, R₀⟩, hinv₀⟩ step
  refine ⟨fun t ↦ (seq t.1).1, (isPcaB3Trace_def S k hk _).mpr ⟨rfl, hqr₀, fun t ↦ ?_⟩⟩
  change PcaB3StepRel k t.1 t.2 hk (seq t.1).1 (step t.1 (seq t.1)).1
  simpa only [step, t.2, ↓reduceDIte] using (pcaB3Step_exists t.2 hk (seq t.1).2).choose_spec.1

/-- Every state `(st t)` along a valid corrected Algorithm 3 trace satisfies `IsPivotedQR`. -/
theorem pcaB3Trace_invariant {n p k : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {hk : k ≤ p}
    {st : Fin (k + 1) → QRFactors n p} (hst : IsPcaB3Trace S k hk st) (t : Fin (k + 1)) :
    IsPivotedQR S (st t).Q (st t).R (st t).perm := by
  obtain ⟨hperm0, hqr0, hsteps⟩ := (isPcaB3Trace_def S k hk st).mp hst
  obtain ⟨hQ0, hR0, hfac0⟩ := (isThinQR_iff).mp hqr0
  refine Nat.rec (motive := fun m ↦ ∀ hm : m ≤ k, IsPivotedQR S (st ⟨m, by omega⟩).Q
    (st ⟨m, by omega⟩).R (st ⟨m, by omega⟩).perm)
    (fun _ ↦ (isPivotedQR_iff).mpr ⟨hQ0, hR0, by rw [show (⟨Nat.zero, by omega⟩ : Fin (k + 1)) = 0
      from rfl, hperm0, map_one, Matrix.mul_one, hfac0]⟩)
    (fun m ih hm ↦ pcaB3Step_preserves_isPivotedQR (by omega) hk (ih (by omega))
      (hsteps ⟨m, by omega⟩)) t.1 (by omega)

/-- For an orthogonal matrix `V ∈ O(m)`, the leading `q` squared entries (`leverageScoreSq`,
Algorithm 3, `sec4.tex:385`) and trailing `m - q` squared entries (`trailingLeverageScoreSq`,
`ω_j = ∑_{ℓ=k+1}^p v_{jℓ}^2`, `sec4.tex:258`) of row `j` sum to `1`. -/
theorem leverageScoreSq_add_trailingLeverageScoreSq {m : ℕ} (q : ℕ) (hq : q ≤ m)
    {V : Matrix (Fin m) (Fin m) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin m) ℝ) (j : Fin m) :
    leverageScoreSq q hq V j + trailingLeverageScoreSq q hq V j = 1 := by
  rw [leverageScoreSq_eq_sum, trailingLeverageScoreSq_eq_sum,
    ← sum_fin_split q hq (fun r ↦ V j r ^ 2)]
  have hj := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hV) j) j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, sq] using hj

/-! ### 4. Section 4.3 Errata Counterexample Witnesses -/

private theorem spectralNorm_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix.spectralNorm A = |A 0 0| := by
  refine le_antisymm ((Matrix.spectralNorm_le_iff (abs_nonneg _)).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg x))).mp ?_) ?_
  · simp only [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      show (A.toEuclideanLin x).ofLp 0 = A 0 0 * x.ofLp 0 by
        change (A *ᵥ x.ofLp) 0 = _; simp [Matrix.mulVec, dotProduct]]
    exact le_of_eq (by ring)
  · let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    have he0 : ‖e0‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [e0]
    have hle : |A 0 0| ≤ ‖A.toEuclideanLin e0‖ :=
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          show (A.toEuclideanLin e0).ofLp 0 = A 0 0 by
            change (A *ᵥ e0.ofLp) 0 = _; simp [e0, Matrix.mulVec, dotProduct],
          Real.norm_eq_abs, sq_abs]
    exact hle.trans
      ((Matrix.norm_toEuclideanLin_le_spectralNorm A e0).trans_eq (by rw [he0, mul_one]))

/-- **Erratum witness 1 (`sec4.tex`, Algorithm 3 `alg_PCAB3`, line 394)**: omitting `* P'` from
the `R₁₂` update breaks the QR invariant `S * P = Q * R` on a concrete `3 × 3` upper-triangular
matrix after step `t = 1` (entry `(0, 1)` is `1` on the LHS and `0` on the RHS). -/
theorem erratum_sec4_algPCAB3_R12_witness :
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦
        if i.1 = 0 ∧ j.1 = 0 then (10 : ℝ)
        else if i.1 = 0 ∧ j.1 = 2 then 1
        else if i.1 = 2 ∧ j.1 = 2 then 2
        else 0
    ∃ s₀ s₁ s₂ : QRFactors 3 3,
      s₀.perm = 1 ∧
      IsThinQR S s₀.Q s₀.R ∧
      PcaB3PaperStepRel 2 0 (by decide) (by decide) s₀ s₁ ∧
      PcaB3PaperStepRel 2 1 (by decide) (by decide) s₁ s₂ ∧
      S * Matrix.permMatrixHom (R := ℝ) s₂.perm ≠ s₂.Q * s₂.R := by
  extract_lets S; let s₀ : QRFactors 3 3 := ⟨1, 1, S⟩
  have hS_tri : S.IsUpperTriangular := fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> simp [S] at hji ⊢
  have hqr0 : IsThinQR S s₀.Q s₀.R :=
    (isThinQR_iff).mpr ⟨Matrix.isOrthonormalCols_one, hS_tri, (Matrix.one_mul S).symm⟩
  obtain ⟨D₀, hD₀⟩ := Matrix.exists_fullSVD S
  have hD₀_s2 : D₀.s ⟨2, by decide⟩ = 0 := by
    rw [hD₀.singularValues_eq ⟨2, by decide⟩, ← Matrix.singularValue_def]
    exact le_antisymm (not_lt.mp ((isUnit_iff_singularValue_last_pos (by decide) S).not.mp
      ((Matrix.isUnit_iff_isUnit_det S).not.mpr
        (by rw [Matrix.det_of_isUpperTriangular hS_tri, Fin.prod_univ_three]; simp [S]))))
      (Matrix.singularValue_nonneg S 2)
  have hV₀_col2 : D₀.V 0 2 = 0 ∧ D₀.V 2 2 = 0 := by
    have hmul := fisher_mulVec_col_V (le_refl 3) hD₀ 2
    change (Sᵀ * S) *ᵥ (fun i ↦ D₀.V i 2) = D₀.s ⟨2, by decide⟩ ^ 2 • _ at hmul
    rw [hD₀_s2, zero_pow two_ne_zero, zero_smul] at hmul
    have h0 := congrFun hmul 0; have h2 := congrFun hmul 2
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Function.swap,
      Fin.sum_univ_three, S] at h0 h2
    exact ⟨by linarith, by linarith⟩
  have hV_orth (r : Fin 3) : D₀.V r 0 ^ 2 + D₀.V r 1 ^ 2 + D₀.V r 2 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, ← sq] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hD₀.2.1) r) r
  have hlev_le (j : Fin 3) : leverageScoreSq 2 (by decide) D₀.V j ≤
      leverageScoreSq 2 (by decide) D₀.V 0 := by
    rw [leverageScoreSq_eq_sum, leverageScoreSq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    change D₀.V j 0 ^ 2 + D₀.V j 1 ^ 2 ≤ D₀.V 0 0 ^ 2 + D₀.V 0 1 ^ 2
    nlinarith [hV_orth j, hV_orth 0, hV₀_col2.1, sq_nonneg (D₀.V j 2)]
  have hstep0 : PcaB3PaperStepRel 2 0 (by decide) (by decide) s₀ s₀ := by
    have hB0 : block22 0 (by decide) s₀.R = S := by ext i j; simp [s₀]
    refine (pcaB3PaperStepRel_def 2 0 (by decide) (by decide) s₀ s₀).mpr
      ⟨D₀, 1, 1, S, by rwa [hB0], by simpa using hlev_le,
        by rw [hB0, map_one, Matrix.mul_one]; exact hqr0,
        by ext i; simp [s₀, embedPermRight_apply], by simp [s₀, blockDiagJoin_one],
        (fromFinBlocks_eq_self 0 (by decide) S).symm.trans
          (by ext i j; simp [s₀, block21_eq_zero_of_isUpperTriangular 0 (by decide) hS_tri])⟩
  let B₁ := block22 1 (by decide) s₀.R; let π₁ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let Q' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0
  let R'₂₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 0
  have hQ'_orth : Q'.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q', Matrix.mul_apply]
  let D₁ : Matrix.FullSVD 2 2 := { U := Q', s := ![2, 0], V := Q' }
  have hD₁ : D₁.IsFullSVD B₁ :=
    let h := (isOrthonormalCols_iff_mem_orthogonalGroup Q').mp hQ'_orth
    (D₁.isFullSVD_iff B₁).mpr ⟨h, h, fun i ↦ by fin_cases i <;> simp [D₁], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [D₁] at hab ⊢,
      by rw [D₁.eval_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, Q', B₁, s₀, S,
        Matrix.FullSVD.sigmaMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hmax1 : ∀ j, leverageScoreSq 1 (by decide) D₁.V j ≤
      leverageScoreSq 1 (by decide) D₁.V (π₁ ⟨0, by decide⟩) :=
    fun j ↦ by fin_cases j <;> simp [leverageScoreSq_eq_sum, D₁, Q', π₁]
  have hqr1 : IsThinQR (B₁ * Matrix.permMatrixHom (R := ℝ) π₁) Q' R'₂₂ := (isThinQR_iff).mpr
    ⟨hQ'_orth, fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp [R'₂₂] at hji ⊢, by
      ext i j; rw [mul_permMatrixHom]
      fin_cases i <;> fin_cases j <;> simp [B₁, s₀, S, π₁, Q', R'₂₂, Matrix.mul_apply]⟩
  let s₂ : QRFactors 3 3 := ⟨s₀.perm * embedPermRight 1 (by decide) π₁,
    s₀.Q * blockDiagJoin 1 (by decide) 1 Q', fromFinBlocks 1 (by decide)
      (block11 1 (by decide) s₀.R) (block12 1 (by decide) s₀.R) 0 R'₂₂⟩
  refine ⟨s₀, s₀, s₂, rfl, hqr0, hstep0, (pcaB3PaperStepRel_def 2 1 (by decide) (by decide)
    s₀ s₂).mpr ⟨D₁, π₁, Q', R'₂₂, hD₁, hmax1, hqr1, rfl, rfl, rfl⟩, fun hne ↦ ?_⟩
  have h01 := congrFun (congrFun hne 0) 1; rw [mul_permMatrixHom] at h01
  simp [s₂, s₀, S, π₁, Q', R'₂₂, embedPermRight_apply, Matrix.mul_apply,
    Fin.sum_univ_three] at h01

/-- **Erratum witness 2 (`sec4.tex`, Theorem `t_PCAB3`)**: for `S = ![![2, 2], ![1, -1]]` and
`k = 1`, `σ₀(S) = √8` and `σ₁(S) = √2`, yet *every* valid `IsGksIOutput` satisfies
`‖V₁₁⁻¹‖₂ = √2 > 1 = 2^(1 - 1)` (as well as `σ₀(R₁₁) = √5 < √8` and `σ₀(R₂₂) = 4/√5 > √2`),
refuting the paper's unscaled `‖V₁₁⁻¹‖₂ ≤ 2^(k-1)` claim in Theorem `t_PCAB3`. -/
theorem erratum_sec4_tPCAB3_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 then (2 : ℝ) else if j.1 = 0 then 1 else -1
    S.singularValue 0 = Real.sqrt 8 ∧ S.singularValue 1 = Real.sqrt 2 ∧
      (∃ Q₀ R₀ : Matrix (Fin 2) (Fin 2) ℝ, ∃ D : Matrix.FullSVD 2 2,
        ∃ π : Equiv.Perm (Fin 2), ∃ Q_r R_out : Matrix (Fin 2) (Fin 2) ℝ,
          IsGksIOutput S 1 (by decide) Q₀ R₀ D π Q_r R_out) ∧
      ∀ Q₀ R₀ : Matrix (Fin 2) (Fin 2) ℝ, ∀ D : Matrix.FullSVD 2 2,
        ∀ π : Equiv.Perm (Fin 2), ∀ Q_r R_out : Matrix (Fin 2) (Fin 2) ℝ,
          IsGksIOutput S 1 (by decide) Q₀ R₀ D π Q_r R_out →
            let V₁₁ := block11 1 (by decide) (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) π)
            Matrix.spectralNorm V₁₁⁻¹ = Real.sqrt 2 ∧
              (2 : ℝ) ^ (1 - 1 : ℕ) < Matrix.spectralNorm V₁₁⁻¹ ∧
              (block11 1 (by decide) R_out).singularValue 0 = Real.sqrt 5 ∧
              (block11 1 (by decide) R_out).singularValue 0 <
                S.singularValue 0 / (2 : ℝ) ^ (1 - 1 : ℕ) ∧
              (block22 1 (by decide) R_out).singularValue 0 = 4 / Real.sqrt 5 ∧
              (2 : ℝ) ^ (1 - 1 : ℕ) * S.singularValue 1 <
                (block22 1 (by decide) R_out).singularValue 0 := by
  extract_lets S
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i.1 = 1 ∧ j.1 = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
  have hV_mem : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    have h2_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← isOrthonormalCols_iff_mem_orthogonalGroup, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> linarith [h2_sq]
  let d : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then Real.sqrt 8 else Real.sqrt 2
  have hSV : S * V = Matrix.diagonal d := by
    have hs8 : (4 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 8 := (sq_eq_sq₀ (by positivity)
      (by positivity)).mp (by rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num)
    have hs2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := (sq_eq_sq₀ (by positivity)
      (by positivity)).mp (by rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, V, d, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> linarith [hs8, hs2]
  have hsv (i : Fin 2) : S.singularValue i.1 = d i := by
    rw [← singularValue_mul_orthogonal_right S hV_mem i.1, hSV]
    exact singularValue_diagonal_of_antitone (fun j ↦ by fin_cases j <;> simp [d])
      (fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp [d] at hab ⊢
        exacts [le_rfl, Real.sqrt_le_sqrt (by norm_num), absurd hab (by decide), le_rfl]) i
  have hsv0 : S.singularValue 0 = Real.sqrt 8 := hsv 0
  have hsv1 : S.singularValue 1 = Real.sqrt 2 := hsv 1
  obtain ⟨Q₀, R₀, D, π, Q_r, R_out, hgks, _⟩ :=
    exists_gksIOutput_repaired (k := 1) (by decide) (by decide) (le_refl 2) S
  refine ⟨hsv0, hsv1, ⟨Q₀, R₀, D, π, Q_r, R_out, hgks⟩, fun Q₀ R₀ D π Q_r R_out hgks ↦ ?_⟩
  have hQR := isPivotedQR_of_isGksIOutput hgks
  obtain ⟨hQR₀, hD, _, hV₁₁_unit⟩ := (isGksIOutput_iff).mp hgks
  have hRtR : R₀ᵀ * R₀ = Sᵀ * S := (fisher_eq_of_isThinQR hQR₀).symm
  have hDs0 : D.s ⟨0, by decide⟩ = Real.sqrt 8 := by
    rw [hD.singularValues_eq ⟨0, by decide⟩, ← Matrix.singularValue_def,
      ← singularValue_eq_of_isThinQR hQR₀ 0, hsv0]
  have hv0_eq : D.V 0 0 = D.V 1 0 := by
    have hmul := fisher_mulVec_col_V (le_refl 2) hD 0
    change (R₀ᵀ * R₀) *ᵥ (fun i ↦ D.V i 0) = D.s ⟨0, by decide⟩ ^ 2 • _ at hmul
    rw [hRtR, hDs0, Real.sq_sqrt (by norm_num)] at hmul; have h0 := congrFun hmul 0
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Function.swap,
      Fin.sum_univ_two, S] at h0; linarith
  have hv0_sq : D.V 0 0 ^ 2 = 1 / 2 := by
    have h00 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hD.2.1) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hv0_eq, ← sq] at h00; linarith
  let V₁₁ := block11 1 (by decide) (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) π)
  have hV11_sq : V₁₁ 0 0 ^ 2 = 1 / 2 := by
    rw [show V₁₁ 0 0 = D.V (π 0) 0 by
      dsimp only [V₁₁]; rw [block11_apply, mul_permMatrixHom]; rfl]
    rcases (by omega : (π 0).1 = 0 ∨ (π 0).1 = 1) with hp | hp <;>
      [rw [show π 0 = 0 from Fin.ext hp, hv0_sq];
       rw [show π 0 = 1 from Fin.ext hp, ← hv0_eq, hv0_sq]]
  have hV11_norm : Matrix.spectralNorm V₁₁⁻¹ = Real.sqrt 2 := by
    rw [spectralNorm_fin_one]
    have h00 := congrFun (congrFun (Matrix.mul_nonsing_inv V₁₁
      ((Matrix.isUnit_iff_isUnit_det V₁₁).mp hV₁₁_unit)) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, ↓reduceIte] at h00
    exact (sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg 2)).mp
      (by rw [sq_abs, Real.sq_sqrt (by norm_num)]; nlinarith [hV11_sq, h00])
  obtain ⟨hQ_orth, hR_tri, hS_eq⟩ := (isPivotedQR_iff).mp hQR
  let P := Matrix.permMatrixHom (R := ℝ) π
  have hR_RtR : R_outᵀ * R_out = (S * P)ᵀ * (S * P) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ Mᵀ * M) hS_eq
    rw [Matrix.transpose_mul (Q₀ * Q_r) R_out, Matrix.mul_assoc R_outᵀ, ← Matrix.mul_assoc
      (Q₀ * Q_r)ᵀ, Matrix.isOrthonormalCols_iff.mp hQ_orth, Matrix.one_mul] at h; exact h.symm
  have hR00_sq : R_out 0 0 ^ 2 = 5 := by
    have h00 := congrFun (congrFun hR_RtR 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      hR_tri (by decide : (0 : Fin 2) < 1), P, mul_permMatrixHom, Matrix.submatrix_apply,
      id_eq] at h00
    rcases (by omega : (π 0).1 = 0 ∨ (π 0).1 = 1) with hp | hp <;>
      [rw [show π 0 = 0 from Fin.ext hp] at h00;
       rw [show π 0 = 1 from Fin.ext hp] at h00] <;> (simp [S] at h00; linarith)
  have hR11_sq : R_out 1 1 ^ 2 = 16 / 5 := by
    have hdP := congrArg Matrix.det
      ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (permMatrixHom_mem_orthogonalGroup π))
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdP
    have hd := congrArg Matrix.det hR_RtR
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_mul, Matrix.det_transpose, ← sq,
      Matrix.det_mul, mul_pow, show S.det = -4 by rw [Matrix.det_fin_two]; simp [S]; norm_num,
      hdP, Matrix.det_of_isUpperTriangular hR_tri, Fin.prod_univ_two] at hd
    nlinarith [hR00_sq, hd]
  have hR11_sv : (block11 1 (by decide) R_out).singularValue 0 = Real.sqrt 5 := by
    rw [Matrix.singularValue_zero_eq_spectralNorm, spectralNorm_fin_one, block11_apply]
    exact (sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg 5)).mp (by simpa [sq_abs] using hR00_sq)
  have hR22_sv : (block22 1 (by decide) R_out).singularValue 0 = 4 / Real.sqrt 5 := by
    rw [Matrix.singularValue_zero_eq_spectralNorm, spectralNorm_fin_one, block22_apply]
    exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
      (by rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)]; norm_num; exact hR11_sq)
  refine ⟨hV11_norm, ?_, hR11_sv, by rw [hR11_sv, hsv0]; norm_num, hR22_sv, ?_⟩
  · rw [hV11_norm]; norm_num
    exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)).trans_eq' (by simp)
  · rw [hR22_sv, hsv1]; norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_mul (by norm_num)]
    exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 * 5 : ℝ) < 4 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))

private noncomputable def singV11Sigma : Fin 4 → ℝ := ![10, 21 / 10, 2, 0]
private noncomputable def singV11V : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 ↦
  if i.1 = 0 ∧ j.1 = 0 then 12 / 13 else if i.1 = 1 ∧ j.1 = 0 then 5 / 13
  else if i.1 = 2 ∧ j.1 = 1 then 3 / 5 else if i.1 = 3 ∧ j.1 = 1 then 4 / 5
  else if i.1 = 0 ∧ j.1 = 2 then 5 / 13 else if i.1 = 1 ∧ j.1 = 2 then -12 / 13
  else if i.1 = 2 ∧ j.1 = 3 then 4 / 5 else if i.1 = 3 ∧ j.1 = 3 then -3 / 5 else 0
private noncomputable def singV11S : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal singV11Sigma * singV11Vᵀ
private theorem singV11V_mem_orthogonal : singV11V ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [← isOrthonormalCols_iff_mem_orthogonalGroup, Matrix.isOrthonormalCols_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [singV11V, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
private theorem singV11_singularValues (r : Fin 4) :
    singV11S.singularValue r.1 = singV11Sigma r := by
  rw [singV11S, singularValue_mul_orthogonal_right _
    (transpose_mem_orthogonalGroup singV11V_mem_orthogonal)]
  exact singularValue_diagonal_of_antitone (fun i ↦ by fin_cases i <;> norm_num [singV11Sigma])
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [singV11Sigma] at hab ⊢ <;> norm_num) r

private theorem singV11_col_sq_of_fullSVD {R₀ Q₀ : Matrix (Fin 4) (Fin 4) ℝ}
    (hqr0 : IsThinQR singV11S Q₀ R₀) {D : Matrix.FullSVD 4 4} (hD : D.IsFullSVD R₀) :
    (∀ j : Fin 4, D.V j 0 ^ 2 = singV11V j 0 ^ 2) ∧
      (∀ j : Fin 4, D.V j 1 ^ 2 = singV11V j 1 ^ 2) := by
  have hRtR : R₀ᵀ * R₀ = singV11Sᵀ * singV11S := (fisher_eq_of_isThinQR hqr0).symm
  have hStS : singV11Sᵀ * singV11S =
      singV11V * Matrix.diagonal (fun i : Fin 4 ↦ singV11Sigma i ^ 2) * singV11Vᵀ := by
    rw [singV11S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal singV11Sigma),
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]; congr 2; ext i j; simp [sq]
  have hVtV := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp singV11V_mem_orthogonal
  have hVVt := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp singV11V_mem_orthogonal
  have hkey (r : Fin 4) (hd : ∀ i, i ≠ r → singV11Sigma i ^ 2 ≠ singV11Sigma r ^ 2) (j : Fin 4) :
      D.V j r ^ 2 = singV11V j r ^ 2 := by
    let u : Fin 4 → ℝ := fun i ↦ D.V i r; let w : Fin 4 → ℝ := singV11Vᵀ *ᵥ u
    have hDr : D.s ⟨r.1, by omega⟩ = singV11Sigma r := by
      rw [hD.singularValues_eq ⟨r.1, by omega⟩, ← Matrix.singularValue_def,
        ← singularValue_eq_of_isThinQR hqr0 r.1, singV11_singularValues r]
    have hmul : (singV11Sᵀ * singV11S) *ᵥ u = (singV11Sigma r ^ 2) • u := by
      simpa only [u, hRtR, hDr] using fisher_mulVec_col_V (le_refl 4) hD r
    have hdiag_w : Matrix.diagonal (fun i : Fin 4 ↦ singV11Sigma i ^ 2) *ᵥ w =
        (singV11Sigma r ^ 2) • w := by
      rw [Matrix.mulVec_mulVec, show Matrix.diagonal (fun i : Fin 4 ↦ singV11Sigma i ^ 2) *
          singV11Vᵀ = singV11Vᵀ * (singV11Sᵀ * singV11S) by rw [hStS, ← Matrix.mul_assoc
            singV11Vᵀ, ← Matrix.mul_assoc singV11Vᵀ, hVtV, Matrix.one_mul],
        ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul]
    have hw_zero (i : Fin 4) (hi : i ≠ r) : w i = 0 := by
      have hi_eq := congrFun hdiag_w i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi_eq
      exact (mul_eq_zero.mp (show (singV11Sigma i ^ 2 - singV11Sigma r ^ 2) * w i = 0 by
        linarith)).resolve_left (sub_ne_zero.mpr (hd i hi))
    have hu_eq : u = singV11V *ᵥ w := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]
    have hw_sq : w r ^ 2 = 1 := by
      have hu := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hD.2.1) r) r
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at hu
      have hww : w ⬝ᵥ w = u ⬝ᵥ u := by rw [show w ⬝ᵥ w = (u ᵥ* singV11V) ⬝ᵥ (singV11Vᵀ *ᵥ u) by
        dsimp [w]; rw [Matrix.mulVec_transpose], ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]
      have hw_norm : ∑ i : Fin 4, w i ^ 2 = 1 := by simp [dotProduct, ← sq] at hww hu; linarith
      rwa [Finset.sum_eq_single r (fun i _ hi ↦ by rw [hw_zero i hi, zero_pow two_ne_zero])
        (by simp)] at hw_norm
    have huj := congrFun hu_eq j; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r
      (fun i _ hi ↦ by rw [hw_zero i hi, mul_zero]) (by simp)] at huj
    rw [show D.V j r = u j from rfl, huj, mul_pow, hw_sq, mul_one]
  refine ⟨hkey 0 (fun i hi ↦ ?_), hkey 1 (fun i hi ↦ ?_)⟩ <;>
    (fin_cases i <;> simp [singV11Sigma] at hi ⊢ <;> norm_num)

private theorem singV11_step0_perm {st : Fin 3 → QRFactors 4 4}
    (hst : IsPcaB3Trace singV11S 2 (by decide) st) : (st 1).perm 0 = 0 := by
  obtain ⟨hperm0, hqr0, hsteps⟩ := (isPcaB3Trace_def singV11S 2 (by decide) st).mp hst
  obtain ⟨D₀, π₀', _, _, hD₀, hmax₀, _, hperm₁, _, _⟩ :=
    (pcaB3StepRel_def 2 0 (by decide) (by decide) (st 0) (st 1)).mp (hsteps 0)
  rw [show block22 0 (by decide) (st 0).R = (st 0).R from by ext i j; simp] at hD₀
  have ⟨hc0, hc1⟩ := singV11_col_sq_of_fullSVD hqr0 hD₀
  have h0 := hmax₀ 0
  rw [leverageScoreSq_eq_sum, leverageScoreSq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at h0
  change D₀.V 0 0 ^ 2 + D₀.V 0 1 ^ 2 ≤
    D₀.V (π₀' ⟨0, by decide⟩) 0 ^ 2 + D₀.V (π₀' ⟨0, by decide⟩) 1 ^ 2 at h0
  rw [hc0 0, hc1 0, hc0 _, hc1 _] at h0
  have hπ₀ : π₀' ⟨0, by decide⟩ = 0 := by
    rcases h : π₀' ⟨0, by decide⟩ with ⟨v, hv⟩; rw [h] at h0
    interval_cases v <;> [rfl; skip; skip; skip] <;>
      simp [singV11V] at h0 <;> norm_num at h0
  simpa [hperm₁, hperm0, embedPermRight_apply] using hπ₀

private theorem singV11_step1_perm {st : Fin 3 → QRFactors 4 4}
    (hst : IsPcaB3Trace singV11S 2 (by decide) st) : (st 2).perm 1 = 1 := by
  have hp1_0 := singV11_step0_perm hst
  obtain ⟨hQ₁, hR₁_tri, hS₁_eq⟩ := (isPivotedQR_iff).mp (pcaB3Trace_invariant hst 1)
  let R₁ := (st 1).R; let B₁ := block22 1 (by decide) R₁
  let P₁ := Matrix.permMatrixHom (R := ℝ) (st 1).perm
  change R₁.IsUpperTriangular at hR₁_tri
  have hPsub (a b : Fin 4) :
      (R₁ᵀ * R₁) a b = (singV11Sᵀ * singV11S) ((st 1).perm a) ((st 1).perm b) := by
    have hR₁tR₁ : R₁ᵀ * R₁ = P₁ᵀ * (singV11Sᵀ * singV11S) * P₁ := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ Mᵀ * M) hS₁_eq
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc R₁ᵀ,
        ← Matrix.mul_assoc (st 1).Qᵀ, Matrix.isOrthonormalCols_iff.mp hQ₁, Matrix.one_mul] at h
      simpa only [P₁, Matrix.mul_assoc] using h.symm
    have hL := congrArg Matrix.transpose (mul_permMatrixHom (singV11Sᵀ * singV11S)ᵀ (st 1).perm)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_submatrix,
      Matrix.transpose_transpose] at hL; rw [hR₁tR₁, hL, mul_permMatrixHom]; rfl
  have hrow0 (c : Fin 4) : (R₁ᵀ * R₁) 0 c = R₁ 0 0 * R₁ 0 c := by
    rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [Matrix.transpose_apply]
    rw [hR₁_tri (by decide : (0 : Fin 4) < 1), hR₁_tri (by decide : (0 : Fin 4) < 2),
      hR₁_tri (by decide : (0 : Fin 4) < 3)]; ring
  have hblk11 : R₁ 0 0 ^ 2 = (singV11Sᵀ * singV11S) 0 0 := by
    simpa [hrow0 0, hp1_0, ← sq] using hPsub 0 0
  have hblk12 (j : Fin 3) : R₁ 0 0 * R₁ 0 ⟨1 + j.1, by omega⟩ =
      (singV11Sᵀ * singV11S) 0 ((st 1).perm ⟨1 + j.1, by omega⟩) := by
    simpa [hrow0 _, hp1_0] using hPsub 0 ⟨1 + j.1, by omega⟩
  have hblk22 (i j : Fin 3) : (singV11Sᵀ * singV11S) 0 0 * (B₁ᵀ * B₁) i j =
      (singV11Sᵀ * singV11S) 0 0 * (singV11Sᵀ * singV11S)
        ((st 1).perm ⟨1 + i.1, by omega⟩) ((st 1).perm ⟨1 + j.1, by omega⟩) -
      (singV11Sᵀ * singV11S) 0 ((st 1).perm ⟨1 + i.1, by omega⟩) *
        (singV11Sᵀ * singV11S) 0 ((st 1).perm ⟨1 + j.1, by omega⟩) := by
    have hij := hPsub ⟨1 + i.1, by omega⟩ ⟨1 + j.1, by omega⟩
    rw [Matrix.mul_apply, sum_fin_split 1 (by decide), Fin.sum_univ_one] at hij
    have hij' : R₁ 0 ⟨1 + i.1, by omega⟩ * R₁ 0 ⟨1 + j.1, by omega⟩ + (B₁ᵀ * B₁) i j =
        (singV11Sᵀ * singV11S) ((st 1).perm ⟨1 + i.1, by omega⟩)
          ((st 1).perm ⟨1 + j.1, by omega⟩) := by
      conv_lhs => rhs; rw [Matrix.mul_apply]
      simpa only [B₁, block22_apply, Matrix.transpose_apply, Fin.castLE_zero] using hij
    rw [← hblk11, ← hij', ← hblk12 i, ← hblk12 j]; ring
  have hM (a b : Fin 4) : (singV11Sᵀ * singV11S) a b = ![
      ![14500 / 169, 5760 / 169, 0, 0], ![5760 / 169, 3076 / 169, 0, 0],
      ![0, 0, 3969 / 2500, 5292 / 2500], ![0, 0, 5292 / 2500, 7056 / 2500]] a b := by
    fin_cases a <;> fin_cases b <;>
      simp [singV11S, singV11Sigma, singV11V, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hidx_ne (a : Fin 4) (ha : a ≠ 0) : (st 1).perm⁻¹ a ≠ 0 :=
    fun h ↦ ha (by simpa [hp1_0] using congrArg (st 1).perm h)
  let idx (a : Fin 4) (ha : a ≠ 0) : Fin 3 := ⟨((st 1).perm⁻¹ a).1 - 1, by
    have := Fin.val_ne_of_ne (hidx_ne a ha); have := ((st 1).perm⁻¹ a).2; omega⟩
  have hidx_spec (a : Fin 4) (ha : a ≠ 0) : (st 1).perm ⟨1 + (idx a ha).1, by omega⟩ = a := by
    rw [show (⟨1 + (idx a ha).1, by omega⟩ : Fin 4) = (st 1).perm⁻¹ a from
      Fin.ext (Nat.add_sub_cancel' (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (hidx_ne a ha))))]
    exact (st 1).perm.apply_symm_apply a
  let j₁ := idx 1 (by decide); let j₂ := idx 2 (by decide); let j₃ := idx 3 (by decide)
  have hj_ne {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : idx a ha ≠ idx b hb :=
    fun h ↦ hab (by
      have := congrArg (fun t : Fin 3 ↦ (st 1).perm ⟨1 + t.1, by omega⟩) h
      rwa [hidx_spec a ha, hidx_spec b hb] at this)
  have hj12 : j₁ ≠ j₂ := hj_ne (by decide) (by decide) (by decide)
  have hj13 : j₁ ≠ j₃ := hj_ne (by decide) (by decide) (by decide)
  have hj23 : j₂ ≠ j₃ := hj_ne (by decide) (by decide) (by decide)
  have hB₁_entry : (B₁ᵀ * B₁) j₁ j₁ = 676 / 145 ∧ (B₁ᵀ * B₁) j₂ j₁ = 0 ∧
      (B₁ᵀ * B₁) j₃ j₁ = 0 ∧ (B₁ᵀ * B₁) j₂ j₂ = 3969 / 2500 ∧
      (B₁ᵀ * B₁) j₂ j₃ = 5292 / 2500 ∧ (B₁ᵀ * B₁) j₃ j₂ = 5292 / 2500 ∧
      (B₁ᵀ * B₁) j₃ j₃ = 7056 / 2500 := by
    have ent (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (v : ℝ)
        (hv : (singV11Sᵀ * singV11S) 0 0 * v = (singV11Sᵀ * singV11S) 0 0 *
          (singV11Sᵀ * singV11S) a b - (singV11Sᵀ * singV11S) 0 a * (singV11Sᵀ * singV11S) 0 b) :
        (B₁ᵀ * B₁) (idx a ha) (idx b hb) = v := by
      have h := hblk22 (idx a ha) (idx b hb); rw [hidx_spec a ha, hidx_spec b hb, ← hv] at h
      exact mul_left_cancel₀ (by rw [hM 0 0]; norm_num) h
    refine ⟨ent 1 1 ?_ ?_ _ (by simp only [hM]; norm_num),
      ent 2 1 ?_ ?_ _ (by simp only [hM]; norm_num),
      ent 3 1 ?_ ?_ _ (by simp only [hM]; norm_num),
      ent 2 2 ?_ ?_ _ (by simp only [hM]; norm_num),
      ent 2 3 ?_ ?_ _ (by simp only [hM]; norm_num),
      ent 3 2 ?_ ?_ _ (by simp only [hM]; norm_num),
      ent 3 3 ?_ ?_ _ (by simp only [hM]; norm_num)⟩ <;> decide
  have hsig0_lb : 676 / 145 ≤ B₁.singularValue 0 ^ 2 := by
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ if j = j₁ then 1 else 0
    have he₁ : ‖e₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j₁
        (fun j _ hj ↦ by simp [e₁, hj]) (by simp)]; simp [e₁]
    have hBe₁ : ‖B₁.toEuclideanLin e₁‖ ^ 2 = 676 / 145 := by
      rw [EuclideanSpace.norm_sq_eq, ← hB₁_entry.1, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (B₁.toEuclideanLin e₁).ofLp i = B₁ i j₁ by
          change (B₁ *ᵥ e₁.ofLp) i = _; simp [Matrix.mulVec, dotProduct, e₁],
        Real.norm_eq_abs, sq_abs, Matrix.transpose_apply, sq]
    have hle := (Matrix.norm_toEuclideanLin_le_spectralNorm B₁ e₁).trans_eq (by rw [he₁, mul_one])
    rw [← Matrix.singularValue_zero_eq_spectralNorm] at hle
    linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
  have hsteps := ((isPcaB3Trace_def singV11S 2 (by decide) st).mp hst).2.2
  obtain ⟨D₁, π₁', _, _, hD₁, hmax₁, _, hperm₂, _, _⟩ :=
    (pcaB3StepRel_def 2 1 (by decide) (by decide) (st 1) (st 2)).mp (hsteps 1)
  have hD1_s0 : 676 / 145 ≤ D₁.s ⟨0, by decide⟩ ^ 2 := by
    rwa [hD₁.singularValues_eq ⟨0, by decide⟩, ← Matrix.singularValue_def]
  have huniv : (Finset.univ : Finset (Fin 3)) = {j₁, j₂, j₃} := (Finset.eq_univ_of_card _ (by
    rw [Finset.card_insert_of_notMem (by simp [hj12, hj13]),
      Finset.card_insert_of_notMem (by simp [hj23]), Finset.card_singleton]; rfl)).symm
  have hsum3 (f : Fin 3 → ℝ) : (∑ t : Fin 3, f t) = f j₁ + f j₂ + f j₃ := by
    rw [huniv, Finset.sum_insert (by simp [hj12, hj13]), Finset.sum_insert (by simp [hj23]),
      Finset.sum_singleton, add_assoc]
  have hcol0_eq := fisher_mulVec_col_V (le_refl 3) hD₁ 0; let c : Fin 3 → ℝ := fun j ↦ D₁.V j 0
  have he_row (r : Fin 3) : (B₁ᵀ * B₁) r j₁ * c j₁ + (B₁ᵀ * B₁) r j₂ * c j₂ +
      (B₁ᵀ * B₁) r j₃ * c j₃ = D₁.s ⟨0, by decide⟩ ^ 2 * c r := by
    have h := congrFun hcol0_eq r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h; rwa [hsum3] at h
  have he2 := he_row j₂; have he3 := he_row j₃
  rw [hB₁_entry.2.1, hB₁_entry.2.2.2.1, hB₁_entry.2.2.2.2.1] at he2
  rw [hB₁_entry.2.2.1, hB₁_entry.2.2.2.2.2.1, hB₁_entry.2.2.2.2.2.2] at he3
  have hc23 : c j₂ = 0 ∧ c j₃ = 0 := by
    have h43 : 4 * c j₂ - 3 * c j₃ = 0 := (mul_eq_zero.mp (show D₁.s ⟨0, by decide⟩ ^ 2 *
      (4 * c j₂ - 3 * c j₃) = 0 by linarith)).resolve_left (by linarith)
    have hc2 : c j₂ = 0 := (mul_eq_zero.mp (show (D₁.s ⟨0, by decide⟩ ^ 2 - 441 / 100) *
      c j₂ = 0 by linarith)).resolve_left (by linarith)
    exact ⟨hc2, by linarith⟩
  have hcj1 : c j₁ ^ 2 = 1 := by
    have hVtV := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hD₁.2.1) 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at hVtV
    rw [hsum3] at hVtV; change c j₁ * c j₁ + c j₂ * c j₂ + c j₃ * c j₃ = 1 at hVtV
    rw [hc23.1, hc23.2] at hVtV; linarith [sq (c j₁)]
  have hmax_j1 := hmax₁ j₁
  rw [leverageScoreSq_eq_sum, leverageScoreSq_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one,
    Fin.castLE_zero] at hmax_j1
  change c j₁ ^ 2 ≤ c (π₁' ⟨0, by decide⟩) ^ 2 at hmax_j1
  have hpi1 : π₁' ⟨0, by decide⟩ = j₁ := by
    rcases (by simpa [huniv] using Finset.mem_univ (π₁' ⟨0, by decide⟩) :
        π₁' ⟨0, by decide⟩ = j₁ ∨ π₁' ⟨0, by decide⟩ = j₂ ∨
        π₁' ⟨0, by decide⟩ = j₃) with h | h | h
    exacts [h, by rw [h, hc23.1, hcj1] at hmax_j1; norm_num at hmax_j1,
      by rw [h, hc23.2, hcj1] at hmax_j1; norm_num at hmax_j1]
  rw [hperm₂, Equiv.Perm.mul_apply, embedPermRight_apply]; split_ifs with h
  · exact absurd h (by omega)
  · simpa only [show (⟨(1 : Fin 4).1 - 1, by decide⟩ : Fin 3) = ⟨0, by decide⟩ from rfl,
      hpi1] using hidx_spec 1 (by decide)

/-- **Erratum witness 3 (`sec4.tex`, Section 4.3, `alg_PCAB3`)**: for the `4 × 4` rank-3 matrix
`S = diag(10, 21/10, 2, 0) * Vᵀ` with `k = 2`, *every* valid iterative Algorithm 3 trace `st`
(`IsPcaB3Trace S 2 _ st`) selects columns `(0, 1)` (`(st 2).perm 0 = 0` and `(st 2).perm 1 = 1`),
making `V₁₁ = block11 2 _ (D.Vᵀ * P)` singular (`det = 0`) for `V` and for every SVD `D` of
`(st 0).R` — refuting the paper's equivalence claim between iterative `alg_PCAB3` and Theorem
`t_PCAB3`'s nonsingularity hypothesis on `V₁₁`. -/
theorem erratum_sec4_algPCAB3_singular_V11_witness :
    let σ : Fin 4 → ℝ := ![10, 21 / 10, 2, 0]
    let V : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 ↦
      if i.1 = 0 ∧ j.1 = 0 then 12 / 13 else if i.1 = 1 ∧ j.1 = 0 then 5 / 13
      else if i.1 = 2 ∧ j.1 = 1 then 3 / 5 else if i.1 = 3 ∧ j.1 = 1 then 4 / 5
      else if i.1 = 0 ∧ j.1 = 2 then 5 / 13 else if i.1 = 1 ∧ j.1 = 2 then -12 / 13
      else if i.1 = 2 ∧ j.1 = 3 then 4 / 5 else if i.1 = 3 ∧ j.1 = 3 then -3 / 5 else 0
    let S : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal σ * Vᵀ
    V ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      S.singularValue 0 = 10 ∧ S.singularValue 1 = 21 / 10 ∧
      S.singularValue 2 = 2 ∧ S.singularValue 3 = 0 ∧
      (∃ st : Fin 3 → QRFactors 4 4, IsPcaB3Trace S 2 (by decide) st) ∧
      ∀ st : Fin 3 → QRFactors 4 4, IsPcaB3Trace S 2 (by decide) st →
        (st 2).perm 0 = 0 ∧ (st 2).perm 1 = 1 ∧
        (block11 2 (by decide) (Vᵀ * Matrix.permMatrixHom (R := ℝ) (st 2).perm)).det = 0 ∧
        ¬ IsUnit (block11 2 (by decide) (Vᵀ * Matrix.permMatrixHom (R := ℝ) (st 2).perm)) ∧
        ∀ D : Matrix.FullSVD 4 4, D.IsFullSVD (st 0).R →
          (block11 2 (by decide) (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) (st 2).perm)).det = 0 ∧
          ¬ IsUnit (block11 2 (by decide)
            (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) (st 2).perm)) := by
  refine ⟨singV11V_mem_orthogonal, singV11_singularValues 0, singV11_singularValues 1,
    singV11_singularValues 2, singV11_singularValues 3,
    exists_pcaB3Trace (by decide : 2 ≤ 4) (le_refl 4) singV11S, fun st hst ↦ ?_⟩
  have hp2_0 : (st 2).perm 0 = 0 := by
    obtain ⟨_, _, _, _, _, _, _, hperm₂, _, _⟩ := (pcaB3StepRel_def 2 1 (by decide) (by decide)
      (st 1) (st 2)).mp (((isPcaB3Trace_def singV11S 2 (by decide) st).mp hst).2.2 1)
    rw [hperm₂, Equiv.Perm.mul_apply, embedPermRight_apply]; simpa using singV11_step0_perm hst
  have hp2_1 := singV11_step1_perm hst
  have hdet_zero (Q : Matrix (Fin 4) (Fin 4) ℝ) (h01 : Q 0 1 = 0) (h11 : Q 1 1 = 0) :
      (block11 2 (by decide) (Qᵀ * Matrix.permMatrixHom (R := ℝ) (st 2).perm)).det = 0 ∧
      ¬ IsUnit (block11 2 (by decide) (Qᵀ * Matrix.permMatrixHom (R := ℝ) (st 2).perm)) := by
    have hd : (block11 2 (by decide)
        (Qᵀ * Matrix.permMatrixHom (R := ℝ) (st 2).perm)).det = 0 := by
      rw [Matrix.det_fin_two]; simp only [block11_apply, mul_permMatrixHom]
      simp [hp2_0, hp2_1, h01, h11]
    exact ⟨hd, fun hu ↦ not_isUnit_zero (hd ▸ (Matrix.isUnit_iff_isUnit_det _).mp hu)⟩
  obtain ⟨hV_det, hV_nu⟩ := hdet_zero singV11V (by simp [singV11V]) (by simp [singV11V])
  refine ⟨hp2_0, hp2_1, hV_det, hV_nu, fun D hD ↦ ?_⟩
  have hc1 := (singV11_col_sq_of_fullSVD
    ((isPcaB3Trace_def singV11S 2 (by decide) st).mp hst).2.1 hD).2
  exact hdet_zero D.V (by simpa [singV11V] using hc1 0) (by simpa [singV11V] using hc1 1)

end Papers.arxiv_2205_04203
