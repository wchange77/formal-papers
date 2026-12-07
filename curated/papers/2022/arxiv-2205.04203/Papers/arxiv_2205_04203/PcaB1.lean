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

public import Papers.arxiv_2205_04203.SpectralAndQR

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Algorithm 1 (PCA Method B1): Existence, Diagonal Bounds, and Repaired Residual Theorem

Formalization of Section 4.1 (`sec4.tex`, Algorithm `alg_PCAB1`, Theorem `t_PCAB1`) and Appendix
A.1 (`sec_appendix1.tex`, Lemmas `l_PCAB1`, `l_PCAB1b`, `l_PCAB1tp`) inside
`namespace Papers.«arxiv-2205.04203»`, together with the sharp `2 × 2` erratum witness
(`erratum_sec4_tPCAB1_witness`) showing that the missing `√(p(p - k)) ≤ p` factor in Theorem
`t_PCAB1`'s printed upper bound `2^{p - k - 1} σ_{k+1}` is false without restoration.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04203

private theorem isOrthonormalCols_mul {m p r : ℕ} {Q₁ : Matrix (Fin m) (Fin p) ℝ}
    {Q₂ : Matrix (Fin p) (Fin r) ℝ} (hQ₁ : Q₁.IsOrthonormalCols)
    (hQ₂ : Q₂.IsOrthonormalCols) : (Q₁ * Q₂).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ₁ hQ₂ ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, hQ₁, Matrix.one_mul, hQ₂]

private theorem transpose_mem_orthogonalGroup {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mpr <| by
    rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ

private theorem norm_toLp_mulVec_of_mem_orthogonalGroup {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) (x : Fin p → ℝ) :
    ‖WithLp.toLp 2 (Q *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ :=
  ((isOrthonormalCols_iff_mem_orthogonalGroup Q).mpr hQ).norm_toEuclideanLin (WithLp.toLp 2 x)

private theorem abs_apply_le_norm_toLp {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    |x i| ≤ ‖WithLp.toLp 2 x‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg (WithLp.toLp 2 x))).mp <| by
    rw [EuclideanSpace.norm_sq_eq]; simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)

private theorem isPivotedQR_singularValue {n p : ℕ} {S Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} {π : Equiv.Perm (Fin p)}
    (hQR : IsPivotedQR S Q R π) (j : ℕ) : R.singularValue j = S.singularValue j := by
  rcases isPivotedQR_iff.mp hQR with ⟨hQ, -, hS⟩
  rw [← hQ.singularValue_mul_left R j, ← hS, singularValue_mul_permMatrixHom]

private theorem spectralNorm_block22_last_eq {m : ℕ} (hm : 1 ≤ m)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.spectralNorm (block22 (m - 1) (by omega) R) =
      |R ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩| := by
  let B := block22 (m - 1) (by omega) R; let i0 : Fin (m - (m - 1)) := ⟨0, by omega⟩
  have hsub : ∀ i : Fin (m - (m - 1)), i = i0 := fun i ↦ Fin.ext (by omega)
  change B.spectralNorm = _
  rw [show R ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ = B i0 i0 by simp [B, block22_apply, i0]]
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (abs_nonneg _)]; intro x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg x))).mp ?_
    have hcoord : (B.toEuclideanLin x).ofLp i0 = B i0 i0 * x.ofLp i0 :=
      Fintype.sum_eq_single i0 fun j hj ↦ absurd (hsub j) hj
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_eq_single i0 fun i hi ↦ absurd (hsub i) hi,
      Fintype.sum_eq_single i0 fun i hi ↦ absurd (hsub i) hi]
    change |(B.toEuclideanLin x).ofLp i0| ^ 2 ≤ _
    rw [hcoord]; simp only [Real.norm_eq_abs, sq_abs]; exact le_of_eq (by ring)
  · let e0 : EuclideanSpace ℝ (Fin (m - (m - 1))) := EuclideanSpace.single i0 1
    have hcoord : (B.toEuclideanLin e0).ofLp i0 = B i0 i0 := by
      change (B *ᵥ e0.ofLp) i0 = B i0 i0
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single i0 fun j hj ↦ by simp [e0, hj]]
      simp [e0]
    exact (hcoord ▸ abs_apply_le_norm_toLp (B.toEuclideanLin e0).ofLp i0).trans
      ((Matrix.norm_toEuclideanLin_le_spectralNorm B e0).trans_eq (by simp [e0]))

private theorem pcaB1Step_R_eq {n p : ℕ} {ℓ : ℕ} {hℓ1 : 1 ≤ ℓ} {hℓp : ℓ ≤ p}
    {s s' : QRFactors n p} (hR : s.R.IsUpperTriangular)
    (hStep : PcaB1StepRel ℓ hℓ1 hℓp s s') :
    ∃ (Q_step : Matrix (Fin p) (Fin p) ℝ) (π_step : Equiv.Perm (Fin p)),
      Q_step ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧ (∀ i : Fin p, ℓ ≤ i.1 → π_step i = i) ∧
      s'.perm = s.perm * π_step ∧ s'.Q = s.Q * Q_step ∧ s'.R.IsUpperTriangular ∧
      Q_step * s'.R = s.R * Matrix.permMatrixHom (R := ℝ) π_step := by
  rw [pcaB1StepRel_def] at hStep
  rcases hStep with ⟨-, -, π', Q', R'₁₁, -, -, hThin', hperm', hQ', hR'⟩
  rcases isThinQR_iff.mp hThin' with ⟨hQ'_orth, hR'₁₁_tri, hB_qr⟩
  let Q_step := blockDiagJoin ℓ hℓp Q' 1; let π_step := embedPermLeft ℓ hℓp π'
  have hQ'_mem := (isOrthonormalCols_iff_mem_orthogonalGroup Q').mp hQ'_orth
  have hQ_step_mem := blockDiagJoin_mem_orthogonalGroup ℓ hℓp hQ'_mem
    (1 : Matrix.orthogonalGroup (Fin (p - ℓ)) ℝ).2
  have hR'_tri := hR' ▸ isUpperTriangular_fromFinBlocks_zero21 ℓ hℓp
    hR'₁₁_tri (block22_isUpperTriangular ℓ hℓp hR)
  have heq : Q_step * s'.R = s.R * Matrix.permMatrixHom (R := ℝ) π_step := by
    dsimp only [Q_step, π_step]
    rw [hR', blockDiagJoin_def, fromFinBlocks_mul, permMatrixHom_embedPermLeft, blockDiagJoin_def]
    conv_rhs => rw [← fromFinBlocks_eq_self ℓ hℓp s.R,
      block21_eq_zero_of_isUpperTriangular ℓ hℓp hR, fromFinBlocks_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
      zero_add]
    rw [hB_qr, ← Matrix.mul_assoc Q' Q'ᵀ,
      (Matrix.mem_orthogonalGroup_iff (Fin ℓ) ℝ).mp hQ'_mem, Matrix.one_mul]
  exact ⟨Q_step, π_step, hQ_step_mem, fun i hi ↦ by
    simp [π_step, embedPermLeft_apply, show ¬ i.1 < ℓ by omega], hperm', hQ', hR'_tri, heq⟩

private theorem thinQR_singVec_witness {m : ℕ} (hm : 1 ≤ m)
    {B Q R : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ} {π : Equiv.Perm (Fin m)}
    (huv : IsSingPair B (m - 1) u v)
    (hmax : ∀ j : Fin m, |v j| ≤ |v (π ⟨m - 1, by omega⟩)|)
    (hQR : IsThinQR (B * Matrix.permMatrixHom (R := ℝ) π) Q R) :
    let w := (Matrix.permMatrixHom (R := ℝ) π)ᵀ *ᵥ v
    (∀ j : Fin m, |w j| ≤ |w ⟨m - 1, by omega⟩|) ∧
      (Real.sqrt m)⁻¹ ≤ |w ⟨m - 1, by omega⟩| ∧
      ‖WithLp.toLp 2 (R *ᵥ w)‖ = B.singularValue (m - 1) := by
  rcases isSingPair_iff.mp huv with ⟨hu_norm, hv_norm, hBv, -⟩
  rcases isThinQR_iff.mp hQR with ⟨hQ_orth, -, hBP_eq⟩
  let P := Matrix.permMatrixHom (R := ℝ) π; let w := Pᵀ *ᵥ v
  have hw_norm : ‖WithLp.toLp 2 w‖ = 1 := by
    rw [norm_toLp_mulVec_of_mem_orthogonalGroup
      (transpose_mem_orthogonalGroup (permMatrixHom_mem_orthogonalGroup π)) v, hv_norm]
  have hw_max : ∀ j : Fin m, |w j| ≤ |w ⟨m - 1, by omega⟩| := fun j ↦ by
    simpa only [w, P, permMatrixHom_transpose_mulVec, Function.comp_apply] using hmax (π j)
  have hPPt : P * Pᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp (permMatrixHom_mem_orthogonalGroup π)
  refine ⟨hw_max, inv_sqrt_le_max_abs_of_unit hm hw_norm hw_max, ?_⟩
  rw [← norm_toLp_mulVec_of_mem_orthogonalGroup
    ((isOrthonormalCols_iff_mem_orthogonalGroup Q).mp hQ_orth) (R *ᵥ w),
    Matrix.mulVec_mulVec, ← hBP_eq,
    show (B * P) *ᵥ w = B.singularValue (m - 1) • u by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc B P Pᵀ, hPPt, Matrix.mul_one, hBv]]
  change ‖B.singularValue (m - 1) • WithLp.toLp 2 u‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Matrix.singularValue_nonneg B _),
    hu_norm, mul_one]

/-! ### 1. Lemma `l_PCAB1`: Revealing a Smallest Singular Value -/

/-- **Lemma `l_PCAB1` (`sec_appendix1.tex:46-78`)**: If `(u, v)` is a singular vector pair for
`σ_{m-1}(B)`, `π` moves a largest-magnitude coordinate of `v` to the last entry `m - 1`, and
`B * P = Q * R` is a thin QR factorization, then
`σ_{m-1}(B) ≤ |R_{m-1, m-1}| ≤ √m * σ_{m-1}(B)`. -/
theorem revealing_smallest_singularValue {m : ℕ} (hm : 1 ≤ m)
    {B Q R : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ} {π : Equiv.Perm (Fin m)}
    (huv : IsSingPair B (m - 1) u v)
    (hmax : ∀ j : Fin m, |v j| ≤ |v (π ⟨m - 1, by omega⟩)|)
    (hQR : IsThinQR (B * Matrix.permMatrixHom (R := ℝ) π) Q R) :
    B.singularValue (m - 1) ≤ |R ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩| ∧
      |R ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩| ≤ Real.sqrt m * B.singularValue (m - 1) := by
  rcases isThinQR_iff.mp hQR with ⟨hQ_orth, hR_tri, hBP_eq⟩
  let i_last : Fin m := ⟨m - 1, by omega⟩
  have hlow : B.singularValue (m - 1) ≤ |R i_last i_last| := by
    have hinter := singularValue_add_le_block22 (m - 1) (by omega)
      (block21_eq_zero_of_isUpperTriangular (m - 1) (by omega) hR_tri) 0
    rw [add_zero, Matrix.singularValue_zero_eq_spectralNorm,
      spectralNorm_block22_last_eq hm R] at hinter
    rwa [← singularValue_mul_permMatrixHom B π (m - 1), hBP_eq, singularValue_orthogonal_mul_left
      ((isOrthonormalCols_iff_mem_orthogonalGroup Q).mp hQ_orth) R (m - 1)]
  obtain ⟨-, hw_lb, hw_norm⟩ := thinQR_singVec_witness hm huv hmax hQR
  let w := (Matrix.permMatrixHom (R := ℝ) π)ᵀ *ᵥ v
  have hRw_last : (R *ᵥ w) i_last = R i_last i_last * w i_last := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single i_last fun j hj ↦ by
      have hne : j.1 ≠ m - 1 := Fin.val_ne_of_ne hj
      rw [hR_tri (Fin.lt_def.mpr (by have := j.2; dsimp [i_last]; omega)), zero_mul]]
  have hcoord : |R i_last i_last| * |w i_last| ≤ B.singularValue (m - 1) := by
    rw [← abs_mul, ← hRw_last, ← hw_norm]; exact abs_apply_le_norm_toLp (R *ᵥ w) i_last
  exact ⟨hlow, (inv_mul_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))).mp
    ((mul_le_mul_of_nonneg_right hw_lb (abs_nonneg _)).trans
      (by simpa only [mul_comm] using hcoord))⟩

/-! ### 2. Algorithm 1 Trace Existence and Pivoted-QR Invariants -/

/-- Single-step existence for Algorithm 1 (`alg_PCAB1`): from any state `s` and active block size
`1 ≤ ℓ ≤ p`, there exists a successor `s'` satisfying `PcaB1StepRel ℓ hℓ1 hℓp s s'`. -/
theorem pcaB1Step_exists {n p : ℕ} (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓp : ℓ ≤ p) (s : QRFactors n p) :
    ∃ s' : QRFactors n p, PcaB1StepRel ℓ hℓ1 hℓp s s' := by
  obtain ⟨u, v, huv⟩ := exists_singPair (block11 ℓ hℓp s.R) (ℓ - 1) (by omega)
  obtain ⟨π', hmax⟩ := exists_perm_max_at hℓ1 v ⟨ℓ - 1, by omega⟩
  obtain ⟨Q', R'₁₁, hThin', -, -⟩ :=
    exists_thin_qr_real (le_refl ℓ) (block11 ℓ hℓp s.R * Matrix.permMatrixHom (R := ℝ) π')
  exact ⟨⟨s.perm * embedPermLeft ℓ hℓp π', s.Q * blockDiagJoin ℓ hℓp Q' 1,
      fromFinBlocks ℓ hℓp R'₁₁ (Q'ᵀ * block12 ℓ hℓp s.R) 0 (block22 ℓ hℓp s.R)⟩,
    (pcaB1StepRel_def ℓ hℓ1 hℓp s _).mpr ⟨u, v, π', Q', R'₁₁, huv, hmax, hThin', rfl, rfl, rfl⟩⟩

/-- `PcaB1StepRel` preserves the pivoted QR invariant `IsPivotedQR S s.Q s.R s.perm`. -/
theorem pcaB1Step_preserves_isPivotedQR {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ}
    {ℓ : ℕ} {hℓ1 : 1 ≤ ℓ} {hℓp : ℓ ≤ p} {s s' : QRFactors n p}
    (hQR : IsPivotedQR S s.Q s.R s.perm) (hStep : PcaB1StepRel ℓ hℓ1 hℓp s s') :
    IsPivotedQR S s'.Q s'.R s'.perm := by
  rcases isPivotedQR_iff.mp hQR with ⟨hQ_orth, hR_tri, hS_eq⟩
  obtain ⟨Q_step, π_step, hQ_step_mem, -, hperm', hQ', hR'_tri, hQR_eq⟩ :=
    pcaB1Step_R_eq hR_tri hStep
  refine isPivotedQR_iff.mpr ⟨hQ' ▸ isOrthonormalCols_mul hQ_orth
    ((isOrthonormalCols_iff_mem_orthogonalGroup Q_step).mpr hQ_step_mem), hR'_tri, ?_⟩
  rw [hperm', map_mul, ← Matrix.mul_assoc, hS_eq, Matrix.mul_assoc, ← hQR_eq,
    ← Matrix.mul_assoc, ← hQ']

/-- Every `n × p` matrix `S` (`p ≤ n`) and `k < p` admits a complete Algorithm 1 execution trace
`IsPcaB1Trace S k hk st`. -/
theorem exists_pcaB1Trace {n p : ℕ} (hpn : p ≤ n) (S : Matrix (Fin n) (Fin p) ℝ)
    (k : ℕ) (hk : k < p) :
    ∃ st : Fin (p - k + 1) → QRFactors n p, IsPcaB1Trace S k hk st := by
  let qr0 := exists_thin_qr_real hpn S
  let seq : ℕ → QRFactors n p := Nat.rec ⟨1, qr0.choose, qr0.choose_spec.choose⟩ fun t s ↦
    if ht : t < p - k then (pcaB1Step_exists (p - t) (by omega) (by omega) s).choose else s
  refine ⟨fun t ↦ seq t.1, (isPcaB1Trace_def S k hk _).mpr
    ⟨rfl, qr0.choose_spec.choose_spec.1, fun t ↦ ?_⟩⟩
  have hseq : seq (t.1 + 1) =
      (pcaB1Step_exists (p - t.1) (by omega) (by omega) (seq t.1)).choose := by
    simp only [seq, t.2, ↓reduceDIte]
  exact hseq ▸ (pcaB1Step_exists (p - t.1) (by omega) (by omega) (seq t.1)).choose_spec

/-- Every state `st t` along an Algorithm 1 execution trace satisfies the pivoted QR invariant
`IsPivotedQR S (st t).Q (st t).R (st t).perm`. -/
theorem pcaB1Trace_invariant {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ}
    {k : ℕ} {hk : k < p} {st : Fin (p - k + 1) → QRFactors n p}
    (hst : IsPcaB1Trace S k hk st) (t : Fin (p - k + 1)) :
    IsPivotedQR S (st t).Q (st t).R (st t).perm := by
  rw [isPcaB1Trace_def] at hst
  induction t using Fin.induction with
  | zero => rw [isPivotedQR_iff, hst.1, map_one, Matrix.mul_one]; exact isThinQR_iff.mp hst.2.1
  | succ i ih => exact pcaB1Step_preserves_isPivotedQR ih (hst.2.2 i)

/-! ### 3. Lemma `l_PCAB1b`: Trailing Diagonal Bounds along the Trace -/

/-- **Lemma `l_PCAB1b` (`sec_appendix1.tex:80-202`)**: At step `t : Fin (p - k + 1)` of an
Algorithm 1 trace for `S`, every processed trailing diagonal entry `j` with `p - t.1 ≤ j.1`
satisfies `|(st t).R j j| ≤ √(j + 1) * σ_j(S)`. -/
theorem pcaB1Trace_diag_bounds {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ}
    {k : ℕ} {hk : k < p} {st : Fin (p - k + 1) → QRFactors n p}
    (hst : IsPcaB1Trace S k hk st) (t : Fin (p - k + 1)) (j : Fin p) (hj : p - t.1 ≤ j.1) :
    |(st t).R j j| ≤ Real.sqrt (j.1 + 1) * S.singularValue j.1 := by
  have hsteps := ((isPcaB1Trace_def S k hk st).mp hst).2.2
  induction t using Fin.induction with
  | zero => exfalso; have := j.2; change p - 0 ≤ j.1 at hj; omega
  | succ i ih =>
    rcases (pcaB1StepRel_def _ _ _ _ _).mp (hsteps i) with
      ⟨u, v, π', Q', R'₁₁, huv, hmax, hThin', -, -, hR'⟩
    have hi_le : p - (i.1 + 1) ≤ j.1 := by simpa only [Fin.val_succ] using hj
    let ℓ := p - i.1
    by_cases hcur : j.1 = ℓ - 1
    · have hrev := revealing_smallest_singularValue (by omega : 1 ≤ ℓ) huv hmax hThin'
      have hdiag_eq : (st i.succ).R j j = R'₁₁ ⟨ℓ - 1, by omega⟩ ⟨ℓ - 1, by omega⟩ := by
        rw [hR', fromFinBlocks_apply]
        split_ifs <;> first | (congr 1 <;> exact Fin.ext hcur) | (exfalso; omega)
      have hinter := (singularValue_block11_le ℓ (by omega) (st i.castSucc).R (ℓ - 1)).trans_eq
        (isPivotedQR_singularValue (pcaB1Trace_invariant hst i.castSucc) (ℓ - 1))
      rw [hdiag_eq, show (j.1 : ℝ) + 1 = (ℓ : ℝ) by exact_mod_cast (by omega : j.1 + 1 = ℓ), hcur]
      exact hrev.2.trans (mul_le_mul_of_nonneg_left hinter (Real.sqrt_nonneg _))
    · have hdiag_eq : (st i.succ).R j j = (st i.castSucc).R j j := by
        rw [hR', fromFinBlocks_apply]; split_ifs <;> first | (exfalso; omega) |
          (rw [block22_apply]; congr 1 <;> exact Fin.ext (by dsimp; omega))
      rw [hdiag_eq]; exact ih (by simpa only [Fin.val_castSucc] using (by omega : p - i.1 ≤ j.1))

/-! ### 4. Lemma `l_PCAB1tp` and Repaired Theorem `t_PCAB1` -/

private lemma pcaB1Trace_suffix_rel {n p k : ℕ} {S : Matrix (Fin n) (Fin p) ℝ}
    {hk : k < p} {st : Fin (p - k + 1) → QRFactors n p}
    (hst : IsPcaB1Trace S k hk st) (a d : ℕ) (had : a + d ≤ p - k) :
    ∃ (Q_ad : Matrix (Fin p) (Fin p) ℝ) (π_ad : Equiv.Perm (Fin p)),
      Q_ad ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧ (∀ i : Fin p, p - a ≤ i.1 → π_ad i = i) ∧
      (st ⟨a + d, by omega⟩).R =
        Q_adᵀ * (st ⟨a, by omega⟩).R * Matrix.permMatrixHom (R := ℝ) π_ad := by
  have hsteps := ((isPcaB1Trace_def S k hk st).mp hst).2.2
  induction d with
  | zero => exact ⟨1, 1, (1 : Matrix.orthogonalGroup (Fin p) ℝ).2, fun _ _ ↦ rfl, by simp⟩
  | succ d ih =>
    obtain ⟨Q_prev, π_prev, hQ_prev, hπ_prev, hR_prev⟩ := ih (by omega)
    let t : Fin (p - k) := ⟨a + d, by omega⟩
    obtain ⟨Q_step, π_step, hQ_step, hπ_step, -, -, -, hstep_eq⟩ :=
      pcaB1Step_R_eq (isPivotedQR_iff.mp (pcaB1Trace_invariant hst t.castSucc)).2.1 (hsteps t)
    refine ⟨Q_prev * Q_step, π_prev * π_step, ?_, fun i hi ↦ ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Q_step, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hQ_step,
        Matrix.one_mul, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hQ_prev]
    · change π_prev (π_step i) = i
      have : t.1 = a + d := rfl; rw [hπ_step i (by omega), hπ_prev i hi]
    · change (st t.succ).R = _; change _ = (Q_prev * Q_step)ᵀ * (st ⟨a, by omega⟩).R * _
      rw [← Matrix.one_mul (st t.succ).R,
        ← (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ_step, Matrix.mul_assoc, hstep_eq,
        ← Matrix.mul_assoc, show (st t.castSucc).R = (st ⟨a + d, by omega⟩).R from rfl, hR_prev,
        Matrix.transpose_mul, map_mul]; simp only [Matrix.mul_assoc]

private lemma pcaB1Step_singVec {n p : ℕ} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓp : ℓ ≤ p)
    {s s' : QRFactors n p} (hStep : PcaB1StepRel ℓ hℓ1 hℓp s s') :
    ∃ w : Fin p → ℝ,
      (∀ i : Fin p, ℓ ≤ i.1 → w i = 0) ∧
      (∀ i : Fin p, |w i| ≤ |w ⟨ℓ - 1, by omega⟩|) ∧
      (Real.sqrt ℓ)⁻¹ ≤ |w ⟨ℓ - 1, by omega⟩| ∧
      ‖WithLp.toLp 2 (s'.R *ᵥ w)‖ = (block11 ℓ hℓp s.R).singularValue (ℓ - 1) := by
  rw [pcaB1StepRel_def] at hStep
  rcases hStep with ⟨u, v, π', Q', R'₁₁, huv, hmax, hThin', -, -, hR'⟩
  obtain ⟨hw₀_max, hw₀_lb, hw₀_norm⟩ := thinQR_singVec_witness hℓ1 huv hmax hThin'
  let w₀ : Fin ℓ → ℝ := (Matrix.permMatrixHom (R := ℝ) π')ᵀ *ᵥ v
  let w : Fin p → ℝ := fun i ↦ if hi : i.1 < ℓ then w₀ ⟨i.1, hi⟩ else 0
  have hw_last : w ⟨ℓ - 1, by omega⟩ = w₀ ⟨ℓ - 1, by omega⟩ := by
    simp [w, show ℓ - 1 < ℓ by omega]
  refine ⟨w, fun i hi ↦ by simp [w, show ¬ i.1 < ℓ by omega], fun i ↦ ?_, hw_last ▸ hw₀_lb, ?_⟩
  · rw [hw_last]; by_cases hi : i.1 < ℓ
    · simpa only [w, hi, ↓reduceDIte] using hw₀_max ⟨i.1, hi⟩
    · simp [w, hi]
  · have hcoord : ∀ i : Fin p,
        (s'.R *ᵥ w) i = if hi : i.1 < ℓ then (R'₁₁ *ᵥ w₀) ⟨i.1, hi⟩ else 0 := fun i ↦ by
      rw [Matrix.mulVec, dotProduct, sum_fin_split ℓ hℓp]
      have h0 : (∑ r : Fin (p - ℓ), s'.R i ⟨ℓ + r.1, by omega⟩ * w ⟨ℓ + r.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [w, show ¬ ℓ + r.1 < ℓ by omega]
      rw [h0, add_zero, hR']; split_ifs with hi
      · exact Finset.sum_congr rfl fun r _ ↦ by simp [fromFinBlocks_apply, hi, r.2, w]
      · exact Finset.sum_eq_zero fun r _ ↦ by simp [fromFinBlocks_apply, hi, r.2]
    have hnorm_pad : ‖WithLp.toLp 2 (s'.R *ᵥ w)‖ = ‖WithLp.toLp 2 (R'₁₁ *ᵥ w₀)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_split ℓ hℓp]
        have h0 : (∑ t : Fin (p - ℓ),
            ‖(WithLp.toLp 2 (s'.R *ᵥ w)).ofLp ⟨ℓ + t.1, by omega⟩‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by simp [hcoord, show ¬ ℓ + t.1 < ℓ by omega]
        rw [h0, add_zero]; exact Finset.sum_congr rfl fun t _ ↦ by simp [hcoord, t.2]
    exact hnorm_pad.trans hw₀_norm

private lemma pcaB1Trace_col_witness {n p k : ℕ} {S : Matrix (Fin n) (Fin p) ℝ}
    {hk : k < p} {st : Fin (p - k + 1) → QRFactors n p}
    (hst : IsPcaB1Trace S k hk st) (j : Fin (p - k)) :
    ∃ z : Fin p → ℝ,
      (∀ i : Fin p, k + j.1 + 1 ≤ i.1 → z i = 0) ∧
      (∀ i : Fin p, |z i| ≤ |z ⟨k + j.1, by omega⟩|) ∧
      (Real.sqrt p)⁻¹ ≤ |z ⟨k + j.1, by omega⟩| ∧
      ‖WithLp.toLp 2 ((st (Fin.last (p - k))).R *ᵥ z)‖ ≤ S.singularValue k := by
  have hsteps := ((isPcaB1Trace_def S k hk st).mp hst).2.2
  let t : Fin (p - k) := ⟨p - k - 1 - j.1, by omega⟩; let ℓ := p - t.1
  have hℓ_eq : ℓ = k + j.1 + 1 := by dsimp [ℓ, t]; omega
  obtain ⟨w, hw_zero, hw_max, hw_lb, hw_norm⟩ :=
    pcaB1Step_singVec (by omega : 1 ≤ ℓ) (by omega : ℓ ≤ p) (hsteps t)
  obtain ⟨Q_tail, π_tail, hQ_tail, hπ_tail, hR_tail⟩ :=
    pcaB1Trace_suffix_rel hst (t.1 + 1) (p - k - (t.1 + 1)) (by omega)
  rw [show (⟨t.1 + 1 + (p - k - (t.1 + 1)), by omega⟩ : Fin (p - k + 1)) =
      Fin.last (p - k) from Fin.ext (by dsimp [Fin.last]; omega),
    show (⟨t.1 + 1, by omega⟩ : Fin (p - k + 1)) = t.succ from Fin.ext rfl] at hR_tail
  let P_tail := Matrix.permMatrixHom (R := ℝ) π_tail; let z : Fin p → ℝ := P_tailᵀ *ᵥ w
  have hz_eq : z = w ∘ π_tail := permMatrixHom_transpose_mulVec π_tail w
  have hfix_ge : ∀ i : Fin p, k + j.1 ≤ i.1 → π_tail i = i := fun i hi ↦ hπ_tail i (by omega)
  have hz_last : z ⟨k + j.1, by omega⟩ = w ⟨ℓ - 1, by omega⟩ := by
    rw [hz_eq, Function.comp_apply, hfix_ge ⟨k + j.1, by omega⟩ le_rfl]
    congr 1; exact Fin.ext (by dsimp; omega)
  refine ⟨z, fun i hi ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · rw [hz_eq, Function.comp_apply, hfix_ge i (by omega)]; exact hw_zero i (by omega)
  · rw [hz_last, hz_eq, Function.comp_apply]; exact hw_max (π_tail i)
  · exact hz_last ▸ (inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : ℓ ≤ p)))).trans hw_lb
  · have hPPt : P_tail * P_tailᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp (permMatrixHom_mem_orthogonalGroup π_tail)
    rw [show (st (Fin.last (p - k))).R *ᵥ z = Q_tailᵀ *ᵥ ((st t.succ).R *ᵥ w) by
        dsimp only [z]
        rw [hR_tail, Matrix.mulVec_mulVec,
          Matrix.mul_assoc (Q_tailᵀ * (st t.succ).R) P_tail P_tailᵀ, hPPt, Matrix.mul_one,
          ← Matrix.mulVec_mulVec],
      norm_toLp_mulVec_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_tail), hw_norm]
    exact (singularValue_block11_le ℓ (by omega) (st t.castSucc).R (ℓ - 1)).trans_eq
      (isPivotedQR_singularValue (pcaB1Trace_invariant hst t.castSucc) (ℓ - 1)) |>.trans
      (Matrix.singularValue_antitone S (by omega : k ≤ ℓ - 1))

/-- **Lemma `l_PCAB1tp` (`sec_appendix1.tex:204-322`)**: At termination of Algorithm 1 for
`k < p`, the trailing `(p - k) × (p - k)` block `R₂₂` satisfies
`‖R₂₂‖₂ ≤ √(p (p - k)) * 2^{p - k - 1} * σ_{k+1}(S) ≤ p * 2^{p - k - 1} * σ_{k+1}(S)`. -/
theorem l_PCAB1tp {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ}
    {k : ℕ} {hk : k < p} {st : Fin (p - k + 1) → QRFactors n p}
    (hst : IsPcaB1Trace S k hk st) :
    Matrix.spectralNorm (block22 k hk.le (st (Fin.last (p - k))).R) ≤
        Real.sqrt (p * (p - k)) * (2 : ℝ) ^ (p - k - 1) * S.singularValue k ∧
      Matrix.spectralNorm (block22 k hk.le (st (Fin.last (p - k))).R) ≤
        (p : ℝ) * (2 : ℝ) ^ (p - k - 1) * S.singularValue k := by
  let R_fin := (st (Fin.last (p - k))).R
  have hQR_fin := isPivotedQR_iff.mp (pcaB1Trace_invariant hst (Fin.last (p - k)))
  choose z hz_zero hz_max hz_lb hz_norm using pcaB1Trace_col_witness hst
  let Z : Matrix (Fin p) (Fin (p - k)) ℝ := Matrix.of fun i j ↦ z j i
  let Z₂ := rowBlockBot k hk.le Z; let R₂₂ := block22 k hk.le R_fin
  have hp_inv : 0 < (Real.sqrt p)⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < p)))
  have hZ₂_tri : Z₂.IsUpperTriangular := fun i j hij ↦ by
    simpa only [Z₂, Z, rowBlockBot_apply, Matrix.of_apply] using
      hz_zero j ⟨k + i.1, by omega⟩ (by have : j.1 < i.1 := hij; dsimp; omega)
  have hZ₂_diag_lb : ∀ j : Fin (p - k), (Real.sqrt p)⁻¹ ≤ |Z₂ j j| := fun j ↦ by
    simpa only [Z₂, Z, rowBlockBot_apply, Matrix.of_apply] using hz_lb j
  have hZ₂_diag_ne : ∀ j : Fin (p - k), Z₂ j j ≠ 0 := fun j h0 ↦ by
    have hle := hZ₂_diag_lb j; rw [h0, abs_zero] at hle; linarith
  have hZ₂_le : ∀ i j : Fin (p - k), |Z₂ i j| ≤ |Z₂ j j| := fun i j ↦ by
    simpa only [Z₂, Z, rowBlockBot_apply, Matrix.of_apply] using hz_max j ⟨k + i.1, by omega⟩
  let W : Matrix (Fin (p - k)) (Fin (p - k)) ℝ := Matrix.of fun i j ↦ Z₂ i j / Z₂ j j
  let D := Matrix.diagonal (fun j ↦ Z₂ j j); let D_inv := Matrix.diagonal (fun j ↦ (Z₂ j j)⁻¹)
  have hZ₂_fac : Z₂ = W * D := by
    ext i j; rw [Matrix.mul_diagonal]; simp [W, div_mul_cancel₀ _ (hZ₂_diag_ne j)]
  obtain ⟨hW_unit, hW_inv_le⟩ := spectralNorm_inv_le_two_pow_of_isUpperTriangular (W := W)
    (by omega : 1 ≤ p - k) (fun i j hij ↦ by simp [W, hZ₂_tri hij])
    (fun j ↦ by simp [W, div_self (hZ₂_diag_ne j)]) fun i j ↦ by
      simp only [W, Matrix.of_apply, abs_div]; exact div_le_one_of_le₀ (hZ₂_le i j) (abs_nonneg _)
  have hDDinv : D * D_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h <;> [subst h; rfl]; exact mul_inv_cancel₀ (hZ₂_diag_ne i)
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hZ₂_diag_ne j
  have hD_inv_le : Matrix.spectralNorm D⁻¹ ≤ Real.sqrt p := by
    rw [Matrix.inv_eq_right_inv hDDinv, Matrix.spectralNorm_le_iff (Real.sqrt_nonneg p)]; intro x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg p) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show (D_inv.toEuclideanLin x).ofLp j = (Z₂ j j)⁻¹ * x.ofLp j from
        Matrix.mulVec_diagonal _ _ j, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, mul_pow]
    have hinv_le : |(Z₂ j j)⁻¹| ≤ Real.sqrt p :=
      abs_inv (Z₂ j j) ▸ (inv_anti₀ hp_inv (hZ₂_diag_lb j)).trans_eq (inv_inv _)
    exact mul_le_mul_of_nonneg_right (by
      rw [← sq_abs]
      exact ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg p)).mpr hinv_le).trans_eq
        (Real.sq_sqrt (Nat.cast_nonneg p))) (sq_nonneg _)
  have hbot_eq : rowBlockBot k hk.le (R_fin * Z) = R₂₂ * Z₂ := by
    ext i j; rw [rowBlockBot_apply, Matrix.mul_apply, sum_fin_split k hk.le, Matrix.mul_apply]
    have h21 := block21_eq_zero_of_isUpperTriangular k hk.le hQR_fin.2.1
    rw [Finset.sum_eq_zero fun t _ ↦ by
      have ht : R_fin ⟨k + i.1, by omega⟩ (Fin.castLE hk.le t) = 0 := by
        simpa only [block21_apply, Matrix.zero_apply] using congrFun (congrFun h21 i) t
      rw [ht, zero_mul], zero_add]; simp [R₂₂, Z₂, block22_apply, rowBlockBot_apply]
  have hRZ_le :
      Matrix.spectralNorm (R₂₂ * Z₂) ≤ Real.sqrt ((p - k : ℕ) : ℝ) * S.singularValue k := by
    rw [← hbot_eq]
    refine spectralNorm_le_sqrt_card_mul_max_colNorm (rowBlockBot k hk.le (R_fin * Z))
      (Matrix.singularValue_nonneg S k) fun j ↦
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_).trans (hz_norm j)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_split k hk.le]
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
        have heq : (rowBlockBot k hk.le (R_fin * Z)) i j =
            ((st (Fin.last (p - k))).R *ᵥ z j) ⟨k + i.1, by omega⟩ := by
          rw [rowBlockBot_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]; rfl
        change ‖(rowBlockBot k hk.le (R_fin * Z)) i j‖ ^ 2 = _; rw [heq]))
  have hR₂₂_eq : R₂₂ = (R₂₂ * Z₂) * (D⁻¹ * W⁻¹) := by
    rw [hZ₂_fac]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D D⁻¹ W⁻¹,
      Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit), Matrix.one_mul,
      Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW_unit), Matrix.mul_one]
  have hsig_nn := Matrix.singularValue_nonneg S k
  have hmain : Matrix.spectralNorm R₂₂ ≤
      Real.sqrt (p * (p - k)) * (2 : ℝ) ^ (p - k - 1) * S.singularValue k := by
    refine ((congrArg Matrix.spectralNorm hR₂₂_eq).le.trans
      ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _)))).trans
      ((mul_le_mul hRZ_le (mul_le_mul hD_inv_le hW_inv_le (Matrix.spectralNorm_nonneg _)
        (Real.sqrt_nonneg _)) (mul_nonneg (Matrix.spectralNorm_nonneg _)
        (Matrix.spectralNorm_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) hsig_nn)).trans_eq ?_)
    rw [← mul_assoc, mul_assoc _ (S.singularValue k), mul_comm (S.singularValue k),
      ← mul_assoc, mul_comm (Real.sqrt ((p - k : ℕ) : ℝ)) (Real.sqrt p),
      ← Real.sqrt_mul (Nat.cast_nonneg p), Nat.cast_sub hk.le]; ring
  have hp_le : Real.sqrt (p * (p - k)) ≤ (p : ℝ) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (Nat.cast_nonneg p))).trans_eq (Real.sqrt_mul_self (Nat.cast_nonneg p))
  exact ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp_le (by positivity)) hsig_nn)⟩

/-- **CSS residual spectral-norm identity (`sec3.tex`, eq. `e_c2b`)**: whenever `S * P = Q * R`
is a pivoted QR factorization with invertible leading block `IsUnit (block11 k hk R)`,
`‖(I - S₁ S₁†) S₂‖₂ = ‖R₂₂‖₂`. -/
theorem cssResidual_spectralNorm_eq_block22 {n p : ℕ} {S Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} {π : Equiv.Perm (Fin p)} {k : ℕ} (hk : k ≤ p)
    (hQR : IsPivotedQR S Q R π) (h11 : IsUnit (block11 k hk R)) :
    Matrix.spectralNorm
        (cssResidual (colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π))
          (colBlockRight k hk (S * Matrix.permMatrixHom (R := ℝ) π))) =
      Matrix.spectralNorm (block22 k hk R) := by
  rcases isPivotedQR_iff.mp hQR with ⟨hQ_orth, hR_tri, hS_eq⟩
  let Q₁ := colBlockLeft k hk Q; let Q₂ := colBlockRight k hk Q
  let R₁₁ := block11 k hk R; let R₁₂ := block12 k hk R; let R₂₂ := block22 k hk R
  let S₁ := colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π)
  let S₂ := colBlockRight k hk (S * Matrix.permMatrixHom (R := ℝ) π)
  have hQ₁tQ₁ : Q₁ᵀ * Q₁ = 1 :=
    Matrix.isOrthonormalCols_iff.mp (colBlockLeft_isOrthonormalCols k hk hQ_orth)
  have hS₁ : S₁ = Q₁ * R₁₁ := by
    change colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π) = _
    rw [hS_eq]; exact colBlockLeft_mul_of_block21_eq_zero k hk Q
      (block21_eq_zero_of_isUpperTriangular k hk hR_tri)
  have hS₂ : S₂ = Q₁ * R₁₂ + Q₂ * R₂₂ := by
    change colBlockRight k hk (S * Matrix.permMatrixHom (R := ℝ) π) = _
    rw [hS_eq]; exact colBlockRight_mul k hk Q R
  have hdet11 := (Matrix.isUnit_iff_isUnit_det R₁₁).mp h11
  let G : Matrix (Fin k) (Fin n) ℝ := R₁₁⁻¹ * Q₁ᵀ
  have hSG : S₁ * G = Q₁ * Q₁ᵀ := by
    rw [hS₁, Matrix.mul_assoc, ← Matrix.mul_assoc R₁₁, Matrix.mul_nonsing_inv R₁₁ hdet11,
      Matrix.one_mul]
  have hGS : G * S₁ = 1 := by
    rw [hS₁, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, hQ₁tQ₁, Matrix.one_mul,
      Matrix.nonsing_inv_mul R₁₁ hdet11]
  have hMP : Matrix.IsMoorePenroseInverse S₁ G := ⟨
    by rw [hSG, Matrix.mul_assoc, hS₁, ← Matrix.mul_assoc Q₁ᵀ, hQ₁tQ₁, Matrix.one_mul],
    by rw [Matrix.mul_assoc, hSG, ← Matrix.mul_assoc G, Matrix.mul_assoc R₁₁⁻¹ Q₁ᵀ, hQ₁tQ₁,
      Matrix.mul_one],
    by rw [hSG]; change (Q₁ * Q₁ᵀ)ᴴ = _; rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose],
    hGS.symm ▸ Matrix.isHermitian_one⟩
  change Matrix.spectralNorm (cssResidual S₁ S₂) = Matrix.spectralNorm R₂₂
  rw [cssResidual_def, Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP, hSG, hS₂,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc Q₁ Q₁ᵀ (Q₁ * R₁₂),
    ← Matrix.mul_assoc Q₁ᵀ Q₁ R₁₂, hQ₁tQ₁, Matrix.one_mul, Matrix.mul_assoc Q₁ Q₁ᵀ (Q₂ * R₂₂),
    ← Matrix.mul_assoc Q₁ᵀ Q₂ R₂₂, colBlockLeft_transpose_mul_colBlockRight k hk hQ_orth,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, add_sub_cancel_left]
  exact (colBlockRight_isOrthonormalCols k hk hQ_orth).spectralNorm_mul_left R₂₂

/-- **Repaired Theorem `t_PCAB1` (`sec4.tex:102-119`)**: Along any Algorithm 1 trace for `S` and
`1 ≤ k < p`, the final factorization `(P, Q, R)` is a pivoted QR decomposition `S P = Q R` whose
trailing block `R₂₂` satisfies `σ_{k+1}(S) ≤ ‖R₂₂‖₂ ≤ √(p(p-k)) * 2^{p-k-1} * σ_{k+1}(S)` and
`‖R₂₂‖₂ ≤ p * 2^{p-k-1} * σ_{k+1}(S)`, and whenever `R₁₁` is invertible
(`IsUnit (block11 k hkp.le s.R)`), `‖(I - S₁ S₁†) S₂‖₂ = ‖R₂₂‖₂`. -/
theorem t_PCAB1 {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) {st : Fin (p - k + 1) → QRFactors n p}
    (hst : IsPcaB1Trace S k hkp st) :
    let s := st (Fin.last (p - k))
    let S₁ := colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ) s.perm)
    let S₂ := colBlockRight k hkp.le (S * Matrix.permMatrixHom (R := ℝ) s.perm)
    let R₂₂ := block22 k hkp.le s.R
    IsPivotedQR S s.Q s.R s.perm ∧
      S.singularValue k ≤ Matrix.spectralNorm R₂₂ ∧
      Matrix.spectralNorm R₂₂ ≤
        Real.sqrt (p * (p - k)) * (2 : ℝ) ^ (p - k - 1) * S.singularValue k ∧
      Matrix.spectralNorm R₂₂ ≤ (p : ℝ) * (2 : ℝ) ^ (p - k - 1) * S.singularValue k ∧
      (IsUnit (block11 k hkp.le s.R) →
        Matrix.spectralNorm (cssResidual S₁ S₂) = Matrix.spectralNorm R₂₂) := by
  dsimp only; have hQR := pcaB1Trace_invariant hst (Fin.last (p - k))
  have hlow : S.singularValue k ≤
      Matrix.spectralNorm (block22 k hkp.le (st (Fin.last (p - k))).R) := by
    have hinter := singularValue_add_le_block22 k hkp.le
      (block21_eq_zero_of_isUpperTriangular k hkp.le (isPivotedQR_iff.mp hQR).2.1) 0
    rw [add_zero, Matrix.singularValue_zero_eq_spectralNorm] at hinter
    exact (isPivotedQR_singularValue hQR k) ▸ hinter
  have hup1 := (l_PCAB1tp hst).1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsqrt_le : Real.sqrt (p * (p - k)) ≤ (p : ℝ) :=
    (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (sub_lt_self (p : ℝ) hk_pos).le (Nat.cast_nonneg p))).trans_eq
      (Real.sqrt_mul_self (Nat.cast_nonneg p))
  have hup2 : Matrix.spectralNorm (block22 k hkp.le (st (Fin.last (p - k))).R) ≤
      (p : ℝ) * (2 : ℝ) ^ (p - k - 1) * S.singularValue k :=
    hup1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsqrt_le (by positivity)) (Matrix.singularValue_nonneg S k))
  exact ⟨hQR, hlow, hup1, hup2, fun h11 ↦ cssResidual_spectralNorm_eq_block22 hkp.le hQR h11⟩

/-- Existential form of the repaired Algorithm 1 (PCA B1) theorem: for `1 ≤ k < p ≤ n` and any
matrix `S : Matrix (Fin n) (Fin p) ℝ`, there exists an Algorithm 1 execution trace `st` whose
final pivoted QR factorization `(P, Q, R)` satisfies all bounds and the `IsUnit R₁₁`-guarded
CSS residual identity of `t_PCAB1`. -/
theorem t_PCAB1_exists {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p ≤ n)
    (S : Matrix (Fin n) (Fin p) ℝ) :
    ∃ st : Fin (p - k + 1) → QRFactors n p,
      IsPcaB1Trace S k hkp st ∧
        let s := st (Fin.last (p - k))
        let S₁ := colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ) s.perm)
        let S₂ := colBlockRight k hkp.le (S * Matrix.permMatrixHom (R := ℝ) s.perm)
        let R₂₂ := block22 k hkp.le s.R
        IsPivotedQR S s.Q s.R s.perm ∧
          S.singularValue k ≤ Matrix.spectralNorm R₂₂ ∧
          Matrix.spectralNorm R₂₂ ≤
            Real.sqrt (p * (p - k)) * (2 : ℝ) ^ (p - k - 1) * S.singularValue k ∧
          Matrix.spectralNorm R₂₂ ≤ (p : ℝ) * (2 : ℝ) ^ (p - k - 1) * S.singularValue k ∧
          (IsUnit (block11 k hkp.le s.R) →
            Matrix.spectralNorm (cssResidual S₁ S₂) = Matrix.spectralNorm R₂₂) := by
  obtain ⟨st, hst⟩ := exists_pcaB1Trace hpn S k hkp
  exact ⟨st, hst, t_PCAB1 hk1 hkp hst⟩

/-- Relative numerical-rank form of the repaired Algorithm 1 (PCA B1) theorem: if
`1 ≤ k < p ≤ n` and `IsRelNumericalRank S η k`, then Algorithm 1 produces a pivoted QR trace
whose trailing block `R₂₂` satisfies the lower bound `σ_k(S) ≤ ‖R₂₂‖₂`, the tolerance upper
bounds in terms of `η * σ₀(S)`, and the `IsUnit R₁₁`-guarded CSS residual identity. -/
theorem t_PCAB1_of_isRelNumericalRank {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} {η : ℝ} (hrank : IsRelNumericalRank S η k) :
    ∃ st : Fin (p - k + 1) → QRFactors n p,
      IsPcaB1Trace S k hkp st ∧
        let s := st (Fin.last (p - k))
        let P := Matrix.permMatrixHom (R := ℝ) s.perm
        let S₁ := colBlockLeft k hkp.le (S * P)
        let S₂ := colBlockRight k hkp.le (S * P)
        let R₂₂ := block22 k hkp.le s.R
        IsPivotedQR S s.Q s.R s.perm ∧
          S.singularValue k ≤ Matrix.spectralNorm R₂₂ ∧
          Matrix.spectralNorm R₂₂ ≤
            Real.sqrt (p * (p - k)) * (2 : ℝ) ^ (p - k - 1) * (η * S.singularValue 0) ∧
          Matrix.spectralNorm R₂₂ ≤
            (p : ℝ) * (2 : ℝ) ^ (p - k - 1) * (η * S.singularValue 0) ∧
          (IsUnit (block11 k hkp.le s.R) →
            Matrix.spectralNorm (cssResidual S₁ S₂) = Matrix.spectralNorm R₂₂) := by
  obtain ⟨st, hst, hQR, hlow, hup1, hup2, hcss⟩ := t_PCAB1_exists hk1 hkp hpn S
  have hrel : S.singularValue k ≤ η * S.singularValue 0 :=
    ((isRelNumericalRank_iff_of_pos hk1).mp hrank).2
  have hup1' : Matrix.spectralNorm (block22 k hkp.le (st (Fin.last (p - k))).R) ≤
      Real.sqrt (p * (p - k)) * (2 : ℝ) ^ (p - k - 1) * (η * S.singularValue 0) :=
    hup1.trans (mul_le_mul_of_nonneg_left hrel (by positivity))
  have hup2' : Matrix.spectralNorm (block22 k hkp.le (st (Fin.last (p - k))).R) ≤
      (p : ℝ) * (2 : ℝ) ^ (p - k - 1) * (η * S.singularValue 0) :=
    hup2.trans (mul_le_mul_of_nonneg_left hrel (by positivity))
  exact ⟨st, hst, hQR, hlow, hup1', hup2', hcss⟩

/-! ### 5. Erratum Witness for the Unrepaired Bound in Theorem `t_PCAB1` -/

/-- **Erratum witness (`sec4.tex:115`, `erratum_sec4_tPCAB1_witness`)**: For the `2 × 2` matrix
`S = ![![2, 2], ![1, -1]]` and `k = 1`, `σ₂(S) = √2` and Algorithm 1 admits an execution trace;
moreover, for *every* Algorithm 1 execution trace `st` on `(S, k = 1)`, `R₁₁` is invertible and
`‖(I - S₁ S₁†) S₂‖₂ = ‖R₂₂‖₂ = 4 / √5 > √2 = 2^{2 - 1 - 1} σ₂(S)`. Thus Theorem `t_PCAB1`'s
printed upper bound `2^{p - k - 1} σ_{k+1}` fails without the `√(p(p - k)) ≤ p` factor. -/
theorem erratum_sec4_tPCAB1_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = 0 then 2 else if j.1 = 0 then 1 else -1
    S.singularValue 1 = Real.sqrt 2 ∧
      (∃ st : Fin (2 - 1 + 1) → QRFactors 2 2, IsPcaB1Trace S 1 (by decide) st) ∧
      ∀ st : Fin (2 - 1 + 1) → QRFactors 2 2, IsPcaB1Trace S 1 (by decide) st →
        let s := st (Fin.last (2 - 1))
        let S₁ := colBlockLeft 1 (by decide) (S * Matrix.permMatrixHom (R := ℝ) s.perm)
        let S₂ := colBlockRight 1 (by decide) (S * Matrix.permMatrixHom (R := ℝ) s.perm)
        IsUnit (block11 1 (by decide) s.R) ∧
          Matrix.spectralNorm (block22 1 (by decide) s.R) = 4 / Real.sqrt 5 ∧
          Matrix.spectralNorm (cssResidual S₁ S₂) = 4 / Real.sqrt 5 ∧
          (2 : ℝ) ^ (2 - 1 - 1) * S.singularValue 1 <
            Matrix.spectralNorm (block22 1 (by decide) s.R) := by
  dsimp only
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 then 2 else if j.1 = 0 then 1 else -1
  let d : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 2 * Real.sqrt 2 else Real.sqrt 2
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    have hinv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two, hinv_sq]; norm_num
  have hsig1 : S.singularValue 1 = Real.sqrt 2 := by
    rw [show S = Matrix.diagonal d * Vᵀ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, d, V, Matrix.diagonal_mul],
      singularValue_mul_orthogonal_right _ (transpose_mem_orthogonalGroup hV_orth)]
    have hd_nn : ∀ i : Fin 2, 0 ≤ d i := fun i ↦ by fin_cases i <;> dsimp [d] <;> positivity
    have hd_anti : Antitone d := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [d]
    simpa [d] using singularValue_diagonal_of_antitone hd_nn hd_anti 1
  refine ⟨hsig1, exists_pcaB1Trace (le_refl 2) S 1 (by decide), fun st hst ↦ ?_⟩
  let s := st (Fin.last (2 - 1)); have hQR := pcaB1Trace_invariant hst (Fin.last (2 - 1))
  rcases isPivotedQR_iff.mp hQR with ⟨hQ_orth, hR_tri, hS_eq⟩
  let P := Matrix.permMatrixHom (R := ℝ) s.perm
  have hRtR : s.Rᵀ * s.R = (S * P)ᵀ * (S * P) := by
    rw [← show s.Q * s.R = S * P from hS_eq.symm, Matrix.transpose_mul, Matrix.mul_assoc s.Rᵀ,
      ← Matrix.mul_assoc s.Qᵀ s.Q s.R, Matrix.isOrthonormalCols_iff.mp hQ_orth, Matrix.one_mul]
  have hR00_sq : s.R 0 0 ^ 2 = 5 := by
    have h00 := congrFun (congrFun hRtR 0) 0
    have h10 : s.R 1 0 = 0 := hR_tri (by decide : (0 : Fin 2) < 1)
    have hL : (s.Rᵀ * s.R) 0 0 = s.R 0 0 ^ 2 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10, sq]
    have hR_val : ((S * P)ᵀ * (S * P)) 0 0 = 5 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, P, mul_permMatrixHom,
        Matrix.submatrix_apply, id_eq, Fin.sum_univ_two]
      rcases (by omega : (s.perm 0).1 = 0 ∨ (s.perm 0).1 = 1) with hp | hp <;>
        [have hp' : s.perm 0 = 0 := Fin.ext hp; have hp' : s.perm 0 = 1 := Fin.ext hp] <;>
        (rw [hp']; simp [S]; norm_num)
    linarith
  have hR_det_sq : s.R.det ^ 2 = 16 := by
    have hdP := congrArg Matrix.det
      ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp
        (permMatrixHom_mem_orthogonalGroup s.perm))
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdP
    have hd := congrArg Matrix.det hRtR
    have hS_det : S.det = -4 := by rw [Matrix.det_fin_two]; simp [S]; norm_num
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_mul, Matrix.det_transpose,
      ← sq, Matrix.det_mul, mul_pow, hS_det, hdP] at hd; linarith
  have hR11_sq : s.R 1 1 ^ 2 = 16 / 5 := by
    have hR_det : s.R.det = s.R 0 0 * s.R 1 1 := by
      rw [Matrix.det_of_isUpperTriangular hR_tri, Fin.prod_univ_two]
    nlinarith [hR00_sq, hR_det_sq,
      show s.R 0 0 ^ 2 * s.R 1 1 ^ 2 = s.R.det ^ 2 by rw [hR_det]; ring]
  have hnorm_R₂₂ : Matrix.spectralNorm (block22 1 (by decide) s.R) = 4 / Real.sqrt 5 := by
    have hR11_abs : |s.R 1 1| = 4 / Real.sqrt 5 :=
      (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp <| by
        rw [sq_abs, hR11_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simpa only [show (⟨2 - 1, by decide⟩ : Fin 2) = 1 from rfl, hR11_abs] using
      spectralNorm_block22_last_eq (by decide : 1 ≤ 2) s.R
  have h11_unit : IsUnit (block11 1 (by decide) s.R) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one, block11_apply]
    intro h0; have := hR00_sq
    rw [show (0 : Fin 1).castLE (by decide : 1 ≤ 2) = (0 : Fin 2) from rfl] at h0
    rw [h0] at this; norm_num at this
  have hstrict : (2 : ℝ) ^ (2 - 1 - 1) * S.singularValue 1 <
      Matrix.spectralNorm (block22 1 (by decide) s.R) := by
    rw [hnorm_R₂₂, hsig1]; norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_mul (by norm_num)]
    have hlt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2 * 5) (by norm_num : (2 * 5 : ℝ) < 16)
    linarith [show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact ⟨h11_unit, hnorm_R₂₂,
    by rw [cssResidual_spectralNorm_eq_block22 (by decide) hQR h11_unit, hnorm_R₂₂], hstrict⟩

end Papers.arxiv_2205_04203
