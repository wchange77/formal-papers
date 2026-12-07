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

/-!
# PCA Method B4 (`alg_PCAB4`): Existence, Invariants, Repaired Bounds, and Errata Witnesses

Formalization of Section 4.2 (`s_PCAB4`, `alg_PCAB4`, `t_PCAB4`) and Appendix A.2 (`s_PCAB4p`,
`l_PCAB4`, `l_PCAB4b`, `l_PCAB4tp`) of Pearce, Ipsen, Haider, Saibaba, and Smith
(`arXiv:2205.04203`), inside `namespace Papers.«arxiv-2205.04203»`:

1. `revealing_largest_singularValue` (Lemma `l_PCAB4`): largest-singular-value revelation by
   the leading diagonal entry of the pivoted QR factor.
2. `pcaB4Step_preserves_isPivotedQR`, `pcaB4Step_exists`, `exists_pcaB4Trace`, and
   `pcaB4Trace_invariant`: existence and QR invariance for corrected Algorithm 2 (`alg_PCAB4`).
3. `pcaB4Trace_diag_bounds` (Lemma `l_PCAB4b`): diagonal lower bounds along a PCA B4 trace.
4. Repaired `l_PCAB4tp` and repaired `t_PCAB4` (together with `t_PCAB4_exists` and
   `t_PCAB4_of_isRelNumericalRank`): lower and upper bounds on
   `σ_{k-1}(R₁₁) = σ_{k-1}(S₁)` incorporating the missing `1 / √(kp)` (and `1 / p`) factor.
5. Explicit counterexample witnesses for the printed `R₁₂` update erratum
   (`erratum_sec4_algPCAB4_R12_witness`), the unscaled `2^(-k+1)` bound erratum
   (`erratum_sec4_tPCAB4_witness`), and the Appendix A.2 `1 / √(p - k + 1)` diagonal bound typo
   (`erratum_appA2_d_min_witness`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04203

private theorem norm_toLp_e0 {m : ℕ} (hm : 0 < m) :
    ‖WithLp.toLp 2 (fun i : Fin m ↦ if i.1 = 0 then (1 : ℝ) else 0)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hi; have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem abs_le_norm_toLp {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    |x i| ≤ ‖WithLp.toLp 2 x‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq'
    (by simp [Real.norm_eq_abs])

private theorem abs_entry_col0_le_singularValue_zero {n m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    |A i ⟨0, hm⟩| ≤ A.singularValue 0 := by
  let e : Fin m → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
  have hmul : (A *ᵥ e) i = A i ⟨0, hm⟩ := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [e]
    · intro j _ hj; have : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [e, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc
    |A i ⟨0, hm⟩| = |(A *ᵥ e) i| := by rw [hmul]
    _ ≤ ‖A.toEuclideanLin (WithLp.toLp 2 e)‖ := abs_le_norm_toLp (A *ᵥ e) i
    _ ≤ Matrix.spectralNorm A * ‖WithLp.toLp 2 e‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm A _
    _ = A.singularValue 0 := by
      rw [norm_toLp_e0 hm, mul_one, Matrix.singularValue_zero_eq_spectralNorm]

/-! ### 1. Revealing a Largest Singular Value (Lemma `l_PCAB4`) -/

section LemmaL_PCAB4

/-- **Lemma `l_PCAB4`** (`sec_appendix2.tex`): if `(u, v)` is a unit singular pair for the
largest singular value `σ₀(B)` of `B : Matrix (Fin m) (Fin m) ℝ` (`1 ≤ m`), `π` moves a
largest-magnitude entry of `v` to index `0`, and `B * P = Q * R` is a thin QR factorization,
then `σ₀(B) / √m ≤ |R 0 0| ≤ σ₀(B)`. -/
theorem revealing_largest_singularValue {m : ℕ} (hm : 1 ≤ m)
    {B Q R : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ} {π : Equiv.Perm (Fin m)}
    (huv : IsSingPair B 0 u v) (hmax : ∀ j : Fin m, |v j| ≤ |v (π ⟨0, hm⟩)|)
    (hqr : IsThinQR (B * Matrix.permMatrixHom (R := ℝ) π) Q R) :
    B.singularValue 0 / Real.sqrt m ≤ |R ⟨0, hm⟩ ⟨0, hm⟩| ∧
      |R ⟨0, hm⟩ ⟨0, hm⟩| ≤ B.singularValue 0 := by
  let z : Fin m := ⟨0, hm⟩
  obtain ⟨hQ_orth, hR_tri, hfac⟩ := (isThinQR_iff).mp hqr
  have hR_eq : R.singularValue 0 = B.singularValue 0 := by
    rw [← hQ_orth.singularValue_mul_left R 0, ← hfac, singularValue_mul_permMatrixHom]
  have hupper : |R z z| ≤ B.singularValue 0 :=
    (abs_entry_col0_le_singularValue_zero hm R z).trans_eq hR_eq
  obtain ⟨hu_norm, hv_norm, _, hBt_u⟩ := (isSingPair_iff).mp huv
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.permMatrixHom (R := ℝ) π
  have hfac_t : Pᵀ * Bᵀ = Rᵀ * Qᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hfac
  have hrel : B.singularValue 0 • (Pᵀ *ᵥ v) = Rᵀ *ᵥ (Qᵀ *ᵥ u) := by
    calc
      B.singularValue 0 • (Pᵀ *ᵥ v)
          = Pᵀ *ᵥ (B.singularValue 0 • v) := (Matrix.mulVec_smul Pᵀ _ v).symm
      _ = Pᵀ *ᵥ (Bᵀ *ᵥ u) := by rw [hBt_u]
      _ = (Rᵀ * Qᵀ) *ᵥ u := by rw [Matrix.mulVec_mulVec, hfac_t]
      _ = Rᵀ *ᵥ (Qᵀ *ᵥ u) := (Matrix.mulVec_mulVec u Rᵀ Qᵀ).symm
  have hz_eq : B.singularValue 0 * v (π z) = R z z * (Qᵀ *ᵥ u) z := by
    have hcoord := congrFun hrel z
    rw [Pi.smul_apply, smul_eq_mul, permMatrixHom_transpose_mulVec, Function.comp_apply] at hcoord
    have hrhs : (Rᵀ *ᵥ (Qᵀ *ᵥ u)) z = R z z * (Qᵀ *ᵥ u) z := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
      · rw [Matrix.transpose_apply]
      · intro t _ htz
        rw [Matrix.transpose_apply,
          hR_tri (lt_of_le_of_ne (show z ≤ t from Nat.zero_le t.1) htz.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ z) h
    rwa [hrhs] at hcoord
  have hQt_u : |(Qᵀ *ᵥ u) z| ≤ 1 := by
    calc
      |(Qᵀ *ᵥ u) z| ≤ ‖Qᵀ.toEuclideanLin (WithLp.toLp 2 u)‖ := abs_le_norm_toLp (Qᵀ *ᵥ u) z
      _ ≤ Matrix.spectralNorm Qᵀ * ‖WithLp.toLp 2 u‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm Qᵀ _
      _ ≤ 1 * 1 := by
        rw [Matrix.spectralNorm_transpose, hu_norm]
        exact mul_le_mul_of_nonneg_right hQ_orth.spectralNorm_le_one zero_le_one
      _ = 1 := one_mul 1
  have hsig_nn : 0 ≤ B.singularValue 0 := Matrix.singularValue_nonneg B 0
  have habs : B.singularValue 0 * |v (π z)| = |R z z| * |(Qᵀ *ᵥ u) z| := by
    have h := congrArg abs hz_eq
    rwa [abs_mul, abs_mul, abs_of_nonneg hsig_nn] at h
  have hlower : B.singularValue 0 / Real.sqrt m ≤ |R z z| := by
    calc
      B.singularValue 0 / Real.sqrt m = B.singularValue 0 * (Real.sqrt m)⁻¹ := div_eq_mul_inv _ _
      _ ≤ B.singularValue 0 * |v (π z)| :=
        mul_le_mul_of_nonneg_left (inv_sqrt_le_max_abs_of_unit hm hv_norm hmax) hsig_nn
      _ = |R z z| * |(Qᵀ *ᵥ u) z| := habs
      _ ≤ |R z z| * 1 := mul_le_mul_of_nonneg_left hQt_u (abs_nonneg _)
      _ = |R z z| := mul_one _
  exact ⟨hlower, hupper⟩

end LemmaL_PCAB4

/-! ### 2. Corrected Algorithm 2 (`alg_PCAB4`) Existence and Invariants -/

section AlgPCAB4Invariants

private theorem pcaB4Step_R_eq {n p t : ℕ} (ht : t < p) {s s' : QRFactors n p}
    (hR : s.R.IsUpperTriangular) (hstep : PcaB4StepRel t ht s s') :
    ∃ (π' : Equiv.Perm (Fin (p - t))) (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
      Q'.IsOrthonormalCols ∧ R'₂₂.IsUpperTriangular ∧
      s.R * blockDiagJoin t ht.le 1 (Matrix.permMatrixHom (R := ℝ) π') =
        blockDiagJoin t ht.le 1 Q' * s'.R ∧
      s'.perm = s.perm * embedPermRight t ht.le π' ∧
      s'.Q = s.Q * blockDiagJoin t ht.le 1 Q' ∧
      s'.R = fromFinBlocks t ht.le (block11 t ht.le s.R)
        (block12 t ht.le s.R * Matrix.permMatrixHom (R := ℝ) π') 0 R'₂₂ := by
  obtain ⟨u, v, π', Q', R'₂₂, _, _, hqr, hperm, hQ, hR'⟩ :=
    (pcaB4StepRel_def t ht s s').mp hstep
  obtain ⟨hQ'_orth, hR'₂₂_tri, hfac⟩ := (isThinQR_iff).mp hqr
  refine ⟨π', Q', R'₂₂, hQ'_orth, hR'₂₂_tri, ?_, hperm, hQ, hR'⟩
  have hsR : s.R = fromFinBlocks t ht.le (block11 t ht.le s.R)
      (block12 t ht.le s.R) 0 (block22 t ht.le s.R) := by
    conv_lhs => rw [← fromFinBlocks_eq_self t ht.le s.R,
      block21_eq_zero_of_isUpperTriangular t ht.le hR]
  rw [blockDiagJoin_def, blockDiagJoin_def, hR']
  conv_lhs => rw [hsR]
  rw [fromFinBlocks_mul, fromFinBlocks_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, hfac]

/-- Each corrected Algorithm 2 step `PcaB4StepRel t ht s s'` preserves `IsPivotedQR`. -/
theorem pcaB4Step_preserves_isPivotedQR {n p t : ℕ} (ht : t < p)
    {S : Matrix (Fin n) (Fin p) ℝ} {s s' : QRFactors n p}
    (hs : IsPivotedQR S s.Q s.R s.perm) (hstep : PcaB4StepRel t ht s s') :
    IsPivotedQR S s'.Q s'.R s'.perm := by
  obtain ⟨hQ, hR, hfac⟩ := (isPivotedQR_iff).mp hs
  obtain ⟨π', Q', _, hQ'_orth, hR'₂₂_tri, hcomm, hperm, hQ', hR'⟩ :=
    pcaB4Step_R_eq ht hR hstep
  refine (isPivotedQR_iff).mpr ⟨?_, ?_, ?_⟩
  · rw [hQ']
    exact hQ.mul (blockDiagJoin_isOrthonormalCols t ht.le Matrix.isOrthonormalCols_one hQ'_orth)
  · rw [hR']
    exact isUpperTriangular_fromFinBlocks_zero21 t ht.le
      (block11_isUpperTriangular t ht.le hR) hR'₂₂_tri
  · rw [hperm, map_mul, ← Matrix.mul_assoc, hfac, permMatrixHom_embedPermRight,
      Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ← hQ']

/-- Existence of a valid Algorithm 2 step `PcaB4StepRel t ht s s'` preserving `IsPivotedQR`. -/
theorem pcaB4Step_exists {n p t : ℕ} (ht : t < p) {S : Matrix (Fin n) (Fin p) ℝ}
    {s : QRFactors n p} (hs : IsPivotedQR S s.Q s.R s.perm) :
    ∃ s' : QRFactors n p, PcaB4StepRel t ht s s' ∧ IsPivotedQR S s'.Q s'.R s'.perm := by
  have hm : 1 ≤ p - t := by omega
  let B := block22 t ht.le s.R
  obtain ⟨u, v, huv⟩ := exists_singPair B 0 (by simp; omega)
  obtain ⟨π', hmax⟩ := exists_perm_max_at hm v ⟨0, hm⟩
  obtain ⟨Q', R'₂₂, hqr, _, _⟩ :=
    exists_thin_qr_real (le_refl (p - t)) (B * Matrix.permMatrixHom (R := ℝ) π')
  let s' : QRFactors n p :=
    { perm := s.perm * embedPermRight t ht.le π'
      Q := s.Q * blockDiagJoin t ht.le 1 Q'
      R := fromFinBlocks t ht.le (block11 t ht.le s.R)
        (block12 t ht.le s.R * Matrix.permMatrixHom (R := ℝ) π') 0 R'₂₂ }
  have hstep : PcaB4StepRel t ht s s' :=
    (pcaB4StepRel_def t ht s s').mpr ⟨u, v, π', Q', R'₂₂, huv, hmax, hqr, rfl, rfl, rfl⟩
  exact ⟨s', hstep, pcaB4Step_preserves_isPivotedQR ht hs hstep⟩

/-- Every matrix `S : Matrix (Fin n) (Fin p) ℝ` with `k ≤ p ≤ n` admits a complete
corrected Algorithm 2 execution trace `IsPcaB4Trace S k hk st`. -/
theorem exists_pcaB4Trace {n p k : ℕ} (hk : k ≤ p) (hp : p ≤ n)
    (S : Matrix (Fin n) (Fin p) ℝ) :
    ∃ st : Fin (k + 1) → QRFactors n p, IsPcaB4Trace S k hk st := by
  obtain ⟨Q₀, R₀, hqr₀, _, _⟩ := exists_thin_qr_real hp S
  have hinv₀ : IsPivotedQR S Q₀ R₀ 1 := by
    obtain ⟨hQ, hR, hS⟩ := (isThinQR_iff).mp hqr₀
    exact (isPivotedQR_iff).mpr ⟨hQ, hR, by simpa only [map_one, Matrix.mul_one] using hS⟩
  let step (t : ℕ) (s : { s : QRFactors n p // IsPivotedQR S s.Q s.R s.perm }) :
      { s : QRFactors n p // IsPivotedQR S s.Q s.R s.perm } :=
    if ht : t < p then
      let ex := pcaB4Step_exists ht s.2
      ⟨ex.choose, ex.choose_spec.2⟩
    else s
  let seq : ℕ → { s : QRFactors n p // IsPivotedQR S s.Q s.R s.perm } :=
    Nat.rec ⟨⟨1, Q₀, R₀⟩, hinv₀⟩ step
  refine ⟨fun t ↦ (seq t.1).1, (isPcaB4Trace_def S k hk _).mpr ⟨rfl, hqr₀, fun t ↦ ?_⟩⟩
  change PcaB4StepRel t.1 (by omega) (seq t.1).1 (step t.1 (seq t.1)).1
  dsimp only [step]
  split_ifs with ht
  · exact (pcaB4Step_exists ht (seq t.1).2).choose_spec.1
  · omega

/-- Every state `(st t)` along a valid Algorithm 2 trace satisfies `IsPivotedQR`. -/
theorem pcaB4Trace_invariant {n p k : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {hk : k ≤ p}
    {st : Fin (k + 1) → QRFactors n p} (hst : IsPcaB4Trace S k hk st) (t : Fin (k + 1)) :
    IsPivotedQR S (st t).Q (st t).R (st t).perm := by
  obtain ⟨hperm0, hqr0, hsteps⟩ := (isPcaB4Trace_def S k hk st).mp hst
  obtain ⟨hQ0, hR0, hfac0⟩ := (isThinQR_iff).mp hqr0
  have h0 : IsPivotedQR S (st 0).Q (st 0).R (st 0).perm :=
    (isPivotedQR_iff).mpr ⟨hQ0, hR0, by rw [hperm0, map_one, Matrix.mul_one, hfac0]⟩
  suffices hnat : ∀ m : ℕ, ∀ hm : m ≤ k,
      IsPivotedQR S (st ⟨m, by omega⟩).Q (st ⟨m, by omega⟩).R (st ⟨m, by omega⟩).perm from
    hnat t.1 (by omega)
  intro m
  induction m with
  | zero => intro _; exact h0
  | succ m ih =>
    intro hm
    exact pcaB4Step_preserves_isPivotedQR (by omega) (ih (by omega)) (hsteps ⟨m, by omega⟩)

end AlgPCAB4Invariants

/-! ### 3. Diagonal Lower Bounds Along a PCA B4 Trace (Lemma `l_PCAB4b`) -/

section LemmaL_PCAB4b

private theorem pcaB4Step_R_diag_lt {n p t : ℕ} (ht : t < p) {s s' : QRFactors n p}
    (hstep : PcaB4StepRel t ht s s') {j : Fin p} (hj : j.1 < t) :
    s'.R j j = s.R j j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hR'⟩ := (pcaB4StepRel_def t ht s s').mp hstep
  rw [hR', fromFinBlocks_apply]; simp [hj]

private theorem pcaB4Step_R_diag_eq {n p t : ℕ} (ht : t < p) {s s' : QRFactors n p}
    (hstep : PcaB4StepRel t ht s s') :
    (block22 t ht.le s.R).singularValue 0 / Real.sqrt (p - t) ≤ |s'.R ⟨t, ht⟩ ⟨t, ht⟩| := by
  obtain ⟨u, v, π', Q', R'₂₂, huv, hmax, hqr, _, _, hR'⟩ := (pcaB4StepRel_def t ht s s').mp hstep
  have hle := revealing_largest_singularValue (by omega : 1 ≤ p - t) huv hmax hqr
  have hdiag : s'.R ⟨t, ht⟩ ⟨t, ht⟩ = R'₂₂ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    rw [hR', fromFinBlocks_apply]; simp
  rw [hdiag, ← Nat.cast_sub ht.le]
  exact hle.1

/-- **Lemma `l_PCAB4b`** (`sec_appendix2.tex`): along any valid Algorithm 2 trace `st`, every
already-processed leading diagonal entry `j < t` satisfies
`σ_j(S) / √(p - j) ≤ |(st t).R j j|`. -/
theorem pcaB4Trace_diag_bounds {n p k : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {hk : k ≤ p}
    {st : Fin (k + 1) → QRFactors n p} (hst : IsPcaB4Trace S k hk st)
    (t : Fin (k + 1)) (j : Fin p) (hj : j.1 < t.1) :
    S.singularValue j.1 / Real.sqrt (p - j.1) ≤ |(st t).R j j| := by
  have hsteps := ((isPcaB4Trace_def S k hk st).mp hst).2.2
  have hstep_j := pcaB4Step_R_diag_eq (by omega : j.1 < p) (hsteps ⟨j.1, by omega⟩)
  have hinv_j := (isPivotedQR_iff).mp (pcaB4Trace_invariant hst ⟨j.1, by omega⟩)
  have hsig_le : S.singularValue j.1 ≤
      (block22 j.1 (by omega) (st ⟨j.1, by omega⟩).R).singularValue 0 := by
    have hS_eq : S.singularValue j.1 = (st ⟨j.1, by omega⟩).R.singularValue j.1 := by
      rw [← singularValue_mul_permMatrixHom S (st ⟨j.1, by omega⟩).perm j.1, hinv_j.2.2,
        hinv_j.1.singularValue_mul_left]
    rw [hS_eq]
    simpa only [add_zero] using singularValue_add_le_block22 j.1 (by omega)
      (block21_eq_zero_of_isUpperTriangular j.1 (by omega) hinv_j.2.1) 0
  have hbase : S.singularValue j.1 / Real.sqrt (p - j.1) ≤ |(st ⟨j.1 + 1, by omega⟩).R j j| :=
    (div_le_div_of_nonneg_right hsig_le (Real.sqrt_nonneg _)).trans
      (by simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.eta] using hstep_j)
  suffices hconst : ∀ m : ℕ, j.1 + 1 ≤ m → ∀ hm : m ≤ k,
      (st ⟨m, by omega⟩).R j j = (st ⟨j.1 + 1, by omega⟩).R j j by
    rw [hconst t.1 (by omega) (by omega)]; exact hbase
  intro m hjm hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjm with heq | hlt
    · have hm_eq : m = j.1 := by omega
      subst hm_eq; rfl
    · exact (pcaB4Step_R_diag_lt (by omega : m < p) (hsteps ⟨m, by omega⟩) (by omega)).trans
        (ih (by omega) (by omega))

end LemmaL_PCAB4b

/-! ### 4. Repaired Lemma `l_PCAB4tp` and Repaired Theorem `t_PCAB4` -/

section TheoremT_PCAB4

private theorem orthogonalGroup_transpose_isOrthonormalCols {p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsOrthonormalCols) :
    Qᵀ.IsOrthonormalCols := by
  have hmem := (isOrthonormalCols_iff_mem_orthogonalGroup Q).mp hQ
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hmem

private theorem pcaB4_step_yz_propagate {n p k : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {hk : k ≤ p}
    {st : Fin (k + 1) → QRFactors n p} (hst : IsPcaB4Trace S k hk st) (t : Fin k) :
    ∃ y z : Fin p → ℝ,
      ‖WithLp.toLp 2 y‖ = 1 ∧
      (st (Fin.last k)).Rᵀ *ᵥ y =
        (block22 t.1 (by omega) (st t.castSucc).R).singularValue 0 • z ∧
      (∀ i : Fin p, i.1 < t.1 → z i = 0) ∧
      (∀ i : Fin p, |z i| ≤ |z ⟨t.1, by omega⟩|) ∧
      (Real.sqrt ((p - t.1 : ℕ) : ℝ))⁻¹ ≤ |z ⟨t.1, by omega⟩| := by
  have hsteps := ((isPcaB4Trace_def S k hk st).mp hst).2.2
  have hstep_t := (pcaB4StepRel_def t.1 (by omega) (st t.castSucc) (st t.succ)).mp (hsteps t)
  obtain ⟨u, v, π', Q', R'₂₂, huv, hmax, hqr, _, _, hR'⟩ := hstep_t
  obtain ⟨hu_norm, hv_norm, _, hBt_u⟩ := (isSingPair_iff).mp huv
  obtain ⟨hQ'_orth, _, hfac'⟩ := (isThinQR_iff).mp hqr
  let B_t := block22 t.1 (by omega) (st t.castSucc).R
  let u_tilde : Fin (p - t.1) → ℝ := Q'ᵀ *ᵥ u
  let v_tilde : Fin (p - t.1) → ℝ := (Matrix.permMatrixHom (R := ℝ) π')ᵀ *ᵥ v
  have hu_tilde_norm : ‖WithLp.toLp 2 u_tilde‖ = 1 := by
    change ‖Q'ᵀ.toEuclideanLin (WithLp.toLp 2 u)‖ = 1
    rw [(orthogonalGroup_transpose_isOrthonormalCols hQ'_orth).norm_toEuclideanLin, hu_norm]
  have hR22_eq : R'₂₂ᵀ *ᵥ u_tilde = B_t.singularValue 0 • v_tilde := by
    have hfac_t : (Matrix.permMatrixHom (R := ℝ) π')ᵀ * B_tᵀ = R'₂₂ᵀ * Q'ᵀ := by
      simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hfac'
    calc
      R'₂₂ᵀ *ᵥ (Q'ᵀ *ᵥ u) = ((Matrix.permMatrixHom (R := ℝ) π')ᵀ * B_tᵀ) *ᵥ u := by
        rw [Matrix.mulVec_mulVec, hfac_t]
      _ = B_t.singularValue 0 • v_tilde := by
        rw [← Matrix.mulVec_mulVec, hBt_u, Matrix.mulVec_smul]
  have hv_tilde_max : ∀ j : Fin (p - t.1), |v_tilde j| ≤ |v_tilde ⟨0, by omega⟩| := fun j ↦ by
    simpa only [v_tilde, permMatrixHom_transpose_mulVec, Function.comp_apply] using hmax (π' j)
  have hv_tilde_piv : (Real.sqrt ((p - t.1 : ℕ) : ℝ))⁻¹ ≤ |v_tilde ⟨0, by omega⟩| := by
    simpa only [v_tilde, permMatrixHom_transpose_mulVec, Function.comp_apply] using
      inv_sqrt_le_max_abs_of_unit (by omega : 1 ≤ p - t.1) hv_norm hmax
  let y₀ : Fin p → ℝ := fun i ↦ if hi : i.1 < t.1 then 0 else u_tilde ⟨i.1 - t.1, by omega⟩
  let z₀ : Fin p → ℝ := fun i ↦ if hi : i.1 < t.1 then 0 else v_tilde ⟨i.1 - t.1, by omega⟩
  have hy₀_norm : ‖WithLp.toLp 2 y₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, sum_fin_split t.1 (by omega : t.1 ≤ p)]
    simp only [Real.norm_eq_abs, sq_abs]
    have hleft : ∑ i : Fin t.1, y₀ (Fin.castLE (by omega) i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [y₀, i.2]
    have hright : ∑ j : Fin (p - t.1), y₀ ⟨t.1 + j.1, by omega⟩ ^ 2 =
        ‖WithLp.toLp 2 u_tilde‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnot : ¬ (t.1 + j.1 < t.1) := by omega
      simp [y₀, hnot, Real.norm_eq_abs, sq_abs]
    rw [hleft, zero_add, hright, hu_tilde_norm, one_pow]
  have hmul₀ : (st t.succ).Rᵀ *ᵥ y₀ = B_t.singularValue 0 • z₀ := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      sum_fin_split t.1 (by omega : t.1 ≤ p)]
    have hleft : ∑ s : Fin t.1,
        (st t.succ).Rᵀ i (Fin.castLE (by omega) s) * y₀ (Fin.castLE (by omega) s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [y₀, s.2]
    rw [hleft, zero_add]
    by_cases hi : i.1 < t.1
    · have hzero : ∑ s : Fin (p - t.1),
          (st t.succ).Rᵀ i ⟨t.1 + s.1, by omega⟩ * y₀ ⟨t.1 + s.1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          have hentry : (st t.succ).R ⟨t.1 + s.1, by omega⟩ i = 0 := by
            rw [hR', fromFinBlocks_apply]; simp [hi]
          rw [Matrix.transpose_apply, hentry, zero_mul]
      rw [hzero]; simp [z₀, hi]
    · have hsum : ∑ s : Fin (p - t.1),
          (st t.succ).Rᵀ i ⟨t.1 + s.1, by omega⟩ * y₀ ⟨t.1 + s.1, by omega⟩ =
          (R'₂₂ᵀ *ᵥ u_tilde) ⟨i.1 - t.1, by omega⟩ := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hnot_s : ¬ (t.1 + s.1 < t.1) := by omega
        have heq_s : (⟨t.1 + s.1 - t.1, by omega⟩ : Fin (p - t.1)) = s := Fin.ext (by simp)
        have hentry : (st t.succ).R ⟨t.1 + s.1, by omega⟩ i = R'₂₂ s ⟨i.1 - t.1, by omega⟩ := by
          rw [hR', fromFinBlocks_apply]; simp [hnot_s, hi]
        rw [Matrix.transpose_apply, hentry, ← Matrix.transpose_apply R'₂₂ ⟨i.1 - t.1, by omega⟩ s]
        dsimp only [y₀]; split_ifs; rw [heq_s]
      rw [hsum, hR22_eq, Pi.smul_apply, smul_eq_mul]; simp [z₀, hi]
  have hz₀_t : z₀ ⟨t.1, by omega⟩ = v_tilde ⟨0, by omega⟩ := by simp [z₀]
  have hz₀_lt : ∀ i : Fin p, i.1 < t.1 → z₀ i = 0 := fun i hi ↦ by simp [z₀, hi]
  have hz₀_max : ∀ i : Fin p, |z₀ i| ≤ |z₀ ⟨t.1, by omega⟩| := fun i ↦ by
    rw [hz₀_t]
    by_cases hi : i.1 < t.1
    · simp [z₀, hi, abs_nonneg]
    · simp only [z₀, hi, ↓reduceDIte]; exact hv_tilde_max _
  have hz₀_piv : (Real.sqrt ((p - t.1 : ℕ) : ℝ))⁻¹ ≤ |z₀ ⟨t.1, by omega⟩| := by
    rw [hz₀_t]; exact hv_tilde_piv
  suffices hprop : ∀ m : ℕ, t.1 + 1 ≤ m → ∀ hm : m ≤ k,
      ∃ y z : Fin p → ℝ,
        ‖WithLp.toLp 2 y‖ = 1 ∧
        (st ⟨m, by omega⟩).Rᵀ *ᵥ y = B_t.singularValue 0 • z ∧
        (∀ i : Fin p, i.1 < t.1 → z i = 0) ∧
        (∀ i : Fin p, |z i| ≤ |z ⟨t.1, by omega⟩|) ∧
        (Real.sqrt ((p - t.1 : ℕ) : ℝ))⁻¹ ≤ |z ⟨t.1, by omega⟩| from
    by simpa only [Fin.last] using hprop k (by omega) (le_refl k)
  intro m hm_ge hm_le
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hm_ge with heq | hlt
    · have hm_t : m = t.1 := by omega
      subst hm_t
      exact ⟨y₀, z₀, hy₀_norm, by simpa only [Fin.succ] using hmul₀, hz₀_lt, hz₀_max, hz₀_piv⟩
    · have hm_lt : m < k := by omega
      obtain ⟨y_m, z_m, hy_norm, hmul_m, hz_lt, hz_max, hz_piv⟩ := ih (by omega) (by omega)
      have hinv_m := (isPivotedQR_iff).mp (pcaB4Trace_invariant hst ⟨m, by omega⟩)
      obtain ⟨π_m, Q_m, _, hQm_orth, _, hcomm, _, _, _⟩ :=
        pcaB4Step_R_eq (by omega : m < p) hinv_m.2.1 (hsteps ⟨m, hm_lt⟩)
      let Qtilde := blockDiagJoin m (by omega : m ≤ p) 1 Q_m
      let Ptilde := blockDiagJoin m (by omega : m ≤ p) 1 (Matrix.permMatrixHom (R := ℝ) π_m)
      have hQtilde_orth : Qtilde.IsOrthonormalCols :=
        blockDiagJoin_isOrthonormalCols m (by omega) Matrix.isOrthonormalCols_one hQm_orth
      have hQtilde_mem := (isOrthonormalCols_iff_mem_orthogonalGroup Qtilde).mp hQtilde_orth
      have hQtilde_mul : Qtilde * Qtildeᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hQtilde_mem
      have hR_next : (st ⟨m + 1, by omega⟩).Rᵀ =
          Ptildeᵀ * (st ⟨m, by omega⟩).Rᵀ * Qtilde := by
        have hcomm_t : Ptildeᵀ * (st ⟨m, by omega⟩).Rᵀ =
            (st (⟨m, hm_lt⟩ : Fin k).succ).Rᵀ * Qtildeᵀ := by
          simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hcomm
        change (st (⟨m, hm_lt⟩ : Fin k).succ).Rᵀ = _
        calc
          (st (⟨m, hm_lt⟩ : Fin k).succ).Rᵀ
              = (st (⟨m, hm_lt⟩ : Fin k).succ).Rᵀ * (Qtildeᵀ * Qtilde) := by
            rw [(Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQtilde_mem, Matrix.mul_one]
          _ = Ptildeᵀ * (st ⟨m, by omega⟩).Rᵀ * Qtilde := by rw [← Matrix.mul_assoc, hcomm_t]
      let y_next : Fin p → ℝ := Qtildeᵀ *ᵥ y_m
      let z_next : Fin p → ℝ := Ptildeᵀ *ᵥ z_m
      have hz_apply (a : Fin p) : z_next a = z_m (embedPermRight m (by omega) π_m a) := by
        simp only [z_next, Ptilde, ← permMatrixHom_embedPermRight,
          permMatrixHom_transpose_mulVec, Function.comp_apply]
      have ht_fix : z_next ⟨t.1, by omega⟩ = z_m ⟨t.1, by omega⟩ := by
        rw [hz_apply, embedPermRight_apply]; simp only [(by omega : t.1 < m), ↓reduceDIte]
      refine ⟨y_next, z_next, ?_, ?_, ?_, ?_, ?_⟩
      · change ‖Qtildeᵀ.toEuclideanLin (WithLp.toLp 2 y_m)‖ = 1
        have hQt_orth := orthogonalGroup_transpose_isOrthonormalCols hQtilde_orth
        rw [hQt_orth.norm_toEuclideanLin, hy_norm]
      · calc
          (st ⟨m + 1, by omega⟩).Rᵀ *ᵥ y_next
              = (Ptildeᵀ * (st ⟨m, by omega⟩).Rᵀ * Qtilde) *ᵥ (Qtildeᵀ *ᵥ y_m) := by rw [hR_next]
          _ = (Ptildeᵀ * (st ⟨m, by omega⟩).Rᵀ * (Qtilde * Qtildeᵀ)) *ᵥ y_m := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ Qtilde Qtildeᵀ]
          _ = Ptildeᵀ *ᵥ ((st ⟨m, by omega⟩).Rᵀ *ᵥ y_m) := by
            rw [hQtilde_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
          _ = B_t.singularValue 0 • z_next := by rw [hmul_m, Matrix.mulVec_smul]
      · intro i hi; rw [hz_apply, embedPermRight_apply]
        simp only [(by omega : i.1 < m), ↓reduceDIte]; exact hz_lt i hi
      · intro i; rw [ht_fix, hz_apply]; exact hz_max _
      · rw [ht_fix]; exact hz_piv

private theorem spectralNorm_diagonal_le {k : ℕ} {d : Fin k → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t : Fin k, |d t| ≤ C) : Matrix.spectralNorm (Matrix.diagonal d) ≤ C := by
  rw [Matrix.spectralNorm_le_iff hC]
  intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hcoord : ((Matrix.diagonal d).toEuclideanLin x).ofLp t = d t * x.ofLp t := by
    change (Matrix.diagonal d *ᵥ x.ofLp) t = d t * x.ofLp t
    simp [Matrix.mulVec_diagonal]
  rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd t) 2) (sq_nonneg _)

/-- **Repaired Lemma `l_PCAB4tp`** (`sec_appendix2.tex`): for `1 ≤ k ≤ p` and any valid
Algorithm 2 trace `IsPcaB4Trace S k hk st`, the smallest singular value of `R₁₁` satisfies
`σ_{k-1}(S) / (√(kp) * 2^(k-1)) ≤ σ_{k-1}(R₁₁)` and
`σ_{k-1}(S) / (p * 2^(k-1)) ≤ σ_{k-1}(R₁₁)`. -/
theorem l_PCAB4tp {n p k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ p) {S : Matrix (Fin n) (Fin p) ℝ}
    {st : Fin (k + 1) → QRFactors n p} (hst : IsPcaB4Trace S k hk st) :
    S.singularValue (k - 1) / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) ≤
        (block11 k hk (st (Fin.last k)).R).singularValue (k - 1) ∧
      S.singularValue (k - 1) / ((p : ℝ) * (2 : ℝ) ^ (k - 1)) ≤
        (block11 k hk (st (Fin.last k)).R).singularValue (k - 1) := by
  let R := (st (Fin.last k)).R
  let R₁₁ := block11 k hk R
  have hmain : S.singularValue (k - 1) / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) ≤
      R₁₁.singularValue (k - 1) := by
    rcases eq_or_lt_of_le (Matrix.singularValue_nonneg S (k - 1)) with hzero | hpos
    · rw [← hzero, zero_div]; exact Matrix.singularValue_nonneg R₁₁ (k - 1)
    choose y z hy_norm hmul_yz hz_lt hz_max hz_piv using
      fun t : Fin k ↦ pcaB4_step_yz_propagate hst t
    let Δ_diag : Fin k → ℝ := fun t ↦
      (block22 t.1 (by omega) (st t.castSucc).R).singularValue 0
    let D_diag : Fin k → ℝ := fun t ↦ z t ⟨t.1, by omega⟩
    have hD_pos : ∀ t : Fin k, (Real.sqrt p)⁻¹ ≤ |D_diag t| := fun t ↦ by
      have hp_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hpt_pos : (0 : ℝ) < Real.sqrt ((p - t.1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      exact ((inv_le_inv₀ hp_pos hpt_pos).mpr
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le p t.1)))).trans (hz_piv t)
    have hD_ne : ∀ t : Fin k, D_diag t ≠ 0 := fun t h0 ↦ by
      have h := hD_pos t; rw [h0, abs_zero] at h
      have : (0 : ℝ) < (Real.sqrt p)⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      linarith
    have hΔ_ge : ∀ t : Fin k, S.singularValue (k - 1) ≤ Δ_diag t := fun t ↦ by
      have hanti := Matrix.singularValue_antitone S (by omega : t.1 ≤ k - 1)
      have hinv_t := (isPivotedQR_iff).mp (pcaB4Trace_invariant hst t.castSucc)
      have hS_eq : S.singularValue t.1 = (st t.castSucc).R.singularValue t.1 := by
        rw [← singularValue_mul_permMatrixHom S (st t.castSucc).perm t.1, hinv_t.2.2,
          hinv_t.1.singularValue_mul_left]
      have hbl := singularValue_add_le_block22 t.1 (by omega)
        (block21_eq_zero_of_isUpperTriangular t.1 (by omega) hinv_t.2.1) 0
      rw [add_zero] at hbl
      exact hanti.trans (hS_eq.trans_le hbl)
    let Y₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i t ↦ y t (Fin.castLE hk i)
    let W : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i t ↦ z t (Fin.castLE hk i) / D_diag t
    let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal D_diag
    let Δ : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal Δ_diag
    have hinv_last := (isPivotedQR_iff).mp (pcaB4Trace_invariant hst (Fin.last k))
    have h21_last := block21_eq_zero_of_isUpperTriangular k hk hinv_last.2.1
    have hfac : R₁₁ᵀ * Y₁ = W * (D * Δ) := by
      ext i t
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hleft_eq : (∑ s : Fin k, R₁₁ᵀ i s * Y₁ s t) = (Rᵀ *ᵥ y t) (Fin.castLE hk i) := by
        rw [Matrix.mulVec, dotProduct, sum_fin_split k hk]
        have htail : ∑ s : Fin (p - k), Rᵀ (Fin.castLE hk i) ⟨k + s.1, by omega⟩ *
            y t ⟨k + s.1, by omega⟩ = 0 := Finset.sum_eq_zero fun s _ ↦ by
          have hs0 : R ⟨k + s.1, by omega⟩ (Fin.castLE hk i) = 0 := by
            simpa only [block21_apply, Matrix.zero_apply] using congrFun (congrFun h21_last s) i
          rw [Matrix.transpose_apply, hs0, zero_mul]
        rw [htail, add_zero]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [R₁₁, Y₁, block11_apply]
      have hright_eq : (∑ s : Fin k, W i s * (D * Δ) s t) = Δ_diag t * z t (Fin.castLE hk i) := by
        rw [Matrix.diagonal_mul_diagonal, Finset.sum_eq_single t]
        · simp only [W, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte]
          have hd := hD_ne t; field_simp [hd]
        · intro s _ hst_ne; simp [hst_ne]
        · intro h; exact absurd (Finset.mem_univ t) h
      rw [hleft_eq, hright_eq, hmul_yz t, Pi.smul_apply, smul_eq_mul]
    have hW_tri : Wᵀ.IsUpperTriangular := fun i j hji ↦ by
      rw [Matrix.transpose_apply]; simp only [W, Matrix.of_apply]
      rw [hz_lt i (Fin.castLE hk j) hji, zero_div]
    have hW_diag : ∀ i : Fin k, |W i i| = 1 := fun i ↦ by
      simp only [W, Matrix.of_apply, D_diag]
      rw [show (Fin.castLE hk i : Fin p) = ⟨i.1, by omega⟩ from rfl, div_self (hD_ne i), abs_one]
    have hW_off : ∀ i j : Fin k, |W i j| ≤ 1 := fun i j ↦ by
      simp only [W, Matrix.of_apply, abs_div]
      exact (div_le_one (abs_pos.mpr (hD_ne j))).mpr (hz_max j (Fin.castLE hk i))
    have ⟨hW_unit, hW_norm⟩ :=
      spectralNorm_inv_le_two_pow_of_isLowerTriangular hk1 hW_tri hW_diag hW_off
    have hY₁_norm : Matrix.spectralNorm Y₁ ≤ Real.sqrt k := by
      refine (spectralNorm_le_sqrt_card_mul_max_colNorm Y₁ zero_le_one fun t ↦ ?_).trans_eq
        (mul_one _)
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      calc
        ‖WithLp.toLp 2 (fun i : Fin k ↦ Y₁ i t)‖ ^ 2
            = ∑ i : Fin k, ‖y t (Fin.castLE hk i)‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
        _ ≤ (∑ i : Fin k, ‖y t (Fin.castLE hk i)‖ ^ 2) +
              ∑ j : Fin (p - k), ‖y t ⟨k + j.1, by omega⟩‖ ^ 2 :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ‖WithLp.toLp 2 (y t)‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, sum_fin_split k hk]
        _ = 1 ^ 2 := by rw [hy_norm t]
    have hDD_pos : ∀ t : Fin k, S.singularValue (k - 1) / Real.sqrt p ≤ |D_diag t * Δ_diag t| :=
      fun t ↦ by
        rw [abs_mul, abs_of_nonneg (Matrix.singularValue_nonneg _ 0), div_eq_mul_inv, mul_comm]
        exact mul_le_mul (hD_pos t) (hΔ_ge t) hpos.le (abs_nonneg _)
    have hp_pos : 0 < S.singularValue (k - 1) / Real.sqrt p :=
      div_pos hpos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hDD_ne : ∀ t : Fin k, D_diag t * Δ_diag t ≠ 0 := fun t h0 ↦ by
      have h := hDD_pos t; rw [h0, abs_zero] at h; linarith
    have hDD_unit : IsUnit (D * Δ) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ hDD_ne t
    have hDD_inv_eq : (D * Δ)⁻¹ = Matrix.diagonal (fun t ↦ (D_diag t * Δ_diag t)⁻¹) :=
      Matrix.inv_eq_right_inv <| by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hij
        · exact mul_inv_cancel₀ (hDD_ne i)
        · rfl
    have hDD_inv_norm :
        Matrix.spectralNorm (D * Δ)⁻¹ ≤ Real.sqrt p / S.singularValue (k - 1) := by
      rw [hDD_inv_eq]
      refine spectralNorm_diagonal_le (div_nonneg (Real.sqrt_nonneg _) hpos.le) fun t ↦ ?_
      rw [abs_inv, ← inv_div (S.singularValue (k - 1)) (Real.sqrt p)]
      exact (inv_le_inv₀ (abs_pos.mpr (hDD_ne t)) hp_pos).mpr (hDD_pos t)
    have hDD_sv : S.singularValue (k - 1) / Real.sqrt p ≤ (D * Δ).singularValue (k - 1) := by
      have hsv_pos := (isUnit_iff_singularValue_last_pos hk1 (D * Δ)).mp hDD_unit
      rw [spectralNorm_inv_eq_inv_singularValue_last hk1 hDD_unit] at hDD_inv_norm
      have hinv := (inv_le_inv₀ (div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) hpos)
        (inv_pos.mpr hsv_pos)).mpr hDD_inv_norm
      rwa [inv_inv, inv_div] at hinv
    have hchain : (D * Δ).singularValue (k - 1) ≤
        (2 : ℝ) ^ (k - 1) * (R₁₁.singularValue (k - 1) * Real.sqrt k) := by
      have h1 := singularValue_le_spectralNorm_inv_mul_left hW_unit (D * Δ) (k - 1)
      rw [← hfac] at h1
      have h2 := singularValue_mul_le_mul_spectralNorm R₁₁ᵀ Y₁ (k - 1)
      rw [Matrix.singularValue_transpose] at h2
      exact h1.trans (mul_le_mul hW_norm
        (h2.trans (mul_le_mul_of_nonneg_left hY₁_norm (Matrix.singularValue_nonneg R₁₁ _)))
        (Matrix.singularValue_nonneg _ _) (by positivity))
    have hcomb : S.singularValue (k - 1) / Real.sqrt p ≤
        (2 : ℝ) ^ (k - 1) * Real.sqrt k * R₁₁.singularValue (k - 1) := by linarith
    have hdiv := (div_le_iff₀' (mul_pos (by positivity)
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))).mpr hcomb
    refine le_trans (le_of_eq ?_) hdiv
    rw [div_div, Real.sqrt_mul (Nat.cast_nonneg k)]; ring_nf
  refine ⟨hmain, le_trans ?_ hmain⟩
  have hle_p : Real.sqrt ((k : ℝ) * p) ≤ (p : ℝ) := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_mul_self (Nat.cast_nonneg p))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg p)
  have hden_pos : 0 < Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (by omega)))) (by positivity)
  exact div_le_div_of_nonneg_left (Matrix.singularValue_nonneg S _) hden_pos
    (mul_le_mul_of_nonneg_right hle_p (by positivity))

/-- **Repaired Theorem `t_PCAB4`** (`sec4.tex`): for `1 ≤ k < p` and any valid corrected
Algorithm 2 trace `IsPcaB4Trace S k hk.le st`, the selected `k` columns
`S₁ = colBlockLeft k hk.le (S * P)` and leading `k × k` block `R₁₁` satisfy
`σ_{k-1}(S) / (√(kp) * 2^(k-1)) ≤ σ_{k-1}(R₁₁) = σ_{k-1}(S₁) ≤ σ_{k-1}(S)`. -/
theorem t_PCAB4 {n p k : ℕ} (hk1 : 1 ≤ k) (hk : k < p) {S : Matrix (Fin n) (Fin p) ℝ}
    {st : Fin (k + 1) → QRFactors n p} (hst : IsPcaB4Trace S k hk.le st) :
    S.singularValue (k - 1) / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) ≤
        (block11 k hk.le (st (Fin.last k)).R).singularValue (k - 1) ∧
      (block11 k hk.le (st (Fin.last k)).R).singularValue (k - 1) =
        (colBlockLeft k hk.le (S * Matrix.permMatrixHom (R := ℝ)
          (st (Fin.last k)).perm)).singularValue (k - 1) ∧
      (colBlockLeft k hk.le (S * Matrix.permMatrixHom (R := ℝ)
        (st (Fin.last k)).perm)).singularValue (k - 1) ≤ S.singularValue (k - 1) := by
  have hinv := (isPivotedQR_iff).mp (pcaB4Trace_invariant hst (Fin.last k))
  have h21 := block21_eq_zero_of_isUpperTriangular k hk.le hinv.2.1
  have heq : (block11 k hk.le (st (Fin.last k)).R).singularValue (k - 1) =
      (colBlockLeft k hk.le (S * Matrix.permMatrixHom (R := ℝ)
        (st (Fin.last k)).perm)).singularValue (k - 1) := by
    rw [hinv.2.2, colBlockLeft_mul_of_block21_eq_zero k hk.le _ h21,
      (colBlockLeft_isOrthonormalCols k hk.le hinv.1).singularValue_mul_left]
  have hupper := (singularValue_colBlockLeft_le k hk.le _ (k - 1)).trans_eq
    (singularValue_mul_permMatrixHom S (st (Fin.last k)).perm (k - 1))
  exact ⟨(l_PCAB4tp hk1 hk.le hst).1, heq, hupper⟩

/-- **Repaired Theorem `t_PCAB4` (existential form, `sec4.tex`)**: for `1 ≤ k < p ≤ n` and any
`S : Matrix (Fin n) (Fin p) ℝ`, there exists a valid corrected Algorithm 2 trace `st` satisfying
all singular-value bounds of `t_PCAB4`. -/
theorem t_PCAB4_exists {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p ≤ n)
    (S : Matrix (Fin n) (Fin p) ℝ) :
    ∃ st : Fin (k + 1) → QRFactors n p,
      IsPcaB4Trace S k hkp.le st ∧
      S.singularValue (k - 1) / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) ≤
        (block11 k hkp.le (st (Fin.last k)).R).singularValue (k - 1) ∧
      (block11 k hkp.le (st (Fin.last k)).R).singularValue (k - 1) =
        (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ)
          (st (Fin.last k)).perm)).singularValue (k - 1) ∧
      (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ)
        (st (Fin.last k)).perm)).singularValue (k - 1) ≤ S.singularValue (k - 1) := by
  obtain ⟨st, hst⟩ := exists_pcaB4Trace hkp.le hpn S
  exact ⟨st, hst, t_PCAB4 hk1 hkp hst⟩

/-- **Repaired Theorem `t_PCAB4` under relative numerical rank (`sec4.tex`)**: if `S` has
relative numerical rank `k` at `η` (`1 ≤ k < p ≤ n`), then there exists a corrected Algorithm 2
trace `st` yielding a pivoted QR factorization with invertible `R₁₁`, sensitivity-identifiable
`S₁` of full column rank `k`, and `η * σ₀(S) / (√(kp) * 2^(k-1)) < σ_{k-1}(S₁)`. -/
theorem t_PCAB4_of_isRelNumericalRank {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} {η : ℝ} (hrank : IsRelNumericalRank S η k) :
    ∃ st : Fin (k + 1) → QRFactors n p,
      IsPcaB4Trace S k hkp.le st ∧
      let s := st (Fin.last k)
      let R₁₁ := block11 k hkp.le s.R
      let S₁ := colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ) s.perm)
      IsPivotedQR S s.Q s.R s.perm ∧
      S.singularValue (k - 1) / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) ≤
        R₁₁.singularValue (k - 1) ∧
      R₁₁.singularValue (k - 1) = S₁.singularValue (k - 1) ∧
      S₁.singularValue (k - 1) ≤ S.singularValue (k - 1) ∧
      0 < S.singularValue (k - 1) ∧
      0 < R₁₁.singularValue (k - 1) ∧
      IsUnit R₁₁ ∧
      SensIdentifiable S₁ ∧
      S₁.rank = k ∧
      η * S.singularValue 0 / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) <
        S₁.singularValue (k - 1) := by
  obtain ⟨st, hst, hlow, heq, hup⟩ := t_PCAB4_exists hk1 hkp hpn S
  have hQR := pcaB4Trace_invariant hst (Fin.last k)
  have hη_nn : 0 ≤ η * S.singularValue 0 := by
    rw [Matrix.singularValue_zero_eq_spectralNorm]
    exact hrank.1
  have hlt := ((isRelNumericalRank_iff_of_pos hk1).mp hrank).1
  have hS_pos : 0 < S.singularValue (k - 1) := lt_of_le_of_lt hη_nn hlt
  have hden_pos : 0 < Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1) :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (by omega)))) (by positivity)
  have hR₁₁_pos : 0 < (block11 k hkp.le (st (Fin.last k)).R).singularValue (k - 1) :=
    lt_of_lt_of_le (div_pos hS_pos hden_pos) hlow
  have hR₁₁_unit : IsUnit (block11 k hkp.le (st (Fin.last k)).R) :=
    (isUnit_iff_singularValue_last_pos hk1 _).mpr hR₁₁_pos
  have hS₁_pos : 0 < (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ)
      (st (Fin.last k)).perm)).singularValue (k - 1) :=
    heq ▸ hR₁₁_pos
  have hS₁_sens : SensIdentifiable (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ)
      (st (Fin.last k)).perm)) :=
    (sensIdentifiable_iff_singularValue_last_pos hk1 _).mpr hS₁_pos
  have hS₁_rank : (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ)
      (st (Fin.last k)).perm)).rank = k :=
    (sensIdentifiable_iff_rank_eq _).mp hS₁_sens
  have hstrict : η * S.singularValue 0 / (Real.sqrt ((k : ℝ) * p) * (2 : ℝ) ^ (k - 1)) <
      (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ)
        (st (Fin.last k)).perm)).singularValue (k - 1) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hlt hden_pos) (heq ▸ hlow)
  exact ⟨st, hst, hQR, hlow, heq, hup, hS_pos, hR₁₁_pos, hR₁₁_unit, hS₁_sens, hS₁_rank, hstrict⟩

end TheoremT_PCAB4

/-! ### 5. Section 4.2 and Appendix A.2 Errata Counterexample Witnesses -/

section ErrataWitnesses

/-- **Erratum witness 1 (`sec4.tex`, Algorithm 2 `alg_PCAB4`)**: the printed `R₁₂` update
omitting `* P'` breaks the QR invariant `S * P = Q * R` on a concrete `3 × 3` upper-triangular
matrix after step `t = 1` (specifically at entry `(0, 1)`, where LHS is `1` and RHS is `0`). -/
theorem erratum_sec4_algPCAB4_R12_witness :
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦
        if i.1 = 0 ∧ j.1 = 0 then (10 : ℝ)
        else if i.1 = 0 ∧ j.1 = 2 then 1
        else if i.1 = 2 ∧ j.1 = 2 then 2
        else 0
    ∃ s₀ s₁ s₂ : QRFactors 3 3,
      s₀.perm = 1 ∧
      IsThinQR S s₀.Q s₀.R ∧
      PcaB4PaperStepRel 0 (by decide) s₀ s₁ ∧
      PcaB4PaperStepRel 1 (by decide) s₁ s₂ ∧
      S * Matrix.permMatrixHom (R := ℝ) s₂.perm ≠ s₂.Q * s₂.R := by
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦
      if i.1 = 0 ∧ j.1 = 0 then (10 : ℝ)
      else if i.1 = 0 ∧ j.1 = 2 then 1
      else if i.1 = 2 ∧ j.1 = 2 then 2
      else 0
  let s₀ : QRFactors 3 3 := ⟨1, 1, S⟩
  have hS_tri : S.IsUpperTriangular := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp [S] at hji ⊢
  have hqr0 : IsThinQR S s₀.Q s₀.R :=
    (isThinQR_iff).mpr ⟨Matrix.isOrthonormalCols_one, hS_tri, (Matrix.one_mul S).symm⟩
  obtain ⟨u₀, v₀, huv₀⟩ := exists_singPair S 0 (by decide)
  obtain ⟨_, _, hSv₀, hStu₀⟩ := (isSingPair_iff).mp huv₀
  have hsig_ge : 10 ≤ S.singularValue 0 := by
    simpa [S] using abs_entry_col0_le_singularValue_zero (by decide : 0 < 3) S 0
  have hv₀_1 : v₀ 1 = 0 := by
    have h1 := congrFun hStu₀ 1
    rw [Pi.smul_apply, smul_eq_mul, show (Sᵀ *ᵥ u₀) 1 = 0 by simp [S, Matrix.mulVec, dotProduct]]
      at h1
    rcases mul_eq_zero.mp h1.symm with _ | hv1 <;> [linarith; exact hv1]
  have hv₀_2 : |v₀ 2| ≤ |v₀ 0| := by
    have hmul : (Sᵀ * S) *ᵥ v₀ = (S.singularValue 0 ^ 2) • v₀ := by
      calc (Sᵀ * S) *ᵥ v₀ = Sᵀ *ᵥ (S *ᵥ v₀) := (Matrix.mulVec_mulVec v₀ Sᵀ S).symm
      _ = (S.singularValue 0 ^ 2) • v₀ := by
        rw [hSv₀, Matrix.mulVec_smul, hStu₀, smul_smul, sq]
    have hrow2 := congrFun hmul 2
    rw [Pi.smul_apply, smul_eq_mul] at hrow2
    have hlhs : ((Sᵀ * S) *ᵥ v₀) 2 = 10 * v₀ 0 + 5 * v₀ 2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, Fin.isValue, S, Matrix.of_apply]; norm_num
    have heq : (S.singularValue 0 ^ 2 - 5) * v₀ 2 = 10 * v₀ 0 := by linarith
    have habs : (S.singularValue 0 ^ 2 - 5) * |v₀ 2| = 10 * |v₀ 0| := by
      have h := congrArg abs heq
      rwa [abs_mul, abs_mul, abs_of_nonneg (by nlinarith),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)] at h
    have h95 : 95 ≤ S.singularValue 0 ^ 2 - 5 := by nlinarith
    nlinarith [abs_nonneg (v₀ 2), abs_nonneg (v₀ 0)]
  have hmax0 : ∀ j : Fin 3, |v₀ j| ≤ |v₀ ((1 : Equiv.Perm (Fin 3)) ⟨0, by decide⟩)| := by
    intro j; rw [Equiv.Perm.one_apply]
    fin_cases j
    · exact le_rfl
    · change |v₀ 1| ≤ |v₀ 0|; rw [hv₀_1, abs_zero]; exact abs_nonneg _
    · exact hv₀_2
  have hstep0 : PcaB4PaperStepRel 0 (by decide) s₀ s₀ := by
    have hB0 : block22 0 (by decide) s₀.R = S := by ext i j; simp [s₀]
    refine (pcaB4PaperStepRel_def 0 (by decide) s₀ s₀).mpr
      ⟨u₀, v₀, 1, 1, S, by rwa [hB0], hmax0, by rw [hB0, map_one, Matrix.mul_one]; exact hqr0,
        by ext i; simp [s₀, embedPermRight_apply], by simp [s₀, blockDiagJoin_one], ?_⟩
    exact (fromFinBlocks_eq_self 0 (by decide) S).symm.trans (by
      ext i j; simp [s₀, block21_eq_zero_of_isUpperTriangular 0 (by decide) hS_tri])
  let B₁ := block22 1 (by decide) s₀.R
  let Q' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0
  let R'₂₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i.1 = 0 ∧ j.1 = 0 then 2 else 0
  let π₁ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hQ'_orth : Q'.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q', Matrix.mul_apply]
  have hB₁_sv : B₁.singularValue 0 = 2 := by
    have hQ'_mem := (isOrthonormalCols_iff_mem_orthogonalGroup Q').mp hQ'_orth
    have hfac : Q' * B₁ * Q' = Matrix.diagonal ![2, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q', B₁, s₀, S, Matrix.mul_apply]
    have hdiag : (Matrix.diagonal (![2, 0] : Fin 2 → ℝ)).singularValue 0 = 2 := by
      simpa using singularValue_diagonal_of_antitone (d := (![2, 0] : Fin 2 → ℝ))
        (fun i ↦ by fin_cases i <;> norm_num)
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢) 0
    rw [← hdiag, ← hfac, singularValue_mul_orthogonal_right _ hQ'_mem,
      singularValue_orthogonal_mul_left hQ'_mem]
  let u₁ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 0 else 1
  have hu₁_norm : ‖WithLp.toLp 2 u₁‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [EuclideanSpace.norm_sq_eq]; simp [u₁, Fin.sum_univ_two])
  have huv₁ : IsSingPair B₁ 0 u₁ u₁ := (isSingPair_iff).mpr ⟨hu₁_norm, hu₁_norm,
    by rw [hB₁_sv]; ext i; fin_cases i <;> simp [B₁, s₀, S, u₁, Matrix.mulVec, dotProduct],
    by rw [hB₁_sv]; ext i; fin_cases i <;> simp [B₁, s₀, S, u₁, Matrix.mulVec, dotProduct]⟩
  have hmax1 : ∀ j : Fin 2, |u₁ j| ≤ |u₁ (π₁ ⟨0, by decide⟩)| := fun j ↦ by
    fin_cases j <;> simp [u₁, π₁]
  have hqr1 : IsThinQR (B₁ * Matrix.permMatrixHom (R := ℝ) π₁) Q' R'₂₂ := by
    refine (isThinQR_iff).mpr ⟨hQ'_orth, fun i j hji ↦ by
      fin_cases i <;> fin_cases j <;> simp [R'₂₂] at hji ⊢, ?_⟩
    ext i j; rw [mul_permMatrixHom]
    fin_cases i <;> fin_cases j <;> simp [B₁, s₀, S, π₁, Q', R'₂₂, Matrix.mul_apply]
  let s₂ : QRFactors 3 3 :=
    { perm := s₀.perm * embedPermRight 1 (by decide) π₁
      Q := s₀.Q * blockDiagJoin 1 (by decide) 1 Q'
      R := fromFinBlocks 1 (by decide) (block11 1 (by decide) s₀.R)
        (block12 1 (by decide) s₀.R) 0 R'₂₂ }
  have hstep1 : PcaB4PaperStepRel 1 (by decide) s₀ s₂ :=
    (pcaB4PaperStepRel_def 1 (by decide) s₀ s₂).mpr
      ⟨u₁, u₁, π₁, Q', R'₂₂, huv₁, hmax1, hqr1, rfl, rfl, rfl⟩
  refine ⟨s₀, s₀, s₂, rfl, hqr0, hstep0, hstep1, fun hne ↦ ?_⟩
  have h01 := congrFun (congrFun hne 0) 1
  have hlhs : (S * Matrix.permMatrixHom (R := ℝ) s₂.perm) 0 1 = 1 := by
    rw [mul_permMatrixHom]; simp [s₂, s₀, S, π₁, embedPermRight_apply]
  have hrhs : (s₂.Q * s₂.R) 0 1 = 0 := by
    simp [s₂, s₀, S, Q', R'₂₂, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hlhs, hrhs] at h01
  norm_num at h01

/-- **Erratum witness 2 (`sec4.tex`, Theorem `t_PCAB4`)**: for `S = ![![2, 2], ![1, -1]]` and
`k = 1`, `σ₀(S) = √8`, whereas every valid Algorithm 2 trace satisfies
`σ₀(R₁₁) = √5 < 2^(1 - k) * σ₀(S)`, refuting the paper's unscaled `2^(-k+1) * σ_k` lower bound
in Theorem `t_PCAB4`. -/
theorem erratum_sec4_tPCAB4_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 then (2 : ℝ) else if j.1 = 0 then 1 else -1
    S.singularValue 0 = Real.sqrt 8 ∧
      ∀ st : Fin 2 → QRFactors 2 2, IsPcaB4Trace S 1 (by decide) st →
        (block11 1 (by decide) (st 1).R).singularValue 0 = Real.sqrt 5 ∧
          (block11 1 (by decide) (st 1).R).singularValue 0 <
            (2 : ℝ) ^ (-(1 : ℤ) + 1) * S.singularValue 0 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 then (2 : ℝ) else if j.1 = 0 then 1 else -1
  have hsv_S : S.singularValue 0 = Real.sqrt 8 := by
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i.1 = 1 ∧ j.1 = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
    have hV_mem : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      rw [← isOrthonormalCols_iff_mem_orthogonalGroup, Matrix.isOrthonormalCols_iff]
      ext i j
      have h2 : (Real.sqrt 2)⁻¹ ^ 2 + (Real.sqrt 2)⁻¹ ^ 2 = 1 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> linarith [h2]
    let d : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then Real.sqrt 8 else Real.sqrt 2
    have hSV : S * V = Matrix.diagonal d := by
      have hs8 : (4 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 8 := by
        refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      have hs2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 :=
        (sq_eq_sq₀ (by positivity) (by positivity)).mp
          (by rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S, V, d, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> linarith [hs8, hs2]
    have hdiag : (Matrix.diagonal d).singularValue 0 = Real.sqrt 8 := by
      have h := singularValue_diagonal_of_antitone (d := d)
        (fun i ↦ by dsimp [d]; split_ifs <;> positivity)
        (fun a b hab ↦ by
          dsimp [d]; split_ifs with ha hb
          · exact le_rfl
          · have : a.1 ≤ b.1 := hab; omega
          · exact Real.sqrt_le_sqrt (by norm_num)
          · exact le_rfl) (0 : Fin 2)
      simpa [d] using h
    rw [← singularValue_mul_orthogonal_right S hV_mem 0, hSV, hdiag]
  refine ⟨hsv_S, fun st hst ↦ ?_⟩
  have hinv := (isPivotedQR_iff).mp (pcaB4Trace_invariant hst (1 : Fin 2))
  have h21 := block21_eq_zero_of_isUpperTriangular 1 (by decide) hinv.2.1
  let C := colBlockLeft 1 (by decide) (S * Matrix.permMatrixHom (R := ℝ) (st 1).perm)
  have heq_col : (block11 1 (by decide) (st 1).R).singularValue 0 = C.singularValue 0 := by
    rw [show C = colBlockLeft 1 (by decide) ((st 1).Q * (st 1).R) from congrArg _ hinv.2.2,
      colBlockLeft_mul_of_block21_eq_zero 1 (by decide) _ h21,
      (colBlockLeft_isOrthonormalCols 1 (by decide) hinv.1).singularValue_mul_left]
  have hC_norm : C.singularValue 0 = Real.sqrt 5 := by
    have hcol_sq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖C.toEuclideanLin x‖ ^ 2 = 5 * ‖x‖ ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change (∑ i : Fin 2, ‖(C *ᵥ x.ofLp) i‖ ^ 2) = 5 * ∑ j : Fin 1, ‖x.ofLp j‖ ^ 2
      have hp0 : S 0 ((st 1).perm 0) ^ 2 + S 1 ((st 1).perm 0) ^ 2 = 5 := by
        rcases (by omega : (st 1).perm 0 = 0 ∨ (st 1).perm 0 = 1) with h | h <;>
          simp [S, h] <;> norm_num
      simp only [C, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mulVec, dotProduct,
        colBlockLeft_apply, mul_permMatrixHom, Matrix.submatrix_apply, id_eq,
        show Fin.castLE (by decide : 1 ≤ 2) (0 : Fin 1) = 0 from rfl,
        Real.norm_eq_abs, sq_abs]
      nlinarith [hp0]
    have hle : Matrix.spectralNorm C ≤ Real.sqrt 5 :=
      (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg 5)).mpr fun x ↦
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg _))).mp
          (by rw [mul_pow, Real.sq_sqrt (by norm_num), hcol_sq x])
    have hge : Real.sqrt 5 ≤ Matrix.spectralNorm C := by
      let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
      have he0 : ‖e0‖ = 1 := by simpa [e0] using norm_toLp_e0 (m := 1) Nat.one_pos
      have hCe0 : ‖C.toEuclideanLin e0‖ = Real.sqrt 5 :=
        (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 5)).mp
          (by rw [hcol_sq e0, he0, one_pow, mul_one, Real.sq_sqrt (by norm_num)])
      simpa only [hCe0, he0, mul_one] using Matrix.norm_toEuclideanLin_le_spectralNorm C e0
    rw [Matrix.singularValue_zero_eq_spectralNorm]
    exact le_antisymm hle hge
  have hr11_eq := heq_col.trans hC_norm
  refine ⟨hr11_eq, ?_⟩
  rw [hr11_eq, hsv_S]; norm_num

/-- **Erratum witness 3 (`sec_appendix2.tex`, line 304)**: for `p = 3`, `k = 2`, and the rank-1
matrix `S = ![![1, 1, 1], ![0, 0, 0], ![0, 0, 0]]`, every right singular vector `v` for `σ₀(S)`
satisfies `|v j| < 1 / √(p - k + 1) = 1 / √2` for all `j : Fin 3`, refuting the claimed lower
bound `σ_k(D) ≥ 1 / √(p - k + 1)` at `t = 0`. -/
theorem erratum_appA2_d_min_witness :
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i _ : Fin 3 ↦ if i.1 = 0 then (1 : ℝ) else 0
    (∃ u v : Fin 3 → ℝ, IsSingPair S 0 u v) ∧
      ∀ u v : Fin 3 → ℝ, IsSingPair S 0 u v →
        ∀ j : Fin 3, |v j| < (Real.sqrt (((3 - 2 + 1 : ℕ) : ℝ)))⁻¹ := by
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i _ : Fin 3 ↦ if i.1 = 0 then (1 : ℝ) else 0
  refine ⟨exists_singPair S 0 (by decide), fun u v huv j ↦ ?_⟩
  obtain ⟨_, hv_norm, _, hStu⟩ := (isSingPair_iff).mp huv
  have hsig_ge : 1 ≤ S.singularValue 0 := by
    simpa [S] using abs_entry_col0_le_singularValue_zero (by decide : 0 < 3) S 0
  have hv_const : v 0 = v 1 ∧ v 0 = v 2 := by
    have hcol : ∀ a : Fin 3, (Sᵀ *ᵥ u) a = u 0 := fun a ↦ by simp [S, Matrix.mulVec, dotProduct]
    have h0 := (congrFun hStu 0).symm; have h1 := (congrFun hStu 1).symm
    have h2 := (congrFun hStu 2).symm
    rw [hcol 0, Pi.smul_apply, smul_eq_mul] at h0; rw [hcol 1, Pi.smul_apply, smul_eq_mul] at h1
    rw [hcol 2, Pi.smul_apply, smul_eq_mul] at h2
    have hsig_ne : S.singularValue 0 ≠ 0 := by linarith
    exact ⟨mul_left_cancel₀ hsig_ne (h0.trans h1.symm),
      mul_left_cancel₀ hsig_ne (h0.trans h2.symm)⟩
  have hv_sq : 3 * (v j) ^ 2 = 1 := by
    have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
    rw [← hv_const.1, ← hv_const.2] at hsum
    have hv0 : 3 * (v 0) ^ 2 = 1 := by linarith
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · exact hv0
    · rw [← hv_const.1]; exact hv0
    · rw [← hv_const.2]; exact hv0
  have hlt_sq : |v j| ^ 2 < ((Real.sqrt (((3 - 2 + 1 : ℕ) : ℝ)))⁻¹) ^ 2 := by
    rw [sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]; linarith
  nlinarith [abs_nonneg (v j), inv_nonneg.mpr (Real.sqrt_nonneg (((3 - 2 + 1 : ℕ) : ℝ)))]

end ErrataWitnesses

end Papers.arxiv_2205_04203
