module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Lion, Liang Zhang, Bingcong Li, Niao
   He, "PoLAR: Polar-Decomposed Low-Rank Adapter Representation", arXiv:2506.03133 (v1),
   https://arxiv.org/abs/2506.03133v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03133.Defs
public import Papers.arxiv_2506_03133.GaussianStiefel
public import Papers.arxiv_2506_03133.SymmetricDynamics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Symmetric RGD Convergence and Objective Bounds for PoLAR

Formalization of the three-phase alignment convergence lemma, objective alignment bound, and
main overparameterized symmetric convergence theorem (`thm.sym-op`,
`appendix/proofs-symmetric-mf.tex:57-59, 174-268`) of Kai Lion, Liang Zhang, Bingcong Li, and
Niao He, *PoLAR: Polar-Decomposed Low-Rank Adapter Representation* (`arXiv:2506.03133v1`), inside
`namespace Papers.arxiv_2506_03133` under standard Lean axioms.

## Source correspondence

* `appendix/proofs-symmetric-mf.tex:174-239`: `symPhi_one_sub_trace_le_half_of_init`,
  `symPhi_one_sub_trace_le_of_init`, `symPhi_one_sub_trace_le_exists`.
* `appendix/proofs-symmetric-mf.tex:243-268`: `symPolarObj_le_two_mul_one_sub_phi_trace`,
  `symPolarObj_le_two_mul_of_one_sub_phi_trace_le`.
* `appendix/proofs-symmetric-mf.tex:57-59`:
  `symRGD_convergence_of_init`, `symRGD_global_convergence_stiefelHaarProb`,
  `symRGD_joint_hypotheses_inhabited`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2506_03133

/-! ### 1. Private Spectral, Scalar, and Discrete Three-Phase Helpers -/

private lemma spectralNorm_diagonal_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (h0 : ∀ i, 0 ≤ σ i) (h1 : ∀ i, σ i ≤ 1) :
    Matrix.spectralNorm (Matrix.diagonal σ) ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖((Matrix.diagonal σ).toEuclideanLin x).ofLp i‖ ^ 2 ≤ ‖x.ofLp i‖ ^ 2
  rw [show ((Matrix.diagonal σ).toEuclideanLin x).ofLp i = σ i * x.ofLp i from
      Matrix.mulVec_diagonal σ x.ofLp i, norm_mul, Real.norm_of_nonneg (h0 i), mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (h0 i) (h1 i))

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [frobenius_norm_sq_eq_trace,
    frobenius_norm_sq_eq_trace, Matrix.transpose_transpose, Matrix.trace_mul_comm])

private lemma real_exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have hpos : 0 < 1 - x / 2 := by linarith only [hx1]
  have hexp : 1 - x / 2 ≤ (Real.exp (x / 2))⁻¹ := by
    rw [← Real.exp_neg]; exact Real.one_sub_le_exp_neg (x / 2)
  exact ((le_inv_comm₀ hpos (Real.exp_pos _)).mp hexp).trans
    ((inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith only [hx0, hx1]))

private lemma concave_mul_one_sub_ge {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    min (a * (1 - a)) (b * (1 - b)) ≤ x * (1 - x) :=
  (le_or_gt x (1 - a)).elim (fun hx ↦ (min_le_left _ _).trans (by nlinarith only [hax, hx]))
    (fun hx ↦ (min_le_right _ _).trans (by nlinarith only [hax, hxb, hx]))

private lemma phaseI_log_bound {m : ℕ} (hm : 2 ≤ m) :
    Real.log (10368 * (m : ℝ) ^ 2) < 8 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h := pow_lt_pow_left₀ (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
    zero_le_two (by norm_num : 14 ≠ 0)
  rw [← Real.exp_nat_mul] at h; norm_num at h
  have h14 : Real.log 10368 < 14 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith only [h])
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hm_pos.ne'), Real.log_pow]; push_cast
  linarith only [h14, Real.log_le_sub_one_of_pos hm_pos, show (2 : ℝ) ≤ m by exact_mod_cast hm]

private lemma herm_unitary_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    let Q : Matrix n n ℝ := hA.eigenvectorUnitary
    Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ A = Q * Matrix.diagonal hA.eigenvalues * Qᵀ ∧
      A.trace = ∑ j, hA.eigenvalues j := by
  intro Q
  have h1 : Q * Qᵀ = 1 := by simpa only [Q, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have h2 : Qᵀ * Q = 1 := by simpa only [Q, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have h3 : A = Q * Matrix.diagonal hA.eigenvalues * Qᵀ := by
    simpa only [Q, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.spectral_theorem
  refine ⟨h1, h2, h3, ?_⟩
  conv_lhs => rw [h3]; rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul, Matrix.trace_diagonal]

private structure SymPhiSpec {rB r : ℕ} (Φ : Matrix (Fin rB) (Fin r) ℝ) where
  tr_sub : (1 - Φ * Φᵀ).trace = (rB : ℝ) - (Φ * Φᵀ).trace
  tr_nonneg : 0 ≤ (Φ * Φᵀ).trace
  tr_sub_nonneg : 0 ≤ (1 - Φ * Φᵀ).trace
  tr_le : (Φ * Φᵀ).trace ≤ rB
  sv_sub_le : (1 - Φ * Φᵀ).singularValue 0 ≤ (1 - Φ * Φᵀ).trace
  lam : Fin rB → ℝ
  lam_mem : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1
  tr_eq : (Φ * Φᵀ).trace = ∑ j, lam j
  tr_sub_eq : (1 - Φ * Φᵀ).trace = ∑ j, (1 - lam j)
  tr_prod_eq : ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace = ∑ j, (1 - lam j) * lam j
  j₀ : Fin rB
  lam_j₀ : lam j₀ = Φ.singularValue (rB - 1) ^ 2
  sv_le_lam : ∀ j, Φ.singularValue (rB - 1) ^ 2 ≤ lam j

private def symPhi_spectral_spec {m rB r : ℕ} (hrB : 1 ≤ rB)
    {U : Matrix (Fin m) (Fin rB) ℝ} (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    {s : SymRGDState (Fin m) (Fin r)} (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    SymPhiSpec (symPhi U s) := by
  let Φ := symPhi U s; let H := Φ * Φᵀ; have : Nonempty (Fin rB) := ⟨⟨0, hrB⟩⟩
  obtain ⟨-, hH_psd, -, h1H_psd, -, -⟩ := one_sub_symPhi_mul_transpose_mem_Icc hU hs
  have hH_herm := hH_psd.isHermitian
  let lam := hH_herm.eigenvalues; let Q : Matrix (Fin rB) (Fin rB) ℝ := hH_herm.eigenvectorUnitary
  obtain ⟨hQQ, hQtQ, hH_spec, htrH⟩ := herm_unitary_spectral hH_herm
  have hlam01 : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1 := fun j ↦ ⟨hH_psd.eigenvalues_nonneg j, by
    let v := hH_herm.eigenvectorBasis j
    have hv : v.ofLp ⬝ᵥ v.ofLp = 1 := by simpa only [EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] using (real_inner_self_eq_norm_sq v).trans (by
        rw [hH_herm.eigenvectorBasis.norm_eq_one j, one_pow])
    have hnn := h1H_psd.dotProduct_mulVec_nonneg v.ofLp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, hH_herm.mulVec_eigenvectorBasis j,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv, mul_one] at hnn; linarith only [hnn]⟩
  have htr1H : (1 - H).trace = (rB : ℝ) - H.trace := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have htr1H_sum : (1 - H).trace = ∑ j, (1 - lam j) := by rw [htr1H, htrH,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have htr_prod : ((1 - H) * H).trace = ∑ j, (1 - lam j) * lam j := by
    have h1H : 1 - H = Q * Matrix.diagonal (fun j ↦ 1 - lam j) * Qᵀ := by
      rw [show Matrix.diagonal (fun j ↦ 1 - lam j) = 1 - Matrix.diagonal lam by
        ext a b; by_cases hab : a = b <;> simp [hab], Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hQQ, ← hH_spec]
    rw [h1H]; dsimp only [H]; rw [hH_spec]; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (Q * _) Qᵀ Q, hQtQ, Matrix.mul_one, Matrix.mul_assoc Q,
      Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
  have h1H_nn : 0 ≤ (1 - H).trace :=
    htr1H_sum ▸ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hlam01 j).2
  have hβ_le : (1 - H).singularValue 0 ≤ (1 - H).trace := by
    have hP := h1H_psd.isHermitian
    obtain ⟨jp, hjp⟩ := hP.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_eq_l2OpNorm,
      h1H_psd.l2_opNorm_eq_maxEigenvalue, ← hjp, (herm_unitary_spectral hP).2.2.2]
    exact Finset.single_le_sum (fun j _ ↦ h1H_psd.eigenvalues_nonneg j) (Finset.mem_univ jp)
  have hsv_eq_min : hH_herm.minEigenvalue = Φ.singularValue (rB - 1) ^ 2 := by
    have hct := (Matrix.posSemidef_self_mul_conjTranspose Φ).isHermitian
    rw [hH_herm.minEigenvalue_congr (by rw [Matrix.conjTranspose_eq_transpose_of_trivial])
        hct, hct.minEigenvalue_eq_eigenvalues₀_last,
      singularValue_sq_eq_eigenvalues₀_mul_transpose Φ ⟨rB - 1, Nat.sub_lt hrB zero_lt_one⟩]
    exact congrArg hct.eigenvalues₀ (Fin.ext (by simp))
  let j₀ := Classical.choose hH_herm.isLeast_range_eigenvalues_minEigenvalue.1
  exact ⟨htr1H, htrH ▸ Finset.sum_nonneg fun j _ ↦ (hlam01 j).1, h1H_nn,
    by linarith only [htr1H, h1H_nn], hβ_le, lam, hlam01, htrH, htr1H_sum, htr_prod, j₀,
    (Classical.choose_spec hH_herm.isLeast_range_eigenvalues_minEigenvalue.1).trans hsv_eq_min,
    fun j ↦ hsv_eq_min ▸ hH_herm.minEigenvalue_le_eigenvalues j⟩

private lemma symPhi_phaseI_prod_ge {rB r : ℕ} {Φ : Matrix (Fin rB) (Fin r) ℝ}
    (hsf : SymPhiSpec Φ) (htr : (Φ * Φᵀ).trace ≤ 1 / 2) :
    (1 / 2 : ℝ) * (Φ * Φᵀ).trace ≤ ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace := by
  rw [hsf.tr_prod_eq, hsf.tr_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := (Finset.single_le_sum (fun k _ ↦ (hsf.lam_mem k).1) (Finset.mem_univ j)).trans
    (hsf.tr_eq ▸ htr)
  exact mul_le_mul_of_nonneg_right (by linarith only [hj]) (hsf.lam_mem j).1

private lemma symPhi_phaseIII_prod_ge {rB r : ℕ} {Φ : Matrix (Fin rB) (Fin r) ℝ}
    (hsf : SymPhiSpec Φ) (h1tr : (1 - Φ * Φᵀ).trace ≤ 1 / 2) :
    1 / 2 ≤ Φ.singularValue (rB - 1) ^ 2 ∧
      (1 / 2 : ℝ) * (1 - Φ * Φᵀ).trace ≤ ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace := by
  have hlam_ge : ∀ j, 1 / 2 ≤ hsf.lam j := fun j ↦ by
    have h1j := (Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (hsf.lam_mem k).2)
      (Finset.mem_univ j)).trans (hsf.tr_sub_eq ▸ h1tr)
    linarith only [h1j]
  refine ⟨hsf.lam_j₀ ▸ hlam_ge hsf.j₀, ?_⟩
  rw [hsf.tr_prod_eq, hsf.tr_sub_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hlam_ge j) (sub_nonneg.mpr (hsf.lam_mem j).2)

private lemma exp_growth_exit_phaseI {x : ℕ → ℝ} {g : ℝ} (hx0 : 0 < x 0) (hg0 : 0 < g)
    (hg1 : g ≤ 1) (hstep : ∀ t, x t ≤ 1 / 2 → (1 + g) * x t ≤ x (t + 1)) {N : ℕ}
    (hN : Real.log (1 / (2 * x 0)) < (N : ℝ) * (g / 2)) : ∃ t ≤ N, 1 / 2 < x t := by
  by_contra hnone; push Not at hnone
  have hgrow : ∀ k ≤ N, Real.exp ((k : ℝ) * (g / 2)) * x 0 ≤ x k := fun k hk ↦ by
    induction k with
    | zero => simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, one_mul, le_rfl]
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      exact (show Real.exp (((k + 1 : ℕ) : ℝ) * (g / 2)) * x 0 =
          Real.exp (g / 2) * (Real.exp ((k : ℝ) * (g / 2)) * x 0) by
          push_cast; rw [add_mul, one_mul, Real.exp_add]; ring).trans_le
        ((mul_le_mul (real_exp_half_le_one_add hg0.le hg1) (ih hk_le)
          (mul_nonneg (Real.exp_pos _).le hx0.le) (by linarith only [hg0])).trans
          (hstep k (hnone k hk_le)))
  have hgt : 1 / 2 < Real.exp ((N : ℝ) * (g / 2)) * x 0 := by
    rw [← div_lt_iff₀ hx0, div_div, ← Real.log_lt_iff_lt_exp (by positivity)]; exact hN
  linarith only [hgrow N le_rfl, hnone N le_rfl, hgt]

private lemma linear_ascent_exit_phaseII {x : ℕ → ℝ} {B Δ : ℝ} (hB : ∀ t, x t ≤ B)
    (hΔ : 0 < Δ) (hstep : ∀ t, 1 / 2 < x t → x t < B - 1 / 2 → x t + Δ ≤ x (t + 1))
    {t₁ : ℕ} (ht₁ : 1 / 2 < x t₁) {N : ℕ} (hN : B ≤ (N : ℝ) * Δ) :
    ∃ t, t₁ ≤ t ∧ t ≤ t₁ + N ∧ B - 1 / 2 ≤ x t := by
  by_contra hnone; push Not at hnone
  have hgrow : ∀ k ≤ N, x t₁ + (k : ℝ) * Δ ≤ x (t₁ + k) := fun k hk ↦ by
    induction k with
    | zero => simp only [CharP.cast_eq_zero, zero_mul, add_zero, le_rfl]
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      exact (show x t₁ + ((k + 1 : ℕ) : ℝ) * Δ = (x t₁ + (k : ℝ) * Δ) + Δ by
        push_cast; ring).trans_le ((add_le_add ih' le_rfl).trans (hstep (t₁ + k)
          (by linarith only [ht₁, ih', mul_nonneg (Nat.cast_nonneg k) hΔ.le])
          (hnone (t₁ + k) (by omega) (by omega))))
  linarith only [hgrow N le_rfl, hB (t₁ + N), ht₁, hN]

private lemma exp_decay_phaseIII {y : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {t₂ : ℕ} (hy₂0 : 0 ≤ y t₂) (hy₂_half : y t₂ ≤ 1 / 2)
    (hstep : ∀ t, t₂ ≤ t → 0 ≤ y t → y t ≤ 1 / 2 → y (t + 1) ≤ (1 - c) * y t ∧ 0 ≤ y (t + 1)) :
    ∀ k : ℕ, 0 ≤ y (t₂ + k) ∧ y (t₂ + k) ≤ Real.exp (-(k : ℝ) * c) * (1 / 2) := by
  have hinv : ∀ k : ℕ, 0 ≤ y (t₂ + k) ∧ y (t₂ + k) ≤ (1 - c) ^ k * (1 / 2) := fun k ↦ by
    induction k with
    | zero => rw [Nat.add_zero, pow_zero, one_mul]; exact ⟨hy₂0, hy₂_half⟩
    | succ k ih =>
      have hs := hstep (t₂ + k) (Nat.le_add_right t₂ k) ih.1 (ih.2.trans <|
        mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by linarith) (by linarith)))
      exact ⟨hs.2, hs.1.trans ((mul_le_mul_of_nonneg_left ih.2 (by linarith)).trans_eq
        (by rw [pow_succ']; ring))⟩
  intro k; exact ⟨(hinv k).1, (hinv k).2.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg c) k).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)) (by norm_num))⟩

private def symRho (m rB r : ℕ) : ℝ := min ((m : ℝ)⁻¹) (((r : ℝ) - rB) ^ 2 / ((m : ℝ) * r))

private def symEta (m rB r : ℕ) (κ : ℝ) : ℝ :=
  (1 / 2 ^ 28 : ℝ) * symRho m rB r * ((r : ℝ) - rB) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)

private lemma symEta_le_half {m rB r : ℕ} (hrB : 1 ≤ rB) (hrBr : rB < r) (hrm : r ≤ m)
    {κ : ℝ} (hκ : 1 ≤ κ) :
    0 < symRho m rB r ∧ symRho m rB r ≤ (m : ℝ)⁻¹ ∧ symRho m rB r ≤ 1 / 2 ∧
      symRho m rB r ≤ 1 ∧ 0 < symEta m rB r κ ∧ symEta m rB r κ ≤ 1 / 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hm_pos : (0 : ℝ) < m := by linarith only [hm2]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hgap1 : (1 : ℝ) ≤ (r : ℝ) - rB := by
    linarith only [show (rB : ℝ) + 1 ≤ r by exact_mod_cast hrBr]
  have hρ_pos : 0 < symRho m rB r :=
    lt_min (inv_pos.mpr hm_pos) (div_pos (sq_pos_of_pos (by linarith)) (mul_pos hm_pos hr_pos))
  have hρ_half : symRho m rB r ≤ 1 / 2 := (min_le_left _ _).trans
    (by rw [← one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hm2)
  have hρ1 : symRho m rB r ≤ 1 := hρ_half.trans (by norm_num)
  have hsq : ((r : ℝ) - rB) ^ 2 ≤ (r : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [show (0 : ℝ) ≤ rB by positivity]) 2
  refine ⟨hρ_pos, min_le_left _ _, hρ_half, hρ1, div_pos (by positivity) (by positivity),
    (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [mul_le_mul hρ1 hsq (sq_nonneg _) zero_le_one, sq_nonneg ((r : ℝ) - rB),
    hρ_pos, show 2 ≤ κ ^ 2 * m by nlinarith only [hm2, one_le_pow₀ (n := 2) hκ],
    sq_nonneg (r : ℝ)]

private lemma symPhi_three_phase_steps {m rB r : ℕ} (hrB : 1 ≤ rB) (hrBr : rB < r) (hrm : r ≤ m)
    (h2rB : 2 * rB ≤ m) {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ}
    {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) {κ : ℝ} (hκ : 1 ≤ κ)
    (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
    {s : SymRGDState (Fin m) (Fin r)} (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hsv : ((r : ℝ) - rB) ^ 2 / (5184 * (m : ℝ) * r) ≤ (symPhi U s).singularValue (rB - 1) ^ 2) :
    let ρ := symRho m rB r; let η := symEta m rB r κ
    let Φ := symPhi U s; let Φ' := symPhi U (symRGDStep B η 1 s)
    ((Φ * Φᵀ).trace ≤ 1 / 2 →
      (1 + η * (((r : ℝ) - rB) ^ 2 / (6912 * κ ^ 2 * m * r)) / 2) * (Φ * Φᵀ).trace ≤
        (Φ' * Φ'ᵀ).trace) ∧
    ((Φ * Φᵀ).trace < (rB : ℝ) - 1 / 2 →
      (Φ * Φᵀ).trace + (1 / (2 ^ 28 * 71663616 : ℝ)) *
        (ρ ^ 2 * ((r : ℝ) - rB) ^ 4 / ((r : ℝ) ^ 3 * κ ^ 4 * m ^ 2)) ≤ (Φ' * Φ'ᵀ).trace) ∧
    ((1 - Φ * Φᵀ).trace ≤ 1 / 2 →
      (1 - Φ' * Φ'ᵀ).trace ≤ (1 - (3 / 8 : ℝ) * η / κ ^ 2) * (1 - Φ * Φᵀ).trace) := by
  intro ρ η Φ Φ'
  have hη_def : η = (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rB) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m) := rfl
  obtain ⟨hρ_pos, hρ_m, -, hρ1, hη_pos, hη_half⟩ := symEta_le_half hrB hrBr hrm hκ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hrB1 : (1 : ℝ) ≤ rB := by exact_mod_cast hrB
  have hrB_pos : (0 : ℝ) < rB := by positivity
  have hsub := symPhi_trace_step_sub_ge hrB hB hU (lt_of_lt_of_le zero_lt_one hκ) hσ_lo hσ_hi
    hη_pos.le (lt_of_le_of_lt hη_half (by norm_num)) hs; dsimp only at hsub
  have hsf := symPhi_spectral_spec hrB hU hs
  have hβ := (one_sub_symPhi_mul_transpose_mem_Icc hU hs).2.2.2.2.2
  have h1m_34 : (3 / 4 : ℝ) ≤ 1 - η ^ 2 * (1 - Φ * Φᵀ).singularValue 0 := by
    nlinarith only [hη_pos, hη_half, hβ.1, hβ.2]
  have hsq : ((r : ℝ) - rB) ^ 2 ≤ (r : ℝ) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hrBr.le)) (by linarith only [hrB1]) 2
  refine ⟨fun hx_le ↦ ?_, fun hx_lt ↦ ?_, fun hy_le ↦ ?_⟩
  · let g : ℝ := ((r : ℝ) - rB) ^ 2 / (6912 * κ ^ 2 * m * r)
    have hpos := mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsv (by positivity : 0 ≤ 2 * η)) (sq_nonneg κ)) h1m_34
      (by norm_num) (by positivity)) (symPhi_phaseI_prod_ge hsf hx_le)
      (mul_nonneg (by norm_num) hsf.tr_nonneg) (by positivity)
    have hα₁ : η ≤ g / 2 := by
      have hrr : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
        nlinarith only [show (1 : ℝ) ≤ r by exact_mod_cast hrB.trans hrBr.le]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right
        (by nlinarith only [hρ_pos, hρ1] : (1 / 2 ^ 28 : ℝ) * ρ * (6912 * 2) ≤ 1)
        (by positivity : 0 ≤ ((r : ℝ) - rB) ^ 2 * κ ^ 2 * m)) hrr hr_pos.le (by positivity)
      rw [show g / 2 = ((r : ℝ) - rB) ^ 2 / (6912 * κ ^ 2 * m * r * 2) by dsimp only [g]; ring,
        hη_def, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rB) ^ 2 * (6912 * κ ^ 2 * m * r * 2)
          = (1 / 2 ^ 28 * ρ * (6912 * 2)) * (((r : ℝ) - rB) ^ 2 * κ ^ 2 * m) * r := by ring
        _ ≤ 1 * (((r : ℝ) - rB) ^ 2 * κ ^ 2 * m) * r ^ 2 := h2
        _ = ((r : ℝ) - rB) ^ 2 * (r ^ 2 * κ ^ 2 * m) := by ring
    have hη_sq : η ^ 2 * (1 - Φ * Φᵀ).singularValue 0 * (Φ * Φᵀ).trace ≤
        η * (g / 2) * (Φ * Φᵀ).trace :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hη_pos, hβ.2, hα₁]) hsf.tr_nonneg
    have hcoef : η * g * (Φ * Φᵀ).trace = (2 * η * (((r : ℝ) - rB) ^ 2 /
        (5184 * (m : ℝ) * r)) / κ ^ 2 * (3 / 4)) * ((1 / 2 : ℝ) * (Φ * Φᵀ).trace) := by
      dsimp only [g]; ring
    have hlin : (1 + η * g / 2) * (Φ * Φᵀ).trace =
        (Φ * Φᵀ).trace + η * g * (Φ * Φᵀ).trace - η * (g / 2) * (Φ * Φᵀ).trace := by ring
    dsimp only [η, Φ, Φ'] at hsub hpos hη_sq hcoef hlin ⊢
    linarith only [hsub, hpos, hη_sq, hcoef, hlin]
  · let Δ := (1 / (2 ^ 28 * 71663616 : ℝ)) *
      (ρ ^ 2 * ((r : ℝ) - rB) ^ 4 / ((r : ℝ) ^ 3 * κ ^ 4 * m ^ 2))
    let a := ((r : ℝ) - rB) ^ 2 / (5184 * (m : ℝ) * r); let b := 1 - 1 / (m : ℝ)
    have hx_le_sv : (rB : ℝ) * Φ.singularValue (rB - 1) ^ 2 ≤ (Φ * Φᵀ).trace := by
      rw [hsf.tr_eq, show (rB : ℝ) * Φ.singularValue (rB - 1) ^ 2 =
        ∑ _ : Fin rB, Φ.singularValue (rB - 1) ^ 2 by simp]
      exact Finset.sum_le_sum fun j _ ↦ hsf.sv_le_lam j
    have hsv_le_b : Φ.singularValue (rB - 1) ^ 2 ≤ b := by
      have h1 : Φ.singularValue (rB - 1) ^ 2 ≤ ((rB : ℝ) - 1 / 2) / rB :=
        (le_div_iff₀' hrB_pos).mpr (by linarith only [hx_lt, hx_le_sv])
      have h2 : ((rB : ℝ) - 1 / 2) / rB = 1 - 1 / (2 * (rB : ℝ)) := by field_simp [hrB_pos.ne']
      have h3 : 1 / (m : ℝ) ≤ 1 / (2 * (rB : ℝ)) := div_le_div_of_nonneg_left zero_le_one
        (by positivity : (0 : ℝ) < 2 * rB) (by exact_mod_cast h2rB : (2 * rB : ℝ) ≤ m)
      dsimp only [b]; linarith only [h1, h2, h3]
    have hprod_lb : ρ / 10368 ≤ ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace := by
      have ha_half : a ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr
        (by nlinarith only [hsq, show (r : ℝ) ≤ m by exact_mod_cast hrm, hr_pos, hm_pos])
      have ha_ge : ρ / 5184 ≤ a := by
        dsimp only [a]; rw [show ((r : ℝ) - rB) ^ 2 / (5184 * (m : ℝ) * r) =
          (((r : ℝ) - rB) ^ 2 / ((m : ℝ) * r)) / 5184 by ring]
        exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      have h1 : ρ / 10368 ≤ a * (1 - a) := by nlinarith only [ha_ge, ha_half, hρ_pos]
      have h2 : ρ / 10368 ≤ b * (1 - b) := by
        have h1m : 1 / (m : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one
          (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ m)
        dsimp only [b]
        nlinarith only [h1m, show ρ ≤ 1 - (1 - 1 / (m : ℝ)) by simpa [one_div] using hρ_m, hρ_pos]
      have hsingle := Finset.single_le_sum (fun j _ ↦ mul_nonneg (sub_nonneg.mpr
        (hsf.lam_mem j).2) (hsf.lam_mem j).1) (Finset.mem_univ hsf.j₀)
      rw [← hsf.tr_prod_eq, hsf.lam_j₀, mul_comm] at hsingle; dsimp only [Φ] at hsv_le_b hsingle
      linarith only [le_min h1 h2, concave_mul_one_sub_ge hsv hsv_le_b, hsingle]
    have hpos_term : 2 * Δ ≤ 2 * η * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 *
        (1 - η ^ 2 * (1 - Φ * Φᵀ).singularValue 0) * ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace := by
      rw [show 2 * Δ = 2 * η * a / κ ^ 2 * (3 / 4) * (ρ / 10368) by
        dsimp only [Δ, a]; rw [hη_def]; ring]
      exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsv
        (by positivity : 0 ≤ 2 * η)) (sq_nonneg κ)) h1m_34 (by norm_num) (by positivity))
        hprod_lb (by positivity) (by positivity)
    have hneg_term : η ^ 2 * (1 - Φ * Φᵀ).singularValue 0 * (Φ * Φᵀ).trace ≤ Δ := by
      have hβx : η ^ 2 * (1 - Φ * Φᵀ).singularValue 0 * (Φ * Φᵀ).trace ≤ η * (η * r) := by
        nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_left hβ.2 (sq_nonneg η))
          (hsf.tr_le.trans (show (rB : ℝ) ≤ r by exact_mod_cast hrBr.le)) hsf.tr_nonneg
          (by positivity)]
      have hηr : η * r ≤ (1 / 71663616 : ℝ) * (ρ * ((r : ℝ) - rB) ^ 2 / (κ ^ 2 * m * r)) :=
        (show η * r = (1 / 2 ^ 28 : ℝ) * (ρ * ((r : ℝ) - rB) ^ 2 / (κ ^ 2 * m * r)) by
          rw [hη_def]; field_simp [hr_pos.ne']).symm ▸
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact hβx.trans ((mul_le_mul_of_nonneg_left hηr hη_pos.le).trans_eq
        (by dsimp only [Δ]; rw [show symEta m rB r κ = η from rfl, hη_def]; ring))
    dsimp only [Δ, ρ, η, Φ, Φ'] at hsub hpos_term hneg_term ⊢
    linarith only [hsub, hpos_term, hneg_term]
  · have hs' : (symRGDStep B η 1 s).X ∈ stiefelMatrixSet (Fin m) (Fin r) := by
      rw [symRGDStep_def]
      exact polarRetractStep_mem_stiefelMatrixSet η hs (symG_mem_stiefelTangentSubspace B hs)
    have hsf' := symPhi_spectral_spec hrB hU hs'
    obtain ⟨hsv_half, hprod_lb⟩ := symPhi_phaseIII_prod_ge hsf hy_le
    let y := (1 - Φ * Φᵀ).trace
    have h1m_78 : (7 / 8 : ℝ) ≤ 1 - η ^ 2 * (1 - Φ * Φᵀ).singularValue 0 := by
      nlinarith only [hη_pos, hη_half, hβ.1, hsf.sv_sub_le.trans hy_le]
    have hpos_term : (7 / 16 : ℝ) * η / κ ^ 2 * y ≤
        2 * η * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 *
          (1 - η ^ 2 * (1 - Φ * Φᵀ).singularValue 0) * ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace := by
      rw [show (7 / 16 : ℝ) * η / κ ^ 2 * y =
        (2 * η * (1 / 2 : ℝ) / κ ^ 2 * (7 / 8 : ℝ)) * ((1 / 2 : ℝ) * y) by ring]
      exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        hsv_half (by positivity : 0 ≤ 2 * η)) (sq_nonneg κ)) h1m_78 (by norm_num) (by positivity))
        hprod_lb (mul_nonneg (by norm_num) hsf.tr_sub_nonneg) (by positivity)
    have hη_rB : η * (rB : ℝ) ≤ (1 / 16 : ℝ) / κ ^ 2 := by
      have hq1 : ((r : ℝ) - rB) ^ 2 / (r : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq
      have hq2 : (rB : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hrBr.le.trans hrm)
      have hprod1 : ρ * (((r : ℝ) - rB) ^ 2 / (r : ℝ) ^ 2 * ((rB : ℝ) / m)) ≤ 1 :=
        (mul_le_of_le_one_right hρ_pos.le
          ((mul_le_of_le_one_right (by positivity) hq2).trans hq1)).trans hρ1
      rw [show η * (rB : ℝ) = (1 / 2 ^ 28 : ℝ) * (ρ * (((r : ℝ) - rB) ^ 2 / (r : ℝ) ^ 2 *
        ((rB : ℝ) / m))) / κ ^ 2 by rw [hη_def]; ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [hprod1, hρ_pos]) (sq_nonneg κ)
    have hneg_term : η ^ 2 * (1 - Φ * Φᵀ).singularValue 0 * (Φ * Φᵀ).trace ≤
        (1 / 16 : ℝ) * η / κ ^ 2 * y :=
      ((mul_le_mul (mul_le_mul_of_nonneg_left hsf.sv_sub_le (sq_nonneg η)) hsf.tr_le
          hsf.tr_nonneg (mul_nonneg (sq_nonneg η) (show 0 ≤ y from hsf.tr_sub_nonneg))).trans_eq
        (by ring : η ^ 2 * y * rB = η * y * (η * rB))).trans
        ((mul_le_mul_of_nonneg_left hη_rB (mul_nonneg (show 0 ≤ η from hη_pos.le)
          (show 0 ≤ y from hsf.tr_sub_nonneg))).trans_eq (by ring))
    have hy_diff : (1 - Φ' * Φ'ᵀ).trace - y = -((Φ' * Φ'ᵀ).trace - (Φ * Φᵀ).trace) := by
      dsimp only [y]; rw [hsf'.tr_sub, hsf.tr_sub]; ring
    have hlin : (1 - (3 / 8 : ℝ) * η / κ ^ 2) * y =
        y - ((7 / 16 : ℝ) * η / κ ^ 2 * y - (1 / 16 : ℝ) * η / κ ^ 2 * y) := by ring
    dsimp only [η, Φ, Φ', y] at hsub hpos_term hneg_term hy_diff hlin ⊢
    linarith only [hsub, hpos_term, hneg_term, hy_diff, hlin]

/-! ### 2. Three-Phase Alignment Convergence (`proofs-symmetric-mf.tex:174-239`) -/

/-- **Three-Phase Alignment Convergence (half-`ε` form)**: for `1 ≤ rB < r ≤ m`, `2 * rB ≤ m`,
`1 ≤ κ`, `B = U * diagonal σ * Uᵀ` (`U ∈ st(m, rB)`, `κ⁻¹ ≤ σ i ≤ 1`), `0 < ε ≤ 1`,
`s₀.X ∈ st(m, r)`, and `(r - rB) / √(5184 * m * r) ≤ σ_{rB - 1}(Φ₀)`, choosing
`η = (1 / 2 ^ 28) * ρ * (r - rB)^2 / (r^2 * κ^2 * m)` yields
`tr(1 - Φ_T * Φ_Tᵀ) ≤ ε / 2` for all `T ≥ C₁ * T_phase + C₂ * T_step * log(1 / ε)`. -/
theorem symPhi_one_sub_trace_le_half_of_init {m rB r : ℕ} (hrB : 1 ≤ rB) (hrBr : rB < r)
    (hrm : r ≤ m) (h2rB : 2 * rB ≤ m) {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) {κ : ℝ} (hκ : 1 ≤ κ)
    (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s₀ : SymRGDState (Fin m) (Fin r)} (hs₀ : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hinit : ((r : ℝ) - rB) / Real.sqrt (5184 * (m : ℝ) * r) ≤
      (symPhi U s₀).singularValue (rB - 1)) :
    let ρ : ℝ := min ((m : ℝ)⁻¹) (((r : ℝ) - rB) ^ 2 / ((m : ℝ) * r))
    let η : ℝ := (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rB) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    ∀ T : ℕ,
      (72000000 * 2 ^ 28 : ℝ) *
          ((rB : ℝ) * r ^ 3 * κ ^ 4 * m ^ 2 / (ρ ^ 2 * ((r : ℝ) - rB) ^ 4)) +
        (2 ^ 30 : ℝ) * ((m : ℝ) * r ^ 2 * κ ^ 4 / (ρ * ((r : ℝ) - rB) ^ 2) * Real.log (1 / ε)) ≤
          T →
      let ΦT := symPhi U (symRGDIter B η 1 s₀ T)
      ((1 : Matrix (Fin rB) (Fin rB) ℝ) - ΦT * ΦTᵀ).trace ≤ ε / 2 := by
  intro ρ η; have hρ_eq : ρ = symRho m rB r := rfl; have hη_eq : η = symEta m rB r κ := rfl
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hrB1 : (1 : ℝ) ≤ rB := by exact_mod_cast hrB
  have hrmR : (r : ℝ) ≤ m := by exact_mod_cast hrm
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hgap1 : (1 : ℝ) ≤ (r : ℝ) - rB := by
    linarith only [show (rB : ℝ) + 1 ≤ r by exact_mod_cast hrBr]
  have hgap_pos : 0 < (r : ℝ) - rB := by linarith only [hgap1]
  obtain ⟨hρ_pos, hρ_le_m, -, hρ_one, hη_pos, hη_half⟩ := symEta_le_half hrB hrBr hrm hκ
  have hs_st := symRGDIter_mem_stiefel B η 1 hs₀
  let a : ℝ := ((r : ℝ) - rB) ^ 2 / (5184 * (m : ℝ) * r)
  have h0_sq : a ≤ (symPhi U s₀).singularValue (rB - 1) ^ 2 :=
    (show (((r : ℝ) - rB) / Real.sqrt (5184 * (m : ℝ) * r)) ^ 2 = a by
      rw [div_pow, Real.sq_sqrt (by positivity)]) ▸ pow_le_pow_left₀ (by positivity) hinit 2
  have hsv_ge_a : ∀ t, a ≤ (symPhi U (symRGDIter B η 1 s₀ t)).singularValue (rB - 1) ^ 2 :=
    fun t ↦ h0_sq.trans (symPhi_iter_singularValue_sq_ge_init hrB hB hU
      (fun i ↦ (inv_pos.mpr hκ_pos).le.trans (hσ_lo i)) hσ_hi (hη_eq ▸ hη_pos.le)
      (lt_of_le_of_lt (hη_eq ▸ hη_half) (by norm_num)) hs₀ t)
  have hsteps := fun t ↦ symPhi_three_phase_steps hrB hrBr hrm h2rB hB hU hκ hσ_lo hσ_hi
    (hs_st t) (hsv_ge_a t)
  let x : ℕ → ℝ := fun t ↦
    (symPhi U (symRGDIter B η 1 s₀ t) * (symPhi U (symRGDIter B η 1 s₀ t))ᵀ).trace
  have hx0_ge : 1 / (5184 * (m : ℝ) ^ 2) ≤ x 0 := by
    have hsf0 := symPhi_spectral_spec hrB hU (hs_st 0)
    have hax : a ≤ x 0 := (hsv_ge_a 0).trans (hsf0.lam_j₀ ▸ (Finset.single_le_sum
      (fun j _ ↦ (hsf0.lam_mem j).1) (Finset.mem_univ hsf0.j₀)).trans_eq hsf0.tr_eq.symm)
    refine le_trans ?_ hax; dsimp only [a]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul (by nlinarith only [hgap1]) (by nlinarith only [hrmR, hm_pos])
      (by positivity) (by positivity)
  let T_phase : ℝ := (rB : ℝ) * r ^ 3 * κ ^ 4 * m ^ 2 / (symRho m rB r ^ 2 * ((r : ℝ) - rB) ^ 4)
  let T_step : ℝ := (m : ℝ) * r ^ 2 * κ ^ 4 / (symRho m rB r * ((r : ℝ) - rB) ^ 2)
  have hT_step_pos : 0 < T_step := div_pos (by positivity) (mul_pos hρ_pos (pow_pos hgap_pos 2))
  have hone_le_T_phase : 1 ≤ T_phase := by
    rw [one_le_div (mul_pos (sq_pos_of_pos hρ_pos) (pow_pos hgap_pos 4))]
    have hnum := mul_le_mul (mul_le_mul_of_nonneg_right hrB1 (pow_nonneg hr_pos.le 3))
      ((show (r : ℝ) ≤ m by exact_mod_cast hrm).trans (le_mul_of_one_le_right hm_pos.le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 4) hκ)
          (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m)))) hr_pos.le (by positivity)
    have hden := mul_le_mul (pow_le_one₀ (n := 2) hρ_pos.le hρ_one) (pow_le_pow_left₀ hgap_pos.le
      (show (r : ℝ) - rB ≤ r by linarith only [hrB1]) 4) (pow_nonneg hgap_pos.le 4) zero_le_one
    nlinarith only [hnum, hden]
  let g₁ : ℝ := symEta m rB r κ * (((r : ℝ) - rB) ^ 2 / (6912 * κ ^ 2 * m * r)) / 2
  have hg₁_le_one : g₁ ≤ 1 := by
    have hrmr : (r : ℝ) ^ 2 ≤ m * r := by nlinarith only [hrmR, hr_pos]
    have hden : ((r : ℝ) - rB) ^ 2 ≤ 6912 * κ ^ 2 * m * r := (pow_le_pow_left₀ hgap_pos.le
      (show (r : ℝ) - rB ≤ r by linarith only [hrB1]) 2).trans (hrmr.trans (by
        nlinarith only [one_le_pow₀ (n := 2) hκ, mul_pos hm_pos hr_pos]))
    have hmul := mul_le_mul hη_half ((div_le_one (by positivity)).mpr hden) (by positivity)
      (by norm_num)
    dsimp only [g₁]; linarith only [hmul]
  let N₁_real : ℝ := (32 * 2 ^ 28 * 6912 : ℝ) * T_phase; let N₁ : ℕ := Nat.ceil N₁_real
  have hx0_pos : 0 < x 0 := lt_of_lt_of_le (by positivity) hx0_ge
  have hN₁_cond : Real.log (1 / (2 * x 0)) < (N₁ : ℝ) * (g₁ / 2) := by
    have hx0_inv : 1 / (2 * x 0) ≤ 10368 * (m : ℝ) ^ 2 := by
      rw [div_le_iff₀ (mul_pos zero_lt_two hx0_pos)]
      have h1 := mul_le_mul_of_nonneg_left hx0_ge (by positivity : (0 : ℝ) ≤ 2 * (10368 * m ^ 2))
      rw [show 2 * (10368 * (m : ℝ) ^ 2) * (1 / (5184 * (m : ℝ) ^ 2)) = 4 by
        field_simp [hm_pos.ne']; norm_num] at h1; linarith only [h1]
    have h8 : 8 * (m : ℝ) ≤ N₁_real * (g₁ / 2) := by
      have hmul : N₁_real * (g₁ / 2) = 8 * (rB : ℝ) / symRho m rB r := by
        dsimp only [N₁_real, T_phase, g₁, symEta]
        field_simp [hρ_pos.ne', hgap_pos.ne', hr_pos.ne', hκ_pos.ne', hm_pos.ne']; ring
      rw [hmul, div_eq_mul_inv]
      nlinarith only [(le_inv_comm₀ hρ_pos hm_pos).mp hρ_le_m, hrB1, inv_pos.mpr hρ_pos]
    exact ((Real.log_le_log (by positivity) hx0_inv).trans_lt
      (phaseI_log_bound (by omega))).trans_le
      (h8.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil N₁_real) (by positivity)))
  obtain ⟨t₁, ht₁_le, ht₁_half⟩ := exp_growth_exit_phaseI hx0_pos (by positivity) hg₁_le_one
    (fun t ht ↦ by simpa only [x, symRGDIter_succ, hη_eq] using (hsteps t).1 ht) hN₁_cond
  let Δ : ℝ := (1 / (2 ^ 28 * 71663616 : ℝ)) * (symRho m rB r ^ 2 * ((r : ℝ) - rB) ^ 4 /
    ((r : ℝ) ^ 3 * κ ^ 4 * m ^ 2))
  let N₂_real : ℝ := (2 ^ 28 * 71663616 : ℝ) * T_phase; let N₂ : ℕ := Nat.ceil N₂_real
  have hN₂_cond : (rB : ℝ) ≤ (N₂ : ℝ) * Δ := (show (rB : ℝ) = N₂_real * Δ by
    dsimp only [N₂_real, T_phase, Δ]
    field_simp [hρ_pos.ne', hgap_pos.ne', hr_pos.ne', hκ_pos.ne', hm_pos.ne']).symm ▸
      mul_le_mul_of_nonneg_right (Nat.le_ceil N₂_real) (by positivity)
  obtain ⟨t₂, _, ht₂_le, hx₂_ge⟩ := linear_ascent_exit_phaseII
    (fun t ↦ (symPhi_spectral_spec hrB hU (hs_st t)).tr_le) (by positivity : 0 < Δ)
    (fun t _ hx_lt ↦ by simpa only [x, symRGDIter_succ, hη_eq] using (hsteps t).2.1 hx_lt)
    ht₁_half hN₂_cond
  let c₃ : ℝ := (3 / 8 : ℝ) * symEta m rB r κ / κ ^ 2
  have hc₃_le_one : c₃ ≤ 1 := by
    dsimp only [c₃]; rw [div_le_one (by positivity)]; nlinarith only [hη_pos, hη_half, hκ]
  let y : ℕ → ℝ := fun t ↦
    (1 - symPhi U (symRGDIter B η 1 s₀ t) * (symPhi U (symRGDIter B η 1 s₀ t))ᵀ).trace
  have hdecay := exp_decay_phaseIII (y := y) (by positivity : 0 ≤ c₃) hc₃_le_one
    (symPhi_spectral_spec hrB hU (hs_st t₂)).tr_sub_nonneg
    (by dsimp only [y]; linarith only [hx₂_ge, (symPhi_spectral_spec hrB hU (hs_st t₂)).tr_sub])
    (fun t _ _ hy_le ↦ by
      have h := (hsteps t).2.2 (by simpa only [y] using hy_le)
      exact ⟨by simpa only [y, c₃, symRGDIter_succ, hη_eq] using h,
        (symPhi_spectral_spec hrB hU (hs_st (t + 1))).tr_sub_nonneg⟩)
  let N₃_real : ℝ := (8 / 3 * 2 ^ 28 : ℝ) * T_step * Real.log (1 / ε)
  let N₃ : ℕ := Nat.ceil N₃_real; intro T hT_ge
  have hsum_le_T : N₁ + N₂ + N₃ ≤ T := by
    have hlog0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
    have hC₁ : N₁_real + N₂_real + 3 ≤ (72000000 * 2 ^ 28 : ℝ) * T_phase := by
      dsimp only [N₁_real, N₂_real]; nlinarith only [hone_le_T_phase]
    have hC₂ : N₃_real ≤ (2 ^ 30 : ℝ) * (T_step * Real.log (1 / ε)) := by
      dsimp only [N₃_real]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hT_step_pos.le hlog0)
    have hN₁ : (N₁ : ℝ) ≤ N₁_real + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ N₁_real)).le
    have hN₂ : (N₂ : ℝ) ≤ N₂_real + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ N₂_real)).le
    have hN₃ : (N₃ : ℝ) ≤ N₃_real + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by positivity) hlog0 : 0 ≤ N₃_real)).le
    rw [hρ_eq] at hT_ge
    exact_mod_cast (by linarith only [hN₁, hN₂, hN₃] : (N₁ : ℝ) + N₂ + N₃ ≤
      N₁_real + N₂_real + 3 + N₃_real).trans ((add_le_add hC₁ hC₂).trans hT_ge)
  let k : ℕ := T - t₂; have hdecay_k := (hdecay k).2; rw [show t₂ + k = T by omega] at hdecay_k
  have hexp_le : Real.exp (-(k : ℝ) * c₃) ≤ ε := by
    rw [← Real.exp_log hε0, Real.exp_le_exp, ← neg_neg (Real.log ε), ← Real.log_inv,
      ← one_div, neg_mul, neg_le_neg_iff]
    have heq : Real.log (1 / ε) = N₃_real * c₃ := by
      dsimp only [N₃_real, c₃, symEta, T_step]
      field_simp [hρ_pos.ne', hgap_pos.ne', hr_pos.ne', hκ_pos.ne', hm_pos.ne']
    exact (heq ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil N₃_real) (by positivity : 0 ≤ c₃)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N₃ ≤ k)) (by positivity))
  exact hdecay_k.trans (by linarith only [hexp_le])

/-- **Three-Phase Alignment Convergence (`proofs-symmetric-mf.tex:174-177`)**:
under the hypotheses of `symPhi_one_sub_trace_le_half_of_init`,
`tr(1 - Φ_T * Φ_Tᵀ) ≤ ε` for all `T ≥ C₁ * T_phase + C₂ * T_step * log(1 / ε)`. -/
theorem symPhi_one_sub_trace_le_of_init {m rB r : ℕ} (hrB : 1 ≤ rB) (hrBr : rB < r)
    (hrm : r ≤ m) (h2rB : 2 * rB ≤ m) {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) {κ : ℝ} (hκ : 1 ≤ κ)
    (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s₀ : SymRGDState (Fin m) (Fin r)} (hs₀ : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hinit : ((r : ℝ) - rB) / Real.sqrt (5184 * (m : ℝ) * r) ≤
      (symPhi U s₀).singularValue (rB - 1)) :
    let ρ : ℝ := min ((m : ℝ)⁻¹) (((r : ℝ) - rB) ^ 2 / ((m : ℝ) * r))
    let η : ℝ := (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rB) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    let C₁ : ℝ := 72000000 * 2 ^ 28; let C₂ : ℝ := 2 ^ 30
    ∀ T : ℕ,
      C₁ * ((rB : ℝ) * r ^ 3 * κ ^ 4 * m ^ 2 / (ρ ^ 2 * ((r : ℝ) - rB) ^ 4)) +
        C₂ * ((m : ℝ) * r ^ 2 * κ ^ 4 / (ρ * ((r : ℝ) - rB) ^ 2) * Real.log (1 / ε)) ≤ T →
      let ΦT := symPhi U (symRGDIter B η 1 s₀ T)
      ((1 : Matrix (Fin rB) (Fin rB) ℝ) - ΦT * ΦTᵀ).trace ≤ ε := fun T hT ↦
  (symPhi_one_sub_trace_le_half_of_init hrB hrBr hrm h2rB hB hU hκ hσ_lo hσ_hi hε0 hε1 hs₀ hinit
    T hT).trans (by linarith only [hε0])

/-- Existential-constants form of the three-phase alignment convergence lemma. -/
theorem symPhi_one_sub_trace_le_exists :
    ∃ c_η : ℝ, 0 < c_η ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {m rB r : ℕ}, 1 ≤ rB → rB < r → r ≤ m → 2 * rB ≤ m →
        ∀ {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ},
          B = U * Matrix.diagonal σ * Uᵀ → U ∈ stiefelMatrixSet (Fin m) (Fin rB) →
          ∀ {κ : ℝ}, 1 ≤ κ → (∀ i, κ⁻¹ ≤ σ i) → (∀ i, σ i ≤ 1) →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∀ {s₀ : SymRGDState (Fin m) (Fin r)}, s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r) →
          ((r : ℝ) - rB) / Real.sqrt (5184 * (m : ℝ) * r) ≤
            (symPhi U s₀).singularValue (rB - 1) →
          let ρ : ℝ := min ((m : ℝ)⁻¹) (((r : ℝ) - rB) ^ 2 / ((m : ℝ) * r))
          let η : ℝ := c_η * ρ * ((r : ℝ) - rB) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
          ∀ T : ℕ,
            C₁ * ((rB : ℝ) * r ^ 3 * κ ^ 4 * m ^ 2 / (ρ ^ 2 * ((r : ℝ) - rB) ^ 4)) +
              C₂ * ((m : ℝ) * r ^ 2 * κ ^ 4 / (ρ * ((r : ℝ) - rB) ^ 2) * Real.log (1 / ε)) ≤ T →
            let ΦT := symPhi U (symRGDIter B η 1 s₀ T)
            ((1 : Matrix (Fin rB) (Fin rB) ℝ) - ΦT * ΦTᵀ).trace ≤ ε := by
  refine ⟨1 / 2 ^ 28, by positivity, 72000000 * 2 ^ 28, by positivity, 2 ^ 30, by positivity, ?_⟩
  intro m rB r hrB hrBr hrm h2rB B U σ hB hU κ hκ hσ_lo hσ_hi ε hε0 hε1 s₀ hs₀ hinit ρ η T hT
  exact symPhi_one_sub_trace_le_of_init hrB hrBr hrm h2rB hB hU hκ hσ_lo hσ_hi hε0 hε1 hs₀
    hinit T hT

/-! ### 3. Symmetric Objective Bound Lemma (`proofs-symmetric-mf.tex:243-245`) -/

/-- **Objective Bound (`proofs-symmetric-mf.tex:243-245`)**: for `B = U * diagonal σ * Uᵀ`
with `U ∈ st(m, rB)`, `0 ≤ σ i ≤ 1`, and `X ∈ st(m, r)`,
`symPolarObj B X (Xᵀ * B * X) ≤ 2 * tr(1 - (Uᵀ * X) * (Uᵀ * X)ᵀ)`. -/
theorem symPolarObj_le_two_mul_one_sub_phi_trace {m rB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i, σ i ≤ 1)
    {X : Matrix (Fin m) (Fin r) ℝ} (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    symPolarObj B X (Xᵀ * B * X) ≤
      2 * ((1 : Matrix (Fin rB) (Fin rB) ℝ) - (Uᵀ * X) * (Uᵀ * X)ᵀ).trace := by
  have hU_orth := mem_stiefelMatrixSet_iff.mp hU; have hX_orth := mem_stiefelMatrixSet_iff.mp hX
  have hUtU := isOrthonormalCols_iff.mp hU_orth; have hXtX := isOrthonormalCols_iff.mp hX_orth
  let P : Matrix (Fin m) (Fin m) ℝ := X * Xᵀ; let Q : Matrix (Fin m) (Fin m) ℝ := 1 - P
  have hQ_symm : Qᵀ = Q := by simp only [Q, P, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  have hQ_idem : Q * Q = Q := by rw [show Q = 1 - X * Xᵀ from rfl, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc X, ← Matrix.mul_assoc Xᵀ,
    hXtX, Matrix.one_mul, sub_sub, add_sub_cancel]
  have hsplit : X * (Xᵀ * B * X) * Xᵀ - B =
      -(Q * U * (Matrix.diagonal σ * Uᵀ * P)) - U * Matrix.diagonal σ * (Q * U)ᵀ := by
    have h1 : X * (Xᵀ * B * X) * Xᵀ - B = (P - 1) * B * P + B * (P - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]
      simp only [P, Matrix.mul_assoc]; abel
    rw [h1, show P - 1 = -Q from by dsimp only [Q]; abel, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_neg, hB, Matrix.transpose_mul, hQ_symm]; simp only [Matrix.mul_assoc]; abel
  have hsn_sig := spectralNorm_diagonal_le_one hσ0 hσ1; have hsn_U := hU_orth.spectralNorm_le_one
  have hK : Matrix.spectralNorm (Matrix.diagonal σ * Uᵀ) ≤ 1 :=
    (Matrix.spectralNorm_mul_le _ _).trans ((mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _)
      hsn_sig).trans (by rw [Matrix.spectralNorm_transpose]; exact hsn_U))
  have hterm1 : ‖Q * U * (Matrix.diagonal σ * Uᵀ * P)‖ ≤ ‖Q * U‖ :=
    (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans (mul_le_of_le_one_right
      (norm_nonneg _) ((Matrix.spectralNorm_mul_le _ _).trans ((mul_le_of_le_one_left
        (Matrix.spectralNorm_nonneg _) hK).trans hX_orth.spectralNorm_mul_transpose_self_le_one)))
  have hterm2 : ‖U * Matrix.diagonal σ * (Q * U)ᵀ‖ ≤ ‖Q * U‖ :=
    (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans (by
      rw [frobenius_norm_transpose]; exact mul_le_of_le_one_left (norm_nonneg _)
        ((Matrix.spectralNorm_mul_le _ _).trans
          ((mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _) hsn_U).trans hsn_sig)))
  have hnorm_le : ‖X * (Xᵀ * B * X) * Xᵀ - B‖ ≤ 2 * ‖Q * U‖ := by
    rw [hsplit, sub_eq_add_neg]; exact (norm_add_le _ _).trans
      (by simp only [norm_neg]; linarith only [hterm1, hterm2])
  have heq : (Q * U)ᵀ * (Q * U) = 1 - (Uᵀ * X) * (Uᵀ * X)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ_symm, hQ_idem]
    simp only [Q, P, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, hUtU, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [symPolarObj_def]; linarith only [(pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq
    (by ring : (2 * ‖Q * U‖) ^ 2 = 4 * ‖Q * U‖ ^ 2),
    (frobenius_norm_sq_eq_trace (Q * U)).trans (congrArg Matrix.trace heq)]

/-- Objective bound corollary from an upper bound `tr(1 - Φ * Φᵀ) ≤ ε`. -/
theorem symPolarObj_le_two_mul_of_one_sub_phi_trace_le {m rB r : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i, σ i ≤ 1) {X : Matrix (Fin m) (Fin r) ℝ}
    (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r)) {ε : ℝ}
    (htr : ((1 : Matrix (Fin rB) (Fin rB) ℝ) - (Uᵀ * X) * (Uᵀ * X)ᵀ).trace ≤ ε) :
    symPolarObj B X (Xᵀ * B * X) ≤ 2 * ε :=
  (symPolarObj_le_two_mul_one_sub_phi_trace hB hU hσ0 hσ1 hX).trans (by linarith only [htr])

/-! ### 4. Main Convergence Theorem (`thm.sym-op`) and Non-Vacuity Witness -/

/-- **Theorem (`thm.sym-op`, deterministic form)**: under the initial alignment condition
`(r - rB) / √(5184 * m * r) ≤ σ_{rB - 1}(Uᵀ * X₀)` and `γ = 1`, symmetric PoLAR RGD satisfies
`symPolarObj B X_T Θ_T ≤ ε` for all `T ≥ C₁ * T_phase + C₂ * T_step * log(1 / ε)`. -/
theorem symRGD_convergence_of_init {m rB r : ℕ} (hrB : 1 ≤ rB) (hrBr : rB < r) (hrm : r ≤ m)
    (h2rB : 2 * rB ≤ m) {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ}
    {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) {κ : ℝ} (hκ : 1 ≤ κ)
    (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s₀ : SymRGDState (Fin m) (Fin r)} (hs₀ : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hinit : ((r : ℝ) - rB) / Real.sqrt (5184 * (m : ℝ) * r) ≤
      (symPhi U s₀).singularValue (rB - 1)) :
    let ρ : ℝ := min ((m : ℝ)⁻¹) (((r : ℝ) - rB) ^ 2 / ((m : ℝ) * r))
    let η : ℝ := (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rB) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    let C₁ : ℝ := 72000000 * 2 ^ 28; let C₂ : ℝ := 2 ^ 30
    ∀ T : ℕ,
      C₁ * ((rB : ℝ) * r ^ 3 * κ ^ 4 * m ^ 2 / (ρ ^ 2 * ((r : ℝ) - rB) ^ 4)) +
        C₂ * ((m : ℝ) * r ^ 2 * κ ^ 4 / (ρ * ((r : ℝ) - rB) ^ 2) * Real.log (1 / ε)) ≤ T →
      let sT := symRGDIter B η 1 s₀ T
      symPolarObj B sT.X (symTheta B 1 sT) ≤ ε := by
  intro ρ η C₁ C₂ T hT sT
  have hσ0 : ∀ i, 0 ≤ σ i := fun i ↦ (inv_pos.mpr (by linarith only [hκ])).le.trans (hσ_lo i)
  have htr := symPhi_one_sub_trace_le_half_of_init hrB hrBr hrm h2rB hB hU hκ hσ_lo hσ_hi hε0
    hε1 hs₀ hinit T hT
  rw [symPhi_def] at htr; rw [symTheta_one]
  exact (symPolarObj_le_two_mul_of_one_sub_phi_trace_le hB hU hσ0 hσ_hi
    (symRGDIter_mem_stiefel B η 1 hs₀ T) htr).trans_eq (by ring)

/-- **Theorem (`thm.sym-op`, Stiefel Haar probability form)**: sampling `X₀` from
`Matrix.stiefelHaarProb m r hrm`, with probability at least
`1 - exp(-m / 2) - (1 / 4) ^ (r - rB + 1) > 0`, Algorithm 3 (`γ = 1`) guarantees
`symPolarObj B X_T Θ_T ≤ ε` for all `T ≥ C₁ * T_phase + C₂ * T_step * log(1 / ε)`. -/
theorem symRGD_global_convergence_stiefelHaarProb {m rB r : ℕ} (hrB : 1 ≤ rB) (hrBr : rB < r)
    (hrm : r ≤ m) (h2rB : 2 * rB ≤ m) {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) {κ : ℝ} (hκ : 1 ≤ κ)
    (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (Θ_prev : Matrix (Fin r) (Fin r) ℝ) :
    let ρ : ℝ := min ((m : ℝ)⁻¹) (((r : ℝ) - rB) ^ 2 / ((m : ℝ) * r))
    let η : ℝ := (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rB) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    let C₁ : ℝ := 72000000 * 2 ^ 28; let C₂ : ℝ := 2 ^ 30
    0 < 1 - Real.exp (-(m : ℝ) / 2) - (1 / 4 : ℝ) ^ (r - rB + 1) ∧
    1 - Real.exp (-(m : ℝ) / 2) - (1 / 4 : ℝ) ^ (r - rB + 1) ≤
      (Matrix.stiefelHaarProb m r hrm).real
        {X₀ : Matrix (Fin m) (Fin r) ℝ |
          X₀ ∈ stiefelMatrixSet (Fin m) (Fin r) ∧
          ∀ T : ℕ,
            C₁ * ((rB : ℝ) * r ^ 3 * κ ^ 4 * m ^ 2 / (ρ ^ 2 * ((r : ℝ) - rB) ^ 4)) +
              C₂ * ((m : ℝ) * r ^ 2 * κ ^ 4 / (ρ * ((r : ℝ) - rB) ^ 2) * Real.log (1 / ε)) ≤ T →
            let sT := symRGDIter B η 1 ⟨X₀, Θ_prev⟩ T
            symPolarObj B sT.X (symTheta B 1 sT) ≤ ε} := by
  refine ⟨symmetric_initialization_prob_pos hrB hrBr hrm, ?_⟩
  let μ := Matrix.stiefelHaarProb m r hrm
  let E : Set (Matrix (Fin m) (Fin r) ℝ) := {X |
    ((r : ℝ) - rB + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤ (Uᵀ * X).singularValue (rB - 1) ∧
    ((r : ℝ) - rB) / Real.sqrt (5184 * (m : ℝ) * r) ≤ (Uᵀ * X).singularValue (rB - 1)}
  let S : Set (Matrix (Fin m) (Fin r) ℝ) := stiefelMatrixSet (Fin m) (Fin r)
  have hSc_zero : μ Sᶜ = 0 := by
    rw [measure_compl (Matrix.isClosed_stiefelMatrixSet (Fin m) (Fin r)).measurableSet
      (measure_ne_top μ S)]; change μ Set.univ - μ S = 0
    rw [show S = {X : Matrix (Fin m) (Fin r) ℝ | Xᵀ * X = 1} from Set.ext fun X ↦
        mem_stiefelMatrixSet_iff.trans isOrthonormalCols_iff,
      Matrix.stiefelHaarProb_orthonormalCols m r hrm, measure_univ, tsub_self]
  have hE_le : μ.real E ≤ μ.real (E ∩ S) := by
    simp only [Measure.real]; refine ENNReal.toReal_mono (measure_ne_top μ (E ∩ S)) ?_
    exact (measure_mono (t := (E ∩ S) ∪ Sᶜ) fun X hX ↦ (em (X ∈ S)).elim
      (fun h ↦ Or.inl ⟨hX, h⟩) Or.inr).trans ((measure_union_le (E ∩ S) Sᶜ).trans_eq
        (by rw [hSc_zero, add_zero]))
  refine (symmetric_initialization_stiefelHaarProb hrB hrBr hrm hU).trans
    (hE_le.trans (measureReal_mono fun X₀ ⟨⟨_, hinit⟩, hX₀⟩ ↦ ⟨hX₀, fun T hT ↦
      symRGD_convergence_of_init hrB hrBr hrm h2rB hB hU hκ hσ_lo hσ_hi hε0 hε1 hX₀
        (by simpa only [symPhi_def] using hinit) T hT⟩))

/-- **Theorem (`thm.sym-op`, existential constants Stiefel Haar form)**: there exist universal
constants `c_η, C₁, C₂ > 0` such that sampling `X₀` from `Matrix.stiefelHaarProb m r hrm`
guarantees `symPolarObj B X_T Θ_T ≤ ε` with probability at least
`1 - exp(-m / 2) - (1 / 4) ^ (r - rB + 1) > 0` for all
`T ≥ C₁ * T_phase + C₂ * T_step * log(1 / ε)`. -/
theorem symRGD_global_convergence_stiefelHaarProb_exists :
    ∃ c_η C₁ C₂ : ℝ, 0 < c_η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m rB r : ℕ}, 1 ≤ rB → rB < r → ∀ (hrm : r ≤ m), 2 * rB ≤ m →
        ∀ {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ},
          B = U * Matrix.diagonal σ * Uᵀ → U ∈ stiefelMatrixSet (Fin m) (Fin rB) →
          ∀ {κ : ℝ}, 1 ≤ κ → (∀ i, κ⁻¹ ≤ σ i) → (∀ i, σ i ≤ 1) →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Θ_prev : Matrix (Fin r) (Fin r) ℝ),
            let ρ : ℝ := min ((m : ℝ)⁻¹) (((r : ℝ) - rB) ^ 2 / ((m : ℝ) * r))
            let η : ℝ := c_η * ρ * ((r : ℝ) - rB) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
            let p_lb : ℝ := 1 - Real.exp (-(m : ℝ) / 2) - (1 / 4 : ℝ) ^ (r - rB + 1)
            0 < p_lb ∧ p_lb ≤ (Matrix.stiefelHaarProb m r hrm).real
              {X₀ : Matrix (Fin m) (Fin r) ℝ |
                X₀ ∈ stiefelMatrixSet (Fin m) (Fin r) ∧
                ∀ T : ℕ,
                  C₁ * ((rB : ℝ) * r ^ 3 * κ ^ 4 * m ^ 2 / (ρ ^ 2 * ((r : ℝ) - rB) ^ 4)) +
                    C₂ * ((m : ℝ) * r ^ 2 * κ ^ 4 / (ρ * ((r : ℝ) - rB) ^ 2) *
                      Real.log (1 / ε)) ≤ T →
                  let sT := symRGDIter B η 1 ⟨X₀, Θ_prev⟩ T
                  symPolarObj B sT.X (symTheta B 1 sT) ≤ ε} := by
  refine ⟨1 / 2 ^ 28, 72000000 * 2 ^ 28, 2 ^ 30, by norm_num, by norm_num, by norm_num, ?_⟩
  intro _ _ _ hrB hrBr hrm h2rB _ _ _ hB hU _ hκ hσ_lo hσ_hi _ hε0 hε1 Θ_prev
  exact symRGD_global_convergence_stiefelHaarProb hrB hrBr hrm h2rB hB hU hκ hσ_lo hσ_hi
    hε0 hε1 Θ_prev

/-- Joint non-vacuity witness for `thm.sym-op` (`m = 4`, `r = 3`, `r_B = 2`, `κ = 2`, `ε = 1 / 4`,
`U = [e₀, e₁]`, `σ = ![1, 1 / 2]`, `X₀ = [e₀, e₁, e₂]`): all hypotheses of
`symRGD_convergence_of_init` and `symRGD_global_convergence_stiefelHaarProb` hold jointly with
strictly positive initialization probability. -/
theorem symRGD_joint_hypotheses_inhabited :
    ∃ (U : Matrix (Fin 4) (Fin 2) ℝ) (σ : Fin 2 → ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ)
      (s₀ : SymRGDState (Fin 4) (Fin 3)),
      B = U * Matrix.diagonal σ * Uᵀ ∧ U ∈ stiefelMatrixSet (Fin 4) (Fin 2) ∧
      (∀ i, (2 : ℝ)⁻¹ ≤ σ i ∧ σ i ≤ 1) ∧ s₀.X ∈ stiefelMatrixSet (Fin 4) (Fin 3) ∧
      ((3 : ℝ) - 2) / Real.sqrt (5184 * 4 * 3) ≤ (symPhi U s₀).singularValue (2 - 1) ∧
      0 < 1 - Real.exp (-(4 : ℝ) / 2) - (1 / 4 : ℝ) ^ (3 - 2 + 1) := by
  let E : ∀ p q : ℕ, Matrix (Fin p) (Fin q) ℝ :=
    fun p q ↦ Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let σ : Fin 2 → ℝ := ![1, 1 / 2]; let B := E 4 2 * Matrix.diagonal σ * (E 4 2)ᵀ
  let s₀ : SymRGDState (Fin 4) (Fin 3) := ⟨E 4 3, 0⟩
  have hE_mul : ∀ {p q k : ℕ}, p ≤ k → q ≤ k → (E k p)ᵀ * E k q = E p q := fun {p q k} hp _ ↦ by
    ext a b; simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨a.1, by omega⟩ (fun i _ hi ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ (hi (Fin.ext h)).elim, zero_mul]) (by simp)]
    simp only [ite_true, one_mul]
  have hE_diag : ∀ {p : ℕ}, E p p = 1 := fun {p} ↦ by
    ext a b; simp only [E, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  have hE_st : ∀ {p k : ℕ}, p ≤ k → E k p ∈ stiefelMatrixSet (Fin k) (Fin p) := fun hp ↦
    mem_stiefelMatrixSet_iff.mpr (isOrthonormalCols_iff.mpr ((hE_mul hp hp).trans hE_diag))
  have hgram : (symPhi (E 4 2) s₀) * (symPhi (E 4 2) s₀)ᴴ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [symPhi_def, Matrix.conjTranspose_eq_transpose_of_trivial, show s₀.X = E 4 3 from rfl,
      hE_mul (by omega) (by omega), show E 2 3 = (E 3 2)ᵀ by ext a b; simp [E, eq_comm],
      Matrix.transpose_transpose, hE_mul (by omega) (by omega), hE_diag]
  have hsv_one : (symPhi (E 4 2) s₀).singularValue (2 - 1) = 1 := by
    have hct := (Matrix.posSemidef_self_mul_conjTranspose (symPhi (E 4 2) s₀)).isHermitian
    have h1 : hct.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm ⟨1, by simp⟩) = 1 := by
      rw [show Fin.cast (Fintype.card_fin 2).symm ⟨1, by simp⟩ = ⟨Fintype.card (Fin 2) - 1,
        Nat.sub_lt Fintype.card_pos zero_lt_one⟩ from Fin.ext (by simp),
        ← hct.minEigenvalue_eq_eigenvalues₀_last, hct.minEigenvalue_congr hgram
          Matrix.isHermitian_one]; exact Matrix.IsHermitian.minEigenvalue_one
    have hsq : (symPhi (E 4 2) s₀).singularValue (2 - 1) ^ 2 = 1 :=
      (singularValue_sq_eq_eigenvalues₀_mul_transpose (symPhi (E 4 2) s₀) ⟨1, by simp⟩).trans h1
    nlinarith only [hsq, Matrix.singularValue_nonneg (symPhi (E 4 2) s₀) (2 - 1)]
  exact ⟨E 4 2, σ, B, s₀, rfl, hE_st (by omega), fun i ↦ by fin_cases i <;> norm_num [σ],
    hE_st (by omega), (by rw [hsv_one, div_le_one (Real.sqrt_pos.mpr (by norm_num))]
                          exact Real.le_sqrt_of_sq_le (by norm_num)),
    symmetric_initialization_prob_pos (m := 4) (rB := 2) (r := 3) (by omega) (by omega)
      (by omega)⟩

end Papers.arxiv_2506_03133
