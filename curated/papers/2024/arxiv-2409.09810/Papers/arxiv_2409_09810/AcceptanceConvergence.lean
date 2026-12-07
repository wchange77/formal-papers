module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09810.AcceptanceRate
public import Papers.arxiv_2409_09810.GaussSeidelCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Synchronous-Coupling Geometric Convergence and Sharpness Counterexamples

Proposition 4.2 (`\label{prop:conv}`): synchronous `stdGaussian × uniformMeasure 0 1` coupling
contraction at rate `(1 - λ c τ / 4)^k` and geometric convergence to `π_ε`, together with
sharpness counterexamples showing `IsBlockDiagDominant` alone does not imply
`HasMooreBlockSparsity` and that small `λ / δ` breaks uniform block-diagonal Hessian dominance.

## Main declarations

* `Papers.«arxiv-2409.09810».exists_tau_zero_synchronous_coupling_contraction`,
  `Papers.«arxiv-2409.09810».exists_tau_zero_mlwg_stationary_convergence`: Proposition 4.2
  (`\label{prop:conv}`), dimension-independent geometric contraction and convergence to `π_ε`.
* `Papers.«arxiv-2409.09810».exists_isBlockDiagDominant_not_mooreBlockSparsity`,
  `Papers.«arxiv-2409.09810».exists_isBlockDiagDominant_violates_hessian_dominance_of_small_lam`:
  sharpness counterexamples.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 4 (`\label{prop:conv}`, lines 484–496).
-/

public section

open Filter Gradient InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

/-! ### Section 1: Proposition 4.2 — Synchronous Coupling Contraction -/

section Proposition42

private noncomputable def tzL (lam CA δ ε : ℝ) : ℝ := 9 * lam * CA ^ 2 + 8 * δ / Real.sqrt ε

private noncomputable def tzCextra (m : ℕ) (lam CA δ ε c C₃ : ℝ) : ℝ :=
  let L := tzL lam CA δ ε; let K := 2 + 4 * L / (lam * c)
  let C_acc := L * K + (5 / 16 : ℝ) * (lam * c)
  let K_H := 8 * ((m : ℝ) + 2) ^ 2 * (C₃ * δ / ε) + 2 * C₃ / Real.sqrt ε
  let C_sm := (1 / 4 : ℝ) * (2 * L * (2 * K + 2) * (L + 1) + K_H * (2 * K + 2) ^ 2) +
    (1 / 4 : ℝ) * (L * (2 * K + 2) * (2 * L + 3) +
      (4 * K + L * (2 * K + 2)) * (L * (L + 1) + K_H * (2 * K + 2)))
  C_acc * L + C_sm * (2 * K + 2) + 3 * C_acc * (L + 1)

private structure CouplingCtx {n m : ℕ} (hm : m ∣ n) where
  (hm_pos : 0 < m) (lam CA δ ε c C₃ τ : ℝ)
  (hlam : 0 < lam) (hδ : 0 ≤ δ) (hε : 0 < ε) (hc : 0 < c) (hC₃ : 0 ≤ C₃)
  (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ_le : δ / Real.sqrt ε ≤ lam * c / 64)
  hLip : ∀ {ε' : ℝ}, 0 < ε' → ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
    ‖smoothNormHessianCLM ε' w₁ - smoothNormHessianCLM ε' w₂‖ ≤ (C₃ / ε') * ‖w₁ - w₂‖
  (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n)
  (hA_moore : HasMooreBlockSparsity hm A)
  (hA_norm : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
  M : Fin (n / m) × Fin (n / m) → Fin (n / m) × Fin (n / m) → ℝ
  (hM_diag : ∀ i u, M i i * ‖u‖ ^ 2 ≤
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i i) u⟫_ℝ)
  (hM_off : ∀ i k, i ≠ k → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i k)‖ ≤ M i k)
  (hM_c : ∀ i, c ≤ M i i) (hM_le : ∀ i, M i i ≤ 9 * CA ^ 2)
  (hτL : τ * (9 * lam * CA ^ 2 + 8 * δ / Real.sqrt ε) ≤ 1)
  (hτL2 : τ * (9 * lam * CA ^ 2 + 8 * δ / Real.sqrt ε) ^ 2 ≤ lam * c / 4)

namespace CouplingCtx

private noncomputable def V {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : GridSpace n → ℝ :=
  smoothedPosteriorPotential C.lam C.δ C.ε C.A C.y
private noncomputable def L {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : ℝ :=
  tzL C.lam C.CA C.δ C.ε
private noncomputable def K {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : ℝ :=
  2 + 4 * C.L / (C.lam * C.c)
private noncomputable def Cacc {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : ℝ :=
  C.L * C.K + (5 / 16 : ℝ) * (C.lam * C.c)
private noncomputable def KH {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : ℝ :=
  8 * ((m : ℝ) + 2) ^ 2 * (C.C₃ * C.δ / C.ε) + 2 * C.C₃ / Real.sqrt C.ε
private noncomputable def Csm {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : ℝ :=
  (1 / 4 : ℝ) * (2 * C.L * (2 * C.K + 2) * (C.L + 1) + C.KH * (2 * C.K + 2) ^ 2) +
  (1 / 4 : ℝ) * (C.L * (2 * C.K + 2) * (2 * C.L + 3) +
    (4 * C.K + C.L * (2 * C.K + 2)) * (C.L * (C.L + 1) + C.KH * (2 * C.K + 2)))
private noncomputable def Cextra {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : ℝ :=
  tzCextra m C.lam C.CA C.δ C.ε C.c C.C₃
private noncomputable def b₀ {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm)
    (i k : Fin (n / m) × Fin (n / m)) : ℝ :=
  C.lam * C.M i k +
    4 * ((blockActivePixels hm i ∩ blockActivePixels hm k).card : ℝ) * C.δ / Real.sqrt C.ε
private noncomputable def Soff {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm)
    (i : Fin (n / m) × Fin (n / m)) (x z : GridSpace n) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, C.b₀ i k * ‖imageBlock hm k (x - z)‖

private lemma hL_nn {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : 0 ≤ C.L := by
  have := C.hlam; have := C.hδ; have := C.hε; dsimp only [L, tzL]; positivity
private lemma hK_ge2 {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : 2 ≤ C.K := by
  have := C.hlam; have := C.hc; have := C.hL_nn; dsimp only [K]
  linarith [show 0 ≤ 4 * C.L / (C.lam * C.c) by positivity]
private lemma hK_nn {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : 0 ≤ C.K := by linarith [C.hK_ge2]
private lemma hCacc_nn {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : 0 ≤ C.Cacc := by
  have := C.hlam; have := C.hc; have := C.hL_nn; have := C.hK_nn; dsimp only [Cacc]; positivity
private lemma hKH_nn {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : 0 ≤ C.KH := by
  have := C.hC₃; have := C.hδ; have := C.hε; dsimp only [KH]; positivity
private lemma hCsm_nn {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : 0 ≤ C.Csm := by
  have := C.hL_nn; have := C.hK_nn; have := C.hKH_nn; dsimp only [Csm]; positivity
private lemma hb₀_nn {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) {i k}
    (hk : k ∈ Finset.univ.erase i) : 0 ≤ C.b₀ i k := by
  have := C.hlam; have := C.hδ; have := C.hε
  have := (norm_nonneg _).trans (C.hM_off i k (Finset.ne_of_mem_erase hk).symm)
  dsimp only [b₀]; positivity
private lemma hSoff_nn {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) (i x z) : 0 ≤ C.Soff i x z :=
  Finset.sum_nonneg fun _ hk ↦ mul_nonneg (C.hb₀_nn hk) (norm_nonneg _)
private lemma hH_diag {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) (u i) :
    ‖hessianBlock hm C.V u i i‖ ≤ C.L := by
  have h := opNorm_hessianBlock_smoothedPosteriorPotential_le hm C.lam C.δ C.hε C.hA_moore
    C.hA_norm C.y u i i
  rwa [abs_of_pos C.hlam, abs_of_nonneg C.hδ] at h
private lemma hH_off {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) (u i) {k}
    (hk : k ∈ Finset.univ.erase i) : ‖hessianBlock hm C.V u i k‖ ≤ C.b₀ i k := by
  rw [V, hessianBlock_smoothedPosteriorPotential_eq_add hm C.lam C.δ C.hε C.A C.y u i k]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg C.hlam.le]
    exact mul_le_mul_of_nonneg_left (C.hM_off i k (Finset.ne_of_mem_erase hk).symm) C.hlam.le
  · have htv := opNorm_hessianBlock_smoothedTVPotential_le_card hm C.δ C.hε u i k
    rwa [abs_of_nonneg C.hδ] at htv
private lemma hlamM_le {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) (i) : C.lam * C.M i i ≤ C.L := by
  have := C.hδ; have := C.hε; have := mul_le_mul_of_nonneg_left (C.hM_le i) C.hlam.le
  dsimp only [L, tzL]; linarith [show 0 ≤ 8 * C.δ / Real.sqrt C.ε by positivity]
private lemma hgrad_cd {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm) : ContDiff ℝ 1 (∇ C.V) :=
  (contDiff_smoothedPosteriorPotential C.lam C.δ C.hε C.A C.y).gradient_right (m := 1) le_top

private lemma grad_ula_bounds {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm)
    (i : Fin (n / m) × Fin (n / m)) (x z : GridSpace n) :
    ‖imageBlock hm i (∇ C.V x - ∇ C.V z)‖ ≤ C.L * ‖imageBlock hm i (x - z)‖ + C.Soff i x z ∧
      ‖(imageBlock hm i x - C.τ • imageBlock hm i (∇ C.V x)) -
        (imageBlock hm i z - C.τ • imageBlock hm i (∇ C.V z))‖ ≤
        (1 - C.τ * (C.lam * C.M i i)) * ‖imageBlock hm i (x - z)‖ + C.τ * C.Soff i x z := by
  classical
  let γ : ℝ → GridSpace n := fun t ↦ z + t • (x - z)
  obtain ⟨hF_d, hF'_c⟩ := hasDerivAt_imageBlock_grad_line hm C.hgrad_cd i z (x - z)
  have hdec : ∀ u, imageBlock hm i (fderiv ℝ (∇ C.V) u (x - z)) =
      hessianBlock hm C.V u i i (imageBlock hm i (x - z)) +
        ∑ k ∈ Finset.univ.erase i, hessianBlock hm C.V u i k (imageBlock hm k (x - z)) := fun u ↦ by
    conv_lhs => rw [← sum_embedImageBlock_imageBlock hm (x - z)]
    rw [map_sum, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [hessianBlock_apply]
  have hoff_bd : ∀ u, ‖∑ k ∈ Finset.univ.erase i,
      hessianBlock hm C.V u i k (imageBlock hm k (x - z))‖ ≤ C.Soff i x z := fun u ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ((hessianBlock hm C.V u i k).le_opNorm _
      ).trans (mul_le_mul_of_nonneg_right (C.hH_off u i hk) (norm_nonneg _)))
  refine ⟨?_, ?_⟩
  · rw [show imageBlock hm i (∇ C.V x - ∇ C.V z) =
        imageBlock hm i (∇ C.V (γ 1)) - imageBlock hm i (∇ C.V (γ 0)) by simp [γ]]
    refine norm_sub_le_of_hasDerivAt_inner (F := fun t ↦ imageBlock hm i (∇ C.V (γ t)))
      (add_nonneg (mul_nonneg C.hL_nn (norm_nonneg _)) (C.hSoff_nn i x z))
      hF_d hF'_c fun t _ v hv ↦ (real_inner_le_norm v _).trans ?_
    rw [hv, one_mul, hdec (γ t)]
    exact (norm_add_le _ _).trans (add_le_add (((hessianBlock hm C.V (γ t) i i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (C.hH_diag (γ t) i) (norm_nonneg _))) (hoff_bd (γ t)))
  · let U : ℝ → GridSpace m := fun t ↦ imageBlock hm i (γ t) - C.τ • imageBlock hm i (∇ C.V (γ t))
    let U' : ℝ → GridSpace m := fun t ↦
      imageBlock hm i (x - z) - C.τ • imageBlock hm i (fderiv ℝ (∇ C.V) (γ t) (x - z))
    have hτM_le := (mul_le_mul_of_nonneg_left (C.hlamM_le i) C.hτ.le).trans C.hτL
    rw [show (imageBlock hm i x - C.τ • imageBlock hm i (∇ C.V x)) -
        (imageBlock hm i z - C.τ • imageBlock hm i (∇ C.V z)) = U 1 - U 0 by simp [U, γ]]
    refine norm_sub_le_of_hasDerivAt_inner (F := U) (F' := U')
      (add_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
        (mul_nonneg C.hτ.le (C.hSoff_nn i x z)))
      (fun t ↦ ((imageBlock hm i).hasFDerivAt.comp_hasDerivAt t
        (by simpa [γ] using ((hasDerivAt_id t).smul_const (x - z)).const_add z)).fun_sub
        ((hF_d t).const_smul C.τ))
      (continuous_const.sub (hF'_c.const_smul C.τ)) fun t _ v hv ↦ (real_inner_le_norm v _).trans ?_
    rw [hv, one_mul]
    let Tt := ContinuousLinearMap.id ℝ (GridSpace m) - C.τ • hessianBlock hm C.V (γ t) i i
    have hTt_sym : (Tt : GridSpace m →ₗ[ℝ] GridSpace m).IsSymmetric := fun u w ↦ by
      have hsym := isSymmetric_hessianBlock_smoothedPosteriorPotential hm C.lam C.δ C.hε C.A C.y
        (γ t) i u w
      simp only [ContinuousLinearMap.coe_coe, Tt, sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial] at hsym ⊢; rw [V, hsym]
    have hTt_lo : ∀ u : GridSpace m, (1 - C.τ * C.L) * ‖u‖ ^ 2 ≤ ⟪Tt u, u⟫_ℝ := fun u ↦ by
      simp only [Tt, sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
        inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      have hup : ⟪hessianBlock hm C.V (γ t) i i u, u⟫_ℝ ≤ C.L * ‖u‖ ^ 2 :=
        ((real_inner_le_norm (hessianBlock hm C.V (γ t) i i u) u).trans
          (mul_le_mul_of_nonneg_right (((hessianBlock hm C.V (γ t) i i).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right (C.hH_diag (γ t) i) (norm_nonneg u)))
            (norm_nonneg u))).trans_eq (by ring)
      nlinarith [C.hτ]
    have hTt_hi : ∀ u : GridSpace m, ⟪Tt u, u⟫_ℝ ≤ (1 - C.τ * (C.lam * C.M i i)) * ‖u‖ ^ 2 :=
      fun u ↦ by
        simp only [Tt, sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
          inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        have hlo : C.lam * C.M i i * ‖u‖ ^ 2 ≤ ⟪hessianBlock hm C.V (γ t) i i u, u⟫_ℝ := by
          rw [real_inner_comm, V, hessianBlock_smoothedPosteriorPotential_eq_add hm C.lam C.δ C.hε
            C.A C.y (γ t) i i, add_apply, smul_apply, inner_add_right, inner_smul_right]
          linarith [mul_le_mul_of_nonneg_left (C.hM_diag i u) C.hlam.le,
            inner_hessianBlock_smoothedTVPotential_diag_nonneg hm C.hδ C.hε (γ t) i u]
        nlinarith [C.hτ]
    have hTt_norm : ‖Tt‖ ≤ 1 - C.τ * (C.lam * C.M i i) := by
      have hmax := opNorm_le_max_of_isSymmetric hTt_sym hTt_lo hTt_hi
      rwa [abs_of_nonneg (by dsimp only [L, tzL]; linarith [C.hτL]),
        abs_of_nonneg (by linarith [hτM_le]), max_eq_right (by nlinarith [C.hlamM_le i, C.hτ])]
        at hmax
    rw [show U' t = Tt (imageBlock hm i (x - z)) - C.τ • ∑ k ∈ Finset.univ.erase i,
        hessianBlock hm C.V (γ t) i k (imageBlock hm k (x - z)) by
      dsimp only [U', Tt]; rw [hdec (γ t), smul_add]; simp only [sub_apply,
        ContinuousLinearMap.id_apply, smul_apply]; abel]
    refine (norm_sub_le _ _).trans (add_le_add ((Tt.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hTt_norm (norm_nonneg _))) ?_)
    rw [norm_smul, Real.norm_of_nonneg C.hτ.le]
    exact mul_le_mul_of_nonneg_left (hoff_bd (γ t)) C.hτ.le

private lemma acceptProb_regime_bounds {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (ξ : GridSpace m) :
    let g₀ := imageBlock hm i (∇ C.V x); let w := mlwgProposal hm C.V C.τ i x ξ
    (C.K * ‖ξ‖ ≤ Real.sqrt C.τ * ‖g₀‖ → mlwgAcceptProb hm C.V C.τ i x w = 1) ∧
      1 - mlwgAcceptProb hm C.V C.τ i x w ≤ C.Cacc * C.τ * ‖ξ‖ ^ 2 := by
  intro g₀ w
  let Δ := w - imageBlock hm i x; let g₁ := imageBlock hm i (∇ C.V (updateImageBlock hm i x w))
  have hΔ_eq : Δ = (-C.τ) • g₀ + Real.sqrt (2 * C.τ) • ξ := by
    simp only [Δ, w, mlwgProposal_def, g₀, neg_smul]; abel
  have hΔ_sq : ‖Δ‖ ^ 2 ≤ 2 * C.τ ^ 2 * ‖g₀‖ ^ 2 + 4 * C.τ * ‖ξ‖ ^ 2 := by
    have hsq1 := (sq_le_sq₀ (norm_nonneg Δ) (by have := C.hτ; positivity)).mpr
      (hΔ_eq ▸ norm_neg_smul_add_sqrt_smul_le C.hτ.le g₀ ξ)
    have hsq2 : (C.τ * ‖g₀‖ + Real.sqrt (2 * C.τ) * ‖ξ‖) ^ 2 ≤
        2 * (C.τ * ‖g₀‖) ^ 2 + 2 * (Real.sqrt (2 * C.τ) * ‖ξ‖) ^ 2 := by
      nlinarith [sq_nonneg (C.τ * ‖g₀‖ - Real.sqrt (2 * C.τ) * ‖ξ‖)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [C.hτ])] at hsq2; linarith
  have hdiff_norm : ‖g₁ - g₀‖ ≤ C.L * ‖Δ‖ := by
    have h := norm_blockGrad_sub_le hm C.lam C.δ C.hε C.hA_moore C.hA_norm C.y x i w
    rw [abs_of_pos C.hlam, abs_of_nonneg C.hδ] at h
    simpa only [g₁, g₀, Δ, V, L, tzL] using h
  have hinner_ub : ⟪g₀, g₁ - g₀⟫_ℝ ≤
      -(C.lam * C.c) * C.τ * ‖g₀‖ ^ 2 + Real.sqrt (2 * C.τ) * C.L * ‖g₀‖ * ‖ξ‖ := by
    let γ : ℝ → GridSpace n := fun t ↦ x + t • embedImageBlock hm i Δ
    obtain ⟨hF_d, hF'_c⟩ :=
      hasDerivAt_imageBlock_grad_line hm C.hgrad_cd i x (embedImageBlock hm i Δ)
    have hfc : IntervalIntegrable (fun t ↦ ⟪g₀, hessianBlock hm C.V (γ t) i i Δ⟫_ℝ) volume 0 1 :=
      by simpa only [hessianBlock_apply] using (continuous_const.inner hF'_c).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ ⟪g₀, imageBlock hm i (∇ C.V (γ t))⟫_ℝ)
      (f' := fun t ↦ ⟪g₀, hessianBlock hm C.V (γ t) i i Δ⟫_ℝ)
      (fun t _ ↦ by simpa only [inner_zero_left, add_zero, hessianBlock_apply] using
        (hasDerivAt_const t g₀).inner ℝ (hF_d t)) hfc
    rw [show γ 1 = updateImageBlock hm i x w by simp only [γ, one_smul, Δ, updateImageBlock_def],
      show γ 0 = x by simp only [γ, zero_smul, add_zero], ← inner_sub_right] at hftc
    rw [← hftc]
    refine (intervalIntegral.integral_mono_on zero_le_one hfc
      ((continuous_const (y := -(C.lam * C.c) * C.τ * ‖g₀‖ ^ 2 +
        Real.sqrt (2 * C.τ) * C.L * ‖g₀‖ * ‖ξ‖)).intervalIntegrable 0 1) fun t _ ↦ ?_).trans_eq
      (by simp)
    rw [hΔ_eq, map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : C.lam * C.c * ‖g₀‖ ^ 2 ≤ ⟪g₀, hessianBlock hm C.V (γ t) i i g₀⟫_ℝ := by
      rw [V, hessianBlock_smoothedPosteriorPotential_eq_add hm C.lam C.δ C.hε C.A C.y (γ t) i i,
        add_apply, smul_apply, inner_add_right, inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (C.hM_c i)
        (sq_nonneg ‖g₀‖)).trans (C.hM_diag i g₀)) C.hlam.le,
        inner_hessianBlock_smoothedTVPotential_diag_nonneg hm C.hδ C.hε (γ t) i g₀]
    have h2 : ⟪g₀, hessianBlock hm C.V (γ t) i i ξ⟫_ℝ ≤ C.L * ‖g₀‖ * ‖ξ‖ :=
      ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((hessianBlock hm C.V (γ t) i i).le_opNorm ξ).trans
          (mul_le_mul_of_nonneg_right (C.hH_diag (γ t) i) (norm_nonneg ξ)))
        (norm_nonneg g₀))).trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_left h1 C.hτ.le,
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (2 * C.τ))]
  have hR_lb : (1 / 4 : ℝ) * (C.lam * C.c) * C.τ * (Real.sqrt C.τ * ‖g₀‖) ^ 2 -
      C.L * C.τ * (Real.sqrt C.τ * ‖g₀‖) * ‖ξ‖ - (5 / 16 : ℝ) * (C.lam * C.c) * C.τ * ‖ξ‖ ^ 2 ≤
      mlwgLogAcceptRatio hm C.V C.τ i x w := by
    have htv : C.V x - C.V (updateImageBlock hm i x w) + (1 / 2 : ℝ) * ⟪w - imageBlock hm i x,
        imageBlock hm i (∇ C.V x) + imageBlock hm i (∇ C.V (updateImageBlock hm i x w))⟫_ℝ =
        smoothedTVPotential C.δ C.ε x - smoothedTVPotential C.δ C.ε (updateImageBlock hm i x w) +
          (1 / 2 : ℝ) * ⟪w - imageBlock hm i x, imageBlock hm i (∇ (smoothedTVPotential C.δ C.ε) x)
            + imageBlock hm i (∇ (smoothedTVPotential C.δ C.ε) (updateImageBlock hm i x w))⟫_ℝ :=
      smoothedPosteriorPotential_trapezoid_eq_tv hm C.lam C.δ C.hε C.A C.y x i w
    rw [mlwgLogAcceptRatio_eq_sub_add_sq_diff hm C.V C.hτ i x w, htv,
      show ‖g₀‖ ^ 2 - ‖g₁‖ ^ 2 = -2 * ⟪g₀, g₁ - g₀⟫_ℝ - ‖g₁ - g₀‖ ^ 2 by
        rw [show ‖g₁‖ ^ 2 = ‖g₀ + (g₁ - g₀)‖ ^ 2 by rw [add_sub_cancel], norm_add_sq_real]; ring,
      mul_pow, Real.sq_sqrt C.hτ.le]
    have htv_lo : -(C.lam * C.c / 64 * ‖Δ‖ ^ 2) ≤
        smoothedTVPotential C.δ C.ε x - smoothedTVPotential C.δ C.ε (updateImageBlock hm i x w) +
          (1 / 2 : ℝ) * ⟪Δ, imageBlock hm i (∇ (smoothedTVPotential C.δ C.ε) x) +
            imageBlock hm i (∇ (smoothedTVPotential C.δ C.ε) (updateImageBlock hm i x w))⟫_ℝ := by
      have h := abs_smoothedTVPotential_trapezoid_le_sq hm C.δ C.hε i x w
      rw [abs_of_nonneg C.hδ] at h
      exact (abs_le.mp (h.trans (mul_le_mul_of_nonneg_right C.hδ_le (sq_nonneg _)))).1
    have hdiff_sq : ‖g₁ - g₀‖ ^ 2 ≤ C.L ^ 2 * ‖Δ‖ ^ 2 := by
      simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.hL_nn (norm_nonneg _))).mpr
        hdiff_norm
    have hτ := C.hτ; have hlam := C.hlam; have hc := C.hc; have hL := C.hL_nn
    have hcross : (C.τ / 4) * (2 * Real.sqrt (2 * C.τ) * C.L * ‖g₀‖ * ‖ξ‖) ≤
        C.L * C.τ * (Real.sqrt C.τ * ‖g₀‖) * ‖ξ‖ :=
      (by ring : _ = Real.sqrt (2 * C.τ) * ((C.τ / 4) * 2 * C.L * ‖g₀‖ * ‖ξ‖)).trans_le <|
        (mul_le_mul_of_nonneg_right (sqrt_two_mul_le hτ.le) (by positivity)).trans_eq (by ring)
    have hL2_1 := mul_le_mul_of_nonneg_right C.hτL2 (by positivity : 0 ≤
      (1 / 2) * C.τ ^ 2 * ‖g₀‖ ^ 2)
    have hL2_2 := mul_le_mul_of_nonneg_right C.hτL2 (by positivity : 0 ≤ C.τ * ‖ξ‖ ^ 2)
    have htv' := mul_le_mul_of_nonneg_left hΔ_sq (by positivity : 0 ≤ C.lam * C.c / 64)
    have hqd := mul_le_mul_of_nonneg_left hinner_ub (by positivity : 0 ≤ C.τ / 2)
    have hnm := mul_le_mul_of_nonneg_left
      (hdiff_sq.trans (mul_le_mul_of_nonneg_left hΔ_sq (sq_nonneg C.L)))
      (by positivity : 0 ≤ C.τ / 4)
    have : 0 ≤ (3 / 32 : ℝ) * (C.lam * C.c) * C.τ ^ 2 * ‖g₀‖ ^ 2 := by positivity
    dsimp only [L, tzL] at hnm
    linarith
  have hlarge : C.K * ‖ξ‖ ≤ Real.sqrt C.τ * ‖g₀‖ → 0 ≤ mlwgLogAcceptRatio hm C.V C.τ i x w :=
    fun hK ↦ by
      have := C.hlam; have := C.hc
      have h1 : (1 / 2 : ℝ) * (C.lam * C.c) * ‖ξ‖ ≤
          (1 / 4 : ℝ) * (C.lam * C.c) * (Real.sqrt C.τ * ‖g₀‖) - C.L * ‖ξ‖ := by
        have := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ (1 / 4 : ℝ) * (C.lam * C.c))
        have heq : (1 / 4 : ℝ) * (C.lam * C.c) * (C.K * ‖ξ‖) =
            (1 / 2 : ℝ) * (C.lam * C.c) * ‖ξ‖ + C.L * ‖ξ‖ := by
          dsimp only [K]; field_simp [C.hlam.ne', C.hc.ne']; ring
        linarith
      have h3 : (C.lam * C.c) * ‖ξ‖ ^ 2 ≤ (1 / 4 : ℝ) * (C.lam * C.c) * (Real.sqrt C.τ * ‖g₀‖) ^ 2
          - C.L * (Real.sqrt C.τ * ‖g₀‖) * ‖ξ‖ :=
        (by ring : _ = (2 * ‖ξ‖) * ((1 / 2 : ℝ) * (C.lam * C.c) * ‖ξ‖)).trans_le <|
          (mul_le_mul ((mul_le_mul_of_nonneg_right C.hK_ge2 (norm_nonneg ξ)).trans hK) h1
            (by positivity) (by positivity)).trans_eq (by ring)
      have : 0 ≤ (11 / 16 : ℝ) * (C.lam * C.c) * ‖ξ‖ ^ 2 := by positivity
      linarith [mul_nonneg C.hτ.le (by linarith : 0 ≤ (1 / 4 : ℝ) * (C.lam * C.c) *
        (Real.sqrt C.τ * ‖g₀‖) ^ 2 - C.L * (Real.sqrt C.τ * ‖g₀‖) * ‖ξ‖ -
          (5 / 16 : ℝ) * (C.lam * C.c) * ‖ξ‖ ^ 2)]
  refine ⟨fun hK ↦ by rw [mlwgAcceptProb_def, min_eq_left (Real.one_le_exp (hlarge hK))], ?_⟩
  by_cases hK : C.K * ‖ξ‖ ≤ Real.sqrt C.τ * ‖g₀‖
  · rw [mlwgAcceptProb_def, min_eq_left (Real.one_le_exp (hlarge hK)), sub_self]
    exact mul_nonneg (mul_nonneg C.hCacc_nn C.hτ.le) (sq_nonneg _)
  · push Not at hK; rw [mlwgAcceptProb_def]
    refine (one_sub_min_one_exp_le_max_neg _).trans
      (max_le (mul_nonneg (mul_nonneg C.hCacc_nn C.hτ.le) (sq_nonneg _)) ?_)
    have hlt := mul_le_mul_of_nonneg_left hK.le
      (mul_nonneg (mul_nonneg C.hL_nn C.hτ.le) (norm_nonneg ξ))
    have : 0 ≤ (1 / 4 : ℝ) * (C.lam * C.c) * C.τ * (Real.sqrt C.τ * ‖g₀‖) ^ 2 := by
      have := C.hlam; have := C.hc; have := C.hτ; positivity
    dsimp only [Cacc]; linarith

private lemma hΔ_small_bd {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm)
    (i : Fin (n / m) × Fin (n / m)) (u : GridSpace n) (ξ : GridSpace m)
    (hu : Real.sqrt C.τ * ‖imageBlock hm i (∇ C.V u)‖ ≤ 2 * C.K * ‖ξ‖) :
    ‖mlwgProposal hm C.V C.τ i u ξ - imageBlock hm i u‖ ≤ (2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖ := by
  rw [show mlwgProposal hm C.V C.τ i u ξ - imageBlock hm i u =
      (-C.τ) • imageBlock hm i (∇ C.V u) + Real.sqrt (2 * C.τ) • ξ by
    simp only [mlwgProposal_def, neg_smul]; abel]
  refine (norm_neg_smul_add_sqrt_smul_le C.hτ.le _ ξ).trans ?_
  rw [show C.τ * ‖imageBlock hm i (∇ C.V u)‖ =
      Real.sqrt C.τ * (Real.sqrt C.τ * ‖imageBlock hm i (∇ C.V u)‖) by
    rw [← mul_assoc, Real.mul_self_sqrt C.hτ.le]]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (sqrt_two_mul_le C.hτ.le) (norm_nonneg ξ))).trans_eq (by ring)

private lemma small_regime_logAccept_diff {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm)
    (i : Fin (n / m) × Fin (n / m)) (x z : GridSpace n)
    (ξ : GridSpace m)
    (hx_sm : Real.sqrt C.τ * ‖imageBlock hm i (∇ C.V x)‖ ≤ 2 * C.K * ‖ξ‖)
    (hz_sm : Real.sqrt C.τ * ‖imageBlock hm i (∇ C.V z)‖ ≤ 2 * C.K * ‖ξ‖) :
    |mlwgLogAcceptRatio hm C.V C.τ i x (mlwgProposal hm C.V C.τ i x ξ) -
     mlwgLogAcceptRatio hm C.V C.τ i z (mlwgProposal hm C.V C.τ i z ξ)| ≤
      C.Csm * C.τ * (‖ξ‖ + ‖ξ‖ ^ 2) * (‖imageBlock hm i (x - z)‖ + C.Soff i x z) := by
  classical
  let wx := mlwgProposal hm C.V C.τ i x ξ; let wz := mlwgProposal hm C.V C.τ i z ξ
  let Δx := wx - imageBlock hm i x; let Δz := wz - imageBlock hm i z
  let gx₀ := imageBlock hm i (∇ C.V x); let gz₀ := imageBlock hm i (∇ C.V z)
  let x' := updateImageBlock hm i x wx; let z' := updateImageBlock hm i z wz
  let gx₁ := imageBlock hm i (∇ C.V x'); let gz₁ := imageBlock hm i (∇ C.V z')
  let D := ‖imageBlock hm i (x - z)‖; let S := C.Soff i x z
  have hL := C.hL_nn; have hK := C.hK_nn; have hKH := C.hKH_nn; have hτ := C.hτ
  have hD : 0 ≤ D := norm_nonneg _; have hS := C.hSoff_nn i x z
  have hDS : 0 ≤ D + S := add_nonneg hD hS; have hrt_bd := mul_sqrt_le_self hτ.le C.hτ1
  have hgu := C.grad_ula_bounds i x z
  have hgx_gz : ‖gx₀ - gz₀‖ ≤ C.L * D + S := by dsimp only [gx₀, gz₀]; rw [← map_sub]; exact hgu.1
  have hwx_wz : ‖wx - wz‖ ≤ D + C.τ * S := by
    rw [show wx - wz = (imageBlock hm i x - C.τ • gx₀) - (imageBlock hm i z - C.τ • gz₀) by
      simp only [wx, wz, mlwgProposal_def, gx₀, gz₀]; abel]
    exact hgu.2.trans (by nlinarith [mul_nonneg hτ.le (mul_nonneg C.hlam.le
      (C.hc.le.trans (C.hM_c i))), hD])
  have hΔx_bd := C.hΔ_small_bd i x ξ hx_sm; have hΔz_bd := C.hΔ_small_bd i z ξ hz_sm
  have hΔ_diff : ‖Δx - Δz‖ ≤ C.τ * (C.L + 1) * (D + S) := by
    rw [show Δx - Δz = (-C.τ) • (gx₀ - gz₀) by
        simp only [Δx, Δz, wx, wz, mlwgProposal_def, gx₀, gz₀, neg_smul, smul_sub]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hτ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgx_gz.trans (by nlinarith)) hτ.le
  let ux : ℝ → GridSpace n := fun t ↦ x + t • embedImageBlock hm i Δx
  let uz : ℝ → GridSpace n := fun t ↦ z + t • embedImageBlock hm i Δz
  have hH_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖hessianBlock hm C.V (ux t) i i - hessianBlock hm C.V (uz t) i i‖ ≤ C.KH * (D + S) :=
    fun t ht ↦ by
      have hsub := opNorm_hessianBlock_smoothedPosteriorPotential_diag_sub_le hm C.lam C.hδ C.hε
        C.hC₃ C.hLip C.A C.y (ux t) (uz t) i (B := fun _ k ↦ C.b₀ i k) fun k hk ↦ by
          have := (norm_nonneg _).trans (C.hM_off i k (Finset.ne_of_mem_erase hk).symm)
          dsimp only [b₀]; linarith [mul_nonneg C.hlam.le this]
      have hi_bd : ‖imageBlock hm i (ux t - uz t)‖ ≤ D + S := by
        rw [show imageBlock hm i (ux t - uz t) = (1 - t) • imageBlock hm i (x - z) + t • (wx - wz)
          by simp only [ux, uz, map_sub, map_add, map_smul, imageBlock_embedImageBlock_same,
            Δx, Δz, sub_smul, smul_sub, one_smul]; abel]
        have h1 : ‖(1 - t) • imageBlock hm i (x - z) + t • (wx - wz)‖ ≤
            (1 - t) * D + t * ‖wx - wz‖ := (norm_add_le _ _).trans (add_le_add
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])])
          (by rw [norm_smul, Real.norm_of_nonneg ht.1]))
        have h2 := mul_le_mul_of_nonneg_left hwx_wz ht.1
        have hts : t * (C.τ * S) ≤ S := (mul_le_mul ht.2 (mul_le_mul C.hτ1 le_rfl hS zero_le_one)
          (mul_nonneg hτ.le hS) zero_le_one).trans_eq (by ring)
        linarith
      rw [show ∑ k ∈ Finset.univ.erase i, C.b₀ i k * ‖imageBlock hm k (ux t - uz t)‖ = S from
        Finset.sum_congr rfl fun k hk ↦ by simp only [ux, uz, map_sub, map_add, map_smul,
          imageBlock_embedImageBlock_of_ne hm (Finset.ne_of_mem_erase hk), smul_zero, add_zero]]
        at hsub
      exact hsub.trans ((add_le_add
        (mul_le_mul_of_nonneg_left hi_bd (by have := C.hC₃; have := C.hδ; have := C.hε; positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
          (by have := C.hC₃; have := C.hε; positivity))).trans_eq (by dsimp only [KH]; ring))
  have htv_diff : |(smoothedTVPotential C.δ C.ε x - smoothedTVPotential C.δ C.ε x' +
      (1 / 2 : ℝ) * ⟪Δx, imageBlock hm i (∇ (smoothedTVPotential C.δ C.ε) x) +
        imageBlock hm i (∇ (smoothedTVPotential C.δ C.ε) x')⟫_ℝ) -
      (smoothedTVPotential C.δ C.ε z - smoothedTVPotential C.δ C.ε z' +
      (1 / 2 : ℝ) * ⟪Δz, imageBlock hm i (∇ (smoothedTVPotential C.δ C.ε) z) +
        imageBlock hm i (∇ (smoothedTVPotential C.δ C.ε) z')⟫_ℝ)| ≤
      (1 / 4 : ℝ) * (2 * C.L * (2 * C.K + 2) * (C.L + 1) + C.KH * (2 * C.K + 2) ^ 2) *
        C.τ * (‖ξ‖ + ‖ξ‖ ^ 2) * (D + S) := by
    rw [smoothedTVPotential_trapezoid_eq_integral hm C.δ C.hε i x wx,
      smoothedTVPotential_trapezoid_eq_integral hm C.δ C.hε i z wz]
    have htv_cd := (contDiff_smoothedTVPotential (n := n) C.δ C.hε).gradient_right (m := 1) le_top
    have hf_cont : ∀ u₀ Δ₀, Continuous fun t : ℝ ↦ (t - 1 / 2) *
        ⟪hessianBlock hm (smoothedTVPotential C.δ C.ε)
          (u₀ + t • embedImageBlock hm i Δ₀) i i Δ₀, Δ₀⟫_ℝ := fun u₀ Δ₀ ↦
      ((continuous_id.sub (continuous_const (y := (1 / 2 : ℝ)))).mul
        ((hasDerivAt_imageBlock_grad_line hm htv_cd i u₀ (embedImageBlock hm i Δ₀)).2.inner
          (continuous_const (y := Δ₀)))).congr fun t ↦ by simp only [hessianBlock_apply]; rfl
    rw [← intervalIntegral.integral_sub ((hf_cont x Δx).intervalIntegrable 0 1)
      ((hf_cont z Δz).intervalIntegrable 0 1), ← Real.norm_eq_abs]
    let B_tv := (2 * C.L * (2 * C.K + 2) * (C.L + 1) + C.KH * (2 * C.K + 2) ^ 2) *
      C.τ * (‖ξ‖ + ‖ξ‖ ^ 2) * (D + S)
    have hH_tv : ∀ u, ‖hessianBlock hm (smoothedTVPotential C.δ C.ε) u i i‖ ≤ C.L := fun u ↦ by
      have h := opNorm_hessianBlock_smoothedTVPotential_le hm C.δ C.hε u i i
      rw [abs_of_nonneg C.hδ] at h; have := C.hlam; dsimp only [L, tzL]
      linarith [show 0 ≤ 9 * C.lam * C.CA ^ 2 by positivity]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t : ℝ ↦ |t - 1 / 2| * B_tv)
      zero_le_one (Eventually.of_forall fun t ht ↦ ?_)
      (((continuous_id.sub continuous_const).abs.mul continuous_const).intervalIntegrable 0 1)
      ).trans_eq (by
        rw [intervalIntegral.integral_mul_const, integral_abs_sub_half]; dsimp only [B_tv]; ring)
    let Hx := hessianBlock hm (smoothedTVPotential C.δ C.ε) (ux t) i i
    let Hz := hessianBlock hm (smoothedTVPotential C.δ C.ε) (uz t) i i
    have hHtv_lip : ‖Hx - Hz‖ ≤ C.KH * (D + S) := by
      rw [show Hx - Hz = hessianBlock hm C.V (ux t) i i - hessianBlock hm C.V (uz t) i i by
        simp only [Hx, Hz, V,
          hessianBlock_smoothedPosteriorPotential_eq_add hm C.lam C.δ C.hε C.A C.y]; abel]
      exact hH_lip t ⟨ht.1.le, ht.2⟩
    have hHx_bd : ∀ a b : GridSpace m, ‖a‖ ≤ C.τ * (C.L + 1) * (D + S) →
        ‖b‖ ≤ (2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖ →
        |⟪Hx a, b⟫_ℝ| ≤ C.L * (2 * C.K + 2) * (C.L + 1) * C.τ * ‖ξ‖ * (D + S) := fun a b ha hb ↦
      (((abs_real_inner_le_norm _ _).trans <| mul_le_mul ((Hx.le_opNorm _).trans
        (mul_le_mul (hH_tv (ux t)) ha (norm_nonneg _) hL)) hb (norm_nonneg _)
        (by positivity)).trans_eq (show _ = C.L * (2 * C.K + 2) * (C.L + 1) * ‖ξ‖ * (D + S) *
          (C.τ * Real.sqrt C.τ) by ring)).trans
        ((mul_le_mul_of_nonneg_left hrt_bd (by positivity)).trans_eq (by ring))
    have h1 := hHx_bd (Δx - Δz) Δx hΔ_diff hΔx_bd
    have h2 : |⟪Hx Δz, Δx - Δz⟫_ℝ| ≤ C.L * (2 * C.K + 2) * (C.L + 1) * C.τ * ‖ξ‖ * (D + S) := by
      have hsym : ⟪Hx Δz, Δx - Δz⟫_ℝ = ⟪Hx (Δx - Δz), Δz⟫_ℝ := by
        dsimp only [Hx]; simp only [hessianBlock_apply, ← inner_embedImageBlock_right]
        exact (isSymmetric_fderiv_gradient ((contDiff_smoothedTVPotential (n := n) C.δ C.hε).of_le
            (by exact_mod_cast le_top)) (ux t) (embedImageBlock hm i Δz)
            (embedImageBlock hm i (Δx - Δz))).trans (real_inner_comm _ _)
      rw [hsym]; exact hHx_bd (Δx - Δz) Δz hΔ_diff hΔz_bd
    have h3 : |⟪(Hx - Hz) Δz, Δz⟫_ℝ| ≤ C.KH * (2 * C.K + 2) ^ 2 * C.τ * ‖ξ‖ ^ 2 * (D + S) :=
      ((abs_real_inner_le_norm _ _).trans <| mul_le_mul (((Hx - Hz).le_opNorm _).trans
        (mul_le_mul hHtv_lip hΔz_bd (norm_nonneg _) (mul_nonneg hKH hDS))) hΔz_bd (norm_nonneg _)
        (by positivity)).trans_eq (by
          rw [show (C.KH * (D + S) * ((2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖)) *
            ((2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖) = C.KH * (2 * C.K + 2) ^ 2 *
            (Real.sqrt C.τ) ^ 2 * ‖ξ‖ ^ 2 * (D + S) by ring, Real.sq_sqrt hτ.le])
    rw [show (t - 1 / 2) * ⟪Hx Δx, Δx⟫_ℝ - (t - 1 / 2) * ⟪Hz Δz, Δz⟫_ℝ = (t - 1 / 2) *
        (⟪Hx (Δx - Δz), Δx⟫_ℝ + ⟪Hx Δz, Δx - Δz⟫_ℝ + ⟪(Hx - Hz) Δz, Δz⟫_ℝ) by
      simp only [map_sub, sub_apply, inner_sub_left, inner_sub_right]; ring, Real.norm_eq_abs,
      abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans <|
      (add_le_add (abs_add_le _ _) le_rfl).trans ?_) (abs_nonneg _)
    have : 0 ≤ (2 * C.L * (2 * C.K + 2) * (C.L + 1)) * C.τ * ‖ξ‖ ^ 2 * (D + S) := by positivity
    have : 0 ≤ (C.KH * (2 * C.K + 2) ^ 2) * C.τ * ‖ξ‖ * (D + S) := by positivity
    dsimp only [B_tv]; linarith
  have hgx1_gz1 : ‖gx₁ - gz₁‖ ≤ C.L * D + 2 * S := by
    have h1 := (C.grad_ula_bounds i x' z').1
    rw [map_sub, show ‖imageBlock hm i (x' - z')‖ = ‖wx - wz‖ by
        simp only [x', z', map_sub, imageBlock_updateImageBlock_same],
      show C.Soff i x' z' = S from Finset.sum_congr rfl fun k hk ↦ by
        simp only [x', z', map_sub,
          imageBlock_updateImageBlock_of_ne hm (Finset.ne_of_mem_erase hk)]] at h1
    have hτLS : C.L * (C.τ * S) ≤ S := (by ring : C.L * (C.τ * S) = (C.τ * C.L) * S).trans_le <|
      (mul_le_mul_of_nonneg_right C.hτL hS).trans_eq (one_mul S)
    linarith [mul_le_mul_of_nonneg_left hwx_wz hL]
  have hh_bd : ∀ u w, ‖w - imageBlock hm i u‖ ≤ (2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖ →
      ‖imageBlock hm i (∇ C.V (updateImageBlock hm i u w)) - imageBlock hm i (∇ C.V u)‖ ≤
        C.L * (2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖ := fun u w hw ↦ by
    have h := norm_blockGrad_sub_le hm C.lam C.δ C.hε C.hA_moore C.hA_norm C.y u i w
    rw [abs_of_pos C.hlam, abs_of_nonneg C.hδ] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hw hL)).trans_eq
      (by dsimp only [L, tzL]; ring)
  have hhx_bd := hh_bd x wx hΔx_bd; have hhz_bd := hh_bd z wz hΔz_bd
  have hh_diff : ‖(gz₁ - gz₀) - (gx₁ - gx₀)‖ ≤
      (C.L * (C.L + 1) * C.τ + C.KH * (2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖) * (D + S) := by
    obtain ⟨hFdx, hFcx⟩ :=
      hasDerivAt_imageBlock_grad_line hm C.hgrad_cd i x (embedImageBlock hm i Δx)
    obtain ⟨hFdz, hFcz⟩ :=
      hasDerivAt_imageBlock_grad_line hm C.hgrad_cd i z (embedImageBlock hm i Δz)
    let F : ℝ → GridSpace m :=
      fun t ↦ imageBlock hm i (∇ C.V (uz t)) - imageBlock hm i (∇ C.V (ux t))
    rw [show (gz₁ - gz₀) - (gx₁ - gx₀) = F 1 - F 0 by
      simp only [F, ux, uz, zero_smul, add_zero, one_smul, gx₁, gx₀, gz₁, gz₀, x', z', Δx, Δz,
        updateImageBlock_def]; abel]
    refine norm_sub_le_of_hasDerivAt_inner (F :=
      F) (by positivity) (fun t ↦ (hFdz t).fun_sub (hFdx t))
      (hFcz.sub hFcx) fun t ht v hv ↦ (real_inner_le_norm v _).trans ?_
    rw [hv, one_mul, show imageBlock hm i (fderiv ℝ (∇ C.V) (uz t) (embedImageBlock hm i Δz)) -
        imageBlock hm i (fderiv ℝ (∇ C.V) (ux t) (embedImageBlock hm i Δx)) =
        (hessianBlock hm C.V (uz t) i i - hessianBlock hm C.V (ux t) i i) Δz -
          hessianBlock hm C.V (ux t) i i (Δx - Δz) by
      simp only [hessianBlock_apply, sub_apply, map_sub]; abel]
    have hH_rev : ‖hessianBlock hm C.V (uz t) i i - hessianBlock hm C.V (ux t) i i‖ ≤
        C.KH * (D + S) := by rw [norm_sub_rev]; exact hH_lip t ht
    exact (norm_sub_le _ _).trans ((add_le_add ((ContinuousLinearMap.le_opNorm _ Δz).trans
      (mul_le_mul hH_rev hΔz_bd (norm_nonneg _) (mul_nonneg hKH hDS)))
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (C.hH_diag (ux t) i) hΔ_diff
        (norm_nonneg _) hL))).trans_eq (by ring))
  have hsq_diff : (C.τ / 4) * |(‖gx₀‖ ^ 2 - ‖gx₁‖ ^ 2) - (‖gz₀‖ ^ 2 - ‖gz₁‖ ^ 2)| ≤
      (1 / 4 : ℝ) * (C.L * (2 * C.K + 2) * (2 * C.L + 3) +
        (4 * C.K + C.L * (2 * C.K + 2)) * (C.L * (C.L + 1) + C.KH * (2 * C.K + 2))) *
        C.τ * (‖ξ‖ + ‖ξ‖ ^ 2) * (D + S) := by
    have hsq_id : ∀ a b : GridSpace m, ‖a‖ ^ 2 - ‖b‖ ^ 2 = -⟪a + b, b - a⟫_ℝ := fun a b ↦ by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm b a,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    have hid : (‖gx₀‖ ^ 2 - ‖gx₁‖ ^ 2) - (‖gz₀‖ ^ 2 - ‖gz₁‖ ^ 2) =
        ⟪(gz₀ + gz₁) - (gx₀ + gx₁), gz₁ - gz₀⟫_ℝ + ⟪gx₀ + gx₁, (gz₁ - gz₀) - (gx₁ - gx₀)⟫_ℝ := by
      rw [hsq_id gx₀ gx₁, hsq_id gz₀ gz₁, inner_sub_left,
        inner_sub_right (gx₀ + gx₁) (gz₁ - gz₀) (gx₁ - gx₀)]; ring
    have hsum_diff : ‖(gz₀ + gz₁) - (gx₀ + gx₁)‖ ≤ (2 * C.L + 3) * (D + S) := by
      rw [show (gz₀ + gz₁) - (gx₀ + gx₁) = -(gx₀ - gz₀) - (gx₁ - gz₁) by abel]
      have htri : ‖-(gx₀ - gz₀) - (gx₁ - gz₁)‖ ≤ ‖gx₀ - gz₀‖ + ‖gx₁ - gz₁‖ := by
        simpa only [norm_neg] using norm_sub_le (-(gx₀ - gz₀)) (gx₁ - gz₁)
      have : 0 ≤ 2 * C.L * S := by positivity
      linarith
    have hsum_gx : Real.sqrt C.τ * ‖gx₀ + gx₁‖ ≤ (4 * C.K + C.L * (2 * C.K + 2)) * ‖ξ‖ := by
      have h1 : ‖gx₀ + gx₁‖ ≤ 2 * ‖gx₀‖ + ‖gx₁ - gx₀‖ := by
        rw [show gx₀ + gx₁ = (2 : ℝ) • gx₀ + (gx₁ - gx₀) by rw [two_smul]; abel]
        exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)])
      have h2 : Real.sqrt C.τ * ‖gx₁ - gx₀‖ ≤ C.L * (2 * C.K + 2) * ‖ξ‖ :=
        (((mul_le_mul_of_nonneg_left hhx_bd (Real.sqrt_nonneg _)).trans_eq (by
          rw [show Real.sqrt C.τ * (C.L * (2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖) =
            C.L * (2 * C.K + 2) * (Real.sqrt C.τ * Real.sqrt C.τ) * ‖ξ‖ by ring,
            Real.mul_self_sqrt hτ.le])).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left C.hτ1 (by positivity)) (norm_nonneg ξ))).trans_eq (by ring)
      linarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg C.τ)]
    have hT1 : (C.τ / 4) * |⟪(gz₀ + gz₁) - (gx₀ + gx₁), gz₁ - gz₀⟫_ℝ| ≤
        (1 / 4 : ℝ) * (C.L * (2 * C.K + 2) * (2 * C.L + 3)) * C.τ * ‖ξ‖ * (D + S) :=
      ((mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hsum_diff hhz_bd (norm_nonneg _) (by positivity))) (by positivity : 0 ≤ C.τ / 4)
        ).trans_eq (show _ = (1 / 4 : ℝ) * (C.L * (2 * C.K + 2) * (2 * C.L + 3)) * ‖ξ‖ *
          (D + S) * (C.τ * Real.sqrt C.τ) by ring)).trans
        ((mul_le_mul_of_nonneg_left hrt_bd (by positivity)).trans_eq (by ring))
    have hT2 : (C.τ / 4) * |⟪gx₀ + gx₁, (gz₁ - gz₀) - (gx₁ - gx₀)⟫_ℝ| ≤
        (1 / 4 : ℝ) * ((4 * C.K + C.L * (2 * C.K + 2)) * (C.L * (C.L + 1) + C.KH * (2 * C.K + 2))) *
          C.τ * (‖ξ‖ + ‖ξ‖ ^ 2) * (D + S) := by
      have h1 := (abs_real_inner_le_norm (gx₀ + gx₁) ((gz₁ - gz₀) - (gx₁ - gx₀))).trans
        (mul_le_mul_of_nonneg_left hh_diff (norm_nonneg _))
      have h2 : (C.τ / 4) * (‖gx₀ + gx₁‖ * ((C.L * (C.L + 1) * C.τ +
          C.KH * (2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖) * (D + S))) =
          (1 / 4 : ℝ) * (Real.sqrt C.τ * ‖gx₀ + gx₁‖) *
            (C.L * (C.L + 1) * (C.τ * Real.sqrt C.τ) + C.KH * (2 * C.K + 2) * C.τ * ‖ξ‖) *
            (D + S) := by
        calc _ = (1 / 4 : ℝ) * (Real.sqrt C.τ * Real.sqrt C.τ) * ‖gx₀ + gx₁‖ *
              ((C.L * (C.L + 1) * C.τ + C.KH * (2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖) * (D + S)) :=
              by rw [Real.mul_self_sqrt hτ.le]; ring
          _ = (1 / 4 : ℝ) * (Real.sqrt C.τ * ‖gx₀ + gx₁‖) *
              (C.L * (C.L + 1) * (C.τ * Real.sqrt C.τ) +
                C.KH * (2 * C.K + 2) * (Real.sqrt C.τ * Real.sqrt C.τ) * ‖ξ‖) * (D + S) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hτ.le]
      have h3 : C.L * (C.L + 1) * (C.τ * Real.sqrt C.τ) + C.KH * (2 * C.K + 2) * C.τ * ‖ξ‖ ≤
          (C.L * (C.L + 1) + C.KH * (2 * C.K + 2)) * C.τ * (1 + ‖ξ‖) := by
        have := mul_le_mul_of_nonneg_left hrt_bd (by positivity : 0 ≤ C.L * (C.L + 1))
        have : 0 ≤ C.L * (C.L + 1) * C.τ * ‖ξ‖ := by positivity
        have : 0 ≤ C.KH * (2 * C.K + 2) * C.τ := by positivity
        linarith
      exact (((mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C.τ / 4)).trans_eq h2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hsum_gx (by norm_num)) h3
          (by positivity) (by positivity)) hDS)).trans_eq (by ring)
    have hsum_abs : |(‖gx₀‖ ^ 2 - ‖gx₁‖ ^ 2) - (‖gz₀‖ ^ 2 - ‖gz₁‖ ^ 2)| ≤
        |⟪(gz₀ + gz₁) - (gx₀ + gx₁), gz₁ - gz₀⟫_ℝ| +
          |⟪gx₀ + gx₁, (gz₁ - gz₀) - (gx₁ - gx₀)⟫_ℝ| := hid ▸ abs_add_le _ _
    have : 0 ≤ (1 / 4 : ℝ) * (C.L * (2 * C.K + 2) * (2 * C.L + 3)) * C.τ * ‖ξ‖ ^ 2 * (D + S) :=
      by positivity
    linarith [mul_le_mul_of_nonneg_left hsum_abs (by positivity : 0 ≤ C.τ / 4)]
  rw [mlwgLogAcceptRatio_eq_sub_add_sq_diff hm C.V hτ i x wx,
    mlwgLogAcceptRatio_eq_sub_add_sq_diff hm C.V hτ i z wz]
  dsimp only [V]
  rw [smoothedPosteriorPotential_trapezoid_eq_tv hm C.lam C.δ C.hε C.A C.y x i wx,
    smoothedPosteriorPotential_trapezoid_eq_tv hm C.lam C.δ C.hε C.A C.y z i wz,
    show ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ + (C.τ / 4) * b₁) - (a₂ + (C.τ / 4) * b₂) =
      (a₁ - a₂) + (C.τ / 4) * (b₁ - b₂) from fun _ _ _ _ ↦ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (show 0 < C.τ / 4 by positivity)]
  dsimp only [gx₀, gz₀, gx₁, gz₁, x', z', V, Δx, Δz, D, S] at htv_diff hsq_diff
  dsimp only [Csm, D, S]
  linarith

private lemma one_step_three_regime_bound {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm)
    (i : Fin (n / m) × Fin (n / m)) (x z : GridSpace n)
    (ξ : GridSpace m) :
    ∫ u : ℝ, ‖imageBlock hm i
        (mlwgBlockStep hm C.V C.τ i x (ξ, u) - mlwgBlockStep hm C.V C.τ i z (ξ, u))‖
      ∂TauCeti.Probability.uniformMeasure 0 1 ≤
      (1 - C.τ * (C.lam * C.M i i)) * ‖imageBlock hm i (x - z)‖ + C.τ * C.Soff i x z +
        C.Cextra * C.τ * Real.sqrt C.τ * (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) *
          (‖imageBlock hm i (x - z)‖ + C.Soff i x z) := by
  let D := ‖imageBlock hm i (x - z)‖; let S := C.Soff i x z
  let wx := mlwgProposal hm C.V C.τ i x ξ; let wz := mlwgProposal hm C.V C.τ i z ξ
  let gx₀ := imageBlock hm i (∇ C.V x); let gz₀ := imageBlock hm i (∇ C.V z)
  let αx := mlwgAcceptProb hm C.V C.τ i x wx; let αz := mlwgAcceptProb hm C.V C.τ i z wz
  let Δx := wx - imageBlock hm i x; let Δz := wz - imageBlock hm i z
  have hL := C.hL_nn; have hK := C.hK_nn; have hCacc := C.hCacc_nn; have hCsm := C.hCsm_nn
  have hτ := C.hτ; have hD : 0 ≤ D := norm_nonneg _; have hS := C.hSoff_nn i x z
  have hDS : 0 ≤ D + S := add_nonneg hD hS
  have hαx1 : αx ≤ 1 := mlwgAcceptProb_le_one hm C.V C.τ i x wx
  have hαz1 : αz ≤ 1 := mlwgAcceptProb_le_one hm C.V C.τ i z wz
  have hmin0 : 0 ≤ min αx αz :=
    le_min (mlwgAcceptProb_nonneg hm C.V C.τ i x wx) (mlwgAcceptProb_nonneg hm C.V C.τ i z wz)
  have hmin1 := (min_le_left αx αz).trans hαx1
  have hgu := C.grad_ula_bounds i x z
  have hgx_gz : ‖gx₀ - gz₀‖ ≤ C.L * D + S := by dsimp only [gx₀, gz₀]; rw [← map_sub]; exact hgu.1
  have hwx_wz : ‖wx - wz‖ ≤ (1 - C.τ * (C.lam * C.M i i)) * D + C.τ * S := by
    rw [show wx - wz = (imageBlock hm i x - C.τ • gx₀) - (imageBlock hm i z - C.τ • gz₀) by
      simp only [wx, wz, mlwgProposal_def, gx₀, gz₀]; abel]; exact hgu.2
  have hrx := C.acceptProb_regime_bounds i x ξ; have hrz := C.acceptProb_regime_bounds i z ξ
  have hrx1 : C.K * ‖ξ‖ ≤ Real.sqrt C.τ * ‖gx₀‖ → αx = 1 := hrx.1
  have hrx2 : 1 - αx ≤ C.Cacc * C.τ * ‖ξ‖ ^ 2 := hrx.2
  have hrz1 : C.K * ‖ξ‖ ≤ Real.sqrt C.τ * ‖gz₀‖ → αz = 1 := hrz.1
  have hrz2 : 1 - αz ≤ C.Cacc * C.τ * ‖ξ‖ ^ 2 := hrz.2
  have h1m_min : 1 - min αx αz ≤ C.Cacc * C.τ * ‖ξ‖ ^ 2 := by
    rcases le_total αx αz with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;>
      [exact hrx2; exact hrz2]
  have hbase : (1 - min αx αz) * D + min αx αz * ‖wx - wz‖ ≤
      (1 - C.τ * (C.lam * C.M i i)) * D + C.τ * S +
        C.Cacc * C.L * C.τ * Real.sqrt C.τ * ‖ξ‖ ^ 2 * (D + S) := by
    have h1 := mul_le_mul_of_nonneg_left hwx_wz hmin0
    have h2 : min αx αz * (C.τ * S) ≤ C.τ * S :=
      (mul_le_mul_of_nonneg_right hmin1 (mul_nonneg hτ.le hS)).trans_eq (one_mul _)
    have h3 : (1 - min αx αz) * C.τ * (C.lam * C.M i i) * D ≤
        C.Cacc * C.L * C.τ * Real.sqrt C.τ * ‖ξ‖ ^ 2 * (D + S) := by
      have ha : (1 - min αx αz) * (C.lam * C.M i i) ≤ C.Cacc * C.τ * ‖ξ‖ ^ 2 * C.L :=
        mul_le_mul h1m_min (C.hlamM_le i)
          (mul_nonneg C.hlam.le (C.hc.le.trans (C.hM_c i))) (by positivity)
      have hb : (1 - min αx αz) * C.τ * (C.lam * C.M i i) * D ≤
          C.Cacc * C.τ * ‖ξ‖ ^ 2 * C.L * (D + S) * C.τ := by
        calc (1 - min αx αz) * C.τ * (C.lam * C.M i i) * D
            = (1 - min αx αz) * (C.lam * C.M i i) * C.τ * D := by ring
          _ ≤ (C.Cacc * C.τ * ‖ξ‖ ^ 2 * C.L) * C.τ * (D + S) :=
              mul_le_mul (mul_le_mul_of_nonneg_right ha hτ.le) (le_add_of_nonneg_right hS)
                hD (by positivity)
          _ = C.Cacc * C.τ * ‖ξ‖ ^ 2 * C.L * (D + S) * C.τ := by ring
      exact (hb.trans (mul_le_mul_of_nonneg_left (le_sqrt_of_le_one hτ.le C.hτ1)
        (by positivity : 0 ≤ C.Cacc * C.τ * ‖ξ‖ ^ 2 * C.L * (D + S)))).trans_eq (by ring)
    linarith
  have hstrad_bd : ∀ {u v : GridSpace n} {αu : ℝ},
      ‖imageBlock hm i (∇ C.V v) - imageBlock hm i (∇ C.V u)‖ ≤ C.L * D + S →
      Real.sqrt C.τ * ‖imageBlock hm i (∇ C.V u)‖ < C.K * ‖ξ‖ →
      2 * C.K * ‖ξ‖ < Real.sqrt C.τ * ‖imageBlock hm i (∇ C.V v)‖ →
      1 - αu ≤ C.Cacc * C.τ * ‖ξ‖ ^ 2 →
      (1 - αu) * ‖mlwgProposal hm C.V C.τ i v ξ - imageBlock hm i v‖ ≤
        (C.Csm * (2 * C.K + 2) + 3 * C.Cacc * (C.L + 1)) *
          C.τ * Real.sqrt C.τ * (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) * (D + S) := fun {u v αu} hdiff hu hv h1u ↦ by
    let gu := imageBlock hm i (∇ C.V u); let gv := imageBlock hm i (∇ C.V v)
    have hdiff_rt :=
      mul_le_mul_of_nonneg_left ((norm_sub_norm_le gv gu).trans hdiff) (Real.sqrt_nonneg C.τ)
    have hKY : C.K * ‖ξ‖ ≤ Real.sqrt C.τ * (C.L * D + S) := by linarith
    have hgv : Real.sqrt C.τ * ‖gv‖ ≤ 2 * (Real.sqrt C.τ * (C.L * D + S)) := by linarith
    have h1 : C.τ * ‖gv‖ ≤ 2 * C.τ * (C.L * D + S) := by
      rw [show C.τ * ‖gv‖ = Real.sqrt C.τ * (Real.sqrt C.τ * ‖gv‖) by
        rw [← mul_assoc, Real.mul_self_sqrt hτ.le]]
      exact (mul_le_mul_of_nonneg_left hgv (Real.sqrt_nonneg _)).trans_eq
        (by rw [show Real.sqrt C.τ * (2 * (Real.sqrt C.τ * (C.L * D + S))) =
          2 * (Real.sqrt C.τ * Real.sqrt C.τ) * (C.L * D + S) by ring, Real.mul_self_sqrt hτ.le])
    have h2 : Real.sqrt (2 * C.τ) * ‖ξ‖ ≤ C.τ * (C.L * D + S) :=
      (((mul_le_mul_of_nonneg_right (sqrt_two_mul_le hτ.le) (norm_nonneg ξ)).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right C.hK_ge2 (norm_nonneg ξ)) (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hKY (Real.sqrt_nonneg _)))).trans_eq
        (by rw [← mul_assoc, Real.mul_self_sqrt hτ.le])
    have hΔv : ‖mlwgProposal hm C.V C.τ i v ξ - imageBlock hm i v‖ ≤
        3 * C.τ * (C.L + 1) * (D + S) := by
      rw [show mlwgProposal hm C.V C.τ i v ξ - imageBlock hm i v =
        (-C.τ) • gv + Real.sqrt (2 * C.τ) • ξ by simp only [mlwgProposal_def, gv, neg_smul]; abel]
      have htri := norm_neg_smul_add_sqrt_smul_le hτ.le gv ξ
      have := mul_nonneg hL hS
      exact (htri.trans (by linarith : _ ≤ 3 * C.τ * (C.L * D + S))).trans <|
        (mul_le_mul_of_nonneg_left (by linarith : C.L * D + S ≤ (C.L + 1) * (D + S))
          (by positivity)).trans_eq (by ring)
    have hprod : (1 - αu) * ‖mlwgProposal hm C.V C.τ i v ξ - imageBlock hm i v‖ ≤
        3 * C.Cacc * (C.L + 1) * C.τ * Real.sqrt C.τ * ‖ξ‖ ^ 2 * (D + S) :=
      ((mul_le_mul h1u hΔv (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_sqrt_of_le_one hτ.le C.hτ1)
          hτ.le) (by positivity : 0 ≤ 3 * C.Cacc * (C.L + 1) * ‖ξ‖ ^ 2 * (D + S))).trans_eq
          (by ring)
    have : 0 ≤ C.Csm * (2 * C.K + 2) * C.τ * Real.sqrt C.τ * (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) * (D + S) :=
      by positivity
    have : 0 ≤ 3 * C.Cacc * (C.L + 1) * C.τ * Real.sqrt C.τ * ‖ξ‖ ^ 3 * (D + S) := by positivity
    linarith
  have hT3 : |αx - αz| * (if αz ≤ αx then ‖Δx‖ else ‖Δz‖) ≤
      (C.Csm * (2 * C.K + 2) + 3 * C.Cacc * (C.L + 1)) *
        C.τ * Real.sqrt C.τ * (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) * (D + S) := by
    by_cases hlg : C.K * ‖ξ‖ ≤ Real.sqrt C.τ * ‖gx₀‖ ∧ C.K * ‖ξ‖ ≤ Real.sqrt C.τ * ‖gz₀‖
    · rw [hrx1 hlg.1, hrz1 hlg.2, sub_self, abs_zero, zero_mul]; positivity
    · by_cases hsm : Real.sqrt C.τ * ‖gx₀‖ ≤ 2 * C.K * ‖ξ‖ ∧
          Real.sqrt C.τ * ‖gz₀‖ ≤ 2 * C.K * ‖ξ‖
      · have hα_diff : |αx - αz| ≤ C.Csm * C.τ * (‖ξ‖ + ‖ξ‖ ^ 2) * (D + S) := by
          simpa only [αx, αz, wx, wz, mlwgAcceptProb_def] using
            (abs_min_one_exp_sub_le _ _).trans (C.small_regime_logAccept_diff i x z ξ hsm.1 hsm.2)
        have hite_bd : (if αz ≤ αx then ‖Δx‖ else ‖Δz‖) ≤ (2 * C.K + 2) * Real.sqrt C.τ * ‖ξ‖ :=
          by split_ifs <;> [exact C.hΔ_small_bd i x ξ hsm.1; exact C.hΔ_small_bd i z ξ hsm.2]
        have hmul := (mul_le_mul hα_diff hite_bd (by split_ifs <;> exact norm_nonneg _)
          (by positivity)).trans_eq (show _ = C.Csm * (2 * C.K + 2) * C.τ * Real.sqrt C.τ *
          (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) * (D + S) by ring)
        have : 0 ≤ 3 * C.Cacc * (C.L + 1) * C.τ * Real.sqrt C.τ * (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) * (D + S) :=
          by positivity
        linarith
      · have hstrad : (Real.sqrt C.τ * ‖gx₀‖ < C.K * ‖ξ‖ ∧ 2 * C.K * ‖ξ‖ < Real.sqrt C.τ * ‖gz₀‖) ∨
            (Real.sqrt C.τ * ‖gz₀‖ < C.K * ‖ξ‖ ∧ 2 * C.K * ‖ξ‖ < Real.sqrt C.τ * ‖gx₀‖) := by
          by_contra hcon; push Not at hlg hsm hcon
          by_cases hx1 : C.K * ‖ξ‖ ≤ Real.sqrt C.τ * ‖gx₀‖
          · exact absurd ((hlg hx1).le.trans (by linarith [mul_nonneg hK (norm_nonneg ξ)]))
              (not_le.mpr (hsm (hcon.2 (hlg hx1))))
          · push Not at hx1
            exact absurd (hcon.1 hx1)
              (not_le.mpr (hsm (hx1.le.trans (by linarith [mul_nonneg hK (norm_nonneg ξ)]))))
        rcases hstrad with ⟨hx_lt, hz_gt⟩ | ⟨hz_lt, hx_gt⟩
        · have hαz_eq : αz = 1 := hrz1 (by linarith [mul_nonneg hK (norm_nonneg ξ)])
          by_cases hle : αz ≤ αx
          · rw [le_antisymm hαx1 (hαz_eq ▸ hle), hαz_eq, sub_self, abs_zero, zero_mul]; positivity
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, hαz_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr hαx1)]
            exact hstrad_bd (by rw [norm_sub_rev]; exact hgx_gz) hx_lt hz_gt hrx2
        · have hαx_eq : αx = 1 := hrx1 (by linarith [mul_nonneg hK (norm_nonneg ξ)])
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hαx_eq.symm ▸ hαz1) h, hαx_eq,
            abs_of_nonneg (sub_nonneg.mpr hαz1)]
          exact hstrad_bd hgx_gz hz_lt hx_gt hrz2
  have hunif := integral_uniform_mlwgBlockStep_sub_le hm C.V C.τ i x z ξ
  have : 0 ≤ C.Cacc * C.L * C.τ * Real.sqrt C.τ * ‖ξ‖ ^ 3 * (D + S) := by positivity
  have hsum_eq : C.Cacc * C.L * C.τ * Real.sqrt C.τ * (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) * (D + S) +
      (C.Csm * (2 * C.K + 2) + 3 * C.Cacc * (C.L + 1)) *
        C.τ * Real.sqrt C.τ * (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) * (D + S) =
      C.Cextra * C.τ * Real.sqrt C.τ * (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) * (D + S) := by
    dsimp only [Cextra, tzCextra, Csm, KH, Cacc, K, L, tzL]; ring
  linarith

private lemma one_step_expected_contraction {n m : ℕ} {hm : m ∣ n} (C : CouplingCtx hm)
    (i : Fin (n / m) × Fin (n / m)) (x z : GridSpace n) :
    let M₂₃ := ∫ ξ : GridSpace m, (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) ∂stdGaussian (GridSpace m)
    let η := C.Cextra * Real.sqrt C.τ * M₂₃
    Integrable (fun q : GridSpace m × ℝ ↦
        blkD hm i (mlwgBlockStep hm C.V C.τ i x q, mlwgBlockStep hm C.V C.τ i z q))
      (mlwgStepNoiseMeasure m) ∧
    ∫ q : GridSpace m × ℝ,
        blkD hm i (mlwgBlockStep hm C.V C.τ i x q, mlwgBlockStep hm C.V C.τ i z q)
      ∂mlwgStepNoiseMeasure m ≤
      (1 - C.τ * (C.lam * C.M i i - η)) * ‖imageBlock hm i (x - z)‖ +
        ∑ k ∈ Finset.univ.erase i, C.τ * ((1 + η) * C.b₀ i k) * ‖imageBlock hm k (x - z)‖ := by
  intro M₂₃ η
  have hV_c := (contDiff_smoothedPosteriorPotential C.lam C.δ C.hε C.A C.y).continuous
  have hF_m : Measurable (fun q : GridSpace m × ℝ ↦
      blkD hm i (mlwgBlockStep hm C.V C.τ i x q, mlwgBlockStep hm C.V C.τ i z q)) :=
    ((imageBlock hm i).continuous.measurable.comp
      ((measurable_mlwgBlockStep hm hV_c.measurable C.hgrad_cd.continuous.measurable C.τ i x).sub
        (measurable_mlwgBlockStep hm hV_c.measurable
          C.hgrad_cd.continuous.measurable C.τ i z))).norm
  let Cxz := ‖imageBlock hm i x‖ + ‖imageBlock hm i z‖ +
    C.τ * ‖imageBlock hm i (∇ C.V x)‖ + C.τ * ‖imageBlock hm i (∇ C.V z)‖
  have h1 : Integrable (fun ξ : GridSpace m ↦ ‖ξ‖) (stdGaussian (GridSpace m)) := by
    simpa using integrable_norm_pow_stdGaussian (E := GridSpace m) 1
  have hdom : Integrable (fun q : GridSpace m × ℝ ↦ Cxz + 2 * Real.sqrt (2 * C.τ) * ‖q.1‖)
      (mlwgStepNoiseMeasure m) := by
    rw [mlwgStepNoiseMeasure_def]
    exact (integrable_const Cxz).add ((h1.const_mul (2 * Real.sqrt (2 * C.τ))).comp_fst _)
  have hF_int : Integrable (fun q : GridSpace m × ℝ ↦
      blkD hm i (mlwgBlockStep hm C.V C.τ i x q, mlwgBlockStep hm C.V C.τ i z q))
      (mlwgStepNoiseMeasure m) := hdom.mono' hF_m.aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by
      rw [blkD_def, Real.norm_of_nonneg (norm_nonneg _), map_sub]
      have hbd : ∀ u, ‖imageBlock hm i (mlwgBlockStep hm C.V C.τ i u q)‖ ≤
          ‖imageBlock hm i u‖ + C.τ * ‖imageBlock hm i (∇ C.V u)‖ + Real.sqrt (2 * C.τ) * ‖q.1‖ :=
        fun u ↦ by
          rw [imageBlock_mlwgBlockStep_same]; split_ifs
          · rw [mlwgProposal_def]
            exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans_eq <| by
              rw [norm_smul, Real.norm_of_nonneg C.hτ.le, norm_smul,
                Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          · linarith [mul_nonneg C.hτ.le (norm_nonneg (imageBlock hm i (∇ C.V u))),
              mul_nonneg (Real.sqrt_nonneg (2 * C.τ)) (norm_nonneg q.1)]
      exact (norm_sub_le _ _).trans (by dsimp only [Cxz]; linarith [hbd x, hbd z]))
  have hF_int' : Integrable (fun q : GridSpace m × ℝ ↦
      blkD hm i (mlwgBlockStep hm C.V C.τ i x q, mlwgBlockStep hm C.V C.τ i z q))
      ((stdGaussian (GridSpace m)).prod (TauCeti.Probability.uniformMeasure 0 1)) := by
    rwa [← mlwgStepNoiseMeasure_def]
  have h23 : Integrable (fun ξ : GridSpace m ↦ C.Cextra * C.τ * Real.sqrt C.τ *
      (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) * (‖imageBlock hm i (x - z)‖ + C.Soff i x z))
      (stdGaussian (GridSpace m)) :=
    (((integrable_norm_pow_stdGaussian (E := GridSpace m) 2).add
      (integrable_norm_pow_stdGaussian (E := GridSpace m) 3)).const_mul _).mul_const _
  refine ⟨hF_int, ?_⟩
  rw [mlwgStepNoiseMeasure_def, integral_prod _ hF_int']
  refine (integral_mono hF_int'.integral_prod_left ((integrable_const _).add h23)
    fun ξ ↦ C.one_step_three_regime_bound i x z ξ).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) h23, integral_const, probReal_univ, one_smul,
    integral_mul_const, integral_const_mul, show ∑ k ∈ Finset.univ.erase i,
      C.τ * ((1 + η) * C.b₀ i k) * ‖imageBlock hm k (x - z)‖ = C.τ * (1 + η) * C.Soff i x z by
    dsimp only [Soff]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  dsimp only [η]; ring

end CouplingCtx

private lemma list_erase_split_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l l₁ l₂ : List ι) (i : ι) (hl_nd : l.Nodup) (hl_all : ∀ k, k ∈ l)
    (hsplit : l = l₁ ++ i :: l₂) (f g : ι → ℝ) :
    ∑ k ∈ Finset.univ.erase i, (if k ∈ l₁ then f k else g k) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i), f k +
      ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf i < l.idxOf k), g k := by
  have hi : i ∉ l₁ := fun h ↦
    (List.nodup_append.mp (hsplit ▸ hl_nd)).2.2 i h i List.mem_cons_self rfl
  have hmem : ∀ k, k ∈ l₁ ↔ l.idxOf k < l.idxOf i := fun k ↦ by
    rw [hsplit, List.idxOf_append_of_notMem hi, List.idxOf_cons_self, add_zero]
    exact ⟨fun hk ↦ (List.idxOf_append_of_mem hk) ▸ List.idxOf_lt_length_of_mem hk,
      fun h ↦ by by_contra hnk; rw [List.idxOf_append_of_notMem hnk] at h; omega⟩
  have hinj : ∀ {j k : ι}, l.idxOf j = l.idxOf k → j = k := fun {j k} he ↦ by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hl_all j)),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hl_all k))]; congr 1
  rw [Finset.sum_ite]; congr 1 <;>
    refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl <;>
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, hmem]
  · exact ⟨And.right, fun h ↦ ⟨fun he ↦ by subst he; exact lt_irrefl _ h, h⟩⟩
  · exact ⟨fun ⟨hn, h⟩ ↦ by have : l.idxOf k ≠ l.idxOf i := fun e ↦ hn (hinj e); omega,
      fun h ↦ ⟨fun he ↦ by subst he; exact lt_irrefl _ h, not_lt.mpr h.le⟩⟩

private lemma coupledListLaw_cycle_contraction {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ κ' M_tot M_off ρ : ℝ}
    {a : Fin (n / m) × Fin (n / m) → ℝ} {b : (Fin (n / m) × Fin (n / m)) → _ → ℝ}
    (hb_sym : ∀ i j, b i j = b j i) (hb_nn : ∀ i j, 0 ≤ b i j) (ha_nn : ∀ i, 0 ≤ a i)
    (ha_le : ∀ i, a i ≤ M_tot) (hoff_le : ∀ i, ∑ k ∈ Finset.univ.erase i, b i k ≤ M_off)
    (hdom : ∀ i, ∑ k ∈ Finset.univ.erase i, b i k + κ' ≤ a i) (hκ' : 0 < κ') (hτ : 0 < τ)
    (hτ_tot : τ * M_tot ≤ 1 / 2) (hτ_off : τ * M_off ≤ 1 / 2) (hρ : 0 ≤ ρ)
    (hρ_le : ρ ≤ κ' - 4 * τ * M_off * M_tot)
    (hstep_all : ∀ i x z, Integrable (fun q : GridSpace m × ℝ ↦ blkD hm i
        (mlwgBlockStep hm V τ i x q, mlwgBlockStep hm V τ i z q)) (mlwgStepNoiseMeasure m) ∧
      ∫ q : GridSpace m × ℝ, blkD hm i (mlwgBlockStep hm V τ i x q, mlwgBlockStep hm V τ i z q)
        ∂mlwgStepNoiseMeasure m ≤ (1 - τ * a i) * ‖imageBlock hm i (x - z)‖ +
          ∑ k ∈ Finset.univ.erase i, τ * b i k * ‖imageBlock hm k (x - z)‖)
    (γ₀ : Measure (GridSpace n × GridSpace n)) [IsProbabilityMeasure γ₀]
    (hγ₀_int : ∀ j, Integrable (blkD hm j) γ₀) (k : ℕ) :
    (∀ j, Integrable (fun p : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ) ↦
        ‖imageBlock hm j (mlwgCycleIter hm V τ k p.1.1 p.2 -
          mlwgCycleIter hm V τ k p.1.2 p.2)‖) (γ₀.prod (mlwgNoiseStreamMeasure m))) ∧
    ∑ j, (∫ p : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ), ‖imageBlock hm j
        (mlwgCycleIter hm V τ k p.1.1 p.2 - mlwgCycleIter hm V τ k p.1.2 p.2)‖
      ∂(γ₀.prod (mlwgNoiseStreamMeasure m))) ^ 2 ≤
      (1 - τ * ρ) ^ (2 * k) * ∑ j, (∫ p, blkD hm j p ∂γ₀) ^ 2 := by
  let blocks := mlwgCanonicalBlocks n m
  let γk : ℕ → Measure (GridSpace n × GridSpace n) :=
    fun r ↦ coupledListLaw hm V τ ((List.replicate r blocks).flatten) γ₀
  have hcycle_ind : ∀ r : ℕ, IsProbabilityMeasure (γk r) ∧ (∀ j, Integrable (blkD hm j) (γk r)) ∧
      ∑ j, (∫ p, blkD hm j p ∂γk r) ^ 2 ≤
        (1 - τ * ρ) ^ (2 * r) * ∑ j, (∫ p, blkD hm j p ∂γ₀) ^ 2 := fun r ↦ by
    induction r with
    | zero =>
      exact ⟨by rw [show γk 0 = γ₀ from coupledListLaw_nil hm V τ γ₀]; infer_instance,
        fun j ↦ by rw [show γk 0 = γ₀ from coupledListLaw_nil hm V τ γ₀]; exact hγ₀_int j,
        by simp [γk, coupledListLaw_nil]⟩
    | succ r ih =>
      obtain ⟨_, hint_r, hbd_r⟩ := ih
      have hsucc : γk (r + 1) = coupledListLaw hm V τ blocks (γk r) := by
        dsimp only [γk]; rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
          coupledListLaw_append hm hV hGradV τ]
      obtain ⟨hprob_s, hint_s, _, hgs⟩ := coupledListLaw_nodup_gaussSeidel hm hV hGradV
        hstep_all blocks (nodup_mlwgCanonicalBlocks n m) (γk r) hint_r
      rw [← hsucc] at hprob_s hint_s hgs; refine ⟨hprob_s, hint_s, ?_⟩
      let u := fun j ↦ ∫ p, blkD hm j p ∂γk (r + 1); let v := fun j ↦ ∫ p, blkD hm j p ∂γk r
      refine ((gaussSeidel_ell2_contraction blocks (nodup_mlwgCanonicalBlocks n m)
        mem_mlwgCanonicalBlocks hb_sym hb_nn ha_nn ha_le hoff_le hdom hκ' hτ hτ_tot hτ_off hρ
        hρ_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_).trans
        (mul_le_mul_of_nonneg_left hbd_r (sq_nonneg _))).trans_eq
        (by rw [← mul_assoc, ← pow_add]; congr 2; omega)
      rcases List.append_of_mem (mem_mlwgCanonicalBlocks i) with ⟨l₁, l₂, hsplit⟩
      have h1 := hgs l₁ i l₂ hsplit
      rw [Finset.sum_congr rfl fun j _ ↦ show τ * b i j * (if j ∈ l₁ then u j else v j) =
          if j ∈ l₁ then τ * b i j * u j else τ * b i j * v j by split_ifs <;> rfl,
        list_erase_split_sum blocks l₁ l₂ i (nodup_mlwgCanonicalBlocks n m)
          mem_mlwgCanonicalBlocks hsplit] at h1
      dsimp only [u, v] at h1; simp_rw [blkD_def] at h1 ⊢; linarith
  let Ψ := fun q : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ) ↦
    (mlwgListStep hm V τ ((List.replicate k blocks).flatten) q.1.1 q.2,
     mlwgListStep hm V τ ((List.replicate k blocks).flatten) q.1.2 q.2)
  have hΨ := measurable_coupledPair
    (measurable_uncurry_mlwgListStep hm hV hGradV τ ((List.replicate k blocks).flatten))
  have hm_j : ∀ j, Measurable (blkD hm j) := fun j ↦
    ((imageBlock hm j).continuous.comp (continuous_fst.sub continuous_snd)).norm.measurable
  have hmap : ∀ j, Integrable (fun p ↦ ‖imageBlock hm j (mlwgCycleIter hm V τ k p.1.1 p.2 -
        mlwgCycleIter hm V τ k p.1.2 p.2)‖) (γ₀.prod (mlwgNoiseStreamMeasure m)) ∧
      ∫ p, ‖imageBlock hm j (mlwgCycleIter hm V τ k p.1.1 p.2 -
          mlwgCycleIter hm V τ k p.1.2 p.2)‖ ∂(γ₀.prod (mlwgNoiseStreamMeasure m)) =
        ∫ p, blkD hm j p ∂γk k := fun j ↦ by
    have heq : (blkD hm j ∘ Ψ) = fun p ↦ ‖imageBlock hm j
        (mlwgCycleIter hm V τ k p.1.1 p.2 - mlwgCycleIter hm V τ k p.1.2 p.2)‖ :=
      funext fun p ↦ by
        simp only [Function.comp_apply, Ψ, mlwgCycleIter_def, blocks]; rw [blkD_def]
    refine ⟨heq ▸ (integrable_map_measure (f := Ψ) (g := blkD hm j)
      (hm_j j).aestronglyMeasurable hΨ.aemeasurable).mp ((hcycle_ind k).2.1 j), ?_⟩
    rw [show γk k = (γ₀.prod (mlwgNoiseStreamMeasure m)).map Ψ from
        coupledListLaw_def _ _ _ _ _,
      integral_map (φ := Ψ) (f := blkD hm j) hΨ.aemeasurable (hm_j j).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [Ψ, mlwgCycleIter_def, blocks]; rw [blkD_def])
  exact ⟨fun j ↦ (hmap j).1, by simpa only [fun j ↦ (hmap j).2] using (hcycle_ind k).2.2⟩

private lemma exists_tau_zero_bounds (m : ℕ) {lam CA c L C_extra : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hCex : 0 ≤ C_extra) :
    let M_tot : ℝ := 9 * lam * CA ^ 2; let M_off : ℝ := 2 * M_tot
    let M₂₃ : ℝ := ∫ ξ : GridSpace m, (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) ∂stdGaussian (GridSpace m)
    ∃ τ₀ > 0, (∀ τ, 0 < τ → τ ≤ τ₀ → lam * c * τ / 4 < 1) ∧ ∀ τ, 0 < τ → τ ≤ τ₀ →
      τ ≤ 1 ∧ τ * L ≤ 1 ∧ τ * L ^ 2 ≤ lam * c / 4 ∧ τ * M_off ≤ 1 / 2 ∧
      τ * M_tot ≤ 1 / 2 ∧ 4 * τ * M_off * M_tot ≤ lam * c / 8 ∧
      0 ≤ C_extra * Real.sqrt τ * M₂₃ ∧
      (C_extra * Real.sqrt τ * M₂₃) * (1 + M_tot) ≤ lam * c / 8 ∧
      C_extra * Real.sqrt τ * M₂₃ ≤ 1 := by
  intro M_tot M_off M₂₃; have hμ := mul_pos hlam hc
  have hM₂₃ : 0 ≤ M₂₃ :=
    integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 3)
  have hMtot : 0 ≤ M_tot := by positivity
  let B₁ : ℝ := max 1 (max (2 * L) (max (4 * L ^ 2 / (lam * c))
    (max (lam * c / 2) (max (4 * M_off) (32 * M_off * M_tot / (lam * c))))))
  have hB₁ : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let D_eta : ℝ := C_extra * M₂₃ * (1 + M_tot) + C_extra * M₂₃ + 1
  have hDeta : 0 < D_eta := by dsimp only [D_eta]; nlinarith [mul_nonneg hCex hM₂₃]
  let r_eta : ℝ := min (1 / D_eta) (lam * c / (8 * D_eta))
  have hr_eta : 0 < r_eta :=
    lt_min (div_pos zero_lt_one hDeta) (div_pos hμ (mul_pos (by norm_num) hDeta))
  let τ₀ : ℝ := min (1 / B₁) (r_eta ^ 2)
  have hτB : ∀ {τ x : ℝ}, 0 < τ → τ ≤ τ₀ → x ≤ B₁ → τ * x ≤ 1 := fun hτ hle hx ↦
    (mul_le_mul_of_nonneg_left hx hτ.le).trans <| (mul_le_mul_of_nonneg_right
      (hle.trans (min_le_left _ _)) hB₁.le).trans_eq (div_mul_cancel₀ 1 hB₁.ne')
  refine ⟨τ₀, lt_min (div_pos zero_lt_one hB₁) (sq_pos_of_pos hr_eta),
    fun τ hτ hle ↦ by linarith [hτB hτ hle (x := lam * c / 2) (by simp [B₁])], fun τ hτ hle ↦ ?_⟩
  have hrt : Real.sqrt τ ≤ r_eta := by
    simpa [Real.sqrt_sq hr_eta.le] using Real.sqrt_le_sqrt (hle.trans (min_le_right _ _))
  have hdiv : ∀ {x d : ℝ}, 0 < d → x / d ≤ B₁ → τ * x ≤ d := fun {x d} hd hx ↦ by
    have h := hτB hτ hle hx; rw [← mul_div_assoc] at h; exact (div_le_one hd).mp h
  have h_off : τ * M_off ≤ 1 / 2 := by linarith [hτB hτ hle (x := 4 * M_off) (by simp [B₁])]
  have hrtD : Real.sqrt τ * D_eta ≤ 1 := (mul_le_mul_of_nonneg_right
    (hrt.trans (min_le_left _ _)) hDeta.le).trans_eq (div_mul_cancel₀ 1 hDeta.ne')
  have hrtD2 : Real.sqrt τ * D_eta ≤ lam * c / 8 := (mul_le_mul_of_nonneg_right
    (hrt.trans (min_le_right _ _)) hDeta.le).trans_eq (by field_simp [hDeta.ne'])
  refine ⟨by linarith [hτB hτ hle (x := 1) (by simp [B₁])],
    by linarith [hτB hτ hle (x := 2 * L) (by simp [B₁])],
    by have := hdiv hμ (show 4 * L ^ 2 / (lam * c) ≤ B₁ by simp [B₁]); linarith,
    h_off, by dsimp only [M_off] at h_off; linarith,
    by have := hdiv hμ (show 32 * M_off * M_tot / (lam * c) ≤ B₁ by simp [B₁]); linarith,
    mul_nonneg (mul_nonneg hCex (Real.sqrt_nonneg τ)) hM₂₃,
    by dsimp only [D_eta] at hrtD2; nlinarith [Real.sqrt_nonneg τ, mul_nonneg hCex hM₂₃],
    by dsimp only [D_eta] at hrtD; nlinarith [Real.sqrt_nonneg τ, mul_nonneg hCex hM₂₃]⟩

/-- **Proposition 4.2 (Synchronous-Coupling Contraction)**: Under Moore block sparsity, uniform
block norm bound `CA`, `c`-diagonal block dominance of `Aᵀ * A`, and the smoothness-to-data
threshold `lam / δ ≥ 64 * m / (c * √ε)`, there exists a dimension-independent step-size ceiling
`τ₀ > 0` (independent of `n`, `A`, `y`) such that for every `0 < τ ≤ τ₀`:
(a) each single-block synchronously coupled MLwG update contracts in conditional expectation with
    symmetric off-diagonal couplings and strict diagonal dominance margin `(3 / 8) * lam * c`;
(b) `k` full MLwG sweeps driven by a shared i.i.d. noise stream contract the squared `ℓ₂` norm of
    expected blockwise distances at rate `(1 - lam * c * τ / 4) ^ (2 * k)`. -/
theorem exists_tau_zero_synchronous_coupling_contraction (m : ℕ) {lam CA δ ε c : ℝ}
    (hlam : 0 < lam) (hCA : 0 ≤ CA) (hδ : 0 < δ) (hε : 0 < ε) (hc : 0 < c)
    (hdom_ratio : 64 * (m : ℝ) / (c * Real.sqrt ε) ≤ lam / δ) :
    ∃ τ₀ > 0, (∀ τ, 0 < τ → τ ≤ τ₀ → lam * c * τ / 4 < 1) ∧
      ∀ {n : ℕ} (hm : m ∣ n), 0 < n →
        ∀ {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {y : GridSpace n},
        HasMooreBlockSparsity hm A →
        (∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA) →
        IsBlockDiagDominant hm c (Aᵀ * A) →
        ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
          let V := smoothedPosteriorPotential lam δ ε A y
          (∃ (a : Fin (n / m) × Fin (n / m) → ℝ)
             (b : Fin (n / m) × Fin (n / m) → Fin (n / m) × Fin (n / m) → ℝ),
            (∀ i j, b i j = b j i) ∧ (∀ i j, 0 ≤ b i j) ∧ (∀ i, 0 ≤ a i) ∧
            (∀ i, ∑ k ∈ Finset.univ.erase i, b i k + (3 / 8 : ℝ) * lam * c ≤ a i) ∧
            ∀ i x z,
              ∫ q : GridSpace m × ℝ,
                  ‖imageBlock hm i (mlwgBlockStep hm V τ i x q - mlwgBlockStep hm V τ i z q)‖
                ∂mlwgStepNoiseMeasure m ≤
                (1 - τ * a i) * ‖imageBlock hm i (x - z)‖ +
                  ∑ k ∈ Finset.univ.erase i, τ * b i k * ‖imageBlock hm k (x - z)‖) ∧
          ∀ (γ₀ : Measure (GridSpace n × GridSpace n)) [IsProbabilityMeasure γ₀],
            (∀ j, Integrable (fun p : GridSpace n × GridSpace n ↦
              ‖imageBlock hm j (p.1 - p.2)‖) γ₀) →
            ∀ k : ℕ,
              (∀ j, Integrable (fun p : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ) ↦
                ‖imageBlock hm j (mlwgCycleIter hm V τ k p.1.1 p.2 -
                  mlwgCycleIter hm V τ k p.1.2 p.2)‖)
                (γ₀.prod (mlwgNoiseStreamMeasure m))) ∧
              ∑ j, (∫ p : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ),
                ‖imageBlock hm j (mlwgCycleIter hm V τ k p.1.1 p.2 -
                  mlwgCycleIter hm V τ k p.1.2 p.2)‖
                ∂(γ₀.prod (mlwgNoiseStreamMeasure m))) ^ 2 ≤
                (1 - lam * c * τ / 4) ^ (2 * k) *
                  ∑ j, (∫ p : GridSpace n × GridSpace n,
                    ‖imageBlock hm j (p.1 - p.2)‖ ∂γ₀) ^ 2 := by
  obtain ⟨C₃, hC₃, hLip⟩ := exists_lipschitz_smoothNormHessianCLM
  obtain ⟨τ₀, hτ₀_pos, hτ_half, hτ_all⟩ := exists_tau_zero_bounds m (CA := CA)
    (L := tzL lam CA δ ε) (C_extra := tzCextra m lam CA δ ε c C₃) hlam hc
    (by dsimp only [tzCextra, tzL]; positivity)
  have hμ_pos := mul_pos hlam hc; let M_tot : ℝ := 9 * lam * CA ^ 2
  have hMtot_nn : 0 ≤ M_tot := mul_nonneg (mul_nonneg (by norm_num) hlam.le) (pow_nonneg hCA 2)
  refine ⟨τ₀, hτ₀_pos, hτ_half, fun {n} hm hn {A y} hA_moore hA_norm hBDD {τ} hτ hτ_le ↦ ?_⟩
  intro V
  obtain ⟨hτ1, hτL, hτL2, hτ_off, hτ_tot, _, hη_nn, hη_bd1, hη_le1⟩ := hτ_all τ hτ hτ_le
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rcases hm with ⟨q, rfl⟩; simp [h0] at hn
  have hratio : 64 * (m : ℝ) * δ / Real.sqrt ε ≤ lam * c := by
    have h1 := mul_le_mul_of_nonneg_right hdom_ratio (mul_nonneg hδ.le hc.le)
    rw [show 64 * (m : ℝ) / (c * Real.sqrt ε) * (δ * c) = 64 * (m : ℝ) * δ / Real.sqrt ε by
      field_simp [hc.ne', (Real.sqrt_pos.mpr hε).ne'],
      show (lam / δ) * (δ * c) = lam * c by field_simp [hδ.ne']] at h1; exact h1
  have hδ_le : δ / Real.sqrt ε ≤ lam * c / 64 := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_pos : (1 : ℝ) ≤ m)
      (div_nonneg hδ.le (Real.sqrt_nonneg ε))
    linarith [(by ring : (m : ℝ) * (δ / Real.sqrt ε) = (64 * (m : ℝ) * δ / Real.sqrt ε) / 64)]
  obtain ⟨_, _, M, hM_sym, hM_psd, hM_off, hM_dom⟩ :=
    (isBlockDiagDominant_iff hm c (Aᵀ * A)).mp hBDD
  have hM_diag : ∀ i u, M i i * ‖u‖ ^ 2 ≤
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i i) u⟫_ℝ := fun i u ↦ by
    have hnn := (hM_psd i).dotProduct_mulVec_nonneg u.ofLp
    rw [star_trivial, ← Matrix.inner_toEuclideanCLM (matrixBlock hm (Aᵀ * A) i i - M i i • 1)
      u u] at hnn
    simp only [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hnn; linarith
  have hM_c : ∀ i, c ≤ M i i := fun i ↦ (le_add_of_nonneg_left (Finset.sum_nonneg fun k hk ↦
    (norm_nonneg _).trans (hM_off i k (Finset.ne_of_mem_erase hk).symm))).trans (hM_dom i)
  have hM_le : ∀ i, M i i ≤ 9 * CA ^ 2 := fun i ↦ (diag_le_opNorm_matrixBlock hm hm_pos
    (hM_psd i)).trans (hA_moore.norm_matrixBlock_transpose_mul_self_le hm hA_norm i i)
  let Cctx : CouplingCtx hm := ⟨hm_pos, lam, CA, δ, ε, c, C₃, τ, hlam, hδ.le, hε, hc, hC₃,
    hτ, hτ1, hδ_le, hLip, A, y, hA_moore, hA_norm, M, hM_diag, hM_off, hM_c, hM_le, hτL, hτL2⟩
  let η : ℝ := Cctx.Cextra * Real.sqrt τ *
    ∫ ξ : GridSpace m, (‖ξ‖ ^ 2 + ‖ξ‖ ^ 3) ∂stdGaussian (GridSpace m)
  rw [← show Cctx.Cextra = tzCextra m lam CA δ ε c C₃ from rfl] at hη_nn hη_bd1 hη_le1
  let a_eff : Fin (n / m) × Fin (n / m) → ℝ := fun i ↦ lam * M i i - η
  let b_eff : Fin (n / m) × Fin (n / m) → Fin (n / m) × Fin (n / m) → ℝ :=
    fun i k ↦ if i = k then 0 else (1 + η) * Cctx.b₀ i k
  have hb_sym : ∀ i j, b_eff i j = b_eff j i := fun i j ↦ by
    dsimp only [b_eff, CouplingCtx.b₀, Cctx]; by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hij),
        show M i j = M j i from congrFun (congrFun hM_sym j) i, Finset.inter_comm]
  have hb_nn : ∀ i j, 0 ≤ b_eff i j := fun i j ↦ by
    dsimp only [b_eff]; split_ifs with hij
    · exact le_rfl
    · exact mul_nonneg (add_nonneg zero_le_one hη_nn)
        (Cctx.hb₀_nn (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩))
  have ha_nn : ∀ i, 0 ≤ a_eff i := fun i ↦ by
    have := mul_le_mul_of_nonneg_left (hM_c i) hlam.le; have := mul_nonneg hη_nn hMtot_nn
    dsimp only [a_eff]; linarith
  have ha_le : ∀ i, a_eff i ≤ M_tot := fun i ↦ by
    have := mul_le_mul_of_nonneg_left (hM_le i) hlam.le; dsimp only [a_eff]; linarith
  have hb0_sum_le : ∀ i, ∑ k ∈ Finset.univ.erase i, Cctx.b₀ i k ≤ lam * M i i - lam * c / 2 :=
    fun i ↦ by
      dsimp only [CouplingCtx.b₀, Cctx]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left
        (by linarith [hM_dom i] : ∑ k ∈ Finset.univ.erase i, M i k ≤ M i i - c) hlam.le
      rw [mul_sub] at h1
      have hcard : (∑ k ∈ Finset.univ.erase i,
          ((blockActivePixels hm i ∩ blockActivePixels hm k).card : ℝ)) ≤ 8 * (m : ℝ) := by
        exact_mod_cast sum_card_blockActivePixels_inter_le hm hm_pos i
      have h2 := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 4 * δ / Real.sqrt ε)
      rw [Finset.mul_sum, show ∑ k ∈ Finset.univ.erase i, (4 * δ / Real.sqrt ε) *
          ((blockActivePixels hm i ∩ blockActivePixels hm k).card : ℝ) = ∑ k ∈ Finset.univ.erase i,
          4 * ((blockActivePixels hm i ∩ blockActivePixels hm k).card : ℝ) * δ / Real.sqrt ε from
        Finset.sum_congr rfl fun _ _ ↦ by ring] at h2
      linarith [(by ring : (4 * δ / Real.sqrt ε) * (8 * (m : ℝ)) =
        (64 * (m : ℝ) * δ / Real.sqrt ε) / 2)]
  have hbeff_sum : ∀ i, ∑ k ∈ Finset.univ.erase i, b_eff i k =
      (1 + η) * ∑ k ∈ Finset.univ.erase i, Cctx.b₀ i k := fun i ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [b_eff]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk).symm]
  have hoff_le : ∀ i, ∑ k ∈ Finset.univ.erase i, b_eff i k ≤ 2 * M_tot := fun i ↦ by
    rw [hbeff_sum i]; have := mul_le_mul_of_nonneg_left (hM_le i) hlam.le
    exact (mul_le_mul_of_nonneg_left ((hb0_sum_le i).trans (by linarith))
      (add_nonneg zero_le_one hη_nn)).trans (mul_le_mul_of_nonneg_right (by linarith) hMtot_nn)
  have hdom_eff : ∀ i, ∑ k ∈ Finset.univ.erase i, b_eff i k + (3 / 8 : ℝ) * lam * c ≤ a_eff i :=
    fun i ↦ by
      rw [hbeff_sum i]
      have h_ub : ∑ k ∈ Finset.univ.erase i, Cctx.b₀ i k ≤ M_tot := by
        linarith [hb0_sum_le i, mul_le_mul_of_nonneg_left (hM_le i) hlam.le]
      have := mul_le_mul_of_nonneg_left h_ub hη_nn
      dsimp only [a_eff]; linarith [hb0_sum_le i]
  have hstep_all : ∀ i x z, Integrable (fun q : GridSpace m × ℝ ↦ blkD hm i
        (mlwgBlockStep hm V τ i x q, mlwgBlockStep hm V τ i z q)) (mlwgStepNoiseMeasure m) ∧
      ∫ q : GridSpace m × ℝ, blkD hm i (mlwgBlockStep hm V τ i x q, mlwgBlockStep hm V τ i z q)
        ∂mlwgStepNoiseMeasure m ≤ (1 - τ * a_eff i) * ‖imageBlock hm i (x - z)‖ +
          ∑ k ∈ Finset.univ.erase i, τ * b_eff i k * ‖imageBlock hm k (x - z)‖ := fun i x z ↦ by
    have h := Cctx.one_step_expected_contraction i x z
    refine ⟨h.1, h.2.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_))⟩
    dsimp only [b_eff]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk).symm]
  refine ⟨⟨a_eff, b_eff, hb_sym, hb_nn, ha_nn, hdom_eff, fun i x z ↦ by
    simpa only [blkD_def] using (hstep_all i x z).2⟩, fun γ₀ _ hγ₀_int k ↦ ?_⟩
  have hγ₀_blk : ∀ j, Integrable (blkD hm j) γ₀ := fun j ↦
    (hγ₀_int j).congr (Eventually.of_forall fun p ↦ (blkD_def hm j p).symm)
  obtain ⟨hres1, hres2⟩ := coupledListLaw_cycle_contraction hm
    (contDiff_smoothedPosteriorPotential lam δ hε A y).continuous.measurable
    ((contDiff_smoothedPosteriorPotential lam δ hε A y).gradient_right
      (m := 1) le_top).continuous.measurable
    hb_sym hb_nn ha_nn ha_le hoff_le hdom_eff (mul_pos (mul_pos (by norm_num) hlam) hc) hτ
    hτ_tot hτ_off (div_nonneg hμ_pos.le (by norm_num : (0 : ℝ) ≤ 4)) (by linarith)
    hstep_all γ₀ hγ₀_blk k
  simp_rw [blkD_def] at hres2
  exact ⟨hres1, by rwa [show 1 - τ * (lam * c / 4) = 1 - lam * c * τ / 4 by ring] at hres2⟩

/-- **Proposition 4.2 (Stationary Geometric Convergence Corollary)**: Under the hypotheses of
`exists_tau_zero_synchronous_coupling_contraction`, the smoothed posterior
`π = smoothedPosteriorMeasure lam δ ε A y` is invariant under `mlwgCycleKernel hm V τ ^ k`, and for
any initial probability law `μ₀` with finite first moment, the `k`-cycle law
`μ_k = (mlwgCycleKernel hm V τ ^ k) ∘ₘ μ₀` converges geometrically to `π` at the
dimension-independent rate `(1 - lam * c * τ / 4) ^ k`, both in squared `ℓ₂` norm of blockwise
`W₁` Wasserstein distances and in global `W₁` Wasserstein distance. -/
theorem exists_tau_zero_mlwg_stationary_convergence (m : ℕ) {lam CA δ ε c : ℝ}
    (hlam : 0 < lam) (hCA : 0 ≤ CA) (hδ : 0 < δ) (hε : 0 < ε) (hc : 0 < c)
    (hdom_ratio : 64 * (m : ℝ) / (c * Real.sqrt ε) ≤ lam / δ) :
    ∃ τ₀ > 0, (∀ τ, 0 < τ → τ ≤ τ₀ → lam * c * τ / 4 < 1) ∧
      ∀ {n : ℕ} (hm : m ∣ n), 0 < n →
        ∀ {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {y : GridSpace n},
        HasMooreBlockSparsity hm A →
        (∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA) →
        IsBlockDiagDominant hm c (Aᵀ * A) →
        ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
          let V := smoothedPosteriorPotential lam δ ε A y
          let π := smoothedPosteriorMeasure lam δ ε A y
          ∀ (μ₀ : Measure (GridSpace n)) [IsProbabilityMeasure μ₀],
            Integrable (fun x : GridSpace n ↦ ‖x‖) μ₀ →
            ∀ k : ℕ,
              (mlwgCycleKernel hm V τ ^ k) ∘ₘ π = π ∧
              ∑ j, (TauCeti.wassersteinEDist 1
                (((mlwgCycleKernel hm V τ ^ k) ∘ₘ μ₀).map (imageBlock hm j))
                (smoothedPosteriorBlockMarginal hm lam δ ε A y j)).toReal ^ 2 ≤
                (1 - lam * c * τ / 4) ^ (2 * k) *
                  ∑ j, (∫ p : GridSpace n × GridSpace n, ‖imageBlock hm j (p.1 - p.2)‖
                    ∂(μ₀.prod π)) ^ 2 ∧
              TauCeti.wassersteinEDist 1 ((mlwgCycleKernel hm V τ ^ k) ∘ₘ μ₀) π ≤
                ENNReal.ofReal (((n / m : ℕ) : ℝ) * (1 - lam * c * τ / 4) ^ k *
                  Real.sqrt (∑ j, (∫ p : GridSpace n × GridSpace n,
                    ‖imageBlock hm j (p.1 - p.2)‖ ∂(μ₀.prod π)) ^ 2)) := by
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt1, hmain⟩ :=
    exists_tau_zero_synchronous_coupling_contraction m hlam hCA hδ hε hc hdom_ratio
  refine ⟨τ₀, hτ₀_pos, hτ₀_lt1, fun {n} hm hn {A y} hA_moore hA_norm hBDD {τ} hτ hτ_le ↦ ?_⟩
  intro V π μ₀ _ hμ₀_int k
  have hVm := (contDiff_smoothedPosteriorPotential lam δ hε A y).continuous.measurable
  have hGm := ((contDiff_smoothedPosteriorPotential lam δ hε A y).gradient_right
    (m := 1) le_top).continuous.measurable
  have hπ_prob : IsProbabilityMeasure π :=
    isProbabilityMeasure_smoothedPosteriorMeasure_of_isBlockDiagDominant hlam hBDD hδ.le ε y
  have hπ_int : Integrable (fun x : GridSpace n ↦ ‖x‖) π := by
    simpa using integrable_norm_pow_smoothedPosteriorMeasure_of_isBlockDiagDominant
      hlam hBDD hδ.le ε y 1
  have hinv : (mlwgCycleKernel hm V τ ^ k) ∘ₘ π = π := by
    dsimp only [π, V]; rw [smoothedPosteriorMeasure_eq_normalizedDensityMeasure]
    exact (invariant_pow_mlwgCycleKernel hm hVm hGm hτ k).def
  have hγ₀_int : ∀ j,
      Integrable (fun p : GridSpace n × GridSpace n ↦ ‖imageBlock hm j (p.1 - p.2)‖)
        (μ₀.prod π) := fun j ↦
    ((hμ₀_int.comp_fst π).add (hπ_int.comp_snd μ₀)).mono' ((imageBlock hm j).continuous.comp
        (continuous_fst.sub continuous_snd)).norm.measurable.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le
        ((norm_imageBlock_le hm j (p.1 - p.2)).trans (norm_sub_le p.1 p.2)))
  obtain ⟨hcycle_int, hcontr⟩ :=
    (hmain hm hn (y := y) hA_moore hA_norm hBDD hτ hτ_le).2 (μ₀.prod π) hγ₀_int k
  let Φk := fun q : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ) ↦
    (mlwgCycleIter hm V τ k q.1.1 q.2, mlwgCycleIter hm V τ k q.1.2 q.2)
  have hΦk := measurable_coupledPair (measurable_uncurry_mlwgCycleIter hm hVm hGm τ k)
  let ν := (μ₀.prod π).prod (mlwgNoiseStreamMeasure m); let γk := ν.map Φk
  have hmarg : ∀ (ρ : Measure (GridSpace n)) (pr : GridSpace n × GridSpace n → GridSpace n),
      Measurable pr → (μ₀.prod π).map pr = ρ →
      (ν.map fun q ↦ mlwgCycleIter hm V τ k (pr q.1) q.2) = (mlwgCycleKernel hm V τ ^ k) ∘ₘ ρ :=
    fun ρ pr hpr hm_pr ↦ by
      rw [show (fun q : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ) ↦
            mlwgCycleIter hm V τ k (pr q.1) q.2) = (fun q : GridSpace n × (ℕ → GridSpace m × ℝ) ↦
            mlwgCycleIter hm V τ k q.1 q.2) ∘ (Prod.map pr id) from rfl,
        ← Measure.map_map (measurable_uncurry_mlwgCycleIter hm hVm hGm τ k)
          (hpr.prodMap measurable_id), ← Measure.map_prod_map (μ₀.prod π)
          (mlwgNoiseStreamMeasure m) hpr measurable_id, Measure.map_id, hm_pr,
        map_mlwgCycleIter_prod_eq_comp hm hVm hGm τ k]
  have hfst_map : γk.fst = (mlwgCycleKernel hm V τ ^ k) ∘ₘ μ₀ := by
    rw [Measure.fst, Measure.map_map measurable_fst hΦk]
    exact hmarg μ₀ Prod.fst measurable_fst (by rw [Measure.map_fst_prod, measure_univ, one_smul])
  have hsnd_map : γk.snd = π := by
    rw [Measure.snd, Measure.map_map measurable_snd hΦk]
    exact (hmarg π Prod.snd measurable_snd
      (by rw [Measure.map_snd_prod, measure_univ, one_smul])).trans hinv
  let u := fun j ↦ ∫ q, ‖imageBlock hm j ((Φk q).1 - (Φk q).2)‖ ∂ν
  have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨hinv, (Finset.sum_le_sum fun j _ ↦ ?_).trans hcontr, ?_⟩
  · let Pj := Prod.map (imageBlock hm j) (imageBlock hm j)
    have hPj := (imageBlock hm j).continuous.measurable.prodMap
      (imageBlock hm j).continuous.measurable
    have hed_m : Measurable (fun z : GridSpace m × GridSpace m ↦ edist z.1 z.2) :=
      (continuous_fst.edist continuous_snd).measurable
    have hcoup : TauCeti.IsCoupling (γk.map Pj)
        (((mlwgCycleKernel hm V τ ^ k) ∘ₘ μ₀).map (imageBlock hm j))
        (smoothedPosteriorBlockMarginal hm lam δ ε A y j) :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst hPj, show Prod.fst ∘ Pj =
            imageBlock hm j ∘ Prod.fst from rfl, ← Measure.map_map
            (imageBlock hm j).continuous.measurable measurable_fst, ← Measure.fst, hfst_map],
       by rw [Measure.snd, Measure.map_map measurable_snd hPj, show Prod.snd ∘ Pj =
            imageBlock hm j ∘ Prod.snd from rfl, ← Measure.map_map
            (imageBlock hm j).continuous.measurable measurable_snd, ← Measure.snd, hsnd_map,
            smoothedPosteriorBlockMarginal_def]⟩
    have hw := TauCeti.wassersteinEDist_rpow_le_lintegral hed_m one_ne_zero ENNReal.one_ne_top hcoup
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hw; dsimp only [γk] at hw ⊢
    rw [Measure.map_map hPj hΦk, lintegral_map hed_m (hPj.comp hΦk),
      show (∫⁻ q, edist ((Pj ∘ Φk) q).1 ((Pj ∘ Φk) q).2 ∂ν) =
          ∫⁻ q, ENNReal.ofReal ‖imageBlock hm j ((Φk q).1 - (Φk q).2)‖ ∂ν from
        lintegral_congr fun q ↦ by
          rw [edist_dist, dist_eq_norm]; exact congrArg (fun v ↦ ENNReal.ofReal ‖v‖)
            (map_sub (imageBlock hm j) (Φk q).1 (Φk q).2).symm,
      ← ofReal_integral_eq_lintegral_ofReal (by simpa only [V] using hcycle_int j)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)] at hw
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
    rw [ENNReal.toReal_ofReal (hu_nn j)] at hle
    exact (sq_le_sq₀ ENNReal.toReal_nonneg (hu_nn j)).mpr hle
  · have hed_n : Measurable (fun z : GridSpace n × GridSpace n ↦ edist z.1 z.2) :=
      (continuous_fst.edist continuous_snd).measurable
    have hw := TauCeti.wassersteinEDist_rpow_le_lintegral hed_n one_ne_zero ENNReal.one_ne_top
      ⟨hfst_map, hsnd_map⟩
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hw; refine hw.trans ?_
    rw [lintegral_map hed_n hΦk]
    have hpt : ∀ q, edist (Φk q).1 (Φk q).2 ≤
        ∑ j, ENNReal.ofReal ‖imageBlock hm j ((Φk q).1 - (Φk q).2)‖ := fun q ↦ by
      simp only [edist_dist, dist_eq_norm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal <| (sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
      rw [← sum_norm_imageBlock_sq hm _]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    have hcs : (∑ j, u j) ^ 2 ≤ (((n / m : ℕ) : ℝ) * (1 - lam * c * τ / 4) ^ k *
        Real.sqrt (∑ j, (∫ p : GridSpace n × GridSpace n,
          ‖imageBlock hm j (p.1 - p.2)‖ ∂(μ₀.prod π)) ^ 2)) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin (n / m) × Fin (n / m))) (fun _ ↦ (1 : ℝ)) u
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at h1
      rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← pow_mul,
        mul_comm k 2]
      exact (h1.trans (mul_le_mul_of_nonneg_left hcontr (by positivity))).trans_eq (by ring)
    have hrate_nn : 0 ≤ 1 - lam * c * τ / 4 := by linarith [hτ₀_lt1 τ hτ hτ_le]
    have hsum_le : ∑ j, u j ≤ ((n / m : ℕ) : ℝ) * (1 - lam * c * τ / 4) ^ k *
        Real.sqrt (∑ j, (∫ p : GridSpace n × GridSpace n,
          ‖imageBlock hm j (p.1 - p.2)‖ ∂(μ₀.prod π)) ^ 2) :=
      (sq_le_sq₀ (Finset.sum_nonneg fun j _ ↦ hu_nn j) (by positivity)).mp hcs
    have hlint_sum : ∀ s : Finset (Fin (n / m) × Fin (n / m)),
        (∫⁻ q, ∑ j ∈ s, ENNReal.ofReal ‖imageBlock hm j ((Φk q).1 - (Φk q).2)‖ ∂ν) =
        ∑ j ∈ s, ∫⁻ q, ENNReal.ofReal ‖imageBlock hm j ((Φk q).1 - (Φk q).2)‖ ∂ν := fun s ↦ by
      classical induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left (f := fun q ↦ ENNReal.ofReal ‖imageBlock hm a ((Φk q).1 - (Φk q).2)‖)
          ((((imageBlock hm a).continuous.comp
            (continuous_fst.sub continuous_snd)).norm.measurable.comp hΦk).ennreal_ofReal), ih]
    refine (lintegral_mono hpt).trans <| (le_of_eq ?_).trans (ENNReal.ofReal_le_ofReal hsum_le)
    rw [hlint_sum Finset.univ, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hu_nn j]
    exact Finset.sum_congr rfl fun j _ ↦ (ofReal_integral_eq_lintegral_ofReal
      (by simpa only [V] using hcycle_int j) (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm

end Proposition42

/-! ### Section 5: Sharpness Counterexamples -/

section SharpnessCounterexamples

private lemma isBlockDiagDominant_one {n m : ℕ} (hm : m ∣ n) :
    IsBlockDiagDominant hm 1 (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :=
  isBlockDiagDominant_of_isSymm hm zero_lt_one Matrix.isSymm_one Matrix.isSymm_one
    (M := (1 : Matrix (Fin (n / m) × Fin (n / m)) _ ℝ))
    (fun i ↦ by rw [matrixBlock_one_same hm i]; simp [Matrix.PosSemidef.zero])
    (fun i j hij ↦ by rw [matrixBlock_one_of_ne hm hij]; simp [hij]) (fun i ↦ by
      simp [Finset.sum_eq_zero fun j hj ↦ Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm])

/-- **Sharpness Counterexample 1**: `IsBlockDiagDominant hm c (Aᵀ * A)` does NOT imply
`HasMooreBlockSparsity hm A`. On `6 × 6` images partitioned into `3 × 3` blocks of size `2 × 2`,
a rational orthogonal Givens rotation between the non-adjacent blocks `(0, 0)` and `(2, 0)` gives
`Aᵀ * A = 1` (hence `1`-diagonal block dominance), while `matrixBlock hm A (0, 0) (2, 0) ≠ 0`. -/
theorem exists_isBlockDiagDominant_not_mooreBlockSparsity :
    ∃ A : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ,
      Aᵀ * A = 1 ∧
      IsBlockDiagDominant (by decide : 2 ∣ 6) 1 (Aᵀ * A) ∧
      ¬ HasMooreBlockSparsity (by decide : 2 ∣ 6) A := by
  let hm : 2 ∣ 6 := by decide
  let b₀ : Fin 3 × Fin 3 := (0, 0); let b₁ : Fin 3 × Fin 3 := (2, 0)
  let c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ℝ := fun i j ↦
    if i = b₀ ∧ j = b₀ then 3 / 5 else if (i = b₀ ∧ j = b₁) ∨ (i = b₁ ∧ j = b₀) then 4 / 5
    else if i = b₁ ∧ j = b₁ then -(3 / 5) else if i = j then 1 else 0
  let A : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ := Matrix.of fun p q ↦
    if ((blockPixelEquiv hm).symm p).2 = ((blockPixelEquiv hm).symm q).2
    then c ((blockPixelEquiv hm).symm p).1 ((blockPixelEquiv hm).symm q).1 else 0
  have hAtA : Aᵀ * A = 1 := by
    ext p q; rcases hip : (blockPixelEquiv hm).symm p with ⟨i₁, i₂⟩
    rcases hjq : (blockPixelEquiv hm).symm q with ⟨j₁, j₂⟩
    have hpq : p = q ↔ i₁ = j₁ ∧ i₂ = j₂ :=
      ⟨fun h ↦ Prod.mk.inj (hip.symm.trans (h ▸ hjq)),
       fun ⟨h1, h2⟩ ↦ (blockPixelEquiv hm).symm.injective (by rw [hip, hjq, h1, h2])⟩
    rw [Matrix.mul_apply, Fintype.sum_equiv (blockPixelEquiv hm).symm _
      (fun kr ↦ (if kr.2 = i₂ then c kr.1 i₁ else 0) * (if kr.2 = j₂ then c kr.1 j₁ else 0))
      (fun _ ↦ by simp [A, hip, hjq]), Fintype.sum_prod_type]
    simp only [Matrix.one_apply, hpq]
    by_cases huv : i₂ = j₂
    · subst huv; simp only [and_true]
      simp_rw [fun k ↦ show (∑ u : Fin 2 × Fin 2, (if u = i₂ then c k i₁ else 0) *
          (if u = i₂ then c k j₁ else 0)) = c k i₁ * c k j₁ by
        rw [Finset.sum_eq_single i₂ (fun u _ hu ↦ by simp [hu]) (by simp)]; simp]
      fin_cases i₁ <;> fin_cases j₁ <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_three, c, b₀, b₁] <;> norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 huv]
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      split_ifs with h1 h2; exacts [absurd (h1.symm.trans h2) huv, by simp, by simp, by simp]
  refine ⟨A, hAtA, hAtA ▸ isBlockDiagDominant_one hm, fun hmoore ↦ ?_⟩
  have hz := congrFun (congrFun ((hasMooreBlockSparsity_iff hm A).mp hmoore b₀ b₁
    (by rw [isWithinChebyshevRadius_iff]; decide)) (0, 0)) (0, 0)
  simp only [matrixBlock_apply, Matrix.zero_apply, A, Matrix.of_apply, Equiv.symm_apply_apply,
    ↓reduceIte, c, b₀, b₁] at hz; norm_num at hz

/-- **Sharpness Counterexample 2**: When `lam / δ < 64 * m / (c * √ε)`, `IsBlockDiagDominant` and
`HasMooreBlockSparsity` do NOT guarantee uniform block-diagonal Hessian dominance of the smoothed
posterior potential. On `4 × 4` images with `m = 2`, `A = 1`, `y = 0`, `c = 1`, `δ = 1`, `ε = 1`,
and `lam = 1 / 2`, the off-diagonal TV Hessian couplings at `x = 0` overwhelm the diagonal block
bound on block `(0, 0)`. -/
theorem exists_isBlockDiagDominant_violates_hessian_dominance_of_small_lam :
    ∃ (lam δ ε c : ℝ) (A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) (y : GridSpace 4),
      0 < lam ∧ 0 < δ ∧ 0 < ε ∧ 0 < c ∧
      HasMooreBlockSparsity (by decide : 2 ∣ 4) A ∧
      IsBlockDiagDominant (by decide : 2 ∣ 4) c (Aᵀ * A) ∧
      lam / δ < 64 * (2 : ℝ) / (c * Real.sqrt ε) ∧
      ∀ κ L₂ L₃ L₄ : ℝ,
        ¬ HasUniformBlockHessianDominance (by decide : 2 ∣ 4)
          (smoothedPosteriorPotential lam δ ε A y) κ L₂ L₃ L₄ := by
  let hm : 2 ∣ 4 := by decide
  refine ⟨1 / 2, 1, 1, 1, 1, 0, by norm_num, zero_lt_one, zero_lt_one, zero_lt_one,
    (hasMooreBlockSparsity_iff hm _).mpr fun k l h ↦
      matrixBlock_one_of_ne hm (by rintro rfl; simp at h),
    by rw [Matrix.isSymm_one.eq, one_mul]; exact isBlockDiagDominant_one hm, by norm_num, ?_⟩
  intro κ L₂ L₃ L₄ hdom
  obtain ⟨_, _, _, _, _, _, _, _, M, _, hdiag, hoff, hrow⟩ :=
    (hasUniformBlockHessianDominance_iff hm _ κ L₂ L₃ L₄).mp hdom
  let V := smoothedPosteriorPotential (1 / 2 : ℝ) 1 1 (1 : Matrix (Fin 4 × Fin 4) _ ℝ) 0
  have hH0 : ∀ j k (u v : GridSpace 2),
      ⟪u, imageBlock hm j (fderiv ℝ (∇ V) 0 (embedImageBlock hm k v))⟫_ℝ =
        (if j = k then (1 / 2 : ℝ) * ⟪u, v⟫_ℝ else 0) + ∑ α : Fin 4 × Fin 4,
          ⟪pixelDiffVec α (embedImageBlock hm j u), pixelDiffVec α (embedImageBlock hm k v)⟫_ℝ :=
    fun j k u v ↦ by
      have h0_sm : ∀ α, smoothNormHessianCLM (1 : ℝ) (pixelDiffVec α (0 : GridSpace 4)) =
          ContinuousLinearMap.id ℝ _ := fun α ↦ by
        ext w a; rw [show pixelDiffVec α (0 : GridSpace 4) = 0 by rw [pixelDiffVec_def, map_zero],
          smoothNormHessianCLM_apply]; simp [smoothNormKernel_apply]
      rw [fderiv_gradient_smoothedPosteriorPotential (1 / 2 : ℝ) 1 zero_lt_one _ 0 0,
        Matrix.isSymm_one.eq, one_mul, map_one,
        fderiv_gradient_smoothedTVPotential 1 zero_lt_one 0, one_smul, add_apply, smul_apply,
        one_apply_eq_self, map_add, map_smul, inner_add_right, inner_smul_right]; congr 1
      · by_cases hjk : j = k <;>
          simp [hjk, imageBlock_embedImageBlock_same, imageBlock_embedImageBlock_of_ne hm]
      · simp_rw [sum_apply, ContinuousLinearMap.comp_apply, map_sum, inner_sum, h0_sm,
          ContinuousLinearMap.id_apply, ← inner_embedImageBlock_left,
          ContinuousLinearMap.adjoint_inner_right, ← pixelDiffVec_def]
  have hM00_le : M (0, 0) (0, 0) ≤ 3 / 2 := by
    let uc : GridSpace 2 := WithLp.toLp 2 (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ))
    have huc_sq : ‖uc‖ ^ 2 = 4 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [uc]
    have huc_emb : ∀ p : Fin 4 × Fin 4, (embedImageBlock hm (0, 0) uc).ofLp p =
        if p.1.1 < 2 ∧ p.2.1 < 2 then 1 else 0 := fun p ↦ by
      rw [embedImageBlock_apply, blockPixelEquiv_symm_apply]; have := p.1.isLt; have := p.2.isLt
      simp only [uc, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]; split_ifs <;> first | rfl | omega
    have hle := hdiag 0 (0, 0) uc
    rw [hH0 (0, 0) (0, 0) uc uc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      real_inner_self_eq_norm_sq, huc_sq] at hle
    simp_rw [real_inner_self_eq_norm_sq, norm_pixelDiffVec_sq, vertDiff_mulVec_eq,
      horizDiff_mulVec_eq, huc_emb] at hle
    simp [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hle; linarith
  have hoff_ge : ∀ k u v p₀ q₀, k ≠ (0, 0) → blockPixelEquiv hm ((0, 0), u) = p₀ →
      blockPixelEquiv hm (k, v) = q₀ →
      ((p₀ = (1, 0) ∧ q₀ = (2, 0)) ∨ (p₀ = (0, 1) ∧ q₀ = (0, 2))) → 1 ≤ M (0, 0) k := by
    intro k u v p₀ q₀ hk hp₀ hq₀ hpq
    let eu : GridSpace 2 := EuclideanSpace.single u (1 : ℝ)
    let ev : GridSpace 2 := EuclideanSpace.single v (1 : ℝ)
    have hsum : (∑ α : Fin 4 × Fin 4, ⟪pixelDiffVec α (EuclideanSpace.single p₀ (1 : ℝ)),
        pixelDiffVec α (EuclideanSpace.single q₀ (1 : ℝ))⟫_ℝ) = -1 := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
          pixelDiffVec_apply_zero, pixelDiffVec_apply_one, vertDiff_mulVec_eq, horizDiff_mulVec_eq]
        simp [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          PiLp.single_apply]
    have hinner : ⟪eu, imageBlock hm (0, 0) (fderiv ℝ (∇ V) 0 (embedImageBlock hm k ev))⟫_ℝ = -1 :=
      by rw [hH0 (0, 0) k eu ev, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, zero_add,
        embedImageBlock_single, embedImageBlock_single, hp₀, hq₀, hsum]
    have hcs := abs_real_inner_le_norm eu
      (imageBlock hm (0, 0) (fderiv ℝ (∇ V) 0 (embedImageBlock hm k ev)))
    rw [hinner, show ‖eu‖ = 1 by simp [eu, PiLp.norm_single], one_mul] at hcs
    have h2 := hoff 0 (0, 0) k hk.symm ev
    rw [show ‖ev‖ = 1 by simp [ev, PiLp.norm_single], mul_one] at h2; norm_num at hcs; linarith
  have hM01_ge := hoff_ge (1, 0) (1, 0) (0, 0) (1, 0) (2, 0) (by decide)
    (by rw [blockPixelEquiv_apply]; ext <;> decide)
    (by rw [blockPixelEquiv_apply]; ext <;> decide) (Or.inl ⟨rfl, rfl⟩)
  have hM02_ge := hoff_ge (0, 1) (0, 1) (0, 0) (0, 1) (0, 2) (by decide)
    (by rw [blockPixelEquiv_apply]; ext <;> decide)
    (by rw [blockPixelEquiv_apply]; ext <;> decide) (Or.inr ⟨rfl, rfl⟩)
  have hM11_nn : 0 ≤ M (0, 0) (1, 1) := (norm_nonneg _).trans <| by
    have h := hoff 0 (0, 0) (1, 1) (by decide) (EuclideanSpace.single ((0, 0) : Fin 2 × Fin 2) 1)
    rwa [show ‖(EuclideanSpace.single ((0, 0) : Fin 2 × Fin 2) (1 : ℝ) : GridSpace 2)‖ = 1 by
      simp [PiLp.norm_single], mul_one] at h
  have hrow0 := hrow (0, 0)
  rw [show ∑ k ∈ Finset.univ.erase ((0, 0) : Fin (4 / 2) × Fin (4 / 2)), M (0, 0) k =
      M (0, 0) (0, 1) + M (0, 0) (1, 0) + M (0, 0) (1, 1) by
    rw [show (Finset.univ.erase ((0, 0) : Fin (4 / 2) × Fin (4 / 2))) =
      {(0, 1), (1, 0), (1, 1)} by decide]; simp [add_assoc]] at hrow0
  linarith

end SharpnessCounterexamples

end Papers.arxiv_2409_09810
