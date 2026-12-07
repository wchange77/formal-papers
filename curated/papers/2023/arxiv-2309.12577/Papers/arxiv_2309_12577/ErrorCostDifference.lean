module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Zhang, Juanjuan Xu, Huanshui Zhang,
   Lihua Xie, "Distributed Optimal Control and Application to Consensus of Multi-Agent Systems",
   arXiv:2309.12577, https://arxiv.org/abs/2309.12577. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12577.ErrorConsensus

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order

/-!
# Observer Gain LMI Spectral Bounds and Distributed Error-Form Cost Difference

Formalizes the observer gain LMI operator-norm and spectral-radius bounds and Theorem 2
(infinite-horizon distributed error-feedback cost formula, cost difference relative to centralized
optimal control, geometric convergence bound, and asymptotic optimality) from
`Optimal-Consensus0922.tex` (`arXiv:2309.12577v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_12577.nonneg_of_observerGainLMI`,
  `Papers.arxiv_2309_12577.opNorm_toEuclideanCLM_sq_le_of_observerGainLMI_of_nonneg`,
  `Papers.arxiv_2309_12577.opNorm_toEuclideanCLM_sq_le_of_observerGainLMI`,
  `Papers.arxiv_2309_12577.opNorm_toEuclideanCLM_le_sqrt_of_observerGainLMI`,
  `Papers.arxiv_2309_12577.norm_eigenvalue_sq_le_of_observerGainLMI`,
  `Papers.arxiv_2309_12577.spectralRadius_sq_le_of_observerGainLMI`,
  `Papers.arxiv_2309_12577.spectralRadius_toReal_le_sqrt_of_observerGainLMI`.
- `Papers.arxiv_2309_12577.omegaE1`, `Papers.arxiv_2309_12577.omega_e1_mulVec`,
  `Papers.arxiv_2309_12577.omegaE2`, `Papers.arxiv_2309_12577.costDiffME1`,
  `Papers.arxiv_2309_12577.costDiffME2`, `Papers.arxiv_2309_12577.costDiffBlockErr`.
- `Papers.arxiv_2309_12577.consensusStageCost_distributed_eq`,
  `Papers.arxiv_2309_12577.theorem2_errorCostDifference`,
  `Papers.arxiv_2309_12577.theorem2_errorCostDifference_unique_posDef`,
  `Papers.arxiv_2309_12577.theorem2_errorCostDifference_posDef_Q`,
  `Papers.arxiv_2309_12577.theorem2_errorCostDifference_of_observerGainLMI`.

## Source correspondence

- `Optimal-Consensus0922.tex` Section 3.1 LMIs (22)–(23) (L900–917) and
  Section 3.2 spectral-radius remarks (L1176–1177).
- `Optimal-Consensus0922.tex` Section 3.1 cost-difference matrices (L939–961) and Theorem 2
  (L963–1146, Eq. (24), Eq. (25), Eq. (28)).
-/

public section

open Filter Matrix
open scoped Matrix Topology ENNReal

namespace Papers.arxiv_2309_12577

section PrivateHelpers

private lemma sum_matrix_mulVec {ι α β : Type*} [Fintype α] (s : Finset ι)
    (M : ι → Matrix β α ℝ) (v : α → ℝ) :
    (∑ j ∈ s, M j *ᵥ v) = (∑ j ∈ s, M j) *ᵥ v := by
  ext b
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (u v : ι → ℝ) : u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  rw [dotProduct_mulVec, ← hS.eq, vecMul_transpose, hS.eq, dotProduct_comm]

private lemma dotProduct_transpose_mul_mul_vec {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (G₁ : Matrix β α ℝ) (S : Matrix β β ℝ) (G₂ : Matrix β γ ℝ) (x : α → ℝ) (y : γ → ℝ) :
    x ⬝ᵥ ((G₁ᵀ * S * G₂) *ᵥ y) = (G₁ *ᵥ x) ⬝ᵥ (S *ᵥ (G₂ *ᵥ y)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β] (u₁ v₁ : α → ℝ)
    (u₂ v₂ : β → ℝ) : Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma exists_mulVec_eq_smul_of_mem_spectrum {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) :
    ∃ v : d → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
    ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨v, hv, hmv⟩ := hμ
  refine ⟨v, hv, ?_⟩
  have hmul : algebraMap ℂ (Matrix d d ℂ) μ *ᵥ v = μ • v := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, hmul, sub_eq_zero] at hmv
  exact hmv.symm

private lemma abs_dotProduct_mulVec_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ (D *ᵥ v)| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hinner : v ⬝ᵥ (D *ᵥ v) = inner ℝ x (T x) := by
    rw [Matrix.inner_toEuclideanCLM]
  rw [hinner]
  calc
    |inner ℝ x (T x)| ≤ ‖x‖ * ‖T x‖ := abs_real_inner_le_norm x (T x)
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

private lemma summable_and_tsum_quad_le_of_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ℕ → ι → ℝ} {a γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ k : ℕ, ‖WithLp.toLp 2 (z k)‖ ≤ a * γ ^ k * ‖WithLp.toLp 2 (z 0)‖)
    (D : Matrix ι ι ℝ) (s : ℕ) :
    Summable (fun k : ℕ ↦ z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) ∧
      (∑' k : ℕ, z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 (z 0)‖ ^ 2 *
          (a ^ 2 / (1 - γ ^ 2)) * γ ^ (2 * s) := by
  have hγ2_lt : γ ^ 2 < 1 := pow_lt_one₀ hγ.1.le hγ.2 two_ne_zero
  let B₀ : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 (z 0)‖ ^ 2 * a ^ 2
  let g (k : ℕ) : ℝ := z (s + k) ⬝ᵥ (D *ᵥ z (s + k))
  have hterm (k : ℕ) : |g k| ≤ (B₀ * (γ ^ 2) ^ s) * (γ ^ 2) ^ k := by
    have hnorm := hbound (s + k)
    have hsq : ‖WithLp.toLp 2 (z (s + k))‖ ^ 2 ≤
        (a * γ ^ (s + k) * ‖WithLp.toLp 2 (z 0)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine (abs_dotProduct_mulVec_le_opNorm D (z (s + k))).trans ?_
    refine (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans_eq ?_
    dsimp only [B₀]
    rw [pow_add γ s k]
    ring
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg γ) hγ2_lt).mul_left (B₀ * (γ ^ 2) ^ s)
  have hsum : Summable g := Summable.of_norm_bounded hgeom.summable fun k ↦ by
    simpa only [Real.norm_eq_abs] using hterm k
  refine ⟨hsum, (hsum.tsum_le_tsum (fun k ↦ (le_abs_self _).trans (hterm k))
    hgeom.summable).trans ?_⟩
  rw [hgeom.tsum_eq, ← pow_mul]
  dsimp only [B₀]
  have heq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 (z 0)‖ ^ 2 * a ^ 2 *
      γ ^ (2 * s) / (1 - γ ^ 2) =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 (z 0)‖ ^ 2 *
        (a ^ 2 / (1 - γ ^ 2)) * γ ^ (2 * s) := by
    ring
  exact le_of_eq heq

private lemma hasSum_sub_succ_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    HasSum (fun k : ℕ ↦ f k - f (k + 1)) (f 0) := by
  simpa [Finset.sum_range_one] using hf.hasSum.sub ((hasSum_nat_add_iff' 1).mpr hf.hasSum)

end PrivateHelpers

/-! ### Observer gain LMI operator-norm and spectral-radius bounds -/

section ObserverGainLMIBounds

variable {d : Type*}

/-- On a nonempty finite index type, feasibility of `(-observerGainLMI M ρ).PosSemidef` forces
`0 ≤ ρ`. -/
theorem nonneg_of_observerGainLMI [Finite d] [DecidableEq d] [Nonempty d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hlmi : (-observerGainLMI M ρ).PosSemidef) : 0 ≤ ρ := by
  have := Fintype.ofFinite d
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let e : d → ℝ := Pi.single i₀ 1
  have he : e ⬝ᵥ e = 1 := by simp [dotProduct, e, Pi.single_apply]
  have hle := mulVec_dotProduct_le_of_observerGainLMI hlmi e
  have hnn : 0 ≤ (M *ᵥ e) ⬝ᵥ (M *ᵥ e) := dotProduct_self_star_nonneg (M *ᵥ e)
  rw [he, mul_one] at hle
  exact hnn.trans hle

/-- If `0 ≤ ρ` and `(-observerGainLMI M ρ).PosSemidef`, then the Euclidean `ℓ²` operator norm
squared of `M` is at most `ρ`. -/
theorem opNorm_toEuclideanCLM_sq_le_of_observerGainLMI_of_nonneg [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hlmi : (-observerGainLMI M ρ).PosSemidef) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤ ρ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hnorm_le : ‖T‖ ≤ Real.sqrt ρ := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg ρ) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hTx : ‖T x‖ ^ 2 = (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
      have hsq := EuclideanSpace.real_norm_sq_eq (T x)
      simpa [T, dotProduct, sq] using hsq
    have hx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq x
    rw [mul_pow, Real.sq_sqrt hρ0, hTx, hx]
    exact mulVec_dotProduct_le_of_observerGainLMI hlmi x.ofLp
  exact (pow_le_pow_left₀ (norm_nonneg T) hnorm_le 2).trans_eq (Real.sq_sqrt hρ0)

/-- Under `[Nonempty d]`, `(-observerGainLMI M ρ).PosSemidef` implies
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤ ρ`. -/
theorem opNorm_toEuclideanCLM_sq_le_of_observerGainLMI [Fintype d] [DecidableEq d] [Nonempty d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hlmi : (-observerGainLMI M ρ).PosSemidef) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤ ρ :=
  opNorm_toEuclideanCLM_sq_le_of_observerGainLMI_of_nonneg (nonneg_of_observerGainLMI hlmi) hlmi

/-- Under `[Nonempty d]`, `(-observerGainLMI M ρ).PosSemidef` implies
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ Real.sqrt ρ`. -/
theorem opNorm_toEuclideanCLM_le_sqrt_of_observerGainLMI [Fintype d] [DecidableEq d] [Nonempty d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hlmi : (-observerGainLMI M ρ).PosSemidef) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ Real.sqrt ρ :=
  Real.le_sqrt_of_sq_le (opNorm_toEuclideanCLM_sq_le_of_observerGainLMI hlmi)

/-- Every complex eigenvalue `μ` of `M.map Complex.ofRealHom` satisfies `‖μ‖ ^ 2 ≤ ρ` whenever
`(-observerGainLMI M ρ).PosSemidef`. -/
theorem norm_eigenvalue_sq_le_of_observerGainLMI [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hlmi : (-observerGainLMI M ρ).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map Complex.ofRealHom)) : ‖μ‖ ^ 2 ≤ ρ := by
  obtain ⟨v, hv_ne, hMv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  let x : d → ℝ := fun i ↦ (v i).re
  let y : d → ℝ := fun i ↦ (v i).im
  have hxy_pos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hi₀_pos : 0 < x i₀ ^ 2 + y i₀ ^ 2 := by
      by_contra! hle
      exact hi₀ (Complex.ext (by simpa [x] using (by nlinarith : x i₀ = 0))
        (by simpa [y] using (by nlinarith : y i₀ = 0)))
    refine hi₀_pos.trans_le ?_
    simp only [dotProduct, ← Finset.sum_add_distrib, sq]
    exact Finset.single_le_sum
      (fun i _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ i₀)
  have hMx : M *ᵥ x = fun i ↦ (μ * v i).re := by
    ext i
    simpa [x, Matrix.mulVec, dotProduct, Complex.re_sum] using
      congrArg Complex.re (congrFun hMv i)
  have hMy : M *ᵥ y = fun i ↦ (μ * v i).im := by
    ext i
    simpa [y, Matrix.mulVec, dotProduct, Complex.im_sum] using
      congrArg Complex.im (congrFun hMv i)
  have heigen_sq : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) + (M *ᵥ y) ⬝ᵥ (M *ᵥ y) =
      ‖μ‖ ^ 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    have hns : μ.re ^ 2 + μ.im ^ 2 = ‖μ‖ ^ 2 := by
      have h := Complex.normSq_eq_norm_sq μ
      rwa [Complex.normSq_apply, ← sq, ← sq] at h
    rw [hMx, hMy]
    simp only [dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum, ← hns,
      Complex.mul_re, Complex.mul_im]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [x, y]; ring
  have hbound : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) + (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ ρ * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    linarith [mulVec_dotProduct_le_of_observerGainLMI hlmi x,
      mulVec_dotProduct_le_of_observerGainLMI hlmi y]
  nlinarith [heigen_sq, hbound, hxy_pos]

private lemma spectralRadius_le_ofReal_sqrt_of_observerGainLMI [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hlmi : (-observerGainLMI M ρ).PosSemidef) :
    spectralRadius ℂ (M.map Complex.ofRealHom) ≤ ENNReal.ofReal (Real.sqrt ρ) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  have hle : (‖μ‖₊ : ℝ) ≤ Real.sqrt ρ :=
    Real.le_sqrt_of_sq_le (norm_eigenvalue_sq_le_of_observerGainLMI hlmi hμ)
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle

/-- Spectral-radius bound `(spectralRadius ℂ (M.map Complex.ofRealHom)) ^ 2 ≤ ENNReal.ofReal ρ`
from `(-observerGainLMI M ρ).PosSemidef`. -/
theorem spectralRadius_sq_le_of_observerGainLMI [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hlmi : (-observerGainLMI M ρ).PosSemidef) :
    spectralRadius ℂ (M.map Complex.ofRealHom) ^ 2 ≤ ENNReal.ofReal ρ := by
  by_cases hne : Nonempty d
  · have hρ0 : 0 ≤ ρ := nonneg_of_observerGainLMI hlmi
    have hle := spectralRadius_le_ofReal_sqrt_of_observerGainLMI hlmi
    calc
      spectralRadius ℂ (M.map Complex.ofRealHom) ^ 2 ≤ (ENNReal.ofReal (Real.sqrt ρ)) ^ 2 :=
        pow_le_pow_left' hle 2
      _ = ENNReal.ofReal (Real.sqrt ρ ^ 2) := (ENNReal.ofReal_pow (Real.sqrt_nonneg ρ) 2).symm
      _ = ENNReal.ofReal ρ := by rw [Real.sq_sqrt hρ0]
  · have : IsEmpty d := not_nonempty_iff.mp hne
    rw [spectrum.SpectralRadius.of_subsingleton, zero_pow two_ne_zero]
    simp

/-- Real spectral-radius square-root bound `(spectralRadius ℂ (M.map Complex.ofRealHom)).toReal
≤ Real.sqrt ρ` under `(-observerGainLMI M ρ).PosSemidef`. -/
theorem spectralRadius_toReal_le_sqrt_of_observerGainLMI [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hlmi : (-observerGainLMI M ρ).PosSemidef) :
    (spectralRadius ℂ (M.map Complex.ofRealHom)).toReal ≤ Real.sqrt ρ := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (spectralRadius_le_ofReal_sqrt_of_observerGainLMI hlmi)
  rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg ρ)] at hle

end ObserverGainLMIBounds

/-! ### Error-form cost-difference block matrices -/

section ErrorCostDiffMatrices

variable {V n : Type*} {m : V → Type*} [∀ i, Fintype (m i)]

/-- Horizontal Gram block matrix
`\Omega_{e1} = [K_{e1}ᵀ R_1 K_{e1} ⋯ K_{eN}ᵀ R_N K_{eN}]`. -/
@[nolint defsWithUnderscore]
def omegaE1 (G : Digraph V) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ) :
    Matrix (ErrorEdge G × n) (V × (ErrorEdge G × n)) ℝ :=
  Matrix.of fun r c ↦ ((errFeedbackBlock Ke c.1)ᵀ * R c.1 * errFeedbackBlock Ke c.1) r c.2

/-- Definitional formula for `omegaE1`. -/
lemma omega_e1_def (G : Digraph V) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ) :
    omegaE1 G R Ke = Matrix.of fun r c ↦
      ((errFeedbackBlock Ke c.1)ᵀ * R c.1 * errFeedbackBlock Ke c.1) r c.2 := by
  rfl

/-- Entrywise evaluation of `omegaE1`. -/
@[simp]
lemma omega_e1_apply (G : Digraph V) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ)
    (r : ErrorEdge G × n) (j : V) (c : ErrorEdge G × n) :
    omegaE1 G R Ke r (j, c) =
      ((errFeedbackBlock Ke j)ᵀ * R j * errFeedbackBlock Ke j) r c := by
  rfl

/-- Action of `omegaE1 G R Ke` on a stacked observer-error vector `Z`. -/
theorem omega_e1_mulVec [Fintype V] (G : Digraph V) [DecidableRel G.Adj] [Fintype n]
    (R : ∀ i : V, Matrix (m i) (m i) ℝ) (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ)
    (Z : V × (ErrorEdge G × n) → ℝ) :
    omegaE1 G R Ke *ᵥ Z =
      ∑ j : V, ((errFeedbackBlock Ke j)ᵀ * R j * errFeedbackBlock Ke j) *ᵥ fun c ↦ Z (j, c) := by
  ext r
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

variable [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] [Fintype n]
  (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
  (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ)
  (Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ)

/-- Quadratic observer-error coupling matrix `\Omega_{e2} = \Omega_eᵀ P_e \Omega_e`. -/
@[nolint defsWithUnderscore]
def omegaE2 : Matrix (V × (ErrorEdge G × n)) (V × (ErrorEdge G × n)) ℝ :=
  (omegaE G B Ke)ᵀ * Pe * omegaE G B Ke

/-- Definitional formula for `omegaE2`. -/
lemma omega_e2_def : omegaE2 G B Ke Pe = (omegaE G B Ke)ᵀ * Pe * omegaE G B Ke := by rfl

/-- Entrywise evaluation of `omegaE2`. -/
@[simp]
lemma omega_e2_apply (r c : V × (ErrorEdge G × n)) :
    omegaE2 G B Ke Pe r c = ((omegaE G B Ke)ᵀ * Pe * omegaE G B Ke) r c := by rfl

/-- Off-diagonal cost-difference block
`M_{e1} = (\tilde{A} + \bar{B} K_e)ᵀ P_e \Omega_e - \Omega_{e1}`. -/
@[nolint defsWithUnderscore]
def costDiffME1 : Matrix (ErrorEdge G × n) (V × (ErrorEdge G × n)) ℝ :=
  (tildeAErr G A + barB G B * Ke)ᵀ * Pe * omegaE G B Ke - omegaE1 G R Ke

/-- Definitional formula for `costDiffME1`. -/
lemma costDiffM_e1_def :
    costDiffME1 G A B R Ke Pe =
      (tildeAErr G A + barB G B * Ke)ᵀ * Pe * omegaE G B Ke - omegaE1 G R Ke := by
  rfl

/-- Entrywise evaluation of `costDiffME1`. -/
@[simp]
lemma costDiffM_e1_apply (r : ErrorEdge G × n) (c : V × (ErrorEdge G × n)) :
    costDiffME1 G A B R Ke Pe r c =
      ((tildeAErr G A + barB G B * Ke)ᵀ * Pe * omegaE G B Ke) r c - omegaE1 G R Ke r c := by
  rfl

/-- Lower-right cost-difference block
`M_{e2} = blockDiag(K_{ei}ᵀ R_i K_{ei}) + \Omega_{e2}`. -/
@[nolint defsWithUnderscore]
def costDiffME2 : Matrix (V × (ErrorEdge G × n)) (V × (ErrorEdge G × n)) ℝ :=
  (Matrix.blockDiagonal fun i : V ↦
    (errFeedbackBlock Ke i)ᵀ * R i * errFeedbackBlock Ke i).submatrix Prod.swap Prod.swap +
    omegaE2 G B Ke Pe

/-- Definitional formula for `costDiffME2`. -/
lemma costDiffM_e2_def :
    costDiffME2 G B R Ke Pe =
      (Matrix.blockDiagonal fun i : V ↦
        (errFeedbackBlock Ke i)ᵀ * R i * errFeedbackBlock Ke i).submatrix Prod.swap Prod.swap +
        omegaE2 G B Ke Pe := by
  rfl

/-- Block-entry characterization of `costDiffME2`. -/
@[simp]
lemma costDiffM_e2_apply (i j : V) (r c : ErrorEdge G × n) :
    costDiffME2 G B R Ke Pe (i, r) (j, c) =
      (if i = j then ((errFeedbackBlock Ke i)ᵀ * R i * errFeedbackBlock Ke i) r c else 0) +
        omegaE2 G B Ke Pe (i, r) (j, c) := by
  simp [costDiffM_e2_def, Matrix.blockDiagonal_apply]

/-- Symmetric block cost-perturbation matrix `D_e = fromBlocks 0 M_{e1} M_{e1}ᵀ M_{e2}`. -/
@[nolint defsWithUnderscore]
def costDiffBlockErr :
    Matrix ((ErrorEdge G × n) ⊕ (V × (ErrorEdge G × n)))
      ((ErrorEdge G × n) ⊕ (V × (ErrorEdge G × n))) ℝ :=
  Matrix.fromBlocks 0 (costDiffME1 G A B R Ke Pe) (costDiffME1 G A B R Ke Pe)ᵀ
    (costDiffME2 G B R Ke Pe)

/-- Definitional formula for `costDiffBlockErr`. -/
lemma costDiffBlock_err_def :
    costDiffBlockErr G A B R Ke Pe =
      Matrix.fromBlocks 0 (costDiffME1 G A B R Ke Pe) (costDiffME1 G A B R Ke Pe)ᵀ
        (costDiffME2 G B R Ke Pe) := by
  rfl

/-- Top-left block entry of `costDiffBlockErr`. -/
@[simp]
lemma costDiffBlock_err_inl_inl (r c : ErrorEdge G × n) :
    costDiffBlockErr G A B R Ke Pe (Sum.inl r) (Sum.inl c) = 0 := by rfl

/-- Top-right block entry of `costDiffBlockErr`. -/
@[simp]
lemma costDiffBlock_err_inl_inr (r : ErrorEdge G × n) (c : V × (ErrorEdge G × n)) :
    costDiffBlockErr G A B R Ke Pe (Sum.inl r) (Sum.inr c) =
      costDiffME1 G A B R Ke Pe r c := by rfl

/-- Bottom-left block entry of `costDiffBlockErr`. -/
@[simp]
lemma costDiffBlock_err_inr_inl (r : V × (ErrorEdge G × n)) (c : ErrorEdge G × n) :
    costDiffBlockErr G A B R Ke Pe (Sum.inr r) (Sum.inl c) =
      costDiffME1 G A B R Ke Pe c r := by rfl

/-- Bottom-right block entry of `costDiffBlockErr`. -/
@[simp]
lemma costDiffBlock_err_inr_inr (r c : V × (ErrorEdge G × n)) :
    costDiffBlockErr G A B R Ke Pe (Sum.inr r) (Sum.inr c) =
      costDiffME2 G B R Ke Pe r c := by rfl

end ErrorCostDiffMatrices

/-! ### One-step telescoping identity and Theorem 2 -/

section ErrorCostDifferenceTheorems

variable {V n : Type*} {m p : V → Type*}
  [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
  [Fintype n] [∀ i, Fintype (m i)] [DecidableEq (Σ i, m i)] [∀ i, Fintype (p i)]

/-- Exact one-step telescoping identity for the distributed relative-error consensus stage cost
under a DARE solution `Pe` (`Optimal-Consensus0922.tex`, Theorem 2 proof). -/
theorem consensusStageCost_distributed_eq
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ)
    (Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ)
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ}
    (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef) (hPe : Pe.PosSemidef)
    (hdare : Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe = Pe)
    (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) (k : ℕ) :
    let Ke := centralizedErrorGain G A B R Pe
    let x := distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀
    let eHat := distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀
    consensusStageCost G Q R (x k) (distributedErrorControl Ke (eHat k)) =
      (errorVector G (x k) ⬝ᵥ (Pe *ᵥ errorVector G (x k)) -
        errorVector G (x (k + 1)) ⬝ᵥ (Pe *ᵥ errorVector G (x (k + 1)))) +
        augErrorVec G A B Ke H Upsilon x₀ eHat₀ k ⬝ᵥ
          (costDiffBlockErr G A B R Ke Pe *ᵥ augErrorVec G A B Ke H Upsilon x₀ eHat₀ k) := by
  intro Ke x eHat
  let ek := errorVector G (x k)
  let etilde := errorObsTilde G A B Ke H Upsilon x₀ eHat₀ k
  let Zk := stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k
  let Kei := errFeedbackBlock Ke
  let Acl := tildeAErr G A + barB G B * Ke
  let Ω := omegaE G B Ke
  have hstein : Pe - Aclᵀ * Pe * Acl = tildeQErr G Q + Keᵀ * rDiag R * Ke := by
    have hs := Matrix.steinLinearMap_of_dare (posSemidef_tildeQ_err G hQ) (posDef_R_diag hR)
      hPe hdare
    have hAcl : tildeAErr G A -
        barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe = Acl := by
      dsimp only [Acl, Ke]
      rw [centralizedErrorGain_def, add_mul_dareFeedbackGain]
    rw [Matrix.steinLinearMap_apply, hAcl] at hs
    dsimp only [Ke]
    rw [centralizedErrorGain_def, dareFeedbackGain_def, Matrix.transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    exact hs
  have htelescope : ek ⬝ᵥ (Pe *ᵥ ek) -
      errorVector G (x (k + 1)) ⬝ᵥ (Pe *ᵥ errorVector G (x (k + 1))) =
      ek ⬝ᵥ ((tildeQErr G Q + Keᵀ * rDiag R * Ke) *ᵥ ek) -
        2 * (ek ⬝ᵥ ((Aclᵀ * Pe * Ω) *ᵥ Zk)) - Zk ⬝ᵥ (omegaE2 G B Ke Pe *ᵥ Zk) := by
    rw [show x (k + 1) = distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ (k + 1) from rfl,
      errorVector_distributed_succ]
    change ek ⬝ᵥ (Pe *ᵥ ek) - (Acl *ᵥ ek + Ω *ᵥ Zk) ⬝ᵥ (Pe *ᵥ (Acl *ᵥ ek + Ω *ᵥ Zk)) = _
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_mulVec_symm hPe.isHermitian.isSymm (Ω *ᵥ Zk) (Acl *ᵥ ek),
      ← dotProduct_transpose_mul_mul_vec Acl Pe Acl ek ek,
      ← dotProduct_transpose_mul_mul_vec Acl Pe Ω ek Zk,
      ← dotProduct_transpose_mul_mul_vec Ω Pe Ω Zk Zk, ← omega_e2_def]
    have he_eq : ek ⬝ᵥ (Pe *ᵥ ek) - ek ⬝ᵥ ((Aclᵀ * Pe * Acl) *ᵥ ek) =
        ek ⬝ᵥ ((tildeQErr G Q + Keᵀ * rDiag R * Ke) *ᵥ ek) := by
      rw [← dotProduct_sub, ← sub_mulVec, hstein]
    linarith
  have hpert : augErrorVec G A B Ke H Upsilon x₀ eHat₀ k ⬝ᵥ
      (costDiffBlockErr G A B R Ke Pe *ᵥ augErrorVec G A B Ke H Upsilon x₀ eHat₀ k) =
      2 * (ek ⬝ᵥ ((Aclᵀ * Pe * Ω) *ᵥ Zk)) - 2 * (ek ⬝ᵥ (omegaE1 G R Ke *ᵥ Zk)) +
        (∑ i : V, etilde i ⬝ᵥ (((Kei i)ᵀ * R i * Kei i) *ᵥ etilde i)) +
        Zk ⬝ᵥ (omegaE2 G B Ke Pe *ᵥ Zk) := by
    rw [augErrorVec_def, costDiffBlock_err_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
      zero_add, sum_elim_dotProduct]
    change ek ⬝ᵥ (costDiffME1 G A B R Ke Pe *ᵥ Zk) +
      Zk ⬝ᵥ ((costDiffME1 G A B R Ke Pe)ᵀ *ᵥ ek + costDiffME2 G B R Ke Pe *ᵥ Zk) = _
    rw [dotProduct_add, dotProduct_mulVec Zk, vecMul_transpose, dotProduct_comm _ ek,
      costDiffM_e1_def, sub_mulVec, dotProduct_sub]
    have hsub : Zk ⬝ᵥ (costDiffME2 G B R Ke Pe *ᵥ Zk) - Zk ⬝ᵥ (omegaE2 G B Ke Pe *ᵥ Zk) =
        ∑ i : V, etilde i ⬝ᵥ (((Kei i)ᵀ * R i * Kei i) *ᵥ etilde i) := by
      rw [← dotProduct_sub, ← sub_mulVec]
      change (∑ r : V × (ErrorEdge G × n), Zk r *
        ∑ c : V × (ErrorEdge G × n),
          (costDiffME2 G B R Ke Pe r c - omegaE2 G B Ke Pe r c) * Zk c) = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∑ r : ErrorEdge G × n, Zk (i, r) * ∑ c : V × (ErrorEdge G × n), _) =
        ∑ r : ErrorEdge G × n, _ * ∑ c : ErrorEdge G × n, _
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fintype.sum_prod_type]
      dsimp only [Zk, etilde, Kei]
      rw [stackErrorObsTilde_apply]
      congr 1
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [costDiffM_e2_apply, stackErrorObsTilde_apply, ↓reduceIte, add_sub_cancel_right]
    change (ek ⬝ᵥ ((Aclᵀ * Pe * Ω) *ᵥ Zk) - ek ⬝ᵥ (omegaE1 G R Ke *ᵥ Zk)) + _ = _
    linarith
  have homega1 : ek ⬝ᵥ (omegaE1 G R Ke *ᵥ Zk) =
      ∑ i : V, (Kei i *ᵥ ek) ⬝ᵥ (R i *ᵥ (Kei i *ᵥ etilde i)) := by
    rw [omega_e1_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hZi : (fun c ↦ Zk (i, c)) = etilde i :=
      funext fun c ↦ stackErrorObsTilde_apply G A B Ke H Upsilon x₀ eHat₀ k i c
    rw [hZi]
    exact dotProduct_transpose_mul_mul_vec (Kei i) (R i) (Kei i) ek (etilde i)
  have hstage : consensusStageCost G Q R (x k) (distributedErrorControl Ke (eHat k)) =
      ek ⬝ᵥ ((tildeQErr G Q + Keᵀ * rDiag R * Ke) *ᵥ ek) -
        2 * (ek ⬝ᵥ (omegaE1 G R Ke *ᵥ Zk)) +
        ∑ i : V, etilde i ⬝ᵥ (((Kei i)ᵀ * R i * Kei i) *ᵥ etilde i) := by
    rw [consensusStageCost_eq_error_lqrStageCost, dotProduct_R_diag_mulVec,
      unstackInput_stackInput, add_mulVec, dotProduct_add, transpose_mul_R_diag_mul,
      ← sum_matrix_mulVec, dotProduct_sum, homega1]
    have hu_i (i : V) : distributedErrorControl Ke (eHat k) i ⬝ᵥ
        (R i *ᵥ distributedErrorControl Ke (eHat k) i) =
        ek ⬝ᵥ (((Kei i)ᵀ * R i * Kei i) *ᵥ ek) -
          2 * ((Kei i *ᵥ ek) ⬝ᵥ (R i *ᵥ (Kei i *ᵥ etilde i))) +
          etilde i ⬝ᵥ (((Kei i)ᵀ * R i * Kei i) *ᵥ etilde i) := by
      rw [distributedErrorControl_def, show eHat k i = ek - etilde i by
        dsimp only [ek, etilde, x, eHat]
        rw [errorObsTilde_def, sub_sub_cancel]]
      change (Kei i *ᵥ (ek - etilde i)) ⬝ᵥ (R i *ᵥ (Kei i *ᵥ (ek - etilde i))) = _
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_mulVec_symm (hR i).isHermitian.isSymm (Kei i *ᵥ etilde i) (Kei i *ᵥ ek),
        dotProduct_transpose_mul_mul_vec (Kei i) (R i) (Kei i) ek ek,
        dotProduct_transpose_mul_mul_vec (Kei i) (R i) (Kei i)]
      ring
    simp_rw [hu_i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change ek ⬝ᵥ (tildeQErr G Q *ᵥ ek) + _ = _
    dsimp only [Kei]
    linarith
  linarith [htelescope, hpert, hstage]

private lemma consensusCost_centralized_eq_of_isStabilizingDARE [DecidableEq n]
    {A : Matrix n n ℝ} {B : ∀ i : V, Matrix n (m i) ℝ}
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ}
    (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef)
    (hstab : Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe)
    (y₀ : V → n → ℝ) :
    let Ke := centralizedErrorGain G A B R Pe
    let K_vec : (V → n → ℝ) → ∀ i : V, m i → ℝ := fun y ↦ unstackInput (Ke *ᵥ errorVector G y)
    let xstar := closedLoopAgentTrajectory A B K_vec y₀
    consensusCost G Q R xstar (fun k ↦ K_vec (xstar k)) 0 =
      errorVector G y₀ ⬝ᵥ (Pe *ᵥ errorVector G y₀) := by
  intro Ke K_vec xstar
  have hhs := Matrix.hasSum_stageCost_of_isStabilizingDARE (posSemidef_tildeQ_err G hQ)
    (posDef_R_diag hR) hstab (errorVector G y₀)
  have hA_eq : tildeAErr G A -
      barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe =
      tildeAErr G A + barB G B * Ke := by
    dsimp only [Ke]
    rw [centralizedErrorGain_def, add_mul_dareFeedbackGain]
  have hstage_eq : ∀ k : ℕ,
      consensusStageCost G Q R (xstar (0 + k)) (K_vec (xstar (0 + k))) =
        (((tildeAErr G A -
            barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe) ^ k) *ᵥ
            errorVector G y₀) ⬝ᵥ
          (tildeQErr G Q *ᵥ
            (((tildeAErr G A -
              barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe) ^ k) *ᵥ
              errorVector G y₀)) +
          (-(Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe *ᵥ
            (((tildeAErr G A -
              barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe) ^ k) *ᵥ
              errorVector G y₀))) ⬝ᵥ
            (rDiag R *ᵥ
              (-(Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe *ᵥ
                (((tildeAErr G A -
                  barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe) ^ k) *ᵥ
                  errorVector G y₀)))) := fun k ↦ by
    rw [Nat.zero_add, consensusStageCost_eq_error_lqrStageCost, hA_eq]
    have htr : errorVector G (xstar k) =
        ((tildeAErr G A + barB G B * Ke) ^ k) *ᵥ errorVector G y₀ := by
      dsimp only [xstar, K_vec]
      exact errorVector_closedLoopAgentTrajectory G A B Ke y₀ k
    have hst : stackInput (K_vec (xstar k)) =
        -(Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe *ᵥ
          errorVector G (xstar k)) := by
      simp only [K_vec, stackInput_unstackInput, Ke, centralizedErrorGain_def,
        dareFeedbackGain_def, Matrix.neg_mulVec]
    rw [hst, htr]
  rw [consensusCost_def]
  exact (hhs.congr_fun hstage_eq).tsum_eq

variable [DecidableEq n]

/-- **Theorem 2 (L963–1146)**: Under `Q ⪰ 0`,
`R_i ≻ 0`, stabilizing DARE solution `Pe`, and Schur-stable `\tilde{A}_{ec}`:
(a) Stage cost and perturbation quadratic forms are summable for every start time `s`,
(b) `consensusCost G Q R x ustar s = e(s)ᵀ Pe e(s) + ∑' k, z(s+k)ᵀ D_e z(s+k)` (Eq. (24)),
(c) The difference against Lemma 1's centralized optimal cost starting at `x(s)` equals
    `∑' k, z(s+k)ᵀ D_e z(s+k)` (Eq. (25)),
(d) `0 ≤ ΔJ s`,
(e) Explicit geometric upper bound `ΔJ s ≤ abar * γ ^ (2 * s)` (Eq. (28)),
(f) `Tendsto ΔJ atTop (𝓝 0)` and `∀ ε > 0, ∃ M, ∀ s ≥ M, ΔJ s < ε`. -/
theorem theorem2_errorCostDifference
    {A : Matrix n n ℝ} {B : ∀ i : V, Matrix n (m i) ℝ}
    {H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ}
    {Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ}
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ}
    (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef)
    (hstab : Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe)
    (hAec : (tildeAEc G A B (centralizedErrorGain G A B R Pe) H Upsilon).IsSchurStable)
    (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) :
    let Ke := centralizedErrorGain G A B R Pe
    let K_vec : (V → n → ℝ) → ∀ i : V, m i → ℝ := fun y ↦ unstackInput (Ke *ᵥ errorVector G y)
    let x := distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀
    let ustar (k : ℕ) :=
      distributedErrorControl Ke (distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k)
    let z := augErrorVec G A B Ke H Upsilon x₀ eHat₀
    let D := costDiffBlockErr G A B R Ke Pe
    let ΔJ (s : ℕ) :=
      consensusCost G Q R x ustar s - errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s))
    (∀ s : ℕ,
      Summable (fun k ↦ consensusStageCost G Q R (x (s + k)) (ustar (s + k))) ∧
      Summable (fun k ↦ z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) ∧
      consensusCost G Q R x ustar s =
        errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s)) +
          ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
      consensusCost G Q R x ustar s -
        consensusCost G Q R (closedLoopAgentTrajectory A B K_vec (x s))
          (fun k ↦ K_vec (closedLoopAgentTrajectory A B K_vec (x s) k)) 0 =
        ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
      0 ≤ ΔJ s) ∧
    (∃ a > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      let abar := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 (z 0)‖ ^ 2 *
        (a ^ 2 / (1 - γ ^ 2))
      ∀ s : ℕ, ΔJ s ≤ abar * γ ^ (2 * s)) ∧
    Tendsto ΔJ atTop (𝓝 0) ∧
    ∀ ε > 0, ∃ M : ℕ, ∀ s ≥ M, ΔJ s < ε := by
  intro Ke K_vec x ustar z D ΔJ
  obtain ⟨hPe_psd, hdare, _⟩ := Matrix.isStabilizingDARE_iff.mp hstab
  obtain ⟨hbar, herr0, -, -⟩ := theorem1_errorConsensus G hstab rfl hAec
  obtain ⟨a, ha, γ, hγ, haug⟩ := exists_augError_geometric_bound G hbar
  let P_aug : Matrix ((ErrorEdge G × n) ⊕ (V × (ErrorEdge G × n)))
      ((ErrorEdge G × n) ⊕ (V × (ErrorEdge G × n))) ℝ :=
    Matrix.fromBlocks Pe 0 0 0
  have heP_eq (t : ℕ) : errorVector G (x t) ⬝ᵥ (Pe *ᵥ errorVector G (x t)) =
      z t ⬝ᵥ (P_aug *ᵥ z t) := by
    dsimp only [z, P_aug]
    rw [augErrorVec_def, Matrix.fromBlocks_mulVec, sum_elim_dotProduct]
    simp [x]
  have hsum_D (s : ℕ) : Summable (fun k ↦ z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) ∧
      (∑' k : ℕ, z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 (z 0)‖ ^ 2 *
          (a ^ 2 / (1 - γ ^ 2)) * γ ^ (2 * s) :=
    summable_and_tsum_quad_le_of_bound hγ (haug x₀ eHat₀) D s
  have hsum_P (s : ℕ) : Summable (fun k ↦ errorVector G (x (s + k)) ⬝ᵥ
      (Pe *ᵥ errorVector G (x (s + k)))) :=
    (summable_and_tsum_quad_le_of_bound hγ (haug x₀ eHat₀) P_aug s).1.congr fun k ↦
      (heP_eq (s + k)).symm
  have hstage_hs (s : ℕ) : HasSum (fun k ↦ consensusStageCost G Q R (x (s + k)) (ustar (s + k)))
      (errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s)) +
        ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) := by
    have htel := hasSum_sub_succ_of_summable (hsum_P s)
    simp only [Nat.add_zero] at htel
    exact (htel.add (hsum_D s).1.hasSum).congr_fun fun k ↦
      consensusStageCost_distributed_eq G A B H Upsilon hQ hR hPe_psd hdare x₀ eHat₀ (s + k)
  have hcost_eq (s : ℕ) : consensusCost G Q R x ustar s =
      errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s)) +
        ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) := by
    rw [consensusCost_def]
    exact (hstage_hs s).tsum_eq
  have hdiff_cent (s : ℕ) :
      consensusCost G Q R x ustar s -
        consensusCost G Q R (closedLoopAgentTrajectory A B K_vec (x s))
          (fun k ↦ K_vec (closedLoopAgentTrajectory A B K_vec (x s) k)) 0 =
        ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) := by
    rw [hcost_eq s, consensusCost_centralized_eq_of_isStabilizingDARE G hQ hR hstab (x s)]
    ring
  have hnonneg (s : ℕ) : 0 ≤ ΔJ s := by
    let u_s (k : ℕ) := stackInput (ustar (s + k))
    let e_s := Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s
    have htraj_s (k : ℕ) : errorVector G (x (s + k)) = e_s k := by
      have hx_ag := distributedErrorAgentTraj_eq_agentTrajectory G A B Ke H Upsilon x₀ eHat₀
      dsimp only [x, e_s]
      rw [hx_ag (s + k), hx_ag s, errorVector_agentTrajectory_eq_controlTrajectory,
        errorVector_agentTrajectory_eq_controlTrajectory, controlTrajectory_add]
    have hstage_lqr (k : ℕ) : consensusStageCost G Q R (x (s + k)) (ustar (s + k)) =
        e_s k ⬝ᵥ (tildeQErr G Q *ᵥ e_s k) + u_s k ⬝ᵥ (rDiag R *ᵥ u_s k) := by
      rw [consensusStageCost_eq_error_lqrStageCost, ← htraj_s k]
    have he_lim : Tendsto e_s atTop (𝓝 0) :=
      ((tendsto_add_atTop_iff_nat s).mpr (herr0 x₀ eHat₀)).congr fun k ↦ by
        rw [add_comm k s, htraj_s k]
    have hle := Matrix.le_tsum_stageCost_of_isStabilizingDARE (posDef_R_diag hR) hstab he_lim
      ((hstage_hs s).summable.congr hstage_lqr)
    have hcost_lqr : consensusCost G Q R x ustar s =
        ∑' k, (e_s k ⬝ᵥ (tildeQErr G Q *ᵥ e_s k) + u_s k ⬝ᵥ (rDiag R *ᵥ u_s k)) := by
      rw [consensusCost_def]
      exact tsum_congr hstage_lqr
    dsimp only [ΔJ]
    linarith
  let abar := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 (z 0)‖ ^ 2 *
    (a ^ 2 / (1 - γ ^ 2))
  have hgeom_bound (s : ℕ) : ΔJ s ≤ abar * γ ^ (2 * s) := by
    rw [show ΔJ s = ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) by dsimp only [ΔJ]; linarith [hcost_eq s]]
    exact (hsum_D s).2
  have htendsto : Tendsto ΔJ atTop (𝓝 0) := squeeze_zero hnonneg hgeom_bound <| by
    simpa only [← pow_mul, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg γ)
      (pow_lt_one₀ hγ.1.le hγ.2 two_ne_zero)).const_mul abar
  refine ⟨fun s ↦ ⟨(hstage_hs s).summable, (hsum_D s).1, hcost_eq s, hdiff_cent s, hnonneg s⟩,
    ⟨a, ha, γ, hγ, hgeom_bound⟩, htendsto, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htendsto ε hε
  exact ⟨M, fun s hs ↦ by
    have hd := hM s hs
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg s)] at hd⟩

/-- Theorem 2 specialized to a unique positive definite error-DARE solution `Pe` (`Q ⪰ 0`,
`R_i ≻ 0`, and Schur-stable `\tilde{A}_{ec}`). -/
theorem theorem2_errorCostDifference_unique_posDef
    {A : Matrix n n ℝ} {B : ∀ i : V, Matrix n (m i) ℝ}
    {H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ}
    {Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ}
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ}
    (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef) (hPe : Pe.PosDef)
    (hdare : Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe = Pe)
    (huniq : ∀ P' : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ, P'.PosDef →
      Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) P' = P' →
      P' = Pe)
    (hAec : (tildeAEc G A B (centralizedErrorGain G A B R Pe) H Upsilon).IsSchurStable)
    (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) :
    let Ke := centralizedErrorGain G A B R Pe; let D := costDiffBlockErr G A B R Ke Pe
    let x := distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀
    let eHat := distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀
    let ustar := fun k ↦ distributedErrorControl Ke (eHat k)
    let z := augErrorVec G A B Ke H Upsilon x₀ eHat₀
    let ΔJ (s : ℕ) :=
      consensusCost G Q R x ustar s - errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s))
    Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe ∧
      (∀ s : ℕ,
        consensusCost G Q R x ustar s =
          errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s)) +
            ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
        0 ≤ ΔJ s) ∧
      (∃ a > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ s : ℕ,
        ΔJ s ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 (z 0)‖ ^ 2 *
          (a ^ 2 / (1 - γ ^ 2)) * γ ^ (2 * s)) ∧
      Tendsto ΔJ atTop (𝓝 0) := by
  have hstab := isStabilizingDARE_of_unique_posDef_dare
    (posSemidef_tildeQ_err G hQ) (posDef_R_diag hR) hPe hdare huniq
  obtain ⟨hall, hgeom, htend, -⟩ := theorem2_errorCostDifference G hQ hR hstab hAec x₀ eHat₀
  exact ⟨hstab, fun s ↦ ⟨(hall s).2.2.1, (hall s).2.2.2.2⟩, hgeom, htend⟩

/-- Theorem 2 when `Q.PosDef` and `Pe.PosDef`: any positive definite DARE solution `Pe` is
automatically stabilizing without a uniqueness hypothesis. -/
theorem theorem2_errorCostDifference_posDef_Q
    {A : Matrix n n ℝ} {B : ∀ i : V, Matrix n (m i) ℝ}
    {H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ}
    {Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ}
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ}
    (hQ : Q.PosDef) (hR : ∀ i, (R i).PosDef) (hPe : Pe.PosDef)
    (hdare : Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe = Pe)
    (hAec : (tildeAEc G A B (centralizedErrorGain G A B R Pe) H Upsilon).IsSchurStable)
    (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) :
    let Ke := centralizedErrorGain G A B R Pe; let z := augErrorVec G A B Ke H Upsilon x₀ eHat₀
    let x := distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀
    let u (k : ℕ) :=
      distributedErrorControl Ke (distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k)
    let D := costDiffBlockErr G A B R Ke Pe
    Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe ∧
      (∀ s : ℕ,
        Summable (fun k ↦ consensusStageCost G Q R (x (s + k)) (u (s + k))) ∧
        consensusCost G Q R x u s =
          errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s)) +
            ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
        0 ≤ consensusCost G Q R x u s - errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s))) ∧
      Tendsto (fun s ↦ consensusCost G Q R x u s -
        errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s))) atTop (𝓝 0) ∧
      ∀ ε > 0, ∃ M : ℕ, ∀ s ≥ M,
        consensusCost G Q R x u s - errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s)) < ε := by
  have hstab := isStabilizingDARE_of_posDef_of_posDef_Q
    (posDef_tildeQ_err G hQ) (posDef_R_diag hR) hPe hdare
  obtain ⟨hall, -, htend, heps⟩ :=
    theorem2_errorCostDifference G hQ.posSemidef hR hstab hAec x₀ eHat₀
  exact ⟨hstab, fun s ↦ ⟨(hall s).1, (hall s).2.2.1, (hall s).2.2.2.2⟩, htend, heps⟩

/-- Theorem 2 certified via observer gain LMI feasibility `(-observerGainLMI (tildeAEc ...) ρ)
.PosSemidef` with `ρ < 1` (Eq. (23)). -/
theorem theorem2_errorCostDifference_of_observerGainLMI
    {A : Matrix n n ℝ} {B : ∀ i : V, Matrix n (m i) ℝ}
    {H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ}
    {Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ}
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ} {ρ : ℝ}
    (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef)
    (hstab : Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe)
    (hρ : ρ < 1)
    (hlmi : (-observerGainLMI
      (tildeAEc G A B (centralizedErrorGain G A B R Pe) H Upsilon) ρ).PosSemidef)
    (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) :
    let Ke := centralizedErrorGain G A B R Pe
    let K_vec : (V → n → ℝ) → ∀ i : V, m i → ℝ := fun y ↦ unstackInput (Ke *ᵥ errorVector G y)
    let x := distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀
    let eHat := distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀
    let ustar (k : ℕ) := distributedErrorControl Ke (eHat k)
    let z := augErrorVec G A B Ke H Upsilon x₀ eHat₀; let D := costDiffBlockErr G A B R Ke Pe
    (tildeAEc G A B Ke H Upsilon).IsSchurStable ∧
      (∀ s : ℕ,
        consensusCost G Q R x ustar s -
          consensusCost G Q R (closedLoopAgentTrajectory A B K_vec (x s))
            (fun k ↦ K_vec (closedLoopAgentTrajectory A B K_vec (x s) k)) 0 =
          ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
        0 ≤ consensusCost G Q R x ustar s -
          errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s))) ∧
      (∃ a > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        let abar := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖WithLp.toLp 2 (z 0)‖ ^ 2 *
          (a ^ 2 / (1 - γ ^ 2))
        ∀ s : ℕ, consensusCost G Q R x ustar s -
          errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s)) ≤ abar * γ ^ (2 * s)) ∧
      Tendsto (fun s ↦ consensusCost G Q R x ustar s -
        errorVector G (x s) ⬝ᵥ (Pe *ᵥ errorVector G (x s))) atTop (𝓝 0) := by
  have hAec := isSchurStable_of_observerGainLMI hρ hlmi
  obtain ⟨hall, hgeom, htend, -⟩ := theorem2_errorCostDifference G hQ hR hstab hAec x₀ eHat₀
  exact ⟨hAec, fun s ↦ ⟨(hall s).2.2.2.1, (hall s).2.2.2.2⟩, hgeom, htend⟩

end ErrorCostDifferenceTheorems

end Papers.arxiv_2309_12577
