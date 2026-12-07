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

public import Papers.arxiv_2409_09810.EllipticStein
public import Papers.arxiv_2409_09810.InverseMoment
public import Papers.arxiv_2409_09810.SmoothedTVHessian
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Dimension-Independent Posterior Smoothing Error (`\label{thm:TV_ApproxErr}`)

Specializes the uniform block-diagonal Hessian dominance and elliptic Stein–Poisson machinery to the
`ε`-smoothed TV posterior `smoothedPosteriorPotential lam δ ε A y`, proving Lemma A.1
(`\label{lem:PoisGrad}`) and Theorem 3.1 (`\label{thm:TV_ApproxErr}`): under `c`-diagonal block
dominance of `Aᵀ * A`, Moore block sparsity, uniform block norm bound `CA`, and
`λ / δ ≥ 64 m / (c √ε)`, the blockwise `1`-Wasserstein error `max_i W₁(π_i, π_{ε,i})` is bounded
by `C * ε` with a dimension-independent constant `C` independent of `n`, `b = (n / m)²`, `A`, `y`,
`c`, and `ε`.

## Main declarations

* `Papers.«arxiv-2409.09810».hasUniformBlockHessianDominance_smoothedPosteriorPotential`: verifies
  `HasUniformBlockHessianDominance` for `smoothedPosteriorPotential` with margin `lam * c / 2`.
* `Papers.«arxiv-2409.09810».exists_stein_poisson_solution_smoothedPosterior`,
  `Papers.«arxiv-2409.09810».stein_poisson_unique_up_to_const_smoothedPosterior`: Lemma A.1
  (`\label{lem:PoisGrad}`, `\label{eq:PoisEqn}`, `\label{eq:PoisGrad}`), existence, bounded-gradient
  uniqueness up to a constant, and `∑ j, ‖∇_j u‖_∞ ≤ 2 λ⁻¹ c⁻¹`.
* `Papers.«arxiv-2409.09810».integral_norm_imageBlock_gradient_smoothedPosteriorPotential_sub_le`:
  blockwise `L¹(π)` smoothing drift discrepancy bound (`\label{eq:pf_ref2}`).
* `Papers.«arxiv-2409.09810».wasserstein_one_blockMarginal_le_explicit`,
  `Papers.«arxiv-2409.09810».wasserstein_one_blockMarginal_le_mul_eps`: Theorem 3.1
  (`\label{thm:TV_ApproxErr}`), dimension-independent `max_i W₁(π_i, π_{ε,i}) ≤ C ε`.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 3 (`\label{thm:TV_ApproxErr}`, lines 443–455) and
  Appendix A.1 (`\label{eq:PoisEqn}`, `\label{eq:Pf_ctr1}`, `\label{eq:pf_ref2}`,
  `\label{lem:PoisGrad}`, lines 965–1133).

## Formalization notes

* Uniqueness up to a constant in `\label{lem:PoisGrad}` (`final.tex:1034–1039`) requires bounded
  gradient (`WholeSpaceIBP.steinHomogeneous1DCounterexample_spec` shows unbounded homogeneous
  solutions exist without it).
* `\label{thm:TV_ApproxErr}` closes unconditionally for all pixels (including the bottom-right
  corner where `\label{lem:Inv_Ctrl}` diverges) via the universal `O(√ε)` 1D-marginal bound in
  `InverseMoment.integral_one_sub_norm_div_sqrt_le`.
-/

public section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory ProbabilityTheory TauCeti
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

section SmoothedPosteriorStein

private lemma ratio_mul_le_of_div_le {m : ℕ} {lam δ c ε : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hε : 0 < ε) (hratio : 64 * (m : ℝ) / (c * Real.sqrt ε) ≤ lam / δ) :
    64 * (m : ℝ) * δ ≤ lam * c * Real.sqrt ε := by
  have hden : 0 < c * Real.sqrt ε := mul_pos hc (Real.sqrt_pos.mpr hε)
  have hmul := (div_le_div_iff₀ hden hδ).mp hratio
  linarith

private lemma hessianBlock_likelihoodPotential_eq {n m : ℕ} (hm : m ∣ n) (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n)
    (j k : Fin (n / m) × Fin (n / m)) :
    hessianBlock hm (likelihoodPotential lam A y) x j k =
      lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) j k) := by
  ext u
  rw [hessianBlock_apply, fderiv_gradient_likelihoodPotential, smul_apply, map_smul,
    imageBlock_toEuclideanCLM_eq_sum hm,
    Finset.sum_eq_single k
      (fun l _ hlk ↦ by rw [imageBlock_embedImageBlock_of_ne hm hlk, map_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
    imageBlock_embedImageBlock_same]
  rfl

/-- Uniform block-diagonal Hessian dominance for `smoothedPosteriorPotential lam δ ε A y` with
margin `lam * c / 2`, assuming `IsBlockDiagDominant hm c (Aᵀ * A)` and
`64 * m * δ ≤ lam * c * √ε` (`\label{eq:diag_dominant}`). -/
theorem hasUniformBlockHessianDominance_smoothedPosteriorPotential {n m : ℕ} (hm : m ∣ n)
    (hm_pos : 0 < m) {lam δ c ε : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ) (hε : 0 < ε)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hC : IsBlockDiagDominant hm c (Aᵀ * A))
    (hratio : 64 * (m : ℝ) * δ ≤ lam * c * Real.sqrt ε) (y : GridSpace n) :
    ∃ L₂ L₃ L₄ : ℝ,
      HasUniformBlockHessianDominance hm (smoothedPosteriorPotential lam δ ε A y)
        (lam * c / 2) L₂ L₃ L₄ := by
  rcases (isBlockDiagDominant_iff hm c (Aᵀ * A)).mp hC with ⟨hc, _, M, hMsym, hdiag, hoff, hdom⟩
  obtain ⟨L₃, hL₃_nn, hL₃⟩ :=
    exists_norm_iteratedFDeriv_three_smoothedPosteriorPotential_le lam δ hε A y
  obtain ⟨L₄, hL₄_nn, hL₄⟩ :=
    exists_norm_iteratedFDeriv_four_smoothedPosteriorPotential_le lam δ hε A y
  let L₂ : ℝ := |lam| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)‖ + 8 * |δ| / Real.sqrt ε
  refine ⟨L₂, L₃, L₄, ?_⟩
  rw [hasUniformBlockHessianDominance_iff]
  refine ⟨(contDiff_smoothedPosteriorPotential lam δ hε A y).of_le (by exact_mod_cast le_top),
    by positivity, by positivity, hL₃_nn, hL₄_nn, ?_, hL₃, hL₄, ?_⟩
  · intro x
    rw [fderiv_gradient_smoothedPosteriorPotential lam δ hε A y x]
    refine (norm_add_le _ _).trans
      (add_le_add ?_ (opNorm_fderiv_gradient_smoothedTVPotential_le δ hε x))
    rw [norm_smul, Real.norm_eq_abs]
  · let M_eff : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ :=
      fun j k ↦ if j = k then lam * M j j
        else lam * M j k + 4 * ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) * δ /
          Real.sqrt ε
    refine ⟨M_eff, ?_, ?_, ?_, ?_⟩
    · ext j k
      rw [Matrix.transpose_apply]
      dsimp only [M_eff]
      by_cases hjk : k = j
      · subst hjk; simp
      · have hkj : j ≠ k := Ne.symm hjk
        have hMjk : M k j = M j k := by
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun hMsym j) k
        simp only [hjk, hkj, ↓reduceIte, hMjk, Finset.inter_comm]
    · intro x j u
      simp only [M_eff, ↓reduceIte]
      rw [fderiv_gradient_smoothedPosteriorPotential lam δ hε A y x, add_apply,
        map_add, inner_add_right]
      have htv_nn : 0 ≤ ⟪u, imageBlock hm j
          (fderiv ℝ (∇ (smoothedTVPotential δ ε)) x (embedImageBlock hm j u))⟫_ℝ := by
        simpa [hessianBlock_apply] using
          inner_hessianBlock_smoothedTVPotential_diag_nonneg hm hδ hε x j u
      have hlike_eq : imageBlock hm j
          ((lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)) (embedImageBlock hm j u)) =
          lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) j j) u := by
        have h := congr_arg (fun T ↦ T u) (hessianBlock_likelihoodPotential_eq hm lam A y x j j)
        simpa [hessianBlock_apply, fderiv_gradient_likelihoodPotential] using h
      have hlike_lb : M j j * ‖u‖ ^ 2 ≤
          ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) j j) u⟫_ℝ := by
        have hpsd := (hdiag j).dotProduct_mulVec_nonneg u.ofLp
        have hin := Matrix.inner_toEuclideanCLM (matrixBlock hm (Aᵀ * A) j j - M j j • 1) u u
        rw [star_trivial, ← hin] at hpsd
        simp only [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
          inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hpsd
        linarith
      rw [hlike_eq, inner_smul_right]
      nlinarith [mul_le_mul_of_nonneg_left hlike_lb hlam.le]
    · intro x j k hjk u
      simp only [M_eff, hjk, ↓reduceIte]
      rw [fderiv_gradient_smoothedPosteriorPotential lam δ hε A y x, add_apply,
        map_add]
      have hlike_eq : imageBlock hm j
          ((lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)) (embedImageBlock hm k u)) =
          lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) j k) u := by
        have h := congr_arg (fun T ↦ T u) (hessianBlock_likelihoodPotential_eq hm lam A y x j k)
        simpa [hessianBlock_apply, fderiv_gradient_likelihoodPotential] using h
      have h1 : ‖lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) j k) u‖ ≤
          lam * M j k * ‖u‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam.le]
        calc lam * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) j k) u‖
            ≤ lam * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) j k)‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hlam.le
          _ ≤ lam * (M j k * ‖u‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hoff j k hjk) (norm_nonneg u)) hlam.le
          _ = lam * M j k * ‖u‖ := by ring
      have h2 : ‖imageBlock hm j
            (fderiv ℝ (∇ (smoothedTVPotential δ ε)) x (embedImageBlock hm k u))‖ ≤
          (4 * ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) * δ / Real.sqrt ε) *
            ‖u‖ := by
        have htv := opNorm_hessianBlock_smoothedTVPotential_le_card hm δ hε x j k
        rw [abs_of_nonneg hδ] at htv
        rw [← hessianBlock_apply]
        calc ‖hessianBlock hm (smoothedTVPotential δ ε) x j k u‖
            ≤ ‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖ * ‖u‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (4 * ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) * δ /
                Real.sqrt ε) * ‖u‖ :=
              mul_le_mul_of_nonneg_right htv (norm_nonneg u)
      rw [hlike_eq]
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · intro j
      simp only [M_eff, ↓reduceIte]
      have hsum_eq : ∑ k ∈ Finset.univ.erase j, M_eff j k =
          lam * ∑ k ∈ Finset.univ.erase j, M j k +
            (4 * δ / Real.sqrt ε) *
              ∑ k ∈ Finset.univ.erase j,
                ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) := by
        have hcong : ∑ k ∈ Finset.univ.erase j, M_eff j k =
            ∑ k ∈ Finset.univ.erase j,
              (lam * M j k +
                (4 * δ / Real.sqrt ε) *
                  ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp only [M_eff, hjk, ↓reduceIte]; ring
        rw [hcong, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have htv_sum : (4 * δ / Real.sqrt ε) *
            ∑ k ∈ Finset.univ.erase j,
              ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) ≤
          lam * c / 2 := by
        have hcard : ∑ k ∈ Finset.univ.erase j,
            ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) ≤ 8 * (m : ℝ) := by
          exact_mod_cast sum_card_blockActivePixels_inter_le hm hm_pos j
        have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
        calc (4 * δ / Real.sqrt ε) *
              ∑ k ∈ Finset.univ.erase j,
                ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ)
            ≤ (4 * δ / Real.sqrt ε) * (8 * (m : ℝ)) := by gcongr
          _ = 32 * (m : ℝ) * δ / Real.sqrt ε := by ring
          _ ≤ (lam * c * Real.sqrt ε / 2) / Real.sqrt ε := by
              gcongr; linarith
          _ = lam * c / 2 := by field_simp [hsqrt_pos.ne']
      have hdom_mul : lam * (∑ k ∈ Finset.univ.erase j, M j k) + lam * c ≤ lam * M j j := by
        nlinarith [hdom j]
      linarith

/-- Lemma A.1 (`\label{lem:PoisGrad}`, `\label{eq:PoisEqn}`, `\label{eq:PoisGrad}`): under
`c`-diagonal block dominance of `Aᵀ * A` and `λ / δ ≥ 64 m / (c √ε)`, the Stein–Poisson equation
`Δ u(x) - ⟪∇ V_ε(x), ∇ u(x)⟫ = φ₀(xᵢ) - 𝔼_{π_ε}[φ₀(xᵢ)]` admits a `C²` solution `u` with
`∑_j ‖∇_j u‖_∞ ≤ 2 λ⁻¹ c⁻¹`. -/
theorem exists_stein_poisson_solution_smoothedPosterior {n m : ℕ} (hm : m ∣ n) (hn : 0 < n)
    {lam δ c ε : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hε : 0 < ε)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hC : IsBlockDiagDominant hm c (Aᵀ * A))
    (hratio : 64 * (m : ℝ) / (c * Real.sqrt ε) ≤ lam / δ)
    (y : GridSpace n) (i : Fin (n / m) × Fin (n / m))
    {φ₀ : GridSpace m → ℝ} (hφ₀ : LipschitzWith 1 φ₀) :
    let V := smoothedPosteriorPotential lam δ ε A y
    let ν := smoothedPosteriorMeasure lam δ ε A y
    ∃ u : GridSpace n → ℝ, ∃ B : Fin (n / m) × Fin (n / m) → ℝ,
      ContDiff ℝ 2 u ∧ u 0 = 0 ∧
      (∀ x, Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ =
        φ₀ (imageBlock hm i x) - ∫ z, φ₀ (imageBlock hm i z) ∂ν) ∧
      (∀ j, 0 ≤ B j) ∧
      (∀ x j, ‖imageBlock hm j (∇ u x)‖ ≤ B j) ∧
      (∑ j, B j ≤ 2 * lam⁻¹ * c⁻¹) ∧
      (∀ x, ‖∇ u x‖ ≤ 2 * lam⁻¹ * c⁻¹) := by
  intro V ν
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rcases zero_dvd_iff.mp hm with rfl; omega
    · exact hpos
  have hc : 0 < c := (isBlockDiagDominant_iff hm c (Aᵀ * A)).mp hC |>.1
  obtain ⟨L₂, L₃, L₄, hdom⟩ := hasUniformBlockHessianDominance_smoothedPosteriorPotential hm hm_pos
    hlam hδ.le hε hC (ratio_mul_le_of_div_le hδ hc hε hratio) y
  obtain ⟨u, B, hu_cd, hu0, hPDE, hB_nn, hu_blk, hB_sum, hu_grad, _⟩ :=
    exists_stein_poisson_solution_of_block_dominance hm hn hdom i hφ₀
  have hinv : (lam * c / 2)⁻¹ = 2 * lam⁻¹ * c⁻¹ := by field_simp [hlam.ne', hc.ne']
  rw [hinv] at hB_sum hu_grad
  refine ⟨u, B, hu_cd, hu0, ?_, hB_nn, hu_blk, hB_sum, hu_grad⟩
  intro x
  simpa only [ν, V, smoothedPosteriorMeasure_eq_normalizedDensityMeasure] using hPDE x

/-- Bounded-gradient uniqueness up to a constant for `C²` solutions of the smoothed-posterior
Stein–Poisson equation (`\label{lem:PoisGrad}`). -/
theorem stein_poisson_unique_up_to_const_smoothedPosterior {n m : ℕ} (hm : m ∣ n) (hm_pos : 0 < m)
    {lam δ c ε : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hε : 0 < ε)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hC : IsBlockDiagDominant hm c (Aᵀ * A))
    (hratio : 64 * (m : ℝ) / (c * Real.sqrt ε) ≤ lam / δ)
    (y : GridSpace n) {u₁ u₂ : GridSpace n → ℝ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hu_grad : ∃ B, ∀ x, ‖∇ u₁ x‖ ≤ B ∧ ‖∇ u₂ x‖ ≤ B)
    (heq : ∀ x,
      Δ u₁ x - ⟪∇ (smoothedPosteriorPotential lam δ ε A y) x, ∇ u₁ x⟫_ℝ =
      Δ u₂ x - ⟪∇ (smoothedPosteriorPotential lam δ ε A y) x, ∇ u₂ x⟫_ℝ) :
    ∀ x, u₁ x - u₂ x = u₁ 0 - u₂ 0 := by
  have hc : 0 < c := (isBlockDiagDominant_iff hm c (Aᵀ * A)).mp hC |>.1
  obtain ⟨L₂, L₃, L₄, hdom⟩ := hasUniformBlockHessianDominance_smoothedPosteriorPotential hm hm_pos
    hlam hδ.le hε hC (ratio_mul_le_of_div_le hδ hc hε hratio) y
  exact stein_poisson_unique_up_to_const_of_block_dominance hdom hu₁ hu₂ hu_grad heq

end SmoothedPosteriorStein

section BlockwiseApproximationError

/-- Blockwise `L¹(π)` smoothing drift discrepancy bound (`\label{eq:pf_ref2}`): for every block
`j`, the gradient discrepancy `‖imageBlock hm j (∇ V_ε x - (∇ l x + tvPriorAEGrad δ x))‖` is
`π`-integrable and bounded in `L¹(π)` by
`2 * δ * (m + 2)² * (1 / 2 + exp ((81 / 2) * lam * CA² + 12 * δ)) * √ε`. -/
theorem integral_norm_imageBlock_gradient_smoothedPosteriorPotential_sub_le {n m : ℕ} (hm : m ∣ n)
    {lam δ CA ε : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hCA : 0 ≤ CA) (hε : 0 < ε)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (y : GridSpace n) (j : Fin (n / m) × Fin (n / m)) :
    let g := fun x : GridSpace n ↦
      ‖imageBlock hm j
          (∇ (smoothedPosteriorPotential lam δ ε A y) x -
            (∇ (likelihoodPotential lam A y) x + tvPriorAEGrad δ x))‖
    Integrable g (posteriorMeasure lam δ A y) ∧
      ∫ x, g x ∂(posteriorMeasure lam δ A y) ≤
        2 * δ * (m + 2 : ℝ) ^ 2 *
          (1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ)) * Real.sqrt ε := by
  intro g
  let μ := posteriorMeasure lam δ A y
  have : IsProbabilityMeasure μ := isProbabilityMeasure_posteriorMeasure_of_pos_prior hlam hδ A y
  have hμ_ac : μ ≪ volume := by
    rw [show μ = normalizedDensityMeasure volume (posteriorDensity lam δ A y) from
      posteriorMeasure_def lam δ A y, normalizedDensityMeasure_def]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  have hae_ne : ∀ᵐ x ∂μ, ∀ α : Fin n × Fin n, pixelDiffVec α x ≠ 0 :=
    hμ_ac.ae_le (ae_forall_pixelDiffVec_ne_zero n)
  let hterm : (Fin n × Fin n) → GridSpace n → ℝ := fun α x ↦
    1 - ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε)
  have hterm_nn : ∀ α x, 0 ≤ hterm α x := fun α x ↦ by
    have hle : ‖pixelDiffVec α x‖ ≤ Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (by positivity)]; linarith)
    linarith [(div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hle]
  have hterm_le_one : ∀ α x, hterm α x ≤ 1 := fun α x ↦ by
    have hdiv : 0 ≤ ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) :=
      div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    dsimp only [hterm]; linarith
  have hterm_cont : ∀ α, Continuous (hterm α) := fun α ↦ by
    have heq : hterm α = fun x ↦ 1 - ‖pixelDiffCLM α x‖ / Real.sqrt (‖pixelDiffCLM α x‖ ^ 2 + ε) :=
      funext fun x ↦ by simp [hterm, pixelDiffVec_def]
    rw [heq]
    exact continuous_const.sub ((pixelDiffCLM α).continuous.norm.div
      (Real.continuous_sqrt.comp (((pixelDiffCLM α).continuous.norm.pow 2).add continuous_const))
      fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hterm_int : ∀ α, Integrable (hterm α) μ := fun α ↦
    (integrable_const (1 : ℝ)).mono' (hterm_cont α).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hterm_nn α x)]; exact hterm_le_one α x)
  have hmaj_int : Integrable (fun x ↦ 2 * δ * ∑ α ∈ blockActivePixels hm j, hterm α x) μ :=
    (integrable_finsetSum (blockActivePixels hm j) fun α _ ↦ hterm_int α).const_mul (2 * δ)
  have hg_meas : AEStronglyMeasurable g μ := by
    have h1 : Continuous (∇ (smoothedPosteriorPotential lam δ ε A y)) :=
      (contDiff_smoothedPosteriorPotential lam δ hε A y).continuous_gradient (by simp)
    have h2 : Continuous (∇ (likelihoodPotential lam A y)) :=
      (contDiff_likelihoodPotential lam A y).continuous_gradient (by simp)
    have h3 : Measurable (tvPriorAEGrad δ : GridSpace n → GridSpace n) := measurable_tvPriorAEGrad δ
    exact ((imageBlock hm j).continuous.measurable.comp
      (h1.measurable.sub (h2.measurable.add h3))).norm.aestronglyMeasurable
  have hg_ae : ∀ᵐ x ∂μ, g x ≤ 2 * δ * ∑ α ∈ blockActivePixels hm j, hterm α x := by
    filter_upwards [hae_ne] with x hx
    exact norm_imageBlock_gradient_smoothedPosteriorPotential_sub_le hm hδ.le hε A y j hx
  have hg_int : Integrable g μ := hmaj_int.mono' hg_meas (by
    filter_upwards [hg_ae] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hx)
  refine ⟨hg_int, ?_⟩
  let C_diff : ℝ := 1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ)
  have hC_diff_nn : 0 ≤ C_diff := by positivity
  have hcard : ((blockActivePixels hm j).card : ℝ) ≤ (m + 2 : ℝ) ^ 2 := by
    exact_mod_cast (card_blockActivePixels_le hm j).trans_eq (by ring)
  calc ∫ x, g x ∂μ
      ≤ ∫ x, (2 * δ * ∑ α ∈ blockActivePixels hm j, hterm α x) ∂μ :=
        integral_mono_ae hg_int hmaj_int hg_ae
    _ = 2 * δ * ∑ α ∈ blockActivePixels hm j, ∫ x, hterm α x ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun α _ ↦ hterm_int α]
    _ ≤ 2 * δ * ∑ _α ∈ blockActivePixels hm j, (C_diff * Real.sqrt ε) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_) (by positivity)
        exact integral_one_sub_norm_div_sqrt_le hm hlam hδ hCA hε hA hbound y α
    _ = 2 * δ * ((blockActivePixels hm j).card : ℝ) * (C_diff * Real.sqrt ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * δ * (m + 2 : ℝ) ^ 2 * (C_diff * Real.sqrt ε) := by gcongr
    _ = 2 * δ * (m + 2 : ℝ) ^ 2 * C_diff * Real.sqrt ε := by ring

/-- Explicit blockwise `1`-Wasserstein approximation bound for Theorem 3.1
(`\label{thm:TV_ApproxErr}`): for every block `i`,
`W₁(π_i, π_{ε,i}) ≤ ((1 / 2 + exp ((81 / 2) * lam * CA² + 12 * δ)) * (m + 2)² / (16 m)) * ε`. -/
theorem wasserstein_one_blockMarginal_le_explicit {n m : ℕ} (hm : m ∣ n) (hn : 0 < n)
    {lam δ c CA ε : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hCA : 0 ≤ CA) (hε : 0 < ε)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A))
    (hratio : 64 * (m : ℝ) / (c * Real.sqrt ε) ≤ lam / δ)
    (y : GridSpace n) (i : Fin (n / m) × Fin (n / m)) :
    let C_diff : ℝ := 1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ)
    TauCeti.wassersteinEDist 1
        (posteriorBlockMarginal hm lam δ A y i)
        (smoothedPosteriorBlockMarginal hm lam δ ε A y i) ≤
      ENNReal.ofReal ((C_diff * ((m + 2 : ℝ) ^ 2 / (16 * (m : ℝ)))) * ε) := by
  intro C_diff
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rcases zero_dvd_iff.mp hm with rfl; omega
    · exact hpos
  have hc : 0 < c := (isBlockDiagDominant_iff hm c (Aᵀ * A)).mp hC |>.1
  have hq_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hm) hm_pos
  have : Nonempty (Fin (n / m) × Fin (n / m)) := ⟨(⟨0, hq_pos⟩, ⟨0, hq_pos⟩)⟩
  have hprob_pi : IsProbabilityMeasure (posteriorBlockMarginal hm lam δ A y i) :=
    isProbabilityMeasure_posteriorBlockMarginal_of_isBlockDiagDominant hlam hC hδ.le y i
  have hprob_eps : IsProbabilityMeasure (smoothedPosteriorBlockMarginal hm lam δ ε A y i) :=
    isProbabilityMeasure_smoothedPosteriorBlockMarginal_of_isBlockDiagDominant hlam hC hδ.le ε y i
  have hmom_pi : HasFiniteMoment 1 (posteriorBlockMarginal hm lam δ A y i) :=
    hasFiniteMoment_one_posteriorBlockMarginal_of_isBlockDiagDominant hlam hC hδ.le y i
  have hmom_eps : HasFiniteMoment 1 (smoothedPosteriorBlockMarginal hm lam δ ε A y i) :=
    hasFiniteMoment_one_smoothedPosteriorBlockMarginal_of_isBlockDiagDominant hlam hC hδ.le ε y i
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_pi hmom_eps]
  have hrat_mul : 64 * (m : ℝ) * δ ≤ lam * c * Real.sqrt ε :=
    ratio_mul_le_of_div_le hδ hc hε hratio
  obtain ⟨L₂, L₃, L₄, hdom⟩ := hasUniformBlockHessianDominance_smoothedPosteriorPotential hm hm_pos
    hlam hδ.le hε hC hrat_mul y
  obtain ⟨L₀, hL₀_nn, hL₀⟩ :=
    exists_uniform_linear_growth_gradient_smoothedPosteriorPotential lam δ A y
  let ε_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_seq_pos : ∀ k : ℕ, 0 < ε_seq k := fun k ↦ by positivity
  have hε_seq_lim : Tendsto ε_seq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε_seq_within : Tendsto ε_seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_seq_lim
      (Eventually.of_forall hε_seq_pos)
  let V_seq : ℕ → GridSpace n → ℝ := fun k ↦ smoothedPosteriorPotential lam δ (ε_seq k) A y
  let V₀ : GridSpace n → ℝ := posteriorPotential lam δ A y
  let g₀ : GridSpace n → GridSpace n :=
    fun x ↦ ∇ (likelihoodPotential lam A y) x + tvPriorAEGrad δ x
  have hV_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ V_seq k x) atTop (𝓝 (V₀ x)) :=
    Eventually.of_forall fun x ↦
      (tendsto_smoothedPosteriorPotential_nhdsWithin_zero lam δ A y x).comp hε_seq_within
  have hg_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ ∇ (V_seq k) x) atTop (𝓝 (g₀ x)) :=
    ae_tendsto_gradient_smoothedPosteriorPotential lam δ A y hε_seq_pos hε_seq_lim
  have hdiff_all : ∀ j : Fin (n / m) × Fin (n / m),
      Integrable (fun x ↦ ‖imageBlock hm j
          (∇ (smoothedPosteriorPotential lam δ ε A y) x - g₀ x)‖)
          (posteriorMeasure lam δ A y) ∧
        ∫ x, ‖imageBlock hm j (∇ (smoothedPosteriorPotential lam δ ε A y) x - g₀ x)‖
            ∂(posteriorMeasure lam δ A y) ≤
          2 * δ * (m + 2 : ℝ) ^ 2 * C_diff * Real.sqrt ε :=
    fun j ↦ integral_norm_imageBlock_gradient_smoothedPosteriorPotential_sub_le hm hlam.le hδ hCA
      hε hA hbound y j
  refine iSup₂_le fun φ₀ hφ₀ ↦ ENNReal.ofReal_le_ofReal ?_
  have hmap_pi : ∫ w, φ₀ w ∂(posteriorBlockMarginal hm lam δ A y i) =
      ∫ x, φ₀ (imageBlock hm i x) ∂(posteriorMeasure lam δ A y) := by
    rw [posteriorBlockMarginal_def]
    exact integral_map (imageBlock hm i).continuous.measurable.aemeasurable
      hφ₀.continuous.aestronglyMeasurable
  have hmap_eps : ∫ w, φ₀ w ∂(smoothedPosteriorBlockMarginal hm lam δ ε A y i) =
      ∫ x, φ₀ (imageBlock hm i x) ∂(smoothedPosteriorMeasure lam δ ε A y) := by
    rw [smoothedPosteriorBlockMarginal_def]
    exact integral_map (imageBlock hm i).continuous.measurable.aemeasurable
      hφ₀.continuous.aestronglyMeasurable
  rw [hmap_pi, hmap_eps]
  have hstein := abs_integral_block_lipschitz_le_inv_mul_max_block_grad_diff hm hn hdom
    (V₀ := V₀) (g₀ := g₀) (V_seq := V_seq) (measurable_posteriorPotential lam δ A y)
    (fun k ↦ (contDiff_smoothedPosteriorPotential lam δ (hε_seq_pos k) A y).of_le
      (by exact_mod_cast le_top))
    (c₀ := lam * c / 4) (C₀ := (lam / 2) * ‖y‖ ^ 2) (by positivity) hL₀_nn
    (fun k x ↦ smoothedPosteriorPotential_ge_norm_sq hlam.le hδ.le hC (ε_seq k) y x)
    (fun x ↦ posteriorPotential_ge_norm_sq hlam.le hδ.le hC y x)
    (fun k x ↦ hL₀ (hε_seq_pos k) x) hV_lim hg_lim
    (fun j ↦ by
      simpa only [V₀, ← posteriorMeasure_eq_normalizedDensityMeasure] using (hdiff_all j).1) i hφ₀
  simp only [V₀, ← posteriorMeasure_eq_normalizedDensityMeasure,
    ← smoothedPosteriorMeasure_eq_normalizedDensityMeasure] at hstein
  have hsup_le :
      (⨆ j : Fin (n / m) × Fin (n / m),
        ∫ x, ‖imageBlock hm j (∇ (smoothedPosteriorPotential lam δ ε A y) x - g₀ x)‖
          ∂(posteriorMeasure lam δ A y)) ≤
      2 * δ * (m + 2 : ℝ) ^ 2 * C_diff * Real.sqrt ε :=
    ciSup_le fun j ↦ (hdiff_all j).2
  have hinv_le : (lam * c / 2)⁻¹ * (2 * δ * (m + 2 : ℝ) ^ 2 * C_diff * Real.sqrt ε) ≤
      (C_diff * ((m + 2 : ℝ) ^ 2 / (16 * (m : ℝ)))) * ε := by
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hC_diff_nn : 0 ≤ C_diff := by positivity
    have hsqrt_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hδ_le : δ / (lam * c) ≤ Real.sqrt ε / (64 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hlam hc) (by positivity)]
      linarith
    calc (lam * c / 2)⁻¹ * (2 * δ * (m + 2 : ℝ) ^ 2 * C_diff * Real.sqrt ε)
        = (δ / (lam * c)) * (4 * (m + 2 : ℝ) ^ 2 * C_diff * Real.sqrt ε) := by
            field_simp [hlam.ne', hc.ne']; ring
      _ ≤ (Real.sqrt ε / (64 * (m : ℝ))) * (4 * (m + 2 : ℝ) ^ 2 * C_diff * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_right hδ_le (by positivity)
      _ = C_diff * ((m + 2 : ℝ) ^ 2 / (16 * (m : ℝ))) * (Real.sqrt ε * Real.sqrt ε) := by
            field_simp [hm_r.ne']; ring
      _ = (C_diff * ((m + 2 : ℝ) ^ 2 / (16 * (m : ℝ)))) * ε := by rw [hsqrt_sq]
  exact (le_abs_self _).trans (hstein.trans
    ((mul_le_mul_of_nonneg_left hsup_le (by positivity)).trans hinv_le))

/-- Theorem 3.1 (`\label{thm:TV_ApproxErr}`): dimension-independent blockwise `1`-Wasserstein
smoothing approximation error. Given block side `m > 0`, `λ > 0`, `δ > 0`, and uniform block norm
bound `CA ≥ 0`, there exists a dimension-independent constant `C ≥ 0` (independent of `n`,
`b = (n / m)²`, `A`, `y`, `c`, and `ε`) such that whenever `A` has Moore block sparsity with block
norms `≤ CA`, `Aᵀ * A` is `c`-diagonally block dominant, and `λ / δ ≥ 64 m / (c √ε)`,
`max_i W₁(π_i, π_{ε,i}) ≤ C * ε`. -/
theorem wasserstein_one_blockMarginal_le_mul_eps {m : ℕ} (hm_pos : 0 < m)
    {lam δ CA : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hCA : 0 ≤ CA) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : ℕ} (hm : m ∣ n), 0 < n → ∀ {c ε : ℝ}, 0 < ε →
        ∀ {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ},
          HasMooreBlockSparsity hm A →
          (∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA) →
          IsBlockDiagDominant hm c (Aᵀ * A) →
          64 * (m : ℝ) / (c * Real.sqrt ε) ≤ lam / δ →
          ∀ (y : GridSpace n),
            (∀ i : Fin (n / m) × Fin (n / m),
              TauCeti.wassersteinEDist 1
                  (posteriorBlockMarginal hm lam δ A y i)
                  (smoothedPosteriorBlockMarginal hm lam δ ε A y i) ≤
                ENNReal.ofReal (C * ε)) ∧
            (⨆ i : Fin (n / m) × Fin (n / m),
              (TauCeti.wassersteinEDist 1
                (posteriorBlockMarginal hm lam δ A y i)
                (smoothedPosteriorBlockMarginal hm lam δ ε A y i)).toReal) ≤ C * ε := by
  let C_diff : ℝ := 1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ)
  let C : ℝ := C_diff * ((m + 2 : ℝ) ^ 2 / (16 * (m : ℝ)))
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun {n} hm hn {c ε} hε {A} hA hbound hC hratio y ↦ ?_⟩
  have hblock : ∀ i : Fin (n / m) × Fin (n / m),
      TauCeti.wassersteinEDist 1
          (posteriorBlockMarginal hm lam δ A y i)
          (smoothedPosteriorBlockMarginal hm lam δ ε A y i) ≤
        ENNReal.ofReal (C * ε) :=
    fun i ↦ wasserstein_one_blockMarginal_le_explicit hm hn hlam hδ hCA hε hA hbound hC hratio y i
  have hq_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hm) hm_pos
  have : Nonempty (Fin (n / m) × Fin (n / m)) := ⟨(⟨0, hq_pos⟩, ⟨0, hq_pos⟩)⟩
  refine ⟨hblock, ciSup_le fun i ↦ ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hblock i)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC_nn hε.le))

end BlockwiseApproximationError

end Papers.arxiv_2409_09810
