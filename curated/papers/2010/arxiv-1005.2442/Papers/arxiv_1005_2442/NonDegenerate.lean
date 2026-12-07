module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1005_2442.BernoulliStopping
public import Papers.arxiv_1005_2442.InfiniteGramian
public import Papers.arxiv_1005_2442.SinopoliThreshold

/-!
# Critical Arrival Probability and Higher Moments for Non-Degenerate Systems

This module formalizes the main theorems on non-degenerate intermittent Kalman filtering systems
from Sections III and V of Yilin Mo and Bruno Sinopoli, *Towards Finding the Critical Value for
Kalman Filtering with Intermittent Observations* (`arXiv:1005.2442v1`):

## Main declarations (`namespace Papers.arxiv_1005_2442`)

- **Unstable non-degenerate threshold**: `theorem_bound`,
  `theorem_bound_critical_unbounded_counterexample`,
  `finitesummation_reversed_inequality_counterexample`, `probability_wrong_exponent_counterexample`.
- **Higher moments & general non-degenerate critical value**: `corollary_generalineq`,
  `corollary_highmoments`, `highmoments_zero_counterexample`, `highmoments_pc_vs_p_counterexample`,
  `theorem_critnondeg_diagonal`, `theorem_critnondeg`.

## Source correspondence (`journal2009kalman.tex`)

- `\label{theorem:bound}`, `\eqref{eq:finitesummation}`, `\eqref{eq:probability}` (318–325,
  737–761): `theorem_bound`, `theorem_bound_critical_unbounded_counterexample`,
  `finitesummation_reversed_inequality_counterexample`, `probability_wrong_exponent_counterexample`.
- `\label{corollary:generalineq}` (764–771): `corollary_generalineq`.
- `\label{corollary:highmoments}` (773–780): `corollary_highmoments`,
  `highmoments_zero_counterexample`, `highmoments_pc_vs_p_counterexample`.
- `\label{theorem:critnondeg}` (167–174, 906–916): `theorem_critnondeg_diagonal`,
  `theorem_critnondeg`.

## Formalization Notes

- At line 324 of `journal2009kalman.tex` (`arXiv:1005.2442v1`), the
  statement writes that $\mathbb{E}[P_k]$ is bounded for $p \ge p_c$; at the boundary $p = p_c$
  the expected error covariance diverges (`theorem_bound_critical_unbounded_counterexample`).
- At line 740 (`\eqref{eq:finitesummation}`), the inequality signs are reversed (`\geq` instead of
  `\leq`, `finitesummation_reversed_inequality_counterexample`).
- At lines 746 and 753 (`\eqref{eq:probability}`), the exponent of $(1 - p)$ is written as
  $k - \xi_j - 1$ instead of $k - \xi_j$ (`probability_wrong_exponent_counterexample`).
- At line 777 of `journal2009kalman.tex` (`arXiv:1005.2442v1`),
  the equivalence writes $p_c > 1 - |\lambda_1|^{-2q}$ rather than the arrival probability
  condition $p > 1 - |\lambda_1|^{-2q}$ (`highmoments_pc_vs_p_counterexample`) and omits the
  hypothesis $q \ge 1$ (at $q = 0$, $P_k^0 = I_n$ is uniformly bounded even at $p = 0$,
  `highmoments_zero_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder ENNReal NNReal Topology

/-! ### 1. Matrix Norm, Spectral Power, and Gramian Helpers -/

section Helpers

private lemma ofReal_nonneg_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 ≤ r) :
    (0 : 𝕜) ≤ (r : 𝕜) := by
  rw [RCLike.nonneg_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma ofReal_pos_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) :
    (0 : 𝕜) < (r : 𝕜) := by
  rw [RCLike.pos_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma dotProduct_star_self_eq_sum_norm_sq {n : Type*} [Fintype n] (v : n → ℂ) :
    Complex.re (star v ⬝ᵥ v) = ∑ i : n, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.star_apply, RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma isNonDegenerateSystem_fin1_one (lam : Fin 1 → ℂ) :
    IsNonDegenerateSystem lam (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [isNonDegenerateSystem_iff]; intro ℐ _; rw [isOneStepObservable_iff]; intro x y hxy
  ext i; have h := congrFun hxy i.1
  have hsub : ∀ b : ↥ℐ, b = i := fun b ↦ Subtype.ext (Subsingleton.elim b.1 i.1)
  simp only [Matrix.mulVec, dotProduct, blockObs_apply, Matrix.one_apply] at h
  rw [Finset.sum_eq_single i (fun b _ hb ↦ absurd (hsub b) hb) (by simp),
    Finset.sum_eq_single i (fun b _ hb ↦ absurd (hsub b) hb) (by simp)] at h
  simpa using h

private lemma posSemidef_le_smul_one_norm_le {n : Type*} [Finite n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hle : M ≤ (c : ℂ) • (1 : Matrix n n ℂ)) (i j : n) : ‖M i j‖ ≤ c := by
  have := Fintype.ofFinite n
  have hdiag : ∀ k : n, Complex.re (M k k) ≤ c := fun k ↦ by
    have hnn := (le_iff.mp hle).re_dotProduct_nonneg (Pi.single k 1)
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      map_sub, RCLike.re_to_complex, Complex.re_ofReal_mul] at hnn
    have h1 : star (Pi.single k (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single k 1) = M k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have h2 : star (Pi.single k (1 : ℂ)) ⬝ᵥ Pi.single k (1 : ℂ) = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [h1, h2] at hnn; simp only [Complex.one_re, mul_one, sub_nonneg] at hnn; exact hnn
  by_cases hij : i = j
  · subst hij
    have hda := hM.diag_nonneg (i := i); rw [Complex.nonneg_iff] at hda
    have him : M i i = (Complex.re (M i i) : ℂ) := Complex.ext rfl hda.2.symm
    rw [him, Complex.norm_real, Real.norm_of_nonneg hda.1]; exact hdiag i
  · by_cases hz : M i j = 0
    · simp [hz, hc]
    · let u : ℂ := star (M i j) / (‖M i j‖ : ℂ)
      have hn : (‖M i j‖ : ℂ) ≠ 0 := by simpa [norm_ne_zero_iff] using hz
      have hmul_c : M i j * starRingEnd ℂ (M i j) = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hu_mul : u * M i j = (‖M i j‖ : ℂ) := by
        dsimp only [u]; rw [div_mul_eq_mul_div, mul_comm (star (M i j)), RCLike.star_def, hmul_c,
          Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hn]
      have hu_star : star u * M j i = (‖M i j‖ : ℂ) := by
        have hba : M j i = star (M i j) := by
          simpa [conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq j) i).symm
        dsimp only [u]; rw [hba, star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal,
          div_mul_eq_mul_div, hmul_c, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hn]
      have hu_norm : star u * u = 1 := by
        dsimp only [u]; rw [star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal,
          div_mul_div_comm, hmul_c, Complex.ofReal_pow, ← sq, div_self (pow_ne_zero 2 hn)]
      let v : n → ℂ := Pi.single i 1 - u • Pi.single j 1
      have hv_star : star v =
          star (Pi.single i (1 : ℂ)) - star u • star (Pi.single j (1 : ℂ)) := by
        ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [v, hki, hkj, hij]
      have hsd : ∀ a b : n, star (Pi.single a (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b :=
        fun a b ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hv_eq : star v ⬝ᵥ (M *ᵥ v) =
          M i i - u * M i j - star u * M j i + (star u * u) * M j j := by
        rw [hv_star]; dsimp only [v]
        simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, hsd, smul_eq_mul]; ring
      rw [hu_mul, hu_star, hu_norm, one_mul] at hv_eq
      have hnn := hM.re_dotProduct_nonneg v
      rw [hv_eq, RCLike.re_to_complex, Complex.add_re, Complex.sub_re, Complex.sub_re,
        Complex.ofReal_re] at hnn
      linarith [hdiag i, hdiag j]

open scoped Matrix.Norms.Elementwise in
private lemma matrix_aestronglyMeasurable {Ω n m : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Matrix n m ℂ} (hf : Measurable f)
    [Finite n] [Finite m] : AEStronglyMeasurable f μ := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  have : SecondCountableTopology (Matrix n m ℂ) :=
    inferInstanceAs (SecondCountableTopology (n → m → ℂ))
  have : BorelSpace (Matrix n m ℂ) := inferInstanceAs (BorelSpace (n → m → ℂ))
  exact hf.aestronglyMeasurable

private lemma matrix_inv_measurable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {f : Ω → Matrix n n ℂ} (hf : Measurable f) :
    Measurable (fun ω ↦ (f ω)⁻¹) := by
  rw [Matrix.measurable_iff]; intro a b
  have hdet : Measurable (fun ω ↦ (f ω).det) := by
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    have hm := Finset.measurable_prod Finset.univ fun i _ ↦ Matrix.measurable_iff.mp hf (σ i) i
    simpa [Units.smul_def, smul_eq_mul] using hm.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hadj : Measurable (fun ω ↦ (f ω).adjugate a b) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    have hm : Measurable (fun ω ↦ ∏ i : n, (f ω).updateRow b (Pi.single a 1) (σ i) i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ by
        by_cases hi : σ i = b
        · subst hi; simp only [Matrix.updateRow_self]; exact measurable_const
        · simp only [Matrix.updateRow_ne hi]; exact Matrix.measurable_iff.mp hf (σ i) i
    simpa [Units.smul_def, smul_eq_mul] using hm.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hinv_eq : (fun ω ↦ (f ω)⁻¹ a b) = fun ω ↦ ((f ω).det)⁻¹ * (f ω).adjugate a b := by
    ext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hinv_eq]; exact hdet.inv.mul hadj

private lemma spectral_pow_eq {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) (k : ℕ) :
    let U : Matrix n n ℂ := (hP.1.eigenvectorUnitary : Matrix n n ℂ)
    P ^ k = U * diagonal (fun i ↦ ((hP.1.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ := by
  let U : Matrix n n ℂ := (hP.1.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have hspec : P = U * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hP.1.spectral_theorem
  induction k with
  | zero => simp only [pow_zero, Complex.ofReal_one, diagonal_one, Matrix.mul_one]; exact hUU.symm
  | succ k ih =>
    rw [pow_succ, ih]
    calc (U * diagonal (fun i ↦ ((hP.1.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ) * P
        = (U * diagonal (fun i ↦ ((hP.1.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ) *
            (U * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * Uᴴ) := congrArg _ hspec
      _ = U * (diagonal (fun i ↦ ((hP.1.eigenvalues i ^ k : ℝ) : ℂ)) * (Uᴴ * U) *
            diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ ((hP.1.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
          rw [hU'U, Matrix.mul_one]; congr 2; ext i j
          by_cases hij : i = j <;> simp [hij, pow_succ, Complex.ofReal_mul]

private lemma posSemidef_pow {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) (q : ℕ) : (P ^ q).PosSemidef := by
  rw [spectral_pow_eq hP q]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ (hP.1.eigenvectorUnitary : Matrix n n ℂ)
  rw [posSemidef_diagonal_iff]
  exact fun i ↦ ofReal_nonneg_rclike (pow_nonneg (hP.eigenvalues_nonneg i) q)

private lemma posSemidef_pow_re_quad_ge {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) {v : n → ℂ} (hv : ∑ i : n, ‖v i‖ ^ 2 = 1) (q : ℕ) :
    (Complex.re (star v ⬝ᵥ (P *ᵥ v))) ^ q ≤ Complex.re (star v ⬝ᵥ (P ^ q *ᵥ v)) := by
  let U : Matrix n n ℂ := (hP.1.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
  let w : n → ℂ := Uᴴ *ᵥ v
  have hsw : star v ᵥ* U = star w := by
    dsimp only [w]; rw [star_mulVec, conjTranspose_conjTranspose]
  have hw_norm : ∑ i : n, ‖w i‖ ^ 2 = 1 := by
    rw [← dotProduct_star_self_eq_sum_norm_sq w, show star w ⬝ᵥ w = star v ⬝ᵥ v from by
      rw [← hsw, ← dotProduct_mulVec, mulVec_mulVec, hUU, one_mulVec],
      dotProduct_star_self_eq_sum_norm_sq v, hv]
  have hdiag_quad : ∀ d : n → ℝ,
      Complex.re (star w ⬝ᵥ (diagonal (fun i ↦ (d i : ℂ)) *ᵥ w)) = ∑ i : n, ‖w i‖ ^ 2 * d i :=
    fun d ↦ by
      rw [dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVec_diagonal, Pi.star_apply,
        show star (w i) * ((d i : ℂ) * w i) = (d i : ℂ) * (w i * starRingEnd ℂ (w i)) by
          rw [RCLike.star_def]; ring,
        Complex.re_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        mul_comm]
  have hquad1 : Complex.re (star v ⬝ᵥ (P *ᵥ v)) = ∑ i : n, ‖w i‖ ^ 2 * hP.1.eigenvalues i := by
    have h1 : P = U * diagonal (fun i ↦ (hP.1.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [pow_one] using spectral_pow_eq hP 1
    rw [show star v ⬝ᵥ (P *ᵥ v) = star w ⬝ᵥ (diagonal (fun i ↦ (hP.1.eigenvalues i : ℂ)) *ᵥ w)
      from by conv_lhs => rw [h1]; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec, hsw], hdiag_quad]
  have hquadq : Complex.re (star v ⬝ᵥ (P ^ q *ᵥ v)) =
      ∑ i : n, ‖w i‖ ^ 2 * hP.1.eigenvalues i ^ q := by
    rw [show star v ⬝ᵥ (P ^ q *ᵥ v) =
        star w ⬝ᵥ (diagonal (fun i ↦ ((hP.1.eigenvalues i ^ q : ℝ) : ℂ)) *ᵥ w) from by
      conv_lhs => rw [spectral_pow_eq hP q]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hsw], hdiag_quad]
  rw [hquad1, hquadq]
  simpa only [smul_eq_mul] using (convexOn_pow q).map_sum_le
    (fun i _ ↦ sq_nonneg ‖w i‖) hw_norm (fun i _ ↦ hP.eigenvalues_nonneg i)

open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
private lemma posSemidef_integral {n : Type*} [Fintype n] {μ : Measure (ℕ → Bool)}
    {g : (ℕ → Bool) → Matrix n n ℂ} (hg : Integrable g μ)
    (hgpsd : ∀ᵐ γ ∂μ, (g γ).PosSemidef) : (∫ γ, g γ ∂μ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · let H_map : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      { toFun := conjTranspose, map_add' := conjTranspose_add
        map_smul' := fun _ _ ↦ by simp, cont := continuous_id.matrix_conjTranspose }
    rw [Matrix.IsHermitian]
    exact (H_map.integral_comp_comm hg).symm.trans
      (integral_congr_ae (hgpsd.mono fun _ hγ ↦ hγ.isHermitian.eq))
  · let φ : Matrix n n ℂ →L[ℝ] ℂ :=
      { toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ v)
        map_add' := fun _ _ ↦ by simp [add_mulVec, dotProduct_add]
        map_smul' := fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul]
        cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
    change 0 ≤ φ (∫ γ, g γ ∂μ)
    rw [show φ (∫ γ, g γ ∂μ) = ∫ γ, φ (g γ) ∂μ from (φ.integral_comp_comm hg).symm]
    have h_im : ∫ γ, Complex.im (φ (g γ)) ∂μ = 0 :=
      integral_eq_zero_of_ae (hgpsd.mono fun _ hγ ↦ by
        have hnn := hγ.dotProduct_mulVec_nonneg v; rw [Complex.nonneg_iff] at hnn; exact hnn.2.symm)
    have h_re : 0 ≤ ∫ γ, Complex.re (φ (g γ)) ∂μ :=
      integral_nonneg_of_ae (hgpsd.mono fun _ hγ ↦ hγ.re_dotProduct_nonneg v)
    have hre_eq : Complex.re (∫ γ, φ (g γ) ∂μ) = ∫ γ, Complex.re (φ (g γ)) ∂μ :=
      (Complex.reCLM.integral_comp_comm (φ.integrable_comp hg)).symm
    have him_eq : Complex.im (∫ γ, φ (g γ) ∂μ) = ∫ γ, Complex.im (φ (g γ)) ∂μ :=
      (Complex.imCLM.integral_comp_comm (φ.integrable_comp hg)).symm
    rw [Complex.nonneg_iff, hre_eq, him_eq]; exact ⟨h_re, h_im.symm⟩

open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
private lemma integral_le_of_ae_le {n : Type*} [Fintype n] {μ : Measure (ℕ → Bool)}
    {f g : (ℕ → Bool) → Matrix n n ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ᵐ γ ∂μ, f γ ≤ g γ) : ∫ γ, f γ ∂μ ≤ ∫ γ, g γ ∂μ := by
  rw [le_iff, ← integral_sub hg hf]
  exact posSemidef_integral (hg.sub hf) (hle.mono fun _ hγ ↦ le_iff.mp hγ)

private lemma posSemidef_infiniteGramianTerm {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℂ) (C : Matrix m n ℂ) (i : ℕ) :
    (infiniteGramianTerm A C i).PosSemidef := by
  rw [infiniteGramianTerm_def, show (A⁻¹ ^ (i + 1))ᴴ * Cᴴ * C * A⁻¹ ^ (i + 1) =
      (C * A⁻¹ ^ (i + 1))ᴴ * (C * A⁻¹ ^ (i + 1)) by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]]
  exact posSemidef_conjTranspose_mul_self _

private lemma infoSum_le_infiniteIntermittentGramian {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {lam : n → ℂ} (hunst : ∀ i, 1 < ‖lam i‖) (C : Matrix m n ℂ)
    {d : ℕ} {idx : Fin d → ℕ} (hidx_pos : ∀ j, 1 ≤ idx j) (hidx_inj : Function.Injective idx)
    {γ : ℕ → Bool} (hγ : ∀ j, γ (idx j) = true) :
    (∑ j : Fin d, (((diagonal lam)⁻¹ ^ idx j)ᴴ * Cᴴ * C * ((diagonal lam)⁻¹ ^ idx j))) ≤
      infiniteIntermittentGramian (diagonal lam) C γ := by
  let A := diagonal lam
  let f : ℕ → Matrix n n ℂ := fun t ↦ if γ (t + 1) then infiniteGramianTerm A C t else 0
  let g : Fin d → ℕ := fun j ↦ idx j - 1
  have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦ by
    apply hidx_inj; have h1 := hidx_pos j₁; have h2 := hidx_pos j₂; dsimp only [g] at heq; omega
  let N : ℕ := (Finset.univ.image g).sup id + 1
  have hsub : Finset.univ.image g ⊆ Finset.range N := fun t ht ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
  have hf_psd : ∀ t : ℕ, (f t).PosSemidef := fun t ↦ by
    dsimp only [f]; cases γ (t + 1)
    · simpa using PosSemidef.zero
    · simpa using posSemidef_infiniteGramianTerm A C t
  have hS_le_range : ∀ M : ℕ, N ≤ M →
      (∑ j : Fin d, (((A⁻¹ ^ idx j)ᴴ * Cᴴ * C * (A⁻¹ ^ idx j)))) ≤ ∑ t ∈ Finset.range M, f t :=
    fun M hNM ↦ by
      have h1 : (∑ j : Fin d, (((A⁻¹ ^ idx j)ᴴ * Cᴴ * C * (A⁻¹ ^ idx j)))) =
          ∑ t ∈ Finset.univ.image g, f t := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : g j + 1 = idx j := Nat.sub_add_cancel (hidx_pos j)
        have htrue : γ (g j + 1) = true := hj ▸ hγ j
        dsimp only [f]; rw [show (if γ (g j + 1) = true then infiniteGramianTerm A C (g j) else 0) =
          infiniteGramianTerm A C (g j) by rw [htrue]; rfl, infiniteGramianTerm_def, hj]
      rw [h1, le_iff, ← Finset.sum_sdiff (hsub.trans (Finset.range_mono hNM)), add_sub_cancel_right]
      exact posSemidef_sum _ fun t _ ↦ hf_psd t
  rw [infiniteIntermittentGramian_def, le_iff]
  have hs := (summable_infiniteIntermittentGramian_of_diagonal hunst C γ).hasSum.tendsto_sum_nat
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto (hs.sub tendsto_const_nhds)
    ((eventually_ge_atTop N).mono fun M hNM ↦ le_iff.mp (hS_le_range M hNM))

private lemma batchTildeTGram_revShiftPerm_ge_infiniteGramian {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {lam : n → ℂ} (hunst : ∀ i, 1 < ‖lam i‖)
    (C : Matrix m n ℂ) :
    ∃ c > (0 : ℝ), ∀ (k : ℕ) (γ : ℕ → Bool),
      (c : ℂ) • infiniteIntermittentGramian (diagonal lam) C γ ≤
        batchTildeTGram (diagonal lam) C (fun t ↦ γ (revShiftPerm k t)) k := by
  let A := diagonal lam
  let M_sum : Matrix n n ℂ := ∑' i : ℕ, infiniteGramianTerm A C i
  have hsum_A : Summable (fun i : ℕ ↦ infiniteGramianTerm A C i) :=
    summable_infiniteGramianTerm_of_diagonal hunst C
  have hM_sum_psd : M_sum.PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hsum_A.hasSum
      (Eventually.of_forall fun s ↦ posSemidef_sum s fun i _ ↦ posSemidef_infiniteGramianTerm A C i)
  let β : ℝ := max 1 (Complex.re M_sum.trace + 1)
  have hβ_pos : 0 < β := by positivity
  have hM_sum_le : M_sum ≤ (β : ℂ) • (1 : Matrix n n ℂ) := by
    have hdiff : (β : ℂ) • (1 : Matrix n n ℂ) - (Complex.re M_sum.trace : ℂ) • 1 =
        ((β - Complex.re M_sum.trace : ℝ) : ℂ) • 1 := by rw [Complex.ofReal_sub, sub_smul]
    refine (posSemidef_le_re_trace_smul_one hM_sum_psd).trans (le_iff.mpr ?_)
    change ((β : ℂ) • (1 : Matrix n n ℂ) - (Complex.re M_sum.trace : ℂ) • 1).PosSemidef
    rw [hdiff]
    exact PosSemidef.one.smul (ofReal_nonneg_rclike (sub_nonneg.mpr
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))))
  refine ⟨min 1 β⁻¹, lt_min zero_lt_one (inv_pos.mpr hβ_pos), fun k γ ↦ ?_⟩
  let γ' : ℕ → Bool := fun t ↦ γ (revShiftPerm k t)
  have hgram_eq : batchTildeTGram A C γ' k =
      (∑ i ∈ Finset.range (k + 1), if γ (i + 1) then infiniteGramianTerm A C i else 0) +
        (A⁻¹ ^ (k + 1))ᴴ * A⁻¹ ^ (k + 1) := by
    rw [batchTildeTGram_eq_sum]; congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if γ (i + 1) then infiniteGramianTerm A C i else 0)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show γ' (k - i.1) = γ (i.1 + 1) from revShiftPerm_sub k (Nat.le_of_lt_succ i.2) ▸ rfl,
        infiniteGramianTerm_def]
  let Φ_k : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    { toFun := fun X ↦ (A⁻¹ ^ (k + 1))ᴴ * X * A⁻¹ ^ (k + 1)
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  have htail_eq : (∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1))) = Φ_k M_sum := by
    change (∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1))) =
      Φ_k (∑' i : ℕ, infiniteGramianTerm A C i)
    rw [Φ_k.map_tsum hsum_A]; refine tsum_congr fun i ↦ ?_
    change infiniteGramianTerm A C (i + (k + 1)) =
      (A⁻¹ ^ (k + 1))ᴴ * infiniteGramianTerm A C i * A⁻¹ ^ (k + 1)
    rw [infiniteGramianTerm_def, infiniteGramianTerm_def,
      show i + (k + 1) + 1 = (i + 1) + (k + 1) by omega, pow_add, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hs_gam := (summable_nat_add_iff (k + 1)).mpr
    (summable_infiniteIntermittentGramian_of_diagonal hunst C γ)
  have hG_split : infiniteIntermittentGramian A C γ =
      (∑ i ∈ Finset.range (k + 1), if γ (i + 1) then infiniteGramianTerm A C i else 0) +
      ∑' i : ℕ, if γ (i + (k + 1) + 1) then infiniteGramianTerm A C (i + (k + 1)) else 0 :=
    (infiniteIntermittentGramian_def A C γ).trans
      ((summable_infiniteIntermittentGramian_of_diagonal hunst C γ).sum_add_tsum_nat_add
        (k + 1)).symm
  let c : ℝ := min 1 β⁻¹
  have h1 : (c : ℂ) • (∑ i ∈ Finset.range (k + 1),
        if γ (i + 1) then infiniteGramianTerm A C i else 0) ≤
      ∑ i ∈ Finset.range (k + 1), if γ (i + 1) then infiniteGramianTerm A C i else 0 := by
    have hpsd : (∑ i ∈ Finset.range (k + 1),
        if γ (i + 1) then infiniteGramianTerm A C i else 0).PosSemidef :=
      posSemidef_sum _ fun i _ ↦ by
        cases γ (i + 1)
        · exact PosSemidef.zero
        · exact posSemidef_infiniteGramianTerm A C i
    rw [le_iff, show (∑ i ∈ Finset.range (k + 1),
          if γ (i + 1) then infiniteGramianTerm A C i else 0) -
        (c : ℂ) • (∑ i ∈ Finset.range (k + 1),
          if γ (i + 1) then infiniteGramianTerm A C i else 0) =
        ((1 - c : ℝ) : ℂ) • (∑ i ∈ Finset.range (k + 1),
          if γ (i + 1) then infiniteGramianTerm A C i else 0) by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]]
    exact hpsd.smul (ofReal_nonneg_rclike (sub_nonneg.mpr (min_le_left _ _)))
  have h2 : (c : ℂ) • (∑' i : ℕ, if γ (i + (k + 1) + 1) then
      infiniteGramianTerm A C (i + (k + 1)) else 0) ≤ (A⁻¹ ^ (k + 1))ᴴ * A⁻¹ ^ (k + 1) := by
    have htail_psd : (∑' i : ℕ, if γ (i + (k + 1) + 1) then
        infiniteGramianTerm A C (i + (k + 1)) else 0).PosSemidef :=
      isClosed_setOfPred_posSemidef.mem_of_tendsto hs_gam.hasSum
        (Eventually.of_forall fun s ↦ posSemidef_sum s fun i _ ↦ by
          cases γ (i + (k + 1) + 1)
          · exact PosSemidef.zero
          · exact posSemidef_infiniteGramianTerm A C (i + (k + 1)))
    have hs2 : Summable (fun i : ℕ ↦ infiniteGramianTerm (diagonal lam) C (i + (k + 1))) :=
      (summable_nat_add_iff (k + 1)).mpr hsum_A
    have htail_ge : (∑' i : ℕ, if γ (i + (k + 1) + 1) then
          infiniteGramianTerm A C (i + (k + 1)) else 0) ≤
        ∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1)) := by
      rw [le_iff, ← hs2.tsum_sub hs_gam]
      exact isClosed_setOfPred_posSemidef.mem_of_tendsto (hs2.sub hs_gam).hasSum
        (Eventually.of_forall fun s ↦ posSemidef_sum s fun i _ ↦ by
          cases γ (i + (k + 1) + 1)
          · simpa using posSemidef_infiniteGramianTerm (diagonal lam) C (i + (k + 1))
          · simpa using PosSemidef.zero)
    have hc_le : (c : ℂ) • (∑' i : ℕ, if γ (i + (k + 1) + 1) then
          infiniteGramianTerm A C (i + (k + 1)) else 0) ≤
        ((β⁻¹ : ℝ) : ℂ) • (∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1))) := by
      have ha : (c : ℂ) • (∑' i : ℕ, if γ (i + (k + 1) + 1) then
            infiniteGramianTerm A C (i + (k + 1)) else 0) ≤
          ((β⁻¹ : ℝ) : ℂ) • (∑' i : ℕ, if γ (i + (k + 1) + 1) then
            infiniteGramianTerm A C (i + (k + 1)) else 0) := by
        rw [le_iff, ← sub_smul, ← Complex.ofReal_sub]
        exact htail_psd.smul (ofReal_nonneg_rclike (sub_nonneg.mpr (min_le_right _ _)))
      exact ha.trans (le_iff.mpr <| by
        rw [← smul_sub]
        exact (le_iff.mp htail_ge).smul (ofReal_nonneg_rclike (inv_nonneg.mpr hβ_pos.le)))
    have hΔ_ge : ((β⁻¹ : ℝ) : ℂ) • (∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1))) ≤
        (A⁻¹ ^ (k + 1))ᴴ * A⁻¹ ^ (k + 1) := by
      rw [htail_eq]
      have hsub : ((β⁻¹ : ℝ) : ℂ) • Φ_k M_sum ≤ ((β⁻¹ : ℝ) : ℂ) • Φ_k ((β : ℂ) • 1) := by
        rw [le_iff, ← smul_sub, ← Φ_k.map_sub]
        exact (((le_iff.mp hM_sum_le).conjTranspose_mul_mul_same _).smul
          (ofReal_nonneg_rclike (inv_nonneg.mpr hβ_pos.le)))
      refine hsub.trans_eq ?_
      change ((β⁻¹ : ℝ) : ℂ) • ((A⁻¹ ^ (k + 1))ᴴ * ((β : ℂ) • 1) * A⁻¹ ^ (k + 1)) = _
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hβ_pos.ne', Complex.ofReal_one, one_smul]
    exact hc_le.trans hΔ_ge
  rw [hgram_eq, hG_split, smul_add]; exact add_le_add h1 h2

private lemma infiniteIntermittentGramian_ae_asymptotics {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {lam : n → ℂ} (hunst : ∀ i, 1 < ‖lam i‖) (C : Matrix m n ℂ)
    (hnd : IsNonDegenerateSystem lam C) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (e : Fin (Fintype.card n) ≃ n) (β : ℝ) (ξ : Fin (Fintype.card n) → ℕ),
      0 < β ∧ (∀ j, 1 ≤ ξ j) ∧
      (∀ a b : Fin (Fintype.card n), a ≤ b → ‖lam (e b)‖ ≤ ‖lam (e a)‖) ∧
      ∀ᵐ γ ∂(bernoulliSeqMeasure p),
        (infiniteIntermittentGramian (diagonal lam) C γ).PosDef ∧
        (infiniteIntermittentGramian (diagonal lam) C γ)⁻¹ ≤
          ((β * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * shiftedGap ξ γ j) : ℝ) : ℂ) •
            (1 : Matrix n n ℂ) := by
  obtain ⟨e, he⟩ := exists_sorted_eigen_equiv lam
  obtain ⟨β, hβ, ξ, hξ1, hbound⟩ := lemma_asymptotics_threshold lam C hnd hunst e he
  refine ⟨e, β, ξ, hβ, hξ1, he, ?_⟩
  rw [bernoulliSeqMeasure_def p]
  filter_upwards [ae_frequently_true_bernoulliBoolMeasure hp] with γ hinf
  let Δ := shiftedGap ξ γ
  have hΔ : ∀ j, ξ j ≤ Δ j := le_shiftedGap_of_frequently_true ξ hinf
  have hcum : cumGap Δ = shiftedArrival ξ γ := cumGap_shiftedGap_of_frequently_true ξ hinf
  have hidx_pos : ∀ j, 1 ≤ cumGap Δ j := fun j ↦
    hcum ▸ one_le_shiftedArrival_of_frequently_true hξ1 hinf j
  have hidx_inj : Function.Injective (cumGap Δ) :=
    (cumGap_strictMono_of_pos fun j ↦ (hξ1 j).trans (hΔ j)).injective
  have hγ_true : ∀ j, γ (cumGap Δ j) = true := fun j ↦
    hcum ▸ gamma_shiftedArrival_of_frequently_true ξ hinf j
  obtain ⟨hS_pd, hS_inv⟩ := hbound Δ hΔ
  have hS_le := infoSum_le_infiniteIntermittentGramian hunst C hidx_pos hidx_inj hγ_true
  have hG_pd : (infiniteIntermittentGramian (diagonal lam) C γ).PosDef :=
    add_sub_cancel _ (infiniteIntermittentGramian (diagonal lam) C γ) ▸
      hS_pd.add_posSemidef hS_le
  exact ⟨hG_pd, (inv_le_inv_of_posDef hS_pd hS_le).trans hS_inv⟩

private lemma integrable_eigen_prod_pow {n : Type*} [Fintype n] [Nonempty n] {lam : n → ℂ}
    (hunst : ∀ i, 1 < ‖lam i‖) (e : Fin (Fintype.card n) ≃ n) (ξ : Fin (Fintype.card n) → ℕ)
    (hξ1 : ∀ j, 1 ≤ ξ j) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (q : ℕ) (hq : 1 ≤ q)
    (hgt : 1 - (Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)) ^ (-(2 * (q : ℝ))) < p) :
    let w : Fin (Fintype.card n) → ℝ := fun j ↦ ‖lam (e j)‖ ^ (2 * q)
    (∀ j, 0 < w j) ∧ (∀ j, (1 - p) * w j < 1) ∧
    Integrable (fun γ : ℕ → Bool ↦ ∏ j : Fin (Fintype.card n), w j ^ shiftedGap ξ γ j)
      (bernoulliSeqMeasure p) := by
  intro w
  let rho : ℝ := Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : n ↦ ‖lam i‖)
  have hrho_gt : 1 < rho := by dsimp only [rho]; rw [hi₁]; exact hunst i₁
  have hrho_pos : 0 < rho := zero_lt_one.trans hrho_gt
  have hpow_eq : rho ^ (-(2 * (q : ℝ))) = (rho ^ (2 * q))⁻¹ := by
    rw [Real.rpow_neg hrho_pos.le, show (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hw_pos : ∀ j, 0 < w j := fun j ↦ pow_pos (zero_lt_one.trans (hunst (e j))) _
  have hw_conv : ∀ j, (1 - p) * w j < 1 := fun j ↦ by
    have hj_le : ‖lam (e j)‖ ≤ rho := Finset.le_sup' (fun i ↦ ‖lam i‖) (Finset.mem_univ (e j))
    have hwj_le : w j ≤ rho ^ (2 * q) := pow_le_pow_left₀ (norm_nonneg _) hj_le _
    have h1p_lt : 1 - p < (rho ^ (2 * q))⁻¹ := by rw [← hpow_eq]; linarith
    have _ := hq
    calc (1 - p) * w j ≤ (1 - p) * rho ^ (2 * q) :=
          mul_le_mul_of_nonneg_left hwj_le (sub_nonneg.mpr hp.2)
      _ < (rho ^ (2 * q))⁻¹ * rho ^ (2 * q) :=
          mul_lt_mul_of_pos_right h1p_lt (pow_pos hrho_pos _)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ hrho_pos.ne')
  refine ⟨hw_pos, hw_conv, ?_⟩
  rw [bernoulliSeqMeasure_def p]
  exact integrable_shiftedGap_prod_pow hξ1 hp (fun j ↦ (hw_pos j).le) hw_conv

private lemma trailing_false_ge_intermittentRiccati {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (C : Matrix m n ℂ)
    {Q P₀ : Matrix n n ℂ} {R : Matrix m m ℂ} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) {γ : ℕ → Bool} {t j : ℕ}
    (hfalse : ∀ i, t + 1 ≤ i → i < t + 1 + j → γ i = false) :
    A ^ j * Q * (Aᴴ ^ j) ≤ intermittentRiccati A C Q P₀ R γ (t + 1 + j) := by
  induction j with
  | zero =>
    simpa only [Nat.add_zero, pow_zero, Matrix.one_mul, Matrix.mul_one, intermittentRiccati_succ]
      using noise_le_intermittentKalmanStep A C Q
        (posSemidef_intermittentRiccati A C hP₀ hQ hR γ t) hR (γ t)
  | succ j ih =>
    have hprev := ih fun i h1 h2 ↦ hfalse i h1 (Nat.lt_succ_of_lt h2)
    rw [← Nat.add_assoc, intermittentRiccati_succ,
      hfalse (t + 1 + j) (Nat.le_add_right _ _) (Nat.lt_succ_self _),
      intermittentKalmanStep_false, le_iff]
    rw [le_iff] at hprev
    rw [show A ^ (j + 1) * Q * (Aᴴ ^ (j + 1)) = A * (A ^ j * Q * (Aᴴ ^ j)) * Aᴴ by
        rw [pow_succ' A j, pow_succ (Aᴴ) j]; simp only [Matrix.mul_assoc],
      show (A * intermittentRiccati A C Q P₀ R γ (t + 1 + j) * Aᴴ + Q) -
        A * (A ^ j * Q * (Aᴴ ^ j)) * Aᴴ =
        A * (intermittentRiccati A C Q P₀ R γ (t + 1 + j) - A ^ j * Q * (Aᴴ ^ j)) * Aᴴ + Q by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact (hprev.mul_mul_conjTranspose_same A).add hQ

end Helpers

/-! ### 2. Exact Critical Value for Unstable Non-Degenerate Systems -/

section TheoremBound

/-- **Critical arrival probability for unstable non-degenerate systems**: if `(lam, C)` is
non-degenerate with `1 < ‖lam i‖` for all `i` and `Q, S₀, R > 0`, then
`criticalArrivalProb = p_c := 1 - ρ⁻²` (`ρ = max_i ‖lam i‖`), with uniform expected Riccati
boundedness on `(p_c, 1]` for all `P₀ ≥ 0` and divergence on `[0, p_c]` for all `P₀ ≥ 0`. -/
theorem theorem_bound {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]
    [DecidableEq m] (lam : n → ℂ) (hunst : ∀ i, 1 < ‖lam i‖) (C : Matrix m n ℂ)
    (hnd : IsNonDegenerateSystem lam C) {Q S₀ : Matrix n n ℂ} {R : Matrix m m ℂ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    let rho : ℝ := Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)
    let p_c : ℝ := 1 - rho⁻¹ ^ 2
    criticalArrivalProb (diagonal lam) C Q S₀ R = p_c ∧
    (∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix n n ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix n n ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p) := by
  intro rho p_c
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : n ↦ ‖lam i‖)
  have hrho_eq : rho = ‖lam i₁‖ := hi₁
  have hrho_gt : 1 < rho := hrho_eq ▸ hunst i₁
  have hrho_pos : 0 < rho := zero_lt_one.trans hrho_gt
  have hpc_pos : 0 < p_c := by
    have h1 : rho⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrho_gt
    have h2 : rho⁻¹ ^ 2 < 1 := by nlinarith [inv_nonneg.mpr hrho_pos.le]
    dsimp only [p_c]; linarith
  have hpc_lt1 : p_c < 1 := by
    have h1 : 0 < rho⁻¹ ^ 2 := pow_pos (inv_pos.mpr hrho_pos) 2; dsimp only [p_c]; linarith
  have hdiv : ∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix n n ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p := fun p hp P₀ hP₀ ↦ by
    let v : n → ℂ := Pi.single i₁ 1
    have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h i₁
    have hAv : (diagonal lam)ᴴ *ᵥ v = star (lam i₁) • v := by
      ext j; rw [diagonal_conjTranspose, mulVec_diagonal]; by_cases hj : j = i₁ <;> simp [v, hj]
    exact not_isExpectedRiccatiBounded_of_le_one_sub_inv_norm_sq (diagonal lam) C hP₀
      hQ.posSemidef hR hAv (hrho_eq ▸ hrho_gt) (hQ.re_dotProduct_pos hv_ne) (hrho_eq ▸ hp)
  have hbdd : ∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix n n ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p := fun p hp P₀ hP₀ ↦ by
    open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
    have hp_Ioc0 : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpc_pos.trans hp.1, hp.2⟩
    have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_Ioc0.1.le, hp_Ioc0.2⟩
    have hprob := isProbabilityMeasure_bernoulliSeqMeasure hp_Icc
    obtain ⟨e, β, ξ, hβ, hξ1, _, hae⟩ :=
      infiniteIntermittentGramian_ae_asymptotics hunst C hnd hp_Ioc0
    have hgt1 : 1 - (Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)) ^ (-(2 * ((1 : ℕ) : ℝ))) <
        p := by
      change 1 - rho ^ (-(2 * ((1 : ℕ) : ℝ))) < p
      rw [Nat.cast_one, mul_one, Real.rpow_neg hrho_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← inv_pow]; exact hp.1
    obtain ⟨hw_pos, _, hint_prod⟩ := integrable_eigen_prod_pow hunst e ξ hξ1 hp_Ioc0 1 le_rfl hgt1
    have hint_gram : IsInfiniteGramianInvIntegrable (diagonal lam) C p := by
      refine ⟨hae.mono fun _ h ↦ h.1, Integrable.mono' (hint_prod.const_mul β)
        (matrix_aestronglyMeasurable (matrix_inv_measurable
          (measurable_infiniteIntermittentGramian_of_diagonal hunst C))) ?_⟩
      filter_upwards [hae] with γ ⟨hG_pd, hG_inv⟩
      have hc_nn : 0 ≤ β * ∏ j : Fin (Fintype.card n),
          (‖lam (e j)‖ ^ (2 * 1)) ^ shiftedGap ξ γ j :=
        mul_nonneg hβ.le (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hw_pos j).le _)
      have hpow_eq : ∏ j : Fin (Fintype.card n), (‖lam (e j)‖ ^ (2 * 1)) ^ shiftedGap ξ γ j =
          ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * shiftedGap ξ γ j) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [mul_one, ← pow_mul]
      have hle' : (infiniteIntermittentGramian (diagonal lam) C γ)⁻¹ ≤
          ((β * ∏ j : Fin (Fintype.card n),
            (‖lam (e j)‖ ^ (2 * 1)) ^ shiftedGap ξ γ j : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        simpa only [hpow_eq] using hG_inv
      rw [Matrix.norm_le_iff hc_nn]
      intro a b; exact posSemidef_le_smul_one_norm_le hG_pd.inv.posSemidef hc_nn hle' a b
    obtain ⟨M, hM⟩ := ((theorem_uniformbound_diagonal hunst C hQ hS₀ hR hp_Icc).1.mpr hint_gram)
    have hM_psd : M.PosSemidef :=
      add_sub_cancel S₀ M ▸ hS₀.posSemidef.add (le_iff.mp (by simpa using hM 0))
    exact (isExpectedRiccatiBounded_forall_posSemidef_iff_normalized (diagonal lam) C hQ hR
      hp_Icc).mpr ((isExpectedRiccatiBounded_iff_normalized (diagonal lam) C hQ hS₀ hR
        hp_Icc).mp ⟨M, hM_psd, hM⟩) P₀ hP₀
  have hpc_eq : criticalArrivalProb (diagonal lam) C Q S₀ R = p_c := by
    have hne : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
        IsExpectedRiccatiBounded (diagonal lam) C Q S₀ R p}).Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, hbdd 1 ⟨hpc_lt1, le_rfl⟩ S₀ hS₀.posSemidef⟩
    apply le_antisymm
    · by_contra! hlt
      let p' : ℝ := (p_c + criticalArrivalProb (diagonal lam) C Q S₀ R) / 2
      have hle1 := criticalArrivalProb_le_one (diagonal lam) C Q S₀ R
      have hp'_mem : p' ∈ Set.Ioc p_c 1 := ⟨by dsimp [p']; linarith, by dsimp [p']; linarith⟩
      have hcs : criticalArrivalProb (diagonal lam) C Q S₀ R ≤ p' := by
        rw [criticalArrivalProb_def]
        exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩
          ⟨⟨hpc_pos.le.trans hp'_mem.1.le, hp'_mem.2⟩, hbdd p' hp'_mem S₀ hS₀.posSemidef⟩
      dsimp only [p'] at hcs; linarith
    · rw [criticalArrivalProb_def]
      refine le_csInf hne fun p hp ↦ ?_
      by_contra! hlt
      exact hdiv p ⟨hp.1.1, hlt.le⟩ S₀ hS₀.posSemidef hp.2
  exact ⟨hpc_eq, hbdd, hdiv⟩

/-- Concrete `1 × 1` unstable non-degenerate counterexample showing that at the boundary
`p = p_c = 3 / 4`, `\mathbb{E}[P_k]` is unbounded for `A = diag(2)`, `C = Q = S₀ = R = 1`
(both in the complex diagonal setup and the real system setup). -/
theorem theorem_bound_critical_unbounded_counterexample :
    let lam : Fin 1 → ℂ := fun _ ↦ (2 : ℂ)
    let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal lam
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℂ := 1
    let S₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let R : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Aℝ : Matrix (Fin 1) (Fin 1) ℝ := diagonal (fun _ ↦ (2 : ℝ))
    (∀ i : Fin 1, 1 < ‖lam i‖) ∧ IsNonDegenerateSystem lam C ∧
      IsComplexDetectable A C ∧ Q.PosDef ∧ S₀.PosDef ∧ R.PosDef ∧
      criticalArrivalProb A C Q S₀ R = 3 / 4 ∧
      ¬ IsExpectedRiccatiBounded A C Q S₀ R (3 / 4) ∧
      IsDetectable Aℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      criticalArrivalProb Aℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 = 3 / 4 ∧
      ¬ IsExpectedRiccatiBounded Aℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 (3 / 4) := by
  intro lam A C Q S₀ R Aℝ
  have hunst : ∀ i : Fin 1, 1 < ‖lam i‖ := fun i ↦ by fin_cases i; norm_num [lam]
  have hnd := isNonDegenerateSystem_fin1_one lam
  have hdetℂ : IsComplexDetectable A C := by
    rw [isComplexDetectable_iff]; refine ⟨A, ?_⟩
    rw [show A - A * C = 0 by simp [C]]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ by
      cases k with | zero => omega | succ k => simp [pow_succ]⟩)
  have hdetℝ : IsDetectable Aℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [isDetectable_iff]; refine ⟨Aℝ, ?_⟩
    rw [show Aℝ - Aℝ * (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 by simp]
    exact Matrix.isSchurStable_zero
  have hthm := theorem_bound lam hunst C hnd PosDef.one PosDef.one PosDef.one
  have hrho : Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖) = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by norm_num [lam]) ?_
    simp [lam]
  have hpc : (1 - (Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖))⁻¹ ^ 2 : ℝ) = 3 / 4 := by
    rw [hrho]; norm_num
  have hpcℂ : criticalArrivalProb A C Q S₀ R = 3 / 4 := hpc ▸ hthm.1
  have hdivℂ : ¬ IsExpectedRiccatiBounded A C Q S₀ R (3 / 4) :=
    hthm.2.2 (3 / 4) ⟨by norm_num, by rw [hpc]⟩ S₀ PosDef.one.posSemidef
  have hAmap : Aℝ.map Complex.ofRealHom = A := by
    ext i j; fin_cases i; fin_cases j; simp [Aℝ, A, lam]
  have h1map : (1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by ext i j; fin_cases i; fin_cases j; simp
  have hpcℝ : criticalArrivalProb Aℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 = 3 / 4 := by
    rw [← criticalArrivalProb_map_ofReal Aℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) PosDef.one.posSemidef
      PosDef.one.posSemidef PosDef.one, hAmap, h1map]
    exact hpcℂ
  have hdivℝ : ¬ IsExpectedRiccatiBounded Aℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 (3 / 4) := by
    let v : Fin 1 → ℝ := fun _ ↦ 1
    have hAv : Aℝᴴ *ᵥ v = (2 : ℝ) • v := by
      ext i; fin_cases i; simp [Aℝ, v, mulVec_diagonal]
    have hQv : 0 < RCLike.re (star v ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v)) := by
      simp [v, dotProduct]
    exact not_isExpectedRiccatiBounded_of_le_one_sub_inv_norm_sq Aℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      PosDef.one.posSemidef PosDef.one.posSemidef PosDef.one hAv (by norm_num) hQv
      ⟨by norm_num, by norm_num⟩
  exact ⟨hunst, hnd, hdetℂ, PosDef.one, PosDef.one, PosDef.one, hpcℂ, hdivℂ, hdetℝ, hpcℝ, hdivℝ⟩

/-- Counterexample showing that truncating the infinite intermittent Gramian sum increases its
matrix inverse in Loewner order: on `A = diag(2), C = Q = S₀ = R = 1`, at `γ = fun _ ↦ true` and
`i₁ = 1`, `(∑_{i=1}^\infty γ_i A^{-iH} C^H C A^{-i})⁻¹ = 3 < 4 = (A^{-1H} C^H C A⁻¹)⁻¹`. -/
theorem finitesummation_reversed_inequality_counterexample :
    let lam : Fin 1 → ℂ := fun _ ↦ (2 : ℂ)
    let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal lam
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1
    let γ : ℕ → Bool := fun _ ↦ true
    (infiniteIntermittentGramian A C γ)⁻¹ = (3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    (((A⁻¹ ^ 1)ᴴ * Cᴴ * C * (A⁻¹ ^ 1))⁻¹ = (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
    ¬ (((A⁻¹ ^ 1)ᴴ * Cᴴ * C * (A⁻¹ ^ 1))⁻¹ ≤ (infiniteIntermittentGramian A C γ)⁻¹) := by
  intro lam A C γ
  have hAinv : A⁻¹ = (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [A, lam])
  have hterm : ∀ i : ℕ, infiniteGramianTerm A C i =
      (((1 / 4 : ℝ) ^ (i + 1) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun i ↦ by
    rw [infiniteGramianTerm_def]
    simp only [C, hAinv, smul_pow, conjTranspose_smul, conjTranspose_one, one_pow, star_pow,
      star_div₀, star_one, star_ofNat, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_one]
    congr 1; rw [← mul_pow]; norm_cast; norm_num
  have hsum_eq : ∑' i : ℕ, ((1 / 4 : ℝ) ^ (i + 1) : ℝ) = 1 / 3 := by
    have h := tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have hshift : ∑' i : ℕ, ((1 / 4 : ℝ) ^ (i + 1)) = (1 / 4 : ℝ) * ∑' i : ℕ, (1 / 4 : ℝ) ^ i := by
      rw [← tsum_mul_left]; exact tsum_congr fun i ↦ by ring
    rw [hshift, h]; norm_num
  let φ : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun r ↦ (r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      map_add' := fun x y ↦ by rw [Complex.ofReal_add, add_smul]
      map_smul' := fun r x ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, Complex.ofReal_mul, ← smul_smul, Complex.coe_smul]
      cont := Complex.continuous_ofReal.smul continuous_const }
  have hsumm : Summable (fun i : ℕ ↦ (1 / 4 : ℝ) ^ (i + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hG_eq : infiniteIntermittentGramian A C γ =
      (1 / 3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [infiniteIntermittentGramian_def]; simp only [γ, ↓reduceIte, hterm]
    change ∑' i : ℕ, φ ((1 / 4 : ℝ) ^ (i + 1)) = (1 / 3 : ℂ) • 1
    rw [← φ.map_tsum hsumm, hsum_eq]
    change ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = (1 / 3 : ℂ) • 1
    norm_num
  have hG_inv : (infiniteIntermittentGramian A C γ)⁻¹ =
      (3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hG_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num
  have hF_eq : (A⁻¹ ^ 1)ᴴ * Cᴴ * C * (A⁻¹ ^ 1) =
      (1 / 4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have h0 := hterm 0; rw [infiniteGramianTerm_def] at h0; rw [h0]; norm_num
  have hF_inv : ((A⁻¹ ^ 1)ᴴ * Cᴴ * C * (A⁻¹ ^ 1))⁻¹ =
      (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hF_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num
  refine ⟨hG_inv, hF_inv, fun hle ↦ ?_⟩
  rw [hG_inv, hF_inv, le_iff] at hle
  have h00 := hle.diag_nonneg (i := (0 : Fin 1)); rw [Complex.nonneg_iff] at h00; norm_num at h00

/-- Counterexample for the shifted geometric gap probability exponent: for `ξ₁ = 1`, `k = 2`,
`p = 1 / 2`, the cylinder probability is
`(1 - p)^{k - ξ₁} p = 1 / 4 ≠ 1 / 2 = (1 - p)^{k - ξ₁ - 1} p`. -/
theorem probability_wrong_exponent_counterexample :
    let ξ : Fin 1 → ℕ := fun _ ↦ 1
    let δ : Fin 1 → ℕ := fun _ ↦ 2
    let p : ℝ := 1 / 2
    (bernoulliSeqMeasure p (gapCylinderEvent ξ δ)).toReal = 1 / 4 ∧
    (1 - p) ^ (2 - ξ 0 - 1) * p = 1 / 2 ∧
    (bernoulliSeqMeasure p (gapCylinderEvent ξ δ)).toReal ≠ (1 - p) ^ (2 - ξ 0 - 1) * p := by
  intro ξ δ p
  have hmeas : bernoulliSeqMeasure p (gapCylinderEvent ξ δ) = ENNReal.ofReal (1 / 4) := by
    rw [bernoulliSeqMeasure_def, measure_gapCylinderEvent (fun _ ↦ le_rfl)
      (fun _ ↦ by norm_num [ξ, δ]) (p := p) ⟨by norm_num [p], by norm_num [p]⟩]
    simp only [Fintype.prod_unique, δ, p]
    rw [show (2 - ξ 0 : ℕ) = 1 by simp [ξ], pow_one,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num]
  have hreal : (bernoulliSeqMeasure p (gapCylinderEvent ξ δ)).toReal = 1 / 4 := by
    rw [hmeas, ENNReal.toReal_ofReal (by norm_num)]
  have hwrong : (1 - p) ^ (2 - ξ 0 - 1) * p = 1 / 2 := by simp [ξ, p]
  exact ⟨hreal, hwrong, by rw [hreal, hwrong]; norm_num⟩

end TheoremBound

/-! ### 3. Pathwise Bound and Higher Moments -/

section GeneralIneqAndHighMoments

/-- **Pathwise error-covariance inequality**: for any unstable non-degenerate system
`(diagonal lam, C)` with `Q, S₀, R > 0` and sorted eigenvalues `a ≤ b → ‖lam (e b)‖ ≤ ‖lam (e a)‖`,
there exist `β' > 0` and gap thresholds `ξ j ≥ 1` such that whenever `Δ j ≥ ξ j`,
`cumGap Δ (last) ≤ k + 1`, and arrivals occur at `k + 1 - cumGap Δ j`, the Kalman covariance
satisfies `P_{k+1} ≤ β' ∏ j, ‖lam (e j)‖ ^ (2 * Δ j) • I`. -/
theorem corollary_generalineq {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] (lam : n → ℂ) (hunst : ∀ i, 1 < ‖lam i‖)
    (C : Matrix m n ℂ) (hnd : IsNonDegenerateSystem lam C)
    {Q S₀ : Matrix n n ℂ} {R : Matrix m m ℂ} (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef)
    (e : Fin (Fintype.card n) ≃ n)
    (he : ∀ a b : Fin (Fintype.card n), a ≤ b → ‖lam (e b)‖ ≤ ‖lam (e a)‖) :
    ∃ β' > (0 : ℝ), ∃ ξ : Fin (Fintype.card n) → ℕ, (∀ j, 1 ≤ ξ j) ∧
      ∀ (k : ℕ) (γ : ℕ → Bool) (Δ : Fin (Fintype.card n) → ℕ),
        (∀ j, ξ j ≤ Δ j) →
        cumGap Δ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ k + 1 →
        (∀ j, γ (k + 1 - cumGap Δ j) = true) →
        intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1) ≤
          ((β' * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
            (1 : Matrix n n ℂ) := by
  obtain ⟨_, _, α_hi, hα_hi, hpseudo⟩ := lemma_pseudoinv hunst C hQ hS₀ hR
  obtain ⟨β, hβ, ξ, hξ1, hbound⟩ := lemma_asymptotics_threshold lam C hnd hunst e he
  refine ⟨α_hi * β, mul_pos hα_hi hβ, ξ, hξ1, fun k γ Δ hΔ hlast hact ↦ ?_⟩
  obtain ⟨hS_pd, hS_inv⟩ := hbound Δ hΔ
  have hΔ_pos : ∀ j, 1 ≤ Δ j := fun j ↦ (hξ1 j).trans (hΔ j)
  have hcum_pos : ∀ j, 1 ≤ cumGap Δ j := fun j ↦ (hΔ_pos j).trans (by
    rw [cumGap_apply]
    simpa using Finset.single_le_sum (f := fun m ↦ if m ≤ j then Δ m else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  have hcum_le : ∀ j, cumGap Δ j ≤ k + 1 := fun j ↦
    (cumGap_monotone Δ (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2))).trans hlast
  let idx : Fin (Fintype.card n) → Fin (k + 1) := fun j ↦ ⟨cumGap Δ j - 1, by
    have := hcum_pos j; have := hcum_le j; omega⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ heq ↦ by
    have hval : cumGap Δ j₁ - 1 = cumGap Δ j₂ - 1 := congrArg Fin.val heq
    have h1 := hcum_pos j₁; have h2 := hcum_pos j₂
    exact (cumGap_strictMono_of_pos hΔ_pos).injective (by omega)
  let T_term : Fin (k + 1) → Matrix n n ℂ := fun i ↦
    if γ (k - i.1) then (((diagonal lam)⁻¹ ^ (i.1 + 1))ᴴ * Cᴴ * C *
      ((diagonal lam)⁻¹ ^ (i.1 + 1))) else 0
  have hT_psd : ∀ i : Fin (k + 1), (T_term i).PosSemidef := fun i ↦ by
    dsimp only [T_term]; cases γ (k - i.1)
    · exact PosSemidef.zero
    · simpa only [↓reduceIte, infiniteGramianTerm_def] using
        posSemidef_infiniteGramianTerm (diagonal lam) C i.1
  have hS_eq : (∑ j : Fin (Fintype.card n), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
      ((diagonal lam)⁻¹ ^ cumGap Δ j))) = ∑ i ∈ Finset.univ.image idx, T_term i := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hidx_inj h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk_sub : k - (idx j).1 = k + 1 - cumGap Δ j := by
      dsimp only [idx]; have := hcum_pos j; have := hcum_le j; omega
    have hi_add : (idx j).1 + 1 = cumGap Δ j := by
      dsimp only [idx]; have := hcum_pos j; omega
    simp only [T_term, hk_sub, hact j, ↓reduceIte, hi_add]
  have hS_le_gram : (∑ j : Fin (Fintype.card n), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
      ((diagonal lam)⁻¹ ^ cumGap Δ j))) ≤ batchTildeTGram (diagonal lam) C γ k := by
    rw [batchTildeTGram_eq_sum, hS_eq, le_iff]
    have hsum_diff : ((∑ i : Fin (k + 1), T_term i) -
        ∑ i ∈ Finset.univ.image idx, T_term i).PosSemidef := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image idx)), add_sub_cancel_right]
      exact posSemidef_sum _ fun i _ ↦ hT_psd i
    rw [add_sub_right_comm]
    exact hsum_diff.add (posSemidef_conjTranspose_mul_self _)
  have hgram_inv_le := (inv_le_inv_of_posDef hS_pd hS_le_gram).trans hS_inv
  have hscale : (α_hi : ℂ) • (batchTildeTGram (diagonal lam) C γ k)⁻¹ ≤
      (α_hi : ℂ) • (((β * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
        (1 : Matrix n n ℂ)) := by
    rw [le_iff, ← smul_sub]; exact (le_iff.mp hgram_inv_le).smul (ofReal_nonneg_rclike hα_hi.le)
  have hrhs_eq : (α_hi : ℂ) • (((β * ∏ j : Fin (Fintype.card n),
      ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
      ((α_hi * β * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
        (1 : Matrix n n ℂ) := by
    rw [smul_smul, ← Complex.ofReal_mul]; congr 2; ring
  exact (hpseudo γ k).2.trans (hscale.trans_eq hrhs_eq)

/-- **Higher-moment boundedness threshold**: for an unstable non-degenerate system
`(diagonal lam, C)` with `Q, S₀, R > 0`, `p ∈ [0, 1]`, and `q ≥ 1`, `\sup_k \mathbb{E}[P_k^q] < ∞`
(both in Loewner order and trace) holds if and only if `p > 1 - |\lambda_1|^{-2q}` where
`|\lambda_1| = \max_i |\lambda_i|`. -/
theorem corollary_highmoments {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] (lam : n → ℂ) (hunst : ∀ i, 1 < ‖lam i‖)
    (C : Matrix m n ℂ) (hnd : IsNonDegenerateSystem lam C)
    {Q S₀ : Matrix n n ℂ} {R : Matrix m m ℂ} (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {q : ℕ} (hq : 1 ≤ q) :
    let rho : ℝ := Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)
    (open scoped Matrix.Norms.Elementwise in
      (∃ M : Matrix n n ℂ, ∀ k : ℕ,
        (∫ γ, (intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q ∂(bernoulliSeqMeasure p)) ≤
          M) ↔
      1 - rho ^ (-(2 * (q : ℝ))) < p) ∧
    ((∃ B : ℝ, ∀ k : ℕ,
        (∫ γ, Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace
          ∂(bernoulliSeqMeasure p)) ≤ B) ↔
      1 - rho ^ (-(2 * (q : ℝ))) < p) := by
  open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
  intro rho
  let μ := bernoulliSeqMeasure p
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliSeqMeasure hp
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : n ↦ ‖lam i‖)
  have hrho_eq : rho = ‖lam i₁‖ := hi₁
  have hrho_gt : 1 < rho := hrho_eq ▸ hunst i₁
  have hrho_pos : 0 < rho := zero_lt_one.trans hrho_gt
  have hpow_eq : rho ^ (-(2 * (q : ℝ))) = (rho ^ (2 * q))⁻¹ := by
    rw [Real.rpow_neg hrho_pos.le, show (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hpc_pos : 0 < 1 - rho ^ (-(2 * (q : ℝ))) := by
    rw [hpow_eq, sub_pos, inv_lt_one_iff₀]; exact Or.inr (one_lt_pow₀ hrho_gt (by omega))
  have hint_Ppow : ∀ k : ℕ,
      Integrable (fun γ ↦ (intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q) μ := fun k ↦ by
    let Φ : (ℕ → Bool) → (Fin k → Bool) := fun γ t ↦ γ t.1
    let f_fin : (Fin k → Bool) → Matrix n n ℂ := fun σ ↦
      (intermittentRiccati (diagonal lam) C Q S₀ R
        (fun t ↦ if h : t < k then σ ⟨t, h⟩ else false) k) ^ q
    have hcomp : (fun γ ↦ (intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q) = f_fin ∘ Φ := by
      ext γ a b
      exact congrFun (congrFun (congrArg (· ^ q) (intermittentRiccati_congr (diagonal lam) C Q S₀ R
        (k := k) fun t ht ↦ by simp [Φ, ht])) a) b
    have hmeas : Measurable (fun γ ↦ (intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q) :=
      hcomp ▸ Measurable.comp (.of_discrete) (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    refine Integrable.of_bound (matrix_aestronglyMeasurable hmeas)
      (Finset.univ.sup' ⟨fun _ ↦ false, Finset.mem_univ _⟩ (fun σ ↦ ‖f_fin σ‖))
      (Eventually.of_forall fun γ ↦ ?_)
    have heq : (intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q = f_fin (Φ γ) :=
      congrArg (· ^ q) (intermittentRiccati_congr _ _ _ _ _ fun t ht ↦ by simp [Φ, ht])
    rw [heq]; exact Finset.le_sup' (fun σ ↦ ‖f_fin σ‖) (Finset.mem_univ (Φ γ))
  have hint_tr : ∀ k : ℕ,
      Integrable (fun γ ↦ Complex.re
        ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace) μ := fun k ↦
    Complex.reCLM.integrable_comp
      ((traceLinearMap n ℂ ℂ).toContinuousLinearMap.integrable_comp (hint_Ppow k))
  have htr_comm : ∀ k : ℕ,
      (∫ γ, Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace ∂μ) =
        Complex.re (∫ γ, (intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q ∂μ).trace :=
    fun k ↦ (Complex.reCLM.integral_comp_comm
      ((traceLinearMap n ℂ ℂ).toContinuousLinearMap.integrable_comp (hint_Ppow k))).trans
      (congrArg Complex.re ((traceLinearMap n ℂ ℂ).toContinuousLinearMap.integral_comp_comm
        (hint_Ppow k)))
  have hupper : 1 - rho ^ (-(2 * (q : ℝ))) < p →
      ∃ M : Matrix n n ℂ, ∀ k : ℕ,
        (∫ γ, (intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q ∂μ) ≤ M := by
    intro hgt
    have hp_Ioc0 : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpc_pos.trans hgt, hp.2⟩
    obtain ⟨_, _, α_hi, hα_hi, hpseudo⟩ := lemma_pseudoinv hunst C hQ hS₀ hR
    obtain ⟨c_gram, hc_gram, hgram⟩ := batchTildeTGram_revShiftPerm_ge_infiniteGramian hunst C
    obtain ⟨e, β, ξ, hβ, hξ1, _, hae⟩ :=
      infiniteIntermittentGramian_ae_asymptotics hunst C hnd hp_Ioc0
    let c : ℝ := α_hi * c_gram⁻¹ * β
    have hc_pos : 0 < c := by positivity
    let w : Fin (Fintype.card n) → ℝ := fun j ↦ ‖lam (e j)‖ ^ (2 * q)
    obtain ⟨hw_pos, _, hprod_int⟩ :=
      integrable_eigen_prod_pow hunst e ξ hξ1 hp_Ioc0 q hq hgt
    let I_w : ℝ := ∫ γ : ℕ → Bool, (∏ j : Fin (Fintype.card n), w j ^ shiftedGap ξ γ j) ∂μ
    have hI_w_nn : 0 ≤ I_w :=
      integral_nonneg fun γ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hw_pos j).le _
    let M_succ : Matrix n n ℂ := ((c ^ q * I_w : ℝ) : ℂ) • (1 : Matrix n n ℂ)
    refine ⟨S₀ ^ q + M_succ, fun k ↦ ?_⟩
    cases k with
    | zero =>
      simp only [intermittentRiccati_zero, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_smul]
      exact le_add_of_nonneg_right (PosSemidef.one.smul (ofReal_nonneg_rclike
        (mul_nonneg (pow_nonneg hc_pos.le q) hI_w_nn))).nonneg
    | succ k =>
      let e_k : (ℕ → Bool) ≃ᵐ (ℕ → Bool) :=
        MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (revShiftPerm k).symm
      have he_k : ⇑e_k = fun (γ : ℕ → Bool) t ↦ γ (revShiftPerm k t) := by
        ext γ t; rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; simp
      have hmp : MeasurePreserving e_k μ μ := by
        simpa only [he_k, μ] using measurePreserving_comp_revShiftPerm hp k
      have hint_eq :
          (∫ γ, (intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1)) ^ q ∂μ) =
            ∫ γ, (intermittentRiccati (diagonal lam) C Q S₀ R
              (fun t ↦ γ (revShiftPerm k t)) (k + 1)) ^ q ∂μ := by
        simpa only [he_k] using (hmp.integral_comp'
          (fun γ ↦ (intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1)) ^ q)).symm
      have hint_rev : Integrable (fun γ ↦ (intermittentRiccati (diagonal lam) C Q S₀ R
          (fun t ↦ γ (revShiftPerm k t)) (k + 1)) ^ q) μ := by
        simpa only [Function.comp_def, he_k] using
          (hmp.integrable_comp_emb e_k.measurableEmbedding).mpr (hint_Ppow (k + 1))
      let g_bnd : (ℕ → Bool) → Matrix n n ℂ := fun γ ↦
        ((c ^ q * ∏ j : Fin (Fintype.card n), w j ^ shiftedGap ξ γ j : ℝ) : ℂ) •
          (1 : Matrix n n ℂ)
      let φ_sc : ℝ →L[ℝ] Matrix n n ℂ :=
        { toFun := fun r ↦ ((c ^ q * r : ℝ) : ℂ) • (1 : Matrix n n ℂ)
          map_add' := fun x y ↦ by rw [mul_add, Complex.ofReal_add, add_smul]
          map_smul' := fun r x ↦ by
            symm; simp only [smul_eq_mul, RingHom.id_apply]
            rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]; congr 2; ring
          cont := ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).smul
            continuous_const) }
      have hg_bnd_int : Integrable g_bnd μ := φ_sc.integrable_comp hprod_int
      have hg_bnd_val : ∫ γ, g_bnd γ ∂μ = M_succ := φ_sc.integral_comp_comm hprod_int
      have hae_le : ∀ᵐ γ ∂μ,
          (intermittentRiccati (diagonal lam) C Q S₀ R (fun t ↦ γ (revShiftPerm k t)) (k + 1)) ^ q ≤
            g_bnd γ := by
        filter_upwards [hae] with γ ⟨hG_pd, hG_inv⟩
        let γ' : ℕ → Bool := fun t ↦ γ (revShiftPerm k t)
        have hP_psd := posSemidef_intermittentRiccati (diagonal lam) C hS₀.posSemidef hQ.posSemidef
          hR γ' (k + 1)
        have hcG_inv : ((c_gram : ℂ) • infiniteIntermittentGramian (diagonal lam) C γ)⁻¹ =
            ((c_gram⁻¹ : ℝ) : ℂ) • (infiniteIntermittentGramian (diagonal lam) C γ)⁻¹ := by
          refine Matrix.inv_eq_right_inv ?_
          have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hc_gram.ne', Complex.ofReal_one, one_smul, mul_nonsing_inv _ hdet]
        have hinv_le :=
          (inv_le_inv_of_posDef (hG_pd.smul (ofReal_pos_rclike hc_gram)) (hgram k γ)).trans_eq
            hcG_inv
        have hstep1 : intermittentRiccati (diagonal lam) C Q S₀ R γ' (k + 1) ≤
            ((c * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * shiftedGap ξ γ j) : ℝ) : ℂ) •
              (1 : Matrix n n ℂ) := by
          have ha : (α_hi : ℂ) • (batchTildeTGram (diagonal lam) C γ' k)⁻¹ ≤
              (α_hi : ℂ) • (((c_gram⁻¹ : ℝ) : ℂ) •
                (((β * ∏ j : Fin (Fintype.card n),
                  ‖lam (e j)‖ ^ (2 * shiftedGap ξ γ j) : ℝ) : ℂ) • (1 : Matrix n n ℂ))) := by
            rw [le_iff, ← smul_sub]; refine PosSemidef.smul ?_ (ofReal_nonneg_rclike hα_hi.le)
            refine le_iff.mp (hinv_le.trans <| le_iff.mpr ?_)
            rw [← smul_sub]
            exact (le_iff.mp hG_inv).smul (ofReal_nonneg_rclike (inv_pos.mpr hc_gram).le)
          refine ((hpseudo γ' k).2.trans ha).trans_eq ?_
          rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 2; dsimp only [c]; ring
        have hcoeff : (Mul.mul c (∏ j : Fin (Fintype.card n),
            ‖lam (e j)‖ ^ (2 * shiftedGap ξ γ j))) ^ q =
            c ^ q * ∏ j : Fin (Fintype.card n), w j ^ shiftedGap ξ γ j := by
          rw [show Mul.mul c (∏ j, ‖lam (e j)‖ ^ (2 * shiftedGap ξ γ j)) =
              c * ∏ j, ‖lam (e j)‖ ^ (2 * shiftedGap ξ γ j) from rfl, mul_pow, ← Finset.prod_pow]
          congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
            dsimp only [w]; rw [← pow_mul, ← pow_mul]; congr 1; ring
        exact (posSemidef_pow_le_smul_one_of_le_smul_one hP_psd hstep1 q).trans_eq
          (by dsimp only [g_bnd]; rw [hcoeff]; rfl)
      rw [hint_eq]
      exact (integral_le_of_ae_le hint_rev hg_bnd_int hae_le).trans
        (hg_bnd_val ▸ le_add_of_nonneg_left (posSemidef_pow hS₀.posSemidef q).nonneg)
  have hlower : p ≤ 1 - rho ^ (-(2 * (q : ℝ))) →
      ¬ ∃ B : ℝ, ∀ k : ℕ,
        (∫ γ, Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace ∂μ) ≤
          B := by
    rintro hle ⟨B, hB⟩
    let v : n → ℂ := Pi.single i₁ 1
    have hv_norm : ∑ i : n, ‖v i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₁ (fun j _ hj ↦ by simp [v, hj]) (by simp)]; simp [v]
    have hAv : (diagonal lam)ᴴ *ᵥ v = star (lam i₁) • v := by
      ext j; rw [diagonal_conjTranspose, mulVec_diagonal]; by_cases hj : j = i₁ <;> simp [v, hj]
    have hv1 : ∀ t : ℕ, (diagonal lam)ᴴ ^ t *ᵥ v = star (lam i₁) ^ t • v := fun t ↦ by
      induction t with | zero => simp | succ t ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, pow_succ', mul_comm]
    have hv2 : ∀ t : ℕ, star v ᵥ* (diagonal lam) ^ t = lam i₁ ^ t • star v := fun t ↦ by
      have hs := congrArg star (hv1 t)
      rwa [← conjTranspose_pow, star_mulVec, conjTranspose_conjTranspose, star_smul,
        star_pow, star_star] at hs
    let q₀ : ℝ := Complex.re (star v ⬝ᵥ (Q *ᵥ v))
    have hq₀_pos : 0 < q₀ := hQ.re_dotProduct_pos (fun h ↦ by simpa [v] using congrFun h i₁)
    have hge_of_le : ∀ (k t : ℕ) (γ : ℕ → Bool),
        (diagonal lam) ^ t * Q * ((diagonal lam)ᴴ ^ t) ≤
          intermittentRiccati (diagonal lam) C Q S₀ R γ k →
        rho ^ (2 * q * t) * q₀ ^ q ≤
          Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace :=
      fun k t γ hleP ↦ by
        have hP_psd := posSemidef_intermittentRiccati (diagonal lam) C hS₀.posSemidef hQ.posSemidef
          hR γ k
        have hPq_psd := posSemidef_pow hP_psd q
        have hre_le : rho ^ (2 * t) * q₀ ≤
            Complex.re (star v ⬝ᵥ (intermittentRiccati (diagonal lam) C Q S₀ R γ k *ᵥ v)) := by
          have hlam_sq : lam i₁ ^ t * star (lam i₁) ^ t = ((rho ^ (2 * t) : ℝ) : ℂ) := by
            rw [← mul_pow, show star (lam i₁) = starRingEnd ℂ (lam i₁) from rfl,
              RCLike.mul_conj, ← hrho_eq]
            norm_cast; rw [← pow_mul, mul_comm 2 t]; rfl
          have h1 : star v ⬝ᵥ (((diagonal lam) ^ t * Q * ((diagonal lam)ᴴ ^ t)) *ᵥ v) =
              ((rho ^ (2 * t) : ℝ) : ℂ) * (star v ⬝ᵥ (Q *ᵥ v)) := by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hv1 t, dotProduct_mulVec,
              hv2 t, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              ← mul_assoc, hlam_sq]
          have hdiff := (le_iff.mp hleP).re_dotProduct_nonneg v
          rw [sub_mulVec, dotProduct_sub, map_sub, h1] at hdiff
          simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, sub_nonneg] at hdiff; exact hdiff
        have hpow_q := (pow_le_pow_left₀ (by positivity) hre_le q).trans
          (posSemidef_pow_re_quad_ge hP_psd hv_norm q)
        have htr_le : Complex.re (star v ⬝ᵥ
            ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q *ᵥ v)) ≤
            Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace := by
          calc Complex.re (star v ⬝ᵥ
                ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q *ᵥ v))
              ≤ Complex.re (((Complex.re
                  ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace : ℝ) : ℂ) *
                  (star v ⬝ᵥ v)) := by
                have hdiff :=
                  (le_iff.mp (posSemidef_le_re_trace_smul_one hPq_psd)).re_dotProduct_nonneg v
                rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
                  smul_eq_mul, map_sub, RCLike.re_to_complex, RCLike.re_to_complex,
                  sub_nonneg] at hdiff
                exact hdiff
            _ = Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace := by
                rw [Complex.re_ofReal_mul, dotProduct_star_self_eq_sum_norm_sq, hv_norm, mul_one]
        calc rho ^ (2 * q * t) * q₀ ^ q = (rho ^ (2 * t) * q₀) ^ q := by
              rw [mul_pow, ← pow_mul]; congr 1; ring_nf
          _ ≤ _ := hpow_q.trans htr_le
    have htr_nn : ∀ (k : ℕ) (γ : ℕ → Bool),
        0 ≤ Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace := fun k γ ↦ by
      have h := (posSemidef_pow (posSemidef_intermittentRiccati (diagonal lam) C hS₀.posSemidef
        hQ.posSemidef hR γ k) q).trace_nonneg
      rw [Complex.nonneg_iff] at h; exact h.1
    by_cases hp0 : p = 0
    · subst hp0
      have hrate : 1 < rho ^ (2 * q) := one_lt_pow₀ hrho_gt (by omega)
      obtain ⟨k, hk⟩ := (tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hrate).atTop_mul_const
        (pow_pos hq₀_pos q)) (B + 1)).exists
      let E₀ : Set (ℕ → Bool) := ⋂ i ∈ Finset.range (k + 1), (fun γ : ℕ → Bool ↦ γ i) ⁻¹' {false}
      have hE₀_meas : MeasurableSet E₀ := Finset.measurableSet_biInter _ fun i _ ↦
        (measurableSet_singleton false).preimage (measurable_pi_apply i)
      have hE₀_prob : μ.real E₀ = 1 := by
        rw [Measure.real_def, show μ E₀ = ∏ i ∈ Finset.range (k + 1),
          bernoulliBoolMeasure 0 {false} from by
            dsimp only [μ]; rw [bernoulliSeqMeasure_def]
            exact (isIIDSample_eval_bernoulliBoolMeasure hp).measure_biInter_preimage_eq_prod _
              fun _ _ ↦ measurableSet_singleton false]
        simp [bernoulliBoolMeasure_singleton_false]
      have hge_on : ∀ γ ∈ E₀, (rho ^ (2 * q)) ^ k * q₀ ^ q ≤
          Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1)) ^ q).trace :=
        fun γ hγ ↦ by
          have hP := trailing_false_ge_intermittentRiccati (diagonal lam) C hS₀.posSemidef
            hQ.posSemidef hR (t := 0) (j := k) fun i _ hi ↦ by
              simpa using Set.mem_iInter₂.mp hγ i (Finset.mem_range.mpr (by omega))
          rw [zero_add, add_comm 1 k] at hP
          simpa [← pow_mul] using hge_of_le (k + 1) k γ hP
      have hint_ge : (rho ^ (2 * q)) ^ k * q₀ ^ q ≤
          ∫ γ, Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1)) ^ q).trace ∂μ :=
        calc (rho ^ (2 * q)) ^ k * q₀ ^ q
            = ∫ _ in E₀, ((rho ^ (2 * q)) ^ k * q₀ ^ q) ∂μ := by simp [hE₀_prob]
          _ ≤ ∫ γ in E₀, Complex.re
                ((intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1)) ^ q).trace ∂μ :=
                setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ E₀))
                  (hint_tr (k + 1)).integrableOn hE₀_meas hge_on
          _ ≤ ∫ γ, Complex.re
                ((intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1)) ^ q).trace ∂μ :=
                setIntegral_le_integral (hint_tr (k + 1)) (ae_of_all μ fun γ ↦ htr_nn (k + 1) γ)
      linarith [hB (k + 1)]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
      have hconst_pos : 0 < p * q₀ ^ q := mul_pos hp_pos (pow_pos hq₀_pos q)
      have hconv_ge : 1 ≤ (1 - p) * rho ^ (2 * q) := by
        have h1 : (rho ^ (2 * q))⁻¹ ≤ 1 - p := by rw [← hpow_eq]; linarith
        calc 1 = (rho ^ (2 * q))⁻¹ * rho ^ (2 * q) :=
              (inv_mul_cancel₀ (pow_ne_zero _ hrho_pos.ne')).symm
          _ ≤ (1 - p) * rho ^ (2 * q) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hrho_pos.le _)
      obtain ⟨k, hk⟩ := exists_nat_gt (B / (p * q₀ ^ q))
      let E : Fin k → Set (ℕ → Bool) := fun j ↦
        (⋂ i ∈ Finset.Ico (k - 1 - j.1) k,
          (fun γ : ℕ → Bool ↦ γ i) ⁻¹' (if i = k - 1 - j.1 then {true} else {false}))
      have hE_meas : ∀ j : Fin k, MeasurableSet (E j) := fun j ↦
        Finset.measurableSet_biInter _ fun i _ ↦ MeasurableSet.preimage
          (by split_ifs <;> exact measurableSet_singleton _) (measurable_pi_apply i)
      have hE_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) E := fun j₁ _ j₂ _ hne ↦ by
        change Disjoint (E j₁) (E j₂); rw [Set.disjoint_left]; intro γ h1 h2
        have hsymm : ∀ a b : Fin k, a.1 < b.1 → γ ∈ E a → γ ∈ E b → False := fun a b hab ha hb ↦ by
          have hb_lt := b.2
          have hT : γ (k - 1 - a.1) = true := by
            simpa using Set.mem_iInter₂.mp ha (k - 1 - a.1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
          have hF : γ (k - 1 - a.1) = false := by
            have := Set.mem_iInter₂.mp hb (k - 1 - a.1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            simpa [show k - 1 - a.1 ≠ k - 1 - b.1 by omega] using this
          exact Bool.false_ne_true (hF.symm.trans hT)
        rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
        · exact hsymm j₁ j₂ hlt h1 h2
        · exact hne (Fin.ext heq)
        · exact hsymm j₂ j₁ hgt h2 h1
      have hE_prob : ∀ j : Fin k, μ.real (E j) = p * (1 - p) ^ j.1 := fun j ↦ by
        let t0 : ℕ := k - 1 - j.1
        have ht0_mem : t0 ∈ Finset.Ico t0 k := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        have hcard : ((Finset.Ico t0 k).erase t0).card = j.1 := by
          rw [Finset.card_erase_of_mem ht0_mem, Nat.card_Ico]; omega
        rw [Measure.real_def, show μ (E j) = ∏ i ∈ Finset.Ico t0 k,
          bernoulliBoolMeasure p (if i = t0 then {true} else {false}) from by
            dsimp only [μ]; rw [bernoulliSeqMeasure_def]
            exact (isIIDSample_eval_bernoulliBoolMeasure hp).measure_biInter_preimage_eq_prod _
              fun _ _ ↦ by split_ifs <;> exact measurableSet_singleton _,
          ← Finset.mul_prod_erase (Finset.Ico t0 k) _ ht0_mem,
          show (if t0 = t0 then ({true} : Set Bool) else {false}) = {true} by simp,
          bernoulliBoolMeasure_singleton_true]
        have hprod_f : (∏ i ∈ (Finset.Ico t0 k).erase t0,
            bernoulliBoolMeasure p (if i = t0 then {true} else {false})) =
            ENNReal.ofReal (1 - p) ^ j.1 := by
          rw [← hcard, ← Finset.prod_const]
          exact Finset.prod_congr rfl fun i hi ↦ by
            simp [(Finset.mem_erase.mp hi).1, bernoulliBoolMeasure_singleton_false]
        rw [hprod_f, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp.2), ← ENNReal.ofReal_mul hp.1,
          ENNReal.toReal_ofReal (mul_nonneg hp.1 (pow_nonneg (sub_nonneg.mpr hp.2) _))]
      have hge_on : ∀ j : Fin k, ∀ γ ∈ E j,
          rho ^ (2 * q * j.1) * q₀ ^ q ≤
            Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace :=
        fun j γ hγ ↦ by
          have hj_lt : j.1 < k := j.2
          have hP := trailing_false_ge_intermittentRiccati (diagonal lam) C hS₀.posSemidef
            hQ.posSemidef hR (t := k - 1 - j.1) (j := j.1) fun i h1 h2 ↦ by
              have hm := Set.mem_iInter₂.mp hγ i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              simpa [show i ≠ k - 1 - j.1 by omega] using hm
          rw [show k - 1 - j.1 + 1 + j.1 = k by omega] at hP
          exact hge_of_le k j.1 γ hP
      have hterm_ge : ∀ j : Fin k, p * q₀ ^ q ≤
          ∫ γ in E j, Complex.re
            ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace ∂μ := fun j ↦ by
        have h1 : (p * (1 - p) ^ j.1) * (rho ^ (2 * q * j.1) * q₀ ^ q) =
            (p * q₀ ^ q) * ((1 - p) * rho ^ (2 * q)) ^ j.1 := by rw [mul_pow, ← pow_mul]; ring
        calc p * q₀ ^ q ≤ (p * q₀ ^ q) * ((1 - p) * rho ^ (2 * q)) ^ j.1 :=
              le_mul_of_one_le_right hconst_pos.le (one_le_pow₀ hconv_ge)
          _ = ∫ _ in E j, (rho ^ (2 * q * j.1) * q₀ ^ q) ∂μ := by
              rw [← h1]; simp [hE_prob j, mul_comm]
          _ ≤ ∫ γ in E j, Complex.re
                ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace ∂μ :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ (E j)))
                (hint_tr k).integrableOn (hE_meas j) (hge_on j)
      have hsum_le : (k : ℝ) * (p * q₀ ^ q) ≤
          ∫ γ, Complex.re ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace ∂μ :=
        calc (k : ℝ) * (p * q₀ ^ q)
            = ∑ _j : Fin k, p * q₀ ^ q := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ j : Fin k, ∫ γ in E j, Complex.re
                ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace ∂μ :=
                Finset.sum_le_sum fun j _ ↦ hterm_ge j
          _ = ∫ γ in ⋃ j ∈ Finset.univ, E j, Complex.re
                ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace ∂μ :=
                (integral_biUnion_finset Finset.univ (fun j _ ↦ hE_meas j) hE_disj
                  (fun j _ ↦ (hint_tr k).integrableOn)).symm
          _ ≤ ∫ γ, Complex.re
                ((intermittentRiccati (diagonal lam) C Q S₀ R γ k) ^ q).trace ∂μ :=
                setIntegral_le_integral (hint_tr k) (ae_of_all μ fun γ ↦ htr_nn k γ)
      linarith [(div_lt_iff₀ hconst_pos).mp hk, hB k]
  refine ⟨⟨?_, fun hgt ↦ hupper hgt⟩, ⟨?_, fun hgt ↦ ?_⟩⟩
  · rintro ⟨M, hM⟩; by_contra! hle
    exact hlower hle ⟨Complex.re M.trace, fun k ↦ by
      rw [htr_comm k]; have hdiff := (le_iff.mp (hM k)).trace_nonneg
      rw [Complex.nonneg_iff, Matrix.trace_sub, Complex.sub_re] at hdiff; linarith [hdiff.1]⟩
  · rintro ⟨B, hB⟩; by_contra! hle; exact hlower hle ⟨B, hB⟩
  · obtain ⟨M, hM⟩ := hupper hgt
    refine ⟨Complex.re M.trace, fun k ↦ ?_⟩
    rw [htr_comm k]; have hdiff := (le_iff.mp (hM k)).trace_nonneg
    rw [Complex.nonneg_iff, Matrix.trace_sub, Complex.sub_re] at hdiff; linarith [hdiff.1]

/-- Counterexample at `q = 0` for the higher-moment threshold: for the `1 × 1` system
`A = diag(2), C = Q = S₀ = R = 1` at `p = 0`, `P_k^0 = 1` is uniformly bounded in expectation and
trace even though `0 = p ≯ 1 - |2|^{-2·0} = 0`. -/
theorem highmoments_zero_counterexample :
    let lam : Fin 1 → ℂ := fun _ ↦ (2 : ℂ)
    let rho : ℝ := Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)
    (∀ i : Fin 1, 1 < ‖lam i‖) ∧ IsNonDegenerateSystem lam (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ (1 - rho ^ (-(2 * (0 : ℝ))) < 0) ∧
      (open scoped Matrix.Norms.Elementwise in
        ∃ M : Matrix (Fin 1) (Fin 1) ℂ, ∀ k : ℕ,
          (∫ γ, (intermittentRiccati (diagonal lam) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 1 γ k) ^ 0
            ∂(bernoulliSeqMeasure 0)) ≤ M) ∧
      (∃ B : ℝ, ∀ k : ℕ,
        (∫ γ, Complex.re
          ((intermittentRiccati (diagonal lam) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 1 γ k) ^ 0).trace
          ∂(bernoulliSeqMeasure 0)) ≤ B) := by
  intro lam rho
  have hunst : ∀ i : Fin 1, 1 < ‖lam i‖ := fun i ↦ by fin_cases i; norm_num [lam]
  have hprob : IsProbabilityMeasure (bernoulliSeqMeasure 0) :=
    isProbabilityMeasure_bernoulliSeqMeasure ⟨le_rfl, zero_le_one⟩
  refine ⟨hunst, isNonDegenerateSystem_fin1_one lam, PosDef.one, ⟨le_rfl, zero_le_one⟩,
    by norm_num, ?_, ?_⟩
  · open scoped Matrix.Norms.Elementwise in
    refine ⟨1, fun k ↦ ?_⟩; simp [integral_const, Measure.real_def]
  · refine ⟨1, fun k ↦ ?_⟩; simp [pow_zero, integral_const, Measure.real_def]

/-- Counterexample distinguishing `p_c > 1 - |\lambda_1|^{-2q}` from `p > 1 - |\lambda_1|^{-2q}`:
for `A = diag(2), C = Q = S₀ = R = 1` and `q = 2`, `p_c = 3 / 4 ≤ 15 / 16 = 1 - |2|^{-4}`, yet at
`p = 31 / 32`, `\mathbb{E}[P_k^2]` is uniformly bounded in Loewner order and trace. -/
theorem highmoments_pc_vs_p_counterexample :
    let lam : Fin 1 → ℂ := fun _ ↦ (2 : ℂ)
    let rho : ℝ := Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)
    let p_c : ℝ := criticalArrivalProb (diagonal lam) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 1
    (∀ i : Fin 1, 1 < ‖lam i‖) ∧ IsNonDegenerateSystem lam (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef ∧
      p_c = 3 / 4 ∧ ¬ (1 - rho ^ (-(2 * (2 : ℝ))) < p_c) ∧
      (open scoped Matrix.Norms.Elementwise in
        ∃ M : Matrix (Fin 1) (Fin 1) ℂ, ∀ k : ℕ,
          (∫ γ, (intermittentRiccati (diagonal lam) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 1 γ k) ^ 2
            ∂(bernoulliSeqMeasure (31 / 32))) ≤ M) ∧
      (∃ B : ℝ, ∀ k : ℕ,
        (∫ γ, Complex.re
          ((intermittentRiccati (diagonal lam) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 1 γ k) ^ 2).trace
          ∂(bernoulliSeqMeasure (31 / 32))) ≤ B) := by
  intro lam rho p_c
  have hunst : ∀ i : Fin 1, 1 < ‖lam i‖ := fun i ↦ by fin_cases i; norm_num [lam]
  have hnd := isNonDegenerateSystem_fin1_one lam
  have hrho : rho = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by norm_num [lam]) ?_
    have h2 : (2 : ℝ) ≤ ‖lam 0‖ := by norm_num [lam]
    exact h2.trans (Finset.le_sup' (fun i : Fin 1 ↦ ‖lam i‖) (Finset.mem_univ (0 : Fin 1)))
  have hthm := theorem_bound lam hunst 1 hnd PosDef.one PosDef.one PosDef.one
  have hpc_eq : p_c = 3 / 4 := by
    dsimp only [p_c]; rw [hthm.1]; change 1 - rho⁻¹ ^ 2 = 3 / 4; rw [hrho]; norm_num
  have hrpow : (1 - rho ^ (-(2 * (2 : ℝ))) : ℝ) = 15 / 16 := by
    rw [hrho, show -(2 * (2 : ℝ)) = (-4 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hhm := corollary_highmoments lam hunst 1 hnd PosDef.one PosDef.one PosDef.one
    (p := 31 / 32) ⟨by norm_num, by norm_num⟩ (q := 2) (by norm_num)
  have hgt : 1 - rho ^ (-(2 * (2 : ℝ))) < 31 / 32 := by rw [hrpow]; norm_num
  refine ⟨hunst, hnd, PosDef.one, hpc_eq, ?_, hhm.1.mpr hgt, hhm.2.mpr hgt⟩
  rw [hpc_eq, hrpow]; norm_num

end GeneralIneqAndHighMoments

/-! ### 4. General Non-Degenerate Critical Value -/

section CritNonDeg

private lemma isNonDegenerateSystem_block_smul {n m : Type*} [Finite n]
    {lam : n → ℂ} {C : Matrix m n ℂ} (hnd : IsUnstableCritNonDegenerateSystem lam C)
    {ℐ : Finset n} (hℐ : ∀ i ∈ ℐ, 1 ≤ ‖lam i‖) {α : ℝ} (hα : 0 < α) :
    IsNonDegenerateSystem (fun i : ℐ ↦ (α : ℂ) * lam i.1) (blockObs C ℐ) := by
  classical
  have := Fintype.ofFinite n
  rw [isNonDegenerateSystem_iff]; intro 𝒥 h𝒥; rw [isEquiblock_iff] at h𝒥
  let 𝒥' : Finset n := 𝒥.image Subtype.val
  have h𝒥'_eq : IsEquiblock lam 𝒥' := by
    rw [isEquiblock_iff]; intro a' ha' b' hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    have h1 := h𝒥 a ha b hb
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le] at h1
    exact mul_left_cancel₀ hα.ne' h1
  have h𝒥'_ge : ∀ x ∈ 𝒥', 1 ≤ ‖lam x‖ := fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hℐ a.1 a.2
  have hobs := hnd 𝒥' h𝒥'_eq h𝒥'_ge
  rw [isOneStepObservable_iff] at hobs ⊢
  intro x y hxy
  have hb_mem : ∀ b : 𝒥', b.1 ∈ ℐ := fun b ↦
    (Finset.mem_image.mp b.2).choose_spec.2 ▸ (Finset.mem_image.mp b.2).choose.2
  have hb_memJ : ∀ b : 𝒥', (⟨b.1, hb_mem b⟩ : ℐ) ∈ 𝒥 := fun b ↦ by
    have hsp := (Finset.mem_image.mp b.2).choose_spec
    have heq : (⟨b.1, hb_mem b⟩ : ℐ) = (Finset.mem_image.mp b.2).choose := Subtype.ext hsp.2.symm
    exact heq ▸ hsp.1
  let φ : 𝒥 ≃ 𝒥' :=
    { toFun := fun a ↦ ⟨a.1.1, Finset.mem_image_of_mem _ a.2⟩
      invFun := fun b ↦ ⟨⟨b.1, hb_mem b⟩, hb_memJ b⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmul : ∀ (v : 𝒥 → ℂ) (r : m),
      ((blockObs C 𝒥') *ᵥ (v ∘ φ.symm)) r = ((blockObs (blockObs C ℐ) 𝒥) *ᵥ v) r :=
    fun v r ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact (Fintype.sum_equiv φ (fun a ↦ blockObs (blockObs C ℐ) 𝒥 r a * v a)
        (fun b ↦ blockObs C 𝒥' r b * (v ∘ φ.symm) b) fun a ↦ by
          simp [blockObs_apply, φ]).symm
  have hxy' : (blockObs C 𝒥') *ᵥ (x ∘ φ.symm) = (blockObs C 𝒥') *ᵥ (y ∘ φ.symm) := by
    ext r; rw [hmul x r, hmul y r, congrFun hxy r]
  have heq := hobs hxy'; ext a; simpa using congrFun heq (φ a)

/-- **Diagonal critical arrival probability under unstable/critically-stable non-degeneracy**:
for a complex-detectable diagonal system `(diagonal lam, C)` whose unstable and critically stable
equiblocks (`1 ≤ ‖lam i‖`) are one-step observable,
`normalizedCriticalProb (diagonal lam) C = if 1 < rho then 1 - rho⁻¹ ^ 2 else 0`
(and `criticalArrivalProb = if 1 < rho then 1 - rho⁻¹ ^ 2 else 0` for all `Q, S₀, R > 0`, agreeing
with `max (1 - rho⁻¹ ^ 2) 0` whenever `rho ≠ 0`). -/
theorem theorem_critnondeg_diagonal {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] (lam : n → ℂ) (C : Matrix m n ℂ)
    (hdet : IsComplexDetectable (diagonal lam) C)
    (hnd : IsUnstableCritNonDegenerateSystem lam C) :
    let rho : ℝ := Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)
    normalizedCriticalProb (diagonal lam) C = (if 1 < rho then 1 - rho⁻¹ ^ 2 else 0) ∧
    (∀ {Q S₀ : Matrix n n ℂ} {R : Matrix m m ℂ}, Q.PosDef → S₀.PosDef → R.PosDef →
      criticalArrivalProb (diagonal lam) C Q S₀ R =
        if 1 < rho then 1 - rho⁻¹ ^ 2 else 0) ∧
    (rho ≠ 0 → normalizedCriticalProb (diagonal lam) C = max (1 - rho⁻¹ ^ 2) 0) ∧
    (rho ≠ 0 → ∀ {Q S₀ : Matrix n n ℂ} {R : Matrix m m ℂ}, Q.PosDef → S₀.PosDef → R.PosDef →
      criticalArrivalProb (diagonal lam) C Q S₀ R = max (1 - rho⁻¹ ^ 2) 0) := by
  intro rho
  let ℐ : Finset n := Finset.univ.filter fun i ↦ 1 ≤ ‖lam i‖
  let A₁₂ : Matrix ℐ ℐ ℂ := blockMatrix (diagonal lam) ℐ
  let C₁₂ : Matrix m ℐ ℂ := blockObs C ℐ
  have hrelax := theorem_relaxation lam C hdet
  have hncp : normalizedCriticalProb (diagonal lam) C =
      if 1 < rho then 1 - rho⁻¹ ^ 2 else 0 := by
    by_cases hℐ_ne : ℐ.Nonempty
    · have : Nonempty ℐ := Finset.Nonempty.to_subtype hℐ_ne
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : n ↦ ‖lam i‖)
      have hrho_eq : rho = ‖lam j₀‖ := hj₀
      obtain ⟨i₀, hi₀⟩ := hℐ_ne
      have hi₀_ge : 1 ≤ ‖lam i₀‖ := (Finset.mem_filter.mp hi₀).2
      have hrho_ge1 : 1 ≤ rho :=
        hi₀_ge.trans (Finset.le_sup' (fun i : n ↦ ‖lam i‖) (Finset.mem_univ i₀))
      have hj₀_mem : j₀ ∈ ℐ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hrho_eq ▸ hrho_ge1⟩
      let g : ℝ → ℝ := fun α ↦ normalizedCriticalProb ((α : ℂ) • A₁₂) C₁₂
      have hg_eq : ∀ α : ℝ, 1 < α → g α = 1 - (α * rho)⁻¹ ^ 2 := fun α hα ↦ by
        have hα0 : 0 < α := zero_lt_one.trans hα
        let lam_α : ℐ → ℂ := fun i ↦ (α : ℂ) * lam i.1
        have hA_eq : (α : ℂ) • A₁₂ = diagonal lam_α := by
          dsimp only [A₁₂]; rw [blockMatrix_diagonal]
          ext a b; by_cases hab : a = b <;> simp [hab, lam_α]
        have hunst_α : ∀ i : ℐ, 1 < ‖lam_α i‖ := fun i ↦ by
          have hi : 1 ≤ ‖lam i.1‖ := (Finset.mem_filter.mp i.2).2
          simpa [lam_α, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le] using
            one_lt_mul_of_lt_of_le hα hi
        have hnd_α : IsNonDegenerateSystem lam_α C₁₂ :=
          isNonDegenerateSystem_block_smul hnd (fun i hi ↦ (Finset.mem_filter.mp hi).2) hα0
        have hrho_α : Finset.univ.sup' Finset.univ_nonempty (‖lam_α ·‖) = α * rho := by
          refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
          · have hi : ‖lam i.1‖ ≤ rho :=
              Finset.le_sup' (fun k : n ↦ ‖lam k‖) (Finset.mem_univ i.1)
            simpa [lam_α, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le] using
              mul_le_mul_of_nonneg_left hi hα0.le
          · calc α * rho = ‖lam_α ⟨j₀, hj₀_mem⟩‖ := by
                  simp [lam_α, Complex.norm_real, Real.norm_of_nonneg hα0.le, hrho_eq]
              _ ≤ Finset.univ.sup' Finset.univ_nonempty (‖lam_α ·‖) :=
                  Finset.le_sup' (fun i : ℐ ↦ ‖lam_α i‖) (Finset.mem_univ _)
        have hthm := theorem_bound lam_α hunst_α C₁₂ hnd_α PosDef.one PosDef.one PosDef.one
        dsimp only [g]; rw [hA_eq, normalizedCriticalProb_def, hthm.1, hrho_α]
      have hlim_rhs : Tendsto (fun α : ℝ ↦ 1 - (α * rho)⁻¹ ^ 2) (𝓝[>] (1 : ℝ))
          (𝓝 (1 - rho⁻¹ ^ 2)) := by
        have hcont : ContinuousAt (fun α : ℝ ↦ 1 - (α * rho)⁻¹ ^ 2) 1 :=
          ContinuousAt.sub continuousAt_const ((ContinuousAt.inv₀
            (continuousAt_id.mul continuousAt_const) (by simp; linarith)).pow 2)
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_g : Tendsto (fun α : ℝ ↦ 1 - (α * rho)⁻¹ ^ 2) (𝓝[>] (1 : ℝ))
          (𝓝 (sInf (g '' Set.Ioi 1))) :=
        hrelax.2.2.1.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ hg_eq α hα)
      have hle_ub : normalizedCriticalProb (diagonal lam) C ≤ 1 - rho⁻¹ ^ 2 :=
        (tendsto_nhds_unique hlim_g hlim_rhs) ▸ hrelax.2.2.2
      by_cases hgt : 1 < rho
      · simp only [hgt, ↓reduceIte]
        have hspec : lam j₀ ∈ spectrum ℂ (diagonal lam) := by
          rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
          intro hu
          have hdet0 : (lam j₀ • (1 : Matrix n n ℂ) - diagonal lam).det = 0 := by
            rw [show lam j₀ • (1 : Matrix n n ℂ) - diagonal lam =
                diagonal (fun i ↦ lam j₀ - lam i) by
              ext a b; by_cases hab : a = b <;> simp [hab], det_diagonal]
            exact Finset.prod_eq_zero (Finset.mem_univ j₀) (sub_self _)
          exact (hdet0 ▸ hu).ne_zero rfl
        exact le_antisymm hle_ub (hrho_eq ▸
          sinopoli_lower_bound_normalized_complex (diagonal lam) C hdet hspec (hrho_eq ▸ hgt))
      · simp only [hgt, ↓reduceIte]
        have hrho1 : rho = 1 := le_antisymm (not_lt.mp hgt) hrho_ge1
        rw [hrho1, inv_one, one_pow, sub_self] at hle_ub
        exact le_antisymm hle_ub (criticalArrivalProb_nonneg _ _ _ _ _)
    · have hnot_lt : ¬ (1 < rho) := by
        push Not; refine Finset.sup'_le _ _ fun i _ ↦ ?_
        by_contra! hgt; exact hℐ_ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt.le⟩⟩
      simp only [hnot_lt, ↓reduceIte]; rw [hrelax.1]
      have hℐ_empty : ℐ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hℐ_ne
      have : IsEmpty ℐ := ⟨fun x ↦ Finset.notMem_empty x.1 (hℐ_empty ▸ x.2)⟩
      have hbdd0 : IsExpectedRiccatiBounded A₁₂ C₁₂ 1 1 1 0 :=
        ⟨0, PosSemidef.zero, fun k ↦ by
          rw [Subsingleton.elim (0 - expectedIntermittentRiccati A₁₂ C₁₂ 1 1 1 0 k) 0]
          exact PosSemidef.zero⟩
      have hle0 : normalizedCriticalProb A₁₂ C₁₂ ≤ 0 := by
        rw [normalizedCriticalProb_def, criticalArrivalProb_def]
        exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨⟨le_rfl, zero_le_one⟩, hbdd0⟩
      exact le_antisymm hle0 (criticalArrivalProb_nonneg _ _ _ _ _)
  have hmax : rho ≠ 0 → (if 1 < rho then 1 - rho⁻¹ ^ 2 else 0) = max (1 - rho⁻¹ ^ 2) 0 := by
    intro hne
    have hrho_pos : 0 < rho := lt_of_le_of_ne (Finset.le_sup' (fun i ↦ ‖lam i‖)
      (Finset.mem_univ (Classical.arbitrary n)) |>.trans' (norm_nonneg _)) hne.symm
    by_cases hgt : 1 < rho
    · simp only [hgt, ↓reduceIte]; rw [max_eq_left]
      have h1 : rho⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      nlinarith [inv_nonneg.mpr hrho_pos.le]
    · simp only [hgt, ↓reduceIte]; rw [max_eq_right]
      have h1 : 1 ≤ rho⁻¹ := (one_le_inv₀ hrho_pos).mpr (not_lt.mp hgt)
      linarith [one_le_pow₀ h1 (n := 2)]
  exact ⟨hncp, fun {_ _ _} hQ hS₀ hR ↦
      (theorem_independent (diagonal lam) C hQ hS₀ hR).1.trans hncp,
    fun hne ↦ hncp.trans (hmax hne),
    fun hne {_ _ _} hQ hS₀ hR ↦
      ((theorem_independent (diagonal lam) C hQ hS₀ hR).1.trans hncp).trans (hmax hne)⟩

/-- **Critical arrival probability for general complex-diagonalizable non-degenerate systems**:
if `(A, C)` is detectable with `Q, S₀, R > 0`, `A` complexifies to `V * diagonal lam * V⁻¹`, and
`(lam, C * V)` is non-degenerate on all unstable and critically stable equiblocks, then
`criticalArrivalProb A C Q S₀ R = if 1 < rho then 1 - rho⁻¹ ^ 2 else 0` (and
`max (1 - rho⁻¹ ^ 2) 0` whenever `0 < rho`), where `rho = \max_i ‖lam i‖`. -/
theorem theorem_critnondeg {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (hdet : IsDetectable A C) {V : Matrix n n ℂ} {lam : n → ℂ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam)
    {Q S₀ : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef)
    (hnd : IsUnstableCritNonDegenerateSystem lam (C.map Complex.ofRealHom * V)) :
    let rho : ℝ := Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)
    criticalArrivalProb A C Q S₀ R = (if 1 < rho then 1 - rho⁻¹ ^ 2 else 0) ∧
    (0 < rho → criticalArrivalProb A C Q S₀ R = max (1 - rho⁻¹ ^ 2) 0) := by
  intro rho
  have hdet_diag : IsComplexDetectable (diagonal lam) (C.map Complex.ofRealHom * V) :=
    (isComplexDiagonalizable_isComplexDetectable_iff hV hdiag
      (C.map Complex.ofRealHom)).2.mp (isDetectable_isComplexDetectable hdet)
  have hdiag_thm := theorem_critnondeg_diagonal lam (C.map Complex.ofRealHom * V) hdet_diag hnd
  have heq : criticalArrivalProb A C Q S₀ R =
      normalizedCriticalProb (diagonal lam) (C.map Complex.ofRealHom * V) := by
    rw [(theorem_independent A C hQ hS₀ hR).1,
      normalizedCriticalProb_eq_diagonal_of_isComplexDiagonalizable C hV hdiag]
  exact ⟨heq.trans hdiag_thm.1, fun hpos ↦ heq.trans (hdiag_thm.2.2.1 hpos.ne')⟩

end CritNonDeg

end Papers.arxiv_1005_2442
