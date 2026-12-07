module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Peter Richtárik, "Shifted
   Compression Framework: Generalizations and Improvements", arXiv:2206.10452 (v1),
   https://arxiv.org/abs/2206.10452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_10452.MetaAlgorithm

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Independence.Integration

/-!
# Gradient Descent with Compressed Iterates (`GDCI` and `VR-GDCI`)

Formalization of Distributed Gradient Descent with Compressed Iterates (`GDCI`, Theorem 5) and
Variance-Reduced Gradient Descent with Compressed Iterates (`VR-GDCI`, Algorithm 2 and Theorem 6)
from Shulgin and Richtárik, *Shifted Compression Framework: Generalizations and Improvements*
(`arXiv:2206.10452v1`), proved under standard Lean axioms.

## Main declarations

- **GDCI (`\label{eq:distributed_gdci}`, Theorem 5)**:
  `Papers.arxiv_2206_10452.gdciStep`,
  `Papers.arxiv_2206_10452.gdciStep_eq_iterateShifted`,
  `Papers.arxiv_2206_10452.gdciTraj`,
  `Papers.arxiv_2206_10452.integral_norm_gdciEstimator_sub_grad_sq_le`,
  `Papers.arxiv_2206_10452.integral_norm_gdciStep_sub_sq_le`,
  `Papers.arxiv_2206_10452.gdci_general_convergence`,
  `Papers.arxiv_2206_10452.gdci_convergence`,
  `Papers.arxiv_2206_10452.gdci_tight_gamma_exists`.
- **VR-GDCI (Algorithm 2, Theorem 6)**:
  `Papers.arxiv_2206_10452.vrGdciStep`,
  `Papers.arxiv_2206_10452.vrGdciStep_master_shift_invariant`,
  `Papers.arxiv_2206_10452.vrGdciTraj`,
  `Papers.arxiv_2206_10452.vrGdciSigma`,
  `Papers.arxiv_2206_10452.vrGdciLyapunov`,
  `Papers.arxiv_2206_10452.integral_norm_vrGdci_estimator_sub_sq_le`,
  `Papers.arxiv_2206_10452.integral_vrGdciSigma_step_le`,
  `Papers.arxiv_2206_10452.integral_vrGdciLyapunov_step_le`,
  `Papers.arxiv_2206_10452.vrGdci_convergence`,
  `Papers.arxiv_2206_10452.vrGdci_tight_gamma_exists`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10452v1`):
- Distributed `GDCI` update and shifted reformulation (`arxiv.tex:519-537`, `1083-1089`):
  `gdciStep`, `gdciStep_eq_iterateShifted`, `gdciTraj`.
- Theorem 5 (`\label{thm:gdci}`, `arxiv.tex:552-567`, `1093-1176`):
  `integral_norm_gdciEstimator_sub_grad_sq_le`, `integral_norm_gdciStep_sub_sq_le`,
  `gdci_general_convergence`, `gdci_convergence`, `gdci_tight_gamma_exists`.
- Algorithm 2 (`\label{alg:vr_gdci}`, `arxiv.tex:1184-1219`):
  `vrGdciStep`, `vrGdciStep_master_shift_invariant`, `vrGdciTraj`.
- Theorem 6 (`\label{thm:vr_gdci}`, `arxiv.tex:1221-1342`):
  `vrGdciSigma`, `vrGdciLyapunov`, `integral_norm_vrGdci_estimator_sub_sq_le`,
  `integral_vrGdciSigma_step_le`, `integral_vrGdciLyapunov_step_le`,
  `vrGdci_convergence`, `vrGdci_tight_gamma_exists`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 5's missing lower bound $\mu^{-1} \le \gamma$
and Theorem 6's missing local convexity/smoothness assumptions, missing lower bound
$\mu^{-1} \le \gamma$, and extraneous $\|x^0 - x^\star\|^2$ factor.
-/

public section

open MeasureTheory ProbabilityTheory Optimization Set
open scoped BigOperators ENNReal InnerProductSpace NNReal unitInterval

namespace Papers.arxiv_2206_10452

section SharedHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem le_of_strongConvexOn_of_isLSmooth [Nontrivial H] {μ L : ℝ} {f : H → ℝ}
    (hf_sc : StrongConvexOn univ μ f) (hf_sm : IsLSmooth L f) : μ ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have h1 := (isStronglyConvex_iff_tangent_le hf_sm.differentiable).mp hf_sc x y
  have h2 := hf_sm.quad_upper x y
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  nlinarith

private theorem avg_localGradientMap_eq {n : ℕ} [NeZero n] (f : Fin n → H → ℝ)
    (hf : ∀ i, Differentiable ℝ (f i)) (γ : ℝ) (x : H) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, localGradientMap (f i) γ x =
      x - γ • gradient (TauCeti.finiteSumObj f) x := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp_rw [localGradientMap_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n x, smul_sub, ← Finset.smul_sum, smul_smul,
    inv_mul_cancel₀ hn, one_smul, gradient_finiteSumObj hf x, smul_comm]

private theorem sum_norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (a b c : Fin n → E) :
    ∑ i : Fin n, ‖a i - b i‖ ^ 2 ≤
      2 * ∑ i : Fin n, ‖a i - c i‖ ^ 2 + 2 * ∑ i : Fin n, ‖b i - c i‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show a i - b i = (a i - c i) - (b i - c i) by abel]
  exact norm_sub_sq_le_two_mul _ _

private theorem tight_gamma_exists {n : ℕ} [NeZero n] {k ω Lf Lmax μ η : ℝ}
    (hk : 0 ≤ k) (hω : 0 ≤ ω) (hμ : 0 < μ) (hLf : μ ≤ Lf) (hLmax : μ ≤ Lmax) (hη0 : 0 < η)
    (hη : η ≤ (Lf / μ + k * ω / (n : ℝ) * (Lmax / μ - 1))⁻¹) :
    μ⁻¹ ≤ μ⁻¹ ∧ μ⁻¹ ≤ (1 + k * ω * η / (n : ℝ)) / (η * (Lf + k * Lmax * ω / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hden1 : 0 < Lf / μ + k * ω / (n : ℝ) * (Lmax / μ - 1) := by
    have h1 : 1 ≤ Lf / μ := (one_le_div hμ).mpr hLf
    have h2 : 0 ≤ Lmax / μ - 1 := sub_nonneg.mpr ((one_le_div hμ).mpr hLmax)
    have h3 : 0 ≤ k * ω / (n : ℝ) := by positivity
    nlinarith
  have hη_mul : η * (Lf / μ + k * ω / (n : ℝ) * (Lmax / μ - 1)) ≤ 1 := by
    simpa [inv_mul_cancel₀ hden1.ne'] using mul_le_mul_of_nonneg_right hη hden1.le
  have hLf_pos : 0 < Lf := hμ.trans_le hLf
  have hLmax_pos : 0 < Lmax := hμ.trans_le hLmax
  have hden2 : 0 < η * (Lf + k * Lmax * ω / (n : ℝ)) := by
    have : 0 ≤ k * Lmax * ω / (n : ℝ) := by positivity
    positivity
  refine ⟨le_rfl, (le_div_iff₀ hden2).mpr ?_⟩
  rw [inv_mul_le_iff₀ hμ]
  have hmul := mul_le_mul_of_nonneg_right hη_mul hμ.le
  have halg1 : η * (Lf / μ + k * ω / (n : ℝ) * (Lmax / μ - 1)) * μ =
      η * (Lf + k * Lmax * ω / (n : ℝ)) - k * η * ω * μ / (n : ℝ) := by
    field_simp [hμ.ne', hn_pos.ne']; ring
  have halg2 : (1 + k * ω * η / (n : ℝ)) * μ = μ + k * η * ω * μ / (n : ℝ) := by ring
  linarith

omit [CompleteSpace H] in
private theorem memLp_pi_avg_sub {n : ℕ} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (v : Fin n → H) :
    MemLp (fun ξ : ∀ i, Ξ i ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i))
      2 (Measure.pi μP) :=
  (memLp_finsetSum Finset.univ fun i _ ↦
    ((hQ i).memLp_sub (v i)).comp_measurePreserving
      (measurePreserving_eval μP i)).const_smul (n : ℝ)⁻¹

omit [CompleteSpace H] in
private theorem integral_pi_avg_sub_eq_zero {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (v : Fin n → H) :
    ∫ ξ : ∀ i, Ξ i, (n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i) ∂(Measure.pi μP) = 0 := by
  have hint : ∀ i : Fin n,
      Integrable (fun ξ : ∀ j, Ξ j ↦ Q i (ξ i) (v i) - v i) (Measure.pi μP) := fun i ↦
    (((hQ i).memLp_sub (v i)).comp_measurePreserving
      (measurePreserving_eval μP i)).integrable one_le_two
  rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hzero : ∀ i : Fin n,
      ∫ ξ : ∀ j, Ξ j, (Q i (ξ i) (v i) - v i) ∂(Measure.pi μP) = 0 := fun i ↦
    (integral_comp_eval ((hQ i).memLp_sub (v i)).aestronglyMeasurable).trans
      ((hQ i).integral_sub_eq_zero (v i))
  simp [hzero]

private theorem integral_pi_norm_avg_sub_sq_le {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (v : Fin n → H) :
    ∫ ξ : ∀ i, Ξ i, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i)‖ ^ 2 ∂(Measure.pi μP) ≤
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω * ‖v i‖ ^ 2 := by
  let P : Measure (∀ i, Ξ i) := Measure.pi μP
  let b : Fin n → (∀ i, Ξ i) → H := fun i ξ ↦ Q i (ξ i) (v i) - v i
  have hb_mem : ∀ i : Fin n, MemLp (b i) 2 P := fun i ↦
    ((hQ i).memLp_sub (v i)).comp_measurePreserving (measurePreserving_eval μP i)
  have hb_zero : ∀ i : Fin n, ∫ ξ, b i ξ ∂P = 0 := fun i ↦
    (integral_comp_eval ((hQ i).memLp_sub (v i)).aestronglyMeasurable).trans
      ((hQ i).integral_sub_eq_zero (v i))
  have hcross : ∀ {i j : Fin n}, i ≠ j → ∫ ξ, ⟪b i ξ, b j ξ⟫_ℝ ∂P = 0 := by
    intro i j hij
    have hind : (fun ξ : ∀ k, Ξ k ↦ ξ i) ⟂ᵢ[P] (fun ξ ↦ ξ j) :=
      (iIndepFun_pi (μ := μP) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hij
    have hi : Integrable (fun z ↦ Q i z (v i) - v i) (P.map (Function.eval i)) := by
      rw [(measurePreserving_eval μP i).map_eq]; exact (hQ i).integrable_sub (v i)
    have hj : Integrable (fun z ↦ Q j z (v j) - v j) (P.map (Function.eval j)) := by
      rw [(measurePreserving_eval μP j).map_eq]; exact (hQ j).integrable_sub (v j)
    have hb := hind.integral_bilin_comp_comp (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable hi hj (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
    simp only [P, innerSL_apply_apply ℝ] at hb
    change ∫ ξ, ⟪b i ξ, b j ξ⟫_ℝ ∂(Measure.pi μP) = 0
    rw [hb, hb_zero i, hb_zero j, inner_zero_left]
  have hint : ∀ i j : Fin n, Integrable (fun ξ ↦ ⟪b i ξ, b j ξ⟫_ℝ) P := fun i j ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hb_mem i) (hb_mem j))
  have hexp : ∀ ξ : ∀ i, Ξ i, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i)‖ ^ 2 =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ⟪b i ξ, b j ξ⟫_ℝ := fun ξ ↦ by
    change ‖(n : ℝ)⁻¹ • ∑ i : Fin n, b i ξ‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp_rw [inner_sum]
  rw [show (fun ξ : ∀ i, Ξ i ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i)‖ ^ 2) =
      fun ξ ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ⟪b i ξ, b j ξ⟫_ℝ from funext hexp]
  change ∫ ξ, ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ⟪b i ξ, b j ξ⟫_ℝ ∂P ≤ _
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (sq_nonneg _))
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j,
    Finset.sum_eq_single i (fun j _ hji ↦ hcross hji.symm) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp_rw [real_inner_self_eq_norm_sq]
  let fi : Ξ i → ℝ := fun z ↦ ‖Q i z (v i) - v i‖ ^ 2
  change ∫ ξ, fi (ξ i) ∂P ≤ _
  rw [integral_comp_eval (f := fi) (((hQ i).memLp_sub (v i)).aestronglyMeasurable.norm.pow 2)]
  exact (hQ i).integral_norm_sub_sq_le (v i)

private theorem integral_shifted_step_sub_sq_le {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω Lf μ η γ : ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hf : ∀ i, Differentiable ℝ (f i)) (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hη : 0 ≤ η) (hγ : 0 ≤ γ) {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (x : H) (v : Fin n → H) :
    ∫ ξ : ∀ i, Ξ i,
        ‖(x - (η * γ) • gradient (TauCeti.finiteSumObj f) x) +
          η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i)) - xStar‖ ^ 2
        ∂(Measure.pi μP) ≤
      (1 - η * γ * μ) * ‖x - xStar‖ ^ 2 -
        2 * η * γ * (1 - η * γ * Lf) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        ω * η ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  let P : Measure (∀ i, Ξ i) := Measure.pi μP
  let m : H := x - (η * γ) • gradient (TauCeti.finiteSumObj f) x
  let X : (∀ i, Ξ i) → H := fun ξ ↦ m + η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i))
  have hX_mem : MemLp X 2 P := (memLp_const m).add ((memLp_pi_avg_sub hQ v).const_smul η)
  have hX_mean : ∫ ξ, X ξ ∂P = m := by
    have hint_err : Integrable (fun ξ : ∀ i, Ξ i ↦
        η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i))) P :=
      ((memLp_pi_avg_sub hQ v).const_smul η).integrable one_le_two
    change ∫ ξ, (m + η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i))) ∂P = m
    rw [integral_add (integrable_const m) hint_err, integral_const, probReal_univ, one_smul,
      integral_smul, integral_pi_avg_sub_eq_zero hQ v, smul_zero, add_zero]
  have hvar := integral_norm_sub_sq_eq_variance_add hX_mem xStar
  rw [hX_mean] at hvar
  have herr_int : ∫ ξ, ‖X ξ - m‖ ^ 2 ∂P ≤ ω * η ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    have hsub : ∀ ξ : ∀ i, Ξ i, ‖X ξ - m‖ ^ 2 =
        η ^ 2 * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i)‖ ^ 2 := fun ξ ↦ by
      rw [show X ξ - m = η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (v i) - v i)) by
        dsimp only [X]; abel, norm_smul, Real.norm_of_nonneg hη, mul_pow]
    simp_rw [hsub, integral_const_mul]
    have hbd := mul_le_mul_of_nonneg_left (integral_pi_norm_avg_sub_sq_le hQ v) (sq_nonneg η)
    have hsum_eq : η ^ 2 * (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω * ‖v i‖ ^ 2) =
        ω * η ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
      rw [← Finset.mul_sum]; ring
    linarith
  have hdet : ‖m - xStar‖ ^ 2 ≤ (1 - η * γ * μ) * ‖x - xStar‖ ^ 2 -
      2 * η * γ * (1 - η * γ * Lf) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
    have hdf := differentiable_finiteSumObj hf
    have hf_conv := TauCeti.convexOn_finiteSumObj hconv
    have hg0 := gradient_eq_zero_of_isMinOn_univ hdf hxStar
    have hm : m - xStar = (x - xStar) - (η * γ) •
        (gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) xStar) := by
      dsimp only [m]; rw [hg0, sub_zero]; abel
    have hcomm : ⟪x - xStar, gradient (TauCeti.finiteSumObj f) x -
          gradient (TauCeti.finiteSumObj f) xStar⟫_ℝ =
        ⟪gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) xStar,
          x - xStar⟫_ℝ := real_inner_comm _ _
    rw [hm, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hη hγ), mul_pow, hcomm]
    have h1 := mul_le_mul_of_nonneg_left (bregman_strongConvex_ineq hf_sc hdf x xStar)
      (by positivity : 0 ≤ 2 * (η * γ))
    have h2 := mul_le_mul_of_nonneg_left (bregman_smooth_ineq hf_conv hf_smooth x xStar)
      (sq_nonneg (η * γ))
    linarith
  change ∫ ξ, ‖X ξ - xStar‖ ^ 2 ∂P ≤ _
  linarith

end SharedHelpers

/-! ### Distributed Gradient Descent with Compressed Iterates (`GDCI`) -/

section GDCI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One step of Distributed Gradient Descent with Compressed Iterates (`GDCI`):
$x^{k+1} = (1 - \eta) x^k + \eta \frac{1}{n} \sum_{i=1}^n \mathcal{Q}_i(x^k - \gamma \nabla
f_i(x^k))$. -/
noncomputable def gdciStep {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (η γ : ℝ) (x : H) (ξ : ∀ i, Ξ i) : H :=
  (1 - η) • x + η • ((n : ℝ)⁻¹ • ∑ i : Fin n, Q i (ξ i) (localGradientMap (f i) γ x))

theorem gdciStep_def {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (η γ : ℝ) (x : H) (ξ : ∀ i, Ξ i) :
    gdciStep Q f η γ x ξ =
      (1 - η) • x + η • ((n : ℝ)⁻¹ • ∑ i : Fin n, Q i (ξ i) (localGradientMap (f i) γ x)) := by
  rfl

@[simp, grind =]
theorem gdciStep_apply {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (η γ : ℝ) (x : H) (ξ : ∀ i, Ξ i) :
    gdciStep Q f η γ x ξ =
      (1 - η) • x + η • ((n : ℝ)⁻¹ • ∑ i : Fin n, Q i (ξ i) (localGradientMap (f i) γ x)) := by
  rfl

/-- Shifted-compressor reformulation of `gdciStep` (`arxiv.tex:527-536`, `1084-1088`):
for $n > 0$ and $\gamma \neq 0$,
$x^{k+1} = x^k - (\eta\gamma)\frac{1}{n}\sum_{i=1}^n \tilde{\mathcal{Q}}_i(\nabla f_i(x^k))$. -/
theorem gdciStep_eq_iterateShifted {n : ℕ} [NeZero n] {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (η : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (x : H) (ξ : ∀ i, Ξ i) :
    gdciStep Q f η γ x ξ =
      x - (η * γ) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        iterateShiftedCompressor (Q i) x γ (ξ i) (gradient (f i) x)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [gdciStep_apply, iterateShiftedCompressor_apply, localGradientMap_apply]
  have hrhs : ((n : ℝ)⁻¹ • ∑ i : Fin n, γ⁻¹ • (x - Q i (ξ i) (x - γ • gradient (f i) x))) =
      γ⁻¹ • (x - (n : ℝ)⁻¹ • ∑ i : Fin n, Q i (ξ i) (x - γ • gradient (f i) x)) := by
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n x, smul_comm (n : ℝ)⁻¹ γ⁻¹,
      smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [hrhs, mul_smul, smul_smul γ γ⁻¹, mul_inv_cancel₀ hγ, one_smul, smul_sub, sub_smul,
    one_smul]
  abel

/-- Stochastic trajectory of Distributed `GDCI` on the infinite i.i.d. product space. -/
noncomputable def gdciTraj {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (η γ : ℝ) (x₀ : H) :
    ℕ → (ℕ → ∀ i, Ξ i) → H :=
  iidTraj (fun x ξ ↦ gdciStep Q f η γ x ξ) x₀

theorem gdciTraj_zero {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (η γ : ℝ) (x₀ : H) (ω : ℕ → ∀ i, Ξ i) :
    gdciTraj Q f η γ x₀ 0 ω = x₀ :=
  iidTraj_zero _ _ _

theorem gdciTraj_succ {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (η γ : ℝ) (x₀ : H) (k : ℕ)
    (ω : ℕ → ∀ i, Ξ i) :
    gdciTraj Q f η γ x₀ (k + 1) ω =
      gdciStep Q f η γ (gdciTraj Q f η γ x₀ k ω) (ω k) :=
  iidTraj_succ _ _ _ _

/-- $L^2(\bigotimes_i \mu_i)$ membership of `gdciStep` for independent unbiased compressors. -/
theorem memLp_gdciStep {n : ℕ} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (f : Fin n → H → ℝ) (η γ : ℝ) (x : H) :
    MemLp (fun ξ : ∀ i, Ξ i ↦ gdciStep Q f η γ x ξ) 2 (Measure.pi μP) :=
  (memLp_const ((1 - η) • x)).add
    (((memLp_finsetSum Finset.univ fun i _ ↦
      ((hQ i).memLp_apply (localGradientMap (f i) γ x)).comp_measurePreserving
        (measurePreserving_eval μP i)).const_smul (n : ℝ)⁻¹).const_smul η)

private theorem measurable_gdciStep [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {n : ℕ} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {Q : ∀ i, Ξ i → H → H} (hQ_meas : ∀ i, StronglyMeasurable (Function.uncurry (Q i)))
    {L : Fin n → ℝ} {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (η γ : ℝ) :
    Measurable (Function.uncurry fun x ξ ↦ gdciStep Q f η γ x ξ) := by
  have hT : ∀ i : Fin n, Continuous (localGradientMap (f i) γ) := fun i ↦ by
    rw [show localGradientMap (f i) γ = fun x ↦ x - γ • gradient (f i) x from
      funext fun x ↦ localGradientMap_apply _ _ x]
    exact continuous_id.sub (continuous_const.smul ((hsmooth i).continuous_gradient (hconv i)))
  exact (measurable_fst.const_smul (1 - η)).add
    (((Finset.measurable_sum Finset.univ fun i _ ↦ ((hQ_meas i).measurable).comp
      (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((hT i).measurable.comp measurable_fst))).const_smul (n : ℝ)⁻¹).const_smul η)

private theorem sum_norm_localGradientMap_sq_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} {μ γ : ℝ}
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hγ : 0 ≤ γ) (x xStar : H) :
    ∑ i : Fin n, ‖localGradientMap (f i) γ x‖ ^ 2 ≤
      2 * (n : ℝ) * ((1 - γ * μ) * ‖x - xStar‖ ^ 2 -
        2 * γ * (1 - γ * maxParam L) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar) +
        2 * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have htri : ∑ i : Fin n, ‖localGradientMap (f i) γ x‖ ^ 2 ≤
      2 * ∑ i : Fin n, ‖localGradientMap (f i) γ x - localGradientMap (f i) γ xStar‖ ^ 2 +
        2 * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2 := by
    simpa only [sub_zero, zero_sub, norm_neg] using sum_norm_sub_sq_le_two_mul
      (fun i ↦ localGradientMap (f i) γ x) (fun _ ↦ 0) (fun i ↦ localGradientMap (f i) γ xStar)
  have havg := mul_le_mul_of_nonneg_left
    (avg_norm_localGradientMap_sub_sq_le hconv hsmooth hf_sc hγ x xStar)
    (by positivity : 0 ≤ 2 * (n : ℝ))
  have halg : 2 * (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖localGradientMap (f i) γ x - localGradientMap (f i) γ xStar‖ ^ 2) =
      2 * ∑ i : Fin n, ‖localGradientMap (f i) γ x - localGradientMap (f i) γ xStar‖ ^ 2 := by
    field_simp [hn_pos.ne']
  linarith

/-- Variance bound for the iterate-shifted `GDCI` gradient estimator (`arxiv.tex:1112-1139`). -/
theorem integral_norm_gdciEstimator_sub_grad_sq_le {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω μ γ : ℝ} {L : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hγ0 : 0 ≤ γ) (hγ : γ ≠ 0) (x xStar : H) :
    ∫ ξ, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
          iterateShiftedCompressor (Q i) x γ (ξ i) (gradient (f i) x) -
          gradient (TauCeti.finiteSumObj f) x‖ ^ 2 ∂(Measure.pi μP) ≤
      ω / ((n : ℝ) * γ ^ 2) *
        (2 * (1 - γ * μ) * ‖x - xStar‖ ^ 2 -
          4 * γ * (1 - γ * maxParam L) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
          2 / (n : ℝ) * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2) := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h0 : ∀ a : H, a = 0 := fun a ↦ Subsingleton.elim a 0
    simp [h0]
  · have hω : 0 ≤ ω := (hQ 0).nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hdf : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
    have herr : ∀ ξ : ∀ i, Ξ i,
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
            iterateShiftedCompressor (Q i) x γ (ξ i) (gradient (f i) x) -
            gradient (TauCeti.finiteSumObj f) x‖ ^ 2 =
          (γ ^ 2)⁻¹ * ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
            (Q i (ξ i) (localGradientMap (f i) γ x) - localGradientMap (f i) γ x)‖ ^ 2 := by
      intro ξ
      have heq :
          (n : ℝ)⁻¹ • ∑ i : Fin n,
              iterateShiftedCompressor (Q i) x γ (ξ i) (gradient (f i) x) -
              gradient (TauCeti.finiteSumObj f) x =
            (-γ⁻¹) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
              (Q i (ξ i) (localGradientMap (f i) γ x) - localGradientMap (f i) γ x)) := by
        rw [gradient_finiteSumObj hdf x, ← smul_sub, ← Finset.sum_sub_distrib, smul_comm (-γ⁻¹)]
        congr 1; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [iterateShiftedCompressor_apply, localGradientMap_apply, smul_sub, neg_smul]
        rw [smul_smul, inv_mul_cancel₀ hγ, one_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, inv_pow]
    simp_rw [herr, integral_const_mul]
    have hvar := mul_le_mul_of_nonneg_left
      (integral_pi_norm_avg_sub_sq_le hQ (fun i ↦ localGradientMap (f i) γ x))
      (inv_nonneg.mpr (sq_nonneg γ))
    have hsum := mul_le_mul_of_nonneg_left
      (sum_norm_localGradientMap_sq_le hconv hsmooth hf_sc hγ0 x xStar)
      (by positivity : 0 ≤ ω / ((n : ℝ) ^ 2 * γ ^ 2))
    have halg1 : (γ ^ 2)⁻¹ * (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
          ω * ‖localGradientMap (f i) γ x‖ ^ 2) =
        ω / ((n : ℝ) ^ 2 * γ ^ 2) * ∑ i : Fin n, ‖localGradientMap (f i) γ x‖ ^ 2 := by
      rw [← Finset.mul_sum]; ring
    have halg2 : ω / ((n : ℝ) ^ 2 * γ ^ 2) *
        (2 * (n : ℝ) * ((1 - γ * μ) * ‖x - xStar‖ ^ 2 -
          2 * γ * (1 - γ * maxParam L) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar) +
          2 * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2) =
        ω / ((n : ℝ) * γ ^ 2) *
          (2 * (1 - γ * μ) * ‖x - xStar‖ ^ 2 -
            4 * γ * (1 - γ * maxParam L) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
            2 / (n : ℝ) * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2) := by
      field_simp [hn_pos.ne', hγ]; ring
    linarith

/-- One-step distance recursion for `GDCI` (`arxiv.tex:1142-1155`) for arbitrary
$\eta, \gamma \ge 0$. -/
theorem integral_norm_gdciStep_sub_sq_le {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω Lf μ η γ : ℝ} {L : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hη : 0 ≤ η) (hγ : 0 ≤ γ) {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (x : H) :
    ∫ ξ, ‖gdciStep Q f η γ x ξ - xStar‖ ^ 2 ∂(Measure.pi μP) ≤
      (1 - η * γ * μ + 2 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ)) * ‖x - xStar‖ ^ 2 -
        2 * η * γ * (1 - η * γ * Lf + 2 * ω * η / (n : ℝ) * (1 - γ * maxParam L)) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        2 * ω * η ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2 := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h0 : ∀ a : H, a = 0 := fun a ↦ Subsingleton.elim a 0
    simp [h0]
  · have hω : 0 ≤ ω := (hQ 0).nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hdf : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
    have hstep_eq : ∀ ξ : ∀ i, Ξ i, gdciStep Q f η γ x ξ =
        (x - (η * γ) • gradient (TauCeti.finiteSumObj f) x) +
          η • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            (Q i (ξ i) (localGradientMap (f i) γ x) - localGradientMap (f i) γ x)) := fun ξ ↦ by
      have hdet : (1 - η) • x + η • ((n : ℝ)⁻¹ • ∑ i : Fin n, localGradientMap (f i) γ x) =
          x - (η * γ) • gradient (TauCeti.finiteSumObj f) x := by
        rw [avg_localGradientMap_eq f hdf γ x, smul_sub, sub_smul, one_smul, mul_smul]; abel
      have hsum_id : ∑ i : Fin n, Q i (ξ i) (localGradientMap (f i) γ x) =
          ∑ i : Fin n, localGradientMap (f i) γ x +
            ∑ i : Fin n, (Q i (ξ i) (localGradientMap (f i) γ x) -
              localGradientMap (f i) γ x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; abel
      rw [gdciStep_apply, hsum_id, smul_add, smul_add, ← add_assoc, hdet]
    simp_rw [hstep_eq]
    have hcore := integral_shifted_step_sub_sq_le hQ hconv hdf hf_smooth hf_sc hη hγ hxStar x
      (fun i ↦ localGradientMap (f i) γ x)
    have hsum := mul_le_mul_of_nonneg_left
      (sum_norm_localGradientMap_sq_le hconv hsmooth hf_sc hγ x xStar)
      (by positivity : 0 ≤ ω * η ^ 2 / (n : ℝ) ^ 2)
    have halg : ω * η ^ 2 / (n : ℝ) ^ 2 *
        (2 * (n : ℝ) * ((1 - γ * μ) * ‖x - xStar‖ ^ 2 -
          2 * γ * (1 - γ * maxParam L) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar) +
          2 * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2) =
        2 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ) * ‖x - xStar‖ ^ 2 -
          2 * η * γ * (2 * ω * η / (n : ℝ) * (1 - γ * maxParam L)) *
            bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
          2 * ω * η ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2 := by
      field_simp [hn_pos.ne']
    linarith

private theorem gdci_traj_unroll {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Q : ∀ i, Ξ i → H → H} {ω Lf μ η γ c B : ℝ} {L : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (hQ_meas : ∀ i, StronglyMeasurable (Function.uncurry (Q i)))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hμ : 0 < μ) {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hη0 : 0 < η) (hγ0 : 0 ≤ γ)
    (hγ_hi : γ ≤ (1 + 2 * η * ω / (n : ℝ)) / (η * (Lf + 2 * maxParam L * ω / (n : ℝ))))
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hB : 0 ≤ B)
    (hstep_rc : Nontrivial H →
      1 - η * γ * μ + 2 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ) ≤ 1 - c)
    (hB_eq : 2 * ω * η ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2 = B)
    (x₀ : H) (k : ℕ) :
    (∀ m : ℕ, Integrable (fun ω' ↦ ‖gdciTraj Q f η γ x₀ m ω' - xStar‖ ^ 2)
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP)) ∧
      ∫ ω', ‖gdciTraj Q f η γ x₀ k ω' - xStar‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP) ≤
        (1 - c) ^ k * ‖x₀ - xStar‖ ^ 2 + B / c := by
  let P_traj : Measure (ℕ → ∀ i, Ξ i) := Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP
  let Φ : H → ℝ := fun x ↦ ‖x - xStar‖ ^ 2
  have hΦ_meas : Measurable Φ := ((measurable_id.sub measurable_const).norm).pow_const 2
  have hΦ_nn : ∀ x, 0 ≤ Φ x := fun _ ↦ sq_nonneg _
  have hstep_meas : Measurable (Function.uncurry fun x ξ ↦ gdciStep Q f η γ x ξ) :=
    measurable_gdciStep hQ_meas hconv hsmooth η γ
  have hstep_int : ∀ x : H, Integrable (fun ξ ↦ Φ (gdciStep Q f η γ x ξ)) (Measure.pi μP) :=
    fun x ↦ (memLp_two_iff_integrable_sq_norm
      ((memLp_gdciStep hQ f η γ x).sub (memLp_const xStar)).aestronglyMeasurable).mp
      ((memLp_gdciStep hQ f η γ x).sub (memLp_const xStar))
  have hstep_le : ∀ x : H, ∫ ξ, Φ (gdciStep Q f η γ x ξ) ∂(Measure.pi μP) ≤ (1 - c) * Φ x + B := by
    intro x
    rcases subsingleton_or_nontrivial H with hsub | hnt
    · have h0 : ∀ a : H, a = 0 := fun a ↦ Subsingleton.elim a 0
      simpa [Φ, h0] using hB
    · have hω : 0 ≤ ω := (hQ 0).nonneg
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hμLmax : μ ≤ maxParam L :=
        le_of_strongConvexOn_of_isLSmooth hf_sc (isLSmooth_finiteSumObj_maxParam hsmooth)
      have hden_pos : 0 < η * (Lf + 2 * maxParam L * ω / (n : ℝ)) := by
        have : 0 < Lf := hμ.trans_le (le_of_strongConvexOn_of_isLSmooth hf_sc hf_smooth)
        have : 0 ≤ 2 * maxParam L * ω / (n : ℝ) :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hμ.trans_le hμLmax).le) hω) hn_pos.le
        positivity
      have h1 := integral_norm_gdciStep_sub_sq_le hQ hconv hsmooth hf_smooth hf_sc hη0.le hγ0
        hxStar x
      have hbreg_nn : 0 ≤ bregmanDivergence (TauCeti.finiteSumObj f) x xStar :=
        bregmanDivergence_nonneg_of_convexOn (TauCeti.convexOn_finiteSumObj hconv)
          (differentiable_finiteSumObj fun i ↦ (hsmooth i).differentiable) x xStar
      have hD_coef : 0 ≤ 1 - η * γ * Lf + 2 * ω * η / (n : ℝ) * (1 - γ * maxParam L) := by
        have hmul := (le_div_iff₀ hden_pos).mp hγ_hi
        have halg : 1 - η * γ * Lf + 2 * ω * η / (n : ℝ) * (1 - γ * maxParam L) =
            1 + 2 * η * ω / (n : ℝ) - γ * (η * (Lf + 2 * maxParam L * ω / (n : ℝ))) := by ring
        linarith
      have hD_term : 0 ≤ 2 * η * γ * (1 - η * γ * Lf + 2 * ω * η / (n : ℝ) *
          (1 - γ * maxParam L)) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
        positivity
      have hR_term := mul_le_mul_of_nonneg_right (hstep_rc hnt) (sq_nonneg ‖x - xStar‖)
      dsimp only [Φ]; linarith
  have htraj := integrable_and_integral_iidTraj_le hstep_meas x₀ hΦ_meas hΦ_nn hstep_int hstep_le
  let a : ℕ → ℝ := fun m ↦ ∫ ω', Φ (gdciTraj Q f η γ x₀ m ω') ∂P_traj
  have hstep' : ∀ m : ℕ, a (m + 1) ≤ (1 - c) * a m + B := fun m ↦ by
    simpa only [a, gdciTraj] using htraj.2 m
  have ha0 : a 0 = ‖x₀ - xStar‖ ^ 2 := by
    simp only [a, gdciTraj_zero, Φ, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hunroll := linear_recursion_unroll hc0 hc1 hB hstep' k
  rw [ha0] at hunroll
  exact ⟨fun m ↦ by simpa only [gdciTraj] using htraj.1 m, hunroll⟩

/-- General-$\gamma$ convergence bound for Distributed `GDCI` without requiring
$\mu^{-1} \le \gamma$. When $1 \le \gamma\mu$, the contraction factor simplifies to $1 - \eta$
(`gdci_convergence`). -/
theorem gdci_general_convergence {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Q : ∀ i, Ξ i → H → H} {ω Lf μ η γ : ℝ} {L : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (hQ_meas : ∀ i, StronglyMeasurable (Function.uncurry (Q i)))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hμ : 0 < μ) {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hη0 : 0 < η) (hγ0 : 0 ≤ γ)
    (hγ_hi : γ ≤ (1 + 2 * η * ω / (n : ℝ)) / (η * (Lf + 2 * maxParam L * ω / (n : ℝ))))
    (hc_pos : 0 < η * γ * μ - 2 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ))
    (x₀ : H) (k : ℕ) :
    (∀ m : ℕ, Integrable (fun ω' ↦ ‖gdciTraj Q f η γ x₀ m ω' - xStar‖ ^ 2)
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP)) ∧
      ∫ ω', ‖gdciTraj Q f η γ x₀ k ω' - xStar‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP) ≤
        (1 - (η * γ * μ - 2 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ))) ^ k * ‖x₀ - xStar‖ ^ 2 +
          (2 * ω * η ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2) /
            (η * γ * μ - 2 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ)) := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h0 : ∀ a : H, a = 0 := fun a ↦ Subsingleton.elim a 0
    refine ⟨fun m ↦ by simp [h0], ?_⟩
    simp [h0]
  · have hω : 0 ≤ ω := (hQ 0).nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hμLf : μ ≤ Lf := le_of_strongConvexOn_of_isLSmooth hf_sc hf_smooth
    have hμLmax : μ ≤ maxParam L :=
      le_of_strongConvexOn_of_isLSmooth hf_sc (isLSmooth_finiteSumObj_maxParam hsmooth)
    let a : ℝ := 2 * ω / (n : ℝ)
    have ha : 0 ≤ a := by positivity
    have h1a_pos : 0 < 1 + a := by linarith
    have hden_pos : 0 < η * (Lf + 2 * maxParam L * ω / (n : ℝ)) := by
      have : 0 < Lf := hμ.trans_le hμLf
      have : 0 ≤ 2 * maxParam L * ω / (n : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hμ.trans_le hμLmax).le) hω) hn_pos.le
      positivity
    have hc_le1 : η * γ * μ - 2 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ) ≤ 1 := by
      have hden_ge : μ * (1 + a) ≤ Lf + 2 * maxParam L * ω / (n : ℝ) := by
        rw [show 2 * maxParam L * ω / (n : ℝ) = maxParam L * a by dsimp only [a]; ring]
        nlinarith [mul_le_mul_of_nonneg_right hμLmax ha]
      have hη_γ_μ : η * γ * μ ≤ (1 + a * η) / (1 + a) := by
        rw [le_div_iff₀ h1a_pos, show η * γ * μ * (1 + a) = γ * (η * (μ * (1 + a))) by ring,
          show 1 + a * η = 1 + 2 * η * ω / (n : ℝ) by dsimp only [a]; ring]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_ge hη0.le) hγ0).trans
          ((le_div_iff₀ hden_pos).mp hγ_hi)
      have hprod := mul_le_mul_of_nonneg_right hη_γ_μ (by positivity : 0 ≤ 1 + a * η)
      have hc_eq : η * γ * μ - 2 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ) =
          η * γ * μ * (1 + a * η) - a * η ^ 2 := by dsimp only [a]; ring
      have hsq : (1 + a * η) / (1 + a) * (1 + a * η) - a * η ^ 2 =
          1 - a * (1 - η) ^ 2 / (1 + a) := by field_simp [h1a_pos.ne']; ring
      have hsub_nn : 0 ≤ a * (1 - η) ^ 2 / (1 + a) := by positivity
      linarith
    exact gdci_traj_unroll hQ hQ_meas hconv hsmooth hf_smooth hf_sc hμ hxStar hη0 hγ0 hγ_hi
      hc_pos hc_le1 (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (fun _ ↦ le_of_eq (by ring)) rfl x₀ k

/-- **Theorem 5**: repaired Distributed `GDCI`
convergence rate with the missing lower step-size condition $\mu^{-1} \le \gamma$:
$\mathbb{E}\|x^k - x^\star\|^2 \le (1 - \eta)^k \|x^0 - x^\star\|^2 +
\eta \frac{2\omega}{n}\frac{1}{n}\sum_{i=1}^n \|x^\star - \gamma\nabla f_i(x^\star)\|^2$. -/
theorem gdci_convergence {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Q : ∀ i, Ξ i → H → H} {ω Lf μ η γ : ℝ} {L : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (hQ_meas : ∀ i, StronglyMeasurable (Function.uncurry (Q i)))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hμ : 0 < μ) {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hη0 : 0 < η) (hη : η ≤ (Lf / μ + 2 * ω / (n : ℝ) * (maxParam L / μ - 1))⁻¹)
    (hγ_lo : μ⁻¹ ≤ γ)
    (hγ_hi : γ ≤ (1 + 2 * η * ω / (n : ℝ)) / (η * (Lf + 2 * maxParam L * ω / (n : ℝ))))
    (x₀ : H) (k : ℕ) :
    (∀ m : ℕ, Integrable (fun ω' ↦ ‖gdciTraj Q f η γ x₀ m ω' - xStar‖ ^ 2)
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP)) ∧
      ∫ ω', ‖gdciTraj Q f η γ x₀ k ω' - xStar‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP) ≤
        (1 - η) ^ k * ‖x₀ - xStar‖ ^ 2 +
          η * (2 * ω / (n : ℝ)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖xStar - γ • gradient (f i) xStar‖ ^ 2) := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h0 : ∀ a : H, a = 0 := fun a ↦ Subsingleton.elim a 0
    refine ⟨fun m ↦ by simp [h0], ?_⟩
    simp [h0]
  · have hω : 0 ≤ ω := (hQ 0).nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hη_le1 : η ≤ 1 := by
      have h1 : 1 ≤ Lf / μ :=
        (one_le_div hμ).mpr (le_of_strongConvexOn_of_isLSmooth hf_sc hf_smooth)
      have h2 : 0 ≤ maxParam L / μ - 1 := sub_nonneg.mpr ((one_le_div hμ).mpr
        (le_of_strongConvexOn_of_isLSmooth hf_sc (isLSmooth_finiteSumObj_maxParam hsmooth)))
      have h3 : 0 ≤ 2 * ω / (n : ℝ) := by positivity
      exact hη.trans (inv_le_one_of_one_le₀ (by nlinarith))
    have hγ0 : 0 ≤ γ := (inv_pos.mpr hμ).le.trans hγ_lo
    have hγ_neg : 1 - γ * μ ≤ 0 := sub_nonpos.mpr (by
      simpa [inv_mul_cancel₀ hμ.ne'] using mul_le_mul_of_nonneg_right hγ_lo hμ.le)
    let B : ℝ := 2 * ω * η ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖localGradientMap (f i) γ xStar‖ ^ 2
    have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hres := gdci_traj_unroll hQ hQ_meas hconv hsmooth hf_smooth hf_sc hμ hxStar hη0 hγ0
      hγ_hi hη0 hη_le1 hB_nn (fun _ ↦ by
        have hprod : η * (1 - γ * μ) * (1 + 2 * ω * η / (n : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη0.le hγ_neg)
            (by positivity)
        have heq : 1 - η * γ * μ + 2 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ) =
            1 - η + η * (1 - γ * μ) * (1 + 2 * ω * η / (n : ℝ)) := by ring
        linarith) rfl x₀ k
    refine ⟨hres.1, ?_⟩
    have hB_div : B / η = η * (2 * ω / (n : ℝ)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖xStar - γ • gradient (f i) xStar‖ ^ 2) := by
      dsimp only [B]; simp_rw [localGradientMap_apply]; field_simp [hη0.ne', hn_pos.ne']
    simpa only [hB_div] using hres.2

/-- Feasibility of the tight step-size $\gamma = \mu^{-1}$ in `gdci_convergence`: whenever
$\eta \le [L/\mu + \frac{2\omega}{n}(L_{\max}/\mu - 1)]^{-1}$, $\gamma = \mu^{-1}$ satisfies both
$\mu^{-1} \le \gamma$ and the upper step-size bound. -/
theorem gdci_tight_gamma_exists {n : ℕ} [NeZero n] {ω Lf Lmax μ η : ℝ}
    (hω : 0 ≤ ω) (hμ : 0 < μ) (hLf : μ ≤ Lf) (hLmax : μ ≤ Lmax) (hη0 : 0 < η)
    (hη : η ≤ (Lf / μ + 2 * ω / (n : ℝ) * (Lmax / μ - 1))⁻¹) :
    μ⁻¹ ≤ μ⁻¹ ∧ μ⁻¹ ≤ (1 + 2 * η * ω / (n : ℝ)) / (η * (Lf + 2 * Lmax * ω / (n : ℝ))) := by
  simpa only [mul_comm ω η, mul_assoc] using
    tight_gamma_exists zero_le_two hω hμ hLf hLmax hη0 hη

end GDCI

/-! ### Variance-Reduced Gradient Descent with Compressed Iterates (`VR-GDCI`) -/

section VRGDCI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One step of `VR-GDCI` (Algorithm 2 `\label{alg:vr_gdci}`, `arxiv.tex:1191-1198`):
given state `(x, h)`, compresses `T_i(x) - h_i` to `δ_i = Q_i(T_i(x) - h_i)`, updates local
shifts `h'_i = h_i + α δ_i`, and sets `x' = (1 - η) x + η n⁻¹ ∑_i (h_i + δ_i)`. -/
noncomputable def vrGdciStep {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (α η γ : ℝ)
    (s : H × (Fin n → H)) (ξ : ∀ i, Ξ i) : H × (Fin n → H) :=
  let δ : Fin n → H := fun i ↦ Q i (ξ i) (localGradientMap (f i) γ s.1 - s.2 i)
  ((1 - η) • s.1 + η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (s.2 i + δ i)), fun i ↦ s.2 i + α • δ i)

theorem vrGdciStep_def {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (α η γ : ℝ)
    (s : H × (Fin n → H)) (ξ : ∀ i, Ξ i) :
    vrGdciStep Q f α η γ s ξ =
      let δ : Fin n → H := fun i ↦ Q i (ξ i) (localGradientMap (f i) γ s.1 - s.2 i)
      ((1 - η) • s.1 + η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (s.2 i + δ i)), fun i ↦ s.2 i + α • δ i) :=
  by rfl

@[simp, grind =]
theorem vrGdciStep_fst {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (α η γ : ℝ)
    (s : H × (Fin n → H)) (ξ : ∀ i, Ξ i) :
    (vrGdciStep Q f α η γ s ξ).1 =
      (1 - η) • s.1 + η • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (s.2 i + Q i (ξ i) (localGradientMap (f i) γ s.1 - s.2 i))) := by rfl

@[simp, grind =]
theorem vrGdciStep_snd {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (α η γ : ℝ)
    (s : H × (Fin n → H)) (ξ : ∀ i, Ξ i) (i : Fin n) :
    (vrGdciStep Q f α η γ s ξ).2 i =
      s.2 i + α • Q i (ξ i) (localGradientMap (f i) γ s.1 - s.2 i) := by rfl

/-- Master-shift invariant (`arxiv.tex:1195-1198`, `1215-1217`): setting
$h = \frac{1}{n}\sum_i h_i$, the updated average shift satisfies $h' = h + \alpha \delta$ and the
model step equals $(1 - \eta) x + \eta (h + \delta)$ where $\delta = \frac{1}{n}\sum_i \delta_i$.
-/
theorem vrGdciStep_master_shift_invariant {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (α η γ : ℝ)
    (s : H × (Fin n → H)) (ξ : ∀ i, Ξ i) :
    let δ : H := (n : ℝ)⁻¹ • ∑ i : Fin n, Q i (ξ i) (localGradientMap (f i) γ s.1 - s.2 i)
    let h_avg : H := (n : ℝ)⁻¹ • ∑ i : Fin n, s.2 i
    ((n : ℝ)⁻¹ • ∑ i : Fin n, (vrGdciStep Q f α η γ s ξ).2 i = h_avg + α • δ) ∧
      ((vrGdciStep Q f α η γ s ξ).1 = (1 - η) • s.1 + η • (h_avg + δ)) := by
  dsimp only
  constructor <;>
    simp only [vrGdciStep_snd, vrGdciStep_fst, Finset.sum_add_distrib, smul_add, ← Finset.smul_sum,
      smul_comm (n : ℝ)⁻¹ α]

/-- Stochastic trajectory of `VR-GDCI` on the infinite i.i.d. product space. -/
noncomputable def vrGdciTraj {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (α η γ : ℝ) (s₀ : H × (Fin n → H)) :
    ℕ → (ℕ → ∀ i, Ξ i) → H × (Fin n → H) :=
  iidTraj (fun s ξ ↦ vrGdciStep Q f α η γ s ξ) s₀

theorem vrGdciTraj_zero {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (α η γ : ℝ) (s₀ : H × (Fin n → H))
    (ω : ℕ → ∀ i, Ξ i) :
    vrGdciTraj Q f α η γ s₀ 0 ω = s₀ :=
  iidTraj_zero _ _ _

theorem vrGdciTraj_succ {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (α η γ : ℝ) (s₀ : H × (Fin n → H))
    (k : ℕ) (ω : ℕ → ∀ i, Ξ i) :
    vrGdciTraj Q f α η γ s₀ (k + 1) ω =
      vrGdciStep Q f α η γ (vrGdciTraj Q f α η γ s₀ k ω) (ω k) :=
  iidTraj_succ _ _ _ _

/-- Shift error sequence $\sigma^k = \frac{1}{n}\sum_{i=1}^n \|h_i - \mathcal{T}_i(x^\star)\|^2$
(`arxiv.tex:1224`). -/
noncomputable def vrGdciSigma {n : ℕ} (f : Fin n → H → ℝ) (γ : ℝ) (xStar : H)
    (h : Fin n → H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i - localGradientMap (f i) γ xStar‖ ^ 2

theorem vrGdciSigma_def {n : ℕ} (f : Fin n → H → ℝ) (γ : ℝ) (xStar : H) (h : Fin n → H) :
    vrGdciSigma f γ xStar h =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i - localGradientMap (f i) γ xStar‖ ^ 2 := by rfl

@[simp, grind =]
theorem vrGdciSigma_apply {n : ℕ} (f : Fin n → H → ℝ) (γ : ℝ) (xStar : H) (h : Fin n → H) :
    vrGdciSigma f γ xStar h =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i - localGradientMap (f i) γ xStar‖ ^ 2 := by rfl

theorem vrGdciSigma_nonneg {n : ℕ} (f : Fin n → H → ℝ) (γ : ℝ) (xStar : H) (h : Fin n → H) :
    0 ≤ vrGdciSigma f γ xStar h :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Coupled Lyapunov function
$\Psi^k = \|x^k - x^\star\|^2 + \frac{4\eta^2\omega}{\alpha n}\sigma^k$ (`arxiv.tex:1224`). -/
noncomputable def vrGdciLyapunov {n : ℕ} (f : Fin n → H → ℝ) (ω α η γ : ℝ) (xStar : H)
    (s : H × (Fin n → H)) : ℝ :=
  ‖s.1 - xStar‖ ^ 2 + (4 * η ^ 2 * ω / (α * (n : ℝ))) * vrGdciSigma f γ xStar s.2

theorem vrGdciLyapunov_def {n : ℕ} (f : Fin n → H → ℝ) (ω α η γ : ℝ) (xStar : H)
    (s : H × (Fin n → H)) :
    vrGdciLyapunov f ω α η γ xStar s =
      ‖s.1 - xStar‖ ^ 2 + (4 * η ^ 2 * ω / (α * (n : ℝ))) * vrGdciSigma f γ xStar s.2 := by rfl

@[simp, grind =]
theorem vrGdciLyapunov_apply {n : ℕ} (f : Fin n → H → ℝ) (ω α η γ : ℝ) (xStar : H)
    (s : H × (Fin n → H)) :
    vrGdciLyapunov f ω α η γ xStar s =
      ‖s.1 - xStar‖ ^ 2 + (4 * η ^ 2 * ω / (α * (n : ℝ))) * vrGdciSigma f γ xStar s.2 := by rfl

theorem vrGdciLyapunov_nonneg {n : ℕ} (f : Fin n → H → ℝ) {ω α : ℝ} (hω : 0 ≤ ω) (hα : 0 ≤ α)
    (η γ : ℝ) (xStar : H) (s : H × (Fin n → H)) :
    0 ≤ vrGdciLyapunov f ω α η γ xStar s := by
  rw [vrGdciLyapunov_apply]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (vrGdciSigma_nonneg f γ xStar s.2))

private theorem memLp_vrGdciStep_fst {n : ℕ} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (f : Fin n → H → ℝ) (α η γ : ℝ) (s : H × (Fin n → H)) :
    MemLp (fun ξ : ∀ i, Ξ i ↦ (vrGdciStep Q f α η γ s ξ).1) 2 (Measure.pi μP) := by
  simp_rw [vrGdciStep_fst]
  exact (memLp_const ((1 - η) • s.1)).add (((memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_const (s.2 i)).add (((hQ i).memLp_apply
      (localGradientMap (f i) γ s.1 - s.2 i)).comp_measurePreserving
        (measurePreserving_eval μP i))).const_smul (n : ℝ)⁻¹).const_smul η)

private theorem memLp_vrGdciStep_snd {n : ℕ} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (f : Fin n → H → ℝ) (α η γ : ℝ) (s : H × (Fin n → H)) (i : Fin n) :
    MemLp (fun ξ : ∀ j, Ξ j ↦ (vrGdciStep Q f α η γ s ξ).2 i) 2 (Measure.pi μP) := by
  simp_rw [vrGdciStep_snd]
  exact (memLp_const (s.2 i)).add ((((hQ i).memLp_apply
    (localGradientMap (f i) γ s.1 - s.2 i)).comp_measurePreserving
      (measurePreserving_eval μP i)).const_smul α)

private theorem integrable_vrGdciLyapunov_step {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (f : Fin n → H → ℝ) (α η γ : ℝ) (xStar : H) (s : H × (Fin n → H)) :
    Integrable (fun ξ ↦ vrGdciLyapunov f ω α η γ xStar (vrGdciStep Q f α η γ s ξ))
      (Measure.pi μP) := by
  simp_rw [vrGdciLyapunov_apply, vrGdciSigma_apply]
  have h1 : Integrable (fun ξ ↦ ‖(vrGdciStep Q f α η γ s ξ).1 - xStar‖ ^ 2) (Measure.pi μP) :=
    (memLp_two_iff_integrable_sq_norm
      ((memLp_vrGdciStep_fst hQ f α η γ s).sub (memLp_const xStar)).aestronglyMeasurable).mp
      ((memLp_vrGdciStep_fst hQ f α η γ s).sub (memLp_const xStar))
  have h2 : ∀ i : Fin n, Integrable (fun ξ ↦
      ‖(vrGdciStep Q f α η γ s ξ).2 i - localGradientMap (f i) γ xStar‖ ^ 2) (Measure.pi μP) :=
    fun i ↦ (memLp_two_iff_integrable_sq_norm ((memLp_vrGdciStep_snd hQ f α η γ s i).sub
      (memLp_const (localGradientMap (f i) γ xStar))).aestronglyMeasurable).mp
      ((memLp_vrGdciStep_snd hQ f α η γ s i).sub (memLp_const (localGradientMap (f i) γ xStar)))
  exact h1.add (((integrable_finsetSum Finset.univ fun i _ ↦ h2 i).const_mul (n : ℝ)⁻¹).const_mul
    (4 * η ^ 2 * ω / (α * (n : ℝ))))

private theorem measurable_vrGdciStep [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {n : ℕ} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {Q : ∀ i, Ξ i → H → H} (hQ_meas : ∀ i, StronglyMeasurable (Function.uncurry (Q i)))
    {L : Fin n → ℝ} {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (α η γ : ℝ) :
    Measurable (Function.uncurry fun s ξ ↦ vrGdciStep Q f α η γ s ξ) := by
  have hT : ∀ i : Fin n, Continuous (localGradientMap (f i) γ) := fun i ↦ by
    rw [show localGradientMap (f i) γ = fun x ↦ x - γ • gradient (f i) x from
      funext fun x ↦ localGradientMap_apply _ _ x]
    exact continuous_id.sub (continuous_const.smul ((hsmooth i).continuous_gradient (hconv i)))
  have hδ : ∀ i : Fin n, Measurable (fun p : (H × (Fin n → H)) × (∀ j, Ξ j) ↦
      Q i (p.2 i) (localGradientMap (f i) γ p.1.1 - p.1.2 i)) := fun i ↦
    ((hQ_meas i).measurable).comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      (((hT i).measurable.comp (measurable_fst.comp measurable_fst)).sub
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))))
  exact (((measurable_fst.comp measurable_fst).const_smul (1 - η)).add
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).add
        (hδ i)).const_smul (n : ℝ)⁻¹).const_smul η)).prodMk
    (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).add
        ((hδ i).const_smul α))

/-- Variance bound for the `VR-GDCI` aggregated update (`\label{eq:vr-gdci_x-bound}`,
`arxiv.tex:1251-1262`):
$\mathbb{E}[\|\frac{1}{n}\sum_i (h_i + \mathcal{Q}_i(\mathcal{T}_i(x) - h_i)) -
(x - \gamma\nabla f(x))\|^2] \le
\frac{2\omega}{n^2}\sum_i \|\mathcal{T}_i(x) - \mathcal{T}_i(x^\star)\|^2 +
\frac{2\omega}{n}\sigma(h)$. -/
theorem integral_norm_vrGdci_estimator_sub_sq_le {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω γ : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    {f : Fin n → H → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (h : Fin n → H) (x xStar : H) :
    ∫ ξ, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
          (h i + Q i (ξ i) (localGradientMap (f i) γ x - h i)) -
          (x - γ • gradient (TauCeti.finiteSumObj f) x)‖ ^ 2 ∂(Measure.pi μP) ≤
      2 * ω / (n : ℝ) ^ 2 *
          ∑ i : Fin n, ‖localGradientMap (f i) γ x - localGradientMap (f i) γ xStar‖ ^ 2 +
        2 * ω / (n : ℝ) * vrGdciSigma f γ xStar h := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h0 : ∀ a : H, a = 0 := fun a ↦ Subsingleton.elim a 0
    simp [h0]
  · have hω : 0 ≤ ω := (hQ 0).nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have herr : ∀ ξ : ∀ i, Ξ i, (n : ℝ)⁻¹ • ∑ i : Fin n,
          (h i + Q i (ξ i) (localGradientMap (f i) γ x - h i)) -
          (x - γ • gradient (TauCeti.finiteSumObj f) x) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (Q i (ξ i) (localGradientMap (f i) γ x - h i) -
          (localGradientMap (f i) γ x - h i)) := fun ξ ↦ by
      rw [← avg_localGradientMap_eq f hf γ x, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; abel
    simp_rw [herr]
    have hvar := integral_pi_norm_avg_sub_sq_le hQ (fun i ↦ localGradientMap (f i) γ x - h i)
    have htri := mul_le_mul_of_nonneg_left (sum_norm_sub_sq_le_two_mul
      (fun i ↦ localGradientMap (f i) γ x) h (fun i ↦ localGradientMap (f i) γ xStar))
      (by positivity : 0 ≤ ω / (n : ℝ) ^ 2)
    have hvar' : ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω * ‖localGradientMap (f i) γ x - h i‖ ^ 2 =
        ω / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖localGradientMap (f i) γ x - h i‖ ^ 2 := by
      rw [← Finset.mul_sum]; ring
    have hrhs : ω / (n : ℝ) ^ 2 *
        (2 * ∑ i : Fin n, ‖localGradientMap (f i) γ x - localGradientMap (f i) γ xStar‖ ^ 2 +
          2 * ∑ i : Fin n, ‖h i - localGradientMap (f i) γ xStar‖ ^ 2) =
        2 * ω / (n : ℝ) ^ 2 *
          ∑ i : Fin n, ‖localGradientMap (f i) γ x - localGradientMap (f i) γ xStar‖ ^ 2 +
          2 * ω / (n : ℝ) * vrGdciSigma f γ xStar h := by
      rw [vrGdciSigma_apply]; field_simp [hn_pos.ne']
    linarith

/-- One-step contraction bound for the shift error $\sigma^k$ in `VR-GDCI`
(`arxiv.tex:1265-1282`): when $0 \le \alpha \le (\omega + 1)^{-1}$,
$\mathbb{E}[\sigma^{k+1}] \le (1 - \alpha)\sigma^k +
\frac{\alpha}{n}\sum_{i=1}^n \|\mathcal{T}_i(x^k) - \mathcal{T}_i(x^\star)\|^2$. -/
theorem integral_vrGdciSigma_step_le {n : ℕ} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω α η γ : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (hα0 : 0 ≤ α) (hα : α ≤ (ω + 1)⁻¹) (f : Fin n → H → ℝ) (xStar x : H) (h : Fin n → H) :
    ∫ ξ, vrGdciSigma f γ xStar (vrGdciStep Q f α η γ (x, h) ξ).2 ∂(Measure.pi μP) ≤
      (1 - α) * vrGdciSigma f γ xStar h +
        (n : ℝ)⁻¹ * α *
          ∑ i : Fin n, ‖localGradientMap (f i) γ x - localGradientMap (f i) γ xStar‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [vrGdciSigma_apply]
  · have : NeZero n := ⟨hn_pos.ne'⟩
    rcases subsingleton_or_nontrivial H with hsub | hnt
    · have h0 : ∀ a : H, a = 0 := fun a ↦ Subsingleton.elim a 0
      simp [h0]
    · have hω : 0 ≤ ω := (hQ 0).nonneg
      have hω1 : 0 < ω + 1 := by linarith
      have hα_sq : α ^ 2 * (1 + ω) ≤ α := by
        have h1 : α * (ω + 1) ≤ 1 := by
          simpa [inv_mul_cancel₀ hω1.ne'] using mul_le_mul_of_nonneg_right hα hω1.le
        nlinarith [mul_le_mul_of_nonneg_left h1 hα0]
      simp_rw [vrGdciSigma_apply]
      have hint_term : ∀ i : Fin n, Integrable (fun ξ : ∀ j, Ξ j ↦
          ‖(vrGdciStep Q f α η γ (x, h) ξ).2 i - localGradientMap (f i) γ xStar‖ ^ 2)
          (Measure.pi μP) := fun i ↦
        (memLp_two_iff_integrable_sq_norm ((memLp_vrGdciStep_snd hQ f α η γ (x, h) i).sub
          (memLp_const (localGradientMap (f i) γ xStar))).aestronglyMeasurable).mp
          ((memLp_vrGdciStep_snd hQ f α η γ (x, h) i).sub
            (memLp_const (localGradientMap (f i) γ xStar)))
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
      have hpt : ∀ i : Fin n,
          ∫ ξ : ∀ j, Ξ j,
            ‖(vrGdciStep Q f α η γ (x, h) ξ).2 i - localGradientMap (f i) γ xStar‖ ^ 2
            ∂(Measure.pi μP) ≤
            (1 - α) * ‖h i - localGradientMap (f i) γ xStar‖ ^ 2 +
              α * ‖localGradientMap (f i) γ x - localGradientMap (f i) γ xStar‖ ^ 2 := by
        intro i
        let u : H := localGradientMap (f i) γ x - h i
        let v : H := h i - localGradientMap (f i) γ xStar
        let fi : Ξ i → ℝ := fun z ↦ ‖v + α • Q i z u‖ ^ 2
        have hev : ∀ ξ : ∀ j, Ξ j,
            ‖(vrGdciStep Q f α η γ (x, h) ξ).2 i - localGradientMap (f i) γ xStar‖ ^ 2 =
              fi (ξ i) := fun ξ ↦ by
          simp only [vrGdciStep_snd, u, v, fi]; congr 1; abel
        simp_rw [hev]
        rw [integral_comp_eval (f := fi) ((aestronglyMeasurable_const.add
          (((hQ i).aestronglyMeasurable u).const_smul α)).norm.pow 2)]
        have hexp : ∀ z : Ξ i, fi z =
            (‖v‖ ^ 2 + 2 * α * ⟪v, Q i z u⟫_ℝ) + α ^ 2 * ‖Q i z u‖ ^ 2 := fun z ↦ by
          dsimp only [fi]
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα0, mul_pow]
          ring
        simp_rw [hexp]
        have hint1 : Integrable (fun _ : Ξ i ↦ ‖v‖ ^ 2) (μP i) := integrable_const _
        have hint2 : Integrable (fun z : Ξ i ↦ 2 * α * ⟪v, Q i z u⟫_ℝ) (μP i) :=
          (((hQ i).integrable u).const_inner v).const_mul (2 * α)
        have hint3 : Integrable (fun z : Ξ i ↦ α ^ 2 * ‖Q i z u‖ ^ 2) (μP i) :=
          ((memLp_two_iff_integrable_sq_norm ((hQ i).aestronglyMeasurable u)).mp
            ((hQ i).memLp_apply u)).const_mul (α ^ 2)
        have hint12 : Integrable (fun z : Ξ i ↦ ‖v‖ ^ 2 + 2 * α * ⟪v, Q i z u⟫_ℝ) (μP i) :=
          hint1.add hint2
        rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const, probReal_univ,
          smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
          integral_inner ((hQ i).integrable u) v, (hQ i).integral_eq u]
        have hsq := mul_le_mul_of_nonneg_left ((hQ i).integral_norm_sq_le u) (sq_nonneg α)
        have hnorm_uv : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪v, u⟫_ℝ + ‖v‖ ^ 2 := by
          rw [add_comm u v, norm_add_sq_real, real_inner_comm u v]; ring
        have huv_eq : u + v = localGradientMap (f i) γ x - localGradientMap (f i) γ xStar := by
          dsimp only [u, v]; abel
        have hnorm_uv' : ‖localGradientMap (f i) γ x - localGradientMap (f i) γ xStar‖ ^ 2 =
            ‖u‖ ^ 2 + 2 * ⟪v, u⟫_ℝ + ‖v‖ ^ 2 := by
          rw [← huv_eq, hnorm_uv]
        have hα_mul : α ^ 2 * ((1 + ω) * ‖u‖ ^ 2) ≤ α * ‖u‖ ^ 2 := by
          rw [show α ^ 2 * ((1 + ω) * ‖u‖ ^ 2) = (α ^ 2 * (1 + ω)) * ‖u‖ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right hα_sq (sq_nonneg _)
        have hquad : α ^ 2 * ∫ z : Ξ i, ‖Q i z u‖ ^ 2 ∂μP i ≤ α * ‖u‖ ^ 2 :=
          hsq.trans hα_mul
        have halg_pt : ‖v‖ ^ 2 + 2 * α * ⟪v, u⟫_ℝ + α * ‖u‖ ^ 2 =
            (1 - α) * ‖v‖ ^ 2 + α * (‖u‖ ^ 2 + 2 * ⟪v, u⟫_ℝ + ‖v‖ ^ 2) := by ring
        have hstep_pt : ‖v‖ ^ 2 + 2 * α * ⟪v, u⟫_ℝ + α ^ 2 * ∫ z : Ξ i, ‖Q i z u‖ ^ 2 ∂μP i ≤
            (1 - α) * ‖v‖ ^ 2 + α * ‖u‖ ^ 2 + 2 * α * ⟪v, u⟫_ℝ + α * ‖v‖ ^ 2 := by
          linarith [hquad]
        rw [hnorm_uv']
        dsimp only [u, v] at *
        linarith
      have hsum := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      linarith

/-- One-step coupled Lyapunov bound for `VR-GDCI` (`arxiv.tex:1303-1324`). -/
theorem integral_vrGdciLyapunov_step_le {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω Lf μ α η γ : ℝ} {L : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hα0 : 0 < α) (hα : α ≤ (ω + 1)⁻¹) (hη0 : 0 ≤ η) (hγ0 : 0 ≤ γ)
    (hγ_cond : η * γ * (Lf + 6 * maxParam L * ω / (n : ℝ)) ≤ 1 + 6 * ω * η / (n : ℝ))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (s : H × (Fin n → H)) :
    ∫ ξ, vrGdciLyapunov f ω α η γ xStar (vrGdciStep Q f α η γ s ξ) ∂(Measure.pi μP) ≤
      (1 - η * γ * μ + 6 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ)) * ‖s.1 - xStar‖ ^ 2 +
        (4 * η ^ 2 * ω / (α * (n : ℝ))) * (1 - α / 2) * vrGdciSigma f γ xStar s.2 := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h0 : ∀ a : H, a = 0 := fun a ↦ Subsingleton.elim a 0
    simp [h0]
  · have hω : 0 ≤ ω := (hQ 0).nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hdf : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
    have hx_eq : ∀ ξ : ∀ i, Ξ i, (vrGdciStep Q f α η γ s ξ).1 =
        (s.1 - (η * γ) • gradient (TauCeti.finiteSumObj f) s.1) +
          η • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            (Q i (ξ i) (localGradientMap (f i) γ s.1 - s.2 i) -
              (localGradientMap (f i) γ s.1 - s.2 i))) := fun ξ ↦ by
      have hdet : (1 - η) • s.1 + η • ((n : ℝ)⁻¹ • ∑ i : Fin n, localGradientMap (f i) γ s.1) =
          s.1 - (η * γ) • gradient (TauCeti.finiteSumObj f) s.1 := by
        rw [avg_localGradientMap_eq f hdf γ s.1, smul_sub, sub_smul, one_smul, mul_smul]; abel
      have hsum_id : ∑ i : Fin n,
            (s.2 i + Q i (ξ i) (localGradientMap (f i) γ s.1 - s.2 i)) =
          ∑ i : Fin n, localGradientMap (f i) γ s.1 +
            ∑ i : Fin n, (Q i (ξ i) (localGradientMap (f i) γ s.1 - s.2 i) -
              (localGradientMap (f i) γ s.1 - s.2 i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; abel
      rw [vrGdciStep_fst, hsum_id, smul_add, smul_add, ← add_assoc, hdet]
    have hint1 : Integrable (fun ξ : ∀ i, Ξ i ↦ ‖(vrGdciStep Q f α η γ s ξ).1 - xStar‖ ^ 2)
        (Measure.pi μP) :=
      (memLp_two_iff_integrable_sq_norm
        ((memLp_vrGdciStep_fst hQ f α η γ s).sub (memLp_const xStar)).aestronglyMeasurable).mp
        ((memLp_vrGdciStep_fst hQ f α η γ s).sub (memLp_const xStar))
    have hint2 : Integrable (fun ξ : ∀ i, Ξ i ↦ vrGdciSigma f γ xStar (vrGdciStep Q f α η γ s ξ).2)
        (Measure.pi μP) := by
      simp_rw [vrGdciSigma_apply]
      refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul (n : ℝ)⁻¹
      exact (memLp_two_iff_integrable_sq_norm ((memLp_vrGdciStep_snd hQ f α η γ s i).sub
        (memLp_const (localGradientMap (f i) γ xStar))).aestronglyMeasurable).mp
        ((memLp_vrGdciStep_snd hQ f α η γ s i).sub (memLp_const (localGradientMap (f i) γ xStar)))
    simp_rw [vrGdciLyapunov_apply]
    rw [integral_add hint1 (hint2.const_mul _), integral_const_mul]
    have hx_bd := integral_shifted_step_sub_sq_le hQ hconv hdf hf_smooth hf_sc hη0 hγ0 hxStar s.1
      (fun i ↦ localGradientMap (f i) γ s.1 - s.2 i)
    simp_rw [← hx_eq] at hx_bd
    have htri := mul_le_mul_of_nonneg_left (sum_norm_sub_sq_le_two_mul
      (fun i ↦ localGradientMap (f i) γ s.1) s.2 (fun i ↦ localGradientMap (f i) γ xStar))
      (by positivity : 0 ≤ ω * η ^ 2 / (n : ℝ) ^ 2)
    have hsig := mul_le_mul_of_nonneg_left
      (integral_vrGdciSigma_step_le (η := η) (γ := γ) hQ hα0.le hα f xStar s.1 s.2)
      (by positivity : 0 ≤ 4 * η ^ 2 * ω / (α * (n : ℝ)))
    have havg := mul_le_mul_of_nonneg_left
      (avg_norm_localGradientMap_sub_sq_le hconv hsmooth hf_sc hγ0 s.1 xStar)
      (by positivity : 0 ≤ 6 * ω * η ^ 2 / (n : ℝ))
    have hbreg_nn : 0 ≤ bregmanDivergence (TauCeti.finiteSumObj f) s.1 xStar :=
      bregmanDivergence_nonneg_of_convexOn (TauCeti.convexOn_finiteSumObj hconv)
        (differentiable_finiteSumObj hdf) s.1 xStar
    have hD_term : 0 ≤ 2 * η * γ * (1 - η * γ * Lf + 6 * ω * η / (n : ℝ) *
        (1 - γ * maxParam L)) * bregmanDivergence (TauCeti.finiteSumObj f) s.1 xStar := by
      have hcoef_eq : 1 - η * γ * Lf + 6 * ω * η / (n : ℝ) * (1 - γ * maxParam L) =
          1 + 6 * ω * η / (n : ℝ) - η * γ * (Lf + 6 * maxParam L * ω / (n : ℝ)) := by ring
      have hcoef : 0 ≤ 1 - η * γ * Lf + 6 * ω * η / (n : ℝ) * (1 - γ * maxParam L) := by
        linarith
      positivity
    have halg : ω * η ^ 2 / (n : ℝ) ^ 2 *
        (2 * ∑ i : Fin n, ‖localGradientMap (f i) γ s.1 - localGradientMap (f i) γ xStar‖ ^ 2 +
          2 * ∑ i : Fin n, ‖s.2 i - localGradientMap (f i) γ xStar‖ ^ 2) +
        4 * η ^ 2 * ω / (α * (n : ℝ)) * ((1 - α) * vrGdciSigma f γ xStar s.2 +
          (n : ℝ)⁻¹ * α *
            ∑ i : Fin n, ‖localGradientMap (f i) γ s.1 - localGradientMap (f i) γ xStar‖ ^ 2) =
        6 * ω * η ^ 2 / (n : ℝ) * ((n : ℝ)⁻¹ *
            ∑ i : Fin n, ‖localGradientMap (f i) γ s.1 - localGradientMap (f i) γ xStar‖ ^ 2) +
          4 * η ^ 2 * ω / (α * (n : ℝ)) * (1 - α / 2) * vrGdciSigma f γ xStar s.2 := by
      rw [vrGdciSigma_apply]; field_simp [hα0.ne', hn_pos.ne']; ring
    have halg_full :
        (1 - η * γ * μ) * ‖s.1 - xStar‖ ^ 2 -
          2 * η * γ * (1 - η * γ * Lf) * bregmanDivergence (TauCeti.finiteSumObj f) s.1 xStar +
          (6 * ω * η ^ 2 / (n : ℝ) * ((1 - γ * μ) * ‖s.1 - xStar‖ ^ 2 -
            2 * γ * (1 - γ * maxParam L) * bregmanDivergence (TauCeti.finiteSumObj f) s.1 xStar) +
          4 * η ^ 2 * ω / (α * (n : ℝ)) * (1 - α / 2) * vrGdciSigma f γ xStar s.2) =
        (1 - η * γ * μ + 6 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ)) * ‖s.1 - xStar‖ ^ 2 +
          4 * η ^ 2 * ω / (α * (n : ℝ)) * (1 - α / 2) * vrGdciSigma f γ xStar s.2 -
          2 * η * γ * (1 - η * γ * Lf + 6 * ω * η / (n : ℝ) * (1 - γ * maxParam L)) *
            bregmanDivergence (TauCeti.finiteSumObj f) s.1 xStar := by
      ring
    linarith

/-- **Theorem 6**: repaired `VR-GDCI` convergence rate with the missing
local convexity/smoothness assumptions, missing lower bound $\mu^{-1} \le \gamma$, and corrected
RHS without the extraneous $\|x^0 - x^\star\|^2$ factor:
$\mathbb{E}[\Psi^k] \le (1 - \min\{\alpha/2, \eta\})^k \Psi^0$. -/
theorem vrGdci_convergence {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Q : ∀ i, Ξ i → H → H} {ω Lf μ α η γ : ℝ} {L : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    (hQ_meas : ∀ i, StronglyMeasurable (Function.uncurry (Q i)))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hμ : 0 < μ) {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hα0 : 0 < α) (hα : α ≤ (ω + 1)⁻¹)
    (hη0 : 0 < η) (hη : η ≤ (Lf / μ + 6 * ω / (n : ℝ) * (maxParam L / μ - 1))⁻¹)
    (hγ_lo : μ⁻¹ ≤ γ)
    (hγ_hi : γ ≤ (1 + 6 * ω * η / (n : ℝ)) / (η * (Lf + 6 * maxParam L * ω / (n : ℝ))))
    (x₀ : H) (h₀ : Fin n → H) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ vrGdciLyapunov f ω α η γ xStar (vrGdciTraj Q f α η γ (x₀, h₀) m ω'))
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP)) ∧
      ∫ ω', vrGdciLyapunov f ω α η γ xStar (vrGdciTraj Q f α η γ (x₀, h₀) k ω')
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP) ≤
        (1 - min (α / 2) η) ^ k * vrGdciLyapunov f ω α η γ xStar (x₀, h₀) := by
  let P_traj : Measure (ℕ → ∀ i, Ξ i) := Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP
  let Φ : H × (Fin n → H) → ℝ := vrGdciLyapunov f ω α η γ xStar
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h0 : ∀ a : H, a = 0 := fun a ↦ Subsingleton.elim a 0
    refine ⟨fun m ↦ by simp [vrGdciLyapunov_apply, vrGdciSigma_apply, h0], ?_⟩
    simp [vrGdciLyapunov_apply, vrGdciSigma_apply, h0]
  · have hω : 0 ≤ ω := (hQ 0).nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hμLf : μ ≤ Lf := le_of_strongConvexOn_of_isLSmooth hf_sc hf_smooth
    have hμLmax : μ ≤ maxParam L :=
      le_of_strongConvexOn_of_isLSmooth hf_sc (isLSmooth_finiteSumObj_maxParam hsmooth)
    have hα_le1 : α ≤ 1 := hα.trans (inv_le_one_of_one_le₀ (by linarith))
    have hη_le1 : η ≤ 1 := by
      have h1 : 1 ≤ Lf / μ := (one_le_div hμ).mpr hμLf
      have h2 : 0 ≤ maxParam L / μ - 1 := sub_nonneg.mpr ((one_le_div hμ).mpr hμLmax)
      have h3 : 0 ≤ 6 * ω / (n : ℝ) := by positivity
      exact hη.trans (inv_le_one_of_one_le₀ (by nlinarith))
    have hγ0 : 0 ≤ γ := (inv_pos.mpr hμ).le.trans hγ_lo
    have hγ_neg : 1 - γ * μ ≤ 0 := sub_nonpos.mpr (by
      simpa [inv_mul_cancel₀ hμ.ne'] using mul_le_mul_of_nonneg_right hγ_lo hμ.le)
    have hden_pos : 0 < η * (Lf + 6 * maxParam L * ω / (n : ℝ)) := by
      have : 0 < Lf := hμ.trans_le hμLf
      have : 0 ≤ 6 * maxParam L * ω / (n : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hμ.trans_le hμLmax).le) hω) hn_pos.le
      positivity
    have hγ_cond : η * γ * (Lf + 6 * maxParam L * ω / (n : ℝ)) ≤ 1 + 6 * ω * η / (n : ℝ) := by
      have hmul := (le_div_iff₀ hden_pos).mp hγ_hi; linarith
    have hΦ_meas : Measurable Φ :=
      ((measurable_fst.sub measurable_const).norm).pow_const 2 |>.add
        (((Finset.measurable_sum Finset.univ fun i : Fin n ↦ fun _ ↦
          (((measurable_pi_apply i).comp measurable_snd).sub
            measurable_const).norm.pow_const 2).const_mul (n : ℝ)⁻¹).const_mul
          (4 * η ^ 2 * ω / (α * (n : ℝ))))
    have hΦ_nn : ∀ s, 0 ≤ Φ s := fun s ↦ vrGdciLyapunov_nonneg f hω hα0.le η γ xStar s
    have hstep_meas : Measurable (Function.uncurry fun s ξ ↦ vrGdciStep Q f α η γ s ξ) :=
      measurable_vrGdciStep hQ_meas hconv hsmooth α η γ
    have hstep_int :
        ∀ s : H × (Fin n → H), Integrable (fun ξ ↦ Φ (vrGdciStep Q f α η γ s ξ)) (Measure.pi μP) :=
      fun s ↦ integrable_vrGdciLyapunov_step hQ f α η γ xStar s
    let ρ : ℝ := 1 - min (α / 2) η
    have hρ_nn : 0 ≤ ρ := by
      dsimp only [ρ]
      rcases min_cases (α / 2) η with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hstep_le : ∀ s : H × (Fin n → H),
        ∫ ξ, Φ (vrGdciStep Q f α η γ s ξ) ∂(Measure.pi μP) ≤ ρ * Φ s + 0 := by
      intro s
      have h1 := integral_vrGdciLyapunov_step_le hQ hconv hsmooth hf_smooth hf_sc hα0 hα hη0.le
        hγ0 hγ_cond hxStar s
      have hR_coef : 1 - η * γ * μ + 6 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ) ≤ 1 - η := by
        have hprod : η * (1 - γ * μ) * (1 + 6 * ω * η / (n : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη0.le hγ_neg)
            (by positivity)
        have heq : 1 - η * γ * μ + 6 * ω * η ^ 2 / (n : ℝ) * (1 - γ * μ) =
            1 - η + η * (1 - γ * μ) * (1 + 6 * ω * η / (n : ℝ)) := by ring
        linarith
      have h1η : 1 - η ≤ ρ := by dsimp only [ρ]; linarith [min_le_right (α / 2) η]
      have h1α : 1 - α / 2 ≤ ρ := by dsimp only [ρ]; linarith [min_le_left (α / 2) η]
      have hterm1 := mul_le_mul_of_nonneg_right (hR_coef.trans h1η) (sq_nonneg ‖s.1 - xStar‖)
      have hterm2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1α (by positivity : 0 ≤ 4 * η ^ 2 * ω / (α * (n : ℝ))))
        (vrGdciSigma_nonneg f γ xStar s.2)
      dsimp only [Φ]; rw [vrGdciLyapunov_apply]; linarith
    have htraj := integrable_and_integral_iidTraj_le hstep_meas (x₀, h₀) hΦ_meas hΦ_nn hstep_int
      hstep_le
    let a : ℕ → ℝ := fun m ↦ ∫ ω', Φ (vrGdciTraj Q f α η γ (x₀, h₀) m ω') ∂P_traj
    have hstep' : ∀ m : ℕ, a (m + 1) ≤ ρ * a m := fun m ↦ by
      simpa only [a, vrGdciTraj, add_zero] using htraj.2 m
    have ha0 : a 0 = Φ (x₀, h₀) := by
      simp only [a, vrGdciTraj_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hunroll := hom_linear_recursion_unroll hρ_nn hstep' k
    rw [ha0] at hunroll
    exact ⟨fun m ↦ by simpa only [vrGdciTraj] using htraj.1 m, hunroll⟩

/-- Feasibility of the tight step-size $\gamma = \mu^{-1}$ in `vrGdci_convergence`: whenever
$\eta \le [L/\mu + \frac{6\omega}{n}(L_{\max}/\mu - 1)]^{-1}$, $\gamma = \mu^{-1}$ satisfies both
$\mu^{-1} \le \gamma$ and the upper step-size bound. -/
theorem vrGdci_tight_gamma_exists {n : ℕ} [NeZero n] {ω Lf Lmax μ η : ℝ}
    (hω : 0 ≤ ω) (hμ : 0 < μ) (hLf : μ ≤ Lf) (hLmax : μ ≤ Lmax) (hη0 : 0 < η)
    (hη : η ≤ (Lf / μ + 6 * ω / (n : ℝ) * (Lmax / μ - 1))⁻¹) :
    μ⁻¹ ≤ μ⁻¹ ∧ μ⁻¹ ≤ (1 + 6 * ω * η / (n : ℝ)) / (η * (Lf + 6 * Lmax * ω / (n : ℝ))) :=
  tight_gamma_exists (by norm_num) hω hμ hLf hLmax hη0 hη

end VRGDCI

end Papers.arxiv_2206_10452
