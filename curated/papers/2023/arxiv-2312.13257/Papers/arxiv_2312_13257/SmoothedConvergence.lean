module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MEstimator.ChiSquareRatio
public import PaperLib.Statistics.HighDimensional.MEstimator.GaussianStein
public import Papers.arxiv_2312_13257.Asymptotics
public import Papers.arxiv_2312_13257.Invariance
public import Papers.arxiv_2312_13257.SmoothedConvergenceSub

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.Instances.Matrix

/-!
# Convergence of Smoothed M-Estimators and Key Ridge Representation

Exports the ridge-smoothing convergence lemmas `lm:h_diff`, `lm:psi_diff`, and `lm:str_smoothed`
(re-exporting `SmoothedConvergenceSub.lean` via `public import` and proving `lm:str_smoothed`):
1. Convergence of unregularized and vanishing-ridge M-estimators (`\label{lm:h_diff}` in
   `SmoothedConvergenceSub.lean`): `toReal_ne_zero_pos_of_ne_dirac`,
   `existsUnique_systemSol_of_ne_dirac`, `lm_h_diff_cgmt`, and `lm_h_diff`.
2. Residual score convergence (`\label{lm:psi_diff}` in `SmoothedConvergenceSub.lean`):
   `lm_psi_diff_cgmt` and `lm_psi_diff`.
3. Key representation for the ridge-smoothed M-estimator:
   `str_smoothed_ratio_prob_bound`, `lm_str_smoothed_cgmt`, and `lm_str_smoothed`.

## Main declarations

- `Papers.arxiv_2312_13257.str_smoothed_ratio_prob_bound`
- `Papers.arxiv_2312_13257.lm_str_smoothed_cgmt`, `Papers.arxiv_2312_13257.lm_str_smoothed`

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 1085–1095, 1291–1553.

## Formalization notes

In `main.tex:1407`, a factor of `n` is omitted in the cross-term bound; the rigorous bound via
`2 n ‖h_μ‖ b ≤ n ‖h_μ‖^2 + n b^2` still gives `O(n^{2c}) ≤ O(n^{1-c})` for `c ∈ (0, 1/4]`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### Key Smoothed Representation (`lm:str_smoothed`, `main.tex:1085-1095, 1291-1442`) -/

section SmoothedRepresentation

private lemma differentiableAt_ridgeMEstimator_eps {n p : ℕ} {ρ : ℝ → ℝ} {μ : ℝ}
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (h : open scoped Matrix.Norms.Frobenius in
      DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        ridgeMEstimator ρ μ z'.2 z'.1) (ε, G)) :
    DifferentiableAt ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε := by
  open scoped Matrix.Norms.Frobenius in
  have hconst : DifferentiableAt ℝ (fun ε' : EuclideanSpace ℝ (Fin n) ↦ (ε', G)) ε :=
    differentiableAt_id.prodMk (differentiableAt_const G)
  exact h.comp ε hconst

private lemma differentiableAt_ridgeMEstimator_design {n p : ℕ} {ρ : ℝ → ℝ} {μ : ℝ}
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (h : open scoped Matrix.Norms.Frobenius in
      DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        ridgeMEstimator ρ μ z'.2 z'.1) (ε, G)) :
    open scoped Matrix.Norms.Frobenius in
    DifferentiableAt ℝ (fun G' ↦ ridgeMEstimator ρ μ G' ε) G := by
  open scoped Matrix.Norms.Frobenius in
  have hconst : DifferentiableAt ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦ (ε, G')) G :=
    (differentiableAt_const ε).prodMk differentiableAt_id
  exact h.comp G hconst

private lemma sq_add_le_two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma add_mul_add_ge_diag {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : a * x + b * y ≤ (a + b) * (x + y) := by
  nlinarith

open scoped Matrix.Norms.Frobenius in
private lemma str_smoothed_col_sums {n p : ℕ} {μ : ℝ} (hc_pos : 0 < (n : ℝ) * μ)
    (G : Matrix (Fin n) (Fin p) ℝ) {d : Fin n → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd1 : ∀ k, d k ≤ 1) :
    let A := smoothedInvHessian G d ((n : ℝ) * μ)
    let V := smoothedJacobianMatrix G d ((n : ℝ) * μ)
    let D := Matrix.diagonal d
    let c₀ : ℝ := ((n : ℝ) * μ)⁻¹ ^ 2
    Aᵀ = A ∧
      ∑ j : Fin p, ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 ≤ (p : ℝ) * c₀ ∧
      ∑ k : Fin n, ‖(A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 ≤
        (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∧
      ∑ j : Fin p, ‖(D * G * A).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 ≤
        (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∧
      ∑ k : Fin n, ‖V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 ≤ (n : ℝ) := by
  intro A V D c₀
  have hM := posDef_gram_add_smul hd0 hc_pos G
  have hA_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ ((n : ℝ) * μ)⁻¹ := hM.2.2.2.2
  have hA_sym : Aᵀ = A := by
    have hMsym : (Gᵀ * D * G + ((n : ℝ) * μ) • (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ =
        Gᵀ * D * G + ((n : ℝ) * μ) • 1 := by
      dsimp only [D]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1.eq
    dsimp [A]
    rw [smoothedInvHessian_def, Matrix.transpose_nonsing_inv, hMsym]
  have hV_bds := smoothedJacobianMatrix_bounds hd0 hd1 hc_pos G
  have hD_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ ≤ 1 :=
    norm_diagonal_toEuclideanCLM_le_one hd0 hd1
  have hA_col_sum : ∑ j : Fin p, ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 ≤
      (p : ℝ) * c₀ := by
    calc ∑ j : Fin p, ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2
        ≤ (p : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
          sum_toEuclideanLin_single_norm_sq A
      _ ≤ (p : ℝ) * c₀ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p)
          have hA2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 ≤ c₀ := by
            dsimp [c₀]; exact pow_le_pow_left₀ (norm_nonneg _) hA_op 2
          exact hA2
  have hAGt_col_sum : ∑ k : Fin n, ‖(A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 ≤
      (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    rw [sum_toEuclideanLin_single_norm_sq_transpose]
    have htrans : (A * Gᵀ)ᵀ = G * A := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hA_sym]
    rw [htrans]
    have hop_mul : ‖(G * A).toEuclideanLin.toContinuousLinearMap‖ ≤
        ‖G.toEuclideanLin.toContinuousLinearMap‖ * ((n : ℝ) * μ)⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖(G * A).toEuclideanLin v‖ ≤ _
      rw [toEuclideanLin_mul_eq]
      calc ‖G.toEuclideanLin (A.toEuclideanLin v)‖
          ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖A.toEuclideanLin v‖ :=
            G.toEuclideanLin.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ *
              (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v)
              (norm_nonneg _)
        _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * (((n : ℝ) * μ)⁻¹ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_op (norm_nonneg _))
              (norm_nonneg _)
        _ = ‖G.toEuclideanLin.toContinuousLinearMap‖ * ((n : ℝ) * μ)⁻¹ * ‖v‖ := by ring
    calc ∑ j : Fin p, ‖(G * A).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2
        ≤ (p : ℝ) * ‖(G * A).toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
          sum_toEuclideanLin_single_norm_sq (G * A)
      _ ≤ (p : ℝ) * (‖G.toEuclideanLin.toContinuousLinearMap‖ * ((n : ℝ) * μ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hop_mul 2)
            (Nat.cast_nonneg p)
      _ = (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
          dsimp [c₀]; ring
  have hDGA_col_sum : ∑ j : Fin p,
      ‖(D * G * A).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 ≤
      (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    have hop_mul : ‖(D * G * A).toEuclideanLin.toContinuousLinearMap‖ ≤
        ‖G.toEuclideanLin.toContinuousLinearMap‖ * ((n : ℝ) * μ)⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖(D * G * A).toEuclideanLin v‖ ≤ _
      rw [toEuclideanLin_mul_eq, toEuclideanLin_mul_eq]
      calc ‖D.toEuclideanLin (G.toEuclideanLin (A.toEuclideanLin v))‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ *
              ‖G.toEuclideanLin (A.toEuclideanLin v)‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℝ) D).le_opNorm _
        _ ≤ 1 * (‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖A.toEuclideanLin v‖) :=
            mul_le_mul hD_op (G.toEuclideanLin.toContinuousLinearMap.le_opNorm _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖G.toEuclideanLin.toContinuousLinearMap‖ * (((n : ℝ) * μ)⁻¹ * ‖v‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              zero_le_one
            exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right hA_op (norm_nonneg _))
        _ = ‖G.toEuclideanLin.toContinuousLinearMap‖ * ((n : ℝ) * μ)⁻¹ * ‖v‖ := by ring
    calc ∑ j : Fin p, ‖(D * G * A).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2
        ≤ (p : ℝ) * ‖(D * G * A).toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
          sum_toEuclideanLin_single_norm_sq (D * G * A)
      _ ≤ (p : ℝ) * (‖G.toEuclideanLin.toContinuousLinearMap‖ * ((n : ℝ) * μ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hop_mul 2)
            (Nat.cast_nonneg p)
      _ = (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
          dsimp [c₀]; ring
  have hV_col_sum :
      ∑ k : Fin n, ‖V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 ≤ (n : ℝ) := by
    calc ∑ k : Fin n, ‖V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2
        ≤ (n : ℝ) * ‖V.toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
          sum_toEuclideanLin_single_norm_sq V
      _ ≤ (n : ℝ) * 1 ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV_bds.2.2.2.2 2)
            (Nat.cast_nonneg n)
      _ = (n : ℝ) := by ring
  exact ⟨hA_sym, hA_col_sum, hAGt_col_sum, hDGA_col_sum, hV_col_sum⟩

open scoped Matrix.Norms.Frobenius in
private lemma str_smoothed_energy_bound {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hρ : AsLoss ρ) (ε : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin n) (Fin p) ℝ)
    (hdiff_G : DifferentiableAt ℝ (fun G' ↦ ridgeMEstimator ρ μ G' ε) G)
    (hdiff_ψ : ∀ i : Fin n, DifferentiableAt ℝ (deriv ρ)
      (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i)) :
    let h_μ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p) :=
      fun G' ↦ ridgeMEstimator ρ μ G' ε
    let ψ_μ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) :=
      fun G' ↦ vecMap (deriv ρ) (ε - G'.toEuclideanLin (h_μ G'))
    let c₀ : ℝ := ((n : ℝ) * μ)⁻¹ ^ 2
    let ξ : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G' ↦
      (‖h_μ G'‖ ^ 2 + ‖ψ_μ G'‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
        (‖fderiv ℝ h_μ G' (Matrix.single k j 1)‖ ^ 2 +
          ‖fderiv ℝ ψ_μ G' (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
    let ξ_dom : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G' ↦
      2 * (p : ℝ) * (n : ℝ) * c₀ + 2 +
        4 * (p : ℝ) * c₀ * ‖G'.toEuclideanLin.toContinuousLinearMap‖ ^ 2
    ξ G ≤ ξ_dom G := by
  intro h_μ ψ_μ c₀ ξ ξ_dom
  let den : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G' ↦ ‖h_μ G'‖ ^ 2 + ‖ψ_μ G'‖ ^ 2 / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < (n : ℝ) * μ := mul_pos hn_pos hμ
  set r := ε - G.toEuclideanLin (h_μ G)
  set d := fun k : Fin n ↦ deriv (deriv ρ) (r k)
  set A := smoothedInvHessian G d ((n : ℝ) * μ)
  set V := smoothedJacobianMatrix G d ((n : ℝ) * μ)
  set D := Matrix.diagonal d
  have hd0 : ∀ k : Fin n, 0 ≤ d k := fun k ↦ hρ.monotone_deriv.deriv_nonneg
  have hd1 : ∀ k : Fin n, d k ≤ 1 := fun k ↦ by
    have hnd := norm_deriv_le_of_lipschitz (x₀ := r k) hρ.lipschitzOne
    rw [Real.norm_eq_abs, NNReal.coe_one] at hnd
    exact le_of_abs_le hnd
  have hd_sq : ∀ k : Fin n, (d k) ^ 2 ≤ 1 := fun k ↦ pow_le_one₀ (hd0 k) (hd1 k)
  obtain ⟨_, hA_col_sum, hAGt_col_sum, hDGA_col_sum, hV_col_sum⟩ :=
    str_smoothed_col_sums hc_pos G hd0 hd1
  have hξ_h : ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ h_μ G (Matrix.single k j 1)‖ ^ 2 ≤
      2 * (p : ℝ) * c₀ * ((n : ℝ) + ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) * den G := by
    have hterm (k : Fin n) (j : Fin p) :
        ‖fderiv ℝ h_μ G (Matrix.single k j 1)‖ ^ 2 ≤
          2 * ((deriv ρ (r k)) ^ 2 * ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2) +
            2 * ((h_μ G j) ^ 2 * ‖(A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2) := by
      rw [fderiv_ridgeMEstimator_design_single hn hμ hρ.convex hρ.differentiable hdiff_G hdiff_ψ]
      have htri : ‖deriv ρ (r k) • A.toEuclideanLin (EuclideanSpace.single j 1) -
            (d k * h_μ G j) • (A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 ≤
          2 * ‖deriv ρ (r k) • A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 +
            2 * ‖(d k * h_μ G j) • (A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (sq_add_le_two_sq _ _)
      refine htri.trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs, mul_pow]
      have hdk : (d k) ^ 2 * (h_μ G j) ^ 2 ≤ 1 * (h_μ G j) ^ 2 :=
        mul_le_mul_of_nonneg_right (hd_sq k) (sq_nonneg _)
      rw [one_mul] at hdk
      gcongr
    have hcomm :
        ∑ k : Fin n, ∑ j : Fin p,
          (h_μ G j) ^ 2 * ‖(A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 =
        ∑ j : Fin p, ∑ k : Fin n,
          (h_μ G j) ^ 2 * ‖(A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 :=
      Finset.sum_comm
    calc ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ h_μ G (Matrix.single k j 1)‖ ^ 2
        ≤ ∑ k : Fin n, ∑ j : Fin p,
            (2 * ((deriv ρ (r k)) ^ 2 * ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2) +
              2 * ((h_μ G j) ^ 2 *
                ‖(A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2)) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm k j
      _ = 2 * (∑ k : Fin n, (deriv ρ (r k)) ^ 2) *
            (∑ j : Fin p, ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2) +
          2 * (∑ j : Fin p, (h_μ G j) ^ 2) *
            (∑ k : Fin n, ‖(A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hcomm]
          simp_rw [← Finset.mul_sum]
          simp_rw [← Finset.sum_mul]
          ring
      _ = 2 * ‖ψ_μ G‖ ^ 2 * (∑ j : Fin p, ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2) +
          2 * ‖h_μ G‖ ^ 2 *
            (∑ k : Fin n, ‖(A * Gᵀ).toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2) := by
          have hψ_sq : ‖ψ_μ G‖ ^ 2 = ∑ k : Fin n, (deriv ρ (r k)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [ψ_μ, r, Real.norm_eq_abs, sq_abs]
          have hh_sq : ‖h_μ G‖ ^ 2 = ∑ j : Fin p, (h_μ G j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Real.norm_eq_abs, sq_abs]
          rw [hψ_sq, hh_sq]
      _ ≤ 2 * ‖ψ_μ G‖ ^ 2 * ((p : ℝ) * c₀) +
          2 * ‖h_μ G‖ ^ 2 * ((p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) := by
          gcongr
      _ = 2 * (p : ℝ) * c₀ * (‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖h_μ G‖ ^ 2 +
            (n : ℝ) * (‖ψ_μ G‖ ^ 2 / (n : ℝ))) := by
          field_simp [hn_pos.ne']; ring
      _ ≤ 2 * (p : ℝ) * c₀ * ((n : ℝ) +
            ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) * den G := by
          rw [mul_assoc (2 * (p : ℝ) * c₀)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [den]
          rw [add_comm (n : ℝ)]
          exact add_mul_add_ge_diag (sq_nonneg _) hn_pos.le (sq_nonneg _) (by positivity)
  have hξ_ψ : (∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ ψ_μ G (Matrix.single k j 1)‖ ^ 2) /
        (n : ℝ) ≤
      2 * ((p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) * den G := by
    have hterm (k : Fin n) (j : Fin p) :
        ‖fderiv ℝ ψ_μ G (Matrix.single k j 1)‖ ^ 2 ≤
          2 * ((deriv ρ (r k)) ^ 2 *
              ‖(D * G * A).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2) +
            2 * ((h_μ G j) ^ 2 * ‖V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2) := by
      rw [fderiv_vecMap_ridge_design_single hn hμ hρ.convex hρ.differentiable hdiff_G hdiff_ψ]
      have htri : ‖-(deriv ρ (r k) • (D * G * A).toEuclideanLin (EuclideanSpace.single j 1)) -
            h_μ G j • V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 ≤
          2 * ‖deriv ρ (r k) • (D * G * A).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 +
            2 * ‖h_μ G j • V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 := by
        have h1 : ‖-(deriv ρ (r k) • (D * G * A).toEuclideanLin (EuclideanSpace.single j 1)) -
            h_μ G j • V.toEuclideanLin (EuclideanSpace.single k 1)‖ ≤
            ‖deriv ρ (r k) • (D * G * A).toEuclideanLin (EuclideanSpace.single j 1)‖ +
              ‖h_μ G j • V.toEuclideanLin (EuclideanSpace.single k 1)‖ := by
          simpa [norm_neg] using norm_sub_le
            (-(deriv ρ (r k) • (D * G * A).toEuclideanLin (EuclideanSpace.single j 1)))
            (h_μ G j • V.toEuclideanLin (EuclideanSpace.single k 1))
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sq_add_le_two_sq _ _)
      refine htri.trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]
    have hcomm :
        ∑ k : Fin n, ∑ j : Fin p,
          (h_μ G j) ^ 2 * ‖V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 =
        ∑ j : Fin p, ∑ k : Fin n,
          (h_μ G j) ^ 2 * ‖V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2 :=
      Finset.sum_comm
    have hsum_le : ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ ψ_μ G (Matrix.single k j 1)‖ ^ 2 ≤
        2 * ‖ψ_μ G‖ ^ 2 *
          ((p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) +
          2 * ‖h_μ G‖ ^ 2 * (n : ℝ) := by
      calc ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ ψ_μ G (Matrix.single k j 1)‖ ^ 2
          ≤ ∑ k : Fin n, ∑ j : Fin p,
              (2 * ((deriv ρ (r k)) ^ 2 *
                  ‖(D * G * A).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2) +
                2 * ((h_μ G j) ^ 2 * ‖V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2)) :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm k j
        _ = 2 * ‖ψ_μ G‖ ^ 2 *
              (∑ j : Fin p, ‖(D * G * A).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2) +
            2 * ‖h_μ G‖ ^ 2 *
              (∑ k : Fin n, ‖V.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2) := by
            have hψ_sq : ‖ψ_μ G‖ ^ 2 = ∑ k : Fin n, (deriv ρ (r k)) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [ψ_μ, r, Real.norm_eq_abs, sq_abs]
            have hh_sq : ‖h_μ G‖ ^ 2 = ∑ j : Fin p, (h_μ G j) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [Real.norm_eq_abs, sq_abs]
            rw [hψ_sq, hh_sq]
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hcomm]
            simp_rw [← Finset.mul_sum]
            simp_rw [← Finset.sum_mul]
            ring
        _ ≤ 2 * ‖ψ_μ G‖ ^ 2 *
              ((p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) +
            2 * ‖h_μ G‖ ^ 2 * (n : ℝ) := by
            gcongr
    refine (div_le_div_of_nonneg_right hsum_le hn_pos.le).trans ?_
    have hrew : (2 * ‖ψ_μ G‖ ^ 2 * ((p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) +
        2 * ‖h_μ G‖ ^ 2 * (n : ℝ)) / (n : ℝ) =
        2 * ((p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) *
          (‖ψ_μ G‖ ^ 2 / (n : ℝ)) + 2 * ‖h_μ G‖ ^ 2 := by
      field_simp [hn_pos.ne']
    rw [hrew]
    have h1 : 1 * ‖h_μ G‖ ^ 2 +
          (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
            (‖ψ_μ G‖ ^ 2 / (n : ℝ)) ≤
        (1 + (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) * den G := by
      dsimp [den]
      exact add_mul_add_ge_diag zero_le_one (by positivity) (sq_nonneg _) (by positivity)
    calc 2 * ((p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) *
            (‖ψ_μ G‖ ^ 2 / (n : ℝ)) + 2 * ‖h_μ G‖ ^ 2
        = 2 * (1 * ‖h_μ G‖ ^ 2 +
            (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
              (‖ψ_μ G‖ ^ 2 / (n : ℝ))) := by ring
      _ ≤ 2 * ((1 + (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) * den G) :=
          mul_le_mul_of_nonneg_left h1 zero_le_two
      _ = 2 * ((p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) * den G := by
          ring
  have htot : ∑ k : Fin n, ∑ j : Fin p,
        (‖fderiv ℝ h_μ G (Matrix.single k j 1)‖ ^ 2 +
          ‖fderiv ℝ ψ_μ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) ≤
      ξ_dom G * den G := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
    have hsum_eq : ξ_dom G * den G =
        2 * (p : ℝ) * c₀ * ((n : ℝ) + ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) * den G +
          2 * ((p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) * den G := by
      dsimp [ξ_dom]; ring
    rw [hsum_eq]
    exact add_le_add hξ_h hξ_ψ
  by_cases hden0 : den G = 0
  · have hξ0 : ξ G = 0 := by
      dsimp [ξ]
      have hden0' : ‖h_μ G‖ ^ 2 + ‖ψ_μ G‖ ^ 2 / (n : ℝ) = 0 := hden0
      rw [hden0', inv_zero, zero_mul]
    rw [hξ0]
    dsimp [ξ_dom]; positivity
  · have hden_pos : 0 < den G := lt_of_le_of_ne (by dsimp [den]; positivity) (Ne.symm hden0)
    calc ξ G = (den G)⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
            (‖fderiv ℝ h_μ G (Matrix.single k j 1)‖ ^ 2 +
              ‖fderiv ℝ ψ_μ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) := rfl
      _ ≤ (den G)⁻¹ * (ξ_dom G * den G) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hden_pos.le)
      _ = ξ_dom G := by field_simp [hden0]

open scoped Matrix.Norms.Frobenius in
private lemma str_smoothed_kkt_bound {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hρ : AsLoss ρ) (ε : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin n) (Fin p) ℝ)
    (hdiff_G : DifferentiableAt ℝ (fun G' ↦ ridgeMEstimator ρ μ G' ε) G)
    (hdiff_eps : DifferentiableAt ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε)
    (hdiff_ψ : ∀ i : Fin n, DifferentiableAt ℝ (deriv ρ)
      (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i)) :
    let h_μ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p) :=
      fun G' ↦ ridgeMEstimator ρ μ G' ε
    let ψ_μ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) :=
      fun G' ↦ vecMap (deriv ρ) (ε - G'.toEuclideanLin (h_μ G'))
    let trV_μ : Matrix (Fin n) (Fin p) ℝ → ℝ :=
      fun G' ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - G'.toEuclideanLin (ridgeMEstimator ρ μ G' ε'))) ε
    let den : Matrix (Fin n) (Fin p) ℝ → ℝ :=
      fun G' ↦ ‖h_μ G'‖ ^ 2 + ‖ψ_μ G'‖ ^ 2 / (n : ℝ)
    let c₀ : ℝ := ((n : ℝ) * μ)⁻¹ ^ 2
    let kkt_dom : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G' ↦
      2 * (n : ℝ) * μ ^ 2 + 2 * (n : ℝ) * μ + 1 +
        3 * (n : ℝ) * c₀ * ‖G'.toEuclideanLin.toContinuousLinearMap‖ ^ 2
    |(n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2 -
        (trV_μ G ^ 2 / (n : ℝ)) * ‖h_μ G‖ ^ 2| / den G ≤ kkt_dom G ∧
      trV_μ G = (smoothedJacobianMatrix G (fun i ↦ deriv (deriv ρ)
        (ε i - (G.toEuclideanLin (h_μ G)) i)) ((n : ℝ) * μ)).trace := by
  intro h_μ ψ_μ trV_μ den c₀ kkt_dom
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < (n : ℝ) * μ := mul_pos hn_pos hμ
  set r := ε - G.toEuclideanLin (h_μ G)
  set d := fun k : Fin n ↦ deriv (deriv ρ) (r k)
  set A := smoothedInvHessian G d ((n : ℝ) * μ)
  set V := smoothedJacobianMatrix G d ((n : ℝ) * μ)
  set D := Matrix.diagonal d
  have hd0 : ∀ k : Fin n, 0 ≤ d k := fun k ↦ hρ.monotone_deriv.deriv_nonneg
  have hd1 : ∀ k : Fin n, d k ≤ 1 := fun k ↦ by
    have hnd := norm_deriv_le_of_lipschitz (x₀ := r k) hρ.lipschitzOne
    rw [Real.norm_eq_abs, NNReal.coe_one] at hnd
    exact le_of_abs_le hnd
  have hM := posDef_gram_add_smul hd0 hc_pos G
  have hA_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ ((n : ℝ) * μ)⁻¹ := hM.2.2.2.2
  have hA_sym : Aᵀ = A := (str_smoothed_col_sums hc_pos G hd0 hd1).1
  have hV_bds := smoothedJacobianMatrix_bounds hd0 hd1 hc_pos G
  have hD_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ ≤ 1 :=
    norm_diagonal_toEuclideanCLM_le_one hd0 hd1
  have htrV_eq : trV_μ G = V.trace := by
    dsimp [trV_μ, V, d, r, h_μ]
    exact jacobianTrace_eq_matrix_trace
      (fderiv_vecMap_ridge_eps hn hμ hρ.convex hρ.differentiable hdiff_eps hdiff_ψ)
  have hG_norm : ‖G.toEuclideanLin.toContinuousLinearMap‖ =
      ‖Gᵀ.toEuclideanLin.toContinuousLinearMap‖ :=
    (norm_toEuclideanCLM_transpose G).symm
  have hkkt := kkt_ridgeMEstimatorObj hn hρ.differentiable
    (isMinOn_ridgeMEstimator hμ hρ.convex hρ.differentiable G ε)
  let w : EuclideanSpace ℝ (Fin p) := (A * Gᵀ * D).toEuclideanLin (ψ_μ G)
  let u : EuclideanSpace ℝ (Fin p) := ((n : ℝ) * μ) • h_μ G + w
  have hS_eq : ∀ j : Fin p,
      (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) =
        (V.trace • h_μ G + u) j := fun j ↦ by
    have h1 : ⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ = ((n : ℝ) * μ) * h_μ G j := by
      have hgt : (Gᵀ.toEuclideanLin (ψ_μ G)) j =
          ⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ := by
        rw [PiLp.inner_apply, Matrix.toLpLin_apply]
        simp [Matrix.mulVec, dotProduct, RCLike.inner_apply]
      rw [← hgt, hkkt, PiLp.smul_apply, smul_eq_mul]
    have h2 : ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i =
        -w j - V.trace * h_μ G j := by
      have hmul_single {m₁ m₂ : ℕ} (M : Matrix (Fin m₁) (Fin m₂) ℝ) (a : Fin m₁) (b : Fin m₂) :
          (M *ᵥ (EuclideanSpace.single b (1 : ℝ)).ofLp) a = M a b := by
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
      have hfd (i : Fin n) : (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i =
          -(ψ_μ G i * (D * G * A) i j) - h_μ G j * V i i := by
        rw [fderiv_vecMap_ridge_design_single hn hμ hρ.convex hρ.differentiable hdiff_G hdiff_ψ]
        simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.sub_apply,
          Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.toLpLin_apply]
        rw [hmul_single, hmul_single]
        rfl
      simp_rw [hfd, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hVtr : ∑ i : Fin n, V i i = V.trace := rfl
      have hDGA_sum : ∑ i : Fin n, ψ_μ G i * (D * G * A) i j = w j := by
        have htrans : (D * G * A)ᵀ = A * Gᵀ * D := by
          simp [Matrix.transpose_mul, hA_sym, D, Matrix.diagonal_transpose, Matrix.mul_assoc]
        have heq : ∀ i : Fin n, ψ_μ G i * (D * G * A) i j = (A * Gᵀ * D) j i * ψ_μ G i :=
          fun i ↦ by rw [← Matrix.transpose_apply (D * G * A) j i, htrans, mul_comm]
        simp_rw [heq]
        simp [w, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hVtr, Finset.sum_neg_distrib, hDGA_sum]
      ring
    rw [h1, h2]
    simp [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hS_norm_sq : ∑ j : Fin p,
      (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2 =
      ‖V.trace • h_μ G + u‖ ^ 2 := by
    simp_rw [hS_eq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hw_norm :
      ‖w‖ ≤ ((n : ℝ) * μ)⁻¹ * ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖ψ_μ G‖ := by
    dsimp [w]
    rw [toEuclideanLin_mul_eq, toEuclideanLin_mul_eq]
    have h1 : ‖A.toEuclideanLin (Gᵀ.toEuclideanLin (D.toEuclideanLin (ψ_μ G)))‖ ≤
        ((n : ℝ) * μ)⁻¹ * ‖Gᵀ.toEuclideanLin (D.toEuclideanLin (ψ_μ G))‖ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hA_op (norm_nonneg _))
    have h2 : ‖Gᵀ.toEuclideanLin (D.toEuclideanLin (ψ_μ G))‖ ≤
        ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖D.toEuclideanLin (ψ_μ G)‖ := by
      rw [hG_norm]
      exact Gᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    have h3 : ‖D.toEuclideanLin (ψ_μ G)‖ ≤ ‖ψ_μ G‖ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) D).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hD_op)
    refine (h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) (by positivity))).trans_eq ?_
    ring
  have hu_norm : ‖u‖ ≤ ((n : ℝ) * μ) * ‖h_μ G‖ + ‖w‖ := by
    calc ‖u‖ ≤ ‖((n : ℝ) * μ) • h_μ G‖ + ‖w‖ := norm_add_le _ _
      _ = ((n : ℝ) * μ) * ‖h_μ G‖ + ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hVtr_abs : |V.trace| ≤ (n : ℝ) := by
    rw [abs_of_nonneg hV_bds.2.2.1]; exact hV_bds.2.2.2.1
  have hdiff_V : |‖V.trace • h_μ G + u‖ ^ 2 - V.trace ^ 2 * ‖h_μ G‖ ^ 2| ≤
      (2 * (n : ℝ) ^ 2 * μ ^ 2 + 2 * (n : ℝ) ^ 2 * μ + (n : ℝ)) * ‖h_μ G‖ ^ 2 +
        (2 + (n : ℝ)) * ‖w‖ ^ 2 := by
    have hid : ‖V.trace • h_μ G + u‖ ^ 2 - V.trace ^ 2 * ‖h_μ G‖ ^ 2 =
        2 * ⟪V.trace • h_μ G, u⟫_ℝ + ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hinner_abs : |2 * ⟪V.trace • h_μ G, u⟫_ℝ| ≤ 2 * ‖V.trace • h_μ G‖ * ‖u‖ := by
      rw [abs_mul, abs_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
    have hcs : |2 * ⟪V.trace • h_μ G, u⟫_ℝ + ‖u‖ ^ 2| ≤
        2 * ‖V.trace • h_μ G‖ * ‖u‖ + ‖u‖ ^ 2 :=
      (abs_add_le _ _).trans (add_le_add hinner_abs (by rw [abs_of_nonneg (sq_nonneg _)]))
    have hVu : ‖V.trace • h_μ G‖ ≤ (n : ℝ) * ‖h_μ G‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hVtr_abs (norm_nonneg _)
    have hu2 : ‖u‖ ^ 2 ≤ 2 * (((n : ℝ) * μ) * ‖h_μ G‖) ^ 2 + 2 * ‖w‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2).trans (sq_add_le_two_sq _ _)
    have hamgm :
        2 * (n : ℝ) * ‖h_μ G‖ * ‖w‖ ≤ (n : ℝ) * ‖h_μ G‖ ^ 2 + (n : ℝ) * ‖w‖ ^ 2 := by
      calc 2 * (n : ℝ) * ‖h_μ G‖ * ‖w‖ = (n : ℝ) * (2 * ‖h_μ G‖ * ‖w‖) := by ring
        _ ≤ (n : ℝ) * (‖h_μ G‖ ^ 2 + ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (two_mul_le_sq_add_sq _ _) hn_pos.le
        _ = (n : ℝ) * ‖h_μ G‖ ^ 2 + (n : ℝ) * ‖w‖ ^ 2 := by ring
    rw [hid]
    calc |2 * ⟪V.trace • h_μ G, u⟫_ℝ + ‖u‖ ^ 2|
        ≤ 2 * ‖V.trace • h_μ G‖ * ‖u‖ + ‖u‖ ^ 2 := hcs
      _ ≤ 2 * ((n : ℝ) * ‖h_μ G‖) * (((n : ℝ) * μ) * ‖h_μ G‖ + ‖w‖) +
            (2 * (((n : ℝ) * μ) * ‖h_μ G‖) ^ 2 + 2 * ‖w‖ ^ 2) :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hVu zero_le_two) hu_norm
            (norm_nonneg _) (by positivity)) hu2
      _ = 2 * (n : ℝ) ^ 2 * μ ^ 2 * ‖h_μ G‖ ^ 2 + 2 * (n : ℝ) ^ 2 * μ * ‖h_μ G‖ ^ 2 +
            2 * (n : ℝ) * ‖h_μ G‖ * ‖w‖ + 2 * ‖w‖ ^ 2 := by ring
      _ ≤ 2 * (n : ℝ) ^ 2 * μ ^ 2 * ‖h_μ G‖ ^ 2 + 2 * (n : ℝ) ^ 2 * μ * ‖h_μ G‖ ^ 2 +
            ((n : ℝ) * ‖h_μ G‖ ^ 2 + (n : ℝ) * ‖w‖ ^ 2) + 2 * ‖w‖ ^ 2 := by linarith
      _ = (2 * (n : ℝ) ^ 2 * μ ^ 2 + 2 * (n : ℝ) ^ 2 * μ + (n : ℝ)) * ‖h_μ G‖ ^ 2 +
            (2 + (n : ℝ)) * ‖w‖ ^ 2 := by ring
  have hw_sq :
      ‖w‖ ^ 2 ≤ c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖ψ_μ G‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
    refine h1.trans_eq ?_
    dsimp [c₀]; ring
  have hkkt_bd : |(n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2 -
        (trV_μ G ^ 2 / (n : ℝ)) * ‖h_μ G‖ ^ 2| / den G ≤ kkt_dom G := by
    have hnum_eq : (n : ℝ)⁻¹ * ∑ j : Fin p,
          (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2 -
          (trV_μ G ^ 2 / (n : ℝ)) * ‖h_μ G‖ ^ 2 =
        (n : ℝ)⁻¹ * (‖V.trace • h_μ G + u‖ ^ 2 - V.trace ^ 2 * ‖h_μ G‖ ^ 2) := by
      rw [hS_norm_sq, htrV_eq, div_eq_inv_mul]; ring
    have hnum_le : |(n : ℝ)⁻¹ * (‖V.trace • h_μ G + u‖ ^ 2 - V.trace ^ 2 * ‖h_μ G‖ ^ 2)| ≤
        kkt_dom G * den G := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have h2n : (2 + (n : ℝ)) / (n : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hn_pos]; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
      have hmul_w : (n : ℝ)⁻¹ * ((2 + (n : ℝ)) * ‖w‖ ^ 2) ≤
          3 * (n : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
            (‖ψ_μ G‖ ^ 2 / (n : ℝ)) := by
        calc (n : ℝ)⁻¹ * ((2 + (n : ℝ)) * ‖w‖ ^ 2)
            = ((2 + (n : ℝ)) / (n : ℝ)) * ‖w‖ ^ 2 := by ring
          _ ≤ 3 * (c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖ψ_μ G‖ ^ 2) :=
              mul_le_mul h2n hw_sq (sq_nonneg _) (by positivity)
          _ = 3 * (n : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
                (‖ψ_μ G‖ ^ 2 / (n : ℝ)) := by field_simp [hn_pos.ne']
      have hmul_h : (n : ℝ)⁻¹ *
            ((2 * (n : ℝ) ^ 2 * μ ^ 2 + 2 * (n : ℝ) ^ 2 * μ + (n : ℝ)) * ‖h_μ G‖ ^ 2) =
          (2 * (n : ℝ) * μ ^ 2 + 2 * (n : ℝ) * μ + 1) * ‖h_μ G‖ ^ 2 := by
        field_simp [hn_pos.ne']
      have hc1 : (0 : ℝ) ≤ 2 * (n : ℝ) * μ ^ 2 + 2 * (n : ℝ) * μ + 1 := by positivity
      have hc2 : (0 : ℝ) ≤
          3 * (n : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by positivity
      calc (n : ℝ)⁻¹ * |‖V.trace • h_μ G + u‖ ^ 2 - V.trace ^ 2 * ‖h_μ G‖ ^ 2|
          ≤ (n : ℝ)⁻¹ *
              ((2 * (n : ℝ) ^ 2 * μ ^ 2 + 2 * (n : ℝ) ^ 2 * μ + (n : ℝ)) * ‖h_μ G‖ ^ 2 +
                (2 + (n : ℝ)) * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_V (inv_nonneg.mpr hn_pos.le)
        _ = (2 * (n : ℝ) * μ ^ 2 + 2 * (n : ℝ) * μ + 1) * ‖h_μ G‖ ^ 2 +
              (n : ℝ)⁻¹ * ((2 + (n : ℝ)) * ‖w‖ ^ 2) := by
            rw [mul_add, hmul_h]
        _ ≤ (2 * (n : ℝ) * μ ^ 2 + 2 * (n : ℝ) * μ + 1) * ‖h_μ G‖ ^ 2 +
              3 * (n : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
                (‖ψ_μ G‖ ^ 2 / (n : ℝ)) := by linarith
        _ ≤ kkt_dom G * den G := by
            dsimp [kkt_dom, den]
            exact add_mul_add_ge_diag hc1 hc2 (sq_nonneg _) (by positivity)
    rw [hnum_eq]
    by_cases hden0 : den G = 0
    · simp only [hden0, div_zero]
      dsimp [kkt_dom]; positivity
    · have hden_pos : 0 < den G := lt_of_le_of_ne (by dsimp [den]; positivity) (Ne.symm hden0)
      exact (div_le_iff₀ hden_pos).mpr hnum_le
  exact ⟨hkkt_bd, htrV_eq⟩

open scoped Matrix.Norms.Frobenius in
private lemma str_smoothed_pointwise_bounds {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hρ : AsLoss ρ) (ε : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin n) (Fin p) ℝ)
    (hdiff_z : DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
      ridgeMEstimator ρ μ z'.2 z'.1) (ε, G))
    (hdiff_ψ : ∀ i : Fin n, DifferentiableAt ℝ (deriv ρ)
      (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i)) :
    let h_μ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p) :=
      fun G' ↦ ridgeMEstimator ρ μ G' ε
    let ψ_μ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) :=
      fun G' ↦ vecMap (deriv ρ) (ε - G'.toEuclideanLin (h_μ G'))
    let trV_μ : Matrix (Fin n) (Fin p) ℝ → ℝ :=
      fun G' ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - G'.toEuclideanLin (ridgeMEstimator ρ μ G' ε'))) ε
    let den : Matrix (Fin n) (Fin p) ℝ → ℝ :=
      fun G' ↦ ‖h_μ G'‖ ^ 2 + ‖ψ_μ G'‖ ^ 2 / (n : ℝ)
    let c₀ : ℝ := ((n : ℝ) * μ)⁻¹ ^ 2
    let ξ : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G' ↦
      (‖h_μ G'‖ ^ 2 + ‖ψ_μ G'‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
        (‖fderiv ℝ h_μ G' (Matrix.single k j 1)‖ ^ 2 +
          ‖fderiv ℝ ψ_μ G' (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
    let ξ_dom : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G' ↦
      2 * (p : ℝ) * (n : ℝ) * c₀ + 2 +
        4 * (p : ℝ) * c₀ * ‖G'.toEuclideanLin.toContinuousLinearMap‖ ^ 2
    let kkt_dom : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G' ↦
      2 * (n : ℝ) * μ ^ 2 + 2 * (n : ℝ) * μ + 1 +
        3 * (n : ℝ) * c₀ * ‖G'.toEuclideanLin.toContinuousLinearMap‖ ^ 2
    ξ G ≤ ξ_dom G ∧
      |(n : ℝ)⁻¹ * ∑ j : Fin p,
          (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2 -
          (trV_μ G ^ 2 / (n : ℝ)) * ‖h_μ G‖ ^ 2| / den G ≤ kkt_dom G ∧
      trV_μ G = (smoothedJacobianMatrix G (fun i ↦ deriv (deriv ρ)
        (ε i - (G.toEuclideanLin (h_μ G)) i)) ((n : ℝ) * μ)).trace := by
  have hdiff_G := differentiableAt_ridgeMEstimator_design hdiff_z
  have hdiff_eps := differentiableAt_ridgeMEstimator_eps hdiff_z
  have he := str_smoothed_energy_bound hn hμ hρ ε G hdiff_G hdiff_ψ
  have hk := str_smoothed_kkt_bound hn hμ hρ ε G hdiff_G hdiff_eps hdiff_ψ
  exact ⟨he, hk.1, hk.2⟩

private lemma measurable_smoothedJacobianTrace_fixed {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hρ : AsLoss ρ) (ε : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦
      (smoothedJacobianMatrix G (fun i ↦ deriv (deriv ρ)
        (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i)) ((n : ℝ) * μ)).trace) := by
  have hm : Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦ (G, ε)) :=
    measurable_id.prodMk measurable_const
  exact Measurable.comp
    (g := fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      (smoothedJacobianMatrix q.1 (fun i ↦ deriv (deriv ρ)
        (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i)) ((n : ℝ) * μ)).trace)
    (f := fun G ↦ (G, ε)) (measurable_smoothedJacobianTrace hn hμ hρ) hm

/-- Fixed-`ε` ratio expectation bound for the ridge-smoothed M-estimator under
`stdGaussianMatrix n p` (`main.tex:1317-1434`). -/
theorem str_smoothed_ratio_prob_bound {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hρ : AsLoss ρ) {ε : EuclideanSpace ℝ (Fin n)}
    (hε_diff : open scoped Matrix.Norms.Frobenius in
      ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n p),
        DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
          ridgeMEstimator ρ μ z'.2 z'.1) (ε, G) ∧
        ∀ i : Fin n, DifferentiableAt ℝ (deriv ρ)
          (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i)) :
    let h_μ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p) :=
      fun G ↦ ridgeMEstimator ρ μ G ε
    let ψ_μ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) :=
      fun G ↦ vecMap (deriv ρ) (ε - G.toEuclideanLin (h_μ G))
    let trV_μ : Matrix (Fin n) (Fin p) ℝ → ℝ :=
      fun G ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))) ε
    let num : Matrix (Fin n) (Fin p) ℝ → ℝ :=
      fun G ↦ (p : ℝ) / (n : ℝ) * ‖ψ_μ G‖ ^ 2 - (trV_μ G ^ 2 / (n : ℝ)) * ‖h_μ G‖ ^ 2
    let den : Matrix (Fin n) (Fin p) ℝ → ℝ :=
      fun G ↦ ‖h_μ G‖ ^ 2 + ‖ψ_μ G‖ ^ 2 / (n : ℝ)
    let c₀ : ℝ := ((n : ℝ) * μ)⁻¹ ^ 2
    let ξ_bound : ℝ := 2 * (p : ℝ) * (n : ℝ) * c₀ + 2 +
      4 * (p : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p))
    let kkt_bound : ℝ := 2 * (n : ℝ) * μ ^ 2 + 2 * (n : ℝ) * μ + 1 +
      3 * (n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p))
    Integrable (fun G ↦ |num G| / den G) (TauCeti.Probability.stdGaussianMatrix n p) ∧
      ∫ G, |num G| / den G ∂(TauCeti.Probability.stdGaussianMatrix n p) ≤
        20 * (Real.sqrt ((n : ℝ) + p) * (1 + Real.sqrt ξ_bound) + ξ_bound) + kkt_bound := by
  open scoped Matrix.Norms.Frobenius in
  intro h_μ ψ_μ trV_μ num den c₀ ξ_bound kkt_bound
  set μG := TauCeti.Probability.stdGaussianMatrix n p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < (n : ℝ) * μ := mul_pos hn_pos hμ
  have hh_lip : LocallyLipschitz h_μ := by
    have hloc := locallyLipschitz_ridgeMEstimator (p := p) hn hμ hρ.convex hρ.differentiable
      hρ.lipschitzOne hρ.abs_deriv_le
    intro G₀
    obtain ⟨K, t, ht, hlip⟩ := hloc (ε, G₀)
    refine ⟨K, (fun G : Matrix (Fin n) (Fin p) ℝ ↦ (ε, G)) ⁻¹' t,
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds ht,
      fun G₁ h₁ G₂ h₂ ↦ (hlip h₁ h₂).trans_eq (by simp [Prod.edist_eq])⟩
  have hψ_lip : LocallyLipschitz ψ_μ := by
    intro G₀
    obtain ⟨K_h, t_h, ht_h, hlip_h⟩ := hh_lip G₀
    let R : ℝ := ‖G₀‖ + 1
    let C_h : ℝ := ‖h_μ G₀‖ + (K_h : ℝ)
    let K_res : ℝ := C_h + R * (K_h : ℝ)
    refine ⟨Real.toNNReal K_res, t_h ∩ Metric.ball G₀ 1,
      Filter.inter_mem ht_h (Metric.ball_mem_nhds G₀ zero_lt_one), ?_⟩
    rw [lipschitzOnWith_iff_norm_sub_le]
    rintro G₁ ⟨ht₁, hb₁⟩ G₂ ⟨ht₂, hb₂⟩
    have hG₀_mem : G₀ ∈ t_h := mem_of_mem_nhds ht_h
    have hG₁_le : ‖G₁‖ ≤ R := by
      have hd : ‖G₁ - G₀‖ < 1 := by simpa [dist_eq_norm] using hb₁
      have hn1 := norm_sub_norm_le G₁ G₀
      dsimp [R]; linarith
    have hhlip_12 : ‖h_μ G₁ - h_μ G₂‖ ≤ (K_h : ℝ) * ‖G₁ - G₂‖ :=
      lipschitzOnWith_iff_norm_sub_le.mp hlip_h ht₁ ht₂
    have hh₂_le : ‖h_μ G₂‖ ≤ C_h := by
      have hd : ‖G₂ - G₀‖ < 1 := by simpa [dist_eq_norm] using hb₂
      have h20 : ‖h_μ G₂ - h_μ G₀‖ ≤ (K_h : ℝ) * ‖G₂ - G₀‖ :=
        lipschitzOnWith_iff_norm_sub_le.mp hlip_h ht₂ hG₀_mem
      have h20' : ‖h_μ G₂ - h_μ G₀‖ ≤ (K_h : ℝ) :=
        h20.trans (mul_le_of_le_one_right K_h.coe_nonneg hd.le)
      have hn2 := norm_sub_norm_le (h_μ G₂) (h_μ G₀)
      dsimp [C_h]; linarith
    have hvec := (lipschitzWith_iff_norm_sub_le.mp (lipschitzWith_vecMap hρ.lipschitzOne))
      (ε - G₁.toEuclideanLin (h_μ G₁)) (ε - G₂.toEuclideanLin (h_μ G₂))
    simp only [NNReal.coe_one, one_mul] at hvec
    calc ‖ψ_μ G₁ - ψ_μ G₂‖
        ≤ ‖(ε - G₁.toEuclideanLin (h_μ G₁)) - (ε - G₂.toEuclideanLin (h_μ G₂))‖ := hvec
      _ = ‖G₂.toEuclideanLin (h_μ G₂) - G₁.toEuclideanLin (h_μ G₁)‖ := by
            rw [sub_sub_sub_cancel_left]
      _ = ‖G₁.toEuclideanLin (h_μ G₁) - G₂.toEuclideanLin (h_μ G₂)‖ := norm_sub_rev _ _
      _ = ‖(G₁ - G₂).toEuclideanLin (h_μ G₂) + G₁.toEuclideanLin (h_μ G₁ - h_μ G₂)‖ := by
            congr 1; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_sub]
      _ ≤ ‖(G₁ - G₂).toEuclideanLin (h_μ G₂)‖ + ‖G₁.toEuclideanLin (h_μ G₁ - h_μ G₂)‖ :=
            norm_add_le _ _
      _ ≤ ‖G₁ - G₂‖ * ‖h_μ G₂‖ + ‖G₁‖ * ‖h_μ G₁ - h_μ G₂‖ :=
            add_le_add (frobenius_opNorm_le_toEuclideanLin _ _)
              (frobenius_opNorm_le_toEuclideanLin _ _)
      _ ≤ ‖G₁ - G₂‖ * C_h + R * ((K_h : ℝ) * ‖G₁ - G₂‖) := by gcongr
      _ = (Real.toNNReal K_res : ℝ) * ‖G₁ - G₂‖ := by
            rw [Real.coe_toNNReal K_res (by dsimp [K_res, C_h, R]; positivity)]
            dsimp [K_res]; ring
  let ξ : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
    (‖h_μ G‖ ^ 2 + ‖ψ_μ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
      (‖fderiv ℝ h_μ G (Matrix.single k j 1)‖ ^ 2 +
        ‖fderiv ℝ ψ_μ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
  let ξ_dom : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
    2 * (p : ℝ) * (n : ℝ) * c₀ + 2 +
      4 * (p : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2
  let kkt_dom : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
    2 * (n : ℝ) * μ ^ 2 + 2 * (n : ℝ) * μ + 1 +
      3 * (n : ℝ) * c₀ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2
  have hpoint_ae : ∀ᵐ G ∂μG,
      ξ G ≤ ξ_dom G ∧
      |(n : ℝ)⁻¹ * ∑ j : Fin p,
          (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2 -
          (trV_μ G ^ 2 / (n : ℝ)) * ‖h_μ G‖ ^ 2| / den G ≤ kkt_dom G ∧
      trV_μ G = (smoothedJacobianMatrix G (fun i ↦ deriv (deriv ρ)
        (ε i - (G.toEuclideanLin (h_μ G)) i)) ((n : ℝ) * μ)).trace :=
    hε_diff.mono fun G ⟨hdiff_z, hdiff_ψ⟩ ↦
      str_smoothed_pointwise_bounds hn hμ hρ ε G hdiff_z hdiff_ψ
  have hG2_int := integrable_opNorm_sq_stdGaussianMatrix n p
  have hG2_bd := integral_opNorm_sq_stdGaussianMatrix_le n p
  have hξ_dom_int : Integrable ξ_dom μG :=
    (integrable_const _).add (hG2_int.const_mul _)
  have hkkt_dom_int : Integrable kkt_dom μG :=
    (integrable_const _).add (hG2_int.const_mul _)
  have hPi : @BorelSpace (Matrix (Fin n) (Fin p) ℝ) Pi.topologicalSpace inferInstance :=
    inferInstanceAs (BorelSpace (Fin n → Fin p → ℝ))
  have hB : @BorelSpace (Matrix (Fin n) (Fin p) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance :=
    ⟨hPi.measurable_eq⟩
  have : @OpensMeasurableSpace (Matrix (Fin n) (Fin p) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance :=
    @BorelSpace.opensMeasurable _ _ _ hB
  have hξ_meas : Measurable ξ := by
    have hm_den : Measurable (fun G ↦ (‖h_μ G‖ ^ 2 + ‖ψ_μ G‖ ^ 2 / (n : ℝ))⁻¹) :=
      ((hh_lip.continuous.measurable.norm.pow_const 2).add
        ((hψ_lip.continuous.measurable.norm.pow_const 2).div_const _)).inv
    have hm_sum : Measurable (fun G ↦ ∑ k : Fin n, ∑ j : Fin p,
        (‖fderiv ℝ h_μ G (Matrix.single k j 1)‖ ^ 2 +
          ‖fderiv ℝ ψ_μ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))) :=
      Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_fderiv_apply_const ℝ h_μ (Matrix.single k j 1)).norm.pow_const 2).add
          (((measurable_fderiv_apply_const ℝ ψ_μ
            (Matrix.single k j 1)).norm.pow_const 2).div_const _)
    exact hm_den.mul hm_sum
  have hξ_int : Integrable ξ μG := by
    refine hξ_dom_int.mono hξ_meas.aestronglyMeasurable ?_
    filter_upwards [hpoint_ae] with G hG
    have h1 : 0 ≤ ξ G := mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    have h2 : 0 ≤ ξ_dom G := by dsimp [ξ_dom]; positivity
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    exact hG.1
  have hΞ_le : ∫ G, ξ G ∂μG ≤ ξ_bound := by
    have hmono := integral_mono_ae hξ_int hξ_dom_int (hpoint_ae.mono fun _ h ↦ h.1)
    have hint_dom : ∫ G, ξ_dom G ∂μG = 2 * (p : ℝ) * (n : ℝ) * c₀ + 2 +
        4 * (p : ℝ) * c₀ * ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μG := by
      dsimp [ξ_dom]
      rw [integral_add (integrable_const _) (hG2_int.const_mul _), integral_const,
        integral_const_mul, probReal_univ, one_smul]
    rw [hint_dom] at hmono
    refine hmono.trans ?_
    dsimp [ξ_bound]
    gcongr
  have hchi_int := integrable_chiSquare_moment_ratio hh_lip hψ_lip hξ_int
  have hchi_bd := chiSquare_moment_bound_ratio hh_lip hψ_lip hξ_int
  have hchi_bd' : ∫ G, |(p : ℝ) / (n : ℝ) * ‖ψ_μ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2| / den G ∂μG ≤
      20 * (Real.sqrt ((n : ℝ) + p) * (1 + Real.sqrt ξ_bound) + ξ_bound) := by
    refine hchi_bd.trans ?_
    gcongr
  let num_mat : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
    (p : ℝ) / (n : ℝ) * ‖ψ_μ G‖ ^ 2 -
      ((smoothedJacobianMatrix G (fun i ↦ deriv (deriv ρ)
        (ε i - (G.toEuclideanLin (h_μ G)) i)) ((n : ℝ) * μ)).trace ^ 2 / (n : ℝ)) * ‖h_μ G‖ ^ 2
  have hm_num_mat : Measurable num_mat := by
    have hm_tr : Measurable (fun G ↦ (smoothedJacobianMatrix G (fun i ↦ deriv (deriv ρ)
        (ε i - (G.toEuclideanLin (h_μ G)) i)) ((n : ℝ) * μ)).trace) :=
      measurable_smoothedJacobianTrace_fixed hn hμ hρ ε
    have hm_ψ : Measurable ψ_μ := hψ_lip.continuous.measurable
    have hm_h : Measurable h_μ := hh_lip.continuous.measurable
    exact (measurable_const.mul (hm_ψ.norm.pow_const 2)).sub
      (((hm_tr.pow_const 2).div_const _).mul (hm_h.norm.pow_const 2))
  have hm_den : Measurable den :=
    (hh_lip.continuous.measurable.norm.pow_const 2).add
      ((hψ_lip.continuous.measurable.norm.pow_const 2).div_const _)
  have hae_eq : (fun G ↦ |num G| / den G) =ᵐ[μG] (fun G ↦ |num_mat G| / den G) := by
    filter_upwards [hpoint_ae] with G hG
    simp [num, num_mat, hG.2.2]
  have haestr : AEStronglyMeasurable (fun G ↦ |num G| / den G) μG :=
    ((continuous_abs.measurable.comp hm_num_mat).div hm_den).aestronglyMeasurable.congr hae_eq.symm
  have hsum_int : Integrable (fun G ↦ |(p : ℝ) / (n : ℝ) * ‖ψ_μ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
      (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2| / den G +
      kkt_dom G) μG := hchi_int.add hkkt_dom_int
  have htri_ae : ∀ᵐ G ∂μG, |num G| / den G ≤
      |(p : ℝ) / (n : ℝ) * ‖ψ_μ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2| / den G +
        kkt_dom G := by
    filter_upwards [hpoint_ae] with G hG
    set S_sum := (n : ℝ)⁻¹ * ∑ j : Fin p,
      (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2
    have htri : |num G| ≤ |(p : ℝ) / (n : ℝ) * ‖ψ_μ G‖ ^ 2 - S_sum| +
        |S_sum - (trV_μ G ^ 2 / (n : ℝ)) * ‖h_μ G‖ ^ 2| := by
      dsimp only [num]
      exact abs_sub_le ((p : ℝ) / (n : ℝ) * ‖ψ_μ G‖ ^ 2) S_sum
        ((trV_μ G ^ 2 / (n : ℝ)) * ‖h_μ G‖ ^ 2)
    have hdiv := div_le_div_of_nonneg_right htri (show 0 ≤ den G by dsimp [den]; positivity)
    rw [add_div] at hdiv
    exact hdiv.trans (add_le_add le_rfl hG.2.1)
  have h_int : Integrable (fun G ↦ |num G| / den G) μG := by
    refine hsum_int.mono haestr ?_
    filter_upwards [htri_ae] with G hG
    have h1 : 0 ≤ |num G| / den G := div_nonneg (abs_nonneg _) (by dsimp [den]; positivity)
    have h2 : 0 ≤ |(p : ℝ) / (n : ℝ) * ‖ψ_μ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ_μ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ_μ G (Matrix.single i j 1)).ofLp i) ^ 2| / den G +
        kkt_dom G :=
      add_nonneg (div_nonneg (abs_nonneg _) (by dsimp [den]; positivity))
        (by dsimp [kkt_dom]; positivity)
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    exact hG
  refine ⟨h_int, ?_⟩
  have hmono := integral_mono_ae h_int hsum_int htri_ae
  rw [integral_add hchi_int hkkt_dom_int] at hmono
  have hkkt_int_le : ∫ G, kkt_dom G ∂μG ≤ kkt_bound := by
    dsimp [kkt_dom, kkt_bound]
    rw [integral_add (integrable_const _) (hG2_int.const_mul _), integral_const,
      integral_const_mul, probReal_univ, one_smul]
    gcongr
  linarith

private lemma str_smoothed_of_absContinuous {γ : ℝ} (hγ0 : 0 < γ)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (P_ε : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))) [∀ n, IsProbabilityMeasure (P_ε n)]
    (hP_ac : ∀ᶠ n in atTop, P_ε n ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hbig_hμ : IsBigOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2) (fun _ ↦ 1)) :
    IsBigOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ (p n : ℝ) / (n : ℝ) *
        ‖vecMap (deriv ρ)
          (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2))‖ ^ 2 -
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 ε'))) q.2 ^ 2 /
          (n : ℝ)) *
          ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2)
      (fun n ↦ (n : ℝ) ^ (1 - c)) := by
  let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
  let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)
  let h_μ (n : ℕ) (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
    ridgeMEstimator ρ (μ n) q.1 q.2
  let ψ_μ (n : ℕ) (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
    vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (h_μ n q))
  let trV_μ (n : ℕ) (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
    jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
  change IsBigOP P (fun n q ↦ (p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
    (trV_μ n q ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c))
  let num : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun n q ↦ (p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 - (trV_μ n q ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2
  let den : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun n q ↦ ‖h_μ n q‖ ^ 2 + ‖ψ_μ n q‖ ^ 2 / (n : ℝ)
  let ratio : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun n q ↦ num n q / den n q
  have hden_big : IsBigOP P den (fun _ ↦ 1) := by
    have hM_sq : IsBigOP P (fun _ _ ↦ psiSupNorm ρ ^ 2) (fun _ ↦ 1) :=
      isBigOP_of_eventually_ae_le (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [abs_of_nonneg (sq_nonneg (psiSupNorm ρ)), abs_one, mul_one])
    have hsum := hbig_hμ.add hM_sq
    rw [isBigOP_def] at hsum ⊢
    intro ε hε
    obtain ⟨M, hM, hev⟩ := hsum ε hε
    refine ⟨M, hM, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hev] with n hn htail
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine (measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)).trans htail
    have hψ_bd : ‖ψ_μ n q‖ ^ 2 / (n : ℝ) ≤ psiSupNorm ρ ^ 2 := by
      rw [div_le_iff₀ hn_pos, EuclideanSpace.norm_sq_eq]
      have hsum_i : ∑ i : Fin n, ‖(ψ_μ n q) i‖ ^ 2 ≤ ∑ _ : Fin n, psiSupNorm ρ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp only [ψ_μ]
        rw [vecMap_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hρ.abs_deriv_le _) 2
      exact hsum_i.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
    have hden_le : |den n q| ≤ |‖h_μ n q‖ ^ 2 + psiSupNorm ρ ^ 2| := by
      rw [abs_of_nonneg (by dsimp [den]; positivity), abs_of_nonneg (by positivity)]
      dsimp [den]; linarith
    exact lt_of_lt_of_le hq hden_le
  have hratio_big : IsBigOP P ratio (fun n ↦ (n : ℝ) ^ (1 - c)) := by
    let K := γ + 1
    have hK_pos : 0 < K := by positivity
    let C₁ : ℝ := 2 * K + 2 + 4 * K * (3 + 2 * K)
    have hC₁_pos : 0 < C₁ := by positivity
    let C_tot : ℝ :=
      20 * (Real.sqrt (1 + K) * (1 + Real.sqrt C₁) + C₁) + (5 + 3 * (3 + 2 * K))
    have hCtot_pos : 0 < C_tot := by positivity
    have hp_ev : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ K * (n : ℝ) := by
      have ht := (hp.eventually (Iio_mem_nhds (by linarith : γ < K)))
      filter_upwards [ht, eventually_ge_atTop 1] with n hlt hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact (div_lt_iff₀ hn_pos).mp hlt |>.le
    rw [isBigOP_def]
    intro ε hε
    let M : ℝ := C_tot / ε + 1
    refine ⟨M, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hP_ac, hp_ev] with n hn hPac hpn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos hn_pos (-c)
    have h_ae_full : ∀ᵐ z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (p n)) ℝ
        ∂((P_ε n).prod (TauCeti.Probability.stdGaussianMatrix n (p n))),
        (open scoped Matrix.Norms.Frobenius in
          DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) ×
              Matrix (Fin n) (Fin (p n)) ℝ ↦ ridgeMEstimator ρ (μ n) z'.2 z'.1) z) ∧
        ∀ i : Fin n, DifferentiableAt ℝ (deriv ρ)
          (z.1 i - (z.2.toEuclideanLin (ridgeMEstimator ρ (μ n) z.2 z.1)) i) := by
      have hac_prod : ((P_ε n).prod (TauCeti.Probability.stdGaussianMatrix n (p n))) ≪
          (volume : Measure (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (p n)) ℝ)) := by
        rw [Measure.volume_eq_prod]
        exact hPac.prod (absContinuous_stdGaussianMatrix n (p n))
      open scoped Matrix.Norms.Frobenius in
      exact hac_prod.ae_le (ae_differentiableAt_ridgeMEstimator_and_residual (p := p n) hn
        hμ_pos hρ.convex hρ.differentiable hρ.lipschitzOne hρ.abs_deriv_le)
    have h_ae_slice := Measure.ae_ae_of_ae_prod h_ae_full
    let trV_mat : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
      (smoothedJacobianMatrix q.1 (fun i ↦ deriv (deriv ρ)
        (q.2 i - (q.1.toEuclideanLin (h_μ n q)) i)) ((n : ℝ) * μ n)).trace
    let ratio_mat : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
      ((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 - (trV_mat q ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) /
        den n q
    let E_mat : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
      {q | M * |(n : ℝ) ^ (1 - c)| < |ratio_mat q|}
    have hE_meas : MeasurableSet E_mat := by
      have hm_tr : Measurable trV_mat := measurable_smoothedJacobianTrace hn hμ_pos hρ
      have hm_h : Measurable (h_μ n) := measurable_ridgeMEstimator_nat hρ p c n
      have hm_ψ : Measurable (ψ_μ n) := by
        have hm_res : Measurable
            (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦
              q.2 - q.1.toEuclideanLin (h_μ n q)) := by
          refine measurable_snd.sub ?_
          have heq : (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦
              q.1.toEuclideanLin (h_μ n q)) =
              fun q ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin (p n), q.1 i j * (h_μ n q) j) := by
            ext q i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          rw [heq]
          exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
            Finset.measurable_sum Finset.univ fun j _ ↦
              (Matrix.measurable_apply.comp measurable_fst).mul
                ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hm_h))
        have hψ_cont : Continuous (vecMap (deriv ρ) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
          (lipschitzWith_vecMap hρ.lipschitzOne).continuous
        exact hψ_cont.measurable.comp hm_res
      have hm_ratio_mat : Measurable ratio_mat := by
        have hm_num : Measurable (fun q ↦ (p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
            (trV_mat q ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) :=
          (measurable_const.mul (hm_ψ.norm.pow_const 2)).sub
            (((hm_tr.pow_const 2).div_const _).mul (hm_h.norm.pow_const 2))
        have hm_den : Measurable (den n) :=
          (hm_h.norm.pow_const 2).add ((hm_ψ.norm.pow_const 2).div_const _)
        exact hm_num.div hm_den
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hm_ratio_mat)
    have h_ae_P : ∀ᵐ q ∂(P n),
        (open scoped Matrix.Norms.Frobenius in
          DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) ×
              Matrix (Fin n) (Fin (p n)) ℝ ↦ ridgeMEstimator ρ (μ n) z'.2 z'.1) (q.2, q.1)) ∧
        ∀ i : Fin n, DifferentiableAt ℝ (deriv ρ)
          (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 q.2)) i) :=
      (Measure.measurePreserving_swap (μ := TauCeti.Probability.stdGaussianMatrix n (p n))
        (ν := P_ε n)).quasiMeasurePreserving.ae h_ae_full
    have h_tot_bd : let c₀ := ((n : ℝ) * μ n)⁻¹ ^ 2
        20 * (Real.sqrt ((n : ℝ) + p n) * (1 + Real.sqrt
          (2 * (p n : ℝ) * (n : ℝ) * c₀ + 2 +
            4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n)))) +
          (2 * (p n : ℝ) * (n : ℝ) * c₀ + 2 +
            4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n)))) +
          (2 * (n : ℝ) * (μ n) ^ 2 + 2 * (n : ℝ) * μ n + 1 +
            3 * (n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n))) ≤
          C_tot * (n : ℝ) ^ (1 - c) := by
      intro c₀
      have hc₀_eq : c₀ = (n : ℝ) ^ (2 * c - 2) := by
        have h1 : (n : ℝ) * μ n = (n : ℝ) ^ (1 - c) := by
          dsimp [μ]; rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
        have h2 : ((n : ℝ) * μ n)⁻¹ = (n : ℝ) ^ (c - 1) := by
          rw [h1, ← Real.rpow_neg hn_pos.le, neg_sub]
        dsimp [c₀]
        rw [h2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      have hnp_bd : 1 + 2 * ((n : ℝ) + p n) ≤ (3 + 2 * K) * (n : ℝ) := by linarith
      have hnn_c0 : (n : ℝ) * (n : ℝ) * c₀ = (n : ℝ) ^ (2 * c) := by
        have hnn : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
          rw [← sq, ← Real.rpow_natCast]; norm_num
        rw [hc₀_eq, hnn, ← Real.rpow_add hn_pos]
        congr 1; ring
      have hξ_bd : 2 * (p n : ℝ) * (n : ℝ) * c₀ + 2 +
          4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n)) ≤ C₁ * (n : ℝ) ^ (2 * c) := by
        have h1 : 2 * (p n : ℝ) * (n : ℝ) * c₀ ≤ 2 * K * (n : ℝ) ^ (2 * c) := by
          calc 2 * (p n : ℝ) * (n : ℝ) * c₀
              ≤ 2 * (K * (n : ℝ)) * (n : ℝ) * c₀ := by gcongr
            _ = 2 * K * ((n : ℝ) * (n : ℝ) * c₀) := by ring
            _ = 2 * K * (n : ℝ) ^ (2 * c) := by rw [hnn_c0]
        have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ (2 * c) := by
          have hpow : 1 ≤ (n : ℝ) ^ (2 * c) := Real.one_le_rpow hn1 (by positivity)
          linarith
        have h3 : 4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n)) ≤
            4 * K * (3 + 2 * K) * (n : ℝ) ^ (2 * c) := by
          calc 4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n))
              ≤ 4 * (K * (n : ℝ)) * c₀ * ((3 + 2 * K) * (n : ℝ)) := by gcongr
            _ = 4 * K * (3 + 2 * K) * ((n : ℝ) * (n : ℝ) * c₀) := by ring
            _ = 4 * K * (3 + 2 * K) * (n : ℝ) ^ (2 * c) := by rw [hnn_c0]
        dsimp [C₁]; linarith
      have h2c_le : (n : ℝ) ^ (2 * c) ≤ (n : ℝ) ^ (1 - c) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hc12_le : (n : ℝ) ^ (c + 1 / 2) ≤ (n : ℝ) ^ (1 - c) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hsqrt_np :
          Real.sqrt ((n : ℝ) + p n) ≤ Real.sqrt (1 + K) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc Real.sqrt ((n : ℝ) + p n)
            ≤ Real.sqrt ((1 + K) * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt (1 + K) * Real.sqrt (n : ℝ) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (1 + K) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow (n : ℝ)]
      have hsqrt_xi : 1 + Real.sqrt (2 * (p n : ℝ) * (n : ℝ) * c₀ + 2 +
            4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n))) ≤
          (1 + Real.sqrt C₁) * (n : ℝ) ^ c := by
        have hnc : 1 ≤ (n : ℝ) ^ c := Real.one_le_rpow hn1 hc0.le
        have hrt : Real.sqrt (C₁ * (n : ℝ) ^ (2 * c)) = Real.sqrt C₁ * (n : ℝ) ^ c := by
          have h2c_sq : (n : ℝ) ^ (2 * c) = ((n : ℝ) ^ c) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
          rw [Real.sqrt_mul hC₁_pos.le, h2c_sq, Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]
        calc 1 + Real.sqrt (2 * (p n : ℝ) * (n : ℝ) * c₀ + 2 +
              4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n)))
            ≤ 1 + Real.sqrt (C₁ * (n : ℝ) ^ (2 * c)) := by gcongr
          _ = 1 + Real.sqrt C₁ * (n : ℝ) ^ c := by rw [hrt]
          _ ≤ (n : ℝ) ^ c + Real.sqrt C₁ * (n : ℝ) ^ c := by gcongr
          _ = (1 + Real.sqrt C₁) * (n : ℝ) ^ c := by ring
      have hprod_sqrt : Real.sqrt ((n : ℝ) + p n) *
            (1 + Real.sqrt (2 * (p n : ℝ) * (n : ℝ) * c₀ + 2 +
              4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n)))) ≤
          Real.sqrt (1 + K) * (1 + Real.sqrt C₁) * (n : ℝ) ^ (1 - c) := by
        calc Real.sqrt ((n : ℝ) + p n) *
              (1 + Real.sqrt (2 * (p n : ℝ) * (n : ℝ) * c₀ + 2 +
                4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n))))
            ≤ (Real.sqrt (1 + K) * (n : ℝ) ^ (1 / 2 : ℝ)) *
                ((1 + Real.sqrt C₁) * (n : ℝ) ^ c) :=
              mul_le_mul hsqrt_np hsqrt_xi (by positivity) (by positivity)
          _ = Real.sqrt (1 + K) * (1 + Real.sqrt C₁) *
                ((n : ℝ) ^ c * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = Real.sqrt (1 + K) * (1 + Real.sqrt C₁) * (n : ℝ) ^ (c + 1 / 2) := by
              rw [← Real.rpow_add hn_pos]
          _ ≤ Real.sqrt (1 + K) * (1 + Real.sqrt C₁) * (n : ℝ) ^ (1 - c) :=
              mul_le_mul_of_nonneg_left hc12_le (by positivity)
      have hkkt_bd : 2 * (n : ℝ) * (μ n) ^ 2 + 2 * (n : ℝ) * μ n + 1 +
            3 * (n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n)) ≤
          (5 + 3 * (3 + 2 * K)) * (n : ℝ) ^ (1 - c) := by
        have h1 : 2 * (n : ℝ) * (μ n) ^ 2 ≤ 2 * (n : ℝ) ^ (1 - c) := by
          have heq : (n : ℝ) * (μ n) ^ 2 = (n : ℝ) ^ (1 - 2 * c) := by
            dsimp [μ]
            rw [sq, ← Real.rpow_add hn_pos]
            nth_rw 1 [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]
            congr 1; ring
          rw [mul_assoc, heq]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) zero_le_two
        have h2 : 2 * (n : ℝ) * μ n = 2 * (n : ℝ) ^ (1 - c) := by
          dsimp [μ]
          rw [mul_assoc, sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
        have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - c) := Real.one_le_rpow hn1 (by linarith)
        have h4 : 3 * (n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n)) ≤
            3 * (3 + 2 * K) * (n : ℝ) ^ (1 - c) := by
          calc 3 * (n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n))
              ≤ 3 * (n : ℝ) * c₀ * ((3 + 2 * K) * (n : ℝ)) := by gcongr
            _ = 3 * (3 + 2 * K) * ((n : ℝ) * (n : ℝ) * c₀) := by ring
            _ = 3 * (3 + 2 * K) * (n : ℝ) ^ (2 * c) := by rw [hnn_c0]
            _ ≤ 3 * (3 + 2 * K) * (n : ℝ) ^ (1 - c) := by gcongr
        linarith
      have hξ_le_1c : 2 * (p n : ℝ) * (n : ℝ) * c₀ + 2 +
          4 * (p n : ℝ) * c₀ * (1 + 2 * ((n : ℝ) + p n)) ≤ C₁ * (n : ℝ) ^ (1 - c) :=
        hξ_bd.trans (mul_le_mul_of_nonneg_left h2c_le hC₁_pos.le)
      dsimp [C_tot]
      linarith
    have hslice_le : ∀ᵐ ε' ∂(P_ε n),
        (TauCeti.Probability.stdGaussianMatrix n (p n)) {G | (G, ε') ∈ E_mat} ≤
          ENNReal.ofReal ε := by
      filter_upwards [h_ae_slice] with ε' hε'_diff
      have hb := str_smoothed_ratio_prob_bound (p := p n) hn hμ_pos hρ hε'_diff
      have hcongr : (TauCeti.Probability.stdGaussianMatrix n (p n)) {G | (G, ε') ∈ E_mat} =
          (TauCeti.Probability.stdGaussianMatrix n (p n))
            {G | M * |(n : ℝ) ^ (1 - c)| < |num n (G, ε')| / den n (G, ε')} := by
        refine measure_congr ?_
        filter_upwards [hε'_diff] with G ⟨hdiff_z, hdiff_ψ⟩
        have htr_eq : trV_μ n (G, ε') = trV_mat (G, ε') := by
          dsimp [trV_μ, trV_mat, h_μ]
          exact jacobianTrace_eq_matrix_trace
            (fderiv_vecMap_ridge_eps hn hμ_pos hρ.convex hρ.differentiable
              (differentiableAt_ridgeMEstimator_eps hdiff_z) hdiff_ψ)
        have hden_nn : 0 ≤ den n (G, ε') := by dsimp [den]; positivity
        simp [E_mat, ratio_mat, num, trV_μ, htr_eq, abs_div, abs_of_nonneg hden_nn]
      rw [hcongr]
      have hr_nn : 0 ≤ (n : ℝ) ^ (1 - c) := Real.rpow_nonneg hn_pos.le _
      have hr_pos : 0 < (n : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos hn_pos _
      have hmarkov : (M * (n : ℝ) ^ (1 - c)) *
            (TauCeti.Probability.stdGaussianMatrix n (p n)).real
              {G | M * (n : ℝ) ^ (1 - c) ≤ |num n (G, ε')| / den n (G, ε')} ≤
          C_tot * (n : ℝ) ^ (1 - c) := by
        have hm := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun G ↦ div_nonneg (abs_nonneg _) (by dsimp [den]; positivity))
          hb.1 (M * (n : ℝ) ^ (1 - c))
        exact hm.trans (hb.2.trans h_tot_bd)
      have hreal_le : (TauCeti.Probability.stdGaussianMatrix n (p n)).real
            {G | M * |(n : ℝ) ^ (1 - c)| < |num n (G, ε')| / den n (G, ε')} ≤ ε := by
        have hsub : {G | M * |(n : ℝ) ^ (1 - c)| < |num n (G, ε')| / den n (G, ε')} ⊆
            {G | M * (n : ℝ) ^ (1 - c) ≤ |num n (G, ε')| / den n (G, ε')} := fun G hG ↦ by
          change M * |(n : ℝ) ^ (1 - c)| < |num n (G, ε')| / den n (G, ε') at hG
          rw [abs_of_nonneg hr_nn] at hG
          exact le_of_lt hG
        have hM_div : C_tot * (n : ℝ) ^ (1 - c) / (M * (n : ℝ) ^ (1 - c)) ≤ ε := by
          rw [mul_div_mul_right _ _ hr_pos.ne']
          rw [div_le_iff₀ (by positivity : 0 < M)]
          have h1 : C_tot ≤ (C_tot / ε) * ε := by rw [div_mul_cancel₀ _ hε.ne']
          nlinarith [show C_tot / ε ≤ M by dsimp [M]; linarith]
        have hmarkov_div : (TauCeti.Probability.stdGaussianMatrix n (p n)).real
              {G | M * (n : ℝ) ^ (1 - c) ≤ |num n (G, ε')| / den n (G, ε')} ≤
            C_tot * (n : ℝ) ^ (1 - c) / (M * (n : ℝ) ^ (1 - c)) :=
          (le_div_iff₀' (by positivity : 0 < M * (n : ℝ) ^ (1 - c))).mpr hmarkov
        exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hmarkov_div.trans hM_div)
      have hfin : (TauCeti.Probability.stdGaussianMatrix n (p n))
            {G | M * |(n : ℝ) ^ (1 - c)| < |num n (G, ε')| / den n (G, ε')} ≠ ∞ :=
        measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hE_le : P n E_mat ≤ ENNReal.ofReal ε := by
      dsimp [P]
      rw [Measure.prod_apply_symm hE_meas]
      calc ∫⁻ ε', (TauCeti.Probability.stdGaussianMatrix n (p n))
              {G | (G, ε') ∈ E_mat} ∂(P_ε n)
          ≤ ∫⁻ _, ENNReal.ofReal ε ∂(P_ε n) := lintegral_mono_ae hslice_le
        _ = ENNReal.ofReal ε := by simp
    have hP_le : (P n) {q | M * |(n : ℝ) ^ (1 - c)| < |ratio n q|} ≤ P n E_mat := by
      have hsub : {q | M * |(n : ℝ) ^ (1 - c)| < |ratio n q|} ⊆
          E_mat ∪ {q | ratio n q ≠ ratio_mat q} := fun q hq ↦ by
        by_cases hqm : q ∈ E_mat
        · exact Or.inl hqm
        · refine Or.inr fun heq ↦ hqm ?_
          simp only [E_mat, mem_ofPred_eq]
          rwa [← heq]
      have hnull : P n {q | ratio n q ≠ ratio_mat q} = 0 := by
        rw [← ae_iff]
        filter_upwards [h_ae_P] with q ⟨hdiff_z, hdiff_ψ⟩
        have htr_eq : trV_μ n q = trV_mat q := by
          dsimp [trV_μ, trV_mat, h_μ]
          exact jacobianTrace_eq_matrix_trace
            (fderiv_vecMap_ridge_eps hn hμ_pos hρ.convex hρ.differentiable
              (differentiableAt_ridgeMEstimator_eps hdiff_z) hdiff_ψ)
        simp [ratio, ratio_mat, num, trV_μ, htr_eq]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
    calc (P n).real {q | M * |(n : ℝ) ^ (1 - c)| < |ratio n q|}
        = ((P n) {q | M * |(n : ℝ) ^ (1 - c)| < |ratio n q|}).toReal := rfl
      _ ≤ (ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hP_le.trans hE_le)
      _ = ε := ENNReal.toReal_ofReal hε.le
  have hprod := hratio_big.mul hden_big
  rw [isBigOP_def] at hprod ⊢
  intro ε hε
  obtain ⟨M, hM, hev⟩ := hprod ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hev] with n hn htail
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)).trans htail
  have heq : ratio n q * den n q = num n q := by
    dsimp [ratio]
    by_cases hd : den n q = 0
    · have hparts : ‖h_μ n q‖ ^ 2 = 0 ∧ ‖ψ_μ n q‖ ^ 2 / (n : ℝ) = 0 := by
        have ha : 0 ≤ ‖h_μ n q‖ ^ 2 := sq_nonneg _
        have hb : 0 ≤ ‖ψ_μ n q‖ ^ 2 / (n : ℝ) := by positivity
        exact ⟨by linarith, by linarith⟩
      have hψ0 : ‖ψ_μ n q‖ ^ 2 = 0 := by
        have := congrArg (· * (n : ℝ)) hparts.2
        simpa [hn_pos.ne'] using this
      simp [hd, num, hparts.1, hψ0]
    · exact div_mul_cancel₀ _ hd
  simpa only [mem_ofPred_eq, mul_one, heq] using hq

/-- **Key smoothed representation (`\label{lm:str_smoothed}`, CGMT noise form)**:
under `0 < γ < 1`, `p n / n → γ`, `AsLoss ρ`, `F_smooth ≪ volume`,
`c ∈ (0, 1/4]`, and `σ n ≠ 0` eventually with `σ n → 0`,
`(p / n) ‖ψ_μ‖² - (tr[V_μ]² / n) ‖h_μ‖² = O_P(n^{1 - c})`. -/
theorem lm_str_smoothed_cgmt
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    (hF_ac : F_smooth ≪ volume) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    {σ : ℕ → ℝ} (hσ_ne : ∀ᶠ n in atTop, σ n ≠ 0) (hσ : Tendsto σ atTop (𝓝 0)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)
    let h_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      ridgeMEstimator ρ (μ n) q.1 q.2
    let ψ_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (h_μ n q))
    let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
    IsBigOP P (fun n q ↦ (p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
      (trV_μ n q ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c)) := by
  have hP_ac : ∀ᶠ n in atTop, cgmtNoiseMeasure F_tilde F_smooth (σ n) n ≪
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [hσ_ne] with n hne
    exact absContinuous_cgmtNoiseMeasure F_tilde F_smooth hF_ac hne n
  have hbig_hμ := (ridgeMEstimator_rpow_isBigOP_cgmt hγ0 hγ1 hp hρ F_tilde F_smooth hc0 hσ).2
  exact str_smoothed_of_absContinuous hγ0 hp hρ hc0 hc1
    (fun n ↦ cgmtNoiseMeasure F_tilde F_smooth (σ n) n) hP_ac hbig_hμ

/-- **Key smoothed representation (`\label{lm:str_smoothed}`, `main.tex:1085-1095, 1291-1442`)**:
under `0 < γ < 1`, `p n / n → γ`, `AsLoss ρ`, `AsNoise F_eps F F_tilde φ`, and `c ∈ (0, 1/4]`,
`(p / n) ‖ψ_μ‖² - (tr[V_μ]² / n) ‖h_μ‖² = O_P(n^{1 - c})`. -/
theorem lm_str_smoothed
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (iidNoiseMeasure F_eps n)
    let h_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      ridgeMEstimator ρ (μ n) q.1 q.2
    let ψ_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (h_μ n q))
    let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
    IsBigOP P (fun n q ↦ (p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
      (trV_μ n q ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c)) := by
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  have : IsProbabilityMeasure F := hnoise.isProbF
  have hP_ac : ∀ᶠ n in atTop, iidNoiseMeasure F_eps n ≪
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Eventually.of_forall fun n ↦ absContinuous_iidNoiseMeasure hnoise n
  have hbig_hμ : IsBigOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (iidNoiseMeasure F_eps n))
      (fun n q ↦ ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2) (fun _ ↦ 1) := by
    have h0 := (ridgeMEstimator_rpow_isBigOP_cgmt hγ0 hγ1 hp hρ F_eps F hc0
      tendsto_const_nhds).2
    simpa only [← iidNoiseMeasure_eq_cgmtNoiseMeasure_zero F F_eps] using h0
  exact str_smoothed_of_absContinuous hγ0 hp hρ hc0 hc1 (fun n ↦ iidNoiseMeasure F_eps n)
    hP_ac hbig_hμ

end SmoothedRepresentation

end Papers.arxiv_2312_13257

end
