module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Moharrer, Khashayar Kamran, Edmund
   Yeh, Stratis Ioannidis, "Robust Regression via Model Based Methods", arXiv:2106.10759 (v1),
   https://arxiv.org/abs/2106.10759. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10759.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Online ADMM Subgradient, Lipschitz, Strong-Convexity, and Optimality Foundations

This module formalizes the subgradient, Lipschitz, strong-convexity, and constrained variational
optimality foundations for the SADM inner subproblems of Moharrer, Kamran, Yeh, and Ioannidis,
*Robust Regression via Model Based Methods* (`arXiv:2106.10759v1`), Section 5.1
(``), Appendix D (``), and Appendix E
(``), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10759.oadmLipConst` and `Papers.arxiv_2106_10759.sqrt_mul_oadmLipConst`:
  the linearized loss Lipschitz and subgradient constant $M_G = N^{1/p}\sqrt{d} M_D$ and its
  Euclidean dimension scaling $\sqrt{d} M_G = N^{1/p} d M_D$.
- `Papers.arxiv_2106_10759.abs_linearizedSampleLoss_sub_le`,
  `Papers.arxiv_2106_10759.norm_subgradient_linearizedSampleLoss_le`,
  `Papers.arxiv_2106_10759.norm_subgradient_sadmSampleObj_le`,
  `Papers.arxiv_2106_10759.abs_sadmSampleObj_sub_le`, and
  `Papers.arxiv_2106_10759.abs_sadmBatchSampleObj_sub_le`: global and constrained Lipschitz and
  subgradient norm bounds for `linearizedSampleLoss`, `sadmSampleObj`, and `sadmBatchSampleObj`.
- `Papers.arxiv_2106_10759.continuous_sadmSampleObj`,
  `Papers.arxiv_2106_10759.continuous_sadmBatchSampleObj`,
  `Papers.arxiv_2106_10759.strongConvexOn_sadmSampleObj`, and
  `Papers.arxiv_2106_10759.strongConvexOn_sadmBatchSampleObj`: continuity and $h$-strong convexity
  of the single-sample and mini-batch SADM inner objectives on convex sets.
- `Papers.arxiv_2106_10759.oadm_existsUnique_isMinOn_of_strongConvexOn` and
  `Papers.arxiv_2106_10759.oadm_strongConvexOn_isMinOn_variational_le`: existence, uniqueness,
  and directional variational optimality for strongly convex constrained subproblems.

## Source correspondence

- SADM inner objectives: `main.tex`, lines 458--465 (``, ``).
- Subgradient, Lipschitz, and strong-convexity verification for Lemma 1: `suppl.tex`, lines
  212--242 (``, ``).
- Mini-batch inner objective: `suppl.tex`, lines 245--261 (``,
  ``).

## Formalization notes

None in this module; see `Papers/arxiv_2106_10759/OadmConvergence.lean` and
`Papers/arxiv_2106_10759/README.md` (`## Formalization Notes`) for the discrepancy in
``.
-/

public section

namespace Papers.arxiv_2106_10759

open Filter Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

/-! ### Subgradient, Lipschitz, and Strong-Convexity Properties of $F^{(k)}$ -/

/-- The coordinatewise subgradient and Euclidean Lipschitz constant
$M_G = N^{1/p}\sqrt{d}\,M_D$ from Lemma `` (`suppl.tex`, line 68). -/
noncomputable def oadmLipConst (p : ℝ) (N d : ℕ) (MD : ℝ) : ℝ :=
  (N : ℝ) ^ (1 / p) * Real.sqrt d * MD

theorem oadmLipConst_def (p : ℝ) (N d : ℕ) (MD : ℝ) :
    oadmLipConst p N d MD = (N : ℝ) ^ (1 / p) * Real.sqrt d * MD := by
  rfl

theorem oadmLipConst_nonneg {p : ℝ} (N d : ℕ) {MD : ℝ} (hMD : 0 ≤ MD) :
    0 ≤ oadmLipConst p N d MD := by
  rw [oadmLipConst_def]
  positivity

theorem sqrt_mul_oadmLipConst (p : ℝ) (N d : ℕ) (MD : ℝ) :
    Real.sqrt d * oadmLipConst p N d MD = (N : ℝ) ^ (1 / p) * (d : ℝ) * MD := by
  rw [oadmLipConst_def]
  have hd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
  calc Real.sqrt d * ((N : ℝ) ^ (1 / p) * Real.sqrt d * MD)
      = (N : ℝ) ^ (1 / p) * (Real.sqrt d * Real.sqrt d) * MD := by ring
    _ = (N : ℝ) ^ (1 / p) * (d : ℝ) * MD := by rw [hd]

private theorem abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |v j| ≤ ‖v‖ := by
  have hsq : |v j| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, 0 ≤ ‖v i‖ ^ 2 := fun i ↦ sq_nonneg _
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (fun i _ ↦ hterm i) (Finset.mem_univ j)
  nlinarith [abs_nonneg (v j), norm_nonneg v]

private theorem continuous_lpNorm {p : ℝ} (hp : 1 ≤ p) (N : ℕ) :
    Continuous (lpNorm p : EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let C : ℝ := (N : ℝ) ^ (1 / p) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun v hvu ↦ ?_⟩
  have hcoord : ∀ i : Fin N, |(v - u) i| ≤ ‖v - u‖ := abs_coord_le_norm (v - u)
  have h1 : |lpNorm p v - lpNorm p u| ≤ (N : ℝ) ^ (1 / p) * ‖v - u‖ :=
    (abs_lpNorm_sub_lpNorm_le hp v u).trans
      (lpNorm_le_rpow_card_mul hp0 (norm_nonneg _) hcoord)
  have h2 : (N : ℝ) ^ (1 / p) * ‖v - u‖ ≤ C * ‖v - u‖ := by
    dsimp [C]
    nlinarith [norm_nonneg (v - u)]
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hvu
  exact (h1.trans h2).trans_lt ((lt_div_iff₀' hC).mp hvu)

/-- Global $M_G$-Lipschitz continuity of the linearized $\ell_p$ sample loss
$F_{\theta^k}(\cdot; x)$ from Appendix `` (`suppl.tex`,
lines 216--221). -/
theorem abs_linearizedSampleLoss_sub_le {p MD : ℝ} {d m N : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {θk : EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin m)}
    (hp : 1 ≤ p) (hMD : 0 ≤ MD)
    (hJ : ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F x θk r j| ≤ MD)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |linearizedSampleLoss p F θk x θ₁ - linearizedSampleLoss p F θk x θ₂| ≤
      oadmLipConst p N d MD * ‖θ₁ - θ₂‖ := by
  rw [linearizedSampleLoss_apply, linearizedSampleLoss_apply]
  set L := fderiv ℝ (fun θ' ↦ F θ' x) θk
  have hdiff :
      (F θk x + L (θ₁ - θk)) - (F θk x + L (θ₂ - θk)) = L (θ₁ - θ₂) := by
    rw [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
  have hrow : ∀ r : Fin N, |(L (θ₁ - θ₂)) r| ≤ Real.sqrt d * MD * ‖θ₁ - θ₂‖ := by
    intro r
    rw [fderiv_apply_eq_sum_jacobianEntry]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j : Fin d ↦ |jacobianEntry F x θk r j|) (fun j : Fin d ↦ |(θ₁ - θ₂) j|)
    have hsum_abs :
        |∑ j : Fin d, jacobianEntry F x θk r j * (θ₁ - θ₂) j| ≤
          ∑ j : Fin d, |jacobianEntry F x θk r j| * |(θ₁ - θ₂) j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    have hA :
        Real.sqrt (∑ j : Fin d, |jacobianEntry F x θk r j| ^ 2) ≤ Real.sqrt d * MD := by
      have hle : ∑ j : Fin d, |jacobianEntry F x θk r j| ^ 2 ≤ (d : ℝ) * MD ^ 2 := by
        calc ∑ j : Fin d, |jacobianEntry F x θk r j| ^ 2
            ≤ ∑ _j : Fin d, MD ^ 2 :=
              Finset.sum_le_sum fun j _ ↦
                sq_le_sq'
                  (by linarith [abs_nonneg (jacobianEntry F x θk r j), hJ r j]) (hJ r j)
          _ = (d : ℝ) * MD ^ 2 := by simp
      calc Real.sqrt (∑ j : Fin d, |jacobianEntry F x θk r j| ^ 2)
          ≤ Real.sqrt ((d : ℝ) * MD ^ 2) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt d * Real.sqrt (MD ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (MD ^ 2)
        _ = Real.sqrt d * MD := by rw [Real.sqrt_sq hMD]
    have hB : Real.sqrt (∑ j : Fin d, |(θ₁ - θ₂) j| ^ 2) = ‖θ₁ - θ₂‖ := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs]
    calc |∑ j : Fin d, jacobianEntry F x θk r j * (θ₁ - θ₂) j|
        ≤ Real.sqrt (∑ j : Fin d, |jacobianEntry F x θk r j| ^ 2) *
            Real.sqrt (∑ j : Fin d, |(θ₁ - θ₂) j| ^ 2) := hsum_abs.trans hcs
      _ ≤ (Real.sqrt d * MD) * ‖θ₁ - θ₂‖ := by
          rw [hB]
          exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
      _ = Real.sqrt d * MD * ‖θ₁ - θ₂‖ := by ring
  calc |lpNorm p (F θk x + L (θ₁ - θk)) - lpNorm p (F θk x + L (θ₂ - θk))|
      ≤ lpNorm p (L (θ₁ - θ₂)) := by
        simpa [hdiff] using
          abs_lpNorm_sub_lpNorm_le hp (F θk x + L (θ₁ - θk)) (F θk x + L (θ₂ - θk))
    _ ≤ (N : ℝ) ^ (1 / p) * (Real.sqrt d * MD * ‖θ₁ - θ₂‖) :=
        lpNorm_le_rpow_card_mul (zero_lt_one.trans_le hp) (by positivity) hrow
    _ = oadmLipConst p N d MD * ‖θ₁ - θ₂‖ := by
        rw [oadmLipConst_def]
        ring

private theorem le_zero_of_forall_Ioo_mul_le {A B : ℝ}
    (h : ∀ τ : ℝ, 0 < τ → τ < 1 → A ≤ τ * B) : A ≤ 0 := by
  by_contra hA
  push Not at hA
  by_cases hB : B ≤ 0
  · have h1 := h (1 / 2) (by norm_num) (by norm_num)
    linarith
  · push Not at hB
    set τ := min (1 / 2) (A / (2 * B))
    have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hA (by positivity))
    have hτ1 : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hτB : τ * B ≤ A / 2 := by
      have hle : τ ≤ A / (2 * B) := min_le_right _ _
      calc τ * B ≤ (A / (2 * B)) * B := mul_le_mul_of_nonneg_right hle hB.le
        _ = A / 2 := by field_simp [hB.ne']
    linarith [h τ hτ0 hτ1]

private theorem oadmLipConst_le_sqrt_mul_of_pos {p : ℝ} {N d : ℕ} {MD : ℝ}
    (hd : 0 < d) (hMD : 0 ≤ MD) :
    oadmLipConst p N d MD ≤ Real.sqrt d * oadmLipConst p N d MD := by
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simpa using Real.sqrt_le_sqrt h1
  nlinarith [oadmLipConst_nonneg (p := p) N d hMD]

/-- Subgradient norm bound $\|g\|_2 \le M_G$ for the linearized $\ell_p$ loss
(`suppl.tex`, lines 215--223). -/
theorem norm_subgradient_linearizedSampleLoss_le {p MD : ℝ} {d m N : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {θk θ₁ gSub : EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin m)}
    (hp : 1 ≤ p) (hMD : 0 ≤ MD)
    (hJ : ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F x θk r j| ≤ MD)
    (hg : gSub ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun θ ↦ (linearizedSampleLoss p F θk x θ : EReal)) θ₁) :
    ‖gSub‖ ≤ oadmLipConst p N d MD := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hg
  by_cases hg0 : ‖gSub‖ = 0
  · rw [hg0]
    exact oadmLipConst_nonneg N d hMD
  · have hstep := hg (θ₁ + gSub)
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hstep
    have hlip := abs_linearizedSampleLoss_sub_le hp hMD hJ (θ₁ + gSub) θ₁
    rw [add_sub_cancel_left] at hlip
    have hsq : ‖gSub‖ ^ 2 ≤ oadmLipConst p N d MD * ‖gSub‖ := by
      linarith [le_abs_self (linearizedSampleLoss p F θk x (θ₁ + gSub) -
        linearizedSampleLoss p F θk x θ₁)]
    have hpos : 0 < ‖gSub‖ := lt_of_le_of_ne (norm_nonneg gSub) (Ne.symm hg0)
    nlinarith

/-- Subgradient bound $\|g_F\|_2 \le \sqrt{d}\,M_G + h D_{\mathcal{C}}$ for $F^{(k)}(\cdot; x)$ on
$\mathcal{C}$ from Equation `` (`suppl.tex`, lines 225--227). -/
theorem norm_subgradient_sadmSampleObj_le {p h MD : ℝ} {d m N : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θ gF : EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin m)}
    (hp : 1 ≤ p) (hh : 0 ≤ h) (hMD : 0 ≤ MD) (hC_bdd : Bornology.IsBounded C)
    (hθk : θk ∈ C) (hθ : θ ∈ C)
    (hJ : ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F x θk r j| ≤ MD)
    (hgF : gF ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun θ' ↦ (sadmSampleObj p h F θk x θ' : EReal)) θ) :
    ‖gF‖ ≤ Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hgF0 : gF = 0 := Subsingleton.elim _ _
    rw [hgF0, norm_zero, oadmLipConst_def, Nat.cast_zero, Real.sqrt_zero]
    have hd0 : 0 ≤ Metric.diam C := Metric.diam_nonneg
    positivity
  rw [TauCeti.mem_subdifferential_coe_iff] at hgF
  by_cases hgF0 : ‖gF‖ = 0
  · rw [hgF0]
    have hd0 : 0 ≤ Metric.diam C := Metric.diam_nonneg
    have hm0 := oadmLipConst_nonneg (p := p) N d hMD
    positivity
  · have hpos : 0 < ‖gF‖ := lt_of_le_of_ne (norm_nonneg gF) (Ne.symm hgF0)
    have hdiam : ‖θ - θk‖ ≤ Metric.diam C := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hC_bdd hθ hθk
    have hA : ‖gF‖ ^ 2 - (oadmLipConst p N d MD + h * Metric.diam C) * ‖gF‖ ≤ 0 := by
      refine le_zero_of_forall_Ioo_mul_le (B := (h / 2) * ‖gF‖ ^ 2) fun τ hτ0 _hτ1 ↦ ?_
      have hstep := hgF (θ + τ • gF)
      rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hstep
      have hlip :
          linearizedSampleLoss p F θk x (θ + τ • gF) - linearizedSampleLoss p F θk x θ ≤
            τ * (oadmLipConst p N d MD * ‖gF‖) := by
        have hl := (le_abs_self _).trans
          (abs_linearizedSampleLoss_sub_le hp hMD hJ (θ + τ • gF) θ)
        simpa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hτ0, mul_assoc,
          mul_left_comm] using hl
      have hquad :
          ‖θ + τ • gF - θk‖ ^ 2 - ‖θ - θk‖ ^ 2 =
            2 * τ * ⟪θ - θk, gF⟫_ℝ + τ ^ 2 * ‖gF‖ ^ 2 := by
        have heq : θ + τ • gF - θk = (θ - θk) + τ • gF := by abel
        rw [heq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hτ0]
        ring
      have hcs : ⟪θ - θk, gF⟫_ℝ ≤ Metric.diam C * ‖gF‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdiam (norm_nonneg gF))
      simp only [sadmSampleObj_apply] at hstep
      have hcomb :
          τ * ‖gF‖ ^ 2 ≤ τ * (oadmLipConst p N d MD * ‖gF‖) +
            (h / 2) * (2 * τ * (Metric.diam C * ‖gF‖) + τ ^ 2 * ‖gF‖ ^ 2) := by
        have hqle :
            (h / 2) * (‖θ + τ • gF - θk‖ ^ 2 - ‖θ - θk‖ ^ 2) ≤
              (h / 2) * (2 * τ * (Metric.diam C * ‖gF‖) + τ ^ 2 * ‖gF‖ ^ 2) := by
          rw [hquad]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        linarith
      have hdiv :
          τ * (‖gF‖ ^ 2 - (oadmLipConst p N d MD + h * Metric.diam C) * ‖gF‖) ≤
            τ * (τ * ((h / 2) * ‖gF‖ ^ 2)) := by
        linarith
      exact le_of_mul_le_mul_left hdiv hτ0
    have h1 : ‖gF‖ ≤ oadmLipConst p N d MD + h * Metric.diam C := by nlinarith
    linarith [oadmLipConst_le_sqrt_mul_of_pos (p := p) (N := N) hd hMD]

private theorem abs_half_norm_sub_sq_sub_le {h : ℝ} {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θ₁ θ₂ : EuclideanSpace ℝ (Fin d)}
    (hh : 0 ≤ h) (hC_bdd : Bornology.IsBounded C)
    (hθk : θk ∈ C) (hθ₁ : θ₁ ∈ C) (hθ₂ : θ₂ ∈ C) :
    |(h / 2) * ‖θ₁ - θk‖ ^ 2 - (h / 2) * ‖θ₂ - θk‖ ^ 2| ≤
      h * Metric.diam C * ‖θ₁ - θ₂‖ := by
  have hd1 : ‖θ₁ - θk‖ ≤ Metric.diam C := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hC_bdd hθ₁ hθk
  have hd2 : ‖θ₂ - θk‖ ≤ Metric.diam C := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hC_bdd hθ₂ hθk
  have hnorm : |‖θ₁ - θk‖ - ‖θ₂ - θk‖| ≤ ‖θ₁ - θ₂‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (θ₁ - θk) (θ₂ - θk)
  have hfact :
      (h / 2) * ‖θ₁ - θk‖ ^ 2 - (h / 2) * ‖θ₂ - θk‖ ^ 2 =
        (h / 2 * (‖θ₁ - θk‖ + ‖θ₂ - θk‖)) * (‖θ₁ - θk‖ - ‖θ₂ - θk‖) := by ring
  rw [hfact, abs_mul, abs_of_nonneg (by positivity)]
  calc (h / 2 * (‖θ₁ - θk‖ + ‖θ₂ - θk‖)) * |‖θ₁ - θk‖ - ‖θ₂ - θk‖|
      ≤ (h / 2 * (Metric.diam C + Metric.diam C)) * ‖θ₁ - θ₂‖ := by
        refine mul_le_mul ?_ hnorm (abs_nonneg _) (by positivity)
        nlinarith [Metric.diam_nonneg (s := C)]
    _ = h * Metric.diam C * ‖θ₁ - θ₂‖ := by ring

/-- Lipschitz continuity of $F^{(k)}(\cdot; x)$ on $\mathcal{C}$ with constant
$\sqrt{d}\,M_G + h D_{\mathcal{C}}$ from Appendix ``
(`suppl.tex`, lines 236--239). -/
theorem abs_sadmSampleObj_sub_le {p h MD : ℝ} {d m N : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θ₁ θ₂ : EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin m)}
    (hp : 1 ≤ p) (hh : 0 ≤ h) (hMD : 0 ≤ MD) (hC_bdd : Bornology.IsBounded C)
    (hθk : θk ∈ C) (hJ : ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F x θk r j| ≤ MD)
    (hθ₁ : θ₁ ∈ C) (hθ₂ : θ₂ ∈ C) :
    |sadmSampleObj p h F θk x θ₁ - sadmSampleObj p h F θk x θ₂| ≤
      (Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C) * ‖θ₁ - θ₂‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have heq : θ₁ = θ₂ := Subsingleton.elim _ _
    simp [heq]
  rw [sadmSampleObj_apply, sadmSampleObj_apply]
  have hsplit :
      (linearizedSampleLoss p F θk x θ₁ + (h / 2) * ‖θ₁ - θk‖ ^ 2) -
          (linearizedSampleLoss p F θk x θ₂ + (h / 2) * ‖θ₂ - θk‖ ^ 2) =
        (linearizedSampleLoss p F θk x θ₁ - linearizedSampleLoss p F θk x θ₂) +
          ((h / 2) * ‖θ₁ - θk‖ ^ 2 - (h / 2) * ‖θ₂ - θk‖ ^ 2) := by ring
  rw [hsplit]
  have h1 :
      |linearizedSampleLoss p F θk x θ₁ - linearizedSampleLoss p F θk x θ₂| ≤
        Real.sqrt d * oadmLipConst p N d MD * ‖θ₁ - θ₂‖ := by
    refine (abs_linearizedSampleLoss_sub_le hp hMD hJ θ₁ θ₂).trans ?_
    exact mul_le_mul_of_nonneg_right
      (oadmLipConst_le_sqrt_mul_of_pos hd hMD) (norm_nonneg _)
  have h2 := abs_half_norm_sub_sq_sub_le hh hC_bdd hθk hθ₁ hθ₂
  calc |(linearizedSampleLoss p F θk x θ₁ - linearizedSampleLoss p F θk x θ₂) +
          ((h / 2) * ‖θ₁ - θk‖ ^ 2 - (h / 2) * ‖θ₂ - θk‖ ^ 2)|
      ≤ |linearizedSampleLoss p F θk x θ₁ - linearizedSampleLoss p F θk x θ₂| +
          |(h / 2) * ‖θ₁ - θk‖ ^ 2 - (h / 2) * ‖θ₂ - θk‖ ^ 2| := abs_add_le _ _
    _ ≤ Real.sqrt d * oadmLipConst p N d MD * ‖θ₁ - θ₂‖ +
          h * Metric.diam C * ‖θ₁ - θ₂‖ := add_le_add h1 h2
    _ = (Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C) * ‖θ₁ - θ₂‖ := by ring

/-- Lipschitz continuity of the mini-batch inner objective $F^{(k)}(\cdot; [x^j]_{j \in [J]})$ on
$\mathcal{C}$ from Appendix ``. -/
theorem abs_sadmBatchSampleObj_sub_le {p h MD : ℝ} {d m N J : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θ₁ θ₂ : EuclideanSpace ℝ (Fin d)} {xBatch : Fin J → EuclideanSpace ℝ (Fin m)}
    (hp : 1 ≤ p) (hh : 0 ≤ h) (hMD : 0 ≤ MD) (hJ_pos : 0 < J)
    (hC_bdd : Bornology.IsBounded C) (hθk : θk ∈ C)
    (hJac : ∀ j : Fin J, ∀ r : Fin N, ∀ l : Fin d, |jacobianEntry F (xBatch j) θk r l| ≤ MD)
    (hθ₁ : θ₁ ∈ C) (hθ₂ : θ₂ ∈ C) :
    |sadmBatchSampleObj p h F θk xBatch θ₁ - sadmBatchSampleObj p h F θk xBatch θ₂| ≤
      (Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C) * ‖θ₁ - θ₂‖ := by
  rw [sadmBatchSampleObj_eq_avg_sadmSampleObj hJ_pos,
    sadmBatchSampleObj_eq_avg_sadmSampleObj hJ_pos, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (by positivity)]
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ_pos.ne'
  set L := Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C
  calc (1 / (J : ℝ)) * |∑ j : Fin J, (sadmSampleObj p h F θk (xBatch j) θ₁ -
          sadmSampleObj p h F θk (xBatch j) θ₂)|
      ≤ (1 / (J : ℝ)) * ∑ j : Fin J, |sadmSampleObj p h F θk (xBatch j) θ₁ -
          sadmSampleObj p h F θk (xBatch j) θ₂| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (J : ℝ)) * ∑ _j : Fin J, L * ‖θ₁ - θ₂‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        exact abs_sadmSampleObj_sub_le hp hh hMD hC_bdd hθk (hJac j) hθ₁ hθ₂
    _ = L * ‖θ₁ - θ₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hJ_ne]

private theorem convexOn_linearizedSampleLoss_aux {p : ℝ} {d m N : ℕ} (hp : 1 ≤ p)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin m))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) :
    ConvexOn ℝ C (linearizedSampleLoss p F θk x) := by
  refine ⟨hC, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [linearizedSampleLoss_apply, smul_eq_mul]
  set L := fderiv ℝ (fun θ' ↦ F θ' x) θk
  have haff :
      F θk x + L ((a • u + b • v) - θk) =
        a • (F θk x + L (u - θk)) + b • (F θk x + L (v - θk)) := by
    have hsub : (a • u + b • v) - θk = a • (u - θk) + b • (v - θk) := by
      calc (a • u + b • v) - θk
          = (a • u + b • v) - (1 : ℝ) • θk := by rw [one_smul]
        _ = (a • u + b • v) - (a + b) • θk := by rw [hab]
        _ = a • (u - θk) + b • (v - θk) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, map_add, map_smul, map_smul, smul_add, smul_add]
    calc F θk x + (a • L (u - θk) + b • L (v - θk))
        = (1 : ℝ) • F θk x + (a • L (u - θk) + b • L (v - θk)) := by rw [one_smul]
      _ = (a + b) • F θk x + (a • L (u - θk) + b • L (v - θk)) := by rw [hab]
      _ = (a • F θk x + a • L (u - θk)) + (b • F θk x + b • L (v - θk)) := by
          rw [add_smul]; abel
  rw [haff]
  simpa only [smul_eq_mul] using (convexOn_lpNorm hp N).2 trivial trivial ha hb hab

private theorem strongConvexOn_add_half_norm_sub_sq {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : StrongConvexOn C μ φ) (a : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn C (μ + a) (fun θ ↦ φ θ + (a / 2) * ‖θ - c‖ ^ 2) := by
  rw [strongConvexOn_iff_convex] at hφ ⊢
  refine ⟨hφ.1, fun u hu v hv s t hs ht hst ↦ ?_⟩
  have hbase := hφ.2 hu hv hs ht hst
  simp only [smul_eq_mul] at hbase ⊢
  have hquad : ∀ z : EuclideanSpace ℝ (Fin d),
      (a / 2) * ‖z - c‖ ^ 2 - (a / 2) * ‖z‖ ^ 2 = -a * ⟪z, c⟫_ℝ + (a / 2) * ‖c‖ ^ 2 := by
    intro z
    rw [norm_sub_sq_real]
    ring
  have hsplit : ∀ z : EuclideanSpace ℝ (Fin d),
      φ z + (a / 2) * ‖z - c‖ ^ 2 - (μ + a) / 2 * ‖z‖ ^ 2 =
        (φ z - μ / 2 * ‖z‖ ^ 2) + (-a * ⟪z, c⟫_ℝ + (a / 2) * ‖c‖ ^ 2) := by
    intro z
    linarith [hquad z]
  rw [hsplit (s • u + t • v), hsplit u, hsplit v, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  have haff :
      -a * (s * ⟪u, c⟫_ℝ + t * ⟪v, c⟫_ℝ) + (a / 2) * ‖c‖ ^ 2 =
        s * (-a * ⟪u, c⟫_ℝ + (a / 2) * ‖c‖ ^ 2) +
          t * (-a * ⟪v, c⟫_ℝ + (a / 2) * ‖c‖ ^ 2) := by
    calc -a * (s * ⟪u, c⟫_ℝ + t * ⟪v, c⟫_ℝ) + (a / 2) * ‖c‖ ^ 2
        = -a * (s * ⟪u, c⟫_ℝ + t * ⟪v, c⟫_ℝ) + (1 : ℝ) * ((a / 2) * ‖c‖ ^ 2) := by rw [one_mul]
      _ = -a * (s * ⟪u, c⟫_ℝ + t * ⟪v, c⟫_ℝ) + (s + t) * ((a / 2) * ‖c‖ ^ 2) := by rw [hst]
      _ = s * (-a * ⟪u, c⟫_ℝ + (a / 2) * ‖c‖ ^ 2) +
            t * (-a * ⟪v, c⟫_ℝ + (a / 2) * ‖c‖ ^ 2) := by ring
  linarith

private theorem strongConvexOn_add_inner_sub {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : StrongConvexOn C μ φ) (lam w : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn C μ (fun θ ↦ φ θ + ⟪lam, θ - w⟫_ℝ) := by
  rw [strongConvexOn_iff_convex] at hφ ⊢
  refine ⟨hφ.1, fun u hu v hv s t hs ht hst ↦ ?_⟩
  have hbase := hφ.2 hu hv hs ht hst
  simp only [smul_eq_mul] at hbase ⊢
  have hsub : (s • u + t • v) - w = s • (u - w) + t • (v - w) := by
    calc (s • u + t • v) - w
        = (s • u + t • v) - (1 : ℝ) • w := by rw [one_smul]
      _ = (s • u + t • v) - (s + t) • w := by rw [hst]
      _ = s • (u - w) + t • (v - w) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  linarith

theorem continuous_sadmSampleObj {p : ℝ} (hp : 1 ≤ p) (h : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin m)) :
    Continuous (sadmSampleObj p h F θk x) := by
  rw [sadmSampleObj_def]
  have hlin : Continuous (linearizedSampleLoss p F θk x) := by
    rw [linearizedSampleLoss_def]
    exact (continuous_lpNorm hp N).comp
      (continuous_const.add ((fderiv ℝ (fun θ' ↦ F θ' x) θk).continuous.comp
        (continuous_id.sub continuous_const)))
  exact hlin.add (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2))

private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

theorem continuous_sadmBatchSampleObj {p : ℝ} (hp : 1 ≤ p) (h : ℝ) {d m N J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (xBatch : Fin J → EuclideanSpace ℝ (Fin m)) :
    Continuous (sadmBatchSampleObj p h F θk xBatch) := by
  rw [sadmBatchSampleObj_def]
  have hsum : Continuous (fun θ ↦ ∑ j : Fin J, linearizedSampleLoss p F θk (xBatch j) θ) :=
    continuous_finset_sum_real Finset.univ fun j _ ↦ by
      rw [linearizedSampleLoss_def]
      exact (continuous_lpNorm hp N).comp
        (continuous_const.add ((fderiv ℝ (fun θ' ↦ F θ' (xBatch j)) θk).continuous.comp
          (continuous_id.sub continuous_const)))
  exact (continuous_const.mul hsum).add
    (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2))

/-- $h$-strong convexity of $F^{(k)}(\cdot; x)$ on $\mathcal{C}$ (`suppl.tex`, line 241). -/
theorem strongConvexOn_sadmSampleObj {p : ℝ} (hp : 1 ≤ p) (h : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin m))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) :
    StrongConvexOn C h (sadmSampleObj p h F θk x) := by
  have h0 : StrongConvexOn C 0 (linearizedSampleLoss p F θk x) :=
    strongConvexOn_zero.mpr (convexOn_linearizedSampleLoss_aux hp F θk x hC)
  simpa [sadmSampleObj_def] using strongConvexOn_add_half_norm_sub_sq h0 h θk

/-- $h$-strong convexity of the mini-batch inner objective $F^{(k)}(\cdot; [x^j]_{j \in [J]})$. -/
theorem strongConvexOn_sadmBatchSampleObj {p : ℝ} (hp : 1 ≤ p) (h : ℝ) {d m N J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (xBatch : Fin J → EuclideanSpace ℝ (Fin m))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) :
    StrongConvexOn C h (sadmBatchSampleObj p h F θk xBatch) := by
  have hsum :
      ConvexOn ℝ C (fun θ ↦
        (1 / (J : ℝ)) * ∑ j : Fin J, linearizedSampleLoss p F θk (xBatch j) θ) := by
    refine ⟨hC, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hfin :
        ∑ j : Fin J, linearizedSampleLoss p F θk (xBatch j) (a • u + b • v) ≤
          a * ∑ j : Fin J, linearizedSampleLoss p F θk (xBatch j) u +
            b * ∑ j : Fin J, linearizedSampleLoss p F θk (xBatch j) v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦
        (convexOn_linearizedSampleLoss_aux hp F θk (xBatch j) hC).2 hu hv ha hb hab
    have hnonneg : (0 : ℝ) ≤ 1 / (J : ℝ) := by positivity
    nlinarith
  have h0 : StrongConvexOn C 0 (fun θ ↦
      (1 / (J : ℝ)) * ∑ j : Fin J, linearizedSampleLoss p F θk (xBatch j) θ) :=
    strongConvexOn_zero.mpr hsum
  simpa [sadmBatchSampleObj_def] using strongConvexOn_add_half_norm_sub_sq h0 h θk

/-! ### Existence, Uniqueness, and Variational Optimality for Strongly Convex Subproblems -/

/-- Existence and uniqueness of a constrained minimizer of any continuous $\mu$-strongly convex
function ($\mu > 0$) on a nonempty closed convex subset $\mathcal{C} \subseteq \mathbb{R}^d$. -/
theorem oadm_existsUnique_isMinOn_of_strongConvexOn {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hφ_cont : ContinuousOn φ C) (hφ_sc : StrongConvexOn C μ φ) (hμ : 0 < μ) :
    ∃! z : EuclideanSpace ℝ (Fin d), z ∈ C ∧ ∀ w ∈ C, φ z ≤ φ w := by
  obtain ⟨z₀, hz₀⟩ := hC_ne
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ z - (μ / 2) * ‖z‖ ^ 2
  have hψ_conv : ConvexOn ℝ C ψ := strongConvexOn_iff_convex.mp hφ_sc
  have hψ_cont : ContinuousOn ψ C :=
    hφ_cont.sub (continuousOn_const.mul ((continuous_id.norm.pow 2).continuousOn))
  have hsub_coercive : ∀ᶠ z in cocompact (EuclideanSpace ℝ (Fin d)) ⊓ 𝓟 C, φ z₀ ≤ φ z := by
    let K₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall z₀ 1
    have hK₁_compact : IsCompact K₁ := isCompact_closedBall z₀ 1
    obtain ⟨m, hm⟩ := (hK₁_compact.inter_right hC_closed).bddBelow_image
      (hψ_cont.mono Set.inter_subset_right)
    have hm_le : ∀ w ∈ C, ‖w - z₀‖ ≤ 1 → m ≤ ψ w := fun w hw hwn ↦
      hm ⟨w, ⟨Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]), hw⟩, rfl⟩
    let M₁ : ℝ := ‖z₀‖ + 1
    let A : ℝ := 2 * |ψ z₀ - m| + μ * M₁ + 1
    let R : ℝ := max 1 ((2 / μ) * A + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRpos : 0 < R := zero_lt_one.trans_le hR1
    refine (hasBasis_cocompact.inf_principal C).eventually_iff.mpr
      ⟨Metric.closedBall z₀ R, isCompact_closedBall z₀ R, fun z hz ↦ ?_⟩
    rcases hz with ⟨hz_ball, hzC⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hz_ball
    have hnz : 0 < ‖z - z₀‖ := hRpos.trans hz_ball
    have hR_lt : R < ‖z - z₀‖ := hz_ball
    let t : ℝ := 1 / ‖z - z₀‖
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hnz).mpr (hR1.trans hR_lt.le)
    let u : EuclideanSpace ℝ (Fin d) := (1 - t) • z₀ + t • z
    have huC : u ∈ C := hφ_sc.1 hz₀ hzC (sub_nonneg.mpr ht1) ht0 (by ring)
    have hu_sub : u - z₀ = t • (z - z₀) := by
      simp only [u]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hu_norm : ‖u - z₀‖ = 1 := by
      rw [hu_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
        one_div_mul_cancel hnz.ne']
    have hmu : m ≤ ψ u := hm_le u huC hu_norm.le
    have hcvx := hψ_conv.2 hz₀ hzC (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hcvx
    have hlin : t * (ψ z - ψ z₀) ≥ m - ψ z₀ := by nlinarith
    have hdiv : ψ z - ψ z₀ ≥ (m - ψ z₀) * ‖z - z₀‖ := by
      have h1 : (m - ψ z₀) * ‖z - z₀‖ ≤ t * (ψ z - ψ z₀) * ‖z - z₀‖ :=
        mul_le_mul_of_nonneg_right hlin hnz.le
      have h2 : t * (ψ z - ψ z₀) * ‖z - z₀‖ = ψ z - ψ z₀ := by
        dsimp [t]
        field_simp [hnz.ne']
      linarith
    have hnorm_sq : ‖z‖ ^ 2 - ‖z₀‖ ^ 2 ≥ ‖z - z₀‖ ^ 2 - 2 * ‖z₀‖ * ‖z - z₀‖ := by
      have hsub : z = (z - z₀) + z₀ := (sub_add_cancel z z₀).symm
      have hcs : -⟪z - z₀, z₀⟫_ℝ ≤ ‖z - z₀‖ * ‖z₀‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm (z - z₀) z₀)
      have hexp : ‖z‖ ^ 2 = ‖z - z₀‖ ^ 2 + 2 * ⟪z - z₀, z₀⟫_ℝ + ‖z₀‖ ^ 2 := by
        conv_lhs => rw [hsub, norm_add_sq_real]
      nlinarith
    have hdiff : φ z - φ z₀ = (ψ z - ψ z₀) + (μ / 2) * (‖z‖ ^ 2 - ‖z₀‖ ^ 2) := by
      dsimp [ψ]
      ring
    have habs : -|ψ z₀ - m| ≤ m - ψ z₀ := neg_le_of_abs_le (by rw [abs_sub_comm])
    have hquad :
        φ z - φ z₀ ≥ (μ / 2) * ‖z - z₀‖ ^ 2 - (|ψ z₀ - m| + μ * ‖z₀‖) * ‖z - z₀‖ := by
      have hm_mul : -|ψ z₀ - m| * ‖z - z₀‖ ≤ (m - ψ z₀) * ‖z - z₀‖ :=
        mul_le_mul_of_nonneg_right habs hnz.le
      nlinarith
    have hA_gt : (μ / 2) * ‖z - z₀‖ > |ψ z₀ - m| + μ * ‖z₀‖ := by
      have h2 : (2 / μ) * A < ‖z - z₀‖ :=
        lt_of_le_of_lt ((le_max_right (1 : ℝ) ((2 / μ) * A + 1)).trans' (by linarith)) hR_lt
      have h3 : A < (μ / 2) * ‖z - z₀‖ := by
        have := mul_lt_mul_of_pos_left h2 (by positivity : 0 < μ / 2)
        have hEq : (μ / 2) * ((2 / μ) * A) = A := by field_simp [hμ.ne']
        linarith
      have hM : |ψ z₀ - m| + μ * ‖z₀‖ ≤ A := by
        dsimp [A, M₁]
        nlinarith [abs_nonneg (ψ z₀ - m), norm_nonneg z₀]
      linarith
    nlinarith
  obtain ⟨zMin, hzMin, hMin⟩ := hφ_cont.exists_isMinOn' hC_closed hz₀ hsub_coercive
  refine ⟨zMin, ⟨hzMin, fun w hw ↦ hMin hw⟩, fun y hy ↦ ?_⟩
  exact (hφ_sc.strictConvexOn hμ).eq_of_isMinOn hy.2 hMin hy.1 hzMin

private theorem directional_variational_of_isMinOn {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {μ : ℝ} {zStar : EuclideanSpace ℝ (Fin d)}
    (hφ_sc : StrongConvexOn C μ φ) (hzStar : zStar ∈ C)
    (hψ_deriv : HasFDerivAt ψ ψ' zStar)
    (hMin : ∀ w ∈ C, φ zStar + ψ zStar ≤ φ w + ψ w)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ C) :
    φ zStar - φ w + ψ' (zStar - w) ≤ -(μ / 2) * ‖zStar - w‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ z - (μ / 2) * ‖z‖ ^ 2
  have hg_conv : ConvexOn ℝ C g := strongConvexOn_iff_convex.mp hφ_sc
  have hline : HasDerivAt (fun τ : ℝ ↦ zStar + τ • (w - zStar)) (w - zStar) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ • (w - zStar)) (w - zStar) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (w - zStar)
    exact h1.const_add zStar
  have hcomp : HasDerivAt (fun τ : ℝ ↦ ψ (zStar + τ • (w - zStar))) (ψ' (w - zStar)) 0 := by
    have hψ0 : HasFDerivAt ψ ψ' (zStar + (0 : ℝ) • (w - zStar)) := by
      simpa using hψ_deriv
    simpa [Function.comp_def] using hψ0.comp_hasDerivAt 0 hline
  have htend :
      Tendsto (fun τ : ℝ ↦ τ⁻¹ * (ψ (zStar + τ • (w - zStar)) - ψ zStar))
        (𝓝[>] (0 : ℝ)) (𝓝 (ψ' (w - zStar))) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
    simpa [smul_eq_mul, zero_add] using h0
  have hev :
      ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
        φ zStar - φ w + (μ / 2) * (‖w‖ ^ 2 - ‖zStar‖ ^ 2) -
          (μ / 2) * (‖zStar + τ • (w - zStar)‖ ^ 2 - ‖zStar‖ ^ 2) / τ ≤
          (ψ (zStar + τ • (w - zStar)) - ψ zStar) / τ := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hτ1 : τ < 1 := hτ.2
    have hcomb : zStar + τ • (w - zStar) = (1 - τ) • zStar + τ • w := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hmem : zStar + τ • (w - zStar) ∈ C := by
      rw [hcomb]
      exact hφ_sc.1 hzStar hw (sub_nonneg.mpr hτ1.le) hτ0.le (by ring)
    have hmin_τ := hMin (zStar + τ • (w - zStar)) hmem
    have hcvx := hg_conv.2 hzStar hw (sub_nonneg.mpr hτ1.le) hτ0.le (by ring)
    rw [← hcomb] at hcvx
    simp only [g, smul_eq_mul] at hcvx
    have hadd :
        τ * (φ zStar - φ w + (μ / 2) * (‖w‖ ^ 2 - ‖zStar‖ ^ 2)) =
          (φ zStar - (μ / 2) * ‖zStar‖ ^ 2) -
            ((1 - τ) * (φ zStar - (μ / 2) * ‖zStar‖ ^ 2) +
              τ * (φ w - (μ / 2) * ‖w‖ ^ 2)) := by
      ring
    have hstep :
        τ * (φ zStar - φ w + (μ / 2) * (‖w‖ ^ 2 - ‖zStar‖ ^ 2)) -
          (μ / 2) * (‖zStar + τ • (w - zStar)‖ ^ 2 - ‖zStar‖ ^ 2) ≤
          ψ (zStar + τ • (w - zStar)) - ψ zStar := by
      linarith [hadd, hmin_τ, hcvx]
    have hdiv := div_le_div_of_nonneg_right hstep hτ0.le
    rw [sub_div, mul_div_cancel_left₀ _ hτ0.ne'] at hdiv
    exact hdiv
  have hnorm_deriv :
      HasDerivAt (fun τ : ℝ ↦ (μ / 2) * ‖zStar + τ • (w - zStar)‖ ^ 2)
        (μ * ⟪zStar, w - zStar⟫_ℝ) 0 := by
    have hn : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ zStar) (zStar + (0 : ℝ) • (w - zStar)) := by
      simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) zStar
    have hcomp_n : HasDerivAt (fun τ : ℝ ↦ ‖zStar + τ • (w - zStar)‖ ^ 2)
        (((2 : ℕ) • innerSL ℝ zStar) (w - zStar)) 0 := by
      simpa [Function.comp_def] using hn.comp_hasDerivAt 0 hline
    have hmul := hcomp_n.const_mul (μ / 2)
    have hval : (μ / 2) * ((2 : ℕ) • innerSL ℝ zStar) (w - zStar) =
        μ * ⟪zStar, w - zStar⟫_ℝ := by
      simp [nsmul_eq_mul, innerSL_apply_apply]
      ring
    rwa [hval] at hmul
  have htend_lhs :
      Tendsto
        (fun τ : ℝ ↦
          φ zStar - φ w + (μ / 2) * (‖w‖ ^ 2 - ‖zStar‖ ^ 2) -
            (μ / 2) * (‖zStar + τ • (w - zStar)‖ ^ 2 - ‖zStar‖ ^ 2) / τ)
        (𝓝[>] (0 : ℝ))
        (𝓝 (φ zStar - φ w + (μ / 2) * (‖w‖ ^ 2 - ‖zStar‖ ^ 2) -
          μ * ⟪zStar, w - zStar⟫_ℝ)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hnorm_deriv).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
    have h1 :
        Tendsto
          (fun τ : ℝ ↦ (μ / 2) * (‖zStar + τ • (w - zStar)‖ ^ 2 - ‖zStar‖ ^ 2) / τ)
          (𝓝[>] (0 : ℝ)) (𝓝 (μ * ⟪zStar, w - zStar⟫_ℝ)) := by
      simpa [smul_eq_mul, mul_sub, mul_div_assoc, div_eq_inv_mul, zero_add] using h0
    exact tendsto_const_nhds.sub h1
  have htend_rhs :
      Tendsto (fun τ : ℝ ↦ (ψ (zStar + τ • (w - zStar)) - ψ zStar) / τ)
        (𝓝[>] (0 : ℝ)) (𝓝 (ψ' (w - zStar))) := by
    simpa [div_eq_inv_mul] using htend
  have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs hev
  have hnorm_id :
      (μ / 2) * (‖w‖ ^ 2 - ‖zStar‖ ^ 2) - μ * ⟪zStar, w - zStar⟫_ℝ =
        (μ / 2) * ‖zStar - w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_comm w zStar, real_inner_self_eq_norm_sq]
    ring
  have hlin_neg : ψ' (w - zStar) = -ψ' (zStar - w) := by
    rw [← neg_sub zStar w, map_neg]
  linarith

/-- Directional variational inequality for constrained minimization of $\varphi(z) + \langle
\lambda, z \rangle + \frac{a}{2}\|z - c_1\|^2 + \frac{b}{2}\|z - c_2\|^2$ when $\varphi$ is
$\mu$-strongly convex on $\mathcal{C}$. -/
theorem oadm_strongConvexOn_isMinOn_variational_le {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ a b : ℝ} {zStar lam c₁ c₂ : EuclideanSpace ℝ (Fin d)}
    (hφ_sc : StrongConvexOn C μ φ) (hzStar : zStar ∈ C)
    (hMin : ∀ w ∈ C,
      φ zStar + ⟪lam, zStar⟫_ℝ + (a / 2) * ‖zStar - c₁‖ ^ 2 + (b / 2) * ‖zStar - c₂‖ ^ 2 ≤
        φ w + ⟪lam, w⟫_ℝ + (a / 2) * ‖w - c₁‖ ^ 2 + (b / 2) * ‖w - c₂‖ ^ 2)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ C) :
    φ zStar - φ w +
        ⟪lam + a • (zStar - c₁) + b • (zStar - c₂), zStar - w⟫_ℝ ≤
      -(μ / 2) * ‖zStar - w‖ ^ 2 := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ ⟪lam, z⟫_ℝ + (a / 2) * ‖z - c₁‖ ^ 2 + (b / 2) * ‖z - c₂‖ ^ 2
  let ψ' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    innerSL ℝ lam + a • innerSL ℝ (zStar - c₁) + b • innerSL ℝ (zStar - c₂)
  have hψ_deriv : HasFDerivAt ψ ψ' zStar := by
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪lam, z⟫_ℝ)
        (innerSL ℝ lam) zStar :=
      (innerSL ℝ lam).hasFDerivAt
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (a / 2) * ‖z - c₁‖ ^ 2)
        (a • innerSL ℝ (zStar - c₁)) zStar := by
      have hn := (TauCeti.hasFDerivAt_norm_sq_sub c₁ zStar).const_mul (a / 2)
      rw [show (a / 2) • ((2 : ℕ) • innerSL ℝ (zStar - c₁)) = a • innerSL ℝ (zStar - c₁) from by
        ext u; simp [smul_apply, nsmul_eq_mul, smul_eq_mul]; ring] at hn
      exact hn
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (b / 2) * ‖z - c₂‖ ^ 2)
        (b • innerSL ℝ (zStar - c₂)) zStar := by
      have hn := (TauCeti.hasFDerivAt_norm_sq_sub c₂ zStar).const_mul (b / 2)
      rw [show (b / 2) • ((2 : ℕ) • innerSL ℝ (zStar - c₂)) = b • innerSL ℝ (zStar - c₂) from by
        ext u; simp [smul_apply, nsmul_eq_mul, smul_eq_mul]; ring] at hn
      exact hn
    exact (h0.add h1).add h2
  have hMin' : ∀ z ∈ C, φ zStar + ψ zStar ≤ φ z + ψ z := by
    intro z hz
    dsimp [ψ]
    linarith [hMin z hz]
  have hvar := directional_variational_of_isMinOn hφ_sc hzStar hψ_deriv hMin' hw
  have hval : ψ' (zStar - w) = ⟪lam + a • (zStar - c₁) + b • (zStar - c₂), zStar - w⟫_ℝ := by
    simp [ψ', add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left,
      inner_sub_left, real_inner_smul_left]
  rwa [hval] at hvar


end Papers.arxiv_2106_10759
