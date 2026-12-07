/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22053.FunctionNorms
public import Papers.arxiv_2512_22053.VariationalOperator

import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Operator $L^1$-Induced Norms $\|\Psi_{\tau, \theta}\|_i$ and $\|\mathcal{D}\|_{i, \tau, \theta}$

Operator norms induced by `Papers.arxiv_2512_22053.l1NormOn τ θ` on $C([\tau, \theta],
\mathbb{R}^l)$ for the variational integral operator $\Psi_{\tau, \theta}$ (`psiOp`) and
pointwise multiplication by the parameter Jacobian $\mathcal{D}(s)$ (`dmat`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_22053.psiL1Norm`, `Papers.arxiv_2512_22053.psiL1Norm_def`,
  `Papers.arxiv_2512_22053.psiL1Norm_le_supNormOn`,
  `Papers.arxiv_2512_22053.psiL1Norm_nonneg`,
  `Papers.arxiv_2512_22053.norm_psiOp_le_psiL1Norm_mul`,
  `Papers.arxiv_2512_22053.psiL1Norm_pos`.
* `Papers.arxiv_2512_22053.dmatL1Norm`, `Papers.arxiv_2512_22053.dmatL1Norm_def`,
  `Papers.arxiv_2512_22053.dmatL1Norm_le_supNormOn`,
  `Papers.arxiv_2512_22053.dmatL1Norm_nonneg`,
  `Papers.arxiv_2512_22053.l1NormOn_dmat_le_dmatL1Norm_mul`,
  `Papers.arxiv_2512_22053.dmatL1Norm_pos`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 255–266: $L^1$-induced operator norms $\|\Psi_{\tau,\theta}\|_i$ and
    $\|\mathcal{D}\|_{i,\tau,\theta}$, operator-norm inequalities, supremum upper bounds, and
    strict positivity on nondegenerate intervals when $\mathcal{D}(s)$ has trivial kernel.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_22053

/-! ## Operator Norms $\|\Psi_{\tau, \theta}\|_i$ and $\|\mathcal{D}\|_{i, \tau, \theta}$ -/

section OperatorL1NormsDefs

variable {n l : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ : ℝ → EuclideanSpace ℝ (Fin l)) (τ θ : ℝ)

/-- Operator norm $\|\Psi_{\tau, \theta}\|_i$ of $\Psi_{\tau, \theta}$ with respect to
`Papers.arxiv_2512_22053.l1NormOn τ θ` on $C([\tau, \theta], \mathbb{R}^l)$. -/
@[nolint defsWithUnderscore]
noncomputable def psiL1Norm : ℝ := sSup ((fun q ↦ ‖psiOp f D x₀ T p₀ τ θ q‖) ''
  {q | ContinuousOn q (Set.Icc τ θ) ∧ l1NormOn τ θ q ≤ 1})

/-- Definitional unfolding of `Papers.arxiv_2512_22053.psiL1Norm`. -/
theorem psiL1Norm_def : psiL1Norm f D x₀ T p₀ τ θ = sSup ((fun q ↦ ‖psiOp f D x₀ T p₀ τ θ q‖) ''
    {q | ContinuousOn q (Set.Icc τ θ) ∧ l1NormOn τ θ q ≤ 1}) := by rfl

/-- Operator norm $\|\mathcal{D}\|_{i, \tau, \theta}$ of multiplication by $\mathcal{D}(t)$
with respect to `Papers.arxiv_2512_22053.l1NormOn τ θ`. -/
@[nolint defsWithUnderscore]
noncomputable def dmatL1Norm : ℝ :=
  sSup ((fun q ↦ l1NormOn τ θ (fun s ↦ (dmat f D x₀ T p₀ s).toEuclideanLin (q s))) ''
    {q | ContinuousOn q (Set.Icc τ θ) ∧ l1NormOn τ θ q ≤ 1})

/-- Definitional unfolding of `Papers.arxiv_2512_22053.dmatL1Norm`. -/
theorem dmatL1Norm_def : dmatL1Norm f D x₀ T p₀ τ θ =
    sSup ((fun q ↦ l1NormOn τ θ (fun s ↦ (dmat f D x₀ T p₀ s).toEuclideanLin (q s))) ''
      {q | ContinuousOn q (Set.Icc τ θ) ∧ l1NormOn τ θ q ≤ 1}) := by rfl

end OperatorL1NormsDefs

section OperatorL1NormsAPI

variable {n l : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}

private lemma toEuclideanLin_mul_apply {m k r : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

section L2OpBounds

open scoped Matrix.Norms.L2Operator

private lemma l2Op_continuousOn_of_entry_continuousOn {m k : ℕ} {S : Set ℝ}
    {M : ℝ → Matrix (Fin m) (Fin k) ℝ} (hM : ∀ i j, ContinuousOn (fun s ↦ M s i j) S) :
    ContinuousOn M S := by
  intro s₀ hs₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  let C := Real.sqrt m * Real.sqrt k + 1; let δ' := ε / (2 * C)
  have hδ' : 0 < δ' := by positivity
  have hmem : ∀ p : Fin m × Fin k, ∀ᶠ s in 𝓝[S] s₀, ‖M s p.1 p.2 - M s₀ p.1 p.2‖ ≤ δ' :=
    fun ⟨i, j⟩ ↦ (Metric.tendsto_nhds.mp (hM i j s₀ hs₀) δ' hδ').mono fun _ hs ↦
      (Real.dist_eq _ _ ▸ hs).le
  filter_upwards [Filter.eventually_all.mpr hmem] with s hs
  rw [dist_eq_norm, Matrix.l2_opNorm_def]
  have hop :
      ‖(M s - M s₀).toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt m * δ' * Real.sqrt k :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      rw [LinearMap.coe_toContinuousLinearMap']; simpa [Fintype.card_fin] using
        Matrix.norm_toEuclideanLin_le_of_entry_le (A := M s - M s₀) (fun i j ↦ hs (i, j)) x
  have hfrac : (Real.sqrt m * Real.sqrt k) / (2 * C) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [show 0 ≤ Real.sqrt m * Real.sqrt k by positivity]
  exact hop.trans_lt (by rw [show Real.sqrt m * δ' * Real.sqrt k =
    (Real.sqrt m * Real.sqrt k) / (2 * C) * ε from by simp only [δ']; ring]; nlinarith)

private lemma continuousOn_dmat_l2Op {τ θ : ℝ} (hτ : 0 ≤ τ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) : ContinuousOn (dmat f D x₀ T p₀) (Set.Icc τ θ) :=
  l2Op_continuousOn_of_entry_continuousOn fun i j ↦ continuousOn_pi.mp (continuousOn_pi.mp
    ((continuousOn_dmat hf hp₀ hx₀).mono (Set.Icc_subset_Icc hτ hθ)) i) j

private lemma continuousOn_fundInv_mul_dmat_l2Op {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ ≤ θ)
    (hθ : θ ≤ T) (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ContinuousOn (fun s ↦ (fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * dmat f D x₀ T p₀ s)
      (Set.Icc τ θ) := by
  refine l2Op_continuousOn_of_entry_continuousOn fun i j ↦ ?_
  have hYinv := continuousOn_fundamentalMatrix_inv (τ := τ) (S := Set.Icc τ θ)
    (hτ.trans (hτθ.trans hθ)) hf hp₀ hx₀
  have hdmat := (continuousOn_dmat hf hp₀ hx₀).mono (Set.Icc_subset_Icc hτ hθ)
  have heq : (fun s ↦ ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * dmat f D x₀ T p₀ s) i j) =
      fun s ↦ ∑ k : Fin n,
        (fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ i k * dmat f D x₀ T p₀ s k j := by
    ext s; simp [Matrix.mul_apply]
  rw [heq]; exact continuousOn_sum_finset Finset.univ fun k _ ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hYinv i) k).mul
      (continuousOn_pi.mp (continuousOn_pi.mp hdmat k) j)

private lemma psiOp_le_supNormOn_bound {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ∀ y ∈ (fun q ↦ ‖psiOp f D x₀ T p₀ τ θ q‖) ''
        {q | ContinuousOn q (Set.Icc τ θ) ∧ l1NormOn τ θ q ≤ 1},
      y ≤ supNormOn τ θ (fun s ↦ (fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * dmat f D x₀ T p₀ s) := by
  rintro _ ⟨q, ⟨hq, hq1⟩, rfl⟩
  have hint_cont := continuousOn_psiOp_integrand hτ hτθ hθ hf hp₀ hx₀ hq
  have hM_cont := continuousOn_fundInv_mul_dmat_l2Op hτ hτθ hθ hf hp₀ hx₀
  set M := supNormOn τ θ (fun s ↦ (fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * dmat f D x₀ T p₀ s)
  have hnorm_le : ∀ s ∈ Set.Icc τ θ, ‖((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin
      ((dmat f D x₀ T p₀ s).toEuclideanLin (q s))‖ ≤ M * ‖q s‖ := fun s hs ↦ by
    rw [← toEuclideanLin_mul_apply]
    have hop : ‖((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * dmat f D x₀ T p₀ s).toEuclideanLin
        (q s)‖ ≤ ‖(fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * dmat f D x₀ T p₀ s‖ * ‖q s‖ := by
      simpa [Matrix.toLpLin_apply] using
        ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * dmat f D x₀ T p₀ s).l2_opNorm_mulVec (q s)
    exact hop.trans (mul_le_mul_of_nonneg_right (norm_le_supNormOn hs hM_cont) (norm_nonneg _))
  dsimp only; rw [psiOp_def]
  exact ((intervalIntegral.norm_integral_le_integral_norm hτθ).trans <|
    (intervalIntegral.integral_mono_on hτθ (hint_cont.norm.intervalIntegrable_of_Icc hτθ)
      ((hq.norm.const_mul M).intervalIntegrable_of_Icc hτθ) hnorm_le).trans_eq
      (by rw [l1NormOn_def, intervalIntegral.integral_const_mul])).trans
    (mul_le_of_le_one_right (supNormOn_nonneg hτθ _) hq1)

private lemma dmat_le_supNormOn_bound {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ∀ y ∈ (fun q ↦ l1NormOn τ θ (fun s ↦ (dmat f D x₀ T p₀ s).toEuclideanLin (q s))) ''
        {q | ContinuousOn q (Set.Icc τ θ) ∧ l1NormOn τ θ q ≤ 1},
      y ≤ supNormOn τ θ (dmat f D x₀ T p₀) := by
  rintro _ ⟨q, ⟨hq, hq1⟩, rfl⟩
  have hDq_cont := continuousOn_matrix_toEuclideanLin_apply
    ((continuousOn_dmat hf hp₀ hx₀).mono (Set.Icc_subset_Icc hτ hθ)) hq
  have hM_cont := continuousOn_dmat_l2Op hτ hθ hf hp₀ hx₀
  set M := supNormOn τ θ (dmat f D x₀ T p₀)
  have hnorm_le : ∀ s ∈ Set.Icc τ θ, ‖(dmat f D x₀ T p₀ s).toEuclideanLin (q s)‖ ≤
      M * ‖q s‖ := fun s hs ↦ by
    have hop : ‖(dmat f D x₀ T p₀ s).toEuclideanLin (q s)‖ ≤ ‖dmat f D x₀ T p₀ s‖ * ‖q s‖ := by
      simpa [Matrix.toLpLin_apply] using (dmat f D x₀ T p₀ s).l2_opNorm_mulVec (q s)
    exact hop.trans (mul_le_mul_of_nonneg_right (norm_le_supNormOn hs hM_cont) (norm_nonneg _))
  dsimp only; rw [l1NormOn_def]
  exact ((intervalIntegral.integral_mono_on hτθ (hDq_cont.norm.intervalIntegrable_of_Icc hτθ)
      ((hq.norm.const_mul M).intervalIntegrable_of_Icc hτθ) hnorm_le).trans_eq
      (by rw [l1NormOn_def, intervalIntegral.integral_const_mul])).trans
    (mul_le_of_le_one_right (supNormOn_nonneg hτθ _) hq1)

/-- Supremum upper bound
$\|\Psi_{\tau, \theta}\|_i \le \sup_{s \in [\tau, \theta]} \|Y_\tau(s)^{-1} \mathcal{D}(s)\|$
with respect to the Euclidean $\ell^2$ operator norm. -/
theorem psiL1Norm_le_supNormOn {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) : psiL1Norm f D x₀ T p₀ τ θ ≤
      supNormOn τ θ (fun s ↦ (fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * dmat f D x₀ T p₀ s) := by
  rw [psiL1Norm_def]
  exact csSup_le ⟨0, 0, ⟨continuousOn_const, by simp [l1NormOn_def]⟩, by simp⟩
    (psiOp_le_supNormOn_bound hτ hτθ hθ hf hp₀ hx₀)

/-- Supremum upper bound
$\|\mathcal{D}\|_{i, \tau, \theta} \le \sup_{s \in [\tau, \theta]} \|\mathcal{D}(s)\|$
with respect to the Euclidean $\ell^2$ operator norm. -/
theorem dmatL1Norm_le_supNormOn {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    dmatL1Norm f D x₀ T p₀ τ θ ≤ supNormOn τ θ (dmat f D x₀ T p₀) := by
  rw [dmatL1Norm_def]
  exact csSup_le ⟨0, 0, ⟨continuousOn_const, by simp [l1NormOn_def]⟩, by simp [l1NormOn_def]⟩
    (dmat_le_supNormOn_bound hτ hτθ hθ hf hp₀ hx₀)

private lemma homogeneous_bound_le_sSup_mul_l1NormOn {τ θ : ℝ} (hτθ : τ ≤ θ)
    (N : (ℝ → EuclideanSpace ℝ (Fin l)) → ℝ)
    (hN_smul : ∀ (c : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin l)), N (c • q) = |c| * N q)
    (hN_zero : ∀ q, ContinuousOn q (Set.Icc τ θ) → l1NormOn τ θ q = 0 → N q = 0)
    (hbdd : BddAbove (N '' {q | ContinuousOn q (Set.Icc τ θ) ∧ l1NormOn τ θ q ≤ 1}))
    {q : ℝ → EuclideanSpace ℝ (Fin l)} (hq : ContinuousOn q (Set.Icc τ θ)) :
    N q ≤ sSup (N '' {q | ContinuousOn q (Set.Icc τ θ) ∧ l1NormOn τ θ q ≤ 1}) *
      l1NormOn τ θ q := by
  rcases (l1NormOn_nonneg hτθ q).eq_or_lt with hL0 | hLpos
  · rw [hN_zero q hq hL0.symm, ← hL0, mul_zero]
  · let c : ℝ := (l1NormOn τ θ q)⁻¹; have hc_pos : 0 < c := inv_pos.mpr hLpos
    have hle :
        N (c • q) ≤ sSup (N '' {q | ContinuousOn q (Set.Icc τ θ) ∧ l1NormOn τ θ q ≤ 1}) :=
      le_csSup hbdd ⟨c • q, ⟨continuousOn_const.smul hq, by
        rw [l1NormOn_smul, abs_of_pos hc_pos, inv_mul_cancel₀ hLpos.ne']⟩, rfl⟩
    rw [hN_smul, abs_of_pos hc_pos] at hle
    exact ((inv_mul_le_iff₀ hLpos).mp hle).trans_eq (mul_comm _ _)

/-- Nonnegativity of `Papers.arxiv_2512_22053.psiL1Norm`. -/
theorem psiL1Norm_nonneg {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) : 0 ≤ psiL1Norm f D x₀ T p₀ τ θ := by
  rw [psiL1Norm_def]
  exact le_csSup ⟨_, psiOp_le_supNormOn_bound hτ hτθ hθ hf hp₀ hx₀⟩
    ⟨0, ⟨continuousOn_const, by simp [l1NormOn_def]⟩, by simp⟩

/-- Nonnegativity of `Papers.arxiv_2512_22053.dmatL1Norm`. -/
theorem dmatL1Norm_nonneg {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) : 0 ≤ dmatL1Norm f D x₀ T p₀ τ θ := by
  rw [dmatL1Norm_def]
  exact le_csSup ⟨_, dmat_le_supNormOn_bound hτ hτθ hθ hf hp₀ hx₀⟩
    ⟨0, ⟨continuousOn_const, by simp [l1NormOn_def]⟩, by simp [l1NormOn_def]⟩

/-- Operator-norm bound
$|\Psi_{\tau, \theta}(q)| \le \|\Psi_{\tau, \theta}\|_i \|q\|_{i, \tau, \theta}$
for `q` continuous on `[τ, θ]`. -/
theorem norm_psiOp_le_psiL1Norm_mul {τ θ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hq : ContinuousOn q (Set.Icc τ θ)) :
    ‖psiOp f D x₀ T p₀ τ θ q‖ ≤ psiL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q := by
  rw [psiL1Norm_def]
  refine homogeneous_bound_le_sSup_mul_l1NormOn hτθ _
    (fun c r ↦ by rw [psiOp_smul, norm_smul, Real.norm_eq_abs]) (fun r hr hr0 ↦ ?_)
    ⟨_, psiOp_le_supNormOn_bound hτ hτθ hθ hf hp₀ hx₀⟩ hq
  rcases hτθ.eq_or_lt with rfl | hlt
  · simp [psiOp_def]
  · have hr_zero := (l1NormOn_eq_zero_iff hlt hr).mp hr0
    have hint0 : psiOp f D x₀ T p₀ τ θ r = 0 := by
      rw [psiOp_def,
        ← intervalIntegral.integral_zero (a := τ) (b := θ) (μ := MeasureTheory.volume)]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hτθ] at hs; simp [hr_zero s hs]
    rw [hint0, norm_zero]

/-- Operator-norm bound
$\|\mathcal{D} q\|_{i, \tau, \theta} \le \|\mathcal{D}\|_{i, \tau, \theta} \|q\|_{i, \tau, \theta}$
for `q` continuous on `[τ, θ]`. -/
theorem l1NormOn_dmat_le_dmatL1Norm_mul {τ θ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hq : ContinuousOn q (Set.Icc τ θ)) :
    l1NormOn τ θ (fun s ↦ (dmat f D x₀ T p₀ s).toEuclideanLin (q s)) ≤
      dmatL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q := by
  rw [dmatL1Norm_def]
  refine homogeneous_bound_le_sSup_mul_l1NormOn hτθ _ (fun c r ↦ by
      have heq : (fun s ↦ (dmat f D x₀ T p₀ s).toEuclideanLin ((c • r) s)) =
          c • (fun s ↦ (dmat f D x₀ T p₀ s).toEuclideanLin (r s)) := by ext s i; simp
      rw [heq, l1NormOn_smul])
    (fun r hr hr0 ↦ ?_) ⟨_, dmat_le_supNormOn_bound hτ hτθ hθ hf hp₀ hx₀⟩ hq
  rcases hτθ.eq_or_lt with rfl | hlt
  · simp
  · have hr_zero := (l1NormOn_eq_zero_iff hlt hr).mp hr0
    rw [l1NormOn_def,
      ← intervalIntegral.integral_zero (a := τ) (b := θ) (μ := MeasureTheory.volume)]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hτθ] at hs; simp [hr_zero s hs]

end L2OpBounds

private lemma exists_unit_l1Norm_bump {τ θ s₀ δ : ℝ} (hτθ : τ < θ) (hδ : 0 < δ)
    (hsub : Set.Icc (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo τ θ)
    {v₀ : EuclideanSpace ℝ (Fin l)} (hv₀ : ‖v₀‖ = 1) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s, 0 ≤ φ s) ∧ 0 < φ s₀ ∧
      (∀ s ∉ Set.Icc (s₀ - δ) (s₀ + δ), φ s = 0) ∧ (∫ s in τ..θ, φ s = 1) ∧
      ContinuousOn (fun s ↦ φ s • v₀) (Set.Icc τ θ) ∧ l1NormOn τ θ (fun s ↦ φ s • v₀) = 1 := by
  let ψ₀ : ℝ → ℝ := fun s ↦ max 0 (δ - |s - s₀|)
  have hψ₀_cont : Continuous ψ₀ :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have hψ₀_zero : ∀ s ∉ Set.Icc (s₀ - δ) (s₀ + δ), ψ₀ s = 0 := fun s hs ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs; rcases hs with h1 | h2
    · exact max_eq_left (by rw [abs_of_neg (by linarith)]; linarith)
    · exact max_eq_left (by rw [abs_of_pos (by linarith)]; linarith)
  have hI₀_pos : 0 < ∫ s in τ..θ, ψ₀ s :=
    intervalIntegral.integral_pos hτθ hψ₀_cont.continuousOn (fun s _ ↦ le_max_left 0 _)
      ⟨s₀, Set.Ioo_subset_Icc_self (hsub ⟨by linarith, by linarith⟩), by simp [ψ₀, hδ]⟩
  let I₀ := ∫ s in τ..θ, ψ₀ s; let φ := fun s ↦ I₀⁻¹ * ψ₀ s
  refine ⟨φ, continuous_const.mul hψ₀_cont, fun s ↦ mul_nonneg (inv_nonneg.mpr hI₀_pos.le)
    (le_max_left 0 _), by simpa [φ, ψ₀, hδ.le] using mul_pos (inv_pos.mpr hI₀_pos) hδ,
    fun s hs ↦ by simp [φ, hψ₀_zero s hs],
    by simp only [φ, intervalIntegral.integral_const_mul]; exact inv_mul_cancel₀ hI₀_pos.ne',
    ((continuous_const.mul hψ₀_cont).smul continuous_const).continuousOn, ?_⟩
  rw [l1NormOn_def, show (fun s ↦ ‖φ s • v₀‖) = φ from by
    ext s; rw [norm_smul, hv₀, mul_one, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hI₀_pos.le) (le_max_left 0 _))]]
  simp only [φ, intervalIntegral.integral_const_mul]; exact inv_mul_cancel₀ hI₀_pos.ne'

private lemma dmat_single_ne_zero_of_ker {τ θ : ℝ} (hl : 0 < l)
    (hker : ∀ s ∈ Set.Ioo τ θ, LinearMap.ker (dmat f D x₀ T p₀ s).toEuclideanLin = ⊥)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo τ θ) :
    (dmat f D x₀ T p₀ s₀).toEuclideanLin
      (EuclideanSpace.single (⟨0, hl⟩ : Fin l) (1 : ℝ)) ≠ 0 := by
  intro h0; have hv_mem := LinearMap.mem_ker.mpr h0
  rw [hker s₀ hs₀, Submodule.mem_bot] at hv_mem
  have hv₀ : ‖EuclideanSpace.single (⟨0, hl⟩ : Fin l) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  rw [hv_mem, norm_zero] at hv₀; exact zero_ne_one hv₀

/-- Strict positivity of `Papers.arxiv_2512_22053.psiL1Norm` when `τ < θ`, `0 < l`, and
$\mathcal{D}(s)$ has trivial kernel on `(τ, θ)`. -/
theorem psiL1Norm_pos {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ < θ) (hθ : θ ≤ T) (hl : 0 < l)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hker : ∀ s ∈ Set.Ioo τ θ, LinearMap.ker (dmat f D x₀ T p₀ s).toEuclideanLin = ⊥) :
    0 < psiL1Norm f D x₀ T p₀ τ θ := by
  have hT : 0 ≤ T := hτ.trans (hτθ.le.trans hθ)
  let s₀ := (τ + θ) / 2
  have hs₀ : s₀ ∈ Set.Ioo τ θ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  let v₀ : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single (⟨0, hl⟩ : Fin l) (1 : ℝ)
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
  let g := fun s ↦ ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin
    ((dmat f D x₀ T p₀ s).toEuclideanLin v₀)
  have hg_cont : ContinuousOn g (Set.Icc τ θ) :=
    continuousOn_matrix_toEuclideanLin_apply (continuousOn_fundamentalMatrix_inv hT hf hp₀ hx₀)
      (continuousOn_matrix_toEuclideanLin_apply
        ((continuousOn_dmat hf hp₀ hx₀).mono (Set.Icc_subset_Icc hτ hθ)) continuousOn_const)
  let w₀ := g s₀
  have hw₀ : w₀ ≠ 0 := fun h0 ↦ by
    have hmul := congrArg (fundamentalMatrix f D x₀ T p₀ τ s₀).toEuclideanLin h0
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fundamentalMatrix hT hf hp₀ hx₀ τ s₀)),
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply,
      map_zero] at hmul
    exact dmat_single_ne_zero_of_ker hl hker hs₀ hmul
  have hinner_eq : (fun s ↦ ⟪g s, w₀⟫_ℝ) = fun s ↦ innerSL ℝ w₀ (g s) := by
    ext s; simp [real_inner_comm]
  have hinner_cont : ContinuousAt (fun s ↦ ⟪g s, w₀⟫_ℝ) s₀ := by
    rw [hinner_eq]; exact (innerSL ℝ w₀).continuous.continuousAt.comp
      (hg_cont.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2))
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  have hinner_s₀ : ‖w₀‖ ^ 2 / 2 < ⟪g s₀, w₀⟫_ℝ := by
    rw [show g s₀ = w₀ from rfl, real_inner_self_eq_norm_sq]; nlinarith
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hs₀)
    ((hinner_cont.eventually (lt_mem_nhds hinner_s₀)).mono fun _ h ↦ h.le))
  let δ := r / 2
  have hsub_Ioo : Set.Icc (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo τ θ := fun s hs ↦
    (hr_sub (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, show δ = r / 2 from rfl]))).1
  obtain ⟨φ, hφ_cont, hφ_nn, _, hφ_zero, hφ_int, hq_cont, hq_l1⟩ :=
    exists_unit_l1Norm_bump hτθ (half_pos hr) hsub_Ioo hv₀
  let q := fun s ↦ φ s • v₀
  have hinner_comm : ⟪psiOp f D x₀ T p₀ τ θ q, w₀⟫_ℝ = ∫ s in τ..θ, φ s * ⟪g s, w₀⟫_ℝ := by
    rw [show psiOp f D x₀ T p₀ τ θ q = ∫ s in τ..θ, φ s • g s from by
      rw [psiOp_def]; exact intervalIntegral.integral_congr fun s _ ↦ by simp [q, g, map_smul],
      real_inner_comm]
    have hc := (innerSL ℝ w₀).intervalIntegral_comp_comm
      ((hφ_cont.continuousOn.smul hg_cont).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) hτθ.le)
    refine hc.symm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_); simp [real_inner_comm]
  have hlow : ‖w₀‖ ^ 2 / 2 ≤ ⟪psiOp f D x₀ T p₀ τ θ q, w₀⟫_ℝ := by
    rw [hinner_comm]
    have hginner_cont : ContinuousOn (fun s ↦ ⟪g s, w₀⟫_ℝ) (Set.Icc τ θ) := by
      rw [hinner_eq]; exact (innerSL ℝ w₀).continuous.comp_continuousOn hg_cont
    calc ‖w₀‖ ^ 2 / 2 = (∫ s in τ..θ, φ s) * (‖w₀‖ ^ 2 / 2) := by rw [hφ_int, one_mul]
      _ = ∫ s in τ..θ, φ s * (‖w₀‖ ^ 2 / 2) := by rw [intervalIntegral.integral_mul_const]
      _ ≤ ∫ s in τ..θ, φ s * ⟪g s, w₀⟫_ℝ := intervalIntegral.integral_mono_on hτθ.le
          ((hφ_cont.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc hτθ.le)
          ((hφ_cont.continuousOn.mul hginner_cont).intervalIntegrable_of_Icc hτθ.le)
          fun s _ ↦ by
            by_cases hs_in : s ∈ Set.Icc (s₀ - δ) (s₀ + δ)
            · exact mul_le_mul_of_nonneg_left (hr_sub (Metric.mem_ball.mpr (by
                rw [Real.dist_eq, abs_lt]
                constructor <;> linarith [hs_in.1, hs_in.2, show δ = r / 2 from rfl]))).2
                (hφ_nn s)
            · simp [hφ_zero s hs_in]
  exact (pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) (hlow.trans (real_inner_le_norm _ _)))
    (norm_nonneg _)).trans_le (le_csSup ⟨_, psiOp_le_supNormOn_bound hτ hτθ.le hθ hf hp₀ hx₀⟩
    ⟨q, ⟨hq_cont, hq_l1.le⟩, rfl⟩)

/-- Strict positivity of `Papers.arxiv_2512_22053.dmatL1Norm` when `τ < θ`, `0 < l`, and
$\mathcal{D}(s)$ has trivial kernel on `(τ, θ)`. -/
theorem dmatL1Norm_pos {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ < θ) (hθ : θ ≤ T) (hl : 0 < l)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hker : ∀ s ∈ Set.Ioo τ θ, LinearMap.ker (dmat f D x₀ T p₀ s).toEuclideanLin = ⊥) :
    0 < dmatL1Norm f D x₀ T p₀ τ θ := by
  let s₀ := (τ + θ) / 2; let δ := (θ - τ) / 4
  have hs₀ : s₀ ∈ Set.Ioo τ θ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hsub_Ioo : Set.Icc (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo τ θ := fun s hs ↦
    ⟨by dsimp [s₀, δ] at hs; linarith [hs.1], by dsimp [s₀, δ] at hs; linarith [hs.2]⟩
  let v₀ : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single (⟨0, hl⟩ : Fin l) (1 : ℝ)
  obtain ⟨φ, _, hφ_nn, hφ_s₀, _, _, hq_cont, hq_l1⟩ :=
    exists_unit_l1Norm_bump (v₀ := v₀) hτθ (by dsimp [δ]; linarith) hsub_Ioo
      (by simp [v₀, PiLp.norm_single])
  let q := fun s ↦ φ s • v₀
  have hl1_pos : 0 < l1NormOn τ θ (fun s ↦ (dmat f D x₀ T p₀ s).toEuclideanLin (q s)) := by
    rw [l1NormOn_def]
    refine intervalIntegral.integral_pos hτθ (continuousOn_matrix_toEuclideanLin_apply
        ((continuousOn_dmat hf hp₀ hx₀).mono (Set.Icc_subset_Icc hτ hθ)) hq_cont).norm
      (fun _ _ ↦ norm_nonneg _) ⟨s₀, Set.Ioo_subset_Icc_self hs₀, ?_⟩
    change 0 < ‖(dmat f D x₀ T p₀ s₀).toEuclideanLin (φ s₀ • v₀)‖
    rw [map_smul, norm_smul, Real.norm_of_nonneg (hφ_nn s₀)]
    exact mul_pos hφ_s₀ (norm_pos_iff.mpr (dmat_single_ne_zero_of_ker hl hker hs₀))
  exact hl1_pos.trans_le (le_csSup ⟨_, dmat_le_supNormOn_bound hτ hτθ.le hθ hf hp₀ hx₀⟩
    ⟨q, ⟨hq_cont, hq_l1.le⟩, rfl⟩)

end OperatorL1NormsAPI

end Papers.arxiv_2512_22053
