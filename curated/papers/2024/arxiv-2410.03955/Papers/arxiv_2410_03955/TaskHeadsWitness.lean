module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03955.TaskHeads

/-!
# Strict-Increase and Exact-Attainment Witnesses for Low-Rank Task Heads

This module constructs concrete, non-degenerate strict-increase and exact-attainment witnesses at
initialization $U_k = 0$ ($U_k V_k^\top = 0$) for Lemma 4 and the
expanded quadratic penalty Polyak--Łojasiewicz inequality of `arXiv:2410.03955v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.exists_strict_minGramEigenvalue_increase_at_zero_u`: concrete
  $m = 2$, $d_2 = 2$, $d_1 = 1$, $r = 1$ witness where the base Jacobian Gram matrix is singular
  ($\lambda_{\min} = 0$) while the expanded Jacobian Gram matrix satisfies $\lambda_{\min} = 1 > 0$.
* `Papers.arxiv_2410_03955.exists_strict_pl_constant_increase_at_zero_u`: concrete infeasible
  witness at $U_k = 0$ with $H(\hat{w}) = \beta / 2 > 0$, exact Fréchet differentiability of the
  expanded penalty, and strictly positive PL constant $\beta / 2$ despite $\lambda_{\min}(G(w)) =
  0$.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * `\label{thm:regularity}` and $U_k = 0$ Remark (lines 906--919, 1495--1559):
    `exists_strict_minGramEigenvalue_increase_at_zero_u`,
    `exists_strict_pl_constant_increase_at_zero_u`.
-/

public section

namespace Papers.arxiv_2410_03955

open Real
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 5. Strict-Increase and Exact-Attainment Witness at `U_k = 0` -/

section StrictIncreaseWitness

private def witnessGradW :
    Fin 2 → BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ _ ↦ Matrix.of fun i _ ↦ if (i : Fin 2) = 0 then 1 else 0

private noncomputable def witnessGradU :
    Fin 2 → BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ ↦ EuclideanSpace.single 0 1

private def witnessConstraint :
    Fin 2 → BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) → ℝ :=
  fun _ w ↦ w.ofLp.1 0 0 + w.ofLp.2.ofLp 0

private lemma hasFDerivAt_witnessConstraint (k : Fin 2)
    (w : BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1))) :
    HasFDerivAt (witnessConstraint k)
      (baseHeadDualCLM (baseConstraintGrad witnessGradW witnessGradU k w)) w := by
  refine (hasFDerivAt_iff_isLittleO_nhds_zero (f := witnessConstraint k)
    (f' := baseHeadDualCLM (baseConstraintGrad witnessGradW witnessGradU k w)) (x := w)).mpr ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlin : ∀ δ : BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)),
      witnessConstraint k (w + δ) - witnessConstraint k w -
        (baseHeadDualCLM (baseConstraintGrad witnessGradW witnessGradU k w)) δ = 0 := fun δ ↦ by
    simp only [witnessConstraint, baseHeadDualCLM_apply, baseConstraintGrad_apply]
    rw [WithLp.prod_inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
    simp only [mkBaseHead_fst, mkBaseHead_snd, witnessGradW, witnessGradU, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.of_apply, Fin.isValue, h10, ↓reduceIte, one_mul, zero_mul,
      add_zero, PiLp.single_apply, RCLike.inner_apply, conj_trivial, mul_one]
    change (w.ofLp.1 0 0 + δ.ofLp.1 0 0 + (w.ofLp.2.ofLp 0 + δ.ofLp.2.ofLp 0)) -
        (w.ofLp.1 0 0 + w.ofLp.2.ofLp 0) - (δ.ofLp.1 0 0 + δ.ofLp.2.ofLp 0) = 0
    ring
  refine (Asymptotics.isLittleO_zero (fun δ : BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) ↦ δ)
    (nhds 0)).congr' (Filter.Eventually.of_forall fun δ ↦ (hlin δ).symm) Filter.EventuallyEq.rfl

private lemma witness_base_minGramEigenvalue_eq_zero (W : Matrix (Fin 2) (Fin 1) ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    minGramEigenvalue (by decide : 0 < 2) (baseConstraintGrad witnessGradW witnessGradU)
      (mkBaseHead W u) = 0 := by
  have hnn := minGramEigenvalue_nonneg (by decide : 0 < 2)
    (baseConstraintGrad witnessGradW witnessGradU) (mkBaseHead W u)
  let α : Fin 2 → ℝ := ![1, -1]
  have hdot : α ⬝ᵥ α = 2 := by simp [α, dotProduct, Fin.sum_univ_two]; norm_num
  have hlin : jacobianLinComb (baseConstraintGrad witnessGradW witnessGradU)
      (mkBaseHead W u) α = 0 := by
    simp [jacobianLinComb_apply, Fin.sum_univ_two, α, baseConstraintGrad_apply,
      witnessGradW, witnessGradU]
  have hle := minGramEigenvalue_mul_dotProduct_le_norm_jacobianLinComb_sq (by decide : 0 < 2)
    (baseConstraintGrad witnessGradW witnessGradU) (mkBaseHead W u) α
  rw [jacobianLinComb_baseHeadSpace_eq, hdot, hlin, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hle
  linarith

private lemma witness_norm_V_sq (W : Matrix (Fin 2) (Fin 1) ℝ) (u : EuclideanSpace ℝ (Fin 1))
    (k : Fin 2) :
    ‖witnessGradW k (mkBaseHead W u) * (Matrix.of fun _ _ ↦ (1 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ)‖
      ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [witnessGradW, Matrix.mul_apply]

private lemma witness_expanded_lamPlus_ge_one (W : Matrix (Fin 2) (Fin 1) ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    (1 : ℝ) ≤ minGramEigenvalue (by decide : 0 < 2)
        (baseConstraintGrad witnessGradW witnessGradU) (mkBaseHead W u) +
      (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖witnessGradW k (mkBaseHead W u) *
        (Matrix.of fun _ _ ↦ (1 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2) +
      Finset.univ.inf' Finset.univ_nonempty fun k ↦
        ‖(witnessGradW k (mkBaseHead W u))ᵀ * (0 : Matrix (Fin 2) (Fin 1) ℝ)‖ ^ 2 := by
  have hbase_nn := minGramEigenvalue_nonneg (by decide : 0 < 2)
    (baseConstraintGrad witnessGradW witnessGradU) (mkBaseHead W u)
  simpa [witness_norm_V_sq W u] using hbase_nn

/-- **Strict-increase and tightness witness at $U_k = 0$**: for $m = 2$, $d_2 = 2$, $d_1 = 1$,
$r = 1$, and backbone space `EuclideanSpace ℝ (Fin 1)`, there exist Fréchet-differentiable
constraints $h_0, h_1$ with identical nonzero gradients on the base space such that at
$U_k = 0$ and $V_k = [1]$ ($U_k V_k^\top = 0$), the base Jacobian Gram matrix is singular
($\lambda_{\min} = 0$) whereas the expanded Jacobian Gram matrix satisfies $\lambda_{\min} = 1 > 0$,
attaining the additive regularity lower bound with equality. -/
theorem exists_strict_minGramEigenvalue_increase_at_zero_u :
    ∃ (h : Fin 2 → BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) → ℝ)
      (gradW : Fin 2 → BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) → Matrix (Fin 2) (Fin 1) ℝ)
      (gradU : Fin 2 → BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
      (W : Matrix (Fin 2) (Fin 1) ℝ) (u : EuclideanSpace ℝ (Fin 1))
      (U : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ) (V : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ k w, HasFDerivAt (h k) (baseHeadDualCLM (baseConstraintGrad gradW gradU k w)) w) ∧
      (∀ k (wHat : ExpandedHeadSpace 2 2 1 1 (EuclideanSpace ℝ (Fin 1))),
        HasFDerivAt (expandedTaskConstraint h k)
          (expandedHeadDualCLM (expandedConstraintGrad gradW gradU k wHat)) wHat) ∧
      (∀ k, U k = 0) ∧
      (∀ k, U k * (V k)ᵀ = 0) ∧
      minGramEigenvalue (by decide : 0 < 2) (baseConstraintGrad gradW gradU)
        (mkBaseHead W u) = 0 ∧
      minGramEigenvalue (by decide : 0 < 2) (expandedConstraintGrad gradW gradU)
        (mkExpandedHead W u U V) = 1 := by
  let W : Matrix (Fin 2) (Fin 1) ℝ := 0
  let u : EuclideanSpace ℝ (Fin 1) := 0
  let U : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
  let V : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  refine ⟨witnessConstraint, witnessGradW, witnessGradU, W, u, U, V,
    hasFDerivAt_witnessConstraint,
    fun k wHat ↦ hasFDerivAt_expandedTaskConstraint k wHat
      (hasFDerivAt_witnessConstraint k (taskShiftedPoint k wHat)),
    fun _ ↦ rfl, fun _ ↦ by simp [U], witness_base_minGramEigenvalue_eq_zero W u, ?_⟩
  have hzero : ∀ k : Fin 2, U k * (V k)ᵀ = 0 := fun _ ↦ by simp [U]
  have hsum := minGramEigenvalue_add_inf_add_inf_le_expanded (by decide : 0 < 2)
    witnessGradW witnessGradU W u hzero
  dsimp only at hsum
  have hlo : 1 ≤ minGramEigenvalue (by decide : 0 < 2)
      (expandedConstraintGrad witnessGradW witnessGradU) (mkExpandedHead W u U V) :=
    (witness_expanded_lamPlus_ge_one W u).trans hsum
  let α : Fin 2 → ℝ := ![1, -1]
  have hdot : α ⬝ᵥ α = 2 := by simp [α, dotProduct, Fin.sum_univ_two]; norm_num
  have hbase_zero : jacobianLinComb (baseConstraintGrad witnessGradW witnessGradU)
      (mkBaseHead W u) α = 0 := by
    simp [jacobianLinComb_apply, Fin.sum_univ_two, α, baseConstraintGrad_apply,
      witnessGradW, witnessGradU]
  have hval : ‖jacobianLinComb (expandedConstraintGrad witnessGradW witnessGradU)
      (mkExpandedHead W u U V) α‖ ^ 2 = 2 := by
    rw [norm_jacobianLinComb_expandedConstraintGrad_sq witnessGradW witnessGradU W u hzero α,
      hbase_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    simp [Fin.sum_univ_two, α, V, witness_norm_V_sq W u, U]; norm_num
  have hup := minGramEigenvalue_mul_dotProduct_le_norm_jacobianLinComb_sq (by decide : 0 < 2)
    (expandedConstraintGrad witnessGradW witnessGradU) (mkExpandedHead W u U V) α
  rw [jacobianLinComb_expandedHeadSpace_eq, hdot, hval] at hup
  linarith

/-- Non-vacuous infeasible witness at $U_k = 0$ demonstrating strictly positive quadratic penalty
value $H(\hat{w}) = \beta / 2 > 0$, exact Fréchet differentiability of the expanded penalty, and
strictly positive expanded PL constant $\beta / 2$ despite singular base Gram matrix
($\lambda_{\min} = 0$). -/
theorem exists_strict_pl_constant_increase_at_zero_u {β : ℝ} (hβ : 0 < β) :
    ∃ (h : Fin 2 → BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) → ℝ)
      (gradW : Fin 2 → BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) → Matrix (Fin 2) (Fin 1) ℝ)
      (gradU : Fin 2 → BaseHeadSpace 2 1 (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
      (W : Matrix (Fin 2) (Fin 1) ℝ) (u : EuclideanSpace ℝ (Fin 1))
      (U : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ) (V : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      let wHat := mkExpandedHead W u U V
      (∀ k, U k = 0) ∧
      0 < quadPenaltyTerm β (expandedTaskConstraint h) wHat ∧
      HasFDerivAt (quadPenaltyTerm β (expandedTaskConstraint (r := 1) h))
        (expandedHeadDualCLM (quadPenaltyGrad β (expandedTaskConstraint (r := 1) h)
          (expandedConstraintGrad gradW gradU) wHat)) wHat ∧
      minGramEigenvalue (by decide : 0 < 2) (baseConstraintGrad gradW gradU)
        (mkBaseHead W u) = 0 ∧
      2 * ((1 : ℝ) * β / (2 : ℝ)) * quadPenaltyTerm β (expandedTaskConstraint h) wHat ≤
        ‖quadPenaltyGrad β (expandedTaskConstraint h)
          (expandedConstraintGrad gradW gradU) wHat‖ ^ 2 := by
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if (i : Fin 2) = 0 then 1 else 0
  let u : EuclideanSpace ℝ (Fin 1) := 0
  let U : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
  let V : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  have hzero : ∀ k : Fin 2, U k * (V k)ᵀ = 0 := fun _ ↦ by simp [U]
  refine ⟨witnessConstraint, witnessGradW, witnessGradU, W, u, U, V, fun _ ↦ rfl, ?_, ?_,
    witness_base_minGramEigenvalue_eq_zero W u, ?_⟩
  · have hval : ∀ k : Fin 2,
        expandedTaskConstraint (r := 1) witnessConstraint k (mkExpandedHead W u U V) = 1 := by
      intro k
      rw [expandedTaskConstraint_eq_of_mul_transpose_eq_zero witnessConstraint k W u (hzero k),
        witnessConstraint, mkBaseHead_fst, mkBaseHead_snd]
      simp [W, u]
    rw [quadPenaltyTerm_apply]; simp only [hval, Fin.sum_univ_two]; norm_num; positivity
  · exact hasFDerivAt_quadPenaltyTerm_expanded β (mkExpandedHead W u U V)
      (fun k ↦ hasFDerivAt_witnessConstraint k _)
  · have hpl := polyak_lojasiewicz_expanded_quadPenaltyTerm_add_inf (by decide : 0 < 2) hβ
      witnessConstraint witnessGradW witnessGradU W u hzero
    dsimp only at hpl
    have hcoef := witness_expanded_lamPlus_ge_one W u
    have hle : 2 * ((1 : ℝ) * β / (2 : ℝ)) *
        quadPenaltyTerm β (expandedTaskConstraint witnessConstraint) (mkExpandedHead W u U V) ≤
        2 * ((minGramEigenvalue (by decide : 0 < 2)
          (baseConstraintGrad witnessGradW witnessGradU) (mkBaseHead W u) +
          (Finset.univ.inf' Finset.univ_nonempty
            fun k ↦ ‖witnessGradW k (mkBaseHead W u) * V k‖ ^ 2) +
          Finset.univ.inf' Finset.univ_nonempty
            fun k ↦ ‖(witnessGradW k (mkBaseHead W u))ᵀ * U k‖ ^ 2) *
          β / (2 : ℝ)) *
        quadPenaltyTerm β (expandedTaskConstraint witnessConstraint) (mkExpandedHead W u U V) := by
      gcongr; exact quadPenaltyTerm_nonneg hβ.le _ _
    exact hle.trans hpl.2

end StrictIncreaseWitness

end Papers.arxiv_2410_03955
