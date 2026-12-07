module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Residual-based error bound for physics-informed neural networks",
   arXiv:2306.03786 (v1), https://arxiv.org/abs/2306.03786v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03786.LinearSystemODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2306_03786.Operators

/-!
# Counterexamples to Unamended System Norm Inequality in `arXiv:2306.03786v1`

This module formalizes explicit analytical counterexamples showing that the literal system norm
bound in `ms.tex:371` (`eq:system-norm-bound`) and `supplement.tex:306`—stating
$\|\boldsymbol{\eta}(t)\| \le
\mathrm{cond}(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|\,\mathbf{1}](t)\|$
for an arbitrary vector norm and its induced matrix norm—requires both coordinate domination
($\|x_i\| \le \|x\|$) and coordinatewise monotonicity
($(\forall i,\, \|x_i\| \le \|y_i\|) \implies \|x\| \le \|y\|$), confirming the necessity of both
hypotheses in `Papers.arxiv_2306_03786.system_norm_bound`:

1. `erratum6a_nonmonotone_norm_fails`: on `MaxDiffVec` with coordinate-dominating non-monotone
   norm $\|(x_0, x_1)\| = \max(|x_0|, |x_1|, 10\,|x_0 - x_1|)$, taking $A = \mathrm{diag}(0, 1)$,
   $P = I$ ($\mathrm{cond}(P) = 1$), $v = 0$, $r(t) = (1, 9/10)$, and
   $u(t) = (t, \frac{9}{10}(1 - e^{-t}))$ on $[0, 1]$ gives
   $\mathrm{cond}(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|\,\mathbf{1}](1)\| <
   \|\boldsymbol{\eta}(1)\|$.
2. `erratum6b_non_coord_dom_norm_fails`: on `WeightedL1Vec` with coordinatewise monotone norm
   $\|(x_0, x_1)\| = |x_0| + \frac{1}{100}|x_1|$ (violating coordinate domination), taking the
   $2 \times 2$ nilpotent Jordan block $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$,
   $P = I$ ($\mathrm{cond}(P) = 1$), $v = 0$, $r(t) = (0, 1)$, and $u(t) = (-t^2/2, t)$ on
   $[0, 10]$ gives $0.601 < 50.1 = \|\boldsymbol{\eta}(10)\|$.

## Main declarations

* `Papers.arxiv_2306_03786.MaxDiffVec`, `Papers.arxiv_2306_03786.maxDiffEquiv`,
  `Papers.arxiv_2306_03786.erratum6a_nonmonotone_norm_fails`.
* `Papers.arxiv_2306_03786.WeightedL1Vec`, `Papers.arxiv_2306_03786.weightedL1Equiv`,
  `Papers.arxiv_2306_03786.erratum6b_non_coord_dom_norm_fails`.

## Source correspondence

* `ms.tex` Section 5.1.3 (`eq:system-norm-bound`, line 371) and `supplement.tex` (line 306).
-/

public section

namespace Papers.arxiv_2306_03786

open MeasureTheory Set Filter
open scoped Matrix Topology

/-- Two-dimensional complex vector space equipped with the coordinate-dominating non-monotone norm
$\|(x_0, x_1)\| = \max(|x_0|, |x_1|, 10\,|x_0 - x_1|)$. -/
structure MaxDiffVec where
  /-- Coordinate vector in $\mathbb{C}^2$. -/
  val : Fin 2 → ℂ

attribute [nolint defsWithUnderscore] MaxDiffVec.val

/-- Additive commutative group structure on `MaxDiffVec`. -/
@[nolint defsWithUnderscore]
instance : AddCommGroup MaxDiffVec where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := congrArg MaxDiffVec.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg MaxDiffVec.mk (zero_add x.val)
  add_zero x := congrArg MaxDiffVec.mk (add_zero x.val)
  nsmul_zero x := congrArg MaxDiffVec.mk (zero_smul ℕ x.val)
  nsmul_succ n x := congrArg MaxDiffVec.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg MaxDiffVec.mk (zero_smul ℤ x.val)
  zsmul_succ' n x := congrArg MaxDiffVec.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg MaxDiffVec.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg MaxDiffVec.mk (neg_add_cancel x.val)
  add_comm x y := congrArg MaxDiffVec.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg MaxDiffVec.mk (sub_eq_add_neg x.val y.val)

/-- Complex vector space structure on `MaxDiffVec`. -/
@[nolint defsWithUnderscore]
instance : Module ℂ MaxDiffVec where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg MaxDiffVec.mk (one_smul ℂ x.val)
  mul_smul a b x := congrArg MaxDiffVec.mk (mul_smul a b x.val)
  smul_zero a := congrArg MaxDiffVec.mk (smul_zero a)
  smul_add a x y := congrArg MaxDiffVec.mk (smul_add a x.val y.val)
  add_smul a b x := congrArg MaxDiffVec.mk (add_smul a b x.val)
  zero_smul x := congrArg MaxDiffVec.mk (zero_smul ℂ x.val)

/-- Norm on `MaxDiffVec`: $\|(x_0, x_1)\| = \max(|x_0|, |x_1|, 10\,|x_0 - x_1|)$. -/
@[nolint defsWithUnderscore]
noncomputable instance : Norm MaxDiffVec where
  norm x := max ‖x.val 0‖ (max ‖x.val 1‖ (10 * ‖x.val 0 - x.val 1‖))

/-- `NormedSpace.Core` axioms for `MaxDiffVec`. -/
theorem maxDiffCore : NormedSpace.Core ℂ MaxDiffVec where
  norm_nonneg x := le_max_of_le_left (norm_nonneg _)
  norm_eq_zero_iff x := by
    constructor
    · intro h
      have hle : max ‖x.val 0‖ (max ‖x.val 1‖ (10 * ‖x.val 0 - x.val 1‖)) ≤ 0 := h.le
      have h0 : ‖x.val 0‖ = 0 := le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _)
      have h1 : ‖x.val 1‖ = 0 :=
        le_antisymm (((le_max_left _ _).trans (le_max_right _ _)).trans hle) (norm_nonneg _)
      cases x with
      | mk v =>
        congr 1
        ext i
        fin_cases i
        · exact norm_eq_zero.mp h0
        · exact norm_eq_zero.mp h1
    · intro h
      subst h
      change max ‖(0 : Fin 2 → ℂ) 0‖ (max ‖(0 : Fin 2 → ℂ) 1‖
        (10 * ‖(0 : Fin 2 → ℂ) 0 - (0 : Fin 2 → ℂ) 1‖)) = 0
      simp
  norm_smul c x := by
    change max ‖c * x.val 0‖ (max ‖c * x.val 1‖ (10 * ‖c * x.val 0 - c * x.val 1‖)) =
      ‖c‖ * max ‖x.val 0‖ (max ‖x.val 1‖ (10 * ‖x.val 0 - x.val 1‖))
    have hdiff : c * x.val 0 - c * x.val 1 = c * (x.val 0 - x.val 1) := by ring
    rw [hdiff, norm_mul, norm_mul, norm_mul,
      ← mul_assoc (10 : ℝ), mul_comm (10 : ℝ) ‖c‖, mul_assoc ‖c‖ 10,
      ← mul_max_of_nonneg _ _ (norm_nonneg c), ← mul_max_of_nonneg _ _ (norm_nonneg c)]
  norm_triangle x y := by
    change max ‖x.val 0 + y.val 0‖
        (max ‖x.val 1 + y.val 1‖ (10 * ‖(x.val 0 + y.val 0) - (x.val 1 + y.val 1)‖)) ≤
      max ‖x.val 0‖ (max ‖x.val 1‖ (10 * ‖x.val 0 - x.val 1‖)) +
        max ‖y.val 0‖ (max ‖y.val 1‖ (10 * ‖y.val 0 - y.val 1‖))
    refine max_le ?_ (max_le ?_ ?_)
    · exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (norm_add_le _ _).trans
        (add_le_add ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))
    · have hsub : (x.val 0 + y.val 0) - (x.val 1 + y.val 1) =
          (x.val 0 - x.val 1) + (y.val 0 - y.val 1) := by ring
      rw [hsub]
      calc
        10 * ‖(x.val 0 - x.val 1) + (y.val 0 - y.val 1)‖
            ≤ 10 * (‖x.val 0 - x.val 1‖ + ‖y.val 0 - y.val 1‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ = 10 * ‖x.val 0 - x.val 1‖ + 10 * ‖y.val 0 - y.val 1‖ := by ring
        _ ≤ _ := add_le_add ((le_max_right _ _).trans (le_max_right _ _))
            ((le_max_right _ _).trans (le_max_right _ _))

/-- Normed additive commutative group structure on `MaxDiffVec`. -/
@[nolint defsWithUnderscore]
noncomputable instance : NormedAddCommGroup MaxDiffVec :=
  NormedAddCommGroup.ofCore maxDiffCore

/-- Normed $\mathbb{C}$-vector space structure on `MaxDiffVec`. -/
@[nolint defsWithUnderscore]
noncomputable instance : NormedSpace ℂ MaxDiffVec :=
  NormedSpace.ofCore maxDiffCore

/-- Canonical $\mathbb{C}$-linear equivalence
$\mathbb{C}^2 \simeq_{\mathbb{C}} \mathrm{MaxDiffVec}$. -/
@[nolint defsWithUnderscore]
def maxDiffEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] MaxDiffVec where
  toFun := MaxDiffVec.mk
  invFun := MaxDiffVec.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise norm formula on `MaxDiffVec`. -/
theorem maxDiffVec_norm_apply (x : MaxDiffVec) :
    ‖x‖ = max ‖x.val 0‖ (max ‖x.val 1‖ (10 * ‖x.val 0 - x.val 1‖)) := by rfl

/-- Two-dimensional complex vector space equipped with the coordinatewise monotone weighted
$\ell^1$ norm $\|(x_0, x_1)\| = |x_0| + \frac{1}{100}|x_1|$, which violates coordinate domination
$|x_1| \le \|x\|$. -/
structure WeightedL1Vec where
  /-- Coordinate vector in $\mathbb{C}^2$. -/
  val : Fin 2 → ℂ

attribute [nolint defsWithUnderscore] WeightedL1Vec.val

/-- Additive commutative group structure on `WeightedL1Vec`. -/
@[nolint defsWithUnderscore]
instance : AddCommGroup WeightedL1Vec where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := congrArg WeightedL1Vec.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg WeightedL1Vec.mk (zero_add x.val)
  add_zero x := congrArg WeightedL1Vec.mk (add_zero x.val)
  nsmul_zero x := congrArg WeightedL1Vec.mk (zero_smul ℕ x.val)
  nsmul_succ n x := congrArg WeightedL1Vec.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg WeightedL1Vec.mk (zero_smul ℤ x.val)
  zsmul_succ' n x := congrArg WeightedL1Vec.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg WeightedL1Vec.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg WeightedL1Vec.mk (neg_add_cancel x.val)
  add_comm x y := congrArg WeightedL1Vec.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg WeightedL1Vec.mk (sub_eq_add_neg x.val y.val)

/-- Complex vector space structure on `WeightedL1Vec`. -/
@[nolint defsWithUnderscore]
instance : Module ℂ WeightedL1Vec where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg WeightedL1Vec.mk (one_smul ℂ x.val)
  mul_smul a b x := congrArg WeightedL1Vec.mk (mul_smul a b x.val)
  smul_zero a := congrArg WeightedL1Vec.mk (smul_zero a)
  smul_add a x y := congrArg WeightedL1Vec.mk (smul_add a x.val y.val)
  add_smul a b x := congrArg WeightedL1Vec.mk (add_smul a b x.val)
  zero_smul x := congrArg WeightedL1Vec.mk (zero_smul ℂ x.val)

/-- Norm on `WeightedL1Vec`: $\|(x_0, x_1)\| = |x_0| + \frac{1}{100}|x_1|$. -/
@[nolint defsWithUnderscore]
noncomputable instance : Norm WeightedL1Vec where
  norm x := ‖x.val 0‖ + (1 / 100 : ℝ) * ‖x.val 1‖

/-- `NormedSpace.Core` axioms for `WeightedL1Vec`. -/
theorem weightedL1Core : NormedSpace.Core ℂ WeightedL1Vec where
  norm_nonneg x := add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  norm_eq_zero_iff x := by
    constructor
    · intro h
      change ‖x.val 0‖ + (1 / 100 : ℝ) * ‖x.val 1‖ = 0 at h
      have h0 : ‖x.val 0‖ = 0 := by
        have := norm_nonneg (x.val 1)
        linarith [norm_nonneg (x.val 0)]
      have h1 : ‖x.val 1‖ = 0 := by
        have := norm_nonneg (x.val 0)
        linarith [norm_nonneg (x.val 1)]
      cases x with
      | mk v =>
        congr 1
        ext i
        fin_cases i
        · exact norm_eq_zero.mp h0
        · exact norm_eq_zero.mp h1
    · intro h
      subst h
      change ‖(0 : Fin 2 → ℂ) 0‖ + (1 / 100 : ℝ) * ‖(0 : Fin 2 → ℂ) 1‖ = 0
      simp
  norm_smul c x := by
    change ‖c * x.val 0‖ + (1 / 100 : ℝ) * ‖c * x.val 1‖ =
      ‖c‖ * (‖x.val 0‖ + (1 / 100 : ℝ) * ‖x.val 1‖)
    rw [norm_mul, norm_mul]
    ring
  norm_triangle x y := by
    change ‖x.val 0 + y.val 0‖ + (1 / 100 : ℝ) * ‖x.val 1 + y.val 1‖ ≤
      (‖x.val 0‖ + (1 / 100 : ℝ) * ‖x.val 1‖) + (‖y.val 0‖ + (1 / 100 : ℝ) * ‖y.val 1‖)
    linarith [norm_add_le (x.val 0) (y.val 0), norm_add_le (x.val 1) (y.val 1)]

/-- Normed additive commutative group structure on `WeightedL1Vec`. -/
@[nolint defsWithUnderscore]
noncomputable instance : NormedAddCommGroup WeightedL1Vec :=
  NormedAddCommGroup.ofCore weightedL1Core

/-- Normed $\mathbb{C}$-vector space structure on `WeightedL1Vec`. -/
@[nolint defsWithUnderscore]
noncomputable instance : NormedSpace ℂ WeightedL1Vec :=
  NormedSpace.ofCore weightedL1Core

/-- Canonical $\mathbb{C}$-linear equivalence
$\mathbb{C}^2 \simeq_{\mathbb{C}} \mathrm{WeightedL1Vec}$. -/
@[nolint defsWithUnderscore]
def weightedL1Equiv : (Fin 2 → ℂ) ≃ₗ[ℂ] WeightedL1Vec where
  toFun := WeightedL1Vec.mk
  invFun := WeightedL1Vec.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise norm formula on `WeightedL1Vec`. -/
theorem weightedL1Vec_norm_apply (x : WeightedL1Vec) :
    ‖x‖ = ‖x.val 0‖ + (1 / 100 : ℝ) * ‖x.val 1‖ := by rfl

private lemma inducedMatrixOpNorm_one {n : ℕ} [NeZero n] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : (Fin n → ℂ) ≃ₗ[ℂ] V) :
    inducedMatrixOpNorm φ 1 = 1 := by
  have : FiniteDimensional ℂ V := φ.finiteDimensional
  have : Nontrivial V := φ.injective.nontrivial
  rw [inducedMatrixOpNorm_def]
  have hid : (φ.toLinearMap.comp ((Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ)).comp
      φ.symm.toLinearMap)).toContinuousLinearMap = ContinuousLinearMap.id ℂ V := by
    ext x
    simp [Matrix.toLin'_one]
  change ‖(φ.toLinearMap.comp ((Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ)).comp
    φ.symm.toLinearMap)).toContinuousLinearMap‖ = 1
  rw [hid, ContinuousLinearMap.norm_id]

/-- Counterexample to `ms.tex:371` (`eq:system-norm-bound`) and `supplement.tex:306` when
coordinatewise monotonicity is omitted (while coordinate domination holds): on `MaxDiffVec` with
norm $\|(x_0, x_1)\| = \max(|x_0|, |x_1|, 10\,|x_0 - x_1|)$, taking $A = \mathrm{diag}(0, 1)$,
$P = I$ ($\mathrm{cond}(P) = 1$), $v = 0$, $r(t) = (1, 9/10)$, and
$u(t) = (t, \frac{9}{10}(1 - e^{-t}))$ on $[0, 1]$, we have
$\mathrm{cond}(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|\,\mathbf{1}](1)\| =
\max(1, 1 - e^{-1}, 10 e^{-1}) < 1 + 9 e^{-1} \le \|\boldsymbol{\eta}(1)\|$. -/
theorem erratum6a_nonmonotone_norm_fails :
    let φ := maxDiffEquiv
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
    let rSize : Fin 2 → ℕ := ![1, 1]
    let eig : Fin 2 → ℂ := ![(0 : ℂ), (1 : ℂ)]
    let hsum : ∑ k, rSize k = 2 := by decide
    let f : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let v : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let r : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 9 / 10]
    let u : ℝ → Fin 2 → ℝ := fun t ↦ ![t, (9 / 10) * (1 - Real.exp (-t))]
    (∀ (x : MaxDiffVec) (i : Fin 2), ‖φ.symm x i‖ ≤ ‖x‖) ∧
      (∃ x y : MaxDiffVec, (∀ i : Fin 2, ‖φ.symm x i‖ ≤ ‖φ.symm y i‖) ∧ ‖y‖ < ‖x‖) ∧
      inducedMatrixOpNorm φ P.val * inducedMatrixOpNorm φ P.inv = 1 ∧
      P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum ∧
      u 0 = v 0 ∧
      ContinuousOn u (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧ ContinuousOn r (Icc 0 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t) ∧
      systemGeneralNormBound φ P rSize eig hsum r 1 <
        ‖φ (fun i ↦ (errFun u v 1 i : ℂ))‖ := by
  intro φ A P rSize eig hsum f v r u
  have hdom : ∀ (x : MaxDiffVec) (i : Fin 2), ‖φ.symm x i‖ ≤ ‖x‖ := by
    intro x i
    rw [maxDiffVec_norm_apply]
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
  have hnonmono :
      ∃ x y : MaxDiffVec, (∀ i : Fin 2, ‖φ.symm x i‖ ≤ ‖φ.symm y i‖) ∧ ‖y‖ < ‖x‖ := by
    refine ⟨⟨![1, 0]⟩, ⟨![1, 1]⟩, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [φ, maxDiffEquiv]
    · rw [maxDiffVec_norm_apply, maxDiffVec_norm_apply]
      norm_num
  have hcond : inducedMatrixOpNorm φ P.val * inducedMatrixOpNorm φ P.inv = 1 := by
    simp only [P, Units.val_one, Units.inv_eq_val_inv, inv_one, inducedMatrixOpNorm_one, mul_one]
  have hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val =
      Matrix.jordanNormalMatrix rSize eig hsum := by
    let e : (Σ k : Fin 2, Fin (rSize k)) ≃ Fin 2 := finSigmaFinEquiv.trans (finCongr hsum)
    let i00 : Fin (rSize 0) := ⟨0, by decide⟩
    let i10 : Fin (rSize 1) := ⟨0, by decide⟩
    have he00 : e ⟨0, i00⟩ = 0 := by decide
    have he10 : e ⟨1, i10⟩ = 1 := by decide
    ext i j
    fin_cases i <;> fin_cases j
    · change (P.inv * A.map (algebraMap ℝ ℂ) * P.val) 0 0 =
        Matrix.jordanNormalMatrix rSize eig hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩))
      rw [Matrix.jordanNormalMatrix_apply_same]
      simp [P, A, Matrix.upperJordanBlock_apply, eig]
    · change (P.inv * A.map (algebraMap ℝ ℂ) * P.val) 0 1 =
        Matrix.jordanNormalMatrix rSize eig hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨1, i10⟩))
      rw [Matrix.jordanNormalMatrix_apply_ne rSize eig hsum (by decide)]
      simp [P, A]
    · change (P.inv * A.map (algebraMap ℝ ℂ) * P.val) 1 0 =
        Matrix.jordanNormalMatrix rSize eig hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨1, i10⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩))
      rw [Matrix.jordanNormalMatrix_apply_ne rSize eig hsum (by decide)]
      simp [P, A]
    · change (P.inv * A.map (algebraMap ℝ ℂ) * P.val) 1 1 =
        Matrix.jordanNormalMatrix rSize eig hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨1, i10⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨1, i10⟩))
      rw [Matrix.jordanNormalMatrix_apply_same]
      simp [P, A, Matrix.upperJordanBlock_apply, eig]
  have hu0 : u 0 = v 0 := by
    ext i
    fin_cases i <;> simp [u, v]
  have hu_cont : ContinuousOn u (Icc 0 1) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact continuousOn_id
    · exact continuousOn_const.mul
        (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
  have hv_ode : ∀ t ∈ Ico (0 : ℝ) 1,
      ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t := fun t _ ↦
    ⟨0, hasDerivWithinAt_const t _ 0, by ext i; fin_cases i <;> simp [v, f, A]⟩
  have hu_ode : ∀ t ∈ Ico (0 : ℝ) 1,
      ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t := by
    intro t _
    refine ⟨![1, (9 / 10 : ℝ) * Real.exp (-t)],
        (hasDerivAt_pi.mpr fun i ↦ ?_).hasDerivWithinAt, ?_⟩
    · fin_cases i
      · simpa [u] using hasDerivAt_id' t
      · have h1 : HasDerivAt (fun s : ℝ ↦ (9 / 10 : ℝ) * (1 - Real.exp (-s)))
            ((9 / 10 : ℝ) * Real.exp (-t)) t := by
          have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
            simpa using (hasDerivAt_neg t).exp
          convert ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (9 / 10 : ℝ) using 1
          ring
        simpa [u] using h1
    · ext i
      fin_cases i <;> simp [A, u, f, r]
      ring
  have hr_norm : ∀ s : ℝ, ‖φ (fun j ↦ (r s j : ℂ))‖ = 1 := fun s ↦ by
    rw [maxDiffVec_norm_apply]
    change max ‖((1 : ℝ) : ℂ)‖ (max ‖((9 / 10 : ℝ) : ℂ)‖
        (10 * ‖((1 : ℝ) : ℂ) - ((9 / 10 : ℝ) : ℂ)‖)) = 1
    have hsub : ((1 : ℝ) : ℂ) - ((9 / 10 : ℝ) : ℂ) = ((1 / 10 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Complex.norm_real, Complex.norm_real]
    norm_num
  have hj0 : jordanSystemIntOp rSize eig hsum (fun _ _ ↦ 1) 0 1 = 1 := by
    let i00 : Fin (rSize 0) := ⟨0, by decide⟩
    have h0 : (0 : Fin 2) = Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩) := by decide
    rw [h0, jordanSystemIntOp_apply_block, jordanBlockIntOp_apply]
    have heq : (Finset.univ : Finset (Fin (rSize 0))) = {i00} := by decide
    rw [heq, Finset.sum_singleton]
    simp [i00, eig, realIntOp_apply]
  have hj1 : jordanSystemIntOp rSize eig hsum (fun _ _ ↦ 1) 1 1 = 1 - Real.exp (-1) := by
    let i10 : Fin (rSize 1) := ⟨0, by decide⟩
    have h1 : (1 : Fin 2) = Fin.cast hsum (finSigmaFinEquiv ⟨1, i10⟩) := by decide
    rw [h1, jordanSystemIntOp_apply_block, jordanBlockIntOp_apply]
    have heq : (Finset.univ : Finset (Fin (rSize 1))) = {i10} := by decide
    rw [heq, Finset.sum_singleton]
    simp only [i10, le_refl, ↓reduceIte, Nat.sub_self, zero_add, eig, Matrix.cons_val_one,
      Matrix.cons_val_zero, Complex.one_re, iterRealIntOp_succ_apply, iterRealIntOp_zero_apply,
      realIntOp_apply, neg_neg, one_mul, mul_one]
    rw [integral_exp, Real.exp_zero, mul_sub, ← Real.exp_add]
    norm_num
  have hrhs : systemGeneralNormBound φ P rSize eig hsum r 1 =
      max 1 (max (1 - Real.exp (-1)) (10 * Real.exp (-1))) := by
    rw [systemGeneralNormBound_apply, hcond, one_mul]
    simp only [hr_norm]
    have hvec : (fun a : Fin 2 ↦
        (jordanSystemIntOp rSize eig hsum (fun _ _ ↦ (1 : ℝ)) a 1 : ℂ)) =
        ![((1 : ℝ) : ℂ), ((1 - Real.exp (-1) : ℝ) : ℂ)] := by
      ext a
      fin_cases a
      · change (jordanSystemIntOp rSize eig hsum (fun _ _ ↦ (1 : ℝ)) 0 1 : ℂ) = ((1 : ℝ) : ℂ)
        rw [hj0]
      · change (jordanSystemIntOp rSize eig hsum (fun _ _ ↦ (1 : ℝ)) 1 1 : ℂ) =
          ((1 - Real.exp (-1) : ℝ) : ℂ)
        rw [hj1]
    rw [hvec, maxDiffVec_norm_apply]
    rw [show (φ ![((1 : ℝ) : ℂ), ((1 - Real.exp (-1) : ℝ) : ℂ)]).val 0 = ((1 : ℝ) : ℂ) from rfl,
      show (φ ![((1 : ℝ) : ℂ), ((1 - Real.exp (-1) : ℝ) : ℂ)]).val 1 =
        ((1 - Real.exp (-1) : ℝ) : ℂ) from rfl]
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hexp_le : Real.exp (-1) ≤ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).le
    have h0 : ‖((1 : ℝ) : ℂ)‖ = 1 := by simp
    have h1 : ‖((1 - Real.exp (-1) : ℝ) : ℂ)‖ = 1 - Real.exp (-1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hexp_le)]
    have h01 : ‖((1 : ℝ) : ℂ) - ((1 - Real.exp (-1) : ℝ) : ℂ)‖ = Real.exp (-1) := by
      have hsub : ((1 : ℝ) : ℂ) - ((1 - Real.exp (-1) : ℝ) : ℂ) = ((Real.exp (-1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
    rw [h0, h1, h01]
  have hlhs_ge : 1 + 9 * Real.exp (-1) ≤ ‖φ (fun i ↦ (errFun u v 1 i : ℂ))‖ := by
    rw [maxDiffVec_norm_apply]
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    have hsub : (φ (fun i ↦ (errFun u v 1 i : ℂ))).val 0 -
        (φ (fun i ↦ (errFun u v 1 i : ℂ))).val 1 =
        (((1 + 9 * Real.exp (-1)) / 10 : ℝ) : ℂ) := by
      rw [show (φ (fun i ↦ (errFun u v 1 i : ℂ))).val 0 = (errFun u v 1 0 : ℂ) from rfl,
        show (φ (fun i ↦ (errFun u v 1 i : ℂ))).val 1 = (errFun u v 1 1 : ℂ) from rfl]
      simp only [errFun_apply, u, v, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
    rw [hsub, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [Real.exp_pos (-1)])]
    linarith
  have hcmp : systemGeneralNormBound φ P rSize eig hsum r 1 <
      ‖φ (fun i ↦ (errFun u v 1 i : ℂ))‖ := by
    rw [hrhs]
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    refine lt_of_lt_of_le (max_lt ?_ (max_lt ?_ ?_)) hlhs_ge <;> linarith
  exact ⟨hdom, hnonmono, hcond, hJ, hu0, hu_cont, continuousOn_const, continuousOn_const,
    hv_ode, hu_ode, hcmp⟩

/-- Counterexample to `ms.tex:371` (`eq:system-norm-bound`) and `supplement.tex:306` when
coordinate domination is omitted (while coordinatewise monotonicity holds): on `WeightedL1Vec` with
norm $\|(x_0, x_1)\| = |x_0| + \frac{1}{100}|x_1|$, taking the $2 \times 2$ nilpotent Jordan
block $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $P = I$ ($\mathrm{cond}(P) = 1$),
$v = 0$, $r(t) = (0, 1)$, and $u(t) = (-t^2 / 2, t)$ on $[0, 10]$, we have
$\mathrm{cond}(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|\,\mathbf{1}](10)\| = 0.601 < 50.1 =
\|\boldsymbol{\eta}(10)\|$. -/
theorem erratum6b_non_coord_dom_norm_fails :
    let φ := weightedL1Equiv
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
    let rSize : Fin 1 → ℕ := ![2]
    let eig : Fin 1 → ℂ := ![(0 : ℂ)]
    let hsum : ∑ k, rSize k = 2 := by decide
    let f : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let v : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let r : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let u : ℝ → Fin 2 → ℝ := fun t ↦ ![-(t ^ 2 / 2), t]
    (∀ (x y : WeightedL1Vec), (∀ i : Fin 2, ‖φ.symm x i‖ ≤ ‖φ.symm y i‖) → ‖x‖ ≤ ‖y‖) ∧
      (∃ (x : WeightedL1Vec) (i : Fin 2), ‖x‖ < ‖φ.symm x i‖) ∧
      inducedMatrixOpNorm φ P.val * inducedMatrixOpNorm φ P.inv = 1 ∧
      P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum ∧
      u 0 = v 0 ∧
      ContinuousOn u (Icc 0 10) ∧ ContinuousOn v (Icc 0 10) ∧ ContinuousOn r (Icc 0 10) ∧
      (∀ t ∈ Ico (0 : ℝ) 10, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t) ∧
      (∀ t ∈ Ico (0 : ℝ) 10,
        ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t) ∧
      systemGeneralNormBound φ P rSize eig hsum r 10 <
        ‖φ (fun i ↦ (errFun u v 10 i : ℂ))‖ := by
  intro φ A P rSize eig hsum f v r u
  have hmono : ∀ (x y : WeightedL1Vec),
      (∀ i : Fin 2, ‖φ.symm x i‖ ≤ ‖φ.symm y i‖) → ‖x‖ ≤ ‖y‖ := by
    intro x y hxy
    rw [weightedL1Vec_norm_apply, weightedL1Vec_norm_apply]
    have h0 := hxy 0
    have h1 := hxy 1
    dsimp [φ, weightedL1Equiv] at h0 h1
    linarith
  have hnotdom : ∃ (x : WeightedL1Vec) (i : Fin 2), ‖x‖ < ‖φ.symm x i‖ := by
    refine ⟨⟨![0, 1]⟩, 1, ?_⟩
    rw [weightedL1Vec_norm_apply]
    simp only [φ, weightedL1Equiv, LinearEquiv.coe_symm_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_zero, zero_add, norm_one, mul_one]
    norm_num
  have hcond : inducedMatrixOpNorm φ P.val * inducedMatrixOpNorm φ P.inv = 1 := by
    simp only [P, Units.val_one, Units.inv_eq_val_inv, inv_one, inducedMatrixOpNorm_one, mul_one]
  have hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val =
      Matrix.jordanNormalMatrix rSize eig hsum := by
    let i00 : Fin (rSize 0) := ⟨0, by decide⟩
    let i01 : Fin (rSize 0) := ⟨1, by decide⟩
    ext i j
    fin_cases i <;> fin_cases j
    · change (P.inv * A.map (algebraMap ℝ ℂ) * P.val) 0 0 =
        Matrix.jordanNormalMatrix rSize eig hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩))
      rw [Matrix.jordanNormalMatrix_apply_same]
      simp [P, A, Matrix.upperJordanBlock_apply, eig, i00]
    · change (P.inv * A.map (algebraMap ℝ ℂ) * P.val) 0 1 =
        Matrix.jordanNormalMatrix rSize eig hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i01⟩))
      rw [Matrix.jordanNormalMatrix_apply_same]
      simp [P, A, Matrix.upperJordanBlock_apply, eig, i00, i01]
    · change (P.inv * A.map (algebraMap ℝ ℂ) * P.val) 1 0 =
        Matrix.jordanNormalMatrix rSize eig hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i01⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩))
      rw [Matrix.jordanNormalMatrix_apply_same]
      simp [P, A, Matrix.upperJordanBlock_apply, eig, i00, i01]
    · change (P.inv * A.map (algebraMap ℝ ℂ) * P.val) 1 1 =
        Matrix.jordanNormalMatrix rSize eig hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i01⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i01⟩))
      rw [Matrix.jordanNormalMatrix_apply_same]
      simp [P, A, Matrix.upperJordanBlock_apply, eig, i01]
  have hu0 : u 0 = v 0 := by
    ext i
    fin_cases i <;> simp [u, v]
  have hu_cont : ContinuousOn u (Icc 0 10) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact ((continuousOn_id.pow 2).div_const 2).neg
    · exact continuousOn_id
  have hv_ode : ∀ t ∈ Ico (0 : ℝ) 10,
      ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t := fun t _ ↦
    ⟨0, hasDerivWithinAt_const t _ 0, by ext i; fin_cases i <;> simp [v, f, A]⟩
  have hu_ode : ∀ t ∈ Ico (0 : ℝ) 10,
      ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t := by
    intro t _
    refine ⟨![-t, 1], (hasDerivAt_pi.mpr fun i ↦ ?_).hasDerivWithinAt, ?_⟩
    · fin_cases i
      · have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-t) t := by
          convert (((hasDerivAt_pow 2 t).div_const 2).neg) using 1
          ring
        simpa [u] using h1
      · simpa [u] using hasDerivAt_id' t
    · ext i
      fin_cases i <;> simp [A, u, f, r]
  have hr_norm : ∀ s : ℝ, ‖φ (fun j ↦ (r s j : ℂ))‖ = 1 / 100 := fun s ↦ by
    rw [weightedL1Vec_norm_apply]
    change ‖((0 : ℝ) : ℂ)‖ + (1 / 100 : ℝ) * ‖((1 : ℝ) : ℂ)‖ = 1 / 100
    norm_num
  have hint1 : ∀ t : ℝ, realIntOp 0 (fun _ ↦ (1 / 100 : ℝ)) t = (1 / 100 : ℝ) * t := fun t ↦ by
    simp [realIntOp_apply]
    ring
  have hint2 : realIntOp 0 (realIntOp 0 (fun _ ↦ (1 / 100 : ℝ))) 10 = 1 / 2 := by
    have hfun : realIntOp 0 (fun _ ↦ (1 / 100 : ℝ)) = fun s : ℝ ↦ (1 / 100 : ℝ) * s :=
      funext hint1
    rw [hfun, realIntOp_apply]
    simp only [zero_mul, Real.exp_zero, neg_zero, one_mul]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hj0 : jordanSystemIntOp rSize eig hsum (fun _ _ ↦ (1 / 100 : ℝ)) 0 10 = 6 / 10 := by
    let i00 : Fin (rSize 0) := ⟨0, by decide⟩
    let i01 : Fin (rSize 0) := ⟨1, by decide⟩
    have h0 : (0 : Fin 2) = Fin.cast hsum (finSigmaFinEquiv ⟨0, i00⟩) := by decide
    rw [h0, jordanSystemIntOp_apply_block, jordanBlockIntOp_apply]
    let equiv0 : Fin 2 ≃ Fin (rSize 0) := finCongr (by decide)
    rw [← equiv0.sum_comp, Fin.sum_univ_two]
    have heig0 : (-eig 0).re = 0 := by simp [eig]
    have hz : iterRealIntOp 0 0 (fun _ ↦ (1 / 100 : ℝ)) = fun _ ↦ (1 / 100 : ℝ) :=
      funext fun s ↦ iterRealIntOp_zero_apply 0 _ s
    have h1 : iterRealIntOp 1 0 (fun _ ↦ (1 / 100 : ℝ)) = realIntOp 0 (fun _ ↦ (1 / 100 : ℝ)) :=
      funext fun s ↦ by rw [iterRealIntOp_succ_apply, hz]
    change (if (0 : ℕ) ≤ 0 then iterRealIntOp (0 - 0 + 1) (-eig 0).re (fun _ ↦ 1 / 100) 10 else 0) +
      (if (0 : ℕ) ≤ 1 then iterRealIntOp (1 - 0 + 1) (-eig 0).re (fun _ ↦ 1 / 100) 10 else 0) =
      6 / 10
    rw [heig0]
    simp only [le_refl, ↓reduceIte, Nat.zero_le]
    change iterRealIntOp 1 0 (fun _ ↦ 1 / 100) 10 +
      iterRealIntOp 2 0 (fun _ ↦ 1 / 100) 10 = 6 / 10
    rw [iterRealIntOp_succ_apply, iterRealIntOp_succ_apply, hz, h1, hint1, hint2]
    norm_num
  have hj1 : jordanSystemIntOp rSize eig hsum (fun _ _ ↦ (1 / 100 : ℝ)) 1 10 = 1 / 10 := by
    let i01 : Fin (rSize 0) := ⟨1, by decide⟩
    have h1 : (1 : Fin 2) = Fin.cast hsum (finSigmaFinEquiv ⟨0, i01⟩) := by decide
    rw [h1, jordanSystemIntOp_apply_block, jordanBlockIntOp_apply]
    let equiv0 : Fin 2 ≃ Fin (rSize 0) := finCongr (by decide)
    rw [← equiv0.sum_comp, Fin.sum_univ_two]
    have heig0 : (-eig 0).re = 0 := by simp [eig]
    have hnot : ¬ ((1 : ℕ) ≤ 0) := by decide
    have hz : iterRealIntOp 0 0 (fun _ ↦ (1 / 100 : ℝ)) = fun _ ↦ (1 / 100 : ℝ) :=
      funext fun s ↦ iterRealIntOp_zero_apply 0 _ s
    change (if (1 : ℕ) ≤ 0 then iterRealIntOp (0 - 1 + 1) (-eig 0).re (fun _ ↦ 1 / 100) 10 else 0) +
      (if (1 : ℕ) ≤ 1 then iterRealIntOp (1 - 1 + 1) (-eig 0).re (fun _ ↦ 1 / 100) 10 else 0) =
      1 / 10
    rw [heig0]
    simp only [hnot, ↓reduceIte, le_refl, zero_add]
    change iterRealIntOp 1 0 (fun _ ↦ 1 / 100) 10 = 1 / 10
    rw [iterRealIntOp_succ_apply, hz, hint1]
    norm_num
  have hrhs : systemGeneralNormBound φ P rSize eig hsum r 10 = 601 / 1000 := by
    rw [systemGeneralNormBound_apply, hcond, one_mul]
    simp only [hr_norm]
    have hvec : (fun a : Fin 2 ↦
        (jordanSystemIntOp rSize eig hsum (fun _ _ ↦ (1 / 100 : ℝ)) a 10 : ℂ)) =
        ![((6 / 10 : ℝ) : ℂ), ((1 / 10 : ℝ) : ℂ)] := by
      ext a
      fin_cases a
      · change (jordanSystemIntOp rSize eig hsum (fun _ _ ↦ (1 / 100 : ℝ)) 0 10 : ℂ) =
          ((6 / 10 : ℝ) : ℂ)
        rw [hj0]
      · change (jordanSystemIntOp rSize eig hsum (fun _ _ ↦ (1 / 100 : ℝ)) 1 10 : ℂ) =
          ((1 / 10 : ℝ) : ℂ)
        rw [hj1]
    rw [hvec, weightedL1Vec_norm_apply]
    rw [show (φ ![((6 / 10 : ℝ) : ℂ), ((1 / 10 : ℝ) : ℂ)]).val 0 = ((6 / 10 : ℝ) : ℂ) from rfl,
      show (φ ![((6 / 10 : ℝ) : ℂ), ((1 / 10 : ℝ) : ℂ)]).val 1 = ((1 / 10 : ℝ) : ℂ) from rfl]
    rw [Complex.norm_real, Complex.norm_real]
    norm_num
  have hlhs : ‖φ (fun i ↦ (errFun u v 10 i : ℂ))‖ = 501 / 10 := by
    rw [weightedL1Vec_norm_apply]
    rw [show (φ (fun i ↦ (errFun u v 10 i : ℂ))).val 0 = (errFun u v 10 0 : ℂ) from rfl,
      show (φ (fun i ↦ (errFun u v 10 i : ℂ))).val 1 = (errFun u v 10 1 : ℂ) from rfl]
    simp only [errFun_apply, u, v, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : ‖((-(10 ^ 2 / 2 : ℝ) : ℝ) : ℂ)‖ = 50 := by
      rw [Complex.norm_real]
      norm_num
    have h1 : ‖((10 : ℝ) : ℂ)‖ = 10 := by
      rw [Complex.norm_real]
      norm_num
    rw [h0, h1]
    norm_num
  have hcmp : systemGeneralNormBound φ P rSize eig hsum r 10 <
      ‖φ (fun i ↦ (errFun u v 10 i : ℂ))‖ := by
    rw [hrhs, hlhs]
    norm_num
  exact ⟨hmono, hnotdom, hcond, hJ, hu0, hu_cont, continuousOn_const, continuousOn_const,
    hv_ode, hu_ode, hcmp⟩

end Papers.arxiv_2306_03786
