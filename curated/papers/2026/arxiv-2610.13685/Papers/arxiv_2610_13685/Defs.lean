module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Mohammad Amin Zarrabian,
   Parastoo Sadeghi, Mikael Skoglund, "On Privacy Mechanism Design Under a Bounded $α$-Lift
   Leakage Constraint with $χ^2$-Utility", arXiv:2610.13685 (v1),
   https://arxiv.org/abs/2610.13685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# System Model, Finite-Alphabet Divergences, and $\alpha$-Lift Foundations

This module formalizes the foundational carriers of Section II of
`arXiv:2610.13685v1`:
* Second-order Taylor Lagrange remainder bound for $C^3$ scalar functions on $[-\rho, \rho]$.
* Finite-alphabet probability distributions via `ProbabilityTheory.IsProbDist`, strictly positive
  priors, column-stochastic leakage matrices $A = P_{X|Y}$ via `Matrix.colStochasticSet`, and
  diagonal scaling matrices $D_X, D_X^{1/2}, D_X^{-1/2}$.
* Pearson $\chi^2$-divergence $\chi^2(P \Vert Q)$, relative entropy $D(P \Vert Q)$ via
  `InformationTheory.discreteKLDiv`, Rényi divergence $D_\alpha(P \Vert Q)$, $\alpha$-lift
  $\mathcal{L}^\alpha(X \to u)$, worst-case lift and $\alpha \to \infty$ limit (Remark 1), and
  exact bridges to `InformationTheory.chiSqDiv`, `InformationTheory.klDiv`, and
  `InformationTheory.renyiDiv` on finite probability measures together with Pinsker's inequality.

## Main declarations

* `Papers.arxiv_2610_13685.abs_sub_taylor2_le_of_abs_deriv3_le`
* `Papers.arxiv_2610_13685.IsStrictlyPositiveDist`,
  `Papers.arxiv_2610_13685.IsColumnStochastic`
* `Papers.arxiv_2610_13685.sqrtVec`, `Papers.arxiv_2610_13685.invSqrtVec`,
  `Papers.arxiv_2610_13685.diagDist`, `Papers.arxiv_2610_13685.diagSqrt`,
  `Papers.arxiv_2610_13685.diagInvSqrt`
* `Papers.arxiv_2610_13685.chiSqVec`, `Papers.arxiv_2610_13685.klDivVec`,
  `Papers.arxiv_2610_13685.alphaLiftPow`, `Papers.arxiv_2610_13685.alphaLift`,
  `Papers.arxiv_2610_13685.renyiDivVec`, `Papers.arxiv_2610_13685.maxLift`,
  `Papers.arxiv_2610_13685.pmfMeasure`
* `Papers.arxiv_2610_13685.ofReal_klDivVec_eq_klDiv`,
  `Papers.arxiv_2610_13685.ofReal_chiSqVec_eq_chiSqDiv`,
  `Papers.arxiv_2610_13685.ofReal_renyiDivVec_eq_renyiDiv`,
  `Papers.arxiv_2610_13685.sq_l1_sub_le_two_mul_klDivVec`,
  `Papers.arxiv_2610_13685.alphaLift_le_maxLift`,
  `Papers.arxiv_2610_13685.tendsto_alphaLift_atTop_maxLift`

## Source correspondence

* Section II in `main.tex` (`arXiv:2610.13685v1`),
  Equation `\eqref{loc}` and Remark 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13685

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Second-order Taylor remainder helper for $C^3$ scalar functions -/

section TaylorHelper

private lemma nonneg_of_deriv_nonneg_Icc {g g' : ℝ → ℝ} {ρ : ℝ}
    (hg0 : g 0 = 0) (hd : ∀ s ∈ Icc 0 ρ, HasDerivAt g (g' s) s)
    (hpos : ∀ s ∈ Icc 0 ρ, 0 ≤ g' s) {t : ℝ} (ht : t ∈ Icc 0 ρ) :
    0 ≤ g t := by
  have hcont : ContinuousOn g (Icc 0 ρ) := fun s hs ↦
    (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Icc 0 ρ)) := fun s hs ↦
    (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ s ∈ interior (Icc 0 ρ), 0 ≤ deriv g s := fun s hs ↦ by
    rw [(hd s (interior_subset hs)).deriv]
    exact hpos s (interior_subset hs)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ) hcont hdiff hderiv
  have h0_mem : (0 : ℝ) ∈ Icc 0 ρ := ⟨le_rfl, ht.1.trans ht.2⟩
  simpa [hg0] using hmono h0_mem ht ht.1

/-- If $f : \mathbb{R} \to \mathbb{R}$ has three derivatives $f_1, f_2, f_3$ on $[-\rho, \rho]$
with $|f_3(s)| \le M$ on $[-\rho, \rho]$, then the second-order Taylor remainder satisfies
$|f(t) - (f(0) + f_1(0) t + \frac{1}{2} f_2(0) t^2)| \le \frac{M}{6} |t|^3$ for every
$t \in [-\rho, \rho]$. -/
theorem abs_sub_taylor2_le_of_abs_deriv3_le {f f₁ f₂ f₃ : ℝ → ℝ} {ρ M : ℝ}
    (hf₁ : ∀ s ∈ Icc (-ρ) ρ, HasDerivAt f (f₁ s) s)
    (hf₂ : ∀ s ∈ Icc (-ρ) ρ, HasDerivAt f₁ (f₂ s) s)
    (hf₃ : ∀ s ∈ Icc (-ρ) ρ, HasDerivAt f₂ (f₃ s) s)
    (hbound : ∀ s ∈ Icc (-ρ) ρ, |f₃ s| ≤ M)
    {t : ℝ} (ht : t ∈ Icc (-ρ) ρ) :
    |f t - (f 0 + f₁ 0 * t + f₂ 0 / 2 * t ^ 2)| ≤ M / 6 * |t| ^ 3 := by
  have hρ : 0 ≤ ρ := by linarith [ht.1, ht.2]
  have aux_pos : ∀ (g g₁ g₂ g₃ : ℝ → ℝ),
      (∀ s ∈ Icc 0 ρ, HasDerivAt g (g₁ s) s) →
      (∀ s ∈ Icc 0 ρ, HasDerivAt g₁ (g₂ s) s) →
      (∀ s ∈ Icc 0 ρ, HasDerivAt g₂ (g₃ s) s) →
      (∀ s ∈ Icc 0 ρ, |g₃ s| ≤ M) →
      ∀ u ∈ Icc 0 ρ, |g u - (g 0 + g₁ 0 * u + g₂ 0 / 2 * u ^ 2)| ≤ M / 6 * u ^ 3 := by
    intro g g₁ g₂ g₃ hg₁ hg₂ hg₃ hgb u hu
    let R₂ : ℝ → ℝ := fun s ↦ g₂ s - g₂ 0
    let R₁ : ℝ → ℝ := fun s ↦ g₁ s - g₁ 0 - g₂ 0 * s
    let R₀ : ℝ → ℝ := fun s ↦ g s - (g 0 + g₁ 0 * s + g₂ 0 / 2 * s ^ 2)
    have hR₂_deriv : ∀ s ∈ Icc 0 ρ, HasDerivAt R₂ (g₃ s) s := fun s hs ↦ by
      simpa [R₂] using (hg₃ s hs).sub_const (g₂ 0)
    have hR₁_deriv : ∀ s ∈ Icc 0 ρ, HasDerivAt R₁ (R₂ s) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ g₁ x - g₁ 0) (g₂ s) s := (hg₂ s hs).sub_const (g₁ 0)
      have h2 : HasDerivAt (fun x : ℝ ↦ g₂ 0 * x) (g₂ 0) s := by
        simpa using (hasDerivAt_id s).const_mul (g₂ 0)
      exact h1.sub h2
    have hR₀_deriv : ∀ s ∈ Icc 0 ρ, HasDerivAt R₀ (R₁ s) s := fun s hs ↦ by
      have hpow : HasDerivAt (fun x : ℝ ↦ g₂ 0 / 2 * x ^ 2) (g₂ 0 * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul (g₂ 0 / 2) using 1
        ring
      have hpoly : HasDerivAt (fun x : ℝ ↦ g 0 + g₁ 0 * x + g₂ 0 / 2 * x ^ 2)
          (g₁ 0 + g₂ 0 * s) s := by
        have hlin : HasDerivAt (fun x : ℝ ↦ g 0 + g₁ 0 * x) (g₁ 0) s := by
          simpa using ((hasDerivAt_id s).const_mul (g₁ 0)).const_add (g 0)
        exact hlin.add hpow
      have hsub := (hg₁ s hs).sub hpoly
      convert hsub using 1
      dsimp [R₁]
      ring
    have hM_lin : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ M * z) M x := fun x ↦ by
      simpa using (hasDerivAt_id x).const_mul M
    have hR₂_abs : ∀ s ∈ Icc 0 ρ, |R₂ s| ≤ M * s := fun s hs ↦ by
      rw [abs_le]
      have h_upper : 0 ≤ M * s - R₂ s :=
        nonneg_of_deriv_nonneg_Icc (g := fun x ↦ M * x - R₂ x)
          (g' := fun x ↦ M - g₃ x) (by simp [R₂])
          (fun x hx ↦ (hM_lin x).sub (hR₂_deriv x hx))
          (fun x hx ↦ by linarith [(abs_le.mp (hgb x hx)).2]) hs
      have h_lower : 0 ≤ M * s + R₂ s :=
        nonneg_of_deriv_nonneg_Icc (g := fun x ↦ M * x + R₂ x)
          (g' := fun x ↦ M + g₃ x) (by simp [R₂])
          (fun x hx ↦ (hM_lin x).add (hR₂_deriv x hx))
          (fun x hx ↦ by linarith [(abs_le.mp (hgb x hx)).1]) hs
      exact ⟨by linarith, by linarith⟩
    have hR₁_abs : ∀ s ∈ Icc 0 ρ, |R₁ s| ≤ M / 2 * s ^ 2 := fun s hs ↦ by
      rw [abs_le]
      have h_sq_deriv : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ M / 2 * z ^ 2) (M * x) x := fun x ↦ by
        convert (hasDerivAt_pow 2 x).const_mul (M / 2) using 1
        ring
      have h_upper : 0 ≤ M / 2 * s ^ 2 - R₁ s :=
        nonneg_of_deriv_nonneg_Icc (g := fun x ↦ M / 2 * x ^ 2 - R₁ x)
          (g' := fun x ↦ M * x - R₂ x) (by simp [R₁])
          (fun x hx ↦ (h_sq_deriv x).sub (hR₁_deriv x hx))
          (fun x hx ↦ by linarith [(abs_le.mp (hR₂_abs x hx)).2]) hs
      have h_lower : 0 ≤ M / 2 * s ^ 2 + R₁ s :=
        nonneg_of_deriv_nonneg_Icc (g := fun x ↦ M / 2 * x ^ 2 + R₁ x)
          (g' := fun x ↦ M * x + R₂ x) (by simp [R₁])
          (fun x hx ↦ (h_sq_deriv x).add (hR₁_deriv x hx))
          (fun x hx ↦ by linarith [(abs_le.mp (hR₂_abs x hx)).1]) hs
      exact ⟨by linarith, by linarith⟩
    rw [abs_le]
    have h_cube_deriv : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ M / 6 * z ^ 3) (M / 2 * x ^ 2) x :=
      fun x ↦ by
        convert (hasDerivAt_pow 3 x).const_mul (M / 6) using 1
        ring
    have h_upper : 0 ≤ M / 6 * u ^ 3 - R₀ u :=
      nonneg_of_deriv_nonneg_Icc (g := fun x ↦ M / 6 * x ^ 3 - R₀ x)
        (g' := fun x ↦ M / 2 * x ^ 2 - R₁ x) (by simp [R₀])
        (fun x hx ↦ (h_cube_deriv x).sub (hR₀_deriv x hx))
        (fun x hx ↦ by linarith [(abs_le.mp (hR₁_abs x hx)).2]) hu
    have h_lower : 0 ≤ M / 6 * u ^ 3 + R₀ u :=
      nonneg_of_deriv_nonneg_Icc (g := fun x ↦ M / 6 * x ^ 3 + R₀ x)
        (g' := fun x ↦ M / 2 * x ^ 2 + R₁ x) (by simp [R₀])
        (fun x hx ↦ (h_cube_deriv x).add (hR₀_deriv x hx))
        (fun x hx ↦ by linarith [(abs_le.mp (hR₁_abs x hx)).1]) hu
    dsimp [R₀] at h_upper h_lower
    exact ⟨by linarith, by linarith⟩
  rcases le_total 0 t with ht0 | ht0
  · have hsub : Icc 0 ρ ⊆ Icc (-ρ) ρ := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
    have h := aux_pos f f₁ f₂ f₃ (fun s hs ↦ hf₁ s (hsub hs)) (fun s hs ↦ hf₂ s (hsub hs))
      (fun s hs ↦ hf₃ s (hsub hs)) (fun s hs ↦ hbound s (hsub hs)) t ⟨ht0, ht.2⟩
    rwa [abs_of_nonneg ht0]
  · have hsub : ∀ s ∈ Icc 0 ρ, -s ∈ Icc (-ρ) ρ := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hd₁ : ∀ s ∈ Icc 0 ρ, HasDerivAt (fun x ↦ f (-x)) (-f₁ (-s)) s := fun s hs ↦ by
      have hc : HasDerivAt (f ∘ Neg.neg) (f₁ (-s) * -1) s :=
        HasDerivAt.comp s (hf₁ (-s) (hsub s hs)) (hasDerivAt_neg s)
      simpa [Function.comp_def] using hc
    have hd₂ : ∀ s ∈ Icc 0 ρ, HasDerivAt (fun x ↦ -f₁ (-x)) (f₂ (-s)) s := fun s hs ↦ by
      have hc : HasDerivAt (f₁ ∘ Neg.neg) (f₂ (-s) * -1) s :=
        HasDerivAt.comp s (hf₂ (-s) (hsub s hs)) (hasDerivAt_neg s)
      have hneg : HasDerivAt (Neg.neg ∘ (f₁ ∘ Neg.neg)) (-1 * (f₂ (-s) * -1)) s :=
        HasDerivAt.comp s (hasDerivAt_neg (f₁ (-s))) hc
      simpa [Function.comp_def] using hneg
    have hd₃ : ∀ s ∈ Icc 0 ρ, HasDerivAt (fun x ↦ f₂ (-x)) (-f₃ (-s)) s := fun s hs ↦ by
      have hc : HasDerivAt (f₂ ∘ Neg.neg) (f₃ (-s) * -1) s :=
        HasDerivAt.comp s (hf₃ (-s) (hsub s hs)) (hasDerivAt_neg s)
      simpa [Function.comp_def] using hc
    have h := aux_pos (fun s ↦ f (-s)) (fun s ↦ -f₁ (-s)) (fun s ↦ f₂ (-s)) (fun s ↦ -f₃ (-s))
      hd₁ hd₂ hd₃ (fun s hs ↦ by simpa using hbound (-s) (hsub s hs))
      (-t) ⟨by linarith, by linarith [ht.1]⟩
    have h_eq : f (- -t) - (f (-0) + -f₁ (-0) * -t + f₂ (-0) / 2 * (-t) ^ 2) =
        f t - (f 0 + f₁ 0 * t + f₂ 0 / 2 * t ^ 2) := by
      rw [neg_neg, neg_zero]
      ring
    rwa [abs_of_nonpos ht0, ← h_eq]

end TaylorHelper

/-! ### Finite distributions, column-stochastic leakage matrices, and diagonal scalings -/

section DistributionsAndMatrices

variable {X Y : Type*}

/-- Entrywise square-root vector $\sqrt{P_X}$ with entries $\sqrt{P_X(x)}$. -/
noncomputable def sqrtVec (P : X → ℝ) : X → ℝ :=
  fun x ↦ √(P x)

@[simp, grind =]
theorem sqrtVec_apply (P : X → ℝ) (x : X) : sqrtVec P x = √(P x) :=
  rfl

/-- Entrywise reciprocal square-root vector $P_X^{-1/2}$ with entries $(\sqrt{P_X(x)})^{-1}$. -/
noncomputable def invSqrtVec (P : X → ℝ) : X → ℝ :=
  fun x ↦ (√(P x))⁻¹

@[simp, grind =]
theorem invSqrtVec_apply (P : X → ℝ) (x : X) : invSqrtVec P x = (√(P x))⁻¹ :=
  rfl

/-- Diagonal matrix $D_X = [P_X]$ with diagonal entries $P_X(x)$. -/
def diagDist [DecidableEq X] (P : X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal P

/-- Diagonal matrix $D_X^{1/2}$ with diagonal entries $\sqrt{P_X(x)}$. -/
noncomputable def diagSqrt [DecidableEq X] (P : X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal (sqrtVec P)

/-- Diagonal matrix $D_X^{-1/2}$ with diagonal entries $(\sqrt{P_X(x)})^{-1}$. -/
noncomputable def diagInvSqrt [DecidableEq X] (P : X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal (invSqrtVec P)

@[simp]
theorem diagSqrt_transpose [DecidableEq X] (P : X → ℝ) :
    (diagSqrt P)ᵀ = diagSqrt P :=
  Matrix.diagonal_transpose (sqrtVec P)

@[simp]
theorem diagInvSqrt_transpose [DecidableEq X] (P : X → ℝ) :
    (diagInvSqrt P)ᵀ = diagInvSqrt P :=
  Matrix.diagonal_transpose (invSqrtVec P)

variable [Fintype X]

/-- A finite-alphabet probability distribution `P : X → ℝ` is strictly positive if it satisfies
`ProbabilityTheory.IsProbDist P` and assigns strictly positive mass to every symbol `x : X`. -/
def IsStrictlyPositiveDist (P : X → ℝ) : Prop :=
  IsProbDist P ∧ ∀ x, 0 < P x

@[simp, grind =]
theorem isStrictlyPositiveDist_iff {P : X → ℝ} :
    IsStrictlyPositiveDist P ↔ IsProbDist P ∧ ∀ x, 0 < P x :=
  Iff.rfl

/-- Membership in `ProbabilityTheory.IsProbDist` component from `IsStrictlyPositiveDist`. -/
theorem IsStrictlyPositiveDist.isProbDist {P : X → ℝ} (hP : IsStrictlyPositiveDist P) :
    IsProbDist P :=
  hP.1

/-- Strict positivity of every entry of a strictly positive distribution. -/
theorem IsStrictlyPositiveDist.pos {P : X → ℝ} (hP : IsStrictlyPositiveDist P) (x : X) :
    0 < P x :=
  hP.2 x

/-- Nonnegativity of every entry of a strictly positive distribution. -/
theorem IsStrictlyPositiveDist.nonneg {P : X → ℝ} (hP : IsStrictlyPositiveDist P) (x : X) :
    0 ≤ P x :=
  (hP.2 x).le

/-- Non-vanishing of every entry of a strictly positive distribution. -/
theorem IsStrictlyPositiveDist.ne_zero {P : X → ℝ} (hP : IsStrictlyPositiveDist P) (x : X) :
    P x ≠ 0 :=
  (hP.2 x).ne'

/-- Unit sum of a strictly positive distribution. -/
theorem IsStrictlyPositiveDist.sum_eq_one {P : X → ℝ} (hP : IsStrictlyPositiveDist P) :
    ∑ x, P x = 1 :=
  hP.1.2

/-- A matrix `A : Matrix X Y ℝ` is column-stochastic if `A ∈ Matrix.colStochasticSet X Y`,
i.e., its entries are nonnegative and each column sums to `1`. -/
abbrev IsColumnStochastic (A : Matrix X Y ℝ) : Prop :=
  A ∈ Matrix.colStochasticSet X Y

/-- Equivalence between `IsColumnStochastic A` and entrywise nonnegativity plus unit column sums. -/
theorem isColumnStochastic_iff {A : Matrix X Y ℝ} :
    IsColumnStochastic A ↔ (∀ x y, 0 ≤ A x y) ∧ ∀ y, ∑ x, A x y = 1 :=
  Matrix.mem_colStochasticSet_iff

/-- On square matrices, `IsColumnStochastic A` coincides with `Matrix.colStochastic ℝ X`. -/
theorem isColumnStochastic_iff_colStochastic [DecidableEq X] {A : Matrix X X ℝ} :
    IsColumnStochastic A ↔ A ∈ Matrix.colStochastic ℝ X :=
  Matrix.mem_colStochasticSet_same_iff

/-- Entrywise nonnegativity of a column-stochastic matrix. -/
theorem IsColumnStochastic.nonneg {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) (x : X) (y : Y) :
    0 ≤ A x y :=
  (isColumnStochastic_iff.mp hA).1 x y

/-- Unit column-sum property of a column-stochastic matrix. -/
theorem IsColumnStochastic.col_sum {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) (y : Y) :
    ∑ x, A x y = 1 :=
  (isColumnStochastic_iff.mp hA).2 y

/-- A column-stochastic matrix maps a probability distribution on `Y` to a probability distribution
on `X`. -/
theorem IsColumnStochastic.isProbDist_mulVec [Fintype Y] {A : Matrix X Y ℝ}
    (hA : IsColumnStochastic A) {q : Y → ℝ} (hq : IsProbDist q) :
    IsProbDist (A *ᵥ q) := by
  refine ⟨fun x ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hA.nonneg x y) (hq.1 y), ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  calc ∑ y, ∑ x, A x y * q y
      = ∑ y, (∑ x, A x y) * q y := by
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ y, q y := by simp [hA.col_sum]
    _ = 1 := hq.2

/-- The sum of the entries of `A *ᵥ v` equals the sum of the entries of `v` when `A` is
column-stochastic (`1ᵀ A v = 1ᵀ v`). -/
theorem IsColumnStochastic.sum_mulVec [Fintype Y] {A : Matrix X Y ℝ}
    (hA : IsColumnStochastic A) (v : Y → ℝ) :
    ∑ x, (A *ᵥ v) x = ∑ y, v y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  calc ∑ y, ∑ x, A x y * v y
      = ∑ y, (∑ x, A x y) * v y := by
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ y, v y := by simp [hA.col_sum]

/-- Entrywise multiplication by `diagDist P`. -/
@[simp]
theorem diagDist_mulVec [DecidableEq X] (P v : X → ℝ) (x : X) :
    (diagDist P *ᵥ v) x = P x * v x :=
  Matrix.mulVec_diagonal P v x

/-- Entrywise multiplication by `diagSqrt P`. -/
@[simp]
theorem diagSqrt_mulVec [DecidableEq X] (P v : X → ℝ) (x : X) :
    (diagSqrt P *ᵥ v) x = √(P x) * v x :=
  Matrix.mulVec_diagonal (sqrtVec P) v x

/-- Entrywise multiplication by `diagInvSqrt P`. -/
@[simp]
theorem diagInvSqrt_mulVec [DecidableEq X] (P v : X → ℝ) (x : X) :
    (diagInvSqrt P *ᵥ v) x = (√(P x))⁻¹ * v x :=
  Matrix.mulVec_diagonal (invSqrtVec P) v x

/-- `diagSqrt P * diagInvSqrt P = 1` when `P` is strictly positive. -/
theorem diagSqrt_mul_diagInvSqrt [DecidableEq X] {P : X → ℝ} (hP : IsStrictlyPositiveDist P) :
    diagSqrt P * diagInvSqrt P = 1 := by
  ext i j
  rw [diagSqrt, diagInvSqrt, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp [sqrtVec, invSqrtVec, Real.sqrt_ne_zero'.mpr (hP.pos i)]
  · simp [hij]

/-- `diagInvSqrt P * diagSqrt P = 1` when `P` is strictly positive. -/
theorem diagInvSqrt_mul_diagSqrt [DecidableEq X] {P : X → ℝ} (hP : IsStrictlyPositiveDist P) :
    diagInvSqrt P * diagSqrt P = 1 := by
  ext i j
  rw [diagSqrt, diagInvSqrt, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp [sqrtVec, invSqrtVec, Real.sqrt_ne_zero'.mpr (hP.pos i)]
  · simp [hij]

/-- Diagonal whitening identity $D_P^{1/2} \sqrt{P} = P$. -/
theorem diagSqrt_mulVec_sqrtVec [DecidableEq X] {P : X → ℝ} (hP : IsStrictlyPositiveDist P) :
    diagSqrt P *ᵥ sqrtVec P = P := by
  ext x
  simp [Real.mul_self_sqrt (hP.nonneg x)]

/-- Diagonal whitening identity $D_P^{-1/2} P = \sqrt{P}$. -/
theorem diagInvSqrt_mulVec_self [DecidableEq X] {P : X → ℝ} (hP : IsStrictlyPositiveDist P) :
    diagInvSqrt P *ᵥ P = sqrtVec P := by
  ext x
  rw [diagInvSqrt_mulVec, sqrtVec_apply]
  have hsq : P x = √(P x) * √(P x) := (Real.mul_self_sqrt (hP.nonneg x)).symm
  nth_rw 2 [hsq]
  rw [inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr (hP.pos x))]

/-- Unit Euclidean norm of $\sqrt{P}$ for any probability distribution $P$. -/
theorem norm_sq_sqrtVec {P : X → ℝ} (hP : IsProbDist P) :
    ‖WithLp.toLp 2 (sqrtVec P)‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ x, ‖sqrtVec P x‖ ^ 2
      = ∑ x, P x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, sqrtVec_apply, Real.sq_sqrt (hP.1 x)]
    _ = 1 := hP.2

end DistributionsAndMatrices

/-! ### Finite-alphabet divergences, $\alpha$-lift, and bridges to measure-theoretic carriers -/

section Divergences

variable {X : Type*} [Fintype X]

/-- Pearson $\chi^2$-divergence $\chi^2(P \Vert Q) = \sum_x (P(x) - Q(x))^2 / Q(x)$ between finite
distributions. -/
noncomputable def chiSqVec (P Q : X → ℝ) : ℝ :=
  ∑ x, (P x - Q x) ^ 2 / Q x

/-- Definitional expansion of `chiSqVec`. -/
theorem chiSqVec_def (P Q : X → ℝ) :
    chiSqVec P Q = ∑ x, (P x - Q x) ^ 2 / Q x :=
  rfl

/-- Nonnegativity of `chiSqVec P Q` when `Q` is strictly positive. -/
theorem chiSqVec_nonneg {Q : X → ℝ} (hQ : IsStrictlyPositiveDist Q) (P : X → ℝ) :
    0 ≤ chiSqVec P Q :=
  Finset.sum_nonneg fun x _ ↦ div_nonneg (sq_nonneg _) (hQ.nonneg x)

/-- Vanishing of `chiSqVec Q Q`. -/
@[simp]
theorem chiSqVec_self (Q : X → ℝ) : chiSqVec Q Q = 0 := by
  simp [chiSqVec]

/-- For strictly positive `Q`, `chiSqVec P Q = 0 ↔ P = Q`. -/
theorem chiSqVec_eq_zero_iff {Q : X → ℝ} (hQ : IsStrictlyPositiveDist Q) {P : X → ℝ} :
    chiSqVec P Q = 0 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ chiSqVec_self Q⟩
  have hterm : ∀ x ∈ (Finset.univ : Finset X), (P x - Q x) ^ 2 / Q x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ div_nonneg (sq_nonneg _) (hQ.nonneg x)).mp h
  ext x
  have hx := div_eq_zero_iff.mp (hterm x (Finset.mem_univ x))
  rcases hx with hsq | hQx
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · exact False.elim (hQ.ne_zero x hQx)

/-- Euclidean whitened norm identity $\chi^2(P \Vert Q) = \|D_Q^{-1/2}(P - Q)\|_2^2$. -/
theorem chiSqVec_eq_norm_sq [DecidableEq X] {Q : X → ℝ} (hQ : IsStrictlyPositiveDist Q)
    (P : X → ℝ) :
    chiSqVec P Q = ‖WithLp.toLp 2 (diagInvSqrt Q *ᵥ (P - Q))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, chiSqVec]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [WithLp.ofLp_toLp, diagInvSqrt_mulVec, Pi.sub_apply, Real.norm_eq_abs, sq_abs, mul_pow,
    inv_pow, Real.sq_sqrt (hQ.nonneg x), div_eq_inv_mul]

/-- Relative entropy (Kullback–Leibler divergence) $D(P \Vert Q) = \sum_x P(x) \log(P(x)/Q(x))$ on a
finite alphabet, defined directly via `InformationTheory.discreteKLDiv`. -/
noncomputable abbrev klDivVec (P Q : X → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv P Q

/-- Unfiltered sum expansion of `klDivVec`. -/
theorem klDivVec_def (P Q : X → ℝ) :
    klDivVec P Q = ∑ x, P x * Real.log (P x / Q x) :=
  InformationTheory.discreteKLDiv_eq_sum P Q

/-- The $\alpha$-power moment $\sum_x P_X(x) (P(x) / P_X(x))^\alpha$ appearing inside $\alpha$-lift
and Rényi divergence. -/
noncomputable def alphaLiftPow (P P_X : X → ℝ) (α : ℝ) : ℝ :=
  ∑ x, P_X x * (P x / P_X x) ^ α

/-- Definitional expansion of `alphaLiftPow`. -/
theorem alphaLiftPow_def (P P_X : X → ℝ) (α : ℝ) :
    alphaLiftPow P P_X α = ∑ x, P_X x * (P x / P_X x) ^ α :=
  rfl

/-- The $\alpha$-lift $\mathcal{L}^\alpha(X \to u) =
(\sum_x P_X(x) (P(x)/P_X(x))^\alpha)^{1/\alpha}$ from Eq. `\eqref{loc}`. -/
noncomputable def alphaLift (P P_X : X → ℝ) (α : ℝ) : ℝ :=
  (alphaLiftPow P P_X α) ^ (1 / α)

/-- Definitional expansion of `alphaLift`. -/
theorem alphaLift_def (P P_X : X → ℝ) (α : ℝ) :
    alphaLift P P_X α = (alphaLiftPow P P_X α) ^ (1 / α) :=
  rfl

/-- Point-wise Rényi divergence of order $\alpha$ between finite distributions:
$D_\alpha(P \Vert Q) = \frac{1}{\alpha - 1} \log \sum_x Q(x) (P(x)/Q(x))^\alpha$. -/
noncomputable def renyiDivVec (α : ℝ) (P Q : X → ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.log (alphaLiftPow P Q α)

/-- Definitional expansion of `renyiDivVec`. -/
theorem renyiDivVec_def (α : ℝ) (P Q : X → ℝ) :
    renyiDivVec α P Q = (α - 1)⁻¹ * Real.log (alphaLiftPow P Q α) :=
  rfl

/-- The worst-case lift (max-lift) $\max_x P(x) / P_X(x)$ discussed in Remark 1. -/
noncomputable def maxLift [Nonempty X] (P P_X : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ P x / P_X x)

/-- Finite probability measure $\sum_x P(x) \delta_x$ induced by a probability vector $P$ on `X`. -/
noncomputable def pmfMeasure [MeasurableSpace X] (P : X → ℝ) : Measure X :=
  ∑ x : X, ENNReal.ofReal (P x) • Measure.dirac x

/-- Evaluation of `pmfMeasure P` on a singleton `{x}`. -/
theorem pmfMeasure_apply_singleton [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : X → ℝ) (x : X) :
    pmfMeasure P {x} = ENNReal.ofReal (P x) := by
  classical
  simp [pmfMeasure, Measure.dirac_apply' _ (MeasurableSet.singleton x), Set.indicator_apply]

/-- Real-valued singleton measure `((pmfMeasure P).real {x}) = P x` for nonnegative `P`. -/
theorem pmfMeasure_real_singleton [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : X → ℝ} (hP : ∀ x, 0 ≤ P x) (x : X) :
    (pmfMeasure P).real {x} = P x := by
  rw [Measure.real, pmfMeasure_apply_singleton, ENNReal.toReal_ofReal (hP x)]

/-- Any `IsProbDist P` induces a probability measure `pmfMeasure P`. -/
theorem isProbabilityMeasure_pmfMeasure [MeasurableSpace X] {P : X → ℝ}
    (hP : IsProbDist P) :
    IsProbabilityMeasure (pmfMeasure P) := by
  constructor
  simp [pmfMeasure, Measure.dirac_apply' _ MeasurableSet.univ, hP.sum_ofReal]

/-- Bridge between `klDivVec` (`InformationTheory.discreteKLDiv`) and `InformationTheory.klDiv` on
finite spaces. -/
theorem ofReal_klDivVec_eq_klDiv [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsStrictlyPositiveDist Q) :
    ENNReal.ofReal (klDivVec P Q) =
      InformationTheory.klDiv (pmfMeasure P) (pmfMeasure Q) := by
  have : IsProbabilityMeasure (pmfMeasure P) := isProbabilityMeasure_pmfMeasure hP
  have : IsProbabilityMeasure (pmfMeasure Q) := isProbabilityMeasure_pmfMeasure hQ.1
  have hQ_ne : ∀ x : X, pmfMeasure Q {x} ≠ 0 := fun x ↦ by
    rw [pmfMeasure_apply_singleton]
    exact (ENNReal.ofReal_pos.mpr (hQ.pos x)).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne]
  congr 1
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right, klDivVec_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Measure.real_def, ← Measure.real_def, pmfMeasure_real_singleton hP.1 x,
    pmfMeasure_real_singleton hQ.nonneg x]

/-- Bridge between `chiSqVec` and `InformationTheory.chiSqDiv` on finite spaces. -/
theorem ofReal_chiSqVec_eq_chiSqDiv [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsStrictlyPositiveDist Q) :
    ENNReal.ofReal (chiSqVec P Q) =
      InformationTheory.chiSqDiv (pmfMeasure P) (pmfMeasure Q) := by
  have : IsProbabilityMeasure (pmfMeasure Q) := isProbabilityMeasure_pmfMeasure hQ.1
  have hQ_ne : ∀ x : X, pmfMeasure Q {x} ≠ 0 := fun x ↦ by
    rw [pmfMeasure_apply_singleton]
    exact (ENNReal.ofReal_pos.mpr (hQ.pos x)).ne'
  have hac : pmfMeasure P ≪ pmfMeasure Q :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_ne
  rw [InformationTheory.chiSqDiv_of_ac hac, lintegral_fintype, chiSqVec,
    ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (sq_nonneg _) (hQ.nonneg x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_ne x) (measure_ne_top _ _),
    pmfMeasure_apply_singleton, pmfMeasure_apply_singleton, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (hP.1 x), ENNReal.toReal_ofReal (hQ.nonneg x),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have hQx : Q x ≠ 0 := hQ.ne_zero x
  field_simp [hQx]

/-- Gibbs' inequality (nonnegativity of relative entropy): $0 \le D(P \Vert Q)$. -/
theorem klDivVec_nonneg {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsStrictlyPositiveDist Q) :
    0 ≤ klDivVec P Q :=
  InformationTheory.discreteKLDiv_nonneg hP.1 hQ.nonneg hP.2 hQ.sum_eq_one
    fun x hQx ↦ False.elim (hQ.ne_zero x hQx)

/-- Pinsker's $\ell_1$ inequality on finite probability distributions:
$\|P - Q\|_1^2 = (\sum_x |P(x) - Q(x)|)^2 \le 2 D(P \Vert Q)$, derived from
`TauCeti.two_mul_sq_measureReal_sub_le_klDiv`. -/
theorem sq_l1_sub_le_two_mul_klDivVec {P Q : X → ℝ}
    (hP : IsProbDist P) (hQ : IsStrictlyPositiveDist Q) :
    (∑ x, |P x - Q x|) ^ 2 ≤ 2 * klDivVec P Q := by
  classical
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (pmfMeasure P) := isProbabilityMeasure_pmfMeasure hP
  have : IsProbabilityMeasure (pmfMeasure Q) := isProbabilityMeasure_pmfMeasure hQ.1
  let S : Finset X := Finset.univ.filter (fun x ↦ Q x ≤ P x)
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := pmfMeasure P) (ν := pmfMeasure Q) (s := (S : Set X)) trivial
  rw [← ofReal_klDivVec_eq_klDiv hP hQ] at hpinsker
  have hle : 2 * ((pmfMeasure P).real (S : Set X) - (pmfMeasure Q).real (S : Set X)) ^ 2 ≤
      klDivVec P Q :=
    (ENNReal.ofReal_le_ofReal_iff (klDivVec_nonneg hP hQ)).mp hpinsker
  have hreal_eq : ∀ R : X → ℝ, (∀ x, 0 ≤ R x) →
      (pmfMeasure R).real (S : Set X) = ∑ x ∈ S, R x := by
    intro R hR
    rw [Measure.real, ← sum_measure_singleton (μ := pmfMeasure R) (s := S)]
    simp only [pmfMeasure_apply_singleton]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hR x),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ hR x)]
  rw [hreal_eq P hP.1, hreal_eq Q hQ.nonneg, ← Finset.sum_sub_distrib] at hle
  have hl1 : ∑ x, |P x - Q x| = 2 * ∑ x ∈ S, (P x - Q x) := by
    have hsplit_abs : ∑ x, |P x - Q x| =
        ∑ x ∈ S, |P x - Q x| + ∑ x ∈ Sᶜ, |P x - Q x| :=
      (Finset.sum_add_sum_compl S _).symm
    have hsplit_zero : (0 : ℝ) = ∑ x ∈ S, (P x - Q x) + ∑ x ∈ Sᶜ, (P x - Q x) := by
      rw [Finset.sum_add_sum_compl S, Finset.sum_sub_distrib, hP.2, hQ.sum_eq_one, sub_self]
    have hS_pos : ∑ x ∈ S, |P x - Q x| = ∑ x ∈ S, (P x - Q x) :=
      Finset.sum_congr rfl fun x hx ↦
        abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    have hSc_neg : ∑ x ∈ Sᶜ, |P x - Q x| = -∑ x ∈ Sᶜ, (P x - Q x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hlt : P x < Q x := not_le.mp (by simpa [S] using hx)
      exact abs_of_neg (sub_neg.mpr hlt)
    linarith
  rw [hl1]
  calc (2 * ∑ x ∈ S, (P x - Q x)) ^ 2
      = 2 * (2 * (∑ x ∈ S, (P x - Q x)) ^ 2) := by ring
    _ ≤ 2 * klDivVec P Q := mul_le_mul_of_nonneg_left hle zero_le_two

/-- Self-$\alpha$-lift power equals `1`. -/
theorem alphaLiftPow_self {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X) (α : ℝ) :
    alphaLiftPow P_X P_X α = 1 := by
  calc alphaLiftPow P_X P_X α
      = ∑ x, P_X x * 1 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [div_self (hPX.ne_zero x), Real.one_rpow]
    _ = 1 := by simp [hPX.sum_eq_one]

/-- Self-$\alpha$-lift equals `1`. -/
theorem alphaLift_self {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X) (α : ℝ) :
    alphaLift P_X P_X α = 1 := by
  rw [alphaLift, alphaLiftPow_self hPX, Real.one_rpow]

/-- For $\alpha > 1$, $\alphaLiftPow P P_X \alpha \ge 1$. -/
theorem one_le_alphaLiftPow {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α : ℝ} (hα : 1 < α) :
    1 ≤ alphaLiftPow P P_X α := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ α) := convexOn_rpow hα.le
  have hjensen := hconv.map_sum_le (t := Finset.univ) (w := P_X)
    (p := fun x ↦ P x / P_X x) (fun x _ ↦ hPX.nonneg x) hPX.sum_eq_one
    (fun x _ ↦ div_nonneg (hP.1 x) (hPX.nonneg x))
  have hsum : ∑ x, P_X x * (P x / P_X x) = 1 := by
    calc ∑ x, P_X x * (P x / P_X x)
        = ∑ x, P x := Finset.sum_congr rfl fun x _ ↦ mul_div_cancel₀ (P x) (hPX.ne_zero x)
      _ = 1 := hP.2
  simpa [alphaLiftPow, smul_eq_mul, hsum] using hjensen

/-- Strict positivity of `alphaLiftPow P P_X α` for $\alpha > 1$. -/
theorem alphaLiftPow_pos {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α : ℝ} (hα : 1 < α) :
    0 < alphaLiftPow P P_X α :=
  zero_lt_one.trans_le (one_le_alphaLiftPow hP hPX hα)

/-- Lower bound $\mathcal{L}^\alpha(P \Vert P_X) \ge 1$ for $\alpha > 1$. -/
theorem one_le_alphaLift {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α : ℝ} (hα : 1 < α) :
    1 ≤ alphaLift P P_X α := by
  rw [alphaLift]
  exact Real.one_le_rpow (one_le_alphaLiftPow hP hPX hα) (by positivity)

/-- Strict positivity of `alphaLift P P_X α` for $\alpha > 1$. -/
theorem alphaLift_pos {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α : ℝ} (hα : 1 < α) :
    0 < alphaLift P P_X α :=
  zero_lt_one.trans_le (one_le_alphaLift hP hPX hα)

/-- Exponentiation identity $(\mathcal{L}^\alpha(P \Vert P_X))^\alpha = \alphaLiftPow P P_X \alpha$
for $\alpha > 1$. -/
theorem alphaLift_rpow_eq_alphaLiftPow {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α : ℝ} (hα : 1 < α) :
    alphaLift P P_X α ^ α = alphaLiftPow P P_X α := by
  rw [alphaLift, ← Real.rpow_mul (alphaLiftPow_pos hP hPX hα).le,
    one_div_mul_cancel (zero_lt_one.trans hα).ne', Real.rpow_one]

/-- Bridge between finite-alphabet `renyiDivVec` and canonical `InformationTheory.renyiDiv`
(via `InformationTheory.hellingerIntegral`) for order $\alpha > 1$ and strictly positive $Q$. -/
theorem ofReal_renyiDivVec_eq_renyiDiv [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsStrictlyPositiveDist Q) {α : ℝ} (hα : 1 < α) :
    ENNReal.ofReal (renyiDivVec α P Q) =
      InformationTheory.renyiDiv (ENNReal.ofReal α) (pmfMeasure P) (pmfMeasure Q) := by
  have : IsProbabilityMeasure (pmfMeasure P) := isProbabilityMeasure_pmfMeasure hP
  have : IsProbabilityMeasure (pmfMeasure Q) := isProbabilityMeasure_pmfMeasure hQ.1
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [InformationTheory.renyiDiv_ofReal hα0 hα.ne']
  have hQne : ∀ x : X, pmfMeasure Q {x} ≠ 0 := fun x ↦ by
    rw [pmfMeasure_apply_singleton]
    exact (ENNReal.ofReal_pos.mpr (hQ.pos x)).ne'
  have hH : InformationTheory.hellingerIntegral α (pmfMeasure P) (pmfMeasure Q) =
      ENNReal.ofReal (alphaLiftPow P Q α) := by
    rw [InformationTheory.hellingerIntegral_fintype_of_one_lt (pmfMeasure P) hα,
      ite_eq_left (fun x hx ↦ absurd hx (hQne x))]
    have hfilt : Finset.univ.filter (fun x : X ↦ 0 < pmfMeasure Q {x}) = Finset.univ := by
      ext x; simp [pos_iff_ne_zero, hQne x]
    rw [hfilt, alphaLiftPow_def, ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
      mul_nonneg (hQ.nonneg x) (Real.rpow_nonneg (div_nonneg (hP.1 x) (hQ.nonneg x)) α))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pmfMeasure_apply_singleton, pmfMeasure_apply_singleton]
    have hp1 : ENNReal.ofReal (P x) ^ α = ENNReal.ofReal (P x ^ α) :=
      (ENNReal.ofReal_rpow_of_nonneg (hP.1 x) hα0.le)
    have hq1 : ENNReal.ofReal (Q x) ^ (1 - α) = ENNReal.ofReal (Q x ^ (1 - α)) :=
      (ENNReal.ofReal_rpow_of_pos (hQ.pos x))
    rw [hp1, hq1, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hP.1 x) α)]
    congr 1
    rcases (hP.1 x).eq_or_lt with hPx0 | hPx_pos
    · simp [← hPx0, Real.zero_rpow hα0.ne']
    · rw [Real.div_rpow (hP.1 x) (hQ.nonneg x), Real.rpow_sub (hQ.pos x), Real.rpow_one]
      have hQa_ne : Q x ^ α ≠ 0 := (Real.rpow_pos_of_pos (hQ.pos x) α).ne'
      field_simp [hQa_ne, hQ.ne_zero x]
  have hH_pos : 0 < alphaLiftPow P Q α := alphaLiftPow_pos hP hQ hα
  rw [hH, ENNReal.log_ofReal_of_pos hH_pos, renyiDivVec_def, ← EReal.coe_mul,
    EReal.toENNReal, ite_eq_right (EReal.coe_ne_top _), EReal.toReal_coe]

/-- **Remark 1 (Max-lift upper bound)**: for any $\alpha > 1$, $\mathcal{L}^\alpha(X \to u)$ is
bounded above by the worst-case lift $\max_x P(x)/P_X(x)$. -/
theorem alphaLift_le_maxLift [Nonempty X] {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α : ℝ} (hα : 1 < α) :
    alphaLift P P_X α ≤ maxLift P P_X := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hM_nonneg : 0 ≤ maxLift P P_X := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (div_nonneg (hP.1 x₀) (hPX.nonneg x₀)).trans
      (Finset.le_sup' (fun x ↦ P x / P_X x) (Finset.mem_univ x₀))
  have hpow : alphaLiftPow P P_X α ≤ maxLift P P_X ^ α := by
    calc alphaLiftPow P P_X α
        ≤ ∑ x, P_X x * maxLift P P_X ^ α := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hPX.nonneg x)
            exact Real.rpow_le_rpow (div_nonneg (hP.1 x) (hPX.nonneg x))
              (Finset.le_sup' (fun y ↦ P y / P_X y) (Finset.mem_univ x)) hα0.le
      _ = (∑ x, P_X x) * maxLift P P_X ^ α := (Finset.sum_mul _ _ _).symm
      _ = maxLift P P_X ^ α := by rw [hPX.sum_eq_one, one_mul]
  calc alphaLift P P_X α
      ≤ (maxLift P P_X ^ α) ^ (1 / α) :=
          Real.rpow_le_rpow (alphaLiftPow_pos hP hPX hα).le hpow (by positivity)
    _ = maxLift P P_X := by
          rw [← Real.rpow_mul hM_nonneg, mul_one_div_cancel hα0.ne', Real.rpow_one]

/-- **Remark 1 (Max-lift limit as $\alpha \to \infty$)**: for strictly positive prior $P_X$ on a
nonempty finite alphabet, $\lim_{\alpha \to \infty} \mathcal{L}^\alpha(P \Vert P_X) =
\max_x P(x)/P_X(x)$. -/
theorem tendsto_alphaLift_atTop_maxLift [Nonempty X] {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) :
    Tendsto (alphaLift P P_X) atTop (nhds (maxLift P P_X)) := by
  obtain ⟨x₀, _, hx₀_max⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset X).Nonempty)
      (fun x ↦ P x / P_X x)
  have hM_eq : maxLift P P_X = P x₀ / P_X x₀ := hx₀_max
  have hM_pos : 0 < maxLift P P_X := by
    have hsum1 : ∑ x, P_X x * (P x / P_X x) = 1 := by
      calc ∑ x, P_X x * (P x / P_X x) = ∑ x, P x :=
            Finset.sum_congr rfl fun x _ ↦ mul_div_cancel₀ _ (hPX.ne_zero x)
        _ = 1 := hP.2
    have hle : ∑ x, P_X x * (P x / P_X x) ≤ ∑ x, P_X x * maxLift P P_X :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun y ↦ P y / P_X y) (Finset.mem_univ x)) (hPX.nonneg x)
    rw [← Finset.sum_mul, hPX.sum_eq_one, one_mul] at hle
    exact zero_lt_one.trans_le (hsum1 ▸ hle)
  have hPX₀_pos : 0 < P_X x₀ := hPX.pos x₀
  have h_lower (α : ℝ) (hα : 1 < α) :
      P_X x₀ ^ (1 / α) * maxLift P P_X ≤ alphaLift P P_X α := by
    have hα0 : 0 < α := zero_lt_one.trans hα
    have hterm : P_X x₀ * maxLift P P_X ^ α ≤ alphaLiftPow P P_X α := by
      rw [hM_eq, alphaLiftPow_def]
      exact Finset.single_le_sum (fun x _ ↦
        mul_nonneg (hPX.nonneg x) (Real.rpow_nonneg (div_nonneg (hP.1 x) (hPX.nonneg x)) α))
        (Finset.mem_univ x₀)
    have hpow := Real.rpow_le_rpow (mul_nonneg hPX₀_pos.le (Real.rpow_nonneg hM_pos.le α))
      hterm (by positivity : 0 ≤ 1 / α)
    rw [Real.mul_rpow hPX₀_pos.le (Real.rpow_nonneg hM_pos.le α),
      ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one] at hpow
    exact hpow
  have h_inv_zero : Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h_lhs_lim : Tendsto (fun α : ℝ ↦ P_X x₀ ^ (1 / α) * maxLift P P_X) atTop
      (nhds (maxLift P P_X)) := by
    have hrpow : Tendsto (fun α : ℝ ↦ P_X x₀ ^ (1 / α)) atTop (nhds (P_X x₀ ^ (0 : ℝ))) :=
      (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hPX₀_pos.ne')).tendsto.comp
        h_inv_zero
    simpa using hrpow.mul_const (maxLift P P_X)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lhs_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact h_lower α hα
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact alphaLift_le_maxLift hP hPX hα

end Divergences

end Papers.arxiv_2610_13685
