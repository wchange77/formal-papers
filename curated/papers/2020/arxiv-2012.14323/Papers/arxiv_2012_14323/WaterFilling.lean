module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Xie, Minquan Cheng, Yongbing Zhang,
   "Freshness-Optimal Caching for Information Updating Systems with Limited Cache Storage
   Capacity", arXiv:2012.14323 (v1), https://arxiv.org/abs/2012.14323v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Water-Filling Resource Allocation and Karush–Kuhn–Tucker Optimality

Formalizes the continuous separable hyperbolic resource-allocation subproblem, its representation
as a canonical `Optimization.NonlinearProgram`, Karush–Kuhn–Tucker global optimality and
uniqueness, and the coordinatewise water-filling threshold formula from `arXiv:2012.14323v1`.

## Main declarations

- `Papers.arxiv_2012_14323.allocObjective`, `IsBudgetFeasible`, `allocProgram`: separable
  hyperbolic resource-allocation subproblem formulated as an `Optimization.NonlinearProgram`.
- `Papers.arxiv_2012_14323.IsWaterFillingKKT`, `isKKTPoint_allocProgram_of_isWaterFillingKKT`:
  water-filling KKT conditions and bridge to `Optimization.NonlinearProgram.IsKKTPoint`.
- `Papers.arxiv_2012_14323.allocObjective_le_of_isWaterFillingKKT`,
  `eq_of_isWaterFillingKKT_of_pos`, `eq_max_of_isWaterFillingKKT`: global optimality, uniqueness,
  and coordinatewise water-filling max characterization of KKT points.

## Source correspondence

Source file: `Freshness-2020-12-25.tex` (`arXiv:2012.14323v1`):

- Section III.C: `allocObjective`, `IsBudgetFeasible`, `allocProgram`,
  `allocProgram_isFeasible_iff`.
- Appendix A (–): `IsWaterFillingKKT`,
  `allocObjective_le_of_isWaterFillingKKT`, `eq_of_isWaterFillingKKT_of_pos`,
  `eq_max_of_isWaterFillingKKT`, `isKKTPoint_allocProgram_of_isWaterFillingKKT`.

## Formalization Notes

None in the KKT characterization itself (`eq_max_of_isWaterFillingKKT` proves eq. (16) for any KKT
multiplier `0 < δ`); see `README.md#formalization-notes` for active-set pruning when solving
for `δ` and probability weighting in the full network problem.
-/

public section

noncomputable section

open scoped BigOperators
open Optimization

namespace Papers.arxiv_2012_14323

section WaterFillingKKT

variable {S : Type*} [Fintype S]

/-- Weighted separable allocation objective $\sum_{j \in S} c_j \frac{x_j}{x_j + s_j}$. -/
def allocObjective (c s x : S → ℝ) : ℝ :=
  ∑ j : S, c j * (x j / (x j + s j))

/-- Unfolding formula for `allocObjective`. -/
theorem allocObjective_def (c s x : S → ℝ) :
    allocObjective c s x = ∑ j : S, c j * (x j / (x j + s j)) := by rfl

/-- Primal budget feasibility on `S → ℝ`: $x_j \ge 0$ for all $j$ and $\sum_{j \in S} x_j \le G$. -/
def IsBudgetFeasible (G : ℝ) (x : S → ℝ) : Prop :=
  (∀ j : S, 0 ≤ x j) ∧ ∑ j : S, x j ≤ G

/-- Unfolding formula for `IsBudgetFeasible`. -/
theorem isBudgetFeasible_def (G : ℝ) (x : S → ℝ) :
    IsBudgetFeasible G x = ((∀ j : S, 0 ≤ x j) ∧ ∑ j : S, x j ≤ G) := by rfl

@[simp, grind =]
lemma isBudgetFeasible_iff {G : ℝ} {x : S → ℝ} :
    IsBudgetFeasible G x ↔ (∀ j : S, 0 ≤ x j) ∧ ∑ j : S, x j ≤ G := by rfl

/-- Separable hyperbolic allocation problem packaged as a canonical
`Optimization.NonlinearProgram` minimizing `-allocObjective c s x` subject to
$G - \sum_j x_j \ge 0$ and $x_j \ge 0$. -/
def allocProgram (c s : S → ℝ) (G : ℝ) : NonlinearProgram (S → ℝ) Empty (Option S) where
  obj x := -allocObjective c s x
  eqCon := Empty.elim
  ineqCon
    | none => fun x ↦ G - ∑ j : S, x j
    | some j => fun x ↦ x j

/-- `NonlinearProgram.IsFeasible` for `allocProgram` coincides with `IsBudgetFeasible`. -/
theorem allocProgram_isFeasible_iff (c s : S → ℝ) (G : ℝ) (x : S → ℝ) :
    (allocProgram c s G).IsFeasible x ↔ IsBudgetFeasible G x := by
  rw [NonlinearProgram.isFeasible_iff, isBudgetFeasible_iff]
  constructor
  · intro ⟨_, hineq⟩
    refine ⟨fun j ↦ hineq (some j), ?_⟩
    have h0 : 0 ≤ G - ∑ j : S, x j := hineq none
    linarith
  · intro ⟨hnn, hsum⟩
    refine ⟨fun i ↦ Empty.elim i, ?_⟩
    rintro (_ | j)
    · change 0 ≤ G - ∑ j : S, x j
      linarith
    · exact hnn j

/-- Water-filling Karush–Kuhn–Tucker optimality conditions with dual budget multiplier `δ`. -/
def IsWaterFillingKKT (c s : S → ℝ) (G : ℝ) (x : S → ℝ) (δ : ℝ) : Prop :=
  IsBudgetFeasible G x ∧
  0 ≤ δ ∧
  δ * (G - ∑ j : S, x j) = 0 ∧
  (∀ j : S, c j * s j / (x j + s j) ^ 2 ≤ δ) ∧
  (∀ j : S, 0 < x j → c j * s j / (x j + s j) ^ 2 = δ)

/-- Unfolding formula for `IsWaterFillingKKT`. -/
theorem isWaterFillingKKT_def (c s : S → ℝ) (G : ℝ) (x : S → ℝ) (δ : ℝ) :
    IsWaterFillingKKT c s G x δ =
      (IsBudgetFeasible G x ∧
       0 ≤ δ ∧
       δ * (G - ∑ j : S, x j) = 0 ∧
       (∀ j : S, c j * s j / (x j + s j) ^ 2 ≤ δ) ∧
       (∀ j : S, 0 < x j → c j * s j / (x j + s j) ^ 2 = δ)) := by rfl

@[simp, grind =]
lemma isWaterFillingKKT_iff {c s : S → ℝ} {G : ℝ} {x : S → ℝ} {δ : ℝ} :
    IsWaterFillingKKT c s G x δ ↔
      IsBudgetFeasible G x ∧
      0 ≤ δ ∧
      δ * (G - ∑ j : S, x j) = 0 ∧
      (∀ j : S, c j * s j / (x j + s j) ^ 2 ≤ δ) ∧
      (∀ j : S, 0 < x j → c j * s j / (x j + s j) ^ 2 = δ) := by rfl

/-- Exact concave tangent remainder identity for $r \mapsto c \frac{r}{r + s}$. -/
private lemma coord_tangent_identity {c s x y : ℝ} (hx : x + s ≠ 0) (hy : y + s ≠ 0) :
    c * (y / (y + s)) - c * (x / (x + s)) =
      (c * s / (x + s) ^ 2) * (y - x) -
        c * s * (y - x) ^ 2 / ((x + s) ^ 2 * (y + s)) := by
  field_simp [hx, hy]
  ring

/-- Every `IsWaterFillingKKT` point is a global maximizer of `allocObjective c s` over
`IsBudgetFeasible G`. -/
theorem allocObjective_le_of_isWaterFillingKKT {c s : S → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hs : ∀ j, 0 < s j) {G : ℝ} {x y : S → ℝ} {δ : ℝ}
    (hkkt : IsWaterFillingKKT c s G x δ) (hy : IsBudgetFeasible G y) :
    allocObjective c s y ≤ allocObjective c s x := by
  obtain ⟨hx, hδ, _, hle_δ, heq_δ⟩ := hkkt
  have hterm : ∀ j : S,
      c j * (y j / (y j + s j)) - c j * (x j / (x j + s j)) ≤ δ * (y j - x j) := by
    intro j
    have hxs : 0 < x j + s j := by linarith [hx.1 j, hs j]
    have hys : 0 < y j + s j := by linarith [hy.1 j, hs j]
    rw [coord_tangent_identity hxs.ne' hys.ne']
    have hrem : 0 ≤ c j * s j * (y j - x j) ^ 2 / ((x j + s j) ^ 2 * (y j + s j)) := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (hc j) (hs j).le) (sq_nonneg _)
      · exact mul_nonneg (sq_nonneg _) hys.le
    rcases eq_or_lt_of_le (hx.1 j) with hx0 | hxpos
    · have hyx : 0 ≤ y j - x j := by linarith [hy.1 j]
      have hlin : (c j * s j / (x j + s j) ^ 2) * (y j - x j) ≤ δ * (y j - x j) :=
        mul_le_mul_of_nonneg_right (hle_δ j) hyx
      linarith
    · rw [heq_δ j hxpos]
      linarith
  have hsum : allocObjective c s y - allocObjective c s x ≤
      δ * (∑ j : S, y j - ∑ j : S, x j) := by
    rw [allocObjective_def, allocObjective_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  have hbud : δ * (∑ j : S, y j - ∑ j : S, x j) ≤ 0 := by
    have hleG : δ * (∑ j : S, y j - G) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδ (by linarith [hy.2])
    linarith
  linarith

/-- When all weights `c j` are strictly positive, any two `IsWaterFillingKKT` points coincide. -/
theorem eq_of_isWaterFillingKKT_of_pos {c s : S → ℝ}
    (hc : ∀ j, 0 < c j) (hs : ∀ j, 0 < s j) {G : ℝ} {x y : S → ℝ} {δ₁ δ₂ : ℝ}
    (hkkt₁ : IsWaterFillingKKT c s G x δ₁) (hkkt₂ : IsWaterFillingKKT c s G y δ₂) :
    x = y := by
  have hobj : allocObjective c s y = allocObjective c s x :=
    le_antisymm (allocObjective_le_of_isWaterFillingKKT (fun j ↦ (hc j).le) hs hkkt₁ hkkt₂.1)
      (allocObjective_le_of_isWaterFillingKKT (fun j ↦ (hc j).le) hs hkkt₂ hkkt₁.1)
  obtain ⟨hx, hδ, _, hle_δ, heq_δ⟩ := hkkt₁
  have hterm_le : ∀ j : S,
      c j * (y j / (y j + s j)) - c j * (x j / (x j + s j)) ≤ δ₁ * (y j - x j) := by
    intro j
    have hxs : 0 < x j + s j := by linarith [hx.1 j, hs j]
    have hys : 0 < y j + s j := by linarith [hkkt₂.1.1 j, hs j]
    rw [coord_tangent_identity hxs.ne' hys.ne']
    have hrem : 0 ≤ c j * s j * (y j - x j) ^ 2 / ((x j + s j) ^ 2 * (y j + s j)) := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (hc j).le (hs j).le) (sq_nonneg _)
      · exact mul_nonneg (sq_nonneg _) hys.le
    rcases eq_or_lt_of_le (hx.1 j) with hx0 | hxpos
    · have hyx : 0 ≤ y j - x j := by linarith [hkkt₂.1.1 j]
      have hlin : (c j * s j / (x j + s j) ^ 2) * (y j - x j) ≤ δ₁ * (y j - x j) :=
        mul_le_mul_of_nonneg_right (hle_δ j) hyx
      linarith
    · rw [heq_δ j hxpos]
      linarith
  have hsum_eq :
      ∑ j : S, (c j * (y j / (y j + s j)) - c j * (x j / (x j + s j))) =
        ∑ j : S, δ₁ * (y j - x j) := by
    refine le_antisymm (Finset.sum_le_sum fun j _ ↦ hterm_le j) ?_
    have hzero1 : ∑ j : S, (c j * (y j / (y j + s j)) - c j * (x j / (x j + s j))) = 0 := by
      rw [Finset.sum_sub_distrib, ← allocObjective_def, ← allocObjective_def, hobj, sub_self]
    have hnonpos2 : ∑ j : S, δ₁ * (y j - x j) ≤ 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have hleG : δ₁ * (∑ j : S, y j - G) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hδ (by linarith [hkkt₂.1.2])
      linarith
    linarith
  have hterm_eq : ∀ j : S,
      c j * (y j / (y j + s j)) - c j * (x j / (x j + s j)) = δ₁ * (y j - x j) := by
    intro j
    by_contra hne
    have hlt : c j * (y j / (y j + s j)) - c j * (x j / (x j + s j)) < δ₁ * (y j - x j) :=
      lt_of_le_of_ne (hterm_le j) hne
    have hstrict := Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨j, Finset.mem_univ j, hlt⟩
    linarith
  ext j
  have hj := hterm_eq j
  have hxs : 0 < x j + s j := by linarith [hx.1 j, hs j]
  have hys : 0 < y j + s j := by linarith [hkkt₂.1.1 j, hs j]
  rw [coord_tangent_identity hxs.ne' hys.ne'] at hj
  have hlin : (c j * s j / (x j + s j) ^ 2) * (y j - x j) ≤ δ₁ * (y j - x j) := by
    rcases eq_or_lt_of_le (hx.1 j) with hx0 | hxpos
    · exact mul_le_mul_of_nonneg_right (hle_δ j) (by linarith [hkkt₂.1.1 j])
    · rw [heq_δ j hxpos]
  have hrem0 : c j * s j * (y j - x j) ^ 2 / ((x j + s j) ^ 2 * (y j + s j)) ≤ 0 := by linarith
  have hnum0 : c j * s j * (y j - x j) ^ 2 ≤ 0 :=
    (div_nonpos_iff.mp hrem0).resolve_left (fun h ↦ by
      have : 0 < (x j + s j) ^ 2 * (y j + s j) := mul_pos (sq_pos_of_pos hxs) hys
      linarith) |>.1
  have hsq0 : (y j - x j) ^ 2 = 0 := by
    have hcs : 0 < c j * s j := mul_pos (hc j) (hs j)
    nlinarith [sq_nonneg (y j - x j)]
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm

/-- Every `IsWaterFillingKKT` point with strictly positive budget multiplier `0 < δ` satisfies
the coordinatewise water-filling formula $x_j = \max(\sqrt{c_j s_j} / \sqrt{\delta} - s_j, 0)$. -/
theorem eq_max_of_isWaterFillingKKT {c s : S → ℝ}
    (hs : ∀ j, 0 < s j) {G : ℝ} {x : S → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hkkt : IsWaterFillingKKT c s G x δ) (j : S) :
    x j = max (Real.sqrt (c j * s j) / Real.sqrt δ - s j) 0 := by
  have hxs : 0 < x j + s j := by linarith [hkkt.1.1 j, hs j]
  have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  rcases eq_or_lt_of_le (hkkt.1.1 j) with hx0 | hxpos
  · rw [← hx0]
    symm
    apply max_eq_right
    have hle := hkkt.2.2.2.1 j
    rw [← hx0, zero_add, div_le_iff₀ (sq_pos_of_pos (hs j))] at hle
    have hsq_eq : δ * s j ^ 2 = (Real.sqrt δ * s j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [hsq_eq] at hle
    have hrt := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (mul_nonneg hsqδ.le (hs j).le)] at hrt
    have hdiv : Real.sqrt (c j * s j) / Real.sqrt δ ≤ s j :=
      (div_le_iff₀ hsqδ).mpr (by linarith)
    linarith
  · have heq := hkkt.2.2.2.2 j hxpos
    rw [div_eq_iff (pow_ne_zero 2 hxs.ne')] at heq
    have hsq_eq : δ * (x j + s j) ^ 2 = (Real.sqrt δ * (x j + s j)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [hsq_eq] at heq
    have hrt := congrArg Real.sqrt heq
    rw [Real.sqrt_sq (mul_nonneg hsqδ.le hxs.le)] at hrt
    have hval : Real.sqrt (c j * s j) / Real.sqrt δ - s j = x j := by
      rw [hrt]
      field_simp [hsqδ.ne']
      ring
    rw [hval, max_eq_left hxpos.le]

/-- Bridge from `IsWaterFillingKKT` to `Optimization.NonlinearProgram.IsKKTPoint` on
`allocProgram c s G`. -/
theorem isKKTPoint_allocProgram_of_isWaterFillingKKT {c s : S → ℝ}
    (hs : ∀ j, 0 < s j) {G : ℝ} {x : S → ℝ} {δ : ℝ}
    (hkkt : IsWaterFillingKKT c s G x δ) :
    (allocProgram c s G).IsKKTPoint x Empty.elim
      (fun o : Option S ↦ Option.elim o δ fun j ↦ δ - c j * s j / (x j + s j) ^ 2) := by
  rw [NonlinearProgram.isKKTPoint_iff]
  refine ⟨(allocProgram_isFeasible_iff c s G x).mpr hkkt.1, ?_, ?_, ?_⟩
  · rintro (_ | j)
    · exact hkkt.2.1
    · change 0 ≤ δ - c j * s j / (x j + s j) ^ 2
      linarith [hkkt.2.2.2.1 j]
  · rintro (_ | j)
    · exact hkkt.2.2.1
    · change (δ - c j * s j / (x j + s j) ^ 2) * x j = 0
      rcases eq_or_lt_of_le (hkkt.1.1 j) with hx0 | hxpos
      · simp [← hx0]
      · rw [hkkt.2.2.2.2 j hxpos, sub_self, zero_mul]
  · ext v
    let proj : S → (S → ℝ) →L[ℝ] ℝ :=
      fun j ↦ ContinuousLinearMap.proj (R := ℝ) (ι := S) (φ := fun _ ↦ ℝ) j
    have hproj_fd : ∀ j : S, HasFDerivAt (fun y : S → ℝ ↦ y j) (proj j) x :=
      fun j ↦ hasFDerivAt_apply j x
    have hobj : HasFDerivAt (allocProgram c s G).obj
        (-(∑ j : S, (c j * s j / (x j + s j) ^ 2) • proj j)) x := by
      have hcoord : ∀ j : S,
          HasFDerivAt (fun y : S → ℝ ↦ c j * (y j / (y j + s j)))
            ((c j * s j / (x j + s j) ^ 2) • proj j) x := by
        intro j
        have hxs : x j + s j ≠ 0 := by linarith [hkkt.1.1 j, hs j]
        have h1 : HasDerivAt (fun t : ℝ ↦ c j * (t / (t + s j)))
            (c j * s j / (x j + s j) ^ 2) (x j) := by
          have hd : HasDerivAt (fun t : ℝ ↦ t / (t + s j))
              ((1 * (x j + s j) - x j * 1) / (x j + s j) ^ 2) (x j) :=
            (hasDerivAt_id (x j)).div ((hasDerivAt_id (x j)).add_const (s j)) hxs
          convert hd.const_mul (c j) using 1
          field_simp [hxs]
          ring
        have hcomp : HasFDerivAt ((fun t : ℝ ↦ c j * (t / (t + s j))) ∘ (fun y : S → ℝ ↦ y j))
            ((c j * s j / (x j + s j) ^ 2) • proj j) x :=
          h1.comp_hasFDerivAt x (hproj_fd j)
        exact hcomp
      have hsum : HasFDerivAt (fun y : S → ℝ ↦ ∑ j ∈ Finset.univ, c j * (y j / (y j + s j)))
          (∑ j ∈ Finset.univ, (c j * s j / (x j + s j) ^ 2) • proj j) x :=
        HasFDerivAt.fun_sum fun j _ ↦ hcoord j
      exact hsum.neg
    have hineq0 : HasFDerivAt ((allocProgram c s G).ineqCon none)
        (-(∑ j : S, proj j)) x := by
      have hsum : HasFDerivAt (fun y : S → ℝ ↦ ∑ j ∈ Finset.univ, y j)
          (∑ j ∈ Finset.univ, proj j) x :=
        HasFDerivAt.fun_sum fun j _ ↦ hproj_fd j
      exact hsum.const_sub G
    have hineqJ : ∀ j : S, HasFDerivAt ((allocProgram c s G).ineqCon (some j))
        (proj j) x := fun j ↦ hproj_fd j
    rw [hobj.fderiv]
    have hproj : ∀ j : S, fderiv ℝ ((allocProgram c s G).ineqCon (some j)) x v = v j := fun j ↦ by
      rw [(hineqJ j).fderiv]
      simp [proj]
    simp only [sub_apply, neg_apply, sum_apply, smul_apply, Empty.elim, Fintype.sum_option,
      Option.elim, smul_eq_mul]
    rw [hineq0.fderiv]
    simp only [Fintype.sum_empty, sub_zero, add_apply, smul_apply, neg_apply,
      sum_apply, proj, ContinuousLinearMap.proj_apply, smul_eq_mul, hproj,
      zero_apply]
    have hexp :
        ∑ j : S, (δ - c j * s j / (x j + s j) ^ 2) * v j =
          δ * ∑ j : S, v j - ∑ j : S, c j * s j / (x j + s j) ^ 2 * v j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith

end WaterFillingKKT

end Papers.arxiv_2012_14323
