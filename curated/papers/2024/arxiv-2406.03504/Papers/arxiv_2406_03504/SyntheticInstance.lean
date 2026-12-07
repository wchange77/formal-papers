module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theo Guyard, Cédric Herzet, Clément Elvira,
   Ayşe-Nur Arslan, "A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized
   Problems", arXiv:2406.03504 (v1), https://arxiv.org/abs/2406.03504v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03504.DepthTightness
public import Papers.arxiv_2406_03504.MIP
public import Papers.arxiv_2406_03504.PenaltyBiconjugates
public import Papers.arxiv_2406_03504.TreeExpansion

/-!
# Sequential vs. Simultaneous Pruning and Concrete Synthetic Instance

Comparison of sequential standard branch-and-bound relaxation pruning (Figure 1,
`sections/bnb.tex:10–18`, `figures/bnb.tex`) vs. single-step simultaneous dual-screening expansion
(Figure 2, `sections/screening.tex:195–196`, `figures/bnb_scr.tex`), plus a
concrete Section 4.1 least-squares-plus-big-$M$ synthetic instance ($m = 2, n = 2$,
`sections/numerics.tex:28–42`) establishing joint non-vacuity of the main primal, MIP,
simultaneous-screening, and depth-$L$ critical-index theorems in `arXiv:2406.03504v1`.

## Main declarations

* `Papers.arxiv_2406_03504.figure1_std_bnb_vs_figure2_screening`: sequential pruning vs.
  simultaneous `expandTree` at $\nu_0$.
* `Papers.arxiv_2406_03504.synthetic_l0_unique_minimizer_and_optimalVal`: `(H₁)`–`(H₄)`,
  unique global minimizer $\mathbf{x}^\star = (2, 0)$, $p^\star = 1$, and `mipBoxOptimalVal = 1`.
* `Papers.arxiv_2406_03504.synthetic_simultaneous_screening_nonvacuous`: two-sided dual screening
  at $\nu_0$ with $\mathbf{u} = (3/4, 0)$, $\mathcal{I}_0^{\nu_0} = \{0\}$,
  $\mathcal{I}_1^{\nu_0} = \{1\}$, and surviving leaf $(\{1\}, \{0\}, \emptyset)$.
* `Papers.arxiv_2406_03504.synthetic_critical_depth_nonvacuous`: strict gap
  $r^{\mu_0} \le 31/16 < p^{\mu_0}$ and `notMem_region_of_exists_critical_depth`
  (`sections/proofs.tex:58–88`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

/-! ### 1. Sequential relaxation pruning vs. simultaneous screening expansion -/

section Figure1VsFigure2

/-- Sequential biconjugate-relaxation pruning across two branching steps versus single-step
simultaneous expansion at the root node: `nodeRelaxVal` at the root never exceeds any valid upper
bound `pBar` on `l0OptimalVal`, and when `pBar` lies strictly below `nodeRelaxVal` on the nonzero
children at distinct indices `i₀` and `i₁`, every global minimizer of `l0PrimalObj` is excluded
from both nonzero child regions and lies in the surviving zero-fixed region from `expandTree`. -/
theorem figure1_std_bnb_vs_figure2_screening {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (h : ℝ → EReal) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) {pBar : EReal}
    (hUB : l0OptimalVal f A lam h ≤ pBar) :
    let ν₀ := BnBNode.root n
    let ν₁ := ν₀.childZero i₀ (by simp [ν₀]); let ν₂ := ν₀.childOne i₀ (by simp [ν₀])
    let ν₃ := ν₁.childZero i₁ (by simp [ν₁, ν₀, hne.symm])
    let ν₄ := ν₁.childOne i₁ (by simp [ν₁, ν₀, hne.symm])
    nodeRelaxVal f A lam h ν₀ ≤ pBar ∧
      (pBar < nodeRelaxVal f A lam h ν₂ → pBar < nodeRelaxVal f A lam h ν₄ →
        (∀ ⦃xStar : EuclideanSpace ℝ (Fin n)⦄,
          IsMinOn (l0PrimalObj f A lam h) Set.univ xStar →
            xStar ∉ ν₂.region ∧ xStar ∉ ν₄.region ∧ xStar ∈ ν₃.region) ∧
        expandTree ν₀ ∅ {i₀, i₁} [i₀, i₁] = ⟨some ν₃, [ν₂, ν₄]⟩) := by
  intro ν₀ ν₁ ν₂ ν₃ ν₄
  obtain ⟨hexp, -, -, -, hpart⟩ := figure2_bnb_scr_example n hne
  refine ⟨nodeRelaxVal_root_le_of_le hUB, fun hprune₂ hprune₄ ↦ ⟨fun xStar hmin ↦ ?_, hexp⟩⟩
  have hx₂ := notMem_region_of_pruning_test hUB
    (nodeRelaxVal_le_nodeOptimalVal f A lam h ν₂) hprune₂ hmin
  have hx₄ := notMem_region_of_pruning_test hUB
    (nodeRelaxVal_le_nodeOptimalVal f A lam h ν₄) hprune₄ hmin
  rcases hpart ▸ (by simp [ν₀] : xStar ∈ ν₀.region) with (hx₃ | hx₂') | hx₄'
  exacts [⟨hx₂, hx₄, hx₃⟩, absurd hx₂' hx₂, absurd hx₄' hx₄]
end Figure1VsFigure2

/-! ### 2. Concrete two-dimensional synthetic instance ($m = 2, n = 2$) -/

section SyntheticInstance

private abbrev synObs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]

private lemma toEuclideanLin_one_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) x = x := by ext j; simp
private lemma matrixCol_one_inner {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ⟪matrixCol (1 : Matrix (Fin m) (Fin m) ℝ) i, u⟫_ℝ = u i := by
  rw [← toEuclideanLin_transpose_apply, Matrix.transpose_one, toEuclideanLin_one_apply]
private lemma norm_sq_fin2 (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma inner_fin2 (z w : EuclideanSpace ℝ (Fin 2)) : ⟪z, w⟫_ℝ = z 0 * w 0 + z 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma ite_zero_one_ne_bot (t : ℝ) :
    (if t = 0 then ((0 : ℝ) : EReal) else ((1 : ℝ) : EReal)) ≠ ⊥ := by
  split_ifs <;> [exact EReal.zero_ne_bot; exact EReal.coe_one ▸ EReal.coe_ne_bot 1]
private lemma l0ScalarReg_syn_ne_bot (t : ℝ) : l0ScalarReg 1 (boxPenalty 2) t ≠ ⊥ := by
  rw [l0ScalarReg_def, ne_eq, EReal.add_eq_bot_iff, not_or]
  exact ⟨ite_zero_one_ne_bot t, boxPenalty_ne_bot 2 t⟩

private lemma l0PrimalObj_syn_eq_top_of_not_bdd {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ¬(|x 0| ≤ 2 ∧ |x 1| ≤ 2)) :
    l0PrimalObj (leastSquaresLoss synObs) 1 1 (boxPenalty 2) x = ⊤ := by
  rw [l0PrimalObj_def, l0RegFunc_eq_sum_l0ScalarReg, Fin.sum_univ_two]
  have hreg_top : l0ScalarReg 1 (boxPenalty 2) (x 0) + l0ScalarReg 1 (boxPenalty 2) (x 1) = ⊤ := by
    by_cases hx0 : |x 0| ≤ 2
    · rw [show l0ScalarReg 1 (boxPenalty 2) (x 1) = ⊤ by
        rw [l0ScalarReg_def, boxPenalty_of_lt_abs (lt_of_not_ge fun h1 ↦ hx ⟨hx0, h1⟩),
          EReal.add_top_of_ne_bot (ite_zero_one_ne_bot _)],
        EReal.add_top_of_ne_bot (l0ScalarReg_syn_ne_bot (x 0))]
    · rw [show l0ScalarReg 1 (boxPenalty 2) (x 0) = ⊤ by
        rw [l0ScalarReg_def, boxPenalty_of_lt_abs (lt_of_not_ge hx0),
          EReal.add_top_of_ne_bot (ite_zero_one_ne_bot _)],
        EReal.top_add_of_ne_bot (l0ScalarReg_syn_ne_bot (x 1))]
  rw [hreg_top, EReal.add_top_of_ne_bot (leastSquaresLoss_ne_bot _ _)]

private lemma l0PrimalObj_syn_eq_coe_of_bdd {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : |x 0| ≤ 2) (hx1 : |x 1| ≤ 2) :
    l0PrimalObj (leastSquaresLoss synObs) 1 1 (boxPenalty 2) x =
      (((1 / 2 : ℝ) * ((2 - x 0) ^ 2 + (x 1) ^ 2) +
        (if x 0 = 0 then 0 else 1) + (if x 1 = 0 then 0 else 1) : ℝ) : EReal) := by
  have hite (t : ℝ) : (if t = 0 then ((0 : ℝ) : EReal) else ((1 : ℝ) : EReal)) =
      (((if t = 0 then (0 : ℝ) else 1) : ℝ) : EReal) := by split_ifs <;> rfl
  rw [l0PrimalObj_def, toEuclideanLin_one_apply, leastSquaresLoss_def, norm_sq_fin2,
    l0RegFunc_eq_sum_l0ScalarReg, Fin.sum_univ_two, l0ScalarReg_def, l0ScalarReg_def,
    boxPenalty_of_abs_le hx0, boxPenalty_of_abs_le hx1, add_zero, add_zero, hite, hite,
    ← EReal.coe_add, ← EReal.coe_add]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_sub, neg_sq]; congr 1; ring

private lemma l0PrimalObj_syn_ge_one_and_unique (x : EuclideanSpace ℝ (Fin 2)) :
    (1 : EReal) ≤ l0PrimalObj (leastSquaresLoss synObs) 1 1 (boxPenalty 2) x ∧
      (l0PrimalObj (leastSquaresLoss synObs) 1 1 (boxPenalty 2) x ≤ 1 → x = synObs) := by
  have hgt {r : ℝ} (h : 1 < r) : 1 ≤ r ∧ (r ≤ 1 → x = synObs) :=
    ⟨h.le, fun hle ↦ absurd hle (not_le_of_gt h)⟩
  by_cases hbdd : |x 0| ≤ 2 ∧ |x 1| ≤ 2
  · rw [l0PrimalObj_syn_eq_coe_of_bdd hbdd.1 hbdd.2, ← EReal.coe_one, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff]
    by_cases hz0 : x 0 = 0 <;> by_cases hz1 : x 1 = 0 <;> simp only [hz0, hz1, ↓reduceIte]
    · exact hgt (by norm_num)
    · exact hgt (by nlinarith [sq_nonneg (x 1)])
    · refine ⟨by nlinarith [sq_nonneg (2 - x 0)], fun hle ↦ ?_⟩
      have hx0_eq : x 0 = 2 := by nlinarith [sq_nonneg (2 - x 0)]
      ext i; fin_cases i <;> simp [hx0_eq, hz1]
    · exact hgt (by nlinarith [sq_nonneg (2 - x 0), sq_nonneg (x 1)])
  · rw [l0PrimalObj_syn_eq_top_of_not_bdd hbdd]
    exact ⟨le_top, fun hle ↦ absurd hle (not_le_of_gt (EReal.coe_lt_top 1))⟩

private lemma l0PrimalObj_syn_at_obs :
    l0PrimalObj (leastSquaresLoss synObs) 1 1 (boxPenalty 2) synObs = 1 := by
  rw [l0PrimalObj_syn_eq_coe_of_bdd (by simp) (by simp)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

/-- Joint regularity and primal/mixed-integer optimality on the two-dimensional least-squares and
box-penalty instance with identity dictionary, observation `(2, 0)`, unit sparsity weight, and box
radius `2`: both functionals lie in `InGamma0`, `0` is an accumulation point of the bounded domain
of `boxPenalty 2`, `xStar = (2, 0)` is the unique global minimizer of `l0PrimalObj` with unit
sparsity count, and `l0OptimalVal` and `mipBoxOptimalVal` both equal `1`. -/
theorem synthetic_l0_unique_minimizer_and_optimalVal :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let f := leastSquaresLoss y; let h := boxPenalty 2
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    InGamma0 f ∧ (∀ z, f z ≠ ⊤) ∧ InGamma0 h ∧
      AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}) ∧ h 0 = 0 ∧ (∃ B : ℝ, ∀ t : ℝ, h t ≠ ⊤ → |t| ≤ B) ∧
      IsMinOn (l0PrimalObj f A 1 h) Set.univ xStar ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), l0PrimalObj f A 1 h x ≤ 1 → x = xStar) ∧
      EuclideanSpace.l0Norm xStar = 1 ∧ l0OptimalVal f A 1 h = 1 ∧
      mipBoxOptimalVal y A 1 2 = 1 := by
  intro y A f h xStar
  have hmin : IsMinOn (l0PrimalObj f A 1 h) Set.univ xStar := isMinOn_univ_iff.mpr fun x ↦ by
    simpa only [f, A, h, xStar, y, l0PrimalObj_syn_at_obs] using
      (l0PrimalObj_syn_ge_one_and_unique x).1
  have hopt : l0OptimalVal f A 1 h = 1 := le_antisymm
    ((l0OptimalVal_le f A 1 h xStar).trans_eq l0PrimalObj_syn_at_obs)
    (by rw [l0OptimalVal_def]; exact le_iInf fun x ↦ (l0PrimalObj_syn_ge_one_and_unique x).1)
  have hl0 : EuclideanSpace.l0Norm xStar = 1 := by
    classical
    rw [EuclideanSpace.l0Norm_def, show (Finset.univ.filter fun i : Fin 2 ↦ xStar i ≠ 0) = {0} by
      ext i; fin_cases i <;> simp [xStar], Finset.card_singleton]
  refine ⟨inGamma0_leastSquaresLoss y, leastSquaresLoss_ne_top y,
    inGamma0_boxPenalty (by norm_num), accPt_zero_dom_boxPenalty (by norm_num),
    boxPenalty_zero_of_nonneg (by norm_num), ⟨2, fun t ht ↦ ?_⟩,
    hmin, fun x hx ↦ (l0PrimalObj_syn_ge_one_and_unique x).2 hx, hl0, hopt,
    (mipBoxOptimalVal_eq_l0OptimalVal y A (by norm_num) (by norm_num)).trans hopt⟩
  have hm : t ∈ {s : ℝ | boxPenalty 2 s ≠ ⊤} := ht; rwa [setOf_boxPenalty_ne_top] at hm

/-- Simultaneous two-sided dual screening and tree-expansion non-vacuity at the root node on the
two-dimensional least-squares and box-penalty instance: for upper bound `pBar = 9 / 8`, primal
iterate `xHat = (5 / 4, 0)`, and subdifferential dual iterate `u = (3 / 4, 0)`, the root dual
value equals `23 / 32`, the screening pivots evaluate to `1 / 2` and `1`, the zero-branch and
nonzero-branch pruning sets are `{0}` and `{1}`, and `expandTree` prunes two subtrees while
returning the leaf `({1}, {0}, ∅)` containing `xStar = (2, 0)`. -/
theorem synthetic_simultaneous_screening_nonvacuous :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let f := leastSquaresLoss y; let h := boxPenalty 2
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let ν₀ : BnBNode 2 := BnBNode.root 2; let pBar : EReal := ((9 / 8 : ℝ) : EReal)
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 4, 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
    l0OptimalVal f A 1 h < pBar ∧
      -u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f
        (Matrix.toEuclideanLin A xHat) ∧
      nodeDualFunc f A 1 h ν₀ u = ((23 / 32 : ℝ) : EReal) ∧
      pivotZero h 1 ⟪matrixCol A 0, u⟫_ℝ = ((1 / 2 : ℝ) : EReal) ∧
      pivotOne h 1 ⟪matrixCol A 1, u⟫_ℝ = 1 ∧
      prunedZeroSet f A 1 h ν₀ u pBar = {0} ∧ prunedOneSet f A 1 h ν₀ u pBar = {1} ∧
      (prunedZeroSet f A 1 h ν₀ u pBar).Nonempty ∧ (prunedOneSet f A 1 h ν₀ u pBar).Nonempty ∧
      Disjoint (prunedZeroSet f A 1 h ν₀ u pBar) (prunedOneSet f A 1 h ν₀ u pBar) ∧
      (expandTree ν₀ (prunedZeroSet f A 1 h ν₀ u pBar)
        (prunedOneSet f A 1 h ν₀ u pBar) [0, 1]).2.length = 2 ∧
      ∃ νLeaf : BnBNode 2,
        (expandTree ν₀ (prunedZeroSet f A 1 h ν₀ u pBar)
          (prunedOneSet f A 1 h ν₀ u pBar) [0, 1]).surviving = some νLeaf ∧
        νLeaf.sZero = {1} ∧ νLeaf.sOne = {0} ∧ νLeaf.sFree = ∅ ∧ xStar ∈ νLeaf.region := by
  intro y A f h xStar ν₀ pBar xHat u
  have hh : InGamma0 h := inGamma0_boxPenalty (by norm_num)
  have hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}) := accPt_zero_dom_boxPenalty (by norm_num)
  have hh0 : h 0 = 0 := boxPenalty_zero_of_nonneg (by norm_num)
  have hUB_lt : l0OptimalVal f A 1 h < pBar := by
    rw [synthetic_l0_unique_minimizer_and_optimalVal.2.2.2.2.2.2.2.2.2.1, ← EReal.coe_one]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hfconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (-u) =
      ((-39 / 32 : ℝ) : EReal) := by
    rw [fenchelConjugate_leastSquaresLoss, inner_fin2, norm_neg, norm_sq_fin2]
    simp only [PiLp.neg_apply, y, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num
  have hsubdiff : -u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f
      (Matrix.toEuclideanLin A xHat) := by
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, toEuclideanLin_one_apply, hfconj]
    change leastSquaresLoss y xHat + ((-39 / 32 : ℝ) : EReal) =
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) xHat (-u) : ℝ) : EReal)
    rw [leastSquaresLoss_def, norm_sq_fin2, innerₗ_apply_apply, inner_fin2, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    simp only [PiLp.sub_apply, PiLp.neg_apply, y, xHat, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hcol0 : ⟪matrixCol A 0, u⟫_ℝ = 3 / 4 := by rw [matrixCol_one_inner]; simp [u]
  have hcol1 : ⟪matrixCol A 1, u⟫_ℝ = 0 := by rw [matrixCol_one_inner]; simp [u]
  have hconj0 : TauCeti.fenchelConjugate (innerₗ ℝ) h (3 / 4) = ((3 / 2 : ℝ) : EReal) := by
    rw [fenchelConjugate_boxPenalty (by norm_num)]; norm_num
  have hconj1 : TauCeti.fenchelConjugate (innerₗ ℝ) h 0 = 0 := by
    rw [fenchelConjugate_boxPenalty (by norm_num)]; norm_num
  have hpiv0_0 : pivotZero h 1 ⟪matrixCol A 0, u⟫_ℝ = ((1 / 2 : ℝ) : EReal) := by
    rw [hcol0, pivotZero_def, hconj0, ← EReal.coe_sub, ← EReal.coe_zero,
      max_eq_right (EReal.coe_le_coe_iff.mpr (by norm_num))]; norm_num
  have hpiv0_1 : pivotZero h 1 ⟪matrixCol A 1, u⟫_ℝ = 0 := by
    rw [hcol1, pivotZero_def, hconj1, zero_sub, ← EReal.coe_neg, ← EReal.coe_zero,
      max_eq_left (EReal.coe_le_coe_iff.mpr (by norm_num))]
  have hpiv1_0 : pivotOne h 1 ⟪matrixCol A 0, u⟫_ℝ = 0 := by
    rw [hcol0, pivotOne_def, hconj0, ← EReal.coe_sub, ← EReal.coe_zero,
      max_eq_left (EReal.coe_le_coe_iff.mpr (by norm_num))]
  have hpiv1_1 : pivotOne h 1 ⟪matrixCol A 1, u⟫_ℝ = 1 := by
    rw [hcol1, pivotOne_def, hconj1, sub_zero, EReal.coe_one, max_eq_right zero_le_one]
  have hdual : nodeDualFunc f A 1 h ν₀ u = ((23 / 32 : ℝ) : EReal) := by
    rw [nodeDualFunc_eq_sub_sum f A 1 hh hacc hh0 ν₀ u, hfconj]; simp only [ν₀, BnBNode.root_sOne,
      BnBNode.root_sFree, Finset.sum_empty, zero_add, Fin.sum_univ_two, hpiv0_0, hpiv0_1, add_zero,
      ← EReal.coe_neg, ← EReal.coe_sub]; norm_num
  have hpz : prunedZeroSet f A 1 h ν₀ u pBar = {0} := by
    ext i; rw [mem_prunedZeroSet_iff, Finset.mem_singleton]
    have hfree : i ∈ ν₀.sFree := by simp [ν₀]
    simp only [hfree, exists_true_left]; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [nodeDualFunc_childZero_eq f A 1 hh hacc hh0 ν₀ hfree u
        (by rw [hcol0, hconj0]; exact EReal.coe_ne_top _), hdual, hpiv0_0, ← EReal.coe_add]
      simp only [pBar, EReal.coe_lt_coe_iff]; norm_num
    · rw [nodeDualFunc_childZero_eq f A 1 hh hacc hh0 ν₀ hfree u
        (by rw [hcol1, hconj1]; exact EReal.zero_ne_top), hdual, hpiv0_1, add_zero]
      simp only [pBar, EReal.coe_lt_coe_iff, Fin.one_eq_zero_iff]; norm_num
  have hpo : prunedOneSet f A 1 h ν₀ u pBar = {1} := by
    ext i; rw [mem_prunedOneSet_iff, Finset.mem_singleton]
    have hfree : i ∈ ν₀.sFree := by simp [ν₀]
    simp only [hfree, exists_true_left]; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [nodeDualFunc_childOne_eq f A 1 hh hacc hh0 ν₀ hfree u, hdual, hpiv1_0, add_zero]
      simp only [pBar, EReal.coe_lt_coe_iff, Fin.zero_eq_one_iff]; norm_num
    · rw [nodeDualFunc_childOne_eq f A 1 hh hacc hh0 ν₀ hfree u, hdual, hpiv1_1, ← EReal.coe_one,
        ← EReal.coe_add]; simp only [pBar, EReal.coe_lt_coe_iff]; norm_num
  have h0_free : (0 : Fin 2) ∈ ν₀.sFree := by simp [ν₀]
  let ν₁ := ν₀.childOne 0 h0_free; have h1_free : (1 : Fin 2) ∈ ν₁.sFree := by simp [ν₁, ν₀]
  let νLeaf := ν₁.childZero 1 h1_free
  have hexp : expandTree ν₀ {0} {1} [0, 1] =
      ⟨some νLeaf, [ν₀.childZero 0 h0_free, ν₁.childOne 1 h1_free]⟩ := by
    rw [expandTree_of_disjoint ν₀ (by decide) [0, 1], expandTreeLoop_cons, dite_eq_left h0_free,
      ite_eq_left (Finset.mem_singleton_self 0), List.nil_append, expandTreeLoop_cons,
      dite_eq_left h1_free, ite_eq_right (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))),
      ite_eq_left (Finset.mem_singleton_self 1), expandTreeLoop_nil]; rfl
  have hs0 : νLeaf.sZero = {1} := by ext j; fin_cases j <;> simp [νLeaf, ν₁, ν₀]
  have hs1 : νLeaf.sOne = {0} := by ext j; fin_cases j <;> simp [νLeaf, ν₁, ν₀]
  exact ⟨hUB_lt, hsubdiff, hdual, hpiv0_0, hpiv1_1, hpz, hpo,
    hpz ▸ Finset.singleton_nonempty 0, hpo ▸ Finset.singleton_nonempty 1,
    by rw [hpz, hpo]; decide, by rw [hpz, hpo, hexp]; rfl, νLeaf, by rw [hpz, hpo, hexp],
    hs0, hs1, by ext j; fin_cases j <;> simp [νLeaf, ν₁, ν₀],
    by rw [BnBNode.mem_region_iff, hs0, hs1]; simp [xStar]⟩

/-- Non-vacuity of the critical-depth pruning transition on the two-dimensional least-squares and
box-penalty instance: at the interior node `μ₀ = (∅, {1}, {0})` with upper bound `pBar' = 31 / 16`,
`nodeRelaxVal ≤ pBar'` (attaining `15 / 8` at `(3 / 2, 0)`) while `pBar' < nodeOptimalVal`, and
along a direct-successor chain from `μ₀`, `notMem_region_of_exists_critical_depth` produces a
critical transition index excluding every global minimizer (in particular `xStar`). -/
theorem synthetic_critical_depth_nonvacuous :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]; let xStar := y
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let f := leastSquaresLoss y; let h := boxPenalty 2
    let μ₀ : BnBNode 2 :=
      { sZero := ∅, sOne := {1}, sFree := {0}, disjoint_sZero_sOne := Finset.disjoint_empty_left _
        disjoint_sZero_sFree := Finset.disjoint_empty_left _
        disjoint_sOne_sFree := by decide, union_eq_univ := by decide }
    let pBar' : EReal := ((31 / 16 : ℝ) : EReal)
    let seq : Fin (μ₀.sFree.card + 1) → BnBNode 2 := fun k ↦
      if (k : ℕ) = 0 then μ₀ else μ₀.childOne 0 (Finset.mem_singleton_self 0)
    μ₀.sFree.Nonempty ∧ l0OptimalVal f A 1 h ≤ pBar' ∧
      nodeRelaxVal f A 1 h μ₀ ≤ pBar' ∧ pBar' < nodeOptimalVal f A 1 h μ₀ ∧
      seq 0 = μ₀ ∧ (∀ ℓ : Fin μ₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) ∧
      ∃ ℓc : Fin μ₀.sFree.card,
        nodeRelaxVal f A 1 h (seq ℓc.castSucc) ≤ pBar' ∧
        pBar' < nodeRelaxVal f A 1 h (seq ℓc.succ) ∧ xStar ∉ (seq ℓc.succ).region ∧
        (∀ ⦃k : Fin (μ₀.sFree.card + 1)⦄, ℓc.succ ≤ k →
          ∀ ⦃x : EuclideanSpace ℝ (Fin 2)⦄,
            IsMinOn (l0PrimalObj f A 1 h) Set.univ x → x ∉ (seq k).region) := by
  intro y xStar A f h μ₀ pBar' seq
  have hmain := synthetic_l0_unique_minimizer_and_optimalVal
  have hL : μ₀.sFree.Nonempty := Finset.singleton_nonempty 0
  have hUB' : l0OptimalVal f A 1 h ≤ pBar' := by
    rw [hmain.2.2.2.2.2.2.2.2.2.1, ← EReal.coe_one]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
  have hrelax : nodeRelaxVal f A 1 h μ₀ ≤ pBar' := by
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
    rw [nodeRelaxVal_def]; refine (iInf_le (nodeRelaxObj f A 1 h μ₀) w).trans ?_
    have hw0_mem : w 0 ∈ {t : ℝ | |t| ≤ 2} := by simp [w]; norm_num
    have hw1_abs : |w 1| ≤ 2 := by simp [w]
    have h0_not_s1 : (0 : Fin 2) ∉ μ₀.sOne := by decide
    rw [nodeRelaxObj_def, toEuclideanLin_one_apply]; dsimp only [f, h]
    rw [leastSquaresLoss_def, norm_sq_fin2,
      nodeBiconjRegFunc_boxPenalty (by norm_num) (by norm_num) μ₀ w, Fin.sum_univ_two]
    simp only [h0_not_s1, μ₀, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton,
      TauCeti.erealIndicator_of_mem hw0_mem, boxPenalty_of_abs_le hw1_abs, add_zero, zero_add]
    simp only [PiLp.sub_apply, y, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pBar']
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; norm_num
  have hideal : pBar' < nodeOptimalVal f A 1 h μ₀ := by
    refine (EReal.coe_lt_coe_iff.mpr (by norm_num : (31 / 16 : ℝ) < 2)).trans_le ?_
    rw [nodeOptimalVal_def]; refine le_iInf fun x ↦ ?_
    by_cases hmem : x ∈ μ₀.region
    · have hx1_ne : x 1 ≠ 0 := (BnBNode.mem_region_iff.mp hmem).2 1 (Finset.mem_singleton_self 1)
      rw [nodePrimalObj_def, nodeRegFunc_def, TauCeti.erealIndicator_of_mem hmem, add_zero,
        ← l0PrimalObj_def]
      by_cases hbdd : |x 0| ≤ 2 ∧ |x 1| ≤ 2
      · rw [l0PrimalObj_syn_eq_coe_of_bdd hbdd.1 hbdd.2, EReal.coe_le_coe_iff]
        simp only [hx1_ne, ↓reduceIte]; by_cases hz0 : x 0 = 0 <;> simp only [hz0, ↓reduceIte]
        · nlinarith [sq_nonneg (x 1)]
        · nlinarith [sq_nonneg (2 - x 0), sq_nonneg (x 1)]
      · rw [l0PrimalObj_syn_eq_top_of_not_bdd hbdd]; exact le_top
    · have hl0_bot : l0RegFunc 1 h x ≠ ⊥ := by
        rw [l0RegFunc_eq_sum_l0ScalarReg, Fin.sum_univ_two, ne_eq, EReal.add_eq_bot_iff, not_or]
        exact ⟨l0ScalarReg_syn_ne_bot _, l0ScalarReg_syn_ne_bot _⟩
      rw [nodePrimalObj_def, nodeRegFunc_def, TauCeti.erealIndicator_of_notMem hmem,
        EReal.add_top_of_ne_bot hl0_bot, EReal.add_top_of_ne_bot (leastSquaresLoss_ne_bot _ _)]
      exact le_top
  have h0_seq : seq 0 = μ₀ := by simp [seq]
  have hstep : ∀ ℓ : Fin μ₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ) := by
    intro ℓ
    have hℓ0 : (ℓ : ℕ) = 0 := Nat.lt_one_iff.mp (ℓ.isLt.trans_eq (Finset.card_singleton 0))
    rw [show seq ℓ.castSucc = μ₀ from ite_eq_left (by rw [Fin.val_castSucc, hℓ0]),
      show seq ℓ.succ = μ₀.childOne 0 (Finset.mem_singleton_self 0) from
        ite_eq_right (by rw [Fin.val_succ]; exact Nat.succ_ne_zero _)]
    exact μ₀.isDirectSuccessor_childOne 0 (Finset.mem_singleton_self 0)
  obtain ⟨ℓc, hle, hgt, htail⟩ := notMem_region_of_exists_critical_depth
    (inGamma0_leastSquaresLoss y) (leastSquaresLoss_ne_top y) A 1
    (inGamma0_boxPenalty (by norm_num)) (accPt_zero_dom_boxPenalty (by norm_num))
    (boxPenalty_zero_of_nonneg (by norm_num)) hL hUB' hrelax hideal h0_seq hstep
  exact ⟨hL, hUB', hrelax, hideal, h0_seq, hstep, ℓc, hle, hgt,
    htail le_rfl hmain.2.2.2.2.2.2.1, htail⟩

end SyntheticInstance
end Papers.arxiv_2406_03504
end
