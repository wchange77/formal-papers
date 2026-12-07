module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Akkerman, Julien Ferry, Théo Guyard,
   Thibaut Vidal, "PACE: Prune-And-Compress Ensemble Models", arXiv:2605.06278 (v1),
   https://arxiv.org/abs/2605.06278v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2605_06278.ColumnGeneration
public import Papers.arxiv_2605_06278.DecisionTreeCP
public import Papers.arxiv_2605_06278.IsolationForest

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Genuine-Carrier Boundary Witnesses for Column Generation and CP Separation

Boundary witnesses on `TreeLearner (Fin 1) Bool`, `IsolationTree (Fin 1)`, and `LinearProgramming`
carriers for Akkerman, Ferry, Guyard, and Vidal, *PACE: Prune-And-Compress Ensemble Models*
(`arXiv:2605.06278v1`), accompanying `README.md#formalization-notes`:
- `sections/introduction.tex` & `sections/framework.tex`: `argmax_vs_strict_pruning_counterexample`.
- `sections/outerloop.tex`:
  `pricing_degeneracy_counterexample`, `binary_pricing_unnormalized_counterexample`.
- `sections/supp-cg.tex`:
  `lp_dual_ge_unbounded_counterexample`, `inactive_learner_pos_reducedCost_counterexample`.
- `sections/innerloop.tex` & `sections/supp-oracle.tex`: `strict_separation_tie_counterexample`,
  `split_levels_only_discretization_counterexample`, `left_closed_interval_not_indistinguishable`.
-/

public section
open scoped ENNReal Matrix
namespace Papers.arxiv_2605_06278
open LinearProgramming

private def oneHotBool (b y : Bool) : ℝ := if y = b then 1 else 0
private lemma oneHotBool_nonneg (b y : Bool) : 0 ≤ oneHotBool b y := by
  simp only [oneHotBool]; split_ifs <;> norm_num
private lemma oneHotBool_binary (b y : Bool) :
    (oneHotBool b y = 0 ∨ oneHotBool b y = 1) ∧
      oneHotBool b true + oneHotBool b false = 1 := by cases b <;> cases y <;> simp [oneHotBool]
private lemma leafVal_nonneg_of_reaches {t : AxisTree (Fin 1) (Bool → ℝ)}
    (hreach : ∀ v : t.Leaf, ∃ x : Fin 1 → ℝ, t.ReachesLeaf x v)
    (heval : ∀ x y, 0 ≤ t.eval x y) (v : t.Leaf) (y : Bool) : 0 ≤ t.leafVal v y := by
  obtain ⟨x, hx⟩ := hreach v
  rw [AxisTree.eq_activeLeaf_of_reachesLeaf hx, t.leafVal_activeLeaf x]; exact heval x y

private noncomputable def stepTreeLearner (a : ℝ) (bL bR : Bool) : TreeLearner (Fin 1) Bool :=
  ⟨.branch 0 a (.leaf (oneHotBool bL)) (.leaf (oneHotBool bR)), leafVal_nonneg_of_reaches
    (by rintro (u | u); exacts [⟨![a], (AxisTree.reachesLeaf_branch_inl ..).mpr
          ⟨by simp, AxisTree.reachesLeaf_leaf ..⟩⟩,
        ⟨![a + 1], (AxisTree.reachesLeaf_branch_inr ..).mpr
          ⟨by simp, AxisTree.reachesLeaf_leaf ..⟩⟩])
    (fun _ y ↦ by simp only [AxisTree.eval_branch, AxisTree.eval_leaf]; split_ifs <;>
      exact oneHotBool_nonneg _ y)⟩

private noncomputable def bandTreeLearner (a b : ℝ) (hab : a < b) (b1 b2 b3 : Bool) :
    TreeLearner (Fin 1) Bool :=
  ⟨.branch 0 a (.leaf (oneHotBool b1))
      (.branch 0 b (.leaf (oneHotBool b2)) (.leaf (oneHotBool b3))),
    leafVal_nonneg_of_reaches (by
      rintro (u | u | u); exacts [
        ⟨![a], (AxisTree.reachesLeaf_branch_inl ..).mpr ⟨by simp, AxisTree.reachesLeaf_leaf ..⟩⟩,
        ⟨![(a + b) / 2], (AxisTree.reachesLeaf_branch_inr ..).mpr ⟨by simp; linarith,
          (AxisTree.reachesLeaf_branch_inl ..).mpr ⟨by simp; linarith,
            AxisTree.reachesLeaf_leaf ..⟩⟩⟩,
        ⟨![b + 1], (AxisTree.reachesLeaf_branch_inr ..).mpr ⟨by simp; linarith,
          (AxisTree.reachesLeaf_branch_inr ..).mpr ⟨by simp, AxisTree.reachesLeaf_leaf ..⟩⟩⟩])
      (fun _ y ↦ by simp only [AxisTree.eval_branch, AxisTree.eval_leaf]; split_ifs <;>
        exact oneHotBool_nonneg _ y)⟩

private lemma isSupportedNonneg_single {X Y : Type*} {ens : Set (Learner X Y)} {h : Learner X Y}
    (hh : h ∈ ens) {c : ℝ} (hc : 0 ≤ c) : IsSupportedNonneg ens (Finsupp.single h c) := by
  classical exact isSupportedNonneg_iff.mpr ⟨fun _ m ↦
    Finset.mem_singleton.mp (Finsupp.support_single_subset m) ▸ hh,
    fun _ ↦ by rw [Finsupp.single_apply]; split_ifs <;> [exact hc; exact le_rfl]⟩
private lemma isSupportedNonneg_add {X Y : Type*} {ens : Set (Learner X Y)}
    {w₁ w₂ : Learner X Y →₀ ℝ} (h₁ : IsSupportedNonneg ens w₁) (h₂ : IsSupportedNonneg ens w₂) :
    IsSupportedNonneg ens (w₁ + w₂) := by
  classical exact isSupportedNonneg_iff.mpr ⟨fun _ m ↦ (Finset.mem_union.mp
    (Finsupp.support_add m)).elim (fun hm ↦ h₁.support_subset hm) (fun hm ↦ h₂.support_subset hm),
    fun h ↦ add_nonneg (h₁.nonneg h) (h₂.nonneg h)⟩

/-! ### 1. Column-generation pricing under primal degeneracy -/

private def cgSample : Fin 4 → (Fin 1 → ℝ) := ![![1], ![2], ![3], ![4]]
private lemma cgSample_injective : Function.Injective cgSample := fun i j hij ↦ by
  have h0 := congrFun hij 0; fin_cases i <;> fin_cases j <;> simp [cgSample] at h0 ⊢
private def cgXo : Finset (Fin 1 → ℝ) := Finset.univ.map ⟨cgSample, cgSample_injective⟩
private abbrev cgY0 : (Fin 1 → ℝ) → Bool := fun _ ↦ true
private noncomputable def cgActiveEquiv : Fin 4 ≃ ActiveConstraint cgXo Bool cgY0 where
  toFun i := ⟨(⟨cgSample i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩, false),
    Bool.false_ne_true⟩
  invFun p := if p.1.1.1 0 ≤ 1 then 0 else if p.1.1.1 0 ≤ 2 then 1 else if p.1.1.1 0 ≤ 3 then 2
    else 3
  left_inv i := by fin_cases i <;> norm_num [cgSample]
  right_inv := by
    rintro ⟨⟨⟨x, hx⟩, y⟩, hy⟩; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
    simp only [Function.Embedding.coeFn_mk] at hi; subst hi
    cases y <;> [skip; exact False.elim (hy rfl)]; fin_cases i <;> apply Subtype.ext <;>
      norm_num [cgSample]

private noncomputable def cgTree : Fin 4 → TreeLearner (Fin 1) Bool :=
  ![bandTreeLearner 2 3 (by norm_num) true false true,
    bandTreeLearner 1 2 (by norm_num) true false true,
    bandTreeLearner 1 3 (by norm_num) false true false, stepTreeLearner 3 true false]
private lemma cgTree_score_diff (k i : Fin 4) :
    (cgTree k).toLearner.score (cgSample i) true -
      (cgTree k).toLearner.score (cgSample i) false =
      match k, i with
      | 0, 2 => -1 | 0, _ => 1 | 1, 1 => -1 | 1, _ => 1
      | 2, 0 => -1 | 2, 3 => -1 | 2, _ => 1 | 3, 3 => -1 | 3, _ => 1 := by
  fin_cases k <;> fin_cases i <;>
    norm_num [cgTree, cgSample, bandTreeLearner, stepTreeLearner, oneHotBool]
private lemma cgTree_toLearner_injective :
    Function.Injective (fun k : Fin 4 ↦ (cgTree k).toLearner) := fun k₁ k₂ heq ↦ by
  have hd (i : Fin 4) : (cgTree k₁).toLearner.score (cgSample i) true -
      (cgTree k₁).toLearner.score (cgSample i) false =
      (cgTree k₂).toLearner.score (cgSample i) true -
        (cgTree k₂).toLearner.score (cgSample i) false := by dsimp only at heq; rw [heq]
  fin_cases k₁ <;> fin_cases k₂ <;>
    first
    | rfl
    | solve | (have h := hd 0; rw [cgTree_score_diff, cgTree_score_diff] at h; norm_num at h)
    | solve | (have h := hd 1; rw [cgTree_score_diff, cgTree_score_diff] at h; norm_num at h)
    | solve | (have h := hd 2; rw [cgTree_score_diff, cgTree_score_diff] at h; norm_num at h)
private lemma cg_reducedCost (v : ActiveConstraint cgXo Bool cgY0 → ℝ) (k : Fin 4) :
    learnerReducedCost cgXo cgY0 v (cgTree k).toLearner = 1 - ∑ i : Fin 4, v (cgActiveEquiv i) *
      ((cgTree k).toLearner.score (cgSample i) true -
        (cgTree k).toLearner.score (cgSample i) false) :=
  (learnerReducedCost_def _ _ _ _).trans (congrArg (1 - ·)
    (Fintype.sum_equiv cgActiveEquiv _ _ fun _ ↦ by simp [cgActiveEquiv]).symm)

/-- **Pricing statement discrepancy witness under primal degeneracy** (`\label{prop:pricing}`,
`sections/outerloop.tex`, lines 35–49): on `Xo = {![1], ![2], ![3], ![4]}`, `w₀` is `(P)`-feasible
and `(R)`-optimal on `ens = {h₁, h₂, h₃}` (`ℓ(ens) = 3`), optimal dual `vStar` gives
`minReducedCost = -2 < 0` uniquely at `h₄`, yet `ℓ(insert h₄ ens) = 3 = ℓ(ens)` and
`improvingLearnerSet Xo y₀ family ens = ∅`. -/
theorem pricing_degeneracy_counterexample :
    ∃ (Xo : Finset (Fin 1 → ℝ)) (h₁ h₂ h₃ h₄ : TreeLearner (Fin 1) Bool)
      (ens family : Finset (Learner (Fin 1 → ℝ) Bool)) (hne : family.Nonempty)
      (w₀ : Learner (Fin 1 → ℝ) Bool →₀ ℝ) (vStar : ActiveConstraint Xo Bool (fun _ ↦ true) → ℝ),
      (Xo : Set (Fin 1 → ℝ)) = {![1], ![2], ![3], ![4]} ∧
      (∀ h ∈ ({h₁, h₂, h₃, h₄} : Set (TreeLearner (Fin 1) Bool)), ∀ x y,
        (h.toLearner.score x y = 0 ∨ h.toLearner.score x y = 1) ∧
          h.toLearner.score x true + h.toLearner.score x false = 1) ∧
      (ens : Set _) = {h₁.toLearner, h₂.toLearner, h₃.toLearner} ∧
      (family : Set _) = insert h₄.toLearner (ens : Set _) ∧
      w₀ = Finsupp.single h₁.toLearner 1 + Finsupp.single h₂.toLearner 1 +
        Finsupp.single h₃.toLearner 1 ∧
      IsL0PruningFeasible (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) w₀ ∧
      IsL1RelaxationOptimal (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) w₀ ∧
      l1OptimalValue (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) = 3 ∧
      IsIneqDualOptimal (ensembleLPMatrix Xo (fun _ ↦ true) ens) 1 1 vStar ∧
      (∀ p, vStar p = if p.1.1.1 = ![4] then 0 else 1) ∧
      minReducedCost Xo (fun _ ↦ true) family hne vStar = -2 ∧
      learnerReducedCost Xo (fun _ ↦ true) vStar h₄.toLearner =
        minReducedCost Xo (fun _ ↦ true) family hne vStar ∧
      (∀ h ∈ family, learnerReducedCost Xo (fun _ ↦ true) vStar h =
        minReducedCost Xo (fun _ ↦ true) family hne vStar → h = h₄.toLearner) ∧
      l1OptimalValue (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (insert h₄.toLearner (ens : Set _)) = 3 ∧
      h₄.toLearner ∉
        improvingLearnerSet (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (family : Set _) (ens : Set _) ∧
      improvingLearnerSet (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (family : Set _) (ens : Set _) =
        ∅ := by
  classical
  let ens : Finset _ := {(cgTree 0).toLearner, (cgTree 1).toLearner, (cgTree 2).toLearner}
  let family : Finset _ := insert (cgTree 3).toLearner ens
  have hne : family.Nonempty := Finset.insert_nonempty _ _
  let w₀ := Finsupp.single (cgTree 0).toLearner (1 : ℝ) +
    Finsupp.single (cgTree 1).toLearner 1 + Finsupp.single (cgTree 2).toLearner 1
  let vStar (p : ActiveConstraint cgXo Bool cgY0) : ℝ := if cgActiveEquiv.symm p = 3 then 0 else 1
  let vAlt (p : ActiveConstraint cgXo Bool cgY0) : ℝ := if cgActiveEquiv.symm p = 0 then 0 else 1
  have hvStar_rc (k : Fin 4) :
      learnerReducedCost cgXo cgY0 vStar (cgTree k).toLearner = if k = 3 then -2 else 0 := by
    rw [cg_reducedCost, Fin.sum_univ_four]
    simp only [vStar, Equiv.symm_apply_apply, cgTree_score_diff]; fin_cases k <;> norm_num
  have hvAlt_rc (k : Fin 4) : learnerReducedCost cgXo cgY0 vAlt (cgTree k).toLearner = 0 := by
    rw [cg_reducedCost, Fin.sum_univ_four]
    simp only [vAlt, Equiv.symm_apply_apply, cgTree_score_diff]; fin_cases k <;> norm_num
  have hXo_set : (cgXo : Set (Fin 1 → ℝ)) = {![1], ![2], ![3], ![4]} := by
    ext x; simp only [Finset.mem_coe, cgXo, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp [cgSample],
      by rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩
  have hw0_supp : IsSupportedNonneg (ens : Set _) w₀ := isSupportedNonneg_add
    (isSupportedNonneg_add (isSupportedNonneg_single (by simp [ens]) zero_le_one)
      (isSupportedNonneg_single (by simp [ens]) zero_le_one))
    (isSupportedNonneg_single (by simp [ens]) zero_le_one)
  have hl1_w0 : l1Norm w₀ = 3 := by
    rw [l1Norm_eq_sum_finset_of_nonneg hw0_supp]
    simp [ens, w₀, cgTree_toLearner_injective.eq_iff]; norm_num
  have hw0_feas : IsL1RelaxationFeasible (cgXo : Set _) cgY0 (ens : Set _) w₀ := by
    refine isL1RelaxationFeasible_iff.mpr ⟨hw0_supp, fun x hx y hy ↦ ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx; simp only [Function.Embedding.coeFn_mk] at hi
    subst hi; cases y <;> [skip; exact False.elim (hy rfl)]
    simp only [w₀, cgY0, ensembleMargin_add, ensembleMargin_single, one_mul, cgTree_score_diff]
    fin_cases i <;> norm_num
  have hu0_feas := ((isL1RelaxationFeasible_iff_lpVecOfWeights cgXo cgY0 ens w₀).mp hw0_feas).2
  have hdual_opt (v : ActiveConstraint cgXo Bool cgY0 → ℝ) (hnn : ∀ p, 0 ≤ v p)
      (hrc : ∀ k : Fin 3, 0 ≤ learnerReducedCost cgXo cgY0 v (cgTree k.castSucc).toLearner)
      (hobj : (∑ i : Fin 4, 1 * v (cgActiveEquiv i)) = 3) :
      IsIneqDualOptimal (ensembleLPMatrix cgXo cgY0 ens) 1 1 v ∧
        (1 : ActiveConstraint cgXo Bool cgY0 → ℝ) ⬝ᵥ v = 3 := by
    have hv_val : (1 : ActiveConstraint cgXo Bool cgY0 → ℝ) ⬝ᵥ v = 3 := by
      change (∑ p, 1 * v p) = 3; rwa [← Fintype.sum_equiv cgActiveEquiv _ _ (fun _ ↦ rfl)]
    refine ⟨⟨⟨isDualFeasible_iff_dualSlack_nonneg.mpr fun ⟨h, hh⟩ ↦ ?_, hnn⟩, fun _ hv' ↦
      (ineq_weak_duality hu0_feas hv').trans_eq
        (((one_dotProduct_lpVecOfWeights hw0_supp).trans hl1_w0).trans hv_val.symm)⟩, hv_val⟩
    rw [dualSlack_ensembleLPMatrix_eq]; simp only [ens, Finset.mem_insert, Finset.mem_singleton]
      at hh; rcases hh with rfl | rfl | rfl; exacts [hrc 0, hrc 1, hrc 2]
  obtain ⟨hvStar_opt, hvStar_val⟩ := hdual_opt vStar
    (fun _ ↦ by dsimp [vStar]; split_ifs <;> norm_num)
    (fun k ↦ by rw [hvStar_rc]; fin_cases k <;> norm_num)
    (by rw [Fin.sum_univ_four]; norm_num [vStar])
  obtain ⟨hvAlt_opt, _⟩ := hdual_opt vAlt (fun _ ↦ by dsimp [vAlt]; split_ifs <;> norm_num)
    (fun k ↦ by rw [hvAlt_rc]) (by rw [Fin.sum_univ_four]; norm_num [vAlt])
  have hw0_opt : IsL1RelaxationOptimal (cgXo : Set _) cgY0 (ens : Set _) w₀ :=
    isL1RelaxationOptimal_iff.mpr ⟨hw0_feas, fun w' hw' ↦ by
      rw [hl1_w0, ← one_dotProduct_lpVecOfWeights (isL1RelaxationFeasible_iff.mp hw').1,
        ← hvStar_val]
      exact ineq_weak_duality ((isL1RelaxationFeasible_iff_lpVecOfWeights ..).mp hw').2
        hvStar_opt.1⟩
  have hl1_ens : l1OptimalValue (cgXo : Set _) cgY0 (ens : Set _) = 3 := by
    rw [← hw0_opt.ofReal_l1Norm_eq, hl1_w0]; norm_num
  have hstop := pricing_stopping_of_reducedCost_nonneg (family := (family : Set _))
    (by simp [family]) hvAlt_opt fun h hh ↦ by
      simp only [Finset.mem_coe, family, ens, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> exact (hvAlt_rc _).symm.le
  have hmin : minReducedCost cgXo cgY0 family hne vStar = -2 := le_antisymm
    ((minReducedCost_le hne (Finset.mem_insert_self _ _)).trans_eq (hvStar_rc 3))
    (by rw [minReducedCost_def, Finset.le_inf'_iff]; intro h hh
        simp only [family, ens, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl | rfl <;> rw [hvStar_rc] <;> norm_num)
  refine ⟨cgXo, cgTree 0, cgTree 1, cgTree 2, cgTree 3, ens, family, hne, w₀, vStar, hXo_set, ?_,
    by simp [ens], by simp [family], rfl, hw0_feas.to_isL0PruningFeasible, hw0_opt, hl1_ens,
    hvStar_opt, fun p ↦ ?_, hmin, (hvStar_rc 3).trans hmin.symm, fun h hh heq ↦ ?_,
    by simpa [family, hl1_ens] using hstop.1.symm, by rw [hstop.2]; exact Set.notMem_empty _,
    hstop.2⟩
  · rintro h (rfl | rfl | rfl | rfl) x y <;>
      (simp only [cgTree, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        bandTreeLearner, stepTreeLearner, TreeLearner.toLearner_score, AxisTree.eval_branch,
        AxisTree.eval_leaf]; split_ifs <;> exact oneHotBool_binary _ y)
  · obtain ⟨i, rfl⟩ := cgActiveEquiv.surjective p
    simp only [vStar, Equiv.symm_apply_apply]; fin_cases i <;> simp [cgActiveEquiv, cgSample]
  · rw [hmin] at heq; simp only [family, ens, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> [rfl; skip; skip; skip] <;>
      (rw [hvStar_rc] at heq; norm_num at heq)

/-! ### 2. Inequality-form LP dual direction and inactive reduced costs -/

/-- **Reversed dual inequality unboundedness witness** (`\label{prob:lp-dual}`,
`sections/supp-cg.tex`, line 44): `min {1 ⬝ᵥ w | 1 *ᵥ w ≥ 1, w ≥ 0}` on `Fin 1` attains minimum `1`
at `w = 1`, whereas `A_I^\top v ≥ d_I, v ≥ 0` is unbounded above. -/
theorem lp_dual_ge_unbounded_counterexample :
    IsIneqPrimalOptimal (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 ∧
      (1 : Fin 1 → ℝ) ⬝ᵥ (1 : Fin 1 → ℝ) = 1 ∧ ∀ M : ℝ, ∃ v : Fin 1 → ℝ,
        (∀ j, (1 : Fin 1 → ℝ) j ≤ ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ v) j) ∧
          (∀ i, 0 ≤ v i) ∧ M < (1 : Fin 1 → ℝ) ⬝ᵥ v := by
  refine ⟨⟨⟨fun _ ↦ by simp, fun _ ↦ zero_le_one⟩, fun _ hx' ↦ by
    simpa [dotProduct] using hx'.le_mulVec 0⟩, by simp, fun M ↦ ⟨fun _ ↦ max 1 (M + 1),
    fun _ ↦ by simp, fun _ ↦ zero_le_one.trans (le_max_left _ _), ?_⟩⟩
  simp only [dotProduct, Fin.sum_univ_one, Pi.one_apply, one_mul]; linarith [le_max_right 1 (M + 1)]

/-- **Strictly positive reduced cost on an inactive master learner** (`sections/supp-cg.tex`,
line 50): on `Xo = {![0]}` with `ens = {hGood, hWeak}`, Problem `(R)` has unique primal optimum
`wStar = single hGood 1` and unique dual optimum `vStar = 1`, yet `hWeak ∈ ens` satisfies
`learnerReducedCost Xo y₀ vStar hWeak = 1 > 0`. -/
theorem inactive_learner_pos_reducedCost_counterexample :
    ∃ (Xo : Finset (Fin 1 → ℝ)) (hGood hWeak : TreeLearner (Fin 1) Bool)
      (ens : Finset (Learner (Fin 1 → ℝ) Bool)) (wStar : Learner (Fin 1 → ℝ) Bool →₀ ℝ)
      (vStar : ActiveConstraint Xo Bool (fun _ ↦ true) → ℝ),
      (Xo : Set (Fin 1 → ℝ)) = {![0]} ∧ (ens : Set _) = {hGood.toLearner, hWeak.toLearner} ∧
      ens.card = 2 ∧ (∀ h ∈ ({hGood, hWeak} : Set (TreeLearner (Fin 1) Bool)), ∀ x,
        h.toLearner.score x true + h.toLearner.score x false = 1) ∧
      IsL1RelaxationOptimal (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) wStar ∧
      (∀ w', IsL1RelaxationOptimal (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) w' →
        w' = wStar) ∧ IsIneqDualOptimal (ensembleLPMatrix Xo (fun _ ↦ true) ens) 1 1 vStar ∧
      (∀ v', IsIneqDualOptimal (ensembleLPMatrix Xo (fun _ ↦ true) ens) 1 1 v' → v' = vStar) ∧
      hWeak.toLearner ∈ ens ∧ learnerReducedCost Xo (fun _ ↦ true) vStar hWeak.toLearner = 1 := by
  classical
  let Xo : Finset (Fin 1 → ℝ) := {![0]}; let hGood := stepTreeLearner 0 true true
  let hWeak : TreeLearner (Fin 1) Bool := ⟨.leaf (fun _ ↦ 1 / 2), leafVal_nonneg_of_reaches
    (fun v ↦ ⟨0, AxisTree.reachesLeaf_leaf _ 0 v⟩) (fun _ _ ↦ by norm_num)⟩
  have hne : hGood.toLearner ≠ hWeak.toLearner := fun heq ↦ by
    have h := congrFun (congrFun (congrArg Learner.score heq) 0) true
    norm_num [hGood, hWeak, stepTreeLearner, oneHotBool] at h
  let ens : Finset _ := {hGood.toLearner, hWeak.toLearner}
  let wStar := Finsupp.single hGood.toLearner (1 : ℝ)
  let p₀ : ActiveConstraint Xo Bool (fun _ ↦ true) :=
    ⟨(⟨![0], Finset.mem_singleton_self _⟩, false), Bool.false_ne_true⟩
  have hp₀ (p : ActiveConstraint Xo Bool (fun _ ↦ true)) : p = p₀ := by
    rcases p with ⟨⟨⟨x, hx⟩, y⟩, hy⟩; obtain rfl := Finset.mem_singleton.mp hx
    cases y <;> [rfl; exact False.elim (hy rfl)]
  have hsum_p₀ (f : ActiveConstraint Xo Bool (fun _ ↦ true) → ℝ) : (∑ p, f p) = f p₀ :=
    Finset.sum_eq_single p₀ (fun p _ hp ↦ False.elim (hp (hp₀ p))) fun h0 ↦
      False.elim (h0 (Finset.mem_univ p₀))
  let vStar : ActiveConstraint Xo Bool (fun _ ↦ true) → ℝ := fun _ ↦ 1
  have hw_feas : IsL1RelaxationFeasible (Xo : Set _) (fun _ ↦ true) (ens : Set _) wStar := by
    refine isL1RelaxationFeasible_iff.mpr ⟨isSupportedNonneg_single (by simp [ens]) zero_le_one,
      fun x hx y hy ↦ ?_⟩; obtain rfl := Finset.mem_singleton.mp hx
    cases y <;> [simp [wStar, hGood, stepTreeLearner, oneHotBool]; exact False.elim (hy rfl)]
  have hw_bound (w' : Learner (Fin 1 → ℝ) Bool →₀ ℝ)
      (hw' : IsL1RelaxationFeasible (Xo : Set _) (fun _ ↦ true) (ens : Set _) w') :
      1 ≤ w' hGood.toLearner ∧ 0 ≤ w' hWeak.toLearner ∧
        l1Norm w' = w' hGood.toLearner + w' hWeak.toLearner := by
    obtain ⟨hw'_sn, hw'_m⟩ := isL1RelaxationFeasible_iff.mp hw'
    have hm := hw'_m ![0] (Finset.mem_singleton_self _) false Bool.false_ne_true
    rw [ensembleMargin_eq_sum_finset hw'_sn.support_subset, Finset.sum_pair hne] at hm
    exact ⟨by simpa [hGood, hWeak, stepTreeLearner, oneHotBool] using hm, hw'_sn.nonneg _,
      (l1Norm_eq_sum_finset_of_nonneg hw'_sn).trans (Finset.sum_pair hne)⟩
  have hv_iff (v : ActiveConstraint Xo Bool (fun _ ↦ true) → ℝ) :
      IsIneqDualFeasible (ensembleLPMatrix Xo (fun _ ↦ true) ens) 1 v ↔ 0 ≤ v p₀ ∧ v p₀ ≤ 1 := by
    refine ⟨fun hv ↦ ⟨hv.nonneg p₀, ?_⟩, fun ⟨h0, h1⟩ ↦ ⟨fun j ↦ ?_, fun p ↦ hp₀ p ▸ h0⟩⟩
    · simpa [Matrix.mulVec, dotProduct, hsum_p₀, ensembleLPMatrix_apply, hGood, stepTreeLearner,
        oneHotBool] using hv.le ⟨hGood.toLearner, Finset.mem_insert_self _ _⟩
    · simp only [Matrix.mulVec, dotProduct, Pi.one_apply, hsum_p₀]
      rcases Finset.mem_insert.mp j.2 with hj | hj
      · simpa [ensembleLPMatrix_apply, hj, hGood, stepTreeLearner, oneHotBool] using h1
      · norm_num [ensembleLPMatrix_apply, Finset.mem_singleton.mp hj, hWeak]
  have hv_feas := (hv_iff vStar).mpr ⟨zero_le_one, le_rfl⟩
  refine ⟨Xo, hGood, hWeak, ens, wStar, vStar, by simp [Xo], by simp [ens], Finset.card_pair hne,
    by rintro h (rfl | rfl) x <;> [simp [hGood, stepTreeLearner, oneHotBool]; norm_num [hWeak]],
    isL1RelaxationOptimal_iff.mpr ⟨hw_feas, fun w' hw' ↦ by
      obtain ⟨hg, hw, hl1⟩ := hw_bound w' hw'; simp only [wStar, l1Norm_single, abs_one]; linarith⟩,
    fun w' hw' ↦ ?_, ⟨hv_feas, fun v' hv' ↦ by
      change (∑ p, 1 * v' p) ≤ ∑ p, 1 * vStar p; rw [hsum_p₀, hsum_p₀]
      simpa [vStar] using ((hv_iff v').mp hv').2⟩, fun v' hv' ↦ ?_,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    by rw [learnerReducedCost_def, hsum_p₀]; norm_num [vStar, hWeak]⟩
  · obtain ⟨hg, hwk, hl1⟩ := hw_bound w' (isL1RelaxationOptimal_iff.mp hw').1
    have hle : l1Norm w' ≤ 1 := by
      simpa [wStar] using (isL1RelaxationOptimal_iff.mp hw').2 _ hw_feas
    ext h; by_cases hh : h ∈ ens
    · rcases Finset.mem_insert.mp hh with rfl | hh' <;>
        [simp [wStar]; (obtain rfl := Finset.mem_singleton.mp hh'; simp [wStar, hne.symm])] <;>
        linarith
    · have hw'0 := Finsupp.notMem_support_iff.mp fun hs ↦ hh (Finset.mem_coe.mp
        ((isL1RelaxationFeasible_iff.mp (isL1RelaxationOptimal_iff.mp hw').1).1.support_subset hs))
      simp [wStar, hw'0, show h ≠ hGood.toLearner from fun e ↦ hh (e ▸ Finset.mem_insert_self _ _)]
  · ext p; rw [hp₀ p]; refine le_antisymm ((hv_iff v').mp hv'.1).2 ?_
    have h := hv'.dotProduct_le hv_feas
    change (∑ q, 1 * vStar q) ≤ ∑ q, 1 * v' q at h; rw [hsum_p₀, hsum_p₀] at h
    simpa [vStar] using h

/-! ### 3. Tie-breaking boundary for strict separation -/

/-- **Tie-breaking boundary witness for strict pairwise separation**
(`\label{oracleconstr:separation_constraint}`, `sections/innerloop.tex`, lines 37–41;
`\label{prob:full-cp-model}`, `sections/supp-oracle.tex`, lines 64 and 79): on `Xo = {![0]}` and
`Xset = {![0], ![1], ![2]}` with `η = δ = 1 / 2`, `(R)`-optimal `wStar` ties `(1 / 2, 1 / 2)` on
`(0, ∞)` so `SatisfiesStrictPairSeparation` is infeasible for all `y ≠ y₀`, yet every
score-determined valid selector yields `separatingSamples ≠ ∅` and `SatisfiesWeakPairSeparation`
holds at `![1]` and `![2]`. -/
theorem strict_separation_tie_counterexample :
    ∃ (Xo : Finset (Fin 1 → ℝ)) (Xset : Set (Fin 1 → ℝ))
      (hInit hA hB : TreeLearner (Fin 1) Bool) (ens₀ ens : Finset (Learner (Fin 1 → ℝ) Bool))
      (w₀ wStar : Learner (Fin 1 → ℝ) Bool →₀ ℝ) (V₀ V_tie : (Fin 1 → ℝ) → Bool)
      (iso : IsolationTree (Fin 1)),
      (Xo : Set (Fin 1 → ℝ)) = {![0]} ∧ Xset = {![0], ![1], ![2]} ∧
      (∀ h ∈ ({hInit, hA, hB} : Set (TreeLearner (Fin 1) Bool)), ∀ x y,
        (h.toLearner.score x y = 0 ∨ h.toLearner.score x y = 1) ∧
          h.toLearner.score x true + h.toLearner.score x false = 1) ∧
      (∀ x, 1 ≤ iso.plausibilityScore x) ∧ (ens₀ : Set _) = {hInit.toLearner} ∧
      IsSupportedNonneg (ens₀ : Set _) w₀ ∧ IsValidSelector w₀ V₀ ∧
      V₀ ![0] = true ∧ V₀ ![1] = true ∧ V₀ ![2] = false ∧
      Xset ⊆ confidenceRegion Xset w₀ (1 / 2) ∩
        plausibilityRegion Xset {iso} IsolationTree.plausibilityScore (1 / 2) ∧
      (ens : Set _) = {hA.toLearner, hB.toLearner} ∧
      wStar = Finsupp.single hA.toLearner (1 / 2) + Finsupp.single hB.toLearner (1 / 2) ∧
      IsL1RelaxationOptimal (Xo : Set (Fin 1 → ℝ)) V₀ (ens : Set _) wStar ∧
      (∀ y₀ y : Bool, y ≠ y₀ → ¬ ∃ x, SatisfiesStrictPairSeparation Xset w₀ wStar {iso}
        IsolationTree.plausibilityScore (1 / 2) (1 / 2) y₀ y x) ∧
      (∀ V : (Fin 1 → ℝ) → Bool, IsValidSelector wStar V →
        (∀ x x', (∀ y, ensembleScore wStar x y = ensembleScore wStar x' y) → V x = V x') →
        separatingSamples Xset w₀ V₀ V {iso} IsolationTree.plausibilityScore (1 / 2) (1 / 2) ≠
          ∅) ∧ IsValidSelector wStar V_tie ∧
      separatingSamples Xset w₀ V₀ V_tie {iso} IsolationTree.plausibilityScore (1 / 2) (1 / 2) ≠
        ∅ ∧ SatisfiesWeakPairSeparation Xset w₀ wStar {iso} IsolationTree.plausibilityScore
        (1 / 2) (1 / 2) true false ![1] ∧
      SatisfiesWeakPairSeparation Xset w₀ wStar {iso} IsolationTree.plausibilityScore
        (1 / 2) (1 / 2) false true ![2] := by
  classical
  let hInit := stepTreeLearner 1 true false
  let hA := stepTreeLearner 0 true true; let hB := stepTreeLearner 0 true false
  have hAB_ne : hA.toLearner ≠ hB.toLearner := fun heq ↦ by
    have h := congrFun (congrFun (congrArg Learner.score heq) ![1]) true
    norm_num [hA, hB, stepTreeLearner, oneHotBool] at h
  let Xo : Finset (Fin 1 → ℝ) := {![0]}; let Xset : Set (Fin 1 → ℝ) := {![0], ![1], ![2]}
  let ens₀ : Finset _ := {hInit.toLearner}; let ens : Finset _ := {hA.toLearner, hB.toLearner}
  let w₀ := Finsupp.single hInit.toLearner (2 : ℝ)
  let wStar := Finsupp.single hA.toLearner (1 / 2 : ℝ) + Finsupp.single hB.toLearner (1 / 2 : ℝ)
  let V₀ (x : Fin 1 → ℝ) : Bool := decide (x 0 ≤ 1); let V_tie (_ : Fin 1 → ℝ) : Bool := true
  let iso : IsolationTree (Fin 1) := ⟨.leaf 2⟩
  have hiso (x : Fin 1 → ℝ) : iso.plausibilityScore x = 1 := by
    rw [IsolationTree.plausibilityScore_def, AxisTree.evalDepth_leaf, AxisTree.eval_leaf,
      correctedPathLength_eq_add, isolationAdjustment_two]; norm_num
  have hw0_marg (x : Fin 1 → ℝ) (y : Bool) (hy : y ≠ V₀ x) : ensembleMargin w₀ x (V₀ x) y = 2 := by
    by_cases hle : x 0 ≤ 1 <;> cases y <;>
      simp [V₀, hle, w₀, hInit, stepTreeLearner, oneHotBool] at hy ⊢
  have hV₀_valid : IsValidSelector w₀ V₀ := isValidSelector_iff.mpr fun x ↦
    isMajorityVote_iff_forall_margin_nonneg.mpr fun y ↦ by
      by_cases hy : y = V₀ x <;> [subst hy; rw [hw0_marg x y hy]] <;> norm_num
  have hsub_reg : Xset ⊆ confidenceRegion Xset w₀ (1 / 2) ∩
      plausibilityRegion Xset {iso} IsolationTree.plausibilityScore (1 / 2) := fun x hx ↦
    ⟨mem_confidenceRegion_iff.mpr ⟨hx, V₀ x, fun y hy ↦ by rw [hw0_marg x y hy]; norm_num⟩,
      mem_plausibilityRegion_iff.mpr ⟨hx, by simp [hiso x]; norm_num⟩⟩
  have hwStar_score (x : Fin 1 → ℝ) (y : Bool) :
      ensembleScore wStar x y = if x 0 ≤ 0 then oneHotBool true y else 1 / 2 := by
    rw [ensembleScore_add, ensembleScore_single, ensembleScore_single]
    by_cases hle : x 0 ≤ 0 <;> cases y <;>
      simp only [hA, hB, stepTreeLearner, TreeLearner.toLearner_score, AxisTree.eval_branch,
        AxisTree.eval_leaf, hle, ite_true, ite_false, oneHotBool] <;> norm_num
  have hwStar_supp : IsSupportedNonneg (ens : Set _) wStar := isSupportedNonneg_add
    (isSupportedNonneg_single (by simp [ens]) (by norm_num))
    (isSupportedNonneg_single (by simp [ens]) (by norm_num))
  have hwStar_opt : IsL1RelaxationOptimal (Xo : Set _) V₀ (ens : Set _) wStar := by
    rw [isL1RelaxationOptimal_iff]; refine ⟨isL1RelaxationFeasible_iff.mpr ⟨hwStar_supp, ?_⟩, ?_⟩
    · intro x hx y hy; obtain rfl := Finset.mem_singleton.mp hx
      rw [show V₀ ![0] = true by simp [V₀]] at hy ⊢; cases y <;> [skip; exact False.elim (hy rfl)]
      rw [ensembleMargin_def, hwStar_score, hwStar_score]; norm_num [oneHotBool]
    · intro w' hw'; obtain ⟨hw'_sn, hw'_m⟩ := isL1RelaxationFeasible_iff.mp hw'
      have hm : 1 ≤ w' hA.toLearner + w' hB.toLearner := by
        have h0 := hw'_m ![0] (Finset.mem_singleton_self _) false (by simp [V₀])
        rw [ensembleMargin_eq_sum_finset hw'_sn.support_subset, Finset.sum_pair hAB_ne] at h0
        simpa [V₀, hA, hB, stepTreeLearner, oneHotBool] using h0
      have hl1_wStar : l1Norm wStar = 1 := by
        rw [l1Norm_eq_sum_finset_of_nonneg hwStar_supp, Finset.sum_pair hAB_ne]
        simp [wStar, hAB_ne, hAB_ne.symm]; norm_num
      linarith [(l1Norm_eq_sum_finset_of_nonneg hw'_sn).trans (Finset.sum_pair hAB_ne)]
  have hVtie_valid : IsValidSelector wStar V_tie := isValidSelector_iff.mpr fun x ↦
    isMajorityVote_iff.mpr fun y ↦ by
      rw [hwStar_score, hwStar_score]; split_ifs <;> cases y <;> norm_num [V_tie, oneHotBool]
  have hweak (x : Fin 1 → ℝ) (hx : x ∈ Xset) (hp : ¬ x 0 ≤ 0) :
      SatisfiesWeakPairSeparation Xset w₀ wStar {iso} IsolationTree.plausibilityScore
        (1 / 2) (1 / 2) (V₀ x) (!V₀ x) x :=
    satisfiesWeakPairSeparation_iff.mpr ⟨hx, Bool.not_ne_self _,
      fun y' hy' ↦ by rw [hw0_marg x y' hy']; norm_num,
      by rw [ensembleMargin_def, hwStar_score, hwStar_score]; simp [hp],
      by simp [hiso x]; norm_num⟩
  refine ⟨Xo, Xset, hInit, hA, hB, ens₀, ens, w₀, wStar, V₀, V_tie, iso, by simp [Xo], rfl, ?_,
    fun x ↦ (hiso x).symm.le, by simp [ens₀],
    isSupportedNonneg_single (by simp [ens₀]) (by norm_num), hV₀_valid, by simp [V₀],
    by simp [V₀], by simp [V₀], hsub_reg, by simp [ens], rfl, hwStar_opt, ?_,
    fun V _ hdet hemp ↦ ?_, hVtie_valid,
    fun hemp ↦ Set.notMem_empty _ (hemp ▸ mem_separatingSamples_iff.mpr
      ⟨hsub_reg (Or.inr (Or.inr rfl)), by simp [V_tie, V₀]⟩),
    by simpa [V₀] using hweak ![1] (Or.inr (Or.inl rfl)) (by norm_num),
    by simpa [V₀, show ¬ ((2 : ℝ) ≤ 1) by norm_num] using
      hweak ![2] (Or.inr (Or.inr rfl)) (by norm_num)⟩
  · rintro h (rfl | rfl | rfl) x y <;>
      (simp only [hInit, hA, hB, stepTreeLearner, TreeLearner.toLearner_score, AxisTree.eval_branch,
        AxisTree.eval_leaf]; split_ifs <;> exact oneHotBool_binary _ y)
  · rw [forall_not_strictPairSeparation_iff_optimistic (by norm_num) hV₀_valid]
    rintro x ⟨hxc, _⟩; rcases (mem_confidenceRegion_iff.mp hxc).1 with rfl | rfl | rfl
    · simpa [V₀, V_tie] using isValidSelector_iff.mp hVtie_valid ![0]
    · simpa [V₀, V_tie] using isValidSelector_iff.mp hVtie_valid ![1]
    · exact isMajorityVote_iff.mpr fun y ↦ by rw [hwStar_score, hwStar_score]; norm_num
  · have heq12 : V ![1] = V ![2] := hdet ![1] ![2] fun y ↦ by
      rw [hwStar_score, hwStar_score]; norm_num
    cases hV1 : V ![1]
    · exact Set.notMem_empty _
        (hemp ▸ mem_separatingSamples_iff.mpr ⟨hsub_reg (Or.inr (Or.inl rfl)), by simp [hV1, V₀]⟩)
    · have hV2 : V ![2] = true := heq12.symm.trans hV1
      exact Set.notMem_empty _
        (hemp ▸ mem_separatingSamples_iff.mpr ⟨hsub_reg (Or.inr (Or.inr rfl)), by simp [hV2, V₀]⟩)

/-! ### 4. Continuous feature split-interval discretization witnesses -/

private noncomputable def auxPlausTree {ι : Type*} (d : ℕ) : AxisTree ι ℕ → AxisTree ι ℝ
  | .leaf s => .leaf (correctedPathLength d s)
  | .branch i a L R => .branch i a (auxPlausTree (d + 1) L) (auxPlausTree (d + 1) R)
private lemma auxPlausTree_eval {ι : Type*} (tr : AxisTree ι ℕ) (d : ℕ) (x : ι → ℝ) :
    (auxPlausTree d tr).eval x = correctedPathLength (d + tr.evalDepth x) (tr.eval x) := by
  induction tr generalizing d with
  | leaf _ => simp [auxPlausTree]
  | branch _ _ L R ihL ihR =>
    simp only [auxPlausTree, AxisTree.eval_branch, AxisTree.evalDepth_branch]; split_ifs
    · rw [ihL (d + 1), show d + 1 + L.evalDepth x = d + (L.evalDepth x + 1) by omega]
    · rw [ihR (d + 1), show d + 1 + R.evalDepth x = d + (R.evalDepth x + 1) by omega]
private lemma auxPlausTree_coordThresholds {ι : Type*} [DecidableEq ι] (tr : AxisTree ι ℕ) (d : ℕ)
    (j : ι) : (auxPlausTree d tr).coordThresholds j = tr.coordThresholds j := by
  induction tr generalizing d with
  | leaf _ => simp [auxPlausTree]
  | branch _ _ L R ihL ihR => ext r; simp [auxPlausTree, ihL (d + 1), ihR (d + 1)]

/-- **Upper split-interval representative necessity witness**
(`\label{appendix:oracle:encoding-features}`, `sections/supp-oracle.tex`, lines 45–46 and 95;
`\label{prob:full-cp-model}`): for `initTrees = {tInit}`, `curTrees = {tCur}`, and `iso` all with
`coordThresholds 0 = {0}`, `x = ![1]` satisfies `SatisfiesStrictPairSeparation` and
`IsFullCPSeparationWitness`, yet no `x` with `x 0 ∈ tInit.tree.coordThresholds 0` satisfies
`SatisfiesStrictPairSeparation`, whereas `splitRepresentatives` recovers a separating sample. -/
theorem split_levels_only_discretization_counterexample :
    ∃ (tInit tCur : TreeLearner (Fin 1) Bool)
      (initTrees curTrees : Finset (TreeLearner (Fin 1) Bool))
      (w₀_tree w_tree : TreeLearner (Fin 1) Bool → ℝ)
      (iso : IsolationTree (Fin 1)) (treeOf : IsolationTree (Fin 1) → AxisTree (Fin 1) ℝ),
      initTrees = {tInit} ∧ curTrees = {tCur} ∧ w₀_tree = 1 ∧ w_tree = 1 ∧
      (∀ h ∈ ({tInit, tCur} : Set (TreeLearner (Fin 1) Bool)), ∀ x y,
        (h.toLearner.score x y = 0 ∨ h.toLearner.score x y = 1) ∧
          h.toLearner.score x true + h.toLearner.score x false = 1) ∧
      tInit.tree.coordThresholds 0 = {0} ∧ tCur.tree.coordThresholds 0 = {0} ∧
      iso.tree.coordThresholds 0 = {0} ∧ (∀ t x, (treeOf t).eval x = t.plausibilityScore x) ∧
      (∀ t i, (treeOf t).coordThresholds i = t.tree.coordThresholds i) ∧
      SatisfiesStrictPairSeparation Set.univ (treeEnsembleWeights initTrees w₀_tree)
        (treeEnsembleWeights curTrees w_tree) {iso} IsolationTree.plausibilityScore
        (1 / 2) (1 / 2) true false ![1] ∧
      (∃ zInit zCur zPlaus rInit rCur,
        IsFullCPSeparationWitness Set.univ initTrees curTrees w₀_tree w_tree {iso} treeOf
          (1 / 2) (1 / 2) true false ![1] zInit zCur zPlaus rInit rCur) ∧
      (∀ x : Fin 1 → ℝ, (∀ i, x i ∈ tInit.tree.coordThresholds i) → ∀ y₀ y : Bool,
        ¬ SatisfiesStrictPairSeparation Set.univ (treeEnsembleWeights initTrees w₀_tree)
          (treeEnsembleWeights curTrees w_tree) {iso} IsolationTree.plausibilityScore
          (1 / 2) (1 / 2) y₀ y x) ∧
      (∃ x : Fin 1 → ℝ, (∀ i, x i ∈ splitRepresentatives (tInit.tree.coordThresholds i)) ∧
        SatisfiesStrictPairSeparation Set.univ (treeEnsembleWeights initTrees w₀_tree)
          (treeEnsembleWeights curTrees w_tree) {iso} IsolationTree.plausibilityScore
          (1 / 2) (1 / 2) true false x) := by
  classical
  let tInit := stepTreeLearner 0 true true; let tCur := stepTreeLearner 0 true false
  let iso : IsolationTree (Fin 1) := ⟨.branch 0 0 (.leaf 2) (.leaf 2)⟩
  let treeOf (t : IsolationTree (Fin 1)) : AxisTree (Fin 1) ℝ := auxPlausTree 0 t.tree
  have htreeOf_eval (t : IsolationTree (Fin 1)) (x : Fin 1 → ℝ) :
      (treeOf t).eval x = t.plausibilityScore x := by
    rw [auxPlausTree_eval, Nat.zero_add, IsolationTree.plausibilityScore_def]
  have htreeOf_fun : (fun t x' ↦ (treeOf t).eval x') = IsolationTree.plausibilityScore :=
    funext₂ htreeOf_eval
  have hth_step (bL bR : Bool) (i : Fin 1) :
      (stepTreeLearner 0 bL bR).tree.coordThresholds i = {0} := by
    rw [Subsingleton.elim i 0]; ext r; simp [stepTreeLearner]
  have hiso_th (i : Fin 1) : iso.tree.coordThresholds i = {0} := by
    rw [Subsingleton.elim i 0]; ext r; simp [iso]
  have hsep1 : SatisfiesStrictPairSeparation Set.univ (treeEnsembleWeights {tInit} 1)
      (treeEnsembleWeights {tCur} 1) {iso} IsolationTree.plausibilityScore
      (1 / 2) (1 / 2) true false ![1] :=
    satisfiesStrictPairSeparation_iff.mpr ⟨Set.mem_univ _, Bool.false_ne_true, fun y' hy' ↦ by
      cases y' <;> [norm_num [ensembleMargin_treeEnsembleWeights, tInit, stepTreeLearner,
        oneHotBool]; exact False.elim (hy' rfl)],
      by norm_num [ensembleMargin_treeEnsembleWeights, tCur, stepTreeLearner, oneHotBool],
      by simp [iso, IsolationTree.plausibilityScore_def, correctedPathLength_eq_add]; norm_num⟩
  refine ⟨tInit, tCur, {tInit}, {tCur}, 1, 1, iso, treeOf, rfl, rfl, rfl, rfl, ?_,
    hth_step _ _ 0, hth_step _ _ 0, hiso_th 0, htreeOf_eval,
    fun t i ↦ auxPlausTree_coordThresholds t.tree 0 i, hsep1,
    (exists_isFullCPSeparationWitness_iff ..).mpr (htreeOf_fun ▸ hsep1), fun x hx y₀ y hsep ↦ ?_,
    by rw [← htreeOf_fun]; exact (exists_tree_separation_iff_exists_in_grid
        (S := tInit.tree.coordThresholds) (fun h hh i ↦ by rw [Finset.mem_singleton.mp hh])
        (fun h hh i ↦ by rw [Finset.mem_singleton.mp hh, hth_step _ _ i, hth_step _ _ i])
        (fun t ht i ↦ by
          rw [Finset.mem_singleton.mp ht, auxPlausTree_coordThresholds, hiso_th i, hth_step _ _ i])
        (1 / 2) (1 / 2) true false).mp ⟨![1], htreeOf_fun ▸ hsep1⟩⟩
  · rintro h (rfl | rfl) x y <;>
      (simp only [tInit, tCur, stepTreeLearner, TreeLearner.toLearner_score, AxisTree.eval_branch,
        AxisTree.eval_leaf]; split_ifs <;> exact oneHotBool_binary _ y)
  · obtain ⟨_, hne, hconf, hcur, _⟩ := satisfiesStrictPairSeparation_iff.mp hsep
    have hx0 : x 0 = 0 := Finset.mem_singleton.mp (hth_step _ _ 0 ▸ hx 0)
    cases y₀ <;> cases y <;> [exact hne rfl; skip; skip; exact hne rfl]
    · have hc := hconf true (by decide : true ≠ false)
      norm_num [ensembleMargin_treeEnsembleWeights, tInit, stepTreeLearner, hx0, oneHotBool] at hc
    · norm_num [ensembleMargin_treeEnsembleWeights, tCur, stepTreeLearner, hx0, oneHotBool] at hcur

/-- **Left-closed versus right-closed split-interval routing witness**
(`\label{appendix:oracle:encoding-features}`, `sections/supp-oracle.tex`, lines 45–46): for a
`TreeLearner (Fin 1) Bool` splitting on coordinate `0` at `{0, 1}`, both `![0]` and `![1 / 2]` lie
in `[0, 1)` (`Set.Ico 0 1`) yet `t.eval ![0] ≠ t.eval ![1 / 2]`, whereas `t.eval` is constant across
`(0, 1]` (`Set.Ioc 0 1`). -/
theorem left_closed_interval_not_indistinguishable :
    ∃ h : TreeLearner (Fin 1) Bool,
      h.tree.coordThresholds 0 = {0, 1} ∧ (![0] : Fin 1 → ℝ) 0 ∈ Set.Ico (0 : ℝ) 1 ∧
      (![1 / 2] : Fin 1 → ℝ) 0 ∈ Set.Ico (0 : ℝ) 1 ∧ h.tree.eval ![0] ≠ h.tree.eval ![1 / 2] ∧
      ∀ x₁ x₂ : Fin 1 → ℝ, x₁ 0 ∈ Set.Ioc (0 : ℝ) 1 → x₂ 0 ∈ Set.Ioc (0 : ℝ) 1 →
        h.tree.eval x₁ = h.tree.eval x₂ := by
  let h := bandTreeLearner 0 1 (by norm_num) true false true
  have hth (i : Fin 1) : h.tree.coordThresholds i = {0, 1} := by
    rw [Subsingleton.elim i 0]; ext r; simp [h, bandTreeLearner]
  refine ⟨h, hth 0, by simp, by simp; norm_num, fun heq ↦ ?_, fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  · have hval := congrFun heq true; norm_num [h, bandTreeLearner, oneHotBool] at hval
  · refine h.tree.eval_eq_of_same_cuts fun i a ha ↦ ?_
    rw [Subsingleton.elim i 0] at ha ⊢; rw [hth 0] at ha
    exact same_cuts_of_mem_Ioc hx₁ hx₂ (fun s hs ⟨_, h1⟩ ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs' <;>
        [linarith; (rw [Finset.mem_singleton.mp hs'] at h1; linarith)]) a ha

/-! ### 5. Argmax vs. tie-free `(P)` feasibility and unnormalized binary pricing -/

/-- **Argmax tie-breaking gap between literal `\eqref{prob:l0}` and `\eqref{prob:l1-lp}`**
(`sections/introduction.tex`; `sections/framework.tex`): on `Xo = {![0], ![1]}` with `y₀ = true`
and two `{0, 1}`-valued decision trees
`hA, hB`, `w = 0` satisfies optimistic `IsL0ArgmaxFeasible` (`l0ArgmaxOptimalValue = 0`), a single
tree `hA` achieves nonzero `IsL0ArgmaxFeasible` with `l0Norm = 1` via a score tie at `![1]`, whereas
tie-free `IsL0PruningFeasible` (equivalent to `IsL1RelaxationFeasible` via positive rescaling)
requires both trees (`l0OptimalValue = 2`). -/
theorem argmax_vs_strict_pruning_counterexample :
    ∃ (Xo : Finset (Fin 1 → ℝ)) (hA hB : TreeLearner (Fin 1) Bool)
      (ens : Finset (Learner (Fin 1 → ℝ) Bool)) (w₁ w₂ : Learner (Fin 1 → ℝ) Bool →₀ ℝ),
      (Xo : Set (Fin 1 → ℝ)) = {![0], ![1]} ∧
      (∀ h ∈ ({hA, hB} : Set (TreeLearner (Fin 1) Bool)), ∀ x y,
        h.toLearner.score x y = 0 ∨ h.toLearner.score x y = 1) ∧
      (ens : Set _) = {hA.toLearner, hB.toLearner} ∧
      w₁ = Finsupp.single hA.toLearner 1 ∧
      w₂ = Finsupp.single hA.toLearner 1 + Finsupp.single hB.toLearner 1 ∧
      IsL0ArgmaxFeasible (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) 0 ∧
      l0ArgmaxOptimalValue (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) = 0 ∧
      IsL0ArgmaxFeasible (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) w₁ ∧
      l0Norm w₁ = 1 ∧
      ¬ IsL0PruningFeasible (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) w₁ ∧
      IsL0PruningOptimal (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) w₂ ∧
      l0OptimalValue (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true) (ens : Set _) = 2 := by
  classical
  let mkTie (v₀₀ v₀₁ v₁₀ v₁₁ : ℝ) (h00 : 0 ≤ v₀₀) (h01 : 0 ≤ v₀₁) (h10 : 0 ≤ v₁₀)
      (h11 : 0 ≤ v₁₁) : TreeLearner (Fin 1) Bool :=
    ⟨.branch 0 0 (.leaf fun y ↦ if y then v₀₀ else v₀₁) (.leaf fun y ↦ if y then v₁₀ else v₁₁),
      leafVal_nonneg_of_reaches
        (by rintro (u | u)
            · exact ⟨![0], (AxisTree.reachesLeaf_branch_inl ..).mpr
                ⟨by simp, AxisTree.reachesLeaf_leaf ..⟩⟩
            · exact ⟨![1], (AxisTree.reachesLeaf_branch_inr ..).mpr
                ⟨by simp, AxisTree.reachesLeaf_leaf ..⟩⟩)
        (fun x y ↦ by
          rw [AxisTree.eval_branch]
          by_cases hx : x 0 ≤ 0 <;> simp only [hx, ite_true, ite_false, AxisTree.eval_leaf] <;>
            cases y <;> simp [h00, h01, h10, h11])⟩
  let hA := mkTie 1 0 1 1 zero_le_one le_rfl zero_le_one zero_le_one
  let hB := mkTie 1 1 1 0 zero_le_one zero_le_one zero_le_one le_rfl
  have hAB_ne : hA.toLearner ≠ hB.toLearner := fun heq ↦ by
    have hs := congrFun (congrFun (congrArg Learner.score heq) ![1]) false
    simp only [hA, hB, mkTie, TreeLearner.toLearner_score, AxisTree.eval_branch,
      AxisTree.eval_leaf] at hs
    norm_num at hs
  let Xo : Finset (Fin 1 → ℝ) := {![0], ![1]}
  let ens : Finset (Learner (Fin 1 → ℝ) Bool) := {hA.toLearner, hB.toLearner}
  let w₁ := Finsupp.single hA.toLearner (1 : ℝ)
  let w₂ := Finsupp.single hA.toLearner (1 : ℝ) + Finsupp.single hB.toLearner 1
  have hXo : (Xo : Set (Fin 1 → ℝ)) = {![0], ![1]} := by simp [Xo]
  have hw₁_arg : IsL0ArgmaxFeasible (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true)
      (ens : Set (Learner (Fin 1 → ℝ) Bool)) w₁ := by
    refine isL0ArgmaxFeasible_iff.mpr ⟨isSupportedNonneg_single (by simp [ens]) zero_le_one,
      isArgmaxFaithfulOn_iff.mpr fun x hx ↦ isMajorityVote_iff.mpr fun y' ↦ ?_⟩
    simp only [Xo, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> cases y' <;>
      simp only [w₁, ensembleScore_single, hA, mkTie, TreeLearner.toLearner_score,
        AxisTree.eval_branch, AxisTree.eval_leaf] <;>
      norm_num
  have hw₁_not_strict : ¬ IsL0PruningFeasible (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true)
      (ens : Set (Learner (Fin 1 → ℝ) Bool)) w₁ := by
    intro hf
    have hm := isStrictMajorityVote_iff.mp
      ((isStrictFaithfulOn_iff.mp (isL0PruningFeasible_iff.mp hf).2) ![1] (by simp [Xo]))
      false Bool.false_ne_true
    simp only [ensembleMargin_def, ensembleScore_single, w₁, hA, mkTie, TreeLearner.toLearner_score,
      AxisTree.eval_branch, AxisTree.eval_leaf] at hm
    norm_num at hm
  have hw₂_supp : IsSupportedNonneg (ens : Set (Learner (Fin 1 → ℝ) Bool)) w₂ :=
    isSupportedNonneg_add (isSupportedNonneg_single (by simp [ens]) zero_le_one)
      (isSupportedNonneg_single (by simp [ens]) zero_le_one)
  have hw₂_feas : IsL0PruningFeasible (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true)
      (ens : Set (Learner (Fin 1 → ℝ) Bool)) w₂ := by
    refine isL0PruningFeasible_iff.mpr ⟨hw₂_supp, isStrictFaithfulOn_iff.mpr fun x hx ↦
      isStrictMajorityVote_iff.mpr fun y hy ↦ ?_⟩
    cases y <;> [skip; exact False.elim (hy rfl)]
    simp only [Xo, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;>
      (simp only [w₂, ensembleMargin_add, ensembleMargin_single, hA, hB, mkTie,
        TreeLearner.toLearner_score, AxisTree.eval_branch, AxisTree.eval_leaf]; norm_num)
  have hl0_w₂ : l0Norm w₂ = 2 := by
    have hsupp : w₂.support = ens := by
      ext h; simp only [w₂, ens, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : h = hA.toLearner <;> by_cases h2 : h = hB.toLearner
      · exact False.elim (hAB_ne (h1.symm.trans h2))
      · subst h1; simp [Ne.symm h2]
      · subst h2; simp [Ne.symm h1]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2]
    rw [l0Norm_def, hsupp, Finset.card_pair hAB_ne]
  have hw₂_opt : IsL0PruningOptimal (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true)
      (ens : Set (Learner (Fin 1 → ℝ) Bool)) w₂ := by
    refine isL0PruningOptimal_iff.mpr ⟨hw₂_feas, fun w' hw' ↦ ?_⟩
    rw [hl0_w₂]
    obtain ⟨hsn, hfaith⟩ := isL0PruningFeasible_iff.mp hw'
    rw [isStrictFaithfulOn_iff] at hfaith
    have h0 := isStrictMajorityVote_iff.mp (hfaith ![0] (by simp [Xo])) false Bool.false_ne_true
    have h1 := isStrictMajorityVote_iff.mp (hfaith ![1] (by simp [Xo])) false Bool.false_ne_true
    rw [ensembleMargin_eq_sum_finset hsn.support_subset, Finset.sum_pair hAB_ne] at h0 h1
    have hw'A : w' hA.toLearner ≠ 0 := by
      intro hz
      simp only [hA, hB, mkTie, TreeLearner.toLearner_score, AxisTree.eval_branch,
        AxisTree.eval_leaf, hz] at h0
      norm_num at h0
    have hw'B : w' hB.toLearner ≠ 0 := by
      intro hz
      simp only [hA, hB, mkTie, TreeLearner.toLearner_score, AxisTree.eval_branch,
        AxisTree.eval_leaf, hz] at h1
      norm_num at h1
    have hcard_ge : ({hA.toLearner, hB.toLearner} : Finset _).card ≤ w'.support.card :=
      Finset.card_le_card fun h hh ↦ by
        rcases Finset.mem_insert.mp hh with rfl | hh'
        · exact Finsupp.mem_support_iff.mpr hw'A
        · rw [Finset.mem_singleton.mp hh']; exact Finsupp.mem_support_iff.mpr hw'B
    rw [Finset.card_pair hAB_ne] at hcard_ge
    exact (l0Norm_def w').trans_ge hcard_ge
  have hl0_val : l0OptimalValue (Xo : Set (Fin 1 → ℝ)) (fun _ ↦ true)
      (ens : Set (Learner (Fin 1 → ℝ) Bool)) = 2 := by
    have hcoe2 : (l0Norm w₂ : ℕ∞) = 2 := by rw [hl0_w₂]; rfl
    apply le_antisymm
    · rw [l0OptimalValue_def, ← hcoe2]; exact sInf_le ⟨w₂, hw₂_feas, rfl⟩
    · rw [l0OptimalValue_def]; refine le_sInf ?_; rintro _ ⟨w', hw', rfl⟩
      rw [← hcoe2]; exact Nat.cast_le.mpr ((isL0PruningOptimal_iff.mp hw₂_opt).2 w' hw')
  refine ⟨Xo, hA, hB, ens, w₁, w₂, hXo, ?_, by simp [ens], rfl, rfl,
    isL0ArgmaxFeasible_zero _ _ _, l0ArgmaxOptimalValue_eq_zero _ _ _, hw₁_arg,
    l0Norm_single_of_ne_zero _ one_ne_zero, hw₁_not_strict, hw₂_opt, hl0_val⟩
  rintro h (rfl | rfl) x y <;>
    (simp only [hA, hB, mkTie, TreeLearner.toLearner_score, AxisTree.eval_branch,
      AxisTree.eval_leaf]; by_cases hx : x 0 ≤ 0 <;> simp only [hx, ite_true, ite_false] <;>
      cases y <;> simp)

/-- **Unnormalized binary classification pricing counterexample** (`\label{prob:pricing-binary}`,
`sections/outerloop.tex`, lines 66–72): on `Xo = {![0]}` with `y₀ = true` and `v = 1`, two
nonnegative binary learners `h₁` (scoring `(1, 0)`) and `h₂` (scoring `(2, 2)`) satisfy
`binaryTargetScore Xo y₀ v h₁ < binaryTargetScore Xo y₀ v h₂` while
`pricingMarginScore Xo y₀ v h₂ < pricingMarginScore Xo y₀ v h₁`. -/
theorem binary_pricing_unnormalized_counterexample :
    ∃ (Xo : Finset (Fin 1 → ℝ)) (h₁ h₂ : TreeLearner (Fin 1) Bool)
      (v : ActiveConstraint Xo Bool (fun _ ↦ true) → ℝ),
      (Xo : Set (Fin 1 → ℝ)) = {![0]} ∧ (∀ p, v p = 1) ∧
      binaryTargetScore Xo (fun _ ↦ true) v h₁.toLearner = 1 ∧
      binaryTargetScore Xo (fun _ ↦ true) v h₂.toLearner = 2 ∧
      pricingMarginScore Xo (fun _ ↦ true) v h₁.toLearner = 1 ∧
      pricingMarginScore Xo (fun _ ↦ true) v h₂.toLearner = 0 ∧
      binaryTargetScore Xo (fun _ ↦ true) v h₁.toLearner <
        binaryTargetScore Xo (fun _ ↦ true) v h₂.toLearner ∧
      pricingMarginScore Xo (fun _ ↦ true) v h₂.toLearner <
        pricingMarginScore Xo (fun _ ↦ true) v h₁.toLearner := by
  let Xo : Finset (Fin 1 → ℝ) := {![0]}
  let h₁ : TreeLearner (Fin 1) Bool := ⟨.leaf (oneHotBool true), leafVal_nonneg_of_reaches
    (fun u ↦ ⟨0, AxisTree.reachesLeaf_leaf _ 0 u⟩)
    (fun _ y ↦ by rw [AxisTree.eval_leaf]; exact oneHotBool_nonneg true y)⟩
  let h₂ : TreeLearner (Fin 1) Bool := ⟨.leaf (fun _ ↦ 2), leafVal_nonneg_of_reaches
    (fun u ↦ ⟨0, AxisTree.reachesLeaf_leaf _ 0 u⟩) (fun _ _ ↦ by rw [AxisTree.eval_leaf]; norm_num)⟩
  let x₀ : Xo := ⟨![0], Finset.mem_singleton_self _⟩
  have hx₀ (x : Xo) : x = x₀ := Subtype.ext (Finset.mem_singleton.mp x.2)
  let p₀ : ActiveConstraint Xo Bool (fun _ ↦ true) := ⟨(x₀, false), Bool.false_ne_true⟩
  have hp₀ (p : ActiveConstraint Xo Bool (fun _ ↦ true)) : p = p₀ := by
    rcases p with ⟨⟨x, y⟩, hy⟩; obtain rfl := hx₀ x
    cases y <;> [rfl; exact False.elim (hy rfl)]
  have hsum_p₀ (f : ActiveConstraint Xo Bool (fun _ ↦ true) → ℝ) : (∑ p, f p) = f p₀ :=
    Finset.sum_eq_single p₀ (fun p _ hp ↦ False.elim (hp (hp₀ p))) fun h0 ↦
      False.elim (h0 (Finset.mem_univ p₀))
  let v : ActiveConstraint Xo Bool (fun _ ↦ true) → ℝ := fun _ ↦ 1
  have hbt (h : TreeLearner (Fin 1) Bool) :
      binaryTargetScore Xo (fun _ ↦ true) v h.toLearner = h.toLearner.score ![0] true := by
    rw [binaryTargetScore_def, ← Finset.univ_eq_attach,
      Finset.sum_eq_single x₀ (fun x _ hx ↦ False.elim (hx (hx₀ x)))
        (fun h0 ↦ False.elim (h0 (Finset.mem_univ x₀)))]
    simp [x₀, v]
  have hpm (h : TreeLearner (Fin 1) Bool) :
      pricingMarginScore Xo (fun _ ↦ true) v h.toLearner =
        h.toLearner.score ![0] true - h.toLearner.score ![0] false := by
    rw [pricingMarginScore_def, hsum_p₀]; simp [p₀, x₀, v]
  refine ⟨Xo, h₁, h₂, v, by simp [Xo], fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hbt, h₁, TreeLearner.toLearner_score, AxisTree.eval_leaf, oneHotBool]
  · norm_num [hbt, h₂, TreeLearner.toLearner_score, AxisTree.eval_leaf]
  · simp [hpm, h₁, TreeLearner.toLearner_score, AxisTree.eval_leaf, oneHotBool]
  · norm_num [hpm, h₂, TreeLearner.toLearner_score, AxisTree.eval_leaf]
  · simp [hbt, h₁, h₂, TreeLearner.toLearner_score, AxisTree.eval_leaf, oneHotBool]
  · simp [hpm, h₁, h₂, TreeLearner.toLearner_score, AxisTree.eval_leaf, oneHotBool]

end Papers.arxiv_2605_06278
