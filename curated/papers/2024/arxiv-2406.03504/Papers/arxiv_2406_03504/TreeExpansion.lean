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

public import Papers.arxiv_2406_03504.Screening
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Simultaneous Pruning, Tree Expansion, and Algorithmic Integration

Simultaneous dual pruning sets $\mathcal{I}_0^\nu, \mathcal{I}_1^\nu$, Algorithm 1 tree expansion,
Figure 2 (`fig:bnb-scr`), Section 3.4 subdifferential dual-iterate optimality (`eq:dual-point`,
Bauschke–Combettes Theorem 19.1), and Appendix B.2 working-set subproblems
(`prob:relax-node-subproblem`) and branching rule (`eq:node-selection`) for Theo Guyard, Cédric
Herzet, Clément Elvira, and Ayşe-Nur Arslan, *"A New Branch-and-Bound Pruning Framework for
$\ell_0$-Regularized Problems"* (`arXiv:2406.03504v1`, Sections 3.3–3.4 and Appendix B.2).

## Main declarations

* `Papers.arxiv_2406_03504.prunedZeroSet`, `Papers.arxiv_2406_03504.prunedOneSet`,
  `Papers.arxiv_2406_03504.notMem_biUnion_pruned_regions`,
  `Papers.arxiv_2406_03504.notMem_region_of_prunedZeroSet_inter_nonempty`: Eqs. `(20a)`–`(20b)`
  (`def:I0`, `def:I1`) and Eq. `(21)`.
* `Papers.arxiv_2406_03504.TreeExpansionResult`, `Papers.arxiv_2406_03504.expandTree`,
  `Papers.arxiv_2406_03504.BnBNode.expandSurviving`,
  `Papers.arxiv_2406_03504.expandTreeLoop_fst_eq_expandSurviving`,
  `Papers.arxiv_2406_03504.region_eq_expandSurviving_union_pruned`,
  `Papers.arxiv_2406_03504.forall_mem_expandTreeLoop_lt_nodeDualFunc`,
  `Papers.arxiv_2406_03504.mem_region_iff_mem_expandSurviving_of_isMinOn`,
  `Papers.arxiv_2406_03504.figure2_bnb_scr_example`: Algorithm 1 and Figure 2.
* `Papers.arxiv_2406_03504.neg_fenchelConjugate_neg_eq_of_mem_subdifferential`,
  `Papers.arxiv_2406_03504.isMaxOn_dual_first_term_of_mem_subdifferential`,
  `Papers.arxiv_2406_03504.primal_dual_optimality_of_mem_subdifferential`,
  `Papers.arxiv_2406_03504.mem_subdifferential_of_nodeDualFunc_eq_nodeRelaxObj`: §3.4.
* `Papers.arxiv_2406_03504.nodeWorkingSetVal`, `Papers.arxiv_2406_03504.workingSetUpdate`,
  `Papers.arxiv_2406_03504.workingSetSubgradUpdate`,
  `Papers.arxiv_2406_03504.exists_branching_index_max_abs`,
  `Papers.arxiv_2406_03504.workingSet_fermat_stop_optimal`,
  `Papers.arxiv_2406_03504.workingSetSubgrad_fermat_stop_optimal`: Appendix B.2.

## Source correspondence

* `\label{def:I0}`, `\label{def:I1}` (`screening.tex:149–170`): §1.
* `\label{algo:expansion-tree}`, `\label{fig:bnb-scr}` (`screening.tex:195–218`,
  `figures/bnb_scr.tex`): §2.
* `\label{eq:dual-point}` (`screening.tex:228–240`),
  `\label{prob:relax-node-subproblem}` (`supp_numerics.tex:138–162`): §3.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

/-! ### 1. Simultaneous pruning index sets $\mathcal{I}_0^\nu$ and $\mathcal{I}_1^\nu$ -/

section PruningDefs
variable {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
  (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (u : EuclideanSpace ℝ (Fin m)) (pBar : EReal)

/-- Zero-branch simultaneous pruning set of free indices with child dual value above `pBar`. -/
def prunedZeroSet : Finset (Fin n) := @Finset.filter (Fin n)
  (fun i ↦ ∃ hi : i ∈ ν.sFree, pBar < nodeDualFunc f A lam h (ν.childZero i hi) u)
  (Classical.decPred _) Finset.univ

theorem prunedZeroSet_def : prunedZeroSet f A lam h ν u pBar = @Finset.filter (Fin n)
  (fun i ↦ ∃ hi : i ∈ ν.sFree, pBar < nodeDualFunc f A lam h (ν.childZero i hi) u)
  (Classical.decPred _) Finset.univ := by rfl

/-- Nonzero-branch simultaneous pruning set of free indices with child dual value above `pBar`. -/
def prunedOneSet : Finset (Fin n) := @Finset.filter (Fin n)
  (fun i ↦ ∃ hi : i ∈ ν.sFree, pBar < nodeDualFunc f A lam h (ν.childOne i hi) u)
  (Classical.decPred _) Finset.univ

theorem prunedOneSet_def : prunedOneSet f A lam h ν u pBar = @Finset.filter (Fin n)
  (fun i ↦ ∃ hi : i ∈ ν.sFree, pBar < nodeDualFunc f A lam h (ν.childOne i hi) u)
  (Classical.decPred _) Finset.univ := by rfl
end PruningDefs

section PruningSets
variable {m n : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
  {lam : ℝ} {h : ℝ → EReal} {ν : BnBNode n} {u : EuclideanSpace ℝ (Fin m)} {pBar : EReal}

@[simp, grind =] theorem mem_prunedZeroSet_iff {i : Fin n} :
    i ∈ prunedZeroSet f A lam h ν u pBar ↔
      ∃ hi : i ∈ ν.sFree, pBar < nodeDualFunc f A lam h (ν.childZero i hi) u := by
  rw [prunedZeroSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

theorem prunedZeroSet_subset_sFree : prunedZeroSet f A lam h ν u pBar ⊆ ν.sFree :=
  fun _ hi ↦ (mem_prunedZeroSet_iff.mp hi).1

@[simp, grind =] theorem mem_prunedOneSet_iff {i : Fin n} :
    i ∈ prunedOneSet f A lam h ν u pBar ↔
      ∃ hi : i ∈ ν.sFree, pBar < nodeDualFunc f A lam h (ν.childOne i hi) u := by
  rw [prunedOneSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

theorem prunedOneSet_subset_sFree : prunedOneSet f A lam h ν u pBar ⊆ ν.sFree :=
  fun _ hi ↦ (mem_prunedOneSet_iff.mp hi).1

/-- For proper closed convex `f` and `h` with `l0OptimalVal f A lam h ≤ pBar`, no global minimizer
of `l0PrimalObj` lies in any child region indexed by `prunedZeroSet` or `prunedOneSet`. -/
theorem notMem_biUnion_pruned_regions {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : InGamma0 f) (hh : InGamma0 h) (hUB : l0OptimalVal f A lam h ≤ pBar)
    (hmin : IsMinOn (l0PrimalObj f A lam h) Set.univ xStar) :
    xStar ∉ (⋃ (i : Fin n) (hi : i ∈ prunedZeroSet f A lam h ν u pBar),
        (ν.childZero i (prunedZeroSet_subset_sFree hi)).region) ∪
      (⋃ (i : Fin n) (hi : i ∈ prunedOneSet f A lam h ν u pBar),
        (ν.childOne i (prunedOneSet_subset_sFree hi)).region) := by
  rintro (hx0 | hx1)
  · simp only [Set.mem_iUnion] at hx0; obtain ⟨i, hi, hreg⟩ := hx0
    exact notMem_region_of_lt_nodeDualFunc hf hh hUB (mem_prunedZeroSet_iff.mp hi).2 hmin hreg
  · simp only [Set.mem_iUnion] at hx1; obtain ⟨i, hi, hreg⟩ := hx1
    exact notMem_region_of_lt_nodeDualFunc hf hh hUB (mem_prunedOneSet_iff.mp hi).2 hmin hreg

/-- Full-node pruning: when `prunedZeroSet` and `prunedOneSet` intersect, no global minimizer of
`l0PrimalObj` lies in `ν.region`. -/
theorem notMem_region_of_prunedZeroSet_inter_nonempty {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : InGamma0 f) (hh : InGamma0 h) (hUB : l0OptimalVal f A lam h ≤ pBar)
    (hne : (prunedZeroSet f A lam h ν u pBar ∩ prunedOneSet f A lam h ν u pBar).Nonempty)
    (hmin : IsMinOn (l0PrimalObj f A lam h) Set.univ xStar) :
    xStar ∉ ν.region := by
  obtain ⟨i, hi⟩ := hne; obtain ⟨hi0, hi1⟩ := Finset.mem_inter.mp hi
  obtain ⟨hfree, hlt0⟩ := mem_prunedZeroSet_iff.mp hi0; intro hx
  rcases (ν.region_eq_childZero_union_childOne hfree ▸ hx) with hx0 | hx1
  · exact notMem_region_of_lt_nodeDualFunc hf hh hUB hlt0 hmin hx0
  · exact notMem_region_of_lt_nodeDualFunc hf hh hUB (mem_prunedOneSet_iff.mp hi1).2 hmin hx1

end PruningSets

/-! ### 2. Algorithm 1 (`algo:expansion-tree`) and Figure 2 (`fig:bnb-scr`) -/

section TreeExpansion
variable {m n : ℕ}

/-- Output of simultaneous-pruning tree expansion at a branch-and-bound node. -/
@[ext] structure TreeExpansionResult (n : ℕ) where
  /-- Surviving open node after simultaneous pruning, or `none` if `I₀ ∩ I₁ ≠ ∅`. -/
  surviving : Option (BnBNode n)
  /-- List of pruned child (or root) nodes emitted during expansion. -/
  pruned : List (BnBNode n)

/-- Canonical order-independent surviving node $(\mathcal{S}_0 \cup \mathcal{I}_1,
\mathcal{S}_1 \cup \mathcal{I}_0,
\mathcal{S}_\bullet \setminus (\mathcal{I}_0 \cup \mathcal{I}_1))$ after simultaneous pruning. -/
def BnBNode.expandSurviving (ν : BnBNode n) (iZero iOne : Finset (Fin n))
    (hiZero : iZero ⊆ ν.sFree) (hiOne : iOne ⊆ ν.sFree) (hdisj : Disjoint iZero iOne) :
    BnBNode n where
  sZero := ν.sZero ∪ iOne
  sOne := ν.sOne ∪ iZero
  sFree := ν.sFree \ (iZero ∪ iOne)
  disjoint_sZero_sOne := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr
      ⟨ν.disjoint_sZero_sOne, ν.disjoint_sZero_sFree.mono_right hiZero⟩,
     Finset.disjoint_union_right.mpr
      ⟨ν.disjoint_sOne_sFree.symm.mono_left hiOne, hdisj.symm⟩⟩
  disjoint_sZero_sFree := Finset.disjoint_union_left.mpr
    ⟨ν.disjoint_sZero_sFree.mono_right Finset.sdiff_subset, Finset.disjoint_left.mpr fun _ hj h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hj)⟩
  disjoint_sOne_sFree := Finset.disjoint_union_left.mpr
    ⟨ν.disjoint_sOne_sFree.mono_right Finset.sdiff_subset, Finset.disjoint_left.mpr fun _ hj h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hj)⟩
  union_eq_univ := by
    ext j; have hj := ν.mem_sZero_or_mem_sOne_or_mem_sFree j
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
    by_cases hj0 : j ∈ iZero <;> by_cases hj1 : j ∈ iOne <;> tauto

section ExpandSurvivingSimp
variable (ν : BnBNode n) (iZero iOne : Finset (Fin n)) (hiZero : iZero ⊆ ν.sFree)
  (hiOne : iOne ⊆ ν.sFree) (hdisj : Disjoint iZero iOne)

@[simp, grind =] theorem BnBNode.expandSurviving_sZero :
    (ν.expandSurviving iZero iOne hiZero hiOne hdisj).sZero = ν.sZero ∪ iOne := by rfl
@[simp, grind =] theorem BnBNode.expandSurviving_sOne :
    (ν.expandSurviving iZero iOne hiZero hiOne hdisj).sOne = ν.sOne ∪ iZero := by rfl
@[simp, grind =] theorem BnBNode.expandSurviving_sFree :
    (ν.expandSurviving iZero iOne hiZero hiOne hdisj).sFree = ν.sFree \ (iZero ∪ iOne) := by rfl

/-- `ν.expandSurviving` is a successor of `ν`. -/
theorem BnBNode.isSuccessor_expandSurviving :
    ν.IsSuccessor (ν.expandSurviving iZero iOne hiZero hiOne hdisj) :=
  BnBNode.isSuccessor_iff.mpr ⟨Finset.subset_union_left, Finset.subset_union_left⟩
end ExpandSurvivingSimp

/-- Recursive loop sequentially branching a node along `order` and accumulating pruned children. -/
def expandTreeLoop (iZero iOne : Finset (Fin n)) :
    List (Fin n) → BnBNode n → List (BnBNode n) → BnBNode n × List (BnBNode n)
  | [], ν, acc => (ν, acc)
  | i :: rest, ν, acc =>
    if hi : i ∈ ν.sFree then
      if i ∈ iZero then
        expandTreeLoop iZero iOne rest (ν.childOne i hi) (acc ++ [ν.childZero i hi])
      else if i ∈ iOne then
        expandTreeLoop iZero iOne rest (ν.childZero i hi) (acc ++ [ν.childOne i hi])
      else expandTreeLoop iZero iOne rest ν acc
    else expandTreeLoop iZero iOne rest ν acc

@[simp, grind =] theorem expandTreeLoop_nil (iZero iOne : Finset (Fin n)) (ν : BnBNode n)
    (acc : List (BnBNode n)) : expandTreeLoop iZero iOne [] ν acc = (ν, acc) := by rfl

theorem expandTreeLoop_cons (iZero iOne : Finset (Fin n)) (i : Fin n) (rest : List (Fin n))
    (ν : BnBNode n) (acc : List (BnBNode n)) :
    expandTreeLoop iZero iOne (i :: rest) ν acc =
      if hi : i ∈ ν.sFree then
        if i ∈ iZero then
          expandTreeLoop iZero iOne rest (ν.childOne i hi) (acc ++ [ν.childZero i hi])
        else if i ∈ iOne then
          expandTreeLoop iZero iOne rest (ν.childZero i hi) (acc ++ [ν.childOne i hi])
        else expandTreeLoop iZero iOne rest ν acc
      else expandTreeLoop iZero iOne rest ν acc := by rfl

/-- Simultaneous-pruning tree expansion along `order`, pruning the node if `iZero` meets `iOne`. -/
def expandTree (ν : BnBNode n) (iZero iOne : Finset (Fin n)) (order : List (Fin n)) :
    TreeExpansionResult n :=
  @ite (TreeExpansionResult n) (Disjoint iZero iOne) (Classical.propDecidable _)
    (let res := expandTreeLoop iZero iOne order ν []; ⟨some res.1, res.2⟩) ⟨none, [ν]⟩

theorem expandTree_def (ν : BnBNode n) (iZero iOne : Finset (Fin n)) (order : List (Fin n)) :
    expandTree ν iZero iOne order =
      @ite (TreeExpansionResult n) (Disjoint iZero iOne) (Classical.propDecidable _)
        (let res := expandTreeLoop iZero iOne order ν []; ⟨some res.1, res.2⟩) ⟨none, [ν]⟩ := by rfl

theorem expandTree_of_disjoint (ν : BnBNode n) {iZero iOne : Finset (Fin n)}
    (hdisj : Disjoint iZero iOne) (order : List (Fin n)) :
    expandTree ν iZero iOne order =
      let res := expandTreeLoop iZero iOne order ν []; ⟨some res.1, res.2⟩ := by
  rw [expandTree_def]; exact ite_eq_left hdisj

theorem expandTree_of_not_disjoint (ν : BnBNode n) {iZero iOne : Finset (Fin n)}
    (hnot : ¬ Disjoint iZero iOne) (order : List (Fin n)) :
    expandTree ν iZero iOne order = ⟨none, [ν]⟩ := by
  rw [expandTree_def]; exact ite_eq_right hnot

private lemma expandTreeLoop_eq_prod_append (iZero iOne : Finset (Fin n))
    (order : List (Fin n)) (ν : BnBNode n) (acc : List (BnBNode n)) :
    expandTreeLoop iZero iOne order ν acc =
      ((expandTreeLoop iZero iOne order ν []).1,
        acc ++ (expandTreeLoop iZero iOne order ν []).2) := by
  induction order generalizing ν acc with
  | nil => simp
  | cons i rest ih =>
    rw [expandTreeLoop_cons, expandTreeLoop_cons]; by_cases hi : i ∈ ν.sFree
    · rw [dite_eq_left hi, dite_eq_left hi]; by_cases hi0 : i ∈ iZero
      · rw [ite_eq_left hi0, ite_eq_left hi0, List.nil_append,
          ih (ν.childOne i hi) (acc ++ _), ih (ν.childOne i hi) [ν.childZero i hi]]; simp
      · rw [ite_eq_right hi0, ite_eq_right hi0]; by_cases hi1 : i ∈ iOne
        · rw [ite_eq_left hi1, ite_eq_left hi1, List.nil_append,
            ih (ν.childZero i hi) (acc ++ _), ih (ν.childZero i hi) [ν.childOne i hi]]; simp
        · rw [ite_eq_right hi1, ite_eq_right hi1]; exact ih ν acc
    · rw [dite_eq_right hi, dite_eq_right hi]; exact ih ν acc

private lemma partition_step {ν μ₀ ν' surv : BnBNode n} {pruned : List (BnBNode n)}
    (hnu : ν.region = μ₀.region ∪ ν'.region) (hdisj0 : Disjoint μ₀.region ν'.region)
    (hpart : ν'.region = surv.region ∪ ⋃ μ ∈ pruned, μ.region)
    (hds : ∀ μ ∈ pruned, Disjoint surv.region μ.region)
    (hpw : pruned.Pairwise (fun a b ↦ Disjoint a.region b.region)) :
    ν.region = surv.region ∪ ⋃ μ ∈ (μ₀ :: pruned), μ.region ∧
      (∀ μ ∈ (μ₀ :: pruned), Disjoint surv.region μ.region) ∧
      (μ₀ :: pruned).Pairwise (fun a b ↦ Disjoint a.region b.region) := by
  have hsurv : surv.region ⊆ ν'.region := hpart ▸ Set.subset_union_left
  have hpr : ∀ μ ∈ pruned, μ.region ⊆ ν'.region := fun μ hμ _ hx ↦
    hpart ▸ Or.inr (Set.mem_iUnion₂.mpr ⟨μ, hμ, hx⟩)
  refine ⟨?_, fun μ hμ ↦ (List.mem_cons.mp hμ).elim (fun h ↦ h ▸ (hdisj0.mono_right hsurv).symm)
    (hds μ), List.pairwise_cons.mpr ⟨fun μ hμ ↦ hdisj0.mono_right (hpr μ hμ), hpw⟩⟩
  rw [hnu, hpart]; ext x; simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, exists_prop]
  exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inr ⟨μ₀, Or.inl rfl, hx⟩) fun h ↦
      h.elim Or.inl fun ⟨μ, hμ, hxm⟩ ↦ Or.inr ⟨μ, Or.inr hμ, hxm⟩,
    fun h ↦ h.elim (fun hx ↦ Or.inr (Or.inl hx)) fun ⟨μ, hμ, hxm⟩ ↦
      hμ.elim (fun heq ↦ Or.inl (heq ▸ hxm)) fun hμ ↦ Or.inr (Or.inr ⟨μ, hμ, hxm⟩)⟩

private lemma expandTreeLoop_spec (iZero iOne : Finset (Fin n)) (hdisj : Disjoint iZero iOne)
    (order : List (Fin n)) :
    ∀ (ν : BnBNode n) (_ : order.Nodup) (hsub : ∀ i ∈ order, i ∈ ν.sFree)
      (_ : ∀ i ∈ order, i ∈ iZero ∪ iOne),
      (expandTreeLoop iZero iOne order ν []).1 =
        ν.expandSurviving (iZero ∩ order.toFinset) (iOne ∩ order.toFinset)
          (fun _ h ↦ hsub _ (List.mem_toFinset.mp (Finset.mem_inter.mp h).2))
          (fun _ h ↦ hsub _ (List.mem_toFinset.mp (Finset.mem_inter.mp h).2))
          (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left) ∧
      ν.region = (expandTreeLoop iZero iOne order ν []).1.region ∪
        (⋃ μ ∈ (expandTreeLoop iZero iOne order ν []).2, μ.region) ∧
      (∀ μ ∈ (expandTreeLoop iZero iOne order ν []).2,
        Disjoint (expandTreeLoop iZero iOne order ν []).1.region μ.region) ∧
      (expandTreeLoop iZero iOne order ν []).2.Pairwise
        (fun μ₁ μ₂ ↦ Disjoint μ₁.region μ₂.region) := by
  induction order with
  | nil => intro ν _ _ _; exact ⟨by refine BnBNode.ext_sZero_sOne ?_ ?_ <;> simp, by simp⟩
  | cons i rest ih =>
    intro ν hnodup hsub hunion
    obtain ⟨hi_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnodup
    have hi_free : i ∈ ν.sFree := hsub i List.mem_cons_self
    have hrest_u : ∀ j ∈ rest, j ∈ iZero ∪ iOne := fun j hj ↦ hunion j (List.mem_cons_of_mem i hj)
    have hrest_sdiff : ∀ j ∈ rest, j ∈ ν.sFree \ {i} := fun j hj ↦ Finset.mem_sdiff.mpr
      ⟨hsub j (List.mem_cons_of_mem i hj),
        Finset.notMem_singleton.mpr fun hji ↦ hi_not_rest (hji ▸ hj)⟩
    rw [expandTreeLoop_cons, dite_eq_left hi_free]
    rcases Finset.mem_union.mp (hunion i List.mem_cons_self) with hi0 | hi1
    · rw [ite_eq_left hi0, List.nil_append, expandTreeLoop_eq_prod_append]
      simp only [List.singleton_append]
      obtain ⟨hfst, hp, hds, hpw⟩ := ih (ν.childOne i hi_free) hrest_nd
        (fun j hj ↦ (BnBNode.childOne_sFree ν i hi_free).symm ▸ hrest_sdiff j hj) hrest_u
      refine ⟨?_, partition_step (ν.region_eq_childZero_union_childOne hi_free)
        (ν.disjoint_region_childZero_childOne hi_free) hp hds hpw⟩
      rw [hfst]; refine BnBNode.ext_sZero_sOne ?_ ?_ <;>
        · ext j; simp only [BnBNode.expandSurviving_sZero, BnBNode.expandSurviving_sOne,
            BnBNode.childOne_sZero, BnBNode.childOne_sOne, Finset.mem_union,
            Finset.mem_singleton, Finset.mem_inter, List.mem_toFinset, List.mem_cons]
          by_cases hji : j = i <;> simp [hji, hi0, Finset.disjoint_left.mp hdisj hi0]
    · have hi_not0 : i ∉ iZero := Finset.disjoint_right.mp hdisj hi1
      rw [ite_eq_right hi_not0, ite_eq_left hi1, List.nil_append, expandTreeLoop_eq_prod_append]
      simp only [List.singleton_append]
      obtain ⟨hfst, hp, hds, hpw⟩ := ih (ν.childZero i hi_free) hrest_nd
        (fun j hj ↦ (BnBNode.childZero_sFree ν i hi_free).symm ▸ hrest_sdiff j hj) hrest_u
      refine ⟨?_, partition_step
        ((ν.region_eq_childZero_union_childOne hi_free).trans (Set.union_comm _ _))
        (ν.disjoint_region_childZero_childOne hi_free).symm hp hds hpw⟩
      rw [hfst]; refine BnBNode.ext_sZero_sOne ?_ ?_ <;>
        · ext j; simp only [BnBNode.expandSurviving_sZero, BnBNode.expandSurviving_sOne,
            BnBNode.childZero_sZero, BnBNode.childZero_sOne, Finset.mem_union,
            Finset.mem_singleton, Finset.mem_inter, List.mem_toFinset, List.mem_cons]
          by_cases hji : j = i <;> simp [hji, hi1, hi_not0]

section OrderIndependentProps
variable {ν : BnBNode n} {iZero iOne : Finset (Fin n)} (hiZero : iZero ⊆ ν.sFree)
  (hiOne : iOne ⊆ ν.sFree) (hdisj : Disjoint iZero iOne) {order : List (Fin n)}

private lemma expandTreeLoop_full_spec (hnodup : order.Nodup)
    (hord : ∀ i : Fin n, i ∈ order ↔ i ∈ iZero ∪ iOne) :
    (expandTreeLoop iZero iOne order ν []).1 =
      ν.expandSurviving iZero iOne hiZero hiOne hdisj ∧
    ν.region = (ν.expandSurviving iZero iOne hiZero hiOne hdisj).region ∪
      (⋃ μ ∈ (expandTreeLoop iZero iOne order ν []).2, μ.region) ∧
    (∀ μ ∈ (expandTreeLoop iZero iOne order ν []).2,
      Disjoint (ν.expandSurviving iZero iOne hiZero hiOne hdisj).region μ.region) ∧
    (expandTreeLoop iZero iOne order ν []).2.Pairwise
      (fun μ₁ μ₂ ↦ Disjoint μ₁.region μ₂.region) := by
  have hsub : ∀ i ∈ order, i ∈ ν.sFree := fun i hi ↦
    (Finset.mem_union.mp ((hord i).mp hi)).elim (fun h ↦ hiZero h) (fun h ↦ hiOne h)
  have hsp := expandTreeLoop_spec iZero iOne hdisj order ν hnodup hsub fun i hi ↦ (hord i).mp hi
  have heq : (expandTreeLoop iZero iOne order ν []).1 =
      ν.expandSurviving iZero iOne hiZero hiOne hdisj := by
    rw [hsp.1]; refine BnBNode.ext_sZero_sOne ?_ ?_ <;>
      · ext j; simp only [BnBNode.expandSurviving_sZero, BnBNode.expandSurviving_sOne,
          Finset.mem_union, Finset.mem_inter, List.mem_toFinset, hord]; tauto
  exact ⟨heq, heq ▸ hsp.2⟩

/-- Order-independence of `expandTreeLoop`: the surviving node equals `ν.expandSurviving`. -/
theorem expandTreeLoop_fst_eq_expandSurviving (hnodup : order.Nodup)
    (hord : ∀ i : Fin n, i ∈ order ↔ i ∈ iZero ∪ iOne) :
    (expandTreeLoop iZero iOne order ν []).1 = ν.expandSurviving iZero iOne hiZero hiOne hdisj :=
  (expandTreeLoop_full_spec hiZero hiOne hdisj hnodup hord).1

/-- Order-independence of `expandTree` when `Disjoint iZero iOne`. -/
theorem expandTree_surviving_of_disjoint (hnodup : order.Nodup)
    (hord : ∀ i : Fin n, i ∈ order ↔ i ∈ iZero ∪ iOne) :
    (expandTree ν iZero iOne order).surviving =
      some (ν.expandSurviving iZero iOne hiZero hiOne hdisj) := by
  rw [expandTree_of_disjoint ν hdisj order]
  exact congrArg some (expandTreeLoop_fst_eq_expandSurviving hiZero hiOne hdisj hnodup hord)

/-- Exact partition of `ν.region` into the surviving region and the emitted pruned regions. -/
theorem region_eq_expandSurviving_union_pruned (hnodup : order.Nodup)
    (hord : ∀ i : Fin n, i ∈ order ↔ i ∈ iZero ∪ iOne) :
    ν.region = (ν.expandSurviving iZero iOne hiZero hiOne hdisj).region ∪
      (⋃ μ ∈ (expandTreeLoop iZero iOne order ν []).2, μ.region) :=
  (expandTreeLoop_full_spec hiZero hiOne hdisj hnodup hord).2.1

/-- Pairwise disjointness between the surviving region and all emitted pruned regions. -/
theorem disjoint_expandSurviving_pruned (hnodup : order.Nodup)
    (hord : ∀ i : Fin n, i ∈ order ↔ i ∈ iZero ∪ iOne) :
    (∀ μ ∈ (expandTreeLoop iZero iOne order ν []).2,
      Disjoint (ν.expandSurviving iZero iOne hiZero hiOne hdisj).region μ.region) ∧
    (expandTreeLoop iZero iOne order ν []).2.Pairwise
      (fun μ₁ μ₂ ↦ Disjoint μ₁.region μ₂.region) :=
  (expandTreeLoop_full_spec hiZero hiOne hdisj hnodup hord).2.2
end OrderIndependentProps

section DualPruningExpansion
variable {f : EuclideanSpace ℝ (Fin m) → EReal} {A : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ}
  {h : ℝ → EReal} {ν : BnBNode n} {u : EuclideanSpace ℝ (Fin m)} {pBar : EReal}

private lemma forall_mem_expandTreeLoop_lt_aux {ν₀ : BnBNode n} {iZero iOne : Finset (Fin n)}
    (h0 : ∀ i ∈ iZero, ∃ hi : i ∈ ν₀.sFree, pBar < nodeDualFunc f A lam h (ν₀.childZero i hi) u)
    (h1 : ∀ i ∈ iOne, ∃ hi : i ∈ ν₀.sFree, pBar < nodeDualFunc f A lam h (ν₀.childOne i hi) u)
    (order : List (Fin n)) :
    ∀ ν' : BnBNode n, ν₀.IsSuccessor ν' →
      ∀ μ ∈ (expandTreeLoop iZero iOne order ν' []).2, pBar < nodeDualFunc f A lam h μ u := by
  induction order with
  | nil => simp
  | cons i rest ih =>
    intro ν' hsucc μ hμ; rw [expandTreeLoop_cons] at hμ
    by_cases hi : i ∈ ν'.sFree
    · rw [dite_eq_left hi] at hμ
      by_cases hi0 : i ∈ iZero
      · rw [ite_eq_left hi0, expandTreeLoop_eq_prod_append] at hμ
        rcases List.mem_cons.mp (by simpa using hμ) with rfl | hμ
        · exact lt_nodeDualFunc_childZero_of_isSuccessor hsucc hi (h0 i hi0).2
        · exact ih (ν'.childOne i hi) (hsucc.trans (ν'.isSuccessor_childOne i hi)) μ hμ
      · rw [ite_eq_right hi0] at hμ
        by_cases hi1 : i ∈ iOne
        · rw [ite_eq_left hi1, expandTreeLoop_eq_prod_append] at hμ
          rcases List.mem_cons.mp (by simpa using hμ) with rfl | hμ
          · exact lt_nodeDualFunc_childOne_of_isSuccessor hsucc hi (h1 i hi1).2
          · exact ih (ν'.childZero i hi) (hsucc.trans (ν'.isSuccessor_childZero i hi)) μ hμ
        · rw [ite_eq_right hi1] at hμ; exact ih ν' hsucc μ hμ
    · rw [dite_eq_right hi] at hμ; exact ih ν' hsucc μ hμ

/-- Propagated dual pruning bound across `expandTreeLoop`: $D^\mu(\mathbf{u}) > \bar{p}$. -/
theorem forall_mem_expandTreeLoop_lt_nodeDualFunc (order : List (Fin n)) :
    ∀ μ ∈ (expandTreeLoop (prunedZeroSet f A lam h ν u pBar)
        (prunedOneSet f A lam h ν u pBar) order ν []).2, pBar < nodeDualFunc f A lam h μ u :=
  forall_mem_expandTreeLoop_lt_aux (fun _ hi ↦ mem_prunedZeroSet_iff.mp hi)
    (fun _ hi ↦ mem_prunedOneSet_iff.mp hi) order ν (BnBNode.IsSuccessor.refl ν)

/-- Propagated dual pruning bound for `expandTree` on disjoint pruning sets. -/
theorem forall_mem_expandTree_lt_nodeDualFunc
    (hdisj : Disjoint (prunedZeroSet f A lam h ν u pBar) (prunedOneSet f A lam h ν u pBar))
    (order : List (Fin n)) :
    ∀ μ ∈ (expandTree ν (prunedZeroSet f A lam h ν u pBar)
        (prunedOneSet f A lam h ν u pBar) order).pruned, pBar < nodeDualFunc f A lam h μ u := by
  rw [expandTree_of_disjoint ν hdisj order]; exact forall_mem_expandTreeLoop_lt_nodeDualFunc order

/-- Global minimizer preservation under simultaneous pruning: for proper closed convex `f` and `h`
with $\bar{p} \ge p^\star$, $\mathbf{x}^\star \in \mathcal{X}^\nu \iff
\mathbf{x}^\star \in \mathcal{X}^{\nu_{\mathrm{surv}}}$. -/
theorem mem_region_iff_mem_expandSurviving_of_isMinOn {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : InGamma0 f) (hh : InGamma0 h) (hUB : l0OptimalVal f A lam h ≤ pBar)
    (hdisj : Disjoint (prunedZeroSet f A lam h ν u pBar) (prunedOneSet f A lam h ν u pBar))
    (hmin : IsMinOn (l0PrimalObj f A lam h) Set.univ xStar) :
    xStar ∈ ν.region ↔ xStar ∈ (ν.expandSurviving (prunedZeroSet f A lam h ν u pBar)
      (prunedOneSet f A lam h ν u pBar) prunedZeroSet_subset_sFree
      prunedOneSet_subset_sFree hdisj).region := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ (ν.isSuccessor_expandSurviving _ _ prunedZeroSet_subset_sFree
      prunedOneSet_subset_sFree hdisj).region_subset hx⟩
  let order := (prunedZeroSet f A lam h ν u pBar ∪ prunedOneSet f A lam h ν u pBar).toList
  rw [region_eq_expandSurviving_union_pruned prunedZeroSet_subset_sFree
    prunedOneSet_subset_sFree hdisj (Finset.nodup_toList _) (fun _ ↦ Finset.mem_toList)] at hx
  rcases hx with hsurv | hpruned
  · exact hsurv
  · simp only [Set.mem_iUnion, exists_prop] at hpruned; obtain ⟨μ, hμ, hxμ⟩ := hpruned
    exact absurd hxμ (notMem_region_of_lt_nodeDualFunc hf hh hUB
      (forall_mem_expandTreeLoop_lt_nodeDualFunc order μ hμ) hmin)
end DualPruningExpansion

/-- Concrete two-step simultaneous-pruning tree expansion from the root node $\nu_0$ with empty
zero-pruning set, one-pruning set $\{i_0, i_1\}$ ($i_0 \ne i_1$), and `order = [i₀, i₁]`. -/
theorem figure2_bnb_scr_example (n : ℕ) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    let ν₀ := BnBNode.root n
    let ν₁ := ν₀.childZero i₀ (by simp [ν₀]); let ν₂ := ν₀.childOne i₀ (by simp [ν₀])
    let ν₃ := ν₁.childZero i₁ (by simp [ν₁, ν₀, hne.symm])
    let ν₄ := ν₁.childOne i₁ (by simp [ν₁, ν₀, hne.symm])
    expandTree ν₀ ∅ {i₀, i₁} [i₀, i₁] = ⟨some ν₃, [ν₂, ν₄]⟩ ∧
      ν₃.sZero = {i₀, i₁} ∧ ν₃.sOne = ∅ ∧ ν₃.sFree = Finset.univ \ {i₀, i₁} ∧
      ν₀.region = ν₃.region ∪ ν₂.region ∪ ν₄.region := by
  intro ν₀ ν₁ ν₂ ν₃ ν₄
  have hi₀_free : i₀ ∈ ν₀.sFree := by simp [ν₀]
  have hi₁_free : i₁ ∈ ν₁.sFree := by simp [ν₁, ν₀, hne.symm]
  have hexp : expandTree ν₀ ∅ {i₀, i₁} [i₀, i₁] = ⟨some ν₃, [ν₂, ν₄]⟩ := by
    rw [expandTree_of_disjoint ν₀ (Finset.disjoint_empty_left _) [i₀, i₁], expandTreeLoop_cons,
      dite_eq_left hi₀_free, ite_eq_right (Finset.notMem_empty _),
      ite_eq_left (Finset.mem_insert_self _ _), expandTreeLoop_eq_prod_append,
      expandTreeLoop_cons, dite_eq_left hi₁_free, ite_eq_right (Finset.notMem_empty _),
      ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
    simp [ν₁, ν₂, ν₃, ν₄]
  have hs0 : ν₃.sZero = {i₀, i₁} := by ext j; simp [ν₃, ν₁, ν₀, or_comm]
  have hs1 : ν₃.sOne = ∅ := by simp [ν₃, ν₁, ν₀]
  have hreg : ν₀.region = ν₃.region ∪ ν₂.region ∪ ν₄.region := by
    rw [ν₀.region_eq_childZero_union_childOne hi₀_free,
      ν₁.region_eq_childZero_union_childOne hi₁_free]
    change ν₃.region ∪ ν₄.region ∪ ν₂.region = ν₃.region ∪ ν₂.region ∪ ν₄.region
    ext x; simp only [Set.mem_union]; tauto
  exact ⟨hexp, hs0, hs1, by rw [ν₃.sFree_eq_compl, hs0, hs1, Finset.union_empty], hreg⟩

end TreeExpansion

/-! ### 3. Dual-iterate optimality (`eq:dual-point`) and working-set rules (Appendix B.2) -/

section AlgorithmicIntegration
variable {m n : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
  {lam : ℝ} {h : ℝ → EReal} {ν : BnBNode n}

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih => rw [Finset.sum_insert hjt, Finset.sum_insert hjt, EReal.coe_add, ih]

private lemma eq_coe_toReal_of_mem_subdiff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {φ : E → EReal} {x : E} {y : F}
    (hsub : y ∈ TauCeti.subdifferential B φ x) : φ x = ((φ x).toReal : EReal) :=
  (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential B hsub)
    (TauCeti.ne_bot_of_mem_subdifferential B hsub)).symm

private lemma inner_toEuclideanLin_eq_inner_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin A x, u⟫_ℝ = ⟪x, Matrix.toEuclideanLin Aᵀ u⟫_ℝ := by
  have hadj : (Matrix.toEuclideanLin Aᵀ) = (Matrix.toEuclideanLin A).adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [hadj, LinearMap.adjoint_inner_right]

private lemma nodeDualFunc_le_nodeRelaxObj_of_ne_bot
    (hf : ∀ y, f y ≠ ⊥) (hg : ∀ x, nodeBiconjRegFunc lam h ν x ≠ ⊥)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    nodeDualFunc f A lam h ν u ≤ nodeRelaxObj f A lam h ν x := by
  rw [nodeDualFunc_def, ← fenchelConjugate_nodeBiconjRegFunc lam h ν, nodeRelaxObj_def]
  rcases eq_or_ne (f (Matrix.toEuclideanLin A x)) ⊤ with hft | hft
  · rw [hft, EReal.top_add_of_ne_bot (hg x)]; exact le_top
  rcases eq_or_ne (nodeBiconjRegFunc lam h ν x) ⊤ with hgt | hgt
  · rw [hgt, EReal.add_top_of_ne_bot (hf _)]; exact le_top
  set r₁ := (f (Matrix.toEuclideanLin A x)).toReal; set r₂ := (nodeBiconjRegFunc lam h ν x).toReal
  have hr₁ : f (Matrix.toEuclideanLin A x) = (r₁ : EReal) := (EReal.coe_toReal hft (hf _)).symm
  have hr₂ : nodeBiconjRegFunc lam h ν x = (r₂ : EReal) := (EReal.coe_toReal hgt (hg x)).symm
  have hfy₁ := TauCeti.sub_le_fenchelConjugate (innerₗ _) f (Matrix.toEuclideanLin A x) (-u)
  have hfy₂ := TauCeti.sub_le_fenchelConjugate (innerₗ _) (nodeBiconjRegFunc lam h ν) x
    (Matrix.toEuclideanLin Aᵀ u)
  rw [innerₗ_apply_apply, inner_neg_right, inner_toEuclideanLin_eq_inner_transpose, hr₁,
    ← EReal.coe_sub] at hfy₁
  rw [innerₗ_apply_apply, hr₂, ← EReal.coe_sub] at hfy₂
  rw [sub_eq_add_neg, hr₁, hr₂, ← EReal.coe_add]
  refine (add_le_add (EReal.neg_le_neg_iff.mpr hfy₁) (EReal.neg_le_neg_iff.mpr hfy₂)).trans_eq ?_
  rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring

/-- Fenchel–Young equality for $-f^\star(-\mathbf{u})$ at a subgradient of $f$. -/
theorem neg_fenchelConjugate_neg_eq_of_mem_subdifferential {u : EuclideanSpace ℝ (Fin m)}
    {xHat : EuclideanSpace ℝ (Fin n)}
    (hu : -u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) f
      (Matrix.toEuclideanLin A xHat)) :
    -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u) =
      f (Matrix.toEuclideanLin A xHat) + ((⟪Matrix.toEuclideanLin A xHat, u⟫_ℝ : ℝ) : EReal) := by
  set r := (f (Matrix.toEuclideanLin A xHat)).toReal
  have hr : f (Matrix.toEuclideanLin A xHat) = (r : EReal) := eq_coe_toReal_of_mem_subdiff hu
  rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential _ hu, hr, innerₗ_apply_apply,
    inner_neg_right, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring

/-- Subgradient optimality for the first dual term: $-\mathbf{u} \in \partial
f(\mathbf{A}\hat{\mathbf{x}})$ maximizes $\mathbf{w} \mapsto -f^\star(-\mathbf{w}) -
\langle \mathbf{A}\hat{\mathbf{x}}, \mathbf{w} \rangle$. -/
theorem isMaxOn_dual_first_term_of_mem_subdifferential {u : EuclideanSpace ℝ (Fin m)}
    {xHat : EuclideanSpace ℝ (Fin n)}
    (hu : -u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) f
      (Matrix.toEuclideanLin A xHat)) :
    IsMaxOn (fun w ↦ -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-w) -
      ((⟪Matrix.toEuclideanLin A xHat, w⟫_ℝ : ℝ) : EReal)) Set.univ u := by
  rw [isMaxOn_univ_iff]; intro w; set y := Matrix.toEuclideanLin A xHat; set r := (f y).toReal
  have hr : f y = (r : EReal) := eq_coe_toReal_of_mem_subdiff hu
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f y (-w)
  rw [innerₗ_apply_apply, inner_neg_right, hr, ← EReal.coe_sub] at hsub
  have hneg := EReal.neg_le_neg_iff.mpr hsub; rw [← EReal.coe_neg] at hneg
  rw [neg_fenchelConjugate_neg_eq_of_mem_subdifferential hu, hr, ← EReal.coe_add, ← EReal.coe_sub,
    show ((r + ⟪y, u⟫_ℝ - ⟪y, u⟫_ℝ : ℝ) : EReal) = (r : EReal) by congr 1; ring, sub_eq_add_neg,
    ← EReal.coe_neg]
  refine (add_le_add hneg le_rfl).trans_eq ?_; rw [← EReal.coe_add]; congr 1; ring

/-- Fenchel–Rockafellar primal-dual optimality: joint subdifferential inclusions yield zero duality
gap and strong duality $d^\nu = r^\nu = D^\nu(\mathbf{u}^\star)$. -/
theorem primal_dual_optimality_of_mem_subdifferential {uStar : EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hu : -uStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) f
      (Matrix.toEuclideanLin A xStar))
    (hx : Matrix.toEuclideanLin Aᵀ uStar ∈ TauCeti.subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeBiconjRegFunc lam h ν) xStar) :
    nodeDualFunc f A lam h ν uStar = nodeRelaxObj f A lam h ν xStar ∧
      nodeDualVal f A lam h ν = nodeRelaxVal f A lam h ν ∧
      IsMinOn (nodeRelaxObj f A lam h ν) Set.univ xStar ∧
      IsMaxOn (nodeDualFunc f A lam h ν) Set.univ uStar := by
  have heq : nodeDualFunc f A lam h ν uStar = nodeRelaxObj f A lam h ν xStar := by
    set r₁ := (f (Matrix.toEuclideanLin A xStar)).toReal
    set r₂ := (nodeBiconjRegFunc lam h ν xStar).toReal
    have hr₁ : f (Matrix.toEuclideanLin A xStar) = (r₁ : EReal) := eq_coe_toReal_of_mem_subdiff hu
    have hr₂ : nodeBiconjRegFunc lam h ν xStar = (r₂ : EReal) := eq_coe_toReal_of_mem_subdiff hx
    have hg_conj := TauCeti.fenchelConjugate_eq_of_mem_subdifferential _ hx
    rw [fenchelConjugate_nodeBiconjRegFunc, innerₗ_apply_apply,
      ← inner_toEuclideanLin_eq_inner_transpose, hr₂, ← EReal.coe_sub] at hg_conj
    rw [nodeDualFunc_def, neg_fenchelConjugate_neg_eq_of_mem_subdifferential hu, hg_conj,
      nodeRelaxObj_def, hr₁, hr₂, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  have hweak := nodeDualFunc_le_nodeRelaxObj_of_ne_bot (A := A) (lam := lam) (ν := ν)
    (TauCeti.apply_ne_bot_of_mem_subdifferential _ hu)
    (TauCeti.apply_ne_bot_of_mem_subdifferential _ hx)
  refine ⟨heq, ?_, isMinOn_univ_iff.mpr fun x ↦ heq ▸ hweak uStar x,
    isMaxOn_univ_iff.mpr fun u ↦ (hweak u xStar).trans_eq heq.symm⟩
  rw [nodeDualVal_def, nodeRelaxVal_def]
  exact le_antisymm (iSup_le fun u ↦ le_iInf fun x ↦ hweak u x)
    ((iInf_le _ xStar).trans_eq heq.symm |>.trans (le_iSup _ uStar))

/-- Converse Fenchel–Rockafellar optimality: zero duality gap at finite primal objective values
implies both subdifferential inclusions. -/
theorem mem_subdifferential_of_nodeDualFunc_eq_nodeRelaxObj {uStar : EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (heq : nodeDualFunc f A lam h ν uStar = nodeRelaxObj f A lam h ν xStar)
    (hf_bot : f (Matrix.toEuclideanLin A xStar) ≠ ⊥)
    (hf_top : f (Matrix.toEuclideanLin A xStar) ≠ ⊤)
    (hg_bot : nodeBiconjRegFunc lam h ν xStar ≠ ⊥) (hg_top : nodeBiconjRegFunc lam h ν xStar ≠ ⊤) :
    (-uStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) f
      (Matrix.toEuclideanLin A xStar)) ∧
    (Matrix.toEuclideanLin Aᵀ uStar ∈ TauCeti.subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeBiconjRegFunc lam h ν) xStar) := by
  set a := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-uStar)
  set b := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (nodeBiconjRegFunc lam h ν) (Matrix.toEuclideanLin Aᵀ uStar)
  set r₁ := (f (Matrix.toEuclideanLin A xStar)).toReal
  set r₂ := (nodeBiconjRegFunc lam h ν xStar).toReal
  have ha_bot : a ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot _ hf_top (-uStar)
  have hb_bot : b ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot _ hg_top _
  have hr₁ : f _ = (r₁ : EReal) := (EReal.coe_toReal hf_top hf_bot).symm
  have hr₂ : nodeBiconjRegFunc lam h ν xStar = (r₂ : EReal) := (EReal.coe_toReal hg_top hg_bot).symm
  have heq' : -a - b = ((r₁ + r₂ : ℝ) : EReal) := by
    rwa [nodeDualFunc_def, ← fenchelConjugate_nodeBiconjRegFunc lam h ν, nodeRelaxObj_def,
      hr₁, hr₂, ← EReal.coe_add] at heq
  have ha_top : a ≠ ⊤ := fun hat ↦ by
    rw [hat, EReal.neg_top, sub_eq_add_neg] at heq'
    cases hb_eq : b <;> simp [hb_eq, ← EReal.coe_neg, -EReal.coe_add] at hb_bot heq'
  have hb_top : b ≠ ⊤ := fun hbt ↦ by
    rw [hbt, sub_eq_add_neg, EReal.neg_top] at heq'
    cases ha_eq : a <;> simp [ha_eq, ← EReal.coe_neg, -EReal.coe_add] at ha_bot heq'
  have ha_coe : a = (a.toReal : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
  have hb_coe : b = (b.toReal : EReal) := (EReal.coe_toReal hb_top hb_bot).symm
  rw [ha_coe, hb_coe, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq'
  have hfy₁ : -⟪xStar, Matrix.toEuclideanLin Aᵀ uStar⟫_ℝ ≤ r₁ + a.toReal := by
    simpa only [innerₗ_apply_apply, inner_neg_right, inner_toEuclideanLin_eq_inner_transpose] using
      TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ _) hf_top ha_top
  have hfy₂ : ⟪xStar, Matrix.toEuclideanLin Aᵀ uStar⟫_ℝ ≤ r₂ + b.toReal := by
    simpa only [innerₗ_apply_apply] using
      TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ _) hg_top hb_top
  refine ⟨(TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq _).mpr ?_,
    (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq _).mpr ?_⟩
  · change f _ + a = _; rw [hr₁, ha_coe, ← EReal.coe_add, innerₗ_apply_apply, inner_neg_right,
      inner_toEuclideanLin_eq_inner_transpose, EReal.coe_eq_coe_iff]; linarith
  · change nodeBiconjRegFunc _ _ _ _ + b = _; rw [hr₂, hb_coe, ← EReal.coe_add,
      innerₗ_apply_apply, EReal.coe_eq_coe_iff]; linarith

section WorkingSetDefs
variable (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
  (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n)

/-- Optimal value of the node relaxation restricted to vectors supported on the working set `W`. -/
def nodeWorkingSetVal (W : Finset (Fin n)) : EReal :=
  ⨅ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i ∉ W, x i = 0}, nodeRelaxObj f A lam h ν x

theorem nodeWorkingSetVal_def (W : Finset (Fin n)) : nodeWorkingSetVal f A lam h ν W =
  ⨅ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i ∉ W, x i = 0}, nodeRelaxObj f A lam h ν x := by rfl

/-- Working-set value is antitone in the working set `W`. -/
theorem nodeWorkingSetVal_anti {W₁ W₂ : Finset (Fin n)} (hsub : W₁ ⊆ W₂) :
    nodeWorkingSetVal f A lam h ν W₂ ≤ nodeWorkingSetVal f A lam h ν W₁ := by
  rw [nodeWorkingSetVal_def, nodeWorkingSetVal_def]
  exact le_iInf₂ fun x hx ↦ iInf₂_le x fun i hi2 ↦ hx i fun hi1 ↦ hi2 (hsub hi1)

/-- At $\mathcal{W} = \llbracket 1, n \rrbracket$, $r^\nu_{\llbracket 1, n \rrbracket} = r^\nu$. -/
theorem nodeWorkingSetVal_univ :
    nodeWorkingSetVal f A lam h ν Finset.univ = nodeRelaxVal f A lam h ν := by
  simp [nodeWorkingSetVal_def, nodeRelaxVal_def]

/-- Every working-set subproblem upper-bounds $r^\nu$: $r^\nu \le r^\nu_{\mathcal{W}}$. -/
theorem nodeRelaxVal_le_nodeWorkingSetVal (W : Finset (Fin n)) :
    nodeRelaxVal f A lam h ν ≤ nodeWorkingSetVal f A lam h ν W :=
  (nodeWorkingSetVal_univ f A lam h ν).symm ▸
    nodeWorkingSetVal_anti f A lam h ν (Finset.subset_univ W)
end WorkingSetDefs

/-- On any nonempty free set `ν.sFree`, some coordinate in `ν.sFree` maximizes `|x i|`. -/
theorem exists_branching_index_max_abs (hne : ν.sFree.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i ∈ ν.sFree, ∀ j ∈ ν.sFree, |x j| ≤ |x i| :=
  Finset.exists_max_image ν.sFree (fun i ↦ |x i|) hne

/-- Coordinatewise subdifferential assembly for $(g^\nu)^{\star\star}$ from scalar subgradients. -/
theorem mem_subdifferential_nodeBiconjRegFunc_of_coord (hh : InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {x : EuclideanSpace ℝ (Fin n)} {v : Fin n → ℝ} (hv : ∀ i : Fin n,
      v i ∈ TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (x i)) :
    WithLp.toLp 2 v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (nodeBiconjRegFunc lam h ν) x := by
  let r : Fin n → ℝ := fun i ↦ (nodeScalarBiconjReg lam h ν i (x i)).toReal
  have hr : ∀ i : Fin n, nodeScalarBiconjReg lam h ν i (x i) = (r i : EReal) :=
    fun i ↦ eq_coe_toReal_of_mem_subdiff (hv i)
  have hsum_val : nodeBiconjRegFunc lam h ν x = ((∑ i : Fin n, r i : ℝ) : EReal) := by
    rw [nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg lam hh hacc hh0 ν x, ereal_coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hr i
  rw [TauCeti.mem_subdifferential_iff, hsum_val]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x' ↦ ?_⟩
  rw [nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg lam hh hacc hh0 ν x']
  have hinner : innerₗ (EuclideanSpace ℝ (Fin n)) (x' - x) (WithLp.toLp 2 v) =
      ∑ i : Fin n, innerₗ ℝ (x' i - x i) (v i) := by rw [innerₗ_apply_apply, PiLp.inner_apply]; rfl
  rw [hinner, ← EReal.coe_add, ← Finset.sum_add_distrib, ereal_coe_sum]
  exact Finset.sum_le_sum fun i _ ↦ (EReal.coe_add _ _).symm ▸ hr i ▸
    TauCeti.add_le_of_mem_subdifferential _ (hv i) (x' i)

/-- Updated working set adding coordinates violating scalar Fermat inclusion at subgradient `g`. -/
def workingSetSubgradUpdate (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal)
    (ν : BnBNode n) (W : Finset (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := W ∪ @Finset.filter (Fin n)
  (fun i ↦ -⟪matrixCol A i, g⟫_ℝ ∉
    TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (x i))
  (Classical.decPred _) Finset.univ

theorem workingSetSubgradUpdate_def (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal)
    (ν : BnBNode n) (W : Finset (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : workingSetSubgradUpdate A lam h ν W g x =
      W ∪ @Finset.filter (Fin n) (fun i ↦ -⟪matrixCol A i, g⟫_ℝ ∉
        TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (x i))
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_workingSetSubgradUpdate_iff {W : Finset (Fin n)}
    {g : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ workingSetSubgradUpdate A lam h ν W g x ↔ i ∈ W ∨ -⟪matrixCol A i, g⟫_ℝ ∉
      TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (x i) := by
  rw [workingSetSubgradUpdate_def, Finset.mem_union,
    @Finset.mem_filter _ _ (Classical.decPred _)]; simp

/-- Fermat working-set stopping optimality for a chosen subgradient `g` of `f` at `A xW`. -/
theorem workingSetSubgrad_fermat_stop_optimal (hh : InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {W : Finset (Fin n)} {g : EuclideanSpace ℝ (Fin m)} {xW : EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) f
      (Matrix.toEuclideanLin A xW))
    (hW : ∀ i ∈ W, -⟪matrixCol A i, g⟫_ℝ ∈
      TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (xW i))
    (hstop : workingSetSubgradUpdate A lam h ν W g xW = W) :
    nodeDualFunc f A lam h ν (-g) = nodeRelaxObj f A lam h ν xW ∧
      nodeDualVal f A lam h ν = nodeRelaxVal f A lam h ν ∧
      IsMinOn (nodeRelaxObj f A lam h ν) Set.univ xW ∧
      IsMaxOn (nodeDualFunc f A lam h ν) Set.univ (-g) := by
  have hcoord : ∀ i : Fin n, -⟪matrixCol A i, g⟫_ℝ ∈
      TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (xW i) := fun i ↦
    if hiW : i ∈ W then hW i hiW else
      by_contra fun hnot ↦ hiW (hstop ▸ mem_workingSetSubgradUpdate_iff.mpr (Or.inr hnot))
  have hsub_full := mem_subdifferential_nodeBiconjRegFunc_of_coord hh hacc hh0 hcoord
  have hvec : WithLp.toLp 2 (fun i : Fin n ↦ -⟪matrixCol A i, g⟫_ℝ) =
      Matrix.toEuclideanLin Aᵀ (-g) := by
    ext i; rw [WithLp.ofLp_toLp, toEuclideanLin_transpose_apply, inner_neg_right]
  exact primal_dual_optimality_of_mem_subdifferential (by simpa using hg) (hvec ▸ hsub_full)

/-- Updated working set for $0 \notin \mathbf{a}_i^\mathrm{T}\partial f(\mathbf{A}\mathbf{x}) +
\partial (g_i^\nu)^{\star\star}(x_i)$. -/
def workingSetUpdate (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (W : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  W ∪ @Finset.filter (Fin n)
    (fun i ↦ ¬ ∃ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) f
        (Matrix.toEuclideanLin A x),
      -⟪matrixCol A i, g⟫_ℝ ∈
        TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (x i))
    (Classical.decPred _) Finset.univ

theorem workingSetUpdate_def (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (W : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    workingSetUpdate f A lam h ν W x = W ∪ @Finset.filter (Fin n)
      (fun i ↦ ¬ ∃ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) f
          (Matrix.toEuclideanLin A x), -⟪matrixCol A i, g⟫_ℝ ∈
          TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (x i))
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_workingSetUpdate_iff {W : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ workingSetUpdate f A lam h ν W x ↔ i ∈ W ∨
      ¬ ∃ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) f
          (Matrix.toEuclideanLin A x), -⟪matrixCol A i, g⟫_ℝ ∈
          TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (x i) := by
  rw [workingSetUpdate_def, Finset.mem_union, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and]

/-- Fermat working-set stopping optimality under the Minkowski set-sum rule when
$\partial f(\mathbf{A}\mathbf{x}^{\mathcal{W}}) = \{g\}$. -/
theorem workingSet_fermat_stop_optimal (hh : InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {W : Finset (Fin n)} {g : EuclideanSpace ℝ (Fin m)} {xW : EuclideanSpace ℝ (Fin n)}
    (hsub : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) f
      (Matrix.toEuclideanLin A xW) = {g})
    (hW : ∀ i ∈ W, -⟪matrixCol A i, g⟫_ℝ ∈
      TauCeti.subdifferential (innerₗ ℝ) (nodeScalarBiconjReg lam h ν i) (xW i))
    (hstop : workingSetUpdate f A lam h ν W xW = W) :
    nodeDualFunc f A lam h ν (-g) = nodeRelaxObj f A lam h ν xW ∧
      nodeDualVal f A lam h ν = nodeRelaxVal f A lam h ν ∧
      IsMinOn (nodeRelaxObj f A lam h ν) Set.univ xW ∧
      IsMaxOn (nodeDualFunc f A lam h ν) Set.univ (-g) := by
  refine workingSetSubgrad_fermat_stop_optimal hh hacc hh0 (hsub ▸ Set.mem_singleton g) hW ?_
  rw [← hstop]; ext i; simp [mem_workingSetSubgradUpdate_iff, mem_workingSetUpdate_iff, hsub]
end AlgorithmicIntegration
end Papers.arxiv_2406_03504
end
