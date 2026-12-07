module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chiara Cicolani, Elisa Continelli, and Cristina Pignotti, "Asymptotic consensus and flocking under
decaying persistent excitation on rooted digraphs", arXiv:2608.27263 (v1),
https://arxiv.org/abs/2608.27263. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Directed Graph Preliminaries, Generalized Persistent Excitation, and Series Estimates

This module formalizes the graph-theoretic notions, generalized persistent excitation condition,
and discrete product/series estimates from Chiara Cicolani, Elisa Continelli, and Cristina
Pignotti, *Asymptotic consensus and flocking under decaying persistent excitation on rooted
digraphs* (`arXiv:2608.27263v1`, Section 2):

1. **Adjacency indicator, in-neighborhoods, and loopless degree bounds (`namespace Digraph`)**:
   the real-valued reverse-arc indicator `Digraph.adjIndicator` (`χ_{ij} = 1` when `G.Adj j i`,
   meaning vertex `j` transmits information to vertex `i`, and `0` otherwise), its connection to
   `Digraph.inNeighborSet` and `Digraph.inDegree`, loopless self-loop exclusion and `|V| - 1`
   in-degree bounds, off-diagonal indicator sum identities, and predecessor-splitting identities
   along incoming arcs.
2. **Strong connectivity, depth, and rooted digraphs (`namespace Digraph`)**:
   distinct-pair characterization of `Digraph.IsStronglyConnected`, representation of the graph
   depth `Digraph.diam` as a finite maximum of pairwise directed distances, the rooted-at-`r`
   predicate `Digraph.IsRootedAt`, equivalence of `(∃ r, Digraph.IsRootedAt G r)` with
   `Digraph.IsQuasiStronglyConnected`, invariance of reachability, rootedness, extended/finite
   directed distances, and root eccentricity under `Digraph.loopless`, finite-distance and
   eccentricity (`γ_r = G.ecc r`) APIs under `IsRootedAt`, indexed shortest simple paths from the
   root, concrete witnesses (`outStarFinThree`), and the bounds `1 ≤ G.ecc r ≤ |V| - 1`.
3. **Generalized Persistence Excitation Condition (`namespace DelayedAlignment
open _root_.Digraph`)**:
   measurable `[0, 1]`-valued communication weight families `DelayedAlignment.IsBoundedWeightFamily`
   on `[0, +∞)` with interval integrability and integral bounds, the decaying persistent excitation
   predicate `DelayedAlignment.IsPersistentlyExcited`, reduction at `β = 0` to classical persistent
   excitation, constant-unit weight verification, monotonicity in `α_tilde`, and the unconditional
   bound `α_tilde ≤ T` on nontrivial rooted digraphs.
4. **Product, log-sum divergence, and stretched-exponential summability
   (`namespace DelayedAlignment
open _root_.Digraph`)**:
   product-to-exponential-log-sum identity on `Set.Ioo 0 1`, upper bound by `Real.exp (-∑ Γ k)`,
   divergence of `∑ c / (a + b * k) ^ p` for `0 ≤ p ≤ 1` and resulting decay of `∏ (1 - Γ k)` to
   `0`, quantitative integral-type lower bound on `∑ c / (a + b * k) ^ q` for `0 ≤ q < 1`, and
   summability of `Real.exp (-c * (a + b * n) ^ r)` for `r > 0`.

## Main declarations

- `Digraph.adjIndicator`, `Digraph.adjIndicator_def`, `Digraph.adjIndicator_eq_ite`,
  `Digraph.adjIndicator_of_adj`, `Digraph.adjIndicator_of_not_adj`,
  `Digraph.adjIndicator_nonneg`, `Digraph.adjIndicator_le_one`,
  `Digraph.adjIndicator_eq_one_iff`, `Digraph.adjIndicator_eq_zero_iff`,
  `Digraph.mem_inNeighborSet_iff_adjIndicator`
- `Digraph.IsLoopless.not_mem_inNeighborSet_self`, `Digraph.IsLoopless.inDegree_le_card_sub_one`,
  `Digraph.inDegree_loopless_le_card_sub_one`, `Digraph.sum_adjIndicator_ne_eq_inDegree_loopless`,
  `Digraph.IsLoopless.sum_adjIndicator_ne_eq_inDegree`,
  `Digraph.sum_adjIndicator_smul_filter_ne_eq_add`,
  `Digraph.sum_adjIndicator_mul_filter_ne_and_ne`
- `Digraph.isStronglyConnected_iff_forall_ne`, `Digraph.IsStronglyConnected.diam_eq_sup'_dist`
- `Digraph.IsRootedAt`, `Digraph.isRootedAt_def`, `Digraph.isRootedAt_iff`,
  `Digraph.isRootedAt_iff_forall_reflTransGen`, `Digraph.IsRootedAt.reflTransGen`,
  `Digraph.exists_isRootedAt_iff_isQuasiStronglyConnected`
- `Digraph.reflTransGen_loopless_iff`, `Digraph.isRootedAt_loopless_iff`,
  `Digraph.edist_loopless`, `Digraph.dist_loopless`, `Digraph.eccent_loopless`,
  `Digraph.ecc_loopless`
- `Digraph.IsRootedAt.edist_ne_top`, `Digraph.IsRootedAt.natCast_dist_eq_edist`,
  `Digraph.IsRootedAt.dist_eq_zero_iff`, `Digraph.IsRootedAt.dist_pos_of_ne`,
  `Digraph.IsRootedAt.eccent_ne_top`, `Digraph.IsRootedAt.natCast_ecc_eq_eccent`,
  `Digraph.IsRootedAt.dist_le_ecc`, `Digraph.IsRootedAt.ecc_le_iff`,
  `Digraph.IsRootedAt.exists_dist_eq_ecc`, `Digraph.IsRootedAt.ecc_eq_sup'_dist`,
  `Digraph.IsRootedAt.exists_shortest_path`, `Digraph.IsStronglyConnected.isRootedAt`,
  `Digraph.isRootedAt_outStarFinThree`, `Digraph.IsRootedAt.one_le_ecc`,
  `Digraph.IsRootedAt.ecc_le_card_sub_one`, `Digraph.IsRootedAt.exists_adj_from_root`
- `DelayedAlignment.IsBoundedWeightFamily`, `DelayedAlignment.isBoundedWeightFamily_def`,
  `DelayedAlignment.isBoundedWeightFamily_iff`,
  `DelayedAlignment.IsBoundedWeightFamily.aestronglyMeasurable_Ici`,
  `DelayedAlignment.IsBoundedWeightFamily.ae_mem_Icc_Ici`,
  `DelayedAlignment.IsBoundedWeightFamily.ae_nonneg_on_Icc`,
  `DelayedAlignment.IsBoundedWeightFamily.ae_le_one_on_Icc`,
  `DelayedAlignment.IsBoundedWeightFamily.integrableOn_Icc`,
  `DelayedAlignment.IsBoundedWeightFamily.intervalIntegrable`,
  `DelayedAlignment.IsBoundedWeightFamily.integral_nonneg`,
  `DelayedAlignment.IsBoundedWeightFamily.integral_le_sub`,
  `DelayedAlignment.IsBoundedWeightFamily.integral_mono_interval`,
  `DelayedAlignment.IsBoundedWeightFamily.of_measurable_mem_Icc`,
  `DelayedAlignment.isBoundedWeightFamily_const_one`
- `DelayedAlignment.IsPersistentlyExcited`, `DelayedAlignment.isPersistentlyExcited_def`,
  `DelayedAlignment.isPersistentlyExcited_iff`,
  `DelayedAlignment.IsPersistentlyExcited.beta_nonneg`,
  `DelayedAlignment.IsPersistentlyExcited.horizon_pos`,
  `DelayedAlignment.IsPersistentlyExcited.alpha_tilde_pos`,
  `DelayedAlignment.IsPersistentlyExcited.integral_ge`,
  `DelayedAlignment.IsPersistentlyExcited.loopless`,
  `DelayedAlignment.isPersistentlyExcited_zero_iff`,
  `DelayedAlignment.isPersistentlyExcited_const_one`,
  `DelayedAlignment.IsPersistentlyExcited.mono_alpha_tilde`,
  `DelayedAlignment.IsPersistentlyExcited.alpha_tilde_le_horizon`
- `DelayedAlignment.prod_one_sub_eq_exp_sum_log`,
  `DelayedAlignment.exp_sum_log_one_sub_le_exp_neg_sum`,
  `DelayedAlignment.tendsto_sum_div_affine_rpow_atTop`,
  `DelayedAlignment.tendsto_exp_sum_log_one_sub_zero`,
  `DelayedAlignment.sum_div_affine_rpow_ge`,
  `DelayedAlignment.summable_exp_neg_mul_affine_rpow`

## Source correspondence

- `GeneralizedPEC_27_August_26.tex` (`arXiv:2608.27263v1`,
  Section 2 `\label{2}`, lines 176–232, and analytical estimates in Sections 3–4):
  - Definition 2.1 (`\label{N_i}`, and `\label{chiij}` on lines 179–194,
    275–280): `Digraph.adjIndicator`, `Digraph.mem_inNeighborSet_iff_adjIndicator` (reusing
    `Digraph.inNeighborSet`, `Digraph.inDegree`, `Digraph.edist`, and `Digraph.dist`).
  - Remark 2.1 (lines 195–197) and predecessor sum splitting (line 407):
    `Digraph.IsLoopless.not_mem_inNeighborSet_self`, `Digraph.IsLoopless.inDegree_le_card_sub_one`,
    `Digraph.inDegree_loopless_le_card_sub_one`, `Digraph.sum_adjIndicator_ne_eq_inDegree_loopless`,
    `Digraph.sum_adjIndicator_mul_filter_ne_and_ne`.
  - Definition 2.2 (`\label{depth}`, lines 198–203): `Digraph.isStronglyConnected_iff_forall_ne`,
    `Digraph.IsStronglyConnected.diam_eq_sup'_dist`.
  - Definition 2.3 (`\label{rooted}`, lines 204–209): `Digraph.IsRootedAt`,
    `Digraph.exists_isRootedAt_iff_isQuasiStronglyConnected`, `Digraph.IsRootedAt.ecc_eq_sup'_dist`,
    `Digraph.IsRootedAt.exists_shortest_path`, and `Digraph.loopless` invariance lemmas.
  - Example 2.1 (lines 210–212): `Digraph.IsStronglyConnected.isRootedAt`,
    `Digraph.isRootedAt_outStarFinThree`.
  - Remark 2.2 (lines 213–215): `Digraph.IsRootedAt.one_le_ecc`,
    `Digraph.IsRootedAt.ecc_le_card_sub_one`, `Digraph.IsRootedAt.exists_adj_from_root`.
  - Definition 2.4 (`\label{GPE}`, lines 220–225):
    `DelayedAlignment.IsBoundedWeightFamily`, `DelayedAlignment.IsPersistentlyExcited`.
  - Remark 2.3 (lines 226–228): `DelayedAlignment.isPersistentlyExcited_zero_iff`.
  - Remark 2.4 (lines 229–231) and scaling/horizon bounds (lines 301–303):
    `DelayedAlignment.isPersistentlyExcited_const_one`,
    `DelayedAlignment.IsPersistentlyExcited.mono_alpha_tilde`,
    `DelayedAlignment.IsPersistentlyExcited.alpha_tilde_le_horizon`.
  - Discrete product, divergence, power-sum integral bound, and stretched-exponential summability
    (lines 520–530 and 808–835): `DelayedAlignment.prod_one_sub_eq_exp_sum_log`,
    `DelayedAlignment.exp_sum_log_one_sub_le_exp_neg_sum`,
    `DelayedAlignment.tendsto_sum_div_affine_rpow_atTop`,
    `DelayedAlignment.tendsto_exp_sum_log_one_sub_zero`,
    `DelayedAlignment.sum_div_affine_rpow_ge`,
    `DelayedAlignment.summable_exp_neg_mul_affine_rpow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27263

open Filter Finset Function MeasureTheory Relation Set

namespace Digraph
open _root_.Digraph

section AdjIndicator
variable {V : Type*}

/-- The real-valued incoming-arc indicator `χ_{ij}` of a digraph `G`, equal to `1` when `(j, i)` is
a directed arc of `G` (`G.Adj j i`, meaning `j` transmits information to `i`) and `0` otherwise. -/
noncomputable def adjIndicator (G : Digraph V) (i j : V) : ℝ := by
  classical exact if G.Adj j i then 1 else 0

/-- Definitional unfolding of `Digraph.adjIndicator`. -/
lemma adjIndicator_def (G : Digraph V) (i j : V) :
    Digraph.adjIndicator G i j = @ite ℝ (G.Adj j i) (Classical.propDecidable _) 1 0 := by rfl

/-- Evaluation of `Digraph.adjIndicator` as an `if`-expression under `[DecidableRel G.Adj]`. -/
theorem adjIndicator_eq_ite (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    Digraph.adjIndicator G i j = if G.Adj j i then 1 else 0 := by
  rw [adjIndicator_def]
  split_ifs <;> rfl

/-- When `G.Adj j i` holds, the incoming-arc indicator `Digraph.adjIndicator G i j` equals `1`. -/
@[simp, grind =] theorem adjIndicator_of_adj {G : Digraph V} {i j : V} (h : G.Adj j i) :
    Digraph.adjIndicator G i j = 1 := by
  rw [adjIndicator_def]
  split_ifs
  rfl

/-- When `¬ G.Adj j i`, the incoming-arc indicator `Digraph.adjIndicator G i j` equals `0`. -/
@[simp, grind =] theorem adjIndicator_of_not_adj {G : Digraph V} {i j : V} (h : ¬ G.Adj j i) :
    Digraph.adjIndicator G i j = 0 := by
  rw [adjIndicator_def]
  split_ifs
  rfl

/-- The incoming-arc indicator `Digraph.adjIndicator G i j` is nonnegative for all `i, j : V`. -/
theorem adjIndicator_nonneg (G : Digraph V) (i j : V) : 0 ≤ Digraph.adjIndicator G i j := by
  by_cases h : G.Adj j i <;> simp [h]

/-- The incoming-arc indicator `Digraph.adjIndicator G i j` is bounded above by `1` for all `i,
  j : V`. -/
theorem adjIndicator_le_one (G : Digraph V) (i j : V) : Digraph.adjIndicator G i j ≤ 1 := by
  by_cases h : G.Adj j i <;> simp [h]

/-- `Digraph.adjIndicator G i j = 1` holds if and only if `G.Adj j i`. -/
@[grind =] theorem adjIndicator_eq_one_iff {G : Digraph V} {i j : V} :
    Digraph.adjIndicator G i j = 1 ↔ G.Adj j i := by
  by_cases h : G.Adj j i <;> simp [h]

/-- `Digraph.adjIndicator G i j = 0` holds if and only if `¬ G.Adj j i`. -/
@[grind =] theorem adjIndicator_eq_zero_iff {G : Digraph V} {i j : V} :
    Digraph.adjIndicator G i j = 0 ↔ ¬ G.Adj j i := by
  by_cases h : G.Adj j i <;> simp [h]

/-- A vertex `j` belongs to the in-neighborhood `G.inNeighborSet i` if and only if
`Digraph.adjIndicator G i j = 1`. -/
theorem mem_inNeighborSet_iff_adjIndicator {G : Digraph V} {i j : V} :
    j ∈ G.inNeighborSet i ↔ Digraph.adjIndicator G i j = 1 := by
  rw [mem_inNeighborSet_iff, adjIndicator_eq_one_iff]

/-- In a loopless digraph `G`, no vertex belongs to its own in-neighborhood. -/
theorem IsLoopless.not_mem_inNeighborSet_self {G : Digraph V} (h : G.IsLoopless) (i : V) :
    i ∉ G.inNeighborSet i :=
  h.not_adj_self i

/-- In a loopless digraph on a finite vertex type `V`, every vertex has in-degree at most
`Fintype.card V - 1`. -/
theorem IsLoopless.inDegree_le_card_sub_one [Fintype V] {G : Digraph V} (h : G.IsLoopless)
    (i : V) : G.inDegree i ≤ Fintype.card V - 1 := by
  classical
  rw [inDegree_eq_card_filter, ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i)]
  refine Finset.card_le_card fun j hj ↦ ?_
  have hadj : G.Adj j i := (Finset.mem_filter.mp hj).2
  exact Finset.mem_erase.mpr ⟨h.ne_of_adj hadj, Finset.mem_univ j⟩

/-- On any finite digraph `G`, the in-degree of `i` in the loopless truncation `G.loopless` is at
most `Fintype.card V - 1`. -/
theorem inDegree_loopless_le_card_sub_one [Fintype V] (G : Digraph V) (i : V) :
    G.loopless.inDegree i ≤ Fintype.card V - 1 :=
  IsLoopless.inDegree_le_card_sub_one (isLoopless_loopless G) i

/-- Summing `Digraph.adjIndicator G i j` over all `j ≠ i` yields `(G.loopless.inDegree i : ℝ)`. -/
theorem sum_adjIndicator_ne_eq_inDegree_loopless [Fintype V] [DecidableEq V] (G : Digraph V)
    (i : V) :
    (∑ j ∈ Finset.univ.filter (· ≠ i),
      Digraph.adjIndicator G i j) = (G.loopless.inDegree i : ℝ) := by
  classical
  rw [inDegree_eq_card_filter]
  have hrew :
      ∑ j ∈ Finset.univ.filter (· ≠ i), Digraph.adjIndicator G i j =
        ∑ j ∈ Finset.univ.filter (· ≠ i), if G.Adj j i then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ adjIndicator_eq_ite G i j
  rw [hrew, Finset.sum_boole, Finset.filter_filter]
  congr 2
  ext j
  simp [loopless_adj, and_comm]

/-- In a loopless finite digraph `G`, summing `Digraph.adjIndicator G i j` over `j ≠ i` equals
`(G.inDegree i : ℝ)`. -/
theorem IsLoopless.sum_adjIndicator_ne_eq_inDegree [Fintype V] [DecidableEq V] {G : Digraph V}
    (h : G.IsLoopless) (i : V) :
    (∑ j ∈ Finset.univ.filter (· ≠ i), Digraph.adjIndicator G i j) = (G.inDegree i : ℝ) := by
  rw [sum_adjIndicator_ne_eq_inDegree_loopless G i, isLoopless_iff_loopless_eq.mp h]

/-- If `G.Adj r i` and `r ≠ i`, the incoming-indicator weighted sum over `j ≠ i` splits off the
`r`-term cleanly in any `ℝ`-module. -/
theorem sum_adjIndicator_smul_filter_ne_eq_add [Fintype V] [DecidableEq V] {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {G : Digraph V} {i r : V} (hadj : G.Adj r i) (hne : r ≠ i)
    (f : V → E) :
    (∑ j ∈ Finset.univ.filter (· ≠ i), Digraph.adjIndicator G i j • f j) =
      (∑ j ∈ Finset.univ.filter (fun j ↦
        j ≠ i ∧ j ≠ r), Digraph.adjIndicator G i j • f j) + f r := by
  have hr_mem : r ∈ Finset.univ.filter (· ≠ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
  have herase :
      (Finset.univ.filter (· ≠ i)).erase r = Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ r) := by
    ext j
    simp [and_comm]
  rw [← Finset.sum_erase_add _ _ hr_mem, herase, adjIndicator_of_adj hadj, one_smul]

/-- If `G.Adj r i` and `r ≠ i`,
  summing `Digraph.adjIndicator G i j * b j` over `j ≠ i` and `j ≠ r` equals
the sum over `j ≠ i` minus `b r`. -/
theorem sum_adjIndicator_mul_filter_ne_and_ne [Fintype V] [DecidableEq V] {G : Digraph V}
    {i r : V} (hadj : G.Adj r i) (hne : r ≠ i) (b : V → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ r), Digraph.adjIndicator G i j * b j) =
      (∑ j ∈ Finset.univ.filter (· ≠ i), Digraph.adjIndicator G i j * b j) - b r := by
  simpa only [smul_eq_mul, add_sub_cancel_right] using
    congrArg (· - b r) (sum_adjIndicator_smul_filter_ne_eq_add hadj hne b).symm

end AdjIndicator

section StrongConnectivityAndRooted
variable {V : Type*}

/-- A digraph `G` is strongly connected if and only if for every pair of distinct vertices `i ≠ j`,
`j` is reachable from `i` along `Relation.ReflTransGen G.Adj`. -/
theorem isStronglyConnected_iff_forall_ne {G : Digraph V} :
    G.IsStronglyConnected ↔ ∀ i j : V, i ≠ j → ReflTransGen G.Adj i j := by
  rw [isStronglyConnected_iff_forall_reflTransGen]
  refine ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · exact .refl
  · exact h i j hij

/-- In a strongly connected finite nonempty digraph, the diameter (depth) `G.diam` equals the
maximum of `G.dist p.1 p.2` over all ordered vertex pairs `p : V × V`. -/
theorem IsStronglyConnected.diam_eq_sup'_dist [Fintype V] [Nonempty V] {G : Digraph V}
    (hG : G.IsStronglyConnected) :
    G.diam = Finset.univ.sup' Finset.univ_nonempty (fun p : V × V ↦ G.dist p.1 p.2) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun p _ ↦ hG.dist_le_diam p.1 p.2)
  obtain ⟨u, v, huv⟩ := hG.exists_dist_eq_diam
  exact huv ▸ Finset.le_sup' (fun p : V × V ↦ G.dist p.1 p.2) (Finset.mem_univ (u, v))

/-- A digraph `G` is rooted at `r : V` if every vertex `i ≠ r` is reachable from `r` along a
directed path (`Relation.ReflTransGen G.Adj r i`). -/
def IsRootedAt (G : Digraph V) (r : V) : Prop :=
  ∀ i : V, i ≠ r → ReflTransGen G.Adj r i

/-- Definitional unfolding of `Digraph.IsRootedAt`. -/
lemma isRootedAt_def (G : Digraph V) (r : V) :
    Digraph.IsRootedAt G r = ∀ i : V, i ≠ r → ReflTransGen G.Adj r i := by rfl

/-- Characterization of `Digraph.IsRootedAt` on distinct target vertices. -/
@[grind =] theorem isRootedAt_iff {G : Digraph V} {r : V} :
    Digraph.IsRootedAt G r ↔ ∀ i : V, i ≠ r → ReflTransGen G.Adj r i := .rfl

/-- `G` is rooted at `r` if and only if every vertex `i : V` (including `r` itself) is reachable
from `r` via `Relation.ReflTransGen G.Adj`. -/
theorem isRootedAt_iff_forall_reflTransGen {G : Digraph V} {r : V} :
    Digraph.IsRootedAt G r ↔ ∀ i : V, ReflTransGen G.Adj r i := by
  rw [isRootedAt_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
  rcases eq_or_ne i r with rfl | hir
  · exact .refl
  · exact h i hir

/-- If `G` is rooted at `r`, then every vertex `i : V` is reachable from `r`. -/
theorem IsRootedAt.reflTransGen {G : Digraph V} {r : V} (h : Digraph.IsRootedAt G r) (i : V) :
    ReflTransGen G.Adj r i :=
  isRootedAt_iff_forall_reflTransGen.mp h i

/-- A digraph admits a root vertex if and only if it is quasi-strongly connected. -/
theorem exists_isRootedAt_iff_isQuasiStronglyConnected {G : Digraph V} :
    (∃ r, Digraph.IsRootedAt G r) ↔ G.IsQuasiStronglyConnected := by
  rw [isQuasiStronglyConnected_iff]
  exact exists_congr fun _ ↦ isRootedAt_iff_forall_reflTransGen

/-- Deleting self-loops leaves reflexive-transitive reachability unchanged. -/
@[simp] theorem reflTransGen_loopless_iff {G : Digraph V} {u v : V} :
    ReflTransGen G.loopless.Adj u v ↔ ReflTransGen G.Adj u v := by
  refine ⟨ReflTransGen.mono G.loopless_le u v, fun h ↦ ?_⟩
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    rcases eq_or_ne x y with rfl | hne
    · exact ih
    · exact ih.tail ((G.loopless_adj x y).mpr ⟨hxy, hne⟩)

/-- Deleting self-loops preserves and reflects being rooted at `r`. -/
@[simp] theorem isRootedAt_loopless_iff {G : Digraph V} {r : V} :
    Digraph.IsRootedAt G.loopless r ↔ Digraph.IsRootedAt G r := by
  simp only [isRootedAt_iff, reflTransGen_loopless_iff]

private def liftPathToLoopless {G : Digraph V} {u : V} :
    ∀ {v : V} (p : TauCeti.ArrowWalk G.AdjHom u v), p.IsPath →
      {q : TauCeti.ArrowWalk G.loopless.AdjHom u v // q.length = p.length}
  | _, @Quiver.Path.nil _ .(_) _, _ => ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  | _, @Quiver.Path.cons _ .(_) _ x y p e, hp =>
    let ⟨q, hq⟩ := liftPathToLoopless p hp.of_cons
    have hxy : x ≠ y := by
      intro heq
      subst heq
      have hnodup : (TauCeti.ArrowWalk.vertices p ++ [x]).Nodup := by
        have h := (TauCeti.ArrowWalk.isPath_def (TauCeti.ArrowWalk.cons p e)).mp hp
        rwa [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] at h
      exact (List.nodup_append.mp hnodup).2.2 x
        (@Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ u x p) x (List.mem_singleton_self x) rfl
    ⟨q.cons ⟨(G.loopless_adj x y).mpr ⟨e.down, hxy⟩⟩, congrArg (· + 1) hq⟩

/-- Deleting self-loops leaves the extended directed distance `Digraph.edist` unchanged. -/
@[simp] theorem edist_loopless (G : Digraph V) (u v : V) :
    G.loopless.edist u v = G.edist u v := by
  refine le_antisymm ?_ (edist_anti G.loopless_le u v)
  rcases eq_or_ne (G.edist u v) ⊤ with htop | hne
  · simp [htop]
  · lift G.edist u v to ℕ using hne with n hn
    obtain ⟨p, hp, hlen⟩ := exists_isPath_length_eq_of_edist_eq_coe hn.symm
    obtain ⟨q, hq⟩ := liftPathToLoopless p hp
    exact (edist_le_length q).trans_eq (by simp [hq, hlen])

/-- Deleting self-loops leaves the `ℕ`-valued directed distance `Digraph.dist` unchanged. -/
@[simp] theorem dist_loopless (G : Digraph V) (u v : V) :
    G.loopless.dist u v = G.dist u v := by
  rw [dist_def, dist_def, edist_loopless]

/-- Deleting self-loops leaves the extended out-eccentricity `Digraph.eccent` unchanged. -/
@[simp] theorem eccent_loopless (G : Digraph V) (r : V) :
    G.loopless.eccent r = G.eccent r := by
  simp only [eccent_def, edist_loopless]

/-- Deleting self-loops leaves the `ℕ`-valued out-eccentricity `Digraph.ecc` unchanged. -/
@[simp] theorem ecc_loopless (G : Digraph V) (r : V) :
    G.loopless.ecc r = G.ecc r := by
  rw [ecc_def, ecc_def, eccent_loopless]

/-- If `G` is rooted at `r`, the extended directed distance from `r` to any vertex `i` is finite. -/
theorem IsRootedAt.edist_ne_top {G : Digraph V} {r : V} (h : Digraph.IsRootedAt G r) (i : V) :
    G.edist r i ≠ ⊤ :=
  edist_ne_top_iff_reflTransGen.mpr (Digraph.IsRootedAt.reflTransGen h i)

/-- If `G` is rooted at `r`, `(G.dist r i : ℕ∞)` agrees with `G.edist r i` for every `i : V`. -/
@[grind =] theorem IsRootedAt.natCast_dist_eq_edist {G : Digraph V} {r : V}
    (h : Digraph.IsRootedAt G r) (i : V) : (G.dist r i : ℕ∞) = G.edist r i := by
  rw [dist_def]
  exact ENat.natCast_toNat (Digraph.IsRootedAt.edist_ne_top h i)

/-- If `G` is rooted at `r`, `G.dist r i = 0` holds if and only if `i = r`. -/
theorem IsRootedAt.dist_eq_zero_iff {G : Digraph V} {r : V} (h : Digraph.IsRootedAt G r) {i : V} :
    G.dist r i = 0 ↔ i = r := by
  rw [← Nat.cast_eq_zero (R :=
    ℕ∞), Digraph.IsRootedAt.natCast_dist_eq_edist h, edist_eq_zero_iff, eq_comm]

/-- If `G` is rooted at `r`, every vertex `i ≠ r` has positive directed distance from `r`. -/
theorem IsRootedAt.dist_pos_of_ne {G : Digraph V} {r i : V} (h : Digraph.IsRootedAt G r)
    (hne : i ≠ r) :
    0 < G.dist r i :=
  Nat.pos_of_ne_zero ((Digraph.IsRootedAt.dist_eq_zero_iff h).not.mpr hne)

/-- On a finite vertex type, a root `r` of `G` has finite extended eccentricity `G.eccent r ≠ ⊤`. -/
theorem IsRootedAt.eccent_ne_top [Finite V] {G : Digraph V} {r : V} (h : Digraph.IsRootedAt G r) :
    G.eccent r ≠ ⊤ := by
  obtain ⟨i, hi⟩ := G.exists_edist_eq_eccent_of_finite r
  exact hi ▸ Digraph.IsRootedAt.edist_ne_top h i

/-- On a finite vertex type, `(G.ecc r : ℕ∞)` agrees with `G.eccent r` when `G` is rooted at `r`. -/
@[grind =] theorem IsRootedAt.natCast_ecc_eq_eccent [Finite V] {G : Digraph V} {r : V}
    (h : Digraph.IsRootedAt G r) : (G.ecc r : ℕ∞) = G.eccent r := by
  rw [ecc_def]
  exact ENat.natCast_toNat (Digraph.IsRootedAt.eccent_ne_top h)

/-- On a finite digraph rooted at `r`, every vertex `i` satisfies `G.dist r i ≤ G.ecc r`. -/
theorem IsRootedAt.dist_le_ecc [Finite V] {G : Digraph V} {r : V} (h : Digraph.IsRootedAt G r)
    (i : V) :
    G.dist r i ≤ G.ecc r := by
  rw [← Nat.cast_le (α := ℕ∞), Digraph.IsRootedAt.natCast_dist_eq_edist h,
    Digraph.IsRootedAt.natCast_ecc_eq_eccent h]
  exact edist_le_eccent

/-- Upper-bound characterization of `G.ecc r` on a finite digraph rooted at `r`. -/
theorem IsRootedAt.ecc_le_iff [Finite V] {G : Digraph V} {r : V} (h : Digraph.IsRootedAt G r)
    {k : ℕ} :
    G.ecc r ≤ k ↔ ∀ i : V, G.dist r i ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), Digraph.IsRootedAt.natCast_ecc_eq_eccent h, eccent_le_iff]
  exact forall_congr' fun i ↦ by
    rw [← Nat.cast_le (α := ℕ∞), Digraph.IsRootedAt.natCast_dist_eq_edist h]

/-- On a finite digraph rooted at `r`, the root eccentricity `G.ecc r` is attained at some vertex.
-/
theorem IsRootedAt.exists_dist_eq_ecc [Finite V] {G : Digraph V} {r : V}
    (h : Digraph.IsRootedAt G r) :
    ∃ i : V, G.dist r i = G.ecc r := by
  obtain ⟨i, hi⟩ := G.exists_edist_eq_eccent_of_finite r
  exact ⟨i, Nat.cast_injective (R := ℕ∞)
    ((Digraph.IsRootedAt.natCast_dist_eq_edist h i).trans (hi.trans
      (Digraph.IsRootedAt.natCast_ecc_eq_eccent h).symm))⟩

/-- On a finite digraph rooted at `r`, the distance from the root `G.ecc r` equals the finite
maximum of `G.dist r i` over `i ∈ Finset.univ`. -/
theorem IsRootedAt.ecc_eq_sup'_dist [Fintype V] {G : Digraph V} {r : V} (h : Digraph.IsRootedAt G
  r) :
    G.ecc r = Finset.univ.sup' ⟨r, Finset.mem_univ r⟩ (G.dist r) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ Digraph.IsRootedAt.dist_le_ecc h i)
  obtain ⟨i, hi⟩ := Digraph.IsRootedAt.exists_dist_eq_ecc h
  exact hi ▸ Finset.le_sup' (G.dist r) (Finset.mem_univ i)

/-- Every vertex `i` in a digraph rooted at `r` is joined from `r` by an injective shortest vertex
sequence `seq : Fin (p + 1) → V` of exact length `p = G.dist r i` whose consecutive vertices are
distinct and adjacent in `G`. -/
theorem IsRootedAt.exists_shortest_path {G : Digraph V} {r : V} (h : Digraph.IsRootedAt G r) (i :
  V) :
    ∃ (p : ℕ) (seq : Fin (p + 1) → V),
      p = G.dist r i ∧
      Function.Injective seq ∧
      seq 0 = r ∧
      seq (Fin.last p) = i ∧
      ∀ k : Fin p, G.Adj (seq k.castSucc) (seq k.succ) ∧ seq k.castSucc ≠ seq k.succ := by
  obtain ⟨w, hw, hlen⟩ :=
    exists_isPath_length_eq_of_edist_eq_coe (Digraph.IsRootedAt.natCast_dist_eq_edist h i).symm
  have hwlen : w.vertices.length = G.dist r i + 1 := by
    rw [@Quiver.Path.vertices_length V ⟨G.AdjHom⟩ r i w]
    exact congrArg (· + 1) hlen
  have hnodup : w.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def w).mp hw
  let seq : Fin (G.dist r i + 1) → V := fun k ↦ w.vertices[k.val]'(by omega)
  have hinj : Injective seq := fun a b hab ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  refine ⟨G.dist r i, seq, rfl, hinj, ?_, ?_, fun k ↦ ?_⟩
  · exact @Quiver.Path.getElem_vertices_zero V ⟨G.AdjHom⟩ r i w
  · have hne : w.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨G.AdjHom⟩ r i w
    have hlast := @Quiver.Path.vertices_getLast V ⟨G.AdjHom⟩ r i w hne
    rw [List.getLast_eq_getElem hne] at hlast
    simpa [seq, Fin.last, hwlen] using hlast
  · have hk_ne : k.castSucc ≠ k.succ := fun hk ↦
      Nat.ne_of_lt (Nat.lt_succ_self k.val)
        (by simpa [Fin.val_castSucc, Fin.val_succ] using congrArg Fin.val hk)
    refine ⟨?_, hinj.ne hk_ne⟩
    have hchain := List.isChain_iff_getElem.mp (isChain_vertices w)
    simpa [seq, Fin.val_castSucc, Fin.val_succ] using hchain k.val (by omega)

/-- Every strongly connected digraph is rooted at every vertex `r : V`. -/
theorem IsStronglyConnected.isRootedAt {G : Digraph V} (h : G.IsStronglyConnected) (r : V) :
    Digraph.IsRootedAt G r :=
  fun i _ ↦ h r i

/-- The directed out-star `outStarFinThree` on `Fin 3` is rooted at `0` (while not strongly
connected, by `not_isStronglyConnected_outStarFinThree`). -/
theorem isRootedAt_outStarFinThree : Digraph.IsRootedAt outStarFinThree 0 := by
  intro i _
  fin_cases i
  · exact .refl
  · exact .single (by simp)
  · exact .single (by simp)

/-- On a finite nontrivial vertex type, the root eccentricity `G.ecc r` of a rooted digraph
satisfies `1 ≤ G.ecc r`. -/
theorem IsRootedAt.one_le_ecc [Finite V] [Nontrivial V] {G : Digraph V} {r : V}
    (h : Digraph.IsRootedAt G r) : 1 ≤ G.ecc r := by
  obtain ⟨i, hir⟩ := exists_ne r
  exact Nat.succ_le_of_lt ((Digraph.IsRootedAt.dist_pos_of_ne h hir).trans_le
    (Digraph.IsRootedAt.dist_le_ecc h i))

/-- On a finite digraph rooted at `r`, the root eccentricity satisfies
`G.ecc r ≤ Fintype.card V - 1`. -/
theorem IsRootedAt.ecc_le_card_sub_one [Fintype V] {G : Digraph V} {r : V} (h : Digraph.IsRootedAt
  G r) :
    G.ecc r ≤ Fintype.card V - 1 := by
  obtain ⟨i, hi⟩ := Digraph.IsRootedAt.exists_dist_eq_ecc h
  obtain ⟨p, seq, hp, hinj, -⟩ := Digraph.IsRootedAt.exists_shortest_path h i
  have hcard : p + 1 ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective seq hinj
  omega

/-- In a rooted digraph on a nontrivial vertex type, the root `r` has at least one outgoing arc to
a vertex `i ≠ r`. -/
theorem IsRootedAt.exists_adj_from_root [Nontrivial V] {G : Digraph V} {r : V}
    (h : Digraph.IsRootedAt G r) : ∃ i : V, i ≠ r ∧ G.Adj r i := by
  obtain ⟨j, hjr⟩ := exists_ne r
  obtain ⟨p, seq, hp, _, h0, _, hadj⟩ := Digraph.IsRootedAt.exists_shortest_path h j
  have hp_pos : 0 < p := hp ▸ Digraph.IsRootedAt.dist_pos_of_ne h hjr
  let k₀ : Fin p := ⟨0, hp_pos⟩
  have hk0 : seq k₀.castSucc = r := by simpa [k₀] using h0
  obtain ⟨hstep, hne⟩ := hadj k₀
  rw [hk0] at hstep hne
  exact ⟨seq k₀.succ, hne.symm, hstep⟩

end StrongConnectivityAndRooted

end Digraph

namespace DelayedAlignment
open _root_.Digraph

section PersistenceExcitation
variable {V : Type*}

/-- A family of time-varying communication weights `α : V → V → ℝ → ℝ` belongs to
`L^∞([0, +∞); [0, 1])` when each `α i j` is a.e. strongly measurable on `[0, +∞)` and takes values
in `[0, 1]` almost everywhere on `[0, +∞)`. -/
def IsBoundedWeightFamily (α : V → V → ℝ → ℝ) : Prop :=
  ∀ i j : V,
    AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici 0), α i j t ∈ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `DelayedAlignment.IsBoundedWeightFamily`. -/
lemma isBoundedWeightFamily_def (α : V → V → ℝ → ℝ) :
    IsBoundedWeightFamily α =
      ∀ i j : V,
        AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)) ∧
          ∀ᵐ t ∂volume.restrict (Set.Ici 0), α i j t ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Characterization of `DelayedAlignment.IsBoundedWeightFamily`. -/
@[grind =] theorem isBoundedWeightFamily_iff {α : V → V → ℝ → ℝ} :
    IsBoundedWeightFamily α ↔
      ∀ i j : V,
        AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)) ∧
          ∀ᵐ t ∂volume.restrict (Set.Ici 0), α i j t ∈ Set.Icc (0 : ℝ) 1 := .rfl

/-- Each entry `α i j` of a bounded weight family is a.e. strongly measurable on `[0, +∞)`. -/
theorem IsBoundedWeightFamily.aestronglyMeasurable_Ici {α : V → V → ℝ → ℝ}
    (hα : IsBoundedWeightFamily α) (i j : V) :
    AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)) :=
  (hα i j).1

/-- Each entry `α i j` of a bounded weight family lies in `[0, 1]` a.e. on `[0, +∞)`. -/
theorem IsBoundedWeightFamily.ae_mem_Icc_Ici {α : V → V → ℝ → ℝ}
    (hα : IsBoundedWeightFamily α) (i j : V) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0), α i j t ∈ Set.Icc (0 : ℝ) 1 :=
  (hα i j).2

/-- On any compact interval `[a, b]` with `0 ≤ a`, a bounded weight family is a.e. nonnegative. -/
theorem IsBoundedWeightFamily.ae_nonneg_on_Icc {α : V → V → ℝ → ℝ}
    (hα : IsBoundedWeightFamily α) (i j : V) {a b : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b), 0 ≤ α i j t := by
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun _ ht ↦ ha.trans ht.1
  exact (ae_restrict_of_ae_restrict_of_subset hsub (hα.ae_mem_Icc_Ici i j)).mono fun _ ht ↦ ht.1

/-- On any compact interval `[a, b]` with `0 ≤ a`, a bounded weight family is bounded above by `1`
almost everywhere. -/
theorem IsBoundedWeightFamily.ae_le_one_on_Icc {α : V → V → ℝ → ℝ}
    (hα : IsBoundedWeightFamily α) (i j : V) {a b : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b), α i j t ≤ 1 := by
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun _ ht ↦ ha.trans ht.1
  exact (ae_restrict_of_ae_restrict_of_subset hsub (hα.ae_mem_Icc_Ici i j)).mono fun _ ht ↦ ht.2

/-- Every entry `α i j` of a bounded weight family is integrable on `Set.Icc a b` whenever `0 ≤ a`.
-/
theorem IsBoundedWeightFamily.integrableOn_Icc {α : V → V → ℝ → ℝ}
    (hα : IsBoundedWeightFamily α) (i j : V) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (α i j) (Set.Icc a b) volume := by
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun _ ht ↦ ha.trans ht.1
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc a b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine hconst.mono' ((hα.aestronglyMeasurable_Ici i j).mono_set hsub) ?_
  filter_upwards [hα.ae_nonneg_on_Icc i j ha, hα.ae_le_one_on_Icc i j ha] with t h0 h1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

/-- Every entry `α i j` of a bounded weight family is interval-integrable on `a..b` whenever
`0 ≤ a` and `a ≤ b`. -/
theorem IsBoundedWeightFamily.intervalIntegrable {α : V → V → ℝ → ℝ}
    (hα : IsBoundedWeightFamily α) (i j : V) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (α i j) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((hα.integrableOn_Icc i j ha).mono_set Set.Ioc_subset_Icc_self)

/-- For `0 ≤ a ≤ b`, the interval integral `∫ s in a..b, α i j s` of a bounded weight family is
nonnegative. -/
theorem IsBoundedWeightFamily.integral_nonneg {α : V → V → ℝ → ℝ}
    (hα : IsBoundedWeightFamily α) (i j : V) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ s in a..b, α i j s :=
  intervalIntegral.integral_nonneg_of_ae_restrict hab (hα.ae_nonneg_on_Icc i j ha)

/-- For `0 ≤ a ≤ b`, the interval integral `∫ s in a..b, α i j s` of a bounded weight family is at
most `b - a`. -/
theorem IsBoundedWeightFamily.integral_le_sub {α : V → V → ℝ → ℝ}
    (hα : IsBoundedWeightFamily α) (i j : V) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in a..b, α i j s) ≤ b - a := by
  calc
    (∫ s in a..b, α i j s) ≤ ∫ _ in a..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_ae_restrict hab (hα.intervalIntegrable i j ha hab)
        intervalIntegrable_const (hα.ae_le_one_on_Icc i j ha)
    _ = b - a := by simp

/-- Monotonicity of interval integrals of a bounded weight family with respect to subinterval
inclusion `[c, d] ⊆ [a, b]` inside `[0, +∞)`. -/
theorem IsBoundedWeightFamily.integral_mono_interval {α : V → V → ℝ → ℝ}
    (hα : IsBoundedWeightFamily α) (i j : V) {a b c d : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ s in c..d, α i j s) ≤ ∫ s in a..b, α i j s := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] α i j :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self (hα.ae_nonneg_on_Icc i j ha)
  exact intervalIntegral.integral_mono_interval hac hcd hdb hae
    (hα.intervalIntegrable i j ha hab)

/-- Pointwise measurability and `[0, 1]`-valuedness on `[0, +∞)` imply `IsBoundedWeightFamily`. -/
theorem IsBoundedWeightFamily.of_measurable_mem_Icc {α : V → V → ℝ → ℝ}
    (hmeas : ∀ i j : V, Measurable (α i j))
    (hmem : ∀ i j : V, ∀ t ≥ 0, α i j t ∈ Set.Icc (0 : ℝ) 1) :
    IsBoundedWeightFamily α := fun i j ↦
  ⟨(hmeas i j).aestronglyMeasurable,
    (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ hmem i j t ht⟩

/-- The constant-`1` communication weight family satisfies `IsBoundedWeightFamily`. -/
theorem isBoundedWeightFamily_const_one :
    IsBoundedWeightFamily (V := V) (fun _ _ _ ↦ 1) :=
  IsBoundedWeightFamily.of_measurable_mem_Icc (fun _ _ ↦ measurable_const)
    (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩)

/-- **Generalized Persistence Excitation Condition**: a communication weight family `α` on a
digraph `G` is persistently excited with decay exponent `β`, time horizon `T`, and excitation bound
`α_tilde` if `0 ≤ β`, `0 < T`, `0 < α_tilde`, and for every directed arc `(j, i)` in `G`
(`G.Adj j i`, i.e., `χ_{ij} = 1`) and every `t ≥ 0`,
`α_tilde / (1 + t) ^ β ≤ ∫ s in t..(t + T), α i j s`. -/
def IsPersistentlyExcited (G : Digraph V) (α : V → V → ℝ → ℝ) (β T α_tilde : ℝ) : Prop :=
  0 ≤ β ∧ 0 < T ∧ 0 < α_tilde ∧
    ∀ i j : V, G.Adj j i → ∀ t ≥ 0, α_tilde / (1 + t) ^ β ≤ ∫ s in t..(t + T), α i j s

/-- Definitional unfolding of `DelayedAlignment.IsPersistentlyExcited`. -/
lemma isPersistentlyExcited_def (G : Digraph V) (α : V → V → ℝ → ℝ) (β T α_tilde : ℝ) :
    IsPersistentlyExcited G α β T α_tilde =
      (0 ≤ β ∧ 0 < T ∧ 0 < α_tilde ∧
        ∀ i j : V, G.Adj j i → ∀ t ≥ 0, α_tilde / (1 + t) ^ β ≤ ∫ s in t..(t + T), α i j s) := by
  rfl

/-- Characterization of `DelayedAlignment.IsPersistentlyExcited`. -/
@[grind =] theorem isPersistentlyExcited_iff {G : Digraph V} {α : V → V → ℝ → ℝ}
    {β T α_tilde : ℝ} :
    IsPersistentlyExcited G α β T α_tilde ↔
      0 ≤ β ∧ 0 < T ∧ 0 < α_tilde ∧
        ∀ i j : V, G.Adj j i → ∀ t ≥ 0, α_tilde / (1 + t) ^ β ≤ ∫ s in t..(t + T), α i j s := .rfl

/-- The decay exponent `β` in `IsPersistentlyExcited` is nonnegative. -/
theorem IsPersistentlyExcited.beta_nonneg {G : Digraph V} {α : V → V → ℝ → ℝ} {β T α_tilde : ℝ}
    (h : IsPersistentlyExcited G α β T α_tilde) : 0 ≤ β :=
  h.1

/-- The window length `T` in `IsPersistentlyExcited` is strictly positive. -/
theorem IsPersistentlyExcited.horizon_pos {G : Digraph V} {α : V → V → ℝ → ℝ} {β T α_tilde : ℝ}
    (h : IsPersistentlyExcited G α β T α_tilde) : 0 < T :=
  h.2.1

/-- The lower-bound constant `α_tilde` in `IsPersistentlyExcited` is strictly positive. -/
theorem IsPersistentlyExcited.alpha_tilde_pos {G : Digraph V} {α : V → V → ℝ → ℝ}
    {β T α_tilde : ℝ} (h : IsPersistentlyExcited G α β T α_tilde) : 0 < α_tilde :=
  h.2.2.1

/-- Along any arc `G.Adj j i` and at any time `t ≥ 0`, the window integral over `[t, t + T]`
is bounded below by `α_tilde / (1 + t) ^ β`. -/
theorem IsPersistentlyExcited.integral_ge {G : Digraph V} {α : V → V → ℝ → ℝ} {β T α_tilde : ℝ}
    (h : IsPersistentlyExcited G α β T α_tilde) {i j : V} (hadj : G.Adj j i) {t : ℝ}
    (ht : 0 ≤ t) : α_tilde / (1 + t) ^ β ≤ ∫ s in t..(t + T), α i j s :=
  h.2.2.2 i j hadj t ht

/-- Persistent excitation on `G` restricts to the loopless truncation `G.loopless`. -/
theorem IsPersistentlyExcited.loopless {G : Digraph V} {α : V → V → ℝ → ℝ} {β T α_tilde : ℝ}
    (h : IsPersistentlyExcited G α β T α_tilde) :
    IsPersistentlyExcited G.loopless α β T α_tilde :=
  ⟨h.1, h.2.1, h.2.2.1, fun i j hadj ↦ h.2.2.2 i j (G.loopless_le hadj)⟩

/-- At exponent `β = 0`, `IsPersistentlyExcited` reduces to the classical uniform Persistence
Excitation Condition `α_tilde ≤ ∫ s in t..(t + T), α i j s`. -/
theorem isPersistentlyExcited_zero_iff {G : Digraph V} {α : V → V → ℝ → ℝ} {T α_tilde : ℝ} :
    IsPersistentlyExcited G α 0 T α_tilde ↔
      0 < T ∧ 0 < α_tilde ∧
        ∀ i j : V, G.Adj j i → ∀ t ≥ 0, α_tilde ≤ ∫ s in t..(t + T), α i j s := by
  simp [isPersistentlyExcited_iff]

/-- Constant-unit communication weights `α ≡ 1` form a bounded weight family and satisfy
`IsPersistentlyExcited` at exponent `β = 0` for any `0 < T` and `0 < α_tilde ≤ T`. -/
theorem isPersistentlyExcited_const_one (G : Digraph V) {T α_tilde : ℝ}
    (hT : 0 < T) (hα : 0 < α_tilde) (hle : α_tilde ≤ T) :
    IsBoundedWeightFamily (V := V) (fun _ _ _ ↦ 1) ∧
      IsPersistentlyExcited G (fun _ _ _ ↦ 1) 0 T α_tilde := by
  refine ⟨isBoundedWeightFamily_const_one, isPersistentlyExcited_zero_iff.mpr ⟨hT, hα, ?_⟩⟩
  intro _ _ _ t _
  simpa using hle

/-- Replacing `α_tilde` by any smaller positive constant `0 < α_tilde' ≤ α_tilde` preserves
`IsPersistentlyExcited`. -/
theorem IsPersistentlyExcited.mono_alpha_tilde {G : Digraph V} {α : V → V → ℝ → ℝ}
    {β T α_tilde α_tilde' : ℝ} (h : IsPersistentlyExcited G α β T α_tilde)
    (hpos : 0 < α_tilde') (hle : α_tilde' ≤ α_tilde) :
    IsPersistentlyExcited G α β T α_tilde' := by
  refine ⟨h.1, h.2.1, hpos, fun i j hadj t ht ↦ ?_⟩
  have hden : 0 ≤ (1 + t) ^ β := Real.rpow_nonneg (by linarith) β
  exact (div_le_div_of_nonneg_right hle hden).trans (h.integral_ge hadj ht)

/-- On any nontrivial digraph `G` rooted at `r`, if a `[0, 1]`-valued weight family `α` satisfies
`IsPersistentlyExcited G α β T α_tilde`, then necessarily `α_tilde ≤ T`. -/
theorem IsPersistentlyExcited.alpha_tilde_le_horizon [Nontrivial V] {G : Digraph V} {r : V}
    (hroot : Digraph.IsRootedAt G r) {α : V → V → ℝ → ℝ} (hα : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde) : α_tilde ≤ T := by
  obtain ⟨i, _, hadj⟩ := Digraph.IsRootedAt.exists_adj_from_root hroot
  have h0 := hPE.integral_ge hadj (le_rfl : (0 : ℝ) ≤ 0)
  have hub := hα.integral_le_sub i r le_rfl hPE.horizon_pos.le
  rw [zero_add, add_zero, Real.one_rpow, div_one] at h0
  rw [sub_zero] at hub
  exact h0.trans hub

end PersistenceExcitation

section SeriesEstimates

/-- For factors `Γ k ∈ (0, 1)`, the finite product `∏ k ∈ range n, (1 - Γ k)` equals
`Real.exp (∑ k ∈ range n, Real.log (1 - Γ k))`. -/
theorem prod_one_sub_eq_exp_sum_log {Γ : ℕ → ℝ} {n : ℕ}
    (hΓ : ∀ k < n, Γ k ∈ Set.Ioo (0 : ℝ) 1) :
    (∏ k ∈ Finset.range n, (1 - Γ k)) =
      Real.exp (∑ k ∈ Finset.range n, Real.log (1 - Γ k)) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk' := hΓ k (Finset.mem_range.mp hk)
  exact (Real.exp_log (by linarith [hk'.2])).symm

/-- For `Γ k ∈ (0, 1)`, `Real.exp (∑ k ∈ range n, Real.log (1 - Γ k))` is bounded above by
`Real.exp (-∑ k ∈ range n, Γ k)`. -/
theorem exp_sum_log_one_sub_le_exp_neg_sum {Γ : ℕ → ℝ} {n : ℕ}
    (hΓ : ∀ k < n, Γ k ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (∑ k ∈ Finset.range n, Real.log (1 - Γ k)) ≤
      Real.exp (-∑ k ∈ Finset.range n, Γ k) := by
  rw [Real.exp_le_exp, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' := hΓ k (Finset.mem_range.mp hk)
  rw [Real.log_le_iff_le_exp (by linarith [hk'.2])]
  linarith [Real.add_one_le_exp (-Γ k)]

/-- For `a, b, c > 0` and `0 ≤ p ≤ 1`, the partial sums `∑ k ∈ range n, c / (a + b * k) ^ p`
diverge to `+∞` as `n → ∞`. -/
theorem tendsto_sum_div_affine_rpow_atTop {a b c p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, c / (a + b * (k : ℝ)) ^ p) atTop atTop := by
  let M : ℝ := max a 1 + b
  have hM1 : 1 ≤ M := by
    have : 1 ≤ max a 1 := le_max_right a 1
    linarith
  have hMpos : 0 < M := by linarith
  have hterm : ∀ k : ℕ, (c / M) * (1 / ((k : ℝ) + 1)) ≤ c / (a + b * (k : ℝ)) ^ p := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith
    have hub_base : a + b * (k : ℝ) ≤ M * ((k : ℝ) + 1) := by
      have ha_le : a ≤ max a 1 * ((k : ℝ) + 1) := by
        calc
          a ≤ max a 1 * 1 := by simp
          _ ≤ max a 1 * ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hk1 (le_trans zero_le_one (le_max_right a 1))
      have hb_le : b * (k : ℝ) ≤ b * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hb.le
      dsimp [M]
      linarith
    have hbase_pos : 0 < a + b * (k : ℝ) := by positivity
    have hM_mul_ge1 : 1 ≤ M * ((k : ℝ) + 1) := by nlinarith
    have hrpow_le : (a + b * (k : ℝ)) ^ p ≤ M * ((k : ℝ) + 1) := by
      calc
        (a + b * (k : ℝ)) ^ p ≤ (M * ((k : ℝ) + 1)) ^ p :=
          Real.rpow_le_rpow hbase_pos.le hub_base hp0
        _ ≤ (M * ((k : ℝ) + 1)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM_mul_ge1 hp1
        _ = M * ((k : ℝ) + 1) := Real.rpow_one _
    have hrpow_pos : 0 < (a + b * (k : ℝ)) ^ p := Real.rpow_pos_of_pos hbase_pos p
    rw [div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left hc.le hrpow_pos hrpow_le
  have hdiv : Tendsto (fun n : ℕ ↦ (c / M) * ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)))
      atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hc hMpos) Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine tendsto_atTop_mono (fun n ↦ ?_) hdiv
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hterm k

/-- If `Γ k ∈ (0, 1)` satisfies `c / (a + b * k) ^ p ≤ Γ k` with `a, b, c > 0` and `0 ≤ p ≤ 1`,
then `Real.exp (∑ k ∈ range n, Real.log (1 - Γ k)) → 0` as `n → ∞`. -/
theorem tendsto_exp_sum_log_one_sub_zero {Γ : ℕ → ℝ} {a b c p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hΓ_mem : ∀ k : ℕ, Γ k ∈ Set.Ioo (0 : ℝ) 1)
    (hΓ_ge : ∀ k : ℕ, c / (a + b * (k : ℝ)) ^ p ≤ Γ k) :
    Tendsto (fun n : ℕ ↦ Real.exp (∑ k ∈ Finset.range n, Real.log (1 - Γ k))) atTop (nhds 0) := by
  have hupper :
      Tendsto (fun n : ℕ ↦ Real.exp (-∑ k ∈ Finset.range n, c / (a + b * (k : ℝ)) ^ p))
        atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_sum_div_affine_rpow_atTop ha hb hc hp0 hp1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
  refine (exp_sum_log_one_sub_le_exp_neg_sum (n := n) fun k _ ↦ hΓ_mem k).trans ?_
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact Finset.sum_le_sum fun k _ ↦ hΓ_ge k

/-- Quantitative integral-type lower bound on partial sums of `c / (a + b * k) ^ q` for
`0 ≤ q < 1`. -/
theorem sum_div_affine_rpow_ge {a b c q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    c / (b * (1 - q)) * ((a + b * (n : ℝ)) ^ (1 - q) - a ^ (1 - q)) ≤
      ∑ k ∈ Finset.range n, c / (a + b * (k : ℝ)) ^ q := by
  let r : ℝ := 1 - q
  have hr : 0 < r := sub_pos.mpr hq1
  have hbr : 0 < b * r := mul_pos hb hr
  let g : ℕ → ℝ := fun k ↦ (a + b * (k : ℝ)) ^ r
  have htele :
      c / (b * r) * ((a + b * (n : ℝ)) ^ r - a ^ r) =
        ∑ k ∈ Finset.range n, c / (b * r) * (g (k + 1) - g k) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub g]
    simp [g]
  change c / (b * r) * ((a + b * (n : ℝ)) ^ r - a ^ r) ≤ _
  rw [htele]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let x : ℝ := a + b * (k : ℝ)
  have hx : 0 < x := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    dsimp [x]
    positivity
  have hgk1 : g (k + 1) = (x + b) ^ r := by
    dsimp [g, x]
    push_cast
    ring_nf
  have hgk : g k = x ^ r := rfl
  rw [hgk1, hgk]
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Icc x (x + b)) :=
    (continuousOn_id.rpow_const fun t ht ↦ .inl (hx.trans_le ht.1).ne')
  have hderiv : ∀ t ∈ Set.Ioo x (x + b),
      HasDerivAt (fun u : ℝ ↦ u ^ r) (r * t ^ (r - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (.inl (hx.trans ht.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ r)
    (fun u : ℝ ↦ r * u ^ (r - 1)) (by linarith : x < x + b) hcont hderiv
  have hξ_pos : 0 < ξ := hx.trans hξ.1
  have hr_sub : r - 1 = -q := by dsimp [r]; ring
  have hpow_le : ξ ^ (r - 1) ≤ (x ^ q)⁻¹ := by
    rw [hr_sub, Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx q) (Real.rpow_le_rpow hx.le hξ.1.le hq0)
  have hdiff_le : ((x + b) ^ r - x ^ r) / (b * r) ≤ (x ^ q)⁻¹ := by
    have hsub_eq : (x + b) - x = b := by ring
    rw [hsub_eq] at hslope
    have h1 : ((x + b) ^ r - x ^ r) / (b * r) = ξ ^ (r - 1) := by
      rw [← div_div, ← hslope, mul_div_cancel_left₀ _ hr.ne']
    exact h1.trans_le hpow_le
  calc
    c / (b * r) * ((x + b) ^ r - x ^ r)
        = c * (((x + b) ^ r - x ^ r) / (b * r)) := by ring
    _ ≤ c * (x ^ q)⁻¹ := mul_le_mul_of_nonneg_left hdiff_le hc
    _ = c / x ^ q := div_eq_mul_inv c (x ^ q) |>.symm

/-- Stretched-exponential series `∑' n : ℕ, Real.exp (-c * (a + b * n) ^ r)` are summable whenever
`a, b, c, r > 0`. -/
theorem summable_exp_neg_mul_affine_rpow {a b c r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (a + b * (n : ℝ)) ^ r)) := by
  rw [← summable_nat_add_iff 1]
  let m : ℕ := Nat.ceil (2 / r) + 1
  have hm_ge : 2 ≤ (m : ℝ) * r := by
    have hceil : 2 / r ≤ (Nat.ceil (2 / r) : ℝ) := Nat.le_ceil (2 / r)
    have hm_cast : (Nat.ceil (2 / r) : ℝ) ≤ m := by
      dsimp [m]
      push_cast
      linarith
    exact (div_le_iff₀ hr).mp (hceil.trans hm_cast)
  let K : ℝ := (c * b ^ r) ^ m
  have hK : 0 < K := pow_pos (mul_pos hc (Real.rpow_pos_of_pos hb r)) m
  have hdom : Summable (fun n : ℕ ↦ ((m.factorial : ℝ) / K) * (1 / (((n + 1 : ℕ) : ℝ) ^ 2))) := by
    have hp2 : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact hp2.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hdom
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN1 : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast Nat.succ_pos n
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  let u : ℝ := c * (a + b * N) ^ r
  have hu_ge : c * b ^ r * N ^ r ≤ u := by
    dsimp [u]
    have hbase : b * N ≤ a + b * N := by linarith
    have hrpow : (b * N) ^ r ≤ (a + b * N) ^ r :=
      Real.rpow_le_rpow (by positivity) hbase hr.le
    rw [Real.mul_rpow hb.le hNpos.le] at hrpow
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hrpow hc.le
  have hum_ge : K * N ^ 2 ≤ u ^ m := by
    have h1 : (c * b ^ r) ^ m * (N ^ r) ^ m ≤ u ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hu_ge m
    have h2 : N ^ 2 ≤ (N ^ r) ^ m := by
      rw [← Real.rpow_natCast (N ^ r) m, ← Real.rpow_mul hNpos.le, mul_comm r (m : ℝ)]
      calc
        N ^ 2 = N ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast N 2).symm
        _ = N ^ (2 : ℝ) := by norm_num
        _ ≤ N ^ ((m : ℝ) * r) := Real.rpow_le_rpow_of_exponent_le hN1 hm_ge
    exact (mul_le_mul_of_nonneg_left h2 hK.le).trans h1
  have hu_pos : 0 < u := mul_pos hc (Real.rpow_pos_of_pos (by positivity) r)
  have hexp_ge : u ^ m / (m.factorial : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_pos.le m
  have hdiv_pos : 0 < u ^ m / (m.factorial : ℝ) :=
    div_pos (pow_pos hu_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have hneg : -c * (a + b * N) ^ r = -u := by dsimp [u]; ring
  calc
    Real.exp (-c * (a + b * N) ^ r)
        = Real.exp (-u) := by rw [hneg]
    _ = (Real.exp u)⁻¹ := Real.exp_neg u
    _ ≤ (u ^ m / (m.factorial : ℝ))⁻¹ := inv_anti₀ hdiv_pos hexp_ge
    _ = (m.factorial : ℝ) / u ^ m := inv_div _ _
    _ ≤ (m.factorial : ℝ) / (K * N ^ 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hK (sq_pos_of_pos hNpos)) hum_ge
    _ = ((m.factorial : ℝ) / K) * (1 / N ^ 2) := by ring

end SeriesEstimates

end DelayedAlignment

end Papers.arxiv_2608_27263
