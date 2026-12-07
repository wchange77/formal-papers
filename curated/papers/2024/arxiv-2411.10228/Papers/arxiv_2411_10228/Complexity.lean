module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Kumar, Mohammad Hossein
   Moghaddam, Andreas Wolfgang, Tommy Svensson, "Path Assignment in Mesh Networks at the Edge of
   Wireless Networks", arXiv:2411.10228 (v1), https://arxiv.org/abs/2411.10228v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Papers.arxiv_2411_10228.BacktrackingCoA
public import Papers.arxiv_2411_10228.ExplorationTree

/-!
# Algorithm 1 Operation Count, Theorem 1 Time-Complexity Bound, and Table II

This module formalizes Section III-C (`\label{sec:complexity-analysis}`, Theorem 1
`\label{thm:time-complexity}`), Appendix A (`\label{sec:proof-theorem}`, Algorithm 1
`\label{alg:pseudo-algorithm}`, Equations (4)–(11) `\label{eq:13}`–`\label{eq:20}`), and Section IV
Table II of Kumar, Moghaddam, Wolfgang, and Svensson,
*Path Assignment in Mesh Networks at the Edge of Wireless Networks* (`arXiv:2411.10228v1`):

- **Algorithm 1 line-by-line cost (`SearchTree.dfsOpCount`)**: recursive operation counter on any
  `SearchTree α` counting Lines 1, 2, 4, 6, 7, 10, 11, 12, and 13 verbatim, proved by structural
  induction to equal $4v + vx + e + 3e = 4v + vx + 4v - 4$ (`SearchTree.dfsOpCount_eq_exact`).
- **Equations (4)–(11) (`\label{eq:13}`–`\label{eq:20}`)**: exact and leading-order operation counts
  for Items 1–4, per-group complexity $\Theta_j$, path evaluation bound $y \le (h_{\max} - 1)x +
  (h_{\max} - 1)$ specializing to $y \le 3x + 3$ for $h_{\max} = 4$, and global complexity bound.
- **Theorem 1**: proved both directly on arbitrary families of
  exploration trees `T : (j : Fin G) → Fin (Uj j) → SearchTree α` (`treeTotalOpCount`) and on
  abstract network counts (`fullUnapproximatedComplexity`), retaining every discarded lower-order
  term of Appendix A and Footnote 2 for all $x \ge 1$, together with a general-$h_{\max}$ version
  and a fully uniform `Asymptotics.IsBigO` bound allowing $(G, U_j, T, v, x)$ to vary along an
  arbitrary filter, plus a concrete non-vacuity instantiation on Figure 4's tree `fig4TreeT0`.
- **Section IV Table II**: exact $y = 2x + 2$ derivations of the
  GA average complexities and comparisons against our algorithm across all three benchmark networks.

## Main declarations

- `Papers.arxiv_2411_10228.SearchTree.dfsOpCount` /
  `Papers.arxiv_2411_10228.SearchTree.dfsOpCount_eq_exact`
- `Papers.arxiv_2411_10228.pathEvalHopCost` /
  `Papers.arxiv_2411_10228.pathEvalHopCost_le_exactBound`
- `Papers.arxiv_2411_10228.totalComplexity_le_upperBound`
- `Papers.arxiv_2411_10228.treeTotalOpCount` /
  `Papers.arxiv_2411_10228.treeTotalOpCount_le_four_mul_upperBoundGen` /
  `Papers.arxiv_2411_10228.treeTotalOpCount_le_three_mul_upperBound`
- `Papers.arxiv_2411_10228.treeTotalOpCount_isBigO_upperBound`
- `Papers.arxiv_2411_10228.fullUnapproximatedComplexity_le_three_mul_upperBound`
- `Papers.arxiv_2411_10228.fullUnapproximatedComplexity_isBigO_upperBound`
- `Papers.arxiv_2411_10228.fig1Hop4_complexity_nonvacuous` /
  `Papers.arxiv_2411_10228.fig4TreeT0_hop5_complexity_nonvacuous`
- `Papers.arxiv_2411_10228.table2_network1_ours_lt_ga` /
  `Papers.arxiv_2411_10228.table2_network2_ours_lt_ga` /
  `Papers.arxiv_2411_10228.table2_network3_ga_lt_ours`
-/

public section

namespace Papers.arxiv_2411_10228

open Asymptotics Filter Finset

/-! ### Appendix A: Line-by-Line Operation Count of Algorithm 1 on `SearchTree` -/

namespace SearchTree

variable {α : Type*}

/-- Exact recursive line-by-line operation count of Algorithm 1 (modified DFS, Appendix A, lines
904–955) when executed on a rooted exploration
tree `T : SearchTree α` with per-node SNIR computation cost `x`:
- Line 1 (`node[u] ← true`): `1`,
- Line 2 (`snir ← compute SNIR`): `x`,
- Lines 3–9 (for each child `c ∈ cs`: Line 4 check `1`, Line 5 recursive `dfsOpCount x c`,
  Line 6 append cost `1`, Line 7 append path `1`),
- Line 10 (`argmin(costList)` over `cs.length` child entries): `cs.length`,
- Lines 11–13 (`minCost`, `path`, `cost`): `3`. -/
def dfsOpCount (x : ℕ) : SearchTree α → ℕ
  | node _ cs => 1 + x + (cs.map (fun c ↦ 3 + dfsOpCount x c)).sum + cs.length + 3

@[simp]
theorem dfsOpCount_node (x : ℕ) (a : α) (cs : List (SearchTree α)) :
    (node a cs).dfsOpCount x =
      1 + x + (cs.map (fun c ↦ 3 + dfsOpCount x c)).sum + cs.length + 3 := by
  rw [dfsOpCount]

/-- Structural induction proof of Appendix A (line 954): executing Algorithm 1 on any rooted
exploration tree `T` with $v = T.\mathrm{vertexCount}$ nodes and $e = T.\mathrm{edgeCount}$ edges
performs exactly $4v + vx + e + 3e$ operations. -/
theorem dfsOpCount_eq_exact (x : ℕ) (T : SearchTree α) :
    T.dfsOpCount x = 4 * T.vertexCount + T.vertexCount * x + T.edgeCount + 3 * T.edgeCount := by
  induction T using SearchTree.recOn' with
  | node a cs ih =>
    simp only [dfsOpCount_node, vertexCount_node, edgeCount_node]
    have hsum : (cs.map (fun c ↦ 3 + dfsOpCount x c)).sum =
        3 * cs.length + 4 * (cs.map vertexCount).sum + (cs.map vertexCount).sum * x +
          4 * (cs.map edgeCount).sum := by
      induction cs with
      | nil => simp
      | cons t ts ihts =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ht := ih t (List.mem_cons_self ..)
        have hts := ihts (fun t' ht' ↦ ih t' (List.mem_cons_of_mem t ht'))
        linarith
    rw [hsum]
    ring

/-- Substituting $e = v - 1$ (`edgeCount_eq_vertexCount_sub_one`) into `dfsOpCount_eq_exact`
yields Appendix A's closed form $4v + vx + 4v - 4$ (line 954). -/
theorem dfsOpCount_eq_tree_closedForm (x : ℕ) (T : SearchTree α) :
    T.dfsOpCount x = 4 * T.vertexCount + T.vertexCount * x + 4 * T.vertexCount - 4 := by
  rw [T.dfsOpCount_eq_exact x, T.edgeCount_eq_vertexCount_sub_one]
  have hv := T.one_le_vertexCount
  omega

/-- Monotonicity of Algorithm 1's exact DFS cost in the vertex upper bound $v$: if
$T.\mathrm{vertexCount} \le v$, then `T.dfsOpCount x ≤ 4 * v + v * x + 4 * v - 4`. -/
theorem dfsOpCount_le_of_vertexCount_le {T : SearchTree α} {v : ℕ}
    (hv : T.vertexCount ≤ v) (x : ℕ) :
    T.dfsOpCount x ≤ 4 * v + v * x + 4 * v - 4 := by
  rw [T.dfsOpCount_eq_tree_closedForm x]
  have h1 := T.one_le_vertexCount
  have hmul : T.vertexCount * x ≤ v * x := Nat.mul_le_mul_right x hv
  omega

end SearchTree

/-! ### Section III-C & Appendix A: Step-by-Step Complexity Formulas (Equations (4)–(11)) -/

/-- Exact operation count formula $4v + vx + e + 3e$ of Algorithm 1 on a tree with $v$ nodes and
$e$ edges (Appendix A, line 954). -/
def dfsExactCost (v e x : ℕ) : ℕ :=
  4 * v + v * x + e + 3 * e

theorem dfsExactCost_def (v e x : ℕ) :
    dfsExactCost v e x = 4 * v + v * x + e + 3 * e := by
  rfl

/-- Substituting the tree relation $e = v - 1$ for $v \ge 1$ into `dfsExactCost` yields the exact
expression $4v + vx + 4v - 4$ in Appendix A (line 954). -/
theorem dfsExactCost_tree {v : ℕ} (hv : 1 ≤ v) (x : ℕ) :
    dfsExactCost v (v - 1) x = 4 * v + v * x + 4 * v - 4 := by
  rw [dfsExactCost_def]
  omega

theorem dfsOpCount_eq_dfsExactCost {α : Type*} (T : SearchTree α) (x : ℕ) :
    T.dfsOpCount x = dfsExactCost T.vertexCount T.edgeCount x := by
  rw [T.dfsOpCount_eq_exact x, dfsExactCost_def]

theorem dfsExactCost_tree_le (v x : ℕ) :
    dfsExactCost v (v - 1) x ≤ 8 * v + v * x := by
  rw [dfsExactCost_def]
  omega

/-- Un-approximated operation count $4v + vx + 4v - 4 + U_j$ of Item 1 in Appendix A
(Equation (4), lines 956–964). -/
def item1ExactCost (v x Uj : ℕ) : ℕ :=
  4 * v + v * x + 4 * v - 4 + Uj

/-- Leading-order complexity model $8v + vx$ of Item 1 (right-hand side of Equation (4), line
962). -/
def item1Cost (v x : ℕ) : ℕ :=
  8 * v + v * x

theorem item1Cost_def (v x : ℕ) : item1Cost v x = 8 * v + v * x := by
  rfl

/-- Un-approximated operation count $(U_j - 1)y + U_j$ of Item 2 (left-hand side of Equation
(5), lines 966–975). -/
def item2ExactCost (Uj y : ℕ) : ℕ :=
  (Uj - 1) * y + Uj

/-- Leading-order complexity model $(U_j - 1)y$ of Item 2 (right-hand side of Equation (5), line
971). -/
def item2Cost (Uj y : ℕ) : ℕ :=
  (Uj - 1) * y

theorem item2Cost_def (Uj y : ℕ) : item2Cost Uj y = (Uj - 1) * y := by
  rfl

/-- Complexity of Item 3 in Appendix A (Equation (6), lines 977–984):
$$\left(\prod_{i' \in [U_j] \setminus \{i\}} N_{i'}\right)(8v + vx + (U_j - 1)y).$$ -/
def item3Cost {Uj : ℕ} (N : Fin Uj → ℕ) (i : Fin Uj) (v x y : ℕ) : ℕ :=
  numDependentCombinations N i * (item1Cost v x + item2Cost Uj y)

theorem item3Cost_def {Uj : ℕ} (N : Fin Uj → ℕ) (i : Fin Uj) (v x y : ℕ) :
    item3Cost N i v x y =
      (∏ i' ∈ Finset.univ.erase i, N i') * (8 * v + v * x + (Uj - 1) * y) := by
  simp only [item3Cost, numDependentCombinations_def, item1Cost_def, item2Cost_def, add_assoc]

/-- Complexity of Item 4 in Appendix A (Equation (7), lines 986–996). -/
def item4Cost {Uj : ℕ} (N : Fin Uj → ℕ) (i : Fin Uj) : ℕ :=
  numDependentCombinations N i

theorem item4Cost_def {Uj : ℕ} (N : Fin Uj → ℕ) (i : Fin Uj) :
    item4Cost N i = ∏ i' ∈ Finset.univ.erase i, N i' := by
  rw [item4Cost, numDependentCombinations_def]

/-- Algebraic derivation of Equation (8) (`\label{eq:15}`, Appendix A, lines 998–1009). -/
theorem perUserItemsCost_eq {Uj : ℕ} (N : Fin Uj → ℕ) (i : Fin Uj) (v x y : ℕ) :
    item3Cost N i v x y + item4Cost N i =
      (∏ i' ∈ Finset.univ.erase i, N i') * (8 * v + v * x + (Uj - 1) * y + 1) := by
  rw [item3Cost_def, item4Cost_def]
  ring

/-- Per-group complexity $\Theta_j$ in Equation (9) (`\label{eq:16}`, Appendix A,
lines 1011–1025). -/
def groupComplexity {Uj : ℕ} (N : Fin Uj → ℕ) (v x y : ℕ) : ℕ :=
  ∑ i : Fin Uj, item3Cost N i v x y

theorem groupComplexity_def {Uj : ℕ} (N : Fin Uj → ℕ) (v x y : ℕ) :
    groupComplexity N v x y =
      ∑ i : Fin Uj,
        (∏ i' ∈ Finset.univ.erase i, N i') * (8 * v + v * x + (Uj - 1) * y) := by
  simp only [groupComplexity, item3Cost_def]

/-- Total complexity $\Theta = \sum_{j \in [G]} \Theta_j$ across all $G$ groups before
substituting the path evaluation bound for $y$. -/
def totalComplexity {G : ℕ} (Uj : Fin G → ℕ)
    (N : (j : Fin G) → Fin (Uj j) → ℕ) (v x y : ℕ) : ℕ :=
  ∑ j : Fin G, groupComplexity (N j) v x y

theorem totalComplexity_def {G : ℕ} (Uj : Fin G → ℕ)
    (N : (j : Fin G) → Fin (Uj j) → ℕ) (v x y : ℕ) :
    totalComplexity Uj N v x y =
      ∑ j : Fin G, ∑ i : Fin (Uj j),
        (∏ i' ∈ Finset.univ.erase i, N j i') * (8 * v + v * x + (Uj j - 1) * y) := by
  simp only [totalComplexity, groupComplexity_def]

/-- Operation count $(h - 1)x + (h - 1)$ for evaluating the cost of an $h$-hop valid path: at most
$h - 1$ base-station nodes require SNIR evaluation (excluding the user and the first base station,
whose dedicated access link is interference-free), each of cost $x$, followed by a minimum over
those $h - 1$ link costs (Appendix A, lines 1028–1038). -/
def pathEvalHopCost (h x : ℕ) : ℕ :=
  (h - 1) * x + (h - 1)

theorem pathEvalHopCost_def (h x : ℕ) : pathEvalHopCost h x = (h - 1) * x + (h - 1) := by
  rfl

/-- Full upper bound $3x + 3$ on the path cost complexity $y$ for paths of at most
$h_{\mathrm{max}} = 4$ hops (Equation (10), Appendix A, lines 1028–1038:
$y \le 3O(x) + O(3)$). -/
def pathEvalExactBound (x : ℕ) : ℕ :=
  3 * x + 3

theorem pathEvalExactBound_def (x : ℕ) : pathEvalExactBound x = 3 * x + 3 := by
  rfl

/-- Derivation of Equation (10) (`\label{eq:17}`, Appendix A, lines 1028–1038) for general hop
bound $h_{\max}$: if $h \le h_{\max}$, then `pathEvalHopCost h x ≤ pathEvalHopCost hmax x`. -/
theorem pathEvalHopCost_mono {h hmax : ℕ} (hh : h ≤ hmax) (x : ℕ) :
    pathEvalHopCost h x ≤ pathEvalHopCost hmax x := by
  rw [pathEvalHopCost_def, pathEvalHopCost_def]
  have h1 : h - 1 ≤ hmax - 1 := Nat.sub_le_sub_right hh 1
  have h2 : (h - 1) * x ≤ (hmax - 1) * x := Nat.mul_le_mul_right x h1
  omega

/-- Specialization of Equation (10) to $h_{\max} = 4$: any path of at most $4$
hops has evaluation cost at most $3x + 3$. -/
theorem pathEvalHopCost_le_exactBound {h : ℕ} (hh : h ≤ 4) (x : ℕ) :
    pathEvalHopCost h x ≤ pathEvalExactBound x := by
  simpa [pathEvalHopCost_def, pathEvalExactBound_def] using pathEvalHopCost_mono hh x

/-- General-$h_{\max}$ per-group time-complexity upper bound with hop factor $h_{\max} - 1$. -/
def groupComplexityUpperBoundGen (hmax : ℕ) {Uj : ℕ} (N : Fin Uj → ℕ) (v x : ℕ) : ℕ :=
  ∑ i : Fin Uj,
    (∏ i' ∈ Finset.univ.erase i, N i') * (8 * v + (v + (hmax - 1) * (Uj - 1)) * x)

/-- Per-group time-complexity upper bound from Equation (11) (`\label{eq:18}`, Appendix A,
lines 1040–1048, where $h_{\max} = 4$):
$$\sum_{i \in [U_j]} \left(\prod_{i' \in [U_j] \setminus \{i\}} N_{i'}\right)
  (8v + (v + 3(U_j - 1))x).$$ -/
def groupComplexityUpperBound {Uj : ℕ} (N : Fin Uj → ℕ) (v x : ℕ) : ℕ :=
  groupComplexityUpperBoundGen 4 N v x

theorem groupComplexityUpperBound_def {Uj : ℕ} (N : Fin Uj → ℕ) (v x : ℕ) :
    groupComplexityUpperBound N v x =
      ∑ i : Fin Uj,
        (∏ i' ∈ Finset.univ.erase i, N i') * (8 * v + (v + 3 * (Uj - 1)) * x) := by
  rfl

/-- Algebraic derivation of Equation (11): substituting $y \le 3x$ into
Equation (9) yields `groupComplexityUpperBound`. -/
theorem groupComplexity_le_upperBound {Uj : ℕ} (N : Fin Uj → ℕ) (v x y : ℕ)
    (hy : y ≤ 3 * x) :
    groupComplexity N v x y ≤ groupComplexityUpperBound N v x := by
  rw [groupComplexity_def, groupComplexityUpperBound_def]
  apply Finset.sum_le_sum
  intro i _
  apply Nat.mul_le_mul_left
  have hmul : (Uj - 1) * y ≤ (Uj - 1) * (3 * x) := Nat.mul_le_mul_left (Uj - 1) hy
  linarith

/-- Global time-complexity upper bound across all $G$ groups for general $h_{\max}$. -/
def totalComplexityUpperBoundGen (hmax : ℕ) {G : ℕ} (Uj : Fin G → ℕ)
    (N : (j : Fin G) → Fin (Uj j) → ℕ) (v x : ℕ) : ℕ :=
  ∑ j : Fin G, groupComplexityUpperBoundGen hmax (N j) v x

theorem totalComplexityUpperBoundGen_def (hmax : ℕ) {G : ℕ} (Uj : Fin G → ℕ)
    (N : (j : Fin G) → Fin (Uj j) → ℕ) (v x : ℕ) :
    totalComplexityUpperBoundGen hmax Uj N v x =
      ∑ j : Fin G, ∑ i : Fin (Uj j),
        (∏ i' ∈ Finset.univ.erase i, N j i') *
          (8 * v + (v + (hmax - 1) * (Uj j - 1)) * x) := by
  rfl

/-- Global time-complexity upper bound of the group-based tree-search algorithm across all $G$
groups (Section III-C, Theorem 1 `\label{thm:time-complexity}`, lines 564–577):
$$\sum_{j \in [G]} \sum_{i \in [U_j]} \left(\prod_{i' \in [U_j] \setminus \{i\}} N_{i'}\right)
  (8v + (v + 3(U_j - 1))x).$$ -/
def totalComplexityUpperBound {G : ℕ} (Uj : Fin G → ℕ)
    (N : (j : Fin G) → Fin (Uj j) → ℕ) (v x : ℕ) : ℕ :=
  ∑ j : Fin G, groupComplexityUpperBound (N j) v x

theorem totalComplexityUpperBound_def {G : ℕ} (Uj : Fin G → ℕ)
    (N : (j : Fin G) → Fin (Uj j) → ℕ) (v x : ℕ) :
    totalComplexityUpperBound Uj N v x =
      ∑ j : Fin G, ∑ i : Fin (Uj j),
        (∏ i' ∈ Finset.univ.erase i, N j i') *
          (8 * v + (v + 3 * (Uj j - 1)) * x) := by
  rfl

/-- Leading-order algebraic form of Theorem 1 (`\label{thm:time-complexity}`, lines 564–577). -/
theorem totalComplexity_le_upperBound {G : ℕ} (Uj : Fin G → ℕ)
    (N : (j : Fin G) → Fin (Uj j) → ℕ) (v x y : ℕ) (hy : y ≤ 3 * x) :
    totalComplexity Uj N v x y ≤ totalComplexityUpperBound Uj N v x := by
  unfold totalComplexity totalComplexityUpperBound
  apply Finset.sum_le_sum
  intro j _
  exact groupComplexity_le_upperBound (N j) v x y hy

/-! ### Un-Approximated Counts on `SearchTree` Families & Uniform Big-$O$ Theorem 1 -/

/-- Complete un-approximated per-group operation count retaining every lower-order term in
Appendix A and Footnote 2 (Section IV, lines 823–827):
- Item 1 exact count: `(4v + vx + 4v - 4) + U_j` (Equation (4), line 962),
- Item 2 exact count: `(U_j - 1)y + U_j` (Equation (5), line 971),
- Item 4 exact count: `(\prod_{i' \ne i} N_{i'}) + 1` (Equations (7)–(8), lines 989–1005),
- Group-level final argmax and lookup: `U_j + 1` (lines 1014–1017). -/
def fullUnapproximatedGroupComplexity {Uj : ℕ} (N : Fin Uj → ℕ) (v x y : ℕ) : ℕ :=
  (∑ i : Fin Uj,
    ((∏ i' ∈ Finset.univ.erase i, N i') *
      (item1ExactCost v x Uj + item2ExactCost Uj y + 1) + 1)) +
    (Uj + 1)

/-- Complete un-approximated operation count across all $G$ groups at worst-case path evaluation
cost $y = 3x + 3$ (Equation (10)). -/
def fullUnapproximatedComplexity {G : ℕ} (Uj : Fin G → ℕ)
    (N : (j : Fin G) → Fin (Uj j) → ℕ) (v x : ℕ) : ℕ :=
  ∑ j : Fin G, fullUnapproximatedGroupComplexity (N j) v x (pathEvalExactBound x)

/-- Actual un-approximated per-group operation count computed directly on a concrete family of
rooted exploration trees `T : Fin Uj → SearchTree α`, using `SearchTree.dfsOpCount` (Algorithm 1)
and `SearchTree.branchCount` ($N_i$) for each user $i \in [U_j]$. -/
def treeGroupOpCount {α : Type*} {Uj : ℕ} (T : Fin Uj → SearchTree α) (x y : ℕ) : ℕ :=
  (∑ i : Fin Uj,
    ((∏ i' ∈ Finset.univ.erase i, (T i').branchCount) *
      (((T i).dfsOpCount x + Uj) + item2ExactCost Uj y + 1) + 1)) +
    (Uj + 1)

/-- Actual un-approximated total operation count across all $G$ groups of concrete exploration
trees `T : (j : Fin G) → Fin (Uj j) → SearchTree α`. -/
def treeTotalOpCount {α : Type*} {G : ℕ} {Uj : Fin G → ℕ}
    (T : (j : Fin G) → Fin (Uj j) → SearchTree α) (x y : ℕ) : ℕ :=
  ∑ j : Fin G, treeGroupOpCount (T j) x y

/-- Every concrete tree family `T` with tree sizes bounded by `v` has `treeGroupOpCount` bounded
by `fullUnapproximatedGroupComplexity`. -/
theorem treeGroupOpCount_le_fullUnapproximated {α : Type*} {Uj : ℕ}
    (T : Fin Uj → SearchTree α) {v : ℕ} (hv : ∀ i, (T i).vertexCount ≤ v) (x y : ℕ) :
    treeGroupOpCount T x y ≤
      fullUnapproximatedGroupComplexity (fun i ↦ (T i).branchCount) v x y := by
  unfold treeGroupOpCount fullUnapproximatedGroupComplexity item1ExactCost
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have hdfs := (T i).dfsOpCount_le_of_vertexCount_le (hv i) x
  omega

/-- General-$h_{\max}$ un-approximated per-group upper bound: for any maximum hop bound
$h_{\max} \ge 2$, nonempty group ($1 \le U_j$), nonempty path sets ($1 \le N_i$), tree size
$1 \le v$, SNIR cost $1 \le x$, and $y \le (h_{\max} - 1)x + (h_{\max} - 1)$, the complete
un-approximated group complexity is bounded by $4$ times `groupComplexityUpperBoundGen`. -/
theorem fullUnapproximatedGroupComplexity_le_four_mul_upperBoundGen
    {hmax Uj : ℕ} (N : Fin Uj → ℕ) {v x y : ℕ}
    (hh : 2 ≤ hmax) (hUj : 1 ≤ Uj) (hN : ∀ i, 1 ≤ N i) (hv : 1 ≤ v) (hx : 1 ≤ x)
    (hy : y ≤ pathEvalHopCost hmax x) :
    fullUnapproximatedGroupComplexity N v x y ≤
      4 * groupComplexityUpperBoundGen hmax N v x := by
  unfold fullUnapproximatedGroupComplexity groupComplexityUpperBoundGen
    item1ExactCost item2ExactCost
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have h2u : 2 * Uj + 1 ≤ ∑ i : Fin Uj, (∏ i' ∈ Finset.univ.erase i, N i') * 3 := by
    calc 2 * Uj + 1 ≤ 3 * Uj := by omega
      _ = ∑ _i : Fin Uj, 3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
      _ ≤ ∑ i : Fin Uj, (∏ i' ∈ Finset.univ.erase i, N i') * 3 := by
            apply Finset.sum_le_sum
            intro i _
            have hp : 1 ≤ ∏ i' ∈ Finset.univ.erase i, N i' := Finset.one_le_prod fun i' _ ↦ hN i'
            omega
  have hmain :
      (∑ i : Fin Uj,
        (∏ i' ∈ Finset.univ.erase i, N i') *
          (4 * v + v * x + 4 * v - 4 + Uj + ((Uj - 1) * y + Uj) + 1)) +
      (∑ i : Fin Uj, (∏ i' ∈ Finset.univ.erase i, N i') * 3) ≤
      ∑ i : Fin Uj,
        4 * ((∏ i' ∈ Finset.univ.erase i, N i') *
          (8 * v + (v + (hmax - 1) * (Uj - 1)) * x)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Nat.mul_add]
    have hmul_rhs :
        4 * ((∏ i' ∈ Finset.univ.erase i, N i') *
          (8 * v + (v + (hmax - 1) * (Uj - 1)) * x)) =
        (∏ i' ∈ Finset.univ.erase i, N i') *
          (4 * (8 * v + (v + (hmax - 1) * (Uj - 1)) * x)) := by ring
    rw [hmul_rhs]
    apply Nat.mul_le_mul_left
    rw [pathEvalHopCost_def] at hy
    have hmy : (Uj - 1) * y ≤ (Uj - 1) * ((hmax - 1) * x + (hmax - 1)) :=
      Nat.mul_le_mul_left (Uj - 1) hy
    have hux : Uj - 1 ≤ (hmax - 1) * (Uj - 1) * x := by
      have h1 : 1 ≤ hmax - 1 := by omega
      have h2 : 1 ≤ (hmax - 1) * x := Nat.mul_pos h1 hx
      calc Uj - 1 = (Uj - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (Uj - 1) * ((hmax - 1) * x) := Nat.mul_le_mul_left (Uj - 1) h2
        _ = (hmax - 1) * (Uj - 1) * x := by ring
    have hkx : (hmax - 1) * (Uj - 1) ≤ (hmax - 1) * (Uj - 1) * x :=
      Nat.le_mul_of_pos_right _ hx
    have hdist1 : (Uj - 1) * ((hmax - 1) * x + (hmax - 1)) =
        (hmax - 1) * (Uj - 1) * x + (hmax - 1) * (Uj - 1) := by ring
    have hdist2 : (v + (hmax - 1) * (Uj - 1)) * x =
        v * x + (hmax - 1) * (Uj - 1) * x := by ring
    omega
  omega

/-- Sharp factor-$3$ bound for Theorem 1 ($h_{\max} = 4$) holding for ALL $x \ge 1$ (including
$x = 1$), $1 \le U_j$, $1 \le N_i$, $1 \le v$, and $y \le 3x + 3$, retaining every discarded
lower-order term from Appendix A and Footnote 2. -/
theorem fullUnapproximatedGroupComplexity_le_three_mul_upperBound
    {Uj : ℕ} (N : Fin Uj → ℕ) {v x y : ℕ}
    (hUj : 1 ≤ Uj) (hN : ∀ i, 1 ≤ N i) (hv : 1 ≤ v) (hx : 1 ≤ x)
    (hy : y ≤ pathEvalExactBound x) :
    fullUnapproximatedGroupComplexity N v x y ≤
      3 * groupComplexityUpperBound N v x := by
  unfold fullUnapproximatedGroupComplexity groupComplexityUpperBound groupComplexityUpperBoundGen
    item1ExactCost item2ExactCost
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have h2u : 2 * Uj + 1 ≤ ∑ i : Fin Uj, (∏ i' ∈ Finset.univ.erase i, N i') * 3 := by
    calc 2 * Uj + 1 ≤ 3 * Uj := by omega
      _ = ∑ _i : Fin Uj, 3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
      _ ≤ ∑ i : Fin Uj, (∏ i' ∈ Finset.univ.erase i, N i') * 3 := by
            apply Finset.sum_le_sum
            intro i _
            have hp : 1 ≤ ∏ i' ∈ Finset.univ.erase i, N i' := Finset.one_le_prod fun i' _ ↦ hN i'
            omega
  have hmain :
      (∑ i : Fin Uj,
        (∏ i' ∈ Finset.univ.erase i, N i') *
          (4 * v + v * x + 4 * v - 4 + Uj + ((Uj - 1) * y + Uj) + 1)) +
      (∑ i : Fin Uj, (∏ i' ∈ Finset.univ.erase i, N i') * 3) ≤
      ∑ i : Fin Uj,
        3 * ((∏ i' ∈ Finset.univ.erase i, N i') *
          (8 * v + (v + (4 - 1) * (Uj - 1)) * x)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Nat.mul_add]
    have hmul_rhs :
        3 * ((∏ i' ∈ Finset.univ.erase i, N i') *
          (8 * v + (v + (4 - 1) * (Uj - 1)) * x)) =
        (∏ i' ∈ Finset.univ.erase i, N i') *
          (3 * (8 * v + (v + 3 * (Uj - 1)) * x)) := by ring
    rw [hmul_rhs]
    apply Nat.mul_le_mul_left
    rw [pathEvalExactBound_def] at hy
    have hmy : (Uj - 1) * y ≤ (Uj - 1) * (3 * x + 3) := Nat.mul_le_mul_left (Uj - 1) hy
    have hux : Uj - 1 ≤ (Uj - 1) * x := Nat.le_mul_of_pos_right (Uj - 1) hx
    have hdist1 : (Uj - 1) * (3 * x + 3) = 3 * ((Uj - 1) * x) + 3 * (Uj - 1) := by ring
    have hdist2 : (v + 3 * (Uj - 1)) * x = v * x + 3 * ((Uj - 1) * x) := by ring
    omega
  omega

/-- Global un-approximated complexity across all $G$ groups is bounded by at most $3$ times
`totalComplexityUpperBound` for all $1 \le U_j$, $1 \le N_{j,i}$, $1 \le v$, and $1 \le x$. -/
theorem fullUnapproximatedComplexity_le_three_mul_upperBound
    {G : ℕ} (Uj : Fin G → ℕ) (N : (j : Fin G) → Fin (Uj j) → ℕ) {v x : ℕ}
    (hUj : ∀ j, 1 ≤ Uj j) (hN : ∀ j i, 1 ≤ N j i) (hv : 1 ≤ v) (hx : 1 ≤ x) :
    fullUnapproximatedComplexity Uj N v x ≤
      3 * totalComplexityUpperBound Uj N v x := by
  unfold fullUnapproximatedComplexity totalComplexityUpperBound
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact fullUnapproximatedGroupComplexity_le_three_mul_upperBound (N j) (hUj j) (hN j) hv hx le_rfl

/-- End-to-end general-$h_{\max}$ Theorem 1 on concrete families of exploration trees `T`: for
any maximum hop bound $h_{\max} \ge 2$, nonempty groups (`1 ≤ Uj j`), nonempty path sets
(`1 ≤ (T j i).branchCount`), tree sizes bounded by `v` (`(T j i).vertexCount ≤ v`), SNIR cost
`1 ≤ x`, and path evaluation cost `y ≤ pathEvalHopCost hmax x`, the total un-approximated
operation count `treeTotalOpCount T x y` is at most $4$ times `totalComplexityUpperBoundGen`. -/
theorem treeTotalOpCount_le_four_mul_upperBoundGen {α : Type*} {hmax G : ℕ} {Uj : Fin G → ℕ}
    (T : (j : Fin G) → Fin (Uj j) → SearchTree α) {v x y : ℕ}
    (hh : 2 ≤ hmax) (hUj : ∀ j, 1 ≤ Uj j) (hB : ∀ j i, 1 ≤ (T j i).branchCount)
    (hv : ∀ j i, (T j i).vertexCount ≤ v) (hx : 1 ≤ x) (hy : y ≤ pathEvalHopCost hmax x) :
    treeTotalOpCount T x y ≤
      4 * totalComplexityUpperBoundGen hmax Uj (fun j i ↦ (T j i).branchCount) v x := by
  unfold treeTotalOpCount totalComplexityUpperBoundGen
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hv_pos : 1 ≤ v := by
    have hi0 : Fin (Uj j) := ⟨0, hUj j⟩
    exact le_trans (T j hi0).one_le_vertexCount (hv j hi0)
  calc treeGroupOpCount (T j) x y
    _ ≤ fullUnapproximatedGroupComplexity (fun i ↦ (T j i).branchCount) v x y :=
          treeGroupOpCount_le_fullUnapproximated (T j) (hv j) x y
    _ ≤ 4 * groupComplexityUpperBoundGen hmax (fun i ↦ (T j i).branchCount) v x :=
          fullUnapproximatedGroupComplexity_le_four_mul_upperBoundGen
            (fun i ↦ (T j i).branchCount) hh (hUj j) (hB j) hv_pos hx hy

/-- End-to-end Theorem 1 on concrete families of exploration trees `T`: given any grouped family of
exploration trees `T j i : SearchTree α` with at least one valid branch per user
(`1 ≤ (T j i).branchCount`), tree sizes bounded by `v` (`(T j i).vertexCount ≤ v`), SNIR cost
`1 ≤ x`, and path evaluation cost `y ≤ 3 * x + 3` (matching `hmax = 4`), the total un-approximated
operation count `treeTotalOpCount T x y` is at most $3$ times `totalComplexityUpperBound`. -/
theorem treeTotalOpCount_le_three_mul_upperBound {α : Type*} {G : ℕ} {Uj : Fin G → ℕ}
    (T : (j : Fin G) → Fin (Uj j) → SearchTree α) {v x y : ℕ}
    (hUj : ∀ j, 1 ≤ Uj j) (hB : ∀ j i, 1 ≤ (T j i).branchCount)
    (hv : ∀ j i, (T j i).vertexCount ≤ v) (hx : 1 ≤ x) (hy : y ≤ pathEvalExactBound x) :
    treeTotalOpCount T x y ≤
      3 * totalComplexityUpperBound Uj (fun j i ↦ (T j i).branchCount) v x := by
  unfold treeTotalOpCount totalComplexityUpperBound
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hv_pos : 1 ≤ v := by
    have hi0 : Fin (Uj j) := ⟨0, hUj j⟩
    exact le_trans (T j hi0).one_le_vertexCount (hv j hi0)
  calc treeGroupOpCount (T j) x y
    _ ≤ fullUnapproximatedGroupComplexity (fun i ↦ (T j i).branchCount) v x y :=
          treeGroupOpCount_le_fullUnapproximated (T j) (hv j) x y
    _ ≤ 3 * groupComplexityUpperBound (fun i ↦ (T j i).branchCount) v x :=
          fullUnapproximatedGroupComplexity_le_three_mul_upperBound
            (fun i ↦ (T j i).branchCount) (hUj j) (hB j) hv_pos hx hy

/-- Fully uniform asymptotic Big-$O$ formulation of Theorem 1 (`\label{thm:time-complexity}`,
Section III-C, lines 564–577) on families of concrete exploration trees: along ANY filter `l` on
ANY index type `ι` where ALL network parameters `(G k, Uj k, T k, v k, x k, y k)` may vary
simultaneously, `treeTotalOpCount` is uniformly $O(\text{totalComplexityUpperBound})$. -/
theorem treeTotalOpCount_isBigO_upperBound {α ι : Type*} {l : Filter ι}
    (G : ι → ℕ) (Uj : (k : ι) → Fin (G k) → ℕ)
    (T : (k : ι) → (j : Fin (G k)) → Fin (Uj k j) → SearchTree α)
    (v x y : ι → ℕ)
    (hUj : ∀ᶠ k in l, ∀ j, 1 ≤ Uj k j)
    (hB : ∀ᶠ k in l, ∀ j i, 1 ≤ (T k j i).branchCount)
    (hv : ∀ᶠ k in l, ∀ j i, (T k j i).vertexCount ≤ v k)
    (hx : ∀ᶠ k in l, 1 ≤ x k)
    (hy : ∀ᶠ k in l, y k ≤ pathEvalExactBound (x k)) :
    (fun k ↦ (treeTotalOpCount (T k) (x k) (y k) : ℝ)) =O[l]
      (fun k ↦ (totalComplexityUpperBound (Uj k) (fun j i ↦ (T k j i).branchCount) (v k) (x k) :
        ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, ?_⟩
  filter_upwards [hUj, hB, hv, hx, hy] with k hUjk hBk hvk hxk hyk
  have hle : (treeTotalOpCount (T k) (x k) (y k) : ℝ) ≤
      3 * (totalComplexityUpperBound (Uj k) (fun j i ↦ (T k j i).branchCount) (v k) (x k) :
        ℝ) := by
    exact_mod_cast treeTotalOpCount_le_three_mul_upperBound (T k) hUjk hBk hvk hxk hyk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

/-- Fully uniform asymptotic Big-$O$ formulation of Theorem 1 on abstract network counts
`(G k, Uj k, N k, v k, x k)` along any filter `l : Filter ι`. -/
theorem fullUnapproximatedComplexity_isBigO_upperBound {ι : Type*} {l : Filter ι}
    (G : ι → ℕ) (Uj : (k : ι) → Fin (G k) → ℕ)
    (N : (k : ι) → (j : Fin (G k)) → Fin (Uj k j) → ℕ)
    (v x : ι → ℕ)
    (hUj : ∀ᶠ k in l, ∀ j, 1 ≤ Uj k j)
    (hN : ∀ᶠ k in l, ∀ j i, 1 ≤ N k j i)
    (hv : ∀ᶠ k in l, 1 ≤ v k)
    (hx : ∀ᶠ k in l, 1 ≤ x k) :
    (fun k ↦ (fullUnapproximatedComplexity (Uj k) (N k) (v k) (x k) : ℝ)) =O[l]
      (fun k ↦ (totalComplexityUpperBound (Uj k) (N k) (v k) (x k) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, ?_⟩
  filter_upwards [hUj, hN, hv, hx] with k hUjk hNk hvk hxk
  have hle : (fullUnapproximatedComplexity (Uj k) (N k) (v k) (x k) : ℝ) ≤
      3 * (totalComplexityUpperBound (Uj k) (N k) (v k) (x k) : ℝ) := by
    exact_mod_cast fullUnapproximatedComplexity_le_three_mul_upperBound (Uj k) (N k)
      hUjk hNk hvk hxk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

/-- Structurally recursive vertex counter equal to `SearchTree.vertexCount`, enabling fast kernel
reduction on concrete exploration trees built by `buildValidExplorationTree`. -/
private def treeVerticesList {α : Type*} : List (SearchTree α) → ℕ
  | [] => 0
  | t :: ts => treeVertices t + treeVerticesList ts
where
  treeVertices : SearchTree α → ℕ
    | .node _ cs => 1 + treeVerticesList cs

private lemma vertexCount_eq_treeVertices {α : Type*} (T : SearchTree α) :
    T.vertexCount = treeVerticesList.treeVertices T := by
  induction T using SearchTree.recOn' with
  | node a cs ih =>
    rw [SearchTree.vertexCount_node, treeVerticesList.treeVertices]
    congr 1
    induction cs with
    | nil => rfl
    | cons t ts ihts =>
      simp only [List.map_cons, List.sum_cons, treeVerticesList]
      rw [ih t (List.mem_cons_self ..), ihts (fun u hu ↦ ih u (List.mem_cons_of_mem t hu))]

/-- Intended-domain joint non-vacuity witness for Theorem 1 ($h_{\max} = 4$) on Figure 1's 2-user
mesh network (`fig1Mesh`, $G = 1$, $U_0 = 2$): both users' genuine $h_{\max} = 4$ exploration trees
$T_0$ ($v = 18$, $N_0 = 9$) and $T_1$ ($v = 12$, $N_1 = 6$) produced by
`fig1Mesh.buildValidExplorationTree fig1NbrOrder 4` have every root-to-leaf branch of length at
most $4$ (matching Equation (10)), and at SNIR cost $x = 65 > 64$ their exact
Algorithm 1 total operation count satisfies Theorem 1's factor-$3$ upper bound with $v = 18$. -/
theorem fig1Hop4_complexity_nonvacuous :
    ∃ (T₀ T₁ : SearchTree (Fin 9)),
      fig1Mesh.buildValidExplorationTree fig1NbrOrder 4 0 = some T₀ ∧
      fig1Mesh.buildValidExplorationTree fig1NbrOrder 4 1 = some T₁ ∧
      (∀ br ∈ T₀.rootBranches, br.length ≤ 4) ∧
      (∀ br ∈ T₁.rootBranches, br.length ≤ 4) ∧
      T₀.vertexCount = 18 ∧ T₁.vertexCount = 12 ∧
      T₀.branchCount = 9 ∧ T₁.branchCount = 6 ∧
      let T : (j : Fin 1) → Fin 2 → SearchTree (Fin 9) :=
        fun _ i ↦ if i.val = 0 then T₀ else T₁
      treeTotalOpCount T 65 (pathEvalHopCost 4 65) ≤
        3 * totalComplexityUpperBound (fun _ : Fin 1 ↦ 2)
          (fun j i ↦ (T j i).branchCount) 18 65 := by
  let T₀ := (fig1Mesh.buildValidExplorationTree fig1NbrOrder 4 0).get (by decide)
  let T₁ := (fig1Mesh.buildValidExplorationTree fig1NbrOrder 4 1).get (by decide)
  have hlen0 : ∀ br ∈ T₀.rootBranches, br.length ≤ 4 := by decide
  have hlen1 : ∀ br ∈ T₁.rootBranches, br.length ≤ 4 := by decide
  have hv0 : T₀.vertexCount = 18 := by rw [vertexCount_eq_treeVertices]; decide
  have hv1 : T₁.vertexCount = 12 := by rw [vertexCount_eq_treeVertices]; decide
  have hb0 : T₀.branchCount = 9 := by decide
  have hb1 : T₁.branchCount = 6 := by decide
  refine ⟨T₀, T₁, (Option.some_get _).symm, (Option.some_get _).symm, hlen0, hlen1,
    hv0, hv1, hb0, hb1, ?_⟩
  intro T
  refine treeTotalOpCount_le_three_mul_upperBound T (fun _ ↦ by omega) ?_ ?_ (by omega)
    (pathEvalHopCost_le_exactBound (by omega) 65)
  · intro _ i
    fin_cases i
    · dsimp only [T]; simp only [↓reduceIte]; omega
    · dsimp only [T]; simp only [Nat.one_ne_zero, ↓reduceIte]; omega
  · intro _ i
    fin_cases i
    · dsimp only [T]; simp only [↓reduceIte]; omega
    · dsimp only [T]; simp only [Nat.one_ne_zero, ↓reduceIte]; omega

/-- Intended-domain joint non-vacuity witness for the general-$h_{\max}$ bound at $h_{\max} = 5$ on
Figure 1's 2-user mesh network (`fig1Mesh`) using Figure 4's exact tree `fig4TreeT0` ($v = 21$,
$N_0 = 10$, containing the 5-hop branch $7 \to 5 \to 3 \to 0 \to 1 \to 2$) together with user
$u_1$'s $h_{\max} = 5$ exploration tree and the matching $h_{\max} = 5$ path evaluation cost
`pathEvalHopCost 5 65`. -/
theorem fig4TreeT0_hop5_complexity_nonvacuous :
    ∃ (T₁ : SearchTree (Fin 9)),
      fig1Mesh.buildValidExplorationTree fig1NbrOrder 5 0 = some fig4TreeT0 ∧
      fig1Mesh.buildValidExplorationTree fig1NbrOrder 5 1 = some T₁ ∧
      (∀ br ∈ fig4TreeT0.rootBranches, br.length ≤ 5) ∧
      (∀ br ∈ T₁.rootBranches, br.length ≤ 5) ∧
      fig4TreeT0.vertexCount = 21 ∧ T₁.vertexCount ≤ 21 ∧
      1 ≤ T₁.branchCount ∧
      let T : (j : Fin 1) → Fin 2 → SearchTree (Fin 9) :=
        fun _ i ↦ if i.val = 0 then fig4TreeT0 else T₁
      treeTotalOpCount T 65 (pathEvalHopCost 5 65) ≤
        4 * totalComplexityUpperBoundGen 5 (fun _ : Fin 1 ↦ 2)
          (fun j i ↦ (T j i).branchCount) 21 65 := by
  let T₁ := (fig1Mesh.buildValidExplorationTree fig1NbrOrder 5 1).get (by decide)
  have hlen0 : ∀ br ∈ fig4TreeT0.rootBranches, br.length ≤ 5 := by decide
  have hlen1 : ∀ br ∈ T₁.rootBranches, br.length ≤ 5 := by decide
  have hv1 : T₁.vertexCount ≤ 21 := by rw [vertexCount_eq_treeVertices]; decide
  have hb1 : 1 ≤ T₁.branchCount := by decide
  have hcounts := fig4TreeT0_counts
  refine ⟨T₁, buildValidExplorationTree_fig1_u0, (Option.some_get _).symm, hlen0, hlen1,
    hcounts.1, hv1, hb1, ?_⟩
  intro T
  refine treeTotalOpCount_le_four_mul_upperBoundGen T (by omega) (fun _ ↦ by omega) ?_ ?_
    (by omega) le_rfl
  · intro _ i
    fin_cases i
    · dsimp only [T]; simp only [↓reduceIte]; omega
    · dsimp only [T]; simp only [Nat.one_ne_zero, ↓reduceIte]; omega
  · intro _ i
    fin_cases i
    · dsimp only [T]; simp only [↓reduceIte]; omega
    · dsimp only [T]; simp only [Nat.one_ne_zero, ↓reduceIte]; omega

/-! ### Section IV, Table II: Complexity Comparison with 50 Runs of the Genetic Algorithm -/

/-- Table II (`\label{tab:complexity-table}`, Section IV, lines 788 & 848–853): substituting the
3-hop path evaluation complexity $y = \mathrm{pathEvalHopCost}\; 3\; x = 2x + 2$ into the GA exact
complexity yields the GA average complexity in every row of Table II. -/
theorem table2_ga_avg_network1 (x : ℕ) :
    154400 + 80000 * pathEvalHopCost 3 x = 314400 + 160000 * x := by
  rw [pathEvalHopCost_def]
  ring

theorem table2_ga_avg_network2 (x : ℕ) :
    1661000 + 1000000 * pathEvalHopCost 3 x = 3661000 + 2000000 * x := by
  rw [pathEvalHopCost_def]
  ring

theorem table2_ga_avg_network3 (x : ℕ) :
    24244000 + 3750000 * pathEvalHopCost 3 x = 31744000 + 7500000 * x := by
  rw [pathEvalHopCost_def]
  ring

/-- Table II (`\label{tab:complexity-table}`, Section IV, lines 788 & 853–856): on the
$(B, U, C, G) = (10, 4, 3, 1)$ mesh network, for every SNIR evaluation cost $x > 64$, the upper
bound $779560 + 134428x$ of our algorithm is strictly smaller than the average complexity
$314400 + 160000x$ of $50$ runs of the genetic algorithm. -/
theorem table2_network1_ours_lt_ga {x : ℕ} (hx : 64 < x) :
    779560 + 134428 * x < 314400 + 160000 * x := by
  omega

/-- Table II (`\label{tab:complexity-table}`, Section IV, lines 789 & 854–856): on the
$(B, U, C, G) = (20, 10, 3, 4)$ mesh network, the upper bound $529496 + 75940x$ of our algorithm is
strictly smaller than the average complexity $3661000 + 2000000x$ of $50$ runs of the genetic
algorithm for all $x \in \mathbb{N}$. -/
theorem table2_network2_ours_lt_ga (x : ℕ) :
    529496 + 75940 * x < 3661000 + 2000000 * x := by
  omega

/-- Table II (`\label{tab:complexity-table}`, Section IV, lines 790 & 857–859): on the larger
$(B, U, C, G) = (30, 15, 5, 6)$ mesh network, $50$ runs of the genetic algorithm have strictly
lower complexity ($31.744 \cdot 10^6 + 7.5 \cdot 10^6 x$) than our algorithm's upper bound
($1.52 \cdot 10^9 + 192.44 \cdot 10^6 x$) for all $x \in \mathbb{N}$. -/
theorem table2_network3_ga_lt_ours (x : ℕ) :
    31744000 + 7500000 * x < 1520000000 + 192440000 * x := by
  omega

end Papers.arxiv_2411_10228
