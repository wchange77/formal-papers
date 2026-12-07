module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Christoforos N.
   Hadjicostis, Karl H. Johansson, "Fast Quantized Average Consensus over Static and Dynamic
   Directed Graphs", arXiv:2103.05172 (v1), https://arxiv.org/abs/2103.05172. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05172.Defs

/-!
# Worked 4-Node Digraph and Execution Trace (Example 1, Figure 1, and Table 1)

This module formalizes the worked 4-node strongly connected digraph and execution trace of
Algorithm 1 from Example 1, Figure 1, and Table 1 of Rikos, Hadjicostis, and Johansson (*Fast
Quantized Average Consensus over Static and Dynamic Directed Graphs*, arXiv:2103.05172v1):

1. **Unfiltered finite-sum representations for `AlgState` aggregates**:
   - Indicator-sum formulas `card_tokensAt_eq_sum`, `sum_tokensAt_eq_sum`, `tokenRank_eq_sum`,
     `transZ_eq_sum`, and `transY_eq_sum` over finite vertex types with decidable equality.
2. **Worked 4-node network (`example1Digraph`, `example1InitialState`)**:
   - The 4-node strongly connected digraph $\mathcal{G}_d = (\mathcal{V}, \mathcal{E})$ on
     $\mathcal{V} = \{v_1, v_2, v_3, v_4\} \cong \mathrm{Fin}\,4$ with directed edges
     $\mathcal{E} = \{m_{21}, m_{31}, m_{42}, m_{13}, m_{23}, m_{34}\}$, looplessness, out-degree
     profile `![2, 1, 2, 1]`, maximum out-degree `2`, strong connectivity, and exact $4 \times 4$
     uniform transition probability matrix $\mathcal{B}$.
   - Initial state `example1InitialState := ![5, 3, 7, 2]` with sum $S = 17$, real average
     $q = 17 / 4 = 4.25$, quantized averages $\lfloor q \rfloor = 4$ and $\lceil q \rceil = 5$,
     Euclidean decomposition $17 = 4 \cdot 4 + 1$ ($L = 4, R = 1$), and total initial state error
     $y^{\mathrm{init}} = 5$.
   - Step $k = 0$ and step $k = 1$ verification of Table 1 (``) and the
     transmission variables $c_{lj}^y[0], c_{lj}^z[0]$ and $c_{lj}^y[1], c_{lj}^z[1]$.

## Main declarations

- `Papers.arxiv_2103_05172.card_tokensAt_eq_sum`,
  `Papers.arxiv_2103_05172.sum_tokensAt_eq_sum`,
  `Papers.arxiv_2103_05172.tokenRank_eq_sum`,
  `Papers.arxiv_2103_05172.transZ_eq_sum`,
  `Papers.arxiv_2103_05172.transY_eq_sum`
- `Papers.arxiv_2103_05172.finFourOrd`,
  `Papers.arxiv_2103_05172.example1Digraph`,
  `Papers.arxiv_2103_05172.example1MatrixB`,
  `Papers.arxiv_2103_05172.transitionMatrix_example1Digraph`
- `Papers.arxiv_2103_05172.example1InitialState`,
  `Papers.arxiv_2103_05172.example1State0`,
  `Papers.arxiv_2103_05172.example1State0_table1`,
  `Papers.arxiv_2103_05172.example1State1`,
  `Papers.arxiv_2103_05172.example1State1_table1`,
  `Papers.arxiv_2103_05172.errata_example1_step1_node4`

## Source correspondence

- `Quant_Journal_MassSplitting_20_AUTO_v05.tex`:
  - Section 4, Example 1 (``, Fig. 1 ``, Table 1
    ``, lines 993–1098): `example1Digraph`,
    `transitionMatrix_example1Digraph`, `example1InitialState`, `example1State0`,
    `example1State0_table1`, `example1State0_transY`, `example1State0_transZ`, `example1State1`,
    `example1State1_table1`, `example1State1_transY`, `example1State1_transZ`,
    `errata_example1_step1_node4`.

## Formalization Notes

- In Example 1 (`Quant_Journal_MassSplitting_20_AUTO_v05.tex`,
  Table 1 `` line 1066 and lines 1085–1086, arXiv:2103.05172v1), node
  $v_4$ (`3 : Fin 4`) at time step $k = 1$ has mass variables $y_4[1] = 2$ and $z_4[1] = 1$. The
  printed table lists $y_4^s[1] = 2, z_4^s[1] = 1$ and the text lists $c_{34}^y[1] = 2,
  c_{44}^y[1] = 0, c_{34}^z[1] = 1, c_{44}^z[1] = 0$. Under Algorithm 1
  (``), since $z_4[1] = 1 \le 1$, Iteration Step 1's condition
  $z_4[k] > 1$ does not trigger (so the stored state variables remain $y_4^s[1] = y_4^s[0] = 4,
  z_4^s[1] = z_4^s[0] = 2$, with $q_4^s[1] = 2$) and the `else if z_j[k] ≤ 1` branch sets
  $c_{44}^y[1] = y_4[1] = 2, c_{44}^z[1] = z_4[1] = 1$ and $c_{34}^y[1] = 0, c_{34}^z[1] = 0$.
  This is established in `errata_example1_step1_node4`.
-/

public section

open Finset Function Matrix Relation

namespace Papers.arxiv_2103_05172

section Example1

/-- Unfiltered sum representation of `(s.tokensAt j).card` on `[DecidableEq V]`. -/
theorem card_tokensAt_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (s : AlgState V) (j : V) :
    (s.tokensAt j).card = ∑ l : V, if s.loc l = j then 1 else 0 := by
  rw [AlgState.tokensAt_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs <;> rfl

/-- Unfiltered sum representation of `∑ l ∈ s.tokensAt j, f l` on `[DecidableEq V]`. -/
theorem sum_tokensAt_eq_sum {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (s : AlgState V) (j : V) (f : V → M) :
    ∑ l ∈ s.tokensAt j, f l = ∑ l : V, if s.loc l = j then f l else 0 := by
  rw [AlgState.tokensAt_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs <;> rfl

/-- Unfiltered sum representation of `s.tokenRank ord l` on `[DecidableEq V]`. -/
theorem tokenRank_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (l : V) :
    s.tokenRank ord l =
      ∑ m : V, if s.loc m = s.loc l then (if ord m < ord l then 1 else 0) else 0 := by
  rw [AlgState.tokenRank_def, Finset.card_filter, sum_tokensAt_eq_sum]

/-- Unfiltered sum representation of `s.transZ σ l j` on `[DecidableEq V]`. -/
theorem transZ_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (s : AlgState V) (σ : V → V)
    (l j : V) :
    s.transZ σ l j =
      (if l = j then 1 else 0) +
        ∑ m : V, if s.loc m = j then (if σ m = l then 1 else 0) else 0 := by
  rw [AlgState.transZ_def, Finset.card_filter, sum_tokensAt_eq_sum]
  congr 1
  · split_ifs <;> rfl
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> rfl

/-- Unfiltered sum representation of `s.transY ord σ l j` on `[DecidableEq V]`. -/
theorem transY_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) (l j : V) :
    s.transY ord σ l j =
      (if l = j then s.splitDelta j else 0) +
        ∑ m : V, if s.loc m = j then (if σ m = l then s.nextYOut ord m else 0) else 0 := by
  rw [AlgState.transY_def, Finset.sum_filter, sum_tokensAt_eq_sum]
  congr 1
  · split_ifs <;> rfl
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> rfl

/-- Canonical order-preserving vertex index equivalence `Fin 4 ≃ Fin (Fintype.card (Fin 4))` for
the 4-node network of Example 1. -/
def finFourOrd : Fin 4 ≃ Fin (Fintype.card (Fin 4)) :=
  finCongr (Fintype.card_fin 4).symm

/-- Definitional unfolding of `finFourOrd`. -/
lemma finFourOrd_def : finFourOrd = finCongr (Fintype.card_fin 4).symm := by rfl

@[simp] private lemma finFourOrd_lt_iff (a b : Fin 4) :
    finFourOrd a < finFourOrd b ↔ a < b := by
  simp [finFourOrd_def]

/-- The 4-node strongly connected digraph $\mathcal{G}_d = (\mathcal{V}, \mathcal{E})$ from
Example 1 and Figure 1, on $\mathcal{V} = \{v_1, v_2, v_3, v_4\} \cong \mathrm{Fin}\,4$ with
directed communication edges $\mathcal{E} = \{m_{21}, m_{31}, m_{42}, m_{13}, m_{23}, m_{34}\}$
(where `Adj j l` denotes a directed link $m_{lj}$ from transmitter `j` to receiver `l`). -/
def example1Digraph : Digraph (Fin 4) where
  Adj j l :=
    (j = 0 ∧ (l = 1 ∨ l = 2)) ∨ (j = 1 ∧ l = 3) ∨ (j = 2 ∧ (l = 0 ∨ l = 1)) ∨ (j = 3 ∧ l = 2)

/-- Definitional unfolding of `example1Digraph`. -/
lemma example1Digraph_def :
    example1Digraph =
      ⟨fun j l ↦
        (j = 0 ∧ (l = 1 ∨ l = 2)) ∨ (j = 1 ∧ l = 3) ∨
          (j = 2 ∧ (l = 0 ∨ l = 1)) ∨ (j = 3 ∧ l = 2)⟩ := by rfl

/-- Adjacency characterization for `example1Digraph`. -/
@[simp, grind =] theorem example1Digraph_adj (j l : Fin 4) :
    example1Digraph.Adj j l ↔
      (j = 0 ∧ (l = 1 ∨ l = 2)) ∨ (j = 1 ∧ l = 3) ∨
        (j = 2 ∧ (l = 0 ∨ l = 1)) ∨ (j = 3 ∧ l = 2) := by rfl

/-- Decidable adjacency predicate for `example1Digraph`. -/
scoped instance instDecidableRelExample1DigraphAdj : DecidableRel example1Digraph.Adj :=
  fun j l ↦ by rw [example1Digraph_adj]; infer_instance

/-- The 4-node digraph `example1Digraph` is loopless. -/
theorem example1Digraph_isLoopless : example1Digraph.IsLoopless :=
  fun j ↦ by fin_cases j <;> decide

/-- Out-degree vector $\mathcal{D}^+ = (2, 1, 2, 1)$ of `example1Digraph`. -/
theorem example1Digraph_outDegree (j : Fin 4) :
    example1Digraph.outDegree j = ![2, 1, 2, 1] j := by
  rw [example1Digraph.outDegree_eq_card_filter]; fin_cases j <;> decide

/-- The maximum out-degree $\mathcal{D}_{\max}^+$ of `example1Digraph` is `2`. -/
theorem example1Digraph_maxOutDegree : example1Digraph.maxOutDegree = 2 := by
  refine le_antisymm (Digraph.maxOutDegree_le_iff.mpr fun j ↦ ?_) ?_
  · rw [example1Digraph_outDegree]; fin_cases j <;> decide
  · have h0 := example1Digraph.outDegree_le_maxOutDegree 0
    rw [example1Digraph_outDegree] at h0; exact h0

/-- The 4-node digraph `example1Digraph` is strongly connected (containing the directed Hamiltonian
cycle $0 \to 1 \to 3 \to 2 \to 0$). -/
theorem example1Digraph_isStronglyConnected : example1Digraph.IsStronglyConnected := by
  have h01 : example1Digraph.Adj 0 1 := by decide
  have h13 : example1Digraph.Adj 1 3 := by decide
  have h32 : example1Digraph.Adj 3 2 := by decide
  have h20 : example1Digraph.Adj 2 0 := by decide
  have hto0 : ∀ u : Fin 4, ReflTransGen example1Digraph.Adj u 0 := by
    intro u; fin_cases u
    exacts [.refl, ((ReflTransGen.single h13).tail h32).tail h20, ReflTransGen.single h20,
      (ReflTransGen.single h32).tail h20]
  have hfrom0 : ∀ v : Fin 4, ReflTransGen example1Digraph.Adj 0 v := by
    intro v; fin_cases v
    exacts [.refl, ReflTransGen.single h01, ((ReflTransGen.single h01).tail h13).tail h32,
      (ReflTransGen.single h01).tail h13]
  exact fun u v ↦ (hto0 u).trans (hfrom0 v)

/-- The explicit $4 \times 4$ uniform transition probability matrix $\mathcal{B}$ displayed in
Example 1. -/
noncomputable def example1MatrixB : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1 / 3, 0, 1 / 3, 0],
    ![1 / 3, 1 / 2, 1 / 3, 0],
    ![1 / 3, 0, 1 / 3, 1 / 2],
    ![0, 1 / 2, 0, 1 / 2]]

/-- Definitional unfolding of `example1MatrixB`. -/
lemma example1MatrixB_def :
    example1MatrixB =
      ![![1 / 3, 0, 1 / 3, 0],
        ![1 / 3, 1 / 2, 1 / 3, 0],
        ![1 / 3, 0, 1 / 3, 1 / 2],
        ![0, 1 / 2, 0, 1 / 2]] := by rfl

/-- Entrywise equality of `transitionMatrix example1Digraph` with the $4 \times 4$ matrix
$\mathcal{B}$ displayed in Example 1. -/
theorem transitionMatrix_example1Digraph_apply (l j : Fin 4) :
    transitionMatrix example1Digraph l j = example1MatrixB l j := by
  rw [transitionMatrix_apply, example1Digraph_outDegree, example1MatrixB_def]
  fin_cases l <;> fin_cases j <;> simp <;> norm_num

/-- Matrix equality `transitionMatrix example1Digraph = example1MatrixB`. -/
theorem transitionMatrix_example1Digraph :
    transitionMatrix example1Digraph = example1MatrixB :=
  Matrix.ext transitionMatrix_example1Digraph_apply

/-- Initial quantized node states $y[0] = (5, 3, 7, 2)^{\mathsf{T}}$ in Example 1. -/
def example1InitialState : Fin 4 → ℤ := ![5, 3, 7, 2]

/-- Definitional unfolding of `example1InitialState`. -/
lemma example1InitialState_def : example1InitialState = ![5, 3, 7, 2] := by rfl

/-- The initial sum $S = 5 + 3 + 7 + 2 = 17$ in Example 1. -/
theorem example1_initialSum : initialSum example1InitialState = 17 := by
  rw [initialSum_def, example1InitialState_def]; decide

/-- The true real average $q = 17 / 4 = 4.25$ in Example 1. -/
theorem example1_realAverage : realAverage example1InitialState = 17 / 4 := by
  rw [realAverage_eq_initialSum_div, example1_initialSum]; norm_num

/-- The floor of the initial average $\lfloor q \rfloor = 4$ in Example 1. -/
theorem example1_floorAverage : floorAverage example1InitialState = 4 := by
  rw [floorAverage_eq_initialQuotient, initialQuotient_def, example1_initialSum]; decide

/-- The ceiling of the initial average $\lceil q \rceil = 5$ in Example 1. -/
theorem example1_ceilAverage : ceilAverage example1InitialState = 5 := by
  rw [ceilAverage_eq_ite, initialQuotient_def, initialRemainder_def, example1_initialSum]; decide

/-- The Euclidean quotient $L = 4$ in Example 1. -/
theorem example1_initialQuotient : initialQuotient example1InitialState = 4 := by
  rw [initialQuotient_def, example1_initialSum]; decide

/-- The Euclidean remainder $R = 1$ in Example 1. -/
theorem example1_initialRemainder : initialRemainder example1InitialState = 1 := by
  rw [initialRemainder_def, example1_initialSum]; decide

/-- The total initial state error $y^{\mathrm{init}} = (7 - 5) + (4 - 3) + (4 - 2) = 5$ in
Example 1. -/
theorem example1_initialError : initialError example1InitialState = 5 := by
  rw [initialError_def, example1_ceilAverage, example1_floorAverage, example1InitialState_def]
  decide

/-- Initial algorithm state at time step $k = 0$ in Example 1. -/
def example1State0 : AlgState (Fin 4) := initState example1InitialState

/-- Definitional unfolding of `example1State0`. -/
lemma example1State0_def : example1State0 = initState example1InitialState := by rfl

/-- Verification of the $k = 0$ row of Table 1 (``):
$y[0] = (10, 6, 14, 4)$, $z[0] = (2, 2, 2, 2)$, $y^s[0] = (10, 6, 14, 4)$,
$z^s[0] = (2, 2, 2, 2)$, and $q^s[0] = (5, 3, 7, 2)$. -/
theorem example1State0_table1 (j : Fin 4) :
    example1State0.massY j = ![10, 6, 14, 4] j ∧
      example1State0.massZ j = ![2, 2, 2, 2] j ∧
        example1State0.stateY j = ![10, 6, 14, 4] j ∧
          example1State0.stateZ j = ![2, 2, 2, 2] j ∧
            example1State0.stateQ j = ![5, 3, 7, 2] j := by
  fin_cases j <;>
    simp [example1State0_def, example1InitialState_def, AlgState.stateY_def, AlgState.stateZ_def]

/-- Moving-token destination choices at time step $k = 0$ in Example 1: nodes $v_1, v_2, v_3, v_4$
transmit their moving tokens to $v_2, v_2, v_1, v_3$ respectively. -/
def example1Step0Choice : Fin 4 → Fin 4 := ![1, 1, 0, 2]

/-- Definitional unfolding of `example1Step0Choice`. -/
lemma example1Step0Choice_def : example1Step0Choice = ![1, 1, 0, 2] := by rfl

/-- Verification of the step $k = 0$ numerator transmission variables $c_{lj}^y[0]$ displayed in
Example 1. -/
theorem example1State0_transY (l j : Fin 4) :
    example1State0.transY finFourOrd example1Step0Choice l j =
      ![![5, 0, 7, 0],
        ![5, 6, 0, 0],
        ![0, 0, 7, 2],
        ![0, 0, 0, 2]] l j := by
  rw [transY_eq_sum]
  fin_cases l <;> fin_cases j <;>
    simp [example1State0_def, example1InitialState_def, example1Step0Choice_def,
      AlgState.nextYOut_def, AlgState.splitDelta_def, AlgState.splitRem_def, tokenRank_eq_sum]

/-- Verification of the step $k = 0$ denominator transmission variables $c_{lj}^z[0]$ displayed in
Example 1. -/
theorem example1State0_transZ (l j : Fin 4) :
    example1State0.transZ example1Step0Choice l j =
      ![![1, 0, 1, 0],
        ![1, 2, 0, 0],
        ![0, 0, 1, 1],
        ![0, 0, 0, 1]] l j := by
  rw [transZ_eq_sum]
  fin_cases l <;> fin_cases j <;>
    simp [example1State0_def, example1Step0Choice_def]

/-- Algorithm state at time step $k = 1$ in Example 1 after applying `example1Step0Choice`. -/
noncomputable def example1State1 : AlgState (Fin 4) :=
  example1State0.stepState finFourOrd example1Step0Choice

/-- Definitional unfolding of `example1State1`. -/
lemma example1State1_def :
    example1State1 = example1State0.stepState finFourOrd example1Step0Choice := by rfl

/-- At time step $k = 1$ in Example 1, both stationary and moving token values are
`![5, 3, 7, 2]` and moving token locations are `![1, 1, 0, 2]`. -/
theorem example1State1_tokens (j : Fin 4) :
    example1State1.yIns j = ![5, 3, 7, 2] j ∧
      example1State1.yOut j = ![5, 3, 7, 2] j ∧
        example1State1.loc j = ![1, 1, 0, 2] j ∧
          example1State1.ysPrev j = ![10, 6, 14, 4] j ∧
            example1State1.zsPrev j = ![2, 2, 2, 2] j ∧
              example1State1.qsPrev j = ![5, 3, 7, 2] j := by
  rw [example1State1_def, stepState_yIns, stepState_yOut, stepState_loc, stepState_ysPrev,
    stepState_zsPrev, stepState_qsPrev]
  fin_cases j <;>
    simp [example1State0_def, example1InitialState_def, example1Step0Choice_def,
      AlgState.nextYOut_def, AlgState.splitDelta_def, AlgState.splitRem_def, tokenRank_eq_sum,
      AlgState.stateY_def, AlgState.stateZ_def]

/-- Verification of the $k = 1$ mass variables $y[1] = (12, 11, 9, 2)$ and $z[1] = (2, 3, 2, 1)$
in Table 1 (``). -/
theorem example1State1_massY_and_massZ (j : Fin 4) :
    example1State1.massY j = ![12, 11, 9, 2] j ∧
      example1State1.massZ j = ![2, 3, 2, 1] j := by
  rw [AlgState.massY_def, AlgState.massZ_def, sum_tokensAt_eq_sum, card_tokensAt_eq_sum,
    Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases j <;>
    simp [(example1State1_tokens _).1, (example1State1_tokens _).2.1,
      (example1State1_tokens _).2.2.1]

/-- Verification of the $k = 1$ row of Table 1 (``):
$y[1] = (12, 11, 9, 2)$, $z[1] = (2, 3, 2, 1)$, $q^s[1] = (6, 3, 4, 2)$, together with
$y^s[1] = (12, 11, 9, 4)$ and $z^s[1] = (2, 3, 2, 2)$ (where node $v_4$ has $z_4[1] = 1$ so its
event-trigger condition $z_4[1] > 1$ is inactive and $q_4^s[1] = q_4^s[0] = 2$). -/
theorem example1State1_table1 (j : Fin 4) :
    example1State1.massY j = ![12, 11, 9, 2] j ∧
      example1State1.massZ j = ![2, 3, 2, 1] j ∧
        example1State1.stateY j = ![12, 11, 9, 4] j ∧
          example1State1.stateZ j = ![2, 3, 2, 2] j ∧
            example1State1.stateQ j = ![6, 3, 4, 2] j := by
  rw [AlgState.stateY_def, AlgState.stateZ_def, AlgState.stateQ_def]
  fin_cases j <;>
    simp [(example1State1_massY_and_massZ _).1, (example1State1_massY_and_massZ _).2,
      (example1State1_tokens _).2.2.2.1, (example1State1_tokens _).2.2.2.2.1,
      (example1State1_tokens _).2.2.2.2.2]

/-- Verification of the step $k = 1$ mass-splitting quotients $\delta[1] = (6, 3, 4, 2)$ and
remainders $mas^{\mathrm{rem}}[1] = (0, 2, 1, 0)$ in Example 1. -/
theorem example1State1_splitDelta_and_splitRem (j : Fin 4) :
    example1State1.splitDelta j = ![6, 3, 4, 2] j ∧
      example1State1.splitRem j = ![0, 2, 1, 0] j := by
  rw [AlgState.splitDelta_def, AlgState.splitRem_def]
  fin_cases j <;>
    simp [(example1State1_massY_and_massZ _).1, (example1State1_massY_and_massZ _).2]

/-- Moving-token destination choices at time step $k = 1$ in Example 1: tokens `0` and `1`
(currently at $v_2$) move to $v_4$, token `2` (currently at $v_1$) stays at $v_1$, and token `3`
(currently at $v_3$) moves to $v_1$. -/
def example1Step1Choice : Fin 4 → Fin 4 := ![3, 3, 0, 0]

/-- Definitional unfolding of `example1Step1Choice`. -/
lemma example1Step1Choice_def : example1Step1Choice = ![3, 3, 0, 0] := by rfl

/-- Verification of the step $k = 1$ numerator transmission variables $c_{lj}^y[1]$ in
Example 1 ($c_{11}^y[1] = 12$; $c_{22}^y[1] = 3, c_{42}^y[1] = 8$; $c_{13}^y[1] = 5,
c_{33}^y[1] = 4$; and $c_{34}^y[1] = 0, c_{44}^y[1] = 2$ under Algorithm 1's `z_4[1] ≤ 1` rule). -/
theorem example1State1_transY (l j : Fin 4) :
    example1State1.transY finFourOrd example1Step1Choice l j =
      ![![12, 0, 5, 0],
        ![0, 3, 0, 0],
        ![0, 0, 4, 0],
        ![0, 8, 0, 2]] l j := by
  rw [transY_eq_sum]
  fin_cases l <;> fin_cases j <;>
    simp [Fin.sum_univ_four, example1Step1Choice_def, AlgState.nextYOut_def, tokenRank_eq_sum,
      (example1State1_splitDelta_and_splitRem _).1, (example1State1_splitDelta_and_splitRem _).2,
      (example1State1_tokens _).2.2.1]

/-- Verification of the step $k = 1$ denominator transmission variables $c_{lj}^z[1]$ in
Example 1. -/
theorem example1State1_transZ (l j : Fin 4) :
    example1State1.transZ example1Step1Choice l j =
      ![![2, 0, 1, 0],
        ![0, 1, 0, 0],
        ![0, 0, 1, 0],
        ![0, 2, 0, 1]] l j := by
  rw [transZ_eq_sum, Fin.sum_univ_four]
  fin_cases l <;> fin_cases j <;>
    simp [example1Step1Choice_def, (example1State1_tokens _).2.2.1]

/-- At step $k = 1$ of Example 1, node $v_4$ (`3 : Fin 4`) has $y_4[1] = 2$ and $z_4[1] = 1$ (so
the event-trigger condition $z_4[1] > 1$ is false); under Algorithm 1's `else if z_j[k] ≤ 1`
branch, node $v_4$ retains $y_4^s[1] = 4, z_4^s[1] = 2, q_4^s[1] = 2$ and sets
$c_{34}^y[1] = 0, c_{44}^y[1] = 2, c_{34}^z[1] = 0, c_{44}^z[1] = 1$ (rather than updating
$y_4^s[1] = 2, z_4^s[1] = 1$ or transmitting its stationary token to $v_3$). -/
theorem errata_example1_step1_node4 :
    example1State1.massY 3 = 2 ∧
      example1State1.massZ 3 = 1 ∧
        ¬ (1 < example1State1.massZ 3) ∧
          example1State1.stateY 3 = 4 ∧
            example1State1.stateZ 3 = 2 ∧
              example1State1.stateQ 3 = 2 ∧
                example1State1.transY finFourOrd example1Step1Choice 2 3 = 0 ∧
                  example1State1.transY finFourOrd example1Step1Choice 3 3 = 2 ∧
                    example1State1.transZ example1Step1Choice 2 3 = 0 ∧
                      example1State1.transZ example1Step1Choice 3 3 = 1 := by
  have htab := example1State1_table1 3
  have hty2 := example1State1_transY 2 3
  have hty3 := example1State1_transY 3 3
  have htz2 := example1State1_transZ 2 3
  have htz3 := example1State1_transZ 3 3
  simp only [Matrix.cons_val] at htab hty2 hty3 htz2 htz3
  exact ⟨htab.1, htab.2.1, by omega, htab.2.2.1, htab.2.2.2.1, htab.2.2.2.2,
    hty2, hty3, htz2, htz3⟩

end Example1

end Papers.arxiv_2103_05172
