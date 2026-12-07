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
# Dynamic Digraph Connectivity, Window Arrival Bounds, and Random Topology Ensembles

This module formalizes the dynamic digraph connectivity assumptions ($A_1, A_2, \overline{A_2}$),
single-token random-walk arrival probability bounds over time-varying directed graphs, and the
expected transition matrix analysis for random i.i.d. digraph ensembles from Rikos, Hadjicostis,
and Johansson (*Fast Quantized Average Consensus over Static and Dynamic Directed Graphs*,
arXiv:2103.05172v1):

1. **Dynamic window connectivity assumptions and uniform window bridges**:
   - Dynamic window connectivity `DynamicWindowAssumption` ($t_{m+1} - t_m \le l$) and strict
     window connectivity `DynamicWindowAssumptionStrict` ($0 < t_{m+1} - t_m < l$), together with
     `DynamicWindowAssumptionStrict.toDynamicWindowAssumption` and positivity `0 < l`
     (`DynamicWindowAssumption.pos_of_assumption`).
   - Window membership `exists_window_mem_of_dynamicWindowAssumption`, nominal edge inclusion
     `adj_nom_of_dynamicWindowAssumption`, degree bounds `outDegree_le_of_dynamicWindowAssumption`
     and `maxOutDegree_le_of_dynamicWindowAssumption`, and active-edge offset existence
     `exists_offset_adj_of_dynamicWindowAssumption`.
   - Uniform window connectivity `UniformWindowConnectivity` and the general bridge
     `DynamicWindowAssumption.uniformWindowConnectivity_two_mul` showing that any dynamic window
     sequence with bound $l$ satisfies uniform $2l$-step window connectivity from every time step.
2. **Dynamic single-token arrival probability bounds**:
   - Block-structured arrival lower bound `dynTokenProb_window_ge`, strict positivity
     `dynTokenProb_window_pos`, and complementary non-arrival upper bound
     `one_sub_dynTokenProb_window_le` over $l (n - 1)$ steps, with specializations to
     `UniformWindowConnectivity` and periodic window sequences.
   - General non-periodic window-boundary arrival lower bound
     `dynTokenProb_of_dynamicWindowAssumption` (and `dynTokenProb_zero_of_dynamicWindowAssumption`,
     `dynTokenProb_pos_of_dynamicWindowAssumption`,
     `one_sub_dynTokenProb_of_dynamicWindowAssumption`) establishing
     $(1 + \mathcal{D}_{\max}^+)^{-l(n-1)} \le (\mathcal{B}[t_{m_0} + l(n-1) - 1] \cdots
     \mathcal{B}[t_{m_0}])_{ij}$ under arbitrary non-periodic window boundaries $t_m$.
3. **Random i.i.d. digraph ensembles**:
   - Ensemble union digraph `ensembleUnionDigraph`, expected transition matrix
     `expectedTransitionMatrix`, minimum selection probability `minEnsembleProb`, and maximum
     ensemble out-degree `maxEnsembleOutDegree`.
   - Expected multi-step transition lower bound `remark6_expectedTransitionMatrix_pow_ge` proving
     $[p_{\theta_{\min}}^{-1} (1 + \mathcal{D}_{\max}^+)]^{-(n-1)} \le
     (\mathbb{E}[\mathcal{B}[k]]^{n-1})_{ij}$.

## Main declarations

- `Papers.arxiv_2103_05172.DynamicWindowAssumption`,
  `Papers.arxiv_2103_05172.DynamicWindowAssumptionStrict`,
  `Papers.arxiv_2103_05172.DynamicWindowAssumption.pos_of_assumption`,
  `Papers.arxiv_2103_05172.UniformWindowConnectivity`,
  `Papers.arxiv_2103_05172.DynamicWindowAssumption.uniformWindowConnectivity_two_mul`
- `Papers.arxiv_2103_05172.dynTokenProb_window_ge`,
  `Papers.arxiv_2103_05172.dynTokenProb_window_pos`,
  `Papers.arxiv_2103_05172.one_sub_dynTokenProb_window_le`,
  `Papers.arxiv_2103_05172.dynTokenProb_of_dynamicWindowAssumption`,
  `Papers.arxiv_2103_05172.dynTokenProb_zero_of_dynamicWindowAssumption`,
  `Papers.arxiv_2103_05172.one_sub_dynTokenProb_of_dynamicWindowAssumption`
- `Papers.arxiv_2103_05172.ensembleUnionDigraph`,
  `Papers.arxiv_2103_05172.expectedTransitionMatrix`,
  `Papers.arxiv_2103_05172.minEnsembleProb`,
  `Papers.arxiv_2103_05172.maxEnsembleOutDegree`,
  `Papers.arxiv_2103_05172.remark6_expectedTransitionMatrix_pow_ge`,
  `Papers.arxiv_2103_05172.errata_remark6_uninverted_prob_counterexample`

## Source correspondence

- `Quant_Journal_MassSplitting_20_AUTO_v05.tex`:
  - Section 5 (``, Assumption 1 ($A_1, A_2, \overline{A_2}$),
    Algorithm 2 ``): `DynamicWindowAssumption`,
    `DynamicWindowAssumptionStrict`, `UniformWindowConnectivity`,
    `DynamicWindowAssumption.uniformWindowConnectivity_two_mul`, `ensembleUnionDigraph`,
    `expectedTransitionMatrix`.
  - Section 5.1 (``, eqs. (18)–(20),
    ``, ``,
    ``, Remark 6): `dynTokenProb_window_ge`,
    `dynTokenProb_window_pos`, `one_sub_dynTokenProb_window_le`,
    `dynTokenProb_of_dynamicWindowAssumption`, `one_sub_dynTokenProb_of_dynamicWindowAssumption`,
    `remark6_expectedTransitionMatrix_pow_ge`,
    `errata_remark6_uninverted_prob_counterexample`.

## Formalization Notes

- In Section 5.1, Remark 6, eq. (20) (`` in `arXiv:2103.05172v1`), the
  displayed lower bound is written as $[p_{\theta_{\min}} (1 + \mathcal{D}_{\max}^+)]^{-(n-1)}$,
  missing the inversion on $p_{\theta_{\min}}$ inside the negated exponent. Because each step along
  a directed path selects a topology with probability at least $p_{\theta_{\min}}$ and an outgoing
  link with probability at least $(1 + \mathcal{D}_{\max}^+)^{-1}$, the one-step lower bound is
  $p_{\theta_{\min}} (1 + \mathcal{D}_{\max}^+)^{-1} =
  [p_{\theta_{\min}}^{-1} (1 + \mathcal{D}_{\max}^+)]^{-1}$, yielding
  $[p_{\theta_{\min}}^{-1} (1 + \mathcal{D}_{\max}^+)]^{-(n-1)}$ in
  `remark6_expectedTransitionMatrix_pow_ge`. When $p_{\theta_{\min}}$ is not inverted inside the
  bracket, $[p_{\theta_{\min}} (1 + \mathcal{D}_{\max}^+)]^{-(n-1)}$ can exceed $1$ for uniform
  ensembles of $M \ge 3$ sparse digraphs, as demonstrated on $V = \mathrm{Fin}\,2$ and
  $\Theta = \mathrm{Fin}\,3$ in `errata_remark6_uninverted_prob_counterexample`.
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_2103_05172

section DynamicConnectivity
variable {V : Type*}

/-- Dynamic window connectivity assumption: for a sequence of dynamic digraphs
`G : ℕ → Digraph V`, a strongly connected nominal digraph `G_nom : Digraph V`, a window bound
`l : ℕ`, and a strictly increasing sequence of time instants `tseq : ℕ → ℕ` with `tseq 0 = 0` and
`tseq (m + 1) - tseq m ≤ l`, each window union digraph
`unionDigraph G (tseq m) (tseq (m + 1) - 1)` coincides with `G_nom`. -/
def DynamicWindowAssumption (G : ℕ → Digraph V) (G_nom : Digraph V) (l : ℕ)
    (tseq : ℕ → ℕ) : Prop :=
  tseq 0 = 0 ∧ G_nom.IsStronglyConnected ∧
    ∀ m : ℕ, tseq m < tseq (m + 1) ∧ tseq (m + 1) - tseq m ≤ l ∧
      unionDigraph G (tseq m) (tseq (m + 1) - 1) = G_nom

/-- Definitional unfolding of `DynamicWindowAssumption`. -/
lemma dynamicWindowAssumption_def (G : ℕ → Digraph V) (G_nom : Digraph V) (l : ℕ)
    (tseq : ℕ → ℕ) :
    DynamicWindowAssumption G G_nom l tseq =
      (tseq 0 = 0 ∧ G_nom.IsStronglyConnected ∧
        ∀ m : ℕ, tseq m < tseq (m + 1) ∧ tseq (m + 1) - tseq m ≤ l ∧
          unionDigraph G (tseq m) (tseq (m + 1) - 1) = G_nom) := by rfl

@[simp, grind =] theorem dynamicWindowAssumption_iff {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} {tseq : ℕ → ℕ} :
    DynamicWindowAssumption G G_nom l tseq ↔
      tseq 0 = 0 ∧ G_nom.IsStronglyConnected ∧
        ∀ m : ℕ, tseq m < tseq (m + 1) ∧ tseq (m + 1) - tseq m ≤ l ∧
          unionDigraph G (tseq m) (tseq (m + 1) - 1) = G_nom := by rfl

/-- Strict dynamic window connectivity assumption with strict window-length inequality
`0 < tseq (m + 1) - tseq m < l` for every window index `m : ℕ`. -/
def DynamicWindowAssumptionStrict (G : ℕ → Digraph V) (G_nom : Digraph V) (l : ℕ)
    (tseq : ℕ → ℕ) : Prop :=
  tseq 0 = 0 ∧ G_nom.IsStronglyConnected ∧
    ∀ m : ℕ, tseq m < tseq (m + 1) ∧ tseq (m + 1) - tseq m < l ∧
      unionDigraph G (tseq m) (tseq (m + 1) - 1) = G_nom

/-- Definitional unfolding of `DynamicWindowAssumptionStrict`. -/
lemma dynamicWindowAssumptionStrict_def (G : ℕ → Digraph V) (G_nom : Digraph V) (l : ℕ)
    (tseq : ℕ → ℕ) :
    DynamicWindowAssumptionStrict G G_nom l tseq =
      (tseq 0 = 0 ∧ G_nom.IsStronglyConnected ∧
        ∀ m : ℕ, tseq m < tseq (m + 1) ∧ tseq (m + 1) - tseq m < l ∧
          unionDigraph G (tseq m) (tseq (m + 1) - 1) = G_nom) := by rfl

@[simp, grind =] theorem dynamicWindowAssumptionStrict_iff {G : ℕ → Digraph V}
    {G_nom : Digraph V} {l : ℕ} {tseq : ℕ → ℕ} :
    DynamicWindowAssumptionStrict G G_nom l tseq ↔
      tseq 0 = 0 ∧ G_nom.IsStronglyConnected ∧
        ∀ m : ℕ, tseq m < tseq (m + 1) ∧ tseq (m + 1) - tseq m < l ∧
          unionDigraph G (tseq m) (tseq (m + 1) - 1) = G_nom := by rfl

/-- Strict dynamic window connectivity `DynamicWindowAssumptionStrict G G_nom l tseq` implies
`DynamicWindowAssumption G G_nom l tseq`. -/
theorem DynamicWindowAssumptionStrict.toDynamicWindowAssumption {G : ℕ → Digraph V}
    {G_nom : Digraph V} {l : ℕ} {tseq : ℕ → ℕ}
    (h : DynamicWindowAssumptionStrict G G_nom l tseq) :
    DynamicWindowAssumption G G_nom l tseq :=
  ⟨h.1, h.2.1, fun m ↦ ⟨(h.2.2 m).1, le_of_lt (h.2.2 m).2.1, (h.2.2 m).2.2⟩⟩

/-- Any sequence satisfying `DynamicWindowAssumption G G_nom l tseq` has strictly positive window
bound `0 < l`. -/
theorem DynamicWindowAssumption.pos_of_assumption {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} {tseq : ℕ → ℕ} (h : DynamicWindowAssumption G G_nom l tseq) : 0 < l := by
  have h0 : tseq 0 = 0 := h.1
  have hlt : tseq 0 < tseq 1 := (h.2.2 0).1
  have hle : tseq 1 - tseq 0 ≤ l := (h.2.2 0).2.1
  omega

/-- Under `DynamicWindowAssumption G G_nom l tseq`, every time step `k : ℕ` belongs to some closed
time window `[tseq m, tseq (m + 1) - 1]`. -/
theorem exists_window_mem_of_dynamicWindowAssumption {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} {tseq : ℕ → ℕ} (h : DynamicWindowAssumption G G_nom l tseq) (k : ℕ) :
    ∃ m : ℕ, tseq m ≤ k ∧ k ≤ tseq (m + 1) - 1 := by
  rcases h with ⟨h0, _, hstep⟩
  induction k with
  | zero =>
    have hlt : tseq 0 < tseq 1 := (hstep 0).1
    exact ⟨0, by omega, by omega⟩
  | succ k ih =>
    rcases ih with ⟨m, hm1, hm2⟩
    by_cases hlt : k + 1 ≤ tseq (m + 1) - 1
    · exact ⟨m, Nat.le_succ_of_le hm1, hlt⟩
    · have hEq : k + 1 = tseq (m + 1) := by have := (hstep m).1; omega
      have hnext : tseq (m + 1) < tseq (m + 1 + 1) := (hstep (m + 1)).1
      exact ⟨m + 1, by omega, by omega⟩

/-- Under `DynamicWindowAssumption G G_nom l tseq`, every active edge of `G k` at any time step `k`
is an edge of the nominal digraph `G_nom`. -/
theorem adj_nom_of_dynamicWindowAssumption {G : ℕ → Digraph V} {G_nom : Digraph V} {l : ℕ}
    {tseq : ℕ → ℕ} (h : DynamicWindowAssumption G G_nom l tseq) (k : ℕ) {u v : V}
    (hadj : (G k).Adj u v) : G_nom.Adj u v := by
  obtain ⟨m, hm1, hm2⟩ := exists_window_mem_of_dynamicWindowAssumption h k
  have hunion : unionDigraph G (tseq m) (tseq (m + 1) - 1) = G_nom := (h.2.2 m).2.2
  rw [← hunion, unionDigraph_adj]
  exact ⟨k, hm1, hm2, hadj⟩

/-- Under `DynamicWindowAssumption G G_nom l tseq`, the out-degree of every vertex `u` in `G k` is
at most its out-degree in the nominal digraph `G_nom`. -/
theorem outDegree_le_of_dynamicWindowAssumption [Fintype V] {G : ℕ → Digraph V}
    {G_nom : Digraph V} {l : ℕ} {tseq : ℕ → ℕ}
    (h : DynamicWindowAssumption G G_nom l tseq) (k : ℕ) (u : V) :
    (G k).outDegree u ≤ G_nom.outDegree u := by
  classical
  rw [(G k).outDegree_eq_card_filter u, G_nom.outDegree_eq_card_filter u]
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact adj_nom_of_dynamicWindowAssumption h k hv

/-- Under `DynamicWindowAssumption G G_nom l tseq`, the maximum out-degree of `G k` is at most
`G_nom.maxOutDegree` at every time step `k : ℕ`. -/
theorem maxOutDegree_le_of_dynamicWindowAssumption [Fintype V] {G : ℕ → Digraph V}
    {G_nom : Digraph V} {l : ℕ} {tseq : ℕ → ℕ}
    (h : DynamicWindowAssumption G G_nom l tseq) (k : ℕ) :
    (G k).maxOutDegree ≤ G_nom.maxOutDegree :=
  Digraph.maxOutDegree_le_iff.mpr fun u ↦
    (outDegree_le_of_dynamicWindowAssumption h k u).trans (G_nom.outDegree_le_maxOutDegree u)

/-- Under `DynamicWindowAssumption G G_nom l tseq`, for every window index `m : ℕ` and every edge
`G_nom.Adj u v` of the nominal digraph, there exists a relative time offset `t < l` such that
`tseq m + t < tseq (m + 1)` and `(G (tseq m + t)).Adj u v`. -/
theorem exists_offset_adj_of_dynamicWindowAssumption {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} {tseq : ℕ → ℕ} (h : DynamicWindowAssumption G G_nom l tseq) (m : ℕ) {u v : V}
    (hadj : G_nom.Adj u v) :
    ∃ t < l, tseq m + t < tseq (m + 1) ∧ (G (tseq m + t)).Adj u v := by
  have hm := h.2.2 m
  have hunion : (unionDigraph G (tseq m) (tseq (m + 1) - 1)).Adj u v := by rwa [hm.2.2]
  rw [unionDigraph_adj] at hunion
  obtain ⟨k, hk1, hk2, hG⟩ := hunion
  refine ⟨k - tseq m, by omega, by omega, ?_⟩
  rwa [Nat.add_sub_of_le hk1]

/-- For a periodic window sequence `tseq m = m * l` satisfying `DynamicWindowAssumption`, every
`l`-step block `[m * l, (m + 1) * l)` contains every edge of `G_nom`. -/
theorem exists_block_adj_of_periodic_dynamicWindowAssumption {G : ℕ → Digraph V}
    {G_nom : Digraph V} {l : ℕ} (h : DynamicWindowAssumption G G_nom l (fun m ↦ m * l))
    (m : ℕ) {u v : V} (hadj : G_nom.Adj u v) : ∃ t < l, (G (m * l + t)).Adj u v := by
  obtain ⟨t, htl, _, hG⟩ := exists_offset_adj_of_dynamicWindowAssumption h m hadj
  exact ⟨t, htl, hG⟩

/-- Uniform `l`-step window connectivity of a dynamic digraph sequence `G : ℕ → Digraph V` with
respect to a strongly connected nominal digraph `G_nom : Digraph V`: every `l` consecutive time
steps contain every edge of `G_nom`, and `(G k).maxOutDegree ≤ G_nom.maxOutDegree` for all `k`. -/
def UniformWindowConnectivity [Fintype V] (G : ℕ → Digraph V) (G_nom : Digraph V)
    (l : ℕ) : Prop :=
  0 < l ∧ G_nom.IsStronglyConnected ∧ (∀ k : ℕ, (G k).maxOutDegree ≤ G_nom.maxOutDegree) ∧
    ∀ k₀ : ℕ, ∀ u v : V, G_nom.Adj u v → ∃ t < l, (G (k₀ + t)).Adj u v

/-- Definitional unfolding of `UniformWindowConnectivity`. -/
lemma uniformWindowConnectivity_def [Fintype V] (G : ℕ → Digraph V) (G_nom : Digraph V)
    (l : ℕ) :
    UniformWindowConnectivity G G_nom l =
      (0 < l ∧ G_nom.IsStronglyConnected ∧ (∀ k : ℕ, (G k).maxOutDegree ≤ G_nom.maxOutDegree) ∧
        ∀ k₀ : ℕ, ∀ u v : V, G_nom.Adj u v → ∃ t < l, (G (k₀ + t)).Adj u v) := by rfl

@[simp, grind =] theorem uniformWindowConnectivity_iff [Fintype V] {G : ℕ → Digraph V}
    {G_nom : Digraph V} {l : ℕ} :
    UniformWindowConnectivity G G_nom l ↔
      0 < l ∧ G_nom.IsStronglyConnected ∧ (∀ k : ℕ, (G k).maxOutDegree ≤ G_nom.maxOutDegree) ∧
        ∀ k₀ : ℕ, ∀ u v : V, G_nom.Adj u v → ∃ t < l, (G (k₀ + t)).Adj u v := by rfl

/-- Every dynamic digraph sequence satisfying `DynamicWindowAssumption G G_nom l tseq` satisfies
uniform `(2 * l)`-step window connectivity `UniformWindowConnectivity G G_nom (2 * l)` from every
starting time step `k₀ : ℕ`. -/
theorem DynamicWindowAssumption.uniformWindowConnectivity_two_mul [Fintype V]
    {G : ℕ → Digraph V} {G_nom : Digraph V} {l : ℕ} {tseq : ℕ → ℕ}
    (hA : DynamicWindowAssumption G G_nom l tseq) :
    UniformWindowConnectivity G G_nom (2 * l) := by
  have hl : 0 < l := hA.pos_of_assumption
  rw [uniformWindowConnectivity_iff]
  refine ⟨by omega, hA.2.1, maxOutDegree_le_of_dynamicWindowAssumption hA, ?_⟩
  intro k₀ u v hadj
  obtain ⟨m, hm1, hm2⟩ := exists_window_mem_of_dynamicWindowAssumption hA k₀
  obtain ⟨s, hsl, _, hGs⟩ := exists_offset_adj_of_dynamicWindowAssumption hA (m + 1) hadj
  have hm_lt : tseq m < tseq (m + 1) := (hA.2.2 m).1
  have hm_le : tseq (m + 1) - tseq m ≤ l := (hA.2.2 m).2.1
  refine ⟨tseq (m + 1) + s - k₀, by omega, ?_⟩
  have hEq : k₀ + (tseq (m + 1) + s - k₀) = tseq (m + 1) + s := by omega
  rwa [hEq]

/-- The union digraph $\bigcup_{\theta \in \Theta} \mathcal{G}_{d_\theta}$ of an indexed family of
digraphs `G_fam : Θ → Digraph V`. -/
def ensembleUnionDigraph {Θ : Type*} (G_fam : Θ → Digraph V) : Digraph V where
  Adj u v := ∃ θ : Θ, (G_fam θ).Adj u v

/-- Definitional unfolding of `ensembleUnionDigraph`. -/
lemma ensembleUnionDigraph_def {Θ : Type*} (G_fam : Θ → Digraph V) :
    ensembleUnionDigraph G_fam = ⟨fun u v ↦ ∃ θ : Θ, (G_fam θ).Adj u v⟩ := by rfl

@[simp, grind =] theorem ensembleUnionDigraph_adj {Θ : Type*} (G_fam : Θ → Digraph V)
    (u v : V) :
    (ensembleUnionDigraph G_fam).Adj u v ↔ ∃ θ : Θ, (G_fam θ).Adj u v := by rfl

private theorem tseq_strictMono_of_dynamicWindowAssumption {G : ℕ → Digraph V}
    {G_nom : Digraph V} {l : ℕ} {tseq : ℕ → ℕ}
    (hA : DynamicWindowAssumption G G_nom l tseq) : StrictMono tseq :=
  strictMono_nat_of_lt_succ fun m ↦ (hA.2.2 m).1

private theorem tseq_add_le_of_dynamicWindowAssumption {G : ℕ → Digraph V}
    {G_nom : Digraph V} {l : ℕ} {tseq : ℕ → ℕ}
    (hA : DynamicWindowAssumption G G_nom l tseq) (m₀ r : ℕ) :
    tseq (m₀ + r) ≤ tseq m₀ + l * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc m₀ r 1]
    have hstep : tseq (m₀ + r + 1) - tseq (m₀ + r) ≤ l := (hA.2.2 (m₀ + r)).2.1
    have hlt : tseq (m₀ + r) < tseq (m₀ + r + 1) := (hA.2.2 (m₀ + r)).1
    have hmul : l * (r + 1) = l * r + l := by ring
    omega

variable [Fintype V]

/-- Dynamic single-token arrival probability lower bound over $n - 1$ consecutive $l$-step windows:
if `G_nom` is strongly connected, `(G k).maxOutDegree ≤ G_nom.maxOutDegree` for all `k`, and each
block `[k₀ + r * l, k₀ + (r + 1) * l)` for `r < Fintype.card V - 1` contains every edge of `G_nom`,
then a token starting at node `j` at time `k₀` is at node `i` at time
`k₀ + l * (Fintype.card V - 1)` with probability at least
$(1 + \mathcal{D}_{\max}^+)^{-l (n - 1)}$. -/
theorem dynTokenProb_window_ge {G : ℕ → Digraph V} {G_nom : Digraph V} {l : ℕ} (hl : 0 < l)
    (hSC : G_nom.IsStronglyConnected) (hdeg : ∀ k : ℕ, (G k).maxOutDegree ≤ G_nom.maxOutDegree)
    (k₀ : ℕ)
    (hwin : ∀ r < Fintype.card V - 1, ∀ u v : V, G_nom.Adj u v →
      ∃ t < l, (G (k₀ + r * l + t)).Adj u v)
    (j i : V) :
    ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) ≤
      matrixSeqProd (dynTransitionMatrix G) k₀ (l * (Fintype.card V - 1)) i j := by
  classical
  obtain ⟨w, hw0, hwn, hstep⟩ := exists_reflAdj_walk_card_sub_one hSC j i
  let sw : ℕ → ℕ := fun r ↦
    if h : r < Fintype.card V - 1 ∧ G_nom.Adj (w r) (w (r + 1)) then
      (hwin r h.1 (w r) (w (r + 1)) h.2).choose
    else 0
  have hsw_lt : ∀ r : ℕ, sw r < l := by
    intro r; dsimp only [sw]; split_ifs with h
    · exact (hwin r h.1 (w r) (w (r + 1)) h.2).choose_spec.1
    · exact hl
  have hsw_adj : ∀ r < Fintype.card V - 1,
      w (r + 1) = w r ∨ (G (k₀ + r * l + sw r)).Adj (w r) (w (r + 1)) := by
    intro r hr
    rcases hstep r hr with hEq | hadj
    · exact .inl hEq
    · right
      have h : r < Fintype.card V - 1 ∧ G_nom.Adj (w r) (w (r + 1)) := ⟨hr, hadj⟩
      have hsw_eq : sw r = (hwin r h.1 (w r) (w (r + 1)) h.2).choose := by
        dsimp only [sw]
        split
        · rfl
        · next hnot => exact (hnot h).elim
      rw [hsw_eq]
      exact (hwin r h.1 (w r) (w (r + 1)) h.2).choose_spec.2
  let W : ℕ → V := fun s ↦ if s % l ≤ sw (s / l) then w (s / l) else w (s / l + 1)
  have hW_block : ∀ (r t : ℕ), t ≤ l →
      W (r * l + t) = if t ≤ sw r then w r else w (r + 1) := by
    intro r t ht
    rcases lt_or_eq_of_le ht with htl | hEq
    · have hdiv : (r * l + t) / l = r := by
        rw [mul_comm, Nat.mul_add_div hl, Nat.div_eq_zero_iff.mpr (.inr htl), add_zero]
      have hmod : (r * l + t) % l = t := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt htl, Nat.mod_eq_of_lt htl]
      dsimp only [W]; rw [hdiv, hmod]
    · rw [hEq]
      have hmul : r * l + l = (r + 1) * l := by ring
      have hdiv : ((r + 1) * l) / l = r + 1 := Nat.mul_div_cancel _ hl
      have hmod : ((r + 1) * l) % l = 0 := Nat.mul_mod_left (r + 1) l
      have hnot : ¬ (l ≤ sw r) := not_le_of_gt (hsw_lt r)
      dsimp only [W]; rw [hmul, hdiv, hmod]; simp [hnot]
  have hW0 : W 0 = j := by
    have := hW_block 0 0 (Nat.zero_le l); simpa [hw0] using this
  have hWK : W (l * (Fintype.card V - 1)) = i := by
    have hmul : l * (Fintype.card V - 1) = (Fintype.card V - 1) * l + 0 := by ring
    rw [hmul, hW_block (Fintype.card V - 1) 0 (Nat.zero_le l)]; simp [hwn]
  rw [← hW0, ← hWK]
  refine pow_le_matrixSeqProd_of_walk (fun k ↦ dynTransitionMatrix_nonneg G k) (by positivity)
    k₀ (l * (Fintype.card V - 1)) W fun s hs ↦ ?_
  let r := s / l
  let t := s % l
  have htl : t < l := Nat.mod_lt s hl
  have hs_eq : r * l + t = s := by dsimp only [r, t]; rw [mul_comm, Nat.div_add_mod]
  have hr : r < Fintype.card V - 1 := by
    by_contra hge
    push Not at hge
    have : l * (Fintype.card V - 1) ≤ s := by
      calc l * (Fintype.card V - 1)
        _ = (Fintype.card V - 1) * l := mul_comm _ _
        _ ≤ r * l := Nat.mul_le_mul_right l hge
        _ ≤ r * l + t := Nat.le_add_right _ _
        _ = s := hs_eq
    omega
  have hWs : W s = if t ≤ sw r then w r else w (r + 1) := by
    rw [← hs_eq, hW_block r t (le_of_lt htl)]
  have hWs1 : W (s + 1) = if t + 1 ≤ sw r then w r else w (r + 1) := by
    have hs1 : s + 1 = r * l + (t + 1) := by omega
    rw [hs1, hW_block r (t + 1) (Nat.succ_le_of_lt htl)]
  have hstepW : W (s + 1) = W s ∨ (G (k₀ + s)).Adj (W s) (W (s + 1)) := by
    rw [hWs, hWs1]
    rcases lt_trichotomy t (sw r) with hlt | hEq | hgt
    · have h1 : t ≤ sw r := le_of_lt hlt
      have h2 : t + 1 ≤ sw r := Nat.succ_le_of_lt hlt
      simp [h1, h2]
    · have h1 : t ≤ sw r := le_of_eq hEq
      have h2 : ¬ (t + 1 ≤ sw r) := by omega
      simp only [h1, h2, ↓reduceIte]
      have htime : k₀ + s = k₀ + r * l + sw r := by omega
      rw [htime]; exact hsw_adj r hr
    · have h1 : ¬ (t ≤ sw r) := by omega
      have h2 : ¬ (t + 1 ≤ sw r) := by omega
      simp [h1, h2]
  have hle1 :
      (1 + (G_nom.maxOutDegree : ℝ))⁻¹ ≤ (1 + ((G (k₀ + s)).maxOutDegree : ℝ))⁻¹ := by
    have hdeg_s : ((G (k₀ + s)).maxOutDegree : ℝ) ≤ (G_nom.maxOutDegree : ℝ) := by
      exact_mod_cast hdeg (k₀ + s)
    exact inv_anti₀ (by positivity) (by linarith)
  exact hle1.trans (inv_one_add_maxOutDegree_le_transitionMatrix hstepW)

/-- Combined strict positivity and dynamic single-token arrival lower bound over $l (n - 1)$
steps. -/
theorem dynTokenProb_window_pos {G : ℕ → Digraph V} {G_nom : Digraph V} {l : ℕ} (hl : 0 < l)
    (hSC : G_nom.IsStronglyConnected) (hdeg : ∀ k : ℕ, (G k).maxOutDegree ≤ G_nom.maxOutDegree)
    (k₀ : ℕ)
    (hwin : ∀ r < Fintype.card V - 1, ∀ u v : V, G_nom.Adj u v →
      ∃ t < l, (G (k₀ + r * l + t)).Adj u v)
    (j i : V) :
    0 < ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) ∧
      ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) ≤
        matrixSeqProd (dynTransitionMatrix G) k₀ (l * (Fintype.card V - 1)) i j :=
  ⟨by positivity, dynTokenProb_window_ge hl hSC hdeg k₀ hwin j i⟩

/-- Complementary dynamic single-token non-arrival upper bound over $l (n - 1)$ steps:
$1 - P_{DT^{\mathrm{out}}}^{l(n-1)} \le 1 - (1 + \mathcal{D}_{\max}^+)^{-l(n-1)}$. -/
theorem one_sub_dynTokenProb_window_le {G : ℕ → Digraph V} {G_nom : Digraph V} {l : ℕ}
    (hl : 0 < l) (hSC : G_nom.IsStronglyConnected)
    (hdeg : ∀ k : ℕ, (G k).maxOutDegree ≤ G_nom.maxOutDegree) (k₀ : ℕ)
    (hwin : ∀ r < Fintype.card V - 1, ∀ u v : V, G_nom.Adj u v →
      ∃ t < l, (G (k₀ + r * l + t)).Adj u v)
    (j i : V) :
    1 - matrixSeqProd (dynTransitionMatrix G) k₀ (l * (Fintype.card V - 1)) i j ≤
      1 - ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) :=
  sub_le_sub_left (dynTokenProb_window_ge hl hSC hdeg k₀ hwin j i) 1

/-- Specialization of `dynTokenProb_window_ge` to `UniformWindowConnectivity G G_nom l` at any
starting time `k₀ : ℕ`. -/
theorem dynTokenProb_of_uniformWindowConnectivity {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} (hU : UniformWindowConnectivity G G_nom l) (k₀ : ℕ) (j i : V) :
    ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) ≤
      matrixSeqProd (dynTransitionMatrix G) k₀ (l * (Fintype.card V - 1)) i j :=
  dynTokenProb_window_ge hU.1 hU.2.1 hU.2.2.1 k₀
    (fun r _ u v hadj ↦ hU.2.2.2 (k₀ + r * l) u v hadj) j i

/-- Specialization of `dynTokenProb_window_ge` to a periodic `DynamicWindowAssumption` at any
window-aligned starting time `m₀ * l`. -/
theorem dynTokenProb_of_periodic_dynamicWindowAssumption {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} (hl : 0 < l) (hA : DynamicWindowAssumption G G_nom l (fun m ↦ m * l))
    (m₀ : ℕ) (j i : V) :
    ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) ≤
      matrixSeqProd (dynTransitionMatrix G) (m₀ * l) (l * (Fintype.card V - 1)) i j := by
  refine dynTokenProb_window_ge hl hA.2.1 (maxOutDegree_le_of_dynamicWindowAssumption hA) (m₀ * l)
    (fun r _ u v hadj ↦ ?_) j i
  have hmul : m₀ * l + r * l = (m₀ + r) * l := by ring
  rw [hmul]
  exact exists_block_adj_of_periodic_dynamicWindowAssumption hA (m₀ + r) hadj

/-- General non-periodic dynamic single-token arrival probability lower bound under
`DynamicWindowAssumption G G_nom l tseq`: starting from any window boundary `tseq m₀`, after
`l * (Fintype.card V - 1)` steps a token initially at node `j` is at node `i` with probability at
least $(1 + \mathcal{D}_{\max}^+)^{-l (n - 1)}$. -/
theorem dynTokenProb_of_dynamicWindowAssumption {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} {tseq : ℕ → ℕ} (hA : DynamicWindowAssumption G G_nom l tseq) (m₀ : ℕ) (j i : V) :
    ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) ≤
      matrixSeqProd (dynTransitionMatrix G) (tseq m₀) (l * (Fintype.card V - 1)) i j := by
  classical
  let N := Fintype.card V - 1
  obtain ⟨w, hw0, hwN, hstep⟩ := exists_reflAdj_walk_card_sub_one hA.2.1 j i
  have htseq_mono : StrictMono tseq := tseq_strictMono_of_dynamicWindowAssumption hA
  let act : ℕ → ℕ := fun r ↦
    if h : r < N ∧ G_nom.Adj (w r) (w (r + 1)) then
      tseq (m₀ + r) + (exists_offset_adj_of_dynamicWindowAssumption hA (m₀ + r) h.2).choose
    else tseq (m₀ + r)
  have hact_ge : ∀ r : ℕ, tseq (m₀ + r) ≤ act r := by
    intro r; dsimp only [act]; split_ifs
    · exact Nat.le_add_right _ _
    · exact le_rfl
  have hact_lt_next : ∀ r : ℕ, act r < tseq (m₀ + r + 1) := by
    intro r; dsimp only [act]; split_ifs with h
    · exact (exists_offset_adj_of_dynamicWindowAssumption hA (m₀ + r) h.2).choose_spec.2.1
    · exact (hA.2.2 (m₀ + r)).1
  have hact_strict : StrictMono act :=
    strictMono_nat_of_lt_succ fun r ↦ by
      have h1 := hact_lt_next r
      have h2 := hact_ge (r + 1)
      rw [← Nat.add_assoc m₀ r 1] at h2
      exact lt_of_lt_of_le h1 h2
  have hact_adj : ∀ r < N, w (r + 1) = w r ∨ (G (act r)).Adj (w r) (w (r + 1)) := by
    intro r hr
    rcases hstep r hr with hEq | hadj
    · exact .inl hEq
    · right
      have h : r < N ∧ G_nom.Adj (w r) (w (r + 1)) := ⟨hr, hadj⟩
      have hact_eq :
          act r =
            tseq (m₀ + r) +
              (exists_offset_adj_of_dynamicWindowAssumption hA (m₀ + r) h.2).choose := by
        dsimp only [act]
        split
        · rfl
        · next hnot => exact (hnot h).elim
      rw [hact_eq]
      exact (exists_offset_adj_of_dynamicWindowAssumption hA (m₀ + r) h.2).choose_spec.2.2
  let S : ℕ → Finset ℕ := fun k ↦ (Finset.range N).filter (fun r ↦ act r < k)
  let stage : ℕ → ℕ := fun k ↦ (S k).card
  have hS_start : S (tseq m₀) = ∅ := by
    ext r
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro _
    have h1 : tseq m₀ ≤ tseq (m₀ + r) := htseq_mono.monotone (Nat.le_add_right m₀ r)
    have h2 : tseq (m₀ + r) ≤ act r := hact_ge r
    omega
  have hS_end : S (tseq m₀ + l * N) = Finset.range N := by
    ext r
    simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hr
    have h1 : act r < tseq (m₀ + r + 1) := hact_lt_next r
    have h2 : tseq (m₀ + r + 1) ≤ tseq (m₀ + N) := htseq_mono.monotone (by omega)
    have h3 : tseq (m₀ + N) ≤ tseq m₀ + l * N := tseq_add_le_of_dynamicWindowAssumption hA m₀ N
    omega
  have hstage_step : ∀ k : ℕ,
      w (stage (k + 1)) = w (stage k) ∨ (G k).Adj (w (stage k)) (w (stage (k + 1))) := by
    intro k
    by_cases hex : ∃ r < N, act r = k
    · obtain ⟨r₀, hr₀, hk_eq⟩ := hex
      have hSk : S k = Finset.range r₀ := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_range, ← hk_eq, hact_strict.lt_iff_lt]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans h hr₀, h⟩⟩
      have hSk1 : S (k + 1) = Finset.range (r₀ + 1) := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_range, ← hk_eq, Nat.lt_succ_iff,
          hact_strict.le_iff_le]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h hr₀, h⟩⟩
      have hst0 : stage k = r₀ := by simp [stage, hSk]
      have hst1 : stage (k + 1) = r₀ + 1 := by simp [stage, hSk1]
      rw [hst0, hst1, ← hk_eq]
      exact hact_adj r₀ hr₀
    · have hSame : S (k + 1) = S k := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨hr, hlt⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hlt⟩ ↦ ⟨hr, Nat.lt_succ_of_lt hlt⟩⟩
        have hne : act r ≠ k := fun hEq ↦ hex ⟨r, hr, hEq⟩
        omega
      left
      simp [stage, hSame]
  let W : ℕ → V := fun s ↦ w (stage (tseq m₀ + s))
  have hW0 : W 0 = j := by
    dsimp only [W, stage]; rw [Nat.add_zero, hS_start, Finset.card_empty, hw0]
  have hWN : W (l * N) = i := by
    dsimp only [W, stage]; rw [hS_end, Finset.card_range, hwN]
  change ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * N) ≤
    matrixSeqProd (dynTransitionMatrix G) (tseq m₀) (l * N) i j
  rw [← hW0, ← hWN]
  refine pow_le_matrixSeqProd_of_walk (fun k ↦ dynTransitionMatrix_nonneg G k) (by positivity)
    (tseq m₀) (l * N) W fun s _ ↦ ?_
  have hWs : W (s + 1) = W s ∨ (G (tseq m₀ + s)).Adj (W s) (W (s + 1)) := by
    dsimp only [W]
    rw [← Nat.add_assoc]
    exact hstage_step (tseq m₀ + s)
  have hle1 :
      (1 + (G_nom.maxOutDegree : ℝ))⁻¹ ≤ (1 + ((G (tseq m₀ + s)).maxOutDegree : ℝ))⁻¹ := by
    have hdeg_s : ((G (tseq m₀ + s)).maxOutDegree : ℝ) ≤ (G_nom.maxOutDegree : ℝ) := by
      exact_mod_cast maxOutDegree_le_of_dynamicWindowAssumption hA (tseq m₀ + s)
    exact inv_anti₀ (by positivity) (by linarith)
  exact hle1.trans (inv_one_add_maxOutDegree_le_transitionMatrix hWs)

/-- Dynamic single-token arrival probability lower bound from time `0` under any
`DynamicWindowAssumption G G_nom l tseq`. -/
theorem dynTokenProb_zero_of_dynamicWindowAssumption {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} {tseq : ℕ → ℕ} (hA : DynamicWindowAssumption G G_nom l tseq) (j i : V) :
    ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) ≤
      matrixSeqProd (dynTransitionMatrix G) 0 (l * (Fintype.card V - 1)) i j := by
  simpa only [hA.1] using dynTokenProb_of_dynamicWindowAssumption hA 0 j i

/-- Combined strict positivity and dynamic single-token arrival lower bound from any window
boundary `tseq m₀` under `DynamicWindowAssumption G G_nom l tseq`. -/
theorem dynTokenProb_pos_of_dynamicWindowAssumption {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} {tseq : ℕ → ℕ} (hA : DynamicWindowAssumption G G_nom l tseq) (m₀ : ℕ) (j i : V) :
    0 < ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) ∧
      ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) ≤
        matrixSeqProd (dynTransitionMatrix G) (tseq m₀) (l * (Fintype.card V - 1)) i j :=
  ⟨by positivity, dynTokenProb_of_dynamicWindowAssumption hA m₀ j i⟩

/-- Complementary dynamic single-token non-arrival upper bound from any window boundary `tseq m₀`
under `DynamicWindowAssumption G G_nom l tseq`. -/
theorem one_sub_dynTokenProb_of_dynamicWindowAssumption {G : ℕ → Digraph V} {G_nom : Digraph V}
    {l : ℕ} {tseq : ℕ → ℕ} (hA : DynamicWindowAssumption G G_nom l tseq) (m₀ : ℕ) (j i : V) :
    1 - matrixSeqProd (dynTransitionMatrix G) (tseq m₀) (l * (Fintype.card V - 1)) i j ≤
      1 - ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ (l * (Fintype.card V - 1)) :=
  sub_le_sub_left (dynTokenProb_of_dynamicWindowAssumption hA m₀ j i) 1

/-! ### Random i.i.d. Digraph Ensembles -/

variable {Θ : Type*}

/-- The expected one-step transition matrix $\mathbb{E}[\mathcal{B}[k]] = \sum_{\theta \in \Theta}
p_\theta \mathcal{B}_\theta$ under i.i.d. random topology selection with probabilities `p_θ`. -/
noncomputable def expectedTransitionMatrix [Fintype Θ] (G_fam : Θ → Digraph V)
    (p_θ : Θ → ℝ) : Matrix V V ℝ :=
  fun l j ↦ ∑ θ : Θ, p_θ θ * transitionMatrix (G_fam θ) l j

/-- Definitional unfolding of `expectedTransitionMatrix`. -/
lemma expectedTransitionMatrix_def [Fintype Θ] (G_fam : Θ → Digraph V) (p_θ : Θ → ℝ) :
    expectedTransitionMatrix G_fam p_θ =
      fun l j ↦ ∑ θ : Θ, p_θ θ * transitionMatrix (G_fam θ) l j := by rfl

@[simp, grind =] theorem expectedTransitionMatrix_apply [Fintype Θ] (G_fam : Θ → Digraph V)
    (p_θ : Θ → ℝ) (l j : V) :
    expectedTransitionMatrix G_fam p_θ l j =
      ∑ θ : Θ, p_θ θ * transitionMatrix (G_fam θ) l j := by rfl

/-- Non-negativity of `expectedTransitionMatrix` when `p_θ` is non-negative. -/
theorem expectedTransitionMatrix_nonneg [Fintype Θ] (G_fam : Θ → Digraph V) {p_θ : Θ → ℝ}
    (hp : ∀ θ : Θ, 0 ≤ p_θ θ) (l j : V) :
    0 ≤ expectedTransitionMatrix G_fam p_θ l j :=
  Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hp θ) (transitionMatrix_nonneg (G_fam θ) l j)

/-- Column-stochasticity of `expectedTransitionMatrix` when each `G_fam θ` is loopless and
`∑ θ, p_θ θ = 1`. -/
theorem sum_expectedTransitionMatrix_col [Fintype Θ] {G_fam : Θ → Digraph V}
    (hG : ∀ θ : Θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp : ∑ θ : Θ, p_θ θ = 1) (j : V) :
    ∑ l : V, expectedTransitionMatrix G_fam p_θ l j = 1 := by
  simp_rw [expectedTransitionMatrix_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ θ : Θ, (∑ l : V, p_θ θ * transitionMatrix (G_fam θ) l j) = p_θ θ := fun θ ↦ by
    rw [← Finset.mul_sum, sum_transitionMatrix_col (hG θ) j, mul_one]
  simp_rw [hinner, hp]

/-- Minimum topology selection probability $p_{\theta_{\min}} = \min_{\theta \in \Theta} p_\theta$
of a finite nonempty ensemble. -/
noncomputable def minEnsembleProb [Fintype Θ] [Nonempty Θ] (p_θ : Θ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty p_θ

/-- Definitional unfolding of `minEnsembleProb`. -/
lemma minEnsembleProb_def [Fintype Θ] [Nonempty Θ] (p_θ : Θ → ℝ) :
    minEnsembleProb p_θ = Finset.univ.inf' Finset.univ_nonempty p_θ := by rfl

/-- For every `θ : Θ`, `minEnsembleProb p_θ ≤ p_θ θ`. -/
theorem minEnsembleProb_le [Fintype Θ] [Nonempty Θ] (p_θ : Θ → ℝ) (θ : Θ) :
    minEnsembleProb p_θ ≤ p_θ θ :=
  Finset.inf'_le p_θ (Finset.mem_univ θ)

/-- Strict positivity of `minEnsembleProb p_θ` when every `p_θ θ` is strictly positive. -/
theorem minEnsembleProb_pos [Fintype Θ] [Nonempty Θ] {p_θ : Θ → ℝ}
    (hp : ∀ θ : Θ, 0 < p_θ θ) :
    0 < minEnsembleProb p_θ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun θ _ ↦ hp θ

/-- Maximum out-degree across an ensemble of digraphs `G_fam : Θ → Digraph V`. -/
noncomputable def maxEnsembleOutDegree [Fintype Θ] (G_fam : Θ → Digraph V) : ℕ :=
  Finset.univ.sup (fun θ ↦ (G_fam θ).maxOutDegree)

/-- Definitional unfolding of `maxEnsembleOutDegree`. -/
lemma maxEnsembleOutDegree_def [Fintype Θ] (G_fam : Θ → Digraph V) :
    maxEnsembleOutDegree G_fam = Finset.univ.sup (fun θ ↦ (G_fam θ).maxOutDegree) := by rfl

/-- For every `θ : Θ`, `(G_fam θ).maxOutDegree ≤ maxEnsembleOutDegree G_fam`. -/
theorem maxOutDegree_le_maxEnsembleOutDegree [Fintype Θ] (G_fam : Θ → Digraph V) (θ : Θ) :
    (G_fam θ).maxOutDegree ≤ maxEnsembleOutDegree G_fam :=
  Finset.le_sup (f := fun θ ↦ (G_fam θ).maxOutDegree) (Finset.mem_univ θ)

/-- Every active transition in the reflexive closure of `ensembleUnionDigraph G_fam` has expected
one-step transition probability at least $p_{\theta_{\min}} (1 + \mathcal{D}_{\max}^+)^{-1}$. -/
theorem minEnsembleProb_mul_inv_le_expectedTransitionMatrix [Fintype Θ] [Nonempty Θ]
    (G_fam : Θ → Digraph V) {p_θ : Θ → ℝ} (hp : ∀ θ : Θ, 0 ≤ p_θ θ) {l j : V}
    (h : l = j ∨ (ensembleUnionDigraph G_fam).Adj j l) :
    minEnsembleProb p_θ * (1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹ ≤
      expectedTransitionMatrix G_fam p_θ l j := by
  have hex : ∃ θ : Θ, l = j ∨ (G_fam θ).Adj j l := by
    rcases h with rfl | ⟨θ, hθ⟩
    · exact ⟨Classical.arbitrary Θ, .inl rfl⟩
    · exact ⟨θ, .inr hθ⟩
  obtain ⟨θ₀, hθ₀⟩ := hex
  have hdeg : ((G_fam θ₀).maxOutDegree : ℝ) ≤ (maxEnsembleOutDegree G_fam : ℝ) := by
    exact_mod_cast maxOutDegree_le_maxEnsembleOutDegree G_fam θ₀
  have hinv : (1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹ ≤ transitionMatrix (G_fam θ₀) l j :=
    (inv_anti₀ (by positivity) (by linarith)).trans
      (inv_one_add_maxOutDegree_le_transitionMatrix hθ₀)
  have hterm :
      minEnsembleProb p_θ * (1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹ ≤
        p_θ θ₀ * transitionMatrix (G_fam θ₀) l j :=
    mul_le_mul (minEnsembleProb_le p_θ θ₀) hinv (by positivity) (hp θ₀)
  refine hterm.trans ?_
  rw [expectedTransitionMatrix_apply]
  exact Finset.single_le_sum
    (fun θ _ ↦ mul_nonneg (hp θ) (transitionMatrix_nonneg (G_fam θ) l j))
    (Finset.mem_univ θ₀)

/-- Single-token arrival lower bound for i.i.d. random-topology walks: when
`ensembleUnionDigraph G_fam` is strongly connected and `∀ θ, 0 < p_θ θ`, after `n - 1` steps the
expected transition matrix power satisfies
$[p_{\theta_{\min}}^{-1} (1 + \mathcal{D}_{\max}^+)]^{-(n - 1)} \le
(\mathbb{E}[\mathcal{B}[k]]^{n - 1})_{ij}$ and is strictly positive. -/
theorem remark6_expectedTransitionMatrix_pow_ge [DecidableEq V] [Fintype Θ] [Nonempty Θ]
    {G_fam : Θ → Digraph V} (hSC : (ensembleUnionDigraph G_fam).IsStronglyConnected)
    {p_θ : Θ → ℝ} (hp : ∀ θ : Θ, 0 < p_θ θ) (j i : V) :
    0 < (((minEnsembleProb p_θ)⁻¹ * (1 + (maxEnsembleOutDegree G_fam : ℝ)))⁻¹) ^
        (Fintype.card V - 1) ∧
      (((minEnsembleProb p_θ)⁻¹ * (1 + (maxEnsembleOutDegree G_fam : ℝ)))⁻¹) ^
          (Fintype.card V - 1) ≤
        ((expectedTransitionMatrix G_fam p_θ) ^ (Fintype.card V - 1)) i j := by
  have hp_nonneg : ∀ θ : Θ, 0 ≤ p_θ θ := fun θ ↦ le_of_lt (hp θ)
  have hmin_pos : 0 < minEnsembleProb p_θ := minEnsembleProb_pos hp
  have hbase_eq :
      ((minEnsembleProb p_θ)⁻¹ * (1 + (maxEnsembleOutDegree G_fam : ℝ)))⁻¹ =
        minEnsembleProb p_θ * (1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹ := by
    rw [mul_inv, inv_inv]
  refine ⟨by positivity, ?_⟩
  rw [hbase_eq]
  obtain ⟨w, hw0, hwn, hstep⟩ := exists_reflAdj_walk_card_sub_one hSC j i
  rw [← hw0, ← hwn]
  refine pow_le_matrix_pow_of_walk (expectedTransitionMatrix_nonneg G_fam hp_nonneg)
    (by positivity) (Fintype.card V - 1) w fun t ht ↦ ?_
  exact minEnsembleProb_mul_inv_le_expectedTransitionMatrix G_fam hp_nonneg (hstep t ht)

end DynamicConnectivity

/-- Concrete 3-topology ensemble on `Fin 2` satisfying looplessness, strong connectivity of the
union digraph, strict positivity, and normalization of selection probabilities, on which the
uninverted quantity `((minEnsembleProb p_θ * (1 + maxEnsembleOutDegree G_fam))⁻¹) ^ (n - 1)`
equals `3 / 2` and strictly exceeds the transition probability
`((expectedTransitionMatrix G_fam p_θ) ^ (n - 1)) 1 0 ≤ 1`. -/
theorem errata_remark6_uninverted_prob_counterexample :
    2 ≤ Fintype.card (Fin 2) ∧
      ∃ (G_fam : Fin 3 → Digraph (Fin 2)) (p_θ : Fin 3 → ℝ),
        (∀ θ : Fin 3, (G_fam θ).IsLoopless) ∧
          (ensembleUnionDigraph G_fam).IsStronglyConnected ∧
          (∀ θ : Fin 3, 0 < p_θ θ) ∧
          (∑ θ : Fin 3, p_θ θ = 1) ∧
          ((expectedTransitionMatrix G_fam p_θ) ^ (Fintype.card (Fin 2) - 1)) 1 0 <
            ((minEnsembleProb p_θ * (1 + (maxEnsembleOutDegree G_fam : ℝ)))⁻¹) ^
              (Fintype.card (Fin 2) - 1) := by
  classical
  refine ⟨by decide, ?_⟩
  let G_fam : Fin 3 → Digraph (Fin 2) := fun θ ↦
    if θ = 1 then ⟨fun u v ↦ u = 1 ∧ v = 0⟩ else ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  let p_θ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hLoopless : ∀ θ : Fin 3, (G_fam θ).IsLoopless := by
    intro θ
    rw [Digraph.isLoopless_iff]
    intro v
    dsimp only [G_fam]
    split_ifs <;> rintro ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by decide)
  have hSC : (ensembleUnionDigraph G_fam).IsStronglyConnected := by
    rw [Digraph.isStronglyConnected_def]
    intro u v
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ => exact Relation.ReflTransGen.refl
    | ⟨0, _⟩, ⟨1, _⟩ => exact Relation.ReflTransGen.single ⟨0, by simp [G_fam]⟩
    | ⟨1, _⟩, ⟨0, _⟩ => exact Relation.ReflTransGen.single ⟨1, by simp [G_fam]⟩
    | ⟨1, _⟩, ⟨1, _⟩ => exact Relation.ReflTransGen.refl
    | ⟨_ + 2, hu⟩, _ => nomatch hu
    | _, ⟨_ + 2, hv⟩ => nomatch hv
  have hp_pos : ∀ θ : Fin 3, 0 < p_θ θ := fun _ ↦ by dsimp only [p_θ]; norm_num
  have hp_sum : ∑ θ : Fin 3, p_θ θ = 1 := by
    simp only [p_θ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨G_fam, p_θ, hLoopless, hSC, hp_pos, hp_sum, ?_⟩
  have hdeg : maxEnsembleOutDegree G_fam ≤ 1 := by
    rw [maxEnsembleOutDegree_def]
    refine Finset.sup_le fun θ _ ↦ Digraph.maxOutDegree_le_iff.mpr fun u ↦ ?_
    rw [(G_fam θ).outDegree_eq_card_filter u]
    have hsub : Finset.univ.filter ((G_fam θ).Adj u) ⊆ Finset.univ.erase u := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
      exact ⟨((hLoopless θ).ne_of_adj hv).symm, trivial⟩
    have hcard : (Finset.univ.erase u).card = 1 := by simp
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
  have hmin : minEnsembleProb p_θ = 1 / 3 := by
    rw [minEnsembleProb_def]
    exact le_antisymm (Finset.inf'_le p_θ (Finset.mem_univ 0))
      ((Finset.le_inf'_iff Finset.univ_nonempty p_θ).mpr fun _ _ ↦ le_rfl)
  have hcard2 : Fintype.card (Fin 2) - 1 = 1 := by decide
  rw [hcard2, pow_one, pow_one]
  have hlhs : expectedTransitionMatrix G_fam p_θ 1 0 ≤ 1 := by
    rw [← sum_expectedTransitionMatrix_col hLoopless hp_sum 0]
    exact Finset.single_le_sum
      (fun l _ ↦ expectedTransitionMatrix_nonneg G_fam (fun θ ↦ le_of_lt (hp_pos θ)) l 0)
      (Finset.mem_univ 1)
  have hdeg_real : (maxEnsembleOutDegree G_fam : ℝ) ≤ 1 := by exact_mod_cast hdeg
  have hrhs : (3 / 2 : ℝ) ≤ (minEnsembleProb p_θ * (1 + (maxEnsembleOutDegree G_fam : ℝ)))⁻¹ := by
    rw [hmin]
    have hle : (1 / 3 : ℝ) * (1 + (maxEnsembleOutDegree G_fam : ℝ)) ≤ 2 / 3 := by linarith
    calc (3 / 2 : ℝ)
      _ = ((2 / 3 : ℝ))⁻¹ := by norm_num
      _ ≤ ((1 / 3 : ℝ) * (1 + (maxEnsembleOutDegree G_fam : ℝ)))⁻¹ :=
        inv_anti₀ (by positivity) hle
  linarith

end Papers.arxiv_2103_05172
