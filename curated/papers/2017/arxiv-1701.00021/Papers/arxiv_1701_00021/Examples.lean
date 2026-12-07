module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mangal Prakash, Saurav Talukdar, Sandeep
   Attree, Vikas Yadav, Murti V. Salapaka, "Distributed Finite-Time Termination of Consensus in the
   Presence of Delays", arXiv:1701.00021 (v1), https://arxiv.org/abs/1701.00021. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1701_00021.ConsensusBounds
public import Papers.arxiv_1701_00021.FiniteTimeTermination
public import Papers.arxiv_1701_00021.MaxMinProtocol

/-!
# Benchmark Network Instances for Delayed Finite-Time Consensus

This module formalizes the two numerical network examples from Section 5.A of Prakash, Talukdar,
Attree, Yadav, and Salapaka (`arXiv:1701.00021v1`), verifying strong connectivity, graph diameter,
horizon reset period $T^* = D(1 + \bar{\tau}) + \bar{\tau}$, double stochasticity and graph
compatibility of the weight matrices, the standing average-consensus assumptions, asymptotic
consensus, exact ratio-consensus limits, finite-time Algorithm 2 termination, and the exact
conserved average-consensus limits and mass denominators.

## Main declarations
- `Papers.arxiv_1701_00021.ring4Graph`, `ring4Weight`, `ring4Delay`, `ring4Init`: 4-node
  directed ring network with self-loops, uniform $1/2$ incoming weights, delays bounded by
  $\bar{\tau} = 2$, and initial values $[50, 70, 150, 30]^\top$.
- `Papers.arxiv_1701_00021.ring4_isStronglyConnected`, `ring4_diam`, `ring4_horizonPeriod`,
  `ring4Weight_mem_doublyStochastic`, `ring4_isAverageConsensusSetup`, `ring4_isConsensusSetup`,
  `ring4_achievesConsensus`, `ring4_achievesAverageConsensus`, `ring4_ratio_limits`,
  `ring4_algorithm_2_terminates`, `ring4_single_not_achievesAverageConsensus`,
  `ring4_negative_init_counterexample`, `ring4_average_value`, `ring4_mass_denom`: metric,
  stochasticity, convergence, finite-time termination, and exact average value $75$ for the 4-node
  ring.
- `Papers.arxiv_1701_00021.net5Graph`, `net5Weight`, `net5Delay`, `net5Init`: 5-node network
  with symmetric doubly stochastic weights, delays bounded by $\bar{\tau} = 3$, and initial
  values $[1000, 0, 200, 100, 700]^\top$.
- `Papers.arxiv_1701_00021.net5_isStronglyConnected`, `net5_diam`, `net5_horizonPeriod`,
  `net5Weight_mem_doublyStochastic`, `net5_isAverageConsensusSetup`, `net5_isConsensusSetup`,
  `net5_achievesConsensus`, `net5_achievesAverageConsensus`, `net5_ratio_limits`,
  `net5_algorithm_2_terminates`, `net5_average_value`, `net5_mass_denom`: metric, stochasticity,
  convergence, finite-time termination, and exact average value $400$ for the 5-node network.

## Source correspondence
- Section 5.A, Figure 1(a) and Figure 1(b) (`arXiv:1701.00021v1`, pp. 7–8).

## Formalization notes
- `ring4_negative_init_counterexample` exhibits the exact 4-node ring parameters with negated
  initial condition `-ring4Init` ($\alpha = -300/7$, $\sigma = 4/7$), showing that the
  Section 4.A / Appendix C two-sided inequality fails on negative-mean inputs even at
  $\rho = 1/100$.
-/

public section

namespace Papers.arxiv_1701_00021

section WalkHelpers

private def walk1 {V : Type*} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    TauCeti.ArrowWalk G.AdjHom u v :=
  (TauCeti.ArrowWalk.nil u).cons ⟨h⟩

private def walk2 {V : Type*} {G : Digraph V} {u v w : V} (h₁ : G.Adj u v) (h₂ : G.Adj v w) :
    TauCeti.ArrowWalk G.AdjHom u w :=
  (walk1 h₁).cons ⟨h₂⟩

private def walk3 {V : Type*} {G : Digraph V} {u v w z : V}
    (h₁ : G.Adj u v) (h₂ : G.Adj v w) (h₃ : G.Adj w z) :
    TauCeti.ArrowWalk G.AdjHom u z :=
  (walk2 h₁ h₂).cons ⟨h₃⟩

end WalkHelpers

section FourNodeRing

/-- Directed 4-node ring network with self-loops, where each node $i \in \{0, 1, 2, 3\}$ receives
information from $i$ and $(i + 1) \bmod 4$. -/
@[expose] def ring4Graph : Digraph (Fin 4) where
  Adj j i :=
    j = i ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)

lemma ring4Graph_def :
    ring4Graph =
      ⟨fun j i ↦ j = i ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)⟩ :=
  rfl

@[simp]
theorem ring4Graph_adj (j i : Fin 4) :
    ring4Graph.Adj j i ↔
      j = i ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) :=
  Iff.rfl

/-- Doubly stochastic weight matrix $P \in \mathbb{R}^{4 \times 4}$ for the 4-node ring network,
assigning weight $1/2$ to every incoming link $(i, j) \in E$ and $0$ otherwise. -/
@[expose] noncomputable def ring4Weight : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if j = i ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then
      (1 / 2 : ℝ)
    else
      0

@[simp]
theorem ring4Weight_apply (i j : Fin 4) :
    ring4Weight i j =
      if j = i ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then
        (1 / 2 : ℝ)
      else
        0 :=
  rfl

/-- Fixed link delay matrix $\tau$ for the 4-node ring network with $\bar{\tau} = 2$:
$\tau_{01} = 1$, $\tau_{12} = 2$, $\tau_{23} = 1$, $\tau_{30} = 2$, and $0$ otherwise. -/
@[expose] def ring4Delay (i j : Fin 4) : ℕ :=
  if i = 0 ∧ j = 1 then 1
  else if i = 1 ∧ j = 2 then 2
  else if i = 2 ∧ j = 3 then 1
  else if i = 3 ∧ j = 0 then 2
  else 0

@[simp]
theorem ring4Delay_apply (i j : Fin 4) :
    ring4Delay i j =
      if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 2 then 2
      else if i = 2 ∧ j = 3 then 1
      else if i = 3 ∧ j = 0 then 2
      else 0 :=
  rfl

/-- Initial node state vector $x(0) = [50, 70, 150, 30]^\top$ for the 4-node ring network. -/
@[expose] def ring4Init : Fin 4 → ℝ
  | 0 => 50
  | 1 => 70
  | 2 => 150
  | 3 => 30

@[simp]
theorem ring4Init_zero : ring4Init 0 = 50 := rfl

@[simp]
theorem ring4Init_one : ring4Init 1 = 70 := rfl

@[simp]
theorem ring4Init_two : ring4Init 2 = 150 := rfl

@[simp]
theorem ring4Init_three : ring4Init 3 = 30 := rfl

private lemma ring4_adj_03 : ring4Graph.Adj 0 3 := by simp

private lemma ring4_adj_32 : ring4Graph.Adj 3 2 := by simp

private lemma ring4_adj_21 : ring4Graph.Adj 2 1 := by simp

private lemma ring4_adj_10 : ring4Graph.Adj 1 0 := by simp

private lemma ring4_exists_walk (u v : Fin 4) :
    ∃ p : TauCeti.ArrowWalk ring4Graph.AdjHom u v, p.length ≤ 3 := by
  fin_cases u <;> fin_cases v
  · exact ⟨TauCeti.ArrowWalk.nil _, by simp⟩
  · exact ⟨walk3 ring4_adj_03 ring4_adj_32 ring4_adj_21, by simp [walk3, walk2, walk1]⟩
  · exact ⟨walk2 ring4_adj_03 ring4_adj_32, by simp [walk2, walk1]⟩
  · exact ⟨walk1 ring4_adj_03, by simp [walk1]⟩
  · exact ⟨walk1 ring4_adj_10, by simp [walk1]⟩
  · exact ⟨TauCeti.ArrowWalk.nil _, by simp⟩
  · exact ⟨walk3 ring4_adj_10 ring4_adj_03 ring4_adj_32, by simp [walk3, walk2, walk1]⟩
  · exact ⟨walk2 ring4_adj_10 ring4_adj_03, by simp [walk2, walk1]⟩
  · exact ⟨walk2 ring4_adj_21 ring4_adj_10, by simp [walk2, walk1]⟩
  · exact ⟨walk1 ring4_adj_21, by simp [walk1]⟩
  · exact ⟨TauCeti.ArrowWalk.nil _, by simp⟩
  · exact ⟨walk3 ring4_adj_21 ring4_adj_10 ring4_adj_03, by simp [walk3, walk2, walk1]⟩
  · exact ⟨walk3 ring4_adj_32 ring4_adj_21 ring4_adj_10, by simp [walk3, walk2, walk1]⟩
  · exact ⟨walk2 ring4_adj_32 ring4_adj_21, by simp [walk2, walk1]⟩
  · exact ⟨walk1 ring4_adj_32, by simp [walk1]⟩
  · exact ⟨TauCeti.ArrowWalk.nil _, by simp⟩

/-- The 4-node directed ring network is strongly connected. -/
theorem ring4_isStronglyConnected : ring4Graph.IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_quiver.mpr fun u v ↦
    let ⟨p, _⟩ := ring4_exists_walk u v
    ⟨p⟩

/-- The directed diameter of the 4-node ring network is $D = 3$. -/
theorem ring4_diam : ring4Graph.diam = 3 := by
  have hsc := ring4_isStronglyConnected
  refine le_antisymm ?_ ?_
  · rw [hsc.diam_le_iff]
    intro u v
    obtain ⟨p, hp⟩ := ring4_exists_walk u v
    exact (hsc.dist_le_length p).trans hp
  · suffices h : 3 ≤ ring4Graph.dist 0 1 from h.trans (hsc.dist_le_diam 0 1)
    by_contra! hlt
    obtain ⟨p, hp⟩ := hsc.dist_le_iff_exists_arrowWalk.mp (Nat.le_of_lt_succ hlt)
    cases p with
    | @cons x _ p₁ e₁ =>
      have hx : x = 1 ∨ x = 2 := by
        have hadj := e₁.down
        fin_cases x <;> simp at hadj <;> simp
      cases p₁ with
      | nil =>
        rcases hx with h0 | h0 <;> exact absurd h0 (by decide)
      | @cons y _ p₂ e₂ =>
        have hy : y = 1 ∨ y = 2 ∨ y = 3 := by
          have hadj := e₂.down
          rcases hx with rfl | rfl <;> fin_cases y <;> simp at hadj <;> simp
        cases p₂ with
        | nil =>
          rcases hy with h0 | h0 | h0 <;> exact absurd h0 (by decide)
        | cons _ _ =>
          simp at hp

/-- With diameter $D = 3$ and delay bound $\bar{\tau} = 2$, the horizon reset period of the
4-node ring network is $T^* = 3(1 + 2) + 2 = 11$. -/
theorem ring4_horizonPeriod : horizonPeriod ring4Graph 2 = 11 := by
  rw [horizonPeriod_def, ring4_diam]

/-- The weight matrix `ring4Weight` of the 4-node ring network is doubly stochastic. -/
theorem ring4Weight_mem_doublyStochastic : ring4Weight ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num

/-- The 4-node ring network satisfies all standing assumptions for average consensus with delay
bound $\bar{\tau} = 2$. -/
theorem ring4_isAverageConsensusSetup :
    IsAverageConsensusSetup ring4Graph ring4Weight ring4Delay 2 := by
  rw [isAverageConsensusSetup_iff]
  refine ⟨ring4_isStronglyConnected, hasSelfLoops_iff.mpr fun i ↦ by fin_cases i <;> simp,
    ring4Weight_mem_doublyStochastic, isCompatibleWeight_iff.mpr fun i j ↦ ?_,
    isBoundedFixedDelay_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp, fun i j ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp

/-- The 4-node ring network satisfies all standing assumptions for delayed consensus with delay
bound $\bar{\tau} = 2$. -/
theorem ring4_isConsensusSetup : IsConsensusSetup ring4Graph ring4Weight ring4Delay 2 :=
  ring4_isAverageConsensusSetup.toConsensusSetup

/-- The linear delayed iteration on the 4-node ring network achieves asymptotic consensus for all
initial states. -/
theorem ring4_achievesConsensus : AchievesConsensus ring4Weight ring4Delay :=
  theorem_2_1 ring4_isConsensusSetup

/-- The ratio consensus protocol on the 4-node ring network achieves exact average consensus for
all initial states. -/
theorem ring4_achievesAverageConsensus :
    AchievesAverageConsensus (ratioConsensusSeq ring4Weight ring4Delay) :=
  theorem_4_1_achievesAverageConsensus ring4_isAverageConsensusSetup.toRatioConsensusSetup

/-- The conserved average consensus value for the 4-node ring network with initial state
$x(0) = [50, 70, 150, 30]^\top$ is $75$. -/
theorem ring4_average_value : (∑ j : Fin 4, ring4Init j) / (Fintype.card (Fin 4) : ℝ) = 75 := by
  simp [Fin.sum_univ_four]
  norm_num

/-- The conserved mass denominator $|V| + \sum_{i, j} \tau_{ij} p_{ij}$ for the 4-node ring
network equals $7$. -/
theorem ring4_mass_denom :
    (Fintype.card (Fin 4) : ℝ) +
      ∑ i : Fin 4, ∑ j : Fin 4, (ring4Delay i j : ℝ) * ring4Weight i j = 7 := by
  simp [Fin.sum_univ_four]
  norm_num

/-- Exact limiting consensus values on the 4-node ring network for `ring4Init`: $x_j(k) \to 300/7$,
$w_j(k) \to 4/7$, and $x_j(k) / w_j(k) \to 75$ for every node $j$. -/
theorem ring4_ratio_limits :
    (∀ j : Fin 4,
      Filter.Tendsto
        (fun k : ℕ ↦ fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit ring4Init) k j)
        Filter.atTop (nhds (300 / 7))) ∧
    (∀ j : Fin 4,
      Filter.Tendsto
        (fun k : ℕ ↦
          fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit (unitInit (Fin 4))) k j)
        Filter.atTop (nhds (4 / 7))) ∧
    (∀ j : Fin 4,
      Filter.Tendsto (fun k : ℕ ↦ ratioConsensusSeq ring4Weight ring4Delay ring4Init k j)
        Filter.atTop (nhds 75)) := by
  have hsetup := ring4_isAverageConsensusSetup
  have hcol : ring4Weight ∈ Matrix.colStochastic ℝ (Fin 4) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      ring4Weight_mem_doublyStochastic).2
  have hsum_x : ∑ i : Fin 4, ring4Init i = 300 := by
    simp [Fin.sum_univ_four]
    norm_num
  obtain ⟨α₀, σ₀, hσ₀, hx_lim, hw_lim, _⟩ := theorem_4_1_doublyStochastic hsetup ring4Init
  set x := fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit ring4Init)
  set w := fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit (unitInit (Fin 4)))
  have hx_mass_eq : ∀ k : ℕ, delayedMass ring4Weight ring4Delay x k = 300 := fun k ↦ by
    simpa [hsum_x] using delayedMass_eq_zero hcol ring4Delay ring4Init k
  have hw_mass_eq : ∀ k : ℕ, delayedMass ring4Weight ring4Delay w k = 4 := fun k ↦ by
    simpa [unitInit_apply] using delayedMass_eq_zero hcol ring4Delay (unitInit (Fin 4)) k
  have hshift_x : ∀ (j : Fin 4) (r : ℕ),
      Filter.Tendsto (fun k : ℕ ↦ x ((k : ℤ) - (r : ℤ)) j) Filter.atTop (nhds α₀) := by
    intro j r
    have hcomp := (hx_lim j).comp (Filter.tendsto_sub_atTop_nat r)
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r] with k hk
    have hcast : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := Nat.cast_sub hk
    simp [Function.comp_apply, hcast]
  have hshift_w : ∀ (j : Fin 4) (r : ℕ),
      Filter.Tendsto (fun k : ℕ ↦ w ((k : ℤ) - (r : ℤ)) j) Filter.atTop (nhds σ₀) := by
    intro j r
    have hcomp := (hw_lim j).comp (Filter.tendsto_sub_atTop_nat r)
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r] with k hk
    have hcast : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := Nat.cast_sub hk
    simp [Function.comp_apply, hcast]
  have hx_tendsto_mass :
      Filter.Tendsto (delayedMass ring4Weight ring4Delay x) Filter.atTop (nhds (7 * α₀)) := by
    have hsum1 : Filter.Tendsto (fun k : ℕ ↦ ∑ i : Fin 4, x (k : ℤ) i)
        Filter.atTop (nhds (4 * α₀)) := by
      have hfour := ((hx_lim 0).add (hx_lim 1)).add ((hx_lim 2).add (hx_lim 3))
      have h4 : α₀ + α₀ + (α₀ + α₀) = 4 * α₀ := by ring
      simpa [Fin.sum_univ_four, h4, add_assoc] using hfour
    have hsum2 : Filter.Tendsto
        (fun k : ℕ ↦ ∑ i : Fin 4, ∑ j : Fin 4, ∑ r ∈ Finset.Ioc 0 (ring4Delay i j),
          ring4Weight i j * x ((k : ℤ) - (r : ℤ)) j)
        Filter.atTop (nhds (3 * α₀)) := by
      have hconst_eval : ∀ k : ℕ,
          (∑ i : Fin 4, ∑ j : Fin 4, ∑ r ∈ Finset.Ioc 0 (ring4Delay i j),
            ring4Weight i j * x ((k : ℤ) - (r : ℤ)) j) =
            ring4Weight 0 1 * x ((k : ℤ) - 1) 1 +
            (ring4Weight 1 2 * x ((k : ℤ) - 1) 2 + ring4Weight 1 2 * x ((k : ℤ) - 2) 2) +
            ring4Weight 2 3 * x ((k : ℤ) - 1) 3 +
            (ring4Weight 3 0 * x ((k : ℤ) - 1) 0 + ring4Weight 3 0 * x ((k : ℤ) - 2) 0) := by
        intro k
        have hIoc2 : Finset.Ioc 0 2 = {1, 2} := by decide
        have hIoc1 : Finset.Ioc 0 1 = {1} := by decide
        simp [Fin.sum_univ_four, hIoc1, hIoc2]
      simp_rw [hconst_eval]
      have h01a : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 0 1 * x ((k : ℤ) - 1) 1)
          Filter.atTop (nhds ((1 / 2 : ℝ) * α₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 0 1) (hshift_x 1 1)
      have h12a : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 1 2 * x ((k : ℤ) - 1) 2)
          Filter.atTop (nhds ((1 / 2 : ℝ) * α₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 1 2) (hshift_x 2 1)
      have h12b : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 1 2 * x ((k : ℤ) - 2) 2)
          Filter.atTop (nhds ((1 / 2 : ℝ) * α₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 1 2) (hshift_x 2 2)
      have h23a : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 2 3 * x ((k : ℤ) - 1) 3)
          Filter.atTop (nhds ((1 / 2 : ℝ) * α₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 2 3) (hshift_x 3 1)
      have h30a : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 3 0 * x ((k : ℤ) - 1) 0)
          Filter.atTop (nhds ((1 / 2 : ℝ) * α₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 3 0) (hshift_x 0 1)
      have h30b : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 3 0 * x ((k : ℤ) - 2) 0)
          Filter.atTop (nhds ((1 / 2 : ℝ) * α₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 3 0) (hshift_x 0 2)
      have hsum := (((h01a.add (h12a.add h12b)).add h23a).add (h30a.add h30b))
      have h3eq : (1 / 2 : ℝ) * α₀ + ((1 / 2 : ℝ) * α₀ + (1 / 2 : ℝ) * α₀) +
          (1 / 2 : ℝ) * α₀ + ((1 / 2 : ℝ) * α₀ + (1 / 2 : ℝ) * α₀) = 3 * α₀ := by ring
      rwa [h3eq] at hsum
    have hadd := hsum1.add hsum2
    have h7eq : 4 * α₀ + 3 * α₀ = 7 * α₀ := by ring
    have heq : delayedMass ring4Weight ring4Delay x = fun k : ℕ ↦
        (∑ i : Fin 4, x (k : ℤ) i) +
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ r ∈ Finset.Ioc 0 (ring4Delay i j),
            ring4Weight i j * x ((k : ℤ) - (r : ℤ)) j := by
      ext k
      exact delayedMass_def ring4Weight ring4Delay x k
    rw [heq]
    rwa [h7eq] at hadd
  have hw_tendsto_mass :
      Filter.Tendsto (delayedMass ring4Weight ring4Delay w) Filter.atTop (nhds (7 * σ₀)) := by
    have hsum1 : Filter.Tendsto (fun k : ℕ ↦ ∑ i : Fin 4, w (k : ℤ) i)
        Filter.atTop (nhds (4 * σ₀)) := by
      have hfour := ((hw_lim 0).add (hw_lim 1)).add ((hw_lim 2).add (hw_lim 3))
      have h4 : σ₀ + σ₀ + (σ₀ + σ₀) = 4 * σ₀ := by ring
      simpa [Fin.sum_univ_four, h4, add_assoc] using hfour
    have hsum2 : Filter.Tendsto
        (fun k : ℕ ↦ ∑ i : Fin 4, ∑ j : Fin 4, ∑ r ∈ Finset.Ioc 0 (ring4Delay i j),
          ring4Weight i j * w ((k : ℤ) - (r : ℤ)) j)
        Filter.atTop (nhds (3 * σ₀)) := by
      have hconst_eval : ∀ k : ℕ,
          (∑ i : Fin 4, ∑ j : Fin 4, ∑ r ∈ Finset.Ioc 0 (ring4Delay i j),
            ring4Weight i j * w ((k : ℤ) - (r : ℤ)) j) =
            ring4Weight 0 1 * w ((k : ℤ) - 1) 1 +
            (ring4Weight 1 2 * w ((k : ℤ) - 1) 2 + ring4Weight 1 2 * w ((k : ℤ) - 2) 2) +
            ring4Weight 2 3 * w ((k : ℤ) - 1) 3 +
            (ring4Weight 3 0 * w ((k : ℤ) - 1) 0 + ring4Weight 3 0 * w ((k : ℤ) - 2) 0) := by
        intro k
        have hIoc2 : Finset.Ioc 0 2 = {1, 2} := by decide
        have hIoc1 : Finset.Ioc 0 1 = {1} := by decide
        simp [Fin.sum_univ_four, hIoc1, hIoc2]
      simp_rw [hconst_eval]
      have h01a : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 0 1 * w ((k : ℤ) - 1) 1)
          Filter.atTop (nhds ((1 / 2 : ℝ) * σ₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 0 1) (hshift_w 1 1)
      have h12a : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 1 2 * w ((k : ℤ) - 1) 2)
          Filter.atTop (nhds ((1 / 2 : ℝ) * σ₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 1 2) (hshift_w 2 1)
      have h12b : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 1 2 * w ((k : ℤ) - 2) 2)
          Filter.atTop (nhds ((1 / 2 : ℝ) * σ₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 1 2) (hshift_w 2 2)
      have h23a : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 2 3 * w ((k : ℤ) - 1) 3)
          Filter.atTop (nhds ((1 / 2 : ℝ) * σ₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 2 3) (hshift_w 3 1)
      have h30a : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 3 0 * w ((k : ℤ) - 1) 0)
          Filter.atTop (nhds ((1 / 2 : ℝ) * σ₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 3 0) (hshift_w 0 1)
      have h30b : Filter.Tendsto (fun k : ℕ ↦ ring4Weight 3 0 * w ((k : ℤ) - 2) 0)
          Filter.atTop (nhds ((1 / 2 : ℝ) * σ₀)) := by
        simpa using Filter.Tendsto.const_mul (ring4Weight 3 0) (hshift_w 0 2)
      have hsum := (((h01a.add (h12a.add h12b)).add h23a).add (h30a.add h30b))
      have h3eq : (1 / 2 : ℝ) * σ₀ + ((1 / 2 : ℝ) * σ₀ + (1 / 2 : ℝ) * σ₀) +
          (1 / 2 : ℝ) * σ₀ + ((1 / 2 : ℝ) * σ₀ + (1 / 2 : ℝ) * σ₀) = 3 * σ₀ := by ring
      rwa [h3eq] at hsum
    have hadd := hsum1.add hsum2
    have h7eq : 4 * σ₀ + 3 * σ₀ = 7 * σ₀ := by ring
    have heq : delayedMass ring4Weight ring4Delay w = fun k : ℕ ↦
        (∑ i : Fin 4, w (k : ℤ) i) +
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ r ∈ Finset.Ioc 0 (ring4Delay i j),
            ring4Weight i j * w ((k : ℤ) - (r : ℤ)) j := by
      ext k
      exact delayedMass_def ring4Weight ring4Delay w k
    rw [heq]
    rwa [h7eq] at hadd
  have hα_val : α₀ = 300 / 7 := by
    have hm_const : delayedMass ring4Weight ring4Delay x = fun _ ↦ 300 := funext hx_mass_eq
    have heq : 7 * α₀ = 300 := tendsto_nhds_unique hx_tendsto_mass (by
      rw [hm_const]
      exact tendsto_const_nhds)
    linarith
  have hσ_val : σ₀ = 4 / 7 := by
    have hm_const : delayedMass ring4Weight ring4Delay w = fun _ ↦ 4 := funext hw_mass_eq
    have heq : 7 * σ₀ = 4 := tendsto_nhds_unique hw_tendsto_mass (by
      rw [hm_const]
      exact tendsto_const_nhds)
    linarith
  refine ⟨fun j ↦ hα_val ▸ hx_lim j, fun j ↦ hσ_val ▸ hw_lim j, fun j ↦ ?_⟩
  have hlim_ratio :
      Filter.Tendsto (fun k : ℕ ↦ ratioConsensusSeq ring4Weight ring4Delay ring4Init k j)
        Filter.atTop (nhds (α₀ / σ₀)) := by
    have hdiv := (hx_lim j).div (hw_lim j) hσ₀.ne'
    have heq : (fun k : ℕ ↦ ratioConsensusSeq ring4Weight ring4Delay ring4Init k j) =
        (fun k : ℕ ↦ x (k : ℤ) j / w (k : ℤ) j) := by
      ext k
      exact ratioConsensusSeq_def ring4Weight ring4Delay ring4Init k j
    rw [heq]
    exact hdiv
  have h75 : α₀ / σ₀ = 75 := by
    rw [hα_val, hσ_val]
    norm_num
  rwa [h75] at hlim_ratio

/-- Finite-time simultaneous termination and stopping-time accuracy of horizon-initialized
Algorithm 2 on the 4-node ring network with tolerance $\rho = 1/100$. -/
theorem ring4_algorithm_2_terminates :
    (∃ Tc : ℕ, Algo2TerminatesBy ring4Graph 2
      (fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit ring4Init))
      (fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit (unitInit (Fin 4))))
      (1 / 100) Tc) ∧
    (∀ Tc : ℕ, Algo2TerminatesBy ring4Graph 2
      (fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit ring4Init))
      (fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit (unitInit (Fin 4))))
      (1 / 100) Tc →
      ∀ k' : ℕ, Tc ≤ k' → ∀ i : Fin 4,
        (1 / 100 : ℝ) <
            fixedDelayConsensusSeq ring4Weight ring4Delay
              (zeroPastInit (unitInit (Fin 4))) (k' : ℤ) i ∧
        |ratioConsensusSeq ring4Weight ring4Delay ring4Init k' i - 75| ≤
          (1 / 100 : ℝ) *
            (|fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit ring4Init) (k' : ℤ) i| +
              fixedDelayConsensusSeq ring4Weight ring4Delay
                (zeroPastInit (unitInit (Fin 4))) (k' : ℤ) i) /
          (fixedDelayConsensusSeq ring4Weight ring4Delay
              (zeroPastInit (unitInit (Fin 4))) (k' : ℤ) i *
            (fixedDelayConsensusSeq ring4Weight ring4Delay
              (zeroPastInit (unitInit (Fin 4))) (k' : ℤ) i - 1 / 100))) := by
  have hρ : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨hLive, hSound⟩ :=
    algorithm_2_finite_time_termination ring4_isAverageConsensusSetup ring4Init hρ
  refine ⟨hLive, fun Tc hTerm k' hk' i ↦ ?_⟩
  obtain ⟨j, hjTc, _, hsp_w⟩ := algo2TerminatesBy_def ring4Graph 2 _ _ (1 / 100) Tc ▸ hTerm
  have hw_lim := ring4_ratio_limits.2.1
  have hTerm_w : Algo1TerminatesBy ring4Graph 2
      (fixedDelayConsensusSeq ring4Weight ring4Delay (zeroPastInit (unitInit (Fin 4))))
      (1 / 100) Tc := by
    rw [algo1TerminatesBy_def]; exact ⟨j, hjTc, hsp_w⟩
  have hw_err := (algo1_termination_accuracy ring4_isConsensusSetup
    (zeroPastInit (unitInit (Fin 4))) hw_lim hTerm_w k' hk' i).1
  have hw_gt : (1 / 100 : ℝ) <
      fixedDelayConsensusSeq ring4Weight ring4Delay
        (zeroPastInit (unitInit (Fin 4))) (k' : ℤ) i := by
    have h := (abs_lt.mp hw_err).1
    linarith
  have hbound := hSound Tc hTerm k' hk' i hw_gt
  rw [ring4_average_value] at hbound
  exact ⟨hw_gt, hbound⟩

/-- Single-variable delayed consensus on the 4-node ring fails to achieve average consensus: with
constant pre-history `constPastInit ring4Init`, the conserved delayed mass is $550 = 7 \alpha$,
so every node converges to $550/7 \neq 75$. -/
theorem ring4_single_not_achievesAverageConsensus :
    ¬ AchievesAverageConsensus (fun x0 k i ↦
      fixedDelayConsensusSeq ring4Weight ring4Delay (constPastInit x0) k i) := by
  intro havg
  rw [achievesAverageConsensus_def] at havg
  set y := fixedDelayConsensusSeq ring4Weight ring4Delay (constPastInit ring4Init)
  have hcol : ring4Weight ∈ Matrix.colStochastic ℝ (Fin 4) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      ring4Weight_mem_doublyStochastic).2
  have hm0 : delayedMass ring4Weight ring4Delay y 0 = 550 := by
    rw [delayedMass_def]
    simp [y, Fin.sum_univ_four]
    norm_num
  have hmk : ∀ k : ℕ, delayedMass ring4Weight ring4Delay y k = 550 := by
    intro k
    induction k with
    | zero => exact hm0
    | succ k ih => simpa [y] using (delayedMass_succ hcol ring4Delay _ k).trans ih
  have hx_all : ∀ j : Fin 4, Filter.Tendsto (fun k : ℕ ↦ y (k : ℤ) j) Filter.atTop (nhds 75) := by
    intro j
    have hj := havg ring4Init j
    rw [ring4_average_value] at hj
    exact hj
  have hshift : ∀ (j : Fin 4) (r : ℕ),
      Filter.Tendsto (fun k : ℕ ↦ y ((k : ℤ) - (r : ℤ)) j) Filter.atTop (nhds 75) := by
    intro j r
    have hcomp := (hx_all j).comp (Filter.tendsto_sub_atTop_nat r)
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r] with k hk
    have hcast : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := Nat.cast_sub hk
    simp [Function.comp_apply, hcast]
  have hm_lim : Filter.Tendsto (delayedMass ring4Weight ring4Delay y) Filter.atTop (nhds 525) := by
    have hsum1 : Filter.Tendsto (fun k : ℕ ↦ ∑ i : Fin 4, y (k : ℤ) i)
        Filter.atTop (nhds 300) := by
      have hfour := ((hx_all 0).add (hx_all 1)).add ((hx_all 2).add (hx_all 3))
      have h300 : (75 : ℝ) + 75 + (75 + 75) = 300 := by norm_num
      simpa [Fin.sum_univ_four, h300, add_assoc] using hfour
    have hconst_eval : ∀ k : ℕ,
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ r ∈ Finset.Ioc 0 (ring4Delay i j),
          ring4Weight i j * y ((k : ℤ) - (r : ℤ)) j) =
          ring4Weight 0 1 * y ((k : ℤ) - 1) 1 +
          (ring4Weight 1 2 * y ((k : ℤ) - 1) 2 + ring4Weight 1 2 * y ((k : ℤ) - 2) 2) +
          ring4Weight 2 3 * y ((k : ℤ) - 1) 3 +
          (ring4Weight 3 0 * y ((k : ℤ) - 1) 0 + ring4Weight 3 0 * y ((k : ℤ) - 2) 0) := by
      intro k
      have hIoc2 : Finset.Ioc 0 2 = {1, 2} := by decide
      have hIoc1 : Finset.Ioc 0 1 = {1} := by decide
      simp [Fin.sum_univ_four, hIoc1, hIoc2]
    have hsum2 : Filter.Tendsto
        (fun k : ℕ ↦ ∑ i : Fin 4, ∑ j : Fin 4, ∑ r ∈ Finset.Ioc 0 (ring4Delay i j),
          ring4Weight i j * y ((k : ℤ) - (r : ℤ)) j)
        Filter.atTop (nhds 225) := by
      simp_rw [hconst_eval]
      have h01 := Filter.Tendsto.const_mul (ring4Weight 0 1) (hshift 1 1)
      have h12a := Filter.Tendsto.const_mul (ring4Weight 1 2) (hshift 2 1)
      have h12b := Filter.Tendsto.const_mul (ring4Weight 1 2) (hshift 2 2)
      have h23 := Filter.Tendsto.const_mul (ring4Weight 2 3) (hshift 3 1)
      have h30a := Filter.Tendsto.const_mul (ring4Weight 3 0) (hshift 0 1)
      have h30b := Filter.Tendsto.const_mul (ring4Weight 3 0) (hshift 0 2)
      have hsum := (((h01.add (h12a.add h12b)).add h23).add (h30a.add h30b))
      have hw01 : ring4Weight 0 1 = 1 / 2 := by simp
      have hw12 : ring4Weight 1 2 = 1 / 2 := by simp
      have hw23 : ring4Weight 2 3 = 1 / 2 := by simp
      have hw30 : ring4Weight 3 0 = 1 / 2 := by simp
      rw [hw01, hw12, hw23, hw30] at hsum
      have h225 : (1 / 2 : ℝ) * 75 + ((1 / 2 : ℝ) * 75 + (1 / 2 : ℝ) * 75) +
          (1 / 2 : ℝ) * 75 + ((1 / 2 : ℝ) * 75 + (1 / 2 : ℝ) * 75) = 225 := by norm_num
      rwa [h225] at hsum
    have hadd := hsum1.add hsum2
    have h525 : (300 : ℝ) + 225 = 525 := by norm_num
    have heq : delayedMass ring4Weight ring4Delay y = fun k : ℕ ↦
        (∑ i : Fin 4, y (k : ℤ) i) +
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ r ∈ Finset.Ioc 0 (ring4Delay i j),
            ring4Weight i j * y ((k : ℤ) - (r : ℤ)) j := by
      ext k
      exact delayedMass_def ring4Weight ring4Delay y k
    rw [heq]
    rwa [h525] at hadd
  have hm_const : delayedMass ring4Weight ring4Delay y = fun _ ↦ 550 := funext hmk
  have h550_eq : (550 : ℝ) = 525 := tendsto_nhds_unique (by
    rw [hm_const]
    exact tendsto_const_nhds) hm_lim
  norm_num at h550_eq

/-- Counterexample instantiated on the 4-node ring with negated initial data `-ring4Init`: the
ratio limits satisfy $\alpha = -300/7$, $\sigma = 4/7$, $c = -75$, and the universal error bound
holds for $\rho = 1/100$, whereas the naive two-sided ratio enclosure fails strictly. -/
theorem ring4_negative_init_counterexample :
    let xNeg : Fin 4 → ℝ := fun i ↦ -ring4Init i
    let c : ℝ := (∑ j : Fin 4, xNeg j) / (Fintype.card (Fin 4) : ℝ)
    let α : ℝ := -300 / 7
    let σ : ℝ := 4 / 7
    let ρ : ℝ := 1 / 100
    c = -75 ∧ c = α / σ ∧
      c < (α - ρ) / (σ + ρ) ∧ (α + ρ) / (σ - ρ) < c ∧
      |α / σ - α / σ| ≤ ρ * (|α| + σ) / (σ * (σ - ρ)) := by
  simp [Fin.sum_univ_four]
  norm_num

end FourNodeRing

section FiveNodeNetwork

/-- Directed 5-node network with self-loops from the representative topology, having incoming
neighbors $N_0^- = \{1, 2, 3\}$, $N_1^- = \{0, 2, 4\}$, $N_2^- = \{0, 1, 4\}$, $N_3^- = \{0, 4\}$,
and $N_4^- = \{1, 2, 3\}$. -/
@[expose] def net5Graph : Digraph (Fin 5) where
  Adj j i :=
    (i = 0 ∧ j ≠ 4) ∨
    (i = 1 ∧ j ≠ 3) ∨
    (i = 2 ∧ j ≠ 3) ∨
    (i = 3 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨
    (i = 4 ∧ j ≠ 0)

lemma net5Graph_def :
    net5Graph =
      ⟨fun j i ↦
        (i = 0 ∧ j ≠ 4) ∨
        (i = 1 ∧ j ≠ 3) ∨
        (i = 2 ∧ j ≠ 3) ∨
        (i = 3 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨
        (i = 4 ∧ j ≠ 0)⟩ :=
  rfl

@[simp]
theorem net5Graph_adj (j i : Fin 5) :
    net5Graph.Adj j i ↔
      (i = 0 ∧ j ≠ 4) ∨
      (i = 1 ∧ j ≠ 3) ∨
      (i = 2 ∧ j ≠ 3) ∨
      (i = 3 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨
      (i = 4 ∧ j ≠ 0) :=
  Iff.rfl

/-- Symmetric doubly stochastic weight matrix $P \in \mathbb{R}^{5 \times 5}$ for the 5-node
network, with entries $2/5$ at $(0,0), (1,1), (2,2), (3,3), (3,4), (4,3)$, $1/5$ on the remaining
edges of `net5Graph`, and $0$ otherwise. -/
@[expose] noncomputable def net5Weight : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
        (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then
      (2 / 5 : ℝ)
    else if (i = 0 ∧ j ≠ 4) ∨ (i = 1 ∧ j ≠ 3) ∨ (i = 2 ∧ j ≠ 3) ∨
        (i = 3 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨ (i = 4 ∧ j ≠ 0) then
      (1 / 5 : ℝ)
    else
      0

@[simp]
theorem net5Weight_apply (i j : Fin 5) :
    net5Weight i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
          (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then
        (2 / 5 : ℝ)
      else if (i = 0 ∧ j ≠ 4) ∨ (i = 1 ∧ j ≠ 3) ∨ (i = 2 ∧ j ≠ 3) ∨
          (i = 3 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨ (i = 4 ∧ j ≠ 0) then
        (1 / 5 : ℝ)
      else
        0 :=
  rfl

/-- Fixed link delay matrix $\tau$ for the 5-node network with $\bar{\tau} = 3$:
$\tau_{01} = \tau_{10} = 2$, $\tau_{02} = \tau_{20} = 1$, $\tau_{14} = \tau_{41} = 3$, and $0$
otherwise. -/
@[expose] def net5Delay (i j : Fin 5) : ℕ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
  else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then 3
  else 0

@[simp]
theorem net5Delay_apply (i j : Fin 5) :
    net5Delay i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then 3
      else 0 :=
  rfl

/-- Initial node state vector $x(0) = [1000, 0, 200, 100, 700]^\top$ for the 5-node network. -/
@[expose] def net5Init : Fin 5 → ℝ
  | 0 => 1000
  | 1 => 0
  | 2 => 200
  | 3 => 100
  | 4 => 700

@[simp]
theorem net5Init_zero : net5Init 0 = 1000 := rfl

@[simp]
theorem net5Init_one : net5Init 1 = 0 := rfl

@[simp]
theorem net5Init_two : net5Init 2 = 200 := rfl

@[simp]
theorem net5Init_three : net5Init 3 = 100 := rfl

@[simp]
theorem net5Init_four : net5Init 4 = 700 := rfl

private lemma net5_exists_walk (u v : Fin 5) :
    ∃ p : TauCeti.ArrowWalk net5Graph.AdjHom u v, p.length ≤ 2 := by
  fin_cases u <;> fin_cases v
  · exact ⟨TauCeti.ArrowWalk.nil _, by simp⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk2 (by simp : net5Graph.Adj 0 1) (by simp), by simp [walk2, walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨TauCeti.ArrowWalk.nil _, by simp⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk2 (by simp : net5Graph.Adj 1 0) (by simp), by simp [walk2, walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨TauCeti.ArrowWalk.nil _, by simp⟩
  · exact ⟨walk2 (by simp : net5Graph.Adj 2 0) (by simp), by simp [walk2, walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk2 (by simp : net5Graph.Adj 3 0) (by simp), by simp [walk2, walk1]⟩
  · exact ⟨walk2 (by simp : net5Graph.Adj 3 0) (by simp), by simp [walk2, walk1]⟩
  · exact ⟨TauCeti.ArrowWalk.nil _, by simp⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk2 (by simp : net5Graph.Adj 4 1) (by simp), by simp [walk2, walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨walk1 (by simp), by simp [walk1]⟩
  · exact ⟨TauCeti.ArrowWalk.nil _, by simp⟩

/-- The 5-node representative network is strongly connected. -/
theorem net5_isStronglyConnected : net5Graph.IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_quiver.mpr fun u v ↦
    let ⟨p, _⟩ := net5_exists_walk u v
    ⟨p⟩

/-- The directed diameter of the 5-node representative network is $D = 2$. -/
theorem net5_diam : net5Graph.diam = 2 := by
  have hsc := net5_isStronglyConnected
  refine le_antisymm ?_ ?_
  · rw [hsc.diam_le_iff]
    intro u v
    obtain ⟨p, hp⟩ := net5_exists_walk u v
    exact (hsc.dist_le_length p).trans hp
  · suffices h : 2 ≤ net5Graph.dist 0 4 from h.trans (hsc.dist_le_diam 0 4)
    by_contra! hlt
    obtain ⟨p, hp⟩ := hsc.dist_le_iff_exists_arrowWalk.mp (Nat.le_of_lt_succ hlt)
    cases p with
    | @cons x _ p₁ e₁ =>
      cases p₁ with
      | nil =>
        have hadj := e₁.down
        simp at hadj
      | cons _ _ =>
        simp at hp

/-- With diameter $D = 2$ and delay bound $\bar{\tau} = 3$, the horizon reset period of the
5-node network is $T^* = 2(1 + 3) + 3 = 11$. -/
theorem net5_horizonPeriod : horizonPeriod net5Graph 3 = 11 := by
  rw [horizonPeriod_def, net5_diam]

/-- The weight matrix `net5Weight` of the 5-node network is doubly stochastic. -/
theorem net5Weight_mem_doublyStochastic : net5Weight ∈ doublyStochastic ℝ (Fin 5) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_five] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_five] <;> norm_num

/-- The 5-node network satisfies all standing assumptions for average consensus with delay bound
$\bar{\tau} = 3$. -/
theorem net5_isAverageConsensusSetup :
    IsAverageConsensusSetup net5Graph net5Weight net5Delay 3 := by
  rw [isAverageConsensusSetup_iff]
  refine ⟨net5_isStronglyConnected, hasSelfLoops_iff.mpr fun i ↦ by fin_cases i <;> simp,
    net5Weight_mem_doublyStochastic, isCompatibleWeight_iff.mpr fun i j ↦ ?_,
    isBoundedFixedDelay_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp, fun i j ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp

/-- The 5-node network satisfies all standing assumptions for delayed consensus with delay bound
$\bar{\tau} = 3$. -/
theorem net5_isConsensusSetup : IsConsensusSetup net5Graph net5Weight net5Delay 3 :=
  net5_isAverageConsensusSetup.toConsensusSetup

/-- The linear delayed iteration on the 5-node network achieves asymptotic consensus for all
initial states. -/
theorem net5_achievesConsensus : AchievesConsensus net5Weight net5Delay :=
  theorem_2_1 net5_isConsensusSetup

/-- The ratio consensus protocol on the 5-node network achieves exact average consensus for all
initial states. -/
theorem net5_achievesAverageConsensus :
    AchievesAverageConsensus (ratioConsensusSeq net5Weight net5Delay) :=
  theorem_4_1_achievesAverageConsensus net5_isAverageConsensusSetup.toRatioConsensusSetup

/-- The conserved average consensus value for the 5-node network with initial state
$x(0) = [1000, 0, 200, 100, 700]^\top$ is $400$. -/
theorem net5_average_value : (∑ j : Fin 5, net5Init j) / (Fintype.card (Fin 5) : ℝ) = 400 := by
  simp [Fin.sum_univ_five]
  norm_num

/-- The conserved mass denominator $|V| + \sum_{i, j} \tau_{ij} p_{ij}$ for the 5-node network
equals $37 / 5$. -/
theorem net5_mass_denom :
    (Fintype.card (Fin 5) : ℝ) +
      ∑ i : Fin 5, ∑ j : Fin 5, (net5Delay i j : ℝ) * net5Weight i j = 37 / 5 := by
  simp [Fin.sum_univ_five]
  norm_num

/-- Exact limiting consensus values on the 5-node network for `net5Init`:
$x_j(k) \to 10000/37$, $w_j(k) \to 25/37$, and $x_j(k)/w_j(k) \to 400$ for every node $j$. -/
theorem net5_ratio_limits :
    (∀ j : Fin 5,
      Filter.Tendsto
        (fun k : ℕ ↦ fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit net5Init) k j)
        Filter.atTop (nhds (10000 / 37))) ∧
    (∀ j : Fin 5,
      Filter.Tendsto
        (fun k : ℕ ↦
          fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit (unitInit (Fin 5))) k j)
        Filter.atTop (nhds (25 / 37))) ∧
    (∀ j : Fin 5,
      Filter.Tendsto (fun k : ℕ ↦ ratioConsensusSeq net5Weight net5Delay net5Init k j)
        Filter.atTop (nhds 400)) := by
  have hsetup := net5_isAverageConsensusSetup
  have hcol : net5Weight ∈ Matrix.colStochastic ℝ (Fin 5) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      net5Weight_mem_doublyStochastic).2
  have hsum_x : ∑ i : Fin 5, net5Init i = 2000 := by
    simp [Fin.sum_univ_five]
    norm_num
  obtain ⟨α₀, σ₀, hσ₀, hx_lim, hw_lim, _⟩ := theorem_4_1_doublyStochastic hsetup net5Init
  set x := fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit net5Init)
  set w := fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit (unitInit (Fin 5)))
  have hx_mass_eq : ∀ k : ℕ, delayedMass net5Weight net5Delay x k = 2000 := fun k ↦ by
    simpa [hsum_x] using delayedMass_eq_zero hcol net5Delay net5Init k
  have hw_mass_eq : ∀ k : ℕ, delayedMass net5Weight net5Delay w k = 5 := fun k ↦ by
    simpa [unitInit_apply] using delayedMass_eq_zero hcol net5Delay (unitInit (Fin 5)) k
  have hshift_x : ∀ (j : Fin 5) (r : ℕ),
      Filter.Tendsto (fun k : ℕ ↦ x ((k : ℤ) - (r : ℤ)) j) Filter.atTop (nhds α₀) := by
    intro j r
    have hcomp := (hx_lim j).comp (Filter.tendsto_sub_atTop_nat r)
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r] with k hk
    have hcast : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := Nat.cast_sub hk
    simp [Function.comp_apply, hcast]
  have hshift_w : ∀ (j : Fin 5) (r : ℕ),
      Filter.Tendsto (fun k : ℕ ↦ w ((k : ℤ) - (r : ℤ)) j) Filter.atTop (nhds σ₀) := by
    intro j r
    have hcomp := (hw_lim j).comp (Filter.tendsto_sub_atTop_nat r)
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r] with k hk
    have hcast : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := Nat.cast_sub hk
    simp [Function.comp_apply, hcast]
  have hx_tendsto_mass :
      Filter.Tendsto (delayedMass net5Weight net5Delay x) Filter.atTop
        (nhds ((37 / 5 : ℝ) * α₀)) := by
    have hsum1 : Filter.Tendsto (fun k : ℕ ↦ ∑ i : Fin 5, x (k : ℤ) i)
        Filter.atTop (nhds (5 * α₀)) := by
      have hfive := ((((hx_lim 0).add (hx_lim 1)).add (hx_lim 2)).add (hx_lim 3)).add (hx_lim 4)
      have h5 : α₀ + α₀ + α₀ + α₀ + α₀ = 5 * α₀ := by ring
      simpa [Fin.sum_univ_five, h5] using hfive
    have hconst_eval : ∀ k : ℕ,
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ r ∈ Finset.Ioc 0 (net5Delay i j),
          net5Weight i j * x ((k : ℤ) - (r : ℤ)) j) =
          (net5Weight 0 1 * x ((k : ℤ) - 1) 1 + net5Weight 0 1 * x ((k : ℤ) - 2) 1) +
          net5Weight 0 2 * x ((k : ℤ) - 1) 2 +
          (net5Weight 1 0 * x ((k : ℤ) - 1) 0 + net5Weight 1 0 * x ((k : ℤ) - 2) 0) +
          (net5Weight 1 4 * x ((k : ℤ) - 1) 4 + net5Weight 1 4 * x ((k : ℤ) - 2) 4 +
            net5Weight 1 4 * x ((k : ℤ) - 3) 4) +
          net5Weight 2 0 * x ((k : ℤ) - 1) 0 +
          (net5Weight 4 1 * x ((k : ℤ) - 1) 1 + net5Weight 4 1 * x ((k : ℤ) - 2) 1 +
            net5Weight 4 1 * x ((k : ℤ) - 3) 1) := by
      intro k
      have hIoc3 : Finset.Ioc 0 3 = {1, 2, 3} := by decide
      have hIoc2 : Finset.Ioc 0 2 = {1, 2} := by decide
      have hIoc1 : Finset.Ioc 0 1 = {1} := by decide
      simp [Fin.sum_univ_five, hIoc1, hIoc2, hIoc3]
      ring
    have hsum2 : Filter.Tendsto
        (fun k : ℕ ↦ ∑ i : Fin 5, ∑ j : Fin 5, ∑ r ∈ Finset.Ioc 0 (net5Delay i j),
          net5Weight i j * x ((k : ℤ) - (r : ℤ)) j)
        Filter.atTop (nhds ((12 / 5 : ℝ) * α₀)) := by
      simp_rw [hconst_eval]
      have t01a := Filter.Tendsto.const_mul (net5Weight 0 1) (hshift_x 1 1)
      have t01b := Filter.Tendsto.const_mul (net5Weight 0 1) (hshift_x 1 2)
      have t02 := Filter.Tendsto.const_mul (net5Weight 0 2) (hshift_x 2 1)
      have t10a := Filter.Tendsto.const_mul (net5Weight 1 0) (hshift_x 0 1)
      have t10b := Filter.Tendsto.const_mul (net5Weight 1 0) (hshift_x 0 2)
      have t14a := Filter.Tendsto.const_mul (net5Weight 1 4) (hshift_x 4 1)
      have t14b := Filter.Tendsto.const_mul (net5Weight 1 4) (hshift_x 4 2)
      have t14c := Filter.Tendsto.const_mul (net5Weight 1 4) (hshift_x 4 3)
      have t20 := Filter.Tendsto.const_mul (net5Weight 2 0) (hshift_x 0 1)
      have t41a := Filter.Tendsto.const_mul (net5Weight 4 1) (hshift_x 1 1)
      have t41b := Filter.Tendsto.const_mul (net5Weight 4 1) (hshift_x 1 2)
      have t41c := Filter.Tendsto.const_mul (net5Weight 4 1) (hshift_x 1 3)
      have hsum := (((((t01a.add t01b).add t02).add (t10a.add t10b)).add
        ((t14a.add t14b).add t14c)).add t20).add ((t41a.add t41b).add t41c)
      have hw01 : net5Weight 0 1 = 1 / 5 := by simp
      have hw02 : net5Weight 0 2 = 1 / 5 := by simp
      have hw10 : net5Weight 1 0 = 1 / 5 := by simp
      have hw14 : net5Weight 1 4 = 1 / 5 := by simp
      have hw20 : net5Weight 2 0 = 1 / 5 := by simp
      have hw41 : net5Weight 4 1 = 1 / 5 := by simp
      rw [hw01, hw02, hw10, hw14, hw20, hw41] at hsum
      have heq : (1 / 5 : ℝ) * α₀ + (1 / 5 : ℝ) * α₀ + (1 / 5 : ℝ) * α₀ +
          ((1 / 5 : ℝ) * α₀ + (1 / 5 : ℝ) * α₀) +
          ((1 / 5 : ℝ) * α₀ + (1 / 5 : ℝ) * α₀ + (1 / 5 : ℝ) * α₀) + (1 / 5 : ℝ) * α₀ +
          ((1 / 5 : ℝ) * α₀ + (1 / 5 : ℝ) * α₀ + (1 / 5 : ℝ) * α₀) = (12 / 5 : ℝ) * α₀ := by ring
      rwa [heq] at hsum
    have hadd := hsum1.add hsum2
    have heq : 5 * α₀ + (12 / 5 : ℝ) * α₀ = (37 / 5 : ℝ) * α₀ := by ring
    have hmass : delayedMass net5Weight net5Delay x = fun k : ℕ ↦
        (∑ i : Fin 5, x (k : ℤ) i) +
          ∑ i : Fin 5, ∑ j : Fin 5, ∑ r ∈ Finset.Ioc 0 (net5Delay i j),
            net5Weight i j * x ((k : ℤ) - (r : ℤ)) j := by
      ext k
      exact delayedMass_def net5Weight net5Delay x k
    rw [hmass]
    rwa [heq] at hadd
  have hw_tendsto_mass :
      Filter.Tendsto (delayedMass net5Weight net5Delay w) Filter.atTop
        (nhds ((37 / 5 : ℝ) * σ₀)) := by
    have hsum1 : Filter.Tendsto (fun k : ℕ ↦ ∑ i : Fin 5, w (k : ℤ) i)
        Filter.atTop (nhds (5 * σ₀)) := by
      have hfive := ((((hw_lim 0).add (hw_lim 1)).add (hw_lim 2)).add (hw_lim 3)).add (hw_lim 4)
      have h5 : σ₀ + σ₀ + σ₀ + σ₀ + σ₀ = 5 * σ₀ := by ring
      simpa [Fin.sum_univ_five, h5] using hfive
    have hconst_eval : ∀ k : ℕ,
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ r ∈ Finset.Ioc 0 (net5Delay i j),
          net5Weight i j * w ((k : ℤ) - (r : ℤ)) j) =
          (net5Weight 0 1 * w ((k : ℤ) - 1) 1 + net5Weight 0 1 * w ((k : ℤ) - 2) 1) +
          net5Weight 0 2 * w ((k : ℤ) - 1) 2 +
          (net5Weight 1 0 * w ((k : ℤ) - 1) 0 + net5Weight 1 0 * w ((k : ℤ) - 2) 0) +
          (net5Weight 1 4 * w ((k : ℤ) - 1) 4 + net5Weight 1 4 * w ((k : ℤ) - 2) 4 +
            net5Weight 1 4 * w ((k : ℤ) - 3) 4) +
          net5Weight 2 0 * w ((k : ℤ) - 1) 0 +
          (net5Weight 4 1 * w ((k : ℤ) - 1) 1 + net5Weight 4 1 * w ((k : ℤ) - 2) 1 +
            net5Weight 4 1 * w ((k : ℤ) - 3) 1) := by
      intro k
      have hIoc3 : Finset.Ioc 0 3 = {1, 2, 3} := by decide
      have hIoc2 : Finset.Ioc 0 2 = {1, 2} := by decide
      have hIoc1 : Finset.Ioc 0 1 = {1} := by decide
      simp [Fin.sum_univ_five, hIoc1, hIoc2, hIoc3]
      ring
    have hsum2 : Filter.Tendsto
        (fun k : ℕ ↦ ∑ i : Fin 5, ∑ j : Fin 5, ∑ r ∈ Finset.Ioc 0 (net5Delay i j),
          net5Weight i j * w ((k : ℤ) - (r : ℤ)) j)
        Filter.atTop (nhds ((12 / 5 : ℝ) * σ₀)) := by
      simp_rw [hconst_eval]
      have t01a := Filter.Tendsto.const_mul (net5Weight 0 1) (hshift_w 1 1)
      have t01b := Filter.Tendsto.const_mul (net5Weight 0 1) (hshift_w 1 2)
      have t02 := Filter.Tendsto.const_mul (net5Weight 0 2) (hshift_w 2 1)
      have t10a := Filter.Tendsto.const_mul (net5Weight 1 0) (hshift_w 0 1)
      have t10b := Filter.Tendsto.const_mul (net5Weight 1 0) (hshift_w 0 2)
      have t14a := Filter.Tendsto.const_mul (net5Weight 1 4) (hshift_w 4 1)
      have t14b := Filter.Tendsto.const_mul (net5Weight 1 4) (hshift_w 4 2)
      have t14c := Filter.Tendsto.const_mul (net5Weight 1 4) (hshift_w 4 3)
      have t20 := Filter.Tendsto.const_mul (net5Weight 2 0) (hshift_w 0 1)
      have t41a := Filter.Tendsto.const_mul (net5Weight 4 1) (hshift_w 1 1)
      have t41b := Filter.Tendsto.const_mul (net5Weight 4 1) (hshift_w 1 2)
      have t41c := Filter.Tendsto.const_mul (net5Weight 4 1) (hshift_w 1 3)
      have hsum := (((((t01a.add t01b).add t02).add (t10a.add t10b)).add
        ((t14a.add t14b).add t14c)).add t20).add ((t41a.add t41b).add t41c)
      have hw01 : net5Weight 0 1 = 1 / 5 := by simp
      have hw02 : net5Weight 0 2 = 1 / 5 := by simp
      have hw10 : net5Weight 1 0 = 1 / 5 := by simp
      have hw14 : net5Weight 1 4 = 1 / 5 := by simp
      have hw20 : net5Weight 2 0 = 1 / 5 := by simp
      have hw41 : net5Weight 4 1 = 1 / 5 := by simp
      rw [hw01, hw02, hw10, hw14, hw20, hw41] at hsum
      have heq : (1 / 5 : ℝ) * σ₀ + (1 / 5 : ℝ) * σ₀ + (1 / 5 : ℝ) * σ₀ +
          ((1 / 5 : ℝ) * σ₀ + (1 / 5 : ℝ) * σ₀) +
          ((1 / 5 : ℝ) * σ₀ + (1 / 5 : ℝ) * σ₀ + (1 / 5 : ℝ) * σ₀) + (1 / 5 : ℝ) * σ₀ +
          ((1 / 5 : ℝ) * σ₀ + (1 / 5 : ℝ) * σ₀ + (1 / 5 : ℝ) * σ₀) = (12 / 5 : ℝ) * σ₀ := by ring
      rwa [heq] at hsum
    have hadd := hsum1.add hsum2
    have heq : 5 * σ₀ + (12 / 5 : ℝ) * σ₀ = (37 / 5 : ℝ) * σ₀ := by ring
    have hmass : delayedMass net5Weight net5Delay w = fun k : ℕ ↦
        (∑ i : Fin 5, w (k : ℤ) i) +
          ∑ i : Fin 5, ∑ j : Fin 5, ∑ r ∈ Finset.Ioc 0 (net5Delay i j),
            net5Weight i j * w ((k : ℤ) - (r : ℤ)) j := by
      ext k
      exact delayedMass_def net5Weight net5Delay w k
    rw [hmass]
    rwa [heq] at hadd
  have hα_val : α₀ = 10000 / 37 := by
    have hm_const : delayedMass net5Weight net5Delay x = fun _ ↦ 2000 := funext hx_mass_eq
    have heq : (37 / 5 : ℝ) * α₀ = 2000 := tendsto_nhds_unique hx_tendsto_mass (by
      rw [hm_const]
      exact tendsto_const_nhds)
    linarith
  have hσ_val : σ₀ = 25 / 37 := by
    have hm_const : delayedMass net5Weight net5Delay w = fun _ ↦ 5 := funext hw_mass_eq
    have heq : (37 / 5 : ℝ) * σ₀ = 5 := tendsto_nhds_unique hw_tendsto_mass (by
      rw [hm_const]
      exact tendsto_const_nhds)
    linarith
  refine ⟨fun j ↦ hα_val ▸ hx_lim j, fun j ↦ hσ_val ▸ hw_lim j, fun j ↦ ?_⟩
  have hlim_ratio :
      Filter.Tendsto (fun k : ℕ ↦ ratioConsensusSeq net5Weight net5Delay net5Init k j)
        Filter.atTop (nhds (α₀ / σ₀)) := by
    have hdiv := (hx_lim j).div (hw_lim j) hσ₀.ne'
    have heq : (fun k : ℕ ↦ ratioConsensusSeq net5Weight net5Delay net5Init k j) =
        (fun k : ℕ ↦ x (k : ℤ) j / w (k : ℤ) j) := by
      ext k
      exact ratioConsensusSeq_def net5Weight net5Delay net5Init k j
    rw [heq]
    exact hdiv
  have h400 : α₀ / σ₀ = 400 := by
    rw [hα_val, hσ_val]
    norm_num
  rwa [h400] at hlim_ratio

/-- Finite-time simultaneous termination and stopping-time accuracy of horizon-initialized
Algorithm 2 on the 5-node network with tolerance $\rho = 1/100$. -/
theorem net5_algorithm_2_terminates :
    (∃ Tc : ℕ, Algo2TerminatesBy net5Graph 3
      (fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit net5Init))
      (fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit (unitInit (Fin 5))))
      (1 / 100) Tc) ∧
    (∀ Tc : ℕ, Algo2TerminatesBy net5Graph 3
      (fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit net5Init))
      (fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit (unitInit (Fin 5))))
      (1 / 100) Tc →
      ∀ k' : ℕ, Tc ≤ k' → ∀ i : Fin 5,
        (1 / 100 : ℝ) <
            fixedDelayConsensusSeq net5Weight net5Delay
              (zeroPastInit (unitInit (Fin 5))) (k' : ℤ) i ∧
        |ratioConsensusSeq net5Weight net5Delay net5Init k' i - 400| ≤
          (1 / 100 : ℝ) *
            (|fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit net5Init) (k' : ℤ) i| +
              fixedDelayConsensusSeq net5Weight net5Delay
                (zeroPastInit (unitInit (Fin 5))) (k' : ℤ) i) /
          (fixedDelayConsensusSeq net5Weight net5Delay
              (zeroPastInit (unitInit (Fin 5))) (k' : ℤ) i *
            (fixedDelayConsensusSeq net5Weight net5Delay
              (zeroPastInit (unitInit (Fin 5))) (k' : ℤ) i - 1 / 100))) := by
  have hρ : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨hLive, hSound⟩ :=
    algorithm_2_finite_time_termination net5_isAverageConsensusSetup net5Init hρ
  refine ⟨hLive, fun Tc hTerm k' hk' i ↦ ?_⟩
  obtain ⟨j, hjTc, _, hsp_w⟩ := algo2TerminatesBy_def net5Graph 3 _ _ (1 / 100) Tc ▸ hTerm
  have hw_lim := net5_ratio_limits.2.1
  have hTerm_w : Algo1TerminatesBy net5Graph 3
      (fixedDelayConsensusSeq net5Weight net5Delay (zeroPastInit (unitInit (Fin 5))))
      (1 / 100) Tc := by
    rw [algo1TerminatesBy_def]; exact ⟨j, hjTc, hsp_w⟩
  have hw_err := (algo1_termination_accuracy net5_isConsensusSetup
    (zeroPastInit (unitInit (Fin 5))) hw_lim hTerm_w k' hk' i).1
  have hw_gt : (1 / 100 : ℝ) <
      fixedDelayConsensusSeq net5Weight net5Delay
        (zeroPastInit (unitInit (Fin 5))) (k' : ℤ) i := by
    have h := (abs_lt.mp hw_err).1
    linarith
  have hbound := hSound Tc hTerm k' hk' i hw_gt
  rw [net5_average_value] at hbound
  exact ⟨hw_gt, hbound⟩

end FiveNodeNetwork

end Papers.arxiv_1701_00021
