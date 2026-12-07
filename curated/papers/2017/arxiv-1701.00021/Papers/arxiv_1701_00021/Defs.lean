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

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Topology.Order.Basic

/-!
# Definitions for Distributed Finite-Time Termination of Consensus with Delays

This module defines the graph, stochastic weight matrix, bounded communication delay,
delayed consensus iteration, ratio-consensus sequence, finite-horizon extrema, Maximum/Minimum
Consensus Protocols (`MXP` / `MNP`), and finite-time termination predicates from Sections 2–4 and
Appendix B of Prakash, Talukdar, Attree, Yadav, and Salapaka (`arXiv:1701.00021v1`).

## Main declarations
- `Papers.arxiv_1701_00021.HasSelfLoops`, `IsCompatibleWeight`, `IsBoundedDelay`,
  `IsBoundedFixedDelay`, `IsConsensusSetup`, `IsTimeVaryingConsensusSetup`,
  `IsAverageConsensusSetup`, `IsRatioConsensusSetup`: standing assumptions A1–A5 and B1–B4.
- `Papers.arxiv_1701_00021.delayedConsensusSeq`, `fixedDelayConsensusSeq`,
  `ratioConsensusSeq`: delayed linear consensus update rules (1), (13)–(14), and (26), and ratio
  consensus iterates.
- `Papers.arxiv_1701_00021.AchievesConsensus`, `AchievesAverageConsensus`: Definitions 1 and 2.
- `Papers.arxiv_1701_00021.localHorizonMax`, `localHorizonMin`, `horizonMax`, `horizonMin`,
  `netMax`, `netMin`, `horizonPeriod`: finite-horizon extrema (2)–(5) and $T^*$.
- `Papers.arxiv_1701_00021.mxpSeq`, `mnpSeq`: Maximum and Minimum Consensus Protocols (9)–(12).
- `Papers.arxiv_1701_00021.algo1EpochMax`, `algo1EpochMin`, `algo1EpochSpread`,
  `Algo1TerminatesBy`, `Algo2TerminatesBy`: horizon-initialized Algorithm 1 and Algorithm 2
  termination criteria (and their literal instantaneous-reset counterparts
  `algo1InstantEpochMax`, `algo1InstantEpochMin`, `algo1InstantEpochSpread`,
  `Algo1InstantTerminatesBy`, `Algo2InstantTerminatesBy`).

## Source correspondence
- Section 2, Assumptions A1–A5, Equation (1), Definition 1 (`arXiv:1701.00021v1`, pp. 2–3).
- Section 3, Equations (2)–(5), (9)–(12), Algorithm 1 (`arXiv:1701.00021v1`, pp. 3–5).
- Section 4, Definition 2, Assumptions B1–B4, Equations (13)–(14), Algorithm 2 (`pp. 6–7`).
- Appendix B, Equation (26) (`arXiv:1701.00021v1`, p. 12).

## Formalization notes
- Algorithm 1 (p. 5) resets `MXP`/`MNP` using instantaneous states $x_i(j T^*)$, which allows
  premature termination before delayed in-transit states settle; `algo1EpochMax`/`algo1EpochMin`
  initialize `MXP`/`MNP` from the local $\bar{\tau}$-horizon extrema `localHorizonMax` and
  `localHorizonMin` (Eqs. (2)–(3)) so termination certifies post-termination accuracy, while the
  `algo1Instant*` definitions record the literal instantaneous reset for counterexample proofs.
  See `Papers/arxiv-1701.00021/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1701_00021

open Filter Topology

section GraphAndDelays

variable {V : Type*}

/-- Every vertex $i \in V$ has a directed self-loop $(i, i)$. -/
def HasSelfLoops (G : Digraph V) : Prop :=
  ∀ i : V, G.Adj i i

lemma hasSelfLoops_def (G : Digraph V) : HasSelfLoops G = ∀ i : V, G.Adj i i := by rfl

@[simp]
theorem hasSelfLoops_iff {G : Digraph V} : HasSelfLoops G ↔ ∀ i : V, G.Adj i i := by rfl

/-- Weight compatibility with directed graph $G$: $p_{ij} \ge 0$ for all $i, j$, and
$p_{ij} > 0$ if and only if there is a directed edge from $j$ to $i$ (`G.Adj j i`). -/
def IsCompatibleWeight (G : Digraph V) (P : Matrix V V ℝ) : Prop :=
  ∀ i j : V, 0 ≤ P i j ∧ (0 < P i j ↔ G.Adj j i)

lemma isCompatibleWeight_def (G : Digraph V) (P : Matrix V V ℝ) :
    IsCompatibleWeight G P = ∀ i j : V, 0 ≤ P i j ∧ (0 < P i j ↔ G.Adj j i) := by rfl

@[simp]
theorem isCompatibleWeight_iff {G : Digraph V} {P : Matrix V V ℝ} :
    IsCompatibleWeight G P ↔ ∀ i j : V, 0 ≤ P i j ∧ (0 < P i j ↔ G.Adj j i) := by rfl

theorem IsCompatibleWeight.nonneg {G : Digraph V} {P : Matrix V V ℝ}
    (hP : IsCompatibleWeight G P) (i j : V) : 0 ≤ P i j :=
  (hP i j).1

theorem IsCompatibleWeight.pos_iff {G : Digraph V} {P : Matrix V V ℝ}
    (hP : IsCompatibleWeight G P) (i j : V) : 0 < P i j ↔ G.Adj j i :=
  (hP i j).2

theorem IsCompatibleWeight.eq_zero_of_not_adj {G : Digraph V} {P : Matrix V V ℝ}
    (hP : IsCompatibleWeight G P) {i j : V} (hadj : ¬ G.Adj j i) : P i j = 0 :=
  le_antisymm (not_lt.mp ((hP i j).2.not.mpr hadj)) (hP i j).1

/-- Time-varying link delays vanish on self-edges ($\tau_{ii}(k) = 0$) and are uniformly bounded
by $\bar{\tau} \in \mathbb{N}$. -/
def IsBoundedDelay (τ : ℕ → V → V → ℕ) (τbar : ℕ) : Prop :=
  (∀ k : ℕ, ∀ i : V, τ k i i = 0) ∧ (∀ k : ℕ, ∀ i j : V, τ k i j ≤ τbar)

lemma isBoundedDelay_def (τ : ℕ → V → V → ℕ) (τbar : ℕ) :
    IsBoundedDelay τ τbar =
      ((∀ k : ℕ, ∀ i : V, τ k i i = 0) ∧ (∀ k : ℕ, ∀ i j : V, τ k i j ≤ τbar)) := by rfl

@[simp]
theorem isBoundedDelay_iff {τ : ℕ → V → V → ℕ} {τbar : ℕ} :
    IsBoundedDelay τ τbar ↔
      (∀ k : ℕ, ∀ i : V, τ k i i = 0) ∧ (∀ k : ℕ, ∀ i j : V, τ k i j ≤ τbar) := by rfl

/-- Fixed link delays vanish on self-edges ($\tau_{ii} = 0$) and satisfy
$\tau_{ij} \le \bar{\tau}$. -/
def IsBoundedFixedDelay (τ : V → V → ℕ) (τbar : ℕ) : Prop :=
  (∀ i : V, τ i i = 0) ∧ (∀ i j : V, τ i j ≤ τbar)

lemma isBoundedFixedDelay_def (τ : V → V → ℕ) (τbar : ℕ) :
    IsBoundedFixedDelay τ τbar =
      ((∀ i : V, τ i i = 0) ∧ (∀ i j : V, τ i j ≤ τbar)) := by rfl

@[simp]
theorem isBoundedFixedDelay_iff {τ : V → V → ℕ} {τbar : ℕ} :
    IsBoundedFixedDelay τ τbar ↔
      (∀ i : V, τ i i = 0) ∧ (∀ i j : V, τ i j ≤ τbar) := by rfl

theorem IsBoundedFixedDelay.isBoundedDelay {τ : V → V → ℕ} {τbar : ℕ}
    (hτ : IsBoundedFixedDelay τ τbar) : IsBoundedDelay (fun _ ↦ τ) τbar :=
  ⟨fun _ ↦ hτ.1, fun _ ↦ hτ.2⟩

/-- Fixed-delay consensus network assumptions: strongly connected digraph $G$ with self-loops,
compatible row-stochastic weight matrix $P$, and uniformly bounded fixed delays $\tau$. -/
def IsConsensusSetup [Fintype V] [DecidableEq V]
    (G : Digraph V) (P : Matrix V V ℝ) (τ : V → V → ℕ) (τbar : ℕ) : Prop :=
  G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ Matrix.rowStochastic ℝ V ∧
    IsCompatibleWeight G P ∧ IsBoundedFixedDelay τ τbar

lemma isConsensusSetup_def [Fintype V] [DecidableEq V]
    (G : Digraph V) (P : Matrix V V ℝ) (τ : V → V → ℕ) (τbar : ℕ) :
    IsConsensusSetup G P τ τbar =
      (G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ Matrix.rowStochastic ℝ V ∧
        IsCompatibleWeight G P ∧ IsBoundedFixedDelay τ τbar) := by rfl

@[simp]
theorem isConsensusSetup_iff [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ} :
    IsConsensusSetup G P τ τbar ↔
      G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ Matrix.rowStochastic ℝ V ∧
        IsCompatibleWeight G P ∧ IsBoundedFixedDelay τ τbar := by rfl

/-- Time-varying delay consensus network assumptions: strongly connected digraph $G$ with
self-loops, compatible row-stochastic weight matrix $P$, and uniformly bounded time-varying
delays $\tau$. -/
def IsTimeVaryingConsensusSetup [Fintype V] [DecidableEq V]
    (G : Digraph V) (P : Matrix V V ℝ) (τ : ℕ → V → V → ℕ) (τbar : ℕ) : Prop :=
  G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ Matrix.rowStochastic ℝ V ∧
    IsCompatibleWeight G P ∧ IsBoundedDelay τ τbar

lemma isTimeVaryingConsensusSetup_def [Fintype V] [DecidableEq V]
    (G : Digraph V) (P : Matrix V V ℝ) (τ : ℕ → V → V → ℕ) (τbar : ℕ) :
    IsTimeVaryingConsensusSetup G P τ τbar =
      (G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ Matrix.rowStochastic ℝ V ∧
        IsCompatibleWeight G P ∧ IsBoundedDelay τ τbar) := by rfl

@[simp]
theorem isTimeVaryingConsensusSetup_iff [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ} :
    IsTimeVaryingConsensusSetup G P τ τbar ↔
      G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ Matrix.rowStochastic ℝ V ∧
        IsCompatibleWeight G P ∧ IsBoundedDelay τ τbar := by rfl

theorem IsConsensusSetup.toTimeVarying [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (h : IsConsensusSetup G P τ τbar) :
    IsTimeVaryingConsensusSetup G P (fun _ ↦ τ) τbar :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.isBoundedDelay⟩

/-- Ratio-consensus network assumptions: strongly connected digraph $G$ with self-loops,
compatible column-stochastic weight matrix $P$, and uniformly bounded fixed delays $\tau$. -/
def IsRatioConsensusSetup [Fintype V] [DecidableEq V]
    (G : Digraph V) (P : Matrix V V ℝ) (τ : V → V → ℕ) (τbar : ℕ) : Prop :=
  G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ Matrix.colStochastic ℝ V ∧
    IsCompatibleWeight G P ∧ IsBoundedFixedDelay τ τbar

lemma isRatioConsensusSetup_def [Fintype V] [DecidableEq V]
    (G : Digraph V) (P : Matrix V V ℝ) (τ : V → V → ℕ) (τbar : ℕ) :
    IsRatioConsensusSetup G P τ τbar =
      (G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ Matrix.colStochastic ℝ V ∧
        IsCompatibleWeight G P ∧ IsBoundedFixedDelay τ τbar) := by rfl

@[simp]
theorem isRatioConsensusSetup_iff [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ} :
    IsRatioConsensusSetup G P τ τbar ↔
      G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ Matrix.colStochastic ℝ V ∧
        IsCompatibleWeight G P ∧ IsBoundedFixedDelay τ τbar := by rfl

/-- Average-consensus network assumptions: strongly connected digraph $G$ with self-loops,
compatible doubly stochastic weight matrix $P$, and uniformly bounded fixed delays $\tau$. -/
def IsAverageConsensusSetup [Fintype V] [DecidableEq V]
    (G : Digraph V) (P : Matrix V V ℝ) (τ : V → V → ℕ) (τbar : ℕ) : Prop :=
  G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ doublyStochastic ℝ V ∧
    IsCompatibleWeight G P ∧ IsBoundedFixedDelay τ τbar

lemma isAverageConsensusSetup_def [Fintype V] [DecidableEq V]
    (G : Digraph V) (P : Matrix V V ℝ) (τ : V → V → ℕ) (τbar : ℕ) :
    IsAverageConsensusSetup G P τ τbar =
      (G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ doublyStochastic ℝ V ∧
        IsCompatibleWeight G P ∧ IsBoundedFixedDelay τ τbar) := by rfl

@[simp]
theorem isAverageConsensusSetup_iff [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ} :
    IsAverageConsensusSetup G P τ τbar ↔
      G.IsStronglyConnected ∧ HasSelfLoops G ∧ P ∈ doublyStochastic ℝ V ∧
        IsCompatibleWeight G P ∧ IsBoundedFixedDelay τ τbar := by rfl

theorem IsAverageConsensusSetup.toConsensusSetup [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (h : IsAverageConsensusSetup G P τ τbar) :
    IsConsensusSetup G P τ τbar :=
  ⟨h.1, h.2.1, (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp h.2.2.1).1,
    h.2.2.2.1, h.2.2.2.2⟩

theorem IsAverageConsensusSetup.toRatioConsensusSetup [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (h : IsAverageConsensusSetup G P τ τbar) :
    IsRatioConsensusSetup G P τ τbar :=
  ⟨h.1, h.2.1, (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp h.2.2.1).2,
    h.2.2.2.1, h.2.2.2.2⟩

end GraphAndDelays

section ConsensusDynamics

variable {V : Type*}

private def delayedConsensusNat [Fintype V]
    (P : Matrix V V ℝ) (τ : ℕ → V → V → ℕ) (xInit : ℕ → V → ℝ) : ℕ → V → ℝ
  | 0 => xInit 0
  | k + 1 => fun i ↦ ∑ j : V, P i j *
      if τ k i j ≤ k then delayedConsensusNat P τ xInit (k - τ k i j) j
      else xInit (τ k i j - k) j

/-- State trajectory $x(t) \in \mathbb{R}^V$ ($t \in \mathbb{Z}$) generated by the delayed
linear consensus iteration with initial buffer `xInit r i` at $t = -r$ ($r \in \mathbb{N}$):
$$x_i(k+1) = \sum_{j \in V} p_{ij} x_j(k - \tau_{ij}(k)) \quad (k \ge 0).$$ -/
def delayedConsensusSeq [Fintype V]
    (P : Matrix V V ℝ) (τ : ℕ → V → V → ℕ) (xInit : ℕ → V → ℝ) (t : ℤ) (i : V) : ℝ :=
  if 0 ≤ t then delayedConsensusNat P τ xInit t.toNat i else xInit (-t).toNat i

@[simp]
theorem delayedConsensusSeq_neg_ofNat [Fintype V]
    (P : Matrix V V ℝ) (τ : ℕ → V → V → ℕ) (xInit : ℕ → V → ℝ) (r : ℕ) (i : V) :
    delayedConsensusSeq P τ xInit (-(r : ℤ)) i = xInit r i := by
  unfold delayedConsensusSeq
  by_cases hr : r = 0
  · subst hr
    simp [delayedConsensusNat]
  · have hlt : (-(r : ℤ)) < 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt))]
    have htoNat : (-(-(r : ℤ))).toNat = r := by omega
    rw [htoNat]

@[simp]
theorem delayedConsensusSeq_zero [Fintype V]
    (P : Matrix V V ℝ) (τ : ℕ → V → V → ℕ) (xInit : ℕ → V → ℝ) (i : V) :
    delayedConsensusSeq P τ xInit 0 i = xInit 0 i := by
  simpa using delayedConsensusSeq_neg_ofNat P τ xInit 0 i

@[simp]
theorem delayedConsensusSeq_succ [Fintype V]
    (P : Matrix V V ℝ) (τ : ℕ → V → V → ℕ) (xInit : ℕ → V → ℝ) (k : ℕ) (i : V) :
    delayedConsensusSeq P τ xInit ((k : ℤ) + 1) i =
      ∑ j : V, P i j * delayedConsensusSeq P τ xInit ((k : ℤ) - (τ k i j : ℤ)) j := by
  have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast]
  simp only [delayedConsensusSeq, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
    delayedConsensusNat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  by_cases hle : τ k i j ≤ k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    have hdiff : (0 : ℤ) ≤ (k : ℤ) - (τ k i j : ℤ) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiff h)]
    have htoNat : ((k : ℤ) - (τ k i j : ℤ)).toNat = k - τ k i j := by omega
    rw [htoNat]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
    have hlt : (k : ℤ) - (τ k i j : ℤ) < 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt))]
    have htoNat : (-((k : ℤ) - (τ k i j : ℤ))).toNat = τ k i j - k := by omega
    rw [htoNat]

/-- State trajectory generated by the fixed-delay linear consensus update rule. -/
def fixedDelayConsensusSeq [Fintype V]
    (P : Matrix V V ℝ) (τ : V → V → ℕ) (xInit : ℕ → V → ℝ) : ℤ → V → ℝ :=
  delayedConsensusSeq P (fun _ ↦ τ) xInit

lemma fixedDelayConsensusSeq_def [Fintype V]
    (P : Matrix V V ℝ) (τ : V → V → ℕ) (xInit : ℕ → V → ℝ) :
    fixedDelayConsensusSeq P τ xInit = delayedConsensusSeq P (fun _ ↦ τ) xInit := by rfl

@[simp]
theorem fixedDelayConsensusSeq_neg_ofNat [Fintype V]
    (P : Matrix V V ℝ) (τ : V → V → ℕ) (xInit : ℕ → V → ℝ) (r : ℕ) (i : V) :
    fixedDelayConsensusSeq P τ xInit (-(r : ℤ)) i = xInit r i :=
  delayedConsensusSeq_neg_ofNat P (fun _ ↦ τ) xInit r i

@[simp]
theorem fixedDelayConsensusSeq_zero [Fintype V]
    (P : Matrix V V ℝ) (τ : V → V → ℕ) (xInit : ℕ → V → ℝ) (i : V) :
    fixedDelayConsensusSeq P τ xInit 0 i = xInit 0 i :=
  delayedConsensusSeq_zero P (fun _ ↦ τ) xInit i

@[simp]
theorem fixedDelayConsensusSeq_succ [Fintype V]
    (P : Matrix V V ℝ) (τ : V → V → ℕ) (xInit : ℕ → V → ℝ) (k : ℕ) (i : V) :
    fixedDelayConsensusSeq P τ xInit ((k : ℤ) + 1) i =
      ∑ j : V, P i j * fixedDelayConsensusSeq P τ xInit ((k : ℤ) - (τ i j : ℤ)) j :=
  delayedConsensusSeq_succ P (fun _ ↦ τ) xInit k i

/-- Constant pre-history initialization $x(-r) = x(0)$ for $r \in \mathbb{N}$. -/
def constPastInit (x0 : V → ℝ) : ℕ → V → ℝ := fun _ i ↦ x0 i

@[simp]
theorem constPastInit_apply (x0 : V → ℝ) (r : ℕ) (i : V) :
    constPastInit x0 r i = x0 i := by rfl

/-- Zero pre-history initialization ($x(0) = x_0$ and $x(-r) = 0$ for $r \ge 1$), modeling no
packets in transit prior to time $0$. -/
def zeroPastInit (x0 : V → ℝ) : ℕ → V → ℝ := fun r i ↦ if r = 0 then x0 i else 0

@[simp]
theorem zeroPastInit_zero (x0 : V → ℝ) (i : V) : zeroPastInit x0 0 i = x0 i := by rfl

@[simp]
theorem zeroPastInit_succ (x0 : V → ℝ) (r : ℕ) (i : V) : zeroPastInit x0 (r + 1) i = 0 := by rfl

/-- All-ones vector $\mathbf{1}_V$ used as initial auxiliary weight vector in ratio consensus. -/
def unitInit (V : Type*) : V → ℝ := fun _ ↦ 1

@[simp]
theorem unitInit_apply (V : Type*) (i : V) : unitInit V i = 1 := by rfl

/-- Ratio consensus trajectory $\mu_j(k) := x_j(k) / w_j(k)$ formed from two fixed-delay
iterations initialized with `zeroPastInit x0` and `zeroPastInit (unitInit V)`. -/
noncomputable def ratioConsensusSeq [Fintype V]
    (P : Matrix V V ℝ) (τ : V → V → ℕ) (x0 : V → ℝ) (k : ℕ) (j : V) : ℝ :=
  fixedDelayConsensusSeq P τ (zeroPastInit x0) (k : ℤ) j /
    fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k : ℤ) j

lemma ratioConsensusSeq_def [Fintype V]
    (P : Matrix V V ℝ) (τ : V → V → ℕ) (x0 : V → ℝ) (k : ℕ) (j : V) :
    ratioConsensusSeq P τ x0 k j =
      fixedDelayConsensusSeq P τ (zeroPastInit x0) (k : ℤ) j /
        fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k : ℤ) j := by rfl

/-- Consensus property: for every initial condition $x_0 \in \mathbb{R}^V$, there exists a common
limit $\alpha \in \mathbb{R}$ such that every agent converges to $\alpha$ as $k \to \infty$. -/
def AchievesConsensus [Fintype V] (P : Matrix V V ℝ) (τ : V → V → ℕ) : Prop :=
  ∀ x0 : V → ℝ, ∃ α : ℝ, ∀ i : V,
    Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ (constPastInit x0) k i) atTop (𝓝 α)

lemma achievesConsensus_def [Fintype V] (P : Matrix V V ℝ) (τ : V → V → ℕ) :
    AchievesConsensus P τ =
      (∀ x0 : V → ℝ, ∃ α : ℝ, ∀ i : V,
        Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ (constPastInit x0) k i) atTop (𝓝 α)) := by
  rfl

/-- Average consensus property for a distributed protocol: for every initial condition
$x_0 \in \mathbb{R}^V$, every agent trajectory converges asymptotically to
$\frac{1}{|V|} \sum_{j \in V} x_0(j)$. -/
def AchievesAverageConsensus [Fintype V] (protocol : (V → ℝ) → ℕ → V → ℝ) : Prop :=
  ∀ x0 : V → ℝ, ∀ i : V,
    Tendsto (fun k : ℕ ↦ protocol x0 k i) atTop
      (𝓝 ((∑ j : V, x0 j) / (Fintype.card V : ℝ)))

lemma achievesAverageConsensus_def [Fintype V] (protocol : (V → ℝ) → ℕ → V → ℝ) :
    AchievesAverageConsensus protocol =
      (∀ x0 : V → ℝ, ∀ i : V,
        Tendsto (fun k : ℕ ↦ protocol x0 k i) atTop
          (𝓝 ((∑ j : V, x0 j) / (Fintype.card V : ℝ)))) := by
  rfl

end ConsensusDynamics

noncomputable section HorizonExtrema

variable {V : Type*}

/-- Closed in-neighborhood $N_i^- \cup \{i\} = \{j \in V \mid (i, j) \in E \text{ or } j = i\}$. -/
def closedInNeighbors [Fintype V] [DecidableEq V] (G : Digraph V) (i : V) : Finset V :=
  by
    classical
    exact Finset.univ.filter (fun j ↦ G.Adj j i ∨ j = i)

theorem mem_closedInNeighbors_iff [Fintype V] [DecidableEq V]
    {G : Digraph V} {i j : V} :
    j ∈ closedInNeighbors G i ↔ G.Adj j i ∨ j = i := by
  classical
  simp [closedInNeighbors]

@[simp]
theorem self_mem_closedInNeighbors [Fintype V] [DecidableEq V]
    (G : Digraph V) (i : V) : i ∈ closedInNeighbors G i :=
  mem_closedInNeighbors_iff.mpr (Or.inr rfl)

theorem closedInNeighbors_nonempty [Fintype V] [DecidableEq V]
    (G : Digraph V) (i : V) : (closedInNeighbors G i).Nonempty :=
  ⟨i, self_mem_closedInNeighbors G i⟩

private def localHorizonSupport [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (i : V) : Finset (V × ℕ) :=
  closedInNeighbors G i ×ˢ Finset.Iic τbar

private theorem localHorizonSupport_nonempty [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (i : V) : (localHorizonSupport G τbar i).Nonempty :=
  (closedInNeighbors_nonempty G i).product Finset.nonempty_Iic

/-- Local horizon maximum over all closed in-neighbors $j \in N_i^- \cup \{i\}$ and past lags
$r \in \{0, 1, \dots, \bar{\tau}\}$ starting from step $k$. -/
def localHorizonMax [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) (i : V) : ℝ :=
  (localHorizonSupport G τbar i).sup' (localHorizonSupport_nonempty G τbar i)
    (fun p ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1)

theorem le_localHorizonMax [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) {i j : V}
    (hj : j ∈ closedInNeighbors G i) {r : ℕ} (hr : r ≤ τbar) :
    x ((k : ℤ) - (r : ℤ)) j ≤ localHorizonMax G τbar x k i := by
  unfold localHorizonMax
  exact Finset.le_sup' (f := fun p : V × ℕ ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1) (b := (j, r))
    (Finset.mem_product.mpr ⟨hj, Finset.mem_Iic.mpr hr⟩)

theorem localHorizonMax_le_iff [Fintype V] [DecidableEq V]
    {G : Digraph V} {τbar : ℕ} {x : ℤ → V → ℝ} {k : ℕ} {i : V} {b : ℝ} :
    localHorizonMax G τbar x k i ≤ b ↔
      ∀ j ∈ closedInNeighbors G i, ∀ r ≤ τbar, x ((k : ℤ) - (r : ℤ)) j ≤ b := by
  simp only [localHorizonMax, Finset.sup'_le_iff, localHorizonSupport, Finset.mem_product,
    Finset.mem_Iic, Prod.forall]
  exact ⟨fun h j hj r hr ↦ h j r ⟨hj, hr⟩, fun h j r ⟨hj, hr⟩ ↦ h j hj r hr⟩

/-- Local horizon minimum over all closed in-neighbors $j \in N_i^- \cup \{i\}$ and past lags
$r \in \{0, 1, \dots, \bar{\tau}\}$ starting from step $k$. -/
def localHorizonMin [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) (i : V) : ℝ :=
  (localHorizonSupport G τbar i).inf' (localHorizonSupport_nonempty G τbar i)
    (fun p ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1)

theorem localHorizonMin_le [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) {i j : V}
    (hj : j ∈ closedInNeighbors G i) {r : ℕ} (hr : r ≤ τbar) :
    localHorizonMin G τbar x k i ≤ x ((k : ℤ) - (r : ℤ)) j := by
  unfold localHorizonMin
  exact Finset.inf'_le (f := fun p : V × ℕ ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1) (b := (j, r))
    (Finset.mem_product.mpr ⟨hj, Finset.mem_Iic.mpr hr⟩)

theorem le_localHorizonMin_iff [Fintype V] [DecidableEq V]
    {G : Digraph V} {τbar : ℕ} {x : ℤ → V → ℝ} {k : ℕ} {i : V} {b : ℝ} :
    b ≤ localHorizonMin G τbar x k i ↔
      ∀ j ∈ closedInNeighbors G i, ∀ r ≤ τbar, b ≤ x ((k : ℤ) - (r : ℤ)) j := by
  simp only [localHorizonMin, Finset.le_inf'_iff, localHorizonSupport, Finset.mem_product,
    Finset.mem_Iic, Prod.forall]
  exact ⟨fun h j hj r hr ↦ h j r ⟨hj, hr⟩, fun h j r ⟨hj, hr⟩ ↦ h j hj r hr⟩

private def globalHorizonSupport [Fintype V] (τbar : ℕ) : Finset (V × ℕ) :=
  Finset.univ ×ˢ Finset.Iic τbar

private theorem globalHorizonSupport_nonempty [Fintype V] [Nonempty V] (τbar : ℕ) :
    (globalHorizonSupport (V := V) τbar).Nonempty :=
  Finset.univ_nonempty.product Finset.nonempty_Iic

/-- Global horizon maximum $M(k) := \max_{j \in V, r \in \{0, \dots, \bar{\tau}\}} x_j(k - r)$. -/
def horizonMax [Fintype V] [Nonempty V] (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) : ℝ :=
  (globalHorizonSupport (V := V) τbar).sup' (globalHorizonSupport_nonempty τbar)
    (fun p ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1)

theorem le_horizonMax [Fintype V] [Nonempty V]
    (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) (j : V) {r : ℕ} (hr : r ≤ τbar) :
    x ((k : ℤ) - (r : ℤ)) j ≤ horizonMax τbar x k := by
  unfold horizonMax
  exact Finset.le_sup' (f := fun p : V × ℕ ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1) (b := (j, r))
    (Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_Iic.mpr hr⟩)

theorem horizonMax_le_iff [Fintype V] [Nonempty V]
    {τbar : ℕ} {x : ℤ → V → ℝ} {k : ℕ} {b : ℝ} :
    horizonMax τbar x k ≤ b ↔ ∀ j : V, ∀ r ≤ τbar, x ((k : ℤ) - (r : ℤ)) j ≤ b := by
  simp only [horizonMax, Finset.sup'_le_iff, globalHorizonSupport, Finset.mem_product,
    Finset.mem_univ, Finset.mem_Iic, true_and, Prod.forall]

theorem exists_eq_horizonMax [Fintype V] [Nonempty V]
    (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) :
    ∃ j : V, ∃ r ≤ τbar, x ((k : ℤ) - (r : ℤ)) j = horizonMax τbar x k := by
  obtain ⟨p, hp, hpeq⟩ :=
    Finset.exists_mem_eq_sup' (globalHorizonSupport_nonempty (V := V) τbar)
      (fun p : V × ℕ ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1)
  rw [globalHorizonSupport, Finset.mem_product, Finset.mem_Iic] at hp
  exact ⟨p.1, p.2, hp.2, hpeq.symm⟩

@[simp]
theorem sup'_localHorizonMax_eq_horizonMax [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (localHorizonMax G τbar x k) = horizonMax τbar x k := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [localHorizonMax_le_iff]
    intro j _ r hr
    exact le_horizonMax τbar x k j hr
  · rw [horizonMax_le_iff]
    intro j r hr
    calc
      x ((k : ℤ) - (r : ℤ)) j ≤ localHorizonMax G τbar x k j :=
        le_localHorizonMax G τbar x k (self_mem_closedInNeighbors G j) hr
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (localHorizonMax G τbar x k) :=
        Finset.le_sup' (localHorizonMax G τbar x k) (Finset.mem_univ j)

/-- Global horizon minimum $m(k) := \min_{j \in V, r \in \{0, \dots, \bar{\tau}\}} x_j(k - r)$. -/
def horizonMin [Fintype V] [Nonempty V] (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) : ℝ :=
  (globalHorizonSupport (V := V) τbar).inf' (globalHorizonSupport_nonempty τbar)
    (fun p ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1)

theorem horizonMin_le [Fintype V] [Nonempty V]
    (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) (j : V) {r : ℕ} (hr : r ≤ τbar) :
    horizonMin τbar x k ≤ x ((k : ℤ) - (r : ℤ)) j := by
  unfold horizonMin
  exact Finset.inf'_le (f := fun p : V × ℕ ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1) (b := (j, r))
    (Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_Iic.mpr hr⟩)

theorem le_horizonMin_iff [Fintype V] [Nonempty V]
    {τbar : ℕ} {x : ℤ → V → ℝ} {k : ℕ} {b : ℝ} :
    b ≤ horizonMin τbar x k ↔ ∀ j : V, ∀ r ≤ τbar, b ≤ x ((k : ℤ) - (r : ℤ)) j := by
  simp only [horizonMin, Finset.le_inf'_iff, globalHorizonSupport, Finset.mem_product,
    Finset.mem_univ, Finset.mem_Iic, true_and, Prod.forall]

theorem exists_eq_horizonMin [Fintype V] [Nonempty V]
    (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) :
    ∃ j : V, ∃ r ≤ τbar, x ((k : ℤ) - (r : ℤ)) j = horizonMin τbar x k := by
  obtain ⟨p, hp, hpeq⟩ :=
    Finset.exists_mem_eq_inf' (globalHorizonSupport_nonempty (V := V) τbar)
      (fun p : V × ℕ ↦ x ((k : ℤ) - (p.2 : ℤ)) p.1)
  rw [globalHorizonSupport, Finset.mem_product, Finset.mem_Iic] at hp
  exact ⟨p.1, p.2, hp.2, hpeq.symm⟩

@[simp]
theorem inf'_localHorizonMin_eq_horizonMin [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (localHorizonMin G τbar x k) = horizonMin τbar x k := by
  apply le_antisymm
  · rw [le_horizonMin_iff]
    intro j r hr
    calc
      Finset.univ.inf' Finset.univ_nonempty (localHorizonMin G τbar x k) ≤
          localHorizonMin G τbar x k j :=
        Finset.inf'_le (localHorizonMin G τbar x k) (Finset.mem_univ j)
      _ ≤ x ((k : ℤ) - (r : ℤ)) j :=
        localHorizonMin_le G τbar x k (self_mem_closedInNeighbors G j) hr
  · rw [Finset.le_inf'_iff]
    intro i _
    rw [le_localHorizonMin_iff]
    intro j _ r hr
    exact horizonMin_le τbar x k j hr

/-- Instantaneous maximum network value $\max x(k) := \max_{i \in V} x_i(k)$. -/
def netMax [Fintype V] [Nonempty V] (x : ℤ → V → ℝ) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x (k : ℤ) i)

theorem le_netMax [Fintype V] [Nonempty V] (x : ℤ → V → ℝ) (k : ℕ) (i : V) :
    x (k : ℤ) i ≤ netMax x k :=
  Finset.le_sup' (fun j ↦ x (k : ℤ) j) (Finset.mem_univ i)

theorem netMax_le_iff [Fintype V] [Nonempty V] {x : ℤ → V → ℝ} {k : ℕ} {b : ℝ} :
    netMax x k ≤ b ↔ ∀ i : V, x (k : ℤ) i ≤ b := by
  simp [netMax]

theorem exists_eq_netMax [Fintype V] [Nonempty V] (x : ℤ → V → ℝ) (k : ℕ) :
    ∃ i : V, x (k : ℤ) i = netMax x k := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ x (k : ℤ) j)
  exact ⟨i, hi.symm⟩

/-- Instantaneous minimum network value $\min x(k) := \min_{i \in V} x_i(k)$. -/
def netMin [Fintype V] [Nonempty V] (x : ℤ → V → ℝ) (k : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x (k : ℤ) i)

theorem netMin_le [Fintype V] [Nonempty V] (x : ℤ → V → ℝ) (k : ℕ) (i : V) :
    netMin x k ≤ x (k : ℤ) i :=
  Finset.inf'_le (fun j ↦ x (k : ℤ) j) (Finset.mem_univ i)

theorem le_netMin_iff [Fintype V] [Nonempty V] {x : ℤ → V → ℝ} {k : ℕ} {b : ℝ} :
    b ≤ netMin x k ↔ ∀ i : V, b ≤ x (k : ℤ) i := by
  simp [netMin]

theorem exists_eq_netMin [Fintype V] [Nonempty V] (x : ℤ → V → ℝ) (k : ℕ) :
    ∃ i : V, x (k : ℤ) i = netMin x k := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ x (k : ℤ) j)
  exact ⟨i, hi.symm⟩

theorem netMax_le_horizonMax [Fintype V] [Nonempty V] (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) :
    netMax x k ≤ horizonMax τbar x k := by
  rw [netMax_le_iff]
  intro i
  simpa using le_horizonMax τbar x k i (Nat.zero_le τbar)

theorem horizonMin_le_netMin [Fintype V] [Nonempty V] (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) :
    horizonMin τbar x k ≤ netMin x k := by
  rw [le_netMin_iff]
  intro i
  simpa using horizonMin_le τbar x k i (Nat.zero_le τbar)

theorem horizonMin_le_horizonMax [Fintype V] [Nonempty V] (τbar : ℕ) (x : ℤ → V → ℝ) (k : ℕ) :
    horizonMin τbar x k ≤ horizonMax τbar x k :=
  le_trans (horizonMin_le_netMin τbar x k)
    (le_trans (netMin_le x k (Classical.arbitrary V))
      (le_trans (le_netMax x k (Classical.arbitrary V)) (netMax_le_horizonMax τbar x k)))

/-- Horizon reset period $T^* := D(1 + \bar{\tau}) + \bar{\tau}$, where $D$ is the directed
diameter of $G$ and $\bar{\tau}$ is the delay bound. -/
def horizonPeriod (G : Digraph V) (τbar : ℕ) : ℕ :=
  G.diam * (1 + τbar) + τbar

lemma horizonPeriod_def (G : Digraph V) (τbar : ℕ) :
    horizonPeriod G τbar = G.diam * (1 + τbar) + τbar := by rfl

end HorizonExtrema

noncomputable section MaxMinProtocols

variable {V : Type*}

/-- Maximum consensus iteration: holds node values constant within each $(\bar{\tau} + 1)$-step
epoch and updates every node to the maximum over its closed in-neighborhood at multiples of
$\bar{\tau} + 1$. -/
def mxpSeq [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) : ℕ → V → ℝ
  | 0 => z0
  | t + 1 => fun m ↦
      if (τbar + 1) ∣ (t + 1) then
        (closedInNeighbors G m).sup' (closedInNeighbors_nonempty G m)
          (fun j ↦ mxpSeq G τbar z0 t j)
      else
        mxpSeq G τbar z0 t m

@[simp]
theorem mxpSeq_zero [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) (m : V) :
    mxpSeq G τbar z0 0 m = z0 m := by rfl

theorem mxpSeq_succ [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) (t : ℕ) (m : V) :
    mxpSeq G τbar z0 (t + 1) m =
      if (τbar + 1) ∣ (t + 1) then
        (closedInNeighbors G m).sup' (closedInNeighbors_nonempty G m)
          (fun j ↦ mxpSeq G τbar z0 t j)
      else
        mxpSeq G τbar z0 t m := by rfl

/-- Minimum consensus iteration: holds node values constant within each $(\bar{\tau} + 1)$-step
epoch and updates every node to the minimum over its closed in-neighborhood at multiples of
$\bar{\tau} + 1$. -/
def mnpSeq [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) : ℕ → V → ℝ
  | 0 => y0
  | t + 1 => fun m ↦
      if (τbar + 1) ∣ (t + 1) then
        (closedInNeighbors G m).inf' (closedInNeighbors_nonempty G m)
          (fun j ↦ mnpSeq G τbar y0 t j)
      else
        mnpSeq G τbar y0 t m

@[simp]
theorem mnpSeq_zero [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) (m : V) :
    mnpSeq G τbar y0 0 m = y0 m := by rfl

theorem mnpSeq_succ [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) (t : ℕ) (m : V) :
    mnpSeq G τbar y0 (t + 1) m =
      if (τbar + 1) ∣ (t + 1) then
        (closedInNeighbors G m).inf' (closedInNeighbors_nonempty G m)
          (fun j ↦ mnpSeq G τbar y0 t j)
      else
        mnpSeq G τbar y0 t m := by rfl

/-- Initial network maximum $\max_{i \in V} z_0(i)$ of a vector $z_0 : V \to \mathbb{R}$. -/
def mxpInitMax [Fintype V] [Nonempty V] (z0 : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty z0

lemma mxpInitMax_def [Fintype V] [Nonempty V] (z0 : V → ℝ) :
    mxpInitMax z0 = Finset.univ.sup' Finset.univ_nonempty z0 := by rfl

theorem le_mxpInitMax [Fintype V] [Nonempty V] (z0 : V → ℝ) (i : V) :
    z0 i ≤ mxpInitMax z0 :=
  Finset.le_sup' z0 (Finset.mem_univ i)

theorem mxpInitMax_le_iff [Fintype V] [Nonempty V] {z0 : V → ℝ} {b : ℝ} :
    mxpInitMax z0 ≤ b ↔ ∀ i : V, z0 i ≤ b := by
  simp [mxpInitMax]

theorem exists_eq_mxpInitMax [Fintype V] [Nonempty V] (z0 : V → ℝ) :
    ∃ i : V, z0 i = mxpInitMax z0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z0
  exact ⟨i, hi.symm⟩

/-- Initial network minimum $\min_{i \in V} y_0(i)$ of a vector $y_0 : V \to \mathbb{R}$. -/
def mnpInitMin [Fintype V] [Nonempty V] (y0 : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty y0

lemma mnpInitMin_def [Fintype V] [Nonempty V] (y0 : V → ℝ) :
    mnpInitMin y0 = Finset.univ.inf' Finset.univ_nonempty y0 := by rfl

theorem mnpInitMin_le [Fintype V] [Nonempty V] (y0 : V → ℝ) (i : V) :
    mnpInitMin y0 ≤ y0 i :=
  Finset.inf'_le y0 (Finset.mem_univ i)

theorem le_mnpInitMin_iff [Fintype V] [Nonempty V] {y0 : V → ℝ} {b : ℝ} :
    b ≤ mnpInitMin y0 ↔ ∀ i : V, b ≤ y0 i := by
  simp [mnpInitMin]

theorem exists_eq_mnpInitMin [Fintype V] [Nonempty V] (y0 : V → ℝ) :
    ∃ i : V, y0 i = mnpInitMin y0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y0
  exact ⟨i, hi.symm⟩

/-- Horizon-initialized upper max-consensus estimate $\bar{\alpha}(j)$ obtained after one reset
window of length $T^*$ starting from epoch $j$, with each node initializing `MXP` from its local
$\bar{\tau}$-horizon maximum `localHorizonMax` (Eq. (2)). -/
def algo1EpochMax [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ mxpSeq G τbar (localHorizonMax G τbar x (j * horizonPeriod G τbar))
      (horizonPeriod G τbar) i)

lemma algo1EpochMax_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1EpochMax G τbar x j =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ mxpSeq G τbar (localHorizonMax G τbar x (j * horizonPeriod G τbar))
          (horizonPeriod G τbar) i) := by rfl

/-- Horizon-initialized lower min-consensus estimate $\underline{\alpha}(j)$ obtained after one
reset window of length $T^*$ starting from epoch $j$, with each node initializing `MNP` from its
local $\bar{\tau}$-horizon minimum `localHorizonMin` (Eq. (3)). -/
def algo1EpochMin [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ mnpSeq G τbar (localHorizonMin G τbar x (j * horizonPeriod G τbar))
      (horizonPeriod G τbar) i)

lemma algo1EpochMin_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1EpochMin G τbar x j =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ mnpSeq G τbar (localHorizonMin G τbar x (j * horizonPeriod G τbar))
          (horizonPeriod G τbar) i) := by rfl

/-- Horizon-initialized epoch spread $\beta(j) := \bar{\alpha}(j) - \underline{\alpha}(j)$ between
the upper and lower max-min consensus estimates at reset window $j$. -/
def algo1EpochSpread [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) : ℝ :=
  algo1EpochMax G τbar x j - algo1EpochMin G τbar x j

lemma algo1EpochSpread_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1EpochSpread G τbar x j = algo1EpochMax G τbar x j - algo1EpochMin G τbar x j := by rfl

/-- Finite-time termination predicate for the horizon-initialized single-consensus max-min stopping
rule: there exists a reset epoch $j$ completed by step $T_c$ whose spread satisfies
$\beta(j) < \rho$. -/
def Algo1TerminatesBy [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (ρ : ℝ) (Tc : ℕ) : Prop :=
  ∃ j : ℕ, (j + 1) * horizonPeriod G τbar ≤ Tc ∧ algo1EpochSpread G τbar x j < ρ

lemma algo1TerminatesBy_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (ρ : ℝ) (Tc : ℕ) :
    Algo1TerminatesBy G τbar x ρ Tc =
      (∃ j : ℕ, (j + 1) * horizonPeriod G τbar ≤ Tc ∧ algo1EpochSpread G τbar x j < ρ) := by rfl

/-- Finite-time joint termination predicate for horizon-initialized ratio average consensus: both
trajectories $x$ and $w$ satisfy the max-min spread criterion $\beta(j) < \rho$ at a common reset
epoch $j$ completed by step $T_c$. -/
def Algo2TerminatesBy [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x w : ℤ → V → ℝ) (ρ : ℝ) (Tc : ℕ) : Prop :=
  ∃ j : ℕ, (j + 1) * horizonPeriod G τbar ≤ Tc ∧
    algo1EpochSpread G τbar x j < ρ ∧ algo1EpochSpread G τbar w j < ρ

lemma algo2TerminatesBy_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x w : ℤ → V → ℝ) (ρ : ℝ) (Tc : ℕ) :
    Algo2TerminatesBy G τbar x w ρ Tc =
      (∃ j : ℕ, (j + 1) * horizonPeriod G τbar ≤ Tc ∧
        algo1EpochSpread G τbar x j < ρ ∧ algo1EpochSpread G τbar w j < ρ) := by rfl

/-- Literal instantaneous-reset upper max-consensus estimate (Algorithm 1, lines 6–7 & 22–23):
initializes `MXP` from the instantaneous state $x_v(j T^*)$ rather than the $\bar{\tau}$-horizon
maximum `localHorizonMax`. -/
def algo1InstantEpochMax [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ mxpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
      (horizonPeriod G τbar) i)

lemma algo1InstantEpochMax_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1InstantEpochMax G τbar x j =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ mxpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
          (horizonPeriod G τbar) i) := by rfl

/-- Literal instantaneous-reset lower min-consensus estimate (Algorithm 1, lines 6–7 & 22–23):
initializes `MNP` from the instantaneous state $x_v(j T^*)$ rather than `localHorizonMin`. -/
def algo1InstantEpochMin [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ mnpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
      (horizonPeriod G τbar) i)

lemma algo1InstantEpochMin_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1InstantEpochMin G τbar x j =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ mnpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
          (horizonPeriod G τbar) i) := by rfl

/-- Literal instantaneous-reset epoch spread between `algo1InstantEpochMax` and
`algo1InstantEpochMin`. -/
def algo1InstantEpochSpread [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) : ℝ :=
  algo1InstantEpochMax G τbar x j - algo1InstantEpochMin G τbar x j

lemma algo1InstantEpochSpread_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1InstantEpochSpread G τbar x j =
      algo1InstantEpochMax G τbar x j - algo1InstantEpochMin G τbar x j := by rfl

/-- Literal instantaneous-reset Algorithm 1 termination predicate (used to witness premature
termination when delayed in-transit packets lie outside the instantaneous state interval). -/
def Algo1InstantTerminatesBy [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (ρ : ℝ) (Tc : ℕ) : Prop :=
  ∃ j : ℕ, (j + 1) * horizonPeriod G τbar ≤ Tc ∧ algo1InstantEpochSpread G τbar x j < ρ

lemma algo1InstantTerminatesBy_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x : ℤ → V → ℝ) (ρ : ℝ) (Tc : ℕ) :
    Algo1InstantTerminatesBy G τbar x ρ Tc =
      (∃ j : ℕ, (j + 1) * horizonPeriod G τbar ≤ Tc ∧
        algo1InstantEpochSpread G τbar x j < ρ) := by rfl

/-- Literal instantaneous-reset Algorithm 2 joint termination predicate. -/
def Algo2InstantTerminatesBy [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x w : ℤ → V → ℝ) (ρ : ℝ) (Tc : ℕ) : Prop :=
  ∃ j : ℕ, (j + 1) * horizonPeriod G τbar ≤ Tc ∧
    algo1InstantEpochSpread G τbar x j < ρ ∧ algo1InstantEpochSpread G τbar w j < ρ

lemma algo2InstantTerminatesBy_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (x w : ℤ → V → ℝ) (ρ : ℝ) (Tc : ℕ) :
    Algo2InstantTerminatesBy G τbar x w ρ Tc =
      (∃ j : ℕ, (j + 1) * horizonPeriod G τbar ≤ Tc ∧
        algo1InstantEpochSpread G τbar x j < ρ ∧ algo1InstantEpochSpread G τbar w j < ρ) := by rfl

end MaxMinProtocols

end Papers.arxiv_1701_00021
