module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanmin Li, Yury Demidovich, Peter
   Richtárik, "Parallel AI Agent Collaboration as Graph-Structured Distributed Block
   Optimization", arXiv:2610.30074 (v1), https://arxiv.org/abs/2610.30074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Problem Formulation for Verified Proposal Integration

Core definitions and elementary API for Section 2 (`sec:model`) of
Hanmin Li, Yury Demidovich, and Peter Richtárik, *Parallel AI Agent Collaboration as
Graph-Structured Distributed Block Optimization* (`arXiv:2610.30074v1`).

## Main declarations

- **Objective quantities** (eq. (1)): `optVal`, `objGap`, `blockMin`, `blockImprove`.
- **Dependency structure** (Assumption 1, eq. (2)): `FactorDecomposition`,
  `FactorDecomposition.inducedGraph`, `FactorDecomposition.IsDependencyCertificate`.
- **Matchings and verified proposals** (eqs. (4), (6), (12)): `IsMatching`, `Matching`,
  `singletonGain`, `applyProposals`, `restrictMatching`, `indepSetScore`,
  `totalSingletonGain`, `interactionSurplus`.

## Source correspondence

- `main.tex` (`sec:model`, eqs. (1)--(4), (6), (12)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_30074

open Finset

/-! ### 1. Blocks, Objective, Global Gap, and Single-Block Improvement -/

section Objective

variable {B : Type*} {X : B → Type*}

/-- The global minimum loss $F^\star = \min_{x \in \mathcal{X}} F(x)$ over the finite nonempty
product search space $\mathcal{X} = \prod_{b} \mathcal{X}_b$ (eq. (1)). -/
noncomputable def optVal [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) : ℝ :=
  let _ := Classical.decEq B
  let _ : Fintype (∀ b, X b) := Pi.instFintype
  let _ : Nonempty (∀ b, X b) := Classical.nonempty_pi.mpr inferInstance
  Finset.univ.inf' Finset.univ_nonempty F

theorem optVal_def [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) :
    optVal F =
      let _ := Classical.decEq B
      let _ : Fintype (∀ b, X b) := Pi.instFintype
      let _ : Nonempty (∀ b, X b) := Classical.nonempty_pi.mpr inferInstance
      Finset.univ.inf' Finset.univ_nonempty F := by
  rfl

theorem optVal_le [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) : optVal F ≤ F x := by
  rw [optVal_def]
  let _ := Classical.decEq B
  let _ : Fintype (∀ b, X b) := Pi.instFintype
  let _ : Nonempty (∀ b, X b) := Classical.nonempty_pi.mpr inferInstance
  exact Finset.inf'_le F (mem_univ x)

theorem le_optVal_iff [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (c : ℝ) : c ≤ optVal F ↔ ∀ x, c ≤ F x := by
  rw [optVal_def]
  let _ := Classical.decEq B
  let _ : Fintype (∀ b, X b) := Pi.instFintype
  let _ : Nonempty (∀ b, X b) := Classical.nonempty_pi.mpr inferInstance
  rw [Finset.le_inf'_iff]
  simp only [mem_univ, forall_true_left]

theorem exists_eq_optVal [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) : ∃ x : ∀ b, X b, F x = optVal F := by
  rw [optVal_def]
  let _ := Classical.decEq B
  let _ : Fintype (∀ b, X b) := Pi.instFintype
  let _ : Nonempty (∀ b, X b) := Classical.nonempty_pi.mpr inferInstance
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (∀ b, X b)))
    Finset.univ_nonempty F
  exact ⟨x, hx.symm⟩

theorem optVal_eq_sInf [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) : optVal F = sInf (Set.range F) := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_optVal F
  apply le_antisymm
  · refine le_csInf ⟨F x₀, x₀, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact optVal_le F x
  · rw [← hx₀]
    exact csInf_le ⟨optVal F, by rintro _ ⟨x, rfl⟩; exact optVal_le F x⟩ ⟨x₀, rfl⟩

/-- The global objective gap $\Delta(x) = F(x) - F^\star$ (eq. (1)). -/
noncomputable def objGap [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) : ℝ :=
  F x - optVal F

theorem objGap_def [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) : objGap F x = F x - optVal F := by
  rfl

theorem objGap_nonneg [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) : 0 ≤ objGap F x :=
  sub_nonneg.mpr (optVal_le F x)

theorem objGap_sub_objGap [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x y : ∀ b, X b) :
    objGap F x - objGap F y = F x - F y := by
  simp [objGap_def]

theorem objGap_eq_zero_iff [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) :
    objGap F x = 0 ↔ F x = optVal F := by
  rw [objGap_def, sub_eq_zero]

/-- The minimum objective value achievable by modifying block `b` alone:
$\min_{y \in \mathcal{X}_b} F(x_{-b}, y)$. -/
noncomputable def blockMin [DecidableEq B] {b : B} [Fintype (X b)] [Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun y : X b ↦ F (Function.update x b y))

theorem blockMin_def [DecidableEq B] {b : B} [Fintype (X b)] [Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) :
    blockMin (b := b) F x =
      Finset.univ.inf' Finset.univ_nonempty (fun y : X b ↦ F (Function.update x b y)) := by
  rfl

theorem blockMin_le [DecidableEq B] {b : B} [Fintype (X b)] [Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (y : X b) :
    blockMin (b := b) F x ≤ F (Function.update x b y) := by
  rw [blockMin_def]
  exact Finset.inf'_le (f := fun y : X b ↦ F (Function.update x b y)) (mem_univ y)

theorem exists_eq_blockMin [DecidableEq B] {b : B} [Fintype (X b)] [Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) :
    ∃ y : X b, F (Function.update x b y) = blockMin (b := b) F x := by
  rw [blockMin_def]
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun y : X b ↦ F (Function.update x b y))
  exact ⟨y, hy.symm⟩

/-- The largest improvement obtainable by modifying block `b` alone:
$D_b(x) = F(x) - \min_{y \in \mathcal{X}_b} F(x_{-b}, y)$ (eq. (1)). -/
noncomputable def blockImprove [DecidableEq B] (b : B) [Fintype (X b)] [Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) : ℝ :=
  F x - blockMin (b := b) F x

theorem blockImprove_def [DecidableEq B] (b : B) [Fintype (X b)] [Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) :
    blockImprove b F x = F x - blockMin (b := b) F x := by
  rfl

theorem blockImprove_nonneg [DecidableEq B] (b : B) [Fintype (X b)] [Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) : 0 ≤ blockImprove b F x := by
  have h := blockMin_le (b := b) F x (x b)
  rw [Function.update_eq_self] at h
  rw [blockImprove_def]
  exact sub_nonneg.mpr h

theorem le_blockImprove [DecidableEq B] (b : B) [Fintype (X b)] [Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (y : X b) :
    F x - F (Function.update x b y) ≤ blockImprove b F x := by
  rw [blockImprove_def]
  exact sub_le_sub_left (blockMin_le (b := b) F x y) (F x)

theorem blockImprove_le_objGap [Fintype B] [DecidableEq B] [∀ b, Fintype (X b)]
    [∀ b, Nonempty (X b)] (b : B) (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) :
    blockImprove b F x ≤ objGap F x := by
  obtain ⟨y, hy⟩ := exists_eq_blockMin (b := b) F x
  rw [blockImprove_def, objGap_def, ← hy]
  exact sub_le_sub_left (optVal_le F (Function.update x b y)) (F x)

end Objective

/-! ### 2. Factor Decomposition and Dependency Certificates (Assumption 1) -/

section Dependency

variable {B : Type*} {X : B → Type*}

/-- Assumption 1 (`ass:structure`, Dependency Structure, eq. (2)):
a decomposition $F(x) = \sum_{a \in A} \ell_a(x_{N(a)})$ where each factor $\ell_a$ depends
only on the blocks in its known scope $N(a) \subseteq B$. -/
structure FactorDecomposition (X : B → Type*) (A : Type*) [Fintype A]
    (F : (∀ b, X b) → ℝ) where
  /-- Known block scope $N(a) \subseteq B$ of each objective factor $a$. -/
  scope : A → Finset B
  /-- Local factor $\ell_a$ depending only on the coordinates in `scope a`. -/
  factor : ∀ a : A, ((b : scope a) → X b) → ℝ
  /-- Exact additive decomposition $F(x) = \sum_a \ell_a(x_{N(a)})$. -/
  sum_eq : ∀ x : ∀ b, X b, F x = ∑ a : A, factor a (fun b ↦ x b.1)

namespace FactorDecomposition

variable {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ}

/-- The dependency graph $G$ induced by a factor decomposition: two distinct blocks are adjacent
whenever some objective factor depends on both. -/
def inducedGraph (d : FactorDecomposition X A F) : SimpleGraph B where
  Adj b c := b ≠ c ∧ ∃ a : A, b ∈ d.scope a ∧ c ∈ d.scope a
  symm := ⟨fun _ _ ⟨hne, a, hb, hc⟩ ↦ ⟨hne.symm, a, hc, hb⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem inducedGraph_adj (d : FactorDecomposition X A F) (b c : B) :
    d.inducedGraph.Adj b c ↔ b ≠ c ∧ ∃ a : A, b ∈ d.scope a ∧ c ∈ d.scope a :=
  Iff.rfl

/-- A graph `G` is a valid *dependency certificate* for `d` if it conservatively encodes all
pairwise factor dependencies: `d.inducedGraph ≤ G`. -/
def IsDependencyCertificate (d : FactorDecomposition X A F) (G : SimpleGraph B) : Prop :=
  d.inducedGraph ≤ G

theorem isDependencyCertificate_def (d : FactorDecomposition X A F) (G : SimpleGraph B) :
    d.IsDependencyCertificate G ↔ d.inducedGraph ≤ G :=
  Iff.rfl

theorem isDependencyCertificate_inducedGraph (d : FactorDecomposition X A F) :
    d.IsDependencyCertificate d.inducedGraph :=
  le_rfl

theorem IsDependencyCertificate.mono {d : FactorDecomposition X A F} {G₁ G₂ : SimpleGraph B}
    (h : d.IsDependencyCertificate G₁) (hle : G₁ ≤ G₂) : d.IsDependencyCertificate G₂ :=
  le_trans h hle

theorem IsDependencyCertificate.adj_of_mem_scope {d : FactorDecomposition X A F}
    {G : SimpleGraph B} (hcert : d.IsDependencyCertificate G) {a : A} {b c : B}
    (hbc : b ≠ c) (hb : b ∈ d.scope a) (hc : c ∈ d.scope a) : G.Adj b c :=
  hcert ⟨hbc, a, hb, hc⟩

/-- In any independent set $J$ of a valid dependency certificate $G$, every factor scope $N(a)$
meets $J$ in at most one block. -/
theorem IsDependencyCertificate.eq_of_mem_scope_and_indep {d : FactorDecomposition X A F}
    {G : SimpleGraph B} (hcert : d.IsDependencyCertificate G) {J : Set B}
    (hJ : G.IsIndepSet J) {a : A} {b c : B}
    (hb : b ∈ d.scope a) (hc : c ∈ d.scope a) (hbJ : b ∈ J) (hcJ : c ∈ J) : b = c := by
  by_contra hne
  exact hJ hbJ hcJ hne (hcert.adj_of_mem_scope hne hb hc)

theorem IsDependencyCertificate.card_scope_inter_le_one [DecidableEq B]
    {d : FactorDecomposition X A F} {G : SimpleGraph B} (hcert : d.IsDependencyCertificate G)
    {J : Finset B} (hJ : G.IsIndepSet (J : Set B)) (a : A) :
    (d.scope a ∩ J).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun b hb c hc ↦ ?_
  rw [mem_inter] at hb hc
  exact hcert.eq_of_mem_scope_and_indep hJ hb.1 hc.1 hb.2 hc.2

end FactorDecomposition

end Dependency

/-! ### 3. Agent--Block Matchings, Verified Gains, Proposals, and Surplus -/

section Matchings

variable {I B : Type*} {X : B → Type*}

/-- An assignment $\mathcal{M} \subseteq I \times B$ is a matching: each agent is assigned to
at most one block, and each block is assigned to at most one agent. -/
def IsMatching (M : Finset (I × B)) : Prop :=
  (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p.1 = q.1)

theorem isMatching_def (M : Finset (I × B)) :
    IsMatching M ↔
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p.1 = q.1) :=
  Iff.rfl

instance instDecidableIsMatching [DecidableEq I] [DecidableEq B] (M : Finset (I × B)) :
    Decidable (IsMatching M) :=
  decidable_of_iff _ (isMatching_def M).symm

theorem isMatching_empty : IsMatching (∅ : Finset (I × B)) := by
  simp [isMatching_def]

theorem isMatching_singleton (p : I × B) : IsMatching ({p} : Finset (I × B)) := by
  simp [isMatching_def]

theorem IsMatching.snd_eq_of_fst_eq {M : Finset (I × B)} (hM : IsMatching M)
    {p q : I × B} (hp : p ∈ M) (hq : q ∈ M) (h : p.1 = q.1) : p.2 = q.2 :=
  hM.1 p hp q hq h

theorem IsMatching.fst_eq_of_snd_eq {M : Finset (I × B)} (hM : IsMatching M)
    {p q : I × B} (hp : p ∈ M) (hq : q ∈ M) (h : p.2 = q.2) : p.1 = q.1 :=
  hM.2 p hp q hq h

theorem IsMatching.subset {M S : Finset (I × B)} (hM : IsMatching M) (hSM : S ⊆ M) :
    IsMatching S :=
  ⟨fun p hp q hq ↦ hM.1 p (hSM hp) q (hSM hq),
   fun p hp q hq ↦ hM.2 p (hSM hp) q (hSM hq)⟩

theorem IsMatching.filter {M : Finset (I × B)} (hM : IsMatching M) (P : I × B → Prop)
    [DecidablePred P] : IsMatching (M.filter P) :=
  hM.subset (Finset.filter_subset P M)

/-- The finite type $\mathfrak{M}$ of agent--block matchings. -/
abbrev Matching (I B : Type*) := {M : Finset (I × B) // IsMatching M}

/-- The verified singleton gain $g_{ib} = F(x) - F(x_{-b}, y)$ of replacing block $b$ by $y$
against the base artifact $x$ (eq. (4)). -/
def singletonGain [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (y : X b) : ℝ :=
  F x - F (Function.update x b y)

theorem singletonGain_def [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (y : X b) :
    singletonGain F x b y = F x - F (Function.update x b y) := by
  rfl

@[simp]
theorem singletonGain_self [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) :
    singletonGain F x b (x b) = 0 := by
  simp [singletonGain_def]

theorem singletonGain_le_blockImprove [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (b : B) [Fintype (X b)] [Nonempty (X b)] (y : X b) :
    singletonGain F x b y ≤ blockImprove b F x := by
  rw [singletonGain_def]
  exact le_blockImprove b F x y

/-- Applying a subset `S` of matched proposals `Y` simultaneously to base artifact `x`.
When `S` is a matching, every block appearing in `S` has a unique assigned agent. -/
noncomputable def applyProposals (x : ∀ b, X b) (S : Finset (I × B))
    (Y : I → ∀ b : B, X b) : ∀ b : B, X b := fun b ↦
  let _ := Classical.dec (∃ i : I, (i, b) ∈ S)
  if h : ∃ i : I, (i, b) ∈ S then Y (Classical.choose h) b else x b

theorem applyProposals_def (x : ∀ b, X b) (S : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (b : B) :
    applyProposals x S Y b =
      let _ := Classical.dec (∃ i : I, (i, b) ∈ S)
      if h : ∃ i : I, (i, b) ∈ S then Y (Classical.choose h) b else x b := by
  rfl

theorem applyProposals_eq_of_mem {x : ∀ b, X b} {S : Finset (I × B)} (hS : IsMatching S)
    {Y : I → ∀ b : B, X b} {i : I} {b : B} (hib : (i, b) ∈ S) :
    applyProposals x S Y b = Y i b := by
  rw [applyProposals_def]
  dsimp only
  split_ifs with h'
  · have hchoose := Classical.choose_spec h'
    have heq : Classical.choose h' = i := hS.fst_eq_of_snd_eq hchoose hib rfl
    rw [heq]
  · exact False.elim (h' ⟨i, hib⟩)

theorem applyProposals_eq_self {x : ∀ b, X b} {S : Finset (I × B)}
    {Y : I → ∀ b : B, X b} {b : B} (h : ∀ i : I, (i, b) ∉ S) :
    applyProposals x S Y b = x b := by
  rw [applyProposals_def]
  dsimp only
  split_ifs with h'
  · obtain ⟨i, hi⟩ := h'
    exact False.elim (h i hi)
  · rfl

@[simp]
theorem applyProposals_empty (x : ∀ b, X b) (Y : I → ∀ b : B, X b) :
    applyProposals x (∅ : Finset (I × B)) Y = x := by
  ext b
  exact applyProposals_eq_self (fun _ ↦ Finset.notMem_empty _)

theorem applyProposals_singleton [DecidableEq B] (x : ∀ b, X b) (Y : I → ∀ b : B, X b)
    (i : I) (b : B) :
    applyProposals x ({(i, b)} : Finset (I × B)) Y = Function.update x b (Y i b) := by
  ext c
  by_cases hcb : c = b
  · subst hcb
    rw [applyProposals_eq_of_mem (isMatching_singleton (i, c)) (mem_singleton_self _),
      Function.update_self]
  · rw [applyProposals_eq_self, Function.update_of_ne hcb]
    intro i' hi'
    rw [mem_singleton, Prod.mk.injEq] at hi'
    exact hcb hi'.2

/-- Restricting an assignment `M` to pairs whose block lies in a vertex subset `J`. -/
def restrictMatching [DecidableEq B] (M : Finset (I × B)) (J : Finset B) : Finset (I × B) :=
  M.filter (fun p ↦ p.2 ∈ J)

theorem restrictMatching_def [DecidableEq B] (M : Finset (I × B)) (J : Finset B) :
    restrictMatching M J = M.filter (fun p ↦ p.2 ∈ J) := by
  rfl

@[simp]
theorem mem_restrictMatching_iff [DecidableEq B] {M : Finset (I × B)} {J : Finset B}
    {p : I × B} : p ∈ restrictMatching M J ↔ p ∈ M ∧ p.2 ∈ J := by
  simp [restrictMatching_def]

theorem restrictMatching_subset [DecidableEq B] (M : Finset (I × B)) (J : Finset B) :
    restrictMatching M J ⊆ M := by
  rw [restrictMatching_def]
  exact Finset.filter_subset _ M

theorem IsMatching.restrictMatching [DecidableEq B] {M : Finset (I × B)} (hM : IsMatching M)
    (J : Finset B) : IsMatching (Papers.arxiv_2610_30074.restrictMatching M J) :=
  hM.subset (restrictMatching_subset M J)

@[simp]
theorem restrictMatching_empty [DecidableEq B] (M : Finset (I × B)) :
    restrictMatching M ∅ = ∅ := by
  ext p
  simp

@[simp]
theorem restrictMatching_univ [Fintype B] [DecidableEq B] (M : Finset (I × B)) :
    restrictMatching M Finset.univ = M := by
  ext p
  simp

/-- The verified score $W_J = \sum_{(i,b) \in \mathcal{M},\, b \in J} g_{ib}$ of a block subset
$J$ (eq. (6)). -/
def indepSetScore [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) (J : Finset B) : ℝ :=
  ∑ p ∈ restrictMatching M J, singletonGain F x p.2 (Y p.1 p.2)

theorem indepSetScore_def [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) (J : Finset B) :
    indepSetScore F x M Y J = ∑ p ∈ restrictMatching M J, singletonGain F x p.2 (Y p.1 p.2) := by
  rfl

@[simp]
theorem indepSetScore_empty [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (M : Finset (I × B)) (Y : I → ∀ b : B, X b) :
    indepSetScore F x M Y ∅ = 0 := by
  simp [indepSetScore_def]

theorem indepSetScore_nonneg [DecidableEq B] {F : (∀ b, X b) → ℝ} {x : ∀ b, X b}
    {M : Finset (I × B)} {Y : I → ∀ b : B, X b}
    (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2)) (J : Finset B) :
    0 ≤ indepSetScore F x M Y J := by
  rw [indepSetScore_def]
  exact Finset.sum_nonneg fun p hp ↦ hg p (restrictMatching_subset M J hp)

/-- The total verified singleton gain $\sum_{(i,b) \in \mathcal{M}} g_{ib}$ across all assigned
pairs in `M`. -/
def totalSingletonGain [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) : ℝ :=
  ∑ p ∈ M, singletonGain F x p.2 (Y p.1 p.2)

theorem totalSingletonGain_def [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (M : Finset (I × B)) (Y : I → ∀ b : B, X b) :
    totalSingletonGain F x M Y = ∑ p ∈ M, singletonGain F x p.2 (Y p.1 p.2) := by
  rfl

theorem totalSingletonGain_nonneg [DecidableEq B] {F : (∀ b, X b) → ℝ} {x : ∀ b, X b}
    {M : Finset (I × B)} {Y : I → ∀ b : B, X b}
    (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2)) :
    0 ≤ totalSingletonGain F x M Y := by
  rw [totalSingletonGain_def]
  exact Finset.sum_nonneg hg

@[simp]
theorem indepSetScore_univ [Fintype B] [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (M : Finset (I × B)) (Y : I → ∀ b : B, X b) :
    indepSetScore F x M Y Finset.univ = totalSingletonGain F x M Y := by
  simp [indepSetScore_def, totalSingletonGain_def]

theorem indepSetScore_eq_totalSingletonGain [DecidableEq B] (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b) (J : Finset B) :
    indepSetScore F x M Y J = totalSingletonGain F x (restrictMatching M J) Y := by
  rw [indepSetScore_def, totalSingletonGain_def]

/-- The interaction surplus $I(S) = F(x) - F(x^S) - \sum_{(i,b)\in S} g_{ib}$ of a subset `S`
of proposals (eq. (12)). -/
noncomputable def interactionSurplus [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (S : Finset (I × B)) (Y : I → ∀ b : B, X b) : ℝ :=
  F x - F (applyProposals x S Y) - totalSingletonGain F x S Y

theorem interactionSurplus_def [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (S : Finset (I × B)) (Y : I → ∀ b : B, X b) :
    interactionSurplus F x S Y = F x - F (applyProposals x S Y) - totalSingletonGain F x S Y := by
  rfl

@[simp]
theorem interactionSurplus_empty [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (Y : I → ∀ b : B, X b) :
    interactionSurplus F x (∅ : Finset (I × B)) Y = 0 := by
  simp [interactionSurplus_def, totalSingletonGain_def]

end Matchings

end Papers.arxiv_2610_30074
