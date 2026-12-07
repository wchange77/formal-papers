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

public import Papers.arxiv_2610_30074.Defs
public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.FractionalColoring.Duality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Tightness of Certified Gain Retention and Complete-Graph Interference Example

Formalization of Section 3 (`thm:tight`, eq. (10)) and Appendix `app:synthetic` (`eq:clique`,
`eq:clique-gain`, eqs. (29)--(30)) of Hanmin Li, Yury Demidovich, and Peter Richtárik,
*Parallel AI Agent Collaboration as Graph-Structured Distributed Block Optimization*
(`arXiv:2610.30074v1`).

## Main declarations

- **Quadratic worst-case construction** (eq. (10)): `zeroAssignment`, `oneProposals`,
  `diagMatching`, `tightObj`, `tightFactorDecomp`, `tightFactorDecomp_inducedGraph_eq`,
  `tightFactorDecomp_isDependencyCertificate`, `isMatching_diagMatching`,
  `singletonGain_tightObj`, `totalSingletonGain_tightObj`,
  `sub_applyProposals_tightObj_of_indep`, `sub_applyProposals_tightObj_of_not_indep`.
- **Tightness of certified gain retention** (`thm:tight`):
  `one_le_fractionalChromaticNumber`, `tightness_instance`, `tightness_no_better_fraction`,
  `tightness_positive_instance`, `tightness_strictly_positive_gains`.
- **Complete-graph interference example** (`app:synthetic`, eqs. (29)--(30)): `cliqueObj`,
  `cliqueObj_eq_tightObj`, `cliqueObj_eq_sum_lt`, `cliqueFactorDecomp`,
  `cliqueFactorDecomp_inducedGraph_eq`, `cliqueFactorDecomp_isDependencyCertificate`,
  `cliqueObj_singletonGain`, `cliqueObj_totalSingletonGain`, `cliqueObj_subset_gain`,
  `cliqueObj_subset_gain_le_one`, `cliqueObj_full_union_gain`,
  `cliqueObj_full_union_gain_lt_zero`, `cliqueObj_singleton_subset_gain`.

## Source correspondence

- `main.tex` (`thm:tight`, eq. (10); `app:synthetic`,
  `sec:examples`, eqs. (29)--(30)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_30074

open Finset

/-! ### 1. Worst-Case Quadratic Objective Construction -/

section TightObjective

/-- The all-false binary assignment $z_0 = 0 \in \{0,1\}^B$. -/
def zeroAssignment {B : Type*} : B → Bool :=
  fun _ ↦ false

theorem zeroAssignment_def {B : Type*} : (zeroAssignment : B → Bool) = fun _ ↦ false := by
  rfl

@[simp]
theorem zeroAssignment_apply {B : Type*} (b : B) : zeroAssignment b = false := by
  rfl

/-- The all-one proposal family assigning $Y_{ib} = 1$ for every agent $i$ and block $b$. -/
def oneProposals {B : Type*} : B → B → Bool :=
  fun _ _ ↦ true

theorem oneProposals_def {B : Type*} : (oneProposals : B → B → Bool) = fun _ _ ↦ true := by
  rfl

@[simp]
theorem oneProposals_apply {B : Type*} (i b : B) : oneProposals i b = true := by
  rfl

/-- The diagonal agent--block matching $\mathcal{M} = \{(b, b) : b \in B\}$. -/
def diagMatching (B : Type*) [Fintype B] [DecidableEq B] : Finset (B × B) :=
  Finset.univ.image fun b ↦ (b, b)

theorem diagMatching_def (B : Type*) [Fintype B] [DecidableEq B] :
    diagMatching B = Finset.univ.image fun b ↦ (b, b) := by
  rfl

@[simp]
theorem mem_diagMatching_iff {B : Type*} [Fintype B] [DecidableEq B] {p : B × B} :
    p ∈ diagMatching B ↔ p.1 = p.2 := by
  rw [diagMatching_def, Finset.mem_image]
  refine ⟨fun ⟨b, _, hb⟩ ↦ by subst hb; rfl, fun h ↦ ⟨p.1, mem_univ _, ?_⟩⟩
  ext <;> simp [h]

@[simp]
theorem card_diagMatching (B : Type*) [Fintype B] [DecidableEq B] :
    (diagMatching B).card = Fintype.card B := by
  rw [diagMatching_def, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ]

/-- The diagonal matching is a valid matching in `IsMatching`. -/
theorem isMatching_diagMatching (B : Type*) [Fintype B] [DecidableEq B] :
    IsMatching (diagMatching B) := by
  rw [isMatching_def]
  refine ⟨fun p hp q hq hpq ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
  · rw [mem_diagMatching_iff] at hp hq
    exact hp.symm.trans (hpq.trans hq)
  · rw [mem_diagMatching_iff] at hp hq
    exact hp.trans (hpq.trans hq.symm)

/-- The worst-case quadratic binary objective (eq. (10)):
$F(z) = C - \sum_{b \in B} w_b z_b + P \sum_{\{b, c\} \in E(G)} z_b z_c$. -/
noncomputable def tightObj {B : Type*} [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) (z : B → Bool) : ℝ :=
  C - ∑ b : B, w b * (if z b then 1 else 0) +
    P * ∑ e ∈ G.edgeFinset, ∏ b ∈ e.toFinset, (if z b then 1 else 0)

theorem tightObj_def {B : Type*} [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) (z : B → Bool) :
    tightObj G C w P z =
      C - ∑ b : B, w b * (if z b then 1 else 0) +
        P * ∑ e ∈ G.edgeFinset, ∏ b ∈ e.toFinset, (if z b then 1 else 0) := by
  rfl

@[simp]
theorem tightObj_zeroAssignment {B : Type*} [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) :
    tightObj G C w P zeroAssignment = C := by
  rw [tightObj_def]
  have hlin : ∑ b : B, w b * (if (zeroAssignment : B → Bool) b then (1 : ℝ) else 0) = 0 := by
    simp
  have hedge : ∑ e ∈ G.edgeFinset,
      ∏ b ∈ e.toFinset, (if (zeroAssignment : B → Bool) b then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr e.toFinset_ne_empty
    exact Finset.prod_eq_zero hb (by simp)
  rw [hlin, hedge]
  ring

/-- Explicit factor decomposition of `tightObj G C w P` with constant, unary, and edge factors
indexed by `Unit ⊕ B ⊕ G.edgeFinset`. -/
noncomputable def tightFactorDecomp {B : Type*} [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) :
    FactorDecomposition (fun _ : B ↦ Bool) (Unit ⊕ B ⊕ G.edgeFinset) (tightObj G C w P) where
  scope := Sum.elim (fun _ ↦ ∅) (Sum.elim (fun b ↦ {b}) (fun e ↦ e.1.toFinset))
  factor a := match a with
    | Sum.inl () => fun _ ↦ C
    | Sum.inr (Sum.inl b) => fun x ↦
        -(w b * (if x ⟨b, Finset.mem_singleton_self b⟩ then 1 else 0))
    | Sum.inr (Sum.inr e) => fun x ↦
        P * ∏ b : (e.1.toFinset : Finset B), (if x b then 1 else 0)
  sum_eq z := by
    rw [tightObj_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only
    have hU : (∑ _u : Unit, C) = C := Fintype.sum_unique (fun _ : Unit ↦ C)
    have hB : (∑ b : B, -(w b * (if z b then (1 : ℝ) else 0))) =
        -∑ b : B, w b * (if z b then (1 : ℝ) else 0) := by
      rw [Finset.sum_neg_distrib]
    have hE : (∑ e : G.edgeFinset, P * ∏ b : e.1.toFinset, (if z b.1 then (1 : ℝ) else 0)) =
        P * ∑ e ∈ G.edgeFinset, ∏ b ∈ e.toFinset, (if z b then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort G.edgeFinset]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.prod_coe_sort e.1.toFinset (fun b ↦ if z b then (1 : ℝ) else 0)]
    rw [hU, hB, hE]
    ring

theorem tightFactorDecomp_scope_def {B : Type*} [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) :
    (tightFactorDecomp G C w P).scope =
      Sum.elim (fun _ ↦ ∅) (Sum.elim (fun b ↦ {b}) (fun e ↦ e.1.toFinset)) := by
  rfl

@[simp]
theorem tightFactorDecomp_scope_inl {B : Type*} [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) (u : Unit) :
    (tightFactorDecomp G C w P).scope (Sum.inl u) = ∅ := by
  rfl

@[simp]
theorem tightFactorDecomp_scope_inr_inl {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) (b : B) :
    (tightFactorDecomp G C w P).scope (Sum.inr (Sum.inl b)) = {b} := by
  rfl

@[simp]
theorem tightFactorDecomp_scope_inr_inr {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ)
    (e : G.edgeFinset) :
    (tightFactorDecomp G C w P).scope (Sum.inr (Sum.inr e)) = e.1.toFinset := by
  rfl

/-- The dependency graph induced by `tightFactorDecomp` is literally `G`. -/
theorem tightFactorDecomp_inducedGraph_eq {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) :
    (tightFactorDecomp G C w P).inducedGraph = G := by
  ext b c
  rw [FactorDecomposition.inducedGraph_adj]
  constructor
  · rintro ⟨hbc, a, hb, hc⟩
    rcases a with ⟨⟩ | b₀ | ⟨e, he⟩
    · simp at hb
    · simp only [tightFactorDecomp_scope_inr_inl, Finset.mem_singleton] at hb hc
      exact absurd (hb.trans hc.symm) hbc
    · simp only [tightFactorDecomp_scope_inr_inr, Sym2.mem_toFinset] at hb hc
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        rw [Sym2.mem_iff] at hb hc
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
        · exact absurd rfl hbc
        · exact he
        · exact he.symm
        · exact absurd rfl hbc
  · intro hadj
    refine ⟨G.ne_of_adj hadj, Sum.inr (Sum.inr ⟨s(b, c), ?_⟩), ?_, ?_⟩
    · exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)
    · simp [Sym2.mem_toFinset]
    · simp [Sym2.mem_toFinset]

/-- Hence `tightFactorDecomp` is always a valid dependency certificate for `G`. -/
theorem tightFactorDecomp_isDependencyCertificate {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) :
    (tightFactorDecomp G C w P).IsDependencyCertificate G := by
  rw [FactorDecomposition.isDependencyCertificate_def, tightFactorDecomp_inducedGraph_eq]

/-- Flipping block `b` from `false` to `true` in `tightObj` yields singleton gain `w b`. -/
theorem singletonGain_tightObj {B : Type*} [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) (b : B) :
    singletonGain (tightObj G C w P) zeroAssignment b true = w b := by
  rw [singletonGain_def, tightObj_zeroAssignment, tightObj_def]
  have hlin : ∑ c : B, w c * (if Function.update (zeroAssignment : B → Bool) b true c
      then (1 : ℝ) else 0) = w b := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb
      simp [Function.update_of_ne hcb]
    · intro hnot
      exact False.elim (hnot (mem_univ b))
  have hedge : ∑ e ∈ G.edgeFinset, ∏ c ∈ e.toFinset,
      (if Function.update (zeroAssignment : B → Bool) b true c then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hcard : e.toFinset.card = 2 := G.card_toFinset_mem_edgeFinset ⟨e, he⟩
    have hex : ∃ c ∈ e.toFinset, c ≠ b := by
      by_contra hnone
      push Not at hnone
      have hsub : e.toFinset ⊆ {b} := fun c hc ↦ mem_singleton.mpr (hnone c hc)
      have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton b)
      omega
    obtain ⟨c, hc, hcb⟩ := hex
    exact Finset.prod_eq_zero hc (by simp [Function.update_of_ne hcb])
  rw [hlin, hedge]
  ring

/-- The total verified singleton gain across `diagMatching B` and `oneProposals` equals
$\sum_{b \in B} w_b$. -/
theorem totalSingletonGain_tightObj {B : Type*} [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ) :
    totalSingletonGain (tightObj G C w P) zeroAssignment (diagMatching B) oneProposals =
      ∑ b : B, w b := by
  rw [totalSingletonGain_def, diagMatching_def,
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simpa using singletonGain_tightObj G C w P b

private lemma applyProposals_zeroAssignment_eq_decide {B : Type*} [Fintype B] [DecidableEq B]
    {S : Finset (B × B)} (hS : S ⊆ diagMatching B) (b : B) :
    applyProposals (zeroAssignment : B → Bool) S oneProposals b =
      decide (b ∈ S.image Prod.snd) := by
  by_cases hb : b ∈ S.image Prod.snd
  · rw [decide_eq_true hb]
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    have hdiag : p.1 = p.2 := mem_diagMatching_iff.mp (hS hp)
    have hmem : (p.2, p.2) ∈ S := by
      have : (p.2, p.2) = p := Prod.ext hdiag.symm rfl
      simpa [this] using hp
    have hSm : IsMatching S := (isMatching_diagMatching B).subset hS
    exact (applyProposals_eq_of_mem hSm hmem).trans (oneProposals_apply p.2 p.2)
  · rw [decide_eq_false hb]
    have hself :=
      applyProposals_eq_self (x := (zeroAssignment : B → Bool)) (S := S) (Y := oneProposals)
        fun i hi ↦ hb (Finset.mem_image.mpr ⟨(i, b), hi, rfl⟩)
    exact hself.trans (zeroAssignment_apply b)

/-- Exact formula for the objective improvement when applying any subset `S ⊆ diagMatching B` of
proposals to `tightObj G C w P`. -/
private lemma sub_applyProposals_tightObj_eq {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ)
    {S : Finset (B × B)} (hS : S ⊆ diagMatching B) :
    tightObj G C w P zeroAssignment -
        tightObj G C w P (applyProposals zeroAssignment S oneProposals) =
      (∑ b ∈ S.image Prod.snd, w b) -
        P * ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S.image Prod.snd).card : ℝ) := by
  let T : Finset B := S.image Prod.snd
  have hz : ∀ b : B, applyProposals (zeroAssignment : B → Bool) S oneProposals b =
      decide (b ∈ T) :=
    applyProposals_zeroAssignment_eq_decide hS
  rw [tightObj_zeroAssignment, tightObj_def]
  have hlin : ∑ b : B, w b *
      (if applyProposals (zeroAssignment : B → Bool) S oneProposals b then (1 : ℝ) else 0) =
      ∑ b ∈ T, w b := by
    calc
      ∑ b : B, w b *
          (if applyProposals (zeroAssignment : B → Bool) S oneProposals b then (1 : ℝ) else 0)
          = ∑ b : B, if b ∈ T then w b else 0 := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hz b]
            by_cases hb : b ∈ T <;> simp [hb]
      _ = ∑ b ∈ T, w b := by simp [Finset.sum_ite_mem]
  have hedge : ∑ e ∈ G.edgeFinset, ∏ b ∈ e.toFinset,
      (if applyProposals (zeroAssignment : B → Bool) S oneProposals b then (1 : ℝ) else 0) =
      ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ T).card : ℝ) := by
    calc
      ∑ e ∈ G.edgeFinset, ∏ b ∈ e.toFinset,
          (if applyProposals (zeroAssignment : B → Bool) S oneProposals b then (1 : ℝ) else 0)
          = ∑ e ∈ G.edgeFinset, (if e.toFinset ⊆ T then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            by_cases he : e.toFinset ⊆ T
            · have hpos : (if e.toFinset ⊆ T then (1 : ℝ) else 0) = 1 :=
                ite_eq_left_iff.mpr fun h ↦ absurd he h
              rw [hpos]
              exact Finset.prod_eq_one fun b hb ↦ by rw [hz b]; simp [he hb]
            · have hzero : (if e.toFinset ⊆ T then (1 : ℝ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h he
              rw [hzero]
              obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp he
              exact Finset.prod_eq_zero hb1 (by rw [hz b]; simp [hb2])
      _ = ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ T).card : ℝ) := by
            rw [← Finset.natCast_card_filter]
  rw [hlin, hedge]
  dsimp only [T]
  ring

/-- Every independent proposal subset `S ⊆ diagMatching B` achieves exact gain
$\sum_{b \in T} w_b$ on `tightObj G C w P`. -/
theorem sub_applyProposals_tightObj_of_indep {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) (P : ℝ)
    {S : Finset (B × B)} (hS : S ⊆ diagMatching B)
    (hT : G.IsIndepSet ((S.image Prod.snd : Finset B) : Set B)) :
    tightObj G C w P zeroAssignment -
        tightObj G C w P (applyProposals zeroAssignment S oneProposals) =
      ∑ b ∈ S.image Prod.snd, w b := by
  rw [sub_applyProposals_tightObj_eq G C w P hS]
  have hempty : G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S.image Prod.snd) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he hsub
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      have hu : u ∈ S.image Prod.snd := hsub (by simp [Sym2.mem_toFinset])
      have hv : v ∈ S.image Prod.snd := hsub (by simp [Sym2.mem_toFinset])
      exact hT (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (G.ne_of_adj he) he
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]

/-- Every non-independent proposal subset `S ⊆ diagMatching B` activates at least one penalty edge
of `G`, giving gain at most $\sum_{b \in T} w_b - P$ whenever $0 \le P$. -/
theorem sub_applyProposals_tightObj_of_not_indep {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) [DecidableRel G.Adj] (C : ℝ) (w : B → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {S : Finset (B × B)} (hS : S ⊆ diagMatching B)
    (hT : ¬ G.IsIndepSet ((S.image Prod.snd : Finset B) : Set B)) :
    tightObj G C w P zeroAssignment -
        tightObj G C w P (applyProposals zeroAssignment S oneProposals) ≤
      (∑ b ∈ S.image Prod.snd, w b) - P := by
  rw [sub_applyProposals_tightObj_eq G C w P hS]
  simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, not_forall, not_not] at hT
  obtain ⟨u, hu, v, hv, huv, hadj⟩ := hT
  have hmem : s(u, v) ∈ G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S.image Prod.snd) := by
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨hadj, fun x hx ↦ ?_⟩
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  have hcard : (1 : ℝ) ≤
      ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S.image Prod.snd).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨s(u, v), hmem⟩
  have hmul : P ≤ P * ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S.image Prod.snd).card : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hcard hP
  linarith

end TightObjective

/-! ### 2. Tightness of Certified Gain Retention (Theorem 2, `thm:tight`) -/

section TightnessTheorems

universe u

/-- Every finite nonempty simple graph has fractional chromatic number at least `1`. -/
theorem one_le_fractionalChromaticNumber {B : Type*} [Fintype B] [Nonempty B]
    (G : SimpleGraph B) : 1 ≤ G.fractionalChromaticNumber := by
  rw [← SimpleGraph.fractionalChromaticNumber_bot_of_nonempty (V := B)]
  exact SimpleGraph.fractionalChromaticNumber_mono bot_le

/-- **Theorem 2 (`thm:tight`, exact worst-case instance)**: for every finite nonempty dependency
graph `G`, there exists an instance certified by `G` (in fact with `inducedGraph = G`) in which
all singleton gains are nonnegative, their total gain equals $\chi_f(G)$, and every proposal
subset achieves gain at most `1`. -/
theorem tightness_instance {B : Type u} [Fintype B] [DecidableEq B] [Nonempty B]
    (G : SimpleGraph B) :
    ∃ (F : (B → Bool) → ℝ) (A : Type u) (_ : Fintype A)
      (d : FactorDecomposition (fun _ : B ↦ Bool) A F)
      (z₀ : B → Bool) (M : Finset (B × B)) (Y : B → B → Bool),
      d.IsDependencyCertificate G ∧
      d.inducedGraph = G ∧
      IsMatching M ∧
      (∀ p ∈ M, 0 ≤ singletonGain F z₀ p.2 (Y p.1 p.2)) ∧
      totalSingletonGain F z₀ M Y = G.fractionalChromaticNumber ∧
      ∀ S ⊆ M, F z₀ - F (applyProposals z₀ S Y) ≤ 1 := by
  classical
  obtain ⟨w, hw, hw_sum⟩ := G.exists_isFractionalClique_eq_fractionalChromaticNumber
  have hχ : 1 ≤ G.fractionalChromaticNumber := one_le_fractionalChromaticNumber G
  let P : ℝ := G.fractionalChromaticNumber + 1
  have hP_nonneg : 0 ≤ P := by linarith
  refine ⟨tightObj G 0 w P, Unit ⊕ B ⊕ G.edgeFinset, inferInstance,
    tightFactorDecomp G 0 w P, zeroAssignment, diagMatching B, oneProposals,
    tightFactorDecomp_isDependencyCertificate G 0 w P,
    tightFactorDecomp_inducedGraph_eq G 0 w P,
    isMatching_diagMatching B, ?_, ?_, ?_⟩
  · intro p _
    rw [oneProposals_apply, singletonGain_tightObj]
    exact hw.nonneg p.2
  · rw [totalSingletonGain_tightObj, hw_sum]
  · intro S hS
    by_cases hT : G.IsIndepSet ((S.image Prod.snd : Finset B) : Set B)
    · rw [sub_applyProposals_tightObj_of_indep G 0 w P hS hT]
      exact hw.sum_le_one (SimpleGraph.mem_indepSets_iff.mpr hT)
    · have hle := sub_applyProposals_tightObj_of_not_indep G 0 w hP_nonneg hS hT
      have hsum_le : ∑ b ∈ S.image Prod.snd, w b ≤ ∑ b : B, w b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦ hw.nonneg b
      linarith

/-- **Theorem 2 (`thm:tight`, no better fraction)**: for every finite nonempty dependency
graph `G` and any fraction $c > 1/\chi_f(G)$, there exists a certified instance with positive
total singleton gain in which every subset of proposals achieves strictly less than a $c$-fraction
of the total verified singleton gain. -/
theorem tightness_no_better_fraction {B : Type u} [Fintype B] [DecidableEq B] [Nonempty B]
    (G : SimpleGraph B) {c : ℝ} (hc : (G.fractionalChromaticNumber)⁻¹ < c) :
    ∃ (F : (B → Bool) → ℝ) (A : Type u) (_ : Fintype A)
      (d : FactorDecomposition (fun _ : B ↦ Bool) A F)
      (z₀ : B → Bool) (M : Finset (B × B)) (Y : B → B → Bool),
      d.IsDependencyCertificate G ∧
      d.inducedGraph = G ∧
      IsMatching M ∧
      (∀ p ∈ M, 0 ≤ singletonGain F z₀ p.2 (Y p.1 p.2)) ∧
      0 < totalSingletonGain F z₀ M Y ∧
      ∀ S ⊆ M, F z₀ - F (applyProposals z₀ S Y) < c * totalSingletonGain F z₀ M Y := by
  obtain ⟨F, A, instA, d, z₀, M, Y, hcert, hind, hM, hgain, htot, hsub⟩ :=
    tightness_instance G
  have hχ : 1 ≤ G.fractionalChromaticNumber := one_le_fractionalChromaticNumber G
  have hχ_pos : 0 < G.fractionalChromaticNumber := by linarith
  have h1_lt : 1 < c * G.fractionalChromaticNumber := by
    have hmul := mul_lt_mul_of_pos_right hc hχ_pos
    rwa [inv_mul_cancel₀ hχ_pos.ne'] at hmul
  refine ⟨F, A, instA, d, z₀, M, Y, hcert, hind, hM, hgain, by linarith, fun S hS ↦ ?_⟩
  have hle1 := hsub S hS
  rw [htot]
  linarith

/-- Perturbed worst-case construction for any $\varepsilon > 0$ (`thm:tight`, positive-gain
extension): all singleton gains equal $w_b + \varepsilon > 0$, total singleton gain is
$\chi_f(G) + \varepsilon |B|$, and every proposal subset achieves gain at most
$1 + \varepsilon |B|$. -/
theorem tightness_positive_instance {B : Type u} [Fintype B] [DecidableEq B] [Nonempty B]
    (G : SimpleGraph B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : (B → Bool) → ℝ) (A : Type u) (_ : Fintype A)
      (d : FactorDecomposition (fun _ : B ↦ Bool) A F)
      (z₀ : B → Bool) (M : Finset (B × B)) (Y : B → B → Bool),
      d.IsDependencyCertificate G ∧
      d.inducedGraph = G ∧
      IsMatching M ∧
      (∀ p ∈ M, 0 < singletonGain F z₀ p.2 (Y p.1 p.2)) ∧
      totalSingletonGain F z₀ M Y = G.fractionalChromaticNumber + ε * Fintype.card B ∧
      ∀ S ⊆ M, F z₀ - F (applyProposals z₀ S Y) ≤ 1 + ε * Fintype.card B := by
  classical
  obtain ⟨w, hw, hw_sum⟩ := G.exists_isFractionalClique_eq_fractionalChromaticNumber
  have hχ : 1 ≤ G.fractionalChromaticNumber := one_le_fractionalChromaticNumber G
  let w' : B → ℝ := fun b ↦ w b + ε
  let P : ℝ := G.fractionalChromaticNumber + ε * Fintype.card B + 1
  have hP_nonneg : 0 ≤ P := by positivity
  refine ⟨tightObj G 0 w' P, Unit ⊕ B ⊕ G.edgeFinset, inferInstance,
    tightFactorDecomp G 0 w' P, zeroAssignment, diagMatching B, oneProposals,
    tightFactorDecomp_isDependencyCertificate G 0 w' P,
    tightFactorDecomp_inducedGraph_eq G 0 w' P,
    isMatching_diagMatching B, ?_, ?_, ?_⟩
  · intro p _
    rw [oneProposals_apply, singletonGain_tightObj]
    exact add_pos_of_nonneg_of_pos (hw.nonneg p.2) hε
  · rw [totalSingletonGain_tightObj]
    simp [w', Finset.sum_add_distrib, hw_sum, mul_comm]
  · intro S hS
    have hw'_nn : ∀ b : B, 0 ≤ w' b := fun b ↦ add_nonneg (hw.nonneg b) hε.le
    by_cases hT : G.IsIndepSet ((S.image Prod.snd : Finset B) : Set B)
    · rw [sub_applyProposals_tightObj_of_indep G 0 w' P hS hT]
      have hsum_w : ∑ b ∈ S.image Prod.snd, w b ≤ 1 :=
        hw.sum_le_one (SimpleGraph.mem_indepSets_iff.mpr hT)
      have hcard_le : ((S.image Prod.snd).card : ℝ) ≤ (Fintype.card B : ℝ) := by
        exact_mod_cast Finset.card_le_univ (S.image Prod.snd)
      have hsum_eq : ∑ b ∈ S.image Prod.snd, w' b =
          (∑ b ∈ S.image Prod.snd, w b) + ((S.image Prod.snd).card : ℝ) * ε := by
        simp [w', Finset.sum_add_distrib]
      nlinarith
    · have hle := sub_applyProposals_tightObj_of_not_indep G 0 w' hP_nonneg hS hT
      have hsum_le : ∑ b ∈ S.image Prod.snd, w' b ≤ ∑ b : B, w' b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦ hw'_nn b
      have htot : ∑ b : B, w' b = G.fractionalChromaticNumber + ε * Fintype.card B := by
        simp [w', Finset.sum_add_distrib, hw_sum, mul_comm]
      have hεm_nn : 0 ≤ ε * Fintype.card B := by positivity
      linarith

/-- **Theorem 2 (`thm:tight`, strictly positive singleton gains)**: requiring every singleton gain
to be strictly positive does not improve the worst-case retention fraction above $1/\chi_f(G)$. -/
theorem tightness_strictly_positive_gains {B : Type u} [Fintype B] [DecidableEq B] [Nonempty B]
    (G : SimpleGraph B) {c : ℝ} (hc : (G.fractionalChromaticNumber)⁻¹ < c) :
    ∃ (F : (B → Bool) → ℝ) (A : Type u) (_ : Fintype A)
      (d : FactorDecomposition (fun _ : B ↦ Bool) A F)
      (z₀ : B → Bool) (M : Finset (B × B)) (Y : B → B → Bool),
      d.IsDependencyCertificate G ∧
      d.inducedGraph = G ∧
      IsMatching M ∧
      (∀ p ∈ M, 0 < singletonGain F z₀ p.2 (Y p.1 p.2)) ∧
      0 < totalSingletonGain F z₀ M Y ∧
      ∀ S ⊆ M, F z₀ - F (applyProposals z₀ S Y) < c * totalSingletonGain F z₀ M Y := by
  have hχ : 1 ≤ G.fractionalChromaticNumber := one_le_fractionalChromaticNumber G
  have hχ_pos : 0 < G.fractionalChromaticNumber := by linarith
  have hc_pos : 0 < c := lt_trans (inv_pos.mpr hχ_pos) hc
  have hm_pos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have h1_lt : 1 < c * G.fractionalChromaticNumber := by
    have hmul := mul_lt_mul_of_pos_right hc hχ_pos
    rwa [inv_mul_cancel₀ hχ_pos.ne'] at hmul
  let ε : ℝ := (c * G.fractionalChromaticNumber - 1) / (2 * Fintype.card B)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨F, A, instA, d, z₀, M, Y, hcert, hind, hM, hgain, htot, hsub⟩ :=
    tightness_positive_instance G hε_pos
  have hεm : ε * Fintype.card B = (c * G.fractionalChromaticNumber - 1) / 2 := by
    dsimp [ε]
    field_simp [hm_pos.ne']
  have hlt_cχ : 1 + ε * Fintype.card B < c * G.fractionalChromaticNumber := by
    rw [hεm]
    linarith
  have htot_pos : 0 < totalSingletonGain F z₀ M Y := by
    rw [htot]
    positivity
  refine ⟨F, A, instA, d, z₀, M, Y, hcert, hind, hM, hgain, htot_pos, fun S hS ↦ ?_⟩
  have hle := hsub S hS
  have hmono : c * G.fractionalChromaticNumber <
      c * (G.fractionalChromaticNumber + ε * Fintype.card B) := by
    nlinarith [mul_pos hε_pos hm_pos]
  rw [htot]
  linarith

end TightnessTheorems

/-! ### 3. Complete-Graph Interference Example (Appendix `app:synthetic`, eqs. (29)--(30)) -/

section CompleteGraphExample

/-- The complete-graph quadratic objective on `Fin m` (eq. (29)):
$F(z) = m - \sum_{b=1}^m z_b + 2 \sum_{\{b,c\} \in E(K_m)} z_b z_c$. -/
noncomputable def cliqueObj (m : ℕ) (z : Fin m → Bool) : ℝ :=
  (m : ℝ) - ∑ b : Fin m, (if z b then (1 : ℝ) else 0) +
    2 * ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
      ∏ b ∈ e.toFinset, (if z b then (1 : ℝ) else 0)

theorem cliqueObj_def (m : ℕ) (z : Fin m → Bool) :
    cliqueObj m z =
      (m : ℝ) - ∑ b : Fin m, (if z b then (1 : ℝ) else 0) +
        2 * ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
          ∏ b ∈ e.toFinset, (if z b then (1 : ℝ) else 0) := by
  rfl

/-- `cliqueObj m` coincides with `tightObj (⊤ : SimpleGraph (Fin m)) m (fun _ ↦ 1) 2`. -/
theorem cliqueObj_eq_tightObj (m : ℕ) (z : Fin m → Bool) :
    cliqueObj m z = tightObj (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2 z := by
  rw [cliqueObj_def, tightObj_def]
  simp only [one_mul]

/-- The edge interaction sum in `cliqueObj m` equals $\sum_{b < c} z_b z_c$ (eq. (29)). -/
theorem cliqueObj_eq_sum_lt (m : ℕ) (z : Fin m → Bool) :
    cliqueObj m z =
      (m : ℝ) - ∑ b : Fin m, (if z b then (1 : ℝ) else 0) +
        2 * ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
          (if z p.1 then (1 : ℝ) else 0) * (if z p.2 then (1 : ℝ) else 0) := by
  rw [cliqueObj_def]
  have hedge :
      ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset, ∏ b ∈ e.toFinset, (if z b then (1 : ℝ) else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
        (if z p.1 then (1 : ℝ) else 0) * (if z p.2 then (1 : ℝ) else 0) := by
    refine (Finset.sum_nbij (fun p ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact hp.2.ne
    · intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        exact lt_asymm hp.2 (h1 ▸ h2 ▸ hq.2)
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
        rcases lt_or_gt_of_ne he with huv | hvu
        · exact ⟨(u, v), by simp [huv], rfl⟩
        · exact ⟨(v, u), by simp [hvu], Sym2.eq_swap⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Sym2.toFinset_mk_eq, Finset.prod_pair hp.2.ne]
  rw [hedge]

@[simp]
theorem cliqueObj_zeroAssignment (m : ℕ) : cliqueObj m zeroAssignment = (m : ℝ) := by
  rw [cliqueObj_eq_tightObj, tightObj_zeroAssignment]

/-- Explicit factor decomposition of `cliqueObj m` inherited from `tightFactorDecomp`. -/
noncomputable def cliqueFactorDecomp (m : ℕ) :
    FactorDecomposition (fun _ : Fin m ↦ Bool)
      (Unit ⊕ Fin m ⊕ (⊤ : SimpleGraph (Fin m)).edgeFinset) (cliqueObj m) where
  scope := (tightFactorDecomp (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2).scope
  factor := (tightFactorDecomp (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2).factor
  sum_eq z := by
    rw [cliqueObj_eq_tightObj]
    exact (tightFactorDecomp (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2).sum_eq z

theorem cliqueFactorDecomp_def (m : ℕ) :
    cliqueFactorDecomp m =
      { scope := (tightFactorDecomp (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2).scope
        factor := (tightFactorDecomp (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2).factor
        sum_eq := fun z ↦ by
          rw [cliqueObj_eq_tightObj]
          exact (tightFactorDecomp (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2).sum_eq
            z } := by
  rfl

/-- The dependency graph induced by `cliqueFactorDecomp m` is the complete graph on `Fin m`. -/
theorem cliqueFactorDecomp_inducedGraph_eq (m : ℕ) :
    (cliqueFactorDecomp m).inducedGraph = (⊤ : SimpleGraph (Fin m)) := by
  have hscope_eq : (cliqueFactorDecomp m).scope =
      (tightFactorDecomp (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2).scope := by
    rw [cliqueFactorDecomp_def]
  have hgraph : (cliqueFactorDecomp m).inducedGraph =
      (tightFactorDecomp (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2).inducedGraph := by
    ext b c
    rw [FactorDecomposition.inducedGraph_adj, FactorDecomposition.inducedGraph_adj, hscope_eq]
  rw [hgraph, tightFactorDecomp_inducedGraph_eq]

/-- `cliqueFactorDecomp m` certifies the complete graph `⊤ : SimpleGraph (Fin m)`. -/
theorem cliqueFactorDecomp_isDependencyCertificate (m : ℕ) :
    (cliqueFactorDecomp m).IsDependencyCertificate (⊤ : SimpleGraph (Fin m)) := by
  rw [FactorDecomposition.isDependencyCertificate_def, cliqueFactorDecomp_inducedGraph_eq]

/-- Every singleton proposal on `cliqueObj m` achieves gain `1`. -/
theorem cliqueObj_singletonGain (m : ℕ) (b : Fin m) :
    singletonGain (cliqueObj m) zeroAssignment b true = 1 := by
  have hfun : cliqueObj m = tightObj (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2 :=
    funext (cliqueObj_eq_tightObj m)
  rw [hfun]
  exact singletonGain_tightObj (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2 b

/-- The total verified singleton gain on `cliqueObj m` across `diagMatching (Fin m)` is `m`,
matching $\chi_f(K_m) = m$. -/
theorem cliqueObj_totalSingletonGain (m : ℕ) :
    totalSingletonGain (cliqueObj m) zeroAssignment (diagMatching (Fin m)) oneProposals =
      (m : ℝ) := by
  have hfun : cliqueObj m = tightObj (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2 :=
    funext (cliqueObj_eq_tightObj m)
  rw [hfun, totalSingletonGain_tightObj]
  simp

/-- Exact subset gain formula for `cliqueObj m` (eq. (30)): applying any `r`-element subset
`S ⊆ diagMatching (Fin m)` yields gain $r(2 - r)$. -/
theorem cliqueObj_subset_gain (m : ℕ) {S : Finset (Fin m × Fin m)}
    (hS : S ⊆ diagMatching (Fin m)) :
    cliqueObj m zeroAssignment -
        cliqueObj m (applyProposals zeroAssignment S oneProposals) =
      (S.card : ℝ) * (2 - (S.card : ℝ)) := by
  have hfun : cliqueObj m = tightObj (⊤ : SimpleGraph (Fin m)) (m : ℝ) (fun _ ↦ 1) 2 :=
    funext (cliqueObj_eq_tightObj m)
  rw [hfun, sub_applyProposals_tightObj_eq _ _ _ _ hS]
  have hinj : Set.InjOn Prod.snd (S : Set (Fin m × Fin m)) := fun p hp q hq hpq ↦ by
    have hp' := mem_diagMatching_iff.mp (hS hp)
    have hq' := mem_diagMatching_iff.mp (hS hq)
    exact Prod.ext (hp'.trans (hpq.trans hq'.symm)) hpq
  have hT_card : (S.image Prod.snd).card = S.card := Finset.card_image_of_injOn hinj
  have hcard_filter :
      ((⊤ : SimpleGraph (Fin m)).edgeFinset.filter
        (fun e ↦ e.toFinset ⊆ S.image Prod.snd)).card = S.card.choose 2 := by
    rw [SimpleGraph.card_filter_edgeFinset_toFinset_subset]
    have hiso :
        ((⊤ : SimpleGraph (Fin m)).induce ((S.image Prod.snd : Finset (Fin m)) : Set (Fin m))) ≃g
          (⊤ : SimpleGraph ↥(S.image Prod.snd)) :=
      { toEquiv := Equiv.subtypeEquivRight (by simp)
        map_rel_iff' := by simp }
    rw [SimpleGraph.Iso.card_edgeFinset_eq hiso,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe, hT_card]
  have htwo_choose : (2 : ℝ) * ((S.card.choose 2 : ℕ) : ℝ) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have hnat : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd
    have hcast : ((2 * S.card.choose 2 : ℕ) : ℝ) = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · simp [h0]
    · push_cast [hpos] at hcast
      exact hcast
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hT_card, hcard_filter]
  linarith [htwo_choose]

/-- Every proposal subset on `cliqueObj m` gains at most `1` (eq. (30)), so `cliqueObj m` attains
the tight $1/m$ ratio for the complete graph $K_m$. -/
theorem cliqueObj_subset_gain_le_one (m : ℕ) {S : Finset (Fin m × Fin m)}
    (hS : S ⊆ diagMatching (Fin m)) :
    cliqueObj m zeroAssignment -
        cliqueObj m (applyProposals zeroAssignment S oneProposals) ≤ 1 := by
  rw [cliqueObj_subset_gain m hS]
  nlinarith [sq_nonneg ((S.card : ℝ) - 1)]

/-- Applying a singleton proposal `{ (b, b) }` on `cliqueObj m` achieves the optimal gain `1`. -/
theorem cliqueObj_singleton_subset_gain {m : ℕ} (b : Fin m) :
    cliqueObj m zeroAssignment -
        cliqueObj m (applyProposals zeroAssignment ({(b, b)} : Finset (Fin m × Fin m))
          oneProposals) = 1 := by
  have hsub : ({(b, b)} : Finset (Fin m × Fin m)) ⊆ diagMatching (Fin m) := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    rw [hp, mem_diagMatching_iff]
  rw [cliqueObj_subset_gain m hsub]
  simp only [Finset.card_singleton, Nat.cast_one]
  norm_num

/-- Applying the full union `diagMatching (Fin m)` of all `m` proposals on `cliqueObj m` gives
gain $m(2 - m)$. -/
theorem cliqueObj_full_union_gain (m : ℕ) :
    cliqueObj m zeroAssignment -
        cliqueObj m (applyProposals zeroAssignment (diagMatching (Fin m)) oneProposals) =
      (m : ℝ) * (2 - (m : ℝ)) := by
  rw [cliqueObj_subset_gain m Subset.rfl, card_diagMatching, Fintype.card_fin]

/-- For $m \ge 3$, applying the full union on `cliqueObj m` strictly worsens the objective
(negative gain $< 0 < 1$). -/
theorem cliqueObj_full_union_gain_lt_zero {m : ℕ} (hm : 3 ≤ m) :
    cliqueObj m zeroAssignment -
        cliqueObj m (applyProposals zeroAssignment (diagMatching (Fin m)) oneProposals) < 0 := by
  rw [cliqueObj_full_union_gain]
  have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

end CompleteGraphExample

end Papers.arxiv_2610_30074
