module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alkida Balliu, Janne H. Korhonen, Fabian
   Kuhn, Henrik Lievonen, Dennis Olivetti, Shreyas Pai, Ami Paz, Joel Rybicki, Stefan Schmid,
   Jan Studený, Jukka Suomela, Jara Uitto, "Sinkless Orientation Made Simple", arXiv:2108.02655,
   https://arxiv.org/abs/2108.02655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# High-Degree Sinkless Orientation on Multigraphs (Section 3.1)

This module formalizes Section 3.1 (``, `main.tex:265-292`) of
Alkida Balliu et al., *Sinkless Orientation Made Simple* (`arXiv:2108.02655`): the high-degree
sinkless orientation problem on edge-indexed multigraphs (`Combinatorics.Multigraph`), the greedy
edge-by-edge algorithm `A`, and the proof that `A` always produces a valid high-degree sinkless
orientation (`main.tex:281-292`).

## Main definitions

- `Papers.arxiv_2108_02655.degreeBound`: the degree threshold `⌊log₂ n⌋ + 1`.
- `Papers.arxiv_2108_02655.MultigraphOrientation`: orientation of an edge-indexed multigraph.
- `Papers.arxiv_2108_02655.IsHighDegreeSinkless`: high-degree sinkless orientation validity.
- `Papers.arxiv_2108_02655.greedyOrientStep`, `greedyOrientFold`, `greedyHighDegreeOrient`:
  the greedy sequential edge-orienting algorithm (`main.tex:274-279`).

## Main results

- `Papers.arxiv_2108_02655.greedyHighDegreeOrient_valid`: for any finite multigraph on `V`
  with `Fintype.card V < 2 ^ d`, the greedy algorithm produces a `d`-high-degree sinkless
  orientation (`main.tex:281-283`).
- `Papers.arxiv_2108_02655.greedyHighDegreeOrient_valid_degreeBound`: specialization to the
  paper's threshold `degreeBound N = ⌊log₂ N⌋ + 1` for `Fintype.card V ≤ N`.
-/

public section

namespace Papers.arxiv_2108_02655

open Combinatorics SimpleGraph

/-- The paper's high-degree threshold `⌊log₂ n⌋ + 1` (`main.tex:267`). -/
@[expose] def degreeBound (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem degreeBound_eq (n : ℕ) : degreeBound n = Nat.log 2 n + 1 := rfl

theorem degreeBound_pos (n : ℕ) : 0 < degreeBound n := Nat.succ_pos _

theorem lt_two_pow_degreeBound (n : ℕ) : n < 2 ^ degreeBound n :=
  Nat.lt_pow_succ_log_self (by omega) n

/-- An orientation of a multigraph `M : Combinatorics.Multigraph V E`, assigning to each edge
`e : E` a tail `tail e` and head `head e` matching `M.ends e`. -/
@[ext] structure MultigraphOrientation {V E : Type*} (M : Multigraph V E) where
  /-- Source (tail) vertex of each oriented edge. -/
  tail : E → V
  /-- Target (head) vertex of each oriented edge. -/
  head : E → V
  /-- Oriented endpoints match the multigraph edge endpoints. -/
  ends_eq : ∀ e : E, M.ends e = s(tail e, head e)

/-- A multigraph orientation `o` is `d`-high-degree sinkless if every vertex of degree at least `d`
has at least one outgoing edge. -/
def IsHighDegreeSinkless {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (o : MultigraphOrientation M) : Prop :=
  ∀ v : V, d ≤ M.vertexDegree v → ∃ e : E, o.tail e = v

theorem isHighDegreeSinkless_iff {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (o : MultigraphOrientation M) :
    IsHighDegreeSinkless M d o ↔ ∀ v : V, d ≤ M.vertexDegree v → ∃ e : E, o.tail e = v :=
  Iff.rfl

/-- A vertex `v` is satisfied under a partial orientation `dir` if either its degree is below `d`
or it already has an incident edge oriented away from `v`. -/
def isSatisfied {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (dir : E → Option (V × V)) (v : V) : Prop :=
  M.vertexDegree v < d ∨ ∃ e : E, ∃ w : V, dir e = some (v, w)

theorem isSatisfied_iff {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (dir : E → Option (V × V)) (v : V) :
    isSatisfied M d dir v ↔ M.vertexDegree v < d ∨ ∃ e : E, ∃ w : V, dir e = some (v, w) :=
  Iff.rfl

/-- Number of already-processed edges incident to `v` under a partial orientation `dir`. -/
noncomputable def processedIncCount {V E : Type*} [Fintype E] (M : Multigraph V E)
    (dir : E → Option (V × V)) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : E => (dir e).isSome ∧ v ∈ M.ends e).card

theorem processedIncCount_eq_card_filter {V E : Type*} [Fintype E] (M : Multigraph V E)
    (dir : E → Option (V × V)) (v : V) (s : Finset E)
    (hs : ∀ e : E, e ∈ s ↔ (dir e).isSome ∧ v ∈ M.ends e) :
    processedIncCount M dir v = s.card := by
  classical
  dsimp only [processedIncCount]
  congr 1
  ext e
  simp [hs e]

/-- Single edge-processing step of the greedy algorithm `A` (`main.tex:276-279`) on edge `e`
with endpoints `(u, v)`. -/
noncomputable def greedyOrientStep {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (dir : E → Option (V × V)) (e : E) (u v : V) : E → Option (V × V) := by
  classical
  let choice : V × V :=
    if isSatisfied M d dir u then (v, u)
    else if isSatisfied M d dir v then (u, v)
    else if processedIncCount M dir u ≤ processedIncCount M dir v then (v, u)
    else (u, v)
  exact fun e' => if e' = e then some choice else dir e'

theorem greedyOrientStep_ne {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (dir : E → Option (V × V)) {e e' : E} (hne : e' ≠ e) (u v : V) :
    greedyOrientStep M d dir e u v e' = dir e' := by
  classical
  simp [greedyOrientStep, hne]

theorem greedyOrientStep_self_of_sat_left {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (dir : E → Option (V × V)) (e : E) {u v : V} (hu : isSatisfied M d dir u) :
    greedyOrientStep M d dir e u v e = some (v, u) := by
  classical
  simp [greedyOrientStep, hu]

theorem greedyOrientStep_self_of_sat_right {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (dir : E → Option (V × V)) (e : E) {u v : V}
    (hu : ¬ isSatisfied M d dir u) (hv : isSatisfied M d dir v) :
    greedyOrientStep M d dir e u v e = some (u, v) := by
  classical
  simp [greedyOrientStep, hu, hv]

theorem greedyOrientStep_self_of_count_le {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (dir : E → Option (V × V)) (e : E) {u v : V}
    (hu : ¬ isSatisfied M d dir u) (hv : ¬ isSatisfied M d dir v)
    (hcnt : processedIncCount M dir u ≤ processedIncCount M dir v) :
    greedyOrientStep M d dir e u v e = some (v, u) := by
  classical
  simp [greedyOrientStep, hu, hv, hcnt]

theorem greedyOrientStep_self_of_count_gt {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (dir : E → Option (V × V)) (e : E) {u v : V}
    (hu : ¬ isSatisfied M d dir u) (hv : ¬ isSatisfied M d dir v)
    (hcnt : ¬ processedIncCount M dir u ≤ processedIncCount M dir v) :
    greedyOrientStep M d dir e u v e = some (u, v) := by
  classical
  simp [greedyOrientStep, hu, hv, hcnt]

/-- Fold `greedyOrientStep` over a list of edges `es`, using endpoint ordering `pick`. -/
noncomputable def greedyOrientFold {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) }) :
    List E → (E → Option (V × V)) → (E → Option (V × V))
  | [], dir => dir
  | e :: es, dir =>
    greedyOrientFold M d pick es (greedyOrientStep M d dir e (pick e).1.1 (pick e).1.2)

theorem greedyOrientFold_nil {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) }) (dir : E → Option (V × V)) :
    greedyOrientFold M d pick [] dir = dir := by
  simp [greedyOrientFold]

theorem greedyOrientFold_cons {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) }) (e : E) (es : List E)
    (dir : E → Option (V × V)) :
    greedyOrientFold M d pick (e :: es) dir =
      greedyOrientFold M d pick es (greedyOrientStep M d dir e (pick e).1.1 (pick e).1.2) := by
  simp [greedyOrientFold]

theorem greedyOrientFold_append {V E : Type*} [Fintype E] (M : Multigraph V E) (d : ℕ)
    (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) }) (es₁ es₂ : List E)
    (dir : E → Option (V × V)) :
    greedyOrientFold M d pick (es₁ ++ es₂) dir =
      greedyOrientFold M d pick es₂ (greedyOrientFold M d pick es₁ dir) := by
  induction es₁ generalizing dir with
  | nil => simp [greedyOrientFold]
  | cons a as ih => simp [greedyOrientFold, ih]

theorem greedyOrientFold_preserves_of_not_mem {V E : Type*} [Fintype E] (M : Multigraph V E)
    (d : ℕ) (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) }) (es : List E)
    (dir : E → Option (V × V)) {e : E} (he : e ∉ es) :
    greedyOrientFold M d pick es dir e = dir e := by
  induction es generalizing dir with
  | nil => simp [greedyOrientFold]
  | cons a as ih =>
    have hne : e ≠ a := fun h => he (h ▸ List.mem_cons_self ..)
    have hnot : e ∉ as := fun h => he (List.mem_cons_of_mem a h)
    rw [greedyOrientFold_cons, ih _ hnot, greedyOrientStep_ne M d dir hne]

/-! ### Invariant for the Rule-2 connected-component proof -/

private noncomputable def compCard {V : Type*} [Fintype V] (R : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => R.Reachable v x).card

private structure GreedyInvariant {V E : Type*} [Fintype V] [Fintype E]
    (M : Multigraph V E) (d : ℕ) (dir : E → Option (V × V)) (R : SimpleGraph V) : Prop where
  ends_valid : ∀ e x y, dir e = some (x, y) → M.ends e = s(x, y)
  unique_unsat : ∀ x y : V, ¬ isSatisfied M d dir x → ¬ isSatisfied M d dir y →
    R.Reachable x y → x = y
  comp_size : ∀ v : V, ¬ isSatisfied M d dir v →
    2 ^ processedIncCount M dir v ≤ compCard R v

private lemma greedyInvariant_init {V E : Type*} [Fintype V] [Fintype E]
    (M : Multigraph V E) (d : ℕ) :
    GreedyInvariant M d (fun _ => none) (⊥ : SimpleGraph V) where
  ends_valid _ _ _ h := by cases h
  unique_unsat x y _ _ h := by
    rw [SimpleGraph.reachable_bot] at h
    exact h
  comp_size v _ := by
    classical
    have hcnt : processedIncCount M (fun _ => none) v = 0 := by
      simp [processedIncCount]
    have hcard : compCard (⊥ : SimpleGraph V) v = 1 := by
      have hfilt : (Finset.univ.filter fun x : V => (⊥ : SimpleGraph V).Reachable v x) = {v} := by
        ext x
        simp [SimpleGraph.reachable_bot, eq_comm]
      simpa [compCard] using congrArg Finset.card hfilt
    rw [hcnt, hcard]
    simp

private lemma isSatisfied_mono_step {V E : Type*} [Fintype E] {M : Multigraph V E} {d : ℕ}
    {dir : E → Option (V × V)} {e : E} (he : dir e = none) {u v w : V}
    (hw : isSatisfied M d dir w) :
    isSatisfied M d (greedyOrientStep M d dir e u v) w := by
  classical
  rcases hw with hdeg | ⟨e', z, he'⟩
  · exact Or.inl hdeg
  · refine Or.inr ⟨e', z, ?_⟩
    have hne : e' ≠ e := by
      rintro rfl
      rw [he] at he'
      cases he'
    simp [greedyOrientStep, hne, he']

private lemma processedIncCount_step_not_mem {V E : Type*} [Fintype E] {M : Multigraph V E}
    {d : ℕ} {dir : E → Option (V × V)} {e : E} {u v w : V} (hw : w ∉ M.ends e) :
    processedIncCount M (greedyOrientStep M d dir e u v) w = processedIncCount M dir w := by
  classical
  simp only [processedIncCount]
  refine congrArg Finset.card ?_
  ext e'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : e' = e
  · subst h
    simp [hw]
  · simp [greedyOrientStep, h]

private lemma processedIncCount_step_mem {V E : Type*} [Fintype E] {M : Multigraph V E}
    {d : ℕ} {dir : E → Option (V × V)} {e : E} (he : dir e = none) {u v w : V}
    (hw : w ∈ M.ends e) :
    processedIncCount M (greedyOrientStep M d dir e u v) w = processedIncCount M dir w + 1 := by
  classical
  simp only [processedIncCount]
  have hnot : e ∉ Finset.univ.filter fun e' : E => (dir e').isSome ∧ w ∈ M.ends e' := by
    simp [he]
  rw [← Finset.card_insert_of_notMem hnot]
  refine congrArg Finset.card ?_
  ext e'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases h : e' = e
  · subst h
    simp [greedyOrientStep, hw]
  · simp [greedyOrientStep, h]

private lemma reachable_sup_edge_iff {V : Type*} (R : SimpleGraph V) (u v x y : V) :
    (R ⊔ SimpleGraph.edge u v).Reachable x y ↔
      R.Reachable x y ∨
        (R.Reachable x u ∧ R.Reachable v y) ∨
        (R.Reachable x v ∧ R.Reachable u y) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl Reachable.rfl
    | @cons a b c hab q ih =>
      rw [SimpleGraph.sup_adj, SimpleGraph.adj_edge] at hab
      rcases hab with habR | ⟨hsym, _⟩
      · have hrab : R.Reachable a b := habR.reachable
        rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
        · exact Or.inl (hrab.trans hbc)
        · exact Or.inr (Or.inl ⟨hrab.trans hbu, hvc⟩)
        · exact Or.inr (Or.inr ⟨hrab.trans hbv, huc⟩)
      · rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
          · exact Or.inr (Or.inl ⟨Reachable.rfl, hbc⟩)
          · exact Or.inr (Or.inl ⟨Reachable.rfl, hvc⟩)
          · exact Or.inl huc
        · rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
          · exact Or.inr (Or.inr ⟨Reachable.rfl, hbc⟩)
          · exact Or.inl hvc
          · exact Or.inr (Or.inr ⟨Reachable.rfl, huc⟩)
  · rintro (hxy | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩)
    · exact hxy.mono le_sup_left
    · by_cases huv : u = v
      · subst huv
        exact (hxu.trans hvy).mono le_sup_left
      · have hedge : (R ⊔ SimpleGraph.edge u v).Adj u v :=
          Or.inr ((SimpleGraph.adj_edge u v).2 ⟨rfl, huv⟩)
        exact ((hxu.mono le_sup_left).trans hedge.reachable).trans (hvy.mono le_sup_left)
    · by_cases huv : u = v
      · subst huv
        exact (hxv.trans huy).mono le_sup_left
      · have hedge : (R ⊔ SimpleGraph.edge u v).Adj v u :=
          Or.inr ((SimpleGraph.adj_edge u v).2 ⟨Sym2.eq_swap, fun h => huv h.symm⟩)
        exact ((hxv.mono le_sup_left).trans hedge.reachable).trans (huy.mono le_sup_left)

private lemma compCard_mono {V : Type*} [Fintype V] {R₁ R₂ : SimpleGraph V} (h : R₁ ≤ R₂)
    (v : V) : compCard R₁ v ≤ compCard R₂ v := by
  classical
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.mono h

private lemma compCard_sup_edge_ge {V : Type*} [Fintype V] {R : SimpleGraph V} {u v : V}
    (hnot : ¬ R.Reachable u v) :
    compCard R u + compCard R v ≤ compCard (R ⊔ SimpleGraph.edge u v) u := by
  classical
  let Cu := Finset.univ.filter fun x => R.Reachable u x
  let Cv := Finset.univ.filter fun x => R.Reachable v x
  have hdisj : Disjoint Cu Cv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [Cu, Cv, Finset.mem_filter, Finset.mem_univ, true_and] at hxu hxv
    exact hnot (hxu.trans hxv.symm)
  have hsub : Cu ∪ Cv ⊆ Finset.univ.filter fun x => (R ⊔ SimpleGraph.edge u v).Reachable u x := by
    intro x hx
    simp only [Finset.mem_union, Cu, Cv, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [reachable_sup_edge_iff]
    rcases hx with hxu | hxv
    · exact Or.inl hxu
    · exact Or.inr (Or.inl ⟨Reachable.rfl, hxv⟩)
  calc compCard R u + compCard R v
      = Cu.card + Cv.card := rfl
    _ = (Cu ∪ Cv).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ.filter fun x => (R ⊔ SimpleGraph.edge u v).Reachable u x).card :=
        Finset.card_le_card hsub
    _ = compCard (R ⊔ SimpleGraph.edge u v) u := rfl

private lemma greedyInvariant_step {V E : Type*} [Fintype V] [Fintype E]
    {M : Multigraph V E} {d : ℕ} {dir : E → Option (V × V)} {R : SimpleGraph V}
    (hinv : GreedyInvariant M d dir R) {e : E} (he : dir e = none) {u v : V}
    (hends : M.ends e = s(u, v)) :
    ∃ R' : SimpleGraph V, GreedyInvariant M d (greedyOrientStep M d dir e u v) R' := by
  classical
  let dir' := greedyOrientStep M d dir e u v
  have hends_valid' : ∀ e' x y, dir' e' = some (x, y) → M.ends e' = s(x, y) := by
    intro e' x y h
    by_cases he' : e' = e
    · subst he'
      simp only [dir', greedyOrientStep, ↓reduceIte, Option.some.injEq] at h
      split_ifs at h <;> cases h
      · rw [hends, Sym2.eq_swap]
      · exact hends
      · rw [hends, Sym2.eq_swap]
      · exact hends
    · simp only [dir', greedyOrientStep, he', ↓reduceIte] at h
      exact hinv.ends_valid e' x y h
  by_cases hsat_u : isSatisfied M d dir u
  · have hdir_e : dir' e = some (v, u) := by simp [dir', greedyOrientStep, hsat_u]
    have hsat_u' : isSatisfied M d dir' u := isSatisfied_mono_step he hsat_u
    have hsat_v' : isSatisfied M d dir' v := Or.inr ⟨e, u, hdir_e⟩
    refine ⟨R, hends_valid', fun x y hx hy hxy =>
      hinv.unique_unsat x y (fun h => hx (isSatisfied_mono_step he h))
        (fun h => hy (isSatisfied_mono_step he h)) hxy, fun w hw => ?_⟩
    have hwnot : w ∉ M.ends e := by
      rw [hends, Sym2.mem_iff]
      rintro (rfl | rfl)
      · exact hw hsat_u'
      · exact hw hsat_v'
    rw [processedIncCount_step_not_mem hwnot]
    exact hinv.comp_size w (fun h => hw (isSatisfied_mono_step he h))
  · by_cases hsat_v : isSatisfied M d dir v
    · have hdir_e : dir' e = some (u, v) := by simp [dir', greedyOrientStep, hsat_u, hsat_v]
      have hsat_u' : isSatisfied M d dir' u := Or.inr ⟨e, v, hdir_e⟩
      have hsat_v' : isSatisfied M d dir' v := isSatisfied_mono_step he hsat_v
      refine ⟨R, hends_valid', fun x y hx hy hxy =>
        hinv.unique_unsat x y (fun h => hx (isSatisfied_mono_step he h))
          (fun h => hy (isSatisfied_mono_step he h)) hxy, fun w hw => ?_⟩
      have hwnot : w ∉ M.ends e := by
        rw [hends, Sym2.mem_iff]
        rintro (rfl | rfl)
        · exact hw hsat_u'
        · exact hw hsat_v'
      rw [processedIncCount_step_not_mem hwnot]
      exact hinv.comp_size w (fun h => hw (isSatisfied_mono_step he h))
    · by_cases huv : u = v
      · subst huv
        have hdir_e : dir' e = some (u, u) := by simp [dir', greedyOrientStep, hsat_u]
        have hsat_u' : isSatisfied M d dir' u := Or.inr ⟨e, u, hdir_e⟩
        refine ⟨R, hends_valid', fun x y hx hy hxy =>
          hinv.unique_unsat x y (fun h => hx (isSatisfied_mono_step he h))
            (fun h => hy (isSatisfied_mono_step he h)) hxy, fun w hw => ?_⟩
        have hwnot : w ∉ M.ends e := by
          rw [hends, Sym2.mem_iff]
          rintro (rfl | rfl) <;> exact hw hsat_u'
        rw [processedIncCount_step_not_mem hwnot]
        exact hinv.comp_size w (fun h => hw (isSatisfied_mono_step he h))
      · have hnot_reach : ¬ R.Reachable u v :=
          fun hr => huv (hinv.unique_unsat u v hsat_u hsat_v hr)
        let R' := R ⊔ SimpleGraph.edge u v
        by_cases hle : processedIncCount M dir u ≤ processedIncCount M dir v
        · have hdir_e : dir' e = some (v, u) := by
            simp [dir', greedyOrientStep, hsat_u, hsat_v, hle]
          have hsat_v' : isSatisfied M d dir' v := Or.inr ⟨e, u, hdir_e⟩
          refine ⟨R', hends_valid', ?_, ?_⟩
          · intro x y hx hy hxy
            have hx0 : ¬ isSatisfied M d dir x := fun h => hx (isSatisfied_mono_step he h)
            have hy0 : ¬ isSatisfied M d dir y := fun h => hy (isSatisfied_mono_step he h)
            have hxv : ¬ R.Reachable x v := fun hr => by
              have hx_eq : x = v := hinv.unique_unsat x v hx0 hsat_v hr
              exact hx (hx_eq.symm ▸ hsat_v')
            have hyv : ¬ R.Reachable y v := fun hr => by
              have hy_eq : y = v := hinv.unique_unsat y v hy0 hsat_v hr
              exact hy (hy_eq.symm ▸ hsat_v')
            rw [reachable_sup_edge_iff] at hxy
            rcases hxy with hR | ⟨_, hvy⟩ | ⟨hxv', _⟩
            · exact hinv.unique_unsat x y hx0 hy0 hR
            · exact absurd hvy.symm hyv
            · exact absurd hxv' hxv
          · intro w hw
            have hw0 : ¬ isSatisfied M d dir w := fun h => hw (isSatisfied_mono_step he h)
            by_cases hwu : w = u
            · subst hwu
              have humem : w ∈ M.ends e := by rw [hends]; exact Sym2.mem_mk_left w v
              rw [processedIncCount_step_mem he humem]
              have hcu := hinv.comp_size w hsat_u
              have hcv := hinv.comp_size v hsat_v
              have hpow : 2 ^ processedIncCount M dir w ≤ 2 ^ processedIncCount M dir v :=
                Nat.pow_le_pow_right (by omega) hle
              have hadd := compCard_sup_edge_ge hnot_reach
              dsimp only [R']
              rw [pow_succ]
              omega
            · have hwnot : w ∉ M.ends e := by
                rw [hends, Sym2.mem_iff]
                rintro (rfl | rfl)
                · exact hwu rfl
                · exact hw hsat_v'
              rw [processedIncCount_step_not_mem hwnot]
              exact (hinv.comp_size w hw0).trans (compCard_mono le_sup_left w)
        · have hlt : processedIncCount M dir v < processedIncCount M dir u := not_le.1 hle
          have hdir_e : dir' e = some (u, v) := by
            simp [dir', greedyOrientStep, hsat_u, hsat_v, hle]
          have hsat_u' : isSatisfied M d dir' u := Or.inr ⟨e, v, hdir_e⟩
          refine ⟨R', hends_valid', ?_, ?_⟩
          · intro x y hx hy hxy
            have hx0 : ¬ isSatisfied M d dir x := fun h => hx (isSatisfied_mono_step he h)
            have hy0 : ¬ isSatisfied M d dir y := fun h => hy (isSatisfied_mono_step he h)
            have hxu : ¬ R.Reachable x u := fun hr => by
              have hx_eq : x = u := hinv.unique_unsat x u hx0 hsat_u hr
              exact hx (hx_eq.symm ▸ hsat_u')
            have hyu : ¬ R.Reachable y u := fun hr => by
              have hy_eq : y = u := hinv.unique_unsat y u hy0 hsat_u hr
              exact hy (hy_eq.symm ▸ hsat_u')
            rw [reachable_sup_edge_iff] at hxy
            rcases hxy with hR | ⟨hxu', _⟩ | ⟨_, huy⟩
            · exact hinv.unique_unsat x y hx0 hy0 hR
            · exact absurd hxu' hxu
            · exact absurd huy.symm hyu
          · intro w hw
            have hw0 : ¬ isSatisfied M d dir w := fun h => hw (isSatisfied_mono_step he h)
            by_cases hwv : w = v
            · subst hwv
              have hvmem : w ∈ M.ends e := by rw [hends]; exact Sym2.mem_mk_right u w
              rw [processedIncCount_step_mem he hvmem]
              have hcu := hinv.comp_size u hsat_u
              have hcv := hinv.comp_size w hsat_v
              have hpow : 2 ^ processedIncCount M dir w ≤ 2 ^ processedIncCount M dir u :=
                Nat.pow_le_pow_right (by omega) hlt.le
              have hsym : R ⊔ SimpleGraph.edge u w = R ⊔ SimpleGraph.edge w u := by
                have hedge_symm : SimpleGraph.edge u w = SimpleGraph.edge w u := by
                  ext a b
                  simp [SimpleGraph.adj_edge, Sym2.eq_swap]
                rw [hedge_symm]
              have hadd := compCard_sup_edge_ge (fun hr => hnot_reach hr.symm)
              rw [← hsym] at hadd
              dsimp only [R']
              rw [pow_succ]
              omega
            · have hwnot : w ∉ M.ends e := by
                rw [hends, Sym2.mem_iff]
                rintro (rfl | rfl)
                · exact hw hsat_u'
                · exact hwv rfl
              rw [processedIncCount_step_not_mem hwnot]
              exact (hinv.comp_size w hw0).trans (compCard_mono le_sup_left w)

private lemma greedyOrientFold_inv {V E : Type*} [Fintype V] [Fintype E]
    (M : Multigraph V E) (d : ℕ)
    (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) }) :
    ∀ (es : List E) (dir : E → Option (V × V)),
      es.Nodup →
      (∀ e ∈ es, dir e = none) →
      (∃ R : SimpleGraph V, GreedyInvariant M d dir R) →
      (∀ e ∈ es, (greedyOrientFold M d pick es dir e).isSome) ∧
      (∀ e, (dir e).isSome → greedyOrientFold M d pick es dir e = dir e) ∧
      ∃ R' : SimpleGraph V, GreedyInvariant M d (greedyOrientFold M d pick es dir) R'
  | [], dir, _, _, hinv =>
    ⟨(fun _ h => by cases h), (fun _ _ => rfl), hinv⟩
  | e :: es, dir, hnd, hnone, ⟨R, hinv⟩ => by
    rw [List.nodup_cons] at hnd
    obtain ⟨he_not_es, hnd_es⟩ := hnd
    have he_none : dir e = none := hnone e (List.mem_cons_self ..)
    let dir₁ := greedyOrientStep M d dir e (pick e).1.1 (pick e).1.2
    have hnone₁ : ∀ e' ∈ es, dir₁ e' = none := by
      intro e' he'
      have hne : e' ≠ e := fun h => he_not_es (h ▸ he')
      simp only [dir₁, greedyOrientStep, hne, ↓reduceIte]
      exact hnone e' (List.mem_cons_of_mem e he')
    have hinv₁ := greedyInvariant_step hinv he_none (pick e).2
    obtain ⟨hsome_es, hpres_es, hinv_final⟩ :=
      greedyOrientFold_inv M d pick es dir₁ hnd_es hnone₁ hinv₁
    refine ⟨?_, ?_, hinv_final⟩
    · intro e' he'
      simp only [greedyOrientFold]
      rcases List.mem_cons.1 he' with heq | he'_es
      · subst heq
        have hdir₁_e : (dir₁ e').isSome := by simp [dir₁, greedyOrientStep]
        rw [hpres_es e' hdir₁_e]
        exact hdir₁_e
      · exact hsome_es e' he'_es
    · intro e' hsome
      simp only [greedyOrientFold]
      have hne : e' ≠ e := by
        rintro rfl
        simp [he_none] at hsome
      have hdir₁_eq : dir₁ e' = dir e' := by simp [dir₁, greedyOrientStep, hne]
      rw [hpres_es e' (hdir₁_eq ▸ hsome), hdir₁_eq]

/-- Convert the completed output of `greedyOrientFold` over a complete duplicate-free edge list
into a `MultigraphOrientation M`. -/
noncomputable def greedyHighDegreeOrient {V E : Type*} [Fintype V] [Fintype E]
    (M : Multigraph V E) (d : ℕ)
    (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) })
    (es : List E) (hnd : es.Nodup) (hmem : ∀ e : E, e ∈ es) :
    MultigraphOrientation M :=
  let dir := greedyOrientFold M d pick es (fun _ => none)
  have hres := greedyOrientFold_inv M d pick es (fun _ => none) hnd (fun _ _ => rfl)
    ⟨⊥, greedyInvariant_init M d⟩
  { tail := fun e => (Option.get (dir e) (hres.1 e (hmem e))).1
    head := fun e => (Option.get (dir e) (hres.1 e (hmem e))).2
    ends_eq := fun e => by
      obtain ⟨R', hinv'⟩ := hres.2.2
      have hsome := hres.1 e (hmem e)
      have heq : dir e = some (Option.get (dir e) hsome) := (Option.some_get hsome).symm
      exact hinv'.ends_valid e _ _ heq }

theorem greedyHighDegreeOrient_tail_eq {V E : Type*} [Fintype V] [Fintype E]
    (M : Multigraph V E) (d : ℕ)
    (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) })
    (es : List E) (hnd : es.Nodup) (hmem : ∀ e : E, e ∈ es) {e : E} {u v : V}
    (heq : greedyOrientFold M d pick es (fun _ => none) e = some (u, v)) :
    (greedyHighDegreeOrient M d pick es hnd hmem).tail e = u := by
  simp only [greedyHighDegreeOrient]
  have hget : ∀ (h : (greedyOrientFold M d pick es (fun _ => none) e).isSome),
      (Option.get (greedyOrientFold M d pick es (fun _ => none) e) h).1 = u := fun h => by
    simp [heq]
  exact hget _

/-- **Lemma (Section 3.1, `main.tex:281-283`)**: For any finite multigraph `M` with
`Fintype.card V < 2 ^ d`, the greedy algorithm `A` produces a valid `d`-high-degree sinkless
orientation for every edge processing order `es` and arbitrary tie-breaking `pick`. -/
theorem greedyHighDegreeOrient_valid {V E : Type*} [Fintype V] [Fintype E]
    (M : Multigraph V E) {d : ℕ} (hcard : Fintype.card V < 2 ^ d)
    (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) })
    (es : List E) (hnd : es.Nodup) (hmem : ∀ e : E, e ∈ es) :
    IsHighDegreeSinkless M d (greedyHighDegreeOrient M d pick es hnd hmem) := by
  classical
  let dir := greedyOrientFold M d pick es (fun _ => none)
  have hres := greedyOrientFold_inv M d pick es (fun _ => none) hnd (fun _ _ => rfl)
    ⟨⊥, greedyInvariant_init M d⟩
  obtain ⟨R', hinv'⟩ := hres.2.2
  rw [isHighDegreeSinkless_iff]
  intro v hdeg
  by_contra hnosink
  push Not at hnosink
  have hunsat : ¬ isSatisfied M d dir v := by
    rintro (hlt | ⟨e, w, he⟩)
    · omega
    · have hsome := hres.1 e (hmem e)
      have htail : (greedyHighDegreeOrient M d pick es hnd hmem).tail e = v := by
        change (Option.get (dir e) hsome).1 = v
        simp [he]
      exact hnosink e htail
  have hnoloop : ∀ e : E, M.ends e ≠ s(v, v) := by
    intro e he_loop
    have hsome := hres.1 e (hmem e)
    let p := Option.get (dir e) hsome
    have hdir_e : dir e = some p := (Option.some_get hsome).symm
    have hends_e := hinv'.ends_valid e p.1 p.2 hdir_e
    rw [he_loop, Sym2.eq_iff] at hends_e
    have hp1 : p.1 = v := by
      rcases hends_e with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1.symm
      · exact h2.symm
    have hp_eq : p = (v, p.2) := Prod.ext hp1 rfl
    exact hunsat (Or.inr ⟨e, p.2, by rw [hdir_e, hp_eq]⟩)
  have hcnt_eq : processedIncCount M dir v = M.vertexDegree v := by
    rw [M.vertexDegree_eq_card_nonloop_add_two_mul_card_loop v]
    have hloop_empty : (Finset.univ.filter fun e : E => M.ends e = s(v, v)) = ∅ := by
      ext e
      simp [hnoloop e]
    rw [hloop_empty, Finset.card_empty, mul_zero, add_zero]
    simp only [processedIncCount]
    refine congrArg Finset.card ?_
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, hnoloop e⟩, fun h => ⟨hres.1 e (hmem e), h.1⟩⟩
  have hbound := hinv'.comp_size v hunsat
  rw [hcnt_eq] at hbound
  have hcomp_le : compCard R' v ≤ Fintype.card V := by
    simp only [compCard]
    exact Finset.card_le_univ _
  have hpow_le : 2 ^ d ≤ 2 ^ M.vertexDegree v := Nat.pow_le_pow_right (by omega) hdeg
  omega

/-- Specialization of `greedyHighDegreeOrient_valid` to the paper's threshold
`degreeBound N = ⌊log₂ N⌋ + 1` whenever the multigraph has at most `N` vertices. -/
theorem greedyHighDegreeOrient_valid_degreeBound {V E : Type*} [Fintype V] [Fintype E]
    (M : Multigraph V E) {N : ℕ} (hN : Fintype.card V ≤ N)
    (pick : (e : E) → { p : V × V // M.ends e = s(p.1, p.2) })
    (es : List E) (hnd : es.Nodup) (hmem : ∀ e : E, e ∈ es) :
    IsHighDegreeSinkless M (degreeBound N)
      (greedyHighDegreeOrient M (degreeBound N) pick es hnd hmem) :=
  greedyHighDegreeOrient_valid M (hN.trans_lt (lt_two_pow_degreeBound N)) pick es hnd hmem

end Papers.arxiv_2108_02655
