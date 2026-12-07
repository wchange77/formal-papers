module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Luis Vaz Mayato,
   "Environment-Sensitive Lexicographic Disambiguation for Contextual Parsing",
   arXiv:2607.07728, https://arxiv.org/abs/2607.07728. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2607_07728.Algorithm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Memoized Exploratory & Definitive Disambiguation with `TimeM` Accounting

This module formalizes the exploratory cache, per-node and amortized time bounds of Section 4.5
(`main.tex:189, 227-265`), the context-safe cache-flushing repair of `main.tex:234`, and the
single-visit definitive traversal property (`t ≤ n`, `main.tex:118`) for positive-span
grammar-compatible SPPFs in `arXiv:2607.07728`.

## Main definitions

* `Papers.arxiv_2607_07728.MemoCache`: Finite exploratory cache tracking cached backpointer
  nodes and exact size `cache.size`.
* `Papers.arxiv_2607_07728.memoExploreM`, `Papers.arxiv_2607_07728.solveCandidatesMemoM`,
  `Papers.arxiv_2607_07728.memoRunM`, `Papers.arxiv_2607_07728.memoRunFlushM`:
  `Cslib.Algorithms.Lean.TimeM ℕ`-instrumented memoized exploratory and definitive solvers.
* `Papers.arxiv_2607_07728.ExploreContextInvariant`: Semantic context-invariance condition
  under which a single global `BP`-only cache matches unmemoized `run`.

## Main results

* `Papers.arxiv_2607_07728.memoExploreM_sound_and_time_le`: Fixed-context memoization equals
  unmemoized `exploreBuild`, stores at most `n = |B|` entries, and runs in at most
  `1 + 6 * (r + 1) * B.totalDerivCount` ticks.
* `Papers.arxiv_2607_07728.memoSolveM_cached_time_le`: Per-node resolution cost
  `≤ 4 * |derivs h| * r + 1` ticks (`O(|H| · r)`, `main.tex:242`).
* `Papers.arxiv_2607_07728.memoRunM_sound_and_time_le`: Full memoized run soundness and
  `≤ 12 * (r + 1) * B.totalDerivCount` time bound under single-visit definitive traversal.
* `Papers.arxiv_2607_07728.memoRunFlushM_sound`: Unconditional soundness of cache-flushing
  memoization for arbitrary host contexts (sharp repair of `main.tex:234`).
* `Papers.arxiv_2607_07728.definitiveVisits_nodup_of_positiveSpans`: Every positive-span
  grammar-compatible SPPF without unit productions visits each backpointer at most once
  definitively (`t ≤ n`, `main.tex:118`).
-/

public section

namespace Papers.arxiv_2607_07728

open Cslib.Algorithms.Lean
open scoped BigOperators

variable {BP Node Ctx : Type*}

/-! ### Finite Exploratory Cache (`MemoCache`) -/

/-- A finite memoization table mapping cached backpointers to their exploratorily built AST
nodes (`main.tex:189, 236, 276`). -/
@[ext]
structure MemoCache (BP Node : Type*) where
  /-- Lookup function returning `some n` iff `h` is cached. -/
  lookup : BP → Option Node
  /-- Finite domain of currently cached backpointers. -/
  dom : Finset BP
  /-- Exact agreement between `dom` and definedness of `lookup`. -/
  mem_dom_iff : ∀ h, h ∈ dom ↔ (lookup h).isSome

namespace MemoCache

/-- The empty exploratory cache. -/
def empty : MemoCache BP Node where
  lookup := fun _ => none
  dom := ∅
  mem_dom_iff := fun _ => by simp

/-- Number of cached entries stored in `cache`. -/
def size (cache : MemoCache BP Node) : ℕ :=
  cache.dom.card

/-- Inserts `(h, n)` into `cache`. -/
def insert [DecidableEq BP] (cache : MemoCache BP Node) (h : BP) (n : Node) :
    MemoCache BP Node where
  lookup := fun x => if x = h then some n else cache.lookup x
  dom := Insert.insert h cache.dom
  mem_dom_iff := fun x => by
    by_cases hx : x = h
    · subst hx; simp
    · simp [hx, cache.mem_dom_iff x]

@[simp]
theorem lookup_empty (h : BP) : (empty : MemoCache BP Node).lookup h = none := by
  unfold empty; rfl

@[simp]
theorem dom_empty : (empty : MemoCache BP Node).dom = ∅ := by
  unfold empty; rfl

@[simp]
theorem size_empty : (empty : MemoCache BP Node).size = 0 := by
  unfold size empty; simp

/-- `cache.size` equals `cache.dom.card`. -/
theorem size_eq_card (cache : MemoCache BP Node) : cache.size = cache.dom.card := by
  unfold size; rfl

@[simp]
theorem lookup_insert_self [DecidableEq BP] (cache : MemoCache BP Node) (h : BP) (n : Node) :
    (cache.insert h n).lookup h = some n := by
  simp [insert]

theorem lookup_insert_of_ne [DecidableEq BP] (cache : MemoCache BP Node) {h x : BP} (n : Node)
    (hne : x ≠ h) : (cache.insert h n).lookup x = cache.lookup x := by
  simp [insert, hne]

@[simp]
theorem dom_insert [DecidableEq BP] (cache : MemoCache BP Node) (h : BP) (n : Node) :
    (cache.insert h n).dom = Insert.insert h cache.dom := by
  unfold insert; rfl

theorem subset_dom_insert [DecidableEq BP] (cache : MemoCache BP Node) (h : BP) (n : Node) :
    cache.dom ⊆ (cache.insert h n).dom := by
  rw [dom_insert]
  exact Finset.subset_insert h cache.dom

/-- Cache size is bounded by `B.size` whenever all cached entries belong to `B.nodes`
(`main.tex:276`). -/
theorem size_le_sppf_size {cache : MemoCache BP Node} {B : SPPF BP}
    (hsub : cache.dom ⊆ B.nodes) : cache.size ≤ B.size := by
  rw [size_eq_card, B.size_eq_card]
  exact Finset.card_le_card hsub

/-- Semantic validity of `cache` with respect to an SPPF `B` and node semantics `eval`. -/
def ValidFor (cache : MemoCache BP Node) (B : SPPF BP) (eval : BP → Node) : Prop :=
  cache.dom ⊆ B.nodes ∧ ∀ h n, cache.lookup h = some n → eval h = n

theorem validFor_empty (B : SPPF BP) (eval : BP → Node) :
    (empty : MemoCache BP Node).ValidFor B eval :=
  ⟨by rw [dom_empty]; exact Finset.empty_subset _, fun _ _ h => by simp at h⟩

theorem ValidFor.insert [DecidableEq BP] {cache : MemoCache BP Node} {B : SPPF BP}
    {eval : BP → Node} (hV : cache.ValidFor B eval) {h : BP} (hh : h ∈ B.nodes)
    {n : Node} (hn : eval h = n) :
    (cache.insert h n).ValidFor B eval := by
  refine ⟨by rw [dom_insert]; exact Finset.insert_subset hh hV.1, fun x m hx => ?_⟩
  by_cases hxh : x = h
  · subst hxh
    rw [lookup_insert_self] at hx
    exact hn.trans (Option.some.inj hx)
  · rw [lookup_insert_of_ne cache n hxh] at hx
    exact hV.2 x m hx

end MemoCache

/-! ### Amortized Budget & `TimeM`-Instrumented Operations -/

/-- Amortized local work budget charged to each newly cached backpointer `u`:
`6 * |derivs u| * (r + 1)` ticks (`main.tex:238-265`). -/
def nodeWorkBudget (B : SPPF BP) (r : ℕ) (u : BP) : ℕ :=
  6 * (B.derivs u).card * (r + 1)

/-- Sum of `nodeWorkBudget` over a finite set `S` of backpointers. -/
def setWorkBudget (B : SPPF BP) (r : ℕ) (S : Finset BP) : ℕ :=
  ∑ u ∈ S, nodeWorkBudget B r u

private theorem setWorkBudget_sdiff_add [DecidableEq BP] (B : SPPF BP) (r : ℕ)
    {A C D : Finset BP} (hAC : A ⊆ C) (hCD : C ⊆ D) :
    setWorkBudget B r (C \ A) + setWorkBudget B r (D \ C) = setWorkBudget B r (D \ A) := by
  have hdisj : Disjoint (C \ A) (D \ C) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hunion : (C \ A) ∪ (D \ C) = D \ A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun ⟨hC, hA⟩ => ⟨hCD hC, hA⟩)
        (fun ⟨hD, hC⟩ => ⟨hD, fun hA => hC (hAC hA)⟩),
      fun ⟨hD, hA⟩ => by by_cases hC : x ∈ C <;> [exact Or.inl ⟨hC, hA⟩; exact Or.inr ⟨hD, hC⟩]⟩
  rw [setWorkBudget, setWorkBudget, setWorkBudget, ← Finset.sum_union hdisj, hunion]

private theorem setWorkBudget_insert_sdiff [DecidableEq BP] (B : SPPF BP) (r : ℕ)
    {A C : Finset BP} {h : BP} (hAC : A ⊆ C) (hhC : h ∉ C) :
    setWorkBudget B r (Insert.insert h C \ A) =
      nodeWorkBudget B r h + setWorkBudget B r (C \ A) := by
  have hhA : h ∉ A := fun ha => hhC (hAC ha)
  have heq : Insert.insert h C \ A = Insert.insert h (C \ A) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨hx, hA⟩ => hx.elim Or.inl (fun hC => Or.inr ⟨hC, hA⟩),
      fun hx => hx.elim (fun h0 => ⟨Or.inl h0, h0 ▸ hhA⟩) (fun ⟨hC, hA⟩ => ⟨Or.inr hC, hA⟩)⟩
  rw [setWorkBudget, heq, Finset.sum_insert (fun hmem => hhC (Finset.mem_sdiff.mp hmem).1)]
  rfl

private theorem setWorkBudget_le_total (B : SPPF BP) (r : ℕ) {S : Finset BP} (hS : S ⊆ B.nodes) :
    setWorkBudget B r S ≤ 6 * (r + 1) * B.totalDerivCount := by
  rw [setWorkBudget]
  calc
    ∑ u ∈ S, nodeWorkBudget B r u ≤ ∑ u ∈ B.nodes, nodeWorkBudget B r u :=
      Finset.sum_le_sum_of_subset hS
    _ = 6 * (r + 1) * B.totalDerivCount := by
      rw [B.totalDerivCount_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold nodeWorkBudget
      ring

private theorem maxCandLen_mul_enum_le {B : SPPF BP} {r : ℕ} (hr : B.HasDerivLengthBound r)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum) {h : BP} (hh : h ∈ B.nodes) :
    maxCandLen (enum h) * (4 * (enum h).length) ≤ 4 * (B.derivs h).card * r := by
  have hlen : (enum h).length = (B.derivs h).card := hE.length_eq_card hh
  have hmax : maxCandLen (enum h) ≤ r :=
    maxCandLen_le_of_forall fun d hd => hr.length_le hh ((hE.mem_iff hh d).mp hd)
  rw [hlen]
  calc
    maxCandLen (enum h) * (4 * (B.derivs h).card) ≤ r * (4 * (B.derivs h).card) :=
      Nat.mul_le_mul_right _ hmax
    _ = 4 * (B.derivs h).card * r := by ring

/-- `TimeM`-instrumented tournament fold charging 1 tick per pairwise `choose` comparison. -/
def tournamentFoldM (choose : Node → Node → Bool) (init : Node) :
    List Node → TimeM ℕ Node
  | [] => ⟨init, 0⟩
  | x :: xs =>
    let r := tournamentFoldM choose (tournamentStep choose init x) xs
    ⟨r.ret, 1 + r.time⟩

private theorem tournamentFoldM_spec (choose : Node → Node → Bool) (init : Node) (xs : List Node) :
    (tournamentFoldM choose init xs).ret = tournamentFold choose init xs ∧
    (tournamentFoldM choose init xs).time = xs.length := by
  induction xs generalizing init with
  | nil => simp [tournamentFoldM]
  | cons y ys ih =>
    obtain ⟨hret, htime⟩ := ih (tournamentStep choose init y)
    refine ⟨?_, ?_⟩
    · simp only [tournamentFoldM, hret, tournamentFold_cons]
    · simp only [tournamentFoldM, htime, List.length_cons]
      omega

/-- Evaluates each active candidate's index-`i` backpointer via a cache-threading `TimeM` step,
recording `(d, node)` pairs so each candidate is looked up once per round. -/
def evalPairsMemoM (step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node))
    (i : ℕ) : List (List BP) → MemoCache BP Node →
      TimeM ℕ (Option (List (List BP × Node)) × MemoCache BP Node)
  | [], cache => ⟨(some [], cache), 0⟩
  | d :: ds, cache =>
    match d[i]? with
    | none =>
      let r := evalPairsMemoM step i ds cache
      ⟨r.ret, 1 + r.time⟩
    | some bp =>
      let r1 := step bp cache
      match r1.ret.1 with
      | none => ⟨(none, r1.ret.2), r1.time⟩
      | some n =>
        let r2 := evalPairsMemoM step i ds r1.ret.2
        match r2.ret.1 with
        | none => ⟨(none, r2.ret.2), r1.time + r2.time⟩
        | some rest => ⟨(some ((d, n) :: rest), r2.ret.2), r1.time + r2.time⟩

/-- One `TimeM`-instrumented index-`i` elimination round of `Z`. -/
def solveRoundMemoM [DecidableEq Node] (choose : Node → Node → Bool)
    (step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node))
    (i : ℕ) (cands : List (List BP)) (cache : MemoCache BP Node) :
    TimeM ℕ (Option (List (List BP)) × MemoCache BP Node) :=
  let active := cands.filter (fun d => decide (i < d.length))
  let ep := evalPairsMemoM step i active cache
  match ep.ret.1 with
  | none => ⟨(none, ep.ret.2), cands.length + ep.time⟩
  | some [] => ⟨(some [], ep.ret.2), cands.length + ep.time⟩
  | some ((d₀, n₀) :: rest) =>
    let tm := tournamentFoldM choose n₀ (rest.map Prod.snd)
    let winners :=
      ((d₀, n₀) :: rest).filterMap
        (fun (p : List BP × Node) => if p.2 = tm.ret then some p.1 else none)
    ⟨(some winners, ep.ret.2), cands.length + ep.time + tm.time + (rest.length + 1)⟩

/-- `TimeM`-instrumented elimination loop of `Z`. -/
def solveLoopMemoM [DecidableEq Node] (choose : Node → Node → Bool)
    (step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)) :
    ℕ → ℕ → List (List BP) → MemoCache BP Node →
      TimeM ℕ (Option (List BP) × MemoCache BP Node)
  | _, _, [], cache => ⟨(none, cache), 0⟩
  | _, _, [d], cache => ⟨(some d, cache), 1⟩
  | 0, _, _, cache => ⟨(none, cache), 0⟩
  | steps + 1, i, cands, cache =>
    let r1 := solveRoundMemoM choose step i cands cache
    match r1.ret.1 with
    | none => ⟨(none, r1.ret.2), r1.time⟩
    | some next =>
      let r2 := solveLoopMemoM choose step steps (i + 1) next r1.ret.2
      ⟨r2.ret, r1.time + r2.time⟩

/-- `TimeM`-instrumented `Z` (Solve) over candidate list `cands`. -/
def solveCandidatesMemoM [DecidableEq Node] (choose : Node → Node → Bool)
    (step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node))
    (cands : List (List BP)) (cache : MemoCache BP Node) :
    TimeM ℕ (Option (List BP) × MemoCache BP Node) :=
  solveLoopMemoM choose step (maxCandLen cands) 0 cands cache

/-- Builds a list of child backpointers exploratorily, threading `cache` and accumulating `TimeM`
ticks. -/
def buildExploreChildrenM
    (step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)) :
    List BP → MemoCache BP Node → TimeM ℕ (Option (List Node) × MemoCache BP Node)
  | [], cache => ⟨(some [], cache), 0⟩
  | bp :: bps, cache =>
    let r1 := step bp cache
    match r1.ret.1 with
    | none => ⟨(none, r1.ret.2), r1.time⟩
    | some n =>
      let r2 := buildExploreChildrenM step bps r1.ret.2
      match r2.ret.1 with
      | none => ⟨(none, r2.ret.2), r1.time + r2.time⟩
      | some ns => ⟨(some (n :: ns), r2.ret.2), r1.time + r2.time⟩

/-- Fuel-indexed `TimeM`-instrumented memoized exploratory build `U(h, c, false)`
(`main.tex:189, 231-242`). Cache hits cost 1 tick; cache misses solve `h`, build its selected
derivation's children exploratorily, and insert `(h, node)` into `cache`. -/
def memoExploreFuelM [DecidableEq BP] [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) (c : Ctx) :
    ℕ → BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)
  | 0, _, cache => ⟨(none, cache), 0⟩
  | fuel + 1, h, cache =>
    match cache.lookup h with
    | some n => ⟨(some n, cache), 1⟩
    | none =>
      let s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c fuel) (enum h) cache
      match s1.ret.1 with
      | none => ⟨(none, s1.ret.2), s1.time⟩
      | some d =>
        let s2 := buildExploreChildrenM (memoExploreFuelM B S enum c fuel) d s1.ret.2
        match s2.ret.1 with
        | none => ⟨(none, s2.ret.2), s1.time + s2.time⟩
        | some childNodes =>
          let node := S.buildNode h childNodes
          ⟨(some node, s2.ret.2.insert h node), s1.time + s2.time + 1⟩

/-- Canonical memoized exploratory build using `fuel = B.size`. -/
def memoExploreM [DecidableEq BP] [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) (c : Ctx)
    (h : BP) (cache : MemoCache BP Node) : TimeM ℕ (Option Node × MemoCache BP Node) :=
  memoExploreFuelM B S enum c B.size h cache

/-! ### Correctness & Exact Amortized Time Analysis of `memoExploreM` -/

private structure StepSpec [DecidableEq BP] (B : SPPF BP) (r : ℕ) (evalT : BP → Node)
    (rank : BP → ℕ) (bound : ℕ)
    (step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)) : Prop where
  spec : ∀ bp ∈ B.nodes, rank bp < bound → ∀ cache : MemoCache BP Node,
    cache.ValidFor B evalT →
    let res := step bp cache
    res.ret.1 = some (evalT bp) ∧
    cache.dom ⊆ res.ret.2.dom ∧
    res.ret.2.ValidFor B evalT ∧
    (∀ u ∈ res.ret.2.dom \ cache.dom, rank u ≤ rank bp) ∧
    res.time ≤ 1 + setWorkBudget B r (res.ret.2.dom \ cache.dom)

private theorem filterMap_pairs_snd (evalT : BP → Node) (i : ℕ) (l : List (List BP)) :
    (l.filterMap (fun d => (d[i]?).map (fun bp => (d, evalT bp)))).map Prod.snd =
      l.filterMap (fun d => (d[i]?).map evalT) := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.filterMap_cons]
    cases d[i]? with
    | none => exact ih
    | some bp => simp [ih]

private theorem filterMap_pairs_filter [DecidableEq Node] (evalT : BP → Node) (i : ℕ) (w : Node)
    (l : List (List BP)) :
    (l.filterMap (fun d => (d[i]?).map (fun bp => (d, evalT bp)))).filterMap
      (fun (p : List BP × Node) => if p.2 = w then some p.1 else none) =
      l.filter (fun d =>
        match d[i]? with
        | some bp => decide (evalT bp = w)
        | none => false) := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases d[i]? with
    | none => exact ih
    | some bp =>
      simp only [Option.map_some, List.filterMap_cons]
      by_cases heq : evalT bp = w <;> simp [heq, ih]

private theorem evalPairsMemoM_cons_some
    {step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)}
    {i : ℕ} {d : List BP} {ds : List (List BP)} {cache : MemoCache BP Node}
    {bp : BP} {n : Node} {rest : List (List BP × Node)}
    (hget : d[i]? = some bp)
    (h1 : (step bp cache).ret.1 = some n)
    (h2 : (evalPairsMemoM step i ds (step bp cache).ret.2).ret.1 = some rest) :
    evalPairsMemoM step i (d :: ds) cache =
      ⟨(some ((d, n) :: rest), (evalPairsMemoM step i ds (step bp cache).ret.2).ret.2),
        (step bp cache).time + (evalPairsMemoM step i ds (step bp cache).ret.2).time⟩ := by
  simp only [evalPairsMemoM, hget, h1, h2]

private theorem solveLoopMemoM_succ_some [DecidableEq Node]
    {choose : Node → Node → Bool}
    {step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)}
    {s i : ℕ} {a b : List BP} {rest next : List (List BP)} {cache : MemoCache BP Node}
    (h1 : (solveRoundMemoM choose step i (a :: b :: rest) cache).ret.1 = some next) :
    solveLoopMemoM choose step (s + 1) i (a :: b :: rest) cache =
      ⟨(solveLoopMemoM choose step s (i + 1) next
          (solveRoundMemoM choose step i (a :: b :: rest) cache).ret.2).ret,
        (solveRoundMemoM choose step i (a :: b :: rest) cache).time +
          (solveLoopMemoM choose step s (i + 1) next
            (solveRoundMemoM choose step i (a :: b :: rest) cache).ret.2).time⟩ := by
  simp only [solveLoopMemoM, h1]

/-- Equation lemma for `buildExploreChildrenM` on a cons list when both steps succeed. -/
theorem buildExploreChildrenM_cons_some
    {step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)}
    {bp : BP} {rest : List BP} {cache : MemoCache BP Node}
    {n : Node} {ns : List Node}
    (h1 : (step bp cache).ret.1 = some n)
    (h2 : (buildExploreChildrenM step rest (step bp cache).ret.2).ret.1 = some ns) :
    buildExploreChildrenM step (bp :: rest) cache =
      ⟨(some (n :: ns), (buildExploreChildrenM step rest (step bp cache).ret.2).ret.2),
        (step bp cache).time + (buildExploreChildrenM step rest (step bp cache).ret.2).time⟩ := by
  simp only [buildExploreChildrenM, h1, h2]

/-- Equation lemma for `memoExploreFuelM` on a cache hit. -/
theorem memoExploreFuelM_succ_hit [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} {S : DisambiguationSpec BP Node Ctx} {enum : BP → List (List BP)}
    {c : Ctx} {f : ℕ} {h : BP} {cache : MemoCache BP Node} {n : Node}
    (hlook : cache.lookup h = some n) :
    memoExploreFuelM B S enum c (f + 1) h cache = ⟨(some n, cache), 1⟩ := by
  simp only [memoExploreFuelM, hlook]

/-- Equation lemma for `memoExploreFuelM` on a cache miss when solve and child builds succeed. -/
theorem memoExploreFuelM_succ_none_some [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} {S : DisambiguationSpec BP Node Ctx} {enum : BP → List (List BP)}
    {c : Ctx} {f : ℕ} {h : BP} {cache : MemoCache BP Node}
    {d : List BP} {childNodes : List Node}
    (hlook : cache.lookup h = none)
    (h1 : (solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f)
      (enum h) cache).ret.1 = some d)
    (h2 : (buildExploreChildrenM (memoExploreFuelM B S enum c f) d
      (solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f)
        (enum h) cache).ret.2).ret.1 = some childNodes) :
    let s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f) (enum h) cache
    let s2 := buildExploreChildrenM (memoExploreFuelM B S enum c f) d s1.ret.2
    memoExploreFuelM B S enum c (f + 1) h cache =
      ⟨(some (S.buildNode h childNodes), s2.ret.2.insert h (S.buildNode h childNodes)),
        s1.time + s2.time + 1⟩ := by
  simp only [memoExploreFuelM, hlook, h1, h2]

/-- Equation lemma for `buildExploreChildrenM` on an empty child list. -/
theorem buildExploreChildrenM_nil
    (step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node))
    (cache : MemoCache BP Node) :
    buildExploreChildrenM step [] cache = ⟨(some [], cache), 0⟩ := by
  unfold buildExploreChildrenM; rfl

/-- Equation lemma for `solveCandidatesMemoM` on a singleton candidate list. -/
theorem solveCandidatesMemoM_singleton [DecidableEq Node] (choose : Node → Node → Bool)
    (step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node))
    (d : List BP) (cache : MemoCache BP Node) :
    solveCandidatesMemoM choose step [d] cache = ⟨(some d, cache), 1⟩ := by
  unfold solveCandidatesMemoM
  cases maxCandLen [d] <;> simp [solveLoopMemoM]

/-- Equation lemma for `solveCandidatesMemoM` on two derivations diverging at index 0. -/
theorem solveCandidatesMemoM_pair_head [DecidableEq Node] (choose : Node → Node → Bool)
    (step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node))
    {bp₁ bp₂ : BP} {t₁ t₂ : List BP} {cache : MemoCache BP Node} {n₁ n₂ : Node}
    (h₁ : (step bp₁ cache).ret.1 = some n₁)
    (h₂ : (step bp₂ (step bp₁ cache).ret.2).ret.1 = some n₂) (hne : n₁ ≠ n₂) :
    let ca₂ := (step bp₂ (step bp₁ cache).ret.2).ret.2
    (solveCandidatesMemoM choose step [bp₁ :: t₁, bp₂ :: t₂] cache).ret =
      (some (if choose n₁ n₂ then bp₁ :: t₁ else bp₂ :: t₂), ca₂) := by
  have hml : 1 ≤ maxCandLen [bp₁ :: t₁, bp₂ :: t₂] := by
    have := length_le_maxCandLen (cands := [bp₁ :: t₁, bp₂ :: t₂]) (d := bp₁ :: t₁) (by simp)
    simp at this
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hml
  unfold solveCandidatesMemoM
  rw [hk]
  have hev : (evalPairsMemoM step 0 [bp₁ :: t₁, bp₂ :: t₂] cache).ret =
      (some [(bp₁ :: t₁, n₁), (bp₂ :: t₂, n₂)], (step bp₂ (step bp₁ cache).ret.2).ret.2) := by
    simp [evalPairsMemoM, h₁, h₂]
  have hret1 : (evalPairsMemoM step 0 [bp₁ :: t₁, bp₂ :: t₂] cache).ret.1 =
      some [(bp₁ :: t₁, n₁), (bp₂ :: t₂, n₂)] := congrArg Prod.fst hev
  have hret2 : (evalPairsMemoM step 0 [bp₁ :: t₁, bp₂ :: t₂] cache).ret.2 =
      (step bp₂ (step bp₁ cache).ret.2).ret.2 := congrArg Prod.snd hev
  simp only [solveLoopMemoM, solveRoundMemoM, List.filter_cons, List.filter_nil, List.length_cons,
    Nat.zero_lt_succ, decide_true, ↓reduceIte, hret1, hret2, List.map_cons, List.map_nil,
    tournamentFoldM, List.filterMap_cons, List.filterMap_nil]
  cases hch : choose n₁ n₂ with
  | true =>
    rw [tournamentStep_of_true hch]
    simp only [↓reduceIte, hne.symm]
    cases k <;> simp [solveLoopMemoM]
  | false =>
    rw [tournamentStep_of_false hch]
    simp only [↓reduceIte, hne]
    cases k <;> simp [solveLoopMemoM]

private theorem evalPairsMemoM_spec [DecidableEq BP] {B : SPPF BP} {r : ℕ}
    {evalT : BP → Node} {rank : BP → ℕ} {bound : ℕ}
    {step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)}
    (hStep : StepSpec B r evalT rank bound step)
    {i : ℕ} {active : List (List BP)}
    (hLen : ∀ d ∈ active, i < d.length)
    (hMem : ∀ d ∈ active, ∀ bp ∈ d, bp ∈ B.nodes ∧ rank bp < bound)
    (cache : MemoCache BP Node) (hV : cache.ValidFor B evalT) :
    let res := evalPairsMemoM step i active cache
    res.ret.1 = some (active.filterMap (fun d => (d[i]?).map (fun bp => (d, evalT bp)))) ∧
    cache.dom ⊆ res.ret.2.dom ∧
    res.ret.2.ValidFor B evalT ∧
    (∀ u ∈ res.ret.2.dom \ cache.dom, rank u < bound) ∧
    res.time ≤ active.length + setWorkBudget B r (res.ret.2.dom \ cache.dom) := by
  induction active generalizing cache with
  | nil =>
    refine ⟨rfl, Finset.Subset.refl _, hV,
      fun u hu => by simp [evalPairsMemoM] at hu, by simp [evalPairsMemoM]⟩
  | cons d ds ih =>
    have hd_lt : i < d.length := hLen d (by simp)
    have hbp_mem : d[i] ∈ B.nodes ∧ rank d[i] < bound :=
      hMem d (by simp) d[i] (List.getElem_mem hd_lt)
    have hds_len : ∀ d' ∈ ds, i < d'.length := fun d' hd' => hLen d' (by simp [hd'])
    have hds_mem : ∀ d' ∈ ds, ∀ bp ∈ d', bp ∈ B.nodes ∧ rank bp < bound :=
      fun d' hd' => hMem d' (by simp [hd'])
    obtain ⟨h1_ret, h1_sub, h1_val, h1_rk, h1_time⟩ :=
      hStep.spec d[i] hbp_mem.1 hbp_mem.2 cache hV
    set s1 := step d[i] cache
    obtain ⟨h2_ret, h2_sub, h2_val, h2_rk, h2_time⟩ := ih hds_len hds_mem s1.ret.2 h1_val
    set s2 := evalPairsMemoM step i ds s1.ret.2
    rw [evalPairsMemoM_cons_some (List.getElem?_eq_getElem hd_lt) h1_ret h2_ret]
    refine ⟨?_, Finset.Subset.trans h1_sub h2_sub, h2_val, ?_, ?_⟩
    · simp only [List.filterMap_cons, List.getElem?_eq_getElem hd_lt, Option.map_some]
    · intro u hu
      simp only [Finset.mem_sdiff] at hu
      by_cases hu1 : u ∈ s1.ret.2.dom
      · exact lt_of_le_of_lt (h1_rk u (Finset.mem_sdiff.mpr ⟨hu1, hu.2⟩)) hbp_mem.2
      · exact h2_rk u (Finset.mem_sdiff.mpr ⟨hu.1, hu1⟩)
    · dsimp only
      have htel := setWorkBudget_sdiff_add B r h1_sub h2_sub
      simp only [List.length_cons]
      dsimp only [s1, s2] at h1_time h2_time htel
      omega

private theorem solveRoundMemoM_spec [DecidableEq BP] [DecidableEq Node] {B : SPPF BP} {r : ℕ}
    {evalT : BP → Node} {rank : BP → ℕ} {bound : ℕ} {choose : Node → Node → Bool}
    {step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)}
    (hStep : StepSpec B r evalT rank bound step)
    {i : ℕ} {cands : List (List BP)}
    (hMem : ∀ d ∈ cands, ∀ bp ∈ d, bp ∈ B.nodes ∧ rank bp < bound)
    (cache : MemoCache BP Node) (hV : cache.ValidFor B evalT) :
    let res := solveRoundMemoM choose step i cands cache
    res.ret.1 = some (solveRound choose evalT i cands) ∧
    cache.dom ⊆ res.ret.2.dom ∧
    res.ret.2.ValidFor B evalT ∧
    (∀ u ∈ res.ret.2.dom \ cache.dom, rank u < bound) ∧
    res.time ≤ 4 * cands.length + setWorkBudget B r (res.ret.2.dom \ cache.dom) := by
  set active := cands.filter (fun d => decide (i < d.length))
  have hActLen : ∀ d ∈ active, i < d.length :=
    fun d hd => decide_eq_true_eq.mp (List.mem_filter.mp hd).2
  have hActMem : ∀ d ∈ active, ∀ bp ∈ d, bp ∈ B.nodes ∧ rank bp < bound :=
    fun d hd => hMem d (List.mem_filter.mp hd).1
  have hActCard : active.length ≤ cands.length := List.length_filter_le _ _
  obtain ⟨hp_ret, hp_sub, hp_val, hp_rk, hp_time⟩ :=
    evalPairsMemoM_spec hStep hActLen hActMem cache hV
  set ep := evalPairsMemoM step i active cache
  set pairs := active.filterMap (fun d => (d[i]?).map (fun bp => (d, evalT bp)))
  have hpairs_len : pairs.length ≤ active.length := List.length_filterMap_le _ _
  have hnodes_eq : pairs.map Prod.snd = active.filterMap (fun d => (d[i]?).map evalT) :=
    filterMap_pairs_snd evalT i active
  have hfilter_eq : ∀ w : Node,
      pairs.filterMap (fun (p : List BP × Node) => if p.2 = w then some p.1 else none) =
      active.filter (fun d =>
        match d[i]? with
        | some bp => decide (evalT bp = w)
        | none => false) := fun w => filterMap_pairs_filter evalT i w active
  have hround_def : solveRoundMemoM choose step i cands cache =
      match ep.ret.1 with
      | none => ⟨(none, ep.ret.2), cands.length + ep.time⟩
      | some [] => ⟨(some [], ep.ret.2), cands.length + ep.time⟩
      | some ((d₀, n₀) :: rest) =>
        let tm := tournamentFoldM choose n₀ (rest.map Prod.snd)
        let winners :=
          ((d₀, n₀) :: rest).filterMap
            (fun (p : List BP × Node) => if p.2 = tm.ret then some p.1 else none)
        ⟨(some winners, ep.ret.2), cands.length + ep.time + tm.time + (rest.length + 1)⟩ := rfl
  rw [hround_def, hp_ret]
  cases hpairs_case : pairs with
  | nil =>
    have hnodes_nil : active.filterMap (fun d => (d[i]?).map evalT) = [] := by
      rw [← hnodes_eq, hpairs_case]; rfl
    refine ⟨?_, hp_sub, hp_val, hp_rk, ?_⟩
    · dsimp only
      rw [solveRound_of_filterMap_nil choose evalT i cands hnodes_nil]
    · dsimp only; omega
  | cons p₀ rest =>
    rcases p₀ with ⟨d₀, n₀⟩
    obtain ⟨ht_ret, ht_time⟩ := tournamentFoldM_spec choose n₀ (rest.map Prod.snd)
    have hnodes_cons : active.filterMap (fun d => (d[i]?).map evalT) =
        n₀ :: rest.map Prod.snd := by
      rw [← hnodes_eq, hpairs_case]; rfl
    have hrest_le : rest.length + 1 ≤ cands.length := by
      have : pairs.length = rest.length + 1 := by simp [hpairs_case]
      omega
    refine ⟨?_, hp_sub, hp_val, hp_rk, ?_⟩
    · dsimp only
      rw [ht_ret]
      have hf := hfilter_eq (tournamentFold choose n₀ (rest.map Prod.snd))
      rw [hpairs_case] at hf
      rw [hf, solveRound_of_filterMap_cons choose evalT i cands n₀ (rest.map Prod.snd) hnodes_cons]
      rfl
    · dsimp only
      rw [ht_time, List.length_map]
      omega

private theorem solveLoopMemoM_spec [DecidableEq BP] [DecidableEq Node] {B : SPPF BP} {r : ℕ}
    {evalT : BP → Node} {rank : BP → ℕ} {bound : ℕ} {choose : Node → Node → Bool}
    {step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)}
    (hStep : StepSpec B r evalT rank bound step) :
    ∀ (steps i : ℕ) (cands : List (List BP)) (cache : MemoCache BP Node),
      (∀ d ∈ cands, ∀ bp ∈ d, bp ∈ B.nodes ∧ rank bp < bound) →
      cache.ValidFor B evalT →
      let res := solveLoopMemoM choose step steps i cands cache
      res.ret.1 = solveLoop choose evalT steps i cands ∧
      cache.dom ⊆ res.ret.2.dom ∧
      res.ret.2.ValidFor B evalT ∧
      (∀ u ∈ res.ret.2.dom \ cache.dom, rank u < bound) ∧
      res.time ≤ steps * (4 * cands.length) + 1 +
        setWorkBudget B r (res.ret.2.dom \ cache.dom) := by
  intro steps
  induction steps with
  | zero =>
    intro i cands cache _ hV
    rcases cands with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
      exact ⟨by simp [solveLoopMemoM], Finset.Subset.refl _, hV,
        fun u hu => by simp [solveLoopMemoM] at hu, by simp [solveLoopMemoM]⟩
  | succ s ih =>
    intro i cands cache hMem hV
    cases cands with
    | nil =>
      refine ⟨by simp [solveLoopMemoM], Finset.Subset.refl _, hV,
        fun u hu => by simp [solveLoopMemoM] at hu, by simp [solveLoopMemoM]⟩
    | cons a tl =>
      cases tl with
      | nil =>
        refine ⟨by simp [solveLoopMemoM], Finset.Subset.refl _, hV,
          fun u hu => by simp [solveLoopMemoM] at hu,
          by simp only [solveLoopMemoM, List.length_singleton, Finset.sdiff_self]; omega⟩
      | cons b rest =>
        set cur := a :: b :: rest
        obtain ⟨hr_ret, hr_sub, hr_val, hr_rk, hr_time⟩ :=
          solveRoundMemoM_spec hStep (choose := choose) (i := i) hMem cache hV
        set r1 := solveRoundMemoM choose step i cur cache
        set next := solveRound choose evalT i cur
        have hnext_mem : ∀ d ∈ next, ∀ bp ∈ d, bp ∈ B.nodes ∧ rank bp < bound :=
          fun d hd => hMem d (solveRound_subset choose evalT i cur hd)
        have hnext_len : next.length ≤ cur.length := solveRound_length_le choose evalT i cur
        obtain ⟨hl_ret, hl_sub, hl_val, hl_rk, hl_time⟩ :=
          ih (i + 1) next r1.ret.2 hnext_mem hr_val
        set r2 := solveLoopMemoM choose step s (i + 1) next r1.ret.2
        rw [solveLoopMemoM_succ_some hr_ret]
        refine ⟨?_, Finset.Subset.trans hr_sub hl_sub, hl_val, ?_, ?_⟩
        · dsimp only; rw [hl_ret, solveLoop_succ_cons_cons]
        · intro u hu
          dsimp only at hu
          simp only [Finset.mem_sdiff] at hu
          by_cases hu1 : u ∈ r1.ret.2.dom
          · exact hr_rk u (Finset.mem_sdiff.mpr ⟨hu1, hu.2⟩)
          · exact hl_rk u (Finset.mem_sdiff.mpr ⟨hu.1, hu1⟩)
        · dsimp only
          have htel := setWorkBudget_sdiff_add B r hr_sub hl_sub
          have hmul : s * (4 * next.length) ≤ s * (4 * cur.length) :=
            Nat.mul_le_mul_left s (Nat.mul_le_mul_left 4 hnext_len)
          have hstep_arith :
              (s + 1) * (4 * cur.length) = 4 * cur.length + s * (4 * cur.length) := by ring
          dsimp only [r1, r2, cur] at hr_time hl_time htel hmul hstep_arith ⊢
          omega

private theorem buildExploreChildrenM_spec [DecidableEq BP] {B : SPPF BP} {r : ℕ}
    {evalT : BP → Node} {rank : BP → ℕ} {bound : ℕ}
    {step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)}
    (hStep : StepSpec B r evalT rank bound step)
    {bps : List BP} (hMem : ∀ bp ∈ bps, bp ∈ B.nodes ∧ rank bp < bound)
    (cache : MemoCache BP Node) (hV : cache.ValidFor B evalT) :
    let res := buildExploreChildrenM step bps cache
    res.ret.1 = some (bps.map evalT) ∧
    cache.dom ⊆ res.ret.2.dom ∧
    res.ret.2.ValidFor B evalT ∧
    (∀ u ∈ res.ret.2.dom \ cache.dom, rank u < bound) ∧
    res.time ≤ bps.length + setWorkBudget B r (res.ret.2.dom \ cache.dom) := by
  induction bps generalizing cache with
  | nil =>
    refine ⟨rfl, Finset.Subset.refl _, hV,
      fun u hu => by simp [buildExploreChildrenM] at hu, by simp [buildExploreChildrenM]⟩
  | cons bp rest ih =>
    have hbp := hMem bp (by simp)
    have hrest : ∀ u ∈ rest, u ∈ B.nodes ∧ rank u < bound := fun u hu => hMem u (by simp [hu])
    obtain ⟨h1_ret, h1_sub, h1_val, h1_rk, h1_time⟩ := hStep.spec bp hbp.1 hbp.2 cache hV
    set s1 := step bp cache
    obtain ⟨h2_ret, h2_sub, h2_val, h2_rk, h2_time⟩ := ih hrest s1.ret.2 h1_val
    set s2 := buildExploreChildrenM step rest s1.ret.2
    rw [buildExploreChildrenM_cons_some h1_ret h2_ret]
    refine ⟨rfl, Finset.Subset.trans h1_sub h2_sub, h2_val, ?_, ?_⟩
    · intro u hu
      dsimp only at hu
      simp only [Finset.mem_sdiff] at hu
      by_cases hu1 : u ∈ s1.ret.2.dom
      · exact lt_of_le_of_lt (h1_rk u (Finset.mem_sdiff.mpr ⟨hu1, hu.2⟩)) hbp.2
      · exact h2_rk u (Finset.mem_sdiff.mpr ⟨hu.1, hu1⟩)
    · dsimp only
      have htel := setWorkBudget_sdiff_add B r h1_sub h2_sub
      simp only [List.length_cons]
      dsimp only [s1, s2] at h1_time h2_time htel
      omega

private theorem solveCandidatesMemoM_at_node [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {r : ℕ}
    {S : DisambiguationSpec BP Node Ctx} (hW : ∀ c, S.IsWellBehavedChooser c)
    (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum) {c : Ctx}
    {evalT : BP → Node} (hevalT : ∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (evalT bp))
    {rank : BP → ℕ} (hrank_mono : ∀ u v, B.ChildEdge u v → rank u < rank v)
    {h : BP} (hh : h ∈ B.nodes)
    {step : BP → MemoCache BP Node → TimeM ℕ (Option Node × MemoCache BP Node)}
    (hStep : StepSpec B r evalT rank (rank h) step)
    (cache : MemoCache BP Node) (hV : cache.ValidFor B evalT) :
    let s1 := solveCandidatesMemoM (S.choose c) step (enum h) cache
    ∃ dStar : List BP,
      dStar ∈ B.derivs h ∧
      solveCandidatesOpt (S.choose c) (fun bp => exploreBuild B S enum bp c) (enum h) = some dStar ∧
      s1.ret.1 = some dStar ∧
      cache.dom ⊆ s1.ret.2.dom ∧
      s1.ret.2.ValidFor B evalT ∧
      (∀ u ∈ s1.ret.2.dom \ cache.dom, rank u < rank h) ∧
      s1.time ≤ maxCandLen (enum h) * (4 * (enum h).length) + 1 +
        setWorkBudget B r (s1.ret.2.dom \ cache.dom) := by
  have hChildMem : ∀ d ∈ enum h, ∀ bp ∈ d, bp ∈ B.nodes ∧ rank bp < rank h := by
    intro d hd bp hbp
    have hd' : d ∈ B.derivs h := (hE.mem_iff hh d).mp hd
    exact ⟨B.closed h hh d hd' bp hbp, hrank_mono bp h (SPPF.childEdge_of_mem hh hd' hbp)⟩
  obtain ⟨hs_ret, hs_sub, hs_val, hs_rk, hs_time⟩ :=
    solveLoopMemoM_spec hStep (choose := S.choose c) (maxCandLen (enum h)) 0 (enum h)
      cache hChildMem hV
  obtain ⟨_, _, dStar, hMax, hsolve_opt⟩ := solve_at_node_isLexMax hB hW hSep hE hh c
  have hAgree : ∀ d ∈ enum h, ∀ bp ∈ d, exploreBuild B S enum bp c = some (evalT bp) :=
    fun d hd bp hbp => hevalT bp (hChildMem d hd bp hbp).1
  refine ⟨dStar, hMax.mem, hsolve_opt, ?_, hs_sub, hs_val, hs_rk, hs_time⟩
  unfold solveCandidatesMemoM
  rw [hs_ret, ← solveCandidates_eq_solveLoop,
    ← solveCandidatesOpt_eq_solveCandidates hAgree, hsolve_opt]

private theorem memoExploreFuelM_invariant [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {r : ℕ} (hr : B.HasDerivLengthBound r)
    {S : DisambiguationSpec BP Node Ctx} (hW : ∀ c, S.IsWellBehavedChooser c)
    (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum) (c : Ctx)
    {evalT : BP → Node} (hevalT : ∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (evalT bp))
    {rank : BP → ℕ} (hrank_mono : ∀ u v, B.ChildEdge u v → rank u < rank v) :
    ∀ (m : ℕ) (h : BP), h ∈ B.nodes → rank h = m →
      ∀ (fuel : ℕ), rank h < fuel →
      ∀ (cache : MemoCache BP Node), cache.ValidFor B evalT →
        let res := memoExploreFuelM B S enum c fuel h cache
        res.ret.1 = some (evalT h) ∧
        cache.dom ⊆ res.ret.2.dom ∧
        res.ret.2.ValidFor B evalT ∧
        h ∈ res.ret.2.dom ∧
        (∀ u ∈ res.ret.2.dom \ cache.dom, rank u ≤ rank h) ∧
        res.time ≤ 1 + setWorkBudget B r (res.ret.2.dom \ cache.dom) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro h hh hrm fuel hfuel cache hV
    cases fuel with
    | zero => omega
    | succ f =>
      cases hlook : cache.lookup h with
      | some n =>
        have hn : evalT h = n := hV.2 h n hlook
        have hdom : h ∈ cache.dom := (cache.mem_dom_iff h).mpr (by simp [hlook])
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [memoExploreFuelM, hlook, hn]
        · simp [memoExploreFuelM, hlook]
        · simpa [memoExploreFuelM, hlook] using hV
        · simpa [memoExploreFuelM, hlook] using hdom
        · intro u hu; simp [memoExploreFuelM, hlook] at hu
        · simp [memoExploreFuelM, hlook]
      | none =>
        have hStep : StepSpec B r evalT rank (rank h) (memoExploreFuelM B S enum c f) := by
          refine ⟨fun bp hbp hlt c0 hc0 => ?_⟩
          obtain ⟨r1, r2, r3, _, r5, r6⟩ :=
            ih (rank bp) (by omega) bp hbp rfl f (by omega) c0 hc0
          exact ⟨r1, r2, r3, r5, r6⟩
        obtain ⟨dStar, hdStar_d, hsolve_opt, hs_eq, hs_sub, hs_val, hs_rk, hs_time⟩ :=
          solveCandidatesMemoM_at_node hB hW hSep hE hevalT hrank_mono hh hStep cache hV
        set s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f) (enum h) cache
        have hdStar_mem : ∀ bp ∈ dStar, bp ∈ B.nodes ∧ rank bp < rank h := fun bp hbp =>
          ⟨B.closed h hh dStar hdStar_d bp hbp,
            hrank_mono bp h (SPPF.childEdge_of_mem hh hdStar_d hbp)⟩
        obtain ⟨hc_ret, hc_sub, hc_val, hc_rk, hc_time⟩ :=
          buildExploreChildrenM_spec hStep hdStar_mem s1.ret.2 hs_val
        set s2 := buildExploreChildrenM (memoExploreFuelM B S enum c f) dStar s1.ret.2
        have hnode_eq : evalT h = S.buildNode h (dStar.map evalT) :=
          exploreBuild_eq_buildNode hB hW hSep hE hh hevalT hdStar_d hsolve_opt
        have hh_not_s2 : h ∉ s2.ret.2.dom := by
          intro hh2
          have hh0 : h ∉ cache.dom := by rw [cache.mem_dom_iff]; simp [hlook]
          by_cases hh1 : h ∈ s1.ret.2.dom
          · exact Nat.lt_irrefl _ (hs_rk h (Finset.mem_sdiff.mpr ⟨hh1, hh0⟩))
          · exact Nat.lt_irrefl _ (hc_rk h (Finset.mem_sdiff.mpr ⟨hh2, hh1⟩))
        have hdStar_le : dStar.length ≤ r := hr.length_le hh hdStar_d
        have hcard_pos : 1 ≤ (B.derivs h).card := Finset.card_pos.mpr (B.derivs_nonempty h hh)
        rw [memoExploreFuelM_succ_none_some hlook hs_eq hc_ret]
        refine ⟨by dsimp only; rw [hnode_eq], ?_, hc_val.insert hh hnode_eq, ?_, ?_, ?_⟩
        · dsimp only
          rw [MemoCache.dom_insert]
          exact Finset.Subset.trans (Finset.Subset.trans hs_sub hc_sub) (Finset.subset_insert _ _)
        · dsimp only; rw [MemoCache.dom_insert, Finset.mem_insert]; exact Or.inl rfl
        · intro u hu
          dsimp only at hu
          rw [MemoCache.dom_insert, Finset.mem_sdiff, Finset.mem_insert] at hu
          rcases hu.1 with rfl | hu2
          · exact le_rfl
          · by_cases hu1 : u ∈ s1.ret.2.dom
            · exact le_of_lt (hs_rk u (Finset.mem_sdiff.mpr ⟨hu1, hu.2⟩))
            · exact le_of_lt (hc_rk u (Finset.mem_sdiff.mpr ⟨hu2, hu1⟩))
        · dsimp only
          rw [MemoCache.dom_insert]
          have hsub12 : cache.dom ⊆ s2.ret.2.dom := Finset.Subset.trans hs_sub hc_sub
          have htel1 := setWorkBudget_sdiff_add B r hs_sub hc_sub
          have htel2 := setWorkBudget_insert_sdiff B r hsub12 hh_not_s2
          rw [htel2, ← htel1]
          have hmul1 := maxCandLen_mul_enum_le hr hE hh
          have hbudget_ge :
              4 * (B.derivs h).card * r + 1 + r ≤ nodeWorkBudget B r h := by
            unfold nodeWorkBudget
            have : r ≤ (B.derivs h).card * r := Nat.le_mul_of_pos_left r hcard_pos
            nlinarith
          dsimp only [s1, s2, solveCandidatesMemoM] at hs_time hc_time htel1 htel2 ⊢
          omega

/-- **Section 4.5 (`main.tex:231-265`) — Fixed-Context Memoization Soundness, Cache Bound, and
Amortized Exploratory Time Bound**:
Starting from an empty cache in a fixed context `c`, `memoExploreM` computes the exact same node
as unmemoized `exploreBuild`, stores at most `B.size = n` cache entries, and takes at most
`1 + 6 * (r + 1) * B.totalDerivCount` ticks. -/
theorem memoExploreM_sound_and_time_le [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {r : ℕ} (hr : B.HasDerivLengthBound r)
    {S : DisambiguationSpec BP Node Ctx} (hW : ∀ c, S.IsWellBehavedChooser c)
    (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum) (c : Ctx)
    {h : BP} (hh : h ∈ B.nodes) :
    let res := memoExploreM B S enum c h MemoCache.empty
    res.ret.1 = exploreBuild B S enum h c ∧
    res.ret.2.size ≤ B.size ∧
    res.time ≤ 1 + 6 * (r + 1) * B.totalDerivCount := by
  obtain ⟨rank, hrank_lt, hrank_mono⟩ := hB.exists_rank
  obtain ⟨evalT, hevalT, _, _, _⟩ := solve_at_node_isLexMax hB hW hSep hE hh c
  obtain ⟨hret, _, hval, _, _, htime⟩ :=
    memoExploreFuelM_invariant hB hr hW hSep hE c hevalT hrank_mono (rank h) h hh rfl
      B.size (hrank_lt h hh) MemoCache.empty (MemoCache.validFor_empty B evalT)
  refine ⟨hret.trans (hevalT h hh).symm, MemoCache.size_le_sppf_size hval.1, ?_⟩
  have hsum_le : setWorkBudget B r ((memoExploreM B S enum c h MemoCache.empty).ret.2.dom \ ∅) ≤
      6 * (r + 1) * B.totalDerivCount := by
    rw [Finset.sdiff_empty]
    exact setWorkBudget_le_total B r hval.1
  have htime' : (memoExploreM B S enum c h MemoCache.empty).time ≤
      1 + setWorkBudget B r ((memoExploreM B S enum c h MemoCache.empty).ret.2.dom \ ∅) := by
    simpa only [memoExploreM, MemoCache.dom_empty] using htime
  exact le_trans htime' (Nat.add_le_add_left hsum_le 1)

/-- **Section 4.5 (`main.tex:238-242`) — Per-Node Cost When Exploratory Subtrees Are Cached**:
Resolving a single backpointer `h` when its children are already cached costs at most
`4 * |derivs h| * r + 1` ticks (`O(|H| · r)`). -/
theorem memoSolveM_cached_time_le [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {r : ℕ} (hr : B.HasDerivLengthBound r)
    {S : DisambiguationSpec BP Node Ctx} (hW : ∀ c, S.IsWellBehavedChooser c)
    (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum) (c : Ctx)
    {h : BP} (hh : h ∈ B.nodes) {cache : MemoCache BP Node}
    (hFull : cache.dom = B.nodes)
    (hValid : ∀ bp n, cache.lookup bp = some n → exploreBuild B S enum bp c = some n) :
    (solveCandidatesMemoM (S.choose c) (memoExploreM B S enum c) (enum h) cache).time ≤
      4 * (B.derivs h).card * r + 1 := by
  obtain ⟨rank, hrank_lt, hrank_mono⟩ := hB.exists_rank
  obtain ⟨evalT, hevalT, _, _, _⟩ := solve_at_node_isLexMax hB hW hSep hE hh c
  have hV : cache.ValidFor B evalT := by
    refine ⟨hFull.le, fun bp n hbp => ?_⟩
    have hmem : bp ∈ B.nodes := hFull ▸ (cache.mem_dom_iff bp).mpr (by simp [hbp])
    exact Option.some.inj ((hevalT bp hmem).symm.trans (hValid bp n hbp))
  have hStep : StepSpec B r evalT rank (rank h) (memoExploreM B S enum c) := by
    refine ⟨fun bp hbp hlt c0 hc0 => ?_⟩
    obtain ⟨r1, r2, r3, _, r5, r6⟩ :=
      memoExploreFuelM_invariant hB hr hW hSep hE c hevalT hrank_mono (rank bp) bp hbp rfl
        B.size (hrank_lt bp hbp) c0 hc0
    exact ⟨r1, r2, r3, r5, r6⟩
  obtain ⟨_, _, _, _, hsub, hval', _, htime⟩ :=
    solveCandidatesMemoM_at_node hB hW hSep hE hevalT hrank_mono hh hStep cache hV
  have hdom_eq :
      (solveCandidatesMemoM (S.choose c) (memoExploreM B S enum c) (enum h) cache).ret.2.dom =
        B.nodes :=
    Finset.Subset.antisymm hval'.1 (hFull ▸ hsub)
  have hsdiff_empty :
      (solveCandidatesMemoM (S.choose c) (memoExploreM B S enum c) (enum h) cache).ret.2.dom \
        cache.dom = ∅ := by
    rw [hdom_eq, hFull, Finset.sdiff_self]
  have hbud0 : setWorkBudget B r ∅ = 0 := by simp [setWorkBudget]
  rw [hsdiff_empty, hbud0, add_zero] at htime
  have hmul := maxCandLen_mul_enum_le hr hE hh
  omega

/-! ### Memoized Definitive Run & Context-Safe Cache-Flushing Repair -/

/-- Threads a definitive child-build step left-to-right across a list of child backpointers,
tracking the updated context, exploratory cache, and list of definitively visited nodes. -/
def buildDefChildrenMemoM
    (step : BP → Ctx → MemoCache BP Node →
      TimeM ℕ (Option (Ctx × Node × List BP) × MemoCache BP Node)) :
    List BP → Ctx → MemoCache BP Node →
      TimeM ℕ (Option (Ctx × List Node × List BP) × MemoCache BP Node)
  | [], c, cache => ⟨(some (c, [], []), cache), 0⟩
  | bp :: bps, c, cache =>
    let r1 := step bp c cache
    match r1.ret.1 with
    | none => ⟨(none, r1.ret.2), r1.time⟩
    | some (c₁, n, v₁) =>
      let r2 := buildDefChildrenMemoM step bps c₁ r1.ret.2
      match r2.ret.1 with
      | none => ⟨(none, r2.ret.2), r1.time + r2.time⟩
      | some (c₂, ns, v₂) => ⟨(some (c₂, n :: ns, v₁ ++ v₂), r2.ret.2), r1.time + r2.time⟩

/-- Fuel-indexed `TimeM`-instrumented memoized definitive build `U(h, c, true)` using a single
global `BP`-keyed exploratory cache (`main.tex:189, 236`). -/
def memoBuildDefFuelM [DecidableEq BP] [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) :
    ℕ → BP → Ctx → MemoCache BP Node →
      TimeM ℕ (Option (Ctx × Node × List BP) × MemoCache BP Node)
  | 0, _, _, cache => ⟨(none, cache), 0⟩
  | fuel + 1, h, c, cache =>
    let s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c fuel) (enum h) cache
    match s1.ret.1 with
    | none => ⟨(none, s1.ret.2), s1.time⟩
    | some d =>
      let s2 := buildDefChildrenMemoM (memoBuildDefFuelM B S enum fuel) d c s1.ret.2
      match s2.ret.1 with
      | none => ⟨(none, s2.ret.2), s1.time + s2.time⟩
      | some (c', childNodes, visited) =>
        let node := S.buildNode h childNodes
        let cOut := S.updateCtx h node c'
        ⟨(some (cOut, node, h :: visited), s2.ret.2), s1.time + s2.time + 1⟩

/-- Canonical memoized solver run `R` starting definitively at `B.start` with an empty exploratory
cache. -/
def memoRunM [DecidableEq BP] [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) (c₀ : Ctx) :
    TimeM ℕ (Option (Ctx × Node × List BP) × MemoCache BP Node) :=
  memoBuildDefFuelM B S enum B.size B.start c₀ MemoCache.empty

/-- Context-safe memoized definitive build that flushes the exploratory cache whenever a
definitive commit mutates the context (`cOut ≠ c'`), providing a universally sound repair of
`main.tex:234` for arbitrary host contexts. -/
def memoBuildDefFlushFuelM [DecidableEq BP] [DecidableEq Node] [DecidableEq Ctx] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) :
    ℕ → BP → Ctx → MemoCache BP Node →
      TimeM ℕ (Option (Ctx × Node × List BP) × MemoCache BP Node)
  | 0, _, _, cache => ⟨(none, cache), 0⟩
  | fuel + 1, h, c, cache =>
    let s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c fuel) (enum h) cache
    match s1.ret.1 with
    | none => ⟨(none, s1.ret.2), s1.time⟩
    | some d =>
      let s2 := buildDefChildrenMemoM (memoBuildDefFlushFuelM B S enum fuel) d c s1.ret.2
      match s2.ret.1 with
      | none => ⟨(none, s2.ret.2), s1.time + s2.time⟩
      | some (c', childNodes, visited) =>
        let node := S.buildNode h childNodes
        let cOut := S.updateCtx h node c'
        let cache₃ := if cOut = c' then s2.ret.2 else MemoCache.empty
        ⟨(some (cOut, node, h :: visited), cache₃), s1.time + s2.time + 1⟩

/-- Context-safe memoized solver run flushing the exploratory cache upon context mutations. -/
def memoRunFlushM [DecidableEq BP] [DecidableEq Node] [DecidableEq Ctx] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) (c₀ : Ctx) :
    TimeM ℕ (Option (Ctx × Node × List BP) × MemoCache BP Node) :=
  memoBuildDefFlushFuelM B S enum B.size B.start c₀ MemoCache.empty

/-- Exploratory context-invariance condition: every backpointer in `B.nodes` builds the same
exploratory node regardless of context `c` (`main.tex:234`). -/
def ExploreContextInvariant [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) : Prop :=
  ∀ h ∈ B.nodes, ∀ c₁ c₂ : Ctx, exploreBuild B S enum h c₁ = exploreBuild B S enum h c₂

/-- Constructor lemma for `ExploreContextInvariant`. -/
theorem exploreContextInvariant_of_forall [DecidableEq Node] {B : SPPF BP}
    {S : DisambiguationSpec BP Node Ctx} {enum : BP → List (List BP)}
    (h : ∀ u ∈ B.nodes, ∀ c₁ c₂ : Ctx, exploreBuild B S enum u c₁ = exploreBuild B S enum u c₂) :
    ExploreContextInvariant B S enum :=
  h

/-- Equation lemma linking `memoRunM` to `memoBuildDefFuelM` at `B.start`. -/
theorem memoRunM_eq [DecidableEq BP] [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) (c₀ : Ctx) :
    memoRunM B S enum c₀ = memoBuildDefFuelM B S enum B.size B.start c₀ MemoCache.empty := by
  unfold memoRunM; rfl

/-- Equation lemma for `buildDefChildrenMemoM` on an empty child list. -/
theorem buildDefChildrenMemoM_nil
    (step : BP → Ctx → MemoCache BP Node →
      TimeM ℕ (Option (Ctx × Node × List BP) × MemoCache BP Node))
    (c : Ctx) (cache : MemoCache BP Node) :
    buildDefChildrenMemoM step [] c cache = ⟨(some (c, [], []), cache), 0⟩ := by
  unfold buildDefChildrenMemoM; rfl

/-- Equation lemma for `buildDefChildrenMemoM` on a cons list when both steps succeed. -/
theorem buildDefChildrenMemoM_cons_some
    {step : BP → Ctx → MemoCache BP Node →
      TimeM ℕ (Option (Ctx × Node × List BP) × MemoCache BP Node)}
    {bp : BP} {rest : List BP} {c c₁ c₂ : Ctx} {cache : MemoCache BP Node}
    {n : Node} {ns : List Node} {v₁ v₂ : List BP}
    (h1 : (step bp c cache).ret.1 = some (c₁, n, v₁))
    (h2 : (buildDefChildrenMemoM step rest c₁ (step bp c cache).ret.2).ret.1 =
      some (c₂, ns, v₂)) :
    buildDefChildrenMemoM step (bp :: rest) c cache =
      ⟨(some (c₂, n :: ns, v₁ ++ v₂),
        (buildDefChildrenMemoM step rest c₁ (step bp c cache).ret.2).ret.2),
        (step bp c cache).time +
          (buildDefChildrenMemoM step rest c₁ (step bp c cache).ret.2).time⟩ := by
  simp only [buildDefChildrenMemoM, h1, h2]

/-- Equation lemma for `memoBuildDefFuelM` at `f + 1` when solve and child builds succeed. -/
theorem memoBuildDefFuelM_succ_some [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} {S : DisambiguationSpec BP Node Ctx} {enum : BP → List (List BP)}
    {f : ℕ} {h : BP} {c c' : Ctx} {cache : MemoCache BP Node}
    {d visited : List BP} {childNodes : List Node}
    (h1 : (solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f)
      (enum h) cache).ret.1 = some d)
    (h2 : (buildDefChildrenMemoM (memoBuildDefFuelM B S enum f) d c
      (solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f)
        (enum h) cache).ret.2).ret.1 = some (c', childNodes, visited)) :
    let s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f) (enum h) cache
    let s2 := buildDefChildrenMemoM (memoBuildDefFuelM B S enum f) d c s1.ret.2
    memoBuildDefFuelM B S enum (f + 1) h c cache =
      ⟨(some (S.updateCtx h (S.buildNode h childNodes) c', S.buildNode h childNodes, h :: visited),
        s2.ret.2), s1.time + s2.time + 1⟩ := by
  simp only [memoBuildDefFuelM, h1, h2]

private theorem memoBuildDefFlushFuelM_succ_some [DecidableEq BP] [DecidableEq Node]
    [DecidableEq Ctx] {B : SPPF BP} {S : DisambiguationSpec BP Node Ctx}
    {enum : BP → List (List BP)} {f : ℕ} {h : BP} {c c' : Ctx} {cache : MemoCache BP Node}
    {d visited : List BP} {childNodes : List Node}
    (h1 : (solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f)
      (enum h) cache).ret.1 = some d)
    (h2 : (buildDefChildrenMemoM (memoBuildDefFlushFuelM B S enum f) d c
      (solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f)
        (enum h) cache).ret.2).ret.1 = some (c', childNodes, visited)) :
    let s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f) (enum h) cache
    let s2 := buildDefChildrenMemoM (memoBuildDefFlushFuelM B S enum f) d c s1.ret.2
    let node := S.buildNode h childNodes
    let cOut := S.updateCtx h node c'
    memoBuildDefFlushFuelM B S enum (f + 1) h c cache =
      ⟨(some (cOut, node, h :: visited), if cOut = c' then s2.ret.2 else MemoCache.empty),
        s1.time + s2.time + 1⟩ := by
  simp only [memoBuildDefFlushFuelM, h1, h2]

private theorem memoBuildDefFuelM_spec [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {r : ℕ} (hr : B.HasDerivLengthBound r)
    {S : DisambiguationSpec BP Node Ctx} (hW : ∀ c, S.IsWellBehavedChooser c)
    (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum)
    (hInv : ExploreContextInvariant B S enum)
    {cRef : Ctx} {evalT : BP → Node}
    (hevalT : ∀ bp ∈ B.nodes, exploreBuild B S enum bp cRef = some (evalT bp))
    {rank : BP → ℕ} (hrank_mono : ∀ u v, B.ChildEdge u v → rank u < rank v) :
    ∀ (m : ℕ) (h : BP), h ∈ B.nodes → rank h = m →
      ∀ (fuel : ℕ), rank h < fuel →
      ∀ (c : Ctx) (cache : MemoCache BP Node), cache.ValidFor B evalT →
        let res := memoBuildDefFuelM B S enum fuel h c cache
        ∃ cOut node visited,
          res.ret.1 = some (cOut, node, visited) ∧
          build B S enum h c true = some (cOut, node) ∧
          (∀ u ∈ visited, u ∈ B.nodes) ∧
          cache.dom ⊆ res.ret.2.dom ∧
          res.ret.2.ValidFor B evalT ∧
          res.time ≤
            (visited.map (fun u => 4 * (B.derivs u).card * r + 2)).sum +
            setWorkBudget B r (res.ret.2.dom \ cache.dom) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro h hh hrm fuel hfuel c cache hV
    cases fuel with
    | zero => omega
    | succ f =>
      have heval_c : ∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (evalT bp) :=
        fun bp hbp => (hInv bp hbp c cRef).trans (hevalT bp hbp)
      have hStep : StepSpec B r evalT rank (rank h) (memoExploreFuelM B S enum c f) := by
        refine ⟨fun bp hbp hlt c0 hc0 => ?_⟩
        obtain ⟨r1, r2, r3, _, r5, r6⟩ :=
          memoExploreFuelM_invariant hB hr hW hSep hE c heval_c hrank_mono (rank bp) bp hbp rfl
            f (by omega) c0 hc0
        exact ⟨r1, r2, r3, r5, r6⟩
      obtain ⟨dStar, hdStar_d, hsolve_opt, hs_eq, hs_sub, hs_val, _, hs_time⟩ :=
        solveCandidatesMemoM_at_node hB hW hSep hE heval_c hrank_mono hh hStep cache hV
      set s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f) (enum h) cache
      have hdStar_mem : ∀ bp ∈ dStar, bp ∈ B.nodes ∧ rank bp < rank h := fun bp hbp =>
        ⟨B.closed h hh dStar hdStar_d bp hbp,
          hrank_mono bp h (SPPF.childEdge_of_mem hh hdStar_d hbp)⟩
      have hDefList : ∀ (bps : List BP),
          (∀ bp ∈ bps, bp ∈ B.nodes ∧ rank bp < rank h) →
          ∀ (c0 : Ctx) (ca0 : MemoCache BP Node), ca0.ValidFor B evalT →
            let res := buildDefChildrenMemoM (memoBuildDefFuelM B S enum f) bps c0 ca0
            ∃ c' childNodes visited,
              res.ret.1 = some (c', childNodes, visited) ∧
              buildChildrenAux (build B S enum) true bps c0 = some (c', childNodes) ∧
              (∀ u ∈ visited, u ∈ B.nodes) ∧
              ca0.dom ⊆ res.ret.2.dom ∧
              res.ret.2.ValidFor B evalT ∧
              res.time ≤
                (visited.map (fun u => 4 * (B.derivs u).card * r + 2)).sum +
                setWorkBudget B r (res.ret.2.dom \ ca0.dom) := by
        intro bps
        induction bps with
        | nil =>
          intro _ c0 ca0 hca0
          refine ⟨c0, [], [], rfl, buildChildrenAux_nil _ _ _, by simp, Finset.Subset.refl _, hca0,
            by simp [buildDefChildrenMemoM]⟩
        | cons bp rest ih_b =>
          intro hbps c0 ca0 hca0
          have hbp := hbps bp (by simp)
          have hrest : ∀ u ∈ rest, u ∈ B.nodes ∧ rank u < rank h :=
            fun u hu => hbps u (by simp [hu])
          obtain ⟨c₁, n₁, v₁, h1_ret, h1_b, h1_v, h1_sub, h1_val, h1_time⟩ :=
            ih (rank bp) (by omega) bp hbp.1 rfl f (by omega) c0 ca0 hca0
          set b1 := memoBuildDefFuelM B S enum f bp c0 ca0
          obtain ⟨c₂, ns, v₂, h2_ret, h2_b, h2_v, h2_sub, h2_val, h2_time⟩ :=
            ih_b hrest c₁ b1.ret.2 h1_val
          set b2 := buildDefChildrenMemoM (memoBuildDefFuelM B S enum f) rest c₁ b1.ret.2
          rw [buildDefChildrenMemoM_cons_some h1_ret h2_ret]
          refine ⟨c₂, n₁ :: ns, v₁ ++ v₂, rfl, ?_, ?_, Finset.Subset.trans h1_sub h2_sub,
            h2_val, ?_⟩
          · simp only [buildChildrenAux_cons, h1_b, ↓reduceIte, h2_b]
          · intro u hu; simp only [List.mem_append] at hu; exact hu.elim (h1_v u) (h2_v u)
          · dsimp only
            rw [List.map_append, List.sum_append]
            have htel := setWorkBudget_sdiff_add B r h1_sub h2_sub
            dsimp only [b1, b2] at h1_time h2_time htel
            omega
      obtain ⟨c', childNodes, visited, hc_ret, hc_b, hc_v, hc_sub, hc_val, hc_time⟩ :=
        hDefList dStar hdStar_mem c s1.ret.2 hs_val
      set s2 := buildDefChildrenMemoM (memoBuildDefFuelM B S enum f) dStar c s1.ret.2
      have hbuild_eq : build B S enum h c true =
          some (S.updateCtx h (S.buildNode h childNodes) c', S.buildNode h childNodes) := by
        rw [build_unfold hB hW hSep hE hh c true, hsolve_opt]
        dsimp only
        rw [hc_b]
        rfl
      rw [memoBuildDefFuelM_succ_some hs_eq hc_ret]
      refine ⟨S.updateCtx h (S.buildNode h childNodes) c', S.buildNode h childNodes, h :: visited,
        rfl, hbuild_eq, ?_, Finset.Subset.trans hs_sub hc_sub, hc_val, ?_⟩
      · intro u hu; simp only [List.mem_cons] at hu; exact hu.elim (fun h0 => h0 ▸ hh) (hc_v u)
      · dsimp only
        rw [List.map_cons, List.sum_cons]
        have htel := setWorkBudget_sdiff_add B r hs_sub hc_sub
        have hmul := maxCandLen_mul_enum_le hr hE hh
        dsimp only [s1, s2, solveCandidatesMemoM] at hs_time hc_time htel ⊢
        omega

/-- **Section 4.5 (`main.tex:231-265`) — Full Memoized Run Soundness & Complexity under
Single-Visit Definitive Traversal**:
Under `ExploreContextInvariant`, `memoRunM` matches unmemoized `run` identically, keeps
`cache.size ≤ B.size`, and whenever `visited.Nodup` (`t ≤ n` as in `main.tex:118`), its total
time is at most `12 * (r + 1) * B.totalDerivCount`. -/
theorem memoRunM_sound_and_time_le [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {r : ℕ} (hr : B.HasDerivLengthBound r)
    {S : DisambiguationSpec BP Node Ctx} (hW : ∀ c, S.IsWellBehavedChooser c)
    (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum)
    (hInv : ExploreContextInvariant B S enum) (c₀ : Ctx) :
    let res := memoRunM B S enum c₀
    ∃ cOut node visited,
      res.ret.1 = some (cOut, node, visited) ∧
      run B S enum c₀ = some (cOut, node) ∧
      res.ret.2.size ≤ B.size ∧
      (visited.Nodup →
        visited.length ≤ B.size ∧
        res.time ≤ 12 * (r + 1) * B.totalDerivCount) := by
  obtain ⟨rank, hrank_lt, hrank_mono⟩ := hB.exists_rank
  obtain ⟨evalT, hevalT, _, _, _⟩ := solve_at_node_isLexMax hB hW hSep hE B.start_mem c₀
  obtain ⟨cOut, node, visited, hret, hrun, hv_mem, _, hval, htime⟩ :=
    memoBuildDefFuelM_spec hB hr hW hSep hE hInv hevalT hrank_mono
      (rank B.start) B.start B.start_mem rfl B.size (hrank_lt B.start B.start_mem)
      c₀ MemoCache.empty (MemoCache.validFor_empty B evalT)
  refine ⟨cOut, node, visited, hret, by rw [run_eq_build_start]; exact hrun,
    MemoCache.size_le_sppf_size hval.1, fun hnd => ?_⟩
  have hsub_v : visited.toFinset ⊆ B.nodes := fun u hu => hv_mem u (List.mem_toFinset.mp hu)
  have hlen_le : visited.length ≤ B.size := by
    rw [← List.toFinset_card_of_nodup hnd, B.size_eq_card]
    exact Finset.card_le_card hsub_v
  have hv_sum : (visited.map (fun u => 4 * (B.derivs u).card * r + 2)).sum ≤
      6 * (r + 1) * B.totalDerivCount := by
    have hto_fin : (visited.map (fun u => 4 * (B.derivs u).card * r + 2)).sum =
        ∑ u ∈ visited.toFinset, (4 * (B.derivs u).card * r + 2) :=
      (List.sum_toFinset (fun u => 4 * (B.derivs u).card * r + 2) hnd).symm
    rw [hto_fin]
    calc
      ∑ u ∈ visited.toFinset, (4 * (B.derivs u).card * r + 2)
        ≤ ∑ u ∈ B.nodes, (4 * (B.derivs u).card * r + 2) :=
          Finset.sum_le_sum_of_subset hsub_v
      _ ≤ ∑ u ∈ B.nodes, (6 * (r + 1) * (B.derivs u).card) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hpos : 1 ≤ (B.derivs u).card := Finset.card_pos.mpr (B.derivs_nonempty u hu)
          nlinarith
      _ = 6 * (r + 1) * B.totalDerivCount := by
          rw [B.totalDerivCount_eq_sum, Finset.mul_sum]
  have hbud_le : setWorkBudget B r ((memoRunM B S enum c₀).ret.2.dom \ ∅) ≤
      6 * (r + 1) * B.totalDerivCount := by
    rw [Finset.sdiff_empty]
    exact setWorkBudget_le_total B r hval.1
  refine ⟨hlen_le, ?_⟩
  have htime' : (memoRunM B S enum c₀).time ≤
      (visited.map (fun u => 4 * (B.derivs u).card * r + 2)).sum +
      setWorkBudget B r ((memoRunM B S enum c₀).ret.2.dom \ ∅) := by
    simpa only [memoRunM, MemoCache.dom_empty] using htime
  have hdouble : 6 * (r + 1) * B.totalDerivCount + 6 * (r + 1) * B.totalDerivCount =
      12 * (r + 1) * B.totalDerivCount := by ring
  omega

/-- **Context-Safe Memoization Soundness (Sharp Repair of `main.tex:234`)**:
Flushing the exploratory cache whenever a definitive commit mutates `c` guarantees that
`memoRunFlushM` matches unmemoized `run` identically for EVERY well-formed SPPF and EVERY host
context, with no context-invariance assumption required. -/
theorem memoRunFlushM_sound [DecidableEq BP] [DecidableEq Node] [DecidableEq Ctx]
    {B : SPPF BP} (hB : B.WellFormed) {r : ℕ} (hr : B.HasDerivLengthBound r)
    {S : DisambiguationSpec BP Node Ctx} (hW : ∀ c, S.IsWellBehavedChooser c)
    (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum) (c₀ : Ctx) :
    ∃ cOut node visited,
      (memoRunFlushM B S enum c₀).ret.1 = some (cOut, node, visited) ∧
      run B S enum c₀ = some (cOut, node) := by
  obtain ⟨rank, hrank_lt, hrank_mono⟩ := hB.exists_rank
  have hEval : ∀ c : Ctx, ∃ evalT : BP → Node,
      ∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (evalT bp) := fun c => by
    obtain ⟨evalT, hevalT, _, _, _⟩ := solve_at_node_isLexMax hB hW hSep hE B.start_mem c
    exact ⟨evalT, hevalT⟩
  have hMain :
      ∀ (m : ℕ) (h : BP), h ∈ B.nodes → rank h = m →
        ∀ (fuel : ℕ), rank h < fuel →
        ∀ (c : Ctx) (cache : MemoCache BP Node),
          (∀ evalT, (∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (evalT bp)) →
            cache.ValidFor B evalT) →
          ∃ cOut node visited,
            (memoBuildDefFlushFuelM B S enum fuel h c cache).ret.1 = some (cOut, node, visited) ∧
            build B S enum h c true = some (cOut, node) ∧
            (∀ evalT', (∀ bp ∈ B.nodes, exploreBuild B S enum bp cOut = some (evalT' bp)) →
              (memoBuildDefFlushFuelM B S enum fuel h c cache).ret.2.ValidFor B evalT') := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro h hh hrm fuel hfuel c cache hV
      cases fuel with
      | zero => omega
      | succ f =>
        obtain ⟨evalT, hevalT⟩ := hEval c
        have hStep : StepSpec B r evalT rank (rank h) (memoExploreFuelM B S enum c f) := by
          refine ⟨fun bp hbp hlt c0 hc0 => ?_⟩
          obtain ⟨r1, r2, r3, _, r5, r6⟩ :=
            memoExploreFuelM_invariant hB hr hW hSep hE c hevalT hrank_mono (rank bp) bp hbp rfl
              f (by omega) c0 hc0
          exact ⟨r1, r2, r3, r5, r6⟩
        obtain ⟨dStar, hdStar_d, hsolve_opt, hs_eq, _, hs_val, _, _⟩ :=
          solveCandidatesMemoM_at_node hB hW hSep hE hevalT hrank_mono hh hStep cache
            (hV evalT hevalT)
        set s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f) (enum h) cache
        have hs_val_all : ∀ ev, (∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (ev bp)) →
            s1.ret.2.ValidFor B ev := by
          intro ev hev
          refine ⟨hs_val.1, fun bp n hbp => ?_⟩
          have hmem : bp ∈ B.nodes := hs_val.1 ((s1.ret.2.mem_dom_iff bp).mpr (by simp [hbp]))
          have heq : ev bp = evalT bp :=
            Option.some.inj ((hev bp hmem).symm.trans (hevalT bp hmem))
          exact heq.trans (hs_val.2 bp n hbp)
        have hdStar_mem : ∀ bp ∈ dStar, bp ∈ B.nodes ∧ rank bp < rank h := fun bp hbp =>
          ⟨B.closed h hh dStar hdStar_d bp hbp,
            hrank_mono bp h (SPPF.childEdge_of_mem hh hdStar_d hbp)⟩
        have hDefList : ∀ (bps : List BP),
            (∀ bp ∈ bps, bp ∈ B.nodes ∧ rank bp < rank h) →
            ∀ (c0 : Ctx) (ca0 : MemoCache BP Node),
              (∀ ev, (∀ bp ∈ B.nodes, exploreBuild B S enum bp c0 = some (ev bp)) →
                ca0.ValidFor B ev) →
              ∃ c' childNodes visited,
                (buildDefChildrenMemoM (memoBuildDefFlushFuelM B S enum f) bps c0 ca0).ret.1 =
                  some (c', childNodes, visited) ∧
                buildChildrenAux (build B S enum) true bps c0 = some (c', childNodes) ∧
                (∀ ev', (∀ bp ∈ B.nodes, exploreBuild B S enum bp c' = some (ev' bp)) →
                  let ca' :=
                    (buildDefChildrenMemoM (memoBuildDefFlushFuelM B S enum f) bps c0 ca0).ret.2
                  ca'.ValidFor B ev') := by
          intro bps
          induction bps with
          | nil =>
            intro _ c0 ca0 hca0
            exact ⟨c0, [], [], rfl, buildChildrenAux_nil _ _ _, hca0⟩
          | cons bp rest ih_b =>
            intro hbps c0 ca0 hca0
            have hbp := hbps bp (by simp)
            have hrest : ∀ u ∈ rest, u ∈ B.nodes ∧ rank u < rank h :=
              fun u hu => hbps u (by simp [hu])
            obtain ⟨c₁, n₁, v₁, h1_ret, h1_b, h1_val⟩ :=
              ih (rank bp) (by omega) bp hbp.1 rfl f (by omega) c0 ca0 hca0
            set b1 := memoBuildDefFlushFuelM B S enum f bp c0 ca0
            obtain ⟨c₂, ns, v₂, h2_ret, h2_b, h2_val⟩ := ih_b hrest c₁ b1.ret.2 h1_val
            rw [buildDefChildrenMemoM_cons_some h1_ret h2_ret]
            exact ⟨c₂, n₁ :: ns, v₁ ++ v₂, rfl,
              by simp only [buildChildrenAux_cons, h1_b, ↓reduceIte, h2_b], h2_val⟩
        obtain ⟨c', childNodes, visited, hc_ret, hc_b, hc_val⟩ :=
          hDefList dStar hdStar_mem c s1.ret.2 hs_val_all
        have hbuild_eq : build B S enum h c true =
            some (S.updateCtx h (S.buildNode h childNodes) c', S.buildNode h childNodes) := by
          rw [build_unfold hB hW hSep hE hh c true, hsolve_opt]
          dsimp only
          rw [hc_b]
          rfl
        rw [memoBuildDefFlushFuelM_succ_some hs_eq hc_ret]
        refine ⟨S.updateCtx h (S.buildNode h childNodes) c', S.buildNode h childNodes, h :: visited,
          rfl, hbuild_eq, ?_⟩
        intro ev' hev'
        dsimp only
        by_cases hmut : S.updateCtx h (S.buildNode h childNodes) c' = c'
        · simp only [hmut, ↓reduceIte]
          exact hc_val ev' (by rwa [← hmut])
        · simp only [hmut, ↓reduceIte]
          exact MemoCache.validFor_empty B ev'
  obtain ⟨cOut, node, visited, hret, hrun, _⟩ :=
    hMain (rank B.start) B.start B.start_mem rfl B.size (hrank_lt B.start B.start_mem)
      c₀ MemoCache.empty (fun evalT _ => MemoCache.validFor_empty B evalT)
  exact ⟨cOut, node, visited, hret, by rw [run_eq_build_start]; exact hrun⟩

/-! ### Single-Visit Definitive Traversal (`t ≤ n`) for Positive-Span SPPFs -/

/-- **Single-Visit Definitive Traversal (`t ≤ n`, `main.tex:118`)**:
In any positive-span grammar-compatible SPPF without unit productions, every backpointer visited
during `memoRunM` is visited at most once (`visited.Nodup`, hence `visited.length ≤ B.size`). -/
theorem definitiveVisits_nodup_of_positiveSpans [DecidableEq BP] [DecidableEq Node]
    {B : SPPF BP} {T : Type*} {G : ContextFreeGrammar T}
    {sym : BP → Symbol T G.NT} {span : BP → ℕ × ℕ} {w : List T}
    (hG : B.GrammarCompatible G sym span w)
    (hpos : ∀ h ∈ B.nodes, (span h).1 < (span h).2)
    (hnoUnit : ∀ rule ∈ G.rules, rule.output.length ≠ 1)
    {S : DisambiguationSpec BP Node Ctx} (hW : ∀ c, S.IsWellBehavedChooser c)
    (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum)
    (hInv : ExploreContextInvariant B S enum) (c₀ : Ctx) :
    ∃ cOut node visited,
      (memoRunM B S enum c₀).ret.1 = some (cOut, node, visited) ∧
      visited.Nodup ∧ visited.length ≤ B.size := by
  have hB : B.WellFormed := hG.wellFormed_of_positiveSpans_noUnit hpos hnoUnit
  have hr : B.HasDerivLengthBound (maxRuleLength G) := hG.hasDerivLengthBound
  obtain ⟨rank, hrank_lt, hrank_mono⟩ := hB.exists_rank
  obtain ⟨evalT, hevalT, _, _, _⟩ := solve_at_node_isLexMax hB hW hSep hE B.start_mem c₀
  have hInd :
      ∀ (m : ℕ) (h : BP), h ∈ B.nodes → rank h = m →
        ∀ (fuel : ℕ), rank h < fuel →
        ∀ (c : Ctx) (cache : MemoCache BP Node), cache.ValidFor B evalT →
          ∃ cOut node visited,
            (memoBuildDefFuelM B S enum fuel h c cache).ret.1 = some (cOut, node, visited) ∧
            visited.Nodup ∧
            (∀ u ∈ visited, u ∈ B.nodes ∧ (span h).1 ≤ (span u).1 ∧ (span u).2 ≤ (span h).2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro h hh hrm fuel hfuel c cache hV
      cases fuel with
      | zero => omega
      | succ f =>
        have heval_c : ∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (evalT bp) :=
          fun bp hbp => (hInv bp hbp c c₀).trans (hevalT bp hbp)
        have hStep : StepSpec B (maxRuleLength G) evalT rank (rank h)
            (memoExploreFuelM B S enum c f) := by
          refine ⟨fun bp hbp hlt c1 hc1 => ?_⟩
          obtain ⟨r1, r2, r3, _, r5, r6⟩ :=
            memoExploreFuelM_invariant hB hr hW hSep hE c heval_c hrank_mono (rank bp) bp hbp rfl
              f (by omega) c1 hc1
          exact ⟨r1, r2, r3, r5, r6⟩
        obtain ⟨dStar, hdStar_d, _, hs_eq, _, hs_val, _, _⟩ :=
          solveCandidatesMemoM_at_node hB hW hSep hE heval_c hrank_mono hh hStep cache hV
        set s1 := solveCandidatesMemoM (S.choose c) (memoExploreFuelM B S enum c f) (enum h) cache
        obtain ⟨hsub_span, hdisj_span⟩ := hG.child_spans_nested_and_ordered hpos hnoUnit hh hdStar_d
        have hList : ∀ (bps : List BP),
            (∀ bp ∈ bps, bp ∈ B.nodes ∧ rank bp < rank h ∧
              (span h).1 ≤ (span bp).1 ∧ (span bp).2 ≤ (span h).2 ∧
              (span bp).2 - (span bp).1 < (span h).2 - (span h).1) →
            (∀ (i j : ℕ) (hi : i < bps.length) (hj : j < bps.length), i < j →
              (span bps[i]).2 ≤ (span bps[j]).1) →
            ∀ (c0 : Ctx) (ca0 : MemoCache BP Node), ca0.ValidFor B evalT →
              ∃ c' childNodes visited,
                (buildDefChildrenMemoM (memoBuildDefFuelM B S enum f) bps c0 ca0).ret.1 =
                  some (c', childNodes, visited) ∧
                visited.Nodup ∧
                (∀ u ∈ visited, u ∈ B.nodes ∧
                  (span h).1 ≤ (span u).1 ∧ (span u).2 ≤ (span h).2 ∧
                  (span u).2 - (span u).1 < (span h).2 - (span h).1) ∧
                (∀ u ∈ visited, ∀ (lo : ℕ), (∀ bp ∈ bps, lo ≤ (span bp).1) → lo ≤ (span u).1) := by
          intro bps
          induction bps with
          | nil =>
            intro _ _ c0 ca0 _
            exact ⟨c0, [], [], rfl, List.nodup_nil, by simp, by simp⟩
          | cons bp rest ih_b =>
            intro hbps hord c0 ca0 hca0
            have hbp := hbps bp (by simp)
            obtain ⟨c₁, n₁, v₁, h1_ret, h1_nd, h1_sp⟩ :=
              ih (rank bp) (by omega) bp hbp.1 rfl f (by omega) c0 ca0 hca0
            obtain ⟨_, _, _, _, _, _, _, h1_val, _⟩ :=
              memoBuildDefFuelM_spec hB hr hW hSep hE hInv hevalT hrank_mono
                (rank bp) bp hbp.1 rfl f (by omega) c0 ca0 hca0
            set b1 := memoBuildDefFuelM B S enum f bp c0 ca0
            have hrest : ∀ u ∈ rest, u ∈ B.nodes ∧ rank u < rank h ∧
                (span h).1 ≤ (span u).1 ∧ (span u).2 ≤ (span h).2 ∧
                (span u).2 - (span u).1 < (span h).2 - (span h).1 :=
              fun u hu => hbps u (by simp [hu])
            have hrest_ord : ∀ (i j : ℕ) (hi : i < rest.length) (hj : j < rest.length), i < j →
                (span rest[i]).2 ≤ (span rest[j]).1 := fun i j hi hj hij =>
              hord (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
                (Nat.succ_lt_succ hij)
            obtain ⟨c₂, ns, v₂, h2_ret, h2_nd, h2_sp, h2_lo⟩ :=
              ih_b hrest hrest_ord c₁ b1.ret.2 h1_val
            set b2 := buildDefChildrenMemoM (memoBuildDefFuelM B S enum f) rest c₁ b1.ret.2
            have hrest_ge_bp : ∀ u ∈ rest, (span bp).2 ≤ (span u).1 := by
              intro u hu
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
              exact hord 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx)
                (Nat.zero_lt_succ _)
            have hdisj : ∀ a ∈ v₁, ∀ b ∈ v₂, a ≠ b := by
              intro a ha b hb hab
              subst hab
              obtain ⟨hu_n, _, hu_hi⟩ := h1_sp a ha
              have hu_lo : (span bp).2 ≤ (span a).1 := h2_lo a hb (span bp).2 hrest_ge_bp
              have hu_pos : (span a).1 < (span a).2 := hpos a hu_n
              omega
            rw [buildDefChildrenMemoM_cons_some h1_ret h2_ret]
            refine ⟨c₂, n₁ :: ns, v₁ ++ v₂, rfl, List.nodup_append.mpr ⟨h1_nd, h2_nd, hdisj⟩,
              ?_, ?_⟩
            · intro u hu
              simp only [List.mem_append] at hu
              rcases hu with hu1 | hu2
              · obtain ⟨hu_n, hu_lo, hu_hi⟩ := h1_sp u hu1
                refine ⟨hu_n, le_trans hbp.2.2.1 hu_lo, le_trans hu_hi hbp.2.2.2.1, ?_⟩
                omega
              · exact h2_sp u hu2
            · intro u hu lo hlo
              simp only [List.mem_append] at hu
              rcases hu with hu1 | hu2
              · exact le_trans (hlo bp (by simp)) (h1_sp u hu1).2.1
              · exact h2_lo u hu2 lo (fun x hx => hlo x (by simp [hx]))
        have hdStar_info : ∀ bp ∈ dStar, bp ∈ B.nodes ∧ rank bp < rank h ∧
            (span h).1 ≤ (span bp).1 ∧ (span bp).2 ≤ (span h).2 ∧
            (span bp).2 - (span bp).1 < (span h).2 - (span h).1 := by
          intro bp hbp
          have hsp := hsub_span bp hbp
          exact ⟨B.closed h hh dStar hdStar_d bp hbp,
            hrank_mono bp h (SPPF.childEdge_of_mem hh hdStar_d hbp), hsp.1, hsp.2.1, hsp.2.2⟩
        obtain ⟨c', childNodes, visited, hc_ret, hc_nd, hc_sp, _⟩ :=
          hList dStar hdStar_info hdisj_span c s1.ret.2 hs_val
        have hh_not_vis : h ∉ visited := by
          intro hh_mem
          have hlt := (hc_sp h hh_mem).2.2.2
          omega
        rw [memoBuildDefFuelM_succ_some hs_eq hc_ret]
        refine ⟨S.updateCtx h (S.buildNode h childNodes) c', S.buildNode h childNodes, h :: visited,
          rfl, List.nodup_cons.mpr ⟨hh_not_vis, hc_nd⟩, ?_⟩
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact ⟨hh, le_rfl, le_rfl⟩
        · obtain ⟨hu_n, hu_lo, hu_hi, _⟩ := hc_sp u hu'
          exact ⟨hu_n, hu_lo, hu_hi⟩
  obtain ⟨cOut, node, visited, hret, hnd, hsp⟩ :=
    hInd (rank B.start) B.start B.start_mem rfl B.size (hrank_lt B.start B.start_mem)
      c₀ MemoCache.empty (MemoCache.validFor_empty B evalT)
  have hsub_v : visited.toFinset ⊆ B.nodes := fun u hu => (hsp u (List.mem_toFinset.mp hu)).1
  have hlen_le : visited.length ≤ B.size := by
    rw [← List.toFinset_card_of_nodup hnd, B.size_eq_card]
    exact Finset.card_le_card hsub_v
  exact ⟨cOut, node, visited, hret, hnd, hlen_le⟩

end Papers.arxiv_2607_07728
