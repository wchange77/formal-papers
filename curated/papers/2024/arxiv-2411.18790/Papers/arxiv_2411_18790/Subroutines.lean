module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arora, David Eppstein, Randy Le
   Huynh, "Fast Schulze Voting Using Quickselect", arXiv:2411.18790,
   https://arxiv.org/abs/2411.18790, DOI: https://doi.org/10.7155/jgaa.v30i1.3030. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2411_18790.Schulze
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subroutines: Dense Maxmin-Weight Dijkstra and Single-Pivot Partitioning

This module formalizes Section 3.1 (`main.tex:119-169`) of Arora, Eppstein, and Le Huynh,
*Fast Schulze Voting Using Quickselect* (`arXiv:2411.18790`): Algorithm 2
(`alg:single-source-max-weight-paths`), Lemma 3 (`lem:dense-dijkstra`), Algorithm 3
(`alg:single-pivot`), and Lemma 4 (`lem:schulze-pivot`).

## Main definitions

* `denseMaxminDijkstra`, `denseMaxminDijkstraDest`: step-counted dense single-source and
  single-destination maxmin-weight Dijkstra algorithms (`alg:single-source-max-weight-paths`,
  `main.tex:130-145`).
* `PivotResult`, `schulzePivot`: step-counted single-pivot three-way partition `(L, I, H)` of a
  subset `S` with respect to a pivot `p` (`alg:single-pivot`, `main.tex:158-166`).

## Main results

* `denseMaxminDijkstra_correct`, `denseMaxminDijkstraDest_correct`,
  `denseMaxminDijkstra_steps_eq`, `denseMaxminDijkstra_steps_isBigO`: **Lemma 3**
  (`lem:dense-dijkstra`, `main.tex:122-125`).
* `mem_schulzePivot_less_iff`, `mem_schulzePivot_incomp_iff`, `mem_schulzePivot_greater_iff`,
  `schulzePivot_partition`, `schulzePivot_steps_le`, `schulzePivot_steps_isBigO`: **Lemma 4**
  (`lem:schulze-pivot`, `main.tex:150-153`).
-/

public section

namespace Papers.arxiv_2411_18790

open Filter Asymptotics

/-! ### Algorithm 2: Dense single-source maxmin-weight paths (`main.tex:122-146`) -/

section DenseDijkstra

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]

/-- Output of the dense maxmin-weight Dijkstra subroutine: computed bottleneck weights from (or
to) the designated vertex together with the exact operation count. -/
@[ext]
structure DijkstraResult (V W : Type*) where
  /-- Computed maxmin-weight path strength for each vertex. -/
  dist : V → WithTop (WithBot W)
  /-- Exact number of elementary scan/relax/initialization operations executed. -/
  steps : ℕ

/-- Inner loop of Algorithm 2 (`alg:single-source-max-weight-paths`, `main.tex:136-142`):
repeatedly scan `U` for a maximum-priority unprocessed vertex `u` (`U.card` comparisons), relax
edges `u → v` for all remaining `v ∈ U.erase u` (`(U.erase u).card` updates), and remove `u`
(`1` operation). -/
noncomputable def denseMaxminDijkstraLoop (G : WeightedDigraph V W)
    (prio : V → WithTop (WithBot W)) (U : Finset V) : DijkstraResult V W :=
  if hU : U.Nonempty then
    let hex := U.exists_max_image prio hU
    let u := Classical.choose hex
    let β := prio u
    let U' := U.erase u
    let prio' : V → WithTop (WithBot W) := fun v =>
      if v ∈ U' then max (prio v) (min β (G.weight u v : WithTop (WithBot W))) else prio v
    let recRes := denseMaxminDijkstraLoop G prio' U'
    ⟨recRes.dist, U.card + U'.card + 1 + recRes.steps⟩
  else
    ⟨prio, 0⟩
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Classical.choose_spec hex).1

/-- **Algorithm 2** (`alg:single-source-max-weight-paths`, `main.tex:130-143`): dense
single-source maxmin-weight paths from `src` in `G`, returning computed priorities and exact
operation count. -/
noncomputable def denseMaxminDijkstra (G : WeightedDigraph V W) (src : V) :
    DijkstraResult V W :=
  let prio₀ : V → WithTop (WithBot W) := fun v => if v = src then ⊤ else ⊥
  let res := denseMaxminDijkstraLoop G prio₀ Finset.univ
  ⟨res.dist, Fintype.card V + res.steps⟩

/-- Single-destination maxmin-weight paths to `dst` in `G` (`main.tex:145`), computed by
running Algorithm 2 on the edge-reversed graph `G.reverse`. -/
noncomputable def denseMaxminDijkstraDest (G : WeightedDigraph V W) (dst : V) :
    DijkstraResult V W :=
  denseMaxminDijkstra G.reverse dst

/-- Loop invariant for Algorithm 2:
1. every vertex priority is at most its true beatpath strength from `src`;
2. every already-processed vertex (`u ∉ U`) has its exact beatpath strength;
3. every edge from a processed vertex `u ∉ U` to an unprocessed vertex `v ∈ U` has been relaxed;
4. if `src` is still unprocessed, its priority is `⊤`. -/
private structure DijkstraInv (G : WeightedDigraph V W) (src : V)
    (prio : V → WithTop (WithBot W)) (U : Finset V) : Prop where
  le_beatpath : ∀ v : V, prio v ≤ beatpath G src v
  exact_processed : ∀ u : V, u ∉ U → prio u = beatpath G src u
  relaxed : ∀ u : V, u ∉ U → ∀ v ∈ U,
    min (beatpath G src u) (G.weight u v : WithTop (WithBot W)) ≤ prio v
  src_top : src ∈ U → prio src = ⊤

omit [Fintype V] [DecidableEq V] in
/-- Every directed walk from a processed vertex `a ∉ U` to an unprocessed vertex `b ∈ U` crosses
from outside `U` into `U` along some edge `(a', b')`, with walk bottleneck bounded by the
prefix bottleneck and that crossing edge's weight. -/
private theorem exists_crossing_edge (G : WeightedDigraph V W) (U : Finset V) :
    ∀ {a b : V} (q : DirWalk V a b), a ∉ U → b ∈ U →
      ∃ (a' b' : V) (q₁ : DirWalk V a a'),
        a' ∉ U ∧ b' ∈ U ∧
        q.bottleneck G ≤ min (q₁.bottleneck G) (G.weight a' b' : WithTop (WithBot W))
  | _, _, .nil, ha, hb => absurd hb ha
  | a, b, @DirWalk.cons _ _ v _ r, ha, hb => by
      classical
      by_cases hv : v ∈ U
      · refine ⟨a, v, .nil, ha, hv, ?_⟩
        simp only [DirWalk.bottleneck_cons, DirWalk.bottleneck_nil, min_top_left]
        exact min_le_left _ _
      · rcases exists_crossing_edge G U r hv hb with ⟨a', b', r₁, ha', hb', hle⟩
        refine ⟨a', b', .cons r₁, ha', hb', ?_⟩
        simp only [DirWalk.bottleneck_cons]
        calc min (G.weight a v : WithTop (WithBot W)) (r.bottleneck G)
            ≤ min (G.weight a v : WithTop (WithBot W))
                (min (r₁.bottleneck G) (G.weight a' b' : WithTop (WithBot W))) :=
              min_le_min_left _ hle
          _ = min (min (G.weight a v : WithTop (WithBot W)) (r₁.bottleneck G))
                (G.weight a' b' : WithTop (WithBot W)) :=
              (min_assoc _ _ _).symm

private theorem denseMaxminDijkstraLoop_correct (G : WeightedDigraph V W) (src : V) :
    ∀ (n : ℕ) (U : Finset V), U.card = n →
      ∀ (prio : V → WithTop (WithBot W)), DijkstraInv G src prio U →
        ∀ v : V, (denseMaxminDijkstraLoop G prio U).dist v = beatpath G src v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hcard prio hinv v
    unfold denseMaxminDijkstraLoop
    split_ifs with hU
    · set hex := U.exists_max_image prio hU
      set u := Classical.choose hex
      have hu_mem : u ∈ U := (Classical.choose_spec hex).1
      have hu_max : ∀ w ∈ U, prio w ≤ prio u := (Classical.choose_spec hex).2
      set U' := U.erase u
      set prio' : V → WithTop (WithBot W) := fun x =>
        if x ∈ U' then max (prio x) (min (prio u) (G.weight u x : WithTop (WithBot W)))
        else prio x
      -- Prove `prio u = beatpath G src u`.
      have hu_eq : prio u = beatpath G src u := by
        apply le_antisymm (hinv.le_beatpath u)
        by_cases hsrc : src ∈ U
        · have htop : prio src = ⊤ := hinv.src_top hsrc
          have hu_top : prio u = ⊤ := top_unique (htop ▸ hu_max src hsrc)
          rw [hu_top]
          exact le_top
        · rcases exists_isPath_bottleneck_eq_beatpath G src u with ⟨p, _, hp_bot⟩
          rw [← hp_bot]
          rcases exists_crossing_edge G U p hsrc hu_mem with ⟨a', b', p₁, ha', hb', hcross⟩
          calc p.bottleneck G
              ≤ min (p₁.bottleneck G) (G.weight a' b' : WithTop (WithBot W)) := hcross
            _ ≤ min (beatpath G src a') (G.weight a' b' : WithTop (WithBot W)) :=
                min_le_min_right _ (bottleneck_le_beatpath G p₁)
            _ ≤ prio b' := hinv.relaxed a' ha' b' hb'
            _ ≤ prio u := hu_max b' hb'
      -- Verify the loop invariant is preserved for `(prio', U')`.
      have hinv' : DijkstraInv G src prio' U' :=
        { le_beatpath := fun x => by
            dsimp only [prio']
            split_ifs with hx
            · refine max_le (hinv.le_beatpath x) ?_
              rw [hu_eq]
              exact (min_le_min_left _ (weight_le_beatpath G u x)).trans
                (min_beatpath_le G src u x)
            · exact hinv.le_beatpath x
          exact_processed := fun x hx => by
            have hx' : prio' x = prio x := by simp [prio', hx]
            rw [hx']
            by_cases hxu : x = u
            · subst hxu
              exact hu_eq
            · have hxU : x ∉ U := fun h => hx (Finset.mem_erase.mpr ⟨hxu, h⟩)
              exact hinv.exact_processed x hxU
          relaxed := fun x hx y hy => by
            have hyU : y ∈ U := Finset.mem_of_mem_erase hy
            dsimp only [prio']
            simp only [hy, ↓reduceIte]
            by_cases hxu : x = u
            · subst hxu
              rw [← hu_eq]
              exact le_max_right _ _
            · have hxU : x ∉ U := fun h => hx (Finset.mem_erase.mpr ⟨hxu, h⟩)
              exact (hinv.relaxed x hxU y hyU).trans (le_max_left _ _)
          src_top := fun hsrc => by
            have hsrcU : src ∈ U := Finset.mem_of_mem_erase hsrc
            dsimp only [prio']
            simp only [hsrc, ↓reduceIte, hinv.src_top hsrcU]
            exact top_unique (le_max_left _ _) }
      have hcard' : U'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hu_mem
      exact ih U'.card hcard' U' rfl prio' hinv' v
    · have hv : v ∉ U := fun h => hU ⟨v, h⟩
      exact hinv.exact_processed v hv

omit [Fintype V] in
private theorem denseMaxminDijkstraLoop_steps (G : WeightedDigraph V W) :
    ∀ (n : ℕ) (U : Finset V), U.card = n →
      ∀ (prio : V → WithTop (WithBot W)),
        (denseMaxminDijkstraLoop G prio U).steps = n * (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hcard prio
    unfold denseMaxminDijkstraLoop
    split_ifs with hU
    · set hex := U.exists_max_image prio hU
      set u := Classical.choose hex
      have hu_mem : u ∈ U := (Classical.choose_spec hex).1
      set U' := U.erase u
      have hcard' : U'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hu_mem, hcard]
      have hn_pos : 1 ≤ n := by
        rw [← hcard]
        exact Finset.one_le_card.mpr hU
      have hlt : U'.card < n := by omega
      have hrec := ih U'.card hlt U' rfl
      dsimp only
      rw [hrec, hcard, hcard']
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
      rw [hsub]
      cases n with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
    · have h0 : n = 0 := by
        rw [← hcard]
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hU)
      subst h0
      rfl

/-- **Lemma 3 (correctness, single-source)** (`lem:dense-dijkstra`, `main.tex:122-146`):
Algorithm 2 computes the exact maxmin-weight beatpath strength `beatpath G src v` for every
vertex `v`. -/
theorem denseMaxminDijkstra_correct (G : WeightedDigraph V W) (src v : V) :
    (denseMaxminDijkstra G src).dist v = beatpath G src v := by
  unfold denseMaxminDijkstra
  dsimp only
  refine denseMaxminDijkstraLoop_correct G src (Fintype.card V) Finset.univ Finset.card_univ
    (fun x => if x = src then ⊤ else ⊥) ?_ v
  exact
    { le_beatpath := fun x => by
        split_ifs with h
        · subst h; simp
        · exact bot_le
      exact_processed := fun u hu => absurd (Finset.mem_univ u) hu
      relaxed := fun u hu => absurd (Finset.mem_univ u) hu
      src_top := fun _ => by simp }

/-- **Lemma 3 (correctness, single-destination)** (`lem:dense-dijkstra`, `main.tex:122-146`):
running Algorithm 2 on `G.reverse` computes `beatpath G v dst` for every vertex `v`. -/
theorem denseMaxminDijkstraDest_correct (G : WeightedDigraph V W) (dst v : V) :
    (denseMaxminDijkstraDest G dst).dist v = beatpath G v dst := by
  rw [denseMaxminDijkstraDest, denseMaxminDijkstra_correct, beatpath_reverse]

/-- Exact deterministic operation count of Algorithm 2 on a graph with `m = Fintype.card V`
vertices: `m^2 + 2m`. -/
theorem denseMaxminDijkstra_steps_eq (G : WeightedDigraph V W) (src : V) :
    (denseMaxminDijkstra G src).steps = (Fintype.card V) ^ 2 + 2 * Fintype.card V := by
  unfold denseMaxminDijkstra
  dsimp only
  rw [denseMaxminDijkstraLoop_steps G (Fintype.card V) Finset.univ Finset.card_univ]
  ring

/-- Exact deterministic operation count of single-destination Algorithm 2: `m^2 + 2m`. -/
theorem denseMaxminDijkstraDest_steps_eq (G : WeightedDigraph V W) (dst : V) :
    (denseMaxminDijkstraDest G dst).steps = (Fintype.card V) ^ 2 + 2 * Fintype.card V :=
  denseMaxminDijkstra_steps_eq G.reverse dst

/-- **Lemma 3 (asymptotic time bound)** (`lem:dense-dijkstra`, `main.tex:122-125`):
single-source and single-destination maxmin-weight paths take deterministic (hence also
expected) time `O(m^2)`. -/
theorem denseMaxminDijkstra_steps_isBigO :
    (fun m : ℕ => ((m ^ 2 + 2 * m : ℕ) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩⟩
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

end DenseDijkstra

/-! ### Algorithm 3: Single-pivot partitioning (`lem:schulze-pivot`, `main.tex:150-169`) -/

section SinglePivot

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]

/-- Output of Algorithm 3 (`alg:single-pivot`, `main.tex:158-166`): three-way partition of `S`
into elements less than (`less`), incomparable to (`incomp`), and greater than (`greater`) the
pivot `p`, plus the exact operation count `steps`. -/
@[ext]
structure PivotResult (V : Type*) where
  /-- `L = {v ∈ S : v < p}`. -/
  less : Finset V
  /-- `I = {v ∈ S : v || p}`. -/
  incomp : Finset V
  /-- `H = {v ∈ S : p < v}`. -/
  greater : Finset V
  /-- Exact operation count of Algorithm 3. -/
  steps : ℕ

/-- **Algorithm 3** (`alg:single-pivot`, `main.tex:158-166`): compute `B(p, ·)` and `B(·, p)`
via two calls to Algorithm 2 (`denseMaxminDijkstra` and `denseMaxminDijkstraDest`), then
partition `S` into `L`, `I`, `H` by comparing `B(v, p)` and `B(p, v)`. -/
noncomputable def schulzePivot (G : WeightedDigraph V W) (p : V) (S : Finset V) :
    PivotResult V :=
  let outRes := denseMaxminDijkstra G p
  let inRes := denseMaxminDijkstraDest G p
  { less := S.filter fun v => inRes.dist v < outRes.dist v
    incomp := S.filter fun v => inRes.dist v = outRes.dist v
    greater := S.filter fun v => outRes.dist v < inRes.dist v
    steps := outRes.steps + inRes.steps + S.card }

/-- **Lemma 4 (partition `L`)** (`lem:schulze-pivot`, `main.tex:150-169`):
`v ∈ L ↔ v ∈ S ∧ v < p` in the Schulze order. -/
theorem mem_schulzePivot_less_iff (G : WeightedDigraph V W) (p : V) (S : Finset V) (v : V) :
    v ∈ (schulzePivot G p S).less ↔ v ∈ S ∧ (schulzeOrder G).lt v p := by
  simp only [schulzePivot, Finset.mem_filter, denseMaxminDijkstra_correct,
    denseMaxminDijkstraDest_correct, schulzeOrder_lt_iff]

/-- **Lemma 4 (partition `I`)** (`lem:schulze-pivot`, `main.tex:150-169`):
`v ∈ I ↔ v ∈ S ∧ v || p` in the Schulze order. -/
theorem mem_schulzePivot_incomp_iff (G : WeightedDigraph V W) (p : V) (S : Finset V) (v : V) :
    v ∈ (schulzePivot G p S).incomp ↔ v ∈ S ∧ (schulzeOrder G).incomp v p := by
  simp only [schulzePivot, Finset.mem_filter, denseMaxminDijkstra_correct,
    denseMaxminDijkstraDest_correct, schulzeOrder_incomp_iff]

/-- **Lemma 4 (partition `H`)** (`lem:schulze-pivot`, `main.tex:150-169`):
`v ∈ H ↔ v ∈ S ∧ p < v` in the Schulze order. -/
theorem mem_schulzePivot_greater_iff (G : WeightedDigraph V W) (p : V) (S : Finset V) (v : V) :
    v ∈ (schulzePivot G p S).greater ↔ v ∈ S ∧ (schulzeOrder G).lt p v := by
  simp only [schulzePivot, Finset.mem_filter, denseMaxminDijkstra_correct,
    denseMaxminDijkstraDest_correct, schulzeOrder_lt_iff]

/-- `L`, `I`, and `H` form a pairwise disjoint partition of `S`. -/
theorem schulzePivot_partition (G : WeightedDigraph V W) (p : V) (S : Finset V) :
    let res := schulzePivot G p S
    Disjoint res.less res.incomp ∧
    Disjoint res.less res.greater ∧
    Disjoint res.incomp res.greater ∧
    res.less ∪ res.incomp ∪ res.greater = S := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hL hI
    rw [mem_schulzePivot_less_iff] at hL
    rw [mem_schulzePivot_incomp_iff, StrictPartialOrder.incomp_iff] at hI
    exact hI.2.1 hL.2
  · rw [Finset.disjoint_left]
    intro v hL hH
    rw [mem_schulzePivot_less_iff] at hL
    rw [mem_schulzePivot_greater_iff] at hH
    exact (schulzeOrder G).asymm hL.2 hH.2
  · rw [Finset.disjoint_left]
    intro v hI hH
    rw [mem_schulzePivot_incomp_iff, StrictPartialOrder.incomp_iff] at hI
    rw [mem_schulzePivot_greater_iff] at hH
    exact hI.2.2 hH.2
  · ext v
    simp only [Finset.mem_union, mem_schulzePivot_less_iff, mem_schulzePivot_incomp_iff,
      mem_schulzePivot_greater_iff]
    constructor
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases (schulzeOrder G).lt_or_incomp_or_gt v p with hlt | hinc | hgt
      · exact Or.inl (Or.inl ⟨hv, hlt⟩)
      · exact Or.inl (Or.inr ⟨hv, hinc⟩)
      · exact Or.inr ⟨hv, hgt⟩

/-- Exact operation count of Algorithm 3 (`alg:single-pivot`). -/
theorem schulzePivot_steps_eq (G : WeightedDigraph V W) (p : V) (S : Finset V) :
    (schulzePivot G p S).steps =
      2 * ((Fintype.card V) ^ 2 + 2 * Fintype.card V) + S.card := by
  simp only [schulzePivot, denseMaxminDijkstra_steps_eq, denseMaxminDijkstraDest_steps_eq]
  ring

/-- Uniform quadratic upper bound on the operation count of Algorithm 3 for any `S ⊆ V`:
`steps ≤ 2m^2 + 5m`. -/
theorem schulzePivot_steps_le (G : WeightedDigraph V W) (p : V) (S : Finset V) :
    (schulzePivot G p S).steps ≤ 2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V := by
  rw [schulzePivot_steps_eq]
  have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

/-- **Lemma 4 (asymptotic time bound)** (`lem:schulze-pivot`, `main.tex:150-153`):
pivoting on any vertex `p` takes time `O(m^2)`. -/
theorem schulzePivot_steps_isBigO :
    (fun m : ℕ => ((2 * m ^ 2 + 5 * m : ℕ) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩⟩
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

end SinglePivot

end Papers.arxiv_2411_18790
