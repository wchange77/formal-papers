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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2607_07728.Memoization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Complexity, Memory Usage, and Memoization Counterexample (§4.5–§4.6)

This module formalizes the asymptotic time complexity bounds (§4.5, `main.tex:238-265`), the
active memory usage bound (§4.6, `main.tex:271-281`), and the concrete counterexample refuting
the paper's unqualified claim at `main.tex:234` that exploratory builds can always be memoized
purely by backpointer across context mutations.

## Main definitions

* `Papers.arxiv_2607_07728.derivBackpointerStorage`: Total backpointer references stored across
  all candidate derivations of a node (`main.tex:277`).
* `Papers.arxiv_2607_07728.peakActiveMemory`: Peak active working memory combining exploratory
  cache size, candidate non-terminals, candidate contexts, and derivation backpointers
  (`main.tex:273-280`).
* `Papers.arxiv_2607_07728.cacheCexSPPF`, `Papers.arxiv_2607_07728.cacheCexSpec`: Concrete
  well-formed 8-node SPPF (`k = 2, r = 3`) with a well-behaved context-sensitive chooser
  witnessing the failure of context-blind `BP`-keyed exploratory memoization (`main.tex:234`).

## Main results

* `Papers.arxiv_2607_07728.totalTime_real_bounds_density_and_k`: Exact real-valued identity
  and upper bound linking the amortized solver cost to ambiguity density `δ = (1/n) ∑ |H|` and
  ambiguity bound `k` (`main.tex:247-265`).
* `Papers.arxiv_2607_07728.perNodeSolve_costIsBigO`: Per-node resolution is `O(|H| r)` in
  `Cslib.CostIsBigO` (`main.tex:242`).
* `Papers.arxiv_2607_07728.totalSolver_costIsBigO_density`,
  `Papers.arxiv_2607_07728.totalSolver_costIsBigO_bounded`,
  `Papers.arxiv_2607_07728.totalSolver_costIsBigO_linear`: Total solver time is `O(δ n r)`,
  `O(k n r)`, and `O(n)` for fixed `k, r` in `Cslib.CostIsBigO` (`main.tex:250-265`).
* `Papers.arxiv_2607_07728.peakActiveMemory_le`,
  `Papers.arxiv_2607_07728.peakActiveMemory_costIsBigO`: Peak memory scales as `O(n + k C + k r)`
  (`main.tex:271-281`).
* `Papers.arxiv_2607_07728.exploreBuild_depends_on_context` and
  `Papers.arxiv_2607_07728.global_bp_cache_diverges_across_mutation`: Compiling disproofs of
  context-blind exploratory caching (`main.tex:234`), paired with the sharp repair via
  `memoRunFlushM_sound`.
-/

public section

namespace Papers.arxiv_2607_07728

open Cslib
open Cslib.Algorithms.Lean
open scoped BigOperators

variable {BP Node Ctx : Type*}

/-! ### Real-Valued Density Identity and `Cslib.CostIsBigO` Time Bounds (§4.5) -/

/-- **Section 4.5 (`main.tex:247-265`)**: The natural-number solver time bound
`12 * (r + 1) * B.totalDerivCount` equals `12 * (δ * n * (r + 1))` and is bounded above by
`12 * (k * n * (r + 1))` whenever `B.HasAmbiguityBound k`. -/
theorem totalTime_real_bounds_density_and_k {B : SPPF BP} {k : ℕ} (hk : B.HasAmbiguityBound k)
    (r : ℕ) :
    ((12 * (r + 1) * B.totalDerivCount : ℕ) : ℝ) =
      12 * (B.ambiguityDensity * (B.size : ℝ) * ((r + 1 : ℕ) : ℝ)) ∧
    ((12 * (r + 1) * B.totalDerivCount : ℕ) : ℝ) ≤
      12 * ((k : ℝ) * (B.size : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
  have hden := B.totalDerivCount_cast_eq
  have hle := B.ambiguityDensity_le hk
  have hn_nn : (0 : ℝ) ≤ (B.size : ℝ) := Nat.cast_nonneg _
  have hr_nn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have heq : ((12 * (r + 1) * B.totalDerivCount : ℕ) : ℝ) =
      12 * (B.ambiguityDensity * (B.size : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, hden]
    push_cast
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 : B.ambiguityDensity * (B.size : ℝ) ≤ (k : ℝ) * (B.size : ℝ) :=
    mul_le_mul_of_nonneg_right hle hn_nn
  have h2 : B.ambiguityDensity * (B.size : ℝ) * ((r + 1 : ℕ) : ℝ) ≤
      (k : ℝ) * (B.size : ℝ) * ((r + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right h1 hr_nn
  linarith

/-- **Section 4.5 (`main.tex:242`) — Per-Node Cost `O(|H| r)`**:
Across any family of cached single-node resolution instances, the `TimeM` cost of resolving an
ambiguous backpointer `h` satisfies `Cslib.CostIsBigO` of `O(|H| r)`. -/
theorem perNodeSolve_costIsBigO [DecidableEq BP] [DecidableEq Node] {α : Type*}
    (B : α → SPPF BP) (S : α → DisambiguationSpec BP Node Ctx)
    (enum : α → BP → List (List BP)) (c : α → Ctx) (h : α → BP)
    (cache : α → MemoCache BP Node) (r : α → ℕ)
    (hB : ∀ x, (B x).WellFormed)
    (hr : ∀ x, (B x).HasDerivLengthBound (r x))
    (hW : ∀ x, ∀ ctx, (S x).IsWellBehavedChooser ctx)
    (hSep : ∀ x, SeparatesCompetingBackpointers (B x) (S x))
    (hE : ∀ x, IsValidEnum (B x) (enum x))
    (hh : ∀ x, h x ∈ (B x).nodes)
    (hFull : ∀ x, (cache x).dom = (B x).nodes)
    (hValid : ∀ x, ∀ bp n,
      (cache x).lookup bp = some n → exploreBuild (B x) (S x) (enum x) bp (c x) = some n) :
    CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun x => ((B x).derivs (h x)).card * r x)
      (fun x =>
        (solveCandidatesMemoM ((S x).choose (c x))
          (memoExploreM (B x) (S x) (enum x) (c x))
          (enum x (h x)) (cache x)).time) := by
  refine CostIsBigO.of_le_add_mul 1 4 fun x => ?_
  have htime :=
    memoSolveM_cached_time_le (hB x) (hr x) (hW x) (hSep x) (hE x) (c x) (hh x) (hFull x)
      (hValid x)
  linarith

/-- **Section 4.5 (`main.tex:264`) — Total Solver Time `O(δ n r)`**:
Across any family of single-visit well-formed SPPF instances with `1 ≤ r x` and
`ExploreContextInvariant`, the total solver time of `memoRunM` is `O(δ · n · r)`, where
`(B x).totalDerivCount * r x = δ · n · r` as reals. -/
theorem totalSolver_costIsBigO_density [DecidableEq BP] [DecidableEq Node] {α : Type*}
    (B : α → SPPF BP) (S : α → DisambiguationSpec BP Node Ctx)
    (enum : α → BP → List (List BP)) (c₀ : α → Ctx) (r : α → ℕ)
    (hB : ∀ x, (B x).WellFormed)
    (hr : ∀ x, (B x).HasDerivLengthBound (r x))
    (hr_pos : ∀ x, 1 ≤ r x)
    (hW : ∀ x, ∀ ctx, (S x).IsWellBehavedChooser ctx)
    (hSep : ∀ x, SeparatesCompetingBackpointers (B x) (S x))
    (hE : ∀ x, IsValidEnum (B x) (enum x))
    (hInv : ∀ x, ExploreContextInvariant (B x) (S x) (enum x))
    (hSingleVisit : ∀ x, ∀ cOut node visited,
      (memoRunM (B x) (S x) (enum x) (c₀ x)).ret.1 = some (cOut, node, visited) →
      visited.Nodup) :
    (∀ x, (((B x).totalDerivCount * r x : ℕ) : ℝ) =
      (B x).ambiguityDensity * ((B x).size : ℝ) * (r x : ℝ)) ∧
    CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun x => (B x).totalDerivCount * r x)
      (fun x => (memoRunM (B x) (S x) (enum x) (c₀ x)).time) := by
  refine ⟨fun x => ?_, CostIsBigO.of_le_add_mul 0 24 fun x => ?_⟩
  · rw [Nat.cast_mul, (B x).totalDerivCount_cast_eq]
  · obtain ⟨cOut, node, visited, hret, _, _, hbound⟩ :=
      memoRunM_sound_and_time_le (hB x) (hr x) (hW x) (hSep x) (hE x) (hInv x) (c₀ x)
    have htime := (hbound (hSingleVisit x cOut node visited hret)).2
    have hr1 : r x + 1 ≤ 2 * r x := by have := hr_pos x; omega
    have hmul : 12 * (r x + 1) * (B x).totalDerivCount ≤ 24 * ((B x).totalDerivCount * r x) := by
      have h1 : (r x + 1) * (B x).totalDerivCount ≤ (2 * r x) * (B x).totalDerivCount :=
        Nat.mul_le_mul_right _ hr1
      linarith
    omega

/-- **Section 4.5 (`main.tex:255`) — Worst-Case Bounded-Ambiguity Solver Time `O(k n r)`**:
Under uniform ambiguity bound `|H| ≤ k x` and `1 ≤ r x`, total solver time is `O(k · n · r)`. -/
theorem totalSolver_costIsBigO_bounded [DecidableEq BP] [DecidableEq Node] {α : Type*}
    (B : α → SPPF BP) (S : α → DisambiguationSpec BP Node Ctx)
    (enum : α → BP → List (List BP)) (c₀ : α → Ctx) (k r : α → ℕ)
    (hB : ∀ x, (B x).WellFormed)
    (hk : ∀ x, (B x).HasAmbiguityBound (k x))
    (hr : ∀ x, (B x).HasDerivLengthBound (r x))
    (hr_pos : ∀ x, 1 ≤ r x)
    (hW : ∀ x, ∀ ctx, (S x).IsWellBehavedChooser ctx)
    (hSep : ∀ x, SeparatesCompetingBackpointers (B x) (S x))
    (hE : ∀ x, IsValidEnum (B x) (enum x))
    (hInv : ∀ x, ExploreContextInvariant (B x) (S x) (enum x))
    (hSingleVisit : ∀ x, ∀ cOut node visited,
      (memoRunM (B x) (S x) (enum x) (c₀ x)).ret.1 = some (cOut, node, visited) →
      visited.Nodup) :
    CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun x => k x * (B x).size * r x)
      (fun x => (memoRunM (B x) (S x) (enum x) (c₀ x)).time) := by
  refine CostIsBigO.of_le_add_mul 0 24 fun x => ?_
  obtain ⟨cOut, node, visited, hret, _, _, hbound⟩ :=
    memoRunM_sound_and_time_le (hB x) (hr x) (hW x) (hSep x) (hE x) (hInv x) (c₀ x)
  have htime := (hbound (hSingleVisit x cOut node visited hret)).2
  have htot : (B x).totalDerivCount ≤ k x * (B x).size := (B x).totalDerivCount_le (hk x)
  have hr1 : r x + 1 ≤ 2 * r x := by have := hr_pos x; omega
  have hmul1 : 12 * (r x + 1) * (B x).totalDerivCount ≤ 12 * (2 * r x) * (k x * (B x).size) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 12 hr1) htot
  have hmul2 : 12 * (2 * r x) * (k x * (B x).size) = 24 * (k x * (B x).size * r x) := by ring
  omega

/-- **Section 4.5 (`main.tex:255, 269`) — Linear Scaling `O(n)` for Fixed Grammar Bounds `k, r`**:
When grammar parameters `k` and `r` are fixed, total solver time scales linearly in `n = B.size`. -/
theorem totalSolver_costIsBigO_linear [DecidableEq BP] [DecidableEq Node] {α : Type*}
    (k r : ℕ) (B : α → SPPF BP) (S : α → DisambiguationSpec BP Node Ctx)
    (enum : α → BP → List (List BP)) (c₀ : α → Ctx)
    (hB : ∀ x, (B x).WellFormed)
    (hk : ∀ x, (B x).HasAmbiguityBound k)
    (hr : ∀ x, (B x).HasDerivLengthBound r)
    (hW : ∀ x, ∀ ctx, (S x).IsWellBehavedChooser ctx)
    (hSep : ∀ x, SeparatesCompetingBackpointers (B x) (S x))
    (hE : ∀ x, IsValidEnum (B x) (enum x))
    (hInv : ∀ x, ExploreContextInvariant (B x) (S x) (enum x))
    (hSingleVisit : ∀ x, ∀ cOut node visited,
      (memoRunM (B x) (S x) (enum x) (c₀ x)).ret.1 = some (cOut, node, visited) →
      visited.Nodup) :
    CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ))
      (fun x => (B x).size)
      (fun x => (memoRunM (B x) (S x) (enum x) (c₀ x)).time) := by
  refine CostIsBigO.of_le_add_mul 0 (12 * (r + 1) * k) fun x => ?_
  obtain ⟨cOut, node, visited, hret, _, _, hbound⟩ :=
    memoRunM_sound_and_time_le (hB x) (hr x) (hW x) (hSep x) (hE x) (hInv x) (c₀ x)
  have htime := (hbound (hSingleVisit x cOut node visited hret)).2
  have htot : (B x).totalDerivCount ≤ k * (B x).size := (B x).totalDerivCount_le (hk x)
  have hmul : 12 * (r + 1) * (B x).totalDerivCount ≤ 12 * (r + 1) * (k * (B x).size) :=
    Nat.mul_le_mul_left _ htot
  have hassoc : 12 * (r + 1) * (k * (B x).size) = 12 * (r + 1) * k * (B x).size := by ring
  omega

/-! ### Active Memory Usage (§4.6, `main.tex:271-281`) -/

/-- Total backpointer entries stored across all candidate derivations of node `h`
(`main.tex:277`). -/
def derivBackpointerStorage (B : SPPF BP) (h : BP) : ℕ :=
  ∑ d ∈ B.derivs h, d.length

/-- Backpointer storage at `h` is bounded by `|H| * r` and by `k * r` (`main.tex:277`). -/
theorem derivBackpointerStorage_le {B : SPPF BP} {k r : ℕ} (hk : B.HasAmbiguityBound k)
    (hr : B.HasDerivLengthBound r) {h : BP} (hh : h ∈ B.nodes) :
    derivBackpointerStorage B h ≤ (B.derivs h).card * r ∧
    derivBackpointerStorage B h ≤ k * r := by
  have h1 : derivBackpointerStorage B h ≤ (B.derivs h).card * r := by
    unfold derivBackpointerStorage
    calc
      ∑ d ∈ B.derivs h, d.length ≤ ∑ _d ∈ B.derivs h, r :=
        Finset.sum_le_sum fun d hd => hr.length_le hh hd
      _ = (B.derivs h).card * r := by simp
  exact ⟨h1, le_trans h1 (Nat.mul_le_mul_right r (hk.card_le hh))⟩

/-- Peak active memory during resolution of node `h` with exploratory cache `cache` and
per-candidate context size `ctxSize` (`main.tex:273-280`):
`cache.size` (exploratory cache, `≤ n`) + `|H|` (built candidate non-terminals, `≤ k`) +
`|H| * ctxSize` (per-candidate contexts, `≤ k * C`) + `derivBackpointerStorage B h` (`≤ k * r`). -/
def peakActiveMemory (B : SPPF BP) (h : BP) (cache : MemoCache BP Node) (ctxSize : ℕ) : ℕ :=
  cache.size + (B.derivs h).card + (B.derivs h).card * ctxSize + derivBackpointerStorage B h

/-- **Section 4.6 (`main.tex:273-280`)**: Exact active memory bound `≤ n + k + k C + k r`, and
`≤ 2 * (n + k C + k r)` whenever `1 ≤ ctxSize ∨ 1 ≤ r`. -/
theorem peakActiveMemory_le {B : SPPF BP} {k r : ℕ} (hk : B.HasAmbiguityBound k)
    (hr : B.HasDerivLengthBound r) {h : BP} (hh : h ∈ B.nodes)
    {cache : MemoCache BP Node} (hsub : cache.dom ⊆ B.nodes) (ctxSize : ℕ) :
    peakActiveMemory B h cache ctxSize ≤ B.size + k + k * ctxSize + k * r ∧
    (1 ≤ ctxSize ∨ 1 ≤ r →
      peakActiveMemory B h cache ctxSize ≤ 2 * (B.size + k * ctxSize + k * r)) := by
  have hcache : cache.size ≤ B.size := MemoCache.size_le_sppf_size hsub
  have hcard : (B.derivs h).card ≤ k := hk.card_le hh
  have hctx : (B.derivs h).card * ctxSize ≤ k * ctxSize := Nat.mul_le_mul_right ctxSize hcard
  have hbp : derivBackpointerStorage B h ≤ k * r := (derivBackpointerStorage_le hk hr hh).2
  have hmain : peakActiveMemory B h cache ctxSize ≤ B.size + k + k * ctxSize + k * r := by
    unfold peakActiveMemory
    omega
  refine ⟨hmain, fun hpos => ?_⟩
  rcases hpos with hC | hR
  · have hkC : k ≤ k * ctxSize := Nat.le_mul_of_pos_right k hC
    omega
  · have hkR : k ≤ k * r := Nat.le_mul_of_pos_right k hR
    omega

/-- **Section 4.6 (`main.tex:280`) — Asymptotic Memory Scaling `O(n + k C + k r)`**:
Across any family of bounded-ambiguity SPPFs with valid exploratory cache and `1 ≤ ctxSize x` or
`1 ≤ r x`, peak active memory satisfies `Cslib.CostIsBigO` of `O(n + k C + k r)`. -/
theorem peakActiveMemory_costIsBigO {α : Type*}
    (B : α → SPPF BP) (h : α → BP) (cache : α → MemoCache BP Node)
    (k r ctxSize : α → ℕ)
    (hk : ∀ x, (B x).HasAmbiguityBound (k x))
    (hr : ∀ x, (B x).HasDerivLengthBound (r x))
    (hh : ∀ x, h x ∈ (B x).nodes)
    (hsub : ∀ x, (cache x).dom ⊆ (B x).nodes)
    (hpos : ∀ x, 1 ≤ ctxSize x ∨ 1 ≤ r x) :
    CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun x => (B x).size + k x * ctxSize x + k x * r x)
      (fun x => peakActiveMemory (B x) (h x) (cache x) (ctxSize x)) := by
  refine CostIsBigO.of_le_add_mul 0 2 fun x => ?_
  have hle := (peakActiveMemory_le (hk x) (hr x) (hh x) (hsub x) (ctxSize x)).2 (hpos x)
  omega

/-! ### Counterexample to Context-Blind `BP`-Only Exploratory Memoization (`main.tex:234`) -/

/-- Backpointer labels for the 8-node counterexample SPPF refuting `main.tex:234`. -/
inductive CacheCexBP where
  | root
  | check
  | mutator
  | use
  | ambig
  | leafL
  | leafR
  | leafMid
  deriving DecidableEq

/-- Concrete AST nodes for the `main.tex:234` counterexample. -/
inductive CacheCexNode where
  | nL
  | nR
  | nMid
  | nMut
  | nAmbigL
  | nAmbigR
  | nCheckAmbig
  | nCheckMid
  | nUseAmbig
  | nUseMid
  | nRoot (checkIsAmbig useIsAmbig : Bool)
  | nOther
  deriving DecidableEq

/-- Canonical derivation enumeration for `cacheCexSPPF`. -/
def cacheCexEnum : CacheCexBP → List (List CacheCexBP)
  | .root => [[.check, .mutator, .use]]
  | .check => [[.ambig], [.leafMid]]
  | .mutator => [[]]
  | .use => [[.ambig], [.leafMid]]
  | .ambig => [[.leafL], [.leafR]]
  | .leafL => [[]]
  | .leafR => [[]]
  | .leafMid => [[]]

/-- Finite acyclic SPPF (`n = 8, k = 2, r = 3`) in which `check` explores `ambig` under `c = false`,
`mutator` flips `c` to `true`, and `use` re-explores `ambig` under `c = true`. -/
def cacheCexSPPF : SPPF CacheCexBP where
  nodes := {.root, .check, .mutator, .use, .ambig, .leafL, .leafR, .leafMid}
  start := .root
  start_mem := by simp
  derivs h := (cacheCexEnum h).toFinset
  derivs_nonempty h _ := by
    cases h <;> simp [cacheCexEnum]
  closed h _ d hd bp _ := by
    cases bp <;> simp

private def cacheCexRank : CacheCexBP → ℕ
  | .leafL => 0
  | .leafR => 0
  | .leafMid => 0
  | .mutator => 0
  | .ambig => 1
  | .check => 2
  | .use => 2
  | .root => 3

/-- `cacheCexSPPF` is well-formed (acyclic) with `k = 2` and `r = 3`. -/
theorem cacheCexSPPF_wellFormed :
    cacheCexSPPF.WellFormed ∧ cacheCexSPPF.HasAmbiguityBound 2 ∧
    cacheCexSPPF.HasDerivLengthBound 3 := by
  have hsize : cacheCexSPPF.size = 8 := by
    rw [SPPF.size_eq_card]
    decide
  refine ⟨(SPPF.wellFormed_iff_exists_rank cacheCexSPPF).mpr
    ⟨cacheCexRank, fun h _ => by rw [hsize]; cases h <;> decide, fun u v huv => ?_⟩,
    SPPF.hasAmbiguityBound_of_forall fun h _ => by cases h <;> decide,
    SPPF.hasDerivLengthBound_of_forall fun h _ d hd => ?_⟩
  · obtain ⟨_, d, hd, hu⟩ := (SPPF.childEdge_iff cacheCexSPPF u v).mp huv
    cases v <;>
      simp only [cacheCexSPPF, cacheCexEnum, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hd
    · rcases hd with rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> decide
    · rcases hd with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
        subst hu <;> decide
    · rcases hd with rfl; simp at hu
    · rcases hd with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
        subst hu <;> decide
    · rcases hd with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
        subst hu <;> decide
    · rcases hd with rfl; simp at hu
    · rcases hd with rfl; simp at hu
    · rcases hd with rfl; simp at hu
  · cases h <;>
      simp only [cacheCexSPPF, cacheCexEnum, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hd
    · rcases hd with rfl; decide
    · rcases hd with rfl | rfl <;> decide
    · rcases hd with rfl; decide
    · rcases hd with rfl | rfl <;> decide
    · rcases hd with rfl | rfl <;> decide
    · rcases hd with rfl; decide
    · rcases hd with rfl; decide
    · rcases hd with rfl; decide

/-- `cacheCexEnum` is a valid enumeration of `cacheCexSPPF`. -/
theorem cacheCexEnum_valid : IsValidEnum cacheCexSPPF cacheCexEnum :=
  isValidEnum_of_forall fun h _ => ⟨by cases h <;> decide, fun d => by simp [cacheCexSPPF]⟩

/-- Context-dependent preference rank on `CacheCexNode`: under `c = false`, `nL` beats `nR`
(so `ambig` yields `nAmbigL`, which loses to `nMid`); under `c = true`, `nR` beats `nL`
(so `ambig` yields `nAmbigR`, which beats `nMid`). -/
def cacheCexKey (c : Bool) : CacheCexNode → ℕ
  | .nOther => 0
  | .nL => if c then 1 else 2
  | .nR => if c then 2 else 1
  | .nAmbigL => 3
  | .nMid => 4
  | .nAmbigR => 5
  | .nMut => 6
  | .nCheckAmbig => 7
  | .nCheckMid => 8
  | .nUseAmbig => 9
  | .nUseMid => 10
  | .nRoot false false => 11
  | .nRoot false true => 12
  | .nRoot true false => 13
  | .nRoot true true => 14

private def cacheCexKeyInv (c : Bool) : ℕ → CacheCexNode
  | 0 => .nOther
  | 1 => if c then .nL else .nR
  | 2 => if c then .nR else .nL
  | 3 => .nAmbigL
  | 4 => .nMid
  | 5 => .nAmbigR
  | 6 => .nMut
  | 7 => .nCheckAmbig
  | 8 => .nCheckMid
  | 9 => .nUseAmbig
  | 10 => .nUseMid
  | 11 => .nRoot false false
  | 12 => .nRoot false true
  | 13 => .nRoot true false
  | 14 => .nRoot true true
  | _ => .nOther

private theorem cacheCexKey_injective (c : Bool) : Function.Injective (cacheCexKey c) := by
  refine Function.LeftInverse.injective (g := cacheCexKeyInv c) fun a => ?_
  cases c <;> cases a with
  | nRoot b1 b2 => cases b1 <;> cases b2 <;> rfl
  | _ => rfl

/-- Disambiguation specification for the `main.tex:234` counterexample. -/
def cacheCexSpec : DisambiguationSpec CacheCexBP CacheCexNode Bool where
  buildNode bp children :=
    match bp, children with
    | .leafL, _ => .nL
    | .leafR, _ => .nR
    | .leafMid, _ => .nMid
    | .mutator, _ => .nMut
    | .ambig, [.nL] => .nAmbigL
    | .ambig, [.nR] => .nAmbigR
    | .check, [.nAmbigL] => .nCheckAmbig
    | .check, [.nAmbigR] => .nCheckAmbig
    | .check, [.nMid] => .nCheckMid
    | .use, [.nAmbigL] => .nUseAmbig
    | .use, [.nAmbigR] => .nUseAmbig
    | .use, [.nMid] => .nUseMid
    | .root, [.nCheckAmbig, _, .nUseAmbig] => .nRoot true true
    | .root, [.nCheckAmbig, _, .nUseMid] => .nRoot true false
    | .root, [.nCheckMid, _, .nUseAmbig] => .nRoot false true
    | .root, [.nCheckMid, _, .nUseMid] => .nRoot false false
    | _, _ => .nOther
  updateCtx bp _ c := if bp = .mutator then true else c
  choose c a b := decide (cacheCexKey c b ≤ cacheCexKey c a)

/-- `cacheCexSpec.choose c` is a well-behaved chooser inducing a strict total order for every
context `c : Bool`. -/
theorem cacheCexSpec_wellBehaved (c : Bool) : cacheCexSpec.IsWellBehavedChooser c where
  flip_ne x y hne := by
    have hkne : cacheCexKey c x ≠ cacheCexKey c y := fun h => hne (cacheCexKey_injective c h)
    change decide (cacheCexKey c y ≤ cacheCexKey c x) =
      !decide (cacheCexKey c x ≤ cacheCexKey c y)
    by_cases hlt : cacheCexKey c y ≤ cacheCexKey c x
    · have hgt : ¬ cacheCexKey c x ≤ cacheCexKey c y := by omega
      simp [hlt, hgt]
    · have hge : cacheCexKey c x ≤ cacheCexKey c y := by omega
      simp [hlt, hge]
  trans x y z hxy hyz := by
    rw [DisambiguationSpec.lt_iff] at hxy hyz ⊢
    change x ≠ z ∧ decide (cacheCexKey c z ≤ cacheCexKey c x) = false
    have h1 : cacheCexKey c x < cacheCexKey c y := by
      have h := hxy.2
      change decide (cacheCexKey c y ≤ cacheCexKey c x) = false at h
      simp only [decide_eq_false_iff_not, not_le] at h
      exact h
    have h2 : cacheCexKey c y < cacheCexKey c z := by
      have h := hyz.2
      change decide (cacheCexKey c z ≤ cacheCexKey c y) = false at h
      simp only [decide_eq_false_iff_not, not_le] at h
      exact h
    refine ⟨fun hxz => by rw [hxz] at h1; omega, ?_⟩
    simp only [decide_eq_false_iff_not, not_le]
    omega

private theorem cacheCex_buildNode_ambig_ne_leafMid (l₁ l₂ : List CacheCexNode) :
    cacheCexSpec.buildNode .ambig l₁ ≠ cacheCexSpec.buildNode .leafMid l₂ := by
  unfold cacheCexSpec
  cases l₁ with
  | nil => simp
  | cons x xs => cases x <;> cases xs <;> simp

private theorem cacheCexSpec_separates :
    SeparatesCompetingBackpointers cacheCexSPPF cacheCexSpec := by
  refine separatesCompetingBackpointers_of_forall ?_
  intro h _ d₁ hd₁ d₂ hd₂ i bp₁ bp₂ hget₁ hget₂ hne l₁ l₂
  cases h <;>
    simp only [cacheCexSPPF, cacheCexEnum, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hd₁ hd₂
  · rcases hd₁ with rfl; rcases hd₂ with rfl
    exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
  · rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget₁ hget₂
        subst hget₁; subst hget₂
        exact cacheCex_buildNode_ambig_ne_leafMid l₁ l₂
      | succ _ => simp at hget₁
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget₁ hget₂
        subst hget₁; subst hget₂
        exact (cacheCex_buildNode_ambig_ne_leafMid l₂ l₁).symm
      | succ _ => simp at hget₁
    · exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
  · rcases hd₁ with rfl; rcases hd₂ with rfl
    exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
  · rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget₁ hget₂
        subst hget₁; subst hget₂
        exact cacheCex_buildNode_ambig_ne_leafMid l₁ l₂
      | succ _ => simp at hget₁
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget₁ hget₂
        subst hget₁; subst hget₂
        exact (cacheCex_buildNode_ambig_ne_leafMid l₂ l₁).symm
      | succ _ => simp at hget₁
    · exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
  · rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget₁ hget₂
        subst hget₁; subst hget₂
        simp [cacheCexSpec]
      | succ _ => simp at hget₁
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget₁ hget₂
        subst hget₁; subst hget₂
        simp [cacheCexSpec]
      | succ _ => simp at hget₁
    · exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
  · rcases hd₁ with rfl; rcases hd₂ with rfl
    exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
  · rcases hd₁ with rfl; rcases hd₂ with rfl
    exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim
  · rcases hd₁ with rfl; rcases hd₂ with rfl
    exact (hne (Option.some.inj (hget₁.symm.trans hget₂))).elim

private theorem cacheCex_build_leafL (c d : Bool) :
    build cacheCexSPPF cacheCexSpec cacheCexEnum .leafL c d = some (c, .nL) := by
  rw [build_unfold cacheCexSPPF_wellFormed.1 cacheCexSpec_wellBehaved cacheCexSpec_separates
    cacheCexEnum_valid (by simp [cacheCexSPPF])]
  simp [cacheCexEnum, solveCandidatesOpt_singleton, cacheCexSpec]

private theorem cacheCex_build_leafR (c d : Bool) :
    build cacheCexSPPF cacheCexSpec cacheCexEnum .leafR c d = some (c, .nR) := by
  rw [build_unfold cacheCexSPPF_wellFormed.1 cacheCexSpec_wellBehaved cacheCexSpec_separates
    cacheCexEnum_valid (by simp [cacheCexSPPF])]
  simp [cacheCexEnum, solveCandidatesOpt_singleton, cacheCexSpec]

private theorem cacheCex_build_leafMid (c d : Bool) :
    build cacheCexSPPF cacheCexSpec cacheCexEnum .leafMid c d = some (c, .nMid) := by
  rw [build_unfold cacheCexSPPF_wellFormed.1 cacheCexSpec_wellBehaved cacheCexSpec_separates
    cacheCexEnum_valid (by simp [cacheCexSPPF])]
  simp [cacheCexEnum, solveCandidatesOpt_singleton, cacheCexSpec]

private theorem cacheCex_build_mutator (c : Bool) :
    build cacheCexSPPF cacheCexSpec cacheCexEnum .mutator c true = some (true, .nMut) := by
  rw [build_unfold cacheCexSPPF_wellFormed.1 cacheCexSpec_wellBehaved cacheCexSpec_separates
    cacheCexEnum_valid (by simp [cacheCexSPPF])]
  simp [cacheCexEnum, solveCandidatesOpt_singleton, cacheCexSpec]

private theorem cacheCex_build_ambig (c d : Bool) :
    build cacheCexSPPF cacheCexSpec cacheCexEnum .ambig c d =
      some (c, if c then .nAmbigR else .nAmbigL) := by
  rw [build_unfold cacheCexSPPF_wellFormed.1 cacheCexSpec_wellBehaved cacheCexSpec_separates
    cacheCexEnum_valid (by simp [cacheCexSPPF])]
  have h1 : exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum .leafL c = some .nL := by
    rw [exploreBuild_eq_map_build, cacheCex_build_leafL]; rfl
  have h2 : exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum .leafR c = some .nR := by
    rw [exploreBuild_eq_map_build, cacheCex_build_leafR]; rfl
  have hs := solveCandidatesOpt_pair_head (cacheCexSpec.choose c)
    (fun bp => exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum bp c)
    (t₁ := []) (t₂ := []) h1 h2 (by decide)
  rw [cacheCexEnum, hs]
  cases c with
  | false =>
    have hch : cacheCexSpec.choose false .nL .nR = true := rfl
    rw [hch]
    simp only [↓reduceIte, buildChildrenAux_cons, buildChildrenAux_nil, cacheCex_build_leafL,
      ite_self]
    cases d <;> rfl
  | true =>
    have hch : cacheCexSpec.choose true .nL .nR = false := rfl
    rw [hch]
    simp only [Bool.false_eq_true, ↓reduceIte, buildChildrenAux_cons, buildChildrenAux_nil,
      cacheCex_build_leafR, ite_self]
    cases d <;> rfl

/-- **Counterexample to `main.tex:234` (Part 1 — Context-Dependence of Exploratory Builds)**:
On the well-formed SPPF `cacheCexSPPF` with well-behaved chooser `cacheCexSpec`, the exploratory
build `U(.ambig, c, false)` produces `.nAmbigL` under `c = false` and `.nAmbigR` under `c = true`,
disproving the claim that exploratory builds depend solely on the structure of `H`. -/
theorem exploreBuild_depends_on_context :
    exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum .ambig false = some .nAmbigL ∧
    exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum .ambig true = some .nAmbigR ∧
    (CacheCexNode.nAmbigL ≠ CacheCexNode.nAmbigR) := by
  refine ⟨?_, ?_, by decide⟩
  · rw [exploreBuild_eq_map_build, cacheCex_build_ambig]; rfl
  · rw [exploreBuild_eq_map_build, cacheCex_build_ambig]; rfl

private theorem cacheCex_run_exact :
    run cacheCexSPPF cacheCexSpec cacheCexEnum false = some (true, .nRoot false true) := by
  rw [run_eq_build_start]
  change build cacheCexSPPF cacheCexSpec cacheCexEnum .root false true = _
  have hcheck : build cacheCexSPPF cacheCexSpec cacheCexEnum .check false true =
      some (false, .nCheckMid) := by
    rw [build_unfold cacheCexSPPF_wellFormed.1 cacheCexSpec_wellBehaved cacheCexSpec_separates
      cacheCexEnum_valid (by simp [cacheCexSPPF])]
    have h1 : exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum .ambig false = some .nAmbigL :=
      exploreBuild_depends_on_context.1
    have h2 : exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum .leafMid false = some .nMid := by
      rw [exploreBuild_eq_map_build, cacheCex_build_leafMid]; rfl
    have hs := solveCandidatesOpt_pair_head (cacheCexSpec.choose false)
      (fun bp => exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum bp false)
      (t₁ := []) (t₂ := []) h1 h2 (by decide)
    have hch : cacheCexSpec.choose false .nAmbigL .nMid = false := rfl
    rw [cacheCexEnum, hs, hch]
    simp only [Bool.false_eq_true, ↓reduceIte, buildChildrenAux_cons, buildChildrenAux_nil,
      cacheCex_build_leafMid]
    rfl
  have huse : build cacheCexSPPF cacheCexSpec cacheCexEnum .use true true =
      some (true, .nUseAmbig) := by
    rw [build_unfold cacheCexSPPF_wellFormed.1 cacheCexSpec_wellBehaved cacheCexSpec_separates
      cacheCexEnum_valid (by simp [cacheCexSPPF])]
    have h1 : exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum .ambig true = some .nAmbigR :=
      exploreBuild_depends_on_context.2.1
    have h2 : exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum .leafMid true = some .nMid := by
      rw [exploreBuild_eq_map_build, cacheCex_build_leafMid]; rfl
    have hs := solveCandidatesOpt_pair_head (cacheCexSpec.choose true)
      (fun bp => exploreBuild cacheCexSPPF cacheCexSpec cacheCexEnum bp true)
      (t₁ := []) (t₂ := []) h1 h2 (by decide)
    have hch : cacheCexSpec.choose true .nAmbigR .nMid = true := rfl
    rw [cacheCexEnum, hs, hch]
    simp only [↓reduceIte, buildChildrenAux_cons, buildChildrenAux_nil, cacheCex_build_ambig]
    rfl
  rw [build_unfold cacheCexSPPF_wellFormed.1 cacheCexSpec_wellBehaved cacheCexSpec_separates
    cacheCexEnum_valid (by simp [cacheCexSPPF])]
  rw [cacheCexEnum, solveCandidatesOpt_singleton]
  simp only [buildChildrenAux_cons, buildChildrenAux_nil, hcheck, cacheCex_build_mutator, huse,
    ↓reduceIte]
  rfl

/-- **Counterexample to `main.tex:234` (Part 2 — Divergence of Global `BP`-Keyed Caching)**:
On `cacheCexSPPF` starting from `c₀ = false`:
1. Unmemoized `run` produces `(true, .nRoot false true)`.
2. Context-flushing `memoRunFlushM` (our sharp repair) also produces `(true, .nRoot false true)`.
3. Context-blind `BP`-keyed `memoRunM` hits the stale cached exploratory build of `.ambig` after
   `.mutator` flips the context, producing
   `(true, .nRoot false false) ≠ (true, .nRoot false true)`. -/
theorem global_bp_cache_diverges_across_mutation :
    run cacheCexSPPF cacheCexSpec cacheCexEnum false = some (true, .nRoot false true) ∧
    (∃ visited, (memoRunFlushM cacheCexSPPF cacheCexSpec cacheCexEnum false).ret.1 =
      some (true, .nRoot false true, visited)) ∧
    (∃ visited, (memoRunM cacheCexSPPF cacheCexSpec cacheCexEnum false).ret.1 =
      some (true, .nRoot false false, visited)) ∧
    (CacheCexNode.nRoot false false ≠ CacheCexNode.nRoot false true) := by
  have hflush : ∃ visited, (memoRunFlushM cacheCexSPPF cacheCexSpec cacheCexEnum false).ret.1 =
      some (true, .nRoot false true, visited) := by
    obtain ⟨cOut, node, visited, hret, hrun⟩ :=
      memoRunFlushM_sound cacheCexSPPF_wellFormed.1 cacheCexSPPF_wellFormed.2.2
        cacheCexSpec_wellBehaved cacheCexSpec_separates cacheCexEnum_valid false
    rw [cacheCex_run_exact] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
    exact ⟨visited, hret⟩
  refine ⟨cacheCex_run_exact, hflush, ?_, by decide⟩
  have hsize : cacheCexSPPF.size = 8 := by
    rw [SPPF.size_eq_card]
    decide
  let c0 : MemoCache CacheCexBP CacheCexNode := MemoCache.empty
  let c1 := c0.insert .leafL .nL
  let c2 := c1.insert .leafR .nR
  let c3 := c2.insert .ambig .nAmbigL
  let c4 := c3.insert .leafMid .nMid
  -- Step 1: explore `leafL` and `leafR` at fuel 5 under `false`.
  have hexL : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5 .leafL c0).ret =
      (some .nL, c1) := by
    have hs := solveCandidatesMemoM_singleton (cacheCexSpec.choose false)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 4) [] c0
    have hch := buildExploreChildrenM_nil
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 4) c0
    have hm := memoExploreFuelM_succ_none_some (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (c := false) (f := 4) (h := .leafL) (cache := c0)
      (MemoCache.lookup_empty CacheCexBP.leafL)
      (by rw [cacheCexEnum, hs])
      (by rw [cacheCexEnum, hs]; exact congrArg (fun x => x.ret.1) hch)
    dsimp only at hm
    rw [hm, cacheCexEnum, hs, hch]
    rfl
  have hc1R : c1.lookup .leafR = none := by
    rw [MemoCache.lookup_insert_of_ne _ _ (by decide), MemoCache.lookup_empty]
  have hexR : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5 .leafR c1).ret =
      (some .nR, c2) := by
    have hs := solveCandidatesMemoM_singleton (cacheCexSpec.choose false)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 4) [] c1
    have hch := buildExploreChildrenM_nil
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 4) c1
    have hm := memoExploreFuelM_succ_none_some (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (c := false) (f := 4) (h := .leafR) (cache := c1) hc1R
      (by rw [cacheCexEnum, hs])
      (by rw [cacheCexEnum, hs]; exact congrArg (fun x => x.ret.1) hch)
    dsimp only at hm
    rw [hm, cacheCexEnum, hs, hch]
    rfl
  -- Step 2: explore `ambig` at fuel 6 under `false` -> caches `ambig ↦ .nAmbigL` in `c3`.
  have hc2L : c2.lookup .leafL = some .nL := by
    rw [MemoCache.lookup_insert_of_ne _ _ (by decide), MemoCache.lookup_insert_self]
  have hexL_hit : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5 .leafL c2).ret =
      (some .nL, c2) := by
    rw [memoExploreFuelM_succ_hit hc2L]
  have hsAmbig : (solveCandidatesMemoM (cacheCexSpec.choose false)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5)
      (cacheCexEnum .ambig) c0).ret = (some [.leafL], c2) := by
    have h1 : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5 .leafL c0).ret.1 =
        some .nL := congrArg Prod.fst hexL
    have h1c : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5 .leafL c0).ret.2 =
        c1 := congrArg Prod.snd hexL
    have h2 : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5 .leafR
        (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5 .leafL c0).ret.2).ret.1 =
        some .nR := by rw [h1c]; exact congrArg Prod.fst hexR
    have hp := solveCandidatesMemoM_pair_head (cacheCexSpec.choose false)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5)
      (t₁ := []) (t₂ := []) h1 h2 (by decide)
    rw [cacheCexEnum, hp, h1c, congrArg Prod.snd hexR]
    simp [cacheCexSpec, cacheCexKey]
  have hchAmbig : (buildExploreChildrenM
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5) [.leafL] c2).ret =
      (some [.nL], c2) := by
    have h1 : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5 .leafL c2).ret.1 =
        some .nL := congrArg Prod.fst hexL_hit
    have h1c : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5 .leafL c2).ret.2 =
        c2 := congrArg Prod.snd hexL_hit
    have hnil := buildExploreChildrenM_nil
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5) c2
    have hcons := buildExploreChildrenM_cons_some h1 (by rw [h1c, hnil])
    rw [hcons, h1c, hnil]
  have hexAmbig : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 6 .ambig c0).ret =
      (some .nAmbigL, c3) := by
    have hm := memoExploreFuelM_succ_none_some (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (c := false) (f := 5) (h := .ambig) (cache := c0)
      (MemoCache.lookup_empty CacheCexBP.ambig)
      (congrArg Prod.fst hsAmbig)
      (by rw [congrArg Prod.snd hsAmbig]; exact congrArg Prod.fst hchAmbig)
    dsimp only at hm
    rw [hm, congrArg Prod.snd hsAmbig, congrArg Prod.snd hchAmbig]
    rfl
  -- Step 3: explore `leafMid` at fuel 6 under `false` -> caches `leafMid ↦ .nMid` in `c4`.
  have hc3Mid : c3.lookup .leafMid = none := by
    rw [MemoCache.lookup_insert_of_ne _ _ (by decide),
      MemoCache.lookup_insert_of_ne _ _ (by decide),
      MemoCache.lookup_insert_of_ne _ _ (by decide), MemoCache.lookup_empty]
  have hexMid : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 6 .leafMid c3).ret =
      (some .nMid, c4) := by
    have hs := solveCandidatesMemoM_singleton (cacheCexSpec.choose false)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5) [] c3
    have hch := buildExploreChildrenM_nil
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 5) c3
    have hm := memoExploreFuelM_succ_none_some (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (c := false) (f := 5) (h := .leafMid) (cache := c3) hc3Mid
      (by rw [cacheCexEnum, hs])
      (by rw [cacheCexEnum, hs]; exact congrArg (fun x => x.ret.1) hch)
    dsimp only at hm
    rw [hm, cacheCexEnum, hs, hch]
    rfl
  -- Step 4: definitive build of `check` at fuel 7 under `false` yields `(false, .nCheckMid)`.
  have hsCheck : (solveCandidatesMemoM (cacheCexSpec.choose false)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 6)
      (cacheCexEnum .check) c0).ret = (some [.leafMid], c4) := by
    have h1 : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 6 .ambig c0).ret.1 =
        some .nAmbigL := congrArg Prod.fst hexAmbig
    have h1c : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 6 .ambig c0).ret.2 =
        c3 := congrArg Prod.snd hexAmbig
    have h2 : (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 6 .leafMid
        (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 6 .ambig c0).ret.2).ret.1 =
        some .nMid := by rw [h1c]; exact congrArg Prod.fst hexMid
    have hp := solveCandidatesMemoM_pair_head (cacheCexSpec.choose false)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 6)
      (t₁ := []) (t₂ := []) h1 h2 (by decide)
    rw [cacheCexEnum, hp, h1c, congrArg Prod.snd hexMid]
    simp [cacheCexSpec, cacheCexKey]
  have hdefMid : ∀ c : Bool,
      (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 6 .leafMid c c4).ret =
        (some (c, .nMid, [.leafMid]), c4) := fun c => by
    have hs := solveCandidatesMemoM_singleton (cacheCexSpec.choose c)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum c 5) [] c4
    have hch := buildDefChildrenMemoM_nil
      (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 5) c c4
    have hm := memoBuildDefFuelM_succ_some (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (f := 5) (h := .leafMid) (c := c) (cache := c4)
      (by rw [cacheCexEnum, hs])
      (by rw [cacheCexEnum, hs]; exact congrArg (fun x => x.ret.1) hch)
    dsimp only at hm
    rw [hm, cacheCexEnum, hs, hch]
    rfl
  have hdefCheck :
      (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 7 .check false c0).ret =
        (some (false, .nCheckMid, [.check, .leafMid]), c4) := by
    have h1 := congrArg Prod.fst (hdefMid false)
    have h1c := congrArg Prod.snd (hdefMid false)
    have hnil := buildDefChildrenMemoM_nil
      (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 6) false c4
    have hcons := buildDefChildrenMemoM_cons_some h1 (by rw [h1c, hnil])
    have hm := memoBuildDefFuelM_succ_some (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (f := 6) (h := .check) (c := false) (cache := c0)
      (congrArg Prod.fst hsCheck)
      (by rw [congrArg Prod.snd hsCheck, hcons])
    dsimp only at hm
    rw [hm, congrArg Prod.snd hsCheck, hcons, h1c, hnil]
    rfl
  -- Step 5: definitive build of `mutator` at fuel 7 flips context `false -> true`, keeping `c4`.
  have hdefMut :
      (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 7 .mutator false c4).ret =
        (some (true, .nMut, [.mutator]), c4) := by
    have hs := solveCandidatesMemoM_singleton (cacheCexSpec.choose false)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 6) [] c4
    have hch := buildDefChildrenMemoM_nil
      (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 6) false c4
    have hm := memoBuildDefFuelM_succ_some (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (f := 6) (h := .mutator) (c := false) (cache := c4)
      (by rw [cacheCexEnum, hs])
      (by rw [cacheCexEnum, hs]; exact congrArg (fun x => x.ret.1) hch)
    dsimp only at hm
    rw [hm, cacheCexEnum, hs, hch]
    rfl
  -- Step 6: definitive build of `use` at fuel 7 under `true` hits stale `c4` -> `.nUseMid`!
  have hc4Ambig : c4.lookup .ambig = some .nAmbigL := by
    rw [MemoCache.lookup_insert_of_ne _ _ (by decide), MemoCache.lookup_insert_self]
  have hc4Mid : c4.lookup .leafMid = some .nMid := MemoCache.lookup_insert_self _ _ _
  have hsUse : (solveCandidatesMemoM (cacheCexSpec.choose true)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum true 6)
      (cacheCexEnum .use) c4).ret = (some [.leafMid], c4) := by
    have h1 := memoExploreFuelM_succ_hit (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (c := true) (f := 5) hc4Ambig
    have h2 := memoExploreFuelM_succ_hit (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (c := true) (f := 5) hc4Mid
    have hp := solveCandidatesMemoM_pair_head (cacheCexSpec.choose true)
      (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum true 6)
      (t₁ := []) (t₂ := []) (by rw [h1]) (by rw [h1, h2]) (by decide)
    rw [cacheCexEnum, hp, h1, h2]
    simp [cacheCexSpec, cacheCexKey]
  have hdefUse : (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 7 .use true c4).ret =
      (some (true, .nUseMid, [.use, .leafMid]), c4) := by
    have h1 := congrArg Prod.fst (hdefMid true)
    have h1c := congrArg Prod.snd (hdefMid true)
    have hnil := buildDefChildrenMemoM_nil
      (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 6) true c4
    have hcons := buildDefChildrenMemoM_cons_some h1 (by rw [h1c, hnil])
    have hm := memoBuildDefFuelM_succ_some (B := cacheCexSPPF) (S := cacheCexSpec)
      (enum := cacheCexEnum) (f := 6) (h := .use) (c := true) (cache := c4)
      (congrArg Prod.fst hsUse)
      (by rw [congrArg Prod.snd hsUse, hcons])
    dsimp only at hm
    rw [hm, congrArg Prod.snd hsUse, hcons, h1c, hnil]
    rfl
  -- Step 7: combine the three children of `root` at fuel `8 = cacheCexSPPF.size`.
  have hdefChildrenRoot :
      (buildDefChildrenMemoM (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 7)
        [.check, .mutator, .use] false c0).ret =
        (some (true, [.nCheckMid, .nMut, .nUseMid],
          [.check, .leafMid, .mutator, .use, .leafMid]), c4) := by
    have hnil := buildDefChildrenMemoM_nil
      (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 7) true c4
    have hc3 := buildDefChildrenMemoM_cons_some (congrArg Prod.fst hdefUse)
      (by rw [congrArg Prod.snd hdefUse, hnil])
    have hc2 := buildDefChildrenMemoM_cons_some (congrArg Prod.fst hdefMut)
      (by rw [congrArg Prod.snd hdefMut, hc3])
    have hc1 := buildDefChildrenMemoM_cons_some (congrArg Prod.fst hdefCheck)
      (by rw [congrArg Prod.snd hdefCheck, hc2])
    rw [hc1, congrArg Prod.snd hdefCheck, hc2, congrArg Prod.snd hdefMut, hc3,
      congrArg Prod.snd hdefUse, hnil]
    rfl
  refine ⟨[.root, .check, .leafMid, .mutator, .use, .leafMid], ?_⟩
  rw [memoRunM_eq, hsize]
  change (memoBuildDefFuelM cacheCexSPPF cacheCexSpec cacheCexEnum 8 .root false c0).ret.1 = _
  have hsRoot := solveCandidatesMemoM_singleton (cacheCexSpec.choose false)
    (memoExploreFuelM cacheCexSPPF cacheCexSpec cacheCexEnum false 7) [.check, .mutator, .use] c0
  have hm := memoBuildDefFuelM_succ_some (B := cacheCexSPPF) (S := cacheCexSpec)
    (enum := cacheCexEnum) (f := 7) (h := .root) (c := false) (cache := c0)
    (by rw [cacheCexEnum, hsRoot])
    (by rw [cacheCexEnum, hsRoot]; exact congrArg Prod.fst hdefChildrenRoot)
  dsimp only at hm
  rw [hm]
  rfl

end Papers.arxiv_2607_07728
