module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Min-Weight `(2ℓ + 1)`-Clique to Layered `(2ℓ + 1)`-Cycle Reduction (Appendix B, Theorem 15)

This module formalizes the first half of Appendix B (`main.tex:1347-1373`):

- `WeightedCompleteGraph` and `minWeightKClique`: the Minimum Weight `k`-Clique problem on an
  `n`-node symmetric integer-weighted graph (`main.tex:1349-1359`).
- `LayeredCircleGraph` and `minWeightLayeredCycle`: the Minimum Weight `k`-Cycle problem on a
  directed weighted `k`-circle layered graph (`main.tex:1361-1363, 1381-1385`).
- `cliqueToLayeredCycle`: the Lincoln–Vassilevska Williams–Williams (`[lincolnwilliams2]`)
  sliding-window reduction mapping an `n`-node graph `G` to a `(2ℓ + 1)`-circle layered graph on
  `N = (2ℓ + 1) * n ^ ℓ` vertices and `M = (2ℓ + 1) * n * (n - 1) ^ ℓ = Θ_ℓ(N ^ (1 + 1 / ℓ))`
  edges with exact 1-to-1 preservation of the minimum weight.
- `thm_minweightkcyclehard`: the unconditional fine-grained runtime transfer proving that any
  `O(M * N ^ (1 - ε) + N ^ 2)` algorithm for Minimum Weight `(2ℓ + 1)`-Cycle yields an
  `O_ℓ(n ^ (2ℓ + 1 - δ))` algorithm (`δ = min (ℓ * ε) 1 > 0`) for Minimum Weight `(2ℓ + 1)`-Clique
  (`thm:minweightkcyclehard`, `main.tex:1365-1372`).

## Main definitions

- `WeightedCompleteGraph`, `cliqueWeight`, `minWeightKClique`.
- `LayeredCircleGraph`, `IsLayeredCycle`, `layeredCycleWeight`, `minWeightLayeredCycle`.
- `finToTuple`, `tupleToFin`, `cliqueToLayeredCycle`, `cliqueToLayeredCycleBuildCost`.

## Main results

- `cliqueToLayeredCycle_minWeight`, `cliqueToLayeredCycle_numVertices`,
  `cliqueToLayeredCycle_numEdges`, `cliqueToLayeredCycle_weightBound`.
- `thm_minweightkcyclehard`.
-/

public section

namespace Papers.arxiv_2203_14310

section BaseNEncoding

/-- Computable base-`n` decoding of an index `idx : Fin (n ^ ℓ)` into an `ℓ`-tuple of vertices in
`Fin n`. -/
@[expose] def finToTuple : (ℓ n : ℕ) → Fin (n ^ ℓ) → Fin ℓ → Fin n
  | 0, _, _, r => Fin.elim0 r
  | ℓ + 1, n, idx, r =>
    if hn : n = 0 then
      absurd (by subst hn; simpa using idx.2 : idx.1 < 0) (Nat.not_lt_zero _)
    else
      Fin.cases
        ⟨idx.1 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
        (fun r' => finToTuple ℓ n
          ⟨idx.1 / n, by
            have hlt : idx.1 < n ^ ℓ * n := by rw [← pow_succ]; exact idx.2
            exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩ r')
        r

/-- Computable base-`n` encoding of an `ℓ`-tuple `x : Fin ℓ → Fin n` into `Fin (n ^ ℓ)`. -/
@[expose] def tupleToFin : (ℓ n : ℕ) → (Fin ℓ → Fin n) → Fin (n ^ ℓ)
  | 0, _, _ => ⟨0, by simp⟩
  | ℓ + 1, n, x =>
    let tail := tupleToFin ℓ n (fun r => x r.succ)
    ⟨(x 0).1 + n * tail.1, by
      have h1 : (x 0).1 + n * tail.1 < n + n * tail.1 := Nat.add_lt_add_right (x 0).2 _
      have h2 : n + n * tail.1 = (tail.1 + 1) * n := by ring
      have h3 : (tail.1 + 1) * n ≤ n ^ ℓ * n := Nat.mul_le_mul_right n tail.2
      rw [pow_succ]; omega⟩

theorem finToTuple_tupleToFin (ℓ n : ℕ) (x : Fin ℓ → Fin n) :
    finToTuple ℓ n (tupleToFin ℓ n x) = x := by
  induction ℓ with
  | zero => funext r; exact Fin.elim0 r
  | succ ℓ ih =>
    have hn : n ≠ 0 := by intro h0; subst h0; exact Fin.elim0 (x 0)
    funext r
    simp only [finToTuple, tupleToFin, hn, ↓reduceDIte]
    refine Fin.cases ?_ (fun r' => ?_) r
    · simp only [Fin.cases_zero]
      apply Fin.ext
      dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).2]
    · simp only [Fin.cases_succ]
      have hdiv : ((x 0).1 + n * (tupleToFin ℓ n fun r => x r.succ).1) / n =
          (tupleToFin ℓ n fun r => x r.succ).1 := by
        rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hn),
          Nat.div_eq_of_lt (x 0).2, Nat.zero_add]
      have hfin :
          (⟨((x 0).1 + n * (tupleToFin ℓ n fun r => x r.succ).1) / n, by
            have hlt : (x 0).1 + n * (tupleToFin ℓ n fun r => x r.succ).1 < n ^ (ℓ + 1) :=
              (tupleToFin (ℓ + 1) n x).2
            rw [pow_succ'] at hlt
            exact Nat.div_lt_of_lt_mul hlt⟩ : Fin (n ^ ℓ)) =
          tupleToFin ℓ n (fun r => x r.succ) := Fin.ext hdiv
      rw [hfin, ih (fun r => x r.succ)]

theorem tupleToFin_finToTuple (ℓ n : ℕ) (idx : Fin (n ^ ℓ)) :
    tupleToFin ℓ n (finToTuple ℓ n idx) = idx := by
  induction ℓ with
  | zero =>
    apply Fin.ext
    have hlt : idx.1 < 1 := by simpa using idx.2
    simp only [tupleToFin]; omega
  | succ ℓ ih =>
    by_cases hn : n = 0
    · exfalso; subst hn; exact Nat.not_lt_zero idx.1 (by simpa using idx.2)
    · apply Fin.ext
      simp only [tupleToFin, finToTuple, hn, ↓reduceDIte, Fin.cases_zero, Fin.cases_succ]
      have hih := congrArg Fin.val (ih ⟨idx.1 / n, by
        have hlt : idx.1 < n ^ ℓ * n := by rw [← pow_succ]; exact idx.2
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩)
      dsimp only [finToTuple] at hih ⊢
      rw [hih, Nat.mod_add_div]

theorem tupleToFin_injective (ℓ n : ℕ) : Function.Injective (tupleToFin ℓ n) :=
  Function.LeftInverse.injective (finToTuple_tupleToFin ℓ n)

theorem finToTuple_injective (ℓ n : ℕ) : Function.Injective (finToTuple ℓ n) :=
  Function.LeftInverse.injective (tupleToFin_finToTuple ℓ n)

end BaseNEncoding

section CliqueAndCycleDefs

/-- A symmetric edge-weighted complete graph on `Fin n` (`main.tex:1349-1359`). -/
@[ext]
structure WeightedCompleteGraph (n : ℕ) where
  /-- Edge weight function `w(u, v)`. -/
  w : Fin n → Fin n → ℕ
  /-- Symmetry of edge weights: `w(u, v) = w(v, u)`. -/
  symm : ∀ u v : Fin n, w u v = w v u

/-- All off-diagonal edge weights of `G` lie in `[1, W]`. -/
@[expose] def WeightedCompleteGraph.weightBound {n : ℕ} (G : WeightedCompleteGraph n)
    (W : ℕ) : Prop :=
  ∀ u v : Fin n, u ≠ v → 1 ≤ G.w u v ∧ G.w u v ≤ W

/-- Total edge weight of a `k`-tuple of vertices `v : Fin k → Fin n` in `G`. -/
@[expose] def cliqueWeight {k n : ℕ} (G : WeightedCompleteGraph n) (v : Fin k → Fin n) : ℕ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), G.w (v i) (v j)

/-- Set of all injective `k`-tuples (`k`-cliques) in `Fin n`. -/
@[expose] def validKCliques (k n : ℕ) : Finset (Fin k → Fin n) :=
  Finset.univ.filter (fun v : Fin k → Fin n => Function.Injective v)

/-- Minimum total edge weight of a `k`-clique in `G`, or `none` if `n < k`
(`main.tex:1349-1350`). -/
@[expose] def minWeightKClique (k : ℕ) {n : ℕ} (G : WeightedCompleteGraph n) : Option ℕ :=
  if h : (validKCliques k n).Nonempty then
    some ((validKCliques k n).inf' h (cliqueWeight G))
  else
    none

theorem validKCliques_nonempty_iff (k n : ℕ) :
    (validKCliques k n).Nonempty ↔ k ≤ n := by
  constructor
  · rintro ⟨v, hv⟩
    rw [validKCliques, Finset.mem_filter] at hv
    have := Fintype.card_le_of_injective v hv.2
    simpa using this
  · intro hkn
    refine ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hkn⟩, ?_⟩
    rw [validKCliques, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩

theorem minWeightKClique_eq_none_iff (k : ℕ) {n : ℕ} (G : WeightedCompleteGraph n) :
    minWeightKClique k G = none ↔ n < k := by
  unfold minWeightKClique
  split_ifs with h
  · simp only [false_iff, not_lt]
    exact (validKCliques_nonempty_iff k n).mp h
  · simp only [true_iff]
    have := mt (validKCliques_nonempty_iff k n).mpr h
    omega

theorem minWeightKClique_le_of_injective {k n : ℕ} (G : WeightedCompleteGraph n)
    {v : Fin k → Fin n} (hv : Function.Injective v) :
    ∃ val, minWeightKClique k G = some val ∧ val ≤ cliqueWeight G v := by
  have hmem : v ∈ validKCliques k n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hne : (validKCliques k n).Nonempty := ⟨v, hmem⟩
  refine ⟨(validKCliques k n).inf' hne (cliqueWeight G), ?_, Finset.inf'_le _ hmem⟩
  simp [minWeightKClique, hne]

theorem exists_clique_of_minWeightKClique_eq_some {k n : ℕ} {G : WeightedCompleteGraph n}
    {val : ℕ} (h : minWeightKClique k G = some val) :
    ∃ v : Fin k → Fin n, Function.Injective v ∧ cliqueWeight G v = val := by
  unfold minWeightKClique at h
  split_ifs at h with hne
  injection h with hval
  obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hne (cliqueWeight G)
  rw [validKCliques, Finset.mem_filter] at hv
  exact ⟨v, hv.2, hmin.symm.trans hval⟩

/-- A directed weighted `k`-circle layered graph (`main.tex:1381-1385`) with `k` parts each having
`n₀` nodes; edges from part `p` go exclusively to part `(p + 1) % k`. -/
@[ext]
structure LayeredCircleGraph (k n₀ : ℕ) where
  /-- `edge p u v = some w` iff there is a directed edge of weight `w` from node `u` in part `p`
  to node `v` in part `(p + 1) % k`. -/
  edge : Fin k → Fin n₀ → Fin n₀ → Option ℕ

/-- Total number of vertices `k * n₀` of a `k`-circle layered graph. -/
@[expose] def LayeredCircleGraph.numVertices {k n₀ : ℕ} (_H : LayeredCircleGraph k n₀) : ℕ :=
  k * n₀

/-- Finite set of all directed edges `(p, u, v)` present in `H`. -/
@[expose] def LayeredCircleGraph.edgeSet {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) :
    Finset (Fin k × Fin n₀ × Fin n₀) :=
  Finset.univ.filter (fun e => (H.edge e.1 e.2.1 e.2.2).isSome)

/-- Membership characterization of `LayeredCircleGraph.edgeSet`. -/
theorem LayeredCircleGraph.mem_edgeSet_iff {k n₀ : ℕ} (H : LayeredCircleGraph k n₀)
    (e : Fin k × Fin n₀ × Fin n₀) :
    e ∈ H.edgeSet ↔ (H.edge e.1 e.2.1 e.2.2).isSome = true := by
  simp [LayeredCircleGraph.edgeSet]

/-- Total number of directed edges of `H`. -/
@[expose] def LayeredCircleGraph.numEdges {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) : ℕ :=
  H.edgeSet.card

/-- Express `H.numEdges` as `H.edgeSet.card`. -/
theorem LayeredCircleGraph.numEdges_eq_card {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) :
    H.numEdges = H.edgeSet.card := rfl

/-- All edge weights of `H` are at most `W`. -/
@[expose] def LayeredCircleGraph.edgeWeightBound {k n₀ : ℕ} (H : LayeredCircleGraph k n₀)
    (W : ℕ) : Prop :=
  ∀ p u v w, H.edge p u v = some w → w ≤ W

/-- Next layer index `(p + 1) % k` in `Fin k`. -/
@[expose] def nextLayer {k : ℕ} (p : Fin k) : Fin k :=
  ⟨(p.1 + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 p))⟩

/-- Coordinate value of `nextLayer p`. -/
theorem nextLayer_val {k : ℕ} (p : Fin k) : (nextLayer p).1 = (p.1 + 1) % k := rfl

/-- `c : Fin k → Fin n₀` forms a `k`-cycle in the `k`-circle layered graph `H`. -/
@[expose] def IsLayeredCycle {k n₀ : ℕ} (H : LayeredCircleGraph k n₀)
    (c : Fin k → Fin n₀) : Prop :=
  ∀ p : Fin k, (H.edge p (c p) (c (nextLayer p))).isSome = true

instance instDecidableIsLayeredCycle {k n₀ : ℕ} (H : LayeredCircleGraph k n₀)
    (c : Fin k → Fin n₀) : Decidable (IsLayeredCycle H c) :=
  inferInstanceAs (Decidable (∀ p : Fin k, (H.edge p (c p) (c (nextLayer p))).isSome = true))

/-- Total weight of a `k`-cycle `c` in `H`. -/
@[expose] def layeredCycleWeight {k n₀ : ℕ} (H : LayeredCircleGraph k n₀)
    (c : Fin k → Fin n₀) : ℕ :=
  ∑ p : Fin k, (H.edge p (c p) (c (nextLayer p))).getD 0

/-- Express `layeredCycleWeight H c` as the sum of edge weights along the cycle. -/
theorem layeredCycleWeight_eq_sum {k n₀ : ℕ} (H : LayeredCircleGraph k n₀)
    (c : Fin k → Fin n₀) :
    layeredCycleWeight H c = ∑ p : Fin k, (H.edge p (c p) (c (nextLayer p))).getD 0 := rfl

/-- Set of all valid `k`-cycles in `H`. -/
@[expose] def validLayeredCycles {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) :
    Finset (Fin k → Fin n₀) :=
  Finset.univ.filter (fun c => IsLayeredCycle H c)

/-- Minimum total weight of a `k`-cycle in `H`, or `none` if no `k`-cycle exists
(`main.tex:1361-1363`). -/
@[expose] def minWeightLayeredCycle {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) : Option ℕ :=
  if h : (validLayeredCycles H).Nonempty then
    some ((validLayeredCycles H).inf' h (layeredCycleWeight H))
  else
    none

theorem minWeightLayeredCycle_eq_none_iff {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) :
    minWeightLayeredCycle H = none ↔ ∀ c : Fin k → Fin n₀, ¬ IsLayeredCycle H c := by
  unfold minWeightLayeredCycle
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨c, hc⟩ := h
    rw [validLayeredCycles, Finset.mem_filter] at hc
    exact ⟨c, hc.2⟩
  · simp only [true_iff]
    intro c hc
    exact h ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩

theorem minWeightLayeredCycle_le_of_cycle {k n₀ : ℕ} (H : LayeredCircleGraph k n₀)
    {c : Fin k → Fin n₀} (hc : IsLayeredCycle H c) :
    ∃ val, minWeightLayeredCycle H = some val ∧ val ≤ layeredCycleWeight H c := by
  have hmem : c ∈ validLayeredCycles H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have hne : (validLayeredCycles H).Nonempty := ⟨c, hmem⟩
  refine ⟨(validLayeredCycles H).inf' hne (layeredCycleWeight H), ?_, Finset.inf'_le _ hmem⟩
  simp [minWeightLayeredCycle, hne]

theorem exists_cycle_of_minWeightLayeredCycle_eq_some {k n₀ : ℕ} {H : LayeredCircleGraph k n₀}
    {val : ℕ} (h : minWeightLayeredCycle H = some val) :
    ∃ c : Fin k → Fin n₀, IsLayeredCycle H c ∧ layeredCycleWeight H c = val := by
  unfold minWeightLayeredCycle at h
  split_ifs at h with hne
  injection h with hval
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hne (layeredCycleWeight H)
  rw [validLayeredCycles, Finset.mem_filter] at hc
  exact ⟨c, hc.2, hmin.symm.trans hval⟩

end CliqueAndCycleDefs

section CliqueToLayeredCycleReduction

/-- Compatibility predicate for an edge from `ℓ`-tuple `x` to `ℓ`-tuple `y` in the
Lincoln–Vassilevska Williams–Williams sliding-window graph (`main.tex:1365-1372`): `y` shifts `x`
left by one coordinate and `x 0` is distinct from all coordinates of `y`. -/
@[expose] def SlidingWindowEdge {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (x y : Fin ℓ → Fin n) : Prop :=
  (∀ r : Fin ℓ, (hr : r.1 + 1 < ℓ) → y r = x ⟨r.1 + 1, hr⟩) ∧
  (∀ r : Fin ℓ, x ⟨0, hℓ⟩ ≠ y r)

instance instDecidableSlidingWindowEdge {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (x y : Fin ℓ → Fin n) :
    Decidable (SlidingWindowEdge hℓ x y) := by
  unfold SlidingWindowEdge
  infer_instance

/-- The Lincoln–Vassilevska Williams–Williams sliding-window reduction from Minimum Weight
`(2ℓ + 1)`-Clique on `n` vertices to Minimum Weight `(2ℓ + 1)`-Cycle on a `(2ℓ + 1)`-circle
layered graph with `n ^ ℓ` vertices per layer (`main.tex:1365-1372`). -/
@[expose] def cliqueToLayeredCycle (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ}
    (G : WeightedCompleteGraph n) : LayeredCircleGraph (2 * ℓ + 1) (n ^ ℓ) where
  edge _ u v :=
    let x := finToTuple ℓ n u
    let y := finToTuple ℓ n v
    if SlidingWindowEdge hℓ x y then
      some (∑ r : Fin ℓ, G.w (x ⟨0, hℓ⟩) (y r))
    else
      none

/-- Explicit step count to construct `cliqueToLayeredCycle ℓ hℓ G`: iterating over all
`(2ℓ + 1) * n ^ (ℓ + 1)` candidate sliding-window edges and summing `ℓ` weights each. -/
@[expose] def cliqueToLayeredCycleBuildCost (ℓ n : ℕ) : ℕ :=
  (2 * ℓ + 1) * (ℓ + 1) * n ^ (ℓ + 1)

/-- Formula for `cliqueToLayeredCycleBuildCost`. -/
theorem cliqueToLayeredCycleBuildCost_eq (ℓ n : ℕ) :
    cliqueToLayeredCycleBuildCost ℓ n = (2 * ℓ + 1) * (ℓ + 1) * n ^ (ℓ + 1) := rfl

theorem cliqueToLayeredCycle_numVertices (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ}
    (G : WeightedCompleteGraph n) :
    (cliqueToLayeredCycle ℓ hℓ G).numVertices = (2 * ℓ + 1) * n ^ ℓ := rfl

theorem cliqueToLayeredCycle_weightBound {ℓ n W : ℕ} (hℓ : 1 ≤ ℓ)
    {G : WeightedCompleteGraph n} (hW : G.weightBound W) :
    (∀ p u v w, (cliqueToLayeredCycle ℓ hℓ G).edge p u v = some w → ℓ ≤ w ∧ w ≤ ℓ * W) ∧
    (cliqueToLayeredCycle ℓ hℓ G).edgeWeightBound (ℓ * W) := by
  have hboth : ∀ p u v w, (cliqueToLayeredCycle ℓ hℓ G).edge p u v = some w →
      ℓ ≤ w ∧ w ≤ ℓ * W := by
    intro p u v w hedge
    simp only [cliqueToLayeredCycle] at hedge
    split_ifs at hedge with hsw
    injection hedge with hw; subst hw
    constructor
    · calc ℓ = ∑ _r : Fin ℓ, (1 : ℕ) := by simp
        _ ≤ ∑ r : Fin ℓ, G.w (finToTuple ℓ n u ⟨0, hℓ⟩) (finToTuple ℓ n v r) :=
          Finset.sum_le_sum fun r _ => (hW _ _ (hsw.2 r)).1
    · calc ∑ r : Fin ℓ, G.w (finToTuple ℓ n u ⟨0, hℓ⟩) (finToTuple ℓ n v r)
          ≤ ∑ _r : Fin ℓ, W := Finset.sum_le_sum fun r _ => (hW _ _ (hsw.2 r)).2
        _ = ℓ * W := by simp
  exact ⟨hboth, fun p u v w hw => (hboth p u v w hw).2⟩

/-- Exact edge count of `cliqueToLayeredCycle ℓ hℓ G`: `(2ℓ + 1) * n * (n - 1) ^ ℓ`. -/
theorem cliqueToLayeredCycle_numEdges (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ}
    (G : WeightedCompleteGraph n) :
    (cliqueToLayeredCycle ℓ hℓ G).numEdges = (2 * ℓ + 1) * n * (n - 1) ^ ℓ := by
  by_cases hn : n = 0
  · subst hn
    have h0 : (0 : ℕ) ^ ℓ = 0 := zero_pow (by omega)
    have hempty : (cliqueToLayeredCycle ℓ hℓ G).edgeSet = ∅ := by
      ext ⟨p, u, v⟩
      exact Fin.elim0 (h0 ▸ u)
    simp [LayeredCircleGraph.numEdges, hempty]
  · -- Bijection with `Fin (2ℓ + 1) × Σ x0 : Fin n, (Fin ℓ → {z : Fin n // z ≠ x0})`.
    let Dom := Fin (2 * ℓ + 1) × (x0 : Fin n) × (Fin ℓ → {z : Fin n // z ≠ x0})
    let fwd : Dom → Fin (2 * ℓ + 1) × Fin (n ^ ℓ) × Fin (n ^ ℓ) := fun ⟨p, x0, y⟩ =>
      let y' : Fin ℓ → Fin n := fun r => (y r).1
      let x : Fin ℓ → Fin n := fun r =>
        if r.1 = 0 then x0 else y' ⟨r.1 - 1, by omega⟩
      (p, tupleToFin ℓ n x, tupleToFin ℓ n y')
    have hfwd_mem : ∀ d : Dom, fwd d ∈ (cliqueToLayeredCycle ℓ hℓ G).edgeSet := by
      rintro ⟨p, x0, y⟩
      rw [LayeredCircleGraph.edgeSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [fwd]
      simp only [cliqueToLayeredCycle, finToTuple_tupleToFin]
      have hsw : SlidingWindowEdge hℓ
          (fun r : Fin ℓ => if r.1 = 0 then x0 else (y ⟨r.1 - 1, by omega⟩).1)
          (fun r : Fin ℓ => (y r).1) := by
        refine ⟨fun r hr => ?_, fun r => ?_⟩
        · simp
        · simp [(y r).2.symm]
      simp only [hsw, ↓reduceIte]; rfl
    have hfwd_inj : Function.Injective fwd := by
      rintro ⟨p1, x01, y1⟩ ⟨p2, x02, y2⟩ h
      simp only [fwd, Prod.mk.injEq] at h
      obtain ⟨rfl, hx, hy⟩ := h
      have hy' : (fun r => (y1 r).1) = (fun r => (y2 r).1) := tupleToFin_injective ℓ n hy
      have hx' := tupleToFin_injective ℓ n hx
      have hx0 : x01 = x02 := by
        have := congrFun hx' ⟨0, hℓ⟩
        simpa using this
      subst hx0
      have hy_eq : y1 = y2 := by
        funext r
        exact Subtype.ext (congrFun hy' r)
      subst hy_eq; rfl
    have hfwd_surj : ∀ e ∈ (cliqueToLayeredCycle ℓ hℓ G).edgeSet, ∃ d : Dom, fwd d = e := by
      rintro ⟨p, u, v⟩ he
      rw [LayeredCircleGraph.edgeSet, Finset.mem_filter] at he
      simp only [cliqueToLayeredCycle] at he
      split_ifs at he with hsw
      · let x := finToTuple ℓ n u
        let y := finToTuple ℓ n v
        refine ⟨⟨p, x ⟨0, hℓ⟩, fun r => ⟨y r, (hsw.2 r).symm⟩⟩, ?_⟩
        simp only [fwd, Prod.mk.injEq]
        refine ⟨trivial, ?_, tupleToFin_finToTuple ℓ n v⟩
        have hx_eq : (fun r : Fin ℓ => if r.1 = 0 then x ⟨0, hℓ⟩ else y ⟨r.1 - 1, by omega⟩) =
            x := by
          funext r
          by_cases hr0 : r.1 = 0
          · simp only [hr0, ↓reduceIte]
            congr 1; exact Fin.ext hr0.symm
          · simp only [hr0, ↓reduceIte]
            have hlt : (r.1 - 1) + 1 < ℓ := by omega
            dsimp only [x, y]
            rw [hsw.1 ⟨r.1 - 1, by omega⟩ hlt]
            congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hx_eq]
        exact tupleToFin_finToTuple ℓ n u
      · simp at he
    have hcard_eq : (cliqueToLayeredCycle ℓ hℓ G).edgeSet.card = Fintype.card Dom := by
      symm
      refine Finset.card_bij (fun d _ => fwd d) (fun d _ => hfwd_mem d)
        (fun d1 _ d2 _ h => hfwd_inj h)
        (fun e he => let ⟨d, hd⟩ := hfwd_surj e he; ⟨d, Finset.mem_univ _, hd⟩)
    rw [LayeredCircleGraph.numEdges, hcard_eq]
    have hcard_sub : ∀ x0 : Fin n, Fintype.card {z : Fin n // z ≠ x0} = n - 1 := fun x0 => by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {z : Fin n // z = x0} = 1 := Fintype.card_unique
      omega
    simp only [Dom, Fintype.card_prod, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin,
      hcard_sub, Finset.prod_const, Finset.card_univ, Finset.sum_const, smul_eq_mul]
    ring

theorem cliqueToLayeredCycle_numEdges_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ}
    (G : WeightedCompleteGraph n) :
    (cliqueToLayeredCycle ℓ hℓ G).numEdges ≤ (2 * ℓ + 1) * n ^ (ℓ + 1) := by
  rw [cliqueToLayeredCycle_numEdges]
  have hpow : (n - 1) ^ ℓ ≤ n ^ ℓ := Nat.pow_le_pow_left (Nat.sub_le n 1) ℓ
  calc (2 * ℓ + 1) * n * (n - 1) ^ ℓ
      ≤ (2 * ℓ + 1) * n * n ^ ℓ := Nat.mul_le_mul_left _ hpow
    _ = (2 * ℓ + 1) * n ^ (ℓ + 1) := by rw [pow_succ]; ring

theorem cliqueToLayeredCycle_numEdges_ge (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 2 ≤ n)
    (G : WeightedCompleteGraph n) :
    (2 * ℓ + 1) * n ^ (ℓ + 1) ≤ 2 ^ ℓ * (cliqueToLayeredCycle ℓ hℓ G).numEdges := by
  rw [cliqueToLayeredCycle_numEdges]
  have h1 : n ≤ 2 * (n - 1) := by omega
  have hpow : n ^ ℓ ≤ 2 ^ ℓ * (n - 1) ^ ℓ := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h1 ℓ
  calc (2 * ℓ + 1) * n ^ (ℓ + 1)
      = (2 * ℓ + 1) * n * n ^ ℓ := by rw [pow_succ]; ring
    _ ≤ (2 * ℓ + 1) * n * (2 ^ ℓ * (n - 1) ^ ℓ) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ ℓ * ((2 * ℓ + 1) * n * (n - 1) ^ ℓ) := by ring

/-- Exact combinatorial identity: summing `G.w (v p) (v ((p + 1 + r) % (2ℓ + 1)))` over all
`p : Fin (2ℓ + 1)` and `r : Fin ℓ` equals `cliqueWeight G v` for any symmetric graph `G`. -/
private theorem sum_cyclic_pairs_eq_cliqueWeight {ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (G : WeightedCompleteGraph n) (v : Fin (2 * ℓ + 1) → Fin n) :
    ∑ p : Fin (2 * ℓ + 1), ∑ r : Fin ℓ,
        G.w (v p) (v ⟨(p.1 + 1 + r.1) % (2 * ℓ + 1), Nat.mod_lt _ (by omega)⟩) =
      cliqueWeight G v := by
  have hk_pos : 0 < 2 * ℓ + 1 := by omega
  rw [← Fintype.sum_prod_type']
  have hclique : cliqueWeight G v =
      ∑ q ∈ (Finset.univ : Finset (Fin (2 * ℓ + 1) × Fin (2 * ℓ + 1))).filter (fun q => q.1 < q.2),
        G.w (v q.1) (v q.2) := by
    unfold cliqueWeight
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  rw [hclique]
  refine Finset.sum_nbij'
    (fun pr : Fin (2 * ℓ + 1) × Fin ℓ =>
      let q : Fin (2 * ℓ + 1) := ⟨(pr.1.1 + 1 + pr.2.1) % (2 * ℓ + 1), Nat.mod_lt _ hk_pos⟩
      if pr.1 < q then (pr.1, q) else (q, pr.1))
    (fun ij : Fin (2 * ℓ + 1) × Fin (2 * ℓ + 1) =>
      if hlt : ij.1.1 < ij.2.1 then
        if hd : ij.2.1 - ij.1.1 ≤ ℓ then
          (ij.1, ⟨ij.2.1 - ij.1.1 - 1, by omega⟩)
        else
          (ij.2, ⟨(2 * ℓ + 1) + ij.1.1 - ij.2.1 - 1, by omega⟩)
      else
        (ij.1, ⟨0, hℓ⟩))
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨p, r⟩ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    set q : Fin (2 * ℓ + 1) := ⟨(p.1 + 1 + r.1) % (2 * ℓ + 1), Nat.mod_lt _ hk_pos⟩
    have hne : p ≠ q := by
      intro heq
      have hval : p.1 = (p.1 + 1 + r.1) % (2 * ℓ + 1) := congrArg Fin.val heq
      by_cases hlt : p.1 + 1 + r.1 < 2 * ℓ + 1
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hmod : (p.1 + 1 + r.1) % (2 * ℓ + 1) = p.1 + 1 + r.1 - (2 * ℓ + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval; omega
    dsimp only
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
  · intro ij _
    exact Finset.mem_univ _
  · rintro ⟨p, r⟩ _
    dsimp only
    set q : Fin (2 * ℓ + 1) := ⟨(p.1 + 1 + r.1) % (2 * ℓ + 1), Nat.mod_lt _ hk_pos⟩
    by_cases hlt : p.1 + 1 + r.1 < 2 * ℓ + 1
    · have hq : q.1 = p.1 + 1 + r.1 := Nat.mod_eq_of_lt hlt
      have hpq : p < q := by change p.1 < q.1; omega
      have hpq_val : p.1 < q.1 := by omega
      have hdiff : q.1 - p.1 ≤ ℓ := by omega
      simp only [hpq, hpq_val, ↓reduceIte, ↓reduceDIte, hdiff]
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · have hq : q.1 = p.1 + 1 + r.1 - (2 * ℓ + 1) := by
        change (p.1 + 1 + r.1) % (2 * ℓ + 1) = _
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hpq : ¬ p < q := by change ¬ p.1 < q.1; omega
      have hqp_val : q.1 < p.1 := by omega
      have hdiff : ¬ p.1 - q.1 ≤ ℓ := by omega
      simp only [hpq, hqp_val, ↓reduceIte, ↓reduceDIte, hdiff]
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  · rintro ⟨i, j⟩ hij
    rw [Finset.mem_filter] at hij
    have hij_lt : i.1 < j.1 := hij.2
    dsimp only
    simp only [hij_lt, ↓reduceDIte]
    by_cases hd : j.1 - i.1 ≤ ℓ
    · simp only [hd, ↓reduceDIte]
      have hmod : (i.1 + 1 + (j.1 - i.1 - 1)) % (2 * ℓ + 1) = j.1 := by
        rw [show i.1 + 1 + (j.1 - i.1 - 1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
      have hq : (⟨(i.1 + 1 + (j.1 - i.1 - 1)) % (2 * ℓ + 1), Nat.mod_lt _ hk_pos⟩ :
          Fin (2 * ℓ + 1)) = j := Fin.ext hmod
      simp [hq, hij.2]
    · simp only [hd, ↓reduceDIte]
      have hmod : (j.1 + 1 + ((2 * ℓ + 1) + i.1 - j.1 - 1)) % (2 * ℓ + 1) = i.1 := by
        rw [show j.1 + 1 + ((2 * ℓ + 1) + i.1 - j.1 - 1) = i.1 + (2 * ℓ + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hq : (⟨(j.1 + 1 + ((2 * ℓ + 1) + i.1 - j.1 - 1)) % (2 * ℓ + 1), Nat.mod_lt _ hk_pos⟩ :
          Fin (2 * ℓ + 1)) = i := Fin.ext hmod
      have hnot : ¬ j < i := not_lt.mpr (le_of_lt hij.2)
      simp [hq, hnot]
  · rintro ⟨p, r⟩ _
    dsimp only
    split_ifs
    · rfl
    · exact G.symm _ _

/-- **Exact value preservation of `cliqueToLayeredCycle`**: the minimum weight of a
`(2ℓ + 1)`-cycle in `cliqueToLayeredCycle ℓ hℓ G` equals the minimum weight of a
`(2ℓ + 1)`-clique in `G` (`main.tex:1365-1372`). -/
theorem cliqueToLayeredCycle_minWeight (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ}
    (G : WeightedCompleteGraph n) :
    minWeightLayeredCycle (cliqueToLayeredCycle ℓ hℓ G) =
      minWeightKClique (2 * ℓ + 1) G := by
  set k := 2 * ℓ + 1
  set H := cliqueToLayeredCycle ℓ hℓ G
  -- Forward map: clique `v` → cycle `c` of equal weight.
  have hfwd : ∀ (v : Fin k → Fin n), Function.Injective v →
      ∃ c : Fin k → Fin (n ^ ℓ),
        IsLayeredCycle H c ∧ layeredCycleWeight H c = cliqueWeight G v := by
    intro v hv
    let xOf : Fin k → Fin ℓ → Fin n := fun p r =>
      v ⟨(p.1 + r.1) % k, Nat.mod_lt _ (by omega)⟩
    let c : Fin k → Fin (n ^ ℓ) := fun p => tupleToFin ℓ n (xOf p)
    have hsw : ∀ p : Fin k, SlidingWindowEdge hℓ (xOf p) (xOf (nextLayer p)) := by
      intro p
      refine ⟨fun r hr => ?_, fun r => ?_⟩
      · simp only [xOf, nextLayer]
        congr 1; apply Fin.ext
        dsimp only
        rw [Nat.mod_add_mod, show p.1 + 1 + r.1 = p.1 + (r.1 + 1) by omega]
      · simp only [xOf, nextLayer]
        intro heq
        have hidx := congrArg Fin.val (hv heq)
        dsimp only at hidx
        rw [Nat.add_zero, Nat.mod_eq_of_lt p.2, Nat.mod_add_mod] at hidx
        by_cases hlt : p.1 + 1 + r.1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
        · have hmod : (p.1 + 1 + r.1) % k = p.1 + 1 + r.1 - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hidx; omega
    refine ⟨c, fun p => ?_, ?_⟩
    · simp [H, cliqueToLayeredCycle, c, finToTuple_tupleToFin, hsw p]
    · unfold layeredCycleWeight
      calc ∑ p : Fin k, (H.edge p (c p) (c (nextLayer p))).getD 0
          = ∑ p : Fin k, ∑ r : Fin ℓ,
              G.w (xOf p ⟨0, hℓ⟩) (xOf (nextLayer p) r) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [H, cliqueToLayeredCycle, c, finToTuple_tupleToFin, hsw p]
        _ = ∑ p : Fin k, ∑ r : Fin ℓ,
              G.w (v p) (v ⟨(p.1 + 1 + r.1) % k, Nat.mod_lt _ (by omega)⟩) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
            simp only [xOf, nextLayer, Nat.add_zero, Nat.mod_eq_of_lt p.2]
            congr 2; apply Fin.ext; dsimp only; exact Nat.mod_add_mod _ _ _
        _ = cliqueWeight G v := sum_cyclic_pairs_eq_cliqueWeight hℓ G v
  -- Backward map: cycle `c` → clique `v` of equal weight.
  have hbwd : ∀ (c : Fin k → Fin (n ^ ℓ)), IsLayeredCycle H c →
      ∃ v : Fin k → Fin n, Function.Injective v ∧ cliqueWeight G v = layeredCycleWeight H c := by
    intro c hc
    have hsw : ∀ p : Fin k,
        SlidingWindowEdge hℓ (finToTuple ℓ n (c p)) (finToTuple ℓ n (c (nextLayer p))) := by
      intro p
      have hp := hc p
      simp only [H, cliqueToLayeredCycle] at hp
      split_ifs at hp with h
      · exact h
      · simp at hp
    let v : Fin k → Fin n := fun p => finToTuple ℓ n (c p) ⟨0, hℓ⟩
    have hcoord : ∀ (r : ℕ) (hr : r < ℓ) (p : Fin k),
        finToTuple ℓ n (c p) ⟨r, hr⟩ = v ⟨(p.1 + r) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro r
      induction r with
      | zero =>
        intro hr p
        simp only [v, Nat.add_zero, Nat.mod_eq_of_lt p.2]
      | succ r ih =>
        intro hr p
        have hstep := (hsw p).1 ⟨r, by omega⟩ hr
        rw [← hstep, ih (by omega) (nextLayer p)]
        congr 1; apply Fin.ext
        simp only [nextLayer]
        rw [Nat.mod_add_mod, show p.1 + 1 + r = p.1 + (r + 1) by omega]
    have hv_inj : Function.Injective v := by
      intro i j hij
      by_contra hne
      have hneq_val : ∀ a b : Fin k, a.1 < b.1 → v a ≠ v b := by
        intro a b hab
        by_cases hd : b.1 - a.1 ≤ ℓ
        · have hr : b.1 - a.1 - 1 < ℓ := by omega
          have hne_sw := (hsw a).2 ⟨b.1 - a.1 - 1, hr⟩
          rw [hcoord _ hr (nextLayer a)] at hne_sw
          have hidx : (⟨((nextLayer a).1 + (b.1 - a.1 - 1)) % k,
              Nat.mod_lt _ (by omega)⟩ : Fin k) = b := by
            apply Fin.ext; simp only [nextLayer]
            rw [Nat.mod_add_mod, show a.1 + 1 + (b.1 - a.1 - 1) = b.1 by omega,
              Nat.mod_eq_of_lt b.2]
          rw [hidx] at hne_sw
          exact hne_sw
        · have hr : k + a.1 - b.1 - 1 < ℓ := by omega
          have hne_sw := (hsw b).2 ⟨k + a.1 - b.1 - 1, hr⟩
          rw [hcoord _ hr (nextLayer b)] at hne_sw
          have hidx : (⟨((nextLayer b).1 + (k + a.1 - b.1 - 1)) % k,
              Nat.mod_lt _ (by omega)⟩ : Fin k) = a := by
            apply Fin.ext; simp only [nextLayer]
            rw [Nat.mod_add_mod, show b.1 + 1 + (k + a.1 - b.1 - 1) = a.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
          rw [hidx] at hne_sw
          exact hne_sw.symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hneq_val i j hlt hij
      · exact hneq_val j i hgt hij.symm
    refine ⟨v, hv_inj, ?_⟩
    rw [← sum_cyclic_pairs_eq_cliqueWeight hℓ G v]
    unfold layeredCycleWeight
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [H, cliqueToLayeredCycle, hsw p, ↓reduceIte, Option.getD_some]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcoord r.1 r.2 (nextLayer p)]
    congr 2; apply Fin.ext; simp only [nextLayer]
    exact (Nat.mod_add_mod _ _ _).symm
  -- Combine both directions to conclude `minWeightLayeredCycle H = minWeightKClique k G`.
  cases hC : minWeightKClique k G with
  | none =>
    rw [minWeightLayeredCycle_eq_none_iff]
    intro c hc
    obtain ⟨v, hv, _⟩ := hbwd c hc
    obtain ⟨val, hsome, _⟩ := minWeightKClique_le_of_injective G hv
    rw [hC] at hsome; cases hsome
  | some wC =>
    obtain ⟨v, hv, hv_eq⟩ := exists_clique_of_minWeightKClique_eq_some hC
    obtain ⟨c0, hc0, hc0_eq⟩ := hfwd v hv
    obtain ⟨wH, hH, hwH_le⟩ := minWeightLayeredCycle_le_of_cycle H hc0
    obtain ⟨c1, hc1, hc1_eq⟩ := exists_cycle_of_minWeightLayeredCycle_eq_some hH
    obtain ⟨v1, hv1, hv1_eq⟩ := hbwd c1 hc1
    obtain ⟨wC', hC', hwC'_le⟩ := minWeightKClique_le_of_injective G hv1
    rw [hC] at hC'; injection hC' with hw_eq
    have hle1 : wH ≤ wC := by omega
    have hle2 : wC ≤ wH := by omega
    rw [hH]; congr 1; omega

/-! ### Fine-Grained Runtime Transfer (`thm:minweightkcyclehard`, `main.tex:1365-1372`) -/

/-- **Theorem (`thm:minweightkcyclehard`, `main.tex:1365-1372`)**: Unconditional fine-grained
reduction from Minimum Weight `(2ℓ + 1)`-Clique to Minimum Weight `(2ℓ + 1)`-Cycle in
`(2ℓ + 1)`-circle layered graphs.

If a solver computes `minWeightLayeredCycle H` on every `(2ℓ + 1)`-circle layered graph `H` (with
`N = H.numVertices` nodes and `M = H.numEdges` edges) within cost
`C * (M * N ^ (1 - ε) + N ^ 2) + C` for some `ℓ ≥ 1`, `ε > 0`, and `C ≥ 0`, then composing it with
`cliqueToLayeredCycle ℓ` solves `minWeightKClique (2 * ℓ + 1)` on every `n`-node symmetric
weighted complete graph `G` with total cost (reduction build cost + cycle solver cost) at most
`C' * n ^ (2 * ℓ + 1 - δ) + C'` where `δ = min (ℓ * ε) 1 > 0`. -/
theorem thm_minweightkcyclehard {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (solveCycle : ∀ {n₀ : ℕ}, LayeredCircleGraph (2 * ℓ + 1) n₀ → Option ℕ)
    (costCycle : ∀ {n₀ : ℕ}, LayeredCircleGraph (2 * ℓ + 1) n₀ → ℕ)
    (hcorrect : ∀ {n₀ : ℕ} (H : LayeredCircleGraph (2 * ℓ + 1) n₀),
      solveCycle H = minWeightLayeredCycle H)
    (htime : ∀ {n₀ : ℕ} (H : LayeredCircleGraph (2 * ℓ + 1) n₀),
      (costCycle H : ℝ) ≤
        C * ((H.numEdges : ℝ) * (H.numVertices : ℝ) ^ (1 - ε) + (H.numVertices : ℝ) ^ 2) + C) :
    ∃ (δ C' : ℝ), 0 < δ ∧ 0 ≤ C' ∧
      (∀ {n : ℕ} (G : WeightedCompleteGraph n),
        solveCycle (cliqueToLayeredCycle ℓ hℓ G) = minWeightKClique (2 * ℓ + 1) G) ∧
      (∀ {n : ℕ} (G : WeightedCompleteGraph n), 1 ≤ n →
        ((cliqueToLayeredCycleBuildCost ℓ n + costCycle (cliqueToLayeredCycle ℓ hℓ G) : ℕ) : ℝ) ≤
          C' * (n : ℝ) ^ (((2 * ℓ + 1 : ℕ) : ℝ) - δ) + C') := by
  set ε' := min ε (1 / (ℓ : ℝ))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_inv : ε' ≤ 1 / (ℓ : ℝ) := min_le_right _ _
  set δ := (ℓ : ℝ) * ε'
  have hδ_pos : 0 < δ := mul_pos hℓ_pos hε'_pos
  have hδ_le_one : δ ≤ 1 := by
    calc δ = (ℓ : ℝ) * ε' := rfl
      _ ≤ (ℓ : ℝ) * (1 / (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hε'_le_inv (le_of_lt hℓ_pos)
      _ = 1 := mul_one_div_cancel (ne_of_gt hℓ_pos)
  set k : ℝ := ((2 * ℓ + 1 : ℕ) : ℝ)
  have hk_ge1 : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast (by omega : 1 ≤ 2 * ℓ + 1)
  set C' : ℝ := k * ((ℓ + 1 : ℕ) : ℝ) + C * (k ^ 2 + k ^ 2) + C
  have hC'_nonneg : 0 ≤ C' := by positivity
  refine ⟨δ, C', hδ_pos, hC'_nonneg, ?_, ?_⟩
  · intro n G
    rw [hcorrect, cliqueToLayeredCycle_minWeight]
  · intro n G hn1
    set H := cliqueToLayeredCycle ℓ hℓ G
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
    have hN_eq : (H.numVertices : ℝ) = k * (n : ℝ) ^ ℓ := by
      rw [cliqueToLayeredCycle_numVertices]; push_cast [k]; ring
    have hN_ge1 : (1 : ℝ) ≤ (H.numVertices : ℝ) := by
      rw [hN_eq]
      exact one_le_mul_of_one_le_of_one_le hk_ge1 (one_le_pow₀ hn_ge1)
    have hM_le : (H.numEdges : ℝ) ≤ k * (n : ℝ) ^ (ℓ + 1) := by
      dsimp only [H, k]
      exact_mod_cast cliqueToLayeredCycle_numEdges_le ℓ hℓ G
    have hN_rpow : (H.numVertices : ℝ) ^ (1 - ε) ≤ (H.numVertices : ℝ) ^ (1 - ε') :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have h1mε'_nonneg : 0 ≤ 1 - ε' := by
      have : (1 : ℝ) / (ℓ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hℓ) (le_of_lt hℓ_pos)
      linarith
    have hN_pow_bound : (H.numVertices : ℝ) ^ (1 - ε') ≤ k * (n : ℝ) ^ ((ℓ : ℝ) * (1 - ε')) := by
      rw [hN_eq, Real.mul_rpow (by positivity) (by positivity)]
      have hk_rpow : k ^ (1 - ε') ≤ k := by
        calc k ^ (1 - ε') ≤ k ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
          _ = k := Real.rpow_one k
      have hn_rpow : ((n : ℝ) ^ ℓ) ^ (1 - ε') = (n : ℝ) ^ ((ℓ : ℝ) * (1 - ε')) := by
        rw [← Real.rpow_natCast (n : ℝ) ℓ, ← Real.rpow_mul (le_of_lt hn_pos)]
      rw [hn_rpow]
      exact mul_le_mul_of_nonneg_right hk_rpow (by positivity)
    have hMN_le : (H.numEdges : ℝ) * (H.numVertices : ℝ) ^ (1 - ε) ≤
        k ^ 2 * (n : ℝ) ^ (k - δ) := by
      have hstep1 : (H.numEdges : ℝ) * (H.numVertices : ℝ) ^ (1 - ε) ≤
          (k * (n : ℝ) ^ (ℓ + 1)) * (k * (n : ℝ) ^ ((ℓ : ℝ) * (1 - ε'))) :=
        mul_le_mul hM_le (hN_rpow.trans hN_pow_bound) (by positivity) (by positivity)
      have hexp : (n : ℝ) ^ (ℓ + 1) * (n : ℝ) ^ ((ℓ : ℝ) * (1 - ε')) =
          (n : ℝ) ^ (k - δ) := by
        rw [← Real.rpow_natCast (n : ℝ) (ℓ + 1), ← Real.rpow_add hn_pos]
        congr 1; push_cast [k, δ]; ring
      calc (H.numEdges : ℝ) * (H.numVertices : ℝ) ^ (1 - ε)
          ≤ (k * (n : ℝ) ^ (ℓ + 1)) * (k * (n : ℝ) ^ ((ℓ : ℝ) * (1 - ε'))) := hstep1
        _ = k ^ 2 * ((n : ℝ) ^ (ℓ + 1) * (n : ℝ) ^ ((ℓ : ℝ) * (1 - ε'))) := by ring
        _ = k ^ 2 * (n : ℝ) ^ (k - δ) := by rw [hexp]
    have hN2_le : (H.numVertices : ℝ) ^ 2 ≤ k ^ 2 * (n : ℝ) ^ (k - δ) := by
      rw [hN_eq, mul_pow, ← pow_mul]
      have hpow_le : (n : ℝ) ^ (ℓ * 2) ≤ (n : ℝ) ^ (k - δ) := by
        rw [← Real.rpow_natCast (n : ℝ) (ℓ * 2)]
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        push_cast [k]; linarith
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hbuild_le : (cliqueToLayeredCycleBuildCost ℓ n : ℝ) ≤
        k * ((ℓ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (k - δ) := by
      unfold cliqueToLayeredCycleBuildCost
      have hpow_le : (n : ℝ) ^ (ℓ + 1) ≤ (n : ℝ) ^ (k - δ) := by
        rw [← Real.rpow_natCast (n : ℝ) (ℓ + 1)]
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        push_cast [k]; have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        linarith
      have heq : (((2 * ℓ + 1) * (ℓ + 1) * n ^ (ℓ + 1) : ℕ) : ℝ) =
          k * ((ℓ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (ℓ + 1) := by
        push_cast [k]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hcycle_le : (costCycle H : ℝ) ≤
        C * (k ^ 2 + k ^ 2) * (n : ℝ) ^ (k - δ) + C := by
      have ht := htime H
      have hsum : (H.numEdges : ℝ) * (H.numVertices : ℝ) ^ (1 - ε) + (H.numVertices : ℝ) ^ 2 ≤
          (k ^ 2 + k ^ 2) * (n : ℝ) ^ (k - δ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hC
      linarith
    have hcast : ((cliqueToLayeredCycleBuildCost ℓ n + costCycle H : ℕ) : ℝ) =
        (cliqueToLayeredCycleBuildCost ℓ n : ℝ) + (costCycle H : ℝ) := by push_cast; ring
    rw [hcast]
    have hgoal_expand : C' * (n : ℝ) ^ (k - δ) + C' =
        (k * ((ℓ + 1 : ℕ) : ℝ) + C * (k ^ 2 + k ^ 2)) * (n : ℝ) ^ (k - δ) +
        C * (n : ℝ) ^ (k - δ) + C' := by
      dsimp only [C']; ring
    have hC_le_C' : C ≤ C' := by
      dsimp only [C']
      have : 0 ≤ k * ((ℓ + 1 : ℕ) : ℝ) + C * (k ^ 2 + k ^ 2) := by positivity
      linarith
    have hCn : 0 ≤ C * (n : ℝ) ^ (k - δ) := by positivity
    linarith

end CliqueToLayeredCycleReduction

end Papers.arxiv_2203_14310
